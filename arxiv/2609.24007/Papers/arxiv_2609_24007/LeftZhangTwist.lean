module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiheng Xia, "The Auslander--Reiten
   conjecture for quantum complete intersections", arXiv:2609.24007 (v1),
   https://arxiv.org/abs/2609.24007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GradedAlgebra.GradedArtinAlgebra.AmiotOppermann
public import PaperLib.RingTheory.GradedAlgebra.GradedArtinAlgebra.RigidGradability
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Papers.arxiv_2609_24007.Structure
public import TauCeti.Algebra.Category.GradedModuleCat.Free
public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.ForgetGrading.Comparison
public import TauCeti.Algebra.Homology.Ext.Equivalence

import PaperLib.RingTheory.GradedAlgebra.GradedArtinAlgebra.AlmostSplit
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars

/-!
# Gradings, Left Zhang Twists, and Ordinary Self-Extensions

This module formalizes Section 3 (`sec:transport`, L258–452) of Weiheng Xia, *"The
Auslander--Reiten conjecture for quantum complete intersections"*, `arXiv:2609.24007v1`:

* `thm:AO` (`exists_compatible_grading_of_isRigid`): gradability of rigid finite-dimensional left
  modules over finite-dimensional `ℤ`-graded algebras over algebraically closed fields.
* `prop:diagonal` (`rigid_qciDiagAut_twist_iso`): invariance of rigid modules over a quantum
  complete intersection under all diagonal automorphisms `δ_λ`.
* Left Zhang twist `B^σ` (`LeftZhangTwist`) and graded module twist functor `F_σ`
  (`leftZhangTwistFunctor`), together with the exact graded category equivalence and projectivity
  invariance (`lem:twist-equivalence`, `leftZhangTwistEquivalence`,
  `projective_toModuleCat_leftZhangTwist_iff`).
* Exact shift-twist identity `F_σ(^{σ^d} M(d)) = F_σ(M)(d)` (`lem:shift-twist`,
  `leftZhangTwistFunctor_obj_gradedAutTwistObj_shift`).
* Graded decomposition of twisted ordinary self-extensions (`prop:twisted-Ext`,
  `extLeftZhangTwistSelfEquiv`) and transport of self-extension vanishing across left Zhang twists
  (`prop:transport`, `transport_leftZhangTwist_ext_and_projective`).

All proofs rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* `\label{thm:AO}` (L266--270): `IsRigidModule`, `exists_compatible_grading_of_isRigid`.
* `\label{prop:diagonal}` (L284--311): `algAutTwistFunctor`, `rigid_qciDiagAut_single_iso`,
  `rigid_qciDiagAut_twist_iso`.
* `\label{lem:twist-equivalence}` (L313--364): `LeftZhangTwist`, `instRingLeftZhangTwist`,
  `instGradedAlgebraLeftZhangTwistPiece`, `leftZhangTwistFunctor`, `leftZhangTwistInvFunctor`,
  `leftZhangTwistEquivalence`, `projective_toModuleCat_leftZhangTwist_iff`.
* `\label{lem:shift-twist}` (L369--386): `gradedAutTwistObj`, `leftTwistPaperShift`,
  `leftZhangTwistFunctor_obj_gradedAutTwistObj_shift`, `leftZhangTwistShiftIso`.
* `\label{prop:twisted-Ext}` & `\label{eq:twisted-Ext}` (L388--415):
  `extLeftZhangTwistSelfEquiv`.
* `\label{prop:transport}` (L417--443): `subsingleton_ext_leftZhangTwist_of_twist_iso`,
  `transport_leftZhangTwist_ext_and_projective`.

## Formalization notes

None.
-/

public section

open scoped DirectSum

namespace Papers.arxiv_2609_24007

open CategoryTheory CategoryTheory.Abelian

universe u

local instance instHasExtGradedModuleCatLeftTwist {k : Type u} [Field k] {B : Type u} [Ring B]
    [Algebra k B] (𝒜 : ℤ → Submodule k B) [GradedAlgebra 𝒜] :
    CategoryTheory.HasExt.{u} (TauCeti.GradedModuleCat.{u} 𝒜) :=
  CategoryTheory.hasExt_of_enoughProjectives.{u} (TauCeti.GradedModuleCat.{u} 𝒜)

/-! ### 1. Rigid Modules, Automorphism Twists, and Diagonal Twists (`thm:AO`, `prop:diagonal`) -/

section RigidAndDiagonal

/-- A left `B`-module `M` is rigid when its first self-extension group `Ext_B^1(M, M)` vanishes
(is a subsingleton). -/
def IsRigidModule {B : Type u} [Ring B] (M : ModuleCat.{u} B) : Prop :=
  Subsingleton (Ext.{u} M M 1)

theorem isRigidModule_def {B : Type u} [Ring B] (M : ModuleCat.{u} B) :
    IsRigidModule M = Subsingleton (Ext.{u} M M 1) := by
  rfl

@[simp]
theorem isRigidModule_iff {B : Type u} [Ring B] (M : ModuleCat.{u} B) :
    IsRigidModule M ↔ Subsingleton (Ext.{u} M M 1) := by
  rfl

/-- Ordinary left-module twist endofunctor `^α(-)` associated to a `k`-algebra automorphism
`α : B ≃ₐ[k] B`, retaining the underlying additive group and defining `b •_α m = (α b) • m`. -/
@[expose]
noncomputable def algAutTwistFunctor {k : Type u} [CommSemiring k] {B : Type u} [Ring B]
    [Algebra k B] (α : B ≃ₐ[k] B) : ModuleCat.{u} B ⥤ ModuleCat.{u} B :=
  ModuleCat.restrictScalars (α : B →+* B)

theorem algAutTwistFunctor_def {k : Type u} [CommSemiring k] {B : Type u} [Ring B] [Algebra k B]
    (α : B ≃ₐ[k] B) :
    algAutTwistFunctor α = ModuleCat.restrictScalars (α : B →+* B) := by
  rfl

theorem algAutTwistFunctor_smul {k : Type u} [CommSemiring k] {B : Type u} [Ring B] [Algebra k B]
    (α : B ≃ₐ[k] B) {M : ModuleCat.{u} B} (b : B) (m : (algAutTwistFunctor α).obj M) :
    b • m = α b • (show M from m) := by
  rfl

@[simp]
theorem algAutTwistFunctor_map_apply {k : Type u} [CommSemiring k] {B : Type u} [Ring B]
    [Algebra k B] (α : B ≃ₐ[k] B) {M N : ModuleCat.{u} B} (f : M ⟶ N)
    (m : (algAutTwistFunctor α).obj M) :
    (algAutTwistFunctor α).map f m = f (show M from m) := by
  rfl

/-- Twisting by the identity `k`-algebra automorphism is naturally isomorphic to the identity
functor on `ModuleCat B`. -/
noncomputable def algAutTwistFunctorIdIso {k : Type u} [CommSemiring k] {B : Type u} [Ring B]
    [Algebra k B] :
    algAutTwistFunctor (AlgEquiv.refl : B ≃ₐ[k] B) ≅ 𝟭 (ModuleCat.{u} B) :=
  ModuleCat.restrictScalarsId' ((AlgEquiv.refl : B ≃ₐ[k] B) : B →+* B) (by ext; rfl)

/-- Iterated ordinary module twists satisfy `^α (^β M) ≅ ^{α.trans β} M`, since `b` acts via `α b`
on `^β M`, which acts as `β (α b) = (α.trans β) b` on `M`. -/
noncomputable def algAutTwistFunctorCompIso {k : Type u} [CommSemiring k] {B : Type u} [Ring B]
    [Algebra k B] (α β : B ≃ₐ[k] B) (M : ModuleCat.{u} B) :
    (algAutTwistFunctor α).obj ((algAutTwistFunctor β).obj M) ≅
      (algAutTwistFunctor (α.trans β)).obj M :=
  ((ModuleCat.restrictScalarsComp' (α : B →+* B) (β : B →+* B) ((α.trans β : B ≃ₐ[k] B) : B →+* B)
    (by ext; rfl)).symm).app M

/-- Twisting a finitely generated left `B`-module by an algebra automorphism preserves finite
generation. -/
theorem finite_algAutTwistFunctor_obj {k : Type u} [CommSemiring k] {B : Type u} [Ring B]
    [Algebra k B] (α : B ≃ₐ[k] B) (M : ModuleCat.{u} B) [Module.Finite B M] :
    Module.Finite B ((algAutTwistFunctor α).obj M) :=
  ((α : B →+* B).finite_restrictScalars_iff α.surjective M).mpr ‹_›

/-- Scoped `Module.Finite` instance on `(algAutTwistFunctor α).obj M`. -/
scoped instance instFiniteAlgAutTwistFunctorObj {k : Type u} [CommSemiring k] {B : Type u} [Ring B]
    [Algebra k B] (α : B ≃ₐ[k] B) (M : ModuleCat.{u} B) [Module.Finite B M] :
    Module.Finite B ((algAutTwistFunctor α).obj M) :=
  finite_algAutTwistFunctor_obj α M

/-- Every finite-dimensional rigid left module over a finite-dimensional `ℤ`-graded algebra over an
algebraically closed field admits a compatible `ℤ`-grading. -/
theorem exists_compatible_grading_of_isRigid {k : Type u} [Field k] [IsAlgClosed k] {B : Type u}
    [Ring B] [Algebra k B] [FiniteDimensional k B] (𝒜 : ℤ → Submodule k B) [GradedAlgebra 𝒜]
    (M : ModuleCat.{u} B) [Module.Finite B M] (hM : IsRigidModule M) :
    ∃ X : TauCeti.GradedModuleCat.{u} 𝒜,
      Module.Finite B X ∧ Nonempty (TauCeti.GradedModuleCat.toModuleCat.obj X ≅ M) :=
  PaperLib.GradedAlgebra.exists_gradedModule_of_subsingleton_ext 𝒜 M hM

/-- Single-coordinate diagonal scaling on `QCIAlg k a q` coincides with the grading automorphism
associated to the `j`-th coordinate `ℤ`-grading. -/
theorem qciDiagAut_single_eq_gradingAut {k : Type u} [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) (j : Fin c) (t : kˣ) :
    let _ : GradedAlgebra (qciCoordPiece k a q j) := qciCoordGradedAlgebra k a q ha j
    qciDiagAut k a q (Function.update 1 j t) =
      PaperLib.GradedModuleCat.gradingAut (qciCoordPiece k a q j) t := by
  let _ : GradedAlgebra (qciCoordPiece k a q j) := qciCoordGradedAlgebra k a q ha j
  apply AlgEquiv.ext
  intro b
  induction b using DirectSum.Decomposition.inductionOn (qciCoordPiece k a q j) with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]
  | @homogeneous d x =>
    rw [qciDiagAut_single_apply_of_mem_coordPiece k a q j t x.2,
      PaperLib.GradedModuleCat.gradingAut_apply_of_mem (qciCoordPiece k a q j) x.2 t]

/-- Over an algebraically closed field, a finite-dimensional rigid module over `QCIAlg k a q` is
isomorphic as an ordinary module to its twist by any single-coordinate scaling automorphism. -/
theorem rigid_qciDiagAut_single_iso {k : Type u} [Field k] [IsAlgClosed k] {c : ℕ}
    (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i)
    (M : ModuleCat.{u} (QCIAlg k a q)) [Module.Finite (QCIAlg k a q) M]
    (hM : IsRigidModule M) (j : Fin c) (t : kˣ) :
    Nonempty ((algAutTwistFunctor (qciDiagAut k a q (Function.update 1 j t))).obj M ≅ M) := by
  let _ : GradedAlgebra (qciCoordPiece k a q j) := qciCoordGradedAlgebra k a q ha j
  have _ : FiniteDimensional k (QCIAlg k a q) := finiteDimensional_qciAlg k a q ha
  obtain ⟨X, _, ⟨eX⟩⟩ := exists_compatible_grading_of_isRigid (qciCoordPiece k a q j) M hM
  have hfun : algAutTwistFunctor (qciDiagAut k a q (Function.update 1 j t)) =
      PaperLib.GradedModuleCat.twistFunctor (qciCoordPiece k a q j) t := by
    rw [algAutTwistFunctor_def, PaperLib.GradedModuleCat.twistFunctor_def,
      qciDiagAut_single_eq_gradingAut a q ha j t]
  refine ⟨eqToIso (congrArg (fun F : ModuleCat.{u} (QCIAlg k a q) ⥤ _ ↦ F.obj M) hfun) ≪≫
    (PaperLib.GradedModuleCat.twistFunctor (qciCoordPiece k a q j) t).mapIso eX.symm ≪≫
    PaperLib.GradedModuleCat.twistFunctorToModuleCatIso (qciCoordPiece k a q j) t X ≪≫ eX⟩

private def qciTruncDiag {k : Type u} [Monoid k] {c : ℕ} (lam : Fin c → kˣ) (s : ℕ) :
    Fin c → kˣ :=
  fun i ↦ if i.1 < s then lam i else 1

/-- Over an algebraically closed field, every finite-dimensional rigid module over a quantum
complete intersection is isomorphic as an ordinary module to its twist by any diagonal
automorphism. -/
theorem rigid_qciDiagAut_twist_iso {k : Type u} [Field k] [IsAlgClosed k] {c : ℕ}
    (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i)
    (M : ModuleCat.{u} (QCIAlg k a q)) [Module.Finite (QCIAlg k a q) M]
    (hM : IsRigidModule M) (lam : Fin c → kˣ) :
    Nonempty ((algAutTwistFunctor (qciDiagAut k a q lam)).obj M ≅ M) := by
  suffices hstep : ∀ s : ℕ, s ≤ c →
      Nonempty ((algAutTwistFunctor (qciDiagAut k a q (qciTruncDiag lam s))).obj M ≅ M) by
    obtain ⟨e⟩ := hstep c le_rfl
    have hfull : qciTruncDiag lam c = lam := by
      ext i
      simp [qciTruncDiag, i.2]
    exact ⟨eqToIso (by rw [hfull]) ≪≫ e⟩
  intro s hs
  induction s with
  | zero =>
    have hzero : qciTruncDiag lam 0 = 1 := by
      ext i
      simp [qciTruncDiag]
    exact ⟨eqToIso (by rw [hzero, qciDiagAut_one]) ≪≫ algAutTwistFunctorIdIso.app M⟩
  | succ s ih =>
    have hsc : s < c := Nat.lt_of_succ_le hs
    let j : Fin c := ⟨s, hsc⟩
    obtain ⟨es⟩ := ih (Nat.le_of_lt hsc)
    obtain ⟨ej⟩ := rigid_qciDiagAut_single_iso a q ha M hM j (lam j)
    have hmul :
        qciTruncDiag lam (s + 1) =
          Function.update (1 : Fin c → kˣ) j (lam j) * qciTruncDiag lam s := by
      ext i
      by_cases hij : i = j
      · subst hij
        simp [qciTruncDiag, j]
      · have hval : i.1 ≠ s := fun h ↦ hij (Fin.ext h)
        have hiff : (i.1 < s + 1) ↔ (i.1 < s) := by omega
        simp [Function.update_of_ne hij, qciTruncDiag, hiff]
    have haut : qciDiagAut k a q (qciTruncDiag lam (s + 1)) =
        (qciDiagAut k a q (qciTruncDiag lam s)).trans
          (qciDiagAut k a q (Function.update (1 : Fin c → kˣ) j (lam j))) := by
      rw [hmul, qciDiagAut_mul]
    exact ⟨eqToIso (by rw [haut]) ≪≫
      (algAutTwistFunctorCompIso (qciDiagAut k a q (qciTruncDiag lam s))
        (qciDiagAut k a q (Function.update (1 : Fin c → kˣ) j (lam j))) M).symm ≪≫
      (algAutTwistFunctor (qciDiagAut k a q (qciTruncDiag lam s))).mapIso ej ≪≫ es⟩

end RigidAndDiagonal

/-! ### 2. The Left Zhang Twist Algebra `B^σ` -/

section LeftZhangTwistAlgebra

variable {k : Type u} [Field k] {B : Type u} [Ring B] [Algebra k B]

private lemma decompose_algEquiv_apply (𝒜 : ℤ → Submodule k B) [DirectSum.Decomposition 𝒜]
    (σ : B ≃ₐ[k] B) (hσ : ∀ (d : ℤ) {x : B}, x ∈ 𝒜 d → σ x ∈ 𝒜 d) (d : ℤ) (x : B) :
    (DirectSum.decompose 𝒜 (σ x) d : B) = σ (DirectSum.decompose 𝒜 x d : B) := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add u v ihu ihv => simp [map_add, ihu, ihv]
  | @homogeneous e u =>
    by_cases hed : e = d
    · subst hed
      rw [DirectSum.decompose_of_mem_same 𝒜 (hσ e u.2), DirectSum.decompose_of_mem_same 𝒜 u.2]
    · rw [DirectSum.decompose_of_mem_ne 𝒜 (hσ e u.2) hed,
        DirectSum.decompose_of_mem_ne 𝒜 u.2 hed, map_zero]

/-- If a `k`-algebra automorphism preserves every homogeneous piece of a `ℤ`-graded algebra, its
inverse also preserves every homogeneous piece. -/
theorem symm_mem_of_mem (𝒜 : ℤ → Submodule k B) [GradedAlgebra 𝒜] (σ : B ≃ₐ[k] B)
    (hσ : ∀ (d : ℤ) {x : B}, x ∈ 𝒜 d → σ x ∈ 𝒜 d) (d : ℤ) {x : B} (hx : x ∈ 𝒜 d) :
    σ.symm x ∈ 𝒜 d := by
  have hdec := decompose_algEquiv_apply 𝒜 σ hσ d (σ.symm x)
  rw [AlgEquiv.apply_symm_apply, DirectSum.decompose_of_mem_same 𝒜 hx] at hdec
  have heq : σ.symm x = (DirectSum.decompose 𝒜 (σ.symm x) d : B) := by
    simpa using congrArg σ.symm hdec
  rw [heq]
  exact (DirectSum.decompose 𝒜 (σ.symm x) d).2

private lemma pow_mem_of_mem (𝒜 : ℤ → Submodule k B) (τ : B ≃ₐ[k] B)
    (hτ : ∀ (d : ℤ) {x : B}, x ∈ 𝒜 d → τ x ∈ 𝒜 d) :
    ∀ (m : ℕ) (d : ℤ) {x : B}, x ∈ 𝒜 d → (τ ^ m) x ∈ 𝒜 d
  | 0, _, _, hx => by simpa using hx
  | m + 1, d, _, hx => by
    rw [pow_succ', AlgEquiv.mul_apply]
    exact hτ d (pow_mem_of_mem 𝒜 τ hτ m d hx)

/-- Every integer power `σ ^ n` (`n : ℤ`) of a grading-preserving `k`-algebra automorphism `σ`
preserves every homogeneous piece `𝒜 d`. -/
theorem zpow_mem_of_mem (𝒜 : ℤ → Submodule k B) [GradedAlgebra 𝒜] (σ : B ≃ₐ[k] B)
    (hσ : ∀ (d : ℤ) {x : B}, x ∈ 𝒜 d → σ x ∈ 𝒜 d) (n : ℤ) (d : ℤ) {x : B} (hx : x ∈ 𝒜 d) :
    (σ ^ n) x ∈ 𝒜 d := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact pow_mem_of_mem 𝒜 σ hσ m d hx
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow]
    exact pow_mem_of_mem 𝒜 σ⁻¹ (fun e _ hy ↦ symm_mem_of_mem 𝒜 σ hσ e hy) (m + 1) d hx

private lemma algEquiv_zpow_add_apply (σ : B ≃ₐ[k] B) (s t : ℤ) (x : B) :
    (σ ^ (s + t)) x = (σ ^ s) ((σ ^ t) x) := by
  rw [zpow_add, AlgEquiv.mul_apply]

/-- The left Zhang twist `B^σ` of a `ℤ`-graded `k`-algebra `B` by a grading-preserving `k`-algebra
automorphism `σ`, sharing the underlying `k`-vector space with twisted product
`a * b = ((σ ^ t) a) * b` for `b ∈ 𝒜 t`. -/
@[ext]
structure LeftZhangTwist (𝒜 : ℤ → Submodule k B) [GradedAlgebra 𝒜] (σ : B ≃ₐ[k] B)
    (hσ : ∀ (d : ℤ) {x : B}, x ∈ 𝒜 d → σ x ∈ 𝒜 d) : Type u where
  /-- Wrap an element of the untwisted algebra into the left Zhang twist. -/
  ofVal ::
  /-- Underlying element of the untwisted algebra. -/
  val : B

section RingAndGrading

variable (𝒜 : ℤ → Submodule k B) [GradedAlgebra 𝒜] (σ : B ≃ₐ[k] B)
  (hσ : ∀ (d : ℤ) {x : B}, x ∈ 𝒜 d → σ x ∈ 𝒜 d)

/-- Zero element on `LeftZhangTwist 𝒜 σ hσ`. -/
instance instZeroLeftZhangTwist : Zero (LeftZhangTwist 𝒜 σ hσ) := ⟨⟨0⟩⟩
/-- Addition on `LeftZhangTwist 𝒜 σ hσ`. -/
instance instAddLeftZhangTwist : Add (LeftZhangTwist 𝒜 σ hσ) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Negation on `LeftZhangTwist 𝒜 σ hσ`. -/
instance instNegLeftZhangTwist : Neg (LeftZhangTwist 𝒜 σ hσ) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Subtraction on `LeftZhangTwist 𝒜 σ hσ`. -/
instance instSubLeftZhangTwist : Sub (LeftZhangTwist 𝒜 σ hσ) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- Natural scalar action on `LeftZhangTwist 𝒜 σ hσ`. -/
instance instSMulNatLeftZhangTwist : SMul ℕ (LeftZhangTwist 𝒜 σ hσ) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
/-- Integer scalar action on `LeftZhangTwist 𝒜 σ hσ`. -/
instance instSMulIntLeftZhangTwist : SMul ℤ (LeftZhangTwist 𝒜 σ hσ) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
/-- Base-field scalar action on `LeftZhangTwist 𝒜 σ hσ`. -/
instance instSMulBaseLeftZhangTwist : SMul k (LeftZhangTwist 𝒜 σ hσ) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
/-- Multiplicative identity on `LeftZhangTwist 𝒜 σ hσ`. -/
instance instOneLeftZhangTwist : One (LeftZhangTwist 𝒜 σ hσ) := ⟨⟨1⟩⟩

@[simp] theorem leftZhangTwist_zero_val : (0 : LeftZhangTwist 𝒜 σ hσ).val = 0 := by rfl
@[simp] theorem leftZhangTwist_one_val : (1 : LeftZhangTwist 𝒜 σ hσ).val = 1 := by rfl
@[simp] theorem leftZhangTwist_add_val (x y : LeftZhangTwist 𝒜 σ hσ) :
    (x + y).val = x.val + y.val := by rfl
@[simp] theorem leftZhangTwist_neg_val (x : LeftZhangTwist 𝒜 σ hσ) : (-x).val = -x.val := by rfl
@[simp] theorem leftZhangTwist_sub_val (x y : LeftZhangTwist 𝒜 σ hσ) :
    (x - y).val = x.val - y.val := by rfl
@[simp] theorem leftZhangTwist_smul_val (r : k) (x : LeftZhangTwist 𝒜 σ hσ) :
    (r • x).val = r • x.val := by rfl

/-- Additive commutative group structure on `LeftZhangTwist 𝒜 σ hσ`. -/
instance instAddCommGroupLeftZhangTwist : AddCommGroup (LeftZhangTwist 𝒜 σ hσ) :=
  Function.Injective.addCommGroup LeftZhangTwist.val (fun _ _ ↦ LeftZhangTwist.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `k`-vector space structure on `LeftZhangTwist 𝒜 σ hσ`. -/
instance instModuleBaseLeftZhangTwist : Module k (LeftZhangTwist 𝒜 σ hσ) :=
  Function.Injective.module k ⟨⟨LeftZhangTwist.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ LeftZhangTwist.ext) (fun _ _ ↦ rfl)

/-- Canonical `k`-linear equivalence `B ≃ₗ[k] LeftZhangTwist 𝒜 σ hσ` identifying the underlying
`k`-vector spaces. -/
def leftZhangTwistLinearEquiv : B ≃ₗ[k] LeftZhangTwist 𝒜 σ hσ where
  toFun := LeftZhangTwist.ofVal
  invFun := LeftZhangTwist.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem leftZhangTwistLinearEquiv_apply (x : B) :
    leftZhangTwistLinearEquiv 𝒜 σ hσ x = ⟨x⟩ := by
  rfl

@[simp]
theorem leftZhangTwistLinearEquiv_symm_apply (x : LeftZhangTwist 𝒜 σ hσ) :
    (leftZhangTwistLinearEquiv 𝒜 σ hσ).symm x = x.val := by
  rfl

/-- Underlying `k`-linear left-multiplication map for `LeftZhangTwist`, sending `(a, b)` on
homogeneous `b ∈ 𝒜 t` to `((σ ^ t) a) * b`. -/
noncomputable def leftZhangTwistMulAux (a : B) : B →ₗ[k] B :=
  (DirectSum.toModule k ℤ B fun t ↦ (LinearMap.mulLeft k ((σ ^ t) a)).comp (𝒜 t).subtype).comp
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

theorem leftZhangTwistMulAux_of_mem (a : B) {t : ℤ} {b : B} (hb : b ∈ 𝒜 t) :
    leftZhangTwistMulAux 𝒜 σ a b = ((σ ^ t) a) * b := by
  change DirectSum.toModule k ℤ B _ (DirectSum.decompose 𝒜 b) = _
  rw [DirectSum.decompose_of_mem 𝒜 hb, ← DirectSum.lof_eq_of k ℤ (fun i ↦ 𝒜 i) t ⟨b, hb⟩,
    DirectSum.toModule_lof]
  rfl

private lemma leftZhangTwistMulAux_zero_left (b : B) :
    leftZhangTwistMulAux 𝒜 σ 0 b = 0 := by
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y ihx ihy => rw [map_add, ihx, ihy, add_zero]
  | @homogeneous t x => rw [leftZhangTwistMulAux_of_mem 𝒜 σ 0 x.2, map_zero, zero_mul]

private lemma leftZhangTwistMulAux_add_left (a₁ a₂ b : B) :
    leftZhangTwistMulAux 𝒜 σ (a₁ + a₂) b =
      leftZhangTwistMulAux 𝒜 σ a₁ b + leftZhangTwistMulAux 𝒜 σ a₂ b := by
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y ihx ihy =>
    rw [map_add, map_add, map_add, ihx, ihy]
    abel
  | @homogeneous t x =>
    rw [leftZhangTwistMulAux_of_mem 𝒜 σ _ x.2, leftZhangTwistMulAux_of_mem 𝒜 σ _ x.2,
      leftZhangTwistMulAux_of_mem 𝒜 σ _ x.2, map_add, add_mul]

private lemma leftZhangTwistMulAux_smul_left (r : k) (a b : B) :
    leftZhangTwistMulAux 𝒜 σ (r • a) b = r • leftZhangTwistMulAux 𝒜 σ a b := by
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, smul_add, ihx, ihy]
  | @homogeneous t x =>
    rw [leftZhangTwistMulAux_of_mem 𝒜 σ _ x.2, leftZhangTwistMulAux_of_mem 𝒜 σ _ x.2, map_smul,
      smul_mul_assoc]

/-- Twisted multiplication on `LeftZhangTwist 𝒜 σ hσ`. -/
noncomputable instance instMulLeftZhangTwist : Mul (LeftZhangTwist 𝒜 σ hσ) :=
  ⟨fun a b ↦ ⟨leftZhangTwistMulAux 𝒜 σ a.val b.val⟩⟩

/-- Homogeneous product formula in the left Zhang twist `B^σ`: for `b ∈ B_t`,
`a * b = ((σ ^ t) a) * b`. -/
theorem leftZhangTwist_mul_val_of_mem {t : ℤ} (a : LeftZhangTwist 𝒜 σ hσ) {b : B} (hb : b ∈ 𝒜 t) :
    (a * ⟨b⟩).val = ((σ ^ t) a.val) * b := by
  exact leftZhangTwistMulAux_of_mem 𝒜 σ a.val hb

private lemma leftZhangTwist_mul_assoc (a b c : LeftZhangTwist 𝒜 σ hσ) :
    (a * b) * c = a * (b * c) := by
  ext
  change leftZhangTwistMulAux 𝒜 σ (leftZhangTwistMulAux 𝒜 σ a.val b.val) c.val =
    leftZhangTwistMulAux 𝒜 σ a.val (leftZhangTwistMulAux 𝒜 σ b.val c.val)
  induction c.val using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]
  | @homogeneous t c₀ =>
    induction b.val using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero =>
      rw [map_zero, leftZhangTwistMulAux_zero_left, map_zero]
    | add x y ihx ihy =>
      rw [map_add, leftZhangTwistMulAux_add_left, leftZhangTwistMulAux_add_left, map_add, ihx, ihy]
    | @homogeneous s b₀ =>
      have hbc : ((σ ^ t) (b₀ : B)) * (c₀ : B) ∈ 𝒜 (s + t) :=
        SetLike.GradedMul.mul_mem (zpow_mem_of_mem 𝒜 σ hσ t s b₀.2) c₀.2
      rw [leftZhangTwistMulAux_of_mem 𝒜 σ a.val b₀.2,
        leftZhangTwistMulAux_of_mem 𝒜 σ _ c₀.2,
        leftZhangTwistMulAux_of_mem 𝒜 σ (b₀ : B) c₀.2,
        leftZhangTwistMulAux_of_mem 𝒜 σ a.val hbc, map_mul, ← algEquiv_zpow_add_apply,
        show t + s = s + t from add_comm t s, mul_assoc]

/-- Associative unital ring structure on the left Zhang twist `B^σ` (`lem:twist-equivalence`). -/
noncomputable instance instRingLeftZhangTwist : Ring (LeftZhangTwist 𝒜 σ hσ) where
  __ := instAddCommGroupLeftZhangTwist 𝒜 σ hσ
  __ := instMulLeftZhangTwist 𝒜 σ hσ
  __ := instOneLeftZhangTwist 𝒜 σ hσ
  left_distrib a b c := by
    exact LeftZhangTwist.ext (map_add (leftZhangTwistMulAux 𝒜 σ a.val) b.val c.val)
  right_distrib a b c := by
    exact LeftZhangTwist.ext (leftZhangTwistMulAux_add_left 𝒜 σ a.val b.val c.val)
  zero_mul b := by
    exact LeftZhangTwist.ext (leftZhangTwistMulAux_zero_left 𝒜 σ b.val)
  mul_zero a := by
    exact LeftZhangTwist.ext (map_zero (leftZhangTwistMulAux 𝒜 σ a.val))
  mul_assoc a b c := by
    exact leftZhangTwist_mul_assoc 𝒜 σ hσ a b c
  one_mul b := by
    apply LeftZhangTwist.ext
    change leftZhangTwistMulAux 𝒜 σ 1 b.val = b.val
    induction b.val using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add x y ihx ihy => rw [map_add, ihx, ihy]
    | @homogeneous t x => rw [leftZhangTwistMulAux_of_mem 𝒜 σ 1 x.2, map_one, one_mul]
  mul_one a := by
    apply LeftZhangTwist.ext
    rw [show (1 : LeftZhangTwist 𝒜 σ hσ) = ⟨1⟩ from rfl,
      leftZhangTwist_mul_val_of_mem 𝒜 σ hσ a SetLike.GradedOne.one_mem, zpow_zero,
      AlgEquiv.one_apply, mul_one]
  natCast n := ⟨n⟩
  natCast_zero := by exact LeftZhangTwist.ext Nat.cast_zero
  natCast_succ n := by exact LeftZhangTwist.ext (Nat.cast_succ n)
  intCast z := ⟨z⟩
  intCast_ofNat n := by exact LeftZhangTwist.ext (Int.cast_natCast n)
  intCast_negSucc n := by exact LeftZhangTwist.ext (Int.cast_negSucc n)

/-- `k`-algebra structure on the left Zhang twist `B^σ`. -/
noncomputable instance instAlgebraLeftZhangTwist : Algebra k (LeftZhangTwist 𝒜 σ hσ) :=
  Algebra.ofModule
    (fun r a b ↦ by
      exact LeftZhangTwist.ext (leftZhangTwistMulAux_smul_left 𝒜 σ r a.val b.val))
    (fun r a b ↦ by
      exact LeftZhangTwist.ext (map_smul (leftZhangTwistMulAux 𝒜 σ a.val) r b.val))

@[simp]
theorem leftZhangTwist_algebraMap_val (r : k) :
    (algebraMap k (LeftZhangTwist 𝒜 σ hσ) r).val = algebraMap k B r := by
  rw [Algebra.algebraMap_eq_smul_one, leftZhangTwist_smul_val, leftZhangTwist_one_val,
    Algebra.algebraMap_eq_smul_one]

/-- Degree-`d` homogeneous piece of `LeftZhangTwist 𝒜 σ hσ`, obtained by transporting `𝒜 d`
along `leftZhangTwistLinearEquiv`. -/
noncomputable def leftZhangTwistPiece (d : ℤ) : Submodule k (LeftZhangTwist 𝒜 σ hσ) :=
  (𝒜 d).map (leftZhangTwistLinearEquiv 𝒜 σ hσ).toLinearMap

@[simp]
theorem mem_leftZhangTwistPiece_iff {d : ℤ} {x : LeftZhangTwist 𝒜 σ hσ} :
    x ∈ leftZhangTwistPiece 𝒜 σ hσ d ↔ x.val ∈ 𝒜 d := by
  exact Submodule.mem_map_equiv (p := 𝒜 d) (e := leftZhangTwistLinearEquiv 𝒜 σ hσ)

/-- Direct-sum decomposition of `LeftZhangTwist 𝒜 σ hσ` by `leftZhangTwistPiece 𝒜 σ hσ`. -/
noncomputable instance instDecompositionLeftZhangTwistPiece :
    DirectSum.Decomposition (leftZhangTwistPiece 𝒜 σ hσ) :=
  have heq : ((TauCeti.InternalGrading.ofDecomposition 𝒜).map
      (leftZhangTwistLinearEquiv 𝒜 σ hσ)).piece = leftZhangTwistPiece 𝒜 σ hσ := by
    ext d x
    simp [TauCeti.InternalGrading.map_piece, leftZhangTwistPiece]
  (heq ▸ ((TauCeti.InternalGrading.ofDecomposition 𝒜).map
    (leftZhangTwistLinearEquiv 𝒜 σ hσ)).isInternal).chooseDecomposition

/-- Internal `ℤ`-graded `k`-algebra structure on `LeftZhangTwist 𝒜 σ hσ`. -/
noncomputable instance instGradedAlgebraLeftZhangTwistPiece :
    GradedAlgebra (leftZhangTwistPiece 𝒜 σ hσ) where
  one_mem := by
    exact (mem_leftZhangTwistPiece_iff 𝒜 σ hσ).mpr SetLike.GradedOne.one_mem
  mul_mem {s t} a b ha hb := by
    rw [mem_leftZhangTwistPiece_iff] at ha hb ⊢
    rw [show b = ⟨b.val⟩ from rfl, leftZhangTwist_mul_val_of_mem 𝒜 σ hσ a hb]
    exact SetLike.GradedMul.mul_mem (zpow_mem_of_mem 𝒜 σ hσ t s ha) hb

/-- Finite-dimensionality over `k` transferred from `B` to `LeftZhangTwist 𝒜 σ hσ`. -/
instance instFiniteDimensionalLeftZhangTwist [FiniteDimensional k B] :
    FiniteDimensional k (LeftZhangTwist 𝒜 σ hσ) :=
  Module.Finite.equiv (leftZhangTwistLinearEquiv 𝒜 σ hσ)

/-- Left Noetherianity of `LeftZhangTwist 𝒜 σ hσ` when `B` is finite-dimensional over `k`. -/
instance instIsNoetherianRingLeftZhangTwist [FiniteDimensional k B] :
    IsNoetherianRing (LeftZhangTwist 𝒜 σ hσ) :=
  isNoetherian_of_tower k (isNoetherian_iff.mpr inferInstance)

/-- The grading-preserving `k`-algebra automorphism `σ` induces a grading-preserving `k`-algebra
automorphism on the left Zhang twist `B^σ` via `⟨x⟩ ↦ ⟨σ x⟩`. -/
noncomputable def leftZhangTwistAut : LeftZhangTwist 𝒜 σ hσ ≃ₐ[k] LeftZhangTwist 𝒜 σ hσ :=
  AlgEquiv.ofLinearEquiv
    ((leftZhangTwistLinearEquiv 𝒜 σ hσ).symm.trans
      (σ.toLinearEquiv.trans (leftZhangTwistLinearEquiv 𝒜 σ hσ)))
    (by exact LeftZhangTwist.ext (map_one σ))
    (fun a b ↦ by
      apply LeftZhangTwist.ext
      change σ (leftZhangTwistMulAux 𝒜 σ a.val b.val) = leftZhangTwistMulAux 𝒜 σ (σ a.val) (σ b.val)
      induction b.val using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add x y ihx ihy => rw [map_add, map_add, map_add, map_add, ihx, ihy]
      | @homogeneous t b₀ =>
        rw [leftZhangTwistMulAux_of_mem 𝒜 σ a.val b₀.2,
          leftZhangTwistMulAux_of_mem 𝒜 σ (σ a.val) (hσ t b₀.2), map_mul]
        congr 1
        calc
          σ ((σ ^ t) a.val) = (σ ^ (1 + t)) a.val := by
            rw [algEquiv_zpow_add_apply, zpow_one]
          _ = (σ ^ (t + 1)) a.val := by rw [add_comm]
          _ = (σ ^ t) (σ a.val) := by rw [algEquiv_zpow_add_apply, zpow_one])

@[simp]
theorem leftZhangTwistAut_val (x : LeftZhangTwist 𝒜 σ hσ) :
    (leftZhangTwistAut 𝒜 σ hσ x).val = σ x.val := by
  rfl

@[simp]
theorem leftZhangTwistAut_symm_val (x : LeftZhangTwist 𝒜 σ hσ) :
    ((leftZhangTwistAut 𝒜 σ hσ).symm x).val = σ.symm x.val := by
  rfl

theorem leftZhangTwistAut_mem_piece (d : ℤ) {x : LeftZhangTwist 𝒜 σ hσ}
    (hx : x ∈ leftZhangTwistPiece 𝒜 σ hσ d) :
    leftZhangTwistAut 𝒜 σ hσ x ∈ leftZhangTwistPiece 𝒜 σ hσ d :=
  (mem_leftZhangTwistPiece_iff 𝒜 σ hσ).mpr (hσ d ((mem_leftZhangTwistPiece_iff 𝒜 σ hσ).mp hx))

theorem leftZhangTwistAut_symm_mem_piece (d : ℤ) {x : LeftZhangTwist 𝒜 σ hσ}
    (hx : x ∈ leftZhangTwistPiece 𝒜 σ hσ d) :
    (leftZhangTwistAut 𝒜 σ hσ).symm x ∈ leftZhangTwistPiece 𝒜 σ hσ d :=
  (mem_leftZhangTwistPiece_iff 𝒜 σ hσ).mpr
    (symm_mem_of_mem 𝒜 σ hσ d ((mem_leftZhangTwistPiece_iff 𝒜 σ hσ).mp hx))

theorem leftZhangTwistAut_zpow_val (n : ℤ) (x : LeftZhangTwist 𝒜 σ hσ) :
    (((leftZhangTwistAut 𝒜 σ hσ) ^ n) x).val = (σ ^ n) x.val := by
  have hnat : ∀ (τ : LeftZhangTwist 𝒜 σ hσ ≃ₐ[k] LeftZhangTwist 𝒜 σ hσ) (ρ : B ≃ₐ[k] B),
      (∀ y, (τ y).val = ρ y.val) → ∀ m : ℕ, ∀ y, ((τ ^ m) y).val = (ρ ^ m) y.val := by
    intro τ ρ hτρ m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, hτρ, ih]
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]
    exact hnat (leftZhangTwistAut 𝒜 σ hσ) σ (fun _ ↦ rfl) m x
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    exact hnat (leftZhangTwistAut 𝒜 σ hσ)⁻¹ σ⁻¹ (fun _ ↦ rfl) (m + 1) x

/-- Twisting `LeftZhangTwist 𝒜 σ hσ` again by the inverse automorphism `σ⁻¹` recovers the original
`k`-algebra `B` via `⟨⟨x⟩⟩ ↦ x`. -/
noncomputable def leftZhangTwistInvAlgEquiv :
    LeftZhangTwist (leftZhangTwistPiece 𝒜 σ hσ) (leftZhangTwistAut 𝒜 σ hσ).symm
      (leftZhangTwistAut_symm_mem_piece 𝒜 σ hσ) ≃ₐ[k] B :=
  AlgEquiv.ofLinearEquiv
    ((leftZhangTwistLinearEquiv (leftZhangTwistPiece 𝒜 σ hσ) (leftZhangTwistAut 𝒜 σ hσ).symm
      (leftZhangTwistAut_symm_mem_piece 𝒜 σ hσ)).symm.trans
      (leftZhangTwistLinearEquiv 𝒜 σ hσ).symm)
    rfl
    (fun a b ↦ by
      rcases b with ⟨⟨bval⟩⟩
      change ((a * ⟨⟨bval⟩⟩).val).val = a.val.val * bval
      induction bval using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero =>
        rw [show (⟨⟨0⟩⟩ : LeftZhangTwist (leftZhangTwistPiece 𝒜 σ hσ)
          (leftZhangTwistAut 𝒜 σ hσ).symm (leftZhangTwistAut_symm_mem_piece 𝒜 σ hσ)) = 0 from rfl,
          mul_zero]
        simp
      | add x y ihx ihy =>
        rw [show (⟨⟨x + y⟩⟩ : LeftZhangTwist (leftZhangTwistPiece 𝒜 σ hσ)
          (leftZhangTwistAut 𝒜 σ hσ).symm (leftZhangTwistAut_symm_mem_piece 𝒜 σ hσ)) =
          ⟨⟨x⟩⟩ + ⟨⟨y⟩⟩ from rfl, mul_add, leftZhangTwist_add_val, leftZhangTwist_add_val,
          ihx, ihy, mul_add]
      | @homogeneous t b₀ =>
        have hmem : (⟨b₀⟩ : LeftZhangTwist 𝒜 σ hσ) ∈ leftZhangTwistPiece 𝒜 σ hσ t :=
          (mem_leftZhangTwistPiece_iff 𝒜 σ hσ).mpr b₀.2
        rw [leftZhangTwist_mul_val_of_mem _ _ _ a hmem,
          leftZhangTwist_mul_val_of_mem 𝒜 σ hσ _ b₀.2]
        have hzpow : (((leftZhangTwistAut 𝒜 σ hσ).symm ^ t) a.val).val = (σ ^ (-t)) a.val.val := by
          change (((leftZhangTwistAut 𝒜 σ hσ)⁻¹ ^ t) a.val).val = _
          rw [inv_zpow', leftZhangTwistAut_zpow_val]
        rw [hzpow, ← algEquiv_zpow_add_apply, add_neg_cancel, zpow_zero, AlgEquiv.one_apply])

end RingAndGrading

end LeftZhangTwistAlgebra

/-! ### 3. Twisted Graded Modules and the Exact Equivalence `F_σ` (`lem:twist-equivalence`) -/

section LeftZhangTwistModules

variable {k : Type u} [Field k] {B : Type u} [Ring B] [Algebra k B]
  (𝒜 : ℤ → Submodule k B) [GradedAlgebra 𝒜] (σ : B ≃ₐ[k] B)
  (hσ : ∀ (d : ℤ) {x : B}, x ∈ 𝒜 d → σ x ∈ 𝒜 d)

/-- `k`-linear action operator of `b ∈ LeftZhangTwist 𝒜 σ hσ` on a graded `𝒜`-module `M`, acting on
`m ∈ M_r` as `((σ ^ r) b.val) • m`. -/
noncomputable def leftZhangTwistActionMap (M : TauCeti.GradedModuleCat.{u} 𝒜)
    (b : LeftZhangTwist 𝒜 σ hσ) : M →ₗ[k] M :=
  (DirectSum.toModule k ℤ M fun r ↦
    (Algebra.lsmul k k M ((σ ^ r) b.val)).comp (M.grading.piece r).subtype).comp
      (DirectSum.decomposeLinearEquiv M.grading.piece).toLinearMap

theorem leftZhangTwistActionMap_of_mem (M : TauCeti.GradedModuleCat.{u} 𝒜)
    (b : LeftZhangTwist 𝒜 σ hσ) {r : ℤ} {m : M} (hm : m ∈ M.grading.piece r) :
    leftZhangTwistActionMap 𝒜 σ hσ M b m = ((σ ^ r) b.val) • m := by
  change DirectSum.toModule k ℤ M _ (DirectSum.decompose M.grading.piece m) = _
  rw [DirectSum.decompose_of_mem M.grading.piece hm,
    ← DirectSum.lof_eq_of k ℤ (fun i ↦ M.grading.piece i) r ⟨m, hm⟩, DirectSum.toModule_lof]
  rfl

/-- `k`-algebra homomorphism from `LeftZhangTwist 𝒜 σ hσ` into `Module.End k M` defining the
twisted module structure on `F_σ M`. -/
noncomputable def leftZhangTwistActionAlgHom (M : TauCeti.GradedModuleCat.{u} 𝒜) :
    LeftZhangTwist 𝒜 σ hσ →ₐ[k] Module.End k M where
  toFun := leftZhangTwistActionMap 𝒜 σ hσ M
  map_one' := by
    ext m
    induction m using DirectSum.Decomposition.inductionOn M.grading.piece with
    | zero => simp
    | add x y ihx ihy => simp [map_add, ihx, ihy]
    | @homogeneous r x =>
      rw [leftZhangTwistActionMap_of_mem 𝒜 σ hσ M 1 x.2, leftZhangTwist_one_val, map_one,
        one_smul B]
      rfl
  map_mul' a b := by
    rcases b with ⟨bval⟩
    ext m
    induction m using DirectSum.Decomposition.inductionOn M.grading.piece with
    | zero => simp
    | add x y ihx ihy => simp [map_add, ihx, ihy]
    | @homogeneous r m₀ =>
      induction bval using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero =>
        rw [show (⟨0⟩ : LeftZhangTwist 𝒜 σ hσ) = 0 from rfl, mul_zero, mul_apply_eq_comp,
          leftZhangTwistActionMap_of_mem 𝒜 σ hσ M 0 m₀.2, leftZhangTwist_zero_val, map_zero,
          zero_smul B, map_zero]
      | add x y ihx ihy =>
        have hadd : ∀ c₁ c₂ : LeftZhangTwist 𝒜 σ hσ, ∀ z : M,
            leftZhangTwistActionMap 𝒜 σ hσ M (c₁ + c₂) z =
              leftZhangTwistActionMap 𝒜 σ hσ M c₁ z + leftZhangTwistActionMap 𝒜 σ hσ M c₂ z := by
          intro c₁ c₂ z
          induction z using DirectSum.Decomposition.inductionOn M.grading.piece with
          | zero => simp
          | add u v ihu ihv =>
            rw [map_add, map_add, map_add, ihu, ihv]
            abel
          | @homogeneous e z₀ =>
            rw [leftZhangTwistActionMap_of_mem 𝒜 σ hσ M _ z₀.2,
              leftZhangTwistActionMap_of_mem 𝒜 σ hσ M _ z₀.2,
              leftZhangTwistActionMap_of_mem 𝒜 σ hσ M _ z₀.2, leftZhangTwist_add_val, map_add,
              add_smul]
        rw [show (⟨x + y⟩ : LeftZhangTwist 𝒜 σ hσ) = ⟨x⟩ + ⟨y⟩ from rfl, mul_add, hadd,
          mul_apply_eq_comp, hadd, map_add, ihx, ihy]
        rfl
      | @homogeneous s b₀ =>
        have hbm : ((σ ^ r) (b₀ : B)) • (m₀ : M) ∈ M.grading.piece (s + r) :=
          SetLike.GradedSMul.smul_mem (zpow_mem_of_mem 𝒜 σ hσ r s b₀.2) m₀.2
        rw [mul_apply_eq_comp,
          leftZhangTwistActionMap_of_mem 𝒜 σ hσ M ⟨b₀⟩ m₀.2,
          leftZhangTwistActionMap_of_mem 𝒜 σ hσ M a hbm,
          leftZhangTwistActionMap_of_mem 𝒜 σ hσ M (a * ⟨b₀⟩) m₀.2,
          leftZhangTwist_mul_val_of_mem 𝒜 σ hσ a b₀.2, map_mul, mul_smul,
          ← algEquiv_zpow_add_apply, show r + s = s + r from add_comm r s]
  map_zero' := by
    ext m
    induction m using DirectSum.Decomposition.inductionOn M.grading.piece with
    | zero => simp
    | add x y ihx ihy => simp [map_add, ihx, ihy]
    | @homogeneous r x =>
      rw [leftZhangTwistActionMap_of_mem 𝒜 σ hσ M 0 x.2, leftZhangTwist_zero_val, map_zero,
        zero_smul B, LinearMap.zero_apply]
  map_add' a b := by
    ext m
    induction m using DirectSum.Decomposition.inductionOn M.grading.piece with
    | zero => simp
    | add x y ihx ihy =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, ihx, ihy, LinearMap.add_apply,
        LinearMap.add_apply]
      abel
    | @homogeneous r x =>
      rw [leftZhangTwistActionMap_of_mem 𝒜 σ hσ M _ x.2, LinearMap.add_apply,
        leftZhangTwistActionMap_of_mem 𝒜 σ hσ M _ x.2,
        leftZhangTwistActionMap_of_mem 𝒜 σ hσ M _ x.2, leftZhangTwist_add_val, map_add, add_smul]
  commutes' r := by
    ext m
    induction m using DirectSum.Decomposition.inductionOn M.grading.piece with
    | zero => simp
    | add x y ihx ihy => simp [map_add, ihx, ihy]
    | @homogeneous d x =>
      rw [leftZhangTwistActionMap_of_mem 𝒜 σ hσ M _ x.2, leftZhangTwist_algebraMap_val,
        AlgEquiv.commutes, algebraMap_smul, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply]
      rfl

/-- Twisted `LeftZhangTwist 𝒜 σ hσ`-module structure on the underlying type of a graded `𝒜`-module
`M`, defined on homogeneous `m ∈ M_r` by `b • m = ((σ ^ r) b.val) • m`. -/
@[instance_reducible]
noncomputable def leftZhangTwistModule (M : TauCeti.GradedModuleCat.{u} 𝒜) :
    Module (LeftZhangTwist 𝒜 σ hσ) M.carrier :=
  Module.compHom M.carrier (leftZhangTwistActionAlgHom 𝒜 σ hσ M).toRingHom

/-- The graded `B^σ`-module `F_σ M` associated to `M ∈ GradedModuleCat 𝒜`, retaining the
underlying `k`-vector space and `ℤ`-grading of `M`. -/
noncomputable abbrev leftZhangTwistObj (M : TauCeti.GradedModuleCat.{u} 𝒜) :
    TauCeti.GradedModuleCat.{u} (leftZhangTwistPiece 𝒜 σ hσ) :=
  let _ : Module (LeftZhangTwist 𝒜 σ hσ) M.carrier := leftZhangTwistModule 𝒜 σ hσ M
  have _ : IsScalarTower k (LeftZhangTwist 𝒜 σ hσ) M.carrier :=
    ⟨fun r b x ↦ by
      change leftZhangTwistActionAlgHom 𝒜 σ hσ M (r • b) x =
        r • leftZhangTwistActionAlgHom 𝒜 σ hσ M b x
      rw [map_smul, LinearMap.smul_apply]⟩
  { carrier := M.carrier
    grading := M.grading
    gradedSMul := ⟨fun {s r} b m hb hm ↦ by
      change leftZhangTwistActionMap 𝒜 σ hσ M b m ∈ M.grading.piece (s + r)
      rw [leftZhangTwistActionMap_of_mem 𝒜 σ hσ M b hm]
      exact SetLike.GradedSMul.smul_mem
        (zpow_mem_of_mem 𝒜 σ hσ r s ((mem_leftZhangTwistPiece_iff 𝒜 σ hσ).mp hb)) hm⟩ }

@[simp]
theorem leftZhangTwistObj_smul_of_mem (M : TauCeti.GradedModuleCat.{u} 𝒜)
    (b : LeftZhangTwist 𝒜 σ hσ) {r : ℤ} {m : M} (hm : m ∈ M.grading.piece r) :
    (b • (show leftZhangTwistObj 𝒜 σ hσ M from m) : M) = ((σ ^ r) b.val) • m := by
  exact leftZhangTwistActionMap_of_mem 𝒜 σ hσ M b hm

/-- Left Zhang twist functor
`F_σ : GradedModuleCat 𝒜 ⥤ GradedModuleCat (leftZhangTwistPiece 𝒜 σ hσ)`
retaining underlying degree-zero linear maps. -/
@[expose, implicit_reducible]
noncomputable def leftZhangTwistFunctor :
    TauCeti.GradedModuleCat.{u} 𝒜 ⥤
      TauCeti.GradedModuleCat.{u} (leftZhangTwistPiece 𝒜 σ hσ) where
  obj := leftZhangTwistObj 𝒜 σ hσ
  map {M N} f :=
    TauCeti.GradedModuleCat.ofHom
      (M := leftZhangTwistObj 𝒜 σ hσ M) (N := leftZhangTwistObj 𝒜 σ hσ N)
      { toFun := fun x ↦ (show leftZhangTwistObj 𝒜 σ hσ N from f.hom x)
        map_add' := fun x y ↦ f.hom.map_add x y
        map_smul' := fun b x ↦ by
          change f.hom (leftZhangTwistActionMap 𝒜 σ hσ M b x) =
            leftZhangTwistActionMap 𝒜 σ hσ N b (f.hom x)
          induction x using DirectSum.Decomposition.inductionOn M.grading.piece with
          | zero => simp
          | add u v ihu ihv => simp [map_add, ihu, ihv]
          | @homogeneous r x₀ =>
            rw [leftZhangTwistActionMap_of_mem 𝒜 σ hσ M b x₀.2,
              leftZhangTwistActionMap_of_mem 𝒜 σ hσ N b (TauCeti.GradedModuleCat.map_mem f x₀.2),
              f.hom.map_smul] }
      (TauCeti.LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
        simpa using TauCeti.GradedModuleCat.map_mem f hx)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[simp]
theorem leftZhangTwistFunctor_obj (M : TauCeti.GradedModuleCat.{u} 𝒜) :
    (leftZhangTwistFunctor 𝒜 σ hσ).obj M = leftZhangTwistObj 𝒜 σ hσ M := by
  rfl

@[simp]
theorem leftZhangTwistFunctor_map_apply {M N : TauCeti.GradedModuleCat.{u} 𝒜} (f : M ⟶ N)
    (m : M) :
    (((leftZhangTwistFunctor 𝒜 σ hσ).map f).hom m : N) = f.hom m := by
  rfl

/-- Additivity of `leftZhangTwistFunctor`. -/
instance instAdditiveLeftZhangTwistFunctor : (leftZhangTwistFunctor 𝒜 σ hσ).Additive where
  map_add := by intros; ext; rfl

/-- `k`-linearity of `leftZhangTwistFunctor`. -/
instance instLinearLeftZhangTwistFunctor : (leftZhangTwistFunctor 𝒜 σ hσ).Linear k where
  map_smul _ _ := by ext; rfl

/-- `k`-linear action operator of `b ∈ B` on `N ∈ GradedModuleCat (B^σ)` for the quasi-inverse
functor `F_{σ⁻¹}`, acting on `n ∈ N_r` as `⟨(σ ^ (-r)) b⟩ • n`. -/
noncomputable def leftZhangTwistInvActionMap
    (N : TauCeti.GradedModuleCat.{u} (leftZhangTwistPiece 𝒜 σ hσ)) (b : B) : N →ₗ[k] N :=
  (DirectSum.toModule k ℤ N fun r ↦
    (Algebra.lsmul k k N (⟨(σ ^ (-r)) b⟩ : LeftZhangTwist 𝒜 σ hσ)).comp
      (N.grading.piece r).subtype).comp
    (DirectSum.decomposeLinearEquiv N.grading.piece).toLinearMap

theorem leftZhangTwistInvActionMap_of_mem
    (N : TauCeti.GradedModuleCat.{u} (leftZhangTwistPiece 𝒜 σ hσ)) (b : B) {r : ℤ} {n : N}
    (hn : n ∈ N.grading.piece r) :
    leftZhangTwistInvActionMap 𝒜 σ hσ N b n = (⟨(σ ^ (-r)) b⟩ : LeftZhangTwist 𝒜 σ hσ) • n := by
  change DirectSum.toModule k ℤ N _ (DirectSum.decompose N.grading.piece n) = _
  rw [DirectSum.decompose_of_mem N.grading.piece hn,
    ← DirectSum.lof_eq_of k ℤ (fun i ↦ N.grading.piece i) r ⟨n, hn⟩, DirectSum.toModule_lof]
  rfl

/-- `k`-algebra homomorphism `B →ₐ[k] Module.End k N` defining the `B`-module structure on
`F_{σ⁻¹} N`. -/
noncomputable def leftZhangTwistInvActionAlgHom
    (N : TauCeti.GradedModuleCat.{u} (leftZhangTwistPiece 𝒜 σ hσ)) :
    B →ₐ[k] Module.End k N where
  toFun := leftZhangTwistInvActionMap 𝒜 σ hσ N
  map_one' := by
    ext n
    induction n using DirectSum.Decomposition.inductionOn N.grading.piece with
    | zero => simp
    | add x y ihx ihy => simp [map_add, ihx, ihy]
    | @homogeneous r x =>
      rw [leftZhangTwistInvActionMap_of_mem 𝒜 σ hσ N 1 x.2, map_one,
        show (⟨1⟩ : LeftZhangTwist 𝒜 σ hσ) = 1 from rfl,
        one_smul (LeftZhangTwist 𝒜 σ hσ) (x : N)]
      rfl
  map_mul' a b := by
    ext n
    induction n using DirectSum.Decomposition.inductionOn N.grading.piece with
    | zero => simp
    | add x y ihx ihy => simp [map_add, ihx, ihy]
    | @homogeneous r n₀ =>
      induction b using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero =>
        rw [mul_zero, mul_apply_eq_comp, leftZhangTwistInvActionMap_of_mem 𝒜 σ hσ N 0 n₀.2,
          map_zero, show (⟨0⟩ : LeftZhangTwist 𝒜 σ hσ) = 0 from rfl,
          zero_smul (LeftZhangTwist 𝒜 σ hσ) (n₀ : N), map_zero]
      | add x y ihx ihy =>
        have hadd : ∀ c₁ c₂ : B, ∀ z : N,
            leftZhangTwistInvActionMap 𝒜 σ hσ N (c₁ + c₂) z =
              leftZhangTwistInvActionMap 𝒜 σ hσ N c₁ z +
                leftZhangTwistInvActionMap 𝒜 σ hσ N c₂ z := by
          intro c₁ c₂ z
          induction z using DirectSum.Decomposition.inductionOn N.grading.piece with
          | zero => simp
          | add u v ihu ihv =>
            rw [map_add, map_add, map_add, ihu, ihv]
            abel
          | @homogeneous e z₀ =>
            rw [leftZhangTwistInvActionMap_of_mem 𝒜 σ hσ N _ z₀.2,
              leftZhangTwistInvActionMap_of_mem 𝒜 σ hσ N _ z₀.2,
              leftZhangTwistInvActionMap_of_mem 𝒜 σ hσ N _ z₀.2, map_add,
              show (⟨(σ ^ (-e)) c₁ + (σ ^ (-e)) c₂⟩ : LeftZhangTwist 𝒜 σ hσ) =
                ⟨(σ ^ (-e)) c₁⟩ + ⟨(σ ^ (-e)) c₂⟩ from rfl,
              add_smul (⟨(σ ^ (-e)) c₁⟩ : LeftZhangTwist 𝒜 σ hσ) ⟨(σ ^ (-e)) c₂⟩ (z₀ : N)]
        rw [mul_add, hadd, mul_apply_eq_comp, hadd, map_add, ihx, ihy]
        rfl
      | @homogeneous s b₀ =>
        have hbmem : (⟨(σ ^ (-r)) (b₀ : B)⟩ : LeftZhangTwist 𝒜 σ hσ) ∈
            leftZhangTwistPiece 𝒜 σ hσ s :=
          (mem_leftZhangTwistPiece_iff 𝒜 σ hσ).mpr (zpow_mem_of_mem 𝒜 σ hσ (-r) s b₀.2)
        have hbn : (⟨(σ ^ (-r)) (b₀ : B)⟩ : LeftZhangTwist 𝒜 σ hσ) • (n₀ : N) ∈
            N.grading.piece (s + r) :=
          SetLike.GradedSMul.smul_mem hbmem n₀.2
        rw [mul_apply_eq_comp, leftZhangTwistInvActionMap_of_mem 𝒜 σ hσ N (b₀ : B) n₀.2,
          leftZhangTwistInvActionMap_of_mem 𝒜 σ hσ N a hbn,
          leftZhangTwistInvActionMap_of_mem 𝒜 σ hσ N (a * (b₀ : B)) n₀.2,
          ← mul_smul (⟨(σ ^ (-(s + r))) a⟩ : LeftZhangTwist 𝒜 σ hσ)
            ⟨(σ ^ (-r)) (b₀ : B)⟩ (n₀ : N)]
        congr 1
        ext
        rw [leftZhangTwist_mul_val_of_mem 𝒜 σ hσ _ (zpow_mem_of_mem 𝒜 σ hσ (-r) s b₀.2),
          ← algEquiv_zpow_add_apply, show s + -(s + r) = -r by omega, map_mul]
  map_zero' := by
    ext n
    induction n using DirectSum.Decomposition.inductionOn N.grading.piece with
    | zero => simp
    | add x y ihx ihy => simp [map_add, ihx, ihy]
    | @homogeneous r x =>
      rw [leftZhangTwistInvActionMap_of_mem 𝒜 σ hσ N 0 x.2, map_zero,
        show (⟨0⟩ : LeftZhangTwist 𝒜 σ hσ) = 0 from rfl,
        zero_smul (LeftZhangTwist 𝒜 σ hσ) (x : N), LinearMap.zero_apply]
  map_add' a b := by
    ext n
    induction n using DirectSum.Decomposition.inductionOn N.grading.piece with
    | zero => simp
    | add x y ihx ihy =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, ihx, ihy, LinearMap.add_apply,
        LinearMap.add_apply]
      abel
    | @homogeneous r x =>
      rw [leftZhangTwistInvActionMap_of_mem 𝒜 σ hσ N _ x.2, LinearMap.add_apply,
        leftZhangTwistInvActionMap_of_mem 𝒜 σ hσ N _ x.2,
        leftZhangTwistInvActionMap_of_mem 𝒜 σ hσ N _ x.2, map_add,
        show (⟨(σ ^ (-r)) a + (σ ^ (-r)) b⟩ : LeftZhangTwist 𝒜 σ hσ) =
          ⟨(σ ^ (-r)) a⟩ + ⟨(σ ^ (-r)) b⟩ from rfl,
        add_smul (⟨(σ ^ (-r)) a⟩ : LeftZhangTwist 𝒜 σ hσ) ⟨(σ ^ (-r)) b⟩ (x : N)]
  commutes' c := by
    ext n
    induction n using DirectSum.Decomposition.inductionOn N.grading.piece with
    | zero => simp
    | add x y ihx ihy => simp [map_add, ihx, ihy]
    | @homogeneous r x =>
      rw [leftZhangTwistInvActionMap_of_mem 𝒜 σ hσ N _ x.2, AlgEquiv.commutes,
        show (⟨algebraMap k B c⟩ : LeftZhangTwist 𝒜 σ hσ) =
          algebraMap k (LeftZhangTwist 𝒜 σ hσ) c by ext; simp,
        algebraMap_smul, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply]
      rfl

/-- Inverse-twisted `B`-module structure on the underlying type of `N ∈ GradedModuleCat (B^σ)`. -/
@[instance_reducible]
noncomputable def leftZhangTwistInvModule
    (N : TauCeti.GradedModuleCat.{u} (leftZhangTwistPiece 𝒜 σ hσ)) :
    Module B N.carrier :=
  Module.compHom N.carrier (leftZhangTwistInvActionAlgHom 𝒜 σ hσ N).toRingHom

/-- Inverse-twisted graded `𝒜`-module object associated to `N ∈ GradedModuleCat (B^σ)`. -/
noncomputable abbrev leftZhangTwistInvObj
    (N : TauCeti.GradedModuleCat.{u} (leftZhangTwistPiece 𝒜 σ hσ)) :
    TauCeti.GradedModuleCat.{u} 𝒜 :=
  let _ : Module B N.carrier := leftZhangTwistInvModule 𝒜 σ hσ N
  have _ : IsScalarTower k B N.carrier :=
    ⟨fun r b x ↦ by
      change leftZhangTwistInvActionAlgHom 𝒜 σ hσ N (r • b) x =
        r • leftZhangTwistInvActionAlgHom 𝒜 σ hσ N b x
      rw [map_smul, LinearMap.smul_apply]⟩
  { carrier := N.carrier
    grading := N.grading
    gradedSMul := ⟨fun {s r} b n hb hn ↦ by
      change leftZhangTwistInvActionMap 𝒜 σ hσ N b n ∈ N.grading.piece (s + r)
      rw [leftZhangTwistInvActionMap_of_mem 𝒜 σ hσ N b hn]
      exact SetLike.GradedSMul.smul_mem
        ((mem_leftZhangTwistPiece_iff 𝒜 σ hσ).mpr (zpow_mem_of_mem 𝒜 σ hσ (-r) s hb)) hn⟩ }

/-- Quasi-inverse functor
`F_{σ⁻¹} : GradedModuleCat (leftZhangTwistPiece 𝒜 σ hσ) ⥤ GradedModuleCat 𝒜`
acting on homogeneous `n ∈ N_r` by `b • n = ⟨(σ ^ (-r)) b⟩ • n`. -/
@[expose, implicit_reducible]
noncomputable def leftZhangTwistInvFunctor :
    TauCeti.GradedModuleCat.{u} (leftZhangTwistPiece 𝒜 σ hσ) ⥤
      TauCeti.GradedModuleCat.{u} 𝒜 where
  obj := leftZhangTwistInvObj 𝒜 σ hσ
  map {M N} f :=
    TauCeti.GradedModuleCat.ofHom
      (M := leftZhangTwistInvObj 𝒜 σ hσ M) (N := leftZhangTwistInvObj 𝒜 σ hσ N)
      { toFun := fun x ↦ (show leftZhangTwistInvObj 𝒜 σ hσ N from f.hom x)
        map_add' := fun x y ↦ f.hom.map_add x y
        map_smul' := fun b x ↦ by
          change f.hom (leftZhangTwistInvActionMap 𝒜 σ hσ M b x) =
            leftZhangTwistInvActionMap 𝒜 σ hσ N b (f.hom x)
          induction x using DirectSum.Decomposition.inductionOn M.grading.piece with
          | zero => simp
          | add u v ihu ihv => simp [map_add, ihu, ihv]
          | @homogeneous r x₀ =>
            rw [leftZhangTwistInvActionMap_of_mem 𝒜 σ hσ M b x₀.2,
              leftZhangTwistInvActionMap_of_mem 𝒜 σ hσ N b (TauCeti.GradedModuleCat.map_mem f x₀.2),
              f.hom.map_smul] }
      (TauCeti.LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
        simpa using TauCeti.GradedModuleCat.map_mem f hx)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[simp]
theorem leftZhangTwistInvFunctor_obj
    (N : TauCeti.GradedModuleCat.{u} (leftZhangTwistPiece 𝒜 σ hσ)) :
    (leftZhangTwistInvFunctor 𝒜 σ hσ).obj N = leftZhangTwistInvObj 𝒜 σ hσ N := by
  rfl

private lemma gradedModuleCat_mk_eq {A : Type u} [Ring A] [Algebra k A] {ℬ : ℤ → Submodule k A}
    {C : Type u} [ia : AddCommGroup C] [ib : Module k C] (G : TauCeti.InternalGrading k C ℤ)
    (m₁ m₂ : Module A C)
    (t₁ : let _ := m₁; IsScalarTower k A C)
    (t₂ : let _ := m₂; IsScalarTower k A C)
    (s₁ : let _ := m₁; SetLike.GradedSMul ℬ G.piece)
    (s₂ : let _ := m₂; SetLike.GradedSMul ℬ G.piece)
    (hm : ∀ (b : A) (x : C), (let _ := m₁; b • x) = (let _ := m₂; b • x)) :
    ({ carrier := C, isAddCommGroup := ia, isModule := m₁, isModuleBase := ib,
       isScalarTower := t₁, grading := G, gradedSMul := s₁ } :
      TauCeti.GradedModuleCat.{u} ℬ) =
    { carrier := C, isAddCommGroup := ia, isModule := m₂, isModuleBase := ib,
      isScalarTower := t₂, grading := G, gradedSMul := s₂ } := by
  have hm' : m₁ = m₂ := Module.ext' m₁ m₂ hm
  subst hm'
  have ht' : t₁ = t₂ := Subsingleton.elim _ _
  have hs' : s₁ = s₂ := Subsingleton.elim _ _
  rw [ht', hs']

theorem leftZhangTwist_inv_functor_smul_eq (M : TauCeti.GradedModuleCat.{u} 𝒜) (b : B)
    (x : M.carrier) :
    leftZhangTwistInvActionMap 𝒜 σ hσ ((leftZhangTwistFunctor 𝒜 σ hσ).obj M) b x = b • x := by
  change leftZhangTwistInvActionMap 𝒜 σ hσ (leftZhangTwistObj 𝒜 σ hσ M) b x = b • x
  induction x using DirectSum.Decomposition.inductionOn M.grading.piece with
  | zero => simp
  | add u v ihu ihv => rw [map_add, smul_add, ihu, ihv]
  | @homogeneous r x₀ =>
    rw [leftZhangTwistInvActionMap_of_mem 𝒜 σ hσ (leftZhangTwistObj 𝒜 σ hσ M) b x₀.2,
      leftZhangTwistObj_smul_of_mem 𝒜 σ hσ M _ x₀.2, ← algEquiv_zpow_add_apply, add_neg_cancel,
      zpow_zero, AlgEquiv.one_apply]

theorem leftZhangTwist_functor_inv_smul_eq
    (N : TauCeti.GradedModuleCat.{u} (leftZhangTwistPiece 𝒜 σ hσ))
    (b : LeftZhangTwist 𝒜 σ hσ) (x : N.carrier) :
    leftZhangTwistActionMap 𝒜 σ hσ ((leftZhangTwistInvFunctor 𝒜 σ hσ).obj N) b x = b • x := by
  change leftZhangTwistActionMap 𝒜 σ hσ (leftZhangTwistInvObj 𝒜 σ hσ N) b x = b • x
  induction x using DirectSum.Decomposition.inductionOn N.grading.piece with
  | zero => simp
  | add u v ihu ihv => rw [map_add, smul_add, ihu, ihv]
  | @homogeneous r x₀ =>
    rw [leftZhangTwistActionMap_of_mem 𝒜 σ hσ (leftZhangTwistInvObj 𝒜 σ hσ N) b x₀.2,
      show (((σ ^ r) b.val) • (show leftZhangTwistInvObj 𝒜 σ hσ N from x₀) : N) =
        leftZhangTwistInvActionMap 𝒜 σ hσ N ((σ ^ r) b.val) x₀ from rfl,
      leftZhangTwistInvActionMap_of_mem 𝒜 σ hσ N _ x₀.2, ← algEquiv_zpow_add_apply,
      neg_add_cancel, zpow_zero, AlgEquiv.one_apply]

theorem leftZhangTwistInvFunctor_obj_leftZhangTwistFunctor_obj
    (M : TauCeti.GradedModuleCat.{u} 𝒜) :
    (leftZhangTwistInvFunctor 𝒜 σ hσ).obj ((leftZhangTwistFunctor 𝒜 σ hσ).obj M) = M :=
  gradedModuleCat_mk_eq M.grading _ _ _ _ _ _ (leftZhangTwist_inv_functor_smul_eq 𝒜 σ hσ M)

theorem leftZhangTwistFunctor_obj_leftZhangTwistInvFunctor_obj
    (N : TauCeti.GradedModuleCat.{u} (leftZhangTwistPiece 𝒜 σ hσ)) :
    (leftZhangTwistFunctor 𝒜 σ hσ).obj ((leftZhangTwistInvFunctor 𝒜 σ hσ).obj N) = N :=
  gradedModuleCat_mk_eq N.grading _ _ _ _ _ _ (leftZhangTwist_functor_inv_smul_eq 𝒜 σ hσ N)

/-- Exact `k`-linear equivalence of categories `GradedModuleCat 𝒜 ≌ GradedModuleCat (B^σ)` given
by `leftZhangTwistFunctor` with inverse `leftZhangTwistInvFunctor`. -/
@[expose]
noncomputable def leftZhangTwistEquivalence :
    TauCeti.GradedModuleCat.{u} 𝒜 ≌
      TauCeti.GradedModuleCat.{u} (leftZhangTwistPiece 𝒜 σ hσ) where
  functor := leftZhangTwistFunctor 𝒜 σ hσ
  inverse := leftZhangTwistInvFunctor 𝒜 σ hσ
  unitIso :=
    NatIso.ofComponents
      (fun M ↦
        TauCeti.GradedModuleCat.isoMk (M := M)
          (N := (leftZhangTwistInvFunctor 𝒜 σ hσ).obj ((leftZhangTwistFunctor 𝒜 σ hσ).obj M))
          { toFun := fun x ↦ x
            invFun := fun x ↦ x
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun b x ↦ by exact (leftZhangTwist_inv_functor_smul_eq 𝒜 σ hσ M b x).symm
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
          (fun _ _ ↦ Iff.rfl))
      (fun _ ↦ by ext; rfl)
  counitIso :=
    NatIso.ofComponents
      (fun N ↦
        TauCeti.GradedModuleCat.isoMk
          (M := (leftZhangTwistFunctor 𝒜 σ hσ).obj ((leftZhangTwistInvFunctor 𝒜 σ hσ).obj N))
          (N := N)
          { toFun := fun x ↦ x
            invFun := fun x ↦ x
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun b x ↦ by exact leftZhangTwist_functor_inv_smul_eq 𝒜 σ hσ N b x
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
          (fun _ _ ↦ Iff.rfl))
      (fun _ ↦ by ext; rfl)
  functor_unitIso_comp _ := by ext; rfl

@[simp]
theorem leftZhangTwistEquivalence_functor :
    (leftZhangTwistEquivalence 𝒜 σ hσ).functor = leftZhangTwistFunctor 𝒜 σ hσ := by
  rfl

@[simp]
theorem leftZhangTwistEquivalence_inverse :
    (leftZhangTwistEquivalence 𝒜 σ hσ).inverse = leftZhangTwistInvFunctor 𝒜 σ hσ := by
  rfl

/-- Additivity of `(leftZhangTwistEquivalence 𝒜 σ hσ).functor`. -/
instance instAdditiveLeftZhangTwistEquivalenceFunctor :
    (leftZhangTwistEquivalence 𝒜 σ hσ).functor.Additive :=
  instAdditiveLeftZhangTwistFunctor 𝒜 σ hσ

/-- `k`-linearity of `(leftZhangTwistEquivalence 𝒜 σ hσ).functor`. -/
instance instLinearLeftZhangTwistEquivalenceFunctor :
    (leftZhangTwistEquivalence 𝒜 σ hσ).functor.Linear k :=
  instLinearLeftZhangTwistFunctor 𝒜 σ hσ

private lemma equivalence_projective_obj {C₁ D₁ : Type*} [Category C₁] [Category D₁]
    (E : C₁ ≌ D₁) (Y : C₁) (hY : Projective Y) :
    Projective (E.functor.obj Y) := by
  refine ⟨fun {Z W} f p _ ↦ ?_⟩
  obtain ⟨g, hg⟩ := @Projective.factors _ _ _ hY _ _
    (E.unit.app Y ≫ E.inverse.map f) (E.inverse.map p)
    (inferInstanceAs (Epi (E.inverse.map p)))
  have hnat_p : E.counit.app Z ≫ p = E.functor.map (E.inverse.map p) ≫ E.counit.app W :=
    (E.counit.naturality p).symm
  have hnat_f : E.functor.map (E.inverse.map f) ≫ E.counit.app W =
      E.counit.app (E.functor.obj Y) ≫ f :=
    E.counit.naturality f
  refine ⟨E.functor.map g ≫ E.counit.app Z, ?_⟩
  calc
    (E.functor.map g ≫ E.counit.app Z) ≫ p
        = E.functor.map g ≫ E.functor.map (E.inverse.map p) ≫ E.counit.app W := by
          rw [Category.assoc, hnat_p]
    _ = E.functor.map (E.unit.app Y ≫ E.inverse.map f) ≫ E.counit.app W := by
          rw [← Category.assoc, ← E.functor.map_comp, hg]
    _ = (E.functor.map (E.unit.app Y) ≫ E.counit.app (E.functor.obj Y)) ≫ f := by
          rw [E.functor.map_comp, Category.assoc, hnat_f, ← Category.assoc]
    _ = f := by
          simp

private lemma equivalence_projective_obj_iff {C D : Type*} [Category C] [Category D] (e : C ≌ D)
    (X : C) :
    Projective (e.functor.obj X) ↔ Projective X :=
  ⟨fun h ↦ Projective.of_iso (e.unitIso.app X).symm
      (equivalence_projective_obj e.symm (e.functor.obj X) h),
    equivalence_projective_obj e X⟩

/-- For a graded `B`-module `M`, the underlying ordinary `B^σ`-module of `F_σ M` is projective if
and only if the underlying ordinary `B`-module of `M` is projective. -/
theorem projective_toModuleCat_leftZhangTwist_iff (M : TauCeti.GradedModuleCat.{u} 𝒜) :
    Projective (TauCeti.GradedModuleCat.toModuleCat.obj ((leftZhangTwistFunctor 𝒜 σ hσ).obj M)) ↔
      Projective (TauCeti.GradedModuleCat.toModuleCat.obj M) := by
  rw [PaperLib.GradedModuleCat.projective_toModuleCat_obj_iff,
    PaperLib.GradedModuleCat.projective_toModuleCat_obj_iff]
  exact equivalence_projective_obj_iff (leftZhangTwistEquivalence 𝒜 σ hσ) M

/-- Finiteness over `B` of a graded module `M` transfers to finiteness over `LeftZhangTwist 𝒜 σ hσ`
of `F_σ M`. -/
theorem finite_leftZhangTwistFunctor_obj (M : TauCeti.GradedModuleCat.{u} 𝒜)
    [Module.Finite B M] :
    Module.Finite (LeftZhangTwist 𝒜 σ hσ) ((leftZhangTwistFunctor 𝒜 σ hσ).obj M) := by
  classical
  obtain ⟨I, hI, d, f, hf⟩ := TauCeti.GradedModuleCat.exists_finite_free_surjection.{u, u, u} M
  let _ : Fintype I := Fintype.ofFinite I
  let S : Finset (leftZhangTwistObj 𝒜 σ hσ M) :=
    Finset.univ.image fun i : I ↦
      (show leftZhangTwistObj 𝒜 σ hσ M from
        f.hom (TauCeti.GradedModuleCat.freeGenerator (𝒜 := 𝒜) (d := d) i))
  refine ⟨⟨S, top_unique fun m _ ↦ ?_⟩⟩
  obtain ⟨z, hz⟩ := hf m
  rw [← hz]
  refine DirectSum.induction_on z
    (by
      rw [map_zero]
      exact Submodule.zero_mem _)
    (fun i b ↦ ?_)
    (fun u v hu hv ↦ by
      rw [map_add]
      exact Submodule.add_mem _ hu hv)
  have hgen : DirectSum.of (fun _ : I ↦ B) i b =
      b • TauCeti.GradedModuleCat.freeGenerator (𝒜 := 𝒜) (d := d) i := by
    ext j
    rw [TauCeti.GradedModuleCat.freeGenerator_eq_lof, ← DirectSum.lof_eq_of B I (fun _ ↦ B) i b,
      ← map_smul, smul_eq_mul, mul_one]
  have hmem_gen : f.hom (TauCeti.GradedModuleCat.freeGenerator (𝒜 := 𝒜) (d := d) i) ∈
      M.grading.piece (d i) := by
    have hfg := TauCeti.GradedModuleCat.freeGenerator_mem_free_piece (𝒜 := 𝒜) (d := d) i
    exact TauCeti.GradedModuleCat.map_mem f hfg
  have hS_mem : (show leftZhangTwistObj 𝒜 σ hσ M from
      f.hom (TauCeti.GradedModuleCat.freeGenerator (𝒜 := 𝒜) (d := d) i)) ∈
      Submodule.span (LeftZhangTwist 𝒜 σ hσ) (S : Set (leftZhangTwistObj 𝒜 σ hσ M)) :=
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [hgen, f.hom.map_smul]
  have hact : (⟨(σ ^ (-d i)) b⟩ : LeftZhangTwist 𝒜 σ hσ) •
      (show leftZhangTwistObj 𝒜 σ hσ M from
        f.hom (TauCeti.GradedModuleCat.freeGenerator (𝒜 := 𝒜) (d := d) i)) =
      (show leftZhangTwistObj 𝒜 σ hσ M from
        b • f.hom (TauCeti.GradedModuleCat.freeGenerator (𝒜 := 𝒜) (d := d) i)) := by
    rw [leftZhangTwistObj_smul_of_mem 𝒜 σ hσ M _ hmem_gen, ← algEquiv_zpow_add_apply,
      add_neg_cancel, zpow_zero, AlgEquiv.one_apply]
  change (show leftZhangTwistObj 𝒜 σ hσ M from
    b • f.hom (TauCeti.GradedModuleCat.freeGenerator (𝒜 := 𝒜) (d := d) i)) ∈ _
  rw [← hact]
  exact Submodule.smul_mem _ _ hS_mem

/-- `Module.Finite` instance on `(leftZhangTwistFunctor 𝒜 σ hσ).obj M` transported from `M`. -/
instance instFiniteLeftZhangTwistFunctorObj (M : TauCeti.GradedModuleCat.{u} 𝒜)
    [Module.Finite B M] :
    Module.Finite (LeftZhangTwist 𝒜 σ hσ) ((leftZhangTwistFunctor 𝒜 σ hσ).obj M) :=
  finite_leftZhangTwistFunctor_obj 𝒜 σ hσ M

/-- `leftZhangTwistFunctor` preserves `k`-vector space dimension. -/
@[simp]
theorem finrank_leftZhangTwist_eq (M : TauCeti.GradedModuleCat.{u} 𝒜) :
    Module.finrank k ((leftZhangTwistFunctor 𝒜 σ hσ).obj M) = Module.finrank k M := by
  rfl

end LeftZhangTwistModules

/-! ### 4. Shift-Twist Identity, Twisted Self-Extensions, and Transport (`lem:shift-twist`,
`prop:twisted-Ext`, `prop:transport`) -/

section ShiftTwistAndExt

variable {k : Type u} [Field k] {B : Type u} [Ring B] [Algebra k B]
  (𝒜 : ℤ → Submodule k B) [GradedAlgebra 𝒜]

/-- Twisted `B`-module structure on `M.carrier` for `gradedAutTwistObj`. -/
@[expose, instance_reducible]
noncomputable def gradedAutTwistModule (α : B ≃ₐ[k] B) (M : TauCeti.GradedModuleCat.{u} 𝒜) :
    Module B M.carrier :=
  Module.compHom M.carrier (α : B →+* B)

/-- Graded left-module twist `^α M ∈ GradedModuleCat 𝒜` by a grading-preserving `k`-algebra
automorphism `α : B ≃ₐ[k] B`, retaining the `k`-vector space and grading of `M` with
`b • m = (α b) • m`. -/
noncomputable abbrev gradedAutTwistObj (α : B ≃ₐ[k] B)
    (hα : ∀ (d : ℤ) {x : B}, x ∈ 𝒜 d → α x ∈ 𝒜 d) (M : TauCeti.GradedModuleCat.{u} 𝒜) :
    TauCeti.GradedModuleCat.{u} 𝒜 where
  carrier := M.carrier
  isAddCommGroup := M.isAddCommGroup
  isModule := gradedAutTwistModule 𝒜 α M
  isModuleBase := M.isModuleBase
  isScalarTower := @IsScalarTower.mk k B M.carrier _ (gradedAutTwistModule 𝒜 α M).toSMul
    M.isModuleBase.toSMul fun r b x ↦ by
      change α (r • b) • x = r • (α b • x)
      rw [map_smul, smul_assoc]
  grading := M.grading
  gradedSMul := @SetLike.GradedSMul.mk ℤ ℤ (Submodule k B) B (Submodule k M.carrier) M.carrier
    _ _ (gradedAutTwistModule 𝒜 α M).toSMul _ 𝒜 M.grading.piece
    fun {i _} _ _ hb hx ↦ M.gradedSMul.smul_mem (hα i hb) hx

/-- Forgetting the grading on `gradedAutTwistObj 𝒜 α hα M` yields an ordinary module canonically
isomorphic to `(algAutTwistFunctor α).obj (toModuleCat.obj M)` via the identity map. -/
noncomputable def toModuleCatGradedAutTwistObjIso (α : B ≃ₐ[k] B)
    (hα : ∀ (d : ℤ) {x : B}, x ∈ 𝒜 d → α x ∈ 𝒜 d) (M : TauCeti.GradedModuleCat.{u} 𝒜) :
    TauCeti.GradedModuleCat.toModuleCat.obj (gradedAutTwistObj 𝒜 α hα M) ≅
      (algAutTwistFunctor α).obj (TauCeti.GradedModuleCat.toModuleCat.obj M) where
  hom := ConcreteCategory.ofHom (C := ModuleCat B)
    (X := TauCeti.GradedModuleCat.toModuleCat.obj (gradedAutTwistObj 𝒜 α hα M))
    (Y := (algAutTwistFunctor α).obj (TauCeti.GradedModuleCat.toModuleCat.obj M))
    ⟨⟨fun x ↦ x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  inv := ConcreteCategory.ofHom (C := ModuleCat B)
    (X := (algAutTwistFunctor α).obj (TauCeti.GradedModuleCat.toModuleCat.obj M))
    (Y := TauCeti.GradedModuleCat.toModuleCat.obj (gradedAutTwistObj 𝒜 α hα M))
    ⟨⟨fun x ↦ x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl

/-- Grading shift `U(d)` with degree-`r` component `U(d)_r = U_{r + d}`, realized as
`U.shiftObj (-d)`. -/
noncomputable abbrev leftTwistPaperShift {𝒜 : ℤ → Submodule k B}
    (U : TauCeti.GradedModuleCat.{u} 𝒜) (d : ℤ) :
    TauCeti.GradedModuleCat.{u} 𝒜 :=
  U.shiftObj (-d)

/-- Homogeneous component formula `U(d)_r = U_{r + d}` for the grading shift `U(d)`. -/
theorem mem_leftTwistPaperShift_piece_iff {𝒜 : ℤ → Submodule k B}
    (U : TauCeti.GradedModuleCat.{u} 𝒜) (d r : ℤ) (x : U) :
    x ∈ (leftTwistPaperShift U d).grading.piece r ↔ x ∈ U.grading.piece (r + d) := by
  rw [TauCeti.GradedModuleCat.mem_shiftObj_piece_iff, sub_neg_eq_add]

section WithSigma

variable (σ : B ≃ₐ[k] B) (hσ : ∀ (d : ℤ) {x : B}, x ∈ 𝒜 d → σ x ∈ 𝒜 d)

/-- Exact graded `B^σ`-module identity `F_σ(^{σ^d} M(d)) = F_σ(M)(d)` for every `d : ℤ`. -/
theorem leftZhangTwistFunctor_obj_gradedAutTwistObj_shift
    (M : TauCeti.GradedModuleCat.{u} 𝒜) (d : ℤ) :
    (leftZhangTwistFunctor 𝒜 σ hσ).obj
        (leftTwistPaperShift (gradedAutTwistObj 𝒜 (σ ^ d) (zpow_mem_of_mem 𝒜 σ hσ d) M) d) =
      leftTwistPaperShift ((leftZhangTwistFunctor 𝒜 σ hσ).obj M) d := by
  refine gradedModuleCat_mk_eq (A := LeftZhangTwist 𝒜 σ hσ) (M.grading.shift (-(-d)))
    _ _ _ _ _ _ fun b x ↦ ?_
  let N := leftTwistPaperShift (gradedAutTwistObj 𝒜 (σ ^ d) (zpow_mem_of_mem 𝒜 σ hσ d) M) d
  change leftZhangTwistActionMap 𝒜 σ hσ N b x = leftZhangTwistActionMap 𝒜 σ hσ M b x
  induction x using DirectSum.Decomposition.inductionOn M.grading.piece with
  | zero => simp
  | add u v ihu ihv => simp [map_add, ihu, ihv]
  | @homogeneous p x₀ =>
    have hxN : (x₀ : M.carrier) ∈ N.grading.piece (p - d) := by
      rw [mem_leftTwistPaperShift_piece_iff]
      simp [sub_add_cancel, x₀.2]
    rw [leftZhangTwistActionMap_of_mem 𝒜 σ hσ N b hxN,
      leftZhangTwistActionMap_of_mem 𝒜 σ hσ M b x₀.2]
    change ((σ ^ d) ((σ ^ (p - d)) b.val)) • (x₀ : M.carrier) = ((σ ^ p) b.val) • (x₀ : M.carrier)
    rw [← algEquiv_zpow_add_apply, show d + (p - d) = p by omega]

/-- Categorical isomorphism of graded `B^σ`-modules `F_σ(^{σ^d} M(d)) ≅ F_σ(M)(d)` induced by
`leftZhangTwistFunctor_obj_gradedAutTwistObj_shift`. -/
noncomputable def leftZhangTwistShiftIso (M : TauCeti.GradedModuleCat.{u} 𝒜) (d : ℤ) :
    (leftZhangTwistFunctor 𝒜 σ hσ).obj
        (leftTwistPaperShift (gradedAutTwistObj 𝒜 (σ ^ d) (zpow_mem_of_mem 𝒜 σ hσ d) M) d) ≅
      leftTwistPaperShift ((leftZhangTwistFunctor 𝒜 σ hσ).obj M) d :=
  eqToIso (leftZhangTwistFunctor_obj_gradedAutTwistObj_shift 𝒜 σ hσ M d)

private noncomputable def extTargetIsoLinearEquiv {C : Type*} [Category C] [Abelian C]
    [Linear k C] [HasExt.{u} C] (X : C) {Y Y' : C} (e : Y ≅ Y') (n : ℕ) :
    Ext.{u} X Y n ≃ₗ[k] Ext.{u} X Y' n :=
  { (Ext.mk₀ e.hom).postcompOfLinear k X (add_zero n) with
    invFun := (Ext.mk₀ e.inv).postcompOfLinear k X (add_zero n)
    left_inv := fun α ↦ by
      change (α.comp (Ext.mk₀ e.hom) (add_zero n)).comp (Ext.mk₀ e.inv) (add_zero n) = α
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id]
    right_inv := fun α ↦ by
      change (α.comp (Ext.mk₀ e.inv) (add_zero n)).comp (Ext.mk₀ e.hom) (add_zero n) = α
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id] }

/-- Decomposition of ordinary self-extensions of `F_σ M` over `B^σ` as the direct sum over `d : ℤ`
of graded extension groups `Ext_{B-gr}^n(M, ^{σ^d} M(d))`. -/
noncomputable def extLeftZhangTwistSelfEquiv [FiniteDimensional k B]
    (M : TauCeti.GradedModuleCat.{u} 𝒜) [Module.Finite B M] (n : ℕ) :
    Ext.{u}
        (TauCeti.GradedModuleCat.toModuleCat.obj ((leftZhangTwistFunctor 𝒜 σ hσ).obj M))
        (TauCeti.GradedModuleCat.toModuleCat.obj ((leftZhangTwistFunctor 𝒜 σ hσ).obj M)) n ≃ₗ[k]
      ⨁ d : ℤ, Ext.{u} M
        (leftTwistPaperShift (gradedAutTwistObj 𝒜 (σ ^ d) (zpow_mem_of_mem 𝒜 σ hσ d) M) d) n :=
  let FM := (leftZhangTwistFunctor 𝒜 σ hσ).obj M
  let eForget := (TauCeti.GradedModuleCat.gradedExtForgetEquiv FM FM n).symm
  let eNeg := DirectSum.lequivCongrLeft k (Equiv.neg ℤ)
    (M := TauCeti.GradedExt.{u} (TauCeti.GradedModuleCat.shift (leftZhangTwistPiece 𝒜 σ hσ))
      FM FM n)
  let eSummand : ∀ d : ℤ,
      TauCeti.GradedExt.{u} (TauCeti.GradedModuleCat.shift (leftZhangTwistPiece 𝒜 σ hσ))
        FM FM n ((Equiv.neg ℤ).symm d) ≃ₗ[k]
      Ext.{u} M
        (leftTwistPaperShift (gradedAutTwistObj 𝒜 (σ ^ d) (zpow_mem_of_mem 𝒜 σ hσ d) M) d) n :=
    fun d ↦
      let iso1 : ((TauCeti.GradedModuleCat.shift (leftZhangTwistPiece 𝒜 σ hσ)) ^
          ((Equiv.neg ℤ).symm d)).functor.obj FM ≅ leftTwistPaperShift FM d :=
        (TauCeti.GradedModuleCat.shiftPowIso (leftZhangTwistPiece 𝒜 σ hσ) (-d)).app FM
      let iso2 : leftTwistPaperShift FM d ≅
          (leftZhangTwistFunctor 𝒜 σ hσ).obj
            (leftTwistPaperShift (gradedAutTwistObj 𝒜 (σ ^ d) (zpow_mem_of_mem 𝒜 σ hσ d) M) d) :=
        (leftZhangTwistShiftIso 𝒜 σ hσ M d).symm
      (extTargetIsoLinearEquiv (k := k) FM (iso1 ≪≫ iso2) n).trans
        (TauCeti.extLinearEquivOfEquivalence k (leftZhangTwistEquivalence 𝒜 σ hσ) M
          (leftTwistPaperShift (gradedAutTwistObj 𝒜 (σ ^ d) (zpow_mem_of_mem 𝒜 σ hσ d) M) d)
          n).symm
  eForget.trans (eNeg.trans (DirectSum.congrLinearEquiv eSummand))

/-- If `Ext_B^n(M, M) = 0` for all `n ∈ S` and `^{σ^d} M ≅ M` as ordinary `B`-modules for every
`d : ℤ`, then `Ext_{B^σ}^n(F_σ M, F_σ M) = 0` for all `n ∈ S`. -/
theorem subsingleton_ext_leftZhangTwist_of_twist_iso [FiniteDimensional k B]
    (M : TauCeti.GradedModuleCat.{u} 𝒜) [Module.Finite B M] (S : Set ℕ)
    (hExt : ∀ n ∈ S,
      Subsingleton (Ext.{u} (TauCeti.GradedModuleCat.toModuleCat.obj M)
        (TauCeti.GradedModuleCat.toModuleCat.obj M) n))
    (htwist : ∀ d : ℤ,
      Nonempty ((algAutTwistFunctor (σ ^ d)).obj (TauCeti.GradedModuleCat.toModuleCat.obj M) ≅
        TauCeti.GradedModuleCat.toModuleCat.obj M)) :
    ∀ n ∈ S,
      Subsingleton (Ext.{u}
        (TauCeti.GradedModuleCat.toModuleCat.obj ((leftZhangTwistFunctor 𝒜 σ hσ).obj M))
        (TauCeti.GradedModuleCat.toModuleCat.obj ((leftZhangTwistFunctor 𝒜 σ hσ).obj M)) n) := by
  have _ : IsNoetherianRing B := isNoetherian_of_tower k (isNoetherian_iff.mpr inferInstance)
  intro n hn
  have hsum_sub : ∀ d : ℤ,
      Subsingleton (Ext.{u} M
        (leftTwistPaperShift (gradedAutTwistObj 𝒜 (σ ^ d) (zpow_mem_of_mem 𝒜 σ hσ d) M) d) n) := by
    intro d
    let Nd := gradedAutTwistObj 𝒜 (σ ^ d) (zpow_mem_of_mem 𝒜 σ hσ d) M
    obtain ⟨ed⟩ := htwist d
    let isoOrd : TauCeti.GradedModuleCat.toModuleCat.obj Nd ≅
        TauCeti.GradedModuleCat.toModuleCat.obj M :=
      toModuleCatGradedAutTwistObjIso 𝒜 (σ ^ d) (zpow_mem_of_mem 𝒜 σ hσ d) M ≪≫ ed
    have hSubM : Subsingleton (Ext.{u} (TauCeti.GradedModuleCat.toModuleCat.obj M)
        (TauCeti.GradedModuleCat.toModuleCat.obj M) n) := hExt n hn
    have hSubOrd : Subsingleton (Ext.{u} (TauCeti.GradedModuleCat.toModuleCat.obj M)
        (TauCeti.GradedModuleCat.toModuleCat.obj Nd) n) :=
      @Function.Injective.subsingleton _ _
        (extTargetIsoLinearEquiv (k := k) (TauCeti.GradedModuleCat.toModuleCat.obj M) isoOrd n)
        (extTargetIsoLinearEquiv (k := k) (TauCeti.GradedModuleCat.toModuleCat.obj M) isoOrd
          n).injective hSubM
    have hSubDS : Subsingleton (⨁ j : ℤ,
        TauCeti.GradedExt.{u} (TauCeti.GradedModuleCat.shift 𝒜) M Nd n j) :=
      @Function.Injective.subsingleton _ _
        (TauCeti.GradedModuleCat.gradedExtForgetEquiv M Nd n)
        (TauCeti.GradedModuleCat.gradedExtForgetEquiv M Nd n).injective hSubOrd
    have hCompInj : Function.Injective
        (DirectSum.lof k ℤ
          (TauCeti.GradedExt.{u} (TauCeti.GradedModuleCat.shift 𝒜) M Nd n) (-d)) := by
      intro x y hxy
      simpa using congr_arg (fun s ↦ s (-d)) hxy
    have hSubGr : Subsingleton
        (TauCeti.GradedExt.{u} (TauCeti.GradedModuleCat.shift 𝒜) M Nd n (-d)) :=
      @Function.Injective.subsingleton _ _ _ hCompInj hSubDS
    exact @Function.Injective.subsingleton _ _
      (extTargetIsoLinearEquiv (k := k) M
        ((TauCeti.GradedModuleCat.shiftPowIso 𝒜 (-d)).app Nd).symm n)
      (extTargetIsoLinearEquiv (k := k) M
        ((TauCeti.GradedModuleCat.shiftPowIso 𝒜 (-d)).app Nd).symm n).injective hSubGr
  have hAllDS : Subsingleton
      (⨁ d : ℤ, Ext.{u} M
        (leftTwistPaperShift (gradedAutTwistObj 𝒜 (σ ^ d) (zpow_mem_of_mem 𝒜 σ hσ d) M) d) n) :=
    ⟨fun x y ↦ DFinsupp.ext fun d ↦ @Subsingleton.elim _ (hsum_sub d) (x d) (y d)⟩
  exact @Function.Injective.subsingleton _ _
    (extLeftZhangTwistSelfEquiv 𝒜 σ hσ M n)
    (extLeftZhangTwistSelfEquiv 𝒜 σ hσ M n).injective hAllDS

/-- Transport of ordinary self-extension vanishing and ordinary projectivity across the left Zhang
twist `F_σ` when `M` is invariant as an ordinary `B`-module under all powers `σ ^ d`. -/
theorem transport_leftZhangTwist_ext_and_projective [FiniteDimensional k B]
    (M : TauCeti.GradedModuleCat.{u} 𝒜) [Module.Finite B M] (S : Set ℕ)
    (hExt : ∀ n ∈ S,
      Subsingleton (Ext.{u} (TauCeti.GradedModuleCat.toModuleCat.obj M)
        (TauCeti.GradedModuleCat.toModuleCat.obj M) n))
    (htwist : ∀ d : ℤ,
      Nonempty ((algAutTwistFunctor (σ ^ d)).obj (TauCeti.GradedModuleCat.toModuleCat.obj M) ≅
        TauCeti.GradedModuleCat.toModuleCat.obj M)) :
    (∀ n ∈ S,
      Subsingleton (Ext.{u}
        (TauCeti.GradedModuleCat.toModuleCat.obj ((leftZhangTwistFunctor 𝒜 σ hσ).obj M))
        (TauCeti.GradedModuleCat.toModuleCat.obj ((leftZhangTwistFunctor 𝒜 σ hσ).obj M)) n)) ∧
    (Projective (TauCeti.GradedModuleCat.toModuleCat.obj ((leftZhangTwistFunctor 𝒜 σ hσ).obj M)) ↔
      Projective (TauCeti.GradedModuleCat.toModuleCat.obj M)) :=
  ⟨subsingleton_ext_leftZhangTwist_of_twist_iso 𝒜 σ hσ M S hExt htwist,
    projective_toModuleCat_leftZhangTwist_iff 𝒜 σ hσ M⟩

end WithSigma

end ShiftTwistAndExt

end Papers.arxiv_2609_24007

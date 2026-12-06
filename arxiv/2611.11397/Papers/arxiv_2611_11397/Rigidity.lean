module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruyong Feng, "Inverse problem in difference
   Galois theory", arXiv:2611.11397 (v1), https://arxiv.org/abs/2611.11397. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.DiscreteValuationRing.NonarchimedeanNorm.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Papers.arxiv_2611_11397.Defs
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Rigidity of Rational Difference-Invariant Lines and the Coefficient-Group Criterion

This module formalizes Section 2 of Ruyong Feng's *Inverse problem in difference Galois theory*:
- finite evaluation `evalMatrix`, `evalGL`, and the characterization of the coefficient group
  $T_A$ as the Zariski closure of $\{A(a) : a \in C \setminus \mathcal{P}(A)\}$
  (`coeffGroupHopfIdeal_eq_vanishingIdeal`, citing van der Put--Singer Prop. 3.2(1));
- functorial control of finite poles, the first jet at infinity, and semisimplicity under
  algebraic representations (`poleSet_repMatrix_subset`, `hasZeroFirstJetAtInfty_repMatrix`,
  `isSemisimple_repMatrix`);
- general Lemma 2.3(i) for an arbitrary additive valuation and discrete valuation ring
  (`vecAddVal`, `vecAddVal_smul`, `vecAddVal_mulVec_of_gl`,
  `IsDiscreteValuationRing.dvrAddValInt`, `dvrAddValInt_integers`,
  `dvr_vecAddVal_smul`, `dvr_vecAddVal_mulVec_of_gl`), and its specialization to
  $\mathcal{O}_s = C[x]_{(x-s)}$ (`orderAtAddVal`, `orderAtAddVal_eq_dvrAddValInt`,
  `orderAtVec`, `orderAtVec_smul`, `orderAtVec_mulVec_of_gl_localRingAt`), together with
  Lemma 2.3(ii) (`exists_primitive_generator`, `primitive_generator_unique`);
- the rigidity theorem for rational difference-invariant lines (`rigidity`);
- the $\mathrm{GL}_2$ non-semisimple counterexample (`example_glTwo_nonconstant_line`) and the
  translation-invariant formulation of $1 \notin \mathrm{span}_{\mathbb{Q}} \mathcal{P}(A)$
  (`remark_translation_invariant_iff`);
- the coefficient-group criterion (`no_proper_gauge_of_rigidity`, `criterion`).
-/

namespace Papers.arxiv_2611_11397

public section

universe u

open CategoryTheory WithConv
open scoped TensorProduct MatrixGroups

/-! ### Finite Evaluation and Coefficient Group $T_A$ -/

/-- Entrywise evaluation of a matrix over $C(x)$ at $s \in C$, defined via `num.eval s /
denom.eval s`. On entries regular at $s$, this coincides with `localEvalHom s`. -/
noncomputable def evalMatrix {C : Type*} [Field C] {n : ℕ} (s : C)
    (A : Matrix (Fin n) (Fin n) (RatFunc C)) : Matrix (Fin n) (Fin n) C :=
  fun i j ↦ (A i j).num.eval s / (A i j).denom.eval s

theorem evalMatrix_apply {C : Type*} [Field C] {n : ℕ} (s : C)
    (A : Matrix (Fin n) (Fin n) (RatFunc C)) (i j : Fin n) :
    evalMatrix s A i j = (A i j).num.eval s / (A i j).denom.eval s := by rfl

private lemma hasNoPoleAt_of_notMem_poleSet {C : Type*} [Field C] {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin n) (RatFunc C)} {s : C} (hs : s ∉ poleSet A) :
    (∀ i j : Fin n, HasNoPoleAt s ((A : Matrix (Fin n) (Fin n) (RatFunc C)) i j)) ∧
    (∀ i j : Fin n, HasNoPoleAt s ((↑A⁻¹ : Matrix (Fin n) (Fin n) (RatFunc C)) i j)) := by
  rw [mem_poleSet_iff] at hs
  push Not at hs
  exact ⟨fun i j ↦ (hs i j).1, fun i j ↦ (hs i j).2⟩

/-- Lift a matrix in `GL_n(C(x))` without poles at `s` (for itself or its inverse) to
`GL_n(localRingAt C s)`. -/
noncomputable def liftGLLocalRingAt {C : Type*} [Field C] {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin n) (RatFunc C)} {s : C} (hs : s ∉ poleSet A) :
    Matrix.GeneralLinearGroup (Fin n) (localRingAt C s) :=
  have hreg := hasNoPoleAt_of_notMem_poleSet hs
  let V : Matrix (Fin n) (Fin n) (localRingAt C s) :=
    fun i j ↦ ⟨(A : Matrix (Fin n) (Fin n) (RatFunc C)) i j,
      (mem_localRingAt).mpr (hreg.1 i j)⟩
  let W : Matrix (Fin n) (Fin n) (localRingAt C s) :=
    fun i j ↦ ⟨(↑A⁻¹ : Matrix (Fin n) (Fin n) (RatFunc C)) i j,
      (mem_localRingAt).mpr (hreg.2 i j)⟩
  { val := V
    inv := W
    val_inv := by
      apply Matrix.ext
      intro i j
      apply Subtype.ext
      change (localRingAt C s).val ((V * W) i j) =
        (localRingAt C s).val ((1 : Matrix (Fin n) (Fin n) (localRingAt C s)) i j)
      rw [Matrix.mul_apply, map_sum]
      have hV : ∀ x y, (localRingAt C s).val (V x y) =
          (A : Matrix (Fin n) (Fin n) (RatFunc C)) x y :=
        fun _ _ ↦ rfl
      have hW : ∀ x y, (localRingAt C s).val (W x y) =
          (↑A⁻¹ : Matrix (Fin n) (Fin n) (RatFunc C)) x y :=
        fun _ _ ↦ rfl
      simp only [map_mul, hV, hW]
      have h1 : (localRingAt C s).val ((1 : Matrix (Fin n) (Fin n) (localRingAt C s)) i j) =
          (1 : Matrix (Fin n) (Fin n) (RatFunc C)) i j := by
        rw [Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      rw [h1]
      have hmul : (A : Matrix (Fin n) (Fin n) (RatFunc C)) *
          (↑A⁻¹ : Matrix (Fin n) (Fin n) (RatFunc C)) = 1 := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.GeneralLinearGroup.coe_one]
      have hij := congrFun (congrFun hmul i) j
      simpa only [Matrix.mul_apply] using hij
    inv_val := by
      apply Matrix.ext
      intro i j
      apply Subtype.ext
      change (localRingAt C s).val ((W * V) i j) =
        (localRingAt C s).val ((1 : Matrix (Fin n) (Fin n) (localRingAt C s)) i j)
      rw [Matrix.mul_apply, map_sum]
      have hV : ∀ x y, (localRingAt C s).val (V x y) =
          (A : Matrix (Fin n) (Fin n) (RatFunc C)) x y :=
        fun _ _ ↦ rfl
      have hW : ∀ x y, (localRingAt C s).val (W x y) =
          (↑A⁻¹ : Matrix (Fin n) (Fin n) (RatFunc C)) x y :=
        fun _ _ ↦ rfl
      simp only [map_mul, hV, hW]
      have h1 : (localRingAt C s).val ((1 : Matrix (Fin n) (Fin n) (localRingAt C s)) i j) =
          (1 : Matrix (Fin n) (Fin n) (RatFunc C)) i j := by
        rw [Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      rw [h1]
      have hmul : (↑A⁻¹ : Matrix (Fin n) (Fin n) (RatFunc C)) *
          (A : Matrix (Fin n) (Fin n) (RatFunc C)) = 1 := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.GeneralLinearGroup.coe_one]
      have hij := congrFun (congrFun hmul i) j
      simpa only [Matrix.mul_apply] using hij }

lemma map_liftGLLocalRingAt {C : Type*} [Field C] {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin n) (RatFunc C)} {s : C} (hs : s ∉ poleSet A) :
    Matrix.GeneralLinearGroup.map ((localRingAt C s).val : localRingAt C s →+* RatFunc C)
      (liftGLLocalRingAt hs) = A := by
  ext i j
  rfl

/-- Evaluation of $A \in \mathrm{GL}_n(C(x))$ at a non-singular point $s \notin \mathcal{P}(A)$,
returning an element of $\mathrm{GL}_n(C)$. -/
noncomputable def evalGL {C : Type*} [Field C] {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin n) (RatFunc C)} (s : C) (hs : s ∉ poleSet A) :
    Matrix.GeneralLinearGroup (Fin n) C :=
  Matrix.GeneralLinearGroup.map (localEvalHom s : localRingAt C s →+* C) (liftGLLocalRingAt hs)

@[simp]
theorem coe_evalGL {C : Type*} [Field C] {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin n) (RatFunc C)} (s : C) (hs : s ∉ poleSet A) :
    (evalGL s hs : Matrix (Fin n) (Fin n) C) =
      evalMatrix s (A : Matrix (Fin n) (Fin n) (RatFunc C)) := by
  ext i j
  simp [evalGL, evalMatrix, liftGLLocalRingAt]

private lemma mapValue_liftGLLocalRingAt {C : Type u} [Field C] {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin n) (RatFunc C)} {s : C} (hs : s ∉ poleSet A) :
    AlgHom.mapValue (H := TauCeti.GeneralLinear.coordinateHopfAlgebra C n)
        (localRingAt C s).val ((TauCeti.GeneralLinear.pointsMulEquiv n).symm
          (liftGLLocalRingAt hs)) =
      (TauCeti.GeneralLinear.pointsMulEquiv n).symm A := by
  rw [TauCeti.GeneralLinear.mapValue_pointsMulEquiv_symm_apply, map_liftGLLocalRingAt hs]

private lemma mapValue_eval_liftGLLocalRingAt {C : Type u} [Field C] {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin n) (RatFunc C)} {s : C} (hs : s ∉ poleSet A) :
    AlgHom.mapValue (H := TauCeti.GeneralLinear.coordinateHopfAlgebra C n)
        (localEvalHom s) ((TauCeti.GeneralLinear.pointsMulEquiv n).symm
          (liftGLLocalRingAt hs)) =
      (TauCeti.GeneralLinear.pointsMulEquiv n).symm (evalGL s hs) := by
  rw [TauCeti.GeneralLinear.mapValue_pointsMulEquiv_symm_apply]
  rfl

/-- Characterization of the coefficient group $T_A$ by generating values
(van der Put--Singer, Proposition 3.2(1)): for $A \in \mathrm{GL}_n(C(x))$ with $C$ infinite,
the defining Hopf ideal of $T_A$ equals the vanishing ideal of the subgroup generated by
$\{A(a) : a \in C \setminus \mathcal{P}(A)\}$. -/
theorem coeffGroupHopfIdeal_eq_vanishingIdeal {C : Type u} [Field C] [Infinite C] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) (RatFunc C)) :
    coeffGroupHopfIdeal A =
      TauCeti.HopfIdeal.vanishingIdeal
        (Subgroup.closure (Set.range fun a : {a : C // a ∉ poleSet A} ↦
          (TauCeti.GeneralLinear.pointsMulEquiv n).symm (evalGL a.1 a.2))) := by
  set S : Subgroup (WithConv (TauCeti.GeneralLinear.coordinateHopfAlgebra C n →ₐ[C] C)) :=
    Subgroup.closure (Set.range fun a : {a : C // a ∉ poleSet A} ↦
      (TauCeti.GeneralLinear.pointsMulEquiv n).symm (evalGL a.1 a.2))
  apply le_antisymm
  · rw [TauCeti.HopfIdeal.le_vanishingIdeal_iff, Subgroup.closure_le]
    rintro _ ⟨⟨s, hs⟩, rfl⟩
    rw [SetLike.mem_coe, TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx
    have hA : ((TauCeti.GeneralLinear.pointsMulEquiv n).symm A).ofConv x = 0 :=
      (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp
        (mem_quotientPointsSubgroup_coeffGroupHopfIdeal A) x hx
    rw [← mapValue_liftGLLocalRingAt hs, AlgHom.mapValue_apply, WithConv.ofConv_toConv,
      AlgHom.comp_apply] at hA
    have hloc : ((TauCeti.GeneralLinear.pointsMulEquiv n).symm
        (liftGLLocalRingAt hs)).ofConv x = 0 :=
      Subtype.ext hA
    change ((TauCeti.GeneralLinear.pointsMulEquiv n).symm (evalGL s hs)).ofConv x = 0
    rw [← mapValue_eval_liftGLLocalRingAt hs, AlgHom.mapValue_apply, WithConv.ofConv_toConv,
      AlgHom.comp_apply, hloc, map_zero]
  · refine le_coeffGroupHopfIdeal_of_mem ?_
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx
    set f : RatFunc C := ((TauCeti.GeneralLinear.pointsMulEquiv n).symm A).ofConv x
    have hroot : ∀ s : C, s ∉ poleSet A → f.num.eval s = 0 := by
      intro s hs
      have hloc_eq : f = (localRingAt C s).val
          (((TauCeti.GeneralLinear.pointsMulEquiv n).symm
            (liftGLLocalRingAt hs)).ofConv x) := by
        dsimp only [f]
        rw [← mapValue_liftGLLocalRingAt hs, AlgHom.mapValue_apply, WithConv.ofConv_toConv,
          AlgHom.comp_apply]
      set fl : localRingAt C s :=
        ((TauCeti.GeneralLinear.pointsMulEquiv n).symm (liftGLLocalRingAt hs)).ofConv x
      have hf_reg : f.denom.eval s ≠ 0 := by
        rw [← hasNoPoleAt_iff, ← mem_localRingAt, hloc_eq]
        exact fl.2
      have hev0 : localEvalHom s fl = 0 := by
        have hxS : ((TauCeti.GeneralLinear.pointsMulEquiv n).symm
            (evalGL s hs)).ofConv x = 0 :=
          (TauCeti.HopfIdeal.mem_vanishingIdeal S x).mp hx
            ⟨_, Subgroup.subset_closure ⟨⟨s, hs⟩, rfl⟩⟩
        rw [← mapValue_eval_liftGLLocalRingAt hs, AlgHom.mapValue_apply, WithConv.ofConv_toConv,
          AlgHom.comp_apply] at hxS
        exact hxS
      have hev_eq : localEvalHom s fl = f.num.eval s / f.denom.eval s := by
        rw [localEvalHom_apply]
        congr 1
        · exact congrArg (fun g : RatFunc C ↦ g.num.eval s) hloc_eq.symm
        · exact congrArg (fun g : RatFunc C ↦ g.denom.eval s) hloc_eq.symm
      rw [hev_eq, div_eq_zero_iff] at hev0
      exact hev0.resolve_right hf_reg
    have hinf : ((poleSet A : Set C)ᶜ).Infinite :=
      (Finset.finite_toSet (poleSet A)).infinite_compl
    have hnum0 : f.num = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono ?_)
      intro s hs
      exact Polynomial.IsRoot.def.mpr (hroot s (by simpa using hs))
    rw [← RatFunc.num_div_denom f, hnum0, map_zero, zero_div]

/-! ### Functorial Control of Singularities, First Jet at Infinity, and Semisimplicity -/

/-- The representation matrix $\rho(g) \in \mathrm{GL}_m(S)$ of a subgroup point $g \in G(S)$
with respect to a $C$-basis `b` of a finite-dimensional comodule $V$. -/
noncomputable def repMatrix {C : Type u} [Field C] {n m : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    {V : Type*} [AddCommGroup V] [Module C V]
    [TauCeti.Comodule C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) V]
    (b : Module.Basis (Fin m) C V) {S : CommAlgCat.{u} C}
    (g : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I S) :
    Matrix.GeneralLinearGroup (Fin m) S :=
  TauCeti.GeneralLinear.pointsMulEquiv m
    (BialgHom.mapDomain (TauCeti.Comodule.coordinateBialgHom b) (liftSubgroupPoint I g))

@[simp]
theorem coe_repMatrix_apply {C : Type u} [Field C] {n m : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    {V : Type*} [AddCommGroup V] [Module C V]
    [TauCeti.Comodule C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) V]
    (b : Module.Basis (Fin m) C V) {S : CommAlgCat.{u} C}
    (g : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I S) (i j : Fin m) :
    (repMatrix I b g : Matrix (Fin m) (Fin m) S) i j =
      (liftSubgroupPoint I g).ofConv
        (TauCeti.Comodule.coefficientMatrix
          (C := TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) b i j) := by
  dsimp only [repMatrix]
  rw [BialgHom.mapDomain_apply]
  have h := congrFun (congrFun
    (AlgHom.pointsMulEquiv_comp_coordinateBialgHom (liftSubgroupPoint I g).ofConv b) i) j
  simpa only [Matrix.map_apply] using h

private lemma liftSubgroupPoint_mapValue {C : Type u} [Field C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    {S T : CommAlgCat.{u} C} (φ : S ⟶ T)
    (g : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I S)
    (hg' : AlgHom.mapValue φ.hom g.1 ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I T) :
    liftSubgroupPoint I ⟨AlgHom.mapValue φ.hom g.1, hg'⟩ =
      AlgHom.mapValue φ.hom (liftSubgroupPoint I g) := by
  apply TauCeti.CommHopfAlgCat.quotientPointsHom_injective
  rw [quotientPointsHom_liftSubgroupPoint]
  apply WithConv.ofConv_injective
  ext x
  rw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply, WithConv.ofConv_toConv, AlgHom.comp_apply,
    AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply]
  have hS := congrArg (fun p : WithConv
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n →ₐ[C] S) ↦ p.ofConv x)
    (quotientPointsHom_liftSubgroupPoint I g)
  rw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply, WithConv.ofConv_toConv,
    AlgHom.comp_apply] at hS
  rw [← hS, AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply]

private lemma repMatrix_mapValue {C : Type u} [Field C] {n m : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    {V : Type*} [AddCommGroup V] [Module C V]
    [TauCeti.Comodule C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) V]
    (b : Module.Basis (Fin m) C V) {S T : CommAlgCat.{u} C} (φ : S ⟶ T)
    (g : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I S)
    (g' : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I T)
    (hg' : g'.1 = AlgHom.mapValue φ.hom g.1) :
    repMatrix I b g' = Matrix.GeneralLinearGroup.map (φ.hom : S →+* T) (repMatrix I b g) := by
  dsimp only [repMatrix]
  rw [← TauCeti.GeneralLinear.pointsMulEquiv_mapValue]
  congr 1
  apply WithConv.ofConv_injective
  ext z
  have hlift : liftSubgroupPoint I g' = AlgHom.mapValue φ.hom (liftSubgroupPoint I g) := by
    have heq : g' = ⟨AlgHom.mapValue φ.hom g.1, hg' ▸ g'.2⟩ := Subtype.ext hg'
    rw [heq]
    exact liftSubgroupPoint_mapValue I φ g _
  simp only [BialgHom.mapDomain_apply, AlgHom.mapValue_apply, WithConv.ofConv_toConv,
    AlgHom.comp_apply, hlift]

private lemma liftSubgroupPoint_of_injective_mapValue {C : Type u} [Field C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    {S T : CommAlgCat.{u} C} (φ : S ⟶ T) (hφ : Function.Injective φ.hom)
    (g : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I T)
    (g_S : WithConv (TauCeti.GeneralLinear.coordinateHopfAlgebra C n →ₐ[C] S))
    (hgS : AlgHom.mapValue φ.hom g_S = g.1) :
    g_S ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I S := by
  rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro x hx
  apply hφ
  rw [map_zero]
  have hmem := (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp g.2 x hx
  rw [← hgS, AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply] at hmem
  exact hmem

/-- **Lemma 2.2(1)** (`\label{result_original_2_2}`): Every finite singularity of $\rho(A)$ is a
finite singularity of $A$, i.e. $\mathcal{P}(\rho(A)) \subseteq \mathcal{P}(A)$. -/
theorem poleSet_repMatrix_subset {C : Type u} [Field C] {n m : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (A : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C)))
    {V : Type*} [AddCommGroup V] [Module C V]
    [TauCeti.Comodule C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) V]
    (b : Module.Basis (Fin m) C V) :
    poleSet (repMatrix I b A) ⊆ poleSet (TauCeti.GeneralLinear.pointsMulEquiv n A.1) := by
  intro s hs
  by_contra hns
  rw [mem_poleSet_iff] at hs
  let φ : CommAlgCat.of C (localRingAt C s) ⟶ CommAlgCat.of C (RatFunc C) :=
    CommAlgCat.ofHom (localRingAt C s).val
  have hp : (TauCeti.GeneralLinear.pointsMulEquiv n).symm (liftGLLocalRingAt hns) ∈
      TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I
        (CommAlgCat.of C (localRingAt C s)) :=
    liftSubgroupPoint_of_injective_mapValue I φ Subtype.val_injective A _
      ((mapValue_liftGLLocalRingAt hns).trans
        (MulEquiv.symm_apply_apply (TauCeti.GeneralLinear.pointsMulEquiv n) A.1))
  let A_loc : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I
      (CommAlgCat.of C (localRingAt C s)) := ⟨_, hp⟩
  have hmap : repMatrix I b A =
      Matrix.GeneralLinearGroup.map (φ.hom : localRingAt C s →+* RatFunc C)
        (repMatrix I b A_loc) :=
    repMatrix_mapValue I b φ A_loc A
      ((mapValue_liftGLLocalRingAt hns).trans
        (MulEquiv.symm_apply_apply (TauCeti.GeneralLinear.pointsMulEquiv n) A.1)).symm
  rcases hs with ⟨i, j, hij | hij⟩
  · apply hij
    rw [hmap]
    exact (mem_localRingAt).mp
      ((repMatrix I b A_loc : Matrix (Fin m) (Fin m) (localRingAt C s)) i j).2
  · apply hij
    have hinv : (repMatrix I b A)⁻¹ =
        Matrix.GeneralLinearGroup.map (φ.hom : localRingAt C s →+* RatFunc C)
          (repMatrix I b A_loc)⁻¹ := by
      rw [hmap, map_inv]
    rw [hinv]
    exact (mem_localRingAt).mp
      ((↑(repMatrix I b A_loc)⁻¹ : Matrix (Fin m) (Fin m) (localRingAt C s)) i j).2

lemma mem_inftySubring_of_isOrderMinusTwo {C : Type*} [Field C] {f : RatFunc C}
    (hf : IsOrderMinusTwo f) : f ∈ inftySubring C := by
  rw [isOrderMinusTwo_iff] at hf
  rw [mem_inftySubring]
  exact hf.trans (WithZero.coe_le_coe.mpr (by decide))

lemma inftyValuation_X_inv {C : Type*} [Field C] :
    @RatFunc.inftyValuation C _ (Classical.decEq _) (RatFunc.X : RatFunc C)⁻¹ =
      WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
  rw [← one_div]
  exact @RatFunc.inftyValuation.X_inv C _ (Classical.decEq _)

private noncomputable def uInfty (C : Type*) [Field C] : inftySubring C :=
  ⟨(RatFunc.X : RatFunc C)⁻¹, by
    rw [mem_inftySubring, inftyValuation_X_inv]
    exact WithZero.coe_le_coe.mpr (by decide)⟩

private lemma uInfty_val (C : Type*) [Field C] :
    (uInfty C : RatFunc C) = (RatFunc.X : RatFunc C)⁻¹ := rfl

private lemma isOrderMinusTwo_iff_mem_ideal_uInftySq {C : Type*} [Field C]
    {f : RatFunc C} (hf : f ∈ inftySubring C) :
    IsOrderMinusTwo f ↔
      (⟨f, hf⟩ : inftySubring C) ∈ Ideal.span {uInfty C ^ 2} := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  rw [isOrderMinusTwo_iff, Ideal.mem_span_singleton]
  constructor
  · intro hord
    have hmul : f * (RatFunc.X : RatFunc C) ^ 2 ∈ inftySubring C := by
      rw [mem_inftySubring, map_mul, map_pow, RatFunc.inftyValuation.X]
      calc RatFunc.inftyValuation C f *
            (WithZero.coe (Multiplicative.ofAdd (1 : ℤ))) ^ 2
          ≤ WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) *
              (WithZero.coe (Multiplicative.ofAdd (1 : ℤ))) ^ 2 :=
            mul_le_mul_of_nonneg_right hord bot_le
        _ = 1 := by
            rw [← WithZero.coe_pow, ← WithZero.coe_mul]
            rfl
    refine ⟨⟨f * (RatFunc.X : RatFunc C) ^ 2, hmul⟩, ?_⟩
    apply Subtype.ext
    change f = (uInfty C : RatFunc C) ^ 2 * (f * (RatFunc.X : RatFunc C) ^ 2)
    rw [uInfty_val, inv_pow, mul_comm ((RatFunc.X ^ 2)⁻¹), mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 RatFunc.X_ne_zero), mul_one]
  · rintro ⟨g, hg⟩
    have hfg : f = (uInfty C : RatFunc C) ^ 2 * g.1 := congrArg Subtype.val hg
    rw [hfg, uInfty_val, map_mul, map_pow, inftyValuation_X_inv]
    have hg_le : RatFunc.inftyValuation C g.1 ≤ 1 := mem_inftySubring.mp g.2
    calc (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ 2 *
          RatFunc.inftyValuation C g.1
        ≤ (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hg_le bot_le
      _ = WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) := by
          rw [mul_one, ← WithZero.coe_pow]
          rfl

lemma inftyValuation_add_eq_of_lt {C : Type*} [Field C] {a b : RatFunc C}
    (ha : @RatFunc.inftyValuation C _ (Classical.decEq _) a = 1)
    (hb : @RatFunc.inftyValuation C _ (Classical.decEq _) b < 1) :
    @RatFunc.inftyValuation C _ (Classical.decEq _) (a + b) = 1 := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  have hba : RatFunc.inftyValuation C b < RatFunc.inftyValuation C a := ha ▸ hb
  exact ((RatFunc.inftyValuation C).map_add_eq_of_lt_left hba).trans ha

private lemma isUnit_of_inftyValuation_eq_one {C : Type*} [Field C] {z : RatFunc C}
    (hz : @RatFunc.inftyValuation C _ (Classical.decEq _) z = 1) :
    IsUnit (⟨z, mem_inftySubring.mpr hz.le⟩ : inftySubring C) := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hz
    exact zero_ne_one hz
  have hinv : z⁻¹ ∈ inftySubring C := by
    rw [mem_inftySubring, map_inv₀, hz, inv_one]
  refine isUnit_iff_exists_inv.mpr ⟨⟨z⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hz0)⟩

/-- **Lemma 2.2(2)** (`\label{result_original_2_2}`): Vanishing of the first-order term at infinity
is preserved by every finite-dimensional algebraic representation: if $A(x) = h + O(x^{-2})$,
then $\rho(A(x)) = \rho(h) + O(x^{-2})$. -/
theorem hasZeroFirstJetAtInfty_repMatrix {C : Type u} [Field C] {n m : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (A : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C)))
    (h : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C C))
    (hjet : HasZeroFirstJetAtInfty
      (TauCeti.GeneralLinear.pointsMulEquiv n A.1 : Matrix (Fin n) (Fin n) (RatFunc C))
      (TauCeti.GeneralLinear.pointsMulEquiv n h.1 : Matrix (Fin n) (Fin n) C))
    {V : Type*} [AddCommGroup V] [Module C V]
    [TauCeti.Comodule C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) V]
    (b : Module.Basis (Fin m) C V) :
    HasZeroFirstJetAtInfty
      (repMatrix I b A : Matrix (Fin m) (Fin m) (RatFunc C))
      (repMatrix I b h : Matrix (Fin m) (Fin m) C) := by
  rw [hasZeroFirstJetAtInfty_iff] at hjet
  let A_mat := (TauCeti.GeneralLinear.pointsMulEquiv n A.1 : Matrix (Fin n) (Fin n) (RatFunc C))
  let h_mat := (TauCeti.GeneralLinear.pointsMulEquiv n h.1 : Matrix (Fin n) (Fin n) C)
  have hA_mem : ∀ i j : Fin n, A_mat i j ∈ inftySubring C := fun i j ↦ by
    have hsub := mem_inftySubring_of_isOrderMinusTwo (hjet i j)
    have hc : RatFunc.C (h_mat i j) ∈ inftySubring C := by
      rw [← RatFunc.algebraMap_eq_C]
      exact (inftySubring C).algebraMap_mem (h_mat i j)
    have hadd := add_mem hsub hc
    simpa only [A_mat, h_mat, sub_add_cancel] using hadd
  let B_inf : Matrix (Fin n) (Fin n) (inftySubring C) := fun i j ↦ ⟨A_mat i j, hA_mem i j⟩
  let h_inf : Matrix (Fin n) (Fin n) (inftySubring C) :=
    h_mat.map (algebraMap C (inftySubring C))
  let J : Ideal (inftySubring C) := Ideal.span {uInfty C ^ 2}
  let π : CommAlgCat.of C (inftySubring C) ⟶ CommAlgCat.of C (inftySubring C ⧸ J) :=
    CommAlgCat.ofHom (Ideal.Quotient.mkₐ C J)
  have hmod : B_inf.map π.hom = h_inf.map π.hom := by
    ext i j
    change Ideal.Quotient.mk J (B_inf i j) = Ideal.Quotient.mk J (h_inf i j)
    rw [Ideal.Quotient.eq]
    have hdiff : B_inf i j - h_inf i j =
        ⟨A_mat i j - RatFunc.C (h_mat i j),
          mem_inftySubring_of_isOrderMinusTwo (hjet i j)⟩ := by
      apply Subtype.ext
      simp [B_inf, h_inf, RatFunc.algebraMap_eq_C]
    rw [hdiff]
    exact (isOrderMinusTwo_iff_mem_ideal_uInftySq _).mp (hjet i j)
  have hdet_unit : IsUnit B_inf.det := by
    have hdet_mod : Ideal.Quotient.mk J B_inf.det = Ideal.Quotient.mk J h_inf.det := by
      change π.hom.toRingHom B_inf.det = π.hom.toRingHom h_inf.det
      rw [RingHom.map_det π.hom.toRingHom B_inf, RingHom.map_det π.hom.toRingHom h_inf]
      exact congrArg Matrix.det hmod
    have hdet_sub : B_inf.det - h_inf.det ∈ J := Ideal.Quotient.eq.mp hdet_mod
    have hdet_ord : IsOrderMinusTwo ((B_inf.det : RatFunc C) - (h_inf.det : RatFunc C)) :=
      (isOrderMinusTwo_iff_mem_ideal_uInftySq _).mpr hdet_sub
    have hdet_c_ne : h_mat.det ≠ 0 := (TauCeti.GeneralLinear.pointsMulEquiv n h.1).det_ne_zero
    have hdet_c_val : @RatFunc.inftyValuation C _ (Classical.decEq _)
        (h_inf.det : RatFunc C) = 1 := by
      have hheq : (h_inf.det : RatFunc C) = RatFunc.C h_mat.det := by
        have hm : (inftySubring C).val.toRingHom h_inf.det =
            (h_inf.map (inftySubring C).val.toRingHom).det :=
          RingHom.map_det (inftySubring C).val.toRingHom h_inf
        have hm2 : h_inf.map (inftySubring C).val.toRingHom =
            h_mat.map (algebraMap C (RatFunc C)) := by
          ext i j
          simp [h_inf]
        change (inftySubring C).val.toRingHom h_inf.det = _
        rw [hm, hm2, ← RatFunc.algebraMap_eq_C]
        exact (RingHom.map_det (algebraMap C (RatFunc C)) h_mat).symm
      rw [hheq]
      exact @RatFunc.inftyValuation.C C _ (Classical.decEq _) _ hdet_c_ne
    have hdet_lt : @RatFunc.inftyValuation C _ (Classical.decEq _)
        ((B_inf.det : RatFunc C) - (h_inf.det : RatFunc C)) < 1 := by
      rw [isOrderMinusTwo_iff] at hdet_ord
      exact lt_of_le_of_lt hdet_ord (WithZero.coe_lt_coe.mpr (by decide))
    have hdet_val : @RatFunc.inftyValuation C _ (Classical.decEq _)
        (B_inf.det : RatFunc C) = 1 := by
      have hsum : (B_inf.det : RatFunc C) =
          (h_inf.det : RatFunc C) + ((B_inf.det : RatFunc C) - (h_inf.det : RatFunc C)) := by
        ring
      rw [hsum]
      exact inftyValuation_add_eq_of_lt hdet_c_val hdet_lt
    have hB_eq := isUnit_of_inftyValuation_eq_one hdet_val
    convert hB_eq using 2
  let B_gl : Matrix.GeneralLinearGroup (Fin n) (inftySubring C) :=
    Matrix.GeneralLinearGroup.mk'' B_inf hdet_unit
  have hB_map : Matrix.GeneralLinearGroup.map (inftySubring C).val.toRingHom B_gl =
      TauCeti.GeneralLinear.pointsMulEquiv n A.1 := by
    ext i j
    rfl
  let φ_inf : CommAlgCat.of C (inftySubring C) ⟶ CommAlgCat.of C (RatFunc C) :=
    CommAlgCat.ofHom (inftySubring C).val
  have hA_inf_mem : (TauCeti.GeneralLinear.pointsMulEquiv n).symm B_gl ∈
      TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I
        (CommAlgCat.of C (inftySubring C)) := by
    refine liftSubgroupPoint_of_injective_mapValue I φ_inf Subtype.val_injective A _ ?_
    rw [TauCeti.GeneralLinear.mapValue_pointsMulEquiv_symm_apply]
    apply (TauCeti.GeneralLinear.pointsMulEquiv n).injective
    rw [MulEquiv.apply_symm_apply]
    exact hB_map
  let A_inf : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I
      (CommAlgCat.of C (inftySubring C)) := ⟨_, hA_inf_mem⟩
  let φ_C : CommAlgCat.of C C ⟶ CommAlgCat.of C (inftySubring C) :=
    CommAlgCat.ofHom (Algebra.ofId C (inftySubring C))
  have hh_inf_mem : AlgHom.mapValue φ_C.hom h.1 ∈
      TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I
        (CommAlgCat.of C (inftySubring C)) := by
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx
    rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply,
      (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp h.2 x hx, map_zero]
  let h_sub_inf : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I
      (CommAlgCat.of C (inftySubring C)) := ⟨_, hh_inf_mem⟩
  have hGL_mod : Matrix.GeneralLinearGroup.map π.hom.toRingHom B_gl =
      Matrix.GeneralLinearGroup.map π.hom.toRingHom
        (TauCeti.GeneralLinear.pointsMulEquiv n h_sub_inf.1) := by
    ext i j
    change π.hom (B_inf i j) =
      π.hom ((TauCeti.GeneralLinear.pointsMulEquiv n h_sub_inf.1 : Matrix _ _ _) i j)
    have hpt : TauCeti.GeneralLinear.pointsMulEquiv n h_sub_inf.1 =
        Matrix.GeneralLinearGroup.map φ_C.hom.toRingHom
          (TauCeti.GeneralLinear.pointsMulEquiv n h.1) :=
      TauCeti.GeneralLinear.pointsMulEquiv_mapValue n φ_C.hom h.1
    rw [hpt]
    change π.hom (B_inf i j) = π.hom (φ_C.hom (h_mat i j))
    exact congrFun (congrFun hmod i) j
  have hpt_mod : AlgHom.mapValue π.hom A_inf.1 = AlgHom.mapValue π.hom h_sub_inf.1 := by
    apply (TauCeti.GeneralLinear.pointsMulEquiv n).injective
    rw [TauCeti.GeneralLinear.pointsMulEquiv_mapValue,
      TauCeti.GeneralLinear.pointsMulEquiv_mapValue]
    simpa [A_inf] using hGL_mod
  have hrep_mod : Matrix.GeneralLinearGroup.map π.hom.toRingHom (repMatrix I b A_inf) =
      Matrix.GeneralLinearGroup.map π.hom.toRingHom (repMatrix I b h_sub_inf) := by
    let q_pt : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I
        (CommAlgCat.of C (inftySubring C ⧸ J)) :=
      ⟨AlgHom.mapValue π.hom A_inf.1, by
        rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
        intro x hx
        rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply,
          (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp A_inf.2 x hx,
          map_zero]⟩
    have h1 := repMatrix_mapValue I b π A_inf q_pt rfl
    have h2 := repMatrix_mapValue I b π h_sub_inf q_pt hpt_mod
    exact h1.symm.trans h2
  have hrep_A : repMatrix I b A =
      Matrix.GeneralLinearGroup.map φ_inf.hom.toRingHom (repMatrix I b A_inf) :=
    repMatrix_mapValue I b φ_inf A_inf A (by
      rw [TauCeti.GeneralLinear.mapValue_pointsMulEquiv_symm_apply]
      apply (TauCeti.GeneralLinear.pointsMulEquiv n).injective
      rw [MulEquiv.apply_symm_apply]
      exact hB_map.symm)
  have hrep_h : repMatrix I b h_sub_inf =
      Matrix.GeneralLinearGroup.map φ_C.hom.toRingHom (repMatrix I b h) :=
    repMatrix_mapValue I b φ_C h h_sub_inf rfl
  rw [hasZeroFirstJetAtInfty_iff]
  intro i j
  have hij := congrFun (congrFun (congrArg (fun M : Matrix.GeneralLinearGroup (Fin m)
      (inftySubring C ⧸ J) ↦ (M : Matrix (Fin m) (Fin m) (inftySubring C ⧸ J))) hrep_mod) i) j
  change Ideal.Quotient.mk J ((repMatrix I b A_inf : Matrix _ _ _) i j) =
    Ideal.Quotient.mk J ((repMatrix I b h_sub_inf : Matrix _ _ _) i j) at hij
  rw [Ideal.Quotient.eq] at hij
  have hval_diff : (repMatrix I b A : Matrix _ _ (RatFunc C)) i j -
      RatFunc.C ((repMatrix I b h : Matrix _ _ C) i j) =
      (((repMatrix I b A_inf : Matrix _ _ _) i j -
        (repMatrix I b h_sub_inf : Matrix _ _ _) i j : inftySubring C) : RatFunc C) := by
    rw [hrep_A, hrep_h]
    simp [φ_inf, φ_C, RatFunc.algebraMap_eq_C]
  rw [hval_diff]
  exact (isOrderMinusTwo_iff_mem_ideal_uInftySq _).mpr hij

/-- Action of a basis representation matrix on the coordinate space agrees with
`basePointsRepresentation`. -/
lemma toLin'_repMatrix {C : Type u} [Field C] {n m : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    {V : Type u} [AddCommGroup V] [Module C V]
    [TauCeti.Comodule C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) V]
    (b : Module.Basis (Fin m) C V)
    (h : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C C)) :
    b.equivFun.toLinearMap ∘ₗ
        TauCeti.Comodule.basePointsRepresentation V (liftSubgroupPoint I h) =
      Matrix.toLin' (repMatrix I b h : Matrix (Fin m) (Fin m) C) ∘ₗ b.equivFun.toLinearMap := by
  apply b.ext
  intro j
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [TauCeti.Comodule.basePointsRepresentation_apply, TauCeti.Comodule.endOfPoint_tmul,
    one_smul, TensorProduct.lid_comm,
    TauCeti.Comodule.coact_basis_eq_sum_coefficientMatrix b j, map_sum]
  ext i
  simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.rid_tmul,
    map_sum, map_smul, Module.Basis.equivFun_apply, Finset.sum_apply, Pi.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Finset.sum_ite_eq, coe_repMatrix_apply]

/-- **Lemma 2.2(3)** (`\label{result_original_2_2}`): If $h \in G(C)$ is semisimple, then
$\rho(h)$ is semisimple in every finite-dimensional algebraic representation. -/
theorem isSemisimple_repMatrix {C : Type u} [Field C] {n m : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (h : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C C))
    (hss : TauCeti.HopfAlgebra.IsSemisimplePoint (liftSubgroupPoint I h))
    {V : Type u} [AddCommGroup V] [Module C V] [FiniteDimensional C V]
    [TauCeti.Comodule C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) V]
    (b : Module.Basis (Fin m) C V) :
    Module.End.IsSemisimple (Matrix.toLin' (repMatrix I b h : Matrix (Fin m) (Fin m) C)) ∧
      LinearMap.GeneralLinearGroup.IsSemisimple
        (Matrix.GeneralLinearGroup.toLin (repMatrix I b h)) := by
  have hbase :
      (TauCeti.Comodule.basePointsRepresentation V (liftSubgroupPoint I h)).IsSemisimple :=
    hss.isSemisimple_basePointsRepresentation
  have hend : Module.End.IsSemisimple
      (Matrix.toLin' (repMatrix I b h : Matrix (Fin m) (Fin m) C)) :=
    (b.equivFun.isSemisimple_iff _ _ (toLin'_repMatrix I b h)).mp hbase
  refine ⟨hend, ?_⟩
  rw [LinearMap.GeneralLinearGroup.isSemisimple_def]
  exact hend

/-! ### Local Primitivity (Lemma 2.3) -/

/-- For an additive valuation $\nu$ on $F$ and a vector $w \in F^m$, the extended valuation
$\nu(w) = \min_i \nu(w_i)$ (with $\nu(0) = \top$). -/
noncomputable def vecAddVal {F Γ₀ : Type*} [Ring F] [LinearOrderedAddCommMonoidWithTop Γ₀]
    {m : ℕ} (ν : AddValuation F Γ₀) (w : Fin m → F) : Γ₀ :=
  Finset.univ.inf fun i ↦ ν (w i)

@[simp]
theorem vecAddVal_zero {F Γ₀ : Type*} [Ring F] [LinearOrderedAddCommMonoidWithTop Γ₀]
    {m : ℕ} (ν : AddValuation F Γ₀) :
    vecAddVal ν (0 : Fin m → F) = ⊤ :=
  le_antisymm le_top (Finset.le_inf fun _ _ ↦ by simp)

@[simp]
theorem vecAddVal_eq_top_iff {F Γ₀ : Type*} [Field F] [LinearOrderedAddCommMonoidWithTop Γ₀]
    [Nontrivial Γ₀] {m : ℕ} {ν : AddValuation F Γ₀} {w : Fin m → F} :
    vecAddVal ν w = ⊤ ↔ w = 0 := by
  rw [vecAddVal, eq_top_iff, Finset.le_inf_iff]
  simp [funext_iff]

theorem vecAddVal_le_apply {F Γ₀ : Type*} [Ring F] [LinearOrderedAddCommMonoidWithTop Γ₀]
    {m : ℕ} (ν : AddValuation F Γ₀) (w : Fin m → F) (i : Fin m) :
    vecAddVal ν w ≤ ν (w i) :=
  Finset.inf_le (Finset.mem_univ i)

theorem le_vecAddVal_iff {F Γ₀ : Type*} [Ring F] [LinearOrderedAddCommMonoidWithTop Γ₀]
    {m : ℕ} {ν : AddValuation F Γ₀} {w : Fin m → F} {γ : Γ₀} :
    γ ≤ vecAddVal ν w ↔ ∀ i, γ ≤ ν (w i) := by
  simp [vecAddVal, Finset.le_inf_iff]

/-- **Lemma 2.3(i)** (`\label{result_original_2_3}`): For an arbitrary additive valuation $\nu$ on
a field $F$, $a \in F$, and $w \in F^m$, $\nu(a w) = \nu(a) + \nu(w)$. -/
theorem vecAddVal_smul {F Γ₀ : Type*} [Field F] [LinearOrderedAddCommMonoidWithTop Γ₀]
    (ν : AddValuation F Γ₀) {m : ℕ} (a : F) (w : Fin m → F) :
    vecAddVal ν (a • w) = ν a + vecAddVal ν w := by
  have hadd : ∀ (t : Finset (Fin m)) (g : Fin m → Γ₀),
      t.inf (fun i ↦ ν a + g i) = ν a + t.inf g := by
    intro t g
    induction t using Finset.induction with
    | empty => simp
    | @insert x t _ ih =>
      rw [Finset.inf_insert, Finset.inf_insert, ih, (add_right_mono (a := ν a)).map_min]
  simpa only [vecAddVal, Pi.smul_apply, smul_eq_mul, AddValuation.map_mul] using
    hadd Finset.univ (fun i ↦ ν (w i))

private lemma toValuation_le_one_iff {F Γ₀ : Type*} [Ring F] [LinearOrderedAddCommMonoidWithTop Γ₀]
    {ν : AddValuation F Γ₀} {x : F} :
    AddValuation.toValuation ν x ≤ 1 ↔ (0 : Γ₀) ≤ ν x := by
  rw [AddValuation.toValuation_apply, ← ofAdd_zero, Multiplicative.ofAdd_le]
  exact OrderDual.toDual_le_toDual

private lemma addVal_nonneg_of_integers {R F Γ₀ : Type*} [CommRing R] [Field F] [Algebra R F]
    [LinearOrderedAddCommGroupWithTop Γ₀] (ν : AddValuation F Γ₀)
    (hν : (AddValuation.toValuation ν).Integers R) (x : R) :
    (0 : Γ₀) ≤ ν (algebraMap R F x) :=
  toValuation_le_one_iff.mp (hν.map_le_one x)

private lemma vecAddVal_mulVec_ge {𝒪 F Γ₀ : Type*} [CommRing 𝒪] [Field F] [Algebra 𝒪 F]
    [LinearOrderedAddCommGroupWithTop Γ₀] (ν : AddValuation F Γ₀)
    (hν : (AddValuation.toValuation ν).Integers 𝒪) {m : ℕ}
    (B : Matrix (Fin m) (Fin m) 𝒪) (w : Fin m → F) :
    vecAddVal ν w ≤ vecAddVal ν (Matrix.mulVec (B.map (algebraMap 𝒪 F)) w) := by
  rw [le_vecAddVal_iff]
  intro i
  rw [Matrix.mulVec, dotProduct]
  refine ν.map_le_sum fun j _ ↦ ?_
  rw [Matrix.map_apply, AddValuation.map_mul]
  calc vecAddVal ν w ≤ ν (w j) := vecAddVal_le_apply ν w j
    _ = 0 + ν (w j) := (zero_add _).symm
    _ ≤ ν (algebraMap 𝒪 F (B i j)) + ν (w j) :=
      add_le_add (addVal_nonneg_of_integers ν hν (B i j)) le_rfl

/-- **Lemma 2.3(i)** (`\label{result_original_2_3}`): For an additive valuation $\nu$ on $F$
with ring of integers $\mathcal{O}$ and $B \in \mathrm{GL}_m(\mathcal{O})$,
$\nu(B w) = \nu(w)$. -/
theorem vecAddVal_mulVec_of_gl {𝒪 F Γ₀ : Type*} [CommRing 𝒪] [Field F] [Algebra 𝒪 F]
    [LinearOrderedAddCommGroupWithTop Γ₀] (ν : AddValuation F Γ₀)
    (hν : (AddValuation.toValuation ν).Integers 𝒪) {m : ℕ}
    (B : Matrix.GeneralLinearGroup (Fin m) 𝒪) (w : Fin m → F) :
    vecAddVal ν (Matrix.mulVec
      (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) B : Matrix (Fin m) (Fin m) F) w) =
      vecAddVal ν w := by
  refine le_antisymm ?_ (vecAddVal_mulVec_ge ν hν (B : Matrix (Fin m) (Fin m) 𝒪) w)
  have h1 := vecAddVal_mulVec_ge ν hν (↑B⁻¹ : Matrix (Fin m) (Fin m) 𝒪)
    (Matrix.mulVec
      (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) B : Matrix (Fin m) (Fin m) F) w)
  have hmap : ((↑B⁻¹ : Matrix (Fin m) (Fin m) 𝒪).map (algebraMap 𝒪 F)) *
      (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) B : Matrix (Fin m) (Fin m) F) = 1 := by
    change ((↑B⁻¹ : Matrix (Fin m) (Fin m) 𝒪).map (algebraMap 𝒪 F)) *
      ((B : Matrix (Fin m) (Fin m) 𝒪).map (algebraMap 𝒪 F)) = 1
    simp
  rwa [Matrix.mulVec_mulVec, hmap, Matrix.one_mulVec] at h1

theorem dvrAddValInt_integers (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] :
    (AddValuation.toValuation (IsDiscreteValuationRing.dvrAddValInt 𝒪 F)).Integers 𝒪 where
  hom_inj := IsFractionRing.injective 𝒪 F
  map_le_one x := by
    rw [toValuation_le_one_iff]
    exact IsDiscreteValuationRing.dvrAddValInt_algebraMap_nonneg 𝒪 F x
  exists_of_le_one r hr := by
    rw [toValuation_le_one_iff,
      IsDiscreteValuationRing.dvrAddValInt_nonneg_iff_mem_range 𝒪 F r] at hr
    exact hr

/-- **Lemma 2.3(i)** (`\label{result_original_2_3}`): For an arbitrary discrete valuation ring
$\mathcal{O}$ with fraction field $F$ and canonical additive valuation $\nu$,
$\nu(a w) = \nu(a) + \nu(w)$. -/
theorem dvr_vecAddVal_smul {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {m : ℕ} (a : F) (w : Fin m → F) :
    vecAddVal (IsDiscreteValuationRing.dvrAddValInt 𝒪 F) (a • w) =
      IsDiscreteValuationRing.dvrAddValInt 𝒪 F a +
        vecAddVal (IsDiscreteValuationRing.dvrAddValInt 𝒪 F) w :=
  vecAddVal_smul (IsDiscreteValuationRing.dvrAddValInt 𝒪 F) a w

/-- **Lemma 2.3(i)** (`\label{result_original_2_3}`): For an arbitrary discrete valuation ring
$\mathcal{O}$ with fraction field $F$, canonical additive valuation $\nu$, and
$B \in \mathrm{GL}_m(\mathcal{O})$, $\nu(B w) = \nu(w)$. -/
theorem dvr_vecAddVal_mulVec_of_gl {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {m : ℕ}
    (B : Matrix.GeneralLinearGroup (Fin m) 𝒪) (w : Fin m → F) :
    vecAddVal (IsDiscreteValuationRing.dvrAddValInt 𝒪 F) (Matrix.mulVec
      (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) B : Matrix (Fin m) (Fin m) F) w) =
      vecAddVal (IsDiscreteValuationRing.dvrAddValInt 𝒪 F) w :=
  vecAddVal_mulVec_of_gl (IsDiscreteValuationRing.dvrAddValInt 𝒪 F)
    (dvrAddValInt_integers 𝒪 F) B w

/-- The order $\nu_s(w) = \min_i \nu_s(w_i) \in \mathbb{Z} \cup \{+\infty\}$ of a vector
$w \in C(x)^m$ at $s \in C$. -/
noncomputable def orderAtVec {C : Type*} [Field C] {m : ℕ} (s : C) (w : Fin m → RatFunc C) :
    WithTop ℤ :=
  Finset.univ.inf fun i ↦ orderAt s (w i)

private lemma ratFunc_denom_alg_ne_zero {C : Type*} [Field C] (f : RatFunc C) :
    algebraMap (Polynomial C) (RatFunc C) f.denom ≠ 0 :=
  RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)

lemma orderAt_mul {C : Type*} [Field C] (s : C) (f g : RatFunc C) :
    orderAt s (f * g) = orderAt s f + orderAt s g := by
  by_cases hf : f = 0; · simp [hf]
  by_cases hg : g = 0; · simp [hg]
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  rw [orderAt_of_ne_zero s hfg, orderAt_of_ne_zero s hf, orderAt_of_ne_zero s hg, ← WithTop.coe_add]
  congr 1
  have hcross : (f * g).num * (f.denom * g.denom) = (f * g).denom * (f.num * g.num) := by
    apply RatFunc.algebraMap_injective C
    have h1 : f * g = f * g := rfl
    conv_lhs at h1 => rw [← RatFunc.num_div_denom (f * g)]
    conv_rhs at h1 => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [div_mul_div_comm, div_eq_div_iff (ratFunc_denom_alg_ne_zero _)
      (mul_ne_zero (ratFunc_denom_alg_ne_zero _) (ratFunc_denom_alg_ne_zero _))] at h1
    simp only [map_mul] at h1 ⊢; linear_combination h1
  have hrm := congrArg (Polynomial.rootMultiplicity s) hcross
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero hfg)
      (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g))),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (RatFunc.denom_ne_zero f)
      (RatFunc.denom_ne_zero g)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (RatFunc.denom_ne_zero (f * g))
      (mul_ne_zero (RatFunc.num_ne_zero hf) (RatFunc.num_ne_zero hg))),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero hf)
      (RatFunc.num_ne_zero hg))] at hrm
  omega

private lemma orderAt_add_ge {C : Type*} [Field C] (s : C) (f g : RatFunc C) :
    min (orderAt s f) (orderAt s g) ≤ orderAt s (f + g) := by
  by_cases hfg : f + g = 0; · simp [hfg]
  by_cases hf : f = 0; · simp [hf]
  by_cases hg : g = 0; · simp [hg]
  have hcross : (f + g).num * (f.denom * g.denom) =
      (f + g).denom * (f.num * g.denom + g.num * f.denom) := by
    apply RatFunc.algebraMap_injective C
    have h1 : f + g = f + g := rfl
    conv_lhs at h1 => rw [← RatFunc.num_div_denom (f + g)]
    conv_rhs at h1 => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [div_add_div _ _ (ratFunc_denom_alg_ne_zero _) (ratFunc_denom_alg_ne_zero _),
      div_eq_div_iff (ratFunc_denom_alg_ne_zero _)
        (mul_ne_zero (ratFunc_denom_alg_ne_zero _) (ratFunc_denom_alg_ne_zero _))] at h1
    simp only [map_add, map_mul] at h1 ⊢; linear_combination h1
  have hsum_ne : f.num * g.denom + g.num * f.denom ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hcross
    rcases mul_eq_zero.mp hcross with hnum | hden
    · exact RatFunc.num_ne_zero hfg hnum
    · exact mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g) hden
  have hrm := congrArg (Polynomial.rootMultiplicity s) hcross
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero hfg)
      (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g))),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (RatFunc.denom_ne_zero f)
      (RatFunc.denom_ne_zero g)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (RatFunc.denom_ne_zero (f + g)) hsum_ne)] at hrm
  have hmin := Polynomial.rootMultiplicity_add s hsum_ne
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero hf)
      (RatFunc.denom_ne_zero g)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero hg)
      (RatFunc.denom_ne_zero f))] at hmin
  rw [orderAt_of_ne_zero s hfg, orderAt_of_ne_zero s hf, orderAt_of_ne_zero s hg,
    ← WithTop.coe_min, WithTop.coe_le_coe]
  omega

lemma orderAt_nonneg_iff_hasNoPoleAt {C : Type*} [Field C] (s : C) (f : RatFunc C) :
    0 ≤ orderAt s f ↔ HasNoPoleAt s f := by
  by_cases hf : f = 0; · simp [hf]
  rw [orderAt_of_ne_zero s hf, hasNoPoleAt_iff, ← WithTop.coe_zero, WithTop.coe_le_coe]
  have hnotboth : f.num.rootMultiplicity s = 0 ∨ f.denom.rootMultiplicity s = 0 := by
    by_contra h; push Not at h
    have hd1 : Polynomial.X - Polynomial.C s ∣ f.num := (Polynomial.dvd_iff_isRoot).mpr
      ((Polynomial.rootMultiplicity_pos (RatFunc.num_ne_zero hf)).mp (Nat.pos_of_ne_zero h.1))
    have hd2 : Polynomial.X - Polynomial.C s ∣ f.denom := (Polynomial.dvd_iff_isRoot).mpr
      ((Polynomial.rootMultiplicity_pos (RatFunc.denom_ne_zero f)).mp (Nat.pos_of_ne_zero h.2))
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit
      ((RatFunc.isCoprime_num_denom f).isUnit_of_dvd' hd1 hd2)
    simp at hdeg
  refine ⟨fun hge hev ↦ ?_, fun hev ↦ ?_⟩
  · have := (Polynomial.rootMultiplicity_pos (RatFunc.denom_ne_zero f)).mpr hev; omega
  · have : f.denom.rootMultiplicity s = 0 := by
      by_contra hpos
      exact hev ((Polynomial.rootMultiplicity_pos (RatFunc.denom_ne_zero f)).mp
        (Nat.pos_of_ne_zero hpos))
    omega

/-- The order $\nu_s = \mathrm{ord}_{x=s}$ packaged as an `AddValuation` on `RatFunc C`. -/
noncomputable def orderAtAddVal (C : Type*) [Field C] (s : C) :
    AddValuation (RatFunc C) (WithTop ℤ) :=
  AddValuation.of (orderAt s) (orderAt_zero s)
    (by
      rw [orderAt_of_ne_zero s one_ne_zero, RatFunc.num_one, RatFunc.denom_one,
        ← Polynomial.C_1, Polynomial.rootMultiplicity_C]
      rfl)
    (orderAt_add_ge s) (orderAt_mul s)

theorem orderAtAddVal_apply (C : Type*) [Field C] (s : C) (f : RatFunc C) :
    orderAtAddVal C s f = orderAt s f := by rfl

theorem orderAtAddVal_integers (C : Type*) [Field C] (s : C) :
    (AddValuation.toValuation (orderAtAddVal C s)).Integers (localRingAt C s) where
  hom_inj := Subtype.coe_injective
  map_le_one x := by
    rw [toValuation_le_one_iff]
    change (0 : WithTop ℤ) ≤ orderAt s x.1
    exact (orderAt_nonneg_iff_hasNoPoleAt s x.1).mpr ((mem_localRingAt).mp x.2)
  exists_of_le_one r hr := by
    rw [toValuation_le_one_iff] at hr
    exact ⟨⟨r, (mem_localRingAt).mpr ((orderAt_nonneg_iff_hasNoPoleAt s r).mp hr)⟩, rfl⟩

theorem isFractionRing_localRingAt (C : Type*) [Field C] (s : C) :
    IsFractionRing (localRingAt C s) (RatFunc C) where
  map_units y := IsUnit.mk0 _ fun h0 ↦ nonZeroDivisors.ne_zero y.2 (Subtype.ext h0)
  surj z := by
    let n : localRingAt C s :=
      ⟨algebraMap (Polynomial C) (RatFunc C) z.num,
        (mem_localRingAt).mpr (hasNoPoleAt_algebraMap s z.num)⟩
    let d : localRingAt C s :=
      ⟨algebraMap (Polynomial C) (RatFunc C) z.denom,
        (mem_localRingAt).mpr (hasNoPoleAt_algebraMap s z.denom)⟩
    have hd : d ∈ nonZeroDivisors (localRingAt C s) := mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦
      ratFunc_denom_alg_ne_zero z (congrArg Subtype.val h0)
    refine ⟨(n, ⟨d, hd⟩), ?_⟩
    change z * algebraMap (Polynomial C) (RatFunc C) z.denom =
      algebraMap (Polynomial C) (RatFunc C) z.num
    conv_lhs => arg 1; rw [← RatFunc.num_div_denom z]
    exact div_mul_cancel₀ _ (ratFunc_denom_alg_ne_zero z)
  exists_of_eq h := ⟨1, by simp [Subtype.ext h]⟩

private noncomputable def localUniformizer {C : Type*} [Field C] (s : C) : localRingAt C s :=
  ⟨algebraMap (Polynomial C) (RatFunc C) (Polynomial.X - Polynomial.C s),
    (mem_localRingAt).mpr (hasNoPoleAt_algebraMap s _)⟩

private lemma localUniformizer_ne_zero {C : Type*} [Field C] (s : C) :
    (localUniformizer s : RatFunc C) ≠ 0 := by
  change algebraMap (Polynomial C) (RatFunc C) (Polynomial.X - Polynomial.C s) ≠ 0
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero s)

private lemma orderAt_localUniformizer {C : Type*} [Field C] (s : C) :
    orderAt s (localUniformizer s : RatFunc C) = 1 := by
  classical
  rw [orderAt_of_ne_zero s (localUniformizer_ne_zero s)]
  change (((algebraMap (Polynomial C) (RatFunc C)
      (Polynomial.X - Polynomial.C s)).num.rootMultiplicity s : ℤ) -
    ((algebraMap (Polynomial C) (RatFunc C)
      (Polynomial.X - Polynomial.C s)).denom.rootMultiplicity s : ℤ) : WithTop ℤ) = 1
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, Polynomial.rootMultiplicity_X_sub_C,
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), ← Polynomial.C_1, Polynomial.rootMultiplicity_C]
  rfl

private lemma withTopInt_add_eq_zero {a b : WithTop ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) : a = 0 := by
  cases a with
  | top => simp at hab
  | coe za =>
    cases b with
    | top => simp at hab
    | coe zb =>
      rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_inj] at hab
      rw [← WithTop.coe_zero, WithTop.coe_le_coe] at ha hb
      rw [← WithTop.coe_zero, WithTop.coe_inj]; omega

private lemma withTopInt_add_eq_one {a b : WithTop ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : a = 0 ∨ b = 0 := by
  cases a with
  | top => simp at hab
  | coe za =>
    cases b with
    | top => simp at hab
    | coe zb =>
      rw [← WithTop.coe_add, ← WithTop.coe_one, WithTop.coe_inj] at hab
      rw [← WithTop.coe_zero, WithTop.coe_le_coe] at ha hb
      rcases (by omega : za = 0 ∨ zb = 0) with rfl | rfl <;> [left; right] <;> rfl

private lemma addVal_unit_eq_zero {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    (ν : AddValuation F (WithTop ℤ)) (hν : (AddValuation.toValuation ν).Integers R) (u : Rˣ) :
    ν (algebraMap R F u) = 0 :=
  withTopInt_add_eq_zero (addVal_nonneg_of_integers ν hν u)
    (addVal_nonneg_of_integers ν hν (u⁻¹ : Rˣ))
    (by rw [← AddValuation.map_mul, ← map_mul, Units.mul_inv, map_one, AddValuation.map_one])

private lemma isUnit_localRingAt_iff {C : Type*} [Field C] {s : C} {u : localRingAt C s} :
    IsUnit u ↔ orderAt s (u : RatFunc C) = 0 := by
  refine ⟨fun hu ↦ addVal_unit_eq_zero (orderAtAddVal C s) (orderAtAddVal_integers C s) hu.unit,
    fun hu ↦ ?_⟩
  have hu0 : (u : RatFunc C) ≠ 0 :=
    fun h0 ↦ by rw [h0, orderAt_zero] at hu; exact absurd hu (by decide)
  have hinv : orderAt s (u : RatFunc C)⁻¹ = 0 := by
    change orderAtAddVal C s (u : RatFunc C)⁻¹ = 0
    rw [AddValuation.map_inv, orderAtAddVal_apply, hu, neg_zero]
  have hmem : (u : RatFunc C)⁻¹ ∈ localRingAt C s :=
    (mem_localRingAt).mpr ((orderAt_nonneg_iff_hasNoPoleAt s _).mp (le_of_eq hinv.symm))
  exact ⟨⟨u, ⟨_, hmem⟩, Subtype.ext (mul_inv_cancel₀ hu0), Subtype.ext (inv_mul_cancel₀ hu0)⟩, rfl⟩

private lemma irreducible_localUniformizer {C : Type*} [Field C] (s : C) :
    Irreducible (localUniformizer s) := by
  refine ⟨by rw [isUnit_localRingAt_iff, orderAt_localUniformizer]; decide, fun {a b} hab ↦ ?_⟩
  have hsum : orderAt s (a : RatFunc C) + orderAt s (b : RatFunc C) = 1 := by
    rw [← orderAt_mul]
    change orderAt s ((a * b : localRingAt C s) : RatFunc C) = 1
    rw [← hab, orderAt_localUniformizer]
  have h0 (z : localRingAt C s) : 0 ≤ orderAt s (z : RatFunc C) :=
    (orderAt_nonneg_iff_hasNoPoleAt s _).mpr ((mem_localRingAt).mp z.2)
  rcases withTopInt_add_eq_one (h0 a) (h0 b) hsum with ha | hb
  · exact Or.inl (isUnit_localRingAt_iff.mpr ha)
  · exact Or.inr (isUnit_localRingAt_iff.mpr hb)

theorem isDiscreteValuationRing_localRingAt (C : Type*) [Field C] (s : C) :
    IsDiscreteValuationRing (localRingAt C s) := by
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨localUniformizer s, irreducible_localUniformizer s, ?_⟩
  intro x hx
  have hx0 : (x : RatFunc C) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  have hx0' : (0 : WithTop ℤ) ≤ orderAt s (x : RatFunc C) :=
    (orderAt_nonneg_iff_hasNoPoleAt s _).mpr ((mem_localRingAt).mp x.2)
  cases hxord : orderAt s (x : RatFunc C) with
  | top => exact absurd hxord (orderAt_eq_top_iff.not.mpr hx0)
  | coe z =>
    rw [hxord, ← WithTop.coe_zero, WithTop.coe_le_coe] at hx0'
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx0'
    let ϖ := localUniformizer s
    have hϖ0 : (ϖ : RatFunc C) ^ n ≠ 0 := pow_ne_zero n (localUniformizer_ne_zero s)
    have huord : orderAt s ((x : RatFunc C) * ((ϖ : RatFunc C) ^ n)⁻¹) = 0 := by
      change orderAtAddVal C s ((x : RatFunc C) * ((ϖ : RatFunc C) ^ n)⁻¹) = 0
      rw [AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_pow,
        orderAtAddVal_apply, orderAtAddVal_apply, hxord, orderAt_localUniformizer]
      simp
    let u : localRingAt C s := ⟨(x : RatFunc C) * ((ϖ : RatFunc C) ^ n)⁻¹,
      (mem_localRingAt).mpr ((orderAt_nonneg_iff_hasNoPoleAt s _).mp (le_of_eq huord.symm))⟩
    refine ⟨n, (isUnit_localRingAt_iff (u := u)).mpr huord |>.unit, Subtype.ext ?_⟩
    change ((ϖ : localRingAt C s) ^ n : RatFunc C) * (u : RatFunc C) = (x : RatFunc C)
    simp only [u]; rw [mul_comm, mul_assoc, inv_mul_cancel₀ hϖ0, mul_one]

theorem orderAtAddVal_eq_dvrAddValInt (C : Type*) [Field C] (s : C) :
    orderAtAddVal C s =
      let _ := isDiscreteValuationRing_localRingAt C s
      let _ := isFractionRing_localRingAt C s
      IsDiscreteValuationRing.dvrAddValInt (localRingAt C s) (RatFunc C) := by
  let _ := isDiscreteValuationRing_localRingAt C s
  let _ := isFractionRing_localRingAt C s
  have hzpow : ∀ (ν : AddValuation (RatFunc C) (WithTop ℤ)) (y : RatFunc C),
      ν y = 1 → ∀ (n : ℤ), ν (y ^ n) = (n : WithTop ℤ) := by
    intro ν y hy n
    cases n with
    | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, AddValuation.map_pow, hy]; simp
    | negSucc k =>
      rw [zpow_negSucc, AddValuation.map_inv, AddValuation.map_pow, hy]
      simp [Int.negSucc_eq]
  have hϖ := irreducible_localUniformizer s
  have h1ϖ : orderAtAddVal C s (algebraMap (localRingAt C s) (RatFunc C) (localUniformizer s)) =
      1 :=
    orderAt_localUniformizer s
  ext f
  by_cases hf : f = 0; · simp [hf]
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ hf
  rw [Units.smul_def, Algebra.smul_def, AddValuation.map_mul, AddValuation.map_mul,
    addVal_unit_eq_zero (orderAtAddVal C s) (orderAtAddVal_integers C s) u,
    addVal_unit_eq_zero (IsDiscreteValuationRing.dvrAddValInt (localRingAt C s) (RatFunc C))
      (dvrAddValInt_integers (localRingAt C s) (RatFunc C)) u,
    hzpow (orderAtAddVal C s) _ h1ϖ n,
    hzpow (IsDiscreteValuationRing.dvrAddValInt (localRingAt C s) (RatFunc C)) _
      (IsDiscreteValuationRing.dvrAddValInt_uniformizer (localRingAt C s) (RatFunc C) hϖ) n]

/-- Specialization of **Lemma 2.3(i)** (`\label{result_original_2_3}`) to
$\mathcal{O}_s = C[x]_{(x-s)}$, $F = C(x)$, and $\nu_s = \mathrm{ord}_{x=s}$
(via `dvr_vecAddVal_smul`): $\nu_s(a w) = \nu_s(a) + \nu_s(w)$. -/
theorem orderAtVec_smul {C : Type*} [Field C] {m : ℕ} (s : C) (a : RatFunc C)
    (w : Fin m → RatFunc C) :
    orderAtVec s (a • w) = orderAt s a + orderAtVec s w := by
  let _ := isDiscreteValuationRing_localRingAt C s
  let _ := isFractionRing_localRingAt C s
  have h := dvr_vecAddVal_smul (𝒪 := localRingAt C s) (F := RatFunc C) a w
  rwa [← orderAtAddVal_eq_dvrAddValInt C s] at h

/-- Specialization of **Lemma 2.3(i)** (`\label{result_original_2_3}`) to
$\mathcal{O}_s = C[x]_{(x-s)}$, $F = C(x)$, and $\nu_s = \mathrm{ord}_{x=s}$
(via `dvr_vecAddVal_mulVec_of_gl`): for $B \in \mathrm{GL}_m(\mathcal{O}_s)$,
$\nu_s(B w) = \nu_s(w)$. -/
theorem orderAtVec_mulVec_of_gl_localRingAt {C : Type*} [Field C] {m : ℕ} (s : C)
    (B : Matrix.GeneralLinearGroup (Fin m) (localRingAt C s)) (w : Fin m → RatFunc C) :
    orderAtVec s (Matrix.mulVec (Matrix.GeneralLinearGroup.map (localRingAt C s).val.toRingHom B :
        Matrix (Fin m) (Fin m) (RatFunc C)) w) = orderAtVec s w := by
  let _ := isDiscreteValuationRing_localRingAt C s
  let _ := isFractionRing_localRingAt C s
  have h := dvr_vecAddVal_mulVec_of_gl (𝒪 := localRingAt C s) (F := RatFunc C) B w
  rwa [← orderAtAddVal_eq_dvrAddValInt C s] at h

/-- Predicate asserting that `v : Fin m → Polynomial C` is a primitive polynomial generator of a
$K$-subspace `L ⊆ Kᵐ`: `v` spans `L` over $K$ and its coordinates generate the unit ideal of
$C[x]$. -/
def IsPrimitiveGenerator {C : Type*} [Field C] {m : ℕ}
    (L : Submodule (RatFunc C) (Fin m → RatFunc C)) (v : Fin m → Polynomial C) : Prop :=
  L = (RatFunc C) ∙ (fun i ↦ algebraMap (Polynomial C) (RatFunc C) (v i)) ∧
    ∃ a : Fin m → Polynomial C, ∑ i, a i * v i = 1

theorem isPrimitiveGenerator_iff {C : Type*} [Field C] {m : ℕ}
    {L : Submodule (RatFunc C) (Fin m → RatFunc C)} {v : Fin m → Polynomial C} :
    IsPrimitiveGenerator L v ↔
      L = (RatFunc C) ∙ (fun i ↦ algebraMap (Polynomial C) (RatFunc C) (v i)) ∧
        ∃ a : Fin m → Polynomial C, ∑ i, a i * v i = 1 := Iff.rfl

private lemma orderAtVec_eq_zero_of_bezout {C : Type*} [Field C] {m : ℕ} (s : C)
    (v a : Fin m → Polynomial C) (hsum : ∑ i, a i * v i = 1) :
    orderAtVec s (fun i ↦ algebraMap (Polynomial C) (RatFunc C) (v i)) = 0 := by
  change vecAddVal (orderAtAddVal C s) _ = 0
  refine le_antisymm ?_ (le_vecAddVal_iff.mpr fun i ↦
    (orderAt_nonneg_iff_hasNoPoleAt s _).mpr (hasNoPoleAt_algebraMap s (v i)))
  have h1 : orderAtAddVal C s (1 : RatFunc C) = 0 := (orderAtAddVal C s).map_one
  have hsumK : (1 : RatFunc C) = ∑ i, algebraMap (Polynomial C) (RatFunc C) (a i) *
      algebraMap (Polynomial C) (RatFunc C) (v i) := by
    rw [← map_one (algebraMap (Polynomial C) (RatFunc C)), ← hsum, map_sum]
    simp only [map_mul]
  rw [← h1, hsumK]
  refine (orderAtAddVal C s).map_le_sum fun i _ ↦ ?_
  rw [AddValuation.map_mul]
  have ha : 0 ≤ orderAtAddVal C s (algebraMap (Polynomial C) (RatFunc C) (a i)) :=
    (orderAt_nonneg_iff_hasNoPoleAt s _).mpr (hasNoPoleAt_algebraMap s (a i))
  calc vecAddVal (orderAtAddVal C s) (fun j ↦ algebraMap (Polynomial C) (RatFunc C) (v j))
      ≤ orderAtAddVal C s (algebraMap (Polynomial C) (RatFunc C) (v i)) :=
        vecAddVal_le_apply _ _ i
    _ = 0 + orderAtAddVal C s (algebraMap (Polynomial C) (RatFunc C) (v i)) := (zero_add _).symm
    _ ≤ orderAtAddVal C s (algebraMap (Polynomial C) (RatFunc C) (a i)) +
          orderAtAddVal C s (algebraMap (Polynomial C) (RatFunc C) (v i)) :=
        add_le_add ha le_rfl

lemma shiftHom_algebraMap {C : Type*} [Field C] (p : Polynomial C) :
    shiftHom C (algebraMap (Polynomial C) (RatFunc C) p) =
      algebraMap (Polynomial C) (RatFunc C) (Polynomial.shiftEquiv C p) := by
  let φ₁ : Polynomial C →ₐ[C] RatFunc C :=
    (shiftAut C).toAlgHom.comp (IsScalarTower.toAlgHom C (Polynomial C) (RatFunc C))
  let φ₂ : Polynomial C →ₐ[C] RatFunc C :=
    (IsScalarTower.toAlgHom C (Polynomial C) (RatFunc C)).comp
      (Polynomial.aeval (Polynomial.X + 1 : Polynomial C))
  have hcomp : φ₁ = φ₂ := by
    apply Polynomial.algHom_ext
    simp [φ₁, φ₂, Polynomial.aeval_X]
  simpa [φ₁, φ₂, Polynomial.shiftEquiv_def, shiftHom_apply] using AlgHom.congr_fun hcomp p

/-- **Lemma 2.3(ii)** (`\label{result_original_2_3}`, existence and local primitivity):
Every 1-dimensional $K$-subspace $L \subseteq K^m$ admits a primitive polynomial generator
$v \in C[x]^m$, and $\nu_s(v) = \nu_s(\sigma v) = 0$ for every $s \in C$. -/
theorem exists_primitive_generator {C : Type*} [Field C] {m : ℕ}
    (L : Submodule (RatFunc C) (Fin m → RatFunc C))
    (hL : Module.finrank (RatFunc C) L = 1) :
    ∃ v : Fin m → Polynomial C,
      IsPrimitiveGenerator L v ∧
      ∀ s : C,
        orderAtVec s (fun i ↦ algebraMap (Polynomial C) (RatFunc C) (v i)) = 0 ∧
        orderAtVec s (fun i ↦ shiftHom C (algebraMap (Polynomial C) (RatFunc C) (v i))) = 0 := by
  have hLne : L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hL
    omega
  obtain ⟨u, huL, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLne
  have hspan_u : L = (RatFunc C) ∙ u := by
    have hle : (RatFunc C) ∙ u ≤ L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huL)
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hL, finrank_span_singleton hu_ne])).symm
  let b : Polynomial C := ∏ i : Fin m, (u i).denom
  have hb0 : b ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ RatFunc.denom_ne_zero (u i)
  let p : Fin m → Polynomial C := fun i ↦
    (u i).num * ∏ j ∈ Finset.univ.erase i, (u j).denom
  have hp_eq : ∀ i, algebraMap (Polynomial C) (RatFunc C) (p i) =
      algebraMap (Polynomial C) (RatFunc C) b * u i := by
    intro i
    have hb_split : b = (u i).denom * ∏ j ∈ Finset.univ.erase i, (u j).denom :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ (u j).denom) (Finset.mem_univ i)).symm
    have hden0 : algebraMap (Polynomial C) (RatFunc C) (u i).denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (u i))
    have hu : u i = algebraMap (Polynomial C) (RatFunc C) (u i).num /
        algebraMap (Polynomial C) (RatFunc C) (u i).denom :=
      (RatFunc.num_div_denom (u i)).symm
    rw [hb_split, map_mul]
    conv_rhs => rhs; rw [hu]
    rw [map_mul]
    field_simp [hden0]
  let J : Ideal (Polynomial C) := Ideal.span (Set.range p)
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal J
  have hg_mem : g ∈ J := by
    rw [hg]
    exact Ideal.subset_span (Set.mem_singleton g)
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0] at hg
    apply hu_ne
    ext i
    have hpi : p i ∈ J := Ideal.subset_span ⟨i, rfl⟩
    rw [hg, Ideal.mem_span_singleton, zero_dvd_iff] at hpi
    have h0 := hp_eq i
    rw [hpi, map_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (RatFunc.algebraMap_ne_zero hb0)
  have hdvd : ∀ i, g ∣ p i := by
    intro i
    have hpi : p i ∈ J := Ideal.subset_span ⟨i, rfl⟩
    rw [hg, Ideal.mem_span_singleton] at hpi
    exact hpi
  choose v hv using hdvd
  change g ∈ Submodule.span (Polynomial C) (Set.range p) at hg_mem
  rw [Submodule.mem_span_range_iff_exists_fun] at hg_mem
  obtain ⟨a, ha⟩ := hg_mem
  have hav : ∑ i, a i * v i = 1 := by
    apply mul_left_cancel₀ hg_ne
    calc g * ∑ i, a i * v i = ∑ i, a i * (g * v i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = ∑ i, a i * p i := Finset.sum_congr rfl fun i _ ↦ by rw [hv i]
      _ = g := by simpa [smul_eq_mul] using ha
      _ = g * 1 := (mul_one g).symm
  have hv_span : L = (RatFunc C) ∙ (fun i ↦ algebraMap (Polynomial C) (RatFunc C) (v i)) := by
    rw [hspan_u]
    let c : RatFunc C :=
      algebraMap (Polynomial C) (RatFunc C) b / algebraMap (Polynomial C) (RatFunc C) g
    have hc0 : c ≠ 0 :=
      div_ne_zero (RatFunc.algebraMap_ne_zero hb0) (RatFunc.algebraMap_ne_zero hg_ne)
    have hvc : (fun i ↦ algebraMap (Polynomial C) (RatFunc C) (v i)) = c • u := by
      ext i
      have h1 : algebraMap (Polynomial C) (RatFunc C) (g * v i) =
          algebraMap (Polynomial C) (RatFunc C) (p i) := by rw [hv i]
      rw [map_mul, hp_eq i] at h1
      simp only [Pi.smul_apply, smul_eq_mul, c]
      apply mul_left_cancel₀ (RatFunc.algebraMap_ne_zero hg_ne)
      rw [h1]
      field_simp [RatFunc.algebraMap_ne_zero hg_ne]
    rw [hvc, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc0)]
  refine ⟨v, ⟨hv_span, a, hav⟩, fun s ↦ ⟨orderAtVec_eq_zero_of_bezout s v a hav, ?_⟩⟩
  have hshift_sum : ∑ i, Polynomial.shiftEquiv C (a i) * Polynomial.shiftEquiv C (v i) = 1 := by
    simpa only [← map_mul, ← map_sum, map_one] using
      congrArg (Polynomial.shiftEquiv C) hav
  have horder := orderAtVec_eq_zero_of_bezout s (fun i ↦ Polynomial.shiftEquiv C (v i))
    (fun i ↦ Polynomial.shiftEquiv C (a i)) hshift_sum
  simpa only [shiftHom_algebraMap] using horder

/-- **Lemma 2.3(ii)** (`\label{result_original_2_3}`, uniqueness): Any two primitive polynomial
generators of the same $K$-line differ by a scalar in $C^\times$. -/
theorem primitive_generator_unique {C : Type*} [Field C] {m : ℕ}
    {L : Submodule (RatFunc C) (Fin m → RatFunc C)} {v w : Fin m → Polynomial C}
    (hv : IsPrimitiveGenerator L v) (hw : IsPrimitiveGenerator L w) :
    ∃ u : Cˣ, ∀ i : Fin m, w i = u • v i := by
  obtain ⟨hv_span, a, hav⟩ := hv
  obtain ⟨hw_span, c, hcw⟩ := hw
  have hv_mem : (fun i ↦ algebraMap (Polynomial C) (RatFunc C) (v i)) ∈ L :=
    hv_span ▸ Submodule.mem_span_singleton_self _
  have hw_mem : (fun i ↦ algebraMap (Polynomial C) (RatFunc C) (w i)) ∈ L :=
    hw_span ▸ Submodule.mem_span_singleton_self _
  rw [hw_span, Submodule.mem_span_singleton] at hv_mem
  rw [hv_span, Submodule.mem_span_singleton] at hw_mem
  obtain ⟨g, hg⟩ := hv_mem
  obtain ⟨f, hf⟩ := hw_mem
  have hpoly : ∀ (x : RatFunc C) (p₁ p₂ b : Fin m → Polynomial C),
      ∑ i, b i * p₁ i = 1 →
      x • (fun i ↦ algebraMap (Polynomial C) (RatFunc C) (p₁ i)) =
        (fun i ↦ algebraMap (Polynomial C) (RatFunc C) (p₂ i)) →
      x = algebraMap (Polynomial C) (RatFunc C) (∑ i, b i * p₂ i) := by
    intro x p₁ p₂ b hsum hx
    calc x = x * algebraMap (Polynomial C) (RatFunc C) (∑ i, b i * p₁ i) := by
          rw [hsum, map_one, mul_one]
      _ = ∑ i, algebraMap (Polynomial C) (RatFunc C) (b i) *
            (x * algebraMap (Polynomial C) (RatFunc C) (p₁ i)) := by
          rw [map_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]; ring
      _ = ∑ i, algebraMap (Polynomial C) (RatFunc C) (b i) *
            algebraMap (Polynomial C) (RatFunc C) (p₂ i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hxi := congrFun hx i
            simp only [Pi.smul_apply, smul_eq_mul] at hxi
            rw [hxi]
      _ = algebraMap (Polynomial C) (RatFunc C) (∑ i, b i * p₂ i) := by
          simp only [map_sum, map_mul]
  have hf_poly := hpoly f v w a hav hf
  have hg_poly := hpoly g w v c hcw hg
  have hfg1 : f * g = 1 := by
    have hhcw := congrArg (algebraMap (Polynomial C) (RatFunc C)) hcw
    rw [map_one] at hhcw
    calc f * g = (f * g) * algebraMap (Polynomial C) (RatFunc C) (∑ i, c i * w i) := by
          rw [hhcw, mul_one]
      _ = ∑ i, algebraMap (Polynomial C) (RatFunc C) (c i) *
            (f * (g * algebraMap (Polynomial C) (RatFunc C) (w i))) := by
          rw [map_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]; ring
      _ = ∑ i, algebraMap (Polynomial C) (RatFunc C) (c i) *
            algebraMap (Polynomial C) (RatFunc C) (w i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hgi := congrFun hg i
            have hfi := congrFun hf i
            simp only [Pi.smul_apply, smul_eq_mul] at hgi hfi
            rw [hgi, hfi]
      _ = 1 := by simpa only [← map_mul, ← map_sum] using hhcw
  have hpoly_unit : IsUnit (∑ i, a i * w i) := by
    refine isUnit_iff_exists_inv.mpr ⟨∑ i, c i * v i, ?_⟩
    apply RatFunc.algebraMap_injective C
    rw [map_mul, ← hf_poly, ← hg_poly, hfg1, map_one]
  rw [Polynomial.isUnit_iff] at hpoly_unit
  obtain ⟨r, hr_unit, hr_eq⟩ := hpoly_unit
  refine ⟨hr_unit.unit, fun i ↦ ?_⟩
  apply RatFunc.algebraMap_injective C
  have hfi := congrFun hf i
  simp only [Pi.smul_apply, smul_eq_mul] at hfi
  rw [← hfi, hf_poly, ← hr_eq, ← map_mul, ← Polynomial.smul_eq_C_mul]
  rfl

end

end Papers.arxiv_2611_11397

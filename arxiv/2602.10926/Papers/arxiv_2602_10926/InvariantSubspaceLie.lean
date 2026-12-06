module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Linear Operators on
   Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back",
   arXiv:2602.10926 (v1), https://arxiv.org/abs/2602.10926. Original paper copyright (c) 2026
   Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Topology.Algebra.Group.Basic
public import Papers.arxiv_2602_10926.WellDefinedSemigroups

import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2602_10926.LieGroupsMatrixExp
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Invariant-Subspace Lie Algebras $\mathfrak{d}_{\mathcal{V}}$ and Subalgebras in $\mathfrak{d}$

Formalization of Chapter 9, Section 9.3 ("Lie Algebras in $\mathfrak{d}$") of Philipp J. di Dio,
*Linear Operators on Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra
and back* (`arXiv:2602.10926v1`, lines 5038–5159), proved under standard Lean axioms.

## Main declarations

* **Invariant-subspace Lie algebra $\mathfrak{d}_{\mathcal{V}}$ (Corollary 127)**:
  `IsFiniteDimSubspaceCover`, `fdSubspaceSubalgebra`, `fdSubspaceLieAlg`,
  `fdSubspaceLieAlg_subset_fdSet`, `fdSubspaceLieAlg_coe_eq`, `fdSubspaceRestrict`,
  `fdSubspaceUniformSpace`, `isClosed_range_fdSubspaceRestrict`, `isFrechetSpace_fdSubspaceLieAlg`,
  `continuous_mul_fdSubspaceLieAlg`, `continuous_lie_fdSubspaceLieAlg`.
* **Counterexample to $G_{\mathcal{V}} := \exp(\mathfrak{d}_{\mathcal{V}})$ & repaired group
  statements (Corollary 127)**: `fdExpImage`, `not_mul_closed_fdExpImage_degSucc`,
  `exists_not_mul_closed_fdExpImage`, `fdSubspaceAutGroup`, `fdSubspaceExpGroup`,
  `fdSubspaceExpGroup_le_fdSubspaceAutGroup`, `fdExp_add_of_commute`,
  `fdExp_mul_mem_fdExpImage_of_commute`, `fdSubspaceAutRestrict`,
  `isEmbedding_fdSubspaceAutRestrict`, `isClosed_range_fdSubspaceAutRestrict`,
  `isTopologicalGroup_fdSubspaceAutGroup`.
* **Finite-dimensional Lie subalgebras (Corollary 128)**:
  `exists_fdSubspaceLieAlg_of_finiteDimensional`.
* **Rank-one evaluation Lie algebra $\mathfrak{d}_y$ (Example 129)**:
  `evalRankOneOp`, `evalLieAlg`, `evalLieAlg_subset_fdSet`, `evalLieAlg_linearCombo_mem`,
  `evalLieAlg_mul_mem`, `evalLieAlg_lie_mem`, `evalLieAlg_seqClosed_polyLF`,
  `evalLieAlg_seqClosed_coeff`, `evalLieAlg_not_le_fdSubspaceLieAlg`.

## Source correspondence

* `2026-02-10_MomenteOperators.tex` (`arXiv:2602.10926v1`,
  Ch. 9, §9.3, lines 5038–5159): Corollary 127, Eq. (L5052),
  Corollary 128, Example 129, Eq. (L5126).

## Formalization notes

* Corollary 127 (line 5060 of `arXiv:2602.10926v1`) asserts that
  $G_{\mathcal{V}} := \exp(\mathfrak{d}_{\mathcal{V}})$ is a Lie group. Because the real matrix
  exponential image on $\mathfrak{gl}(2, \mathbb{R})$ is not closed under multiplication,
  $\exp(\mathfrak{d}_{\mathcal{V}})$ is not closed under composition in general: for $n = 1$ and
  $V_i = \mathbb{R}[x]_{\le i+1}$, we construct $A_1, A_2 \in \mathfrak{d}_{\mathcal{V}}$ whose
  exponentials restrict on $V_0 \simeq \mathbb{R}^2$ to $-I_2$ and $\begin{pmatrix} 1 & -1 \\
  0 & 1 \end{pmatrix}$, so $(e^{A_1} e^{A_2})|_{V_0} = \begin{pmatrix} -1 & 1 \\ 0 & -1
  \end{pmatrix}$ has no real matrix logarithm (`not_mul_closed_fdExpImage_degSucc`). We establish
  the sharp repairs via the generated exponential subgroup `fdSubspaceExpGroup`, the closed
  automorphism subgroup `fdSubspaceAutGroup`, and closure under commuting exponentials
  (`fdExp_mul_mem_fdExpImage_of_commute`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_10926

open Filter Function MvPolynomial Set Topology UniformSpace

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ
private abbrev PolyEnd (n : ℕ) := Module.End ℝ (MvPolynomial (Fin n) ℝ)
private abbrev PolySub (n : ℕ) := Submodule ℝ (MvPolynomial (Fin n) ℝ)
private abbrev FinCLM (m : ℕ) := (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)

/-! ### 1. Invariant-Subspace Lie Algebra $\mathfrak{d}_{\mathcal{V}}$ (Corollary 127) -/

section InvariantSubspaceLieAlg

variable {n : ℕ}

/-- A countable family `V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)` is a **finite-dimensional
subspace cover** if every `V i` is finite-dimensional and
$\bigcup_i V_i = \mathbb{R}[x_1,\dots,x_n]$
(hypotheses of Corollary 127 and Corollary 128). -/
@[nolint defsWithUnderscore]
def IsFiniteDimSubspaceCover (V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)) : Prop :=
  (∀ i : ℕ, FiniteDimensional ℝ (V i)) ∧ ∀ p : MvPolynomial (Fin n) ℝ, ∃ i : ℕ, p ∈ V i

theorem isFiniteDimSubspaceCover_def (V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)) :
    IsFiniteDimSubspaceCover V ↔
      (∀ i : ℕ, FiniteDimensional ℝ (V i)) ∧ ∀ p : MvPolynomial (Fin n) ℝ, ∃ i : ℕ, p ∈ V i := by
  rfl

/-- Reformulation of `IsFiniteDimSubspaceCover` via `⋃ i, (V i : Set _) = Set.univ`. -/
theorem isFiniteDimSubspaceCover_iff_iUnion {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)} :
    IsFiniteDimSubspaceCover V ↔
      (∀ i : ℕ, FiniteDimensional ℝ (V i)) ∧
        (⋃ i : ℕ, (V i : Set (MvPolynomial (Fin n) ℝ))) = Set.univ := by
  rw [isFiniteDimSubspaceCover_def, Set.eq_univ_iff_forall]; simp [Set.mem_iUnion]

/-- Associative subalgebra of linear operators preserving every subspace `V i`. -/
@[nolint defsWithUnderscore]
def fdSubspaceSubalgebra (V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)) :
    Subalgebra ℝ (Module.End ℝ (MvPolynomial (Fin n) ℝ)) where
  carrier := {A | ∀ i : ℕ, ∀ p ∈ V i, A p ∈ V i}
  mul_mem' hA hB i p hp := hA i _ (hB i p hp)
  add_mem' hA hB i p hp := (V i).add_mem (hA i p hp) (hB i p hp)
  algebraMap_mem' r i _ hp := (V i).smul_mem r hp

@[simp, grind =]
theorem mem_fdSubspaceSubalgebra_iff {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    A ∈ fdSubspaceSubalgebra V ↔ ∀ i : ℕ, ∀ p ∈ V i, A p ∈ V i := by rfl

/-- The invariant-subspace Lie algebra $\mathfrak{d}_{\mathcal{V}}$ (Eq. (L5052)) of all linear
operators on $\mathbb{R}[x_1,\dots,x_n]$ preserving every subspace `V i`. -/
@[nolint defsWithUnderscore]
def fdSubspaceLieAlg (V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)) :
    LieSubalgebra ℝ (Module.End ℝ (MvPolynomial (Fin n) ℝ)) where
  carrier := {A | ∀ i : ℕ, ∀ p ∈ V i, A p ∈ V i}
  add_mem' hA hB i p hp := (V i).add_mem (hA i p hp) (hB i p hp)
  zero_mem' i _ _ := (V i).zero_mem
  smul_mem' c {_} hA i p hp := (V i).smul_mem c (hA i p hp)
  lie_mem' {_ _} hA hB i p hp := (V i).sub_mem (hA i _ (hB i p hp)) (hB i _ (hA i p hp))

@[simp, grind =]
theorem mem_fdSubspaceLieAlg_iff {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    A ∈ fdSubspaceLieAlg V ↔ ∀ i : ℕ, ∀ p ∈ V i, A p ∈ V i := by rfl

/-- Composition of two operators in `fdSubspaceLieAlg V` remains in `fdSubspaceLieAlg V`. -/
@[nolint defsWithUnderscore]
def fdSubspaceLieAlgMul {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (A B : fdSubspaceLieAlg V) : fdSubspaceLieAlg V :=
  ⟨A.1 * B.1, fun i p hp ↦ A.2 i _ (B.2 i p hp)⟩

@[simp]
theorem fdSubspaceLieAlgMul_val {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (A B : fdSubspaceLieAlg V) : (fdSubspaceLieAlgMul A B).1 = A.1 * B.1 := by rfl

/-- By Theorem 118 (iii), $\mathfrak{d}_{\mathcal{V}} \subseteq \mathfrak{d}$
for every finite-dimensional subspace cover $\mathcal{V}$. -/
theorem fdSubspaceLieAlg_subset_fdSet {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hV : IsFiniteDimSubspaceCover V) :
    (fdSubspaceLieAlg V : Set (Module.End ℝ (MvPolynomial (Fin n) ℝ))) ⊆ fdSet n := fun _ hA ↦
  mem_fdSet_iff_exists_invariant_subspaces.mpr
    ⟨V, hV.1, (isFiniteDimSubspaceCover_iff_iUnion.mp hV).2, hA⟩

/-- Set-theoretic identification Eq. (L5052):
$\mathfrak{d}_{\mathcal{V}} = \{A \in \mathfrak{d} \mid \forall i,\, A V_i \subseteq V_i\}$. -/
theorem fdSubspaceLieAlg_coe_eq {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hV : IsFiniteDimSubspaceCover V) :
    (fdSubspaceLieAlg V : Set (Module.End ℝ (MvPolynomial (Fin n) ℝ))) =
      {A ∈ fdSet n | ∀ i : ℕ, ∀ p ∈ V i, A p ∈ V i} :=
  Set.ext fun _ ↦ ⟨fun hA ↦ ⟨fdSubspaceLieAlg_subset_fdSet hV hA, hA⟩, fun hA ↦ hA.2⟩

private lemma exists_mem_both_of_cover {V : ℕ → PolySub n}
    (hcov : ∀ p : Poly n, ∃ i : ℕ, p ∈ V i) (p q : Poly n) :
    ∃ m : ℕ, p ∈ V m ∧ q ∈ V m := by
  choose idx hidx using fun t : ℝ ↦ hcov (p + t • q)
  have hnot_inj : ¬ Injective idx := fun hinj ↦
    Cardinal.not_countable_real (Set.countable_univ_iff.mpr hinj.countable)
  rw [Function.Injective] at hnot_inj; push Not at hnot_inj
  obtain ⟨t₁, t₂, heq, hne⟩ := hnot_inj
  have h1 : p + t₁ • q ∈ V (idx t₁) := hidx t₁
  have h2 : p + t₂ • q ∈ V (idx t₁) := heq ▸ hidx t₂
  have hdiff : (t₁ - t₂) • q ∈ V (idx t₁) := by simpa [sub_smul] using (V (idx t₁)).sub_mem h1 h2
  have hq : q ∈ V (idx t₁) := by
    simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne)] using
      (V (idx t₁)).smul_mem (t₁ - t₂)⁻¹ hdiff
  exact ⟨idx t₁, by simpa using (V (idx t₁)).sub_mem h1 ((V (idx t₁)).smul_mem t₁ hq), hq⟩

/-! #### 1.2 Projective-Limit Fréchet Structure on $\mathfrak{d}_{\mathcal{V}}$ -/

private def endConjAlgEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) : Module.End ℝ E ≃ₐ[ℝ] Module.End ℝ F where
  toFun L := e.toLinearMap.comp (L.comp e.symm.toLinearMap)
  invFun M := e.symm.toLinearMap.comp (M.comp e.toLinearMap)
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_mul' _ _ := by ext; simp [mul_apply_eq_comp]
  map_add' _ _ := by ext; simp
  commutes' _ := by ext; simp

private def finDimEndToCLM (W : Type*) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] :
    Module.End ℝ W ≃ₐ[ℝ] FinCLM (Module.finrank ℝ W) :=
  (endConjAlgEquiv (Module.finBasis ℝ W).equivFun).trans
    (Module.End.toContinuousLinearMap (Fin (Module.finrank ℝ W) → ℝ))

/-- Canonical complete normed uniform structure on `Module.End ℝ W` for finite-dimensional `W`. -/
@[instance_reducible, nolint defsWithUnderscore]
def finDimEndUniformSpace (W : Type*) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] :
    UniformSpace (Module.End ℝ W) :=
  UniformSpace.comap (finDimEndToCLM W) inferInstance

/-- Product uniformity on `∀ i : ℕ, Module.End ℝ (V i)` induced by the finite-dimensional stage
uniformities. -/
@[instance_reducible, nolint defsWithUnderscore]
def fdSubspaceProdUniformSpace (V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ))
    (hV : IsFiniteDimSubspaceCover V) : UniformSpace (∀ i : ℕ, Module.End ℝ (V i)) :=
  @Pi.uniformSpace ℕ (fun i ↦ Module.End ℝ (V i))
    (fun i ↦ @finDimEndUniformSpace (V i) _ _ (hV.1 i))

/-- Canonical restriction homomorphism $\mathfrak{d}_{\mathcal{V}} \to \prod_{i \in \mathbb{N}_0}
\mathrm{End}_{\mathbb{R}}(V_i)$. -/
@[nolint defsWithUnderscore]
def fdSubspaceRestrict (V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)) :
    fdSubspaceLieAlg V →ₗ[ℝ] (∀ i : ℕ, Module.End ℝ (V i)) where
  toFun A i := A.1.restrict (A.2 i)
  map_add' _ _ := funext fun _ ↦ LinearMap.ext fun _ ↦ Subtype.ext rfl
  map_smul' _ _ := funext fun _ ↦ LinearMap.ext fun _ ↦ Subtype.ext rfl

@[simp]
theorem fdSubspaceRestrict_apply {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (A : fdSubspaceLieAlg V) (i : ℕ) (x : V i) :
    ((fdSubspaceRestrict V A i x : V i) : MvPolynomial (Fin n) ℝ) = A.1 x.1 := by rfl

/-- `fdSubspaceRestrict V` is injective whenever `V` covers $\mathbb{R}[x_1,\dots,x_n]$. -/
theorem fdSubspaceRestrict_injective {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hV : IsFiniteDimSubspaceCover V) : Function.Injective (fdSubspaceRestrict V) := by
  intro A B hAB
  refine Subtype.ext (LinearMap.ext fun p ↦ ?_)
  obtain ⟨i, hi⟩ := hV.2 p
  exact congrArg (fun f : ∀ k, Module.End ℝ (V k) ↦ (f i ⟨p, hi⟩ : Poly n)) hAB

/-- Projective-limit uniformity on $\mathfrak{d}_{\mathcal{V}}$ induced from
$\prod_{i \in \mathbb{N}_0} \mathrm{End}_{\mathbb{R}}(V_i)$. -/
@[instance_reducible, nolint defsWithUnderscore]
def fdSubspaceUniformSpace (V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ))
    (hV : IsFiniteDimSubspaceCover V) : UniformSpace (fdSubspaceLieAlg V) :=
  UniformSpace.comap (fdSubspaceRestrict V) (fdSubspaceProdUniformSpace V hV)

private def fdSubspaceProdToCLM (V : ℕ → PolySub n) (hV : IsFiniteDimSubspaceCover V) :
    (∀ i : ℕ, Module.End ℝ (V i)) ≃ₗ[ℝ] (∀ i : ℕ, FinCLM (@Module.finrank ℝ (V i) _ _ _)) where
  toFun f i := @finDimEndToCLM (V i) _ _ (hV.1 i) (f i)
  invFun g i := (@finDimEndToCLM (V i) _ _ (hV.1 i)).symm (g i)
  map_add' _ _ := funext fun i ↦ map_add (@finDimEndToCLM (V i) _ _ (hV.1 i)) _ _
  map_smul' c _ := funext fun i ↦ map_smul (@finDimEndToCLM (V i) _ _ (hV.1 i)) c _
  left_inv _ := funext fun i ↦ (@finDimEndToCLM (V i) _ _ (hV.1 i)).symm_apply_apply _
  right_inv _ := funext fun i ↦ (@finDimEndToCLM (V i) _ _ (hV.1 i)).apply_symm_apply _

private lemma fdSubspaceProdUniformSpace_eq_comap (V : ℕ → PolySub n)
    (hV : IsFiniteDimSubspaceCover V) :
    fdSubspaceProdUniformSpace V hV =
      UniformSpace.comap (fdSubspaceProdToCLM V hV) inferInstance := by
  apply UniformSpace.ext
  let _ : ∀ i : ℕ, UniformSpace (Module.End ℝ (V i)) :=
    fun i ↦ @finDimEndUniformSpace (V i) _ _ (hV.1 i)
  change @uniformity _ (@Pi.uniformSpace ℕ (fun i ↦ Module.End ℝ (V i)) _) =
    @uniformity _ (UniformSpace.comap (fdSubspaceProdToCLM V hV) inferInstance)
  rw [Pi.uniformity, uniformity_comap, Pi.uniformity, Filter.comap_iInf]
  refine iInf_congr fun i ↦ ?_
  rw [Filter.comap_comap]
  change Filter.comap _ (@uniformity _ (UniformSpace.comap (@finDimEndToCLM (V i) _ _ (hV.1 i)) _))
    = _
  rw [uniformity_comap, Filter.comap_comap]; rfl

private lemma fdSubspaceUniformSpace_eq_comap (V : ℕ → PolySub n)
    (hV : IsFiniteDimSubspaceCover V) :
    fdSubspaceUniformSpace V hV =
      UniformSpace.comap ((fdSubspaceProdToCLM V hV).toLinearMap.comp (fdSubspaceRestrict V))
        inferInstance := by
  unfold fdSubspaceUniformSpace
  rw [fdSubspaceProdUniformSpace_eq_comap, ← UniformSpace.comap_comap]; rfl

/-- Characterization of the image of `fdSubspaceRestrict V`: a tuple of stage endomorphisms comes
from a global operator in $\mathfrak{d}_{\mathcal{V}}$ iff it agrees on all overlaps
$V_i \cap V_j$. -/
theorem mem_range_fdSubspaceRestrict_iff {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hV : IsFiniteDimSubspaceCover V) (f : ∀ i : ℕ, Module.End ℝ (V i)) :
    f ∈ Set.range (fdSubspaceRestrict V) ↔
      ∀ (i j : ℕ) (p : MvPolynomial (Fin n) ℝ) (hi : p ∈ V i) (hj : p ∈ V j),
        (f i ⟨p, hi⟩ : MvPolynomial (Fin n) ℝ) = (f j ⟨p, hj⟩ : MvPolynomial (Fin n) ℝ) := by
  constructor
  · rintro ⟨A, rfl⟩ _ _ _ _ _; rfl
  · intro hcompat
    have hval : ∀ (p : Poly n) (i : ℕ) (hi : p ∈ V i),
        (f (hV.2 p).choose ⟨p, (hV.2 p).choose_spec⟩ : Poly n) = (f i ⟨p, hi⟩ : Poly n) :=
      fun p i hi ↦ hcompat _ i p (hV.2 p).choose_spec hi
    let A : PolyEnd n :=
      { toFun p := (f (hV.2 p).choose ⟨p, (hV.2 p).choose_spec⟩ : Poly n)
        map_add' p q := by
          obtain ⟨m, hp, hq⟩ := exists_mem_both_of_cover hV.2 p q
          rw [hval (p + q) m ((V m).add_mem hp hq), hval p m hp, hval q m hq]
          exact congrArg Subtype.val (map_add (f m) (⟨p, hp⟩ : V m) ⟨q, hq⟩)
        map_smul' c p := by
          obtain ⟨m, hp⟩ := hV.2 p
          rw [RingHom.id_apply, hval (c • p) m ((V m).smul_mem c hp), hval p m hp]
          exact congrArg Subtype.val (map_smul (f m) c (⟨p, hp⟩ : V m)) }
    have hA_mem : A ∈ fdSubspaceLieAlg V := fun i p hp ↦ by
      change (f (hV.2 p).choose ⟨p, (hV.2 p).choose_spec⟩ : Poly n) ∈ V i
      rw [hval p i hp]; exact (f i ⟨p, hp⟩).2
    exact ⟨⟨A, hA_mem⟩, funext fun i ↦ LinearMap.ext fun ⟨p, hp⟩ ↦ Subtype.ext (hval p i hp)⟩

/-- The image of `fdSubspaceRestrict V` is closed in $\prod_{i \in \mathbb{N}_0}
\mathrm{End}_{\mathbb{R}}(V_i)$. -/
theorem isClosed_range_fdSubspaceRestrict {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hV : IsFiniteDimSubspaceCover V) :
    let _ : UniformSpace (∀ i : ℕ, Module.End ℝ (V i)) := fdSubspaceProdUniformSpace V hV
    IsClosed (Set.range (fdSubspaceRestrict V)) := by
  let _ : UniformSpace (∀ i : ℕ, Module.End ℝ (V i)) := fdSubspaceProdUniformSpace V hV
  have hEq : Set.range (fdSubspaceRestrict V) =
      ⋂ (i : ℕ) (j : ℕ) (p : Poly n) (hi : p ∈ V i) (hj : p ∈ V j) (α : Fin n →₀ ℕ),
        {f : ∀ k, Module.End ℝ (V k) |
          (f i ⟨p, hi⟩ : Poly n).coeff α = (f j ⟨p, hj⟩ : Poly n).coeff α} := by
    ext f; simp only [mem_range_fdSubspaceRestrict_iff hV, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h i j p hi hj α ↦ by rw [h i j p hi hj],
      fun h i j p hi hj ↦ MvPolynomial.ext _ _ (h i j p hi hj)⟩
  rw [hEq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun p ↦
    isClosed_iInter fun hi ↦ isClosed_iInter fun hj ↦ isClosed_iInter fun α ↦ ?_
  have hcont_eval : ∀ (k : ℕ) (x : V k),
      Continuous (fun f : ∀ m, Module.End ℝ (V m) ↦ (f k x : Poly n).coeff α) := fun k x ↦ by
    have : FiniteDimensional ℝ (V k) := hV.1 k
    let φ : FinCLM (Module.finrank ℝ (V k)) →ₗ[ℝ] ℝ :=
      { toFun M := (((finDimEndToCLM (V k)).symm M x : V k) : Poly n).coeff α
        map_add' _ _ := by simp
        map_smul' _ _ := by simp }
    have hc : Continuous (fdSubspaceProdToCLM V hV) := by
      rw [show (fdSubspaceProdUniformSpace V hV).toTopologicalSpace =
          TopologicalSpace.induced (fdSubspaceProdToCLM V hV) inferInstance by
        rw [fdSubspaceProdUniformSpace_eq_comap]; rfl]
      exact continuous_induced_dom
    exact ((LinearMap.continuous_of_finiteDimensional φ).comp ((continuous_apply k).comp hc)).congr
      fun f ↦ by simp [φ, fdSubspaceProdToCLM]
  exact isClosed_eq (hcont_eval i ⟨p, hi⟩) (hcont_eval j ⟨p, hj⟩)

/-- **Corollary 127 (Fréchet space structure)**: $\mathfrak{d}_{\mathcal{V}}$ is a
real Fréchet space under the projective-limit uniformity `fdSubspaceUniformSpace V hV`. -/
theorem isFrechetSpace_fdSubspaceLieAlg {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hV : IsFiniteDimSubspaceCover V) :
    @IsFrechetSpace ℝ (fdSubspaceLieAlg V) _ _ _ (fdSubspaceUniformSpace V hV) := by
  let _ : UniformSpace (fdSubspaceLieAlg V) := fdSubspaceUniformSpace V hV
  let E := ∀ i : ℕ, FinCLM (@Module.finrank ℝ (V i) _ _ _)
  let Φ : fdSubspaceLieAlg V →ₗ[ℝ] E := (fdSubspaceProdToCLM V hV).toLinearMap.comp
    (fdSubspaceRestrict V)
  have hΦ_inj : Injective Φ :=
    (fdSubspaceProdToCLM V hV).injective.comp (fdSubspaceRestrict_injective hV)
  have hu : fdSubspaceUniformSpace V hV = UniformSpace.comap Φ inferInstance :=
    fdSubspaceUniformSpace_eq_comap V hV
  have hΦ_uind : IsUniformInducing Φ := ⟨by
    change Filter.comap _ (uniformity E) = @uniformity _ (fdSubspaceUniformSpace V hV)
    rw [hu, uniformity_comap]; rfl⟩
  have hΦ_ind : Topology.IsInducing Φ := hΦ_uind.isInducing
  have hE_frechet : IsFrechetSpace ℝ E :=
    @IsFrechetSpace.pi ℝ ℕ _ _ (fun i ↦ FinCLM (@Module.finrank ℝ (V i) _ _ _)) _ _ _
      (fun _ ↦ IsFrechetSpace.of_normed)
  have : IsUniformAddGroup E := hE_frechet.isUniformAddGroup
  have : FirstCountableTopology E := hE_frechet.firstCountableTopology
  have : T2Space E := hE_frechet.t2Space
  have : CompleteSpace E := hE_frechet.completeSpace
  have : PolynormableSpace ℝ (fdSubspaceLieAlg V) := by
    rw [hΦ_ind.eq_induced]; exact PolynormableSpace.induced Φ
  have : IsUniformAddGroup (fdSubspaceLieAlg V) :=
    (hu.symm ▸ IsUniformAddGroup.comap Φ.toAddMonoidHom :
      @IsUniformAddGroup (fdSubspaceLieAlg V) (fdSubspaceUniformSpace V hV) _)
  have : FirstCountableTopology (fdSubspaceLieAlg V) := hΦ_ind.firstCountableTopology
  have : T2Space (fdSubspaceLieAlg V) := (Topology.IsEmbedding.mk hΦ_ind hΦ_inj).t2Space
  have hclosed_range : IsClosed (Set.range Φ) := by
    let _ : UniformSpace (∀ i : ℕ, Module.End ℝ (V i)) := fdSubspaceProdUniformSpace V hV
    have hind : Topology.IsInducing (fdSubspaceProdToCLM V hV) :=
      ⟨by rw [show (fdSubspaceProdUniformSpace V hV).toTopologicalSpace =
        TopologicalSpace.induced (fdSubspaceProdToCLM V hV) inferInstance by
        rw [fdSubspaceProdUniformSpace_eq_comap]; rfl]⟩
    let hhomeo : (∀ i : ℕ, Module.End ℝ (V i)) ≃ₜ E :=
      { toEquiv := (fdSubspaceProdToCLM V hV).toEquiv
        continuous_toFun := hind.continuous
        continuous_invFun := hind.continuous_iff.mpr <|
          continuous_id.congr fun x ↦ ((fdSubspaceProdToCLM V hV).apply_symm_apply x).symm }
    have himg : Set.range Φ = hhomeo '' Set.range (fdSubspaceRestrict V) := by
      ext y; simp [Φ, hhomeo]
    rw [himg]; exact hhomeo.isClosedMap _ (isClosed_range_fdSubspaceRestrict hV)
  have : CompleteSpace (fdSubspaceLieAlg V) := by
    rw [completeSpace_iff_isComplete_univ, ← hΦ_uind.isComplete_iff, Set.image_univ]
    exact hclosed_range.isComplete
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- **Corollary 127 (continuous composition)**: operator composition on
$\mathfrak{d}_{\mathcal{V}}$ is jointly continuous. -/
theorem continuous_mul_fdSubspaceLieAlg {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hV : IsFiniteDimSubspaceCover V) :
    let _ : TopologicalSpace (fdSubspaceLieAlg V) :=
      (fdSubspaceUniformSpace V hV).toTopologicalSpace
    Continuous (fun p : fdSubspaceLieAlg V × fdSubspaceLieAlg V ↦ fdSubspaceLieAlgMul p.1 p.2) := by
  let _ : UniformSpace (fdSubspaceLieAlg V) := fdSubspaceUniformSpace V hV
  let Φ : fdSubspaceLieAlg V → ∀ i : ℕ, FinCLM (@Module.finrank ℝ (V i) _ _ _) :=
    fun A i ↦ @finDimEndToCLM (V i) _ _ (hV.1 i) (fdSubspaceRestrict V A i)
  have hΦ_ind : Topology.IsInducing Φ :=
    ⟨by rw [show (fdSubspaceUniformSpace V hV).toTopologicalSpace =
      TopologicalSpace.induced Φ inferInstance by
      rw [fdSubspaceUniformSpace_eq_comap]; rfl]⟩
  rw [hΦ_ind.continuous_iff]
  refine continuous_pi fun i ↦ ?_
  have hcomp : (fun p : fdSubspaceLieAlg V × fdSubspaceLieAlg V ↦
      Φ (fdSubspaceLieAlgMul p.1 p.2) i) = fun p ↦ Φ p.1 i * Φ p.2 i := by
    funext ⟨A, B⟩
    have : FiniteDimensional ℝ (V i) := hV.1 i
    have hres : fdSubspaceRestrict V (fdSubspaceLieAlgMul A B) i =
        fdSubspaceRestrict V A i * fdSubspaceRestrict V B i := LinearMap.ext fun _ ↦ Subtype.ext rfl
    simp only [Φ, hres, map_mul]
  change Continuous (fun p : fdSubspaceLieAlg V × fdSubspaceLieAlg V ↦
    Φ (fdSubspaceLieAlgMul p.1 p.2) i)
  rw [hcomp]
  have hcont_i : Continuous (fun A : fdSubspaceLieAlg V ↦ Φ A i) :=
    (continuous_apply i).comp hΦ_ind.continuous
  exact (hcont_i.comp continuous_fst).mul (hcont_i.comp continuous_snd)

/-- **Corollary 127 (continuous Lie bracket)**: the commutator bracket
$(A, B) \mapsto [A, B]$ on $\mathfrak{d}_{\mathcal{V}}$ is jointly continuous. -/
theorem continuous_lie_fdSubspaceLieAlg {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hV : IsFiniteDimSubspaceCover V) :
    let _ : TopologicalSpace (fdSubspaceLieAlg V) :=
      (fdSubspaceUniformSpace V hV).toTopologicalSpace
    Continuous (fun p : fdSubspaceLieAlg V × fdSubspaceLieAlg V ↦ ⁅p.1, p.2⁆) := by
  let _ : UniformSpace (fdSubspaceLieAlg V) := fdSubspaceUniformSpace V hV
  have : IsUniformAddGroup (fdSubspaceLieAlg V) :=
    (isFrechetSpace_fdSubspaceLieAlg hV).isUniformAddGroup
  have hmul := continuous_mul_fdSubspaceLieAlg hV
  have heq : (fun p : fdSubspaceLieAlg V × fdSubspaceLieAlg V ↦ ⁅p.1, p.2⁆) =
      fun p ↦ fdSubspaceLieAlgMul p.1 p.2 - fdSubspaceLieAlgMul p.2 p.1 := by
    funext ⟨_, _⟩; exact Subtype.ext rfl
  rw [heq]; exact hmul.sub (hmul.comp continuous_swap)

/-! #### 1.3 Erratum #6 Counterexample to $G_{\mathcal{V}} := \exp(\mathfrak{d}_{\mathcal{V}})$ -/

/-- The exponential image $\exp(\mathfrak{d}_{\mathcal{V}}) = \{e^A \mid A \in
\mathfrak{d}_{\mathcal{V}}\}$ considered in Corollary 127 (line 5060). -/
@[nolint defsWithUnderscore]
def fdExpImage (V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ))
    (hV : IsFiniteDimSubspaceCover V) : Set (Module.End ℝ (MvPolynomial (Fin n) ℝ)) :=
  Set.range fun A : fdSubspaceLieAlg V ↦ fdExp A.1 (fdSubspaceLieAlg_subset_fdSet hV A.2) 1

theorem fdExpImage_def (V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ))
    (hV : IsFiniteDimSubspaceCover V) :
    fdExpImage V hV =
      Set.range fun A : fdSubspaceLieAlg V ↦
        fdExp A.1 (fdSubspaceLieAlg_subset_fdSet hV A.2) 1 := by rfl

@[simp, grind =]
theorem mem_fdExpImage_iff {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {hV : IsFiniteDimSubspaceCover V} {T : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    T ∈ fdExpImage V hV ↔
      ∃ A : fdSubspaceLieAlg V, fdExp A.1 (fdSubspaceLieAlg_subset_fdSet hV A.2) 1 = T := by rfl

/-- The standard degree cover $V_i = \mathbb{R}[x]_{\le i + 1}$ on $\mathbb{R}[x]$ ($n = 1$). -/
theorem isFiniteDimSubspaceCover_degSucc :
    IsFiniteDimSubspaceCover (fun i : ℕ ↦ mvPolyDegreeLE 1 (i + 1)) :=
  ⟨fun i ↦ finiteDimensional_mvPolyDegreeLE 1 (i + 1),
    fun p ↦ ⟨p.totalDegree, mem_mvPolyDegreeLE_iff.mpr (Nat.le_succ _)⟩⟩

private lemma fin1_eq_single_zero (α : Fin 1 →₀ ℕ) : α = Finsupp.single 0 (α 0) := by ext; simp

private lemma single_zero_ne_zero {k : ℕ} (hk : k ≠ 0) : Finsupp.single (0 : Fin 1) k ≠ 0 :=
  fun h ↦ hk (by simpa using congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h)

private lemma coeff_linearCombo_poly1 (a b : ℝ) (p q : Poly 1) (α : Fin 1 →₀ ℕ) :
    (a • p + b • q).coeff α = a * p.coeff α + b * q.coeff α := by
  simp

private lemma totalDegree_le_one_coeff_eq_zero {p : Poly 1} (hp : p.totalDegree ≤ 1)
    {α : Fin 1 →₀ ℕ} (hα : 2 ≤ α 0) : p.coeff α = 0 := by
  by_contra hne
  have hle := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans hp
  have hsum : (α.sum fun _ e ↦ e) = α 0 := by
    conv_lhs => rw [fin1_eq_single_zero α]
    simp [Finsupp.sum_single_index]
  omega

private lemma linearCombo_one_X_mem_degOne (a b : ℝ) :
    a • (1 : Poly 1) + b • MvPolynomial.X 0 ∈ mvPolyDegreeLE 1 1 := by
  rw [mem_mvPolyDegreeLE_iff]
  exact (MvPolynomial.totalDegree_add _ _).trans <|
    max_le ((MvPolynomial.totalDegree_smul_le _ _).trans (by simp))
      ((MvPolynomial.totalDegree_smul_le _ _).trans (by simp [MvPolynomial.totalDegree_X]))

private def degOneEquivFin2 : mvPolyDegreeLE 1 1 ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.1.coeff 0, p.1.coeff (Finsupp.single 0 1)]
  invFun v := ⟨v 0 • (1 : Poly 1) + v 1 • MvPolynomial.X 0, linearCombo_one_X_mem_degOne _ _⟩
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  left_inv p := by
    apply Subtype.ext; ext α
    have hp : p.1.totalDegree ≤ 1 := mem_mvPolyDegreeLE_iff.mp p.2
    have h10 : (Finsupp.single (0 : Fin 1) 1) ≠ 0 := single_zero_ne_zero one_ne_zero
    rw [fin1_eq_single_zero α]
    rcases α 0 with _ | _ | k
    · change (p.1.coeff 0 • (1 : Poly 1) + p.1.coeff (Finsupp.single 0 1) • MvPolynomial.X 0).coeff
          (Finsupp.single 0 0) = _
      rw [Finsupp.single_zero, coeff_linearCombo_poly1]
      simp [MvPolynomial.coeff_X, h10]
    · change (p.1.coeff 0 • (1 : Poly 1) + p.1.coeff (Finsupp.single 0 1) • MvPolynomial.X 0).coeff
          (Finsupp.single 0 1) = _
      rw [coeff_linearCombo_poly1]
      simp [MvPolynomial.coeff_one, MvPolynomial.coeff_X, h10.symm]
    · have hne0 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 (k + 2) :=
        (single_zero_ne_zero (by omega)).symm
      have hne1 : Finsupp.single (0 : Fin 1) 1 ≠ Finsupp.single 0 (k + 2) := fun h ↦ by
        have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h; simp at this
      have hzero : p.1.coeff (Finsupp.single 0 (k + 2)) = 0 :=
        totalDegree_le_one_coeff_eq_zero hp (by simp)
      change (p.1.coeff 0 • (1 : Poly 1) + p.1.coeff (Finsupp.single 0 1) • MvPolynomial.X 0).coeff
          (Finsupp.single 0 (k + 2)) = _
      rw [coeff_linearCombo_poly1]
      simp only [MvPolynomial.coeff_one, MvPolynomial.coeff_X, hne0, hne1, ↓reduceIte, mul_zero,
        add_zero, hzero]
  right_inv v := by
    have h10 : (Finsupp.single (0 : Fin 1) 1) ≠ 0 := single_zero_ne_zero one_ne_zero
    ext i; fin_cases i <;>
      simp [MvPolynomial.coeff_one, MvPolynomial.coeff_X, h10, h10.symm]

private def degOneBasis : Module.Basis (Fin 2) ℝ (mvPolyDegreeLE 1 1) :=
  Module.Basis.ofEquivFun degOneEquivFin2

private def embedMat2 (M : Matrix (Fin 2) (Fin 2) ℝ) : PolyEnd 1 :=
  (MvPolynomial.basisMonomials (Fin 1) ℝ).constr ℝ fun α ↦
    if α 0 = 0 then M 0 0 • (1 : Poly 1) + M 1 0 • MvPolynomial.X 0
    else if α 0 = 1 then M 0 1 • (1 : Poly 1) + M 1 1 • MvPolynomial.X 0
    else 0

private lemma embedMat2_monomial (M : Matrix (Fin 2) (Fin 2) ℝ) (α : Fin 1 →₀ ℕ) :
    embedMat2 M (monomial α 1) =
      if α 0 = 0 then M 0 0 • (1 : Poly 1) + M 1 0 • MvPolynomial.X 0
      else if α 0 = 1 then M 0 1 • (1 : Poly 1) + M 1 1 • MvPolynomial.X 0
      else 0 := by
  simpa [embedMat2, MvPolynomial.coe_basisMonomials] using
    (MvPolynomial.basisMonomials (Fin 1) ℝ).constr_basis ℝ _ α

private lemma embedMat2_mem_degOne (M : Matrix (Fin 2) (Fin 2) ℝ) (p : Poly 1) :
    embedMat2 M p ∈ mvPolyDegreeLE 1 1 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (mvPolyDegreeLE 1 1).add_mem hp hq
  | monomial α c =>
    rw [show monomial α c = c • monomial α 1 by rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
    refine (mvPolyDegreeLE 1 1).smul_mem c ?_
    rw [embedMat2_monomial]; split_ifs
    · exact linearCombo_one_X_mem_degOne _ _
    · exact linearCombo_one_X_mem_degOne _ _
    · exact (mvPolyDegreeLE 1 1).zero_mem

private lemma embedMat2_mem_fdSubspaceLieAlg (M : Matrix (Fin 2) (Fin 2) ℝ) :
    embedMat2 M ∈ fdSubspaceLieAlg (fun i : ℕ ↦ mvPolyDegreeLE 1 (i + 1)) := fun i p _ ↦
  mem_mvPolyDegreeLE_iff.mpr
    ((mem_mvPolyDegreeLE_iff.mp (embedMat2_mem_degOne M p)).trans
      (Nat.succ_le_succ (Nat.zero_le i)))

private lemma toMatrix_embedMat2_restrict (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hinv : ∀ q ∈ mvPolyDegreeLE 1 1, embedMat2 M q ∈ mvPolyDegreeLE 1 1) :
    LinearMap.toMatrix degOneBasis degOneBasis ((embedMat2 M).restrict hinv) = M := by
  have h10 : (Finsupp.single (0 : Fin 1) 1) ≠ 0 := single_zero_ne_zero one_ne_zero
  ext i j
  rw [LinearMap.toMatrix_apply]
  change degOneEquivFin2 ⟨embedMat2 M (degOneBasis j).1, hinv _ (degOneBasis j).2⟩ i = M i j
  simp only [degOneEquivFin2, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  fin_cases j <;> dsimp only
  · have hb0 : (degOneBasis 0).1 = monomial (0 : Fin 1 →₀ ℕ) 1 := by
      simp [degOneBasis, degOneEquivFin2, MvPolynomial.monomial_zero']
    change ![(embedMat2 M (degOneBasis 0).1).coeff 0,
      (embedMat2 M (degOneBasis 0).1).coeff (Finsupp.single 0 1)] i = M i 0
    rw [hb0, embedMat2_monomial]
    fin_cases i <;> simp [MvPolynomial.coeff_one, MvPolynomial.coeff_X, h10, h10.symm]
  · have hb1 : (degOneBasis 1).1 = monomial (Finsupp.single (0 : Fin 1) 1) 1 := by
      simp [degOneBasis, degOneEquivFin2, MvPolynomial.X]
    change ![(embedMat2 M (degOneBasis 1).1).coeff 0,
      (embedMat2 M (degOneBasis 1).1).coeff (Finsupp.single 0 1)] i = M i 1
    rw [hb1, embedMat2_monomial]
    fin_cases i <;> simp [MvPolynomial.coeff_one, MvPolynomial.coeff_X, h10, h10.symm]

private lemma matrixExp_nilpotent2 :
    NormedSpace.exp (Matrix.of ![![(0 : ℝ), -1], ![0, 0]]) =
      Matrix.of ![![(1 : ℝ), -1], ![0, 1]] := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -1], ![0, 0]]
  have hN2 : N ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hNk : ∀ k ≥ 2, N ^ k = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [pow_add, hN2, zero_mul]
  rw [matrixExp_eq_tsum, tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk; rw [hNk k hk, smul_zero],
    Finset.sum_range_succ, Finset.sum_range_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **Erratum #6 Counterexample to Corollary 127 (line 5060)**: for $n = 1$ and the
standard finite-dimensional cover $V_i = \mathbb{R}[x]_{\le i+1}$, the exponential image
$\exp(\mathfrak{d}_{\mathcal{V}})$ is not closed under composition (hence not a group). -/
theorem not_mul_closed_fdExpImage_degSucc :
    let V : ℕ → Submodule ℝ (MvPolynomial (Fin 1) ℝ) := fun i ↦ mvPolyDegreeLE 1 (i + 1)
    let hV := isFiniteDimSubspaceCover_degSucc
    ∃ A₁ A₂ : fdSubspaceLieAlg V,
      fdExp A₁.1 (fdSubspaceLieAlg_subset_fdSet hV A₁.2) 1 *
        fdExp A₂.1 (fdSubspaceLieAlg_subset_fdSet hV A₂.2) 1 ∉ fdExpImage V hV := by
  let V : ℕ → PolySub 1 := fun i ↦ mvPolyDegreeLE 1 (i + 1)
  let hV := isFiniteDimSubspaceCover_degSucc
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -Real.pi], ![Real.pi, 0]]
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -1], ![0, 0]]
  let A₁ : fdSubspaceLieAlg V := ⟨embedMat2 M₁, embedMat2_mem_fdSubspaceLieAlg M₁⟩
  let A₂ : fdSubspaceLieAlg V := ⟨embedMat2 M₂, embedMat2_mem_fdSubspaceLieAlg M₂⟩
  refine ⟨A₁, A₂, ?_⟩
  rintro ⟨C, hC⟩
  have hA₁_fd := fdSubspaceLieAlg_subset_fdSet hV A₁.2
  have hA₂_fd := fdSubspaceLieAlg_subset_fdSet hV A₂.2
  have hC_fd := fdSubspaceLieAlg_subset_fdSet hV C.2
  have : FiniteDimensional ℝ (mvPolyDegreeLE 1 1) := finiteDimensional_mvPolyDegreeLE 1 1
  have hA₁0 : ∀ q ∈ mvPolyDegreeLE 1 1, A₁.1 q ∈ mvPolyDegreeLE 1 1 := A₁.2 0
  have hA₂0 : ∀ q ∈ mvPolyDegreeLE 1 1, A₂.1 q ∈ mvPolyDegreeLE 1 1 := A₂.2 0
  have hC0 : ∀ q ∈ mvPolyDegreeLE 1 1, C.1 q ∈ mvPolyDegreeLE 1 1 := C.2 0
  have hE₁ : ∀ q ∈ mvPolyDegreeLE 1 1, fdExp A₁.1 hA₁_fd 1 q ∈ mvPolyDegreeLE 1 1 :=
    fun _ hq ↦ fdExp_mem_of_invariant hA₁_fd hA₁0 1 hq
  have hE₂ : ∀ q ∈ mvPolyDegreeLE 1 1, fdExp A₂.1 hA₂_fd 1 q ∈ mvPolyDegreeLE 1 1 :=
    fun _ hq ↦ fdExp_mem_of_invariant hA₂_fd hA₂0 1 hq
  have hEC : ∀ q ∈ mvPolyDegreeLE 1 1, fdExp C.1 hC_fd 1 q ∈ mvPolyDegreeLE 1 1 :=
    fun _ hq ↦ fdExp_mem_of_invariant hC_fd hC0 1 hq
  have hres_eq : (fdExp C.1 hC_fd 1).restrict hEC =
      (fdExp A₁.1 hA₁_fd 1).restrict hE₁ * (fdExp A₂.1 hA₂_fd 1).restrict hE₂ :=
    LinearMap.ext fun ⟨q, _⟩ ↦ Subtype.ext (congrArg (fun L : PolyEnd 1 ↦ L q) hC)
  have hmat_eq := congrArg (LinearMap.toMatrix degOneBasis degOneBasis) hres_eq
  rw [LinearMap.toMatrix_mul,
    fdExp_restrict_toMatrix_eq_exp hC_fd (mvPolyDegreeLE 1 1) hC0 1 hEC degOneBasis,
    fdExp_restrict_toMatrix_eq_exp hA₁_fd (mvPolyDegreeLE 1 1) hA₁0 1 hE₁ degOneBasis,
    fdExp_restrict_toMatrix_eq_exp hA₂_fd (mvPolyDegreeLE 1 1) hA₂0 1 hE₂ degOneBasis,
    one_smul, one_smul, one_smul, toMatrix_embedMat2_restrict M₁ hA₁0,
    toMatrix_embedMat2_restrict M₂ hA₂0, matrixExp_skew2 Real.pi, matrixExp_nilpotent2] at hmat_eq
  have hprod_mat :
      Matrix.of ![![Real.cos Real.pi, -Real.sin Real.pi], ![Real.sin Real.pi, Real.cos Real.pi]] *
        Matrix.of ![![(1 : ℝ), -1], ![0, 1]] = negOneJordan2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [negOneJordan2_def, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_pi, Real.sin_pi]
  rw [hprod_mat] at hmat_eq
  exact negOneJordan2_notMem_range_matrixExp ⟨_, hmat_eq⟩

/-- Existential summary of Erratum #6: there exists a finite-dimensional subspace cover `V` whose
exponential image `fdExpImage V hV` is not closed under composition. -/
theorem exists_not_mul_closed_fdExpImage :
    ∃ (V : ℕ → Submodule ℝ (MvPolynomial (Fin 1) ℝ)) (hV : IsFiniteDimSubspaceCover V)
      (T₁ T₂ : Module.End ℝ (MvPolynomial (Fin 1) ℝ)),
      T₁ ∈ fdExpImage V hV ∧ T₂ ∈ fdExpImage V hV ∧ T₁ * T₂ ∉ fdExpImage V hV := by
  obtain ⟨A₁, A₂, hnot⟩ := not_mul_closed_fdExpImage_degSucc
  exact ⟨fun i ↦ mvPolyDegreeLE 1 (i + 1), isFiniteDimSubspaceCover_degSucc, _, _,
    ⟨A₁, rfl⟩, ⟨A₂, rfl⟩, hnot⟩

/-! #### 1.4 Sharp Repaired Group Statements for Corollary 127 -/

/-- The automorphism group $\mathrm{Aut}_{\mathcal{V}}(\mathbb{R}[x_1,\dots,x_n])$ of invertible
linear operators whose forward and inverse actions preserve every $V_i$. -/
@[nolint defsWithUnderscore]
def fdSubspaceAutGroup (V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)) :
    Subgroup (Module.End ℝ (MvPolynomial (Fin n) ℝ))ˣ where
  carrier := {g | ∀ i : ℕ, ∀ p ∈ V i,
    (g : Module.End ℝ (MvPolynomial (Fin n) ℝ)) p ∈ V i ∧
      ((↑g⁻¹ : Module.End ℝ (MvPolynomial (Fin n) ℝ)) p ∈ V i)}
  one_mem' _ _ hp := ⟨hp, hp⟩
  mul_mem' {g h} hg hh i p hp :=
    ⟨(hg i _ (hh i p hp).1).1, by
      simpa only [mul_inv_rev, Units.val_mul, mul_apply_eq_comp] using (hh i _ (hg i p hp).2).2⟩
  inv_mem' {g} hg i p hp := ⟨(hg i p hp).2, by simpa only [inv_inv] using (hg i p hp).1⟩

@[simp, grind =]
theorem mem_fdSubspaceAutGroup_iff {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {g : (Module.End ℝ (MvPolynomial (Fin n) ℝ))ˣ} :
    g ∈ fdSubspaceAutGroup V ↔
      ∀ i : ℕ, ∀ p ∈ V i,
        (g : Module.End ℝ (MvPolynomial (Fin n) ℝ)) p ∈ V i ∧
          (↑g⁻¹ : Module.End ℝ (MvPolynomial (Fin n) ℝ)) p ∈ V i := by rfl

/-- The repaired exponential group $\langle \exp(\mathfrak{d}_{\mathcal{V}}) \rangle$: the subgroup
of $\mathrm{GL}(\mathbb{R}[x_1,\dots,x_n])$ generated by $\{e^A \mid A \in
\mathfrak{d}_{\mathcal{V}}\}$. -/
@[nolint defsWithUnderscore]
def fdSubspaceExpGroup (V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ))
    (hV : IsFiniteDimSubspaceCover V) :
    Subgroup (Module.End ℝ (MvPolynomial (Fin n) ℝ))ˣ :=
  Subgroup.closure
    (Set.range fun A : fdSubspaceLieAlg V ↦
      (isUnit_fdExp (fdSubspaceLieAlg_subset_fdSet hV A.2) 1).unit)

/-- Every one-parameter exponential `fdExp A hA t` for `A ∈ fdSubspaceLieAlg V` belongs to
`fdSubspaceExpGroup V hV`. -/
theorem fdExp_unit_mem_fdSubspaceExpGroup {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hV : IsFiniteDimSubspaceCover V) (A : fdSubspaceLieAlg V) (t : ℝ) :
    (isUnit_fdExp (fdSubspaceLieAlg_subset_fdSet hV A.2) t).unit ∈ fdSubspaceExpGroup V hV := by
  have hunit_eq : (isUnit_fdExp (fdSubspaceLieAlg_subset_fdSet hV A.2) t).unit =
      (isUnit_fdExp (fdSubspaceLieAlg_subset_fdSet hV (t • A).2) 1).unit :=
    Units.ext <| by
      simpa [one_mul] using (fdExp_smul_gen (fdSubspaceLieAlg_subset_fdSet hV A.2) t 1).symm
  rw [hunit_eq]; exact Subgroup.subset_closure ⟨t • A, rfl⟩

/-- The generated exponential subgroup $\langle \exp(\mathfrak{d}_{\mathcal{V}}) \rangle$ is
contained in the automorphism group $\mathrm{Aut}_{\mathcal{V}}$. -/
theorem fdSubspaceExpGroup_le_fdSubspaceAutGroup {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hV : IsFiniteDimSubspaceCover V) :
    fdSubspaceExpGroup V hV ≤ fdSubspaceAutGroup V := by
  rw [fdSubspaceExpGroup, Subgroup.closure_le]
  rintro g ⟨A, rfl⟩ i p hp
  have : FiniteDimensional ℝ (V i) := hV.1 i
  have hA := fdSubspaceLieAlg_subset_fdSet hV A.2
  have hinv_eq : (↑((isUnit_fdExp hA 1).unit)⁻¹ : PolyEnd n) = fdExp A.1 hA (-1) := by
    calc (↑((isUnit_fdExp hA 1).unit)⁻¹ : PolyEnd n)
        = (↑((isUnit_fdExp hA 1).unit)⁻¹ : PolyEnd n) *
            ((isUnit_fdExp hA 1).unit.val * fdExp A.1 hA (-1)) := by
          rw [IsUnit.unit_spec, fdExp_mul_neg hA 1, mul_one]
      _ = fdExp A.1 hA (-1) := by rw [← mul_assoc, Units.inv_mul, one_mul]
  exact ⟨fdExp_mem_of_invariant hA (A.2 i) 1 hp,
    hinv_eq.symm ▸ fdExp_mem_of_invariant hA (A.2 i) (-1) hp⟩

/-- For commuting operators $A, B \in \mathfrak{d}_{\mathcal{V}}$, $e^{tA} e^{tB} = e^{t(A + B)}$.
-/
theorem fdExp_add_of_commute {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hV : IsFiniteDimSubspaceCover V) (A B : fdSubspaceLieAlg V) (hcomm : Commute A.1 B.1)
    (t : ℝ) :
    fdExp A.1 (fdSubspaceLieAlg_subset_fdSet hV A.2) t *
      fdExp B.1 (fdSubspaceLieAlg_subset_fdSet hV B.2) t =
      fdExp (A + B).1 (fdSubspaceLieAlg_subset_fdSet hV (A + B).2) t := by
  refine LinearMap.ext fun p ↦ ?_
  obtain ⟨i, hp⟩ := hV.2 p
  have : FiniteDimensional ℝ (V i) := hV.1 i
  let b := Module.finBasis ℝ (V i)
  have hA := fdSubspaceLieAlg_subset_fdSet hV A.2
  have hB := fdSubspaceLieAlg_subset_fdSet hV B.2
  have hAB := fdSubspaceLieAlg_subset_fdSet hV (A + B).2
  have hAi : ∀ q ∈ V i, A.1 q ∈ V i := A.2 i
  have hBi : ∀ q ∈ V i, B.1 q ∈ V i := B.2 i
  have hABi : ∀ q ∈ V i, (A + B).1 q ∈ V i := (A + B).2 i
  have hEA : ∀ q ∈ V i, fdExp A.1 hA t q ∈ V i := fun _ hq ↦ fdExp_mem_of_invariant hA hAi t hq
  have hEB : ∀ q ∈ V i, fdExp B.1 hB t q ∈ V i := fun _ hq ↦ fdExp_mem_of_invariant hB hBi t hq
  have hEAB : ∀ q ∈ V i, fdExp (A + B).1 hAB t q ∈ V i :=
    fun _ hq ↦ fdExp_mem_of_invariant hAB hABi t hq
  have hmat_comm : Commute (t • LinearMap.toMatrix b b (A.1.restrict hAi))
      (t • LinearMap.toMatrix b b (B.1.restrict hBi)) := by
    refine Commute.smul_left (Commute.smul_right ?_ t) t
    change
      LinearMap.toMatrix b b (A.1.restrict hAi) * LinearMap.toMatrix b b (B.1.restrict hBi) =
        LinearMap.toMatrix b b (B.1.restrict hBi) * LinearMap.toMatrix b b (A.1.restrict hAi)
    rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul]
    congr 1
    exact LinearMap.ext fun ⟨q, _⟩ ↦ Subtype.ext (congrArg (fun L : PolyEnd n ↦ L q) hcomm.eq)
  have hmat_eq : LinearMap.toMatrix b b ((fdExp A.1 hA t).restrict hEA *
      (fdExp B.1 hB t).restrict hEB) =
      LinearMap.toMatrix b b ((fdExp (A + B).1 hAB t).restrict hEAB) := by
    rw [LinearMap.toMatrix_mul,
      fdExp_restrict_toMatrix_eq_exp hA (V i) hAi t hEA b,
      fdExp_restrict_toMatrix_eq_exp hB (V i) hBi t hEB b,
      fdExp_restrict_toMatrix_eq_exp hAB (V i) hABi t hEAB b,
      ← Matrix.exp_add_of_commute _ _ hmat_comm, ← smul_add, ← map_add]
    congr 3
  exact congrArg (fun L : Module.End ℝ (V i) ↦ (L ⟨p, hp⟩ : Poly n))
    ((LinearMap.toMatrixAlgEquiv b).injective hmat_eq)

/-- For commuting elements $A, B \in \mathfrak{d}_{\mathcal{V}}$, $e^A e^B \in
\exp(\mathfrak{d}_{\mathcal{V}})$. -/
theorem fdExp_mul_mem_fdExpImage_of_commute {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hV : IsFiniteDimSubspaceCover V) (A B : fdSubspaceLieAlg V) (hcomm : Commute A.1 B.1) :
    fdExp A.1 (fdSubspaceLieAlg_subset_fdSet hV A.2) 1 *
      fdExp B.1 (fdSubspaceLieAlg_subset_fdSet hV B.2) 1 ∈ fdExpImage V hV :=
  ⟨A + B, (fdExp_add_of_commute hV A B hcomm 1).symm⟩

/-- Restriction group homomorphism $\mathrm{Aut}_{\mathcal{V}} \to \prod_{i \in \mathbb{N}_0}
\mathrm{GL}(V_i)$. -/
@[nolint defsWithUnderscore]
def fdSubspaceAutRestrict (V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)) :
    fdSubspaceAutGroup V →* (∀ i : ℕ, (Module.End ℝ (V i))ˣ) where
  toFun g i :=
    { val := (g.1 : PolyEnd n).restrict (fun p hp ↦ (g.2 i p hp).1)
      inv := (↑g.1⁻¹ : PolyEnd n).restrict (fun p hp ↦ (g.2 i p hp).2)
      val_inv := LinearMap.ext fun ⟨p, _⟩ ↦
        Subtype.ext (congrArg (fun L : PolyEnd n ↦ L p) g.1.val_inv)
      inv_val := LinearMap.ext fun ⟨p, _⟩ ↦
        Subtype.ext (congrArg (fun L : PolyEnd n ↦ L p) g.1.inv_val) }
  map_one' := funext fun _ ↦ Units.ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)
  map_mul' _ _ := funext fun _ ↦ Units.ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)

/-- `fdSubspaceAutRestrict V` is injective whenever `V` covers $\mathbb{R}[x_1,\dots,x_n]$. -/
theorem fdSubspaceAutRestrict_injective {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hV : IsFiniteDimSubspaceCover V) : Function.Injective (fdSubspaceAutRestrict V) := by
  intro g h hgh
  refine Subtype.ext (Units.ext (LinearMap.ext fun p ↦ ?_))
  obtain ⟨i, hi⟩ := hV.2 p
  exact congrArg
    (fun u : ∀ k, (Module.End ℝ (V k))ˣ ↦ ((u i : Module.End ℝ (V i)) ⟨p, hi⟩ : Poly n)) hgh

/-- Product topology on $\prod_{i \in \mathbb{N}_0} \mathrm{GL}(V_i)$ induced from the
finite-dimensional normed operator algebras $\mathrm{End}_{\mathbb{R}}(V_i)$. -/
@[instance_reducible, nolint defsWithUnderscore]
def fdSubspaceAutProdTopology (V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ))
    (hV : IsFiniteDimSubspaceCover V) : TopologicalSpace (∀ i : ℕ, (Module.End ℝ (V i))ˣ) :=
  @Pi.topologicalSpace ℕ (fun i ↦ (Module.End ℝ (V i))ˣ)
    (fun i ↦ @Units.instTopologicalSpaceUnits (Module.End ℝ (V i))
      (@finDimEndUniformSpace (V i) _ _ (hV.1 i)).toTopologicalSpace _)

/-- Projective-limit group topology on `fdSubspaceAutGroup V`. -/
@[instance_reducible, nolint defsWithUnderscore]
def fdSubspaceAutTopology (V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ))
    (hV : IsFiniteDimSubspaceCover V) : TopologicalSpace (fdSubspaceAutGroup V) :=
  TopologicalSpace.induced (fdSubspaceAutRestrict V) (fdSubspaceAutProdTopology V hV)

/-- `fdSubspaceAutRestrict V` embeds `fdSubspaceAutGroup V` topologically into
$\prod_{i \in \mathbb{N}_0} \mathrm{GL}(V_i)$. -/
theorem isEmbedding_fdSubspaceAutRestrict {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hV : IsFiniteDimSubspaceCover V) :
    @Topology.IsEmbedding (fdSubspaceAutGroup V) (∀ i : ℕ, (Module.End ℝ (V i))ˣ)
      (fdSubspaceAutTopology V hV) (fdSubspaceAutProdTopology V hV) (fdSubspaceAutRestrict V) := by
  let _ : TopologicalSpace (∀ i : ℕ, (Module.End ℝ (V i))ˣ) := fdSubspaceAutProdTopology V hV
  let _ : TopologicalSpace (fdSubspaceAutGroup V) := fdSubspaceAutTopology V hV
  exact ⟨⟨rfl⟩, fdSubspaceAutRestrict_injective hV⟩

/-- `fdSubspaceAutGroup V` is a topological group under `fdSubspaceAutTopology V hV`. -/
theorem isTopologicalGroup_fdSubspaceAutGroup {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hV : IsFiniteDimSubspaceCover V) :
    @IsTopologicalGroup (fdSubspaceAutGroup V) (fdSubspaceAutTopology V hV) _ := by
  let _ : ∀ i : ℕ, TopologicalSpace (Module.End ℝ (V i)) :=
    fun i ↦ (@finDimEndUniformSpace (V i) _ _ (hV.1 i)).toTopologicalSpace
  have hStageMul : ∀ i : ℕ, ContinuousMul (Module.End ℝ (V i)) := fun i ↦ by
    have : FiniteDimensional ℝ (V i) := hV.1 i
    have hind : Topology.IsInducing (finDimEndToCLM (V i)) := ⟨rfl⟩
    refine ⟨hind.continuous_iff.mpr ?_⟩
    have hcomp : (fun p : Module.End ℝ (V i) × Module.End ℝ (V i) ↦
        finDimEndToCLM (V i) (p.1 * p.2)) =
        fun p ↦ finDimEndToCLM (V i) p.1 * finDimEndToCLM (V i) p.2 :=
      funext fun p ↦ map_mul (finDimEndToCLM (V i)) p.1 p.2
    change Continuous (fun p : Module.End ℝ (V i) × Module.End ℝ (V i) ↦
      finDimEndToCLM (V i) (p.1 * p.2))
    rw [hcomp]
    exact (hind.continuous.comp continuous_fst).mul (hind.continuous.comp continuous_snd)
  have : IsTopologicalGroup (∀ i : ℕ, (Module.End ℝ (V i))ˣ) := Pi.isTopologicalGroup
  let _ : TopologicalSpace (fdSubspaceAutGroup V) := fdSubspaceAutTopology V hV
  exact (isEmbedding_fdSubspaceAutRestrict hV).isInducing.isTopologicalGroup
    (fdSubspaceAutRestrict V)

/-- The image of `fdSubspaceAutRestrict V` is closed in
$\prod_{i \in \mathbb{N}_0} \mathrm{GL}(V_i)$. -/
theorem isClosed_range_fdSubspaceAutRestrict {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hV : IsFiniteDimSubspaceCover V) :
    @IsClosed (∀ i : ℕ, (Module.End ℝ (V i))ˣ) (fdSubspaceAutProdTopology V hV)
      (Set.range (fdSubspaceAutRestrict V)) := by
  let _ : ∀ i : ℕ, UniformSpace (Module.End ℝ (V i)) :=
    fun i ↦ @finDimEndUniformSpace (V i) _ _ (hV.1 i)
  change IsClosed (Set.range (fdSubspaceAutRestrict V))
  let valMap : (∀ i : ℕ, (Module.End ℝ (V i))ˣ) → (∀ i : ℕ, Module.End ℝ (V i)) :=
    fun u i ↦ (u i : Module.End ℝ (V i))
  let invMap : (∀ i : ℕ, (Module.End ℝ (V i))ˣ) → (∀ i : ℕ, Module.End ℝ (V i)) :=
    fun u i ↦ (↑(u i)⁻¹ : Module.End ℝ (V i))
  have hval_cont : Continuous valMap :=
    continuous_pi fun i ↦ Units.continuous_val.comp (continuous_apply i)
  have hinv_cont : Continuous invMap :=
    continuous_pi fun i ↦ Units.continuous_coe_inv.comp (continuous_apply i)
  have hEq : Set.range (fdSubspaceAutRestrict V) =
      valMap ⁻¹' Set.range (fdSubspaceRestrict V) ∩
        invMap ⁻¹' Set.range (fdSubspaceRestrict V) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨⟨⟨(g.1 : PolyEnd n), fun i p hp ↦ (g.2 i p hp).1⟩, rfl⟩,
        ⟨⟨(↑g.1⁻¹ : PolyEnd n), fun i p hp ↦ (g.2 i p hp).2⟩, rfl⟩⟩
    · rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
      have hAB : A.1 * B.1 = 1 := LinearMap.ext fun p ↦ by
        obtain ⟨i, hi⟩ := hV.2 p
        have hBp : B.1 p = ((↑(u i)⁻¹ : Module.End ℝ (V i)) ⟨p, hi⟩ : Poly n) :=
          congrArg (fun f : ∀ k, Module.End ℝ (V k) ↦ (f i ⟨p, hi⟩ : Poly n)) hB
        have hAp : A.1 (B.1 p) = ((u i : Module.End ℝ (V i)) ⟨B.1 p, B.2 i p hi⟩ : Poly n) :=
          congrArg (fun f : ∀ k, Module.End ℝ (V k) ↦ (f i ⟨B.1 p, B.2 i p hi⟩ : Poly n)) hA
        rw [mul_apply_eq_comp, hAp]
        have hsub : (⟨B.1 p, B.2 i p hi⟩ : V i) = (↑(u i)⁻¹ : Module.End ℝ (V i)) ⟨p, hi⟩ :=
          Subtype.ext hBp
        rw [hsub, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]; rfl
      have hBA : B.1 * A.1 = 1 := LinearMap.ext fun p ↦ by
        obtain ⟨i, hi⟩ := hV.2 p
        have hAp : A.1 p = ((u i : Module.End ℝ (V i)) ⟨p, hi⟩ : Poly n) :=
          congrArg (fun f : ∀ k, Module.End ℝ (V k) ↦ (f i ⟨p, hi⟩ : Poly n)) hA
        have hBp : B.1 (A.1 p) = ((↑(u i)⁻¹ : Module.End ℝ (V i)) ⟨A.1 p, A.2 i p hi⟩ : Poly n) :=
          congrArg (fun f : ∀ k, Module.End ℝ (V k) ↦ (f i ⟨A.1 p, A.2 i p hi⟩ : Poly n)) hB
        rw [mul_apply_eq_comp, hBp]
        have hsub : (⟨A.1 p, A.2 i p hi⟩ : V i) = (u i : Module.End ℝ (V i)) ⟨p, hi⟩ :=
          Subtype.ext hAp
        rw [hsub, ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]; rfl
      refine ⟨⟨⟨A.1, B.1, hAB, hBA⟩, fun i p hp ↦ ⟨A.2 i p hp, B.2 i p hp⟩⟩,
        funext fun i ↦ Units.ext (LinearMap.ext fun ⟨p, hp⟩ ↦ Subtype.ext ?_)⟩
      exact congrArg (fun f : ∀ k, Module.End ℝ (V k) ↦ (f i ⟨p, hp⟩ : Poly n)) hA
  rw [hEq]
  exact ((isClosed_range_fdSubspaceRestrict hV).preimage hval_cont).inter
    ((isClosed_range_fdSubspaceRestrict hV).preimage hinv_cont)

end InvariantSubspaceLieAlg

/-! ### 2. Finite-Dimensional Lie Subalgebras in $\mathfrak{d}$
(Corollary 128) -/

section FiniteDimSubalgebras

variable {n : ℕ}

private def orbitClosure (A : PolyEnd n) (W : PolySub n) : PolySub n :=
  Submodule.span ℝ {q : Poly n | ∃ k : ℕ, ∃ w ∈ W, (A ^ k) w = q}

private lemma le_orbitClosure (A : PolyEnd n) (W : PolySub n) : W ≤ orbitClosure A W :=
  fun w hw ↦ Submodule.subset_span ⟨0, w, hw, by simp⟩

private lemma orbitClosure_invariant (A : PolyEnd n) (W : PolySub n) :
    ∀ q ∈ orbitClosure A W, A q ∈ orbitClosure A W := fun _ hq ↦ by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hq
  rintro _ ⟨k, w, hw, rfl⟩
  rw [← mul_apply_eq_comp, ← pow_succ']
  exact Submodule.subset_span ⟨k + 1, w, hw, rfl⟩

private lemma finiteDimensional_finset_sup_sub {ι : Type*} (s : Finset ι) (f : ι → PolySub n)
    (hf : ∀ i ∈ s, FiniteDimensional ℝ (f i)) : FiniteDimensional ℝ ↥(s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; infer_instance
  | @insert j t _ ih =>
    rw [Finset.sup_insert]
    have := hf j (Finset.mem_insert_self j t)
    have := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact Submodule.finiteDimensional_sup (f j) (t.sup f)

private lemma finset_sup_sub_invariant {ι : Type*} (s : Finset ι) (f : ι → PolySub n)
    {A : PolyEnd n} (hinv : ∀ i ∈ s, ∀ p ∈ f i, A p ∈ f i) :
    ∀ p ∈ s.sup f, A p ∈ s.sup f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro p hp; rw [Finset.sup_empty, Submodule.mem_bot] at hp
    rw [hp, map_zero, Finset.sup_empty]; exact zero_mem ⊥
  | @insert j t _ ih =>
    intro p hp; rw [Finset.sup_insert] at hp ⊢
    rcases Submodule.mem_sup.mp hp with ⟨x, hx, y, hy, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (hinv j (Finset.mem_insert_self j t) x hx)
      (ih (fun i hi ↦ hinv i (Finset.mem_insert_of_mem hi)) y hy)

private lemma finiteDimensional_orbitClosure {A : PolyEnd n} (hA : A ∈ fdSet n) (W : PolySub n)
    [FiniteDimensional ℝ W] : FiniteDimensional ℝ (orbitClosure A W) := by
  let e := Module.finBasis ℝ W
  let U : PolySub n := (Finset.univ : Finset (Fin (Module.finrank ℝ W))).sup
    fun j ↦ orbitSubspace A (e j).1
  have : FiniteDimensional ℝ U :=
    finiteDimensional_finset_sup_sub Finset.univ _ fun j _ ↦
      finiteDimensional_orbitSubspace_of_mem_fdSet hA (e j).1
  refine Submodule.finiteDimensional_of_le (S₂ := U) (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, w, hw, rfl⟩
  have hw_eq : w = ∑ j, e.repr ⟨w, hw⟩ j • (e j).1 := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      congrArg Subtype.val (e.sum_repr ⟨w, hw⟩).symm
  rw [hw_eq, map_sum]
  exact Submodule.sum_mem U fun j _ ↦ by
    rw [map_smul]
    exact Submodule.smul_mem U _
      (Finset.le_sup (f := fun j ↦ orbitSubspace A (e j).1) (Finset.mem_univ j)
        (pow_apply_mem_orbitSubspace A (e j).1 k))

private def pbwStage {N : ℕ} (g : Fin N → PolyEnd n) (p : Poly n) : ℕ → PolySub n
  | 0 => Submodule.span ℝ {p}
  | r + 1 => if hr : r < N then orbitClosure (g ⟨r, hr⟩) (pbwStage g p r) else pbwStage g p r

private lemma pbwStage_mono {N : ℕ} (g : Fin N → PolyEnd n) (p : Poly n) :
    Monotone (pbwStage g p) := monotone_nat_of_le_succ fun r ↦ by
  dsimp only [pbwStage]; split_ifs
  · exact le_orbitClosure _ _
  · exact le_rfl

private lemma finiteDimensional_pbwStage {N : ℕ} {g : Fin N → PolyEnd n}
    (hg : ∀ r : Fin N, g r ∈ fdSet n) (p : Poly n) :
    ∀ r : ℕ, FiniteDimensional ℝ (pbwStage g p r)
  | 0 => FiniteDimensional.span_of_finite ℝ (Set.finite_singleton p)
  | r + 1 => by
    have := finiteDimensional_pbwStage hg p r
    by_cases hr : r < N
    · have heq : pbwStage g p (r + 1) = orbitClosure (g ⟨r, hr⟩) (pbwStage g p r) := by
        simp [pbwStage, hr]
      rw [heq]; exact finiteDimensional_orbitClosure (hg ⟨r, hr⟩) (pbwStage g p r)
    · have heq : pbwStage g p (r + 1) = pbwStage g p r := by simp [pbwStage, hr]
      rw [heq]; infer_instance

private def wordOp {N : ℕ} (g : Fin N → PolyEnd n) : List (Fin N) → PolyEnd n
  | [] => 1
  | r :: ws => g r * wordOp g ws

private lemma wordOp_append {N : ℕ} (g : Fin N → PolyEnd n) (w₁ w₂ : List (Fin N)) :
    wordOp g (w₁ ++ w₂) = wordOp g w₁ * wordOp g w₂ := by
  induction w₁ with
  | nil => simp [wordOp]
  | cons r ws ih => simp [wordOp, ih, mul_assoc]

private lemma wordOp_mem_pbwStage_of_pairwise {N : ℕ} (g : Fin N → PolyEnd n) (p : Poly n) :
    ∀ (w : List (Fin N)) (m : ℕ), w.Pairwise (· ≥ ·) → (∀ a ∈ w, a.val < m) →
      wordOp g w p ∈ pbwStage g p m
  | [], m, _, _ => pbwStage_mono g p (Nat.zero_le m) (Submodule.subset_span (Set.mem_singleton p))
  | r :: ws, m, hpw, hlt => by
    rw [List.pairwise_cons] at hpw
    have hws_mem := wordOp_mem_pbwStage_of_pairwise g p ws (r.val + 1) hpw.2
      fun a ha ↦ Nat.lt_succ_of_le (hpw.1 a ha)
    have hr_inv : g r (wordOp g ws p) ∈ pbwStage g p (r.val + 1) := by
      simpa only [pbwStage, r.isLt, ↓reduceDIte, Fin.eta] using
        orbitClosure_invariant (g r) (pbwStage g p r.val) (wordOp g ws p)
          (by simpa only [pbwStage, r.isLt, ↓reduceDIte, Fin.eta] using hws_mem)
    exact pbwStage_mono g p (Nat.succ_le_of_lt (hlt r (List.mem_cons_self ..))) hr_inv

private def invCount {N : ℕ} : List (Fin N) → ℕ
  | [] => 0
  | a :: ws => ws.countP (fun b ↦ decide (a < b)) + invCount ws

private lemma pairwise_of_invCount_eq_zero {N : ℕ} :
    ∀ (w : List (Fin N)), invCount w = 0 → w.Pairwise (· ≥ ·)
  | [], _ => List.Pairwise.nil
  | a :: ws, h => by
    simp only [invCount, Nat.add_eq_zero_iff] at h
    refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, pairwise_of_invCount_eq_zero ws h.2⟩
    by_contra! hlt
    have := (List.countP_pos_iff (p := fun c ↦ decide (a < c))).mpr ⟨b, hb, decide_eq_true hlt⟩
    omega

private lemma exists_adj_inv_of_invCount_pos {N : ℕ} :
    ∀ (w : List (Fin N)), 0 < invCount w →
      ∃ (u : List (Fin N)) (a b : Fin N) (v : List (Fin N)), w = u ++ [a, b] ++ v ∧ a < b
  | [], h => by simp [invCount] at h
  | [_], h => by simp [invCount] at h
  | a :: b :: ws, h => by
    by_cases hab : a < b
    · exact ⟨[], a, b, ws, rfl, hab⟩
    · have hpos : 0 < invCount (b :: ws) := by
        by_contra h0
        have hzero : invCount (b :: ws) = 0 := Nat.eq_zero_of_not_pos h0
        have hpw := pairwise_of_invCount_eq_zero (b :: ws) hzero
        have hba : b ≤ a := not_lt.mp hab
        have hcnt : (b :: ws).countP (fun c ↦ decide (a < c)) = 0 :=
          List.countP_eq_zero.mpr fun c hc ↦ by
            simp only [decide_eq_true_eq, not_lt]
            rcases List.mem_cons.mp hc with rfl | hcw
            · exact hba
            · exact ((List.pairwise_cons.mp hpw).1 c hcw).trans hba
        change 0 < (b :: ws).countP (fun c ↦ decide (a < c)) + invCount (b :: ws) at h
        omega
      obtain ⟨u, x, y, v, hEq, hxy⟩ := exists_adj_inv_of_invCount_pos (b :: ws) hpos
      exact ⟨a :: u, x, y, v, by simp [hEq], hxy⟩

private lemma invCount_swap_adj {N : ℕ} (u : List (Fin N)) {a b : Fin N} (hab : a < b)
    (v : List (Fin N)) :
    invCount (u ++ [a, b] ++ v) = invCount (u ++ [b, a] ++ v) + 1 := by
  induction u with
  | nil =>
    have hnot : ¬ b < a := not_lt.mpr hab.le
    simp only [List.nil_append, List.cons_append, invCount, List.countP_cons, decide_eq_true hab,
      decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte]
    omega
  | cons x u' ih =>
    have hperm : (u' ++ [a, b] ++ v).Perm (u' ++ [b, a] ++ v) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact (List.Perm.swap b a v).append_left u'
    simp only [List.cons_append, invCount]
    rw [hperm.countP_eq, ih]; omega

private lemma wordOp_mem_pbwStage_of_lie {N : ℕ} {g : Fin N → PolyEnd n}
    (hcomm : ∀ a b : Fin N, ∃ c : Fin N → ℝ, g a * g b - g b * g a = ∑ t : Fin N, c t • g t)
    (p : Poly n) : ∀ (ℓ k : ℕ) (w : List (Fin N)), w.length = ℓ → invCount w = k →
      wordOp g w p ∈ pbwStage g p N := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih_len =>
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih_inv =>
      intro w hlen hinv
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact wordOp_mem_pbwStage_of_pairwise g p w N
          (pairwise_of_invCount_eq_zero w hinv) (fun a _ ↦ a.isLt)
      · obtain ⟨u, a, b, v, rfl, hab⟩ := exists_adj_inv_of_invCount_pos w (hinv ▸ hk_pos)
        obtain ⟨c, hc⟩ := hcomm a b
        have hrel : g a * g b = g b * g a + ∑ t : Fin N, c t • g t := eq_add_of_sub_eq' hc
        have hdecomp : wordOp g (u ++ [a, b] ++ v) p =
            wordOp g (u ++ [b, a] ++ v) p + ∑ t : Fin N, c t • wordOp g (u ++ [t] ++ v) p := by
          have hop : wordOp g (u ++ [a, b] ++ v) =
              wordOp g (u ++ [b, a] ++ v) + ∑ t : Fin N, c t • wordOp g (u ++ [t] ++ v) := by
            simp only [wordOp_append, wordOp, mul_one, hrel, mul_add, add_mul, Finset.mul_sum,
              Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
          simpa only [LinearMap.add_apply, LinearMap.sum_apply,
            LinearMap.smul_apply] using congrArg (fun L : PolyEnd n ↦ L p) hop
        rw [hdecomp]
        refine (pbwStage g p N).add_mem ?_
          (Submodule.sum_mem _ fun t _ ↦ (pbwStage g p N).smul_mem (c t) ?_)
        · exact ih_inv _ (by have := invCount_swap_adj u hab v; omega) _
            (by simpa [List.length_append] using hlen) rfl
        · exact ih_len (u ++ [t] ++ v).length
            (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega)
            (invCount (u ++ [t] ++ v)) (u ++ [t] ++ v) rfl rfl

/-- **Corollary 128**: every finite-dimensional Lie subalgebra
$\tilde{\mathfrak{d}} \subseteq \mathfrak{d}$ is contained in $\mathfrak{d}_{\mathcal{V}}$ for some
monotone finite-dimensional subspace cover $\mathcal{V} = \{V_i\}_{i \in \mathbb{N}_0}$. -/
theorem exists_fdSubspaceLieAlg_of_finiteDimensional
    (L : LieSubalgebra ℝ (Module.End ℝ (MvPolynomial (Fin n) ℝ)))
    [FiniteDimensional ℝ L]
    (hL : (L : Set (Module.End ℝ (MvPolynomial (Fin n) ℝ))) ⊆ fdSet n) :
    ∃ V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ),
      IsFiniteDimSubspaceCover V ∧ (∀ i : ℕ, V i ≤ V (i + 1)) ∧ L ≤ fdSubspaceLieAlg V := by
  let N := Module.finrank ℝ L
  let b : Module.Basis (Fin N) ℝ L := Module.finBasis ℝ L
  let g : Fin N → PolyEnd n := fun r ↦ (b r).1
  have hg_fd : ∀ r : Fin N, g r ∈ fdSet n := fun r ↦ hL (b r).2
  have hL_repr : ∀ z : L, (z : PolyEnd n) = ∑ t : Fin N, b.repr z t • g t := fun z ↦ by
    have h := congrArg (L.incl : L →ₗ[ℝ] PolyEnd n) (b.sum_repr z).symm
    simpa only [map_sum, map_smul, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl] using h
  have hcomm : ∀ r s : Fin N, ∃ c : Fin N → ℝ, g r * g s - g s * g r = ∑ t : Fin N, c t • g t :=
    fun r s ↦ ⟨fun t ↦ b.repr ⁅b r, b s⁆ t, hL_repr ⁅b r, b s⁆⟩
  let orbL : Poly n → PolySub n := fun p ↦ Submodule.span ℝ (Set.range fun w : List (Fin N) ↦
    wordOp g w p)
  have horbL_fin : ∀ p : Poly n, FiniteDimensional ℝ (orbL p) := fun p ↦ by
    have := finiteDimensional_pbwStage hg_fd p N
    exact Submodule.finiteDimensional_of_le (Submodule.span_le.mpr <| by
      rintro _ ⟨w, rfl⟩; exact wordOp_mem_pbwStage_of_lie hcomm p w.length (invCount w) w rfl rfl)
  have horbL_inv_g : ∀ (p : Poly n) (r : Fin N) (q : Poly n), q ∈ orbL p → g r q ∈ orbL p :=
    fun p r _ hq ↦ Submodule.span_induction
      (by rintro _ ⟨w, rfl⟩; exact Submodule.subset_span ⟨r :: w, rfl⟩)
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hq
  have horbL_inv : ∀ (p : Poly n) (X : PolyEnd n), X ∈ L → ∀ q ∈ orbL p, X q ∈ orbL p := by
    intro p X hX q hq
    have hX_eq : X = ∑ t : Fin N, b.repr ⟨X, hX⟩ t • g t := hL_repr ⟨X, hX⟩
    rw [hX_eq, LinearMap.sum_apply]
    exact Submodule.sum_mem (orbL p) fun r _ ↦ (orbL p).smul_mem _ (horbL_inv_g p r q hq)
  let V : ℕ → PolySub n := fun i ↦ (multiIndexLe n i).sup fun α ↦ orbL (monomial α 1)
  refine ⟨V, ⟨fun i ↦ finiteDimensional_finset_sup_sub _ _ (fun α _ ↦ horbL_fin _), fun p ↦ ?_⟩,
    fun i ↦ Finset.sup_mono fun α hα ↦
      mem_multiIndexLe.mpr ((mem_multiIndexLe.mp hα).trans (Nat.le_succ i)),
    fun X hX i q hq ↦
      finset_sup_sub_invariant _ _ (fun α _ ↦ horbL_inv (monomial α 1) X hX) q hq⟩
  refine ⟨p.totalDegree, ?_⟩
  have hp_eq : p = ∑ α ∈ p.support, p.coeff α • monomial α (1 : ℝ) := by
    ext β; rw [MvPolynomial.coeff_sum]
    by_cases hβ : β ∈ p.support
    · rw [Finset.sum_eq_single β (fun α _ h ↦ by simp [MvPolynomial.coeff_monomial, h])
        (fun hn ↦ absurd hβ hn)]; simp
    · rw [Finset.sum_eq_zero fun α hα ↦ by
        simp [MvPolynomial.coeff_monomial, show α ≠ β from fun h ↦ hβ (h ▸ hα)]]
      exact MvPolynomial.notMem_support_iff.mp hβ
  have hmem : (∑ α ∈ p.support, p.coeff α • monomial α (1 : ℝ)) ∈ V p.totalDegree :=
    Submodule.sum_mem (V p.totalDegree) fun α hα ↦ Submodule.smul_mem _ _ <|
      Finset.le_sup (f := fun β ↦ orbL (monomial β 1))
        (mem_multiIndexLe.mpr (MvPolynomial.le_totalDegree hα))
        (Submodule.subset_span ⟨[], by simp [wordOp]⟩)
  rwa [← hp_eq] at hmem

end FiniteDimSubalgebras

/-! ### 3. The Rank-One Evaluation Lie Algebra $\mathfrak{d}_y$
(Example 129) -/

section RankOneEvalLieAlg

variable {n : ℕ}

private lemma eval_smul_real (y : Fin n → ℝ) (c : ℝ) (f : Poly n) :
    MvPolynomial.eval y (c • f) = c * MvPolynomial.eval y f := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

/-- The rank-one evaluation operator $l_y \cdot p : f \mapsto f(y) \cdot p$ on
$\mathbb{R}[x_1,\dots,x_n]$ (Example 129). -/
@[nolint defsWithUnderscore]
def evalRankOneOp (y : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    Module.End ℝ (MvPolynomial (Fin n) ℝ) where
  toFun f := MvPolynomial.eval y f • p
  map_add' _ _ := by rw [map_add, add_smul]
  map_smul' c f := by rw [RingHom.id_apply, eval_smul_real, mul_smul]

@[simp, grind =]
theorem evalRankOneOp_apply (y : Fin n → ℝ) (p f : MvPolynomial (Fin n) ℝ) :
    evalRankOneOp y p f = MvPolynomial.eval y f • p := by rfl

theorem evalRankOneOp_apply_one (y : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    evalRankOneOp y p 1 = p := by simp [evalRankOneOp_apply]

@[simp]
theorem evalRankOneOp_zero (y : Fin n → ℝ) :
    evalRankOneOp y (0 : MvPolynomial (Fin n) ℝ) = 0 := LinearMap.ext fun _ ↦ by simp

theorem evalRankOneOp_add (y : Fin n → ℝ) (p q : MvPolynomial (Fin n) ℝ) :
    evalRankOneOp y (p + q) = evalRankOneOp y p + evalRankOneOp y q :=
  LinearMap.ext fun _ ↦ by simp [smul_add]

theorem evalRankOneOp_smul (y : Fin n → ℝ) (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    evalRankOneOp y (c • p) = c • evalRankOneOp y p :=
  LinearMap.ext fun _ ↦ by
    rw [evalRankOneOp_apply, LinearMap.smul_apply, evalRankOneOp_apply, smul_comm]

/-- Linear combination formula $\alpha (l_y \cdot p) + \beta (l_y \cdot q) =
l_y \cdot (\alpha p + \beta q)$ (Example 129, line 5140). -/
theorem evalRankOneOp_linearCombo (y : Fin n → ℝ) (α β : ℝ) (p q : MvPolynomial (Fin n) ℝ) :
    α • evalRankOneOp y p + β • evalRankOneOp y q = evalRankOneOp y (α • p + β • q) := by
  rw [evalRankOneOp_add, evalRankOneOp_smul, evalRankOneOp_smul]

/-- Composition formula $(l_y \cdot p)(l_y \cdot q) = q(y) \cdot (l_y \cdot p)$
(Example 129, line 5140). -/
theorem evalRankOneOp_mul (y : Fin n → ℝ) (p q : MvPolynomial (Fin n) ℝ) :
    evalRankOneOp y p * evalRankOneOp y q = MvPolynomial.eval y q • evalRankOneOp y p :=
  LinearMap.ext fun f ↦ by
    change MvPolynomial.eval y (MvPolynomial.eval y f • q) • p =
      MvPolynomial.eval y q • (MvPolynomial.eval y f • p)
    rw [eval_smul_real, mul_smul, smul_comm]

/-- Square identity $(l_y \cdot p)^2 = p(y) \cdot (l_y \cdot p)$. -/
theorem evalRankOneOp_sq (y : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    (evalRankOneOp y p) ^ 2 = MvPolynomial.eval y p • evalRankOneOp y p := by
  rw [sq, evalRankOneOp_mul]

/-- Lie bracket formula $[l_y \cdot p, l_y \cdot q] = l_y \cdot (q(y) p - p(y) q)$. -/
theorem evalRankOneOp_lie (y : Fin n → ℝ) (p q : MvPolynomial (Fin n) ℝ) :
    ⁅evalRankOneOp y p, evalRankOneOp y q⁆ =
      evalRankOneOp y (MvPolynomial.eval y q • p - MvPolynomial.eval y p • q) := by
  refine LinearMap.ext fun f ↦ ?_
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
    evalRankOneOp_mul, evalRankOneOp_mul]
  simp only [LinearMap.smul_apply, evalRankOneOp_apply, smul_sub, smul_comm (MvPolynomial.eval y f)]

theorem evalRankOneOp_injective (y : Fin n → ℝ) : Function.Injective (evalRankOneOp y) :=
  fun _ _ hpq ↦ by simpa using congrArg (fun A : PolyEnd n ↦ A 1) hpq

/-- The rank-one evaluation Lie algebra $\mathfrak{d}_y = \{l_y \cdot p \mid p \in
\mathbb{R}[x_1,\dots,x_n]\}$ (Eq. (L5126)). -/
@[nolint defsWithUnderscore]
def evalLieAlg (y : Fin n → ℝ) :
    LieSubalgebra ℝ (Module.End ℝ (MvPolynomial (Fin n) ℝ)) where
  carrier := Set.range (evalRankOneOp y)
  add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, evalRankOneOp_add y p q⟩
  zero_mem' := ⟨0, evalRankOneOp_zero y⟩
  smul_mem' := by rintro c _ ⟨p, rfl⟩; exact ⟨c • p, evalRankOneOp_smul y c p⟩
  lie_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨MvPolynomial.eval y q • p - MvPolynomial.eval y p • q, (evalRankOneOp_lie y p q).symm⟩

@[simp, grind =]
theorem mem_evalLieAlg_iff {y : Fin n → ℝ} {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    A ∈ evalLieAlg y ↔ ∃ p : MvPolynomial (Fin n) ℝ, evalRankOneOp y p = A := by rfl

/-- Part (i) of Example 129:
$\mathfrak{d}_y \subseteq \mathfrak{d}$. -/
theorem evalLieAlg_subset_fdSet (y : Fin n → ℝ) :
    (evalLieAlg y : Set (Module.End ℝ (MvPolynomial (Fin n) ℝ))) ⊆ fdSet n := by
  rintro _ ⟨p, rfl⟩
  rw [mem_fdSet_iff_forall_bddTotalDegree]
  intro f
  have hpow : ∀ k : ℕ, ((evalRankOneOp y p) ^ (k + 1)) f =
      ((MvPolynomial.eval y p) ^ k * MvPolynomial.eval y f) • p := fun k ↦ by
    induction k with
    | zero => simp [evalRankOneOp_apply]
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, evalRankOneOp_apply, smul_smul, pow_succ']
      ring_nf
  refine ⟨max f.totalDegree p.totalDegree, fun k ↦ ?_⟩
  rcases k with _ | k
  · simp
  · rw [hpow k]; exact (MvPolynomial.totalDegree_smul_le _ _).trans (le_max_right _ _)

/-- Part (ii) of Example 129: closure under linear combinations. -/
theorem evalLieAlg_linearCombo_mem {y : Fin n → ℝ}
    {A B : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ evalLieAlg y) (hB : B ∈ evalLieAlg y)
    (α β : ℝ) : α • A + β • B ∈ evalLieAlg y :=
  (evalLieAlg y).add_mem ((evalLieAlg y).smul_mem α hA) ((evalLieAlg y).smul_mem β hB)

/-- Part (iii) of Example 129:
closure under operator composition. -/
theorem evalLieAlg_mul_mem {y : Fin n → ℝ}
    {A B : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ evalLieAlg y) (hB : B ∈ evalLieAlg y) :
    A * B ∈ evalLieAlg y := by
  obtain ⟨p, rfl⟩ := hA; obtain ⟨q, rfl⟩ := hB
  exact ⟨MvPolynomial.eval y q • p, by rw [evalRankOneOp_smul, evalRankOneOp_mul]⟩

/-- Part (iv) of Example 129: closure under the Lie bracket. -/
theorem evalLieAlg_lie_mem {y : Fin n → ℝ}
    {A B : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ evalLieAlg y) (hB : B ∈ evalLieAlg y) :
    ⁅A, B⁆ ∈ evalLieAlg y := (evalLieAlg y).lie_mem hA hB

/-- Part (v) of Example 129 (LF-topology pointwise closedness): if
$A_k \in \mathfrak{d}_y$ converges pointwise in `polyLFTopology n ℝ` to a linear operator $A$, then
$A_k(1) \to A(1)$ and $A = l_y \cdot A(1) \in \mathfrak{d}_y$. -/
theorem evalLieAlg_seqClosed_polyLF {y : Fin n → ℝ}
    {Aseq : ℕ → Module.End ℝ (MvPolynomial (Fin n) ℝ)} {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hmem : ∀ k : ℕ, Aseq k ∈ evalLieAlg y)
    (htend : ∀ f : MvPolynomial (Fin n) ℝ,
      @Tendsto ℕ (MvPolynomial (Fin n) ℝ) (fun k ↦ Aseq k f) atTop
        (@nhds _ (polyLFTopology n ℝ) (A f))) :
    A = evalRankOneOp y (A 1) ∧ A ∈ evalLieAlg y := by
  let _ : TopologicalSpace (Poly n) := polyLFTopology n ℝ
  have : IsStrictLFSpace ℝ (Poly n) := isStrictLFSpace_polyLF n ℝ
  have : T2Space (Poly n) := t2Space_polyLF n ℝ
  have : ContinuousSMul ℝ (Poly n) := IsStrictLFSpace.continuousSMul (𝕜 := ℝ) (E := Poly n)
  have hAk : ∀ k : ℕ, Aseq k = evalRankOneOp y (Aseq k 1) := fun k ↦ by
    obtain ⟨p, hp⟩ := hmem k; rw [← hp, evalRankOneOp_apply_one]
  have hAeq : A = evalRankOneOp y (A 1) := LinearMap.ext fun f ↦
    tendsto_nhds_unique
      ((htend f).congr fun k ↦ by conv_lhs => rw [hAk k]; rw [evalRankOneOp_apply])
      ((htend 1).const_smul (MvPolynomial.eval y f))
  exact ⟨hAeq, A 1, hAeq.symm⟩

/-- Part (v) of Example 129 (coefficientwise closedness): if
$A_k \in \mathfrak{d}_y$ converges pointwise in every monomial coefficient to $A$, then
$A = l_y \cdot A(1) \in \mathfrak{d}_y$. -/
theorem evalLieAlg_seqClosed_coeff {y : Fin n → ℝ}
    {Aseq : ℕ → Module.End ℝ (MvPolynomial (Fin n) ℝ)} {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hmem : ∀ k : ℕ, Aseq k ∈ evalLieAlg y)
    (htend : ∀ (f : MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ),
      Tendsto (fun k ↦ (Aseq k f).coeff α) atTop (𝓝 ((A f).coeff α))) :
    A = evalRankOneOp y (A 1) ∧ A ∈ evalLieAlg y := by
  have hAk : ∀ k : ℕ, Aseq k = evalRankOneOp y (Aseq k 1) := fun k ↦ by
    obtain ⟨p, hp⟩ := hmem k; rw [← hp, evalRankOneOp_apply_one]
  have hAeq : A = evalRankOneOp y (A 1) := LinearMap.ext fun f ↦ MvPolynomial.ext _ _ fun α ↦ by
    have h2 : Tendsto (fun k ↦ MvPolynomial.eval y f * (Aseq k 1).coeff α) atTop
        (𝓝 ((A f).coeff α)) := (htend f α).congr fun k ↦ by
      conv_lhs => rw [hAk k]
      rw [evalRankOneOp_apply, MvPolynomial.coeff_smul, smul_eq_mul]
    simpa [evalRankOneOp_apply, MvPolynomial.coeff_smul, smul_eq_mul] using
      tendsto_nhds_unique h2 ((htend 1 α).const_mul (MvPolynomial.eval y f))
  exact ⟨hAeq, A 1, hAeq.symm⟩

/-- Conclusion of Example 129: for $n \ge 1$, $\mathfrak{d}_y$ is
not contained in $\mathfrak{d}_{\mathcal{V}}$ for any finite-dimensional subspace cover
$\mathcal{V}$. -/
theorem evalLieAlg_not_le_fdSubspaceLieAlg [NeZero n] (y : Fin n → ℝ) :
    ¬ ∃ V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ),
        IsFiniteDimSubspaceCover V ∧ evalLieAlg y ≤ fdSubspaceLieAlg V := by
  rintro ⟨V, hV, hle⟩
  obtain ⟨i, h1⟩ := hV.2 (1 : Poly n)
  have htop : V i = ⊤ := eq_top_iff.mpr fun p _ ↦ by
    simpa [evalRankOneOp_apply_one] using hle (⟨p, rfl⟩ : evalRankOneOp y p ∈ evalLieAlg y) i 1 h1
  have : FiniteDimensional ℝ (V i) := hV.1 i
  have : FiniteDimensional ℝ (Poly n) :=
    Module.Finite.equiv ((LinearEquiv.ofEq (V i) ⊤ htop).trans Submodule.topEquiv)
  have : Infinite (Fin n →₀ ℕ) :=
    Infinite.of_injective (fun k : ℕ ↦ Finsupp.single (0 : Fin n) k) fun _ _ h ↦ by
      simpa using congrArg (fun f : Fin n →₀ ℕ ↦ f 0) h
  exact Infinite.not_finite (MvPolynomial.basisMonomials (Fin n) ℝ).linearIndependent.finite

end RankOneEvalLieAlg

end Papers.arxiv_2602_10926

end

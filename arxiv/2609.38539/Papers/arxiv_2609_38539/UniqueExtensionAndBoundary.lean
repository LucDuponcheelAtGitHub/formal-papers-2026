module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: James Tian,
"UCP Extension in Dimension Three", arXiv:2609.38539v1,
https://arxiv.org/abs/2609.38539. Original paper copyright (c) 2026 James Tian,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2609_38539.ReductionTheorem
public import PaperLib.Analysis.CStarAlgebra.Irreducible

/-!
# Unique Extension Property and Boundary Representations Under Dimension-Three Reduction

This module formalizes Corollary 3.1 and the boundary-representation
equivalence of Corollary 3.2 from James Tian, *UCP Extension in Dimension
Three* (`arXiv:2609.38539v1`, Section 3). All declarations live inside
`namespace Papers.arxiv_2609_38539`.

## Main declarations

- `amplifyStarAlgHom`, `amplifyStarAlgHom_apply`: the $m$-fold matrix amplification
  $\mathrm{id}_{M_m} \otimes \pi : M_m(A) \to \mathcal{B}(H^m)$ of a unital
  $\star$-representation $\pi : A \to \mathcal{B}(H)$.
- `HasUniqueExtensionProperty`, `hasUniqueExtensionProperty_def`,
  `hasUniqueExtensionProperty_reducedMap_iff`: for a UCP map
  $\phi : S \to B$ on a finite-dimensional operator subsystem $S$, $\phi$ has the unique
  extension property if and only if $\widehat{\phi} : R(S) \to M_{3r}(B)$ has the unique
  extension property.
- `isIrreducible_amplifyStarAlgHom_iff`, `IsBoundaryRepresentation`, `isBoundaryRepresentation_def`,
  `isBoundaryRepresentation_reducedSystem_iff` (Corollary 3.2, `ucp.tex:1073-1079`, first
  assertion): irreducibility and the boundary-representation property are preserved under passing
  from $S \subset A$ to $R(S) \subset M_{3r}(A)$.

## Source correspondence

Cites `ucp.tex` (`arXiv:2609.38539v1`):
- Corollary 3.1 (`ucp.tex:1042-1046`): `HasUniqueExtensionProperty`,
  `hasUniqueExtensionProperty_reducedMap_iff`.
- Corollary 3.2 (`ucp.tex:1073-1079`): `amplifyStarAlgHom`, `isIrreducible_amplifyStarAlgHom_iff`,
  `IsBoundaryRepresentation`, `isBoundaryRepresentation_reducedSystem_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38539

open CStarAlgebra CStarMatrix OperatorSubsystem
open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix

/-! ### Matrix operator identification and representation amplification -/

section MatrixOpEquiv

/-- Underlying `R`-linear map of a $\star$-algebra equivalence. -/
@[expose, nolint defsWithUnderscore]
def starAlgEquivToLinearMap {R B₁ B₂ : Type*} [CommSemiring R] [Semiring B₁]
    [Semiring B₂] [Algebra R B₁] [Algebra R B₂] [Star B₁] [Star B₂] (e : B₁ ≃⋆ₐ[R] B₂) :
    B₁ →ₗ[R] B₂ :=
  e.toStarAlgHom.toAlgHom.toLinearMap

/-- Pointwise extensionality for completely positive maps. -/
lemma cp_ext {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {Φ Ψ : A →CP B}
    (h : ∀ a, Φ a = Ψ a) : Φ = Ψ := by
  cases Φ; cases Ψ; congr 1; exact LinearMap.ext h

/-- Coordinate inclusion $H \to H^m$ into the $j$-th summand of `PiLp 2`. -/
@[expose, nolint defsWithUnderscore]
def coordIncl {m : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (j : Fin m) :
    H →L[ℂ] PiLp 2 (fun _ : Fin m ↦ H) :=
  let f : H →ₗ[ℂ] PiLp 2 (fun _ : Fin m ↦ H) :=
    { toFun := fun ξ ↦ PiLp.single 2 j ξ
      map_add' := fun ξ η ↦ PiLp.ext fun i ↦ by
        simp only [PiLp.add_apply, PiLp.single_apply]
        by_cases hi : i = j <;> simp [hi]
      map_smul' := fun c ξ ↦ PiLp.ext fun i ↦ by
        simp only [PiLp.smul_apply, PiLp.single_apply, RingHom.id_apply]
        by_cases hi : i = j <;> simp [hi] }
  f.mkContinuous 1 fun ξ ↦ by simp [f, PiLp.norm_single]

private lemma coordIncl_apply {m : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (j : Fin m) (ξ : H) :
    coordIncl j ξ = PiLp.single 2 j ξ := rfl

/-- Coordinate projection $H^m \to H$ onto the $i$-th summand of `PiLp 2`. -/
@[expose, nolint defsWithUnderscore]
def coordProj {m : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (i : Fin m) :
    PiLp 2 (fun _ : Fin m ↦ H) →L[ℂ] H :=
  let f : PiLp 2 (fun _ : Fin m ↦ H) →ₗ[ℂ] H :=
    { toFun := fun x ↦ x.ofLp i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  f.mkContinuous 1 fun x ↦ by
    change ‖x.ofLp i‖ ≤ 1 * ‖x‖
    rw [one_mul]
    exact PiLp.norm_apply_le x i

private lemma coordProj_apply {m : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (i : Fin m)
    (x : PiLp 2 (fun _ : Fin m ↦ H)) :
    coordProj i x = x.ofLp i := rfl

/-- Block operator on $H^m$ associated to a matrix `M : CStarMatrix (Fin m) (Fin m) (H →L[ℂ] H)`. -/
@[expose, nolint defsWithUnderscore]
def opBlock {m : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]
    (M : CStarMatrix (Fin m) (Fin m) (H →L[ℂ] H)) :
    PiLp 2 (fun _ : Fin m ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin m ↦ H) :=
  let f : PiLp 2 (fun _ : Fin m ↦ H) →ₗ[ℂ] PiLp 2 (fun _ : Fin m ↦ H) :=
    { toFun := fun x ↦ (WithLp.equiv 2 (Fin m → H)).symm fun i ↦ ∑ j : Fin m, M i j (x.ofLp j)
      map_add' := fun x y ↦ PiLp.ext fun i ↦ by
        simp only [WithLp.equiv_symm_apply, PiLp.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ PiLp.ext fun i ↦ by
        simp only [WithLp.equiv_symm_apply, PiLp.smul_apply, map_smul, Finset.smul_sum,
          RingHom.id_apply] }
  f.mkContinuous (∑ i : Fin m, ∑ j : Fin m, ‖M i j‖) fun x ↦ by
    have hsq : ‖f x‖ ^ 2 ≤ (∑ i : Fin m, ‖(f x).ofLp i‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
    have hnorm : ‖f x‖ ≤ ∑ i : Fin m, ‖(f x).ofLp i‖ := by
      nlinarith [norm_nonneg (f x), Finset.sum_nonneg (s := Finset.univ)
        (fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg ((f x).ofLp i))]
    calc ‖f x‖
        ≤ ∑ i : Fin m, ‖∑ j : Fin m, M i j (x.ofLp j)‖ := hnorm
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖M i j (x.ofLp j)‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖M i j‖ * ‖x‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            (M i j).le_opNorm (x.ofLp j) |>.trans
              (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _))
      _ = (∑ i : Fin m, ∑ j : Fin m, ‖M i j‖) * ‖x‖ := by
          simp_rw [← Finset.sum_mul]

/-- Entrywise evaluation of `opBlock M`. -/
lemma opBlock_apply {m : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]
    (M : CStarMatrix (Fin m) (Fin m) (H →L[ℂ] H))
    (x : PiLp 2 (fun _ : Fin m ↦ H)) (i : Fin m) :
    (opBlock M x).ofLp i = ∑ j : Fin m, M i j (x.ofLp j) := rfl

/-- Canonical $\star$-algebra isomorphism $M_m(\mathcal{B}(H)) \simeq^\star \mathcal{B}(H^m)$. -/
@[expose, nolint defsWithUnderscore]
def blockOpEquiv (m : ℕ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    CStarMatrix (Fin m) (Fin m) (H →L[ℂ] H) ≃⋆ₐ[ℂ]
      (PiLp 2 (fun _ : Fin m ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin m ↦ H)) where
  toFun := opBlock
  invFun T := CStarMatrix.ofMatrix (Matrix.of fun i j ↦
    (coordProj i).comp (T.comp (coordIncl j)))
  left_inv M := by
    ext i j ξ
    change (opBlock M (PiLp.single 2 j ξ)).ofLp i = M i j ξ
    rw [opBlock_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  right_inv T := by
    ext x i
    rw [opBlock_apply]
    have hx_sum : x = ∑ j : Fin m, PiLp.single 2 j (x.ofLp j) := by
      refine PiLp.ext fun k ↦ ?_
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    calc (∑ j : Fin m, (T (PiLp.single 2 j (x.ofLp j))).ofLp i)
        = (∑ j : Fin m, (T (PiLp.single 2 j (x.ofLp j))).ofLp) i := (Finset.sum_apply _ _ _).symm
      _ = (∑ j : Fin m, T (PiLp.single 2 j (x.ofLp j))).ofLp i := by rw [← WithLp.ofLp_sum]
      _ = (T (∑ j : Fin m, PiLp.single 2 j (x.ofLp j))).ofLp i := by rw [← map_sum]
      _ = (T x).ofLp i := by rw [← hx_sum]
  map_mul' M N := by
    ext x i
    change (∑ j : Fin m, (∑ k : Fin m, M i k * N k j) (x.ofLp j)) =
      ∑ k : Fin m, M i k (∑ j : Fin m, N k j (x.ofLp j))
    simp only [_root_.sum_apply, _root_.mul_apply_eq_comp, map_sum]
    exact Finset.sum_comm
  map_add' M N := by
    ext x i
    simp [opBlock_apply, Finset.sum_add_distrib]
  map_smul' c M := by
    ext x i
    simp [opBlock_apply, Finset.smul_sum]
  map_star' M := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.eq_adjoint_iff _ _ |>.mpr fun x y ↦ ?_
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp_rw [opBlock_apply, CStarMatrix.star_apply, ContinuousLinearMap.star_eq_adjoint,
      sum_inner, inner_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact ContinuousLinearMap.adjoint_inner_left (M i j) (y.ofLp j) (x.ofLp i)

/-- Entrywise application of a unital $\star$-homomorphism on `Fin m × Fin m` matrices. -/
@[expose, nolint defsWithUnderscore]
def entryMapHom {m : ℕ} {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]
    (ρ : B →⋆ₐ[ℂ] C) :
    CStarMatrix (Fin m) (Fin m) B →⋆ₐ[ℂ] CStarMatrix (Fin m) (Fin m) C where
  toFun M := M.map ρ
  map_one' := by
    ext i j
    simp only [CStarMatrix.map_apply, CStarMatrix.one_apply]
    split_ifs <;> simp
  map_mul' M N := by ext i j; simp [CStarMatrix.mul_apply, map_sum, map_mul]
  map_zero' := by ext i j; simp
  map_add' M N := by ext i j; simp
  map_star' M := by ext i j; simp [CStarMatrix.star_apply, map_star]
  commutes' c := by
    ext i j
    simp only [CStarMatrix.map_apply, CStarMatrix.algebraMap_apply]
    split_ifs
    · exact AlgHom.commutes ρ.toAlgHom c
    · exact map_zero ρ

/-- The $m$-fold matrix amplification $\mathrm{id}_{M_m} \otimes \pi : M_m(A) \to
\mathcal{B}(H^m)$ of a unital $\star$-representation $\pi : A \to \mathcal{B}(H)$. -/
@[expose, nolint defsWithUnderscore]
def amplifyStarAlgHom (m : ℕ) {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    CStarMatrix (Fin m) (Fin m) A →⋆ₐ[ℂ]
      (PiLp 2 (fun _ : Fin m ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin m ↦ H)) :=
  (blockOpEquiv m H).toStarAlgHom.comp (entryMapHom π)

/-- Explicit action of `amplifyStarAlgHom m π` on a matrix `M` and vector `x`. -/
theorem amplifyStarAlgHom_apply (m : ℕ) {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (M : CStarMatrix (Fin m) (Fin m) A)
    (x : PiLp 2 (fun _ : Fin m ↦ H)) (i : Fin m) :
    (amplifyStarAlgHom m π M x).ofLp i = ∑ j : Fin m, π (M i j) (x.ofLp j) := rfl

end MatrixOpEquiv

/-! ### Unique extension property -/

section UniqueExtensionProperty

/-- A linear map `φ : S →ₗ[ℂ] B` from a concrete operator subsystem `S : OperatorSubsystem A`
into a unital C⋆-algebra `B` has the **unique extension property** if `ucpExtensionSet S φ`
consists of a single UCP map `ψ`, and every UCP extension `ψ ∈ ucpExtensionSet S φ` is a unital
$\star$-homomorphism `A →⋆ₐ[ℂ] B`. -/
@[expose, nolint defsWithUnderscore]
def HasUniqueExtensionProperty {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : OperatorSubsystem A) (φ : S →ₗ[ℂ] B) : Prop :=
  (∃! ψ : A →CP B, ψ ∈ ucpExtensionSet S φ) ∧
    ∀ ψ ∈ ucpExtensionSet S φ,
      ∃ π : A →⋆ₐ[ℂ] B, ψ.toLinearMap = π.toAlgHom.toLinearMap

/-- Definitional unfolding of `HasUniqueExtensionProperty`. -/
theorem hasUniqueExtensionProperty_def {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : OperatorSubsystem A) (φ : S →ₗ[ℂ] B) :
    HasUniqueExtensionProperty S φ =
      ((∃! ψ : A →CP B, ψ ∈ ucpExtensionSet S φ) ∧
        ∀ ψ ∈ ucpExtensionSet S φ,
          ∃ π : A →⋆ₐ[ℂ] B, ψ.toLinearMap = π.toAlgHom.toLinearMap) := rfl

/-- **Unique extension property equivalence**: for a UCP map
$\phi : S \to B$ on a finite-dimensional operator subsystem $S$, $\phi$ has the unique extension
property if and only if $\widehat{\phi} : R(S) \to M_{3r}(B)$ has the unique extension property.
-/
theorem hasUniqueExtensionProperty_reducedMap_iff {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : OperatorSubsystem A) [FiniteDimensional ℂ S]
    {φ : S →ₗ[ℂ] B} (hφ : IsSubsystemUCP S φ) :
    HasUniqueExtensionProperty S φ ↔
      HasUniqueExtensionProperty (reducedSystem S) (reducedMap S φ) := by
  set r := reductionRank S
  let e := ucpExtensionEquiv S hφ
  constructor
  · rintro ⟨⟨ψ₀, hψ₀, hψ₀_uniq⟩, hψ_hom⟩
    refine ⟨⟨e ⟨ψ₀, hψ₀⟩, (e ⟨ψ₀, hψ₀⟩).2, fun Ψ hΨ ↦ ?_⟩, fun Ψ hΨ ↦ ?_⟩
    · have hinv : e.symm ⟨Ψ, hΨ⟩ = ⟨ψ₀, hψ₀⟩ :=
        Subtype.ext (hψ₀_uniq (e.symm ⟨Ψ, hΨ⟩).1 (e.symm ⟨Ψ, hΨ⟩).2)
      exact congrArg Subtype.val ((e.apply_symm_apply ⟨Ψ, hΨ⟩).symm.trans (congrArg e hinv))
    · obtain ⟨ψ, ⟨hψ_ext, hψ_amp⟩, _⟩ :=
        existsUnique_ucpExtension_of_extends_reducedMap S hφ hΨ
      obtain ⟨π, hπ⟩ := hψ_hom ψ hψ_ext
      refine ⟨entryMapHom π, ?_⟩
      rw [← hψ_amp]
      refine LinearMap.ext fun M ↦ ?_
      ext i j
      change ψ (M i j) = π (M i j)
      exact DFunLike.congr_fun hπ (M i j)
  · rintro ⟨⟨Ψ₀, hΨ₀, hΨ₀_uniq⟩, hΨ_hom⟩
    refine ⟨⟨(e.symm ⟨Ψ₀, hΨ₀⟩).1, (e.symm ⟨Ψ₀, hΨ₀⟩).2, fun ψ hψ ↦ ?_⟩, fun ψ hψ ↦ ?_⟩
    · have happ : e ⟨ψ, hψ⟩ = ⟨Ψ₀, hΨ₀⟩ :=
        Subtype.ext (hΨ₀_uniq (e ⟨ψ, hψ⟩).1 (e ⟨ψ, hψ⟩).2)
      exact congrArg Subtype.val (((e.symm_apply_apply ⟨ψ, hψ⟩).symm).trans (congrArg e.symm happ))
    · obtain ⟨πM, hπM⟩ := hΨ_hom (CStarMatrix.amplifyCP (Fin (3 * r)) ψ)
        (amplifyCP_mem_ucpExtensionSet_reducedMap S hψ)
      let i₀ : Fin (3 * r) := ⟨0, by have := one_le_reductionRank S; omega⟩
      have hψ_mul : ∀ a b : A, ψ (a * b) = ψ a * ψ b := by
        intro a b
        have hmul_mat : singleEntry i₀ i₀ (a * b) =
            singleEntry i₀ i₀ a * singleEntry i₀ i₀ b := by
          rw [singleEntry_mul_singleEntry]; simp
        have hπM_mul := congrArg (fun M ↦ M i₀ i₀)
          (map_mul πM (singleEntry i₀ i₀ a) (singleEntry i₀ i₀ b))
        have hΨ_eq (x : A) : πM (singleEntry i₀ i₀ x) i₀ i₀ = ψ x := by
          have h1 : πM (singleEntry i₀ i₀ x) =
              CStarMatrix.amplifyCP (Fin (3 * r)) ψ (singleEntry i₀ i₀ x) :=
            (DFunLike.congr_fun hπM (singleEntry i₀ i₀ x)).symm
          rw [h1]
          simp [CStarMatrix.amplifyCP_apply]
        rw [← hmul_mat, hΨ_eq (a * b), CStarMatrix.mul_apply, Finset.sum_eq_single i₀] at hπM_mul
        · simpa [hΨ_eq] using hπM_mul
        · intro j _ hj
          have h0 : πM (singleEntry i₀ i₀ a) i₀ j = 0 := by
            have h1 : πM (singleEntry i₀ i₀ a) =
                CStarMatrix.amplifyCP (Fin (3 * r)) ψ (singleEntry i₀ i₀ a) :=
              (DFunLike.congr_fun hπM (singleEntry i₀ i₀ a)).symm
            rw [h1]
            simp [CStarMatrix.amplifyCP_apply, hj.symm]
          simp [h0]
        · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
      let π : A →⋆ₐ[ℂ] B :=
        { toFun := ψ
          map_one' := hψ.1
          map_mul' := hψ_mul
          map_zero' := map_zero ψ
          map_add' := map_add ψ
          commutes' := fun c ↦ by
            rw [Algebra.algebraMap_eq_smul_one, map_smul, hψ.1, Algebra.algebraMap_eq_smul_one]
          map_star' := ψ.cstar_map_star }
      exact ⟨π, rfl⟩

end UniqueExtensionProperty

/-! ### Irreducibility and boundary representations -/

section BoundaryRepresentations

private def diagMatrix {m : ℕ} {B : Type*} [Zero B] (x : B) :
    CStarMatrix (Fin m) (Fin m) B :=
  CStarMatrix.ofMatrix (Matrix.diagonal fun _ ↦ x)

private lemma diagMatrix_apply {m : ℕ} {B : Type*} [Zero B] (x : B) (i j : Fin m) :
    diagMatrix x i j = if i = j then x else 0 := by
  simp [diagMatrix, Matrix.diagonal_apply]

/-- A unital $\star$-representation $\pi : A \to \mathcal{B}(H)$ is irreducible if and only if its
$m$-fold matrix amplification $\mathrm{id}_{M_m} \otimes \pi$ is irreducible ($m \ge 1$). -/
theorem isIrreducible_amplifyStarAlgHom_iff (m : ℕ) [NeZero m] {A H : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    π.toNonUnitalStarAlgHom.IsIrreducible ↔
      (amplifyStarAlgHom m π).toNonUnitalStarAlgHom.IsIrreducible := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  rw [NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot,
    NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot]
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  let e := blockOpEquiv m H
  have hne : π.toNonUnitalStarAlgHom ≠ 0 ↔ (amplifyStarAlgHom m π).toNonUnitalStarAlgHom ≠ 0 := by
    constructor
    · intro hπ hamp0
      apply hπ
      ext a ξ
      have hξ := congrArg (fun T ↦ (T (PiLp.single 2 i₀ ξ)).ofLp i₀)
        (DFunLike.congr_fun hamp0 (singleEntry i₀ i₀ a))
      change (amplifyStarAlgHom m π (singleEntry i₀ i₀ a) (PiLp.single 2 i₀ ξ)).ofLp i₀ = 0 at hξ
      rw [amplifyStarAlgHom_apply, Finset.sum_eq_single i₀] at hξ
      · simpa using hξ
      · intro j _ hj; simp [hj]
      · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
    · intro hamp0 hπ
      apply hamp0
      refine NonUnitalStarAlgHom.ext fun M ↦ e.symm.injective ?_
      simp only [NonUnitalStarAlgHom.zero_apply, map_zero]
      refine CStarMatrix.ext fun i j ↦ ?_
      change (e.symm (e (M.map π))) i j = (0 : CStarMatrix _ _ _) i j
      rw [StarAlgEquiv.symm_apply_apply]
      change π (M i j) = 0
      exact DFunLike.congr_fun hπ (M i j)
  have hcomm : π.toNonUnitalStarAlgHom.commutant = ⊥ ↔
      (amplifyStarAlgHom m π).toNonUnitalStarAlgHom.commutant = ⊥ := by
    constructor
    · intro hbot
      refine eq_bot_iff.mpr fun T hT ↦ ?_
      rw [NonUnitalStarAlgHom.mem_commutant_iff] at hT
      let M₀ := e.symm T
      have hscal_comm : ∀ k l : Fin m,
          M₀ * scalarStarAlgHom (Fin m) (H →L[ℂ] H) (stdBasis k l) =
            scalarStarAlgHom (Fin m) (H →L[ℂ] H) (stdBasis k l) * M₀ := by
        intro k l
        have h1 := hT (scalarStarAlgHom (Fin m) A (stdBasis k l))
        have hamp : (amplifyStarAlgHom m π).toNonUnitalStarAlgHom
            (scalarStarAlgHom (Fin m) A (stdBasis k l)) =
            e (scalarStarAlgHom (Fin m) (H →L[ℂ] H) (stdBasis k l)) := by
          ext x i
          change (amplifyStarAlgHom m π (scalarStarAlgHom (Fin m) A (stdBasis k l)) x).ofLp i =
            (opBlock (scalarStarAlgHom (Fin m) (H →L[ℂ] H) (stdBasis k l)) x).ofLp i
          simp only [amplifyStarAlgHom_apply, opBlock_apply, scalarStarAlgHom_apply,
            Algebra.algebraMap_eq_smul_one, map_smul, map_one]
        rw [hamp] at h1
        have h2 := congrArg e.symm h1
        simpa [M₀, map_mul] using h2
      have hoff : ∀ i j : Fin m, i ≠ j → M₀ i j = 0 := by
        intro i j hij
        have h := CStarMatrix.ext_iff.mpr (hscal_comm i i) i j
        simp only [CStarMatrix.mul_apply, scalarStarAlgHom_apply, stdBasis_apply,
          Algebra.algebraMap_eq_smul_one] at h
        rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at h
        · simpa [hij] using h.symm
        · intro q _ hq; simp [hq.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro q _ hq; simp [hq.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hdiag : ∀ i : Fin m, M₀ i i = M₀ i₀ i₀ := by
        intro i
        have h := CStarMatrix.ext_iff.mpr (hscal_comm i i₀) i i₀
        simp only [CStarMatrix.mul_apply, scalarStarAlgHom_apply, stdBasis_apply,
          Algebra.algebraMap_eq_smul_one] at h
        rw [Finset.sum_eq_single i, Finset.sum_eq_single i₀] at h
        · simpa using h
        · intro q _ hq; simp [hq.symm]
        · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
        · intro q _ hq; simp [hq.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hS_comm : M₀ i₀ i₀ ∈ π.toNonUnitalStarAlgHom.commutant := by
        rw [NonUnitalStarAlgHom.mem_commutant_iff]
        intro a
        have h1 := hT (diagMatrix a)
        have hamp : (amplifyStarAlgHom m π).toNonUnitalStarAlgHom (diagMatrix a) =
            e (diagMatrix (π a)) := by
          ext x i
          change (amplifyStarAlgHom m π (diagMatrix a) x).ofLp i =
            (opBlock (diagMatrix (π a)) x).ofLp i
          simp only [amplifyStarAlgHom_apply, opBlock_apply, diagMatrix_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp
        rw [hamp] at h1
        have h2 := CStarMatrix.ext_iff.mpr (congrArg e.symm h1) i₀ i₀
        simp only [map_mul, StarAlgEquiv.symm_apply_apply, CStarMatrix.mul_apply,
          diagMatrix_apply] at h2
        rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀] at h2
        · simpa [M₀] using h2
        · intro q _ hq; simp [hq.symm]
        · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
        · intro q _ hq; simp [hq]
        · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
      have hS_bot : M₀ i₀ i₀ ∈ (⊥ : VonNeumannAlgebra H).toStarSubalgebra := by
        rw [← hbot]; exact hS_comm
      rw [VonNeumannAlgebra.toStarSubalgebra_bot, StarSubalgebra.mem_bot] at hS_bot
      obtain ⟨c, hc⟩ := hS_bot
      have hT_scal : T = algebraMap ℂ
          (PiLp 2 (fun _ : Fin m ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin m ↦ H)) c := by
        apply e.symm.injective
        refine CStarMatrix.ext fun i j ↦ ?_
        change M₀ i j = (e.symm (algebraMap ℂ _ c)) i j
        by_cases hij : i = j
        · subst hij
          rw [hdiag i, ← hc]
          ext ξ
          simp [e, blockOpEquiv, coordProj_apply, coordIncl_apply, Algebra.algebraMap_eq_smul_one]
        · rw [hoff i j hij]
          ext ξ
          simp [e, blockOpEquiv, coordProj_apply, coordIncl_apply, Algebra.algebraMap_eq_smul_one,
            hij]
      have hT_bot : T ∈
          (⊥ : VonNeumannAlgebra (PiLp 2 (fun _ : Fin m ↦ H))).toStarSubalgebra := by
        rw [hT_scal, VonNeumannAlgebra.toStarSubalgebra_bot, StarSubalgebra.mem_bot]
        exact ⟨c, rfl⟩
      exact hT_bot
    · intro hbot
      refine eq_bot_iff.mpr fun X hX ↦ ?_
      rw [NonUnitalStarAlgHom.mem_commutant_iff] at hX
      let T := e (diagMatrix X)
      have hT_comm : T ∈ (amplifyStarAlgHom m π).toNonUnitalStarAlgHom.commutant := by
        rw [NonUnitalStarAlgHom.mem_commutant_iff]
        intro M
        apply e.symm.injective
        change e.symm (e (diagMatrix X) * e (M.map π)) =
          e.symm (e (M.map π) * e (diagMatrix X))
        rw [← map_mul, ← map_mul, StarAlgEquiv.symm_apply_apply, StarAlgEquiv.symm_apply_apply]
        refine CStarMatrix.ext fun i j ↦ ?_
        simp only [CStarMatrix.mul_apply, diagMatrix_apply, CStarMatrix.map_apply]
        rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
        · simpa using hX (M i j)
        · intro q _ hq; simp [hq]
        · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro q _ hq; simp [hq.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hT_bot : T ∈
          (⊥ : VonNeumannAlgebra (PiLp 2 (fun _ : Fin m ↦ H))).toStarSubalgebra := by
        rw [← hbot]; exact hT_comm
      rw [VonNeumannAlgebra.toStarSubalgebra_bot, StarSubalgebra.mem_bot] at hT_bot
      obtain ⟨c, hc⟩ := hT_bot
      have hX_scal : X = algebraMap ℂ (H →L[ℂ] H) c := by
        have h0 := CStarMatrix.ext_iff.mpr (congrArg e.symm hc) i₀ i₀
        simp only [T, StarAlgEquiv.symm_apply_apply, diagMatrix_apply, ↓reduceIte] at h0
        rw [← h0]
        ext ξ
        simp [e, blockOpEquiv, coordProj_apply, coordIncl_apply, Algebra.algebraMap_eq_smul_one]
      have hX_bot : X ∈ (⊥ : VonNeumannAlgebra H).toStarSubalgebra := by
        rw [hX_scal, VonNeumannAlgebra.toStarSubalgebra_bot, StarSubalgebra.mem_bot]
        exact ⟨c, rfl⟩
      exact hX_bot
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hne.mp h1, hcomm.mp h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hne.mpr h1, hcomm.mpr h2⟩⟩

/-- An irreducible unital $\star$-representation $\pi : A \to \mathcal{B}(H)$ is a **boundary
representation** for a concrete operator subsystem $S \subset A$ if $\pi$ is irreducible and
$\pi|_S$ has the unique extension property. -/
@[expose, nolint defsWithUnderscore]
def IsBoundaryRepresentation {A H : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : OperatorSubsystem A) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  π.toNonUnitalStarAlgHom.IsIrreducible ∧
    HasUniqueExtensionProperty S (π.toAlgHom.toLinearMap.comp S.subtype)

/-- Definitional unfolding of `IsBoundaryRepresentation`. -/
theorem isBoundaryRepresentation_def {A H : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : OperatorSubsystem A) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    IsBoundaryRepresentation S π =
      (π.toNonUnitalStarAlgHom.IsIrreducible ∧
        HasUniqueExtensionProperty S (π.toAlgHom.toLinearMap.comp S.subtype)) := rfl

/-- Invariance of `HasUniqueExtensionProperty` under post-composition with a $\star$-isomorphism
$B_1 \simeq^\star B_2$. -/
theorem hasUniqueExtensionProperty_conj_equiv {M B₁ B₂ : Type*}
    [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    [CStarAlgebra B₁] [PartialOrder B₁] [StarOrderedRing B₁]
    [CStarAlgebra B₂] [PartialOrder B₂] [StarOrderedRing B₂]
    (R : OperatorSubsystem M) (φ : R →ₗ[ℂ] B₁)
    (e : B₁ ≃⋆ₐ[ℂ] B₂) :
    HasUniqueExtensionProperty R φ ↔
      HasUniqueExtensionProperty R ((starAlgEquivToLinearMap e).comp φ) := by
  let mapCP (Φ : M →CP B₁) : M →CP B₂ :=
    { toLinearMap := (starAlgEquivToLinearMap e).comp Φ.toLinearMap
      map_cstarMatrix_nonneg' := fun k X hX ↦ by
        have heq : X.map ((starAlgEquivToLinearMap e).comp Φ.toLinearMap) =
            CStarMatrix.mapₙₐ e.toNonUnitalStarAlgHom (X.map Φ) := by ext i j; rfl
        rw [heq]
        exact map_nonneg (CStarMatrix.mapₙₐ e.toNonUnitalStarAlgHom)
          (Φ.map_cstarMatrix_nonneg' k X hX) }
  let invCP (Ψ : M →CP B₂) : M →CP B₁ :=
    { toLinearMap := (starAlgEquivToLinearMap e.symm).comp Ψ.toLinearMap
      map_cstarMatrix_nonneg' := fun k X hX ↦ by
        have heq : X.map ((starAlgEquivToLinearMap e.symm).comp Ψ.toLinearMap) =
            CStarMatrix.mapₙₐ e.symm.toNonUnitalStarAlgHom (X.map Ψ) := by ext i j; rfl
        rw [heq]
        exact map_nonneg (CStarMatrix.mapₙₐ e.symm.toNonUnitalStarAlgHom)
          (Ψ.map_cstarMatrix_nonneg' k X hX) }
  have hinv_map (Φ : M →CP B₁) : invCP (mapCP Φ) = Φ :=
    cp_ext fun a ↦ e.symm_apply_apply (Φ a)
  have hmap_inv (Ψ : M →CP B₂) : mapCP (invCP Ψ) = Ψ :=
    cp_ext fun a ↦ e.apply_symm_apply (Ψ a)
  have hmem_map {Φ : M →CP B₁} (hΦ : Φ ∈ ucpExtensionSet R φ) :
      mapCP Φ ∈ ucpExtensionSet R ((starAlgEquivToLinearMap e).comp φ) :=
    ⟨by change e (Φ 1) = 1; rw [hΦ.1, map_one],
     fun x ↦ by change e (Φ (x : M)) = e (φ x); rw [hΦ.2 x]⟩
  have hmem_inv {Ψ : M →CP B₂}
      (hΨ : Ψ ∈ ucpExtensionSet R ((starAlgEquivToLinearMap e).comp φ)) :
      invCP Ψ ∈ ucpExtensionSet R φ :=
    ⟨by change e.symm (Ψ 1) = 1; rw [hΨ.1, map_one],
     fun x ↦ by
       change e.symm (Ψ (x : M)) = φ x
       have hx : Ψ (x : M) = e (φ x) := hΨ.2 x
       rw [hx, e.symm_apply_apply]⟩
  constructor
  · rintro ⟨⟨Φ₀, hΦ₀, hΦ₀_uniq⟩, hΦ_hom⟩
    refine ⟨⟨mapCP Φ₀, hmem_map hΦ₀, fun Ψ hΨ ↦ ?_⟩, fun Ψ hΨ ↦ ?_⟩
    · rw [← hmap_inv Ψ, hΦ₀_uniq (invCP Ψ) (hmem_inv hΨ)]
    · obtain ⟨π, hπ⟩ := hΦ_hom (invCP Ψ) (hmem_inv hΨ)
      refine ⟨e.toStarAlgHom.comp π, ?_⟩
      rw [← hmap_inv Ψ]
      refine LinearMap.ext fun a ↦ ?_
      change e (invCP Ψ a) = e (π a)
      exact congrArg e (DFunLike.congr_fun hπ a)
  · rintro ⟨⟨Ψ₀, hΨ₀, hΨ₀_uniq⟩, hΨ_hom⟩
    refine ⟨⟨invCP Ψ₀, hmem_inv hΨ₀, fun Φ hΦ ↦ ?_⟩, fun Φ hΦ ↦ ?_⟩
    · rw [← hinv_map Φ, hΨ₀_uniq (mapCP Φ) (hmem_map hΦ)]
    · obtain ⟨πM, hπM⟩ := hΨ_hom (mapCP Φ) (hmem_map hΦ)
      refine ⟨e.symm.toStarAlgHom.comp πM, ?_⟩
      rw [← hinv_map Φ]
      refine LinearMap.ext fun a ↦ ?_
      change e.symm (mapCP Φ a) = e.symm (πM a)
      exact congrArg e.symm (DFunLike.congr_fun hπM a)

/-- **Boundary representation equivalence** (Corollary 3.2, `ucp.tex:1073-1079`, first assertion):
an irreducible unital $\star$-representation $\pi : A \to \mathcal{B}(H)$ is a boundary
representation for $S$ if and only if $\mathrm{id}_{M_{3r}} \otimes \pi$ is a boundary
representation for $R(S)$. -/
theorem isBoundaryRepresentation_reducedSystem_iff {A H : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : OperatorSubsystem A) [FiniteDimensional ℂ S] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    IsBoundaryRepresentation S π ↔
      IsBoundaryRepresentation (reducedSystem S)
        (amplifyStarAlgHom (3 * (reductionRank S)) π) := by
  set r := reductionRank S
  have : NeZero r := ⟨by have := one_le_reductionRank S; omega⟩
  have : Nonempty (Fin (3 * r)) :=
    Fin.pos_iff_nonempty.mp (by have := one_le_reductionRank S; omega)
  have hφ_ucp : IsSubsystemUCP S (π.toAlgHom.toLinearMap.comp S.subtype) :=
    ⟨by simp, fun k M hM ↦ by
      have heq : M.map (π.toAlgHom.toLinearMap.comp S.subtype) =
          CStarMatrix.mapₙₐ π.toNonUnitalStarAlgHom (M.map S.subtype) := by ext i j; rfl
      rw [heq]
      exact map_nonneg (CStarMatrix.mapₙₐ π.toNonUnitalStarAlgHom) hM⟩
  have hrest_eq : (amplifyStarAlgHom (3 * r) π).toAlgHom.toLinearMap.comp
      (reducedSystem S).subtype =
      (starAlgEquivToLinearMap (blockOpEquiv (3 * r) H)).comp
        (reducedMap S (π.toAlgHom.toLinearMap.comp S.subtype)) := by
    refine LinearMap.ext fun M ↦ ?_
    apply (blockOpEquiv (3 * r) H).symm.injective
    ext i j
    rfl
  rw [isBoundaryRepresentation_def, isBoundaryRepresentation_def,
    isIrreducible_amplifyStarAlgHom_iff (3 * r) π,
    hasUniqueExtensionProperty_reducedMap_iff S hφ_ucp,
    hasUniqueExtensionProperty_conj_equiv (reducedSystem S) _ (blockOpEquiv (3 * r) H),
    hrest_eq]

end BoundaryRepresentations

end Papers.arxiv_2609_38539

end

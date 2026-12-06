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

public import Papers.arxiv_2609_38539.ExtensionRigidity

/-!
# Unique Tensor Factorization and Dimension-Three Reduction of UCP Extension Sets

This module proves Lemma 2.4 and Theorem 2.1 of
James Tian, *UCP Extension in Dimension Three* (`arXiv:2609.38539v1`, Section 2). All
declarations live inside `namespace Papers.arxiv_2609_38539`.

## Main declarations

- `existsUnique_ucp_of_scalarMatrix_rigidity`: any UCP map
  $\Psi : M_{3r}(A) \to M_{3r}(B)$ containing $M_{3r}(\mathbb{C}) \otimes 1_A$ in its
  multiplicative domain and acting as the identity on scalar matrices admits a unique UCP map
  $\psi : A \to B$ such that $\Psi = \mathrm{id}_{M_{3r}} \otimes \psi$.
- `existsUnique_ucpExtension_of_extends_reducedMap`: every UCP extension $\Psi$ of
  $\widehat{\phi} : R(S) \to M_{3r}(B)$ arises as $\mathrm{id}_{M_{3r}} \otimes \psi$ for a
  unique UCP extension $\psi$ of $\phi$.
- `ucpExtensionEquiv`, `bijOn_amplifyCP_ucpExtensionSet`, `affine_bijOn_amplifyCP_ucpExtensionSet`:
  the affine bijection
  $\mathcal{E}_A(\phi, B) \to \mathcal{E}_{M_{3r}(A)}(\widehat{\phi}, M_{3r}(B))$,
  $\psi \mapsto \mathrm{id}_{M_{3r}} \otimes \psi$.
- `ucp_extension_reduction_dim_three`: complete statement of the
  dimension-three UCP extension reduction theorem for an arbitrary finite-dimensional operator
  subsystem $S \subset A = C^*(S)$.

## Source correspondence

Cites `ucp.tex` (`arXiv:2609.38539v1`):
- Lemma 2.4 (`ucp.tex:877-898`): `existsUnique_ucp_of_scalarMatrix_rigidity`.
- Theorem 2.1 (`ucp.tex:224-260`): `existsUnique_ucpExtension_of_extends_reducedMap`,
  `ucpExtensionEquiv`, `bijOn_amplifyCP_ucpExtensionSet`, `affine_bijOn_amplifyCP_ucpExtensionSet`,
  `ucp_extension_reduction_dim_three`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38539

open CStarAlgebra CStarMatrix OperatorSubsystem
open scoped CStarAlgebra ComplexOrder Matrix

/-! ### Unique tensor factorization from scalar-matrix rigidity -/

section TensorFactorization

/-- **Unique tensor factorization**: if
`Ψ : M_{3r}(A) →CP M_{3r}(B)` is unital completely positive, contains every scalar matrix
$z \otimes 1_A$ in its multiplicative domain, and satisfies $\Psi(z \otimes 1_A) = z \otimes 1_B$
for all $z \in M_{3r}(\mathbb{C})$, then there exists a unique UCP map `ψ : A →CP B` such that
$\Psi = \mathrm{id}_{M_{3r}} \otimes \psi$. -/
theorem existsUnique_ucp_of_scalarMatrix_rigidity
    {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : OperatorSubsystem A)
    (Ψ : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A →CP
      CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) B)
    (hΨ1 : Ψ 1 = 1)
    (hmd : ∀ z : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) ℂ,
      scalarStarAlgHom (Fin (3 * (reductionRank S))) A z ∈ Ψ.cstarMultiplicativeDomain hΨ1)
    (hscal : ∀ z : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) ℂ,
      Ψ (scalarStarAlgHom (Fin (3 * (reductionRank S))) A z) =
        scalarStarAlgHom (Fin (3 * (reductionRank S))) B z) :
    ∃! ψ : A →CP B, ψ 1 = 1 ∧
      Ψ = CStarMatrix.amplifyCP (Fin (3 * (reductionRank S))) ψ := by
  have : Nonempty (Fin (3 * (reductionRank S))) :=
    Fin.pos_iff_nonempty.mp (by have := one_le_reductionRank S; omega)
  exact CStarMatrix.existsUnique_ucp_of_scalarMatrix_mem_cstarMultiplicativeDomain
    Ψ hΨ1 hmd hscal

end TensorFactorization

/-! ### Affine bijection of UCP extension sets -/

section AffineBijection

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- For a finite-dimensional operator subsystem `S : OperatorSubsystem A` and any UCP map
`φ : S →ₗ[ℂ] B`, every UCP extension `Ψ ∈ ucpExtensionSet (reducedSystem S) (reducedMap S φ)`
has the form `CStarMatrix.amplifyCP (Fin (3 * (reductionRank S))) ψ` for a unique UCP extension
`ψ ∈ ucpExtensionSet S φ`. -/
theorem existsUnique_ucpExtension_of_extends_reducedMap
    (S : OperatorSubsystem A) [FiniteDimensional ℂ S]
    {φ : S →ₗ[ℂ] B} (hφ : IsSubsystemUCP S φ)
    {Ψ : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A →CP
      CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) B}
    (hΨ : Ψ ∈ ucpExtensionSet (reducedSystem S) (reducedMap S φ)) :
    ∃! ψ : A →CP B, ψ ∈ ucpExtensionSet S φ ∧
      CStarMatrix.amplifyCP (Fin (3 * (reductionRank S))) ψ = Ψ := by
  let r := reductionRank S
  have hmd := scalarStarAlgHom_mem_cstarMultiplicativeDomain_of_extends_reducedMap S hφ.1 hΨ
  have hscal := eq_scalarStarAlgHom_of_extends_reducedMap S hφ.1 hΨ
  obtain ⟨ψ, ⟨hψ1, hΨ_eq⟩, huniq⟩ :=
    existsUnique_ucp_of_scalarMatrix_rigidity S Ψ hΨ.1 hmd hscal
  have hψ_ext : ∀ x : S, ψ (x : A) = φ x := by
    have hK_eq : Ψ (reducedBlock S) = reducedBlockMap S φ :=
      hΨ.2 ⟨reducedBlock S, reducedBlock_mem_reducedSystem S⟩
    have hX_entry : ∀ p q : Fin r,
        ψ ((selfAdjointMatrixPack S) p q) =
          φ ⟨(selfAdjointMatrixPack S) p q, selfAdjointMatrixPack_mem S p q⟩ := by
      intro p q
      let u := finProdFinEquiv ((1 : Fin 3), p)
      let v := finProdFinEquiv ((1 : Fin 3), q)
      have huv : CStarMatrix.amplifyCP (Fin (3 * r)) ψ (reducedBlock S) u v =
          reducedBlockMap S φ u v :=
        CStarMatrix.ext_iff.mpr (by rw [← hΨ_eq]; exact hK_eq) u v
      have hlhs : CStarMatrix.amplifyCP (Fin (3 * r)) ψ (reducedBlock S) u v =
          ψ ((selfAdjointMatrixPack S) p q) := by
        rw [CStarMatrix.amplifyCP_apply, CStarMatrix.map_apply]
        congr 1
        rw [reducedBlock_def S, blockThreeEquiv_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply]
        rfl
      have hrhs : reducedBlockMap S φ u v =
          φ ⟨(selfAdjointMatrixPack S) p q, selfAdjointMatrixPack_mem S p q⟩ := by
        rw [reducedBlockMap_apply]
        congr 1
        apply Subtype.ext
        change (reducedBlock S) u v = (selfAdjointMatrixPack S) p q
        rw [reducedBlock_def S, blockThreeEquiv_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply]
        rfl
      exact hlhs.symm.trans (huv.trans hrhs)
    intro x
    by_cases hA : Nontrivial A
    · obtain ⟨y, hy_eq, hy_mem⟩ : ∃ y : A, (x : A) = y ∧ y ∈ Submodule.span ℂ
          (insert (1 : A) {y : A | ∃ p q, selfAdjointMatrixPack S p q = y}) :=
        ⟨(x : A), rfl, by
          rw [span_one_union_entries_selfAdjointMatrixPack S]
          exact x.2⟩
      induction hy_mem using Submodule.span_induction generalizing x with
      | mem z hz =>
        rcases hz with rfl | ⟨p, q, rfl⟩
        · have hx1 : x = 1 := Subtype.ext hy_eq
          rw [hy_eq, hx1, hψ1, hφ.1]
        · have hxpq : x = ⟨selfAdjointMatrixPack S p q, selfAdjointMatrixPack_mem S p q⟩ :=
            Subtype.ext hy_eq
          rw [hxpq]
          exact hX_entry p q
      | zero =>
        have hx0 : x = 0 := Subtype.ext hy_eq
        rw [hy_eq, hx0, map_zero, map_zero]
      | add u v hu hv ihu ihv =>
        let su : S := ⟨u, (span_one_union_entries_selfAdjointMatrixPack S).le hu⟩
        let sv : S := ⟨v, (span_one_union_entries_selfAdjointMatrixPack S).le hv⟩
        have hxuv : x = su + sv := Subtype.ext hy_eq
        rw [hy_eq, hxuv, map_add, map_add, ihu su rfl, ihv sv rfl]
      | smul c u hu ihu =>
        let su : S := ⟨u, (span_one_union_entries_selfAdjointMatrixPack S).le hu⟩
        have hxcu : x = c • su := Subtype.ext hy_eq
        rw [hy_eq, hxcu, map_smul, map_smul, ihu su rfl]
    · rw [not_nontrivial_iff_subsingleton] at hA
      rw [Subsingleton.elim x 1]
      exact hψ1.trans hφ.1.symm
  refine ⟨ψ, ⟨⟨hψ1, hψ_ext⟩, hΨ_eq.symm⟩, fun ψ' ⟨hψ', hΨ'⟩ ↦ ?_⟩
  exact huniq ψ' ⟨hψ'.1, hΨ'.symm⟩

/-- Explicit bijection `ucpExtensionEquiv : ucpExtensionSet S φ ≃
ucpExtensionSet (reducedSystem S) (reducedMap S φ)` sending $\psi \mapsto \mathrm{id}_{M_{3r}}
\otimes \psi$. -/
@[expose, nolint defsWithUnderscore]
def ucpExtensionEquiv (S : OperatorSubsystem A) [FiniteDimensional ℂ S]
    {φ : S →ₗ[ℂ] B} (hφ : IsSubsystemUCP S φ) :
    ucpExtensionSet S φ ≃ ucpExtensionSet (reducedSystem S) (reducedMap S φ) where
  toFun ψ :=
    ⟨CStarMatrix.amplifyCP (Fin (3 * (reductionRank S))) ψ.1,
      amplifyCP_mem_ucpExtensionSet_reducedMap S ψ.2⟩
  invFun Ψ :=
    ⟨Classical.choose (existsUnique_ucpExtension_of_extends_reducedMap S hφ Ψ.2),
      (Classical.choose_spec (existsUnique_ucpExtension_of_extends_reducedMap S hφ Ψ.2)).1.1⟩
  left_inv ψ := by
    apply Subtype.ext
    exact ((Classical.choose_spec
      (existsUnique_ucpExtension_of_extends_reducedMap S hφ
        (amplifyCP_mem_ucpExtensionSet_reducedMap S ψ.2))).2 ψ.1 ⟨ψ.2, rfl⟩).symm
  right_inv Ψ := by
    apply Subtype.ext
    exact (Classical.choose_spec
      (existsUnique_ucpExtension_of_extends_reducedMap S hφ Ψ.2)).1.2

/-- Evaluation of `ucpExtensionEquiv` on an extension `ψ`. -/
@[simp] theorem coe_ucpExtensionEquiv_apply (S : OperatorSubsystem A) [FiniteDimensional ℂ S]
    {φ : S →ₗ[ℂ] B} (hφ : IsSubsystemUCP S φ) (ψ : ucpExtensionSet S φ) :
    ((ucpExtensionEquiv S hφ ψ : ucpExtensionSet (reducedSystem S) (reducedMap S φ)) :
      CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A →CP
        CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) B) =
      CStarMatrix.amplifyCP (Fin (3 * (reductionRank S))) ψ.1 := rfl

/-- `CStarMatrix.amplifyCP (Fin (3 * (reductionRank S)))` restricts to a bijection
`Set.BijOn` from `ucpExtensionSet S φ` onto `ucpExtensionSet (reducedSystem S) (reducedMap S φ)`.
-/
theorem bijOn_amplifyCP_ucpExtensionSet (S : OperatorSubsystem A) [FiniteDimensional ℂ S]
    {φ : S →ₗ[ℂ] B} (hφ : IsSubsystemUCP S φ) :
    Set.BijOn (CStarMatrix.amplifyCP (Fin (3 * (reductionRank S))))
      (ucpExtensionSet S φ) (ucpExtensionSet (reducedSystem S) (reducedMap S φ)) := by
  refine ⟨fun ψ hψ ↦ amplifyCP_mem_ucpExtensionSet_reducedMap S hψ,
    fun ψ₁ hψ₁ ψ₂ hψ₂ hamp ↦ ?_, fun Ψ hΨ ↦ ?_⟩
  · have heq := (ucpExtensionEquiv S hφ).injective (Subtype.ext hamp :
      ucpExtensionEquiv S hφ ⟨ψ₁, hψ₁⟩ = ucpExtensionEquiv S hφ ⟨ψ₂, hψ₂⟩)
    exact congrArg Subtype.val heq
  · obtain ⟨ψ, ⟨hψ, hΨ_eq⟩, _⟩ := existsUnique_ucpExtension_of_extends_reducedMap S hφ hΨ
    exact ⟨ψ, hψ, hΨ_eq⟩

/-- `CStarMatrix.amplifyCP (Fin (3 * (reductionRank S)))` is an **affine bijection** between the
convex UCP extension sets `ucpExtensionSet S φ` and
`ucpExtensionSet (reducedSystem S) (reducedMap S φ)`. -/
theorem affine_bijOn_amplifyCP_ucpExtensionSet (S : OperatorSubsystem A) [FiniteDimensional ℂ S]
    {φ : S →ₗ[ℂ] B} (hφ : IsSubsystemUCP S φ) :
    Set.BijOn (CStarMatrix.amplifyCP (Fin (3 * (reductionRank S))))
        (ucpExtensionSet S φ) (ucpExtensionSet (reducedSystem S) (reducedMap S φ)) ∧
      ∀ (ψ₁ ψ₂ : A →CP B), ψ₁ ∈ ucpExtensionSet S φ → ψ₂ ∈ ucpExtensionSet S φ →
        ∀ (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t), s + t = 1 →
          CStarMatrix.amplifyCP (Fin (3 * (reductionRank S)))
              (nonnegComboCP ψ₁ ψ₂ s t hs ht) =
            nonnegComboCP (CStarMatrix.amplifyCP (Fin (3 * (reductionRank S))) ψ₁)
              (CStarMatrix.amplifyCP (Fin (3 * (reductionRank S))) ψ₂) s t hs ht :=
  ⟨bijOn_amplifyCP_ucpExtensionSet S hφ,
    fun ψ₁ ψ₂ _ _ s t hs ht _ ↦ amplifyCP_nonnegComboCP _ ψ₁ ψ₂ s t hs ht⟩

end AffineBijection

/-! ### Dimension-three UCP extension reduction theorem -/

section MainTheorem

universe uA uB

/-- **Dimension-three UCP extension reduction**: let
$S \subset A = C^*(S)$ be a finite-dimensional operator subsystem of a nontrivial unital complex
C⋆-algebra $A$, and put $r = \max\{1, \lceil\sqrt{\dim_{\mathbb{C}} S - 1}\rceil\}$. Then
$R(S) \subset M_{3r}(S)$ is a three-dimensional operator subsystem satisfying:
1. $\dim_{\mathbb{C}} R(S) = 3$ and $C^*(R(S)) = M_{3r}(A)$;
2. for every unital C⋆-algebra $B$ and every UCP map $\phi : S \to B$, the induced map
   $\widehat{\phi} : R(S) \to M_{3r}(B)$ is UCP and
   $\psi \mapsto \mathrm{id}_{M_{3r}} \otimes \psi$ is an affine bijection from
   $\mathcal{E}_A(\phi, B)$ onto $\mathcal{E}_{M_{3r}(A)}(\widehat{\phi}, M_{3r}(B))$;
3. there exists an operator $T \in M_{3r}(S)$ such that $R(S) = \mathrm{span}\{I, T, T^*\}$ and
   $C^*(T) = M_{3r}(A)$. -/
theorem ucp_extension_reduction_dim_three
    {A : Type uA} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (S : OperatorSubsystem A) [FiniteDimensional ℂ S] (hgen : S.cstarClosure = ⊤) :
    Module.finrank ℂ (reducedSystem S) = 3 ∧
      (reducedSystem S).cstarClosure = ⊤ ∧
      (∀ {B : Type uB} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
        (φ : S →ₗ[ℂ] B), IsSubsystemUCP S φ →
          IsSubsystemUCP (reducedSystem S) (reducedMap S φ) ∧
            Set.BijOn (CStarMatrix.amplifyCP (Fin (3 * (reductionRank S))))
              (ucpExtensionSet S φ) (ucpExtensionSet (reducedSystem S) (reducedMap S φ)) ∧
            ∀ (ψ₁ ψ₂ : A →CP B), ψ₁ ∈ ucpExtensionSet S φ → ψ₂ ∈ ucpExtensionSet S φ →
              ∀ (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t), s + t = 1 →
                CStarMatrix.amplifyCP (Fin (3 * (reductionRank S)))
                    (nonnegComboCP ψ₁ ψ₂ s t hs ht) =
                  nonnegComboCP (CStarMatrix.amplifyCP (Fin (3 * (reductionRank S))) ψ₁)
                    (CStarMatrix.amplifyCP (Fin (3 * (reductionRank S))) ψ₂) s t hs ht) ∧
      ∃ T : S.matrixSubsystem (Fin (3 * (reductionRank S))),
        (reducedSystem S).carrier =
          Submodule.span ℂ ({1,
            (T : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A),
            star (T : CStarMatrix (Fin (3 * (reductionRank S)))
              (Fin (3 * (reductionRank S))) A)} :
            Set (CStarMatrix (Fin (3 * (reductionRank S)))
              (Fin (3 * (reductionRank S))) A)) ∧
        StarSubalgebra.topologicalClosure
          (StarAlgebra.adjoin ℂ ({(T : CStarMatrix (Fin (3 * (reductionRank S)))
            (Fin (3 * (reductionRank S))) A)} :
            Set (CStarMatrix (Fin (3 * (reductionRank S)))
              (Fin (3 * (reductionRank S))) A))) = ⊤ :=
  ⟨finrank_reducedSystem S,
    cstarClosure_reducedSystem S hgen,
    fun {_B} {_} {_} {_} _φ hφ ↦ ⟨isSubsystemUCP_reducedMap S hφ,
      (affine_bijOn_amplifyCP_ucpExtensionSet S hφ).1,
      (affine_bijOn_amplifyCP_ucpExtensionSet S hφ).2⟩,
    ⟨⟨reducedGenerator S,
        reducedGenerator_mem_matrixSubsystem S⟩,
      carrier_reducedSystem_eq_span_reducedGenerator S,
      cstarClosure_reducedGenerator S hgen⟩⟩

end MainTheorem

end Papers.arxiv_2609_38539

end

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

public import Papers.arxiv_2609_38539.MatrixEncoding
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# UCP Extension Fibers and Induced Reduced Map $\widehat{\phi} : R(S) \to M_{3r}(B)$

This module defines unital completely positive (UCP) maps on concrete operator subsystems,
the convex UCP extension fiber $\mathcal{E}_A(\phi, B)$, the $3 \times 3$ block-matrix
projections $P_j$ and diagonal matrix $D$ over an arbitrary target unital C⋆-algebra $B$,
the encoded matrices $X_\phi \in M_r(B)$ and $K_\phi \in M_{3r}(B)$, and the induced UCP map
$\widehat{\phi} : R(S) \to M_{3r}(B)$ of James Tian, *UCP Extension in Dimension Three*
(`arXiv:2609.38539v1`, Sections 1–2). All declarations live inside
`namespace Papers.arxiv_2609_38539`.

## Main declarations

- `IsSubsystemUCP`, `ucpExtensionSet`, `convex_toLinearMap_image_ucpExtensionSet`,
  `convex_combination_mem_ucpExtensionSet`, `amplifyCP_convex_combination`:
  UCP maps $\phi : S \to B$, convexity of $\mathcal{E}_A(\phi, B)$, and affine linearity of
  matrix amplification $\mathrm{id}_{M_n} \otimes \psi$.
- `singleBlock`, `reducedBlockProjOf`, `reducedDiagOf`: $3 \times 3$ block matrix placement
  $E_{ij} \otimes M$, block projections $P_j = E_{jj} \otimes I_r$, and diagonal matrix
  $D = \mathrm{diag}(I_r, 2 I_r, 3 I_r)$ in $M_{3r}(B)$.
- `reducedSelfAdjointMatrixPackMap`, `reducedBlockMap`, `reducedMap`, `reducedMap_one`,
  `reducedMap_reducedDiag`, `reducedMap_reducedBlock`, `blockThreeEquiv_symm_reducedBlockMap`,
  `isSubsystemUCP_reducedMap`, `amplifyCP_mem_ucpExtensionSet_reducedMap`: the induced UCP map
  $\widehat{\phi} : R(S) \to M_{3r}(B)$ and its values on $I_{3r}$, $D$, and $K$.

## Source correspondence

Cites `ucp.tex` (`arXiv:2609.38539v1`):
- Section 1 (`ucp.tex:75-86`, UCP extension set $\mathcal{E}_A(\phi, B)$): `IsSubsystemUCP`,
  `ucpExtensionSet`, `mem_ucpExtensionSet_iff`, `convex_toLinearMap_image_ucpExtensionSet`,
  `convex_combination_mem_ucpExtensionSet`.
- Lemma 2.3 (`ucp.tex:547-579`, definitions of $X_\phi$, $K_\phi$, and $\widehat{\phi}$):
  `reducedSelfAdjointMatrixPackMap`, `reducedBlockMap`, `reducedMap`,
  `blockThreeEquiv_symm_reducedBlockMap`, `isSubsystemUCP_reducedMap`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38539

open CStarAlgebra CStarMatrix OperatorSubsystem
open scoped CStarAlgebra ComplexOrder Matrix

/-! ### Unital completely positive subsystem maps and UCP extension fibers -/

section UCPExtensionSet

/-- A `ℂ`-linear map `φ : S →ₗ[ℂ] B` from a concrete operator subsystem `S : OperatorSubsystem A`
into a unital complex C⋆-algebra `B` is **unital completely positive (UCP)** if `φ 1 = 1` and
every finite matrix amplification `M.map φ` preserves positivity. -/
@[expose, nolint defsWithUnderscore]
def IsSubsystemUCP {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : OperatorSubsystem A) (φ : S →ₗ[ℂ] B) : Prop :=
  φ 1 = 1 ∧ ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) S),
    0 ≤ M.map S.subtype → 0 ≤ M.map φ

/-- Definitional unfolding of `IsSubsystemUCP`. -/
theorem isSubsystemUCP_def {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : OperatorSubsystem A) (φ : S →ₗ[ℂ] B) :
    IsSubsystemUCP S φ = (φ 1 = 1 ∧ ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) S),
      0 ≤ M.map S.subtype → 0 ≤ M.map φ) := rfl

/-- Characterization of `IsSubsystemUCP`. -/
@[grind =] theorem isSubsystemUCP_iff {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : OperatorSubsystem A} {φ : S →ₗ[ℂ] B} :
    IsSubsystemUCP S φ ↔ φ 1 = 1 ∧ ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) S),
      0 ≤ M.map S.subtype → 0 ≤ M.map φ := Iff.rfl

/-- Equivalence between `IsSubsystemUCP S φ` and the pair of predicates
`OperatorSubsystem.IsUnital` and `OperatorSubsystem.IsCompletelyPositive` on
`S →ₗ[ℂ] (⊤ : OperatorSubsystem B)`. -/
theorem isSubsystemUCP_iff_isUnital_and_isCompletelyPositive {A B : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : OperatorSubsystem A} {φ : S →ₗ[ℂ] B} :
    IsSubsystemUCP S φ ↔
      OperatorSubsystem.IsUnital ((OperatorSubsystem.topEquiv B).toLinearMap.comp φ) ∧
        OperatorSubsystem.IsCompletelyPositive
          ((OperatorSubsystem.topEquiv B).toLinearMap.comp φ) := by
  refine ⟨fun ⟨h1, hcp⟩ ↦ ⟨Subtype.ext h1, fun k M hM ↦ ?_⟩,
    fun ⟨h1, hcp⟩ ↦ ⟨congrArg Subtype.val h1, fun k M hM ↦ ?_⟩⟩
  · have heq : (M.map ((OperatorSubsystem.topEquiv B).toLinearMap.comp φ)).map
        (⊤ : OperatorSubsystem B).subtype = M.map φ := by ext i j; rfl
    rw [heq]; exact hcp k M hM
  · have heq : (M.map ((OperatorSubsystem.topEquiv B).toLinearMap.comp φ)).map
        (⊤ : OperatorSubsystem B).subtype = M.map φ := by ext i j; rfl
    rw [← heq]; exact hcp k M hM

/-- The **UCP extension set**
$\mathcal{E}_A(\phi, B) = \{ \Phi : A \to_{\mathrm{CP}} B \mid \Phi(1_A) = 1_B \text{ and }
\Phi|_S = \phi \}$
of a linear map `φ : S →ₗ[ℂ] B` on an operator subsystem `S : OperatorSubsystem A`. -/
@[expose, nolint defsWithUnderscore]
def ucpExtensionSet {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : OperatorSubsystem A) (φ : S →ₗ[ℂ] B) : Set (A →CP B) :=
  { Φ : A →CP B | Φ 1 = 1 ∧ ∀ x : S, Φ (x : A) = φ x }

/-- Definitional unfolding of `ucpExtensionSet`. -/
theorem ucpExtensionSet_def {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : OperatorSubsystem A) (φ : S →ₗ[ℂ] B) :
    ucpExtensionSet S φ = { Φ : A →CP B | Φ 1 = 1 ∧ ∀ x : S, Φ (x : A) = φ x } := rfl

/-- Membership criterion for `ucpExtensionSet`. -/
@[grind =] theorem mem_ucpExtensionSet_iff {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : OperatorSubsystem A} {φ : S →ₗ[ℂ] B} {Φ : A →CP B} :
    Φ ∈ ucpExtensionSet S φ ↔ Φ 1 = 1 ∧ ∀ x : S, Φ (x : A) = φ x := Iff.rfl

/-- Nonnegative real linear combination `s • Φ₁ + t • Φ₂` of two completely positive maps
`Φ₁ Φ₂ : A →CP B`. -/
@[expose, nolint defsWithUnderscore]
def nonnegComboCP {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (Φ₁ Φ₂ : A →CP B) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : A →CP B where
  toLinearMap := s • Φ₁.toLinearMap + t • Φ₂.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have heq : M.map (s • Φ₁.toLinearMap + t • Φ₂.toLinearMap) =
        s • M.map Φ₁.toLinearMap + t • M.map Φ₂.toLinearMap := by
      ext i j; rfl
    rw [heq]
    exact add_nonneg (smul_nonneg hs (Φ₁.map_cstarMatrix_nonneg' k M hM))
      (smul_nonneg ht (Φ₂.map_cstarMatrix_nonneg' k M hM))

/-- Evaluation of `nonnegComboCP`. -/
@[simp, grind =] theorem nonnegComboCP_apply {A B : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (Φ₁ Φ₂ : A →CP B) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (a : A) :
    nonnegComboCP Φ₁ Φ₂ s t hs ht a = s • Φ₁ a + t • Φ₂ a := rfl

/-- The UCP extension set `ucpExtensionSet S φ` is closed under convex combinations. -/
theorem convex_combination_mem_ucpExtensionSet {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : OperatorSubsystem A) (φ : S →ₗ[ℂ] B)
    {Φ₁ Φ₂ : A →CP B} (hΦ₁ : Φ₁ ∈ ucpExtensionSet S φ) (hΦ₂ : Φ₂ ∈ ucpExtensionSet S φ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    nonnegComboCP Φ₁ Φ₂ s t hs ht ∈ ucpExtensionSet S φ := by
  refine ⟨?_, fun x ↦ ?_⟩
  · simp [hΦ₁.1, hΦ₂.1, ← add_smul, hst]
  · simp [hΦ₁.2 x, hΦ₂.2 x, ← add_smul, hst]

/-- The image of `ucpExtensionSet S φ` in `A →ₗ[ℂ] B` is convex over `ℝ`. -/
theorem convex_toLinearMap_image_ucpExtensionSet {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : OperatorSubsystem A) (φ : S →ₗ[ℂ] B) :
    Convex ℝ (CompletelyPositiveMap.toLinearMap '' ucpExtensionSet S φ) := by
  rintro _ ⟨Φ₁, hΦ₁, rfl⟩ _ ⟨Φ₂, hΦ₂, rfl⟩ s t hs ht hst
  refine ⟨nonnegComboCP Φ₁ Φ₂ s t hs ht,
    convex_combination_mem_ucpExtensionSet S φ hΦ₁ hΦ₂ hs ht hst, ?_⟩
  ext a; rfl

/-- Matrix amplification `CStarMatrix.amplifyCP n` preserves convex combinations of completely
positive maps. -/
theorem amplifyCP_nonnegComboCP (n : Type*) [Fintype n] {A B : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (ψ₁ ψ₂ : A →CP B) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    CStarMatrix.amplifyCP n (nonnegComboCP ψ₁ ψ₂ s t hs ht) =
      nonnegComboCP (CStarMatrix.amplifyCP n ψ₁) (CStarMatrix.amplifyCP n ψ₂) s t hs ht := by
  have hlin : (CStarMatrix.amplifyCP n (nonnegComboCP ψ₁ ψ₂ s t hs ht)).toLinearMap =
      (nonnegComboCP (CStarMatrix.amplifyCP n ψ₁)
        (CStarMatrix.amplifyCP n ψ₂) s t hs ht).toLinearMap := by
    ext M i j; rfl
  cases h1 : CStarMatrix.amplifyCP n (nonnegComboCP ψ₁ ψ₂ s t hs ht)
  cases h2 : nonnegComboCP (CStarMatrix.amplifyCP n ψ₁) (CStarMatrix.amplifyCP n ψ₂) s t hs ht
  rw [h1, h2] at hlin
  congr

end UCPExtensionSet

/-! ### $3 \times 3$ block-matrix helpers and induced UCP map $\widehat{\phi}$ -/

section ReducedMap

/-- Placement of an $r \times r$ block `M` into the `(i, j)` block of a $3 \times 3$ block matrix
$E_{ij} \otimes M$. -/
@[expose, nolint defsWithUnderscore]
def singleBlock {r : ℕ} {A : Type*} [Zero A] (i j : Fin 3)
    (M : CStarMatrix (Fin r) (Fin r) A) :
    CStarMatrix (Fin 3) (Fin 3) (CStarMatrix (Fin r) (Fin r) A) :=
  CStarMatrix.ofMatrix (Matrix.single i j M)

/-- Entrywise evaluation of `singleBlock`. -/
@[simp, grind =] theorem singleBlock_apply {r : ℕ} {A : Type*} [Zero A] (i j a b : Fin 3)
    (M : CStarMatrix (Fin r) (Fin r) A) :
    singleBlock i j M a b = if i = a ∧ j = b then M else 0 := by
  simp [singleBlock, Matrix.single_apply]

/-- Multiplication rule $(E_{ij} \otimes M)(E_{kl} \otimes N) = \delta_{jk} E_{il} \otimes MN$
for `singleBlock`. -/
theorem singleBlock_mul {r : ℕ} {A : Type*} [NonUnitalNonAssocSemiring A]
    (i j k l : Fin 3) (M N : CStarMatrix (Fin r) (Fin r) A) :
    singleBlock i j M * singleBlock k l N =
      if j = k then singleBlock i l (M * N) else 0 := by
  ext a b p q
  by_cases h : j = k
  · subst h
    have hm : CStarMatrix.ofMatrix.symm (singleBlock i j M * singleBlock j l N) =
        Matrix.single i j M * Matrix.single j l N := rfl
    have hmul := congrArg (fun Z ↦ Z a b p q) (hm.trans (Matrix.single_mul_single_same M i j l N))
    simpa [singleBlock] using hmul
  · have hm : CStarMatrix.ofMatrix.symm (singleBlock i j M * singleBlock k l N) =
        Matrix.single i j M * Matrix.single k l N := rfl
    have hmul := congrArg (fun Z ↦ Z a b p q)
      (hm.trans (Matrix.single_mul_single_of_ne M i j k h N))
    simpa [h] using hmul

/-- Adjoint formula $(E_{ij} \otimes M)^* = E_{ji} \otimes M^*$ for `singleBlock`. -/
@[simp] theorem star_singleBlock {r : ℕ} {A : Type*} [AddCommMonoid A] [StarAddMonoid A]
    (i j : Fin 3) (M : CStarMatrix (Fin r) (Fin r) A) :
    star (singleBlock i j M) = singleBlock j i (star M) := by
  ext a b p q
  have hblk : (star (singleBlock i j M)) a b = singleBlock j i (star M) a b := by
    rw [CStarMatrix.star_apply, singleBlock_apply, singleBlock_apply]
    by_cases hi : i = b <;> by_cases hj : j = a <;> simp [hi, hj]
  exact congrArg (fun Z ↦ Z p q) hblk

/-- Additivity of `singleBlock` in the block argument. -/
theorem singleBlock_add {r : ℕ} {A : Type*} [AddZeroClass A] (i j : Fin 3)
    (M N : CStarMatrix (Fin r) (Fin r) A) :
    singleBlock i j (M + N) = singleBlock i j M + singleBlock i j N := by
  ext a b p q
  have hblk : singleBlock i j (M + N) a b =
      singleBlock i j M a b + singleBlock i j N a b := by
    rw [singleBlock_apply, singleBlock_apply, singleBlock_apply]
    split_ifs <;> simp
  exact congrArg (fun Z ↦ Z p q) hblk

/-- Scalar linearity of `singleBlock` in the block argument. -/
theorem singleBlock_smul {r : ℕ} {A : Type*} [AddCommMonoid A] [Module ℂ A]
    (i j : Fin 3) (c : ℂ) (M : CStarMatrix (Fin r) (Fin r) A) :
    singleBlock i j (c • M) = c • singleBlock i j M := by
  ext a b p q
  have hblk : singleBlock i j (c • M) a b = c • singleBlock i j M a b := by
    rw [singleBlock_apply, singleBlock_apply]; split_ifs <;> simp
  exact congrArg (fun Z ↦ Z p q) hblk

/-- Zero block vanishes under `singleBlock`. -/
@[simp] theorem singleBlock_zero {r : ℕ} {A : Type*} [Zero A] (i j : Fin 3) :
    singleBlock i j (0 : CStarMatrix (Fin r) (Fin r) A) = 0 := by
  ext a b p q
  have hblk : singleBlock i j (0 : CStarMatrix (Fin r) (Fin r) A) a b = 0 := by
    rw [singleBlock_apply]; simp
  exact congrArg (fun Z ↦ Z p q) hblk

/-- Block compression $(E_{ii} \otimes 1) Y (E_{jj} \otimes 1) = E_{ij} \otimes Y_{ij}$. -/
theorem singleBlock_compress {r : ℕ} {A : Type*} [Ring A]
    (i j : Fin 3) (Y : CStarMatrix (Fin 3) (Fin 3) (CStarMatrix (Fin r) (Fin r) A)) :
    singleBlock i i 1 * Y * singleBlock j j 1 = singleBlock i j (Y i j) := by
  ext a b p q
  have hblk : ((singleBlock i i 1 * Y * singleBlock j j 1 :
      CStarMatrix (Fin 3) (Fin 3) (CStarMatrix (Fin r) (Fin r) A)) a b) =
      singleBlock i j (Y i j) a b := by
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single j]
    · rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
      · rw [singleBlock_apply, singleBlock_apply, singleBlock_apply]
        by_cases ha : i = a <;> by_cases hb : j = b <;> simp [ha, hb]
      · intro c _ hc; rw [singleBlock_apply]; simp [Ne.symm hc]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro d _ hd
      have h0 : singleBlock j j (1 : CStarMatrix (Fin r) (Fin r) A) d b = 0 := by
        rw [singleBlock_apply]; simp [Ne.symm hd]
      rw [h0, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  exact congrArg (fun M ↦ M p q) hblk

/-- Left self-product $(E_{ij} \otimes M)^* (E_{ij} \otimes M) = E_{jj} \otimes M^* M$. -/
theorem singleBlock_star_mul_same {r : ℕ} {A : Type*} [NonUnitalRing A]
    [StarRing A] (i j : Fin 3) (M : CStarMatrix (Fin r) (Fin r) A) :
    star (singleBlock i j M) * singleBlock i j M = singleBlock j j (star M * M) := by
  rw [star_singleBlock, singleBlock_mul]; simp

/-- Right self-product $(E_{ij} \otimes M) (E_{ij} \otimes M)^* = E_{ii} \otimes M M^*$. -/
theorem singleBlock_mul_star_same {r : ℕ} {A : Type*} [NonUnitalRing A]
    [StarRing A] (i j : Fin 3) (M : CStarMatrix (Fin r) (Fin r) A) :
    singleBlock i j M * star (singleBlock i j M) = singleBlock i i (M * star M) := by
  rw [star_singleBlock, singleBlock_mul]; simp

/-- The $j$-th diagonal $r \times r$ block projection $P_j = E_{jj} \otimes I_r$ in $M_{3r}(B)$
for any rank parameter `r : ℕ` and unital C⋆-algebra `B`. -/
@[expose, nolint defsWithUnderscore]
def reducedBlockProjOf (r : ℕ) (B : Type*) [CStarAlgebra B] (j : Fin 3) :
    CStarMatrix (Fin (3 * r)) (Fin (3 * r)) B :=
  blockThreeEquiv r B (CStarMatrix.ofMatrix (Matrix.single j j 1))

/-- Explicit $3 \times 3$ block formula for `reducedBlockProjOf`. -/
theorem reducedBlockProjOf_def (r : ℕ) (B : Type*) [CStarAlgebra B] (j : Fin 3) :
    reducedBlockProjOf r B j =
      blockThreeEquiv r B (CStarMatrix.ofMatrix (Matrix.single j j 1)) := rfl

/-- For `r = reductionRank S`, `reducedBlockProj S j` equals
`reducedBlockProjOf (reductionRank S) A j`. -/
theorem reducedBlockProj_eq_reducedBlockProjOf {A : Type*} [CStarAlgebra A]
    (S : OperatorSubsystem A) (j : Fin 3) :
    reducedBlockProj S j = reducedBlockProjOf (reductionRank S) A j := rfl

/-- Each `reducedBlockProjOf r B j` is a self-adjoint projection (`IsStarProjection`). -/
theorem isStarProjection_reducedBlockProjOf (r : ℕ) (B : Type*) [CStarAlgebra B] (j : Fin 3) :
    IsStarProjection (reducedBlockProjOf r B j) := by
  refine IsStarProjection.map ?_ (blockThreeEquiv r B).toStarAlgHom
  change IsStarProjection (singleBlock j j (1 : CStarMatrix (Fin r) (Fin r) B))
  exact ⟨by rw [IsIdempotentElem, singleBlock_mul]; simp,
         by rw [IsSelfAdjoint, star_singleBlock, star_one]⟩

/-- Multiplication table for `reducedBlockProjOf r B`. -/
@[simp] theorem reducedBlockProjOf_mul (r : ℕ) (B : Type*) [CStarAlgebra B] (i j : Fin 3) :
    reducedBlockProjOf r B i * reducedBlockProjOf r B j =
      if i = j then reducedBlockProjOf r B i else 0 := by
  rw [reducedBlockProjOf_def, reducedBlockProjOf_def]
  change blockThreeEquiv r B (singleBlock i i 1) *
      blockThreeEquiv r B (singleBlock j j 1) = _
  rw [← map_mul, singleBlock_mul, mul_one]
  by_cases hij : i = j
  · subst hij; simp [singleBlock]
  · simp [hij]

/-- Resolution of the identity $P_0 + P_1 + P_2 = I_{3r}$ for `reducedBlockProjOf r B`. -/
theorem sum_reducedBlockProjOf (r : ℕ) (B : Type*) [CStarAlgebra B] :
    ∑ j : Fin 3, reducedBlockProjOf r B j = 1 := by
  let f := (blockThreeEquiv r B).symm.toStarAlgHom
  apply (blockThreeEquiv r B).symm.injective
  change f (∑ j : Fin 3, reducedBlockProjOf r B j) = f 1
  rw [map_sum, map_one]; ext i k p q
  simp only [CStarMatrix.sum_apply, f, StarAlgEquiv.toStarAlgHom_apply,
    reducedBlockProjOf_def, StarAlgEquiv.symm_apply_apply, CStarMatrix.one_apply]
  fin_cases i <;> fin_cases k <;> simp [Matrix.single_apply, Fin.sum_univ_three]

/-- The diagonal $3 \times 3$ block matrix $D = \mathrm{diag}(I_r, 2 I_r, 3 I_r) \in M_{3r}(B)$
for any rank parameter `r : ℕ` and unital C⋆-algebra `B`. -/
@[expose, nolint defsWithUnderscore]
def reducedDiagOf (r : ℕ) (B : Type*) [CStarAlgebra B] :
    CStarMatrix (Fin (3 * r)) (Fin (3 * r)) B :=
  blockThreeEquiv r B
    (CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 3 ↦
      if i = j then ((i.1 + 1 : ℕ) : ℂ) • 1 else 0))

/-- Explicit $3 \times 3$ block formula for `reducedDiagOf`. -/
theorem reducedDiagOf_def (r : ℕ) (B : Type*) [CStarAlgebra B] :
    reducedDiagOf r B = blockThreeEquiv r B
      (CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 3 ↦
        if i = j then ((i.1 + 1 : ℕ) : ℂ) • 1 else 0)) := rfl

/-- For `r = reductionRank S`, `reducedDiag S` equals `reducedDiagOf (reductionRank S) A`. -/
theorem reducedDiag_eq_reducedDiagOf {A : Type*} [CStarAlgebra A]
    (S : OperatorSubsystem A) :
    reducedDiag S = reducedDiagOf (reductionRank S) A := rfl

/-- Spectral expansion $D = P_0 + 2 P_1 + 3 P_2$ for `reducedDiagOf r B`. -/
theorem reducedDiagOf_eq_sum_reducedBlockProjOf (r : ℕ) (B : Type*) [CStarAlgebra B] :
    reducedDiagOf r B =
      reducedBlockProjOf r B 0 + (2 : ℂ) • reducedBlockProjOf r B 1 +
        (3 : ℂ) • reducedBlockProjOf r B 2 := by
  let f := (blockThreeEquiv r B).symm.toStarAlgHom
  apply (blockThreeEquiv r B).symm.injective
  change f (reducedDiagOf r B) =
    f (reducedBlockProjOf r B 0 + (2 : ℂ) • reducedBlockProjOf r B 1 +
      (3 : ℂ) • reducedBlockProjOf r B 2)
  simp only [map_add, map_smul]; ext i j p q
  simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, f, StarAlgEquiv.toStarAlgHom_apply,
    reducedDiagOf_def, reducedBlockProjOf_def, StarAlgEquiv.symm_apply_apply]
  have h0 : (CStarMatrix.ofMatrix (Matrix.single (0 : Fin 3) 0
      (1 : CStarMatrix (Fin r) (Fin r) B))) i j p q = singleBlock 0 0 1 i j p q := rfl
  have h1 : (CStarMatrix.ofMatrix (Matrix.single (1 : Fin 3) 1
      (1 : CStarMatrix (Fin r) (Fin r) B))) i j p q = singleBlock 1 1 1 i j p q := rfl
  have h2 : (CStarMatrix.ofMatrix (Matrix.single (2 : Fin 3) 2
      (1 : CStarMatrix (Fin r) (Fin r) B))) i j p q = singleBlock 2 2 1 i j p q := rfl
  rw [h0, h1, h2, singleBlock_apply, singleBlock_apply, singleBlock_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

section MapDefs
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- The encoded self-adjoint $r \times r$ matrix $X_\phi = \phi^{(r)}(X) = [\phi(x_{pq})]$ in
$M_r(B)$ associated to a linear map `φ : S →ₗ[ℂ] B`. -/
@[expose, nolint defsWithUnderscore]
def reducedSelfAdjointMatrixPackMap (S : OperatorSubsystem A) (φ : S →ₗ[ℂ] B) :
    CStarMatrix (Fin (reductionRank S)) (Fin (reductionRank S)) B :=
  CStarMatrix.ofMatrix (Matrix.of fun p q ↦
    φ ⟨(selfAdjointMatrixPack S) p q, selfAdjointMatrixPack_mem S p q⟩)

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
/-- Entrywise evaluation of `reducedSelfAdjointMatrixPackMap`. -/
@[simp, grind =]
theorem reducedSelfAdjointMatrixPackMap_apply (S : OperatorSubsystem A)
    (φ : S →ₗ[ℂ] B) (p q : Fin (reductionRank S)) :
    reducedSelfAdjointMatrixPackMap S φ p q =
      φ ⟨(selfAdjointMatrixPack S) p q, selfAdjointMatrixPack_mem S p q⟩ := rfl

/-- The encoded $3 \times 3$ block matrix
$K_\phi = \phi^{(3r)}(K) =
\begin{pmatrix} Q & I_r & I_r \\ I_r & X_\phi & V \\ I_r & V^* & 0 \end{pmatrix}$
in $M_{3r}(B)$. -/
@[expose, nolint defsWithUnderscore]
def reducedBlockMap (S : OperatorSubsystem A) (φ : S →ₗ[ℂ] B) :
    CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) B :=
  CStarMatrix.ofMatrix (Matrix.of fun p q ↦
    φ ⟨(reducedBlock S) p q, reducedBlock_entry_mem S p q⟩)

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
/-- Entrywise evaluation of `reducedBlockMap`. -/
@[simp, grind =]
theorem reducedBlockMap_apply (S : OperatorSubsystem A) (φ : S →ₗ[ℂ] B)
    (p q : Fin (3 * (reductionRank S))) :
    reducedBlockMap S φ p q = φ ⟨(reducedBlock S) p q, reducedBlock_entry_mem S p q⟩ := rfl

/-- The induced `ℂ`-linear map $\widehat{\phi} = \phi^{(3r)}|_{R(S)} : R(S) \to M_{3r}(B)$
applying `φ` entrywise to each matrix in the reduced operator subsystem
$R(S) \subseteq M_{3r}(S)$. -/
@[expose, nolint defsWithUnderscore]
def reducedMap (S : OperatorSubsystem A) (φ : S →ₗ[ℂ] B) :
    (reducedSystem S) →ₗ[ℂ]
      CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) B where
  toFun M := CStarMatrix.ofMatrix (Matrix.of fun p q ↦
    φ ⟨M.1 p q, reducedSystem_le_matrixSubsystem S M.2 p q⟩)
  map_add' M N := by
    ext p q
    change φ (⟨M.1 p q, reducedSystem_le_matrixSubsystem S M.2 p q⟩ +
      ⟨N.1 p q, reducedSystem_le_matrixSubsystem S N.2 p q⟩) = _
    exact map_add φ _ _
  map_smul' c M := by
    ext p q
    change φ (c • ⟨M.1 p q, reducedSystem_le_matrixSubsystem S M.2 p q⟩) = _
    exact map_smul φ c _

omit [PartialOrder B] [StarOrderedRing B] in
/-- Explicit formula for `reducedMap`. -/
theorem reducedMap_def (S : OperatorSubsystem A) (φ : S →ₗ[ℂ] B) (M : reducedSystem S) :
    reducedMap S φ M = CStarMatrix.ofMatrix (Matrix.of fun p q ↦
      φ ⟨M.1 p q, reducedSystem_le_matrixSubsystem S M.2 p q⟩) := rfl

omit [PartialOrder B] [StarOrderedRing B] in
/-- Entrywise evaluation of `reducedMap`. -/
@[simp, grind =]
theorem reducedMap_apply (S : OperatorSubsystem A) (φ : S →ₗ[ℂ] B)
    (M : reducedSystem S) (p q : Fin (3 * (reductionRank S))) :
    reducedMap S φ M p q = φ ⟨M.1 p q, reducedSystem_le_matrixSubsystem S M.2 p q⟩ := rfl

omit [PartialOrder B] [StarOrderedRing B] in
/-- When `φ` is unital (`φ 1 = 1`), `reducedMap S φ` is unital (`reducedMap S φ 1 = 1`). -/
theorem reducedMap_one (S : OperatorSubsystem A) {φ : S →ₗ[ℂ] B} (hφ1 : φ 1 = 1) :
    reducedMap S φ 1 = 1 := by
  ext p q
  rw [reducedMap_apply, CStarMatrix.one_apply]
  by_cases hpq : p = q
  · subst hpq
    have h1 : (⟨(1 : reducedSystem S).1 p p,
        reducedSystem_le_matrixSubsystem S (1 : reducedSystem S).2 p p⟩ : S) = 1 :=
      Subtype.ext (by simp)
    rw [h1, hφ1]; simp
  · have h0 : (⟨(1 : reducedSystem S).1 p q,
        reducedSystem_le_matrixSubsystem S (1 : reducedSystem S).2 p q⟩ : S) = 0 :=
      Subtype.ext (by simp [hpq])
    rw [h0, map_zero]; simp [hpq]

private lemma reducedDiagOf_eq_scalarStarAlgHom (r : ℕ) (C : Type*) [CStarAlgebra C] :
    reducedDiagOf r C = scalarStarAlgHom (Fin (3 * r)) C (reducedDiagOf r ℂ) := by
  let g := (blockThreeEquiv r C).symm.toStarAlgHom
  apply (blockThreeEquiv r C).symm.injective
  change g (reducedDiagOf r C) = g (scalarStarAlgHom (Fin (3 * r)) C (reducedDiagOf r ℂ))
  ext i j k l
  simp only [g, StarAlgEquiv.toStarAlgHom_apply, blockThreeEquiv_symm_apply,
    scalarStarAlgHom_apply, reducedDiagOf_def, blockThreeEquiv_apply, Equiv.symm_apply_apply]
  change (if i = j then (((i.1 + 1 : ℕ) : ℂ) •
      (1 : CStarMatrix (Fin r) (Fin r) C)) else 0) k l =
    algebraMap ℂ C ((if i = j then (((i.1 + 1 : ℕ) : ℂ) •
      (1 : CStarMatrix (Fin r) (Fin r) ℂ)) else 0) k l)
  by_cases hij : i = j <;> by_cases hkl : k = l <;>
    simp [hij, hkl, Algebra.algebraMap_eq_smul_one]

omit [PartialOrder B] [StarOrderedRing B] in
/-- When `φ` is unital (`φ 1 = 1`), `reducedMap S φ` maps `reducedDiag S` to
`reducedDiagOf (reductionRank S) B`. -/
theorem reducedMap_reducedDiag (S : OperatorSubsystem A) {φ : S →ₗ[ℂ] B} (hφ1 : φ 1 = 1) :
    reducedMap S φ ⟨reducedDiag S, reducedDiag_mem_reducedSystem S⟩ =
      reducedDiagOf (reductionRank S) B := by
  have heq : (⟨reducedDiag S, reducedDiag_mem_reducedSystem S⟩ : reducedSystem S).1 =
      scalarStarAlgHom (Fin (3 * (reductionRank S))) A (reducedDiagOf (reductionRank S) ℂ) :=
    (reducedDiag_eq_reducedDiagOf S).trans (reducedDiagOf_eq_scalarStarAlgHom _ A)
  ext p q
  rw [reducedMap_apply]
  have hscal : (⟨(⟨reducedDiag S, reducedDiag_mem_reducedSystem S⟩ : reducedSystem S).1 p q,
      reducedSystem_le_matrixSubsystem S (reducedDiag_mem_reducedSystem S) p q⟩ : S) =
      (reducedDiagOf (reductionRank S) ℂ p q) • (1 : S) := by
    apply Subtype.ext
    change (⟨reducedDiag S, reducedDiag_mem_reducedSystem S⟩ : reducedSystem S).1 p q =
      (reducedDiagOf (reductionRank S) ℂ p q) • (1 : A)
    rw [heq, scalarStarAlgHom_apply, Algebra.algebraMap_eq_smul_one]
  rw [hscal, map_smul, hφ1, reducedDiagOf_eq_scalarStarAlgHom _ B,
    scalarStarAlgHom_apply, Algebra.algebraMap_eq_smul_one]

omit [PartialOrder B] [StarOrderedRing B] in
/-- `reducedMap S φ` maps `reducedBlock S` to `reducedBlockMap S φ`. -/
theorem reducedMap_reducedBlock (S : OperatorSubsystem A) (φ : S →ₗ[ℂ] B) :
    reducedMap S φ ⟨reducedBlock S, reducedBlock_mem_reducedSystem S⟩ =
      reducedBlockMap S φ := by
  ext p q; rfl

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
/-- When `φ` is unital (`φ 1 = 1`), `reducedBlockMap S φ` has the $3 \times 3$ block structure
$\begin{pmatrix} Q & I_r & I_r \\ I_r & X_\phi & V \\ I_r & V^* & 0 \end{pmatrix}$ in
$M_{3r}(B)$. -/
theorem blockThreeEquiv_symm_reducedBlockMap (S : OperatorSubsystem A) {φ : S →ₗ[ℂ] B}
    (hφ1 : φ 1 = 1) :
    (blockThreeEquiv (reductionRank S) B).symm (reducedBlockMap S φ) =
      let r := reductionRank S
      CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => scalarStarAlgHom (Fin r) B (cornerProj r)
        | ⟨0, _⟩, ⟨1, _⟩ => 1
        | ⟨0, _⟩, ⟨2, _⟩ => 1
        | ⟨1, _⟩, ⟨0, _⟩ => 1
        | ⟨1, _⟩, ⟨1, _⟩ => reducedSelfAdjointMatrixPackMap S φ
        | ⟨1, _⟩, ⟨2, _⟩ => scalarStarAlgHom (Fin r) B (cyclicShift r)
        | ⟨2, _⟩, ⟨0, _⟩ => 1
        | ⟨2, _⟩, ⟨1, _⟩ => scalarStarAlgHom (Fin r) B (star (cyclicShift r))
        | ⟨2, _⟩, ⟨2, _⟩ => 0) := by
  set r := reductionRank S
  have hscal (Z : CStarMatrix (Fin r) (Fin r) ℂ) (k l : Fin r)
      (hmem : scalarStarAlgHom (Fin r) A Z k l ∈ S) :
      φ ⟨scalarStarAlgHom (Fin r) A Z k l, hmem⟩ = scalarStarAlgHom (Fin r) B Z k l := by
    have h1 : (⟨scalarStarAlgHom (Fin r) A Z k l, hmem⟩ : S) = Z k l • (1 : S) := by
      apply Subtype.ext
      change algebraMap ℂ A (Z k l) = Z k l • (1 : A)
      rw [Algebra.algebraMap_eq_smul_one]
    rw [h1, map_smul, hφ1, scalarStarAlgHom_apply, Algebra.algebraMap_eq_smul_one]
  have hone (k l : Fin r) (hmem : (1 : CStarMatrix (Fin r) (Fin r) A) k l ∈ S) :
      φ ⟨(1 : CStarMatrix (Fin r) (Fin r) A) k l, hmem⟩ =
        (1 : CStarMatrix (Fin r) (Fin r) B) k l := by
    by_cases hkl : k = l
    · subst hkl
      have h1 : (⟨(1 : CStarMatrix (Fin r) (Fin r) A) k k, hmem⟩ : S) = 1 :=
        Subtype.ext (by simp)
      rw [h1, hφ1]; simp
    · have h0 : (⟨(1 : CStarMatrix (Fin r) (Fin r) A) k l, hmem⟩ : S) = 0 :=
        Subtype.ext (by simp [hkl])
      rw [h0, map_zero]; simp [hkl]
  let g := (blockThreeEquiv (reductionRank S) B).symm.toStarAlgHom
  change g (reducedBlockMap S φ) = _
  ext i j k l
  simp only [g, StarAlgEquiv.toStarAlgHom_apply, blockThreeEquiv_symm_apply, reducedBlockMap_apply]
  have hraw : (reducedBlock S) (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) =
      (reducedBlockRaw S) i j k l := by
    rw [reducedBlock_def S, blockThreeEquiv_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp_rw [hraw]
  fin_cases i <;> fin_cases j
  · exact hscal _ k l _
  · exact hone k l _
  · exact hone k l _
  · exact hone k l _
  · rfl
  · exact hscal _ k l _
  · exact hone k l _
  · exact hscal _ k l _
  · change φ 0 = 0
    exact map_zero φ

/-- If `φ : S →ₗ[ℂ] B` is unital completely positive (`IsSubsystemUCP S φ`), then the induced map
`reducedMap S φ` on `reducedSystem S` is also unital completely positive. -/
theorem isSubsystemUCP_reducedMap (S : OperatorSubsystem A) {φ : S →ₗ[ℂ] B}
    (hφ : IsSubsystemUCP S φ) :
    IsSubsystemUCP (reducedSystem S) (reducedMap S φ) := by
  refine ⟨reducedMap_one S hφ.1, fun k M hM ↦ ?_⟩
  let MflatFin : CStarMatrix (Fin (k * (3 * (reductionRank S))))
      (Fin (k * (3 * (reductionRank S)))) S :=
    CStarMatrix.ofMatrix (Matrix.of fun u v ↦
      ⟨(M (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm v).1).1
          (finProdFinEquiv.symm u).2 (finProdFinEquiv.symm v).2,
        reducedSystem_le_matrixSubsystem S
          (M (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm v).1).2
          (finProdFinEquiv.symm u).2 (finProdFinEquiv.symm v).2⟩)
  have hMflat : 0 ≤ MflatFin.map S.subtype := by
    have heq : MflatFin.map S.subtype =
        CStarMatrix.reindexₐ ℂ A finProdFinEquiv
          (blockNonUnitalStarAlgEquiv (M.map (reducedSystem S).subtype)) := by
      ext u v; rfl
    rw [heq]
    exact map_nonneg (CStarMatrix.reindexₐ ℂ A finProdFinEquiv).toNonUnitalStarAlgHom
      ((blockNonUnitalStarAlgEquiv_nonneg_iff (M.map (reducedSystem S).subtype)).mpr hM)
  have hpos := hφ.2 (k * (3 * (reductionRank S))) MflatFin hMflat
  rw [← blockNonUnitalStarAlgEquiv_nonneg_iff]
  have hreidx : 0 ≤ CStarMatrix.reindexₐ ℂ B finProdFinEquiv
      (blockNonUnitalStarAlgEquiv (M.map (reducedMap S φ))) := by
    have heq' : CStarMatrix.reindexₐ ℂ B finProdFinEquiv
        (blockNonUnitalStarAlgEquiv (M.map (reducedMap S φ))) = MflatFin.map φ := by
      ext u v; rfl
    simpa [heq'] using hpos
  have hback := map_nonneg (CStarMatrix.reindexₐ ℂ B finProdFinEquiv).symm.toNonUnitalStarAlgHom
    hreidx
  simpa using hback

/-- Amplifying any `ψ ∈ ucpExtensionSet S φ` by `id_{M_{3r}}` produces an element of
`ucpExtensionSet (reducedSystem S) (reducedMap S φ)`. -/
theorem amplifyCP_mem_ucpExtensionSet_reducedMap (S : OperatorSubsystem A) {φ : S →ₗ[ℂ] B}
    {ψ : A →CP B} (hψ : ψ ∈ ucpExtensionSet S φ) :
    CStarMatrix.amplifyCP (Fin (3 * (reductionRank S))) ψ ∈
      ucpExtensionSet (reducedSystem S) (reducedMap S φ) := by
  refine ⟨CStarMatrix.amplifyCP_one _ ψ hψ.1, fun M ↦ ?_⟩
  ext p q
  rw [CStarMatrix.amplifyCP_apply, CStarMatrix.map_apply, reducedMap_apply]
  exact hψ.2 ⟨M.1 p q, reducedSystem_le_matrixSubsystem S M.2 p q⟩

end MapDefs

end ReducedMap

end Papers.arxiv_2609_38539

end

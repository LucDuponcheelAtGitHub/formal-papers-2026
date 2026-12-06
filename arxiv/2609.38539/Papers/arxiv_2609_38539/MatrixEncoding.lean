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

public import PaperLib.Analysis.OperatorSpace.MultiplicativeDomain

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Three-Block Matrix Encoding and C⋆-Generation for Operator Systems

Given a finite-dimensional operator subsystem $S \subset A$ of complex dimension $d$ inside a
unital C⋆-algebra $A$, let $r = \max\{1, \lceil \sqrt{d - 1} \rceil\}$. This module constructs
the matrix-encoding data reducing $S$ to a three-dimensional operator subsystem
$R(S) = \mathrm{span}\{I_{3r}, D, K\} \subset M_{3r}(S)$ and proves that $R(S)$ (and its single
non-self-adjoint generator $T = D + i K$) generates the full matrix C⋆-algebra $M_{3r}(A)$ whenever
$S$ generates $A$. All declarations live inside `namespace Papers.arxiv_2609_38539`.

## Main declarations

- `cornerProj`, `cyclicShift`, `adjoin_cornerProj_cyclicShift`: the rank-one corner projection
  $Q = E_{11}$ and cyclic shift unitary $V$ in $M_r(\mathbb{C})$, with $V^k Q = E_{k+1,1}$ and
  $\mathrm{adjoin}_{\star}(Q, V) = M_r(\mathbb{C})$.
- `map_scalarStarAlgHom_of_map_one`, `blockThreeEquiv`, `blockThreeEquiv_scalarStarAlgHom`:
  naturality of `CStarMatrix.scalarStarAlgHom` ($z \mapsto z \otimes 1_A$) and unital $3 \times 3$
  block flattening `⋆`-isomorphism $M_3(M_r(A)) \simeq_{\star} M_{3r}(A)$ preserving positivity,
  C⋆-norms, and entrywise maps.
- `reductionRank`, `exists_isSelfAdjoint_span_eq`, `selfAdjointMatrixPack`,
  `span_one_union_entries_selfAdjointMatrixPack`: amplification block size
  $r = \max\{1, \lceil \sqrt{d - 1} \rceil\}$, spanning family of $d - 1$ self-adjoint elements,
  and self-adjoint $r \times r$ matrix packing $X \in M_r(S)$.
- `reducedDiag`, `reducedBlock`, `reducedBlockProj`, `reducedSystem`, `finrank_reducedSystem`,
  `reducedGenerator`: the $3 \times 3$ block self-adjoint matrices
  $D = \mathrm{diag}(I_r, 2 I_r, 3 I_r)$ and $K$, Lagrange spectral projections $P_0, P_1, P_2$,
  the three-dimensional reduced operator subsystem
  $R(S) = \mathrm{span}\{I_{3r}, D, K\} = \mathrm{span}\{I_{3r}, T, T^*\} \subset M_{3r}(S)$, and
  the single generator $T = D + i K$.
- `cstarClosure_reducedDiag_reducedBlock`, `cstarClosure_reducedSystem`,
  `cstarClosure_reducedGenerator`: C⋆-generation of $M_{3r}(A)$ by $\{D, K\}$, by $R(S)$, and by
  $\{T\}$ when $C^*(S) = A$.

## Source correspondence

Cites `ucp.tex` (`arXiv:2609.38539v1`):
- Theorem 2.1 (`ucp.tex:224-260`, construction, self-adjoint packing, three-dimensionality, and
  single generator): `cornerProj`, `cyclicShift`, `adjoin_cornerProj_cyclicShift`,
  `blockThreeEquiv`, `reductionRank`, `exists_isSelfAdjoint_span_eq`, `selfAdjointMatrixPack`,
  `span_one_union_entries_selfAdjointMatrixPack`, `reducedDiag`, `reducedBlock`, `reducedSystem`,
  `reducedSystem_le_matrixSubsystem`, `linearIndependent_reducedBasis`, `finrank_reducedSystem`,
  `reducedGenerator`, `carrier_reducedSystem_eq_span_reducedGenerator`.
- Lemma 2.2 (`ucp.tex:368-545`, spectral projections at `ucp.tex:379-392`):
  `reducedBlockProj`, `reducedBlockProj_zero_eq`, `reducedBlockProj_one_eq`,
  `reducedBlockProj_two_eq`, `cstarClosure_reducedDiag_reducedBlock`, `cstarClosure_reducedSystem`,
  `cstarClosure_reducedGenerator`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38539

open CStarMatrix OperatorSubsystem
open scoped CStarAlgebra ComplexOrder ComplexStarModule Matrix

/-! ### Corner projection, cyclic shift, scalar embedding, and $3 \times 3$ block flattening -/

section CornerAndShift

/-- The rank-one upper-left corner projection $Q = E_{11} \in M_r(\mathbb{C})$. -/
@[expose, nolint defsWithUnderscore]
def cornerProj (r : ℕ) [NeZero r] : CStarMatrix (Fin r) (Fin r) ℂ :=
  stdBasis 0 0

/-- Explicit matrix-unit formula for `CStarMatrix.cornerProj`. -/
theorem cornerProj_def (r : ℕ) [NeZero r] : cornerProj r = stdBasis 0 0 := rfl
@[simp, grind =] theorem cornerProj_apply (r : ℕ) [NeZero r] (i j : Fin r) :
    cornerProj r i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  rw [cornerProj_def, stdBasis_apply]; simp [eq_comm]

/-- `CStarMatrix.cornerProj r` is a self-adjoint projection (`IsStarProjection`). -/
theorem isStarProjection_cornerProj (r : ℕ) [NeZero r] : IsStarProjection (cornerProj r) :=
  ⟨by rw [IsIdempotentElem, cornerProj_def, stdBasis_mul]; simp,
   by rw [IsSelfAdjoint, cornerProj_def, star_stdBasis]⟩

/-- `CStarMatrix.cornerProj r` is self-adjoint. -/
theorem isSelfAdjoint_cornerProj (r : ℕ) [NeZero r] : IsSelfAdjoint (cornerProj r) :=
  (isStarProjection_cornerProj r).isSelfAdjoint

/-- The cyclic shift matrix $V \in M_r(\mathbb{C})$ with $(i, j)$-entry equal to $1$ when
$i \equiv j + 1 \pmod{r}$ and $0$ otherwise (equal to $1$ when $r = 1$). -/
@[expose, nolint defsWithUnderscore] def cyclicShift (r : ℕ) : CStarMatrix (Fin r) (Fin r) ℂ :=
  ofMatrix (Matrix.of fun i j ↦ if i.1 = (j.1 + 1) % r then 1 else 0)
/-- Explicit matrix formula for `CStarMatrix.cyclicShift`. -/
theorem cyclicShift_def (r : ℕ) :
    cyclicShift r = ofMatrix (Matrix.of fun i j ↦ if i.1 = (j.1 + 1) % r then 1 else 0) := rfl
@[simp, grind =] theorem cyclicShift_apply (r : ℕ) (i j : Fin r) :
    cyclicShift r i j = if i.1 = (j.1 + 1) % r then 1 else 0 := rfl

/-- When $r = 1$, the cyclic shift matrix `cyclicShift 1` is the identity matrix `1`. -/
@[simp] theorem cyclicShift_one : cyclicShift 1 = 1 := by
  ext i j; fin_cases i; fin_cases j; simp

private lemma mod_succ_inj_fin {r : ℕ} {j₁ j₂ : Fin r}
    (h : (j₁.1 + 1) % r = (j₂.1 + 1) % r) : j₁ = j₂ := by
  ext
  have h1 := j₁.2; have h2 := j₂.2
  by_cases hj1 : j₁.1 + 1 = r
  · rw [hj1, Nat.mod_self] at h
    have hj2 : j₂.1 + 1 = r := by
      by_contra hne
      rw [Nat.mod_eq_of_lt (by omega : j₂.1 + 1 < r)] at h; omega
    omega
  · rw [Nat.mod_eq_of_lt (by omega : j₁.1 + 1 < r)] at h
    have hlt2 : j₂.1 + 1 < r := by
      by_contra hge
      rw [show j₂.1 + 1 = r by omega, Nat.mod_self] at h; omega
    rw [Nat.mod_eq_of_lt hlt2] at h; omega

private lemma exists_mod_succ_eq_fin {r : ℕ} [NeZero r] (i : Fin r) :
    ∃ k : Fin r, i.1 = (k.1 + 1) % r := by
  rcases eq_or_ne i.1 0 with hi | hi
  · refine ⟨⟨r - 1, by have := NeZero.pos r; omega⟩, ?_⟩
    rw [hi, Nat.sub_add_cancel NeZero.one_le, Nat.mod_self]
  · refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
    rw [show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]

/-- Left unitary identity $V^* V = I_r$ for `CStarMatrix.cyclicShift`. -/
@[simp] theorem star_cyclicShift_mul_self (r : ℕ) [NeZero r] :
    star (cyclicShift r) * cyclicShift r = 1 := by
  ext i j
  rw [CStarMatrix.mul_apply, CStarMatrix.one_apply]
  let k₀ : Fin r := ⟨(i.1 + 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩
  rw [Finset.sum_eq_single k₀]
  · simp only [star_apply, cyclicShift_apply, k₀, ↓reduceIte, star_one, one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i.1 + 1) % r ≠ (j.1 + 1) % r := fun hmod ↦ hij (mod_succ_inj_fin hmod)
      simp [hij, hne]
  · intro k _ hk
    have hne : k.1 ≠ (i.1 + 1) % r := fun heq ↦ hk (Fin.ext heq)
    simp [star_apply, hne]
  · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀

/-- Right unitary identity $V V^* = I_r$ for `CStarMatrix.cyclicShift`. -/
@[simp] theorem cyclicShift_mul_star_self (r : ℕ) [NeZero r] :
    cyclicShift r * star (cyclicShift r) = 1 := by
  ext i j
  rw [CStarMatrix.mul_apply, CStarMatrix.one_apply]
  obtain ⟨k₀, hk₀⟩ := exists_mod_succ_eq_fin i
  rw [Finset.sum_eq_single k₀]
  · simp only [star_apply, cyclicShift_apply, ← hk₀, ↓reduceIte, one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm)
      simp [hij, hne]
  · intro k _ hk
    have hne : i.1 ≠ (k.1 + 1) % r := fun heq ↦ hk (mod_succ_inj_fin (heq.symm.trans hk₀))
    simp [hne]
  · intro hk₀'; exact absurd (Finset.mem_univ k₀) hk₀'

/-- Iterated action of the cyclic shift on the corner projection: $V^k Q = E_{k+1, 1}$ for
$k < r$. -/
theorem pow_cyclicShift_mul_cornerProj (r : ℕ) [NeZero r] {k : ℕ} (hk : k < r) :
    cyclicShift r ^ k * cornerProj r = stdBasis ⟨k, hk⟩ 0 := by
  induction k with
  | zero => rw [pow_zero, one_mul, cornerProj_def]; rfl
  | succ k ih =>
    have hk' : k < r := Nat.lt_of_succ_lt hk
    rw [pow_succ', mul_assoc, ih hk']
    ext i j
    rw [CStarMatrix.mul_apply, stdBasis_apply, Finset.sum_eq_single ⟨k, hk'⟩]
    · simp only [cyclicShift_apply, stdBasis_apply, true_and, Nat.mod_eq_of_lt hk]
      by_cases hj : (0 : Fin r) = j
      · subst hj; simp only [↓reduceIte, mul_one, and_true, Fin.ext_iff, eq_comm]
      · simp [hj]
    · intro m _ hm; simp [stdBasis_apply, hm.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- The corner projection $Q = E_{11}$ and cyclic shift $V$ generate the full complex matrix
`⋆`-algebra $M_r(\mathbb{C})$. -/
theorem adjoin_cornerProj_cyclicShift (r : ℕ) [NeZero r] :
    StarAlgebra.adjoin ℂ ({cornerProj r, cyclicShift r} : Set (CStarMatrix (Fin r) (Fin r) ℂ)) =
      ⊤ := by
  set B : StarSubalgebra ℂ (CStarMatrix (Fin r) (Fin r) ℂ) :=
    StarAlgebra.adjoin ℂ ({cornerProj r, cyclicShift r} : Set (CStarMatrix (Fin r) (Fin r) ℂ))
  have hQ : cornerProj r ∈ B := StarAlgebra.subset_adjoin ℂ _ (by simp)
  have hV : cyclicShift r ∈ B := StarAlgebra.subset_adjoin ℂ _ (by simp)
  have hcol : ∀ i : Fin r, stdBasis i 0 ∈ B := fun i ↦ by
    rw [← pow_cyclicShift_mul_cornerProj r i.2]
    exact B.mul_mem (B.pow_mem hV i.1) hQ
  have hunit : ∀ i j : Fin r, stdBasis i j ∈ B := fun i j ↦ by
    have hmul : stdBasis i (0 : Fin r) * stdBasis 0 j = stdBasis i j := by simp
    rw [← hmul, ← star_stdBasis j 0]
    exact B.mul_mem (hcol i) (B.star_mem' (hcol j))
  refine top_unique fun M _ ↦ ?_
  rw [matrix_eq_sum_stdBasis M]
  exact B.toSubmodule.sum_mem fun i _ ↦ B.toSubmodule.sum_mem fun j _ ↦
    B.toSubmodule.smul_mem (M i j) (hunit i j)

end CornerAndShift

section ScalarAndBlockThree

/-- Any unital `ℂ`-linear map $f : A \to B$ intertwines `CStarMatrix.scalarStarAlgHom`
entrywise. -/
theorem map_scalarStarAlgHom_of_map_one {n : Type*} [Fintype n] [DecidableEq n] {A B : Type*}
    [CStarAlgebra A] [CStarAlgebra B] (f : A →ₗ[ℂ] B) (hf1 : f 1 = 1) (Z : CStarMatrix n n ℂ) :
    (scalarStarAlgHom n A Z).map f = scalarStarAlgHom n B Z := by
  ext i j; simp [Algebra.algebraMap_eq_smul_one, hf1]

/-- Canonical unital $3 \times 3$ block flattening `⋆`-algebra equivalence
$M_3(M_r(A)) \simeq_{\star} M_{3r}(A)$, obtained by composing `blockNonUnitalStarAlgEquiv` with
`reindexₐ ℂ A finProdFinEquiv`. -/
@[expose, nolint defsWithUnderscore] def blockThreeEquiv (r : ℕ) (A : Type*) [CStarAlgebra A] :
    CStarMatrix (Fin 3) (Fin 3) (CStarMatrix (Fin r) (Fin r) A) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (3 * r)) (Fin (3 * r)) A :=
  blockNonUnitalStarAlgEquiv.trans (reindexₐ ℂ A finProdFinEquiv)
/-- Explicit composition formula for `blockThreeEquiv`. -/
theorem blockThreeEquiv_def (r : ℕ) (A : Type*) [CStarAlgebra A] :
    blockThreeEquiv r A =
      blockNonUnitalStarAlgEquiv.trans (reindexₐ ℂ A finProdFinEquiv) := rfl
@[simp, grind =] theorem blockThreeEquiv_apply {r : ℕ} {A : Type*} [CStarAlgebra A]
    (X : CStarMatrix (Fin 3) (Fin 3) (CStarMatrix (Fin r) (Fin r) A)) (p q : Fin (3 * r)) :
    blockThreeEquiv r A X p q =
      X (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1
        (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 := rfl
@[simp, grind =] theorem blockThreeEquiv_symm_apply {r : ℕ} {A : Type*} [CStarAlgebra A]
    (Y : CStarMatrix (Fin (3 * r)) (Fin (3 * r)) A) (i j : Fin 3) (k l : Fin r) :
    (blockThreeEquiv r A).symm Y i j k l = Y (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) :=
  rfl

/-- Naturality of `blockThreeEquiv` with respect to entrywise `.map`. -/
theorem map_blockThreeEquiv {r : ℕ} {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A → B) (X : CStarMatrix (Fin 3) (Fin 3) (CStarMatrix (Fin r) (Fin r) A)) :
    (blockThreeEquiv r A X).map f = blockThreeEquiv r B (X.map fun M ↦ M.map f) := by
  ext p q; rfl

/-- Naturality of `(blockThreeEquiv r A).symm` with respect to entrywise `.map`. -/
theorem blockThreeEquiv_symm_map {r : ℕ} {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A → B) (Y : CStarMatrix (Fin (3 * r)) (Fin (3 * r)) A) :
    (blockThreeEquiv r B).symm (Y.map f) =
      ((blockThreeEquiv r A).symm Y).map fun M ↦ M.map f := by
  ext i j k l; rfl

/-- `blockThreeEquiv` commutes with `CStarMatrix.scalarStarAlgHom`. -/
theorem blockThreeEquiv_scalarStarAlgHom (r : ℕ) (A : Type*) [CStarAlgebra A]
    (Z : CStarMatrix (Fin 3) (Fin 3) (CStarMatrix (Fin r) (Fin r) ℂ)) :
    blockThreeEquiv r A (Z.map (scalarStarAlgHom (Fin r) A)) =
      scalarStarAlgHom (Fin (3 * r)) A (blockThreeEquiv r ℂ Z) :=
  (map_blockThreeEquiv (algebraMap ℂ A) Z).symm

section OrderAndNorm
variable {r : ℕ} {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- `blockThreeEquiv` preserves and reflects positivity. -/
@[simp] theorem blockThreeEquiv_nonneg_iff
    (X : CStarMatrix (Fin 3) (Fin 3) (CStarMatrix (Fin r) (Fin r) A)) :
    0 ≤ blockThreeEquiv r A X ↔ 0 ≤ X := by
  simpa using NonUnitalStarAlgHom.map_le_map_iff
    (blockThreeEquiv r A).toNonUnitalStarAlgHom (blockThreeEquiv r A).injective
    (x := (0 : CStarMatrix (Fin 3) (Fin 3) (CStarMatrix (Fin r) (Fin r) A))) (y := X)

/-- `(blockThreeEquiv r A).symm` preserves and reflects positivity. -/
@[simp] theorem blockThreeEquiv_symm_nonneg_iff
    (Y : CStarMatrix (Fin (3 * r)) (Fin (3 * r)) A) :
    0 ≤ (blockThreeEquiv r A).symm Y ↔ 0 ≤ Y := by
  rw [← blockThreeEquiv_nonneg_iff, StarAlgEquiv.apply_symm_apply]

/-- `blockThreeEquiv` is an operator-norm isometry. -/
@[simp] theorem norm_blockThreeEquiv
    (X : CStarMatrix (Fin 3) (Fin 3) (CStarMatrix (Fin r) (Fin r) A)) :
    ‖blockThreeEquiv r A X‖ = ‖X‖ :=
  StarAlgEquiv.norm_map (blockThreeEquiv r A) X

/-- `(blockThreeEquiv r A).symm` is an operator-norm isometry. -/
@[simp] theorem norm_blockThreeEquiv_symm
    (Y : CStarMatrix (Fin (3 * r)) (Fin (3 * r)) A) :
    ‖(blockThreeEquiv r A).symm Y‖ = ‖Y‖ :=
  StarAlgEquiv.norm_map (blockThreeEquiv r A).symm Y

end OrderAndNorm

end ScalarAndBlockThree

/-! ### Reduction rank, self-adjoint matrix packing, and three-dimensional reduced system -/

section ReductionRankAndPacking
variable {A : Type*} [CStarAlgebra A]

/-- Matrix amplification block size $r = \max\{1, \lceil \sqrt{d - 1} \rceil\}$, where
$d = \mathrm{finrank}_{\mathbb{C}}\, S$. -/
@[expose, nolint defsWithUnderscore] def reductionRank (S : OperatorSubsystem A) : ℕ :=
  max 1 ⌈Real.sqrt ((Module.finrank ℂ S - 1 : ℕ) : ℝ)⌉₊

/-- Explicit formula for `OperatorSubsystem.reductionRank`. -/
theorem reductionRank_def (S : OperatorSubsystem A) :
    (reductionRank S) = max 1 ⌈Real.sqrt ((Module.finrank ℂ S - 1 : ℕ) : ℝ)⌉₊ := rfl

/-- The amplification block size `(reductionRank S)` is at least `1`. -/
theorem one_le_reductionRank (S : OperatorSubsystem A) : 1 ≤ (reductionRank S) :=
  le_max_left 1 _

/-- `NeZero` instance for `(reductionRank S)`. -/
instance instNeZeroReductionRank (S : OperatorSubsystem A) : NeZero (reductionRank S) :=
  ⟨Nat.ne_of_gt (one_le_reductionRank S)⟩

/-- `NeZero` instance for the full reduced matrix size `3 * (reductionRank S)`. -/
instance instNeZeroThreeMulReductionRank (S : OperatorSubsystem A) :
    NeZero (3 * (reductionRank S)) :=
  ⟨by have := one_le_reductionRank S; omega⟩

/-- The square of `(reductionRank S)` dominates `Module.finrank ℂ S - 1`. -/
theorem finrank_sub_one_le_sq_reductionRank (S : OperatorSubsystem A) :
    Module.finrank ℂ S - 1 ≤ (reductionRank S) ^ 2 := by
  set k : ℕ := Module.finrank ℂ S - 1
  set m : ℕ := ⌈Real.sqrt (k : ℝ)⌉₊
  have hm : Real.sqrt (k : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hsq_real : (k : ℝ) ≤ ((m ^ 2 : ℕ) : ℝ) := by
    calc (k : ℝ) = Real.sqrt (k : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg k)).symm
      _ ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2
      _ = ((m ^ 2 : ℕ) : ℝ) := by push_cast; rfl
  exact (Nat.cast_le.mp hsq_real).trans (Nat.pow_le_pow_left (le_max_right 1 m) 2)

/-- Every finite-dimensional operator subsystem inside a nontrivial unital C⋆-algebra has complex
dimension at least `1`. -/
theorem one_le_finrank (S : OperatorSubsystem A) [Nontrivial A] [FiniteDimensional ℂ S] :
    1 ≤ Module.finrank ℂ S := by
  have : Nontrivial S := ⟨⟨1, 0, fun h ↦ one_ne_zero (congrArg S.subtype h)⟩⟩
  exact Module.finrank_pos

/-- Every finite-dimensional operator subsystem `S` of complex dimension `d` inside a nontrivial
unital C⋆-algebra `A` is spanned over `ℂ` by `1` together with `d - 1` self-adjoint elements of
`S`. -/
theorem exists_isSelfAdjoint_span_eq (S : OperatorSubsystem A) [Nontrivial A]
    [FiniteDimensional ℂ S] :
    ∃ a : Fin (Module.finrank ℂ S - 1) → A,
      (∀ j, a j ∈ S ∧ IsSelfAdjoint (a j)) ∧
        Submodule.span ℂ (insert (1 : A) (Set.range a)) = S.carrier := by
  let Ssa : Submodule ℝ S :=
    { carrier := { x : S | IsSelfAdjoint (x : A) }
      add_mem' := fun hx hy ↦ hx.add hy
      zero_mem' := IsSelfAdjoint.zero A
      smul_mem' := fun r x hx ↦ by
        change IsSelfAdjoint (r • (x : A))
        rw [← Complex.coe_smul, IsSelfAdjoint, star_smul, hx.star_eq,
          Complex.star_def, Complex.conj_ofReal] }
  let g : (Ssa × Ssa) →ₗ[ℝ] S :=
    { toFun := fun p ↦ p.1.1 + Complex.I • p.2.1
      map_add' := fun p q ↦ by
        ext
        change ((p.1.1 : A) + (q.1.1 : A)) + Complex.I • ((p.2.1 : A) + (q.2.1 : A)) =
          ((p.1.1 : A) + Complex.I • (p.2.1 : A)) + ((q.1.1 : A) + Complex.I • (q.2.1 : A))
        rw [smul_add]; abel
      map_smul' := fun r p ↦ by
        ext
        change ((r : ℂ) • (p.1.1 : A)) + Complex.I • ((r : ℂ) • (p.2.1 : A)) =
          (r : ℂ) • ((p.1.1 : A) + Complex.I • (p.2.1 : A))
        rw [smul_add, smul_comm] }
  let fInv : S → Ssa × Ssa := fun x ↦
    (⟨⟨(ℜ (x : A) : A), S.realPart_mem x.2⟩, (ℜ (x : A)).2⟩,
     ⟨⟨(ℑ (x : A) : A), S.imaginaryPart_mem x.2⟩, (ℑ (x : A)).2⟩)
  have hright : Function.RightInverse fInv g := fun x ↦
    Subtype.ext (realPart_add_I_smul_imaginaryPart (x : A))
  have hleft : Function.LeftInverse fInv g := fun ⟨u, v⟩ ↦ by
    have hu : IsSelfAdjoint (u.1 : A) := u.2; have hv : IsSelfAdjoint (v.1 : A) := v.2
    set z : A := (u.1 : A) + Complex.I • (v.1 : A)
    have hstar : star z = (u.1 : A) - Complex.I • (v.1 : A) := by
      simp [z, star_add, star_smul, hu.star_eq, hv.star_eq, sub_eq_add_neg]
    have hre : (ℜ z : A) = (u.1 : A) := by
      rw [realPart_apply_coe, hstar, ← Complex.coe_smul]; simp only [z]; module
    have him : (ℑ z : A) = (v.1 : A) := by
      have hscalar : (-Complex.I) * (((2 : ℝ)⁻¹ : ℝ) : ℂ) * (2 * Complex.I) = 1 := by
        push_cast
        calc (-Complex.I) * (2⁻¹ : ℂ) * (2 * Complex.I)
            = -(Complex.I * Complex.I) * ((2⁻¹ : ℂ) * 2) := by ring
          _ = 1 := by rw [Complex.I_mul_I]; norm_num
      rw [imaginaryPart_apply_coe, hstar, ← Complex.coe_smul]; simp only [z]
      calc (-Complex.I) • (((2 : ℝ)⁻¹ : ℝ) : ℂ) • ((u.1 : A) + Complex.I • (v.1 : A) -
            ((u.1 : A) - Complex.I • (v.1 : A)))
          = ((-Complex.I) * (((2 : ℝ)⁻¹ : ℝ) : ℂ) * (2 * Complex.I)) • (v.1 : A) := by module
        _ = (v.1 : A) := by rw [hscalar, one_smul]
    ext <;> [exact hre; exact him]
  let e : (Ssa × Ssa) ≃ₗ[ℝ] S := LinearEquiv.mk g fInv hleft hright
  have hdim_Ssa : Module.finrank ℝ Ssa = Module.finrank ℂ S := by
    have h1 := LinearEquiv.finrank_eq e
    rw [Module.finrank_prod, finrank_real_of_complex] at h1; omega
  let u₀ : Ssa := ⟨1, IsSelfAdjoint.one A⟩
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun w : Ssa ↦ (w.1 : A)) h)
  let L1 : Submodule ℝ Ssa := Submodule.span ℝ {u₀}
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl L1
  have hdim_W : Module.finrank ℝ W = Module.finrank ℂ S - 1 := by
    have hsum : Module.finrank ℝ L1 + Module.finrank ℝ W = Module.finrank ℝ Ssa := by
      rw [← Module.finrank_prod]
      exact LinearEquiv.finrank_eq (Submodule.prodEquivOfIsCompl L1 W hcompl)
    have hL1 : Module.finrank ℝ L1 = 1 := finrank_span_singleton hu₀_ne
    have hd1 : 1 ≤ Module.finrank ℂ S := one_le_finrank S
    omega
  let bW := (Module.finBasis ℝ W).reindex (finCongr hdim_W)
  let a : Fin (Module.finrank ℂ S - 1) → A := fun j ↦ ((bW j : W).1.1 : A)
  refine ⟨a, fun j ↦ ⟨(bW j : W).1.1.2, (bW j : W).1.2⟩, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro x (rfl | ⟨j, rfl⟩) <;> [exact S.one_mem'; exact (bW j : W).1.1.2]
  · set E := Submodule.span ℂ (insert (1 : A) (Set.range a))
    have hSsa_mem : ∀ w : Ssa, (w.1 : A) ∈ E := fun w ↦ by
      have hw : w ∈ L1 ⊔ W := hcompl.sup_eq_top.symm ▸ Submodule.mem_top
      obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
      have hw₁_mem : ((c • u₀ : Ssa).1 : A) ∈ E := by
        change c • (1 : A) ∈ E; rw [← Complex.coe_smul]
        exact E.smul_mem c (Submodule.subset_span (Set.mem_insert 1 _))
      have hw₂_coe : (w₂.1 : A) = ∑ j, (bW.repr ⟨w₂, hw₂⟩ j : ℂ) • a j := by
        have hval := congrArg (fun z : W ↦ (z.1.1 : A)) (bW.sum_repr ⟨w₂, hw₂⟩).symm
        let coeHom : W →+ A :=
          { toFun := fun z ↦ (z.1.1 : A), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        exact hval.trans (by
          simpa [coeHom, Complex.coe_smul, a] using
            map_sum coeHom (fun j ↦ bW.repr ⟨w₂, hw₂⟩ j • bW j) Finset.univ)
      have hw₂_mem : (w₂.1 : A) ∈ E := by
        rw [hw₂_coe]
        exact E.sum_mem fun j _ ↦
          E.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨j, rfl⟩))
      exact E.add_mem hw₁_mem hw₂_mem
    intro y hy
    rw [(realPart_add_I_smul_imaginaryPart y).symm]
    exact E.add_mem
      (hSsa_mem ⟨⟨(ℜ y : A), S.realPart_mem hy⟩, (ℜ y).2⟩)
      (E.smul_mem Complex.I (hSsa_mem ⟨⟨(ℑ y : A), S.imaginaryPart_mem hy⟩, (ℑ y).2⟩))

/-- Chosen sequence of self-adjoint generators of `S` (extended by `0` beyond `finrank ℂ S - 1` or
when `A` is trivial or `S` is infinite-dimensional). -/
@[expose, nolint defsWithUnderscore] def selfAdjointPackSeq (S : OperatorSubsystem A)
    (n : ℕ) : A := by
  classical
  exact if h : Nontrivial A ∧ FiniteDimensional ℂ S then
    if hn : n < Module.finrank ℂ S - 1 then
      (@exists_isSelfAdjoint_span_eq A _ S h.1 h.2).choose ⟨n, hn⟩
    else 0
  else 0

private lemma selfAdjointPackSeq_mem (S : OperatorSubsystem A) (n : ℕ) :
    selfAdjointPackSeq S n ∈ S := by
  classical
  unfold selfAdjointPackSeq; split_ifs with h hn
  · exact ((@exists_isSelfAdjoint_span_eq A _ S h.1 h.2).choose_spec.1 ⟨n, hn⟩).1
  · exact zero_mem S
  · exact zero_mem S

private lemma isSelfAdjoint_selfAdjointPackSeq (S : OperatorSubsystem A) (n : ℕ) :
    IsSelfAdjoint (selfAdjointPackSeq S n) := by
  classical
  unfold selfAdjointPackSeq; split_ifs with h hn
  · exact ((@exists_isSelfAdjoint_span_eq A _ S h.1 h.2).choose_spec.1 ⟨n, hn⟩).2
  · exact IsSelfAdjoint.zero A
  · exact IsSelfAdjoint.zero A

private lemma span_selfAdjointPackSeq (S : OperatorSubsystem A) [Nontrivial A]
    [FiniteDimensional ℂ S] :
    Submodule.span ℂ
        (insert (1 : A) { x : A | ∃ n < Module.finrank ℂ S - 1, selfAdjointPackSeq S n = x }) =
      S.carrier := by
  have hcond : Nontrivial A ∧ FiniteDimensional ℂ S := ⟨inferInstance, inferInstance⟩
  have hspec := (@exists_isSelfAdjoint_span_eq A _ S hcond.1 hcond.2).choose_spec.2
  have hset : { x : A | ∃ n < Module.finrank ℂ S - 1, selfAdjointPackSeq S n = x } =
      Set.range (@exists_isSelfAdjoint_span_eq A _ S hcond.1 hcond.2).choose := by
    ext x; constructor
    · rintro ⟨n, hn, rfl⟩; refine ⟨⟨n, hn⟩, ?_⟩; unfold selfAdjointPackSeq; simp [hcond, hn]
    · rintro ⟨j, rfl⟩; refine ⟨j.1, j.2, ?_⟩; unfold selfAdjointPackSeq; simp [hcond, j.2]
  rw [hset, hspec]

private lemma exists_upper_pair_of_lt {r s : ℕ} (hs : s < r * (r - 1) / 2) :
    ∃ p q : Fin r, p < q ∧ q.1 * (q.1 - 1) / 2 + p.1 = s := by
  induction r with
  | zero => simp at hs
  | succ r ih =>
    have hsplit : (r + 1) * r / 2 = r * (r - 1) / 2 + r := by
      rcases r with _ | k
      · simp
      · calc (k + 2) * (k + 1) / 2 = ((k + 1) * k + (k + 1) * 2) / 2 := by ring_nf
          _ = (k + 1) * k / 2 + (k + 1) := Nat.add_mul_div_right _ _ (by omega)
    simp only [Nat.add_sub_cancel] at hs; rw [hsplit] at hs
    by_cases hlt : s < r * (r - 1) / 2
    · obtain ⟨p, q, hpq, heq⟩ := ih hlt
      exact ⟨p.castSucc, q.castSucc, hpq, heq⟩
    · push Not at hlt
      refine ⟨⟨s - r * (r - 1) / 2, by omega⟩, ⟨r, Nat.lt_succ_self r⟩, ?_, ?_⟩
      · change s - r * (r - 1) / 2 < r; omega
      · change r * (r - 1) / 2 + (s - r * (r - 1) / 2) = s; omega

private lemma add_two_mul_choose_two_eq_sq {r : ℕ} (hr : 1 ≤ r) :
    r + 2 * (r * (r - 1) / 2) = r ^ 2 := by
  rcases r with _ | k
  · omega
  · simp only [Nat.add_sub_cancel]
    have heven : 2 ∣ (k + 1) * k := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(t + t + 1) * t, by ring⟩
      · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
    rw [Nat.mul_div_cancel' heven]; ring

/-- Self-adjoint $r \times r$ matrix packing $X = [x_{pq}] \in M_r(S)$ storing the $d - 1$
self-adjoint generators of $S$ on the diagonal and in conjugate off-diagonal pairs
$a_j \pm i a_k$ (defaulting to `0` when `A` is trivial or `S` is infinite-dimensional). -/
@[nolint defsWithUnderscore]
def selfAdjointMatrixPack (S : OperatorSubsystem A) :
    CStarMatrix (Fin (reductionRank S)) (Fin (reductionRank S)) A :=
  CStarMatrix.ofMatrix (Matrix.of fun p q : Fin (reductionRank S) ↦
    if p = q then selfAdjointPackSeq S p.1
    else if p < q then
      selfAdjointPackSeq S (reductionRank S + 2 * (q.1 * (q.1 - 1) / 2 + p.1)) +
        Complex.I • selfAdjointPackSeq S (reductionRank S + 2 * (q.1 * (q.1 - 1) / 2 + p.1) + 1)
    else
      selfAdjointPackSeq S (reductionRank S + 2 * (p.1 * (p.1 - 1) / 2 + q.1)) -
        Complex.I • selfAdjointPackSeq S (reductionRank S + 2 * (p.1 * (p.1 - 1) / 2 + q.1) + 1))

private lemma selfAdjointMatrixPack_apply (S : OperatorSubsystem A) (p q : Fin (reductionRank S)) :
    (selfAdjointMatrixPack S) p q =
      if p = q then selfAdjointPackSeq S p.1
      else if p < q then
        selfAdjointPackSeq S (reductionRank S + 2 * (q.1 * (q.1 - 1) / 2 + p.1)) +
          Complex.I • selfAdjointPackSeq S (reductionRank S + 2 * (q.1 * (q.1 - 1) / 2 + p.1) + 1)
      else
        selfAdjointPackSeq S (reductionRank S + 2 * (p.1 * (p.1 - 1) / 2 + q.1)) -
          Complex.I •
            selfAdjointPackSeq S (reductionRank S + 2 * (p.1 * (p.1 - 1) / 2 + q.1) + 1) := rfl

/-- Every entry of `(selfAdjointMatrixPack S)` belongs to `S`. -/
theorem selfAdjointMatrixPack_mem (S : OperatorSubsystem A) (p q : Fin (reductionRank S)) :
    (selfAdjointMatrixPack S) p q ∈ S := by
  rw [selfAdjointMatrixPack_apply]; split_ifs
  · exact selfAdjointPackSeq_mem S _
  · exact add_mem (selfAdjointPackSeq_mem S _) (S.carrier.smul_mem _ (selfAdjointPackSeq_mem S _))
  · exact sub_mem (selfAdjointPackSeq_mem S _) (S.carrier.smul_mem _ (selfAdjointPackSeq_mem S _))

/-- `(selfAdjointMatrixPack S)` is a self-adjoint matrix in `CStarMatrix`. -/
theorem isSelfAdjoint_selfAdjointMatrixPack (S : OperatorSubsystem A) :
    IsSelfAdjoint (selfAdjointMatrixPack S) := by
  ext p q
  rw [CStarMatrix.star_apply, selfAdjointMatrixPack_apply, selfAdjointMatrixPack_apply]
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · simp only [hpq.ne, hpq.ne', hpq, asymm hpq, ↓reduceIte, star_sub, star_smul, Complex.star_def,
      Complex.conj_I, (isSelfAdjoint_selfAdjointPackSeq S _).star_eq, neg_smul, sub_neg_eq_add]
  · simp only [↓reduceIte, (isSelfAdjoint_selfAdjointPackSeq S _).star_eq]
  · simp only [hqp.ne', hqp.ne, hqp, asymm hqp, ↓reduceIte, star_add, star_smul, Complex.star_def,
      Complex.conj_I, (isSelfAdjoint_selfAdjointPackSeq S _).star_eq, neg_smul, ← sub_eq_add_neg]

/-- For a finite-dimensional operator subsystem `S` of a nontrivial C⋆-algebra `A`, `1` together
with the entries of `(selfAdjointMatrixPack S)` spans `S` over `ℂ`. -/
theorem span_one_union_entries_selfAdjointMatrixPack (S : OperatorSubsystem A) [Nontrivial A]
    [FiniteDimensional ℂ S] :
    Submodule.span ℂ (insert (1 : A) { x : A | ∃ p q, (selfAdjointMatrixPack S) p q = x }) =
      S.carrier := by
  set E := Submodule.span ℂ (insert (1 : A) { x : A | ∃ p q, (selfAdjointMatrixPack S) p q = x })
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro x (rfl | ⟨p, q, rfl⟩) <;> [exact S.one_mem'; exact selfAdjointMatrixPack_mem S p q]
  · rw [← span_selfAdjointPackSeq S, Submodule.span_le]
    rintro x (rfl | ⟨m, hm, rfl⟩)
    · exact Submodule.subset_span (Set.mem_insert 1 _)
    · have hm_sq : m < (reductionRank S) ^ 2 :=
        lt_of_lt_of_le hm (finrank_sub_one_le_sq_reductionRank S)
      by_cases hmr : m < (reductionRank S)
      · let p : Fin (reductionRank S) := ⟨m, hmr⟩
        have hdiag : (selfAdjointMatrixPack S) p p = selfAdjointPackSeq S m := by
          rw [selfAdjointMatrixPack_apply]; simp [p]
        exact Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨p, p, hdiag⟩)
      · push Not at hmr
        let s := (m - (reductionRank S)) / 2
        have hs_lt : s < (reductionRank S) * (reductionRank S - 1) / 2 := by
          have hr_eq := add_two_mul_choose_two_eq_sq (one_le_reductionRank S)
          exact Nat.div_lt_of_lt_mul (by omega)
        obtain ⟨p, q, hpq, hidx⟩ := exists_upper_pair_of_lt hs_lt
        have hpq_entry : (selfAdjointMatrixPack S) p q =
            selfAdjointPackSeq S (reductionRank S + 2 * s) +
              Complex.I • selfAdjointPackSeq S (reductionRank S + 2 * s + 1) := by
          rw [selfAdjointMatrixPack_apply]; simp only [hpq.ne, hpq, ↓reduceIte, hidx]
        have hqp_entry : (selfAdjointMatrixPack S) q p =
            selfAdjointPackSeq S (reductionRank S + 2 * s) -
              Complex.I • selfAdjointPackSeq S (reductionRank S + 2 * s + 1) := by
          rw [selfAdjointMatrixPack_apply]; simp only [hpq.ne', asymm hpq, ↓reduceIte, hidx]
        have hmem_pq : (selfAdjointMatrixPack S) p q ∈ E :=
          Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨p, q, rfl⟩)
        have hmem_qp : (selfAdjointMatrixPack S) q p ∈ E :=
          Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨q, p, rfl⟩)
        have heven_mem : selfAdjointPackSeq S (reductionRank S + 2 * s) ∈ E := by
          have heq : selfAdjointPackSeq S (reductionRank S + 2 * s) =
              (2⁻¹ : ℂ) • (selfAdjointMatrixPack S p q + (selfAdjointMatrixPack S) q p) := by
            rw [hpq_entry, hqp_entry]
            calc selfAdjointPackSeq S (reductionRank S + 2 * s)
                = ((2⁻¹ : ℂ) * 2) • selfAdjointPackSeq S (reductionRank S + 2 * s) := by norm_num
              _ = (2⁻¹ : ℂ) • (selfAdjointPackSeq S (reductionRank S + 2 * s) +
                    Complex.I • selfAdjointPackSeq S (reductionRank S + 2 * s + 1) +
                    (selfAdjointPackSeq S (reductionRank S + 2 * s) -
                      Complex.I • selfAdjointPackSeq S (reductionRank S + 2 * s + 1))) := by module
          rw [heq]; exact E.smul_mem _ (E.add_mem hmem_pq hmem_qp)
        have hodd_mem : selfAdjointPackSeq S (reductionRank S + 2 * s + 1) ∈ E := by
          have hscalar : (-Complex.I * 2⁻¹ : ℂ) * (2 * Complex.I) = 1 := by
            calc (-Complex.I * 2⁻¹ : ℂ) * (2 * Complex.I)
                = -(Complex.I * Complex.I) * ((2⁻¹ : ℂ) * 2) := by ring
              _ = 1 := by rw [Complex.I_mul_I]; norm_num
          have heq : selfAdjointPackSeq S (reductionRank S + 2 * s + 1) =
              (-Complex.I * 2⁻¹ : ℂ) •
                (selfAdjointMatrixPack S p q - (selfAdjointMatrixPack S) q p) := by
            rw [hpq_entry, hqp_entry]
            calc selfAdjointPackSeq S (reductionRank S + 2 * s + 1)
                = ((-Complex.I * 2⁻¹ : ℂ) * (2 * Complex.I)) •
                    selfAdjointPackSeq S (reductionRank S + 2 * s + 1) := by rw [hscalar, one_smul]
              _ = (-Complex.I * 2⁻¹ : ℂ) • (selfAdjointPackSeq S (reductionRank S + 2 * s) +
                    Complex.I • selfAdjointPackSeq S (reductionRank S + 2 * s + 1) -
                    (selfAdjointPackSeq S (reductionRank S + 2 * s) -
                      Complex.I • selfAdjointPackSeq S (reductionRank S + 2 * s + 1))) := by module
          rw [heq]; exact E.smul_mem _ (E.sub_mem hmem_pq hmem_qp)
        rcases (by omega : m = (reductionRank S) + 2 * s ∨ m = (reductionRank S) + 2 * s + 1) with
            hm_eq | hm_eq <;> rw [hm_eq]
        · exact heven_mem
        · exact hodd_mem

end ReductionRankAndPacking

/-! ### Three-block matrices $D$, $K$, $P_j$, reduced operator system $R(S)$, and generator $T$ -/

section ReducedMatrices
variable {A : Type*} [CStarAlgebra A]

private def singleBlock {r : ℕ} (i j : Fin 3) (M : CStarMatrix (Fin r) (Fin r) A) :
    CStarMatrix (Fin 3) (Fin 3) (CStarMatrix (Fin r) (Fin r) A) :=
  CStarMatrix.ofMatrix (Matrix.single i j M)

private lemma singleBlock_apply {r : ℕ} (i j a b : Fin 3) (M : CStarMatrix (Fin r) (Fin r) A) :
    singleBlock i j M a b = if i = a ∧ j = b then M else 0 := by
  simp [singleBlock, Matrix.single_apply]

private lemma singleBlock_mul {r : ℕ} (i j k l : Fin 3)
    (M N : CStarMatrix (Fin r) (Fin r) A) :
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

private lemma star_singleBlock {r : ℕ} (i j : Fin 3) (M : CStarMatrix (Fin r) (Fin r) A) :
    star (singleBlock i j M) = singleBlock j i (star M) := by
  ext a b p q
  have hblk : (star (singleBlock i j M)) a b = singleBlock j i (star M) a b := by
    rw [CStarMatrix.star_apply, singleBlock_apply, singleBlock_apply]
    by_cases hi : i = b <;> by_cases hj : j = a <;> simp [hi, hj]
  exact congrArg (fun Z ↦ Z p q) hblk

private lemma singleBlock_add {r : ℕ} (i j : Fin 3) (M N : CStarMatrix (Fin r) (Fin r) A) :
    singleBlock i j (M + N) = singleBlock i j M + singleBlock i j N := by
  ext a b p q
  have hblk : singleBlock i j (M + N) a b =
      singleBlock i j M a b + singleBlock i j N a b := by
    rw [singleBlock_apply, singleBlock_apply, singleBlock_apply]
    split_ifs <;> simp
  exact congrArg (fun Z ↦ Z p q) hblk

private lemma singleBlock_smul {r : ℕ} (i j : Fin 3) (c : ℂ) (M : CStarMatrix (Fin r) (Fin r) A) :
    singleBlock i j (c • M) = c • singleBlock i j M := by
  ext a b p q
  have hblk : singleBlock i j (c • M) a b = c • singleBlock i j M a b := by
    rw [singleBlock_apply, singleBlock_apply]; split_ifs <;> simp
  exact congrArg (fun Z ↦ Z p q) hblk

private lemma singleBlock_zero {r : ℕ} (i j : Fin 3) :
    singleBlock i j (0 : CStarMatrix (Fin r) (Fin r) A) = 0 := by
  ext a b p q
  have hblk : singleBlock i j (0 : CStarMatrix (Fin r) (Fin r) A) a b = 0 := by
    rw [singleBlock_apply]; simp
  exact congrArg (fun Z ↦ Z p q) hblk

private lemma singleBlock_compress {r : ℕ} (i j : Fin 3)
    (Y : CStarMatrix (Fin 3) (Fin 3) (CStarMatrix (Fin r) (Fin r) A)) :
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

private def singleEntry {r : ℕ} (p q : Fin r) (a : A) : CStarMatrix (Fin r) (Fin r) A :=
  CStarMatrix.ofMatrix (Matrix.single p q a)

private lemma singleEntry_apply {r : ℕ} (p q u v : Fin r) (a : A) :
    singleEntry p q a u v = if p = u ∧ q = v then a else 0 := by
  simp [singleEntry, Matrix.single_apply]

private lemma singleEntry_add {r : ℕ} (p q : Fin r) (a b : A) :
    singleEntry p q (a + b) = singleEntry p q a + singleEntry p q b := by
  ext u v; rw [CStarMatrix.add_apply, singleEntry_apply, singleEntry_apply, singleEntry_apply]
  split_ifs <;> simp

private lemma singleEntry_smul {r : ℕ} (p q : Fin r) (c : ℂ) (a : A) :
    singleEntry p q (c • a) = c • singleEntry p q a := by
  ext u v; rw [CStarMatrix.smul_apply, singleEntry_apply, singleEntry_apply]
  split_ifs <;> simp

private lemma singleEntry_zero {r : ℕ} (p q : Fin r) : singleEntry p q (0 : A) = 0 := by
  ext u v; rw [singleEntry_apply]; simp

private lemma scalarStarAlgHom_stdBasis_eq_singleEntry {r : ℕ} (p q : Fin r) :
    CStarMatrix.scalarStarAlgHom (Fin r) A (CStarMatrix.stdBasis p q) = singleEntry p q 1 := by
  ext u v
  rw [CStarMatrix.scalarStarAlgHom_apply, CStarMatrix.stdBasis_apply, singleEntry_apply]
  by_cases hp : p = u <;> by_cases hq : q = v <;> simp [hp, hq]

private lemma singleEntry_mul {r : ℕ} (p₁ q₁ p₂ q₂ : Fin r) (a b : A) :
    singleEntry p₁ q₁ a * singleEntry p₂ q₂ b =
      if q₁ = p₂ then singleEntry p₁ q₂ (a * b) else 0 := by
  ext u v
  by_cases h : q₁ = p₂
  · subst h
    have hm : CStarMatrix.ofMatrix.symm (singleEntry p₁ q₁ a * singleEntry q₁ q₂ b) =
        Matrix.single p₁ q₁ a * Matrix.single q₁ q₂ b := rfl
    have hmul := congrArg (fun Z ↦ Z u v) (hm.trans (Matrix.single_mul_single_same a p₁ q₁ q₂ b))
    simpa [singleEntry] using hmul
  · have hm : CStarMatrix.ofMatrix.symm (singleEntry p₁ q₁ a * singleEntry p₂ q₂ b) =
        Matrix.single p₁ q₁ a * Matrix.single p₂ q₂ b := rfl
    have hmul := congrArg (fun Z ↦ Z u v)
      (hm.trans (Matrix.single_mul_single_of_ne a p₁ q₁ p₂ h b))
    simpa [h] using hmul

private lemma singleEntry_compress {r : ℕ} [NeZero r] (p q : Fin r)
    (X : CStarMatrix (Fin r) (Fin r) A) :
    singleEntry 0 p 1 * X * singleEntry q 0 1 = singleEntry 0 0 (X p q) := by
  ext u v
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single q]
  · rw [CStarMatrix.mul_apply, Finset.sum_eq_single p]
    · rw [singleEntry_apply, singleEntry_apply, singleEntry_apply]
      by_cases hu : (0 : Fin r) = u <;> by_cases hv : (0 : Fin r) = v <;> simp [hu, hv]
    · intro c _ hc; rw [singleEntry_apply]; simp [Ne.symm hc]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  · intro d _ hd
    have h0 : singleEntry q 0 (1 : A) d v = 0 := by rw [singleEntry_apply]; simp [Ne.symm hd]
    rw [h0, mul_zero]
  · intro hq; exact absurd (Finset.mem_univ q) hq

/-- The $j$-th diagonal $r \times r$ block projection $P_j = E_{jj} \otimes I_r$ in
$M_{3r}(A)$ for $j \in \{0, 1, 2\}$. -/
@[expose, nolint defsWithUnderscore] def reducedBlockProj (S : OperatorSubsystem A) (j : Fin 3) :
    CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A :=
  blockThreeEquiv (reductionRank S) A (CStarMatrix.ofMatrix (Matrix.single j j 1))

/-- Explicit $3 \times 3$ block formula for `OperatorSubsystem.reducedBlockProj`. -/
theorem reducedBlockProj_def (S : OperatorSubsystem A) (j : Fin 3) :
    reducedBlockProj S j =
      blockThreeEquiv (reductionRank S) A
        (CStarMatrix.ofMatrix (Matrix.single j j 1)) := rfl

/-- Block evaluation of `reducedBlockProj S j` under `(blockThreeEquiv (reductionRank S)
A).symm`. -/
@[simp, grind =] theorem blockThreeEquiv_symm_reducedBlockProj (S : OperatorSubsystem A)
    (j i k : Fin 3) :
    (blockThreeEquiv (reductionRank S) A).symm (reducedBlockProj S j) i k =
      if i = j ∧ k = j then 1 else 0 := by
  rw [reducedBlockProj_def S, StarAlgEquiv.symm_apply_apply]
  change singleBlock j j 1 i k = _; rw [singleBlock_apply]; simp [eq_comm]

/-- Each `reducedBlockProj S j` is a self-adjoint projection (`IsStarProjection`). -/
theorem isStarProjection_reducedBlockProj (S : OperatorSubsystem A) (j : Fin 3) :
    IsStarProjection (reducedBlockProj S j) := by
  refine IsStarProjection.map ?_ (blockThreeEquiv (reductionRank S) A).toStarAlgHom
  change IsStarProjection (singleBlock j j (1 : CStarMatrix (Fin (reductionRank S)) _ A))
  exact ⟨by rw [IsIdempotentElem, singleBlock_mul]; simp,
         by rw [IsSelfAdjoint, star_singleBlock, star_one]⟩

/-- Each `reducedBlockProj S j` is self-adjoint. -/
theorem isSelfAdjoint_reducedBlockProj (S : OperatorSubsystem A) (j : Fin 3) :
    IsSelfAdjoint (reducedBlockProj S j) :=
  (isStarProjection_reducedBlockProj S j).isSelfAdjoint

@[simp] theorem reducedBlockProj_mul (S : OperatorSubsystem A) (i j : Fin 3) :
    reducedBlockProj S i * reducedBlockProj S j = if i = j then reducedBlockProj S i else 0 := by
  rw [reducedBlockProj_def S, reducedBlockProj_def S]
  change blockThreeEquiv (reductionRank S) A (singleBlock i i 1) *
      blockThreeEquiv (reductionRank S) A (singleBlock j j 1) = _
  rw [← map_mul, singleBlock_mul, mul_one]
  by_cases hij : i = j
  · subst hij; simp [singleBlock]
  · simp [hij]

/-- Resolution of the identity $P_0 + P_1 + P_2 = I_{3r}$ for `reducedBlockProj S`. -/
theorem sum_reducedBlockProj (S : OperatorSubsystem A) :
    ∑ j : Fin 3, reducedBlockProj S j = 1 := by
  let f := (blockThreeEquiv (reductionRank S) A).symm.toStarAlgHom
  apply (blockThreeEquiv (reductionRank S) A).symm.injective
  change f (∑ j : Fin 3, reducedBlockProj S j) = f 1
  rw [map_sum, map_one]; ext i k p q
  simp only [CStarMatrix.sum_apply, f, StarAlgEquiv.toStarAlgHom_apply,
    blockThreeEquiv_symm_reducedBlockProj, CStarMatrix.one_apply]
  fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_three]

/-- The diagonal $3 \times 3$ block matrix $D = \mathrm{diag}(I_r, 2 I_r, 3 I_r) \in M_{3r}(A)$. -/
@[expose, nolint defsWithUnderscore] def reducedDiag (S : OperatorSubsystem A) :
    CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A :=
  blockThreeEquiv (reductionRank S) A
    (CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 3 ↦
      if i = j then ((i.1 + 1 : ℕ) : ℂ) • 1 else 0))

/-- Explicit $3 \times 3$ block formula for `OperatorSubsystem.reducedDiag`. -/
theorem reducedDiag_def (S : OperatorSubsystem A) :
    (reducedDiag S) = blockThreeEquiv (reductionRank S) A
      (CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 3 ↦
        if i = j then ((i.1 + 1 : ℕ) : ℂ) • 1 else 0)) := rfl
@[simp, grind =] theorem blockThreeEquiv_symm_reducedDiag (S : OperatorSubsystem A) (i j : Fin 3) :
    (blockThreeEquiv (reductionRank S) A).symm (reducedDiag S) i j =
      if i = j then ((i.1 + 1 : ℕ) : ℂ) • 1 else 0 := by
  rw [reducedDiag_def S, StarAlgEquiv.symm_apply_apply]; rfl

/-- Spectral expansion $D = P_0 + 2 P_1 + 3 P_2$ of `(reducedDiag S)`. -/
theorem reducedDiag_eq_sum_reducedBlockProj (S : OperatorSubsystem A) :
    (reducedDiag S) =
      reducedBlockProj S 0 + (2 : ℂ) • reducedBlockProj S 1 + (3 : ℂ) • reducedBlockProj S 2 := by
  let f := (blockThreeEquiv (reductionRank S) A).symm.toStarAlgHom
  apply (blockThreeEquiv (reductionRank S) A).symm.injective
  change f (reducedDiag S) =
    f (reducedBlockProj S 0 + (2 : ℂ) • reducedBlockProj S 1 + (3 : ℂ) • reducedBlockProj S 2)
  simp only [map_add, map_smul]; ext i j p q
  simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, f, StarAlgEquiv.toStarAlgHom_apply,
    blockThreeEquiv_symm_reducedDiag, blockThreeEquiv_symm_reducedBlockProj]
  fin_cases i <;> fin_cases j <;> simp

/-- `(reducedDiag S)` is self-adjoint. -/
theorem isSelfAdjoint_reducedDiag (S : OperatorSubsystem A) :
    IsSelfAdjoint (reducedDiag S) := by
  rw [reducedDiag_eq_sum_reducedBlockProj S]
  refine ((isSelfAdjoint_reducedBlockProj S 0).add ?_).add ?_
  · rw [IsSelfAdjoint, star_smul, (isSelfAdjoint_reducedBlockProj S 1).star_eq]; simp
  · rw [IsSelfAdjoint, star_smul, (isSelfAdjoint_reducedBlockProj S 2).star_eq]; simp

/-- First Lagrange spectral-projection polynomial identity
$P_0 = \frac{1}{2}(D - 2 I)(D - 3 I)$. -/
theorem reducedBlockProj_zero_eq (S : OperatorSubsystem A) :
    reducedBlockProj S 0 =
      (2⁻¹ : ℂ) • (reducedDiag S - 2 • 1) * (reducedDiag S - 3 • 1) := by
  have h1 : (reducedDiag S) - 2 • 1 = -(reducedBlockProj S 0) + reducedBlockProj S 2 := by
    rw [reducedDiag_eq_sum_reducedBlockProj, ← sum_reducedBlockProj S, Fin.sum_univ_three,
      ← Nat.cast_smul_eq_nsmul ℂ 2]; push_cast; module
  have h2 : (reducedDiag S) - 3 • 1 =
      -(2 : ℂ) • reducedBlockProj S 0 - reducedBlockProj S 1 := by
    rw [reducedDiag_eq_sum_reducedBlockProj, ← sum_reducedBlockProj S, Fin.sum_univ_three,
      ← Nat.cast_smul_eq_nsmul ℂ 3]; push_cast; module
  rw [h1, h2]
  simp only [smul_add, add_mul, mul_sub, neg_mul, CStarMatrix.smul_mul, CStarMatrix.mul_smul,
    reducedBlockProj_mul]
  simp [smul_smul]

/-- Second Lagrange spectral-projection polynomial identity
$P_1 = -(D - I)(D - 3 I)$. -/
theorem reducedBlockProj_one_eq (S : OperatorSubsystem A) :
    reducedBlockProj S 1 = -(reducedDiag S - 1) * (reducedDiag S - 3 • 1) := by
  have h1 : (reducedDiag S) - 1 = reducedBlockProj S 1 + (2 : ℂ) • reducedBlockProj S 2 := by
    rw [reducedDiag_eq_sum_reducedBlockProj, ← sum_reducedBlockProj S, Fin.sum_univ_three]; module
  have h2 : (reducedDiag S) - 3 • 1 =
      -(2 : ℂ) • reducedBlockProj S 0 - reducedBlockProj S 1 := by
    rw [reducedDiag_eq_sum_reducedBlockProj, ← sum_reducedBlockProj S, Fin.sum_univ_three,
      ← Nat.cast_smul_eq_nsmul ℂ 3]; push_cast; module
  rw [h1, h2]
  simp only [neg_add_rev, add_mul, mul_sub, neg_mul, CStarMatrix.smul_mul, CStarMatrix.mul_smul,
    reducedBlockProj_mul]
  simp

/-- Third Lagrange spectral-projection polynomial identity
$P_2 = \frac{1}{2}(D - I)(D - 2 I)$. -/
theorem reducedBlockProj_two_eq (S : OperatorSubsystem A) :
    reducedBlockProj S 2 =
      (2⁻¹ : ℂ) • (reducedDiag S - 1) * (reducedDiag S - 2 • 1) := by
  have h1 : (reducedDiag S) - 1 = reducedBlockProj S 1 + (2 : ℂ) • reducedBlockProj S 2 := by
    rw [reducedDiag_eq_sum_reducedBlockProj, ← sum_reducedBlockProj S, Fin.sum_univ_three]; module
  have h2 : (reducedDiag S) - 2 • 1 = -(reducedBlockProj S 0) + reducedBlockProj S 2 := by
    rw [reducedDiag_eq_sum_reducedBlockProj, ← sum_reducedBlockProj S, Fin.sum_univ_three,
      ← Nat.cast_smul_eq_nsmul ℂ 2]; push_cast; module
  rw [h1, h2]
  simp only [smul_add, add_mul, mul_add, mul_neg, CStarMatrix.smul_mul, reducedBlockProj_mul]
  simp [smul_smul]

/-- Auxiliary raw $3 \times 3$ block matrix for $K$ in
`CStarMatrix (Fin 3) (Fin 3) (CStarMatrix (Fin (reductionRank S)) (Fin (reductionRank S)) A)`. -/
@[expose, nolint defsWithUnderscore] def reducedBlockRaw (S : OperatorSubsystem A) :
    CStarMatrix (Fin 3) (Fin 3) (CStarMatrix (Fin (reductionRank S)) (Fin (reductionRank S)) A) :=
  let r := (reductionRank S)
  CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => CStarMatrix.scalarStarAlgHom (Fin r) A (cornerProj r)
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨0, _⟩, ⟨2, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩ => (selfAdjointMatrixPack S)
    | ⟨1, _⟩, ⟨2, _⟩ => CStarMatrix.scalarStarAlgHom (Fin r) A (cyclicShift r)
    | ⟨2, _⟩, ⟨0, _⟩ => 1
    | ⟨2, _⟩, ⟨1, _⟩ => CStarMatrix.scalarStarAlgHom (Fin r) A (star (cyclicShift r))
    | ⟨2, _⟩, ⟨2, _⟩ => 0)

/-- Block entry evaluation for `reducedBlockRaw S`. -/
@[simp] theorem reducedBlockRaw_apply (S : OperatorSubsystem A) (i j : Fin 3) :
    reducedBlockRaw S i j =
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => CStarMatrix.scalarStarAlgHom (Fin (reductionRank S)) A
          (cornerProj (reductionRank S))
      | ⟨0, _⟩, ⟨1, _⟩ => 1
      | ⟨0, _⟩, ⟨2, _⟩ => 1
      | ⟨1, _⟩, ⟨0, _⟩ => 1
      | ⟨1, _⟩, ⟨1, _⟩ => (selfAdjointMatrixPack S)
      | ⟨1, _⟩, ⟨2, _⟩ => CStarMatrix.scalarStarAlgHom (Fin (reductionRank S)) A
          (cyclicShift (reductionRank S))
      | ⟨2, _⟩, ⟨0, _⟩ => 1
      | ⟨2, _⟩, ⟨1, _⟩ => CStarMatrix.scalarStarAlgHom (Fin (reductionRank S)) A
          (star (cyclicShift (reductionRank S)))
      | ⟨2, _⟩, ⟨2, _⟩ => 0 := rfl

/-- The self-adjoint $3 \times 3$ block matrix
$K = \begin{pmatrix} Q & I_r & I_r \\ I_r & X & V \\ I_r & V^* & 0 \end{pmatrix} \in M_{3r}(A)$. -/
@[expose, nolint defsWithUnderscore] def reducedBlock (S : OperatorSubsystem A) :
    CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A :=
  blockThreeEquiv (reductionRank S) A (reducedBlockRaw S)

/-- Explicit $3 \times 3$ block formula for `OperatorSubsystem.reducedBlock`. -/
theorem reducedBlock_def (S : OperatorSubsystem A) :
    (reducedBlock S) = blockThreeEquiv (reductionRank S) A (reducedBlockRaw S) := rfl
@[simp, grind =] theorem blockThreeEquiv_symm_reducedBlock (S : OperatorSubsystem A) :
    (blockThreeEquiv (reductionRank S) A).symm (reducedBlock S) = (reducedBlockRaw S) :=
  StarAlgEquiv.symm_apply_apply _ _

/-- `(reducedBlock S)` is self-adjoint. -/
theorem isSelfAdjoint_reducedBlock (S : OperatorSubsystem A) :
    IsSelfAdjoint (reducedBlock S) := by
  have hraw : IsSelfAdjoint (reducedBlockRaw S) := by
    ext i j p q; rw [CStarMatrix.star_apply]
    have h1 : ∀ u v : Fin (reductionRank S),
        (star (1 : CStarMatrix _ _ A)) u v = (1 : CStarMatrix _ _ A) u v := fun u v ↦ by
      rw [star_one]
    fin_cases i <;> fin_cases j
    · change (star (CStarMatrix.scalarStarAlgHom _ A (cornerProj (reductionRank S)))) p q = _
      rw [← map_star, (isSelfAdjoint_cornerProj _).star_eq]; rfl
    · exact h1 p q
    · exact h1 p q
    · exact h1 p q
    · change (star (selfAdjointMatrixPack S)) p q = (selfAdjointMatrixPack S) p q
      rw [(isSelfAdjoint_selfAdjointMatrixPack S).star_eq]
    · change (star (CStarMatrix.scalarStarAlgHom _ A (star (cyclicShift _)))) p q = _
      rw [← map_star, star_star]; rfl
    · exact h1 p q
    · change (star (CStarMatrix.scalarStarAlgHom _ A (cyclicShift _))) p q = _
      rw [← map_star]; rfl
    · change (star (0 : CStarMatrix _ _ A)) p q = (0 : CStarMatrix _ _ A) p q; rw [star_zero]
  rw [reducedBlock_def S]
  exact hraw.map (blockThreeEquiv (reductionRank S) A).toStarAlgHom

/-- Every entry of `(reducedDiag S)` belongs to `S`. -/
theorem reducedDiag_entry_mem (S : OperatorSubsystem A) (p q : Fin (3 * (reductionRank S))) :
    (reducedDiag S) p q ∈ S := by
  rw [reducedDiag_def S, blockThreeEquiv_apply]
  let i := (finProdFinEquiv.symm p).1; let j := (finProdFinEquiv.symm q).1
  let k := (finProdFinEquiv.symm p).2; let l := (finProdFinEquiv.symm q).2
  change (if i = j then (((i.1 + 1 : ℕ) : ℂ) •
    (1 : CStarMatrix (Fin (reductionRank S)) (Fin (reductionRank S)) A)) else 0) k l ∈ S
  split_ifs with hij
  · simp only [CStarMatrix.smul_apply, CStarMatrix.one_apply]
    split_ifs <;> [exact S.carrier.smul_mem _ S.one_mem'; simp [zero_mem]]
  · exact zero_mem S

/-- Every entry of `(reducedBlock S)` belongs to `S`. -/
theorem reducedBlock_entry_mem (S : OperatorSubsystem A) (p q : Fin (3 * (reductionRank S))) :
    (reducedBlock S) p q ∈ S := by
  have raw_mem : ∀ (i j : Fin 3) (k l : Fin (reductionRank S)), (reducedBlockRaw S) i j k l ∈ S :=
    by
    have smem : ∀ Z : CStarMatrix (Fin (reductionRank S)) (Fin (reductionRank S)) ℂ,
        ∀ k l, CStarMatrix.scalarStarAlgHom (Fin (reductionRank S)) A Z k l ∈ S := fun Z k l ↦ by
      rw [CStarMatrix.scalarStarAlgHom_apply, Algebra.algebraMap_eq_smul_one]
      exact S.carrier.smul_mem _ S.one_mem'
    have omem : ∀ k l : Fin (reductionRank S),
        (1 : CStarMatrix (Fin (reductionRank S)) (Fin (reductionRank S)) A) k l ∈ S := fun k l ↦ by
      rw [CStarMatrix.one_apply]; split_ifs <;> [exact S.one_mem'; exact zero_mem S]
    intro i j k l
    fin_cases i <;> fin_cases j <;>
      first | exact smem _ k l | exact omem k l | exact selfAdjointMatrixPack_mem S k l |
        exact zero_mem S
  rw [reducedBlock_def, blockThreeEquiv_apply]; exact raw_mem _ _ _ _

/-- The three-element spanning family `![1, (reducedDiag S), (reducedBlock S)]` of the reduced
operator
subsystem $R(S)$. -/
@[expose, nolint defsWithUnderscore] def reducedBasis (S : OperatorSubsystem A) :
    Fin 3 → CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A :=
  ![1, (reducedDiag S), (reducedBlock S)]

/-- Explicit tuple formula for `OperatorSubsystem.reducedBasis`. -/
theorem reducedBasis_def (S : OperatorSubsystem A) :
    (reducedBasis S) = ![1, (reducedDiag S), (reducedBlock S)] := rfl

private lemma range_reducedBasis_eq (S : OperatorSubsystem A) :
    Set.range (reducedBasis S) = {1, (reducedDiag S), (reducedBlock S)} := by
  ext M; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [reducedBasis]
  · rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]

/-- Over any nontrivial unital C⋆-algebra `A`, the matrices `1`, `(reducedDiag S)`, and
`(reducedBlock S)` are `ℂ`-linearly independent. -/
theorem linearIndependent_reducedBasis (S : OperatorSubsystem A) [Nontrivial A] :
    LinearIndependent ℂ (reducedBasis S) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  simp only [reducedBasis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  let f := (blockThreeEquiv (reductionRank S) A).symm.toStarAlgHom
  have hblock : f (c 0 • 1 + c 1 • (reducedDiag S) + c 2 • (reducedBlock S)) = f 0 := congrArg f hc
  simp only [map_add, map_smul, map_one, map_zero, f, StarAlgEquiv.toStarAlgHom_apply,
    blockThreeEquiv_symm_reducedBlock] at hblock
  have scalar_zero : ∀ z : ℂ, z • (1 : A) = 0 → z = 0 := fun z hz ↦
    (smul_eq_zero.mp hz).resolve_right one_ne_zero
  have hγ : c 2 = 0 := by
    have h01 := congrArg (fun M ↦ M 0 1 0 0) hblock
    simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.zero_apply,
      blockThreeEquiv_symm_reducedDiag] at h01
    have h1_01 : (1 : CStarMatrix (Fin 3) (Fin 3)
        (CStarMatrix (Fin (reductionRank S)) (Fin (reductionRank S)) A)) 0 1 = 0 :=
      CStarMatrix.one_apply_ne (by decide)
    have hd_01 : (if (0 : Fin 3) = 1 then (((0 : Fin 3).1 + 1 : ℕ) : ℂ) • 1 else
        (0 : CStarMatrix (Fin (reductionRank S)) (Fin (reductionRank S)) A)) = 0 := by simp
    have hk_01 : (reducedBlockRaw S) 0 1 = 1 := rfl
    rw [h1_01, hd_01, hk_01] at h01
    simp only [CStarMatrix.zero_apply, smul_zero, zero_add, CStarMatrix.one_apply_eq] at h01
    exact scalar_zero (c 2) h01
  have hαβ1 : c 0 + c 1 = 0 := by
    have h00 := congrArg (fun M ↦ M 0 0 0 0) hblock
    rw [hγ] at h00
    simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.zero_apply,
      zero_smul, add_zero, blockThreeEquiv_symm_reducedDiag, ↓reduceIte,
      CStarMatrix.one_apply_eq] at h00
    exact scalar_zero (c 0 + c 1) (by simpa [Nat.cast_zero, zero_add, one_smul, add_smul] using h00)
  have hαβ3 : c 0 + 3 * c 1 = 0 := by
    have h22 := congrArg (fun M ↦ M 2 2 0 0) hblock
    rw [hγ] at h22
    simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.zero_apply,
      zero_smul, add_zero, blockThreeEquiv_symm_reducedDiag, ↓reduceIte,
      CStarMatrix.one_apply_eq] at h22
    have hcast : ((2 + 1 : ℕ) : ℂ) = 3 := by norm_num
    rw [show ((2 : Fin 3).1 + 1 : ℕ) = 2 + 1 from rfl, hcast, smul_smul, ← add_smul,
      mul_comm (c 1) 3] at h22
    exact scalar_zero (c 0 + 3 * c 1) h22
  have hc1 : c 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hαβ3 - hαβ1 : (2 : ℂ) * c 1 = 0)).resolve_left
      two_ne_zero
  have hc0 : c 0 = 0 := by linear_combination hαβ1 - hc1
  intro i; fin_cases i <;> assumption

/-- Single non-self-adjoint generator $T = D + i K \in M_{3r}(S)$ of the reduced operator
subsystem $R(S)$. -/
@[expose, nolint defsWithUnderscore] def reducedGenerator (S : OperatorSubsystem A) :
    CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A :=
  (reducedDiag S) + Complex.I • (reducedBlock S)

/-- Explicit formula for `OperatorSubsystem.reducedGenerator`. -/
theorem reducedGenerator_def (S : OperatorSubsystem A) :
    (reducedGenerator S) = (reducedDiag S) + Complex.I • (reducedBlock S) := rfl

/-- Adjoint formula $T^* = D - i K$ for `(reducedGenerator S)`. -/
theorem star_reducedGenerator (S : OperatorSubsystem A) :
    star (reducedGenerator S) = (reducedDiag S) - Complex.I • (reducedBlock S) := by
  rw [reducedGenerator_def S, star_add, star_smul, (isSelfAdjoint_reducedDiag S).star_eq,
    (isSelfAdjoint_reducedBlock S).star_eq, Complex.star_def, Complex.conj_I, neg_smul,
    sub_eq_add_neg]

/-- Recovery of `(reducedDiag S)` as the real part $\frac{1}{2}(T + T^*)$ of `(reducedGenerator
S)`. -/
theorem reducedDiag_eq_of_reducedGenerator (S : OperatorSubsystem A) :
    (reducedDiag S) = (2⁻¹ : ℂ) • (reducedGenerator S + star (reducedGenerator S)) := by
  rw [star_reducedGenerator S, reducedGenerator_def S]
  calc (reducedDiag S) = ((2⁻¹ : ℂ) * 2) • (reducedDiag S) := by norm_num
    _ = (2⁻¹ : ℂ) • (reducedDiag S + Complex.I • (reducedBlock S) +
          (reducedDiag S - Complex.I • (reducedBlock S))) := by module

/-- Recovery of `(reducedBlock S)` as the imaginary part $\frac{1}{2i}(T - T^*)$ of
`(reducedGenerator S)`. -/
theorem reducedBlock_eq_of_reducedGenerator (S : OperatorSubsystem A) :
    (reducedBlock S) =
      (-Complex.I * 2⁻¹ : ℂ) • (reducedGenerator S - star (reducedGenerator S)) := by
  have hscalar : (-Complex.I * 2⁻¹ : ℂ) * (2 * Complex.I) = 1 := by
    calc (-Complex.I * 2⁻¹ : ℂ) * (2 * Complex.I)
        = -(Complex.I * Complex.I) * ((2⁻¹ : ℂ) * 2) := by ring
      _ = 1 := by rw [Complex.I_mul_I]; norm_num
  rw [star_reducedGenerator S, reducedGenerator_def S]
  calc (reducedBlock S) = ((-Complex.I * 2⁻¹ : ℂ) * (2 * Complex.I)) • (reducedBlock S) := by
        rw [hscalar, one_smul]
    _ = (-Complex.I * 2⁻¹ : ℂ) • (reducedDiag S + Complex.I • (reducedBlock S) -
          (reducedDiag S - Complex.I • (reducedBlock S))) := by module

end ReducedMatrices

/-! ### Reduced operator subsystem $R(S) \subset M_{3r}(S)$ and C⋆-generation of $M_{3r}(A)$ -/

section ReducedSystemAndGeneration
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The three-dimensional reduced operator subsystem
$R(S) = \mathrm{span}_{\mathbb{C}}\{I_{3r}, D, K\}$ inside $M_{3r}(A)$. -/
@[expose, nolint defsWithUnderscore] def reducedSystem (S : OperatorSubsystem A) :
    OperatorSubsystem
      (CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A) where
  carrier := Submodule.span ℂ {1, (reducedDiag S), (reducedBlock S)}
  one_mem' := Submodule.subset_span (by simp)
  star_mem' {x} hx := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl
      · rw [star_one]; exact Submodule.subset_span (by simp)
      · rw [(isSelfAdjoint_reducedDiag S).star_eq]; exact Submodule.subset_span (by simp)
      · rw [(isSelfAdjoint_reducedBlock S).star_eq]; exact Submodule.subset_span (by simp)
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add u v _ _ ihu ihv => rw [star_add]; exact Submodule.add_mem _ ihu ihv
    | smul c u _ ihu => rw [star_smul]; exact Submodule.smul_mem _ (star c) ihu

/-- Explicit carrier formula for `OperatorSubsystem.reducedSystem`. -/
theorem carrier_reducedSystem (S : OperatorSubsystem A) :
    (reducedSystem S).carrier = Submodule.span ℂ {1, (reducedDiag S), (reducedBlock S)} := rfl
@[simp, grind =] theorem mem_reducedSystem_iff (S : OperatorSubsystem A)
    {M : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A} :
    M ∈ (reducedSystem S) ↔ M ∈ Submodule.span ℂ {1, (reducedDiag S), (reducedBlock S)} := Iff.rfl

/-- `(reducedDiag S)` belongs to `(reducedSystem S)`. -/
theorem reducedDiag_mem_reducedSystem (S : OperatorSubsystem A) :
    (reducedDiag S) ∈ (reducedSystem S) := Submodule.subset_span (by simp)

/-- `(reducedBlock S)` belongs to `(reducedSystem S)`. -/
theorem reducedBlock_mem_reducedSystem (S : OperatorSubsystem A) :
    (reducedBlock S) ∈ (reducedSystem S) := Submodule.subset_span (by simp)

/-- Every matrix in the reduced operator subsystem $R(S)$ has entries in $S$, i.e.
$R(S) \subseteq M_{3r}(S)$. -/
theorem reducedSystem_le_matrixSubsystem (S : OperatorSubsystem A) :
    (reducedSystem S : Set
        (CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A)) ⊆
      (S.matrixSubsystem (Fin (3 * (reductionRank S))) : Set
        (CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A)) := by
  have hle :
      (reducedSystem S).carrier ≤ (S.matrixSubsystem (Fin (3 * (reductionRank S)))).carrier := by
    rw [carrier_reducedSystem S, Submodule.span_le]
    rintro M (rfl | rfl | rfl)
    · exact (S.matrixSubsystem (Fin (3 * (reductionRank S)))).one_mem'
    · exact reducedDiag_entry_mem S
    · exact reducedBlock_entry_mem S
  exact fun M hM ↦ hle hM

/-- `(reducedGenerator S)` belongs to `(reducedSystem S)`. -/
theorem reducedGenerator_mem_reducedSystem (S : OperatorSubsystem A) :
    (reducedGenerator S) ∈ (reducedSystem S) :=
  add_mem (reducedDiag_mem_reducedSystem S)
    ((reducedSystem S).carrier.smul_mem Complex.I (reducedBlock_mem_reducedSystem S))

/-- `(reducedGenerator S)` belongs to the matrix amplification $M_{3r}(S)$. -/
theorem reducedGenerator_mem_matrixSubsystem (S : OperatorSubsystem A) :
    (reducedGenerator S) ∈ S.matrixSubsystem (Fin (3 * (reductionRank S))) :=
  reducedSystem_le_matrixSubsystem S (reducedGenerator_mem_reducedSystem S)

/-- The reduced operator subsystem $R(S)$ is spanned by $\{1, T, T^*\}$ where $T = D + i K$ is
`(reducedGenerator S)`. -/
theorem carrier_reducedSystem_eq_span_reducedGenerator (S : OperatorSubsystem A) :
    (reducedSystem S).carrier =
      Submodule.span ℂ {1, (reducedGenerator S), star (reducedGenerator S)} := by
  refine le_antisymm ?_ ?_
  · rw [carrier_reducedSystem S, Submodule.span_le]
    rintro M (rfl | rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · rw [reducedDiag_eq_of_reducedGenerator S]
      exact Submodule.smul_mem _ _
        (Submodule.add_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          (Submodule.subset_span (Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    · rw [reducedBlock_eq_of_reducedGenerator S]
      exact Submodule.smul_mem _ _
        (Submodule.sub_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          (Submodule.subset_span (Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  · rw [Submodule.span_le]
    rintro M (rfl | rfl | rfl)
    · exact (reducedSystem S).one_mem'
    · exact (reducedGenerator_mem_reducedSystem S)
    · exact (reducedSystem S).star_mem' (reducedGenerator_mem_reducedSystem S)

/-- `(reducedSystem S)` is always finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalReducedSystem (S : OperatorSubsystem A) :
    FiniteDimensional ℂ (reducedSystem S) := by
  change FiniteDimensional ℂ (reducedSystem S).carrier
  rw [carrier_reducedSystem S, ← range_reducedBasis_eq S]
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- Over any nontrivial unital C⋆-algebra `A`, the reduced operator subsystem `(reducedSystem
S)` has
complex dimension `3`. -/
theorem finrank_reducedSystem (S : OperatorSubsystem A) [Nontrivial A] :
    Module.finrank ℂ (reducedSystem S) = 3 := by
  change Module.finrank ℂ (reducedSystem S).carrier = 3
  rw [carrier_reducedSystem S, ← range_reducedBasis_eq S,
    finrank_span_eq_card (linearIndependent_reducedBasis S), Fintype.card_fin]

/-- If a finite-dimensional operator subsystem `S` generates a nontrivial unital C⋆-algebra `A`
(`S.cstarClosure = ⊤`), then `(reducedDiag S)` and `(reducedBlock S)` generate the full matrix
C⋆-algebra $M_{3r}(A)$. -/
theorem cstarClosure_reducedDiag_reducedBlock (S : OperatorSubsystem A) [Nontrivial A]
    [FiniteDimensional ℂ S] (hgen : S.cstarClosure = ⊤) :
    StarSubalgebra.topologicalClosure
      (StarAlgebra.adjoin ℂ
        ({(reducedDiag S), (reducedBlock S)} :
          Set (CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A))) = ⊤ :=
            by
  set r := (reductionRank S)
  let e := blockThreeEquiv r A
  set C₀ : StarSubalgebra ℂ (CStarMatrix (Fin (3 * r)) (Fin (3 * r)) A) :=
    StarAlgebra.adjoin ℂ {(reducedDiag S), (reducedBlock S)}
  set C : StarSubalgebra ℂ (CStarMatrix (Fin (3 * r)) (Fin (3 * r)) A) := C₀.topologicalClosure
  let C₀' : StarSubalgebra ℂ (CStarMatrix (Fin 3) (Fin 3) (CStarMatrix (Fin r) (Fin r) A)) :=
    C₀.comap e.toStarAlgHom
  let C' : StarSubalgebra ℂ (CStarMatrix (Fin 3) (Fin 3) (CStarMatrix (Fin r) (Fin r) A)) :=
    C.comap e.toStarAlgHom
  have hle_C' : C₀' ≤ C' := fun X hX ↦ StarSubalgebra.le_topologicalClosure C₀ hX
  have hD : (reducedDiag S) ∈ C₀ := StarAlgebra.subset_adjoin ℂ _ (by simp)
  have hK : (reducedBlock S) ∈ C₀ := StarAlgebra.subset_adjoin ℂ _ (by simp)
  have hK' : (reducedBlockRaw S) ∈ C₀' := by change e (reducedBlockRaw S) ∈ C₀; exact hK
  have hP0 : reducedBlockProj S 0 ∈ C₀ := by
    rw [reducedBlockProj_zero_eq S, ← Nat.cast_smul_eq_nsmul ℂ 2, ← Nat.cast_smul_eq_nsmul ℂ 3]
    exact C₀.mul_mem
      (C₀.toSubmodule.smul_mem _ (C₀.sub_mem hD (C₀.toSubmodule.smul_mem _ C₀.one_mem)))
      (C₀.sub_mem hD (C₀.toSubmodule.smul_mem _ C₀.one_mem))
  have hP1 : reducedBlockProj S 1 ∈ C₀ := by
    rw [reducedBlockProj_one_eq S, ← Nat.cast_smul_eq_nsmul ℂ 3]
    exact C₀.mul_mem (C₀.neg_mem (C₀.sub_mem hD C₀.one_mem))
      (C₀.sub_mem hD (C₀.toSubmodule.smul_mem _ C₀.one_mem))
  have hP2 : reducedBlockProj S 2 ∈ C₀ := by
    rw [reducedBlockProj_two_eq S, ← Nat.cast_smul_eq_nsmul ℂ 2]
    exact C₀.mul_mem (C₀.toSubmodule.smul_mem _ (C₀.sub_mem hD C₀.one_mem))
      (C₀.sub_mem hD (C₀.toSubmodule.smul_mem _ C₀.one_mem))
  have hP' : ∀ j : Fin 3, singleBlock (A := A) (r := r) j j 1 ∈ C₀' := fun j ↦ by
    change e (singleBlock j j 1) ∈ C₀; fin_cases j <;> [exact hP0; exact hP1; exact hP2]
  have hK_entry : ∀ i j : Fin 3, singleBlock i j (reducedBlockRaw S i j) ∈ C₀' := fun i j ↦ by
    rw [← singleBlock_compress i j (reducedBlockRaw S)]
    exact C₀'.mul_mem (C₀'.mul_mem (hP' i) hK') (hP' j)
  have h01 : singleBlock (A := A) (r := r) 0 1 1 ∈ C₀' := hK_entry 0 1
  have h02 : singleBlock (A := A) (r := r) 0 2 1 ∈ C₀' := hK_entry 0 2
  have h10 : singleBlock (A := A) (r := r) 1 0 1 ∈ C₀' := by
    simpa [star_singleBlock] using C₀'.star_mem' h01
  have h20 : singleBlock (A := A) (r := r) 2 0 1 ∈ C₀' := by
    simpa [star_singleBlock] using C₀'.star_mem' h02
  have h12 : singleBlock (A := A) (r := r) 1 2 1 ∈ C₀' := by
    simpa [singleBlock_mul] using C₀'.mul_mem h10 h02
  have hblk_one : ∀ i j : Fin 3, singleBlock (A := A) (r := r) i j 1 ∈ C₀' := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact hP' 0
    · exact h01
    · exact h02
    · exact h10
    · exact hP' 1
    · exact h12
    · exact h20
    · simpa [star_singleBlock] using C₀'.star_mem' h12
    · exact hP' 2
  let embed00 : CStarMatrix (Fin r) (Fin r) ℂ →⋆ₙₐ[ℂ]
      CStarMatrix (Fin 3) (Fin 3) (CStarMatrix (Fin r) (Fin r) A) :=
    { toFun := fun Z ↦ singleBlock 0 0 (CStarMatrix.scalarStarAlgHom (Fin r) A Z)
      map_smul' := fun c X ↦ by rw [map_smul, singleBlock_smul]; rfl
      map_zero' := by rw [map_zero, singleBlock_zero]
      map_add' := fun X Y ↦ by rw [map_add, singleBlock_add]
      map_mul' := fun X Y ↦ by rw [map_mul, singleBlock_mul]; simp
      map_star' := fun X ↦ by rw [map_star, star_singleBlock] }
  let Msub : StarSubalgebra ℂ (CStarMatrix (Fin r) (Fin r) ℂ) :=
    { carrier := { Z | embed00 Z ∈ C₀' }
      mul_mem' := fun {Z₁ Z₂} h1 h2 ↦ by
        have h1' : embed00 Z₁ ∈ C₀' := h1; have h2' : embed00 Z₂ ∈ C₀' := h2
        change embed00 (Z₁ * Z₂) ∈ C₀'; rw [map_mul]; exact C₀'.mul_mem h1' h2'
      one_mem' := by
        change singleBlock 0 0 (CStarMatrix.scalarStarAlgHom (Fin r) A 1) ∈ C₀'
        rw [map_one]; exact hP' 0
      add_mem' := fun {Z₁ Z₂} h1 h2 ↦ by
        have h1' : embed00 Z₁ ∈ C₀' := h1; have h2' : embed00 Z₂ ∈ C₀' := h2
        change embed00 (Z₁ + Z₂) ∈ C₀'; rw [map_add]; exact C₀'.add_mem h1' h2'
      zero_mem' := by change embed00 0 ∈ C₀'; rw [map_zero]; exact C₀'.zero_mem
      algebraMap_mem' := fun c ↦ by
        have h1' : embed00 1 ∈ C₀' := by
          change singleBlock 0 0 (CStarMatrix.scalarStarAlgHom (Fin r) A 1) ∈ C₀'
          rw [map_one]; exact hP' 0
        change embed00 (algebraMap ℂ _ c) ∈ C₀'
        rw [Algebra.algebraMap_eq_smul_one, map_smul]; exact C₀'.toSubmodule.smul_mem c h1'
      star_mem' := fun {Z} hZ ↦ by
        have hZ' : embed00 Z ∈ C₀' := hZ
        change embed00 (star Z) ∈ C₀'; rw [map_star]; exact C₀'.star_mem' hZ' }
  have hMsub_top : Msub = ⊤ := by
    refine top_unique ?_
    rw [← adjoin_cornerProj_cyclicShift r]
    refine StarAlgebra.adjoin_le ?_
    rintro Z (rfl | rfl)
    · exact hK_entry 0 0
    · have h12V : singleBlock 1 2 (CStarMatrix.scalarStarAlgHom (Fin r) A (cyclicShift r)) ∈
          C₀' := hK_entry 1 2
      have hmul := C₀'.mul_mem (C₀'.mul_mem h01 h12V) h20
      change singleBlock 0 0 (CStarMatrix.scalarStarAlgHom (Fin r) A (cyclicShift r)) ∈ C₀'
      simpa [singleBlock_mul] using hmul
  have hscalar_blk : ∀ (i j : Fin 3) (p q : Fin r),
      singleBlock i j (singleEntry (A := A) p q 1) ∈ C₀' := fun i j p q ↦ by
    have hmem_Msub : CStarMatrix.stdBasis p q ∈ Msub := hMsub_top.symm ▸ trivial
    have h00 : singleBlock 0 0 (singleEntry (A := A) p q 1) ∈ C₀' := by
      rw [← scalarStarAlgHom_stdBasis_eq_singleEntry]; exact hmem_Msub
    simpa [singleBlock_mul] using C₀'.mul_mem (C₀'.mul_mem (hblk_one i 0) h00) (hblk_one 0 j)
  have hX_corner : ∀ p q : Fin r,
      singleBlock 0 0 (singleEntry 0 0 (selfAdjointMatrixPack S p q)) ∈ C₀' := fun p q ↦ by
    have hX11 : singleBlock 1 1 (selfAdjointMatrixPack S) ∈ C₀' := hK_entry 1 1
    simpa [singleBlock_mul, singleEntry_compress] using
      C₀'.mul_mem (C₀'.mul_mem (hscalar_blk 0 1 0 p) hX11) (hscalar_blk 1 0 q 0)
  let cornerHom : A →⋆ₙₐ[ℂ] CStarMatrix (Fin 3) (Fin 3) (CStarMatrix (Fin r) (Fin r) A) :=
    { toFun := fun a ↦ singleBlock 0 0 (singleEntry 0 0 a)
      map_smul' := fun c a ↦ by rw [singleEntry_smul, singleBlock_smul]; rfl
      map_zero' := by rw [singleEntry_zero, singleBlock_zero]
      map_add' := fun a b ↦ by rw [singleEntry_add, singleBlock_add]
      map_mul' := fun a b ↦ by simp [singleBlock_mul, singleEntry_mul]
      map_star' := fun a ↦ by
        rw [star_singleBlock]; congr 1; ext u v
        rw [CStarMatrix.star_apply, singleEntry_apply, singleEntry_apply]
        by_cases huv : (0 : Fin r) = u ∧ (0 : Fin r) = v
        · rcases huv with ⟨rfl, rfl⟩; simp
        · have hvu : ¬ ((0 : Fin r) = v ∧ (0 : Fin r) = u) := fun ⟨hv, hu⟩ ↦ huv ⟨hu, hv⟩
          simp [huv, hvu] }
  let Asub : StarSubalgebra ℂ A :=
    { carrier := { a : A | cornerHom a ∈ C' }
      mul_mem' := fun {a b} ha hb ↦ by
        have ha' : cornerHom a ∈ C' := ha; have hb' : cornerHom b ∈ C' := hb
        change cornerHom (a * b) ∈ C'; rw [map_mul]; exact C'.mul_mem ha' hb'
      one_mem' := hle_C' (hscalar_blk 0 0 0 0)
      add_mem' := fun {a b} ha hb ↦ by
        have ha' : cornerHom a ∈ C' := ha; have hb' : cornerHom b ∈ C' := hb
        change cornerHom (a + b) ∈ C'; rw [map_add]; exact C'.add_mem ha' hb'
      zero_mem' := by change cornerHom 0 ∈ C'; rw [map_zero]; exact C'.zero_mem
      algebraMap_mem' := fun c ↦ by
        change cornerHom (algebraMap ℂ A c) ∈ C'
        rw [Algebra.algebraMap_eq_smul_one, map_smul]
        exact C'.toSubmodule.smul_mem c (hle_C' (hscalar_blk 0 0 0 0))
      star_mem' := fun {a} ha ↦ by
        have ha' : cornerHom a ∈ C' := ha
        change cornerHom (star a) ∈ C'; rw [map_star]; exact C'.star_mem' ha' }
  have hS_sub_Asub : (S : Set A) ⊆ (Asub : Set A) := by
    change (S.carrier : Set A) ⊆ (Asub.toSubmodule : Set A)
    rw [SetLike.coe_subset_coe, ← span_one_union_entries_selfAdjointMatrixPack S, Submodule.span_le]
    rintro x (rfl | ⟨p, q, rfl⟩) <;> [exact Asub.one_mem; exact hle_C' (hX_corner p q)]
  have hcont : Continuous (fun a : A ↦ e (cornerHom a)) := by
    refine continuous_pi fun u ↦ continuous_pi fun v ↦ ?_
    set iu := (finProdFinEquiv.symm u).1; set iv := (finProdFinEquiv.symm v).1
    set pu := (finProdFinEquiv.symm u).2; set pv := (finProdFinEquiv.symm v).2
    by_cases h1 : (0 : Fin 3) = iu ∧ (0 : Fin 3) = iv
    · rcases h1 with ⟨hu1, hv1⟩
      have hblk : ∀ a : A, singleBlock (0 : Fin 3) 0 (singleEntry (0 : Fin r) 0 a) iu iv =
          singleEntry (0 : Fin r) 0 a := fun a ↦ by
        rw [singleBlock_apply, ← hu1, ← hv1]; simp
      by_cases h2 : (0 : Fin r) = pu ∧ (0 : Fin r) = pv
      · rcases h2 with ⟨hpu, hpv⟩
        have hentry : (fun a : A ↦ e (cornerHom a) u v) = id := by
          ext a; change singleBlock 0 0 (singleEntry 0 0 a) iu iv pu pv = a
          rw [hblk, singleEntry_apply, ← hpu, ← hpv]; simp
        rw [hentry]; exact continuous_id
      · have hentry : (fun a : A ↦ e (cornerHom a) u v) = fun _ ↦ (0 : A) := by
          ext a; change singleBlock 0 0 (singleEntry 0 0 a) iu iv pu pv = 0
          rw [hblk, singleEntry_apply]; simp [h2]
        rw [hentry]; exact continuous_const
    · have hentry : (fun a : A ↦ e (cornerHom a) u v) = fun _ ↦ (0 : A) := by
        ext a; change singleBlock 0 0 (singleEntry (0 : Fin r) 0 a) iu iv pu pv = 0
        have hblk0 : singleBlock 0 0 (singleEntry (0 : Fin r) 0 a) iu iv = 0 := by
          rw [singleBlock_apply]; simp [h1]
        rw [hblk0]; rfl
      rw [hentry]; exact continuous_const
  have hAsub_closed : IsClosed (Asub : Set A) :=
    (StarSubalgebra.isClosed_topologicalClosure C₀).preimage hcont
  have hAsub_top : Asub = ⊤ := top_unique (hgen ▸ S.cstarClosure_minimal hS_sub_Asub hAsub_closed)
  have hall_units : ∀ (i j : Fin 3) (p q : Fin r) (a : A),
      singleBlock i j (singleEntry p q a) ∈ C' := fun i j p q a ↦ by
    have ha_mem : a ∈ Asub := hAsub_top.symm ▸ trivial
    have ha : singleBlock 0 0 (singleEntry 0 0 a) ∈ C' := ha_mem
    simpa [singleBlock_mul, singleEntry_mul] using
      C'.mul_mem (C'.mul_mem (hle_C' (hscalar_blk i 0 p 0)) ha) (hle_C' (hscalar_blk 0 j 0 q))
  refine top_unique fun M _ ↦ ?_
  have hdecomp : e.symm M =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin r, ∑ q : Fin r,
        singleBlock i j (singleEntry p q ((e.symm M) i j p q)) := by
    ext i₀ j₀ p₀ q₀; simp only [CStarMatrix.sum_apply]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single p₀]
        · rw [Finset.sum_eq_single q₀]
          · simp [singleBlock_apply, singleEntry_apply]
          · intro q _ hq; simp [singleBlock_apply, singleEntry_apply, hq]
          · intro hq₀; exact absurd (Finset.mem_univ q₀) hq₀
        · intro p _ hp
          exact Finset.sum_eq_zero fun q _ ↦ by simp [singleBlock_apply, singleEntry_apply, hp]
        · intro hp₀; exact absurd (Finset.mem_univ p₀) hp₀
      · intro j _ hj
        exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ by
          simp [singleBlock_apply, hj]
      · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun p _ ↦
        Finset.sum_eq_zero fun q _ ↦ by simp [singleBlock_apply, hi]
    · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
  have hmem_C' : e.symm M ∈ C' := by
    rw [hdecomp]
    exact C'.toSubmodule.sum_mem fun i _ ↦ C'.toSubmodule.sum_mem fun j _ ↦
      C'.toSubmodule.sum_mem fun p _ ↦ C'.toSubmodule.sum_mem fun q _ ↦ hall_units i j p q _
  simpa [C', e] using hmem_C'

/-- If a finite-dimensional operator subsystem `S` generates a nontrivial unital C⋆-algebra `A`
(`S.cstarClosure = ⊤`), then the three-dimensional reduced operator subsystem `(reducedSystem S)`
generates the full matrix C⋆-algebra $M_{3r}(A)$. -/
theorem cstarClosure_reducedSystem (S : OperatorSubsystem A) [Nontrivial A]
    [FiniteDimensional ℂ S] (hgen : S.cstarClosure = ⊤) :
    (reducedSystem S).cstarClosure = ⊤ := by
  have hsub : ({(reducedDiag S), (reducedBlock S)} :
      Set (CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A)) ⊆
      (reducedSystem S : Set _) := by
    rintro M (rfl | rfl) <;> [exact (reducedDiag_mem_reducedSystem S);
      exact (reducedBlock_mem_reducedSystem S)]
  have hle : StarSubalgebra.topologicalClosure
      (StarAlgebra.adjoin ℂ ({(reducedDiag S), (reducedBlock S)} : Set _)) ≤
      (reducedSystem S).cstarClosure :=
    StarSubalgebra.topologicalClosure_mono (StarAlgebra.adjoin_mono hsub)
  exact top_unique (cstarClosure_reducedDiag_reducedBlock S hgen ▸ hle)

/-- If a finite-dimensional operator subsystem `S` generates a nontrivial unital C⋆-algebra `A`
(`S.cstarClosure = ⊤`),
  then the single operator `(reducedGenerator S)` ($T = D + i K$) generates the
full matrix C⋆-algebra $M_{3r}(A)$. -/
theorem cstarClosure_reducedGenerator (S : OperatorSubsystem A) [Nontrivial A]
    [FiniteDimensional ℂ S] (hgen : S.cstarClosure = ⊤) :
    StarSubalgebra.topologicalClosure
      (StarAlgebra.adjoin ℂ
        ({(reducedGenerator S)} :
          Set (CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A))) = ⊤ :=
            by
  set G := StarAlgebra.adjoin ℂ
    ({(reducedGenerator S)} :
      Set (CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A))
  have hT : (reducedGenerator S) ∈ G := StarAlgebra.subset_adjoin ℂ _ (Set.mem_singleton _)
  have hTstar : star (reducedGenerator S) ∈ G := G.star_mem' hT
  have hsub : ({(reducedDiag S), (reducedBlock S)} :
      Set (CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A)) ⊆
      (G : Set _) := by
    rintro M (rfl | rfl)
    · rw [reducedDiag_eq_of_reducedGenerator S]
      exact G.toSubmodule.smul_mem _ (G.add_mem hT hTstar)
    · rw [reducedBlock_eq_of_reducedGenerator S]
      exact G.toSubmodule.smul_mem _ (G.sub_mem hT hTstar)
  have hle : StarSubalgebra.topologicalClosure
      (StarAlgebra.adjoin ℂ ({(reducedDiag S), (reducedBlock S)} : Set _)) ≤
      G.topologicalClosure :=
    StarSubalgebra.topologicalClosure_mono (StarAlgebra.adjoin_le hsub)
  exact top_unique (cstarClosure_reducedDiag_reducedBlock S hgen ▸ hle)

end ReducedSystemAndGeneration

end Papers.arxiv_2609_38539

end

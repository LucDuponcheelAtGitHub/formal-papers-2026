module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Andrew D. Lin, "An
   Approximate Cauchy-Schwarz Inequality and Improved Bounds for Sherali-Adams Refutation of
   Semirandom CSPs", arXiv:2608.18048v1, https://arxiv.org/abs/2608.18048. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18048.ApproxCauchySchwarz
public import Papers.arxiv_2608_18048.XORInstances

import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Kikuchi Matrices, Regular Partitions, Induced $2$-XOR, and Spectral Certificates

This module formalizes the certifying matrix constructions and spectral certificate definitions for
random and semirandom $k$-XOR Sherali–Adams refutation in Lean with standard axioms, building on
`Papers.arxiv_2608_18048.ApproxCauchySchwarz` and `Papers.arxiv_2608_18048.XORInstances`:

1. **Matrix reindexing bridges**: invariance of `matrixQuadForm`, `rowL1Norm`, `minRowL1Norm`,
   `matrixL1Norm`, `normWalkMatrix`, and `realMatrixSpectralRadius` under `Matrix.reindex e e`,
   connecting `PairIdx n k` matrices to `(Fin (k - 1) → Fin n)`-indexed matrices.
2. **Random Kikuchi matrices and $\delta$-spectral certificates**: the $([n]^{(k-1)/2})^2$-indexed
   Kikuchi matrix $A(\psi)$, symmetry, integrality for $\pm 1$ signs, quadratic form identity,
   sum-of-squares slice decomposition, entrywise $\ell_1$ norm bound, and $\delta$-spectral
   certificates (`kikuchiMatrix`, `quadForm_kikuchiMatrix`, `sum_xorPoly_lastCoordSlice_sq`,
   `matrixL1Norm_kikuchiMatrix_le`, `IsDeltaSpectralCertificate`,
   `IsDeltaSpectralCertificate.realMatrixSpectralRadius_le`).
3. **Regular partitions and $(\gamma, \delta)$-spectral certificates**: regular slice partitions
   $P = \bigsqcup_i \bigsqcup_{j \in [p_i]} \mathcal{H}_i^{(j)}$ with $\le 2n$ total parts of size
   $\le |\mathcal{H}| / n$, existence when $\mathcal{H} = \emptyset$ or $n \le |\mathcal{H}|$,
   partitioned Kikuchi matrices $A'_P(\psi)$, quadratic form and partwise square identities, exact
   all-ones $\ell_1$ norm, and $(\gamma, \delta)$-spectral certificates (`RegularPartition`,
   `regularPartitionEmpty`, `exists_regularPartition`, `partKikuchiMatrix`,
   `quadForm_partKikuchiMatrix`, `sum_xorPoly_parts_sq`,
   `matrixL1Norm_partKikuchiMatrix_allOnes`, `abs_partKikuchiMatrix_le_allOnes`,
   `IsGammaDeltaSpectralCertificateAt`, `IsGammaDeltaSpectralCertificate`).
4. **Induced $2$-XOR instances and induced $(\gamma, \delta)$-spectral certificates**: $f$-induced
   $2$-XOR instances $\phi$ of $\psi$, parity assignment pullback $\phi(y(x)) = \psi(x)$, weighted
   adjacency matrix $A'(\phi)$, quadratic form identity $y^\top A'(\phi) y = 2\phi(y)$, $\ell_1$
   bound $\le 2|\mathcal{H}|$, induced $(\gamma, \delta)$-spectral certificates, and the canonical
   even-$k$ halving construction with at most $n^{k/2}$ variables (`InducedTwoXOR`, `inducedPoly`,
   `inducedAssign`, `inducedPoly_inducedAssign_eq_xorPoly`, `inducedAdjMatrix`,
   `quadForm_inducedAdjMatrix`, `matrixL1Norm_inducedAdjMatrix_le`,
   `IsInducedSpectralCertificateAt`, `IsInducedSpectralCertificate`, `evenInducedTwoXOR`,
   `card_vars_evenInducedTwoXOR_le`).

## Main declarations

- **Reindexing bridges**: `matrixQuadForm_sum`, `matrixQuadForm_reindex`, `rowL1Norm_reindex`,
  `minRowL1Norm_reindex`, `matrixL1Norm_reindex`, `normWalkMatrix_reindex`,
  `realMatrixSpectralRadius_reindex`, `isSymm_reindex`.
- **Random Kikuchi matrix and $\delta$-certificates**: `kikuchiMatrix`, `kikuchiMatrix_isSymm`,
  `exists_int_kikuchiMatrix_apply`, `quadForm_kikuchiMatrix`, `quadForm_reindex_kikuchiMatrix`,
  `sum_xorPoly_lastCoordSlice_sq`, `matrixL1Norm_kikuchiMatrix_le`, `IsDeltaSpectralCertificate`,
  `IsDeltaSpectralCertificate.realMatrixSpectralRadius_le`.
- **Regular partitions and $(\gamma, \delta)$-certificates**: `RegularPartition`,
  `regularPartitionEmpty`, `exists_regularPartition`, `partKikuchiMatrix`,
  `partKikuchiMatrix_isSymm`, `exists_int_partKikuchiMatrix_apply`,
  `exists_int_zeroPadSubmatrix_partKikuchiMatrix_apply`, `quadForm_partKikuchiMatrix`,
  `quadForm_reindex_partKikuchiMatrix`, `sum_xorPoly_parts_sq`, `partKikuchiMatrix_allOnes_nonneg`,
  `abs_partKikuchiMatrix_le_allOnes`, `matrixL1Norm_partKikuchiMatrix_allOnes`,
  `matrixL1Norm_partKikuchiMatrix_le`, `IsGammaDeltaSpectralCertificateAt`,
  `IsGammaDeltaSpectralCertificate`, `IsGammaDeltaSpectralCertificateAt.abs_quadForm_sub_le`.
- **Induced $2$-XOR and induced $(\gamma, \delta)$-certificates**: `InducedTwoXOR`, `inducedPoly`,
  `inducedAssign`, `inducedPoly_inducedAssign_eq_xorPoly`, `inducedAdjMatrix`,
  `inducedAdjMatrix_isSymm`, `exists_int_inducedAdjMatrix_apply`,
  `exists_int_zeroPadSubmatrix_inducedAdjMatrix_apply`, `quadForm_inducedAdjMatrix`,
  `matrixL1Norm_inducedAdjMatrix_le`, `IsInducedSpectralCertificateAt`,
  `IsInducedSpectralCertificate`, `IsInducedSpectralCertificateAt.abs_quadForm_sub_le`,
  `evenClausePairEmb`, `evenInducedTwoXOR`, `card_vars_evenInducedTwoXOR_le`.

## Source correspondence

- `main.tex` (`arXiv:2608.18048v1`):
  - Section 3 (`\section{Refuting Random $k$-XOR}`, lines 440–452, 468–472):
    Kikuchi matrix $A(\psi)$, quadratic form identity, slice sum-of-squares expansion, $\ell_1$
    bound, and $\delta$-spectral certificates (`kikuchiMatrix`, `quadForm_kikuchiMatrix`,
    `sum_xorPoly_lastCoordSlice_sq`, `matrixL1Norm_kikuchiMatrix_le`,
    `IsDeltaSpectralCertificate`, `IsDeltaSpectralCertificate.realMatrixSpectralRadius_le`).
  - Section 4 (`\section{Refuting Semirandom $k$-XOR}`, lines 495–547, 564–579, 592–596, 607, 620):
    Regular partitions and existence via chunking (`RegularPartition`, `exists_regularPartition`),
    partitioned Kikuchi matrix $A'_P(\psi)$, quadratic form and pruning bounds, all-ones domination,
    and $(\gamma, \delta)$-spectral certificates (`partKikuchiMatrix`, `quadForm_partKikuchiMatrix`,
    `sum_xorPoly_parts_sq`, `abs_partKikuchiMatrix_le_allOnes`,
    `matrixL1Norm_partKikuchiMatrix_allOnes`, `IsGammaDeltaSpectralCertificateAt`,
    `IsGammaDeltaSpectralCertificate`), together with $f$-induced $2$-XOR instances, weighted
    adjacency matrices $A'(\phi)$, induced $(\gamma, \delta)$-spectral certificates, and the
    even-$k$ halving reduction (`InducedTwoXOR`, `inducedPoly`, `inducedAssign`,
    `inducedAdjMatrix`, `quadForm_inducedAdjMatrix`, `IsInducedSpectralCertificate`,
    `evenInducedTwoXOR`).
-/

public section
noncomputable section

namespace Papers.arxiv_2608_18048

open Finset
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

local notation "σ" => Cslib.BitString.signVal
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### 1. Matrix Sum Linearity and Reindexing Invariance -/

/-- Linearity of `matrixQuadForm` in finite matrix sums. -/
lemma matrixQuadForm_sum {ι α : Type*} [Fintype α] (s : Finset ι) (M : ι → Matrix α α ℝ)
    (v : α → ℝ) :
    matrixQuadForm (∑ i ∈ s, M i) v = ∑ i ∈ s, matrixQuadForm (M i) v := by
  simp_rw [matrixQuadForm_def, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

/-- Reindexing invariance of `matrixQuadForm` along `e : α ≃ β`. -/
lemma matrixQuadForm_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix α α ℝ) (v : β → ℝ) :
    matrixQuadForm (Matrix.reindex e e M) v = matrixQuadForm M (v ∘ e) := by
  rw [matrixQuadForm_def, matrixQuadForm_def, ← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← e.sum_comp]
  simp [Matrix.reindex_apply, Function.comp_apply]

/-- Symmetry is preserved by `Matrix.reindex e e`. -/
lemma isSymm_reindex {α β : Type*} (e : α ≃ β) {M : Matrix α α ℝ} (hM : M.IsSymm) :
    (Matrix.reindex e e M).IsSymm := by
  ext a b
  simpa [Matrix.reindex_apply] using hM.apply (e.symm a) (e.symm b)

/-- Row $\ell_1$ norm under `Matrix.reindex e e`. -/
lemma rowL1Norm_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix α α ℝ) (u : α) :
    rowL1Norm (Matrix.reindex e e M) (e u) = rowL1Norm M u := by
  rw [rowL1Norm_def, ← e.sum_comp]
  simp [rowL1Norm_def, Matrix.reindex_apply]

/-- Minimum row $\ell_1$ norm is invariant under `Matrix.reindex e e`. -/
lemma minRowL1Norm_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix α α ℝ) :
    minRowL1Norm (Matrix.reindex e e M) = minRowL1Norm M := by
  by_cases hα : Nonempty α
  · have : Nonempty α := hα
    have : Nonempty β := ⟨e hα.some⟩
    apply le_antisymm
    · exact le_minRowL1Norm_iff.mpr fun u ↦ by
        rw [← rowL1Norm_reindex e M u]; exact minRowL1Norm_le _ (e u)
    · exact le_minRowL1Norm_iff.mpr fun w ↦ by
        rw [← e.apply_symm_apply w, rowL1Norm_reindex]; exact minRowL1Norm_le M (e.symm w)
  · have hα' : ¬ (Finset.univ : Finset α).Nonempty := fun ⟨u, _⟩ ↦ hα ⟨u⟩
    have hβ' : ¬ (Finset.univ : Finset β).Nonempty := fun ⟨w, _⟩ ↦ hα ⟨e.symm w⟩
    have h1 : minRowL1Norm (Matrix.reindex e e M) = 0 := by
      rw [minRowL1Norm_def]; exact dite_eq_right_iff.mpr fun h ↦ (hβ' h).elim
    have h2 : minRowL1Norm M = 0 := by
      rw [minRowL1Norm_def]; exact dite_eq_right_iff.mpr fun h ↦ (hα' h).elim
    rw [h1, h2]

/-- Total entrywise $\ell_1$ norm is invariant under `Matrix.reindex e e`. -/
lemma matrixL1Norm_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix α α ℝ) :
    matrixL1Norm (Matrix.reindex e e M) = matrixL1Norm M := by
  rw [matrixL1Norm_eq_sum_rowL1Norm, ← e.sum_comp]
  simp_rw [rowL1Norm_reindex, matrixL1Norm_eq_sum_rowL1Norm]

/-- `normWalkMatrix` commutes with `Matrix.reindex e e`. -/
lemma normWalkMatrix_reindex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix α α ℝ) :
    normWalkMatrix (Matrix.reindex e e M) = Matrix.reindex e e (normWalkMatrix M) := by
  ext a b
  have ha : a = e (e.symm a) := (e.apply_symm_apply a).symm
  conv_lhs => rw [ha]
  rw [normWalkMatrix_apply, rowL1Norm_reindex]
  simp [Matrix.reindex_apply, normWalkMatrix_apply]

/-- `realMatrixSpectralRadius` is invariant under `Matrix.reindex e e`. -/
lemma realMatrixSpectralRadius_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix α α ℝ) :
    realMatrixSpectralRadius (Matrix.reindex e e M) = realMatrixSpectralRadius M := by
  classical
  let MC : Matrix α α ℂ := M.map (Complex.ofRealHom : ℝ →+* ℂ)
  have hmap : (Matrix.reindex e e M).map (Complex.ofRealHom : ℝ →+* ℂ) =
      Matrix.reindexAlgEquiv ℂ ℂ e MC := by
    ext a b; simp [MC, Matrix.coe_reindexAlgEquiv]
  have hspec : spectrum ℂ (Matrix.reindexAlgEquiv ℂ ℂ e MC) = spectrum ℂ MC :=
    AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ e) MC
  rw [realMatrixSpectralRadius_def, realMatrixSpectralRadius_def, hmap]
  congr 1
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]

/-! ### 2. Slice Kikuchi Blocks and Shared Quadratic-Form Algebra -/

private lemma exists_int_zeroExtendSigns {n k : ℕ} {S : Finset (Fin k → Fin n)}
    {b : (Fin k → Fin n) → ℝ} (hb : ∀ U ∈ S, b U = 1 ∨ b U = -1) (U : Fin k → Fin n) :
    ∃ z : ℤ, zeroExtendSigns S b U = (z : ℝ) := by
  by_cases hU : U ∈ S
  · rcases hb U hU with h1 | hn1
    · exact ⟨1, by simp [hU, h1]⟩
    · exact ⟨-1, by simp [hU, hn1]⟩
  · exact ⟨0, by simp [hU]⟩

private lemma exists_int_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i = (z : ℝ)) :
    ∃ z : ℤ, (∑ i ∈ s, f i) = (z : ℝ) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨za, hza⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨zs, hzs⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨za + zs, by rw [Finset.sum_insert ha, hza, hzs, Int.cast_add]⟩

private def sliceKikuchiBlock {n k : ℕ} (S_slice : Finset (Fin k → Fin n))
    (b : (Fin k → Fin n) → ℝ) (i : Fin n) : Matrix (PairIdx n k) (PairIdx n k) ℝ :=
  Matrix.of fun u v ↦
    if u.1 = u.2 ∧ v.1 = v.2 then 0
    else
      zeroExtendSigns S_slice b (joinOddTuple u.1 v.1 i) *
        zeroExtendSigns S_slice b (joinOddTuple u.2 v.2 i) +
      zeroExtendSigns S_slice b (joinOddTuple v.1 u.1 i) *
        zeroExtendSigns S_slice b (joinOddTuple v.2 u.2 i)

private lemma quadForm_sliceKikuchiBlock {n k : ℕ} [NeZero k] (hk : Odd k)
    (S_slice : Finset (Fin k → Fin n)) (i : Fin n)
    (hslice : ∀ U ∈ S_slice, lastCoord U = i) (b : (Fin k → Fin n) → ℝ) (x : Ω[Fin n]) :
    matrixQuadForm (sliceKikuchiBlock S_slice b i)
      (fun u ↦ tensorVec x (pairIdxEquivTuple hk u)) =
      2 * ∑ U ∈ S_slice, ∑ U' ∈ S_slice.erase U,
        b U * b U' * tupleMonomial U x * tupleMonomial U' x := by
  let b' := zeroExtendSigns S_slice b
  let w : PairIdx n k → ℝ := fun u ↦ tensorVec x (pairIdxEquivTuple hk u)
  let f : (Fin k → Fin n) → ℝ := fun U ↦ b' U * tupleMonomial U x
  let term : PairIdx n k → PairIdx n k → ℝ := fun p₁ p₂ ↦
    if p₁ = p₂ then 0 else f (joinOddTuple p₁.1 p₁.2 i) * f (joinOddTuple p₂.1 p₂.2 i)
  have hpoint : ∀ u v : PairIdx n k,
      w u * sliceKikuchiBlock S_slice b i u v * w v =
        term (u.1, v.1) (u.2, v.2) + term (v.1, u.1) (v.2, u.2) := fun u v ↦ by
    have hcond1 : ((u.1, v.1) = (u.2, v.2)) ↔ (u.1 = u.2 ∧ v.1 = v.2) := Prod.ext_iff
    have hcond2 : ((v.1, u.1) = (v.2, u.2)) ↔ (u.1 = u.2 ∧ v.1 = v.2) :=
      Prod.ext_iff.trans and_comm
    by_cases heq : u.1 = u.2 ∧ v.1 = v.2
    · simp [sliceKikuchiBlock, term, heq, Prod.ext_iff]
    · have hne1 : (u.1, v.1) ≠ (u.2, v.2) := fun h ↦ heq (hcond1.mp h)
      have hne2 : (v.1, u.1) ≠ (v.2, u.2) := fun h ↦ heq (hcond2.mp h)
      have hwu : w u = tupleMonomial u.1 x * tupleMonomial u.2 x := by
        dsimp only [w]; rw [tensorVec_def]; exact tupleMonomial_pairIdxEquivTuple hk u x
      have hwv : w v = tupleMonomial v.1 x * tupleMonomial v.2 x := by
        dsimp only [w]; rw [tensorVec_def]; exact tupleMonomial_pairIdxEquivTuple hk v x
      have hsig : σ (x i) * σ (x i) = 1 := Cslib.BitString.signVal_mul_self (x i)
      simp only [sliceKikuchiBlock, Matrix.of_apply, heq, ↓reduceIte, term, hne1, hne2, f, b',
        hwu, hwv, tupleMonomial_joinOddTuple hk]
      calc (tupleMonomial u.1 x * tupleMonomial u.2 x) *
            (b' (joinOddTuple u.1 v.1 i) * b' (joinOddTuple u.2 v.2 i) +
             b' (joinOddTuple v.1 u.1 i) * b' (joinOddTuple v.2 u.2 i)) *
            (tupleMonomial v.1 x * tupleMonomial v.2 x)
          = ((tupleMonomial u.1 x * tupleMonomial u.2 x) *
             (b' (joinOddTuple u.1 v.1 i) * b' (joinOddTuple u.2 v.2 i) +
              b' (joinOddTuple v.1 u.1 i) * b' (joinOddTuple v.2 u.2 i)) *
             (tupleMonomial v.1 x * tupleMonomial v.2 x)) * (σ (x i) * σ (x i)) := by
              rw [hsig, mul_one]
        _ = _ := by ring
  let swapMid : (PairIdx n k × PairIdx n k) ≃ (PairIdx n k × PairIdx n k) :=
    { toFun := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
      invFun := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let swapCross : (PairIdx n k × PairIdx n k) ≃ (PairIdx n k × PairIdx n k) :=
    { toFun := fun q ↦ ((q.2.1, q.1.1), (q.2.2, q.1.2))
      invFun := fun q ↦ ((q.1.2, q.2.2), (q.1.1, q.2.1))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum1 : (∑ u : PairIdx n k, ∑ v : PairIdx n k, term (u.1, v.1) (u.2, v.2)) =
      ∑ p₁ : PairIdx n k, ∑ p₂ : PairIdx n k, term p₁ p₂ := by
    rw [← Fintype.sum_prod_type
          (fun q : PairIdx n k × PairIdx n k ↦ term (q.1.1, q.2.1) (q.1.2, q.2.2)),
        ← Fintype.sum_prod_type (fun q : PairIdx n k × PairIdx n k ↦ term q.1 q.2)]
    exact swapMid.sum_comp (fun q : PairIdx n k × PairIdx n k ↦ term q.1 q.2)
  have hsum2 : (∑ u : PairIdx n k, ∑ v : PairIdx n k, term (v.1, u.1) (v.2, u.2)) =
      ∑ p₁ : PairIdx n k, ∑ p₂ : PairIdx n k, term p₁ p₂ := by
    rw [← Fintype.sum_prod_type
          (fun q : PairIdx n k × PairIdx n k ↦ term (q.2.1, q.1.1) (q.2.2, q.1.2)),
        ← Fintype.sum_prod_type (fun q : PairIdx n k × PairIdx n k ↦ term q.1 q.2)]
    exact swapCross.sum_comp (fun q : PairIdx n k × PairIdx n k ↦ term q.1 q.2)
  have hpair_to_sub : (∑ p₁ : PairIdx n k, ∑ p₂ : PairIdx n k, term p₁ p₂) =
      ∑ u₁ : {U : Fin k → Fin n // lastCoord U = i},
        ∑ u₂ : {U : Fin k → Fin n // lastCoord U = i},
          if u₁.1 = u₂.1 then 0 else f u₁.1 * f u₂.1 := by
    let e := pairIdxEquivLastCoord hk i
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    have he1 : joinOddTuple (e.symm u₁).1 (e.symm u₁).2 i = u₁.1 := by
      rw [← pairIdxEquivLastCoord_apply hk i (e.symm u₁)]
      exact congrArg Subtype.val (e.apply_symm_apply u₁)
    have he2 : joinOddTuple (e.symm u₂).1 (e.symm u₂).2 i = u₂.1 := by
      rw [← pairIdxEquivLastCoord_apply hk i (e.symm u₂)]
      exact congrArg Subtype.val (e.apply_symm_apply u₂)
    have heq_iff : (e.symm u₁ = e.symm u₂) ↔ (u₁.1 = u₂.1) :=
      e.symm.injective.eq_iff.trans Subtype.ext_iff
    by_cases h : u₁.1 = u₂.1
    · simp [term, h, heq_iff.mpr h]
    · simp [term, h, heq_iff, he1, he2]
  let F_i : Finset (Fin k → Fin n) := Finset.univ.filter fun U ↦ lastCoord U = i
  have hsub_F : S_slice ⊆ F_i := fun U hU ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ U, hslice U hU⟩
  have hf_not : ∀ U, U ∉ S_slice → f U = 0 := fun U hU ↦ by
    simp [f, b', zeroExtendSigns_of_notMem b hU]
  have hsub_to_slice :
      (∑ u₁ : {U : Fin k → Fin n // lastCoord U = i},
        ∑ u₂ : {U : Fin k → Fin n // lastCoord U = i},
          if u₁.1 = u₂.1 then 0 else f u₁.1 * f u₂.1) =
      ∑ U ∈ S_slice, ∑ U' ∈ S_slice.erase U,
        b U * b U' * tupleMonomial U x * tupleMonomial U' x := by
    have hinner : ∀ U₁ : Fin k → Fin n,
        (∑ u₂ : {U : Fin k → Fin n // lastCoord U = i},
          if U₁ = u₂.1 then 0 else f U₁ * f u₂.1) =
        ∑ U₂ ∈ S_slice, if U₁ = U₂ then 0 else f U₁ * f U₂ := fun U₁ ↦ by
      rw [← Finset.sum_subtype F_i (fun _ ↦ by simp [F_i])
        (fun U₂ ↦ if U₁ = U₂ then 0 else f U₁ * f U₂)]
      exact (Finset.sum_subset hsub_F fun U₂ _ hnot ↦ by simp [hf_not U₂ hnot]).symm
    simp_rw [hinner]
    rw [← Finset.sum_subtype F_i (fun _ ↦ by simp [F_i])
      (fun U₁ ↦ ∑ U₂ ∈ S_slice, if U₁ = U₂ then 0 else f U₁ * f U₂),
      ← Finset.sum_subset hsub_F fun U₁ _ hnot ↦ by simp [hf_not U₁ hnot]]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    rw [← Finset.add_sum_erase S_slice (fun U' ↦ if U = U' then 0 else f U * f U') hU]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun U' hU' ↦ ?_
    have hne : U ≠ U' := (Finset.mem_erase.mp hU').1.symm
    have hmem' : U' ∈ S_slice := (Finset.mem_erase.mp hU').2
    simp only [hne, ↓reduceIte, f, b', zeroExtendSigns_of_mem b hU,
      zeroExtendSigns_of_mem b hmem']
    ring
  rw [matrixQuadForm_def,
    show (∑ a : PairIdx n k, ∑ b_1 : PairIdx n k,
      w a * sliceKikuchiBlock S_slice b i a b_1 * w b_1) =
      ∑ a : PairIdx n k, ∑ b_1 : PairIdx n k,
        (term (a.1, b_1.1) (a.2, b_1.2) + term (b_1.1, a.1) (b_1.2, a.2)) from
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b_1 _ ↦ hpoint a b_1]
  simp_rw [Finset.sum_add_distrib]
  rw [hsum1, hsum2, ← two_mul, hpair_to_sub, hsub_to_slice]

private lemma xorPoly_sq_eq_sum_sq_add_quadForm_slice {n k : ℕ} [NeZero k] (hk : Odd k)
    (S_slice : Finset (Fin k → Fin n)) (i : Fin n)
    (hslice : ∀ U ∈ S_slice, lastCoord U = i) (b : (Fin k → Fin n) → ℝ) (x : Ω[Fin n]) :
    xorPoly S_slice b x ^ 2 =
      (∑ U ∈ S_slice, b U ^ 2) +
        (1 / 2) * matrixQuadForm (sliceKikuchiBlock S_slice b i)
          (fun u ↦ tensorVec x (pairIdxEquivTuple hk u)) := by
  rw [quadForm_sliceKikuchiBlock hk S_slice i hslice b x,
    show (1 / 2 : ℝ) * (2 * ∑ U ∈ S_slice, ∑ U' ∈ S_slice.erase U,
      b U * b U' * tupleMonomial U x * tupleMonomial U' x) =
      ∑ U ∈ S_slice, ∑ U' ∈ S_slice.erase U,
        b U * b U' * tupleMonomial U x * tupleMonomial U' x by ring]
  rw [sq, xorPoly_def, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  rw [← Finset.add_sum_erase S_slice
    (fun U' ↦ b U * tupleMonomial U x * (b U' * tupleMonomial U' x)) hU]
  congr 1
  · calc b U * tupleMonomial U x * (b U * tupleMonomial U x)
        = b U ^ 2 * (tupleMonomial U x * tupleMonomial U x) := by ring
      _ = b U ^ 2 := by rw [tupleMonomial_mul_self, mul_one]
  · refine Finset.sum_congr rfl fun U' _ ↦ by ring

private lemma sliceKikuchiBlock_one_nonneg {n k : ℕ} (S_slice : Finset (Fin k → Fin n))
    (i : Fin n) (u v : PairIdx n k) :
    0 ≤ sliceKikuchiBlock S_slice (fun _ ↦ 1) i u v := by
  simp only [sliceKikuchiBlock, Matrix.of_apply]
  split_ifs
  · exact le_rfl
  · refine add_nonneg (mul_nonneg ?_ ?_) (mul_nonneg ?_ ?_) <;>
      · simp only [zeroExtendSigns_def]; split_ifs <;> positivity

private lemma abs_sliceKikuchiBlock_le_one {n k : ℕ} {S_slice : Finset (Fin k → Fin n)}
    {b : (Fin k → Fin n) → ℝ} (hb : ∀ U ∈ S_slice, |b U| ≤ 1) (i : Fin n)
    (u v : PairIdx n k) :
    |sliceKikuchiBlock S_slice b i u v| ≤ sliceKikuchiBlock S_slice (fun _ ↦ 1) i u v := by
  have habs_ze : ∀ U, |zeroExtendSigns S_slice b U| ≤ zeroExtendSigns S_slice (fun _ ↦ 1) U :=
    fun U ↦ by
      by_cases hU : U ∈ S_slice
      · simpa [hU] using hb U hU
      · simp [hU]
  simp only [sliceKikuchiBlock, Matrix.of_apply]
  split_ifs
  · simp
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
      · rw [abs_mul]
        exact mul_le_mul (habs_ze _) (habs_ze _) (abs_nonneg _)
          (by simp only [zeroExtendSigns_def]; split_ifs <;> positivity)

private lemma sum_sliceKikuchiBlock_one {n k : ℕ} [NeZero k] (hk : Odd k)
    (S_slice : Finset (Fin k → Fin n)) (i : Fin n)
    (hslice : ∀ U ∈ S_slice, lastCoord U = i) :
    (∑ u : PairIdx n k, ∑ v : PairIdx n k, sliceKikuchiBlock S_slice (fun _ ↦ 1) i u v) =
      2 * (S_slice.card : ℝ) * ((S_slice.card : ℝ) - 1) := by
  have hqf := quadForm_sliceKikuchiBlock hk S_slice i hslice (fun _ ↦ 1) (fun _ ↦ false)
  simp only [tensorVec_def, tupleMonomial_false, matrixQuadForm_def, one_mul, mul_one] at hqf
  rw [hqf]
  by_cases hne : S_slice.Nonempty
  · have h1 : 1 ≤ S_slice.card := Finset.one_le_card.mpr hne
    have hinner : ∀ U ∈ S_slice, (∑ _U' ∈ S_slice.erase U, (1 : ℝ)) = (S_slice.card : ℝ) - 1 :=
      fun U hU ↦ by
        simp [Finset.card_erase_of_mem hU, Nat.cast_sub h1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-! ### 3. Random Kikuchi Matrix and $\delta$-Spectral Certificates -/

/-- Random Kikuchi matrix $A(\psi)$ on `PairIdx n k` with entries
$\sum_{i \in [n]} (b_{S_1 T_1 i}\,b_{S_2 T_2 i} + b_{T_1 S_1 i}\,b_{T_2 S_2 i})$ for
$(S_1, T_1) \ne (S_2, T_2)$ and $0$ when $S_1 = S_2 \wedge T_1 = T_2$. -/
def kikuchiMatrix {n k : ℕ} (H : Finset (Fin k → Fin n)) (b : (Fin k → Fin n) → ℝ) :
    Matrix (PairIdx n k) (PairIdx n k) ℝ :=
  Matrix.of fun u v ↦
    if u.1 = u.2 ∧ v.1 = v.2 then 0
    else
      ∑ i : Fin n,
        (zeroExtendSigns H b (joinOddTuple u.1 v.1 i) *
           zeroExtendSigns H b (joinOddTuple u.2 v.2 i) +
         zeroExtendSigns H b (joinOddTuple v.1 u.1 i) *
           zeroExtendSigns H b (joinOddTuple v.2 u.2 i))

/-- Definitional unfolding of `kikuchiMatrix`. -/
lemma kikuchiMatrix_def {n k : ℕ} (H : Finset (Fin k → Fin n)) (b : (Fin k → Fin n) → ℝ) :
    kikuchiMatrix H b = Matrix.of fun u v ↦
      if u.1 = u.2 ∧ v.1 = v.2 then 0
      else
        ∑ i : Fin n,
          (zeroExtendSigns H b (joinOddTuple u.1 v.1 i) *
             zeroExtendSigns H b (joinOddTuple u.2 v.2 i) +
           zeroExtendSigns H b (joinOddTuple v.1 u.1 i) *
             zeroExtendSigns H b (joinOddTuple v.2 u.2 i)) := by unfold kikuchiMatrix; rfl

@[simp, grind =]
lemma kikuchiMatrix_apply {n k : ℕ} (H : Finset (Fin k → Fin n)) (b : (Fin k → Fin n) → ℝ)
    (u v : PairIdx n k) :
    kikuchiMatrix H b u v =
      if u.1 = u.2 ∧ v.1 = v.2 then 0
      else
        ∑ i : Fin n,
          (zeroExtendSigns H b (joinOddTuple u.1 v.1 i) *
             zeroExtendSigns H b (joinOddTuple u.2 v.2 i) +
           zeroExtendSigns H b (joinOddTuple v.1 u.1 i) *
             zeroExtendSigns H b (joinOddTuple v.2 u.2 i)) := by unfold kikuchiMatrix; rfl

@[simp, grind =]
lemma kikuchiMatrix_zeroExtendSigns {n k : ℕ} (H : Finset (Fin k → Fin n))
    (b : (Fin k → Fin n) → ℝ) :
    kikuchiMatrix H (zeroExtendSigns H b) = kikuchiMatrix H b := by
  have hze : zeroExtendSigns H (zeroExtendSigns H b) = zeroExtendSigns H b := by
    ext U; by_cases hU : U ∈ H <;> simp [hU]
  simp [kikuchiMatrix_def, hze]

/-- Symmetry of `kikuchiMatrix H b`. -/
theorem kikuchiMatrix_isSymm {n k : ℕ} (H : Finset (Fin k → Fin n))
    (b : (Fin k → Fin n) → ℝ) :
    (kikuchiMatrix H b).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, kikuchiMatrix_apply]
  by_cases h : u.1 = u.2 ∧ v.1 = v.2
  · simp [h.1, h.2]
  · have h' : ¬ (v.1 = v.2 ∧ u.1 = u.2) := fun hv ↦ h hv.symm
    simp only [h, h', ↓reduceIte]
    exact Finset.sum_congr rfl fun i _ ↦ add_comm _ _

/-- Integer entries of `kikuchiMatrix H b` when $b_U \in \{1, -1\}$ on $\mathcal{H}$. -/
theorem exists_int_kikuchiMatrix_apply {n k : ℕ} {H : Finset (Fin k → Fin n)}
    {b : (Fin k → Fin n) → ℝ} (hb : ∀ U ∈ H, b U = 1 ∨ b U = -1) (u v : PairIdx n k) :
    ∃ z : ℤ, kikuchiMatrix H b u v = (z : ℝ) := by
  simp only [kikuchiMatrix_apply]
  split_ifs
  · exact ⟨0, by simp⟩
  · refine exists_int_sum Finset.univ fun i _ ↦ ?_
    obtain ⟨z₁, hz₁⟩ := exists_int_zeroExtendSigns hb (joinOddTuple u.1 v.1 i)
    obtain ⟨z₂, hz₂⟩ := exists_int_zeroExtendSigns hb (joinOddTuple u.2 v.2 i)
    obtain ⟨z₃, hz₃⟩ := exists_int_zeroExtendSigns hb (joinOddTuple v.1 u.1 i)
    obtain ⟨z₄, hz₄⟩ := exists_int_zeroExtendSigns hb (joinOddTuple v.2 u.2 i)
    exact ⟨z₁ * z₂ + z₃ * z₄, by rw [hz₁, hz₂, hz₃, hz₄]; push_cast; rfl⟩

private lemma kikuchiMatrix_eq_sum_sliceKikuchiBlock {n k : ℕ} [NeZero k] (hk : Odd k)
    (H : Finset (Fin k → Fin n)) (b : (Fin k → Fin n) → ℝ) :
    kikuchiMatrix H b = ∑ i : Fin n, sliceKikuchiBlock (lastCoordSlice H i) b i := by
  have hze : ∀ (S T : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
      zeroExtendSigns (lastCoordSlice H i) b (joinOddTuple S T i) =
        zeroExtendSigns H b (joinOddTuple S T i) := fun S T i ↦ by
    simp [zeroExtendSigns_def, mem_lastCoordSlice_iff, lastCoord_joinOddTuple hk]
  ext u v
  simp only [kikuchiMatrix_apply, Matrix.sum_apply, sliceKikuchiBlock, Matrix.of_apply]
  by_cases h : u.1 = u.2 ∧ v.1 = v.2
  · simp [h]
  · simp [h, hze]

/-- Quadratic form identity for `kikuchiMatrix H b`:
$(x^{\odot (k-1)})^\top A(\psi)\,x^{\odot (k-1)} =
2 \sum_i \sum_{U \ne U' \in \mathcal{H}_i} b_U\,b_{U'}\,x^U\,x^{U'}$. -/
theorem quadForm_kikuchiMatrix {n k : ℕ} [NeZero k] (hk : Odd k)
    (H : Finset (Fin k → Fin n)) (b : (Fin k → Fin n) → ℝ) (x : Ω[Fin n]) :
    matrixQuadForm (kikuchiMatrix H b) (fun u ↦ tensorVec x (pairIdxEquivTuple hk u)) =
      2 * ∑ i : Fin n, ∑ U ∈ lastCoordSlice H i, ∑ U' ∈ (lastCoordSlice H i).erase U,
        b U * b U' * tupleMonomial U x * tupleMonomial U' x := by
  rw [kikuchiMatrix_eq_sum_sliceKikuchiBlock hk H b, matrixQuadForm_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    quadForm_sliceKikuchiBlock hk (lastCoordSlice H i) i
      (fun U hU ↦ (mem_lastCoordSlice_iff.mp hU).2) b x

/-- Reindexed quadratic form identity for `kikuchiMatrix H b` directly on `tensorVec x`. -/
theorem quadForm_reindex_kikuchiMatrix {n k : ℕ} [NeZero k] (hk : Odd k)
    (H : Finset (Fin k → Fin n)) (b : (Fin k → Fin n) → ℝ) (x : Ω[Fin n]) :
    matrixQuadForm (Matrix.reindex (pairIdxEquivTuple hk) (pairIdxEquivTuple hk)
      (kikuchiMatrix H b)) (tensorVec x) =
      2 * ∑ i : Fin n, ∑ U ∈ lastCoordSlice H i, ∑ U' ∈ (lastCoordSlice H i).erase U,
        b U * b U' * tupleMonomial U x * tupleMonomial U' x := by
  rw [matrixQuadForm_reindex, Function.comp_def, quadForm_kikuchiMatrix hk H b x]

/-- Slice sum-of-squares expansion:
$\sum_i \psi_i(x)^2 = \sum_{U \in \mathcal{H}} b_U^2 +
\frac{1}{2} (x^{\odot (k-1)})^\top A(\psi)\,x^{\odot (k-1)}$. -/
theorem sum_xorPoly_lastCoordSlice_sq {n k : ℕ} [NeZero k] (hk : Odd k)
    (H : Finset (Fin k → Fin n)) (b : (Fin k → Fin n) → ℝ) (x : Ω[Fin n]) :
    (∑ i : Fin n, xorPoly (lastCoordSlice H i) b x ^ 2) =
      (∑ U ∈ H, b U ^ 2) +
        (1 / 2) * matrixQuadForm (kikuchiMatrix H b)
          (fun u ↦ tensorVec x (pairIdxEquivTuple hk u)) := by
  have hslice : ∀ i : Fin n,
      xorPoly (lastCoordSlice H i) b x ^ 2 =
        (∑ U ∈ lastCoordSlice H i, b U ^ 2) +
          (1 / 2) * matrixQuadForm (sliceKikuchiBlock (lastCoordSlice H i) b i)
            (fun u ↦ tensorVec x (pairIdxEquivTuple hk u)) := fun i ↦
    xorPoly_sq_eq_sum_sq_add_quadForm_slice hk (lastCoordSlice H i) i
      (fun U hU ↦ (mem_lastCoordSlice_iff.mp hU).2) b x
  simp_rw [hslice, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · rw [← Finset.sum_biUnion (fun i _ j _ hij ↦
      pairwiseDisjoint_lastCoordSlice H (Set.mem_univ i) (Set.mem_univ j) hij),
      biUnion_lastCoordSlice]
  · rw [kikuchiMatrix_eq_sum_sliceKikuchiBlock hk H b, matrixQuadForm_sum]

/-- Entrywise $\ell_1$ norm bound on `kikuchiMatrix H b` when $|b_U| \le 1$ on $\mathcal{H}$:
$\sum_{u, v} |A(\psi)_{u, v}| \le 2 \sum_{i \in [n]} |\mathcal{H}_i|(|\mathcal{H}_i| - 1)$. -/
theorem matrixL1Norm_kikuchiMatrix_le {n k : ℕ} [NeZero k] (hk : Odd k)
    {H : Finset (Fin k → Fin n)} {b : (Fin k → Fin n) → ℝ} (hb : ∀ U ∈ H, |b U| ≤ 1) :
    matrixL1Norm (kikuchiMatrix H b) ≤
      2 * ∑ i : Fin n,
        ((lastCoordSlice H i).card : ℝ) * (((lastCoordSlice H i).card : ℝ) - 1) := by
  have hpt : ∀ u v : PairIdx n k,
      |kikuchiMatrix H b u v| ≤
        ∑ i : Fin n, sliceKikuchiBlock (lastCoordSlice H i) (fun _ ↦ 1) i u v := fun u v ↦ by
    rw [kikuchiMatrix_eq_sum_sliceKikuchiBlock hk H b, Matrix.sum_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
      abs_sliceKikuchiBlock_le_one (fun U hU ↦ hb U (lastCoordSlice_subset H i hU)) i u v)
  calc matrixL1Norm (kikuchiMatrix H b)
      ≤ ∑ u : PairIdx n k, ∑ v : PairIdx n k,
          ∑ i : Fin n, sliceKikuchiBlock (lastCoordSlice H i) (fun _ ↦ 1) i u v := by
        rw [matrixL1Norm_def]
        exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpt u v
    _ = ∑ i : Fin n, ∑ u : PairIdx n k, ∑ v : PairIdx n k,
          sliceKikuchiBlock (lastCoordSlice H i) (fun _ ↦ 1) i u v :=
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    _ = 2 * ∑ i : Fin n,
          ((lastCoordSlice H i).card : ℝ) * (((lastCoordSlice H i).card : ℝ) - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sum_sliceKikuchiBlock_one hk (lastCoordSlice H i) i
          (fun U hU ↦ (mem_lastCoordSlice_iff.mp hU).2), mul_assoc]

/-- Predicate stating that `kikuchiMatrix H b` is a $\delta$-spectral certificate:
$\|A(\psi)\| \le n^{-\delta} \min_u \|A(\psi)_u\|_1$. -/
def IsDeltaSpectralCertificate {n k : ℕ} (H : Finset (Fin k → Fin n))
    (b : (Fin k → Fin n) → ℝ) (δ : ℝ) : Prop :=
  ‖kikuchiMatrix H b‖ ≤ (n : ℝ) ^ (-δ) * minRowL1Norm (kikuchiMatrix H b)

/-- Definitional unfolding of `IsDeltaSpectralCertificate`. -/
lemma isDeltaSpectralCertificate_def {n k : ℕ} (H : Finset (Fin k → Fin n))
    (b : (Fin k → Fin n) → ℝ) (δ : ℝ) :
    IsDeltaSpectralCertificate H b δ ↔
      ‖kikuchiMatrix H b‖ ≤ (n : ℝ) ^ (-δ) * minRowL1Norm (kikuchiMatrix H b) := Iff.rfl

/-- Every $\delta$-spectral certificate satisfies $\rho(D(\psi)^{-1} A(\psi)) \le n^{-\delta}$. -/
theorem IsDeltaSpectralCertificate.realMatrixSpectralRadius_le {n k : ℕ}
    {H : Finset (Fin k → Fin n)} {b : (Fin k → Fin n) → ℝ} {δ : ℝ}
    (hcert : IsDeltaSpectralCertificate H b δ) :
    realMatrixSpectralRadius (normWalkMatrix (kikuchiMatrix H b)) ≤ (n : ℝ) ^ (-δ) :=
  realMatrixSpectralRadius_normWalkMatrix_le_of_minRowL1Norm (kikuchiMatrix H b)
    (Real.rpow_nonneg (Nat.cast_nonneg n) (-δ)) hcert

/-! ### 4. Regular Partitions and $(\gamma, \delta)$-Spectral Certificates -/

/-- Regular partition $P = \bigsqcup_{i \in [n]} \bigsqcup_{j \in [p_i]} \mathcal{H}_i^{(j)}$ of
the last-coordinate slices $\mathcal{H}_i$ into at most $2n$ total parts, each of cardinality at
most $|\mathcal{H}| / n$. -/
structure RegularPartition {n k : ℕ} [NeZero k] (H : Finset (Fin k → Fin n)) where
  /-- Number of parts $p_i$ in the partition of slice $\mathcal{H}_i$. -/
  numParts : Fin n → ℕ
  /-- The $j$-th part $\mathcal{H}_i^{(j)}$ of slice $\mathcal{H}_i$. -/
  part : ∀ i : Fin n, Fin (numParts i) → Finset (Fin k → Fin n)
  /-- Parts within each slice $\mathcal{H}_i$ are pairwise disjoint. -/
  pairwiseDisjoint : ∀ i : Fin n,
    (Set.univ : Set (Fin (numParts i))).PairwiseDisjoint (part i)
  /-- Parts within each slice $\mathcal{H}_i$ cover $\mathcal{H}_i$. -/
  biUnion_eq : ∀ i : Fin n, Finset.univ.biUnion (part i) = lastCoordSlice H i
  /-- Total number of parts across all $i \in [n]$ is at most $2n$. -/
  sum_numParts_le : (∑ i : Fin n, numParts i) ≤ 2 * n
  /-- Every part has cardinality at most $|\mathcal{H}| / n$. -/
  card_part_le : ∀ (i : Fin n) (j : Fin (numParts i)),
    ((part i j).card : ℝ) ≤ (H.card : ℝ) / (n : ℝ)

/-- Every part `P.part i j` is contained in `lastCoordSlice H i`. -/
lemma RegularPartition.part_subset_lastCoordSlice {n k : ℕ} [NeZero k]
    {H : Finset (Fin k → Fin n)} (P : RegularPartition H) (i : Fin n)
    (j : Fin (P.numParts i)) :
    P.part i j ⊆ lastCoordSlice H i := by
  rw [← P.biUnion_eq i]
  exact Finset.subset_biUnion_of_mem (P.part i) (Finset.mem_univ j)

/-- Every part `P.part i j` is contained in $\mathcal{H}$. -/
lemma RegularPartition.part_subset {n k : ℕ} [NeZero k] {H : Finset (Fin k → Fin n)}
    (P : RegularPartition H) (i : Fin n) (j : Fin (P.numParts i)) :
    P.part i j ⊆ H :=
  (P.part_subset_lastCoordSlice i j).trans (lastCoordSlice_subset H i)

/-- Every clause in `P.part i j` has last coordinate $i$. -/
lemma RegularPartition.lastCoord_eq_of_mem_part {n k : ℕ} [NeZero k]
    {H : Finset (Fin k → Fin n)} (P : RegularPartition H) {i : Fin n}
    {j : Fin (P.numParts i)} {U : Fin k → Fin n} (hU : U ∈ P.part i j) :
    lastCoord U = i :=
  (mem_lastCoordSlice_iff.mp (P.part_subset_lastCoordSlice i j hU)).2

/-- Sum of part cardinalities within slice $i$ equals $|\mathcal{H}_i|$. -/
lemma RegularPartition.sum_card_parts {n k : ℕ} [NeZero k] {H : Finset (Fin k → Fin n)}
    (P : RegularPartition H) (i : Fin n) :
    (∑ j : Fin (P.numParts i), (P.part i j).card) = (lastCoordSlice H i).card := by
  rw [← Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦
    P.pairwiseDisjoint i (Set.mem_univ j₁) (Set.mem_univ j₂) hne), P.biUnion_eq i]

/-- Total sum of partwise XOR polynomials equals `xorPoly H b x`. -/
lemma RegularPartition.sum_sum_xorPoly_parts {n k : ℕ} [NeZero k] {H : Finset (Fin k → Fin n)}
    (P : RegularPartition H) (b : (Fin k → Fin n) → ℝ) (x : Ω[Fin n]) :
    (∑ i : Fin n, ∑ j : Fin (P.numParts i), xorPoly (P.part i j) b x) = xorPoly H b x := by
  have hi : ∀ i : Fin n,
      (∑ j : Fin (P.numParts i), xorPoly (P.part i j) b x) =
        xorPoly (lastCoordSlice H i) b x := fun i ↦ by
    rw [← xorPoly_biUnion Finset.univ (P.part i)
      (fun j₁ _ j₂ _ hne ↦ P.pairwiseDisjoint i (Set.mem_univ j₁) (Set.mem_univ j₂) hne),
      P.biUnion_eq i]
  simp_rw [hi, sum_xorPoly_lastCoordSlice]

/-- Canonical empty `RegularPartition` on $\emptyset$. -/
def regularPartitionEmpty (n k : ℕ) [NeZero k] :
    RegularPartition (∅ : Finset (Fin k → Fin n)) where
  numParts _ := 0
  part _ j := Fin.elim0 j
  pairwiseDisjoint _ j := Fin.elim0 j
  biUnion_eq _ := by simp [lastCoordSlice_def]
  sum_numParts_le := by simp
  card_part_le _ j := Fin.elim0 j

/-- Existence of a `RegularPartition` of $\mathcal{H}$ whenever $n > 0$ and either
$\mathcal{H} = \emptyset$ or $n \le |\mathcal{H}|$. -/
theorem exists_regularPartition {n k : ℕ} [NeZero k] (hn : 0 < n)
    (H : Finset (Fin k → Fin n)) (hH : H = ∅ ∨ n ≤ H.card) :
    Nonempty (RegularPartition H) := by
  rcases hH with rfl | hle
  · exact ⟨regularPartitionEmpty n k⟩
  · classical
    let q : ℕ := H.card / n
    have hq_pos : 0 < q := Nat.div_pos hle hn
    let p : Fin n → ℕ := fun i ↦ ((lastCoordSlice H i).card + q - 1) / q
    let eqv : ∀ i : Fin n, ↥(lastCoordSlice H i) ≃ Fin (lastCoordSlice H i).card :=
      fun i ↦ (Fintype.equivFin ↥(lastCoordSlice H i)).trans
        (finCongr (Fintype.card_coe (lastCoordSlice H i)))
    let chunk : ∀ i : Fin n, Fin (p i) → Finset (Fin k → Fin n) := fun i j ↦
      ((lastCoordSlice H i).attach.filter fun u ↦ (eqv i u).1 / q = j.1).map
        ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨{
      numParts := p
      part := chunk
      pairwiseDisjoint := fun i j₁ _ j₂ _ hne ↦ by
        refine Finset.disjoint_left.mpr fun U h₁ h₂ ↦ hne ?_
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp h₁
        obtain ⟨u₂, hu₂, heq⟩ := Finset.mem_map.mp h₂
        have hu_eq : u₁ = u₂ := Subtype.ext heq.symm
        subst hu_eq
        exact Fin.ext ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
      biUnion_eq := fun i ↦ by
        ext U
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, chunk, Finset.mem_map,
          Finset.mem_filter, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨_, ⟨u, _, rfl⟩⟩; exact u.2
        · intro hU
          let u : ↥(lastCoordSlice H i) := ⟨U, hU⟩
          have hr_lt : (eqv i u).1 < (lastCoordSlice H i).card := (eqv i u).2
          have hdiv_lt : (eqv i u).1 / q < p i := by
            rw [Nat.div_lt_iff_lt_mul hq_pos]
            let a := (lastCoordSlice H i).card + q - 1
            have ha : a = (lastCoordSlice H i).card + (q - 1) := by omega
            have hdm : p i * q + a % q = a := by
              simpa [p, a, Nat.mul_comm] using Nat.div_add_mod a q
            have hmod : a % q < q := Nat.mod_lt a hq_pos
            omega
          exact ⟨⟨(eqv i u).1 / q, hdiv_lt⟩, ⟨u, ⟨Finset.mem_attach _ u, rfl⟩, rfl⟩⟩
      sum_numParts_le := by
        have hpi_mul : ∀ i : Fin n, p i * q ≤ (lastCoordSlice H i).card + (q - 1) := fun i ↦ by
          have h1 : p i * q ≤ (lastCoordSlice H i).card + q - 1 :=
            Nat.div_mul_le_self ((lastCoordSlice H i).card + q - 1) q
          omega
        have hsum_mul : (∑ i : Fin n, p i) * q ≤ H.card + n * (q - 1) := by
          calc (∑ i : Fin n, p i) * q
              = ∑ i : Fin n, p i * q := Finset.sum_mul _ _ q
            _ ≤ ∑ i : Fin n, ((lastCoordSlice H i).card + (q - 1)) :=
                Finset.sum_le_sum fun i _ ↦ hpi_mul i
            _ = H.card + n * (q - 1) := by
                rw [Finset.sum_add_distrib, sum_card_lastCoordSlice, Finset.sum_const,
                  Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hH_div : n * q + H.card % n = H.card := Nat.div_add_mod H.card n
        have hH_mod : H.card % n < n := Nat.mod_lt H.card hn
        have hnq : n * q + n + n * (q - 1) = (2 * n) * q := by
          calc n * q + n + n * (q - 1) = n * q + (n * 1 + n * (q - 1)) := by ring
            _ = n * q + n * (1 + (q - 1)) := by rw [← Nat.mul_add]
            _ = n * q + n * q := by congr 2; omega
            _ = (2 * n) * q := by ring
        have hlt_mul : (∑ i : Fin n, p i) * q < (2 * n) * q := by linarith
        exact Nat.le_of_lt ((Nat.mul_lt_mul_right hq_pos).mp hlt_mul)
      card_part_le := fun i j ↦ by
        have hcard_q : (chunk i j).card ≤ q := by
          rw [Finset.card_map]
          let fmod : ↥(lastCoordSlice H i) → Fin q :=
            fun u ↦ ⟨(eqv i u).1 % q, Nat.mod_lt _ hq_pos⟩
          have hinj : Set.InjOn fmod
              ((lastCoordSlice H i).attach.filter fun u ↦ (eqv i u).1 / q = j.1 : Set _) := by
            intro u₁ hu₁ u₂ hu₂ hfeq
            have hd₁ : (eqv i u₁).1 / q = j.1 := (Finset.mem_filter.mp hu₁).2
            have hd₂ : (eqv i u₂).1 / q = j.1 := (Finset.mem_filter.mp hu₂).2
            have hm_eq : (eqv i u₁).1 % q = (eqv i u₂).1 % q := congrArg Fin.val hfeq
            have hval_eq : (eqv i u₁).1 = (eqv i u₂).1 := by
              rw [← Nat.div_add_mod (eqv i u₁).1 q, ← Nat.div_add_mod (eqv i u₂).1 q,
                hd₁, hd₂, hm_eq]
            exact (eqv i).injective (Fin.ext hval_eq)
          calc ((lastCoordSlice H i).attach.filter fun u ↦ (eqv i u).1 / q = j.1).card
              ≤ (Finset.univ : Finset (Fin q)).card :=
                Finset.card_le_card_of_injOn fmod (fun _ _ ↦ Finset.mem_univ _) hinj
            _ = q := Fintype.card_fin q
        exact (Nat.cast_le.mpr hcard_q).trans (Nat.cast_div_le (m := H.card) (n := n)) }⟩

/-- Partitioned Kikuchi matrix $A'_P(\psi)$ associated with a regular partition $P$. -/
def partKikuchiMatrix {n k : ℕ} [NeZero k] (H : Finset (Fin k → Fin n))
    (P : RegularPartition H) (b : (Fin k → Fin n) → ℝ) :
    Matrix (PairIdx n k) (PairIdx n k) ℝ :=
  Matrix.of fun u v ↦
    if u.1 = u.2 ∧ v.1 = v.2 then 0
    else
      ∑ i : Fin n, ∑ j : Fin (P.numParts i),
        (zeroExtendSigns (P.part i j) b (joinOddTuple u.1 v.1 i) *
           zeroExtendSigns (P.part i j) b (joinOddTuple u.2 v.2 i) +
         zeroExtendSigns (P.part i j) b (joinOddTuple v.1 u.1 i) *
           zeroExtendSigns (P.part i j) b (joinOddTuple v.2 u.2 i))

@[simp, grind =]
lemma partKikuchiMatrix_apply {n k : ℕ} [NeZero k] (H : Finset (Fin k → Fin n))
    (P : RegularPartition H) (b : (Fin k → Fin n) → ℝ) (u v : PairIdx n k) :
    partKikuchiMatrix H P b u v =
      if u.1 = u.2 ∧ v.1 = v.2 then 0
      else
        ∑ i : Fin n, ∑ j : Fin (P.numParts i),
          (zeroExtendSigns (P.part i j) b (joinOddTuple u.1 v.1 i) *
             zeroExtendSigns (P.part i j) b (joinOddTuple u.2 v.2 i) +
           zeroExtendSigns (P.part i j) b (joinOddTuple v.1 u.1 i) *
             zeroExtendSigns (P.part i j) b (joinOddTuple v.2 u.2 i)) := by
  unfold partKikuchiMatrix; rfl

@[simp, grind =]
lemma partKikuchiMatrix_zeroExtendSigns {n k : ℕ} [NeZero k] (H : Finset (Fin k → Fin n))
    (P : RegularPartition H) (b : (Fin k → Fin n) → ℝ) :
    partKikuchiMatrix H P (zeroExtendSigns H b) = partKikuchiMatrix H P b := by
  have hze : ∀ i j, zeroExtendSigns (P.part i j) (zeroExtendSigns H b) =
      zeroExtendSigns (P.part i j) b := fun i j ↦ by
    ext U
    by_cases hU : U ∈ P.part i j
    · simp [hU, P.part_subset i j hU]
    · simp [hU]
  ext u v; simp [partKikuchiMatrix_apply, hze]

@[simp, grind =]
lemma partKikuchiMatrix_allOnes_eq {n k : ℕ} [NeZero k] (H : Finset (Fin k → Fin n))
    (P : RegularPartition H) :
    partKikuchiMatrix H P (allOnesSigns H) = partKikuchiMatrix H P (fun _ ↦ 1) := by
  have hall : allOnesSigns H = zeroExtendSigns H (fun _ ↦ 1) :=
    funext fun U ↦ by rw [allOnesSigns_apply, zeroExtendSigns_def]
  rw [hall, partKikuchiMatrix_zeroExtendSigns]

private lemma partKikuchiMatrix_eq_sum_sliceKikuchiBlock {n k : ℕ} [NeZero k]
    (H : Finset (Fin k → Fin n)) (P : RegularPartition H) (b : (Fin k → Fin n) → ℝ) :
    partKikuchiMatrix H P b =
      ∑ i : Fin n, ∑ j : Fin (P.numParts i), sliceKikuchiBlock (P.part i j) b i := by
  ext u v
  simp only [partKikuchiMatrix_apply, Matrix.sum_apply, sliceKikuchiBlock, Matrix.of_apply]
  by_cases h : u.1 = u.2 ∧ v.1 = v.2 <;> simp [h]

/-- Symmetry of `partKikuchiMatrix H P b`. -/
theorem partKikuchiMatrix_isSymm {n k : ℕ} [NeZero k] (H : Finset (Fin k → Fin n))
    (P : RegularPartition H) (b : (Fin k → Fin n) → ℝ) :
    (partKikuchiMatrix H P b).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, partKikuchiMatrix_apply]
  by_cases h : u.1 = u.2 ∧ v.1 = v.2
  · simp [h.1, h.2]
  · have h' : ¬ (v.1 = v.2 ∧ u.1 = u.2) := fun hv ↦ h hv.symm
    simp only [h, h', ↓reduceIte]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ add_comm _ _

/-- Integer entries of `partKikuchiMatrix H P b` when $b_U \in \{1, -1\}$ on $\mathcal{H}$. -/
theorem exists_int_partKikuchiMatrix_apply {n k : ℕ} [NeZero k]
    {H : Finset (Fin k → Fin n)} (P : RegularPartition H) {b : (Fin k → Fin n) → ℝ}
    (hb : ∀ U ∈ H, b U = 1 ∨ b U = -1) (u v : PairIdx n k) :
    ∃ z : ℤ, partKikuchiMatrix H P b u v = (z : ℝ) := by
  simp only [partKikuchiMatrix_apply]
  split_ifs
  · exact ⟨0, by simp⟩
  · refine exists_int_sum Finset.univ fun i _ ↦ exists_int_sum Finset.univ fun j _ ↦ ?_
    have hbij : ∀ U ∈ P.part i j, b U = 1 ∨ b U = -1 := fun U hU ↦ hb U (P.part_subset i j hU)
    obtain ⟨z₁, hz₁⟩ := exists_int_zeroExtendSigns hbij (joinOddTuple u.1 v.1 i)
    obtain ⟨z₂, hz₂⟩ := exists_int_zeroExtendSigns hbij (joinOddTuple u.2 v.2 i)
    obtain ⟨z₃, hz₃⟩ := exists_int_zeroExtendSigns hbij (joinOddTuple v.1 u.1 i)
    obtain ⟨z₄, hz₄⟩ := exists_int_zeroExtendSigns hbij (joinOddTuple v.2 u.2 i)
    exact ⟨z₁ * z₂ + z₃ * z₄, by rw [hz₁, hz₂, hz₃, hz₄]; push_cast; rfl⟩

/-- Integer entries of any zero-padded submatrix of `partKikuchiMatrix H P b` for $\pm 1$ signs. -/
theorem exists_int_zeroPadSubmatrix_partKikuchiMatrix_apply {n k : ℕ} [NeZero k]
    {H : Finset (Fin k → Fin n)} (P : RegularPartition H) {b : (Fin k → Fin n) → ℝ}
    (hb : ∀ U ∈ H, b U = 1 ∨ b U = -1) (keep : Finset (PairIdx n k)) (u v : PairIdx n k) :
    ∃ z : ℤ, zeroPadSubmatrix keep (partKikuchiMatrix H P b) u v = (z : ℝ) := by
  simp only [zeroPadSubmatrix_apply]
  split_ifs
  · exact exists_int_partKikuchiMatrix_apply P hb u v
  · exact ⟨0, by simp⟩

/-- Quadratic form identity for `partKikuchiMatrix H P b`:
$(x^{\odot (k-1)})^\top A'_P(\psi)\,x^{\odot (k-1)} =
2 \sum_i \sum_{j \in [p_i]} \sum_{U \ne U' \in \mathcal{H}_i^{(j)}} b_U\,b_{U'}\,x^U\,x^{U'}$. -/
theorem quadForm_partKikuchiMatrix {n k : ℕ} [NeZero k] (hk : Odd k)
    (H : Finset (Fin k → Fin n)) (P : RegularPartition H) (b : (Fin k → Fin n) → ℝ)
    (x : Ω[Fin n]) :
    matrixQuadForm (partKikuchiMatrix H P b) (fun u ↦ tensorVec x (pairIdxEquivTuple hk u)) =
      2 * ∑ i : Fin n, ∑ j : Fin (P.numParts i), ∑ U ∈ P.part i j,
        ∑ U' ∈ (P.part i j).erase U, b U * b U' * tupleMonomial U x * tupleMonomial U' x := by
  rw [partKikuchiMatrix_eq_sum_sliceKikuchiBlock, matrixQuadForm_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [matrixQuadForm_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    quadForm_sliceKikuchiBlock hk (P.part i j) i (fun _ hU ↦ P.lastCoord_eq_of_mem_part hU) b x

/-- Reindexed quadratic form identity for `partKikuchiMatrix H P b` directly on `tensorVec x`. -/
theorem quadForm_reindex_partKikuchiMatrix {n k : ℕ} [NeZero k] (hk : Odd k)
    (H : Finset (Fin k → Fin n)) (P : RegularPartition H) (b : (Fin k → Fin n) → ℝ)
    (x : Ω[Fin n]) :
    matrixQuadForm (Matrix.reindex (pairIdxEquivTuple hk) (pairIdxEquivTuple hk)
      (partKikuchiMatrix H P b)) (tensorVec x) =
      2 * ∑ i : Fin n, ∑ j : Fin (P.numParts i), ∑ U ∈ P.part i j,
        ∑ U' ∈ (P.part i j).erase U, b U * b U' * tupleMonomial U x * tupleMonomial U' x := by
  rw [matrixQuadForm_reindex, Function.comp_def, quadForm_partKikuchiMatrix hk H P b x]

/-- Partwise sum-of-squares expansion:
$\sum_i \sum_{j \in [p_i]} \psi_{i,j}(x)^2 = \sum_{U \in \mathcal{H}} b_U^2 +
\frac{1}{2} (x^{\odot (k-1)})^\top A'_P(\psi)\,x^{\odot (k-1)}$. -/
theorem sum_xorPoly_parts_sq {n k : ℕ} [NeZero k] (hk : Odd k)
    (H : Finset (Fin k → Fin n)) (P : RegularPartition H) (b : (Fin k → Fin n) → ℝ)
    (x : Ω[Fin n]) :
    (∑ i : Fin n, ∑ j : Fin (P.numParts i), xorPoly (P.part i j) b x ^ 2) =
      (∑ U ∈ H, b U ^ 2) +
        (1 / 2) * matrixQuadForm (partKikuchiMatrix H P b)
          (fun u ↦ tensorVec x (pairIdxEquivTuple hk u)) := by
  have hpart : ∀ (i : Fin n) (j : Fin (P.numParts i)),
      xorPoly (P.part i j) b x ^ 2 =
        (∑ U ∈ P.part i j, b U ^ 2) +
          (1 / 2) * matrixQuadForm (sliceKikuchiBlock (P.part i j) b i)
            (fun u ↦ tensorVec x (pairIdxEquivTuple hk u)) := fun i j ↦
    xorPoly_sq_eq_sum_sq_add_quadForm_slice hk (P.part i j) i
      (fun _ hU ↦ P.lastCoord_eq_of_mem_part hU) b x
  simp_rw [hpart, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · have hi : ∀ i : Fin n,
        (∑ j : Fin (P.numParts i), ∑ U ∈ P.part i j, b U ^ 2) =
          ∑ U ∈ lastCoordSlice H i, b U ^ 2 := fun i ↦ by
      rw [← Finset.sum_biUnion (fun j₁ _ j₂ _ hne ↦
        P.pairwiseDisjoint i (Set.mem_univ j₁) (Set.mem_univ j₂) hne), P.biUnion_eq i]
    simp_rw [hi]
    rw [← Finset.sum_biUnion (fun i₁ _ i₂ _ hne ↦
      pairwiseDisjoint_lastCoordSlice H (Set.mem_univ i₁) (Set.mem_univ i₂) hne),
      biUnion_lastCoordSlice]
  · rw [partKikuchiMatrix_eq_sum_sliceKikuchiBlock, matrixQuadForm_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦
      (matrixQuadForm_sum Finset.univ (fun j ↦ sliceKikuchiBlock (P.part i j) b i) _).symm

/-- Entrywise nonnegativity of the all-ones partitioned Kikuchi matrix $A'_P(\psi^{\mathbf{1}})$. -/
theorem partKikuchiMatrix_allOnes_nonneg {n k : ℕ} [NeZero k]
    (H : Finset (Fin k → Fin n)) (P : RegularPartition H) (u v : PairIdx n k) :
    0 ≤ partKikuchiMatrix H P (allOnesSigns H) u v := by
  rw [partKikuchiMatrix_allOnes_eq, partKikuchiMatrix_eq_sum_sliceKikuchiBlock]
  simp only [Matrix.sum_apply]
  exact Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ sliceKikuchiBlock_one_nonneg (P.part i j) i u v

/-- Entrywise domination $|A'_P(\psi)_{u, v}| \le A'_P(\psi^{\mathbf{1}})_{u, v}$ whenever
$|b_U| \le 1$ on $\mathcal{H}$. -/
theorem abs_partKikuchiMatrix_le_allOnes {n k : ℕ} [NeZero k]
    {H : Finset (Fin k → Fin n)} (P : RegularPartition H) {b : (Fin k → Fin n) → ℝ}
    (hb : ∀ U ∈ H, |b U| ≤ 1) (u v : PairIdx n k) :
    |partKikuchiMatrix H P b u v| ≤ partKikuchiMatrix H P (allOnesSigns H) u v := by
  rw [partKikuchiMatrix_allOnes_eq, partKikuchiMatrix_eq_sum_sliceKikuchiBlock,
    partKikuchiMatrix_eq_sum_sliceKikuchiBlock]
  simp only [Matrix.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  exact abs_sliceKikuchiBlock_le_one (fun U hU ↦ hb U (P.part_subset i j hU)) i u v

/-- Exact entrywise $\ell_1$ norm of the all-ones partitioned Kikuchi matrix:
$\sum_{u, v} |A'_P(\psi^{\mathbf{1}})_{u, v}| =
2 \sum_i \sum_{j \in [p_i]} |\mathcal{H}_i^{(j)}|(|\mathcal{H}_i^{(j)}| - 1)$. -/
theorem matrixL1Norm_partKikuchiMatrix_allOnes {n k : ℕ} [NeZero k] (hk : Odd k)
    (H : Finset (Fin k → Fin n)) (P : RegularPartition H) :
    matrixL1Norm (partKikuchiMatrix H P (allOnesSigns H)) =
      2 * ∑ i : Fin n, ∑ j : Fin (P.numParts i),
        ((P.part i j).card : ℝ) * (((P.part i j).card : ℝ) - 1) := by
  have habs : ∀ u v : PairIdx n k,
      |partKikuchiMatrix H P (allOnesSigns H) u v| =
        partKikuchiMatrix H P (fun _ ↦ 1) u v := fun u v ↦ by
    rw [abs_of_nonneg (partKikuchiMatrix_allOnes_nonneg H P u v), partKikuchiMatrix_allOnes_eq]
  simp_rw [matrixL1Norm_def, habs, partKikuchiMatrix_eq_sum_sliceKikuchiBlock, Matrix.sum_apply]
  calc (∑ u : PairIdx n k, ∑ v : PairIdx n k,
        ∑ i : Fin n, ∑ j : Fin (P.numParts i), sliceKikuchiBlock (P.part i j) (fun _ ↦ 1) i u v)
      = ∑ i : Fin n, ∑ j : Fin (P.numParts i),
          ∑ u : PairIdx n k, ∑ v : PairIdx n k,
            sliceKikuchiBlock (P.part i j) (fun _ ↦ 1) i u v := by
        refine ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans ?_
        exact Finset.sum_congr rfl fun i _ ↦
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    _ = 2 * ∑ i : Fin n, ∑ j : Fin (P.numParts i),
          ((P.part i j).card : ℝ) * (((P.part i j).card : ℝ) - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sum_sliceKikuchiBlock_one hk (P.part i j) i (fun _ hU ↦ P.lastCoord_eq_of_mem_part hU),
          mul_assoc]

/-- Entrywise $\ell_1$ norm bound on `partKikuchiMatrix H P b` when $|b_U| \le 1$ on
$\mathcal{H}$. -/
theorem matrixL1Norm_partKikuchiMatrix_le {n k : ℕ} [NeZero k] (hk : Odd k)
    {H : Finset (Fin k → Fin n)} (P : RegularPartition H) {b : (Fin k → Fin n) → ℝ}
    (hb : ∀ U ∈ H, |b U| ≤ 1) :
    matrixL1Norm (partKikuchiMatrix H P b) ≤
      2 * ∑ i : Fin n, ∑ j : Fin (P.numParts i),
        ((P.part i j).card : ℝ) * (((P.part i j).card : ℝ) - 1) := by
  rw [← matrixL1Norm_partKikuchiMatrix_allOnes hk H P, matrixL1Norm_def, matrixL1Norm_def]
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  rw [abs_of_nonneg (partKikuchiMatrix_allOnes_nonneg H P u v)]
  exact abs_partKikuchiMatrix_le_allOnes P hb u v

/-- Predicate stating that the zero-padded principal submatrix $A(\psi)$ of
`partKikuchiMatrix H P b` on `keep` is a $(\gamma, \delta)$-spectral certificate of $\psi$ with
respect to $P$. -/
def IsGammaDeltaSpectralCertificateAt {n k : ℕ} [NeZero k]
    (H : Finset (Fin k → Fin n)) (P : RegularPartition H) (b : (Fin k → Fin n) → ℝ)
    (γ δ : ℝ) (keep : Finset (PairIdx n k)) : Prop :=
  matrixL1Norm (partKikuchiMatrix H P b - zeroPadSubmatrix keep (partKikuchiMatrix H P b)) ≤
    (γ ^ 2 / 2) * ∑ i : Fin n, ∑ j : Fin (P.numParts i),
      ((P.part i j).card : ℝ) * (((P.part i j).card : ℝ) - 1) ∧
  realMatrixSpectralRadius (normWalkMatrix (zeroPadSubmatrix keep (partKikuchiMatrix H P b))) ≤
    (n : ℝ) ^ (-δ / 2)

/-- Definitional unfolding of `IsGammaDeltaSpectralCertificateAt`. -/
lemma isGammaDeltaSpectralCertificateAt_def {n k : ℕ} [NeZero k]
    (H : Finset (Fin k → Fin n)) (P : RegularPartition H) (b : (Fin k → Fin n) → ℝ)
    (γ δ : ℝ) (keep : Finset (PairIdx n k)) :
    IsGammaDeltaSpectralCertificateAt H P b γ δ keep ↔
      matrixL1Norm (partKikuchiMatrix H P b - zeroPadSubmatrix keep (partKikuchiMatrix H P b)) ≤
        (γ ^ 2 / 2) * ∑ i : Fin n, ∑ j : Fin (P.numParts i),
          ((P.part i j).card : ℝ) * (((P.part i j).card : ℝ) - 1) ∧
      realMatrixSpectralRadius (normWalkMatrix (zeroPadSubmatrix keep (partKikuchiMatrix H P b))) ≤
        (n : ℝ) ^ (-δ / 2) := by rfl

/-- Existence of a $(\gamma, \delta)$-spectral certificate of $\psi$ with respect to $P$. -/
def IsGammaDeltaSpectralCertificate {n k : ℕ} [NeZero k]
    (H : Finset (Fin k → Fin n)) (P : RegularPartition H) (b : (Fin k → Fin n) → ℝ)
    (γ δ : ℝ) : Prop :=
  ∃ keep : Finset (PairIdx n k), IsGammaDeltaSpectralCertificateAt H P b γ δ keep

/-- Definitional unfolding of `IsGammaDeltaSpectralCertificate`. -/
lemma isGammaDeltaSpectralCertificate_def {n k : ℕ} [NeZero k]
    (H : Finset (Fin k → Fin n)) (P : RegularPartition H) (b : (Fin k → Fin n) → ℝ)
    (γ δ : ℝ) :
    IsGammaDeltaSpectralCertificate H P b γ δ ↔
      ∃ keep : Finset (PairIdx n k), IsGammaDeltaSpectralCertificateAt H P b γ δ keep := by rfl

/-- Pointwise quadratic-form pruning error bound for a $(\gamma, \delta)$-spectral certificate. -/
theorem IsGammaDeltaSpectralCertificateAt.abs_quadForm_sub_le {n k : ℕ} [NeZero k] (hk : Odd k)
    {H : Finset (Fin k → Fin n)} {P : RegularPartition H} {b : (Fin k → Fin n) → ℝ}
    {γ δ : ℝ} {keep : Finset (PairIdx n k)}
    (hcert : IsGammaDeltaSpectralCertificateAt H P b γ δ keep) (x : Ω[Fin n]) :
    |matrixQuadForm
        (partKikuchiMatrix H P b - zeroPadSubmatrix keep (partKikuchiMatrix H P b))
        (fun u ↦ tensorVec x (pairIdxEquivTuple hk u))| ≤
      (γ ^ 2 / 2) * ∑ i : Fin n, ∑ j : Fin (P.numParts i),
        ((P.part i j).card : ℝ) * (((P.part i j).card : ℝ) - 1) :=
  (abs_matrixQuadForm_le_matrixL1Norm _ fun u ↦ by simp).trans hcert.1

/-! ### 5. Induced $2$-XOR Instances and Induced $(\gamma, \delta)$-Spectral Certificates -/

/-- An $f$-induced $2$-XOR instance $\phi$ of a $k$-XOR clause set $\mathcal{H} \subseteq [n]^k$:
a finite set `vars` of coordinate lists of length at most $k$, a finite set `pairs` of ordered
variable pairs, and a bijection `equiv : pairs ≃ H` such that `p.1 ++ p.2` is a permutation of
`List.ofFn (equiv p)` for every `p ∈ pairs`. -/
structure InducedTwoXOR {n k : ℕ} (H : Finset (Fin k → Fin n)) where
  /-- Variable set $\mathcal{S} \subseteq [n]^{\le k}$ of the induced $2$-XOR instance. -/
  vars : Finset (List (Fin n))
  /-- Every variable list in `vars` has length at most $k$. -/
  vars_length_le : ∀ S ∈ vars, S.length ≤ k
  /-- Ordered pair set $\mathcal{B} \subseteq \mathcal{S} \times \mathcal{S}$. -/
  pairs : Finset (List (Fin n) × List (Fin n))
  /-- Every pair in `pairs` has both components in `vars`. -/
  pairs_mem_vars : ∀ p ∈ pairs, p.1 ∈ vars ∧ p.2 ∈ vars
  /-- Bijection $f : \mathcal{B} \simeq \mathcal{H}$ between variable pairs and clauses. -/
  equiv : ↥pairs ≃ ↥H
  /-- Concatenation $S\,T$ is a list permutation of the clause tuple $f(S, T)$. -/
  perm_ofFn : ∀ p : ↥pairs, (p.1.1 ++ p.1.2).Perm (List.ofFn (equiv p).1)

/-- First variable component of an ordered pair in `φ.pairs`. -/
def InducedTwoXOR.fstVar {n k : ℕ} {H : Finset (Fin k → Fin n)} (φ : InducedTwoXOR H)
    (p : ↥φ.pairs) : ↥φ.vars :=
  ⟨p.1.1, (φ.pairs_mem_vars p.1 p.2).1⟩

/-- Second variable component of an ordered pair in `φ.pairs`. -/
def InducedTwoXOR.sndVar {n k : ℕ} {H : Finset (Fin k → Fin n)} (φ : InducedTwoXOR H)
    (p : ↥φ.pairs) : ↥φ.vars :=
  ⟨p.1.2, (φ.pairs_mem_vars p.1 p.2).2⟩

/-- Cardinality of `φ.pairs` equals $|\mathcal{H}|$. -/
lemma InducedTwoXOR.card_pairs_eq {n k : ℕ} {H : Finset (Fin k → Fin n)} (φ : InducedTwoXOR H) :
    φ.pairs.card = H.card := by
  simpa using Fintype.card_congr φ.equiv

/-- Every variable in `φ.vars` has odd-count parity support of size at most $k$. -/
lemma InducedTwoXOR.card_listParitySet_var_le {n k : ℕ} {H : Finset (Fin k → Fin n)}
    (φ : InducedTwoXOR H) (S : ↥φ.vars) :
    (listParitySet S.1).card ≤ k :=
  (card_listParitySet_le S.1).trans (φ.vars_length_le S.1 S.2)

/-- Value polynomial $\phi(y) := \sum_{(S, T) \in \mathcal{B}} b_{f(S, T)}\,y_S\,y_T$ of an
induced $2$-XOR instance. -/
def inducedPoly {n k : ℕ} {H : Finset (Fin k → Fin n)} (φ : InducedTwoXOR H)
    (b : (Fin k → Fin n) → ℝ) (y : Ω[↥φ.vars]) : ℝ :=
  ∑ p : ↥φ.pairs, b (φ.equiv p).1 * σ (y (φ.fstVar p)) * σ (y (φ.sndVar p))

/-- Definitional unfolding of `inducedPoly`. -/
lemma inducedPoly_def {n k : ℕ} {H : Finset (Fin k → Fin n)} (φ : InducedTwoXOR H)
    (b : (Fin k → Fin n) → ℝ) (y : Ω[↥φ.vars]) :
    inducedPoly φ b y =
      ∑ p : ↥φ.pairs, b (φ.equiv p).1 * σ (y (φ.fstVar p)) * σ (y (φ.sndVar p)) := by
  unfold inducedPoly; rfl

/-- Induced Boolean assignment $y_S(x) := \bigoplus_{i \in S} x_i$ on `↥φ.vars`. -/
def inducedAssign {n k : ℕ} {H : Finset (Fin k → Fin n)} (φ : InducedTwoXOR H)
    (x : Ω[Fin n]) : Ω[↥φ.vars] :=
  fun S ↦ listParityBool S.1 x

@[simp, grind =]
lemma inducedAssign_apply {n k : ℕ} {H : Finset (Fin k → Fin n)} (φ : InducedTwoXOR H)
    (x : Ω[Fin n]) (S : ↥φ.vars) :
    inducedAssign φ x S = listParityBool S.1 x := by unfold inducedAssign; rfl

/-- Pullback identity $\phi(y(x)) = \psi(x)$ relating `inducedPoly` and `xorPoly`. -/
theorem inducedPoly_inducedAssign_eq_xorPoly {n k : ℕ} {H : Finset (Fin k → Fin n)}
    (φ : InducedTwoXOR H) (b : (Fin k → Fin n) → ℝ) (x : Ω[Fin n]) :
    inducedPoly φ b (inducedAssign φ x) = xorPoly H b x := by
  have hterm : ∀ p : ↥φ.pairs,
      b (φ.equiv p).1 * σ (inducedAssign φ x (φ.fstVar p)) *
        σ (inducedAssign φ x (φ.sndVar p)) =
      b (φ.equiv p).1 * tupleMonomial (φ.equiv p).1 x := fun p ↦ by
    rw [mul_assoc, inducedAssign_apply, inducedAssign_apply, signVal_listParityBool,
      signVal_listParityBool, InducedTwoXOR.fstVar, InducedTwoXOR.sndVar, ← listMonomial_append,
      listMonomial_perm (φ.perm_ofFn p), listMonomial_ofFn]
  rw [inducedPoly_def, Fintype.sum_congr _ _ hterm,
    φ.equiv.sum_comp (fun u : ↥H ↦ b u.1 * tupleMonomial u.1 x),
    Finset.univ_eq_attach, Finset.sum_attach H (fun U ↦ b U * tupleMonomial U x), xorPoly_def]

/-- Weighted symmetric adjacency matrix $A'(\phi)$ on `↥φ.vars` with entries
$b_{f(S, T)} \mathbf{1}\{(S, T) \in \mathcal{B}\} +
b_{f(T, S)} \mathbf{1}\{(T, S) \in \mathcal{B}\}$. -/
def inducedAdjMatrix {n k : ℕ} {H : Finset (Fin k → Fin n)} (φ : InducedTwoXOR H)
    (b : (Fin k → Fin n) → ℝ) : Matrix ↥φ.vars ↥φ.vars ℝ :=
  Matrix.of fun S T ↦
    (if h₁ : (S.1, T.1) ∈ φ.pairs then b (φ.equiv ⟨(S.1, T.1), h₁⟩).1 else 0) +
    (if h₂ : (T.1, S.1) ∈ φ.pairs then b (φ.equiv ⟨(T.1, S.1), h₂⟩).1 else 0)

@[simp, grind =]
lemma inducedAdjMatrix_apply {n k : ℕ} {H : Finset (Fin k → Fin n)} (φ : InducedTwoXOR H)
    (b : (Fin k → Fin n) → ℝ) (S T : ↥φ.vars) :
    inducedAdjMatrix φ b S T =
      (if h₁ : (S.1, T.1) ∈ φ.pairs then b (φ.equiv ⟨(S.1, T.1), h₁⟩).1 else 0) +
      (if h₂ : (T.1, S.1) ∈ φ.pairs then b (φ.equiv ⟨(T.1, S.1), h₂⟩).1 else 0) := by
  unfold inducedAdjMatrix; rfl

/-- Symmetry of `inducedAdjMatrix φ b`. -/
theorem inducedAdjMatrix_isSymm {n k : ℕ} {H : Finset (Fin k → Fin n)} (φ : InducedTwoXOR H)
    (b : (Fin k → Fin n) → ℝ) :
    (inducedAdjMatrix φ b).IsSymm := by
  ext S T
  simp only [Matrix.transpose_apply, inducedAdjMatrix_apply]
  exact add_comm _ _

/-- Integer entries of `inducedAdjMatrix φ b` when $b_U \in \{1, -1\}$ on $\mathcal{H}$. -/
theorem exists_int_inducedAdjMatrix_apply {n k : ℕ} {H : Finset (Fin k → Fin n)}
    (φ : InducedTwoXOR H) {b : (Fin k → Fin n) → ℝ}
    (hb : ∀ U ∈ H, b U = 1 ∨ b U = -1) (S T : ↥φ.vars) :
    ∃ z : ℤ, inducedAdjMatrix φ b S T = (z : ℝ) := by
  have hpart : ∀ A B : ↥φ.vars,
      ∃ z : ℤ, (if h : (A.1, B.1) ∈ φ.pairs then b (φ.equiv ⟨(A.1, B.1), h⟩).1 else 0) =
        (z : ℝ) := fun A B ↦ by
    split_ifs with h
    · rcases hb (φ.equiv ⟨(A.1, B.1), h⟩).1 (φ.equiv ⟨(A.1, B.1), h⟩).2 with h1 | hn1
      · exact ⟨1, by simp [h1]⟩
      · exact ⟨-1, by simp [hn1]⟩
    · exact ⟨0, by simp⟩
  obtain ⟨z₁, hz₁⟩ := hpart S T
  obtain ⟨z₂, hz₂⟩ := hpart T S
  exact ⟨z₁ + z₂, by rw [inducedAdjMatrix_apply, hz₁, hz₂, Int.cast_add]⟩

/-- Integer entries of any zero-padded submatrix of `inducedAdjMatrix φ b` for $\pm 1$ signs. -/
theorem exists_int_zeroPadSubmatrix_inducedAdjMatrix_apply {n k : ℕ}
    {H : Finset (Fin k → Fin n)} (φ : InducedTwoXOR H) {b : (Fin k → Fin n) → ℝ}
    (hb : ∀ U ∈ H, b U = 1 ∨ b U = -1) (keep : Finset ↥φ.vars) (S T : ↥φ.vars) :
    ∃ z : ℤ, zeroPadSubmatrix keep (inducedAdjMatrix φ b) S T = (z : ℝ) := by
  simp only [zeroPadSubmatrix_apply]
  split_ifs
  · exact exists_int_inducedAdjMatrix_apply φ hb S T
  · exact ⟨0, by simp⟩

private lemma sum_vars_pairs_indicator {n k : ℕ} {H : Finset (Fin k → Fin n)}
    (φ : InducedTwoXOR H) (g : ↥φ.pairs → ℝ) :
    (∑ S : ↥φ.vars, ∑ T : ↥φ.vars,
      if h : (S.1, T.1) ∈ φ.pairs then g ⟨(S.1, T.1), h⟩ else 0) =
      ∑ p : ↥φ.pairs, g p := by
  let G : List (Fin n) × List (Fin n) → ℝ :=
    fun q ↦ if h : q ∈ φ.pairs then g ⟨q, h⟩ else 0
  have hsub : φ.pairs ⊆ φ.vars ×ˢ φ.vars := fun p hp ↦
    Finset.mem_product.mpr (φ.pairs_mem_vars p hp)
  have hinner : ∀ S : ↥φ.vars,
      (∑ T : ↥φ.vars, if h : (S.1, T.1) ∈ φ.pairs then g ⟨(S.1, T.1), h⟩ else 0) =
      ∑ T ∈ φ.vars, G (S.1, T) := fun S ↦ by
    rw [Finset.univ_eq_attach, ← Finset.sum_attach φ.vars (fun T ↦ G (S.1, T))]
  simp_rw [hinner]
  rw [Finset.univ_eq_attach,
    Finset.sum_attach φ.vars (fun S ↦ ∑ T ∈ φ.vars, G (S, T)),
    ← Finset.sum_product',
    ← Finset.sum_subset hsub (fun q _ hq ↦ by simp [G, hq]),
    ← Finset.sum_attach φ.pairs G, ← Finset.univ_eq_attach]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [G, p.2]

/-- Quadratic form identity $y^\top A'(\phi)\,y = 2\,\phi(y)$ for `inducedAdjMatrix φ b`. -/
theorem quadForm_inducedAdjMatrix {n k : ℕ} {H : Finset (Fin k → Fin n)} (φ : InducedTwoXOR H)
    (b : (Fin k → Fin n) → ℝ) (y : Ω[↥φ.vars]) :
    matrixQuadForm (inducedAdjMatrix φ b) (boolSignVec y) = 2 * inducedPoly φ b y := by
  have hsplit : ∀ S T : ↥φ.vars,
      boolSignVec y S * inducedAdjMatrix φ b S T * boolSignVec y T =
        (if h₁ : (S.1, T.1) ∈ φ.pairs then
           b (φ.equiv ⟨(S.1, T.1), h₁⟩).1 * σ (y S) * σ (y T) else 0) +
        (if h₂ : (T.1, S.1) ∈ φ.pairs then
           b (φ.equiv ⟨(T.1, S.1), h₂⟩).1 * σ (y T) * σ (y S) else 0) := fun S T ↦ by
    rw [inducedAdjMatrix_apply, boolSignVec_apply, boolSignVec_apply, mul_add, add_mul]
    congr 1 <;> (split_ifs <;> ring)
  rw [matrixQuadForm_def]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ S : ↥φ.vars, ∑ T : ↥φ.vars,
      if h₁ : (S.1, T.1) ∈ φ.pairs then
        b (φ.equiv ⟨(S.1, T.1), h₁⟩).1 * σ (y S) * σ (y T) else 0) =
      inducedPoly φ b y := by
    have hpush : ∀ S T : ↥φ.vars,
        (if h₁ : (S.1, T.1) ∈ φ.pairs then
           b (φ.equiv ⟨(S.1, T.1), h₁⟩).1 * σ (y S) * σ (y T) else 0) =
        if h₁ : (S.1, T.1) ∈ φ.pairs then
          b (φ.equiv ⟨(S.1, T.1), h₁⟩).1 *
            σ (y (φ.fstVar ⟨(S.1, T.1), h₁⟩)) * σ (y (φ.sndVar ⟨(S.1, T.1), h₁⟩))
        else 0 := fun S T ↦ by
      split_ifs with h₁
      · rfl
      · rfl
    simp_rw [hpush]
    exact sum_vars_pairs_indicator φ
      (fun p ↦ b (φ.equiv p).1 * σ (y (φ.fstVar p)) * σ (y (φ.sndVar p)))
  have h2 : (∑ S : ↥φ.vars, ∑ T : ↥φ.vars,
      if h₂ : (T.1, S.1) ∈ φ.pairs then
        b (φ.equiv ⟨(T.1, S.1), h₂⟩).1 * σ (y T) * σ (y S) else 0) =
      inducedPoly φ b y := by
    rw [Finset.sum_comm, h1]
  rw [h1, h2, two_mul]

/-- Entrywise $\ell_1$ norm bound $\sum_{S, T} |A'(\phi)_{S, T}| \le 2\,|\mathcal{H}|$ when
$|b_U| \le 1$ on $\mathcal{H}$. -/
theorem matrixL1Norm_inducedAdjMatrix_le {n k : ℕ} {H : Finset (Fin k → Fin n)}
    (φ : InducedTwoXOR H) {b : (Fin k → Fin n) → ℝ} (hb : ∀ U ∈ H, |b U| ≤ 1) :
    matrixL1Norm (inducedAdjMatrix φ b) ≤ 2 * (H.card : ℝ) := by
  have hpt : ∀ S T : ↥φ.vars,
      |inducedAdjMatrix φ b S T| ≤
        (if _ : (S.1, T.1) ∈ φ.pairs then (1 : ℝ) else 0) +
        (if _ : (T.1, S.1) ∈ φ.pairs then (1 : ℝ) else 0) := fun S T ↦ by
    rw [inducedAdjMatrix_apply]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · split_ifs with h₁
      · exact hb _ (φ.equiv ⟨(S.1, T.1), h₁⟩).2
      · simp
    · split_ifs with h₂
      · exact hb _ (φ.equiv ⟨(T.1, S.1), h₂⟩).2
      · simp
  have hsum1 : (∑ S : ↥φ.vars, ∑ T : ↥φ.vars,
      if _ : (S.1, T.1) ∈ φ.pairs then (1 : ℝ) else 0) = (H.card : ℝ) := by
    rw [sum_vars_pairs_indicator φ (fun _ ↦ 1)]
    simp [φ.card_pairs_eq]
  have hsum2 : (∑ S : ↥φ.vars, ∑ T : ↥φ.vars,
      if _ : (T.1, S.1) ∈ φ.pairs then (1 : ℝ) else 0) = (H.card : ℝ) := by
    rw [Finset.sum_comm, hsum1]
  calc matrixL1Norm (inducedAdjMatrix φ b)
      ≤ ∑ S : ↥φ.vars, ∑ T : ↥φ.vars,
          ((if _ : (S.1, T.1) ∈ φ.pairs then (1 : ℝ) else 0) +
           (if _ : (T.1, S.1) ∈ φ.pairs then (1 : ℝ) else 0)) := by
        rw [matrixL1Norm_def]
        exact Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum fun T _ ↦ hpt S T
    _ = (H.card : ℝ) + (H.card : ℝ) := by
        simp_rw [Finset.sum_add_distrib]
        rw [hsum1, hsum2]
    _ = 2 * (H.card : ℝ) := by ring

/-- Predicate stating that the zero-padded principal submatrix $A(\phi)$ of `inducedAdjMatrix φ b`
on `keep` is an induced $(\gamma, \delta)$-spectral certificate for $\psi$. -/
def IsInducedSpectralCertificateAt {n k : ℕ} {H : Finset (Fin k → Fin n)}
    (φ : InducedTwoXOR H) (b : (Fin k → Fin n) → ℝ) (γ δ : ℝ)
    (keep : Finset ↥φ.vars) : Prop :=
  matrixL1Norm (inducedAdjMatrix φ b - zeroPadSubmatrix keep (inducedAdjMatrix φ b)) ≤
    γ * matrixL1Norm (inducedAdjMatrix φ b) ∧
  realMatrixSpectralRadius (normWalkMatrix (zeroPadSubmatrix keep (inducedAdjMatrix φ b))) ≤
    (n : ℝ) ^ (-δ)

/-- Definitional unfolding of `IsInducedSpectralCertificateAt`. -/
lemma isInducedSpectralCertificateAt_def {n k : ℕ} {H : Finset (Fin k → Fin n)}
    (φ : InducedTwoXOR H) (b : (Fin k → Fin n) → ℝ) (γ δ : ℝ)
    (keep : Finset ↥φ.vars) :
    IsInducedSpectralCertificateAt φ b γ δ keep ↔
      matrixL1Norm (inducedAdjMatrix φ b - zeroPadSubmatrix keep (inducedAdjMatrix φ b)) ≤
        γ * matrixL1Norm (inducedAdjMatrix φ b) ∧
      realMatrixSpectralRadius (normWalkMatrix (zeroPadSubmatrix keep (inducedAdjMatrix φ b))) ≤
        (n : ℝ) ^ (-δ) := Iff.rfl

/-- Existence of an induced $(\gamma, \delta)$-spectral certificate for $\psi$ with respect to
$\phi$. -/
def IsInducedSpectralCertificate {n k : ℕ} {H : Finset (Fin k → Fin n)}
    (φ : InducedTwoXOR H) (b : (Fin k → Fin n) → ℝ) (γ δ : ℝ) : Prop :=
  ∃ keep : Finset ↥φ.vars, IsInducedSpectralCertificateAt φ b γ δ keep

/-- Definitional unfolding of `IsInducedSpectralCertificate`. -/
lemma isInducedSpectralCertificate_def {n k : ℕ} {H : Finset (Fin k → Fin n)}
    (φ : InducedTwoXOR H) (b : (Fin k → Fin n) → ℝ) (γ δ : ℝ) :
    IsInducedSpectralCertificate φ b γ δ ↔
      ∃ keep : Finset ↥φ.vars, IsInducedSpectralCertificateAt φ b γ δ keep := Iff.rfl

/-- Pointwise quadratic-form pruning error bound for an induced $(\gamma, \delta)$-spectral
certificate. -/
theorem IsInducedSpectralCertificateAt.abs_quadForm_sub_le {n k : ℕ}
    {H : Finset (Fin k → Fin n)} {φ : InducedTwoXOR H} {b : (Fin k → Fin n) → ℝ}
    {γ δ : ℝ} {keep : Finset ↥φ.vars}
    (hcert : IsInducedSpectralCertificateAt φ b γ δ keep) (y : Ω[↥φ.vars]) :
    |matrixQuadForm (inducedAdjMatrix φ b - zeroPadSubmatrix keep (inducedAdjMatrix φ b))
        (boolSignVec y)| ≤
      γ * matrixL1Norm (inducedAdjMatrix φ b) :=
  (abs_matrixQuadForm_le_matrixL1Norm _ fun S ↦ by simp).trans hcert.1

/-- Embedding splitting each even-length clause $U \in [n]^k$ into the ordered pair of lists of its
first $k / 2$ and last $k / 2$ coordinates. -/
def evenClausePairEmb {n k : ℕ} (hk : Even k) :
    (Fin k → Fin n) ↪ List (Fin n) × List (Fin n) where
  toFun U :=
    (List.ofFn ((joinEvenTupleEquiv hk).symm U).1,
     List.ofFn ((joinEvenTupleEquiv hk).symm U).2)
  inj' U₁ U₂ h := by
    have h1 : ((joinEvenTupleEquiv hk).symm U₁).1 = ((joinEvenTupleEquiv hk).symm U₂).1 :=
      List.ofFn_injective (congrArg Prod.fst h)
    have h2 : ((joinEvenTupleEquiv hk).symm U₁).2 = ((joinEvenTupleEquiv hk).symm U₂).2 :=
      List.ofFn_injective (congrArg Prod.snd h)
    exact (joinEvenTupleEquiv hk).symm.injective (Prod.ext h1 h2)

/-- Canonical $f$-induced $2$-XOR instance for even $k$, splitting each clause $U \in \mathcal{H}$
into its first $k / 2$ coordinates and last $k / 2$ coordinates. -/
def evenInducedTwoXOR {n k : ℕ} (hk : Even k) (H : Finset (Fin k → Fin n)) :
    InducedTwoXOR H where
  vars := (Finset.univ : Finset (Fin (k / 2) → Fin n)).image List.ofFn
  vars_length_le L hL := by
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hL
    rw [List.length_ofFn]
    exact Nat.div_le_self k 2
  pairs := H.map (evenClausePairEmb hk)
  pairs_mem_vars p hp := by
    obtain ⟨U, _, rfl⟩ := Finset.mem_map.mp hp
    exact ⟨Finset.mem_image_of_mem List.ofFn (Finset.mem_univ _),
      Finset.mem_image_of_mem List.ofFn (Finset.mem_univ _)⟩
  equiv :=
    (Equiv.ofBijective
      (fun u : ↥H ↦ (⟨evenClausePairEmb hk u.1, Finset.mem_map_of_mem _ u.2⟩ :
        ↥(H.map (evenClausePairEmb hk))))
      ⟨fun u₁ u₂ h ↦ Subtype.ext ((evenClausePairEmb hk).injective (congrArg Subtype.val h)),
       fun p ↦ by
         obtain ⟨U, hU, hp⟩ := Finset.mem_map.mp p.2
         exact ⟨⟨U, hU⟩, Subtype.ext hp⟩⟩).symm
  perm_ofFn p := by
    let g : ↥H → ↥(H.map (evenClausePairEmb hk)) :=
      fun u ↦ ⟨evenClausePairEmb hk u.1, Finset.mem_map_of_mem _ u.2⟩
    have hbij : Function.Bijective g :=
      ⟨fun u₁ u₂ h ↦ Subtype.ext ((evenClausePairEmb hk).injective (congrArg Subtype.val h)),
       fun q ↦ by
         obtain ⟨U, hU, hq⟩ := Finset.mem_map.mp q.2
         exact ⟨⟨U, hU⟩, Subtype.ext hq⟩⟩
    let u := (Equiv.ofBijective g hbij).symm p
    have hgu : g u = p := (Equiv.ofBijective g hbij).apply_symm_apply p
    have hp_eq : p.1 = evenClausePairEmb hk u.1 := congrArg Subtype.val hgu.symm
    have hu_join : joinEvenTuple hk ((joinEvenTupleEquiv hk).symm u.1).1
        ((joinEvenTupleEquiv hk).symm u.1).2 = u.1 := by
      rw [← joinEvenTupleEquiv_apply hk ((joinEvenTupleEquiv hk).symm u.1)]
      exact (joinEvenTupleEquiv hk).apply_symm_apply u.1
    have hlist : p.1.1 ++ p.1.2 = List.ofFn u.1 := by
      rw [hp_eq]
      change List.ofFn ((joinEvenTupleEquiv hk).symm u.1).1 ++
        List.ofFn ((joinEvenTupleEquiv hk).symm u.1).2 = List.ofFn u.1
      rw [← listOfFn_joinEvenTuple hk, hu_join]
    exact List.Perm.of_eq hlist

/-- Variable-count bound $|\mathcal{S}| \le n^{k / 2}$ for `evenInducedTwoXOR hk H`. -/
theorem card_vars_evenInducedTwoXOR_le {n k : ℕ} (hk : Even k) (H : Finset (Fin k → Fin n)) :
    (evenInducedTwoXOR hk H).vars.card ≤ n ^ (k / 2) := by
  dsimp only [evenInducedTwoXOR]
  exact Finset.card_image_le.trans_eq (by simp)

end Papers.arxiv_2608_18048

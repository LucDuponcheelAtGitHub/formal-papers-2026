module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diana Vieira Fernandes and Carlos Santos Silva, "Distributed Vector Assembly via Selector-Anchored
Diffusion with Local Innovation", arXiv:2609.10201 (v2), https://arxiv.org/abs/2609.10201v2.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Selector Partition and Selector-Anchored D+LI Dynamics

Formalizes the selector-partition model, orthogonal block embeddings and projectors, assembled
decision vectors, Laplacian diffusion operator, stacked D+LI inner-loop dynamics, warm-start
coupling, and inner/outer estimation error recurrences from Sections II–IV of
`arXiv:2609.10201v2`.

## Main declarations

- **Selector partition and matrices (`eq:selector_partition`, `eq:assembled_vector`)**:
  - `Papers.arxiv_2609_10201.SelectorPartition`,
    `Papers.arxiv_2609_10201.SelectorPartition.ofBlockDim`,
    `Papers.arxiv_2609_10201.SelectorPartition.owner`,
    `Papers.arxiv_2609_10201.SelectorPartition.localCoord`,
    `Papers.arxiv_2609_10201.SelectorPartition.sum_blockDim`.
  - `Papers.arxiv_2609_10201.selectorMat`, `Papers.arxiv_2609_10201.blockProj`,
    `Papers.arxiv_2609_10201.selectorMat_transpose_mul_self`,
    `Papers.arxiv_2609_10201.selectorMat_transpose_mul_of_ne`,
    `Papers.arxiv_2609_10201.sum_blockProj`,
    `Papers.arxiv_2609_10201.dotProduct_sum_selectorMat_mulVec`.
  - `Papers.arxiv_2609_10201.assembleVec`,
    `Papers.arxiv_2609_10201.selectorMat_transpose_mulVec_assembleVec`,
    `Papers.arxiv_2609_10201.blockProj_mulVec_assembleVec`.
- **Diffusion and stacked D+LI operator (`eq:DLI_update_inner`, `eq:stacked_update_inner`)**:
  - `Papers.arxiv_2609_10201.diffusionMat`, `Papers.arxiv_2609_10201.stackedProj`,
    `Papers.arxiv_2609_10201.stackedSystemMat`, `Papers.arxiv_2609_10201.consensusStack`,
    `Papers.arxiv_2609_10201.stackedSource`.
  - `Papers.arxiv_2609_10201.dliInnerStep`, `Papers.arxiv_2609_10201.dliInnerStep_remote_coord`,
    `Papers.arxiv_2609_10201.dliStackedStep`,
    `Papers.arxiv_2609_10201.dliInnerStep_eq_dliStackedStep`,
    `Papers.arxiv_2609_10201.dliStackedStep_consensusStack`,
    `Papers.arxiv_2609_10201.dliStackedStep_sub_consensusStack`,
    `Papers.arxiv_2609_10201.dliInnerRun`,
    `Papers.arxiv_2609_10201.dliInnerRun_sub_consensusStack`,
    `Papers.arxiv_2609_10201.outer_error_warmstart`.

## Source correspondence

- `arXiv_version_1.tex` (`arXiv:2609.10201v2`):
  - Section III.A (`eq:selector_partition`, `eq:assembled_vector`): `SelectorPartition`,
    `selectorMat`, `blockProj`, `selectorMat_transpose_mul_self`,
    `selectorMat_transpose_mul_of_ne`, `sum_blockProj`, `assembleVec`.
  - Section III.B (`eq:DLI_update_inner`, `eq:stacked_update_inner`, `eq:warmstart`):
    `diffusionMat`, `stackedProj`, `stackedSystemMat`, `dliInnerStep`,
    `dliInnerStep_remote_coord`, `dliStackedStep`, `dliInnerStep_eq_dliStackedStep`.
  - Section IV.A (`eq:error_dynamics_inner`, `eq:error_outer`):
    `dliStackedStep_sub_consensusStack`, `dliInnerRun_sub_consensusStack`,
    `outer_error_warmstart`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2609_10201

/-! ### Selector partition of global coordinates among agents -/

/-- Disjoint covering partition of the `d` global coordinates among `N` agents, where agent `i`
owns a local block of dimension `blockDim i` embedded into `Fin d` via `idx i`. -/
@[ext]
structure SelectorPartition (N d : ℕ) where
  /-- Local decision dimension $d_i$ controlled by agent $i$. -/
  blockDim : Fin N → ℕ
  /-- Coordinate embedding $\mathcal I_i$ mapping local coordinates of agent $i$ into `Fin d`. -/
  idx : ∀ i : Fin N, Fin (blockDim i) ↪ Fin d
  /-- Distinct agents control disjoint sets of global coordinates. -/
  disjoint : Pairwise (fun i j ↦ Disjoint (Finset.univ.map (idx i)) (Finset.univ.map (idx j)))
  /-- Every global coordinate is owned by at least one agent. -/
  cover : ∀ l : Fin d, ∃ (i : Fin N) (r : Fin (blockDim i)), idx i r = l

namespace SelectorPartition

/-- Every global coordinate `l : Fin d` belongs to a unique owning agent `i` and local index `r`. -/
theorem exists_unique_owner {N d : ℕ} (P : SelectorPartition N d) (l : Fin d) :
    ∃ (i : Fin N) (r : Fin (P.blockDim i)),
      P.idx i r = l ∧ ∀ (j : Fin N) (s : Fin (P.blockDim j)), P.idx j s = l → j = i := by
  obtain ⟨i, r, hir⟩ := P.cover l
  refine ⟨i, r, hir, fun j s hjs ↦ ?_⟩
  by_contra hji
  have hdisj := P.disjoint hji
  have hl_j : l ∈ Finset.univ.map (P.idx j) :=
    Finset.mem_map.mpr ⟨s, Finset.mem_univ s, hjs⟩
  have hl_i : l ∈ Finset.univ.map (P.idx i) :=
    Finset.mem_map.mpr ⟨r, Finset.mem_univ r, hir⟩
  exact Finset.disjoint_left.mp hdisj hl_j hl_i

/-- The unique agent $o(\ell)$ owning global coordinate $\ell \in \{1, \dots, d\}$. -/
noncomputable def owner {N d : ℕ} (P : SelectorPartition N d) (l : Fin d) : Fin N :=
  (P.exists_unique_owner l).choose

/-- The local block index of global coordinate $\ell$ inside its owning agent `P.owner l`. -/
noncomputable def localCoord {N d : ℕ} (P : SelectorPartition N d) (l : Fin d) :
    Fin (P.blockDim (P.owner l)) :=
  (P.exists_unique_owner l).choose_spec.choose

/-- Evaluating `P.idx` at `(P.owner l, P.localCoord l)` recovers `l`. -/
@[simp]
theorem idx_owner_localCoord {N d : ℕ} (P : SelectorPartition N d) (l : Fin d) :
    P.idx (P.owner l) (P.localCoord l) = l :=
  (P.exists_unique_owner l).choose_spec.choose_spec.1

/-- The owner of `P.idx i r` is `i`. -/
@[simp]
theorem owner_idx {N d : ℕ} (P : SelectorPartition N d) (i : Fin N) (r : Fin (P.blockDim i)) :
    P.owner (P.idx i r) = i :=
  ((P.exists_unique_owner (P.idx i r)).choose_spec.choose_spec.2 i r rfl).symm

/-- Equivalence between `P.idx i r = l` and ownership by `i` with matching local coordinate. -/
theorem idx_eq_iff {N d : ℕ} (P : SelectorPartition N d) (i : Fin N) (r : Fin (P.blockDim i))
    (l : Fin d) :
    P.idx i r = l ↔ ∃ h : P.owner l = i, h ▸ P.localCoord l = r := by
  constructor
  · intro h
    have ho : P.owner l = i := by rw [← h, P.owner_idx]
    refine ⟨ho, ?_⟩
    subst ho
    exact (P.idx (P.owner l)).injective ((P.idx_owner_localCoord l).trans h.symm)
  · rintro ⟨rfl, rfl⟩
    exact P.idx_owner_localCoord l

/-- Total global dimension equals the sum of local block dimensions: $\sum_{i=1}^N d_i = d$. -/
theorem sum_blockDim {N d : ℕ} (P : SelectorPartition N d) :
    ∑ i : Fin N, P.blockDim i = d := by
  have huniv : (Finset.univ : Finset (Fin d)) =
      Finset.univ.biUnion (fun i : Fin N ↦ Finset.univ.map (P.idx i)) := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_map, true_and, true_iff]
    obtain ⟨i, r, hir⟩ := P.cover l
    exact ⟨i, r, hir⟩
  have hcard := congrArg Finset.card huniv
  rw [Finset.card_univ, Fintype.card_fin,
    Finset.card_biUnion (fun i _ j _ hij ↦ P.disjoint hij)] at hcard
  simpa using hcard.symm

/-- Canonical contiguous selector partition induced by arbitrary local block dimensions
`d_i : Fin N → ℕ` with global dimension `∑ i, d_i`. -/
def ofBlockDim {N : ℕ} (d_i : Fin N → ℕ) : SelectorPartition N (∑ i, d_i i) where
  blockDim := d_i
  idx i :=
    { toFun := fun r ↦ finSigmaFinEquiv ⟨i, r⟩
      inj' := fun r₁ r₂ h ↦ by
        have hinj := finSigmaFinEquiv.injective h
        exact eq_of_heq (Sigma.mk.inj_iff.mp hinj).2 }
  disjoint i j hij := by
    dsimp only
    rw [Finset.disjoint_left]
    intro l hli hlj
    rcases Finset.mem_map.mp hli with ⟨r₁, _, rfl⟩
    rcases Finset.mem_map.mp hlj with ⟨r₂, _, h2⟩
    have heq := finSigmaFinEquiv.injective h2
    exact hij (Sigma.mk.inj_iff.mp heq).1.symm
  cover l := by
    obtain ⟨⟨i, r⟩, h⟩ := finSigmaFinEquiv.surjective l
    exact ⟨i, r, h⟩

/-- Block-dimension map of `SelectorPartition.ofBlockDim d_i`. -/
@[simp]
theorem ofBlockDim_blockDim {N : ℕ} (d_i : Fin N → ℕ) :
    (ofBlockDim d_i).blockDim = d_i := rfl

/-- Coordinate embedding formula for `SelectorPartition.ofBlockDim d_i`. -/
theorem ofBlockDim_idx_apply {N : ℕ} (d_i : Fin N → ℕ) (i : Fin N) (r : Fin (d_i i)) :
    (ofBlockDim d_i).idx i r = finSigmaFinEquiv ⟨i, r⟩ := rfl

end SelectorPartition

/-! ### Selector matrices, block projectors, and orthogonality identities -/

/-- Selector matrix $\mathbf E_i \in \{0, 1\}^{d \times d_i}$ embedding agent $i$'s local block into
$\mathbb R^d$. -/
def selectorMat {N d : ℕ} (P : SelectorPartition N d) (i : Fin N) :
    Matrix (Fin d) (Fin (P.blockDim i)) ℝ :=
  fun l r ↦ if P.idx i r = l then 1 else 0

/-- Defining equation for `selectorMat`. -/
theorem selectorMat_def {N d : ℕ} (P : SelectorPartition N d) (i : Fin N) :
    selectorMat P i = fun l r ↦ if P.idx i r = l then 1 else 0 := rfl

/-- Entry formula for `selectorMat`. -/
@[simp]
theorem selectorMat_apply {N d : ℕ} (P : SelectorPartition N d) (i : Fin N) (l : Fin d)
    (r : Fin (P.blockDim i)) :
    selectorMat P i l r = if P.idx i r = l then 1 else 0 := rfl

/-- Coordinate projection matrix $\mathbf P_i = \mathbf E_i \mathbf E_i^\top
\in \mathbb R^{d \times d}$ onto agent $i$'s owned subspace. -/
def blockProj {N d : ℕ} (P : SelectorPartition N d) (i : Fin N) :
    Matrix (Fin d) (Fin d) ℝ :=
  selectorMat P i * (selectorMat P i)ᵀ

/-- Defining equation for `blockProj`. -/
theorem blockProj_def {N d : ℕ} (P : SelectorPartition N d) (i : Fin N) :
    blockProj P i = selectorMat P i * (selectorMat P i)ᵀ := rfl

/-- Entry formula for `blockProj P i`: diagonal indicator of `l ∈ range (P.idx i)`. -/
theorem blockProj_apply {N d : ℕ} (P : SelectorPartition N d) (i : Fin N) (l₁ l₂ : Fin d) :
    blockProj P i l₁ l₂ = if l₁ = l₂ ∧ P.owner l₁ = i then 1 else 0 := by
  rw [blockProj_def, Matrix.mul_apply]
  by_cases h12 : l₁ = l₂
  · subst h12
    by_cases ho : P.owner l₁ = i
    · simp only [true_and, ho, ↓reduceIte, Matrix.transpose_apply, selectorMat_apply]
      subst ho
      rw [Finset.sum_eq_single (P.localCoord l₁)]
      · simp
      · intro r _ hr
        have hne : P.idx (P.owner l₁) r ≠ l₁ := fun h ↦
          hr ((P.idx (P.owner l₁)).injective (h.trans (P.idx_owner_localCoord l₁).symm))
        simp [hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · simp only [true_and, ho, ↓reduceIte, Matrix.transpose_apply, selectorMat_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : P.idx i r ≠ l₁ := fun h ↦ ho (by rw [← h, P.owner_idx])
      simp [hne]
  · simp only [h12, false_and, ↓reduceIte, Matrix.transpose_apply, selectorMat_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : P.idx i r = l₁
    · have hr2 : P.idx i r ≠ l₂ := fun h2 ↦ h12 (hr.symm.trans h2)
      simp [hr2]
    · simp [hr]

/-- Each coordinate projector $\mathbf P_i$ is symmetric. -/
theorem blockProj_isSymm {N d : ℕ} (P : SelectorPartition N d) (i : Fin N) :
    (blockProj P i).IsSymm := by
  rw [blockProj_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Selector partition identity (4a): $\mathbf E_i^\top \mathbf E_i = I_{d_i}$. -/
@[simp]
theorem selectorMat_transpose_mul_self {N d : ℕ} (P : SelectorPartition N d) (i : Fin N) :
    (selectorMat P i)ᵀ * selectorMat P i = 1 := by
  ext r₁ r₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, selectorMat_apply]
  by_cases h12 : r₁ = r₂
  · subst h12
    rw [ite_eq_left rfl, Finset.sum_eq_single (P.idx i r₁)]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · rw [ite_eq_right h12]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : P.idx i r₁ = l
    · have hl2 : P.idx i r₂ ≠ l := fun h ↦ h12 ((P.idx i).injective (hl.trans h.symm))
      simp [hl, hl2]
    · simp [hl]

/-- Selector partition identity (4b): $\mathbf E_i^\top \mathbf E_j = \mathbf 0$ for $i \neq j$. -/
theorem selectorMat_transpose_mul_of_ne {N d : ℕ} (P : SelectorPartition N d) {i j : Fin N}
    (hij : i ≠ j) :
    (selectorMat P i)ᵀ * selectorMat P j = 0 := by
  ext r s
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [Matrix.transpose_apply, selectorMat_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hl : P.idx i r = l
  · have hlj : P.idx j s ≠ l := fun h ↦ hij (by rw [← P.owner_idx i r, hl, ← h, P.owner_idx])
    simp [hl, hlj]
  · simp [hl]

/-- Selector partition identity (4c): $\sum_{i=1}^N \mathbf E_i \mathbf E_i^\top = I_d$. -/
@[simp]
theorem sum_blockProj {N d : ℕ} (P : SelectorPartition N d) :
    ∑ i : Fin N, blockProj P i = 1 := by
  ext l₁ l₂
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [blockProj_apply]
  by_cases h12 : l₁ = l₂
  · subst h12
    rw [ite_eq_left rfl, Finset.sum_eq_single (P.owner l₁)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · rw [ite_eq_right h12]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [h12]

/-- Each coordinate projector $\mathbf P_i$ is idempotent: $\mathbf P_i^2 = \mathbf P_i$. -/
@[simp]
theorem blockProj_mul_self {N d : ℕ} (P : SelectorPartition N d) (i : Fin N) :
    blockProj P i * blockProj P i = blockProj P i := by
  calc
    blockProj P i * blockProj P i =
        selectorMat P i * ((selectorMat P i)ᵀ * selectorMat P i) * (selectorMat P i)ᵀ := by
      simp only [blockProj_def, Matrix.mul_assoc]
    _ = blockProj P i := by
      rw [selectorMat_transpose_mul_self, Matrix.mul_one, blockProj_def]

/-- Distinct coordinate projectors annihilate each other: $\mathbf P_i \mathbf P_j = 0$ for
$i \neq j$. -/
theorem blockProj_mul_of_ne {N d : ℕ} (P : SelectorPartition N d) {i j : Fin N} (hij : i ≠ j) :
    blockProj P i * blockProj P j = 0 := by
  calc
    blockProj P i * blockProj P j =
        selectorMat P i * ((selectorMat P i)ᵀ * selectorMat P j) * (selectorMat P j)ᵀ := by
      simp only [blockProj_def, Matrix.mul_assoc]
    _ = 0 := by
      rw [selectorMat_transpose_mul_of_ne P hij, Matrix.mul_zero, Matrix.zero_mul]

/-- Selector columns of distinct agents are orthogonal in the Euclidean dot product. -/
theorem dotProduct_selectorMat_mulVec_of_ne {N d : ℕ} (P : SelectorPartition N d) {i j : Fin N}
    (hij : i ≠ j) (x : Fin (P.blockDim i) → ℝ) (y : Fin (P.blockDim j) → ℝ) :
    (selectorMat P i *ᵥ x) ⬝ᵥ (selectorMat P j *ᵥ y) = 0 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    selectorMat_transpose_mul_of_ne P (Ne.symm hij), Matrix.zero_mulVec, zero_dotProduct]

/-- Each selector matrix $\mathbf E_i$ is an isometry for the Euclidean dot product. -/
@[simp]
theorem dotProduct_selectorMat_mulVec_self {N d : ℕ} (P : SelectorPartition N d) (i : Fin N)
    (x y : Fin (P.blockDim i) → ℝ) :
    (selectorMat P i *ᵥ x) ⬝ᵥ (selectorMat P i *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    selectorMat_transpose_mul_self, Matrix.one_mulVec]

/-- Pythagoras identity across orthogonal selector blocks:
$\|\sum_{i=1}^N \mathbf E_i u_i\|_2^2 = \sum_{i=1}^N \|u_i\|_2^2$. -/
theorem dotProduct_sum_selectorMat_mulVec {N d : ℕ} (P : SelectorPartition N d)
    (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ) :
    (∑ i : Fin N, selectorMat P i *ᵥ u i) ⬝ᵥ (∑ i : Fin N, selectorMat P i *ᵥ u i) =
      ∑ i : Fin N, u i ⬝ᵥ u i := by
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_sum, Finset.sum_eq_single i]
  · exact dotProduct_selectorMat_mulVec_self P i (u i) (u i)
  · intro j _ hji
    exact dotProduct_selectorMat_mulVec_of_ne P (Ne.symm hji) (u i) (u j)
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-! ### Assembled decision vector (`eq:assembled_vector`) -/

/-- Assembled global vector $u = \sum_{i=1}^N \mathbf E_i u_i \in \mathbb R^d$. -/
def assembleVec {N d : ℕ} (P : SelectorPartition N d)
    (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ) : Fin d → ℝ :=
  ∑ i : Fin N, selectorMat P i *ᵥ u i

/-- Defining equation for `assembleVec`. -/
theorem assembleVec_def {N d : ℕ} (P : SelectorPartition N d)
    (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ) :
    assembleVec P u = ∑ i : Fin N, selectorMat P i *ᵥ u i := rfl

/-- Coordinate extraction for `assembleVec`: entry `l` equals `u (P.owner l) (P.localCoord l)`. -/
@[simp]
theorem assembleVec_apply {N d : ℕ} (P : SelectorPartition N d)
    (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ) (l : Fin d) :
    assembleVec P u l = u (P.owner l) (P.localCoord l) := by
  rw [assembleVec_def, Finset.sum_apply, Finset.sum_eq_single (P.owner l)]
  · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (P.localCoord l)]
    · simp
    · intro r _ hr
      have hne : P.idx (P.owner l) r ≠ l := fun h ↦
        hr ((P.idx (P.owner l)).injective (h.trans (P.idx_owner_localCoord l).symm))
      simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · intro i _ hi
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : P.idx i r ≠ l := fun h ↦ hi (by rw [← h, P.owner_idx])
    simp [hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Block extraction identity (`eq:assembled_vector`): $\mathbf E_i^\top u = u_i$. -/
@[simp]
theorem selectorMat_transpose_mulVec_assembleVec {N d : ℕ} (P : SelectorPartition N d)
    (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ) (i : Fin N) :
    (selectorMat P i)ᵀ *ᵥ assembleVec P u = u i := by
  rw [assembleVec_def, Matrix.mulVec_sum, Finset.sum_eq_single i]
  · rw [Matrix.mulVec_mulVec, selectorMat_transpose_mul_self, Matrix.one_mulVec]
  · intro j _ hji
    rw [Matrix.mulVec_mulVec, selectorMat_transpose_mul_of_ne P (Ne.symm hji), Matrix.zero_mulVec]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Coordinate projection of the assembled vector recovers $\mathbf P_i u = \mathbf E_i u_i$. -/
@[simp]
theorem blockProj_mulVec_assembleVec {N d : ℕ} (P : SelectorPartition N d)
    (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ) (i : Fin N) :
    blockProj P i *ᵥ assembleVec P u = selectorMat P i *ᵥ u i := by
  rw [blockProj_def, ← Matrix.mulVec_mulVec, selectorMat_transpose_mulVec_assembleVec]

/-! ### Diffusion matrix, stacked operator, and D+LI update dynamics -/

/-- Symmetric diffusion matrix $W = I_N - \alpha L$ associated with graph $\mathcal G$ and gain
$\alpha$. -/
def diffusionMat {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  1 - α • G.lapMatrix ℝ

/-- Defining equation for `diffusionMat`. -/
theorem diffusionMat_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α : ℝ) :
    diffusionMat G α = 1 - α • G.lapMatrix ℝ := rfl

/-- The diffusion matrix $W = I_N - \alpha L$ is symmetric. -/
theorem diffusionMat_isSymm {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α : ℝ) :
    (diffusionMat G α).IsSymm := by
  rw [diffusionMat_def]
  exact Matrix.isSymm_one.sub ((G.isSymm_lapMatrix (R := ℝ)).smul α)

/-- The all-ones vector is invariant under $W$: $W \mathbf 1_N = \mathbf 1_N$. -/
@[simp]
theorem diffusionMat_mulVec_one {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α : ℝ) :
    diffusionMat G α *ᵥ (1 : Fin N → ℝ) = 1 := by
  rw [diffusionMat_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    G.lapMatrix_mulVec_one_eq_zero (R := ℝ), smul_zero, sub_zero]

/-- Block-diagonal stacked selector projector $\mathbf P = \mathrm{blkdiag}(\mathbf P_1, \dots,
\mathbf P_N) \in \mathbb R^{(Nd) \times (Nd)}$. -/
def stackedProj {N d : ℕ} (P : SelectorPartition N d) :
    Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then blockProj P p.1 p.2 q.2 else 0

/-- Defining equation for `stackedProj`. -/
theorem stackedProj_def {N d : ℕ} (P : SelectorPartition N d) :
    stackedProj P = Matrix.of fun p q ↦ if p.1 = q.1 then blockProj P p.1 p.2 q.2 else 0 := rfl

/-- Entry formula for `stackedProj P`. -/
@[simp]
theorem stackedProj_apply {N d : ℕ} (P : SelectorPartition N d) (p q : Fin N × Fin d) :
    stackedProj P p q = if p.1 = q.1 then blockProj P p.1 p.2 q.2 else 0 := rfl

/-- Action of `stackedProj P` on a stacked vector `s` acts blockwise by `blockProj P i`. -/
@[simp]
theorem stackedProj_mulVec_apply {N d : ℕ} (P : SelectorPartition N d)
    (s : Fin N × Fin d → ℝ) (i : Fin N) (l : Fin d) :
    (stackedProj P *ᵥ s) (i, l) = (blockProj P i *ᵥ fun m ↦ s (i, m)) l := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp [stackedProj_apply, Matrix.mulVec, dotProduct]

/-- The stacked selector projector $\mathbf P$ is symmetric. -/
theorem stackedProj_isSymm {N d : ℕ} (P : SelectorPartition N d) :
    (stackedProj P).IsSymm := by
  ext ⟨i₁, l₁⟩ ⟨i₂, l₂⟩
  simp only [Matrix.transpose_apply, stackedProj_apply]
  by_cases h : i₂ = i₁
  · subst h
    simp [((blockProj_isSymm P i₂).apply l₁ l₂)]
  · simp [h, Ne.symm h]

/-- Stacked D+LI system operator $\mathbf A_{\mathrm{sys}} = (W \otimes I_d) - \mathbf P$. -/
def stackedSystemMat {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d) (α : ℝ) :
    Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ :=
  (diffusionMat G α ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) - stackedProj P

/-- Defining equation for `stackedSystemMat`. -/
theorem stackedSystemMat_def {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d) (α : ℝ) :
    stackedSystemMat G P α =
      (diffusionMat G α ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) - stackedProj P := rfl

/-- The stacked D+LI operator $\mathbf A_{\mathrm{sys}}$ is symmetric. -/
theorem stackedSystemMat_isSymm {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d) (α : ℝ) :
    (stackedSystemMat G P α).IsSymm := by
  ext ⟨i₁, l₁⟩ ⟨i₂, l₂⟩
  simp only [Matrix.transpose_apply, stackedSystemMat_def, Matrix.sub_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, (diffusionMat_isSymm G α).apply i₁ i₂,
    (stackedProj_isSymm P).apply (i₁, l₁) (i₂, l₂), eq_comm]

/-- Consensus replica stack $\mathbf H v = \mathbf 1_N \otimes v \in \mathbb R^{Nd}$ repeating
`v : Fin d → ℝ` across all `N` agents. -/
def consensusStack (N : ℕ) {d : ℕ} (v : Fin d → ℝ) : Fin N × Fin d → ℝ :=
  fun p ↦ v p.2

/-- Defining equation for `consensusStack`. -/
theorem consensusStack_def (N : ℕ) {d : ℕ} (v : Fin d → ℝ) :
    consensusStack N v = fun p ↦ v p.2 := rfl

/-- Stacked innovation source term
$\mathbf b(u) = \col(\mathbf E_1 u_1, \dots, \mathbf E_N u_N)$. -/
def stackedSource {N d : ℕ} (P : SelectorPartition N d)
    (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ) : Fin N × Fin d → ℝ :=
  fun p ↦ (selectorMat P p.1 *ᵥ u p.1) p.2

/-- Defining equation for `stackedSource`. -/
theorem stackedSource_def {N d : ℕ} (P : SelectorPartition N d)
    (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ) :
    stackedSource P u = fun p ↦ (selectorMat P p.1 *ᵥ u p.1) p.2 := rfl

/-- Identity $\mathbf b(u) = \mathbf P (\mathbf 1_N \otimes u)$ relating the stacked source to the
consensus replica of `assembleVec P u`. -/
theorem stackedSource_eq_stackedProj_consensusStack {N d : ℕ} (P : SelectorPartition N d)
    (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ) :
    stackedSource P u = stackedProj P *ᵥ consensusStack N (assembleVec P u) := by
  ext ⟨i, l⟩
  rw [stackedSource_def, stackedProj_mulVec_apply]
  have hcons : (fun m ↦ consensusStack N (assembleVec P u) (i, m)) = assembleVec P u := rfl
  rw [hcons, blockProj_mulVec_assembleVec]

/-- Consensus replicas are invariant under $W \otimes I_d$:
$(W \otimes I_d)(\mathbf 1_N \otimes v) = \mathbf 1_N \otimes v$. -/
@[simp]
theorem diffusionKronecker_mulVec_consensusStack {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (α : ℝ) (v : Fin d → ℝ) :
    (diffusionMat G α ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ consensusStack N v =
      consensusStack N v := by
  ext ⟨i, l⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, consensusStack_def]
  have hi : ∑ x : Fin N, diffusionMat G α i x = 1 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun (diffusionMat_mulVec_one G α) i
  calc
    ∑ x : Fin N, ∑ y : Fin d, (diffusionMat G α i x * if l = y then 1 else 0) * v y =
        (∑ x : Fin N, diffusionMat G α i x) * v l := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp
    _ = 1 * v l := by rw [hi]
    _ = v l := one_mul _

/-- Componentwise inner-loop D+LI update (`eq:DLI_update_inner`) for agent `i`:
$s_i^{k,t+1} = s_i^{k,t} - \alpha \sum_{j \in \mathcal N_i} (s_i^{k,t} - s_j^{k,t}) +
\mathbf E_i (u_i^k - \mathbf E_i^\top s_i^{k,t})$. -/
def dliInnerStep {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d) (α : ℝ) (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ)
    (s : Fin N → Fin d → ℝ) (i : Fin N) : Fin d → ℝ :=
  s i - α • (∑ j ∈ G.neighborFinset i, (s i - s j)) +
    selectorMat P i *ᵥ (u i - (selectorMat P i)ᵀ *ᵥ s i)

/-- Defining equation for `dliInnerStep`. -/
theorem dliInnerStep_def {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d) (α : ℝ) (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ)
    (s : Fin N → Fin d → ℝ) (i : Fin N) :
    dliInnerStep G P α u s i =
      s i - α • (∑ j ∈ G.neighborFinset i, (s i - s j)) +
        selectorMat P i *ᵥ (u i - (selectorMat P i)ᵀ *ᵥ s i) := rfl

/-- On any coordinate $\ell \notin \mathcal I_i$ not owned by agent $i$, the innovation vanishes and
the D+LI step reduces to pure Laplacian diffusion (`eq:DLI_update_inner`, remote coordinates). -/
theorem dliInnerStep_remote_coord {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d) (α : ℝ) (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ)
    (s : Fin N → Fin d → ℝ) (i : Fin N) {l : Fin d} (hl : P.owner l ≠ i) :
    dliInnerStep G P α u s i l =
      s i l - α * ∑ j ∈ G.neighborFinset i, (s i l - s j l) := by
  rw [dliInnerStep_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply]
  have hzero : (selectorMat P i *ᵥ (u i - (selectorMat P i)ᵀ *ᵥ s i)) l = 0 := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : P.idx i r ≠ l := fun h ↦ hl (by rw [← h, P.owner_idx])
    simp [hne]
  rw [hzero, add_zero]
  simp

/-- Stacked inner-loop D+LI update (`eq:stacked_update_inner`):
$\mathbf s^{k,t+1} = \mathbf A_{\mathrm{sys}} \mathbf s^{k,t} + \mathbf b(u^k)$. -/
def dliStackedStep {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d) (α : ℝ) (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ)
    (s : Fin N × Fin d → ℝ) : Fin N × Fin d → ℝ :=
  stackedSystemMat G P α *ᵥ s + stackedSource P u

/-- Defining equation for `dliStackedStep`. -/
theorem dliStackedStep_def {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d) (α : ℝ) (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ)
    (s : Fin N × Fin d → ℝ) :
    dliStackedStep G P α u s = stackedSystemMat G P α *ᵥ s + stackedSource P u := rfl

/-- Exact equivalence between the componentwise D+LI recursion (`eq:DLI_update_inner`) and the
stacked matrix recursion (`eq:stacked_update_inner`). -/
theorem dliInnerStep_eq_dliStackedStep {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d) (α : ℝ) (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ)
    (s : Fin N × Fin d → ℝ) (i : Fin N) (l : Fin d) :
    dliInnerStep G P α u (Function.curry s) i l = dliStackedStep G P α u s (i, l) := by
  have hw : ((diffusionMat G α ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ s) (i, l) =
      s (i, l) - α * ∑ j ∈ G.neighborFinset i, (s (i, l) - s (j, l)) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    have hlap : (G.lapMatrix ℝ *ᵥ (fun j : Fin N ↦ s (j, l))) i =
        ∑ j ∈ G.neighborFinset i, (s (i, l) - s (j, l)) := by
      simpa using G.lapMatrix_mulVec_apply' (R := ℝ) i (fun j : Fin N ↦ s (j, l))
    calc
      ∑ x : Fin N, ∑ y : Fin d, (diffusionMat G α i x * if l = y then 1 else 0) * s (x, y) =
          (diffusionMat G α *ᵥ (fun x : Fin N ↦ s (x, l))) i := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp
      _ = s (i, l) - α * (G.lapMatrix ℝ *ᵥ (fun x : Fin N ↦ s (x, l))) i := by
        rw [diffusionMat_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      _ = s (i, l) - α * ∑ j ∈ G.neighborFinset i, (s (i, l) - s (j, l)) := by
        rw [hlap]
  have hp : (stackedProj P *ᵥ s) (i, l) =
      (selectorMat P i *ᵥ ((selectorMat P i)ᵀ *ᵥ Function.curry s i)) l := by
    rw [stackedProj_mulVec_apply, blockProj_def, ← Matrix.mulVec_mulVec]
    rfl
  simp only [dliInnerStep_def, dliStackedStep_def, stackedSystemMat_def, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Matrix.sub_mulVec,
    Matrix.mulVec_sub, hw, hp, stackedSource_def, Function.curry_apply]
  ring

/-- The consensus replica $\mathbf 1_N \otimes u$ of the assembled vector is a fixed point of
`dliStackedStep G P α u`. -/
theorem dliStackedStep_consensusStack {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d) (α : ℝ) (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ) :
    dliStackedStep G P α u (consensusStack N (assembleVec P u)) =
      consensusStack N (assembleVec P u) := by
  rw [dliStackedStep_def, stackedSystemMat_def, Matrix.sub_mulVec,
    diffusionKronecker_mulVec_consensusStack, stackedSource_eq_stackedProj_consensusStack,
    sub_add_cancel]

/-- Inner-loop error dynamics (`eq:error_dynamics_inner`):
$\mathbf e^{k,t+1} = \mathbf A_{\mathrm{sys}} \mathbf e^{k,t}$. -/
theorem dliStackedStep_sub_consensusStack {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d) (α : ℝ) (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ)
    (s : Fin N × Fin d → ℝ) :
    dliStackedStep G P α u s - consensusStack N (assembleVec P u) =
      stackedSystemMat G P α *ᵥ (s - consensusStack N (assembleVec P u)) := by
  calc
    dliStackedStep G P α u s - consensusStack N (assembleVec P u) =
        dliStackedStep G P α u s -
          dliStackedStep G P α u (consensusStack N (assembleVec P u)) := by
      rw [dliStackedStep_consensusStack]
    _ = stackedSystemMat G P α *ᵥ (s - consensusStack N (assembleVec P u)) := by
      rw [dliStackedStep_def, dliStackedStep_def, Matrix.mulVec_sub]
      abel

/-- `T`-round inner D+LI trajectory $\mathbf s^{k,T}$ starting from $\mathbf s^{k,0} = s_0$. -/
def dliInnerRun {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d) (α : ℝ) (T : ℕ) (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ)
    (s₀ : Fin N × Fin d → ℝ) : Fin N × Fin d → ℝ :=
  (dliStackedStep G P α u)^[T] s₀

/-- Defining equation for `dliInnerRun`. -/
theorem dliInnerRun_def {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d) (α : ℝ) (T : ℕ) (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ)
    (s₀ : Fin N × Fin d → ℝ) :
    dliInnerRun G P α T u s₀ = (dliStackedStep G P α u)^[T] s₀ := rfl

/-- Unrolled `T`-step inner error evolution:
$\mathbf e^{k,T} = \mathbf A_{\mathrm{sys}}^T \mathbf e^{k,0}$. -/
theorem dliInnerRun_sub_consensusStack {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d) (α : ℝ) (T : ℕ) (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ)
    (s₀ : Fin N × Fin d → ℝ) :
    dliInnerRun G P α T u s₀ - consensusStack N (assembleVec P u) =
      (stackedSystemMat G P α ^ T) *ᵥ (s₀ - consensusStack N (assembleVec P u)) := by
  induction T with
  | zero => simp [dliInnerRun_def]
  | succ T ih =>
    rw [dliInnerRun_def, Function.iterate_succ_apply', ← dliInnerRun_def,
      dliStackedStep_sub_consensusStack, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Outer-step error propagation under warm start $\mathbf s^{k+1,0} = \mathbf s^{k,T}$
(`eq:warmstart`, `eq:error_outer`):
$\mathbf e^{k+1,0} = \mathbf e^{k,T} - (\mathbf 1_N \otimes \Delta u^k)$. -/
theorem outer_error_warmstart (N : ℕ) {d : ℕ} (s_T : Fin N × Fin d → ℝ)
    (u_curr u_next : Fin d → ℝ) :
    s_T - consensusStack N u_next =
      (s_T - consensusStack N u_curr) - consensusStack N (u_next - u_curr) := by
  ext ⟨i, l⟩
  simp only [consensusStack_def, Pi.sub_apply]
  ring

end Papers.arxiv_2609_10201

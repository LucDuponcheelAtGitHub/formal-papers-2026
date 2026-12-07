module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Tom Needham, Nathan
   Willey, "Certifiably Correct Fréchet Means in Orbit Spaces", arXiv:2610.24191 (v2),
   https://arxiv.org/abs/2610.24191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2610_24191.Synchronization

import Mathlib.Analysis.Convex.Combination

/-!
# Fréchet Mean Semidefinite Relaxation, Tightness, and Minimax Dual Program

This file formalizes the Fréchet mean semidefinite program (SDP), SDP tightness, the minimax
group-block dual program, and explicit weak duality from Section 4.2 (`Relaxations.tex`) and
Appendix A (`Appendix.tex`) of Mixon, Needham, and Willey,
*Certifiably Correct Fréchet Means in Orbit Spaces* (`arXiv:2610.24191v2`), under standard Lean
axioms:

* The primal Fréchet mean SDP (`IsFrechetSDPFeasible`), upper-triangular equivalence
  (`isFrechetSDPFeasible_iff_lt`), and tuple block embeddings `tupleBlockMatrix`.
* SDP tightness (`max_syncBlockObjective_of_isFrechetSDPOptimal_tupleBlockMatrix`,
  `isFrechetMeanMetric_of_isFrechetSDPOptimal_tupleBlockMatrix`,
  `isFrechetMeanMetric_of_isFrechetSDPOptimal_allOnesBlockId`).
* The minimax group-block dual (`DualGroupBlockSet`, `frechetSDPDualObj`,
  `IsFrechetSDPDualFeasible`), symmetric block decomposition (`UpperPair`,
  `upperPairGroupMatrix`, `frechetSDPDualObj_eq_trace_add_two_sum`), and explicit weak duality
  (`frechetSDP_weak_duality_of_mem`, `frechetSDP_weak_duality`).

## Main declarations

* `IsFrechetSDPFeasible`, `tupleBlockMatrix`,
  `max_syncBlockObjective_of_isFrechetSDPOptimal_tupleBlockMatrix`,
  `isFrechetMeanMetric_of_isFrechetSDPOptimal_tupleBlockMatrix`,
  `isFrechetMeanMetric_of_isFrechetSDPOptimal_allOnesBlockId`
* `DualGroupBlockSet`, `IsFrechetSDPDualFeasible`, `frechetSDPDualObj`, `UpperPair`,
  `upperPairGroupMatrix`, `frechetSDPDualObj_eq_trace_add_two_sum`,
  `frechetSDP_weak_duality_of_mem`, `frechetSDP_weak_duality`

## Source correspondence

* `\label{eqn:fullSDP}` and SDP tightness (`Relaxations.tex`):
  `IsFrechetSDPFeasible`, `tupleBlockMatrix`,
  `isFrechetMeanMetric_of_isFrechetSDPOptimal_tupleBlockMatrix`,
  `isFrechetMeanMetric_of_isFrechetSDPOptimal_allOnesBlockId`.
* `\label{lem.dual}`, `\label{eqn:sdp_dual}` (`Relaxations.tex`), and weak duality
  (`Appendix.tex`): `DualGroupBlockSet`, `frechetSDPDualObj`, `IsFrechetSDPDualFeasible`,
  `frechetSDPDualObj_eq_trace_add_two_sum`, `frechetSDP_weak_duality_of_mem`,
  `frechetSDP_weak_duality`.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2610_24191

open scoped Matrix Kronecker InnerProductSpace Topology

/-! ## Fréchet Mean SDP Relaxation, Tightness, and Group Block Dual Program -/

theorem orthMat_inv_coe {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    (g⁻¹).1 = g.1ᵀ := by
  change star g.1 = g.1ᵀ
  ext a b
  simp

/-- Primal feasibility for the Fréchet mean semidefinite program: $Y \succeq 0$,
$Y_{[i,i]} = I_d$ for all $i$, and $Y_{[i,j]} \in \mathrm{conv}(G)$ for all $i, j$. -/
def IsFrechetSDPFeasible {d : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) {n : ℕ}
    (Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) : Prop :=
  Y.PosSemidef ∧
    (∀ i : Fin n, blockExtract Y i i = 1) ∧
    (∀ i j : Fin n, blockExtract Y i j ∈ convexHull ℝ ((fun g : G ↦ g.1.1) '' Set.univ))

theorem isFrechetSDPFeasible_def {d : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    {n : ℕ} :
    IsFrechetSDPFeasible G (n := n) = fun Y ↦
      Y.PosSemidef ∧
        (∀ i : Fin n, blockExtract Y i i = 1) ∧
        (∀ i j : Fin n,
          blockExtract Y i j ∈ convexHull ℝ ((fun g : G ↦ g.1.1) '' Set.univ)) := by rfl

@[simp, grind =]
theorem isFrechetSDPFeasible_iff {d : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) {n : ℕ}
    (Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    IsFrechetSDPFeasible G Y ↔
      Y.PosSemidef ∧
        (∀ i : Fin n, blockExtract Y i i = 1) ∧
        (∀ i j : Fin n,
          blockExtract Y i j ∈ convexHull ℝ ((fun g : G ↦ g.1.1) '' Set.univ)) := by rfl

theorem IsFrechetSDPFeasible.posSemidef {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    {Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ} (hY : IsFrechetSDPFeasible G Y) :
    Y.PosSemidef := hY.1

theorem IsFrechetSDPFeasible.isSymm {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    {Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ} (hY : IsFrechetSDPFeasible G Y) :
    Y.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hY.1.isHermitian

private theorem transpose_mem_convexHull_group {d : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ convexHull ℝ ((fun g : G ↦ g.1.1) '' Set.univ)) :
    Mᵀ ∈ convexHull ℝ ((fun g : G ↦ g.1.1) '' Set.univ) := by
  let S : Set (Matrix (Fin d) (Fin d) ℝ) := (fun g : G ↦ g.1.1) '' Set.univ
  have hconv : Convex ℝ {A : Matrix (Fin d) (Fin d) ℝ | Aᵀ ∈ convexHull ℝ S} := by
    rintro A hA B hB a b ha hb hab
    change (a • A + b • B)ᵀ ∈ convexHull ℝ S
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul]
    exact (convex_convexHull ℝ S) hA hB ha hb hab
  refine convexHull_min (fun A hA ↦ ?_) hconv hM
  rcases hA with ⟨g, -, rfl⟩
  exact subset_convexHull ℝ S ⟨g⁻¹, Set.mem_univ _, orthMat_inv_coe g.1⟩

/-- Equivalence with the upper-triangular primal formulation: because $Y \succeq 0$ is symmetric,
$I_d \in G$, and $g \in G \implies g^\top = g^{-1} \in G$, requiring
$Y_{[i,j]} \in \mathrm{conv}(G)$ for $i < j$ is equivalent to requiring it for all $i, j$. -/
theorem isFrechetSDPFeasible_iff_lt {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    IsFrechetSDPFeasible G Y ↔
      Y.PosSemidef ∧
        (∀ i : Fin n, blockExtract Y i i = 1) ∧
        (∀ i j : Fin n, i < j →
          blockExtract Y i j ∈ convexHull ℝ ((fun g : G ↦ g.1.1) '' Set.univ)) := by
  rw [isFrechetSDPFeasible_iff]
  refine ⟨fun ⟨hpsd, hdiag, hall⟩ ↦ ⟨hpsd, hdiag, fun i j _ ↦ hall i j⟩,
    fun ⟨hpsd, hdiag, hlt⟩ ↦ ⟨hpsd, hdiag, fun i j ↦ ?_⟩⟩
  have hsymm : Y.IsSymm := Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt i j hij
  · rw [hdiag i]
    exact subset_convexHull ℝ _ ⟨1, Set.mem_univ _, rfl⟩
  · rw [blockExtract_symm_of_isSymm hsymm j i]
    exact transpose_mem_convexHull_group G (hlt j i hji)

/-- Block Gram matrix $Y_{[i,j]} = g_i^\top g_j$ associated to a group tuple
$g : \mathrm{Fin}\, n \to G$. -/
def tupleBlockMatrix {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (g : Fin n → G) : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  Matrix.of fun p q ↦ ((g p.1).1.1ᵀ * (g q.1).1.1) p.2 q.2

theorem tupleBlockMatrix_def {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (g : Fin n → G) :
    tupleBlockMatrix g = Matrix.of fun p q ↦ ((g p.1).1.1ᵀ * (g q.1).1.1) p.2 q.2 := by rfl

@[simp, grind =]
theorem tupleBlockMatrix_apply {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (g : Fin n → G) (p q : Fin n × Fin d) :
    tupleBlockMatrix g p q = ((g p.1).1.1ᵀ * (g q.1).1.1) p.2 q.2 := by rfl

@[simp]
theorem blockExtract_tupleBlockMatrix {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (g : Fin n → G) (i j : Fin n) :
    blockExtract (tupleBlockMatrix g) i j = (g i).1.1ᵀ * (g j).1.1 := by
  ext a b; simp [blockExtract_apply]

/-- Relaxation inclusion: for every $g : \mathrm{Fin}\, n \to G$, `tupleBlockMatrix g` is feasible
for the Fréchet mean SDP. -/
theorem isFrechetSDPFeasible_tupleBlockMatrix {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} (g : Fin n → G) :
    IsFrechetSDPFeasible G (tupleBlockMatrix g) := by
  refine ⟨?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · let Z : Matrix (Fin d) (Fin n × Fin d) ℝ := Matrix.of fun c q ↦ (g q.1).1.1 c q.2
    have hZZ : Zᴴ * Z = tupleBlockMatrix g := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp [Z, Matrix.mul_apply]
    rw [← hZZ]
    exact Matrix.posSemidef_conjTranspose_mul_self Z
  · rw [blockExtract_tupleBlockMatrix]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp (g i).1.2
  · rw [blockExtract_tupleBlockMatrix]
    refine subset_convexHull ℝ _ ⟨(g i)⁻¹ * g j, Set.mem_univ _, ?_⟩
    change ((g i).1⁻¹ * (g j).1).1 = (g i).1.1ᵀ * (g j).1.1
    rw [Submonoid.coe_mul, orthMat_inv_coe]

/-- Objective agreement: evaluating the SDP objective on `tupleBlockMatrix g` recovers
`syncBlockObjective`. -/
theorem frobInner_stackedDataGram_tupleBlockMatrix {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (g : Fin n → G) :
    frobInner (stackedDataGram x) (tupleBlockMatrix g) =
      syncBlockObjective x (fun i ↦ (g i).1.1) := by
  rw [frobInner_eq_sum_blockExtract, syncBlockObjective_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [blockExtract_stackedDataGram, blockExtract_tupleBlockMatrix]

@[simp]
theorem tupleBlockMatrix_ones {d n : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) :
    tupleBlockMatrix (fun _ : Fin n ↦ (1 : G)) = allOnesBlockId n d := by
  apply blockMatrix_ext
  intro i j
  simp

/-- The all-ones block identity $\mathbf{1}_n \mathbf{1}_n^\top \otimes I_d$ is always primal
feasible for the Fréchet mean SDP. -/
theorem isFrechetSDPFeasible_allOnesBlockId {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) :
    IsFrechetSDPFeasible G (allOnesBlockId n d) := by
  rw [← tupleBlockMatrix_ones G]
  exact isFrechetSDPFeasible_tupleBlockMatrix _

theorem posSemidef_allOnesBlockId (n d : ℕ) : (allOnesBlockId n d).PosSemidef :=
  (isFrechetSDPFeasible_allOnesBlockId (⊤ : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))).1

/-- SDP tightness (synchronization level): if `tupleBlockMatrix g` optimizes the Fréchet mean SDP
over `IsFrechetSDPFeasible G`, then $g$ maximizes `syncBlockObjective` over $G^n$. -/
theorem max_syncBlockObjective_of_isFrechetSDPOptimal_tupleBlockMatrix {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (g : Fin n → G)
    (hOpt : ∀ Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ, IsFrechetSDPFeasible G Y →
      frobInner (stackedDataGram x) Y ≤ frobInner (stackedDataGram x) (tupleBlockMatrix g)) :
    ∀ h : Fin n → G,
      syncBlockObjective x (fun i ↦ (h i).1.1) ≤ syncBlockObjective x (fun i ↦ (g i).1.1) := by
  intro h
  rw [← frobInner_stackedDataGram_tupleBlockMatrix, ← frobInner_stackedDataGram_tupleBlockMatrix]
  exact hOpt (tupleBlockMatrix h) (isFrechetSDPFeasible_tupleBlockMatrix h)

/-- SDP tightness (Fréchet mean level): for any compact subgroup $G \le O(d)$, if
`tupleBlockMatrix g` optimizes the Fréchet mean SDP, then the $G$-orbit of
$\frac{1}{n} \sum_{i=1}^n g_i x_i$ is a Fréchet mean of $[x_1], \dots, [x_n]$. -/
theorem isFrechetMeanMetric_of_isFrechetSDPOptimal_tupleBlockMatrix {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (hG : IsCompact (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (g : Fin n → G)
    (hOpt : ∀ Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ, IsFrechetSDPFeasible G Y →
      frobInner (stackedDataGram x) Y ≤ frobInner (stackedDataGram x) (tupleBlockMatrix g)) :
    IsFrechetMeanMetric (fun i ↦ orbitMk (orthMatSubgroup G) (x i))
      (orbitMk (orthMatSubgroup G) (euclideanMean fun i ↦ orthMatToLIE (g i).1 (x i))) :=
  isFrechetMeanMetric_of_max_syncBlockObjective hG x g
    (max_syncBlockObjective_of_isFrechetSDPOptimal_tupleBlockMatrix x g hOpt)

/-- Finite-group specialization of `isFrechetMeanMetric_of_isFrechetSDPOptimal_tupleBlockMatrix`. -/
theorem isFrechetMeanMetric_of_isFrechetSDPOptimal_tupleBlockMatrix_of_finite {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (g : Fin n → G)
    (hOpt : ∀ Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ, IsFrechetSDPFeasible G Y →
      frobInner (stackedDataGram x) Y ≤ frobInner (stackedDataGram x) (tupleBlockMatrix g)) :
    IsFrechetMeanMetric (fun i ↦ orbitMk (orthMatSubgroup G) (x i))
      (orbitMk (orthMatSubgroup G) (euclideanMean fun i ↦ orthMatToLIE (g i).1 (x i))) :=
  isFrechetMeanMetric_of_isFrechetSDPOptimal_tupleBlockMatrix
    (Set.toFinite (G : Set (Matrix.orthogonalGroup (Fin d) ℝ))).isCompact x g hOpt

/-- Identity-tuple SDP tightness: if $\mathbf{1}_n \mathbf{1}_n^\top \otimes I_d$ optimizes the
Fréchet mean SDP for compact $G \le O(d)$, then the $G$-orbit of `euclideanMean x` is a Fréchet
mean of $[x_1], \dots, [x_n]$. -/
theorem isFrechetMeanMetric_of_isFrechetSDPOptimal_allOnesBlockId {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (hG : IsCompact (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hOpt : ∀ Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ, IsFrechetSDPFeasible G Y →
      frobInner (stackedDataGram x) Y ≤ frobInner (stackedDataGram x) (allOnesBlockId n d)) :
    IsFrechetMeanMetric (fun i ↦ orbitMk (orthMatSubgroup G) (x i))
      (orbitMk (orthMatSubgroup G) (euclideanMean x)) := by
  have h := isFrechetMeanMetric_of_isFrechetSDPOptimal_tupleBlockMatrix hG x
    (fun _ : Fin n ↦ (1 : G)) (by simpa only [tupleBlockMatrix_ones] using hOpt)
  have h1 : (fun i : Fin n ↦ orthMatToLIE (1 : G).1 (x i)) = x := by
    ext i a
    simp
  rwa [h1] at h

/-- Finite-group specialization of `isFrechetMeanMetric_of_isFrechetSDPOptimal_allOnesBlockId`. -/
theorem isFrechetMeanMetric_of_isFrechetSDPOptimal_allOnesBlockId_of_finite {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hOpt : ∀ Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ, IsFrechetSDPFeasible G Y →
      frobInner (stackedDataGram x) Y ≤ frobInner (stackedDataGram x) (allOnesBlockId n d)) :
    IsFrechetMeanMetric (fun i ↦ orbitMk (orthMatSubgroup G) (x i))
      (orbitMk (orthMatSubgroup G) (euclideanMean x)) :=
  isFrechetMeanMetric_of_isFrechetSDPOptimal_allOnesBlockId
    (Set.toFinite (G : Set (Matrix.orthogonalGroup (Fin d) ℝ))).isCompact x hOpt

private theorem abs_apply_le_one_of_mem_convexHull_group {d : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ convexHull ℝ ((fun g : G ↦ g.1.1) '' Set.univ)) (a b : Fin d) :
    |M a b| ≤ 1 := by
  have hconv : Convex ℝ {A : Matrix (Fin d) (Fin d) ℝ | |A a b| ≤ 1} := by
    rintro A hA B hB u v hu hv huv
    change |u * A a b + v * B a b| ≤ 1
    calc |u * A a b + v * B a b|
        ≤ |u * A a b| + |v * B a b| := abs_add_le _ _
      _ = u * |A a b| + v * |B a b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      _ ≤ u * 1 + v * 1 := add_le_add (mul_le_mul_of_nonneg_left hA hu)
          (mul_le_mul_of_nonneg_left hB hv)
      _ = 1 := by linarith
  refine convexHull_min (fun A hA ↦ ?_) hconv hM
  rcases hA with ⟨g, -, rfl⟩
  have hcol : (g.1.1ᵀ * g.1.1) b b = 1 := by
    rw [(Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp g.1.2, Matrix.one_apply_eq]
  have hsq : g.1.1 a b ^ 2 ≤ 1 := by
    have hsum : ∑ c : Fin d, g.1.1 c b ^ 2 = 1 := by
      simpa [Matrix.mul_apply, sq] using hcol
    rw [← hsum]
    exact Finset.single_le_sum (f := fun c : Fin d ↦ g.1.1 c b ^ 2)
      (fun c _ ↦ sq_nonneg _) (Finset.mem_univ a)
  exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq)

/-- Entrywise bound $|Y_{p,q}| \le 1$ on every primal feasible matrix $Y$ of the Fréchet mean
SDP, ensuring boundedness of the primal feasible set and primal objective values. -/
theorem abs_apply_le_one_of_isFrechetSDPFeasible {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    {Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ} (hY : IsFrechetSDPFeasible G Y)
    (p q : Fin n × Fin d) :
    |Y p q| ≤ 1 := by
  simpa [blockExtract_apply] using
    abs_apply_le_one_of_mem_convexHull_group G (hY.2.2 p.1 q.1) p.2 q.2

theorem bddAbove_image_frechetSDP {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    BddAbove ((frobInner (stackedDataGram x)) '' {Y | IsFrechetSDPFeasible G Y}) := by
  refine ⟨∑ p : Fin n × Fin d, ∑ q : Fin n × Fin d, |stackedDataGram x p q|, ?_⟩
  rintro _ ⟨Y, hY, rfl⟩
  rw [frobInner_eq_sum]
  refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
  calc stackedDataGram x p q * Y p q
      ≤ |stackedDataGram x p q * Y p q| := le_abs_self _
    _ = |stackedDataGram x p q| * |Y p q| := abs_mul _ _
    _ ≤ |stackedDataGram x p q| * 1 := mul_le_mul_of_nonneg_left
        (abs_apply_le_one_of_isFrechetSDPFeasible hY p q) (abs_nonneg _)
    _ = |stackedDataGram x p q| := mul_one _

/-- The dual group-block set $\mathcal{H}$ consisting of all symmetric $n d \times n d$ matrices
$H$ with $H_{[i,i]} = I_d$ for all $i$ and $H_{[i,j]} \in G$ for all $i, j$. -/
def DualGroupBlockSet {d : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) (n : ℕ) :
    Set (Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :=
  {H | H.IsSymm ∧ (∀ i : Fin n, blockExtract H i i = 1) ∧
    (∀ i j : Fin n, blockExtract H i j ∈ (fun g : G ↦ g.1.1) '' Set.univ)}

theorem dualGroupBlockSet_def {d : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) (n : ℕ) :
    DualGroupBlockSet G n =
      {H | H.IsSymm ∧ (∀ i : Fin n, blockExtract H i i = 1) ∧
        (∀ i j : Fin n, blockExtract H i j ∈ (fun g : G ↦ g.1.1) '' Set.univ)} := by rfl

@[simp, grind =]
theorem mem_dualGroupBlockSet_iff {d n : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (H : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    H ∈ DualGroupBlockSet G n ↔
      H.IsSymm ∧ (∀ i : Fin n, blockExtract H i i = 1) ∧
        (∀ i j : Fin n, blockExtract H i j ∈ (fun g : G ↦ g.1.1) '' Set.univ) := by rfl

/-- Equivalence between `DualGroupBlockSet` and the strict upper-triangular definition ($i < j$):
since $G$ is closed under orthogonal transposition $g^\top = g^{-1}$ and contains $I_d$, checking
$H_{[i,j]} \in G$ for $i < j$ suffices. -/
theorem mem_dualGroupBlockSet_iff_lt {d n : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (H : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    H ∈ DualGroupBlockSet G n ↔
      H.IsSymm ∧ (∀ i : Fin n, blockExtract H i i = 1) ∧
        (∀ i j : Fin n, i < j → blockExtract H i j ∈ (fun g : G ↦ g.1.1) '' Set.univ) := by
  rw [mem_dualGroupBlockSet_iff]
  refine ⟨fun ⟨hs, hd, hall⟩ ↦ ⟨hs, hd, fun i j _ ↦ hall i j⟩,
    fun ⟨hs, hd, hlt⟩ ↦ ⟨hs, hd, fun i j ↦ ?_⟩⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt i j hij
  · rw [hd i]; exact ⟨1, Set.mem_univ _, rfl⟩
  · rw [blockExtract_symm_of_isSymm hs j i]
    rcases hlt j i hji with ⟨g, -, hg⟩
    exact ⟨g⁻¹, Set.mem_univ _, by rw [← hg]; exact orthMat_inv_coe g.1⟩

theorem allOnesBlockId_mem_dualGroupBlockSet {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) :
    allOnesBlockId n d ∈ DualGroupBlockSet G n :=
  ⟨isSymm_allOnesBlockId n d, fun i ↦ blockExtract_allOnesBlockId n d i i,
    fun i j ↦ ⟨1, Set.mem_univ _, (blockExtract_allOnesBlockId n d i j).symm⟩⟩

theorem dualGroupBlockSet_nonempty {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) :
    (DualGroupBlockSet G n).Nonempty :=
  ⟨allOnesBlockId n d, allOnesBlockId_mem_dualGroupBlockSet G⟩

theorem finite_dualGroupBlockSet {d : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G] (n : ℕ) :
    (DualGroupBlockSet G n).Finite := by
  let S : Set (Matrix (Fin d) (Fin d) ℝ) := (fun g : G ↦ g.1.1) '' Set.univ
  have hS : S.Finite := Set.finite_univ.image _
  have hpi : (Set.pi Set.univ fun _ : Fin n ↦ Set.pi Set.univ fun _ : Fin n ↦ S).Finite :=
    Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ hS
  refine Set.Finite.of_finite_image (f := fun H i j ↦ blockExtract H i j)
    (hpi.subset ?_) fun H₁ _ H₂ _ h ↦
      blockMatrix_ext fun i j ↦ congrFun (congrFun h i) j
  rintro _ ⟨H, hH, rfl⟩ i - j -
  exact hH.2.2 i j

/-- Dual feasibility condition $W \succeq x x^\top$ for the Fréchet mean SDP dual program. -/
def IsFrechetSDPDualFeasible {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (W : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) : Prop :=
  (W - stackedDataGram x).PosSemidef

theorem isFrechetSDPDualFeasible_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsFrechetSDPDualFeasible x = fun W ↦ (W - stackedDataGram x).PosSemidef := by rfl

@[simp, grind =]
theorem isFrechetSDPDualFeasible_iff {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (W : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    IsFrechetSDPDualFeasible x W ↔ (W - stackedDataGram x).PosSemidef := by rfl

theorem IsFrechetSDPDualFeasible.isSymm {n d : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {W : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ} (hW : IsFrechetSDPDualFeasible x W) :
    W.IsSymm := by
  have hsub : (W - stackedDataGram x).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hW.isHermitian
  have heq : W = (W - stackedDataGram x) + stackedDataGram x := (sub_add_cancel _ _).symm
  rw [heq]
  exact hsub.add (isSymm_stackedDataGram x)

theorem isFrechetSDPDualFeasible_stackedDataGram {n d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsFrechetSDPDualFeasible x (stackedDataGram x) := by
  rw [isFrechetSDPDualFeasible_iff, sub_self]
  exact (Matrix.PosSemidef.zero : (0 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ).PosSemidef)

/-- Inner maximization objective $\max_{H \in \mathcal{H}} \langle H, W \rangle_F$ of the Fréchet
mean SDP dual program. -/
noncomputable def frechetSDPDualObj {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (W : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) : ℝ :=
  sSup ((fun H ↦ frobInner H W) '' DualGroupBlockSet G n)

theorem frechetSDPDualObj_def {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) :
    frechetSDPDualObj G (n := n) =
      fun W ↦ sSup ((fun H ↦ frobInner H W) '' DualGroupBlockSet G n) := by rfl

@[simp, grind =]
theorem frechetSDPDualObj_apply {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (W : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    frechetSDPDualObj G W = sSup ((fun H ↦ frobInner H W) '' DualGroupBlockSet G n) := by rfl

theorem frechetSDPDualObj_eq_iSup_subtype {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (W : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    frechetSDPDualObj G W = ⨆ H : DualGroupBlockSet G n, frobInner H.1 W := by
  rw [frechetSDPDualObj_apply, sSup_image']

theorem le_frechetSDPDualObj {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (W : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)
    {H : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ} (hH : H ∈ DualGroupBlockSet G n) :
    frobInner H W ≤ frechetSDPDualObj G W :=
  le_csSup ((finite_dualGroupBlockSet G n).image _).bddAbove ⟨H, hH, rfl⟩

theorem frechetSDPDualObj_le_iff {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (W : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) {r : ℝ} :
    frechetSDPDualObj G W ≤ r ↔ ∀ H ∈ DualGroupBlockSet G n, frobInner H W ≤ r := by
  rw [frechetSDPDualObj_apply, csSup_le_iff ((finite_dualGroupBlockSet G n).image _).bddAbove
    ((dualGroupBlockSet_nonempty G).image _), Set.forall_mem_image]

theorem exists_mem_dualGroupBlockSet_eq_frechetSDPDualObj {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (W : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    ∃ H ∈ DualGroupBlockSet G n, frobInner H W = frechetSDPDualObj G W := by
  obtain ⟨H, hH, hmax⟩ := Set.exists_max_image (DualGroupBlockSet G n)
    (fun H ↦ frobInner H W) (finite_dualGroupBlockSet G n) (dualGroupBlockSet_nonempty G)
  refine ⟨H, hH, le_antisymm (le_frechetSDPDualObj G W hH) ?_⟩
  exact (frechetSDPDualObj_le_iff G W).mpr hmax

/-- Agreement of `frechetSDPDualObj` with `Finset.sup'` over the finite dual block set. -/
theorem frechetSDPDualObj_eq_finset_sup' {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (W : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    frechetSDPDualObj G W =
      (finite_dualGroupBlockSet G n).toFinset.sup'
        ((Set.Finite.toFinset_nonempty (finite_dualGroupBlockSet G n)).mpr
          (dualGroupBlockSet_nonempty G))
        (fun H ↦ frobInner H W) := by
  apply le_antisymm
  · rw [frechetSDPDualObj_le_iff]
    intro H hH
    exact Finset.le_sup' (fun H' ↦ frobInner H' W)
      ((Set.Finite.mem_toFinset (finite_dualGroupBlockSet G n)).mpr hH)
  · refine Finset.sup'_le _ _ fun H hH ↦ ?_
    exact le_frechetSDPDualObj G W
      ((Set.Finite.mem_toFinset (finite_dualGroupBlockSet G n)).mp hH)

/-- Strict upper-triangular index pairs $\{(i, j) \in \mathrm{Fin}\, n \times \mathrm{Fin}\, n
\mid i < j\}$, of cardinality $\binom{n}{2}$. -/
abbrev UpperPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- Symmetric off-diagonal block basis matrix
$g_\ell^{ij} = E^{ij} \otimes g_\ell + E^{ji} \otimes g_\ell^\top$. -/
def upperPairGroupMatrix {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (p : UpperPair n) (g : G) : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  Matrix.single p.1.1 p.1.2 (1 : ℝ) ⊗ₖ g.1.1 +
    Matrix.single p.1.2 p.1.1 (1 : ℝ) ⊗ₖ g.1.1ᵀ

theorem upperPairGroupMatrix_def {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (p : UpperPair n) (g : G) :
    upperPairGroupMatrix p g =
      Matrix.single p.1.1 p.1.2 (1 : ℝ) ⊗ₖ g.1.1 +
        Matrix.single p.1.2 p.1.1 (1 : ℝ) ⊗ₖ g.1.1ᵀ := by rfl

theorem isSymm_upperPairGroupMatrix {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (p : UpperPair n) (g : G) :
    (upperPairGroupMatrix p g).IsSymm := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, upperPairGroupMatrix_def, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.single_apply]
  by_cases h1 : j = p.1.1 ∧ i = p.1.2 <;> by_cases h2 : j = p.1.2 ∧ i = p.1.1 <;>
    simp [h1, h2, and_comm, add_comm]

theorem blockExtract_upperPairGroupMatrix_diag {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} (p : UpperPair n) (g : G) (i : Fin n) :
    blockExtract (upperPairGroupMatrix p g) i i = 0 := by
  have hne : p.1.1 ≠ p.1.2 := p.2.ne
  rw [upperPairGroupMatrix_def, blockExtract_add, blockExtract_kronecker, blockExtract_kronecker]
  have h1 : Matrix.single p.1.1 p.1.2 (1 : ℝ) i i = 0 := by
    simp [Matrix.single_apply]; omega
  have h2 : Matrix.single p.1.2 p.1.1 (1 : ℝ) i i = 0 := by
    simp [Matrix.single_apply]; omega
  simp [h1, h2]

theorem trace_upperPairGroupMatrix {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (p : UpperPair n) (g : G) :
    (upperPairGroupMatrix p g).trace = 0 := by
  rw [trace_eq_sum_blockExtract_trace]
  simp [blockExtract_upperPairGroupMatrix_diag]

theorem frobInner_upperPairGroupMatrix_one {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} (p : UpperPair n) (g : G) :
    frobInner (upperPairGroupMatrix p g) 1 = 0 := by
  rw [frobInner_one_right, trace_upperPairGroupMatrix]

theorem blockExtract_upperPairGroupMatrix_self {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} (p : UpperPair n) (g : G) :
    blockExtract (upperPairGroupMatrix p g) p.1.1 p.1.2 = g.1.1 := by
  have hne : p.1.1 ≠ p.1.2 := p.2.ne
  rw [upperPairGroupMatrix_def, blockExtract_add, blockExtract_kronecker, blockExtract_kronecker]
  have h2 : Matrix.single p.1.2 p.1.1 (1 : ℝ) p.1.1 p.1.2 = 0 := by simp [hne]
  simp [h2]

theorem blockExtract_upperPairGroupMatrix_of_lt_ne {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} (p q : UpperPair n) (hpq : p ≠ q) (g : G) :
    blockExtract (upperPairGroupMatrix p g) q.1.1 q.1.2 = 0 := by
  rw [upperPairGroupMatrix_def, blockExtract_add, blockExtract_kronecker, blockExtract_kronecker]
  have h1 : Matrix.single p.1.1 p.1.2 (1 : ℝ) q.1.1 q.1.2 = 0 := by
    simp only [Matrix.single_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
    intro h1 h2
    exact hpq (Subtype.ext (Prod.ext h1 h2))
  have h2 : Matrix.single p.1.2 p.1.1 (1 : ℝ) q.1.1 q.1.2 = 0 := by
    have hp : p.1.1 < p.1.2 := p.2
    have hq : q.1.1 < q.1.2 := q.2
    simp only [Matrix.single_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    omega
  simp [h1, h2]

theorem frobInner_upperPairGroupMatrix_left {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} (p : UpperPair n) (g : G)
    (M : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    frobInner (upperPairGroupMatrix p g) M =
      frobInner g.1.1 (blockExtract M p.1.1 p.1.2) +
        frobInner g.1.1ᵀ (blockExtract M p.1.2 p.1.1) := by
  have hsingle : ∀ (r c : Fin n) (B : Matrix (Fin d) (Fin d) ℝ),
      frobInner (Matrix.single r c (1 : ℝ) ⊗ₖ B) M = frobInner B (blockExtract M r c) := by
    intro r c B
    rw [frobInner_eq_sum_blockExtract]
    simp only [blockExtract_kronecker, Matrix.single_apply]
    rw [Finset.sum_eq_single r, Finset.sum_eq_single c]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hc; exact absurd (Finset.mem_univ c) hc
    · intro i _ hi; simp [hi.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  rw [upperPairGroupMatrix_def, frobInner_add_left, hsingle, hsingle]

theorem frobInner_upperPairGroupMatrix_of_isSymm {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} (p : UpperPair n) (g : G)
    {M : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ} (hM : M.IsSymm) :
    frobInner (upperPairGroupMatrix p g) M =
      2 * frobInner g.1.1 (blockExtract M p.1.1 p.1.2) := by
  rw [frobInner_upperPairGroupMatrix_left, blockExtract_symm_of_isSymm hM p.1.1 p.1.2,
    frobInner_transpose]
  ring

theorem frobInner_symm_block_decomp {n d : ℕ}
    {A B : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    frobInner A B =
      (∑ i : Fin n, frobInner (blockExtract A i i) (blockExtract B i i)) +
        2 * ∑ p : UpperPair n,
          frobInner (blockExtract A p.1.1 p.1.2) (blockExtract B p.1.1 p.1.2) := by
  rw [frobInner_eq_sum_blockExtract]
  let f : Fin n × Fin n → ℝ :=
    fun q ↦ frobInner (blockExtract A q.1 q.2) (blockExtract B q.1 q.2)
  change (∑ i : Fin n, ∑ j : Fin n, f (i, j)) =
    (∑ i : Fin n, f (i, i)) + 2 * ∑ p : UpperPair n, f p.1
  rw [← Fintype.sum_prod_type]
  have hpart : (Finset.univ : Finset (Fin n × Fin n)) =
      Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1 = q.2) ∪
        (Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2) ∪
          Finset.univ.filter (fun q : Fin n × Fin n ↦ q.2 < q.1)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Or.inr (Or.inl hij)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hji)
  have hdisj₁ : Disjoint (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 = q.2)
      (Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2) ∪
        Finset.univ.filter (fun q : Fin n × Fin n ↦ q.2 < q.1)) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hdisj₂ : Disjoint (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2)
      (Finset.univ.filter fun q : Fin n × Fin n ↦ q.2 < q.1) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hpart, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂]
  have hdiag : (∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1 = q.2), f q) =
      ∑ i : Fin n, f (i, i) := by
    refine Finset.sum_bij (fun q _ ↦ q.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ (rfl : i₁ = i₂)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext rfl (h₁.symm.trans h₂)
    · intro i _; exact ⟨(i, i), by simp, rfl⟩
    · rintro ⟨i, j⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      subst h; rfl
  have hup : (∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2), f q) =
      ∑ p : UpperPair n, f p.1 :=
    Finset.sum_subtype _ (fun _ ↦ by simp) f
  have hlow : (∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦ q.2 < q.1), f q) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2), f q := by
    refine Finset.sum_bij (fun q _ ↦ (q.2, q.1)) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      exact h
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      injection h with h1 h2
      exact Prod.ext h2 h1
    · rintro ⟨i, j⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact ⟨(j, i), by simp [h], rfl⟩
    · rintro ⟨i, j⟩ _
      dsimp [f]
      rw [blockExtract_symm_of_isSymm hA j i, blockExtract_symm_of_isSymm hB j i,
        frobInner_transpose]
  rw [hdiag, hlow, hup]
  ring

theorem isSymm_sum {α ι : Type*} (s : Finset α) (f : α → Matrix ι ι ℝ)
    (hf : ∀ a ∈ s, (f a).IsSymm) : (∑ a ∈ s, f a).IsSymm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Assemble an element of `DualGroupBlockSet G n` from arbitrary group elements assigned to
strictly upper-triangular index pairs. -/
def mkDualGroupBlockMatrix {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (g : UpperPair n → G) : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  1 + ∑ p : UpperPair n, upperPairGroupMatrix p (g p)

theorem mkDualGroupBlockMatrix_def {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (g : UpperPair n → G) :
    mkDualGroupBlockMatrix g = 1 + ∑ p : UpperPair n, upperPairGroupMatrix p (g p) := by rfl

theorem mkDualGroupBlockMatrix_mem {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} (g : UpperPair n → G) :
    mkDualGroupBlockMatrix g ∈ DualGroupBlockSet G n := by
  rw [mem_dualGroupBlockSet_iff_lt]
  refine ⟨?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · exact Matrix.isSymm_one.add (isSymm_sum _ _ fun p _ ↦ isSymm_upperPairGroupMatrix p (g p))
  · simp [mkDualGroupBlockMatrix_def, blockExtract_sum, blockExtract_upperPairGroupMatrix_diag]
  · let q : UpperPair n := ⟨(i, j), hij⟩
    have hblk : blockExtract (mkDualGroupBlockMatrix g) i j = (g q).1.1 := by
      rw [mkDualGroupBlockMatrix_def, blockExtract_add, blockExtract_one_of_ne hij.ne, zero_add,
        blockExtract_sum, Finset.sum_eq_single q]
      · exact blockExtract_upperPairGroupMatrix_self q (g q)
      · intro p _ hpq
        exact blockExtract_upperPairGroupMatrix_of_lt_ne p q hpq (g p)
      · intro hq; exact absurd (Finset.mem_univ q) hq
    rw [hblk]
    exact ⟨g q, Set.mem_univ _, rfl⟩

theorem blockExtract_mkDualGroupBlockMatrix_lt {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} (g : UpperPair n → G) (p : UpperPair n) :
    blockExtract (mkDualGroupBlockMatrix g) p.1.1 p.1.2 = (g p).1.1 := by
  rw [mkDualGroupBlockMatrix_def, blockExtract_add, blockExtract_one_of_ne p.2.ne, zero_add,
    blockExtract_sum, Finset.sum_eq_single p]
  · exact blockExtract_upperPairGroupMatrix_self p (g p)
  · intro p' _ hp'; exact blockExtract_upperPairGroupMatrix_of_lt_ne p' p hp' (g p')
  · intro hp; exact absurd (Finset.mem_univ p) hp

/-- Explicit blockwise formula for the dual objective
$\max_{H \in \mathcal{H}} \langle H, W \rangle_F$ at any symmetric matrix $W$. -/
theorem frechetSDPDualObj_eq_trace_add_two_sum {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    {W : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ} (hW : W.IsSymm) :
    frechetSDPDualObj G W =
      W.trace + 2 * ∑ p : UpperPair n, ⨆ g : G, frobInner g.1.1 (blockExtract W p.1.1 p.1.2) := by
  apply le_antisymm
  · rw [frechetSDPDualObj_le_iff]
    intro H hH
    rw [frobInner_symm_block_decomp hH.1 hW, trace_eq_sum_blockExtract_trace W]
    have hdiag : ∑ i : Fin n, frobInner (blockExtract H i i) (blockExtract W i i) =
        ∑ i : Fin n, (blockExtract W i i).trace := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hH.2.1 i, frobInner_one_left]
    rw [hdiag]
    refine add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_)
      (by norm_num : (0 : ℝ) ≤ 2)) _
    rcases hH.2.2 p.1.1 p.1.2 with ⟨g, -, hg⟩
    rw [← hg]
    let φ : G → ℝ := fun g' ↦ frobInner g'.1.1 (blockExtract W p.1.1 p.1.2)
    exact le_ciSup (f := φ) (Set.toFinite (Set.range φ)).bddAbove g
  · have hex : ∀ p : UpperPair n, ∃ g : G,
        frobInner g.1.1 (blockExtract W p.1.1 p.1.2) =
          ⨆ g' : G, frobInner g'.1.1 (blockExtract W p.1.1 p.1.2) := fun p ↦ by
      let φ : G → ℝ := fun g' ↦ frobInner g'.1.1 (blockExtract W p.1.1 p.1.2)
      obtain ⟨g, -, hg⟩ := Set.exists_max_image Set.univ φ Set.finite_univ ⟨1, Set.mem_univ 1⟩
      exact ⟨g, le_antisymm
        (le_ciSup (f := φ) (Set.toFinite (Set.range φ)).bddAbove g)
        (ciSup_le fun g' ↦ hg g' (Set.mem_univ g'))⟩
    choose gStar hgStar using hex
    let H := mkDualGroupBlockMatrix gStar
    have hH : H ∈ DualGroupBlockSet G n := mkDualGroupBlockMatrix_mem gStar
    refine (le_of_eq ?_).trans (le_frechetSDPDualObj G W hH)
    rw [frobInner_symm_block_decomp hH.1 hW, trace_eq_sum_blockExtract_trace W]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hH.2.1 i, frobInner_one_left]
    · congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [blockExtract_mkDualGroupBlockMatrix_lt, hgStar p]

/-- Convex-hull upper bound on block Frobenius inner products: if every $g \in G$ satisfies
$\langle g, B \rangle_F \le r$, then every $M \in \mathrm{conv}(G)$ satisfies
$\langle M, B \rangle_F \le r$. -/
theorem frobInner_le_of_mem_convexHull_group {d : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    {M B : Matrix (Fin d) (Fin d) ℝ} {r : ℝ}
    (hM : M ∈ convexHull ℝ ((fun g : G ↦ g.1.1) '' Set.univ))
    (hG : ∀ g : G, frobInner g.1.1 B ≤ r) :
    frobInner M B ≤ r := by
  have hconv : Convex ℝ {A : Matrix (Fin d) (Fin d) ℝ | frobInner A B ≤ r} := by
    rintro A₁ hA₁ A₂ hA₂ a b ha hb hab
    change frobInner (a • A₁ + b • A₂) B ≤ r
    rw [frobInner_add_left, frobInner_smul_left, frobInner_smul_left]
    calc a * frobInner A₁ B + b * frobInner A₂ B
        ≤ a * r + b * r :=
          add_le_add (mul_le_mul_of_nonneg_left hA₁ ha) (mul_le_mul_of_nonneg_left hA₂ hb)
      _ = r := by rw [← add_mul, hab, one_mul]
  refine convexHull_min (fun A hA ↦ ?_) hconv hM
  rcases hA with ⟨g, -, rfl⟩
  exact hG g

/-- Explicit weak duality at individual feasible points: for any primal feasible $Y$ and dual
feasible $W \succeq x x^\top$, $\langle x x^\top, Y \rangle_F \le \max_{H \in \mathcal{H}}
\langle H, W \rangle_F$. -/
theorem frechetSDP_weak_duality_of_mem {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {Y W : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ}
    (hY : IsFrechetSDPFeasible G Y) (hW : IsFrechetSDPDualFeasible x W) :
    frobInner (stackedDataGram x) Y ≤ frechetSDPDualObj G W := by
  have hdiff_nn : 0 ≤ frobInner Y (W - stackedDataGram x) :=
    frobInner_nonneg_of_posSemidef hY.posSemidef hW
  have hYW : frobInner (stackedDataGram x) Y ≤ frobInner Y W := by
    rw [frobInner_sub_right, frobInner_comm Y (stackedDataGram x)] at hdiff_nn
    linarith
  refine hYW.trans ?_
  rw [frobInner_symm_block_decomp hY.isSymm hW.isSymm,
    frechetSDPDualObj_eq_trace_add_two_sum G hW.isSymm, trace_eq_sum_blockExtract_trace W]
  have hdiag : ∑ i : Fin n, frobInner (blockExtract Y i i) (blockExtract W i i) =
      ∑ i : Fin n, (blockExtract W i i).trace := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hY.2.1 i, frobInner_one_left]
  rw [hdiag]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_)
    (by norm_num : (0 : ℝ) ≤ 2)) _
  let φ : G → ℝ := fun g' ↦ frobInner g'.1.1 (blockExtract W p.1.1 p.1.2)
  exact frobInner_le_of_mem_convexHull_group G (hY.2.2 p.1.1 p.1.2) fun g ↦
    le_ciSup (f := φ) (Set.toFinite (Set.range φ)).bddAbove g

/-- Global weak duality between the Fréchet mean SDP primal supremum and dual infimum. -/
theorem frechetSDP_weak_duality {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    sSup ((frobInner (stackedDataGram x)) '' {Y | IsFrechetSDPFeasible G Y}) ≤
      sInf (frechetSDPDualObj G '' {W | IsFrechetSDPDualFeasible x W}) := by
  have hPne : ({Y | IsFrechetSDPFeasible G Y}).Nonempty :=
    ⟨allOnesBlockId n d, isFrechetSDPFeasible_allOnesBlockId G⟩
  have hDne : ({W | IsFrechetSDPDualFeasible x W}).Nonempty :=
    ⟨stackedDataGram x, isFrechetSDPDualFeasible_stackedDataGram x⟩
  refine le_csInf (hDne.image _) ?_
  rintro _ ⟨W, hW, rfl⟩
  refine csSup_le (hPne.image _) ?_
  rintro _ ⟨Y, hY, rfl⟩
  exact frechetSDP_weak_duality_of_mem G hY hW

end Papers.arxiv_2610_24191

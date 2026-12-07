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

public import Papers.arxiv_2610_24191.Alignment
public import Papers.arxiv_2610_24191.SDPRelaxation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# SDP Optimality Certificates, Alignment Graph Laplacian, and Sign-Invariant SDP Alignment

This file formalizes the dual optimality certificates, the alignment graph Laplacian test, and the
sign-invariant SDP alignment characterization from Section 4 (`Relaxations.tex`) and Section 5
(`CaseStudy.tex`) of Mixon, Needham, and Willey,
*Certifiably Correct Fréchet Means in Orbit Spaces* (`arXiv:2610.24191v2`), under standard Lean
axioms:

* Dual optimality certificate (`isFrechetSDPOptimal_allOnesBlockId_of_certificate`,
  `isFrechetMeanMetric_of_sdp_certificate`, `isFrechetMeanMetric_of_sdp_certificate_of_finite`)
  certifying when the orbit of the Euclidean mean is a Fréchet mean.
* Signed adjacency matrix `signedAdjMatrix`, alignment graph Laplacian `alignmentLaplacian`, and
  positive-semidefiniteness certificate (`isFrechetMeanMetric_of_posSemidef_alignmentLaplacian`),
  together with nonnegativity under pairwise alignment (`signedAdjMatrix_nonneg_iff_orbitDist_eq`,
  `posSemidef_alignmentLaplacian_of_signedAdjMatrix_nonneg`).
* Sign-invariant Gram SDP (`signGramMatrix`, `IsSignSDPFeasible`, `allOnesMatrix`,
  `signGramLaplacian`, `IsSDPAligned`) and both directions of the Bandeira–Boumal–Singer SDP
  alignment theorem (`isSignSDPOptimal_allOnesMatrix_iff_isSDPAligned`), plus
  `IsSDPAligned.isFrechetMeanMetric` and `IsAlignedFamily.isSDPAligned`.

## Main declarations

* `isFrechetSDPOptimal_allOnesBlockId_of_certificate`, `isFrechetMeanMetric_of_sdp_certificate`,
  `isFrechetMeanMetric_of_sdp_certificate_of_finite`
* `trace_lt_dim_of_orthMat_ne_one`, `signedAdjMatrix`, `alignmentLaplacian`,
  `dotProduct_laplacian_mulVec_eq`, `posSemidef_kronecker_one`,
  `isFrechetMeanMetric_of_posSemidef_alignmentLaplacian`, `signedAdjMatrix_nonneg_iff_orbitDist_eq`,
  `posSemidef_alignmentLaplacian_of_signedAdjMatrix_nonneg`
* `signGramMatrix`, `IsSignSDPFeasible`, `allOnesMatrix`, `signGramLaplacian`, `IsSDPAligned`,
  `isSignSDPOptimal_allOnesMatrix_iff_isSDPAligned`, `orthSignSubgroup`,
  `orthMatSubgroup_orthSignSubgroup`, `IsSDPAligned.isFrechetMeanMetric`,
  `IsAlignedFamily.isSDPAligned`

## Source correspondence

* `\label{thm:sdp_cert}`, `\label{eqn:sdp_cert}` (`Relaxations.tex:235-266`):
  `isFrechetSDPOptimal_allOnesBlockId_of_certificate`, `isFrechetMeanMetric_of_sdp_certificate`,
  `isFrechetMeanMetric_of_sdp_certificate_of_finite`.
* `\label{cor:alignment_L}` and alignment remark (`Relaxations.tex:285-335`):
  `signedAdjMatrix`, `alignmentLaplacian`, `isFrechetMeanMetric_of_posSemidef_alignmentLaplacian`,
  `signedAdjMatrix_nonneg_iff_orbitDist_eq`,
  `posSemidef_alignmentLaplacian_of_signedAdjMatrix_nonneg`.
* `\label{prop:sdp_aligned}` (`Relaxations.tex:415-421`) and Section 5 (`CaseStudy.tex:5-6`):
  `signGramMatrix`, `IsSignSDPFeasible`, `allOnesMatrix`, `signGramLaplacian`, `IsSDPAligned`,
  `isSignSDPOptimal_allOnesMatrix_iff_isSDPAligned`, `IsSDPAligned.isFrechetMeanMetric`,
  `IsAlignedFamily.isSDPAligned`.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2610_24191

open scoped Matrix Kronecker InnerProductSpace Topology

/-! ## Dual Optimality Certificate and Alignment Graph Laplacian -/

/-- Dual optimality certificate for the Fréchet mean SDP: if $W \succeq x x^\top$ maximizes
$\langle \cdot, W_{[ij]} \rangle_F$ over $g \in G$ at $I_d$ for all $i < j$ and satisfies
$\langle \mathbf{1}\mathbf{1}^\top \otimes I_d, W \rangle_F =
\langle \mathbf{1}\mathbf{1}^\top \otimes I_d, x x^\top \rangle_F$,
then $\mathbf{1}\mathbf{1}^\top \otimes I_d$ is SDP optimal. -/
theorem isFrechetSDPOptimal_allOnesBlockId_of_certificate {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {W : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ}
    (hW : IsFrechetSDPDualFeasible x W)
    (hmax : ∀ i j : Fin n, i < j →
      ∀ g : G, frobInner g.1.1 (blockExtract W i j) ≤ frobInner (1 : Matrix (Fin d) (Fin d) ℝ)
        (blockExtract W i j))
    (heq : frobInner (allOnesBlockId n d) W = frobInner (allOnesBlockId n d) (stackedDataGram x)) :
    ∀ Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ, IsFrechetSDPFeasible G Y →
      frobInner (stackedDataGram x) Y ≤ frobInner (stackedDataGram x) (allOnesBlockId n d) := by
  intro Y hY
  obtain ⟨hYpsd, hYdiag, hYconv⟩ := (isFrechetSDPFeasible_iff G Y).mp hY
  have hYsymm : Y.IsSymm := Matrix.isHermitian_iff_isSymm.mp hYpsd.isHermitian
  have hWpsd : (W - stackedDataGram x).PosSemidef := (isFrechetSDPDualFeasible_iff x W).mp hW
  have hWsymm : W.IsSymm := hW.isSymm
  have hdiff_nn : 0 ≤ frobInner Y (W - stackedDataGram x) :=
    frobInner_nonneg_of_posSemidef hYpsd hWpsd
  have hYW : frobInner (stackedDataGram x) Y ≤ frobInner Y W := by
    rw [frobInner_sub_right, frobInner_comm Y (stackedDataGram x)] at hdiff_nn
    linarith
  have hY_le_one : frobInner Y W ≤ frobInner (allOnesBlockId n d) W := by
    rw [frobInner_symm_block_decomp hYsymm hWsymm,
      frobInner_symm_block_decomp (isSymm_allOnesBlockId n d) hWsymm]
    have hdiag : ∑ i : Fin n, frobInner (blockExtract Y i i) (blockExtract W i i) =
        ∑ i : Fin n, frobInner (blockExtract (allOnesBlockId n d) i i) (blockExtract W i i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hYdiag i, blockExtract_allOnesBlockId]
    rw [hdiag]
    gcongr
    rw [blockExtract_allOnesBlockId]
    exact frobInner_le_of_mem_convexHull_group G (hYconv _ _) (hmax _ _ ‹UpperPair n›.2)
  rw [frobInner_comm (allOnesBlockId n d) (stackedDataGram x)] at heq
  exact hYW.trans (hY_le_one.trans heq.le)

/-- Dual optimality certificate (Fréchet mean theorem): if $W$ satisfies the three dual certificate
conditions for compact $G \le O(d)$, then the $G$-orbit of `euclideanMean x` is a Fréchet mean of
$[x_1], \dots, [x_n]$ in $\mathbb{R}^d / G$. -/
theorem isFrechetMeanMetric_of_sdp_certificate {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (hG : IsCompact (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {W : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ}
    (hW : IsFrechetSDPDualFeasible x W)
    (hmax : ∀ i j : Fin n, i < j →
      ∀ g : G, frobInner g.1.1 (blockExtract W i j) ≤ frobInner (1 : Matrix (Fin d) (Fin d) ℝ)
        (blockExtract W i j))
    (heq : frobInner (allOnesBlockId n d) W = frobInner (allOnesBlockId n d) (stackedDataGram x)) :
    IsFrechetMeanMetric (fun i ↦ orbitMk (orthMatSubgroup G) (x i))
      (orbitMk (orthMatSubgroup G) (euclideanMean x)) :=
  isFrechetMeanMetric_of_isFrechetSDPOptimal_allOnesBlockId hG x
    (isFrechetSDPOptimal_allOnesBlockId_of_certificate G x hW hmax heq)

/-- Finite-group specialization of `isFrechetMeanMetric_of_sdp_certificate`. -/
theorem isFrechetMeanMetric_of_sdp_certificate_of_finite {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {W : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ}
    (hW : IsFrechetSDPDualFeasible x W)
    (hmax : ∀ i j : Fin n, i < j →
      ∀ g : G, frobInner g.1.1 (blockExtract W i j) ≤ frobInner (1 : Matrix (Fin d) (Fin d) ℝ)
        (blockExtract W i j))
    (heq : frobInner (allOnesBlockId n d) W = frobInner (allOnesBlockId n d) (stackedDataGram x)) :
    IsFrechetMeanMetric (fun i ↦ orbitMk (orthMatSubgroup G) (x i))
      (orbitMk (orthMatSubgroup G) (euclideanMean x)) :=
  isFrechetMeanMetric_of_sdp_certificate
    (Set.toFinite (G : Set (Matrix.orthogonalGroup (Fin d) ℝ))).isCompact x hW hmax heq

/-- For every non-identity orthogonal matrix $g \in O(d) \setminus \{I_d\}$,
$\mathrm{Tr}(g) < d$. -/
theorem trace_lt_dim_of_orthMat_ne_one {d : ℕ} {g : Matrix.orthogonalGroup (Fin d) ℝ}
    (hg : g ≠ 1) : g.1.trace < (d : ℝ) := by
  have hcol : ∀ j : Fin d, ∑ i : Fin d, g.1 i j ^ 2 = 1 := fun j ↦ by
    have h1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp g.2
    have hjj := congrFun (congrFun h1 j) j
    simpa [Matrix.mul_apply, sq] using hjj
  have hdiag_le : ∀ j : Fin d, g.1 j j ≤ 1 := fun j ↦ by
    have hsq : g.1 j j ^ 2 ≤ 1 := by
      rw [← hcol j]
      exact Finset.single_le_sum (f := fun i : Fin d ↦ g.1 i j ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ j)
    nlinarith
  have hex_lt : ∃ j : Fin d, g.1 j j < 1 := by
    by_contra hnot
    push Not at hnot
    have hdiag_eq : ∀ j : Fin d, g.1 j j = 1 := fun j ↦ le_antisymm (hdiag_le j) (hnot j)
    apply hg
    apply Subtype.ext
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hdiag_eq i]
    · have hsum_off : g.1 j j ^ 2 + g.1 i j ^ 2 ≤ 1 := by
        have hsum := Finset.add_sum_erase (s := Finset.univ)
          (f := fun k : Fin d ↦ g.1 k j ^ 2) (Finset.mem_univ j)
        have hle' := Finset.single_le_sum (f := fun k : Fin d ↦ g.1 k j ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
        linarith [hcol j]
      rw [hdiag_eq j, one_pow] at hsum_off
      have hsq0 : g.1 i j ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      simp [hij, sq_eq_zero_iff.mp hsq0]
  obtain ⟨j₀, hj₀⟩ := hex_lt
  change ∑ j : Fin d, g.1 j j < (d : ℝ)
  have hd : (d : ℝ) = ∑ _j : Fin d, (1 : ℝ) := by simp
  rw [hd]
  exact Finset.sum_lt_sum (fun j _ ↦ hdiag_le j) ⟨j₀, Finset.mem_univ j₀, hj₀⟩

/-- Signed adjacency matrix
$A_{ij} = \min_{g \in G \setminus \{I_d\}}
\frac{\langle x_i, x_j \rangle - \langle x_i, g x_j \rangle}{d - \mathrm{Tr}(g)}$
for a finite nontrivial subgroup $G \le O(d)$. -/
noncomputable def signedAdjMatrix {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ⨅ g : {g : G // g ≠ 1},
      (⟪x i, x j⟫_ℝ - ⟪x i, orthMatToLIE g.1.1 (x j)⟫_ℝ) / ((d : ℝ) - g.1.1.1.trace)

theorem signedAdjMatrix_def {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    signedAdjMatrix G x = Matrix.of fun i j ↦
      ⨅ g : {g : G // g ≠ 1},
        (⟪x i, x j⟫_ℝ - ⟪x i, orthMatToLIE g.1.1 (x j)⟫_ℝ) / ((d : ℝ) - g.1.1.1.trace) := by rfl

@[simp, grind =]
theorem signedAdjMatrix_apply {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    signedAdjMatrix G x i j =
      ⨅ g : {g : G // g ≠ 1},
        (⟪x i, x j⟫_ℝ - ⟪x i, orthMatToLIE g.1.1 (x j)⟫_ℝ) / ((d : ℝ) - g.1.1.1.trace) := by rfl

theorem isSymm_signedAdjMatrix {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (signedAdjMatrix G x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, signedAdjMatrix_apply]
  let inv : {g : G // g ≠ 1} ≃ {g : G // g ≠ 1} :=
    { toFun := fun g ↦ ⟨g.1⁻¹, fun h ↦ g.2 (inv_eq_one.mp h)⟩
      invFun := fun g ↦ ⟨g.1⁻¹, fun h ↦ g.2 (inv_eq_one.mp h)⟩
      left_inv := fun g ↦ Subtype.ext (inv_inv g.1)
      right_inv := fun g ↦ Subtype.ext (inv_inv g.1) }
  rw [← inv.iInf_comp]
  refine iInf_congr fun g ↦ ?_
  dsimp [inv]
  have htr : ((g.1.1⁻¹).1).trace = g.1.1.1.trace := by
    have hcoe : (g.1.1⁻¹).1 = g.1.1.1ᵀ := orthMat_inv_coe g.1.1
    rw [hcoe, Matrix.trace_transpose]
  have hip : ⟪x j, orthMatToLIE (g.1.1⁻¹) (x i)⟫_ℝ = ⟪x i, orthMatToLIE g.1.1 (x j)⟫_ℝ := by
    rw [orthMatToLIE_inv, ← LinearIsometryEquiv.inner_map_eq_flip, real_inner_comm]
  change (⟪x j, x i⟫_ℝ - ⟪x j, orthMatToLIE (g.1.1⁻¹) (x i)⟫_ℝ) /
      ((d : ℝ) - ((g.1.1⁻¹).1).trace) =
    (⟪x i, x j⟫_ℝ - ⟪x i, orthMatToLIE g.1.1 (x j)⟫_ℝ) / ((d : ℝ) - g.1.1.1.trace)
  rw [real_inner_comm (x j) (x i), hip, htr]

/-- Alignment graph Laplacian $L = \mathrm{diag}(A \mathbf{1}) - A$ associated with the signed
adjacency matrix $A = \mathrm{signedAdjMatrix}(G, x)$. -/
noncomputable def alignmentLaplacian {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (signedAdjMatrix G x *ᵥ fun _ ↦ 1) - signedAdjMatrix G x

theorem alignmentLaplacian_def {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    alignmentLaplacian G x =
      Matrix.diagonal (signedAdjMatrix G x *ᵥ fun _ ↦ 1) - signedAdjMatrix G x := by rfl

theorem isSymm_alignmentLaplacian {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (alignmentLaplacian G x).IsSymm :=
  (Matrix.isSymm_diagonal _).sub (isSymm_signedAdjMatrix G x)

theorem alignmentLaplacian_mulVec_ones {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    alignmentLaplacian G x *ᵥ (fun _ : Fin n ↦ 1) = 0 := by
  ext i
  simp [alignmentLaplacian_def, Matrix.sub_mulVec, Matrix.mulVec_diagonal]

theorem frobInner_kronecker_one_allOnesBlockId_eq {n d : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L *ᵥ (fun _ : Fin n ↦ 1) = 0) :
    frobInner (L ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) (allOnesBlockId n d) = 0 := by
  rw [frobInner_eq_sum_blockExtract]
  have hrow : ∀ i : Fin n, ∑ j : Fin n, L i j = 0 := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun hL i
  calc ∑ i : Fin n, ∑ j : Fin n,
        frobInner (blockExtract (L ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) i j)
          (blockExtract (allOnesBlockId n d) i j)
      = ∑ i : Fin n, ∑ j : Fin n, L i j * (d : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [blockExtract_kronecker, blockExtract_allOnesBlockId, frobInner_smul_left,
          frobInner_one_left, Matrix.trace_one, Fintype.card_fin]
    _ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [← Finset.sum_mul, hrow i, zero_mul]

theorem posSemidef_kronecker_one {n d : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.PosSemidef) :
    (L ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext ⟨i, a⟩ ⟨j, b⟩
    have hLs : L.IsSymm := Matrix.isHermitian_iff_isSymm.mp hL.isHermitian
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.kroneckerMap_apply,
      Matrix.one_apply, eq_comm (a := b)]
    rw [← Matrix.transpose_apply L i j, hLs.eq]
  · have hq : star v ⬝ᵥ ((L ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v) =
        ∑ a : Fin d, (fun i : Fin n ↦ v (i, a)) ⬝ᵥ (L *ᵥ fun j : Fin n ↦ v (j, a)) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hinner : (∑ b : Fin d, (L i j * if a = b then (1 : ℝ) else 0) * v (j, b)) =
          L i j * v (j, a) := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Ne.symm hba]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      exact hinner
    rw [hq]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    simpa [star_trivial] using hL.dotProduct_mulVec_nonneg (fun i ↦ v (i, a))

/-- Graph Laplacian quadratic form identity: for symmetric $A \in \mathbb{R}^{n \times n}$,
$v^\top (\mathrm{diag}(A \mathbf{1}) - A) v =
\frac{1}{2} \sum_{i, j} A_{ij} (v_i - v_j)^2$. -/
theorem dotProduct_laplacian_mulVec_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (v : Fin n → ℝ) :
    v ⬝ᵥ ((Matrix.diagonal (A *ᵥ fun _ ↦ 1) - A) *ᵥ v) =
      (2 : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, A i j * (v i - v j) ^ 2 := by
  have hsym : ∀ i j : Fin n, A i j = A j i := fun i j ↦ by
    simpa [Matrix.IsSymm, Matrix.transpose_apply] using congrFun (congrFun hA j) i
  have h1 : v ⬝ᵥ ((Matrix.diagonal (A *ᵥ fun _ ↦ 1) - A) *ᵥ v) =
      ∑ i : Fin n, ∑ j : Fin n, A i j * (v i ^ 2 - v i * v j) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, mul_one, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i : Fin n, ∑ j : Fin n, A i j * (v j ^ 2 - v i * v j) =
      ∑ i : Fin n, ∑ j : Fin n, A i j * (v i ^ 2 - v i * v j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsym j i]
    ring
  rw [h1]
  have hsum : ∑ i : Fin n, ∑ j : Fin n, A i j * (v i - v j) ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, A i j * (v i ^ 2 - v i * v j)) +
        ∑ i : Fin n, ∑ j : Fin n, A i j * (v j ^ 2 - v i * v j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private theorem signedAdjMatrix_le {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n)
    {g : Matrix.orthogonalGroup (Fin d) ℝ} (hgG : g ∈ G) (hg1 : g ≠ 1) :
    signedAdjMatrix G x i j ≤
      (⟪x i, x j⟫_ℝ - ⟪x i, orthMatToLIE g (x j)⟫_ℝ) / ((d : ℝ) - g.1.trace) := by
  rw [signedAdjMatrix_apply]
  let f : {h : G // h ≠ 1} → ℝ := fun h ↦
    (⟪x i, x j⟫_ℝ - ⟪x i, orthMatToLIE h.1.1 (x j)⟫_ℝ) / ((d : ℝ) - h.1.1.1.trace)
  have hfin : (Set.range f).Finite := Set.finite_range f
  exact ciInf_le hfin.bddBelow ⟨⟨g, hgG⟩, fun h ↦ hg1 (congrArg Subtype.val h)⟩

/-- **Alignment Laplacian certificate**: for any finite $G \le O(d)$, if
$L = \mathrm{diag}(A \mathbf{1}) - A \succeq 0$, then the $G$-orbit of `euclideanMean x` is a
Fréchet mean of $[x_1], \dots, [x_n]$ in $\mathbb{R}^d / G$. -/
theorem isFrechetMeanMetric_of_posSemidef_alignmentLaplacian {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hL : (alignmentLaplacian G x).PosSemidef) :
    IsFrechetMeanMetric (fun i ↦ orbitMk (orthMatSubgroup G) (x i))
      (orbitMk (orthMatSubgroup G) (euclideanMean x)) := by
  let _ : Fintype G := Fintype.ofFinite G
  let W : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
    (alignmentLaplacian G x ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) + stackedDataGram x
  refine isFrechetMeanMetric_of_sdp_certificate_of_finite G x (W := W) ?_ ?_ ?_
  · rw [isFrechetSDPDualFeasible_iff, add_sub_cancel_right]
    exact posSemidef_kronecker_one hL
  · intro i j hij g
    by_cases hg : g = 1
    · subst hg; rfl
    · have hg1 : (g : Matrix.orthogonalGroup (Fin d) ℝ) ≠ 1 := fun hsub ↦ hg (Subtype.ext hsub)
      have hpos : 0 < (d : ℝ) - g.1.1.trace :=
        sub_pos.mpr (trace_lt_dim_of_orthMat_ne_one hg1)
      have hA_le := signedAdjMatrix_le G x i j g.2 hg1
      have hmul : signedAdjMatrix G x i j * ((d : ℝ) - g.1.1.trace) ≤
          ⟪x i, x j⟫_ℝ - ⟪x i, orthMatToLIE g.1 (x j)⟫_ℝ :=
        (le_div_iff₀ hpos).mp hA_le
      have hW_blk : blockExtract W i j =
          (-signedAdjMatrix G x i j) • (1 : Matrix (Fin d) (Fin d) ℝ) +
            Matrix.vecMulVec (x i).ofLp (x j).ofLp := by
        have hLij : alignmentLaplacian G x i j = -signedAdjMatrix G x i j := by
          simp [alignmentLaplacian_def, hij.ne]
        rw [blockExtract_add, blockExtract_kronecker, blockExtract_stackedDataGram, hLij]
      have hdiff : frobInner (1 : Matrix (Fin d) (Fin d) ℝ) (blockExtract W i j) -
            frobInner g.1.1 (blockExtract W i j) =
          ⟪x i, x j⟫_ℝ - ⟪x i, orthMatToLIE g.1 (x j)⟫_ℝ -
            signedAdjMatrix G x i j * ((d : ℝ) - g.1.1.trace) := by
        rw [hW_blk, frobInner_add_right, frobInner_add_right, frobInner_smul_right,
          frobInner_smul_right, frobInner_one_right, frobInner_one_right, Matrix.trace_one,
          Fintype.card_fin, frobInner_vecMulVec_right, frobInner_vecMulVec_right,
          orthMatToLIE_apply]
        have h1x : WithLp.toLp 2 ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (x j).ofLp) = x j := by
          ext a; simp
        rw [h1x]
        ring
      linarith
  · rw [frobInner_add_right, frobInner_comm (allOnesBlockId n d),
      frobInner_kronecker_one_allOnesBlockId_eq (alignmentLaplacian_mulVec_ones G x), zero_add]

theorem signedAdjMatrix_nonneg_iff_orbitDist_eq {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G] [Nontrivial G]
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    0 ≤ signedAdjMatrix G x i j ↔
      orbitDist (orthMatSubgroup G) (x i) (x j) = ‖x i - x j‖ := by
  classical
  rw [← isAligned_pair_iff, isAligned_pair_iff_forall_inner_sub_nonneg]
  have hlt : ∀ g : {g : G // g ≠ 1}, 0 < (d : ℝ) - g.1.1.1.trace := fun g ↦
    sub_pos.mpr (trace_lt_dim_of_orthMat_ne_one fun h ↦ g.2 (Subtype.ext h))
  constructor
  · intro h0 ⟨e, he⟩
    obtain ⟨g, hgG, rfl⟩ := (mem_orthMatSubgroup_iff G).mp he
    by_cases hg1 : g = 1
    · subst hg1; simp
    · have hpos : 0 < (d : ℝ) - g.1.trace := sub_pos.mpr (trace_lt_dim_of_orthMat_ne_one hg1)
      have hle : 0 ≤ (⟪x i, x j⟫_ℝ - ⟪x i, orthMatToLIE g (x j)⟫_ℝ) / ((d : ℝ) - g.1.trace) :=
        h0.trans (signedAdjMatrix_le G x i j hgG hg1)
      have hnum : 0 ≤ ⟪x i, x j⟫_ℝ - ⟪x i, orthMatToLIE g (x j)⟫_ℝ := by
        simpa using (le_div_iff₀ hpos).mp hle
      change 0 ≤ ⟪x i, x j - orthMatToLIE g (x j)⟫_ℝ
      rwa [inner_sub_right]
  · intro h0
    let _ : Nonempty {g : G // g ≠ 1} := let ⟨g, hg⟩ := exists_ne (1 : G); ⟨⟨g, hg⟩⟩
    rw [signedAdjMatrix_apply]
    refine le_ciInf fun g ↦ div_nonneg ?_ (hlt g).le
    have hmem := h0 ⟨orthMatToLIE g.1.1, (mem_orthMatSubgroup_iff G).mpr ⟨g.1.1, g.1.2, rfl⟩⟩
    change 0 ≤ ⟪x i, x j - orthMatToLIE g.1.1 (x j)⟫_ℝ at hmem
    rwa [inner_sub_right] at hmem

theorem posSemidef_alignmentLaplacian_of_signedAdjMatrix_nonneg {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hA : ∀ i j : Fin n, i ≠ j → 0 ≤ signedAdjMatrix G x i j) :
    (alignmentLaplacian G x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_alignmentLaplacian G x), fun v ↦ ?_⟩
  rw [alignmentLaplacian_def, star_trivial,
    dotProduct_laplacian_mulVec_eq (isSymm_signedAdjMatrix G x)]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  by_cases hij : i = j
  · subst hij; simp
  · exact mul_nonneg (hA i j hij) (sq_nonneg _)

/-! ## Sign-Invariant SDP Alignment (`prop:sdp_aligned` and Section 5) -/

/-- Sample Gram matrix $X^\top X \in \mathbb{R}^{n \times n}$ with entries
$\langle x_i, x_j \rangle$. -/
noncomputable def signGramMatrix {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ⟪x i, x j⟫_ℝ

theorem signGramMatrix_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    signGramMatrix x = Matrix.of fun i j ↦ ⟪x i, x j⟫_ℝ := by rfl

@[simp, grind =]
theorem signGramMatrix_apply {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    signGramMatrix x i j = ⟪x i, x j⟫_ℝ := by rfl

theorem isSymm_signGramMatrix {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (signGramMatrix x).IsSymm := by
  ext i j
  simp [real_inner_comm]

theorem posSemidef_signGramMatrix {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (signGramMatrix x).PosSemidef := by
  let M : Matrix (Fin d) (Fin n) ℝ := Matrix.of fun a i ↦ (x i).ofLp a
  have heq : Mᴴ * M = signGramMatrix x := by
    ext i j
    simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply,
      signGramMatrix_apply, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  rw [← heq]
  exact Matrix.posSemidef_conjTranspose_mul_self M

/-- Feasibility in the reduced sign-invariant Fréchet mean SDP: $Z \succeq 0$ and
$\mathrm{diag}(Z) = \mathbf{1}$. -/
def IsSignSDPFeasible {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Z.PosSemidef ∧ ∀ i : Fin n, Z i i = 1

theorem isSignSDPFeasible_def {n : ℕ} :
    IsSignSDPFeasible (n := n) = fun Z ↦ Z.PosSemidef ∧ ∀ i : Fin n, Z i i = 1 := by rfl

@[simp, grind =]
theorem isSignSDPFeasible_iff {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) :
    IsSignSDPFeasible Z ↔ Z.PosSemidef ∧ ∀ i : Fin n, Z i i = 1 := by rfl

/-- The all-ones matrix $\mathbf{1}_n \mathbf{1}_n^\top \in \mathbb{R}^{n \times n}$. -/
def allOnesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1

theorem allOnesMatrix_def (n : ℕ) :
    allOnesMatrix n = Matrix.of fun _ _ ↦ (1 : ℝ) := by rfl

@[simp, grind =]
theorem allOnesMatrix_apply (n : ℕ) (i j : Fin n) : allOnesMatrix n i j = 1 := by rfl

theorem isSignSDPFeasible_allOnesMatrix (n : ℕ) : IsSignSDPFeasible (allOnesMatrix n) := by
  refine ⟨?_, fun _ ↦ rfl⟩
  let v : Fin n → ℝ := fun _ ↦ 1
  have hv : Matrix.vecMulVec v v = allOnesMatrix n := by
    ext i j; simp [v, Matrix.vecMulVec_apply]
  rw [← hv]
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v

/-- Sign-invariant SDP alignment Laplacian $L = \mathrm{diag}(X^\top X \mathbf{1}) - X^\top X$. -/
noncomputable def signGramLaplacian {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (signGramMatrix x *ᵥ fun _ ↦ 1) - signGramMatrix x

theorem signGramLaplacian_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    signGramLaplacian x = Matrix.diagonal (signGramMatrix x *ᵥ fun _ ↦ 1) - signGramMatrix x := by
  rfl

theorem isSymm_signGramLaplacian {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (signGramLaplacian x).IsSymm :=
  (Matrix.isSymm_diagonal _).sub (isSymm_signGramMatrix x)

theorem signGramLaplacian_mulVec_ones {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    signGramLaplacian x *ᵥ (fun _ : Fin n ↦ 1) = 0 := by
  ext i
  simp [signGramLaplacian_def, Matrix.sub_mulVec, Matrix.mulVec_diagonal]

/-- A finite family $\{x_i\}_{i=1}^n \subset \mathbb{R}^d$ is *SDP aligned* (Section 5) if
$L = \mathrm{diag}(X^\top X \mathbf{1}) - X^\top X \succeq 0$. -/
def IsSDPAligned {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  (signGramLaplacian x).PosSemidef

theorem isSDPAligned_def {d n : ℕ} :
    IsSDPAligned (d := d) (n := n) = fun x ↦ (signGramLaplacian x).PosSemidef := by rfl

@[simp, grind =]
theorem isSDPAligned_iff {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsSDPAligned x ↔ (signGramLaplacian x).PosSemidef := by rfl

theorem isSDPAligned_iff_forall_dotProduct_nonneg {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsSDPAligned x ↔ ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (signGramLaplacian x *ᵥ v) := by
  rw [isSDPAligned_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ v ↦ by simpa [star_trivial] using h v,
    fun h ↦ ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_signGramLaplacian x),
      fun v ↦ by simpa [star_trivial] using h v⟩⟩

/-- Every dataset with the sign-invariance alignment property is SDP aligned. -/
theorem IsAlignedFamily.isSDPAligned {d n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) x) :
    IsSDPAligned x := by
  rw [isAlignedFamily_signGroup_iff] at hx
  rw [isSDPAligned_iff_forall_dotProduct_nonneg]
  intro v
  rw [signGramLaplacian_def, dotProduct_laplacian_mulVec_eq (isSymm_signGramMatrix x)]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (hx i j) (sq_nonneg _)

private theorem continuous_finset_sum_real {α : Type*} [Fintype α]
    (g : α → ℝ → ℝ) (hg : ∀ a : α, Continuous (g a)) :
    Continuous (fun t : ℝ ↦ ∑ a : α, g a t) := by
  classical
  suffices ∀ s : Finset α, Continuous (fun t : ℝ ↦ ∑ a ∈ s, g a t) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s has ih => simp only [Finset.sum_insert has]; exact (hg a).add ih

/-- **Proposition 4.3 (`prop:sdp_aligned`, Lemma 4.4 of Bandeira–Boumal–Singer 2017)**: the matrix
$Z = \mathbf{1}\mathbf{1}^\top$ optimizes the sign-invariant Fréchet mean SDP if and only if
$\mathrm{diag}(X^\top X \mathbf{1}) - X^\top X \succeq 0$. -/
theorem isSignSDPOptimal_allOnesMatrix_iff_isSDPAligned {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (∀ Z : Matrix (Fin n) (Fin n) ℝ, IsSignSDPFeasible Z →
      frobInner (signGramMatrix x) Z ≤ frobInner (signGramMatrix x) (allOnesMatrix n)) ↔
      IsSDPAligned x := by
  constructor
  · intro hOpt
    rw [isSDPAligned_iff_forall_dotProduct_nonneg]
    intro v
    rw [signGramLaplacian_def, dotProduct_laplacian_mulVec_eq (isSymm_signGramMatrix x)]
    have hnonneg_S : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪x i, x j⟫_ℝ * (v i - v j) ^ 2 := by
      let Z : ℝ → Matrix (Fin n) (Fin n) ℝ :=
        fun t ↦ Matrix.of fun i j ↦ Real.cos (t * (v i - v j))
      have hZfeas : ∀ t : ℝ, IsSignSDPFeasible (Z t) := fun t ↦ by
        refine ⟨?_, fun i ↦ by simp [Z]⟩
        let cVec : Fin n → ℝ := fun i ↦ Real.cos (t * v i)
        let sVec : Fin n → ℝ := fun i ↦ Real.sin (t * v i)
        have hdecomp : Z t = Matrix.vecMulVec cVec cVec + Matrix.vecMulVec sVec sVec := by
          ext i j
          simp only [Z, Matrix.of_apply, Matrix.add_apply, Matrix.vecMulVec_apply, cVec, sVec]
          rw [show t * (v i - v j) = t * v i - t * v j by ring, Real.cos_sub]
        rw [hdecomp]
        have hc : (Matrix.vecMulVec cVec cVec).PosSemidef := by
          simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star cVec
        have hs : (Matrix.vecMulVec sVec sVec).PosSemidef := by
          simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star sVec
        exact hc.add hs
      let f : ℝ → ℝ :=
        fun t ↦ ∑ i : Fin n, ∑ j : Fin n, ⟪x i, x j⟫_ℝ * (1 - Real.cos (t * (v i - v j)))
      let f' : ℝ → ℝ :=
        fun t ↦ ∑ i : Fin n, ∑ j : Fin n,
          ⟪x i, x j⟫_ℝ * ((v i - v j) * Real.sin (t * (v i - v j)))
      let f'' : ℝ → ℝ :=
        fun t ↦ ∑ i : Fin n, ∑ j : Fin n,
          ⟪x i, x j⟫_ℝ * ((v i - v j) ^ 2 * Real.cos (t * (v i - v j)))
      have hf_nn : ∀ t : ℝ, 0 ≤ f t := fun t ↦ by
        have hle := hOpt (Z t) (hZfeas t)
        have hsub : frobInner (signGramMatrix x) (allOnesMatrix n) -
            frobInner (signGramMatrix x) (Z t) = f t := by
          simp only [frobInner_eq_sum, signGramMatrix_apply, allOnesMatrix_apply, Z,
            Matrix.of_apply, mul_one, f]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        linarith
      have hf0 : f 0 = 0 := by simp [f]
      have hf'0 : f' 0 = 0 := by simp [f']
      have hf''0 : f'' 0 = ∑ i : Fin n, ∑ j : Fin n, ⟪x i, x j⟫_ℝ * (v i - v j) ^ 2 := by
        simp [f'']
      have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
        refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
        have hinner : HasDerivAt (fun s : ℝ ↦ s * (v i - v j)) (v i - v j) t := by
          simpa using (hasDerivAt_id t).mul_const (v i - v j)
        have hcos : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos (s * (v i - v j)))
            ((v i - v j) * Real.sin (t * (v i - v j))) t := by
          convert (hasDerivAt_const t (1 : ℝ)).fun_sub hinner.cos using 1
          ring
        exact hcos.const_mul _
      have hf'_deriv : ∀ t : ℝ, HasDerivAt f' (f'' t) t := fun t ↦ by
        refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
        have hinner : HasDerivAt (fun s : ℝ ↦ s * (v i - v j)) (v i - v j) t := by
          simpa using (hasDerivAt_id t).mul_const (v i - v j)
        have hsin : HasDerivAt (fun s : ℝ ↦ (v i - v j) * Real.sin (s * (v i - v j)))
            ((v i - v j) ^ 2 * Real.cos (t * (v i - v j))) t := by
          convert hinner.sin.const_mul (v i - v j) using 1
          ring
        exact hsin.const_mul _
      have hf''_cont : Continuous f'' :=
        continuous_finset_sum_real _ fun i ↦ continuous_finset_sum_real _ fun j ↦
          continuous_const.mul <| continuous_const.mul <|
            Real.continuous_cos.comp (continuous_id.mul continuous_const)
      by_contra hlt
      push Not at hlt
      rw [← hf''0] at hlt
      obtain ⟨δ, hδ0, hδ⟩ :=
        Metric.continuousAt_iff.mp hf''_cont.continuousAt (-f'' 0) (neg_pos.mpr hlt)
      let ε := δ / 2
      have hε0 : 0 < ε := half_pos hδ0
      have hneg_f'' : ∀ η ∈ Set.Icc (0 : ℝ) ε, f'' η < 0 := fun η hη ↦ by
        have hd := hδ (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hη.1]
          exact hη.2.trans_lt (half_lt_self hδ0))
        rw [Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).2]
      have hneg_f' : ∀ ξ ∈ Set.Ioc (0 : ℝ) ε, f' ξ < 0 := fun ξ hξ ↦ by
        obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope f' f'' hξ.1
          (fun z _ ↦ (hf'_deriv z).continuousAt.continuousWithinAt)
          (fun z _ ↦ hf'_deriv z)
        have hη_mem : η ∈ Set.Icc (0 : ℝ) ε := ⟨hη.1.le, hη.2.le.trans hξ.2⟩
        have hslope' : (f' ξ - f' 0) / (ξ - 0) < 0 := hslope.symm ▸ hneg_f'' η hη_mem
        rw [hf'0, sub_zero, sub_zero, div_lt_iff₀ hξ.1, zero_mul] at hslope'
        exact hslope'
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hε0
        (fun z _ ↦ (hf_deriv z).continuousAt.continuousWithinAt)
        (fun z _ ↦ hf_deriv z)
      have hslope' : (f ε - f 0) / (ε - 0) < 0 := hslope.symm ▸ hneg_f' ξ ⟨hξ.1, hξ.2.le⟩
      rw [hf0, sub_zero, sub_zero, div_lt_iff₀ hε0, zero_mul] at hslope'
      exact absurd (hf_nn ε) (not_le.mpr hslope')
    exact mul_nonneg (by norm_num) hnonneg_S
  · intro hL Z ⟨hZpsd, hZdiag⟩
    have hnn : 0 ≤ frobInner (signGramLaplacian x) Z :=
      frobInner_nonneg_of_posSemidef hL hZpsd
    have hid : frobInner (signGramLaplacian x) Z =
        frobInner (signGramMatrix x) (allOnesMatrix n) - frobInner (signGramMatrix x) Z := by
      rw [signGramLaplacian_def, frobInner_sub_left]
      have hdiag_frob : frobInner (Matrix.diagonal (signGramMatrix x *ᵥ fun _ ↦ 1)) Z =
          frobInner (signGramMatrix x) (allOnesMatrix n) := by
        rw [frobInner_eq_sum, frobInner_eq_sum]
        calc ∑ i : Fin n, ∑ j : Fin n,
              (Matrix.diagonal (signGramMatrix x *ᵥ fun _ ↦ 1)) i j * Z i j
            = ∑ i : Fin n, (signGramMatrix x *ᵥ fun _ ↦ 1) i * Z i i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [Ne.symm hji]
              · intro hi; exact absurd (Finset.mem_univ i) hi
          _ = ∑ i : Fin n, ∑ j : Fin n, signGramMatrix x i j * allOnesMatrix n i j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [hZdiag i, Matrix.mulVec, dotProduct]
      rw [hdiag_frob]
    linarith

/-- The orthogonal matrix sign subgroup $\{\pm I_d\} \le O(d)$. -/
def orthSignSubgroup (d : ℕ) : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ) where
  carrier := {1, ⟨(-1 : Matrix (Fin d) (Fin d) ℝ),
    (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr (by simp)⟩}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | ha) (rfl | hb)
    · exact Or.inl (mul_one 1)
    · exact Or.inr (by rw [one_mul]; exact hb)
    · exact Or.inr (by rw [mul_one]; exact ha)
    · refine Or.inl (Subtype.ext ?_)
      have ha' : a.1 = -1 := congrArg Subtype.val ha
      have hb' : b.1 = -1 := congrArg Subtype.val hb
      simp [ha', hb']
  inv_mem' := by
    rintro a (rfl | ha)
    · exact Or.inl inv_one
    · refine Or.inr (Subtype.ext ?_)
      have ha' : a.1 = -1 := congrArg Subtype.val ha
      change a.1ᵀ = (-1 : Matrix (Fin d) (Fin d) ℝ)
      simp [ha']

theorem mem_orthSignSubgroup_iff {d : ℕ} {g : Matrix.orthogonalGroup (Fin d) ℝ} :
    g ∈ orthSignSubgroup d ↔ g = 1 ∨ g.1 = -1 := by
  change (g = 1 ∨ g = ⟨-1, _⟩) ↔ g = 1 ∨ g.1 = -1
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (congrArg Subtype.val h)
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (Subtype.ext h)

instance instFiniteOrthSignSubgroup (d : ℕ) : Finite (orthSignSubgroup d) :=
  ((Set.finite_singleton _).insert _).to_subtype

theorem nontrivial_orthSignSubgroup {d : ℕ} (hd : 0 < d) : Nontrivial (orthSignSubgroup d) := by
  let gneg : orthSignSubgroup d :=
    ⟨⟨-1, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr (by simp)⟩, Or.inr rfl⟩
  refine ⟨⟨1, gneg, fun h ↦ ?_⟩⟩
  have h00 := congrArg (fun g : orthSignSubgroup d ↦ g.1.1 ⟨0, hd⟩ ⟨0, hd⟩) h
  norm_num [gneg] at h00

theorem orthMatSubgroup_orthSignSubgroup (d : ℕ) :
    orthMatSubgroup (orthSignSubgroup d) = signGroup (EuclideanSpace ℝ (Fin d)) := by
  ext e
  rw [mem_orthMatSubgroup_iff, mem_signGroup_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rcases mem_orthSignSubgroup_iff.mp hg with rfl | hneg
    · exact Or.inl (map_one orthMatToLIE)
    · right
      ext v i
      simp [hneg, Matrix.neg_mulVec]
  · rintro (rfl | rfl)
    · exact ⟨1, (orthSignSubgroup d).one_mem, map_one orthMatToLIE⟩
    · refine ⟨⟨-1, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr (by simp)⟩,
        mem_orthSignSubgroup_iff.mpr (Or.inr rfl), ?_⟩
      ext v i
      simp [Matrix.neg_mulVec]

/-- Every SDP-aligned family $\{x_i\}_{i=1}^n \subset \mathbb{R}^d$ certifies that the
sign-invariant orbit of the Euclidean mean is a Fréchet mean in $\mathbb{R}^d / \pm$. -/
theorem IsSDPAligned.isFrechetMeanMetric {d n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsSDPAligned x) :
    IsFrechetMeanMetric
      (fun i ↦ orbitMk (signGroup (EuclideanSpace ℝ (Fin d))) (x i))
      (orbitMk (signGroup (EuclideanSpace ℝ (Fin d))) (euclideanMean x)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [isFrechetMeanMetric_iff]
    intro m
    obtain ⟨y, rfl⟩ := orbitMk_surjective (signGroup (EuclideanSpace ℝ (Fin 0))) m
    have hy : y = euclideanMean x := Subsingleton.elim _ _
    subst hy
    exact le_rfl
  · have : Nontrivial (orthSignSubgroup d) := nontrivial_orthSignSubgroup hd
    have hL : (alignmentLaplacian (orthSignSubgroup d) x).PosSemidef := by
      have hA : signedAdjMatrix (orthSignSubgroup d) x = (d : ℝ)⁻¹ • signGramMatrix x := by
        ext i j
        rw [signedAdjMatrix_apply, Matrix.smul_apply, smul_eq_mul, signGramMatrix_apply]
        let gneg : {g : orthSignSubgroup d // g ≠ 1} :=
          ⟨⟨⟨-1, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr (by simp)⟩, Or.inr rfl⟩, by
            intro h
            have h00 := congrArg (fun g : orthSignSubgroup d ↦ g.1.1 ⟨0, hd⟩ ⟨0, hd⟩) h
            norm_num at h00⟩
        have huniq : ∀ g : {g : orthSignSubgroup d // g ≠ 1}, g = gneg := fun g ↦ by
          apply Subtype.ext
          apply Subtype.ext
          apply Subtype.ext
          rcases mem_orthSignSubgroup_iff.mp g.1.2 with h1 | hneg
          · exact absurd (Subtype.ext h1) g.2
          · exact hneg
        let _ : Unique {g : orthSignSubgroup d // g ≠ 1} := ⟨⟨gneg⟩, fun g ↦ huniq g⟩
        rw [ciInf_unique]
        have hdef : (default : {g : orthSignSubgroup d // g ≠ 1}) = gneg := huniq default
        rw [hdef]
        have htr : gneg.1.1.1.trace = -(d : ℝ) := by
          change (-1 : Matrix (Fin d) (Fin d) ℝ).trace = -(d : ℝ)
          simp
        have hip : ⟪x i, orthMatToLIE gneg.1.1 (x j)⟫_ℝ = -⟪x i, x j⟫_ℝ := by
          have hvec : orthMatToLIE gneg.1.1 (x j) = -x j := by
            ext a
            simp [gneg, Matrix.neg_mulVec]
          rw [hvec, inner_neg_right]
        rw [htr, hip]
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        field_simp [hd0]
      have hLeq : alignmentLaplacian (orthSignSubgroup d) x = (d : ℝ)⁻¹ • signGramLaplacian x := by
        rw [alignmentLaplacian_def, hA, Matrix.smul_mulVec, Matrix.diagonal_smul,
          ← smul_sub, ← signGramLaplacian_def]
      rw [hLeq]
      exact hx.smul (inv_nonneg.mpr (Nat.cast_nonneg d))
    have hFM := isFrechetMeanMetric_of_posSemidef_alignmentLaplacian (orthSignSubgroup d) x hL
    have hsub := orthMatSubgroup_orthSignSubgroup d
    rw [hsub] at hFM
    exact hFM

end Papers.arxiv_2610_24191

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

public import Papers.arxiv_2610_24191.SDPCertificates
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Normed

import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# General Spectral Relaxation and Procrustes Rounding

This file formalizes the general spectral relaxation and Procrustes rounding, the sign-invariant
spectral and semidefinite relaxations, and $k$-Fréchet mean clustering from Sections 4.1 and 4.3
(`Relaxations.tex`) and Section 6.5 (`Numerics.tex`) of Mixon, Needham, and Willey,
*Certifiably Correct Fréchet Means in Orbit Spaces* (`arXiv:2610.24191v2`), under standard Lean
axioms (the cyclic-action relaxations from Section 4.4 are in `CyclicRelaxations.lean`):

* **Section 4.1 (General Spectral Relaxation & Algorithm 1)**: `tupleTopBlock`, orthogonal
  projection rank characterization `IsOrthProjRank`, Ky Fan trace upper bound and top-$d$
  eigenvector projection attainment, synchronization approximation `syncApproxMatrix` with
  Frobenius optimality for `p < d`, stacked matrix Gramian `stackedMatrixGram` for `p ≥ d`,
  top-$d$ spectral factor `topSpectralFactor`, Procrustes SVD rounding optimality over $O(d)$, and
  monotone descent of alternating $(W, g)$ updates.
* **Section 4.3 (Sign Invariance)**: `signSyncObjective` equivalence with `syncBlockObjective`
  on `orthSignSubgroup d`, spectral relaxation and `signRound`, rank-1 feasibility equivalence for
  `IsSignSDPFeasible`, and exact objective and supremum equivalence with `eqn:fullSDP`.
* **Section 6.5 ($k$-Fréchet Mean Clustering)**: `kFrechetClusteringCost` and monotone descent
  under alternating Voronoi orbit assignment and per-cluster Fréchet mean updates.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2610_24191

open scoped Matrix Kronecker InnerProductSpace Topology

/-! ## Section 4.1: General Spectral Relaxation and Procrustes Rounding -/

/-- The top block row $[g_1 \;\dots\; g_n] \in \mathbb{R}^{d \times n d}$ associated with a
group tuple $g : \mathrm{Fin}\, n \to G$. -/
def tupleTopBlock {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (g : Fin n → G) : Matrix (Fin d) (Fin n × Fin d) ℝ :=
  Matrix.of fun r q ↦ (g q.1).1.1 r q.2

theorem tupleTopBlock_def {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (g : Fin n → G) :
    tupleTopBlock g = Matrix.of fun r q ↦ (g q.1).1.1 r q.2 := by rfl

@[simp, grind =]
theorem tupleTopBlock_apply {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (g : Fin n → G) (r : Fin d) (q : Fin n × Fin d) :
    tupleTopBlock g r q = (g q.1).1.1 r q.2 := by rfl

/-- Reformulation identity $Z^\top Z = \mathrm{tupleBlockMatrix}(g)$ for
$Z = [g_1 \;\dots\; g_n]$. -/
theorem tupleTopBlock_transpose_mul_self {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} (g : Fin n → G) :
    (tupleTopBlock g)ᵀ * tupleTopBlock g = tupleBlockMatrix g := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Matrix.mul_apply, tupleTopBlock_apply, tupleBlockMatrix_apply]

/-- Orthogonality identity $Z Z^\top = n I_d$ for $Z = [g_1 \;\dots\; g_n]$. -/
theorem tupleTopBlock_mul_transpose {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} (g : Fin n → G) :
    tupleTopBlock g * (tupleTopBlock g)ᵀ = (n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ i : Fin n,
      (∑ c : Fin d, (g i).1.1 a c * (g i).1.1 b c) = if a = b then 1 else 0 := fun i ↦ by
    have h := congrFun (congrFun
      ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp (g i).1.2) a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp only [tupleTopBlock_apply, Matrix.transpose_apply, hterm]
  simp [Matrix.one_apply]

/-- Equivalence between the block program $\sum_{i,j} \langle M_{[ij]}, g_i^\top g_j \rangle_F$
and the global Frobenius inner product $\langle M, \mathrm{tupleBlockMatrix}\, g \rangle_F$. -/
theorem frobInner_tupleBlockMatrix {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (M : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) (g : Fin n → G) :
    frobInner M (tupleBlockMatrix g) =
      ∑ i : Fin n, ∑ j : Fin n,
        frobInner (blockExtract M i j) ((g i).1.1ᵀ * (g j).1.1) := by
  rw [frobInner_eq_sum_blockExtract]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [blockExtract_tupleBlockMatrix]

/-- Symmetric part $\frac{1}{2}(M + M^\top)$ of a square real matrix. -/
noncomputable def symPart {ι : Type*} (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (2 : ℝ)⁻¹ • (M + Mᵀ)

theorem symPart_def {ι : Type*} (M : Matrix ι ι ℝ) :
    symPart M = (2 : ℝ)⁻¹ • (M + Mᵀ) := by rfl

@[simp, grind =]
theorem symPart_apply {ι : Type*} (M : Matrix ι ι ℝ) (i j : ι) :
    symPart M i j = (2 : ℝ)⁻¹ * (M i j + M j i) := by rfl

theorem isSymm_symPart {ι : Type*} (M : Matrix ι ι ℝ) : (symPart M).IsSymm := by
  ext i j
  simp [add_comm]

theorem isHermitian_symPart {ι : Type*} (M : Matrix ι ι ℝ) : (symPart M).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symPart M)

theorem isSymmetric_toEuclideanLin_symPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : (symPart M).toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_symPart M)

theorem frobInner_symPart_of_isSymm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    {P : Matrix ι ι ℝ} (hP : P.IsSymm) :
    frobInner M P = frobInner (symPart M) P := by
  rw [symPart_def, frobInner_smul_left, frobInner_add_left]
  have htr : frobInner Mᵀ P = frobInner M P := by
    rw [← frobInner_transpose Mᵀ P, Matrix.transpose_transpose, hP.eq]
  rw [htr]
  ring

private theorem toEuclideanLin_mul_eq {l m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  ext v a
  change ((A * B) *ᵥ v.ofLp) a = (A *ᵥ (B *ᵥ v.ofLp)) a
  rw [Matrix.mulVec_mulVec]

/-- Predicate asserting that $P$ is a rank-$r$ orthogonal projection matrix:
$P^2 = P$, $P^\top = P$, and $\mathrm{rank}(P) = r$. -/
def IsOrthProjRank {ι : Type*} [Fintype ι] (r : ℕ) (P : Matrix ι ι ℝ) : Prop :=
  P * P = P ∧ P.IsSymm ∧ P.rank = r

theorem isOrthProjRank_def {ι : Type*} [Fintype ι] (r : ℕ)
    (P : Matrix ι ι ℝ) :
    IsOrthProjRank r P ↔ P * P = P ∧ P.IsSymm ∧ P.rank = r := by rfl

theorem isOrthProjRank_inv_smul_tupleBlockMatrix {d n : ℕ} (hn : 0 < n)
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} (g : Fin n → G) :
    IsOrthProjRank d ((n : ℝ)⁻¹ • tupleBlockMatrix g) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let Z := tupleTopBlock g
  have hZZ : Z * Zᵀ = (n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := tupleTopBlock_mul_transpose g
  have hZTZ : Zᵀ * Z = tupleBlockMatrix g := tupleTopBlock_transpose_mul_self g
  refine ⟨?_, ?_, ?_⟩
  · calc ((n : ℝ)⁻¹ • tupleBlockMatrix g) * ((n : ℝ)⁻¹ • tupleBlockMatrix g)
        = ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) • ((Zᵀ * Z) * (Zᵀ * Z)) := by
          rw [← hZTZ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) • (Zᵀ * ((Z * Zᵀ) * Z)) := by
          simp only [Matrix.mul_assoc]
      _ = ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) •
            (Zᵀ * (((n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) * Z)) := by rw [hZZ]
      _ = ((n : ℝ)⁻¹ * (n : ℝ)⁻¹ * (n : ℝ)) • (Zᵀ * Z) := by
          rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul]
      _ = (n : ℝ)⁻¹ • tupleBlockMatrix g := by
          rw [hZTZ, show (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * (n : ℝ) = (n : ℝ)⁻¹ by field_simp [hn0]]
  · rw [← hZTZ]
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
  · let P := (n : ℝ)⁻¹ • tupleBlockMatrix g
    have hZP : Z * P = Z := by
      dsimp [P]
      rw [← hZTZ, Matrix.mul_smul, ← Matrix.mul_assoc, hZZ, Matrix.smul_mul, Matrix.one_mul,
        smul_smul, inv_mul_cancel₀ hn0, one_smul]
    have hZsurj : Function.Surjective Z.toEuclideanLin := by
      intro y
      refine ⟨((n : ℝ)⁻¹ • Zᵀ).toEuclideanLin y, ?_⟩
      change (Z.toEuclideanLin ∘ₗ ((n : ℝ)⁻¹ • Zᵀ).toEuclideanLin) y = y
      rw [← toEuclideanLin_mul_eq, Matrix.mul_smul, hZZ, smul_smul, inv_mul_cancel₀ hn0,
        one_smul]
      ext a
      simp
    have hZrange : LinearMap.range Z.toEuclideanLin = ⊤ := LinearMap.range_eq_top.mpr hZsurj
    have hrankZ : Z.rank = d := by
      rw [Matrix.rank_eq_finrank_range_toEuclideanLin, hZrange, finrank_top,
        finrank_euclideanSpace_fin]
    have hZ_comp : Z.toEuclideanLin ∘ₗ P.toEuclideanLin = Z.toEuclideanLin := by
      rw [← toEuclideanLin_mul_eq, hZP]
    have hle_top : P.rank ≤ d := by
      have hP_comp : P.toEuclideanLin = ((n : ℝ)⁻¹ • Zᵀ).toEuclideanLin ∘ₗ Z.toEuclideanLin := by
        rw [← toEuclideanLin_mul_eq, Matrix.smul_mul, hZTZ]
      rw [Matrix.rank_eq_finrank_range_toEuclideanLin, hP_comp, LinearMap.range_comp]
      exact (Submodule.finrank_map_le _ _).trans
        (by rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hrankZ])
    have htop_le : d ≤ P.rank := by
      have hmap : (LinearMap.range P.toEuclideanLin).map Z.toEuclideanLin =
          LinearMap.range Z.toEuclideanLin := by
        rw [← LinearMap.range_comp, hZ_comp]
      calc d = Z.rank := hrankZ.symm
        _ = Module.finrank ℝ (LinearMap.range Z.toEuclideanLin) :=
            Matrix.rank_eq_finrank_range_toEuclideanLin Z
        _ = Module.finrank ℝ ((LinearMap.range P.toEuclideanLin).map Z.toEuclideanLin) := by
            rw [hmap]
        _ ≤ Module.finrank ℝ (LinearMap.range P.toEuclideanLin) := Submodule.finrank_map_le _ _
        _ = P.rank := (Matrix.rank_eq_finrank_range_toEuclideanLin P).symm
    exact le_antisymm hle_top htop_le

private theorem trace_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ ι) A.toEuclideanLin = A.trace := by
  let e := EuclideanSpace.basisFun ι ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_toLin]

private theorem frobInner_vecMulVec_right_gen {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    frobInner M (Matrix.vecMulVec u.ofLp v.ofLp) =
      ⟪u, WithLp.toLp 2 (M *ᵥ v.ofLp)⟫_ℝ := by
  rw [frobInner_eq_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, RCLike.inner_apply, RCLike.conj_to_real, Matrix.mulVec,
    dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- Ky Fan upper bound for the spectral relaxation `eq.spectral relaxation`: for any rank-$r$
orthogonal projection $P$, $\langle M, P \rangle_F$ is bounded above by the sum of the top $r$
eigenvalues of $\mathrm{symPart}(M)$. -/
theorem frobInner_le_sum_top_eigenvalues_of_isOrthProjRank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m r : ℕ} (hm : Module.finrank ℝ (EuclideanSpace ℝ ι) = m)
    (M P : Matrix ι ι ℝ) (hP : IsOrthProjRank r P) :
    frobInner M P ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < r),
        (isSymmetric_toEuclideanLin_symPart M).eigenvalues hm j := by
  obtain ⟨hP2, hPs, hPr⟩ := hP
  rw [frobInner_symPart_of_isSymm M hPs]
  let S := (symPart M).toEuclideanLin
  let hS : S.IsSymmetric := isSymmetric_toEuclideanLin_symPart M
  let W := LinearMap.range P.toEuclideanLin
  have hWr : Module.finrank ℝ W = r := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hPr]
  let b := stdOrthonormalBasis ℝ W
  let u : Fin (Module.finrank ℝ W) → EuclideanSpace ℝ ι := fun j ↦ (b j).1
  have hu : Orthonormal ℝ u := b.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  have hPsym : P.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hPs)
  have hP_proj : ∀ j, P.toEuclideanLin (u j) = u j := fun j ↦ by
    obtain ⟨y, hy⟩ := (b j).2
    have hcomp : P.toEuclideanLin (P.toEuclideanLin y) = P.toEuclideanLin y := by
      rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_eq, hP2]
    change P.toEuclideanLin (b j : EuclideanSpace ℝ ι) = (b j : EuclideanSpace ℝ ι)
    rw [← hy]
    exact hcomp
  have hP_expand : ∀ z : EuclideanSpace ℝ ι,
      P.toEuclideanLin z = ∑ j : Fin (Module.finrank ℝ W), ⟪u j, z⟫_ℝ • u j := fun z ↦ by
    have hz : P.toEuclideanLin z ∈ W := LinearMap.mem_range_self _ z
    have hrepr := congrArg Subtype.val (b.sum_repr' ⟨P.toEuclideanLin z, hz⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hrepr
    rw [← hrepr]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : ⟪b j, (⟨P.toEuclideanLin z, hz⟩ : W)⟫_ℝ = ⟪u j, z⟫_ℝ := by
      change ⟪u j, P.toEuclideanLin z⟫_ℝ = ⟪u j, z⟫_ℝ
      rw [← hPsym (u j) z, hP_proj j]
    rw [hij]
  let e := EuclideanSpace.basisFun ι ℝ
  have hfrob : frobInner (symPart M) P = ∑ j : Fin (Module.finrank ℝ W), ⟪S (u j), u j⟫_ℝ := by
    have htr : frobInner (symPart M) P = ((symPart M) * P).trace := by
      rw [frobInner_apply, (isSymm_symPart M).eq]
    rw [htr, ← trace_toEuclideanLin ((symPart M) * P), toEuclideanLin_mul_eq,
      LinearMap.trace_eq_sum_inner _ e]
    calc ∑ k : ι, ⟪e k, S (P.toEuclideanLin (e k))⟫_ℝ
        = ∑ k : ι, ⟪e k, S (∑ j : Fin (Module.finrank ℝ W), ⟪u j, e k⟫_ℝ • u j)⟫_ℝ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hP_expand]
      _ = ∑ k : ι, ∑ j : Fin (Module.finrank ℝ W), ⟪u j, e k⟫_ℝ * ⟪e k, S (u j)⟫_ℝ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [map_sum, map_smul, inner_sum, inner_smul_right]
      _ = ∑ j : Fin (Module.finrank ℝ W), ∑ k : ι, ⟪u j, e k⟫_ℝ * ⟪e k, S (u j)⟫_ℝ :=
          Finset.sum_comm
      _ = ∑ j : Fin (Module.finrank ℝ W), ⟪S (u j), u j⟫_ℝ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [e.sum_inner_mul_inner, real_inner_comm]
  rw [hfrob]
  have hkf := hS.sum_re_inner_apply_self_le_sum_eigenvalues hm hu
  simp only [RCLike.re_to_real, Fintype.card_fin, hWr] at hkf
  exact hkf

/-- Scaled Ky Fan upper bound for `eq.spectral relaxation` on `Fin n × Fin d`: for any rank-$d$
orthogonal projection $P \in \mathbb{R}^{nd \times nd}$, $\langle M, n P \rangle_F$ is at most
$n$ times the sum of the top $d$ eigenvalues of $\mathrm{symPart}(M)$. -/
theorem frobInner_smul_le_sum_top_eigenvalues {d n : ℕ}
    (M P : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) (hP : IsOrthProjRank d P) :
    let hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n × Fin d)) = n * d := by
      rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    frobInner M ((n : ℝ) • P) ≤
      (n : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin (n * d) ↦ (j : ℕ) < d),
        (isSymmetric_toEuclideanLin_symPart M).eigenvalues hcard j := by
  intro hcard
  rw [frobInner_smul_right]
  exact mul_le_mul_of_nonneg_left
    (frobInner_le_sum_top_eigenvalues_of_isOrthProjRank hcard M P hP) (Nat.cast_nonneg n)

/-- Spectral relaxation attainment: when $r \le m$, the orthogonal projection onto the top $r$
eigenvectors of $\mathrm{symPart}(M)$ satisfies `IsOrthProjRank r P` and achieves equality in the
Ky Fan upper bound. -/
theorem exists_isOrthProjRank_frobInner_eq_sum_top_eigenvalues {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m r : ℕ} (hm : Module.finrank ℝ (EuclideanSpace ℝ ι) = m) (hrm : r ≤ m)
    (M : Matrix ι ι ℝ) :
    ∃ P : Matrix ι ι ℝ, IsOrthProjRank r P ∧
      frobInner M P =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < r),
          (isSymmetric_toEuclideanLin_symPart M).eigenvalues hm j := by
  let S := (symPart M).toEuclideanLin
  let hS : S.IsSymmetric := isSymmetric_toEuclideanLin_symPart M
  let v := hS.eigenvectorBasis hm
  let w : Fin r → EuclideanSpace ℝ ι := fun j ↦ v (Fin.castLE hrm j)
  have hw : Orthonormal ℝ w := v.orthonormal.comp _ (Fin.castLE_injective hrm)
  let P : Matrix ι ι ℝ := ∑ j : Fin r, Matrix.vecMulVec (w j).ofLp (w j).ofLp
  have hPs : P.IsSymm := isSymm_sum _ _ fun j _ ↦ by
    ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
  have hP2 : P * P = P := by
    have hmul : ∀ j k : Fin r,
        Matrix.vecMulVec (w j).ofLp (w j).ofLp * Matrix.vecMulVec (w k).ofLp (w k).ofLp =
          ⟪w j, w k⟫_ℝ • Matrix.vecMulVec (w j).ofLp (w k).ofLp := fun j k ↦ by
      ext a b
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
      rw [PiLp.inner_apply]
      calc ∑ c : ι, ((w j).ofLp a * (w j).ofLp c) * ((w k).ofLp c * (w k).ofLp b)
          = (∑ c : ι, (w k).ofLp c * (w j).ofLp c) * ((w j).ofLp a * (w k).ofLp b) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ ↦ by ring
        _ = (∑ c : ι, ⟪(w j).ofLp c, (w k).ofLp c⟫_ℝ) *
              ((w j).ofLp a * (w k).ofLp b) := by
            simp only [RCLike.inner_apply, RCLike.conj_to_real]
    dsimp [P]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    simp_rw [hmul, orthonormal_iff_ite.mp hw, ite_smul, one_smul, zero_smul]
    simp
  have hPlin : ∀ z : EuclideanSpace ℝ ι,
      P.toEuclideanLin z = ∑ j : Fin r, ⟪w j, z⟫_ℝ • w j := fun z ↦ by
    ext a
    change (P *ᵥ z.ofLp) a = (∑ j : Fin r, ⟪w j, z⟫_ℝ • w j).ofLp a
    simp only [P, Matrix.sum_mulVec, Finset.sum_apply, WithLp.ofLp_sum, PiLp.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, PiLp.inner_apply,
      RCLike.inner_apply, RCLike.conj_to_real]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  have hrange : LinearMap.range P.toEuclideanLin = Submodule.span ℝ (Set.range w) := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      rw [hPlin]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨w j, ?_⟩
      rw [hPlin]
      simp_rw [orthonormal_iff_ite.mp hw, ite_smul, one_smul, zero_smul]
      simp
  have hPr : P.rank = r := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, hrange,
      finrank_span_eq_card hw.linearIndependent, Fintype.card_fin]
  refine ⟨P, ⟨hP2, hPs, hPr⟩, ?_⟩
  rw [frobInner_symPart_of_isSymm M hPs]
  have hfrob : frobInner (symPart M) P = ∑ j : Fin r, ⟪S (w j), w j⟫_ℝ := by
    dsimp [P]
    rw [frobInner_sum_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [frobInner_vecMulVec_right_gen, real_inner_comm]
    rfl
  rw [hfrob]
  have heig : ∀ j : Fin r, ⟪S (w j), w j⟫_ℝ = hS.eigenvalues hm (Fin.castLE hrm j) := fun j ↦ by
    change ⟪S (v (Fin.castLE hrm j)), v (Fin.castLE hrm j)⟫_ℝ = _
    rw [hS.apply_eigenvectorBasis hm, inner_smul_left, real_inner_self_eq_norm_sq,
      v.orthonormal.norm_eq_one]
    simp
  simp_rw [heig]
  refine Finset.sum_bij (fun j _ ↦ Fin.castLE hrm j) (fun j _ ↦ by simp)
    (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) ?_ (fun _ _ ↦ rfl)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, by ext; rfl⟩

/-- Scaled spectral relaxation attainment on `Fin n × Fin d` when $d \le n d$. -/
theorem exists_isOrthProjRank_frobInner_smul_eq {d n : ℕ} (hdn : d ≤ n * d)
    (M : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    let hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n × Fin d)) = n * d := by
      rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ∃ P : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ, IsOrthProjRank d P ∧
      frobInner M ((n : ℝ) • P) =
        (n : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin (n * d) ↦ (j : ℕ) < d),
          (isSymmetric_toEuclideanLin_symPart M).eigenvalues hcard j := by
  intro hcard
  obtain ⟨P, hP, hEq⟩ := exists_isOrthProjRank_frobInner_eq_sum_top_eigenvalues hcard hdn M
  exact ⟨P, hP, by rw [frobInner_smul_right, hEq]⟩

/-! ### Algorithm 1 (`alg:spectral_general`): Synchronization Approximation & Procrustes Rounding -/

theorem frobInner_matSampleToMatrix_mul_transpose_right {d p : ℕ}
    (X Y : EuclideanSpace ℝ (Fin d × Fin p)) (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    frobInner (matSampleToMatrix X * (matSampleToMatrix Y)ᵀ) g.1 = ⟪X, orthMatLeftLIE g Y⟫_ℝ := by
  rw [← frobInner_matSampleToMatrix_eq_inner, matSampleToMatrix_orthMatLeftLIE,
    frobInner_apply, frobInner_apply, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

open scoped Matrix.Norms.Frobenius in
theorem frobInner_self_eq_frobenius_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) :
    frobInner A A = ‖A‖ ^ 2 := by
  rw [frobInner_eq_sum, Matrix.frobenius_norm_def]
  have hsum : 0 ≤ ∑ i : ι, ∑ j : κ, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hsum]
  norm_num
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sq]

open scoped Matrix.Norms.Frobenius in
theorem frobenius_norm_sq_matSampleToMatrix_mul_transpose_sub_smul {d p : ℕ}
    (X Y : EuclideanSpace ℝ (Fin d × Fin p)) (α : ℝ)
    (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    ‖matSampleToMatrix X * (matSampleToMatrix Y)ᵀ - α • g.1‖ ^ 2 =
      ‖matSampleToMatrix X * (matSampleToMatrix Y)ᵀ‖ ^ 2 -
        2 * α * ⟪X, orthMatLeftLIE g Y⟫_ℝ + α ^ 2 * (d : ℝ) := by
  rw [← frobInner_self_eq_frobenius_norm_sq, frobInner_sub_left, frobInner_sub_right,
    frobInner_sub_right, frobInner_self_eq_frobenius_norm_sq, frobInner_smul_right,
    frobInner_smul_left, frobInner_smul_left, frobInner_smul_right,
    frobInner_comm g.1 _, frobInner_matSampleToMatrix_mul_transpose_right]
  have hg : frobInner g.1 g.1 = (d : ℝ) := by
    rw [frobInner_apply, (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp g.2,
      Matrix.trace_one, Fintype.card_fin]
  rw [hg]
  ring

open scoped Matrix.Norms.Frobenius in
/-- For any fixed nonnegative scale $\alpha \ge 0$, minimizing $\|X_i X_j^\top - \alpha g\|_F^2$
over $g \in G$ is achieved by $g_{ij} \in \arg\max_{g \in G} \langle X_i, g X_j \rangle$. -/
theorem frobenius_norm_sq_sub_smul_orthMat_le_of_max {d p : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    {X Y : EuclideanSpace ℝ (Fin d × Fin p)} {g₀ : G}
    (hg₀ : ∀ g : G, ⟪X, orthMatLeftLIE g.1 Y⟫_ℝ ≤ ⟪X, orthMatLeftLIE g₀.1 Y⟫_ℝ)
    {α : ℝ} (hα : 0 ≤ α) (g : G) :
    ‖matSampleToMatrix X * (matSampleToMatrix Y)ᵀ - α • g₀.1.1‖ ^ 2 ≤
      ‖matSampleToMatrix X * (matSampleToMatrix Y)ᵀ - α • g.1.1‖ ^ 2 := by
  rw [frobenius_norm_sq_matSampleToMatrix_mul_transpose_sub_smul,
    frobenius_norm_sq_matSampleToMatrix_mul_transpose_sub_smul]
  have hle := mul_le_mul_of_nonneg_left (hg₀ g) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hα)
  linarith

open scoped Matrix.Norms.Frobenius in
/-- Joint Frobenius optimality over $\alpha \ge 0$ and $g \in G$: for $d > 0$ and
$g_{ij} \in \arg\max_{g \in G} \langle X_i, g X_j \rangle$, taking
$\alpha_* = \frac{1}{d} \langle X_i, g_{ij} X_j \rangle_+$ minimizes
$\|X_i X_j^\top - \alpha g\|_F^2$ over all $\alpha \ge 0$ and $g \in G$. -/
theorem frobenius_norm_sq_sub_smul_orthMat_le_joint {d p : ℕ} (hd : 0 < d)
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    {X Y : EuclideanSpace ℝ (Fin d × Fin p)} {g₀ : G}
    (hg₀ : ∀ g : G, ⟪X, orthMatLeftLIE g.1 Y⟫_ℝ ≤ ⟪X, orthMatLeftLIE g₀.1 Y⟫_ℝ)
    {α : ℝ} (hα : 0 ≤ α) (g : G) :
    let α₀ := (d : ℝ)⁻¹ * max 0 ⟪X, orthMatLeftLIE g₀.1 Y⟫_ℝ
    ‖matSampleToMatrix X * (matSampleToMatrix Y)ᵀ - α₀ • g₀.1.1‖ ^ 2 ≤
      ‖matSampleToMatrix X * (matSampleToMatrix Y)ᵀ - α • g.1.1‖ ^ 2 := by
  intro α₀
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let c := max 0 ⟪X, orthMatLeftLIE g₀.1 Y⟫_ℝ
  have hα₀ : α₀ = (d : ℝ)⁻¹ * c := rfl
  rw [frobenius_norm_sq_matSampleToMatrix_mul_transpose_sub_smul,
    frobenius_norm_sq_matSampleToMatrix_mul_transpose_sub_smul]
  have hinner_le : ⟪X, orthMatLeftLIE g.1 Y⟫_ℝ ≤ c := (hg₀ g).trans (le_max_right _ _)
  have hquad : α₀ ^ 2 * (d : ℝ) - 2 * α₀ * ⟪X, orthMatLeftLIE g₀.1 Y⟫_ℝ ≤
      α ^ 2 * (d : ℝ) - 2 * α * c := by
    have hsq : 0 ≤ (d : ℝ) * (α - c / (d : ℝ)) ^ 2 :=
      mul_nonneg hd_pos.le (sq_nonneg _)
    have hpoly : α ^ 2 * (d : ℝ) - 2 * α * c =
        (d : ℝ) * (α - c / (d : ℝ)) ^ 2 - c ^ 2 / (d : ℝ) := by
      field_simp [hd_pos.ne']
      ring
    have hmin_le : -(c ^ 2 / (d : ℝ)) ≤ α ^ 2 * (d : ℝ) - 2 * α * c := by linarith
    have hleft : α₀ ^ 2 * (d : ℝ) - 2 * α₀ * ⟪X, orthMatLeftLIE g₀.1 Y⟫_ℝ =
        -(c ^ 2 / (d : ℝ)) := by
      by_cases hpos : 0 ≤ ⟪X, orthMatLeftLIE g₀.1 Y⟫_ℝ
      · have hceq : c = ⟪X, orthMatLeftLIE g₀.1 Y⟫_ℝ := max_eq_right hpos
        rw [hα₀, hceq]
        field_simp [hd_pos.ne']
        ring
      · have hceq : c = 0 := max_eq_left (le_of_not_ge hpos)
        rw [hα₀, hceq]
        ring
    linarith
  have hscale : 2 * α * ⟪X, orthMatLeftLIE g.1 Y⟫_ℝ ≤ 2 * α * c :=
    mul_le_mul_of_nonneg_left hinner_le (mul_nonneg (by norm_num) hα)
  linarith

/-- Synchronization approximation matrix constructed from a pairwise alignment table
`gPair : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ`, matching lines 126–135 of
`alg:spectral_general`. -/
noncomputable def syncApproxMatrixOf {n d p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p))
    (gPair : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  Matrix.of fun r s ↦
    if r.1 = s.1 then (if r.2 = s.2 then ‖X r.1‖ ^ 2 else 0)
    else if r.1 < s.1 then
      max 0 (frobInner (matSampleToMatrix (X r.1)) (gPair r.1 s.1 * matSampleToMatrix (X s.1))) *
        gPair r.1 s.1 r.2 s.2
    else
      max 0 (frobInner (matSampleToMatrix (X s.1)) (gPair s.1 r.1 * matSampleToMatrix (X r.1))) *
        gPair s.1 r.1 s.2 r.2

theorem isSymm_syncApproxMatrixOf {n d p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p))
    (gPair : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ) :
    (syncApproxMatrixOf X gPair).IsSymm := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, syncApproxMatrixOf, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne1 : j ≠ i := hij.ne'
    have hne2 : i ≠ j := hij.ne
    have hnot : ¬ j < i := not_lt_of_gt hij
    simp [hne1, hne2, hnot, hij]
  · simp [eq_comm]
  · have hne1 : j ≠ i := hji.ne
    have hne2 : i ≠ j := hji.ne'
    have hnot : ¬ i < j := not_lt_of_gt hji
    simp [hne1, hne2, hnot, hji]

/-- Best pairwise aligning group element $g_{ij} \in \arg\max_{g \in G} \langle X_i, g X_j \rangle$
for finite $G \le O(d)$. -/
noncomputable def bestPairAlign {n d p : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p)) (i j : Fin n) : G :=
  (Set.exists_max_image Set.univ (fun g : G ↦ ⟪X i, orthMatLeftLIE g.1 (X j)⟫_ℝ)
    Set.finite_univ ⟨1, Set.mem_univ 1⟩).choose

theorem bestPairAlign_max {n d p : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p)) (i j : Fin n) (g : G) :
    ⟪X i, orthMatLeftLIE g.1 (X j)⟫_ℝ ≤
      ⟪X i, orthMatLeftLIE (bestPairAlign G X i j).1 (X j)⟫_ℝ :=
  (Set.exists_max_image Set.univ (fun g : G ↦ ⟪X i, orthMatLeftLIE g.1 (X j)⟫_ℝ)
    Set.finite_univ ⟨1, Set.mem_univ 1⟩).choose_spec.2 g (Set.mem_univ g)

/-- Synchronization approximation matrix $M \in \mathbb{R}^{nd \times nd}$ from lines 127–135 of
`alg:spectral_general`. -/
noncomputable def syncApproxMatrix {n d p : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p)) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  syncApproxMatrixOf X fun i j ↦ (bestPairAlign G X i j).1.1

theorem isSymm_syncApproxMatrix {n d p : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p)) :
    (syncApproxMatrix G X).IsSymm :=
  isSymm_syncApproxMatrixOf X _

@[simp]
theorem blockExtract_syncApproxMatrix_diag {n d p : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p)) (i : Fin n) :
    blockExtract (syncApproxMatrix G X) i i = ‖X i‖ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext a b
  simp [blockExtract_apply, syncApproxMatrix, syncApproxMatrixOf, Matrix.one_apply]

theorem blockExtract_syncApproxMatrix_lt {n d p : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p)) {i j : Fin n} (hij : i < j) :
    blockExtract (syncApproxMatrix G X) i j =
      max 0 ⟪X i, orthMatLeftLIE (bestPairAlign G X i j).1 (X j)⟫_ℝ •
        (bestPairAlign G X i j).1.1 := by
  ext a b
  rw [blockExtract_apply, syncApproxMatrix, syncApproxMatrixOf, Matrix.of_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hij.ne, ite_eq_left_iff.mpr fun h ↦ absurd hij h,
    Matrix.smul_apply, smul_eq_mul, ← matSampleToMatrix_orthMatLeftLIE,
    frobInner_matSampleToMatrix_eq_inner]

theorem blockExtract_syncApproxMatrix_gt {n d p : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p)) (i j : Fin n) :
    blockExtract (syncApproxMatrix G X) j i =
      (blockExtract (syncApproxMatrix G X) i j)ᵀ :=
  blockExtract_symm_of_isSymm (isSymm_syncApproxMatrix G X) i j

/-- Stacked matrix data $[X_1; \dots; X_n] \in \mathbb{R}^{nd \times p}$ for $p \ge d$
(line 137 of `alg:spectral_general`). -/
def stackedMatrixData {n d p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p)) :
    Matrix (Fin n × Fin d) (Fin p) ℝ :=
  Matrix.of fun q k ↦ (X q.1).ofLp (q.2, k)

theorem stackedMatrixData_def {n d p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p)) :
    stackedMatrixData X = Matrix.of fun q k ↦ (X q.1).ofLp (q.2, k) := by rfl

@[simp, grind =]
theorem stackedMatrixData_apply {n d p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p))
    (q : Fin n × Fin d) (k : Fin p) :
    stackedMatrixData X q k = (X q.1).ofLp (q.2, k) := by rfl

/-- Stacked matrix Gramian $M = \mathbf{x} \mathbf{x}^\top \in \mathbb{R}^{nd \times nd}$
(line 138 of `alg:spectral_general`). -/
def stackedMatrixGram {n d p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p)) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  stackedMatrixData X * (stackedMatrixData X)ᵀ

theorem stackedMatrixGram_def {n d p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p)) :
    stackedMatrixGram X = stackedMatrixData X * (stackedMatrixData X)ᵀ := by rfl

@[simp]
theorem blockExtract_stackedMatrixGram {n d p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p)) (i j : Fin n) :
    blockExtract (stackedMatrixGram X) i j =
      matSampleToMatrix (X i) * (matSampleToMatrix (X j))ᵀ := by
  ext a b
  simp [blockExtract_apply, stackedMatrixGram_def, Matrix.mul_apply, matSampleToMatrix_apply]

theorem posSemidef_stackedMatrixGram {n d p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p)) :
    (stackedMatrixGram X).PosSemidef := by
  simpa only [stackedMatrixGram_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (stackedMatrixData X)

theorem isSymm_stackedMatrixGram {n d p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p)) :
    (stackedMatrixGram X).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posSemidef_stackedMatrixGram X).isHermitian

/-- Rank-at-most-$d$ spectral factor $Y \in \mathbb{R}^{nd \times d}$ of a symmetric matrix $M$
(line 141 of `alg:spectral_general`). -/
noncomputable def topSpectralFactor {n d : ℕ}
    (M : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    Matrix (Fin n × Fin d) (Fin d) ℝ :=
  if h : d ≤ n * d then
    let hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n × Fin d)) = n * d := by
      rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    let hS := isSymmetric_toEuclideanLin_symPart M
    Matrix.of fun q k ↦
      Real.sqrt (max 0 (hS.eigenvalues hcard (Fin.castLE h k))) *
        (hS.eigenvectorBasis hcard (Fin.castLE h k)).ofLp q
  else 0

theorem rank_topSpectralFactor_le {n d : ℕ}
    (M : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    (topSpectralFactor M).rank ≤ d :=
  (Matrix.rank_le_card_width (topSpectralFactor M)).trans (by simp)

theorem topSpectralFactor_mul_transpose {n d : ℕ} (hdn : d ≤ n * d)
    (M : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    let hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n × Fin d)) = n * d := by
      rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    let hS := isSymmetric_toEuclideanLin_symPart M
    topSpectralFactor M * (topSpectralFactor M)ᵀ =
      ∑ k : Fin d, max 0 (hS.eigenvalues hcard (Fin.castLE hdn k)) •
        Matrix.vecMulVec
          (hS.eigenvectorBasis hcard (Fin.castLE hdn k)).ofLp
          (hS.eigenvectorBasis hcard (Fin.castLE hdn k)).ofLp := by
  intro hcard hS
  have hdef : topSpectralFactor M = Matrix.of fun q k ↦
      Real.sqrt (max 0 (hS.eigenvalues hcard (Fin.castLE hdn k))) *
        (hS.eigenvectorBasis hcard (Fin.castLE hdn k)).ofLp q := by
    rw [topSpectralFactor, dite_eq_left_of_eq_true (eq_true hdn)]
  ext p q
  rw [hdef, Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]
  have hsq : Real.sqrt (max 0 (hS.eigenvalues hcard (Fin.castLE hdn k))) *
      Real.sqrt (max 0 (hS.eigenvalues hcard (Fin.castLE hdn k))) =
      max 0 (hS.eigenvalues hcard (Fin.castLE hdn k)) :=
    Real.mul_self_sqrt (le_max_left _ _)
  calc (Real.sqrt (max 0 (hS.eigenvalues hcard (Fin.castLE hdn k))) *
        (hS.eigenvectorBasis hcard (Fin.castLE hdn k)).ofLp p) *
        (Real.sqrt (max 0 (hS.eigenvalues hcard (Fin.castLE hdn k))) *
          (hS.eigenvectorBasis hcard (Fin.castLE hdn k)).ofLp q)
      = (Real.sqrt (max 0 (hS.eigenvalues hcard (Fin.castLE hdn k))) *
          Real.sqrt (max 0 (hS.eigenvalues hcard (Fin.castLE hdn k)))) *
          ((hS.eigenvectorBasis hcard (Fin.castLE hdn k)).ofLp p *
            (hS.eigenvectorBasis hcard (Fin.castLE hdn k)).ofLp q) := by ring
    _ = _ := by rw [hsq]

/-- Procrustes rounding objective $\sum_{i=1}^n \|Y_i W - g_i^\top\|_F^2$ from lines 150 and
158 of `alg:spectral_general`. -/
def procrustesCost {n d : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (Y : Fin n → Matrix (Fin d) (Fin d) ℝ) (g : Fin n → G)
    (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin n, frobInner (Y i * W - (g i).1.1ᵀ) (Y i * W - (g i).1.1ᵀ)

theorem procrustesCost_def {n d : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (Y : Fin n → Matrix (Fin d) (Fin d) ℝ) (g : Fin n → G)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    procrustesCost Y g W =
      ∑ i : Fin n, frobInner (Y i * W - (g i).1.1ᵀ) (Y i * W - (g i).1.1ᵀ) := by rfl

open scoped Matrix.Norms.Frobenius in
theorem procrustesCost_eq_sum_norm_sq {n d : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (Y : Fin n → Matrix (Fin d) (Fin d) ℝ) (g : Fin n → G)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    procrustesCost Y g W = ∑ i : Fin n, ‖Y i * W - (g i).1.1ᵀ‖ ^ 2 := by
  rw [procrustesCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ frobInner_self_eq_frobenius_norm_sq _

theorem procrustesCost_eq_expansion {n d : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (Y : Fin n → Matrix (Fin d) (Fin d) ℝ) (g : Fin n → G)
    (W : Matrix.orthogonalGroup (Fin d) ℝ) :
    procrustesCost Y g W.1 =
      (∑ i : Fin n, frobInner (Y i) (Y i)) + (n : ℝ) * d -
        2 * frobInner W.1 (∑ i : Fin n, (Y i)ᵀ * (g i).1.1ᵀ) := by
  have hYW : ∀ i : Fin n, frobInner (Y i * W.1) (Y i * W.1) = frobInner (Y i) (Y i) := fun i ↦ by
    rw [frobInner_apply, frobInner_apply, Matrix.transpose_mul]
    calc (W.1ᵀ * (Y i)ᵀ * (Y i * W.1)).trace
        = (W.1ᵀ * ((Y i)ᵀ * Y i * W.1)).trace := by simp only [Matrix.mul_assoc]
      _ = (((Y i)ᵀ * Y i * W.1) * W.1ᵀ).trace := Matrix.trace_mul_comm _ _
      _ = ((Y i)ᵀ * Y i).trace := by
          rw [Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp W.2, Matrix.mul_one]
  have hg : ∀ i : Fin n, frobInner (g i).1.1ᵀ (g i).1.1ᵀ = (d : ℝ) := fun i ↦ by
    rw [frobInner_apply, Matrix.transpose_transpose,
      (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp (g i).1.2, Matrix.trace_one, Fintype.card_fin]
  have hcross : ∀ i : Fin n,
      frobInner (Y i * W.1) (g i).1.1ᵀ = frobInner W.1 ((Y i)ᵀ * (g i).1.1ᵀ) := fun i ↦ by
    rw [frobInner_apply, frobInner_apply, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [procrustesCost_def]
  have hterm : ∀ i : Fin n,
      frobInner (Y i * W.1 - (g i).1.1ᵀ) (Y i * W.1 - (g i).1.1ᵀ) =
        frobInner (Y i) (Y i) + (d : ℝ) - 2 * frobInner W.1 ((Y i)ᵀ * (g i).1.1ᵀ) := fun i ↦ by
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
      frobInner_comm (g i).1.1ᵀ (Y i * W.1), hYW i, hg i, hcross i]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← frobInner_sum_right]

private theorem frobInner_orthMat_eq_trace_comp {d : ℕ}
    (W : Matrix.orthogonalGroup (Fin d) ℝ) (C : Matrix (Fin d) (Fin d) ℝ) :
    frobInner W.1 C =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (C.toEuclideanLin ∘ₗ ((Matrix.UnitaryGroup.toLinearIsometryEquiv
          (show Matrix.unitaryGroup (Fin d) ℝ from W⁻¹) : _ ≃ₗᵢ[ℝ] _) : _ →ₗ[ℝ] _)) := by
  let U : Matrix.unitaryGroup (Fin d) ℝ := W⁻¹
  have hUval : (U : Matrix (Fin d) (Fin d) ℝ) = W.1ᵀ := orthMat_inv_coe W
  have hcomp : C.toEuclideanLin ∘ₗ
      ((Matrix.UnitaryGroup.toLinearIsometryEquiv U : _ ≃ₗᵢ[ℝ] _) : _ →ₗ[ℝ] _) =
      (C * W.1ᵀ).toEuclideanLin := by
    rw [toEuclideanLin_mul_eq]
    ext v a
    change (C.toEuclideanLin (Matrix.UnitaryGroup.toLinearIsometryEquiv U v)).ofLp a =
      (C.toEuclideanLin ((W.1ᵀ).toEuclideanLin v)).ofLp a
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, hUval]
    rfl
  rw [hcomp, trace_toEuclideanLin, Matrix.trace_mul_comm, frobInner_apply]

/-- Ky Fan upper bound for orthogonal Procrustes alignment: for every $W \in O(d)$ and
$C \in \mathbb{R}^{d \times d}$, $|\langle W, C \rangle_F|$ is bounded above by the nuclear norm
(Ky Fan $d$-sum) of $C$. -/
theorem abs_frobInner_orthMat_le_kyFanSum {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℝ) (W : Matrix.orthogonalGroup (Fin d) ℝ) :
    |frobInner W.1 C| ≤
      ∑ i ∈ Finset.range d, C.toEuclideanLin.singularValues i := by
  rw [frobInner_orthMat_eq_trace_comp W C]
  have h := C.toEuclideanLin.norm_trace_comp_linearIsometryEquiv_le_kyFanSum
    (Matrix.UnitaryGroup.toLinearIsometryEquiv (show Matrix.unitaryGroup (Fin d) ℝ from W⁻¹))
  simpa [LinearMap.kyFanSum_def, finrank_euclideanSpace_fin, Real.norm_eq_abs] using h

/-- Attainment of the Ky Fan upper bound by an orthogonal matrix $W \in O(d)$, proving global
optimality of Procrustes SVD rounding over $O(d)$. -/
theorem exists_orthMat_frobInner_eq_kyFanSum {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) :
    ∃ W : Matrix.orthogonalGroup (Fin d) ℝ,
      frobInner W.1 C = ∑ i ∈ Finset.range d, C.toEuclideanLin.singularValues i := by
  obtain ⟨Q, hQ⟩ := C.toEuclideanLin.exists_linearIsometryEquiv_trace_comp_eq_kyFanSum
  obtain ⟨U, hU⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective (ι := Fin d) (𝕜 := ℝ) Q
  let W : Matrix.orthogonalGroup (Fin d) ℝ := U⁻¹
  refine ⟨W, ?_⟩
  rw [frobInner_orthMat_eq_trace_comp W C]
  have hW : (show Matrix.unitaryGroup (Fin d) ℝ from W⁻¹) = U := inv_inv U
  rw [hW, hU, hQ]
  simp [LinearMap.kyFanSum_def]

/-- Global Procrustes rounding optimality over $O(d)$: there exists $W_* \in O(d)$ minimizing
$\sum_{i=1}^n \|Y_i W - g_i^\top\|_F^2$ over all $W \in O(d)$. -/
theorem exists_orthMat_procrustes_optimal {n d : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (Y : Fin n → Matrix (Fin d) (Fin d) ℝ) (g : Fin n → G) :
    ∃ W₀ : Matrix.orthogonalGroup (Fin d) ℝ,
      ∀ W : Matrix.orthogonalGroup (Fin d) ℝ,
        procrustesCost Y g W₀.1 ≤ procrustesCost Y g W.1 := by
  let C : Matrix (Fin d) (Fin d) ℝ := ∑ i : Fin n, (Y i)ᵀ * (g i).1.1ᵀ
  obtain ⟨W₀, hW₀⟩ := exists_orthMat_frobInner_eq_kyFanSum C
  refine ⟨W₀, fun W ↦ ?_⟩
  rw [procrustesCost_eq_expansion, procrustesCost_eq_expansion]
  have hle : frobInner W.1 C ≤ frobInner W₀.1 C := by
    rw [hW₀]
    exact (le_abs_self _).trans (abs_frobInner_orthMat_le_kyFanSum C W)
  linarith

/-- Explicit SVD formula for Procrustes optimality (lines 147 and 155 of
`alg:spectral_general`): if $C = U \Sigma V^\top$ with $U, V \in O(d)$ and diagonal $\Sigma \ge 0$,
then $W = U V^\top \in O(d)$ maximizes $\langle W, C \rangle_F$ over $O(d)$. -/
theorem procrustes_optimal_of_svd {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℝ) (U V : Matrix.orthogonalGroup (Fin d) ℝ)
    (σ : Fin d → ℝ) (hσ : ∀ i : Fin d, 0 ≤ σ i)
    (hSVD : C = U.1 * Matrix.diagonal σ * V.1ᵀ) :
    ∀ W : Matrix.orthogonalGroup (Fin d) ℝ,
      frobInner W.1 C ≤ frobInner (U.1 * V.1ᵀ) C := by
  intro W
  have hopt : frobInner (U.1 * V.1ᵀ) C = ∑ i : Fin d, σ i := by
    rw [frobInner_apply, hSVD, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc ((V.1 * U.1ᵀ) * (U.1 * Matrix.diagonal σ * V.1ᵀ)).trace
        = (V.1 * ((U.1ᵀ * U.1) * (Matrix.diagonal σ * V.1ᵀ))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (V.1 * (Matrix.diagonal σ * V.1ᵀ)).trace := by
          rw [(Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp U.2, Matrix.one_mul]
      _ = ((Matrix.diagonal σ * V.1ᵀ) * V.1).trace := Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal σ).trace := by
          rw [Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp V.2, Matrix.mul_one]
      _ = ∑ i : Fin d, σ i := by simp [Matrix.trace, Matrix.diag]
  rw [hopt, frobInner_apply, hSVD]
  let Q : Matrix.orthogonalGroup (Fin d) ℝ := V⁻¹ * (W⁻¹ * U)
  have hQeq : Q.1 = V.1ᵀ * W.1ᵀ * U.1 := by
    change (V⁻¹ * (W⁻¹ * U)).1 = V.1ᵀ * W.1ᵀ * U.1
    rw [Submonoid.coe_mul, Submonoid.coe_mul, orthMat_inv_coe V, orthMat_inv_coe W,
      Matrix.mul_assoc]
  have htr : (W.1ᵀ * (U.1 * Matrix.diagonal σ * V.1ᵀ)).trace =
      (Q.1 * Matrix.diagonal σ).trace := by
    calc (W.1ᵀ * (U.1 * Matrix.diagonal σ * V.1ᵀ)).trace
        = ((W.1ᵀ * (U.1 * Matrix.diagonal σ)) * V.1ᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (V.1ᵀ * (W.1ᵀ * (U.1 * Matrix.diagonal σ))).trace := Matrix.trace_mul_comm _ _
      _ = (Q.1 * Matrix.diagonal σ).trace := by rw [hQeq]; simp only [Matrix.mul_assoc]
  rw [htr]
  have hdiag_le : ∀ i : Fin d, Q.1 i i ≤ 1 := fun i ↦ by
    have hcol : ∑ a : Fin d, Q.1 a i ^ 2 = 1 := by
      have h1 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp Q.2) i) i
      simpa [Matrix.mul_apply, sq] using h1
    have hsq : Q.1 i i ^ 2 ≤ 1 := by
      rw [← hcol]
      exact Finset.single_le_sum (f := fun a : Fin d ↦ Q.1 a i ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
    nlinarith
  calc (Q.1 * Matrix.diagonal σ).trace
      = ∑ i : Fin d, Q.1 i i * σ i := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
    _ ≤ ∑ i : Fin d, 1 * σ i := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hdiag_le i) (hσ i)
    _ = ∑ i : Fin d, σ i := by simp

theorem exists_group_min_procrustes {n d : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (Y : Fin n → Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    ∃ g' : Fin n → G, ∀ (i : Fin n) (h : G),
      frobInner (Y i * W - (g' i).1.1ᵀ) (Y i * W - (g' i).1.1ᵀ) ≤
        frobInner (Y i * W - h.1.1ᵀ) (Y i * W - h.1.1ᵀ) := by
  have hex : ∀ i : Fin n, ∃ g₀ : G, ∀ h : G,
      frobInner (Y i * W - g₀.1.1ᵀ) (Y i * W - g₀.1.1ᵀ) ≤
        frobInner (Y i * W - h.1.1ᵀ) (Y i * W - h.1.1ᵀ) := fun i ↦ by
    obtain ⟨g₀, -, hg₀⟩ := Set.exists_min_image Set.univ
      (fun h : G ↦ frobInner (Y i * W - h.1.1ᵀ) (Y i * W - h.1.1ᵀ))
      Set.finite_univ ⟨1, Set.mem_univ 1⟩
    exact ⟨g₀, fun h ↦ hg₀ h (Set.mem_univ h)⟩
  choose g' hg' using hex
  exact ⟨g', hg'⟩

/-- One-step monotone descent of the alternating $(W, g)$ Procrustes rounding loop (lines 153–162
of `alg:spectral_general`). -/
theorem procrustesCost_alternating_step {n d : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (Y : Fin n → Matrix (Fin d) (Fin d) ℝ)
    {g g' : Fin n → G} {W W' : Matrix.orthogonalGroup (Fin d) ℝ}
    (hW' : ∀ U : Matrix.orthogonalGroup (Fin d) ℝ,
      procrustesCost Y g W'.1 ≤ procrustesCost Y g U.1)
    (hg' : ∀ i : Fin n, ∀ h : G,
      frobInner (Y i * W'.1 - (g' i).1.1ᵀ) (Y i * W'.1 - (g' i).1.1ᵀ) ≤
        frobInner (Y i * W'.1 - h.1.1ᵀ) (Y i * W'.1 - h.1.1ᵀ)) :
    procrustesCost Y g' W'.1 ≤ procrustesCost Y g W'.1 ∧
      procrustesCost Y g W'.1 ≤ procrustesCost Y g W.1 := by
  refine ⟨?_, hW' W⟩
  rw [procrustesCost_def, procrustesCost_def]
  exact Finset.sum_le_sum fun i _ ↦ hg' i (g i)


end Papers.arxiv_2610_24191

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Kaiser, Tobias Sutter, "A Recursive
   Domain- and Objective-Adaptive Frank-Wolfe Algorithm", arXiv:2606.03383 (v2),
   https://arxiv.org/abs/2606.03383. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SymmFrobenius
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Analysis.Matrix.MetricEquivalence
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Topology.MetricSpace.Length
public import Papers.arxiv_2606_03383.AnalysisTools
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.SpectralStepsize

/-!
# Gelbrich Distance, Matrix Bounds, Minimum Eigenvalue, and Bures–Wasserstein Geodesics

Foundational matrix-analytic results for Section 5.2 and Appendix B.4 of Kaiser–Sutter
(`arXiv:2606.03383`), stated on `Matrix.SymmFrobenius (Fin d)` and `TauCeti.gaussianWassersteinSq`:

- Positive semidefinite cone `ProperCone.psdCone (Fin d)` (`EQ:knownEquivalence`);
- `DEF:Gelbrich Distance` (`gelbrichDist`), triangle inequality, Procrustes attainment,
  joint convexity of `d_G²`, and joint continuity of `d_G`;
- Powers–Størmer inequality and `LEM:matrixBounds`;
- Canonical `Matrix.minEig` / `Matrix.IsHermitian.minEigenvalue` bridges, Weyl continuity,
  concavity, and `LEM:gelbrichShiftBound`;
- `DEF:Geodesic Metric Space` via canonical `TauCeti.IsGeodesicSpace` / `TauCeti.IsGeodesicSegment`
  and minimizing Bures–Wasserstein geodesics on `GelbrichPSD d` and `GelbrichLoewner d c`
  preserving `ProperCone.psdCone (Fin d)` and `{Y | Y ⪰ c I}` (`c > 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_03383

open Matrix MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped RealInnerProductSpace MatrixOrder ENNReal

/-! ### 1. Positive Semidefinite Cone and Frobenius–Trace Equivalence -/

section PSDCone

/-- The symmetric identity matrix `I_d` in `Matrix.SymmFrobenius (Fin d)`. -/
def symmOne (d : ℕ) : Matrix.SymmFrobenius (Fin d) :=
  Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one

/-- Underlying matrix of `symmOne d` is the identity matrix `1`. -/
@[simp] lemma toMatrix_symmOne (d : ℕ) : (symmOne d).toMatrix = 1 := by simp [symmOne]

/-- `symmOne d ∈ ProperCone.psdCone (Fin d)`. -/
theorem one_mem_psdCone (d : ℕ) : symmOne d ∈ ProperCone.psdCone (Fin d) := by
  rw [ProperCone.mem_psdCone_iff, toMatrix_symmOne]
  exact Matrix.PosSemidef.one (n := Fin d) (R := ℝ)

private lemma diagonal_congr_apply {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ} {f g : Fin d → ℝ}
    (h : ∀ i, f i = g i) : U * Matrix.diagonal f * Uᵀ = U * Matrix.diagonal g * Uᵀ := by
  congr 2; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij, h]

private lemma conj_diag_mul {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : Uᵀ * U = 1) (f g : Fin d → ℝ) :
    U * Matrix.diagonal f * Uᵀ * (U * Matrix.diagonal g * Uᵀ) =
      U * Matrix.diagonal (fun i ↦ f i * g i) * Uᵀ := by
  calc _ = U * Matrix.diagonal f * (Uᵀ * U) * Matrix.diagonal g * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU]; simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.diagonal_mul_diagonal]

private lemma trace_conj_diag_sq {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : Uᵀ * U = 1) (f : Fin d → ℝ) :
    (U * Matrix.diagonal f * Uᵀ * (U * Matrix.diagonal f * Uᵀ)).trace = ∑ i : Fin d, f i ^ 2 := by
  rw [conj_diag_mul hU, Matrix.trace_mul_comm, ← Matrix.mul_assoc Uᵀ U, hU,
    Matrix.one_mul, Matrix.trace_diagonal]; simp only [sq]

private lemma conj_diag_sub_smul_one {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hUU : U * Uᵀ = 1) (f : Fin d → ℝ) (c : ℝ) :
    U * Matrix.diagonal f * Uᵀ - c • 1 = U * Matrix.diagonal (fun i ↦ f i - c) * Uᵀ := by
  rw [show c • (1 : Matrix (Fin d) (Fin d) ℝ) = U * (c • 1) * Uᵀ by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU], ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]

private lemma posSemidef_conj_diag_iff {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : Uᵀ * U = 1) (f : Fin d → ℝ) :
    (U * Matrix.diagonal f * Uᵀ).PosSemidef ↔ ∀ i, 0 ≤ f i := by
  refine ⟨fun h i ↦ ?_, fun hf ↦ by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.diagonal hf).mul_mul_conjTranspose_same U⟩
  have h1 := (h.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU,
    Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one, Matrix.diagonal_apply_eq] at h1

private lemma spectral_data {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hH : A.IsHermitian) :
    ∃ U : Matrix (Fin d) (Fin d) ℝ,
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A = U * Matrix.diagonal hH.eigenvalues * Uᵀ :=
  ⟨hH.eigenvectorUnitary,
    by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary,
    by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary,
    by simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
      hH.spectral_theorem⟩

private lemma symm_norm_sq_eq_sum_sq_eig {d : ℕ} (X : Matrix.SymmFrobenius (Fin d)) :
    ‖X‖ ^ 2 = ∑ i : Fin d, X.isHermitian_toMatrix.eigenvalues i ^ 2 := by
  obtain ⟨U, hUtU, _, hspec⟩ := spectral_data X.isHermitian_toMatrix
  rw [X.norm_sq_eq_trace_sq]; conv_lhs => rw [hspec]; exact trace_conj_diag_sq hUtU _

/-- `EQ:knownEquivalence` (middle bound): `‖X‖ ≤ tr(X)` for `X ∈ ProperCone.psdCone (Fin d)`. -/
theorem norm_le_trace_of_mem_psdCone {d : ℕ} {X : Matrix.SymmFrobenius (Fin d)}
    (hX : X ∈ ProperCone.psdCone (Fin d)) : ‖X‖ ≤ X.toMatrix.trace := by
  have htr : X.toMatrix.trace = ∑ i : Fin d, X.isHermitian_toMatrix.eigenvalues i := by
    simpa using X.isHermitian_toMatrix.trace_eq_sum_eigenvalues
  rw [← Real.sqrt_sq (norm_nonneg X), symm_norm_sq_eq_sum_sq_eig]
  exact Real.sqrt_le_iff.mpr ⟨htr ▸ Finset.sum_nonneg fun i _ ↦ hX.eigenvalues_nonneg i,
    htr ▸ Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hX.eigenvalues_nonneg i⟩

/-- `EQ:knownEquivalence` (upper bound): `tr(X) ≤ √d * ‖X‖` for `X ∈ ProperCone.psdCone (Fin d)`. -/
theorem trace_le_sqrt_mul_norm_of_mem_psdCone {d : ℕ} {X : Matrix.SymmFrobenius (Fin d)}
    (hX : X ∈ ProperCone.psdCone (Fin d)) : X.toMatrix.trace ≤ Real.sqrt d * ‖X‖ := by
  have hsq : X.toMatrix.trace ^ 2 ≤ (Real.sqrt d * ‖X‖) ^ 2 := by
    rw [show X.toMatrix.trace = ∑ i : Fin d, X.isHermitian_toMatrix.eigenvalues i by
      simpa using X.isHermitian_toMatrix.trace_eq_sum_eigenvalues, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg d), symm_norm_sq_eq_sum_sq_eig]
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ))
      X.isHermitian_toMatrix.eigenvalues
  exact (sq_le_sq₀ hX.trace_nonneg (by positivity)).mp hsq

end PSDCone

/-! ### 2. `DEF:Gelbrich Distance`, Procrustes Form, Triangle Inequality, and Convexity -/

section GelbrichDistance

private lemma sqrt_transpose_self {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq

private lemma posSemidef_self_mul_transpose_fin {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) :
    (L * Lᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose L

private lemma posSemidef_fromBlocks_mul_transpose {d : ℕ} (L M : Matrix (Fin d) (Fin d) ℝ) :
    (Matrix.fromBlocks (L * Lᵀ) (L * Mᵀ) (M * Lᵀ) (M * Mᵀ)).PosSemidef := by
  let B : Matrix (Fin d ⊕ Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ Sum.elim L M i j
  rw [show Matrix.fromBlocks (L * Lᵀ) (L * Mᵀ) (M * Lᵀ) (M * Mᵀ) = B * Bᵀ by
    ext (i | i) (j | j) <;> simp [B, Matrix.mul_apply, Matrix.transpose_apply, Sum.elim]]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose B

/-- `DEF:Gelbrich Distance` (Section 5.2): Bures–Wasserstein / Gelbrich distance
$d_G(X, Y) = (\mathrm{tr}(X) + \mathrm{tr}(Y) - 2\mathrm{tr}((X^{1/2} Y X^{1/2})^{1/2}))^{1/2}$
on `Matrix.SymmFrobenius (Fin d)`, defined directly via `TauCeti.gaussianWassersteinSq`. -/
def gelbrichDist {d : ℕ} (X Y : Matrix.SymmFrobenius (Fin d)) : ℝ :=
  Real.sqrt (TauCeti.gaussianWassersteinSq 0 0 X.toMatrix Y.toMatrix)

/-- Definitional formula for `gelbrichDist`. -/
lemma gelbrichDist_def {d : ℕ} (X Y : Matrix.SymmFrobenius (Fin d)) :
    gelbrichDist X Y = Real.sqrt (TauCeti.gaussianWassersteinSq 0 0 X.toMatrix Y.toMatrix) := by
  rfl

/-- `gelbrichDist X Y` is always nonnegative. -/
theorem gelbrichDist_nonneg {d : ℕ} (X Y : Matrix.SymmFrobenius (Fin d)) :
    0 ≤ gelbrichDist X Y := Real.sqrt_nonneg _

/-- Squared Gelbrich distance on `ProperCone.psdCone (Fin d)` equals
`TauCeti.gaussianWassersteinSq`. -/
theorem gelbrichDist_sq_eq {d : ℕ} {X Y : Matrix.SymmFrobenius (Fin d)}
    (hX : X ∈ ProperCone.psdCone (Fin d)) (hY : Y ∈ ProperCone.psdCone (Fin d)) :
    gelbrichDist X Y ^ 2 = TauCeti.gaussianWassersteinSq 0 0 X.toMatrix Y.toMatrix :=
  Real.sq_sqrt (MeasureTheory.gaussianWassersteinSq_nonneg_of_posSemidef hX hY 0 0)

/-- `gelbrichDist X X = 0` for `X ∈ ProperCone.psdCone (Fin d)`. -/
theorem gelbrichDist_self {d : ℕ} {X : Matrix.SymmFrobenius (Fin d)}
    (hX : X ∈ ProperCone.psdCone (Fin d)) :
    gelbrichDist X X = 0 := by
  rw [gelbrichDist_def, MeasureTheory.gaussianWassersteinSq_self hX, Real.sqrt_zero]

/-- Symmetry `gelbrichDist X Y = gelbrichDist Y X` on `ProperCone.psdCone (Fin d)`. -/
theorem gelbrichDist_comm {d : ℕ} {X Y : Matrix.SymmFrobenius (Fin d)}
    (hX : X ∈ ProperCone.psdCone (Fin d)) (hY : Y ∈ ProperCone.psdCone (Fin d)) : gelbrichDist X Y =
      gelbrichDist Y X := by
  rw [gelbrichDist_def, MeasureTheory.gaussianWassersteinSq_comm hX hY, ← gelbrichDist_def]

/-- Distance from `X` to `0` equals `√(tr X)`. -/
theorem gelbrichDist_zero_right {d : ℕ} (X : Matrix.SymmFrobenius (Fin d)) :
    gelbrichDist X 0 = Real.sqrt X.toMatrix.trace := by
  rw [gelbrichDist_def, TauCeti.gaussianWassersteinSq_def]; simp [CFC.sqrt_zero]

/-- Triangle inequality for `gelbrichDist` on `ProperCone.psdCone (Fin d)`, inherited from
`W_2` on Gaussians. -/
theorem gelbrichDist_triangle {d : ℕ} {X Y Z : Matrix.SymmFrobenius (Fin d)}
    (hX : X ∈ ProperCone.psdCone (Fin d)) (hY : Y ∈ ProperCone.psdCone (Fin d))
      (hZ : Z ∈ ProperCone.psdCone (Fin d)) :
    gelbrichDist X Z ≤ gelbrichDist X Y + gelbrichDist Y Z := by
  have htri := TauCeti.wassersteinEDist_triangle measurable_edist (p := 2) (by norm_num)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) X.toMatrix)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) Y.toMatrix)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) Z.toMatrix)
  rwa [MeasureTheory.wassersteinEDist_two_multivariateGaussian_of_posSemidef hX hZ,
    MeasureTheory.wassersteinEDist_two_multivariateGaussian_of_posSemidef hX hY,
    MeasureTheory.wassersteinEDist_two_multivariateGaussian_of_posSemidef hY hZ,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at htri

/-- Factor upper bound: if `X = L Lᵀ` and `Y = M Mᵀ`, then
`d_G(X, Y)² ≤ tr((L - M)ᵀ (L - M))`. -/
theorem gelbrichDist_le_frobenius_sub_factors {d : ℕ} {X Y : Matrix.SymmFrobenius (Fin d)}
    {L M : Matrix (Fin d) (Fin d) ℝ} (hX : X.toMatrix = L * Lᵀ) (hY : Y.toMatrix = M * Mᵀ) :
    gelbrichDist X Y ^ 2 ≤ ((L - M)ᵀ * (L - M)).trace := by
  rw [gelbrichDist_sq_eq (ProperCone.mem_psdCone_iff.mpr (hX ▸ posSemidef_self_mul_transpose_fin L))
    (ProperCone.mem_psdCone_iff.mpr (hY ▸ posSemidef_self_mul_transpose_fin M)), hX, hY]
  open scoped Matrix.Norms.Frobenius in
  have hle := (Matrix.isLeast_frobenius_sub_sq_orthogonal_eq_gaussianWassersteinSq L M).2
    ⟨1, by simp, rfl⟩
  dsimp only at hle
  rwa [Matrix.mul_one, Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self] at hle

/-- Orthogonal Procrustes attainment for `gelbrichDist` (`EQ:alternateFormGelbrich`): for
`X, Y ∈ ProperCone.psdCone (Fin d)`, there exists orthogonal `U` attaining
`d_G(X, Y)² = tr((X^{1/2} - Y^{1/2} U)ᵀ (X^{1/2} - Y^{1/2} U))`. -/
theorem exists_orthogonal_gelbrichDist_eq {d : ℕ} {X Y : Matrix.SymmFrobenius (Fin d)}
    (hX : X ∈ ProperCone.psdCone (Fin d)) (hY : Y ∈ ProperCone.psdCone (Fin d)) :
    ∃ U : Matrix (Fin d) (Fin d) ℝ, Uᵀ * U = 1 ∧
      gelbrichDist X Y ^ 2 =
        ((CFC.sqrt X.toMatrix - CFC.sqrt Y.toMatrix * U)ᵀ *
          (CFC.sqrt X.toMatrix - CFC.sqrt Y.toMatrix * U)).trace := by
  open scoped Matrix.Norms.Frobenius in
  have hleast := Matrix.isLeast_frobenius_sub_sq_orthogonal_eq_gaussianWassersteinSq
    (CFC.sqrt X.toMatrix) (CFC.sqrt Y.toMatrix)
  rw [hX.sqrt_mul_transpose_sqrt, hY.sqrt_mul_transpose_sqrt] at hleast
  obtain ⟨U, hU, hUeq⟩ := hleast.1; dsimp only at hUeq
  exact ⟨U, hU, by
    rw [gelbrichDist_sq_eq hX hY, ← hUeq, Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]⟩

private lemma mul_transpose_right_orth_cancel {d : ℕ} {A U : Matrix (Fin d) (Fin d) ℝ}
    (hU : Uᵀ * U = 1) : (A * U) * (A * U)ᵀ = A * Aᵀ := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, mul_eq_one_comm.mp hU,
    Matrix.one_mul]

/-- Joint convexity of `(X, Y) ↦ d_G(X, Y)²` on
`ProperCone.psdCone (Fin d) ×ˢ ProperCone.psdCone (Fin d)`. -/
theorem convexOn_gelbrichDist_sq_prod (d : ℕ) :
    ConvexOn ℝ ((ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))) ×ˢ
      (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))))
      (fun p : Matrix.SymmFrobenius (Fin d) × Matrix.SymmFrobenius (Fin d) ↦
        gelbrichDist p.1 p.2 ^ 2) := by
  refine ⟨(ProperCone.psdCone (Fin d)).convex.prod (ProperCone.psdCone (Fin d)).convex, ?_⟩
  rintro ⟨X₁, Y₁⟩ ⟨hX₁, hY₁⟩ ⟨X₂, Y₂⟩ ⟨hX₂, hY₂⟩ a b ha hb hab
  have hblock : ∀ {X Y : Matrix.SymmFrobenius (Fin d)}, X ∈ ProperCone.psdCone (Fin d) →
    Y ∈ ProperCone.psdCone (Fin d) →
      ∃ C : Matrix (Fin d) (Fin d) ℝ, (Matrix.fromBlocks X.toMatrix C Cᵀ Y.toMatrix).PosSemidef ∧
        C.trace = (CFC.sqrt (CFC.sqrt X.toMatrix * Y.toMatrix * CFC.sqrt X.toMatrix)).trace := by
    intro X Y hX hY; obtain ⟨U, hU, hEq⟩ := exists_orthogonal_gelbrichDist_eq hX hY
    refine ⟨CFC.sqrt X.toMatrix * (CFC.sqrt Y.toMatrix * U)ᵀ, ?_, ?_⟩
    · have hY' := (mul_transpose_right_orth_cancel (A := CFC.sqrt Y.toMatrix) hU).trans
        hY.sqrt_mul_transpose_sqrt
      simpa only [hX.sqrt_mul_transpose_sqrt, hY',
        show (CFC.sqrt Y.toMatrix * U) * (CFC.sqrt X.toMatrix)ᵀ =
          (CFC.sqrt X.toMatrix * (CFC.sqrt Y.toMatrix * U)ᵀ)ᵀ by simp [Matrix.transpose_mul]] using
        posSemidef_fromBlocks_mul_transpose (CFC.sqrt X.toMatrix) (CFC.sqrt Y.toMatrix * U)
    · open scoped Matrix.Norms.Frobenius in
      have h1 := Matrix.frobenius_sub_mul_sq_eq (CFC.sqrt X.toMatrix) (CFC.sqrt Y.toMatrix) hU
      simp only [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, sqrt_transpose_self,
        CFC.sqrt_mul_sqrt_self _ hX.nonneg, CFC.sqrt_mul_sqrt_self _ hY.nonneg] at h1
      have hcross : (CFC.sqrt X.toMatrix * (CFC.sqrt Y.toMatrix * U)ᵀ).trace =
          (CFC.sqrt X.toMatrix * CFC.sqrt Y.toMatrix * U).trace := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
          sqrt_transpose_self, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      rw [gelbrichDist_sq_eq hX hY, TauCeti.gaussianWassersteinSq_def] at hEq
      simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hEq; linarith
  obtain ⟨C₁, hB₁, htrC₁⟩ := hblock hX₁ hY₁; obtain ⟨C₂, hB₂, htrC₂⟩ := hblock hX₂ hY₂
  have hBcomb : (Matrix.fromBlocks (a • X₁.toMatrix + b • X₂.toMatrix) (a • C₁ + b • C₂)
      (a • C₁ + b • C₂)ᵀ (a • Y₁.toMatrix + b • Y₂.toMatrix)).PosSemidef := by
    simpa [Matrix.fromBlocks_smul, Matrix.fromBlocks_add, Matrix.transpose_add,
      Matrix.transpose_smul] using (hB₁.smul ha).add (hB₂.smul hb)
  have hbound := (le_abs_self _).trans
    (MeasureTheory.abs_trace_le_trace_sqrt_of_posSemidef_fromBlocks hBcomb)
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htrC₁, htrC₂] at hbound
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rw [gelbrichDist_sq_eq ((ProperCone.psdCone (Fin d)).convex hX₁ hX₂ ha hb hab)
    ((ProperCone.psdCone (Fin d)).convex hY₁ hY₂ ha hb hab),
    gelbrichDist_sq_eq hX₁ hY₁, gelbrichDist_sq_eq hX₂ hY₂, TauCeti.gaussianWassersteinSq_def,
    TauCeti.gaussianWassersteinSq_def, TauCeti.gaussianWassersteinSq_def]
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, map_add, map_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; linarith

/-- Convexity of `X ↦ d_G(Y, X)²` on `ProperCone.psdCone (Fin d)` for fixed
`Y ∈ ProperCone.psdCone (Fin d)`. -/
theorem convexOn_gelbrichDist_sq {d : ℕ} {Y : Matrix.SymmFrobenius (Fin d)}
    (hY : Y ∈ ProperCone.psdCone (Fin d)) :
    ConvexOn ℝ (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d)))
      (fun X ↦ gelbrichDist Y X ^ 2) :=
  ⟨(ProperCone.psdCone (Fin d)).convex, fun X₁ hX₁ X₂ hX₂ a b ha hb hab ↦ by
    simpa only [Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hab, one_smul] using
      (convexOn_gelbrichDist_sq_prod d).2 (x := (Y, X₁)) ⟨hY, hX₁⟩ (y := (Y, X₂)) ⟨hY, hX₂⟩
        ha hb hab⟩

end GelbrichDistance

/-! ### 3. Powers–Størmer Inequality, `LEM:matrixBounds`, and Continuity of `d_G` -/

section MatrixBounds

/-- **Powers–Størmer inequality** (`[Lemma 4.1]{powers1970free}`): for positive semidefinite
matrices `A, B : Matrix (Fin d) (Fin d) ℝ`,
$\lVert A^{1/2} - B^{1/2} \rVert_F^2 \le \lVert A - B \rVert_*$. -/
theorem powers_stormer_frobenius_le_nuclearNorm {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((CFC.sqrt A - CFC.sqrt B) * (CFC.sqrt A - CFC.sqrt B)).trace ≤
      Matrix.nuclearNorm (A - B) := by
  let SA := CFC.sqrt A; let SB := CFC.sqrt B; let D := SA - SB; let S := SA + SB
  have hSA : SA.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hSB : SB.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hD : D.IsHermitian := hSA.isHermitian.sub hSB.isHermitian
  obtain ⟨U, hUtU, hUUt, hDspec⟩ := spectral_data hD
  let sgn : Fin d → ℝ := fun i ↦ if 0 ≤ hD.eigenvalues i then 1 else -1
  have hsgn : ∀ i, sgn i * hD.eigenvalues i = |hD.eigenvalues i| := fun i ↦ by
    dsimp [sgn]; split_ifs with h <;> [rw [one_mul, abs_of_nonneg h];
      rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]]
  let Q := U * Matrix.diagonal sgn * Uᵀ
  have hQ_orth : Qᵀ * Q = 1 := by
    rw [show Qᵀ = Q by simp [Q, Matrix.mul_assoc], conj_diag_mul hUtU,
      diagonal_congr_apply (g := fun _ ↦ 1) fun i ↦ by dsimp [sgn]; split_ifs <;> norm_num]
    simpa [Matrix.diagonal_one] using hUUt
  have hQD : Q * D = U * Matrix.diagonal (fun i ↦ |hD.eigenvalues i|) * Uᵀ := by
    conv_lhs => rw [hDspec]
    rw [conj_diag_mul hUtU]; exact diagonal_congr_apply hsgn
  have hQD_comm : Q * D = D * Q := by
    conv_rhs => rw [hDspec]
    rw [hQD, conj_diag_mul hUtU]; exact diagonal_congr_apply fun i ↦ by rw [mul_comm, hsgn]
  have htr_eq : ((A - B) * Q).trace = (S * (Q * D)).trace := by
    have hAsq : SA * SA = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
    have hBsq : SB * SB = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
    have hAB : A - B = (1 / 2 : ℝ) • (S * D + D * S) := by
      rw [show S * D + D * S = (2 : ℝ) • (A - B) by
        simp only [S, D, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
          hAsq, hBsq, two_smul]; abel, smul_smul]; norm_num
    rw [hAB, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, Matrix.mul_assoc,
      ← hQD_comm, Matrix.trace_mul_cycle D S Q, Matrix.trace_mul_comm (Q * D) S]
    simp only [smul_eq_mul]; ring
  have hlow : (D * D).trace ≤ (S * (Q * D)).trace := by
    have htrS : (S * (Q * D)).trace = ∑ i : Fin d, |hD.eigenvalues i| * (Uᵀ * S * U) i i := by
      rw [show S * (Q * D) = (S * U * Matrix.diagonal (fun i ↦ |hD.eigenvalues i|)) * Uᵀ by
        rw [hQD]; simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have htrD : (D * D).trace = ∑ i : Fin d, |hD.eigenvalues i| ^ 2 := by
      conv_lhs => rw [hDspec]
      simpa [sq_abs] using trace_conj_diag_sq hUtU hD.eigenvalues
    have hUDU : Uᵀ * D * U = Matrix.diagonal hD.eigenvalues := by
      conv_lhs => rw [hDspec]
      rw [← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ, hUtU, Matrix.one_mul, Matrix.mul_assoc,
        hUtU, Matrix.mul_one]
    rw [htrS, htrD]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sq]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hdiag : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.PosSemidef → 0 ≤ (Uᵀ * M * U) i i :=
      fun M hM ↦ by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hM.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
    have hd1 := hdiag (S - D) (by rw [show S - D = (2 : ℝ) • SB by
      simp only [S, D, two_smul]; abel]; exact hSB.smul zero_le_two)
    have hd2 := hdiag (S + D) (by rw [show S + D = (2 : ℝ) • SA by
      simp only [S, D, two_smul]; abel]; exact hSA.smul zero_le_two)
    rw [Matrix.mul_sub, Matrix.sub_mul, hUDU, Matrix.sub_apply, Matrix.diagonal_apply_eq] at hd1
    rw [Matrix.mul_add, Matrix.add_mul, hUDU, Matrix.add_apply, Matrix.diagonal_apply_eq] at hd2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hQ_op : @Norm.norm (Matrix (Fin d) (Fin d) ℝ)
      Matrix.instL2OpNormedAddCommGroup.toNorm Q ≤ 1 := by
    open scoped Matrix.Norms.L2Operator in
    rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, hQ_orth, sub_self]; exact Matrix.PosSemidef.zero
  have hup : ((A - B) * Q).trace ≤ Matrix.nuclearNorm (A - B) :=
    (le_abs_self _).trans (Matrix.abs_trace_mul_le_nuclearNorm_of_opNorm_le_one hQ_op)
  linarith

/-- `LEM:matrixBounds` (first bound): for `X, Y ∈ ProperCone.psdCone (Fin d)`,
$\lVert X - Y \rVert_F \le \sqrt{d}(\sqrt{\lVert X \rVert_F} + \sqrt{\lVert Y \rVert_F}) d_G(X, Y)$.
-/
theorem matrixBounds_frobenius_le {d : ℕ} {X Y : Matrix.SymmFrobenius (Fin d)}
    (hX : X ∈ ProperCone.psdCone (Fin d)) (hY : Y ∈ ProperCone.psdCone (Fin d)) :
    ‖X - Y‖ ≤ Real.sqrt d * (Real.sqrt ‖X‖ + Real.sqrt ‖Y‖) * gelbrichDist X Y := by
  obtain ⟨U, hU, hEq⟩ := exists_orthogonal_gelbrichDist_eq hX hY
  let P := CFC.sqrt X.toMatrix; let Q := CFC.sqrt Y.toMatrix * U
  have hPPt : P * Pᵀ = X.toMatrix := hX.sqrt_mul_transpose_sqrt
  have hQQt : Q * Qᵀ = Y.toMatrix :=
    (mul_transpose_right_orth_cancel hU).trans hY.sqrt_mul_transpose_sqrt
  open scoped Matrix.Norms.Frobenius in
  have hop : ∀ {M : Matrix (Fin d) (Fin d) ℝ} {Z : Matrix.SymmFrobenius (Fin d)},
      Z ∈ ProperCone.psdCone (Fin d) → Mᵀ * M = Z.toMatrix ∨ M * Mᵀ = Z.toMatrix →
      ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt (Real.sqrt d * ‖Z‖) :=
    fun {M Z} hZ hMZ ↦ (Matrix.l2_opNorm_le_frobeniusNorm M).trans <| by
      rw [← Real.sqrt_sq (norm_nonneg M), Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
      rcases hMZ with h | h
      · exact h ▸ Real.sqrt_le_sqrt (trace_le_sqrt_mul_norm_of_mem_psdCone hZ)
      · rw [Matrix.trace_mul_comm, h]
        exact Real.sqrt_le_sqrt (trace_le_sqrt_mul_norm_of_mem_psdCone hZ)
  open scoped Matrix.Norms.Frobenius in
  have hPQ : ‖P - Q‖ = gelbrichDist X Y := (sq_eq_sq₀ (norm_nonneg _) (gelbrichDist_nonneg X Y)).mp
    (by rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, hEq])
  open scoped Matrix.Norms.Frobenius in
  have hPQt : ‖(P - Q)ᵀ‖ = ‖P - Q‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.transpose_transpose]
    rw [Matrix.trace_mul_comm]
  have hsq_d : Real.sqrt (Real.sqrt d) ≤ Real.sqrt d := by
    by_cases hd : d = 0
    · simp [hd]
    · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
      exact Real.sqrt_le_sqrt
        (by nlinarith [Real.sq_sqrt (Nat.cast_nonneg d), Real.sqrt_le_sqrt hd1, Real.sqrt_one])
  open scoped Matrix.Norms.Frobenius in
  calc ‖X - Y‖ = ‖P * (P - Q)ᵀ + (P - Q) * Qᵀ‖ := by
        change ‖(X - Y).toMatrix‖ = _
        rw [map_sub, ← hPPt, ← hQQt, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
        congr 1; abel
    _ ≤ ‖P * (P - Q)ᵀ‖ + ‖(P - Q) * Qᵀ‖ := norm_add_le _ _
    _ ≤ ‖P.toEuclideanLin.toContinuousLinearMap‖ * ‖(P - Q)ᵀ‖ +
          ‖Qᵀ.toEuclideanLin.toContinuousLinearMap‖ * ‖P - Q‖ :=
        add_le_add (Matrix.frobenius_norm_mul_le_opNorm_mul _ _)
          (Matrix.frobenius_norm_mul_le_mul_opNorm _ _)
    _ = (‖P.toEuclideanLin.toContinuousLinearMap‖ +
          ‖Qᵀ.toEuclideanLin.toContinuousLinearMap‖) * gelbrichDist X Y := by rw [hPQt, hPQ]; ring
    _ ≤ (Real.sqrt (Real.sqrt d * ‖X‖) + Real.sqrt (Real.sqrt d * ‖Y‖)) * gelbrichDist X Y :=
        mul_le_mul_of_nonneg_right (add_le_add (hop hX (Or.inr hPPt))
          (hop hY (Or.inl (by rwa [Matrix.transpose_transpose])))) (gelbrichDist_nonneg _ _)
    _ = Real.sqrt (Real.sqrt d) * (Real.sqrt ‖X‖ + Real.sqrt ‖Y‖) * gelbrichDist X Y := by
        rw [Real.sqrt_mul (Real.sqrt_nonneg d), Real.sqrt_mul (Real.sqrt_nonneg d)]; ring
    _ ≤ Real.sqrt d * (Real.sqrt ‖X‖ + Real.sqrt ‖Y‖) * gelbrichDist X Y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq_d
          (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (gelbrichDist_nonneg X Y)

/-- Sharper Powers–Størmer bound: `d_G(X, Y)² ≤ √d * ‖X - Y‖` for
`X, Y ∈ ProperCone.psdCone (Fin d)`. -/
theorem gelbrichDist_sq_le_sqrt_mul_norm {d : ℕ} {X Y : Matrix.SymmFrobenius (Fin d)}
    (hX : X ∈ ProperCone.psdCone (Fin d)) (hY : Y ∈ ProperCone.psdCone (Fin d)) :
    gelbrichDist X Y ^ 2 ≤ Real.sqrt d * ‖X - Y‖ := by
  have h1 := gelbrichDist_le_frobenius_sub_factors hX.sqrt_mul_transpose_sqrt.symm
    hY.sqrt_mul_transpose_sqrt.symm
  rw [Matrix.transpose_sub, sqrt_transpose_self, sqrt_transpose_self] at h1
  have h2 := powers_stormer_frobenius_le_nuclearNorm hX hY
  open scoped Matrix.Norms.Frobenius in
  have h3 := Matrix.nuclearNorm_le_sqrt_mul_frobeniusNorm (X.toMatrix - Y.toMatrix)
  simp only [Fintype.card_fin, min_self] at h3; change _ ≤ Real.sqrt d * ‖X - Y‖ at h3; linarith

/-- `LEM:matrixBounds` (second bound): $d_G(X, Y) \le \sqrt{d \, \lVert X - Y \rVert_F}$. -/
theorem matrixBounds_gelbrich_le {d : ℕ} {X Y : Matrix.SymmFrobenius (Fin d)}
    (hX : X ∈ ProperCone.psdCone (Fin d)) (hY : Y ∈ ProperCone.psdCone (Fin d)) :
    gelbrichDist X Y ≤ Real.sqrt (d * ‖X - Y‖) := by
  have hsd : Real.sqrt d ≤ (d : ℝ) := by
    by_cases hd : d = 0
    · simp [hd]
    · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  rw [← Real.sqrt_sq (gelbrichDist_nonneg X Y)]
  exact Real.sqrt_le_sqrt ((gelbrichDist_sq_le_sqrt_mul_norm hX hY).trans
    (mul_le_mul_of_nonneg_right hsd (norm_nonneg _)))

/-- Joint continuity of `gelbrichDist` on `ProperCone.psdCone (Fin d) ×ˢ ProperCone.psdCone (Fin d)`
via triangle inequality
and `LEM:matrixBounds` (1/2-Hölder continuity). -/
theorem continuousOn_gelbrichDist (d : ℕ) :
    ContinuousOn (fun p : Matrix.SymmFrobenius (Fin d) × Matrix.SymmFrobenius (Fin d) ↦
      gelbrichDist p.1 p.2)
      ((ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))) ×ˢ
        (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d)))) := by
  rw [Metric.continuousOn_iff]; rintro ⟨X, Y⟩ ⟨hX, hY⟩ ε hε
  by_cases hd : d = 0
  · refine ⟨1, zero_lt_one, fun ⟨X', Y'⟩ ⟨hX', hY'⟩ _ ↦ ?_⟩
    have h1 := matrixBounds_gelbrich_le hX' hY'; have h2 := matrixBounds_gelbrich_le hX hY
    simp only [hd, Nat.cast_zero, zero_mul, Real.sqrt_zero] at h1 h2
    rw [le_antisymm h1 (gelbrichDist_nonneg X' Y'), le_antisymm h2 (gelbrichDist_nonneg X Y)]
    simpa using hε
  · have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    refine ⟨(ε / 2) ^ 2 / d, by positivity, fun ⟨X', Y'⟩ ⟨hX', hY'⟩ hdist ↦ ?_⟩
    have hstep : ∀ {A B : Matrix.SymmFrobenius (Fin d)}, A ∈ ProperCone.psdCone (Fin d) →
      B ∈ ProperCone.psdCone (Fin d) →
        ‖A - B‖ < (ε / 2) ^ 2 / d → gelbrichDist A B < ε / 2 := fun {A B} hA hB hlt ↦
      (matrixBounds_gelbrich_le hA hB).trans_lt <| by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / 2),
          show (ε / 2) ^ 2 = d * ((ε / 2) ^ 2 / d) by rw [mul_div_cancel₀ _ hdpos.ne']]
        exact Real.sqrt_lt_sqrt (mul_nonneg hdpos.le (norm_nonneg _))
          (mul_lt_mul_of_pos_left hlt hdpos)
    have hgx := hstep hX' hX (by simpa [dist_eq_norm] using (le_max_left _ _).trans_lt hdist)
    have hgy := hstep hY' hY (by simpa [dist_eq_norm] using (le_max_right _ _).trans_lt hdist)
    have h1 := gelbrichDist_triangle hX' hX hY'; have h2 := gelbrichDist_triangle hX hY hY'
    have h3 := gelbrichDist_triangle hX hX' hY; have h4 := gelbrichDist_triangle hX' hY' hY
    rw [gelbrichDist_comm hY hY'] at h2; rw [gelbrichDist_comm hX hX'] at h3
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end MatrixBounds

/-! ### 4. Minimum Eigenvalue, Weyl 1-Lipschitz, Concavity, and `LEM:gelbrichShiftBound` -/

section MinEigenvalue

/-- Loewner characterization of `Matrix.minEig` on `Matrix.SymmFrobenius (Fin d)`:
for `0 < d`, `(X.toMatrix - c • 1).PosSemidef ↔ c ≤ Matrix.minEig X.toMatrix`. -/
theorem symm_posSemidef_sub_smul_one_iff_le_minEig {d : ℕ} (hd : 0 < d)
    (X : Matrix.SymmFrobenius (Fin d)) (c : ℝ) :
    (X.toMatrix - c • 1).PosSemidef ↔ c ≤ Matrix.minEig X.toMatrix := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [← Matrix.le_iff, Matrix.le_minEig_iff_smul_one_le X.isHermitian_toMatrix]

/-- For `d` with `[NeZero d]`, `Matrix.minEig X.toMatrix` equals
`X.isHermitian_toMatrix.minEigenvalue`. -/
theorem symm_minEig_eq_minEigenvalue {d : ℕ} [NeZero d] (X : Matrix.SymmFrobenius (Fin d)) :
    Matrix.minEig X.toMatrix = X.isHermitian_toMatrix.minEigenvalue := by
  have hH := X.isHermitian_toMatrix
  apply le_antisymm
  · obtain ⟨j, hj⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    let v : EuclideanSpace ℝ (Fin d) := hH.eigenvectorBasis j
    have hv : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
    have hray := Matrix.minEig_mul_norm_sq_le_inner hH v
    have hdot : ⟪v, X.toMatrix.toEuclideanLin v⟫ = v.ofLp ⬝ᵥ (X.toMatrix *ᵥ v.ofLp) := by
      simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm]
    rw [hv, one_pow, mul_one, hdot] at hray
    have hev : v.ofLp ⬝ᵥ (X.toMatrix *ᵥ v.ofLp) = hH.minEigenvalue := by
      rw [← hj]
      simpa [v] using (hH.eigenvalues_eq j).symm
    exact hray.trans_eq hev
  · rw [Matrix.minEig_def]
    refine le_csInf ?_ ?_
    · exact ⟨_, EuclideanSpace.single 0 (1 : ℝ), by simp [PiLp.norm_single], rfl⟩
    · rintro r ⟨v, hv, rfl⟩
      simpa [hv] using hH.minEigenvalue_mul_norm_sq_le_re_inner v

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_toMatrix_eq_norm {d : ℕ} (X : Matrix.SymmFrobenius (Fin d)) :
    ‖X.toMatrix‖ = ‖X‖ := by
  rw [← Real.sqrt_sq (norm_nonneg X.toMatrix), ← Real.sqrt_sq (norm_nonneg X),
    Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, X.transpose_toMatrix,
    X.norm_sq_eq_trace_sq]

/-- **Weyl's 1-Lipschitz bound** via `IsHermitian.abs_minEigenvalue_sub_le_l2_opNorm` and
`Matrix.l2_opNorm_le_frobenius`:
`|Matrix.minEig X.toMatrix - Matrix.minEig Y.toMatrix| ≤ ‖X - Y‖`. -/
theorem symm_abs_minEig_sub_le_norm {d : ℕ} (X Y : Matrix.SymmFrobenius (Fin d)) :
    |Matrix.minEig X.toMatrix - Matrix.minEig Y.toMatrix| ≤ ‖X - Y‖ := by
  by_cases hd : 0 < d
  · have : NeZero d := ⟨hd.ne'⟩
    rw [symm_minEig_eq_minEigenvalue X, symm_minEig_eq_minEigenvalue Y]
    calc |X.isHermitian_toMatrix.minEigenvalue - Y.isHermitian_toMatrix.minEigenvalue|
        ≤ @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
            (X.toMatrix - Y.toMatrix) :=
          X.isHermitian_toMatrix.abs_minEigenvalue_sub_le_l2_opNorm Y.isHermitian_toMatrix
      _ ≤ ‖X - Y‖ := by
          open scoped Matrix.Norms.Frobenius in
          have h := Matrix.l2_opNorm_le_frobenius (X - Y).toMatrix
          rw [map_sub] at h
          exact h.trans_eq (frobenius_toMatrix_eq_norm (X - Y))
  · have : IsEmpty (Fin d) := ⟨fun i ↦ hd (Nat.zero_lt_of_lt i.isLt)⟩
    rw [Subsingleton.elim X Y, sub_self, abs_zero]; exact norm_nonneg _

/-- Continuity of `X ↦ Matrix.minEig X.toMatrix` on `Matrix.SymmFrobenius (Fin d)`. -/
theorem continuous_symm_minEig (d : ℕ) :
    Continuous (fun X : Matrix.SymmFrobenius (Fin d) ↦ Matrix.minEig X.toMatrix) :=
  LipschitzWith.continuous (K := 1) fun X Y ↦ by
    simpa [edist_dist, dist_eq_norm, Real.dist_eq] using
      ENNReal.ofReal_le_ofReal (symm_abs_minEig_sub_le_norm X Y)

/-- Concavity of `X ↦ Matrix.minEig X.toMatrix` on `Set.univ`. -/
theorem concaveOn_symm_minEig (d : ℕ) :
    ConcaveOn ℝ Set.univ (fun X : Matrix.SymmFrobenius (Fin d) ↦ Matrix.minEig X.toMatrix) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb _ ↦ ?_⟩
  by_cases hd : 0 < d
  · have hXa := ((symm_posSemidef_sub_smul_one_iff_le_minEig hd X _).mpr le_rfl).smul ha
    have hYb := ((symm_posSemidef_sub_smul_one_iff_le_minEig hd Y _).mpr le_rfl).smul hb
    change a * Matrix.minEig X.toMatrix + b * Matrix.minEig Y.toMatrix ≤
      Matrix.minEig (a • X + b • Y).toMatrix
    refine (symm_posSemidef_sub_smul_one_iff_le_minEig hd (a • X + b • Y) _).mp ?_
    have hsum : (a • X + b • Y).toMatrix -
        (a * Matrix.minEig X.toMatrix +
          b * Matrix.minEig Y.toMatrix) • (1 : Matrix (Fin d) (Fin d) ℝ) =
        a • (X.toMatrix - Matrix.minEig X.toMatrix • 1) +
          b • (Y.toMatrix - Matrix.minEig Y.toMatrix • 1) := by
      simp only [map_add, map_smul, smul_sub, smul_smul, add_smul]; abel
    rw [hsum]; exact hXa.add hYb
  · have : IsEmpty (Fin d) := ⟨fun i ↦ hd (Nat.zero_lt_of_lt i.isLt)⟩
    have hempty : ∀ M : Matrix (Fin d) (Fin d) ℝ,
        {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ r = ⟪v, M.toEuclideanLin v⟫} = ∅ :=
      fun M ↦ Set.eq_empty_of_forall_notMem fun _ ⟨v, hv, _⟩ ↦ by
        have hv0 : v = 0 := Subsingleton.elim v 0
        simp [hv0] at hv
    change a * Matrix.minEig X.toMatrix + b * Matrix.minEig Y.toMatrix ≤
      Matrix.minEig (a • X + b • Y).toMatrix
    rw [Matrix.minEig_def, Matrix.minEig_def, Matrix.minEig_def, hempty, hempty, hempty]
    simp

/-- `LEM:gelbrichShiftBound`: for `X ∈ ProperCone.psdCone (Fin d)` and `0 ≤ t`,
$d_G(X, X + t I) \le \sqrt{d \, t}$. -/
theorem gelbrichShiftBound {d : ℕ} {X : Matrix.SymmFrobenius (Fin d)}
    (hX : X ∈ ProperCone.psdCone (Fin d))
    {t : ℝ} (ht : 0 ≤ t) : gelbrichDist X (X + t • symmOne d) ≤ Real.sqrt (d * t) := by
  have hH := X.isHermitian_toMatrix; obtain ⟨U, hUtU, hUUt, hspec⟩ := spectral_data hH
  let sqD : Fin d → ℝ := fun i ↦ Real.sqrt (hH.eigenvalues i)
  let sqDt : Fin d → ℝ := fun i ↦ Real.sqrt (hH.eigenvalues i + t)
  let L := U * Matrix.diagonal sqD * Uᵀ; let M := U * Matrix.diagonal sqDt * Uᵀ
  have hsq : ∀ {f : Fin d → ℝ}, (U * Matrix.diagonal f * Uᵀ) * (U * Matrix.diagonal f * Uᵀ)ᵀ =
      U * Matrix.diagonal (fun i ↦ f i ^ 2) * Uᵀ := fun {f} ↦ by
    rw [show (U * Matrix.diagonal f * Uᵀ)ᵀ = U * Matrix.diagonal f * Uᵀ by simp [Matrix.mul_assoc],
      conj_diag_mul hUtU]; simp only [sq]
  have hLLt : X.toMatrix = L * Lᵀ := by
    rw [hsq, hspec]; congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp [sqD, Real.sq_sqrt (hX.eigenvalues_nonneg i)]
    · simp [Matrix.diagonal, hij]
  have hMMt : (X + t • symmOne d).toMatrix = M * Mᵀ := by
    rw [hsq, map_add, map_smul, toMatrix_symmOne, hspec,
      show t • (1 : Matrix (Fin d) (Fin d) ℝ) = U * Matrix.diagonal (fun _ ↦ t) * Uᵀ by
        rw [show Matrix.diagonal (fun _ : Fin d ↦ t) = t • (1 : Matrix (Fin d) (Fin d) ℝ) by
            ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij],
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUt],
      ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp [sqDt, Real.sq_sqrt (add_nonneg (hX.eigenvalues_nonneg i) ht)]
    · simp [Matrix.diagonal, hij]
  have htr : ((L - M)ᵀ * (L - M)).trace = ∑ i : Fin d, (sqD i - sqDt i) ^ 2 := by
    rw [Matrix.transpose_sub, show Lᵀ = L by simp [L, Matrix.mul_assoc],
      show Mᵀ = M by simp [M, Matrix.mul_assoc],
      show L - M = U * Matrix.diagonal (fun i ↦ sqD i - sqDt i) * Uᵀ by
        simp only [L, M, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]]
    exact trace_conj_diag_sq hUtU _
  have hsum_le : ∑ i : Fin d, (sqD i - sqDt i) ^ 2 ≤ d * t := by
    calc ∑ i : Fin d, (sqD i - sqDt i) ^ 2
        ≤ ∑ _ : Fin d, t := Finset.sum_le_sum fun i _ ↦ by
          have ha := hX.eigenvalues_nonneg i
          have h1 : sqD i ^ 2 = hH.eigenvalues i := Real.sq_sqrt ha
          have h2 : sqDt i ^ 2 = hH.eigenvalues i + t := Real.sq_sqrt (add_nonneg ha ht)
          have hmono : sqD i ≤ sqDt i := Real.sqrt_le_sqrt (by linarith)
          nlinarith [Real.sqrt_nonneg (hH.eigenvalues i)]
      _ = d * t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Real.sqrt_sq (gelbrichDist_nonneg X (X + t • symmOne d))]
  exact Real.sqrt_le_sqrt
    ((gelbrichDist_le_frobenius_sub_factors hLLt hMMt).trans (htr.trans_le hsum_le))

end MinEigenvalue

/-! ### 5. `DEF:Geodesic Metric Space` (`TauCeti.IsGeodesicSpace`) and Geodesics -/

section Geodesics

/-- Definiteness of `gelbrichDist` on `ProperCone.psdCone (Fin d)`: `d_G(A, B) = 0` implies
`A = B`. -/
theorem eq_of_gelbrichDist_eq_zero {d : ℕ} {A B : Matrix.SymmFrobenius (Fin d)}
    (hA : A ∈ ProperCone.psdCone (Fin d)) (hB : B ∈ ProperCone.psdCone (Fin d))
      (h0 : gelbrichDist A B = 0) : A = B := by
  obtain ⟨U, hU, hopt⟩ := exists_orthogonal_gelbrichDist_eq hA hB
  open scoped Matrix.Norms.Frobenius in
  have hnorm0 : ‖CFC.sqrt A.toMatrix - CFC.sqrt B.toMatrix * U‖ = 0 := by
    have hsq : ‖CFC.sqrt A.toMatrix - CFC.sqrt B.toMatrix * U‖ ^ 2 = 0 := by
      rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, ← hopt, h0, zero_pow two_ne_zero]
    exact sq_eq_zero_iff.mp hsq
  have hfac : CFC.sqrt A.toMatrix = CFC.sqrt B.toMatrix * U :=
    sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  apply Matrix.SymmFrobenius.toMatrix_injective
  calc A.toMatrix = CFC.sqrt A.toMatrix * (CFC.sqrt A.toMatrix)ᵀ := hA.sqrt_mul_transpose_sqrt.symm
    _ = (CFC.sqrt B.toMatrix * U) * (CFC.sqrt B.toMatrix * U)ᵀ := by rw [hfac]
    _ = CFC.sqrt B.toMatrix * (CFC.sqrt B.toMatrix)ᵀ := mul_transpose_right_orth_cancel hU
    _ = B.toMatrix := hB.sqrt_mul_transpose_sqrt

/-- The positive semidefinite cone $\mathbb{S}_+^d$ equipped with the Gelbrich metric $d_G$. -/
@[ext]
structure GelbrichPSD (d : ℕ) where
  /-- Ambient symmetric matrix in `Matrix.SymmFrobenius (Fin d)`. -/
  val : Matrix.SymmFrobenius (Fin d)
  /-- Positive semidefiniteness membership `val ∈ ProperCone.psdCone (Fin d)`. -/
  psd : val ∈ ProperCone.psdCone (Fin d)

/-- `MetricSpace` on `GelbrichPSD d` given by the Gelbrich distance `gelbrichDist`. -/
instance instMetricSpaceGelbrichPSD (d : ℕ) : MetricSpace (GelbrichPSD d) where
  dist A B := gelbrichDist A.val B.val
  dist_self A := gelbrichDist_self A.psd
  dist_comm A B := gelbrichDist_comm A.psd B.psd
  dist_triangle A B C := gelbrichDist_triangle A.psd B.psd C.psd
  eq_of_dist_eq_zero {A B} h := GelbrichPSD.ext (eq_of_gelbrichDist_eq_zero A.psd B.psd h)

/-- Distance on `GelbrichPSD d` equals `gelbrichDist`. -/
@[simp]
lemma dist_gelbrichPSD {d : ℕ} (A B : GelbrichPSD d) :
    dist A B = gelbrichDist A.val B.val := by rfl

/-- The Loewner-bounded cone $\{Y \in \mathbb{S}_+^d \mid Y \succeq c I\}$ (`c > 0`) equipped
with the Gelbrich metric $d_G$. -/
@[ext]
structure GelbrichLoewner (d : ℕ) (c : {r : ℝ // 0 < r}) where
  /-- Ambient symmetric matrix in `Matrix.SymmFrobenius (Fin d)`. -/
  val : Matrix.SymmFrobenius (Fin d)
  /-- Loewner lower bound `val - c I ⪰ 0`. -/
  loewner : (val.toMatrix - c.1 • 1).PosSemidef

/-- Every element of `GelbrichLoewner d c` lies in `ProperCone.psdCone (Fin d)`. -/
theorem GelbrichLoewner.psd {d : ℕ} {c : {r : ℝ // 0 < r}} (A : GelbrichLoewner d c) :
    A.val ∈ ProperCone.psdCone (Fin d) :=
  ProperCone.mem_psdCone_iff.mpr <|
    (show A.val.toMatrix = c.1 • 1 + (A.val.toMatrix - c.1 • 1) by abel) ▸
      (Matrix.PosSemidef.one.smul c.2.le).add A.loewner

/-- `MetricSpace` on `GelbrichLoewner d c` given by the Gelbrich distance `gelbrichDist`. -/
instance instMetricSpaceGelbrichLoewner (d : ℕ) (c : {r : ℝ // 0 < r}) :
    MetricSpace (GelbrichLoewner d c) where
  dist A B := gelbrichDist A.val B.val
  dist_self A := gelbrichDist_self A.psd
  dist_comm A B := gelbrichDist_comm A.psd B.psd
  dist_triangle A B C := gelbrichDist_triangle A.psd B.psd C.psd
  eq_of_dist_eq_zero {A B} h := GelbrichLoewner.ext (eq_of_gelbrichDist_eq_zero A.psd B.psd h)

/-- Distance on `GelbrichLoewner d c` equals `gelbrichDist`. -/
@[simp]
lemma dist_gelbrichLoewner {d : ℕ} {c : {r : ℝ // 0 < r}} (A B : GelbrichLoewner d c) :
    dist A B = gelbrichDist A.val B.val := by rfl

private lemma geodesic_of_factor_segment {d : ℕ} {A B : Matrix.SymmFrobenius (Fin d)}
    (L₀ L₁ : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.toMatrix = L₀ * L₀ᵀ) (hB : B.toMatrix = L₁ * L₁ᵀ)
    (hopt : gelbrichDist A B ^ 2 = ((L₀ - L₁)ᵀ * (L₀ - L₁)).trace) :
    let γ : ℝ → Matrix.SymmFrobenius (Fin d) := fun s ↦
      let Ls := (1 - s) • L₀ + s • L₁
      Matrix.SymmFrobenius.ofIsSymm (Ls * Lsᵀ)
        (Matrix.isHermitian_iff_isSymm.mp (posSemidef_self_mul_transpose_fin Ls).isHermitian)
    γ 0 = A ∧ γ 1 = B ∧ (∀ s, γ s ∈ ProperCone.psdCone (Fin d)) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        gelbrichDist (γ s) (γ t) = |s - t| * gelbrichDist A B := by
  intro γ
  have hγ0 : γ 0 = A := Matrix.SymmFrobenius.toMatrix_injective (by simp [γ, hA])
  have hγ1 : γ 1 = B := Matrix.SymmFrobenius.toMatrix_injective (by simp [γ, hB])
  have hγpsd : ∀ s, γ s ∈ ProperCone.psdCone (Fin d) :=
    fun s ↦ ProperCone.mem_psdCone_iff.mpr (posSemidef_self_mul_transpose_fin _)
  have hle : ∀ s t : ℝ, gelbrichDist (γ s) (γ t) ≤ |s - t| * gelbrichDist A B := fun s t ↦ by
    have hdiff : ((1 - s) • L₀ + s • L₁) - ((1 - t) • L₀ + t • L₁) = (t - s) • (L₀ - L₁) := by
      ext i j; simp; ring
    refine (sq_le_sq₀ (gelbrichDist_nonneg _ _)
      (mul_nonneg (abs_nonneg _) (gelbrichDist_nonneg A B))).mp ?_
    calc gelbrichDist (γ s) (γ t) ^ 2
        ≤ ((((1 - s) • L₀ + s • L₁) - ((1 - t) • L₀ + t • L₁))ᵀ *
            (((1 - s) • L₀ + s • L₁) - ((1 - t) • L₀ + t • L₁))).trace :=
          gelbrichDist_le_frobenius_sub_factors rfl rfl
      _ = (t - s) ^ 2 * ((L₀ - L₁)ᵀ * (L₀ - L₁)).trace := by
          rw [hdiff, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
            Matrix.trace_smul, smul_eq_mul, smul_eq_mul]; ring
      _ = (|s - t| * gelbrichDist A B) ^ 2 := by rw [← hopt, mul_pow, sq_abs]; ring
  refine ⟨hγ0, hγ1, hγpsd, fun s hs t ht ↦ ?_⟩
  have hord : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 → u ≤ v →
      gelbrichDist (γ u) (γ v) = (v - u) * gelbrichDist A B := fun u v hu hv huv ↦ by
    have htri1 := gelbrichDist_triangle (hγpsd 0) (hγpsd u) (hγpsd 1)
    have htri2 := gelbrichDist_triangle (hγpsd u) (hγpsd v) (hγpsd 1)
    rw [hγ0, hγ1] at htri1; rw [hγ1] at htri2
    have h0u := hle 0 u; rw [hγ0, zero_sub, abs_neg, abs_of_nonneg hu.1] at h0u
    have huv' := hle u v; rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub] at huv'
    have hv1 := hle v 1; rw [hγ1, abs_of_nonpos (sub_nonpos.mpr hv.2), neg_sub] at hv1
    linarith
  rcases le_total s t with hst | hts
  · rw [hord s t hs ht hst, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
  · rw [gelbrichDist_comm (hγpsd s) (hγpsd t), hord t s ht hs hts,
      abs_of_nonneg (sub_nonneg.mpr hts)]

/-- `GelbrichPSD d` is a geodesic metric space (`TauCeti.IsGeodesicSpace`, Appendix B.4):
every pair `A, B ∈ ProperCone.psdCone (Fin d)` is joined by a constant-speed
Bures–Wasserstein geodesic segment. -/
instance instIsGeodesicSpaceGelbrichPSD (d : ℕ) : TauCeti.IsGeodesicSpace (GelbrichPSD d) where
  exists_isGeodesicSegment A B := by
    obtain ⟨U, hU, hopt⟩ := exists_orthogonal_gelbrichDist_eq A.psd B.psd
    have hB' := (mul_transpose_right_orth_cancel (A := CFC.sqrt B.val.toMatrix) hU).trans
      B.psd.sqrt_mul_transpose_sqrt
    have hgeo := geodesic_of_factor_segment (CFC.sqrt A.val.toMatrix)
      (CFC.sqrt B.val.toMatrix * U) A.psd.sqrt_mul_transpose_sqrt.symm hB'.symm hopt
    refine ⟨fun s ↦ ⟨_, hgeo.2.2.1 s⟩, GelbrichPSD.ext hgeo.1, GelbrichPSD.ext hgeo.2.1,
      fun s hs t ht ↦ hgeo.2.2.2 s hs t ht⟩

/-- Minimizing Bures–Wasserstein geodesics on `ProperCone.psdCone (Fin d)`: any
`A, B ∈ ProperCone.psdCone (Fin d)` are joined by a constant-speed minimizing geodesic
lying entirely in `ProperCone.psdCone (Fin d)`. -/
theorem exists_gelbrich_geodesic_psd {d : ℕ} {A B : Matrix.SymmFrobenius (Fin d)}
    (hA : A ∈ ProperCone.psdCone (Fin d)) (hB : B ∈ ProperCone.psdCone (Fin d)) :
    ∃ γ : ℝ → Matrix.SymmFrobenius (Fin d),
      γ 0 = A ∧ γ 1 = B ∧ (∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ ProperCone.psdCone (Fin d)) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          gelbrichDist (γ s) (γ t) = |s - t| * gelbrichDist A B := by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (⟨A, hA⟩ : GelbrichPSD d)
    ⟨B, hB⟩
  exact ⟨fun s ↦ (γ s).val, congr_arg GelbrichPSD.val hγ.source,
    congr_arg GelbrichPSD.val hγ.target, fun s _ ↦ (γ s).psd,
    fun s hs t ht ↦ hγ.dist_eq s hs t ht⟩

private lemma posSemidef_mul_transpose_sub_iff_transpose_mul_sub {d : ℕ}
    (W : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    (W * Wᵀ - c • 1).PosSemidef ↔ (Wᵀ * W - c • 1).PosSemidef := by
  obtain ⟨U, V, σ, hU, hV, _, hW⟩ := Matrix.exists_real_svd W
  have hsq : ∀ {P Q : Matrix (Fin d) (Fin d) ℝ}, Qᵀ * Q = 1 →
      (P * Matrix.diagonal σ * Qᵀ) * (P * Matrix.diagonal σ * Qᵀ)ᵀ =
        P * Matrix.diagonal (fun i ↦ σ i ^ 2) * Pᵀ := fun {P Q} hQ ↦ by
    calc _ = P * Matrix.diagonal σ * (Qᵀ * Q) * Matrix.diagonal σ * Pᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
      _ = _ := by
          rw [hQ]; simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.diagonal_mul_diagonal, sq]
  have h1 : W * Wᵀ = U * Matrix.diagonal (fun i ↦ σ i ^ 2) * Uᵀ := hW ▸ hsq hV
  have h2 : Wᵀ * W = V * Matrix.diagonal (fun i ↦ σ i ^ 2) * Vᵀ := by
    have hWt : Wᵀ = V * Matrix.diagonal σ * Uᵀ := by
      rw [hW, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    conv_lhs => rw [← Matrix.transpose_transpose W, hWt]
    simpa [Matrix.transpose_transpose] using hsq (P := V) (Q := U) hU
  rw [h1, h2, conj_diag_sub_smul_one (mul_eq_one_comm.mp hU),
    conj_diag_sub_smul_one (mul_eq_one_comm.mp hV),
    posSemidef_conj_diag_iff hU, posSemidef_conj_diag_iff hV]

private lemma posSemidef_sqrt_sub_smul_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hM : (M - (c ^ 2) • 1).PosSemidef) : (CFC.sqrt M - c • 1).PosSemidef := by
  have hMpsd : M.PosSemidef :=
    (show M = (c ^ 2) • 1 + (M - (c ^ 2) • 1) by abel) ▸
      (Matrix.PosSemidef.one.smul (sq_nonneg c)).add hM
  let R := CFC.sqrt M
  have hRpsd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hRH := hRpsd.isHermitian; obtain ⟨U, hUtU, hUUt, hRspec⟩ := spectral_data hRH
  have hMspec : M = U * Matrix.diagonal (fun i ↦ hRH.eigenvalues i ^ 2) * Uᵀ := by
    rw [← CFC.sqrt_mul_sqrt_self M hMpsd.nonneg]; change R * R = _
    conv_lhs => rw [hRspec]
    rw [conj_diag_mul hUtU]; simp only [sq]
  rw [hMspec, conj_diag_sub_smul_one hUUt, posSemidef_conj_diag_iff hUtU] at hM
  change (R - c • 1).PosSemidef
  rw [show R - c • 1 = U * Matrix.diagonal (fun i ↦ hRH.eigenvalues i - c) * Uᵀ by
    conv_lhs => rw [hRspec]; exact conj_diag_sub_smul_one hUUt _ _, posSemidef_conj_diag_iff hUtU]
  exact fun i ↦ sub_nonneg.mpr <|
    (sq_le_sq₀ hc (hRpsd.eigenvalues_nonneg i)).mp (sub_nonneg.mp (hM i))

/-- `GelbrichLoewner d c` (`c > 0`) is a geodesic metric space (`TauCeti.IsGeodesicSpace`,
Appendix B.4): every pair `A, B ⪰ c I` is joined by a Bures–Wasserstein geodesic segment staying
within `{Y | Y ⪰ c I}`. -/
instance instIsGeodesicSpaceGelbrichLoewner (d : ℕ) (c : {r : ℝ // 0 < r}) :
    TauCeti.IsGeodesicSpace (GelbrichLoewner d c) where
  exists_isGeodesicSegment A B := by
    have hA : A.val ∈ ProperCone.psdCone (Fin d) := A.psd
    have hB : B.val ∈ ProperCone.psdCone (Fin d) := B.psd
    have hAc := A.loewner; have hBc := B.loewner
    have hApd : A.val.toMatrix.PosDef :=
      (show A.val.toMatrix = c.1 • 1 + (A.val.toMatrix - c.1 • 1) by abel) ▸
        (Matrix.PosDef.one.smul c.2).add_posSemidef hAc
    let S := CFC.sqrt A.val.toMatrix; have hSt : Sᵀ = S := sqrt_transpose_self A.val.toMatrix
    have hSsq : S * S = A.val.toMatrix := CFC.sqrt_mul_sqrt_self A.val.toMatrix hA.nonneg
    have hSdet : S.det ≠ 0 := fun h0 ↦ by
      have hpos := hApd.det_pos; rw [← hSsq, Matrix.det_mul, h0, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hSdet)
    have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hSdet)
    let M := S * B.val.toMatrix * S
    have hSh : Sᴴ = S := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hSt
    have hMpsd : M.PosSemidef := by simpa only [M, hSh] using hB.mul_mul_conjTranspose_same S
    let R := CFC.sqrt M; have hRt : Rᵀ = R := sqrt_transpose_self M
    have hRsq : R * R = M := CFC.sqrt_mul_sqrt_self M hMpsd.nonneg
    have hR_ge_c : (R - c.1 • 1).PosSemidef := posSemidef_sqrt_sub_smul_one c.2.le <| by
      have hMcA : (M - c.1 • A.val.toMatrix).PosSemidef := by
        rw [show M - c.1 • A.val.toMatrix = S * (B.val.toMatrix - c.1 • 1) * Sᴴ by
          rw [hSh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            hSsq]]
        exact hBc.mul_mul_conjTranspose_same S
      rw [show M - (c.1 ^ 2) • 1 = (M - c.1 • A.val.toMatrix) + c.1 • (A.val.toMatrix - c.1 • 1) by
        rw [smul_sub, smul_smul, sq]; abel]; exact hMcA.add (hAc.smul c.2.le)
    let L₀ := S; let L₁ := S⁻¹ * R
    have hL₀ : A.val.toMatrix = L₀ * L₀ᵀ := by rw [hSt, hSsq]
    have hL₁ : B.val.toMatrix = L₁ * L₁ᵀ := by
      have hSinvt : (S⁻¹)ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSt]
      calc B.val.toMatrix = (S⁻¹ * S) * B.val.toMatrix * (S * S⁻¹) := by
            rw [hSinvS, hSSinv, Matrix.one_mul, Matrix.mul_one]
        _ = S⁻¹ * (R * R) * S⁻¹ := by rw [hRsq]; simp only [M, Matrix.mul_assoc]
        _ = L₁ * L₁ᵀ := by simp only [L₁, Matrix.transpose_mul, hRt, hSinvt, Matrix.mul_assoc]
    have hL₁tL₁_ge_c : (L₁ᵀ * L₁ - c.1 • 1).PosSemidef :=
      (posSemidef_mul_transpose_sub_iff_transpose_mul_sub L₁ c.1).mp (hL₁ ▸ hBc)
    have h01 : L₀ᵀ * L₁ = R := by
      simp only [L₀, L₁, hSt, ← Matrix.mul_assoc, hSSinv, Matrix.one_mul]
    have h10 : L₁ᵀ * L₀ = R := by
      rw [← Matrix.transpose_transpose (L₁ᵀ * L₀), Matrix.transpose_mul,
        Matrix.transpose_transpose, h01, hRt]
    have hopt : gelbrichDist A.val B.val ^ 2 = ((L₀ - L₁)ᵀ * (L₀ - L₁)).trace := by
      rw [gelbrichDist_sq_eq hA hB, TauCeti.gaussianWassersteinSq_def]
      simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
      rw [show (L₀ - L₁)ᵀ * (L₀ - L₁) = L₀ᵀ * L₀ - L₀ᵀ * L₁ - L₁ᵀ * L₀ + L₁ᵀ * L₁ by
        rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel,
        Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
        show (L₀ᵀ * L₀).trace = A.val.toMatrix.trace by rw [hSt, hSsq],
        show (L₁ᵀ * L₁).trace = B.val.toMatrix.trace by rw [Matrix.trace_mul_comm, ← hL₁],
        h01, h10]; ring
    have hgeo := geodesic_of_factor_segment L₀ L₁ hL₀ hL₁ hopt
    let γ₀ : ℝ → Matrix.SymmFrobenius (Fin d) := fun s ↦
      let Ls := (1 - s) • L₀ + s • L₁
      Matrix.SymmFrobenius.ofIsSymm (Ls * Lsᵀ)
        (Matrix.isHermitian_iff_isSymm.mp (posSemidef_self_mul_transpose_fin Ls).isHermitian)
    have hloew : ∀ s ∈ Set.Icc (0 : ℝ) 1, ((γ₀ s).toMatrix - c.1 • 1).PosSemidef := fun s hs ↦ by
      let Ls := (1 - s) • L₀ + s • L₁; change (Ls * Lsᵀ - c.1 • 1).PosSemidef
      rw [posSemidef_mul_transpose_sub_iff_transpose_mul_sub Ls c.1]
      have hexp : Lsᵀ * Ls - c.1 • 1 = (1 - s) ^ 2 • (A.val.toMatrix - c.1 • 1) +
          (2 * s * (1 - s)) • (R - c.1 • 1) + s ^ 2 • (L₁ᵀ * L₁ - c.1 • 1) := by
        have hL0tL0 : L₀ᵀ * L₀ = A.val.toMatrix := by rw [hSt, hSsq]
        have hquad : Lsᵀ * Ls =
            (1 - s) ^ 2 • A.val.toMatrix + (2 * s * (1 - s)) • R + s ^ 2 • (L₁ᵀ * L₁) := by
          simp only [Ls, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul,
            Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hL0tL0, h01, h10]
          ext i j; simp; ring
        rw [hquad]; ext i j; simp; ring
      rw [hexp]; exact ((hAc.smul (sq_nonneg _)).add
        (hR_ge_c.smul (mul_nonneg (mul_nonneg zero_le_two hs.1) (sub_nonneg.mpr hs.2)))).add
        (hL₁tL₁_ge_c.smul (sq_nonneg _))
    let γ : ℝ → GelbrichLoewner d c := fun s ↦
      let u := Set.projIcc (0 : ℝ) 1 zero_le_one s
      ⟨γ₀ u.1, hloew u.1 u.2⟩
    refine ⟨γ, GelbrichLoewner.ext ?_, GelbrichLoewner.ext ?_, fun s hs t ht ↦ ?_⟩
    · dsimp only [γ]
      rw [Set.projIcc_of_mem zero_le_one (Set.left_mem_Icc.mpr zero_le_one)]
      exact hgeo.1
    · dsimp only [γ]
      rw [Set.projIcc_of_mem zero_le_one (Set.right_mem_Icc.mpr zero_le_one)]
      exact hgeo.2.1
    · dsimp only [γ]
      rw [dist_gelbrichLoewner, dist_gelbrichLoewner,
        Set.projIcc_of_mem zero_le_one hs, Set.projIcc_of_mem zero_le_one ht]
      exact hgeo.2.2.2 s hs t ht

/-- Minimizing Bures–Wasserstein geodesics preserve the Loewner lower bound `Y ⪰ c I` (`c > 0`):
if `A ⪰ c I` and `B ⪰ c I`, then the Bures–Wasserstein geodesic
`γ : [0, 1] → ProperCone.psdCone (Fin d)` joining
`A` to `B` satisfies `γ(s) ⪰ c I` for every `s ∈ [0, 1]`. -/
theorem exists_gelbrich_geodesic_loewner {d : ℕ} {A B : Matrix.SymmFrobenius (Fin d)}
    {c : ℝ} (hc : 0 < c)
    (hAc : (A.toMatrix - c • 1).PosSemidef) (hBc : (B.toMatrix - c • 1).PosSemidef) :
    ∃ γ : ℝ → Matrix.SymmFrobenius (Fin d),
      γ 0 = A ∧ γ 1 = B ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ ProperCone.psdCone (Fin d) ∧
          ((γ s).toMatrix - c • 1).PosSemidef) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          gelbrichDist (γ s) (γ t) = |s - t| * gelbrichDist A B := by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment
    (⟨A, hAc⟩ : GelbrichLoewner d ⟨c, hc⟩) ⟨B, hBc⟩
  exact ⟨fun s ↦ (γ s).val, congr_arg GelbrichLoewner.val hγ.source,
    congr_arg GelbrichLoewner.val hγ.target, fun s _ ↦ ⟨(γ s).psd, (γ s).loewner⟩,
    fun s hs t ht ↦ hγ.dist_eq s hs t ht⟩

end Geodesics

end Papers.arxiv_2606_03383

end

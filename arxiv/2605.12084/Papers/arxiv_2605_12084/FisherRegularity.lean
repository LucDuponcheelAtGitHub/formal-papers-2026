module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youwei Yu, Jionghao Wang, Zhengming Yu,
   Wenping Wang, Lantao Liu, "Learning What Matters: Adaptive Information-Theoretic Objectives
   for Robot Exploration", arXiv:2605.12084 (v1), https://arxiv.org/abs/2605.12084v1, DOI:
   https://doi.org/10.15607/RSS.2026.XXII.137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2605_12084.Defs
import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Fisher Information Spectral Structure and Cramér–Rao Lower Bound

This module formalizes the score-regularity hypothesis, spectral decomposition of the trajectory
Fisher information matrix, and multivariate Cramér–Rao covariance and mean-squared-error bounds
for hidden-parameter MDPs in Youwei Yu, Jionghao Wang, Zhengming Yu, Wenping Wang, and Lantao Liu,
*Learning What Matters: Adaptive Information-Theoretic Objectives for Robot Exploration*,
`arXiv:2605.12084v1` (DOI: `10.15607/RSS.2026.XXII.137`), under standard Lean axioms, together
with a concrete two-parameter Gaussian hidden-parameter MDP attaining Cramér–Rao equality.

## Main declarations

* `Papers.arxiv_2605_12084.HiddenParamMDP.ScoreRegularity`
* `Papers.arxiv_2605_12084.exists_isSortedEigenDecomp_of_posSemidef`
* `Papers.arxiv_2605_12084.HiddenParamMDP.fim_direction_decomp`
* `Papers.arxiv_2605_12084.HiddenParamMDP.CramerRaoRegularity`
* `Papers.arxiv_2605_12084.HiddenParamMDP.cramer_rao_cov_loewner`
* `Papers.arxiv_2605_12084.HiddenParamMDP.cramer_rao_mse_trace_bound`
* `Papers.arxiv_2605_12084.gaussianTwoDimMDP_cramerRao_equality`

## Source correspondence

* `main.tex` (`arXiv:2605.12084v1`): Assumption 1, Lemma 1, Proposition 1, and
  Appendix C.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide formalization notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_12084

open Filter InnerProductSpace MeasureTheory ProbabilityTheory TauCeti.Probability Topology
open scoped ENNReal Matrix MatrixOrder

/-! ### Second-Moment Outer-Product Matrices and Sorted Eigendecompositions -/

private lemma memLp_coord {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {μ : Measure Ω}
    {g : Ω → ParamSpace m} (hg : MemLp g 2 μ) (i : Fin m) : MemLp (fun ω ↦ g ω i) 2 μ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hg).ae_eq (Eventually.of_forall fun _ ↦ rfl)

private lemma integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Any second-moment outer-product matrix $\mathbb{E}[g g^\top]$ is symmetric. -/
theorem isSymm_scoreOuterMatrix {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) (g : Ω → ParamSpace m) : (scoreOuterMatrix μ g).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, scoreOuterMatrix_apply, mul_comm]

/-- Quadratic form of `scoreOuterMatrix μ g` equals expected squared directional inner product. -/
theorem dotProduct_mulVec_scoreOuterMatrix {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {μ : Measure Ω}
    {g : Ω → ParamSpace m} (hg : MemLp g 2 μ) (v : Fin m → ℝ) :
    v ⬝ᵥ (scoreOuterMatrix μ g *ᵥ v) = ∫ ω, inner ℝ (g ω) (WithLp.toLp 2 v) ^ 2 ∂μ := by
  have hint : ∀ i j : Fin m, Integrable (fun ω ↦ v i * (g ω i * g ω j * v j)) μ := fun i j ↦
    (((memLp_coord hg i).integrable_mul (memLp_coord hg j)).mul_const (v j)).const_mul (v i)
  have hinner : ∀ ω, inner ℝ (g ω) (WithLp.toLp 2 v) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, v i * (g ω i * g ω j * v j) := fun ω ↦ by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change v i * g ω i * (v j * g ω j) = v i * (g ω i * g ω j * v j); ring
  calc v ⬝ᵥ (scoreOuterMatrix μ g *ᵥ v)
      = ∑ i : Fin m, v i * ∑ j : Fin m, (∫ ω, g ω i * g ω j ∂μ) * v j := by
        simp [dotProduct, Matrix.mulVec]
    _ = ∑ i : Fin m, ∑ j : Fin m, ∫ ω, v i * (g ω i * g ω j * v j) ∂μ :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← integral_mul_const, ← integral_const_mul]
    _ = ∫ ω, (∑ i : Fin m, ∑ j : Fin m, v i * (g ω i * g ω j * v j)) ∂μ := by
        rw [integral_finset_sum_aux _ fun i _ ↦ integrable_finset_sum_aux _ fun j _ ↦ hint i j]
        exact Finset.sum_congr rfl fun i _ ↦ (integral_finset_sum_aux _ fun j _ ↦ hint i j).symm
    _ = ∫ ω, inner ℝ (g ω) (WithLp.toLp 2 v) ^ 2 ∂μ :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ (hinner ω).symm)

/-- When $g \in L^2(\mu)$, the outer-product matrix $\mathbb{E}[g g^\top]$ is PSD. -/
theorem posSemidef_scoreOuterMatrix {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {μ : Measure Ω}
    {g : Ω → ParamSpace m} (hg : MemLp g 2 μ) : (scoreOuterMatrix μ g).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_scoreOuterMatrix μ g), fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_mulVec_scoreOuterMatrix hg v]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Trace of `scoreOuterMatrix μ g` equals expected squared Euclidean norm $\mathbb{E}[\|g\|^2]$. -/
theorem trace_scoreOuterMatrix {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {μ : Measure Ω}
    {g : Ω → ParamSpace m} (hg : MemLp g 2 μ) :
    (scoreOuterMatrix μ g).trace = ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
  rw [Matrix.trace]; simp only [Matrix.diag_apply, scoreOuterMatrix_apply]
  have hdiag : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun ω ↦ g ω i * g ω i) μ := fun i _ ↦
    (memLp_coord hg i).integrable_mul (memLp_coord hg i)
  rw [← integral_finset_sum_aux Finset.univ hdiag]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

namespace IsSortedEigenDecomp

/-- Orthonormal factor $W$ in a sorted eigendecomposition satisfies $W W^\top = I_m$. -/
theorem mul_transpose_self {m : ℕ} {F W : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (h : IsSortedEigenDecomp F W lam) : W * Wᵀ = 1 :=
  mul_eq_one_comm.mp (isSortedEigenDecomp_iff F W lam |>.mp h).1

/-- Columns of $W$ in a sorted eigendecomposition are pairwise orthonormal. -/
theorem inner_eigenCol {m : ℕ} {F W : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (h : IsSortedEigenDecomp F W lam) (i j : Fin m) :
    inner ℝ (eigenCol W i) (eigenCol W j) = if i = j then 1 else 0 := by
  have hentry := congr_fun (congr_fun (isSortedEigenDecomp_iff F W lam |>.mp h).1 i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hentry
  rw [PiLp.inner_apply]; simp only [eigenCol_apply, RCLike.inner_apply, conj_trivial]
  simpa only [mul_comm] using hentry

/-- Every eigenvector column in a sorted eigendecomposition has unit norm. -/
theorem norm_eigenCol {m : ℕ} {F W : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (h : IsSortedEigenDecomp F W lam) (i : Fin m) : ‖eigenCol W i‖ = 1 := by
  have hsq : ‖eigenCol W i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, h.inner_eigenCol i i]; simp
  nlinarith [norm_nonneg (eigenCol W i)]

/-- Rayleigh quotient of $F$ along its $i$-th eigenvector column equals $\lambda_i$. -/
theorem dotProduct_mulVec_eigenCol {m : ℕ} {F W : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (h : IsSortedEigenDecomp F W lam) (i : Fin m) :
    WithLp.ofLp (eigenCol W i) ⬝ᵥ (F *ᵥ WithLp.ofLp (eigenCol W i)) = lam i := by
  obtain ⟨hW, -, hF⟩ := (isSortedEigenDecomp_iff F W lam).mp h
  let w : Fin m → ℝ := WithLp.ofLp (eigenCol W i)
  have hWt_w : Wᵀ *ᵥ w = Pi.single i 1 := by
    ext k; simpa [w, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply,
      Pi.single_apply, eq_comm] using congr_fun (congr_fun hW k) i
  calc w ⬝ᵥ (F *ᵥ w)
      = w ⬝ᵥ (W *ᵥ (Matrix.diagonal lam *ᵥ (Wᵀ *ᵥ w))) := by
        rw [hF, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = (Wᵀ *ᵥ w) ⬝ᵥ (Matrix.diagonal lam *ᵥ (Wᵀ *ᵥ w)) := by
        rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    _ = lam i := by rw [hWt_w]; simp

/-- Trace of $F$ equals the sum of its sorted eigenvalues. -/
theorem trace_eq_sum {m : ℕ} {F W : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (h : IsSortedEigenDecomp F W lam) : F.trace = ∑ i : Fin m, lam i := by
  obtain ⟨hW, -, hF⟩ := (isSortedEigenDecomp_iff F W lam).mp h
  rw [hF, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul, Matrix.trace_diagonal]

end IsSortedEigenDecomp

/-- Every real symmetric $m \times m$ matrix admits a sorted orthonormal eigendecomposition. -/
theorem exists_isSortedEigenDecomp_of_isSymm {m : ℕ} {F : Matrix (Fin m) (Fin m) ℝ}
    (hF : F.IsSymm) :
    ∃ (W : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ), IsSortedEigenDecomp F W lam := by
  have hH : F.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hF
  let U : Matrix (Fin m) (Fin m) ℝ := hH.eigenvectorUnitary
  let ev : Fin m → ℝ := hH.eigenvalues
  let σ : Equiv.Perm (Fin m) := Tuple.sortDesc ev
  let W : Matrix (Fin m) (Fin m) ℝ := U.submatrix id σ
  have hU_orth : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Unitary.coe_star_mul_self hH.eigenvectorUnitary : star U * U = 1)
  have hW_orth : Wᵀ * W = 1 := by
    ext i j; simpa [W, Matrix.mul_apply, Matrix.one_apply, σ.injective.eq_iff] using
      congr_fun (congr_fun hU_orth (σ i)) (σ j)
  have hspec : F = U * Matrix.diagonal ev * Uᵀ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  refine ⟨W, ev ∘ σ, (isSortedEigenDecomp_iff F W (ev ∘ σ)).mpr
    ⟨hW_orth, Tuple.antitone_sortDesc ev, ?_⟩⟩
  rw [hspec]; ext i j
  simp only [W, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, Function.comp_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact (Equiv.sum_comp σ fun k ↦ U i k * ev k * U j k).symm

/-- Every real PSD $m \times m$ matrix admits a sorted orthonormal eigendecomposition with
nonnegative eigenvalues $\lambda_1 \ge \dots \ge \lambda_m \ge 0$. -/
theorem exists_isSortedEigenDecomp_of_posSemidef {m : ℕ} {F : Matrix (Fin m) (Fin m) ℝ}
    (hF : F.PosSemidef) :
    ∃ (W : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ),
      IsSortedEigenDecomp F W lam ∧ ∀ i, 0 ≤ lam i := by
  obtain ⟨W, lam, hdecomp⟩ :=
    exists_isSortedEigenDecomp_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hF.isHermitian)
  refine ⟨W, lam, hdecomp, fun i ↦ ?_⟩
  rw [← hdecomp.dotProduct_mulVec_eigenCol i]
  simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hF).2 (WithLp.ofLp (eigenCol W i))

/-- Directional second-moment energy along the $i$-th eigenvector equals $\lambda_i \ge 0$. -/
theorem scoreOuterMatrix_eigenCol_energy {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {μ : Measure Ω}
    {g : Ω → ParamSpace m} (hg : MemLp g 2 μ) {W : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (hdecomp : IsSortedEigenDecomp (scoreOuterMatrix μ g) W lam) (i : Fin m) :
    ∫ ω, inner ℝ (g ω) (eigenCol W i) ^ 2 ∂μ = lam i ∧ 0 ≤ lam i := by
  have heq : ∫ ω, inner ℝ (g ω) (eigenCol W i) ^ 2 ∂μ = lam i := by
    rw [← dotProduct_mulVec_scoreOuterMatrix hg (WithLp.ofLp (eigenCol W i)),
      hdecomp.dotProduct_mulVec_eigenCol i]
  exact ⟨heq, heq ▸ integral_nonneg fun _ ↦ sq_nonneg _⟩

/-- Zero eigenvalue $\lambda_i = 0$ implies $\langle g(\omega), w_i \rangle = 0$ $\mu$-a.e. -/
theorem scoreOuterMatrix_eigenCol_ae_zero_of_eq_zero {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {μ : Measure Ω} {g : Ω → ParamSpace m} (hg : MemLp g 2 μ) {W : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} (hdecomp : IsSortedEigenDecomp (scoreOuterMatrix μ g) W lam) {i : Fin m}
    (hlam : lam i = 0) : (fun ω ↦ inner ℝ (g ω) (eigenCol W i)) =ᵐ[μ] 0 := by
  have hu_lp : MemLp (fun ω ↦ inner ℝ (g ω) (eigenCol W i)) 2 μ :=
    ((innerSL ℝ (eigenCol W i)).comp_memLp' hg).ae_eq
      (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  have hmul : Integrable (fun ω ↦ inner ℝ (g ω) (eigenCol W i) *
      inner ℝ (g ω) (eigenCol W i)) μ := hu_lp.integrable_mul hu_lp
  have hint_sq : Integrable (fun ω ↦ inner ℝ (g ω) (eigenCol W i) ^ 2) μ := by
    simpa only [sq] using hmul
  have hae_sq : (fun ω ↦ inner ℝ (g ω) (eigenCol W i) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp
      ((scoreOuterMatrix_eigenCol_energy hg hdecomp i).1.trans hlam)
  filter_upwards [hae_sq] with ω hω using sq_eq_zero_iff.mp hω

/-! ### Score Regularity and Trajectory FIM Spectral Decomposition -/

namespace HiddenParamMDP

/-- Score-regularity predicate requiring $C^1$ trajectory density on $\Phi$ and uniform score-norm
bound $\|g(\tau_t, \phi)\| \le \delta_{\mathrm{reg}}$. -/
def ScoreRegularity {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ)
    (π : StochasticPolicy d_s d_a) (δ_reg : ℝ) : Prop :=
  0 ≤ δ_reg ∧ (∀ τ, ContDiffOn ℝ 1 (fun φ ↦ M.trajDensity t π φ τ) M.paramSet) ∧
    ∀ φ ∈ M.paramSet, ∀ τ, ‖M.trajScore t π τ φ‖ ≤ δ_reg

theorem scoreRegularity_def {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ)
    (π : StochasticPolicy d_s d_a) (δ_reg : ℝ) : M.ScoreRegularity t π δ_reg =
      (0 ≤ δ_reg ∧ (∀ τ, ContDiffOn ℝ 1 (fun φ ↦ M.trajDensity t π φ τ) M.paramSet) ∧
        ∀ φ ∈ M.paramSet, ∀ τ, ‖M.trajScore t π τ φ‖ ≤ δ_reg) := by rfl

@[simp] theorem scoreRegularity_iff {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ)
    (π : StochasticPolicy d_s d_a) (δ_reg : ℝ) : M.ScoreRegularity t π δ_reg ↔
      0 ≤ δ_reg ∧ (∀ τ, ContDiffOn ℝ 1 (fun φ ↦ M.trajDensity t π φ τ) M.paramSet) ∧
        ∀ φ ∈ M.paramSet, ∀ τ, ‖M.trajScore t π τ φ‖ ≤ δ_reg := by rfl

/-- Global $C^1$ trajectory density and a score bound on `M.paramSet` imply `ScoreRegularity`. -/
theorem ScoreRegularity.of_contDiff_and_norm_le {d_s d_a m : ℕ} {M : HiddenParamMDP d_s d_a m}
    {t : ℕ} {π : StochasticPolicy d_s d_a} {δ_reg : ℝ} (hδ : 0 ≤ δ_reg)
    (hsmooth : ∀ τ, ContDiff ℝ 1 (fun φ ↦ M.trajDensity t π φ τ))
    (hbound : ∀ φ ∈ M.paramSet, ∀ τ, ‖M.trajScore t π τ φ‖ ≤ δ_reg) :
    M.ScoreRegularity t π δ_reg := ⟨hδ, fun τ ↦ (hsmooth τ).contDiffOn, hbound⟩

/-- On compact `M.paramSet`, $C^1$ trajectory densities whose score norms admit a continuous
envelope `B` satisfy `ScoreRegularity` for some $\delta_{\mathrm{reg}} \ge 0$. -/
theorem exists_scoreRegularity_of_isCompact {d_s d_a m : ℕ} {M : HiddenParamMDP d_s d_a m}
    {t : ℕ} {π : StochasticPolicy d_s d_a} (hcomp : IsCompact M.paramSet)
    (hsmooth : ∀ τ, ContDiffOn ℝ 1 (fun φ ↦ M.trajDensity t π φ τ) M.paramSet)
    {B : ParamSpace m → ℝ} (hB_cont : ContinuousOn B M.paramSet)
    (hB_le : ∀ φ ∈ M.paramSet, ∀ τ, ‖M.trajScore t π τ φ‖ ≤ B φ) :
    ∃ δ_reg : ℝ, M.ScoreRegularity t π δ_reg := by
  rcases M.paramSet.eq_empty_or_nonempty with hemp | hne
  · refine ⟨0, le_rfl, hsmooth, fun φ hφ ↦ ?_⟩; simp [hemp] at hφ
  · obtain ⟨φ₀, -, hmax⟩ := hcomp.exists_isMaxOn hne hB_cont
    exact ⟨max (B φ₀) 0, le_max_right _ _, hsmooth,
      fun φ hφ τ ↦ (hB_le φ hφ τ).trans ((hmax hφ).trans (le_max_left _ _))⟩

/-- Under `ScoreRegularity`, an a.e.-strongly measurable trajectory score is in $L^2$. -/
theorem ScoreRegularity.memLp_trajScore {d_s d_a m : ℕ} {M : HiddenParamMDP d_s d_a m} {t : ℕ}
    {π : StochasticPolicy d_s d_a} {δ_reg : ℝ} (hreg : M.ScoreRegularity t π δ_reg)
    {φ : ParamSpace m} (hφ : φ ∈ M.paramSet) [IsFiniteMeasure (M.trajMeasure t π φ)]
    (hmeas : AEStronglyMeasurable (fun τ ↦ M.trajScore t π τ φ) (M.trajMeasure t π φ)) :
    MemLp (fun τ ↦ M.trajScore t π τ φ) 2 (M.trajMeasure t π φ) :=
  MemLp.of_bound hmeas δ_reg (Eventually.of_forall fun τ ↦ hreg.2.2 φ hφ τ)

/-- Trajectory Fisher information matrix $\mathcal{F}_\phi(\pi)$ is symmetric. -/
theorem isSymm_trajFIM {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ)
    (π : StochasticPolicy d_s d_a) (φ : ParamSpace m) : (M.trajFIM t π φ).IsSymm := by
  rw [M.trajFIM_def]; exact isSymm_scoreOuterMatrix _ _

/-- Trajectory FIM $\mathcal{F}_\phi(\pi)$ is PSD whenever the score is square-integrable. -/
theorem posSemidef_trajFIM {d_s d_a m : ℕ} {M : HiddenParamMDP d_s d_a m} {t : ℕ}
    {π : StochasticPolicy d_s d_a} {φ : ParamSpace m}
    (hg : MemLp (fun τ ↦ M.trajScore t π τ φ) 2 (M.trajMeasure t π φ)) :
    (M.trajFIM t π φ).PosSemidef := by rw [trajFIM_def]; exact posSemidef_scoreOuterMatrix hg

/-- Trace of the trajectory FIM equals expected squared score norm. -/
theorem trace_trajFIM_eq_integral_norm_sq {d_s d_a m : ℕ} {M : HiddenParamMDP d_s d_a m} {t : ℕ}
    {π : StochasticPolicy d_s d_a} {φ : ParamSpace m}
    (hg : MemLp (fun τ ↦ M.trajScore t π τ φ) 2 (M.trajMeasure t π φ)) :
    (M.trajFIM t π φ).trace = ∫ τ, ‖M.trajScore t π τ φ‖ ^ 2 ∂(M.trajMeasure t π φ) := by
  rw [trajFIM_def]; exact trace_scoreOuterMatrix hg

/-- Under `ScoreRegularity`, $\mathrm{tr}(\mathcal{F}_\phi(\pi)) \le \delta_{\mathrm{reg}}^2$. -/
theorem ScoreRegularity.trace_trajFIM_le {d_s d_a m : ℕ} {M : HiddenParamMDP d_s d_a m} {t : ℕ}
    {π : StochasticPolicy d_s d_a} {δ_reg : ℝ} (hreg : M.ScoreRegularity t π δ_reg)
    {φ : ParamSpace m} (hφ : φ ∈ M.paramSet) [IsProbabilityMeasure (M.trajMeasure t π φ)]
    (hmeas : AEStronglyMeasurable (fun τ ↦ M.trajScore t π τ φ) (M.trajMeasure t π φ)) :
    (M.trajFIM t π φ).trace ≤ δ_reg ^ 2 := by
  have hg := hreg.memLp_trajScore hφ hmeas
  rw [trace_trajFIM_eq_integral_norm_sq hg]
  have hmul : Integrable (fun τ ↦ ‖M.trajScore t π τ φ‖ * ‖M.trajScore t π τ φ‖)
      (M.trajMeasure t π φ) := hg.norm.integrable_mul hg.norm
  have hint_sq : Integrable (fun τ ↦ ‖M.trajScore t π τ φ‖ ^ 2) (M.trajMeasure t π φ) := by
    simpa only [sq] using hmul
  exact (integral_mono hint_sq (integrable_const _) fun τ ↦
    pow_le_pow_left₀ (norm_nonneg _) (hreg.2.2 φ hφ τ) 2).trans (by simp)

/-- Along any zero-eigenvalue direction $\lambda_i = 0$ of $\mathcal{F}_\phi(\pi)$, the score
projection vanishes almost everywhere under `M.trajMeasure t π φ`. -/
theorem trajScore_eigenCol_ae_zero {d_s d_a m : ℕ} {M : HiddenParamMDP d_s d_a m} {t : ℕ}
    {π : StochasticPolicy d_s d_a} {φ : ParamSpace m}
    (hg : MemLp (fun τ ↦ M.trajScore t π τ φ) 2 (M.trajMeasure t π φ))
    {W : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (hdecomp : IsSortedEigenDecomp (M.trajFIM t π φ) W lam) {i : Fin m} (hlam : lam i = 0) :
    (fun τ ↦ inner ℝ (M.trajScore t π τ φ) (eigenCol W i)) =ᵐ[M.trajMeasure t π φ] 0 := by
  rw [trajFIM_def] at hdecomp; exact scoreOuterMatrix_eigenCol_ae_zero_of_eq_zero hg hdecomp hlam

/-- Spectral decomposition and directional Fisher information of $\mathcal{F}_\phi(\pi)$:
symmetry, PSD, sorted orthonormal eigendecomposition with $\lambda_i \ge 0$,
$\mathbb{E}[\langle g, w_i \rangle^2] = \lambda_i$, and a.e.-zero projection if $\lambda_i = 0$. -/
theorem fim_direction_decomp {d_s d_a m : ℕ} {M : HiddenParamMDP d_s d_a m} {t : ℕ}
    {π : StochasticPolicy d_s d_a} {φ : ParamSpace m}
    (hg : MemLp (fun τ ↦ M.trajScore t π τ φ) 2 (M.trajMeasure t π φ)) :
    (M.trajFIM t π φ).IsSymm ∧ (M.trajFIM t π φ).PosSemidef ∧
      ∃ (W : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ),
        IsSortedEigenDecomp (M.trajFIM t π φ) W lam ∧ (∀ i, 0 ≤ lam i) ∧
        (∀ i, ∫ τ, inner ℝ (M.trajScore t π τ φ) (eigenCol W i) ^ 2
          ∂(M.trajMeasure t π φ) = lam i) ∧
        (∀ i, lam i = 0 →
          (fun τ ↦ inner ℝ (M.trajScore t π τ φ) (eigenCol W i)) =ᵐ[M.trajMeasure t π φ] 0) := by
  have hpsd := M.posSemidef_trajFIM hg
  obtain ⟨W, lam, hdecomp, hnonneg⟩ := exists_isSortedEigenDecomp_of_posSemidef hpsd
  have hdecomp' : IsSortedEigenDecomp
      (scoreOuterMatrix (M.trajMeasure t π φ) (fun τ ↦ M.trajScore t π τ φ)) W lam := by
    rwa [← trajFIM_def]
  exact ⟨M.isSymm_trajFIM t π φ, hpsd, W, lam, hdecomp, hnonneg,
    fun i ↦ (scoreOuterMatrix_eigenCol_energy hg hdecomp' i).1,
    fun i hzero ↦ trajScore_eigenCol_ae_zero hg hdecomp hzero⟩

/-- Spectral decomposition and directional Fisher information derived from `ScoreRegularity`. -/
theorem fim_direction_decomp_of_scoreRegularity {d_s d_a m : ℕ} {M : HiddenParamMDP d_s d_a m}
    {t : ℕ} {π : StochasticPolicy d_s d_a} {δ_reg : ℝ} (hreg : M.ScoreRegularity t π δ_reg)
    {φ : ParamSpace m} (hφ : φ ∈ M.paramSet) [IsFiniteMeasure (M.trajMeasure t π φ)]
    (hmeas : AEStronglyMeasurable (fun τ ↦ M.trajScore t π τ φ) (M.trajMeasure t π φ)) :
    (M.trajFIM t π φ).IsSymm ∧ (M.trajFIM t π φ).PosSemidef ∧
      ∃ (W : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ),
        IsSortedEigenDecomp (M.trajFIM t π φ) W lam ∧ (∀ i, 0 ≤ lam i) ∧
        (∀ i, ∫ τ, inner ℝ (M.trajScore t π τ φ) (eigenCol W i) ^ 2
          ∂(M.trajMeasure t π φ) = lam i) ∧
        (∀ i, lam i = 0 →
          (fun τ ↦ inner ℝ (M.trajScore t π τ φ) (eigenCol W i)) =ᵐ[M.trajMeasure t π φ] 0) :=
  fim_direction_decomp (hreg.memLp_trajScore hφ hmeas)

end HiddenParamMDP

/-! ### Estimator Covariance, MSE Identity, and Multivariate Cramér–Rao Lower Bound -/

/-- Estimator covariance matrix `estimatorCovMatrix φ_hat μ` is symmetric. -/
theorem isSymm_estimatorCovMatrix {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (φ_hat : Ω → ParamSpace m) (μ : Measure Ω) : (estimatorCovMatrix φ_hat μ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, estimatorCovMatrix_apply, mul_comm]

/-- Quadratic form of `estimatorCovMatrix φ_hat μ` equals expected squared centered projection. -/
theorem dotProduct_mulVec_estimatorCovMatrix {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {φ_hat : Ω → ParamSpace m} (hφ_hat : MemLp φ_hat 2 μ)
    (w : Fin m → ℝ) : w ⬝ᵥ (estimatorCovMatrix φ_hat μ *ᵥ w) =
      ∫ ω, (w ⬝ᵥ (WithLp.ofLp (φ_hat ω) - fun i ↦ ∫ ω', φ_hat ω' i ∂μ)) ^ 2 ∂μ := by
  let c : Ω → ParamSpace m := fun ω ↦ WithLp.toLp 2 fun i ↦ φ_hat ω i - ∫ ω', φ_hat ω' i ∂μ
  have hc : c = fun ω ↦ φ_hat ω - WithLp.toLp 2 (fun i ↦ ∫ ω', φ_hat ω' i ∂μ) := by ext ω i; rfl
  have hcov : estimatorCovMatrix φ_hat μ = scoreOuterMatrix μ c := by ext i j; simp [c]
  rw [hcov, dotProduct_mulVec_scoreOuterMatrix (hc ▸ hφ_hat.sub (memLp_const _)) w]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [PiLp.inner_apply, dotProduct, c])

/-- For an unbiased $L^2$ estimator under a probability measure, MSE equals covariance trace. -/
theorem estimator_mse_eq_cov_trace {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ_hat : Ω → ParamSpace m} {φ : ParamSpace m}
    (hφ_hat : MemLp φ_hat 2 μ) (hunbiased : ∫ ω, φ_hat ω ∂μ = φ) :
    ∫ ω, ‖φ_hat ω - φ‖ ^ 2 ∂μ = (estimatorCovMatrix φ_hat μ).trace := by
  have hcoord : ∀ i : Fin m, ∫ ω, φ_hat ω i ∂μ = φ i := fun i ↦ by
    simpa [hunbiased] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hφ_hat.integrable one_le_two)
  have hcov : estimatorCovMatrix φ_hat μ = scoreOuterMatrix μ (fun ω ↦ φ_hat ω - φ) := by
    ext i j; simp [hcoord]
  rw [hcov, trace_scoreOuterMatrix (g := fun ω ↦ φ_hat ω - φ) (hφ_hat.sub (memLp_const φ))]

namespace HiddenParamMDP

/-- Leibniz regularity and local unbiasedness conditions around $\phi \in \mathbb{R}^m$ ensuring
differentiation under the trajectory integral sign and nonsingularity of $\mathcal{F}_\phi(\pi)$. -/
def CramerRaoRegularity {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ)
    (π : StochasticPolicy d_s d_a) (φ : ParamSpace m)
    (φ_hat : TrajPrefix d_s d_a t → ParamSpace m) : Prop :=
  (∀ᶠ φ' in 𝓝 φ, AEStronglyMeasurable (M.trajDensity t π φ') (M.trajRef t) ∧
    (0 ≤ᵐ[M.trajRef t] M.trajDensity t π φ') ∧ ∫ τ, M.trajDensity t π φ' τ ∂(M.trajRef t) = 1 ∧
    ∫ τ, φ_hat τ ∂(M.trajMeasure t π φ') = φ') ∧
  (∀ᵐ τ ∂(M.trajRef t), 0 < M.trajDensity t π φ τ) ∧
  (∃ s ∈ 𝓝 φ, ∃ bound : TrajPrefix d_s d_a t → ℝ,
    Integrable bound (M.trajRef t) ∧ Integrable (fun τ ↦ ‖φ_hat τ‖ * bound τ) (M.trajRef t) ∧
    ∀ᵐ τ ∂(M.trajRef t), ∀ φ' ∈ s, DifferentiableAt ℝ (fun ψ ↦ M.trajDensity t π ψ τ) φ' ∧
      ‖fderiv ℝ (fun ψ ↦ M.trajDensity t π ψ τ) φ'‖ ≤ bound τ) ∧
  MemLp φ_hat 2 (M.trajMeasure t π φ) ∧
  MemLp (fun τ ↦ M.trajScore t π τ φ) 2 (M.trajMeasure t π φ) ∧ (M.trajFIM t π φ).PosDef

theorem cramerRaoRegularity_def {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ)
    (π : StochasticPolicy d_s d_a) (φ : ParamSpace m)
    (φ_hat : TrajPrefix d_s d_a t → ParamSpace m) : M.CramerRaoRegularity t π φ φ_hat =
      ((∀ᶠ φ' in 𝓝 φ, AEStronglyMeasurable (M.trajDensity t π φ') (M.trajRef t) ∧
        (0 ≤ᵐ[M.trajRef t] M.trajDensity t π φ') ∧ ∫ τ, M.trajDensity t π φ' τ ∂(M.trajRef t) = 1 ∧
        ∫ τ, φ_hat τ ∂(M.trajMeasure t π φ') = φ') ∧
      (∀ᵐ τ ∂(M.trajRef t), 0 < M.trajDensity t π φ τ) ∧
      (∃ s ∈ 𝓝 φ, ∃ bound : TrajPrefix d_s d_a t → ℝ,
        Integrable bound (M.trajRef t) ∧ Integrable (fun τ ↦ ‖φ_hat τ‖ * bound τ) (M.trajRef t) ∧
        ∀ᵐ τ ∂(M.trajRef t), ∀ φ' ∈ s, DifferentiableAt ℝ (fun ψ ↦ M.trajDensity t π ψ τ) φ' ∧
          ‖fderiv ℝ (fun ψ ↦ M.trajDensity t π ψ τ) φ'‖ ≤ bound τ) ∧
      MemLp φ_hat 2 (M.trajMeasure t π φ) ∧
      MemLp (fun τ ↦ M.trajScore t π τ φ) 2 (M.trajMeasure t π φ) ∧
      (M.trajFIM t π φ).PosDef) := by rfl

@[simp] theorem cramerRaoRegularity_iff {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ)
    (π : StochasticPolicy d_s d_a) (φ : ParamSpace m)
    (φ_hat : TrajPrefix d_s d_a t → ParamSpace m) : M.CramerRaoRegularity t π φ φ_hat ↔
      (∀ᶠ φ' in 𝓝 φ, AEStronglyMeasurable (M.trajDensity t π φ') (M.trajRef t) ∧
        (0 ≤ᵐ[M.trajRef t] M.trajDensity t π φ') ∧ ∫ τ, M.trajDensity t π φ' τ ∂(M.trajRef t) = 1 ∧
        ∫ τ, φ_hat τ ∂(M.trajMeasure t π φ') = φ') ∧
      (∀ᵐ τ ∂(M.trajRef t), 0 < M.trajDensity t π φ τ) ∧
      (∃ s ∈ 𝓝 φ, ∃ bound : TrajPrefix d_s d_a t → ℝ,
        Integrable bound (M.trajRef t) ∧ Integrable (fun τ ↦ ‖φ_hat τ‖ * bound τ) (M.trajRef t) ∧
        ∀ᵐ τ ∂(M.trajRef t), ∀ φ' ∈ s, DifferentiableAt ℝ (fun ψ ↦ M.trajDensity t π ψ τ) φ' ∧
          ‖fderiv ℝ (fun ψ ↦ M.trajDensity t π ψ τ) φ'‖ ≤ bound τ) ∧
      MemLp φ_hat 2 (M.trajMeasure t π φ) ∧
      MemLp (fun τ ↦ M.trajScore t π τ φ) 2 (M.trajMeasure t π φ) ∧
      (M.trajFIM t π φ).PosDef := by rfl

/-- `CramerRaoRegularity` implies that `M.trajMeasure t π φ` is a probability measure. -/
theorem CramerRaoRegularity.isProbabilityMeasure {d_s d_a m : ℕ} {M : HiddenParamMDP d_s d_a m}
    {t : ℕ} {π : StochasticPolicy d_s d_a} {φ : ParamSpace m}
    {φ_hat : TrajPrefix d_s d_a t → ParamSpace m} (hreg : M.CramerRaoRegularity t π φ φ_hat) :
    IsProbabilityMeasure (M.trajMeasure t π φ) := by
  obtain ⟨-, hnn, hint_one, -⟩ := hreg.1.self_of_nhds
  have hp_int : Integrable (M.trajDensity t π φ) (M.trajRef t) := by
    by_contra hnot; rw [integral_undef hnot] at hint_one; exact zero_ne_one hint_one
  refine ⟨?_⟩; rw [trajMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp_int hnn, hint_one, ENNReal.ofReal_one]

private lemma aestronglyMeasurable_fderiv_of_nhds {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {ν : Measure Ω} {p : ParamSpace m → Ω → ℝ} {φ : ParamSpace m}
    (hmeas : ∀ᶠ φ' in 𝓝 φ, AEStronglyMeasurable (p φ') ν)
    (hdiff : ∀ᵐ ω ∂ν, DifferentiableAt ℝ (fun ψ ↦ p ψ ω) φ) :
    AEStronglyMeasurable (fun ω ↦ fderiv ℝ (fun ψ ↦ p ψ ω) φ) ν := by
  have hcoord : ∀ i : Fin m, AEStronglyMeasurable
      (fun ω ↦ fderiv ℝ (fun ψ ↦ p ψ ω) φ (PiLp.single 2 i 1)) ν := fun i ↦ by
    let e : ParamSpace m := PiLp.single 2 i 1
    let step : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    have hstep : Tendsto step atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hshift : Tendsto (fun k : ℕ ↦ φ + step k • e) atTop (𝓝 φ) := by
      simpa using tendsto_const_nhds.add (hstep.smul_const e)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hshift.eventually hmeas)
    let quot : ℕ → Ω → ℝ := fun n ω ↦
      (((n + N : ℕ) : ℝ) + 1) * (p (φ + step (n + N) • e) ω - p φ ω)
    have h_all : ∀ n : ℕ, AEStronglyMeasurable (quot n) ν := fun n ↦
      ((hN (n + N) (Nat.le_add_left N n)).sub hmeas.self_of_nhds).const_mul _
    refine aestronglyMeasurable_of_tendsto_ae atTop h_all ?_
    filter_upwards [hdiff] with ω hω
    have h1 : HasFDerivAt (fun ψ ↦ p ψ ω) (fderiv ℝ (fun ψ ↦ p ψ ω) φ) (φ + (0 : ℝ) • e) := by
      simpa using hω.hasFDerivAt
    have h2 : HasDerivAt (fun r : ℝ ↦ φ + r • e) e 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e |>.const_add φ
    have hstep_shift : Tendsto (fun n : ℕ ↦ step (n + N)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hstep.comp (tendsto_add_atTop_nat N),
        Eventually.of_forall fun _ ↦ inv_ne_zero (by positivity)⟩
    exact ((h1.comp_hasDerivAt 0 h2).tendsto_slope_zero.comp hstep_shift).congr fun n ↦ by
      simp [quot, step]
  have hexp : (fun ω ↦ fderiv ℝ (fun ψ ↦ p ψ ω) φ) = ∑ i : Fin m, fun ω ↦
      (fderiv ℝ (fun ψ ↦ p ψ ω) φ (PiLp.single 2 i 1)) • (EuclideanSpace.proj (𝕜 := ℝ) i) := by
    ext ω v
    simp only [Finset.sum_apply, FunLike.coe_sum, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hv : v = ∑ i : Fin m, v i • PiLp.single 2 i (1 : ℝ) := by ext j; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]; rfl
  rw [hexp]; exact Finset.aestronglyMeasurable_sum _ fun i _ ↦ (hcoord i).smul_const _

private def trajLinearScoreOp {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ)
    (π : StochasticPolicy d_s d_a) (φ : ParamSpace m)
    (hscore_lp : MemLp (fun τ ↦ M.trajScore t π τ φ) 2 (M.trajMeasure t π φ)) :
    (Fin m → ℝ) →L[ℝ] Lp ℝ 2 (M.trajMeasure t π φ) :=
  ∑ i : Fin m, (ContinuousLinearMap.proj i).smulRight
    ((memLp_coord hscore_lp i).toLp fun τ ↦ M.trajScore t π τ φ i)

private lemma fisherMatrix_trajLinearScoreOp {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m)
    (t : ℕ) (π : StochasticPolicy d_s d_a) (φ : ParamSpace m)
    (hscore_lp : MemLp (fun τ ↦ M.trajScore t π τ φ) 2 (M.trajMeasure t π φ)) :
    InformationTheory.fisherMatrix (trajLinearScoreOp M t π φ hscore_lp) = M.trajFIM t π φ := by
  ext i j; rw [InformationTheory.fisherMatrix_apply_eq_integral, trajFIM_apply]
  have heval : ∀ k : Fin m, trajLinearScoreOp M t π φ hscore_lp (Pi.single k 1) =
      (memLp_coord hscore_lp k).toLp (fun τ ↦ M.trajScore t π τ φ k) := fun k ↦ by
    simp [trajLinearScoreOp, Pi.single_apply]
  rw [heval i, heval j]; refine integral_congr_ae ?_
  filter_upwards [(memLp_coord hscore_lp i).coeFn_toLp,
    (memLp_coord hscore_lp j).coeFn_toLp] with τ hτi hτj using by rw [hτi, hτj]

private lemma trajLinearScoreOp_ae_eq {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m)
    (t : ℕ) (π : StochasticPolicy d_s d_a) (φ : ParamSpace m)
    (hscore_lp : MemLp (fun τ ↦ M.trajScore t π τ φ) 2 (M.trajMeasure t π φ)) (v : Fin m → ℝ) :
    (trajLinearScoreOp M t π φ hscore_lp v : TrajPrefix d_s d_a t → ℝ) =ᵐ[M.trajMeasure t π φ]
      fun τ ↦ inner ℝ (M.trajScore t π τ φ) (WithLp.toLp 2 v) := by
  let g_lp : Fin m → Lp ℝ 2 (M.trajMeasure t π φ) := fun i ↦
    (memLp_coord hscore_lp i).toLp fun τ ↦ M.trajScore t π τ φ i
  have hsum_ae : ∀ u_set : Finset (Fin m),
      ((∑ i ∈ u_set, v i • g_lp i : Lp ℝ 2 (M.trajMeasure t π φ)) :
        TrajPrefix d_s d_a t → ℝ) =ᵐ[M.trajMeasure t π φ]
        fun τ ↦ ∑ i ∈ u_set, v i * M.trajScore t π τ φ i := fun u_set ↦ by
    classical
    induction u_set using Finset.induction_on with
    | empty => filter_upwards [Lp.coeFn_zero ℝ 2 (M.trajMeasure t π φ)] with τ hτ using hτ
    | insert i u_set hi ih =>
      simp_rw [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (v i • g_lp i) (∑ j ∈ u_set, v j • g_lp j),
        Lp.coeFn_smul (v i) (g_lp i), (memLp_coord hscore_lp i).coeFn_toLp, ih] with
        τ hadd hsmul htoLp hrest
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, htoLp, hrest]
  have hS_eval : trajLinearScoreOp M t π φ hscore_lp v = ∑ i : Fin m, v i • g_lp i := by
    simp [trajLinearScoreOp, g_lp]
  rw [hS_eval]
  filter_upwards [hsum_ae Finset.univ] with τ hτ using by rw [hτ, PiLp.inner_apply]; simp

private lemma cramerRao_covariance_score_identity {d_s d_a m : ℕ} {M : HiddenParamMDP d_s d_a m}
    {t : ℕ} {π : StochasticPolicy d_s d_a} {φ : ParamSpace m}
    [IsProbabilityMeasure (M.trajMeasure t π φ)] {φ_hat : TrajPrefix d_s d_a t → ParamSpace m}
    (hreg : M.CramerRaoRegularity t π φ φ_hat) (v w : Fin m → ℝ) :
    w ⬝ᵥ ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ v) =
      ∫ τ, (w ⬝ᵥ (WithLp.ofLp (φ_hat τ) - fun a ↦ ∫ y, φ_hat y a ∂(M.trajMeasure t π φ))) *
        (trajLinearScoreOp M t π φ hreg.2.2.2.2.1 v) τ ∂(M.trajMeasure t π φ) := by
  let ν := M.trajRef t
  let μ := M.trajMeasure t π φ
  let p : ParamSpace m → TrajPrefix d_s d_a t → ℝ := M.trajDensity t π
  obtain ⟨s, hs, bound, hbound_int, hprod_int, hdom⟩ := hreg.2.2.1
  obtain ⟨hp_meas₀, hp_nn₀, hp_int_one₀, hunb₀⟩ := hreg.1.self_of_nhds
  have hp_int₀ : Integrable (p φ) ν := by
    by_contra hnot; rw [integral_undef hnot] at hp_int_one₀; exact zero_ne_one hp_int_one₀
  have hμ_eq : μ = ν.withDensity (fun τ ↦ ENNReal.ofReal (p φ τ)) := trajMeasure_def M t π φ
  have hac_ν_μ : ν ≪ μ := hμ_eq ▸
    MeasureTheory.absolutelyContinuous_withDensity_ofReal hp_meas₀.aemeasurable hreg.2.1
  have hφ_hat_int_μ := hreg.2.2.2.1.integrable one_le_two
  have hφ_hat_meas_ν : AEStronglyMeasurable φ_hat ν :=
    ⟨hφ_hat_int_μ.1.mk φ_hat, hφ_hat_int_μ.1.stronglyMeasurable_mk,
      hac_ν_μ hφ_hat_int_μ.1.ae_eq_mk⟩
  have hφ_hat_int_ν : Integrable (fun τ ↦ p φ τ • φ_hat τ) ν := by
    have h := hφ_hat_int_μ; rw [trajMeasure_def] at h
    exact (integrable_withDensity_ofReal_iff hp_meas₀.aemeasurable hp_nn₀).mp h
  have hdiff₀ : ∀ᵐ τ ∂ν, DifferentiableAt ℝ (fun ψ ↦ p ψ τ) φ := by
    filter_upwards [hdom] with τ hτ using (hτ φ (mem_of_mem_nhds hs)).1
  have hfderiv_meas := aestronglyMeasurable_fderiv_of_nhds (hreg.1.mono fun _ h ↦ h.1) hdiff₀
  have hfderiv_smul_meas : AEStronglyMeasurable
      (fun τ ↦ (fderiv ℝ (fun ψ ↦ p ψ τ) φ).smulRight (φ_hat τ)) ν :=
    (ContinuousLinearMap.smulRightL ℝ (ParamSpace m)
      (ParamSpace m)).aestronglyMeasurable_comp₂ hfderiv_meas hφ_hat_meas_ν
  have hint_2_clm : Integrable (fun τ ↦ fderiv ℝ (fun ψ ↦ p ψ τ) φ) ν :=
    hbound_int.mono' hfderiv_meas (by filter_upwards [hdom] with τ hτ using
      (hτ φ (mem_of_mem_nhds hs)).2)
  have hint_1_clm : Integrable (fun τ ↦ (fderiv ℝ (fun ψ ↦ p ψ τ) φ).smulRight (φ_hat τ)) ν := by
    refine hprod_int.mono' hfderiv_smul_meas ?_
    filter_upwards [hdom] with τ hτ; rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm]
    exact mul_le_mul_of_nonneg_left (hτ φ (mem_of_mem_nhds hs)).2 (norm_nonneg _)
  have hderiv_mass : HasFDerivAt (fun φ' ↦ ∫ τ, p φ' τ ∂ν)
      (∫ τ, fderiv ℝ (fun ψ ↦ p ψ τ) φ ∂ν) φ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun φ' τ ↦ fderiv ℝ (fun ψ ↦ p ψ τ) φ')
      hs (hreg.1.mono fun _ h ↦ h.1) hp_int₀ hfderiv_meas
      (by filter_upwards [hdom] with τ hτ φ' hφ' using (hτ φ' hφ').2) hbound_int
      (by filter_upwards [hdom] with τ hτ φ' hφ' using (hτ φ' hφ').1.hasFDerivAt)
  have hderiv_unb : HasFDerivAt (fun φ' ↦ ∫ τ, p φ' τ • φ_hat τ ∂ν)
      (∫ τ, (fderiv ℝ (fun ψ ↦ p ψ τ) φ).smulRight (φ_hat τ) ∂ν) φ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun φ' τ ↦ (fderiv ℝ (fun ψ ↦ p ψ τ) φ').smulRight (φ_hat τ)) hs
      (hreg.1.mono fun _ h ↦ h.1.smul hφ_hat_meas_ν) hφ_hat_int_ν hfderiv_smul_meas
      (by filter_upwards [hdom] with τ hτ φ' hφ'
          rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm]
          exact mul_le_mul_of_nonneg_left (hτ φ' hφ').2 (norm_nonneg _)) hprod_int
      (by filter_upwards [hdom] with τ hτ φ' hφ' using
          (hτ φ' hφ').1.hasFDerivAt.smul_const (φ_hat τ))
  have hunb_ev : (fun φ' ↦ ∫ τ, p φ' τ • φ_hat τ ∂ν) =ᶠ[𝓝 φ] id := by
    filter_upwards [hreg.1] with φ' hφ'; rcases hφ' with ⟨hmeas', hnn', -, hunb'⟩
    rw [← integral_withDensity_ofReal hmeas'.aemeasurable hnn' φ_hat, ← trajMeasure_def, hunb',
      id_eq]
  have hint_fderiv_zero := hderiv_mass.unique
    ((hasFDerivAt_const (1 : ℝ) φ).congr_of_eventuallyEq (hreg.1.mono fun _ h ↦ h.2.2.1))
  have hint_fderiv_id := hderiv_unb.unique ((hasFDerivAt_id φ).congr_of_eventuallyEq hunb_ev)
  let v_lp : ParamSpace m := WithLp.toLp 2 v
  let w_lp : ParamSpace m := WithLp.toLp 2 w
  have hchain_ae : ∀ᵐ τ ∂ν, fderiv ℝ (fun ψ ↦ p ψ τ) φ v_lp =
      p φ τ * inner ℝ (M.trajScore t π τ φ) v_lp := by
    filter_upwards [hreg.2.1, hdom] with τ hτ_pos hτ_dom
    have hlog : HasFDerivAt (M.trajLogLikelihood t π τ)
        ((p φ τ)⁻¹ • fderiv ℝ (fun ψ ↦ p ψ τ) φ) φ := by
      rw [show M.trajLogLikelihood t π τ = fun ψ ↦ Real.log (p ψ τ) from
        funext fun ψ ↦ trajLogLikelihood_def M t π τ ψ]
      exact (hτ_dom φ (mem_of_mem_nhds hs)).1.hasFDerivAt.log hτ_pos.ne'
    have hap := congr_arg (fun L : ParamSpace m →L[ℝ] ℝ ↦ L v_lp) hlog.fderiv
    simp only [smul_apply, smul_eq_mul] at hap
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, ← trajScore_def] at hap
    have hne : p φ τ ≠ 0 := hτ_pos.ne'
    calc fderiv ℝ (fun ψ ↦ p ψ τ) φ v_lp
        = p φ τ * ((p φ τ)⁻¹ * fderiv ℝ (fun ψ ↦ p ψ τ) φ v_lp) := by field_simp [hne]
      _ = p φ τ * inner ℝ (M.trajScore t π τ φ) v_lp := by rw [← hap]
  have hmean_coord : ∀ a : Fin m, ∫ y, φ_hat y a ∂μ = φ a := fun a ↦ by
    simpa [hunb₀] using (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm hφ_hat_int_μ
  have hrhs_μ : ∫ τ, (w ⬝ᵥ (WithLp.ofLp (φ_hat τ) - fun a ↦ ∫ y, φ_hat y a ∂μ)) *
        (trajLinearScoreOp M t π φ hreg.2.2.2.2.1 v) τ ∂μ =
      ∫ τ, inner ℝ w_lp (φ_hat τ - φ) * inner ℝ (M.trajScore t π τ φ) v_lp ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [trajLinearScoreOp_ae_eq M t π φ hreg.2.2.2.2.1 v] with τ hτ
    rw [hτ]; congr 1; rw [PiLp.inner_apply, dotProduct]
    simp only [w_lp, RCLike.inner_apply, conj_trivial, Pi.sub_apply, hmean_coord]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  change _ = ∫ τ, (w ⬝ᵥ (WithLp.ofLp (φ_hat τ) - fun a ↦ ∫ y, φ_hat y a ∂μ)) *
    (trajLinearScoreOp M t π φ hreg.2.2.2.2.1 v) τ ∂μ
  rw [hrhs_μ, hμ_eq, integral_withDensity_ofReal hp_meas₀.aemeasurable hp_nn₀]
  let L_vec : (ParamSpace m →L[ℝ] ParamSpace m) →L[ℝ] ℝ :=
    (innerSL ℝ w_lp).comp (ContinuousLinearMap.apply ℝ (ParamSpace m) v_lp)
  let L_real : (ParamSpace m →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v_lp
  have h_congr_ν : ∫ τ, p φ τ • (inner ℝ w_lp (φ_hat τ - φ) *
        inner ℝ (M.trajScore t π τ φ) v_lp) ∂ν =
      ∫ τ, (L_vec ((fderiv ℝ (fun ψ ↦ p ψ τ) φ).smulRight (φ_hat τ)) -
        inner ℝ w_lp φ * L_real (fderiv ℝ (fun ψ ↦ p ψ τ) φ)) ∂ν := by
    refine integral_congr_ae ?_; filter_upwards [hchain_ae] with τ hτ
    dsimp only [L_vec, L_real, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [smul_eq_mul, inner_sub_right, inner_smul_right]
    calc p φ τ * ((inner ℝ w_lp (φ_hat τ) - inner ℝ w_lp φ) * inner ℝ (M.trajScore t π τ φ) v_lp)
        = (inner ℝ w_lp (φ_hat τ) - inner ℝ w_lp φ) *
            (p φ τ * inner ℝ (M.trajScore t π τ φ) v_lp) := by ring
      _ = (inner ℝ w_lp (φ_hat τ) - inner ℝ w_lp φ) * fderiv ℝ (fun ψ ↦ p ψ τ) φ v_lp := by
          rw [← hτ]
      _ = fderiv ℝ (fun ψ ↦ p ψ τ) φ v_lp * inner ℝ w_lp (φ_hat τ) -
            inner ℝ w_lp φ * fderiv ℝ (fun ψ ↦ p ψ τ) φ v_lp := by ring
  rw [h_congr_ν, integral_sub (L_vec.integrable_comp hint_1_clm)
    ((L_real.integrable_comp hint_2_clm).const_mul _),
    L_vec.integral_comp_comm hint_1_clm, hint_fderiv_id,
    integral_const_mul, L_real.integral_comp_comm hint_2_clm, hint_fderiv_zero,
    map_zero, mul_zero, sub_zero]
  dsimp only [L_vec, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply]
  rw [Matrix.one_mulVec, PiLp.inner_apply, dotProduct]
  simp only [w_lp, v_lp, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Multivariate Cramér–Rao Loewner inequality: under `CramerRaoRegularity`,
$\mathrm{Cov}(\hat\phi) - \mathcal{F}_\phi(\pi)^{-1}$ is PSD, equivalently
$\mathcal{F}_\phi(\pi)^{-1} \preceq \mathrm{Cov}(\hat\phi)$ in `MatrixOrder`. -/
theorem cramer_rao_cov_loewner {d_s d_a m : ℕ} {M : HiddenParamMDP d_s d_a m} {t : ℕ}
    {π : StochasticPolicy d_s d_a} {φ : ParamSpace m}
    {φ_hat : TrajPrefix d_s d_a t → ParamSpace m} (hreg : M.CramerRaoRegularity t π φ φ_hat) :
    (estimatorCovMatrix φ_hat (M.trajMeasure t π φ) - (M.trajFIM t π φ)⁻¹).PosSemidef ∧
      (M.trajFIM t π φ)⁻¹ ≤ estimatorCovMatrix φ_hat (M.trajMeasure t π φ) := by
  have _ : IsProbabilityMeasure (M.trajMeasure t π φ) := hreg.isProbabilityMeasure
  have hS_fim := fisherMatrix_trajLinearScoreOp M t π φ hreg.2.2.2.2.1
  have hpsd : (estimatorCovMatrix φ_hat (M.trajMeasure t π φ) -
      (M.trajFIM t π φ)⁻¹).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.isHermitian_iff_isSymm.mpr (isSymm_estimatorCovMatrix _ _)).sub
      hreg.2.2.2.2.2.isHermitian.inv, fun w ↦ ?_⟩
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg,
      dotProduct_mulVec_estimatorCovMatrix hreg.2.2.2.1 w]
    simpa [hS_fim] using InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral
      (hS_fim.symm ▸ hreg.2.2.2.2.2) (fun a ↦ memLp_coord hreg.2.2.2.1 a)
      (cramerRao_covariance_score_identity hreg) w
  exact ⟨hpsd, hpsd⟩

/-- Multivariate Cramér–Rao MSE trace inequality: under `CramerRaoRegularity`,
$\mathbb{E}[\|\hat\phi - \phi\|^2] = \mathrm{tr}(\Sigma_{\hat\phi}) \ge
\mathrm{tr}(\mathcal{F}_\phi(\pi)^{-1})$. -/
theorem cramer_rao_mse_trace_bound {d_s d_a m : ℕ} {M : HiddenParamMDP d_s d_a m} {t : ℕ}
    {π : StochasticPolicy d_s d_a} {φ : ParamSpace m}
    {φ_hat : TrajPrefix d_s d_a t → ParamSpace m} (hreg : M.CramerRaoRegularity t π φ φ_hat) :
    ∫ τ, ‖φ_hat τ - φ‖ ^ 2 ∂(M.trajMeasure t π φ) =
        (estimatorCovMatrix φ_hat (M.trajMeasure t π φ)).trace ∧
      ((M.trajFIM t π φ)⁻¹).trace ≤ ∫ τ, ‖φ_hat τ - φ‖ ^ 2 ∂(M.trajMeasure t π φ) := by
  let _ : IsProbabilityMeasure (M.trajMeasure t π φ) := hreg.isProbabilityMeasure
  have hmse := estimator_mse_eq_cov_trace hreg.2.2.2.1 hreg.1.self_of_nhds.2.2.2
  have htr_nonneg := (cramer_rao_cov_loewner hreg).1.trace_nonneg
  rw [Matrix.trace_sub] at htr_nonneg; exact ⟨hmse, by linarith⟩

end HiddenParamMDP

/-! ### Concrete Two-Parameter Gaussian Hidden-Parameter MDP Cramér–Rao Equality Witness -/

/-- Concrete two-parameter Gaussian hidden-parameter MDP on $\mathbb{R}^2$ with standard Gaussian
initial density, Dirac action reference at $0$, and transition density $\mathcal{N}(\phi, I_2)$. -/
def gaussianTwoDimMDP : HiddenParamMDP 2 1 2 where
  stateSet := Set.univ
  actionSet := Set.univ
  paramSet := Metric.closedBall 0 1
  stateRef := volume
  actionRef := Measure.dirac 0
  initDensity := multivariateGaussianPDFReal 0 1
  transDensity := fun _ _ φ s' ↦ multivariateGaussianPDFReal φ 1 s'
  paramPrior := multivariateGaussian 0 1
  reward := fun _ _ ↦ 0
  horizon := 1
  horizon_pos := Nat.zero_lt_one
  discount := 1
  discount_pos := zero_lt_one
  discount_le_one := le_rfl

/-- Constant unit stochastic policy density $\pi(a \mid s) = 1$ for `Measure.dirac 0`. -/
def gaussianConstPolicy : StochasticPolicy 2 1 := fun _ _ ↦ 1

theorem gaussianConstPolicy_def : gaussianConstPolicy = fun _ _ ↦ (1 : ℝ) := by rfl

/-- Single-step next-state estimator $\hat\phi(\tau_1) = s_1$ on `TrajPrefix 2 1 1`. -/
def gaussianNextStateEstimator (τ : TrajPrefix 2 1 1) : ParamSpace 2 := nextStateAt τ 0

theorem gaussianNextStateEstimator_def (τ : TrajPrefix 2 1 1) :
    gaussianNextStateEstimator τ = nextStateAt τ 0 := by rfl

private def embedGaussianTraj (p : StateSpace 2 × StateSpace 2) : TrajPrefix 2 1 1 :=
  WithLp.toLp 2 (p.1, WithLp.toLp 2 fun _ : Fin 1 ↦ WithLp.toLp 2 (0, p.2))

@[simp] private lemma initState_embedGaussianTraj (p : StateSpace 2 × StateSpace 2) :
    initState (embedGaussianTraj p) = p.1 := by rw [initState_def]; rfl

@[simp] private lemma nextStateAt_embedGaussianTraj (p : StateSpace 2 × StateSpace 2) :
    nextStateAt (embedGaussianTraj p) 0 = p.2 := by rw [nextStateAt_def]; rfl

private lemma continuous_embedGaussianTraj : Continuous embedGaussianTraj :=
  (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_fst.prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
      (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk continuous_snd))))

private lemma continuous_initState {d_s d_a t : ℕ} :
    Continuous (initState (d_s := d_s) (d_a := d_a) (t := t)) := by
  rw [funext initState_def]; exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)

private lemma continuous_nextStateAt {d_s d_a t : ℕ} (k : Fin t) :
    Continuous (fun τ : TrajPrefix d_s d_a t ↦ nextStateAt τ k) := by
  rw [funext fun τ ↦ nextStateAt_def τ k]
  exact continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp ((continuous_apply k).comp
    ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)))))

private lemma gaussianTwoDimMDP_trajRef_eq : gaussianTwoDimMDP.trajRef 1 =
    ((volume : Measure (StateSpace 2)).prod volume).map embedGaussianTraj := by
  rw [HiddenParamMDP.trajRef_def]
  let stepMap : StateSpace 2 → TrajStep 2 1 := fun s₁ ↦ WithLp.toLp 2 (0, s₁)
  have hstep_cont : Continuous stepMap :=
    (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk continuous_id)
  have hstep : ((Measure.dirac (0 : ActionSpace 1)).prod
      (volume : Measure (StateSpace 2))).map (WithLp.toLp 2) = volume.map stepMap := by
    rw [Measure.dirac_prod,
      Measure.map_map (WithLp.prod_continuous_toLp 2 _ _).measurable measurable_prodMk_left]; rfl
  let stepRef : Measure (TrajStep 2 1) := volume.map stepMap
  let stepsMap : StateSpace 2 → PiLp 2 (fun _ : Fin 1 ↦ TrajStep 2 1) :=
    fun s₁ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ stepMap s₁
  have hsteps_cont : Continuous stepsMap :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ hstep_cont)
  have hsteps : (Measure.pi fun _ : Fin 1 ↦ stepRef).map (WithLp.toLp 2) =
      volume.map stepsMap := by
    rw [((measurePreserving_piUnique fun _ : Fin 1 ↦ stepRef).symm _).map_eq.symm,
      Measure.map_map (PiLp.continuous_toLp 2 _).measurable
        (MeasurableEquiv.piUnique _).symm.measurable,
      Measure.map_map ((PiLp.continuous_toLp 2 _).measurable.comp
        (MeasurableEquiv.piUnique _).symm.measurable) hstep_cont.measurable]; rfl
  change (volume.prod ((Measure.pi fun _ : Fin 1 ↦
    ((Measure.dirac (0 : ActionSpace 1)).prod (volume : Measure (StateSpace 2))).map
      (WithLp.toLp 2)).map (WithLp.toLp 2))).map (WithLp.toLp 2) = _
  simp_rw [hstep]
  change (volume.prod ((Measure.pi fun _ : Fin 1 ↦ stepRef).map (WithLp.toLp 2))).map
    (WithLp.toLp 2) = _
  rw [hsteps, ← (MeasurePreserving.id (volume : Measure (StateSpace 2))).prod
      ⟨hsteps_cont.measurable, rfl⟩ |>.map_eq,
    Measure.map_map (WithLp.prod_continuous_toLp 2 _ _).measurable
      (measurable_id.prodMap hsteps_cont.measurable)]; rfl

private lemma gaussianPDFReal_smul_one_eq {c : ℝ} (hc : 0 < c) (φ x : ParamSpace 2) :
    multivariateGaussianPDFReal φ (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x =
      (2 * Real.pi) ^ (-(2 : ℝ) / 2) * (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-c⁻¹ * ‖x - φ‖ ^ 2 / 2) := by
  have hinv : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = c⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hc.ne', one_smul])
  have hone_lin : ∀ y : ParamSpace 2,
      Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ) y = y := fun y ↦ by ext i; simp
  have hquad : inner ℝ (x - φ)
      (Matrix.toEuclideanLin (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ (x - φ)) =
      c⁻¹ * ‖x - φ‖ ^ 2 := by
    rw [hinv, map_smul, LinearMap.smul_apply, hone_lin, inner_smul_right,
      real_inner_self_eq_norm_sq]
  rw [congr_fun (multivariateGaussianPDFReal_def φ (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))) x,
    Fintype.card_fin, hquad]; ring_nf

private lemma gaussianPDFReal_one_eq (φ x : ParamSpace 2) : multivariateGaussianPDFReal φ 1 x =
    (2 * Real.pi) ^ (-(2 : ℝ) / 2) * Real.exp (-‖x - φ‖ ^ 2 / 2) := by
  simpa [one_smul] using gaussianPDFReal_smul_one_eq zero_lt_one φ x

private lemma gaussianTwoDimMDP_trajDensity_eq (φ : ParamSpace 2) (τ : TrajPrefix 2 1 1) :
    gaussianTwoDimMDP.trajDensity 1 gaussianConstPolicy φ τ =
      multivariateGaussianPDFReal 0 1 (initState τ) *
        multivariateGaussianPDFReal φ 1 (nextStateAt τ 0) := by
  rw [HiddenParamMDP.trajDensity_def, Fin.prod_univ_one]
  simp [gaussianTwoDimMDP, gaussianConstPolicy]

private lemma gaussianTwoDimMDP_trajMeasure_eq (φ : ParamSpace 2) :
    gaussianTwoDimMDP.trajMeasure 1 gaussianConstPolicy φ =
      ((multivariateGaussian (0 : StateSpace 2) 1).prod
        (multivariateGaussian φ 1)).map embedGaussianTraj := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  rw [HiddenParamMDP.trajMeasure_def, gaussianTwoDimMDP_trajRef_eq,
    multivariateGaussian_eq_withDensity h1 0, multivariateGaussian_eq_withDensity h1 φ,
    MeasureTheory.prod_withDensity (measurable_multivariateGaussianPDF 0 1)
      (measurable_multivariateGaussianPDF φ 1)]
  have hdens_meas : Measurable fun τ : TrajPrefix 2 1 1 ↦
      ENNReal.ofReal (gaussianTwoDimMDP.trajDensity 1 gaussianConstPolicy φ τ) := by
    rw [funext fun τ ↦ congr_arg ENNReal.ofReal (gaussianTwoDimMDP_trajDensity_eq φ τ)]
    exact (((measurable_multivariateGaussianPDFReal 0 1).comp continuous_initState.measurable).mul
      ((measurable_multivariateGaussianPDFReal φ 1).comp
        (continuous_nextStateAt 0).measurable)).ennreal_ofReal
  rw [← Measure.map_withDensity_comp continuous_embedGaussianTraj.measurable hdens_meas]
  congr 2; ext p
  rw [Function.comp_apply, gaussianTwoDimMDP_trajDensity_eq, initState_embedGaussianTraj,
    nextStateAt_embedGaussianTraj, ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg 0 1 p.1),
    congr_fun (multivariateGaussianPDF_def 0 1) p.1,
    congr_fun (multivariateGaussianPDF_def φ 1) p.2]

private lemma hasFDerivAt_gaussianTrajDensity (τ : TrajPrefix 2 1 1) (φ' : ParamSpace 2) :
    HasFDerivAt (fun ψ ↦ gaussianTwoDimMDP.trajDensity 1 gaussianConstPolicy ψ τ)
      (gaussianTwoDimMDP.trajDensity 1 gaussianConstPolicy φ' τ •
        toDual ℝ (ParamSpace 2) (nextStateAt τ 0 - φ')) φ' := by
  have hquad : HasFDerivAt (fun ψ : ParamSpace 2 ↦ -‖nextStateAt τ 0 - ψ‖ ^ 2 / 2)
      (toDual ℝ (ParamSpace 2) (nextStateAt τ 0 - φ')) φ' := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hrem : (fun h : ParamSpace 2 ↦
        -‖nextStateAt τ 0 - (φ' + h)‖ ^ 2 / 2 - (-‖nextStateAt τ 0 - φ'‖ ^ 2 / 2) -
          (toDual ℝ (ParamSpace 2) (nextStateAt τ 0 - φ')) h) = fun h ↦ -‖h‖ ^ 2 / 2 := by
      ext h
      have hexp : ‖(nextStateAt τ 0 - φ') - h‖ ^ 2 =
          ‖nextStateAt τ 0 - φ'‖ ^ 2 - 2 * inner ℝ (nextStateAt τ 0 - φ') h + ‖h‖ ^ 2 := by
        simpa [sq] using norm_sub_sq_real (nextStateAt τ 0 - φ') h
      rw [sub_add_eq_sub_sub, hexp, InnerProductSpace.toDual_apply_apply]; ring
    rw [hrem, Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ParamSpace 2) (half_pos hc)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg ‖h‖), abs_two, sq]
    nlinarith [norm_nonneg h]
  let c₀ : ℝ := multivariateGaussianPDFReal 0 1 (initState τ) * (2 * Real.pi) ^ (-(2 : ℝ) / 2)
  have hfun : (fun ψ ↦ gaussianTwoDimMDP.trajDensity 1 gaussianConstPolicy ψ τ) =
      fun ψ ↦ c₀ * Real.exp (-‖nextStateAt τ 0 - ψ‖ ^ 2 / 2) := by
    ext ψ; rw [gaussianTwoDimMDP_trajDensity_eq, gaussianPDFReal_one_eq (φ := ψ)]; ring
  have hval : c₀ * Real.exp (-‖nextStateAt τ 0 - φ'‖ ^ 2 / 2) =
      gaussianTwoDimMDP.trajDensity 1 gaussianConstPolicy φ' τ := by
    rw [gaussianTwoDimMDP_trajDensity_eq, gaussianPDFReal_one_eq (φ := φ')]; ring
  rw [hfun, ← hval, mul_smul]; exact hquad.exp.const_mul c₀

private lemma gaussianTwoDimMDP_trajScore_eq (τ : TrajPrefix 2 1 1) (φ : ParamSpace 2) :
    gaussianTwoDimMDP.trajScore 1 gaussianConstPolicy τ φ = nextStateAt τ 0 - φ := by
  have hpos : 0 < gaussianTwoDimMDP.trajDensity 1 gaussianConstPolicy φ τ := by
    rw [gaussianTwoDimMDP_trajDensity_eq]
    exact mul_pos (multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos 0 _)
      (multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos φ _)
  have hll : HasFDerivAt (gaussianTwoDimMDP.trajLogLikelihood 1 gaussianConstPolicy τ)
      (toDual ℝ (ParamSpace 2) (nextStateAt τ 0 - φ)) φ := by
    rw [show gaussianTwoDimMDP.trajLogLikelihood 1 gaussianConstPolicy τ =
        fun ψ ↦ Real.log (gaussianTwoDimMDP.trajDensity 1 gaussianConstPolicy ψ τ) from
      funext fun ψ ↦ HiddenParamMDP.trajLogLikelihood_def _ _ _ _ ψ]
    have hlog := (hasFDerivAt_gaussianTrajDensity τ φ).log hpos.ne'
    rwa [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hlog
  rw [HiddenParamMDP.trajScore_def]; exact (hasGradientAt_iff_hasFDerivAt.mpr hll).gradient

/-- The concrete two-parameter Gaussian hidden-parameter MDP satisfies all `CramerRaoRegularity`
hypotheses at every parameter $\phi \in \mathbb{R}^2$ and achieves exact Cramér–Rao equality
$\Sigma_{\hat\phi} = I_2 = \mathcal{F}_\phi^{-1}$. -/
theorem gaussianTwoDimMDP_cramerRao_equality (φ : ParamSpace 2) :
    gaussianTwoDimMDP.CramerRaoRegularity 1 gaussianConstPolicy φ gaussianNextStateEstimator ∧
      gaussianTwoDimMDP.trajFIM 1 gaussianConstPolicy φ = 1 ∧
      estimatorCovMatrix gaussianNextStateEstimator
        (gaussianTwoDimMDP.trajMeasure 1 gaussianConstPolicy φ) = 1 ∧
      estimatorCovMatrix gaussianNextStateEstimator
        (gaussianTwoDimMDP.trajMeasure 1 gaussianConstPolicy φ) =
          (gaussianTwoDimMDP.trajFIM 1 gaussianConstPolicy φ)⁻¹ ∧
      ∫ τ, ‖gaussianNextStateEstimator τ - φ‖ ^ 2
        ∂(gaussianTwoDimMDP.trajMeasure 1 gaussianConstPolicy φ) =
          ((gaussianTwoDimMDP.trajFIM 1 gaussianConstPolicy φ)⁻¹).trace := by
  let M₀ := gaussianTwoDimMDP; let π₀ := gaussianConstPolicy; let est := gaussianNextStateEstimator
  have h1_pos : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hhat_meas : Measurable est := (continuous_nextStateAt 0).measurable
  have hhasLaw : ∀ φ' : ParamSpace 2,
      HasLaw est (multivariateGaussian φ' 1) (M₀.trajMeasure 1 π₀ φ') := fun φ' ↦
    ⟨hhat_meas.aemeasurable, by
      rw [gaussianTwoDimMDP_trajMeasure_eq φ',
        Measure.map_map hhat_meas continuous_embedGaussianTraj.measurable,
        show est ∘ embedGaussianTraj = Prod.snd by
          ext p; simp [est, gaussianNextStateEstimator_def]]
      exact Measure.snd_prod⟩
  have hprob : ∀ φ' : ParamSpace 2, IsProbabilityMeasure (M₀.trajMeasure 1 π₀ φ') :=
    fun φ' ↦ (hhasLaw φ').hasGaussianLaw.isProbabilityMeasure
  let _ : IsProbabilityMeasure (M₀.trajMeasure 1 π₀ φ) := hprob φ
  have hid_lp : MemLp id 2 (multivariateGaussian φ 1) := IsGaussian.hasGaussianLaw_id.memLp_two
  have hhat_lp := (hhasLaw φ).hasGaussianLaw.memLp_two
  have hscore_lp : MemLp (fun τ ↦ M₀.trajScore 1 π₀ τ φ) 2 (M₀.trajMeasure 1 π₀ φ) := by
    rw [funext fun τ ↦ gaussianTwoDimMDP_trajScore_eq τ φ]; exact hhat_lp.sub (memLp_const φ)
  have hunbiased : ∀ φ' : ParamSpace 2, ∫ τ, est τ ∂(M₀.trajMeasure 1 π₀ φ') = φ' :=
    fun φ' ↦ integral_of_hasLaw_multivariateGaussian (hhasLaw φ')
  have hmean_coord : ∀ i : Fin 2, ∫ τ, est τ i ∂(M₀.trajMeasure 1 π₀ φ) = φ i := fun i ↦ by
    simpa [hunbiased φ] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hhat_lp.integrable one_le_two)
  have hcov_eq_one : estimatorCovMatrix est (M₀.trajMeasure 1 π₀ φ) = 1 := by
    ext i j; rw [estimatorCovMatrix_apply, hmean_coord i, hmean_coord j,
      ← covMatrix_multivariateGaussian φ h1_pos.posSemidef, TauCeti.covMatrix_apply]
    have h_int_prod : Integrable (fun x : ParamSpace 2 ↦ (x i - φ i) * (x j - φ j))
        (multivariateGaussian φ 1) :=
      ((memLp_coord hid_lp i).sub (memLp_const (φ i))).integrable_mul
        ((memLp_coord hid_lp j).sub (memLp_const (φ j)))
    have hmap_int := integral_map hhat_meas.aemeasurable
      ((hhasLaw φ).map_eq.symm ▸ h_int_prod.1)
    rw [(hhasLaw φ).map_eq] at hmap_int
    change _ = ∫ x : ParamSpace 2, (x i - ∫ z, z i ∂(multivariateGaussian φ 1)) *
      (x j - ∫ z, z j ∂(multivariateGaussian φ 1)) ∂(multivariateGaussian φ 1)
    rw [integral_eval_multivariateGaussian φ 1 i, integral_eval_multivariateGaussian φ 1 j,
      ← hmap_int]
  have hfim_eq_one : M₀.trajFIM 1 π₀ φ = 1 := by
    refine (?_ : M₀.trajFIM 1 π₀ φ =
      estimatorCovMatrix est (M₀.trajMeasure 1 π₀ φ)).trans hcov_eq_one
    ext i j; rw [HiddenParamMDP.trajFIM_apply, estimatorCovMatrix_apply, hmean_coord i,
      hmean_coord j]
    exact integral_congr_ae (Eventually.of_forall fun τ ↦ by
      dsimp only [M₀, π₀, est]; rw [gaussianTwoDimMDP_trajScore_eq τ φ,
        gaussianNextStateEstimator_def]; rfl)
  let S2 : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  have hS2_pos : S2.PosDef := Matrix.PosDef.smul h1_pos zero_lt_two
  let K2 : ℝ := (2 * Real.pi) ^ (-(2 : ℝ) / 2) * S2.det ^ (-(1 : ℝ) / 2)
  have hK2_pos : 0 < K2 := by have := hS2_pos.det_pos; positivity
  let C_env : ℝ := Real.exp (1 / 2) * (2 * Real.pi) ^ (-(2 : ℝ) / 2) * K2⁻¹
  let bound : TrajPrefix 2 1 1 → ℝ := fun τ ↦
    (C_env * multivariateGaussianPDFReal 0 1 (initState τ)) *
      (multivariateGaussianPDFReal φ S2 (nextStateAt τ 0) * (‖nextStateAt τ 0 - φ‖ + 1))
  have hp0_int : Integrable (multivariateGaussianPDFReal (0 : StateSpace 2) 1) volume := by
    have hwd := multivariateGaussian_eq_withDensity h1_pos 0
    simp only [multivariateGaussianPDF_def] at hwd
    exact integrable_of_eq_withDensity hwd (measurable_multivariateGaussianPDFReal 0 1).aemeasurable
      (Eventually.of_forall (multivariateGaussianPDFReal_nonneg 0 1))
  have hint_P2 : ∀ {f : StateSpace 2 → ℝ}, Integrable f (multivariateGaussian φ S2) →
      Integrable (fun x ↦ multivariateGaussianPDFReal φ S2 x * f x) volume := fun hf ↦ by
    have hP2_wd : multivariateGaussian φ S2 = volume.withDensity
        (fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal φ S2 x)) := by
      simpa [multivariateGaussianPDF_def] using multivariateGaussian_eq_withDensity hS2_pos φ
    rw [hP2_wd, integrable_withDensity_ofReal_iff
      (measurable_multivariateGaussianPDFReal φ S2).aemeasurable
      (Eventually.of_forall (multivariateGaussianPDFReal_nonneg φ S2))] at hf
    simpa only [smul_eq_mul] using hf
  have hid_P2 : MemLp id 2 (multivariateGaussian φ S2) := IsGaussian.hasGaussianLaw_id.memLp_two
  have hf1_lp : MemLp (fun x : StateSpace 2 ↦ ‖x - φ‖ + 1) 2 (multivariateGaussian φ S2) :=
    (hid_P2.sub (memLp_const φ)).norm.add (memLp_const 1)
  have hbound_meas : Measurable bound :=
    (((measurable_multivariateGaussianPDFReal 0 1).comp continuous_initState.measurable).const_mul
      C_env).mul (((measurable_multivariateGaussianPDFReal φ S2).comp
        (continuous_nextStateAt 0).measurable).mul
        ((((continuous_nextStateAt 0).sub continuous_const).norm).add continuous_const).measurable)
  have hbound_int : Integrable bound (M₀.trajRef 1) := by
    rw [gaussianTwoDimMDP_trajRef_eq, integrable_map_measure hbound_meas.aestronglyMeasurable
      continuous_embedGaussianTraj.measurable.aemeasurable,
      show bound ∘ embedGaussianTraj = fun p : StateSpace 2 × StateSpace 2 ↦
        (C_env * multivariateGaussianPDFReal 0 1 p.1) *
          (multivariateGaussianPDFReal φ S2 p.2 * (‖p.2 - φ‖ + 1)) by ext p; simp [bound]]
    exact (hp0_int.const_mul C_env).mul_prod (hint_P2 (hf1_lp.integrable one_le_two))
  have hprod_int : Integrable (fun τ ↦ ‖est τ‖ * bound τ) (M₀.trajRef 1) := by
    rw [gaussianTwoDimMDP_trajRef_eq, integrable_map_measure (g := fun τ ↦ ‖est τ‖ * bound τ)
      (hhat_meas.norm.mul hbound_meas).aestronglyMeasurable
      continuous_embedGaussianTraj.measurable.aemeasurable,
      show (fun τ ↦ ‖est τ‖ * bound τ) ∘ embedGaussianTraj = fun p : StateSpace 2 × StateSpace 2 ↦
        (C_env * multivariateGaussianPDFReal 0 1 p.1) *
          (multivariateGaussianPDFReal φ S2 p.2 * (‖p.2‖ * (‖p.2 - φ‖ + 1))) by
        ext p; simp [bound, est, gaussianNextStateEstimator_def]; ring]
    exact (hp0_int.const_mul C_env).mul_prod (hint_P2 (hid_P2.norm.integrable_mul hf1_lp))
  have hdom : ∀ τ : TrajPrefix 2 1 1, ∀ φ' ∈ Metric.ball φ 1,
      DifferentiableAt ℝ (fun ψ ↦ M₀.trajDensity 1 π₀ ψ τ) φ' ∧
        ‖fderiv ℝ (fun ψ ↦ M₀.trajDensity 1 π₀ ψ τ) φ'‖ ≤ bound τ := fun τ φ' hφ' ↦ by
    have hdf := hasFDerivAt_gaussianTrajDensity τ φ'
    refine ⟨hdf.differentiableAt, ?_⟩
    rw [hdf.fderiv, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
    have hd_nn : 0 ≤ M₀.trajDensity 1 π₀ φ' τ := by
      rw [gaussianTwoDimMDP_trajDensity_eq]
      exact mul_nonneg (multivariateGaussianPDFReal_nonneg 0 1 _)
        (multivariateGaussianPDFReal_nonneg φ' 1 _)
    rw [abs_of_nonneg hd_nn, gaussianTwoDimMDP_trajDensity_eq,
      gaussianPDFReal_one_eq φ' (nextStateAt τ 0)]
    let a : ℝ := ‖nextStateAt τ 0 - φ‖
    have hdist : ‖φ' - φ‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hφ'
    have hnorm_le : ‖nextStateAt τ 0 - φ'‖ ≤ a + 1 := by
      have htri : ‖(nextStateAt τ 0 - φ) - (φ' - φ)‖ ≤ a + ‖φ' - φ‖ := norm_sub_le _ _
      rw [sub_sub_sub_cancel_right] at htri; linarith
    have hexp_le : Real.exp (-‖nextStateAt τ 0 - φ'‖ ^ 2 / 2) ≤
        Real.exp (1 / 2) * Real.exp (-a ^ 2 / 4) := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (nextStateAt τ 0) φ' φ
      have hsq : a ^ 2 ≤ 2 * ‖nextStateAt τ 0 - φ'‖ ^ 2 + 2 := by
        nlinarith [norm_nonneg (nextStateAt τ 0 - φ), sq_nonneg (‖nextStateAt τ 0 - φ'‖ - 1)]
      rw [← Real.exp_add, Real.exp_le_exp]; linarith
    have hS2_val : multivariateGaussianPDFReal φ S2 (nextStateAt τ 0) =
        K2 * Real.exp (-a ^ 2 / 4) := by
      have h := gaussianPDFReal_smul_one_eq zero_lt_two φ (nextStateAt τ 0)
      change multivariateGaussianPDFReal φ S2 (nextStateAt τ 0) =
        (2 * Real.pi) ^ (-(2 : ℝ) / 2) * S2.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-2⁻¹ * a ^ 2 / 2) at h
      rw [h]; congr 1; ring_nf
    have hbound_eq : bound τ = multivariateGaussianPDFReal 0 1 (initState τ) *
        ((2 * Real.pi) ^ (-(2 : ℝ) / 2) * (Real.exp (1 / 2) * Real.exp (-a ^ 2 / 4))) *
          (a + 1) := by
      dsimp only [bound, C_env, a]; rw [hS2_val]; have hne := hK2_pos.ne'; field_simp [hne]; rfl
    have hp0_nn := multivariateGaussianPDFReal_nonneg 0 1 (initState τ)
    rw [hbound_eq]; gcongr
  have hreg : M₀.CramerRaoRegularity 1 π₀ φ est := by
    rw [HiddenParamMDP.cramerRaoRegularity_iff]
    refine ⟨Eventually.of_forall fun φ' ↦ ?_, Eventually.of_forall fun τ ↦ ?_,
      ⟨Metric.ball φ 1, Metric.ball_mem_nhds φ zero_lt_one, bound, hbound_int, hprod_int,
        Eventually.of_forall hdom⟩, hhat_lp, hscore_lp, hfim_eq_one.symm ▸ h1_pos⟩
    · have hdens_meas : Measurable (M₀.trajDensity 1 π₀ φ') := by
        rw [funext (gaussianTwoDimMDP_trajDensity_eq φ')]
        exact ((measurable_multivariateGaussianPDFReal 0 1).comp
          continuous_initState.measurable).mul
            ((measurable_multivariateGaussianPDFReal φ' 1).comp
              (continuous_nextStateAt 0).measurable)
      have hd_nn : ∀ τ, 0 ≤ M₀.trajDensity 1 π₀ φ' τ := fun τ ↦ by
        rw [gaussianTwoDimMDP_trajDensity_eq]
        exact mul_nonneg (multivariateGaussianPDFReal_nonneg 0 1 _)
          (multivariateGaussianPDFReal_nonneg φ' 1 _)
      have hint_one : ∫ τ, M₀.trajDensity 1 π₀ φ' τ ∂(M₀.trajRef 1) = 1 := by
        let _ := hprob φ'
        have hd_int := integrable_of_eq_withDensity (HiddenParamMDP.trajMeasure_def _ _ _ _)
          hdens_meas.aemeasurable (Eventually.of_forall hd_nn)
        have hmass : (M₀.trajMeasure 1 π₀ φ') Set.univ = 1 := measure_univ
        rw [HiddenParamMDP.trajMeasure_def, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal hd_int (Eventually.of_forall hd_nn)] at hmass
        have htr := congr_arg ENNReal.toReal hmass
        rwa [ENNReal.toReal_ofReal (integral_nonneg hd_nn), ENNReal.toReal_one] at htr
      exact ⟨hdens_meas.aestronglyMeasurable, Eventually.of_forall hd_nn, hint_one, hunbiased φ'⟩
    · rw [gaussianTwoDimMDP_trajDensity_eq]
      exact mul_pos (multivariateGaussianPDFReal_pos h1_pos.det_pos 0 _)
        (multivariateGaussianPDFReal_pos h1_pos.det_pos φ _)
  have hmse := (M₀.cramer_rao_mse_trace_bound hreg).1
  have hinv_one : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one 1)
  exact ⟨hreg, hfim_eq_one, hcov_eq_one, by rw [hcov_eq_one, hfim_eq_one, hinv_one],
    by rw [hmse, hcov_eq_one, hfim_eq_one, hinv_one]⟩

end Papers.arxiv_2605_12084

end

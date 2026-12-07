module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Archakov, Peter Reinhard Hansen, "The
   Generalized Fisher Transformation: Finite-Sample Properties and Inference", arXiv:2606.13864
   (v1), https://arxiv.org/abs/2606.13864. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13864.Basic
public import Papers.arxiv_2606_13864.CovarianceAndInference
public import PaperLib.Probability.Distributions.Elliptical
public import TauCeti.Probability.Moments.Covariance
import Papers.arxiv_2606_13864.SpectralBound
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Elliptical Distributions, Fourth-Moment Tensors, and Browne–Shapiro Covariances

This module formalizes zero-mean finite-fourth-moment elliptical distributions
$E(0, \Sigma, \kappa)$ built on the canonical `ProbabilityTheory.IsEllipticalWith` and
`ProbabilityTheory.IsSphericallySymmetric` carriers, derives the spherical and elliptical
fourth-moment tensors, proves the Browne–Shapiro (1986) covariance matrix of $\mathrm{vec}(X X')$,
establishes positive-diagonal scale invariance and radial kurtosis cancellation, and provides
explicit Gaussian ($\kappa = 0$) and non-Gaussian ($\kappa = 1/4 > 0$) non-vacuity witnesses under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.13864».IsEllipticalZeroMean`,
  `Papers.«arxiv-2606.13864».isEllipticalZeroMean_def`,
  `Papers.«arxiv-2606.13864».IsEllipticalZeroMean.isProbabilityMeasure`,
  `Papers.«arxiv-2606.13864».IsEllipticalZeroMean.isEllipticallySymmetric`,
  `Papers.«arxiv-2606.13864».IsEllipticalZeroMean.posSemidef`: zero-mean finite-fourth-moment
  elliptical distribution predicate $E(0, \Sigma, \kappa)$ and structural properties.
* `Papers.«arxiv-2606.13864».integral_coord_eq_zero_of_isSphericallySymmetric`,
  `Papers.«arxiv-2606.13864».integral_coord_mul_of_isSphericallySymmetric`,
  `Papers.«arxiv-2606.13864».integral_coord_four_of_isSphericallySymmetric`,
  `Papers.«arxiv-2606.13864».one_add_kurtosis_ge_third_of_isSphericallySymmetric`: spherical
  first-, second-, and fourth-moment tensor identities and the kurtosis lower bound
  $1 / 3 \le 1 + \kappa$.
* `Papers.«arxiv-2606.13864».ellipticalSampleCovAvar`,
  `Papers.«arxiv-2606.13864».ellipticalSampleCovAvar_apply`,
  `Papers.«arxiv-2606.13864».IsEllipticalZeroMean.memLp_four`,
  `Papers.«arxiv-2606.13864».IsEllipticalZeroMean.integral_eq_zero`,
  `Papers.«arxiv-2606.13864».IsEllipticalZeroMean.integral_mul_eq`,
  `Papers.«arxiv-2606.13864».IsEllipticalZeroMean.covMatrix_eq`,
  `Papers.«arxiv-2606.13864».IsEllipticalZeroMean.integral_four_eq`,
  `Papers.«arxiv-2606.13864».IsEllipticalZeroMean.covMatrix_vec_outer_eq`,
  `Papers.«arxiv-2606.13864».IsEllipticalZeroMean.one_add_kurtosis_pos`: elliptical moments and the
  Browne–Shapiro (1986) covariance identity for $\mathrm{vec}(X X')$.
* `Papers.«arxiv-2606.13864».IsEllipticalZeroMean.map_diagonal_mul`,
  `Papers.«arxiv-2606.13864».IsEllipticalZeroMean.map_stdDiag_eq_covToCorr`,
  `Papers.«arxiv-2606.13864».corrJacobian_mul_ellipticalSampleCovAvar_mul_transpose`: diagonal
  scale invariance, standardization to `Matrix.covToCorr`, and radial kurtosis cancellation.
* `Papers.«arxiv-2606.13864».isEllipticalZeroMean_multivariateGaussian`,
  `Papers.«arxiv-2606.13864».exists_isEllipticalZeroMean_pos_kurtosis`: non-vacuity witnesses for
  multivariate Gaussian ($\kappa = 0$) and Gaussian scale-mixture ($\kappa = 1/4 > 0$)
  distributions.

## Source correspondence

* `GFTfinitesample.tex` (`arXiv:2606.13864v1`):
  * Section 4.1 & Appendix A (lines 829–836, Eq. (6)): elliptical sampling $E(0, \Sigma,
    \kappa)$, Browne–Shapiro (1986) asymptotic covariance of $\mathrm{vec}(\hat{\Sigma})$, and
    radial kurtosis cancellation $P_C V_{\hat{\Sigma}} P_C' = V_C$.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker ENNReal RealInnerProductSpace

namespace Papers.arxiv_2606_13864

/-! ### 1. Canonical Elliptical Distribution Predicate $E(0, \Sigma, \kappa)$ -/

/-- Zero-mean elliptical distribution $E(0, \Sigma, \kappa)$ with finite fourth moments, built on
canonical `ProbabilityTheory.IsEllipticalWith`: $\mu = Q.\mathrm{map}(x \mapsto P x)$ for a
spherically symmetric probability measure $Q$ with finite fourth moments, standardized marginal
second moment $\mathbb{E}_Q[Z_i^2] = 1$, marginal fourth moment
$\mathbb{E}_Q[Z_i^4] = 3(1 + \kappa)$, and dispersion factorization $P P' = \Sigma$. -/
def IsEllipticalZeroMean {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (P : Matrix (Fin n) (Fin n) ℝ) (Q : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))),
    MeasureTheory.IsProbabilityMeasure Q ∧
    ProbabilityTheory.IsEllipticalWith 0 P Q μ ∧
    P * Pᵀ = S ∧
    MeasureTheory.MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z) 4 Q ∧
    (∀ i : Fin n, ∫ z, (z i) ^ 2 ∂Q = 1) ∧
    (∀ i : Fin n, ∫ z, (z i) ^ 4 ∂Q = 3 * (1 + κ))

theorem isEllipticalZeroMean_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) :
    IsEllipticalZeroMean S κ μ ↔
      ∃ (P : Matrix (Fin n) (Fin n) ℝ) (Q : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))),
        MeasureTheory.IsProbabilityMeasure Q ∧
        ProbabilityTheory.IsEllipticalWith 0 P Q μ ∧
        P * Pᵀ = S ∧
        MeasureTheory.MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z) 4 Q ∧
        (∀ i : Fin n, ∫ z, (z i) ^ 2 ∂Q = 1) ∧
        (∀ i : Fin n, ∫ z, (z i) ^ 4 ∂Q = 3 * (1 + κ)) :=
  Iff.rfl

/-- Every zero-mean elliptical distribution is a probability measure. -/
theorem IsEllipticalZeroMean.isProbabilityMeasure {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsEllipticalZeroMean S κ μ) :
    MeasureTheory.IsProbabilityMeasure μ := by
  rcases hμ with ⟨P, Q, hQprob, hEll, -, -, -, -⟩
  rw [isEllipticalWith_iff] at hEll
  rw [hEll.2]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_ellipticalTransform 0 P).aemeasurable).mpr hQprob

/-- Every zero-mean elliptical distribution is elliptically symmetric. -/
theorem IsEllipticalZeroMean.isEllipticallySymmetric {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    {κ : ℝ} {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsEllipticalZeroMean S κ μ) :
    ProbabilityTheory.IsEllipticallySymmetric μ := by
  rcases hμ with ⟨P, Q, hQprob, hEll, -, -, -, -⟩
  exact isEllipticallySymmetric_iff.mpr ⟨0, P, Q, hQprob, hEll⟩

/-- The dispersion matrix $\Sigma$ of a zero-mean elliptical distribution is positive
semidefinite. -/
theorem IsEllipticalZeroMean.posSemidef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsEllipticalZeroMean S κ μ) :
    S.PosSemidef := by
  rcases hμ with ⟨P, -, -, -, hPP, -, -, -⟩
  rw [← hPP]
  simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose P

/-! ### 2. Coordinate Integrability and Orthogonal Isometries on `EuclideanSpace ℝ (Fin n)` -/

/-- The Hölder triple $(4, 4, 2)$ in `ℝ≥0∞`. -/
private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have h : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
      (Or.inl (by norm_num)), ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
      one_mul]
  exact h

/-- Continuity of the $i$-th coordinate projection on `EuclideanSpace ℝ (Fin n)`. -/
private lemma continuous_coord {n : ℕ} (i : Fin n) :
    Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) :=
  PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i

/-- Coordinate projection `z ↦ z i` is in $L^4$ whenever the identity map is in $L^4$. -/
private lemma memLp_coord_four {n : ℕ} {Q : Measure (EuclideanSpace ℝ (Fin n))}
    (hQ4 : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z) 4 Q) (i : Fin n) :
    MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) 4 Q := by
  refine hQ4.mono (continuous_coord i).aestronglyMeasurable ?_
  filter_upwards with z
  exact PiLp.norm_apply_le z i

/-- Coordinate projection `z ↦ z i` is in $L^2$ under finite measure and $L^4$. -/
private lemma memLp_coord_two {n : ℕ} {Q : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure Q] (hQ4 : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z) 4 Q) (i : Fin n) :
    MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) 2 Q :=
  (memLp_coord_four hQ4 i).mono_exponent (by norm_num)

/-- Pairwise product `z ↦ z i * z j` is in $L^2$ under $L^4$. -/
private lemma memLp_coord_mul_two {n : ℕ} {Q : Measure (EuclideanSpace ℝ (Fin n))}
    (hQ4 : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z) 4 Q) (i j : Fin n) :
    MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z i * z j) 2 Q := by
  have _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  exact (memLp_coord_four hQ4 i).fun_mul (memLp_coord_four hQ4 j)

/-- Pairwise product `z ↦ z i * z j` is integrable under finite measure and $L^4$. -/
private lemma integrable_coord_mul {n : ℕ} {Q : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure Q] (hQ4 : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z) 4 Q) (i j : Fin n) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ z i * z j) Q :=
  (memLp_coord_two hQ4 i).integrable_mul (memLp_coord_two hQ4 j)

/-- Fourfold product `z ↦ z i * z j * z k * z l` is integrable under $L^4$. -/
private lemma integrable_coord_four {n : ℕ} {Q : Measure (EuclideanSpace ℝ (Fin n))}
    (hQ4 : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z) 4 Q) (i j k l : Fin n) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ z i * z j * z k * z l) Q := by
  have h : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i * z j) * (z k * z l)) Q :=
    (memLp_coord_mul_two hQ4 i j).integrable_mul (memLp_coord_mul_two hQ4 k l)
  convert h using 1
  ext z
  ring

/-- Linear isometry flipping the sign of coordinate `m` on `EuclideanSpace ℝ (Fin n)`. -/
private def coordFlip {n : ℕ} (m : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.mk
    { toFun := fun z ↦ WithLp.toLp 2 (fun a ↦ if a = m then -z a else z a)
      invFun := fun z ↦ WithLp.toLp 2 (fun a ↦ if a = m then -z a else z a)
      left_inv := fun z ↦ by
        ext a
        dsimp
        split_ifs <;> simp
      right_inv := fun z ↦ by
        ext a
        dsimp
        split_ifs <;> simp
      map_add' := fun x y ↦ by
        ext a
        dsimp
        split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext a
        dsimp
        split_ifs <;> ring }
    (fun z ↦ by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp
      split_ifs <;> simp)

private lemma coordFlip_apply {n : ℕ} (m : Fin n) (z : EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    coordFlip m z a = if a = m then -z a else z a :=
  rfl

/-- Orthogonal reflection / $45^\circ$ planar rotation on coordinates `(i, j)` ($i \ne j$):
`(z_i, z_j) ↦ ((z_i + z_j)/√2, (z_i - z_j)/√2)`, fixing all other coordinates. -/
private def coordRot45 {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  let s : ℝ := (Real.sqrt 2)⁻¹
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦
    WithLp.toLp 2 fun a ↦
      if a = i then s * (z i + z j)
      else if a = j then s * (z i - z j)
      else z a
  have hs2 : s * s = 1 / 2 := by
    dsimp [s]
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]
  have hf_inv : ∀ z, f (f z) = z := fun z ↦ by
    ext a
    dsimp [f]
    by_cases hai : a = i
    · subst hai
      simp only [ite_true, hij.symm, ite_false]
      have hcalc : s * (s * (z a + z j) + s * (z a - z j)) = 2 * (s * s) * z a := by ring
      rw [hcalc, hs2]
      ring
    · by_cases haj : a = j
      · subst haj
        simp only [hai, ite_false, ite_true]
        have hcalc : s * (s * (z i + z a) - s * (z i - z a)) = 2 * (s * s) * z a := by ring
        rw [hcalc, hs2]
        ring
      · simp [hai, haj]
  LinearIsometryEquiv.mk
    { toFun := f
      invFun := f
      left_inv := hf_inv
      right_inv := hf_inv
      map_add' := fun x y ↦ by
        ext a
        dsimp [f]
        split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext a
        dsimp [f]
        split_ifs <;> ring }
    (fun z ↦ by
      change ‖f z‖ = ‖z‖
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      have hpair :
          ‖f z i‖ ^ 2 + ‖f z j‖ ^ 2 = ‖z i‖ ^ 2 + ‖z j‖ ^ 2 := by
        dsimp [f]
        simp only [ite_true, hij.symm, ite_false, sq_abs]
        have hcalc :
            (s * (z i + z j)) ^ 2 + (s * (z i - z j)) ^ 2 =
              2 * (s * s) * (z i ^ 2 + z j ^ 2) := by ring
        rw [hcalc, hs2]
        ring
      have hsplit (g : Fin n → ℝ) :
          ∑ a : Fin n, g a =
            g i + g j + ∑ a ∈ (Finset.univ.erase i).erase j, g a := by
        have hmem_j : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ g (Finset.mem_univ i),
          ← Finset.add_sum_erase _ g hmem_j, add_assoc]
      rw [hsplit (fun a ↦ ‖f z a‖ ^ 2), hsplit (fun a ↦ ‖z a‖ ^ 2), hpair]
      congr 1
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha
      dsimp [f]
      simp [ha.1, ha.2])

private lemma coordRot45_apply_left {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (z : EuclideanSpace ℝ (Fin n)) :
    coordRot45 hij z i = (Real.sqrt 2)⁻¹ * (z i + z j) := by
  simp [coordRot45]

/-! ### 3. Spherical Moment Tensor Identities -/

/-- First moment of every coordinate of a spherically symmetric distribution vanishes. -/
theorem integral_coord_eq_zero_of_isSphericallySymmetric {n : ℕ}
    {Q : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))}
    (hQ : ProbabilityTheory.IsSphericallySymmetric Q) (i : Fin n) :
    ∫ z, z i ∂Q = 0 := by
  have hmap : Q.map (coordFlip i) = Q := hQ.map_eq (coordFlip i)
  have heq : ∫ z, z i ∂Q = -(∫ z, z i ∂Q) := by
    calc ∫ z, z i ∂Q
      _ = ∫ z, z i ∂(Q.map (coordFlip i)) := by rw [hmap]
      _ = ∫ z, coordFlip i z i ∂Q :=
        integral_map (coordFlip i).continuous.measurable.aemeasurable
          (continuous_coord i).aestronglyMeasurable
      _ = ∫ z, -z i ∂Q := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        simp [coordFlip_apply]
      _ = -(∫ z, z i ∂Q) := integral_neg _
  linarith

/-- Second-moment tensor of a standardized spherically symmetric distribution is the identity. -/
theorem integral_coord_mul_of_isSphericallySymmetric {n : ℕ}
    {Q : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))}
    (hQ : ProbabilityTheory.IsSphericallySymmetric Q)
    (h2 : ∀ i : Fin n, ∫ z, (z i) ^ 2 ∂Q = 1) (i j : Fin n) :
    ∫ z, z i * z j ∂Q = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simpa [sq] using h2 i
  · simp only [hij, ↓reduceIte]
    have hmap : Q.map (coordFlip i) = Q := hQ.map_eq (coordFlip i)
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ z i * z j) :=
      (continuous_coord i).mul (continuous_coord j)
    have heq : ∫ z, z i * z j ∂Q = -(∫ z, z i * z j ∂Q) := by
      calc ∫ z, z i * z j ∂Q
        _ = ∫ z, z i * z j ∂(Q.map (coordFlip i)) := by rw [hmap]
        _ = ∫ z, coordFlip i z i * coordFlip i z j ∂Q :=
          integral_map (coordFlip i).continuous.measurable.aemeasurable hcont.aestronglyMeasurable
        _ = ∫ z, -(z i * z j) ∂Q := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
          simp [coordFlip_apply, Ne.symm hij]
        _ = -(∫ z, z i * z j ∂Q) := integral_neg _
    linarith

/-- If an index `m` occurs an odd number of times in `(i, j, k, l)`, then the spherical fourth
moment `∫ z, z i * z j * z k * z l ∂Q` vanishes by sign-flip invariance in coordinate `m`. -/
private lemma integral_coord_four_eq_zero_of_odd_count {n : ℕ}
    {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : IsSphericallySymmetric Q)
    (i j k l m : Fin n)
    (hodd :
      ((if i = m then (1 : ℕ) else 0) + (if j = m then 1 else 0) +
        (if k = m then 1 else 0) + (if l = m then 1 else 0)) % 2 = 1) :
    ∫ z, z i * z j * z k * z l ∂Q = 0 := by
  have hmap : Q.map (coordFlip m) = Q := hQ.map_eq (coordFlip m)
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ z i * z j * z k * z l) :=
    (((continuous_coord i).mul (continuous_coord j)).mul (continuous_coord k)).mul
      (continuous_coord l)
  have hflip :
      ∀ z : EuclideanSpace ℝ (Fin n),
        coordFlip m z i * coordFlip m z j * coordFlip m z k * coordFlip m z l =
          -(z i * z j * z k * z l) := by
    intro z
    simp only [coordFlip_apply]
    by_cases hi : i = m <;> by_cases hj : j = m <;> by_cases hk : k = m <;> by_cases hl : l = m <;>
      simp only [hi, hj, hk, hl, ↓reduceIte] at hodd ⊢ <;>
      first | omega | ring
  have heq : ∫ z, z i * z j * z k * z l ∂Q = -(∫ z, z i * z j * z k * z l ∂Q) := by
    calc ∫ z, z i * z j * z k * z l ∂Q
      _ = ∫ z, z i * z j * z k * z l ∂(Q.map (coordFlip m)) := by rw [hmap]
      _ = ∫ z, coordFlip m z i * coordFlip m z j * coordFlip m z k * coordFlip m z l ∂Q :=
        integral_map (coordFlip m).continuous.measurable.aemeasurable hcont.aestronglyMeasurable
      _ = ∫ z, -(z i * z j * z k * z l) ∂Q :=
        integral_congr_ae (Filter.Eventually.of_forall hflip)
      _ = -(∫ z, z i * z j * z k * z l ∂Q) := integral_neg _
  linarith

/-- Cross fourth moment `∫ z, (z i)^2 * (z j)^2 ∂Q = 1 + κ` for distinct coordinates `i ≠ j`,
derived from $45^\circ$ rotational invariance. -/
private lemma integral_sq_mul_sq_of_ne {n : ℕ} {Q : Measure (EuclideanSpace ℝ (Fin n))}
    (hQ : IsSphericallySymmetric Q) (hQ4 : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z) 4 Q)
    {κ : ℝ} (h4 : ∀ i : Fin n, ∫ z, (z i) ^ 4 ∂Q = 3 * (1 + κ)) {i j : Fin n} (hij : i ≠ j) :
    ∫ z, (z i) ^ 2 * (z j) ^ 2 ∂Q = 1 + κ := by
  have hmap : Q.map (coordRot45 hij) = Q := hQ.map_eq (coordRot45 hij)
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i) ^ 4) :=
    (continuous_coord i).pow 4
  have hodd1 : ∫ z, z i ^ 3 * z j ∂Q = 0 := by
    have h := integral_coord_four_eq_zero_of_odd_count hQ i i i j j (by simp [hij])
    convert h using 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    ring
  have hodd2 : ∫ z, z i * z j ^ 3 ∂Q = 0 := by
    have h := integral_coord_four_eq_zero_of_odd_count hQ i j j j i (by simp [hij.symm])
    convert h using 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    ring
  have hi4 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i) ^ 4) Q := by
    have h := integrable_coord_four hQ4 i i i i
    convert h using 1; ext z; ring
  have hj4 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (z j) ^ 4) Q := by
    have h := integrable_coord_four hQ4 j j j j
    convert h using 1; ext z; ring
  have h31 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i) ^ 3 * z j) Q := by
    have h := integrable_coord_four hQ4 i i i j
    convert h using 1; ext z; ring
  have h13 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ z i * (z j) ^ 3) Q := by
    have h := integrable_coord_four hQ4 i j j j
    convert h using 1; ext z; ring
  have h22 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i) ^ 2 * (z j) ^ 2) Q := by
    have h := integrable_coord_four hQ4 i i j j
    convert h using 1; ext z; ring
  have hs4 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 4 = 1 / 4 := by
    have h2 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]
    calc ((Real.sqrt 2)⁻¹ : ℝ) ^ 4 = (((Real.sqrt 2)⁻¹ : ℝ) ^ 2) ^ 2 := by ring
      _ = (1 / 2 : ℝ) ^ 2 := by rw [h2]
      _ = 1 / 4 := by norm_num
  have hI1 :
      Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i) ^ 4 + 4 * (z i ^ 3 * z j)) Q :=
    hi4.fun_add (h31.const_mul 4)
  have hI2 :
      Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
        (z i) ^ 4 + 4 * (z i ^ 3 * z j) + 6 * ((z i) ^ 2 * (z j) ^ 2)) Q :=
    hI1.fun_add (h22.const_mul 6)
  have hI3 :
      Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
        (z i) ^ 4 + 4 * (z i ^ 3 * z j) + 6 * ((z i) ^ 2 * (z j) ^ 2) +
          4 * (z i * z j ^ 3)) Q :=
    hI2.fun_add (h13.const_mul 4)
  have hrot :
      ∫ z, (z i) ^ 4 ∂Q =
        (1 / 4 : ℝ) *
          ((∫ z, (z i) ^ 4 ∂Q) + 4 * (∫ z, z i ^ 3 * z j ∂Q) +
            6 * (∫ z, (z i) ^ 2 * (z j) ^ 2 ∂Q) + 4 * (∫ z, z i * z j ^ 3 ∂Q) +
            (∫ z, (z j) ^ 4 ∂Q)) := by
    calc ∫ z, (z i) ^ 4 ∂Q
      _ = ∫ z, (z i) ^ 4 ∂(Q.map (coordRot45 hij)) := by rw [hmap]
      _ = ∫ z, (coordRot45 hij z i) ^ 4 ∂Q :=
        integral_map (coordRot45 hij).continuous.measurable.aemeasurable hcont.aestronglyMeasurable
      _ = ∫ z, (1 / 4 : ℝ) *
            ((z i) ^ 4 + 4 * (z i ^ 3 * z j) + 6 * ((z i) ^ 2 * (z j) ^ 2) +
              4 * (z i * z j ^ 3) + (z j) ^ 4) ∂Q := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [coordRot45_apply_left, mul_pow, hs4]
        ring
      _ = (1 / 4 : ℝ) * ∫ z,
            ((z i) ^ 4 + 4 * (z i ^ 3 * z j) + 6 * ((z i) ^ 2 * (z j) ^ 2) +
              4 * (z i * z j ^ 3) + (z j) ^ 4) ∂Q :=
        integral_const_mul _ _
      _ = _ := by
        congr 1
        rw [integral_add hI3 hj4, integral_add hI2 (h13.const_mul 4),
          integral_add hI1 (h22.const_mul 6), integral_add hi4 (h31.const_mul 4),
          integral_const_mul, integral_const_mul, integral_const_mul]
  rw [h4 i, h4 j, hodd1, hodd2] at hrot
  linarith

/-- Fourth-moment tensor of a standardized spherically symmetric distribution with excess kurtosis
parameter $\kappa$:
$$\mathbb{E}_Q[Z_i Z_j Z_k Z_l] = (1 + \kappa)(\delta_{ij}\delta_{kl} + \delta_{ik}\delta_{jl} +
\delta_{il}\delta_{jk}).$$ -/
theorem integral_coord_four_of_isSphericallySymmetric {n : ℕ}
    {Q : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))}
    (hQ : ProbabilityTheory.IsSphericallySymmetric Q)
    (hQ4 : MeasureTheory.MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z) 4 Q)
    {κ : ℝ} (h4 : ∀ i : Fin n, ∫ z, (z i) ^ 4 ∂Q = 3 * (1 + κ)) (i j k l : Fin n) :
    ∫ z, z i * z j * z k * z l ∂Q =
      (1 + κ) *
        ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
          (if i = k then 1 else 0) * (if j = l then 1 else 0) +
          (if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
  by_cases hij : i = j
  · subst hij
    by_cases hkl : k = l
    · subst hkl
      by_cases hik : i = k
      · subst hik
        have hpow : ∫ z, z i * z i * z i * z i ∂Q = ∫ z, (z i) ^ 4 ∂Q :=
          integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
        rw [hpow, h4 i]
        simp
        ring
      · have hsq : ∫ z, z i * z i * z k * z k ∂Q = ∫ z, (z i) ^ 2 * (z k) ^ 2 ∂Q :=
          integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
        rw [hsq, integral_sq_mul_sq_of_ne hQ hQ4 h4 hik]
        simp [hik]
    · by_cases hik : i = k
      · subst hik
        have h0 := integral_coord_four_eq_zero_of_odd_count hQ i i i l l (by simp [hkl])
        rw [h0]
        simp [hkl]
      · have h0 := integral_coord_four_eq_zero_of_odd_count hQ i i k l k
          (by simp [hik, Ne.symm hkl])
        rw [h0]
        simp [hkl, hik]
  · by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl
        have hsq : ∫ z, z i * z j * z i * z j ∂Q = ∫ z, (z i) ^ 2 * (z j) ^ 2 ∂Q :=
          integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
        rw [hsq, integral_sq_mul_sq_of_ne hQ hQ4 h4 hij]
        simp [hij]
      · have h0 := integral_coord_four_eq_zero_of_odd_count hQ i j i l j
          (by simp [hij, Ne.symm hjl])
        rw [h0]
        simp [hij, Ne.symm hij, hjl]
    · by_cases hil : i = l
      · subst hil
        by_cases hjk : j = k
        · subst hjk
          have hsq : ∫ z, z i * z j * z j * z i ∂Q = ∫ z, (z i) ^ 2 * (z j) ^ 2 ∂Q :=
            integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
          rw [hsq, integral_sq_mul_sq_of_ne hQ hQ4 h4 hij]
          simp [hij]
        · have h0 := integral_coord_four_eq_zero_of_odd_count hQ i j k i j
            (by simp [hij, Ne.symm hjk])
          rw [h0]
          simp [hij, hik, hjk]
      · have h0 := integral_coord_four_eq_zero_of_odd_count hQ i j k l i
          (by simp [Ne.symm hij, Ne.symm hik, Ne.symm hil])
        rw [h0]
        simp [hij, hik, hil]

/-- Kurtosis lower bound for any standardized spherical distribution in positive dimension:
$1 / 3 \le 1 + \kappa$ (since $\mathbb{E}_Q[(Z_i^2 - 1)^2] = 3(1 + \kappa) - 1 \ge 0$). -/
theorem one_add_kurtosis_ge_third_of_isSphericallySymmetric {n : ℕ} [Nonempty (Fin n)]
    {Q : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))}
    [MeasureTheory.IsProbabilityMeasure Q]
    (hQ4 : MeasureTheory.MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z) 4 Q)
    {κ : ℝ} (h2 : ∀ i : Fin n, ∫ z, (z i) ^ 2 ∂Q = 1)
    (h4 : ∀ i : Fin n, ∫ z, (z i) ^ 4 ∂Q = 3 * (1 + κ)) :
    (1 / 3 : ℝ) ≤ 1 + κ := by
  let i₀ : Fin n := Classical.arbitrary (Fin n)
  have hi4 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i₀) ^ 4) Q := by
    have h := integrable_coord_four hQ4 i₀ i₀ i₀ i₀
    convert h using 1; ext z; ring
  have hi2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i₀) ^ 2) Q := by
    have h := integrable_coord_mul hQ4 i₀ i₀
    convert h using 1; ext z; ring
  have hsub :
      Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i₀) ^ 4 - 2 * (z i₀) ^ 2) Q :=
    hi4.sub (hi2.const_mul 2)
  have hnn : 0 ≤ ∫ z, ((z i₀) ^ 2 - 1) ^ 2 ∂Q :=
    integral_nonneg fun z ↦ sq_nonneg _
  have hexp :
      ∫ z, ((z i₀) ^ 2 - 1) ^ 2 ∂Q =
        (∫ z, (z i₀) ^ 4 ∂Q) - 2 * (∫ z, (z i₀) ^ 2 ∂Q) + 1 := by
    have hcongr :
        ∫ z, ((z i₀) ^ 2 - 1) ^ 2 ∂Q =
          ∫ z, ((z i₀) ^ 4 - 2 * (z i₀) ^ 2 + 1) ∂Q :=
      integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
    rw [hcongr, integral_add hsub (integrable_const 1), integral_sub hi4 (hi2.const_mul 2),
      integral_const_mul, integral_const]
    simp
  rw [hexp, h4 i₀, h2 i₀] at hnn
  linarith

/-! ### 4. Elliptical Moments and the Browne–Shapiro (1986) Covariance Matrix -/

/-- The Browne–Shapiro (1986) $n^2 \times n^2$ asymptotic covariance matrix
$(1 + \kappa)(I_{n^2} + K_n)(\Sigma \otimes \Sigma) +
\kappa\,\mathrm{vec}(\Sigma)\mathrm{vec}(\Sigma)'$ of $\mathrm{vec}(X X')$ (and of
$\sqrt{T}\,\mathrm{vec}(\hat{\Sigma} - \Sigma)$) under $X \sim E(0, \Sigma, \kappa)$. -/
def ellipticalSampleCovAvar {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  (1 + κ) • ((1 + commMatrix n) * (S ⊗ₖ S)) + κ • Matrix.vecMulVec S.vec S.vec

theorem ellipticalSampleCovAvar_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    ellipticalSampleCovAvar S κ =
      (1 + κ) • ((1 + commMatrix n) * (S ⊗ₖ S)) + κ • Matrix.vecMulVec S.vec S.vec := by
  rfl

/-- Explicit entry formula for `ellipticalSampleCovAvar S κ` at `((j, i), (l, k))`, matching
Mathlib's column-major `Matrix.vec` ordering where `M.vec (j, i) = M i j`. -/
@[simp, grind =]
theorem ellipticalSampleCovAvar_apply {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ)
    (j i l k : Fin n) :
    ellipticalSampleCovAvar S κ (j, i) (l, k) =
      (1 + κ) * (S i k * S j l + S i l * S j k) + κ * (S i j * S k l) := by
  rw [ellipticalSampleCovAvar_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.add_mul, Matrix.one_mul,
    Matrix.add_apply, commMatrix_def, Matrix.kroneckerComm_mul]
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, id_eq, Matrix.vec]
  ring

/-- Every zero-mean elliptical distribution $E(0, \Sigma, \kappa)$ has finite fourth moments. -/
theorem IsEllipticalZeroMean.memLp_four {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsEllipticalZeroMean S κ μ) :
    MeasureTheory.MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x) 4 μ := by
  rcases hμ with ⟨P, Q, hQprob, hEll, -, hQ4, -, -⟩
  rw [isEllipticalWith_iff] at hEll
  rw [hEll.2]
  have hcomp :
      MemLp ((fun x : EuclideanSpace ℝ (Fin n) ↦ x) ∘ ellipticalTransform 0 P) 4 Q := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      P.toEuclideanLin.toContinuousLinearMap
    have hL :
        ((fun x : EuclideanSpace ℝ (Fin n) ↦ x) ∘ ellipticalTransform 0 P) = fun z ↦ L z := by
      ext z
      simp [L, ellipticalTransform_apply]
    rw [hL]
    exact L.comp_memLp' hQ4
  exact (memLp_map_measure_iff (measurable_id.aestronglyMeasurable)
    (measurable_ellipticalTransform 0 P).aemeasurable).mpr hcomp

/-- Every zero-mean elliptical distribution $E(0, \Sigma, \kappa)$ has finite second moments. -/
theorem IsEllipticalZeroMean.memLp_two {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsEllipticalZeroMean S κ μ) :
    MeasureTheory.MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x) 2 μ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact hμ.memLp_four.mono_exponent (by norm_num)

/-- Every zero-mean elliptical distribution $E(0, \Sigma, \kappa)$ is integrable. -/
theorem IsEllipticalZeroMean.integrable {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsEllipticalZeroMean S κ μ) :
    MeasureTheory.Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x) μ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact memLp_one_iff_integrable.mp (hμ.memLp_four.mono_exponent (by norm_num))

/-- The mean of a zero-mean elliptical distribution vanishes: $\mathbb{E}[X] = 0$. -/
theorem IsEllipticalZeroMean.integral_eq_zero {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsEllipticalZeroMean S κ μ) :
    ∫ x, x ∂μ = 0 := by
  rcases hμ with ⟨P, Q, hQprob, hEll, -, hQ4, -, -⟩
  rw [isEllipticalWith_iff] at hEll
  have hid :
      AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x)
        (Q.map (ellipticalTransform 0 P)) :=
    continuous_id.aestronglyMeasurable
  rw [hEll.2, integral_map (measurable_ellipticalTransform 0 P).aemeasurable hid]
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    P.toEuclideanLin.toContinuousLinearMap
  have hEq : (fun z ↦ ellipticalTransform 0 P z) = fun z ↦ L z := by
    ext z
    simp [L, ellipticalTransform_apply]
  rw [hEq, L.integral_comp_comm (memLp_one_iff_integrable.mp (hQ4.mono_exponent (by norm_num)))]
  have hQ0 : ∫ z, z ∂Q = 0 := by
    ext i
    let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hproj : (∫ z, z ∂Q) i = proj (∫ z, z ∂Q) := rfl
    rw [hproj,
      ← proj.integral_comp_comm (memLp_one_iff_integrable.mp (hQ4.mono_exponent (by norm_num)))]
    simpa [proj] using integral_coord_eq_zero_of_isSphericallySymmetric hEll.1 i
  rw [hQ0, map_zero]

/-- Coordinatewise action of `P.toEuclideanLin` on `EuclideanSpace ℝ (Fin n)`. -/
private lemma toEuclideanLin_coord {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    P.toEuclideanLin z i = ∑ a : Fin n, P i a * z a := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Finite sums of integrable real-valued functions are integrable. -/
private lemma integrable_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).fun_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Bochner integral commutes with finite sums of integrable real-valued functions. -/
private lemma integral_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    have hsub : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hsum, integral_add (hf a (Finset.mem_insert_self a s)) (integrable_finset_sum_local hsub),
      ih hsub, Finset.sum_insert ha]

/-- Coordinatewise second moments of $X \sim E(0, \Sigma, \kappa)$ equal $\Sigma_{ij}$. -/
theorem IsEllipticalZeroMean.integral_mul_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsEllipticalZeroMean S κ μ)
    (i j : Fin n) :
    ∫ x, x i * x j ∂μ = S i j := by
  rcases hμ with ⟨P, Q, hQprob, hEll, hPP, hQ4, h2, -⟩
  rw [isEllipticalWith_iff] at hEll
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j) :=
    (continuous_coord i).mul (continuous_coord j)
  rw [hEll.2,
    integral_map (measurable_ellipticalTransform 0 P).aemeasurable hcont.aestronglyMeasurable]
  have hexpand :
      (fun z : EuclideanSpace ℝ (Fin n) ↦
          ellipticalTransform 0 P z i * ellipticalTransform 0 P z j) =
        fun z ↦ ∑ a : Fin n, ∑ b : Fin n, (P i a * P j b) * (z a * z b) := by
    ext z
    simp only [ellipticalTransform_apply, add_zero, toEuclideanLin_coord]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hexpand,
    integral_finset_sum_local fun a _ ↦
      integrable_finset_sum_local fun b _ ↦ (integrable_coord_mul hQ4 a b).const_mul _]
  calc ∑ a : Fin n, ∫ z, (∑ b : Fin n, (P i a * P j b) * (z a * z b)) ∂Q
    _ = ∑ a : Fin n, ∑ b : Fin n, (P i a * P j b) * (∫ z, z a * z b ∂Q) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finset_sum_local fun b _ ↦ (integrable_coord_mul hQ4 a b).const_mul _]
      refine Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _
    _ = ∑ a : Fin n, ∑ b : Fin n, (P i a * P j b) * (if a = b then 1 else 0) := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_coord_mul_of_isSphericallySymmetric hEll.1 h2 a b]
    _ = ∑ a : Fin n, P i a * P j a := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp
    _ = (P * Pᵀ) i j := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    _ = S i j := by rw [hPP]

/-- The covariance matrix of $X \sim E(0, \Sigma, \kappa)$ equals $\Sigma$. -/
theorem IsEllipticalZeroMean.covMatrix_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsEllipticalZeroMean S κ μ) :
    TauCeti.covMatrix μ = S := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have h4 := hμ.memLp_four
  have hmean0 : ∀ i : Fin n, ∫ x, x i ∂μ = 0 := by
    intro i
    let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hproj : proj (∫ x, x ∂μ) = ∫ x, x i ∂μ :=
      (proj.integral_comp_comm hμ.integrable).symm
    rw [← hproj, hμ.integral_eq_zero, map_zero]
  ext i j
  rw [TauCeti.covMatrix_apply, covariance_eq_sub (memLp_coord_two h4 i) (memLp_coord_two h4 j),
    hmean0 i, hmean0 j, mul_zero, sub_zero]
  exact hμ.integral_mul_eq i j

/-- Coordinatewise fourth moments of $X \sim E(0, \Sigma, \kappa)$:
$$\mathbb{E}[X_i X_j X_k X_l] = (1 + \kappa)(\Sigma_{ij}\Sigma_{kl} + \Sigma_{ik}\Sigma_{jl} +
\Sigma_{il}\Sigma_{jk}).$$ -/
theorem IsEllipticalZeroMean.integral_four_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsEllipticalZeroMean S κ μ)
    (i j k l : Fin n) :
    ∫ x, x i * x j * x k * x l ∂μ =
      (1 + κ) * (S i j * S k l + S i k * S j l + S i l * S j k) := by
  rcases hμ with ⟨P, Q, hQprob, hEll, hPP, hQ4, -, h4⟩
  rw [isEllipticalWith_iff] at hEll
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j * x k * x l) :=
    (((continuous_coord i).mul (continuous_coord j)).mul (continuous_coord k)).mul
      (continuous_coord l)
  rw [hEll.2,
    integral_map (measurable_ellipticalTransform 0 P).aemeasurable hcont.aestronglyMeasurable]
  have hexpand :
      (fun z : EuclideanSpace ℝ (Fin n) ↦
          ellipticalTransform 0 P z i * ellipticalTransform 0 P z j *
            ellipticalTransform 0 P z k * ellipticalTransform 0 P z l) =
        fun z ↦
          ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            (P i a * P j b * P k c * P l d) * (z a * z b * z c * z d) := by
    ext z
    simp only [ellipticalTransform_apply, add_zero, toEuclideanLin_coord]
    rw [mul_assoc, mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  rw [hexpand]
  have hI (a b c d : Fin n) :
      Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
        (P i a * P j b * P k c * P l d) * (z a * z b * z c * z d)) Q :=
    (integrable_coord_four hQ4 a b c d).const_mul _
  rw [integral_finset_sum_local fun a _ ↦
    integrable_finset_sum_local fun b _ ↦
      integrable_finset_sum_local fun c _ ↦
        integrable_finset_sum_local fun d _ ↦ hI a b c d]
  have hpull :
      ∑ a : Fin n,
          ∫ z, (∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            (P i a * P j b * P k c * P l d) * (z a * z b * z c * z d)) ∂Q =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (P i a * P j b * P k c * P l d) * (∫ z, z a * z b * z c * z d ∂Q) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finset_sum_local fun b _ ↦
      integrable_finset_sum_local fun c _ ↦ integrable_finset_sum_local fun d _ ↦ hI a b c d]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_finset_sum_local fun c _ ↦ integrable_finset_sum_local fun d _ ↦ hI a b c d]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_finset_sum_local fun d _ ↦ hI a b c d]
    refine Finset.sum_congr rfl fun d _ ↦ integral_const_mul _ _
  rw [hpull]
  have hterm :
      ∀ a b c d : Fin n,
        (P i a * P j b * P k c * P l d) * (∫ z, z a * z b * z c * z d ∂Q) =
          (1 + κ) *
            ((P i a * P j b * P k c * P l d) *
                ((if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0)) +
              (P i a * P j b * P k c * P l d) *
                ((if a = c then 1 else 0) * (if b = d then 1 else 0)) +
              (P i a * P j b * P k c * P l d) *
                ((if a = d then 1 else 0) * (if b = c then 1 else 0))) := by
    intro a b c d
    rw [integral_coord_four_of_isSphericallySymmetric hEll.1 hQ4 h4 a b c d]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  have hPPentry (u v : Fin n) : ∑ a : Fin n, P u a * P v a = S u v := by
    rw [← hPP]
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hS1 :
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (P i a * P j b * P k c * P l d) *
            ((if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0)) =
        S i j * S k l := by
    calc _
      _ = ∑ a : Fin n, ∑ c : Fin n, (P i a * P j a) * (P k c * P l c) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_eq_single c]
          · simp [mul_assoc]
          · intro d _ hdc; simp [Ne.symm hdc]
          · intro hc; exact False.elim (hc (Finset.mem_univ c))
        · intro b _ hba; simp [Ne.symm hba]
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      _ = (∑ a : Fin n, P i a * P j a) * (∑ c : Fin n, P k c * P l c) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      _ = S i j * S k l := by rw [hPPentry, hPPentry]
  have hS2 :
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (P i a * P j b * P k c * P l d) *
            ((if a = c then (1 : ℝ) else 0) * (if b = d then 1 else 0)) =
        S i k * S j l := by
    calc _
      _ = ∑ a : Fin n, ∑ b : Fin n, (P i a * P k a) * (P j b * P l b) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp only [↓reduceIte, mul_one]; ring
          · intro d _ hdb; simp [Ne.symm hdb]
          · intro hb; exact False.elim (hb (Finset.mem_univ b))
        · intro c _ hca; simp [Ne.symm hca]
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      _ = (∑ a : Fin n, P i a * P k a) * (∑ b : Fin n, P j b * P l b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      _ = S i k * S j l := by rw [hPPentry, hPPentry]
  have hS3 :
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (P i a * P j b * P k c * P l d) *
            ((if a = d then (1 : ℝ) else 0) * (if b = c then 1 else 0)) =
        S i l * S j k := by
    calc _
      _ = ∑ a : Fin n, ∑ b : Fin n, (P i a * P l a) * (P j b * P k b) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp only [↓reduceIte, mul_one]; ring
          · intro d _ hda; simp [Ne.symm hda]
          · intro ha; exact False.elim (ha (Finset.mem_univ a))
        · intro c _ hcb; simp [Ne.symm hcb]
        · intro hb; exact False.elim (hb (Finset.mem_univ b))
      _ = (∑ a : Fin n, P i a * P l a) * (∑ b : Fin n, P j b * P k b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      _ = S i l * S j k := by rw [hPPentry, hPPentry]
  rw [hS1, hS2, hS3]

/-- For a square-integrable random vector `X : Ω → EuclideanSpace ℝ ι`, the `(a, b)` entry of
`TauCeti.covMatrix (P.map X)` equals `cov[fun ω ↦ X ω a, fun ω ↦ X ω b; P]`. -/
private lemma covMatrix_map_apply {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) (a b : ι) :
    TauCeti.covMatrix (P.map X) a b = cov[fun ω ↦ X ω a, fun ω ↦ X ω b; P] := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  rw [TauCeti.covMatrix_apply, covariance_map_fun (by fun_prop) (by fun_prop) hXm]

/-- **Browne–Shapiro (1986) covariance identity**: for $X \sim E(0, \Sigma, \kappa)$, the covariance
matrix of the vectorized outer product $\mathrm{vec}(X X')$ equals
$(1 + \kappa)(I_{n^2} + K_n)(\Sigma \otimes \Sigma) +
\kappa\,\mathrm{vec}(\Sigma)\mathrm{vec}(\Sigma)'$. -/
theorem IsEllipticalZeroMean.covMatrix_vec_outer_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    {κ : ℝ} {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsEllipticalZeroMean S κ μ) :
    TauCeti.covMatrix
        (μ.map fun x : EuclideanSpace ℝ (Fin n) ↦
          WithLp.toLp 2 (Matrix.vecMulVec x.ofLp x.ofLp).vec) =
      ellipticalSampleCovAvar S κ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have h4 := hμ.memLp_four
  let Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n × Fin n) :=
    fun x ↦ WithLp.toLp 2 (Matrix.vecMulVec x.ofLp x.ofLp).vec
  have hY_cont : Continuous Y := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin n ↦ ℝ)).comp
      (continuous_pi fun ⟨j, i⟩ ↦ ?_)
    exact (continuous_coord i).mul (continuous_coord j)
  have hY_norm : ∀ x : EuclideanSpace ℝ (Fin n), ‖Y x‖ = ‖x‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hsum :
        ∑ p : Fin n × Fin n, ‖Y x p‖ ^ 2 = (∑ i : Fin n, ‖x i‖ ^ 2) ^ 2 := by
      rw [Fintype.sum_prod_type]
      have hterm :
          ∑ j : Fin n, ∑ i : Fin n, ‖Y x (j, i)‖ ^ 2 =
            ∑ j : Fin n, (‖x j‖ ^ 2 * ∑ i : Fin n, ‖x i‖ ^ 2) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hy : Y x (j, i) = x i * x j := rfl
        rw [hy]
        simp only [Real.norm_eq_abs, sq_abs]
        ring
      rw [hterm, ← Finset.sum_mul, sq]
    rw [hsum, Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hY_memLp : MemLp Y 2 μ := by
    have hnorm2 : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) 2 μ := by
      have hnorm4 : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) 4 μ := h4.norm
      have _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
      simpa [sq] using hnorm4.fun_mul hnorm4
    refine hnorm2.mono' hY_cont.aestronglyMeasurable ?_
    filter_upwards with x
    exact (hY_norm x).le
  ext ⟨j, i⟩ ⟨l, k⟩
  rw [covMatrix_map_apply hY_memLp (j, i) (l, k), ellipticalSampleCovAvar_apply]
  have hcoord1 : (fun x ↦ Y x (j, i)) = fun x ↦ x i * x j := rfl
  have hcoord2 : (fun x ↦ Y x (l, k)) = fun x ↦ x k * x l := rfl
  rw [hcoord1, hcoord2,
    covariance_eq_sub (memLp_coord_mul_two h4 i j) (memLp_coord_mul_two h4 k l)]
  have h4eq :
      ∫ x, ((fun z : EuclideanSpace ℝ (Fin n) ↦ z i * z j) *
          (fun z : EuclideanSpace ℝ (Fin n) ↦ z k * z l)) x ∂μ =
        (1 + κ) * (S i j * S k l + S i k * S j l + S i l * S j k) := by
    have hcongr :
        ∫ x, ((fun z : EuclideanSpace ℝ (Fin n) ↦ z i * z j) *
            (fun z : EuclideanSpace ℝ (Fin n) ↦ z k * z l)) x ∂μ =
          ∫ x, x i * x j * x k * x l ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp only [Pi.mul_apply]; ring)
    rw [hcongr, hμ.integral_four_eq]
  rw [h4eq, hμ.integral_mul_eq i j, hμ.integral_mul_eq k l]
  ring

/-- In positive dimension, any zero-mean elliptical distribution $E(0, \Sigma, \kappa)$ satisfies
$0 < 1 + \kappa$. -/
theorem IsEllipticalZeroMean.one_add_kurtosis_pos {n : ℕ} [Nonempty (Fin n)]
    {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsEllipticalZeroMean S κ μ) :
    0 < 1 + κ := by
  rcases hμ with ⟨-, Q, hQprob, -, -, hQ4, h2, h4⟩
  have hge := one_add_kurtosis_ge_third_of_isSphericallySymmetric hQ4 h2 h4
  linarith

/-- In positive dimension, any zero-mean elliptical distribution $E(0, \Sigma, \kappa)$ satisfies
$0 \le 1 + \kappa$. -/
theorem IsEllipticalZeroMean.one_add_kurtosis_nonneg {n : ℕ} [Nonempty (Fin n)]
    {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsEllipticalZeroMean S κ μ) :
    0 ≤ 1 + κ :=
  hμ.one_add_kurtosis_pos.le

/-! ### 5. Diagonal Scale Invariance and Radial Kurtosis Cancellation -/

/-- Diagonal linear scaling preserves the zero-mean elliptical family and kurtosis parameter
$\kappa$, transforming $\Sigma$ to $D \Sigma D$. -/
theorem IsEllipticalZeroMean.map_diagonal_mul {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsEllipticalZeroMean S κ μ)
    (d : Fin n → ℝ) :
    IsEllipticalZeroMean (Matrix.diagonal d * S * Matrix.diagonal d) κ
      (μ.map (Matrix.diagonal d).toEuclideanLin) := by
  rcases hμ with ⟨P, Q, hQprob, hEll, hPP, hQ4, h2, h4⟩
  rw [isEllipticalWith_iff] at hEll
  refine ⟨Matrix.diagonal d * P, Q, hQprob, ?_, ?_, hQ4, h2, h4⟩
  · rw [isEllipticalWith_iff]
    refine ⟨hEll.1, ?_⟩
    rw [hEll.2,
      Measure.map_map (Matrix.diagonal d).toEuclideanLin.continuous_of_finiteDimensional.measurable
        (measurable_ellipticalTransform 0 P)]
    congr 1
    ext z i
    simp [ellipticalTransform_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_mulVec]
  · rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc P Pᵀ, hPP, ← Matrix.mul_assoc]

/-- Standardizing $X \sim E(0, \Sigma, \kappa)$ by
$D = \mathrm{diag}(\Sigma_{11}^{-1/2}, \dots, \Sigma_{nn}^{-1/2})$ yields an elliptical
distribution $E(0, \mathrm{covToCorr}(\Sigma), \kappa)$ with the same kurtosis parameter
$\kappa$. -/
theorem IsEllipticalZeroMean.map_stdDiag_eq_covToCorr {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    {κ : ℝ} {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsEllipticalZeroMean S κ μ) :
    IsEllipticalZeroMean (Matrix.covToCorr S) κ
      (μ.map (Matrix.diagonal fun i ↦ (Real.sqrt (S i i))⁻¹).toEuclideanLin) := by
  let d : Fin n → ℝ := fun i ↦ (Real.sqrt (S i i))⁻¹
  have hcorr : Matrix.diagonal d * S * Matrix.diagonal d = Matrix.covToCorr S := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.covToCorr_apply, d]
  rw [← hcorr]
  exact hμ.map_diagonal_mul d

/-- Radial kurtosis cancellation: for any positive-definite correlation matrix $C$, pre- and
post-multiplying the Browne–Shapiro covariance matrix `ellipticalSampleCovAvar C κ` by the
correlation Jacobian $P_C$ annihilates the rank-one radial kurtosis term
$\kappa\,\mathrm{vec}(C)\mathrm{vec}(C)'$ and yields $V_C$. -/
theorem corrJacobian_mul_ellipticalSampleCovAvar_mul_transpose {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCorrelationMatrix C) (κ : ℝ) :
    corrJacobian C * ellipticalSampleCovAvar C κ * (corrJacobian C)ᵀ =
      asymptoticCovCorr C κ := by
  have heq : ellipticalSampleCovAvar C κ = ellipticalCovSampleCov C κ := rfl
  rw [heq]
  exact corrJacobian_mul_ellipticalCovSampleCov_mul_transpose hC κ

/-! ### 6. Non-Vacuity Witnesses (Gaussian $\kappa = 0$ and Non-Gaussian $\kappa = 1/4$) -/

/-- The coordinate projection of `stdGaussian (EuclideanSpace ℝ (Fin n))` has standard normal law
`gaussianReal 0 1`. -/
private lemma map_eval_stdGaussian (n : ℕ) (i : Fin n) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) =
      gaussianReal 0 1 := by
  have h1 : stdGaussian (EuclideanSpace ℝ (Fin n)) = multivariateGaussian 0 1 :=
    multivariateGaussian_zero_one.symm
  rw [h1]
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin n)))
    (S := (1 : Matrix (Fin n) (Fin n) ℝ)) Matrix.PosSemidef.one (i := i)
  simpa using hmp.map_eq

/-- Finite sums of $L^p$ functions are in $L^p$. -/
private lemma memLp_finset_sum_local {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun a ↦ ∑ i ∈ s, f i a) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The identity map on `EuclideanSpace ℝ (Fin n)` is in $L^4$ under `stdGaussian`. -/
private lemma memLp_id_four_stdGaussian (n : ℕ) :
    MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z) 4 (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hdecomp :
      (fun z : EuclideanSpace ℝ (Fin n) ↦ z) =
        fun z ↦ ∑ i : Fin n, z i • EuclideanSpace.single i (1 : ℝ) := by
    ext z j
    simp [Pi.single_apply]
  rw [hdecomp]
  refine memLp_finset_sum_local fun i _ ↦ ?_
  have hinner :
      MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ inner ℝ (EuclideanSpace.single i (1 : ℝ)) z) 4
        (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    TauCeti.Probability.memLp_inner_stdGaussian (EuclideanSpace.single i (1 : ℝ)) 4 (by norm_num)
  have hcoord :
      MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) 4
        (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    hinner.ae_eq (Filter.Eventually.of_forall fun z ↦ by simp [EuclideanSpace.inner_single_left])
  exact (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).comp_memLp'
    hcoord

/-- Second coordinate moment of `stdGaussian (EuclideanSpace ℝ (Fin n))` equals $1$. -/
private lemma integral_sq_stdGaussian (n : ℕ) (i : Fin n) :
    ∫ z : EuclideanSpace ℝ (Fin n), (z i) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = 1 := by
  have hmap := map_eval_stdGaussian n i
  have h :
      ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) =
        ∫ z : EuclideanSpace ℝ (Fin n), (z i) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    rw [← hmap]
    exact integral_map (continuous_coord i).measurable.aemeasurable
      (continuous_pow 2).aestronglyMeasurable
  rw [← h, TauCeti.Probability.integral_sq_gaussianReal]
  norm_num

/-- Fourth coordinate moment of `stdGaussian (EuclideanSpace ℝ (Fin n))` equals $3$. -/
private lemma integral_pow_four_stdGaussian (n : ℕ) (i : Fin n) :
    ∫ z : EuclideanSpace ℝ (Fin n), (z i) ^ 4 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = 3 := by
  have hmap := map_eval_stdGaussian n i
  have h :
      ∫ t : ℝ, t ^ 4 ∂(gaussianReal 0 1) =
        ∫ z : EuclideanSpace ℝ (Fin n), (z i) ^ 4 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    rw [← hmap]
    exact integral_map (continuous_coord i).measurable.aemeasurable
      (continuous_pow 4).aestronglyMeasurable
  rw [← h]
  simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1

/-- **Gaussian non-vacuity witness ($\kappa = 0$)**: every centered multivariate Gaussian
distribution $\mathcal{N}(0, \Sigma)$ with $\Sigma \succeq 0$ belongs to $E(0, \Sigma, 0)$. -/
theorem isEllipticalZeroMean_multivariateGaussian {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) :
    IsEllipticalZeroMean S 0 (ProbabilityTheory.multivariateGaussian 0 S) := by
  obtain ⟨P, hPP, hEll⟩ := exists_isEllipticalWith_multivariateGaussian 0 hS
  refine ⟨P, stdGaussian (EuclideanSpace ℝ (Fin n)), inferInstance, hEll, hPP,
    memLp_id_four_stdGaussian n, integral_sq_stdGaussian n, fun i ↦ ?_⟩
  rw [integral_pow_four_stdGaussian n i]
  norm_num

/-- Scaling a spherically symmetric measure by a constant preserves spherical symmetry. -/
private lemma isSphericallySymmetric_map_smul {n : ℕ} {Q : Measure (EuclideanSpace ℝ (Fin n))}
    (hQ : IsSphericallySymmetric Q) (c : ℝ) :
    IsSphericallySymmetric (Q.map fun z : EuclideanSpace ℝ (Fin n) ↦ c • z) := by
  rw [isSphericallySymmetric_iff]
  intro U
  have hmeas_smul : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ c • z) :=
    (continuous_const_smul c).measurable
  rw [Measure.map_map U.continuous.measurable hmeas_smul]
  have hcomm : (U ∘ fun z : EuclideanSpace ℝ (Fin n) ↦ c • z) =
      (fun z ↦ c • z) ∘ U := by
    funext z
    exact map_smul U c z
  rw [hcomm, ← Measure.map_map hmeas_smul U.continuous.measurable, hQ.map_eq U]

/-- **Non-Gaussian elliptical witness ($\kappa = 1/4 > 0$)**: for every positive semidefinite
$\Sigma$, the symmetric two-component Gaussian scale mixture with scales $1/\sqrt{2}$ and
$\sqrt{3/2}$ provides an explicit zero-mean elliptical distribution $E(0, \Sigma, 1/4)$. -/
theorem exists_isEllipticalZeroMean_pos_kurtosis {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) :
    ∃ μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)),
      IsEllipticalZeroMean S (1 / 4) μ := by
  obtain ⟨P, hPP, -⟩ := exists_isEllipticalWith_multivariateGaussian 0 hS
  let Q₀ : Measure (EuclideanSpace ℝ (Fin n)) := stdGaussian (EuclideanSpace ℝ (Fin n))
  let c₁ : ℝ := (Real.sqrt 2)⁻¹
  let c₂ : ℝ := Real.sqrt (3 / 2)
  let Q₁ : Measure (EuclideanSpace ℝ (Fin n)) := Q₀.map fun z ↦ c₁ • z
  let Q₂ : Measure (EuclideanSpace ℝ (Fin n)) := Q₀.map fun z ↦ c₂ • z
  let Q : Measure (EuclideanSpace ℝ (Fin n)) := (1 / 2 : ℝ≥0∞) • Q₁ + (1 / 2 : ℝ≥0∞) • Q₂
  have hQ₁_prob : IsProbabilityMeasure Q₁ :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_const_smul c₁).measurable.aemeasurable).mpr inferInstance
  have hQ₂_prob : IsProbabilityMeasure Q₂ :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_const_smul c₂).measurable.aemeasurable).mpr inferInstance
  have hQ_prob : IsProbabilityMeasure Q := by
    constructor
    simp only [Q, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hQ_sph : IsSphericallySymmetric Q := by
    rw [isSphericallySymmetric_iff]
    intro U
    have hU : Measurable U := U.continuous.measurable
    have h1 : Q₁.map U = Q₁ :=
      (isSphericallySymmetric_map_smul isSphericallySymmetric_stdGaussian c₁).map_eq U
    have h2 : Q₂.map U = Q₂ :=
      (isSphericallySymmetric_map_smul isSphericallySymmetric_stdGaussian c₂).map_eq U
    dsimp only [Q]
    rw [Measure.map_add _ _ hU, Measure.map_smul _ hU.aemeasurable,
      Measure.map_smul _ hU.aemeasurable, h1, h2]
  have hQ₁_mem : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z) 4 Q₁ := by
    refine (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      (continuous_const_smul c₁).measurable.aemeasurable).mpr ?_
    exact (memLp_id_four_stdGaussian n).const_smul c₁
  have hQ₂_mem : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z) 4 Q₂ := by
    refine (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      (continuous_const_smul c₂).measurable.aemeasurable).mpr ?_
    exact (memLp_id_four_stdGaussian n).const_smul c₂
  have hhalf_ne_top : (1 / 2 : ℝ≥0∞) ≠ ∞ := by simp
  have hQ_mem : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z) 4 Q := by
    refine MemLp.add_measure ?_ ?_
    · exact hQ₁_mem.smul_measure hhalf_ne_top
    · exact hQ₂_mem.smul_measure hhalf_ne_top
  have hc₁_sq : c₁ ^ 2 = 1 / 2 := by
    dsimp [c₁]
    rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]
  have hc₂_sq : c₂ ^ 2 = 3 / 2 := by
    dsimp [c₂]
    exact Real.sq_sqrt (by norm_num)
  have hhalf_toReal : ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by
    norm_num
  have hQ_sq : ∀ i : Fin n, ∫ z, (z i) ^ 2 ∂Q = 1 := by
    intro i
    have hI₁ : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i) ^ 2) Q₁ := by
      have h := integrable_coord_mul hQ₁_mem i i
      convert h using 1; ext z; ring
    have hI₂ : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i) ^ 2) Q₂ := by
      have h := integrable_coord_mul hQ₂_mem i i
      convert h using 1; ext z; ring
    have hcont2 : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i) ^ 2) :=
      (continuous_pow 2).comp (continuous_coord i)
    have h1 : ∫ z, (z i) ^ 2 ∂Q₁ = c₁ ^ 2 := by
      dsimp only [Q₁]
      rw [integral_map (continuous_const_smul c₁).measurable.aemeasurable
        hcont2.aestronglyMeasurable]
      have hcongr : ∫ z, ((c₁ • z) i) ^ 2 ∂Q₀ = ∫ z, c₁ ^ 2 * (z i) ^ 2 ∂Q₀ :=
        integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, mul_pow])
      rw [hcongr, integral_const_mul, integral_sq_stdGaussian n i, mul_one]
    have h2 : ∫ z, (z i) ^ 2 ∂Q₂ = c₂ ^ 2 := by
      dsimp only [Q₂]
      rw [integral_map (continuous_const_smul c₂).measurable.aemeasurable
        hcont2.aestronglyMeasurable]
      have hcongr : ∫ z, ((c₂ • z) i) ^ 2 ∂Q₀ = ∫ z, c₂ ^ 2 * (z i) ^ 2 ∂Q₀ :=
        integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, mul_pow])
      rw [hcongr, integral_const_mul, integral_sq_stdGaussian n i, mul_one]
    rw [integral_add_measure (hI₁.smul_measure hhalf_ne_top) (hI₂.smul_measure hhalf_ne_top),
      integral_smul_measure, integral_smul_measure, h1, h2, hc₁_sq, hc₂_sq, hhalf_toReal]
    norm_num
  have hQ_four : ∀ i : Fin n, ∫ z, (z i) ^ 4 ∂Q = 3 * (1 + 1 / 4) := by
    intro i
    have hI₁ : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i) ^ 4) Q₁ := by
      have h := integrable_coord_four hQ₁_mem i i i i
      convert h using 1; ext z; ring
    have hI₂ : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i) ^ 4) Q₂ := by
      have h := integrable_coord_four hQ₂_mem i i i i
      convert h using 1; ext z; ring
    have hcont4 : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i) ^ 4) :=
      (continuous_pow 4).comp (continuous_coord i)
    have h1 : ∫ z, (z i) ^ 4 ∂Q₁ = 3 * c₁ ^ 4 := by
      dsimp only [Q₁]
      rw [integral_map (continuous_const_smul c₁).measurable.aemeasurable
        hcont4.aestronglyMeasurable]
      have hcongr : ∫ z, ((c₁ • z) i) ^ 4 ∂Q₀ = ∫ z, c₁ ^ 4 * (z i) ^ 4 ∂Q₀ :=
        integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, mul_pow])
      rw [hcongr, integral_const_mul, integral_pow_four_stdGaussian n i]
      ring
    have h2 : ∫ z, (z i) ^ 4 ∂Q₂ = 3 * c₂ ^ 4 := by
      dsimp only [Q₂]
      rw [integral_map (continuous_const_smul c₂).measurable.aemeasurable
        hcont4.aestronglyMeasurable]
      have hcongr : ∫ z, ((c₂ • z) i) ^ 4 ∂Q₀ = ∫ z, c₂ ^ 4 * (z i) ^ 4 ∂Q₀ :=
        integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, mul_pow])
      rw [hcongr, integral_const_mul, integral_pow_four_stdGaussian n i]
      ring
    have hc₁_4 : c₁ ^ 4 = 1 / 4 := by
      calc c₁ ^ 4 = (c₁ ^ 2) ^ 2 := by ring
        _ = (1 / 2 : ℝ) ^ 2 := by rw [hc₁_sq]
        _ = 1 / 4 := by norm_num
    have hc₂_4 : c₂ ^ 4 = 9 / 4 := by
      calc c₂ ^ 4 = (c₂ ^ 2) ^ 2 := by ring
        _ = (3 / 2 : ℝ) ^ 2 := by rw [hc₂_sq]
        _ = 9 / 4 := by norm_num
    rw [integral_add_measure (hI₁.smul_measure hhalf_ne_top) (hI₂.smul_measure hhalf_ne_top),
      integral_smul_measure, integral_smul_measure, h1, h2, hc₁_4, hc₂_4, hhalf_toReal]
    norm_num
  refine ⟨Q.map (ellipticalTransform 0 P), P, Q, hQ_prob, ?_, hPP, hQ_mem, hQ_sq, hQ_four⟩
  exact isEllipticalWith_iff.mpr ⟨hQ_sph, rfl⟩

end Papers.arxiv_2606_13864

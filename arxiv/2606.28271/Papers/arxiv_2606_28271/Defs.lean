module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Job Feldbrugge, Christopher
   J. Howls, "Which Saddles Contribute? The South-East Rule for Multidimensional Integrals",
   arXiv:2606.28271 (v2), https://arxiv.org/abs/2606.28271. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Analysis.Asymptotics.GevreyBorel.StokesSmoothing

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PaperLib.Analysis.Asymptotics.SteepestDescent2D

/-!
# Foundational Carriers and Definitions for the Multidimensional South-East Rule

This module develops the foundational complexified Euclidean carriers, oscillatory integrals,
holomorphic critical-point and Hessian terms, steepest descent and ascent manifolds, Borel-plane
branch values, singulants, and South-East quadrant predicates for the multidimensional
Picard--Lefschetz and resurgence analysis of `arXiv:2606.28271v2` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2606.28271».realToComplex`, `Papers.«arxiv-2606.28271».conjSpace`,
  `Papers.«arxiv-2606.28271».realLocus`, `Papers.«arxiv-2606.28271».IsRealOnRealLocus`,
  `Papers.«arxiv-2606.28271».IsSchwarzSymmetric`: real-to-complex isometric embedding
  $\mathbb{R}^d \hookrightarrow \mathbb{C}^d$, coordinatewise complex conjugation on
  $\mathbb{C}^d$, the real locus $\mathbb{R}^d \subset \mathbb{C}^d$, and reality / Schwarz
  reflection symmetry of holomorphic phases.
- `Papers.«arxiv-2606.28271».oscillatoryPrefactor`,
  `Papers.«arxiv-2606.28271».rotatedOscillatoryIntegral`,
  `Papers.«arxiv-2606.28271».oscillatoryIntegral`,
  `Papers.«arxiv-2606.28271».oscillatoryIntegral_eq`,
  `Papers.«arxiv-2606.28271».oscillatoryIntegral_eq_mul_of_tendsto`,
  `Papers.«arxiv-2606.28271».integrable_gaussianRegulatedOscillatoryIntegrand`,
  `Papers.«arxiv-2606.28271».oscillatoryIntegral_dim_one_half_sq`,
  `Papers.«arxiv-2606.28271».euclideanOscillatoryIntegral`,
  `Papers.«arxiv-2606.28271».rotatedOscillatoryIntegral_pi_div_two`: multidimensional oscillatory
  integrals, Gaussian regularization (`main.tex:149`), phase rotation $k \mapsto k e^{i\theta}$,
  and specialization to the Euclidean Laplace integral at $\theta = \pi / 2$.
- `Papers.«arxiv-2606.28271».complexBasisVec`,
  `Papers.«arxiv-2606.28271».IsHolomorphicCriticalPoint`,
  `Papers.«arxiv-2606.28271».complexHessian`,
  `Papers.«arxiv-2606.28271».complexHessian_symm`,
  `Papers.«arxiv-2606.28271».IsNondegenerateHolomorphicSaddle`,
  `Papers.«arxiv-2606.28271».saddleGaussianTerm`,
  `Papers.«arxiv-2606.28271».leadingSaddleApprox`,
  `Papers.«arxiv-2606.28271».rescaledTransseriesCoeff`: holomorphic saddle points, complex Hessian
  matrix and its symmetry, Gaussian saddle contributions, Picard--Lefschetz leading sums, and
  rescaled transseries coefficients.
- `Papers.«arxiv-2606.28271».rotatedActionRe`, `Papers.«arxiv-2606.28271».rotatedActionIm`,
  `Papers.«arxiv-2606.28271».actionRe`, `Papers.«arxiv-2606.28271».actionIm`,
  `Papers.«arxiv-2606.28271».steepestDescentManifold`,
  `Papers.«arxiv-2606.28271».steepestAscentManifold`,
  `Papers.«arxiv-2606.28271».IsRelevantWeight`, `Papers.«arxiv-2606.28271».IsAdjacentStokes`:
  rotated exponent components $h_\theta, H_\theta$, downward-flow Lefschetz thimbles
  $\mathcal{J}_j(\theta)$ and dual thimbles $\mathcal{K}_j(\theta)$, relevance predicates, and
  Stokes adjacency.
- `Papers.«arxiv-2606.28271».borelValue`, `Papers.«arxiv-2606.28271».rotatedBorelValue`,
  `Papers.«arxiv-2606.28271».borelRealDomain`, `Papers.«arxiv-2606.28271».singulant`,
  `Papers.«arxiv-2606.28271».exp_mem_stokesLine_singulant_iff`,
  `Papers.«arxiv-2606.28271».borelEdgeSlope`, `Papers.«arxiv-2606.28271».IsClosedSouthEast`,
  `Papers.«arxiv-2606.28271».IsStrictSouthEast`: Borel branch points $t_j = -i f(z_j)$, real-domain
  Borel image $D$, Dingle singulants $F_{jk}$, bridge to `Asymptotics.stokesLine`, and closed vs.
  strict South-East slope predicates.

## Source correspondence

- Eqs. (1), (17), and (43):
  `oscillatoryPrefactor`, `rotatedOscillatoryIntegral`, `oscillatoryIntegral`,
  `euclideanOscillatoryIntegral`, `rotatedOscillatoryIntegral_pi_div_two`.
- Section II and Eqs. (5), (7), (8): `IsHolomorphicCriticalPoint`, `complexHessian`,
  `IsNondegenerateHolomorphicSaddle`, `saddleGaussianTerm`, `leadingSaddleApprox`,
  `actionRe`, `actionIm`, `steepestDescentManifold`, `steepestAscentManifold`, `IsRelevantWeight`.
- Eqs. (14), (16), and Section III.C: `rescaledTransseriesCoeff`,
  `IsAdjacentStokes`, `borelValue`, `rotatedBorelValue`, `borelRealDomain`, `singulant`,
  `exp_mem_stokesLine_singulant_iff`.
- Algorithm 1: `borelEdgeSlope`, `IsClosedSouthEast`,
  `IsStrictSouthEast`.
-/

public section

namespace Papers.arxiv_2606_28271

open Filter MeasureTheory Set WithLp
open scoped Topology

noncomputable section

/-! ### Real-to-Complex Embedding and Conjugation on `EuclideanSpace` -/

/-- Canonical $\mathbb{R}$-linear isometric embedding $\mathbb{R}^d \hookrightarrow \mathbb{C}^d$
acting coordinatewise via the standard coercion $\mathbb{R} \to \mathbb{C}$. -/
@[expose]
def realToComplex (d : ℕ) : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d) where
  toFun x := toLp 2 fun i ↦ (x i : ℂ)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  norm_map' x := by simp [EuclideanSpace.norm_eq]

/-- Definitional unfolding of `realToComplex`. -/
theorem realToComplex_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    realToComplex d x = toLp 2 fun i ↦ (x i : ℂ) := by rfl

/-- Coordinatewise evaluation of `realToComplex`. -/
@[simp, grind =]
theorem realToComplex_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    realToComplex d x i = (x i : ℂ) := by rfl

/-- The canonical embedding `realToComplex d` is injective. -/
theorem realToComplex_injective (d : ℕ) : Function.Injective (realToComplex d) :=
  (realToComplex d).injective

/-- Coordinatewise complex conjugation on $\mathbb{C}^d$ as an $\mathbb{R}$-linear isometric
equivalence. -/
@[expose]
def conjSpace (d : ℕ) : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d) where
  toFun z := toLp 2 fun i ↦ starRingEnd ℂ (z i)
  invFun z := toLp 2 fun i ↦ starRingEnd ℂ (z i)
  map_add' z w := by ext i; simp
  map_smul' c z := by ext i; simp
  left_inv z := by ext i; simp
  right_inv z := by ext i; simp
  norm_map' z := by simp [EuclideanSpace.norm_eq]

/-- Definitional unfolding of `conjSpace`. -/
theorem conjSpace_def (d : ℕ) (z : EuclideanSpace ℂ (Fin d)) :
    conjSpace d z = toLp 2 fun i ↦ starRingEnd ℂ (z i) := by rfl

/-- Coordinatewise evaluation of `conjSpace`. -/
@[simp, grind =]
theorem conjSpace_apply (d : ℕ) (z : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    conjSpace d z i = starRingEnd ℂ (z i) := by rfl

/-- Coordinatewise complex conjugation `conjSpace d` is self-inverse. -/
@[simp]
theorem conjSpace_symm (d : ℕ) : (conjSpace d).symm = conjSpace d := by rfl

/-- Coordinatewise complex conjugation `conjSpace d` is an involution. -/
@[simp]
theorem conjSpace_conjSpace (d : ℕ) (z : EuclideanSpace ℂ (Fin d)) :
    conjSpace d (conjSpace d z) = z :=
  (conjSpace d).symm_apply_apply z

/-- Coordinatewise complex conjugation fixes every point of `realToComplex d`. -/
@[simp]
theorem conjSpace_realToComplex (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    conjSpace d (realToComplex d x) = realToComplex d x := by
  ext i
  simp

/-- The real integration locus $\mathbb{R}^d \subset \mathbb{C}^d$, defined as the range of
`realToComplex d`. -/
@[expose]
def realLocus (d : ℕ) : Set (EuclideanSpace ℂ (Fin d)) :=
  Set.range (realToComplex d)

/-- Definitional unfolding of `realLocus`. -/
theorem realLocus_def (d : ℕ) : realLocus d = Set.range (realToComplex d) := by rfl

/-- Membership characterization for `realLocus d` as the image of $\mathbb{R}^d$. -/
theorem mem_realLocus_iff {d : ℕ} {z : EuclideanSpace ℂ (Fin d)} :
    z ∈ realLocus d ↔ ∃ x : EuclideanSpace ℝ (Fin d), realToComplex d x = z :=
  Iff.rfl

/-- A complex vector $z \in \mathbb{C}^d$ belongs to `realLocus d` if and only if every coordinate
has vanishing imaginary part. -/
theorem mem_realLocus_iff_im_eq_zero {d : ℕ} {z : EuclideanSpace ℂ (Fin d)} :
    z ∈ realLocus d ↔ ∀ i, (z i).im = 0 := by
  rw [mem_realLocus_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩ i
    simp
  · intro hz
    refine ⟨toLp 2 fun i ↦ (z i).re, ?_⟩
    ext i
    exact Complex.ext rfl (hz i).symm

/-- Fixed-point characterization of `realLocus d` under `conjSpace d`. -/
theorem conjSpace_eq_self_iff_mem_realLocus {d : ℕ} {z : EuclideanSpace ℂ (Fin d)} :
    conjSpace d z = z ↔ z ∈ realLocus d := by
  rw [mem_realLocus_iff_im_eq_zero, PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [conjSpace_apply, Complex.conj_eq_iff_im]

/-- The real locus $\mathbb{R}^d \subset \mathbb{C}^d$ is closed. -/
theorem isClosed_realLocus (d : ℕ) : IsClosed (realLocus d) :=
  (realToComplex d).isometry.isClosedEmbedding.isClosed_range

/-- Predicate stating that a complexified function $f : \mathbb{C}^d \to \mathbb{C}$ takes real
values along the real locus $\mathbb{R}^d$. -/
@[expose]
def IsRealOnRealLocus {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d), (f (realToComplex d x)).im = 0

/-- Definitional unfolding of `IsRealOnRealLocus`. -/
theorem isRealOnRealLocus_def {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) :
    IsRealOnRealLocus f ↔ ∀ x : EuclideanSpace ℝ (Fin d), (f (realToComplex d x)).im = 0 :=
  Iff.rfl

/-- Characterization of `IsRealOnRealLocus` in `simp`-normal form. -/
@[grind =]
theorem isRealOnRealLocus_iff {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ} :
    IsRealOnRealLocus f ↔ ∀ x : EuclideanSpace ℝ (Fin d), (f (realToComplex d x)).im = 0 :=
  Iff.rfl

/-- Schwarz reflection symmetry $f(\overline{z}) = \overline{f(z)}$ on $\mathbb{C}^d$. -/
@[expose]
def IsSchwarzSymmetric {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) : Prop :=
  ∀ z : EuclideanSpace ℂ (Fin d), f (conjSpace d z) = starRingEnd ℂ (f z)

/-- Definitional unfolding of `IsSchwarzSymmetric`. -/
theorem isSchwarzSymmetric_def {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) :
    IsSchwarzSymmetric f ↔
      ∀ z : EuclideanSpace ℂ (Fin d), f (conjSpace d z) = starRingEnd ℂ (f z) :=
  Iff.rfl

/-- Characterization of `IsSchwarzSymmetric` in `grind` form. -/
@[grind =]
theorem isSchwarzSymmetric_iff {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ} :
    IsSchwarzSymmetric f ↔
      ∀ z : EuclideanSpace ℂ (Fin d), f (conjSpace d z) = starRingEnd ℂ (f z) :=
  Iff.rfl

/-- Every Schwarz-symmetric function on $\mathbb{C}^d$ is real-valued on the real locus. -/
theorem IsSchwarzSymmetric.isRealOnRealLocus {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hf : IsSchwarzSymmetric f) : IsRealOnRealLocus f := by
  intro x
  have h := hf (realToComplex d x)
  rw [conjSpace_realToComplex] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-! ### Oscillatory Integrals and Euclidean Rotation -/

/-- Multidimensional oscillatory normalization prefactor $(k / (2 \pi i))^{d / 2}$. -/
@[expose]
def oscillatoryPrefactor (d : ℕ) (k : ℝ) : ℂ :=
  ((k : ℂ) / (2 * Real.pi * Complex.I)) ^ ((d : ℂ) / 2)

/-- Definitional unfolding of `oscillatoryPrefactor`. -/
theorem oscillatoryPrefactor_def (d : ℕ) (k : ℝ) :
    oscillatoryPrefactor d k = ((k : ℂ) / (2 * Real.pi * Complex.I)) ^ ((d : ℂ) / 2) := by rfl

/-- In dimension $d = 0$, the oscillatory prefactor equals $1$. -/
@[simp]
theorem oscillatoryPrefactor_zero_dim (k : ℝ) : oscillatoryPrefactor 0 k = 1 := by
  rw [oscillatoryPrefactor_def]
  simp

/-- Phase-rotated multidimensional oscillatory integral
$(k / (2 \pi i))^{d / 2} \int_{\mathbb{R}^d} \exp(i k e^{i\theta} f(x))\,\mathrm{d}x$
as a Bochner integral (convergent when $\theta \in (0, \pi)$ for coercive bounded-below phases,
and totalized to $0$ by Bochner integration whenever the integrand is non-integrable, e.g. at
$\theta = 0$ for $d \ge 1$). -/
@[expose]
def rotatedOscillatoryIntegral (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (k θ : ℝ) : ℂ :=
  oscillatoryPrefactor d k *
    ∫ x : EuclideanSpace ℝ (Fin d),
      Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * (f x : ℂ))

/-- Definitional unfolding of `rotatedOscillatoryIntegral`. -/
theorem rotatedOscillatoryIntegral_def (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (k θ : ℝ) :
    rotatedOscillatoryIntegral d f k θ =
      oscillatoryPrefactor d k *
        ∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * (f x : ℂ)) := by
  rfl

/-- Unrotated multidimensional oscillatory integral
$(k / (2 \pi i))^{d / 2} \int_{\mathbb{R}^d} \exp(i k f(x))\,\mathrm{d}x$, defined via analytic
Gaussian regularization (`main.tex:149`) as
$\lim_{\varepsilon \to 0^+} (k / (2 \pi i))^{d / 2} \int_{\mathbb{R}^d}
\exp(i k f(x) - \varepsilon \|x\|^2)\,\mathrm{d}x$. -/
@[expose]
def oscillatoryIntegral (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℝ) : ℂ :=
  Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε : ℝ ↦
    oscillatoryPrefactor d k *
      ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (Complex.I * (k : ℂ) * (f x : ℂ) - (ε : ℂ) * (‖x‖ : ℂ) ^ 2)

/-- Definitional unfolding of `oscillatoryIntegral`. -/
theorem oscillatoryIntegral_def (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℝ) :
    oscillatoryIntegral d f k =
      Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε : ℝ ↦
        oscillatoryPrefactor d k *
          ∫ x : EuclideanSpace ℝ (Fin d),
            Complex.exp (Complex.I * (k : ℂ) * (f x : ℂ) - (ε : ℂ) * (‖x‖ : ℂ) ^ 2) := by
  rfl

/-- Explicit Gaussian-damped integral formula for `oscillatoryIntegral` without the rotation
factor. -/
theorem oscillatoryIntegral_eq (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℝ) :
    oscillatoryIntegral d f k =
      Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε : ℝ ↦
        oscillatoryPrefactor d k *
          ∫ x : EuclideanSpace ℝ (Fin d),
            (Real.exp (-ε * ‖x‖ ^ 2) : ℂ) *
              Complex.exp (Complex.I * (k : ℂ) * (f x : ℂ)) := by
  rw [oscillatoryIntegral_def]
  refine congrArg (Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0))) (funext fun ε ↦ ?_)
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- When the Gaussian-regulated oscillatory integral converges to `L` as $\varepsilon \to 0^+$,
`oscillatoryIntegral d f k = oscillatoryPrefactor d k * L`. -/
theorem oscillatoryIntegral_eq_mul_of_tendsto {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {k : ℝ} {L : ℂ}
    (hlim : Filter.Tendsto
      (fun ε : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (Complex.I * (k : ℂ) * (f x : ℂ) - (ε : ℂ) * (‖x‖ : ℂ) ^ 2))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds L)) :
    oscillatoryIntegral d f k = oscillatoryPrefactor d k * L := by
  rw [oscillatoryIntegral_def, (tendsto_const_nhds.mul hlim).limUnder_eq]

/-- For every dimension $d$, a.e.-measurable real phase $f$, wavenumber $k$, and damping parameter
$\varepsilon > 0$, the Gaussian-regulated oscillatory integrand
$x \mapsto \exp(i k f(x) - \varepsilon \|x\|^2)$ is Lebesgue integrable on $\mathbb{R}^d$. -/
theorem integrable_gaussianRegulatedOscillatoryIntegrand {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume) (k : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (Complex.I * (k : ℂ) * (f x : ℂ) - (ε : ℂ) * (‖x‖ : ℂ) ^ 2))
      volume := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he : MeasurePreserving e volume (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpi : Integrable
      (fun y : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-ε * (y i) ^ 2))
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) :=
    Integrable.fintype_prod fun _ : Fin d ↦ integrable_exp_neg_mul_sq hε
  have hgauss : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-ε * ‖x‖ ^ 2)) volume := by
    have hcomp := (he.integrable_comp_emb e.measurableEmbedding).mpr hpi
    refine hcomp.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply, e]
    rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hf_meas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (Complex.I * (k : ℂ) * (f x : ℂ) - (ε : ℂ) * (‖x‖ : ℂ) ^ 2))
      volume := by
    have h1 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ)) volume :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hf
    have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (ε : ℂ) * (‖x‖ : ℂ) ^ 2) := by
      fun_prop
    exact Complex.continuous_exp.comp_aestronglyMeasurable
      ((aestronglyMeasurable_const.mul h1).sub h2.aestronglyMeasurable)
  refine hgauss.mono' hf_meas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr (le_of_eq ?_)
  rw [Complex.sub_re, show (Complex.I * (k : ℂ) * (f x : ℂ)).re = 0 by
    simp [Complex.mul_re], zero_sub, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  ring

/-- Non-collapse Gaussian evaluation of `oscillatoryIntegral`: in dimension $d = 1$, for the
quadratic phase $f(x) = \frac{1}{2} x_0^2$ and any $k > 0$, `oscillatoryIntegral 1 f k = 1`. -/
theorem oscillatoryIntegral_dim_one_half_sq {k : ℝ} (hk : 0 < k) :
    oscillatoryIntegral 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 / 2) k = 1 := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (MeasureTheory.measurePreserving_funUnique volume (Fin 1))
  let g : ℝ → ℂ := fun ε ↦
    oscillatoryPrefactor 1 k *
      (Real.pi / ((ε : ℂ) - Complex.I * (k : ℂ) / 2)) ^ (1 / 2 : ℂ)
  have heq_Ioi : Set.EqOn
      (fun ε : ℝ ↦ oscillatoryPrefactor 1 k *
        ∫ x : EuclideanSpace ℝ (Fin 1),
          Complex.exp (Complex.I * (k : ℂ) * (((x 0) ^ 2 / 2 : ℝ) : ℂ) -
            (ε : ℂ) * (‖x‖ : ℂ) ^ 2))
      g (Set.Ioi (0 : ℝ)) := by
    intro ε (hε : 0 < ε)
    dsimp only [g]
    congr 1
    have hnorm : ∀ x : EuclideanSpace ℝ (Fin 1), (‖x‖ : ℂ) ^ 2 = (x 0 : ℂ) ^ 2 := fun x ↦ by
      have hnr : ‖x‖ ^ 2 = (x 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      exact_mod_cast hnr
    have hint_eq :
        (∫ x : EuclideanSpace ℝ (Fin 1),
          Complex.exp (Complex.I * (k : ℂ) * (((x 0) ^ 2 / 2 : ℝ) : ℂ) -
            (ε : ℂ) * (‖x‖ : ℂ) ^ 2)) =
          ∫ u : ℝ, Complex.exp ((Complex.I * (k : ℂ) / 2 - (ε : ℂ)) * (u : ℂ) ^ 2 +
            0 * (u : ℂ) + 0) := by
      rw [← he.integral_comp' (fun u : ℝ ↦
        Complex.exp ((Complex.I * (k : ℂ) / 2 - (ε : ℂ)) * (u : ℂ) ^ 2 + 0 * (u : ℂ) + 0))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      have hex : e x = x 0 := rfl
      dsimp only
      rw [hex, hnorm x]
      congr 1
      push_cast
      ring
    have hb_re : (Complex.I * (k : ℂ) / 2 - (ε : ℂ)).re < 0 := by
      rw [Complex.sub_re, show (Complex.I * (k : ℂ) / 2).re = 0 by
        simp [Complex.mul_re], zero_sub, Complex.ofReal_re]
      exact neg_lt_zero.mpr hε
    rw [hint_eq, integral_cexp_quadratic hb_re 0 0]
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, Complex.exp_zero, mul_one]
    congr 2
    ring
  have hlim_arg : Tendsto (fun ε : ℝ ↦ (Real.pi : ℂ) / ((ε : ℂ) - Complex.I * (k : ℂ) / 2))
      (nhds (0 : ℝ)) (nhds ((Real.pi : ℂ) / (-(Complex.I * (k : ℂ) / 2)))) := by
    have hden : Tendsto (fun ε : ℝ ↦ (ε : ℂ) - Complex.I * (k : ℂ) / 2)
        (nhds (0 : ℝ)) (nhds ((0 : ℂ) - Complex.I * (k : ℂ) / 2)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto).sub tendsto_const_nhds
    have hden' : Tendsto (fun ε : ℝ ↦ (ε : ℂ) - Complex.I * (k : ℂ) / 2)
        (nhds (0 : ℝ)) (nhds (-(Complex.I * (k : ℂ) / 2))) := by
      simpa using hden
    have hne : -(Complex.I * (k : ℂ) / 2) ≠ 0 := by
      simp [Complex.I_ne_zero, hk.ne']
    exact tendsto_const_nhds.div hden' hne
  have hslit : (Real.pi : ℂ) / (-(Complex.I * (k : ℂ) / 2)) ∈ Complex.slitPlane := by
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    rw [show (Real.pi : ℂ) / (-(Complex.I * (k : ℂ) / 2)) =
      Complex.I * ((2 * Real.pi / k : ℝ) : ℂ) by
      push_cast; field_simp [Complex.I_ne_zero, hk_ne]; rw [Complex.I_sq]]
    exact Complex.mem_slitPlane_iff.mpr (Or.inr (by
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      positivity))
  have hlim_g : Tendsto g (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (oscillatoryPrefactor 1 k *
        ((Real.pi : ℂ) / (-(Complex.I * (k : ℂ) / 2))) ^ (1 / 2 : ℂ))) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_const_nhds.mul ((continuousAt_cpow_const hslit).tendsto.comp hlim_arg))
  have hlim_fn : Tendsto
      (fun ε : ℝ ↦ oscillatoryPrefactor 1 k *
        ∫ x : EuclideanSpace ℝ (Fin 1),
          Complex.exp (Complex.I * (k : ℂ) * (((x 0) ^ 2 / 2 : ℝ) : ℂ) -
            (ε : ℂ) * (‖x‖ : ℂ) ^ 2))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (oscillatoryPrefactor 1 k *
        ((Real.pi : ℂ) / (-(Complex.I * (k : ℂ) / 2))) ^ (1 / 2 : ℂ))) :=
    hlim_g.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hε ↦ (heq_Ioi hε).symm)
  have hval : oscillatoryPrefactor 1 k *
      ((Real.pi : ℂ) / (-(Complex.I * (k : ℂ) / 2))) ^ (1 / 2 : ℂ) = 1 := by
    have hr2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    let ζ : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
    let ζc : ℂ := (1 - Complex.I) / (Real.sqrt 2 : ℂ)
    have hζ_sq : ζ ^ 2 = Complex.I := by
      dsimp only [ζ]; rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt two_pos.le]
      push_cast; linear_combination (1 : ℂ) / 2 * Complex.I_sq
    have hζc_sq : ζc ^ 2 = -Complex.I := by
      dsimp only [ζc]; rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt two_pos.le]
      push_cast; linear_combination (1 : ℂ) / 2 * Complex.I_sq
    have hζ_mul : ζc * ζ = 1 := by
      dsimp only [ζ, ζc]; rw [div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt two_pos.le]
      push_cast; linear_combination -(1 : ℂ) / 2 * Complex.I_sq
    have hk2p_pos : 0 < k / (2 * Real.pi) := div_pos hk Real.two_pi_pos
    have hp2k_pos : 0 < 2 * Real.pi / k := div_pos Real.two_pi_pos hk
    have hpref : oscillatoryPrefactor 1 k = ↑(Real.sqrt (k / (2 * Real.pi))) * ζc := by
      rw [oscillatoryPrefactor_def, Nat.cast_one]
      symm
      apply Asymptotics.eq_cpow_half_of_sq_eq_of_re_pos
      · rw [mul_pow, hζc_sq, ← Complex.ofReal_pow, Real.sq_sqrt hk2p_pos.le]
        push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]; simp
      · have hpos : 0 < Real.sqrt (k / (2 * Real.pi)) / Real.sqrt 2 :=
          div_pos (Real.sqrt_pos.mpr hk2p_pos) hr2
        simpa [ζc, Complex.div_ofReal_re, Complex.re_ofReal_mul] using hpos
    have hsqrt2 : ((Real.pi : ℂ) / (-(Complex.I * (k : ℂ) / 2))) ^ (1 / 2 : ℂ) =
        ↑(Real.sqrt (2 * Real.pi / k)) * ζ := by
      symm
      apply Asymptotics.eq_cpow_half_of_sq_eq_of_re_pos
      · rw [mul_pow, hζ_sq, ← Complex.ofReal_pow, Real.sq_sqrt hp2k_pos.le]
        push_cast; field_simp [hk.ne', Complex.I_ne_zero]; rw [Complex.I_sq]
      · have hpos : 0 < Real.sqrt (2 * Real.pi / k) / Real.sqrt 2 :=
          div_pos (Real.sqrt_pos.mpr hp2k_pos) hr2
        simpa [ζ, Complex.div_ofReal_re, Complex.re_ofReal_mul] using hpos
    have hprod_sqrt : Real.sqrt (k / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / k) = 1 := by
      rw [← Real.sqrt_mul hk2p_pos.le,
        show k / (2 * Real.pi) * (2 * Real.pi / k) = 1 by field_simp [hk.ne', Real.two_pi_pos.ne'],
        Real.sqrt_one]
    rw [hpref, hsqrt2]
    calc ↑(Real.sqrt (k / (2 * Real.pi))) * ζc * (↑(Real.sqrt (2 * Real.pi / k)) * ζ)
        = ↑(Real.sqrt (k / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / k)) * (ζc * ζ) := by
          push_cast; ring
      _ = 1 := by rw [hprod_sqrt, hζ_mul, Complex.ofReal_one, one_mul]
  rw [oscillatoryIntegral_def, hlim_fn.limUnder_eq, hval]

/-- Euclidean Laplace-type integral
$(k / (2 \pi i))^{d / 2} \int_{\mathbb{R}^d} \exp(-k f(x))\,\mathrm{d}x$ obtained after Wick
rotation to $\theta = \pi / 2$. -/
@[expose]
def euclideanOscillatoryIntegral (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℝ) : ℂ :=
  oscillatoryPrefactor d k *
    ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-(k : ℂ) * (f x : ℂ))

/-- Definitional unfolding of `euclideanOscillatoryIntegral`. -/
theorem euclideanOscillatoryIntegral_def (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℝ) :
    euclideanOscillatoryIntegral d f k =
      oscillatoryPrefactor d k *
        ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-(k : ℂ) * (f x : ℂ)) := by rfl

/-- At rotation angle $\theta = \pi / 2$, `rotatedOscillatoryIntegral` coincides with
`euclideanOscillatoryIntegral`. -/
theorem rotatedOscillatoryIntegral_pi_div_two (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℝ) :
    rotatedOscillatoryIntegral d f k (Real.pi / 2) = euclideanOscillatoryIntegral d f k := by
  rw [rotatedOscillatoryIntegral_def, euclideanOscillatoryIntegral_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm]
    simpa [div_mul_eq_mul_div] using Complex.exp_pi_div_two_mul_I
  rw [hexp]
  congr 1
  calc
    Complex.I * (k : ℂ) * Complex.I * (f x : ℂ) =
        (Complex.I * Complex.I) * (k : ℂ) * (f x : ℂ) := by ring
    _ = -(k : ℂ) * (f x : ℂ) := by simp

/-! ### Holomorphic Critical Points, Complex Hessian, and Leading Saddle Terms -/

/-- Standard $i$-th complex coordinate basis vector in $\mathbb{C}^d$. -/
@[expose]
def complexBasisVec (d : ℕ) (i : Fin d) : EuclideanSpace ℂ (Fin d) :=
  EuclideanSpace.single i (1 : ℂ)

/-- Definitional unfolding of `complexBasisVec`. -/
theorem complexBasisVec_def (d : ℕ) (i : Fin d) :
    complexBasisVec d i = EuclideanSpace.single i (1 : ℂ) := by rfl

/-- Coordinatewise evaluation of `complexBasisVec`. -/
@[simp]
theorem complexBasisVec_apply (d : ℕ) (i j : Fin d) :
    complexBasisVec d i j = if j = i then 1 else 0 := by
  rw [complexBasisVec_def]
  simp

/-- A point $z \in \mathbb{C}^d$ is a holomorphic critical point of $f$ if $f$ is complex
differentiable at $z$ with vanishing complex Fréchet derivative. -/
@[expose]
def IsHolomorphicCriticalPoint {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) : Prop :=
  DifferentiableAt ℂ f z ∧ fderiv ℂ f z = 0

/-- Definitional unfolding of `IsHolomorphicCriticalPoint`. -/
theorem isHolomorphicCriticalPoint_def {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    IsHolomorphicCriticalPoint f z ↔ DifferentiableAt ℂ f z ∧ fderiv ℂ f z = 0 :=
  Iff.rfl

/-- Characterization of `IsHolomorphicCriticalPoint` in `simp`-normal form. -/
@[grind =]
theorem isHolomorphicCriticalPoint_iff {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {z : EuclideanSpace ℂ (Fin d)} :
    IsHolomorphicCriticalPoint f z ↔ DifferentiableAt ℂ f z ∧ fderiv ℂ f z = 0 :=
  Iff.rfl

/-- Complex Hessian matrix $\mathcal{H} f(z) \in M_d(\mathbb{C})$ formed from the second complex
Fréchet derivative evaluated on standard complex basis vectors. -/
@[expose]
def complexHessian {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ fderiv ℂ (fderiv ℂ f) z (complexBasisVec d i) (complexBasisVec d j)

/-- Definitional unfolding of `complexHessian`. -/
theorem complexHessian_def {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    complexHessian f z =
      Matrix.of fun i j ↦ fderiv ℂ (fderiv ℂ f) z (complexBasisVec d i) (complexBasisVec d j) := by
  rfl

/-- Matrix-entry evaluation of `complexHessian`. -/
@[simp, grind =]
theorem complexHessian_apply {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) (i j : Fin d) :
    complexHessian f z i j =
      fderiv ℂ (fderiv ℂ f) z (complexBasisVec d i) (complexBasisVec d j) := by rfl

/-- Symmetry of the complex Hessian $\mathcal{H} f(z)_{ij} = \mathcal{H} f(z)_{ji}$ for
$C^2$ holomorphic phases on $\mathbb{C}^d$. -/
theorem complexHessian_symm {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {z : EuclideanSpace ℂ (Fin d)} (hf : ContDiffAt ℂ 2 f z) (i j : Fin d) :
    complexHessian f z i j = complexHessian f z j i := by
  simp only [complexHessian_apply]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (complexBasisVec d i) (complexBasisVec d j)

/-- A point $z \in \mathbb{C}^d$ is a nondegenerate holomorphic saddle of $f$ if it is a
holomorphic critical point with nonzero complex Hessian determinant. -/
@[expose]
def IsNondegenerateHolomorphicSaddle {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) : Prop :=
  IsHolomorphicCriticalPoint f z ∧ (complexHessian f z).det ≠ 0

/-- Definitional unfolding of `IsNondegenerateHolomorphicSaddle`. -/
theorem isNondegenerateHolomorphicSaddle_def {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    IsNondegenerateHolomorphicSaddle f z ↔
      IsHolomorphicCriticalPoint f z ∧ (complexHessian f z).det ≠ 0 :=
  Iff.rfl

/-- Characterization of `IsNondegenerateHolomorphicSaddle` in `grind` form. -/
@[grind =]
theorem isNondegenerateHolomorphicSaddle_iff {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {z : EuclideanSpace ℂ (Fin d)} :
    IsNondegenerateHolomorphicSaddle f z ↔
      IsHolomorphicCriticalPoint f z ∧ (complexHessian f z).det ≠ 0 :=
  Iff.rfl

/-- Leading Gaussian saddle-point term $\exp(i k f(z)) / (\det \mathcal{H} f(z))^{1 / 2}$. -/
@[expose]
def saddleGaussianTerm {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) (k : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * f z) / (complexHessian f z).det ^ (1 / 2 : ℂ)

/-- Definitional unfolding of `saddleGaussianTerm`. -/
theorem saddleGaussianTerm_def {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) (k : ℝ) :
    saddleGaussianTerm f z k =
      Complex.exp (Complex.I * (k : ℂ) * f z) / (complexHessian f z).det ^ (1 / 2 : ℂ) := by rfl

/-- Predicate stating that an integer Picard--Lefschetz intersection weight $w \in \mathbb{Z}$ is
nonzero, marking the corresponding saddle as relevant. -/
@[expose]
def IsRelevantWeight (w : ℤ) : Prop := w ≠ 0

/-- Decidability instance for `IsRelevantWeight` within `Papers.arxiv_2606_28271`. -/
scoped instance instDecidablePredIsRelevantWeight : DecidablePred IsRelevantWeight :=
  fun w ↦ inferInstanceAs (Decidable (w ≠ 0))

/-- Definitional unfolding of `IsRelevantWeight`. -/
theorem isRelevantWeight_def (w : ℤ) : IsRelevantWeight w ↔ w ≠ 0 := Iff.rfl

/-- Characterization of `IsRelevantWeight` in `simp`-normal form. -/
@[simp, grind =]
theorem isRelevantWeight_iff {w : ℤ} : IsRelevantWeight w ↔ w ≠ 0 := Iff.rfl

/-- Leading-order Picard--Lefschetz saddle-point approximation
$\sum_j n_j \exp(i k f(z_j)) / (\det \mathcal{H} f(z_j))^{1 / 2}$. -/
@[expose]
def leadingSaddleApprox {d : ℕ} {I : Type*} [Fintype I] (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : I → EuclideanSpace ℂ (Fin d)) (n : I → ℤ) (k : ℝ) : ℂ :=
  ∑ j : I, (n j : ℂ) * saddleGaussianTerm f (z j) k

/-- Definitional unfolding of `leadingSaddleApprox`. -/
theorem leadingSaddleApprox_def {d : ℕ} {I : Type*} [Fintype I] (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : I → EuclideanSpace ℂ (Fin d)) (n : I → ℤ) (k : ℝ) :
    leadingSaddleApprox f z n k = ∑ j : I, (n j : ℂ) * saddleGaussianTerm f (z j) k := by rfl

/-- Irrelevant saddles ($n_j = 0$) drop out of `leadingSaddleApprox`, leaving the sum over indices
with `IsRelevantWeight (n j)`. -/
theorem leadingSaddleApprox_eq_sum_filter_relevant {d : ℕ} {I : Type*} [Fintype I]
    (f : EuclideanSpace ℂ (Fin d) → ℂ) (z : I → EuclideanSpace ℂ (Fin d)) (n : I → ℤ) (k : ℝ) :
    leadingSaddleApprox f z n k =
      ∑ j ∈ Finset.univ.filter (fun j ↦ IsRelevantWeight (n j)),
        (n j : ℂ) * saddleGaussianTerm f (z j) k := by
  rw [leadingSaddleApprox_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · rfl
  · simp only [isRelevantWeight_iff, not_not] at h
    simp [h]

/-- Rescaled transseries coefficient $T_m = U_m / (\det \mathcal{H} f(z))^{1 / 2}$ around a saddle
point $z$. -/
@[expose]
def rescaledTransseriesCoeff {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) (U : ℕ → ℂ) (m : ℕ) : ℂ :=
  U m / (complexHessian f z).det ^ (1 / 2 : ℂ)

/-- Definitional unfolding of `rescaledTransseriesCoeff`. -/
theorem rescaledTransseriesCoeff_def {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) (U : ℕ → ℂ) (m : ℕ) :
    rescaledTransseriesCoeff f z U m = U m / (complexHessian f z).det ^ (1 / 2 : ℂ) := by rfl

/-- When $U_0 = 1$, multiplying the exponential factor $\exp(i k f(z))$ by the $m = 0$ rescaled
transseries coefficient recovers `saddleGaussianTerm`. -/
theorem exp_mul_rescaledTransseriesCoeff_zero {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {z : EuclideanSpace ℂ (Fin d)} {U : ℕ → ℂ} {k : ℝ} (hU : U 0 = 1) :
    Complex.exp (Complex.I * (k : ℂ) * f z) * rescaledTransseriesCoeff f z U 0 =
      saddleGaussianTerm f z k := by
  rw [rescaledTransseriesCoeff_def, hU, saddleGaussianTerm_def, mul_one_div]

/-! ### Rotated Action Components and Steepest Descent / Ascent Manifolds -/

/-- Real part $h_\theta(z) = \mathrm{Re}(i e^{i\theta} f(z))$ of the phase-rotated complex
action. -/
@[expose]
def rotatedActionRe {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) (θ : ℝ)
    (z : EuclideanSpace ℂ (Fin d)) : ℝ :=
  (Complex.I * Complex.exp (Complex.I * (θ : ℂ)) * f z).re

/-- Definitional unfolding of `rotatedActionRe`. -/
theorem rotatedActionRe_def {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) (θ : ℝ)
    (z : EuclideanSpace ℂ (Fin d)) :
    rotatedActionRe f θ z = (Complex.I * Complex.exp (Complex.I * (θ : ℂ)) * f z).re := by rfl

/-- At $\theta = 0$, the real part of the rotated action equals $-\mathrm{Im}(f(z))$. -/
@[simp]
theorem rotatedActionRe_zero {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    rotatedActionRe f 0 z = -(f z).im := by
  rw [rotatedActionRe_def]
  simp

/-- At $\theta = \pi / 2$, the real part of the rotated action equals $-\mathrm{Re}(f(z))$. -/
theorem rotatedActionRe_pi_div_two {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    rotatedActionRe f (Real.pi / 2) z = -(f z).re := by
  rw [rotatedActionRe_def]
  have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm]
    simpa [div_mul_eq_mul_div] using Complex.exp_pi_div_two_mul_I
  rw [hexp]
  simp

/-- Trigonometric expansion of `rotatedActionRe` in terms of $\mathrm{Re}(f(z))$ and
$\mathrm{Im}(f(z))$. -/
theorem rotatedActionRe_eq {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) (θ : ℝ)
    (z : EuclideanSpace ℂ (Fin d)) :
    rotatedActionRe f θ z = -Real.sin θ * (f z).re - Real.cos θ * (f z).im := by
  rw [rotatedActionRe_def, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    Complex.exp_mul_I]
  simp [Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im]

/-- Imaginary part $H_\theta(z) = \mathrm{Im}(i e^{i\theta} f(z))$ of the phase-rotated complex
action. -/
@[expose]
def rotatedActionIm {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) (θ : ℝ)
    (z : EuclideanSpace ℂ (Fin d)) : ℝ :=
  (Complex.I * Complex.exp (Complex.I * (θ : ℂ)) * f z).im

/-- Definitional unfolding of `rotatedActionIm`. -/
theorem rotatedActionIm_def {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) (θ : ℝ)
    (z : EuclideanSpace ℂ (Fin d)) :
    rotatedActionIm f θ z = (Complex.I * Complex.exp (Complex.I * (θ : ℂ)) * f z).im := by rfl

/-- At $\theta = 0$, the imaginary part of the rotated action equals $\mathrm{Re}(f(z))$. -/
@[simp]
theorem rotatedActionIm_zero {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    rotatedActionIm f 0 z = (f z).re := by
  rw [rotatedActionIm_def]
  simp

/-- At $\theta = \pi / 2$, the imaginary part of the rotated action equals $-\mathrm{Im}(f(z))$. -/
theorem rotatedActionIm_pi_div_two {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    rotatedActionIm f (Real.pi / 2) z = -(f z).im := by
  rw [rotatedActionIm_def]
  have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm]
    simpa [div_mul_eq_mul_div] using Complex.exp_pi_div_two_mul_I
  rw [hexp]
  simp

/-- Trigonometric expansion of `rotatedActionIm` in terms of $\mathrm{Re}(f(z))$ and
$\mathrm{Im}(f(z))$. -/
theorem rotatedActionIm_eq {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) (θ : ℝ)
    (z : EuclideanSpace ℂ (Fin d)) :
    rotatedActionIm f θ z = Real.cos θ * (f z).re - Real.sin θ * (f z).im := by
  rw [rotatedActionIm_def, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    Complex.exp_mul_I]
  simp [Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  ring

/-- Unrotated real exponent $h(z) = \mathrm{Re}(i f(z))$, defined as `rotatedActionRe f 0 z`. -/
@[expose]
def actionRe {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) (z : EuclideanSpace ℂ (Fin d)) : ℝ :=
  rotatedActionRe f 0 z

/-- Definitional unfolding of `actionRe`. -/
theorem actionRe_def {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    actionRe f z = rotatedActionRe f 0 z := by rfl

/-- Evaluation of `actionRe` as $-\mathrm{Im}(f(z))$. -/
@[simp]
theorem actionRe_eq_neg_im {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    actionRe f z = -(f z).im := by
  rw [actionRe_def]
  simp

/-- Unrotated imaginary exponent $H(z) = \mathrm{Im}(i f(z))$, defined as
`rotatedActionIm f 0 z`. -/
@[expose]
def actionIm {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) (z : EuclideanSpace ℂ (Fin d)) : ℝ :=
  rotatedActionIm f 0 z

/-- Definitional unfolding of `actionIm`. -/
theorem actionIm_def {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    actionIm f z = rotatedActionIm f 0 z := by rfl

/-- Evaluation of `actionIm` as $\mathrm{Re}(f(z))$. -/
@[simp]
theorem actionIm_eq_re {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    actionIm f z = (f z).re := by
  rw [actionIm_def]
  simp

/-- Steepest descent manifold (Lefschetz thimble) $\mathcal{J}_j(\theta)$ of a saddle $z_j$: the
set of initial points $z_0 \in \mathbb{C}^d$ admitting a downward gradient-flow trajectory of
`rotatedActionRe f θ` on $(-\infty, 0]$ tending to $z_j$ as $\lambda \to -\infty$. -/
@[expose]
def steepestDescentManifold {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) (θ : ℝ)
    (z_j : EuclideanSpace ℂ (Fin d)) : Set (EuclideanSpace ℂ (Fin d)) :=
  {z₀ | ∃ γ : ℝ → EuclideanSpace ℂ (Fin d),
    IsIntegralCurveOn γ (fun _ z ↦ -gradient (rotatedActionRe f θ) z) (Set.Iic 0) ∧
      γ 0 = z₀ ∧ Filter.Tendsto γ Filter.atBot (nhds z_j)}

/-- Definitional unfolding of `steepestDescentManifold`. -/
theorem steepestDescentManifold_def {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) (θ : ℝ)
    (z_j : EuclideanSpace ℂ (Fin d)) :
    steepestDescentManifold f θ z_j =
      {z₀ | ∃ γ : ℝ → EuclideanSpace ℂ (Fin d),
        IsIntegralCurveOn γ (fun _ z ↦ -gradient (rotatedActionRe f θ) z) (Set.Iic 0) ∧
          γ 0 = z₀ ∧ Filter.Tendsto γ Filter.atBot (nhds z_j)} := by rfl

/-- Membership characterization for `steepestDescentManifold` in `simp`-normal form. -/
@[grind =]
theorem mem_steepestDescentManifold_iff {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ} {θ : ℝ}
    {z_j z₀ : EuclideanSpace ℂ (Fin d)} :
    z₀ ∈ steepestDescentManifold f θ z_j ↔
      ∃ γ : ℝ → EuclideanSpace ℂ (Fin d),
        IsIntegralCurveOn γ (fun _ z ↦ -gradient (rotatedActionRe f θ) z) (Set.Iic 0) ∧
          γ 0 = z₀ ∧ Filter.Tendsto γ Filter.atBot (nhds z_j) :=
  Iff.rfl

/-- Steepest ascent manifold (dual thimble) $\mathcal{K}_j(\theta)$ of a saddle $z_j$: the set of
initial points $z_0 \in \mathbb{C}^d$ admitting a downward gradient-flow trajectory of
`rotatedActionRe f θ` on $[0, \infty)$ tending to $z_j$ as $\lambda \to +\infty$. -/
@[expose]
def steepestAscentManifold {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) (θ : ℝ)
    (z_j : EuclideanSpace ℂ (Fin d)) : Set (EuclideanSpace ℂ (Fin d)) :=
  {z₀ | ∃ γ : ℝ → EuclideanSpace ℂ (Fin d),
    IsIntegralCurveOn γ (fun _ z ↦ -gradient (rotatedActionRe f θ) z) (Set.Ici 0) ∧
      γ 0 = z₀ ∧ Filter.Tendsto γ Filter.atTop (nhds z_j)}

/-- Definitional unfolding of `steepestAscentManifold`. -/
theorem steepestAscentManifold_def {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) (θ : ℝ)
    (z_j : EuclideanSpace ℂ (Fin d)) :
    steepestAscentManifold f θ z_j =
      {z₀ | ∃ γ : ℝ → EuclideanSpace ℂ (Fin d),
        IsIntegralCurveOn γ (fun _ z ↦ -gradient (rotatedActionRe f θ) z) (Set.Ici 0) ∧
          γ 0 = z₀ ∧ Filter.Tendsto γ Filter.atTop (nhds z_j)} := by rfl

/-- Membership characterization for `steepestAscentManifold` in `grind` form. -/
@[grind =]
theorem mem_steepestAscentManifold_iff {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ} {θ : ℝ}
    {z_j z₀ : EuclideanSpace ℂ (Fin d)} :
    z₀ ∈ steepestAscentManifold f θ z_j ↔
      ∃ γ : ℝ → EuclideanSpace ℂ (Fin d),
        IsIntegralCurveOn γ (fun _ z ↦ -gradient (rotatedActionRe f θ) z) (Set.Ici 0) ∧
          γ 0 = z₀ ∧ Filter.Tendsto γ Filter.atTop (nhds z_j) :=
  Iff.rfl

/-- Predicate stating that saddles $j$ and $k$ are Stokes-adjacent under an integer Stokes matrix
$K$, meaning $K_{jk} \neq 0$. -/
@[expose]
def IsAdjacentStokes {I : Type*} (K : I → I → ℤ) (j k : I) : Prop := K j k ≠ 0

/-- Decidability instance for `IsAdjacentStokes` within `Papers.arxiv_2606_28271`. -/
scoped instance instDecidableIsAdjacentStokes {I : Type*} (K : I → I → ℤ) (j k : I) :
    Decidable (IsAdjacentStokes K j k) :=
  inferInstanceAs (Decidable (K j k ≠ 0))

/-- Definitional unfolding of `IsAdjacentStokes`. -/
theorem isAdjacentStokes_def {I : Type*} (K : I → I → ℤ) (j k : I) :
    IsAdjacentStokes K j k ↔ K j k ≠ 0 := Iff.rfl

/-- Characterization of `IsAdjacentStokes` in `simp`-normal form. -/
@[simp, grind =]
theorem isAdjacentStokes_iff {I : Type*} {K : I → I → ℤ} {j k : I} :
    IsAdjacentStokes K j k ↔ K j k ≠ 0 := Iff.rfl

/-! ### Borel Map, Real-Domain Image, Singulant, and South-East Predicates -/

/-- Borel-plane image $t(z) = -i f(z)$ of a point $z \in \mathbb{C}^d$. -/
@[expose]
def borelValue {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) (z : EuclideanSpace ℂ (Fin d)) : ℂ :=
  -Complex.I * f z

/-- Definitional unfolding of `borelValue`. -/
theorem borelValue_def {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    borelValue f z = -Complex.I * f z := by rfl

/-- Real part of `borelValue`: $\mathrm{Re}(-i f(z)) = \mathrm{Im}(f(z))$. -/
@[simp]
theorem borelValue_re {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    (borelValue f z).re = (f z).im := by
  rw [borelValue_def]
  simp

/-- Imaginary part of `borelValue`: $\mathrm{Im}(-i f(z)) = -\mathrm{Re}(f(z))$. -/
@[simp]
theorem borelValue_im {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    (borelValue f z).im = -(f z).re := by
  rw [borelValue_def]
  simp

/-- The real part of `borelValue` equals the negated unrotated action `-actionRe f z`. -/
theorem borelValue_re_eq_neg_actionRe {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    (borelValue f z).re = -actionRe f z := by
  simp

/-- The imaginary part of `borelValue` equals the negated imaginary action `-actionIm f z`. -/
theorem borelValue_im_eq_neg_actionIm {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    (borelValue f z).im = -actionIm f z := by
  simp

/-- Phase-rotated Borel value $e^{i\theta} t(z) = -i e^{i\theta} f(z)$. -/
@[expose]
def rotatedBorelValue {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) (θ : ℝ)
    (z : EuclideanSpace ℂ (Fin d)) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ)) * borelValue f z

/-- Definitional unfolding of `rotatedBorelValue`. -/
theorem rotatedBorelValue_def {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) (θ : ℝ)
    (z : EuclideanSpace ℂ (Fin d)) :
    rotatedBorelValue f θ z = Complex.exp (Complex.I * (θ : ℂ)) * borelValue f z := by rfl

/-- At $\theta = 0$, `rotatedBorelValue` agrees with `borelValue`. -/
@[simp]
theorem rotatedBorelValue_zero {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    rotatedBorelValue f 0 z = borelValue f z := by
  rw [rotatedBorelValue_def]
  simp

/-- Real part of `rotatedBorelValue`: $\mathrm{Re}(e^{i\theta} t(z)) = -h_\theta(z)$. -/
theorem rotatedBorelValue_re {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) (θ : ℝ)
    (z : EuclideanSpace ℂ (Fin d)) :
    (rotatedBorelValue f θ z).re = -rotatedActionRe f θ z := by
  have h : rotatedBorelValue f θ z = -(Complex.I * Complex.exp (Complex.I * (θ : ℂ)) * f z) := by
    rw [rotatedBorelValue_def, borelValue_def]
    ring
  rw [h, rotatedActionRe_def, Complex.neg_re]

/-- Imaginary part of `rotatedBorelValue`: $\mathrm{Im}(e^{i\theta} t(z)) = -H_\theta(z)$. -/
theorem rotatedBorelValue_im {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) (θ : ℝ)
    (z : EuclideanSpace ℂ (Fin d)) :
    (rotatedBorelValue f θ z).im = -rotatedActionIm f θ z := by
  have h : rotatedBorelValue f θ z = -(Complex.I * Complex.exp (Complex.I * (θ : ℂ)) * f z) := by
    rw [rotatedBorelValue_def, borelValue_def]
    ring
  rw [h, rotatedActionIm_def, Complex.neg_im]

/-- Borel-plane image $D = \{-i f(x) \mid x \in \mathbb{R}^d\}$ of the real integration domain. -/
@[expose]
def borelRealDomain {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) : Set ℂ :=
  borelValue f '' realLocus d

/-- Definitional unfolding of `borelRealDomain`. -/
theorem borelRealDomain_def {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) :
    borelRealDomain f = borelValue f '' realLocus d := by rfl

/-- Membership in `borelRealDomain f` parameterized directly over $x \in \mathbb{R}^d$. -/
theorem mem_borelRealDomain_iff {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ} {t : ℂ} :
    t ∈ borelRealDomain f ↔
      ∃ x : EuclideanSpace ℝ (Fin d), borelValue f (realToComplex d x) = t := by
  rw [borelRealDomain_def, realLocus_def]
  simp

/-- Dingle's singulant $F_{jk} = i (f(z_j) - f(z_k))$ between two points $z_j, z_k \in
\mathbb{C}^d$. -/
@[expose]
def singulant {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z_j z_k : EuclideanSpace ℂ (Fin d)) : ℂ :=
  Complex.I * (f z_j - f z_k)

/-- Definitional unfolding of `singulant`. -/
theorem singulant_def {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z_j z_k : EuclideanSpace ℂ (Fin d)) :
    singulant f z_j z_k = Complex.I * (f z_j - f z_k) := by rfl

/-- In Borel coordinates $t_j = -i f(z_j)$, the singulant equals $t_k - t_j$. -/
theorem singulant_eq_borelValue_sub {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z_j z_k : EuclideanSpace ℂ (Fin d)) :
    singulant f z_j z_k = borelValue f z_k - borelValue f z_j := by
  rw [singulant_def, borelValue_def, borelValue_def]
  ring

/-- The singulant between a point and itself vanishes. -/
@[simp]
theorem singulant_self {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    singulant f z z = 0 := by
  rw [singulant_def]
  simp

/-- Antisymmetry $F_{kj} = -F_{jk}$ of the singulant under swapping endpoints. -/
theorem singulant_swap {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z_j z_k : EuclideanSpace ℂ (Fin d)) :
    singulant f z_k z_j = -singulant f z_j z_k := by
  rw [singulant_def, singulant_def]
  ring

/-- Cocycle additivity $F_{ij} + F_{jk} = F_{ik}$ of the singulant across three points. -/
theorem singulant_add_singulant {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (z_i z_j z_k : EuclideanSpace ℂ (Fin d)) :
    singulant f z_i z_j + singulant f z_j z_k = singulant f z_i z_k := by
  rw [singulant_def, singulant_def, singulant_def]
  ring

/-- Bridge between Dingle's `Asymptotics.stokesLine` for the linear singulant $w \mapsto w F_{jk}$
along the unit circle $w = e^{i\theta}$ and the Borel-plane ray condition for $t_k - t_j$. -/
theorem exp_mem_stokesLine_singulant_iff {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {z_j z_k : EuclideanSpace ℂ (Fin d)} {θ : ℝ} :
    Complex.exp (Complex.I * (θ : ℂ)) ∈
        Asymptotics.stokesLine (fun w ↦ w * singulant f z_j z_k) ↔
      (Complex.exp (Complex.I * (θ : ℂ)) * (borelValue f z_k - borelValue f z_j)).im = 0 ∧
        0 ≤ (Complex.exp (Complex.I * (θ : ℂ)) * (borelValue f z_k - borelValue f z_j)).re := by
  rw [Asymptotics.mem_stokesLine_iff, singulant_eq_borelValue_sub]

/-- Directed Borel-plane edge argument $\mathrm{arg}(t_k - t_j) \in (-\pi, \pi]$ from $t_j$ to
$t_k$. -/
@[expose]
def borelEdgeSlope (t_j t_k : ℂ) : ℝ :=
  (t_k - t_j).arg

/-- Definitional unfolding of `borelEdgeSlope`. -/
theorem borelEdgeSlope_def (t_j t_k : ℂ) : borelEdgeSlope t_j t_k = (t_k - t_j).arg := by rfl

/-- Closed South-East relation between Borel branch points $t_j, t_k \in \mathbb{C}$, requiring
$t_k \neq t_j$ and $-\pi / 2 \le \mathrm{arg}(t_k - t_j) \le 0$. -/
@[expose]
def IsClosedSouthEast (t_j t_k : ℂ) : Prop :=
  t_k ≠ t_j ∧ -(Real.pi / 2) ≤ (t_k - t_j).arg ∧ (t_k - t_j).arg ≤ 0

/-- Definitional unfolding of `IsClosedSouthEast`. -/
theorem isClosedSouthEast_def (t_j t_k : ℂ) :
    IsClosedSouthEast t_j t_k ↔
      t_k ≠ t_j ∧ -(Real.pi / 2) ≤ (t_k - t_j).arg ∧ (t_k - t_j).arg ≤ 0 :=
  Iff.rfl

/-- Characterization of `IsClosedSouthEast` in `grind` form. -/
@[grind =]
theorem isClosedSouthEast_iff {t_j t_k : ℂ} :
    IsClosedSouthEast t_j t_k ↔
      t_k ≠ t_j ∧ -(Real.pi / 2) ≤ (t_k - t_j).arg ∧ (t_k - t_j).arg ≤ 0 :=
  Iff.rfl

/-- Open (strict) South-East quadrant relation between Borel branch points $t_j, t_k \in
\mathbb{C}$, requiring $\mathrm{Re}(t_k - t_j) > 0$ and $\mathrm{Im}(t_k - t_j) < 0$. -/
@[expose]
def IsStrictSouthEast (t_j t_k : ℂ) : Prop :=
  0 < (t_k - t_j).re ∧ (t_k - t_j).im < 0

/-- Definitional unfolding of `IsStrictSouthEast`. -/
theorem isStrictSouthEast_def (t_j t_k : ℂ) :
    IsStrictSouthEast t_j t_k ↔ 0 < (t_k - t_j).re ∧ (t_k - t_j).im < 0 :=
  Iff.rfl

/-- Characterization of `IsStrictSouthEast` in `grind` form. -/
@[grind =]
theorem isStrictSouthEast_iff {t_j t_k : ℂ} :
    IsStrictSouthEast t_j t_k ↔ 0 < (t_k - t_j).re ∧ (t_k - t_j).im < 0 :=
  Iff.rfl

end

end Papers.arxiv_2606_28271

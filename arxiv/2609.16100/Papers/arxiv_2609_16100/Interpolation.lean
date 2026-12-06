module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Yunbum Kook, "A simpler
   proof of the Matrix Spencer Theorem", arXiv:2609.16100, https://arxiv.org/abs/2609.16100.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2609_16100.Barrier
public import Papers.arxiv_2609_16100.SmoothWeight

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Interpolation Path, Partition Function, and Derivative Identity

This module formalizes the Gaussian interpolation path $X_t = t X$, the partition function $Z_t$,
the log-partition function $F(t) = \log Z_t$, the tilted probability measure $\mu_t$, its basic
positivity/symmetry/continuity/convexity properties, and Lemma `\label{lem:F'(t)}` computing
$-F'(t)$ from Section 2.2 of Nikhil Bansal and Yunbum Kook, *A Simpler Proof of the Matrix Spencer
Theorem* (`arXiv:2609.16100`).

## Main declarations

- `Papers.«arxiv-2609.16100».partitionZ`, `Papers.«arxiv-2609.16100».logPartitionF`,
  `Papers.«arxiv-2609.16100».tiltedMeasure`: partition function $Z_t$, log-partition function
  $F(t) = \log Z_t$, and tilted probability measure $\mu_t$.
- `Papers.«arxiv-2609.16100».partitionZ_pos`, `Papers.«arxiv-2609.16100».partitionZ_le_one`,
  `Papers.«arxiv-2609.16100».logPartitionF_zero`, `Papers.«arxiv-2609.16100».continuous_partitionZ`,
  `Papers.«arxiv-2609.16100».continuous_logPartitionF`,
  `Papers.«arxiv-2609.16100».isProbabilityMeasure_tiltedMeasure`,
  `Papers.«arxiv-2609.16100».tiltedMeasure_even`,
  `Papers.«arxiv-2609.16100».convexOn_barrierPotential_rescaled`: positivity, continuity,
  probability normalization, symmetry, and log-concavity of $\mu_t$.
- `Papers.«arxiv-2609.16100».hasDerivAt_neg_logPartitionF`: Lemma `\label{lem:F'(t)}`, computing
  $-F'(t) = \frac{2}{t} (b \mathrm{Tr}(\mathbb{E}_{\mu_t}[X_t^2]) +
  \alpha \mathrm{Tr}(\mathbb{E}_{\mu_t}[X_t^4 (I - X_t)^{-1}]))$ for $t > 0$.

## Source correspondence

- Section 2.2, Lemma `\label{lem:F'(t)}`: `partitionZ`, `logPartitionF`, `tiltedMeasure`,
  `isProbabilityMeasure_tiltedMeasure`, `tiltedMeasure_even`,
  `convexOn_barrierPotential_rescaled`, `hasDerivAt_neg_logPartitionF`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2609_16100

/-- The partition function $Z_t = \mathbb{E}_{\gamma_n}[W_{b, \alpha}(t X)]$. -/
def partitionZ (b α r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, (A i).IsHermitian) (t : ℝ) : ℝ :=
  ∫ g : EuclideanSpace ℝ (Fin n), smoothBarrierWeight b α (t • ⟨rescaledMatrix r A g,
    Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_rescaledMatrix hA g)⟩)
    ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))

/-- The log-partition function $F(t) = \log Z_t$. -/
def logPartitionF (b α r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, (A i).IsHermitian) (t : ℝ) : ℝ := Real.log (partitionZ b α r A hA t)

/-- The tilted probability measure
$d\mu_t(g) = \frac{1}{Z_t} W_{b, \alpha}(t X(g))\, d\gamma_n(g)$. -/
def tiltedMeasure (b α r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, (A i).IsHermitian) (t : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).withDensity fun g ↦
    ENNReal.ofReal (smoothBarrierWeight b α (t • ⟨rescaledMatrix r A g,
      Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_rescaledMatrix hA g)⟩) /
      partitionZ b α r A hA t)

/-- Definitional equation for `Papers.«arxiv-2609.16100».partitionZ`. -/
theorem partitionZ_def (b α r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    partitionZ b α r A hA t = ∫ g : EuclideanSpace ℝ (Fin n),
      smoothBarrierWeight b α (t • ⟨rescaledMatrix r A g,
        Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_rescaledMatrix hA g)⟩)
      ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := rfl

/-- Definitional equation for `Papers.«arxiv-2609.16100».logPartitionF`. -/
theorem logPartitionF_def (b α r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    logPartitionF b α r A hA t = Real.log (partitionZ b α r A hA t) := rfl

/-- Definitional equation for `Papers.«arxiv-2609.16100».tiltedMeasure`. -/
theorem tiltedMeasure_def (b α r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    tiltedMeasure b α r A hA t =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).withDensity fun g ↦
        ENNReal.ofReal (smoothBarrierWeight b α (t • ⟨rescaledMatrix r A g,
          Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_rescaledMatrix hA g)⟩) /
          partitionZ b α r A hA t) := rfl

private lemma exp_sub_mul_sq_le' {b α y : ℝ} (hy : y ^ 2 ≤ 1) :
    Real.exp ((α - b) * y ^ 2) ≤ Real.exp (max (α - b) 0) :=
  Real.exp_le_exp.mpr <| calc
    (α - b) * y ^ 2 ≤ max (α - b) 0 * y ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg y)
    _ ≤ max (α - b) 0 * 1 := mul_le_mul_of_nonneg_left hy (le_max_right _ _)
    _ = max (α - b) 0 := mul_one _

private lemma prod_nonneg_le_prod'' {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma continuous_smoothBarrierWeight_eval (b α r : ℝ) {n d : ℕ} (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      smoothBarrierWeight b α (p.1 • rescaledSelfAdjoint r A hA p.2)) :=
  (differentiable_smoothBarrierWeight d hα).continuous.comp
    (continuous_fst.smul ((rescaledSelfAdjointCLM r A hA).continuous.comp continuous_snd))

private lemma integrable_smoothBarrierWeight_mul {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦
      smoothBarrierWeight b α (t • rescaledSelfAdjoint r A hA g))
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hcont := (continuous_smoothBarrierWeight_eval b α r hα A hA).comp
    ((continuous_const (y := t)).prodMk continuous_id)
  exact Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun g ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (smoothBarrierWeight_nonneg b α _)]
    exact smoothBarrierWeight_le_one hb hbα _)

/-- Strict positivity `0 < partitionZ b α r A hA t` for `1 < α`. -/
theorem partitionZ_pos {b α r : ℝ} {n d : ℕ} (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    0 < partitionZ b α r A hA t := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun g ↦
    smoothBarrierWeight b α (t • rescaledSelfAdjoint r A hA g)
  have hcont : Continuous φ := (continuous_smoothBarrierWeight_eval b α r hα A hA).comp
    ((continuous_const (y := t)).prodMk continuous_id)
  have h0 : φ 0 = 1 := by
    simp [φ]
  have hint : Integrable φ γ := by
    refine Integrable.of_bound hcont.aestronglyMeasurable (Real.exp (max (α - b) 0) ^ d)
      (Filter.Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (smoothBarrierWeight_nonneg b α _),
      smoothBarrierWeight_def, det_spectralFun_eq_prod]
    have hbd : ∀ x : ℝ, scalarBarrierWeight b α x ≤ Real.exp (max (α - b) 0) := fun x ↦ by
      rw [scalarBarrierWeight_def]
      split_ifs with hx
      · have hx1 := abs_lt.mp hx
        have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx1.1, hx1.2]
        have hle1 : (1 - x ^ 2) ^ α ≤ 1 :=
          Real.rpow_le_one hpos.le (by nlinarith [sq_nonneg x]) (by linarith)
        have hexp :=
          exp_sub_mul_sq_le' (b := b) (α := α) (by nlinarith [hx1.1, hx1.2] : x ^ 2 ≤ 1)
        simpa using mul_le_mul hexp hle1 (Real.rpow_nonneg hpos.le α) (Real.exp_pos _).le
      · exact (Real.exp_pos _).le
    set eig := (Matrix.isHermitian_iff_isSelfAdjoint.mpr
      (t • rescaledSelfAdjoint r A hA g).2).eigenvalues
    simpa using prod_nonneg_le_prod'' Finset.univ (fun i ↦ scalarBarrierWeight b α (eig i))
      (fun _ ↦ Real.exp (max (α - b) 0)) (fun i _ ↦ scalarBarrierWeight_nonneg b α (eig i))
      (fun i _ ↦ hbd (eig i))
  change 0 < ∫ g, φ g ∂γ
  refine (integral_pos_iff_support_of_nonneg (fun _ ↦ smoothBarrierWeight_nonneg b α _) hint).mpr ?_
  have h0_supp : (0 : EuclideanSpace ℝ (Fin n)) ∈ γ.support := by
    rw [TauCeti.Probability.support_stdGaussian]
    exact Set.mem_univ _
  rw [Measure.mem_support_iff_forall] at h0_supp
  exact h0_supp (Function.support φ)
    (hcont.isOpen_support.mem_nhds (by simp [Function.mem_support, h0]))

/-- Upper bound `partitionZ b α r A hA t ≤ 1` for `0 ≤ b ≤ α`. -/
theorem partitionZ_le_one {b α r : ℝ} {n d : ℕ} (hb : 0 ≤ b) (hbα : b ≤ α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    partitionZ b α r A hA t ≤ 1 := by
  rw [partitionZ_def]
  by_cases hint : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦
      smoothBarrierWeight b α (t • rescaledSelfAdjoint r A hA g))
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))
  · calc ∫ g : EuclideanSpace ℝ (Fin n),
          smoothBarrierWeight b α (t • rescaledSelfAdjoint r A hA g)
          ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))
        ≤ ∫ _g : EuclideanSpace ℝ (Fin n), (1 : ℝ)
          ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) :=
          integral_mono hint (integrable_const 1) fun g ↦ smoothBarrierWeight_le_one hb hbα _
      _ = 1 := by simp
  · change ∫ g, smoothBarrierWeight b α (t • rescaledSelfAdjoint r A hA g)
      ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) ≤ 1
    rw [integral_undef hint]
    exact zero_le_one

/-- Initial value `logPartitionF b α r A hA 0 = 0`. -/
@[simp]
theorem logPartitionF_zero (b α r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, (A i).IsHermitian) :
    logPartitionF b α r A hA 0 = 0 := by
  rw [logPartitionF_def, partitionZ_def]
  simp

/-- Continuity of `t ↦ partitionZ b α r A hA t` for `0 ≤ b ≤ α` and `1 < α`. -/
theorem continuous_partitionZ {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) :
    Continuous (partitionZ b α r A hA) := by
  have hcont_t : ∀ g : EuclideanSpace ℝ (Fin n),
      Continuous (fun t : ℝ ↦ smoothBarrierWeight b α (t • rescaledSelfAdjoint r A hA g)) :=
    fun g ↦ (continuous_smoothBarrierWeight_eval b α r hα A hA).comp
      (continuous_id.prodMk (continuous_const (y := g)))
  refine continuous_of_dominated
    (fun t ↦ (integrable_smoothBarrierWeight_mul hb hbα hα A hA t).aestronglyMeasurable)
    (fun t ↦ Filter.Eventually.of_forall fun g ↦ ?_)
    (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall hcont_t)
  rw [Real.norm_eq_abs, abs_of_nonneg (smoothBarrierWeight_nonneg b α _)]
  exact smoothBarrierWeight_le_one hb hbα _

/-- Continuity of `t ↦ logPartitionF b α r A hA t` for `0 ≤ b ≤ α` and `1 < α`. -/
theorem continuous_logPartitionF {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) :
    Continuous (logPartitionF b α r A hA) :=
  (continuous_partitionZ hb hbα hα A hA).log fun t ↦ (partitionZ_pos hα A hA t).ne'

/-- The tilted measure `tiltedMeasure b α r A hA t` is a probability measure for `0 ≤ b ≤ α`
and `1 < α`. -/
theorem isProbabilityMeasure_tiltedMeasure {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    IsProbabilityMeasure (tiltedMeasure b α r A hA t) := by
  refine ⟨?_⟩
  change ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).withDensity fun g ↦
    ENNReal.ofReal (smoothBarrierWeight b α (t • rescaledSelfAdjoint r A hA g) /
      partitionZ b α r A hA t)) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hZ_pos : 0 < partitionZ b α r A hA t := partitionZ_pos hα A hA t
  have hint : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦
      smoothBarrierWeight b α (t • rescaledSelfAdjoint r A hA g) / partitionZ b α r A hA t)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (integrable_smoothBarrierWeight_mul hb hbα hα A hA t).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun g ↦ div_nonneg (smoothBarrierWeight_nonneg b α _) hZ_pos.le),
    integral_div]
  change ENNReal.ofReal (partitionZ b α r A hA t / partitionZ b α r A hA t) = 1
  rw [div_self hZ_pos.ne', ENNReal.ofReal_one]

/-- Symmetry (evenness) of `tiltedMeasure b α r A hA t` under reflection `g ↦ -g`. -/
theorem tiltedMeasure_even {b α r : ℝ} {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    (tiltedMeasure b α r A hA t).map (fun g : EuclideanSpace ℝ (Fin n) ↦ -g) =
      tiltedMeasure b α r A hA t := by
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).toHomeomorph.toMeasurableEquiv
  have he_coe : (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = fun g ↦ -g := rfl
  have hgauss : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (fun g : EuclideanSpace ℝ (Fin n) ↦ -g) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    simpa using ProbabilityTheory.stdGaussian_map
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n)))
  rw [tiltedMeasure_def, ← he_coe, e.map_withDensity, he_coe, hgauss]
  congr 1
  funext g
  have hneg : t • rescaledSelfAdjoint r A hA (-g) = -(t • rescaledSelfAdjoint r A hA g) := by
    simp [smul_neg]
  change ENNReal.ofReal (smoothBarrierWeight b α (t • rescaledSelfAdjoint r A hA (-g)) / _) =
    ENNReal.ofReal (smoothBarrierWeight b α (t • rescaledSelfAdjoint r A hA g) / _)
  rw [hneg, smoothBarrierWeight_neg]

/-- Convexity of `g ↦ barrierPotential b α (t • rescaledMatrix r A g)` on the open convex domain
`{g | ‖t • rescaledMatrix r A g‖ < 1}`. -/
theorem convexOn_barrierPotential_rescaled {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hα : 0 ≤ α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    ConvexOn ℝ {g : EuclideanSpace ℝ (Fin n) | ‖t • rescaledMatrix r A g‖ < 1}
      (fun g ↦ barrierPotential b α (t • rescaledMatrix r A g)) := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun g ↦ t • rescaledMatrix r A g
      map_add' := fun _ _ ↦ by
        simp [rescaledMatrix_def, add_smul, Finset.sum_add_distrib, smul_add]
      map_smul' := fun c _ ↦ by
        ext i j
        simp only [rescaledMatrix_def, Matrix.smul_apply, Matrix.sum_apply,
          PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        ring }
  have hsub : {g : EuclideanSpace ℝ (Fin n) | ‖t • rescaledMatrix r A g‖ < 1} =
      L ⁻¹' {Y : Matrix (Fin d) (Fin d) ℝ | Y.IsHermitian ∧ ‖Y‖ < 1} := by
    ext g
    refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
    change (t • rescaledMatrix r A g).IsHermitian
    have hAg := isHermitian_rescaledMatrix (r := r) hA g
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hAg.eq]
  rw [hsub]
  exact (barrierPotential_convexOn d hb hα).comp_linearMap L

private lemma continuous_matrix_entry' {d : ℕ} (i j : Fin d) :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) :=
  continuous_iff_continuousAt.mpr fun M ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun {N} hNM ↦ by
      rw [Real.dist_eq, dist_eq_norm] at *
      exact (Matrix.norm_apply_le_l2_opNorm (N - M) i j).trans_lt hNM⟩

private lemma measurable_matrix_inv (d : ℕ) :
    Measurable (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  have hadj :
      Continuous (Matrix.adjugate : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    rw [show (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.adjugate i j) =
      fun M ↦ (M.updateRow j (Pi.single i 1)).det from funext fun M ↦ Matrix.adjugate_apply M i j]
    refine (contDiff_det_l2Op d).continuous.comp ?_
    change Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ fun k l ↦
      (M.updateRow j (Pi.single i 1)) k l)
    refine continuous_pi fun k ↦ continuous_pi fun l ↦ ?_
    by_cases hk : k = j
    · subst hk; simp only [Matrix.updateRow_self]; exact continuous_const
    · simpa [hk] using continuous_matrix_entry' k l
  have hinv_eq : (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) =
      fun M ↦ (M.det)⁻¹ • M.adjugate := by
    ext M i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact (contDiff_det_l2Op d).continuous.measurable.inv.smul hadj.measurable

private lemma hasDerivAt_sq_real'' (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
  convert (hasDerivAt_id' x).pow 2 using 1
  ring

private lemma hasDerivAt_smoothBarrierWeight_smul {b α : ℝ} {d : ℕ}
    (hα : 1 < α) (X : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ smoothBarrierWeight b α (s • X))
      (-(2 / t) * smoothBarrierWeight b α (t • X) *
        (b * ((t • (X : Matrix (Fin d) (Fin d) ℝ)) *
          (t • (X : Matrix (Fin d) (Fin d) ℝ))).trace +
          α * ((t • (X : Matrix (Fin d) (Fin d) ℝ)) ^ 4 *
            (1 - (t • (X : Matrix (Fin d) (Fin d) ℝ)) *
              (t • (X : Matrix (Fin d) (Fin d) ℝ)))⁻¹).trace)) t := by
  have hsmul : HasDerivAt (fun s : ℝ ↦ s • X) X t := by simpa using (hasDerivAt_id' t).smul_const X
  have hf : HasFDerivAt (smoothBarrierWeight b α)
      (fderiv ℝ (smoothBarrierWeight b α) (t • X)) (t • X) :=
    (differentiable_smoothBarrierWeight d hα (t • X)).hasFDerivAt
  have hcomp : HasDerivAt (smoothBarrierWeight b α ∘ fun s : ℝ ↦ s • X)
      (fderiv ℝ (smoothBarrierWeight b α) (t • X) X) t := hf.comp_hasDerivAt t hsmul
  have hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ smoothBarrierWeight b α (s • X)) t :=
    hcomp.differentiableAt
  rcases lt_or_ge ‖((t • X : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
      Matrix (Fin d) (Fin d) ℝ)‖ 1 with hlt | hge
  · have hopen : IsOpen {s : ℝ | ‖((s • X : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
        Matrix (Fin d) (Fin d) ℝ)‖ < 1} := isOpen_lt
      (continuous_subtype_val.comp (continuous_id.smul continuous_const)).norm continuous_const
    have hev : (fun s : ℝ ↦ smoothBarrierWeight b α (s • X)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ Real.exp (-barrierPotential b α (s • (X : Matrix (Fin d) (Fin d) ℝ))) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hlt) fun s hs ↦
        smoothBarrierWeight_eq_exp_neg_barrierPotential hs
    set Xm : Matrix (Fin d) (Fin d) ℝ := (X : Matrix (Fin d) (Fin d) ℝ)
    set Y := t • Xm
    have hpd : (1 - Y * Y).PosDef :=
      (posDef_one_sub_of_norm_lt_one (Matrix.isHermitian_iff_isSelfAdjoint.mpr (t • X).2) hlt).2.2.1
    have hsq_eq : ∀ s : ℝ, (s • Xm) * (s • Xm) = s ^ 2 • (Xm * Xm) := fun s ↦ by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
    have htr_deriv : HasDerivAt (fun s : ℝ ↦ ((s • Xm) * (s • Xm)).trace)
        (2 * t * (Xm * Xm).trace) t := by
      rw [show (fun s : ℝ ↦ ((s • Xm) * (s • Xm)).trace) = fun s : ℝ ↦ s ^ 2 * (Xm * Xm).trace from
        funext fun s ↦ by rw [hsq_eq s, Matrix.trace_smul, smul_eq_mul]]
      exact (hasDerivAt_sq_real'' t).mul_const (Xm * Xm).trace
    have hdet_deriv : HasDerivAt (fun s : ℝ ↦ Real.log (1 - (s • Xm) * (s • Xm)).det)
        (-(((1 - Y * Y)⁻¹ * (Xm * Xm)).trace * (2 * t))) t := by
      rw [show (fun s : ℝ ↦ Real.log (1 - (s • Xm) * (s • Xm)).det) = fun s : ℝ ↦
          Real.log ((1 : Matrix (Fin d) (Fin d) ℝ) + (s ^ 2) • (-(Xm * Xm))).det from
        funext fun s ↦ by rw [hsq_eq s, smul_neg, ← sub_eq_add_neg]]
      let sqf : ℝ → ℝ := fun s ↦ s ^ 2
      have hsq_t : HasDerivAt sqf (2 * t) t := hasDerivAt_sq_real'' t
      have hpd' : (1 + sqf t • -(Xm * Xm)).PosDef := by
        rw [smul_neg, ← sub_eq_add_neg]
        change (1 - (t ^ 2) • (Xm * Xm)).PosDef
        rw [← hsq_eq t]
        exact hpd
      have hlog : HasDerivAt (fun u : ℝ ↦
          Real.log ((1 : Matrix (Fin d) (Fin d) ℝ) + u • (-(Xm * Xm))).det)
          (((1 + sqf t • (-(Xm * Xm)))⁻¹ * (-(Xm * Xm))).trace) (sqf t) :=
        Matrix.hasDerivAt_log_det_add_smul_at (A := (1 : Matrix (Fin d) (Fin d) ℝ))
          (B := -(Xm * Xm)) (t := sqf t) hpd'
      refine (hlog.comp t hsq_t).congr_deriv ?_
      rw [smul_neg, ← sub_eq_add_neg]
      change (((1 - (t ^ 2) • (Xm * Xm))⁻¹ * (-(Xm * Xm))).trace) * (2 * t) = _
      rw [← hsq_eq t, Matrix.mul_neg, Matrix.trace_neg]
      ring
    have heq_pot : (fun s : ℝ ↦ -barrierPotential b α (s • Xm)) = fun s : ℝ ↦
        -((b - α) * ((s • Xm) * (s • Xm)).trace - α * Real.log (1 - (s • Xm) * (s • Xm)).det) := rfl
    have hpot_deriv : HasDerivAt (fun s : ℝ ↦ -barrierPotential b α (s • Xm))
        (-((b - α) * (2 * t * (Xm * Xm).trace) -
          α * (-(((1 - Y * Y)⁻¹ * (Xm * Xm)).trace * (2 * t))))) t := by
      rw [heq_pot]
      exact ((htr_deriv.const_mul (b - α)).sub (hdet_deriv.const_mul α)).neg
    refine (hpot_deriv.exp.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [smoothBarrierWeight_eq_exp_neg_barrierPotential hlt]
    have hXm2_eq : Xm * Xm = (1 / t ^ 2) • (Y * Y) := by
      rw [hsq_eq t, smul_smul, one_div_mul_cancel (pow_ne_zero 2 ht.ne'), one_smul]
    have htr1 : (Xm * Xm).trace = (1 / t ^ 2) * (Y * Y).trace := by
      conv_lhs => rw [hXm2_eq, Matrix.trace_smul, smul_eq_mul]
    have htr2 : ((1 - Y * Y)⁻¹ * (Xm * Xm)).trace =
        (1 / t ^ 2) * ((1 - Y * Y)⁻¹ * (Y * Y)).trace := by
      conv_lhs => rw [hXm2_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hu : IsUnit (1 - Y * Y).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
    have hinv_comm : (1 - Y * Y)⁻¹ * Y = Y * (1 - Y * Y)⁻¹ := by
      have h1 : (1 - Y * Y) * Y = Y * (1 - Y * Y) := by noncomm_ring
      calc (1 - Y * Y)⁻¹ * Y = (1 - Y * Y)⁻¹ * (Y * ((1 - Y * Y) * (1 - Y * Y)⁻¹)) := by
            rw [Matrix.mul_nonsing_inv _ hu, mul_one]
        _ = ((1 - Y * Y)⁻¹ * (Y * (1 - Y * Y))) * (1 - Y * Y)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = ((1 - Y * Y)⁻¹ * ((1 - Y * Y) * Y)) * (1 - Y * Y)⁻¹ := by rw [← h1]
        _ = (((1 - Y * Y)⁻¹ * (1 - Y * Y)) * Y) * (1 - Y * Y)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Y * (1 - Y * Y)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hu, one_mul]
    have hinv_id : (1 - Y * Y)⁻¹ * (Y * Y) - Y * Y = Y ^ 4 * (1 - Y * Y)⁻¹ := by
      have hsub : (1 - Y * Y)⁻¹ - 1 = (1 - Y * Y)⁻¹ * (Y * Y) := calc
        (1 - Y * Y)⁻¹ - 1 = (1 - Y * Y)⁻¹ * (1 - (1 - Y * Y)) := by
            rw [mul_sub, mul_one, Matrix.nonsing_inv_mul _ hu]
        _ = (1 - Y * Y)⁻¹ * (Y * Y) := by rw [sub_sub_cancel]
      have hY4 : Y ^ 4 = Y * Y * Y * Y := by noncomm_ring
      calc (1 - Y * Y)⁻¹ * (Y * Y) - Y * Y
          = ((1 - Y * Y)⁻¹ - 1) * (Y * Y) := by rw [sub_mul, one_mul]
        _ = (1 - Y * Y)⁻¹ * (Y * Y) * (Y * Y) := by rw [hsub]
        _ = (1 - Y * Y)⁻¹ * Y * Y * Y * Y := by simp only [Matrix.mul_assoc]
        _ = Y * Y * Y * Y * (1 - Y * Y)⁻¹ := by simp only [hinv_comm, Matrix.mul_assoc]
        _ = Y ^ 4 * (1 - Y * Y)⁻¹ := by rw [hY4]
    have htr_sub : ((1 - Y * Y)⁻¹ * (Y * Y)).trace - (Y * Y).trace =
        (Y ^ 4 * (1 - Y * Y)⁻¹).trace := by
      rw [← Matrix.trace_sub, hinv_id]
    have ht_ne : t ≠ 0 := ht.ne'
    have hkey : -((b - α) * (2 * t * ((1 / t ^ 2) * (Y * Y).trace)) -
        α * (-((1 / t ^ 2 * ((1 - Y * Y)⁻¹ * (Y * Y)).trace) * (2 * t)))) =
        -(2 / t) * (b * (Y * Y).trace + α * (Y ^ 4 * (1 - Y * Y)⁻¹).trace) := calc
      -((b - α) * (2 * t * ((1 / t ^ 2) * (Y * Y).trace)) -
          α * (-((1 / t ^ 2 * ((1 - Y * Y)⁻¹ * (Y * Y)).trace) * (2 * t))))
          = -(2 / t) * ((b - α) * (Y * Y).trace +
              α * ((1 - Y * Y)⁻¹ * (Y * Y)).trace) := by
            field_simp
            ring
        _ = -(2 / t) * (b * (Y * Y).trace +
              α * (((1 - Y * Y)⁻¹ * (Y * Y)).trace - (Y * Y).trace)) := by ring
        _ = -(2 / t) * (b * (Y * Y).trace + α * (Y ^ 4 * (1 - Y * Y)⁻¹).trace) := by rw [htr_sub]
    have hcoe_tX : ((t • X : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
        Matrix (Fin d) (Fin d) ℝ) = t • Xm := rfl
    rw [htr1, htr2, hkey, hcoe_tX]
    ring
  · have hzero_t : smoothBarrierWeight b α (t • X) = 0 :=
      smoothBarrierWeight_eq_zero_of_one_le_norm hge
    have hconst : ∀ s ∈ Set.Ici t, smoothBarrierWeight b α (s • X) = 0 := fun s hs ↦ by
      apply smoothBarrierWeight_eq_zero_of_one_le_norm
      have hs_pos : 0 < s := lt_of_lt_of_le ht hs
      have hnorm_s :
          ‖((s • X : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ)‖ =
            (s / t) * ‖((t • X : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
              Matrix (Fin d) (Fin d) ℝ)‖ := by
        change ‖s • (X : Matrix (Fin d) (Fin d) ℝ)‖ = (s / t) * ‖t • (X : Matrix (Fin d) (Fin d) ℝ)‖
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs_pos.le, Real.norm_of_nonneg ht.le]
        have ht_ne : t ≠ 0 := ht.ne'
        field_simp
      rw [hnorm_s]
      exact one_le_mul_of_one_le_of_one_le ((one_le_div ht).mpr hs) hge
    have hdwi : HasDerivWithinAt (fun s : ℝ ↦ smoothBarrierWeight b α (s • X)) 0 (Set.Ici t) t :=
      (hasDerivWithinAt_const t (Set.Ici t) (0 : ℝ)).congr hconst hzero_t
    rw [hzero_t, mul_zero, zero_mul, ← hdwi.derivWithin (uniqueDiffWithinAt_Ici t),
      hdiff.derivWithin (uniqueDiffWithinAt_Ici t)]
    exact hdiff.hasDerivAt

private lemma neg_integral_tilted_trace_eq {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    -((∫ g : EuclideanSpace ℝ (Fin n),
        -(2 / t) * smoothBarrierWeight b α (t • rescaledSelfAdjoint r A hA g) *
          (b * ((t • rescaledMatrix r A g) * (t • rescaledMatrix r A g)).trace +
            α * ((t • rescaledMatrix r A g) ^ 4 *
              (1 - (t • rescaledMatrix r A g) * (t • rescaledMatrix r A g))⁻¹).trace)
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) /
        partitionZ b α r A hA t) =
      (2 / t) *
        (b * (∫ g, (t • rescaledMatrix r A g) ^ 2 ∂tiltedMeasure b α r A hA t).trace +
          α * (∫ g, (t • rescaledMatrix r A g) ^ 4 * (1 - t • rescaledMatrix r A g)⁻¹
            ∂tiltedMeasure b α r A hA t).trace) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  let Xt : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ := fun g ↦ t • rescaledMatrix r A g
  have hXt_cont : Continuous Xt := (continuous_const (y := t)).smul
    (continuous_subtype_val.comp (rescaledSelfAdjointCLM r A hA).continuous)
  let traceCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    ⟨Matrix.traceLinearMap (Fin d) ℝ ℝ, continuous_id.matrix_trace⟩
  let μ := tiltedMeasure b α r A hA t
  let Z := partitionZ b α r A hA t
  have hZ_pos : 0 < Z := partitionZ_pos hα A hA t
  let wt : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun g ↦ smoothBarrierWeight b α (t • rescaledSelfAdjoint r A hA g)
  have hwt_cont : Continuous wt := (continuous_smoothBarrierWeight_eval b α r hα A hA).comp
    ((continuous_const (y := t)).prodMk continuous_id)
  have hwt_nonneg : ∀ g, 0 ≤ wt g := fun g ↦ smoothBarrierWeight_nonneg b α _
  have hwt_le_one : ∀ g, wt g ≤ 1 := fun g ↦ smoothBarrierWeight_le_one hb hbα _
  have hint_sq : Integrable (fun g ↦ (wt g / Z) • (Xt g ^ 2)) γ := by
    refine Integrable.of_bound
      (((hwt_cont.div_const Z).smul (hXt_cont.pow 2)).aestronglyMeasurable) (1 / Z)
      (Filter.Eventually.of_forall fun g ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hwt_nonneg g) hZ_pos.le)]
    rcases lt_or_ge ‖Xt g‖ 1 with hlt | hge
    · have hnorm2 : ‖Xt g ^ 2‖ ≤ 1 := (norm_pow_le' (Xt g) (by norm_num)).trans
        ((pow_le_pow_left₀ (norm_nonneg _) hlt.le 2).trans_eq (one_pow 2))
      exact (mul_le_mul (div_le_div_of_nonneg_right (hwt_le_one g) hZ_pos.le) hnorm2
        (norm_nonneg _) (div_nonneg zero_le_one hZ_pos.le)).trans_eq (mul_one _)
    · have hge' : 1 ≤ ‖((t • rescaledSelfAdjoint r A hA g :
          selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ)‖ := hge
      rw [show wt g = 0 from smoothBarrierWeight_eq_zero_of_one_le_norm hge']
      simpa using div_nonneg zero_le_one hZ_pos.le
  let C_res : ℝ := Real.exp (α - b) * (2 ^ (α - 1) * 2 ^ α)
  have hC_res_nonneg : 0 ≤ C_res := by positivity
  have hint_res_of : ∀ (σ : ℝ) (hσ : σ = 1 ∨ σ = -1),
      Integrable (fun g ↦ (wt g / Z) • (Xt g ^ 4 * (1 - σ • Xt g)⁻¹)) γ := fun σ hσ ↦ by
    have hmeas : Measurable (fun g ↦ (wt g / Z) • (Xt g ^ 4 * (1 - σ • Xt g)⁻¹)) :=
      (hwt_cont.div_const Z).measurable.smul
        ((hXt_cont.pow 4).measurable.mul ((measurable_matrix_inv d).comp
          (continuous_const.sub (hXt_cont.const_smul σ)).measurable))
    refine Integrable.of_bound hmeas.aestronglyMeasurable (C_res / Z)
      (Filter.Eventually.of_forall fun g ↦ ?_)
    have h1 : (wt g / Z) • (Xt g ^ 4 * (1 - σ • Xt g)⁻¹) =
        (1 / Z) • (Xt g ^ 4 * (wt g • (1 - σ • Xt g)⁻¹)) := by
      rw [div_eq_mul_inv, mul_comm (wt g) Z⁻¹, ← smul_smul, ← one_div, Matrix.mul_smul]
    rw [h1, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hZ_pos.le)]
    have hbd_g : ‖Xt g ^ 4 * (wt g • (1 - σ • Xt g)⁻¹)‖ ≤ C_res := by
      rcases lt_or_ge ‖Xt g‖ 1 with hlt | hge
      · have hnorm4 : ‖Xt g ^ 4‖ ≤ 1 := (norm_pow_le' (Xt g) (by norm_num)).trans
          ((pow_le_pow_left₀ (norm_nonneg _) hlt.le 4).trans_eq (one_pow 4))
        have hres_le : ‖wt g • (1 - σ • Xt g)⁻¹‖ ≤ C_res := by
          have hXt_coe : ((t • rescaledSelfAdjoint r A hA g :
              selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ) = Xt g := rfl
          dsimp only [wt]
          rcases hσ with rfl | rfl
          · have hle := norm_smoothBarrierWeight_smul_inv_one_sub_le hb hbα hα
              (t • rescaledSelfAdjoint r A hA g)
            simpa [hXt_coe] using hle
          · have hneg_w : smoothBarrierWeight b α (t • rescaledSelfAdjoint r A hA g) =
                smoothBarrierWeight b α (-(t • rescaledSelfAdjoint r A hA g)) :=
              (smoothBarrierWeight_neg b α (t • rescaledSelfAdjoint r A hA g)).symm
            have hneg_inv : (1 - (-1 : ℝ) • Xt g)⁻¹ = (1 - ((-(t • rescaledSelfAdjoint r A hA g) :
                selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ))⁻¹ := by
              have heq : ((-(t • rescaledSelfAdjoint r A hA g) :
                  selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ) =
                  -Xt g := rfl
              rw [heq, neg_smul, one_smul]
            rw [hneg_w, hneg_inv]
            exact norm_smoothBarrierWeight_smul_inv_one_sub_le hb hbα hα
              (-(t • rescaledSelfAdjoint r A hA g))
        exact (norm_mul_le _ _).trans
          ((mul_le_mul hnorm4 hres_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      · have hge' : 1 ≤ ‖((t • rescaledSelfAdjoint r A hA g :
            selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ)‖ := hge
        rw [show wt g = 0 from smoothBarrierWeight_eq_zero_of_one_le_norm hge']
        simp [hC_res_nonneg]
    calc (1 / Z) * ‖Xt g ^ 4 * (wt g • (1 - σ • Xt g)⁻¹)‖ ≤ (1 / Z) * C_res :=
          mul_le_mul_of_nonneg_left hbd_g (div_nonneg zero_le_one hZ_pos.le)
      _ = C_res / Z := by ring
  have hint_res_sub : Integrable (fun g ↦ (wt g / Z) • (Xt g ^ 4 * (1 - Xt g)⁻¹)) γ := by
    simpa using hint_res_of 1 (Or.inl rfl)
  have hint_res_add : Integrable (fun g ↦ (wt g / Z) • (Xt g ^ 4 * (1 + Xt g)⁻¹)) γ := by
    simpa [neg_smul, sub_neg_eq_add] using hint_res_of (-1) (Or.inr rfl)
  have hsplit_res : ∀ g : EuclideanSpace ℝ (Fin n),
      (wt g / Z) • (Xt g ^ 4 * (1 - Xt g * Xt g)⁻¹) =
        (1 / 2 : ℝ) • ((wt g / Z) • (Xt g ^ 4 * (1 - Xt g)⁻¹) +
          (wt g / Z) • (Xt g ^ 4 * (1 + Xt g)⁻¹)) := fun g ↦ by
    rcases lt_or_ge ‖Xt g‖ 1 with hlt | hge
    · have hY : (Xt g).IsHermitian :=
        Matrix.isHermitian_iff_isSelfAdjoint.mpr (t • rescaledSelfAdjoint r A hA g).2
      obtain ⟨h1m, h1p, _, _⟩ := posDef_one_sub_of_norm_lt_one hY hlt
      rw [inv_one_sub_sq_eq_half_add (Xt g) h1m h1p, Matrix.mul_smul, Matrix.mul_add, smul_add]
      simp only [smul_add, smul_smul, mul_comm (wt g / Z) (1 / 2 : ℝ)]
    · have hge' : 1 ≤ ‖((t • rescaledSelfAdjoint r A hA g :
          selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ)‖ := hge
      rw [show wt g = 0 from smoothBarrierWeight_eq_zero_of_one_le_norm hge']
      simp
  have hint_res_sq :
      Integrable (fun g ↦ (wt g / Z) • (Xt g ^ 4 * (1 - Xt g * Xt g)⁻¹)) γ := by
    simp_rw [hsplit_res]
    exact (hint_res_sub.add hint_res_add).smul (1 / 2 : ℝ)
  have hsymm_int : ∫ g, (wt g / Z) • (Xt g ^ 4 * (1 - Xt g)⁻¹) ∂γ =
      ∫ g, (wt g / Z) • (Xt g ^ 4 * (1 + Xt g)⁻¹) ∂γ := by
    let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).toHomeomorph.toMeasurableEquiv
    have he_coe : (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = fun g ↦ -g := rfl
    have hgauss : γ.map e = γ := by
      simpa [γ, he_coe] using ProbabilityTheory.stdGaussian_map
        (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n)))
    conv_lhs => rw [← hgauss, e.measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    have hneg_w : wt (e g) = wt g := by
      have hLneg : t • rescaledSelfAdjoint r A hA (e g) = -(t • rescaledSelfAdjoint r A hA g) := by
        simp [he_coe, smul_neg]
      have hsw : smoothBarrierWeight b α (-(t • rescaledSelfAdjoint r A hA g)) =
          smoothBarrierWeight b α (t • rescaledSelfAdjoint r A hA g) :=
        smoothBarrierWeight_neg b α _
      dsimp only [wt]
      rw [hLneg, hsw]
    have hneg_Xt : Xt (e g) = -Xt g := by simp [Xt, smul_neg, he_coe]
    have hpow4 : (-Xt g) ^ 4 = Xt g ^ 4 := by
      calc (-Xt g) ^ 4 = (-Xt g) * (-Xt g) * ((-Xt g) * (-Xt g)) := by noncomm_ring
        _ = Xt g * Xt g * (Xt g * Xt g) := by simp
        _ = Xt g ^ 4 := by noncomm_ring
    change (wt (e g) / Z) • (Xt (e g) ^ 4 * (1 - Xt (e g))⁻¹) =
      (wt g / Z) • (Xt g ^ 4 * (1 + Xt g)⁻¹)
    rw [hneg_w, hneg_Xt, hpow4, sub_neg_eq_add]
  have hres_eq_int : ∫ g, (wt g / Z) • (Xt g ^ 4 * (1 - Xt g * Xt g)⁻¹) ∂γ =
      ∫ g, (wt g / Z) • (Xt g ^ 4 * (1 - Xt g)⁻¹) ∂γ := by
    simp_rw [hsplit_res]
    rw [integral_smul, integral_add hint_res_sub hint_res_add, ← hsymm_int, ← two_smul ℝ,
      smul_smul, one_div_mul_cancel (by norm_num), one_smul]
  have hF'_eq : (fun g : EuclideanSpace ℝ (Fin n) ↦
      -((-(2 / t) * smoothBarrierWeight b α (t • rescaledSelfAdjoint r A hA g) *
          (b * ((t • rescaledMatrix r A g) * (t • rescaledMatrix r A g)).trace +
            α * ((t • rescaledMatrix r A g) ^ 4 *
              (1 - (t • rescaledMatrix r A g) * (t • rescaledMatrix r A g))⁻¹).trace)) / Z)) =
      fun g ↦ (2 / t) * (b * traceCLM ((wt g / Z) • (Xt g ^ 2)) +
        α * traceCLM ((wt g / Z) • (Xt g ^ 4 * (1 - Xt g * Xt g)⁻¹))) := by
    funext g
    change -((-(2 / t) * wt g *
        (b * (Xt g * Xt g).trace + α * (Xt g ^ 4 * (1 - Xt g * Xt g)⁻¹).trace)) / Z) =
      (2 / t) * (b * ((wt g / Z) • (Xt g ^ 2)).trace +
        α * ((wt g / Z) • (Xt g ^ 4 * (1 - Xt g * Xt g)⁻¹)).trace)
    simp only [Matrix.trace_smul (R := ℝ), smul_eq_mul, sq]
    ring
  rw [← integral_div, ← integral_neg, hF'_eq,
    integral_const_mul, integral_add ((traceCLM.integrable_comp hint_sq).const_mul b)
      ((traceCLM.integrable_comp hint_res_sq).const_mul α),
    integral_const_mul, integral_const_mul, traceCLM.integral_comp_comm hint_sq,
    traceCLM.integral_comp_comm hint_res_sq, hres_eq_int]
  have hμ_eq : ∀ (φ : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ),
      ∫ g, (wt g / Z) • φ g ∂γ = ∫ g, φ g ∂μ := fun φ ↦ by
    change ∫ g, (wt g / Z) • φ g ∂γ = ∫ g, φ g ∂(γ.withDensity fun g ↦ ENNReal.ofReal (wt g / Z))
    rw [integral_withDensity_eq_integral_toReal_smul
      (hwt_cont.div_const Z).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (hwt_nonneg g) hZ_pos.le)]
  change (2 / t) * (b * traceCLM (∫ g, (wt g / Z) • Xt g ^ 2 ∂γ) +
      α * traceCLM (∫ g, (wt g / Z) • (Xt g ^ 4 * (1 - Xt g)⁻¹) ∂γ)) =
    (2 / t) * (b * (∫ g, Xt g ^ 2 ∂μ).trace + α * (∫ g, Xt g ^ 4 * (1 - Xt g)⁻¹ ∂μ).trace)
  rw [hμ_eq (fun g ↦ Xt g ^ 2), hμ_eq (fun g ↦ Xt g ^ 4 * (1 - Xt g)⁻¹)]
  rfl

/-- **Derivative of the negative log-partition function**: for `0 ≤ b ≤ α`, `1 < α`, and $t > 0$,
$-F'(t) = \frac{2}{t} \bigl(b\,\mathrm{Tr}(\mathbb{E}_{\mu_t}[X_t^2]) +
\alpha\,\mathrm{Tr}(\mathbb{E}_{\mu_t}[X_t^4 (I - X_t)^{-1}])\bigr)$. -/
theorem hasDerivAt_neg_logPartitionF {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ -logPartitionF b α r A hA s)
      ((2 / t) *
        (b * (∫ g, (t • rescaledMatrix r A g) ^ 2 ∂tiltedMeasure b α r A hA t).trace +
          α * (∫ g, (t • rescaledMatrix r A g) ^ 4 * (1 - t • rescaledMatrix r A g)⁻¹
            ∂tiltedMeasure b α r A hA t).trace))
      t := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  let L := rescaledSelfAdjointCLM r A hA
  let Xt : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ := fun g ↦ t • rescaledMatrix r A g
  have hXt_cont : Continuous Xt := (continuous_const (y := t)).smul
    (continuous_subtype_val.comp (rescaledSelfAdjointCLM r A hA).continuous)
  let traceCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    ⟨Matrix.traceLinearMap (Fin d) ℝ ℝ, continuous_id.matrix_trace⟩
  let F_int : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s g ↦ smoothBarrierWeight b α (s • L g)
  let F'_int : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s g ↦
    -(2 / s) * smoothBarrierWeight b α (s • L g) *
      (b * ((s • rescaledMatrix r A g) * (s • rescaledMatrix r A g)).trace +
        α * ((s • rescaledMatrix r A g) ^ 4 *
          (1 - (s • rescaledMatrix r A g) * (s • rescaledMatrix r A g))⁻¹).trace)
  obtain ⟨C_fderiv, hC_fderiv_nonneg, hC_fderiv⟩ :=
    exists_norm_fderiv_smoothBarrierWeight_le d hb hbα hα
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun g ↦ C_fderiv * ‖L‖ * ‖g‖
  have hbound_int : Integrable bound γ := by
    have hid : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ g) γ :=
      (ProbabilityTheory.IsGaussian.memLp_id γ 1 ENNReal.one_ne_top).integrable le_rfl
    simpa [bound, mul_assoc] using hid.norm.const_mul (C_fderiv * ‖L‖)
  have hZ_deriv : HasDerivAt (partitionZ b α r A hA) (∫ g, F'_int t g ∂γ) t := by
    have h_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F_int s) γ :=
      Filter.Eventually.of_forall fun s ↦
        (integrable_smoothBarrierWeight_mul hb hbα hα A hA s).aestronglyMeasurable
    have h_int : Integrable (F_int t) γ := integrable_smoothBarrierWeight_mul hb hbα hα A hA t
    have h_meas' : AEStronglyMeasurable (F'_int t) γ := by
      have hinv_meas : Measurable (fun g : EuclideanSpace ℝ (Fin n) ↦ (1 - Xt g * Xt g)⁻¹) :=
        (measurable_matrix_inv d).comp (continuous_const.sub (hXt_cont.mul hXt_cont)).measurable
      have hwt_meas : Measurable (fun g : EuclideanSpace ℝ (Fin n) ↦
          smoothBarrierWeight b α (t • L g)) :=
        ((continuous_smoothBarrierWeight_eval b α r hα A hA).comp
          ((continuous_const (y := t)).prodMk continuous_id)).measurable
      have htr1 := traceCLM.continuous.measurable.comp (hXt_cont.mul hXt_cont).measurable
      have htr2 := traceCLM.continuous.measurable.comp ((hXt_cont.pow 4).measurable.mul hinv_meas)
      exact ((measurable_const.mul hwt_meas).mul
        ((measurable_const.mul htr1).add (measurable_const.mul htr2))).aestronglyMeasurable
    have h_bound : ∀ᵐ g ∂γ, ∀ s ∈ Metric.ball t (t / 2), ‖F'_int s g‖ ≤ bound g := by
      refine Filter.Eventually.of_forall fun g s hs ↦ ?_
      have hs_pos : 0 < s := by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hs
        linarith
      have hderiv_s := hasDerivAt_smoothBarrierWeight_smul (b := b) hα (L g) hs_pos
      have hchain : HasDerivAt (fun u : ℝ ↦ smoothBarrierWeight b α (u • L g))
          (fderiv ℝ (smoothBarrierWeight b α) (s • L g) (L g)) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ u • L g) (L g) s := by
          simpa using (hasDerivAt_id s).smul_const (L g)
        exact ((differentiable_smoothBarrierWeight d hα (s • L g)).hasFDerivAt).comp_hasDerivAt s h1
      have hF'_eq_deriv : F'_int s g = fderiv ℝ (smoothBarrierWeight b α) (s • L g) (L g) :=
        hderiv_s.unique hchain
      rw [hF'_eq_deriv]
      calc ‖fderiv ℝ (smoothBarrierWeight b α) (s • L g) (L g)‖
          ≤ ‖fderiv ℝ (smoothBarrierWeight b α) (s • L g)‖ * ‖L g‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C_fderiv * (‖L‖ * ‖g‖) :=
            mul_le_mul (hC_fderiv (s • L g)) (L.le_opNorm g) (norm_nonneg _) hC_fderiv_nonneg
        _ = bound g := by simp [bound, mul_assoc]
    have h_diff : ∀ᵐ g ∂γ, ∀ s ∈ Metric.ball t (t / 2),
        HasDerivAt (fun u ↦ F_int u g) (F'_int s g) s := by
      refine Filter.Eventually.of_forall fun g s hs ↦ ?_
      have hs_pos : 0 < s := by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hs
        linarith
      exact hasDerivAt_smoothBarrierWeight_smul (b := b) hα (L g) hs_pos
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t (by positivity))
      h_meas h_int h_meas' h_bound hbound_int h_diff).2
  have hZ_pos : 0 < partitionZ b α r A hA t := partitionZ_pos hα A hA t
  have hnegF_deriv : HasDerivAt (fun s ↦ -logPartitionF b α r A hA s)
      (-((∫ g, F'_int t g ∂γ) / partitionZ b α r A hA t)) t :=
    (hZ_deriv.log hZ_pos.ne').neg
  exact hnegF_deriv.congr_deriv (neg_integral_tilted_trace_eq hb hbα hα A hA t)

end Papers.arxiv_2609_16100

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Rafał Martynek, Rafał
   Meller, "Operator-norm Sudakov minoration for Gaussian chaos of order two",
   arXiv:2609.23558 (v2), https://arxiv.org/abs/2609.23558. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Papers.arxiv_2609_23558.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2609_23558.ThinSVD
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Gaussian Shift Inequality and Gaussian Cross-Term Bounds (Lemma 4.1)

This module formalizes the Section 4 Gaussian shift inequality,
support-seminorm setup, and Gaussian cross-term bounds (Lemma 4.1) of `arXiv:2609.23558v2`
under standard Lean axioms:

1. **Gaussian shift Cauchy–Schwarz inequality and Section 4 setup**:
   `stdGaussian_real_vadd_ge`, `supportSup_neg_eq`, `continuous_supportSup_vecMulVec`,
   `integrable_supportSup_vecMulVec`, `opNorm_le_pi_div_two_mul_width`,
   `eq_zero_of_width_eq_zero`, `integrable_supportSup_mul_transpose`, and
   `supportSup_transpose_eq`.
2. **Gaussian cross terms (Lemma 4.1)**:
   `integral_supportSup_mul_transpose_le` and `integral_supportSup_mul_transpose_left_le` over
   `TauCeti.Probability.stdGaussianMatrix`.

## Main declarations

- `Papers.arxiv_2609_23558.stdGaussian_real_vadd_ge`
- `Papers.arxiv_2609_23558.supportSup_neg_eq`
- `Papers.arxiv_2609_23558.continuous_supportSup_vecMulVec`
- `Papers.arxiv_2609_23558.integrable_supportSup_vecMulVec`
- `Papers.arxiv_2609_23558.opNorm_le_pi_div_two_mul_width`
- `Papers.arxiv_2609_23558.eq_zero_of_width_eq_zero`
- `Papers.arxiv_2609_23558.integrable_supportSup_mul_transpose`
- `Papers.arxiv_2609_23558.supportSup_transpose_eq`
- `Papers.arxiv_2609_23558.integral_supportSup_mul_transpose_le`
- `Papers.arxiv_2609_23558.integral_supportSup_mul_transpose_left_le`

## Source correspondence

- `nowy_operator_sudakov_gaussian_chaos.tex`:
  - Section 4 (`\label{sec:covering}`, lines 505–517): support-seminorm and width setup
    (`opNorm_le_pi_div_two_mul_width`, `eq_zero_of_width_eq_zero`).
  - Section 4, Lemma 4.1 (`\label{lem:cross}`, lines 519–551):
    `integral_supportSup_mul_transpose_le`, `integral_supportSup_mul_transpose_left_le`.
  - Section 4 Gaussian likelihood-ratio shift inequality (lines 576–580):
    `stdGaussian_real_vadd_ge`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix RealInnerProductSpace ENNReal NNReal Pointwise

namespace Papers.arxiv_2609_23558

/-! ### 1. Internal Column-Tuple Adapter and Gaussian Shift Cauchy–Schwarz Inequality -/

private def stdGaussianColTuple (r k : ℕ) : Measure (Fin k → EuclideanSpace ℝ (Fin r)) :=
  Measure.pi fun _ : Fin k ↦ stdGaussian (EuclideanSpace ℝ (Fin r))

private lemma stdGaussianColTuple_def (r k : ℕ) :
    stdGaussianColTuple r k =
      Measure.pi fun _ : Fin k ↦ stdGaussian (EuclideanSpace ℝ (Fin r)) := rfl

private instance isProbabilityMeasure_stdGaussianColTuple (r k : ℕ) :
    IsProbabilityMeasure (stdGaussianColTuple r k) := by
  rw [stdGaussianColTuple_def]; infer_instance

private def colsToMatrix {r k : ℕ} (G : Fin k → EuclideanSpace ℝ (Fin r)) :
    Matrix (Fin r) (Fin k) ℝ := Matrix.of fun i l ↦ (G l).ofLp i

private lemma colsToMatrix_def {r k : ℕ} (G : Fin k → EuclideanSpace ℝ (Fin r)) :
    colsToMatrix G = Matrix.of fun i l ↦ (G l).ofLp i := rfl

private lemma colsToMatrix_apply {r k : ℕ} (G : Fin k → EuclideanSpace ℝ (Fin r))
    (i : Fin r) (l : Fin k) : colsToMatrix G i l = (G l).ofLp i := rfl

private lemma colsToMatrix_add {r k : ℕ} (G₁ G₂ : Fin k → EuclideanSpace ℝ (Fin r)) :
    colsToMatrix (G₁ + G₂) = colsToMatrix G₁ + colsToMatrix G₂ := by
  ext i l; simp [colsToMatrix_apply]

private lemma colsToMatrix_smul {r k : ℕ} (c : ℝ) (G : Fin k → EuclideanSpace ℝ (Fin r)) :
    colsToMatrix (c • G) = c • colsToMatrix G := by
  ext i l; simp [colsToMatrix_apply]

private lemma continuous_colsToMatrix (r k : ℕ) :
    Continuous (colsToMatrix (r := r) (k := k)) :=
  continuous_matrix fun i l ↦ by simp only [colsToMatrix_apply]; fun_prop

private lemma colsToMatrix_mul_transpose_eq_sum_vecMulVec {r n k : ℕ}
    (G : Fin k → EuclideanSpace ℝ (Fin r)) (V : Matrix (Fin n) (Fin k) ℝ) :
    colsToMatrix G * Vᵀ = ∑ l : Fin k, Matrix.vecMulVec (G l).ofLp (V.col l) := by
  ext i j; simp only [Matrix.mul_apply, colsToMatrix_apply, Matrix.transpose_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.col_apply]

private lemma continuous_colsToMatrix_mul_const {r k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ) :
    Continuous (fun G : Fin k → EuclideanSpace ℝ (Fin r) ↦ colsToMatrix G * M) :=
  continuous_matrix fun i j ↦ by simp only [Matrix.mul_apply, colsToMatrix_apply]; fun_prop

private lemma mul_vecMulVec_eq {r k n : ℕ} (G : Matrix (Fin r) (Fin k) ℝ)
    (u : Fin k → ℝ) (v : Fin n → ℝ) :
    G * Matrix.vecMulVec u v = Matrix.vecMulVec (G *ᵥ u) v := by
  ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma map_toEuclideanLin_orth {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℝ}
    (hM : Mᵀ * M = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map Mᵀ.toEuclideanLin =
      stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  rw [← multivariateGaussian_zero_one, ← multivariateGaussian_zero_one]
  simpa [Matrix.mul_one, Matrix.transpose_transpose, hM] using
    TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one Mᵀ 0

private def transposeColsMeasEquiv (r k : ℕ) :
    (Fin k → EuclideanSpace ℝ (Fin r)) ≃ᵐ (Fin r → EuclideanSpace ℝ (Fin k)) where
  toFun G i := WithLp.toLp 2 fun l ↦ (G l).ofLp i
  invFun R l := WithLp.toLp 2 fun i ↦ (R i).ofLp l
  left_inv _ := by ext l i; rfl
  right_inv _ := by ext i l; rfl
  measurable_toFun := Measurable.of_eval fun _ ↦ (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun l ↦ (WithLp.measurable_ofLp 2 _).eval.comp (measurable_pi_apply l))
  measurable_invFun := Measurable.of_eval fun _ ↦ (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun i ↦ (WithLp.measurable_ofLp 2 _).eval.comp (measurable_pi_apply i))

private def piToCols (r k : ℕ) (x : Fin k × Fin r → ℝ) : Fin k → EuclideanSpace ℝ (Fin r) :=
  fun l ↦ WithLp.toLp 2 fun i ↦ x (l, i)

private lemma measurable_piToCols (r k : ℕ) : Measurable (piToCols r k) :=
  Measurable.of_eval fun l ↦ (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun i ↦ measurable_pi_apply (l, i))

private lemma map_pi_prod_to_stdGaussianColTuple (r k : ℕ) :
    (Measure.pi fun _ : Fin k × Fin r ↦ gaussianReal 0 1).map (piToCols r k) =
      stdGaussianColTuple r k := by
  let eSig := MeasurableEquiv.piCongrLeft (fun _ : (_ : Fin k) × Fin r ↦ ℝ)
    (Equiv.sigmaEquivProd (Fin k) (Fin r)).symm
  let eCur := MeasurableEquiv.piCurry (fun (_ : Fin k) (_ : Fin r) ↦ ℝ)
  let toEucl : (Fin k → Fin r → ℝ) → (Fin k → EuclideanSpace ℝ (Fin r)) :=
    fun f l ↦ WithLp.toLp 2 (f l)
  have htoEucl : Measurable toEucl :=
    Measurable.of_eval fun l ↦ (WithLp.measurable_toLp 2 _).comp (measurable_pi_apply l)
  rw [show piToCols r k = toEucl ∘ (eCur ∘ eSig) from by ext x l; rfl,
    ← Measure.map_map htoEucl (eCur.measurable.comp eSig.measurable),
    ← Measure.map_map eCur.measurable eSig.measurable,
    (measurePreserving_piCongrLeft (fun _ ↦ gaussianReal 0 1)
      (Equiv.sigmaEquivProd (Fin k) (Fin r)).symm).map_eq,
    (TauCeti.measurePreserving_piCurry (fun (_ : Fin k) (_ : Fin r) ↦ gaussianReal 0 1)).map_eq,
    stdGaussianColTuple_def]
  refine Measure.ext_pi fun s hs ↦ ?_
  rw [Measure.map_apply htoEucl (MeasurableSet.univ_pi hs),
    show toEucl ⁻¹' Set.univ.pi s = Set.univ.pi fun l ↦ (WithLp.toLp 2) ⁻¹' s l from by
      ext f; simp [toEucl, Set.mem_pi], Measure.pi_pi, Measure.pi_pi]
  exact Finset.prod_congr rfl fun l _ ↦ by
    rw [← map_pi_eq_stdGaussian, Measure.map_apply (WithLp.measurable_toLp 2 _) (hs l)]

private def colsToMatrixMeasEquiv (r k : ℕ) :
    (Fin k → EuclideanSpace ℝ (Fin r)) ≃ᵐ Matrix (Fin r) (Fin k) ℝ where
  toFun := colsToMatrix
  invFun G l := WithLp.toLp 2 fun i ↦ G i l
  left_inv _ := by ext l i; rfl
  right_inv _ := by ext i l; rfl
  measurable_toFun := (continuous_colsToMatrix r k).measurable
  measurable_invFun := Measurable.of_eval fun l ↦ (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun i ↦ Matrix.measurable_apply (i := i) (j := l))

private lemma measurePreserving_colsToMatrix (r k : ℕ) :
    MeasurePreserving (colsToMatrix (r := r) (k := k)) (stdGaussianColTuple r k)
      (TauCeti.Probability.stdGaussianMatrix r k) := by
  refine ⟨(continuous_colsToMatrix r k).measurable, ?_⟩
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin r × Fin k ↦ ℝ)
    (Equiv.prodComm (Fin k) (Fin r))
  have hcomp : (fun x : Fin r × Fin k → ℝ ↦ Matrix.of fun i j ↦ x (i, j)) ∘ e =
      colsToMatrix ∘ piToCols r k := by
    ext x i l; rfl
  have hmp := (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix r k).comp
    (measurePreserving_piCongrLeft (fun _ ↦ gaussianReal 0 1) (Equiv.prodComm (Fin k) (Fin r)))
  rw [← map_pi_prod_to_stdGaussianColTuple r k,
    Measure.map_map (continuous_colsToMatrix r k).measurable (measurable_piToCols r k),
    ← hcomp]
  exact hmp.map_eq

private lemma map_transposeCols_stdGaussianColTuple (r k : ℕ) :
    (stdGaussianColTuple r k).map (transposeColsMeasEquiv r k) = stdGaussianColTuple k r := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin r × Fin k ↦ ℝ) (Equiv.prodComm (Fin k) (Fin r))
  rw [← map_pi_prod_to_stdGaussianColTuple r k,
    Measure.map_map (transposeColsMeasEquiv r k).measurable (measurable_piToCols r k),
    show transposeColsMeasEquiv r k ∘ piToCols r k = piToCols k r ∘ e from by ext x i l; rfl,
    ← Measure.map_map (measurable_piToCols k r) e.measurable,
    (measurePreserving_piCongrLeft (fun _ ↦ gaussianReal 0 1)
      (Equiv.prodComm (Fin k) (Fin r))).map_eq,
    map_pi_prod_to_stdGaussianColTuple k r]

private lemma map_colsToMatrix_mul_right_of_transpose_mul_self {r k m : ℕ}
    {M : Matrix (Fin k) (Fin m) ℝ} (hM : Mᵀ * M = 1) :
    (stdGaussianColTuple r k).map (fun G ↦ colsToMatrix G * M) =
      (stdGaussianColTuple r m).map colsToMatrix := by
  let ψ : (Fin r → EuclideanSpace ℝ (Fin k)) → (Fin r → EuclideanSpace ℝ (Fin m)) :=
    fun R i ↦ Mᵀ.toEuclideanLin (R i)
  have hψ_meas : Measurable ψ := Measurable.of_eval fun i ↦
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap Mᵀ).continuous.measurable.comp
      (measurable_pi_apply i)
  have hψ_map : (stdGaussianColTuple k r).map ψ = stdGaussianColTuple m r := by
    rw [stdGaussianColTuple_def, stdGaussianColTuple_def]; refine Measure.ext_pi fun s hs ↦ ?_
    rw [Measure.map_apply hψ_meas (MeasurableSet.univ_pi hs),
      show ψ ⁻¹' (Set.univ.pi s) = Set.univ.pi fun i ↦ Mᵀ.toEuclideanLin ⁻¹' s i from by
        ext R; simp [ψ, Set.mem_pi], Measure.pi_pi, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← map_toEuclideanLin_orth hM, Measure.map_apply
        (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap Mᵀ).continuous.measurable
        (hs i)]
  have hsymm_map : (stdGaussianColTuple m r).map (transposeColsMeasEquiv r m).symm =
      stdGaussianColTuple r m := by
    rw [← map_transposeCols_stdGaussianColTuple r m,
      Measure.map_map (transposeColsMeasEquiv r m).symm.measurable
        (transposeColsMeasEquiv r m).measurable]; simp
  rw [show (fun G : Fin k → EuclideanSpace ℝ (Fin r) ↦ colsToMatrix G * M) =
        colsToMatrix ∘ ((transposeColsMeasEquiv r m).symm ∘ ψ ∘ transposeColsMeasEquiv r k) from by
      ext G i j; simp only [Matrix.mul_apply, colsToMatrix_apply, transposeColsMeasEquiv, ψ,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply]; exact Finset.sum_congr rfl fun l _ ↦
          mul_comm _ _,
    ← Measure.map_map (continuous_colsToMatrix r m).measurable
      ((transposeColsMeasEquiv r m).symm.measurable.comp
        (hψ_meas.comp (transposeColsMeasEquiv r k).measurable)),
    ← Measure.map_map (transposeColsMeasEquiv r m).symm.measurable
      (hψ_meas.comp (transposeColsMeasEquiv r k).measurable),
    ← Measure.map_map hψ_meas (transposeColsMeasEquiv r k).measurable,
    map_transposeCols_stdGaussianColTuple r k, hψ_map, hsymm_map]

private lemma map_colsToMatrix_mulVec_of_norm_eq_one {r k : ℕ}
    {u : EuclideanSpace ℝ (Fin k)} (hu : ‖u‖ = 1) :
    (stdGaussianColTuple r k).map (fun G ↦ WithLp.toLp 2 (colsToMatrix G *ᵥ u.ofLp)) =
      stdGaussian (EuclideanSpace ℝ (Fin r)) := by
  let M : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun l _ ↦ u.ofLp l
  have hM : Mᵀ * M = 1 := by
    ext i j; fin_cases i; fin_cases j
    have h2 := congrArg (· ^ 2) hu; rw [EuclideanSpace.real_norm_sq_eq] at h2
    simpa [Matrix.mul_apply, M, sq, Real.norm_eq_abs, sq_abs] using h2
  let φ : Matrix (Fin r) (Fin 1) ℝ → EuclideanSpace ℝ (Fin r) :=
    fun X ↦ WithLp.toLp 2 fun i ↦ X i 0
  have hφ_meas : Measurable φ :=
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ (measurable_pi_apply i).eval)
  rw [show (fun G ↦ WithLp.toLp 2 (colsToMatrix G *ᵥ u.ofLp)) =
        φ ∘ (fun G ↦ colsToMatrix G * M) from by
      ext G i; simp [φ, M, Matrix.mulVec, dotProduct, Matrix.mul_apply],
    ← Measure.map_map hφ_meas (continuous_colsToMatrix_mul_const M).measurable,
    map_colsToMatrix_mul_right_of_transpose_mul_self hM,
    Measure.map_map hφ_meas (continuous_colsToMatrix r 1).measurable,
    show φ ∘ colsToMatrix = fun G : Fin 1 → EuclideanSpace ℝ (Fin r) ↦ G 0 from rfl,
    stdGaussianColTuple_def]
  exact (measurePreserving_eval
    (fun _ : Fin 1 ↦ stdGaussian (EuclideanSpace ℝ (Fin r))) 0).map_eq

private lemma measurable_finAppend (r m : ℕ) :
    Measurable (fun p : (Fin m → EuclideanSpace ℝ (Fin r)) ×
      (Fin m → EuclideanSpace ℝ (Fin r)) ↦ Fin.append p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · convert (measurable_pi_apply j).comp measurable_fst using 1; ext p; simp [Fin.append_left]
  · convert (measurable_pi_apply j).comp measurable_snd using 1
    ext p; rw [Fin.append_right]; rfl

private lemma map_append_stdGaussianColTuple (r m : ℕ) :
    ((stdGaussianColTuple r m).prod (stdGaussianColTuple r m)).map
      (fun p : (Fin m → EuclideanSpace ℝ (Fin r)) × (Fin m → EuclideanSpace ℝ (Fin r)) ↦
        Fin.append p.1 p.2) =
      stdGaussianColTuple r (m + m) := by
  rw [stdGaussianColTuple_def]; refine Measure.ext_pi fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_finAppend r m) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin m → EuclideanSpace ℝ (Fin r)) × (Fin m → EuclideanSpace ℝ (Fin r)) ↦
        Fin.append p.1 p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun j : Fin m ↦ s (Fin.castAdd m j)) ×ˢ
        (Set.univ.pi fun j : Fin m ↦ s (Fin.natAdd m j)) := by
    ext p; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
    · have hj := h (Fin.castAdd m j); rwa [Fin.append_left] at hj
    · have hj := h (Fin.natAdd m j); rwa [Fin.append_right] at hj
    · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · rw [Fin.append_left]; exact h1 j
      · rw [Fin.append_right]; exact h2 j
  rw [hpre, Measure.prod_prod, stdGaussianColTuple_def, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi,
    Fin.prod_univ_add (fun i ↦ stdGaussian (EuclideanSpace ℝ (Fin r)) (s i))]

/-- **Gaussian shift Cauchy–Schwarz inequality**: for any finite-dimensional real inner product
space `E`, any measurable set `A ⊆ E`, and any shift `z : E`,
`γ(z +ᵥ A) ≥ γ(A)^2 * exp(-‖z‖^2)` under `γ = stdGaussian E`. -/
theorem stdGaussian_real_vadd_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : Set E} (hA : MeasurableSet A) (z : E) :
    (stdGaussian E).real A ^ 2 * Real.exp (-‖z‖ ^ 2) ≤ (stdGaussian E).real (z +ᵥ A) := by
  let γ : Measure E := stdGaussian E
  have hAz_eq : z +ᵥ A = {x : E | x - z ∈ A} := by
    ext x; simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx ↦ ⟨x - z, hx, add_sub_cancel z x⟩⟩
  have hAz_meas : MeasurableSet (z +ᵥ A) :=
    hAz_eq ▸ hA.preimage (measurable_id.sub measurable_const)
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  let dens : E → ℝ := fun x ↦ c * Real.exp (-‖x‖ ^ 2 / 2)
  have hγ_dens : γ = volume.withDensity fun x ↦ ENNReal.ofReal (dens x) :=
    TauCeti.Probability.stdGaussian_eq_withDensity_norm E
  have hreal_eq : ∀ {S : Set E}, MeasurableSet S → γ.real S = ∫ x in S, dens x ∂volume := by
    intro S hS; rw [measureReal_def, hγ_dens, withDensity_apply _ hS,
      ← integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun x ↦ mul_nonneg hc_pos.le (Real.exp_pos _).le) (by fun_prop)]
  let lr : E → ℝ := fun x ↦ Real.exp (⟪x, z⟫ - ‖z‖ ^ 2 / 2)
  have hlr_id : ∀ x : E, dens (x - z) = lr x * dens x := fun x ↦ by
    have hnorm : ‖x - z‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, z⟫ + ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm z x]; ring
    change c * Real.exp (-‖x - z‖ ^ 2 / 2) =
      Real.exp (⟪x, z⟫ - ‖z‖ ^ 2 / 2) * (c * Real.exp (-‖x‖ ^ 2 / 2))
    rw [hnorm, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
  have hγA_eq : γ.real A = ∫ x in z +ᵥ A, lr x ∂γ := by
    have htrans : (∫ y in A, dens y ∂volume) = ∫ x in z +ᵥ A, dens (x - z) ∂volume := by
      rw [← integral_indicator hA, ← integral_indicator hAz_meas,
        ← integral_add_right_eq_self (fun x ↦ (z +ᵥ A).indicator (fun y ↦ dens (y - z)) x) z]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ A
      · have hyz : y + z ∈ z +ᵥ A := ⟨y, hy, add_comm z y⟩; simp [hy, hyz]
      · have hyz : y + z ∉ z +ᵥ A := fun h ↦ hy (by
          rw [hAz_eq] at h; simpa [add_sub_cancel_right] using h)
        simp [hy, hyz]
    have hwd : (∫ x in z +ᵥ A, lr x ∂γ) = ∫ x in z +ᵥ A, lr x * dens x ∂volume := by
      rw [hγ_dens, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) lr hAz_meas]
      refine setIntegral_congr_fun hAz_meas fun x _ ↦ ?_
      rw [ENNReal.toReal_ofReal (mul_nonneg hc_pos.le (Real.exp_pos _).le), smul_eq_mul, mul_comm]
    rw [hreal_eq hA, htrans, hwd]; exact setIntegral_congr_fun hAz_meas fun x _ ↦ hlr_id x
  by_cases hp0 : γ.real (z +ᵥ A) = 0
  · have hvol0 : volume (z +ᵥ A) = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hp0
      rcases hp0 with h0 | htop
      · rw [hγ_dens, withDensity_apply _ hAz_meas, lintegral_eq_zero_iff (by fun_prop)] at h0
        have hae : ∀ᵐ x ∂(volume.restrict (z +ᵥ A)), False := by
          filter_upwards [h0] with x hx
          exact absurd hx (ENNReal.ofReal_pos.mpr (mul_pos hc_pos (Real.exp_pos _))).ne'
        simpa [Measure.restrict_eq_zero] using ae_iff.mp hae
      · exact absurd htop (measure_ne_top _ _)
    have hvolA0 : volume A = 0 := by rwa [MeasureTheory.measure_vadd volume z A] at hvol0
    have hγA0 : γ.real A = 0 := by
      rw [measureReal_def, hγ_dens, withDensity_apply _ hA, Measure.restrict_eq_zero.mpr hvolA0]
      simp
    rw [hγA0, hp0]; simp
  · have hp_pos : 0 < γ.real (z +ᵥ A) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
    let L : StrongDual ℝ E := innerSL ℝ z
    have hexp_int : ∀ (a b : ℝ), Integrable (fun x : E ↦ Real.exp (a * ⟪x, z⟫ + b)) γ := fun a b ↦
      ((by rw [IsGaussian.integrableExpSet_dual (μ := γ) L]; exact Set.mem_univ a :
        a ∈ integrableExpSet L γ).const_mul (Real.exp b)).congr (Eventually.of_forall fun x ↦ by
        dsimp only [L, innerSL_apply_apply]
        rw [real_inner_comm z x, ← Real.exp_add]; congr 1; ring)
    have hmgf : (∫ x, Real.exp (2 * ⟪x, z⟫ - ‖z‖ ^ 2) ∂γ) = Real.exp (‖z‖ ^ 2) := by
      have hsplit : (fun x : E ↦ Real.exp (2 * ⟪x, z⟫ - ‖z‖ ^ 2)) =
          fun x ↦ Real.exp (-‖z‖ ^ 2) * Real.exp (2 * L x) := by
        ext x; dsimp only [L, innerSL_apply_apply]; rw [real_inner_comm z x, ← Real.exp_add]
        congr 1; ring
      rw [hsplit, integral_const_mul]; change Real.exp (-‖z‖ ^ 2) * mgf L γ 2 = Real.exp (‖z‖ ^ 2)
      rw [IsGaussian.mgf_dual L 2, integral_strongDual_stdGaussian,
        ProbabilityTheory.variance_dual_stdGaussian, innerSL_apply_norm ℝ z, ← Real.exp_add]
      congr 1; ring
    have hint_lr2 : Integrable (fun x : E ↦ lr x ^ 2) γ :=
      (hexp_int 2 (-‖z‖ ^ 2)).congr (Eventually.of_forall fun x ↦ by
        dsimp only [lr]; rw [← Real.exp_nat_mul]; congr 1; ring)
    have hint_lr : Integrable lr γ :=
      (hexp_int 1 (-‖z‖ ^ 2 / 2)).congr (Eventually.of_forall fun x ↦ by
        dsimp only [lr]; congr 1; ring)
    let t : ℝ := γ.real A / γ.real (z +ᵥ A)
    have hconst_int : IntegrableOn (fun _ : E ↦ t ^ 2) (z +ᵥ A) γ :=
      integrableOn_const (hs := measure_ne_top _ _)
    have hmono := setIntegral_mono_on ((hint_lr.integrableOn.const_mul (2 * t)).sub hconst_int)
      hint_lr2.integrableOn hAz_meas fun x _ ↦ by
        dsimp only [Pi.sub_apply]; nlinarith [sq_nonneg (t - lr x)]
    dsimp only [Pi.sub_apply] at hmono
    rw [integral_sub (hint_lr.integrableOn.const_mul (2 * t)) hconst_int,
      integral_const_mul, ← hγA_eq, setIntegral_const, smul_eq_mul, mul_comm (γ.real (z +ᵥ A)),
      show 2 * t * γ.real A - t ^ 2 * γ.real (z +ᵥ A) = γ.real A ^ 2 / γ.real (z +ᵥ A) by
        dsimp only [t]; field_simp [hp_pos.ne']; ring] at hmono
    have hrhs_le : (∫ x in z +ᵥ A, lr x ^ 2 ∂γ) ≤ Real.exp (‖z‖ ^ 2) :=
      (setIntegral_le_integral hint_lr2 (Eventually.of_forall fun x ↦ sq_nonneg (lr x))).trans_eq
        (by rw [show (fun x : E ↦ lr x ^ 2) = fun x ↦ Real.exp (2 * ⟪x, z⟫ - ‖z‖ ^ 2) from by
          ext x; dsimp only [lr]; rw [← Real.exp_nat_mul]; congr 1; ring, hmgf])
    have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hp_pos).mp (hmono.trans hrhs_le))
      (Real.exp_pos (-‖z‖ ^ 2)).le
    calc γ.real A ^ 2 * Real.exp (-‖z‖ ^ 2)
        = Real.exp (-‖z‖ ^ 2) * γ.real A ^ 2 := mul_comm _ _
      _ ≤ Real.exp (-‖z‖ ^ 2) * (Real.exp (‖z‖ ^ 2) * γ.real (z +ᵥ A)) := hmul
      _ = γ.real (z +ᵥ A) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-! ### 2. Gaussian Cross Terms (Lemma 4.1) -/

theorem supportSup_neg_eq {r n : ℕ} {K : Set (Matrix (Fin r) (Fin n) ℝ)}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) (hK_sym : ∀ A ∈ K, -A ∈ K)
    (X : Matrix (Fin r) (Fin n) ℝ) : supportSup K (-X) = supportSup K X := by
  simpa [neg_one_smul] using supportSup_smul hK_ne hK_cpt hK_sym (-1 : ℝ) X

theorem continuous_supportSup_vecMulVec {r n : ℕ}
    {K : Set (Matrix (Fin r) (Fin n) ℝ)} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_sym : ∀ A ∈ K, -A ∈ K) :
    Continuous (fun gh : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ↦
      supportSup K (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp)) :=
  (continuous_supportSup hK_ne hK_cpt hK_sym).comp
    (continuous_matrix fun i j ↦ by simp only [Matrix.vecMulVec_apply]; fun_prop)

private lemma integrable_norm_eval_stdGaussianColTuple {r k : ℕ} (l : Fin k) :
    Integrable (fun G : Fin k → EuclideanSpace ℝ (Fin r) ↦ ‖G l‖) (stdGaussianColTuple r k) :=
  (measurePreserving_eval (fun _ : Fin k ↦ stdGaussian (EuclideanSpace ℝ (Fin r))) l)
    |>.integrable_comp (by fun_prop) |>.mpr
      (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ (Fin r)))).norm

private lemma integrable_pow_gaussianReal (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 1) := by
  have ha : ∀ c : ℝ, c ∈ integrableExpSet (ContinuousLinearMap.id ℝ ℝ) (gaussianReal 0 1) :=
    fun c ↦ by
      rw [IsGaussian.integrableExpSet_dual (μ := gaussianReal 0 1)
        (ContinuousLinearMap.id ℝ ℝ) measurable_id.aemeasurable]; exact Set.mem_univ c
  refine (((ha 1).add (ha (-1))).const_mul (k.factorial : ℝ)).mono' (by fun_prop)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, Pi.add_apply]
  have hpow_le : |x| ^ k ≤ Real.exp |x| * (k.factorial : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp <|
      (Finset.single_le_sum (f := fun i ↦ |x| ^ i / (i.factorial : ℝ)) (fun i _ ↦ by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
        (Real.sum_le_exp_of_nonneg (abs_nonneg x) (k + 1))
  have hexp_abs : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
  have h1 : (ContinuousLinearMap.id ℝ ℝ x) = x := rfl
  simp only [h1, one_mul, neg_mul] at *; nlinarith

private lemma integrable_abs_eval_pi_gaussianReal {m : ℕ} (j : Fin m) :
    Integrable (fun ξ : Fin m → ℝ ↦ |ξ j|) (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) :=
  (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) j)
    |>.integrable_comp (by fun_prop) |>.mpr
      (IsGaussian.integrable_id (μ := gaussianReal 0 1)).norm

private lemma integrable_pow_pi_gaussianReal {m : ℕ} (l : Fin m) (k : ℕ) :
    Integrable (fun ξ : Fin m → ℝ ↦ ξ l ^ k) (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) :=
  (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) l)
    |>.integrable_comp (continuous_pow k).aestronglyMeasurable
    |>.mpr (integrable_pow_gaussianReal k)

private lemma integral_sq_pi_gaussianReal {m : ℕ} (l : Fin m) :
    (∫ ξ : Fin m → ℝ, ξ l ^ 2 ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)) = 1 := by
  have hi := integral_map (μ := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
    (measurable_pi_apply l).aemeasurable (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  rw [(measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) l).map_eq] at hi
  rw [← hi]; simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1

private lemma integral_four_pi_gaussianReal {m : ℕ} (l : Fin m) :
    (∫ ξ : Fin m → ℝ, ξ l ^ 4 ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)) = 3 := by
  have hi := integral_map (μ := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
    (measurable_pi_apply l).aemeasurable (f := fun x : ℝ ↦ x ^ 4) (by fun_prop)
  rw [(measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) l).map_eq] at hi
  rw [← hi]; simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1

section OpNormHelpers
open scoped Matrix.Norms.L2Operator

private lemma exists_entry_bound_of_isCompact {r n : ℕ}
    {K : Set (Matrix (Fin r) (Fin n) ℝ)} (hK_cpt : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ A ∈ K, ∀ (i : Fin r) (j : Fin n), |A i j| ≤ R := by
  obtain ⟨R₀, hR₀⟩ := hK_cpt.isBounded.subset_closedBall (0 : Matrix (Fin r) (Fin n) ℝ)
  exact ⟨max R₀ 0, le_max_right R₀ 0, fun A hA i j ↦ (Matrix.norm_apply_le_l2_opNorm A i j).trans
    ((dist_zero_right A ▸ Metric.mem_closedBall.mp (hR₀ hA)).trans (le_max_left _ _))⟩

end OpNormHelpers

theorem integrable_supportSup_vecMulVec {r n : ℕ}
    {K : Set (Matrix (Fin r) (Fin n) ℝ)} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_sym : ∀ A ∈ K, -A ∈ K) :
    Integrable (fun gh : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ↦
      supportSup K (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp)) (stdGaussianPair r n) := by
  obtain ⟨R, hR_nn, hR⟩ := exists_entry_bound_of_isCompact hK_cpt
  rw [stdGaussianPair_def]
  refine (((IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ (Fin r)))).norm.const_mul
    (R * (r : ℝ) * (n : ℝ))).mul_prod
    (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))).norm).mono'
    (continuous_supportSup_vecMulVec hK_ne hK_cpt hK_sym).aestronglyMeasurable
    (Eventually.of_forall fun gh ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (supportSup_nonneg hK_ne hK_cpt hK_sym _), supportSup_def]
  refine csSup_le (hK_ne.image _) ?_; rintro _ ⟨A, hA, rfl⟩; dsimp only
  rw [frobeniusBilin_apply]
  calc ∑ i : Fin r, ∑ j : Fin n, A i j * Matrix.vecMulVec gh.1.ofLp gh.2.ofLp i j
      ≤ ∑ i : Fin r, ∑ j : Fin n, R * (‖gh.1‖ * ‖gh.2‖) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans <| by
          rw [abs_mul, Matrix.vecMulVec_apply, abs_mul]
          exact mul_le_mul (hR A hA i j)
            (mul_le_mul (PiLp.norm_apply_le gh.1 i) (PiLp.norm_apply_le gh.2 j)
              (abs_nonneg _) (norm_nonneg _)) (by positivity) hR_nn
    _ = R * (r : ℝ) * (n : ℝ) * ‖gh.1‖ * ‖gh.2‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

section OpNormWidth
open scoped Matrix.Norms.L2Operator

theorem opNorm_le_pi_div_two_mul_width {r n : ℕ}
    {K : Set (Matrix (Fin r) (Fin n) ℝ)} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_sym : ∀ A ∈ K, -A ∈ K) {B : Matrix (Fin r) (Fin n) ℝ} (hB : B ∈ K) :
    ‖B‖ ≤ (Real.pi / 2) *
      ∫ gh, supportSup K (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp) ∂(stdGaussianPair r n) := by
  have hop := two_div_pi_mul_opNorm_le_integral_abs_bilinearForm B
  have hint_le := integral_mono (integrable_abs_bilinearForm B)
    (integrable_supportSup_vecMulVec hK_ne hK_cpt hK_sym) fun gh ↦ by
      rw [bilinearForm_eq_frobeniusBilin_vecMulVec]
      exact abs_frobeniusBilin_le_supportSup hK_cpt hK_sym hB _
  calc ‖B‖ = (Real.pi / 2) * ((2 / Real.pi) * ‖B‖) := by field_simp [Real.pi_pos.ne']
    _ ≤ (Real.pi / 2) *
          ∫ gh, supportSup K (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp) ∂(stdGaussianPair r n) :=
        mul_le_mul_of_nonneg_left (hop.trans hint_le) (by positivity)

theorem eq_zero_of_width_eq_zero {r n : ℕ}
    {K : Set (Matrix (Fin r) (Fin n) ℝ)} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_sym : ∀ A ∈ K, -A ∈ K)
    (hW0 : (∫ gh, supportSup K (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp)
      ∂(stdGaussianPair r n)) = 0)
    {B : Matrix (Fin r) (Fin n) ℝ} (hB : B ∈ K) : B = 0 := by
  have hop := opNorm_le_pi_div_two_mul_width hK_ne hK_cpt hK_sym hB
  rw [hW0, mul_zero] at hop
  ext i j; simpa using (Matrix.norm_apply_le_l2_opNorm B i j).trans hop

end OpNormWidth

private lemma cauchy_schwarz_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {a b : Ω → ℝ}
    (ha2 : Integrable (fun ω ↦ a ω ^ 2) μ) (hb2 : Integrable (fun ω ↦ b ω ^ 2) μ)
    (hab : Integrable (fun ω ↦ a ω * b ω) μ) :
    (∫ ω, a ω * b ω ∂μ) ^ 2 ≤ (∫ ω, a ω ^ 2 ∂μ) * (∫ ω, b ω ^ 2 ∂μ) := by
  let A := ∫ ω, a ω ^ 2 ∂μ; let B := ∫ ω, b ω ^ 2 ∂μ; let C := ∫ ω, a ω * b ω ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have h0 : (0 : ℝ) ≤ ∫ ω, ((t ^ 2 * a ω ^ 2 - 2 * t * (a ω * b ω)) + b ω ^ 2) ∂μ :=
      integral_nonneg fun ω ↦ by
        change 0 ≤ t ^ 2 * a ω ^ 2 - 2 * t * (a ω * b ω) + b ω ^ 2
        nlinarith [sq_nonneg (t * a ω - b ω)]
    have h1 := integral_add ((ha2.const_mul (t ^ 2)).sub (hab.const_mul (2 * t))) hb2
    have h2 := integral_sub (ha2.const_mul (t ^ 2)) (hab.const_mul (2 * t))
    dsimp only [Pi.sub_apply] at h1; rw [integral_const_mul, integral_const_mul] at h2
    change 0 ≤ t ^ 2 * A - 2 * t * C + B; linarith [h0, h1, h2]
  by_cases hA0 : A = 0
  · by_contra hC
    have hC_ne : C ≠ 0 := fun h ↦ hC <| by
      change C ^ 2 ≤ A * B; rw [h]; norm_num
      exact mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    have h := hquad ((B + 1) / (2 * C)); rw [hA0, mul_zero, zero_sub] at h
    have hcancel : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hC_ne]
    linarith
  · have hA_pos : 0 < A := lt_of_le_of_ne (integral_nonneg fun ω ↦ sq_nonneg (a ω)) (Ne.symm hA0)
    have h := hquad (C / A)
    have hcancel : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hcancel] at h; exact ((div_le_iff₀ hA_pos).mp (sub_nonneg.mp h)).trans_eq (mul_comm B A)

private lemma weighted_singular_lower_bound {m : ℕ} (σ : Fin m → ℝ)
    (_hσ_nn : ∀ l, 0 ≤ σ l) (hσ_sum : ∑ l : Fin m, σ l ^ 2 ≤ 1)
    {j : Fin m} (hσj_pos : 0 < σ j) :
    (1 / Real.sqrt 3 : ℝ) ≤
      ∫ ξ : Fin m → ℝ, ξ j ^ 2 / Real.sqrt (∑ l : Fin m, σ l ^ 2 * ξ l ^ 2)
        ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  let γm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let S : (Fin m → ℝ) → ℝ := fun ξ ↦ ∑ l : Fin m, σ l ^ 2 * ξ l ^ 2
  have hS_nn : ∀ ξ, 0 ≤ S ξ := fun ξ ↦ Finset.sum_nonneg fun l _ ↦ by positivity
  have hS_cont : Continuous S := by dsimp only [S]; fun_prop
  have hS_pos_ae : ∀ᵐ ξ ∂γm, 0 < S ξ := by
    have hzero : γm {ξ : Fin m → ℝ | ξ j = 0} = 0 := by
      change γm ((fun ξ : Fin m → ℝ ↦ ξ j) ⁻¹' {0}) = 0
      rw [← Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton 0),
        (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) j).map_eq]
      exact (nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero).measure_singleton 0
    rw [ae_iff]; simp only [not_lt]
    refine measure_mono_null (fun ξ (hξ : S ξ ≤ 0) ↦ ?_) hzero
    by_contra hne
    have hterm : 0 < σ j ^ 2 * ξ j ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hσj_pos.ne') (sq_pos_of_ne_zero hne)
    linarith [Finset.single_le_sum (f := fun l ↦ σ l ^ 2 * ξ l ^ 2)
      (fun l _ ↦ by positivity) (Finset.mem_univ j)]
  have hratio_int : Integrable (fun ξ : Fin m → ℝ ↦ ξ j ^ 2 / Real.sqrt (S ξ)) γm := by
    refine ((integrable_abs_eval_pi_gaussianReal j).div_const (σ j)).mono'
      ((measurable_pi_apply j).pow_const 2 |>.div (hS_cont.measurable.sqrt)).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))]
    by_cases hξj : ξ j = 0
    · simp [hξj]
    · have hsqrt_ge : σ j * |ξ j| ≤ Real.sqrt (S ξ) := by
        calc σ j * |ξ j| = Real.sqrt ((σ j * |ξ j|) ^ 2) :=
              (Real.sqrt_sq (mul_nonneg hσj_pos.le (abs_nonneg _))).symm
          _ = Real.sqrt (σ j ^ 2 * ξ j ^ 2) := by rw [mul_pow, sq_abs]
          _ ≤ Real.sqrt (S ξ) := Real.sqrt_le_sqrt (Finset.single_le_sum
              (f := fun l ↦ σ l ^ 2 * ξ l ^ 2) (fun l _ ↦ by positivity) (Finset.mem_univ j))
      calc ξ j ^ 2 / Real.sqrt (S ξ) ≤ ξ j ^ 2 / (σ j * |ξ j|) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hσj_pos (abs_pos.mpr hξj)) hsqrt_ge
        _ = |ξ j| / σ j := by
            rw [← sq_abs (ξ j), sq]; field_simp [hσj_pos.ne', (abs_pos.mpr hξj).ne']
  have hprod_int : Integrable (fun ξ : Fin m → ℝ ↦ ξ j ^ 2 * Real.sqrt (S ξ)) γm :=
    ((integrable_pow_pi_gaussianReal j 4).add (integrable_finsetSum Finset.univ fun l _ ↦
      (integrable_pow_pi_gaussianReal l 2).const_mul (σ l ^ 2))).mono'
      (((measurable_pi_apply j).pow_const 2).mul (hS_cont.measurable.sqrt)).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)),
          Pi.add_apply]
        nlinarith [sq_nonneg (ξ j ^ 2 - Real.sqrt (S ξ)), Real.sq_sqrt (hS_nn ξ)])
  have hpair_int : ∀ l : Fin m, Integrable (fun ξ : Fin m → ℝ ↦ ξ j ^ 2 * ξ l ^ 2) γm := fun l ↦
    ((integrable_pow_pi_gaussianReal j 4).add (integrable_pow_pi_gaussianReal l 4)).mono'
      (((measurable_pi_apply j).pow_const 2).mul
        ((measurable_pi_apply l).pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), Pi.add_apply]
        nlinarith [sq_nonneg (ξ j ^ 2 - ξ l ^ 2)])
  have hS_expand : (fun ξ : Fin m → ℝ ↦ ξ j ^ 2 * S ξ) =
      fun ξ ↦ ∑ l : Fin m, σ l ^ 2 * (ξ j ^ 2 * ξ l ^ 2) := by
    ext ξ; dsimp only [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hξ2S_int : Integrable (fun ξ : Fin m → ℝ ↦ ξ j ^ 2 * S ξ) γm := by
    rw [hS_expand]
    exact integrable_finsetSum Finset.univ fun l _ ↦ (hpair_int l).const_mul (σ l ^ 2)
  have hrpow4_sq : ∀ ξ : Fin m → ℝ, (S ξ ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (S ξ) := fun ξ ↦ by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hS_nn ξ),
      show ((1 : ℝ) / 4) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have ha₁_sq : (fun ξ ↦ (|ξ j| / S ξ ^ ((1 : ℝ) / 4)) ^ 2) =
      fun ξ ↦ ξ j ^ 2 / Real.sqrt (S ξ) := by ext ξ; rw [div_pow, sq_abs, hrpow4_sq]
  have hb₁_sq : (fun ξ ↦ (|ξ j| * S ξ ^ ((1 : ℝ) / 4)) ^ 2) =
      fun ξ ↦ ξ j ^ 2 * Real.sqrt (S ξ) := by
    ext ξ; rw [mul_pow, sq_abs, hrpow4_sq]
  have ha₁b₁ : (fun ξ ↦ (|ξ j| / S ξ ^ ((1 : ℝ) / 4)) * (|ξ j| * S ξ ^ ((1 : ℝ) / 4))) =ᵐ[γm]
      fun ξ ↦ ξ j ^ 2 := by
    filter_upwards [hS_pos_ae] with ξ hSpos
    rw [div_mul_eq_mul_div, ← mul_assoc,
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hSpos _).ne', ← sq, sq_abs]
  have hcs1 := cauchy_schwarz_prob γm (ha₁_sq ▸ hratio_int) (hb₁_sq ▸ hprod_int)
    ((integrable_pow_pi_gaussianReal j 2).congr ha₁b₁.symm)
  rw [integral_congr_ae ha₁b₁, ha₁_sq, hb₁_sq, integral_sq_pi_gaussianReal j, one_pow] at hcs1
  have hcs2 := cauchy_schwarz_prob γm (a := fun ξ ↦ |ξ j|) (b := fun ξ ↦ |ξ j| * Real.sqrt (S ξ))
    ((integrable_pow_pi_gaussianReal j 2).congr (Eventually.of_forall fun ξ ↦ (sq_abs (ξ j)).symm))
    (hξ2S_int.congr (Eventually.of_forall fun ξ ↦ by
      dsimp only; rw [mul_pow, sq_abs, Real.sq_sqrt (hS_nn ξ)]))
    (hprod_int.congr (Eventually.of_forall fun ξ ↦ by
      dsimp only; rw [← mul_assoc, ← sq, sq_abs]))
  rw [integral_congr_ae (Eventually.of_forall fun ξ ↦ by rw [← mul_assoc, ← sq, sq_abs]),
    show (∫ ξ : Fin m → ℝ, |ξ j| ^ 2 ∂γm) = 1 from by
      simpa [sq_abs] using integral_sq_pi_gaussianReal j,
    integral_congr_ae (Eventually.of_forall fun ξ ↦
      (by rw [mul_pow, sq_abs, Real.sq_sqrt (hS_nn ξ)] :
        (|ξ j| * Real.sqrt (S ξ)) ^ 2 = ξ j ^ 2 * S ξ)), one_mul] at hcs2
  have hmoment4_le : (∫ ξ : Fin m → ℝ, ξ j ^ 2 * S ξ ∂γm) ≤ 3 := by
    rw [hS_expand, integral_finsetSum Finset.univ fun l _ ↦ (hpair_int l).const_mul (σ l ^ 2)]
    simp_rw [integral_const_mul]
    have hterm_le : ∀ l : Fin m, σ l ^ 2 * (∫ ξ : Fin m → ℝ, ξ j ^ 2 * ξ l ^ 2 ∂γm) ≤
        if l = j then 3 * σ j ^ 2 else σ l ^ 2 := fun l ↦ by
      by_cases hlj : l = j
      · subst hlj; simp only [↓reduceIte]
        rw [show (fun ξ : Fin m → ℝ ↦ ξ l ^ 2 * ξ l ^ 2) = fun ξ ↦ ξ l ^ 4 from by ext ξ; ring,
          integral_four_pi_gaussianReal l]; ring_nf; exact le_rfl
      · simp only [hlj, ↓reduceIte]
        have hi := integral_map (μ := γm)
          ((measurable_pi_apply j).prodMk (measurable_pi_apply l)).aemeasurable
          (f := fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 2)
          ((continuous_fst.pow 2).mul (continuous_snd.pow 2)).aestronglyMeasurable
        rw [(TauCeti.measurePreserving_eval_pair
          (fun _ : Fin m ↦ gaussianReal 0 1) (Ne.symm hlj)).map_eq] at hi
        rw [← hi, integral_prod_mul (fun x : ℝ ↦ x ^ 2) (fun y : ℝ ↦ y ^ 2),
          show (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 by
            simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1, mul_one, mul_one]
    calc ∑ l : Fin m, σ l ^ 2 * ∫ ξ : Fin m → ℝ, ξ j ^ 2 * ξ l ^ 2 ∂γm
        ≤ ∑ l : Fin m, (if l = j then 3 * σ j ^ 2 else σ l ^ 2) :=
          Finset.sum_le_sum fun l _ ↦ hterm_le l
      _ = (∑ l : Fin m, σ l ^ 2) + 2 * σ j ^ 2 := by
          rw [← Finset.add_sum_erase Finset.univ (fun l ↦ if l = j then 3 * σ j ^ 2 else σ l ^ 2)
              (Finset.mem_univ j),
            ← Finset.add_sum_erase Finset.univ (fun l ↦ σ l ^ 2) (Finset.mem_univ j)]
          simp only [↓reduceIte]
          rw [Finset.sum_congr rfl fun l hl ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hl).1]; ring
      _ ≤ 1 + 2 * 1 := by
          linarith [(Finset.single_le_sum (f := fun l ↦ σ l ^ 2)
            (fun l _ ↦ sq_nonneg (σ l)) (Finset.mem_univ j)).trans hσ_sum]
      _ = 3 := by norm_num
  let I₁ := ∫ ξ : Fin m → ℝ, ξ j ^ 2 / Real.sqrt (S ξ) ∂γm
  let I₂ := ∫ ξ : Fin m → ℝ, ξ j ^ 2 * Real.sqrt (S ξ) ∂γm
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun ξ ↦ mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hI₂_pos : 0 < I₂ := by
    by_contra h0; have hI₂0 : I₂ = 0 := le_antisymm (not_lt.mp h0) hI₂_nn
    change 1 ≤ I₁ * I₂ at hcs1; rw [hI₂0, mul_zero] at hcs1; linarith
  have hprod_le_sqrt3 : I₂ ≤ Real.sqrt 3 :=
    (Real.le_sqrt hI₂_nn (by norm_num)).mpr ((hcs2 : I₂ ^ 2 ≤ _).trans hmoment4_le)
  exact (one_div_le_one_div_of_le hI₂_pos hprod_le_sqrt3).trans ((div_le_iff₀ hI₂_pos).mpr hcs1)

private lemma integrable_supportSup_colsToMatrix_mul {r k n : ℕ}
    {K : Set (Matrix (Fin r) (Fin n) ℝ)} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_sym : ∀ A ∈ K, -A ∈ K) (M : Matrix (Fin k) (Fin n) ℝ) :
    Integrable (fun G : Fin k → EuclideanSpace ℝ (Fin r) ↦
      supportSup K (colsToMatrix G * M)) (stdGaussianColTuple r k) := by
  obtain ⟨R, hR_nn, hR⟩ := exists_entry_bound_of_isCompact hK_cpt
  let Mmax : ℝ := ∑ l : Fin k, ∑ j : Fin n, |M l j|
  refine ((integrable_finsetSum Finset.univ fun l _ ↦
      integrable_norm_eval_stdGaussianColTuple (r := r) l).const_mul (R * (r : ℝ) * Mmax)).mono'
    ((continuous_supportSup hK_ne hK_cpt hK_sym).comp
      (continuous_colsToMatrix_mul_const M)).aestronglyMeasurable
    (Eventually.of_forall fun G ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (supportSup_nonneg hK_ne hK_cpt hK_sym _), supportSup_def]
  refine csSup_le (hK_ne.image _) ?_; rintro _ ⟨A, hA, rfl⟩; dsimp only
  rw [frobeniusBilin_apply]
  calc ∑ i : Fin r, ∑ j : Fin n, A i j * (colsToMatrix G * M) i j
      ≤ ∑ i : Fin r, ∑ j : Fin n, R * ∑ l : Fin k, ‖G l‖ * |M l j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans <| by
          rw [abs_mul, Matrix.mul_apply]; refine mul_le_mul (hR A hA i j) ?_ (abs_nonneg _) hR_nn
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ by
            rw [abs_mul, colsToMatrix_apply]
            exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (G l) i) (abs_nonneg _))
    _ = (r : ℝ) * (R * ∑ l : Fin k, ‖G l‖ * ∑ j : Fin n, |M l j|) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]; congr 1; congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum (Finset.univ : Finset (Fin n))
          (fun j ↦ |M l j|) ‖G l‖).symm
    _ ≤ R * (r : ℝ) * Mmax * ∑ l : Fin k, ‖G l‖ := by
        have hle : ∑ l : Fin k, ‖G l‖ * ∑ j : Fin n, |M l j| ≤ Mmax * ∑ l : Fin k, ‖G l‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_; rw [mul_comm Mmax]
          exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
            (f := fun l' ↦ ∑ j : Fin n, |M l' j|)
            (fun l' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l))
            (norm_nonneg _)
        nlinarith [show 0 ≤ (r : ℝ) * R by positivity]

/-- Integrability of `G ↦ supportSup K (G * Vᵀ)` under `TauCeti.Probability.stdGaussianMatrix`. -/
theorem integrable_supportSup_mul_transpose {r n k : ℕ}
    {K : Set (Matrix (Fin r) (Fin n) ℝ)} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_sym : ∀ A ∈ K, -A ∈ K) (V : Matrix (Fin n) (Fin k) ℝ) :
    Integrable (fun G : Matrix (Fin r) (Fin k) ℝ ↦ supportSup K (G * Vᵀ))
      (TauCeti.Probability.stdGaussianMatrix r k) := by
  have hcont : Continuous (fun G : Matrix (Fin r) (Fin k) ℝ ↦ supportSup K (G * Vᵀ)) :=
    (continuous_supportSup hK_ne hK_cpt hK_sym).comp
      (continuous_matrix fun i j ↦ by simp only [Matrix.mul_apply]; fun_prop)
  exact ((measurePreserving_colsToMatrix r k).integrable_comp hcont.aestronglyMeasurable).mp
    (integrable_supportSup_colsToMatrix_mul hK_ne hK_cpt hK_sym Vᵀ)

private lemma integral_supportSup_mul_right_orth {r k m n : ℕ}
    {K : Set (Matrix (Fin r) (Fin n) ℝ)} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_sym : ∀ A ∈ K, -A ∈ K) {M : Matrix (Fin k) (Fin m) ℝ} (hM : Mᵀ * M = 1)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    (∫ G, supportSup K (colsToMatrix G * M * B) ∂(stdGaussianColTuple r k)) =
      ∫ G, supportSup K (colsToMatrix G * B) ∂(stdGaussianColTuple r m) := by
  have hmulB : Continuous (fun X : Matrix (Fin r) (Fin m) ℝ ↦ supportSup K (X * B)) :=
    (continuous_supportSup hK_ne hK_cpt hK_sym).comp
      (continuous_matrix fun i j ↦ by simp only [Matrix.mul_apply]; fun_prop)
  have h1 := integral_map (μ := stdGaussianColTuple r k)
    (continuous_colsToMatrix_mul_const M).measurable.aemeasurable
    (f := fun X : Matrix (Fin r) (Fin m) ℝ ↦ supportSup K (X * B)) hmulB.aestronglyMeasurable
  have h2 := integral_map (μ := stdGaussianColTuple r m)
    (continuous_colsToMatrix r m).measurable.aemeasurable
    (f := fun X : Matrix (Fin r) (Fin m) ℝ ↦ supportSup K (X * B)) hmulB.aestronglyMeasurable
  rw [map_colsToMatrix_mul_right_of_transpose_mul_self hM] at h1; exact h1.symm.trans h2

private def unitDirVec {n k : ℕ} (V : Matrix (Fin n) (Fin k) ℝ)
    (h : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin k) :=
  if Vᵀ.toEuclideanLin h = 0 then 0 else ‖Vᵀ.toEuclideanLin h‖⁻¹ • Vᵀ.toEuclideanLin h

private lemma norm_unitDirVec_le_one {n k : ℕ} (V : Matrix (Fin n) (Fin k) ℝ)
    (h : EuclideanSpace ℝ (Fin n)) : ‖unitDirVec V h‖ ≤ 1 := by
  dsimp only [unitDirVec]; split_ifs with h0
  · simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]

private lemma norm_unitDirVec_eq_one_of_ne_zero {n k : ℕ} (V : Matrix (Fin n) (Fin k) ℝ)
    {h : EuclideanSpace ℝ (Fin n)} (hh : Vᵀ.toEuclideanLin h ≠ 0) : ‖unitDirVec V h‖ = 1 := by
  dsimp only [unitDirVec]
  rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hh), norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh)]

private lemma measurable_unitDirVec {n k : ℕ} (V : Matrix (Fin n) (Fin k) ℝ) :
    Measurable (unitDirVec V) := by
  have hlin : Continuous (fun h : EuclideanSpace ℝ (Fin n) ↦ Vᵀ.toEuclideanLin h) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap Vᵀ).continuous
  exact Measurable.ite
    ((isClosed_singleton (x := (0 : EuclideanSpace ℝ (Fin k)))).preimage hlin).measurableSet
    measurable_const ((hlin.norm.measurable.inv).smul hlin.measurable)

private def crossExpectationMat {n k : ℕ} (V : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of fun l j ↦
    ∫ h : EuclideanSpace ℝ (Fin n), (unitDirVec V h).ofLp l * h.ofLp j
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))

private lemma integrable_unitDirVec_mul_coord {n k : ℕ} (V : Matrix (Fin n) (Fin k) ℝ)
    (l : Fin k) (j : Fin n) :
    Integrable (fun h : EuclideanSpace ℝ (Fin n) ↦ (unitDirVec V h).ofLp l * h.ofLp j)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  refine (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))).norm.mono'
    (((WithLp.measurable_ofLp 2 _).eval.comp (measurable_unitDirVec V)).mul
      (WithLp.measurable_ofLp 2 _).eval).aestronglyMeasurable
    (Eventually.of_forall fun h ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul ((PiLp.norm_apply_le (unitDirVec V h) l).trans (norm_unitDirVec_le_one V h))
    (PiLp.norm_apply_le h j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma integral_supportSup_mul_crossExpectationMat_le {r n k : ℕ}
    {K : Set (Matrix (Fin r) (Fin n) ℝ)} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_sym : ∀ A ∈ K, -A ∈ K) {V : Matrix (Fin n) (Fin k) ℝ} (hV_ne : V ≠ 0) :
    (∫ G, supportSup K (colsToMatrix G * crossExpectationMat V) ∂(stdGaussianColTuple r k)) ≤
      ∫ gh, supportSup K (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp) ∂(stdGaussianPair r n) := by
  let γG := stdGaussianColTuple r k; let γn := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hae_ne : ∀ᵐ h ∂γn, Vᵀ.toEuclideanLin h ≠ 0 := by
    have hzero : γn {h : EuclideanSpace ℝ (Fin n) | Vᵀ.toEuclideanLin h = 0} = 0 := by
      obtain ⟨l₀, j₀, hlj₀⟩ : ∃ l₀ j₀, Vᵀ l₀ j₀ ≠ 0 := by
        by_contra hall; push Not at hall
        exact hV_ne (Matrix.transpose_injective (by ext l j; simpa using hall l j))
      let rowL : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
        innerSL ℝ (WithLp.toLp 2 fun j ↦ Vᵀ l₀ j)
      have hrow_ne : rowL ≠ 0 := fun h0 ↦ hlj₀ <| by
        simpa [rowL, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte] using DFunLike.congr_fun h0 (EuclideanSpace.single j₀ 1)
      have hsub : {h : EuclideanSpace ℝ (Fin n) | Vᵀ.toEuclideanLin h = 0} ⊆ rowL ⁻¹' {0} := by
        intro h hh; have hcoord : (Vᵀ.toEuclideanLin h).ofLp l₀ = 0 := by rw [hh]; simp
        simp only [Set.mem_preimage, Set.mem_singleton_iff, rowL, innerSL_apply_apply,
          PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
          using hcoord
      refine measure_mono_null hsub ?_
      have hvar_pos : 0 < Var[rowL; γn] := by
        rw [ProbabilityTheory.variance_dual_stdGaussian]
        exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hrow_ne)
      have hlaw_row : γn.map rowL = gaussianReal 0 (Var[rowL; γn]).toNNReal := by
        have hmap := IsGaussian.map_eq_gaussianReal (μ := γn) rowL
        rwa [integral_strongDual_stdGaussian] at hmap
      rw [← Measure.map_apply rowL.continuous.measurable (measurableSet_singleton 0), hlaw_row]
      exact (nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr hvar_pos).ne').measure_singleton
        0
    rw [ae_iff]; simpa using hzero
  let Φ : (Fin k → EuclideanSpace ℝ (Fin r)) × EuclideanSpace ℝ (Fin n) → ℝ := fun Gh ↦
    supportSup K (colsToMatrix Gh.1 * Matrix.vecMulVec (unitDirVec V Gh.2).ofLp Gh.2.ofLp)
  have hΦ_meas : Measurable Φ := (continuous_supportSup hK_ne hK_cpt hK_sym).measurable.comp <|
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      Finset.measurable_sum Finset.univ fun l _ ↦
        (((WithLp.measurable_ofLp 2 _).eval.comp ((measurable_pi_apply l).comp measurable_fst)).mul
          (((WithLp.measurable_ofLp 2 _).eval.comp
            ((measurable_unitDirVec V).comp measurable_snd)).mul
            ((WithLp.measurable_ofLp 2 _).eval.comp measurable_snd)))
  obtain ⟨R, hR_nn, hR⟩ := exists_entry_bound_of_isCompact hK_cpt
  have hΦ_bound : ∀ Gh, Φ Gh ≤ (R * (r : ℝ) * (n : ℝ) * ∑ l : Fin k, ‖Gh.1 l‖) * ‖Gh.2‖ := by
    intro Gh; dsimp only [Φ]; rw [supportSup_def]; refine csSup_le (hK_ne.image _) ?_
    rintro _ ⟨A, hA, rfl⟩; dsimp only; rw [frobeniusBilin_apply]
    calc ∑ i : Fin r, ∑ j : Fin n,
          A i j * (colsToMatrix Gh.1 * Matrix.vecMulVec (unitDirVec V Gh.2).ofLp Gh.2.ofLp) i j
        ≤ ∑ i : Fin r, ∑ j : Fin n, R * ((∑ l : Fin k, ‖Gh.1 l‖) * ‖Gh.2‖) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans <| by
            rw [abs_mul, Matrix.mul_apply]; refine mul_le_mul (hR A hA i j) ?_ (abs_nonneg _) hR_nn
            refine (Finset.abs_sum_le_sum_abs _ _).trans <|
              (Finset.sum_le_sum fun l _ ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm
            rw [abs_mul, colsToMatrix_apply, Matrix.vecMulVec_apply, abs_mul]
            have h1 : |(unitDirVec V Gh.2).ofLp l| ≤ 1 :=
              (PiLp.norm_apply_le (unitDirVec V Gh.2) l).trans (norm_unitDirVec_le_one V Gh.2)
            calc |(Gh.1 l).ofLp i| * (|(unitDirVec V Gh.2).ofLp l| * |Gh.2.ofLp j|)
                ≤ ‖Gh.1 l‖ * (1 * ‖Gh.2‖) := mul_le_mul (PiLp.norm_apply_le (Gh.1 l) i)
                  (mul_le_mul h1 (PiLp.norm_apply_le Gh.2 j) (abs_nonneg _) zero_le_one)
                  (by positivity) (norm_nonneg _)
              _ = ‖Gh.1 l‖ * ‖Gh.2‖ := by ring
      _ = (R * (r : ℝ) * (n : ℝ) * ∑ l : Fin k, ‖Gh.1 l‖) * ‖Gh.2‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hΦ_int : Integrable Φ (γG.prod γn) :=
    (((integrable_finsetSum Finset.univ fun l _ ↦
        integrable_norm_eval_stdGaussianColTuple (r := r) l).const_mul
      (R * (r : ℝ) * (n : ℝ))).mul_prod (IsGaussian.integrable_id (μ := γn)).norm).mono'
      hΦ_meas.aestronglyMeasurable (Eventually.of_forall fun Gh ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (supportSup_nonneg hK_ne hK_cpt hK_sym _)]
        exact hΦ_bound Gh)
  have hΦ_eq_W : (∫ Gh, Φ Gh ∂(γG.prod γn)) =
      ∫ gh, supportSup K (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp) ∂(stdGaussianPair r n) := by
    rw [integral_prod_symm _ hΦ_int, stdGaussianPair_def, integral_prod_symm _
      (stdGaussianPair_def r n ▸ integrable_supportSup_vecMulVec hK_ne hK_cpt hK_sym)]
    refine integral_congr_ae ?_; filter_upwards [hae_ne] with h hh
    have hmap := map_colsToMatrix_mulVec_of_norm_eq_one (r := r)
      (norm_unitDirVec_eq_one_of_ne_zero V hh)
    have hlin_meas : Measurable (fun G : Fin k → EuclideanSpace ℝ (Fin r) ↦
        WithLp.toLp 2 (colsToMatrix G *ᵥ (unitDirVec V h).ofLp)) :=
      (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ by
        simp only [Matrix.mulVec, dotProduct, colsToMatrix_apply]; fun_prop)
    have hi := integral_map (μ := γG) hlin_meas.aemeasurable
      (f := fun g : EuclideanSpace ℝ (Fin r) ↦ supportSup K (Matrix.vecMulVec g.ofLp h.ofLp))
      ((continuous_supportSup_vecMulVec hK_ne hK_cpt hK_sym).comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    rw [hmap] at hi
    rw [show (fun G ↦ Φ (G, h)) = fun G ↦ supportSup K (Matrix.vecMulVec
          (WithLp.toLp 2 (colsToMatrix G *ᵥ (unitDirVec V h).ofLp)).ofLp h.ofLp) from by
        ext G; dsimp only [Φ]; rw [mul_vecMulVec_eq]]
    exact hi.symm
  have hpt_jensen : ∀ G : Fin k → EuclideanSpace ℝ (Fin r),
      supportSup K (colsToMatrix G * crossExpectationMat V) ≤ ∫ h, Φ (G, h) ∂γn := fun G ↦ by
    rw [supportSup_def]; refine csSup_le (hK_ne.image _) ?_; rintro _ ⟨A, hA, rfl⟩; dsimp only
    have hterm_int : ∀ (i : Fin r) (j : Fin n) (l : Fin k),
        Integrable (fun h : EuclideanSpace ℝ (Fin n) ↦
          A i j * (colsToMatrix G i l * ((unitDirVec V h).ofLp l * h.ofLp j))) γn :=
      fun i j l ↦ ((integrable_unitDirVec_mul_coord V l j).const_mul _).const_mul _
    have hlin_int : frobeniusBilin (Fin r) (Fin n) A
        (colsToMatrix G * crossExpectationMat V) =
        ∫ h, frobeniusBilin (Fin r) (Fin n) A
          (colsToMatrix G * Matrix.vecMulVec (unitDirVec V h).ofLp h.ofLp) ∂γn := by
      simp only [frobeniusBilin_apply, Matrix.mul_apply, crossExpectationMat,
        Matrix.of_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
      rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ hterm_int i j l]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ hterm_int i j l]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun l _ ↦ hterm_int i j l]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul, integral_const_mul]
    have hΦG_int : Integrable (fun h ↦ Φ (G, h)) γn :=
      ((IsGaussian.integrable_id (μ := γn)).norm.const_mul
        (R * (r : ℝ) * (n : ℝ) * ∑ l : Fin k, ‖G l‖)).mono'
        (hΦ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun h ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (supportSup_nonneg hK_ne hK_cpt hK_sym _)]
          exact hΦ_bound (G, h))
    rw [hlin_int]; refine integral_mono ?_ hΦG_int fun h ↦ le_supportSup hK_cpt hA _
    simp only [frobeniusBilin_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Finset.mul_sum]
    exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hterm_int i j l
  calc ∫ G, supportSup K (colsToMatrix G * crossExpectationMat V) ∂γG
      ≤ ∫ G, (∫ h, Φ (G, h) ∂γn) ∂γG :=
        integral_mono (integrable_supportSup_colsToMatrix_mul hK_ne hK_cpt hK_sym _)
          hΦ_int.integral_prod_left hpt_jensen
    _ = ∫ Gh, Φ Gh ∂(γG.prod γn) := (integral_prod _ hΦ_int).symm
    _ = ∫ gh, supportSup K (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp) ∂(stdGaussianPair r n) :=
        hΦ_eq_W

private lemma integral_flip_odd {m : ℕ} (b : Fin m) (f : (Fin m → ℝ) → ℝ)
    (hf_flip : ∀ ξ, f (Function.update ξ b (-ξ b)) = -f ξ) :
    (∫ ξ, f ξ ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)) = 0 := by
  let γm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let flip : (Fin m → ℝ) → (Fin m → ℝ) := fun ξ ↦ Function.update ξ b (-ξ b)
  have hflip_meas : Measurable flip := measurable_pi_iff.mpr fun i ↦ by
    by_cases hib : i = b
    · simp only [flip, hib, Function.update_self]; exact (measurable_pi_apply b).neg
    · simp only [flip, Function.update_of_ne hib]; exact measurable_pi_apply i
  have hflip_mp : MeasurePreserving flip γm γm := ⟨hflip_meas, by
    symm; refine Measure.ext_pi fun s hs ↦ ?_
    rw [Measure.map_apply hflip_meas (MeasurableSet.univ_pi hs)]
    have hpre : flip ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun i ↦ if i = b then Neg.neg ⁻¹' s i else s i := by
      ext ξ; simp only [flip, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      refine forall_congr' fun i ↦ ?_; by_cases hib : i = b
      · subst hib; simp
      · simp [hib]
    rw [hpre, Measure.pi_pi, Measure.pi_pi]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs with hib
    · have hneg : (gaussianReal (0 : ℝ) 1).map Neg.neg = gaussianReal 0 1 := by
        simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
      conv_lhs => rw [← hneg, Measure.map_apply measurable_neg (hs i)]; rfl
    · rfl⟩
  let flipEquiv : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
    { toFun := flip, invFun := flip
      left_inv := fun ξ ↦ by ext i; dsimp [flip]; by_cases hi : i = b <;> simp [hi]
      right_inv := fun ξ ↦ by ext i; dsimp [flip]; by_cases hi : i = b <;> simp [hi]
      measurable_toFun := hflip_meas, measurable_invFun := hflip_meas }
  have hfl : ∀ ξ, flipEquiv ξ = flip ξ := fun _ ↦ rfl
  have hneg : (∫ ξ : Fin m → ℝ, f ξ ∂γm) = -(∫ ξ : Fin m → ℝ, f ξ ∂γm) := by
    calc ∫ ξ : Fin m → ℝ, f ξ ∂γm
        = ∫ ξ : Fin m → ℝ, f (flipEquiv ξ) ∂γm :=
          (hflip_mp.integral_comp flipEquiv.measurableEmbedding f).symm
      _ = ∫ ξ : Fin m → ℝ, -f ξ ∂γm := by simp only [hfl, flip, hf_flip]
      _ = -(∫ ξ : Fin m → ℝ, f ξ ∂γm) := integral_neg f
  change ∫ ξ : Fin m → ℝ, f ξ ∂γm = 0; linarith

private lemma crossExpectationMat_eq_svd {n k : ℕ} (V : Matrix (Fin n) (Fin k) ℝ) :
    ∃ (Us : Matrix (Fin n) (Fin (min n k)) ℝ) (sv : Fin (min n k) → ℝ)
      (Vs : Matrix (Fin k) (Fin (min n k)) ℝ) (d : Fin (min n k) → ℝ),
      Usᵀ * Us = 1 ∧ Vsᵀ * Vs = 1 ∧ (∀ j, 0 ≤ sv j) ∧
      V = Us * Matrix.diagonal sv * Vsᵀ ∧
      ∑ j : Fin (min n k), sv j ^ 2 = Matrix.matrixFrobNorm V ^ 2 ∧
      crossExpectationMat V = Vs * Matrix.diagonal d * Usᵀ ∧
      ∀ j : Fin (min n k), d j = sv j *
        ∫ ξ : Fin (min n k) → ℝ,
          ξ j ^ 2 / Real.sqrt (∑ l : Fin (min n k), sv l ^ 2 * ξ l ^ 2)
          ∂(Measure.pi fun _ : Fin (min n k) ↦ gaussianReal 0 1) := by
  obtain ⟨Us, sv, Vs, hU_mat, hV_mat, hs_nn, hVeval, hs_sq, _⟩ := exists_thinSVD_real V
  let m := min n k; let γn := stdGaussian (EuclideanSpace ℝ (Fin n))
  let γm := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let d : Fin m → ℝ := fun j ↦ sv j *
    ∫ ξ : Fin m → ℝ, ξ j ^ 2 / Real.sqrt (∑ l : Fin m, sv l ^ 2 * ξ l ^ 2) ∂γm
  refine ⟨Us, sv, Vs, d, hU_mat, hV_mat, hs_nn, hVeval, hs_sq, ?_, fun _ ↦ rfl⟩
  let Q : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • (Us * Usᵀ) - 1
  have hUQ : Usᵀ * Q = Usᵀ := by
    dsimp only [Q]
    rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, hU_mat, Matrix.one_mul,
      Matrix.mul_one]; ext i j; simp; ring
  have hQt : Qᵀ = Q := by
    simp [Q, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul]
  have hQ_orth : Qᵀ * Q = 1 := by
    rw [hQt]; dsimp only [Q]
    rw [show ((2 : ℝ) • (Us * Usᵀ) - 1) * ((2 : ℝ) • (Us * Usᵀ) - 1) =
          (4 : ℝ) • (Us * (Usᵀ * Us) * Usᵀ) - (4 : ℝ) • (Us * Usᵀ) + 1 from by
        rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, one_mul,
          smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc Usᵀ Us Usᵀ]
        ext i j; simp [Matrix.mul_assoc]; ring, hU_mat, Matrix.mul_one]; ext i j; simp
  have hVt_svd : Vᵀ = Vs * Matrix.diagonal sv * Usᵀ := by
    rw [hVeval, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hVtQ : ∀ h : EuclideanSpace ℝ (Fin n),
      Vᵀ.toEuclideanLin (Q.toEuclideanLin h) = Vᵀ.toEuclideanLin h := fun h ↦ by
    have hlin : (Vᵀ * Q).toEuclideanLin h = Vᵀ.toEuclideanLin (Q.toEuclideanLin h) := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2) (r := 2), LinearMap.comp_apply]
    rw [← hlin, hVt_svd, Matrix.mul_assoc, hUQ, ← hVt_svd]
  have hQ_law : γn.map Q.toEuclideanLin = γn := by
    have h1 := map_toEuclideanLin_orth hQ_orth; rwa [hQt] at h1
  have hQ_perp : ∀ h : EuclideanSpace ℝ (Fin n),
      Q.toEuclideanLin h - (Us * Usᵀ).toEuclideanLin (Q.toEuclideanLin h) =
        -(h - (Us * Usᵀ).toEuclideanLin h) := fun h ↦ by
    have hmul : Q - (Us * Usᵀ) * Q = -(1 - Us * Usᵀ) := by
      dsimp only [Q]; rw [Matrix.mul_assoc, hUQ]; ext i j; simp; ring
    have hlin1 : (Q - (Us * Usᵀ) * Q).toEuclideanLin h =
        Q.toEuclideanLin h - (Us * Usᵀ).toEuclideanLin (Q.toEuclideanLin h) := by
      rw [map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_mul (q := 2) (r := 2), LinearMap.comp_apply]
    have hlin2 : (-(1 - Us * Usᵀ)).toEuclideanLin h =
        -(h - (Us * Usᵀ).toEuclideanLin h) := by
      rw [map_neg, map_sub, LinearMap.neg_apply, LinearMap.sub_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_one, LinearMap.id_apply]
    rw [← hlin1, ← hlin2, hmul]
  have horth_zero : ∀ (l : Fin k) (j : Fin n),
      (∫ h, (unitDirVec V h).ofLp l * (h - (Us * Usᵀ).toEuclideanLin h).ofLp j ∂γn) = 0 := by
    intro l j
    let f : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun h ↦ (unitDirVec V h).ofLp l * (h - (Us * Usᵀ).toEuclideanLin h).ofLp j
    have hf_meas : Measurable f :=
      ((WithLp.measurable_ofLp 2 _).eval.comp (measurable_unitDirVec V)).mul
        ((WithLp.measurable_ofLp 2 _).eval.comp (measurable_id.sub
          (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
            (Us * Usᵀ)).continuous.measurable))
    have hneg : (∫ h, f h ∂γn) = -(∫ h, f h ∂γn) := by
      calc ∫ h, f h ∂γn = ∫ h, f (Q.toEuclideanLin h) ∂γn := by
            conv_lhs => rw [← hQ_law]
            exact integral_map (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
              Q).continuous.measurable.aemeasurable hf_meas.aestronglyMeasurable
        _ = ∫ h, -f h ∂γn := by
            simp only [f, unitDirVec, hVtQ, hQ_perp, PiLp.neg_apply, mul_neg]
        _ = -(∫ h, f h ∂γn) := integral_neg f
    change ∫ h, f h ∂γn = 0; linarith
  have hproj_eq : ∀ (l : Fin k) (j : Fin n),
      crossExpectationMat V l j =
        ∫ h, (unitDirVec V h).ofLp l * ((Us * Usᵀ).toEuclideanLin h).ofLp j ∂γn := by
    intro l j; dsimp only [crossExpectationMat, Matrix.of_apply]
    have hint1 : Integrable (fun h : EuclideanSpace ℝ (Fin n) ↦
        (unitDirVec V h).ofLp l * ((Us * Usᵀ).toEuclideanLin h).ofLp j) γn := by
      rw [show (fun h : EuclideanSpace ℝ (Fin n) ↦
            (unitDirVec V h).ofLp l * ((Us * Usᵀ).toEuclideanLin h).ofLp j) =
          fun h ↦ ∑ p : Fin n, (Us * Usᵀ) j p * ((unitDirVec V h).ofLp l * h.ofLp p) from by
        ext h; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring]
      exact integrable_finsetSum Finset.univ fun p _ ↦
        (integrable_unitDirVec_mul_coord V l p).const_mul _
    have hdiff_int : Integrable (fun h : EuclideanSpace ℝ (Fin n) ↦
        (unitDirVec V h).ofLp l * (h - (Us * Usᵀ).toEuclideanLin h).ofLp j) γn := by
      rw [show (fun h : EuclideanSpace ℝ (Fin n) ↦
            (unitDirVec V h).ofLp l * (h - (Us * Usᵀ).toEuclideanLin h).ofLp j) =
          fun h ↦ (unitDirVec V h).ofLp l * h.ofLp j -
            (unitDirVec V h).ofLp l * ((Us * Usᵀ).toEuclideanLin h).ofLp j from by
        ext h; simp [PiLp.sub_apply, mul_sub]]
      exact (integrable_unitDirVec_mul_coord V l j).sub hint1
    rw [show (fun h : EuclideanSpace ℝ (Fin n) ↦ (unitDirVec V h).ofLp l * h.ofLp j) =
          fun h ↦ (unitDirVec V h).ofLp l * ((Us * Usᵀ).toEuclideanLin h).ofLp j +
            (unitDirVec V h).ofLp l * (h - (Us * Usᵀ).toEuclideanLin h).ofLp j from by
        ext h; simp [PiLp.sub_apply]; ring,
      integral_add hint1 hdiff_int, horth_zero l j, add_zero]
  let φU : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) := fun h ↦ (Usᵀ.toEuclideanLin h).ofLp
  have hφU_meas : Measurable φU := (WithLp.measurable_ofLp 2 _).comp
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap Usᵀ).continuous.measurable
  have hφU_law : γn.map φU = γm := by
    change γn.map ((WithLp.ofLp (p := 2) (V := Fin m → ℝ)) ∘ Usᵀ.toEuclideanLin) = γm
    rw [← Measure.map_map (WithLp.measurable_ofLp 2 _)
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap Usᵀ).continuous.measurable,
      map_toEuclideanLin_orth hU_mat, ← map_pi_eq_stdGaussian,
      Measure.map_map (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _)]
    symm; refine Measure.ext_pi fun s hs ↦ ?_
    rw [Measure.map_apply ((WithLp.measurable_ofLp 2 _).comp (WithLp.measurable_toLp 2 _))
      (MeasurableSet.univ_pi hs)]; rfl
  let w : (Fin m → ℝ) → Fin m → ℝ := fun ξ a ↦
    let S := ∑ b : Fin m, sv b ^ 2 * ξ b ^ 2
    if S = 0 then 0 else sv a * ξ a / Real.sqrt S
  have hw_meas : Measurable w := Measurable.of_eval fun a ↦ by
    dsimp only [w]
    have hS : Measurable (fun ξ : Fin m → ℝ ↦ ∑ b : Fin m, sv b ^ 2 * ξ b ^ 2) :=
      Finset.measurable_sum Finset.univ fun b _ ↦
        measurable_const.mul ((measurable_pi_apply b).pow_const 2)
    exact Measurable.ite ((measurableSet_singleton (0 : ℝ)).preimage hS)
      measurable_const ((measurable_const.mul (measurable_pi_apply a)).div hS.sqrt)
  have hz_eq_Vw : ∀ h : EuclideanSpace ℝ (Fin n),
      unitDirVec V h = Vs.toEuclideanLin (WithLp.toLp 2 (w (φU h))) := fun h ↦ by
    have hVt_eq : Vᵀ.toEuclideanLin h =
        Vs.toEuclideanLin (WithLp.toLp 2 fun a : Fin m ↦ sv a * φU h a) := by
      ext l; simp only [hVt_svd, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, φU, Finset.sum_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hV_iso : ∀ y : EuclideanSpace ℝ (Fin m), ‖Vs.toEuclideanLin y‖ = ‖y‖ := fun y ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      have hquad := Matrix.inner_toEuclideanLin_toEuclideanLin Vs
        (1 : Matrix (Fin k) (Fin k) ℝ) y
      rw [show (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin (Vs.toEuclideanLin y) =
            Vs.toEuclideanLin y from by ext l; simp,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hV_mat,
        show (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin y = y from by ext a; simp] at hquad
      exact hquad
    have hnorm_sq : ‖Vᵀ.toEuclideanLin h‖ ^ 2 = ∑ b : Fin m, sv b ^ 2 * φU h b ^ 2 := by
      rw [hVt_eq, hV_iso, EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun b _ ↦ by simp [mul_pow]
    have hzero_iff : Vᵀ.toEuclideanLin h = 0 ↔ ∑ b : Fin m, sv b ^ 2 * φU h b ^ 2 = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, hnorm_sq]
    dsimp only [unitDirVec, w]; split_ifs with h0 hS0 hS0'
    · ext l; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    · exact absurd (hzero_iff.mp h0) hS0
    · exact absurd (hzero_iff.mpr hS0') h0
    · rw [hVt_eq, ← map_smul]; congr 1; ext a
      rw [show ‖Vs.toEuclideanLin (WithLp.toLp 2 fun b ↦ sv b * φU h b)‖ =
          Real.sqrt (∑ b : Fin m, sv b ^ 2 * φU h b ^ 2) by
        rw [← hVt_eq, ← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]]
      simp only [PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hw_off_diag : ∀ (a b : Fin m), a ≠ b →
      (∫ ξ : Fin m → ℝ, w ξ a * ξ b ∂γm) = 0 := fun a b hab ↦
    integral_flip_odd b (fun ξ ↦ w ξ a * ξ b) fun ξ ↦ by
      have hS_flip : (∑ i : Fin m, sv i ^ 2 * (Function.update ξ b (-ξ b) i) ^ 2) =
          ∑ i : Fin m, sv i ^ 2 * ξ i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
        by_cases hib : i = b
        · subst hib; simp
        · simp [hib]
      have hwa : w (Function.update ξ b (-ξ b)) a = w ξ a := by
        dsimp only [w]; rw [hS_flip, Function.update_of_ne hab]
      rw [hwa, Function.update_self, mul_neg]
  have hw_diag : ∀ a : Fin m, (∫ ξ : Fin m → ℝ, w ξ a * ξ a ∂γm) = d a := fun a ↦ by
    dsimp only [d]; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [w]; split_ifs with hS0
    · have hterm : sv a ^ 2 * ξ a ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun b ↦ sv b ^ 2 * ξ b ^ 2)
          (fun b _ ↦ by positivity) (Finset.mem_univ a)
        linarith [show 0 ≤ sv a ^ 2 * ξ a ^ 2 by positivity]
      rcases mul_eq_zero.mp hterm with hs0 | hξ0
      · rw [sq_eq_zero_iff.mp hs0]; simp
      · rw [sq_eq_zero_iff.mp hξ0]; simp
    · ring
  have hw_int : ∀ a b : Fin m, Integrable (fun ξ : Fin m → ℝ ↦ w ξ a * ξ b) γm := fun a b ↦ by
    refine (integrable_abs_eval_pi_gaussianReal b).mono'
      (((measurable_pi_apply a).comp hw_meas).mul (measurable_pi_apply b)).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hwa : |w ξ a| ≤ 1 := by
      dsimp only [w]; split_ifs with hS0
      · simp
      · have hnum : |sv a * ξ a| ≤ Real.sqrt (∑ i : Fin m, sv i ^ 2 * ξ i ^ 2) := by
          calc |sv a * ξ a| = Real.sqrt (|sv a * ξ a| ^ 2) :=
                (Real.sqrt_sq (abs_nonneg _)).symm
            _ = Real.sqrt (sv a ^ 2 * ξ a ^ 2) := by rw [sq_abs, mul_pow]
            _ ≤ Real.sqrt (∑ i : Fin m, sv i ^ 2 * ξ i ^ 2) := Real.sqrt_le_sqrt
                (Finset.single_le_sum (f := fun i ↦ sv i ^ 2 * ξ i ^ 2)
                  (fun i _ ↦ by positivity) (Finset.mem_univ a))
        have hpos : 0 < Real.sqrt (∑ i : Fin m, sv i ^ 2 * ξ i ^ 2) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ by positivity)
            (Ne.symm hS0))
        rw [abs_div, abs_of_pos hpos]; exact (div_le_one hpos).mpr hnum
    exact (mul_le_mul_of_nonneg_right hwa (abs_nonneg _)).trans_eq (one_mul _)
  let Vmat : Fin k → Fin m → ℝ := Vs; let Umat : Fin n → Fin m → ℝ := Us
  ext l j
  change crossExpectationMat V l j = (Vs * Matrix.diagonal d * Usᵀ : Fin k → Fin n → ℝ) l j
  rw [hproj_eq l j]
  have hdecomp : (fun h : EuclideanSpace ℝ (Fin n) ↦
      (unitDirVec V h).ofLp l * ((Us * Usᵀ).toEuclideanLin h).ofLp j) =
      (fun ξ : Fin m → ℝ ↦
        ∑ a : Fin m, ∑ b : Fin m, Vmat l a * Umat j b * (w ξ a * ξ b)) ∘ φU := by
    ext h; rw [hz_eq_Vw h]; let ξh : Fin m → ℝ := φU h
    have hU_coord : ((Us * Usᵀ).toEuclideanLin h).ofLp j = ∑ b : Fin m, Umat j b * ξh b := by
      change ∑ p : Fin n, (∑ b : Fin m, Umat j b * Umat p b) * h.ofLp p =
        ∑ b : Fin m, Umat j b * ∑ p : Fin n, Umat p b * h.ofLp p
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    change (∑ a : Fin m, Vmat l a * w ξh a) * ((Us * Usᵀ).toEuclideanLin h).ofLp j =
      ∑ a : Fin m, ∑ b : Fin m, Vmat l a * Umat j b * (w ξh a * ξh b)
    rw [hU_coord, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hsum_meas : Measurable (fun ξ : Fin m → ℝ ↦
      ∑ a : Fin m, ∑ b : Fin m, Vmat l a * Umat j b * (w ξ a * ξ b)) :=
    Finset.measurable_sum Finset.univ fun a _ ↦ Finset.measurable_sum Finset.univ fun b _ ↦
      measurable_const.mul (((measurable_pi_apply a).comp hw_meas).mul (measurable_pi_apply b))
  have hi_map := integral_map (μ := γn) hφU_meas.aemeasurable
    (f := fun ξ : Fin m → ℝ ↦ ∑ a : Fin m, ∑ b : Fin m, Vmat l a * Umat j b * (w ξ a * ξ b))
    hsum_meas.aestronglyMeasurable
  rw [hφU_law] at hi_map
  change ∫ h, _ ∂γn = _
  rw [hdecomp]
  have hi_eq : (∫ x, ∑ a : Fin m, ∑ b : Fin m, Vmat l a * Umat j b * (w (φU x) a * φU x b) ∂γn) =
      ∫ y : Fin m → ℝ, ∑ a : Fin m, ∑ b : Fin m, Vmat l a * Umat j b * (w y a * y b) ∂γm :=
    hi_map.symm
  change (∫ x, ∑ a : Fin m, ∑ b : Fin m, Vmat l a * Umat j b * (w (φU x) a * φU x b) ∂γn) = _
  rw [hi_eq,
    integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hw_int a b).const_mul _]
  simp_rw [integral_finsetSum Finset.univ fun b _ ↦ (hw_int _ b).const_mul _, integral_const_mul]
  have hrhs_expand : (Vs * Matrix.diagonal d * Usᵀ : Fin k → Fin n → ℝ) l j =
      ∑ a : Fin m, Vmat l a * d a * Umat j a := by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp; rfl
    · intro b _ hba; simp [hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hrhs_expand]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), hw_diag a,
    Finset.sum_eq_zero fun b hb ↦ by
      rw [hw_off_diag a b (Ne.symm (Finset.mem_erase.mp hb).1), mul_zero], add_zero]; ring

private lemma integral_supportSup_colsToMatrix_mul_transpose_le {r n k : ℕ}
    {K : Set (Matrix (Fin r) (Fin n) ℝ)} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_sym : ∀ A ∈ K, -A ∈ K) {V : Matrix (Fin n) (Fin k) ℝ}
    (hV : Matrix.matrixFrobNorm V ≤ 1) :
    (∫ G, supportSup K (colsToMatrix G * Vᵀ) ∂(stdGaussianColTuple r k)) ≤
      Real.sqrt 3 *
        ∫ gh, supportSup K (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp) ∂(stdGaussianPair r n) := by
  let W := ∫ gh, supportSup K (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp) ∂(stdGaussianPair r n)
  have hW_nn : 0 ≤ W := integral_nonneg fun gh ↦ supportSup_nonneg hK_ne hK_cpt hK_sym _
  by_cases hV0 : V = 0
  · subst hV0; simp only [Matrix.transpose_zero, Matrix.mul_zero, supportSup_zero hK_ne,
      integral_zero]; exact mul_nonneg (Real.sqrt_nonneg _) hW_nn
  · obtain ⟨Us, sv, Vs, d, _, hV_mat, hs_nn, hVeval, hs_sq, hD_eq, hd_eq⟩ :=
      crossExpectationMat_eq_svd V
    let m := min n k
    have hs_sum : ∑ l : Fin m, sv l ^ 2 ≤ 1 := by
      rw [hs_sq]; simpa using pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg V) hV 2
    have hd_nn : ∀ j : Fin m, 0 ≤ d j := fun j ↦ by
      rw [hd_eq j]; exact mul_nonneg (hs_nn j) (integral_nonneg fun _ ↦
        div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    have hs_le_d : ∀ j : Fin m, sv j ≤ Real.sqrt 3 * d j := fun j ↦ by
      by_cases hsj : sv j = 0
      · rw [hsj]; exact mul_nonneg (Real.sqrt_nonneg _) (hd_nn j)
      · have hsj_pos : 0 < sv j := lt_of_le_of_ne (hs_nn j) (Ne.symm hsj)
        have hlb := weighted_singular_lower_bound sv hs_nn hs_sum hsj_pos
        rw [hd_eq j]
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlb hsj_pos.le)
          (Real.sqrt_nonneg 3)
        have hcancel : Real.sqrt 3 * ((1 / Real.sqrt 3) * sv j) = sv j := by
          field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
        rw [hcancel] at h1; linarith
    let τ : Fin m → ℝ := fun j ↦ if d j = 0 then 0 else sv j / (Real.sqrt 3 * d j)
    have hτ_nn : ∀ j : Fin m, 0 ≤ τ j := fun j ↦ by
      dsimp only [τ]; split_ifs
      · exact le_rfl
      · exact div_nonneg (hs_nn j) (mul_nonneg (Real.sqrt_nonneg _) (hd_nn j))
    have hτ_le_one : ∀ j : Fin m, τ j ≤ 1 := fun j ↦ by
      dsimp only [τ]; split_ifs with hdj
      · exact zero_le_one
      · exact (div_le_one (mul_pos (Real.sqrt_pos.mpr (by norm_num))
          (lt_of_le_of_ne (hd_nn j) (Ne.symm hdj)))).mpr (hs_le_d j)
    have hs_factor : ∀ j : Fin m, sv j = Real.sqrt 3 * τ j * d j := fun j ↦ by
      dsimp only [τ]; split_ifs with hdj
      · have h0 : sv j ≤ 0 := by simpa [hdj] using hs_le_d j
        rw [le_antisymm h0 (hs_nn j)]; ring
      · have hpos : 0 < Real.sqrt 3 * d j :=
          mul_pos (Real.sqrt_pos.mpr (by norm_num)) (lt_of_le_of_ne (hd_nn j) (Ne.symm hdj))
        field_simp [hpos.ne']
    let ρ : Fin m → ℝ := fun j ↦ Real.sqrt (1 - τ j ^ 2)
    have hτρ : ∀ j : Fin m, τ j ^ 2 + ρ j ^ 2 = 1 := fun j ↦ by
      dsimp only [ρ]; rw [Real.sq_sqrt (sub_nonneg.mpr (by nlinarith [hτ_nn j, hτ_le_one j]))]; ring
    let Msign : ℝ → Matrix (Fin (m + m)) (Fin m) ℝ := fun s ↦ Matrix.of fun i j ↦
      Fin.addCases (fun a ↦ if a = j then τ j else 0) (fun a ↦ if a = j then s * ρ j else 0) i
    have hM_orth : ∀ s : ℝ, s ^ 2 = 1 → (Msign s)ᵀ * Msign s = 1 := fun s hs2 ↦ by
      ext j₁ j₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, Msign, Matrix.of_apply,
        Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Matrix.one_apply]
      by_cases hj : j₁ = j₂
      · subst hj; simp only [ite_mul, mul_ite, mul_zero, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        calc τ j₁ * τ j₁ + (s * ρ j₁) * (s * ρ j₁) = τ j₁ ^ 2 + s ^ 2 * ρ j₁ ^ 2 := by ring
          _ = τ j₁ ^ 2 + 1 * ρ j₁ ^ 2 := by rw [hs2]
          _ = 1 := by linarith [hτρ j₁]
      · simp [hj, Ne.symm hj]
    let γm := stdGaussianColTuple r m; let μ₂ := γm.prod γm
    let Bmat : Matrix (Fin m) (Fin n) ℝ := Matrix.diagonal d * Usᵀ
    have hEB_int : Integrable (fun G ↦ supportSup K (colsToMatrix G * Bmat)) γm :=
      integrable_supportSup_colsToMatrix_mul hK_ne hK_cpt hK_sym Bmat
    have hM_prop : ∀ M : Matrix (Fin (m + m)) (Fin m) ℝ, Mᵀ * M = 1 →
        Integrable (fun p ↦ supportSup K (colsToMatrix (Fin.append p.1 p.2) * M * Bmat)) μ₂ ∧
        (∫ p, supportSup K (colsToMatrix (Fin.append p.1 p.2) * M * Bmat) ∂μ₂) =
          ∫ G, supportSup K (colsToMatrix G * Bmat) ∂γm := by
      intro M hM
      have hmulB : Continuous (fun X : Matrix (Fin r) (Fin m) ℝ ↦ supportSup K (X * Bmat)) :=
        (continuous_supportSup hK_ne hK_cpt hK_sym).comp
          (continuous_matrix fun i j ↦ by simp only [Matrix.mul_apply]; fun_prop)
      have h1 : μ₂.map (fun p ↦ colsToMatrix (Fin.append p.1 p.2) * M) = γm.map colsToMatrix := by
        rw [show (fun p : (Fin m → EuclideanSpace ℝ (Fin r)) ×
              (Fin m → EuclideanSpace ℝ (Fin r)) ↦ colsToMatrix (Fin.append p.1 p.2) * M) =
            (fun G : Fin (m + m) → EuclideanSpace ℝ (Fin r) ↦ colsToMatrix G * M) ∘
              (fun p ↦ Fin.append p.1 p.2) from rfl,
          ← Measure.map_map (continuous_colsToMatrix_mul_const M).measurable
            (measurable_finAppend r m), map_append_stdGaussianColTuple r m,
          map_colsToMatrix_mul_right_of_transpose_mul_self hM]
      have hmap_meas : Measurable (fun p : (Fin m → EuclideanSpace ℝ (Fin r)) ×
            (Fin m → EuclideanSpace ℝ (Fin r)) ↦ colsToMatrix (Fin.append p.1 p.2) * M) :=
        (continuous_colsToMatrix_mul_const M).measurable.comp (measurable_finAppend r m)
      refine ⟨?_, ?_⟩
      · have hint_gm := (integrable_map_measure hmulB.aestronglyMeasurable
          (continuous_colsToMatrix r m).measurable.aemeasurable).mpr hEB_int
        rw [← h1] at hint_gm
        exact (integrable_map_measure hmulB.aestronglyMeasurable hmap_meas.aemeasurable).mp hint_gm
      · have hi1 := integral_map (μ := μ₂) hmap_meas.aemeasurable
          (f := fun X : Matrix (Fin r) (Fin m) ℝ ↦ supportSup K (X * Bmat))
          hmulB.aestronglyMeasurable
        have hi2 := integral_map (μ := γm) (continuous_colsToMatrix r m).measurable.aemeasurable
          (f := fun X : Matrix (Fin r) (Fin m) ℝ ↦ supportSup K (X * Bmat))
          hmulB.aestronglyMeasurable
        rw [h1] at hi1; exact hi1.symm.trans hi2
    obtain ⟨hplus_int, hplus_eq⟩ := hM_prop (Msign 1) (hM_orth 1 (by norm_num))
    obtain ⟨hminus_int, hminus_eq⟩ := hM_prop (Msign (-1)) (hM_orth (-1) (by norm_num))
    have hfst_int : Integrable
        (fun p : (Fin m → EuclideanSpace ℝ (Fin r)) × (Fin m → EuclideanSpace ℝ (Fin r)) ↦
          supportSup K (colsToMatrix p.1 * (Matrix.diagonal τ * Bmat))) μ₂ :=
      (integrable_supportSup_colsToMatrix_mul hK_ne hK_cpt hK_sym
        (Matrix.diagonal τ * Bmat)).comp_fst γm
    have hpt_sym : ∀ p : (Fin m → EuclideanSpace ℝ (Fin r)) ×
        (Fin m → EuclideanSpace ℝ (Fin r)),
        2 * supportSup K (colsToMatrix p.1 * (Matrix.diagonal τ * Bmat)) ≤
          supportSup K (colsToMatrix (Fin.append p.1 p.2) * Msign 1 * Bmat) +
            supportSup K (colsToMatrix (Fin.append p.1 p.2) * Msign (-1) * Bmat) := fun p ↦ by
      have hmat_sum : (2 : ℝ) • (colsToMatrix p.1 * (Matrix.diagonal τ * Bmat)) =
          colsToMatrix (Fin.append p.1 p.2) * Msign 1 * Bmat +
            colsToMatrix (Fin.append p.1 p.2) * Msign (-1) * Bmat := by
        have hcol : ∀ s : ℝ, colsToMatrix (Fin.append p.1 p.2) * Msign s =
            colsToMatrix p.1 * Matrix.diagonal τ + s • (colsToMatrix p.2 * Matrix.diagonal ρ) :=
          fun s ↦ by
            ext i j; simp only [Matrix.mul_apply, colsToMatrix_apply, Msign, Matrix.of_apply,
              Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.addCases_left,
              Fin.addCases_right, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
              smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
        rw [hcol 1, hcol (-1), Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc]
        ext i j; simp; ring
      have h2 := supportSup_smul hK_ne hK_cpt hK_sym 2
        (colsToMatrix p.1 * (Matrix.diagonal τ * Bmat))
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hmat_sum] at h2
      linarith [supportSup_add_le hK_ne hK_cpt
        (colsToMatrix (Fin.append p.1 p.2) * Msign 1 * Bmat)
        (colsToMatrix (Fin.append p.1 p.2) * Msign (-1) * Bmat)]
    have hint_sym := integral_mono (hfst_int.const_mul 2) (hplus_int.add hminus_int) hpt_sym
    dsimp only [Pi.add_apply] at hint_sym
    rw [integral_const_mul, integral_add hplus_int hminus_int, hplus_eq, hminus_eq,
      show (∫ p : (Fin m → EuclideanSpace ℝ (Fin r)) ×
            (Fin m → EuclideanSpace ℝ (Fin r)),
            supportSup K (colsToMatrix p.1 * (Matrix.diagonal τ * Bmat)) ∂μ₂) =
          ∫ G, supportSup K (colsToMatrix G * (Matrix.diagonal τ * Bmat)) ∂γm by
        rw [integral_prod _ hfst_int]; simp [integral_const, probReal_univ]] at hint_sym
    have hV_scale : (∫ G, supportSup K (colsToMatrix G * Vᵀ) ∂(stdGaussianColTuple r k)) =
        Real.sqrt 3 *
          ∫ G, supportSup K (colsToMatrix G * (Matrix.diagonal τ * Bmat)) ∂γm := by
      have hVt_eq : Vᵀ = Vs * ((Real.sqrt 3 : ℝ) • (Matrix.diagonal τ * Bmat)) := by
        rw [hVeval, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.diagonal_transpose]
        congr 1; ext a j; dsimp only [Bmat]
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hs_factor]; ring
      rw [show (fun G : Fin k → EuclideanSpace ℝ (Fin r) ↦
            supportSup K (colsToMatrix G * Vᵀ)) =
          fun G ↦ Real.sqrt 3 *
            supportSup K (colsToMatrix G * Vs * (Matrix.diagonal τ * Bmat)) from by
        ext G; rw [hVt_eq, ← Matrix.mul_assoc, Matrix.mul_smul,
          supportSup_smul hK_ne hK_cpt hK_sym, abs_of_nonneg (Real.sqrt_nonneg _)],
        integral_const_mul, integral_supportSup_mul_right_orth hK_ne hK_cpt hK_sym hV_mat _]
    have hD_eq_W : (∫ G, supportSup K (colsToMatrix G * Bmat) ∂γm) =
        ∫ G, supportSup K (colsToMatrix G * crossExpectationMat V) ∂(stdGaussianColTuple r k) := by
      rw [← integral_supportSup_mul_right_orth hK_ne hK_cpt hK_sym hV_mat Bmat]
      congr 1; ext G
      rw [hD_eq, Matrix.mul_assoc Vs (Matrix.diagonal d) Usᵀ, Matrix.mul_assoc]
    have hstep : (∫ G, supportSup K (colsToMatrix G * (Matrix.diagonal τ * Bmat)) ∂γm) ≤
        ∫ G, supportSup K (colsToMatrix G * Bmat) ∂γm := by linarith
    rw [hV_scale]
    exact (mul_le_mul_of_nonneg_left (hstep.trans_eq hD_eq_W) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left
        (integral_supportSup_mul_crossExpectationMat_le hK_ne hK_cpt hK_sym hV0)
        (Real.sqrt_nonneg _))

/-- **Lemma 4.1 (`\label{lem:cross}`, right compression)**:
for any nonempty, compact, convex, negation-symmetric set `K ⊆ Matrix (Fin r) (Fin n) ℝ` and any
`V : Matrix (Fin n) (Fin k) ℝ` with `Matrix.matrixFrobNorm V ≤ 1`,
`𝔼_{G} α(G V^T) ≤ √3 * 𝔼_{g, h} α(g h^T)`. -/
theorem integral_supportSup_mul_transpose_le {r n k : ℕ}
    {K : Set (Matrix (Fin r) (Fin n) ℝ)} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_sym : ∀ A ∈ K, -A ∈ K) {V : Matrix (Fin n) (Fin k) ℝ}
    (hV : Matrix.matrixFrobNorm V ≤ 1) :
    (∫ G : Matrix (Fin r) (Fin k) ℝ, supportSup K (G * Vᵀ)
      ∂(TauCeti.Probability.stdGaussianMatrix r k)) ≤
      Real.sqrt 3 *
        ∫ gh, supportSup K (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp) ∂(stdGaussianPair r n) := by
  rw [← (measurePreserving_colsToMatrix r k).integral_comp
    (colsToMatrixMeasEquiv r k).measurableEmbedding
    (fun G : Matrix (Fin r) (Fin k) ℝ ↦ supportSup K (G * Vᵀ))]
  exact integral_supportSup_colsToMatrix_mul_transpose_le hK_ne hK_cpt hK_sym hV

/-- Transpose duality for `supportSup`: pushing `K` forward under matrix transposition satisfies
`supportSup K X = supportSup (Matrix.transpose '' K) Xᵀ`. -/
theorem supportSup_transpose_eq {r n : ℕ}
    {K : Set (Matrix (Fin r) (Fin n) ℝ)} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_sym : ∀ A ∈ K, -A ∈ K) :
    ∃ Kt : Set (Matrix (Fin n) (Fin r) ℝ),
      Kt.Nonempty ∧ IsCompact Kt ∧ (∀ B ∈ Kt, -B ∈ Kt) ∧
      ∀ X : Matrix (Fin r) (Fin n) ℝ, supportSup K X = supportSup Kt Xᵀ := by
  let Kt : Set (Matrix (Fin n) (Fin r) ℝ) := Matrix.transpose '' K
  refine ⟨Kt, hK_ne.image _, hK_cpt.image (continuous_matrix fun i j ↦ by
    simp only [Matrix.transpose_apply]; fun_prop), ?_, fun X ↦ ?_⟩
  · rintro _ ⟨A, hA, rfl⟩; exact ⟨-A, hK_sym A hA, Matrix.transpose_neg A⟩
  · simp only [supportSup_def, Kt, Set.image_image]
    congr 1; ext t; simp only [Set.mem_image]
    refine ⟨fun ⟨A, hA, h⟩ ↦ ⟨A, hA, ?_⟩, fun ⟨A, hA, h⟩ ↦ ⟨A, hA, ?_⟩⟩
    · rw [← h, frobeniusBilin_apply, Finset.sum_comm]; simp [Matrix.transpose_apply]
    · rw [← h, frobeniusBilin_apply, Finset.sum_comm]; simp [Matrix.transpose_apply]

/-- **Lemma 4.1 (`\label{lem:cross}`, left compression)**:
for any nonempty, compact, convex, negation-symmetric set `K ⊆ Matrix (Fin r) (Fin n) ℝ` and any
`U : Matrix (Fin r) (Fin k) ℝ` with `Matrix.matrixFrobNorm U ≤ 1`,
`𝔼_{H} α(U H^T) ≤ √3 * 𝔼_{g, h} α(g h^T)`. -/
theorem integral_supportSup_mul_transpose_left_le {r n k : ℕ}
    {K : Set (Matrix (Fin r) (Fin n) ℝ)} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_sym : ∀ A ∈ K, -A ∈ K) {U : Matrix (Fin r) (Fin k) ℝ}
    (hU : Matrix.matrixFrobNorm U ≤ 1) :
    (∫ H : Matrix (Fin n) (Fin k) ℝ, supportSup K (U * Hᵀ)
      ∂(TauCeti.Probability.stdGaussianMatrix n k)) ≤
      Real.sqrt 3 *
        ∫ gh, supportSup K (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp) ∂(stdGaussianPair r n) := by
  obtain ⟨Kt, hKt_ne, hKt_cpt, hKt_sym, hsupp_tr⟩ := supportSup_transpose_eq hK_ne hK_cpt hK_sym
  have hW_tr : (∫ gh, supportSup Kt (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp)
        ∂(stdGaussianPair n r)) =
      ∫ gh, supportSup K (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp) ∂(stdGaussianPair r n) := by
    have hswap : MeasurePreserving MeasurableEquiv.prodComm
        (stdGaussianPair n r) (stdGaussianPair r n) := by
      rw [stdGaussianPair_def, stdGaussianPair_def]; exact Measure.measurePreserving_swap
    rw [← hswap.integral_comp'
      (g := fun gh ↦ supportSup K (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp))]
    refine integral_congr_ae (Eventually.of_forall fun gh ↦ ?_)
    dsimp only; rw [hsupp_tr]; congr 1; ext i j
    simp [Matrix.vecMulVec_apply, MeasurableEquiv.prodComm, mul_comm]
  have h1 := integral_supportSup_mul_transpose_le (k := k) hKt_ne hKt_cpt hKt_sym hU
  rw [hW_tr] at h1
  exact (integral_congr_ae (Eventually.of_forall fun H ↦ by
    rw [hsupp_tr, Matrix.transpose_mul, Matrix.transpose_transpose])).trans_le h1

end Papers.arxiv_2609_23558
end

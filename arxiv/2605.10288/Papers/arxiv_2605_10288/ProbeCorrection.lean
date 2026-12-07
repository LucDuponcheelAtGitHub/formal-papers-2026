module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Probability.ConditionalExpectation
public import Papers.arxiv_2605_10288.SubspaceOperators
public import Papers.arxiv_2605_10288.WeingartenMoments
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Rademacher Bi-Probe Bias Correction and Cross-Layer Probe Cancellation

Formalizes Rademacher sign vectors and uniform bi-probe probability measures, rank-one outer
matrices, vanilla sketch-then-lift HVP/JVP estimators, single-layer and multilayer Rademacher
bi-probe corrected HVP estimators (`corrHVP` and `multilayerCorrHVP`), lifted algorithm directions,
deterministic Frobenius norm bounds on probe correction terms, and cross-layer global-probe
cancellation from *BROS: Bias-Corrected Randomized Subspaces for Memory-Efficient Single-Loop
Bilevel Optimization* (`arXiv:2605.10288v2`).

## Main declarations

* `rademacherSign`, `rademacherSignVec`, `IsRademacherVec`, `boolUniformMeasure`,
  `rademacherVecMeasure`, `LayerBiProbe`, `layerBiProbeMeasure`,
  `integral_comp_measurePreserving_finite`: Rademacher sign vectors, Frobenius norm identities on
  `Matrix.vecMulVec`, and uniform Rademacher bi-probe probability measures with exact first and
  second moments.
* `naiveLiftedHVP`, `naiveLiftedJVP`, `multilayerNaiveLiftedHVP`, `multilayerNaiveLiftedJVP`,
  `corrTermC`, `corrTermBSharp`, `corrHVP`, `globalProbeBlock`, `maskedLiftedHVP`,
  `diagCorrHVPBlock`, `multilayerCorrHVP`, `liftedDirV`, `liftedDirW`, `liftedDirS`: single-layer
  and multilayer estimators, lifted directions, and deterministic Rademacher Frobenius norm bounds.
* `probeOutSelf`, `probeOutCross`, `probeVecVSelf`, `probeVecVCross`, `probeVecWSelf`,
  `probeVecWCross`, `condExp_rademacher_eq_zero_of_indep`, `condExp_cross_probe_trace_eq_zero`,
  `condExp_cross_probe_sharp_eq_zero`, `condExp_corrTermC_add_cross`,
  `condExp_corrTermBSharp_add_cross`, `integral_layerBiProbeMeasure_cross_trace_eq_zero`,
  `integral_layerBiProbeMeasure_cross_sharp_eq_zero`,
  `integral_layerBiProbeMeasure_diagCorrHVPBlock`: cross-layer global-probe cancellation under both
  general conditional expectations and uniform bi-probe integration.

## Source correspondence

* Section 2.2–2.3, Appendix B.1, and Lemma 4 second-moment probe bounds ↔ `naiveLiftedHVP`,
  `naiveLiftedJVP`, `corrTermC`,
  `corrTermBSharp`, `corrHVP`, `corrHVP_eq_rational`, `globalProbeBlock`, `maskedLiftedHVP`,
  `diagCorrHVPBlock`, `multilayerCorrHVP`, `liftedDirV`, `liftedDirW`, `liftedDirS`,
  `norm_globalProbeBlock_sq`, `norm_corrTermC_sq_le`, `norm_corrTermBSharp_vecMulVec_sq_le`,
  `norm_corrTermBSharp_scaledHaarProj_sq_le`.
* Lemma 3 ↔ `probeOutSelf`, `probeOutCross`,
  `condExp_rademacher_eq_zero_of_indep`, `condExp_cross_probe_trace_eq_zero`,
  `condExp_cross_probe_sharp_eq_zero`, `condExp_corrTermC_add_cross`,
  `condExp_corrTermBSharp_add_cross`, `integral_layerBiProbeMeasure_cross_trace_eq_zero`,
  `integral_layerBiProbeMeasure_cross_sharp_eq_zero`,
  `integral_layerBiProbeMeasure_diagCorrHVPBlock`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2605_10288

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Part 1: Rademacher Sign Vectors, Rank-One Outer Matrices, and Bi-Probe Measures -/

/-- Rademacher sign map sending `true` to `+1` and `false` to `-1`. -/
def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

theorem rademacherSign_def (b : Bool) : rademacherSign b = if b then 1 else -1 := rfl

@[simp, grind =] theorem rademacherSign_true : rademacherSign true = 1 := rfl
@[simp, grind =] theorem rademacherSign_false : rademacherSign false = -1 := rfl

@[simp, grind =] theorem rademacherSign_sq (b : Bool) : rademacherSign b ^ 2 = 1 := by
  cases b <;> norm_num [rademacherSign]

@[simp, grind =] theorem rademacherSign_mul_self (b : Bool) :
    rademacherSign b * rademacherSign b = 1 := by
  cases b <;> norm_num [rademacherSign]

@[simp, grind =] theorem abs_rademacherSign (b : Bool) : |rademacherSign b| = 1 := by
  cases b <;> norm_num [rademacherSign]

/-- Coordinatewise Rademacher sign vector in $\{-1, 1\}^d$ associated with a Boolean tuple. -/
def rademacherSignVec {d : ℕ} (s : Fin d → Bool) : Fin d → ℝ := fun i ↦ rademacherSign (s i)

theorem rademacherSignVec_def {d : ℕ} (s : Fin d → Bool) :
    rademacherSignVec s = fun i ↦ rademacherSign (s i) := rfl

@[simp, grind =] theorem rademacherSignVec_apply {d : ℕ} (s : Fin d → Bool) (i : Fin d) :
    rademacherSignVec s i = rademacherSign (s i) := rfl

/-- Predicate stating that every coordinate of $v \in \mathbb{R}^d$ lies in $\{1, -1\}$. -/
def IsRademacherVec {d : ℕ} (v : Fin d → ℝ) : Prop := ∀ i : Fin d, v i = 1 ∨ v i = -1

theorem isRademacherVec_iff {d : ℕ} {v : Fin d → ℝ} :
    IsRademacherVec v ↔ ∀ i : Fin d, v i = 1 ∨ v i = -1 := Iff.rfl

/-- Every `rademacherSignVec s` satisfies `IsRademacherVec`. -/
theorem isRademacherVec_rademacherSignVec {d : ℕ} (s : Fin d → Bool) :
    IsRademacherVec (rademacherSignVec s) := fun i ↦ by
  rcases Bool.eq_false_or_eq_true (s i) with h | h <;> simp [rademacherSignVec_apply, h]

/-- Every coordinate of a Rademacher vector has unit square. -/
theorem IsRademacherVec.sq_eq_one {d : ℕ} {v : Fin d → ℝ} (hv : IsRademacherVec v) (i : Fin d) :
    v i ^ 2 = 1 := by
  rcases hv i with h | h <;> simp [h]

/-- Every coordinate of a Rademacher vector satisfies $v_i \cdot v_i = 1$. -/
theorem IsRademacherVec.mul_self_eq_one {d : ℕ} {v : Fin d → ℝ} (hv : IsRademacherVec v)
    (i : Fin d) : v i * v i = 1 := by
  rcases hv i with h | h <;> simp [h]

/-- Every coordinate of a Rademacher vector has unit absolute value. -/
theorem IsRademacherVec.abs_eq_one {d : ℕ} {v : Fin d → ℝ} (hv : IsRademacherVec v) (i : Fin d) :
    |v i| = 1 := by
  rcases hv i with h | h <;> simp [h]

/-- Sum of squared coordinates of $v \in \{-1, 1\}^d$ equals $d$. -/
theorem IsRademacherVec.sum_sq {d : ℕ} {v : Fin d → ℝ} (hv : IsRademacherVec v) :
    (∑ i : Fin d, v i ^ 2) = (d : ℝ) := by
  simp [hv.sq_eq_one]

private theorem matrix_frobenius_norm_sq_sum {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    ‖A‖ ^ 2 = ∑ a : Fin p, ∑ b : Fin q, A a b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simpa [sq] using Matrix.frobenius_real_inner_eq_sum_mul A A

/-- Squared Frobenius norm of a rank-one outer product `Matrix.vecMulVec v w`. -/
theorem norm_vecMulVec_sq {p q : ℕ} (v : Fin p → ℝ) (w : Fin q → ℝ) :
    ‖Matrix.vecMulVec v w‖ ^ 2 = (∑ a : Fin p, v a ^ 2) * (∑ b : Fin q, w b ^ 2) := by
  rw [matrix_frobenius_norm_sq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by simp [Matrix.vecMulVec_apply, mul_pow]

/-- For Rademacher vectors $\xi \in \{-1, 1\}^r$ and $u \in \{-1, 1\}^n$,
$\|\xi u^\top\|_F^2 = r n$. -/
theorem norm_vecMulVec_sq_of_isRademacherVec {r n : ℕ} {ξ : Fin r → ℝ} {u : Fin n → ℝ}
    (hξ : IsRademacherVec ξ) (hu : IsRademacherVec u) :
    ‖Matrix.vecMulVec ξ u‖ ^ 2 = (r : ℝ) * (n : ℝ) := by
  rw [norm_vecMulVec_sq, hξ.sum_sq, hu.sum_sq]

/-- Uniform probability measure $\frac{1}{2}(\delta_{\mathrm{true}} + \delta_{\mathrm{false}})$ on
`Bool`. -/
def boolUniformMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

/-- `boolUniformMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBoolUniformMeasure : IsProbabilityMeasure boolUniformMeasure where
  measure_univ := by
    simp only [boolUniformMeasure, smul_apply, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- Bochner integral over `boolUniformMeasure` as the unweighted two-point average. -/
theorem integral_boolUniformMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂boolUniformMeasure = (2⁻¹ : ℝ) • (f true + f false) := by
  rw [integral_fintype Integrable.of_finite]
  have htrue : boolUniformMeasure.real {true} = 2⁻¹ := by
    simp [measureReal_def, boolUniformMeasure]
  have hfalse : boolUniformMeasure.real {false} = 2⁻¹ := by
    simp [measureReal_def, boolUniformMeasure]
  have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
  rw [huniv, Finset.sum_pair (by decide : (true : Bool) ≠ false), htrue, hfalse, ← smul_add]

@[simp] theorem integral_rademacherSign : ∫ b, rademacherSign b ∂boolUniformMeasure = 0 := by
  rw [integral_boolUniformMeasure]; norm_num

/-- Uniform product probability measure on Boolean sign tuples `Fin d → Bool`. -/
def rademacherVecMeasure (d : ℕ) : Measure (Fin d → Bool) :=
  Measure.pi (fun _ : Fin d ↦ boolUniformMeasure)

/-- `rademacherVecMeasure d` is a probability measure. -/
instance instIsProbabilityMeasureRademacherVecMeasure (d : ℕ) :
    IsProbabilityMeasure (rademacherVecMeasure d) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Pushing forward a Bochner integral along a measure-preserving map onto a finite measurable
singleton space. -/
theorem integral_comp_measurePreserving_finite {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [Finite β] [MeasurableSingletonClass β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν]
    {f : α → β} (hf : MeasurePreserving f μ ν) (g : β → E) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable]
  rw [hf.map_eq]
  exact Integrable.of_finite.aestronglyMeasurable

/-- Coordinate evaluation `s ↦ s i` preserves `rademacherVecMeasure d` onto `boolUniformMeasure`. -/
theorem measurePreserving_eval_rademacherVecMeasure (d : ℕ) (i : Fin d) :
    MeasurePreserving (Function.eval i) (rademacherVecMeasure d) boolUniformMeasure :=
  MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ boolUniformMeasure) i

/-- Distinct coordinate pair `s ↦ (s i, s j)` ($i \ne j$) preserves `rademacherVecMeasure d` onto
`boolUniformMeasure.prod boolUniformMeasure`. -/
theorem measurePreserving_pair_rademacherVecMeasure {d : ℕ} {i j : Fin d} (hne : i ≠ j) :
    MeasurePreserving (fun s : Fin d → Bool ↦ (s i, s j)) (rademacherVecMeasure d)
      (boolUniformMeasure.prod boolUniformMeasure) := by
  have h1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin d ↦ boolUniformMeasure) (fun k : Fin d ↦ k = i)
  have h2a := @MeasureTheory.measurePreserving_eval {k : Fin d // k = i} (fun _ ↦ Bool)
    (Subtype.fintype (fun k : Fin d ↦ k = i)) _ (fun _ ↦ boolUniformMeasure) _ ⟨i, rfl⟩
  have h2b := MeasureTheory.measurePreserving_eval
    (μ := fun _ : {k : Fin d // k ≠ i} ↦ boolUniformMeasure) ⟨j, hne.symm⟩
  exact (h2a.prod h2b).comp h1

/-- Zero first moment of each Rademacher coordinate: $\mathbb{E}[v_i] = 0$. -/
theorem integral_rademacherSignVec_apply {d : ℕ} (i : Fin d) :
    ∫ s, rademacherSignVec s i ∂rademacherVecMeasure d = 0 := by
  have hmp := measurePreserving_eval_rademacherVecMeasure d i
  simpa [rademacherSignVec_apply] using
    integral_comp_measurePreserving_finite hmp rademacherSign

/-- Isotropic second moment of Rademacher coordinates:
$\mathbb{E}[v_i v_j] = \delta_{i j}$. -/
theorem integral_rademacherSignVec_mul {d : ℕ} (i j : Fin d) :
    ∫ s, rademacherSignVec s i * rademacherSignVec s j ∂rademacherVecMeasure d =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]
    have hmp := measurePreserving_pair_rademacherVecMeasure hij
    have h := integral_comp_measurePreserving_finite hmp
      (fun p : Bool × Bool ↦ rademacherSign p.1 * rademacherSign p.2)
    simpa [rademacherSignVec_apply, integral_prod_mul] using h

/-- Isotropic outer-product expectation $\mathbb{E}[v v^\top] = I_d$ under
`rademacherVecMeasure d`. -/
theorem integral_vecMulVec_rademacherSignVec (d : ℕ) :
    ∫ s, Matrix.vecMulVec (rademacherSignVec s) (rademacherSignVec s)
      ∂rademacherVecMeasure d = 1 := by
  ext i j
  rw [eval_integral_matrix Integrable.of_finite]
  simp only [Matrix.vecMulVec_apply, integral_rademacherSignVec_mul, Matrix.one_apply]

/-- Column-extraction identity $\mathbb{E}[(A u)_a u_j] = A_{a j}$ under
`rademacherVecMeasure d`. -/
theorem integral_mulVec_mul_rademacherSignVec {p d : ℕ} (A : Matrix (Fin p) (Fin d) ℝ)
    (a : Fin p) (j : Fin d) :
    ∫ s, A.mulVec (rademacherSignVec s) a * rademacherSignVec s j ∂rademacherVecMeasure d =
      A a j := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have hterm : ∀ k : Fin d,
      ∫ s, A a k * rademacherSignVec s k * rademacherSignVec s j ∂rademacherVecMeasure d =
        if k = j then A a k else 0 := fun k ↦ by
    simp_rw [mul_assoc, integral_const_mul, integral_rademacherSignVec_mul, mul_ite, mul_one,
      mul_zero]
  simp_rw [hterm]
  simp

/-- Multilayer Boolean bi-probe configuration space
$\prod_{\ell=1}^L (\{\mathrm{false}, \mathrm{true}\}^{n_\ell} \times
\{\mathrm{false}, \mathrm{true}\}^{r_\ell})$. -/
abbrev LayerBiProbe {L : ℕ} (r n : Fin L → ℕ) : Type :=
  ∀ ℓ : Fin L, (Fin (n ℓ) → Bool) × (Fin (r ℓ) → Bool)

/-- Uniform independent product probability measure on `LayerBiProbe r n`. -/
def layerBiProbeMeasure {L : ℕ} (r n : Fin L → ℕ) : Measure (LayerBiProbe r n) :=
  Measure.pi (fun ℓ : Fin L ↦ (rademacherVecMeasure (n ℓ)).prod (rademacherVecMeasure (r ℓ)))

/-- `layerBiProbeMeasure r n` is a probability measure. -/
instance instIsProbabilityMeasureLayerBiProbeMeasure {L : ℕ} (r n : Fin L → ℕ) :
    IsProbabilityMeasure (layerBiProbeMeasure r n) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Right Rademacher probe family $u_\ell \in \{-1, 1\}^{n_\ell}$ extracted from a
`LayerBiProbe`. -/
def layerProbeU {L : ℕ} {r n : Fin L → ℕ} (p : LayerBiProbe r n) (ℓ : Fin L) : Fin (n ℓ) → ℝ :=
  rademacherSignVec (p ℓ).1

/-- Left Rademacher probe family $\xi_\ell \in \{-1, 1\}^{r_\ell}$ extracted from a
`LayerBiProbe`. -/
def layerProbeXi {L : ℕ} {r n : Fin L → ℕ} (p : LayerBiProbe r n) (ℓ : Fin L) : Fin (r ℓ) → ℝ :=
  rademacherSignVec (p ℓ).2

@[simp, grind =] theorem layerProbeU_apply {L : ℕ} {r n : Fin L → ℕ} (p : LayerBiProbe r n)
    (ℓ : Fin L) : layerProbeU p ℓ = rademacherSignVec (p ℓ).1 := rfl

@[simp, grind =] theorem layerProbeXi_apply {L : ℕ} {r n : Fin L → ℕ} (p : LayerBiProbe r n)
    (ℓ : Fin L) : layerProbeXi p ℓ = rademacherSignVec (p ℓ).2 := rfl

theorem isRademacherVec_layerProbeU {L : ℕ} {r n : Fin L → ℕ} (p : LayerBiProbe r n) (ℓ : Fin L) :
    IsRademacherVec (layerProbeU p ℓ) :=
  isRademacherVec_rademacherSignVec (p ℓ).1

theorem isRademacherVec_layerProbeXi {L : ℕ} {r n : Fin L → ℕ} (p : LayerBiProbe r n) (ℓ : Fin L) :
    IsRademacherVec (layerProbeXi p ℓ) :=
  isRademacherVec_rademacherSignVec (p ℓ).2

/-- Layer evaluation `p ↦ p ℓ` preserves `layerBiProbeMeasure r n` onto the single-layer product
Rademacher measure. -/
theorem measurePreserving_eval_layerBiProbeMeasure {L : ℕ} (r n : Fin L → ℕ) (ℓ : Fin L) :
    MeasurePreserving (Function.eval ℓ) (layerBiProbeMeasure r n)
      ((rademacherVecMeasure (n ℓ)).prod (rademacherVecMeasure (r ℓ))) :=
  MeasureTheory.measurePreserving_eval
    (fun i : Fin L ↦ (rademacherVecMeasure (n i)).prod (rademacherVecMeasure (r i))) ℓ

/-- Projection `p ↦ (p ℓ).1` preserves `layerBiProbeMeasure r n` onto
`rademacherVecMeasure (n ℓ)`. -/
theorem measurePreserving_fst_layerBiProbeMeasure {L : ℕ} (r n : Fin L → ℕ) (ℓ : Fin L) :
    MeasurePreserving (fun p : LayerBiProbe r n ↦ (p ℓ).1) (layerBiProbeMeasure r n)
      (rademacherVecMeasure (n ℓ)) :=
  MeasureTheory.measurePreserving_fst.comp (measurePreserving_eval_layerBiProbeMeasure r n ℓ)

/-- Projection `p ↦ (p ℓ).2` preserves `layerBiProbeMeasure r n` onto
`rademacherVecMeasure (r ℓ)`. -/
theorem measurePreserving_snd_layerBiProbeMeasure {L : ℕ} (r n : Fin L → ℕ) (ℓ : Fin L) :
    MeasurePreserving (fun p : LayerBiProbe r n ↦ (p ℓ).2) (layerBiProbeMeasure r n)
      (rademacherVecMeasure (r ℓ)) :=
  MeasureTheory.measurePreserving_snd.comp (measurePreserving_eval_layerBiProbeMeasure r n ℓ)

/-! ### Part 2: Vanilla Lifted HVP/JVP, `corrHVP`, `multilayerCorrHVP`, and Probe Norm Bounds

Source: Section 2.2–2.3, Appendix B.1, and Lemma 4 second-moment probe bounds. -/

/-- Vanilla single-layer sketch-then-lift HVP estimator $P \tilde{\mathcal{H}}[P^\top Z]$. -/
def naiveLiftedHVP {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (H_tilde : Matrix (Fin r) (Fin n) ℝ → Matrix (Fin r) (Fin n) ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  P * H_tilde (Pᵀ * Z)

@[simp, grind =] theorem naiveLiftedHVP_apply {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (H_tilde : Matrix (Fin r) (Fin n) ℝ → Matrix (Fin r) (Fin n) ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) : naiveLiftedHVP P H_tilde Z = P * H_tilde (Pᵀ * Z) := rfl

/-- Vanilla single-layer projected JVP estimator $\tilde{\mathcal{J}}[P^\top Z]$. -/
def naiveLiftedJVP {X : Type*} {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (J_tilde : Matrix (Fin r) (Fin n) ℝ → X) (Z : Matrix (Fin m) (Fin n) ℝ) : X :=
  J_tilde (Pᵀ * Z)

@[simp, grind =] theorem naiveLiftedJVP_apply {X : Type*} {m r n : ℕ}
    (P : Matrix (Fin m) (Fin r) ℝ) (J_tilde : Matrix (Fin r) (Fin n) ℝ → X)
    (Z : Matrix (Fin m) (Fin n) ℝ) : naiveLiftedJVP P J_tilde Z = J_tilde (Pᵀ * Z) := rfl

/-- Vanilla multilayer sketch-then-lift HVP estimator
$\boldsymbol{P} \tilde{\mathcal{H}}[\boldsymbol{P}^\top \boldsymbol{Z}]$. -/
def multilayerNaiveLiftedHVP {L : ℕ} {m r n : Fin L → ℕ} (P : LayerProjector m r)
    (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (Z : MatrixBlockSpace m n) : MatrixBlockSpace m n :=
  projLift P (H_tilde (projCompress P Z))

@[simp, grind =] theorem multilayerNaiveLiftedHVP_def {L : ℕ} {m r n : Fin L → ℕ}
    (P : LayerProjector m r) (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (Z : MatrixBlockSpace m n) :
    multilayerNaiveLiftedHVP P H_tilde Z = projLift P (H_tilde (projCompress P Z)) := rfl

/-- Vanilla multilayer projected JVP estimator
$\tilde{\mathcal{J}}[\boldsymbol{P}^\top \boldsymbol{Z}]$. -/
def multilayerNaiveLiftedJVP {X : Type*} {L : ℕ} {m r n : Fin L → ℕ} (P : LayerProjector m r)
    (J_tilde : MatrixBlockSpace r n → X) (Z : MatrixBlockSpace m n) : X :=
  J_tilde (projCompress P Z)

@[simp, grind =] theorem multilayerNaiveLiftedJVP_def {X : Type*} {L : ℕ} {m r n : Fin L → ℕ}
    (P : LayerProjector m r) (J_tilde : MatrixBlockSpace r n → X) (Z : MatrixBlockSpace m n) :
    multilayerNaiveLiftedJVP P J_tilde Z = J_tilde (projCompress P Z) := rfl

/-- Single-layer bi-probe trace-nuisance correction term
$\widehat{C} := Z ((M^\top \xi) u^\top)$. -/
def corrTermC {m r n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin r) (Fin n) ℝ)
    (u : Fin n → ℝ) (ξ : Fin r → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Z * Matrix.vecMulVec (Mᵀ.mulVec ξ) u

theorem corrTermC_def {m r n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin r) (Fin n) ℝ)
    (u : Fin n → ℝ) (ξ : Fin r → ℝ) :
    corrTermC Z M u ξ = Z * Matrix.vecMulVec (Mᵀ.mulVec ξ) u := rfl

@[simp] theorem corrTermC_zero {m r n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin n → ℝ) (ξ : Fin r → ℝ) : corrTermC Z (0 : Matrix (Fin r) (Fin n) ℝ) u ξ = 0 := by
  ext a b; simp [corrTermC, Matrix.mul_apply]

theorem corrTermC_add {m r n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ)
    (M₁ M₂ : Matrix (Fin r) (Fin n) ℝ) (u : Fin n → ℝ) (ξ : Fin r → ℝ) :
    corrTermC Z (M₁ + M₂) u ξ = corrTermC Z M₁ u ξ + corrTermC Z M₂ u ξ := by
  ext a b
  simp [corrTermC, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.add_mulVec, mul_add, add_mul,
    Finset.sum_add_distrib]

theorem corrTermC_smul {m r n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (M : Matrix (Fin r) (Fin n) ℝ) (u : Fin n → ℝ) (ξ : Fin r → ℝ) :
    corrTermC Z (c • M) u ξ = c • corrTermC Z M u ξ := by
  ext a b
  simp [corrTermC, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_mulVec, Finset.mul_sum,
    mul_left_comm]

theorem corrTermC_sub {m r n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ)
    (M₁ M₂ : Matrix (Fin r) (Fin n) ℝ) (u : Fin n → ℝ) (ξ : Fin r → ℝ) :
    corrTermC Z (M₁ - M₂) u ξ = corrTermC Z M₁ u ξ - corrTermC Z M₂ u ξ := by
  rw [sub_eq_add_neg, corrTermC_add, ← neg_one_smul ℝ M₂, corrTermC_smul, neg_one_smul,
    sub_eq_add_neg]

/-- Continuous linear map $M \mapsto \widehat{C}(Z, M, u, \xi)$ for fixed $(Z, u, \xi)$. -/
def corrTermCCLM {m r n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ) (ξ : Fin r → ℝ) :
    Matrix (Fin r) (Fin n) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun M := corrTermC Z M u ξ
  map_add' M₁ M₂ := corrTermC_add Z M₁ M₂ u ξ
  map_smul' c M := corrTermC_smul Z c M u ξ
  cont := by
    refine continuous_matrix fun a b ↦ ?_
    simp only [corrTermC_def, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    fun_prop

@[simp, grind =] theorem corrTermCCLM_apply {m r n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin n → ℝ) (ξ : Fin r → ℝ) (M : Matrix (Fin r) (Fin n) ℝ) :
    corrTermCCLM Z u ξ M = corrTermC Z M u ξ := rfl

/-- Single-layer bi-probe transpose-nuisance correction term
$\widehat{B}_\sharp := P (\xi ((M^\top (P^\top Z u))^\top))$. -/
def corrTermBSharp {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ) (Z : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin r) (Fin n) ℝ) (u : Fin n → ℝ) (ξ : Fin r → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  P * Matrix.vecMulVec ξ (Mᵀ.mulVec ((Pᵀ * Z).mulVec u))

theorem corrTermBSharp_def {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin r) (Fin n) ℝ)
    (u : Fin n → ℝ) (ξ : Fin r → ℝ) :
    corrTermBSharp P Z M u ξ = P * Matrix.vecMulVec ξ (Mᵀ.mulVec ((Pᵀ * Z).mulVec u)) := rfl

@[simp] theorem corrTermBSharp_zero {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ) (ξ : Fin r → ℝ) :
    corrTermBSharp P Z (0 : Matrix (Fin r) (Fin n) ℝ) u ξ = 0 := by
  ext a b; simp [corrTermBSharp, Matrix.mul_apply]

theorem corrTermBSharp_add {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) (M₁ M₂ : Matrix (Fin r) (Fin n) ℝ)
    (u : Fin n → ℝ) (ξ : Fin r → ℝ) :
    corrTermBSharp P Z (M₁ + M₂) u ξ =
      corrTermBSharp P Z M₁ u ξ + corrTermBSharp P Z M₂ u ξ := by
  ext a b
  simp [corrTermBSharp, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.add_mul,
    Matrix.add_mulVec, mul_add, Finset.sum_add_distrib]

theorem corrTermBSharp_smul {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (M : Matrix (Fin r) (Fin n) ℝ)
    (u : Fin n → ℝ) (ξ : Fin r → ℝ) :
    corrTermBSharp P Z (c • M) u ξ = c • corrTermBSharp P Z M u ξ := by
  ext a b
  simp [corrTermBSharp, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_mulVec,
    Finset.mul_sum, mul_left_comm]

theorem corrTermBSharp_sub {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) (M₁ M₂ : Matrix (Fin r) (Fin n) ℝ)
    (u : Fin n → ℝ) (ξ : Fin r → ℝ) :
    corrTermBSharp P Z (M₁ - M₂) u ξ =
      corrTermBSharp P Z M₁ u ξ - corrTermBSharp P Z M₂ u ξ := by
  rw [sub_eq_add_neg, corrTermBSharp_add, ← neg_one_smul ℝ M₂, corrTermBSharp_smul, neg_one_smul,
    sub_eq_add_neg]

/-- Continuous linear map $M \mapsto \widehat{B}_\sharp(P, Z, M, u, \xi)$ for fixed
$(P, Z, u, \xi)$. -/
def corrTermBSharpCLM {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ) (Z : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin n → ℝ) (ξ : Fin r → ℝ) :
    Matrix (Fin r) (Fin n) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun M := corrTermBSharp P Z M u ξ
  map_add' M₁ M₂ := corrTermBSharp_add P Z M₁ M₂ u ξ
  map_smul' c M := corrTermBSharp_smul P Z c M u ξ
  cont := by
    refine continuous_matrix fun a b ↦ ?_
    simp only [corrTermBSharp_def, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply]
    fun_prop

@[simp, grind =] theorem corrTermBSharpCLM_apply {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ) (ξ : Fin r → ℝ) (M : Matrix (Fin r) (Fin n) ℝ) :
    corrTermBSharpCLM P Z u ξ M = corrTermBSharp P Z M u ξ := rfl

/-- Single-layer bias-corrected HVP estimator $\mathrm{CorrHVP}(P, Z, \tilde{\mathcal{H}}; u, \xi)$
combining the vanilla lifted HVP with the Rademacher bi-probe correction terms. -/
def corrHVP {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ) (Z : Matrix (Fin m) (Fin n) ℝ)
    (H_tilde : Matrix (Fin r) (Fin n) ℝ → Matrix (Fin r) (Fin n) ℝ)
    (u : Fin n → ℝ) (ξ : Fin r → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  corrCoeffA m r • naiveLiftedHVP P H_tilde Z -
    corrCoeffB m r • corrTermBSharp P Z (H_tilde (Matrix.vecMulVec ξ u)) u ξ -
    corrCoeffC m r • corrTermC Z (H_tilde (Matrix.vecMulVec ξ u)) u ξ

theorem corrHVP_def {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ) (Z : Matrix (Fin m) (Fin n) ℝ)
    (H_tilde : Matrix (Fin r) (Fin n) ℝ → Matrix (Fin r) (Fin n) ℝ)
    (u : Fin n → ℝ) (ξ : Fin r → ℝ) :
    corrHVP P Z H_tilde u ξ =
      corrCoeffA m r • naiveLiftedHVP P H_tilde Z -
        corrCoeffB m r • corrTermBSharp P Z (H_tilde (Matrix.vecMulVec ξ u)) u ξ -
        corrCoeffC m r • corrTermC Z (H_tilde (Matrix.vecMulVec ξ u)) u ξ := rfl

/-- Exact rational-coefficient representation of `corrHVP` for $2 \le r \le m$. -/
theorem corrHVP_eq_rational {m r n : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m)
    (P : Matrix (Fin m) (Fin r) ℝ) (Z : Matrix (Fin m) (Fin n) ℝ)
    (H_tilde : Matrix (Fin r) (Fin n) ℝ → Matrix (Fin r) (Fin n) ℝ)
    (u : Fin n → ℝ) (ξ : Fin r → ℝ) :
    corrHVP P Z H_tilde u ξ =
      ((r : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 2) /
          ((m : ℝ) * ((m : ℝ) * (r : ℝ) + (m : ℝ) - 2))) • naiveLiftedHVP P H_tilde Z -
        (((m : ℝ) - (r : ℝ)) / ((m : ℝ) * (r : ℝ) + (m : ℝ) - 2)) •
          corrTermC Z (H_tilde (Matrix.vecMulVec ξ u)) u ξ +
        ((r : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - (r : ℝ)) /
          ((m : ℝ) * ((r : ℝ) - 1) * ((m : ℝ) * (r : ℝ) + (m : ℝ) - 2))) •
          (naiveLiftedHVP P H_tilde Z -
            corrTermBSharp P Z (H_tilde (Matrix.vecMulVec ξ u)) u ξ) :=
  corrHVP_linear_comb_eq hr2 hr _ _ _

/-- Multilayer rank-one global Rademacher probe $\Delta \boldsymbol{B}$ with block $\ell$ equal to
$\xi_\ell u_\ell^\top$. -/
def globalProbeBlock {L : ℕ} {r n : Fin L → ℕ} (u : ∀ ℓ, Fin (n ℓ) → ℝ)
    (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) : MatrixBlockSpace r n :=
  WithLp.toLp 2 (fun ℓ ↦ Matrix.vecMulVec (ξ ℓ) (u ℓ))

@[simp, grind =] theorem globalProbeBlock_apply {L : ℕ} {r n : Fin L → ℕ}
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) (ℓ : Fin L) :
    globalProbeBlock u ξ ℓ = Matrix.vecMulVec (ξ ℓ) (u ℓ) := rfl

/-- Squared Frobenius norm of `globalProbeBlock u ξ` for Rademacher probe families:
$\|\Delta \boldsymbol{B}\|^2 = \sum_{\ell=1}^L r_\ell n_\ell$. -/
theorem norm_globalProbeBlock_sq {L : ℕ} {r n : Fin L → ℕ}
    {u : ∀ ℓ, Fin (n ℓ) → ℝ} {ξ : ∀ ℓ, Fin (r ℓ) → ℝ}
    (hu : ∀ ℓ, IsRademacherVec (u ℓ)) (hξ : ∀ ℓ, IsRademacherVec (ξ ℓ)) :
    ‖globalProbeBlock u ξ‖ ^ 2 = ∑ ℓ : Fin L, (r ℓ : ℝ) * (n ℓ : ℝ) := by
  rw [matrixBlockSpace_norm_sq]
  exact Finset.sum_congr rfl fun ℓ _ ↦ norm_vecMulVec_sq_of_isRademacherVec (hξ ℓ) (hu ℓ)

/-- Masked lifted HVP block $A_\ell^{(t)} := P_\ell (\tilde{\mathcal{H}}[E_t(P_t^\top Z_t)])_\ell$
carrying the projected action of block $t$ into block $\ell$. -/
def maskedLiftedHVP {L : ℕ} {m r n : Fin L → ℕ} (P : LayerProjector m r)
    (Z : MatrixBlockSpace m n) (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (t ℓ : Fin L) : Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ :=
  P ℓ * (H_tilde (blockInsert t ((P t)ᵀ * Z t))) ℓ

@[simp, grind =] theorem maskedLiftedHVP_def {L : ℕ} {m r n : Fin L → ℕ} (P : LayerProjector m r)
    (Z : MatrixBlockSpace m n) (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (t ℓ : Fin L) :
    maskedLiftedHVP P Z H_tilde t ℓ = P ℓ * (H_tilde (blockInsert t ((P t)ᵀ * Z t))) ℓ := rfl

/-- Layer-$t$ diagonal bias-corrected HVP block $\widehat{\mathcal{H}_{tt}[Z_t]}$ built from the
masked self-block HVP and the $t$-th output block of the shared global probe query. -/
def diagCorrHVPBlock {L : ℕ} {m r n : Fin L → ℕ} (P : LayerProjector m r)
    (Z : MatrixBlockSpace m n) (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) (t : Fin L) :
    Matrix (Fin (m t)) (Fin (n t)) ℝ :=
  corrCoeffA (m t) (r t) • maskedLiftedHVP P Z H_tilde t t -
    corrCoeffB (m t) (r t) • corrTermBSharp (P t) (Z t) ((H_tilde (globalProbeBlock u ξ)) t)
      (u t) (ξ t) -
    corrCoeffC (m t) (r t) • corrTermC (Z t) ((H_tilde (globalProbeBlock u ξ)) t) (u t) (ξ t)

theorem diagCorrHVPBlock_def {L : ℕ} {m r n : Fin L → ℕ} (P : LayerProjector m r)
    (Z : MatrixBlockSpace m n) (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) (t : Fin L) :
    diagCorrHVPBlock P Z H_tilde u ξ t =
      corrCoeffA (m t) (r t) • maskedLiftedHVP P Z H_tilde t t -
        corrCoeffB (m t) (r t) • corrTermBSharp (P t) (Z t) ((H_tilde (globalProbeBlock u ξ)) t)
          (u t) (ξ t) -
        corrCoeffC (m t) (r t) • corrTermC (Z t) ((H_tilde (globalProbeBlock u ξ)) t)
          (u t) (ξ t) := rfl

/-- Assembled multilayer bias-corrected HVP estimator $\widehat{\mathcal{H}[\boldsymbol{Z}]}$
combining diagonal bi-probe correction blocks with directly lifted off-diagonal blocks. -/
def multilayerCorrHVP {L : ℕ} {m r n : Fin L → ℕ} (P : LayerProjector m r)
    (Z : MatrixBlockSpace m n) (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) : MatrixBlockSpace m n :=
  WithLp.toLp 2 (fun ℓ ↦ diagCorrHVPBlock P Z H_tilde u ξ ℓ +
    ∑ t ∈ Finset.univ.erase ℓ, maskedLiftedHVP P Z H_tilde t ℓ)

@[simp, grind =] theorem multilayerCorrHVP_apply {L : ℕ} {m r n : Fin L → ℕ}
    (P : LayerProjector m r) (Z : MatrixBlockSpace m n)
    (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) (ℓ : Fin L) :
    multilayerCorrHVP P Z H_tilde u ξ ℓ =
      diagCorrHVPBlock P Z H_tilde u ξ ℓ +
        ∑ t ∈ Finset.univ.erase ℓ, maskedLiftedHVP P Z H_tilde t ℓ := rfl

/-- For a single layer $L = 1$, `multilayerCorrHVP` reduces on block `0` to `corrHVP`. -/
theorem multilayerCorrHVP_fin_one {m r n : Fin 1 → ℕ} (P : LayerProjector m r)
    (Z : MatrixBlockSpace m n) (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) :
    multilayerCorrHVP P Z H_tilde u ξ 0 =
      corrHVP (P 0) (Z 0) (fun W ↦ (H_tilde (blockInsert 0 W)) 0) (u 0) (ξ 0) := by
  have hprobe : globalProbeBlock u ξ = blockInsert 0 (Matrix.vecMulVec (ξ 0) (u 0)) := by
    apply PiLp.ext; intro ℓ; rw [Subsingleton.elim ℓ 0]; simp
  simp [multilayerCorrHVP_apply, diagCorrHVPBlock_def, corrHVP_def, naiveLiftedHVP_apply,
    maskedLiftedHVP_def, hprobe]

/-- Lifted lower-level stochastic direction $\widehat{\boldsymbol{V}} := \boldsymbol{P}
\tilde{\boldsymbol{V}}$. -/
def liftedDirV {L : ℕ} {m r n : Fin L → ℕ} (P : LayerProjector m r)
    (V_tilde : MatrixBlockSpace r n) : MatrixBlockSpace m n :=
  projLift P V_tilde

@[simp, grind =] theorem liftedDirV_def {L : ℕ} {m r n : Fin L → ℕ} (P : LayerProjector m r)
    (V_tilde : MatrixBlockSpace r n) : liftedDirV P V_tilde = projLift P V_tilde := rfl

/-- Projected upper-level hypergradient surrogate direction
$\widehat{W} := \tilde{U}_x - \tilde{\mathcal{J}}[\boldsymbol{P}^\top \boldsymbol{Z}]$. -/
def liftedDirW {X : Type*} [Sub X] {L : ℕ} {m r n : Fin L → ℕ} (P : LayerProjector m r)
    (Z : MatrixBlockSpace m n) (U_x : X) (J_tilde : MatrixBlockSpace r n → X) : X :=
  U_x - J_tilde (projCompress P Z)

@[simp, grind =] theorem liftedDirW_def {X : Type*} [Sub X] {L : ℕ} {m r n : Fin L → ℕ}
    (P : LayerProjector m r) (Z : MatrixBlockSpace m n) (U_x : X)
    (J_tilde : MatrixBlockSpace r n → X) :
    liftedDirW P Z U_x J_tilde = U_x - J_tilde (projCompress P Z) := rfl

/-- Lifted auxiliary-level stochastic residual direction
$\widehat{\boldsymbol{S}} := \widehat{\mathcal{H}[\boldsymbol{Z}]} - \boldsymbol{P}
\tilde{\boldsymbol{U}}_Y$. -/
def liftedDirS {L : ℕ} {m r n : Fin L → ℕ} (P : LayerProjector m r) (Z : MatrixBlockSpace m n)
    (U_Y : MatrixBlockSpace r n) (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) : MatrixBlockSpace m n :=
  multilayerCorrHVP P Z H_tilde u ξ - projLift P U_Y

@[simp, grind =] theorem liftedDirS_def {L : ℕ} {m r n : Fin L → ℕ} (P : LayerProjector m r)
    (Z : MatrixBlockSpace m n) (U_Y : MatrixBlockSpace r n)
    (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) :
    liftedDirS P Z U_Y H_tilde u ξ = multilayerCorrHVP P Z H_tilde u ξ - projLift P U_Y := rfl

private theorem sum_mulVec_sq_le {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (v : Fin q → ℝ) :
    (∑ a : Fin p, (A.mulVec v a) ^ 2) ≤ ‖A‖ ^ 2 * (∑ b : Fin q, v b ^ 2) := by
  rw [matrix_frobenius_norm_sq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  simpa [Matrix.mulVec, dotProduct] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b ↦ A a b) v

private theorem norm_transpose_sq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    ‖Aᵀ‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [matrix_frobenius_norm_sq_sum, matrix_frobenius_norm_sq_sum]
  simpa using Finset.sum_comm

/-- Deterministic squared Frobenius norm bound on `corrTermC` for Rademacher probes
$u \in \{-1, 1\}^n$ and $\xi \in \{-1, 1\}^r$:
$\|\widehat{C}\|_F^2 \le r n \|Z\|_F^2 \|M\|_F^2$. -/
theorem norm_corrTermC_sq_le {m r n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin r) (Fin n) ℝ) {u : Fin n → ℝ} {ξ : Fin r → ℝ}
    (hu : IsRademacherVec u) (hξ : IsRademacherVec ξ) :
    ‖corrTermC Z M u ξ‖ ^ 2 ≤ (r : ℝ) * (n : ℝ) * ‖Z‖ ^ 2 * ‖M‖ ^ 2 := by
  rw [corrTermC_def, Matrix.mul_vecMulVec, norm_vecMulVec_sq, hu.sum_sq]
  have h1 := sum_mulVec_sq_le Z (Mᵀ.mulVec ξ)
  have h2 := sum_mulVec_sq_le Mᵀ ξ
  rw [norm_transpose_sq, hξ.sum_sq] at h2
  have hZ : 0 ≤ ‖Z‖ ^ 2 := sq_nonneg _
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  calc
    (∑ a : Fin m, (Z.mulVec (Mᵀ.mulVec ξ) a) ^ 2) * (n : ℝ)
      ≤ (‖Z‖ ^ 2 * ∑ b : Fin n, (Mᵀ.mulVec ξ b) ^ 2) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hn
    _ ≤ (‖Z‖ ^ 2 * (‖M‖ ^ 2 * (r : ℝ))) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hZ) hn
    _ = (r : ℝ) * (n : ℝ) * ‖Z‖ ^ 2 * ‖M‖ ^ 2 := by ring

/-- Deterministic squared Frobenius norm bound on the reduced rank-one factor inside
`corrTermBSharp` for Rademacher probes:
$\|\xi ((M^\top (P^\top Z u))^\top)\|_F^2 \le r n \|M\|_F^2 \|P^\top Z\|_F^2$. -/
theorem norm_corrTermBSharp_vecMulVec_sq_le {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin r) (Fin n) ℝ)
    {u : Fin n → ℝ} {ξ : Fin r → ℝ} (hu : IsRademacherVec u) (hξ : IsRademacherVec ξ) :
    ‖Matrix.vecMulVec ξ (Mᵀ.mulVec ((Pᵀ * Z).mulVec u))‖ ^ 2 ≤
      (r : ℝ) * (n : ℝ) * ‖M‖ ^ 2 * ‖Pᵀ * Z‖ ^ 2 := by
  rw [norm_vecMulVec_sq, hξ.sum_sq]
  have h1 := sum_mulVec_sq_le Mᵀ ((Pᵀ * Z).mulVec u)
  rw [norm_transpose_sq] at h1
  have h2 := sum_mulVec_sq_le (Pᵀ * Z) u
  rw [hu.sum_sq] at h2
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hM : 0 ≤ ‖M‖ ^ 2 := sq_nonneg _
  calc
    (r : ℝ) * ∑ b : Fin n, (Mᵀ.mulVec ((Pᵀ * Z).mulVec u) b) ^ 2
      ≤ (r : ℝ) * (‖M‖ ^ 2 * ∑ j : Fin r, ((Pᵀ * Z).mulVec u j) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hr
    _ ≤ (r : ℝ) * (‖M‖ ^ 2 * (‖Pᵀ * Z‖ ^ 2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hM) hr
    _ = (r : ℝ) * (n : ℝ) * ‖M‖ ^ 2 * ‖Pᵀ * Z‖ ^ 2 := by ring

/-- Deterministic squared Frobenius norm bound on `corrTermBSharp` for a scaled Haar projector
$P = \sqrt{m / r}\, O_r$ and Rademacher probes $u \in \{-1, 1\}^n$, $\xi \in \{-1, 1\}^r$:
$\|\widehat{B}_\sharp\|_F^2 \le \frac{m}{r} r n \|M\|_F^2 \|P^\top Z\|_F^2$. -/
theorem norm_corrTermBSharp_scaledHaarProj_sq_le {m r n : ℕ} (hr : r ≤ m)
    (O : Matrix.orthogonalGroup (Fin m) ℝ) (Z : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin r) (Fin n) ℝ) {u : Fin n → ℝ} {ξ : Fin r → ℝ}
    (hu : IsRademacherVec u) (hξ : IsRademacherVec ξ) :
    ‖corrTermBSharp (scaledHaarProj hr O) Z M u ξ‖ ^ 2 ≤
      ((m : ℝ) / (r : ℝ)) * ((r : ℝ) * (n : ℝ)) * ‖M‖ ^ 2 *
        ‖(scaledHaarProj hr O)ᵀ * Z‖ ^ 2 := by
  rw [corrTermBSharp_def, norm_sq_scaledHaarProj_mul hr O]
  have hmr : 0 ≤ (m : ℝ) / (r : ℝ) := by positivity
  calc
    (m : ℝ) / (r : ℝ) *
        ‖Matrix.vecMulVec ξ (Mᵀ.mulVec (((scaledHaarProj hr O)ᵀ * Z).mulVec u))‖ ^ 2
      ≤ (m : ℝ) / (r : ℝ) *
          ((r : ℝ) * (n : ℝ) * ‖M‖ ^ 2 * ‖(scaledHaarProj hr O)ᵀ * Z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (norm_corrTermBSharp_vecMulVec_sq_le (scaledHaarProj hr O) Z M hu hξ) hmr
    _ = ((m : ℝ) / (r : ℝ)) * ((r : ℝ) * (n : ℝ)) * ‖M‖ ^ 2 *
          ‖(scaledHaarProj hr O)ᵀ * Z‖ ^ 2 := by ring

/-! ### Part 3: Cross-Layer Global-Probe Cancellation

Source: Lemma 3. -/

/-- Self-layer global-probe response $M_t^{\mathrm{self}} :=
(\tilde{\mathcal{H}}[E_t(\xi_t u_t^\top)])_t$. -/
def probeOutSelf {L : ℕ} {r n : Fin L → ℕ}
    (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) (t : Fin L) :
    Matrix (Fin (r t)) (Fin (n t)) ℝ :=
  (H_tilde (blockInsert t (Matrix.vecMulVec (ξ t) (u t)))) t

theorem probeOutSelf_def {L : ℕ} {r n : Fin L → ℕ}
    (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) (t : Fin L) :
    probeOutSelf H_tilde u ξ t = (H_tilde (blockInsert t (Matrix.vecMulVec (ξ t) (u t)))) t := rfl

/-- Cross-layer global-probe contamination
$M_t^{\mathrm{cross}} := \sum_{j \ne t} (\tilde{\mathcal{H}}[E_j(\xi_j u_j^\top)])_t$. -/
def probeOutCross {L : ℕ} {r n : Fin L → ℕ}
    (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) (t : Fin L) :
    Matrix (Fin (r t)) (Fin (n t)) ℝ :=
  ∑ j ∈ Finset.univ.erase t, (H_tilde (blockInsert j (Matrix.vecMulVec (ξ j) (u j)))) t

theorem probeOutCross_def {L : ℕ} {r n : Fin L → ℕ}
    (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) (t : Fin L) :
    probeOutCross H_tilde u ξ t =
      ∑ j ∈ Finset.univ.erase t, (H_tilde (blockInsert j (Matrix.vecMulVec (ξ j) (u j)))) t := rfl

/-- For any continuous linear operator $\tilde{\mathcal{H}}$, the $t$-th block of
$\tilde{\mathcal{H}}[\Delta \boldsymbol{B}]$ splits into `probeOutSelf` plus `probeOutCross`. -/
theorem globalProbeBlock_apply_eq_self_add_cross {L : ℕ} {r n : Fin L → ℕ}
    (H_tilde : MatrixBlockSpace r n →L[ℝ] MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) (t : Fin L) :
    (H_tilde (globalProbeBlock u ξ)) t =
      probeOutSelf H_tilde u ξ t + probeOutCross H_tilde u ξ t := by
  have hsum : globalProbeBlock u ξ = ∑ j : Fin L, blockInsert j (Matrix.vecMulVec (ξ j) (u j)) := by
    simpa using (sum_blockInsert_apply (globalProbeBlock u ξ)).symm
  calc
    (H_tilde (globalProbeBlock u ξ)) t
      = blockExtract t (H_tilde (∑ j : Fin L, blockInsert j (Matrix.vecMulVec (ξ j) (u j)))) := by
          rw [← hsum]; rfl
    _ = ∑ j : Fin L, (H_tilde (blockInsert j (Matrix.vecMulVec (ξ j) (u j)))) t := by
          rw [map_sum, map_sum]; rfl
    _ = probeOutSelf H_tilde u ξ t + probeOutCross H_tilde u ξ t := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t)]; rfl

/-- Self-layer trace-probe vector $v_t^{\mathrm{self}} := (M_t^{\mathrm{self}})^\top \xi_t$. -/
def probeVecVSelf {L : ℕ} {r n : Fin L → ℕ}
    (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) (t : Fin L) : Fin (n t) → ℝ :=
  (probeOutSelf H_tilde u ξ t)ᵀ.mulVec (ξ t)

theorem probeVecVSelf_def {L : ℕ} {r n : Fin L → ℕ}
    (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) (t : Fin L) :
    probeVecVSelf H_tilde u ξ t = (probeOutSelf H_tilde u ξ t)ᵀ.mulVec (ξ t) := rfl

/-- Cross-layer trace-probe vector $v_t^{\mathrm{cross}} := (M_t^{\mathrm{cross}})^\top \xi_t$. -/
def probeVecVCross {L : ℕ} {r n : Fin L → ℕ}
    (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) (t : Fin L) : Fin (n t) → ℝ :=
  (probeOutCross H_tilde u ξ t)ᵀ.mulVec (ξ t)

theorem probeVecVCross_def {L : ℕ} {r n : Fin L → ℕ}
    (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) (t : Fin L) :
    probeVecVCross H_tilde u ξ t = (probeOutCross H_tilde u ξ t)ᵀ.mulVec (ξ t) := rfl

/-- Self-layer transpose-probe vector
$w_t^{\mathrm{self}} := (M_t^{\mathrm{self}})^\top (P_t^\top Z_t u_t)$. -/
def probeVecWSelf {L : ℕ} {m r n : Fin L → ℕ} (P : LayerProjector m r)
    (Z : MatrixBlockSpace m n) (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) (t : Fin L) : Fin (n t) → ℝ :=
  (probeOutSelf H_tilde u ξ t)ᵀ.mulVec (((P t)ᵀ * Z t).mulVec (u t))

theorem probeVecWSelf_def {L : ℕ} {m r n : Fin L → ℕ} (P : LayerProjector m r)
    (Z : MatrixBlockSpace m n) (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) (t : Fin L) :
    probeVecWSelf P Z H_tilde u ξ t =
      (probeOutSelf H_tilde u ξ t)ᵀ.mulVec (((P t)ᵀ * Z t).mulVec (u t)) := rfl

/-- Cross-layer transpose-probe vector
$w_t^{\mathrm{cross}} := (M_t^{\mathrm{cross}})^\top (P_t^\top Z_t u_t)$. -/
def probeVecWCross {L : ℕ} {m r n : Fin L → ℕ} (P : LayerProjector m r)
    (Z : MatrixBlockSpace m n) (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) (t : Fin L) : Fin (n t) → ℝ :=
  (probeOutCross H_tilde u ξ t)ᵀ.mulVec (((P t)ᵀ * Z t).mulVec (u t))

theorem probeVecWCross_def {L : ℕ} {m r n : Fin L → ℕ} (P : LayerProjector m r)
    (Z : MatrixBlockSpace m n) (H_tilde : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) (t : Fin L) :
    probeVecWCross P Z H_tilde u ξ t =
      (probeOutCross H_tilde u ξ t)ᵀ.mulVec (((P t)ᵀ * Z t).mulVec (u t)) := rfl

private theorem matrix_condExp_eq_zero_of_entrywise {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    [MeasurableSpace Ω] {μ : Measure Ω} {p q : ℕ} {F : Ω → Matrix (Fin p) (Fin q) ℝ}
    (hInt : Integrable F μ) (hent : ∀ (a : Fin p) (b : Fin q),
      μ[fun ω ↦ F ω a b | 𝒢] =ᵐ[μ] 0) :
    μ[F | 𝒢] =ᵐ[μ] 0 := by
  have hall : ∀ (p_idx : Fin p × Fin q),
      ∀ᵐ ω ∂μ, (μ[F | 𝒢] ω) p_idx.1 p_idx.2 = 0 := fun ⟨a, b⟩ ↦
    ((matrixEvalCLM p q a b).comp_condExp_comm hInt).trans (hent a b)
  rw [← ae_all_iff] at hall
  filter_upwards [hall] with ω hω
  ext a b
  exact hω (a, b)

private theorem stronglyMeasurable_matrix_entry {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    {p q : ℕ} {M : Ω → Matrix (Fin p) (Fin q) ℝ} (hM : StronglyMeasurable[𝒢] M)
    (a : Fin p) (b : Fin q) : StronglyMeasurable[𝒢] (fun ω ↦ M ω a b) :=
  (matrixEvalCLM p q a b).continuous.comp_stronglyMeasurable hM

private theorem integrable_bounded_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ} {v : Ω → Fin d → ℝ}
    (hv_meas : Measurable v) (hv_rad : ∀ ω, IsRademacherVec (v ω)) (i : Fin d) :
    Integrable (fun ω ↦ v ω i) μ := by
  refine Integrable.of_bound ((measurable_pi_apply i).comp hv_meas).aestronglyMeasurable 1 ?_
  exact Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, (hv_rad ω).abs_eq_one i]

/-- Independence bridge: if `v` is independent of `ℋ` on a probability space and has zero mean,
each coordinate of `v` has zero conditional expectation given `ℋ`. -/
theorem condExp_rademacher_eq_zero_of_indep {Ω : Type*} {ℋ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (hℋ : ℋ ≤ mΩ)
    {d : ℕ} {v : Ω → Fin d → ℝ} (hv_meas : Measurable v)
    (hindep : Indep (MeasurableSpace.comap v inferInstance) ℋ μ)
    (hmean : ∀ i : Fin d, ∫ ω, v ω i ∂μ = 0) (i : Fin d) :
    μ[fun ω ↦ v ω i | ℋ] =ᵐ[μ] 0 := by
  have hcomap : @Measurable Ω (Fin d → ℝ) (MeasurableSpace.comap v inferInstance) inferInstance v :=
    Measurable.of_comap_le le_rfl
  have hsm : StronglyMeasurable[MeasurableSpace.comap v inferInstance] (fun ω ↦ v ω i) :=
    ((measurable_pi_apply i).comp hcomap).stronglyMeasurable
  refine (condExp_indep_eq (m₁ := MeasurableSpace.comap v inferInstance) (m₂ := ℋ)
    hv_meas.comap_le hℋ hsm hindep).trans ?_
  rw [hmean i]; rfl

/-- Conditional cross-probe trace cancellation: if $M^{\mathrm{cross}}$ is $\mathcal{G}$-measurable
and $u_t$ has zero conditional mean given $\mathcal{G} \vee \sigma(\xi_t)$, then
$\mathbb{E}[((M^{\mathrm{cross}})^\top \xi_t) u_t^\top \mid \mathcal{G}] = 0$ almost everywhere. -/
theorem condExp_cross_probe_trace_eq_zero {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (h𝒢 : 𝒢 ≤ mΩ)
    {r₀ n₀ : ℕ} {M_cross : Ω → Matrix (Fin r₀) (Fin n₀) ℝ}
    {u_t : Ω → Fin n₀ → ℝ} {ξ_t : Ω → Fin r₀ → ℝ}
    (hM_meas : StronglyMeasurable[𝒢] M_cross) (hM_int : Integrable M_cross μ)
    (hu_meas : Measurable u_t) (hξ_meas : Measurable ξ_t)
    (hu_rad : ∀ ω, IsRademacherVec (u_t ω)) (hξ_rad : ∀ ω, IsRademacherVec (ξ_t ω))
    (hu_zero : ∀ i : Fin n₀,
      μ[fun ω ↦ u_t ω i | 𝒢 ⊔ MeasurableSpace.comap ξ_t inferInstance] =ᵐ[μ] 0) :
    μ[fun ω ↦ Matrix.vecMulVec ((M_cross ω)ᵀ.mulVec (ξ_t ω)) (u_t ω) | 𝒢] =ᵐ[μ] 0 := by
  have h𝒢₁ : 𝒢 ⊔ MeasurableSpace.comap ξ_t inferInstance ≤ mΩ := sup_le h𝒢 hξ_meas.comap_le
  have hM_entry : ∀ (k : Fin r₀) (j : Fin n₀), Measurable (fun ω ↦ M_cross ω k j) := fun k j ↦
    (stronglyMeasurable_matrix_entry (hM_meas.mono h𝒢) k j).measurable
  have hF_meas : AEStronglyMeasurable
      (fun ω ↦ Matrix.vecMulVec ((M_cross ω)ᵀ.mulVec (ξ_t ω)) (u_t ω)) μ := by
    refine (Measurable.stronglyMeasurable ?_).aestronglyMeasurable
    refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ ?_
    simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact (Finset.measurable_fun_sum Finset.univ fun k _ ↦
      (hM_entry k j).mul ((measurable_pi_apply k).comp hξ_meas)).mul
      ((measurable_pi_apply i).comp hu_meas)
  have hF_fin : HasFiniteIntegral
      (fun ω ↦ Matrix.vecMulVec ((M_cross ω)ᵀ.mulVec (ξ_t ω)) (u_t ω)) μ := by
    refine (hM_int.norm.const_mul (Real.sqrt ((r₀ : ℝ) * (n₀ : ℝ)))).hasFiniteIntegral.mono' ?_
    refine Eventually.of_forall fun ω ↦ ?_
    have hsq : ‖Matrix.vecMulVec ((M_cross ω)ᵀ.mulVec (ξ_t ω)) (u_t ω)‖ ^ 2 ≤
        (Real.sqrt ((r₀ : ℝ) * (n₀ : ℝ)) * ‖M_cross ω‖) ^ 2 := by
      rw [norm_vecMulVec_sq, (hu_rad ω).sum_sq, mul_pow, Real.sq_sqrt (by positivity)]
      have h1 := sum_mulVec_sq_le (M_cross ω)ᵀ (ξ_t ω)
      rw [norm_transpose_sq, (hξ_rad ω).sum_sq] at h1
      have hn : (0 : ℝ) ≤ (n₀ : ℝ) := Nat.cast_nonneg n₀
      calc
        (∑ a : Fin n₀, ((M_cross ω)ᵀ.mulVec (ξ_t ω) a) ^ 2) * (n₀ : ℝ)
          ≤ (‖M_cross ω‖ ^ 2 * (r₀ : ℝ)) * (n₀ : ℝ) := mul_le_mul_of_nonneg_right h1 hn
        _ = (r₀ : ℝ) * (n₀ : ℝ) * ‖M_cross ω‖ ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hF_int : Integrable (fun ω ↦ Matrix.vecMulVec ((M_cross ω)ᵀ.mulVec (ξ_t ω)) (u_t ω)) μ :=
    ⟨hF_meas, hF_fin⟩
  refine matrix_condExp_eq_zero_of_entrywise hF_int fun j i ↦ ?_
  have hξ_m : @Measurable Ω (Fin r₀ → ℝ)
      (𝒢 ⊔ MeasurableSpace.comap ξ_t inferInstance) inferInstance ξ_t :=
    Measurable.of_comap_le le_sup_right
  have hv_meas : StronglyMeasurable[𝒢 ⊔ MeasurableSpace.comap ξ_t inferInstance]
      (fun ω ↦ (M_cross ω)ᵀ.mulVec (ξ_t ω) j) := by
    refine Measurable.stronglyMeasurable ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.measurable_fun_sum Finset.univ fun k _ ↦
      (stronglyMeasurable_matrix_entry
        (hM_meas.mono (le_sup_left : 𝒢 ≤ 𝒢 ⊔ MeasurableSpace.comap ξ_t inferInstance))
        k j).measurable.mul ((measurable_pi_apply k).comp hξ_m)
  have hfg_int : Integrable (fun ω ↦ (M_cross ω)ᵀ.mulVec (ξ_t ω) j * u_t ω i) μ :=
    (matrixEvalCLM n₀ n₀ j i).integrable_comp hF_int
  have hu_int : Integrable (fun ω ↦ u_t ω i) μ :=
    integrable_bounded_rademacher hu_meas hu_rad i
  have hstep1 : μ[fun ω ↦ (M_cross ω)ᵀ.mulVec (ξ_t ω) j * u_t ω i |
      𝒢 ⊔ MeasurableSpace.comap ξ_t inferInstance] =ᵐ[μ] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left hv_meas hfg_int hu_int).trans ?_
    filter_upwards [hu_zero i] with ω hω
    simp [Pi.mul_apply, hω]
  exact (condExp_condExp_of_le (m₁ := 𝒢)
    (m₂ := 𝒢 ⊔ MeasurableSpace.comap ξ_t inferInstance) le_sup_left h𝒢₁).symm.trans
    ((condExp_congr_ae hstep1).trans (by simp))

/-- Conditional cross-probe transpose cancellation: if $(P_t, Z_t, M^{\mathrm{cross}})$ are
$\mathcal{G}$-measurable and $\xi_t$ has zero conditional mean given
$\mathcal{G} \vee \sigma(u_t)$, then
$\mathbb{E}[\xi_t ((M^{\mathrm{cross}})^\top (P_t^\top Z_t u_t))^\top \mid \mathcal{G}] = 0$. -/
theorem condExp_cross_probe_sharp_eq_zero {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (h𝒢 : 𝒢 ≤ mΩ)
    {m₀ r₀ n₀ : ℕ} {P_t : Ω → Matrix (Fin m₀) (Fin r₀) ℝ}
    {Z_t : Ω → Matrix (Fin m₀) (Fin n₀) ℝ} {M_cross : Ω → Matrix (Fin r₀) (Fin n₀) ℝ}
    {u_t : Ω → Fin n₀ → ℝ} {ξ_t : Ω → Fin r₀ → ℝ}
    (hP_meas : StronglyMeasurable[𝒢] P_t) (hZ_meas : StronglyMeasurable[𝒢] Z_t)
    (hM_meas : StronglyMeasurable[𝒢] M_cross)
    (hu_meas : Measurable u_t) (hξ_meas : Measurable ξ_t)
    (hξ_rad : ∀ ω, IsRademacherVec (ξ_t ω))
    (hInt : Integrable
      (fun ω ↦ Matrix.vecMulVec (ξ_t ω)
        ((M_cross ω)ᵀ.mulVec (((P_t ω)ᵀ * Z_t ω).mulVec (u_t ω)))) μ)
    (hξ_zero : ∀ a : Fin r₀,
      μ[fun ω ↦ ξ_t ω a | 𝒢 ⊔ MeasurableSpace.comap u_t inferInstance] =ᵐ[μ] 0) :
    μ[fun ω ↦ Matrix.vecMulVec (ξ_t ω)
        ((M_cross ω)ᵀ.mulVec (((P_t ω)ᵀ * Z_t ω).mulVec (u_t ω))) | 𝒢]
      =ᵐ[μ] 0 := by
  have h𝒢₂ : 𝒢 ⊔ MeasurableSpace.comap u_t inferInstance ≤ mΩ := sup_le h𝒢 hu_meas.comap_le
  have hle₂ : 𝒢 ≤ 𝒢 ⊔ MeasurableSpace.comap u_t inferInstance := le_sup_left
  refine matrix_condExp_eq_zero_of_entrywise hInt fun a i ↦ ?_
  have hu_m : @Measurable Ω (Fin n₀ → ℝ)
      (𝒢 ⊔ MeasurableSpace.comap u_t inferInstance) inferInstance u_t :=
    Measurable.of_comap_le le_sup_right
  have hw_meas : StronglyMeasurable[𝒢 ⊔ MeasurableSpace.comap u_t inferInstance]
      (fun ω ↦ (M_cross ω)ᵀ.mulVec (((P_t ω)ᵀ * Z_t ω).mulVec (u_t ω)) i) := by
    refine Measurable.stronglyMeasurable ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
    refine Finset.measurable_fun_sum Finset.univ fun k _ ↦
      (stronglyMeasurable_matrix_entry (hM_meas.mono hle₂) k i).measurable.mul ?_
    refine Finset.measurable_fun_sum Finset.univ fun j _ ↦
      Measurable.mul ?_ ((measurable_pi_apply j).comp hu_m)
    exact Finset.measurable_fun_sum Finset.univ fun c _ ↦
      (stronglyMeasurable_matrix_entry (hP_meas.mono hle₂) c k).measurable.mul
        (stronglyMeasurable_matrix_entry (hZ_meas.mono hle₂) c j).measurable
  have hfg_int : Integrable
      (fun ω ↦ ξ_t ω a * (M_cross ω)ᵀ.mulVec (((P_t ω)ᵀ * Z_t ω).mulVec (u_t ω)) i) μ :=
    (matrixEvalCLM r₀ n₀ a i).integrable_comp hInt
  have hξ_int : Integrable (fun ω ↦ ξ_t ω a) μ :=
    integrable_bounded_rademacher hξ_meas hξ_rad a
  have hstep1 : μ[fun ω ↦
      ξ_t ω a * (M_cross ω)ᵀ.mulVec (((P_t ω)ᵀ * Z_t ω).mulVec (u_t ω)) i |
      𝒢 ⊔ MeasurableSpace.comap u_t inferInstance] =ᵐ[μ] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_right hw_meas hfg_int hξ_int).trans ?_
    filter_upwards [hξ_zero a] with ω hω
    simp [Pi.mul_apply, hω]
  exact (condExp_condExp_of_le (m₁ := 𝒢)
    (m₂ := 𝒢 ⊔ MeasurableSpace.comap u_t inferInstance) le_sup_left h𝒢₂).symm.trans
    ((condExp_congr_ae hstep1).trans (by simp))

/-- Adding a $\mathcal{G}$-measurable cross-layer contamination $M^{\mathrm{cross}}$ leaves the
conditional expectation of `corrTermC` given $\mathcal{G}$ invariant. -/
theorem condExp_corrTermC_add_cross {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (h𝒢 : 𝒢 ≤ mΩ)
    {m₀ r₀ n₀ : ℕ} {Z_t : Ω → Matrix (Fin m₀) (Fin n₀) ℝ}
    {M_self M_cross : Ω → Matrix (Fin r₀) (Fin n₀) ℝ}
    {u_t : Ω → Fin n₀ → ℝ} {ξ_t : Ω → Fin r₀ → ℝ}
    (hZ_meas : StronglyMeasurable[𝒢] Z_t) (hM_meas : StronglyMeasurable[𝒢] M_cross)
    (hu_meas : Measurable u_t) (hξ_meas : Measurable ξ_t)
    (hu_rad : ∀ ω, IsRademacherVec (u_t ω))
    (hInt_self : Integrable (fun ω ↦ corrTermC (Z_t ω) (M_self ω) (u_t ω) (ξ_t ω)) μ)
    (hInt_cross : Integrable (fun ω ↦ corrTermC (Z_t ω) (M_cross ω) (u_t ω) (ξ_t ω)) μ)
    (hu_zero : ∀ i : Fin n₀,
      μ[fun ω ↦ u_t ω i | 𝒢 ⊔ MeasurableSpace.comap ξ_t inferInstance] =ᵐ[μ] 0) :
    μ[fun ω ↦ corrTermC (Z_t ω) (M_self ω + M_cross ω) (u_t ω) (ξ_t ω) | 𝒢] =ᵐ[μ]
      μ[fun ω ↦ corrTermC (Z_t ω) (M_self ω) (u_t ω) (ξ_t ω) | 𝒢] := by
  have h𝒢₁ : 𝒢 ⊔ MeasurableSpace.comap ξ_t inferInstance ≤ mΩ := sup_le h𝒢 hξ_meas.comap_le
  have hle₁ : 𝒢 ≤ 𝒢 ⊔ MeasurableSpace.comap ξ_t inferInstance := le_sup_left
  have hcross0 : μ[fun ω ↦ corrTermC (Z_t ω) (M_cross ω) (u_t ω) (ξ_t ω) | 𝒢] =ᵐ[μ] 0 := by
    refine matrix_condExp_eq_zero_of_entrywise hInt_cross fun a i ↦ ?_
    have heq : (fun ω ↦ corrTermC (Z_t ω) (M_cross ω) (u_t ω) (ξ_t ω) a i) =
        fun ω ↦ ((Z_t ω).mulVec ((M_cross ω)ᵀ.mulVec (ξ_t ω)) a) * u_t ω i := by
      ext ω; simp [corrTermC_def, Matrix.mul_vecMulVec, Matrix.vecMulVec_apply]
    have hξ_m : @Measurable Ω (Fin r₀ → ℝ)
        (𝒢 ⊔ MeasurableSpace.comap ξ_t inferInstance) inferInstance ξ_t :=
      Measurable.of_comap_le le_sup_right
    have hl_meas : StronglyMeasurable[𝒢 ⊔ MeasurableSpace.comap ξ_t inferInstance]
        (fun ω ↦ (Z_t ω).mulVec ((M_cross ω)ᵀ.mulVec (ξ_t ω)) a) := by
      refine Measurable.stronglyMeasurable ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.measurable_fun_sum Finset.univ fun j _ ↦
        (stronglyMeasurable_matrix_entry (hZ_meas.mono hle₁) a j).measurable.mul ?_
      exact Finset.measurable_fun_sum Finset.univ fun k _ ↦
        (stronglyMeasurable_matrix_entry (hM_meas.mono hle₁) k j).measurable.mul
          ((measurable_pi_apply k).comp hξ_m)
    have hfg_int : Integrable
        (fun ω ↦ ((Z_t ω).mulVec ((M_cross ω)ᵀ.mulVec (ξ_t ω)) a) * u_t ω i) μ := by
      rw [← heq]; exact (matrixEvalCLM m₀ n₀ a i).integrable_comp hInt_cross
    have hu_int : Integrable (fun ω ↦ u_t ω i) μ :=
      integrable_bounded_rademacher hu_meas hu_rad i
    have hstep1 : μ[fun ω ↦
        ((Z_t ω).mulVec ((M_cross ω)ᵀ.mulVec (ξ_t ω)) a) * u_t ω i |
        𝒢 ⊔ MeasurableSpace.comap ξ_t inferInstance] =ᵐ[μ] 0 := by
      refine (condExp_mul_of_stronglyMeasurable_left hl_meas hfg_int hu_int).trans ?_
      filter_upwards [hu_zero i] with ω hω
      simp [Pi.mul_apply, hω]
    rw [heq]
    exact (condExp_condExp_of_le (m₁ := 𝒢)
      (m₂ := 𝒢 ⊔ MeasurableSpace.comap ξ_t inferInstance) le_sup_left h𝒢₁).symm.trans
      ((condExp_congr_ae hstep1).trans (by simp))
  have hsplit : (fun ω ↦ corrTermC (Z_t ω) (M_self ω + M_cross ω) (u_t ω) (ξ_t ω)) =
      (fun ω ↦ corrTermC (Z_t ω) (M_self ω) (u_t ω) (ξ_t ω)) +
        (fun ω ↦ corrTermC (Z_t ω) (M_cross ω) (u_t ω) (ξ_t ω)) := by
    ext ω a i; simp [corrTermC_add]
  rw [hsplit]
  refine (condExp_add hInt_self hInt_cross 𝒢).trans ?_
  filter_upwards [hcross0] with ω hω
  simp [hω]

/-- Adding a $\mathcal{G}$-measurable cross-layer contamination $M^{\mathrm{cross}}$ leaves the
conditional expectation of `corrTermBSharp` given $\mathcal{G}$ invariant. -/
theorem condExp_corrTermBSharp_add_cross {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (h𝒢 : 𝒢 ≤ mΩ)
    {m₀ r₀ n₀ : ℕ} {P_t : Ω → Matrix (Fin m₀) (Fin r₀) ℝ}
    {Z_t : Ω → Matrix (Fin m₀) (Fin n₀) ℝ} {M_self M_cross : Ω → Matrix (Fin r₀) (Fin n₀) ℝ}
    {u_t : Ω → Fin n₀ → ℝ} {ξ_t : Ω → Fin r₀ → ℝ}
    (hP_meas : StronglyMeasurable[𝒢] P_t) (hZ_meas : StronglyMeasurable[𝒢] Z_t)
    (hM_meas : StronglyMeasurable[𝒢] M_cross)
    (hu_meas : Measurable u_t) (hξ_meas : Measurable ξ_t)
    (hξ_rad : ∀ ω, IsRademacherVec (ξ_t ω))
    (hInt_self : Integrable
      (fun ω ↦ corrTermBSharp (P_t ω) (Z_t ω) (M_self ω) (u_t ω) (ξ_t ω)) μ)
    (hInt_cross : Integrable
      (fun ω ↦ corrTermBSharp (P_t ω) (Z_t ω) (M_cross ω) (u_t ω) (ξ_t ω)) μ)
    (hInt_cross_entry : ∀ (k : Fin r₀) (a : Fin m₀) (i : Fin n₀), Integrable
      (fun ω ↦ ξ_t ω k *
        (P_t ω a k * (M_cross ω)ᵀ.mulVec (((P_t ω)ᵀ * Z_t ω).mulVec (u_t ω)) i)) μ)
    (hξ_zero : ∀ k : Fin r₀,
      μ[fun ω ↦ ξ_t ω k | 𝒢 ⊔ MeasurableSpace.comap u_t inferInstance] =ᵐ[μ] 0) :
    μ[fun ω ↦ corrTermBSharp (P_t ω) (Z_t ω) (M_self ω + M_cross ω) (u_t ω) (ξ_t ω) | 𝒢] =ᵐ[μ]
      μ[fun ω ↦ corrTermBSharp (P_t ω) (Z_t ω) (M_self ω) (u_t ω) (ξ_t ω) | 𝒢] := by
  have h𝒢₂ : 𝒢 ⊔ MeasurableSpace.comap u_t inferInstance ≤ mΩ := sup_le h𝒢 hu_meas.comap_le
  have hle₂ : 𝒢 ≤ 𝒢 ⊔ MeasurableSpace.comap u_t inferInstance := le_sup_left
  have hcross0 : μ[fun ω ↦ corrTermBSharp (P_t ω) (Z_t ω) (M_cross ω) (u_t ω) (ξ_t ω) | 𝒢]
      =ᵐ[μ] 0 := by
    refine matrix_condExp_eq_zero_of_entrywise hInt_cross fun a i ↦ ?_
    have heq : (fun ω ↦ corrTermBSharp (P_t ω) (Z_t ω) (M_cross ω) (u_t ω) (ξ_t ω) a i) =
        ∑ k : Fin r₀, fun ω ↦ ξ_t ω k *
          (P_t ω a k * (M_cross ω)ᵀ.mulVec (((P_t ω)ᵀ * Z_t ω).mulVec (u_t ω)) i) := by
      ext ω
      rw [corrTermBSharp_def, Matrix.mul_vecMulVec, Matrix.vecMulVec_apply, Finset.sum_apply]
      change ((∑ k : Fin r₀, P_t ω a k * ξ_t ω k) *
        (M_cross ω)ᵀ.mulVec (((P_t ω)ᵀ * Z_t ω).mulVec (u_t ω)) i) = _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq]
    refine (condExp_finsetSum (fun k _ ↦ hInt_cross_entry k a i) 𝒢).trans ?_
    have hu_m : @Measurable Ω (Fin n₀ → ℝ)
        (𝒢 ⊔ MeasurableSpace.comap u_t inferInstance) inferInstance u_t :=
      Measurable.of_comap_le le_sup_right
    have hw_m : @Measurable Ω ℝ (𝒢 ⊔ MeasurableSpace.comap u_t inferInstance) inferInstance
        (fun ω ↦ (M_cross ω)ᵀ.mulVec (((P_t ω)ᵀ * Z_t ω).mulVec (u_t ω)) i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
      refine Finset.measurable_fun_sum Finset.univ fun k' _ ↦
        (stronglyMeasurable_matrix_entry (hM_meas.mono hle₂) k' i).measurable.mul ?_
      refine Finset.measurable_fun_sum Finset.univ fun j _ ↦
        Measurable.mul ?_ ((measurable_pi_apply j).comp hu_m)
      exact Finset.measurable_fun_sum Finset.univ fun c _ ↦
        (stronglyMeasurable_matrix_entry (hP_meas.mono hle₂) c k').measurable.mul
          (stronglyMeasurable_matrix_entry (hZ_meas.mono hle₂) c j).measurable
    have hterm : ∀ k : Fin r₀, ∀ᵐ ω ∂μ, μ[fun ω' ↦ ξ_t ω' k *
        (P_t ω' a k * (M_cross ω')ᵀ.mulVec (((P_t ω')ᵀ * Z_t ω').mulVec (u_t ω')) i) | 𝒢] ω =
        0 := by
      intro k
      have hr_meas : StronglyMeasurable[𝒢 ⊔ MeasurableSpace.comap u_t inferInstance]
          (fun ω ↦ P_t ω a k * (M_cross ω)ᵀ.mulVec (((P_t ω)ᵀ * Z_t ω).mulVec (u_t ω)) i) :=
        ((stronglyMeasurable_matrix_entry (hP_meas.mono hle₂) a k).measurable.mul
          hw_m).stronglyMeasurable
      have hξ_int : Integrable (fun ω ↦ ξ_t ω k) μ :=
        integrable_bounded_rademacher hξ_meas hξ_rad k
      have hstep1 : μ[fun ω ↦ ξ_t ω k *
          (P_t ω a k * (M_cross ω)ᵀ.mulVec (((P_t ω)ᵀ * Z_t ω).mulVec (u_t ω)) i) |
          𝒢 ⊔ MeasurableSpace.comap u_t inferInstance]
          =ᵐ[μ] 0 := by
        refine (condExp_mul_of_stronglyMeasurable_right hr_meas
          (hInt_cross_entry k a i) hξ_int).trans ?_
        filter_upwards [hξ_zero k] with ω hω
        simp [Pi.mul_apply, hω]
      exact (condExp_condExp_of_le (m₁ := 𝒢)
        (m₂ := 𝒢 ⊔ MeasurableSpace.comap u_t inferInstance) le_sup_left h𝒢₂).symm.trans
        ((condExp_congr_ae hstep1).trans (by rw [condExp_zero]; rfl))
    rw [← ae_all_iff] at hterm
    filter_upwards [hterm] with ω hω
    simp only [Finset.sum_apply, hω, Finset.sum_const_zero, Pi.zero_apply]
  have hsplit : (fun ω ↦ corrTermBSharp (P_t ω) (Z_t ω) (M_self ω + M_cross ω) (u_t ω) (ξ_t ω)) =
      (fun ω ↦ corrTermBSharp (P_t ω) (Z_t ω) (M_self ω) (u_t ω) (ξ_t ω)) +
        (fun ω ↦ corrTermBSharp (P_t ω) (Z_t ω) (M_cross ω) (u_t ω) (ξ_t ω)) := by
    ext ω a i; simp [corrTermBSharp_add]
  rw [hsplit]
  refine (condExp_add hInt_self hInt_cross 𝒢).trans ?_
  filter_upwards [hcross0] with ω hω
  simp [hω]

/-- Under `layerBiProbeMeasure r n` for fixed $(P, Z, \tilde{\mathcal{H}})$, the cross-layer trace
outer product has zero expectation. -/
theorem integral_layerBiProbeMeasure_cross_trace_eq_zero {L : ℕ} {r n : Fin L → ℕ}
    (H_tilde : MatrixBlockSpace r n →L[ℝ] MatrixBlockSpace r n) (t : Fin L) :
    ∫ p, Matrix.vecMulVec (probeVecVCross H_tilde (layerProbeU p) (layerProbeXi p) t)
      (layerProbeU p t) ∂layerBiProbeMeasure r n = 0 := by
  have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun i : Fin L ↦ (rademacherVecMeasure (n i)).prod (rademacherVecMeasure (r i)))
    (fun i : Fin L ↦ i = t)
  have h2a := @MeasureTheory.measurePreserving_eval {i : Fin L // i = t}
    (fun i ↦ (Fin (n i.1) → Bool) × (Fin (r i.1) → Bool))
    (Subtype.fintype (fun i : Fin L ↦ i = t)) _
    (fun i ↦ (rademacherVecMeasure (n i.1)).prod (rademacherVecMeasure (r i.1))) _ ⟨t, rfl⟩
  have hmp' := (h2a.prod (MeasurePreserving.id _)).comp hmp
  let Mcross : (∀ j : {i : Fin L // i ≠ t}, (Fin (n j.1) → Bool) × (Fin (r j.1) → Bool)) →
      Matrix (Fin (r t)) (Fin (n t)) ℝ := fun q ↦
    ∑ j : {i : Fin L // i ≠ t},
      (H_tilde (blockInsert j.1 (Matrix.vecMulVec (rademacherSignVec (q j).2)
        (rademacherSignVec (q j).1)))) t
  have hM_eq : ∀ p : LayerBiProbe r n,
      probeOutCross H_tilde (layerProbeU p) (layerProbeXi p) t =
        Mcross (fun j : {i : Fin L // i ≠ t} ↦ p j.1) := fun p ↦ by
    simp only [probeOutCross, Mcross, layerProbeU_apply, layerProbeXi_apply]
    exact Finset.sum_subtype (Finset.univ.erase t) (fun i ↦ by simp) _
  ext j i
  rw [eval_integral_matrix Integrable.of_finite]
  simp only [Matrix.vecMulVec_apply, probeVecVCross, hM_eq, layerProbeU_apply, layerProbeXi_apply,
    Matrix.zero_apply]
  have hcomp := integral_comp_measurePreserving_finite hmp'
    (fun x : ((Fin (n t) → Bool) × (Fin (r t) → Bool)) ×
        (∀ j : {i : Fin L // i ≠ t}, (Fin (n j.1) → Bool) × (Fin (r j.1) → Bool)) ↦
      (Mcross x.2)ᵀ.mulVec (rademacherSignVec x.1.2) j * rademacherSignVec x.1.1 i)
  rw [layerBiProbeMeasure]
  refine hcomp.trans ?_
  rw [integral_prod_symm _ Integrable.of_finite]
  have hinner : ∀ q, ∫ uv, (Mcross q)ᵀ.mulVec (rademacherSignVec uv.2) j *
      rademacherSignVec uv.1 i ∂((rademacherVecMeasure (n t)).prod (rademacherVecMeasure (r t))) =
      0 := fun q ↦ by
    have hcomm : (fun uv : (Fin (n t) → Bool) × (Fin (r t) → Bool) ↦
        (Mcross q)ᵀ.mulVec (rademacherSignVec uv.2) j * rademacherSignVec uv.1 i) =
      fun uv ↦ rademacherSignVec uv.1 i *
        (Mcross q)ᵀ.mulVec (rademacherSignVec uv.2) j := by ext uv; ring
    rw [hcomm, integral_prod_mul (f := fun u ↦ rademacherSignVec u i)
      (g := fun ξ ↦ (Mcross q)ᵀ.mulVec (rademacherSignVec ξ) j),
      integral_rademacherSignVec_apply, zero_mul]
  simp_rw [hinner]
  simp

/-- Under `layerBiProbeMeasure r n` for fixed $(P, Z, \tilde{\mathcal{H}})$, the cross-layer
transpose outer product has zero expectation. -/
theorem integral_layerBiProbeMeasure_cross_sharp_eq_zero {L : ℕ} {m r n : Fin L → ℕ}
    (P : LayerProjector m r) (Z : MatrixBlockSpace m n)
    (H_tilde : MatrixBlockSpace r n →L[ℝ] MatrixBlockSpace r n) (t : Fin L) :
    ∫ p, Matrix.vecMulVec (layerProbeXi p t)
      (probeVecWCross P Z H_tilde (layerProbeU p) (layerProbeXi p) t)
      ∂layerBiProbeMeasure r n = 0 := by
  have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun i : Fin L ↦ (rademacherVecMeasure (n i)).prod (rademacherVecMeasure (r i)))
    (fun i : Fin L ↦ i = t)
  have h2a := @MeasureTheory.measurePreserving_eval {i : Fin L // i = t}
    (fun i ↦ (Fin (n i.1) → Bool) × (Fin (r i.1) → Bool))
    (Subtype.fintype (fun i : Fin L ↦ i = t)) _
    (fun i ↦ (rademacherVecMeasure (n i.1)).prod (rademacherVecMeasure (r i.1))) _ ⟨t, rfl⟩
  have hmp' := (h2a.prod (MeasurePreserving.id _)).comp hmp
  let Mcross : (∀ j : {i : Fin L // i ≠ t}, (Fin (n j.1) → Bool) × (Fin (r j.1) → Bool)) →
      Matrix (Fin (r t)) (Fin (n t)) ℝ := fun q ↦
    ∑ j : {i : Fin L // i ≠ t},
      (H_tilde (blockInsert j.1 (Matrix.vecMulVec (rademacherSignVec (q j).2)
        (rademacherSignVec (q j).1)))) t
  have hM_eq : ∀ p : LayerBiProbe r n,
      probeOutCross H_tilde (layerProbeU p) (layerProbeXi p) t =
        Mcross (fun j : {i : Fin L // i ≠ t} ↦ p j.1) := fun p ↦ by
    simp only [probeOutCross, Mcross, layerProbeU_apply, layerProbeXi_apply]
    exact Finset.sum_subtype (Finset.univ.erase t) (fun i ↦ by simp) _
  ext a i
  rw [eval_integral_matrix Integrable.of_finite]
  simp only [Matrix.vecMulVec_apply, probeVecWCross, hM_eq, layerProbeU_apply, layerProbeXi_apply,
    Matrix.zero_apply]
  have hcomp := integral_comp_measurePreserving_finite hmp'
    (fun x : ((Fin (n t) → Bool) × (Fin (r t) → Bool)) ×
        (∀ j : {i : Fin L // i ≠ t}, (Fin (n j.1) → Bool) × (Fin (r j.1) → Bool)) ↦
      rademacherSignVec x.1.2 a *
        (Mcross x.2)ᵀ.mulVec (((P t)ᵀ * Z t).mulVec (rademacherSignVec x.1.1)) i)
  rw [layerBiProbeMeasure]
  refine hcomp.trans ?_
  rw [integral_prod_symm _ Integrable.of_finite]
  have hinner : ∀ q, ∫ uv, rademacherSignVec uv.2 a *
      (Mcross q)ᵀ.mulVec (((P t)ᵀ * Z t).mulVec (rademacherSignVec uv.1)) i
      ∂((rademacherVecMeasure (n t)).prod (rademacherVecMeasure (r t))) = 0 := fun q ↦ by
    have hcomm : (fun uv : (Fin (n t) → Bool) × (Fin (r t) → Bool) ↦
        rademacherSignVec uv.2 a *
          (Mcross q)ᵀ.mulVec (((P t)ᵀ * Z t).mulVec (rademacherSignVec uv.1)) i) =
      fun uv ↦ (Mcross q)ᵀ.mulVec (((P t)ᵀ * Z t).mulVec (rademacherSignVec uv.1)) i *
        rademacherSignVec uv.2 a := by ext uv; ring
    rw [hcomm, integral_prod_mul
      (f := fun u ↦ (Mcross q)ᵀ.mulVec (((P t)ᵀ * Z t).mulVec (rademacherSignVec u)) i)
      (g := fun ξ ↦ rademacherSignVec ξ a), integral_rademacherSignVec_apply, mul_zero]
  simp_rw [hinner]
  simp

/-- Integrating `diagCorrHVPBlock` over `layerBiProbeMeasure r n` eliminates cross-layer probe
terms and reduces to the single-layer bi-probe expectation of `corrHVP` on the self-block operator
$W \mapsto (\tilde{\mathcal{H}}[E_t(W)])_t$. -/
theorem integral_layerBiProbeMeasure_diagCorrHVPBlock {L : ℕ} {m r n : Fin L → ℕ}
    (P : LayerProjector m r) (Z : MatrixBlockSpace m n)
    (H_tilde : MatrixBlockSpace r n →L[ℝ] MatrixBlockSpace r n) (t : Fin L) :
    ∫ p, diagCorrHVPBlock P Z H_tilde (layerProbeU p) (layerProbeXi p) t
      ∂layerBiProbeMeasure r n =
    ∫ uv, corrHVP (P t) (Z t) (fun W ↦ (H_tilde (blockInsert t W)) t)
      (rademacherSignVec uv.1) (rademacherSignVec uv.2)
      ∂((rademacherVecMeasure (n t)).prod (rademacherVecMeasure (r t))) := by
  have hC : ∫ p, corrTermC (Z t) ((H_tilde (globalProbeBlock (layerProbeU p) (layerProbeXi p))) t)
      (layerProbeU p t) (layerProbeXi p t) ∂layerBiProbeMeasure r n =
    ∫ p, corrTermC (Z t) (probeOutSelf H_tilde (layerProbeU p) (layerProbeXi p) t)
      (layerProbeU p t) (layerProbeXi p t) ∂layerBiProbeMeasure r n := by
    simp_rw [globalProbeBlock_apply_eq_self_add_cross H_tilde _ _ t, corrTermC_add]
    rw [integral_add Integrable.of_finite Integrable.of_finite]
    have h0 : ∫ p, corrTermC (Z t) (probeOutCross H_tilde (layerProbeU p) (layerProbeXi p) t)
        (layerProbeU p t) (layerProbeXi p t) ∂layerBiProbeMeasure r n = 0 := by
      have hmul := (matrixMulLeftCLM (Z t)).integral_comp_comm (μ := layerBiProbeMeasure r n)
        (φ := fun p ↦ Matrix.vecMulVec (probeVecVCross H_tilde (layerProbeU p) (layerProbeXi p) t)
          (layerProbeU p t)) Integrable.of_finite
      refine hmul.trans ?_
      rw [integral_layerBiProbeMeasure_cross_trace_eq_zero H_tilde t]
      exact Matrix.mul_zero (Z t)
    rw [h0, add_zero]
  have hB : ∫ p, corrTermBSharp (P t) (Z t)
      ((H_tilde (globalProbeBlock (layerProbeU p) (layerProbeXi p))) t)
      (layerProbeU p t) (layerProbeXi p t) ∂layerBiProbeMeasure r n =
    ∫ p, corrTermBSharp (P t) (Z t) (probeOutSelf H_tilde (layerProbeU p) (layerProbeXi p) t)
      (layerProbeU p t) (layerProbeXi p t) ∂layerBiProbeMeasure r n := by
    simp_rw [globalProbeBlock_apply_eq_self_add_cross H_tilde _ _ t, corrTermBSharp_add]
    rw [integral_add Integrable.of_finite Integrable.of_finite]
    have h0 : ∫ p, corrTermBSharp (P t) (Z t)
        (probeOutCross H_tilde (layerProbeU p) (layerProbeXi p) t)
        (layerProbeU p t) (layerProbeXi p t) ∂layerBiProbeMeasure r n = 0 := by
      have hmul := (matrixMulLeftCLM (P t)).integral_comp_comm (μ := layerBiProbeMeasure r n)
        (φ := fun p ↦ Matrix.vecMulVec (layerProbeXi p t)
          (probeVecWCross P Z H_tilde (layerProbeU p) (layerProbeXi p) t)) Integrable.of_finite
      refine hmul.trans ?_
      rw [integral_layerBiProbeMeasure_cross_sharp_eq_zero P Z H_tilde t]
      exact Matrix.mul_zero (P t)
    rw [h0, add_zero]
  simp_rw [diagCorrHVPBlock_def]
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_smul, integral_smul, integral_smul, hB, hC]
  have hmp := measurePreserving_eval_layerBiProbeMeasure r n t
  have hpush := integral_comp_measurePreserving_finite hmp
    (fun uv : (Fin (n t) → Bool) × (Fin (r t) → Bool) ↦
      corrHVP (P t) (Z t) (fun W ↦ (H_tilde (blockInsert t W)) t)
        (rademacherSignVec uv.1) (rademacherSignVec uv.2))
  rw [← hpush]
  simp only [corrHVP_def, naiveLiftedHVP_apply, maskedLiftedHVP_def, probeOutSelf,
    layerProbeU_apply, layerProbeXi_apply]
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_smul, integral_smul, integral_smul]

end Papers.arxiv_2605_10288

end

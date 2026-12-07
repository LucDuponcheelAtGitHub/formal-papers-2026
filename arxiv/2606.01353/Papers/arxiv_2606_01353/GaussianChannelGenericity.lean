module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Low-Subpacketization MIMO Coded Caching with Flexible Stream
   Allocation", arXiv:2606.01353 (v1), https://arxiv.org/abs/2606.01353. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Papers.arxiv_2606_01353.Defs
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Complex Gaussian MIMO Channel Model and Almost-Sure Channel Genericity

This module formalizes the independent and identically distributed (i.i.d.) unit-variance
circularly symmetric complex Gaussian MIMO broadcast channel and receiver noise laws of Section II
in `arXiv:2606.01353v2` on canonical `TauCeti` (`TauCeti.Probability.properComplexGaussianMeasure`)
and `PaperLib` (`ProbabilityTheory.stdComplexGaussianMeasure`) carriers, and proves that channel
realizations satisfy `IsGenericMimoChannel` almost surely, so every `LinearMimoCachingScheme`
achieves exact simultaneous linear stream decodability with probability one.

## Main declarations

- `Papers.arxiv_2606_01353.nullSingletonClass_stdComplexGaussianMeasure`: Atomlessness
  (`NullSingletonClass`) of the canonical $\mathcal{CN}(0, 1)$ measure
  `ProbabilityTheory.stdComplexGaussianMeasure`, together with its real/imaginary marginals
  (`map_re_stdComplexGaussianMeasure`, `map_im_stdComplexGaussianMeasure`) and zero-mean identity
  (`integral_stdComplexGaussianMeasure`).
- `Papers.arxiv_2606_01353.gaussianNoiseMeasure`,
  `Papers.arxiv_2606_01353.map_receiveCombine_gaussianNoiseMeasure`: Circularly symmetric
  complex Gaussian additive receiver noise $\mathbf{z}_k(\mathcal{X}) \sim
  \mathcal{CN}(\mathbf{0}, N_0 \mathbf{I}_G)$ and its linear receive-combining covariance
  transport.
- `Papers.arxiv_2606_01353.iidSquareMatrixMeasure`,
  `Papers.arxiv_2606_01353.iidMimoChannelMeasure`,
  `Papers.arxiv_2606_01353.gaussianMimoChannelMeasure`,
  `Papers.arxiv_2606_01353.gaussianMimoChannelMeasure_eq_map_properComplexGaussian`: Product
  measures on $\mathbb{C}^{m \times m}$ and on $K$-user $G \times L$ MIMO channel families with
  i.i.d. entries drawn from a single-entry law $\mu$, specialized to
  `ProbabilityTheory.stdComplexGaussianMeasure`.
- `Papers.arxiv_2606_01353.ae_det_ne_zero_iidSquareMatrixMeasure`: Almost-sure non-singularity of
  square complex random matrices with i.i.d. atomless probability entries, proved by induction on
  dimension via the Schur complement determinant identity `Matrix.det_fromBlocks₁₁`.
- `Papers.arxiv_2606_01353.ae_isGenericMimoChannel_of_nullSingleton`,
  `Papers.arxiv_2606_01353.ae_isGenericMimoChannel_gaussian`: Almost-sure full-row-rank general
  position (`IsGenericMimoChannel`) under any i.i.d. atomless probability channel model and under
  the i.i.d. $\mathcal{CN}(0, 1)$ MIMO broadcast channel model.
- `Papers.arxiv_2606_01353.LinearMimoCachingScheme.ae_gaussian_linear_decodable`,
  `Papers.arxiv_2606_01353.LinearMimoCachingScheme.ae_gaussian_noiseless_stream_recovery`:
  Almost-sure simultaneous linear stream decodability for any constructive
  `LinearMimoCachingScheme` over the i.i.d. $\mathcal{CN}(0, 1)$ MIMO broadcast channel.

## Source correspondence

- Section II (`SystemModel_l.tex:8-13`): i.i.d. zero-mean unit-variance complex Gaussian channel
  entries $\mathbf{H}_k(\mathcal{X}) \in \mathbb{C}^{G \times L}$ and additive receiver noise
  $\mathbf{z}_k(\mathcal{X}) \sim \mathcal{CN}(\mathbf{0}, N_0 \mathbf{I})$
  (`integral_stdComplexGaussianMeasure`, `gaussianNoiseMeasure`,
  `map_receiveCombine_gaussianNoiseMeasure`, `gaussianMimoChannelMeasure`,
  `integral_entry_gaussianMimoChannelMeasure`, `integral_norm_sq_entry_gaussianMimoChannelMeasure`)
  and almost-sure channel genericity enabling linear precoding and receive beamforming
  (`ae_isGenericMimoChannel_gaussian`, `LinearMimoCachingScheme.ae_gaussian_linear_decodable`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_01353

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal ENNReal ComplexOrder

/-! ### Standard Complex Gaussian Properties and Additive Receiver Noise Law -/

/-- The canonical standard circularly symmetric complex Gaussian measure
`ProbabilityTheory.stdComplexGaussianMeasure` assigns measure zero to every singleton in
$\mathbb{C}$. -/
theorem nullSingletonClass_stdComplexGaussianMeasure :
    NullSingletonClass stdComplexGaussianMeasure := by
  refine ⟨fun z ↦ ?_⟩
  let γ : Measure ℝ := gaussianReal 0 (2⁻¹ : ℝ≥0)
  have hvar : (2⁻¹ : ℝ≥0) ≠ 0 := by norm_num
  let instNull : NullSingletonClass γ := nullSingletonClass_gaussianReal hvar
  have hmeas : Measurable (fun w : ℂ ↦ (w.re, w.im)) := by fun_prop
  have hpre : {z} ⊆ (fun w : ℂ ↦ (w.re, w.im)) ⁻¹' ({(z.re, z.im)} : Set (ℝ × ℝ)) := by
    intro w hw
    simp only [Set.mem_singleton_iff] at hw
    subst hw
    simp
  have hle : stdComplexGaussianMeasure {z} ≤
      stdComplexGaussianMeasure ((fun w : ℂ ↦ (w.re, w.im)) ⁻¹' {(z.re, z.im)}) :=
    measure_mono hpre
  rw [← Measure.map_apply hmeas (measurableSet_singleton (z.re, z.im)),
    map_re_im_stdComplexGaussianMeasure, ← Set.singleton_prod_singleton, Measure.prod_prod] at hle
  have hz0 : γ {z.re} = 0 := @measure_singleton ℝ _ γ instNull z.re
  rw [hz0, zero_mul] at hle
  exact le_antisymm hle bot_le

local instance instNullSingletonClassStdComplexGaussianMeasure :
    NullSingletonClass stdComplexGaussianMeasure :=
  nullSingletonClass_stdComplexGaussianMeasure

/-- The real-part marginal of `ProbabilityTheory.stdComplexGaussianMeasure` is
$\mathcal{N}(0, 1/2)$. -/
theorem map_re_stdComplexGaussianMeasure :
    stdComplexGaussianMeasure.map Complex.re = gaussianReal 0 (2⁻¹ : ℝ≥0) := by
  have hmeas : Measurable (fun z : ℂ ↦ (z.re, z.im)) := by fun_prop
  rw [← Measure.fst_prod (μ := gaussianReal 0 (2⁻¹ : ℝ≥0)) (ν := gaussianReal 0 (2⁻¹ : ℝ≥0)),
    ← map_re_im_stdComplexGaussianMeasure]
  change stdComplexGaussianMeasure.map Complex.re =
    (stdComplexGaussianMeasure.map (fun z : ℂ ↦ (z.re, z.im))).map Prod.fst
  rw [Measure.map_map measurable_fst hmeas]
  rfl

/-- The imaginary-part marginal of `ProbabilityTheory.stdComplexGaussianMeasure` is
$\mathcal{N}(0, 1/2)$. -/
theorem map_im_stdComplexGaussianMeasure :
    stdComplexGaussianMeasure.map Complex.im = gaussianReal 0 (2⁻¹ : ℝ≥0) := by
  have hmeas : Measurable (fun z : ℂ ↦ (z.re, z.im)) := by fun_prop
  rw [← Measure.snd_prod (μ := gaussianReal 0 (2⁻¹ : ℝ≥0)) (ν := gaussianReal 0 (2⁻¹ : ℝ≥0)),
    ← map_re_im_stdComplexGaussianMeasure]
  change stdComplexGaussianMeasure.map Complex.im =
    (stdComplexGaussianMeasure.map (fun z : ℂ ↦ (z.re, z.im))).map Prod.snd
  rw [Measure.map_map measurable_snd hmeas]
  rfl

/-- Identity map $z \mapsto z$ is Bochner integrable under `stdComplexGaussianMeasure`. -/
theorem integrable_id_stdComplexGaussianMeasure :
    Integrable (fun z : ℂ ↦ z) stdComplexGaussianMeasure := by
  have hmem : MemLp (fun w : Fin 1 → ℂ ↦ w 0) 1
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) :=
    TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 1 0 1 (by simp)
  have hint : Integrable (fun w : Fin 1 → ℂ ↦ w 0)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) :=
    hmem.integrable le_rfl
  rw [stdComplexGaussianMeasure_def]
  exact (integrable_map_measure aestronglyMeasurable_id
    (measurable_pi_apply 0).aemeasurable).mpr hint

/-- Zero-mean property $\mathbb{E}[Z] = 0$ for $Z \sim \mathcal{CN}(0, 1)$. -/
theorem integral_stdComplexGaussianMeasure :
    ∫ z : ℂ, z ∂stdComplexGaussianMeasure = 0 := by
  let L : (Fin 1 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0
  have hint : Integrable (fun w : Fin 1 → ℂ ↦ w)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) :=
    integrable_pi_iff.mpr fun i ↦
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
        (0 : Fin 1 → ℂ) 1 i 1 (by simp)).integrable le_rfl
  rw [stdComplexGaussianMeasure_def,
    integral_map (φ := fun w : Fin 1 → ℂ ↦ w 0) (f := fun z : ℂ ↦ z)
      (measurable_pi_apply 0).aemeasurable aestronglyMeasurable_id]
  change ∫ w : Fin 1 → ℂ, L w
    ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1 = 0
  rw [L.integral_comp_id_comm hint, TauCeti.Probability.integral_id_properComplexGaussianMeasure]
  rfl

/-- Squared Euclidean norm $z \mapsto \|z\|^2$ is integrable under `stdComplexGaussianMeasure`. -/
theorem integrable_norm_sq_stdComplexGaussianMeasure :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) stdComplexGaussianMeasure := by
  have hint := TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) 1 0
  simp only [Pi.zero_apply, sub_zero] at hint
  rw [stdComplexGaussianMeasure_def]
  exact (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
    (measurable_pi_apply 0).aemeasurable).mpr hint

/-- Additive receiver noise law $\mathbf{z}_k(\mathcal{X}) \sim \mathcal{CN}(\mathbf{0},
N_0 \mathbf{I}_G)$ on $\mathbb{C}^G$ (`SystemModel_l.tex:12`) represented on
`TauCeti.Probability.properComplexGaussianMeasure`. -/
noncomputable def gaussianNoiseMeasure (G : ℕ) (N₀ : ℝ) : Measure (Fin G → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure
    (0 : Fin G → ℂ) ((N₀ : ℂ) • (1 : Matrix (Fin G) (Fin G) ℂ))

lemma gaussianNoiseMeasure_def (G : ℕ) (N₀ : ℝ) :
    gaussianNoiseMeasure G N₀ =
      TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin G → ℂ) ((N₀ : ℂ) • (1 : Matrix (Fin G) (Fin G) ℂ)) := by
  rfl

/-- `gaussianNoiseMeasure G N₀` is a probability measure on $\mathbb{C}^G$. -/
instance instIsProbabilityMeasureGaussianNoiseMeasure (G : ℕ) (N₀ : ℝ) :
    IsProbabilityMeasure (gaussianNoiseMeasure G N₀) := by
  rw [gaussianNoiseMeasure_def]
  infer_instance

/-- Linear receive combining $\mathbf{U}^{\mathrm{H}} \mathbf{z}$ maps isotropic receiver noise
$\mathcal{CN}(\mathbf{0}, N_0 \mathbf{I}_G)$ to $\mathcal{CN}(\mathbf{0},
N_0 \mathbf{U}^{\mathrm{H}} \mathbf{U})$ on $\mathbb{C}^\beta$ whenever $N_0 \ge 0$. -/
theorem map_receiveCombine_gaussianNoiseMeasure {G β : ℕ} {N₀ : ℝ} (hN₀ : 0 ≤ N₀)
    (U : Matrix (Fin G) (Fin β) ℂ) :
    (gaussianNoiseMeasure G N₀).map (receiveCombine U) =
      TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin β → ℂ) ((N₀ : ℂ) • (Uᴴ * U)) := by
  have hdiag : (N₀ : ℂ) • (1 : Matrix (Fin G) (Fin G) ℂ) =
      Matrix.diagonal (fun _ : Fin G ↦ (N₀ : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hpsd : ((N₀ : ℂ) • (1 : Matrix (Fin G) (Fin G) ℂ)).PosSemidef := by
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal fun _ ↦ Complex.nonneg_iff.mpr ⟨hN₀, rfl⟩
  have hmap : (receiveCombine U : (Fin G → ℂ) → (Fin β → ℂ)) =
      fun z ↦ Uᴴ *ᵥ z + 0 := by
    ext z q
    simp [receiveCombine_def]
  have hcov : Uᴴ * ((N₀ : ℂ) • (1 : Matrix (Fin G) (Fin G) ℂ)) * (Uᴴ)ᴴ =
      (N₀ : ℂ) • (Uᴴ * U) := by
    simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [gaussianNoiseMeasure_def, hmap,
    TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : Fin G → ℂ) hpsd Uᴴ 0,
    Matrix.mulVec_zero, add_zero, hcov]

/-! ### i.i.d. Square Matrix and MIMO Broadcast Channel Product Measures -/

/-- Canonical measurable equivalence between flat entry functions `(Fin m × Fin m) → ℂ` and square
complex matrices `Matrix (Fin m) (Fin m) ℂ`. -/
def squareMatrixMeasurableEquiv (m : ℕ) :
    (Fin m × Fin m → ℂ) ≃ᵐ Matrix (Fin m) (Fin m) ℂ where
  toEquiv :=
    { toFun := fun f ↦ Matrix.of fun i j ↦ f (i, j)
      invFun := fun M p ↦ M p.1 p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  measurable_toFun :=
    Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)
  measurable_invFun :=
    measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply

@[simp]
lemma squareMatrixMeasurableEquiv_apply (m : ℕ) (f : Fin m × Fin m → ℂ) (i j : Fin m) :
    squareMatrixMeasurableEquiv m f i j = f (i, j) := by
  rfl

@[simp]
lemma squareMatrixMeasurableEquiv_symm_apply (m : ℕ) (M : Matrix (Fin m) (Fin m) ℂ)
    (p : Fin m × Fin m) :
    (squareMatrixMeasurableEquiv m).symm M p = M p.1 p.2 := by
  rfl

/-- Product measure on $m \times m$ complex matrices with i.i.d. entries distributed according to
single-entry measure `μ`. -/
noncomputable def iidSquareMatrixMeasure (μ : Measure ℂ) (m : ℕ) :
    Measure (Matrix (Fin m) (Fin m) ℂ) :=
  (Measure.pi fun _ : Fin m × Fin m ↦ μ).map (squareMatrixMeasurableEquiv m)

lemma iidSquareMatrixMeasure_def (μ : Measure ℂ) (m : ℕ) :
    iidSquareMatrixMeasure μ m =
      (Measure.pi fun _ : Fin m × Fin m ↦ μ).map (squareMatrixMeasurableEquiv m) := by
  rfl

/-- `iidSquareMatrixMeasure μ m` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureIidSquareMatrixMeasure (μ : Measure ℂ)
    [IsProbabilityMeasure μ] (m : ℕ) :
    IsProbabilityMeasure (iidSquareMatrixMeasure μ m) := by
  rw [iidSquareMatrixMeasure_def]
  infer_instance

/-- Canonical measurable equivalence between flat entry arrays `(Fin K × Fin G × Fin L) → ℂ` and
$K$-user $G \times L$ complex MIMO channel families `Fin K → Matrix (Fin G) (Fin L) ℂ`. -/
def mimoChannelMeasurableEquiv (K G L : ℕ) :
    (Fin K × Fin G × Fin L → ℂ) ≃ᵐ (Fin K → Matrix (Fin G) (Fin L) ℂ) where
  toEquiv :=
    { toFun := fun f k ↦ Matrix.of fun g l ↦ f (k, g, l)
      invFun := fun H p ↦ H p.1 p.2.1 p.2.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  measurable_toFun :=
    measurable_pi_iff.mpr fun k ↦
      Matrix.measurable_iff.mpr fun g l ↦ measurable_pi_apply (k, g, l)
  measurable_invFun :=
    measurable_pi_iff.mpr fun p ↦
      Matrix.measurable_apply.comp (measurable_pi_apply p.1)

@[simp]
lemma mimoChannelMeasurableEquiv_apply (K G L : ℕ) (f : Fin K × Fin G × Fin L → ℂ)
    (k : Fin K) (g : Fin G) (l : Fin L) :
    mimoChannelMeasurableEquiv K G L f k g l = f (k, g, l) := by
  rfl

@[simp]
lemma mimoChannelMeasurableEquiv_symm_apply (K G L : ℕ)
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (p : Fin K × Fin G × Fin L) :
    (mimoChannelMeasurableEquiv K G L).symm H p = H p.1 p.2.1 p.2.2 := by
  rfl

/-- Product measure on $K$-user $G \times L$ complex MIMO channel families `Fin K → Matrix (Fin G)
(Fin L) ℂ` whose entries are independent and identically distributed with single-entry law `μ`. -/
noncomputable def iidMimoChannelMeasure (μ : Measure ℂ) (K G L : ℕ) :
    Measure (Fin K → Matrix (Fin G) (Fin L) ℂ) :=
  (Measure.pi fun _ : Fin K × Fin G × Fin L ↦ μ).map (mimoChannelMeasurableEquiv K G L)

lemma iidMimoChannelMeasure_def (μ : Measure ℂ) (K G L : ℕ) :
    iidMimoChannelMeasure μ K G L =
      (Measure.pi fun _ : Fin K × Fin G × Fin L ↦ μ).map (mimoChannelMeasurableEquiv K G L) := by
  rfl

/-- `iidMimoChannelMeasure μ K G L` is a probability measure whenever `μ` is a probability
measure. -/
instance instIsProbabilityMeasureIidMimoChannelMeasure (μ : Measure ℂ)
    [IsProbabilityMeasure μ] (K G L : ℕ) :
    IsProbabilityMeasure (iidMimoChannelMeasure μ K G L) := by
  rw [iidMimoChannelMeasure_def]
  infer_instance

/-- Joint law of a $K$-user $G \times L$ MIMO broadcast channel with independent and identically
distributed unit-variance circularly symmetric complex Gaussian entries
`ProbabilityTheory.stdComplexGaussianMeasure`. -/
noncomputable def gaussianMimoChannelMeasure (K G L : ℕ) :
    Measure (Fin K → Matrix (Fin G) (Fin L) ℂ) :=
  iidMimoChannelMeasure stdComplexGaussianMeasure K G L

lemma gaussianMimoChannelMeasure_def (K G L : ℕ) :
    gaussianMimoChannelMeasure K G L =
      iidMimoChannelMeasure stdComplexGaussianMeasure K G L := by
  rfl

/-- `gaussianMimoChannelMeasure K G L` agrees with the pushforward of the canonical flat
`TauCeti.Probability.properComplexGaussianMeasure 0 1` law. -/
theorem gaussianMimoChannelMeasure_eq_map_properComplexGaussian (K G L : ℕ) :
    gaussianMimoChannelMeasure K G L =
      (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin K × Fin G × Fin L → ℂ) 1).map (mimoChannelMeasurableEquiv K G L) := by
  rw [gaussianMimoChannelMeasure_def, iidMimoChannelMeasure_def,
    properComplexGaussianMeasure_zero_one_eq_pi]

/-- `gaussianMimoChannelMeasure K G L` is a probability measure. -/
instance instIsProbabilityMeasureGaussianMimoChannelMeasure (K G L : ℕ) :
    IsProbabilityMeasure (gaussianMimoChannelMeasure K G L) := by
  rw [gaussianMimoChannelMeasure_def]
  infer_instance

/-- Under `iidMimoChannelMeasure μ K G L` for a probability measure `μ`, every individual antenna
channel coefficient `(k, g, l)` has marginal law `μ`. -/
theorem map_entry_iidMimoChannelMeasure (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {K G L : ℕ} (k : Fin K) (g : Fin G) (l : Fin L) :
    (iidMimoChannelMeasure μ K G L).map (fun H ↦ H k g l) = μ := by
  have hmeas : Measurable (fun H : Fin K → Matrix (Fin G) (Fin L) ℂ ↦ H k g l) :=
    Matrix.measurable_apply.comp (measurable_pi_apply k)
  rw [iidMimoChannelMeasure_def,
    Measure.map_map hmeas (mimoChannelMeasurableEquiv K G L).measurable]
  exact (measurePreserving_eval (fun _ : Fin K × Fin G × Fin L ↦ μ) (k, g, l)).map_eq

/-- Every channel coefficient $H_k(g, l)$ under `gaussianMimoChannelMeasure K G L` has zero mean. -/
theorem integral_entry_gaussianMimoChannelMeasure {K G L : ℕ}
    (k : Fin K) (g : Fin G) (l : Fin L) :
    ∫ H, H k g l ∂gaussianMimoChannelMeasure K G L = 0 := by
  have hmeas : Measurable (fun H : Fin K → Matrix (Fin G) (Fin L) ℂ ↦ H k g l) :=
    Matrix.measurable_apply.comp (measurable_pi_apply k)
  have hmap := map_entry_iidMimoChannelMeasure stdComplexGaussianMeasure k g l
  rw [gaussianMimoChannelMeasure_def, ← integral_stdComplexGaussianMeasure, ← hmap,
    integral_map hmeas.aemeasurable]
  · simp [hmap]
  · exact aestronglyMeasurable_id

/-- Every channel coefficient $H_k(g, l)$ under `gaussianMimoChannelMeasure K G L` has unit second
moment $\mathbb{E}[\|H_k(g, l)\|^2] = 1$. -/
theorem integral_norm_sq_entry_gaussianMimoChannelMeasure {K G L : ℕ}
    (k : Fin K) (g : Fin G) (l : Fin L) :
    ∫ H, ‖H k g l‖ ^ 2 ∂gaussianMimoChannelMeasure K G L = 1 := by
  have hmeas : Measurable (fun H : Fin K → Matrix (Fin G) (Fin L) ℂ ↦ H k g l) :=
    Matrix.measurable_apply.comp (measurable_pi_apply k)
  have hmap := map_entry_iidMimoChannelMeasure stdComplexGaussianMeasure k g l
  rw [gaussianMimoChannelMeasure_def, ← integral_norm_sq_stdComplexGaussianMeasure, ← hmap,
    integral_map hmeas.aemeasurable]
  · simp [hmap]
  · exact (continuous_norm.pow 2).aestronglyMeasurable

/-! ### Almost-Sure Non-Singularity of i.i.d. Atomless Square Matrices -/

private lemma measurePreserving_pi_comp_embedding {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (e : ι ↪ κ) :
    MeasurePreserving (fun (x : κ → ℂ) (i : ι) ↦ x (e i))
      (Measure.pi fun _ : κ ↦ μ) (Measure.pi fun _ : ι ↦ μ) := by
  classical
  let proj : (κ → ℂ) → (ι → ℂ) := fun x i ↦ x (e i)
  have hmeas : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : κ → Set ℂ := fun k ↦ if h : ∃ i, e i = k then s h.choose else Set.univ
  have ht : ∀ i : ι, t (e i) = s i := fun i ↦ by
    have hex : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [t, dite_eq_left, hex, e.injective hex.choose_spec]
  have hpre : proj ⁻¹' Set.univ.pi s = ((Finset.univ.map e : Finset κ) : Set κ).pi t := by
    ext x
    simp [proj, ht]
  rw [hpre, Measure.pi_pi_finset, Finset.prod_map]
  exact Finset.prod_congr rfl fun i _ ↦ congrArg μ (ht i)

private lemma det_update_last_eq_schur {m : ℕ} (x : Fin (m + 1) × Fin (m + 1) → ℂ) (d : ℂ)
    (hA : (Matrix.of fun i j : Fin m ↦ x (i.castSucc, j.castSucc)).det ≠ 0) :
    let A : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦ x (i.castSucc, j.castSucc)
    let B : Matrix (Fin m) (Fin 1) ℂ := Matrix.of fun i _ ↦ x (i.castSucc, Fin.last m)
    let C : Matrix (Fin 1) (Fin m) ℂ := Matrix.of fun _ j ↦ x (Fin.last m, j.castSucc)
    (Matrix.of fun i j : Fin (m + 1) ↦
        Function.update x (Fin.last m, Fin.last m) d (i, j)).det =
      A.det * (d - (C * A⁻¹ * B) 0 0) := by
  intro A B C
  let D : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ d
  let Md : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of fun i j ↦ Function.update x (Fin.last m, Fin.last m) d (i, j)
  let hInv : Invertible A := Matrix.invertibleOfIsUnitDet A hA.isUnit
  have hcast : ∀ i : Fin m, finSumFinEquiv (Sum.inl i : Fin m ⊕ Fin 1) = i.castSucc := fun i ↦ by
    ext
    simp
  have hlast : ∀ k : Fin 1, finSumFinEquiv (Sum.inr k : Fin m ⊕ Fin 1) = Fin.last m := fun k ↦ by
    ext
    fin_cases k
    simp
  have hsub : Md.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks A B C D := by
    ext (i | k₁) (j | k₂)
    · have hne : (i.castSucc, j.castSucc) ≠ (Fin.last m, Fin.last m) := by
        intro h
        exact Fin.castSucc_ne_last i (Prod.mk.inj h).1
      simp [Md, A, hcast, hne]
    · have hne : (i.castSucc, Fin.last m) ≠ (Fin.last m, Fin.last m) := by
        intro h
        exact Fin.castSucc_ne_last i (Prod.mk.inj h).1
      simp [Md, B, hcast, hlast, hne]
    · have hne : (Fin.last m, j.castSucc) ≠ (Fin.last m, Fin.last m) := by
        intro h
        exact Fin.castSucc_ne_last j (Prod.mk.inj h).2
      simp [Md, C, hcast, hlast, hne]
    · simp [Md, D, hlast]
  have hdet : Md.det = (Matrix.fromBlocks A B C D).det := by
    rw [← hsub, Matrix.det_submatrix_equiv_self]
  rw [hdet, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    Matrix.det_unique (D - C * A⁻¹ * B)]
  simp [D]

private lemma measurable_det_of_pi (m : ℕ) :
    Measurable (fun x : Fin m × Fin m → ℂ ↦ (Matrix.of fun i j ↦ x (i, j)).det) := by
  have hdet : Measurable (Matrix.det : Matrix (Fin m) (Fin m) ℂ → ℂ) :=
    (continuous_id.matrix_det).measurable
  exact hdet.comp (squareMatrixMeasurableEquiv m).measurable

/-- Under any i.i.d. product measure on `(Fin m × Fin m) → ℂ` whose single-entry probability law
`μ` assigns measure zero to singletons, the matrix `(i, j) ↦ f (i, j)` has nonzero determinant
almost surely. -/
theorem ae_det_ne_zero_pi (μ : Measure ℂ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (m : ℕ) :
    ∀ᵐ f ∂Measure.pi (fun _ : Fin m × Fin m ↦ μ),
      (Matrix.of fun i j ↦ f (i, j)).det ≠ 0 := by
  induction m with
  | zero =>
    exact Filter.Eventually.of_forall fun _ ↦ by simp
  | succ m ih =>
    let P := Measure.pi (fun _ : Fin (m + 1) × Fin (m + 1) ↦ μ)
    let emb : Fin m × Fin m ↪ Fin (m + 1) × Fin (m + 1) :=
      ⟨fun p ↦ (p.1.castSucc, p.2.castSucc), fun p₁ p₂ h ↦ by
        exact Prod.ext (Fin.castSucc_inj.mp (Prod.mk.inj h).1)
          (Fin.castSucc_inj.mp (Prod.mk.inj h).2)⟩
    have hmp := measurePreserving_pi_comp_embedding μ emb
    have hminor : ∀ᵐ x ∂P,
        (Matrix.of fun i j : Fin m ↦ x (i.castSucc, j.castSucc)).det ≠ 0 :=
      hmp.quasiMeasurePreserving.ae ih
    let E : Set (Fin (m + 1) × Fin (m + 1) → ℂ) :=
      {x | (Matrix.of fun i j ↦ x (i, j)).det = 0 ∧
        (Matrix.of fun i j : Fin m ↦ x (i.castSucc, j.castSucc)).det ≠ 0}
    have hE_meas : MeasurableSet E := by
      have h1 : MeasurableSet {x : Fin (m + 1) × Fin (m + 1) → ℂ |
          (Matrix.of fun i j ↦ x (i, j)).det = 0} :=
        (measurable_det_of_pi (m + 1)) (MeasurableSet.singleton 0)
      have h2 : MeasurableSet {x : Fin (m + 1) × Fin (m + 1) → ℂ |
          (Matrix.of fun i j : Fin m ↦ x (i.castSucc, j.castSucc)).det ≠ 0} :=
        ((measurable_det_of_pi m).comp hmp.measurable) (MeasurableSet.singleton 0).compl
      exact h1.inter h2
    have hPE : P E = 0 := by
      let c₀ : Fin (m + 1) × Fin (m + 1) := (Fin.last m, Fin.last m)
      let indE : (Fin (m + 1) × Fin (m + 1) → ℂ) → ℝ≥0∞ := E.indicator 1
      rw [← lintegral_indicator_one hE_meas]
      have hmarg : lmarginal (fun _ ↦ μ) {c₀} indE = lmarginal (fun _ ↦ μ) {c₀} 0 := by
        ext x
        rw [lmarginal_singleton, lmarginal_singleton]
        simp only [Pi.zero_apply, lintegral_zero]
        by_cases hA : (Matrix.of fun i j : Fin m ↦ x (i.castSucc, j.castSucc)).det = 0
        · have hzero : ∀ d : ℂ, indE (Function.update x c₀ d) = 0 := fun d ↦ by
            refine Set.indicator_of_notMem ?_ 1
            intro hxE
            apply hxE.2
            have hsame : (Matrix.of fun i j : Fin m ↦
                Function.update x c₀ d (i.castSucc, j.castSucc)) =
                Matrix.of fun i j : Fin m ↦ x (i.castSucc, j.castSucc) := by
              ext i j
              have hne : (i.castSucc, j.castSucc) ≠ c₀ := by
                intro h
                exact Fin.castSucc_ne_last i (Prod.mk.inj h).1
              simp [Function.update_of_ne hne]
            rwa [hsame]
          simp [hzero]
        · let A : Matrix (Fin m) (Fin m) ℂ :=
            Matrix.of fun i j ↦ x (i.castSucc, j.castSucc)
          let B : Matrix (Fin m) (Fin 1) ℂ :=
            Matrix.of fun i _ ↦ x (i.castSucc, Fin.last m)
          let C : Matrix (Fin 1) (Fin m) ℂ :=
            Matrix.of fun _ j ↦ x (Fin.last m, j.castSucc)
          let d₀ : ℂ := (C * A⁻¹ * B) 0 0
          have hae : (fun d : ℂ ↦ indE (Function.update x c₀ d)) =ᵐ[μ] 0 := by
            filter_upwards [Measure.ae_ne μ d₀] with d hd
            refine Set.indicator_of_notMem ?_ 1
            intro hxE
            have hdet := det_update_last_eq_schur x d hA
            rw [hxE.1] at hdet
            rcases mul_eq_zero.mp hdet.symm with hA0 | hsub0
            · exact hA hA0
            · exact hd (sub_eq_zero.mp hsub0)
          rw [lintegral_congr_ae hae]
          exact lintegral_zero
      rw [lintegral_eq_of_lmarginal_eq {c₀} (measurable_one.indicator hE_meas)
        measurable_zero hmarg]
      exact lintegral_zero
    have hnotE : ∀ᵐ x ∂P, x ∉ E := compl_mem_ae_iff.mpr hPE
    filter_upwards [hminor, hnotE] with x hx_minor hx_notE hx_det
    exact hx_notE ⟨hx_det, hx_minor⟩

/-- Almost every $m \times m$ complex matrix drawn from `iidSquareMatrixMeasure μ m` with atomless
single-entry probability law `μ` is non-singular (`M.det ≠ 0`). -/
theorem ae_det_ne_zero_iidSquareMatrixMeasure (μ : Measure ℂ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (m : ℕ) :
    ∀ᵐ M ∂iidSquareMatrixMeasure μ m, M.det ≠ 0 := by
  rw [iidSquareMatrixMeasure_def,
    ae_map_iff (squareMatrixMeasurableEquiv m).measurable.aemeasurable]
  · exact ae_det_ne_zero_pi μ m
  · exact (continuous_id.matrix_det).measurable (MeasurableSet.singleton 0).compl

/-! ### Almost-Sure MIMO Channel Genericity and Linear Stream Decodability -/

private lemma measurePreserving_submatrix_iidMimoChannelMeasure (μ : Measure ℂ)
    [IsProbabilityMeasure μ] {K G L m : ℕ} (hm : m ≤ L) (r : Fin m ↪ Fin K × Fin G) :
    MeasurePreserving
      (fun H : Fin K → Matrix (Fin G) (Fin L) ℂ ↦
        Matrix.of fun i j : Fin m ↦ H (r i).1 (r i).2 (Fin.castLE hm j))
      (iidMimoChannelMeasure μ K G L) (iidSquareMatrixMeasure μ m) := by
  let emb : Fin m × Fin m ↪ Fin K × Fin G × Fin L :=
    ⟨fun p ↦ ((r p.1).1, (r p.1).2, Fin.castLE hm p.2), fun p₁ p₂ h ↦ by
      have hr : r p₁.1 = r p₂.1 :=
        Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
      have hc : Fin.castLE hm p₁.2 = Fin.castLE hm p₂.2 :=
        (Prod.mk.inj (Prod.mk.inj h).2).2
      exact Prod.ext (r.injective hr) (Fin.castLE_injective hm hc)⟩
  have h1 : MeasurePreserving (mimoChannelMeasurableEquiv K G L).symm
      (iidMimoChannelMeasure μ K G L) (Measure.pi fun _ : Fin K × Fin G × Fin L ↦ μ) := by
    refine ⟨(mimoChannelMeasurableEquiv K G L).symm.measurable, ?_⟩
    rw [iidMimoChannelMeasure_def,
      Measure.map_map (mimoChannelMeasurableEquiv K G L).symm.measurable
        (mimoChannelMeasurableEquiv K G L).measurable]
    simp
  have h2 := measurePreserving_pi_comp_embedding μ emb
  have h3 : MeasurePreserving (squareMatrixMeasurableEquiv m)
      (Measure.pi fun _ : Fin m × Fin m ↦ μ) (iidSquareMatrixMeasure μ m) :=
    ⟨(squareMatrixMeasurableEquiv m).measurable, (iidSquareMatrixMeasure_def μ m).symm⟩
  exact (h3.comp h2).comp h1

private lemma linearIndependent_rows_of_leading_det_ne_zero {K G L m : ℕ} (hm : m ≤ L)
    (r : Fin m ↪ Fin K × Fin G) (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (hdet : (Matrix.of fun i j : Fin m ↦ H (r i).1 (r i).2 (Fin.castLE hm j)).det ≠ 0) :
    LinearIndependent ℂ (fun i : Fin m ↦ fun l : Fin L ↦ H (r i).1 (r i).2 l) := by
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  refine hli c ?_
  ext j
  have heval := congr_fun hc (Fin.castLE hm j)
  simpa [Matrix.of_apply] using heval

/-- Under any i.i.d. MIMO channel product measure `iidMimoChannelMeasure μ K G L` whose
single-entry probability law `μ` assigns measure zero to singletons, the channel realization `H`
satisfies `IsGenericMimoChannel G L H` almost surely. -/
theorem ae_isGenericMimoChannel_of_nullSingleton (μ : Measure ℂ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (K G L : ℕ) :
    ∀ᵐ H ∂iidMimoChannelMeasure μ K G L, IsGenericMimoChannel G L H := by
  have hall : ∀ (m : Fin (L + 1)) (r : Fin m.1 ↪ Fin K × Fin G),
      ∀ᵐ H ∂iidMimoChannelMeasure μ K G L,
        LinearIndependent ℂ (fun i : Fin m.1 ↦ fun l : Fin L ↦ H (r i).1 (r i).2 l) := by
    intro m r
    have hm : m.1 ≤ L := Nat.lt_succ_iff.mp m.2
    have hmp := measurePreserving_submatrix_iidMimoChannelMeasure μ hm r
    have hae := hmp.quasiMeasurePreserving.ae (ae_det_ne_zero_iidSquareMatrixMeasure μ m.1)
    filter_upwards [hae] with H hH
    exact linearIndependent_rows_of_leading_det_ne_zero hm r H hH
  have hae_fin : ∀ᵐ H ∂iidMimoChannelMeasure μ K G L,
      ∀ (m : Fin (L + 1)) (r : Fin m.1 ↪ Fin K × Fin G),
        LinearIndependent ℂ (fun i : Fin m.1 ↦ fun l : Fin L ↦ H (r i).1 (r i).2 l) := by
    rw [Filter.eventually_all]
    intro m
    rw [Filter.eventually_all]
    exact hall m
  filter_upwards [hae_fin] with H hH
  rw [isGenericMimoChannel_def]
  intro m hm r
  exact hH ⟨m, Nat.lt_succ_of_le hm⟩ r

/-- Over the i.i.d. unit-variance complex Gaussian MIMO broadcast channel
`gaussianMimoChannelMeasure K G L`, almost every channel realization satisfies
`IsGenericMimoChannel G L H`. -/
theorem ae_isGenericMimoChannel_gaussian (K G L : ℕ) :
    ∀ᵐ H ∂gaussianMimoChannelMeasure K G L, IsGenericMimoChannel G L H := by
  rw [gaussianMimoChannelMeasure_def]
  exact ae_isGenericMimoChannel_of_nullSingleton stdComplexGaussianMeasure K G L

/-- Over the i.i.d. unit-variance complex Gaussian MIMO broadcast channel
`gaussianMimoChannelMeasure K G L`, every constructive `LinearMimoCachingScheme` achieves exact
simultaneous linear stream decodability with cached side-information cancellation almost surely. -/
theorem LinearMimoCachingScheme.ae_gaussian_linear_decodable
    {K t L G N Ω β Θ : ℕ} (scheme : LinearMimoCachingScheme K t L G N Ω β Θ) :
    ∀ᵐ H ∂gaussianMimoChannelMeasure K G L,
      ∀ (s : scheme.Index) (d : Fin K → Fin N) (W : Fin N → Fin Θ → ℂ)
        (z : Fin K → Fin G → ℂ) (k : Fin K) (hk : k ∈ scheme.activeUsers s),
        receiveCombine (scheme.receiveBeamformer s H k hk)
            (mimoReceivedSignal (H k) (scheme.transmitSignal s d H W) (z k)) -
          scheme.cacheCancellation s d H k hk (fun c ↦ W c.1.1 c.1.2) =
        (fun q ↦ W (d k) (scheme.deliveredSubpacket s k hk q)) +
          receiveCombine (scheme.receiveBeamformer s H k hk) (z k) := by
  filter_upwards [ae_isGenericMimoChannel_gaussian K G L] with H hH
  exact scheme.linear_decodable H hH

/-- Over the noiseless i.i.d. unit-variance complex Gaussian MIMO broadcast channel ($z = 0$),
every constructive `LinearMimoCachingScheme` recovers all $\beta$ desired uncached subpackets of
every active user's requested file via linear receive combining and cache cancellation almost
surely. -/
theorem LinearMimoCachingScheme.ae_gaussian_noiseless_stream_recovery
    {K t L G N Ω β Θ : ℕ} (scheme : LinearMimoCachingScheme K t L G N Ω β Θ) :
    ∀ᵐ H ∂gaussianMimoChannelMeasure K G L,
      ∀ (s : scheme.Index) (d : Fin K → Fin N) (W : Fin N → Fin Θ → ℂ)
        (k : Fin K) (hk : k ∈ scheme.activeUsers s),
        receiveCombine (scheme.receiveBeamformer s H k hk)
            ((H k) *ᵥ (scheme.transmitSignal s d H W)) -
          scheme.cacheCancellation s d H k hk (fun c ↦ W c.1.1 c.1.2) =
        fun q ↦ W (d k) (scheme.deliveredSubpacket s k hk q) := by
  filter_upwards [ae_isGenericMimoChannel_gaussian K G L] with H hH s d W k hk
  exact scheme.noiseless_stream_recovery hH s d W k hk

end Papers.arxiv_2606_01353

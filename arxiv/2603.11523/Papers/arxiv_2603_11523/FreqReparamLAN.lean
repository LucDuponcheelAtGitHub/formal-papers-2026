module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingen Pan, "Strict Optimality of Frequency
   and Distribution Estimation Under Local Differential Privacy", arXiv:2603.11523 (v2),
   https://arxiv.org/abs/2603.11523v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11523.FisherOptimality
public import PaperLib.Statistics.Asymptotic.LocalAsymptoticNormality

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Reparameterized Frequency Local Asymptotic Normality (`arXiv:2603.11523v2`)

Constructs the non-injective worst-case frequency $L_1$ lower bound ($\liminf = \infty$), the
spectral reparameterization matrix `freqReparamMat` and its Fisher inverse diagonal identity, and
the reparameterized LAN experiment `freqLanMeas` satisfying `HasLAN` with information matrix
`freqReparamFisher`.
-/

public section

namespace Papers.arxiv_2603_11523

open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace Topology
open scoped Papers.arxiv_2603_11523
open MeasureTheory ProbabilityTheory InformationTheory Filter Convexity TauCeti.Probability

section NonInjectiveFrequencyBranch

private lemma pi_avg_sub_mean_sq_integral {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (g : α → ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    ∫ ω : Fin n → α, ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ μ) = Var[g; μ] / (n : ℝ) := by
  let _ := Fintype.ofFinite α
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let m_g := ∫ a, g a ∂μ
  let P₀ := Measure.pi (fun _ : Fin n ↦ μ)
  let S (ω : Fin n → α) := ∑ i : Fin n, (n : ℝ)⁻¹ * (g (ω i) - m_g)
  have hS_eq (ω : Fin n → α) : (n : ℝ)⁻¹ * (∑ i : Fin n, g (ω i)) - m_g = S ω := by
    simp only [S, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_pos.ne']
  have hmean : ∫ ω, S ω ∂P₀ = 0 := by
    simp only [S, MeasureTheory.integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const m_g),
        integral_comp_eval (μ := fun _ : Fin n ↦ μ) (i := i)
          (measurable_of_finite g).aestronglyMeasurable,
        integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]
  have hindep : Pairwise fun i j : Fin n ↦
      IndepFun (fun ω : Fin n → α ↦ g (ω i) - m_g) (fun ω ↦ g (ω j) - m_g) P₀ := fun _ _ hij ↦
    ((by exact iIndepFun_pi (μ := fun _ : Fin n ↦ μ) (fun _ ↦ aemeasurable_id) :
      iIndepFun (fun i (ω : Fin n → α) ↦ ω i) P₀).indepFun hij).comp
      (measurable_of_finite (fun a ↦ g a - m_g))
      (measurable_of_finite (fun a ↦ g a - m_g))
  have hvar_i (i : Fin n) : Var[fun ω : Fin n → α ↦ g (ω i) - m_g; P₀] = Var[g; μ] :=
    ((measurePreserving_eval (fun _ : Fin n ↦ μ) i).variance_fun_comp
      (f := fun a ↦ g a - m_g) (measurable_of_finite _).aemeasurable).trans
      (variance_sub_const (measurable_of_finite g).aestronglyMeasurable m_g)
  dsimp only [m_g] at hS_eq
  simp_rw [hS_eq]
  rw [← variance_of_integral_eq_zero (measurable_of_finite S).aemeasurable hmean]
  change Var[fun ω ↦ ∑ i : Fin n, (n : ℝ)⁻¹ * (g (ω i) - m_g); P₀] = Var[g; μ] / (n : ℝ)
  rw [variance_weighted_coordinate_sum (fun _ ↦ (n : ℝ)⁻¹) (fun _ ↦ MemLp.of_discrete) hindep]
  simp_rw [hvar_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne']

/-- Average distribution $L_1$ loss is bounded above by the prior expectation of frequency $L_1$
loss plus the sum of coordinate empirical-frequency $L_1$ deviations. -/
lemma avg_empiricalFreq_dist_le {d m n : ℕ} {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (_ : 1 ≤ n)
    (est : (Fin n → Fin m) → Fin d → ℝ) (θ : StdSimplex NNReal (Fin d)) :
    distL1Loss hM est θ ≤
      ∫ X, freqL1Loss hM est X ∂sampleMeasure (categoricalMeasure θ) n +
        ∑ x : Fin d, ∫ X, |empiricalFreq X x - (θ.weights x : ℝ)|
          ∂sampleMeasure (categoricalMeasure θ) n := by
  rw [distL1Loss_def, integral_sampleMeasure_clientResponseMeasure]
  have hX (X : Fin n → Fin d) :
      (∫ O, ∑ x : Fin d, |est O x - (θ.weights x : ℝ)| ∂clientResponseMeasure hM X) ≤
        freqL1Loss hM est X + ∑ x : Fin d, |empiricalFreq X x - (θ.weights x : ℝ)| := by
    have hconst : ∑ x : Fin d, |empiricalFreq X x - (θ.weights x : ℝ)| =
        ∫ _ : Fin n → Fin m, ∑ x : Fin d, |empiricalFreq X x - (θ.weights x : ℝ)|
          ∂clientResponseMeasure hM X := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [freqL1Loss_def, hconst, ← integral_add Integrable.of_finite Integrable.of_finite]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun O ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ ↦ abs_sub_le _ _ _
  calc ∫ X, (∫ O, ∑ x : Fin d, |est O x - (θ.weights x : ℝ)| ∂clientResponseMeasure hM X)
        ∂sampleMeasure (categoricalMeasure θ) n
      ≤ ∫ X, (freqL1Loss hM est X + ∑ x : Fin d, |empiricalFreq X x - (θ.weights x : ℝ)|)
          ∂sampleMeasure (categoricalMeasure θ) n :=
        integral_mono Integrable.of_finite Integrable.of_finite hX
    _ = ∫ X, freqL1Loss hM est X ∂sampleMeasure (categoricalMeasure θ) n +
          ∑ x : Fin d, ∫ X, |empiricalFreq X x - (θ.weights x : ℝ)|
            ∂sampleMeasure (categoricalMeasure θ) n := by
        rw [integral_add Integrable.of_finite Integrable.of_finite,
          MeasureTheory.integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]

private lemma integral_abs_empiricalFreq_sub_le {d n : ℕ} (θ : StdSimplex NNReal (Fin d))
    (hn : 1 ≤ n) (x : Fin d) :
    ∫ X : Fin n → Fin d, |empiricalFreq X x - (θ.weights x : ℝ)|
      ∂sampleMeasure (categoricalMeasure θ) n ≤ 1 / √(n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let μ_X := sampleMeasure (categoricalMeasure θ) n
  let ind : Fin d → ℝ := fun y ↦ if y = x then 1 else 0
  have hind1 : ∫ y, ind y ∂categoricalMeasure θ = (θ.weights x : ℝ) := by
    rw [integral_categoricalMeasure]; simp [ind]
  have hind2 : ∫ y, (ind ^ 2) y ∂categoricalMeasure θ = (θ.weights x : ℝ) := by
    rw [integral_categoricalMeasure]; simp [ind]
  have hθ_sum : ∑ y : Fin d, (θ.weights y : ℝ) = 1 := by exact_mod_cast θ.total_of_fintype
  have hθ_le : (θ.weights x : ℝ) ≤ 1 := hθ_sum ▸
    Finset.single_le_sum (fun y _ ↦ (θ.weights y).coe_nonneg) (Finset.mem_univ x)
  have hvar_le : Var[ind; categoricalMeasure θ] ≤ 1 := by
    rw [variance_eq_sub MemLp.of_discrete, hind1, hind2]
    linarith [sq_nonneg (θ.weights x : ℝ)]
  have hrew (X : Fin n → Fin d) :
      empiricalFreq X x - (θ.weights x : ℝ) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ind (X i) - ∫ y, ind y ∂categoricalMeasure θ := by
    rw [hind1, empiricalFreq_apply, div_eq_inv_mul]; congr 1
    simp [ind, Finset.sum_boole]
  have hsq : ∫ X, (empiricalFreq X x - (θ.weights x : ℝ)) ^ 2 ∂μ_X ≤ 1 / (n : ℝ) := by
    simp_rw [hrew]
    rw [show μ_X = Measure.pi fun _ : Fin n ↦ categoricalMeasure θ from sampleMeasure_def _ _,
      pi_avg_sub_mean_sq_integral (categoricalMeasure θ) ind hn]
    exact div_le_div_of_nonneg_right hvar_le hn_pos.le
  have hcs : (∫ X, |empiricalFreq X x - (θ.weights x : ℝ)| ∂μ_X) ^ 2 ≤
      ∫ X, (empiricalFreq X x - (θ.weights x : ℝ)) ^ 2 ∂μ_X := by
    have hv := variance_nonneg (fun X ↦ |empiricalFreq X x - (θ.weights x : ℝ)|) μ_X
    rw [variance_eq_sub MemLp.of_discrete] at hv
    simpa [Pi.pow_apply, sq_abs] using sub_nonneg.mp hv
  exact (Real.le_sqrt_of_sq_le (hcs.trans hsq)).trans_eq
    (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one])

/-- When the perturbation matrix `perturbMatrix M` is not injective, every estimator sequence has
$\liminf_{n \to \infty} \sqrt{n}\,\mathcal{L}_1^{\mathrm{freq}}(\mathrm{est}_n) = \infty$. -/
theorem liminf_worstFreqL1Loss_eq_top_of_not_injective {d m : ℕ} (hd : 2 ≤ d)
    {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (hInj : ¬ Function.Injective (perturbMatrix M).mulVec)
    (est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ) :
    (Filter.atTop.liminf fun n : ℕ ↦
      ENNReal.ofReal (√(n : ℝ) * worstFreqL1Loss hM (est n))) = ⊤ := by
  obtain ⟨v, hv_ne, hv_ker⟩ : ∃ v : Fin d → ℝ, v ≠ 0 ∧ perturbMatrix M *ᵥ v = 0 := by
    by_contra h; push Not at h
    exact hInj fun v₁ v₂ hv ↦ sub_eq_zero.mp <| by_contra fun hne ↦
      h (v₁ - v₂) hne (by rw [Matrix.mulVec_sub, hv, sub_self])
  have hsum_v : ∑ x : Fin d, v x = 0 := by
    rw [show ∑ x, v x = ∑ o, (perturbMatrix M *ᵥ v) o by
      simp_rw [Matrix.mulVec_apply_eq_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [← Finset.sum_mul, sum_perturbMatrix_col hM x, one_mul]]
    simp [hv_ker]
  let Mv := ∑ x : Fin d, |v x|
  have hd_pos : (0 : ℝ) < d := by positivity
  have hMv_pos : 0 < Mv := let ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv_ne
    (abs_pos.mpr hx₀).trans_le (Finset.single_le_sum (fun x _ ↦ abs_nonneg (v x))
      (Finset.mem_univ x₀))
  let θu := uniformSimplex (by omega : 1 ≤ d)
  let α : ℝ := 1 / (2 * (d : ℝ) * Mv)
  have hα_pos : 0 < α := by positivity
  have hnn {s : ℝ} (hs : |s| = α) (y : Fin d) : 0 ≤ (θu.weights y : ℝ) + s * v y := by
    rw [uniformSimplex_weights]
    have hsv : |s * v y| ≤ 1 / (2 * (d : ℝ)) := by
      rw [abs_mul, hs, show α = 1 / (2 * (d : ℝ) * Mv) from rfl, one_div_mul_eq_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Finset.single_le_sum (fun x _ ↦ abs_nonneg (v x)) (Finset.mem_univ y)]
    linarith [(abs_le.mp hsv).1, one_div_le_one_div_of_le hd_pos (by linarith : (d : ℝ) ≤ 2 * d)]
  have hnn_pos := hnn (abs_of_pos hα_pos)
  have hnn_neg := hnn (by rw [abs_neg, abs_of_pos hα_pos])
  let θ₁ := simplexPerturb θu v α
  let θ₂ := simplexPerturb θu v (-α)
  have hpush (s : ℝ) (hs : ∀ y, 0 ≤ (θu.weights y : ℝ) + s * v y) :
      pushSimplex hM (simplexPerturb θu v s) = pushSimplex hM θu := by
    ext o; simp only [pushSimplex_weights_eq_mulVec]
    rw [show (fun y ↦ ((simplexPerturb θu v s).weights y : ℝ)) = (fun y ↦ (θu.weights y : ℝ)) +
        s • v from funext fun y ↦ simplexPerturb_weights_of_nonneg hs hsum_v y,
      Matrix.mulVec_add, Matrix.mulVec_smul, hv_ker, smul_zero, add_zero]
  have hsep : 1 / (d : ℝ) = ∑ x : Fin d, |(θ₁.weights x : ℝ) - (θ₂.weights x : ℝ)| := by
    simp_rw [fun x : Fin d ↦ show |(θ₁.weights x : ℝ) - (θ₂.weights x : ℝ)| = 2 * α * |v x| by
      rw [simplexPerturb_weights_of_nonneg hnn_pos hsum_v x,
        simplexPerturb_weights_of_nonneg hnn_neg hsum_v x,
        show (θu.weights x : ℝ) + α * v x - ((θu.weights x : ℝ) + (-α) * v x) =
          (2 * α) * v x by ring,
        abs_mul, abs_of_pos (by positivity)], ← Finset.mul_sum]
    change _ = 2 * (1 / (2 * (d : ℝ) * Mv)) * Mv; field_simp [hd_pos.ne', hMv_pos.ne']
  have hdist_le {n : ℕ} (hn : 1 ≤ n) (θ : StdSimplex NNReal (Fin d)) :
      distL1Loss hM (est n) θ ≤ worstFreqL1Loss hM (est n) + (d : ℝ) / √(n : ℝ) := by
    have hle (X : Fin n → Fin d) : freqL1Loss hM (est n) X ≤ worstFreqL1Loss hM (est n) := by
      rw [worstFreqL1Loss_def]
      exact le_csSup (bddAbove_range_freqL1Loss hM (est n)) ⟨X, rfl⟩
    have h1 : ∫ X, freqL1Loss hM (est n) X ∂sampleMeasure (categoricalMeasure θ) n ≤
        worstFreqL1Loss hM (est n) :=
      (integral_mono Integrable.of_finite (integrable_const _) hle).trans_eq (by simp)
    have h2 : ∑ x : Fin d, ∫ X, |empiricalFreq X x - (θ.weights x : ℝ)|
        ∂sampleMeasure (categoricalMeasure θ) n ≤ (d : ℝ) / √(n : ℝ) :=
      (Finset.sum_le_sum fun x _ ↦ integral_abs_empiricalFreq_sub_le θ hn x).trans_eq (by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div])
    linarith [avg_empiricalFreq_dist_le hM hn (est n) θ]
  have hev : ∀ᶠ n : ℕ in atTop, 1 / (4 * (d : ℝ)) ≤ worstFreqL1Loss hM (est n) := by
    filter_upwards [eventually_ge_atTop 1, (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 * (d : ℝ) ^ 2)] with n hn hsq
    change 4 * (d : ℝ) ^ 2 ≤ √(n : ℝ) at hsq
    have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hsum_loss : 1 / (d : ℝ) ≤ distL1Loss hM (est n) θ₁ + distL1Loss hM (est n) θ₂ := by
      rw [distL1Loss_def, distL1Loss_def, distResponseMeasure_def, distResponseMeasure_def,
        hpush α hnn_pos, hpush (-α) hnn_neg, ← distResponseMeasure_def,
        ← integral_add Integrable.of_finite Integrable.of_finite,
        show 1 / (d : ℝ) = ∫ _ : Fin n → Fin m, ∑ x : Fin d, |(θ₁.weights x : ℝ) -
          (θ₂.weights x : ℝ)| ∂distResponseMeasure hM θu n by
          rw [← hsep, integral_const, probReal_univ, smul_eq_mul, one_mul]]
      refine integral_mono (integrable_const _) Integrable.of_finite fun O ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have := abs_sub_le (θ₁.weights x : ℝ) (est n O x) (θ₂.weights x : ℝ)
      rw [abs_sub_comm _ (est n O x)] at this
      linarith
    have hrem_le : 2 * ((d : ℝ) / √(n : ℝ)) ≤ 1 / (2 * (d : ℝ)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hsn_pos (by positivity)]; nlinarith
    have : 1 / (d : ℝ) - 1 / (2 * (d : ℝ)) = 2 * (1 / (4 * (d : ℝ))) := by
      field_simp [hd_pos.ne']; ring
    linarith [hdist_le hn θ₁, hdist_le hn θ₂]
  refine top_le_iff.mp <| (ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun M₀ ↦ by
    filter_upwards [((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (by positivity : 0 < 1 / (4 * (d : ℝ)))).eventually_gt_atTop (M₀ : ℝ)] with n hn
    exact ENNReal.coe_lt_ofReal.mpr hn).liminf_eq.symm.trans_le <| Filter.liminf_le_liminf <|
      hev.mono fun n hn ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _))

end NonInjectiveFrequencyBranch

section SpectralReparamMatrix

/-- Perturbed Fisher matrix at the uniform prior:
$\mathscr{I}_U(P, \frac{1}{d}\mathbf{1}) - J_d + \frac{1}{d^2\delta^2} J_d$. -/
noncomputable def freqPerturbedFisher {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) (δ : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) - allOnesMat d d +
    (1 / ((d : ℝ) ^ 2 * δ ^ 2)) • allOnesMat d d

/-- Unfolding formula for `freqPerturbedFisher`. -/
lemma freqPerturbedFisher_def {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) (δ : ℝ) :
    freqPerturbedFisher P δ =
      fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) - allOnesMat d d +
        (1 / ((d : ℝ) ^ 2 * δ ^ 2)) • allOnesMat d d := by rfl

/-- Spectral reparameterization matrix $B = I_d - \frac{1}{d}\mathscr{I}_U(P, \frac{1}{d}\mathbf{1})
+ \frac{1}{d} J_d$. -/
noncomputable def freqReparamMat {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ) - (1 / (d : ℝ)) • fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) +
    (1 / (d : ℝ)) • allOnesMat d d

/-- Unfolding formula for `freqReparamMat`. -/
lemma freqReparamMat_def {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) :
    freqReparamMat P = (1 : Matrix (Fin d) (Fin d) ℝ) -
      (1 / (d : ℝ)) • fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) +
        (1 / (d : ℝ)) • allOnesMat d d := by rfl

/-- Reparameterized Fisher information matrix $B^{-1} \mathscr{I}_{\delta} B^{-1}$. -/
noncomputable def freqReparamFisher {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) (δ : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (freqReparamMat P)⁻¹ * freqPerturbedFisher P δ * (freqReparamMat P)⁻¹

/-- Unfolding formula for `freqReparamFisher`. -/
lemma freqReparamFisher_def {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) (δ : ℝ) :
    freqReparamFisher P δ =
      (freqReparamMat P)⁻¹ * freqPerturbedFisher P δ * (freqReparamMat P)⁻¹ := by rfl

private lemma fisherUnconstrained_uniform_isSymm {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) :
    (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))).IsSymm := by
  rw [fisherUnconstrained_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, invDiag_def, Matrix.diagonal_transpose, Matrix.mul_assoc]

private lemma mul_allOnesMat_of_mulVec {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hB : B *ᵥ allOnesVec d = c • allOnesVec d) : B * allOnesMat d d = c • allOnesMat d d := by
  ext x y; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, allOnesVec_apply, allOnesMat_apply]
    using congr_fun hB x

private lemma allOnesMat_mul_of_symm_mulVec {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hBs : B.IsSymm) (hB : B *ᵥ allOnesVec d = c • allOnesVec d) :
    allOnesMat d d * B = c • allOnesMat d d := Matrix.transpose_injective <| by
  rw [Matrix.transpose_mul, hBs.eq, Matrix.transpose_smul,
    show (allOnesMat d d)ᵀ = allOnesMat d d by ext i j; simp [allOnesMat_apply]]
  exact mul_allOnesMat_of_mulVec hB

private lemma fisherUnconstrained_uniform_facts {d m' : ℕ} (hd : 2 ≤ d)
    {P : Matrix (Fin m') (Fin d) ℝ} (hP : IsDiscreteMarkovKernel (kernelOfMatrix P))
    (hInj : Function.Injective P.mulVec) :
    let A := fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))
    A.PosDef ∧ A *ᵥ allOnesVec d = (d : ℝ) • allOnesVec d ∧
      A⁻¹ *ᵥ allOnesVec d = (1 / (d : ℝ)) • allOnesVec d := by
  intro A
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hpos : ∀ _ : Fin d, (0 : ℝ) < 1 / (d : ℝ) := fun _ ↦ by positivity
  have hInj' : Function.Injective (perturbMatrix (kernelOfMatrix P)).mulVec := by
    simpa [perturbMatrix_kernelOfMatrix] using hInj
  have hvec : ((1 / (d : ℝ)) • allOnesVec d) = (fun _ : Fin d ↦ 1 / (d : ℝ)) :=
    funext fun _ ↦ by simp [allOnesVec_apply]
  refine ⟨?_, ?_, ?_⟩
  · have h := fisherUnconstrained_posDef hP hInj' hpos
    rwa [perturbMatrix_kernelOfMatrix] at h
  · have hm := fisherUnconstrained_mulVec_theta hP (θ := fun _ : Fin d ↦ 1 / (d : ℝ)) hpos
    rw [perturbMatrix_kernelOfMatrix] at hm
    have hm1 : A *ᵥ ((1 / (d : ℝ)) • allOnesVec d) = allOnesVec d := by rw [hvec]; exact hm
    rw [Matrix.mulVec_smul] at hm1
    have hm' := congrArg ((d : ℝ) • ·) hm1
    rwa [smul_smul, mul_one_div_cancel hd_pos.ne', one_smul] at hm'
  · have hm := fisherUnconstrained_inv_mulVec_allOnes hP hInj'
      (θ := fun _ : Fin d ↦ 1 / (d : ℝ)) hpos
    rw [perturbMatrix_kernelOfMatrix] at hm; exact hm.trans hvec.symm

/-- `freqReparamMat P` is symmetric. -/
lemma freqReparamMat_isSymm {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) :
    (freqReparamMat P).IsSymm := by
  have hA : (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))).IsSymm :=
    fisherUnconstrained_uniform_isSymm P
  have hJ : (allOnesMat d d).IsSymm := by ext i j; simp [allOnesMat_apply]
  exact ((Matrix.isSymm_one.sub (hA.smul _)).add (hJ.smul _))

/-- `(freqReparamMat P)⁻¹` is symmetric. -/
lemma freqReparamMat_inv_isSymm {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) :
    (freqReparamMat P)⁻¹.IsSymm :=
  (freqReparamMat_isSymm P).inv

/-- `freqReparamMat P` fixes the all-ones vector. -/
lemma freqReparamMat_mulVec_allOnes {d m' : ℕ} {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) :
    freqReparamMat P *ᵥ allOnesVec d = allOnesVec d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · ext x; exact Fin.elim0 x
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hpos : ∀ _ : Fin d, (0 : ℝ) < 1 / (d : ℝ) := fun _ ↦ by positivity
    have hvec : ((1 / (d : ℝ)) • allOnesVec d) = (fun _ : Fin d ↦ 1 / (d : ℝ)) :=
      funext fun _ ↦ by simp [allOnesVec_apply]
    have hA1 : fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) *ᵥ allOnesVec d =
        (d : ℝ) • allOnesVec d := by
      have hm := fisherUnconstrained_mulVec_theta hP (θ := fun _ : Fin d ↦ 1 / (d : ℝ)) hpos
      rw [perturbMatrix_kernelOfMatrix] at hm
      have hm1 : fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) *ᵥ
          ((1 / (d : ℝ)) • allOnesVec d) = allOnesVec d := by rw [hvec]; exact hm
      rw [Matrix.mulVec_smul] at hm1
      have hm' := congrArg ((d : ℝ) • ·) hm1
      rwa [smul_smul, mul_one_div_cancel hd_pos.ne', one_smul] at hm'
    have hJ1 : allOnesMat d d *ᵥ allOnesVec d = (d : ℝ) • allOnesVec d := by
      ext x; simp [Matrix.mulVec, dotProduct, allOnesMat_apply, allOnesVec_apply]
    rw [freqReparamMat_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, hA1, hJ1, smul_smul,
      one_div_mul_cancel hd_pos.ne', one_smul, sub_self, zero_add]

private lemma avgRowVec_le_exp_mul {d m' : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    {P : Matrix (Fin m') (Fin d) ℝ} (hP_ldp : IsLDPMechanism (kernelOfMatrix P) ε)
    (o : Fin m') (x : Fin d) : avgRowVec P o ≤ Real.exp ε * P o x := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hldp := (isLDPMechanism_iff.mp hP_ldp).2
  rw [avgRowVec_apply, div_le_iff₀ hd_pos]
  calc ∑ z : Fin d, P o z ≤ ∑ _z : Fin d, Real.exp ε * P o x :=
        Finset.sum_le_sum fun z _ ↦ by simpa [kernelOfMatrix_apply] using hldp z x o
    _ = (Real.exp ε * P o x) * d := by simp [mul_comm]

private lemma fisherUnconstrained_uniform_entry_ge_exp_neg {d m' : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    {P : Matrix (Fin m') (Fin d) ℝ} (hP_ldp : IsLDPMechanism (kernelOfMatrix P) ε)
    (x y : Fin d) : Real.exp (-ε) ≤ fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) x y := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hP := (isLDPMechanism_iff.mp hP_ldp).1
  have hcol_y : ∑ o : Fin m', P o y = 1 := by simpa [kernelOfMatrix_apply] using hP.sum_eq_one y
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hterm (o : Fin m') :
      Real.exp (-ε) * P o y ≤ P o x * (avgRowVec P o)⁻¹ * P o y := by
    have hPy : 0 ≤ P o y := by simpa [kernelOfMatrix_apply] using hP.nonneg y o
    by_cases ho : avgRowVec P o = 0
    · rw [avgRowVec_apply, div_eq_zero_iff] at ho
      have hPy0 : P o y = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ by
        simpa [kernelOfMatrix_apply] using hP.nonneg z o).mp
        (ho.resolve_right hd_pos.ne') y (Finset.mem_univ y)
      simp [hPy0]
    · have ho_nn : 0 ≤ avgRowVec P o := by
        rw [avgRowVec_apply]
        exact div_nonneg (Finset.sum_nonneg fun z _ ↦ by
          simpa [kernelOfMatrix_apply] using hP.nonneg z o) hd_pos.le
      have ho_pos : 0 < avgRowVec P o := lt_of_le_of_ne ho_nn (Ne.symm ho)
      have havg := avgRowVec_le_exp_mul hd hP_ldp o x
      have hle : Real.exp (-ε) ≤ P o x * (avgRowVec P o)⁻¹ := by
        rw [Real.exp_neg, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hexp_pos ho_pos]; linarith
      exact mul_le_mul_of_nonneg_right hle hPy
  rw [fisherUnconstrained_uniform_eq, Matrix.mul_apply]
  calc Real.exp (-ε) = ∑ o : Fin m', Real.exp (-ε) * P o y := by
        rw [← Finset.mul_sum, hcol_y, mul_one]
    _ ≤ ∑ o : Fin m', P o x * (avgRowVec P o)⁻¹ * P o y := Finset.sum_le_sum fun o _ ↦ hterm o
    _ = ∑ o : Fin m', (Pᵀ * invDiag (avgRowVec P)) x o * P o y := by
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_eq_single o (fun j _ hj ↦ by simp [invDiag_apply, hj])
          (fun hm ↦ absurd (Finset.mem_univ o) hm)]
        simp [invDiag_apply, Matrix.transpose_apply]

/-- Under $\varepsilon$-pure LDP and column injectivity ($d \ge 2, \varepsilon > 0$),
`freqReparamMat P` is positive definite. -/
lemma freqReparamMat_posDef {d m' : ℕ} (hd : 2 ≤ d) {ε : ℝ} (_ : 0 < ε)
    {P : Matrix (Fin m') (Fin d) ℝ} (hP_ldp : IsLDPMechanism (kernelOfMatrix P) ε)
    (hInj : Function.Injective P.mulVec) : (freqReparamMat P).PosDef := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hP := (isLDPMechanism_iff.mp hP_ldp).1
  let A := fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))
  let J := allOnesMat d d
  obtain ⟨_, hA1, _⟩ := fisherUnconstrained_uniform_facts hd hP hInj
  have hAs := fisherUnconstrained_uniform_isSymm P
  have hB1 : freqReparamMat P *ᵥ allOnesVec d = allOnesVec d := freqReparamMat_mulVec_allOnes hP
  have hBs : (freqReparamMat P).IsSymm := freqReparamMat_isSymm P
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hBs) fun v hv ↦ ?_
  let s_sum := ∑ x : Fin d, v x
  let m0 := (d : ℝ)⁻¹ * s_sum
  let vT := v - m0 • allOnesVec d
  have hvT_sum : ∑ x : Fin d, vT x = 0 := by
    simp only [vT, Pi.sub_apply, Pi.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, m0]
    field_simp [hd_pos.ne']; ring
  have hJ_mul (w : Fin d → ℝ) : J *ᵥ w = (∑ x : Fin d, w x) • allOnesVec d := by
    ext x; simp [J, Matrix.mulVec, dotProduct, allOnesMat_apply, allOnesVec_apply]
  have hvT_quad : Real.exp (-ε) * (vT ⬝ᵥ vT) ≤
      vT ⬝ᵥ ((1 - (1 / (d : ℝ)) • A) *ᵥ vT) := by
    have hA_row (x : Fin d) : ∑ y : Fin d, A x y = d := by
      simpa [A, Matrix.mulVec, dotProduct, allOnesVec_apply] using congr_fun hA1 x
    have hA_col (y : Fin d) : ∑ x : Fin d, A x y = d := by
      have hsym (x : Fin d) : A x y = A y x := by
        simpa [A, Matrix.transpose_apply] using congr_fun (congr_fun hAs.eq y) x
      simp_rw [hsym]; exact hA_row y
    have hid_A : ∑ x : Fin d, ∑ y : Fin d, A x y * (vT x - vT y) ^ 2 =
        2 * ((d : ℝ) * (vT ⬝ᵥ vT) - vT ⬝ᵥ (A *ᵥ vT)) := by
      have hrow_sum : ∑ x : Fin d, ∑ y : Fin d, vT x ^ 2 * A x y = (d : ℝ) * (vT ⬝ᵥ vT) := by
        simp_rw [← Finset.mul_sum, hA_row, ← Finset.sum_mul, dotProduct, sq]; ring
      have hcol_sum : ∑ x : Fin d, ∑ y : Fin d, vT y ^ 2 * A x y = (d : ℝ) * (vT ⬝ᵥ vT) := by
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hA_col, ← Finset.sum_mul, dotProduct, sq]
        ring
      have hcross : ∑ x : Fin d, ∑ y : Fin d, 2 * (vT x * (A x y * vT y)) =
          2 * (vT ⬝ᵥ (A *ᵥ vT)) := by
        simp_rw [← Finset.mul_sum]; rfl
      calc ∑ x : Fin d, ∑ y : Fin d, A x y * (vT x - vT y) ^ 2
          = ∑ x : Fin d, ∑ y : Fin d,
              (vT x ^ 2 * A x y + vT y ^ 2 * A x y - 2 * (vT x * (A x y * vT y))) := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
        _ = (∑ x : Fin d, ∑ y : Fin d, vT x ^ 2 * A x y) +
              (∑ x : Fin d, ∑ y : Fin d, vT y ^ 2 * A x y) -
              ∑ x : Fin d, ∑ y : Fin d, 2 * (vT x * (A x y * vT y)) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = 2 * ((d : ℝ) * (vT ⬝ᵥ vT) - vT ⬝ᵥ (A *ᵥ vT)) := by
            rw [hrow_sum, hcol_sum, hcross]; ring
    have hid_1 : ∑ x : Fin d, ∑ y : Fin d, (vT x - vT y) ^ 2 = 2 * (d : ℝ) * (vT ⬝ᵥ vT) := by
      have hs1 : ∑ x : Fin d, ∑ _y : Fin d, vT x ^ 2 = (d : ℝ) * (vT ⬝ᵥ vT) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, dotProduct,
          sq]
      have hs2 : ∑ _x : Fin d, ∑ y : Fin d, vT y ^ 2 = (d : ℝ) * (vT ⬝ᵥ vT) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, dotProduct, sq]
      have hs3 : ∑ x : Fin d, ∑ y : Fin d, 2 * (vT x * vT y) = 0 := by
        simp_rw [← Finset.mul_sum, hvT_sum, mul_zero, Finset.sum_const_zero, mul_zero]
      calc ∑ x : Fin d, ∑ y : Fin d, (vT x - vT y) ^ 2
          = ∑ x : Fin d, ∑ y : Fin d, (vT x ^ 2 + vT y ^ 2 - 2 * (vT x * vT y)) := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
        _ = (∑ x : Fin d, ∑ _y : Fin d, vT x ^ 2) + (∑ _x : Fin d, ∑ y : Fin d, vT y ^ 2) -
              ∑ x : Fin d, ∑ y : Fin d, 2 * (vT x * vT y) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = 2 * (d : ℝ) * (vT ⬝ᵥ vT) := by rw [hs1, hs2, hs3]; ring
    have hle : Real.exp (-ε) * (2 * (d : ℝ) * (vT ⬝ᵥ vT)) ≤
        2 * ((d : ℝ) * (vT ⬝ᵥ vT) - vT ⬝ᵥ (A *ᵥ vT)) := by
      rw [← hid_1, ← hid_A, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right
        (fisherUnconstrained_uniform_entry_ge_exp_neg (by omega) hP_ldp x y) (sq_nonneg _)
    have hmul : vT ⬝ᵥ ((1 - (1 / (d : ℝ)) • A) *ᵥ vT) =
        vT ⬝ᵥ vT - (1 / (d : ℝ)) * (vT ⬝ᵥ (A *ᵥ vT)) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
    rw [hmul]; field_simp [hd_pos.ne'] at hle ⊢; linarith
  have hv_eq : v ⬝ᵥ (freqReparamMat P *ᵥ v) =
      vT ⬝ᵥ ((1 - (1 / (d : ℝ)) • A) *ᵥ vT) + (d : ℝ) * m0 ^ 2 := by
    have hvT_B : freqReparamMat P *ᵥ vT = (1 - (1 / (d : ℝ)) • A) *ᵥ vT := by
      rw [freqReparamMat_def, Matrix.add_mulVec, Matrix.smul_mulVec, hJ_mul vT, hvT_sum, zero_smul,
        smul_zero, add_zero]
    have hB_orth : allOnesVec d ⬝ᵥ (freqReparamMat P *ᵥ vT) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBs.eq, hB1]
      simpa [dotProduct, allOnesVec_apply] using hvT_sum
    have hvT_one : vT ⬝ᵥ allOnesVec d = 0 := by
      simpa [dotProduct, allOnesVec_apply] using hvT_sum
    have h11 : allOnesVec d ⬝ᵥ allOnesVec d = (d : ℝ) := by simp [dotProduct, allOnesVec_apply]
    conv_lhs => rw [show v = vT + m0 • allOnesVec d by ext x; simp [vT]]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hB1, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hB_orth, hvT_one, h11,
      hvT_B]
    simp only [smul_eq_mul]; ring
  rw [star_trivial, hv_eq]
  by_cases hvT0 : vT = 0
  · have hm0 : m0 ≠ 0 := fun h0 ↦ hv <| by ext x; simpa [vT, h0] using congr_fun hvT0 x
    rw [hvT0, Matrix.mulVec_zero, dotProduct_zero, zero_add]
    exact mul_pos hd_pos (sq_pos_of_ne_zero hm0)
  · have hdot_pos : 0 < vT ⬝ᵥ vT := by
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hvT0
      exact Finset.sum_pos' (fun x _ ↦ mul_self_nonneg _)
        ⟨x₀, Finset.mem_univ x₀, mul_self_pos.mpr hx₀⟩
    exact add_pos_of_pos_of_nonneg
      ((mul_pos (Real.exp_pos _) hdot_pos).trans_le hvT_quad) (by positivity)

/-- `(freqReparamMat P)⁻¹` fixes the all-ones vector. -/
lemma freqReparamMat_inv_mulVec_allOnes {d m' : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {P : Matrix (Fin m') (Fin d) ℝ} (hP_ldp : IsLDPMechanism (kernelOfMatrix P) ε)
    (hInj : Function.Injective P.mulVec) :
    (freqReparamMat P)⁻¹ *ᵥ allOnesVec d = allOnesVec d := by
  let _ := (freqReparamMat_posDef hd hε hP_ldp hInj).isUnit.invertible
  exact Matrix.inv_mulVec_eq_vec
    (freqReparamMat_mulVec_allOnes (isLDPMechanism_iff.mp hP_ldp).1).symm

/-- `freqPerturbedFisher P δ` is positive definite when $d \ge 2$, $\delta > 0$, and $P$ is
column-injective. -/
lemma freqPerturbedFisher_posDef {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (hInj : Function.Injective P.mulVec)
    {δ : ℝ} (hδ : 0 < δ) : (freqPerturbedFisher P δ).PosDef := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let A := fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))
  let J := allOnesMat d d
  obtain ⟨hA_pd, hA1, _⟩ := fisherUnconstrained_uniform_facts hd hP hInj
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA_pd.1
  have hJ_symm : J.IsSymm := by ext i j; simp [J, allOnesMat_apply]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr <| (hA_symm.sub hJ_symm).add (hJ_symm.smul _)) fun v hv ↦ ?_
  let s_sum := ∑ x : Fin d, v x
  let m0 := (d : ℝ)⁻¹ * s_sum
  let vT := v - m0 • allOnesVec d
  have hvT_sum : ∑ x : Fin d, vT x = 0 := by
    simp only [vT, Pi.sub_apply, Pi.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, m0]
    field_simp [hd_pos.ne']; ring
  have hJ_mul (w : Fin d → ℝ) : J *ᵥ w = (∑ x : Fin d, w x) • allOnesVec d := by
    ext x; simp [J, Matrix.mulVec, dotProduct, allOnesMat_apply, allOnesVec_apply]
  have hAJ_one : (A - J) *ᵥ allOnesVec d = 0 := by
    rw [Matrix.sub_mulVec, hA1, hJ_mul]; simp [allOnesVec_apply]
  have hv_AJ : v ⬝ᵥ ((A - J) *ᵥ v) = vT ⬝ᵥ (A *ᵥ vT) := by
    have hAJ_orth : allOnesVec d ⬝ᵥ ((A - J) *ᵥ vT) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (hA_symm.sub hJ_symm).eq, hAJ_one,
        zero_dotProduct]
    conv_lhs => rw [show v = vT + m0 • allOnesVec d by ext x; simp [vT]]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAJ_one, smul_zero, add_zero, add_dotProduct,
      smul_dotProduct, hAJ_orth, smul_zero, add_zero, Matrix.sub_mulVec, dotProduct_sub, hJ_mul vT,
      hvT_sum, zero_smul, dotProduct_zero, sub_zero]
  have hv_J : v ⬝ᵥ (((1 / ((d : ℝ) ^ 2 * δ ^ 2)) • J) *ᵥ v) =
      (1 / ((d : ℝ) ^ 2 * δ ^ 2)) * s_sum ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, hJ_mul v, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      show v ⬝ᵥ allOnesVec d = s_sum by simp [dotProduct, allOnesVec_apply, s_sum]]; ring
  rw [freqPerturbedFisher_def, Matrix.add_mulVec, dotProduct_add, star_trivial, hv_AJ, hv_J]
  by_cases hvT0 : vT = 0
  · have hm0 : m0 ≠ 0 := fun h0 ↦ hv <| by ext x; simpa [vT, h0] using congr_fun hvT0 x
    rw [hvT0, zero_dotProduct, zero_add]
    exact mul_pos (by positivity) (sq_pos_of_ne_zero fun h0 ↦ hm0 (by simp [m0, h0]))
  · exact add_pos_of_pos_of_nonneg (hA_pd.dotProduct_mulVec_pos hvT0) (by positivity)

private lemma freqPerturbedFisher_inv {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (hInj : Function.Injective P.mulVec)
    {δ : ℝ} (hδ : 0 < δ) :
    (freqPerturbedFisher P δ)⁻¹ =
      fisherConstrainedInv P (fun _ ↦ 1 / (d : ℝ)) + δ ^ 2 • allOnesMat d d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let A := fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))
  let J := allOnesMat d d
  obtain ⟨hA_pd, hA1, hAinv1⟩ := fisherUnconstrained_uniform_facts hd hP hInj
  let _ := hA_pd.isUnit.invertible
  let a : ℝ := -1 + 1 / ((d : ℝ) ^ 2 * δ ^ 2)
  let b : ℝ := δ ^ 2 - 1 / (d : ℝ) ^ 2
  have hLHS : freqPerturbedFisher P δ = A + a • J := by
    ext x y; simp [freqPerturbedFisher_def, A, J, a]; ring
  have hRHS : fisherConstrainedInv P (fun _ ↦ 1 / (d : ℝ)) + δ ^ 2 • J = A⁻¹ + b • J := by
    rw [fisherConstrainedInv_def, show Matrix.vecMulVec (fun _ : Fin d ↦ 1 / (d : ℝ))
      (fun _ ↦ 1 / (d : ℝ)) = (1 / (d : ℝ) ^ 2) • J by
        ext x y; simp [Matrix.vecMulVec_apply, J, allOnesMat_apply]; ring]
    ext x y; simp [A, J, b]; ring
  have hJAinv : J * A⁻¹ = (1 / (d : ℝ)) • J :=
    allOnesMat_mul_of_symm_mulVec (Matrix.isHermitian_iff_isSymm.mp hA_pd.1).inv hAinv1
  have hJJ : J * J = (d : ℝ) • J := by ext x y; simp [J, Matrix.mul_apply, allOnesMat_apply]
  have hcoeff : b * (d : ℝ) + a * (1 / (d : ℝ)) + a * (b * (d : ℝ)) = 0 := by
    dsimp only [a, b]; field_simp [hd_pos.ne', hδ.ne']; ring
  rw [hRHS]; refine Matrix.inv_eq_right_inv ?_
  rw [hLHS, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_inv_of_invertible, mul_allOnesMat_of_mulVec hA1,
    hJAinv, hJJ]; dsimp only [J]; simp_rw [smul_smul]
  rw [add_assoc, ← add_smul, ← add_smul, ← add_assoc, hcoeff, zero_smul, add_zero]

private lemma fisher_diag_ub_lt {d m' : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    {P : Matrix (Fin m') (Fin d) ℝ} (hP_ldp : IsLDPMechanism (kernelOfMatrix P) ε)
    (x : Fin d) :
    fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) x x - 1 < (d : ℝ) - 1 := by
  let w := Real.exp ε
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hw_pos : 0 < w := Real.exp_pos ε
  have hden_pos : 0 < w + (d : ℝ) - 1 := by linarith
  obtain ⟨hP, hldp⟩ := isLDPMechanism_iff.mp hP_ldp
  have hP_col : ∑ o : Fin m', P o x = 1 := by simpa [kernelOfMatrix_apply] using hP.sum_eq_one x
  have hdiag : fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) x x =
      ∑ o : Fin m', (P o x) ^ 2 * (avgRowVec P o)⁻¹ := by
    rw [fisherUnconstrained_uniform_eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply, invDiag_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hterm (o : Fin m') :
      (P o x) ^ 2 * (avgRowVec P o)⁻¹ ≤ P o x * ((d : ℝ) * w / (w + (d : ℝ) - 1)) := by
    by_cases h0 : P o x = 0
    · simp [h0]
    · have hpos : 0 < P o x := lt_of_le_of_ne (by simpa using hP.nonneg x o) (Ne.symm h0)
      have hsum_ge : P o x * (w + (d : ℝ) - 1) ≤ w * ∑ y : Fin d, P o y := by
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
        have her : ((d : ℝ) - 1) * P o x ≤ ∑ y ∈ Finset.univ.erase x, w * P o y := calc
          ((d : ℝ) - 1) * P o x = ∑ _y ∈ Finset.univ.erase x, P o x := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ x), Nat.cast_sub (by omega : 1 ≤ d)]
          _ ≤ ∑ y ∈ Finset.univ.erase x, w * P o y :=
              Finset.sum_le_sum fun y _ ↦ by simpa [kernelOfMatrix_apply] using hldp x y o
        linarith
      rw [avgRowVec_apply, inv_div, ← mul_div_assoc, ← mul_div_assoc,
        div_le_div_iff₀ (by nlinarith : 0 < ∑ y : Fin d, P o y) hden_pos]
      nlinarith [mul_le_mul_of_nonneg_left hsum_ge (mul_nonneg hpos.le hd_pos.le)]
  have hle : fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) x x ≤
      (d : ℝ) * w / (w + (d : ℝ) - 1) := by
    rw [hdiag]
    exact (Finset.sum_le_sum fun o _ ↦ hterm o).trans_eq (by rw [← Finset.sum_mul, hP_col, one_mul])
  have hub : (d : ℝ) * w / (w + (d : ℝ) - 1) - 1 = ((d : ℝ) - 1) * (w - 1) / (w + (d : ℝ) - 1) :=
    by field_simp [hden_pos.ne']; ring
  linarith [(div_lt_iff₀ hden_pos).mpr (mul_lt_mul_of_pos_left
    (by linarith : w - 1 < w + (d : ℝ) - 1) (by linarith : (0 : ℝ) < (d : ℝ) - 1))]

/-- Positive definiteness, exact matrix inverse formula, and diagonal shift identity for
`freqReparamFisher`. -/
theorem freqReparamFisher_posDef_and_inv {d m' : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {P : Matrix (Fin m') (Fin d) ℝ} (hP_ldp : IsLDPMechanism (kernelOfMatrix P) ε)
    (hInj : Function.Injective P.mulVec) {δ : ℝ} (hδ : 0 < δ) :
    let A := fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))
    (freqReparamFisher P δ).PosDef ∧
      (freqReparamFisher P δ)⁻¹ = A⁻¹ - (2 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (1 / (d : ℝ) ^ 2) • A + δ ^ 2 • allOnesMat d d ∧
      ∀ x : Fin d, 0 < 1 / (d : ℝ) - A x x / (d : ℝ) ^ 2 ∧
        (freqReparamFisher P δ)⁻¹ x x + (1 / (d : ℝ) - A x x / (d : ℝ) ^ 2) =
          A⁻¹ x x - 1 / (d : ℝ) + δ ^ 2 := by
  intro A
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hP := (isLDPMechanism_iff.mp hP_ldp).1
  obtain ⟨hA_pd, _, hAinv1⟩ := fisherUnconstrained_uniform_facts hd hP hInj
  have hB_pd := freqReparamMat_posDef hd hε hP_ldp hInj
  have hI₀_pd := freqPerturbedFisher_posDef hd hP hInj hδ
  let B := freqReparamMat P
  let J := allOnesMat d d
  let _ := hA_pd.isUnit.invertible
  let _ := hB_pd.isUnit.invertible
  let _ := hI₀_pd.isUnit.invertible
  have hB_inv_symm : (B⁻¹).IsSymm := freqReparamMat_inv_isSymm P
  have hPD : (freqReparamFisher P δ).PosDef := by
    have hinj : Function.Injective fun v : Fin d → ℝ ↦ v ᵥ* B⁻¹ := fun v₁ v₂ hv ↦ by
      have h := congrArg (· ᵥ* B) hv
      simpa [Matrix.vecMul_vecMul, Matrix.inv_mul_of_invertible] using h
    have hmul := hI₀_pd.mul_mul_conjTranspose_same hinj
    simpa [freqReparamFisher_def, B, Matrix.conjTranspose_eq_transpose_of_trivial, hB_inv_symm.eq]
      using hmul
  have hinv : (freqReparamFisher P δ)⁻¹ =
      A⁻¹ - (2 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (1 / (d : ℝ) ^ 2) • A + δ ^ 2 • J := by
    let D := fisherConstrainedInv P (fun _ ↦ 1 / (d : ℝ)) + δ ^ 2 • J
    have hD_eq : D = A⁻¹ + (δ ^ 2 - 1 / (d : ℝ) ^ 2) • J := by
      dsimp only [D]; rw [fisherConstrainedInv_def, show Matrix.vecMulVec (fun _ : Fin d ↦
        1 / (d : ℝ)) (fun _ ↦ 1 / (d : ℝ)) = (1 / (d : ℝ) ^ 2) • J by
          ext x y; simp [Matrix.vecMulVec_apply, J, allOnesMat_apply]; ring]
      ext x y; simp [A, J]; ring
    have hB1' : B *ᵥ allOnesVec d = (1 : ℝ) • allOnesVec d := by
      simpa only [one_smul] using freqReparamMat_mulVec_allOnes hP
    have hBs : B.IsSymm := freqReparamMat_isSymm P
    have hBJ : B * J = J := by simpa only [one_smul] using mul_allOnesMat_of_mulVec hB1'
    have hJB : J * B = J := by
      simpa only [one_smul] using allOnesMat_mul_of_symm_mulVec hBs hB1'
    have hJAinv : J * A⁻¹ = (1 / (d : ℝ)) • J :=
      allOnesMat_mul_of_symm_mulVec (Matrix.isHermitian_iff_isSymm.mp hA_pd.1).inv hAinv1
    have hAinvJ : A⁻¹ * J = (1 / (d : ℝ)) • J := mul_allOnesMat_of_mulVec hAinv1
    have hBAinv : B * A⁻¹ = A⁻¹ - (1 / (d : ℝ)) • 1 + (1 / (d : ℝ) ^ 2) • J := by
      dsimp only [B]; rw [freqReparamMat_def, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_inv_of_invertible, hJAinv, smul_smul,
        show (1 / (d : ℝ)) * (1 / (d : ℝ)) = 1 / (d : ℝ) ^ 2 by ring]
    have hBD : B * D = A⁻¹ - (1 / (d : ℝ)) • 1 + δ ^ 2 • J := by
      rw [hD_eq, Matrix.mul_add, Matrix.mul_smul, hBAinv, hBJ]
      ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hAinvB : A⁻¹ * B = A⁻¹ - (1 / (d : ℝ)) • 1 + (1 / (d : ℝ) ^ 2) • J := by
      dsimp only [B]; rw [freqReparamMat_def, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.inv_mul_of_invertible, hAinvJ, smul_smul,
        show (1 / (d : ℝ)) * (1 / (d : ℝ)) = 1 / (d : ℝ) ^ 2 by ring]
    have hBDB : B * D * B = A⁻¹ - (2 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (1 / (d : ℝ) ^ 2) • A + δ ^ 2 • J := by
      rw [hBD, Matrix.add_mul, Matrix.sub_mul, hAinvB, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mul, hJB]
      dsimp only [B]; rw [freqReparamMat_def]
      ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        J, allOnesMat_apply, smul_eq_mul]; field_simp [hd_pos.ne']; ring
    refine Matrix.inv_eq_right_inv ?_
    rw [← hBDB, freqReparamFisher_def, show B = freqReparamMat P from rfl]
    calc (B⁻¹ * freqPerturbedFisher P δ * B⁻¹) * (B * D * B)
        = B⁻¹ * freqPerturbedFisher P δ * (B⁻¹ * B) * D * B := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * (freqPerturbedFisher P δ * D) * B := by
          rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          have hD : D = (freqPerturbedFisher P δ)⁻¹ :=
            (freqPerturbedFisher_inv hd hP hInj hδ).symm
          rw [hD, Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.inv_mul_of_invertible]
  refine ⟨hPD, hinv, fun x ↦ ?_⟩
  have hlt := fisher_diag_ub_lt hd hP_ldp x
  refine ⟨?_, ?_⟩
  · rw [show 1 / (d : ℝ) - A x x / (d : ℝ) ^ 2 = ((d : ℝ) - A x x) / (d : ℝ) ^ 2 by
      field_simp [hd_pos.ne']]
    exact div_pos (by linarith) (sq_pos_of_pos hd_pos)
  · rw [hinv]; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, J, allOnesMat_apply, smul_eq_mul]
    field_simp [hd_pos.ne']; ring

end SpectralReparamMatrix

section FreqReparamLANModel

/-- Coordinate average $\bar{s} = \frac{1}{d} \sum_x s_x$ of a Euclidean vector. -/
noncomputable def sBar {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (d : ℝ)⁻¹ * ∑ x : Fin d, s x

/-- Unfolding formula for `sBar`. -/
lemma sBar_def {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) :
    sBar s = (d : ℝ)⁻¹ * ∑ x : Fin d, s x := by rfl

/-- Zero-sum tangent-space projection $s_x - \bar{s}$. -/
noncomputable def tangentProj {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) (x : Fin d) : ℝ :=
  s x - sBar s

/-- Unfolding formula for `tangentProj`. -/
lemma tangentProj_def {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) (x : Fin d) :
    tangentProj s x = s x - sBar s := by rfl

/-- Local parameter radius $r_0(d, \delta) = \min\bigl(\frac{1}{4d}, \frac{\delta}{2}\bigr)$. -/
noncomputable def freqR0 (d : ℕ) (δ : ℝ) : ℝ := min (1 / (4 * (d : ℝ))) (δ / 2)

/-- Unfolding formula for `freqR0`. -/
lemma freqR0_def (d : ℕ) (δ : ℝ) : freqR0 d δ = min (1 / (4 * (d : ℝ))) (δ / 2) := by rfl

/-- Positivity of `freqR0 d δ` for $d \ge 2$ and $\delta > 0$. -/
lemma freqR0_pos {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) : 0 < freqR0 d δ :=
  lt_min (by have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); positivity) (by positivity)

private def sgn (b : Bool) : ℝ := if b then 1 else -1

private lemma norm_inv_sqrt_smul_lt {d n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    {h : EuclideanSpace ℝ (Fin d)} (hgt : ‖h‖ / r < √(n : ℝ)) : ‖(√(n : ℝ))⁻¹ • h‖ < r := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsn, inv_mul_lt_iff₀ hsn]
  exact (div_lt_iff₀ hr).mp hgt

private lemma tendsto_measureReal_avg_sub_mean_pi {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (g : α → ℝ)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      {ω : Fin n → α | η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ|}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := Var[g; μ] / η ^ 2)).div_atTop tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let P₀ : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  let f : (Fin n → α) → ℝ := fun ω ↦ ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ) ^ 2
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P₀) (f := f)
    (ae_of_all _ fun _ ↦ sq_nonneg _) Integrable.of_finite (η ^ 2)
  rw [pi_avg_sub_mean_sq_integral μ g hn] at hmk
  have hsub : {ω : Fin n → α | η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ|} ⊆
      {ω : Fin n → α | η ^ 2 ≤ f ω} := fun ω hω ↦ by
    change η ^ 2 ≤ _; simpa only [f, sq_abs] using pow_le_pow_left₀ hη.le hω 2
  have hmono : η ^ 2 * P₀.real {ω | η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ|} ≤
      Var[g; μ] / (n : ℝ) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg η)).trans hmk
  rw [div_div, mul_comm (η ^ 2) (n : ℝ), ← div_div]
  exact (le_div_iff₀' (sq_pos_of_pos hη)).mpr hmono

private lemma inner_sgn_vec {d : ℕ} (h : EuclideanSpace ℝ (Fin d)) (b : Bool) (δ : ℝ) :
    ⟪h, WithLp.toLp 2 (fun _ ↦ sgn b / ((d : ℝ) * δ))⟫ = sgn b * (sBar h / δ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sBar, ← Finset.mul_sum]; ring

private lemma pos_of_norm_lt_r0 {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    {s : EuclideanSpace ℝ (Fin d)} (hs : ‖s‖ < freqR0 d δ) :
    (∀ x : Fin d, 1 / (2 * (d : ℝ)) < 1 / (d : ℝ) + tangentProj s x) ∧
      (∀ b : Bool, 1 / 2 < 1 + sgn b * (sBar s / δ)) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hbar_le : |sBar s| ≤ ‖s‖ := by
    rw [sBar, abs_mul, abs_of_nonneg (by positivity), inv_mul_le_iff₀ hd_pos]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun x _ ↦ PiLp.norm_apply_le s x).trans_eq (by simp)
  refine ⟨fun x ↦ ?_, fun b ↦ ?_⟩
  · have hx : |s x| ≤ ‖s‖ := (Real.norm_eq_abs (s x)) ▸ PiLp.norm_apply_le s x
    have hs_lt : ‖s‖ < 1 / (4 * (d : ℝ)) := hs.trans_le (min_le_left _ _)
    have hlt : |tangentProj s x| < 1 / (2 * (d : ℝ)) := by
      dsimp only [tangentProj]
      calc |s x - sBar s| ≤ |s x| + |sBar s| := abs_sub _ _
        _ ≤ ‖s‖ + ‖s‖ := add_le_add hx hbar_le
        _ < 2 * (1 / (4 * (d : ℝ))) := by linarith
        _ = 1 / (2 * (d : ℝ)) := by ring
    have : 1 / (d : ℝ) = 2 * (1 / (2 * (d : ℝ))) := by field_simp [hd_pos.ne']
    linarith [(abs_lt.mp hlt).1]
  · have hbar : |sBar s| < δ / 2 := hbar_le.trans_lt (hs.trans_le (min_le_right _ _))
    have hdiv : |sgn b * (sBar s / δ)| < 1 / 2 := by
      rw [abs_mul, show |sgn b| = 1 by cases b <;> simp [sgn], one_mul, abs_div,
        abs_of_pos hδ, div_lt_iff₀ hδ]; linarith
    linarith [(abs_lt.mp hdiv).1]

private noncomputable def mkStdSimplex {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1) : StdSimplex NNReal α where
  weights := Finsupp.equivFunOnFinite.symm fun a ↦ Real.toNNReal (w a)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]; refine NNReal.coe_injective ?_
    simp only [NNReal.coe_sum, NNReal.coe_one, Finsupp.coe_equivFunOnFinite_symm]
    rwa [Finset.sum_congr rfl fun a _ ↦ Real.coe_toNNReal _ (hw a)]

private noncomputable def simplexLoc {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (s : EuclideanSpace ℝ (Fin d)) : StdSimplex NNReal (Fin d) := by
  classical
  exact if hs : ‖s‖ < freqR0 d δ then mkStdSimplex (fun x ↦ 1 / (d : ℝ) + tangentProj s x)
    (fun x ↦ by linarith [(pos_of_norm_lt_r0 hd hδ hs).1 x,
      show (0 : ℝ) ≤ 1 / (2 * (d : ℝ)) by positivity])
    (by have hd_pos : (0 : ℝ) < d := by positivity
        simp only [tangentProj, sBar, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hd_pos.ne']; ring)
  else uniformSimplex (by omega : 1 ≤ d)

private lemma simplexLoc_weights_of_lt {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    {s : EuclideanSpace ℝ (Fin d)} (hs : ‖s‖ < freqR0 d δ) (x : Fin d) :
    ((simplexLoc hd hδ s).weights x : ℝ) = 1 / (d : ℝ) + tangentProj s x := by
  classical
  dsimp only [simplexLoc]; split_ifs
  exact Real.coe_toNNReal _ (by linarith [(pos_of_norm_lt_r0 hd hδ hs).1 x,
    show (0 : ℝ) ≤ 1 / (2 * (d : ℝ)) by positivity])

private noncomputable def radSimplex {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (s : EuclideanSpace ℝ (Fin d)) : StdSimplex NNReal Bool := by
  classical
  exact if hs : ‖s‖ < freqR0 d δ then mkStdSimplex (fun b ↦ (1 + sgn b * (sBar s / δ)) / 2)
    (fun b ↦ by linarith [(pos_of_norm_lt_r0 hd hδ hs).2 b])
    (by rw [Fintype.sum_bool]; simp [sgn]; ring)
  else mkStdSimplex (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (by simp)

private lemma radSimplex_weights_of_lt {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    {s : EuclideanSpace ℝ (Fin d)} (hs : ‖s‖ < freqR0 d δ) (b : Bool) :
    ((radSimplex hd hδ s).weights b : ℝ) = (1 + sgn b * (sBar s / δ)) / 2 := by
  classical
  dsimp only [radSimplex]; split_ifs
  exact Real.coe_toNNReal _ (by linarith [(pos_of_norm_lt_r0 hd hδ hs).2 b])

private noncomputable abbrev prodMeas {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ)
    (s : EuclideanSpace ℝ (Fin d)) : Measure (Fin m' × Bool) :=
  (categoricalMeasure (pushSimplex hP (simplexLoc hd hδ s))).prod
    (categoricalMeasure (radSimplex hd hδ s))

private noncomputable abbrev lanMeas {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ)
    (n : ℕ) (s : EuclideanSpace ℝ (Fin d)) : Measure (Fin n → Fin m' × Bool) :=
  Measure.pi fun _ : Fin n ↦ prodMeas hd hP hδ s

private noncomputable def wObs {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ)
    (o : Fin m') (x : Fin d) : ℝ := if avgRowVec P o = 0 then 0 else P o x / avgRowVec P o - 1

private noncomputable def scoreVec {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) (δ : ℝ)
    (ab : Fin m' × Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (wObs P ab.1) + WithLp.toLp 2 (fun _ ↦ sgn ab.2 / ((d : ℝ) * δ))

private noncomputable def lanScore {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) (δ : ℝ)
    (n : ℕ) (ω : Fin n → Fin m' × Bool) : EuclideanSpace ℝ (Fin d) :=
  (√(n : ℝ))⁻¹ • ∑ i : Fin n, scoreVec P δ (ω i)

private noncomputable def lanLLR {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) (δ : ℝ)
    (n : ℕ) (h : EuclideanSpace ℝ (Fin d)) (ω : Fin n → Fin m' × Bool) : ℝ :=
  let s := (√(n : ℝ))⁻¹ • h
  if ‖s‖ < freqR0 d δ then ∑ i : Fin n, (Real.log (1 + ∑ x : Fin d, wObs P (ω i).1 x * s x) +
    Real.log (1 + sgn (ω i).2 * (sBar s / δ))) else 0

private noncomputable def fDens {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) (δ : ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (ab : Fin m' × Bool) : ℝ :=
  (1 + ∑ x : Fin d, wObs P ab.1 x * s x) * (1 + sgn ab.2 * (sBar s / δ))

private lemma sum_col_eq_one {d m' : ℕ} {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (x : Fin d) : ∑ o : Fin m', P o x = 1 := by
  simpa [kernelOfMatrix_apply] using hP.sum_eq_one x

private lemma avgRowVec_nonneg {d m' : ℕ} {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (o : Fin m') : 0 ≤ avgRowVec P o := by
  rw [avgRowVec_apply]; exact div_nonneg (Finset.sum_nonneg fun x _ ↦ by
    simpa [kernelOfMatrix_apply] using hP.nonneg x o) (by positivity)

private lemma eq_zero_of_avgRowVec_eq_zero {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {o : Fin m'} (ho : avgRowVec P o = 0)
    (x : Fin d) : P o x = 0 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  rw [avgRowVec_apply, div_eq_zero_iff] at ho
  exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by
    simpa [kernelOfMatrix_apply] using hP.nonneg y o).mp
    (ho.resolve_right hd_pos.ne') x (Finset.mem_univ x)

private lemma sum_avgRowVec {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) : ∑ o : Fin m', avgRowVec P o = 1 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  simp_rw [avgRowVec_apply, ← Finset.sum_div]
  rw [show (∑ i : Fin m', ∑ x : Fin d, P i x) = ∑ x : Fin d, ∑ i : Fin m', P i x from
    Finset.sum_comm]
  simp [sum_col_eq_one hP, hd_pos.ne']

private lemma avgRowVec_mul_one_add_wObs {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (o : Fin m')
    (s : EuclideanSpace ℝ (Fin d)) : avgRowVec P o * (1 + ∑ x : Fin d, wObs P o x * s x) =
      (P *ᵥ (fun x ↦ 1 / (d : ℝ) + tangentProj s x)) o := by
  have hd_pos : (0 : ℝ) < d := by positivity
  rw [Matrix.mulVec_apply_eq_sum]; by_cases ho : avgRowVec P o = 0
  · rw [ho, zero_mul]; symm; exact Finset.sum_eq_zero fun x _ ↦ by
      rw [eq_zero_of_avgRowVec_eq_zero hd hP ho x, zero_mul]
  · have hsum_P : ∑ x : Fin d, P o x = (d : ℝ) * avgRowVec P o := by
      rw [avgRowVec_apply]; field_simp [hd_pos.ne']
    calc avgRowVec P o * (1 + ∑ x : Fin d, wObs P o x * s x)
        = avgRowVec P o + ∑ x : Fin d, P o x * s x - avgRowVec P o * ∑ x : Fin d, s x := by
          rw [mul_add, mul_one, Finset.mul_sum]
          simp_rw [fun x : Fin d ↦ show avgRowVec P o * (wObs P o x * s x) =
            P o x * s x - avgRowVec P o * s x by
              dsimp only [wObs]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ho]; field_simp [ho],
            Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
      _ = ∑ x : Fin d, P o x * (1 / (d : ℝ) + tangentProj s x) := by
          simp_rw [tangentProj, sBar, mul_add, mul_sub, Finset.sum_add_distrib,
            Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_P]; field_simp [hd_pos.ne']; ring

private lemma half_le_one_add_wObs {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ)
    {s : EuclideanSpace ℝ (Fin d)} (hs : ‖s‖ < freqR0 d δ) (o : Fin m') :
    1 / 2 ≤ 1 + ∑ x : Fin d, wObs P o x * s x := by
  have hd_pos : (0 : ℝ) < d := by positivity
  by_cases ho : avgRowVec P o = 0
  · simp_rw [fun x : Fin d ↦ show wObs P o x = 0 from ite_eq_left_iff.mpr fun h ↦ absurd ho h,
      zero_mul, Finset.sum_const_zero, add_zero]; norm_num
  · have hmul : (1 / 2) * avgRowVec P o ≤ avgRowVec P o * (1 + ∑ x : Fin d, wObs P o x * s x) := by
      rw [avgRowVec_mul_one_add_wObs hd hP o s, Matrix.mulVec_apply_eq_sum]
      calc (1 / 2) * avgRowVec P o = ∑ x : Fin d, P o x * (1 / (2 * (d : ℝ))) := by
            rw [← Finset.sum_mul, avgRowVec_apply]; field_simp [hd_pos.ne']
        _ ≤ ∑ x : Fin d, P o x * (1 / (d : ℝ) + tangentProj s x) := Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left ((pos_of_norm_lt_r0 hd hδ hs).1 x).le
              (by simpa [kernelOfMatrix_apply] using hP.nonneg x o)
    exact le_of_mul_le_mul_left (by linarith) (lt_of_le_of_ne (avgRowVec_nonneg hP o) (Ne.symm ho))

private lemma prodMeas_singleton_zero {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ) (o : Fin m') (b : Bool) :
    prodMeas hd hP hδ 0 {(o, b)} = ENNReal.ofReal (avgRowVec P o) * ENNReal.ofReal (1 / 2) := by
  have h0 := freqR0_pos hd hδ
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, categoricalMeasure_singleton,
    categoricalMeasure_singleton, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    pushSimplex_weights_eq_mulVec, show (fun x : Fin d ↦ ((simplexLoc hd hδ 0).weights x : ℝ)) =
      fun _ ↦ 1 / (d : ℝ) from funext fun x ↦ by
        rw [simplexLoc_weights_of_lt hd hδ (by simpa using h0)]; simp [tangentProj, sBar],
    perturbMatrix_kernelOfMatrix, show (P *ᵥ fun _ : Fin d ↦ 1 / (d : ℝ)) o = avgRowVec P o by
      rw [← perturbMatrix_kernelOfMatrix (P := P), perturbMatrix_mulVec_uniform],
    radSimplex_weights_of_lt hd hδ (by simpa using h0) b]; simp [sBar]

private lemma lanMeas_eq_withDensity {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ) (n : ℕ)
    {s : EuclideanSpace ℝ (Fin d)} (hs : ‖s‖ < freqR0 d δ) :
    lanMeas hd hP hδ n s = (lanMeas hd hP hδ n 0).withDensity
      (fun ω ↦ ∏ i : Fin n, ENNReal.ofReal (fDens P δ s (ω i))) := by
  have heq : prodMeas hd hP hδ s =
      (prodMeas hd hP hδ 0).withDensity (fun ab ↦ ENNReal.ofReal (fDens P δ s ab)) := by
    refine Measure.ext_of_singleton fun ⟨o, b⟩ ↦ ?_
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, categoricalMeasure_singleton,
      categoricalMeasure_singleton, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      pushSimplex_weights_eq_mulVec, perturbMatrix_kernelOfMatrix,
      show (fun x : Fin d ↦ ((simplexLoc hd hδ s).weights x : ℝ)) =
        fun x ↦ 1 / (d : ℝ) + tangentProj s x from
        funext fun x ↦ simplexLoc_weights_of_lt hd hδ hs x,
      ← avgRowVec_mul_one_add_wObs hd hP o s, radSimplex_weights_of_lt hd hδ hs b,
      Set.singleton_prod_singleton, withDensity_apply _ (MeasurableSet.singleton (o, b)),
      lintegral_singleton, prodMeas_singleton_zero hd hP hδ o b]
    have h2 : 0 ≤ 1 + ∑ x : Fin d, wObs P o x * s x :=
      le_trans (by norm_num) (half_le_one_add_wObs hd hP hδ hs o)
    have h3 : 0 ≤ 1 + sgn b * (sBar s / δ) :=
      le_trans (by norm_num) ((pos_of_norm_lt_r0 hd hδ hs).2 b).le
    dsimp only [fDens]; rw [ENNReal.ofReal_mul (avgRowVec_nonneg hP o),
      show (1 + sgn b * (sBar s / δ)) / 2 = (1 + sgn b * (sBar s / δ)) * (1 / 2) by ring,
      ENNReal.ofReal_mul h3, ENNReal.ofReal_mul h2]; ring
  have hsf : SigmaFinite ((prodMeas hd hP hδ 0).withDensity
      (fun ab ↦ ENNReal.ofReal (fDens P δ s ab))) := by rw [← heq]; infer_instance
  change (Measure.pi fun _ : Fin n ↦ prodMeas hd hP hδ s) = _
  simp_rw [heq]; exact TauCeti.pi_withDensity _ fun _ ↦ measurable_of_finite _

private lemma integral_prodMeas_zero {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : Fin m' × Bool → E) :
    ∫ ab, g ab ∂(prodMeas hd hP hδ 0) =
      ∑ o : Fin m', avgRowVec P o • ((1 / 2 : ℝ) • (g (o, true) + g (o, false))) := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ ↦ ?_; rw [Fintype.sum_bool]
  have hr (b : Bool) : (prodMeas hd hP hδ 0).real {(o, b)} = avgRowVec P o * (1 / 2) := by
    rw [measureReal_def, prodMeas_singleton_zero hd hP hδ o b,
      ← ENNReal.ofReal_mul (avgRowVec_nonneg hP o),
      ENNReal.toReal_ofReal (mul_nonneg (avgRowVec_nonneg hP o) (by norm_num))]
  rw [hr true, hr false, ← smul_add, ← mul_smul]

private lemma integral_scoreVec_mul_zero {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ) (a b : Fin d) :
    ∫ ab, (scoreVec P δ ab).ofLp a * (scoreVec P δ ab).ofLp b ∂(prodMeas hd hP hδ 0) =
      freqPerturbedFisher P δ a b := by
  have hF : ∑ o : Fin m', P o a * (avgRowVec P o)⁻¹ * P o b =
      fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) a b := by
    rw [fisherUnconstrained_uniform_eq, Matrix.mul_apply]; refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single o (fun j _ hj ↦ by simp [invDiag_apply, hj])
      (fun hm ↦ absurd (Finset.mem_univ o) hm)]; simp [invDiag_apply, Matrix.transpose_apply]
  have hsq : ∑ o : Fin m', avgRowVec P o * (wObs P o a * wObs P o b) =
      fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) a b - 1 := by
    simp_rw [fun o : Fin m' ↦ show avgRowVec P o * (wObs P o a * wObs P o b) =
        P o a * (avgRowVec P o)⁻¹ * P o b - P o a - P o b + avgRowVec P o by
      dsimp only [wObs]; split_ifs with ho
      · rw [ho, zero_mul, eq_zero_of_avgRowVec_eq_zero hd hP ho a,
          eq_zero_of_avgRowVec_eq_zero hd hP ho b]; ring
      · field_simp [ho]; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, hF, sum_col_eq_one hP, sum_avgRowVec hd hP]
    ring
  rw [integral_prodMeas_zero hd hP hδ]
  simp only [smul_eq_mul, scoreVec, PiLp.add_apply, sgn, ↓reduceIte, Bool.false_eq_true]
  calc ∑ o : Fin m', avgRowVec P o * ((1 / 2) *
        ((wObs P o a + 1 / ((d : ℝ) * δ)) * (wObs P o b + 1 / ((d : ℝ) * δ)) +
         (wObs P o a + (-1) / ((d : ℝ) * δ)) * (wObs P o b + (-1) / ((d : ℝ) * δ))))
      = ∑ o : Fin m', avgRowVec P o * (wObs P o a * wObs P o b) +
          (∑ o : Fin m', avgRowVec P o) * (1 / ((d : ℝ) ^ 2 * δ ^ 2)) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ ↦ by ring
    _ = freqPerturbedFisher P δ a b := by
        rw [hsq, sum_avgRowVec hd hP, one_mul]; simp [freqPerturbedFisher_def]

private lemma tendstoInDistribution_lanScore {d m' : ℕ} (hd : 2 ≤ d)
    {P : Matrix (Fin m') (Fin d) ℝ} (hP : IsDiscreteMarkovKernel (kernelOfMatrix P))
    (hInj : Function.Injective P.mulVec) {δ : ℝ} (hδ : 0 < δ) :
    TendstoInDistribution (lanScore P δ) atTop
      (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (fun n ↦ lanMeas hd hP hδ n 0) (multivariateGaussian 0 (freqPerturbedFisher P δ)) := by
  let P₀ (n : ℕ) := lanMeas hd hP hδ n 0
  let X (n j : ℕ) (ω : Fin n → Fin m' × Bool) : EuclideanSpace ℝ (Fin d) :=
    if hj : j < n then (√(n : ℝ))⁻¹ • scoreVec P δ (ω ⟨j, hj⟩) else 0
  have hindep (n : ℕ) : iIndepFun ((Finset.range n).restrict (X n)) (P₀ n) := by
    let emb : Finset.range n → Fin n := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    rw [show (Finset.range n).restrict (X n) = fun j ω ↦ (fun (i : Fin n)
        (y : Fin n → Fin m' × Bool) ↦ (√(n : ℝ))⁻¹ • scoreVec P δ (y i)) (emb j) ω by
      ext j ω k; simp [X, emb, Finset.mem_range.mp j.2]]
    exact iIndepFun.precomp (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)) (iIndepFun_pi
      (μ := fun _ ↦ prodMeas hd hP hδ 0) (X := fun _ ab ↦ (√(n : ℝ))⁻¹ • scoreVec P δ ab)
      fun _ ↦ (measurable_of_finite _).aemeasurable)
  have h0 : ∫ ab, scoreVec P δ ab ∂(prodMeas hd hP hδ 0) = 0 := by
    rw [integral_prodMeas_zero hd hP hδ]; ext x
    simp only [PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul, scoreVec, sgn, ↓reduceIte, Bool.false_eq_true]
    simp_rw [fun o : Fin m' ↦ show avgRowVec P o * ((1 / 2 : ℝ) * ((wObs P o x +
        1 / ((d : ℝ) * δ)) + (wObs P o x + (-1) / ((d : ℝ) * δ)))) = P o x - avgRowVec P o by
      dsimp only [wObs]; split_ifs with ho
      · rw [ho, zero_mul, eq_zero_of_avgRowVec_eq_zero hd hP ho x, sub_zero]
      · field_simp [ho]; ring,
      Finset.sum_sub_distrib, sum_col_eq_one hP, sum_avgRowVec hd hP, sub_self]
  have hmean (n j : ℕ) (hj : j < n) : ∫ ω, X n j ω ∂(P₀ n) = 0 := by
    rw [show X n j = fun ω ↦ (√(n : ℝ))⁻¹ • scoreVec P δ (ω ⟨j, hj⟩) by ext ω k; simp [X, hj],
      integral_smul, integral_comp_eval (μ := fun _ : Fin n ↦ prodMeas hd hP hδ 0) (i := ⟨j, hj⟩)
        (measurable_of_finite _).aestronglyMeasurable, h0, smul_zero]
  have hlind (η : ℝ) (hη : 0 < η) : Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
      ∫ ω in {ω | η < ‖X n j ω‖}, ‖X n j ω‖ ^ 2 ∂(P₀ n)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
        ((∑ ab : Fin m' × Bool, ‖scoreVec P δ ab‖) / η), eventually_ge_atTop 1] with n hn_gt hn1
    have hn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
    symm; refine Finset.sum_eq_zero fun j hj ↦ ?_; have hjk : j < n := Finset.mem_range.mp hj
    rw [show {ω : Fin n → Fin m' × Bool | η < ‖X n j ω‖} = ∅ from Set.eq_empty_of_forall_notMem
      fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, X, hjk, ↓reduceDIte, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hn_pos] at hω
        linarith [(mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ (ω ⟨j, hjk⟩))) (inv_nonneg.mpr hn_pos.le)).trans_lt
          ((inv_mul_lt_iff₀ hn_pos).mpr ((div_lt_iff₀ hη).mp hn_gt))], setIntegral_empty]
  have hcov (a b : Fin d) : Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
      ∫ ω, (X n j ω).ofLp a * (X n j ω).ofLp b ∂(P₀ n)) atTop (𝓝 (freqPerturbedFisher P δ a b))
        := by
    refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsq : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
      rw [← mul_inv, ← sq, Real.sq_sqrt hn_pos.le]
    have hterm (j : ℕ) (hj : j ∈ Finset.range n) : ∫ ω, (X n j ω).ofLp a * (X n j ω).ofLp b
        ∂(P₀ n) = (n : ℝ)⁻¹ * freqPerturbedFisher P δ a b := by
      have hjk : j < n := Finset.mem_range.mp hj
      rw [show (fun ω : Fin n → Fin m' × Bool ↦ (X n j ω).ofLp a * (X n j ω).ofLp b) = fun ω ↦
          (n : ℝ)⁻¹ * ((scoreVec P δ (ω ⟨j, hjk⟩)).ofLp a * (scoreVec P δ (ω ⟨j, hjk⟩)).ofLp b) by
          ext ω; simp only [X, hjk, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul]; rw [← hsq]; ring,
        integral_const_mul, integral_comp_eval (E := ℝ) (μ := fun _ : Fin n ↦ prodMeas hd hP hδ 0)
          (i := ⟨j, hjk⟩) (f := fun ab ↦ (scoreVec P δ ab).ofLp a * (scoreVec P δ ab).ofLp b)
          (measurable_of_finite _).aestronglyMeasurable, integral_scoreVec_mul_zero hd hP hδ a b]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_inv_cancel_left₀ hn_pos.ne']
  have hclt := tendstoInDistribution_sum_multivariateGaussian_of_lindeberg
    (freqPerturbedFisher_posDef hd hP hInj hδ).posSemidef (fun _ _ _ ↦ MemLp.of_discrete)
    hindep hmean hlind hcov (HasLaw.id (μ := multivariateGaussian 0 (freqPerturbedFisher P δ)))
  rwa [show (fun n ω ↦ ∑ j ∈ Finset.range n, X n j ω) = lanScore P δ from funext fun n ↦
    funext fun ω ↦ by rw [lanScore, Finset.smul_sum, ← Fin.sum_univ_eq_sum_range]; exact
      Finset.sum_congr rfl fun j _ ↦ by simp [X, j.isLt]] at hclt

private lemma tendsto_remainder_lan {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ)
    (h : EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : 0 < η) : Tendsto (fun n : ℕ ↦
      (lanMeas hd hP hδ n 0).real {ω | η ≤ |lanLLR P δ n h ω - (⟪h, lanScore P δ n ω⟫ -
        (1 / 2) * ⟪h, (freqPerturbedFisher P δ).toEuclideanLin h⟫)|}) atTop (𝓝 0) := by
  let μ₀ := prodMeas hd hP hδ 0
  let g (ab : Fin m' × Bool) := ⟪h, WithLp.toLp 2 (wObs P ab.1)⟫ ^ 2 +
    ⟪h, WithLp.toLp 2 (fun _ ↦ sgn ab.2 / ((d : ℝ) * δ))⟫ ^ 2
  have hsplit : ∫ ab, g ab ∂μ₀ = ⟪h, (freqPerturbedFisher P δ).toEuclideanLin h⟫ := by
    have hpt (ab : Fin m' × Bool) : ⟪h, scoreVec P δ ab⟫ ^ 2 = ∑ a : Fin d, ∑ b : Fin d,
        h a * h b * ((scoreVec P δ ab).ofLp a * (scoreVec P δ ab).ofLp b) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hR : ⟪h, (freqPerturbedFisher P δ).toEuclideanLin h⟫ =
      ∫ ab, ⟪h, scoreVec P δ ab⟫ ^ 2 ∂μ₀ :=
      by simp_rw [hpt, MeasureTheory.integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
         rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
         simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
         refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
         rw [integral_const_mul, integral_scoreVec_mul_zero hd hP hδ a b]; ring
    rw [hR, integral_prodMeas_zero hd hP hδ, integral_prodMeas_zero hd hP hδ]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    simp only [smul_eq_mul, scoreVec, inner_add_right, g, inner_sgn_vec]
    simp only [sgn, ↓reduceIte, Bool.false_eq_true]; ring
  let C := max (∑ o : Fin m', |⟪h, WithLp.toLp 2 (wObs P o)⟫|) |sBar h / δ|
  have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measureReal_avg_sub_mean_pi μ₀ g hη)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, hsqrt.eventually_gt_atTop (‖h‖ / freqR0 d δ),
    hsqrt.eventually_ge_atTop (2 * C + 1), hsqrt.eventually_gt_atTop (8 * C ^ 3 / η)] with
    n hn1 hr0 _ hcube
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hs_lt : ‖(√(n : ℝ))⁻¹ • h‖ < freqR0 d δ := norm_inv_sqrt_smul_lt hn1 (freqR0_pos hd hδ) hr0
  have hcube_lt : 4 * C ^ 3 / √(n : ℝ) < η / 2 := by
    rw [div_lt_iff₀ hsn_pos]; linarith [(div_lt_iff₀ hη).mp hcube]
  refine measureReal_mono fun ω hω ↦ ?_; simp only [Set.mem_ofPred_eq] at hω ⊢
  let s := (√(n : ℝ))⁻¹ • h
  let u₁ (i : Fin n) := ∑ x : Fin d, wObs P (ω i).1 x * s x
  let u₂ (i : Fin n) := sgn (ω i).2 * (sBar s / δ)
  have hu1 (i : Fin n) : u₁ i = (√(n : ℝ))⁻¹ * ⟪h, WithLp.toLp 2 (wObs P (ω i).1)⟫ := by
    simp only [u₁, s, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hu2 (i : Fin n) : u₂ i =
      (√(n : ℝ))⁻¹ * ⟪h, WithLp.toLp 2 (fun _ ↦ sgn (ω i).2 / ((d : ℝ) * δ))⟫ := by
    rw [inner_sgn_vec]
    simp only [u₂, s, sBar, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
  have hbd (u v : ℝ) (hu : u = (√(n : ℝ))⁻¹ * v) (hv : |v| ≤ C) :
      |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ 2 * (C / √(n : ℝ)) ^ 3 := by
    have hu_abs : |u| ≤ C / √(n : ℝ) := by
      rw [hu, abs_mul, abs_inv, abs_of_pos hsn_pos, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hv hsn_pos.le
    have hu_half : |u| ≤ 1 / 2 := hu_abs.trans (by rw [div_le_iff₀ hsn_pos]; linarith)
    have ht := Real.abs_log_sub_add_sum_range_le (x := -u)
      (by simpa using hu_half.trans_lt (by norm_num)) 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, abs_neg,
      show ((-u) ^ 1 / (↑(0 : ℕ) + 1) + (-u) ^ 2 / (↑(1 : ℕ) + 1)) + Real.log (1 - -u) =
        Real.log (1 + u) - (u - u ^ 2 / 2) by norm_num; ring] at ht
    exact (ht.trans <| (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) 3)
      (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu_abs 3) zero_le_two)
  let r1 (i : Fin n) := Real.log (1 + u₁ i) - (u₁ i - u₁ i ^ 2 / 2)
  let r2 (i : Fin n) := Real.log (1 + u₂ i) - (u₂ i - u₂ i ^ 2 / 2)
  have hrem : |∑ i : Fin n, (r1 i + r2 i)| ≤ 4 * C ^ 3 / √(n : ℝ) :=
    calc |∑ i : Fin n, (r1 i + r2 i)| ≤ ∑ i : Fin n, |r1 i + r2 i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, (4 * C ^ 3 / √(n : ℝ) ^ 3) := Finset.sum_le_sum fun i _ ↦
        (abs_add_le _ _).trans <| (add_le_add
          (hbd _ _ (hu1 i) ((Finset.single_le_sum (f := fun x : Fin m' ↦
            |⟪h, WithLp.toLp 2 (wObs P x)⟫|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ _)).trans (le_max_left _ _)))
          (hbd _ _ (hu2 i) (by
            rw [inner_sgn_vec, abs_mul, show |sgn (ω i).2| = 1 by cases (ω i).2 <;> simp [sgn],
              one_mul]; exact le_max_right _ _))).trans_eq (by rw [div_pow]; ring)
      _ = 4 * C ^ 3 / √(n : ℝ) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          show √(n : ℝ) ^ 3 = (n : ℝ) * √(n : ℝ) by rw [pow_succ, Real.sq_sqrt hn_pos.le]]
        field_simp [hn_pos.ne', hsn_pos.ne']
  have hid : lanLLR P δ n h ω - (⟪h, lanScore P δ n ω⟫ -
      (1 / 2) * ⟪h, (freqPerturbedFisher P δ).toEuclideanLin h⟫) = (∑ i : Fin n, (r1 i + r2 i)) -
        (1 / 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ₀) := by
    have hinner : ⟪h, lanScore P δ n ω⟫ = ∑ i : Fin n, (u₁ i + u₂ i) := by
      simp only [lanScore, inner_smul_right, inner_sum, scoreVec, inner_add_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hu1 i, hu2 i]; ring
    have hsq : ∑ i : Fin n, (u₁ i ^ 2 + u₂ i ^ 2) = (n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) := by
      simp_rw [fun i ↦ show u₁ i ^ 2 + u₂ i ^ 2 = (n : ℝ)⁻¹ * g (ω i) by
        rw [hu1 i, hu2 i]; dsimp only [g]; rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
        ring, ← Finset.mul_sum]
    rw [lanLLR, ite_eq_left_iff.mpr (fun hnot ↦ absurd hs_lt hnot), hinner, ← hsplit, ← hsq]
    simp only [r1, r2, u₁, u₂, s, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  rw [hid] at hω
  have htri := (abs_sub (∑ i : Fin n, (r1 i + r2 i)) ((1 / 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
    g (ω i) - ∫ a, g a ∂μ₀))).trans_lt (add_lt_add_of_lt_of_le (hrem.trans_lt hcube_lt) le_rfl)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] at htri; linarith [hω.trans_lt htri]

private lemma hasLAN_simplex {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (hInj : Function.Injective P.mulVec)
    {δ : ℝ} (hδ : 0 < δ) : HasLAN atTop (lanMeas hd hP hδ) 0 (fun n : ℕ ↦ √(n : ℝ))
      (lanScore P δ) (lanLLR P δ) (freqPerturbedFisher P δ) := by
  have hev (h : EuclideanSpace ℝ (Fin d)) : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ ‖(√(n : ℝ))⁻¹ • h‖ < freqR0 d δ := by
    filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
        (‖h‖ / freqR0 d δ), eventually_ge_atTop 1] with n hr0 hn1
    exact ⟨hn1, norm_inv_sqrt_smul_lt hn1 (freqR0_pos hd hδ) hr0⟩
  refine HasLAN.of_tendstoInDistribution (freqPerturbedFisher_posDef hd hP hInj hδ).posSemidef
    ((eventually_ge_atTop 1).mono fun _ hn ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    (tendstoInDistribution_lanScore hd hP hInj hδ) HasLaw.id
    (fun _ _ ↦ (measurable_of_finite _).aemeasurable)
    (fun _ _ ↦ (measurable_of_finite _).aemeasurable)
    (fun h ↦ (hev h).mono fun n ⟨_, hs⟩ ↦ by
      rw [zero_add, lanMeas_eq_withDensity hd hP hδ n hs]
      exact withDensity_absolutelyContinuous _ _)
    (fun h ↦ (hev h).mono fun n ⟨_, hs⟩ ↦ ?_) (fun h ε hε ↦ tendsto_remainder_lan hd hP hδ h hε)
  let s := (√(n : ℝ))⁻¹ • h
  have hdens : lanMeas hd hP hδ n (0 + s) = (lanMeas hd hP hδ n 0).withDensity
      (fun ω ↦ ∏ i : Fin n, ENNReal.ofReal (fDens P δ s (ω i))) := by
    rw [zero_add]; exact lanMeas_eq_withDensity hd hP hδ n hs
  rw [hdens]
  filter_upwards [(lanMeas hd hP hδ n 0).rnDeriv_withDensity (measurable_of_finite _)] with ω hω
  rw [hω, ENNReal.toReal_prod, lanLLR, ite_eq_left_iff.mpr (fun hnot ↦ absurd hs hnot),
    Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpos1 : 0 < 1 + ∑ x : Fin d, wObs P (ω i).1 x * s x :=
    lt_of_lt_of_le (by norm_num) (half_le_one_add_wObs hd hP hδ hs (ω i).1)
  have hpos2 : 0 < 1 + sgn (ω i).2 * (sBar s / δ) :=
    lt_of_lt_of_le (by norm_num) ((pos_of_norm_lt_r0 hd hδ hs).2 (ω i).2).le
  dsimp only [fDens]; rw [ENNReal.toReal_ofReal (mul_nonneg hpos1.le hpos2.le), Real.exp_add,
    Real.exp_log hpos1, Real.exp_log hpos2]

/-- Reparameterized simplex perturbation `simplexLoc` evaluated at
`(freqReparamMat P)⁻¹.toEuclideanLin s`. -/
noncomputable def freqSimplexLoc {d m' : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (P : Matrix (Fin m') (Fin d) ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    StdSimplex NNReal (Fin d) :=
  simplexLoc hd hδ ((freqReparamMat P)⁻¹.toEuclideanLin s)

/-- Reparameterized Rademacher binary perturbation `radSimplex` evaluated at
`(freqReparamMat P)⁻¹.toEuclideanLin s`. -/
noncomputable def freqRadSimplex {d m' : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (P : Matrix (Fin m') (Fin d) ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    StdSimplex NNReal Bool :=
  radSimplex hd hδ ((freqReparamMat P)⁻¹.toEuclideanLin s)

/-- Single-client joint observation law on `Fin m' × Bool` in the reparameterized LAN family. -/
noncomputable def freqProdMeas {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ)
    (s : EuclideanSpace ℝ (Fin d)) : Measure (Fin m' × Bool) :=
  (categoricalMeasure (pushSimplex hP (freqSimplexLoc hd hδ P s))).prod
    (categoricalMeasure (freqRadSimplex hd hδ P s))

/-- Unfolding formula for `freqProdMeas`. -/
lemma freqProdMeas_def {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ)
    (s : EuclideanSpace ℝ (Fin d)) :
    freqProdMeas hd hP hδ s =
      (categoricalMeasure (pushSimplex hP (freqSimplexLoc hd hδ P s))).prod
        (categoricalMeasure (freqRadSimplex hd hδ P s)) := by rfl

/-- `freqProdMeas` is a probability measure. -/
scoped instance isProbabilityMeasure_freqProdMeas {d m' : ℕ} (hd : 2 ≤ d)
    {P : Matrix (Fin m') (Fin d) ℝ} (hP : IsDiscreteMarkovKernel (kernelOfMatrix P))
    {δ : ℝ} (hδ : 0 < δ) (s : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (freqProdMeas hd hP hδ s) := by
  rw [freqProdMeas_def]; infer_instance

/-- $n$-sample product law on `Fin n → Fin m' × Bool` in the reparameterized LAN family. -/
noncomputable def freqLanMeas {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ)
    (n : ℕ) (s : EuclideanSpace ℝ (Fin d)) : Measure (Fin n → Fin m' × Bool) :=
  Measure.pi fun _ : Fin n ↦ freqProdMeas hd hP hδ s

/-- Unfolding formula for `freqLanMeas`. -/
lemma freqLanMeas_def {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ)
    (n : ℕ) (s : EuclideanSpace ℝ (Fin d)) :
    freqLanMeas hd hP hδ n s = Measure.pi fun _ : Fin n ↦ freqProdMeas hd hP hδ s := by rfl

/-- `freqLanMeas` is a probability measure. -/
scoped instance isProbabilityMeasure_freqLanMeas {d m' : ℕ} (hd : 2 ≤ d)
    {P : Matrix (Fin m') (Fin d) ℝ} (hP : IsDiscreteMarkovKernel (kernelOfMatrix P))
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (s : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (freqLanMeas hd hP hδ n s) := by
  rw [freqLanMeas_def]; infer_instance

/-- Reparameterized central score `(freqReparamMat P)⁻¹.toEuclideanLin (lanScore P δ n ω)`. -/
noncomputable def freqLanScore {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) (δ : ℝ)
    (n : ℕ) (ω : Fin n → Fin m' × Bool) : EuclideanSpace ℝ (Fin d) :=
  (freqReparamMat P)⁻¹.toEuclideanLin (lanScore P δ n ω)

/-- Reparameterized local log-likelihood ratio. -/
noncomputable def freqLanLLR {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) (δ : ℝ)
    (n : ℕ) (h : EuclideanSpace ℝ (Fin d)) (ω : Fin n → Fin m' × Bool) : ℝ :=
  lanLLR P δ n ((freqReparamMat P)⁻¹.toEuclideanLin h) ω

/-- Coordinate weights of `freqSimplexLoc` inside the local neighborhood `freqR0 d δ`. -/
lemma freqSimplexLoc_weights_of_lt {d m' : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (P : Matrix (Fin m') (Fin d) ℝ) {s : EuclideanSpace ℝ (Fin d)}
    (hs : ‖(freqReparamMat P)⁻¹.toEuclideanLin s‖ < freqR0 d δ) (x : Fin d) :
    ((freqSimplexLoc hd hδ P s).weights x : ℝ) =
      1 / (d : ℝ) + tangentProj ((freqReparamMat P)⁻¹.toEuclideanLin s) x :=
  simplexLoc_weights_of_lt hd hδ hs x

/-- Coordinate weights of `freqRadSimplex` inside the local neighborhood `freqR0 d δ`. -/
lemma freqRadSimplex_weights_of_lt {d m' : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (P : Matrix (Fin m') (Fin d) ℝ) {s : EuclideanSpace ℝ (Fin d)}
    (hs : ‖(freqReparamMat P)⁻¹.toEuclideanLin s‖ < freqR0 d δ) (b : Bool) :
    ((freqRadSimplex hd hδ P s).weights b : ℝ) =
      (1 + (if b then (1 : ℝ) else -1) *
        (sBar ((freqReparamMat P)⁻¹.toEuclideanLin s) / δ)) / 2 :=
  radSimplex_weights_of_lt hd hδ hs b

/-- Marginal law of the first coordinates under `freqLanMeas` equals `distResponseMeasure`. -/
lemma freqLanMeas_map_fst_eq {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ)
    (n : ℕ) (s : EuclideanSpace ℝ (Fin d)) :
    (freqLanMeas hd hP hδ n s).map (fun ω i ↦ (ω i).1) =
      distResponseMeasure hP (freqSimplexLoc hd hδ P s) n := by
  rw [freqLanMeas_def, Measure.pi_map_pi (fun _ ↦ (measurable_of_finite _).aemeasurable),
    distResponseMeasure_def, sampleMeasure_def]
  congr 1; funext _; rw [freqProdMeas_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- Marginal law of the Rademacher coordinates under `freqLanMeas`. -/
lemma freqLanMeas_map_snd_eq {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ)
    (n : ℕ) (s : EuclideanSpace ℝ (Fin d)) :
    (freqLanMeas hd hP hδ n s).map (fun ω i ↦ (ω i).2) =
      Measure.pi fun _ ↦ categoricalMeasure (freqRadSimplex hd hδ P s) := by
  rw [freqLanMeas_def, Measure.pi_map_pi (fun _ ↦ (measurable_of_finite _).aemeasurable)]
  congr 1; funext _; rw [freqProdMeas_def, Measure.map_snd_prod, measure_univ, one_smul]

/-- Coordinate averages are preserved under `(freqReparamMat P)⁻¹.toEuclideanLin`. -/
lemma freqSBar_reparam {d m' : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {P : Matrix (Fin m') (Fin d) ℝ} (hP_ldp : IsLDPMechanism (kernelOfMatrix P) ε)
    (hInj : Function.Injective P.mulVec) (h : EuclideanSpace ℝ (Fin d)) :
    sBar ((freqReparamMat P)⁻¹.toEuclideanLin h) = sBar h := by
  let M := (freqReparamMat P)⁻¹
  have hM1 : M *ᵥ allOnesVec d = allOnesVec d :=
    freqReparamMat_inv_mulVec_allOnes hd hε hP_ldp hInj
  have hMs : M.IsSymm := freqReparamMat_inv_isSymm P
  have hsum : ∑ x : Fin d, (M.toEuclideanLin h) x = ∑ x : Fin d, h x := by
    have hdot : allOnesVec d ⬝ᵥ (M *ᵥ h.ofLp) = allOnesVec d ⬝ᵥ h.ofLp := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMs.eq, hM1]
    have hl : allOnesVec d ⬝ᵥ (M *ᵥ h.ofLp) = ∑ x : Fin d, (M.toEuclideanLin h) x := by
      simp only [dotProduct, allOnesVec_apply, one_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) M h]
      exact (Matrix.toEuclideanCLM_apply_apply (𝕜 := ℝ) M h x).symm
    have hr : allOnesVec d ⬝ᵥ h.ofLp = ∑ x : Fin d, h x := by
      simp [dotProduct, allOnesVec_apply]
    exact hl.symm.trans (hdot.trans hr)
  rw [sBar_def, sBar_def]; exact congrArg ((d : ℝ)⁻¹ * ·) hsum

/-- Tangent-projection reparameterization identity:
$\mathrm{proj}(h) = \mathrm{proj}(B^{-1} h) - \frac{1}{d} \mathscr{I}_U(P, \frac{1}{d}\mathbf{1})
\,\mathrm{proj}(B^{-1} h)$. -/
lemma freqTangentProj_reparam {d m' : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {P : Matrix (Fin m') (Fin d) ℝ} (hP_ldp : IsLDPMechanism (kernelOfMatrix P) ε)
    (hInj : Function.Injective P.mulVec) (h : EuclideanSpace ℝ (Fin d)) :
    tangentProj h =
      tangentProj ((freqReparamMat P)⁻¹.toEuclideanLin h) -
        (1 / (d : ℝ)) • (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) *ᵥ
          tangentProj ((freqReparamMat P)⁻¹.toEuclideanLin h)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hP := (isLDPMechanism_iff.mp hP_ldp).1
  let B := freqReparamMat P
  let _ := (freqReparamMat_posDef hd hε hP_ldp hInj).isUnit.invertible
  let h_orig := B⁻¹.toEuclideanLin h
  have hbar : sBar h_orig = sBar h := freqSBar_reparam hd hε hP_ldp hInj h
  have hproj_orig : tangentProj h_orig = B⁻¹ *ᵥ h.ofLp - sBar h • allOnesVec d := by
    ext x
    rw [tangentProj_def, hbar]
    dsimp only [h_orig, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [allOnesVec_apply, mul_one, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) B⁻¹ h,
      Matrix.toEuclideanCLM_apply_apply, Matrix.mulVec_apply_eq_sum]
  have hB_mul : B *ᵥ tangentProj h_orig = tangentProj h := by
    rw [hproj_orig, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible,
      Matrix.one_mulVec, Matrix.mulVec_smul, freqReparamMat_mulVec_allOnes hP]
    ext x; simp [tangentProj_def, allOnesVec_apply]
  have hsum_t : ∑ x : Fin d, tangentProj h_orig x = 0 := by
    simp only [tangentProj_def, sBar_def, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne']; ring
  have hJ_t : allOnesMat d d *ᵥ tangentProj h_orig = 0 := by
    ext x; simpa [Matrix.mulVec, dotProduct, allOnesMat_apply] using hsum_t
  change tangentProj h =
    tangentProj h_orig - (1 / (d : ℝ)) • (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) *ᵥ
      tangentProj h_orig)
  rw [← hB_mul]
  dsimp only [B]
  rw [freqReparamMat_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, hJ_t, smul_zero, add_zero]

/-- Local asymptotic normality of the reparameterized joint experiment `freqLanMeas` at `0` with
scaling rate `√n`, score `freqLanScore P δ`, log-likelihood ratio `freqLanLLR P δ`, and Fisher
information matrix `freqReparamFisher P δ`. -/
theorem hasLAN_freqSimplex {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (hInj : Function.Injective P.mulVec)
    {δ : ℝ} (hδ : 0 < δ) :
    HasLAN atTop (freqLanMeas hd hP hδ) 0 (fun n : ℕ ↦ √(n : ℝ))
      (freqLanScore P δ) (freqLanLLR P δ) (freqReparamFisher P δ) := by
  let M := (freqReparamMat P)⁻¹
  let hLAN0 := hasLAN_simplex hd hP hInj hδ
  have hMs : M.IsSymm := freqReparamMat_inv_isSymm P
  have hM_conj : Mᴴ = M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hMs.eq
  have hF_eq : M * freqPerturbedFisher P δ * Mᵀ = freqReparamFisher P δ := by
    rw [hMs.eq]; rfl
  have hI_psd : (freqReparamFisher P δ).PosSemidef := by
    rw [← hF_eq, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hLAN0.posSemidef.mul_mul_conjTranspose_same M
  have hmeas_eq (n : ℕ) (s : EuclideanSpace ℝ (Fin d)) :
      freqLanMeas hd hP hδ n s = lanMeas hd hP hδ n (M.toEuclideanLin s) := by
    rw [freqLanMeas_def]; rfl
  have hmeas0 (n : ℕ) : freqLanMeas hd hP hδ n 0 = lanMeas hd hP hδ n 0 := by
    rw [hmeas_eq, map_zero]
  have hmeas_loc (n : ℕ) (h : EuclideanSpace ℝ (Fin d)) :
      freqLanMeas hd hP hδ n (0 + (√(n : ℝ))⁻¹ • h) =
        lanMeas hd hP hδ n (0 + (√(n : ℝ))⁻¹ • M.toEuclideanLin h) := by
    rw [hmeas_eq, map_add, map_zero, map_smul]
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hT_score (n : ℕ) (ω : Fin n → Fin m' × Bool) :
      freqLanScore P δ n ω = T (lanScore P δ n ω) := by
    rw [freqLanScore]; exact (Matrix.toEuclideanCLM_apply M (lanScore P δ n ω)).symm
  have hT_dist : TendstoInDistribution (freqLanScore P δ) atTop T
      (fun n ↦ freqLanMeas hd hP hδ n 0) (multivariateGaussian 0 (freqPerturbedFisher P δ)) := by
    have hfun : freqLanScore P δ = fun n ω ↦ T (lanScore P δ n ω) :=
      funext fun n ↦ funext (hT_score n)
    rw [hfun]; simp_rw [hmeas0]
    exact hLAN0.tendstoInDistribution_id.continuous_comp T.continuous
  have hT_law : HasLaw T (multivariateGaussian 0 (freqReparamFisher P δ))
      (multivariateGaussian 0 (freqPerturbedFisher P δ)) := by
    refine ⟨T.continuous.measurable.aemeasurable, ?_⟩
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) hLAN0.posSemidef M 0
    simp only [add_zero, map_zero, hF_eq] at haff
    have hcoe : (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        fun x ↦ M.toEuclideanLin x := funext fun x ↦ Matrix.toEuclideanCLM_apply M x
    rwa [hcoe]
  refine HasLAN.of_tendstoInDistribution hI_psd hLAN0.eventually_pos hLAN0.tendsto_rate
    hT_dist hT_law (fun _ _ ↦ (measurable_of_finite _).aemeasurable)
    (fun _ _ ↦ (measurable_of_finite _).aemeasurable) ?_ ?_ ?_
  · intro h
    filter_upwards [hLAN0.eventually_ac (M.toEuclideanLin h)] with n hn
    rwa [hmeas_loc, hmeas0]
  · intro h
    filter_upwards [hLAN0.eventually_rnDeriv (M.toEuclideanLin h)] with n hn
    rw [hmeas_loc, hmeas0]
    simpa [freqLanLLR, M] using hn
  · intro h η hη
    have hinner (n : ℕ) (ω : Fin n → Fin m' × Bool) :
        ⟪h, freqLanScore P δ n ω⟫ = ⟪M.toEuclideanLin h, lanScore P δ n ω⟫ := by
      rw [hT_score n ω, ← T.adjoint_inner_left, show T = Matrix.toEuclideanCLM (𝕜 := ℝ) M from rfl,
        Matrix.adjoint_toEuclideanCLM, hM_conj, Matrix.toEuclideanCLM_apply, real_inner_comm]
    have hquad : ⟪h, (freqReparamFisher P δ).toEuclideanLin h⟫ =
        ⟪M.toEuclideanLin h, (freqPerturbedFisher P δ).toEuclideanLin (M.toEuclideanLin h)⟫ := by
      rw [Matrix.inner_toEuclideanLin_toEuclideanLin, hM_conj]
      rfl
    simpa [hmeas0, freqLanLLR, M, hinner,
      hquad] using hLAN0.tendsto_remainder (M.toEuclideanLin h) hη

end FreqReparamLANModel

end Papers.arxiv_2603_11523

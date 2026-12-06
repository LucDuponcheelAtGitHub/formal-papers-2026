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

public import PaperLib.Probability.Concentration.MatrixBrascampLieb.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2609_16100.Interpolation
public import Papers.arxiv_2609_16100.Parameters
public import Papers.arxiv_2609_16100.SmoothApproximation
public import Papers.arxiv_2609_16100.SmoothRegularization
public import Papers.arxiv_2609_16100.TiltedDensity

import PaperLib.Probability.Concentration.MatrixBrascampLieb.CorderoErausquin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Matrix
import Papers.arxiv_2609_16100.AnalyticCutoff
import Papers.arxiv_2609_16100.Barrier
import Papers.arxiv_2609_16100.BarrierParams
import Papers.arxiv_2609_16100.RegCurvature
import Papers.arxiv_2609_16100.SmoothWeight
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Regularized Matrix-Weighted Poincaré Inequality on the Tilted Barrier Measure

Three-stage dominated-convergence limit from Cordero-Erausquin's $\mathbb{R}^n$ matrix-weighted
Poincaré inequality on `regMatrixWeight` to the tilted Gaussian barrier measure `tiltedMeasure`.

## Main declarations

- `Papers.«arxiv-2609.16100».regularized_poincare_tiltedMeasure`: matrix-weighted Poincaré
  inequality on `tiltedMeasure` deduced from Cordero-Erausquin's theorem via global smooth
  convex-barrier regularization and dominated convergence.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2609_16100

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev eVec {n : ℕ} (i : Fin n) : Euc n := EuclideanSpace.single i 1
private abbrev qFn (N : ℕ) (b α r : ℝ) {n d : ℕ} (A : Fin n → Mat d) (s : ℝ) : Euc n → ℝ :=
  fun y ↦ taylorBarrierPotential N b α (s • rescaledMatrix r A y)

private def conjTransposeCLM (d : ℕ) : Mat d →L[ℝ] Mat d :=
  let lm : Mat d →ₗ[ℝ] Mat d :=
    { toFun := fun M ↦ Mᴴ
      map_add' := fun M N ↦ Matrix.conjTranspose_add M N
      map_smul' := fun c M ↦ by simp }
  { toLinearMap := lm, cont := LinearMap.continuous_of_finiteDimensional lm }

@[simp]
private lemma conjTransposeCLM_apply (d : ℕ) (M : Mat d) : conjTransposeCLM d M = Mᴴ := rfl

private def quadCLM (d : ℕ) (u : Fin d → ℝ) : Mat d →L[ℝ] ℝ :=
  let lm : Mat d →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ u ⬝ᵥ (M *ᵥ u)
      map_add' := fun A B ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  { toLinearMap := lm, cont := LinearMap.continuous_of_finiteDimensional lm }

@[simp]
private lemma quadCLM_apply (d : ℕ) (u : Fin d → ℝ) (M : Mat d) :
    quadCLM d u M = u ⬝ᵥ (M *ᵥ u) := rfl

private lemma norm_mulVec_le_card {d : ℕ} (M : Mat d) (v : Fin d → ℝ) :
    ‖M *ᵥ v‖ ≤ (d : ℝ) * ‖M‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a ↦ ?_
  calc ‖(M *ᵥ v) a‖ = |∑ b : Fin d, M a b * v b| := rfl
    _ ≤ ∑ b : Fin d, |M a b * v b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Fin d, ‖M‖ * ‖v‖ := Finset.sum_le_sum fun b _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (Matrix.norm_apply_le_l2_opNorm M a b) (norm_le_pi_norm v b)
          (abs_nonneg _) (norm_nonneg _)
    _ = (d : ℝ) * ‖M‖ * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma abs_dotProduct_mulVec_le_card {d : ℕ} (M : Mat d) (v : Fin d → ℝ) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ (d : ℝ) ^ 2 * ‖M‖ * ‖v‖ ^ 2 := by
  have h1 : |v ⬝ᵥ (M *ᵥ v)| ≤ ∑ a : Fin d, |v a * (M *ᵥ v) a| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ a : Fin d, |v a * (M *ᵥ v) a| ≤ ∑ _a : Fin d, ‖v‖ * ‖M *ᵥ v‖ :=
    Finset.sum_le_sum fun a _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm v a) (norm_le_pi_norm (M *ᵥ v) a)
        (abs_nonneg _) (norm_nonneg _)
  have h3 : ∑ _a : Fin d, ‖v‖ * ‖M *ᵥ v‖ = (d : ℝ) * ‖v‖ * ‖M *ᵥ v‖ := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have h4 := (h1.trans h2).trans_eq h3
  have h5 : (d : ℝ) * ‖v‖ * ‖M *ᵥ v‖ ≤ (d : ℝ) * ‖v‖ * ((d : ℝ) * ‖M‖ * ‖v‖) :=
    mul_le_mul_of_nonneg_left (norm_mulVec_le_card M v) (by positivity)
  calc |v ⬝ᵥ (M *ᵥ v)| ≤ (d : ℝ) * ‖v‖ * ((d : ℝ) * ‖M‖ * ‖v‖) := h4.trans h5
    _ = (d : ℝ) ^ 2 * ‖M‖ * ‖v‖ ^ 2 := by ring

private lemma continuousAt_matrix_inv_of_posDef {d : ℕ} {M : Mat d} (hM : M.PosDef) :
    ContinuousAt (Inv.inv : Mat d → Mat d) M := by
  have hunit : IsUnit M :=
    (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hring : ContinuousAt Ring.inverse M := by
    simpa [hunit.unit_spec] using (contDiffAt_ringInverse (n := ⊤) ℝ hunit.unit).continuousAt
  exact hring.congr (Filter.Eventually.of_forall fun A ↦ (Matrix.nonsing_inv_eq_ringInverse A).symm)

private lemma posDef_integral_of_posSemidef_of_open {n d : ℕ}
    (M : Euc n → Mat d) (Ω : Set (Euc n))
    (hM_int : Integrable M volume) (hM_psd : ∀ g, (M g).PosSemidef)
    (hΩ_ne : Ω.Nonempty) (hΩ_open : IsOpen Ω)
    (hM_cont : ContinuousOn M Ω) (hM_pos : ∀ g ∈ Ω, (M g).PosDef) :
    (∫ g, M g).PosDef := by
  have hHerm : (∫ g, M g).IsHermitian := by
    have hc := (conjTransposeCLM d).integral_comp_comm hM_int
    simp only [conjTransposeCLM_apply] at hc
    rw [Matrix.IsHermitian, ← hc]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ (hM_psd g).isHermitian)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  let φ : Euc n → ℝ := fun g ↦ x ⬝ᵥ (M g *ᵥ x)
  have hφ_int : Integrable φ volume := (quadCLM d x).integrable_comp hM_int
  have hcomm : star x ⬝ᵥ ((∫ g, M g) *ᵥ x) = ∫ g, φ g := by
    simpa [φ] using ((quadCLM d x).integral_comp_comm hM_int).symm
  rw [hcomm, ← integral_add_compl hΩ_open.measurableSet hφ_int]
  have hZΩ : (matrixWeightTotal M Ω).PosDef :=
    posDef_matrixWeightTotal M Ω hΩ_ne hΩ_open hM_cont hM_int.integrableOn hM_pos
  have hpos_Ω : 0 < ∫ g in Ω, φ g := by
    have hcommΩ := (quadCLM d x).integral_comp_comm (hM_int.integrableOn (s := Ω))
    simp only [quadCLM_apply, ← matrixWeightTotal_def] at hcommΩ
    change 0 < ∫ g in Ω, x ⬝ᵥ (M g *ᵥ x)
    rw [hcommΩ]
    simpa using hZΩ.dotProduct_mulVec_pos hx
  have hnn_Ωc : 0 ≤ ∫ g in Ωᶜ, φ g :=
    setIntegral_nonneg hΩ_open.measurableSet.compl fun g _ ↦ by
      simpa [φ] using (hM_psd g).dotProduct_mulVec_nonneg x
  linarith

private lemma poincare_limit_of_tendsto {n d : ℕ}
    {M_seq : ℕ → Euc n → Mat d} {M_lim : Euc n → Mat d}
    (hM_meas : ∀ m, AEStronglyMeasurable (M_seq m) volume)
    (hM_tendsto : ∀ g, Tendsto (fun m ↦ M_seq m g) atTop (𝓝 (M_lim g)))
    {C_M : ℝ} (hC_M : 0 ≤ C_M)
    (hM_bd : ∀ m g, ‖M_seq m g‖ ≤ C_M * Real.exp (-‖g‖ ^ 2 / 2))
    (hZ_posDef : (∫ g, M_lim g).PosDef)
    {c_seq : ℕ → ℝ} {c_lim : ℝ} (hc_tendsto : Tendsto c_seq atTop (𝓝 c_lim))
    {f : Euc n → Fin d → ℝ} (hf_diff : ContDiff ℝ 1 f)
    {Cf : ℝ} (hCf : 0 ≤ Cf) (hf_bd : ∀ g, ‖f g‖ ≤ Cf * (1 + ‖g‖ ^ 2))
    {Cg : ℝ} (hgrad_bd : ∀ g i, ‖fderiv ℝ f g (eVec i)‖ ≤ Cg * (1 + ‖g‖))
    (hineq : ∀ m,
      (∫ g, f g ⬝ᵥ (M_seq m g *ᵥ f g)) -
          ((∫ g, M_seq m g)⁻¹ *ᵥ ∫ g, M_seq m g *ᵥ f g) ⬝ᵥ
            ((∫ g, M_seq m g) *ᵥ ((∫ g, M_seq m g)⁻¹ *ᵥ ∫ g, M_seq m g *ᵥ f g)) ≤
        c_seq m * ∫ g, ∑ i : Fin n,
          fderiv ℝ f g (eVec i) ⬝ᵥ (M_seq m g *ᵥ fderiv ℝ f g (eVec i))) :
    (∫ g, f g ⬝ᵥ (M_lim g *ᵥ f g)) -
        ((∫ g, M_lim g)⁻¹ *ᵥ ∫ g, M_lim g *ᵥ f g) ⬝ᵥ
          ((∫ g, M_lim g) *ᵥ ((∫ g, M_lim g)⁻¹ *ᵥ ∫ g, M_lim g *ᵥ f g)) ≤
      c_lim * ∫ g, ∑ i : Fin n,
        fderiv ℝ f g (eVec i) ⬝ᵥ (M_lim g *ᵥ fderiv ℝ f g (eVec i)) := by
  let polyExp : Euc n → ℝ := fun g ↦ (1 + ‖g‖ ^ 4) * Real.exp (-‖g‖ ^ 2 / 2)
  have hpoly_int : Integrable polyExp volume := integrable_poly_mul_exp_neg_half_norm_sq n
  have hZ_lim : Tendsto (fun m ↦ ∫ g, M_seq m g) atTop (𝓝 (∫ g, M_lim g)) := by
    refine tendsto_integral_of_dominated_convergence (fun g ↦ C_M * polyExp g) hM_meas
      (hpoly_int.const_mul C_M) (fun m ↦ Filter.Eventually.of_forall fun g ↦ ?_)
      (Filter.Eventually.of_forall hM_tendsto)
    calc ‖M_seq m g‖ ≤ C_M * Real.exp (-‖g‖ ^ 2 / 2) := hM_bd m g
      _ ≤ C_M * polyExp g := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_right (by positivity))) hC_M
  have hf_cont : Continuous f := hf_diff.continuous
  have hmulVec_cont : Continuous (fun p : Mat d × (Fin d → ℝ) ↦ p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hdot_cont : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1 ⬝ᵥ p.2) :=
    continuous_fst.dotProduct continuous_snd
  have hV_lim : Tendsto (fun m ↦ ∫ g, M_seq m g *ᵥ f g) atTop (𝓝 (∫ g, M_lim g *ᵥ f g)) := by
    let C_V : ℝ := 2 * (d : ℝ) * C_M * Cf
    refine tendsto_integral_of_dominated_convergence (fun g ↦ C_V * polyExp g)
      (fun m ↦ hmulVec_cont.comp_aestronglyMeasurable
        ((hM_meas m).prodMk hf_cont.aestronglyMeasurable))
      (hpoly_int.const_mul C_V) (fun m ↦ Filter.Eventually.of_forall fun g ↦ ?_)
      (Filter.Eventually.of_forall fun g ↦
        hmulVec_cont.continuousAt.tendsto.comp ((hM_tendsto g).prodMk_nhds tendsto_const_nhds))
    have h1x2 : 1 + ‖g‖ ^ 2 ≤ 2 * (1 + ‖g‖ ^ 4) := by
      nlinarith [sq_nonneg (1 - ‖g‖ ^ 2), sq_nonneg ‖g‖]
    calc ‖M_seq m g *ᵥ f g‖ ≤ (d : ℝ) * ‖M_seq m g‖ * ‖f g‖ := norm_mulVec_le_card _ _
      _ ≤ (d : ℝ) * (C_M * Real.exp (-‖g‖ ^ 2 / 2)) * (Cf * (1 + ‖g‖ ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hM_bd m g) (Nat.cast_nonneg d)) (hf_bd g)
            (norm_nonneg _) (by positivity)
      _ ≤ (d : ℝ) * (C_M * Real.exp (-‖g‖ ^ 2 / 2)) * (Cf * (2 * (1 + ‖g‖ ^ 4))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1x2 hCf) (by positivity)
      _ = C_V * polyExp g := by dsimp [C_V, polyExp]; ring
  have hQ_lim : Tendsto (fun m ↦ ∫ g, f g ⬝ᵥ (M_seq m g *ᵥ f g)) atTop
      (𝓝 (∫ g, f g ⬝ᵥ (M_lim g *ᵥ f g))) := by
    let C_Q : ℝ := 2 * (d : ℝ) ^ 2 * C_M * Cf ^ 2
    refine tendsto_integral_of_dominated_convergence (fun g ↦ C_Q * polyExp g)
      (fun m ↦ hdot_cont.comp_aestronglyMeasurable
        (hf_cont.aestronglyMeasurable.prodMk
          (hmulVec_cont.comp_aestronglyMeasurable
            ((hM_meas m).prodMk hf_cont.aestronglyMeasurable))))
      (hpoly_int.const_mul C_Q) (fun m ↦ Filter.Eventually.of_forall fun g ↦ ?_)
      (Filter.Eventually.of_forall fun g ↦
        hdot_cont.continuousAt.tendsto.comp
          (tendsto_const_nhds.prodMk_nhds
            (hmulVec_cont.continuousAt.tendsto.comp
              ((hM_tendsto g).prodMk_nhds tendsto_const_nhds))))
    have h1x2 : (1 + ‖g‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖g‖ ^ 4) := by
      nlinarith [sq_nonneg (1 - ‖g‖ ^ 2)]
    have hf_sq : ‖f g‖ ^ 2 ≤ Cf ^ 2 * (2 * (1 + ‖g‖ ^ 4)) := calc
      ‖f g‖ ^ 2 ≤ (Cf * (1 + ‖g‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hf_bd g) 2
      _ = Cf ^ 2 * (1 + ‖g‖ ^ 2) ^ 2 := mul_pow _ _ 2
      _ ≤ Cf ^ 2 * (2 * (1 + ‖g‖ ^ 4)) := mul_le_mul_of_nonneg_left h1x2 (sq_nonneg Cf)
    rw [Real.norm_eq_abs]
    calc |f g ⬝ᵥ (M_seq m g *ᵥ f g)|
        ≤ (d : ℝ) ^ 2 * ‖M_seq m g‖ * ‖f g‖ ^ 2 := abs_dotProduct_mulVec_le_card _ _
      _ ≤ (d : ℝ) ^ 2 * (C_M * Real.exp (-‖g‖ ^ 2 / 2)) * (Cf ^ 2 * (2 * (1 + ‖g‖ ^ 4))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hM_bd m g) (by positivity)) hf_sq
            (sq_nonneg _) (by positivity)
      _ = C_Q * polyExp g := by dsimp [C_Q, polyExp]; ring
  have hgrad_cont : ∀ i : Fin n, Continuous (fun g ↦ fderiv ℝ f g (eVec i)) := fun i ↦
    (ContinuousLinearMap.apply ℝ (Fin d → ℝ) (eVec i)).continuous.comp
      (hf_diff.continuous_fderiv one_ne_zero)
  have hD_lim : Tendsto (fun m ↦ ∫ g, ∑ i : Fin n,
        fderiv ℝ f g (eVec i) ⬝ᵥ (M_seq m g *ᵥ fderiv ℝ f g (eVec i))) atTop
      (𝓝 (∫ g, ∑ i : Fin n,
        fderiv ℝ f g (eVec i) ⬝ᵥ (M_lim g *ᵥ fderiv ℝ f g (eVec i)))) := by
    let C_D : ℝ := (n : ℝ) * (4 * (d : ℝ) ^ 2 * C_M * Cg ^ 2)
    refine tendsto_integral_of_dominated_convergence (fun g ↦ C_D * polyExp g)
      (fun m ↦ Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        hdot_cont.comp_aestronglyMeasurable
          ((hgrad_cont i).aestronglyMeasurable.prodMk
            (hmulVec_cont.comp_aestronglyMeasurable
              ((hM_meas m).prodMk (hgrad_cont i).aestronglyMeasurable))))
      (hpoly_int.const_mul C_D) (fun m ↦ Filter.Eventually.of_forall fun g ↦ ?_)
      (Filter.Eventually.of_forall fun g ↦ by
        let ψ : Mat d →L[ℝ] ℝ := ∑ i : Fin n, quadCLM d (fderiv ℝ f g (eVec i))
        have h : Tendsto (fun m ↦ ψ (M_seq m g)) atTop (𝓝 (ψ (M_lim g))) :=
          ψ.continuous.continuousAt.tendsto.comp (hM_tendsto g)
        simp only [ψ, sum_apply, quadCLM_apply] at h
        exact h)
    have h1x : (1 + ‖g‖) ^ 2 ≤ 4 * (1 + ‖g‖ ^ 4) := by
      nlinarith [sq_nonneg (1 - ‖g‖), sq_nonneg (1 - ‖g‖ ^ 2)]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin n, ‖fderiv ℝ f g (eVec i) ⬝ᵥ (M_seq m g *ᵥ fderiv ℝ f g (eVec i))‖
        ≤ ∑ _i : Fin n, (4 * (d : ℝ) ^ 2 * C_M * Cg ^ 2) * polyExp g := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hgi : ‖fderiv ℝ f g (eVec i)‖ ^ 2 ≤ Cg ^ 2 * (4 * (1 + ‖g‖ ^ 4)) := calc
            ‖fderiv ℝ f g (eVec i)‖ ^ 2
                ≤ (Cg * (1 + ‖g‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgrad_bd g i) 2
            _ = Cg ^ 2 * (1 + ‖g‖) ^ 2 := mul_pow _ _ 2
            _ ≤ Cg ^ 2 * (4 * (1 + ‖g‖ ^ 4)) := mul_le_mul_of_nonneg_left h1x (sq_nonneg Cg)
          rw [Real.norm_eq_abs]
          calc |fderiv ℝ f g (eVec i) ⬝ᵥ (M_seq m g *ᵥ fderiv ℝ f g (eVec i))|
              ≤ (d : ℝ) ^ 2 * ‖M_seq m g‖ * ‖fderiv ℝ f g (eVec i)‖ ^ 2 :=
                abs_dotProduct_mulVec_le_card _ _
            _ ≤ (d : ℝ) ^ 2 * (C_M * Real.exp (-‖g‖ ^ 2 / 2)) *
                  (Cg ^ 2 * (4 * (1 + ‖g‖ ^ 4))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hM_bd m g) (by positivity)) hgi
                  (sq_nonneg _) (by positivity)
            _ = (4 * (d : ℝ) ^ 2 * C_M * Cg ^ 2) * polyExp g := by dsimp [polyExp]; ring
      _ = C_D * polyExp g := by simp [C_D, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hInv_lim : Tendsto (fun m ↦ (∫ g, M_seq m g)⁻¹) atTop (𝓝 (∫ g, M_lim g)⁻¹) :=
    (continuousAt_matrix_inv_of_posDef hZ_posDef).tendsto.comp hZ_lim
  have hmean_lim : Tendsto (fun m ↦ (∫ g, M_seq m g)⁻¹ *ᵥ ∫ g, M_seq m g *ᵥ f g) atTop
      (𝓝 ((∫ g, M_lim g)⁻¹ *ᵥ ∫ g, M_lim g *ᵥ f g)) :=
    hmulVec_cont.continuousAt.tendsto.comp (hInv_lim.prodMk_nhds hV_lim)
  have hZmean_lim : Tendsto (fun m ↦ (∫ g, M_seq m g) *ᵥ
        ((∫ g, M_seq m g)⁻¹ *ᵥ ∫ g, M_seq m g *ᵥ f g)) atTop
      (𝓝 ((∫ g, M_lim g) *ᵥ ((∫ g, M_lim g)⁻¹ *ᵥ ∫ g, M_lim g *ᵥ f g))) :=
    hmulVec_cont.continuousAt.tendsto.comp (hZ_lim.prodMk_nhds hmean_lim)
  have hquadmean_lim : Tendsto (fun m ↦
        ((∫ g, M_seq m g)⁻¹ *ᵥ ∫ g, M_seq m g *ᵥ f g) ⬝ᵥ
          ((∫ g, M_seq m g) *ᵥ ((∫ g, M_seq m g)⁻¹ *ᵥ ∫ g, M_seq m g *ᵥ f g))) atTop
      (𝓝 (((∫ g, M_lim g)⁻¹ *ᵥ ∫ g, M_lim g *ᵥ f g) ⬝ᵥ
        ((∫ g, M_lim g) *ᵥ ((∫ g, M_lim g)⁻¹ *ᵥ ∫ g, M_lim g *ᵥ f g)))) :=
    hdot_cont.continuousAt.tendsto.comp (hmean_lim.prodMk_nhds hZmean_lim)
  have hLHS_lim := hQ_lim.sub hquadmean_lim
  have hRHS_lim := hc_tendsto.mul hD_lim
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Filter.Eventually.of_forall hineq)

private lemma exists_regSeq_step {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L)
    {A : Fin n → Mat d} (s : ℝ)
    (hcurv_reg : ∀ {qstar a a' b₁ b₂ ε : ℝ} {N : ℕ},
      0 < qstar → qstar < 1 → 0 < a → a < a' → b₁ = a' + 1 → b₂ = b₁ + 1 → 1 ≤ N → 0 < ε →
      (∀ {Y : Mat d}, Y.IsHermitian →
        taylorBarrierPotential N (bParam L d n) (alphaParam L d n) Y ≤ b₂ → ‖Y‖ ≤ qstar) →
      alphaParam L d n * (4 * ((N : ℝ) + 1) * qstar ^ (2 * N) / (1 - qstar ^ 2) ^ 2) *
        (d : ℝ) * ((n : ℝ) * s ^ 2 / (partialRadius L d n) ^ 2) ≤ ε / 2 →
      ∃ γ₀ : ℝ, 2 ≤ γ₀ ∧
        Real.exp (-(γ₀ / 2)) * √((b₁ + 1) / bParam L d n) ≤ qstar ∧
        ∀ {γ : ℝ}, γ₀ ≤ γ →
          ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {K : ℝ}, K₀ ≤ K → ∀ {β : ℝ}, 0 < β →
            ∀ g : Euc n,
              (1 / 2 - ε) • ProbabilityTheory.matrixBlockMetric
                (regMatrixWeight a β b₁ γ K N (bParam L d n) (alphaParam L d n)
                  (partialRadius L d n) A s) g ≤
                ProbabilityTheory.matrixCurvature
                  (regMatrixWeight a β b₁ γ K N (bParam L d n) (alphaParam L d n)
                    (partialRadius L d n) A s) g)
    (m : ℕ) :
    let q₀ : ℝ := 1 - 1 / ((m : ℝ) + 2)
    let δ : ℝ := 1 / ((m : ℝ) + 2)
    let ε : ℝ := 1 / (2 * ((m : ℝ) + 3))
    ∃ (qstar a a' b₁ b₂ γ K β : ℝ) (N : ℕ),
      0 < qstar ∧ qstar < 1 ∧ q₀ < qstar ∧
      0 < a ∧ a < a' ∧ b₁ = a' + 1 ∧ b₂ = b₁ + 1 ∧ 1 ≤ N ∧
      2 ≤ γ ∧ (m : ℝ) ≤ γ ∧
      Real.exp (-(γ / 2)) * √((b₁ + 1) / bParam L d n) ≤ qstar ∧
      0 ≤ K ∧ (m : ℝ) ≤ K ∧ (1 - qstar)⁻¹ ≤ K ∧
      0 < β ∧ K * (Real.log 2 / β) ≤ 1 / ((m : ℝ) + 2) ∧
      (∀ {Y : Mat d}, Y.IsHermitian → ‖Y‖ ≤ q₀ →
        taylorBarrierPotential N (bParam L d n) (alphaParam L d n) Y ≤ a) ∧
      (∀ {Y : Mat d}, Y.IsHermitian →
        taylorBarrierPotential N (bParam L d n) (alphaParam L d n) Y ≤ b₂ → ‖Y‖ ≤ qstar) ∧
      (∀ {Y : Mat d}, Y.IsHermitian → ‖Y‖ ≤ qstar →
        0 ≤ barrierPotential (bParam L d n) (alphaParam L d n) Y -
          taylorBarrierPotential N (bParam L d n) (alphaParam L d n) Y ∧
        barrierPotential (bParam L d n) (alphaParam L d n) Y -
          taylorBarrierPotential N (bParam L d n) (alphaParam L d n) Y ≤ δ) ∧
      ∀ g : Euc n,
        (1 / 2 - ε) • ProbabilityTheory.matrixBlockMetric
          (regMatrixWeight a β b₁ γ K N (bParam L d n) (alphaParam L d n)
            (partialRadius L d n) A s) g ≤
          ProbabilityTheory.matrixCurvature
            (regMatrixWeight a β b₁ γ K N (bParam L d n) (alphaParam L d n)
              (partialRadius L d n) A s) g := by
  intro q₀ δ ε
  have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hinv_le : 1 / ((m : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm2
  have hq₀0 : 0 < q₀ := by dsimp [q₀]; linarith
  have hq₀1 : q₀ < 1 := by
    have hpos : 0 < 1 / ((m : ℝ) + 2) := by positivity
    dsimp [q₀]; linarith
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨qstar, a, a', b₁, b₂, N, hq₀_qstar, hqstar1, ha0, haa', hb₁, hb₂, hN1,
    hupper, hcontain, hval_err, hhess_err⟩ :=
    exists_taylor_cutoff_params hn hnd hL (s := s) hq₀0 hq₀1 hδ0 (div_pos hε0 two_pos)
  have hqstar0 : 0 < qstar := hq₀0.trans hq₀_qstar
  obtain ⟨γ₀, hγ₀2, hγ₀_conf, hγ₀_K⟩ :=
    hcurv_reg hqstar0 hqstar1 ha0 haa' hb₁ hb₂ hN1 hε0 hcontain hhess_err
  let γ : ℝ := max γ₀ (m : ℝ)
  have hγ₀γ : γ₀ ≤ γ := le_max_left _ _
  have hγ2 : 2 ≤ γ := hγ₀2.trans hγ₀γ
  have hmγ : (m : ℝ) ≤ γ := le_max_right _ _
  have hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / bParam L d n) ≤ qstar := calc
    Real.exp (-(γ / 2)) * √((b₁ + 1) / bParam L d n)
        ≤ Real.exp (-(γ₀ / 2)) * √((b₁ + 1) / bParam L d n) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _)
    _ ≤ qstar := hγ₀_conf
  obtain ⟨K₀, hK₀0, hK₀_curv⟩ := hγ₀_K hγ₀γ
  let K : ℝ := max K₀ ((m : ℝ) + (1 - qstar)⁻¹)
  have hK₀K : K₀ ≤ K := le_max_left _ _
  have hinv_pos : 0 < (1 - qstar)⁻¹ := inv_pos.mpr (sub_pos.mpr hqstar1)
  have hK0 : 0 ≤ K := hK₀0.trans hK₀K
  have hmK : (m : ℝ) ≤ K :=
    le_trans (le_add_of_nonneg_right hinv_pos.le) (le_max_right _ _)
  have hinvK : (1 - qstar)⁻¹ ≤ K :=
    le_trans (le_add_of_nonneg_left (Nat.cast_nonneg m)) (le_max_right _ _)
  let β : ℝ := max 1 (K * Real.log 2 * ((m : ℝ) + 2))
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hβ_bound : K * (Real.log 2 / β) ≤ 1 / ((m : ℝ) + 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hβ0 (by positivity)]
    linarith [le_max_right (1 : ℝ) (K * Real.log 2 * ((m : ℝ) + 2))]
  refine ⟨qstar, a, a', b₁, b₂, γ, K, β, N, hqstar0, hqstar1, hq₀_qstar, ha0, haa', hb₁, hb₂,
    hN1, hγ2, hmγ, hγ_conf, hK0, hmK, hinvK, hβ0, hβ_bound, hupper, hcontain, hval_err,
    hK₀_curv hK₀K hβ0⟩

private lemma norm_regMatrixWeight_le_exp_neg_K_of_gt {a a' b₁ b₂ γ K β : ℝ} {N : ℕ}
    {b α r : ℝ} (hb : 0 < b) (hα : 0 ≤ α) (ha0 : 0 < a) (haa' : a < a')
    (hb₁ : b₁ = a' + 1) (hb₂ : b₂ = b₁ + 1) (hγ : 2 ≤ γ) (hK : 0 ≤ K) (hβ : 0 < β)
    {n d : ℕ} {A : Fin n → Mat d} (hA_herm : ∀ i, (A i).IsHermitian) {s qstar : ℝ}
    (hq0 : 0 < qstar) (hq1 : qstar < 1) (hinvK : (1 - qstar)⁻¹ ≤ K)
    (hcontain : ∀ {Y : Mat d}, Y.IsHermitian → taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar)
    {g : Euc n} (hg_gt : qstar < ‖s • rescaledMatrix r A g‖) :
    ‖regMatrixWeight a β b₁ γ K N b α r A s g‖ ≤ Real.exp (-K) * Real.exp (-‖g‖ ^ 2 / 2) := by
  let Y : Mat d := s • rescaledMatrix r A g
  have hY : Y.IsHermitian := (isHermitian_rescaledMatrix (r := r) hA_herm g).smul (star_trivial s)
  let q : ℝ := taylorBarrierPotential N b α Y
  have hb₁_nn : 0 ≤ b₁ := by linarith
  have hb₂_lt : b₂ < q := by
    by_contra! hle
    exact absurd (hcontain hY hle) (not_le_of_gt hg_gt)
  have h2_le : 2 ≤ q - a := by linarith
  have h2K : 2 * K ≤ K * analyticConvexRamp a β q :=
    (mul_comm 2 K).trans_le
      (mul_le_mul_of_nonneg_left (h2_le.trans (sub_le_analyticConvexRamp hβ)) hK)
  have hq_nn : 0 ≤ q := taylorBarrierPotential_nonneg hb.le hα hY
  have hres_le : ‖regResolvent b₁ γ N b α r A s g‖ ≤ (1 - qstar)⁻¹ :=
    norm_regResolvent_le hb₁_nn hb₂ hγ hb hα hA_herm hq0 hq1 hcontain hγ_conf g
  have hK_mul : K * Real.exp (-K) ≤ 1 := by
    have hK_exp : K ≤ Real.exp K := le_trans (by linarith) (Real.add_one_le_exp K)
    calc K * Real.exp (-K) ≤ Real.exp K * Real.exp (-K) :=
          mul_le_mul_of_nonneg_right hK_exp (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_split : Real.exp (-regPotential a β K N b α r A s g) =
      Real.exp (-‖g‖ ^ 2 / 2) * Real.exp (-q) * Real.exp (-(K * analyticConvexRamp a β q)) := by
    rw [regPotential_def, ← Real.exp_add, ← Real.exp_add]
    congr 1; dsimp [q, Y]; ring
  rw [regMatrixWeight_def, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hexp_split]
  calc Real.exp (-‖g‖ ^ 2 / 2) * Real.exp (-q) * Real.exp (-(K * analyticConvexRamp a β q)) *
        ‖regResolvent b₁ γ N b α r A s g‖
      ≤ Real.exp (-‖g‖ ^ 2 / 2) * 1 * Real.exp (-2 * K) * K := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq_nn)) (Real.exp_pos _).le)
          (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity))
          (hres_le.trans hinvK) (norm_nonneg _) (by positivity)
    _ = (K * Real.exp (-K)) * Real.exp (-K) * Real.exp (-‖g‖ ^ 2 / 2) := by
        rw [show -2 * K = -K + -K by ring, Real.exp_add]; ring
    _ ≤ 1 * Real.exp (-K) * Real.exp (-‖g‖ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_mul (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = Real.exp (-K) * Real.exp (-‖g‖ ^ 2 / 2) := by ring

private lemma norm_regMatrixWeight_uniform_le {a a' b₁ b₂ γ K β : ℝ} {N : ℕ}
    {b α r : ℝ} (hb : 0 < b) (hbα : b ≤ α) (hα : 1 < α)
    (ha0 : 0 < a) (haa' : a < a') (hb₁ : b₁ = a' + 1) (hb₂ : b₂ = b₁ + 1)
    (hγ : 2 ≤ γ) (hK : 0 ≤ K) (hβ : 0 < β) {n d : ℕ} {A : Fin n → Mat d}
    (hA_herm : ∀ i, (A i).IsHermitian) {s qstar : ℝ} (hq0 : 0 < qstar) (hq1 : qstar < 1)
    (hinvK : (1 - qstar)⁻¹ ≤ K)
    (hcontain : ∀ {Y : Mat d}, Y.IsHermitian → taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar)
    (hval_err : ∀ {Y : Mat d}, Y.IsHermitian → ‖Y‖ ≤ qstar →
      barrierPotential b α Y - taylorBarrierPotential N b α Y ≤ 1)
    (g : Euc n) :
    let C_M : ℝ := max (Real.exp 1 * (2 * (Real.exp (α - b) * (2 ^ (α - 1) * 2 ^ α)))) 1
    ‖regMatrixWeight a β b₁ γ K N b α r A s g‖ ≤ C_M * Real.exp (-‖g‖ ^ 2 / 2) := by
  intro C_M
  let Y : Mat d := s • rescaledMatrix r A g
  rcases le_or_gt ‖Y‖ qstar with hYq | hqY
  · have hY : Y.IsHermitian := (isHermitian_rescaledMatrix (r := r) hA_herm g).smul (star_trivial s)
    have hY1 : ‖Y‖ < 1 := hYq.trans_lt hq1
    let q : ℝ := taylorBarrierPotential N b α Y
    let χ : ℝ := analyticCutoff b₁ γ q
    have hq_exp : Real.exp (-q) ≤ Real.exp 1 * Real.exp (-barrierPotential b α Y) := by
      have h1 := hval_err hY hYq
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hramp_le : Real.exp (-(K * analyticConvexRamp a β q)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hK (analyticConvexRamp_nonneg hβ a q)))
    have hres_le : ‖regResolvent b₁ γ N b α r A s g‖ ≤ ‖(1 - Y)⁻¹‖ + ‖(1 - (-Y))⁻¹‖ := by
      rw [regResolvent_def, cutoffRescaledMatrix_def]
      exact norm_inv_one_sub_smul_le hY hY1 (analyticCutoff_nonneg b₁ γ q)
        (analyticCutoff_le_one b₁ γ q)
    let Ys : selfAdjoint (Mat d) := s • rescaledSelfAdjoint r A hA_herm g
    have hYs_lt : ‖(Ys : Mat d)‖ < 1 := hY1
    have hw_eq : Real.exp (-barrierPotential b α Y) = smoothBarrierWeight b α Ys :=
      (smoothBarrierWeight_eq_exp_neg_barrierPotential hYs_lt).symm
    have hw_neg : smoothBarrierWeight b α Ys = smoothBarrierWeight b α (-Ys) :=
      (smoothBarrierWeight_neg b α Ys).symm
    have hw_nn : 0 ≤ smoothBarrierWeight b α Ys := smoothBarrierWeight_nonneg b α Ys
    have hbd1 : ‖smoothBarrierWeight b α Ys • (1 - (Ys : Mat d))⁻¹‖ ≤
        Real.exp (α - b) * (2 ^ (α - 1) * 2 ^ α) :=
      norm_smoothBarrierWeight_smul_inv_one_sub_le hb.le hbα hα Ys
    have hbd2 : ‖smoothBarrierWeight b α (-Ys) • (1 - ((-Ys : selfAdjoint (Mat d)) : Mat d))⁻¹‖ ≤
        Real.exp (α - b) * (2 ^ (α - 1) * 2 ^ α) :=
      norm_smoothBarrierWeight_smul_inv_one_sub_le hb.le hbα hα (-Ys)
    have hprod_le : Real.exp (-barrierPotential b α Y) * ‖regResolvent b₁ γ N b α r A s g‖ ≤
        2 * (Real.exp (α - b) * (2 ^ (α - 1) * 2 ^ α)) := by
      calc Real.exp (-barrierPotential b α Y) * ‖regResolvent b₁ γ N b α r A s g‖
          ≤ smoothBarrierWeight b α Ys * (‖(1 - Y)⁻¹‖ + ‖(1 - (-Y))⁻¹‖) := by
            rw [hw_eq]; exact mul_le_mul_of_nonneg_left hres_le hw_nn
        _ = ‖smoothBarrierWeight b α Ys • (1 - (Ys : Mat d))⁻¹‖ +
              ‖smoothBarrierWeight b α (-Ys) •
                (1 - ((-Ys : selfAdjoint (Mat d)) : Mat d))⁻¹‖ := by
            rw [mul_add, norm_smul, norm_smul, Real.norm_of_nonneg hw_nn, ← hw_neg,
              Real.norm_of_nonneg hw_nn]
            rfl
        _ ≤ 2 * (Real.exp (α - b) * (2 ^ (α - 1) * 2 ^ α)) := by linarith
    have hexp_split : Real.exp (-regPotential a β K N b α r A s g) =
        Real.exp (-‖g‖ ^ 2 / 2) * Real.exp (-q) * Real.exp (-(K * analyticConvexRamp a β q)) := by
      rw [regPotential_def, ← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp [q, Y]; ring
    rw [regMatrixWeight_def, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hexp_split]
    calc Real.exp (-‖g‖ ^ 2 / 2) * Real.exp (-q) * Real.exp (-(K * analyticConvexRamp a β q)) *
          ‖regResolvent b₁ γ N b α r A s g‖
        ≤ Real.exp (-‖g‖ ^ 2 / 2) * (Real.exp 1 * Real.exp (-barrierPotential b α Y)) * 1 *
            ‖regResolvent b₁ γ N b α r A s g‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hq_exp (Real.exp_pos _).le) hramp_le
              (Real.exp_pos _).le (by positivity))
            (norm_nonneg _)
      _ = (Real.exp 1 * (Real.exp (-barrierPotential b α Y) *
            ‖regResolvent b₁ γ N b α r A s g‖)) * Real.exp (-‖g‖ ^ 2 / 2) := by ring
      _ ≤ (Real.exp 1 * (2 * (Real.exp (α - b) * (2 ^ (α - 1) * 2 ^ α)))) *
            Real.exp (-‖g‖ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le) (Real.exp_pos _).le
      _ ≤ C_M * Real.exp (-‖g‖ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hbd := norm_regMatrixWeight_le_exp_neg_K_of_gt hb (zero_le_one.trans hα.le)
      ha0 haa' hb₁ hb₂ hγ hK hβ hA_herm hq0 hq1 hinvK hcontain hγ_conf hqY
    calc ‖regMatrixWeight a β b₁ γ K N b α r A s g‖
        ≤ Real.exp (-K) * Real.exp (-‖g‖ ^ 2 / 2) := hbd
      _ ≤ 1 * Real.exp (-‖g‖ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hK))
            (Real.exp_pos _).le
      _ ≤ C_M * Real.exp (-‖g‖ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma tendsto_one_div_add_two :
    Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)

private lemma tendsto_regMatrixWeight_of_mem {b α r : ℝ} {n d : ℕ} {A : Fin n → Mat d}
    (hA_herm : ∀ i, (A i).IsHermitian) {s : ℝ}
    {a a' b₁ γ K β : ℕ → ℝ} {N : ℕ → ℕ}
    (haa' : ∀ m : ℕ, a m < a' m) (hb₁ : ∀ m : ℕ, b₁ m = a' m + 1)
    (hmγ : ∀ m : ℕ, (m : ℝ) ≤ γ m) (hγ0 : ∀ m : ℕ, 0 ≤ γ m)
    (hK0 : ∀ m : ℕ, 0 ≤ K m) (hβ0 : ∀ m : ℕ, 0 < β m)
    (hβ_bd : ∀ m : ℕ, K m * (Real.log 2 / β m) ≤ 1 / ((m : ℝ) + 2))
    (hupper : ∀ m : ℕ, ∀ {Y : Mat d}, Y.IsHermitian → ‖Y‖ ≤ 1 - 1 / ((m : ℝ) + 2) →
      taylorBarrierPotential (N m) b α Y ≤ a m)
    (hval_err : ∀ m : ℕ, ∀ {Y : Mat d}, Y.IsHermitian → ‖Y‖ ≤ 1 - 1 / ((m : ℝ) + 2) →
      0 ≤ barrierPotential b α Y - taylorBarrierPotential (N m) b α Y ∧
      barrierPotential b α Y - taylorBarrierPotential (N m) b α Y ≤ 1 / ((m : ℝ) + 2))
    {g : Euc n} (hg : g ∈ barrierDomain r A s) :
    Tendsto (fun m ↦ regMatrixWeight (a m) (β m) (b₁ m) (γ m) (K m) (N m) b α r A s g) atTop
      (𝓝 (Real.exp (-‖g‖ ^ 2 / 2 - barrierPotential b α (s • rescaledMatrix r A g)) •
        barrierResolvent r A s g)) := by
  let Y : Mat d := s • rescaledMatrix r A g
  have hY : Y.IsHermitian := (isHermitian_rescaledMatrix (r := r) hA_herm g).smul (star_trivial s)
  have hY1 : ‖Y‖ < 1 := mem_barrierDomain_iff.mp hg
  have hq₀_lim : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_two
    rwa [sub_zero] at h1
  have hev_le : ∀ᶠ (m : ℕ) in atTop, ‖Y‖ ≤ 1 - 1 / ((m : ℝ) + 2) :=
    (hq₀_lim.eventually (Ioi_mem_nhds hY1)).mono fun _ h ↦ h.le
  let qm : ℕ → ℝ := fun m ↦ taylorBarrierPotential (N m) b α Y
  have hq_lim : Tendsto qm atTop (𝓝 (barrierPotential b α Y)) := by
    have hdiff_lim : Tendsto (fun m ↦ barrierPotential b α Y - qm m) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_one_div_add_two
        (hev_le.mono fun m hm ↦ (hval_err m hY hm).1)
        (hev_le.mono fun m hm ↦ (hval_err m hY hm).2)
    have hsub : Tendsto (fun m : ℕ ↦ barrierPotential b α Y - (barrierPotential b α Y - qm m))
        atTop (𝓝 (barrierPotential b α Y - 0)) := tendsto_const_nhds.sub hdiff_lim
    rw [sub_zero] at hsub
    exact hsub.congr fun m ↦ by ring
  have hramp_lim : Tendsto (fun m ↦ K m * analyticConvexRamp (a m) (β m) (qm m)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_one_div_add_two
      (Filter.Eventually.of_forall fun m ↦
        mul_nonneg (hK0 m) (analyticConvexRamp_nonneg (hβ0 m) (a m) (qm m)))
      (hev_le.mono fun m hm ↦ (mul_le_mul_of_nonneg_left
        (analyticConvexRamp_le_of_le (hβ0 m) (hupper m hY hm)) (hK0 m)).trans (hβ_bd m))
  have hexp_lim : Tendsto (fun m ↦ Real.exp (-regPotential (a m) (β m) (K m) (N m) b α r A s g))
      atTop (𝓝 (Real.exp (-‖g‖ ^ 2 / 2 - barrierPotential b α Y))) := by
    have hpot_lim : Tendsto (fun m ↦ regPotential (a m) (β m) (K m) (N m) b α r A s g) atTop
        (𝓝 ((1 / 2 : ℝ) * ‖g‖ ^ 2 + barrierPotential b α Y + 0)) := by
      simp_rw [regPotential_def]
      exact (tendsto_const_nhds.add hq_lim).add hramp_lim
    have hneg_lim := hpot_lim.neg
    rw [show -((1 / 2 : ℝ) * ‖g‖ ^ 2 + barrierPotential b α Y + 0) =
        -‖g‖ ^ 2 / 2 - barrierPotential b α Y by ring] at hneg_lim
    exact Real.continuous_exp.continuousAt.tendsto.comp hneg_lim
  have hχ_lim : Tendsto (fun m ↦ analyticCutoff (b₁ m) (γ m) (qm m)) atTop (𝓝 1) := by
    have hexp_m : Tendsto (fun m : ℕ ↦ Real.exp (-(m : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    have h1mχ : Tendsto (fun m : ℕ ↦ 1 - analyticCutoff (b₁ m) (γ m) (qm m)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_m
        (Filter.Eventually.of_forall fun m ↦ sub_nonneg.mpr (analyticCutoff_le_one _ _ _))
        (hev_le.mono fun m hm ↦ ?_)
      have hqm_le : qm m ≤ a m := hupper m hY hm
      have haa := haa' m
      have hb₁_eq := hb₁ m
      have h1_le : 1 ≤ b₁ m - qm m := by linarith
      have hγ_le : γ m ≤ γ m * (b₁ m - qm m) := le_mul_of_one_le_right (hγ0 m) h1_le
      calc 1 - analyticCutoff (b₁ m) (γ m) (qm m)
          ≤ Real.exp (-(γ m * (b₁ m - qm m))) := one_sub_analyticCutoff_le_exp _ _ _
        _ ≤ Real.exp (-(m : ℝ)) := Real.exp_le_exp.mpr (by linarith [hmγ m])
    have hsub : Tendsto (fun m : ℕ ↦ 1 - (1 - analyticCutoff (b₁ m) (γ m) (qm m))) atTop
        (𝓝 (1 - 0)) := tendsto_const_nhds.sub h1mχ
    rw [sub_zero] at hsub
    exact hsub.congr fun m ↦ by ring
  have hres_lim : Tendsto (fun m ↦ regResolvent (b₁ m) (γ m) (N m) b α r A s g) atTop
      (𝓝 (barrierResolvent r A s g)) := by
    have hYc_lim : Tendsto (fun m ↦ 1 - cutoffRescaledMatrix (b₁ m) (γ m) (N m) b α r A s g) atTop
        (𝓝 (1 - Y)) := by
      have h1 : Tendsto (fun m ↦ 1 - analyticCutoff (b₁ m) (γ m) (qm m) • Y) atTop
          (𝓝 (1 - (1 : ℝ) • Y)) := tendsto_const_nhds.sub (hχ_lim.smul tendsto_const_nhds)
      rw [one_smul] at h1
      refine h1.congr fun m ↦ ?_
      rw [cutoffRescaledMatrix_def]
    have h1mY_pd : (1 - Y).PosDef := (posDef_one_sub_of_norm_lt_one hY hY1).1
    have hinv := (continuousAt_matrix_inv_of_posDef h1mY_pd).tendsto.comp hYc_lim
    simp_rw [regResolvent_def, barrierResolvent_apply]
    exact hinv
  simp_rw [regMatrixWeight_def]
  exact hexp_lim.smul hres_lim

private lemma tendsto_regMatrixWeight_of_notMem {b α r : ℝ} {n d : ℕ} {A : Fin n → Mat d}
    (hA_herm : ∀ i, (A i).IsHermitian) {s : ℝ} (hb : 0 < b) (hα : 0 ≤ α)
    {qstar a a' b₁ b₂ γ K β : ℕ → ℝ} {N : ℕ → ℕ}
    (hq0 : ∀ m : ℕ, 0 < qstar m) (hq1 : ∀ m : ℕ, qstar m < 1)
    (ha0 : ∀ m : ℕ, 0 < a m) (haa' : ∀ m : ℕ, a m < a' m)
    (hb₁ : ∀ m : ℕ, b₁ m = a' m + 1) (hb₂ : ∀ m : ℕ, b₂ m = b₁ m + 1)
    (hγ : ∀ m : ℕ, 2 ≤ γ m) (hK : ∀ m : ℕ, 0 ≤ K m) (hmK : ∀ m : ℕ, (m : ℝ) ≤ K m)
    (hinvK : ∀ m : ℕ, (1 - qstar m)⁻¹ ≤ K m) (hβ : ∀ m : ℕ, 0 < β m)
    (hcontain : ∀ m : ℕ, ∀ {Y : Mat d}, Y.IsHermitian →
      taylorBarrierPotential (N m) b α Y ≤ b₂ m → ‖Y‖ ≤ qstar m)
    (hγ_conf : ∀ m : ℕ, Real.exp (-(γ m / 2)) * √((b₁ m + 1) / b) ≤ qstar m)
    {g : Euc n} (hg : g ∉ barrierDomain r A s) :
    Tendsto (fun m ↦ regMatrixWeight (a m) (β m) (b₁ m) (γ m) (K m) (N m) b α r A s g) atTop
      (𝓝 0) := by
  have hge : 1 ≤ ‖s • rescaledMatrix r A g‖ := not_lt.mp (mt mem_barrierDomain_iff.mpr hg)
  have hexp_m : Tendsto (fun m : ℕ ↦ Real.exp (-(m : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_m
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
  have hgt : qstar m < ‖s • rescaledMatrix r A g‖ := (hq1 m).trans_le hge
  have hbd := norm_regMatrixWeight_le_exp_neg_K_of_gt hb hα (ha0 m) (haa' m) (hb₁ m) (hb₂ m)
    (hγ m) (hK m) (hβ m) hA_herm (hq0 m) (hq1 m) (hinvK m) (hcontain m) (hγ_conf m) hgt
  have hexp_K : Real.exp (-K m) ≤ Real.exp (-(m : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg (hmK m))
  have hexp_g : Real.exp (-‖g‖ ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      zero_le_two)
  calc ‖regMatrixWeight (a m) (β m) (b₁ m) (γ m) (K m) (N m) b α r A s g‖
      ≤ Real.exp (-K m) * Real.exp (-‖g‖ ^ 2 / 2) := hbd
    _ ≤ Real.exp (-(m : ℝ)) * 1 :=
        mul_le_mul hexp_K hexp_g (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-(m : ℝ)) := mul_one _

private lemma tilted_scale_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b α r : ℝ} {n d : ℕ} (hα : 1 < α)
    (A : Fin n → Mat d) (hA_herm : ∀ i, (A i).IsHermitian) (s : ℝ)
    (c₀ : ℝ) (F H : Euc n → E)
    (hmem : ∀ g ∈ barrierDomain r A s, tiltedDensity b α r A hA_herm s g • F g = c₀ • H g)
    (hnot : ∀ g, g ∉ barrierDomain r A s → H g = 0) :
    ∫ g, F g ∂(tiltedMeasure b α r A hA_herm s) = c₀ • ∫ g, H g := by
  let Ω := barrierDomain r A s
  have hΩ : MeasurableSet Ω := (isOpen_barrierDomain r A s).measurableSet
  rw [integral_tiltedMeasure_eq_setIntegral hα A hA_herm s F,
    setIntegral_congr_fun hΩ hmem, integral_smul, ← integral_indicator hΩ]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  by_cases hg : g ∈ Ω
  · simp [hg]
  · simp [hg, hnot g hg]

private lemma tilted_scaling_ineq {b α r : ℝ} {n d : ℕ} (hα : 1 < α)
    (A : Fin n → Mat d) (hA_herm : ∀ i, (A i).IsHermitian) (s : ℝ)
    {f : Euc n → Fin d → ℝ}
    (M_lim : Euc n → Mat d)
    (hM_mem : ∀ g ∈ barrierDomain r A s, M_lim g =
      Real.exp (-‖g‖ ^ 2 / 2 - barrierPotential b α (s • rescaledMatrix r A g)) •
        barrierResolvent r A s g)
    (hM_not : ∀ g, g ∉ barrierDomain r A s → M_lim g = 0)
    (hZ_posDef : (∫ g, M_lim g).PosDef)
    (hineq : (∫ g, f g ⬝ᵥ (M_lim g *ᵥ f g)) -
        ((∫ g, M_lim g)⁻¹ *ᵥ ∫ g, M_lim g *ᵥ f g) ⬝ᵥ
          ((∫ g, M_lim g) *ᵥ ((∫ g, M_lim g)⁻¹ *ᵥ ∫ g, M_lim g *ᵥ f g)) ≤
      2 * ∫ g, ∑ i : Fin n,
        fderiv ℝ f g (eVec i) ⬝ᵥ (M_lim g *ᵥ fderiv ℝ f g (eVec i))) :
    let S := resolventExpectation b α r A hA_herm s
    let μ := tiltedMeasure b α r A hA_herm s
    let R := barrierResolvent r A s
    let mean := S⁻¹ *ᵥ ∫ g, R g *ᵥ f g ∂μ
    (∫ g, f g ⬝ᵥ (R g *ᵥ f g) ∂μ) - mean ⬝ᵥ (S *ᵥ mean) ≤ 2 * ∫ g, ∑ i : Fin n,
      fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
        (R g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)) ∂μ := by
  classical
  intro S μ R mean
  let Ω := barrierDomain r A s
  let c₀ : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) / partitionZ b α r A hA_herm s
  have hc₀_pos : 0 < c₀ := div_pos (by positivity) (partitionZ_pos hα A hA_herm s)
  have hρ_mem : ∀ g ∈ Ω, tiltedDensity b α r A hA_herm s g • R g = c₀ • M_lim g := by
    intro g hg
    rw [tiltedDensity_apply, hM_mem g hg, smul_smul]
  have hS_eq : S = c₀ • ∫ g, M_lim g := by
    rw [show S = ∫ g, R g ∂μ from resolventExpectation_def b α r A hA_herm s]
    exact tilted_scale_integral hα A hA_herm s c₀ R M_lim hρ_mem hM_not
  have hV_eq : (∫ g, R g *ᵥ f g ∂μ) = c₀ • ∫ g, M_lim g *ᵥ f g :=
    tilted_scale_integral hα A hA_herm s c₀ (fun g ↦ R g *ᵥ f g) (fun g ↦ M_lim g *ᵥ f g)
      (fun g hg ↦ by rw [← Matrix.smul_mulVec, hρ_mem g hg, Matrix.smul_mulVec])
      (fun g hg ↦ by rw [hM_not g hg, Matrix.zero_mulVec])
  have hQ_eq : (∫ g, f g ⬝ᵥ (R g *ᵥ f g) ∂μ) = c₀ * ∫ g, f g ⬝ᵥ (M_lim g *ᵥ f g) :=
    tilted_scale_integral hα A hA_herm s c₀ (fun g ↦ f g ⬝ᵥ (R g *ᵥ f g))
      (fun g ↦ f g ⬝ᵥ (M_lim g *ᵥ f g))
      (fun g hg ↦ by
        have h1 : tiltedDensity b α r A hA_herm s g • (f g ⬝ᵥ (R g *ᵥ f g)) =
            f g ⬝ᵥ ((tiltedDensity b α r A hA_herm s g • R g) *ᵥ f g) := by
          rw [Matrix.smul_mulVec, dotProduct_smul]
        have h2 : c₀ • (f g ⬝ᵥ (M_lim g *ᵥ f g)) = f g ⬝ᵥ ((c₀ • M_lim g) *ᵥ f g) := by
          rw [Matrix.smul_mulVec, dotProduct_smul]
        rw [h1, h2, hρ_mem g hg])
      (fun g hg ↦ by rw [hM_not g hg, Matrix.zero_mulVec, dotProduct_zero])
  have hD_eq : (∫ g, ∑ i : Fin n,
        fderiv ℝ f g (eVec i) ⬝ᵥ (R g *ᵥ fderiv ℝ f g (eVec i)) ∂μ) =
      c₀ * ∫ g, ∑ i : Fin n, fderiv ℝ f g (eVec i) ⬝ᵥ (M_lim g *ᵥ fderiv ℝ f g (eVec i)) :=
    tilted_scale_integral hα A hA_herm s c₀
      (fun g ↦ ∑ i : Fin n, fderiv ℝ f g (eVec i) ⬝ᵥ (R g *ᵥ fderiv ℝ f g (eVec i)))
      (fun g ↦ ∑ i : Fin n, fderiv ℝ f g (eVec i) ⬝ᵥ (M_lim g *ᵥ fderiv ℝ f g (eVec i)))
      (fun g hg ↦ by
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : tiltedDensity b α r A hA_herm s g •
              (fderiv ℝ f g (eVec i) ⬝ᵥ (R g *ᵥ fderiv ℝ f g (eVec i))) =
            fderiv ℝ f g (eVec i) ⬝ᵥ
              ((tiltedDensity b α r A hA_herm s g • R g) *ᵥ fderiv ℝ f g (eVec i)) := by
          rw [Matrix.smul_mulVec, dotProduct_smul]
        have h2 : c₀ • (fderiv ℝ f g (eVec i) ⬝ᵥ (M_lim g *ᵥ fderiv ℝ f g (eVec i))) =
            fderiv ℝ f g (eVec i) ⬝ᵥ ((c₀ • M_lim g) *ᵥ fderiv ℝ f g (eVec i)) := by
          rw [Matrix.smul_mulVec, dotProduct_smul]
        rw [h1, h2, hρ_mem g hg])
      (fun g hg ↦ by simp [hM_not g hg])
  let Z_lim : Mat d := ∫ g, M_lim g
  let mean_lim : Fin d → ℝ := Z_lim⁻¹ *ᵥ ∫ g, M_lim g *ᵥ f g
  have hZ_unit : IsUnit Z_lim.det := isUnit_iff_ne_zero.mpr hZ_posDef.det_pos.ne'
  have hS_inv : S⁻¹ = c₀⁻¹ • Z_lim⁻¹ := Matrix.inv_eq_right_inv (by
    rw [hS_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc₀_pos.ne',
      one_smul, Matrix.mul_nonsing_inv Z_lim hZ_unit])
  have hmean_eq : mean = mean_lim := by
    dsimp only [mean, mean_lim]
    rw [hS_inv, hV_eq, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      inv_mul_cancel₀ hc₀_pos.ne', one_smul]
  have hquadmean_eq : mean ⬝ᵥ (S *ᵥ mean) = c₀ * (mean_lim ⬝ᵥ (Z_lim *ᵥ mean_lim)) := by
    rw [hmean_eq, hS_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hQ_eq, hquadmean_eq, hD_eq, ← mul_sub, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hineq hc₀_pos.le

/-- Matrix-weighted Poincaré inequality on `tiltedMeasure` deduced from Cordero-Erausquin's
$\mathbb{R}^n$ theorem via smooth global convex-barrier regularization and dominated convergence. -/
theorem regularized_poincare_tiltedMeasure
    {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    (hA_norm : ∀ i, ‖A i‖ ≤ 1) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ} (hf_diff : ContDiff ℝ 1 f)
    {Cf : ℝ} (hCf : 0 ≤ Cf) (hf_bd : ∀ g, ‖f g‖ ≤ Cf * (1 + ‖g‖ ^ 2))
    {Cg : ℝ}
    (hgrad_bd : ∀ g i, ‖fderiv ℝ f g (EuclideanSpace.single i 1)‖ ≤ Cg * (1 + ‖g‖)) :
    let r := partialRadius L d n; let b := bParam L d n; let α := alphaParam L d n
    let S := resolventExpectation b α r A hA_herm s
    let μ := tiltedMeasure b α r A hA_herm s; let R := barrierResolvent r A s
    let mean := S⁻¹ *ᵥ ∫ g, R g *ᵥ f g ∂μ
    (∫ g, f g ⬝ᵥ (R g *ᵥ f g) ∂μ) - mean ⬝ᵥ (S *ᵥ mean) ≤ 2 * ∫ g, ∑ i : Fin n,
      fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
        (R g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)) ∂μ := by
  classical
  let r := partialRadius L d n
  let b := bParam L d n
  let α := alphaParam L d n
  have hb_pos : 0 < b := bParam_pos hn hnd hL
  have hbα : b ≤ α := bParam_le_alphaParam hn hnd hL
  have hα_gt : 576 ≤ α := alphaParam_gt hn hnd hL
  have hα1 : 1 < α := by linarith
  have hα0 : 0 ≤ α := by linarith
  choose qstar a a' b₁ b₂ γ K β N hstep using fun m ↦
    exists_regSeq_step hn hnd hL s
      (fun hq0 hq1 ha0 haa' hb₁ hb₂ hN hε hcontain hhess_err ↦
        regMatrixWeight_matrixCurvature_ge hn hnd hL hA_herm hA_norm
          (abs_le.mpr ⟨by linarith, hs₁⟩) hq0 hq1 ha0 haa' hb₁ hb₂ hN hε hcontain hhess_err) m
  let M_seq : ℕ → Euc n → Mat d :=
    fun m ↦ regMatrixWeight (a m) (β m) (b₁ m) (γ m) (K m) (N m) b α r A s
  let M_lim : Euc n → Mat d := fun g ↦
    if g ∈ barrierDomain r A s then
      Real.exp (-‖g‖ ^ 2 / 2 - barrierPotential b α (s • rescaledMatrix r A g)) •
        barrierResolvent r A s g
    else 0
  let ε_seq : ℕ → ℝ := fun m ↦ 1 / (2 * ((m : ℝ) + 3))
  let c_seq : ℕ → ℝ := fun m ↦ 1 / (1 / 2 - ε_seq m)
  let C_M : ℝ := max (Real.exp 1 * (2 * (Real.exp (α - b) * (2 ^ (α - 1) * 2 ^ α)))) 1
  have hC_M : 0 ≤ C_M := le_trans zero_le_one (le_max_right _ _)
  have hM_meas : ∀ m, AEStronglyMeasurable (M_seq m) volume := fun m ↦
    (contDiff_regMatrixWeight (by linarith [(hstep m).2.2.2.1, (hstep m).2.2.2.2.1,
        (hstep m).2.2.2.2.2.1] : 0 ≤ b₁ m) (hstep m).2.2.2.2.2.2.1
      (hstep m).2.2.2.2.2.2.2.2.1 hb_pos hα0 hA_herm (hstep m).1 (hstep m).2.1
      (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (hstep m).2.2.2.2.2.2.2.2.2.2.1).continuous.aestronglyMeasurable
  have hM_tendsto : ∀ g, Tendsto (fun m ↦ M_seq m g) atTop (𝓝 (M_lim g)) := fun g ↦ by
    by_cases hg : g ∈ barrierDomain r A s
    · dsimp only [M_seq, M_lim]
      rw [ite_eq_left hg]
      exact tendsto_regMatrixWeight_of_mem hA_herm
        (fun m ↦ (hstep m).2.2.2.2.1) (fun m ↦ (hstep m).2.2.2.2.2.1)
        (fun m ↦ (hstep m).2.2.2.2.2.2.2.2.2.1)
        (fun m ↦ by linarith [(hstep m).2.2.2.2.2.2.2.2.1])
        (fun m ↦ (hstep m).2.2.2.2.2.2.2.2.2.2.2.1)
        (fun m ↦ (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (fun m ↦ (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (fun m {Y} hY hYq ↦ (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hY hYq)
        (fun m {Y} hY hYq ↦ (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hY
          (hYq.trans (hstep m).2.2.1.le)) hg
    · dsimp only [M_seq, M_lim]
      rw [ite_eq_right hg]
      exact tendsto_regMatrixWeight_of_notMem hA_herm hb_pos hα0
        (fun m ↦ (hstep m).1) (fun m ↦ (hstep m).2.1)
        (fun m ↦ (hstep m).2.2.2.1) (fun m ↦ (hstep m).2.2.2.2.1)
        (fun m ↦ (hstep m).2.2.2.2.2.1) (fun m ↦ (hstep m).2.2.2.2.2.2.1)
        (fun m ↦ (hstep m).2.2.2.2.2.2.2.2.1)
        (fun m ↦ (hstep m).2.2.2.2.2.2.2.2.2.2.2.1)
        (fun m ↦ (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.1)
        (fun m ↦ (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (fun m ↦ (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (fun m {Y} hY hV ↦ (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hY hV)
        (fun m ↦ (hstep m).2.2.2.2.2.2.2.2.2.2.1) hg
  have hM_bd : ∀ (m : ℕ) (g : Euc n), ‖M_seq m g‖ ≤ C_M * Real.exp (-‖g‖ ^ 2 / 2) := fun m g ↦ by
    have hδ_le : 1 / ((m : ℝ) + 2) ≤ 1 := by
      have hm2 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact div_le_one_of_le₀ hm2 (by positivity)
    exact norm_regMatrixWeight_uniform_le hb_pos hbα hα1
      (hstep m).2.2.2.1 (hstep m).2.2.2.2.1 (hstep m).2.2.2.2.2.1 (hstep m).2.2.2.2.2.2.1
      (hstep m).2.2.2.2.2.2.2.2.1 (hstep m).2.2.2.2.2.2.2.2.2.2.2.1
      (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hA_herm (hstep m).1 (hstep m).2.1
      (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (hstep m).2.2.2.2.2.2.2.2.2.2.1
      (fun hY hYq ↦ ((hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hY hYq).2.trans hδ_le) g
  have hM_lim_int : Integrable M_lim volume := by
    have hlim_meas : AEStronglyMeasurable M_lim volume :=
      aestronglyMeasurable_of_tendsto_ae atTop hM_meas (Filter.Eventually.of_forall hM_tendsto)
    refine ((integrable_poly_mul_exp_neg_half_norm_sq n).const_mul C_M).mono' hlim_meas
      (Filter.Eventually.of_forall fun g ↦ ?_)
    have hbd_g : ‖M_lim g‖ ≤ C_M * Real.exp (-‖g‖ ^ 2 / 2) :=
      le_of_tendsto (hM_tendsto g).norm (Filter.Eventually.of_forall fun m ↦ hM_bd m g)
    exact hbd_g.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_right (by positivity))) hC_M)
  have hM_lim_psd : ∀ g, (M_lim g).PosSemidef := fun g ↦ by
    by_cases hg : g ∈ barrierDomain r A s
    · dsimp only [M_lim]
      rw [ite_eq_left hg]
      exact ((posDef_barrierResolvent hA_herm hg).smul (Real.exp_pos _)).posSemidef
    · dsimp only [M_lim]
      rw [ite_eq_right hg]
      exact Matrix.PosSemidef.zero
  have hM_lim_cont : ContinuousOn M_lim (barrierDomain r A s) := by
    let c₀ : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) / partitionZ b α r A hA_herm s
    have hc₀_ne : c₀ ≠ 0 := (div_pos (by positivity) (partitionZ_pos hα1 A hA_herm s)).ne'
    have hc : ContinuousOn
        (c₀⁻¹ • fun g ↦ tiltedDensity b α r A hA_herm s g • barrierResolvent r A s g)
        (barrierDomain r A s) :=
      ((contDiffOn_tiltedDensity b α r A hA_herm s).continuousOn.smul
        (contDiffOn_barrierResolvent hA_herm s).continuousOn).const_smul c₀⁻¹
    refine hc.congr fun g hg ↦ ?_
    dsimp only [M_lim, Pi.smul_apply]
    rw [ite_eq_left hg, tiltedDensity_apply, smul_smul, ← mul_assoc, inv_mul_cancel₀ hc₀_ne,
      one_mul]
  have hM_lim_pos : ∀ g ∈ barrierDomain r A s, (M_lim g).PosDef := fun g hg ↦ by
    dsimp only [M_lim]
    rw [ite_eq_left hg]
    exact (posDef_barrierResolvent hA_herm hg).smul (Real.exp_pos _)
  have hZ_posDef : (∫ g, M_lim g).PosDef :=
    posDef_integral_of_posSemidef_of_open M_lim (barrierDomain r A s) hM_lim_int hM_lim_psd
      (barrierDomain_nonempty r A s) (isOpen_barrierDomain r A s) hM_lim_cont hM_lim_pos
  have hc_tendsto : Tendsto c_seq atTop (𝓝 2) := by
    have hε_lim : Tendsto ε_seq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop
          two_pos)
    have hsub_lim : Tendsto (fun m ↦ 1 / 2 - ε_seq m) atTop (𝓝 (1 / 2 - 0)) :=
      tendsto_const_nhds.sub hε_lim
    rw [sub_zero] at hsub_lim
    have hinv : Tendsto (fun m : ℕ ↦ (1 / 2 - ε_seq m)⁻¹) atTop (𝓝 (1 / 2 : ℝ)⁻¹) :=
      hsub_lim.inv₀ (by norm_num)
    rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hinv
    exact hinv.congr fun m ↦ (one_div _).symm
  have hineq : ∀ m : ℕ,
      (∫ g, f g ⬝ᵥ (M_seq m g *ᵥ f g)) -
          ((∫ g, M_seq m g)⁻¹ *ᵥ ∫ g, M_seq m g *ᵥ f g) ⬝ᵥ
            ((∫ g, M_seq m g) *ᵥ ((∫ g, M_seq m g)⁻¹ *ᵥ ∫ g, M_seq m g *ᵥ f g)) ≤
        c_seq m * ∫ g, ∑ i : Fin n,
          fderiv ℝ f g (eVec i) ⬝ᵥ (M_seq m g *ᵥ fderiv ℝ f g (eVec i)) := fun m ↦ by
    have hb₁_nn : 0 ≤ b₁ m := by
      linarith [(hstep m).2.2.2.1, (hstep m).2.2.2.2.1, (hstep m).2.2.2.2.2.1]
    have hκ_pos : 0 < 1 / 2 - ε_seq m := by
      have hm3 : (3 : ℝ) ≤ (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hle : ε_seq m ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hpoinc := PaperLib.ProbabilityTheory.corderoErausquin_matrixPoincare_sub
      ((contDiff_regMatrixWeight hb₁_nn (hstep m).2.2.2.2.2.2.1 (hstep m).2.2.2.2.2.2.2.2.1
        hb_pos hα0 hA_herm (hstep m).1 (hstep m).2.1
        (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (hstep m).2.2.2.2.2.2.2.2.2.2.1).of_le le_top)
      (fun g ↦ posDef_regMatrixWeight hb₁_nn (hstep m).2.2.2.2.2.2.1
        (hstep m).2.2.2.2.2.2.2.2.1 hb_pos hα0 hA_herm (hstep m).1 (hstep m).2.1
        (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hstep m).2.2.2.2.2.2.2.2.2.2.1 g)
      (integrable_regMatrixWeight hb₁_nn (hstep m).2.2.2.2.2.2.1 (hstep m).2.2.2.2.2.2.2.2.1
        (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hstep m).2.2.2.2.2.2.2.2.2.2.2.1
        hb_pos hα0 hA_herm (hstep m).1 (hstep m).2.1
        (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hstep m).2.2.2.2.2.2.2.2.2.2.1)
      hκ_pos (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hf_diff
      (integrable_quad_regMatrixWeight hb₁_nn (hstep m).2.2.2.2.2.2.1
        (hstep m).2.2.2.2.2.2.2.2.1 (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (hstep m).2.2.2.2.2.2.2.2.2.2.2.1 hb_pos hα0 hA_herm (hstep m).1 (hstep m).2.1
        (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hstep m).2.2.2.2.2.2.2.2.2.2.1
        hf_diff ⟨Cf, hf_bd⟩)
      (integrable_dirichlet_regMatrixWeight hb₁_nn (hstep m).2.2.2.2.2.2.1
        (hstep m).2.2.2.2.2.2.2.2.1 (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (hstep m).2.2.2.2.2.2.2.2.2.2.2.1 hb_pos hα0 hA_herm (hstep m).1 (hstep m).2.1
        (hstep m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hstep m).2.2.2.2.2.2.2.2.2.2.1
        hf_diff ⟨Cg, hgrad_bd⟩)
    simpa only [matrixWeightedMean_def, matrixWeightTotal_def, setIntegral_univ] using hpoinc
  have hlim_ineq := poincare_limit_of_tendsto hM_meas hM_tendsto hC_M hM_bd hZ_posDef
    hc_tendsto hf_diff hCf hf_bd hgrad_bd hineq
  exact tilted_scaling_ineq hα1 A hA_herm s M_lim
    (fun g hg ↦ ite_eq_left hg) (fun g hg ↦ ite_eq_right hg) hZ_posDef hlim_ineq

end Papers.arxiv_2609_16100

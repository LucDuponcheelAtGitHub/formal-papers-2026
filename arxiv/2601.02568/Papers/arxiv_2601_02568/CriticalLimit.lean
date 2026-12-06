module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, Thomas Hillen,
   "Travelling waves in a mathematical model for oncolytic virotherapy", arXiv:2601.02568 (v2),
   https://arxiv.org/abs/2601.02568, DOI: https://doi.org/10.1016/j.jde.2026.114593. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DriftSecondOrder.Comparison
public import PaperLib.Analysis.ODE.DriftSecondOrder.Kernel
public import PaperLib.Analysis.ODE.DriftSecondOrder.WeightedCompactness
public import Papers.arxiv_2601_02568.Vanishing

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Critical-Speed Subsequence Extraction and Fang–Zhao Non-Collapse

Weighted Arzelà–Ascoli subsequence extraction via `ODE.isCompact_closure_of_expDecay_of_lipschitz`,
dominated-convergence limit passage in the Green's resolvent representation (`cₙ → c > 0`), and
Fang–Zhao non-collapse at the normalized limit (`B(0) = δ₀`, `B ≤ δ₀` on `(-∞, 0]`).

## Main declarations

* `exists_subseq_travellingWaveOde_limit`: pointwise convergent subsequence `(B, I, V)` solving
  `\eqref{ODE_B}` at `cLim > 0` with preserved uniform bounds.
* `not_I_and_V_eq_zero_of_bounded_ode`: rules out `(I, V) ≡ (0, 0)` for any normalized bounded
  solution `B` with `B(0) = δ₀ ∈ (0, 1)` and `B ≤ δ₀` on `(-∞, 0]`.
* `nontrivial_IV_of_normalized_ode`: deduces strict positivity somewhere on `ℝ` for each of
  `B`, `I`, and `V` at a normalized critical limit.

## Source correspondence

* `main.tex:2040-2225`: Step 2–Step 5 of the existence proof at the critical speed `c = c̄`.

## Formalization notes

* `main.tex:2040-2225` omits the normalizing spatial shifts `ξₙ` before extracting a subsequence
  at `c = c̄`; `nontrivial_IV_of_normalized_ode` formalizes the complete Fang–Zhao non-collapse
  argument.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction NNReal

namespace Papers.arxiv_2601_02568

/-! ### 1. Weighted Compactness Subsequence Extraction and DCT Limit -/

private lemma deriv2_differentiable_of_contDiff2 {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    Differentiable ℝ u ∧ Differentiable ℝ (deriv u) := by
  have hd1 : Differentiable ℝ u := hu.differentiable (by simp)
  have hd2 : Differentiable ℝ (deriv u) := by
    change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) u at hu
    exact (contDiff_succ_iff_deriv.mp hu).2.2.differentiable (by simp)
  exact ⟨hd1, hd2⟩

private lemma abs_expWeight_sub_le_one {x y : ℝ} :
    |ODE.expWeight 1 x - ODE.expWeight 1 y| ≤ |x - y| := by
  rw [ODE.expWeight_apply, ODE.expWeight_apply]
  wlog hle : |x| ≤ |y| generalizing x y
  · rw [abs_sub_comm (Real.exp _), abs_sub_comm x y]; exact this (le_of_not_ge hle)
  have hsub : 0 ≤ |y| - |x| := sub_nonneg.mpr hle
  have hexp_ge : 1 - (|y| - |x|) ≤ Real.exp (-(|y| - |x|)) := by
    linarith [Real.add_one_le_exp (-(|y| - |x|))]
  have hexp_le1 : Real.exp (-1 * |x|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x])
  have hprod : Real.exp (-1 * |x|) * Real.exp (-(|y| - |x|)) = Real.exp (-1 * |y|) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnonneg : 0 ≤ Real.exp (-1 * |x|) - Real.exp (-1 * |y|) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  rw [abs_of_nonneg hnonneg, show Real.exp (-1 * |x|) - Real.exp (-1 * |y|) =
      Real.exp (-1 * |x|) * (1 - Real.exp (-(|y| - |x|))) from by linarith [hprod]]
  calc
    Real.exp (-1 * |x|) * (1 - Real.exp (-(|y| - |x|)))
        ≤ 1 * (|y| - |x|) := mul_le_mul hexp_le1 (by linarith)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsub))) zero_le_one
    _ = |(|x| - |y|)| := by rw [one_mul, ← abs_of_nonneg hsub, abs_sub_comm]
    _ ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y

private lemma driftDecayRate_antitone_abs {v Vmax α : ℝ} (hα : 0 < α) (hv : |v| ≤ Vmax) :
    ODE.driftDecayRate Vmax α ≤ ODE.driftDecayRate v α := by
  have hVmax : 0 ≤ Vmax := (abs_nonneg v).trans hv
  have hv_sq : v ^ 2 ≤ Vmax ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg v) hv 2
  have hgap_le : ODE.driftGap v α ≤ ODE.driftGap Vmax α := by
    rw [ODE.driftGap_def, ODE.driftGap_def]
    exact Real.sqrt_le_sqrt (by linarith)
  have hden_pos : 0 < ODE.driftGap v α + |v| :=
    add_pos_of_pos_of_nonneg (ODE.driftGap_pos hα) (abs_nonneg v)
  have hprod_v : ODE.driftDecayRate v α * (ODE.driftGap v α + |v|) = 2 * α := by
    rw [ODE.driftDecayRate_eq_half_sub_abs]
    have hsq : ODE.driftGap v α ^ 2 = v ^ 2 + 4 * α := ODE.driftGap_sq hα.le
    have hsqv : |v| ^ 2 = v ^ 2 := sq_abs v
    linarith
  have hprod_V : ODE.driftDecayRate Vmax α * (ODE.driftGap Vmax α + Vmax) = 2 * α := by
    rw [ODE.driftDecayRate_eq_half_sub_abs, abs_of_nonneg hVmax]
    have hsq : ODE.driftGap Vmax α ^ 2 = Vmax ^ 2 + 4 * α := ODE.driftGap_sq hα.le
    linarith
  have hrate_nn : 0 ≤ ODE.driftDecayRate Vmax α := (ODE.driftDecayRate_pos hα).le
  have hden_le : ODE.driftGap v α + |v| ≤ ODE.driftGap Vmax α + Vmax := add_le_add hgap_le hv
  nlinarith

private lemma driftGreenKernel_le_uniform_exp {v Vmax α r : ℝ} (hα : 0 < α) (hv : |v| ≤ Vmax) :
    ODE.driftGreenKernel v α r ≤
      (Real.sqrt (4 * α))⁻¹ * Real.exp (-ODE.driftDecayRate Vmax α * |r|) := by
  have hgap_ge : Real.sqrt (4 * α) ≤ ODE.driftGap v α := by
    rw [ODE.driftGap_def]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v])
  have hinv_le : (ODE.driftGap v α)⁻¹ ≤ (Real.sqrt (4 * α))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hgap_ge
  have hexp_le : Real.exp (-ODE.driftDecayRate v α * |r|) ≤
      Real.exp (-ODE.driftDecayRate Vmax α * |r|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (driftDecayRate_antitone_abs hα hv)) (abs_nonneg r))
  exact (ODE.driftGreenKernel_le_exp_neg_decayRate v α r).trans
    (mul_le_mul hinv_le hexp_le (Real.exp_pos _).le (inv_nonneg.mpr (Real.sqrt_nonneg _)))

private lemma continuous_driftGreenKernel_drift (α r : ℝ) (hα : 0 < α) :
    Continuous fun v : ℝ ↦ ODE.driftGreenKernel v α r := by
  have hgap_cont : Continuous fun v : ℝ ↦ ODE.driftGap v α :=
    (continuous_pow 2 |>.add continuous_const).sqrt
  have hgap_ne : ∀ v : ℝ, ODE.driftGap v α ≠ 0 := fun v ↦ (ODE.driftGap_pos hα).ne'
  have hrn_cont : Continuous fun v : ℝ ↦ ODE.driftRootNeg v α := by
    have : (fun v : ℝ ↦ ODE.driftRootNeg v α) = fun v ↦ (-v - ODE.driftGap v α) / 2 :=
      funext fun v ↦ ODE.driftRootNeg_def v α
    rw [this]; exact (continuous_neg.sub hgap_cont).div_const 2
  have hrp_cont : Continuous fun v : ℝ ↦ ODE.driftRootPos v α := by
    have : (fun v : ℝ ↦ ODE.driftRootPos v α) = fun v ↦ (-v + ODE.driftGap v α) / 2 :=
      funext fun v ↦ ODE.driftRootPos_def v α
    rw [this]; exact (continuous_neg.add hgap_cont).div_const 2
  have heq : (fun v : ℝ ↦ ODE.driftGreenKernel v α r) = fun v ↦
      (ODE.driftGap v α)⁻¹ * (if 0 ≤ r then Real.exp (ODE.driftRootNeg v α * r)
        else Real.exp (ODE.driftRootPos v α * r)) :=
    funext fun v ↦ ODE.driftGreenKernel_apply v α r
  rw [heq]
  refine (hgap_cont.inv₀ hgap_ne).mul ?_
  split_ifs
  · exact Real.continuous_exp.comp (hrn_cont.mul continuous_const)
  · exact Real.continuous_exp.comp (hrp_cont.mul continuous_const)

private lemma tendsto_driftResolvent_dct {α Vmax M : ℝ} (hα : 0 < α)
    {vseq : ℕ → ℝ} {vLim : ℝ} (hv_tend : Tendsto vseq atTop (𝓝 vLim))
    (hv_bd : ∀ k : ℕ, |vseq k| ≤ Vmax)
    {fseq : ℕ → ℝ → ℝ} {fLim : ℝ → ℝ}
    (hfc : ∀ k : ℕ, Continuous (fseq k)) (hf_bd : ∀ (k : ℕ) (t : ℝ), |fseq k t| ≤ M)
    (hf_tend : ∀ t : ℝ, Tendsto (fun k ↦ fseq k t) atTop (𝓝 (fLim t))) (ξ : ℝ) :
    Tendsto (fun k ↦ ODE.driftResolvent (vseq k) α (fseq k) ξ) atTop
      (𝓝 (ODE.driftResolvent vLim α fLim ξ)) := by
  set δ : ℝ := ODE.driftDecayRate Vmax α
  have hδ : 0 < δ := ODE.driftDecayRate_pos hα
  simp only [ODE.driftResolvent_apply]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun t ↦ ((Real.sqrt (4 * α))⁻¹ * M) * ODE.expWeight δ (ξ - t))
    (fun k ↦ (((ODE.continuous_driftGreenKernel (vseq k) α).comp
      (continuous_const.sub continuous_id)).mul (hfc k)).aestronglyMeasurable)
    (((ODE.integrable_expWeight hδ).comp_sub_left ξ).const_mul ((Real.sqrt (4 * α))⁻¹ * M))
    (fun k ↦ Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ODE.driftGreenKernel_nonneg _ _ _),
        ODE.expWeight_apply]
      have hker := driftGreenKernel_le_uniform_exp hα (hv_bd k) (r := ξ - t)
      calc
        ODE.driftGreenKernel (vseq k) α (ξ - t) * |fseq k t|
            ≤ ((Real.sqrt (4 * α))⁻¹ * Real.exp (-δ * |ξ - t|)) * M :=
          mul_le_mul hker (hf_bd k t) (abs_nonneg _) (by positivity)
        _ = _ := by ring)
    (Eventually.of_forall fun t ↦ by
      have hk_ker : Tendsto (fun k ↦ ODE.driftGreenKernel (vseq k) α (ξ - t))
          atTop (𝓝 (ODE.driftGreenKernel vLim α (ξ - t))) :=
        ((continuous_driftGreenKernel_drift α (ξ - t) hα).continuousAt.tendsto).comp hv_tend
      exact hk_ker.mul (hf_tend t))

/-- Subsequence extraction via `ODE.isCompact_closure_of_expDecay_of_lipschitz` and DCT limit
passage in the whole-line Green's kernel formula for `cseq n → cLim > 0`. -/
theorem exists_subseq_travellingWaveOde_limit {D a γ θ : ℝ} (hD : 0 < D) (ha : 0 < a)
    (hγ : 0 < γ) (hθ : a * γ < θ) {cseq : ℕ → ℝ} {cLim : ℝ} (hcLim : 0 < cLim)
    (hc_tend : Tendsto cseq atTop (𝓝 cLim)) (hc_ge : ∀ n : ℕ, cLim ≤ cseq n)
    {Bseq Iseq Vseq : ℕ → ℝ → ℝ}
    (hode : ∀ n : ℕ, IsTravellingWaveOde D a γ θ (cseq n) (Bseq n) (Iseq n) (Vseq n))
    (hbdd : ∀ (n : ℕ) (ξ : ℝ), 0 ≤ Bseq n ξ ∧ Bseq n ξ ≤ 1 ∧ 0 ≤ Iseq n ξ ∧ Iseq n ξ ≤ 1 ∧
      0 ≤ Vseq n ξ ∧ Vseq n ξ ≤ θ / γ) :
    ∃ (φ : ℕ → ℕ) (B I V : ℝ → ℝ), StrictMono φ ∧
      IsTravellingWaveOde D a γ θ cLim B I V ∧
      (∀ ξ : ℝ, 0 ≤ B ξ ∧ B ξ ≤ 1 ∧ 0 ≤ I ξ ∧ I ξ ≤ 1 ∧ 0 ≤ V ξ ∧ V ξ ≤ θ / γ) ∧
      (∀ ξ : ℝ, Tendsto (fun k ↦ Bseq (φ k) ξ) atTop (𝓝 (B ξ)) ∧
        Tendsto (fun k ↦ Iseq (φ k) ξ) atTop (𝓝 (I ξ)) ∧
        Tendsto (fun k ↦ Vseq (φ k) ξ) atTop (𝓝 (V ξ))) := by
  have hθ0 : 0 < θ := lt_trans (mul_pos ha hγ) hθ
  have hθγ_nn : 0 ≤ θ / γ := div_nonneg hθ0.le hγ.le
  set M_V : ℝ := θ / γ
  set K₁ : ℝ := ((1 + 1) * 1 + 1 ^ 2 + 1 * 1 + 1 * M_V + 1 + M_V) / D
  set K₂ : ℝ := ((1 + |a|) * 1 + (1 + 1) * M_V) / D
  set K₃ : ℝ := (1 + |γ|) * M_V + |θ| * 1
  have hL_unif : ∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ (n : ℕ) (x y : ℝ),
      |Bseq n x - Bseq n y| ≤ L₀ * |x - y| ∧
      |Iseq n x - Iseq n y| ≤ L₀ * |x - y| ∧
      |Vseq n x - Vseq n y| ≤ L₀ * |x - y| := by
    set g1 := ODE.driftGap (-cLim / D) (1 / D)
    set g3 := ODE.driftGap (-cLim) 1
    have hg1 : 0 < g1 := ODE.driftGap_pos (div_pos zero_lt_one hD)
    have hg3 : 0 < g3 := ODE.driftGap_pos zero_lt_one
    set L₀ := max ((2 / g1) * K₁) (max ((2 / g1) * K₂) ((2 / g3) * K₃))
    have hL0 : 0 ≤ L₀ := le_max_of_le_left (mul_nonneg (div_nonneg zero_le_two hg1.le)
      (div_nonneg (by positivity) hD.le))
    refine ⟨L₀, hL0, fun n x y ↦ ?_⟩
    have hB_abs : ∀ z, |Bseq n z| ≤ 1 := fun z ↦ by
      rw [abs_of_nonneg (hbdd n z).1]; exact (hbdd n z).2.1
    have hI_abs : ∀ z, |Iseq n z| ≤ 1 := fun z ↦ by
      rw [abs_of_nonneg (hbdd n z).2.2.1]; exact (hbdd n z).2.2.2.1
    have hV_abs : ∀ z, |Vseq n z| ≤ M_V := fun z ↦ by
      rw [abs_of_nonneg (hbdd n z).2.2.2.2.1]; exact (hbdd n z).2.2.2.2.2
    obtain ⟨hdB, hdI, hdV⟩ := abs_deriv_le_of_bounded_ode hD (hode n) hB_abs hI_abs hV_abs
    have hg1_le : g1 ≤ ODE.driftGap (-cseq n / D) (1 / D) := by
      dsimp only [g1]; rw [ODE.driftGap_def, ODE.driftGap_def]
      refine Real.sqrt_le_sqrt ?_
      have hsq : (-cLim / D) ^ 2 ≤ (-cseq n / D) ^ 2 := by
        have hc1 : 0 ≤ cLim / D := div_nonneg hcLim.le hD.le
        have hc2 : cLim / D ≤ cseq n / D := div_le_div_of_nonneg_right (hc_ge n) hD.le
        simpa [neg_div, neg_sq] using pow_le_pow_left₀ hc1 hc2 2
      linarith
    have hg3_le : g3 ≤ ODE.driftGap (-cseq n) 1 := by
      dsimp only [g3]; rw [ODE.driftGap_def, ODE.driftGap_def]
      refine Real.sqrt_le_sqrt ?_
      have hsq : (-cLim) ^ 2 ≤ (-cseq n) ^ 2 := by
        simpa [neg_sq] using pow_le_pow_left₀ hcLim.le (hc_ge n) 2
      linarith
    have hK1_nn : 0 ≤ K₁ := div_nonneg (by positivity) hD.le
    have hK2_nn : 0 ≤ K₂ := div_nonneg (by positivity) hD.le
    have hK3_nn : 0 ≤ K₃ := by positivity
    have hdB' : ∀ z, |deriv (Bseq n) z| ≤ L₀ := fun z ↦ (hdB z).trans <|
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_two hg1 hg1_le) hK1_nn).trans
        (le_max_left _ _)
    have hdI' : ∀ z, |deriv (Iseq n) z| ≤ L₀ := fun z ↦ (hdI z).trans <|
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_two hg1 hg1_le) hK2_nn).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hdV' : ∀ z, |deriv (Vseq n) z| ≤ L₀ := fun z ↦ (hdV z).trans <|
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_two hg3 hg3_le) hK3_nn).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    have hode_n := hode n
    rw [isTravellingWaveOde_def] at hode_n
    obtain ⟨hBcd, hIcd, hVcd, _⟩ := hode_n
    have hmv : ∀ {u : ℝ → ℝ}, ContDiff ℝ 2 u → (∀ z, |deriv u z| ≤ L₀) →
        |u x - u y| ≤ L₀ * |x - y| := fun {u} hucd hdu ↦ by
      have hd := (deriv2_differentiable_of_contDiff2 hucd).1
      have hlip : LipschitzWith ⟨L₀, hL0⟩ u := lipschitzWith_of_nnNorm_deriv_le hd fun z ↦ by
        change (‖deriv u z‖₊ : ℝ) ≤ L₀
        rw [coe_nnNorm, Real.norm_eq_abs]; exact hdu z
      have h1 := hlip.dist_le_mul x y
      rw [Real.dist_eq, Real.dist_eq] at h1
      exact h1
    exact ⟨hmv hBcd hdB', hmv hIcd hdI', hmv hVcd hdV'⟩
  obtain ⟨L₀, hL0_nn, hL_lip⟩ := hL_unif
  set Bnd : ℝ := max 1 M_V
  have hBnd_nn : 0 ≤ Bnd := le_max_of_le_left zero_le_one
  set L : ℝ := L₀ + Bnd
  have hL_nn : 0 ≤ L := add_nonneg hL0_nn hBnd_nn
  let mkWB : (u : ℝ → ℝ) → Continuous u → (∀ z, |u z| ≤ Bnd) → ℝ →ᵇ ℝ := fun u hc hu ↦
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ODE.expWeight 1 x * u x)
      ((ODE.continuous_expWeight 1).mul hc) Bnd fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ODE.expWeight_pos 1 x)]
        exact (mul_le_mul (ODE.expWeight_le_one zero_le_one x) (hu x) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul _)
  let seq3 : ℕ → (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) := fun n ↦
    let hode_n := (isTravellingWaveOde_def _ _ _ _ _ _ _ _).mp (hode n)
    (mkWB (Bseq n) hode_n.1.continuous fun z ↦ by
        rw [abs_of_nonneg (hbdd n z).1]; exact (hbdd n z).2.1.trans (le_max_left _ _),
     mkWB (Iseq n) hode_n.2.1.continuous fun z ↦ by
        rw [abs_of_nonneg (hbdd n z).2.2.1]; exact (hbdd n z).2.2.2.1.trans (le_max_left _ _),
     mkWB (Vseq n) hode_n.2.2.1.continuous fun z ↦ by
        rw [abs_of_nonneg (hbdd n z).2.2.2.2.1]
        exact (hbdd n z).2.2.2.2.2.trans (le_max_right _ _))
  have hseq3_1 : ∀ n x, (seq3 n).1 x = ODE.expWeight 1 x * Bseq n x := fun _ _ ↦ rfl
  have hseq3_2 : ∀ n x, (seq3 n).2.1 x = ODE.expWeight 1 x * Iseq n x := fun _ _ ↦ rfl
  have hseq3_3 : ∀ n x, (seq3 n).2.2 x = ODE.expWeight 1 x * Vseq n x := fun _ _ ↦ rfl
  have hcompact_comp : ∀ (useq : ℕ → ℝ →ᵇ ℝ),
      (∀ n x, |useq n x| ≤ Bnd * ODE.expWeight 1 x) →
      (∀ n x y, |useq n x - useq n y| ≤ L * |x - y|) →
      IsCompact (closure (Set.range useq)) := fun useq hdom hlip ↦
    ODE.isCompact_closure_of_expDecay_of_lipschitz _ zero_lt_one (M := Bnd)
      (L := ⟨L, hL_nn⟩) (by rintro _ ⟨n, rfl⟩ x; exact hdom n x)
      (by rintro _ ⟨n, rfl⟩; exact LipschitzWith.of_dist_le_mul fun x y ↦ hlip n x y)
  have hweighted_lip : ∀ {u : ℝ → ℝ} (hu : ∀ z, |u z| ≤ Bnd)
      (hlip : ∀ x y, |u x - u y| ≤ L₀ * |x - y|) (x y : ℝ),
      |ODE.expWeight 1 x * u x - ODE.expWeight 1 y * u y| ≤ L * |x - y| := by
    intro u hu hlip x y
    have hid : ODE.expWeight 1 x * u x - ODE.expWeight 1 y * u y =
        ODE.expWeight 1 x * (u x - u y) + (ODE.expWeight 1 x - ODE.expWeight 1 y) * u y := by
      ring
    rw [hid]
    have htri := abs_add_le (ODE.expWeight 1 x * (u x - u y))
      ((ODE.expWeight 1 x - ODE.expWeight 1 y) * u y)
    rw [abs_mul, abs_mul, abs_of_pos (ODE.expWeight_pos 1 x)] at htri
    calc
      |ODE.expWeight 1 x * (u x - u y) + (ODE.expWeight 1 x - ODE.expWeight 1 y) * u y|
          ≤ ODE.expWeight 1 x * |u x - u y| + |ODE.expWeight 1 x - ODE.expWeight 1 y| * |u y| :=
        htri
      _ ≤ 1 * (L₀ * |x - y|) + |x - y| * Bnd :=
        add_le_add (mul_le_mul (ODE.expWeight_le_one zero_le_one x) (hlip x y) (abs_nonneg _)
          zero_le_one) (mul_le_mul abs_expWeight_sub_le_one (hu y) (abs_nonneg _) (abs_nonneg _))
      _ = L * |x - y| := by dsimp only [L]; ring
  have hK1 : IsCompact (closure (Set.range fun n ↦ (seq3 n).1)) :=
    hcompact_comp (fun n ↦ (seq3 n).1)
      (fun n x ↦ by
        rw [hseq3_1, abs_mul, abs_of_pos (ODE.expWeight_pos 1 x), mul_comm,
          abs_of_nonneg (hbdd n x).1]
        exact mul_le_mul_of_nonneg_right ((hbdd n x).2.1.trans (le_max_left _ _))
          (ODE.expWeight_pos 1 x).le)
      (fun n x y ↦ by
        rw [hseq3_1, hseq3_1]
        exact hweighted_lip
          (fun z ↦ by rw [abs_of_nonneg (hbdd n z).1]; exact (hbdd n z).2.1.trans (le_max_left _ _))
          (fun x y ↦ (hL_lip n x y).1) x y)
  have hK2 : IsCompact (closure (Set.range fun n ↦ (seq3 n).2.1)) :=
    hcompact_comp (fun n ↦ (seq3 n).2.1)
      (fun n x ↦ by
        rw [hseq3_2, abs_mul, abs_of_pos (ODE.expWeight_pos 1 x), mul_comm,
          abs_of_nonneg (hbdd n x).2.2.1]
        exact mul_le_mul_of_nonneg_right ((hbdd n x).2.2.2.1.trans (le_max_left _ _))
          (ODE.expWeight_pos 1 x).le)
      (fun n x y ↦ by
        rw [hseq3_2, hseq3_2]
        exact hweighted_lip
          (fun z ↦ by
            rw [abs_of_nonneg (hbdd n z).2.2.1]
            exact (hbdd n z).2.2.2.1.trans (le_max_left _ _))
          (fun x y ↦ (hL_lip n x y).2.1) x y)
  have hK3 : IsCompact (closure (Set.range fun n ↦ (seq3 n).2.2)) :=
    hcompact_comp (fun n ↦ (seq3 n).2.2)
      (fun n x ↦ by
        rw [hseq3_3, abs_mul, abs_of_pos (ODE.expWeight_pos 1 x), mul_comm,
          abs_of_nonneg (hbdd n x).2.2.2.2.1]
        exact mul_le_mul_of_nonneg_right ((hbdd n x).2.2.2.2.2.trans (le_max_right _ _))
          (ODE.expWeight_pos 1 x).le)
      (fun n x y ↦ by
        rw [hseq3_3, hseq3_3]
        exact hweighted_lip
          (fun z ↦ by
            rw [abs_of_nonneg (hbdd n z).2.2.2.2.1]
            exact (hbdd n z).2.2.2.2.2.trans (le_max_right _ _))
          (fun x y ↦ (hL_lip n x y).2.2) x y)
  have hK_prod : IsCompact (closure (Set.range fun n ↦ (seq3 n).1) ×ˢ
      (closure (Set.range fun n ↦ (seq3 n).2.1) ×ˢ
        closure (Set.range fun n ↦ (seq3 n).2.2))) := hK1.prod (hK2.prod hK3)
  obtain ⟨lim3, -, φ, hφ_mono, hlim_tend⟩ := hK_prod.isSeqCompact fun n ↦
    ⟨subset_closure ⟨n, rfl⟩, subset_closure ⟨n, rfl⟩, subset_closure ⟨n, rfl⟩⟩
  let B : ℝ → ℝ := fun x ↦ (ODE.expWeight 1 x)⁻¹ * lim3.1 x
  let I : ℝ → ℝ := fun x ↦ (ODE.expWeight 1 x)⁻¹ * lim3.2.1 x
  let V : ℝ → ℝ := fun x ↦ (ODE.expWeight 1 x)⁻¹ * lim3.2.2 x
  have h_pt_lim : ∀ ξ : ℝ, Tendsto (fun k ↦ Bseq (φ k) ξ) atTop (𝓝 (B ξ)) ∧
      Tendsto (fun k ↦ Iseq (φ k) ξ) atTop (𝓝 (I ξ)) ∧
      Tendsto (fun k ↦ Vseq (φ k) ξ) atTop (𝓝 (V ξ)) := fun ξ ↦ by
    have h1 : Tendsto (fun k ↦ (seq3 (φ k)).1) atTop (𝓝 lim3.1) :=
      (continuous_fst.continuousAt.tendsto).comp hlim_tend
    have h2 : Tendsto (fun k ↦ (seq3 (φ k)).2.1) atTop (𝓝 lim3.2.1) :=
      ((continuous_fst.comp continuous_snd).continuousAt.tendsto).comp hlim_tend
    have h3 : Tendsto (fun k ↦ (seq3 (φ k)).2.2) atTop (𝓝 lim3.2.2) :=
      ((continuous_snd.comp continuous_snd).continuousAt.tendsto).comp hlim_tend
    have hev : ∀ (f_lim : ℝ →ᵇ ℝ) (useq : ℕ → ℝ →ᵇ ℝ), Tendsto useq atTop (𝓝 f_lim) →
        Tendsto (fun k ↦ useq k ξ) atTop (𝓝 (f_lim ξ)) := fun f_lim useq ht ↦ by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht ε hε
      exact ⟨N, fun k hk ↦ (BoundedContinuousFunction.dist_coe_le_dist ξ).trans_lt (hN k hk)⟩
    have hB_t : Tendsto (fun k ↦ (ODE.expWeight 1 ξ)⁻¹ * (seq3 (φ k)).1 ξ) atTop (𝓝 (B ξ)) :=
      (hev lim3.1 _ h1).const_mul (ODE.expWeight 1 ξ)⁻¹
    have hI_t : Tendsto (fun k ↦ (ODE.expWeight 1 ξ)⁻¹ * (seq3 (φ k)).2.1 ξ) atTop (𝓝 (I ξ)) :=
      (hev lim3.2.1 _ h2).const_mul (ODE.expWeight 1 ξ)⁻¹
    have hV_t : Tendsto (fun k ↦ (ODE.expWeight 1 ξ)⁻¹ * (seq3 (φ k)).2.2 ξ) atTop (𝓝 (V ξ)) :=
      (hev lim3.2.2 _ h3).const_mul (ODE.expWeight 1 ξ)⁻¹
    have hinv : ∀ u : ℝ, (ODE.expWeight 1 ξ)⁻¹ * (ODE.expWeight 1 ξ * u) = u := fun u ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ (ODE.expWeight_pos 1 ξ).ne', one_mul]
    simp_rw [hseq3_1, hseq3_2, hseq3_3, hinv] at hB_t hI_t hV_t
    exact ⟨hB_t, hI_t, hV_t⟩
  have hBIV_bdd : ∀ ξ : ℝ,
      0 ≤ B ξ ∧ B ξ ≤ 1 ∧ 0 ≤ I ξ ∧ I ξ ≤ 1 ∧ 0 ≤ V ξ ∧ V ξ ≤ θ / γ := fun ξ ↦ by
    obtain ⟨htB, htI, htV⟩ := h_pt_lim ξ
    exact ⟨ge_of_tendsto htB (Eventually.of_forall fun k ↦ (hbdd (φ k) ξ).1),
      le_of_tendsto htB (Eventually.of_forall fun k ↦ (hbdd (φ k) ξ).2.1),
      ge_of_tendsto htI (Eventually.of_forall fun k ↦ (hbdd (φ k) ξ).2.2.1),
      le_of_tendsto htI (Eventually.of_forall fun k ↦ (hbdd (φ k) ξ).2.2.2.1),
      ge_of_tendsto htV (Eventually.of_forall fun k ↦ (hbdd (φ k) ξ).2.2.2.2.1),
      le_of_tendsto htV (Eventually.of_forall fun k ↦ (hbdd (φ k) ξ).2.2.2.2.2)⟩
  have hc_sub_tend : Tendsto (fun k ↦ cseq (φ k)) atTop (𝓝 cLim) :=
    hc_tend.comp hφ_mono.tendsto_atTop
  have hc_upper : ∃ C_max : ℝ, cLim ≤ C_max ∧ ∀ k : ℕ, |cseq (φ k)| ≤ C_max := by
    obtain ⟨N, hN⟩ := (hc_sub_tend.eventually (Ioo_mem_nhds (by linarith : cLim - 1 < cLim)
      (by linarith : cLim < cLim + 1))).exists_forall_of_atTop
    let S_max := (Finset.range (N + 1)).sup' (⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩)
      fun k ↦ cseq (φ k)
    refine ⟨max (cLim + 1) S_max, le_max_of_le_left (by linarith), fun k ↦ ?_⟩
    have hk_nn : 0 ≤ cseq (φ k) := hcLim.le.trans (hc_ge (φ k))
    rw [abs_of_nonneg hk_nn]
    rcases le_or_gt N k with hk | hk
    · exact (hN k hk).2.le.trans (le_max_left _ _)
    · exact (Finset.le_sup' (fun j ↦ cseq (φ j))
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk))).trans (le_max_right _ _)
  obtain ⟨C_max, _, hc_abs_max⟩ := hc_upper
  have hB_cont : Continuous B :=
    ((ODE.continuous_expWeight 1).inv₀ fun x ↦ (ODE.expWeight_pos 1 x).ne').mul lim3.1.continuous
  have hI_cont : Continuous I :=
    ((ODE.continuous_expWeight 1).inv₀ fun x ↦ (ODE.expWeight_pos 1 x).ne').mul
      lim3.2.1.continuous
  have hV_cont : Continuous V :=
    ((ODE.continuous_expWeight 1).inv₀ fun x ↦ (ODE.expWeight_pos 1 x).ne').mul
      lim3.2.2.continuous
  let h₁ : ℝ → ℝ := fun t ↦ ovtF1 1 (B t) (I t) (V t) / D
  let h₂ : ℝ → ℝ := fun t ↦ ovtF2 a 1 (B t) (I t) (V t) / D
  let h₃ : ℝ → ℝ := fun t ↦ ovtF3 γ θ 1 (I t) (V t)
  have hres_lim : ∀ ξ : ℝ,
      B ξ = ODE.driftResolvent (-cLim / D) (1 / D) h₁ ξ ∧
      I ξ = ODE.driftResolvent (-cLim / D) (1 / D) h₂ ξ ∧
      V ξ = ODE.driftResolvent (-cLim) 1 h₃ ξ := fun ξ ↦ by
    have hv1_bd : ∀ k : ℕ, |-cseq (φ k) / D| ≤ C_max / D := fun k ↦ by
      rw [abs_div, abs_neg, abs_of_pos hD]; exact div_le_div_of_nonneg_right (hc_abs_max k) hD.le
    have hv3_bd : ∀ k : ℕ, |-cseq (φ k)| ≤ C_max := fun k ↦ by
      rw [abs_neg]; exact hc_abs_max k
    have h_res_k : ∀ k : ℕ,
        Bseq (φ k) ξ = ODE.driftResolvent (-cseq (φ k) / D) (1 / D)
          (fun t ↦ ovtF1 1 (Bseq (φ k) t) (Iseq (φ k) t) (Vseq (φ k) t) / D) ξ ∧
        Iseq (φ k) ξ = ODE.driftResolvent (-cseq (φ k) / D) (1 / D)
          (fun t ↦ ovtF2 a 1 (Bseq (φ k) t) (Iseq (φ k) t) (Vseq (φ k) t) / D) ξ ∧
        Vseq (φ k) ξ = ODE.driftResolvent (-cseq (φ k)) 1
          (fun t ↦ ovtF3 γ θ 1 (Iseq (φ k) t) (Vseq (φ k) t)) ξ := fun k ↦ by
      have hrk := bounded_ode_eq_driftResolvent hD zero_lt_one (hode (φ k))
        (fun z ↦ by rw [abs_of_nonneg (hbdd (φ k) z).1]; exact (hbdd (φ k) z).2.1)
        (fun z ↦ by rw [abs_of_nonneg (hbdd (φ k) z).2.2.1]; exact (hbdd (φ k) z).2.2.2.1)
        (fun z ↦ by
          rw [abs_of_nonneg (hbdd (φ k) z).2.2.2.2.1]; exact (hbdd (φ k) z).2.2.2.2.2)
      exact ⟨hrk.1 ξ, hrk.2.1 ξ, hrk.2.2 ξ⟩
    have hcont_fn : ∀ k : ℕ,
        Continuous (fun t ↦ ovtF1 1 (Bseq (φ k) t) (Iseq (φ k) t) (Vseq (φ k) t) / D) ∧
        Continuous (fun t ↦ ovtF2 a 1 (Bseq (φ k) t) (Iseq (φ k) t) (Vseq (φ k) t) / D) ∧
        Continuous (fun t ↦ ovtF3 γ θ 1 (Iseq (φ k) t) (Vseq (φ k) t)) := fun k ↦ by
      have hode_k := hode (φ k)
      rw [isTravellingWaveOde_def] at hode_k
      have hBc := hode_k.1.continuous
      have hIc := hode_k.2.1.continuous
      have hVc := hode_k.2.2.1.continuous
      refine ⟨?_, ?_, ?_⟩
      · have heq : (fun t ↦ ovtF1 1 (Bseq (φ k) t) (Iseq (φ k) t) (Vseq (φ k) t) / D) =
            fun t ↦ (1 * Bseq (φ k) t + (-Bseq (φ k) t + Bseq (φ k) t ^ 2 -
              Bseq (φ k) t * Iseq (φ k) t - Bseq (φ k) t * Vseq (φ k) t +
              Iseq (φ k) t + Vseq (φ k) t)) / D := by
          ext t; rw [ovtF1_def, ovtSmallF1_def]
        rw [heq]
        exact ((continuous_const.mul hBc).add (((((hBc.neg.add (hBc.pow 2)).sub
          (hBc.mul hIc)).sub (hBc.mul hVc)).add hIc).add hVc)).div_const D
      · have heq : (fun t ↦ ovtF2 a 1 (Bseq (φ k) t) (Iseq (φ k) t) (Vseq (φ k) t) / D) =
            fun t ↦ (1 * Iseq (φ k) t + (-a * Iseq (φ k) t +
              (1 - Bseq (φ k) t) * Vseq (φ k) t)) / D := by
          ext t; rw [ovtF2_def, ovtSmallF2_def]
        rw [heq]
        exact ((continuous_const.mul hIc).add ((continuous_const.mul hIc).add
          ((continuous_const.sub hBc).mul hVc))).div_const D
      · have heq : (fun t ↦ ovtF3 γ θ 1 (Iseq (φ k) t) (Vseq (φ k) t)) =
            fun t ↦ 1 * Vseq (φ k) t + (θ * Iseq (φ k) t - γ * Vseq (φ k) t) := by
          ext t; rw [ovtF3_def, ovtSmallF3_def]
        rw [heq]
        exact (continuous_const.mul hVc).add
          ((continuous_const.mul hIc).sub (continuous_const.mul hVc))
    have hbd_fn : ∀ k : ℕ, ∀ t : ℝ,
        |ovtF1 1 (Bseq (φ k) t) (Iseq (φ k) t) (Vseq (φ k) t) / D| ≤ K₁ ∧
        |ovtF2 a 1 (Bseq (φ k) t) (Iseq (φ k) t) (Vseq (φ k) t) / D| ≤ K₂ ∧
        |ovtF3 γ θ 1 (Iseq (φ k) t) (Vseq (φ k) t)| ≤ K₃ := fun k t ↦ by
      have hb := ovtF_abs_bounds (a := a) (γ := γ) (θ := θ) (α := 1) hD
        (fun z ↦ by rw [abs_of_nonneg (hbdd (φ k) z).1]; exact (hbdd (φ k) z).2.1)
        (fun z ↦ by rw [abs_of_nonneg (hbdd (φ k) z).2.2.1]; exact (hbdd (φ k) z).2.2.2.1)
        (fun z ↦ by rw [abs_of_nonneg (hbdd (φ k) z).2.2.2.2.1]; exact (hbdd (φ k) z).2.2.2.2.2) t
      refine ⟨?_, ?_, ?_⟩
      · simpa [abs_one, K₁] using hb.1
      · simpa [abs_one, K₂] using hb.2.1
      · simpa [abs_one, K₃] using hb.2.2
    have h1_dct : Tendsto (fun k ↦ Bseq (φ k) ξ) atTop
        (𝓝 (ODE.driftResolvent (-cLim / D) (1 / D) h₁ ξ)) := by
      simp_rw [fun k ↦ (h_res_k k).1]
      exact tendsto_driftResolvent_dct (div_pos zero_lt_one hD)
        (hc_sub_tend.neg.div_const D) hv1_bd (fun k ↦ (hcont_fn k).1)
        (fun k t ↦ (hbd_fn k t).1) (fun t ↦ by
          obtain ⟨htB, htI, htV⟩ := h_pt_lim t
          simp only [h₁, ovtF1_def, ovtSmallF1_def]
          exact (((tendsto_const_nhds.mul htB).add (((((htB.neg.add (htB.pow 2)).sub
            (htB.mul htI)).sub (htB.mul htV)).add htI).add htV))).div_const D) ξ
    have h2_dct : Tendsto (fun k ↦ Iseq (φ k) ξ) atTop
        (𝓝 (ODE.driftResolvent (-cLim / D) (1 / D) h₂ ξ)) := by
      simp_rw [fun k ↦ (h_res_k k).2.1]
      exact tendsto_driftResolvent_dct (div_pos zero_lt_one hD)
        (hc_sub_tend.neg.div_const D) hv1_bd (fun k ↦ (hcont_fn k).2.1)
        (fun k t ↦ (hbd_fn k t).2.1) (fun t ↦ by
          obtain ⟨htB, htI, htV⟩ := h_pt_lim t
          simp only [h₂, ovtF2_def, ovtSmallF2_def]
          exact (((tendsto_const_nhds.mul htI).add ((tendsto_const_nhds.mul htI).add
            ((tendsto_const_nhds.sub htB).mul htV)))).div_const D) ξ
    have h3_dct : Tendsto (fun k ↦ Vseq (φ k) ξ) atTop
        (𝓝 (ODE.driftResolvent (-cLim) 1 h₃ ξ)) := by
      simp_rw [fun k ↦ (h_res_k k).2.2]
      exact tendsto_driftResolvent_dct zero_lt_one
        hc_sub_tend.neg hv3_bd (fun k ↦ (hcont_fn k).2.2)
        (fun k t ↦ (hbd_fn k t).2.2) (fun t ↦ by
          obtain ⟨_, htI, htV⟩ := h_pt_lim t
          simp only [h₃, ovtF3_def, ovtSmallF3_def]
          exact (tendsto_const_nhds.mul htV).add
            ((tendsto_const_nhds.mul htI).sub (tendsto_const_nhds.mul htV))) ξ
    exact ⟨tendsto_nhds_unique (h_pt_lim ξ).1 h1_dct,
      tendsto_nhds_unique (h_pt_lim ξ).2.1 h2_dct,
      tendsto_nhds_unique (h_pt_lim ξ).2.2 h3_dct⟩
  have h1_cont : Continuous h₁ := by
    have heq1 : h₁ = fun t ↦ (1 * B t + (-B t + B t ^ 2 - B t * I t -
        B t * V t + I t + V t)) / D := by
      ext t; dsimp only [h₁]; rw [ovtF1_def, ovtSmallF1_def]
    rw [heq1]
    exact ((continuous_const.mul hB_cont).add (((((hB_cont.neg.add (hB_cont.pow 2)).sub
      (hB_cont.mul hI_cont)).sub (hB_cont.mul hV_cont)).add hI_cont).add hV_cont)).div_const D
  have h2_cont : Continuous h₂ := by
    have heq2 : h₂ = fun t ↦ (1 * I t + (-a * I t + (1 - B t) * V t)) / D := by
      ext t; dsimp only [h₂]; rw [ovtF2_def, ovtSmallF2_def]
    rw [heq2]
    exact ((continuous_const.mul hI_cont).add ((continuous_const.mul hI_cont).add
      ((continuous_const.sub hB_cont).mul hV_cont))).div_const D
  have h3_cont : Continuous h₃ := by
    have heq3 : h₃ = fun t ↦ 1 * V t + (θ * I t - γ * V t) := by
      ext t; dsimp only [h₃]; rw [ovtF3_def, ovtSmallF3_def]
    rw [heq3]
    exact (continuous_const.mul hV_cont).add
      ((continuous_const.mul hI_cont).sub (continuous_const.mul hV_cont))
  have hb_lim : ∀ t : ℝ, |h₁ t| ≤ K₁ * Real.exp (0 * |t|) ∧
      |h₂ t| ≤ K₂ * Real.exp (0 * |t|) ∧ |h₃ t| ≤ K₃ * Real.exp (0 * |t|) := fun t ↦ by
    have hb := ovtF_abs_bounds (a := a) (γ := γ) (θ := θ) (α := 1) hD
      (fun z ↦ by rw [abs_of_nonneg (hBIV_bdd z).1]; exact (hBIV_bdd z).2.1)
      (fun z ↦ by rw [abs_of_nonneg (hBIV_bdd z).2.2.1]; exact (hBIV_bdd z).2.2.2.1)
      (fun z ↦ by rw [abs_of_nonneg (hBIV_bdd z).2.2.2.2.1]; exact (hBIV_bdd z).2.2.2.2.2) t
    rw [zero_mul, Real.exp_zero, mul_one, mul_one, mul_one]
    exact ⟨by simpa [abs_one, K₁] using hb.1,
      by simpa [abs_one, K₂] using hb.2.1,
      by simpa [abs_one, K₃] using hb.2.2⟩
  have h1_bd : ∀ t : ℝ, |h₁ t| ≤ K₁ * Real.exp (0 * |t|) := fun t ↦ (hb_lim t).1
  have h2_bd : ∀ t : ℝ, |h₂ t| ≤ K₂ * Real.exp (0 * |t|) := fun t ↦ (hb_lim t).2.1
  have h3_bd : ∀ t : ℝ, |h₃ t| ≤ K₃ * Real.exp (0 * |t|) := fun t ↦ (hb_lim t).2.2
  have hBeq : B = ODE.driftResolvent (-cLim / D) (1 / D) h₁ := funext fun x ↦ (hres_lim x).1
  have hIeq : I = ODE.driftResolvent (-cLim / D) (1 / D) h₂ := funext fun x ↦ (hres_lim x).2.1
  have hVeq : V = ODE.driftResolvent (-cLim) 1 h₃ := funext fun x ↦ (hres_lim x).2.2
  have hD1 : 0 < 1 / D := div_pos zero_lt_one hD
  refine ⟨φ, B, I, V, hφ_mono, ?_, hBIV_bdd, h_pt_lim⟩
  rw [isTravellingWaveOde_def]
  refine ⟨?_, ?_, ?_, fun ξ ↦ ?_⟩
  · rw [hBeq]
    exact ODE.contDiff_driftResolvent_of_abs_le_exp hD1 (ODE.driftDecayRate_pos hD1) h1_cont h1_bd
  · rw [hIeq]
    exact ODE.contDiff_driftResolvent_of_abs_le_exp hD1 (ODE.driftDecayRate_pos hD1) h2_cont h2_bd
  · rw [hVeq]
    exact ODE.contDiff_driftResolvent_of_abs_le_exp zero_lt_one (ODE.driftDecayRate_pos zero_lt_one)
      h3_cont h3_bd
  · have hode1 := ODE.ode_driftResolvent_of_abs_le_exp (v := -cLim / D) hD1
      (ODE.driftDecayRate_pos (v := -cLim / D) hD1) h1_cont h1_bd ξ
    have hode2 := ODE.ode_driftResolvent_of_abs_le_exp (v := -cLim / D) hD1
      (ODE.driftDecayRate_pos (v := -cLim / D) hD1) h2_cont h2_bd ξ
    have hode3 := ODE.ode_driftResolvent_of_abs_le_exp (v := -cLim) zero_lt_one
      (ODE.driftDecayRate_pos (v := -cLim) zero_lt_one) h3_cont h3_bd ξ
    rw [← hBeq] at hode1; rw [← hIeq] at hode2; rw [← hVeq] at hode3
    dsimp only [h₁] at hode1; dsimp only [h₂] at hode2; dsimp only [h₃] at hode3
    rw [ovtF1_def] at hode1; rw [ovtF2_def] at hode2; rw [ovtF3_def] at hode3
    refine ⟨?_, ?_, ?_⟩
    · have := congr_arg (· * D) hode1
      field_simp [hD.ne'] at this
      linarith
    · have := congr_arg (· * D) hode2
      field_simp [hD.ne'] at this
      linarith
    · linarith

/-! ### 2. Fang–Zhao Non-Collapse for Normalized Critical Solutions -/

/-- No normalized bounded solution `0 ≤ B ≤ 1` with `B(0) = δ₀ ∈ (0, 1)` and `B ≤ δ₀` on
`(-∞, 0]` can have `I ≡ 0` and `V ≡ 0`: multiplying `-D B'' + c B' + B(1-B) = 0` by `exp(-cξ/D)`
forces `B' ≤ 0` everywhere, hence `B ≡ δ₀` on `(-∞, 0]`, contradicting `δ₀(1 - δ₀) ≠ 0`. -/
theorem not_I_and_V_eq_zero_of_bounded_ode {D a γ θ c δ₀ : ℝ} (hD : 0 < D) (hc : 0 ≤ c)
    (hδ₀ : δ₀ ∈ Ioo 0 1) {B I V : ℝ → ℝ}
    (hode : IsTravellingWaveOde D a γ θ c B I V)
    (hB_bd : ∀ ξ : ℝ, 0 ≤ B ξ ∧ B ξ ≤ 1)
    (hB0 : B 0 = δ₀) (hB_le : ∀ ξ ≤ 0, B ξ ≤ δ₀) :
    ¬ ((∀ ξ : ℝ, I ξ = 0) ∧ (∀ ξ : ℝ, V ξ = 0)) := by
  rintro ⟨hI0, hV0⟩
  rw [isTravellingWaveOde_def] at hode
  obtain ⟨hBcd, _, _, heq⟩ := hode
  obtain ⟨hdB1, hdB2⟩ := deriv2_differentiable_of_contDiff2 hBcd
  let g : ℝ → ℝ := fun ξ ↦ Real.exp (-(c / D) * ξ) * deriv B ξ
  have hg_deriv : ∀ ξ : ℝ, HasDerivAt g
      (Real.exp (-(c / D) * ξ) * (deriv (deriv B) ξ - (c / D) * deriv B ξ)) ξ := fun ξ ↦ by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(c / D) * x))
        (-(c / D) * Real.exp (-(c / D) * ξ)) ξ := by
      simpa [mul_comm] using ((hasDerivAt_id ξ).const_mul (-(c / D))).exp
    have hmul := hexp.mul (hdB2 ξ).hasDerivAt
    refine hmul.congr_deriv ?_
    ring
  have hg_mono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun ξ ↦ (hg_deriv ξ).differentiableAt) fun ξ ↦ ?_
    rw [(hg_deriv ξ).deriv]
    refine mul_nonneg (Real.exp_pos _).le ?_
    have hode_x := (heq ξ).1
    rw [ovtSmallF1_def, hI0 ξ, hV0 ξ] at hode_x
    have hD_eq : D * (deriv (deriv B) ξ - (c / D) * deriv B ξ) = B ξ * (1 - B ξ) := by
      have : D * ((c / D) * deriv B ξ) = c * deriv B ξ := by field_simp [hD.ne']
      nlinarith
    have h_eq : deriv (deriv B) ξ - (c / D) * deriv B ξ = B ξ * (1 - B ξ) / D := by
      field_simp [hD.ne']; linarith [hD_eq]
    rw [h_eq]
    exact div_nonneg (mul_nonneg (hB_bd ξ).1 (sub_nonneg.mpr (hB_bd ξ).2)) hD.le
  have hdB_nonpos : ∀ ξ : ℝ, deriv B ξ ≤ 0 := by
    intro ξ₀
    by_contra hpos
    push Not at hpos
    set k : ℝ := g ξ₀
    have hk : 0 < k := mul_pos (Real.exp_pos _) hpos
    set a₀ : ℝ := max ξ₀ 0
    have hderiv_ge : ∀ x ∈ interior (Ici a₀), k ≤ deriv B x := fun x hx ↦ by
      have hx' : a₀ ≤ x := (interior_subset hx : a₀ ≤ x)
      have hx0 : ξ₀ ≤ x := (le_max_left _ _).trans hx'
      have hx_nn : 0 ≤ x := (le_max_right _ _).trans hx'
      have hg_le : k ≤ g x := hg_mono hx0
      have hexp_ge : 1 ≤ Real.exp ((c / D) * x) :=
        Real.one_le_exp (mul_nonneg (div_nonneg hc hD.le) hx_nn)
      have hmul := mul_le_mul_of_nonneg_left hg_le (Real.exp_pos ((c / D) * x)).le
      have hcancel : Real.exp ((c / D) * x) * g x = deriv B x := by
        dsimp only [g]
        rw [← mul_assoc, ← Real.exp_add]
        simp
      rw [hcancel] at hmul
      exact (le_mul_of_one_le_left hk.le hexp_ge).trans hmul
    let hfun : ℝ → ℝ := fun x ↦ B x - k * x
    have hh_mono : MonotoneOn hfun (Ici a₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici a₀)
        (hdB1.continuous.sub (continuous_const.mul continuous_id)).continuousOn
        ((hdB1.sub (differentiable_const k |>.mul differentiable_id)).differentiableOn)
        fun x hx ↦ ?_
      have hdx : deriv hfun x = deriv B x - k := by
        have hd_lin : HasDerivAt (fun t : ℝ ↦ k * t) k x := by
          simpa using (hasDerivAt_id x).const_mul k
        exact ((hdB1 x).hasDerivAt.sub hd_lin).deriv
      rw [hdx]
      exact sub_nonneg.mpr (hderiv_ge x hx)
    have hstep := hh_mono (le_rfl : a₀ ∈ Ici a₀)
      (by change a₀ ≤ a₀ + 2 / k; linarith [div_pos zero_lt_two hk])
      (by linarith [div_pos zero_lt_two hk])
    dsimp only [hfun] at hstep
    have h1 := (hB_bd (a₀ + 2 / k)).2
    have h0 := (hB_bd a₀).1
    have hcancel : k * (2 / k) = 2 := mul_div_cancel₀ 2 hk.ne'
    nlinarith
  have hB_anti : Antitone B := antitone_of_deriv_nonpos hdB1 hdB_nonpos
  have hB_const : ∀ ξ ≤ 0, B ξ = δ₀ := fun ξ hξ ↦
    le_antisymm (hB_le ξ hξ) (hB0 ▸ hB_anti hξ)
  have hev_const : B =ᶠ[𝓝 (-1 : ℝ)] fun _ ↦ δ₀ := by
    filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with ξ hξ
    exact hB_const ξ hξ.le
  have hd1_neg1 : deriv B (-1) = 0 :=
    ((hasDerivAt_const (-1 : ℝ) δ₀).congr_of_eventuallyEq hev_const).deriv
  have hev_deriv : deriv B =ᶠ[𝓝 (-1 : ℝ)] fun _ ↦ 0 := by
    filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with ξ hξ
    have hevξ : B =ᶠ[𝓝 ξ] fun _ ↦ δ₀ := by
      filter_upwards [Iio_mem_nhds hξ] with t ht
      exact hB_const t ht.le
    exact ((hasDerivAt_const ξ δ₀).congr_of_eventuallyEq hevξ).deriv
  have hd2_neg1 : deriv (deriv B) (-1) = 0 :=
    ((hasDerivAt_const (-1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev_deriv).deriv
  have hode_neg1 := (heq (-1)).1
  rw [ovtSmallF1_def, hI0 (-1), hV0 (-1), hB_const (-1) (by norm_num), hd1_neg1, hd2_neg1]
    at hode_neg1
  nlinarith [hδ₀.1, hδ₀.2]

/-- Any normalized bounded nonnegative solution `(B, I, V)` with `B(0) = δ₀ ∈ (0, 1)` and
`B ≤ δ₀` on `(-∞, 0]` has strictly positive `B`, `I`, and `V` somewhere on `ℝ`. -/
theorem nontrivial_IV_of_normalized_ode {D a γ θ c δ₀ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hc : 0 ≤ c) (hδ₀ : δ₀ ∈ Ioo 0 1) {B I V : ℝ → ℝ}
    (hode : IsTravellingWaveOde D a γ θ c B I V)
    (hBIV_bd : ∀ ξ : ℝ, 0 ≤ B ξ ∧ B ξ ≤ 1 ∧ 0 ≤ I ξ ∧ I ξ ≤ 1 ∧ 0 ≤ V ξ ∧ V ξ ≤ θ / γ)
    (hB0 : B 0 = δ₀) (hB_le : ∀ ξ ≤ 0, B ξ ≤ δ₀) :
    (∃ ξ : ℝ, 0 < B ξ) ∧ (∃ ξ : ℝ, 0 < I ξ) ∧ (∃ ξ : ℝ, 0 < V ξ) := by
  have hnot_both := not_I_and_V_eq_zero_of_bounded_ode hD hc hδ₀ hode
    (fun ξ ↦ ⟨(hBIV_bd ξ).1, (hBIV_bd ξ).2.1⟩) hB0 hB_le
  rw [isTravellingWaveOde_def] at hode
  obtain ⟨_, hIcd, hVcd, heq⟩ := hode
  have hI_ex : ∃ ξ : ℝ, 0 < I ξ := by
    by_contra hnone
    push Not at hnone
    have hI0 : ∀ ξ : ℝ, I ξ = 0 := fun ξ ↦ le_antisymm (hnone ξ) (hBIV_bd ξ).2.2.1
    obtain ⟨hdV1, hdV2⟩ := deriv2_differentiable_of_contDiff2 hVcd
    have hbddV : BddAbove (Set.range V) :=
      ⟨θ / γ, by rintro _ ⟨x, rfl⟩; exact (hBIV_bd x).2.2.2.2.2⟩
    have hV_le0 : ∀ ξ : ℝ, V ξ ≤ 0 :=
      ODE.nonpos_of_bddAbove_of_driftEllipticOp_nonpos (v := -c) hγ hbddV hdV1 hdV2
        fun x _ ↦ by
        rw [ODE.driftEllipticOp_apply]
        have hode_x := (heq x).2.2
        rw [ovtSmallF3_def, hI0 x] at hode_x
        linarith
    have hV0 : ∀ ξ : ℝ, V ξ = 0 := fun ξ ↦ le_antisymm (hV_le0 ξ) (hBIV_bd ξ).2.2.2.2.1
    exact hnot_both ⟨hI0, hV0⟩
  have hV_ex : ∃ ξ : ℝ, 0 < V ξ := by
    by_contra hnone
    push Not at hnone
    have hV0 : ∀ ξ : ℝ, V ξ = 0 := fun ξ ↦ le_antisymm (hnone ξ) (hBIV_bd ξ).2.2.2.2.1
    obtain ⟨hdI1, hdI2⟩ := deriv2_differentiable_of_contDiff2 hIcd
    have hbddI : BddAbove (Set.range I) := ⟨1, by rintro _ ⟨x, rfl⟩; exact (hBIV_bd x).2.2.2.1⟩
    have hI_le0 : ∀ ξ : ℝ, I ξ ≤ 0 :=
      ODE.nonpos_of_bddAbove_of_driftEllipticOp_nonpos (v := -c / D) (div_pos ha hD) hbddI hdI1
        hdI2 fun x _ ↦ by
        rw [ODE.driftEllipticOp_apply]
        have hode_x := (heq x).2.1
        rw [ovtSmallF2_def, hV0 x] at hode_x
        have hdiv : (-D * deriv (deriv I) x + c * deriv I x + a * I x) / D =
            -deriv (deriv I) x - (-c / D) * deriv I x + (a / D) * I x := by
          field_simp [hD.ne']; ring
        rw [← hdiv]
        have hnum : -D * deriv (deriv I) x + c * deriv I x + a * I x = 0 := by linarith
        rw [hnum, zero_div]
    have hI0 : ∀ ξ : ℝ, I ξ = 0 := fun ξ ↦ le_antisymm (hI_le0 ξ) (hBIV_bd ξ).2.2.1
    exact hnot_both ⟨hI0, hV0⟩
  exact ⟨⟨0, hB0.symm ▸ hδ₀.1⟩, hI_ex, hV_ex⟩

end Papers.arxiv_2601_02568

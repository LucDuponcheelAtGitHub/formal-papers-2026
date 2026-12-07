module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gautam Neelakantan Memana, "A
   Counterexample to Fourier Alignment in Single-Neuron Modular Addition", arXiv:2608.04451v2,
   https://arxiv.org/abs/2608.04451v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04451.SmoothAct

import Mathlib.Analysis.Calculus.MeanValue
import PaperLib.Analysis.ODE.Caratheodory

/-!
# Smooth Dead-Zone Gradient-Flow Counterexample (`arXiv:2608.04451`)

This module formalizes `thm:app-smoothing` from `appendix.tex`:
for every prime `p ≥ 5`, smoothing parameter `ε > 0`, and `C^∞` dead-zone cutoff `ψ`, replacing
ReLU by `σ_ε(z) = z * ψ(z / ε)` yields a nonempty open set `U_{ε,sm} ⊆ initActiveSet p` of
positive conditional Gaussian probability containing `deadBasePoint p` such that the unique
gradient-flow trajectory converges to a finite nonzero limit `θ_∞` failing single-frequency purity
(with exact `2 / (p - 1)` spectrum at `deadBasePoint p`).

## Main declarations

* `thm_app_smoothing`: general `C^∞` dead-zone smoothing theorem (`thm:app-smoothing`).
* `thm_app_smoothing_smoothTransition`: canonical instantiation at `ψ = Real.smoothTransition`.

## Source correspondence

* `appendix.tex`: `\label{thm:app-smoothing}`, and `\label{app:smooth-sdot}` to
  `\label{app:smooth-glower}`.
-/

namespace Papers.arxiv_2608_04451

open Filter Function MeasureTheory Metric ODE Set
open scoped ContDiff InnerProductSpace NNReal ProbabilityTheory Topology

public section

section SmoothChamberHelpers

variable {p : ℕ} [NeZero p]

private lemma norm_wPart_centralSmoothActField_le (σ σ' : ℝ → ℝ) (θ : ParamSpace p) :
    ‖wPart p (centralSmoothActField p σ σ' θ)‖ ≤
      |σ (preact p θ 0 0)| / (p : ℝ) ^ 2 * Real.sqrt p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
  have hterm : ∀ c : ZMod p,
      ‖wPart p (centralSmoothActField p σ σ' θ) c‖ ^ 2 ≤
        (|σ (preact p θ 0 0)| / (p : ℝ) ^ 2) ^ 2 := fun c ↦ by
    rw [Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [centralSmoothActField_def, smoothedGateGrad_def]
    simp only [map_neg, map_smul, wPart_mkParam, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, abs_neg, abs_mul, add_zero,
      abs_of_nonneg (by positivity : 0 ≤ ((p : ℝ) ^ 2)⁻¹)]
    have h0 := (softmaxProb_pos (σ (preact p θ 0 0)) (wPart p θ) c).le
    have h1 := softmaxProb_le_one (σ (preact p θ 0 0)) (wPart p θ) c
    have hdiff :
        |softmaxProb p (σ (preact p θ 0 0)) (wPart p θ) c - if c = 0 then 1 else 0| ≤ 1 := by
      split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc ((p : ℝ) ^ 2)⁻¹ * (|σ (preact p θ 0 0)| *
          |softmaxProb p (σ (preact p θ 0 0)) (wPart p θ) c - if c = 0 then 1 else 0|)
        ≤ ((p : ℝ) ^ 2)⁻¹ * (|σ (preact p θ 0 0)| * 1) := by gcongr
      _ = |σ (preact p θ 0 0)| / (p : ℝ) ^ 2 := by ring
  refine (Finset.sum_le_sum fun c _ ↦ hterm c).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg p)]
  ring

private lemma hasDerivAt_kinkSlope_zero_along {σ σ' : ℝ → ℝ} {θ : ℝ → ParamSpace p} {t : ℝ}
    (hode : HasDerivAt θ (centralSmoothActField p σ σ' (θ t)) t) :
    HasDerivAt (fun τ ↦ kinkSlope p 0 (wPart p (θ τ)))
      (-(σ (preact p (θ t) 0 0) / (p : ℝ) ^ 2) *
        (1 - softmaxProb p (σ (preact p (θ t) 0 0)) (wPart p (θ t)) 0)) t := by
  have hw_d : ∀ c : ZMod p, HasDerivAt (fun τ ↦ wPart p (θ τ) c)
      (-((p : ℝ) ^ 2)⁻¹ * (σ (preact p (θ t) 0 0) *
        (softmaxProb p (σ (preact p (θ t) 0 0)) (wPart p (θ t)) c -
          if c = 0 then 1 else 0))) t := fun c ↦ by
    refine (((EuclideanSpace.proj c).comp (wPart p)).hasFDerivAt.comp_hasDerivAt t hode).congr_deriv
      ?_
    simp [centralSmoothActField_def, smoothedGateGrad_def, mkParam_def]
  have hsum_d : HasDerivAt (fun τ ↦ ∑ c : ZMod p, wPart p (θ τ) c)
      (∑ c : ZMod p, -((p : ℝ) ^ 2)⁻¹ * (σ (preact p (θ t) 0 0) *
        (softmaxProb p (σ (preact p (θ t) 0 0)) (wPart p (θ t)) c -
          if c = 0 then 1 else 0))) t := by
    simpa only [Finset.sum_apply] using HasDerivAt.fun_sum fun c _ ↦ hw_d c
  have hsum_zero : (∑ c : ZMod p, -((p : ℝ) ^ 2)⁻¹ * (σ (preact p (θ t) 0 0) *
      (softmaxProb p (σ (preact p (θ t) 0 0)) (wPart p (θ t)) c -
        if c = 0 then 1 else 0))) = 0 := by
    simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_softmaxProb]
    simp
  have hmean_d : HasDerivAt (fun τ ↦ meanWeight p (wPart p (θ τ))) 0 t := by
    have hm := (hsum_d.const_mul ((p : ℝ)⁻¹)).congr_deriv (by rw [hsum_zero, mul_zero])
    simpa only [meanWeight_def] using hm
  have heq : (fun τ ↦ kinkSlope p 0 (wPart p (θ τ))) =
      fun τ ↦ meanWeight p (wPart p (θ τ)) - wPart p (θ τ) 0 := by
    ext τ; simp [kinkSlope_def]
  rw [heq]
  refine (hmean_d.sub (hw_d 0)).congr_deriv ?_
  simp only [ite_true, zero_sub]
  ring

private lemma centeredNormSq_pos_of_kinkSlope_ne_zero (θ : ParamSpace p)
    (hk : kinkSlope p 0 (wPart p θ) ≠ 0) : 0 < centeredNormSq p θ := by
  by_contra hle
  rw [not_lt] at hle
  have h0 : ‖centerVec p (wPart p θ)‖ ^ 2 ≤ 0 := by
    have := hle
    rw [centeredNormSq_def] at this
    nlinarith [sq_nonneg ‖centerVec p (uPart p θ)‖, sq_nonneg ‖centerVec p (vPart p θ)‖]
  have hw0 : centerVec p (wPart p θ) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    exact le_antisymm h0 (sq_nonneg _)
  have hcoord := congrArg (fun x : VecSpace p ↦ x 0) hw0
  simp only [centerVec_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply,
    mul_one, PiLp.zero_apply] at hcoord
  exact hk (by rw [kinkSlope_def]; linarith)

private lemma smooth_symm_along_central (_hp2 : 2 ≤ p) {ψ : ℝ → ℝ} (_hψ : IsDeadZoneCutoff ψ)
    {ε : ℝ} (_hε : 0 < ε) {s₀ B a₀ b₀ : ℝ} {θ : ℝ → ParamSpace p}
    (h0 : θ 0 = symmParam p s₀ B a₀ b₀)
    (hode : ∀ t ≥ 0, HasDerivAt θ (centralSmoothActField p (smoothDeadAct ψ ε)
      (smoothDeadActDeriv ψ ε) (θ t)) t)
    (hs_nonneg : ∀ t ≥ 0, 0 ≤ smoothDeadAct ψ ε (preact p (θ t) 0 0)) :
    ∀ t ≥ 0, θ t = symmParam p (preact p (θ t) 0 0) B (wPart p (θ t) 0) (wPart p (θ t) 1) := by
  intro T hT
  have h1ne0 : (1 : ZMod p) ≠ 0 := by
    have : Fact (1 < p) := ⟨by omega⟩
    intro h; have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one] at hv; omega
  have hconst_zero : ∀ {φ : ℝ → ℝ}, (∀ t ∈ Icc 0 T, HasDerivAt φ 0 t) →
      ∀ t ∈ Icc 0 T, φ t = φ 0 := fun {φ} hd t ht ↦ by
    have hc : ContinuousOn φ (Icc 0 T) := fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt
    have h1 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hc
      (fun r hr ↦ (hd r (interior_subset hr)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
    have h2 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hc
      (fun r hr ↦ (hd r (interior_subset hr)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
    exact le_antisymm (h2 ⟨le_rfl, hT⟩ ht ht.1) (h1 ⟨le_rfl, hT⟩ ht ht.1)
  have huv_eq : ∀ t ∈ Icc 0 T, uPart p (θ t) 0 = vPart p (θ t) 0 := fun t ht ↦ by
    have hd : ∀ r ∈ Icc 0 T, HasDerivAt (fun τ ↦ uPart p (θ τ) 0 - vPart p (θ τ) 0) 0 r :=
      fun r hr ↦ by
        have h1 := ((EuclideanSpace.proj 0).comp (uPart p)).hasFDerivAt.comp_hasDerivAt r
          (hode r hr.1)
        have h2 := ((EuclideanSpace.proj 0).comp (vPart p)).hasFDerivAt.comp_hasDerivAt r
          (hode r hr.1)
        refine (h1.sub h2).congr_deriv ?_
        simp [centralSmoothActField_def, smoothedGateGrad_def, mkParam_def]
    have h0' : uPart p (θ 0) 0 - vPart p (θ 0) 0 = 0 := by
      rw [h0, uPart_symmParam, vPart_symmParam]; simp
    exact sub_eq_zero.mp ((hconst_zero hd t ht).trans h0')
  have hu_ne : ∀ j : ZMod p, j ≠ 0 → ∀ t ∈ Icc 0 T, uPart p (θ t) j = -B := fun j hj t ht ↦ by
    have hd : ∀ r ∈ Icc 0 T, HasDerivAt (fun τ ↦ uPart p (θ τ) j) 0 r := fun r hr ↦ by
      refine (((EuclideanSpace.proj j).comp (uPart p)).hasFDerivAt.comp_hasDerivAt r
        (hode r hr.1)).congr_deriv ?_
      simp [centralSmoothActField_def, smoothedGateGrad_def, mkParam_def, hj]
    exact (hconst_zero hd t ht).trans (by rw [h0, uPart_symmParam]; simp [hj])
  have hv_ne : ∀ j : ZMod p, j ≠ 0 → ∀ t ∈ Icc 0 T, vPart p (θ t) j = -B := fun j hj t ht ↦ by
    have hd : ∀ r ∈ Icc 0 T, HasDerivAt (fun τ ↦ vPart p (θ τ) j) 0 r := fun r hr ↦ by
      refine (((EuclideanSpace.proj j).comp (vPart p)).hasFDerivAt.comp_hasDerivAt r
        (hode r hr.1)).congr_deriv ?_
      simp [centralSmoothActField_def, smoothedGateGrad_def, mkParam_def, hj]
    exact (hconst_zero hd t ht).trans (by rw [h0, vPart_symmParam]; simp [hj])
  let h : ℝ → ℝ := fun τ ↦ smoothDeadAct ψ ε (preact p (θ τ) 0 0)
  have hw_d : ∀ (m : ZMod p), ∀ r ∈ Icc 0 T,
      HasDerivAt (fun τ ↦ wPart p (θ τ) m)
        (-((p : ℝ) ^ 2)⁻¹ * (h r * (softmaxProb p (h r) (wPart p (θ r)) m -
          if m = 0 then 1 else 0))) r := fun m r hr ↦ by
    refine (((EuclideanSpace.proj m).comp (wPart p)).hasFDerivAt.comp_hasDerivAt r
      (hode r hr.1)).congr_deriv ?_
    simp [centralSmoothActField_def, smoothedGateGrad_def, mkParam_def, h]
  have hw_eq : ∀ (j k : ZMod p), j ≠ 0 → k ≠ 0 →
      ∀ t ∈ Icc 0 T, wPart p (θ t) j = wPart p (θ t) k := fun j k hj hk t ht ↦ by
    let φ : ℝ → ℝ := fun τ ↦ (wPart p (θ τ) j - wPart p (θ τ) k) ^ 2
    have hφd : ∀ r ∈ Icc 0 T, HasDerivAt φ
        (2 * (wPart p (θ r) j - wPart p (θ r) k) *
          (-((p : ℝ) ^ 2)⁻¹ * h r *
            ((Real.exp (h r * wPart p (θ r) j) - Real.exp (h r * wPart p (θ r) k)) /
              ∑ d : ZMod p, Real.exp (h r * wPart p (θ r) d)))) r := fun r hr ↦ by
      refine (((hw_d j r hr).sub (hw_d k r hr)).pow 2).congr_deriv ?_
      rw [ite_eq_right hj, ite_eq_right hk, sub_zero, sub_zero, softmaxProb_def, softmaxProb_def]
      simp only [Pi.sub_apply]
      ring
    have hnonpos : ∀ r ∈ Icc 0 T, 2 * (wPart p (θ r) j - wPart p (θ r) k) *
        (-((p : ℝ) ^ 2)⁻¹ * h r *
          ((Real.exp (h r * wPart p (θ r) j) - Real.exp (h r * wPart p (θ r) k)) /
            ∑ d : ZMod p, Real.exp (h r * wPart p (θ r) d))) ≤ 0 := fun r hr ↦ by
      have hs0 := hs_nonneg r hr.1
      have hZ : 0 < ∑ d : ZMod p, Real.exp (h r * wPart p (θ r) d) := sum_exp_pos _ _
      have hexp : 0 ≤ (wPart p (θ r) j - wPart p (θ r) k) *
          (Real.exp (h r * wPart p (θ r) j) - Real.exp (h r * wPart p (θ r) k)) := by
        rcases le_total (wPart p (θ r) j) (wPart p (θ r) k) with hjk | hjk
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hjk)
            (sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hjk hs0)))
        · exact mul_nonneg (sub_nonneg.mpr hjk)
            (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hjk hs0)))
      have hprod : 2 * (wPart p (θ r) j - wPart p (θ r) k) *
          (-((p : ℝ) ^ 2)⁻¹ * h r *
            (Real.exp (h r * wPart p (θ r) j) - Real.exp (h r * wPart p (θ r) k))) ≤ 0 := by
        rw [show 2 * (wPart p (θ r) j - wPart p (θ r) k) *
            (-((p : ℝ) ^ 2)⁻¹ * h r *
              (Real.exp (h r * wPart p (θ r) j) - Real.exp (h r * wPart p (θ r) k))) =
            2 * (-((p : ℝ) ^ 2)⁻¹ * h r) *
              ((wPart p (θ r) j - wPart p (θ r) k) *
                (Real.exp (h r * wPart p (θ r) j) - Real.exp (h r * wPart p (θ r) k))) by ring]
        have hfac : -((p : ℝ) ^ 2)⁻¹ * h r ≤ 0 := by
          nlinarith [hs0, show (0 : ℝ) ≤ ((p : ℝ) ^ 2)⁻¹ by positivity]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hexp
      simp_rw [← mul_div_assoc]
      exact div_nonpos_of_nonpos_of_nonneg hprod hZ.le
    have hc : ContinuousOn φ (Icc 0 T) := fun r hr ↦ (hφd r hr).continuousAt.continuousWithinAt
    have hant := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hc
      (fun r hr ↦ (hφd r (interior_subset hr)).hasDerivWithinAt)
      (fun r hr ↦ hnonpos r (interior_subset hr))
    have h0_val : φ 0 = 0 := by
      dsimp only [φ]
      rw [h0, wPart_symmParam]
      simp [hj, hk]
    have hle0 : φ t ≤ 0 := (hant ⟨le_rfl, hT⟩ ht ht.1).trans_eq h0_val
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _)))
  apply eq_of_parts_eq
  · ext j; by_cases hj : j = 0
    · subst hj; rw [uPart_symmParam]; simp only [ite_true]
      have hu0 := huv_eq T ⟨hT, le_rfl⟩; simp [preact_def] at hu0 ⊢; linarith
    · rw [uPart_symmParam]; simp [hj, hu_ne j hj T ⟨hT, le_rfl⟩]
  · ext j; by_cases hj : j = 0
    · subst hj; rw [vPart_symmParam]; simp only [ite_true]
      have hu0 := huv_eq T ⟨hT, le_rfl⟩; simp [preact_def] at hu0 ⊢; linarith
    · rw [vPart_symmParam]; simp [hj, hv_ne j hj T ⟨hT, le_rfl⟩]
  · ext j; by_cases hj : j = 0
    · subst hj; rw [wPart_symmParam]; simp
    · rw [wPart_symmParam]; simp [hj, hw_eq j 1 hj h1ne0 T ⟨hT, le_rfl⟩]

end SmoothChamberHelpers

private def smoothDeadChamber (p : ℕ) [NeZero p] : Set (ParamSpace p) :=
  {θ : ParamSpace p |
    0 < preact p θ 0 0 ∧ preact p θ 0 0 < 2 ∧
    (∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p θ a b < -2) ∧
    0 < kinkSlope p 0 (wPart p θ) ∧
    9 < kinkSlope p 0 (wPart p θ) ^ 2 - preact p θ 0 0 ^ 2 / 2}

section SmoothChamberProps

variable {p : ℕ} [NeZero p]

private lemma continuous_kinkSlope_zero :
    Continuous (fun θ : ParamSpace p ↦ kinkSlope p 0 (wPart p θ)) := by
  have : (fun θ : ParamSpace p ↦ kinkSlope p 0 (wPart p θ)) =
      fun θ ↦ meanWeight p (wPart p θ) - wPart p θ 0 := by ext θ; simp [kinkSlope_def]
  rw [this]
  exact (continuous_meanWeight.comp (wPart p).continuous).sub
    ((EuclideanSpace.proj 0).continuous.comp (wPart p).continuous)

private lemma isOpen_smoothDeadChamber : IsOpen (smoothDeadChamber p) := by
  have h1 : IsOpen {θ : ParamSpace p | 0 < preact p θ 0 0} :=
    isOpen_lt continuous_const (continuous_preact 0 0)
  have h2 : IsOpen {θ : ParamSpace p | preact p θ 0 0 < 2} :=
    isOpen_lt (continuous_preact 0 0) continuous_const
  have h3 : IsOpen
      {θ : ParamSpace p | ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p θ a b < -2} := by
    have heq : {θ : ParamSpace p | ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p θ a b < -2} =
        ⋂ a : ZMod p, ⋂ b : ZMod p, ⋂ (_ : (a, b) ≠ (0, 0)), {θ | preact p θ a b < -2} := by
      ext; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_preact a b) continuous_const
  have h4 : IsOpen {θ : ParamSpace p | 0 < kinkSlope p 0 (wPart p θ)} :=
    isOpen_lt continuous_const continuous_kinkSlope_zero
  have h5 : IsOpen
      {θ : ParamSpace p | 9 < kinkSlope p 0 (wPart p θ) ^ 2 - preact p θ 0 0 ^ 2 / 2} :=
    isOpen_lt continuous_const ((continuous_kinkSlope_zero.pow 2).sub
      ((continuous_preact 0 0).pow 2 |>.div_const 2))
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

private lemma deadBasePoint_mem_smoothDeadChamber (hp5 : 5 ≤ p) :
    deadBasePoint p ∈ smoothDeadChamber p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have h00 : preact p (deadBasePoint p) 0 0 = 1 := by
    rw [deadBasePoint_def, preact_symmParam_zero_zero]
  have hoff : ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p (deadBasePoint p) a b < -2 := by
    intro a b hab
    rw [deadBasePoint_def]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun h ↦ hab (Prod.ext ha h)
      rw [ha, preact_symmParam_zero_ne _ _ _ _ hb]; linarith
    · by_cases hb : b = 0
      · rw [hb, preact_symmParam_ne_zero _ _ _ _ ha]; linarith
      · rw [preact_symmParam_ne_ne _ _ _ _ ha hb]; linarith
  have hk : kinkSlope p 0 (wPart p (deadBasePoint p)) = (p : ℝ) - 1 := by
    rw [deadBasePoint_def, wPart_symmParam, kinkSlope_twoLevel_zero]
    field_simp [hp_pos.ne']; ring
  refine ⟨by linarith, by linarith, hoff, by linarith, ?_⟩
  rw [h00, hk]
  nlinarith

private lemma smooth_chamber_props {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) {ε : ℝ} (hε : 0 < ε)
    (hLip_neg : ∀ R ≥ 0, ∃ K : ℝ≥0,
      LipschitzOnWith K (fun θ : ParamSpace p ↦
        -centralSmoothActField p (smoothDeadAct ψ ε) (smoothDeadActDeriv ψ ε) θ) (closedBall 0 R))
    {θ₀ : ParamSpace p} (hθ₀ : θ₀ ∈ smoothDeadChamber p) {γ : ℝ → ParamSpace p}
    (hγ0 : γ 0 = θ₀) (hγc : Continuous γ)
    (hγd : ∀ t ≥ 0, HasDerivAt γ
      (centralSmoothActField p (smoothDeadAct ψ ε) (smoothDeadActDeriv ψ ε) (γ t)) t) :
    let s : ℝ → ℝ := fun t ↦ preact p (γ t) 0 0
    (∀ t ≥ 0, 0 < s t) ∧
    (∀ t ≥ 0, 3 < kinkSlope p 0 (wPart p (γ t))) ∧
    AntitoneOn s (Ici 0) ∧
    (∀ t ≥ 0, ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p (γ t) a b < -2) ∧
    Tendsto s atTop (𝓝 0) ∧
    (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
      dist (γ t₁) (γ t₂) ≤ s t₁ + (Real.sqrt p / 12) * s t₁ ^ 2) := by
  intro s
  let σ : ℝ → ℝ := smoothDeadAct ψ ε
  let σ' : ℝ → ℝ := smoothDeadActDeriv ψ ε
  let F_c : ParamSpace p → ParamSpace p := centralSmoothActField p σ σ'
  have hs_pos : ∀ t ≥ 0, 0 < s t := fun t ht ↦ by
    by_contra! hle
    let S₀ : Set ℝ := {r : ℝ | 0 ≤ r ∧ s r ≤ 0}
    have hS_ne : S₀.Nonempty := ⟨t, ht, hle⟩
    have hS_bdd : BddBelow S₀ := ⟨0, fun _ h ↦ h.1⟩
    have hS_closed : IsClosed S₀ :=
      isClosed_Ici.inter (isClosed_Iic.preimage ((continuous_preact 0 0).comp hγc))
    let t_star : ℝ := sInf S₀
    have ht_mem : t_star ∈ S₀ := hS_closed.csInf_mem hS_ne hS_bdd
    have hs0_pos : 0 < s 0 := by dsimp only [s]; rw [hγ0]; exact hθ₀.1
    have ht_pos : 0 < t_star := lt_of_le_of_ne ht_mem.1 fun h ↦ by
      have := ht_mem.2; rw [← h] at this; linarith only [hs0_pos, this]
    have hs_lt : ∀ r ∈ Ico 0 t_star, 0 < s r := fun r hr ↦ by
      by_contra! hler
      exact absurd (csInf_le hS_bdd ⟨hr.1, hler⟩) (not_le_of_gt hr.2)
    have hs_eq0 : s t_star = 0 := by
      refine le_antisymm ht_mem.2 ?_
      have hev : ∀ᶠ r in 𝓝[<] t_star, 0 ≤ s r :=
        Filter.Eventually.mono (Ico_mem_nhdsLT ht_pos) fun r hr ↦ (hs_lt r hr).le
      exact ge_of_tendsto (((continuous_preact 0 0).comp
        hγc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
    let η₁ : ℝ → ParamSpace p := fun r ↦ γ (t_star - r)
    let η₂ : ℝ → ParamSpace p := fun _ ↦ γ t_star
    have hη₁ : ∀ r ∈ Icc 0 t_star, HasDerivAt η₁ (-F_c (η₁ r)) r := fun r hr ↦ by
      have hsub : HasDerivAt (fun x : ℝ ↦ t_star - x) (-1) r :=
        (hasDerivAt_id r).const_sub t_star
      exact ((hγd (t_star - r) (sub_nonneg.mpr hr.2)).scomp r hsub).congr_deriv
        (neg_one_smul ℝ _)
    have hFc0 : F_c (γ t_star) = 0 :=
      centralSmoothActField_eq_zero_of_nonpos hψ hε hs_eq0.le
    have hη₂ : ∀ r ∈ Icc 0 t_star, HasDerivAt η₂ (-F_c (η₂ r)) r := fun r _ ↦ by
      simpa [η₂, hFc0] using hasDerivAt_const r (γ t_star)
    have heq := eqOn_of_ode_closedBall hLip_neg ht_pos.le hη₁ hη₂
      (by dsimp only [η₁, η₂]; rw [sub_zero]) t_star ⟨ht_pos.le, le_rfl⟩
    have h0eq : θ₀ = γ t_star := by
      dsimp only [η₁, η₂] at heq
      rwa [sub_self, hγ0] at heq
    have : preact p θ₀ 0 0 = 0 := by rw [h0eq]; exact hs_eq0
    linarith only [hθ₀.1, this]
  let g_fn : ℝ → ℝ := fun t ↦ kinkSlope p 0 (wPart p (γ t))
  have hs_d : ∀ t ≥ 0, HasDerivAt s
      (-(2 / (p : ℝ) ^ 2) * σ' (s t) * lossSlope p 0 (σ (s t)) (wPart p (γ t))) t :=
    fun t ht ↦ by
      have hfun : (⇑(preactCLM p 0 0) ∘ γ) = s := by ext r; simp [s, preactCLM_apply]
      have hd := (preactCLM p 0 0).hasFDerivAt.comp_hasDerivAt t (hγd t ht)
      rw [hfun] at hd
      refine hd.congr_deriv ?_
      rw [preactCLM_apply 0 0]
      change preact p (centralSmoothActField p σ σ' (γ t)) 0 0 = _
      rw [centralSmoothActField_def, smoothedGateGrad_def, preact_def]
      simp only [map_neg, map_smul, uPart_mkParam, vPart_mkParam, PiLp.neg_apply,
        PiLp.smul_apply, smul_eq_mul, eVec_apply, ite_true, mul_one, add_zero]
      ring
  have hg_d : ∀ t ≥ 0, HasDerivAt g_fn
      (-(σ (s t) / (p : ℝ) ^ 2) * (1 - softmaxProb p (σ (s t)) (wPart p (γ t)) 0)) t :=
    fun t ht ↦ hasDerivAt_kinkSlope_zero_along (hγd t ht)
  let Φ : ℝ → ℝ := fun t ↦ g_fn t ^ 2 - s t ^ 2 / 2
  have hΦ_d : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ g_fn t → 0 ≤ deriv Φ t := fun {t} ht hg ↦ by
    have hdt : HasDerivAt Φ ((2 / (p : ℝ) ^ 2) * (s t * σ' (s t) *
        lossSlope p 0 (σ (s t)) (wPart p (γ t)) -
        g_fn t * σ (s t) * (1 - softmaxProb p (σ (s t)) (wPart p (γ t)) 0))) t := by
      refine (((hg_d t ht).pow 2).sub (((hs_d t ht).pow 2).div_const 2)).congr_deriv ?_
      ring
    rw [hdt.deriv]
    have hact_nn : 0 ≤ σ (s t) := smoothDeadAct_nonneg hψ hε _
    have hact_le : σ (s t) ≤ s t * σ' (s t) :=
      smoothDeadAct_le_mul_smoothDeadActDeriv hψ hε (hs_pos t ht).le
    have hD_ge : g_fn t ≤ lossSlope p 0 (σ (s t)) (wPart p (γ t)) :=
      kinkSlope_le_lossSlope_of_nonneg 0 hact_nn (wPart p (γ t))
    have hq0_pos : 0 < softmaxProb p (σ (s t)) (wPart p (γ t)) 0 := softmaxProb_pos _ _ _
    have hq0_le : softmaxProb p (σ (s t)) (wPart p (γ t)) 0 ≤ 1 := softmaxProb_le_one _ _ _
    have h1 : g_fn t * σ (s t) * (1 - softmaxProb p (σ (s t)) (wPart p (γ t)) 0) ≤
        g_fn t * σ (s t) :=
      mul_le_of_le_one_right (mul_nonneg hg hact_nn) (by linarith only [hq0_pos])
    have h2 : g_fn t * σ (s t) ≤ lossSlope p 0 (σ (s t)) (wPart p (γ t)) * (s t * σ' (s t)) :=
      mul_le_mul hD_ge hact_le hact_nn (hg.trans hD_ge)
    have h3 : g_fn t * σ (s t) * (1 - softmaxProb p (σ (s t)) (wPart p (γ t)) 0) ≤
        s t * σ' (s t) * lossSlope p 0 (σ (s t)) (wPart p (γ t)) := by
      linarith only [h1, h2]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h3)
  have hg_gt3 : ∀ t ≥ 0, 3 < g_fn t := by
    have hg0_val : g_fn 0 = kinkSlope p 0 (wPart p θ₀) := by dsimp only [g_fn]; rw [hγ0]
    have hs0_val : s 0 = preact p θ₀ 0 0 := by dsimp only [s]; rw [hγ0]
    have hg0_3 : 3 < g_fn 0 := by
      have h9 : 9 < g_fn 0 ^ 2 := by
        have := hθ₀.2.2.2.2
        rw [← hg0_val, ← hs0_val] at this
        linarith only [this, sq_nonneg (s 0)]
      have hg0_pos : 0 < g_fn 0 := by rw [hg0_val]; exact hθ₀.2.2.2.1
      nlinarith
    by_contra! hle
    obtain ⟨t, ht, hle3⟩ := hle
    let Sγ : Set ℝ := {r : ℝ | 0 ≤ r ∧ g_fn r ≤ 3}
    have hSγ_ne : Sγ.Nonempty := ⟨t, ht, hle3⟩
    have hSγ_bdd : BddBelow Sγ := ⟨0, fun _ h ↦ h.1⟩
    have hSγ_closed : IsClosed Sγ :=
      isClosed_Ici.inter (isClosed_Iic.preimage (continuous_kinkSlope_zero.comp hγc))
    let r_star : ℝ := sInf Sγ
    have hr_mem : r_star ∈ Sγ := hSγ_closed.csInf_mem hSγ_ne hSγ_bdd
    have hr_pos : 0 < r_star := lt_of_le_of_ne hr_mem.1 fun h ↦ by
      have := hr_mem.2; rw [← h] at this; linarith only [hg0_3, this]
    have hr_ge : ∀ r ∈ Icc 0 r_star, 3 ≤ g_fn r := fun r hr ↦ by
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · by_contra! hlt3
        have hev : ∀ᶠ u in 𝓝[<] r_star, 3 < g_fn u :=
          Filter.Eventually.mono (Ico_mem_nhdsLT hr_pos) fun u hu ↦ by
            by_contra! hle3'
            exact absurd (csInf_le hSγ_bdd ⟨hu.1, hle3'⟩) (not_le_of_gt hu.2)
        have hge3 : 3 ≤ g_fn r_star := ge_of_tendsto
          ((continuous_kinkSlope_zero.comp hγc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (hev.mono fun _ h ↦ h.le)
        linarith only [hlt3, hge3]
      · by_contra! hlt3
        exact absurd (csInf_le hSγ_bdd ⟨hr.1, hlt3.le⟩) (not_le_of_gt hlt)
    have hΦ_cont : ContinuousOn Φ (Icc 0 r_star) :=
      ((continuous_kinkSlope_zero.comp hγc).pow 2).sub
        (((continuous_preact 0 0).comp hγc).pow 2 |>.div_const 2) |>.continuousOn
    have hΦ_diff : DifferentiableOn ℝ Φ (interior (Icc 0 r_star)) := fun r hr ↦ by
      rw [interior_Icc] at hr
      exact (((hg_d r hr.1.le).pow 2).sub
        (((hs_d r hr.1.le).pow 2).div_const 2)).differentiableAt.differentiableWithinAt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 r_star) hΦ_cont hΦ_diff
      (fun r hr ↦ hΦ_d (interior_subset hr).1 (by linarith only [hr_ge r (interior_subset hr)]))
    have h0r := hmono ⟨le_rfl, hr_pos.le⟩ ⟨hr_pos.le, le_rfl⟩ hr_pos.le
    have hΦ0 : 9 < Φ 0 := by
      dsimp only [Φ]; rw [hg0_val, hs0_val]; exact hθ₀.2.2.2.2
    have hΦr : Φ r_star ≤ 9 := by
      have h3 : g_fn r_star = 3 := le_antisymm hr_mem.2 (hr_ge r_star ⟨hr_pos.le, le_rfl⟩)
      dsimp only [Φ]; rw [h3]; linarith only [sq_nonneg (s r_star)]
    linarith only [h0r, hΦ0, hΦr]
  have hs_ant : AntitoneOn s (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      ((continuous_preact 0 0).comp hγc).continuousOn
      (fun t ht ↦ (hs_d t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := interior_subset ht
    have h' : 0 ≤ σ' (s t) := smoothDeadActDeriv_nonneg hψ hε (s t)
    have hD : 0 ≤ lossSlope p 0 (σ (s t)) (wPart p (γ t)) := by
      have := kinkSlope_le_lossSlope_of_nonneg 0 (smoothDeadAct_nonneg hψ hε (s t))
        (wPart p (γ t))
      linarith only [this, hg_gt3 t ht0]
    nlinarith [show (0 : ℝ) ≤ 2 / (p : ℝ) ^ 2 by positivity, mul_nonneg h' hD]
  have hconst_zero_Ici : ∀ {φ : ℝ → ℝ}, (∀ t ≥ 0, HasDerivAt φ 0 t) →
      ∀ t ≥ 0, φ t = φ 0 := fun {φ} hd t ht ↦ by
    have hc : ContinuousOn φ (Icc 0 t) := fun r hr ↦ (hd r hr.1).continuousAt.continuousWithinAt
    have h1 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hc
      (fun r hr ↦ (hd r (interior_subset hr).1).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
    have h2 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hc
      (fun r hr ↦ (hd r (interior_subset hr).1).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
    exact le_antisymm (h2 ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht) (h1 ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)
  have huv_eq : ∀ t ≥ 0, uPart p (γ t) 0 - vPart p (γ t) 0 =
      uPart p θ₀ 0 - vPart p θ₀ 0 := fun t ht ↦ by
    have hd : ∀ r ≥ 0, HasDerivAt (fun τ ↦ uPart p (γ τ) 0 - vPart p (γ τ) 0) 0 r :=
      fun r hr ↦ by
        have h1 := ((EuclideanSpace.proj 0).comp (uPart p)).hasFDerivAt.comp_hasDerivAt r
          (hγd r hr)
        have h2 := ((EuclideanSpace.proj 0).comp (vPart p)).hasFDerivAt.comp_hasDerivAt r
          (hγd r hr)
        refine (h1.sub h2).congr_deriv ?_
        simp [centralSmoothActField_def, smoothedGateGrad_def, mkParam_def]
    simpa only [hγ0] using hconst_zero_Ici hd t ht
  have hu_ne : ∀ j : ZMod p, j ≠ 0 → ∀ t ≥ 0, uPart p (γ t) j = uPart p θ₀ j :=
    fun j hj t ht ↦ by
      have hd : ∀ r ≥ 0, HasDerivAt (fun τ ↦ uPart p (γ τ) j) 0 r := fun r hr ↦ by
        refine (((EuclideanSpace.proj j).comp (uPart p)).hasFDerivAt.comp_hasDerivAt r
          (hγd r hr)).congr_deriv ?_
        simp [centralSmoothActField_def, smoothedGateGrad_def, mkParam_def, hj]
      simpa only [hγ0] using hconst_zero_Ici hd t ht
  have hv_ne : ∀ j : ZMod p, j ≠ 0 → ∀ t ≥ 0, vPart p (γ t) j = vPart p θ₀ j :=
    fun j hj t ht ↦ by
      have hd : ∀ r ≥ 0, HasDerivAt (fun τ ↦ vPart p (γ τ) j) 0 r := fun r hr ↦ by
        refine (((EuclideanSpace.proj j).comp (vPart p)).hasFDerivAt.comp_hasDerivAt r
          (hγd r hr)).congr_deriv ?_
        simp [centralSmoothActField_def, smoothedGateGrad_def, mkParam_def, hj]
      simpa only [hγ0] using hconst_zero_Ici hd t ht
  have hu0_le : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → uPart p (γ t₂) 0 ≤ uPart p (γ t₁) 0 := by
    intro t₁ t₂ ht₁ ht₁₂
    have hsle : s t₂ ≤ s t₁ := hs_ant ht₁ (ht₁.trans ht₁₂) ht₁₂
    have hdif := (huv_eq t₂ (ht₁.trans ht₁₂)).trans (huv_eq t₁ ht₁).symm
    simp only [s, preact_def] at hsle
    linarith only [hsle, hdif]
  have hv0_le : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → vPart p (γ t₂) 0 ≤ vPart p (γ t₁) 0 := by
    intro t₁ t₂ ht₁ ht₁₂
    have hsle : s t₂ ≤ s t₁ := hs_ant ht₁ (ht₁.trans ht₁₂) ht₁₂
    have hdif := (huv_eq t₂ (ht₁.trans ht₁₂)).trans (huv_eq t₁ ht₁).symm
    simp only [s, preact_def] at hsle
    linarith only [hsle, hdif]
  have hoff : ∀ t ≥ 0, ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p (γ t) a b < -2 := by
    intro t ht a b hab
    have hlt0 := hθ₀.2.2.1 a b hab
    rw [preact_def] at hlt0 ⊢
    by_cases ha : a = 0
    · subst ha; have hb : b ≠ 0 := fun h ↦ hab (Prod.ext rfl h)
      rw [hv_ne b hb t ht]
      have hu0 : uPart p (γ 0) 0 = uPart p θ₀ 0 := by rw [hγ0]
      linarith only [hu0_le le_rfl ht, hu0, hlt0]
    · by_cases hb : b = 0
      · subst hb; rw [hu_ne a ha t ht]
        have hv0 : vPart p (γ 0) 0 = vPart p θ₀ 0 := by rw [hγ0]
        linarith only [hv0_le le_rfl ht, hv0, hlt0]
      · rw [hu_ne a ha t ht, hv_ne b hb t ht]; exact hlt0
  have hs_tend : Tendsto s atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hreach : ∃ T ≥ 0, s T < δ := by
      by_contra! hge
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
      let c_δ : ℝ := (6 / (p : ℝ) ^ 2) * ψ (δ / ε)
      have hcδ : 0 < c_δ := mul_pos (by positivity) (hψ.pos_of_pos (div_pos hδ hε))
      let T : ℝ := s 0 / c_δ + 1
      have hT0 : 0 ≤ T := by
        dsimp only [T]
        exact add_nonneg (div_nonneg (hs_pos 0 le_rfl).le hcδ.le) zero_le_one
      let φ : ℝ → ℝ := fun r ↦ s r + c_δ * r
      have hφd : ∀ r ∈ Icc 0 T, HasDerivAt φ
          (-(2 / (p : ℝ) ^ 2) * σ' (s r) * lossSlope p 0 (σ (s r)) (wPart p (γ r)) + c_δ) r :=
        fun r hr ↦ (hs_d r hr.1).add ((hasDerivAt_id r).const_mul c_δ |>.congr_deriv (by simp))
      have hnonpos : ∀ r ∈ Icc 0 T,
          -(2 / (p : ℝ) ^ 2) * σ' (s r) * lossSlope p 0 (σ (s r)) (wPart p (γ r)) + c_δ ≤ 0 :=
        fun r hr ↦ by
          have hsr := hge r hr.1
          have hψ_le : ψ (δ / ε) ≤ σ' (s r) := by
            have h1 : ψ (δ / ε) ≤ ψ (s r / ε) := hψ.monotone (div_le_div_of_nonneg_right hsr hε.le)
            have h2 : 0 ≤ (s r / ε) * deriv ψ (s r / ε) :=
              mul_nonneg (div_nonneg (hs_pos r hr.1).le hε.le) (hψ.deriv_nonneg _)
            dsimp only [σ']
            rw [smoothDeadActDeriv_def]
            linarith only [h1, h2]
          have hD_ge : 3 ≤ lossSlope p 0 (σ (s r)) (wPart p (γ r)) := by
            have h1 := kinkSlope_le_lossSlope_of_nonneg 0 (smoothDeadAct_nonneg hψ hε (s r))
              (wPart p (γ r))
            linarith only [h1, hg_gt3 r hr.1]
          have hprod : 3 * ψ (δ / ε) ≤ σ' (s r) * lossSlope p 0 (σ (s r)) (wPart p (γ r)) := by
            have hψ_nn : 0 ≤ ψ (δ / ε) := (hψ.mem_Icc _).1
            have h1 : ψ (δ / ε) * 3 ≤ σ' (s r) * lossSlope p 0 (σ (s r)) (wPart p (γ r)) :=
              mul_le_mul hψ_le hD_ge (by positivity) (hψ_nn.trans hψ_le)
            linarith only [h1]
          have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2 / (p : ℝ) ^ 2)
          have hc_eq : (2 / (p : ℝ) ^ 2) * (3 * ψ (δ / ε)) = c_δ := by dsimp only [c_δ]; ring
          linarith only [hmul, hc_eq]
      have hant := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        (((continuous_preact 0 0).comp hγc).add
          (continuous_const.mul continuous_id)).continuousOn
        (fun r hr ↦ (hφd r (interior_subset hr)).hasDerivWithinAt)
        (fun r hr ↦ hnonpos r (interior_subset hr))
      have h0T := hant ⟨le_rfl, hT0⟩ ⟨hT0, le_rfl⟩ hT0
      have hval : c_δ * T = s 0 + c_δ := by dsimp only [T]; field_simp [hcδ.ne']
      have h0T' : s T + c_δ * T ≤ s 0 + c_δ * 0 := h0T
      have hsT : s T < 0 := by linarith only [h0T', hval, hcδ]
      linarith only [hsT, hs_pos T hT0]
    obtain ⟨T, hT0, hTs⟩ := hreach
    refine ⟨T, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hs_pos t (hT0.trans ht))]
    exact (hs_ant hT0 (hT0.trans ht) ht).trans_lt hTs
  have htail : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
      dist (γ t₁) (γ t₂) ≤ s t₁ + (Real.sqrt p / 12) * s t₁ ^ 2 := fun t₁ t₂ ht₁ ht₁₂ ↦ by
    let d : ParamSpace p := γ t₂ - γ t₁
    have hu_part : ‖uPart p d‖ ≤ s t₁ / 2 := by
      have h00 : uPart p d = uPart p d 0 • eVec p 0 := by
        ext j; by_cases hj : j = 0
        · subst hj; simp [eVec_apply]
        · simp only [d, map_sub, PiLp.sub_apply, PiLp.smul_apply, eVec_apply, hj, ite_false,
            smul_eq_mul, mul_zero, hu_ne j hj t₂ (ht₁.trans ht₁₂), hu_ne j hj t₁ ht₁, sub_self]
      rw [h00, norm_smul, norm_eVec, mul_one, Real.norm_eq_abs]
      have hs1 := hs_ant ht₁ (ht₁.trans ht₁₂) ht₁₂
      have hs2_pos := hs_pos t₂ (ht₁.trans ht₁₂)
      have hdif := (huv_eq t₂ (ht₁.trans ht₁₂)).trans (huv_eq t₁ ht₁).symm
      have heq_u : uPart p d 0 = (s t₂ - s t₁) / 2 := by
        simp only [d, map_sub, PiLp.sub_apply, s, preact_def]; linarith only [hdif]
      rw [heq_u, abs_le]; constructor <;> linarith only [hs1, hs2_pos]
    have hv_part : ‖vPart p d‖ ≤ s t₁ / 2 := by
      have h00 : vPart p d = vPart p d 0 • eVec p 0 := by
        ext j; by_cases hj : j = 0
        · subst hj; simp [eVec_apply]
        · simp only [d, map_sub, PiLp.sub_apply, PiLp.smul_apply, eVec_apply, hj, ite_false,
            smul_eq_mul, mul_zero, hv_ne j hj t₂ (ht₁.trans ht₁₂), hv_ne j hj t₁ ht₁, sub_self]
      rw [h00, norm_smul, norm_eVec, mul_one, Real.norm_eq_abs]
      have hs1 := hs_ant ht₁ (ht₁.trans ht₁₂) ht₁₂
      have hs2_pos := hs_pos t₂ (ht₁.trans ht₁₂)
      have hdif := (huv_eq t₂ (ht₁.trans ht₁₂)).trans (huv_eq t₁ ht₁).symm
      have heq_v : vPart p d 0 = (s t₂ - s t₁) / 2 := by
        simp only [d, map_sub, PiLp.sub_apply, s, preact_def]; linarith only [hdif]
      rw [heq_v, abs_le]; constructor <;> linarith only [hs1, hs2_pos]
    have hw_part : ‖wPart p d‖ ≤ (Real.sqrt p / 12) * s t₁ ^ 2 := by
      let ξ : VecSpace p := wPart p d
      let φ_ξ : ℝ → ℝ := fun τ ↦ ⟪ξ, wPart p (γ τ)⟫_ℝ + (‖ξ‖ * Real.sqrt p / 12) * s τ ^ 2
      have hφ_d : ∀ τ ∈ Icc t₁ t₂, HasDerivAt φ_ξ
          (⟪ξ, wPart p (F_c (γ τ))⟫_ℝ + (‖ξ‖ * Real.sqrt p / 12) * (2 * s τ *
            (-(2 / (p : ℝ) ^ 2) * σ' (s τ) *
              lossSlope p 0 (σ (s τ)) (wPart p (γ τ))))) τ := fun τ hτ ↦ by
        have hw_τ : HasDerivAt (fun r ↦ wPart p (γ r)) (wPart p (F_c (γ τ))) τ :=
          (wPart p).hasFDerivAt.comp_hasDerivAt τ (hγd τ (ht₁.trans hτ.1))
        have hin_τ : HasDerivAt (fun r ↦ ⟪ξ, wPart p (γ r)⟫_ℝ) ⟪ξ, wPart p (F_c (γ τ))⟫_ℝ τ :=
          (innerSL ℝ ξ).hasFDerivAt.comp_hasDerivAt τ hw_τ
        exact (hin_τ.add (((hs_d τ (ht₁.trans hτ.1)).pow 2).const_mul
          (‖ξ‖ * Real.sqrt p / 12))).congr_deriv (by ring)
      have hφ_nonpos : ∀ τ ∈ Icc t₁ t₂,
          ⟪ξ, wPart p (F_c (γ τ))⟫_ℝ + (‖ξ‖ * Real.sqrt p / 12) * (2 * s τ *
            (-(2 / (p : ℝ) ^ 2) * σ' (s τ) *
              lossSlope p 0 (σ (s τ)) (wPart p (γ τ)))) ≤ 0 := fun τ hτ ↦ by
        have hτ0 : 0 ≤ τ := ht₁.trans hτ.1
        have hcs := real_inner_le_norm ξ (wPart p (F_c (γ τ)))
        have hnw := norm_wPart_centralSmoothActField_le σ σ' (γ τ)
        have hact_nn : 0 ≤ σ (s τ) := smoothDeadAct_nonneg hψ hε _
        rw [abs_of_nonneg hact_nn] at hnw
        have hact_le : σ (s τ) ≤ s τ * σ' (s τ) :=
          smoothDeadAct_le_mul_smoothDeadActDeriv hψ hε (hs_pos τ hτ0).le
        have hD_ge : 3 ≤ lossSlope p 0 (σ (s τ)) (wPart p (γ τ)) := by
          have := kinkSlope_le_lossSlope_of_nonneg 0 hact_nn (wPart p (γ τ))
          linarith only [this, hg_gt3 τ hτ0]
        have hin_le : ⟪ξ, wPart p (F_c (γ τ))⟫_ℝ ≤
            ‖ξ‖ * Real.sqrt p / (p : ℝ) ^ 2 * σ (s τ) := by
          have h1 := hcs.trans (mul_le_mul_of_nonneg_left hnw (norm_nonneg ξ))
          have heq_mul : ‖ξ‖ * (σ (s τ) / (p : ℝ) ^ 2 * Real.sqrt p) =
              ‖ξ‖ * Real.sqrt p / (p : ℝ) ^ 2 * σ (s τ) := by ring
          linarith only [h1, heq_mul]
        have hprod : 3 * σ (s τ) ≤
            s τ * σ' (s τ) * lossSlope p 0 (σ (s τ)) (wPart p (γ τ)) := by
          have hσ'_nn : 0 ≤ s τ * σ' (s τ) :=
            mul_nonneg (hs_pos τ hτ0).le (smoothDeadActDeriv_nonneg hψ hε _)
          calc 3 * σ (s τ) ≤ 3 * (s τ * σ' (s τ)) := by linarith only [hact_le]
            _ ≤ lossSlope p 0 (σ (s τ)) (wPart p (γ τ)) * (s τ * σ' (s τ)) :=
                mul_le_mul_of_nonneg_right hD_ge hσ'_nn
            _ = s τ * σ' (s τ) * lossSlope p 0 (σ (s τ)) (wPart p (γ τ)) := by ring
        have hfac : 0 ≤ ‖ξ‖ * Real.sqrt p / (3 * (p : ℝ) ^ 2) := by positivity
        have heq_t2 : (‖ξ‖ * Real.sqrt p / 12) * (2 * s τ *
            (-(2 / (p : ℝ) ^ 2) * σ' (s τ) * lossSlope p 0 (σ (s τ)) (wPart p (γ τ)))) =
            -(‖ξ‖ * Real.sqrt p / (3 * (p : ℝ) ^ 2)) *
              (s τ * σ' (s τ) * lossSlope p 0 (σ (s τ)) (wPart p (γ τ))) := by ring
        have heq_t1 : ‖ξ‖ * Real.sqrt p / (p : ℝ) ^ 2 * σ (s τ) =
            (‖ξ‖ * Real.sqrt p / (3 * (p : ℝ) ^ 2)) * (3 * σ (s τ)) := by ring
        rw [heq_t2]
        linarith only [hin_le, heq_t1, mul_le_mul_of_nonneg_left hprod hfac]
      have hant := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂)
        (fun τ hτ ↦ (hφ_d τ hτ).continuousAt.continuousWithinAt)
        (fun τ hτ ↦ (hφ_d τ (interior_subset hτ)).hasDerivWithinAt)
        (fun τ hτ ↦ hφ_nonpos τ (interior_subset hτ))
      have h12 := hant ⟨le_rfl, ht₁₂⟩ ⟨ht₁₂, le_rfl⟩ ht₁₂
      have hinner_eq : ⟪ξ, ξ⟫_ℝ = ⟪ξ, wPart p (γ t₂)⟫_ℝ - ⟪ξ, wPart p (γ t₁)⟫_ℝ := by
        simp only [ξ, d, map_sub, inner_sub_right]
      have hsq_le : ‖ξ‖ ^ 2 ≤ ‖ξ‖ * ((Real.sqrt p / 12) * s t₁ ^ 2) := by
        rw [← real_inner_self_eq_norm_sq, hinner_eq]
        dsimp only [φ_ξ] at h12
        nlinarith [sq_nonneg (s t₂), show 0 ≤ ‖ξ‖ * Real.sqrt p / 12 by positivity]
      rcases eq_or_lt_of_le (norm_nonneg ξ) with h0 | hpos
      · rw [← h0]; positivity
      · exact le_of_mul_le_mul_left (by simpa only [sq] using hsq_le) hpos
    have hs1_nn := (hs_pos t₁ ht₁).le
    rw [dist_comm, dist_eq_norm]
    change ‖d‖ ≤ s t₁ + (Real.sqrt p / 12) * s t₁ ^ 2
    rw [← sq_le_sq₀ (norm_nonneg d) (by positivity), norm_sq_eq_parts]
    have hu2 : ‖uPart p d‖ ^ 2 ≤ (s t₁ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_part 2
    have hv2 : ‖vPart p d‖ ^ 2 ≤ (s t₁ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_part 2
    have hw2 : ‖wPart p d‖ ^ 2 ≤ ((Real.sqrt p / 12) * s t₁ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hw_part 2
    have hW_nn : 0 ≤ (Real.sqrt p / 12) * s t₁ ^ 2 := by positivity
    nlinarith
  exact ⟨hs_pos, hg_gt3, hs_ant, hoff, hs_tend, htail⟩

private lemma smooth_chamber_limit {γ : ℝ → ParamSpace p}
    (hs_pos : ∀ t ≥ 0, 0 < preact p (γ t) 0 0)
    (hg_gt3 : ∀ t ≥ 0, 3 < kinkSlope p 0 (wPart p (γ t)))
    (hs_tend : Tendsto (fun t ↦ preact p (γ t) 0 0) atTop (𝓝 0))
    (htail : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
      dist (γ t₁) (γ t₂) ≤ preact p (γ t₁) 0 0 +
        (Real.sqrt p / 12) * preact p (γ t₁) 0 0 ^ 2) :
    ∃ θ_inf : ParamSpace p,
      Tendsto γ atTop (𝓝 θ_inf) ∧
      (∀ t ≥ 0, dist (γ t) θ_inf ≤
        preact p (γ t) 0 0 + (Real.sqrt p / 12) * preact p (γ t) 0 0 ^ 2) ∧
      3 ≤ kinkSlope p 0 (wPart p θ_inf) ∧
      0 < centeredNormSq p θ_inf ∧ θ_inf ≠ 0 := by
  have hcauchy : Cauchy (map γ atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨map_neBot, fun η hη ↦ ?_⟩
    let δ : ℝ := min (η / 5) (min 1 (η / (5 * (Real.sqrt p + 1))))
    have hδ : 0 < δ := by positivity
    have hδ_lt : δ + (Real.sqrt p / 12) * δ ^ 2 < η / 2 := by
      have h1 : δ ≤ η / 5 := min_le_left _ _
      have h2 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have h3 : δ ≤ η / (5 * (Real.sqrt p + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have hsq : δ ^ 2 ≤ δ := by nlinarith
      have h4 : (Real.sqrt p / 12) * δ ^ 2 ≤ (Real.sqrt p + 1) * δ := by
        have hcoef : Real.sqrt p / 12 ≤ Real.sqrt p + 1 := by linarith [Real.sqrt_nonneg p]
        exact mul_le_mul hcoef hsq (sq_nonneg δ) (by positivity)
      have h5 : (Real.sqrt p + 1) * δ ≤ η / 5 := by
        calc (Real.sqrt p + 1) * δ
            ≤ (Real.sqrt p + 1) * (η / (5 * (Real.sqrt p + 1))) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = η / 5 := by field_simp [(by positivity : Real.sqrt p + 1 ≠ 0)]
      linarith only [h1, h4, h5, hη]
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hs_tend) δ hδ
    let T0 := max T 0
    refine ⟨γ '' Ici T0, mem_map.mpr (Filter.mem_atTop_sets.mpr
      ⟨T0, fun t ht ↦ mem_image_of_mem _ ht⟩), fun x hx y hy ↦ ?_⟩
    rcases hx with ⟨t₁, ht₁, rfl⟩
    rcases hy with ⟨t₂, ht₂, rfl⟩
    have hsT0 : preact p (γ T0) 0 0 < δ := by
      have := hT T0 (le_max_left T 0)
      rw [Real.dist_eq, sub_zero, abs_of_pos (hs_pos T0 (le_max_right T 0))] at this
      exact this
    have hbd1 := htail T0 t₁ (le_max_right T 0) ht₁
    have hbd2 := htail T0 t₂ (le_max_right T 0) ht₂
    have hs_nn := (hs_pos T0 (le_max_right T 0)).le
    have hsub_lt : preact p (γ T0) 0 0 +
        (Real.sqrt p / 12) * preact p (γ T0) 0 0 ^ 2 < η / 2 := by
      have hsq : preact p (γ T0) 0 0 ^ 2 ≤ δ ^ 2 := by nlinarith
      have hmul : (Real.sqrt p / 12) * preact p (γ T0) 0 0 ^ 2 ≤
          (Real.sqrt p / 12) * δ ^ 2 := by gcongr
      linarith only [hsT0, hmul, hδ_lt]
    have hd_tri := dist_triangle (γ t₁) (γ T0) (γ t₂)
    rw [dist_comm (γ t₁) (γ T0)] at hd_tri
    exact hd_tri.trans_lt (by linarith only [hd_tri, hbd1, hbd2, hsub_lt])
  obtain ⟨θ_inf, hlim⟩ := CompleteSpace.complete hcauchy
  have htail_lim : ∀ t ≥ 0, dist (γ t) θ_inf ≤
      preact p (γ t) 0 0 + (Real.sqrt p / 12) * preact p (γ t) 0 0 ^ 2 := by
    intro t ht
    refine le_of_tendsto (tendsto_const_nhds.dist hlim) ?_
    filter_upwards [eventually_ge_atTop t] with t₂ ht₂
    exact htail t t₂ ht ht₂
  have hk_lim : 3 ≤ kinkSlope p 0 (wPart p θ_inf) := by
    refine ge_of_tendsto (continuous_kinkSlope_zero.continuousAt.tendsto.comp hlim) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hg_gt3 t ht).le
  have hcn : 0 < centeredNormSq p θ_inf :=
    centeredNormSq_pos_of_kinkSlope_ne_zero θ_inf (by linarith only [hk_lim])
  exact ⟨θ_inf, hlim, htail_lim, hk_lim, hcn, ne_zero_of_centeredNormSq_pos hcn⟩

private lemma smooth_base_limit_symm (hp5 : 5 ≤ p) {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ)
    {ε : ℝ} (hε : 0 < ε) {θ_b : ℝ → ParamSpace p} {θ_binf : ParamSpace p}
    (hb0 : θ_b 0 = deadBasePoint p)
    (hbd : ∀ t ≥ 0, HasDerivAt θ_b
      (centralSmoothActField p (smoothDeadAct ψ ε) (smoothDeadActDeriv ψ ε) (θ_b t)) t)
    (hlim_b : Tendsto θ_b atTop (𝓝 θ_binf))
    (hs_tend_b : Tendsto (fun t ↦ preact p (θ_b t) 0 0) atTop (𝓝 0)) :
    ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
      fourierEnergyFrac p ζ θ_binf = 2 / ((p : ℝ) - 1) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hsymm_b : ∀ t ≥ 0, θ_b t = symmParam p (preact p (θ_b t) 0 0) p
      (wPart p (θ_b t) 0) (wPart p (θ_b t) 1) :=
    smooth_symm_along_central (by omega) hψ hε (by rw [hb0, deadBasePoint_def])
      hbd fun t _ ↦ smoothDeadAct_nonneg hψ hε _
  have hθb_inf_symm : θ_binf = symmParam p 0 p (wPart p θ_binf 0) (wPart p θ_binf 1) := by
    apply eq_of_parts_eq
    · ext j; by_cases hj : j = 0
      · subst hj
        have h1 : Tendsto (fun t ↦ uPart p (θ_b t) 0) atTop (𝓝 (uPart p θ_binf 0)) :=
          ((EuclideanSpace.proj 0).continuous.comp (uPart p).continuous).continuousAt.tendsto.comp
            hlim_b
        have h2 : Tendsto (fun t ↦ uPart p (θ_b t) 0) atTop (𝓝 0) := by
          have heq : (fun t ↦ uPart p (θ_b t) 0) =ᶠ[atTop]
              fun t ↦ preact p (θ_b t) 0 0 / 2 := by
            filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
            rw [hsymm_b t ht, uPart_symmParam]; simp
          simpa using (hs_tend_b.div_const 2).congr' heq.symm
        rw [uPart_symmParam]; simpa using tendsto_nhds_unique h1 h2
      · have h1 : Tendsto (fun t ↦ uPart p (θ_b t) j) atTop (𝓝 (uPart p θ_binf j)) :=
          ((EuclideanSpace.proj j).continuous.comp (uPart p).continuous).continuousAt.tendsto.comp
            hlim_b
        have h2 : Tendsto (fun t ↦ uPart p (θ_b t) j) atTop (𝓝 (-(p : ℝ))) :=
          tendsto_const_nhds.congr' <| (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
            dsimp only; rw [hsymm_b t ht, uPart_symmParam]; simp [hj]
        rw [uPart_symmParam]; simpa [hj] using tendsto_nhds_unique h1 h2
    · ext j; by_cases hj : j = 0
      · subst hj
        have h1 : Tendsto (fun t ↦ vPart p (θ_b t) 0) atTop (𝓝 (vPart p θ_binf 0)) :=
          ((EuclideanSpace.proj 0).continuous.comp (vPart p).continuous).continuousAt.tendsto.comp
            hlim_b
        have h2 : Tendsto (fun t ↦ vPart p (θ_b t) 0) atTop (𝓝 0) := by
          have heq : (fun t ↦ vPart p (θ_b t) 0) =ᶠ[atTop]
              fun t ↦ preact p (θ_b t) 0 0 / 2 := by
            filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
            rw [hsymm_b t ht, vPart_symmParam]; simp
          simpa using (hs_tend_b.div_const 2).congr' heq.symm
        rw [vPart_symmParam]; simpa using tendsto_nhds_unique h1 h2
      · have h1 : Tendsto (fun t ↦ vPart p (θ_b t) j) atTop (𝓝 (vPart p θ_binf j)) :=
          ((EuclideanSpace.proj j).continuous.comp (vPart p).continuous).continuousAt.tendsto.comp
            hlim_b
        have h2 : Tendsto (fun t ↦ vPart p (θ_b t) j) atTop (𝓝 (-(p : ℝ))) :=
          tendsto_const_nhds.congr' <| (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
            dsimp only; rw [hsymm_b t ht, vPart_symmParam]; simp [hj]
        rw [vPart_symmParam]; simpa [hj] using tendsto_nhds_unique h1 h2
    · ext j; by_cases hj : j = 0
      · subst hj; rw [wPart_symmParam]; simp
      · have h1 : Tendsto (fun t ↦ wPart p (θ_b t) j) atTop (𝓝 (wPart p θ_binf j)) :=
          ((EuclideanSpace.proj j).continuous.comp (wPart p).continuous).continuousAt.tendsto.comp
            hlim_b
        have h2 : Tendsto (fun t ↦ wPart p (θ_b t) j) atTop (𝓝 (wPart p θ_binf 1)) :=
          (((EuclideanSpace.proj 1).continuous.comp (wPart p).continuous).continuousAt.tendsto.comp
            hlim_b).congr' <| (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
              dsimp only; rw [hsymm_b t ht, wPart_symmParam]; simp [hj]
        rw [wPart_symmParam]; simp [hj, tendsto_nhds_unique h1 h2]
  intro ζ h1 h2
  rw [hθb_inf_symm]
  exact (fourierEnergyFrac_symmParam hp5 (Or.inl (by positivity))).2 ζ h1 h2

end SmoothChamberProps

/-- **Smooth Dead-Zone Activation Theorem (`thm:app-smoothing`)**: for every prime `p ≥ 5`,
smoothing scale `ε > 0`, and `C^∞` dead-zone cutoff `ψ`, replacing ReLU by
`σ_ε(z) = z * ψ(z / ε)` yields a nonempty open set `U ⊆ initActiveSet p` with positive
conditional Gaussian probability containing `deadBasePoint p` such that the unique global
gradient-flow trajectory from every `θ₀ ∈ U` converges to a finite nonzero limit `θ_inf` with
`fourierEnergyFrac p ζ θ_inf ≤ 1 - δ₀` (`< 1`) for all `1 ≤ ζ ≤ (p - 1) / 2`, failing
single-frequency purity, and attaining exact `2 / (p - 1)` Fourier energy fractions at
`deadBasePoint p`. -/
theorem thm_app_smoothing (p : ℕ) [NeZero p] (_hp_prime : p.Prime) (hp5 : 5 ≤ p)
    {ε : ℝ} (hε : 0 < ε) {ψ : ℝ → ℝ} (hψ : IsDeadZoneCutoff ψ) :
    ∃ U : Set (ParamSpace p), ∃ δ₀ : ℝ,
      0 < δ₀ ∧ IsOpen U ∧ U.Nonempty ∧ U ⊆ initActiveSet p ∧
      0 < (stdGaussianParam p)[U | initActiveSet p] ∧ deadBasePoint p ∈ U ∧
      ∀ θ₀ ∈ U,
        ∃ θ_traj : ℝ → ParamSpace p, ∃ θ_inf : ParamSpace p,
          θ_traj 0 = θ₀ ∧
          (∀ t ≥ 0, HasDerivAt θ_traj
            (-gradient (smoothedLoss p (smoothDeadAct ψ ε)) (θ_traj t)) t) ∧
          (∀ η : ℝ → ParamSpace p, η 0 = θ₀ →
            (∀ t ≥ 0, HasDerivAt η
              (-gradient (smoothedLoss p (smoothDeadAct ψ ε)) (η t)) t) →
            ∀ t ≥ 0, η t = θ_traj t) ∧
          Tendsto θ_traj atTop (𝓝 θ_inf) ∧
          θ_inf ≠ 0 ∧ 0 < centeredNormSq p θ_inf ∧
          (∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
            fourierEnergyFrac p ζ θ_inf ≤ 1 - δ₀) ∧
          (∃ θhat : ParamSpace p,
            Tendsto (fun t : ℝ ↦ ‖θ_traj t‖⁻¹ • θ_traj t) atTop (𝓝 θhat) ∧
            ¬ ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧ ∀ δ > 0, IsFreqPure p δ ζ θhat) ∧
          (θ₀ = deadBasePoint p →
            ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
              fourierEnergyFrac p ζ θ_inf = 2 / ((p : ℝ) - 1)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith only [this]
  let δ₀ : ℝ := (1 - 2 / ((p : ℝ) - 1)) / 2
  have h2div : 2 / ((p : ℝ) - 1) < 1 := by
    rw [div_lt_one hp1_pos]
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith only [this]
  have hδ₀ : 0 < δ₀ := half_pos (sub_pos.mpr h2div)
  let σ : ℝ → ℝ := smoothDeadAct ψ ε
  let σ' : ℝ → ℝ := smoothDeadActDeriv ψ ε
  let F_c : ParamSpace p → ParamSpace p := centralSmoothActField p σ σ'
  let F_full : ParamSpace p → ParamSpace p := smoothedLossField p σ σ'
  have hLip_c : ∀ R ≥ 0, ∃ K : ℝ≥0, LipschitzOnWith K F_c (closedBall 0 R) := fun R _ ↦
    lipschitzOnWith_closedBall_of_contDiff (contDiff_centralSmoothActField hψ ε) R
  have hLip_neg : ∀ R ≥ 0, ∃ K : ℝ≥0, LipschitzOnWith K (fun θ ↦ -F_c θ) (closedBall 0 R) :=
    fun R _ ↦ lipschitzOnWith_closedBall_of_contDiff (contDiff_centralSmoothActField hψ ε).neg R
  obtain ⟨C_c, hCc_nn, hGrow_c⟩ := linearGrowth_centralSmoothActField (p := p) hψ ε
  have hex_c : ∀ θ₀ : ParamSpace p, ∃ γ : ℝ → ParamSpace p,
      γ 0 = θ₀ ∧ Continuous γ ∧ (∀ t ≥ 0, HasDerivAt γ (F_c (γ t)) t) ∧
      (∀ η : ℝ → ParamSpace p, η 0 = θ₀ → (∀ t ≥ 0, HasDerivAt η (F_c (η t)) t) →
        ∀ t ≥ 0, η t = γ t) :=
    fun θ₀ ↦ existsUnique_global_odeSol hLip_c hCc_nn le_rfl hGrow_c θ₀
  choose θ_c hθc0 hθcc hθcd hθcu using hex_c
  have hLip_full : ∀ R ≥ 0, ∃ K : ℝ≥0, LipschitzOnWith K F_full (closedBall 0 R) := fun R _ ↦
    lipschitzOnWith_closedBall_of_contDiff (contDiff_smoothedLossField hψ ε) R
  let V_sm : Set (ParamSpace p) := smoothDeadChamber p
  have hV_open : IsOpen V_sm := isOpen_smoothDeadChamber
  have hV_sub : V_sm ⊆ initActiveSet p := fun _ hθ ↦
    mem_initActiveSet_iff.mpr (isInitiallyActive_iff.mpr ⟨0, 0, hθ.1⟩)
  have hbase_mem : deadBasePoint p ∈ V_sm := deadBasePoint_mem_smoothDeadChamber hp5
  have hV_props : ∀ θ₀ ∈ V_sm,
      (∀ t ≥ 0, 0 < preact p (θ_c θ₀ t) 0 0) ∧
      (∀ t ≥ 0, 3 < kinkSlope p 0 (wPart p (θ_c θ₀ t))) ∧
      AntitoneOn (fun t ↦ preact p (θ_c θ₀ t) 0 0) (Ici 0) ∧
      (∀ t ≥ 0, ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p (θ_c θ₀ t) a b < -2) ∧
      Tendsto (fun t ↦ preact p (θ_c θ₀ t) 0 0) atTop (𝓝 0) ∧
      (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
        dist (θ_c θ₀ t₁) (θ_c θ₀ t₂) ≤
          preact p (θ_c θ₀ t₁) 0 0 + (Real.sqrt p / 12) * preact p (θ_c θ₀ t₁) 0 0 ^ 2) :=
    fun θ₀ hθ₀ ↦ smooth_chamber_props hψ hε hLip_neg hθ₀ (hθc0 θ₀) (hθcc θ₀) (hθcd θ₀)
  have hlim_exists : ∀ θ₀ : ParamSpace p, ∃ θ_inf : ParamSpace p,
      θ₀ ∈ V_sm →
        Tendsto (θ_c θ₀) atTop (𝓝 θ_inf) ∧
        (∀ t ≥ 0, dist (θ_c θ₀ t) θ_inf ≤
          preact p (θ_c θ₀ t) 0 0 + (Real.sqrt p / 12) * preact p (θ_c θ₀ t) 0 0 ^ 2) ∧
        3 ≤ kinkSlope p 0 (wPart p θ_inf) ∧
        0 < centeredNormSq p θ_inf ∧ θ_inf ≠ 0 := by
    intro θ₀
    by_cases hθ₀ : θ₀ ∈ V_sm
    · obtain ⟨hs_pos, hg_gt3, _, _, hs_tend, htail⟩ := hV_props θ₀ hθ₀
      obtain ⟨θ_inf, hlim, htail_lim, hk_lim, hcn, hne0⟩ :=
        smooth_chamber_limit hs_pos hg_gt3 hs_tend htail
      exact ⟨θ_inf, fun _ ↦ ⟨hlim, htail_lim, hk_lim, hcn, hne0⟩⟩
    · exact ⟨0, fun h ↦ absurd h hθ₀⟩
  choose θ_inf hθ_inf using hlim_exists
  let θ_base : ParamSpace p := deadBasePoint p
  let θ_b : ℝ → ParamSpace p := θ_c θ_base
  let θ_binf : ParamSpace p := θ_inf θ_base
  obtain ⟨hlim_b, _, _, hcn_b, _⟩ := hθ_inf θ_base hbase_mem
  obtain ⟨hs_pos_b, _, _, _, hs_tend_b, _⟩ := hV_props θ_base hbase_mem
  have hfrac_b : ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
      fourierEnergyFrac p ζ θ_binf = 2 / ((p : ℝ) - 1) :=
    smooth_base_limit_symm hp5 hψ hε (hθc0 θ_base) (hθcd θ_base) hlim_b hs_tend_b
  have hfrac_ev : ∀ᶠ θ in 𝓝 θ_binf,
      0 < centeredNormSq p θ ∧
      ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 → fourierEnergyFrac p ζ θ < 1 - δ₀ :=
    eventually_centeredNormSq_pos_and_fourierEnergyFrac_lt hcn_b fun ζ h1 h2 ↦ by
      rw [hfrac_b ζ h1 h2]; dsimp only [δ₀]; linarith only [h2div]
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.mem_nhds_iff.mp hfrac_ev
  let δ_s : ℝ := min (ρ / 6) (min 1 (ρ / (6 * (Real.sqrt p + 1))))
  have hδs : 0 < δ_s := by positivity
  have hδs_tail : δ_s + (Real.sqrt p / 12) * δ_s ^ 2 < ρ / 3 := by
    have h1 : δ_s ≤ ρ / 6 := min_le_left _ _
    have h2 : δ_s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : δ_s ≤ ρ / (6 * (Real.sqrt p + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hsq : δ_s ^ 2 ≤ δ_s := by nlinarith
    have h4 : (Real.sqrt p / 12) * δ_s ^ 2 < (Real.sqrt p + 1) * δ_s := by
      have hcoef : Real.sqrt p / 12 < Real.sqrt p + 1 := by linarith [Real.sqrt_nonneg p]
      exact (mul_lt_mul_of_pos_right hcoef (sq_pos_of_pos hδs)).trans_le
        (mul_le_mul_of_nonneg_left hsq (by positivity))
    have h5 : (Real.sqrt p + 1) * δ_s ≤ ρ / 6 := by
      calc (Real.sqrt p + 1) * δ_s
          ≤ (Real.sqrt p + 1) * (ρ / (6 * (Real.sqrt p + 1))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = ρ / 6 := by field_simp [(by positivity : Real.sqrt p + 1 ≠ 0)]
    linarith only [h1, h4, h5]
  obtain ⟨T_s, hTs⟩ := (Metric.tendsto_atTop.mp hs_tend_b) (δ_s / 2) (half_pos hδs)
  obtain ⟨T_lim, hTlim⟩ := (Metric.tendsto_atTop.mp hlim_b) (ρ / 3) (by positivity)
  let T : ℝ := max 0 (max T_s T_lim)
  have hT0 : 0 ≤ T := le_max_left _ _
  have hs_b_T : preact p (θ_b T) 0 0 < δ_s / 2 := by
    have := hTs T ((le_max_left _ _).trans (le_max_right _ _))
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hs_pos_b T hT0)] at this
  have hdist_b_T : dist (θ_b T) θ_binf < ρ / 3 :=
    hTlim T ((le_max_right _ _).trans (le_max_right _ _))
  let R_T : ℝ := (‖θ_base‖ + 1) * Real.exp (C_c * T) + 1
  have hRT0 : 0 ≤ R_T := by positivity
  obtain ⟨K_T, hKT⟩ := hLip_c R_T hRT0
  have hstay_RT : ∀ θ₀ ∈ ball θ_base 1, ∀ t ∈ Icc 0 T, ‖θ_c θ₀ t‖ ≤ R_T := by
    intro θ₀ hθ₀ t ht
    have hnorm0 : ‖θ₀‖ ≤ ‖θ_base‖ + 1 := by
      have hd := Metric.mem_ball.mp hθ₀; rw [dist_eq_norm] at hd
      linarith only [hd, norm_sub_norm_le θ₀ θ_base]
    have hle : ∀ r ∈ Icc 0 T, ‖θ_c θ₀ r‖ ≤ ‖θ₀‖ + ∫ s in (0 : ℝ)..r, C_c * ‖θ_c θ₀ s‖ :=
      fun r hr ↦ by
        have hfd : ∀ s ∈ uIcc 0 r, HasDerivAt (θ_c θ₀) (F_c (θ_c θ₀ s)) s :=
          fun s hs ↦ hθcd θ₀ s (uIcc_of_le hr.1 ▸ hs).1
        have hfc : ContinuousOn (fun s ↦ F_c (θ_c θ₀ s)) (uIcc 0 r) :=
          (contDiff_centralSmoothActField (p := p) hψ ε).continuous.continuousOn.comp
            (hθcc θ₀).continuousOn (mapsTo_univ _ _)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hfd hfc.intervalIntegrable
        have hdiff : θ_c θ₀ r = θ₀ + ∫ s in (0 : ℝ)..r, F_c (θ_c θ₀ s) := by
          rw [hftc, hθc0 θ₀]; abel
        have hint_norm : ‖∫ s in (0 : ℝ)..r, F_c (θ_c θ₀ s)‖ ≤
            ∫ s in (0 : ℝ)..r, C_c * ‖θ_c θ₀ s‖ :=
          (intervalIntegral.norm_integral_le_integral_norm hr.1).trans
            (intervalIntegral.integral_mono_on hr.1 hfc.intervalIntegrable.norm
              ((continuous_const.mul (hθcc θ₀).norm).continuousOn.intervalIntegrable)
              fun s _ ↦ by simpa only [add_zero] using hGrow_c (θ_c θ₀ s))
        calc ‖θ_c θ₀ r‖ ≤ ‖θ₀‖ + ‖∫ s in (0 : ℝ)..r, F_c (θ_c θ₀ s)‖ := by
              rw [hdiff]; exact norm_add_le _ _
          _ ≤ ‖θ₀‖ + ∫ s in (0 : ℝ)..r, C_c * ‖θ_c θ₀ s‖ := by linarith only [hint_norm]
    have hgr := le_mul_exp_integral_of_le_add_integral_mul_l1
      (hθcc θ₀).continuousOn.norm (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hCc_nn) hle t ht
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t _] at hgr
    have hexp : Real.exp (C_c * t) ≤ Real.exp (C_c * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hCc_nn)
    dsimp only [R_T]
    exact hgr.trans (by nlinarith [Real.exp_pos (C_c * T), hnorm0, hexp, norm_nonneg θ₀])
  let ε_T : ℝ := min (ρ / 3) (δ_s / (2 * (‖preactCLM p 0 0‖ + 1)))
  have hεT : 0 < ε_T := by positivity
  let r₁ : ℝ := min 1 (ε_T / Real.exp ((K_T : ℝ) * T))
  have hr₁ : 0 < r₁ := lt_min zero_lt_one (div_pos hεT (Real.exp_pos _))
  let U : Set (ParamSpace p) := V_sm ∩ ball θ_base r₁
  have hU_open : IsOpen U := hV_open.inter isOpen_ball
  have hbase_U : deadBasePoint p ∈ U := ⟨hbase_mem, mem_ball_self hr₁⟩
  have hU_sub : U ⊆ initActiveSet p := inter_subset_left.trans hV_sub
  refine ⟨U, δ₀, hδ₀, hU_open, ⟨deadBasePoint p, hbase_U⟩, hU_sub,
    cond_stdGaussianParam_pos_of_open_subset hU_open ⟨deadBasePoint p, hbase_U⟩ hU_sub,
    hbase_U, fun θ₀ hθ₀ ↦ ?_⟩
  obtain ⟨hθ₀_V, hθ₀_ball⟩ := hθ₀
  obtain ⟨hs_pos, _, _, hoff, _, _⟩ := hV_props θ₀ hθ₀_V
  obtain ⟨hlim, htail_lim, _, hcn, hne0⟩ := hθ_inf θ₀ hθ₀_V
  have hode_loss : ∀ t ≥ 0,
      HasDerivAt (θ_c θ₀) (-gradient (smoothedLoss p σ) (θ_c θ₀ t)) t := fun t ht ↦ by
    have hgrad : -gradient (smoothedLoss p σ) (θ_c θ₀ t) = F_full (θ_c θ₀ t) :=
      neg_gradient_smoothedLoss_eq (hasDerivAt_smoothDeadAct hψ hε) (θ_c θ₀ t)
    have hred : F_full (θ_c θ₀ t) = F_c (θ_c θ₀ t) :=
      smoothedLossField_eq_centralSmoothActField hψ hε fun a b hab ↦
        (hoff t ht a b hab).le.trans (by norm_num)
    rw [hgrad, hred]
    exact hθcd θ₀ t ht
  have huniq : ∀ η : ℝ → ParamSpace p, η 0 = θ₀ →
      (∀ t ≥ 0, HasDerivAt η (-gradient (smoothedLoss p σ) (η t)) t) →
      ∀ t ≥ 0, η t = θ_c θ₀ t := fun η hη0 hηd t ht ↦ by
    have hη_full : ∀ s ∈ Icc 0 t, HasDerivAt η (F_full (η s)) s := fun s hs ↦ by
      have hgrad : -gradient (smoothedLoss p σ) (η s) = F_full (η s) :=
        neg_gradient_smoothedLoss_eq (hasDerivAt_smoothDeadAct hψ hε) (η s)
      rw [← hgrad]; exact hηd s hs.1
    have hθ_full : ∀ s ∈ Icc 0 t, HasDerivAt (θ_c θ₀) (F_full (θ_c θ₀ s)) s := fun s hs ↦ by
      have hgrad : -gradient (smoothedLoss p σ) (θ_c θ₀ s) = F_full (θ_c θ₀ s) :=
        neg_gradient_smoothedLoss_eq (hasDerivAt_smoothDeadAct hψ hε) (θ_c θ₀ s)
      rw [← hgrad]; exact hode_loss s hs.1
    exact eqOn_of_ode_closedBall hLip_full ht hη_full hθ_full (hη0.trans (hθc0 θ₀).symm) t
      ⟨ht, le_rfl⟩
  have hdist_T : dist (θ_c θ₀ T) (θ_b T) < ε_T := by
    have hstay_b := hstay_RT θ_base (mem_ball_self zero_lt_one)
    have hstay_0 := hstay_RT θ₀ (ball_subset_ball (min_le_left _ _) hθ₀_ball)
    have hd := dist_le_of_ode_closedBall hKT (fun s hs ↦ hθcd θ₀ s hs.1) hstay_0
      (fun s hs ↦ hθcd θ_base s hs.1) hstay_b T ⟨hT0, le_rfl⟩
    rw [hθc0 θ₀, hθc0 θ_base, sub_zero] at hd
    have hdist0 : dist θ₀ θ_base < ε_T / Real.exp ((K_T : ℝ) * T) :=
      (mem_ball.mp hθ₀_ball).trans_le (min_le_right _ _)
    have hlt := mul_lt_mul_of_pos_right hdist0 (Real.exp_pos ((K_T : ℝ) * T))
    rw [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at hlt
    exact hd.trans_lt hlt
  have hs_T_lt : preact p (θ_c θ₀ T) 0 0 < δ_s := by
    have hclm : |preact p (θ_c θ₀ T) 0 0 - preact p (θ_b T) 0 0| ≤
        (‖preactCLM p 0 0‖ + 1) * dist (θ_c θ₀ T) (θ_b T) := by
      have heq : |preact p (θ_c θ₀ T) 0 0 - preact p (θ_b T) 0 0| =
          ‖preactCLM p 0 0 (θ_c θ₀ T - θ_b T)‖ := by
        simp [preactCLM_apply, map_sub, Real.norm_eq_abs]
      rw [heq]
      calc ‖preactCLM p 0 0 (θ_c θ₀ T - θ_b T)‖
          ≤ ‖preactCLM p 0 0‖ * ‖θ_c θ₀ T - θ_b T‖ := (preactCLM p 0 0).le_opNorm _
        _ ≤ (‖preactCLM p 0 0‖ + 1) * dist (θ_c θ₀ T) (θ_b T) := by
            rw [dist_eq_norm]; nlinarith [norm_nonneg (θ_c θ₀ T - θ_b T)]
    have hbd2 : dist (θ_c θ₀ T) (θ_b T) < δ_s / (2 * (‖preactCLM p 0 0‖ + 1)) :=
      hdist_T.trans_le (min_le_right _ _)
    have hmul : (‖preactCLM p 0 0‖ + 1) * dist (θ_c θ₀ T) (θ_b T) < δ_s / 2 := by
      have := mul_lt_mul_of_pos_left hbd2 (by positivity : 0 < ‖preactCLM p 0 0‖ + 1)
      have heq : (‖preactCLM p 0 0‖ + 1) * (δ_s / (2 * (‖preactCLM p 0 0‖ + 1))) = δ_s / 2 := by
        field_simp [(by positivity : ‖preactCLM p 0 0‖ + 1 ≠ 0)]
      linarith only [this, heq]
    linarith only [(abs_lt.mp (hclm.trans_lt hmul)).2, hs_b_T]
  have htail_T : dist (θ_c θ₀ T) (θ_inf θ₀) < ρ / 3 := by
    have h1 := htail_lim T hT0
    have hsnn := (hs_pos T hT0).le
    have hsq : preact p (θ_c θ₀ T) 0 0 ^ 2 ≤ δ_s ^ 2 := by nlinarith
    have hmul : (Real.sqrt p / 12) * preact p (θ_c θ₀ T) 0 0 ^ 2 ≤
        (Real.sqrt p / 12) * δ_s ^ 2 := by gcongr
    linarith only [h1, hsq, hmul, hs_T_lt, hδs_tail]
  have hball_end : θ_inf θ₀ ∈ ball θ_binf ρ := by
    rw [mem_ball]
    have d1 : dist (θ_inf θ₀) (θ_c θ₀ T) < ρ / 3 := by rwa [dist_comm]
    have d2 : dist (θ_c θ₀ T) (θ_b T) < ρ / 3 := hdist_T.trans_le (min_le_left _ _)
    calc dist (θ_inf θ₀) θ_binf
        ≤ dist (θ_inf θ₀) (θ_c θ₀ T) + dist (θ_c θ₀ T) θ_binf := dist_triangle _ _ _
      _ ≤ dist (θ_inf θ₀) (θ_c θ₀ T) + (dist (θ_c θ₀ T) (θ_b T) + dist (θ_b T) θ_binf) :=
          add_le_add le_rfl (dist_triangle _ _ _)
      _ < ρ / 3 + (ρ / 3 + ρ / 3) := by linarith only [d1, d2, hdist_b_T]
      _ = ρ := by ring
  obtain ⟨_, hfrac_end⟩ := hρ_ball hball_end
  let θhat : ParamSpace p := ‖θ_inf θ₀‖⁻¹ • θ_inf θ₀
  have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖θ_c θ₀ t‖⁻¹ • θ_c θ₀ t) atTop (𝓝 θhat) :=
    ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hne0)).smul continuousAt_id).tendsto.comp
      hlim
  have hnotpure : ¬ ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧ ∀ δ > 0, IsFreqPure p δ ζ θhat := by
    refine not_exists_isFreqPure_of_fourierEnergyFrac_lt_sub hδ₀ fun ζ h1 h2 ↦ ?_
    dsimp only [θhat]
    rw [fourierEnergyFrac_smul (inv_ne_zero (norm_ne_zero_iff.mpr hne0))]
    exact hfrac_end ζ h1 h2
  refine ⟨θ_c θ₀, θ_inf θ₀, hθc0 θ₀, hode_loss, huniq, hlim, hne0, hcn,
    fun ζ h1 h2 ↦ (hfrac_end ζ h1 h2).le, ⟨θhat, hnorm_lim, hnotpure⟩, fun hbase ζ h1 h2 ↦ ?_⟩
  rw [hbase]; exact hfrac_b ζ h1 h2

/-- Canonical instantiation of `thm_app_smoothing` using `Real.smoothTransition`. -/
theorem thm_app_smoothing_smoothTransition (p : ℕ) [NeZero p] (hp_prime : p.Prime) (hp5 : 5 ≤ p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (ParamSpace p), ∃ δ₀ : ℝ,
      0 < δ₀ ∧ IsOpen U ∧ U.Nonempty ∧ U ⊆ initActiveSet p ∧
      0 < (stdGaussianParam p)[U | initActiveSet p] ∧ deadBasePoint p ∈ U ∧
      ∀ θ₀ ∈ U,
        ∃ θ_traj : ℝ → ParamSpace p, ∃ θ_inf : ParamSpace p,
          θ_traj 0 = θ₀ ∧
          (∀ t ≥ 0, HasDerivAt θ_traj
            (-gradient (smoothedLoss p (smoothDeadAct Real.smoothTransition ε)) (θ_traj t)) t) ∧
          (∀ η : ℝ → ParamSpace p, η 0 = θ₀ →
            (∀ t ≥ 0, HasDerivAt η
              (-gradient (smoothedLoss p (smoothDeadAct Real.smoothTransition ε)) (η t)) t) →
            ∀ t ≥ 0, η t = θ_traj t) ∧
          Tendsto θ_traj atTop (𝓝 θ_inf) ∧
          θ_inf ≠ 0 ∧ 0 < centeredNormSq p θ_inf ∧
          (∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
            fourierEnergyFrac p ζ θ_inf ≤ 1 - δ₀) ∧
          (∃ θhat : ParamSpace p,
            Tendsto (fun t : ℝ ↦ ‖θ_traj t‖⁻¹ • θ_traj t) atTop (𝓝 θhat) ∧
            ¬ ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧ ∀ δ > 0, IsFreqPure p δ ζ θhat) ∧
          (θ₀ = deadBasePoint p →
            ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
              fourierEnergyFrac p ζ θ_inf = 2 / ((p : ℝ) - 1)) :=
  thm_app_smoothing p hp_prime hp5 hε isDeadZoneCutoff_smoothTransition

end

end Papers.arxiv_2608_04451

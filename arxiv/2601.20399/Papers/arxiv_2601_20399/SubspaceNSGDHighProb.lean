module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaku Omiya, Pierre-Louis Poirion, Akiko
   Takeda, "Convergence Analysis of Randomized Subspace Normalized SGD under Heavy-Tailed
   Noise", arXiv:2601.20399 (v2), https://arxiv.org/abs/2601.20399. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20399.SubspaceNGD
public import Papers.arxiv_2601_20399.SubspaceNSGDExpectation
public import Papers.arxiv_2601_20399.SubspaceSGD

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# High-Probability Convergence of RS-NSGD, Synthetic Spectrum, and Joint Non-Vacuity

High-probability convergence theorem for Randomized Subspace Normalized SGD under heavy-tailed
(`p`-BCM) noise (`high:minibatch-RNSGD-prob` / `app:high:minibatch-RNSGD-prob`), effective-rank
identity for the synthetic diagonal spectrum (`eq:spectrum`), and joint non-vacuity benchmark for
RS-SGD, RS-NSGD, and RS-NGD under standard Lean axioms for the formalization of
`arXiv:2601.20399v2`.

## Main declarations

- **High-probability RS-NSGD bounds (`high:minibatch-RNSGD-prob`,
  `app:high:minibatch-RNSGD-prob`)**: `thm_high_minibatch_rsnsgd`,
  `app_thm_high_minibatch_rsnsgd`.
- **Synthetic spectrum (`eq:spectrum`)**: `synthSpectrumMatrix`, `synthSpectrumMatrix_def`,
  `synthSpectrumMatrix_apply`, `effRank_synthSpectrumMatrix`.
- **Joint non-vacuity**: `exists_rsnsgd_convergence_benchmark`,
  `exists_joint_convergence_benchmark`.

## Source correspondence

- `arxiv.tex:763-781` (`high:minibatch-RNSGD-prob`)
- `arxiv.tex:896-912` (`eq:spectrum`)
- `arxiv.tex:2715-2971` (`app:high:minibatch-RNSGD-prob`)
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2601_20399

/-! ### 1. High-Probability Convergence Bound for RS-NSGD (`high:minibatch-RNSGD-prob`) -/

section HighProbRSNSGD

private lemma twelve_mul_sqrt_two_le_seventeen : 12 * Real.sqrt 2 ≤ 17 := by
  have hsq : (12 * Real.sqrt 2) ^ 2 ≤ (17 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at hsqrt

/-- **Theorem `high:minibatch-RNSGD-prob`** (`arxiv.tex:765-779, 2715-2971`): high-probability
convergence bound for Randomized Subspace Normalized SGD (RS-NSGD) under lower boundedness
(`ass:lower`), `L`-smoothness (`ass:Lsmooth`), unbiased stochastic gradients (`ass:unbiased`),
and `p`-bounded central moment (`ass:pBCM`). -/
theorem thm_high_minibatch_rsnsgd {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hF : BddBelow (Set.range F)) (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {Ξ : Type*} [MeasurableSpace Ξ] {D : Measure Ξ} [IsProbabilityMeasure D]
    {gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)} {p σ : ℝ}
    (hgradf_meas : Measurable (Function.uncurry gradf))
    (hunb : IsUnbiasedGrad gradf gradF D)
    (hpbcm : HasBoundedMomentGrad gradf gradF p σ D)
    (x0 : EuclideanSpace ℝ (Fin d))
    (B q : ℝ) {η : ℝ} (hη : 0 < η) (u : ℝ) {T : ℕ} (hT : 1 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Pseq : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ}
    {xiSeq : ℕ → Fin (minibatchSize B q T) → Ω → Ξ}
    (hP_meas : ∀ k, Measurable (Pseq k)) (hxi_meas : ∀ k j, Measurable (xiSeq k j))
    (hP_law : ∀ k, ProbabilityTheory.HasLaw (Pseq k) (haarSubspaceMeasure d r hr) P)
    (hxi_law : ∀ k j, ProbabilityTheory.HasLaw (xiSeq k j) D P)
    (hstep_indep :
      ProbabilityTheory.iIndepFun (fun k ω ↦ (Pseq k ω, fun j ↦ xiSeq k j ω)) P)
    (hPxi_indep : ∀ k, ProbabilityTheory.IndepFun (Pseq k) (fun ω j ↦ xiSeq k j ω) P)
    (hxi_indep : ∀ k, ProbabilityTheory.iIndepFun (fun j ω ↦ xiSeq k j ω) P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let etaBar : ℝ := η * (T : ℝ) ^ (-u)
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
      fun k ω ↦ rsIter x0 etaBar rsNSGDPhi gradf (fun m ↦ Pseq m ω) (fun m j ↦ xiSeq m j ω) k
    1 - δ ≤ P.real {ω |
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ‖gradF (x k ω)‖ ≤
        2 * deltaZero F x0 / (tauConst d r * η * (T : ℝ) ^ (1 - u)) +
          17 * (((d : ℝ) / (r : ℝ)) * Real.sqrt (deltaZero F x0 * L) /
            (tauConst d r ^ 2 * (T : ℝ))) * Real.log (1 / δ) +
          (((d : ℝ) / (r : ℝ)) * η * L / (tauConst d r * (T : ℝ) ^ u)) *
            (1 + 12 * (Real.sqrt ((d : ℝ) / (r : ℝ)) / tauConst d r) * Real.log (1 / δ)) +
          8 * σ / (max 1 (B * (T : ℝ) ^ q)) ^ ((p - 1) / p)} := by
  let BBar : ℕ := minibatchSize B q T
  have hBBar : 1 ≤ BBar := one_le_minibatchSize B q T
  have hBBar_ge : max 1 (B * (T : ℝ) ^ q) ≤ (BBar : ℝ) := max_le_minibatchSize B q T
  let etaBar : ℝ := η * (T : ℝ) ^ (-u)
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ω ↦ rsIter x0 etaBar rsNSGDPhi gradf (fun m ↦ Pseq m ω) (fun m j ↦ xiSeq m j ω) k
  let dr : ℝ := (d : ℝ) / (r : ℝ)
  let target : Set Ω := {ω |
    (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ‖gradF (x k ω)‖ ≤
      2 * deltaZero F x0 / (tauConst d r * η * (T : ℝ) ^ (1 - u)) +
        17 * (dr * Real.sqrt (deltaZero F x0 * L) /
          (tauConst d r ^ 2 * (T : ℝ))) * Real.log (1 / δ) +
        (dr * η * L / (tauConst d r * (T : ℝ) ^ u)) *
          (1 + 12 * (Real.sqrt dr / tauConst d r) * Real.log (1 / δ)) +
        8 * σ / (max 1 (B * (T : ℝ) ^ q)) ^ ((p - 1) / p)}
  change 1 - δ ≤ P.real target
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hetaBar_pos : 0 < etaBar := mul_pos hη (Real.rpow_pos_of_pos hT_pos (-u))
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdr_pos : 0 < dr := div_pos hd_pos hr_pos
  have htau_pos : 0 < tauConst d r :=
    lt_of_lt_of_le (by positivity) (inv_sqrt_two_le_tauConst hr1 hr)
  have hpbcm' := hasBoundedMomentGrad_iff.mp hpbcm
  have hp1 : 1 < p := hpbcm'.1
  have hσ0 : 0 ≤ σ := hpbcm'.2.2.1
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_lt_one_div hδ0 hδ1).le
  let Step := Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ)
  let Z : ℕ → Ω → Step := fun k ω ↦ (Pseq k ω, fun j ↦ xiSeq k j ω)
  let μP : Measure (Matrix (Fin d) (Fin r) ℝ) := haarSubspaceMeasure d r hr
  let μB : Measure (Fin BBar → Ξ) := Measure.pi fun _ : Fin BBar ↦ D
  let νstep : Measure Step := μP.prod μB
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦
    (hP_meas k).prodMk (measurable_pi_iff.mpr fun j ↦ hxi_meas k j)
  have hZ_law : ∀ k, ProbabilityTheory.HasLaw (Z k) νstep P :=
    hasLaw_step_haar_minibatch hr hP_meas hxi_meas hP_law hxi_law hPxi_indep hxi_indep
  let gBarFn : EuclideanSpace ℝ (Fin d) → (Fin BBar → Ξ) → EuclideanSpace ℝ (Fin d) :=
    fun y batch ↦ (BBar : ℝ)⁻¹ • ∑ j : Fin BBar, gradf y (batch j)
  have hgBarFn_meas : Measurable (Function.uncurry gBarFn) := by
    have hsum : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin BBar → Ξ) ↦
        ∑ j : Fin BBar, gradf q.1 (q.2 j)) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        hgradf_meas.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
    exact hsum.const_smul (BBar : ℝ)⁻¹
  let xPref (k : ℕ) := rsIterPrefix (r := r) (BBar := BBar) x0 etaBar rsNSGDPhi gradf k
  have hxPref_meas (k : ℕ) : Measurable (xPref k) :=
    measurable_rsIterPrefix (r := r) (BBar := BBar) x0 etaBar measurable_rsNSGDPhi hgradf_meas k
  have hxPref_eq (k : ℕ) (ω : Ω) : xPref k (prefixTuple Z k ω) = x k ω :=
    rsIterPrefix_prefixTuple_eq x0 etaBar rsNSGDPhi gradf Pseq xiSeq k ω
  have hgradF_meas : Measurable gradF := hsmooth.continuous_grad.measurable
  let Y : ∀ k : ℕ, (Fin k → Step) → Step → ℝ :=
    fun k h z ↦ -etaBar * ⟪gradF (xPref k h), rsNSGDDir z.1 (gBarFn (xPref k h) z.2)⟫_ℝ
  let a : ∀ k : ℕ, (Fin k → Step) → ℝ :=
    fun k h ↦ -etaBar * Real.sqrt dr * ‖gradF (xPref k h)‖
  let b : ∀ k : ℕ, (Fin k → Step) → ℝ :=
    fun k h ↦ etaBar * Real.sqrt dr * ‖gradF (xPref k h)‖
  have hY_meas : ∀ k < T, Measurable (Function.uncurry (Y k)) := fun k _ ↦ by
    have hdir : Measurable (fun p : (Fin k → Step) × Step ↦
        rsNSGDDir p.2.1 (gBarFn (xPref k p.1) p.2.2)) :=
      measurable_rsNSGDDir (measurable_fst.comp measurable_snd)
        (hgBarFn_meas.comp (((hxPref_meas k).comp measurable_fst).prodMk
          (measurable_snd.comp measurable_snd)))
    exact measurable_const.mul (continuous_inner.measurable.comp
      ((hgradF_meas.comp ((hxPref_meas k).comp measurable_fst)).prodMk hdir))
  have ha_meas : ∀ k < T, Measurable (a k) := fun k _ ↦
    measurable_const.mul (hgradF_meas.comp (hxPref_meas k)).norm
  have hb_meas : ∀ k < T, Measurable (b k) := fun k _ ↦
    measurable_const.mul (hgradF_meas.comp (hxPref_meas k)).norm
  have hab : ∀ k < T, ∀ h : Fin k → Step, a k h ≤ b k h := fun k _ h ↦ by
    dsimp only [a, b]
    have hnn : 0 ≤ etaBar * Real.sqrt dr * ‖gradF (xPref k h)‖ := by positivity
    linarith
  have hae_νstep : ∀ᵐ z ∂νstep,
      (z.1)ᵀ * z.1 = dr • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    have hlaw_fst : ProbabilityTheory.HasLaw Prod.fst μP νstep :=
      ⟨measurable_fst.aemeasurable, (measurePreserving_fst (μ := μP) (ν := μB)).map_eq⟩
    exact ae_transpose_mul_self_of_hasLaw hr1 hr hlaw_fst
  have hY_mem : ∀ k < T, ∀ h : Fin k → Step,
      ∀ᵐ z ∂νstep, Y k h z ∈ Set.Icc (a k h) (b k h) := fun k _ h ↦ by
    filter_upwards [hae_νstep] with z hz
    have hG_le : ‖rsNSGDDir z.1 (gBarFn (xPref k h) z.2)‖ ≤ Real.sqrt dr :=
      norm_rsNSGDDir_le_of_transpose_mul_self hz _
    have hinn_abs :
        |⟪gradF (xPref k h), rsNSGDDir z.1 (gBarFn (xPref k h) z.2)⟫_ℝ| ≤
          ‖gradF (xPref k h)‖ * Real.sqrt dr :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hG_le (norm_nonneg _))
    have hmul_abs :
        etaBar * |⟪gradF (xPref k h), rsNSGDDir z.1 (gBarFn (xPref k h) z.2)⟫_ℝ| ≤
          etaBar * Real.sqrt dr * ‖gradF (xPref k h)‖ := by
      calc etaBar * |⟪gradF (xPref k h), rsNSGDDir z.1 (gBarFn (xPref k h) z.2)⟫_ℝ|
          ≤ etaBar * (‖gradF (xPref k h)‖ * Real.sqrt dr) :=
            mul_le_mul_of_nonneg_left hinn_abs hetaBar_pos.le
        _ = etaBar * Real.sqrt dr * ‖gradF (xPref k h)‖ := by ring
    have habs : |Y k h z| ≤ b k h := by
      dsimp only [Y, b]
      rw [abs_mul, abs_neg, abs_of_pos hetaBar_pos]
      exact hmul_abs
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs
    exact ⟨by dsimp only [a, b] at hlo ⊢; linarith, hhi⟩
  let CT : ℝ := etaBar ^ 2 * (T : ℝ)
  have hCT_pos : 0 < CT := by positivity
  let denomLam : ℝ := 6 * (etaBar * dr * ‖gradF x0‖ + CT * L * (dr * Real.sqrt dr))
  have hdenom_pos : 0 < denomLam := by
    have h1 : 0 ≤ etaBar * dr * ‖gradF x0‖ := by positivity
    have h2 : 0 < CT * L * (dr * Real.sqrt dr) := by positivity
    dsimp only [denomLam]
    linarith
  let lam : ℝ := tauConst d r / denomLam
  have hlam_pos : 0 < lam := div_pos htau_pos hdenom_pos
  have hconc := measureReal_sum_centered_le_of_step_mem_Icc (ν := fun _ ↦ νstep)
    hZ_meas hstep_indep hZ_law T Y a b hY_meas ha_meas hb_meas hab hY_mem hlam_pos hδ0
  let E_mds : Set Ω := {ω |
    ∑ k ∈ Finset.range T,
        (Y k (prefixTuple Z k ω) (Z k ω) - ∫ z, Y k (prefixTuple Z k ω) z ∂νstep) ≤
      (3 / 4 : ℝ) * lam *
          ∑ k ∈ Finset.range T, (b k (prefixTuple Z k ω) - a k (prefixTuple Z k ω)) ^ 2 +
        (1 / lam) * Real.log (1 / δ)}
  let E_iso : Set Ω := {ω |
    ∀ k ∈ (Finset.range T : Set ℕ), (Pseq k ω)ᵀ * Pseq k ω = dr • (1 : Matrix (Fin r) (Fin r) ℝ)}
  have hae_iso : ∀ᵐ ω ∂P, ω ∈ E_iso :=
    (ae_ball_iff (Finset.range T).countable_toSet).mpr fun k _ ↦
      ae_transpose_mul_self_of_hasLaw hr1 hr (hP_law k)
  have hae_inter : (E_mds : Set Ω) =ᵐ[P] (E_mds ∩ E_iso : Set Ω) :=
    hae_iso.mono fun ω hω ↦ ⟨fun hA ↦ ⟨hA, hω⟩, fun hAB ↦ hAB.1⟩
  have hreal_inter : P.real E_mds = P.real (E_mds ∩ E_iso) := by
    simp only [Measure.real, measure_congr hae_inter]
  have hsub : E_mds ∩ E_iso ⊆ target := by
    rintro ω ⟨h_mds, h_iso⟩
    let G (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
      rsNSGDDir (Pseq k ω) (gBarFn (x k ω) (fun j ↦ xiSeq k j ω))
    let psi (k : ℕ) : ℝ := ⟪gradF (x k ω), G k⟫_ℝ
    let phi (k : ℕ) : ℝ :=
      ∫ z : Step, ⟪gradF (x k ω), rsNSGDDir z.1 (gBarFn (x k ω) z.2)⟫_ℝ ∂νstep
    have hdesc :
        etaBar * ∑ k ∈ Finset.range T, psi k ≤
          deltaZero F x0 + (etaBar ^ 2 * L / 2) * dr * (T : ℝ) := by
      have hstep_le (k : ℕ) (hk : k ∈ Finset.range T) :
          etaBar * psi k ≤ (F (x k ω) - F (x (k + 1) ω)) + (etaBar ^ 2 * L / 2) * dr := by
        have hdiff : x (k + 1) ω - x k ω = -(etaBar • G k) := by
          dsimp only [x, G, gBarFn]
          rw [rsIter_rsNSGDPhi_succ, sub_sub_cancel_left]
        have hsm := hsmooth.apply_le_add_inner_add_div_norm_sq (x k ω) (x (k + 1) ω)
        rw [hdiff, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
          Real.norm_of_nonneg hetaBar_pos.le] at hsm
        have hG_le : ‖G k‖ ≤ Real.sqrt dr :=
          norm_rsNSGDDir_le_of_transpose_mul_self (h_iso k hk) _
        have hG_sq : ‖G k‖ ^ 2 ≤ dr := by
          calc ‖G k‖ ^ 2 ≤ (Real.sqrt dr) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hG_le 2
            _ = dr := Real.sq_sqrt hdr_pos.le
        have hquad_le : L / 2 * (etaBar * ‖G k‖) ^ 2 ≤ (etaBar ^ 2 * L / 2) * dr := by
          calc L / 2 * (etaBar * ‖G k‖) ^ 2
              = (etaBar ^ 2 * L / 2) * ‖G k‖ ^ 2 := by ring
            _ ≤ (etaBar ^ 2 * L / 2) * dr :=
                mul_le_mul_of_nonneg_left hG_sq (by positivity)
        dsimp only [psi]
        linarith
      have hsum := Finset.sum_le_sum hstep_le
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub' (fun k ↦ F (x k ω)) T,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hx0_eq : x 0 ω = x0 := rsIter_zero _ _ _ _ _ _
      rw [hx0_eq] at hsum
      linarith [sub_le_deltaZero hF x0 (x T ω)]
    have hmds_rew :
        etaBar * ∑ k ∈ Finset.range T, phi k - etaBar * ∑ k ∈ Finset.range T, psi k ≤
          etaBar * ∑ k ∈ Finset.range T, (3 * dr * lam * etaBar * ‖gradF (x k ω)‖ ^ 2) +
            (1 / lam) * Real.log (1 / δ) := by
      have hlhs :
          ∑ k ∈ Finset.range T,
              (Y k (prefixTuple Z k ω) (Z k ω) - ∫ z, Y k (prefixTuple Z k ω) z ∂νstep) =
            etaBar * ∑ k ∈ Finset.range T, phi k - etaBar * ∑ k ∈ Finset.range T, psi k := by
        have hterm (k : ℕ) :
            Y k (prefixTuple Z k ω) (Z k ω) - ∫ z, Y k (prefixTuple Z k ω) z ∂νstep =
              etaBar * phi k - etaBar * psi k := by
          have hint_eq : ∫ z, Y k (prefixTuple Z k ω) z ∂νstep = -etaBar * phi k := by
            dsimp only [Y, phi]
            rw [hxPref_eq k ω, integral_const_mul]
          rw [hint_eq]
          dsimp only [Y, psi, G, Z]
          rw [hxPref_eq k ω]
          ring
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hrhs :
          (3 / 4 : ℝ) * lam *
              ∑ k ∈ Finset.range T, (b k (prefixTuple Z k ω) - a k (prefixTuple Z k ω)) ^ 2 =
            etaBar * ∑ k ∈ Finset.range T, (3 * dr * lam * etaBar * ‖gradF (x k ω)‖ ^ 2) := by
        have hsq (k : ℕ) :
            (b k (prefixTuple Z k ω) - a k (prefixTuple Z k ω)) ^ 2 =
              4 * dr * etaBar ^ 2 * ‖gradF (x k ω)‖ ^ 2 := by
          dsimp only [a, b]
          rw [hxPref_eq k ω]
          have h1 : (etaBar * Real.sqrt dr * ‖gradF (x k ω)‖ -
              -etaBar * Real.sqrt dr * ‖gradF (x k ω)‖) ^ 2 =
              4 * (Real.sqrt dr) ^ 2 * etaBar ^ 2 * ‖gradF (x k ω)‖ ^ 2 := by ring
          rw [h1, Real.sq_sqrt hdr_pos.le]
        simp_rw [hsq]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hm : ∑ k ∈ Finset.range T,
          (Y k (prefixTuple Z k ω) (Z k ω) - ∫ z, Y k (prefixTuple Z k ω) z ∂νstep) ≤ _ := h_mds
      rwa [hlhs, hrhs] at hm
    have hcombined :
        etaBar * ∑ k ∈ Finset.range T,
            (phi k - 3 * dr * lam * etaBar * ‖gradF (x k ω)‖ ^ 2) ≤
          deltaZero F x0 + (etaBar ^ 2 * L / 2) * dr * (T : ℝ) +
            (1 / lam) * Real.log (1 / δ) := by
      have hdiff_sum :
          etaBar * ∑ k ∈ Finset.range T,
              (phi k - 3 * dr * lam * etaBar * ‖gradF (x k ω)‖ ^ 2) =
            etaBar * ∑ k ∈ Finset.range T, phi k -
              etaBar * ∑ k ∈ Finset.range T, (3 * dr * lam * etaBar * ‖gradF (x k ω)‖ ^ 2) := by
        rw [Finset.sum_sub_distrib, mul_sub]
      linarith
    let noiseBnd : ℝ := 4 * σ / (BBar : ℝ) ^ ((p - 1) / p)
    have hstep_lb (k : ℕ) (hk : k ∈ Finset.range T) :
        (tauConst d r / 2) * ‖gradF (x k ω)‖ - tauConst d r * noiseBnd ≤
          phi k - 3 * dr * lam * etaBar * ‖gradF (x k ω)‖ ^ 2 := by
      have hk_lt : k < T := Finset.mem_range.mp hk
      have hk_le : (k : ℝ) ≤ (T : ℝ) := by exact_mod_cast hk_lt.le
      have hgrow : ‖gradF (x k ω)‖ ≤ ‖gradF x0‖ + (k : ℝ) * etaBar * L * Real.sqrt dr :=
        norm_gradF_rsIter_rsNSGDPhi_le_of_transpose_mul_self hsmooth x0 hetaBar_pos.le gradf
          (fun m j ↦ xiSeq m j ω) k fun m hm ↦ h_iso m (Finset.mem_range.mpr (hm.trans hk_lt))
      have hnum_le : etaBar * dr * ‖gradF (x k ω)‖ ≤ denomLam / 6 := by
        have h1 : etaBar * dr * ‖gradF (x k ω)‖ ≤
            etaBar * dr * (‖gradF x0‖ + (k : ℝ) * etaBar * L * Real.sqrt dr) :=
          mul_le_mul_of_nonneg_left hgrow (by positivity)
        have h2 : (etaBar ^ 2 * (k : ℝ)) * L * (dr * Real.sqrt dr) ≤
            CT * L * (dr * Real.sqrt dr) := by
          dsimp only [CT]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hk_le (sq_nonneg etaBar)) hL.le)
            (by positivity)
        dsimp only [denomLam]
        linarith
      have hquad_term_le :
          3 * dr * lam * etaBar * ‖gradF (x k ω)‖ ^ 2 ≤
            (tauConst d r / 2) * ‖gradF (x k ω)‖ := by
        calc 3 * dr * lam * etaBar * ‖gradF (x k ω)‖ ^ 2
            = (3 * lam * ‖gradF (x k ω)‖) * (etaBar * dr * ‖gradF (x k ω)‖) := by ring
          _ ≤ (3 * lam * ‖gradF (x k ω)‖) * (denomLam / 6) :=
              mul_le_mul_of_nonneg_left hnum_le (by positivity)
          _ = (tauConst d r / 2) * ‖gradF (x k ω)‖ := by
              dsimp only [lam]
              field_simp [hdenom_pos.ne']
              ring
      have hphi_ge : tauConst d r * (‖gradF (x k ω)‖ - noiseBnd) ≤ phi k :=
        integral_inner_rsNSGDDir_minibatch_ge hr1 hr hBBar hgradf_meas hunb hpbcm (x k ω)
      linarith
    have hsum_lb :
        etaBar * ((tauConst d r / 2) * (∑ k ∈ Finset.range T, ‖gradF (x k ω)‖) -
            (T : ℝ) * tauConst d r * noiseBnd) ≤
          etaBar * ∑ k ∈ Finset.range T,
            (phi k - 3 * dr * lam * etaBar * ‖gradF (x k ω)‖ ^ 2) := by
      have hs := Finset.sum_le_sum hstep_lb
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at hs
      have hm := mul_le_mul_of_nonneg_left hs hetaBar_pos.le
      linarith
    have hcomb2 := hsum_lb.trans hcombined
    have hden_pos : 0 < (tauConst d r / 2) * etaBar * (T : ℝ) := by positivity
    have hfive :
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ‖gradF (x k ω)‖ ≤
          2 * deltaZero F x0 / (tauConst d r * etaBar * (T : ℝ)) +
            12 * (dr * ‖gradF x0‖ / (tauConst d r ^ 2 * (T : ℝ))) * Real.log (1 / δ) +
            (dr * etaBar * L / tauConst d r) *
              (1 + 12 * (Real.sqrt dr / tauConst d r) * Real.log (1 / δ)) +
            2 * noiseBnd := by
      rw [← sub_le_iff_le_add]
      have hlhs_eq :
          ((1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ‖gradF (x k ω)‖ - 2 * noiseBnd) *
              ((tauConst d r / 2) * etaBar * (T : ℝ)) =
            etaBar * ((tauConst d r / 2) * (∑ k ∈ Finset.range T, ‖gradF (x k ω)‖) -
              (T : ℝ) * tauConst d r * noiseBnd) := by
        field_simp [hT_pos.ne']
      have hdiv := (le_div_iff₀ hden_pos).mpr (hlhs_eq.trans_le hcomb2)
      have hrhs_eq :
          (deltaZero F x0 + (etaBar ^ 2 * L / 2) * dr * (T : ℝ) +
              (1 / lam) * Real.log (1 / δ)) /
            ((tauConst d r / 2) * etaBar * (T : ℝ)) =
          2 * deltaZero F x0 / (tauConst d r * etaBar * (T : ℝ)) +
            12 * (dr * ‖gradF x0‖ / (tauConst d r ^ 2 * (T : ℝ))) * Real.log (1 / δ) +
            (dr * etaBar * L / tauConst d r) *
              (1 + 12 * (Real.sqrt dr / tauConst d r) * Real.log (1 / δ)) := by
        dsimp only [lam, denomLam, CT]
        field_simp [htau_pos.ne', hetaBar_pos.ne', hT_pos.ne']
        ring
      rwa [hrhs_eq] at hdiv
    have hinit_le :
        12 * (dr * ‖gradF x0‖ / (tauConst d r ^ 2 * (T : ℝ))) * Real.log (1 / δ) ≤
          17 * (dr * Real.sqrt (deltaZero F x0 * L) /
            (tauConst d r ^ 2 * (T : ℝ))) * Real.log (1 / δ) := by
      have hg0 := lem_init_grad_bound hF hL hsmooth x0
      have hdelta_nn : 0 ≤ deltaZero F x0 := deltaZero_nonneg hF x0
      have hsqrt_split :
          Real.sqrt (2 * deltaZero F x0 * L) =
            Real.sqrt 2 * Real.sqrt (deltaZero F x0 * L) := by
        rw [mul_assoc, Real.sqrt_mul zero_le_two]
      have h12_g0 : 12 * ‖gradF x0‖ ≤ 17 * Real.sqrt (deltaZero F x0 * L) := by
        calc 12 * ‖gradF x0‖
            ≤ 12 * (Real.sqrt 2 * Real.sqrt (deltaZero F x0 * L)) := by
              rw [← hsqrt_split]
              exact mul_le_mul_of_nonneg_left hg0 (by norm_num)
          _ = (12 * Real.sqrt 2) * Real.sqrt (deltaZero F x0 * L) := by ring
          _ ≤ 17 * Real.sqrt (deltaZero F x0 * L) :=
              mul_le_mul_of_nonneg_right twelve_mul_sqrt_two_le_seventeen (Real.sqrt_nonneg _)
      have hfac_nn : 0 ≤ (dr / (tauConst d r ^ 2 * (T : ℝ))) * Real.log (1 / δ) :=
        mul_nonneg (div_nonneg hdr_pos.le (by positivity)) hlog_nn
      calc 12 * (dr * ‖gradF x0‖ / (tauConst d r ^ 2 * (T : ℝ))) * Real.log (1 / δ)
          = (12 * ‖gradF x0‖) * ((dr / (tauConst d r ^ 2 * (T : ℝ))) * Real.log (1 / δ)) := by
              ring
        _ ≤ (17 * Real.sqrt (deltaZero F x0 * L)) *
              ((dr / (tauConst d r ^ 2 * (T : ℝ))) * Real.log (1 / δ)) :=
              mul_le_mul_of_nonneg_right h12_g0 hfac_nn
        _ = 17 * (dr * Real.sqrt (deltaZero F x0 * L) /
              (tauConst d r ^ 2 * (T : ℝ))) * Real.log (1 / δ) := by ring
    have hterm1 :
        2 * deltaZero F x0 / (tauConst d r * etaBar * (T : ℝ)) =
          2 * deltaZero F x0 / (tauConst d r * η * (T : ℝ) ^ (1 - u)) := by
      congr 1
      dsimp only [etaBar]
      have hpow : (T : ℝ) ^ (-u) * (T : ℝ) = (T : ℝ) ^ (1 - u) := by
        conv_lhs => rhs; rw [← Real.rpow_one (T : ℝ)]
        rw [← Real.rpow_add hT_pos]
        congr 1
        ring
      calc tauConst d r * (η * (T : ℝ) ^ (-u)) * (T : ℝ)
          = tauConst d r * η * ((T : ℝ) ^ (-u) * (T : ℝ)) := by ring
        _ = tauConst d r * η * (T : ℝ) ^ (1 - u) := by rw [hpow]
    have hterm3 :
        dr * etaBar * L / tauConst d r =
          dr * η * L / (tauConst d r * (T : ℝ) ^ u) := by
      dsimp only [etaBar]
      rw [Real.rpow_neg hT_pos.le]
      field_simp [(Real.rpow_pos_of_pos hT_pos u).ne', htau_pos.ne']
    have hterm4 :
        2 * noiseBnd ≤ 8 * σ / (max 1 (B * (T : ℝ) ^ q)) ^ ((p - 1) / p) := by
      dsimp only [noiseBnd]
      have hmax_pos : 0 < max 1 (B * (T : ℝ) ^ q) :=
        zero_lt_one.trans_le (le_max_left 1 _)
      have hexp_nn : 0 ≤ (p - 1) / p :=
        div_nonneg (sub_nonneg.mpr hp1.le) (zero_lt_one.trans hp1).le
      calc 2 * (4 * σ / (BBar : ℝ) ^ ((p - 1) / p))
          = 8 * σ / (BBar : ℝ) ^ ((p - 1) / p) := by ring
        _ ≤ 8 * σ / (max 1 (B * (T : ℝ) ^ q)) ^ ((p - 1) / p) :=
            div_le_div_of_nonneg_left (by positivity)
              (Real.rpow_pos_of_pos hmax_pos _)
              (Real.rpow_le_rpow hmax_pos.le hBBar_ge hexp_nn)
    rw [hterm1, hterm3] at hfive
    change (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ‖gradF (x k ω)‖ ≤ _
    linarith
  calc 1 - δ
      ≤ P.real E_mds := hconc
    _ = P.real (E_mds ∩ E_iso) := hreal_inter
    _ ≤ P.real target := measureReal_mono hsub

/-- **Appendix restatement `app:high:minibatch-RNSGD-prob`** (`arxiv.tex:2715-2734`): identical
high-probability RS-NSGD guarantee with the middle two convergence summands commuted. -/
theorem app_thm_high_minibatch_rsnsgd {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hF : BddBelow (Set.range F)) (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {Ξ : Type*} [MeasurableSpace Ξ] {D : Measure Ξ} [IsProbabilityMeasure D]
    {gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)} {p σ : ℝ}
    (hgradf_meas : Measurable (Function.uncurry gradf))
    (hunb : IsUnbiasedGrad gradf gradF D)
    (hpbcm : HasBoundedMomentGrad gradf gradF p σ D)
    (x0 : EuclideanSpace ℝ (Fin d))
    (B q : ℝ) {η : ℝ} (hη : 0 < η) (u : ℝ) {T : ℕ} (hT : 1 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Pseq : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ}
    {xiSeq : ℕ → Fin (minibatchSize B q T) → Ω → Ξ}
    (hP_meas : ∀ k, Measurable (Pseq k)) (hxi_meas : ∀ k j, Measurable (xiSeq k j))
    (hP_law : ∀ k, ProbabilityTheory.HasLaw (Pseq k) (haarSubspaceMeasure d r hr) P)
    (hxi_law : ∀ k j, ProbabilityTheory.HasLaw (xiSeq k j) D P)
    (hstep_indep :
      ProbabilityTheory.iIndepFun (fun k ω ↦ (Pseq k ω, fun j ↦ xiSeq k j ω)) P)
    (hPxi_indep : ∀ k, ProbabilityTheory.IndepFun (Pseq k) (fun ω j ↦ xiSeq k j ω) P)
    (hxi_indep : ∀ k, ProbabilityTheory.iIndepFun (fun j ω ↦ xiSeq k j ω) P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let etaBar : ℝ := η * (T : ℝ) ^ (-u)
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
      fun k ω ↦ rsIter x0 etaBar rsNSGDPhi gradf (fun m ↦ Pseq m ω) (fun m j ↦ xiSeq m j ω) k
    1 - δ ≤ P.real {ω |
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ‖gradF (x k ω)‖ ≤
        2 * deltaZero F x0 / (tauConst d r * η * (T : ℝ) ^ (1 - u)) +
          (((d : ℝ) / (r : ℝ)) * η * L / (tauConst d r * (T : ℝ) ^ u)) *
            (1 + 12 * (Real.sqrt ((d : ℝ) / (r : ℝ)) / tauConst d r) * Real.log (1 / δ)) +
          17 * (((d : ℝ) / (r : ℝ)) * Real.sqrt (deltaZero F x0 * L) /
            (tauConst d r ^ 2 * (T : ℝ))) * Real.log (1 / δ) +
          8 * σ / (max 1 (B * (T : ℝ) ^ q)) ^ ((p - 1) / p)} := by
  have hmain := thm_high_minibatch_rsnsgd hr1 hr hF hL hsmooth hgradf_meas hunb hpbcm
    x0 B q hη u hT hP_meas hxi_meas hP_law hxi_law hstep_indep hPxi_indep hxi_indep hδ0 hδ1
  refine hmain.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith

end HighProbRSNSGD

/-! ### 2. Synthetic Diagonal Spectrum Effective-Rank Identity (`eq:spectrum`) -/

section SyntheticSpectrum

/-- Synthetic diagonal Hessian `Λ = diag(1, (ρ - 1)/(d - 1), ..., (ρ - 1)/(d - 1))` from
`\eqref{eq:spectrum}` (`arxiv.tex:907`). -/
def synthSpectrumMatrix (d : ℕ) (ρ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i : Fin d ↦ if i.1 = 0 then 1 else (ρ - 1) / ((d : ℝ) - 1)

theorem synthSpectrumMatrix_def (d : ℕ) (ρ : ℝ) :
    synthSpectrumMatrix d ρ =
      Matrix.diagonal fun i : Fin d ↦ if i.1 = 0 then 1 else (ρ - 1) / ((d : ℝ) - 1) := by
  rfl

@[simp, grind =]
theorem synthSpectrumMatrix_apply (d : ℕ) (ρ : ℝ) (i j : Fin d) :
    synthSpectrumMatrix d ρ i j =
      if i = j then (if i.1 = 0 then 1 else (ρ - 1) / ((d : ℝ) - 1)) else 0 := by
  rw [synthSpectrumMatrix_def, Matrix.diagonal_apply]

/-- **Synthetic spectrum effective-rank identity** (`arxiv.tex:907-911`, `\eqref{eq:spectrum}`):
for `2 ≤ d` and `1 ≤ ρ ≤ d`, `synthSpectrumMatrix d ρ` is nonzero positive-semidefinite with
exact effective rank `r_eff(Λ) = ρ`. -/
theorem effRank_synthSpectrumMatrix {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ1 : 1 ≤ ρ)
    (hρd : ρ ≤ (d : ℝ)) :
    (synthSpectrumMatrix d ρ).PosSemidef ∧ synthSpectrumMatrix d ρ ≠ 0 ∧
      effRank (synthSpectrumMatrix d ρ) = ρ := by
  open scoped Matrix.Norms.L2Operator in
  let w : Fin d → ℝ := fun i ↦ if i.1 = 0 then 1 else (ρ - 1) / ((d : ℝ) - 1)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hfrac_nn : 0 ≤ (ρ - 1) / ((d : ℝ) - 1) :=
    div_nonneg (sub_nonneg.mpr hρ1) hd1_pos.le
  have hfrac_le : (ρ - 1) / ((d : ℝ) - 1) ≤ 1 :=
    (div_le_one hd1_pos).mpr (by linarith)
  have hw_nn : 0 ≤ w := fun i ↦ by
    change 0 ≤ w i
    dsimp only [w]
    split_ifs <;> linarith
  have hpsd : (synthSpectrumMatrix d ρ).PosSemidef := by
    rw [synthSpectrumMatrix_def]
    exact Matrix.PosSemidef.diagonal hw_nn
  let i0 : Fin d := ⟨0, by omega⟩
  have hne : synthSpectrumMatrix d ρ ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i0 i0) h0
    simp [i0] at h00
  have htrace : (synthSpectrumMatrix d ρ).trace = ρ := by
    rw [synthSpectrumMatrix_def, Matrix.trace_diagonal,
      ← Finset.add_sum_erase Finset.univ w (Finset.mem_univ i0)]
    have hw0 : w i0 = 1 := by simp [w, i0]
    have hrest : ∀ i ∈ Finset.univ.erase i0, w i = (ρ - 1) / ((d : ℝ) - 1) := by
      intro i hi
      have hne0 : i.1 ≠ 0 := fun hval ↦
        (Finset.ne_of_mem_erase hi) (Fin.ext hval)
      simp [w, hne0]
    rw [hw0, Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
      mul_div_cancel₀ _ hd1_pos.ne']
    ring
  have hnorm : ‖synthSpectrumMatrix d ρ‖ = 1 := by
    rw [synthSpectrumMatrix_def, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      rw [Real.norm_of_nonneg (hw_nn i)]
      dsimp only [w]
      split_ifs <;> linarith
    · have hle := norm_le_pi_norm w i0
      simpa [w, i0] using hle
  refine ⟨hpsd, hne, ?_⟩
  rw [effRank_def, htrace, hnorm, div_one]

end SyntheticSpectrum

/-! ### 3. Joint Intended-Domain Non-Vacuity Benchmark for RS-NSGD -/

section NonVacuityBenchmark

/-- **Joint RS-NSGD convergence benchmark (`d = 2, r = 1`)**: there exist a non-degenerate
smooth quadratic objective `F` on `ℝ²` (`0 < Δ₀`, `ℓ(I₂) = 2`), a heavy-tailed-admissible
stochastic gradient oracle (`p = 3 / 2 ∈ (1, 2)`), and a probability space `(Ω, P)` carrying
i.i.d. Haar subspace projections (`1 ≤ r < d`) and minibatch samples on which both
`thm_Lsmooth_rsnsgd` and `thm_high_minibatch_rsnsgd` apply simultaneously over a multi-step
horizon `T = 4`. -/
theorem exists_rsnsgd_convergence_benchmark :
    open scoped Matrix.Norms.L2Operator in
    ∃ (F : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x0 : EuclideanSpace ℝ (Fin 2))
      (D : Measure ℝ) (_ : IsProbabilityMeasure D)
      (gradf : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Pseq : ℕ → Ω → Matrix (Fin 2) (Fin 1) ℝ)
      (xiSeq : ℕ → Fin (minibatchSize 1 1 4) → Ω → ℝ),
      BddBelow (Set.range F) ∧
      0 < deltaZero F x0 ∧
      TauCeti.HasLipschitzGrad 1 F gradF ∧
      HasMatrixSmoothness (1 : Matrix (Fin 2) (Fin 2) ℝ) F gradF ∧
      ellParam (d := 2) 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 ∧
      IsUnbiasedGrad gradf gradF D ∧
      HasBoundedMomentGrad gradf gradF (3 / 2) 1 D ∧
      (let etaBar : ℝ := 1 * (4 : ℝ) ^ (-(1 / 2 : ℝ))
       let x : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
         fun k ω ↦ rsIter x0 etaBar rsNSGDPhi gradf (fun m ↦ Pseq m ω) (fun m j ↦ xiSeq m j ω) k
       ((1 / (4 : ℝ)) * ∑ k ∈ Finset.range 4, ∫ ω, ‖gradF (x k ω)‖ ∂P ≤
          deltaZero F x0 / (tauConst 2 1 * 1 * (4 : ℝ) ^ (1 - (1 / 2 : ℝ))) +
            1 * ellParam 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) *
              ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ /
              (2 * tauConst 2 1 * (4 : ℝ) ^ (1 / 2 : ℝ)) +
            4 * 1 / (max 1 (1 * (4 : ℝ) ^ (1 : ℝ))) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ))) ∧
       (1 - (1 / 4 : ℝ) ≤ P.real {ω |
          (1 / (4 : ℝ)) * ∑ k ∈ Finset.range 4, ‖gradF (x k ω)‖ ≤
            2 * deltaZero F x0 / (tauConst 2 1 * 1 * (4 : ℝ) ^ (1 - (1 / 2 : ℝ))) +
              17 * (((2 : ℝ) / (1 : ℝ)) * Real.sqrt (deltaZero F x0 * 1) /
                (tauConst 2 1 ^ 2 * (4 : ℝ))) * Real.log (1 / (1 / 4 : ℝ)) +
              (((2 : ℝ) / (1 : ℝ)) * 1 * 1 / (tauConst 2 1 * (4 : ℝ) ^ (1 / 2 : ℝ))) *
                (1 + 12 * (Real.sqrt ((2 : ℝ) / (1 : ℝ)) / tauConst 2 1) *
                  Real.log (1 / (1 / 4 : ℝ))) +
              8 * 1 / (max 1 (1 * (4 : ℝ) ^ (1 : ℝ))) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ))})) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨F, gradF, x0, D, hD_prob, gradf, hF_bdd, hdelta, hsmooth, hmat, hell, hmeas, hunb,
    _, _, hpbcm_all⟩ := exists_nondegenerate_quadratic_problem
  have hpbcm : HasBoundedMomentGrad gradf gradF (3 / 2) 1 D :=
    hpbcm_all (3 / 2) (by norm_num) (by norm_num)
  have hr1 : 1 ≤ 1 := le_rfl
  have hr : 1 ≤ 2 := by decide
  obtain ⟨Ω, mΩ, P, hP_prob, Pseq, xiSeq, hP_meas, hxi_meas, hP_law, hxi_law,
    hstep_indep, hPxi_indep, hxi_indep⟩ :=
    exists_iid_haar_and_samples 2 1 (minibatchSize 1 1 4) hr D
  have hexp := thm_Lsmooth_rsnsgd hr1 hr hF_bdd hsmooth hmat hmeas hunb hpbcm x0
    1 1 one_pos (1 / 2) (by decide : 1 ≤ 4)
    hP_meas hxi_meas hP_law hxi_law hstep_indep hPxi_indep hxi_indep
  have hhp := thm_high_minibatch_rsnsgd hr1 hr hF_bdd one_pos hsmooth hmeas hunb hpbcm x0
    1 1 one_pos (1 / 2) (by decide : 1 ≤ 4)
    hP_meas hxi_meas hP_law hxi_law hstep_indep hPxi_indep hxi_indep
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
  dsimp only at hexp hhp
  simp only [Nat.cast_ofNat, Nat.cast_one] at hexp hhp
  exact ⟨F, gradF, x0, D, hD_prob, gradf, Ω, mΩ, P, hP_prob, Pseq, xiSeq,
    hF_bdd, hdelta, hsmooth, hmat, hell, hunb, hpbcm, hexp, hhp⟩

/-- **Cross-method joint convergence benchmark (`d = 2, r = 1`)**: there exist a non-degenerate
smooth quadratic objective `F` on `ℝ²` (`0 < Δ₀`, `ℓ(I₂) = 2`), a sub-Gaussian and heavy-tailed
stochastic gradient oracle (`σ = 1`, `p = 3 / 2`), and a probability space `(Ω, P)` carrying i.i.d.
Haar subspace projections (`1 ≤ r < d`) and minibatch samples on which `thm_main_highprob`
(RS-SGD), `thm_Lsmooth_rsnsgd` (RS-NSGD expectation), `thm_high_minibatch_rsnsgd` (RS-NSGD
high-probability), `thm_rngd_exp` (RS-NGD expectation), and `thm_rngd_hp` (RS-NGD
high-probability) all apply simultaneously. -/
theorem exists_joint_convergence_benchmark :
    open scoped Matrix.Norms.L2Operator in
    ∃ (F : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x0 : EuclideanSpace ℝ (Fin 2))
      (D : Measure ℝ) (_ : IsProbabilityMeasure D)
      (gradf : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Pseq : ℕ → Ω → Matrix (Fin 2) (Fin 1) ℝ)
      (xiSeq : ℕ → Fin (minibatchSize 1 1 64) → Ω → ℝ),
      BddBelow (Set.range F) ∧
      0 < deltaZero F x0 ∧
      TauCeti.HasLipschitzGrad 1 F gradF ∧
      HasMatrixSmoothness (1 : Matrix (Fin 2) (Fin 2) ℝ) F gradF ∧
      ellParam (d := 2) 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 ∧
      IsUnbiasedGrad gradf gradF D ∧
      HasSubgaussianGrad gradf gradF 1 D ∧
      HasBoundedMomentGrad gradf gradF (3 / 2) 1 D ∧
      (let etaSGD : ℝ := (1 : ℝ) / (1 * (2 : ℝ))
       let xSGD : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
         fun k ω ↦ rsIter x0 etaSGD rsSGDPhi gradf (fun m ↦ Pseq m ω) (fun m j ↦ xiSeq m j ω) k
       let etaBar : ℝ := 1 * (64 : ℝ) ^ (-(1 / 2 : ℝ))
       let xNSGD : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
         fun k ω ↦ rsIter x0 etaBar rsNSGDPhi gradf (fun m ↦ Pseq m ω) (fun m j ↦ xiSeq m j ω) k
       let xNGD : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
         fun k ω ↦ rsNGDIter gradF x0 etaBar (fun m ↦ Pseq m ω) k
       (1 - (1 / 2 : ℝ) ≤ P.real {ω |
          sInf ((fun k : ℕ ↦ ‖gradF (xSGD k ω)‖ ^ 2) '' Set.Iio 64) ≤
            4 * 1 * ((2 : ℝ) / (1 : ℝ)) * deltaZero F x0 /
              (muConst 2 1 * (64 : ℝ) -
                Real.sqrt (2 * muConst 2 1 * (64 : ℝ) * Real.log (2 / (1 / 2 : ℝ)))) +
            2 * ((2 : ℝ) / (1 : ℝ)) * (alphaConst ^ 2 * 1 ^ 2 / (minibatchSize 1 1 64 : ℝ)) *
              ((2 : ℝ) * Real.log 5 + 1) /
              (muConst 2 1 -
                Real.sqrt (2 * (muConst 2 1 / (64 : ℝ)) * Real.log (2 / (1 / 2 : ℝ)))) +
            2 * ((2 : ℝ) / (1 : ℝ)) * (alphaConst ^ 2 * 1 ^ 2 / (minibatchSize 1 1 64 : ℝ)) *
              Real.log (2 / (1 / 2 : ℝ)) /
              (muConst 2 1 * (64 : ℝ) -
                Real.sqrt (2 * muConst 2 1 * (64 : ℝ) * Real.log (2 / (1 / 2 : ℝ))))}) ∧
       ((1 / (64 : ℝ)) * ∑ k ∈ Finset.range 64, ∫ ω, ‖gradF (xNSGD k ω)‖ ∂P ≤
          deltaZero F x0 / (tauConst 2 1 * 1 * (64 : ℝ) ^ (1 - (1 / 2 : ℝ))) +
            1 * ellParam 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) *
              ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ /
              (2 * tauConst 2 1 * (64 : ℝ) ^ (1 / 2 : ℝ)) +
            4 * 1 / (max 1 (1 * (64 : ℝ) ^ (1 : ℝ))) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ))) ∧
       (1 - (1 / 4 : ℝ) ≤ P.real {ω |
          (1 / (64 : ℝ)) * ∑ k ∈ Finset.range 64, ‖gradF (xNSGD k ω)‖ ≤
            2 * deltaZero F x0 / (tauConst 2 1 * 1 * (64 : ℝ) ^ (1 - (1 / 2 : ℝ))) +
              17 * (((2 : ℝ) / (1 : ℝ)) * Real.sqrt (deltaZero F x0 * 1) /
                (tauConst 2 1 ^ 2 * (64 : ℝ))) * Real.log (1 / (1 / 4 : ℝ)) +
              (((2 : ℝ) / (1 : ℝ)) * 1 * 1 / (tauConst 2 1 * (64 : ℝ) ^ (1 / 2 : ℝ))) *
                (1 + 12 * (Real.sqrt ((2 : ℝ) / (1 : ℝ)) / tauConst 2 1) *
                  Real.log (1 / (1 / 4 : ℝ))) +
              8 * 1 / (max 1 (1 * (64 : ℝ) ^ (1 : ℝ))) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ))}) ∧
       ((1 / (64 : ℝ)) * ∑ k ∈ Finset.range 64, ∫ ω, ‖gradF (xNGD k ω)‖ ∂P ≤
          deltaZero F x0 / (1 * tauConst 2 1 * (64 : ℝ) ^ (1 - (1 / 2 : ℝ))) +
            1 * ellParam 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) *
              ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ /
              (2 * tauConst 2 1 * (64 : ℝ) ^ (1 / 2 : ℝ))) ∧
       (1 - (1 / 4 : ℝ) ≤ P.real {ω |
          (1 / (64 : ℝ)) * ∑ k ∈ Finset.range 64, ‖gradF (xNGD k ω)‖ ≤
            2 * deltaZero F x0 / (1 * tauConst 2 1 * (64 : ℝ) ^ (1 - (1 / 2 : ℝ))) +
              (1 / (tauConst 2 1 * (64 : ℝ) ^ (1 / 2 : ℝ))) * ((2 : ℝ) / (1 : ℝ)) * 1 +
              (3 / tauConst 2 1 ^ 2) *
                (((2 : ℝ) / (1 : ℝ)) * (Real.sqrt (2 * deltaZero F x0 * 1) / (64 : ℝ)) +
                  (1 / (64 : ℝ) ^ (1 / 2 : ℝ)) * (((2 : ℝ) / (1 : ℝ)) ^ (3 / 2 : ℝ)) * 1) *
                Real.log (1 / (1 / 4 : ℝ))})) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨F, gradF, x0, D, hD_prob, gradf, hF_bdd, hdelta, hsmooth, hmat, hell, hmeas, hunb,
    hsubg, _, hpbcm_all⟩ := exists_nondegenerate_quadratic_problem
  have hpbcm : HasBoundedMomentGrad gradf gradF (3 / 2) 1 D :=
    hpbcm_all (3 / 2) (by norm_num) (by norm_num)
  have hr1 : 1 ≤ 1 := le_rfl
  have hr : 1 ≤ 2 := by decide
  obtain ⟨Ω, mΩ, P, hP_prob, Pseq, xiSeq, hP_meas, hxi_meas, hP_law, hxi_law,
    hstep_indep, hPxi_indep, hxi_indep⟩ :=
    exists_iid_haar_and_samples 2 1 (minibatchSize 1 1 64) hr D
  have hP_indep : ProbabilityTheory.iIndepFun Pseq P :=
    hstep_indep.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)
  have hT_cond : 2 * Real.log (2 / (1 / 2 : ℝ)) < muConst 2 1 * (64 : ℝ) := by
    have hlog4 : Real.log (2 / (1 / 2 : ℝ)) < 2 := by
      have h4 : (2 / (1 / 2 : ℝ)) = (4 : ℝ) := by norm_num
      have hexp2 : (4 : ℝ) < Real.exp 2 := by
        have h2e : (2 : ℝ) < Real.exp 1 := by
          have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
          linarith
        calc (4 : ℝ) = 2 * 2 := by norm_num
          _ < Real.exp 1 * Real.exp 1 := mul_lt_mul h2e h2e.le zero_lt_two (Real.exp_pos 1).le
          _ = Real.exp 2 := by rw [← Real.exp_add, one_add_one_eq_two]
      rwa [h4, Real.log_lt_iff_lt_exp (by norm_num)]
    have hmu : (1 / 12 : ℝ) ≤ muConst 2 1 := one_twelfth_le_muConst hr1 hr
    linarith
  have hsgd := thm_main_highprob hr1 hr hF_bdd one_pos hsmooth hmeas hunb hsubg x0 1 1
    hP_meas hxi_meas hP_law hxi_law hstep_indep hPxi_indep hxi_indep
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hT_cond
  have hnsgd_exp := thm_Lsmooth_rsnsgd hr1 hr hF_bdd hsmooth hmat hmeas hunb hpbcm x0
    1 1 one_pos (1 / 2) (by decide : 1 ≤ 64)
    hP_meas hxi_meas hP_law hxi_law hstep_indep hPxi_indep hxi_indep
  have hnsgd_hp := thm_high_minibatch_rsnsgd hr1 hr hF_bdd one_pos hsmooth hmeas hunb hpbcm x0
    1 1 one_pos (1 / 2) (by decide : 1 ≤ 64)
    hP_meas hxi_meas hP_law hxi_law hstep_indep hPxi_indep hxi_indep
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
  have hngd_exp := thm_rngd_exp hr1 hr hF_bdd hsmooth hmat x0 one_pos (1 / 2) (by decide : 1 ≤ 64)
    hP_meas hP_law hP_indep
  have hngd_hp := thm_rngd_hp hr1 hr hF_bdd one_pos hsmooth x0 one_pos (1 / 2) (by decide : 1 ≤ 64)
    hP_meas hP_law hP_indep (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
  dsimp only at hsgd hnsgd_exp hnsgd_hp hngd_exp hngd_hp
  simp only [Nat.cast_ofNat, Nat.cast_one] at hsgd hnsgd_exp hnsgd_hp hngd_exp hngd_hp
  exact ⟨F, gradF, x0, D, hD_prob, gradf, Ω, mΩ, P, hP_prob, Pseq, xiSeq,
    hF_bdd, hdelta, hsmooth, hmat, hell, hunb, hsubg, hpbcm,
    hsgd, hnsgd_exp, hnsgd_hp, hngd_exp, hngd_hp⟩

end NonVacuityBenchmark

end Papers.arxiv_2601_20399

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "OptMuon: Closed-Loop
   Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality",
   arXiv:2606.08783 (v2), https://arxiv.org/abs/2606.08783. Original paper copyright (c) 2026
   Ganzhao Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2606_08783.OptMuonIMartingale

/-!
# Second-Moment Tracking-Error Bound (`lemma:U:square:MuonI`) for OptMuon-I

Formalization of Lemma 5.15 (`lemma:U:square:MuonI`, `main.tex:769-771`, Appendix D.6
`main.tex:1946-2104`) of Ganzhao Yuan, *OptMuon: Closed-Loop Orthogonalized Momentum Methods for
Stochastic Optimization with Zero-Noise Optimality* (`arXiv:2606.08783`, v1) for OptMuon-I
(`q = 2 / 3`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_08783.optMuonI_U_sq_expect_le`: second-moment bound
  $\mathbb{E}[(\sum_{t=1}^T \gamma_t \|S_t\|_F^2)^2] \le C_u \ln^2(e + T)$.

## Source correspondence

* `lemma:U:square:MuonI` (`main.tex:769-771`, proof `1946-2104`): `optMuonI_U_sq_expect_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08783

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

private lemma optMuonI_KK_sq_expect_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟]
    {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ σ hG : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ}
    (hsmooth : IsIndividualSmooth L f gradf sgrad)
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (horth : IsPolarOrth orth)
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (hIID : IsIIDSampleSeq μ 𝒟 ξ)
    (N : ℕ) :
    Integrable (fun ω ↦ optMuonIK gradf sgrad orth θ X₁ ξ N ω ^ 2) μ ∧
      ∫ ω, optMuonIK gradf sgrad orth θ X₁ ξ N ω ^ 2 ∂μ ≤
        optMuonICK n L θ hG * Real.log (Real.exp 1 + (N : ℝ)) ^ 2 := by
  let ℱ := sampleFiltration ξ hIID.measurable
  have hlip := hsmooth.hasLipschitzGrad hsgrad_meas hVar hBG
  have hgrad_meas := measurable_gradf_of_hasLipschitzGrad hlip
  have hKK_ortho := optMuonI_KK_sq_expect_eq_sum θ X₁ hgrad_meas hsgrad_meas hVar hBG horth hIID N
  refine ⟨hKK_ortho.1, ?_⟩
  rcases optMuonI_sum_alpha_prev_S_prev_sq_expect_le X₁ (θ := θ) hsmooth hVar hBG horth
    hsgrad_meas hIID N with ⟨hαS_int, hterm1⟩
  rcases optMuonI_sum_R_mul_P_expect_le X₁ (θ := θ) hsmooth hVar hBG horth hsgrad_meas hIID N
    with ⟨hRP_int, hRP_final⟩
  have hKt2_int : ∀ t ∈ Icc 1 N,
      Integrable (fun ω ↦ optMuonIKTerm gradf sgrad orth θ X₁ ξ t ω ^ 2) μ := fun t ht ↦
    optMuonI_integrable_of_sm_ae_bound (((stronglyMeasurable_optMuonIKTerm hgrad_meas
      hsgrad_meas horth.measurable θ X₁ hIID.measurable t).mono (ℱ.le t)).pow 2) (by
        filter_upwards [optMuonIKTerm_abs_le_ae (orth := orth) (θ := θ) (ξ := ξ) X₁ hsgrad_meas
          hVar hBG hIID (Finset.mem_Icc.mp ht).1] with ω hω
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  let δ : ℝ := (n : ℝ) * L ^ 2 * θ ^ 2
  let ϖ : ℝ := (1 + hG ^ 2) ^ (2 / 3 : ℝ)
  have hA_int : Integrable (fun ω ↦ (32 * hG ^ 2 * ϖ) * ∑ t ∈ Icc 1 N,
      optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2) μ := hαS_int.const_mul _
  have hB_int : Integrable (fun ω ↦ (64 * δ) * ∑ t ∈ Icc 1 N,
      optMuonIRTerm sgrad orth θ X₁ ξ t ω *
        optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω) μ := hRP_int.const_mul _
  have hAB_int : Integrable (fun ω ↦ (32 * hG ^ 2 * ϖ) * ∑ t ∈ Icc 1 N,
      optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 +
      (64 * δ) * ∑ t ∈ Icc 1 N, optMuonIRTerm sgrad orth θ X₁ ξ t ω *
        optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω) μ := hA_int.add hB_int
  have hae_sum : (fun ω ↦ ∑ t ∈ Icc 1 N, optMuonIKTerm gradf sgrad orth θ X₁ ξ t ω ^ 2) ≤ᵐ[μ]
      fun ω ↦ (32 * hG ^ 2 * ϖ) * (∑ t ∈ Icc 1 N, optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2) +
        (64 * δ) * (∑ t ∈ Icc 1 N, optMuonIRTerm sgrad orth θ X₁ ξ t ω *
          optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω) := by
    filter_upwards [(Icc 1 N).eventually_all.mpr (optMuonIKTerm_sq_le_ae X₁ hsmooth hlip hVar hBG
      horth hsgrad_meas hIID N)] with ω hω
    calc ∑ t ∈ Icc 1 N, optMuonIKTerm gradf sgrad orth θ X₁ ξ t ω ^ 2
        ≤ ∑ t ∈ Icc 1 N, (32 * hG ^ 2 * ϖ * (optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω *
            ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2) +
            64 * δ * (optMuonIRTerm sgrad orth θ X₁ ξ t ω *
              optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω)) := Finset.sum_le_sum hω
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hKK_le_int : ∫ ω, optMuonIK gradf sgrad orth θ X₁ ξ N ω ^ 2 ∂μ ≤
      (32 * hG ^ 2 * ϖ) * ∫ ω, ∑ t ∈ Icc 1 N, optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 ∂μ +
      (64 * δ) * ∫ ω, ∑ t ∈ Icc 1 N, optMuonIRTerm sgrad orth θ X₁ ξ t ω *
        optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω ∂μ := by
    rw [hKK_ortho.2, ← integral_finsetSum (Icc 1 N) hKt2_int]
    have hm := integral_mono_ae (integrable_finsetSum (Icc 1 N) hKt2_int) hAB_int hae_sum
    rwa [integral_add hA_int hB_int, integral_const_mul, integral_const_mul] at hm
  let x : ℝ := Real.sqrt (∫ ω, optMuonIK gradf sgrad orth θ X₁ ξ N ω ^ 2 ∂μ)
  let a : ℝ := optMuonICwU n L θ hG
  let L_log : ℝ := Real.log (Real.exp 1 + (N : ℝ))
  have hlogN : 1 ≤ L_log := optMuonI_one_le_log_exp_add_of_nonneg (Nat.cast_nonneg N)
  have hx_sq : x ^ 2 = ∫ ω, optMuonIK gradf sgrad orth θ X₁ ξ N ω ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hκ := optMuonIKappa_ge_24 n L θ hG
  have hlogκ := optMuonI_one_le_log_exp_add_of_nonneg
    (mul_nonneg (by linarith) (by positivity : 0 ≤ 1 + hG ^ 2))
  have hR0 : 0 ≤ optMuonICR n L θ hG := optMuonICR_nonneg n L θ hG
  have hI90 : 90 ≤ optMuonICI hG := optMuonICI_ge_90 hG
  have hJ0 : 0 ≤ optMuonICJ n L θ hG := optMuonICJ_nonneg n L θ hG
  have hc0 := optMuonICc_nonneg n L θ hG
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
  have hϖ0 : 0 ≤ ϖ := by dsimp only [ϖ]; positivity
  have h1_le_sum : 1 ≤ hG ^ 2 + optMuonICI hG + optMuonICJ n L θ hG := by linarith [sq_nonneg hG]
  have h64δR : 0 ≤ 64 * δ * optMuonICR n L θ hG :=
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) hδ0) hR0
  have hδR_le_a : 64 * δ * optMuonICR n L θ hG ≤ a := by
    have h1 := le_mul_of_one_le_right h64δR h1_le_sum
    have h2 : 0 ≤ 64 * hG ^ 2 * ϖ * optMuonICc n L θ hG := by positivity
    dsimp only [a, δ, ϖ]; rw [optMuonICwU_apply]
    linarith [h1, h2]
  have ha0 : 0 ≤ a := h64δR.trans hδR_le_a
  have hterm1_sq : 32 * hG ^ 2 * ϖ * (2 * optMuonICc n L θ hG * L_log) ≤
      64 * hG ^ 2 * ϖ * optMuonICc n L θ hG * L_log ^ 2 := by
    have hL_sq : L_log ≤ L_log ^ 2 := by nlinarith
    have hcoeff : 0 ≤ 64 * hG ^ 2 * ϖ * optMuonICc n L θ hG := by positivity
    calc 32 * hG ^ 2 * ϖ * (2 * optMuonICc n L θ hG * L_log)
        = (64 * hG ^ 2 * ϖ * optMuonICc n L θ hG) * L_log := by ring
      _ ≤ (64 * hG ^ 2 * ϖ * optMuonICc n L θ hG) * L_log ^ 2 :=
          mul_le_mul_of_nonneg_left hL_sq hcoeff
  have hKK1 := hKK_le_int.trans (add_le_add
    ((mul_le_mul_of_nonneg_left hterm1 (by positivity)).trans hterm1_sq)
    (mul_le_mul_of_nonneg_left hRP_final (by positivity)))
  have hLx : 64 * δ * (optMuonICR n L θ hG * L_log * x) ≤ a * L_log * x := by
    calc 64 * δ * (optMuonICR n L θ hG * L_log * x)
        = 64 * δ * optMuonICR n L θ hG * (L_log * x) := by ring
      _ ≤ a * (L_log * x) :=
          mul_le_mul_of_nonneg_right hδR_le_a (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
      _ = a * L_log * x := by ring
  have ha_eq : 64 * hG ^ 2 * ϖ * optMuonICc n L θ hG +
      64 * δ * optMuonICR n L θ hG * (hG ^ 2 + optMuonICI hG + optMuonICJ n L θ hG) = a := by
    dsimp only [a, δ, ϖ]; rw [optMuonICwU_apply]
  have hquad : x ^ 2 ≤ a * L_log ^ 2 + a * L_log * x := by
    have h1 : x ^ 2 ≤ a * L_log ^ 2 + 64 * δ * (optMuonICR n L θ hG * L_log * x) := by
      calc x ^ 2 = ∫ ω, optMuonIK gradf sgrad orth θ X₁ ξ N ω ^ 2 ∂μ := hx_sq
        _ ≤ _ := hKK1
        _ = a * L_log ^ 2 + 64 * δ * (optMuonICR n L θ hG * L_log * x) := by
            rw [← ha_eq]; dsimp only [x, L_log]; ring
    linarith
  have hfinal : x ^ 2 ≤ 4 * (a ^ 2 + a) * L_log ^ 2 := by
    nlinarith [sq_nonneg (a * L_log - x),
      mul_nonneg (by positivity : 0 ≤ 3 * a ^ 2 + 2 * a) (sq_nonneg L_log)]
  rw [optMuonICK_apply]; exact hx_sq ▸ hfinal

/-- Lemma `lemma:U:square:MuonI` (`main.tex:769-771`, proof `1946-2104`):
$\mathbb{E}\Bigl[\bigl(\sum_{t=1}^T \gamma_t \|S_t\|_F^2\bigr)^2\Bigr] \le C_u \ln^2(e + T)$ for
all $T \in \mathbb{N}$. -/
theorem optMuonI_U_sq_expect_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟]
    {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ σ hG : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ}
    (hsmooth : IsIndividualSmooth L f gradf sgrad)
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (horth : IsPolarOrth orth)
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (hIID : IsIIDSampleSeq μ 𝒟 ξ)
    (T : ℕ) :
    ∫ ω, (∑ t ∈ Icc 1 T, optMuonIGamma sgrad orth θ X₁ ξ t ω *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2) ^ 2 ∂μ ≤
      optMuonICu n L θ hG * Real.log (Real.exp 1 + T) ^ 2 := by
  let ℱ := sampleFiltration ξ hIID.measurable
  have hlip := hsmooth.hasLipschitzGrad hsgrad_meas hVar hBG
  have hgrad_meas := measurable_gradf_of_hasLipschitzGrad hlip
  have hgrad_bdd := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG
  have hhG := (isBoundedStochGrad_iff.mp hBG).1.le
  let U : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T,
    optMuonIGamma sgrad orth θ X₁ ξ t ω * ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2
  have hU_nn : ∀ ω, 0 ≤ U ω := fun ω ↦ Finset.sum_nonneg fun t _ ↦
    mul_nonneg (optMuonIGamma_nonneg sgrad orth θ X₁ ξ t ω) (sq_nonneg _)
  have hU_sm : StronglyMeasurable U :=
    Finset.stronglyMeasurable_fun_sum (Icc 1 T) fun t _ ↦
      ((stronglyMeasurable_optMuonIGamma hsgrad_meas horth.measurable θ X₁ hIID.measurable t).mono
        (ℱ.le t)).mul ((continuous_norm.comp_stronglyMeasurable ((stronglyMeasurable_optMuonIS
        hgrad_meas hsgrad_meas horth.measurable θ X₁ hIID.measurable t).mono (ℱ.le t))).pow 2)
  have hS_bd := optMuonIS_norm_le_ae (orth := orth) θ X₁ hsgrad_meas hVar hBG hIID T
  have hU_bdd : ∀ᵐ ω ∂μ, U ω ≤ (T : ℝ) * ((2 * (T : ℝ) + 1) * hG) ^ 2 := by
    filter_upwards [(Icc 1 T).eventually_all.mpr fun t ht ↦
      hS_bd t (Finset.mem_Icc.mp ht).2] with ω hS
    have hsum : U ω ≤ ∑ _ ∈ Icc 1 T, ((2 * (T : ℝ) + 1) * hG) ^ 2 :=
      Finset.sum_le_sum fun t ht ↦
        (mul_le_mul (optMuonIGamma_le_one sgrad orth θ X₁ ξ t ω)
          (pow_le_pow_left₀ (norm_nonneg _) (hS t ht) 2) (sq_nonneg _) zero_le_one).trans_eq
          (one_mul _)
    have hcard : (Icc 1 T).card = T := by simp [Nat.card_Icc]
    simpa only [Finset.sum_const, nsmul_eq_mul, hcard] using hsum
  have hU2_int : Integrable (fun ω ↦ U ω ^ 2) μ :=
    optMuonI_integrable_of_sm_ae_bound (hU_sm.pow 2) (by
      filter_upwards [hU_bdd] with ω hω
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hU_nn ω) hω 2)
  rcases optMuonI_II_expect_props X₁ (θ := θ) hsmooth hVar hBG horth hsgrad_meas hIID (T + 1) with
    ⟨-, hII2_int, -, hII2_exp⟩
  rcases optMuonI_IJ_expect_props X₁ (θ := θ) hsmooth hBG horth hsgrad_meas hIID (T + 1) with
    ⟨-, -, hJJ2_int, -, hJJ2_exp⟩
  rcases optMuonI_KK_sq_expect_le hsmooth hVar hBG horth hsgrad_meas hIID (T + 1) with
    ⟨hKK2_int, hKK2_exp⟩
  have hpw : ∀ ω, U ω ^ 2 ≤ 144 * (hG ^ 4 + optMuonII gradf sgrad orth θ X₁ ξ (T + 1) ω ^ 2 +
      optMuonIJ sgrad orth L θ X₁ ξ (T + 1) ω ^ 2 +
      optMuonIK gradf sgrad orth θ X₁ ξ (T + 1) ω ^ 2) := fun ω ↦ by
    have h1 : U ω ≤ ∑ t ∈ Icc 1 T, Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 :=
      Finset.sum_le_sum fun t _ ↦
        mul_le_mul_of_nonneg_right (optMuonIGamma_le_sqrt_alpha sgrad orth θ X₁ ξ t ω) (sq_nonneg _)
    have h2 := optMuonI_sqrt_alpha_S_sq_le_pathwise L θ X₁ ξ hsmooth hlip horth T ω
    have hP0 : optMuonIP gradf sgrad orth θ X₁ ξ 0 ω ≤ hG ^ 2 := by
      have hS0 : ‖optMuonIS gradf sgrad orth θ X₁ ξ 0 ω‖ ≤ hG := by
        simpa only [optMuonIS_apply, optMuonIM_zero, optMuonIX_zero, zero_sub, norm_neg] using
          hgrad_bdd X₁
      simpa [optMuonIP_apply] using pow_le_pow_left₀ (norm_nonneg _) hS0 2
    have hB := congrFun (optMuonI_sum_B_div_sqrt_alpha_int gradf orth sgrad L θ X₁ ξ (T + 1)) ω
    have hU_le : U ω ≤ 6 * (hG ^ 2 + optMuonII gradf sgrad orth θ X₁ ξ (T + 1) ω +
        optMuonIJ sgrad orth L θ X₁ ξ (T + 1) ω +
        optMuonIK gradf sgrad orth θ X₁ ξ (T + 1) ω) := by linarith
    have hsq := pow_le_pow_left₀ (hU_nn ω) hU_le 2
    set a := hG ^ 2; set b := optMuonII gradf sgrad orth θ X₁ ξ (T + 1) ω
    set c := optMuonIJ sgrad orth L θ X₁ ξ (T + 1) ω
    set d := optMuonIK gradf sgrad orth θ X₁ ξ (T + 1) ω
    have h4 : (6 * (a + b + c + d)) ^ 2 ≤ 144 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
        sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
    have ha4 : a ^ 2 = hG ^ 4 := by dsimp only [a]; ring
    linarith
  have h01_int : Integrable (fun ω ↦ hG ^ 4 + optMuonII gradf sgrad orth θ X₁ ξ (T + 1) ω ^ 2) μ :=
    (integrable_const (hG ^ 4)).add hII2_int
  have h012_int : Integrable (fun ω ↦ hG ^ 4 + optMuonII gradf sgrad orth θ X₁ ξ (T + 1) ω ^ 2 +
      optMuonIJ sgrad orth L θ X₁ ξ (T + 1) ω ^ 2) μ := h01_int.add hJJ2_int
  have hRHS_int : Integrable (fun ω ↦ 144 * (hG ^ 4 +
      optMuonII gradf sgrad orth θ X₁ ξ (T + 1) ω ^ 2 +
      optMuonIJ sgrad orth L θ X₁ ξ (T + 1) ω ^ 2 +
      optMuonIK gradf sgrad orth θ X₁ ξ (T + 1) ω ^ 2)) μ := (h012_int.add hKK2_int).const_mul 144
  have hint : ∫ ω, U ω ^ 2 ∂μ ≤ 144 * (hG ^ 4 +
      ∫ ω, optMuonII gradf sgrad orth θ X₁ ξ (T + 1) ω ^ 2 ∂μ +
      ∫ ω, optMuonIJ sgrad orth L θ X₁ ξ (T + 1) ω ^ 2 ∂μ +
      ∫ ω, optMuonIK gradf sgrad orth θ X₁ ξ (T + 1) ω ^ 2 ∂μ) := by
    have hm := integral_mono hU2_int hRHS_int hpw
    rwa [integral_const_mul, integral_add h012_int hKK2_int, integral_add h01_int hJJ2_int,
      integral_add (integrable_const (hG ^ 4)) hII2_int, integral_const, smul_eq_mul,
      probReal_univ, one_mul] at hm
  have hlogT : 1 ≤ Real.log (Real.exp 1 + (T : ℝ)) :=
    optMuonI_one_le_log_exp_add_of_nonneg (Nat.cast_nonneg T)
  have hlog_sq := optMuonI_log_exp_add_succ_sq_le T
  have hG4 : hG ^ 4 ≤ 2 * hG ^ 4 * Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by
    have : 1 ≤ Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by nlinarith
    nlinarith [show 0 ≤ hG ^ 4 by positivity]
  have hκ := optMuonIKappa_ge_24 n L θ hG
  have hlog := optMuonI_one_le_log_exp_add_of_nonneg
    (mul_nonneg (by linarith) (by positivity : 0 ≤ 1 + hG ^ 2))
  have hI0 : 0 ≤ optMuonICI hG ^ 2 := sq_nonneg _
  have hJ0 : 0 ≤ optMuonICJ n L θ hG ^ 2 := sq_nonneg _
  have hK0 : 0 ≤ optMuonICK n L θ hG := optMuonICK_nonneg n L θ hG
  have hcomb : hG ^ 4 + (optMuonICI hG ^ 2 + optMuonICJ n L θ hG ^ 2 + optMuonICK n L θ hG) *
      Real.log (Real.exp 1 + ((T + 1 : ℕ) : ℝ)) ^ 2 ≤
      2 * (hG ^ 4 + optMuonICI hG ^ 2 + optMuonICJ n L θ hG ^ 2 + optMuonICK n L θ hG) *
        Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hlog_sq (show 0 ≤ optMuonICI hG ^ 2 +
      optMuonICJ n L θ hG ^ 2 + optMuonICK n L θ hG by positivity)]
  rw [optMuonICu_apply]; nlinarith

end Papers.arxiv_2606_08783

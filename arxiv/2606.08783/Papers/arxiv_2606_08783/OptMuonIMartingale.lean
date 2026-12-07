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

public import Papers.arxiv_2606_08783.OptMuonICumulative

/-!
# Martingale Orthogonality and Cross-Term Bounds for OptMuon-I

Martingale orthogonality identity $\mathbb{E}[K_N^2] = \sum_{t=1}^N \mathbb{E}[K_t^2]$,
almost-sure quadratic bound on each martingale increment $K_t^2$, summation-by-parts decomposition
for $\sum R_t P_{t-1}$, and the quadratic cross-term expectation estimates needed for
`lemma:U:square:MuonI` (Appendix D.6) in Ganzhao Yuan, *OptMuon: Closed-Loop Orthogonalized
Momentum Methods for Stochastic Optimization with Zero-Noise Optimality* (`arXiv:2606.08783`,
v1), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_08783.optMuonI_KK_sq_expect_eq_sum`: martingale second-moment expansion
  $\mathbb{E}[(\sum_{t=1}^N K_t)^2] = \sum_{t=1}^N \mathbb{E}[K_t^2]$.
* `Papers.arxiv_2606_08783.optMuonIKTerm_sq_le_ae`: almost-sure pointwise upper bound on
  $K_t^2$ in terms of $\alpha_{t-1} \|S_{t-1}\|_F^2$ and $R_t P_{t-1}$.
* `Papers.arxiv_2606_08783.optMuonI_sum_alpha_prev_S_prev_sq_expect_le`: bound on
  $\mathbb{E}[\sum_{t=1}^N \alpha_{t-1} \|S_{t-1}\|_F^2]$.
* `Papers.arxiv_2606_08783.optMuonI_sum_R_mul_P_expect_le`: bound on
  $\mathbb{E}[\sum_{t=1}^N R_t P_{t-1}]$.

## Source correspondence

* `lemma:U:square:MuonI` (`main.tex:769-771`, proof `1946-2104`, intermediate martingale steps):
  `optMuonI_KK_sq_expect_eq_sum`, `optMuonIKTerm_sq_le_ae`,
  `optMuonI_sum_alpha_prev_S_prev_sq_expect_le`, `optMuonI_sum_R_mul_P_expect_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08783

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

/-- Martingale second-moment orthogonality
$\mathbb{E}[(\sum_{t=1}^N K_t)^2] = \sum_{t=1}^N \mathbb{E}[K_t^2]$. -/
theorem optMuonI_KK_sq_expect_eq_sum {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟]
    {m n : ℕ} {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ} {σ hG : ℝ}
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hgrad_meas : Measurable gradf) (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ) (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    (horth : IsPolarOrth orth) (hIID : IsIIDSampleSeq μ 𝒟 ξ) :
    ∀ N : ℕ, Integrable (fun ω ↦ optMuonIK gradf sgrad orth θ X₁ ξ N ω ^ 2) μ ∧
      ∫ ω, optMuonIK gradf sgrad orth θ X₁ ξ N ω ^ 2 ∂μ =
        ∑ t ∈ Icc 1 N, ∫ ω, optMuonIKTerm gradf sgrad orth θ X₁ ξ t ω ^ 2 ∂μ
  | 0 => by simp [optMuonIK_apply]
  | k + 1 => by
    let ℱ := sampleFiltration ξ hIID.measurable
    have ih := optMuonI_KK_sq_expect_eq_sum θ X₁ hgrad_meas hsgrad_meas hVar hBG horth hIID k
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hk_not : k + 1 ∉ Icc 1 k := by simp
    have hK_meas : StronglyMeasurable[ℱ k] (optMuonIK gradf sgrad orth θ X₁ ξ k) := by
      rw [optMuonIK_def]
      exact Finset.stronglyMeasurable_fun_sum (Icc 1 k) fun i hi ↦
        (stronglyMeasurable_optMuonIKTerm hgrad_meas hsgrad_meas horth.measurable θ X₁
          hIID.measurable i).mono (ℱ.mono (Finset.mem_Icc.mp hi).2)
    have ht_meas : StronglyMeasurable (optMuonIKTerm gradf sgrad orth θ X₁ ξ (k + 1)) :=
      (stronglyMeasurable_optMuonIKTerm hgrad_meas hsgrad_meas horth.measurable θ X₁
        hIID.measurable (k + 1)).mono (ℱ.le (k + 1))
    obtain ⟨CK, hCK0, hCK_bdd⟩ := optMuonIK_bdd_ae (orth := orth) (θ := θ) (ξ := ξ) X₁
      hsgrad_meas hVar hBG hIID k
    have hkt_abs := optMuonIKTerm_abs_le_ae (orth := orth) (θ := θ) (ξ := ξ) X₁ hsgrad_meas hVar
      hBG hIID hk1
    have ht2_int : Integrable (fun ω ↦ optMuonIKTerm gradf sgrad orth θ X₁ ξ (k + 1) ω ^ 2) μ :=
      optMuonI_integrable_of_sm_ae_bound (ht_meas.pow 2) (by
        filter_upwards [hkt_abs] with ω hω
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
    have hprod_int : Integrable (fun ω ↦ 2 * (optMuonIK gradf sgrad orth θ X₁ ξ k ω *
        optMuonIKTerm gradf sgrad orth θ X₁ ξ (k + 1) ω)) μ := by
      refine (optMuonI_integrable_of_sm_ae_bound
        ((hK_meas.mono (ℱ.le k)).mul ht_meas)
        (C := CK * (2 * (1 + ((k + 1 : ℕ) : ℝ)) ^ (1 / 3 : ℝ) *
          ((2 * ((k + 1 : ℕ) : ℝ) + 1) * hG * (4 * hG)))) ?_).const_mul 2
      filter_upwards [hCK_bdd, hkt_abs] with ω h1 h2
      change |optMuonIK gradf sgrad orth θ X₁ ξ k ω *
        optMuonIKTerm gradf sgrad orth θ X₁ ξ (k + 1) ω| ≤ _
      rw [abs_mul]; exact mul_le_mul (h1 k le_rfl) h2 (abs_nonneg _) hCK0
    have h12_int : Integrable (fun ω ↦ optMuonIK gradf sgrad orth θ X₁ ξ k ω ^ 2 +
        optMuonIKTerm gradf sgrad orth θ X₁ ξ (k + 1) ω ^ 2) μ := ih.1.add ht2_int
    have heq : (fun ω ↦ optMuonIK gradf sgrad orth θ X₁ ξ (k + 1) ω ^ 2) = fun ω ↦
        (optMuonIK gradf sgrad orth θ X₁ ξ k ω ^ 2 +
          optMuonIKTerm gradf sgrad orth θ X₁ ξ (k + 1) ω ^ 2) +
          2 * (optMuonIK gradf sgrad orth θ X₁ ξ k ω *
            optMuonIKTerm gradf sgrad orth θ X₁ ξ (k + 1) ω) := by
      ext ω; simp only [optMuonIK_apply, hIcc, Finset.sum_insert hk_not]; ring
    have hzero : ∫ ω, optMuonIK gradf sgrad orth θ X₁ ξ k ω *
        optMuonIKTerm gradf sgrad orth θ X₁ ξ (k + 1) ω ∂μ = 0 := by
      have hz := integral_mul_optMuonIK_eq_zero (θ := θ) (X₁ := X₁) hgrad_meas hsgrad_meas
        horth.measurable hVar hBG hIID hk1 (W := optMuonIK gradf sgrad orth θ X₁ ξ k) (BW := CK)
        (by simpa only [Nat.add_sub_cancel] using hK_meas)
        (by filter_upwards [hCK_bdd] with ω hω; exact hω k le_rfl)
      simpa only [optMuonIKTerm_apply] using hz
    refine ⟨?_, ?_⟩
    · rw [heq]; exact h12_int.add hprod_int
    · rw [heq, integral_add h12_int hprod_int, integral_add ih.1 ht2_int,
        integral_const_mul, hzero, mul_zero, add_zero, ih.2, hIcc, Finset.sum_insert hk_not,
        add_comm]

/-- Almost-sure upper bound on $K_t^2$ in terms of $\alpha_{t-1} \|S_{t-1}\|_F^2$ and
$R_t P_{t-1}$. -/
theorem optMuonIKTerm_sq_le_ae {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟] {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ σ hG : ℝ} (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsmooth : IsIndividualSmooth L f gradf sgrad) (hlip : TauCeti.HasLipschitzGrad L f gradf)
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ) (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    (horth : IsPolarOrth orth) (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hIID : IsIIDSampleSeq μ 𝒟 ξ) (N : ℕ) :
    ∀ t ∈ Icc 1 N, ∀ᵐ ω ∂μ, optMuonIKTerm gradf sgrad orth θ X₁ ξ t ω ^ 2 ≤
      32 * hG ^ 2 * (1 + hG ^ 2) ^ (2 / 3 : ℝ) *
          (optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω *
            ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2) +
        64 * ((n : ℝ) * L ^ 2 * θ ^ 2) * (optMuonIRTerm sgrad orth θ X₁ ξ t ω *
          optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω) := by
  intro t ht
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have hgrad_bdd := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG
  have hsgrad_lip := (isIndividualSmooth_iff.mp hsmooth).2.2
  let ϖ : ℝ := (1 + hG ^ 2) ^ (2 / 3 : ℝ)
  let δ : ℝ := (n : ℝ) * L ^ 2 * θ ^ 2
  have hϖ_ge1 : 1 ≤ ϖ := Real.one_le_rpow (by nlinarith [sq_nonneg hG]) (by norm_num)
  filter_upwards [optMuonI_ae_forall_Icc_norm_G orth θ X₁ hBG hIID N] with ω hG_all
  have hαt := optMuonIAlpha_pos sgrad orth θ X₁ ξ t ω
  have hαp := optMuonIAlpha_pos sgrad orth θ X₁ ξ (t - 1) ω
  have h1m0 : 0 ≤ 1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω :=
    sub_nonneg.mpr (optMuonIAlpha_le_one sgrad orth θ X₁ ξ t ω)
  have h1m1 : 1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω ≤ 1 := by linarith
  let ζ := optMuonIEps gradf sgrad orth θ X₁ ξ t ω -
    (1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) • optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω
  have hζ_eq : ζ = optMuonIAlpha sgrad orth θ X₁ ξ t ω •
      optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω +
      (optMuonIEps gradf sgrad orth θ X₁ ξ t ω - optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω) := by
    dsimp only [ζ]; simp only [sub_smul, one_smul]; abel
  have hεp_bd : ‖optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω‖ ≤ 2 * hG := by
    rw [optMuonIEpsPrev_apply]
    have h1 := (hG_all t ht).2; have h2 := hgrad_bdd (optMuonIX sgrad orth θ X₁ ξ (t - 1) ω)
    exact (norm_sub_le _ _).trans (by linarith)
  have hdiff_bd : ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω -
      optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω‖ ≤
      2 * L * ‖optMuonIX sgrad orth θ X₁ ξ t ω - optMuonIX sgrad orth θ X₁ ξ (t - 1) ω‖ := by
    have heq : optMuonIEps gradf sgrad orth θ X₁ ξ t ω -
        optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω =
        (optMuonIG sgrad orth θ X₁ ξ t ω - optMuonIGPrev sgrad orth θ X₁ ξ t ω) -
          (gradf (optMuonIX sgrad orth θ X₁ ξ t ω) -
            gradf (optMuonIX sgrad orth θ X₁ ξ (t - 1) ω)) := by
      rw [optMuonIEps_apply, optMuonIEpsPrev_apply]; abel
    have hG1 : ‖optMuonIG sgrad orth θ X₁ ξ t ω - optMuonIGPrev sgrad orth θ X₁ ξ t ω‖ ≤
        L * ‖optMuonIX sgrad orth θ X₁ ξ t ω - optMuonIX sgrad orth θ X₁ ξ (t - 1) ω‖ := by
      rw [optMuonIG_eq sgrad orth θ X₁ ξ ht1 ω, optMuonIGPrev_eq sgrad orth θ X₁ ξ ht1 ω]
      exact hsgrad_lip (ξ t ω) _ _
    have hf1 := hlip.lipschitz (optMuonIX sgrad orth θ X₁ ξ t ω)
      (optMuonIX sgrad orth θ X₁ ξ (t - 1) ω)
    rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
  have hX_sq : ‖optMuonIX sgrad orth θ X₁ ξ t ω - optMuonIX sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 =
      (n : ℝ) * θ ^ 2 * optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
        ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht1; simp only [Nat.add_sub_cancel]
    have hsub : optMuonIX sgrad orth θ X₁ ξ (k + 1) ω - optMuonIX sgrad orth θ X₁ ξ k ω =
        -((θ * optMuonIGamma sgrad orth θ X₁ ξ k ω * ‖optMuonIM sgrad orth θ X₁ ξ k ω‖) •
          orth (optMuonIM sgrad orth θ X₁ ξ k ω)) := by rw [optMuonIX_succ]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, horth.frobenius_norm_sq_eq]
    ring
  have hζ_sq : ‖ζ‖ ^ 2 ≤ 8 * hG ^ 2 * optMuonIAlpha sgrad orth θ X₁ ξ t ω ^ 2 +
      8 * δ * optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
        ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 := by
    have htri : ‖ζ‖ ≤ optMuonIAlpha sgrad orth θ X₁ ξ t ω *
        ‖optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω‖ +
        ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω -
          optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω‖ := by
      rw [hζ_eq]; refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hαt]
    have hsq1 : ‖ζ‖ ^ 2 ≤ 2 * (optMuonIAlpha sgrad orth θ X₁ ξ t ω *
        ‖optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω‖) ^ 2 +
        2 * ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω -
          optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg
        (optMuonIAlpha sgrad orth θ X₁ ξ t ω * ‖optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω‖ -
          ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω -
            optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω‖)]
    have hsq2 : (optMuonIAlpha sgrad orth θ X₁ ξ t ω *
        ‖optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω‖) ^ 2 ≤
        4 * hG ^ 2 * optMuonIAlpha sgrad orth θ X₁ ξ t ω ^ 2 := by
      rw [mul_pow]; nlinarith [pow_le_pow_left₀ (norm_nonneg _) hεp_bd 2,
        sq_nonneg (optMuonIAlpha sgrad orth θ X₁ ξ t ω)]
    have hsq3 : ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω -
        optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
        4 * δ * optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
          ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 := by
      have h := (pow_le_pow_left₀ (norm_nonneg _) hdiff_bd 2).trans_eq (show
        (2 * L * ‖optMuonIX sgrad orth θ X₁ ξ t ω -
          optMuonIX sgrad orth θ X₁ ξ (t - 1) ω‖) ^ 2 =
        4 * L ^ 2 * ‖optMuonIX sgrad orth θ X₁ ξ t ω -
          optMuonIX sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 by ring)
      rw [hX_sq] at h; exact h.trans_eq (by dsimp only [δ]; ring)
    linarith
  have hK_sq : optMuonIKTerm gradf sgrad orth θ X₁ ξ t ω ^ 2 ≤
      4 / optMuonIAlpha sgrad orth θ X₁ ξ t ω *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 * ‖ζ‖ ^ 2 := by
    have hfac : |2 * ((1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω))| ≤
        2 / Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) := by
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1m1
        (Real.sqrt_nonneg _)) zero_le_two).trans_eq (mul_one_div _ _)
    have habs : |optMuonIKTerm gradf sgrad orth θ X₁ ξ t ω| ≤
        (2 / Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω)) *
          (‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ * ‖ζ‖) := by
      rw [optMuonIKTerm_apply, abs_mul]
      exact mul_le_mul hfac (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, mul_pow, div_pow, mul_pow, Real.sq_sqrt hαt.le] at hsq
    exact hsq.trans_eq (by ring)
  have hcomb := hK_sq.trans (mul_le_mul_of_nonneg_left hζ_sq (by positivity))
  have hα_varpi : optMuonIAlpha sgrad orth θ X₁ ξ t ω ≤
      ϖ * optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω := by
    rcases eq_or_lt_of_le ht1 with rfl | _
    · simp only [Nat.sub_self, optMuonIAlpha_zero, optMuonIAlpha_one, mul_one]; exact hϖ_ge1
    · have hrat := (optMuonI_prelim_bounds_pathwise (T := N) (ω := ω)
        (fun i hi ↦ (hG_all i hi).1) (fun i hi ↦ (hG_all i hi).2)
        hgrad_bdd).2 (t - 1) t (by omega) (Nat.sub_le t 1) (Finset.mem_Icc.mp ht).2
      exact (div_le_iff₀ hαp).mp hrat.1
  have ht1_bd : 4 / optMuonIAlpha sgrad orth θ X₁ ξ t ω *
      ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 *
      (8 * hG ^ 2 * optMuonIAlpha sgrad orth θ X₁ ξ t ω ^ 2) ≤
      32 * hG ^ 2 * ϖ * (optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2) := by
    have heq : 4 / optMuonIAlpha sgrad orth θ X₁ ξ t ω *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 *
        (8 * hG ^ 2 * optMuonIAlpha sgrad orth θ X₁ ξ t ω ^ 2) =
        32 * hG ^ 2 * (optMuonIAlpha sgrad orth θ X₁ ξ t ω *
          ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2) := by field_simp [hαt.ne']; ring
    rw [heq]; nlinarith [mul_le_mul_of_nonneg_right hα_varpi
      (sq_nonneg ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖)]
  have ht2_bd : 4 / optMuonIAlpha sgrad orth θ X₁ ξ t ω *
      ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 *
      (8 * δ * optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
        ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2) ≤
      64 * δ * (optMuonIRTerm sgrad orth θ X₁ ξ t ω *
        optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω) := by
    have heq : optMuonIRTerm sgrad orth θ X₁ ξ t ω *
          optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω =
        optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
          ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 *
          ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 /
          optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω := by
      rw [optMuonIRTerm_apply, optMuonIP_apply, div_mul_div_comm, Real.mul_self_sqrt hαp.le]
    have hrat_inv : (optMuonIAlpha sgrad orth θ X₁ ξ t ω)⁻¹ ≤
        2 * (optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hαt hαp, one_mul]
      exact (div_le_iff₀ hαt).mp (optMuonIAlpha_prev_div_le_two sgrad orth θ X₁ ξ ht1 ω)
    have hlhs : 4 / optMuonIAlpha sgrad orth θ X₁ ξ t ω *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 *
        (8 * δ * optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
          ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2) =
        32 * δ * (optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
          ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 *
          ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2) *
          (optMuonIAlpha sgrad orth θ X₁ ξ t ω)⁻¹ := by ring
    rw [hlhs, heq]
    have hnn : 0 ≤ 32 * δ * (optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
        ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2) := by positivity
    exact (mul_le_mul_of_nonneg_left hrat_inv hnn).trans_eq (by ring)
  have hadd := add_le_add ht1_bd ht2_bd; rw [← mul_add] at hadd; exact hcomb.trans hadd

private lemma optMuonIP_le_terms {m n : ℕ} {Ξ Ω : Type*} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ hG : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ}
    (hsmooth : IsIndividualSmooth L f gradf sgrad) (hlip : TauCeti.HasLipschitzGrad L f gradf)
    (horth : IsPolarOrth orth) (hgrad_bdd : ∀ X, ‖gradf X‖ ≤ hG) (k : ℕ) (ω : Ω) :
    optMuonIP gradf sgrad orth θ X₁ ξ k ω ≤
      hG ^ 2 + optMuonII gradf sgrad orth θ X₁ ξ k ω +
        optMuonIJ sgrad orth L θ X₁ ξ k ω + optMuonIK gradf sgrad orth θ X₁ ξ k ω := by
  induction k with
  | zero =>
    have h0 : ‖optMuonIS gradf sgrad orth θ X₁ ξ 0 ω‖ ≤ hG := by
      simpa only [optMuonIS_apply, optMuonIM_zero, optMuonIX_zero, zero_sub, norm_neg] using
        hgrad_bdd X₁
    have hP0 : optMuonIP gradf sgrad orth θ X₁ ξ 0 ω ≤ hG ^ 2 := by
      simpa [optMuonIP_apply] using pow_le_pow_left₀ (norm_nonneg _) h0 2
    simpa [optMuonII_apply, optMuonIJ_apply, optMuonIK_apply] using hP0
  | succ j ih =>
    have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
    have hstep := optMuonIP_step_le (θ := θ) (X₁ := X₁) (ξ := ξ) hsmooth hlip horth ω hj1
    have h0 : 0 ≤ (1 / 3 : ℝ) * optMuonIAlpha sgrad orth θ X₁ ξ (j + 1) ω *
        optMuonIP gradf sgrad orth θ X₁ ξ j ω := by
      rw [optMuonIP_apply]
      exact mul_nonneg (mul_nonneg (by norm_num) (optMuonIAlpha_pos sgrad orth θ X₁ ξ (j + 1) ω).le)
        (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    have hIcc : Icc 1 (j + 1) = insert (j + 1) (Icc 1 j) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : j + 1 ∉ Icc 1 j := by simp
    have hB := optMuonI_B_div_sqrt_alpha_eq gradf sgrad orth L θ X₁ ξ (j + 1) ω
    have hII : optMuonII gradf sgrad orth θ X₁ ξ (j + 1) ω =
        optMuonII gradf sgrad orth θ X₁ ξ j ω +
          optMuonIITerm gradf sgrad orth θ X₁ ξ (j + 1) ω := by
      rw [optMuonII_apply, hIcc, Finset.sum_insert hnot, optMuonII_apply]; ring
    have hJJ : optMuonIJ sgrad orth L θ X₁ ξ (j + 1) ω =
        optMuonIJ sgrad orth L θ X₁ ξ j ω + optMuonIJTerm sgrad orth L θ X₁ ξ (j + 1) ω := by
      rw [optMuonIJ_apply, hIcc, Finset.sum_insert hnot, optMuonIJ_apply]; ring
    have hKK : optMuonIK gradf sgrad orth θ X₁ ξ (j + 1) ω =
        optMuonIK gradf sgrad orth θ X₁ ξ j ω +
          optMuonIKTerm gradf sgrad orth θ X₁ ξ (j + 1) ω := by
      rw [optMuonIK_apply, hIcc, Finset.sum_insert hnot, optMuonIK_apply]; ring
    simp only [Nat.add_sub_cancel] at hstep ih; linarith

private lemma optMuonIR_sbp {m n : ℕ} {Ξ Ω : Type*}
    (gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (N : ℕ) (ω : Ω) :
    ∑ t ∈ Icc 1 N, optMuonIRTerm sgrad orth θ X₁ ξ t ω *
        optMuonIK gradf sgrad orth θ X₁ ξ (t - 1) ω =
      optMuonIR sgrad orth θ X₁ ξ N ω * optMuonIK gradf sgrad orth θ X₁ ξ N ω -
        ∑ t ∈ Icc 1 N, optMuonIR sgrad orth θ X₁ ξ t ω *
          optMuonIKTerm gradf sgrad orth θ X₁ ξ t ω := by
  induction N with
  | zero => simp [optMuonIR_apply, optMuonIK_apply]
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 1 k := by simp
    have hR : optMuonIR sgrad orth θ X₁ ξ (k + 1) ω =
        optMuonIR sgrad orth θ X₁ ξ k ω + optMuonIRTerm sgrad orth θ X₁ ξ (k + 1) ω := by
      rw [optMuonIR_apply, hIcc, Finset.sum_insert hnot, optMuonIR_apply]; ring
    have hK : optMuonIK gradf sgrad orth θ X₁ ξ (k + 1) ω =
        optMuonIK gradf sgrad orth θ X₁ ξ k ω +
          optMuonIKTerm gradf sgrad orth θ X₁ ξ (k + 1) ω := by
      rw [optMuonIK_apply, hIcc, Finset.sum_insert hnot, optMuonIK_apply]; ring
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, ih, Nat.add_sub_cancel, hR, hK]; ring

/-- Expectation bound on the shifted weighted tracking sum
$\mathbb{E}[\sum_{t=1}^N \alpha_{t-1} \|S_{t-1}\|_F^2] \le 2 C_c \ln(e + N)$. -/
theorem optMuonI_sum_alpha_prev_S_prev_sq_expect_le {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ}
    [IsProbabilityMeasure 𝒟] {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ σ hG : ℝ} (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsmooth : IsIndividualSmooth L f gradf sgrad)
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (horth : IsPolarOrth orth)
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (hIID : IsIIDSampleSeq μ 𝒟 ξ) (N : ℕ) :
    Integrable (fun ω ↦ ∑ t ∈ Icc 1 N, optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2) μ ∧
      ∫ ω, ∑ t ∈ Icc 1 N, optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 ∂μ ≤
        2 * optMuonICc n L θ hG * Real.log (Real.exp 1 + (N : ℝ)) := by
  let ℱ := sampleFiltration ξ hIID.measurable
  have hgrad_meas := measurable_gradf_of_hasLipschitzGrad
    (hsmooth.hasLipschitzGrad hsgrad_meas hVar hBG)
  have hgrad_bdd := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG
  have hhG := (isBoundedStochGrad_iff.mp hBG).1.le
  have hS_bd := optMuonIS_norm_le_ae (orth := orth) θ X₁ hsgrad_meas hVar hBG hIID N
  have hαS_int : Integrable (fun ω ↦ ∑ t ∈ Icc 1 N, optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω *
      ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2) μ := by
    refine integrable_finsetSum (Icc 1 N) fun t ht ↦ ?_
    have hsm := ((stronglyMeasurable_optMuonIAlpha hsgrad_meas horth.measurable θ X₁ hIID.measurable
      (t - 1)).mono (ℱ.le _)).mul ((continuous_norm.comp_stronglyMeasurable
      ((stronglyMeasurable_optMuonIS hgrad_meas hsgrad_meas horth.measurable θ X₁ hIID.measurable
        (t - 1)).mono (ℱ.le _))).pow 2)
    refine optMuonI_integrable_of_sm_ae_bound hsm (C := ((2 * (N : ℝ) + 1) * hG) ^ 2) ?_
    filter_upwards [hS_bd (t - 1) ((Nat.sub_le t 1).trans (Finset.mem_Icc.mp ht).2)] with ω hS
    rw [abs_of_nonneg (mul_nonneg (optMuonIAlpha_pos sgrad orth θ X₁ ξ (t - 1) ω).le (sq_nonneg _))]
    exact (mul_le_mul (optMuonIAlpha_le_one sgrad orth θ X₁ ξ (t - 1) ω)
      (pow_le_pow_left₀ (norm_nonneg _) hS 2) (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨hαS_int, ?_⟩
  have hα_int := optMuonI_sum_weight_S_sq_int X₁ (θ := θ) hgrad_meas hsgrad_meas horth.measurable
    hVar hBG hIID N (fun t ↦ (Real.continuous_sqrt.comp_stronglyMeasurable
      (stronglyMeasurable_optMuonIAlpha hsgrad_meas horth.measurable θ X₁ hIID.measurable
        t)).mono (ℱ.mono (Nat.sub_le t 1)))
    (fun t ω ↦ ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr
      (optMuonIAlpha_le_one sgrad orth θ X₁ ξ t ω)⟩)
  have hpw_α : ∀ ω, ∑ t ∈ Icc 1 N, optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω *
      ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 ≤ hG ^ 2 +
        ∑ j ∈ Icc 1 N, Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω) *
          ‖optMuonIS gradf sgrad orth θ X₁ ξ j ω‖ ^ 2 := fun ω ↦ by
    cases N with
    | zero =>
      simp only [Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty, add_zero]
      exact sq_nonneg hG
    | succ k =>
      have hIcc : Icc 1 (k + 1) = insert 1 (Icc 2 (k + 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hS0 : ‖optMuonIS gradf sgrad orth θ X₁ ξ 0 ω‖ ^ 2 ≤ hG ^ 2 := by
        have h0 : ‖optMuonIS gradf sgrad orth θ X₁ ξ 0 ω‖ ≤ hG := by
          simpa only [optMuonIS_apply, optMuonIM_zero, optMuonIX_zero, zero_sub, norm_neg] using
            hgrad_bdd X₁
        exact pow_le_pow_left₀ (norm_nonneg _) h0 2
      have ht1 : optMuonIAlpha sgrad orth θ X₁ ξ (1 - 1) ω *
          ‖optMuonIS gradf sgrad orth θ X₁ ξ (1 - 1) ω‖ ^ 2 ≤ hG ^ 2 := by simpa using hS0
      have hshift : ∑ t ∈ Icc 2 (k + 1), optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω *
          ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 =
          ∑ j ∈ Icc 1 k, optMuonIAlpha sgrad orth θ X₁ ξ j ω *
            ‖optMuonIS gradf sgrad orth θ X₁ ξ j ω‖ ^ 2 :=
        Finset.sum_nbij' (fun t ↦ t - 1) (fun j ↦ j + 1)
          (fun t ht ↦ by simp only [mem_Icc] at ht ⊢; omega)
          (fun j hj ↦ by simp only [mem_Icc] at hj ⊢; omega)
          (fun t ht ↦ by simp only [mem_Icc] at ht; omega)
          (fun j _ ↦ by omega) (fun _ _ ↦ rfl)
      have hle1 : ∑ j ∈ Icc 1 k, optMuonIAlpha sgrad orth θ X₁ ξ j ω *
          ‖optMuonIS gradf sgrad orth θ X₁ ξ j ω‖ ^ 2 ≤
          ∑ j ∈ Icc 1 k, Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω) *
            ‖optMuonIS gradf sgrad orth θ X₁ ξ j ω‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        nth_rw 1 [← Real.mul_self_sqrt (optMuonIAlpha_pos sgrad orth θ X₁ ξ j ω).le]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
          (Real.sqrt_le_one.mpr (optMuonIAlpha_le_one sgrad orth θ X₁ ξ j ω))
      have hle2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc le_rfl (Nat.le_succ k) : Icc 1 k ⊆ Icc 1 (k + 1))
        (f := fun j ↦ Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω) *
          ‖optMuonIS gradf sgrad orth θ X₁ ξ j ω‖ ^ 2)
        fun _ _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
      calc ∑ t ∈ Icc 1 (k + 1), optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω *
            ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2
          = optMuonIAlpha sgrad orth θ X₁ ξ (1 - 1) ω *
              ‖optMuonIS gradf sgrad orth θ X₁ ξ (1 - 1) ω‖ ^ 2 +
            ∑ t ∈ Icc 2 (k + 1), optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω *
              ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 := by
            rw [hIcc, Finset.sum_insert (by simp : (1 : ℕ) ∉ Icc 2 (k + 1))]
        _ ≤ hG ^ 2 + ∑ j ∈ Icc 1 (k + 1), Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω) *
              ‖optMuonIS gradf sgrad orth θ X₁ ξ j ω‖ ^ 2 := by linarith
  have h0_int : Integrable (fun ω ↦ hG ^ 2 + ∑ j ∈ Icc 1 N,
      Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω) *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ j ω‖ ^ 2) μ := (integrable_const (hG ^ 2)).add hα_int
  have hint : ∫ ω, ∑ t ∈ Icc 1 N, optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 ∂μ ≤
      hG ^ 2 + ∫ ω, ∑ j ∈ Icc 1 N, Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω) *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ j ω‖ ^ 2 ∂μ := by
    have hm := integral_mono hαS_int h0_int hpw_α
    rwa [integral_add (integrable_const (hG ^ 2)) hα_int, integral_const, smul_eq_mul,
      probReal_univ, one_mul] at hm
  have hCc_exp := (optMuonI_sum_gamma_S_sq_expect_le (θ := θ) (X₁ := X₁)
    hsmooth hVar hBG horth hsgrad_meas hIID N).2
  have hlogN : 1 ≤ Real.log (Real.exp 1 + (N : ℝ)) :=
    optMuonI_one_le_log_exp_add_of_nonneg (Nat.cast_nonneg N)
  have hG_le_Cc : hG ^ 2 ≤ optMuonICc n L θ hG := by
    have := optMuonICb_ge_64 n L θ hG; rw [optMuonICc_apply]; linarith [sq_nonneg hG]
  have hG_log : hG ^ 2 ≤ optMuonICc n L θ hG * Real.log (Real.exp 1 + (N : ℝ)) :=
    hG_le_Cc.trans (le_mul_of_one_le_right (optMuonICc_nonneg n L θ hG) hlogN)
  linarith

/-- Integrability and expectation bound for $\sum_{t=1}^N R_t P_{t-1}$ via summation by
parts. -/
theorem optMuonI_sum_R_mul_P_expect_le {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ}
    [IsProbabilityMeasure 𝒟] {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ σ hG : ℝ} (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsmooth : IsIndividualSmooth L f gradf sgrad)
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (horth : IsPolarOrth orth)
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (hIID : IsIIDSampleSeq μ 𝒟 ξ) (N : ℕ) :
    Integrable (fun ω ↦ ∑ t ∈ Icc 1 N, optMuonIRTerm sgrad orth θ X₁ ξ t ω *
        optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω) μ ∧
      ∫ ω, ∑ t ∈ Icc 1 N, optMuonIRTerm sgrad orth θ X₁ ξ t ω *
          optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω ∂μ ≤
        optMuonICR n L θ hG * (hG ^ 2 + optMuonICI hG + optMuonICJ n L θ hG) *
            Real.log (Real.exp 1 + (N : ℝ)) ^ 2 +
          optMuonICR n L θ hG * Real.log (Real.exp 1 + (N : ℝ)) *
            Real.sqrt (∫ ω, optMuonIK gradf sgrad orth θ X₁ ξ N ω ^ 2 ∂μ) := by
  let ℱ := sampleFiltration ξ hIID.measurable
  have hlip := hsmooth.hasLipschitzGrad hsgrad_meas hVar hBG
  have hgrad_meas := measurable_gradf_of_hasLipschitzGrad hlip
  have hgrad_bdd := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG
  have hhG := (isBoundedStochGrad_iff.mp hBG).1.le
  have hS_bd := optMuonIS_norm_le_ae (orth := orth) θ X₁ hsgrad_meas hVar hBG hIID N
  have hCR0 := optMuonICR_nonneg n L θ hG
  have hlogN : 1 ≤ Real.log (Real.exp 1 + (N : ℝ)) :=
    optMuonI_one_le_log_exp_add_of_nonneg (Nat.cast_nonneg N)
  have hRR_bd : ∀ k ≤ N, ∀ᵐ ω ∂μ, optMuonIR sgrad orth θ X₁ ξ k ω ≤
      optMuonICR n L θ hG * Real.log (Real.exp 1 + (N : ℝ)) := by
    intro k hkN
    filter_upwards [optMuonI_ae_forall_Icc_norm_G orth θ X₁ hBG hIID N] with ω hG_all
    have hsub : optMuonIR sgrad orth θ X₁ ξ k ω ≤ optMuonIR sgrad orth θ X₁ ξ N ω := by
      rw [optMuonIR_apply, optMuonIR_apply]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hkN) fun _ _ _ ↦ by
        rw [optMuonIRTerm_apply]; exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
    refine hsub.trans ?_
    rw [optMuonIR_apply]
    simp only [optMuonIRTerm_apply]
    exact optMuonI_sum_R_le_pathwise hsmooth horth fun i hi ↦ (hG_all i hi).1
  have hRR_sm : ∀ k ≤ N, StronglyMeasurable[ℱ (k - 1)] (optMuonIR sgrad orth θ X₁ ξ k) := by
    intro k _; rw [optMuonIR_def]
    exact Finset.stronglyMeasurable_fun_sum (Icc 1 k) fun i hi ↦
      (stronglyMeasurable_optMuonIRTerm hsgrad_meas horth.measurable θ X₁ hIID.measurable
        i).mono (ℱ.mono (by have := (Finset.mem_Icc.mp hi).2; omega))
  have hRP_int : Integrable (fun ω ↦ ∑ t ∈ Icc 1 N, optMuonIRTerm sgrad orth θ X₁ ξ t ω *
      optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω) μ := by
    refine integrable_finsetSum (Icc 1 N) fun t ht ↦ ?_
    have hsmR := (stronglyMeasurable_optMuonIRTerm hsgrad_meas horth.measurable θ X₁
      hIID.measurable t).mono (ℱ.le (t - 1))
    have hsmP : StronglyMeasurable (optMuonIP gradf sgrad orth θ X₁ ξ (t - 1)) := by
      rw [optMuonIP_def]
      exact ((continuous_norm.comp_stronglyMeasurable ((stronglyMeasurable_optMuonIS hgrad_meas
        hsgrad_meas horth.measurable θ X₁ hIID.measurable (t - 1)).mono (ℱ.le _))).pow 2).div
        (Real.continuous_sqrt.comp_stronglyMeasurable ((stronglyMeasurable_optMuonIAlpha
          hsgrad_meas horth.measurable θ X₁ hIID.measurable (t - 1)).mono (ℱ.le _)))
    refine optMuonI_integrable_of_sm_ae_bound (hsmR.mul hsmP) (C :=
      (optMuonICR n L θ hG * Real.log (Real.exp 1 + (N : ℝ))) *
      (((2 * (N : ℝ) + 1) * hG) ^ 2 * (1 + (N : ℝ)) ^ (1 / 3 : ℝ))) ?_
    filter_upwards [hRR_bd N le_rfl,
      hS_bd (t - 1) ((Nat.sub_le t 1).trans (Finset.mem_Icc.mp ht).2)] with ω hR hS
    have hR_le : optMuonIRTerm sgrad orth θ X₁ ξ t ω ≤
        optMuonICR n L θ hG * Real.log (Real.exp 1 + (N : ℝ)) := by
      rw [optMuonIR_apply] at hR
      exact (Finset.single_le_sum (f := fun i ↦ optMuonIRTerm sgrad orth θ X₁ ξ i ω)
        (fun _ _ ↦ by
          rw [optMuonIRTerm_apply]; exact div_nonneg (by positivity) (Real.sqrt_nonneg _))
        ht).trans hR
    have hinv : (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω))⁻¹ ≤
        (1 + (N : ℝ)) ^ (1 / 3 : ℝ) :=
      (inv_sqrt_optMuonIAlpha_le sgrad orth θ X₁ ξ (t - 1) ω).trans
        (Real.rpow_le_rpow (by positivity) (by
          have : ((t - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (Nat.sub_le t 1).trans (Finset.mem_Icc.mp ht).2
          linarith) (by norm_num))
    have hP_le : optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω ≤
        ((2 * (N : ℝ) + 1) * hG) ^ 2 * (1 + (N : ℝ)) ^ (1 / 3 : ℝ) := by
      rw [optMuonIP_apply, div_eq_mul_inv]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hS 2) hinv
        (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity)
    have hRnn : 0 ≤ optMuonIRTerm sgrad orth θ X₁ ξ t ω := by
      rw [optMuonIRTerm_apply]; exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
    have hPnn : 0 ≤ optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω := by
      rw [optMuonIP_apply]; exact div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
    rw [abs_of_nonneg (mul_nonneg hRnn hPnn)]
    exact mul_le_mul hR_le hP_le hPnn (mul_nonneg hCR0 (by linarith))
  refine ⟨hRP_int, ?_⟩
  rcases optMuonI_II_expect_props X₁ (θ := θ) hsmooth hVar hBG horth hsgrad_meas hIID N with
    ⟨hII_int, -, hII_exp, -⟩
  rcases optMuonI_IJ_expect_props X₁ (θ := θ) hsmooth hBG horth hsgrad_meas hIID N with
    ⟨-, hJJ_int, -, hJJ_exp, -⟩
  rcases optMuonIK_expect_zero X₁ (θ := θ) hgrad_meas hsgrad_meas horth.measurable hVar hBG hIID N
    with ⟨hKK_int, -⟩
  have hKK2_int :=
    (optMuonI_KK_sq_expect_eq_sum θ X₁ hgrad_meas hsgrad_meas hVar hBG horth hIID N).1
  obtain ⟨CK, hCK0, hCK_bdd⟩ := optMuonIK_bdd_ae (orth := orth) (θ := θ) (ξ := ξ) X₁ hsgrad_meas
    hVar hBG hIID N
  have hK_sm : StronglyMeasurable (optMuonIK gradf sgrad orth θ X₁ ξ N) := by
    rw [optMuonIK_def]
    exact Finset.stronglyMeasurable_fun_sum (Icc 1 N) fun t _ ↦
      (stronglyMeasurable_optMuonIKTerm hgrad_meas hsgrad_meas horth.measurable θ X₁
        hIID.measurable t).mono (ℱ.le t)
  have hRK_int : Integrable (fun ω ↦ optMuonIR sgrad orth θ X₁ ξ N ω *
      optMuonIK gradf sgrad orth θ X₁ ξ N ω) μ := by
    refine optMuonI_integrable_of_sm_ae_bound (((hRR_sm N le_rfl).mono (ℱ.le _)).mul hK_sm)
      (C := (optMuonICR n L θ hG * Real.log (Real.exp 1 + (N : ℝ))) * CK) ?_
    filter_upwards [hRR_bd N le_rfl, hCK_bdd] with ω hR hK
    have hRnn : 0 ≤ optMuonIR sgrad orth θ X₁ ξ N ω := by
      rw [optMuonIR_apply]
      exact Finset.sum_nonneg fun _ _ ↦ by
        rw [optMuonIRTerm_apply]; exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
    rw [abs_mul, abs_of_nonneg hRnn]
    exact mul_le_mul hR (hK N le_rfl) (abs_nonneg _) (by positivity)
  have hRtermK_int : ∀ t ∈ Icc 1 N, Integrable (fun ω ↦
      optMuonIR sgrad orth θ X₁ ξ t ω * optMuonIKTerm gradf sgrad orth θ X₁ ξ t ω) μ := by
    intro t ht; have htN := (Finset.mem_Icc.mp ht).2
    refine optMuonI_integrable_of_sm_ae_bound (((hRR_sm t htN).mono (ℱ.le _)).mul
      ((stronglyMeasurable_optMuonIKTerm hgrad_meas hsgrad_meas horth.measurable θ X₁
        hIID.measurable t).mono (ℱ.le t))) (C := (optMuonICR n L θ hG *
        Real.log (Real.exp 1 + (N : ℝ))) * (2 * (1 + (t : ℝ)) ^ (1 / 3 : ℝ) *
        ((2 * (t : ℝ) + 1) * hG * (4 * hG)))) ?_
    filter_upwards [hRR_bd t htN, optMuonIKTerm_abs_le_ae (orth := orth) (θ := θ) (ξ := ξ) X₁
      hsgrad_meas hVar hBG hIID (Finset.mem_Icc.mp ht).1] with ω hR hK
    have hRnn : 0 ≤ optMuonIR sgrad orth θ X₁ ξ t ω := by
      rw [optMuonIR_apply]
      exact Finset.sum_nonneg fun _ _ ↦ by
        rw [optMuonIRTerm_apply]; exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
    rw [abs_mul, abs_of_nonneg hRnn]; exact mul_le_mul hR hK (abs_nonneg _) (by positivity)
  have hRtermK_zero : ∀ t ∈ Icc 1 N, ∫ ω,
      optMuonIR sgrad orth θ X₁ ξ t ω * optMuonIKTerm gradf sgrad orth θ X₁ ξ t ω ∂μ = 0 := by
    intro t ht; have ht1 := (Finset.mem_Icc.mp ht).1; have htN := (Finset.mem_Icc.mp ht).2
    have hW_bd : ∀ᵐ ω ∂μ, |optMuonIR sgrad orth θ X₁ ξ t ω| ≤
        optMuonICR n L θ hG * Real.log (Real.exp 1 + (N : ℝ)) := by
      filter_upwards [hRR_bd t htN] with ω hR
      have hRnn : 0 ≤ optMuonIR sgrad orth θ X₁ ξ t ω := by
        rw [optMuonIR_apply]
        exact Finset.sum_nonneg fun _ _ ↦ by
          rw [optMuonIRTerm_apply]; exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
      rwa [abs_of_nonneg hRnn]
    simpa only [optMuonIKTerm_apply] using integral_mul_optMuonIK_eq_zero hgrad_meas hsgrad_meas
      horth.measurable hVar hBG hIID ht1 (W := optMuonIR sgrad orth θ X₁ ξ t)
      (BW := optMuonICR n L θ hG * Real.log (Real.exp 1 + (N : ℝ))) (hRR_sm t htN) hW_bd
  have hS01_int : Integrable (fun ω ↦ hG ^ 2 + optMuonII gradf sgrad orth θ X₁ ξ N ω) μ :=
    (integrable_const (hG ^ 2)).add hII_int
  have hS012_int : Integrable (fun ω ↦ hG ^ 2 + optMuonII gradf sgrad orth θ X₁ ξ N ω +
      optMuonIJ sgrad orth L θ X₁ ξ N ω) μ := hS01_int.add hJJ_int
  have hL_int : Integrable (fun ω ↦ (optMuonICR n L θ hG * Real.log (Real.exp 1 + (N : ℝ))) *
      (hG ^ 2 + optMuonII gradf sgrad orth θ X₁ ξ N ω + optMuonIJ sgrad orth L θ X₁ ξ N ω)) μ :=
    hS012_int.const_mul _
  have hDiff_int : Integrable (fun ω ↦ optMuonIR sgrad orth θ X₁ ξ N ω *
      optMuonIK gradf sgrad orth θ X₁ ξ N ω - ∑ t ∈ Icc 1 N,
        optMuonIR sgrad orth θ X₁ ξ t ω * optMuonIKTerm gradf sgrad orth θ X₁ ξ t ω) μ :=
    hRK_int.sub (integrable_finsetSum (Icc 1 N) hRtermK_int)
  have hRHS_int : Integrable (fun ω ↦ (optMuonICR n L θ hG * Real.log (Real.exp 1 + (N : ℝ))) *
      (hG ^ 2 + optMuonII gradf sgrad orth θ X₁ ξ N ω + optMuonIJ sgrad orth L θ X₁ ξ N ω) +
      (optMuonIR sgrad orth θ X₁ ξ N ω * optMuonIK gradf sgrad orth θ X₁ ξ N ω -
        ∑ t ∈ Icc 1 N, optMuonIR sgrad orth θ X₁ ξ t ω *
          optMuonIKTerm gradf sgrad orth θ X₁ ξ t ω)) μ := hL_int.add hDiff_int
  have hae_RP : (fun ω ↦ ∑ t ∈ Icc 1 N, optMuonIRTerm sgrad orth θ X₁ ξ t ω *
      optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω) ≤ᵐ[μ] fun ω ↦
      (optMuonICR n L θ hG * Real.log (Real.exp 1 + (N : ℝ))) *
        (hG ^ 2 + optMuonII gradf sgrad orth θ X₁ ξ N ω + optMuonIJ sgrad orth L θ X₁ ξ N ω) +
      (optMuonIR sgrad orth θ X₁ ξ N ω * optMuonIK gradf sgrad orth θ X₁ ξ N ω -
        ∑ t ∈ Icc 1 N, optMuonIR sgrad orth θ X₁ ξ t ω *
          optMuonIKTerm gradf sgrad orth θ X₁ ξ t ω) := by
    filter_upwards [hRR_bd N le_rfl] with ω hR
    have hsum1 : ∑ t ∈ Icc 1 N, optMuonIRTerm sgrad orth θ X₁ ξ t ω *
        optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω ≤
        ∑ t ∈ Icc 1 N, optMuonIRTerm sgrad orth θ X₁ ξ t ω *
          ((hG ^ 2 + optMuonII gradf sgrad orth θ X₁ ξ N ω + optMuonIJ sgrad orth L θ X₁ ξ N ω) +
            optMuonIK gradf sgrad orth θ X₁ ξ (t - 1) ω) := by
      refine Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left ?_ (by
        rw [optMuonIRTerm_apply]; exact div_nonneg (by positivity) (Real.sqrt_nonneg _))
      have htN : t - 1 ≤ N := (Nat.sub_le t 1).trans (Finset.mem_Icc.mp ht).2
      have hII_m : optMuonII gradf sgrad orth θ X₁ ξ (t - 1) ω ≤
          optMuonII gradf sgrad orth θ X₁ ξ N ω := by
        rw [optMuonII_apply, optMuonII_apply]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right htN) fun _ _ _ ↦ by
          rw [optMuonIITerm_apply]; exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
      have hJJ_m : optMuonIJ sgrad orth L θ X₁ ξ (t - 1) ω ≤
          optMuonIJ sgrad orth L θ X₁ ξ N ω := by
        rw [optMuonIJ_apply, optMuonIJ_apply]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right htN) fun _ _ _ ↦ by
          rw [optMuonIJTerm_apply]; exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
      linarith [optMuonIP_le_terms hsmooth hlip horth hgrad_bdd (t - 1) ω (L := L) (θ := θ)
        (X₁ := X₁) (ξ := ξ) (sgrad := sgrad)]
    have hsplit : ∑ t ∈ Icc 1 N, optMuonIRTerm sgrad orth θ X₁ ξ t ω *
        ((hG ^ 2 + optMuonII gradf sgrad orth θ X₁ ξ N ω + optMuonIJ sgrad orth L θ X₁ ξ N ω) +
          optMuonIK gradf sgrad orth θ X₁ ξ (t - 1) ω) =
        optMuonIR sgrad orth θ X₁ ξ N ω *
          (hG ^ 2 + optMuonII gradf sgrad orth θ X₁ ξ N ω + optMuonIJ sgrad orth L θ X₁ ξ N ω) +
        ∑ t ∈ Icc 1 N, optMuonIRTerm sgrad orth θ X₁ ξ t ω *
          optMuonIK gradf sgrad orth θ X₁ ξ (t - 1) ω := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← optMuonIR_apply]
    have hnn_sum : 0 ≤ hG ^ 2 + optMuonII gradf sgrad orth θ X₁ ξ N ω +
        optMuonIJ sgrad orth L θ X₁ ξ N ω := by
      have h1 : 0 ≤ optMuonII gradf sgrad orth θ X₁ ξ N ω := by
        rw [optMuonII_apply]
        exact Finset.sum_nonneg fun _ _ ↦ by
          rw [optMuonIITerm_apply]; exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
      have h2 : 0 ≤ optMuonIJ sgrad orth L θ X₁ ξ N ω := by
        rw [optMuonIJ_apply]
        exact Finset.sum_nonneg fun _ _ ↦ by
          rw [optMuonIJTerm_apply]; exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
      linarith [sq_nonneg hG]
    rw [hsplit, optMuonIR_sbp] at hsum1
    exact hsum1.trans (add_le_add (mul_le_mul_of_nonneg_right hR hnn_sum) le_rfl)
  have hRP_le_int := integral_mono_ae hRP_int hRHS_int hae_RP
  rw [integral_add hL_int hDiff_int, integral_const_mul, integral_add hS01_int hJJ_int,
    integral_add (integrable_const (hG ^ 2)) hII_int, integral_const, smul_eq_mul,
    probReal_univ, one_mul, integral_sub hRK_int (integrable_finsetSum (Icc 1 N) hRtermK_int),
    integral_finsetSum (Icc 1 N) hRtermK_int, Finset.sum_eq_zero hRtermK_zero, sub_zero]
    at hRP_le_int
  have hRK_le : ∫ ω, optMuonIR sgrad orth θ X₁ ξ N ω * optMuonIK gradf sgrad orth θ X₁ ξ N ω ∂μ ≤
      optMuonICR n L θ hG * Real.log (Real.exp 1 + (N : ℝ)) *
        Real.sqrt (∫ ω, optMuonIK gradf sgrad orth θ X₁ ξ N ω ^ 2 ∂μ) := by
    have hae_abs : (fun ω ↦ optMuonIR sgrad orth θ X₁ ξ N ω *
        optMuonIK gradf sgrad orth θ X₁ ξ N ω) ≤ᵐ[μ] fun ω ↦
        (optMuonICR n L θ hG * Real.log (Real.exp 1 + (N : ℝ))) *
          |optMuonIK gradf sgrad orth θ X₁ ξ N ω| := by
      filter_upwards [hRR_bd N le_rfl] with ω hR
      have hRnn : 0 ≤ optMuonIR sgrad orth θ X₁ ξ N ω := by
        rw [optMuonIR_apply]
        exact Finset.sum_nonneg fun _ _ ↦ by
          rw [optMuonIRTerm_apply]; exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hRnn).trans
        (mul_le_mul_of_nonneg_right hR (abs_nonneg _))
    have h1 := (integral_mono_ae hRK_int (hKK_int.abs.const_mul _) hae_abs).trans_eq
      (integral_const_mul _ _)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (optMuonI_integral_abs_le_sqrt_integral_sq hKK_int hKK2_int) (by positivity))
  have hII_bd : ∫ ω, optMuonII gradf sgrad orth θ X₁ ξ N ω ∂μ ≤
      optMuonICI hG * Real.log (Real.exp 1 + (N : ℝ)) := by
    have hlog1 : 0 ≤ Real.log (Real.exp 1 + hG ^ 2) :=
      (optMuonI_one_le_log_exp_add_of_nonneg (sq_nonneg hG)).trans' zero_le_one
    rw [optMuonICI_apply]
    exact hII_exp.trans (by
      nlinarith [mul_nonneg hlog1 (by linarith : 0 ≤ Real.log (Real.exp 1 + N))])
  have hJJ_bd : ∫ ω, optMuonIJ sgrad orth L θ X₁ ξ N ω ∂μ ≤
      optMuonICJ n L θ hG * Real.log (Real.exp 1 + (N : ℝ)) := by
    have hκ := optMuonIKappa_ge_24 n L θ hG
    have hlogκ : 0 ≤ Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2)) :=
      (optMuonI_one_le_log_exp_add_of_nonneg (mul_nonneg (by linarith) (by positivity))).trans'
        zero_le_one
    have hδ0 : 0 ≤ (n : ℝ) * L ^ 2 * θ ^ 2 := by positivity
    rw [optMuonICJ_apply]
    exact hJJ_exp.trans (by
      nlinarith [mul_nonneg hlogκ (by linarith : 0 ≤ Real.log (Real.exp 1 + N))])
  have hG_bd : hG ^ 2 ≤ hG ^ 2 * Real.log (Real.exp 1 + (N : ℝ)) := by nlinarith [sq_nonneg hG]
  have hsum_ij : hG ^ 2 + ∫ ω, optMuonII gradf sgrad orth θ X₁ ξ N ω ∂μ +
      ∫ ω, optMuonIJ sgrad orth L θ X₁ ξ N ω ∂μ ≤
      (hG ^ 2 + optMuonICI hG + optMuonICJ n L θ hG) * Real.log (Real.exp 1 + (N : ℝ)) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_ij
    (mul_nonneg hCR0 (by linarith : 0 ≤ Real.log (Real.exp 1 + (N : ℝ))))
  linarith

end Papers.arxiv_2606_08783

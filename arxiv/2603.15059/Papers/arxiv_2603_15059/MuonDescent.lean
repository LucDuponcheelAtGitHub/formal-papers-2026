module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideaki Iiduka, "Muon Converges under
   Heavy-Tailed Noise: Nonconvex Hölder-Smooth Empirical Risk Minimization", arXiv:2603.15059
   (v2), https://arxiv.org/abs/2603.15059. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15059.MuonTrajectory

/-!
# Conditional and Unrolled Descent Bounds for Muon with Momentum (`arXiv:2603.15059v2`)

Formalizes the momentum-error recursions, search-direction bounds, and risk descent inequalities
for the Muon optimizer with momentum $\beta \in [0, 1)$ from Section 5.1
(`\label{lem:muon_descent}`, `L1054–1234`) of Hideaki Iiduka's *"Muon Converges under Heavy-Tailed
Noise: Nonconvex Hölder-Smooth Empirical Risk Minimization"* (`arXiv:2603.15059v2`) under standard
Lean axioms:

- **One-step `pastSigma ℱ t`-conditional descent bounds**: proves the conditional momentum-error
  inequalities at `t = 0` (`muon_condExp_momentum_error_zero_le`) and `t + 1`
  (`muon_condExp_momentum_error_succ_le`), the conditional search-direction inequality
  (`muon_condExp_inner_neg_O_le`, `\eqref{m_3_diff}`, `\eqref{m_t_2}`), and the one-step
  conditional risk descent inequality (`muon_condExp_erm_succ_le`, `\eqref{ineq_muon}`).
- **Unrolled total-expectation descent bounds**: proves the unrolled momentum-error bounds from
  both deterministic `M_{-1}` (`muon_integral_momentum_error_le`) and `𝔼[‖M_0 - ∇f(W_0)‖]`
  (`muon_integral_momentum_error_le_of_M0`), the unrolled search-direction bounds
  (`muon_descent_direction_integral_le`, `muon_descent_direction_integral_le_of_M0`), the
  dissipative total-expectation descent bounds (`muon_descent_integral_le`,
  `muon_descent_integral_le_of_M0`), strict `<` descent under almost-surely nonvanishing gradients
  (`muon_descent_integral_lt`, `muon_descent_integral_lt_of_M0`), and asymptotic `ε`-descent
  (`muon_eventually_descent_add_eps`).

## Main declarations

- `muon_condExp_momentum_error_zero_le`, `muon_condExp_momentum_error_succ_le`,
  `muon_condExp_inner_neg_O_le`, `muon_condExp_erm_succ_le`
- `muon_integral_momentum_error_le`, `muon_integral_momentum_error_le_of_M0`
- `muon_descent_direction_integral_le`, `muon_descent_direction_integral_le_of_M0`
- `muon_descent_integral_le`, `muon_descent_integral_le_of_M0`,
  `muon_descent_integral_lt`, `muon_descent_integral_lt_of_M0`,
  `muon_eventually_descent_add_eps`

## Source correspondence

- `\label{lem:muon_descent}` (`L1057–1234`), `\eqref{m_3_diff}`, `\eqref{m_t_2}`, and
  `\eqref{ineq_muon}` in `iiduka2026_v1.tex` (`arXiv:2603.15059v2`).

## Formalization Notes

- In `\label{lem:muon_descent}` (`L1061–1082`, `L1149–1168`, `L1208–1232`), (a) `M_0` depends on
  the initial mini-batch `ξ_0` (so it is not `pastSigma ℱ 0`-measurable) and unrolling `M_{t - 1}`
  down to `M_0` requires total expectations rather than conditioning solely on `ξ_{[t - 1]}`, and
  (b) `2 * 2 ^ ((2 - p) / p)` simplifies to `2 ^ (2 / p)` rather than `2 ^ ((3 - p) / p)`. Both
  the one-step conditional bounds and the sharp unrolled total-expectation bounds with
  `2 ^ (2 / p)` are proved below; see `README.md#formalization-notes` and
  `Papers/arxiv_2603_15059/Counterexamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15059

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.Frobenius Papers.arxiv_2603_15059

/-! ### Algebraic and measure-theoretic helpers for momentum unrolling -/

private lemma two_mul_two_rpow_sub_div {p : ℝ} (hp : p ≠ 0) :
    (2 : ℝ) * (2 : ℝ) ^ ((2 - p) / p) = (2 : ℝ) ^ (2 / p) := by
  have h1 : (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((2 - p) / p) = (2 : ℝ) ^ (2 / p) := by
    rw [← Real.rpow_add zero_lt_two]
    congr 1
    field_simp [hp]
    ring
  simpa only [Real.rpow_one] using h1

private lemma sum_Icc_succ_beta_eta (β : ℝ) (η : ℕ → ℝ) (ν : ℝ) (t : ℕ) :
    β * (∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) + β * (η t) ^ ν =
      ∑ i ∈ Finset.Icc 1 (t + 1), β ^ i * (η (t + 1 - i)) ^ ν := by
  have hbij : Finset.Icc 1 (t + 1) =
      insert 1 ((Finset.Icc 1 t).map ⟨(· + 1), add_left_injective 1⟩) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨i, ⟨hi1, hi2⟩, rfl⟩) <;> omega
  have hnotmem : 1 ∉ (Finset.Icc 1 t).map ⟨(· + 1), add_left_injective 1⟩ := by
    simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk, not_exists, not_and]
    omega
  rw [hbij, Finset.sum_insert hnotmem, Finset.sum_map, Finset.mul_sum]
  simp only [Function.Embedding.coeFn_mk, pow_one, Nat.add_sub_cancel_right,
    Nat.add_sub_add_right]
  have hsum_eq : ∑ i ∈ Finset.Icc 1 t, β * (β ^ i * (η (t - i)) ^ ν) =
      ∑ i ∈ Finset.Icc 1 t, β ^ (i + 1) * (η (t - i)) ^ ν :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← pow_succ']
  rw [hsum_eq, add_comm]

private lemma sum_range_succ_beta_batch (β : ℝ) (b : ℕ → ℕ) (q : ℝ) (t : ℕ) :
    β * (∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ q) +
        1 / (b (t + 1) : ℝ) ^ q =
      ∑ i ∈ Finset.range (t + 2), β ^ i / (b (t + 1 - i) : ℝ) ^ q := by
  conv_rhs => rw [show t + 2 = (t + 1) + 1 from rfl, Finset.sum_range_succ']
  rw [Finset.mul_sum]
  simp only [pow_zero, Nat.sub_zero, Nat.add_sub_add_right]
  have hsum_eq : ∑ i ∈ Finset.range (t + 1), β * (β ^ i / (b (t - i) : ℝ) ^ q) =
      ∑ i ∈ Finset.range (t + 1), β ^ (i + 1) / (b (t - i) : ℝ) ^ q :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← mul_div_assoc, ← pow_succ']
  rw [hsum_eq]

private lemma card_rpow_half_mul_nu {n : Type*} [Fintype n] {ν : ℝ} (h1ν : 0 < 1 + ν) :
    Real.sqrt (Fintype.card n) * (Fintype.card n : ℝ) ^ (ν / 2) =
      (Fintype.card n : ℝ) ^ ((1 + ν) / 2) := by
  rcases Nat.eq_zero_or_pos (Fintype.card n) with hzero | hpos
  · rw [hzero, Nat.cast_zero, Real.sqrt_zero, zero_mul,
      Real.zero_rpow (by linarith : (1 + ν) / 2 ≠ 0)]
  · have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr hpos
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
    congr 1; ring

private lemma integral_norm_pos_of_ae_ne_zero {m n Ω : Type*} [Fintype m] [Fintype n]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Matrix m n ℝ} (hX_int : Integrable X μ) (hX_ne : ∀ᵐ ω ∂μ, X ω ≠ 0) :
    0 < ∫ ω, ‖X ω‖ ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all μ fun _ ↦ norm_nonneg _) hX_int.norm]
  have hsupp_compl : (Function.support (fun ω ↦ ‖X ω‖))ᶜ = {ω | ¬ X ω ≠ 0} := by
    ext ω; simp
  have hnull : μ (Function.support (fun ω ↦ ‖X ω‖))ᶜ = 0 := by
    rw [hsupp_compl]
    exact ae_iff.mp hX_ne
  rw [pos_iff_ne_zero]
  intro hzero
  have huniv : μ Set.univ ≤
      μ (Function.support (fun ω ↦ ‖X ω‖)) + μ (Function.support (fun ω ↦ ‖X ω‖))ᶜ := by
    simpa only [Set.union_compl_self] using
      measure_union_le (Function.support (fun ω ↦ ‖X ω‖)) (Function.support (fun ω ↦ ‖X ω‖))ᶜ
  rw [measure_univ, hzero, hnull, add_zero] at huniv
  exact zero_lt_one.not_ge huniv

/-! ### Conditional and unrolled descent inequalities for Muon -/

section DescentProperty

variable {m n Ω Ξ : Type*} [Fintype m] [Fintype n] [DecidableEq n]
variable {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]

private lemma norm_smul_O_rpow {M O : ℕ → Ω → Matrix m n ℝ}
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    {c q : ℝ} (hc : 0 ≤ c) (t : ℕ) (ω : Ω) :
    ‖c • O t ω‖ ^ q = (Fintype.card n : ℝ) ^ (q / 2) * c ^ q := by
  rw [norm_smul, Real.norm_of_nonneg hc, muon_norm_O_eq_sqrt hO t ω, mul_comm,
    Real.mul_rpow (Real.sqrt_nonneg _) hc, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (Nat.cast_nonneg _), show (1 / 2 : ℝ) * q = q / 2 by ring]

private lemma pointwise_inner_neg_O_le {W M O : ℕ → Ω → Matrix m n ℝ}
    {N : ℕ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (t : ℕ) (ω : Ω) :
    ⟪ermGrad grad (W t ω), -O t ω⟫_ℝ ≤
      -‖ermGrad grad (W t ω)‖ +
        2 * Real.sqrt (Fintype.card n) * ‖M t ω - ermGrad grad (W t ω)‖ := by
  have hdecomp : ⟪ermGrad grad (W t ω), -O t ω⟫_ℝ =
      -⟪M t ω, O t ω⟫_ℝ + ⟪M t ω - ermGrad grad (W t ω), O t ω⟫_ℝ := by
    rw [inner_neg_right, inner_sub_left]; ring
  have hnuc_eq : ⟪M t ω, O t ω⟫_ℝ = Matrix.nuclearNorm (M t ω) :=
    frobenius_inner_eq_nuclearNorm_of_mem_metricProjSet hcard (hO t ω)
  have htri : Matrix.nuclearNorm (ermGrad grad (W t ω)) ≤
      Matrix.nuclearNorm (M t ω) + Matrix.nuclearNorm (M t ω - ermGrad grad (W t ω)) := by
    have h1 := Matrix.nuclearNorm_add_le (M t ω) (ermGrad grad (W t ω) - M t ω)
    rw [add_sub_cancel, ← Matrix.nuclearNorm_neg (ermGrad grad (W t ω) - M t ω), neg_sub] at h1
    exact h1
  have hfrob_le : ‖ermGrad grad (W t ω)‖ ≤ Matrix.nuclearNorm (ermGrad grad (W t ω)) :=
    Matrix.frobenius_norm_le_nuclearNorm _
  have hnuc_err : Matrix.nuclearNorm (M t ω - ermGrad grad (W t ω)) ≤
      Real.sqrt (Fintype.card n) * ‖M t ω - ermGrad grad (W t ω)‖ :=
    nuclearNorm_le_sqrt_card_mul_norm _
  have hM1 : -⟪M t ω, O t ω⟫_ℝ ≤
      -‖ermGrad grad (W t ω)‖ + Real.sqrt (Fintype.card n) * ‖M t ω - ermGrad grad (W t ω)‖ := by
    linarith
  have hM2 : ⟪M t ω - ermGrad grad (W t ω), O t ω⟫_ℝ ≤
      Real.sqrt (Fintype.card n) * ‖M t ω - ermGrad grad (W t ω)‖ := by
    calc ⟪M t ω - ermGrad grad (W t ω), O t ω⟫_ℝ
        ≤ ‖M t ω - ermGrad grad (W t ω)‖ * ‖O t ω‖ := real_inner_le_norm _ _
      _ = Real.sqrt (Fintype.card n) * ‖M t ω - ermGrad grad (W t ω)‖ := by
          rw [muon_norm_O_eq_sqrt hO t ω, mul_comm]
  linarith

private lemma muon_integrable_inner_neg_O {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    Integrable (fun ω ↦ ⟪ermGrad grad (W t ω), -O t ω⟫_ℝ) μ := by
  have hgrad_int := muon_integrable_ermGrad hA hP hη hO hW t
  have hsm_g : StronglyMeasurable (fun ω ↦ ermGrad grad (W t ω)) :=
    stronglyMeasurable_of_measurable_matrix
      (hA.continuous_ermGrad.measurable.comp (hP.measurable_W t))
  refine Integrable.mono' (hgrad_int.norm.const_mul (Real.sqrt (Fintype.card n)))
    (hsm_g.inner (muon_stronglyMeasurable_O hP hη hW t).neg).aestronglyMeasurable
    (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |⟪ermGrad grad (W t ω), -O t ω⟫_ℝ|
      ≤ ‖ermGrad grad (W t ω)‖ * ‖-O t ω‖ := abs_real_inner_le_norm _ _
    _ = Real.sqrt (Fintype.card n) * ‖ermGrad grad (W t ω)‖ := by
        rw [norm_neg, muon_norm_O_eq_sqrt hO t ω, mul_comm]

/-- One-step conditional momentum-error bound at `t = 0` conditioned on `pastSigma ℱ 0`:
`μ[‖M 0 - ∇f(W 0)‖ | pastSigma ℱ 0] ≤ β ‖M_{-1} - ∇f(W 0)‖ +
(1 - β) 2^((2 - p)/p) σ / b_0^((p - 1)/p)` almost everywhere. -/
theorem muon_condExp_momentum_error_zero_le {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {M_neg1 : Matrix m n ℝ} {β : ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη : ∀ t : ℕ, 0 < η t)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω) :
    μ[fun ω' ↦ ‖M 0 ω' - ermGrad grad (W 0 ω')‖ | pastSigma ℱ 0] ≤ᵐ[μ]
      fun ω ↦ β * ‖M_neg1 - ermGrad grad (W 0 ω)‖ +
        (1 - β) * (2 : ℝ) ^ ((2 - p) / p) * σ / (b 0 : ℝ) ^ ((p - 1) / p) := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have _ : IsFiniteMeasure (μ.trim (pastSigma_le ℱ 0)) := isFiniteMeasure_trim (pastSigma_le ℱ 0)
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁.le
  have hpt : ∀ ω : Ω, ‖M 0 ω - ermGrad grad (W 0 ω)‖ ≤
      β * ‖M_neg1 - ermGrad grad (W 0 ω)‖ +
        (1 - β) * ‖miniBatchGrad (b 0) g (ξ 0 ω) (W 0 ω) - ermGrad grad (W 0 ω)‖ := fun ω ↦ by
    have hsplit : M 0 ω - ermGrad grad (W 0 ω) =
        β • (M_neg1 - ermGrad grad (W 0 ω)) +
          (1 - β) • (miniBatchGrad (b 0) g (ξ 0 ω) (W 0 ω) - ermGrad grad (W 0 ω)) := by
      have hm0 := hM 0 ω; simp only [↓reduceIte] at hm0
      rw [hm0, smul_sub, smul_sub]
      have h1 : ermGrad grad (W 0 ω) =
          β • ermGrad grad (W 0 ω) + (1 - β) • ermGrad grad (W 0 ω) := by
        rw [← add_smul, add_sub_cancel, one_smul]
      nth_rw 1 [h1]
      abel
    calc ‖M 0 ω - ermGrad grad (W 0 ω)‖
        = ‖β • (M_neg1 - ermGrad grad (W 0 ω)) +
            (1 - β) • (miniBatchGrad (b 0) g (ξ 0 ω) (W 0 ω) - ermGrad grad (W 0 ω))‖ := by
            rw [hsplit]
      _ ≤ ‖β • (M_neg1 - ermGrad grad (W 0 ω))‖ +
            ‖(1 - β) • (miniBatchGrad (b 0) g (ξ 0 ω) (W 0 ω) - ermGrad grad (W 0 ω))‖ :=
            norm_add_le _ _
      _ = β * ‖M_neg1 - ermGrad grad (W 0 ω)‖ +
            (1 - β) * ‖miniBatchGrad (b 0) g (ξ 0 ω) (W 0 ω) - ermGrad grad (W 0 ω)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ₀, Real.norm_of_nonneg h1β]
  have hint_lhs : Integrable (fun ω ↦ ‖M 0 ω - ermGrad grad (W 0 ω)‖) μ :=
    ((muon_integrable_M hA hP hη hM hO hW 0).sub (muon_integrable_ermGrad hA hP hη hO hW 0)).norm
  have hint_term1 : Integrable (fun ω ↦ β * ‖M_neg1 - ermGrad grad (W 0 ω)‖) μ :=
    ((integrable_const M_neg1).sub (muon_integrable_ermGrad hA hP hη hO hW 0)).norm.const_mul β
  have hint_noise : Integrable
      (fun ω ↦ ‖miniBatchGrad (b 0) g (ξ 0 ω) (W 0 ω) - ermGrad grad (W 0 ω)‖) μ :=
    (hP.integrable_miniBatchGrad_sub 0).norm
  have hsm_term1 : StronglyMeasurable[pastSigma ℱ 0]
      (fun ω ↦ β * ‖M_neg1 - ermGrad grad (W 0 ω)‖) := by
    have hgrad_m : Measurable[pastSigma ℱ 0] (fun ω ↦ ermGrad grad (W 0 ω)) :=
      hA.continuous_ermGrad.measurable.comp (hP.measurable_W_past 0)
    have hsub_sm : StronglyMeasurable[pastSigma ℱ 0] (fun ω ↦ M_neg1 - ermGrad grad (W 0 ω)) :=
      stronglyMeasurable_const.sub (stronglyMeasurable_of_measurable_matrix hgrad_m)
    exact hsub_sm.norm.const_mul β
  have hmono := condExp_mono (m := pastSigma ℱ 0) hint_lhs
    (hint_term1.add (hint_noise.smul (1 - β)))
    (ae_of_all μ fun ω ↦ by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hpt ω)
  have hadd := condExp_add hint_term1 (hint_noise.smul (1 - β)) (pastSigma ℱ 0)
  have hpull1 := condExp_of_stronglyMeasurable (pastSigma_le ℱ 0) hsm_term1 hint_term1
  have hcmul := condExp_smul (μ := μ) (1 - β)
    (fun ω ↦ ‖miniBatchGrad (b 0) g (ξ 0 ω) (W 0 ω) - ermGrad grad (W 0 ω)‖) (pastSigma ℱ 0)
  filter_upwards [hmono, hadd, hcmul, miniBatchGrad_condNorm_le hP 0] with ω h1 h2 h3 h4
  rw [h2, Pi.add_apply, hpull1, h3, Pi.smul_apply, smul_eq_mul] at h1
  have hmul := mul_le_mul_of_nonneg_left h4 h1β
  have hrw : (1 - β) * ((2 : ℝ) ^ ((2 - p) / p) * σ / (b 0 : ℝ) ^ ((p - 1) / p)) =
      (1 - β) * (2 : ℝ) ^ ((2 - p) / p) * σ / (b 0 : ℝ) ^ ((p - 1) / p) := by ring
  linarith

/-- One-step conditional momentum-error recursion at step `t + 1` conditioned on
`pastSigma ℱ (t + 1)`:
`μ[‖M (t + 1) - ∇f(W (t + 1))‖ | pastSigma ℱ (t + 1)] ≤ β ‖M t - ∇f(W t)‖ +
β L n^(ν / 2) η_t^ν + (1 - β) 2^((2 - p)/p) σ / b_{t + 1}^((p - 1)/p)` almost everywhere. -/
theorem muon_condExp_momentum_error_succ_le {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {M_neg1 : Matrix m n ℝ} {β : ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη : ∀ t : ℕ, 0 < η t)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    μ[fun ω' ↦ ‖M (t + 1) ω' - ermGrad grad (W (t + 1) ω')‖ | pastSigma ℱ (t + 1)] ≤ᵐ[μ]
      fun ω ↦ β * ‖M t ω - ermGrad grad (W t ω)‖ +
        β * avgHolderConst L * (Fintype.card n : ℝ) ^ (ν / 2) * (η t) ^ ν +
        (1 - β) * (2 : ℝ) ^ ((2 - p) / p) * σ / (b (t + 1) : ℝ) ^ ((p - 1) / p) := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have _ : IsFiniteMeasure (μ.trim (pastSigma_le ℱ (t + 1))) :=
    isFiniteMeasure_trim (pastSigma_le ℱ (t + 1))
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁.le
  let detPart : Ω → ℝ := fun ω ↦
    β * ‖M t ω - ermGrad grad (W t ω)‖ +
      β * avgHolderConst L * (Fintype.card n : ℝ) ^ (ν / 2) * (η t) ^ ν
  have hpt : ∀ ω : Ω, ‖M (t + 1) ω - ermGrad grad (W (t + 1) ω)‖ ≤
      detPart ω + (1 - β) *
        ‖miniBatchGrad (b (t + 1)) g (ξ (t + 1) ω) (W (t + 1) ω) -
          ermGrad grad (W (t + 1) ω)‖ := fun ω ↦ by
    have hsplit : M (t + 1) ω - ermGrad grad (W (t + 1) ω) =
        β • (M t ω - ermGrad grad (W (t + 1) ω)) +
          (1 - β) • (miniBatchGrad (b (t + 1)) g (ξ (t + 1) ω) (W (t + 1) ω) -
            ermGrad grad (W (t + 1) ω)) := by
      have hmt := hM (t + 1) ω
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at hmt
      rw [hmt, smul_sub, smul_sub]
      have h1 : ermGrad grad (W (t + 1) ω) =
          β • ermGrad grad (W (t + 1) ω) + (1 - β) • ermGrad grad (W (t + 1) ω) := by
        rw [← add_smul, add_sub_cancel, one_smul]
      nth_rw 1 [h1]
      abel
    have hhold : ‖ermGrad grad (W t ω) - ermGrad grad (W (t + 1) ω)‖ ≤
        avgHolderConst L * ((Fintype.card n : ℝ) ^ (ν / 2) * (η t) ^ ν) := by
      have h1 := (erm_hasHolderGradOn hA).norm_sub_le
        (Set.mem_univ (W (t + 1) ω)) (Set.mem_univ (W t ω))
      have hdiff : W t ω - W (t + 1) ω = η t • O t ω := by rw [hW t ω, sub_sub_cancel]
      rwa [hdiff, norm_smul_O_rpow hO (hη t).le t ω] at h1
    have hlag : ‖M t ω - ermGrad grad (W (t + 1) ω)‖ ≤
        ‖M t ω - ermGrad grad (W t ω)‖ +
          avgHolderConst L * ((Fintype.card n : ℝ) ^ (ν / 2) * (η t) ^ ν) := by
      calc ‖M t ω - ermGrad grad (W (t + 1) ω)‖
          = ‖(M t ω - ermGrad grad (W t ω)) +
              (ermGrad grad (W t ω) - ermGrad grad (W (t + 1) ω))‖ := by abel_nf
        _ ≤ ‖M t ω - ermGrad grad (W t ω)‖ +
              ‖ermGrad grad (W t ω) - ermGrad grad (W (t + 1) ω)‖ := norm_add_le _ _
        _ ≤ _ := add_le_add_right hhold _
    calc ‖M (t + 1) ω - ermGrad grad (W (t + 1) ω)‖
        ≤ ‖β • (M t ω - ermGrad grad (W (t + 1) ω))‖ +
            ‖(1 - β) • (miniBatchGrad (b (t + 1)) g (ξ (t + 1) ω) (W (t + 1) ω) -
              ermGrad grad (W (t + 1) ω))‖ := by rw [hsplit]; exact norm_add_le _ _
      _ = β * ‖M t ω - ermGrad grad (W (t + 1) ω)‖ +
            (1 - β) * ‖miniBatchGrad (b (t + 1)) g (ξ (t + 1) ω) (W (t + 1) ω) -
              ermGrad grad (W (t + 1) ω)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ₀, Real.norm_of_nonneg h1β]
      _ ≤ detPart ω + (1 - β) *
            ‖miniBatchGrad (b (t + 1)) g (ξ (t + 1) ω) (W (t + 1) ω) -
              ermGrad grad (W (t + 1) ω)‖ := by
          dsimp only [detPart]
          have hmul := mul_le_mul_of_nonneg_left hlag hβ₀
          have hrw : β * (avgHolderConst L * ((Fintype.card n : ℝ) ^ (ν / 2) * (η t) ^ ν)) =
              β * avgHolderConst L * (Fintype.card n : ℝ) ^ (ν / 2) * (η t) ^ ν := by ring
          linarith
  have hint_lhs : Integrable (fun ω ↦ ‖M (t + 1) ω - ermGrad grad (W (t + 1) ω)‖) μ :=
    ((muon_integrable_M hA hP hη hM hO hW (t + 1)).sub
      (muon_integrable_ermGrad hA hP hη hO hW (t + 1))).norm
  have hint_det : Integrable detPart μ :=
    (((muon_integrable_M hA hP hη hM hO hW t).sub
      (muon_integrable_ermGrad hA hP hη hO hW t)).norm.const_mul β).add (integrable_const _)
  have hint_noise : Integrable (fun ω ↦
      ‖miniBatchGrad (b (t + 1)) g (ξ (t + 1) ω) (W (t + 1) ω) -
        ermGrad grad (W (t + 1) ω)‖) μ :=
    (hP.integrable_miniBatchGrad_sub (t + 1)).norm
  have hsm_det : StronglyMeasurable[pastSigma ℱ (t + 1)] detPart := by
    have hMt : Measurable[ℱ t] (M t) := muon_measurable_M_filtration hP hM t
    have hWt : Measurable[ℱ t] (W t) :=
      (hP.measurable_W_past t).mono (pastSigma_le_filtration ℱ t) le_rfl
    have hgrad_t : Measurable[ℱ t] (fun ω ↦ ermGrad grad (W t ω)) :=
      hA.continuous_ermGrad.measurable.comp hWt
    have hsub_sm : StronglyMeasurable[ℱ t] (fun ω ↦ M t ω - ermGrad grad (W t ω)) :=
      (stronglyMeasurable_of_measurable_matrix hMt).sub
        (stronglyMeasurable_of_measurable_matrix hgrad_t)
    exact (hsub_sm.norm.const_mul β).add stronglyMeasurable_const
  have hmono := condExp_mono (m := pastSigma ℱ (t + 1)) hint_lhs
    (hint_det.add (hint_noise.smul (1 - β)))
    (ae_of_all μ fun ω ↦ by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hpt ω)
  have hadd := condExp_add hint_det (hint_noise.smul (1 - β)) (pastSigma ℱ (t + 1))
  have hpull := condExp_of_stronglyMeasurable (pastSigma_le ℱ (t + 1)) hsm_det hint_det
  have hcmul := condExp_smul (μ := μ) (1 - β)
    (fun ω ↦ ‖miniBatchGrad (b (t + 1)) g (ξ (t + 1) ω) (W (t + 1) ω) -
      ermGrad grad (W (t + 1) ω)‖) (pastSigma ℱ (t + 1))
  filter_upwards [hmono, hadd, hcmul, miniBatchGrad_condNorm_le hP (t + 1)] with ω h1 h2 h3 h4
  rw [h2, Pi.add_apply, hpull, h3, Pi.smul_apply, smul_eq_mul] at h1
  have hmul := mul_le_mul_of_nonneg_left h4 h1β
  have hrw : (1 - β) * ((2 : ℝ) ^ ((2 - p) / p) * σ / (b (t + 1) : ℝ) ^ ((p - 1) / p)) =
      (1 - β) * (2 : ℝ) ^ ((2 - p) / p) * σ / (b (t + 1) : ℝ) ^ ((p - 1) / p) := by ring
  dsimp only [detPart] at h1
  linarith

/-- One-step conditional search-direction bound conditioned on `pastSigma ℱ t`:
`μ[⟪∇f(W t), -O t⟫ | pastSigma ℱ t] ≤ -‖∇f(W t)‖ + 2 √n μ[‖M t - ∇f(W t)‖ | pastSigma ℱ t]`
almost everywhere. -/
theorem muon_condExp_inner_neg_O_le {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {M_neg1 : Matrix m n ℝ} {β : ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hη : ∀ t : ℕ, 0 < η t)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    μ[fun ω ↦ ⟪ermGrad grad (W t ω), -O t ω⟫_ℝ | pastSigma ℱ t] ≤ᵐ[μ]
      fun ω ↦ -‖ermGrad grad (W t ω)‖ +
        2 * Real.sqrt (Fintype.card n) *
          μ[fun ω' ↦ ‖M t ω' - ermGrad grad (W t ω')‖ | pastSigma ℱ t] ω := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have _ : IsFiniteMeasure (μ.trim (pastSigma_le ℱ t)) := isFiniteMeasure_trim (pastSigma_le ℱ t)
  have hgrad_int := muon_integrable_ermGrad hA hP hη hO hW t
  have hint_lhs := muon_integrable_inner_neg_O hA hP hη hO hW t
  have hint_err : Integrable (fun ω ↦ ‖M t ω - ermGrad grad (W t ω)‖) μ :=
    ((muon_integrable_M hA hP hη hM hO hW t).sub hgrad_int).norm
  have hgrad_past : StronglyMeasurable[pastSigma ℱ t] (fun ω ↦ ermGrad grad (W t ω)) :=
    stronglyMeasurable_of_measurable_matrix
      (hA.continuous_ermGrad.measurable.comp (hP.measurable_W_past t))
  have hmono := condExp_mono (m := pastSigma ℱ t) hint_lhs
    (hgrad_int.norm.neg.add (hint_err.smul (2 * Real.sqrt (Fintype.card n))))
    (ae_of_all μ fun ω ↦ by
      simpa only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] using
        pointwise_inner_neg_O_le (W := W) (grad := grad) hcard hO t ω)
  have hadd := condExp_add hgrad_int.norm.neg
    (hint_err.smul (2 * Real.sqrt (Fintype.card n))) (pastSigma ℱ t)
  have hpull := condExp_of_stronglyMeasurable (pastSigma_le ℱ t)
    hgrad_past.norm.neg hgrad_int.norm.neg
  have hcmul := condExp_smul (μ := μ) (2 * Real.sqrt (Fintype.card n))
    (fun ω ↦ ‖M t ω - ermGrad grad (W t ω)‖) (pastSigma ℱ t)
  filter_upwards [hmono, hadd, hcmul] with ω h1 h2 h3
  rw [h2, Pi.add_apply, hpull, Pi.neg_apply, h3, Pi.smul_apply, smul_eq_mul] at h1
  exact h1

/-- One-step conditional risk descent inequality conditioned on `pastSigma ℱ t`:
`μ[f(W (t + 1)) | pastSigma ℱ t] ≤ f(W t) - η_t ‖∇f(W t)‖ +
2 √n η_t μ[‖M t - ∇f(W t)‖ | pastSigma ℱ t] + L n^((1 + ν)/2) η_t^(1 + ν) / (1 + ν)` a.e. -/
theorem muon_condExp_erm_succ_le {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {M_neg1 : Matrix m n ℝ} {β : ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hη : ∀ t : ℕ, 0 < η t)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    μ[fun ω ↦ erm f (W (t + 1) ω) | pastSigma ℱ t] ≤ᵐ[μ]
      fun ω ↦ erm f (W t ω) - η t * ‖ermGrad grad (W t ω)‖ +
        2 * Real.sqrt (Fintype.card n) * η t *
          μ[fun ω' ↦ ‖M t ω' - ermGrad grad (W t ω')‖ | pastSigma ℱ t] ω +
        avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν) / (1 + ν) := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have _ : IsFiniteMeasure (μ.trim (pastSigma_le ℱ t)) := isFiniteMeasure_trim (pastSigma_le ℱ t)
  let curv : ℝ :=
    avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν) / (1 + ν)
  have hpt : ∀ ω : Ω, erm f (W (t + 1) ω) ≤
      (erm f (W t ω) - η t * ‖ermGrad grad (W t ω)‖ + curv) +
        (2 * Real.sqrt (Fintype.card n) * η t) * ‖M t ω - ermGrad grad (W t ω)‖ := fun ω ↦ by
    have hdesc := erm_descent_ineq hA (W (t + 1) ω) (W t ω)
    have hdiff : W (t + 1) ω - W t ω = η t • (-O t ω) := by
      rw [hW t ω, sub_sub_cancel_left, smul_neg]
    have hinner : ⟪ermGrad grad (W t ω), W (t + 1) ω - W t ω⟫_ℝ =
        η t * ⟪ermGrad grad (W t ω), -O t ω⟫_ℝ := by
      rw [hdiff, frobenius_inner_smul_right]
    have hnorm : (avgHolderConst L / (1 + ν)) * ‖W (t + 1) ω - W t ω‖ ^ (1 + ν) = curv := by
      have hwsub : W (t + 1) ω - W t ω = -(η t • O t ω) := by rw [hW t ω, sub_sub_cancel_left]
      rw [hwsub, norm_neg, norm_smul_O_rpow hO (hη t).le t ω]
      dsimp only [curv]; ring
    have hdir := mul_le_mul_of_nonneg_left
      (pointwise_inner_neg_O_le (W := W) (grad := grad) hcard hO t ω) (hη t).le
    have hdir' : η t * (-‖ermGrad grad (W t ω)‖ +
        2 * Real.sqrt (Fintype.card n) * ‖M t ω - ermGrad grad (W t ω)‖) =
        -η t * ‖ermGrad grad (W t ω)‖ +
          2 * Real.sqrt (Fintype.card n) * η t * ‖M t ω - ermGrad grad (W t ω)‖ := by ring
    rw [hinner, hnorm] at hdesc
    linarith
  have hint_erm1 := muon_integrable_erm hA hP hη hO hW (t + 1)
  have hint_erm0 := muon_integrable_erm hA hP hη hO hW t
  have hgrad_int := muon_integrable_ermGrad hA hP hη hO hW t
  have hint_det : Integrable
      (fun ω ↦ erm f (W t ω) - η t * ‖ermGrad grad (W t ω)‖ + curv) μ :=
    (hint_erm0.sub (hgrad_int.norm.const_mul (η t))).add (integrable_const curv)
  have hint_err : Integrable (fun ω ↦ ‖M t ω - ermGrad grad (W t ω)‖) μ :=
    ((muon_integrable_M hA hP hη hM hO hW t).sub hgrad_int).norm
  have hsm_det : StronglyMeasurable[pastSigma ℱ t]
      (fun ω ↦ erm f (W t ω) - η t * ‖ermGrad grad (W t ω)‖ + curv) := by
    have hsm_erm : StronglyMeasurable[pastSigma ℱ t] (fun ω ↦ erm f (W t ω)) :=
      (hA.continuous_erm.measurable.comp (hP.measurable_W_past t)).stronglyMeasurable
    have hsm_grad : StronglyMeasurable[pastSigma ℱ t] (fun ω ↦ ermGrad grad (W t ω)) :=
      stronglyMeasurable_of_measurable_matrix
        (hA.continuous_ermGrad.measurable.comp (hP.measurable_W_past t))
    exact (hsm_erm.sub (hsm_grad.norm.const_mul (η t))).add stronglyMeasurable_const
  have hmono := condExp_mono (m := pastSigma ℱ t) hint_erm1
    (hint_det.add (hint_err.smul (2 * Real.sqrt (Fintype.card n) * η t)))
    (ae_of_all μ fun ω ↦ by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hpt ω)
  have hadd := condExp_add hint_det
    (hint_err.smul (2 * Real.sqrt (Fintype.card n) * η t)) (pastSigma ℱ t)
  have hpull := condExp_of_stronglyMeasurable (pastSigma_le ℱ t) hsm_det hint_det
  have hcmul := condExp_smul (μ := μ) (2 * Real.sqrt (Fintype.card n) * η t)
    (fun ω ↦ ‖M t ω - ermGrad grad (W t ω)‖) (pastSigma ℱ t)
  filter_upwards [hmono, hadd, hcmul] with ω h1 h2 h3
  rw [h2, Pi.add_apply, hpull, h3, Pi.smul_apply, smul_eq_mul] at h1
  dsimp only [curv] at h1
  linarith

/-- Total-expectation momentum-error bound unrolled from the deterministic initial momentum
`M_{-1}`:
`𝔼[‖M_t - ∇f(W_t)‖] ≤ β^(t + 1) ‖M_{-1} - ∇f(W_0)‖ + L n^(ν / 2) ∑_{i=1}^t β^i η_{t - i}^ν +
(1 - β) 2^((2 - p)/p) σ ∑_{i=0}^t β^i / b_{t - i}^((p - 1)/p)`. -/
theorem muon_integral_momentum_error_le {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {W₀ M_neg1 : Matrix m n ℝ} {β : ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hW₀ : ∀ ω : Ω, W 0 ω = W₀)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη : ∀ t : ℕ, 0 < η t)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    (∫ ω, ‖M t ω - ermGrad grad (W t ω)‖ ∂μ) ≤
      β ^ (t + 1) * ‖M_neg1 - ermGrad grad W₀‖ +
        avgHolderConst L * (Fintype.card n : ℝ) ^ (ν / 2) *
          (∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        (1 - β) * (2 : ℝ) ^ ((2 - p) / p) * σ *
          (∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  induction t with
  | zero =>
    have hcond := muon_condExp_momentum_error_zero_le hA hP hβ₀ hβ₁ hη hM hO hW
    have hrhs_eq : (fun ω : Ω ↦ β * ‖M_neg1 - ermGrad grad (W 0 ω)‖ +
        (1 - β) * (2 : ℝ) ^ ((2 - p) / p) * σ / (b 0 : ℝ) ^ ((p - 1) / p)) =
        fun _ : Ω ↦ β * ‖M_neg1 - ermGrad grad W₀‖ +
          (1 - β) * (2 : ℝ) ^ ((2 - p) / p) * σ / (b 0 : ℝ) ^ ((p - 1) / p) :=
      funext fun ω ↦ by rw [hW₀ ω]
    have hint_le := integral_mono_ae integrable_condExp (integrable_const _) (hrhs_eq ▸ hcond)
    rw [integral_condExp (pastSigma_le ℱ 0), integral_const, probReal_univ, one_smul] at hint_le
    have hIcc : (Finset.Icc 1 0 : Finset ℕ) = ∅ := by ext i; simp
    simp only [zero_add, pow_one, hIcc, Finset.sum_empty, mul_zero, add_zero, Finset.range_one,
      Finset.sum_singleton, pow_zero, Nat.sub_zero, one_div, ← div_eq_mul_inv]
    exact hint_le
  | succ t ih =>
    have hcond := muon_condExp_momentum_error_succ_le hA hP hβ₀ hβ₁ hη hM hO hW t
    have hint_t : Integrable (fun ω ↦ ‖M t ω - ermGrad grad (W t ω)‖) μ :=
      ((muon_integrable_M hA hP hη hM hO hW t).sub (muon_integrable_ermGrad hA hP hη hO hW t)).norm
    let Cstep : ℝ := β * avgHolderConst L * (Fintype.card n : ℝ) ^ (ν / 2) * (η t) ^ ν +
      (1 - β) * (2 : ℝ) ^ ((2 - p) / p) * σ / (b (t + 1) : ℝ) ^ ((p - 1) / p)
    have hint_rhs : Integrable (fun ω ↦ β * ‖M t ω - ermGrad grad (W t ω)‖ + Cstep) μ :=
      (hint_t.const_mul β).add (integrable_const Cstep)
    have hcond' : μ[fun ω' ↦ ‖M (t + 1) ω' - ermGrad grad (W (t + 1) ω')‖ |
        pastSigma ℱ (t + 1)] ≤ᵐ[μ] fun ω ↦ β * ‖M t ω - ermGrad grad (W t ω)‖ + Cstep := by
      filter_upwards [hcond] with ω hω; dsimp only [Cstep]; linarith
    have hint_le := integral_mono_ae integrable_condExp hint_rhs hcond'
    rw [integral_condExp (pastSigma_le ℱ (t + 1)),
      integral_add (hint_t.const_mul β) (integrable_const Cstep),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_le
    have hmul_ih := mul_le_mul_of_nonneg_left ih hβ₀
    have hA_sum := sum_Icc_succ_beta_eta β η ν t
    have hB_sum := sum_range_succ_beta_batch β b ((p - 1) / p) t
    set A := avgHolderConst L * (Fintype.card n : ℝ) ^ (ν / 2)
    set B := (1 - β) * (2 : ℝ) ^ ((2 - p) / p) * σ
    have halg : β * (β ^ (t + 1) * ‖M_neg1 - ermGrad grad W₀‖ +
          A * (∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
          B * (∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p))) + Cstep =
        β ^ (t + 2) * ‖M_neg1 - ermGrad grad W₀‖ +
          A * (∑ i ∈ Finset.Icc 1 (t + 1), β ^ i * (η (t + 1 - i)) ^ ν) +
          B * (∑ i ∈ Finset.range (t + 2), β ^ i / (b (t + 1 - i) : ℝ) ^ ((p - 1) / p)) := by
      rw [← hA_sum, ← hB_sum]
      dsimp only [Cstep, A, B]
      rw [show β ^ (t + 2) = β * β ^ (t + 1) from pow_succ' β (t + 1)]
      ring
    linarith

/-- Total-expectation momentum-error bound unrolled from `𝔼[‖M_0 - ∇f(W_0)‖]`:
`𝔼[‖M_t - ∇f(W_t)‖] ≤ β^t 𝔼[‖M_0 - ∇f(W_0)‖] + L n^(ν / 2) ∑_{i=1}^t β^i η_{t - i}^ν +
(1 - β) 2^((2 - p)/p) σ ∑_{i=0}^t β^i / b_{t - i}^((p - 1)/p)`. -/
theorem muon_integral_momentum_error_le_of_M0 {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {W₀ M_neg1 : Matrix m n ℝ} {β : ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hW₀ : ∀ ω : Ω, W 0 ω = W₀)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη : ∀ t : ℕ, 0 < η t)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    (∫ ω, ‖M t ω - ermGrad grad (W t ω)‖ ∂μ) ≤
      β ^ t * (∫ ω, ‖M 0 ω - ermGrad grad W₀‖ ∂μ) +
        avgHolderConst L * (Fintype.card n : ℝ) ^ (ν / 2) *
          (∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        (1 - β) * (2 : ℝ) ^ ((2 - p) / p) * σ *
          (∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have hσ_nn : 0 ≤ σ := (hP.coord_assum 0).sigma_nonneg
  induction t with
  | zero =>
    have heq0 : (∫ ω, ‖M 0 ω - ermGrad grad (W 0 ω)‖ ∂μ) =
        ∫ ω, ‖M 0 ω - ermGrad grad W₀‖ ∂μ :=
      integral_congr_ae (ae_of_all μ fun ω ↦ by dsimp only; rw [hW₀ ω])
    have hIcc : (Finset.Icc 1 0 : Finset ℕ) = ∅ := by ext i; simp
    simp only [zero_add, pow_zero, one_mul, hIcc, Finset.sum_empty, mul_zero, add_zero,
      Finset.range_one, Finset.sum_singleton, Nat.sub_zero, heq0]
    have hnn : 0 ≤ (1 - β) * (2 : ℝ) ^ ((2 - p) / p) * σ *
        (1 / (b 0 : ℝ) ^ ((p - 1) / p)) := by
      have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁.le
      positivity
    linarith
  | succ t ih =>
    have hcond := muon_condExp_momentum_error_succ_le hA hP hβ₀ hβ₁ hη hM hO hW t
    have hint_t : Integrable (fun ω ↦ ‖M t ω - ermGrad grad (W t ω)‖) μ :=
      ((muon_integrable_M hA hP hη hM hO hW t).sub (muon_integrable_ermGrad hA hP hη hO hW t)).norm
    let Cstep : ℝ := β * avgHolderConst L * (Fintype.card n : ℝ) ^ (ν / 2) * (η t) ^ ν +
      (1 - β) * (2 : ℝ) ^ ((2 - p) / p) * σ / (b (t + 1) : ℝ) ^ ((p - 1) / p)
    have hint_rhs : Integrable (fun ω ↦ β * ‖M t ω - ermGrad grad (W t ω)‖ + Cstep) μ :=
      (hint_t.const_mul β).add (integrable_const Cstep)
    have hcond' : μ[fun ω' ↦ ‖M (t + 1) ω' - ermGrad grad (W (t + 1) ω')‖ |
        pastSigma ℱ (t + 1)] ≤ᵐ[μ] fun ω ↦ β * ‖M t ω - ermGrad grad (W t ω)‖ + Cstep := by
      filter_upwards [hcond] with ω hω; dsimp only [Cstep]; linarith
    have hint_le := integral_mono_ae integrable_condExp hint_rhs hcond'
    rw [integral_condExp (pastSigma_le ℱ (t + 1)),
      integral_add (hint_t.const_mul β) (integrable_const Cstep),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_le
    have hmul_ih := mul_le_mul_of_nonneg_left ih hβ₀
    have hA_sum := sum_Icc_succ_beta_eta β η ν t
    have hB_sum := sum_range_succ_beta_batch β b ((p - 1) / p) t
    set A := avgHolderConst L * (Fintype.card n : ℝ) ^ (ν / 2)
    set B := (1 - β) * (2 : ℝ) ^ ((2 - p) / p) * σ
    have halg : β * (β ^ t * (∫ ω, ‖M 0 ω - ermGrad grad W₀‖ ∂μ) +
          A * (∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
          B * (∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p))) + Cstep =
        β ^ (t + 1) * (∫ ω, ‖M 0 ω - ermGrad grad W₀‖ ∂μ) +
          A * (∑ i ∈ Finset.Icc 1 (t + 1), β ^ i * (η (t + 1 - i)) ^ ν) +
          B * (∑ i ∈ Finset.range (t + 2), β ^ i / (b (t + 1 - i) : ℝ) ^ ((p - 1) / p)) := by
      rw [← hA_sum, ← hB_sum]
      dsimp only [Cstep, A, B]
      rw [show β ^ (t + 1) = β * β ^ t from pow_succ' β t]
      ring
    linarith

/-- Total-expectation search-direction bound unrolled from `M_{-1}` with the sharp `2 ^ (2 / p)`
noise exponent:
`𝔼[⟪∇f(W_t), -O_t⟫] ≤ -𝔼[‖∇f(W_t)‖] + 2 √n ‖M_{-1} - ∇f(W_0)‖ β^(t + 1) +
2 L n^((1 + ν)/2) ∑_{i=1}^t β^i η_{t - i}^ν +
2^(2 / p) (1 - β) √n σ ∑_{i=0}^t β^i / b_{t - i}^((p - 1)/p)`. -/
theorem muon_descent_direction_integral_le {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {W₀ M_neg1 : Matrix m n ℝ} {β : ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hW₀ : ∀ ω : Ω, W 0 ω = W₀)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη : ∀ t : ℕ, 0 < η t)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    (∫ ω, ⟪ermGrad grad (W t ω), -O t ω⟫_ℝ ∂μ) ≤
      -(∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) +
        2 * Real.sqrt (Fintype.card n) * ‖M_neg1 - ermGrad grad W₀‖ * β ^ (t + 1) +
        2 * avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) *
          (∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        (2 : ℝ) ^ (2 / p) * (1 - β) * Real.sqrt (Fintype.card n) * σ *
          (∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
  have hp_pos : 0 < p := zero_lt_one.trans (hP.coord_assum 0).one_lt_p
  have h1ν_pos : 0 < 1 + ν := by linarith [hA.nu_pos]
  have hgrad_int := muon_integrable_ermGrad hA hP hη hO hW t
  have hint_err : Integrable (fun ω ↦ ‖M t ω - ermGrad grad (W t ω)‖) μ :=
    ((muon_integrable_M hA hP hη hM hO hW t).sub hgrad_int).norm
  have hint_lhs := muon_integrable_inner_neg_O hA hP hη hO hW t
  have hint_le := integral_mono hint_lhs
    (hgrad_int.norm.neg.add (hint_err.const_mul (2 * Real.sqrt (Fintype.card n))))
    (pointwise_inner_neg_O_le (W := W) (grad := grad) hcard hO t)
  simp only [Pi.add_apply] at hint_le
  rw [integral_add hgrad_int.norm.neg (hint_err.const_mul _)] at hint_le
  simp only [Pi.neg_apply] at hint_le
  rw [integral_neg, integral_const_mul] at hint_le
  have herr_le := mul_le_mul_of_nonneg_left
    (muon_integral_momentum_error_le hA hP hW₀ hβ₀ hβ₁ hη hM hO hW t)
    (by positivity : 0 ≤ 2 * Real.sqrt (Fintype.card n))
  have hpow2 := two_mul_two_rpow_sub_div hp_pos.ne'
  have hcard_pow := card_rpow_half_mul_nu (n := n) h1ν_pos
  have halg : 2 * Real.sqrt (Fintype.card n) *
      (β ^ (t + 1) * ‖M_neg1 - ermGrad grad W₀‖ +
        avgHolderConst L * (Fintype.card n : ℝ) ^ (ν / 2) *
          (∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        (1 - β) * (2 : ℝ) ^ ((2 - p) / p) * σ *
          (∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p))) =
      2 * Real.sqrt (Fintype.card n) * ‖M_neg1 - ermGrad grad W₀‖ * β ^ (t + 1) +
        2 * avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) *
          (∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        (2 : ℝ) ^ (2 / p) * (1 - β) * Real.sqrt (Fintype.card n) * σ *
          (∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
    rw [← hcard_pow, ← hpow2]; ring
  linarith

/-- Total-expectation search-direction bound unrolled from `𝔼[‖M_0 - ∇f(W_0)‖]` with the sharp
`2 ^ (2 / p)` noise exponent. -/
theorem muon_descent_direction_integral_le_of_M0 {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {W₀ M_neg1 : Matrix m n ℝ} {β : ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hW₀ : ∀ ω : Ω, W 0 ω = W₀)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη : ∀ t : ℕ, 0 < η t)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    (∫ ω, ⟪ermGrad grad (W t ω), -O t ω⟫_ℝ ∂μ) ≤
      -(∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) +
        2 * Real.sqrt (Fintype.card n) * (∫ ω, ‖M 0 ω - ermGrad grad W₀‖ ∂μ) * β ^ t +
        2 * avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) *
          (∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        (2 : ℝ) ^ (2 / p) * (1 - β) * Real.sqrt (Fintype.card n) * σ *
          (∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
  have hp_pos : 0 < p := zero_lt_one.trans (hP.coord_assum 0).one_lt_p
  have h1ν_pos : 0 < 1 + ν := by linarith [hA.nu_pos]
  have hgrad_int := muon_integrable_ermGrad hA hP hη hO hW t
  have hint_err : Integrable (fun ω ↦ ‖M t ω - ermGrad grad (W t ω)‖) μ :=
    ((muon_integrable_M hA hP hη hM hO hW t).sub hgrad_int).norm
  have hint_lhs := muon_integrable_inner_neg_O hA hP hη hO hW t
  have hint_le := integral_mono hint_lhs
    (hgrad_int.norm.neg.add (hint_err.const_mul (2 * Real.sqrt (Fintype.card n))))
    (pointwise_inner_neg_O_le (W := W) (grad := grad) hcard hO t)
  simp only [Pi.add_apply] at hint_le
  rw [integral_add hgrad_int.norm.neg (hint_err.const_mul _)] at hint_le
  simp only [Pi.neg_apply] at hint_le
  rw [integral_neg, integral_const_mul] at hint_le
  have herr_le := mul_le_mul_of_nonneg_left
    (muon_integral_momentum_error_le_of_M0 hA hP hW₀ hβ₀ hβ₁ hη hM hO hW t)
    (by positivity : 0 ≤ 2 * Real.sqrt (Fintype.card n))
  have hpow2 := two_mul_two_rpow_sub_div hp_pos.ne'
  have hcard_pow := card_rpow_half_mul_nu (n := n) h1ν_pos
  have halg : 2 * Real.sqrt (Fintype.card n) *
      (β ^ t * (∫ ω, ‖M 0 ω - ermGrad grad W₀‖ ∂μ) +
        avgHolderConst L * (Fintype.card n : ℝ) ^ (ν / 2) *
          (∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        (1 - β) * (2 : ℝ) ^ ((2 - p) / p) * σ *
          (∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p))) =
      2 * Real.sqrt (Fintype.card n) * (∫ ω, ‖M 0 ω - ermGrad grad W₀‖ ∂μ) * β ^ t +
        2 * avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) *
          (∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        (2 : ℝ) ^ (2 / p) * (1 - β) * Real.sqrt (Fintype.card n) * σ *
          (∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
    rw [← hcard_pow, ← hpow2]; ring
  linarith

/-- Total-expectation risk descent inequality unrolled from `M_{-1}` retaining the
`-η_t 𝔼[‖∇f(W_t)‖]` dissipation term and the sharp `2 ^ (2 / p)` noise factor. -/
theorem muon_descent_integral_le {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {W₀ M_neg1 : Matrix m n ℝ} {β : ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hW₀ : ∀ ω : Ω, W 0 ω = W₀)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη : ∀ t : ℕ, 0 < η t)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    (∫ ω, erm f (W (t + 1) ω) ∂μ) ≤
      (∫ ω, erm f (W t ω) ∂μ) - η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) +
        avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν) / (1 + ν) +
        2 * Real.sqrt (Fintype.card n) * ‖M_neg1 - ermGrad grad W₀‖ * (η t * β ^ (t + 1)) +
        2 * avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) *
          (η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        (2 : ℝ) ^ (2 / p) * (1 - β) * Real.sqrt (Fintype.card n) * σ *
          (η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have hp_pos : 0 < p := zero_lt_one.trans (hP.coord_assum 0).one_lt_p
  have h1ν_pos : 0 < 1 + ν := by linarith [hA.nu_pos]
  have hcond := muon_condExp_erm_succ_le hA hP hcard hη hM hO hW t
  have hint_erm0 := muon_integrable_erm hA hP hη hO hW t
  have hgrad_int := muon_integrable_ermGrad hA hP hη hO hW t
  let curv : ℝ :=
    avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν) / (1 + ν)
  have hint_rhs1 : Integrable (fun ω ↦ erm f (W t ω) - η t * ‖ermGrad grad (W t ω)‖) μ :=
    hint_erm0.sub (hgrad_int.norm.const_mul (η t))
  have hint_rhs2 : Integrable
      (fun ω ↦ 2 * Real.sqrt (Fintype.card n) * η t *
        μ[fun ω' ↦ ‖M t ω' - ermGrad grad (W t ω')‖ | pastSigma ℱ t] ω) μ :=
    integrable_condExp.const_mul _
  have hint_rhs12 : Integrable
      (fun ω ↦ (erm f (W t ω) - η t * ‖ermGrad grad (W t ω)‖) +
        2 * Real.sqrt (Fintype.card n) * η t *
          μ[fun ω' ↦ ‖M t ω' - ermGrad grad (W t ω')‖ | pastSigma ℱ t] ω) μ :=
    (hint_rhs1.add hint_rhs2).congr (ae_of_all μ fun _ ↦ rfl)
  have hint_le := integral_mono_ae integrable_condExp
    ((hint_rhs1.add hint_rhs2).add (integrable_const curv)) hcond
  simp only [Pi.add_apply] at hint_le
  rw [integral_condExp (pastSigma_le ℱ t),
    integral_add hint_rhs12 (integrable_const curv),
    integral_add hint_rhs1 hint_rhs2,
    integral_sub hint_erm0 (hgrad_int.norm.const_mul (η t)),
    integral_const_mul, integral_const_mul, integral_condExp (pastSigma_le ℱ t),
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_le
  have herr_le := mul_le_mul_of_nonneg_left
    (muon_integral_momentum_error_le hA hP hW₀ hβ₀ hβ₁ hη hM hO hW t)
    (mul_nonneg (by positivity) (hη t).le : 0 ≤ 2 * Real.sqrt (Fintype.card n) * η t)
  have hpow2 := two_mul_two_rpow_sub_div hp_pos.ne'
  have hcard_pow := card_rpow_half_mul_nu (n := n) h1ν_pos
  have halg : 2 * Real.sqrt (Fintype.card n) * η t *
      (β ^ (t + 1) * ‖M_neg1 - ermGrad grad W₀‖ +
        avgHolderConst L * (Fintype.card n : ℝ) ^ (ν / 2) *
          (∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        (1 - β) * (2 : ℝ) ^ ((2 - p) / p) * σ *
          (∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p))) =
      2 * Real.sqrt (Fintype.card n) * ‖M_neg1 - ermGrad grad W₀‖ * (η t * β ^ (t + 1)) +
        2 * avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) *
          (η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        (2 : ℝ) ^ (2 / p) * (1 - β) * Real.sqrt (Fintype.card n) * σ *
          (η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
    rw [← hcard_pow, ← hpow2]; ring
  dsimp only [curv] at hint_le
  linarith

/-- Total-expectation risk descent inequality unrolled from `𝔼[‖M_0 - ∇f(W_0)‖]` retaining the
`-η_t 𝔼[‖∇f(W_t)‖]` dissipation term and the sharp `2 ^ (2 / p)` noise factor. -/
theorem muon_descent_integral_le_of_M0 {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {W₀ M_neg1 : Matrix m n ℝ} {β : ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hW₀ : ∀ ω : Ω, W 0 ω = W₀)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη : ∀ t : ℕ, 0 < η t)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    (∫ ω, erm f (W (t + 1) ω) ∂μ) ≤
      (∫ ω, erm f (W t ω) ∂μ) - η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) +
        avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν) / (1 + ν) +
        2 * Real.sqrt (Fintype.card n) * (∫ ω, ‖M 0 ω - ermGrad grad W₀‖ ∂μ) * (η t * β ^ t) +
        2 * avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) *
          (η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        (2 : ℝ) ^ (2 / p) * (1 - β) * Real.sqrt (Fintype.card n) * σ *
          (η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have hp_pos : 0 < p := zero_lt_one.trans (hP.coord_assum 0).one_lt_p
  have h1ν_pos : 0 < 1 + ν := by linarith [hA.nu_pos]
  have hcond := muon_condExp_erm_succ_le hA hP hcard hη hM hO hW t
  have hint_erm0 := muon_integrable_erm hA hP hη hO hW t
  have hgrad_int := muon_integrable_ermGrad hA hP hη hO hW t
  let curv : ℝ :=
    avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν) / (1 + ν)
  have hint_rhs1 : Integrable (fun ω ↦ erm f (W t ω) - η t * ‖ermGrad grad (W t ω)‖) μ :=
    hint_erm0.sub (hgrad_int.norm.const_mul (η t))
  have hint_rhs2 : Integrable
      (fun ω ↦ 2 * Real.sqrt (Fintype.card n) * η t *
        μ[fun ω' ↦ ‖M t ω' - ermGrad grad (W t ω')‖ | pastSigma ℱ t] ω) μ :=
    integrable_condExp.const_mul _
  have hint_rhs12 : Integrable
      (fun ω ↦ (erm f (W t ω) - η t * ‖ermGrad grad (W t ω)‖) +
        2 * Real.sqrt (Fintype.card n) * η t *
          μ[fun ω' ↦ ‖M t ω' - ermGrad grad (W t ω')‖ | pastSigma ℱ t] ω) μ :=
    (hint_rhs1.add hint_rhs2).congr (ae_of_all μ fun _ ↦ rfl)
  have hint_le := integral_mono_ae integrable_condExp
    ((hint_rhs1.add hint_rhs2).add (integrable_const curv)) hcond
  simp only [Pi.add_apply] at hint_le
  rw [integral_condExp (pastSigma_le ℱ t),
    integral_add hint_rhs12 (integrable_const curv),
    integral_add hint_rhs1 hint_rhs2,
    integral_sub hint_erm0 (hgrad_int.norm.const_mul (η t)),
    integral_const_mul, integral_const_mul, integral_condExp (pastSigma_le ℱ t),
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_le
  have herr_le := mul_le_mul_of_nonneg_left
    (muon_integral_momentum_error_le_of_M0 hA hP hW₀ hβ₀ hβ₁ hη hM hO hW t)
    (mul_nonneg (by positivity) (hη t).le : 0 ≤ 2 * Real.sqrt (Fintype.card n) * η t)
  have hpow2 := two_mul_two_rpow_sub_div hp_pos.ne'
  have hcard_pow := card_rpow_half_mul_nu (n := n) h1ν_pos
  have halg : 2 * Real.sqrt (Fintype.card n) * η t *
      (β ^ t * (∫ ω, ‖M 0 ω - ermGrad grad W₀‖ ∂μ) +
        avgHolderConst L * (Fintype.card n : ℝ) ^ (ν / 2) *
          (∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        (1 - β) * (2 : ℝ) ^ ((2 - p) / p) * σ *
          (∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p))) =
      2 * Real.sqrt (Fintype.card n) * (∫ ω, ‖M 0 ω - ermGrad grad W₀‖ ∂μ) * (η t * β ^ t) +
        2 * avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) *
          (η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        (2 : ℝ) ^ (2 / p) * (1 - β) * Real.sqrt (Fintype.card n) * σ *
          (η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
    rw [← hcard_pow, ← hpow2]; ring
  dsimp only [curv] at hint_le
  linarith

/-- Strict total-expectation risk descent inequality unrolled from `M_{-1}` under `0 < η t` and
almost everywhere nonvanishing gradient `∀ᵐ ω ∂μ, ermGrad grad (W t ω) ≠ 0`, with the sharp
`2 ^ (2 / p)` noise exponent. -/
theorem muon_descent_integral_lt {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {W₀ M_neg1 : Matrix m n ℝ} {β : ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hW₀ : ∀ ω : Ω, W 0 ω = W₀)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη : ∀ t : ℕ, 0 < η t)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω)
    {t : ℕ} (hgrad_ne : ∀ᵐ ω ∂μ, ermGrad grad (W t ω) ≠ 0) :
    (∫ ω, erm f (W (t + 1) ω) ∂μ) <
      (∫ ω, erm f (W t ω) ∂μ) +
        avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν) / (1 + ν) +
        2 * Real.sqrt (Fintype.card n) * ‖M_neg1 - ermGrad grad W₀‖ * (η t * β ^ (t + 1)) +
        2 * avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) *
          (η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        (2 : ℝ) ^ (2 / p) * (1 - β) * Real.sqrt (Fintype.card n) * σ *
          (η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have hle := muon_descent_integral_le hA hP hcard hW₀ hβ₀ hβ₁ hη hM hO hW t
  have hpos : 0 < η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ :=
    mul_pos (hη t) (integral_norm_pos_of_ae_ne_zero (muon_integrable_ermGrad hA hP hη hO hW t)
      hgrad_ne)
  linarith

/-- Strict total-expectation risk descent inequality unrolled from `𝔼[‖M_0 - ∇f(W_0)‖]` under
`0 < η t` and `∀ᵐ ω ∂μ, ermGrad grad (W t ω) ≠ 0`, with the sharp `2 ^ (2 / p)` noise exponent. -/
theorem muon_descent_integral_lt_of_M0 {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {W₀ M_neg1 : Matrix m n ℝ} {β : ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hW₀ : ∀ ω : Ω, W 0 ω = W₀)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη : ∀ t : ℕ, 0 < η t)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω)
    {t : ℕ} (hgrad_ne : ∀ᵐ ω ∂μ, ermGrad grad (W t ω) ≠ 0) :
    (∫ ω, erm f (W (t + 1) ω) ∂μ) <
      (∫ ω, erm f (W t ω) ∂μ) +
        avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν) / (1 + ν) +
        2 * Real.sqrt (Fintype.card n) * (∫ ω, ‖M 0 ω - ermGrad grad W₀‖ ∂μ) * (η t * β ^ t) +
        2 * avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) *
          (η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        (2 : ℝ) ^ (2 / p) * (1 - β) * Real.sqrt (Fintype.card n) * σ *
          (η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have hle := muon_descent_integral_le_of_M0 hA hP hcard hW₀ hβ₀ hβ₁ hη hM hO hW t
  have hpos : 0 < η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ :=
    mul_pos (hη t) (integral_norm_pos_of_ae_ne_zero (muon_integrable_ermGrad hA hP hη hO hW t)
      hgrad_ne)
  linarith

/-- Asymptotic `ε`-descent property of Muon: if the four step-size and momentum perturbation
sequences converge to `0` and `ermGrad grad (W t ·) ≠ 0` almost surely at every step, then for
every `ε > 0` there exists `t₀` such that `𝔼[f(W_{t + 1})] < 𝔼[f(W_t)] + ε` for all `t ≥ t₀`. -/
theorem muon_eventually_descent_add_eps {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {M_neg1 : Matrix m n ℝ} {β : ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη : ∀ t : ℕ, 0 < η t)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω)
    (hgrad_ne : ∀ t : ℕ, ∀ᵐ ω ∂μ, ermGrad grad (W t ω) ≠ 0)
    (htend1 : Tendsto (fun t ↦ (η t) ^ (1 + ν)) atTop (𝓝 0))
    (htend2 : Tendsto (fun t ↦ η t * β ^ t) atTop (𝓝 0))
    (htend3 : Tendsto (fun t ↦ η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) atTop (𝓝 0))
    (htend4 : Tendsto
      (fun t ↦ η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p))
      atTop (𝓝 0)) :
    ∀ ε > 0, ∃ t₀ : ℕ, ∀ t ≥ t₀,
      (∫ ω, erm f (W (t + 1) ω) ∂μ) < (∫ ω, erm f (W t ω) ∂μ) + ε := by
  obtain ⟨W₀, hW₀⟩ := hP.W_zero_const
  let c₁ : ℝ := avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) / (1 + ν)
  let c₂ : ℝ := 2 * Real.sqrt (Fintype.card n) * (∫ ω, ‖M 0 ω - ermGrad grad W₀‖ ∂μ)
  let c₃ : ℝ := 2 * avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2)
  let c₄ : ℝ := (2 : ℝ) ^ (2 / p) * (1 - β) * Real.sqrt (Fintype.card n) * σ
  let err : ℕ → ℝ := fun t ↦
    c₁ * (η t) ^ (1 + ν) + c₂ * (η t * β ^ t) +
      c₃ * (η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
      c₄ * (η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p))
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    have h1 := htend1.const_mul c₁; rw [mul_zero] at h1
    have h2 := htend2.const_mul c₂; rw [mul_zero] at h2
    have h3 := htend3.const_mul c₃; rw [mul_zero] at h3
    have h4 := htend4.const_mul c₄; rw [mul_zero] at h4
    have h1234 := ((h1.add h2).add h3).add h4
    simpa only [add_zero] using h1234
  intro ε hε
  have hev : ∀ᶠ t in atTop, err t ≤ ε :=
    herr_tend.eventually (ge_mem_nhds hε)
  rw [eventually_atTop] at hev
  obtain ⟨t₀, ht₀⟩ := hev
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have hlt := muon_descent_integral_lt_of_M0 hA hP hcard hW₀ hβ₀ hβ₁ hη hM hO hW (hgrad_ne t)
  have herr_le : err t ≤ ε := ht₀ t ht
  have heq_err : avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν) /
        (1 + ν) +
      2 * Real.sqrt (Fintype.card n) * (∫ ω, ‖M 0 ω - ermGrad grad W₀‖ ∂μ) * (η t * β ^ t) +
      2 * avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) *
        (η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
      (2 : ℝ) ^ (2 / p) * (1 - β) * Real.sqrt (Fintype.card n) * σ *
        (η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) = err t := by
    dsimp only [err, c₁, c₂, c₃, c₄]; ring
  linarith

end DescentProperty

end Papers.arxiv_2603_15059

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Alekseev, "Spectral Structure of the
   Mixed Hessian of the Dispersionless Toda $τ$-Function", arXiv:2603.23424 (v2),
   https://arxiv.org/abs/2603.23424. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23424.EntrywiseLog

/-!
# Rank-One Logarithmic Decomposition of the Weighted Gram Block

This module formalizes Theorem `\ref{thm:rankone-decomp}` (`sections/regime-i.tex`) for Oleg
Alekseev, *Spectral Structure of the Mixed Hessian of the Dispersionless Toda $\tau$-Function*
(`arXiv:2603.23424v2`):

* Combines `remOp` (`\ref{lem:entrywise-log}`, `EntrywiseLog`) and Toeplitz damping removal
  (`tendsto_logSpike_mul_norm_toeplitzKernelOp_sub_zero`, `SpikeAndLogKernel`) to decompose
  `\widetilde G^{(q)}(\zeta) = L(\zeta) (\widetilde{\bm d}^{(q)} \otimes \widetilde{\bm d}^{(q)*})
  + \widetilde C^{(q)}(\zeta)` for all `0 ≤ ζ < ζ_c`.
* Establishes self-adjointness, Hilbert--Schmidt membership, compactness, uniform operator-norm
  boundedness `\sup_{0 ≤ ζ < ζ_c} ‖\widetilde C^{(q)}(\zeta)‖ < \infty`, and operator-norm
  convergence `\widetilde C^{(q)}(\zeta) → R_*^{(q)}` as `\zeta \uparrow \zeta_c`.
-/

@[expose] public section

open Filter Topology InnerProductSpace
open scoped ENNReal NNReal BigOperators lp

namespace Papers.arxiv_2603_23424

noncomputable section

/-- Compact remainder operator `\widetilde C^{(q)}(\zeta) := R^{(q)}(\zeta) +
L(\zeta) (K_\eta - K_1)` in Theorem `\ref{thm:rankone-decomp}`. -/
def rankOneRemainderOp (s q : ℕ) (β ζ : ℝ) : L2Nat →L[ℂ] L2Nat :=
  remOp s q β ζ +
    ((logSpike s ζ : ℝ) : ℂ) •
      (toeplitzKernelOp s q β (ζ / zetaC s) - toeplitzKernelOp s q β 1)

theorem rankOneRemainderOp_def (s q : ℕ) (β ζ : ℝ) :
    rankOneRemainderOp s q β ζ =
      remOp s q β ζ +
        ((logSpike s ζ : ℝ) : ℂ) •
          (toeplitzKernelOp s q β (ζ / zetaC s) - toeplitzKernelOp s q β 1) :=
  rfl

theorem isSelfAdjoint_toeplitzKernelOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β η : ℝ}
    (hβ : 0 < β) (hη : |η| ≤ 1) :
    IsSelfAdjoint (toeplitzKernelOp s q β η) := by
  change ContinuousLinearMap.adjoint (toeplitzKernelOp s q β η) = toeplitzKernelOp s q β η
  refine l2Basis_eq_of_inner fun j₁ j₂ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (toeplitzKernelOp s q β η (l2Basis j₁)) (l2Basis j₂),
    toeplitzKernelOp_matrixEntry hs hq hβ hη j₂ j₁,
    toeplitzKernelOp_matrixEntry hs hq hβ hη j₁ j₂,
    toeplitzKernel_def, toeplitzKernel_def, Complex.conj_ofReal]
  have hab : Int.natAbs ((j₂ : ℤ) - j₁) = Int.natAbs ((j₁ : ℤ) - j₂) := by omega
  rw [hab]
  congr 1
  ring

theorem isSelfAdjoint_rankOneRemainderOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    IsSelfAdjoint (rankOneRemainderOp s q β ζ) := by
  have hη_abs : |ζ / zetaC s| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hζ0 (zetaC_pos hs).le)]
    exact ((div_lt_one (zetaC_pos hs)).mpr hζ).le
  have h1_abs : |(1 : ℝ)| ≤ 1 := by norm_num
  have hRem := isSelfAdjoint_remOp hs hq hβ hζ0 hζ
  have hKη := isSelfAdjoint_toeplitzKernelOp hs hq hβ hη_abs
  have hK1 := isSelfAdjoint_toeplitzKernelOp hs hq hβ h1_abs
  rw [rankOneRemainderOp_def, IsSelfAdjoint, star_add, star_smul, star_sub,
    Complex.star_def, Complex.conj_ofReal]
  rw [hRem.star_eq, hKη.star_eq, hK1.star_eq]

theorem isHilbertSchmidt_rankOneRemainderOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    (rankOneRemainderOp s q β ζ).IsHilbertSchmidt := by
  have hη_abs : |ζ / zetaC s| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hζ0 (zetaC_pos hs).le)]
    exact ((div_lt_one (zetaC_pos hs)).mpr hζ).le
  have h1_abs : |(1 : ℝ)| ≤ 1 := by norm_num
  rw [rankOneRemainderOp_def]
  exact (isHilbertSchmidt_remOp hs hq hβ hζ0 hζ).add
    (((isHilbertSchmidt_toeplitzKernelOp hs hq hβ hη_abs).sub
      (isHilbertSchmidt_toeplitzKernelOp hs hq hβ h1_abs)).smul _)

theorem isCompactOperator_rankOneRemainderOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    IsCompactOperator (rankOneRemainderOp s q β ζ) :=
  isCompactOperator_of_isHilbertSchmidt (isHilbertSchmidt_rankOneRemainderOp hs hq hβ hζ0 hζ)

/-- **Exact algebraic rank-one decomposition (`\eqref{eq:rankone-decomp}`):**
`\widetilde G^{(q)}(\zeta) = L(\zeta) (\widetilde{\bm d}^{(q)} \otimes \widetilde{\bm d}^{(q)*})
+ \widetilde C^{(q)}(\zeta)`. -/
theorem weightedGramOp_eq_logSpike_smul_rankOneProj_add_rem {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q)
    {β ζ : ℝ} (hβ : 0 < β) :
    weightedGramOp s q β ζ =
      ((logSpike s ζ : ℝ) : ℂ) • ContinuousLinearMap.rankOneProj (weightedSpikeVec s q β) +
        rankOneRemainderOp s q β ζ := by
  rw [rankOneRemainderOp_def, remOp_def, ← toeplitzKernelOp_one_eq_rankOneProj hs hq hβ,
    smul_sub]
  abel

/-- Unit-vector form of the exact rank-one decomposition (`\eqref{eq:G-rankone-tight}`):
`\widetilde G^{(q)}(\zeta) = \Gamma^{(q)} L(\zeta) P + \widetilde C^{(q)}(\zeta)` with
`P = \widehat{\bm d}^{(q)} \otimes \widehat{\bm d}^{(q)*}` and
`\Gamma^{(q)} = \|\widetilde{\bm d}^{(q)}\|_{\ell^2}^2`. -/
theorem weightedGramOp_eq_spikeNormSq_smul_rankOneProj_add_rem {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q)
    {β ζ : ℝ} (hβ : 0 < β) :
    weightedGramOp s q β ζ =
      ((spikeNormSq s q β * logSpike s ζ : ℝ) : ℂ) •
          ContinuousLinearMap.rankOneProj (unitSpikeVec s q β) +
        rankOneRemainderOp s q β ζ := by
  rw [weightedGramOp_eq_logSpike_smul_rankOneProj_add_rem hs hq hβ,
    rankOneProj_weightedSpikeVec_eq, smul_smul, Complex.ofReal_mul, mul_comm (logSpike s ζ : ℂ)]

/-- Uniform operator-norm boundedness of `\widetilde C^{(q)}(\zeta)` on `0 ≤ ζ < ζ_c`
(`\label{thm:rankone-decomp}`). -/
theorem norm_rankOneRemainderOp_le {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    ∃ M > 0, ∀ ζ : ℝ, 0 ≤ ζ → ζ < zetaC s → ‖rankOneRemainderOp s q β ζ‖ ≤ M := by
  obtain ⟨M_rem, hM_rem, hrem_bd⟩ := hilbertSchmidtNorm_remOp_le hs hq hβ
  have ht := tendsto_logSpike_mul_norm_toeplitzKernelOp_sub_zero hs hq hβ
  have hev : ∀ᶠ ζ in 𝓝[<] zetaC s,
      logSpike s ζ * ‖toeplitzKernelOp s q β (ζ / zetaC s) - toeplitzKernelOp s q β 1‖ < 1 :=
    ht.eventually (Iio_mem_nhds zero_lt_one)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  have hzc : 0 < zetaC s := zetaC_pos hs
  let a : ℝ := max 0 (zetaC s - δ / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have ha_lt : a < zetaC s := max_lt hzc (by linarith)
  have ha_sub_lt : a / zetaC s < 1 := (div_lt_one hzc).mpr ha_lt
  have ha_sq_lt : (a / zetaC s) ^ 2 < 1 :=
    pow_lt_one₀ (div_nonneg ha0 hzc.le) ha_sub_lt two_ne_zero
  have hlog_a_nn : 0 ≤ logSpike s a := logSpike_nonneg hs ha0 ha_lt
  let M_toe : ℝ := max 1 (logSpike s a * (2 * spikeNormSq s q β))
  refine ⟨M_rem + M_toe, by positivity, fun ζ hζ0 hζ ↦ ?_⟩
  have hrem_norm : ‖remOp s q β ζ‖ ≤ M_rem := (hrem_bd ζ hζ0 hζ).2
  have htoe_norm : ‖((logSpike s ζ : ℝ) : ℂ) •
      (toeplitzKernelOp s q β (ζ / zetaC s) - toeplitzKernelOp s q β 1)‖ ≤ M_toe := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (logSpike_nonneg hs hζ0 hζ)]
    by_cases hle : a < ζ
    · have hdist : dist ζ (zetaC s) < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hζ), neg_sub]
        have : zetaC s - δ / 2 ≤ a := le_max_right _ _
        linarith
      have h1 := hδ hdist (Set.mem_Iio.mpr hζ)
      exact h1.le.trans (le_max_left _ _)
    · push Not at hle
      have hlog_le : logSpike s ζ ≤ logSpike s a := by
        rw [logSpike_def, logSpike_def]
        have h1z : 0 < 1 - (ζ / zetaC s) ^ 2 := by
          have : (ζ / zetaC s) ^ 2 < 1 :=
            pow_lt_one₀ (div_nonneg hζ0 hzc.le) ((div_lt_one hzc).mpr hζ) two_ne_zero
          linarith
        have h1a : 0 < 1 - (a / zetaC s) ^ 2 := by linarith
        have hdiv : 1 / (1 - (ζ / zetaC s) ^ 2) ≤ 1 / (1 - (a / zetaC s) ^ 2) := by
          refine one_div_le_one_div_of_le h1a ?_
          have hsq : (ζ / zetaC s) ^ 2 ≤ (a / zetaC s) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg hζ0 hzc.le) (div_le_div_of_nonneg_right hle hzc.le) 2
          linarith
        exact Real.log_le_log (one_div_pos.mpr h1z) hdiv
      have hη_abs : |ζ / zetaC s| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg hζ0 hzc.le)]
        exact ((div_lt_one hzc).mpr hζ).le
      have hop_le : ∀ η : ℝ, |η| ≤ 1 → ‖toeplitzKernelOp s q β η‖ ≤ spikeNormSq s q β := by
        intro η hη
        have hHS := isHilbertSchmidt_toeplitzKernelOp hs hq hβ hη
        have hne := (ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _
          l2Basis).mp hHS
        exact (ContinuousLinearMap.norm_le_hilbertSchmidtNorm _ l2Basis hne).trans
          (hilbertSchmidtNorm_toeplitzKernelOp_le hs hq hβ hη)
      have hdiff_le : ‖toeplitzKernelOp s q β (ζ / zetaC s) - toeplitzKernelOp s q β 1‖ ≤
          2 * spikeNormSq s q β := by
        calc
          ‖toeplitzKernelOp s q β (ζ / zetaC s) - toeplitzKernelOp s q β 1‖
            ≤ ‖toeplitzKernelOp s q β (ζ / zetaC s)‖ + ‖toeplitzKernelOp s q β 1‖ :=
              norm_sub_le _ _
          _ ≤ spikeNormSq s q β + spikeNormSq s q β :=
              add_le_add (hop_le _ hη_abs) (hop_le _ (by norm_num))
          _ = 2 * spikeNormSq s q β := by ring
      have hmul : logSpike s ζ * ‖toeplitzKernelOp s q β (ζ / zetaC s) -
          toeplitzKernelOp s q β 1‖ ≤ logSpike s a * (2 * spikeNormSq s q β) :=
        mul_le_mul hlog_le hdiff_le (norm_nonneg _) hlog_a_nn
      exact hmul.trans (le_max_right _ _)
  rw [rankOneRemainderOp_def]
  exact (norm_add_le _ _).trans (add_le_add hrem_norm htoe_norm)

/-- Operator-norm convergence `\widetilde C^{(q)}(\zeta) \to R_*^{(q)}` as `\zeta \uparrow \zeta_c`
(`\label{thm:rankone-decomp}`). -/
theorem tendsto_rankOneRemainderOp_norm {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ}
    (hβ : 0 < β) :
    Tendsto (fun ζ : ℝ ↦ ‖rankOneRemainderOp s q β ζ - remLimitOp s q β‖)
      (𝓝[<] zetaC s) (𝓝 0) := by
  have hzc : 0 < zetaC s := zetaC_pos hs
  have hmem : Set.Ioo (0 : ℝ) (zetaC s) ∈ 𝓝[<] zetaC s :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hzc)) self_mem_nhdsWithin
  have hsum : Tendsto (fun ζ : ℝ ↦
      ‖remOp s q β ζ - remLimitOp s q β‖ +
        logSpike s ζ * ‖toeplitzKernelOp s q β (ζ / zetaC s) - toeplitzKernelOp s q β 1‖)
      (𝓝[<] zetaC s) (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_remOp_norm_zero hs hq hβ).add
        (tendsto_logSpike_mul_norm_toeplitzKernelOp_sub_zero hs hq hβ)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum
  filter_upwards [hmem] with ζ ⟨hζ0, hζ⟩
  have hsub : rankOneRemainderOp s q β ζ - remLimitOp s q β =
      (remOp s q β ζ - remLimitOp s q β) +
        ((logSpike s ζ : ℝ) : ℂ) •
          (toeplitzKernelOp s q β (ζ / zetaC s) - toeplitzKernelOp s q β 1) := by
    rw [rankOneRemainderOp_def]; abel
  rw [hsub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (logSpike_nonneg hs hζ0.le hζ)]

/-- **Theorem `\ref{thm:rankone-decomp}` (Rank-one decomposition):**
for fixed `2 ≤ s`, `1 ≤ q ≤ s`, and `β > 0`, there exist a nonzero vector
`d̃ := weightedSpikeVec s q β` in `\ell^2(\mathbb N_0)` and a family of compact self-adjoint
operators `C̃(ζ) := rankOneRemainderOp s q β ζ` converging in operator norm to the compact
self-adjoint limit `C̃_* := remLimitOp s q β` such that `\widetilde G^{(q)}(\zeta) =
L(\zeta) (d̃ ⊗ d̃^*) + C̃(\zeta)` for all `0 ≤ ζ < ζ_c`. -/
theorem weightedGramOp_rankOneDecomp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    ∃ (d_spike : L2Nat) (C_rem : ℝ → L2Nat →L[ℂ] L2Nat) (C_lim : L2Nat →L[ℂ] L2Nat),
      d_spike = weightedSpikeVec s q β ∧
      d_spike ≠ 0 ∧
      IsCompactOperator C_lim ∧
      IsSelfAdjoint C_lim ∧
      (∀ ζ : ℝ, 0 ≤ ζ → ζ < zetaC s →
        IsCompactOperator (C_rem ζ) ∧
        IsSelfAdjoint (C_rem ζ) ∧
        weightedGramOp s q β ζ =
          ((logSpike s ζ : ℝ) : ℂ) • ContinuousLinearMap.rankOneProj d_spike + C_rem ζ) ∧
      (∃ M > 0, ∀ ζ : ℝ, 0 ≤ ζ → ζ < zetaC s → ‖C_rem ζ‖ ≤ M) ∧
      Tendsto (fun ζ : ℝ ↦ ‖C_rem ζ - C_lim‖) (𝓝[<] zetaC s) (𝓝 0) :=
  ⟨weightedSpikeVec s q β, rankOneRemainderOp s q β, remLimitOp s q β,
    rfl, weightedSpikeVec_ne_zero hs hq hβ,
    isCompactOperator_remLimitOp hs hq hβ, isSelfAdjoint_remLimitOp hs hq hβ,
    fun _ hζ0 hζ ↦ ⟨isCompactOperator_rankOneRemainderOp hs hq hβ hζ0 hζ,
      isSelfAdjoint_rankOneRemainderOp hs hq hβ hζ0 hζ,
      weightedGramOp_eq_logSpike_smul_rankOneProj_add_rem hs hq hβ⟩,
    norm_rankOneRemainderOp_le hs hq hβ,
    tendsto_rankOneRemainderOp_norm hs hq hβ⟩

end

end Papers.arxiv_2603_23424

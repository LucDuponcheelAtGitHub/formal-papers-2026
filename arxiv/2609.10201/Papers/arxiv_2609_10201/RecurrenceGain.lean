module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diana Vieira Fernandes and Carlos Santos Silva, "Distributed Vector Assembly via Selector-Anchored
Diffusion with Local Innovation", arXiv:2609.10201 (v2), https://arxiv.org/abs/2609.10201v2.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Block Lipschitz Constants, Discrete Recurrence Gains, and Absorption Thresholds

Scalar gain parameters, block-map Lipschitz aggregates, Lyapunov-descent coefficients, unrolled
contractive affine recurrences, guarded limit-superior tracking estimates, finite-horizon zero-start
tracking bounds, causal geometric $\ell_2$-gain estimates, and closed-form inner-round absorption
thresholds for selector-anchored diffusion with local innovation (`arXiv:2609.10201v2`).

## Main declarations

- **Block-map Lipschitz aggregates**:
  - `Papers.arxiv_2609_10201.maxBlockLip`, `Papers.arxiv_2609_10201.maxBlockLip_def`,
    `Papers.arxiv_2609_10201.maxBlockLip_nonneg`, `Papers.arxiv_2609_10201.le_maxBlockLip`,
    `Papers.arxiv_2609_10201.maxBlockLip_le_iff`,
    `Papers.arxiv_2609_10201.exists_eq_maxBlockLip`.
  - `Papers.arxiv_2609_10201.sumSqBlockLip`, `Papers.arxiv_2609_10201.sumSqBlockLip_def`,
    `Papers.arxiv_2609_10201.sumSqBlockLip_nonneg`, `Papers.arxiv_2609_10201.sumSqBlockLip_sq`,
    `Papers.arxiv_2609_10201.sumSqBlockLip_le_sqrt_mul_maxBlockLip`.
- **Interconnection small-gain and $\ell_2$-gain factors**:
  - `Papers.arxiv_2609_10201.smallGainFactor`, `Papers.arxiv_2609_10201.smallGainFactor_def`,
    `Papers.arxiv_2609_10201.smallGainFactor_nonneg`,
    `Papers.arxiv_2609_10201.le_smallGainFactor`.
  - `Papers.arxiv_2609_10201.estimatorL2Gain`, `Papers.arxiv_2609_10201.estimatorL2Gain_def`,
    `Papers.arxiv_2609_10201.estimatorL2Gain_eq_pow_sq`,
    `Papers.arxiv_2609_10201.estimatorL2Gain_nonneg`,
    `Papers.arxiv_2609_10201.estimatorL2Gain_zero_sigma`.
- **Lyapunov-descent constants and asymptotic pointwise absorption**:
  - `Papers.arxiv_2609_10201.descentCe`, `Papers.arxiv_2609_10201.descentCu`,
    `Papers.arxiv_2609_10201.descentTildeCu`, `Papers.arxiv_2609_10201.descentCs`,
    `Papers.arxiv_2609_10201.descentTildeCe`, `Papers.arxiv_2609_10201.pointwiseCsPlus`
    (with `_def` and nonnegativity/positivity lemmas
    `Papers.arxiv_2609_10201.descentCe_nonneg`,
    `Papers.arxiv_2609_10201.descentCu_pos`,
    `Papers.arxiv_2609_10201.descentTildeCu_pos_iff`,
    `Papers.arxiv_2609_10201.descentTildeCe_pos`,
    `Papers.arxiv_2609_10201.descentCs_pos`).
  - `Papers.arxiv_2609_10201.tendsto_pointwiseCsPlus_atTop`,
    `Papers.arxiv_2609_10201.eventually_pointwiseCsPlus_pos`.
- **Summed-absorption inner-round budget**:
  - `Papers.arxiv_2609_10201.minAbsorptionRounds`,
    `Papers.arxiv_2609_10201.minAbsorptionRounds_def`,
    `Papers.arxiv_2609_10201.one_le_minAbsorptionRounds`,
    `Papers.arxiv_2609_10201.minAbsorptionRounds_zero`,
    `Papers.arxiv_2609_10201.coe_minAbsorptionRounds_of_pos`,
    `Papers.arxiv_2609_10201.mul_estimatorL2Gain_lt_of_ge_minAbsorptionRounds`.
- **Discrete contractive recurrences, guarded `limsup`, and $\ell_2$-gain bounds**:
  - `Papers.arxiv_2609_10201.affine_recurrence_unroll`,
    `Papers.arxiv_2609_10201.affine_recurrence_const_bound`,
    `Papers.arxiv_2609_10201.affine_recurrence_const_bound_and_limsup`,
    `Papers.arxiv_2609_10201.affine_recurrence_scaled_bound_and_limsup`,
    `Papers.arxiv_2609_10201.smallGainFactor_recurrence_bound_and_limsup`,
    `Papers.arxiv_2609_10201.finite_horizon_tracking_of_zero_init`.
  - `Papers.arxiv_2609_10201.sum_sq_causal_geom_conv_le`,
    `Papers.arxiv_2609_10201.sum_sq_le_estimatorL2Gain`,
    `Papers.arxiv_2609_10201.sum_perturbed_descent_le_of_estimatorL2Gain`.

## Source correspondence

- `arXiv_version_1.tex` (`arXiv:2609.10201v2`):
  - Block Lipschitz aggregates (`ass:smooth_c`): `maxBlockLip`, `sumSqBlockLip`,
    `sumSqBlockLip_le_sqrt_mul_maxBlockLip`.
  - Two-time-scale small-gain and bounded-variation tracking (`eq:small_gain_2ts`,
    `thm:small_gain_2ts`, `eq:small_gain_terminal`, `eq:small_gain_terminal_limsup`,
    `cor:tracking`, `app:tracking_calculations`): `smallGainFactor`,
    `affine_recurrence_unroll`, `affine_recurrence_const_bound_and_limsup`,
    `affine_recurrence_scaled_bound_and_limsup`,
    `smallGainFactor_recurrence_bound_and_limsup`, `finite_horizon_tracking_of_zero_init`.
  - Perturbed Lyapunov descent and pointwise sufficient decrease (`thm:suffdec_conf`,
    `cor:pointwise_descent`, `eq:pointwise_absorb`): `descentCe`, `descentCu`,
    `descentTildeCu`, `descentCs`, `descentTildeCe`, `pointwiseCsPlus`,
    `tendsto_pointwiseCsPlus_atTop`, `eventually_pointwiseCsPlus_pos`.
  - Estimator $\ell_2$-gain and summed absorption (`lem:l2_gain`, `cor:absorption`,
    `eq:absorb_cond`, `eq:T_min_abs`): `estimatorL2Gain`, `sum_sq_causal_geom_conv_le`,
    `sum_sq_le_estimatorL2Gain`, `minAbsorptionRounds`, `coe_minAbsorptionRounds_of_pos`,
    `mul_estimatorL2Gain_lt_of_ge_minAbsorptionRounds`,
    `sum_perturbed_descent_le_of_estimatorL2Gain`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_10201

/-! ### Block Lipschitz aggregates -/

/-- Maximum block Lipschitz constant $L_{\mathrm{blk}} = \max_i \max(L_i, 0)$ over $N$ agents,
coinciding with $\max_i L_i$ whenever $L_i \ge 0$ for all $i$ and evaluating to $0$ when $N = 0$. -/
noncomputable def maxBlockLip {N : ℕ} (L : Fin N → ℝ) : ℝ :=
  (((Finset.univ.sup fun i ↦ Real.toNNReal (L i)) : NNReal) : ℝ)

/-- Defining equation for `maxBlockLip`. -/
theorem maxBlockLip_def {N : ℕ} (L : Fin N → ℝ) :
    maxBlockLip L = (((Finset.univ.sup fun i ↦ Real.toNNReal (L i)) : NNReal) : ℝ) :=
  rfl

@[simp, grind =] theorem maxBlockLip_fin_zero (L : Fin 0 → ℝ) : maxBlockLip L = 0 := by
  simp [maxBlockLip_def]

@[simp, grind =] theorem maxBlockLip_zero {N : ℕ} : maxBlockLip (0 : Fin N → ℝ) = 0 := by
  simp [maxBlockLip_def]

/-- The maximum block Lipschitz constant `maxBlockLip L` is always non-negative. -/
theorem maxBlockLip_nonneg {N : ℕ} (L : Fin N → ℝ) : 0 ≤ maxBlockLip L :=
  NNReal.coe_nonneg _

/-- Every non-negative block Lipschitz constant $L_i$ is bounded above by `maxBlockLip L`. -/
theorem le_maxBlockLip {N : ℕ} {L : Fin N → ℝ} (hL : ∀ i, 0 ≤ L i) (i : Fin N) :
    L i ≤ maxBlockLip L := by
  rw [maxBlockLip_def, ← Real.coe_toNNReal (L i) (hL i)]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ Real.toNNReal (L j)) (Finset.mem_univ i))

/-- For any non-negative bound $B \ge 0$, `maxBlockLip L ≤ B` holds if and only if $L_i \le B$ for
every block index $i$. -/
@[simp, grind =]
theorem maxBlockLip_le_iff {N : ℕ} {L : Fin N → ℝ} {B : ℝ} (hB : 0 ≤ B) :
    maxBlockLip L ≤ B ↔ ∀ i, L i ≤ B := by
  rw [maxBlockLip_def]
  nth_rw 1 [← Real.coe_toNNReal B hB]
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ Real.toNNReal_le_toNNReal (h i)⟩
  have h1 := Real.toNNReal_le_iff_le_coe.mp (h i (Finset.mem_univ i))
  rwa [Real.coe_toNNReal B hB] at h1

/-- When $N \ge 1$ and $L_i \ge 0$ for all $i$, `maxBlockLip L` is attained at some block index
$i \in \{0, \dots, N - 1\}$. -/
theorem exists_eq_maxBlockLip {N : ℕ} (hN : 1 ≤ N) {L : Fin N → ℝ} (hL : ∀ i, 0 ≤ L i) :
    ∃ i : Fin N, L i = maxBlockLip L := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j ↦ Real.toNNReal (L j))
  refine ⟨i, ?_⟩
  rw [maxBlockLip_def, hi, Real.coe_toNNReal (L i) (hL i)]

/-- Euclidean root-sum-of-squares block Lipschitz constant
$\bar L_g = (\sum_{i=1}^N L_i^2)^{1/2}$. -/
noncomputable def sumSqBlockLip {N : ℕ} (L : Fin N → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin N, (L i) ^ 2)

/-- Defining equation for `sumSqBlockLip`. -/
theorem sumSqBlockLip_def {N : ℕ} (L : Fin N → ℝ) :
    sumSqBlockLip L = Real.sqrt (∑ i : Fin N, (L i) ^ 2) := rfl

@[simp, grind =] theorem sumSqBlockLip_fin_zero (L : Fin 0 → ℝ) : sumSqBlockLip L = 0 := by
  simp [sumSqBlockLip_def]

@[simp, grind =] theorem sumSqBlockLip_zero {N : ℕ} : sumSqBlockLip (0 : Fin N → ℝ) = 0 := by
  simp [sumSqBlockLip_def]

/-- The root-sum-of-squares Lipschitz aggregate `sumSqBlockLip L` is always non-negative. -/
theorem sumSqBlockLip_nonneg {N : ℕ} (L : Fin N → ℝ) : 0 ≤ sumSqBlockLip L :=
  Real.sqrt_nonneg _

/-- Squaring `sumSqBlockLip L` recovers $\sum_{i=1}^N L_i^2$. -/
@[simp, grind =]
theorem sumSqBlockLip_sq {N : ℕ} (L : Fin N → ℝ) :
    (sumSqBlockLip L) ^ 2 = ∑ i : Fin N, (L i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (L i))

/-- Comparison $(\sum_{i=1}^N L_i^2)^{1/2} \le \sqrt{N}\,L_{\mathrm{blk}}$ for non-negative block
Lipschitz constants $L_i \ge 0$. -/
theorem sumSqBlockLip_le_sqrt_mul_maxBlockLip {N : ℕ} {L : Fin N → ℝ} (hL : ∀ i, 0 ≤ L i) :
    sumSqBlockLip L ≤ Real.sqrt (N : ℝ) * maxBlockLip L := by
  have hsum : ∑ i : Fin N, (L i) ^ 2 ≤ (N : ℝ) * (maxBlockLip L) ^ 2 := by
    calc
      ∑ i : Fin N, (L i) ^ 2 ≤ ∑ _i : Fin N, (maxBlockLip L) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hL i) (le_maxBlockLip hL i) 2
      _ = (N : ℝ) * (maxBlockLip L) ^ 2 := by simp
  calc
    sumSqBlockLip L ≤ Real.sqrt ((N : ℝ) * (maxBlockLip L) ^ 2) :=
      Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (N : ℝ) * Real.sqrt ((maxBlockLip L) ^ 2) :=
      Real.sqrt_mul (Nat.cast_nonneg N) _
    _ = Real.sqrt (N : ℝ) * maxBlockLip L := by
      rw [Real.sqrt_sq (maxBlockLip_nonneg L)]

/-! ### Small-gain and estimator $\ell_2$-gain factors -/

/-- Two-time-scale estimator--controller small-gain factor
$q_T = \sigma^T (1 + \sqrt{N}\,\eta\,L_{\mathrm{blk}})$. -/
noncomputable def smallGainFactor (N T : ℕ) (σ η L_blk : ℝ) : ℝ :=
  σ ^ T * (1 + Real.sqrt (N : ℝ) * η * L_blk)

/-- Defining equation for `smallGainFactor`. -/
theorem smallGainFactor_def (N T : ℕ) (σ η L_blk : ℝ) :
    smallGainFactor N T σ η L_blk = σ ^ T * (1 + Real.sqrt (N : ℝ) * η * L_blk) := rfl

@[simp, grind =] theorem smallGainFactor_zero_rounds (N : ℕ) (σ η L_blk : ℝ) :
    smallGainFactor N 0 σ η L_blk = 1 + Real.sqrt (N : ℝ) * η * L_blk := by
  simp [smallGainFactor_def]

@[simp, grind =] theorem smallGainFactor_zero_sigma (N : ℕ) {T : ℕ} (hT : 1 ≤ T) (η L_blk : ℝ) :
    smallGainFactor N T 0 η L_blk = 0 := by
  have hT0 : T ≠ 0 := by omega
  simp [smallGainFactor_def, zero_pow hT0]

/-- Non-negativity of `smallGainFactor` for $\sigma, \eta, L_{\mathrm{blk}} \ge 0$. -/
theorem smallGainFactor_nonneg (N T : ℕ) {σ η L_blk : ℝ} (hσ : 0 ≤ σ) (hη : 0 ≤ η)
    (hL : 0 ≤ L_blk) : 0 ≤ smallGainFactor N T σ η L_blk := by
  rw [smallGainFactor_def]
  have h1 : 0 ≤ σ ^ T := pow_nonneg hσ T
  have h2 : 0 ≤ Real.sqrt (N : ℝ) * η * L_blk :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hη) hL
  exact mul_nonneg h1 (by linarith)

/-- Lower bound $\sigma^T \le q_T$ whenever $\sigma, \eta, L_{\mathrm{blk}} \ge 0$. -/
theorem le_smallGainFactor (N T : ℕ) {σ η L_blk : ℝ} (hσ : 0 ≤ σ) (hη : 0 ≤ η)
    (hL : 0 ≤ L_blk) : σ ^ T ≤ smallGainFactor N T σ η L_blk := by
  rw [smallGainFactor_def]
  have h1 : 0 ≤ σ ^ T := pow_nonneg hσ T
  have h2 : 0 ≤ Real.sqrt (N : ℝ) * η * L_blk :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hη) hL
  nlinarith

/-- Estimator $\ell_2$-gain factor
$\Gamma_e(T, \nu) = (1 + \nu^{-1}) \frac{N \sigma^{2T}}{(1 - \sigma^T)^2}$. -/
noncomputable def estimatorL2Gain (N T : ℕ) (σ ν : ℝ) : ℝ :=
  (1 + ν⁻¹) * ((N : ℝ) * σ ^ (2 * T) / (1 - σ ^ T) ^ 2)

/-- Defining equation for `estimatorL2Gain`. -/
theorem estimatorL2Gain_def (N T : ℕ) (σ ν : ℝ) :
    estimatorL2Gain N T σ ν = (1 + ν⁻¹) * ((N : ℝ) * σ ^ (2 * T) / (1 - σ ^ T) ^ 2) := rfl

/-- Equivalent squared-contraction form
$\Gamma_e(T, \nu) = (1 + \nu^{-1}) \frac{N (\sigma^T)^2}{(1 - \sigma^T)^2}$. -/
theorem estimatorL2Gain_eq_pow_sq (N T : ℕ) (σ ν : ℝ) :
    estimatorL2Gain N T σ ν = (1 + ν⁻¹) * ((N : ℝ) * (σ ^ T) ^ 2 / (1 - σ ^ T) ^ 2) := by
  rw [estimatorL2Gain_def]; ring

@[simp, grind =] theorem estimatorL2Gain_zero_agents (T : ℕ) (σ ν : ℝ) :
    estimatorL2Gain 0 T σ ν = 0 := by simp [estimatorL2Gain_def]

/-- When $\sigma = 0$ and $T \ge 1$, the estimator $\ell_2$-gain vanishes identically. -/
@[simp, grind =]
theorem estimatorL2Gain_zero_sigma (N : ℕ) {T : ℕ} (hT : 1 ≤ T) (ν : ℝ) :
    estimatorL2Gain N T 0 ν = 0 := by
  have h2T : 2 * T ≠ 0 := by omega
  simp [estimatorL2Gain_def, zero_pow h2T]

/-- Non-negativity of `estimatorL2Gain` whenever $\nu \ge 0$. -/
theorem estimatorL2Gain_nonneg (N T : ℕ) (σ : ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    0 ≤ estimatorL2Gain N T σ ν := by
  rw [estimatorL2Gain_eq_pow_sq]
  have h1 : 0 ≤ 1 + ν⁻¹ := add_nonneg zero_le_one (inv_nonneg.mpr hν)
  have h2 : 0 ≤ (N : ℝ) * (σ ^ T) ^ 2 / (1 - σ ^ T) ^ 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _)) (sq_nonneg _)
  exact mul_nonneg h1 h2

/-! ### Lyapunov-descent constants and asymptotic pointwise absorption -/

/-- Gradient-mismatch Young-inequality error weight
$C_e = \frac{\varepsilon}{2} L_{\mathrm{blk}}^2$. -/
noncomputable def descentCe (ε L_blk : ℝ) : ℝ := (ε / 2) * L_blk ^ 2

/-- Defining equation for `descentCe`. -/
theorem descentCe_def (ε L_blk : ℝ) : descentCe ε L_blk = (ε / 2) * L_blk ^ 2 := rfl

@[simp, grind =] theorem descentCe_zero_left (L_blk : ℝ) : descentCe 0 L_blk = 0 := by
  simp [descentCe_def]

@[simp, grind =] theorem descentCe_zero_right (ε : ℝ) : descentCe ε 0 = 0 := by
  simp [descentCe_def]

/-- Non-negativity of `descentCe` for $\varepsilon \ge 0$. -/
theorem descentCe_nonneg {ε : ℝ} (hε : 0 ≤ ε) (L_blk : ℝ) : 0 ≤ descentCe ε L_blk :=
  mul_nonneg (div_nonneg hε zero_le_two) (sq_nonneg L_blk)

/-- Decision-step Young-inequality weight $C_u = \frac{1}{2\varepsilon}$. -/
noncomputable def descentCu (ε : ℝ) : ℝ := 1 / (2 * ε)

/-- Defining equation for `descentCu`. -/
theorem descentCu_def (ε : ℝ) : descentCu ε = 1 / (2 * ε) := rfl

@[simp, grind =] theorem descentCu_zero : descentCu 0 = 0 := by simp [descentCu_def]

/-- Strict positivity of `descentCu` for $\varepsilon > 0$. -/
theorem descentCu_pos {ε : ℝ} (hε : 0 < ε) : 0 < descentCu ε := by rw [descentCu_def]; positivity

/-- Non-negativity of `descentCu` for $\varepsilon \ge 0$. -/
theorem descentCu_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ descentCu ε := by rw [descentCu_def]; positivity

/-- Perturbed outer-step descent modulus
$\tilde c_u = \eta^{-1} - \frac{L_g}{2} - C_u - \frac{\kappa_s}{2}(1 + \tau^{-1}) N$. -/
noncomputable def descentTildeCu (N : ℕ) (η L_g ε τ κ_s : ℝ) : ℝ :=
  η⁻¹ - L_g / 2 - descentCu ε - (κ_s / 2) * (1 + τ⁻¹) * (N : ℝ)

/-- Defining equation for `descentTildeCu`. -/
theorem descentTildeCu_def (N : ℕ) (η L_g ε τ κ_s : ℝ) :
    descentTildeCu N η L_g ε τ κ_s =
      η⁻¹ - L_g / 2 - descentCu ε - (κ_s / 2) * (1 + τ⁻¹) * (N : ℝ) := rfl

/-- Characterization of strict positivity $\tilde c_u > 0$ in terms of $\eta^{-1}$. -/
@[simp, grind =] theorem descentTildeCu_pos_iff (N : ℕ) (η L_g ε τ κ_s : ℝ) :
    0 < descentTildeCu N η L_g ε τ κ_s ↔
      L_g / 2 + descentCu ε + (κ_s / 2) * (1 + τ⁻¹) * (N : ℝ) < η⁻¹ := by
  rw [descentTildeCu_def]; constructor <;> intro h <;> linarith

/-- Replica-step Lyapunov decrease modulus
$c_s = \frac{\kappa_s}{2} \frac{1 - \sigma^T}{1 + \sigma^T}$. -/
noncomputable def descentCs (T : ℕ) (σ κ_s : ℝ) : ℝ := (κ_s / 2) * ((1 - σ ^ T) / (1 + σ ^ T))

/-- Defining equation for `descentCs`. -/
theorem descentCs_def (T : ℕ) (σ κ_s : ℝ) :
    descentCs T σ κ_s = (κ_s / 2) * ((1 - σ ^ T) / (1 + σ ^ T)) := rfl

@[simp, grind =] theorem descentCs_zero_rounds (σ κ_s : ℝ) : descentCs 0 σ κ_s = 0 := by
  simp [descentCs_def]

@[simp, grind =] theorem descentCs_zero_sigma {T : ℕ} (hT : 1 ≤ T) (κ_s : ℝ) :
    descentCs T 0 κ_s = κ_s / 2 := by
  have hT0 : T ≠ 0 := by omega
  simp [descentCs_def, zero_pow hT0]

/-- Strict positivity of $c_s$ when $T \ge 1$, $0 \le \sigma < 1$, and $\kappa_s > 0$. -/
theorem descentCs_pos {T : ℕ} (hT : 1 ≤ T) {σ κ_s : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    (hκ : 0 < κ_s) : 0 < descentCs T σ κ_s := by
  rw [descentCs_def]
  have hT0 : T ≠ 0 := by omega
  have hpow0 : 0 ≤ σ ^ T := pow_nonneg hσ₀ T
  have hpow1 : σ ^ T < 1 := pow_lt_one₀ hσ₀ hσ₁ hT0
  exact mul_pos (half_pos hκ) (div_pos (by linarith) (by linarith))

/-- Non-negativity of $c_s$ when $0 \le \sigma \le 1$ and $\kappa_s \ge 0$. -/
theorem descentCs_nonneg (T : ℕ) {σ κ_s : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hκ : 0 ≤ κ_s) :
    0 ≤ descentCs T σ κ_s := by
  rw [descentCs_def]
  have hpow0 : 0 ≤ σ ^ T := pow_nonneg hσ₀ T
  have hpow1 : σ ^ T ≤ 1 := pow_le_one₀ hσ₀ hσ₁
  exact mul_nonneg (div_nonneg hκ zero_le_two) (div_nonneg (by linarith) (by linarith))

/-- Combined terminal-error perturbation coefficient
$\tilde C_e = C_e + \frac{\kappa_s \tau}{2}$. -/
noncomputable def descentTildeCe (ε L_blk τ κ_s : ℝ) : ℝ := descentCe ε L_blk + κ_s * τ / 2

/-- Defining equation for `descentTildeCe`. -/
theorem descentTildeCe_def (ε L_blk τ κ_s : ℝ) :
    descentTildeCe ε L_blk τ κ_s = descentCe ε L_blk + κ_s * τ / 2 := rfl

/-- Strict positivity of $\tilde C_e$ whenever $\varepsilon \ge 0$, $\tau > 0$, and
$\kappa_s > 0$. -/
theorem descentTildeCe_pos {ε : ℝ} (hε : 0 ≤ ε) (L_blk : ℝ) {τ κ_s : ℝ} (hτ : 0 < τ)
    (hκ : 0 < κ_s) : 0 < descentTildeCe ε L_blk τ κ_s := by
  rw [descentTildeCe_def]
  have h1 : 0 ≤ descentCe ε L_blk := descentCe_nonneg hε L_blk
  have h2 : 0 < κ_s * τ / 2 := half_pos (mul_pos hκ hτ)
  linarith

/-- Non-negativity of $\tilde C_e$ whenever $\varepsilon, \tau, \kappa_s \ge 0$. -/
theorem descentTildeCe_nonneg {ε : ℝ} (hε : 0 ≤ ε) (L_blk : ℝ) {τ κ_s : ℝ} (hτ : 0 ≤ τ)
    (hκ : 0 ≤ κ_s) : 0 ≤ descentTildeCe ε L_blk τ κ_s := by
  rw [descentTildeCe_def]
  exact add_nonneg (descentCe_nonneg hε L_blk) (div_nonneg (mul_nonneg hκ hτ) zero_le_two)

/-- Net replica-increment sufficient-decrease modulus
$c_s^+(T) = c_s - \tilde C_e \left(\frac{\sigma^T}{1 - \sigma^T}\right)^2$. -/
noncomputable def pointwiseCsPlus (T : ℕ) (σ ε L_blk τ κ_s : ℝ) : ℝ :=
  descentCs T σ κ_s - descentTildeCe ε L_blk τ κ_s * (σ ^ T / (1 - σ ^ T)) ^ 2

/-- Defining equation for `pointwiseCsPlus`. -/
theorem pointwiseCsPlus_def (T : ℕ) (σ ε L_blk τ κ_s : ℝ) :
    pointwiseCsPlus T σ ε L_blk τ κ_s =
      descentCs T σ κ_s - descentTildeCe ε L_blk τ κ_s * (σ ^ T / (1 - σ ^ T)) ^ 2 := rfl

@[simp, grind =] theorem pointwiseCsPlus_zero_sigma {T : ℕ} (hT : 1 ≤ T) (ε L_blk τ κ_s : ℝ) :
    pointwiseCsPlus T 0 ε L_blk τ κ_s = κ_s / 2 := by
  have hT0 : T ≠ 0 := by omega
  simp [pointwiseCsPlus_def, zero_pow hT0, hT]

/-- For fixed parameters and $0 \le \sigma < 1$, the pointwise sufficient-decrease modulus
$c_s^+(T)$ converges to $\kappa_s / 2$ as $T \to \infty$. -/
theorem tendsto_pointwiseCsPlus_atTop {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    (ε L_blk τ κ_s : ℝ) :
    Filter.Tendsto (fun T : ℕ ↦ pointwiseCsPlus T σ ε L_blk τ κ_s)
      Filter.atTop (nhds (κ_s / 2)) := by
  have hpow : Filter.Tendsto (fun T : ℕ ↦ σ ^ T) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hσ₀ hσ₁
  have hsub : Filter.Tendsto (fun T : ℕ ↦ 1 - σ ^ T) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hpow
  have hadd : Filter.Tendsto (fun T : ℕ ↦ 1 + σ ^ T) Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add hpow
  have hcs : Filter.Tendsto (fun T : ℕ ↦ descentCs T σ κ_s) Filter.atTop
      (nhds ((κ_s / 2) * ((1 - 0) / (1 + 0)))) :=
    tendsto_const_nhds.mul (hsub.div hadd (by norm_num))
  have hrat : Filter.Tendsto (fun T : ℕ ↦ σ ^ T / (1 - σ ^ T)) Filter.atTop (nhds (0 / (1 - 0))) :=
    hpow.div hsub (by norm_num)
  have hpen : Filter.Tendsto
      (fun T : ℕ ↦ descentTildeCe ε L_blk τ κ_s * (σ ^ T / (1 - σ ^ T)) ^ 2)
      Filter.atTop (nhds (descentTildeCe ε L_blk τ κ_s * (0 / (1 - 0)) ^ 2)) :=
    tendsto_const_nhds.mul (hrat.pow 2)
  have htot := hcs.sub hpen
  simpa [pointwiseCsPlus_def] using htot

/-- When $0 \le \sigma < 1$ and $\kappa_s > 0$, there exists an inner-round threshold $T_0 \ge 1$
such that $c_s^+(T) > 0$ for every $T \ge T_0$. -/
theorem eventually_pointwiseCsPlus_pos {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (ε L_blk τ : ℝ)
    {κ_s : ℝ} (hκ : 0 < κ_s) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, 0 < pointwiseCsPlus T σ ε L_blk τ κ_s := by
  have hlim := tendsto_pointwiseCsPlus_atTop hσ₀ hσ₁ ε L_blk τ κ_s
  have hev : ∀ᶠ T : ℕ in Filter.atTop, 0 < pointwiseCsPlus T σ ε L_blk τ κ_s :=
    hlim.eventually (Ioi_mem_nhds (half_pos hκ))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max 1 N₀, le_max_left 1 N₀, fun T hT ↦ hN₀ T ((le_max_right 1 N₀).trans hT)⟩

/-! ### Summed-absorption inner-round threshold -/

/-- Closed-form minimum inner-round budget $T_{\min}^{\mathrm{abs}}(\nu)$ ensuring the summed
absorption condition $\tilde C_e\,\Gamma_e(T, \nu) < \tilde c_u$. -/
noncomputable def minAbsorptionRounds (N : ℕ) (σ ν cTildeE cTildeU : ℝ) : ℕ :=
  if σ = 0 then 1
  else
    Nat.floor
      (Real.log (1 + Real.sqrt ((1 + ν⁻¹) * (N : ℝ) * cTildeE / cTildeU)) / Real.log (1 / σ)) + 1

/-- Defining equation for `minAbsorptionRounds`. -/
theorem minAbsorptionRounds_def (N : ℕ) (σ ν cTildeE cTildeU : ℝ) :
    minAbsorptionRounds N σ ν cTildeE cTildeU =
      if σ = 0 then 1
      else
        Nat.floor
          (Real.log (1 + Real.sqrt ((1 + ν⁻¹) * (N : ℝ) * cTildeE / cTildeU)) /
            Real.log (1 / σ)) + 1 := rfl

/-- The minimum absorption round budget is always at least one inner round. -/
theorem one_le_minAbsorptionRounds (N : ℕ) (σ ν cTildeE cTildeU : ℝ) :
    1 ≤ minAbsorptionRounds N σ ν cTildeE cTildeU := by
  rw [minAbsorptionRounds_def]; split_ifs <;> omega

/-- When $\sigma = 0$, a single inner round suffices for summed absorption. -/
@[simp, grind =] theorem minAbsorptionRounds_zero (N : ℕ) (ν cTildeE cTildeU : ℝ) :
    minAbsorptionRounds N 0 ν cTildeE cTildeU = 1 := by simp [minAbsorptionRounds_def]

private lemma absorptionLogRatio_pos {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    {ν cTildeE cTildeU : ℝ} (hν : 0 < ν) (hcE : 0 < cTildeE) (hcU : 0 < cTildeU) :
    0 < Real.log (1 + Real.sqrt ((1 + ν⁻¹) * (N : ℝ) * cTildeE / cTildeU)) /
      Real.log (1 / σ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1ν : 0 < 1 + ν⁻¹ := add_pos zero_lt_one (inv_pos.mpr hν)
  have hrad : 0 < (1 + ν⁻¹) * (N : ℝ) * cTildeE / cTildeU :=
    div_pos (mul_pos (mul_pos h1ν hN_pos) hcE) hcU
  have hnum : 0 < Real.log (1 + Real.sqrt ((1 + ν⁻¹) * (N : ℝ) * cTildeE / cTildeU)) :=
    Real.log_pos (by linarith [Real.sqrt_pos.mpr hrad])
  have hden : 0 < Real.log (1 / σ) := Real.log_pos (one_lt_one_div hσ₀ hσ₁)
  exact div_pos hnum hden

/-- For $N \ge 1$, $0 < \sigma < 1$, and positive gain/descent parameters, the logarithmic ratio
inside `minAbsorptionRounds` is strictly positive, so `Nat.floor` coincides with the integer floor
$\lfloor \cdot \rfloor$. -/
theorem coe_minAbsorptionRounds_of_pos {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    {ν cTildeE cTildeU : ℝ} (hν : 0 < ν) (hcE : 0 < cTildeE) (hcU : 0 < cTildeU) :
    (minAbsorptionRounds N σ ν cTildeE cTildeU : ℤ) =
      Int.floor
        (Real.log (1 + Real.sqrt ((1 + ν⁻¹) * (N : ℝ) * cTildeE / cTildeU)) /
          Real.log (1 / σ)) + 1 := by
  have hpos := absorptionLogRatio_pos hN hσ₀ hσ₁ hν hcE hcU
  simp only [minAbsorptionRounds_def, hσ₀.ne', ↓reduceIte]
  push_cast
  rw [Int.natCast_floor_eq_floor hpos.le]

/-- For $N \ge 1$, $0 \le \sigma < 1$, $\nu > 0$, $\tilde C_e > 0$, and $\tilde c_u > 0$, every
inner-round count $T \ge T_{\min}^{\mathrm{abs}}(\nu)$ satisfies the strict summed-absorption
inequality $\tilde C_e\,\Gamma_e(T, \nu) < \tilde c_u$. -/
theorem mul_estimatorL2Gain_lt_of_ge_minAbsorptionRounds {N : ℕ} (hN : 1 ≤ N) {σ : ℝ}
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) {ν cTildeE cTildeU : ℝ} (hν : 0 < ν) (hcE : 0 < cTildeE)
    (hcU : 0 < cTildeU) {T : ℕ} (hT : minAbsorptionRounds N σ ν cTildeE cTildeU ≤ T) :
    cTildeE * estimatorL2Gain N T σ ν < cTildeU := by
  by_cases hσ_eq : σ = 0
  · subst hσ_eq
    have hT1 : 1 ≤ T := by simpa [minAbsorptionRounds_zero] using hT
    simpa [estimatorL2Gain_zero_sigma N hT1 ν] using hcU
  · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ₀ (Ne.symm hσ_eq)
    set α := (1 + ν⁻¹) * (N : ℝ) * cTildeE / cTildeU
    set M := Real.sqrt α
    set r := Real.log (1 + M) / Real.log (1 / σ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have h1ν : 0 < 1 + ν⁻¹ := add_pos zero_lt_one (inv_pos.mpr hν)
    have hα_pos : 0 < α := div_pos (mul_pos (mul_pos h1ν hN_pos) hcE) hcU
    have hM_pos : 0 < M := Real.sqrt_pos.mpr hα_pos
    have hlog_den : 0 < Real.log (1 / σ) := Real.log_pos (one_lt_one_div hσ_pos hσ₁)
    have hT_floor : Nat.floor r + 1 ≤ T := by
      simpa [minAbsorptionRounds_def, hσ_eq, α, M, r] using hT
    have hr_lt_T : r < (T : ℝ) :=
      (Nat.lt_floor_add_one r).trans_le (by exact_mod_cast hT_floor)
    have hlog_lt : Real.log (1 + M) < Real.log ((1 / σ) ^ T) := by
      have hmul : Real.log (1 + M) < (T : ℝ) * Real.log (1 / σ) :=
        (div_lt_iff₀ hlog_den).mp hr_lt_T
      rwa [Real.log_pow]
    have hpow_pos : 0 < σ ^ T := pow_pos hσ_pos T
    have hinv_pow_pos : 0 < (1 / σ) ^ T := pow_pos (one_div_pos.mpr hσ_pos) T
    have h1M_lt : 1 + M < 1 / σ ^ T := by
      have hlt := (Real.log_lt_log_iff (by linarith) hinv_pow_pos).mp hlog_lt
      simpa [one_div_pow] using hlt
    have hM_mul_lt : M * σ ^ T < 1 - σ ^ T := by
      have hmul : (1 + M) * σ ^ T < 1 := (lt_div_iff₀ hpow_pos).mp (by simpa using h1M_lt)
      linarith
    have hsub_pos : 0 < 1 - σ ^ T := by
      have h0 : 0 < M * σ ^ T := mul_pos hM_pos hpow_pos
      linarith
    have hsq_lt : M ^ 2 * (σ ^ T) ^ 2 < (1 - σ ^ T) ^ 2 := by
      have hpow2 :=
        pow_lt_pow_left₀ hM_mul_lt (mul_nonneg hM_pos.le hpow_pos.le) (by norm_num : 2 ≠ 0)
      simpa [mul_pow] using hpow2
    have hM_sq : M ^ 2 = α := Real.sq_sqrt hα_pos.le
    rw [hM_sq] at hsq_lt
    have hdiv_lt : α * ((σ ^ T) ^ 2 / (1 - σ ^ T) ^ 2) < 1 := by
      rw [← mul_div_assoc]
      exact (div_lt_one (sq_pos_of_pos hsub_pos)).mpr hsq_lt
    have hfinal : cTildeU * (α * ((σ ^ T) ^ 2 / (1 - σ ^ T) ^ 2)) < cTildeU := by
      simpa using mul_lt_mul_of_pos_left hdiv_lt hcU
    have heq :
        cTildeU * (α * ((σ ^ T) ^ 2 / (1 - σ ^ T) ^ 2)) =
          cTildeE * estimatorL2Gain N T σ ν := by
      rw [estimatorL2Gain_eq_pow_sq]
      dsimp [α]
      have hcU0 : cTildeU ≠ 0 := hcU.ne'
      field_simp
    rwa [heq] at hfinal

/-! ### Discrete contractive recurrences, guarded `limsup`, and finite-horizon tracking -/

/-- Unrolling a scalar affine inequality $x_{k+1} \le a x_k + d_k$ with $a \ge 0$ yields
$x_k \le a^k x_0 + \sum_{j=0}^{k-1} a^{k-1-j} d_j$ for every $k \in \mathbb{N}$. -/
theorem affine_recurrence_unroll {a : ℝ} (ha : 0 ≤ a) {x d : ℕ → ℝ}
    (hrec : ∀ k, x (k + 1) ≤ a * x k + d k) (k : ℕ) :
    x k ≤ a ^ k * x 0 + ∑ j ∈ Finset.range k, a ^ (k - 1 - j) * d j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep :
        x (k + 1) ≤ a * (a ^ k * x 0 + ∑ j ∈ Finset.range k, a ^ (k - 1 - j) * d j) + d k :=
      (hrec k).trans (add_le_add_left (mul_le_mul_of_nonneg_left ih ha) (d k))
    have hsum :
        ∑ j ∈ Finset.range (k + 1), a ^ (k + 1 - 1 - j) * d j =
          a * (∑ j ∈ Finset.range k, a ^ (k - 1 - j) * d j) + d k := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hexp : k + 1 - 1 - j = k - 1 - j + 1 := by omega
        rw [hexp, pow_succ']
        ring
      · simp
    calc
      x (k + 1) ≤ a * (a ^ k * x 0 + ∑ j ∈ Finset.range k, a ^ (k - 1 - j) * d j) + d k := hstep
      _ = a ^ (k + 1) * x 0 + (a * (∑ j ∈ Finset.range k, a ^ (k - 1 - j) * d j) + d k) := by
        rw [pow_succ']
        ring
      _ = a ^ (k + 1) * x 0 + ∑ j ∈ Finset.range (k + 1), a ^ (k + 1 - 1 - j) * d j := by
        rw [hsum]

/-- Finite-step geometric bound $x_k \le a^k x_0 + B \frac{1 - a^k}{1 - a}$ for a contractive
affine recurrence $x_{k+1} \le a x_k + B$ with $0 \le a < 1$. -/
theorem affine_recurrence_const_bound {a B : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {x : ℕ → ℝ}
    (hrec : ∀ k, x (k + 1) ≤ a * x k + B) (k : ℕ) :
    x k ≤ a ^ k * x 0 + B * (1 - a ^ k) / (1 - a) := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha₁.ne'
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      x (k + 1) ≤ a * x k + B := hrec k
      _ ≤ a * (a ^ k * x 0 + B * (1 - a ^ k) / (1 - a)) + B :=
        add_le_add_left (mul_le_mul_of_nonneg_left ih ha₀) B
      _ = a ^ (k + 1) * x 0 + B * (1 - a ^ (k + 1)) / (1 - a) := by
        field_simp
        ring

/-- Scaled companion bound for a non-negative sequence $y_k \le c x_k$ driven by a non-negative
contractive affine recurrence $x_{k+1} \le a x_k + B$ ($0 \le a < 1$, $B \ge 0$, $c \ge 0$),
establishing the finite-step bound, explicit upper and lower filter boundedness along `atTop`, and
$\limsup_{k \to \infty} y_k \le \frac{c B}{1 - a}$. -/
theorem affine_recurrence_scaled_bound_and_limsup {a B c : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    (hB : 0 ≤ B) (hc : 0 ≤ c) {x y : ℕ → ℝ} (hx₀ : ∀ k, 0 ≤ x k)
    (hrec : ∀ k, x (k + 1) ≤ a * x k + B) (hy₀ : ∀ k, 0 ≤ y k) (hyx : ∀ k, y k ≤ c * x k) :
    (∀ k, y k ≤ c * a ^ k * x 0 + c * B * (1 - a ^ k) / (1 - a)) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop y ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop y ∧
      Filter.limsup y Filter.atTop ≤ c * B / (1 - a) := by
  have hfin : ∀ k, y k ≤ c * a ^ k * x 0 + c * B * (1 - a ^ k) / (1 - a) := by
    intro k
    calc
      y k ≤ c * x k := hyx k
      _ ≤ c * (a ^ k * x 0 + B * (1 - a ^ k) / (1 - a)) :=
        mul_le_mul_of_nonneg_left (affine_recurrence_const_bound ha₀ ha₁ hrec k) hc
      _ = c * a ^ k * x 0 + c * B * (1 - a ^ k) / (1 - a) := by ring
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha₁
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop y := by
    refine Filter.isBoundedUnder_of ⟨c * x 0 + c * B / (1 - a), fun k ↦ ?_⟩
    have hpow_le : a ^ k ≤ 1 := pow_le_one₀ ha₀ ha₁.le
    have hpow_nonneg : 0 ≤ a ^ k := pow_nonneg ha₀ k
    have ht1 : c * a ^ k * x 0 ≤ c * 1 * x 0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hc) (hx₀ 0)
    have ht2 : c * B * (1 - a ^ k) / (1 - a) ≤ c * B * 1 / (1 - a) := by
      refine div_le_div_of_nonneg_right ?_ h1a_pos.le
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc hB)
    simp only [mul_one] at ht1 ht2
    linarith [hfin k]
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop y :=
    Filter.isBoundedUnder_of ⟨0, hy₀⟩
  let u : ℕ → ℝ := fun k ↦ c * a ^ k * x 0 + c * B * (1 - a ^ k) / (1 - a)
  have hpow_lim : Filter.Tendsto (fun k : ℕ ↦ a ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ha₀ ha₁
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds (c * B / (1 - a))) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ c * a ^ k * x 0) Filter.atTop (nhds (c * 0 * x 0)) :=
      (tendsto_const_nhds.mul hpow_lim).mul tendsto_const_nhds
    have h2 : Filter.Tendsto (fun k : ℕ ↦ c * B * (1 - a ^ k) / (1 - a)) Filter.atTop
        (nhds (c * B * (1 - 0) / (1 - a))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow_lim)).div_const (1 - a)
    simpa [u] using h1.add h2
  have hlimsup : Filter.limsup y Filter.atTop ≤ c * B / (1 - a) := by
    calc
      Filter.limsup y Filter.atTop ≤ Filter.limsup u Filter.atTop :=
        Filter.limsup_le_limsup (Filter.Eventually.of_forall hfin)
          hbdd_ge.isCobounded_le hu_lim.isBoundedUnder_le
      _ = c * B / (1 - a) := hu_lim.limsup_eq
  exact ⟨hfin, hbdd_le, hbdd_ge, hlimsup⟩

/-- Finite-step bound, explicit upper and lower filter boundedness along `atTop`, and asymptotic
tracking bound $\limsup_{k \to \infty} x_k \le \frac{B}{1 - a}$ for a non-negative contractive
affine recurrence $x_{k+1} \le a x_k + B$ ($0 \le a < 1$, $B \ge 0$). -/
theorem affine_recurrence_const_bound_and_limsup {a B : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    (hB : 0 ≤ B) {x : ℕ → ℝ} (hx₀ : ∀ k, 0 ≤ x k) (hrec : ∀ k, x (k + 1) ≤ a * x k + B) :
    (∀ k, x k ≤ a ^ k * x 0 + B * (1 - a ^ k) / (1 - a)) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop x ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop x ∧
      Filter.limsup x Filter.atTop ≤ B / (1 - a) := by
  have h := affine_recurrence_scaled_bound_and_limsup ha₀ ha₁ hB zero_le_one hx₀ hrec hx₀
    (fun k ↦ by simp)
  simpa using h

/-- Self-consistent two-time-scale small-gain recurrence and guarded `limsup` bounds for initial
and terminal inner-loop error sequences satisfying $e_0(k+1) \le \sigma^T e_0(k) + \sqrt{N}\,du(k)$,
$e_T(k) \le \sigma^T e_0(k)$, and $du(k) \le \eta (G_{\max} + L_{\mathrm{blk}} e_T(k))$ under
$q_T < 1$. -/
theorem smallGainFactor_recurrence_bound_and_limsup {N T : ℕ} {σ η L_blk G_max : ℝ}
    (hσ : 0 ≤ σ) (hη : 0 ≤ η) (hL : 0 ≤ L_blk) (hG : 0 ≤ G_max)
    (hq : smallGainFactor N T σ η L_blk < 1) {e0 eT du : ℕ → ℝ}
    (he0 : ∀ k, 0 ≤ e0 k) (heT : ∀ k, 0 ≤ eT k)
    (hrec : ∀ k, e0 (k + 1) ≤ σ ^ T * e0 k + Real.sqrt (N : ℝ) * du k)
    (hT_le : ∀ k, eT k ≤ σ ^ T * e0 k)
    (hdu : ∀ k, du k ≤ η * (G_max + L_blk * eT k)) :
    (∀ k, e0 (k + 1) ≤ smallGainFactor N T σ η L_blk * e0 k + Real.sqrt (N : ℝ) * η * G_max) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop e0 ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop e0 ∧
      Filter.limsup e0 Filter.atTop ≤
        Real.sqrt (N : ℝ) * η * G_max / (1 - smallGainFactor N T σ η L_blk) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop eT ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop eT ∧
      Filter.limsup eT Filter.atTop ≤
        Real.sqrt (N : ℝ) * η * G_max * σ ^ T / (1 - smallGainFactor N T σ η L_blk) := by
  have hstep :
      ∀ k, e0 (k + 1) ≤ smallGainFactor N T σ η L_blk * e0 k + Real.sqrt (N : ℝ) * η * G_max := by
    intro k
    have h1 : du k ≤ η * (G_max + L_blk * (σ ^ T * e0 k)) :=
      (hdu k).trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left (hT_le k) hL) G_max) hη)
    have h2 : Real.sqrt (N : ℝ) * du k ≤
        Real.sqrt (N : ℝ) * (η * (G_max + L_blk * (σ ^ T * e0 k))) :=
      mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    calc
      e0 (k + 1) ≤ σ ^ T * e0 k + Real.sqrt (N : ℝ) * du k := hrec k
      _ ≤ σ ^ T * e0 k + Real.sqrt (N : ℝ) * (η * (G_max + L_blk * (σ ^ T * e0 k))) :=
        add_le_add_right h2 _
      _ = smallGainFactor N T σ η L_blk * e0 k + Real.sqrt (N : ℝ) * η * G_max := by
        rw [smallGainFactor_def]
        ring
  have hq0 : 0 ≤ smallGainFactor N T σ η L_blk := smallGainFactor_nonneg N T hσ hη hL
  have hB0 : 0 ≤ Real.sqrt (N : ℝ) * η * G_max :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hη) hG
  obtain ⟨_, he0_le, he0_ge, he0_ls⟩ :=
    affine_recurrence_const_bound_and_limsup hq0 hq hB0 he0 hstep
  obtain ⟨_, heT_le, heT_ge, heT_ls⟩ :=
    affine_recurrence_scaled_bound_and_limsup hq0 hq hB0 (pow_nonneg hσ T) he0 hstep heT hT_le
  refine ⟨hstep, he0_le, he0_ge, he0_ls, heT_le, heT_ge, ?_⟩
  calc
    Filter.limsup eT Filter.atTop ≤
        σ ^ T * (Real.sqrt (N : ℝ) * η * G_max) / (1 - smallGainFactor N T σ η L_blk) := heT_ls
    _ = Real.sqrt (N : ℝ) * η * G_max * σ ^ T / (1 - smallGainFactor N T σ η L_blk) := by ring

private lemma sum_range_pow_succ_le {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (n : ℕ) :
    ∑ m ∈ Finset.range n, a ^ (m + 1) ≤ a / (1 - a) := by
  have hid : (1 - a) * ∑ m ∈ Finset.range n, a ^ (m + 1) = a * (1 - a ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have h1a : 0 < 1 - a := sub_pos.mpr ha₁
  rw [le_div_iff₀ h1a, mul_comm]
  rw [hid]
  have hpow : 0 ≤ a ^ n := pow_nonneg ha₀ n
  nlinarith

private lemma sum_range_pow_sub_le {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, a ^ (k - j) ≤ a / (1 - a) := by
  have hbij : ∑ j ∈ Finset.range k, a ^ (k - j) = ∑ m ∈ Finset.range k, a ^ (m + 1) := by
    refine Finset.sum_bij (fun j _ ↦ k - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_range] at hj₁ hj₂
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨k - 1 - m, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      have hexp : k - j = k - 1 - j + 1 := by omega
      rw [hexp]
  rw [hbij]
  exact sum_range_pow_succ_le ha₀ ha₁ k

/-- Finite-horizon tracking estimate starting from zero initial error $x_0 = 0$: if
$x_{k+1} \le a x_k + s\,du_k$ and $y_k \le a x_k$ with $0 \le a < 1$, $s \ge 0$, and
$du_j \le \bar\Delta$ ($\bar\Delta \ge 0$) for all $j < K$, then for every $k < K$,
$y_k \le s \sum_{j=0}^{k-1} a^{k-j} du_j \le \frac{s a}{1 - a} \bar\Delta$. -/
theorem finite_horizon_tracking_of_zero_init {a s barDelta : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    (hs : 0 ≤ s) (hDelta : 0 ≤ barDelta) {x y du : ℕ → ℝ} (hx0 : x 0 = 0)
    (hrec : ∀ k, x (k + 1) ≤ a * x k + s * du k) (hyx : ∀ k, y k ≤ a * x k)
    {K : ℕ} (hdu_le : ∀ j < K, du j ≤ barDelta) {k : ℕ} (hk : k < K) :
    y k ≤ s * (∑ j ∈ Finset.range k, a ^ (k - j) * du j) ∧
      y k ≤ (s * a / (1 - a)) * barDelta := by
  have hunroll := affine_recurrence_unroll ha₀ hrec k
  rw [hx0, mul_zero, zero_add] at hunroll
  have hconv : y k ≤ s * (∑ j ∈ Finset.range k, a ^ (k - j) * du j) := by
    calc
      y k ≤ a * x k := hyx k
      _ ≤ a * ∑ j ∈ Finset.range k, a ^ (k - 1 - j) * (s * du j) :=
        mul_le_mul_of_nonneg_left hunroll ha₀
      _ = s * ∑ j ∈ Finset.range k, a ^ (k - j) * du j := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hexp : k - j = k - 1 - j + 1 := by omega
        rw [hexp, pow_succ']
        ring
  refine ⟨hconv, ?_⟩
  have hsum_le :
      ∑ j ∈ Finset.range k, a ^ (k - j) * du j ≤
        (∑ j ∈ Finset.range k, a ^ (k - j)) * barDelta := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjK : j < K := (Finset.mem_range.mp hj).trans hk
    exact mul_le_mul_of_nonneg_left (hdu_le j hjK) (pow_nonneg ha₀ _)
  calc
    y k ≤ s * (∑ j ∈ Finset.range k, a ^ (k - j) * du j) := hconv
    _ ≤ s * ((∑ j ∈ Finset.range k, a ^ (k - j)) * barDelta) :=
      mul_le_mul_of_nonneg_left hsum_le hs
    _ ≤ s * ((a / (1 - a)) * barDelta) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (sum_range_pow_sub_le ha₀ ha₁ k) hDelta) hs
    _ = (s * a / (1 - a)) * barDelta := by ring

/-! ### Causal geometric convolution and estimator $\ell_2$-gain -/

private lemma sum_filter_lt_pow_sub_le {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {K j : ℕ}
    (hj : j < K) :
    ∑ k ∈ (Finset.range K).filter (j < ·), a ^ (k - j) ≤ a / (1 - a) := by
  have hbij :
      ∑ k ∈ (Finset.range K).filter (j < ·), a ^ (k - j) =
        ∑ m ∈ Finset.range (K - 1 - j), a ^ (m + 1) := by
    refine Finset.sum_bij (fun k _ ↦ k - j - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨j + 1 + m, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_range]
      omega
    · intro k hk
      rw [Finset.mem_filter] at hk
      have hexp : k - j = k - j - 1 + 1 := by omega
      exact congrArg (a ^ ·) hexp
  rw [hbij]
  exact sum_range_pow_succ_le ha₀ ha₁ (K - 1 - j)

/-- Finite-horizon Young $\ell_1 * \ell_2 \to \ell_2$ bound for the strictly causal geometric
convolution kernel $h_\ell = a^\ell$ ($\ell \ge 1$) with $0 \le a < 1$:
$\sum_{k=0}^{K-1} (\sum_{j=0}^{k-1} a^{k-j} d_j)^2 \le (\frac{a}{1-a})^2 \sum_{k=0}^{K-1} d_k^2$. -/
theorem sum_sq_causal_geom_conv_le {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (d : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (∑ j ∈ Finset.range k, a ^ (k - j) * d j) ^ 2 ≤
      (a / (1 - a)) ^ 2 * ∑ k ∈ Finset.range K, (d k) ^ 2 := by
  have hcs : ∀ k,
      (∑ j ∈ Finset.range k, a ^ (k - j) * d j) ^ 2 ≤
        (a / (1 - a)) * ∑ j ∈ Finset.range k, a ^ (k - j) * (d j) ^ 2 := by
    intro k
    have hsplit :
        ∑ j ∈ Finset.range k, a ^ (k - j) * d j =
          ∑ j ∈ Finset.range k,
            Real.sqrt (a ^ (k - j)) * (Real.sqrt (a ^ (k - j)) * d j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg ha₀ _)]
    rw [hsplit]
    calc
      (∑ j ∈ Finset.range k,
          Real.sqrt (a ^ (k - j)) * (Real.sqrt (a ^ (k - j)) * d j)) ^ 2 ≤
        (∑ j ∈ Finset.range k, (Real.sqrt (a ^ (k - j))) ^ 2) *
          ∑ j ∈ Finset.range k, (Real.sqrt (a ^ (k - j)) * d j) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ j ∈ Finset.range k, a ^ (k - j)) *
            ∑ j ∈ Finset.range k, a ^ (k - j) * (d j) ^ 2 := by
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (pow_nonneg ha₀ _)
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (pow_nonneg ha₀ _)]
      _ ≤ (a / (1 - a)) * ∑ j ∈ Finset.range k, a ^ (k - j) * (d j) ^ 2 := by
        refine mul_le_mul_of_nonneg_right (sum_range_pow_sub_le ha₀ ha₁ k) ?_
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg ha₀ _) (sq_nonneg _)
  have hswap :
      ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range k, a ^ (k - j) * (d j) ^ 2 =
        ∑ j ∈ Finset.range K,
          (d j) ^ 2 * ∑ k ∈ (Finset.range K).filter (j < ·), a ^ (k - j) := by
    have hlhs :
        ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range k, a ^ (k - j) * (d j) ^ 2 =
          ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range K,
            if j < k then a ^ (k - j) * (d j) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_range, Finset.mem_filter]
      have hkK : k < K := Finset.mem_range.mp hk
      omega
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h1a_nonneg : 0 ≤ a / (1 - a) := div_nonneg ha₀ (sub_pos.mpr ha₁).le
  calc
    ∑ k ∈ Finset.range K, (∑ j ∈ Finset.range k, a ^ (k - j) * d j) ^ 2 ≤
        ∑ k ∈ Finset.range K,
          (a / (1 - a)) * ∑ j ∈ Finset.range k, a ^ (k - j) * (d j) ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ hcs k
    _ = (a / (1 - a)) *
          ∑ j ∈ Finset.range K,
            (d j) ^ 2 * ∑ k ∈ (Finset.range K).filter (j < ·), a ^ (k - j) := by
      rw [← Finset.mul_sum, hswap]
    _ ≤ (a / (1 - a)) * ∑ j ∈ Finset.range K, (d j) ^ 2 * (a / (1 - a)) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) h1a_nonneg
      exact mul_le_mul_of_nonneg_left
        (sum_filter_lt_pow_sub_le ha₀ ha₁ (Finset.mem_range.mp hj)) (sq_nonneg _)
    _ = (a / (1 - a)) ^ 2 * ∑ k ∈ Finset.range K, (d k) ^ 2 := by
      rw [← Finset.sum_mul]
      ring

private lemma add_sq_le_one_add_mul_sq {ν : ℝ} (hν : 0 < ν) (u v : ℝ) :
    (u + v) ^ 2 ≤ (1 + ν) * u ^ 2 + (1 + ν⁻¹) * v ^ 2 := by
  have hν0 : ν ≠ 0 := hν.ne'
  have hdiff :
      ν * ((1 + ν) * u ^ 2 + (1 + ν⁻¹) * v ^ 2 - (u + v) ^ 2) = (ν * u - v) ^ 2 := by
    field_simp
    ring
  nlinarith [sq_nonneg (ν * u - v), hdiff]

private lemma sum_range_pow_two_mul_succ_le {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, (a ^ (k + 1)) ^ 2 ≤ a ^ 2 / (1 - a ^ 2) := by
  have ha2_0 : 0 ≤ a ^ 2 := sq_nonneg a
  have ha2_1 : a ^ 2 < 1 := by nlinarith
  have heq : ∑ k ∈ Finset.range K, (a ^ (k + 1)) ^ 2 = ∑ k ∈ Finset.range K, (a ^ 2) ^ (k + 1) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]
  exact sum_range_pow_succ_le ha2_0 ha2_1 K

/-- Estimator $\ell_2$-gain theorem: if $0 \le \sigma < 1$, $T \ge 1$, $\nu > 0$, $e_T(k) \ge 0$,
$e_0(k+1) \le \sigma^T e_0(k) + \sqrt{N}\,du(k)$, and $e_T(k) \le \sigma^T e_0(k)$ for all $k$,
then for every horizon $K \in \mathbb{N}$,
$\sum_{k=0}^{K-1} e_T(k)^2 \le (1 + \nu)\frac{\sigma^{2T}}{1 - \sigma^{2T}} e_0(0)^2 +
\Gamma_e(T, \nu) \sum_{k=0}^{K-1} du(k)^2$. -/
theorem sum_sq_le_estimatorL2Gain {N T : ℕ} (hT : 1 ≤ T) {σ ν : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    (hν : 0 < ν) {e0 eT du : ℕ → ℝ} (heT : ∀ k, 0 ≤ eT k)
    (hrec : ∀ k, e0 (k + 1) ≤ σ ^ T * e0 k + Real.sqrt (N : ℝ) * du k)
    (hT_le : ∀ k, eT k ≤ σ ^ T * e0 k) (K : ℕ) :
    ∑ k ∈ Finset.range K, (eT k) ^ 2 ≤
      (1 + ν) * (σ ^ (2 * T) / (1 - σ ^ (2 * T))) * (e0 0) ^ 2 +
        estimatorL2Gain N T σ ν * ∑ k ∈ Finset.range K, (du k) ^ 2 := by
  set a := σ ^ T
  set d : ℕ → ℝ := fun j ↦ Real.sqrt (N : ℝ) * du j
  have hT0 : T ≠ 0 := by omega
  have ha₀ : 0 ≤ a := pow_nonneg hσ₀ T
  have ha₁ : a < 1 := pow_lt_one₀ hσ₀ hσ₁ hT0
  have ha_sq : a ^ 2 = σ ^ (2 * T) := by
    dsimp [a]
    ring
  have hpt : ∀ k,
      (eT k) ^ 2 ≤
        (1 + ν) * ((a ^ (k + 1)) ^ 2 * (e0 0) ^ 2) +
          (1 + ν⁻¹) * (∑ j ∈ Finset.range k, a ^ (k - j) * d j) ^ 2 := by
    intro k
    have hunroll := affine_recurrence_unroll ha₀ hrec k
    have heT_upper : eT k ≤ a ^ (k + 1) * e0 0 + ∑ j ∈ Finset.range k, a ^ (k - j) * d j := by
      calc
        eT k ≤ a * e0 k := hT_le k
        _ ≤ a * (a ^ k * e0 0 + ∑ j ∈ Finset.range k, a ^ (k - 1 - j) * d j) :=
          mul_le_mul_of_nonneg_left hunroll ha₀
        _ = a ^ (k + 1) * e0 0 + ∑ j ∈ Finset.range k, a ^ (k - j) * d j := by
          rw [mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j < k := Finset.mem_range.mp hj
          have hexp : k - j = k - 1 - j + 1 := by omega
          rw [hexp, pow_succ']
          ring
    calc
      (eT k) ^ 2 ≤ (a ^ (k + 1) * e0 0 + ∑ j ∈ Finset.range k, a ^ (k - j) * d j) ^ 2 :=
        pow_le_pow_left₀ (heT k) heT_upper 2
      _ ≤ (1 + ν) * (a ^ (k + 1) * e0 0) ^ 2 +
            (1 + ν⁻¹) * (∑ j ∈ Finset.range k, a ^ (k - j) * d j) ^ 2 :=
        add_sq_le_one_add_mul_sq hν _ _
      _ = (1 + ν) * ((a ^ (k + 1)) ^ 2 * (e0 0) ^ 2) +
            (1 + ν⁻¹) * (∑ j ∈ Finset.range k, a ^ (k - j) * d j) ^ 2 := by
        ring
  have h1ν : 0 ≤ 1 + ν := by linarith
  have h1ν_inv : 0 ≤ 1 + ν⁻¹ := add_nonneg zero_le_one (inv_nonneg.mpr hν.le)
  have hterm1 :
      ∑ k ∈ Finset.range K, (1 + ν) * ((a ^ (k + 1)) ^ 2 * (e0 0) ^ 2) ≤
        (1 + ν) * (σ ^ (2 * T) / (1 - σ ^ (2 * T))) * (e0 0) ^ 2 := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← ha_sq]
    have hgeom := sum_range_pow_two_mul_succ_le ha₀ ha₁ K
    calc
      (1 + ν) * ((∑ k ∈ Finset.range K, (a ^ (k + 1)) ^ 2) * (e0 0) ^ 2) ≤
          (1 + ν) * ((a ^ 2 / (1 - a ^ 2)) * (e0 0) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom (sq_nonneg _)) h1ν
      _ = (1 + ν) * (a ^ 2 / (1 - a ^ 2)) * (e0 0) ^ 2 := by ring
  have hd_sq : ∑ k ∈ Finset.range K, (d k) ^ 2 = (N : ℝ) * ∑ k ∈ Finset.range K, (du k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [d]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hterm2 :
      ∑ k ∈ Finset.range K, (1 + ν⁻¹) * (∑ j ∈ Finset.range k, a ^ (k - j) * d j) ^ 2 ≤
        estimatorL2Gain N T σ ν * ∑ k ∈ Finset.range K, (du k) ^ 2 := by
    rw [← Finset.mul_sum]
    have hconv := sum_sq_causal_geom_conv_le ha₀ ha₁ d K
    calc
      (1 + ν⁻¹) * ∑ k ∈ Finset.range K, (∑ j ∈ Finset.range k, a ^ (k - j) * d j) ^ 2 ≤
          (1 + ν⁻¹) * ((a / (1 - a)) ^ 2 * ∑ k ∈ Finset.range K, (d k) ^ 2) :=
        mul_le_mul_of_nonneg_left hconv h1ν_inv
      _ = estimatorL2Gain N T σ ν * ∑ k ∈ Finset.range K, (du k) ^ 2 := by
        rw [div_pow, hd_sq, estimatorL2Gain_eq_pow_sq]
        dsimp [a]
        ring
  calc
    ∑ k ∈ Finset.range K, (eT k) ^ 2 ≤
        ∑ k ∈ Finset.range K,
          ((1 + ν) * ((a ^ (k + 1)) ^ 2 * (e0 0) ^ 2) +
            (1 + ν⁻¹) * (∑ j ∈ Finset.range k, a ^ (k - j) * d j) ^ 2) :=
      Finset.sum_le_sum fun k _ ↦ hpt k
    _ = (∑ k ∈ Finset.range K, (1 + ν) * ((a ^ (k + 1)) ^ 2 * (e0 0) ^ 2)) +
          ∑ k ∈ Finset.range K, (1 + ν⁻¹) * (∑ j ∈ Finset.range k, a ^ (k - j) * d j) ^ 2 :=
      Finset.sum_add_distrib
    _ ≤ (1 + ν) * (σ ^ (2 * T) / (1 - σ ^ (2 * T))) * (e0 0) ^ 2 +
          estimatorL2Gain N T σ ν * ∑ k ∈ Finset.range K, (du k) ^ 2 :=
      add_le_add hterm1 hterm2

/-- Telescoping summed-absorption bound combining one-step perturbed Lyapunov descent
$\psi_{k+1} \le \psi_k - \tilde c_u\,du_k^2 - c_s\,ds_k^2 + \tilde C_e\,e_T(k)^2$ over
$k = 0, \dots, K - 1$ with the estimator $\ell_2$-gain bound. -/
theorem sum_perturbed_descent_le_of_estimatorL2Gain {N T : ℕ} (hT : 1 ≤ T) {σ ν : ℝ}
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hν : 0 < ν) {cTildeU cs cTildeE : ℝ} (hcE : 0 ≤ cTildeE)
    {psi du ds e0 eT : ℕ → ℝ} (heT : ∀ k, 0 ≤ eT k)
    (hrec : ∀ k, e0 (k + 1) ≤ σ ^ T * e0 k + Real.sqrt (N : ℝ) * du k)
    (hT_le : ∀ k, eT k ≤ σ ^ T * e0 k)
    (hdesc : ∀ k, psi (k + 1) ≤ psi k - cTildeU * (du k) ^ 2 - cs * (ds k) ^ 2 +
      cTildeE * (eT k) ^ 2)
    (K : ℕ) :
    ∑ k ∈ Finset.range K,
        ((cTildeU - cTildeE * estimatorL2Gain N T σ ν) * (du k) ^ 2 + cs * (ds k) ^ 2) ≤
      psi 0 - psi K + cTildeE * (1 + ν) * (σ ^ (2 * T) / (1 - σ ^ (2 * T))) * (e0 0) ^ 2 := by
  have htel :
      cTildeU * (∑ k ∈ Finset.range K, (du k) ^ 2) + cs * (∑ k ∈ Finset.range K, (ds k) ^ 2) ≤
        psi 0 - psi K + cTildeE * ∑ k ∈ Finset.range K, (eT k) ^ 2 := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [hdesc K]
  have hl2 := sum_sq_le_estimatorL2Gain hT hσ₀ hσ₁ hν heT hrec hT_le K
  have hl2_mul := mul_le_mul_of_nonneg_left hl2 hcE
  have hlhs :
      ∑ k ∈ Finset.range K,
          ((cTildeU - cTildeE * estimatorL2Gain N T σ ν) * (du k) ^ 2 + cs * (ds k) ^ 2) =
        (cTildeU - cTildeE * estimatorL2Gain N T σ ν) * (∑ k ∈ Finset.range K, (du k) ^ 2) +
          cs * ∑ k ∈ Finset.range K, (ds k) ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hlhs]
  linarith

end Papers.arxiv_2609_10201

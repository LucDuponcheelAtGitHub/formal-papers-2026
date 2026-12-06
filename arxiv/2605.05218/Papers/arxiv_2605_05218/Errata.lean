module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauri Kale, Rahul Vishwakarma, Holly
   Diamond, Ava Hedayatipour, Amin Rezaei, "Horizon-Constrained Rashomon Sets for Chaotic
   Forecasting", arXiv:2605.05218 (v1), https://arxiv.org/abs/2605.05218, DOI:
   https://doi.org/10.1063/5.0325059. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2605_05218.DecisionAlignment
public import Papers.arxiv_2605_05218.Defs
public import Papers.arxiv_2605_05218.LyapunovMetrics

/-!
# Formalization Notes Counterexamples

Compiling Lean 4 counterexamples on genuine mathematical carriers verifying discrepancies in the
compiled statements and proof steps of `main.tex` (`arXiv:2605.05218v1`). See
`README.md ## Formalization Notes` for full context and amended statements.

## Main declarations

- `Papers.arxiv_2605_05218.erratum_thm1_loss_diff_lower_bound`: symmetric-prediction witness
  showing that `|L_k(h₁) - L_k(h₂)| = 0` can occur with strictly positive $L^2$ prediction
  disagreement.
- `Papers.arxiv_2605_05218.erratum_thm1_finite_cardinality_decay`: universal lower bound
  `1 ≤ (rashomonFinset ...).card` for nonempty finite hypothesis pools, refuting exponential
  cardinality decay to zero.
- `Papers.arxiv_2605_05218.erratum_thm1_bounded_attractor_divergence`,
  `Papers.arxiv_2605_05218.erratum_thm1_bounded_attractor_witness`: saturation of expected
  disagreement on bounded state attractors `[0, 1]`, with an explicit tent-map trajectory witness.
- `Papers.arxiv_2605_05218.erratum_def2_extra_inv_K`: strict inequality
  `lyapunovRashomonRatioAvg < lyapunovRashomonRatio` exhibiting the `1 / K` factor mismatch.
- `Papers.arxiv_2605_05218.erratum_thm2_remainder_no_decay`,
  `Papers.arxiv_2605_05218.erratum_thm2_remainder_not_bigO`: `K`-independent positive lower
  bound on the remainder sum under `lyapunovNormWeight`, refuting `O(exp (-min mu 1 * lam * K))`
  decay as `K → ∞`.
- `Papers.arxiv_2605_05218.erratum_thm2_uniform_weights_when_p_uniform`,
  `Papers.arxiv_2605_05218.erratum_thm2_uniform_constant_lt_linear`: comparison between uniform
  and Lyapunov-weighted ratios under uniform horizon weights `p k = 1 / K`, plus asymptotic
  comparison of `K * w_1` against `K * lam * dt`.
- `Papers.arxiv_2605_05218.erratum_thm2_geometric_slow_decay_blowup`: exponential blowup of the
  weight ratio `geometricWeight K q K / lyapunovNormWeight K lam dt K` whenever
  `exp (-lam * dt) < q < 1`, showing that `q < 1` alone does not yield a `K`-independent constant.
- `Papers.arxiv_2605_05218.erratum_thm3_first_arg_lipschitz_discontinuity`: bilinear utility
  counterexample showing `|U_k(h₁) - U_k(h₂)|` can jump discontinuously across decision
  boundaries despite `u` being affine and `1`-Lipschitz in its first argument.
- `Papers.arxiv_2605_05218.erratum_thm3_intersection_misses_global_opt`: two-model counterexample
  showing that restricting search to `⋂_k R_{ε_k}^{(k)}` can exclude the global utility maximizer.

## Source correspondence

All items refer to compiled text before `\end{document}` in `main.tex` (`arXiv:2605.05218v1`);
see `README.md ## Formalization Notes`:

1. **Theorem 1 proof, eqs. `(20)`–`(21)`**: Claims `|L_k(h₁) - L_k(h₂)| ≥ c * E[‖Xhat₁ -
   Xhat₂‖^2]` for some `c > 0`. Counterexample: `erratum_thm1_loss_diff_lower_bound`. The valid
   quantity controlled below is excess loss relative to an optimal predictor `L_k(h) - L_k^*`,
   under an orthogonal or local-convexity assumption (`Contraction.lean`).
2. **Theorem 1, eqs. `(5)` and `(25)`**: States `|R_{ε_k}^{(k)}| ≤ |R_{ε_1}^{(1)}| *
   exp(-β * λ_max * k)` for discrete cardinalities over all `k` with `β > 0`. Because every
   nonempty finite hypothesis pool contains a minimizer at every horizon (`1 ≤ |R_{ε_k}^{(k)}|`),
   the bound fails at `k = 1` and for all sufficiently large `k`
   (`erratum_thm1_finite_cardinality_decay`).
3. **Theorem 1 proof, eqs. `(18)` and `(22)`**: Invokes `E[‖Xhat₁ - Xhat₂‖] = δ₀ exp(λ_max k)
   (1 + o(1))` as `k → ∞` without a pre-saturation cutoff horizon. On any bounded attractor such
   as `[0, 1]`, trajectory separation is uniformly bounded
   (`erratum_thm1_bounded_attractor_divergence` and `erratum_thm1_bounded_attractor_witness`).
4. **Definition 2, eq. `(7)` vs. Section 7.2, eq. `(30)`**: Eq. `(7)` includes an extra `1 / K`
   prefactor on normalized weights `w_k`, which differs from eq. `(30)` for `K ≥ 2` and positive
   ratios (`erratum_def2_extra_inv_K`).
5. **Theorem 2 proof, eqs. `(33)`–`(34)`**: Claims the residual `∑_{k=1}^K p_k exp(-μ λ_max k)`
   decays as `O(exp(-min(μ, 1) λ_max K))`. For `p_k = w_k`, the `k = 1` weight satisfies
   `w_1 ≥ 1 - exp(-λ_max Δt)`, giving a positive `K`-independent lower bound
   (`erratum_thm2_remainder_no_decay`, `erratum_thm2_remainder_not_bigO`).
6. **Theorem 2, eq. `(8)` and Section 7.2**: (a) When the horizon distribution is uniform
   (`p_k = 1 / K`), the uniform Rashomon ratio achieves constant `C = 1`, whereas any constant
   bounding `∑ p_k r_k` by `C * ρ_L` grows exponentially with `K`
   (`erratum_thm2_uniform_weights_when_p_uniform`); (b) when `p = w`, the exact sharp
   uniform-ratio constant `K * w_1` is strictly below `K * λ_max * Δt` for large `K`
   (`erratum_thm2_uniform_constant_lt_linear`); (c) geometric weights `p_k ∝ q^k` with
   `exp(-λ_max Δt) < q < 1` grow exponentially relative to `w_K`, so `q < 1` alone is
   insufficient for a `K`-independent bound `∑ p_k r_k ≤ C * ρ_L`
   (`erratum_thm2_geometric_slow_decay_blowup`).
7. **Theorem 3 proof, eq. `(36)`**: Claims `|U_k(h^*) - U_k(h_opt)| ≤ L_u ‖E[Xhat^{h^*}] -
   E[Xhat^{h_opt}]‖` assuming only convexity and `L_u`-Lipschitz continuity of `u(·, a)` in its
   first argument. Because `a^*(h)` depends discontinuously on the forecast distribution,
   arbitrarily close forecasts can trigger distinct actions with a constant realized-utility gap
   (`erratum_thm3_first_arg_lipschitz_discontinuity`).
8. **Algorithm 1 and Theorem 3 proof, eq. `(35)`**: Samples `S` from `⋂_{k=1}^K R_{ε_k}^{(k)}`
   while comparing against the global maximizer `h_opt` over `H`. Since optimal MSE and optimal
   downstream utility can diverge, `h_opt` need not belong to the joint Rashomon set
   (`erratum_thm3_intersection_misses_global_opt`).
-/

public section

namespace Papers.arxiv_2605_05218

open MeasureTheory
open scoped NNReal

/-! ### Theorem 1 Counterexamples -/

/-- Counterexample showing that two distinct models with positive `L^2` prediction separation can
have identical horizon MSE loss (`|L_k(h₁) - L_k(h₂)| = 0`), even when both models achieve the
optimal loss (`ε_1 = 0`). -/
theorem erratum_thm1_loss_diff_lower_bound :
    ∃ (μ : Measure Unit) (X : ℕ → Unit → EuclideanSpace ℝ (Fin 1))
      (Xhat : Fin 2 → ℕ → Unit → EuclideanSpace ℝ (Fin 1)) (h₁ h₂ : Fin 2),
      IsProbabilityMeasure μ ∧
      h₁ ≠ h₂ ∧
      h₁ ∈ rashomonFinset (horizonMseLoss μ X Xhat 1) Finset.univ 0 ∧
      h₂ ∈ rashomonFinset (horizonMseLoss μ X Xhat 1) Finset.univ 0 ∧
      (∀ k : ℕ, |horizonMseLoss μ X Xhat k h₁ - horizonMseLoss μ X Xhat k h₂| = 0) ∧
      (∀ k : ℕ, ∫ ω, ‖Xhat h₁ k ω - Xhat h₂ k ω‖ ^ 2 ∂μ = 4) ∧
      (∀ c : ℝ, 0 < c → ∀ k : ℕ,
        ¬ (c * ∫ ω, ‖Xhat h₁ k ω - Xhat h₂ k ω‖ ^ 2 ∂μ ≤
          |horizonMseLoss μ X Xhat k h₁ - horizonMseLoss μ X Xhat k h₂|)) := by
  let μ : Measure Unit := Measure.dirac ()
  let X : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let Xhat : Fin 2 → ℕ → Unit → EuclideanSpace ℝ (Fin 1) :=
    fun h _ _ ↦ if h = 0 then !₂[1] else !₂[-1]
  have hloss0 : ∀ k : ℕ, horizonMseLoss μ X Xhat k 0 = 1 := fun k ↦ by
    simp [horizonMseLoss_def, mseLoss_def, μ, X, Xhat, EuclideanSpace.real_norm_sq_eq]
  have hloss1 : ∀ k : ℕ, horizonMseLoss μ X Xhat k 1 = 1 := fun k ↦ by
    simp [horizonMseLoss_def, mseLoss_def, μ, X, Xhat, EuclideanSpace.real_norm_sq_eq]
  have hopt1 : optimalLoss (horizonMseLoss μ X Xhat 1) (Finset.univ : Finset (Fin 2)) = 1 := by
    refine (optimalLoss_eq_of_isMinOn (Finset.mem_coe.mpr (Finset.mem_univ (0 : Fin 2))) ?_).trans
      (hloss0 1)
    intro h _
    fin_cases h
    · exact le_rfl
    · change horizonMseLoss μ X Xhat 1 0 ≤ horizonMseLoss μ X Xhat 1 1
      rw [hloss0 1, hloss1 1]
  have hsep : ∀ k : ℕ, ∫ ω, ‖Xhat 0 k ω - Xhat 1 k ω‖ ^ 2 ∂μ = 4 := fun k ↦ by
    simp only [μ, integral_dirac, Xhat, ↓reduceIte, one_ne_zero, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_one, PiLp.sub_apply]
    have hx0 : (![(1 : ℝ)] : Fin 1 → ℝ) 0 = 1 := rfl
    have hx1 : (![(-1 : ℝ)] : Fin 1 → ℝ) 0 = -1 := rfl
    rw [hx0, hx1]
    norm_num
  refine ⟨μ, X, Xhat, 0, 1, inferInstance, by decide, ?_, ?_, ?_, hsep, ?_⟩
  · rw [mem_rashomonFinset]
    exact ⟨Finset.mem_univ _, by rw [hloss0 1, hopt1, add_zero]⟩
  · rw [mem_rashomonFinset]
    exact ⟨Finset.mem_univ _, by rw [hloss1 1, hopt1, add_zero]⟩
  · intro k
    rw [hloss0 k, hloss1 k, sub_self, abs_zero]
  · intro c hc k hle
    rw [hloss0 k, hloss1 k, sub_self, abs_zero, hsep k] at hle
    linarith

/-- For every nonempty finite hypothesis pool `S` and nonnegative tolerances `eps k ≥ 0`, the
discrete Rashomon cardinality `|rashomonFinset (L k) S (eps k)|` is at least `1` at every horizon
`k`, so an exponential decay upper bound with exponent `-β * lam_max * k < 0` fails both at `k = 1`
and for all sufficiently large horizons `k`. -/
theorem erratum_thm1_finite_cardinality_decay {H : Type*} (L : ℕ → H → ℝ) {S : Finset H}
    (hS : S.Nonempty) (eps : ℕ → ℝ) (heps : ∀ k, 0 ≤ eps k) {β lam_max : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam_max) :
    (¬ ((rashomonFinset (L 1) S (eps 1)).card : ℝ) ≤
      ((rashomonFinset (L 1) S (eps 1)).card : ℝ) * Real.exp (-β * lam_max * 1)) ∧
    (∀ N : ℝ, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ¬ ((rashomonFinset (L k) S (eps k)).card : ℝ) ≤
        N * Real.exp (-β * lam_max * k)) := by
  have hrate : 0 < β * lam_max := mul_pos hβ hlam
  refine ⟨?_, ?_⟩
  · intro hle
    have hcard1 : (1 : ℝ) ≤ ((rashomonFinset (L 1) S (eps 1)).card : ℝ) := by
      exact_mod_cast one_le_card_rashomonFinset (L 1) hS (heps 1)
    have hcard_pos : (0 : ℝ) < ((rashomonFinset (L 1) S (eps 1)).card : ℝ) := by linarith
    have hexp_lt : Real.exp (-β * lam_max * 1) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  · intro N
    rcases le_or_gt N 0 with hN | hN
    · refine ⟨0, fun k _ hle ↦ ?_⟩
      have hcard_ge : (1 : ℝ) ≤ ((rashomonFinset (L k) S (eps k)).card : ℝ) := by
        exact_mod_cast one_le_card_rashomonFinset (L k) hS (heps k)
      have hrhs : N * Real.exp (-β * lam_max * k) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hN (Real.exp_pos _).le
      linarith
    · obtain ⟨K₀, hK₀⟩ := exists_nat_gt (Real.log N / (β * lam_max))
      refine ⟨K₀, fun k hk hle ↦ ?_⟩
      have hcard_ge : (1 : ℝ) ≤ ((rashomonFinset (L k) S (eps k)).card : ℝ) := by
        exact_mod_cast one_le_card_rashomonFinset (L k) hS (heps k)
      have hk_real : Real.log N / (β * lam_max) < k :=
        lt_of_lt_of_le hK₀ (Nat.cast_le.mpr hk)
      have hmul : Real.log N < β * lam_max * k := (div_lt_iff₀' hrate).mp hk_real
      have hneg : -β * lam_max * k < Real.log (N⁻¹) := by
        rw [Real.log_inv]
        linarith
      have hexp : Real.exp (-β * lam_max * k) < N⁻¹ :=
        (Real.exp_lt_exp.mpr hneg).trans_eq (Real.exp_log (inv_pos.mpr hN))
      have hrhs : N * Real.exp (-β * lam_max * k) < 1 := by
        calc
          N * Real.exp (-β * lam_max * k) < N * N⁻¹ := mul_lt_mul_of_pos_left hexp hN
          _ = 1 := mul_inv_cancel₀ hN.ne'
      linarith

/-- On a bounded state attractor `[0, 1] ⊆ ℝ` embedded in `EuclideanSpace ℝ (Fin 1)`, the expected
pairwise forecast separation of measurable forecasts is uniformly bounded above by `1`, so an
exponential divergence lower bound `c * δ₀ * exp (lam_max * k)` cannot persist for arbitrarily
large horizons `k`. -/
theorem erratum_thm1_bounded_attractor_divergence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xhat₁ Xhat₂ : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
    (hm₁ : ∀ k, AEStronglyMeasurable (Xhat₁ k) μ)
    (hm₂ : ∀ k, AEStronglyMeasurable (Xhat₂ k) μ)
    (hb₁ : ∀ k ω, Xhat₁ k ω 0 ∈ Set.Icc (0 : ℝ) 1)
    (hb₂ : ∀ k ω, Xhat₂ k ω 0 ∈ Set.Icc (0 : ℝ) 1)
    {c δ₀ lam_max : ℝ} (hc : 0 < c) (hδ₀ : 0 < δ₀) (hlam : 0 < lam_max) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ¬ (c * δ₀ * Real.exp (lam_max * k) ≤ ∫ ω, ‖Xhat₁ k ω - Xhat₂ k ω‖ ∂μ) := by
  have hcδ : 0 < c * δ₀ := mul_pos hc hδ₀
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (Real.log ((c * δ₀)⁻¹) / lam_max)
  refine ⟨K₀, fun k hk hle ↦ ?_⟩
  have hpoint : ∀ ω, ‖Xhat₁ k ω - Xhat₂ k ω‖ ≤ 1 := fun ω ↦ by
    have hnorm : ‖Xhat₁ k ω - Xhat₂ k ω‖ = |Xhat₁ k ω 0 - Xhat₂ k ω 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs]
    rw [hnorm, abs_le]
    have h1 := hb₁ k ω
    have h2 := hb₂ k ω
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hInt : Integrable (fun ω ↦ ‖Xhat₁ k ω - Xhat₂ k ω‖) μ :=
    Integrable.of_bound ((hm₁ k).sub (hm₂ k)).norm 1 (ae_of_all μ fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hpoint ω)
  have hint_le : ∫ ω, ‖Xhat₁ k ω - Xhat₂ k ω‖ ∂μ ≤ 1 := by
    calc
      ∫ ω, ‖Xhat₁ k ω - Xhat₂ k ω‖ ∂μ ≤ ∫ _, (1 : ℝ) ∂μ :=
        integral_mono hInt (integrable_const (1 : ℝ)) hpoint
      _ = 1 := by simp [integral_const, probReal_univ]
  have hk_real : Real.log ((c * δ₀)⁻¹) / lam_max < k :=
    lt_of_lt_of_le hK₀ (Nat.cast_le.mpr hk)
  have hmul : Real.log ((c * δ₀)⁻¹) < lam_max * k := (div_lt_iff₀' hlam).mp hk_real
  have hexp : (c * δ₀)⁻¹ < Real.exp (lam_max * k) :=
    (Real.exp_log (inv_pos.mpr hcδ)).symm.trans_lt (Real.exp_lt_exp.mpr hmul)
  have hgt : 1 < c * δ₀ * Real.exp (lam_max * k) := by
    calc
      1 = (c * δ₀) * (c * δ₀)⁻¹ := (mul_inv_cancel₀ hcδ.ne').symm
      _ < c * δ₀ * Real.exp (lam_max * k) := mul_lt_mul_of_pos_left hexp hcδ
  linarith

/-- Concrete tent-map witness on the bounded invariant interval `[0, 1]` over a fair Bernoulli
probability space (`Bool`), illustrating that two chaotic orbits with initial separation `2 ^ (-10)`
double at Lyapunov rate `Real.log 2` before saturating inside `[0, 1]`, violating asymptotic
exponential divergence for all `k ≥ K₀`. -/
theorem erratum_thm1_bounded_attractor_witness :
    ∃ (μ : Measure Bool) (Xhat₁ Xhat₂ : ℕ → Bool → EuclideanSpace ℝ (Fin 1)) (δ₀ : ℝ),
      IsProbabilityMeasure μ ∧
      0 < δ₀ ∧
      (∀ k ω, Xhat₁ k ω 0 ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k ω, Xhat₂ k ω 0 ∈ Set.Icc (0 : ℝ) 1) ∧
      (∫ ω, ‖Xhat₁ 0 ω - Xhat₂ 0 ω‖ ∂μ = δ₀) ∧
      (∀ k ≤ 10, ∫ ω, ‖Xhat₁ k ω - Xhat₂ k ω‖ ∂μ = δ₀ * Real.exp (Real.log 2 * k)) ∧
      (∀ c : ℝ, 0 < c → ∃ K₀ : ℕ, ∀ k ≥ K₀,
        ¬ (c * δ₀ * Real.exp (Real.log 2 * k) ≤ ∫ ω, ‖Xhat₁ k ω - Xhat₂ k ω‖ ∂μ)) := by
  let T : ℝ → ℝ := fun x ↦ min (2 * x) (2 * (1 - x))
  let μ : Measure Bool := (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, add_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  let Xhat₁ : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun _ ω ↦ if ω then 0 else !₂[1]
  let Xhat₂ : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun k ω ↦
    if ω then !₂[T^[k] ((1 / 2 : ℝ) ^ 10)] else !₂[1 - T^[k] ((1 / 2 : ℝ) ^ 10)]
  have hT_mem : ∀ x ∈ Set.Icc (0 : ℝ) 1, T x ∈ Set.Icc (0 : ℝ) 1 := fun x hx ↦ by
    refine ⟨le_min (by linarith [hx.1]) (by linarith [hx.2]), ?_⟩
    rcases le_total x (1 / 2) with h | h
    · exact min_le_of_left_le (by linarith)
    · exact min_le_of_right_le (by linarith)
  have hx_mem : ∀ k : ℕ, T^[k] ((1 / 2 : ℝ) ^ 10) ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Set.mem_Icc]
      constructor <;> norm_num
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hT_mem _ ih
  have hx_le : ∀ k : ℕ, k ≤ 10 → T^[k] ((1 / 2 : ℝ) ^ 10) = (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 10 := by
    intro k hk
    induction k with
    | zero => simp
    | succ n ih =>
      have hn : n ≤ 10 := Nat.le_of_succ_le hk
      have hhalf : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ 10 ≤ 1 / 2 := by
        have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ 9 := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      rw [Function.iterate_succ_apply', ih hn]
      simp only [T]
      rw [min_eq_left (by linarith), pow_succ']
      ring
  have hb₁ : ∀ k ω, Xhat₁ k ω 0 ∈ Set.Icc (0 : ℝ) 1 := fun k ω ↦ by
    cases ω <;> simp [Xhat₁]
  have hb₂ : ∀ k ω, Xhat₂ k ω 0 ∈ Set.Icc (0 : ℝ) 1 := fun k ω ↦ by
    have hk := hx_mem k
    cases ω <;> simp only [Xhat₂, ↓reduceIte, Bool.false_eq_true, Set.mem_Icc]
    · have hx : (![1 - T^[k] ((1 / 2 : ℝ) ^ 10)] : Fin 1 → ℝ) 0 =
          1 - T^[k] ((1 / 2 : ℝ) ^ 10) := rfl
      change (![1 - T^[k] ((1 / 2 : ℝ) ^ 10)] : Fin 1 → ℝ) 0 ∈ Set.Icc (0 : ℝ) 1
      rw [hx]
      exact ⟨by linarith [hk.1, hk.2], by linarith [hk.1, hk.2]⟩
    · exact hk
  have hpoint_eq : ∀ k ω, ‖Xhat₁ k ω - Xhat₂ k ω‖ = T^[k] ((1 / 2 : ℝ) ^ 10) := fun k ω ↦ by
    cases ω
    · simp only [Xhat₁, Xhat₂, Bool.false_eq_true, ↓reduceIte, EuclideanSpace.norm_eq,
        Fin.sum_univ_one, PiLp.sub_apply]
      have h01 : (![(1 : ℝ)] : Fin 1 → ℝ) 0 = 1 := rfl
      have h02 : (![1 - T^[k] ((1 / 2 : ℝ) ^ 10)] : Fin 1 → ℝ) 0 =
          1 - T^[k] ((1 / 2 : ℝ) ^ 10) := rfl
      rw [h01, h02, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs,
        show (1 : ℝ) - (1 - T^[k] ((1 / 2 : ℝ) ^ 10)) = T^[k] ((1 / 2 : ℝ) ^ 10) by ring,
        abs_of_nonneg (hx_mem k).1]
    · simp only [Xhat₁, Xhat₂, ↓reduceIte, zero_sub, norm_neg, EuclideanSpace.norm_eq,
        Fin.sum_univ_one]
      have hx : (![T^[k] ((1 / 2 : ℝ) ^ 10)] : Fin 1 → ℝ) 0 = T^[k] ((1 / 2 : ℝ) ^ 10) := rfl
      rw [hx, Real.norm_eq_abs, sq_abs, Real.sqrt_sq (hx_mem k).1]
  have hnorm_eq : ∀ k : ℕ, ∫ ω, ‖Xhat₁ k ω - Xhat₂ k ω‖ ∂μ = T^[k] ((1 / 2 : ℝ) ^ 10) := fun k ↦ by
    have hfun : (fun ω ↦ ‖Xhat₁ k ω - Xhat₂ k ω‖) = fun _ ↦ T^[k] ((1 / 2 : ℝ) ^ 10) :=
      funext (hpoint_eq k)
    rw [hfun, integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨μ, Xhat₁, Xhat₂, (1 / 2 : ℝ) ^ 10, hμ, by norm_num, hb₁, hb₂, ?_, ?_, ?_⟩
  · rw [hnorm_eq 0]
    simp
  · intro k hk
    rw [hnorm_eq k, hx_le k hk]
    have hexp : Real.exp (Real.log 2 * (k : ℝ)) = (2 : ℝ) ^ k := by
      calc
        Real.exp (Real.log 2 * (k : ℝ)) = Real.exp ((k : ℕ) * Real.log 2) := by ring_nf
        _ = Real.exp (Real.log 2) ^ k := Real.exp_nat_mul _ _
        _ = (2 : ℝ) ^ k := by rw [Real.exp_log (by norm_num)]
    rw [hexp, mul_comm]
  · intro c hc
    exact erratum_thm1_bounded_attractor_divergence μ Xhat₁ Xhat₂
      (fun k ↦ (Measurable.of_discrete).aestronglyMeasurable)
      (fun k ↦ (Measurable.of_discrete).aestronglyMeasurable)
      hb₁ hb₂ hc (by norm_num) (Real.log_pos (by norm_num))

/-! ### Definition 2 and Theorem 2 Counterexamples -/

/-- For `K ≥ 2` and strictly positive horizon ratios `r k > 0`, the averaged definition
`lyapunovRashomonRatioAvg` with the extra `1 / K` factor is strictly smaller than the normalized
Lyapunov-weighted Rashomon ratio `lyapunovRashomonRatio`. -/
theorem erratum_def2_extra_inv_K {K : ℕ} (hK : 2 ≤ K) (lam dt : ℝ) {r : ℕ → ℝ}
    (hr : ∀ k ∈ Finset.Icc 1 K, 0 < r k) :
    lyapunovRashomonRatioAvg K lam dt r < lyapunovRashomonRatio K lam dt r := by
  have hK1 : 1 ≤ K := by omega
  have hK_gt : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
  have hinv_lt : 1 / (K : ℝ) < 1 := (div_lt_one (by linarith)).mpr hK_gt
  have hratio_pos : 0 < lyapunovRashomonRatio K lam dt r := by
    rw [lyapunovRashomonRatio_apply]
    exact Finset.sum_pos
      (fun k hk ↦ mul_pos (lyapunovNormWeight_pos hK1 lam dt k) (hr k hk))
      (Finset.nonempty_Icc.mpr hK1)
  rw [lyapunovRashomonRatioAvg_apply]
  exact mul_lt_of_lt_one_left hratio_pos hinv_lt

/-- When `p = lyapunovNormWeight K lam dt` with `lam > 0`, `dt > 0`, and `K ≥ 1`, the remainder sum
`∑_{k=1}^K p k * exp (-mu * lam * k)` is bounded below by the positive `K`-independent constant
`(1 - exp (-lam * dt)) * exp (-mu * lam)` via the `k = 1` term alone. -/
theorem erratum_thm2_remainder_no_decay {K : ℕ} (hK : 1 ≤ K) {lam dt mu : ℝ}
    (hlam : 0 < lam) (hdt : 0 < dt) :
    0 < (1 - Real.exp (-lam * dt)) * Real.exp (-mu * lam) ∧
      (1 - Real.exp (-lam * dt)) * Real.exp (-mu * lam) ≤
        ∑ k ∈ Finset.Icc 1 K, lyapunovNormWeight K lam dt k * Real.exp (-mu * lam * k) := by
  have hlam_dt : 0 < lam * dt := mul_pos hlam hdt
  have hsub_pos : 0 < 1 - Real.exp (-lam * dt) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hw1 := one_sub_exp_le_lyapunovNormWeight_one hK hlam_dt
  have hterm1 :
      lyapunovNormWeight K lam dt 1 * Real.exp (-mu * lam * (1 : ℕ)) ≤
        ∑ k ∈ Finset.Icc 1 K, lyapunovNormWeight K lam dt k * Real.exp (-mu * lam * k) :=
    Finset.single_le_sum
      (f := fun k : ℕ ↦ lyapunovNormWeight K lam dt k * Real.exp (-mu * lam * (k : ℝ)))
      (fun k _ ↦ mul_nonneg (lyapunovNormWeight_nonneg K lam dt k) (Real.exp_pos _).le)
      (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩)
  have hmul :
      (1 - Real.exp (-lam * dt)) * Real.exp (-mu * lam) ≤
        lyapunovNormWeight K lam dt 1 * Real.exp (-mu * lam * (1 : ℕ)) := by
    rw [Nat.cast_one, mul_one]
    exact mul_le_mul_of_nonneg_right hw1 (Real.exp_pos _).le
  exact ⟨mul_pos hsub_pos (Real.exp_pos _), hmul.trans hterm1⟩

/-- Because of the `K`-independent positive lower bound in `erratum_thm2_remainder_no_decay`, the
weighted remainder sum for `p = lyapunovNormWeight K lam dt` exceeds `C * exp (-min mu 1 * lam * K)`
for every `C : ℝ` and all sufficiently large `K`. -/
theorem erratum_thm2_remainder_not_bigO {lam dt mu : ℝ}
    (hlam : 0 < lam) (hdt : 0 < dt) (hmu : 0 < mu) (C : ℝ) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K ≥ K₀,
      C * Real.exp (-min mu 1 * lam * K) <
        ∑ k ∈ Finset.Icc 1 K, lyapunovNormWeight K lam dt k * Real.exp (-mu * lam * k) := by
  let L : ℝ := (1 - Real.exp (-lam * dt)) * Real.exp (-mu * lam)
  have hL_pos : 0 < L := (erratum_thm2_remainder_no_decay (K := 1) le_rfl hlam hdt).1
  have ha_pos : 0 < min mu 1 * lam := mul_pos (lt_min hmu zero_lt_one) hlam
  rcases le_or_gt C 0 with hC | hC
  · refine ⟨1, le_rfl, fun K hK ↦ ?_⟩
    have hlow := (erratum_thm2_remainder_no_decay hK (mu := mu) hlam hdt).2
    have hnonpos : C * Real.exp (-min mu 1 * lam * K) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC (Real.exp_pos _).le
    linarith
  · obtain ⟨K₀, hK₀⟩ := exists_nat_gt (Real.log (C / L) / (min mu 1 * lam))
    refine ⟨max K₀ 1, le_max_right _ _, fun K hK ↦ ?_⟩
    have hK1 : 1 ≤ K := (le_max_right K₀ 1).trans hK
    have hKK₀ : K₀ ≤ K := (le_max_left K₀ 1).trans hK
    have hlow := (erratum_thm2_remainder_no_decay hK1 (mu := mu) hlam hdt).2
    have hK_real : Real.log (C / L) / (min mu 1 * lam) < K :=
      lt_of_lt_of_le hK₀ (Nat.cast_le.mpr hKK₀)
    have hmul : Real.log (C / L) < min mu 1 * lam * K := (div_lt_iff₀' ha_pos).mp hK_real
    have hneg : -min mu 1 * lam * K < Real.log (L / C) := by
      rw [Real.log_div hC.ne' hL_pos.ne'] at hmul
      rw [Real.log_div hL_pos.ne' hC.ne']
      linarith
    have hexp : Real.exp (-min mu 1 * lam * K) < L / C :=
      (Real.exp_lt_exp.mpr hneg).trans_eq (Real.exp_log (div_pos hL_pos hC))
    have hlt : C * Real.exp (-min mu 1 * lam * K) < L := by
      calc
        C * Real.exp (-min mu 1 * lam * K) < C * (L / C) := mul_lt_mul_of_pos_left hexp hC
        _ = L := mul_div_cancel₀ L hC.ne'
    exact hlt.trans_le hlow

/-- When the decision horizon distribution is uniform (`p k = 1 / K`), the classical uniform
Rashomon ratio achieves exact constant `C = 1`, whereas any constant `C` bounding `∑ p k * r k`
above by `C * lyapunovRashomonRatio K lam dt r` for all `r ≥ 0` must be at least
`(1 / K) * lyapunovPartition K lam dt * exp (lam * K * dt) > 1` whenever `2 ≤ K` and
`0 < lam * dt`. -/
theorem erratum_thm2_uniform_weights_when_p_uniform {K : ℕ} (hK : 2 ≤ K) {lam dt : ℝ}
    (hlam_dt : 0 < lam * dt) :
    let p : ℕ → ℝ := fun _ ↦ 1 / (K : ℝ)
    (∀ r : ℕ → ℝ, ∑ k ∈ Finset.Icc 1 K, p k * r k = 1 * uniformRashomonRatio K r) ∧
    (1 < (1 / (K : ℝ)) * lyapunovPartition K lam dt * Real.exp (lam * K * dt)) ∧
    (∀ C : ℝ,
      (∀ r : ℕ → ℝ, (∀ k ∈ Finset.Icc 1 K, 0 ≤ r k) →
        ∑ k ∈ Finset.Icc 1 K, p k * r k ≤ C * lyapunovRashomonRatio K lam dt r) →
      (1 / (K : ℝ)) * lyapunovPartition K lam dt * Real.exp (lam * K * dt) ≤ C ∧ 1 < C) := by
  intro p
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hZ_pos : 0 < lyapunovPartition K lam dt := lyapunovPartition_pos hK1 lam dt
  have hanti := lyapunovNormWeight_strictAnti hK1 hlam_dt
  have hsum_wK : ∑ _k ∈ Finset.Icc 1 K, lyapunovNormWeight K lam dt K <
      ∑ k ∈ Finset.Icc 1 K, lyapunovNormWeight K lam dt k := by
    refine Finset.sum_lt_sum (fun k hk ↦ ?_) ?_
    · exact lyapunovNormWeight_antitone K hlam_dt.le (Finset.mem_Icc.mp hk).2
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩, hanti (by omega)⟩
  have hKwK_lt : (K : ℝ) * lyapunovNormWeight K lam dt K < 1 := by
    have hconst : ∑ _k ∈ Finset.Icc 1 K, lyapunovNormWeight K lam dt K =
        (K : ℝ) * lyapunovNormWeight K lam dt K := by
      rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
    rw [← hconst, ← sum_lyapunovNormWeight_eq_one hK1 lam dt]
    exact hsum_wK
  have hinv_eq : (1 / (K : ℝ)) / lyapunovNormWeight K lam dt K =
      (1 / (K : ℝ)) * lyapunovPartition K lam dt * Real.exp (lam * K * dt) := by
    rw [lyapunovNormWeight_apply, lyapunovRawWeight_apply,
      show -lam * (K : ℝ) * dt = -(lam * (K : ℝ) * dt) by ring, Real.exp_neg]
    have hexp : Real.exp (lam * (K : ℝ) * dt) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hK_pos.ne', hZ_pos.ne', hexp]
  have hwK_pos : 0 < lyapunovNormWeight K lam dt K := lyapunovNormWeight_pos hK1 lam dt K
  have hbound_gt : 1 < (1 / (K : ℝ)) * lyapunovPartition K lam dt * Real.exp (lam * K * dt) := by
    rw [← hinv_eq, one_lt_div hwK_pos]
    exact (lt_div_iff₀' hK_pos).mpr hKwK_lt
  refine ⟨?_, hbound_gt, ?_⟩
  · intro r
    rw [uniformRashomonRatio_apply, one_mul, Finset.mul_sum]
  · intro C hC
    let r : ℕ → ℝ := fun k ↦ if k = K then 1 else 0
    have hr_nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ r k := fun k _ ↦ by
      dsimp only [r]
      split_ifs <;> norm_num
    have htest := hC r hr_nonneg
    have hlhs : ∑ k ∈ Finset.Icc 1 K, p k * r k = 1 / (K : ℝ) := by
      have hterm : ∀ k ∈ Finset.Icc 1 K, p k * r k = if k = K then 1 / (K : ℝ) else 0 :=
        fun k _ ↦ by dsimp only [p, r]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩]
    have hrhs : lyapunovRashomonRatio K lam dt r = lyapunovNormWeight K lam dt K := by
      rw [lyapunovRashomonRatio_apply]
      have hterm : ∀ k ∈ Finset.Icc 1 K,
          lyapunovNormWeight K lam dt k * r k =
            if k = K then lyapunovNormWeight K lam dt K else 0 := fun k _ ↦ by
        dsimp only [r]
        split_ifs with hk
        · subst hk; ring
        · ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩]
    rw [hlhs, hrhs] at htest
    have hC_ge : (1 / (K : ℝ)) / lyapunovNormWeight K lam dt K ≤ C :=
      (div_le_iff₀ hwK_pos).mpr (by linarith)
    rw [hinv_eq] at hC_ge
    exact ⟨hC_ge, hbound_gt.trans_le hC_ge⟩

/-- For `0 < lam * dt`, the exact sharp uniform-ratio constant
`(K : ℝ) * lyapunovNormWeight K lam dt 1` is strictly smaller than the linear estimate
`(K : ℝ) * (lam * dt)` for all sufficiently large horizons `K`. -/
theorem erratum_thm2_uniform_constant_lt_linear {lam dt : ℝ} (hlam_dt : 0 < lam * dt) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K ≥ K₀,
      (K : ℝ) * lyapunovNormWeight K lam dt 1 < (K : ℝ) * (lam * dt) := by
  let x : ℝ := lam * dt
  have hx : 0 < x := hlam_dt
  have h1mx : 1 - x < Real.exp (-x) := by
    linarith [Real.add_one_lt_exp (show -x ≠ 0 by linarith)]
  have hsub_lt : 1 - Real.exp (-x) < x := by linarith
  have hsub_pos : 0 < 1 - Real.exp (-x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let q : ℝ := (1 - Real.exp (-x)) / x
  have hq_pos : 0 < q := div_pos hsub_pos hx
  have hq_lt : q < 1 := (div_lt_one hx).mpr hsub_lt
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (Real.log ((1 - q)⁻¹) / x)
  refine ⟨max K₀ 1, le_max_right _ _, fun K hK ↦ ?_⟩
  have hK1 : 1 ≤ K := (le_max_right K₀ 1).trans hK
  have hKK₀ : K₀ ≤ K := (le_max_left K₀ 1).trans hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_real : Real.log ((1 - q)⁻¹) / x < (K : ℝ) :=
    lt_of_lt_of_le hK₀ (Nat.cast_le.mpr hKK₀)
  have hmul : Real.log ((1 - q)⁻¹) < x * (K : ℝ) := (div_lt_iff₀' hx).mp hK_real
  have hneg : -(K : ℝ) * x < Real.log (1 - q) := by
    rw [Real.log_inv] at hmul
    linarith
  have hexp : Real.exp (-(K : ℝ) * x) < 1 - q :=
    (Real.exp_lt_exp.mpr hneg).trans_eq (Real.exp_log h1mq_pos)
  have hden_gt : q < 1 - Real.exp (-(K : ℝ) * x) := by linarith
  have hden_pos : 0 < 1 - Real.exp (-(K : ℝ) * x) := hq_pos.trans hden_gt
  have hw1_eq : lyapunovNormWeight K lam dt 1 =
      (1 - Real.exp (-x)) / (1 - Real.exp (-(K : ℝ) * x)) := by
    simpa [x, mul_assoc] using lyapunovNormWeight_one_eq hK1 hlam_dt.ne'
  have hw1_lt : lyapunovNormWeight K lam dt 1 < x := by
    rw [hw1_eq, div_lt_iff₀ hden_pos]
    have hqmul := mul_lt_mul_of_pos_left hden_gt hx
    have hxmul : x * q = 1 - Real.exp (-x) := mul_div_cancel₀ _ hx.ne'
    linarith
  exact mul_lt_mul_of_pos_left hw1_lt hK_pos

/-- For geometric horizon weights `geometricWeight K q` with `exp (-lam * dt) < q < 1`, the
endpoint weight ratio `geometricWeight K q K / lyapunovNormWeight K lam dt K` is bounded below
by `(1 - q) * (q * Real.exp (lam * dt)) ^ (K - 1)` with `1 < q * Real.exp (lam * dt)`, so no
`K`-independent constant `C` can bound `∑ k, geometricWeight K q k * r k ≤ C * ρ_L(r)` uniformly
over `K ≥ 1` and nonnegative `r`. -/
theorem erratum_thm2_geometric_slow_decay_blowup {q lam dt : ℝ}
    (hq_gt : Real.exp (-lam * dt) < q) (hq_lt : q < 1) :
    1 < q * Real.exp (lam * dt) ∧
    (∀ K : ℕ, 1 ≤ K →
      (1 - q) * (q * Real.exp (lam * dt)) ^ (K - 1) ≤
        geometricWeight K q K / lyapunovNormWeight K lam dt K) ∧
    (∀ C : ℝ, ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K ≥ K₀,
      ∃ r : ℕ → ℝ, (∀ k ∈ Finset.Icc 1 K, 0 ≤ r k) ∧
        C * lyapunovRashomonRatio K lam dt r <
          ∑ k ∈ Finset.Icc 1 K, geometricWeight K q k * r k) := by
  have hq_pos : 0 < q := (Real.exp_pos _).trans hq_gt
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hexp_mul : Real.exp (-lam * dt) * Real.exp (lam * dt) = 1 := by
    rw [← Real.exp_add, show -lam * dt + lam * dt = 0 by ring, Real.exp_zero]
  have hqexp_gt : 1 < q * Real.exp (lam * dt) := by
    calc
      1 = Real.exp (-lam * dt) * Real.exp (lam * dt) := hexp_mul.symm
      _ < q * Real.exp (lam * dt) := mul_lt_mul_of_pos_right hq_gt (Real.exp_pos _)
  have hqexp_pos : 0 < q * Real.exp (lam * dt) := zero_lt_one.trans hqexp_gt
  have hgeom_sum_le : ∀ K : ℕ, ∑ j ∈ Finset.Icc 1 K, q ^ j ≤ q / (1 - q) := by
    intro K
    have hIcc_eq : Finset.Icc 1 K = (Finset.range K).image Nat.succ := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    have hrange_eq : ∀ n : ℕ, (1 - q) * ∑ j ∈ Finset.range n, q ^ (j + 1) = q - q ^ (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    rw [hIcc_eq, Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h), le_div_iff₀ h1mq_pos,
      mul_comm _ (1 - q), hrange_eq K]
    linarith [pow_pos hq_pos (K + 1)]
  have hratio_lb : ∀ K : ℕ, 1 ≤ K →
      (1 - q) * (q * Real.exp (lam * dt)) ^ (K - 1) ≤
        geometricWeight K q K / lyapunovNormWeight K lam dt K := by
    intro K hK
    have hZq_pos : 0 < ∑ j ∈ Finset.Icc 1 K, q ^ j :=
      Finset.sum_pos (fun j _ ↦ pow_pos hq_pos j) (Finset.nonempty_Icc.mpr hK)
    have hZ_pos : 0 < lyapunovPartition K lam dt := lyapunovPartition_pos hK lam dt
    have hZ_ge : Real.exp (-lam * dt) ≤ lyapunovPartition K lam dt := by
      simpa [lyapunovRawWeight_apply, Nat.cast_one, mul_one] using
        lyapunovRawWeight_le_lyapunovPartition lam dt (K := K) (k := 1)
          (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩)
    have hinv_Zq : (1 - q) / q ≤ (∑ j ∈ Finset.Icc 1 K, q ^ j)⁻¹ := by
      rw [← one_div, div_le_div_iff₀ hq_pos hZq_pos, one_mul, mul_comm]
      exact (le_div_iff₀ h1mq_pos).mp (hgeom_sum_le K)
    have hdiv_eq : geometricWeight K q K / lyapunovNormWeight K lam dt K =
        (q ^ K / lyapunovRawWeight lam dt K) *
          (lyapunovPartition K lam dt / ∑ j ∈ Finset.Icc 1 K, q ^ j) := by
      rw [geometricWeight_apply, lyapunovNormWeight_apply]
      field_simp
    have hpow_fac : q ^ K / lyapunovRawWeight lam dt K =
        (q * Real.exp (lam * dt)) * (q * Real.exp (lam * dt)) ^ (K - 1) := by
      rw [lyapunovRawWeight_eq_pow, ← div_pow, div_eq_mul_inv, ← Real.exp_neg,
        show -(-lam * dt) = lam * dt by ring, ← pow_succ', Nat.sub_add_cancel hK]
    have hpart_fac : ((1 - q) / q) * Real.exp (-lam * dt) ≤
        lyapunovPartition K lam dt / ∑ j ∈ Finset.Icc 1 K, q ^ j := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul hZ_ge hinv_Zq (div_nonneg h1mq_pos.le hq_pos.le)
        (lyapunovPartition_nonneg K lam dt)).trans_eq' (by ring)
    calc
      (1 - q) * (q * Real.exp (lam * dt)) ^ (K - 1)
          = ((q * Real.exp (lam * dt)) * (q * Real.exp (lam * dt)) ^ (K - 1)) *
              (((1 - q) / q) * Real.exp (-lam * dt)) := by
            have hqne : q ≠ 0 := hq_pos.ne'
            calc
              (1 - q) * (q * Real.exp (lam * dt)) ^ (K - 1)
                  = (q * q⁻¹) * (Real.exp (lam * dt) * Real.exp (-lam * dt)) *
                      (1 - q) * (q * Real.exp (lam * dt)) ^ (K - 1) := by
                    rw [mul_inv_cancel₀ hqne, mul_comm (Real.exp (lam * dt)), hexp_mul,
                      one_mul, one_mul]
              _ = ((q * Real.exp (lam * dt)) * (q * Real.exp (lam * dt)) ^ (K - 1)) *
                    (((1 - q) / q) * Real.exp (-lam * dt)) := by
                  rw [div_eq_mul_inv]; ring
      _ ≤ (q ^ K / lyapunovRawWeight lam dt K) *
            (lyapunovPartition K lam dt / ∑ j ∈ Finset.Icc 1 K, q ^ j) := by
          rw [hpow_fac]
          exact mul_le_mul_of_nonneg_left hpart_fac
            (mul_nonneg (mul_nonneg hq_pos.le (Real.exp_pos _).le) (pow_nonneg hqexp_pos.le _))
      _ = geometricWeight K q K / lyapunovNormWeight K lam dt K := hdiv_eq.symm
  refine ⟨hqexp_gt, hratio_lb, fun C ↦ ?_⟩
  have hlog_pos : 0 < Real.log (q * Real.exp (lam * dt)) := Real.log_pos hqexp_gt
  have hM_pos : 0 < max C 1 / (1 - q) :=
    div_pos (lt_of_lt_of_le zero_lt_one (le_max_right C 1)) h1mq_pos
  obtain ⟨N₀, hN₀⟩ :=
    exists_nat_gt (Real.log (max C 1 / (1 - q)) / Real.log (q * Real.exp (lam * dt)))
  refine ⟨N₀ + 1, Nat.le_add_left 1 N₀, fun K hK ↦ ?_⟩
  have hK1 : 1 ≤ K := le_trans (Nat.le_add_left 1 N₀) hK
  have hN₀_le : (N₀ : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show N₀ ≤ K - 1 by omega)
  have hlog_lt : Real.log (max C 1 / (1 - q)) <
      ((K - 1 : ℕ) : ℝ) * Real.log (q * Real.exp (lam * dt)) := by
    have hdiv_lt : Real.log (max C 1 / (1 - q)) / Real.log (q * Real.exp (lam * dt)) <
        ((K - 1 : ℕ) : ℝ) := hN₀.trans_le hN₀_le
    exact (div_lt_iff₀ hlog_pos).mp hdiv_lt
  have hpow_gt : max C 1 / (1 - q) < (q * Real.exp (lam * dt)) ^ (K - 1) := by
    rw [← Real.log_pow] at hlog_lt
    exact (Real.log_lt_log_iff hM_pos (pow_pos hqexp_pos _)).mp hlog_lt
  have hC_lt : C < geometricWeight K q K / lyapunovNormWeight K lam dt K := by
    have hmax : max C 1 < (1 - q) * (q * Real.exp (lam * dt)) ^ (K - 1) := by
      have h1 := mul_lt_mul_of_pos_left hpow_gt h1mq_pos
      rwa [mul_div_cancel₀ _ h1mq_pos.ne'] at h1
    exact (le_max_left C 1).trans_lt (hmax.trans_le (hratio_lb K hK1))
  have hwK_pos : 0 < lyapunovNormWeight K lam dt K := lyapunovNormWeight_pos hK1 lam dt K
  have hpoint_lt : C * lyapunovNormWeight K lam dt K < geometricWeight K q K :=
    (lt_div_iff₀ hwK_pos).mp hC_lt
  let r : ℕ → ℝ := fun k ↦ if k = K then 1 else 0
  refine ⟨r, fun k _ ↦ by dsimp only [r]; split_ifs <;> norm_num, ?_⟩
  have hL : lyapunovRashomonRatio K lam dt r = lyapunovNormWeight K lam dt K := by
    rw [lyapunovRashomonRatio_apply]
    have hterm : ∀ k ∈ Finset.Icc 1 K,
        lyapunovNormWeight K lam dt k * r k =
          if k = K then lyapunovNormWeight K lam dt K else 0 := fun k _ ↦ by
      dsimp only [r]
      split_ifs with hk
      · subst hk; ring
      · ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩]
  have hR : ∑ k ∈ Finset.Icc 1 K, geometricWeight K q k * r k = geometricWeight K q K := by
    have hterm : ∀ k ∈ Finset.Icc 1 K,
        geometricWeight K q k * r k = if k = K then geometricWeight K q K else 0 := fun k _ ↦ by
      dsimp only [r]
      split_ifs with hk
      · subst hk; ring
      · ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩]
  rw [hL, hR]
  exact hpoint_lt

/-- Counterexample showing that convexity and `1`-Lipschitz continuity of `u(·, a)` in its first
argument do not imply Lipschitz continuity of `h ↦ realizedUtility μ u (X k) (a*(h))` with respect
to `‖E[Xhat_k^h]‖`: the optimal decision `a*(h)` can jump discontinuously across decision
boundaries. -/
theorem erratum_thm3_first_arg_lipschitz_discontinuity :
    ∃ (μ : Measure Unit) (u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ) (actions : Set ℝ)
      (X Xhat₁ Xhat₂ : ℕ → Unit → EuclideanSpace ℝ (Fin 1)) (a₁ a₂ : ℝ),
      IsProbabilityMeasure μ ∧
      Continuous (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ u p.1 p.2) ∧
      actions.Nonempty ∧
      (∀ a ∈ actions, ConvexOn ℝ Set.univ (fun x ↦ u x a)) ∧
      (∀ a ∈ actions, LipschitzWith (1 : ℝ≥0) (fun x ↦ u x a)) ∧
      IsPredictedOptimalAction μ u (Xhat₁ 1) actions a₁ ∧
      IsPredictedOptimalAction μ u (Xhat₂ 1) actions a₂ ∧
      |realizedUtility μ u (X 1) a₁ - realizedUtility μ u (X 1) a₂| = 2 ∧
      (1 : ℝ) * ‖(∫ ω, Xhat₁ 1 ω ∂μ) - (∫ ω, Xhat₂ 1 ω ∂μ)‖ = 1 / 2 ∧
      (1 : ℝ) * ‖(∫ ω, Xhat₁ 1 ω ∂μ) - (∫ ω, Xhat₂ 1 ω ∂μ)‖ <
        |realizedUtility μ u (X 1) a₁ - realizedUtility μ u (X 1) a₂| := by
  let μ : Measure Unit := Measure.dirac ()
  let u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x a ↦ a * x 0
  let actions : Set ℝ := Set.Icc (-1 : ℝ) 1
  let X : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ !₂[1]
  let Xhat₁ : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ !₂[1 / 4]
  let Xhat₂ : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ !₂[-1 / 4]
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ u p.1 p.2) := by
    have hcoord : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst
    exact continuous_snd.mul hcoord
  have hconv : ∀ a ∈ actions, ConvexOn ℝ Set.univ (fun x ↦ u x a) := by
    intro a _
    refine ⟨convex_univ, fun x _ y _ s t _ _ _ ↦ ?_⟩
    simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hLip : ∀ a ∈ actions, LipschitzWith (1 : ℝ≥0) (fun x ↦ u x a) := by
    intro a ha
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have ha_abs : |a| ≤ 1 := abs_le.mpr ha
    have hcoord_le : |x 0 - y 0| ≤ dist x y := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]
    calc
      dist (u x a) (u y a) = |a * x 0 - a * y 0| := Real.dist_eq _ _
      _ = |a| * |x 0 - y 0| := by rw [← mul_sub, abs_mul]
      _ ≤ 1 * dist x y := mul_le_mul ha_abs hcoord_le (abs_nonneg _) zero_le_one
      _ = ((1 : ℝ≥0) : ℝ) * dist x y := rfl
  have hopt₁ : IsPredictedOptimalAction μ u (Xhat₁ 1) actions 1 := by
    rw [isPredictedOptimalAction_def]
    refine ⟨⟨by norm_num, by norm_num⟩, fun a ha ↦ ?_⟩
    simp only [expectedUtility_def, μ, integral_dirac, u, Xhat₁, Set.mem_ofPred_eq]
    have hx : (![(1 / 4 : ℝ)] : Fin 1 → ℝ) 0 = 1 / 4 := rfl
    rw [hx]
    linarith [ha.1, ha.2]
  have hopt₂ : IsPredictedOptimalAction μ u (Xhat₂ 1) actions (-1) := by
    rw [isPredictedOptimalAction_def]
    refine ⟨⟨by norm_num, by norm_num⟩, fun a ha ↦ ?_⟩
    simp only [expectedUtility_def, μ, integral_dirac, u, Xhat₂, Set.mem_ofPred_eq]
    have hx : (![(-1 / 4 : ℝ)] : Fin 1 → ℝ) 0 = -1 / 4 := rfl
    rw [hx]
    linarith [ha.1, ha.2]
  have hgap : |realizedUtility μ u (X 1) 1 - realizedUtility μ u (X 1) (-1)| = 2 := by
    simp only [realizedUtility_def, expectedUtility_def, μ, integral_dirac, u, X]
    have hx : (![(1 : ℝ)] : Fin 1 → ℝ) 0 = 1 := rfl
    rw [hx]
    norm_num
  have hdist : (1 : ℝ) * ‖(∫ ω, Xhat₁ 1 ω ∂μ) - (∫ ω, Xhat₂ 1 ω ∂μ)‖ = 1 / 2 := by
    simp only [one_mul, μ, integral_dirac, Xhat₁, Xhat₂, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      PiLp.sub_apply]
    have hx1 : (![(1 / 4 : ℝ)] : Fin 1 → ℝ) 0 = 1 / 4 := rfl
    have hx2 : (![(-1 / 4 : ℝ)] : Fin 1 → ℝ) 0 = -1 / 4 := rfl
    rw [hx1, hx2, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    norm_num
  refine ⟨μ, u, actions, X, Xhat₁, Xhat₂, 1, -1, inferInstance, hcont, ⟨0, by norm_num [actions]⟩,
    hconv, hLip, hopt₁, hopt₂, hgap, hdist, ?_⟩
  linarith

/-- Counterexample showing that restricting candidate selection to `S ⊆ jointRashomonFinset` can
exclude the global utility maximizer in `H`: even with a continuous globally bounded asymmetric
utility, exact zero Rashomon tolerance (`eps = 0`), and `K = 2` horizons, the unique MSE minimizer
`0` achieves strictly lower horizon-aligned utility than the excluded model `1`. -/
theorem erratum_thm3_intersection_misses_global_opt :
    ∃ (μ : Measure Unit) (X : ℕ → Unit → EuclideanSpace ℝ (Fin 1))
      (Xhat : Fin 2 → ℕ → Unit → EuclideanSpace ℝ (Fin 1))
      (u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ) (actions : Set ℝ)
      (a_star : ℕ → Fin 2 → ℝ) (eps p : ℕ → ℝ) (lam dt : ℝ),
      IsProbabilityMeasure μ ∧
      Continuous (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ u q.1 q.2) ∧
      (∀ x a, u x a ∈ Set.Icc (-1 : ℝ) 1) ∧
      actions.Nonempty ∧
      0 < lam ∧ 0 < dt ∧
      (∀ k ∈ Finset.Icc 1 2, 0 ≤ p k) ∧
      ∑ k ∈ Finset.Icc 1 2, p k = 1 ∧
      (∀ k, eps k = 0) ∧
      (∀ k h, IsPredictedOptimalAction μ u (Xhat h k) actions (a_star k h)) ∧
      (∀ k, a_star k 0 ≠ a_star k 1) ∧
      jointRashomonFinset (horizonMseLoss μ X Xhat) Finset.univ eps 2 = {0} ∧
      (1 : Fin 2) ∉ jointRashomonFinset (horizonMseLoss μ X Xhat) Finset.univ eps 2 ∧
      horizonAlignedUtility 2 p lam dt (fun k h ↦ realizedUtility μ u (X k) (a_star k h)) 0 <
        horizonAlignedUtility 2 p lam dt (fun k h ↦ realizedUtility μ u (X k) (a_star k h)) 1 ∧
      ∀ (S : Finset (Fin 2)) (hS : S.Nonempty),
        S ⊆ jointRashomonFinset (horizonMseLoss μ X Xhat) Finset.univ eps 2 →
        horizonAlignedUtility 2 p lam dt (fun k h ↦ realizedUtility μ u (X k) (a_star k h))
          (horizonAlignedSelect S hS
            (horizonAlignedUtility 2 p lam dt
              (fun k h ↦ realizedUtility μ u (X k) (a_star k h)))) <
        horizonAlignedUtility 2 p lam dt (fun k h ↦ realizedUtility μ u (X k) (a_star k h))
          (horizonAlignedSelect Finset.univ Finset.univ_nonempty
            (horizonAlignedUtility 2 p lam dt
              (fun k h ↦ realizedUtility μ u (X k) (a_star k h)))) := by
  let μ : Measure Unit := Measure.dirac ()
  let X : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ !₂[1]
  let Xhat : Fin 2 → ℕ → Unit → EuclideanSpace ℝ (Fin 1) :=
    fun h _ _ ↦ if h = 0 then !₂[1 / 2] else !₂[7 / 4]
  let u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
    fun x a ↦ max (-1 : ℝ) (min 1 (a * (x 0 - 3 / 4)))
  let actions : Set ℝ := Set.Icc (0 : ℝ) 1
  let a_star : ℕ → Fin 2 → ℝ := fun _ h ↦ if h = 0 then 0 else 1
  let eps : ℕ → ℝ := fun _ ↦ 0
  let p : ℕ → ℝ := fun _ ↦ 1 / 2
  let lam : ℝ := 1
  let dt : ℝ := 1
  have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ u q.1 q.2) := by
    have hcoord : Continuous (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ q.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst
    exact continuous_const.max (continuous_const.min
      (continuous_snd.mul (hcoord.sub continuous_const)))
  have hbound : ∀ x a, u x a ∈ Set.Icc (-1 : ℝ) 1 := fun x a ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hp_sum : ∑ k ∈ Finset.Icc 1 2, p k = 1 := by
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc]
    norm_num [p]
  have hopt_act : ∀ k h, IsPredictedOptimalAction μ u (Xhat h k) actions (a_star k h) := by
    intro k h
    rw [isPredictedOptimalAction_def]
    have hcases : h = 0 ∨ h = 1 := by fin_cases h <;> simp
    rcases hcases with rfl | rfl
    · refine ⟨⟨by norm_num [a_star], by norm_num [a_star]⟩, fun a ha ↦ ?_⟩
      simp only [expectedUtility_def, μ, integral_dirac, u, Xhat, a_star, ↓reduceIte,
        Set.mem_ofPred_eq]
      have hx : (![(1 / 2 : ℝ)] : Fin 1 → ℝ) 0 = 1 / 2 := rfl
      rw [hx]
      have hnonpos : a * (1 / 2 - 3 / 4) ≤ 0 := by linarith [ha.1]
      have hmin_le : min (1 : ℝ) (a * (1 / 2 - 3 / 4)) ≤ 0 := min_le_of_right_le hnonpos
      have hrhs : max (-1 : ℝ) (min 1 ((0 : ℝ) * (1 / 2 - 3 / 4))) = 0 := by norm_num
      rw [hrhs]
      exact max_le (by norm_num) hmin_le
    · refine ⟨⟨by norm_num [a_star], by norm_num [a_star]⟩, fun a _ ↦ ?_⟩
      simp only [expectedUtility_def, μ, integral_dirac, u, Xhat, a_star, one_ne_zero, ↓reduceIte,
        Set.mem_ofPred_eq]
      have hx : (![(7 / 4 : ℝ)] : Fin 1 → ℝ) 0 = 7 / 4 := rfl
      rw [hx]
      have hle1 : min (1 : ℝ) (a * (7 / 4 - 3 / 4)) ≤ 1 := min_le_left _ _
      have hrhs : max (-1 : ℝ) (min 1 ((1 : ℝ) * (7 / 4 - 3 / 4))) = 1 := by norm_num
      rw [hrhs]
      exact max_le (by norm_num) hle1
  have hloss0 : ∀ k, horizonMseLoss μ X Xhat k 0 = 1 / 4 := fun k ↦ by
    simp only [horizonMseLoss_def, mseLoss_def, μ, integral_dirac, X, Xhat, ↓reduceIte,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply]
    have hx1 : (![(1 : ℝ)] : Fin 1 → ℝ) 0 = 1 := rfl
    have hx2 : (![(1 / 2 : ℝ)] : Fin 1 → ℝ) 0 = 1 / 2 := rfl
    rw [hx1, hx2]
    norm_num
  have hloss1 : ∀ k, horizonMseLoss μ X Xhat k 1 = 9 / 16 := fun k ↦ by
    simp only [horizonMseLoss_def, mseLoss_def, μ, integral_dirac, X, Xhat, one_ne_zero, ↓reduceIte,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply]
    have hx1 : (![(1 : ℝ)] : Fin 1 → ℝ) 0 = 1 := rfl
    have hx2 : (![(7 / 4 : ℝ)] : Fin 1 → ℝ) 0 = 7 / 4 := rfl
    rw [hx1, hx2]
    norm_num
  have hopt_loss : ∀ k, optimalLoss (horizonMseLoss μ X Xhat k) (Finset.univ : Finset (Fin 2)) =
      1 / 4 := fun k ↦ by
    refine (optimalLoss_eq_of_isMinOn (Finset.mem_coe.mpr (Finset.mem_univ (0 : Fin 2))) ?_).trans
      (hloss0 k)
    intro h _
    have hcases : h = 0 ∨ h = 1 := by fin_cases h <;> simp
    rcases hcases with rfl | rfl
    · exact le_rfl
    · change horizonMseLoss μ X Xhat k 0 ≤ horizonMseLoss μ X Xhat k 1
      rw [hloss0 k, hloss1 k]
      norm_num
  have hjR : jointRashomonFinset (horizonMseLoss μ X Xhat) Finset.univ eps 2 = {0} := by
    ext h
    rw [mem_jointRashomonFinset, Finset.mem_singleton]
    have hcases : h = 0 ∨ h = 1 := by fin_cases h <;> simp
    rcases hcases with rfl | rfl
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨Finset.mem_univ _, fun k _ _ ↦ ⟨Finset.mem_univ _, ?_⟩⟩⟩
      rw [hloss0 k, hopt_loss k]
      simp [eps]
    · simp only [Fin.isValue, Fin.reduceEq, iff_false]
      rintro ⟨_, hk⟩
      have hbad := (hk 1 le_rfl (by norm_num)).2
      rw [hloss1 1, hopt_loss 1] at hbad
      norm_num [eps] at hbad
  let U : ℕ → Fin 2 → ℝ := fun k h ↦ realizedUtility μ u (X k) (a_star k h)
  have hU0 : ∀ k, U k 0 = 0 := fun k ↦ by
    simp only [U, realizedUtility_def, expectedUtility_def, μ, integral_dirac, u, X, a_star,
      ↓reduceIte]
    have hx : (![(1 : ℝ)] : Fin 1 → ℝ) 0 = 1 := rfl
    rw [hx]
    norm_num
  have hU1 : ∀ k, U k 1 = 1 / 4 := fun k ↦ by
    simp only [U, realizedUtility_def, expectedUtility_def, μ, integral_dirac, u, X, a_star,
      one_ne_zero, ↓reduceIte]
    have hx : (![(1 : ℝ)] : Fin 1 → ℝ) 0 = 1 := rfl
    rw [hx]
    norm_num
  have hU_lt : horizonAlignedUtility 2 p lam dt U 0 < horizonAlignedUtility 2 p lam dt U 1 := by
    rw [horizonAlignedUtility_def, horizonAlignedUtility_def]
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hU0 1, hU1 1]
    simp only [Nat.cast_one, Nat.cast_ofNat, mul_one, mul_zero, add_zero]
    have hpos1 : 0 < p 1 * Real.exp (-lam * dt) * (1 / 4) :=
      mul_pos (mul_pos (by norm_num [p]) (Real.exp_pos _)) (by norm_num)
    have hpos2 : 0 < p 2 * Real.exp (-lam * 2 * dt) * (1 / 4) :=
      mul_pos (mul_pos (by norm_num [p]) (Real.exp_pos _)) (by norm_num)
    linarith
  refine ⟨μ, X, Xhat, u, actions, a_star, eps, p, lam, dt, inferInstance, hcont, hbound,
    ⟨0, by norm_num [actions]⟩, by norm_num, by norm_num, fun _ _ ↦ by norm_num [p], hp_sum,
    fun _ ↦ rfl, hopt_act, fun k ↦ by simp [a_star], hjR, by rw [hjR]; decide, ?_⟩
  refine ⟨hU_lt, fun S hS hsub ↦ ?_⟩
  have hmemS := horizonAlignedSelect_mem hS (horizonAlignedUtility 2 p lam dt U)
  have hselS_eq : horizonAlignedSelect S hS (horizonAlignedUtility 2 p lam dt U) = 0 := by
    have hmem0 : horizonAlignedSelect S hS (horizonAlignedUtility 2 p lam dt U) ∈
        ({0} : Finset (Fin 2)) := hjR ▸ hsub hmemS
    exact Finset.mem_singleton.mp hmem0
  have hmax1 : horizonAlignedUtility 2 p lam dt U 1 ≤
      horizonAlignedUtility 2 p lam dt U
        (horizonAlignedSelect Finset.univ Finset.univ_nonempty
          (horizonAlignedUtility 2 p lam dt U)) :=
    horizonAlignedSelect_isMaxOn Finset.univ_nonempty (horizonAlignedUtility 2 p lam dt U) 1
      (Finset.mem_univ 1)
  rw [hselS_eq]
  exact hU_lt.trans_le hmax1

end Papers.arxiv_2605_05218

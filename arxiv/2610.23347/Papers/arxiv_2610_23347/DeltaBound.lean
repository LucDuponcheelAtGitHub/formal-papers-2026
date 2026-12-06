module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Rovira, "Uniform transport processes
   and the Brownian sheet: the one-parameter rate of convergence is preserved", arXiv:2610.23347,
   https://arxiv.org/abs/2610.23347. Original paper copyright (c) 2026 Carles Rovira, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23347.Reduction

/-!
# Section 4.3: Boundary Error Tail Bound (Study of Equation (4))

Formalization of Section 4.3 (`\label{sec:proof}`, lines 338–430) of Carles Rovira,
*"Uniform transport processes and the Brownian sheet: the one-parameter rate of convergence is
preserved"* (`arXiv:2610.23347`):

1. **Truncation and mean shift estimates (lines 340–375)**:
   - **Equation (5)** (`\label{eq:mn-bound}`, `truncatedMean_bound_eq5`):
     `|m_n(t)| ≤ √10 n^{-(q + λ + 5) / 2}`.
   - **Equation (6)** (`\label{eq:Delta-decomp}`, `boundaryError_decomp_eq6`): on the good event
     `G_n = ⋂_{k=1}^L F_k`, `\Delta_n(l, t) = n^{-λ / 2} ∑_{k=1}^l D'_k(t) + n^{-λ / 2} l m_n(t)`
     with `|n^{-λ / 2} l m_n(t)| ≤ n^{-3 / 2}`.
   - **Equation (7)** (`\label{eq:Dk-bound}`, `truncatedCenteredProcess_bound_eq7`):
     `|D'_k(t)| ≤ 2 a_n` surely.
2. **Section 4.3.1 (`Partial sums on a grid`, lines 376–403)**:
   - **Equation (8)** (`\label{eq:grid-bound}`, `prob_grid_boundaryError_gt_le_eq8`):
     Hoeffding inequality (Lemma 5.2) and a union bound over `(l, i) ∈ [0, L] × [0, M]`
     (`M = ⌈n^{λ + 3}⌉₊`) yield failure probability `≤ 9 n^{-q - 1}`.
3. **Section 4.3.2 (`Between grid points`, lines 404–430)**:
   - Combining the `(H2)` Lipschitz increment bound (`≤ n^{-2}`), vertical-slice Borell–TIS
     (Lemma 5.1, `≤ 4 n^{-q - 1}`), and Equation (8) (`≤ 9 n^{-q - 1}`) yields
     `prob_max_boundaryError_gt_le_thirteen` (`≤ 13 n^{-q - 1}`) and **Equation (4)**
     (`\label{eq:bound-Delta}`, `IsBrownianSheet.prob_max_boundaryError_gt_le`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_23347

/-! ### 1. Time grid points `t_i = i / M` -/

/-- Uniform time grid point `t_i = i / M` in `ℝ≥0` (Section 4.3.1, line 378). -/
def timeGridPoint (M i : ℕ) : ℝ≥0 :=
  Real.toNNReal ((i : ℝ) / (M : ℝ))

/-- Definitional expansion of `timeGridPoint`. -/
theorem timeGridPoint_def (M i : ℕ) :
    timeGridPoint M i = Real.toNNReal ((i : ℝ) / (M : ℝ)) := by rfl

/-- Real coercion of `timeGridPoint M i`. -/
@[simp]
theorem coe_timeGridPoint (M i : ℕ) :
    (timeGridPoint M i : ℝ) = (i : ℝ) / (M : ℝ) :=
  Real.coe_toNNReal _ (by positivity)

/-- `timeGridPoint M 0 = 0`. -/
@[simp]
theorem timeGridPoint_zero (M : ℕ) : timeGridPoint M 0 = 0 := by
  ext
  simp

/-- For `i ≤ M` and `0 < M`, `timeGridPoint M i ≤ 1`. -/
theorem timeGridPoint_le_one {M i : ℕ} (hM : 0 < M) (hi : i ≤ M) :
    timeGridPoint M i ≤ 1 := by
  rw [← NNReal.coe_le_coe, coe_timeGridPoint, NNReal.coe_one,
    div_le_one (by exact_mod_cast hM)]
  exact_mod_cast hi

/-- Monotonicity of `i ↦ timeGridPoint M i`. -/
theorem timeGridPoint_mono (M : ℕ) : Monotone (timeGridPoint M) := by
  intro i₁ i₂ hi
  rw [← NNReal.coe_le_coe, coe_timeGridPoint, coe_timeGridPoint]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hi) (by positivity)

/-! ### 2. Equations (5), (6), and (7): Truncation and mean shift estimates -/

section TruncationEstimates

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Equation (5)** (`\label{eq:mn-bound}`, Section 4.3, line 355):
under `P(sup_{t ∈ [0,1]} |D_k(t)| > a) ≤ n^{-(q + λ + 7)}`, the truncated mean
`m_n(t) = 𝔼[D_k(t) 1_{F_k}]` satisfies
`|m_n(t)| ≤ √10 n^{-(q + λ + 5) / 2}` for all `t ∈ [0, 1]` and `n ≥ 2`. -/
theorem truncatedMean_bound_eq5 {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    {lam q a : ℝ} {n k : ℕ}
    (hW : IsBrownianSheet W P) (h : IsOneParamTransportApprox W wtWn lam P)
    (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkL : k ≤ stripCount lam n)
    (hfail : P.real (truncationEvent (stripApproxError W wtWn lam n k) a)ᶜ ≤
      (n : ℝ) ^ (-(q + lam + 7)))
    {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) 1) :
    |truncatedMean (stripApproxError W wtWn lam n k) P a t| ≤
      Real.sqrt 10 * (n : ℝ) ^ (-(q + lam + 5) / 2) := by
  have := hW.isProbabilityMeasure
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  set D := stripApproxError W wtWn lam n k
  set Y : Ω → ℝ := fun ω ↦ (n : ℝ) + unitIntervalSupAbs (rescaledStripBM W lam n k) ω
  have hY_bound : ∀ᵐ ω ∂P, unitIntervalSupAbs D ω ≤ Y ω := by
    filter_upwards [h.h2_bound n k hk1 hkL] with ω hω
    rw [unitIntervalSupAbs_le_iff (h.continuous_stripApproxError hW n k ω)]
    intro u hu
    have h1 : |wtWn n k u ω| ≤ (n : ℝ) := hω u hu.2
    have h2 : |rescaledStripBM W lam n k u ω| ≤ unitIntervalSupAbs (rescaledStripBM W lam n k) ω :=
      le_unitIntervalSupAbs_of_mem_Icc (hW.continuous_rescaledStripBM lam n k ω) hu
    calc |D u ω| = |wtWn n k u ω - rescaledStripBM W lam n k u ω| := by
            dsimp only [D]; rw [stripApproxError_apply]
      _ ≤ |wtWn n k u ω| + |rescaledStripBM W lam n k u ω| := abs_sub _ _
      _ ≤ (n : ℝ) + unitIntervalSupAbs (rescaledStripBM W lam n k) ω := add_le_add h1 h2
  let D' : ℝ≥0 → Ω → ℝ := fun u ω ↦ D (min u 1) ω
  have hD'_meas : ∀ u, Measurable (D' u) := fun u ↦ h.measurable_stripApproxError hW n k (min u 1)
  have hD'_cont : ∀ ω, Continuous (D' · ω) := fun ω ↦
    (h.continuous_stripApproxError hW n k ω).comp (continuous_id.min continuous_const)
  have hD'_int : ∀ u, Integrable (D' u) P := fun u ↦
    h.integrable_stripApproxError hW n k hk1 hkL (min_le_right u 1)
  have hD'_mean : ∀ u ∈ Set.Icc (0 : ℝ≥0) 1, P[D' u] = 0 := fun u hu ↦ by
    have hmin : min u 1 = u := min_eq_left hu.2
    simpa only [D', hmin] using h.integral_stripApproxError hW n k hk1 hkL hu.2
  have hsup_eq : ∀ ω, unitIntervalSupAbs D' ω = unitIntervalSupAbs D ω := fun ω ↦ by
    rw [unitIntervalSupAbs_def, unitIntervalSupAbs_def]
    congr 1
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, by simp [D', min_eq_left hu.2]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, by simp [D', min_eq_left hu.2]⟩
  have hF_eq : truncationEvent D' a = truncationEvent D a := by
    ext ω
    simp only [mem_truncationEvent_iff, hsup_eq ω]
  have hm_eq : truncatedMean D' P a t = truncatedMean D P a t := by
    rw [truncatedMean_def, truncatedMean_def, hF_eq]
    congr 1
    ext ω
    simp [D', min_eq_left ht.2]
  have hY_bound' : ∀ᵐ ω ∂P, unitIntervalSupAbs D' ω ≤ Y ω := by
    filter_upwards [hY_bound] with ω hω
    rwa [hsup_eq ω]
  have htrunc := abs_truncatedMean_le hD'_meas hD'_cont hD'_int hD'_mean
    (hW.integrable_rescaledStripBM_majorant lam hn_pos_nat hk1)
    (hW.integrable_rescaledStripBM_majorant_sq lam hn_pos_nat hk1)
    hY_bound' a ht
  rw [hm_eq, hF_eq] at htrunc
  have hY2 : ∫ ω, (Y ω) ^ 2 ∂P ≤ 10 * (n : ℝ) ^ 2 :=
    hW.integral_rescaledStripBM_majorant_sq_le lam hn hk1
  have hsqrt_Y2 : Real.sqrt (∫ ω, (Y ω) ^ 2 ∂P) ≤ Real.sqrt 10 * (n : ℝ) := by
    calc Real.sqrt (∫ ω, (Y ω) ^ 2 ∂P)
        ≤ Real.sqrt (10 * (n : ℝ) ^ 2) := Real.sqrt_le_sqrt hY2
      _ = Real.sqrt 10 * Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 10 * (n : ℝ) := by rw [Real.sqrt_sq hn_pos.le]
  have hsqrt_fail : Real.sqrt (P.real (truncationEvent D a)ᶜ) ≤
      (n : ℝ) ^ (-(q + lam + 7) / 2) := by
    calc Real.sqrt (P.real (truncationEvent D a)ᶜ)
        ≤ Real.sqrt ((n : ℝ) ^ (-(q + lam + 7))) := Real.sqrt_le_sqrt hfail
      _ = ((n : ℝ) ^ (-(q + lam + 7))) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ = (n : ℝ) ^ (-(q + lam + 7) / 2) := by
          rw [← Real.rpow_mul hn_pos.le]
          congr 1
          ring
  calc |truncatedMean D P a t|
      ≤ Real.sqrt (∫ ω, (Y ω) ^ 2 ∂P) * Real.sqrt (P.real (truncationEvent D a)ᶜ) := htrunc
    _ ≤ (Real.sqrt 10 * (n : ℝ)) * (n : ℝ) ^ (-(q + lam + 7) / 2) :=
        mul_le_mul hsqrt_Y2 hsqrt_fail (Real.sqrt_nonneg _) (by positivity)
    _ = Real.sqrt 10 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(q + lam + 7) / 2)) := by
        rw [Real.rpow_one]; ring
    _ = Real.sqrt 10 * (n : ℝ) ^ (-(q + lam + 5) / 2) := by
        rw [← Real.rpow_add hn_pos]
        congr 2
        ring

/-- **Equation (6)** (`\label{eq:Delta-decomp}`, Section 4.3, line 361):
on the good event `G_n = ⋂_{k=1}^L F_k`, for `0 ≤ l ≤ L` and `t ∈ [0, 1]`,
`\Delta_n(l, t) = n^{-λ / 2} ∑_{k=1}^l D'_k(t) + n^{-λ / 2} l m_n(t)`,
and for `n ≥ 4`, `q > 0`, `λ > 0`, `|n^{-λ / 2} l m_n(t)| ≤ n^{-3 / 2}`. -/
theorem boundaryError_decomp_eq6 {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    {lam q a : ℝ} {n l : ℕ}
    (hW : IsBrownianSheet W P) (h : IsOneParamTransportApprox W wtWn lam P)
    (hlam : 0 < lam) (hq : 0 < q) (hn : 4 ≤ n) (hl : l ≤ stripCount lam n)
    (hfail : ∀ k, 1 ≤ k → k ≤ stripCount lam n →
      P.real (truncationEvent (stripApproxError W wtWn lam n k) a)ᶜ ≤
        (n : ℝ) ^ (-(q + lam + 7)))
    {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) 1) {ω : Ω}
    (hω : ω ∈ ⋂ k ∈ Finset.Icc 1 (stripCount lam n),
      truncationEvent (stripApproxError W wtWn lam n k) a) :
    boundaryError W wtWn lam n l t ω =
      (n : ℝ) ^ (-(lam / 2)) *
        (∑ k ∈ Finset.Icc 1 l,
          truncatedCenteredProcess (stripApproxError W wtWn lam n k) P a t ω) +
      (n : ℝ) ^ (-(lam / 2)) * (l : ℝ) *
        truncatedMean (stripApproxError W wtWn lam n 1) P a t ∧
    |(n : ℝ) ^ (-(lam / 2)) * (l : ℝ) *
      truncatedMean (stripApproxError W wtWn lam n 1) P a t| ≤
      (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hn_pos_nat : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have h1L : 1 ≤ stripCount lam n := one_le_stripCount (by omega) hlam.le
  constructor
  · rw [hW.boundaryError_eq_mul_sum wtWn lam hn_pos_nat hl t ω]
    have hsum : ∑ k ∈ Finset.Icc 1 l, stripApproxError W wtWn lam n k t ω =
        (∑ k ∈ Finset.Icc 1 l,
          truncatedCenteredProcess (stripApproxError W wtWn lam n k) P a t ω) +
        (l : ℝ) * truncatedMean (stripApproxError W wtWn lam n 1) P a t := by
      have hterm : ∀ k ∈ Finset.Icc 1 l,
          stripApproxError W wtWn lam n k t ω =
            truncatedCenteredProcess (stripApproxError W wtWn lam n k) P a t ω +
              truncatedMean (stripApproxError W wtWn lam n 1) P a t := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkL : k ≤ stripCount lam n := (Finset.mem_Icc.mp hk).2.trans hl
        have hmem : ω ∈ truncationEvent (stripApproxError W wtWn lam n k) a := by
          have hk_mem : k ∈ Finset.Icc 1 (stripCount lam n) := Finset.mem_Icc.mpr ⟨hk1, hkL⟩
          exact Set.mem_iInter₂.mp hω k hk_mem
        have hm_eq : truncatedMean (stripApproxError W wtWn lam n k) P a t =
            truncatedMean (stripApproxError W wtWn lam n 1) P a t :=
          IdentDistrib.truncatedMean_eq
            (h.continuous_stripApproxError hW n k) (h.continuous_stripApproxError hW n 1)
            (h.identDistrib_stripApproxError n k hk1 hkL) a t
        rw [truncatedCenteredProcess_apply, Set.indicator_of_mem hmem, hm_eq]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.Icc 1 l).card = l := by rw [Nat.card_Icc]; omega
      rw [hcard]
    rw [hsum]
    ring
  · have hm_le := truncatedMean_bound_eq5 hW h hn2 le_rfl h1L (hfail 1 le_rfl h1L) ht
    have hl_le : (l : ℝ) ≤ (n : ℝ) ^ lam :=
      (Nat.cast_le.mpr hl).trans (stripCount_cast_le lam n)
    have hcoeff_nonneg : 0 ≤ (n : ℝ) ^ (-(lam / 2)) := by positivity
    have hmul_le : (n : ℝ) ^ (-(lam / 2)) * (l : ℝ) ≤ (n : ℝ) ^ (lam / 2) := by
      calc (n : ℝ) ^ (-(lam / 2)) * (l : ℝ)
          ≤ (n : ℝ) ^ (-(lam / 2)) * (n : ℝ) ^ lam :=
            mul_le_mul_of_nonneg_left hl_le hcoeff_nonneg
        _ = (n : ℝ) ^ (lam / 2) := by
            rw [← Real.rpow_add hn_pos]
            congr 1; ring
    have hsqrt10_le : Real.sqrt 10 ≤ (n : ℝ) ^ ((q + 2) / 2) := by
      have h10 : Real.sqrt 10 ≤ 4 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
      have hexp : (1 : ℝ) ≤ (q + 2) / 2 := by linarith
      calc Real.sqrt 10 ≤ (n : ℝ) := h10.trans hn4
        _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ ((q + 2) / 2) := Real.rpow_le_rpow_of_exponent_le hn1 hexp
    rw [abs_mul, abs_mul, abs_of_nonneg hcoeff_nonneg, abs_of_nonneg (Nat.cast_nonneg l)]
    calc (n : ℝ) ^ (-(lam / 2)) * (l : ℝ) *
          |truncatedMean (stripApproxError W wtWn lam n 1) P a t|
        ≤ (n : ℝ) ^ (lam / 2) * (Real.sqrt 10 * (n : ℝ) ^ (-(q + lam + 5) / 2)) :=
          mul_le_mul hmul_le hm_le (abs_nonneg _) (by positivity)
      _ = Real.sqrt 10 * ((n : ℝ) ^ (lam / 2) * (n : ℝ) ^ (-(q + lam + 5) / 2)) := by ring
      _ = Real.sqrt 10 * (n : ℝ) ^ (-(q + 5) / 2) := by
          rw [← Real.rpow_add hn_pos]
          congr 2; ring
      _ ≤ (n : ℝ) ^ ((q + 2) / 2) * (n : ℝ) ^ (-(q + 5) / 2) :=
          mul_le_mul_of_nonneg_right hsqrt10_le (by positivity)
      _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]
          congr 1; ring

/-- **Equation (7)** (`\label{eq:Dk-bound}`, Section 4.3, line 369):
for `α > 0`, `a_n = α r_n`, and `n ≥ max 4 ⌈√10 / α⌉₊`, every truncated centered error satisfies
`|D'_k(t, ω)| ≤ 2 a_n` surely for all `1 ≤ k ≤ L`, `t ∈ [0, 1]`, and `ω`. -/
theorem truncatedCenteredProcess_bound_eq7 {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ} {lam q α : ℝ} {n k : ℕ}
    (hW : IsBrownianSheet W P) (h : IsOneParamTransportApprox W wtWn lam P)
    (hlam : 0 < lam) (hq : 0 < q) (hα : 0 < α)
    (hn4 : 4 ≤ n) (hnα : Real.sqrt 10 / α ≤ (n : ℝ))
    (hk1 : 1 ≤ k) (hkL : k ≤ stripCount lam n)
    (hfail : P.real (truncationEvent (stripApproxError W wtWn lam n k) (α * oneParamRate n))ᶜ ≤
      (n : ℝ) ^ (-(q + lam + 7)))
    {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) 1) (ω : Ω) :
    |truncatedCenteredProcess (stripApproxError W wtWn lam n k) P (α * oneParamRate n) t ω| ≤
      2 * (α * oneParamRate n) := by
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have ha_nonneg : 0 ≤ α * oneParamRate n := mul_nonneg hα.le (oneParamRate_pos (by omega)).le
  have h1 := abs_truncatedCenteredProcess_le (P := P)
    (h.continuous_stripApproxError hW n k ω) ha_nonneg ht
  have hm_le := truncatedMean_bound_eq5 hW h hn2 hk1 hkL hfail ht
  have hsqrt10 : Real.sqrt 10 ≤ α * (n : ℝ) := by
    have := (div_le_iff₀ hα).mp hnα
    linarith
  have hpow_le : (n : ℝ) ^ (-(q + lam + 5) / 2) ≤ (n : ℝ) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hm_le_a : |truncatedMean (stripApproxError W wtWn lam n k) P (α * oneParamRate n) t| ≤
      α * oneParamRate n := by
    calc |truncatedMean (stripApproxError W wtWn lam n k) P (α * oneParamRate n) t|
        ≤ Real.sqrt 10 * (n : ℝ) ^ (-(q + lam + 5) / 2) := hm_le
      _ ≤ (α * (n : ℝ)) * (n : ℝ) ^ (-2 : ℝ) :=
          mul_le_mul hsqrt10 hpow_le (by positivity) (by positivity)
      _ = α * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-2 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = α * (n : ℝ)⁻¹ := by
          rw [← Real.rpow_add hn_pos, show (1 : ℝ) + (-2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      _ ≤ α * oneParamRate n := mul_le_mul_of_nonneg_left (inv_le_oneParamRate hn3) hα.le
  linarith

end TruncationEstimates

/-! ### 3. Section 4.3.1: Partial sums on a grid (Equation (8)) -/

section GridBound

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Equation (8)** (`\label{eq:grid-bound}`, Section 4.3.1, lines 376–403):
with `M = ⌈n^{λ + 3}⌉₊`, `a_n = α r_n`, and `y_n = a_n √(8 (q + 2 λ + 4) log n)`,
the grid boundary errors exceed `y_n + n^{-3/2}` with probability at most `9 n^{-q - 1}`. -/
theorem prob_grid_boundaryError_gt_le_eq8 {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ} {lam q α : ℝ} {n : ℕ}
    (hW : IsBrownianSheet W P) (h : IsOneParamTransportApprox W wtWn lam P)
    (hlam : 0 < lam) (hq : 0 < q) (hα : 0 < α)
    (hn4 : 4 ≤ n) (hnα : Real.sqrt 10 / α ≤ (n : ℝ))
    (hfail : ∀ k, 1 ≤ k → k ≤ stripCount lam n →
      P.real (truncationEvent (stripApproxError W wtWn lam n k) (α * oneParamRate n))ᶜ ≤
        (n : ℝ) ^ (-(q + lam + 7))) :
    let L := stripCount lam n
    let M := ⌈(n : ℝ) ^ (lam + 3)⌉₊
    let a := α * oneParamRate n
    let y := a * Real.sqrt (8 * (q + 2 * lam + 4) * Real.log (n : ℝ))
    P.real {ω | ∃ l ∈ Finset.Icc 0 L, ∃ i ∈ Finset.Icc 0 M,
        y + (n : ℝ) ^ (-(3 / 2 : ℝ)) <
          |boundaryError W wtWn lam n l (timeGridPoint M i) ω|} ≤
      9 * (n : ℝ) ^ (-q - 1) := by
  have := hW.isProbabilityMeasure
  intro L M a y
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have ha_pos : 0 < a := mul_pos hα (oneParamRate_pos (by omega))
  have hy_pos : 0 < y := mul_pos ha_pos (Real.sqrt_pos.mpr (by positivity))
  have hM_pos_real : (0 : ℝ) < (n : ℝ) ^ (lam + 3) := Real.rpow_pos_of_pos hn_pos _
  have hM_pos : 0 < M := Nat.ceil_pos.mpr hM_pos_real
  set Gn : Set Ω := ⋂ k ∈ Finset.Icc 1 L, truncationEvent (stripApproxError W wtWn lam n k) a
  set pairs : Finset (ℕ × ℕ) := Finset.Icc 0 L ×ˢ Finset.Icc 0 M
  let S_pair : ℕ × ℕ → Set Ω := fun p ↦
    {ω | y < (n : ℝ) ^ (-(lam / 2)) *
      |∑ k ∈ Finset.Icc 1 p.1,
        truncatedCenteredProcess (stripApproxError W wtWn lam n k) P a (timeGridPoint M p.2) ω|}
  have hsub : {ω | ∃ l ∈ Finset.Icc 0 L, ∃ i ∈ Finset.Icc 0 M,
      y + (n : ℝ) ^ (-(3 / 2 : ℝ)) < |boundaryError W wtWn lam n l (timeGridPoint M i) ω|} ⊆
      Gnᶜ ∪ (⋃ p ∈ pairs, S_pair p) := by
    intro ω hω
    by_cases hG : ω ∈ Gn
    · right
      obtain ⟨l, hl, i, hi, hlt⟩ := hω
      have hlL : l ≤ L := (Finset.mem_Icc.mp hl).2
      have hiM : i ≤ M := (Finset.mem_Icc.mp hi).2
      have hti : timeGridPoint M i ∈ Set.Icc (0 : ℝ≥0) 1 :=
        ⟨zero_le, timeGridPoint_le_one hM_pos hiM⟩
      have ⟨hdec, hm_le⟩ := boundaryError_decomp_eq6 hW h hlam hq hn4 hlL hfail hti hG
      have htri : |boundaryError W wtWn lam n l (timeGridPoint M i) ω| ≤
          (n : ℝ) ^ (-(lam / 2)) *
            |∑ k ∈ Finset.Icc 1 l,
              truncatedCenteredProcess (stripApproxError W wtWn lam n k) P a
                (timeGridPoint M i) ω| +
            (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [hdec]
        have hcoeff : 0 ≤ (n : ℝ) ^ (-(lam / 2)) := by positivity
        have h1 := abs_add_le
          ((n : ℝ) ^ (-(lam / 2)) * ∑ k ∈ Finset.Icc 1 l,
            truncatedCenteredProcess (stripApproxError W wtWn lam n k) P a (timeGridPoint M i) ω)
          ((n : ℝ) ^ (-(lam / 2)) * (l : ℝ) *
            truncatedMean (stripApproxError W wtWn lam n 1) P a (timeGridPoint M i))
        rw [abs_mul ((n : ℝ) ^ (-(lam / 2))), abs_of_nonneg hcoeff] at h1
        dsimp only [a] at h1 ⊢
        linarith
      refine Set.mem_biUnion (x := (l, i)) (Finset.mem_product.mpr ⟨hl, hi⟩) ?_
      change y < _
      linarith
    · exact Or.inl hG
  have hGn_compl : P.real Gnᶜ ≤ (n : ℝ) ^ (-q - 1) := by
    have hcompl_eq : Gnᶜ = ⋃ k ∈ Finset.Icc 1 L,
        (truncationEvent (stripApproxError W wtWn lam n k) a)ᶜ := by
      simp [Gn]
    rw [hcompl_eq]
    have hcard : ((Finset.Icc 1 L).card : ℝ) ≤ (n : ℝ) ^ lam := by
      have hc : (Finset.Icc 1 L).card = L := by rw [Nat.card_Icc]; omega
      rw [hc]
      exact stripCount_cast_le lam n
    calc P.real (⋃ k ∈ Finset.Icc 1 L, (truncationEvent (stripApproxError W wtWn lam n k) a)ᶜ)
        ≤ ∑ k ∈ Finset.Icc 1 L, P.real (truncationEvent (stripApproxError W wtWn lam n k) a)ᶜ :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ Finset.Icc 1 L, (n : ℝ) ^ (-(q + lam + 7)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          exact hfail k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
      _ = ((Finset.Icc 1 L).card : ℝ) * (n : ℝ) ^ (-(q + lam + 7)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ lam * (n : ℝ) ^ (-(q + lam + 7)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (n : ℝ) ^ (-q - 7) := by
          rw [← Real.rpow_add hn_pos]
          congr 1; ring
      _ ≤ (n : ℝ) ^ (-q - 1) :=
          Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith)
  have hpair_tail : ∀ p ∈ pairs, P.real (S_pair p) ≤ 2 * (n : ℝ) ^ (-(q + 2 * lam + 4)) := by
    intro ⟨l, i⟩ hp
    have hlL : l ≤ L := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).2
    have hiM : i ≤ M := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).2
    have hti : timeGridPoint M i ∈ Set.Icc (0 : ℝ≥0) 1 :=
      ⟨zero_le, timeGridPoint_le_one hM_pos hiM⟩
    by_cases hl0 : l = 0
    · subst hl0
      have hempty : S_pair (0, i) = ∅ := by
        ext ω
        simp only [S_pair, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have : Finset.Icc 1 0 = ∅ := by decide
        rw [this, Finset.sum_empty, abs_zero, mul_zero]
        exact hy_pos.le
      rw [hempty, measureReal_empty]
      positivity
    · have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl0
      have hindep_full := h.iIndepFun_stripApproxError n
      have htrunc_indep := iIndepFun_truncatedCenteredProcess
        (D := fun (k : {k : ℕ // 1 ≤ k ∧ k ≤ L}) ↦ stripApproxError W wtWn lam n k.1)
        (fun k ↦ h.continuous_stripApproxError hW n k.1) hindep_full a (timeGridPoint M i)
      let emb : Finset.Icc 1 l → {k : ℕ // 1 ≤ k ∧ k ≤ L} :=
        fun k ↦ ⟨k.1, (Finset.mem_Icc.mp k.2).1, (Finset.mem_Icc.mp k.2).2.trans hlL⟩
      have hemb_inj : Function.Injective emb := by
        intro k₁ k₂ heq
        exact Subtype.ext (congrArg (fun x : {k : ℕ // 1 ≤ k ∧ k ≤ L} ↦ x.1) heq)
      have hindep_l : iIndepFun (fun k : Finset.Icc 1 l ↦
          truncatedCenteredProcess (stripApproxError W wtWn lam n k.1) P a (timeGridPoint M i)) P :=
        htrunc_indep.precomp hemb_inj
      have hmeas_l : ∀ k ∈ Finset.Icc 1 l,
          AEMeasurable (truncatedCenteredProcess (stripApproxError W wtWn lam n k) P a
            (timeGridPoint M i)) P := fun k _ ↦
        (measurable_truncatedCenteredProcess (h.measurable_stripApproxError hW n k)
          (h.continuous_stripApproxError hW n k) a (timeGridPoint M i)).aemeasurable
      have hmean_l : ∀ k ∈ Finset.Icc 1 l,
          P[truncatedCenteredProcess (stripApproxError W wtWn lam n k) P a
            (timeGridPoint M i)] = 0 := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkL : k ≤ L := (Finset.mem_Icc.mp hk).2.trans hlL
        let D' : ℝ≥0 → Ω → ℝ := fun u ω ↦ stripApproxError W wtWn lam n k (min u 1) ω
        have hsup_eq : ∀ ω, unitIntervalSupAbs D' ω =
            unitIntervalSupAbs (stripApproxError W wtWn lam n k) ω := fun ω ↦ by
          rw [unitIntervalSupAbs_def, unitIntervalSupAbs_def]
          congr 1; ext z
          constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by simp [D', min_eq_left hu.2]⟩)
        have hF_eq : truncationEvent D' a =
            truncationEvent (stripApproxError W wtWn lam n k) a := by
          ext ω; simp only [mem_truncationEvent_iff, hsup_eq ω]
        have hproc_eq : truncatedCenteredProcess D' P a (timeGridPoint M i) =
            truncatedCenteredProcess (stripApproxError W wtWn lam n k) P a (timeGridPoint M i) := by
          ext ω
          rw [truncatedCenteredProcess_apply, truncatedCenteredProcess_apply,
            truncatedMean_def, truncatedMean_def, hF_eq]
          have hmin : min (timeGridPoint M i) 1 = timeGridPoint M i := min_eq_left hti.2
          have hfn : D' (timeGridPoint M i) =
              stripApproxError W wtWn lam n k (timeGridPoint M i) := by
            ext ω'; simp [D', hmin]
          rw [hfn]
        rw [← hproc_eq]
        exact integral_truncatedCenteredProcess_eq_zero
          (fun u ↦ h.measurable_stripApproxError hW n k (min u 1))
          (fun ω ↦ (h.continuous_stripApproxError hW n k ω).comp
            (continuous_id.min continuous_const))
          (fun u ↦ h.integrable_stripApproxError hW n k hk1 hkL (min_le_right u 1))
          a (timeGridPoint M i)
      have hbound_l : ∀ k ∈ Finset.Icc 1 l, ∀ᵐ ω ∂P,
          |truncatedCenteredProcess (stripApproxError W wtWn lam n k) P a
            (timeGridPoint M i) ω| ≤ 2 * a := fun k hk ↦
        Eventually.of_forall fun ω ↦
          truncatedCenteredProcess_bound_eq7 hW h hlam hq hα hn4 hnα
            (Finset.mem_Icc.mp hk).1 ((Finset.mem_Icc.mp hk).2.trans hlL)
            (hfail k (Finset.mem_Icc.mp hk).1 ((Finset.mem_Icc.mp hk).2.trans hlL)) hti ω
      have hset_eq : S_pair (l, i) =
          {ω | y * (n : ℝ) ^ (lam / 2) <
            |∑ k ∈ Finset.Icc 1 l,
              truncatedCenteredProcess (stripApproxError W wtWn lam n k) P a
                (timeGridPoint M i) ω|} := by
        ext ω
        simp only [S_pair, Set.mem_ofPred_eq]
        have hpos : 0 < (n : ℝ) ^ (lam / 2) := Real.rpow_pos_of_pos hn_pos _
        have hinv : (n : ℝ) ^ (-(lam / 2)) = ((n : ℝ) ^ (lam / 2))⁻¹ :=
          Real.rpow_neg hn_pos.le (lam / 2)
        rw [hinv, inv_mul_eq_div, lt_div_iff₀ hpos]
      rw [hset_eq]
      have hhoef := hoeffding_inequality hl1 hindep_l hmeas_l hmean_l
        (c := 2 * a) (by positivity) hbound_l
        (x := y * (n : ℝ) ^ (lam / 2)) (by positivity)
      have hexp_le : -((y * (n : ℝ) ^ (lam / 2)) ^ 2) / (2 * (l : ℝ) * (2 * a) ^ 2) ≤
          -(q + 2 * lam + 4) * Real.log (n : ℝ) := by
        have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
        have hl_le : (l : ℝ) ≤ (n : ℝ) ^ lam :=
          (Nat.cast_le.mpr hlL).trans (stripCount_cast_le lam n)
        have hpow_sq : ((n : ℝ) ^ (lam / 2)) ^ 2 = (n : ℝ) ^ lam := by
          rw [sq, ← Real.rpow_add hn_pos, add_halves]
        have hy_sq : y ^ 2 = a ^ 2 * (8 * (q + 2 * lam + 4) * Real.log (n : ℝ)) := by
          dsimp only [y]
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hdenom_pos : 0 < 2 * (l : ℝ) * (2 * a) ^ 2 := by positivity
        have hnum_eq : (y * (n : ℝ) ^ (lam / 2)) ^ 2 =
            (2 * (n : ℝ) ^ lam * (2 * a) ^ 2) * ((q + 2 * lam + 4) * Real.log (n : ℝ)) := by
          rw [mul_pow, hy_sq, hpow_sq]
          ring
        have hratio : ((q + 2 * lam + 4) * Real.log (n : ℝ)) ≤
            (y * (n : ℝ) ^ (lam / 2)) ^ 2 / (2 * (l : ℝ) * (2 * a) ^ 2) := by
          rw [le_div_iff₀ hdenom_pos, hnum_eq]
          have h1 : 2 * (l : ℝ) * (2 * a) ^ 2 ≤ 2 * (n : ℝ) ^ lam * (2 * a) ^ 2 := by
            have : 0 ≤ 2 * (2 * a) ^ 2 := by positivity
            nlinarith
          have h2 : 0 ≤ (q + 2 * lam + 4) * Real.log (n : ℝ) := by positivity
          nlinarith
        rw [neg_div]
        linarith
      calc P.real {ω | y * (n : ℝ) ^ (lam / 2) <
            |∑ k ∈ Finset.Icc 1 l,
              truncatedCenteredProcess (stripApproxError W wtWn lam n k) P a
                (timeGridPoint M i) ω|}
          ≤ 2 * Real.exp (-((y * (n : ℝ) ^ (lam / 2)) ^ 2) / (2 * (l : ℝ) * (2 * a) ^ 2)) := hhoef
        _ ≤ 2 * Real.exp (-(q + 2 * lam + 4) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
        _ = 2 * (n : ℝ) ^ (-(q + 2 * lam + 4)) := by
            rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
  have hpairs_card : (pairs.card : ℝ) ≤ 4 * (n : ℝ) ^ (2 * lam + 3) := by
    have hc : pairs.card = (L + 1) * (M + 1) := by
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, tsub_zero, tsub_zero]
    rw [hc]
    push_cast
    have hL1 : (L : ℝ) + 1 ≤ 2 * (n : ℝ) ^ lam := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ lam := Real.one_le_rpow hn1.le hlam.le
      linarith [stripCount_cast_le lam n]
    have hM1 : (M : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (lam + 3) := by
      have hM_lt : (M : ℝ) < (n : ℝ) ^ (lam + 3) + 1 := Nat.ceil_lt_add_one hM_pos_real.le
      have hge2 : (2 : ℝ) ≤ (n : ℝ) ^ (lam + 3) := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
        calc (2 : ℝ) ≤ (n : ℝ) := hn2
          _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (n : ℝ) ^ (lam + 3) := Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith)
      linarith
    calc ((L : ℝ) + 1) * ((M : ℝ) + 1)
        ≤ (2 * (n : ℝ) ^ lam) * (2 * (n : ℝ) ^ (lam + 3)) :=
          mul_le_mul hL1 hM1 (by positivity) (by positivity)
      _ = 4 * ((n : ℝ) ^ lam * (n : ℝ) ^ (lam + 3)) := by ring
      _ = 4 * (n : ℝ) ^ (2 * lam + 3) := by
          rw [← Real.rpow_add hn_pos]
          congr 2; ring
  have hunion_pairs : P.real (⋃ p ∈ pairs, S_pair p) ≤ 8 * (n : ℝ) ^ (-q - 1) := by
    calc P.real (⋃ p ∈ pairs, S_pair p)
        ≤ ∑ p ∈ pairs, P.real (S_pair p) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ pairs, (2 * (n : ℝ) ^ (-(q + 2 * lam + 4))) := Finset.sum_le_sum hpair_tail
      _ = (pairs.card : ℝ) * (2 * (n : ℝ) ^ (-(q + 2 * lam + 4))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (n : ℝ) ^ (2 * lam + 3)) * (2 * (n : ℝ) ^ (-(q + 2 * lam + 4))) :=
          mul_le_mul_of_nonneg_right hpairs_card (by positivity)
      _ = 8 * ((n : ℝ) ^ (2 * lam + 3) * (n : ℝ) ^ (-(q + 2 * lam + 4))) := by ring
      _ = 8 * (n : ℝ) ^ (-q - 1) := by
          rw [← Real.rpow_add hn_pos]
          congr 2; ring
  calc P.real {ω | ∃ l ∈ Finset.Icc 0 L, ∃ i ∈ Finset.Icc 0 M,
        y + (n : ℝ) ^ (-(3 / 2 : ℝ)) < |boundaryError W wtWn lam n l (timeGridPoint M i) ω|}
      ≤ P.real (Gnᶜ ∪ (⋃ p ∈ pairs, S_pair p)) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real Gnᶜ + P.real (⋃ p ∈ pairs, S_pair p) := measureReal_union_le _ _
    _ ≤ (n : ℝ) ^ (-q - 1) + 8 * (n : ℝ) ^ (-q - 1) := add_le_add hGn_compl hunion_pairs
    _ = 9 * (n : ℝ) ^ (-q - 1) := by ring

end GridBound

/-! ### 4. Section 4.3.2: Between grid points and Equation (4) (`\label{eq:bound-Delta}`) -/

section BetweenGridPoints

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Explicit `13 n^{-q - 1}` bound for `max_{0 ≤ l ≤ L} sup_{t ∈ [0, 1]} |\Delta_n(l, t)|`
combining Equation (8) (`≤ 9 n^{-q - 1}`) and the between-grid estimate (`≤ 4 n^{-q - 1}`)
(Section 4.3.2, lines 404–430). -/
theorem prob_max_boundaryError_gt_le_thirteen {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ} {lam q : ℝ}
    (hW : IsBrownianSheet W P) (h : IsOneParamTransportApprox W wtWn lam P)
    (hlam : 0 < lam) (hq : 0 < q) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ 4 ≤ n₀ ∧ ∀ n ≥ n₀,
      P.real {ω | C * oneParamRate n * Real.sqrt (Real.log (n : ℝ)) <
          (Finset.Icc 0 (stripCount lam n)).sup' (nonempty_Icc_zero_stripCount lam n)
            (fun l ↦ unitIntervalSupAbs (boundaryError W wtWn lam n l) ω)} ≤
        13 * (n : ℝ) ^ (-q - 1) := by
  have := hW.isProbabilityMeasure
  obtain ⟨α, nq, hα_pos, hnq3, hrate⟩ := h.h3_rate (q + lam + 7) (by linarith)
  set m := ∫ ω', unitSquareSupAbs W ω' ∂P
  have hm_nonneg : 0 ≤ m := hW.integral_unitSquareSupAbs_nonneg
  let C : ℝ := α * Real.sqrt (8 * (q + 2 * lam + 4)) + 2 + m +
    Real.sqrt (2 * (q + lam + 4)) + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ α * Real.sqrt (8 * (q + 2 * lam + 4)) := by positivity
    have h2 : 0 ≤ Real.sqrt (2 * (q + lam + 4)) := Real.sqrt_nonneg _
    dsimp only [C]
    linarith
  let n₀ : ℕ := max nq (max 4 ⌈Real.sqrt 10 / α⌉₊)
  refine ⟨C, n₀, hC_pos, le_trans (le_max_left _ _) (le_max_right _ _), fun n hn ↦ ?_⟩
  have hn_nq : nq ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : 4 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : 3 ≤ n := by omega
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hnα : Real.sqrt 10 / α ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn))
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := one_le_log_natCast hn3
  have hsqrt_log_ge : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hlog_ge
  have hfail : ∀ k, 1 ≤ k → k ≤ stripCount lam n →
      P.real (truncationEvent (stripApproxError W wtWn lam n k) (α * oneParamRate n))ᶜ ≤
        (n : ℝ) ^ (-(q + lam + 7)) := by
    intro k hk1 hkL
    have heq : (truncationEvent (stripApproxError W wtWn lam n k) (α * oneParamRate n))ᶜ =
        {ω | α * oneParamRate n <
          sSup ((fun t ↦ |stripApproxError W wtWn lam n k t ω|) '' Set.Icc (0 : ℝ≥0) 1)} := by
      ext ω
      simp [truncationEvent_def]
    rw [heq]
    exact hrate n hn_nq k hk1 hkL
  set L := stripCount lam n
  set M := ⌈(n : ℝ) ^ (lam + 3)⌉₊
  have hM_pos_real : (0 : ℝ) < (n : ℝ) ^ (lam + 3) := Real.rpow_pos_of_pos hn_pos _
  have hM_pos : 0 < M := Nat.ceil_pos.mpr hM_pos_real
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hM_ge : (n : ℝ) ^ (lam + 3) ≤ (M : ℝ) := Nat.le_ceil _
  set a := α * oneParamRate n
  set y := a * Real.sqrt (8 * (q + 2 * lam + 4) * Real.log (n : ℝ))
  set x := Real.sqrt (2 * (q + lam + 4) * Real.log (n : ℝ))
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
  set cM : ℝ≥0 := Real.toNNReal ((M : ℝ)⁻¹)
  have hcM_coe : (cM : ℝ) = (M : ℝ)⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hcM_ne : cM ≠ 0 := by
    intro h0
    have : (cM : ℝ) = 0 := by rw [h0]; rfl
    rw [hcM_coe] at this
    exact (inv_pos.mpr hM_real_pos).ne' this
  set gridBad : Set Ω := {ω | ∃ l ∈ Finset.Icc 0 L, ∃ i ∈ Finset.Icc 0 M,
    y + (n : ℝ) ^ (-(3 / 2 : ℝ)) < |boundaryError W wtWn lam n l (timeGridPoint M i) ω|}
  set vertBad : Set Ω := ⋃ i ∈ Finset.range M,
    {ω | m + x < unitSquareSupAbs
      (Papers.arxiv_2610_23347.vertIncrementSheet W (timeGridPoint M i) cM) ω}
  set lipBad : Set Ω := ⋃ k ∈ Finset.Icc 1 L,
    {ω | ¬ ∀ t t' : ℝ≥0, t ≤ 1 → t' ≤ 1 →
      |wtWn n k t ω - wtWn n k t' ω| ≤ (n : ℝ) * |(t : ℝ) - (t' : ℝ)|}
  have hgridBad : P.real gridBad ≤ 9 * (n : ℝ) ^ (-q - 1) :=
    prob_grid_boundaryError_gt_le_eq8 hW h hlam hq hα_pos hn4 hnα hfail
  have hlipBad : P.real lipBad = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    calc P.real lipBad
        ≤ ∑ k ∈ Finset.Icc 1 L, P.real {ω | ¬ ∀ t t' : ℝ≥0, t ≤ 1 → t' ≤ 1 →
            |wtWn n k t ω - wtWn n k t' ω| ≤ (n : ℝ) * |(t : ℝ) - (t' : ℝ)|} :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ _ ∈ Finset.Icc 1 L, (0 : ℝ) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hae := h.h2_lipschitz n k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
          rw [ae_iff] at hae
          rw [Measure.real_def, hae, ENNReal.toReal_zero]
      _ = 0 := Finset.sum_const_zero
  have hvertBad : P.real vertBad ≤ 4 * (n : ℝ) ^ (-q - 1) := by
    have hvert_tail : ∀ i ∈ Finset.range M,
        P.real {ω | m + x < unitSquareSupAbs
          (Papers.arxiv_2610_23347.vertIncrementSheet W (timeGridPoint M i) cM) ω} ≤
          2 * (n : ℝ) ^ (-(q + lam + 4)) := by
      intro i _
      have hVi : IsBrownianSheet
          (Papers.arxiv_2610_23347.vertIncrementSheet W (timeGridPoint M i) cM) P :=
        hW.vertIncrementSheet (timeGridPoint M i) hcM_ne
      have hm_eq : ∫ ω', unitSquareSupAbs
          (Papers.arxiv_2610_23347.vertIncrementSheet W (timeGridPoint M i) cM) ω' ∂P = m :=
        hVi.integral_unitSquareSupAbs_eq hW
      have htail := hVi.measureReal_unitSquareSupAbs_gt_le hx_pos
      rw [hm_eq] at htail
      have hexp : Real.exp (-x ^ 2 / 2) = (n : ℝ) ^ (-(q + lam + 4)) := by
        have hx2 : x ^ 2 = 2 * (q + lam + 4) * Real.log (n : ℝ) :=
          Real.sq_sqrt (by positivity)
        rw [hx2]
        have hdiv : -(2 * (q + lam + 4) * Real.log (n : ℝ)) / 2 =
            -(q + lam + 4) * Real.log (n : ℝ) := by ring
        rw [hdiv, Real.rpow_def_of_pos hn_pos, mul_comm]
      rwa [hexp] at htail
    have hM_le : (M : ℝ) ≤ 2 * (n : ℝ) ^ (lam + 3) := by
      have hlt : (M : ℝ) < (n : ℝ) ^ (lam + 3) + 1 := Nat.ceil_lt_add_one hM_pos_real.le
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (lam + 3) := Real.one_le_rpow hn1.le (by linarith)
      linarith
    calc P.real vertBad
        ≤ ∑ i ∈ Finset.range M, P.real {ω | m + x < unitSquareSupAbs
            (Papers.arxiv_2610_23347.vertIncrementSheet W (timeGridPoint M i) cM) ω} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ Finset.range M, (2 * (n : ℝ) ^ (-(q + lam + 4))) := Finset.sum_le_sum hvert_tail
      _ = (M : ℝ) * (2 * (n : ℝ) ^ (-(q + lam + 4))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * (n : ℝ) ^ (lam + 3)) * (2 * (n : ℝ) ^ (-(q + lam + 4))) :=
          mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ = 4 * ((n : ℝ) ^ (lam + 3) * (n : ℝ) ^ (-(q + lam + 4))) := by ring
      _ = 4 * (n : ℝ) ^ (-q - 1) := by
          rw [← Real.rpow_add hn_pos]
          congr 2; ring
  have hM_inv_sqrt : (Real.sqrt (M : ℝ))⁻¹ ≤ oneParamRate n := by
    have hM_ge_sq : (n : ℝ) ^ 2 ≤ (M : ℝ) := by
      calc (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        _ ≤ (n : ℝ) ^ (lam + 3) := Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith)
        _ ≤ (M : ℝ) := hM_ge
    have hsqrt_ge : (n : ℝ) ≤ Real.sqrt (M : ℝ) := by
      simpa [Real.sqrt_sq hn_pos.le] using Real.sqrt_le_sqrt hM_ge_sq
    have hinv_le : (Real.sqrt (M : ℝ))⁻¹ ≤ (n : ℝ)⁻¹ :=
      inv_anti₀ hn_pos hsqrt_ge
    exact hinv_le.trans (inv_le_oneParamRate hn3)
  have htotal_le : (y + (n : ℝ) ^ (-(3 / 2 : ℝ))) + ((n : ℝ) ^ (-2 : ℝ)) +
      (Real.sqrt (M : ℝ))⁻¹ * (m + x) ≤
      C * oneParamRate n * Real.sqrt (Real.log (n : ℝ)) := by
    have hr_pos : 0 < oneParamRate n := oneParamRate_pos (by omega)
    have h1 : y = α * Real.sqrt (8 * (q + 2 * lam + 4)) * oneParamRate n *
        Real.sqrt (Real.log (n : ℝ)) := by
      dsimp only [y, a]
      rw [Real.sqrt_mul (by positivity)]
      ring
    have h2 : (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ oneParamRate n * Real.sqrt (Real.log (n : ℝ)) :=
      (rpow_neg_three_halves_le_oneParamRate hn3).trans
        (le_mul_of_one_le_right hr_pos.le hsqrt_log_ge)
    have h3 : (n : ℝ) ^ (-2 : ℝ) ≤ oneParamRate n * Real.sqrt (Real.log (n : ℝ)) := by
      have hn2_le : (n : ℝ) ^ (-2 : ℝ) ≤ (n : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hn1.le (by norm_num)
      exact (hn2_le.trans (inv_le_oneParamRate hn3)).trans
        (le_mul_of_one_le_right hr_pos.le hsqrt_log_ge)
    have h4 : (Real.sqrt (M : ℝ))⁻¹ * (m + x) ≤
        (m + Real.sqrt (2 * (q + lam + 4))) * oneParamRate n * Real.sqrt (Real.log (n : ℝ)) := by
      have hmx : m + x ≤ (m + Real.sqrt (2 * (q + lam + 4))) * Real.sqrt (Real.log (n : ℝ)) := by
        dsimp only [x]
        rw [Real.sqrt_mul (by positivity)]
        have hm1 : m ≤ m * Real.sqrt (Real.log (n : ℝ)) :=
          le_mul_of_one_le_right hm_nonneg hsqrt_log_ge
        linarith
      calc (Real.sqrt (M : ℝ))⁻¹ * (m + x)
          ≤ oneParamRate n * ((m + Real.sqrt (2 * (q + lam + 4))) *
              Real.sqrt (Real.log (n : ℝ))) :=
            mul_le_mul hM_inv_sqrt hmx (by positivity) hr_pos.le
        _ = (m + Real.sqrt (2 * (q + lam + 4))) * oneParamRate n *
              Real.sqrt (Real.log (n : ℝ)) := by ring
    have h5 : 0 ≤ oneParamRate n * Real.sqrt (Real.log (n : ℝ)) := by positivity
    dsimp only [C]
    nlinarith
  have hsub : {ω | C * oneParamRate n * Real.sqrt (Real.log (n : ℝ)) <
      (Finset.Icc 0 L).sup' (nonempty_Icc_zero_stripCount lam n)
        (fun l ↦ unitIntervalSupAbs (boundaryError W wtWn lam n l) ω)} ⊆
      gridBad ∪ (vertBad ∪ lipBad) := by
    intro ω hω
    by_contra hnot
    have hngrid : ω ∉ gridBad := fun hg ↦ hnot (Or.inl hg)
    have hnvert : ω ∉ vertBad := fun hv ↦ hnot (Or.inr (Or.inl hv))
    have hnlip : ω ∉ lipBad := fun hl ↦ hnot (Or.inr (Or.inr hl))
    have hsup_le : (Finset.Icc 0 L).sup' (nonempty_Icc_zero_stripCount lam n)
        (fun l ↦ unitIntervalSupAbs (boundaryError W wtWn lam n l) ω) ≤
        C * oneParamRate n * Real.sqrt (Real.log (n : ℝ)) := by
      refine Finset.sup'_le _ _ fun l hl ↦ ?_
      have hlL : l ≤ L := (Finset.mem_Icc.mp hl).2
      rw [unitIntervalSupAbs_le_iff (hW.continuous_boundaryError h hn_pos_nat hlL ω)]
      intro t ht
      let i : ℕ := min (M - 1) ⌊(t : ℝ) * (M : ℝ)⌋₊
      have hi_lt : i < M := Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM_pos Nat.one_pos)
      have hi_le : i ≤ M := hi_lt.le
      have hti_mem : i ∈ Finset.Icc 0 M := Finset.mem_Icc.mpr ⟨Nat.zero_le _, hi_le⟩
      have hti_le_t : timeGridPoint M i ≤ t := by
        rw [← NNReal.coe_le_coe, coe_timeGridPoint, div_le_iff₀ hM_real_pos]
        have h1 : (i : ℝ) ≤ (⌊(t : ℝ) * (M : ℝ)⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
        exact h1.trans (Nat.floor_le (by positivity))
      have ht_le_ti1 : t ≤ timeGridPoint M (i + 1) := by
        rw [← NNReal.coe_le_coe, coe_timeGridPoint, le_div_iff₀ hM_real_pos]
        by_cases hcase : ⌊(t : ℝ) * (M : ℝ)⌋₊ ≤ M - 1
        · have hi_eq : i = ⌊(t : ℝ) * (M : ℝ)⌋₊ := min_eq_right hcase
          rw [hi_eq, Nat.cast_add, Nat.cast_one]
          exact (Nat.lt_floor_add_one _).le
        · have hi_eq : i = M - 1 := min_eq_left (by omega)
          have hi1 : i + 1 = M := by omega
          rw [hi1]
          have ht1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht.2
          simpa using mul_le_mul_of_nonneg_right ht1 hM_real_pos.le
      have hgrid_pt : |boundaryError W wtWn lam n l (timeGridPoint M i) ω| ≤
          y + (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        by_contra hgt
        exact hngrid ⟨l, hl, i, hti_mem, not_le.mp hgt⟩
      have hdt_le : |(t : ℝ) - (timeGridPoint M i : ℝ)| ≤ (M : ℝ)⁻¹ := by
        rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hti_le_t))]
        have h1 : (t : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / (M : ℝ) := by
          simpa [coe_timeGridPoint] using NNReal.coe_le_coe.mpr ht_le_ti1
        rw [coe_timeGridPoint]
        have hsplit : ((i + 1 : ℕ) : ℝ) / (M : ℝ) - (i : ℝ) / (M : ℝ) = (M : ℝ)⁻¹ := by
          push_cast; field_simp [hM_real_pos.ne']; ring
        linarith
      have hlip_term : |sheetApprox wtWn lam n (stripGridPoint lam n l, t) ω -
          sheetApprox wtWn lam n (stripGridPoint lam n l, timeGridPoint M i) ω| ≤
          (n : ℝ) ^ (-2 : ℝ) := by
        rw [sheetApprox_stripGridPoint wtWn lam hn_pos_nat hlL,
          sheetApprox_stripGridPoint wtWn lam hn_pos_nat hlL,
          stripBoundaryApprox_eq_mul_sum, stripBoundaryApprox_eq_mul_sum,
          ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
        have hsum_le : |∑ k ∈ Finset.Icc 1 l, (wtWn n k t ω - wtWn n k (timeGridPoint M i) ω)| ≤
            (l : ℝ) * ((n : ℝ) * (M : ℝ)⁻¹) := by
          calc |∑ k ∈ Finset.Icc 1 l, (wtWn n k t ω - wtWn n k (timeGridPoint M i) ω)|
              ≤ ∑ k ∈ Finset.Icc 1 l, |wtWn n k t ω - wtWn n k (timeGridPoint M i) ω| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ ∈ Finset.Icc 1 l, ((n : ℝ) * (M : ℝ)⁻¹) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hk_mem : k ∈ Finset.Icc 1 L :=
                  Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hlL⟩
                have hklip : ∀ u v : ℝ≥0, u ≤ 1 → v ≤ 1 →
                    |wtWn n k u ω - wtWn n k v ω| ≤ (n : ℝ) * |(u : ℝ) - (v : ℝ)| := by
                  by_contra hbad
                  exact hnlip (Set.mem_biUnion hk_mem hbad)
                exact (hklip t (timeGridPoint M i) ht.2 (timeGridPoint_le_one hM_pos hi_le)).trans
                  (mul_le_mul_of_nonneg_left hdt_le hn_pos.le)
            _ = (l : ℝ) * ((n : ℝ) * (M : ℝ)⁻¹) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                have hc : (Finset.Icc 1 l).card = l := by rw [Nat.card_Icc]; omega
                rw [hc]
        have hl_le : (l : ℝ) ≤ (n : ℝ) ^ lam :=
          (Nat.cast_le.mpr hlL).trans (stripCount_cast_le lam n)
        have hMinv : (M : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(lam + 3)) := by
          rw [Real.rpow_neg hn_pos.le]
          exact inv_anti₀ hM_pos_real hM_ge
        calc (n : ℝ) ^ (-(lam / 2)) *
              |∑ k ∈ Finset.Icc 1 l, (wtWn n k t ω - wtWn n k (timeGridPoint M i) ω)|
            ≤ (n : ℝ) ^ (-(lam / 2)) * ((l : ℝ) * ((n : ℝ) * (M : ℝ)⁻¹)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ ≤ (n : ℝ) ^ (-(lam / 2)) * ((n : ℝ) ^ lam * ((n : ℝ) * (n : ℝ) ^ (-(lam + 3)))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul hl_le (mul_le_mul_of_nonneg_left hMinv hn_pos.le)
                (by positivity) (by positivity)
          _ = (n : ℝ) ^ (-(lam / 2)) * (n : ℝ) ^ lam *
                ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(lam + 3))) := by
              rw [Real.rpow_one]; ring
          _ = (n : ℝ) ^ (-(lam / 2) - 2) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
              congr 1; ring
          _ ≤ (n : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith)
      have hsheet_term : |W (stripGridPoint lam n l, t) ω -
          W (stripGridPoint lam n l, timeGridPoint M i) ω| ≤
          (Real.sqrt (M : ℝ))⁻¹ * (m + x) := by
        let ρ : ℝ≥0 := Real.toNNReal (((t : ℝ) - (timeGridPoint M i : ℝ)) * (M : ℝ))
        have hρ_coe : (ρ : ℝ) = ((t : ℝ) - (timeGridPoint M i : ℝ)) * (M : ℝ) :=
          Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hti_le_t))
            hM_real_pos.le)
        have hρ_le : ρ ≤ 1 := by
          rw [← NNReal.coe_le_coe, hρ_coe, NNReal.coe_one]
          have hsub_le : (t : ℝ) - (timeGridPoint M i : ℝ) ≤ (M : ℝ)⁻¹ := by
            rwa [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hti_le_t))] at hdt_le
          calc ((t : ℝ) - (timeGridPoint M i : ℝ)) * (M : ℝ)
              ≤ (M : ℝ)⁻¹ * (M : ℝ) := mul_le_mul_of_nonneg_right hsub_le hM_real_pos.le
            _ = 1 := inv_mul_cancel₀ hM_real_pos.ne'
        have ht_eq : timeGridPoint M i + cM * ρ = t := by
          ext
          push_cast
          rw [hcM_coe, hρ_coe]
          have hc : (M : ℝ)⁻¹ * (((t : ℝ) - (timeGridPoint M i : ℝ)) * (M : ℝ)) =
              (t : ℝ) - (timeGridPoint M i : ℝ) := by
            field_simp [hM_real_pos.ne']
          rw [hc]; ring
        have hsl_le : stripGridPoint lam n l ≤ 1 := by
          rw [← NNReal.coe_le_coe, coe_stripGridPoint, NNReal.coe_one,
            div_le_one (Real.rpow_pos_of_pos hn_pos lam)]
          exact (Nat.cast_le.mpr hlL).trans (stripCount_cast_le lam n)
        have hVi_cont : Continuous
            (Papers.arxiv_2610_23347.vertIncrementSheet W (timeGridPoint M i) cM · ω) :=
          (hW.vertIncrementSheet (timeGridPoint M i) hcM_ne).continuous ω
        have hVi_sup : |Papers.arxiv_2610_23347.vertIncrementSheet W (timeGridPoint M i) cM
            (stripGridPoint lam n l, ρ) ω| ≤
            unitSquareSupAbs
              (Papers.arxiv_2610_23347.vertIncrementSheet W (timeGridPoint M i) cM) ω :=
          le_unitSquareSupAbs_of_mem hVi_cont ⟨⟨zero_le, hsl_le⟩, ⟨zero_le, hρ_le⟩⟩
        have hVi_mx : unitSquareSupAbs
            (Papers.arxiv_2610_23347.vertIncrementSheet W (timeGridPoint M i) cM) ω ≤
            m + x := by
          by_contra hgt
          exact hnvert (Set.mem_biUnion (Finset.mem_range.mpr hi_lt) (not_le.mp hgt))
        have hsqrt_cM : Real.sqrt (cM : ℝ) = (Real.sqrt (M : ℝ))⁻¹ := by
          rw [hcM_coe, Real.sqrt_inv]
        have hsqrt_M_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_real_pos
        have hval : |W (stripGridPoint lam n l, t) ω -
            W (stripGridPoint lam n l, timeGridPoint M i) ω| =
            (Real.sqrt (M : ℝ))⁻¹ *
              |Papers.arxiv_2610_23347.vertIncrementSheet W (timeGridPoint M i) cM
                (stripGridPoint lam n l, ρ) ω| := by
          rw [vertIncrementSheet_apply, ht_eq, hsqrt_cM, inv_inv, abs_mul,
            abs_of_pos hsqrt_M_pos, ← mul_assoc, inv_mul_cancel₀ hsqrt_M_pos.ne', one_mul]
        rw [hval]
        exact mul_le_mul_of_nonneg_left (hVi_sup.trans hVi_mx) (inv_nonneg.mpr hsqrt_M_pos.le)
      have hdiff_le : |boundaryError W wtWn lam n l t ω -
          boundaryError W wtWn lam n l (timeGridPoint M i) ω| ≤
          (n : ℝ) ^ (-2 : ℝ) + (Real.sqrt (M : ℝ))⁻¹ * (m + x) := by
        have hrew : boundaryError W wtWn lam n l t ω -
            boundaryError W wtWn lam n l (timeGridPoint M i) ω =
            (sheetApprox wtWn lam n (stripGridPoint lam n l, t) ω -
              sheetApprox wtWn lam n (stripGridPoint lam n l, timeGridPoint M i) ω) -
            (W (stripGridPoint lam n l, t) ω -
              W (stripGridPoint lam n l, timeGridPoint M i) ω) := by
          rw [boundaryError_apply, boundaryError_apply]
          ring
        rw [hrew]
        exact (abs_sub _ _).trans (add_le_add hlip_term hsheet_term)
      have htri : |boundaryError W wtWn lam n l t ω| ≤
          |boundaryError W wtWn lam n l (timeGridPoint M i) ω| +
            |boundaryError W wtWn lam n l t ω -
              boundaryError W wtWn lam n l (timeGridPoint M i) ω| := by
        have hsplit : boundaryError W wtWn lam n l t ω =
            boundaryError W wtWn lam n l (timeGridPoint M i) ω +
              (boundaryError W wtWn lam n l t ω -
                boundaryError W wtWn lam n l (timeGridPoint M i) ω) := by ring
        conv_lhs => rw [hsplit]
        exact abs_add_le _ _
      linarith
    exact not_lt_of_ge hsup_le hω
  calc P.real {ω | C * oneParamRate n * Real.sqrt (Real.log (n : ℝ)) <
        (Finset.Icc 0 L).sup' (nonempty_Icc_zero_stripCount lam n)
          (fun l ↦ unitIntervalSupAbs (boundaryError W wtWn lam n l) ω)}
      ≤ P.real (gridBad ∪ (vertBad ∪ lipBad)) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real gridBad + P.real (vertBad ∪ lipBad) := measureReal_union_le _ _
    _ ≤ P.real gridBad + (P.real vertBad + P.real lipBad) :=
        add_le_add le_rfl (measureReal_union_le _ _)
    _ ≤ 9 * (n : ℝ) ^ (-q - 1) + (4 * (n : ℝ) ^ (-q - 1) + 0) := by
        rw [hlipBad]
        linarith
    _ = 13 * (n : ℝ) ^ (-q - 1) := by ring

/-- **Equation (4)** (`\label{eq:bound-Delta}`, Section 4.1 & 4.3, lines 314–316 and 429):
for every `λ > 0` and `q > 0`, there exist `C > 0` and `n₀` such that for all `n ≥ n₀`,
`P(max_{0 ≤ l ≤ L} sup_{t ∈ [0, 1]} |\Delta_n(l, t)| > C r_n √(log n)) ≤ n^{-q}`. -/
theorem IsBrownianSheet.prob_max_boundaryError_gt_le {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ} {lam q : ℝ}
    (hW : IsBrownianSheet W P) (h : IsOneParamTransportApprox W wtWn lam P)
    (hlam : 0 < lam) (hq : 0 < q) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ n ≥ n₀,
      P.real {ω | C * oneParamRate n * Real.sqrt (Real.log (n : ℝ)) <
          (Finset.Icc 0 (stripCount lam n)).sup' (nonempty_Icc_zero_stripCount lam n)
            (fun l ↦ unitIntervalSupAbs (boundaryError W wtWn lam n l) ω)} ≤
        (n : ℝ) ^ (-q) := by
  obtain ⟨C, n₀, hC_pos, _, h13⟩ := prob_max_boundaryError_gt_le_thirteen hW h hlam hq
  refine ⟨C, max n₀ 13, hC_pos, fun n hn ↦ ?_⟩
  have hn_n0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn13 : 13 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hle13 : 13 * (n : ℝ) ^ (-q - 1) ≤ (n : ℝ) ^ (-q) := by
    have hsplit : (n : ℝ) ^ (-q - 1) = (n : ℝ) ^ (-q) * (n : ℝ)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_neg_one]
    rw [hsplit]
    have hdiv : 13 * (n : ℝ)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hn_pos, one_mul]
      exact_mod_cast hn13
    calc 13 * ((n : ℝ) ^ (-q) * (n : ℝ)⁻¹)
        = (n : ℝ) ^ (-q) * (13 * (n : ℝ)⁻¹) := by ring
      _ ≤ (n : ℝ) ^ (-q) * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (n : ℝ) ^ (-q) := mul_one _
  exact (h13 n hn_n0).trans hle13

end BetweenGridPoints

end Papers.arxiv_2610_23347

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallory E. Gaspard, Naomi Ehrich Leonard,
   "A Framework for Exploring Social Interactions in Multiagent Decision-Making for Two-Queue
   Systems", arXiv:2603.27972, https://arxiv.org/abs/2603.27972. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27972.FiniteHitting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Theorem 1: Finite Expected Nash Hitting Time and Intended-Domain Witnesses

This module completes the proof of **Theorem 1** from Section 4 of
Gaspard and Leonard (`arXiv:2603.27972`) and constructs non-degenerate $N = 2$ intended-domain
systems satisfying all hypotheses simultaneously (both for $\lambda_i \ge 1$ and for small
damping $0 < \lambda_i < 1$ under box invariance).

## Main declarations

- `Papers.arxiv_2603_27972.prob_nashPostWaitTime_gt_le`: geometric tail decay
  $\mathbb{P}(\tau_{\mathcal{N}} - \tau_W > m) \le (1 - p_{\mathcal{N}})^m$.
- `Papers.arxiv_2603_27972.lintegral_nashPostWaitTime_le`: expected additional epochs bound
  $\mathbb{E}[\tau_{\mathcal{N}} - \tau_W] \le 1 / p_{\mathcal{N}}$.
- `Papers.arxiv_2603_27972.finite_expected_nash_hitting_time`: **Theorem 1**, proving
  $\mathbb{E}[\tau_{\mathcal{N}}] \le N / \zeta + 1 / p_{\mathcal{N}} < \infty$ together with
  almost-sure finiteness $\tau_{\mathcal{N}} < \infty$.
- `Papers.arxiv_2603_27972.theorem1_n2_intended_domain_witness`: concrete $N = 2$ nontrivial
  system ($\lambda_i = 4/3 \ge 1$) jointly inhabiting every hypothesis of Theorem 1.
- `Papers.arxiv_2603_27972.theorem1_n2_small_damping_witness`: concrete $N = 2$ nontrivial
  system with $0 < \lambda_i < 1$ jointly inhabiting every hypothesis of Theorem 1 via the
  small-input box-invariance condition `IsBoxInvariantFor`.

## Source correspondence

- Section 4, Theorem 1 (`conference_101719.tex:241-291`): `prob_nashPostWaitTime_gt_le`,
  `lintegral_nashPostWaitTime_le`, `finite_expected_nash_hitting_time`,
  `theorem1_n2_intended_domain_witness`, `theorem1_n2_small_damping_witness`.

## Formalization Notes

Theorem 1 invokes Lemmas 1 and 2 whenever $n_W^k = 0$ and $\mathcal{X}_k \notin \mathcal{N}$, and
implicitly uses the standing assumptions of Sections 2 and 4 ($\lambda_i > 0$ together with
`IsBoxInvariantFor p (queueImbalance ℓ : ℝ)` for $[-1, 1]^N$ invariance, $\omega_i, K, \alpha_i,
\gamma_i \ge 0$, $N \ge 1$, $|z^0_i| \le 1$, $|u_{0_i}|$ when $u_{0_i} < 0$, and zero-service
$\mu_A = \mu_B = 0$ ensuring $n_W^{k+1} \le n_W^k$). No extra $2 \le N$ restriction is needed,
because for $N = 1$ every cleared configuration ($n_W = 0$) automatically lies in $\mathcal{N}$.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2603_27972

/-! ### Part 3: Geometric Post-Wait Tail Decay and Theorem 1 -/

section Theorem1

variable {N : ℕ}

private lemma tsum_indicator_eq_toENNReal (τ : (ℕ → ABQMState N) → ℕ∞)
    (ω : ℕ → ABQMState N) :
    (τ ω : ℝ≥0∞) =
      ∑' m : ℕ, {ω' | (m : ℕ∞) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  cases h : τ ω with
  | top =>
    have hterm : ∀ m : ℕ,
        {ω' | (m : ℕ∞) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = 1 := fun m ↦
      Set.indicator_of_mem (by change (m : ℕ∞) < τ ω; simp [h]) _
    simp_rw [hterm]
    rw [ENat.toENNReal_top]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe k =>
    have hterm : ∀ m : ℕ,
        {ω' | (m : ℕ∞) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω =
          if m < k then (1 : ℝ≥0∞) else 0 := fun m ↦ by
      by_cases hm : m < k
      · have hmem : ω ∈ {ω' | (m : ℕ∞) < τ ω'} := by
          change (m : ℕ∞) < τ ω
          simpa [h] using hm
        simp [Set.indicator_of_mem hmem, hm]
      · have hnot : ω ∉ {ω' | (m : ℕ∞) < τ ω'} := by
          change ¬ (m : ℕ∞) < τ ω
          simpa [h] using hm
        simp [Set.indicator_of_notMem hnot, hm]
    simp_rw [hterm]
    rw [ENat.toENNReal_coe, tsum_eq_sum (s := Finset.range k) fun m hm ↦ by
      simp [Finset.mem_range.not.mp hm]]
    have hsum : (∑ m ∈ Finset.range k, if m < k then (1 : ℝ≥0∞) else 0) =
        ∑ _m ∈ Finset.range k, (1 : ℝ≥0∞) :=
      Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_range.mp hm]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma measurable_enat_toENNReal_of_measurableSet_gt
    (τ : (ℕ → ABQMState N) → ℕ∞) (hmeas : ∀ m : ℕ, MeasurableSet {ω | (m : ℕ∞) < τ ω}) :
    Measurable (fun ω ↦ (τ ω : ℝ≥0∞)) := by
  have hsup : (fun ω ↦ (τ ω : ℝ≥0∞)) =
      fun ω ↦ ⨆ n : ℕ,
        {ω' | (n : ℕ∞) < τ ω'}.indicator (fun _ ↦ ((n + 1 : ℕ) : ℝ≥0∞)) ω := by
    ext ω
    cases h : τ ω with
    | top =>
      rw [ENat.toENNReal_top]
      refine le_antisymm ?_ le_top
      rw [top_le_iff, eq_top_iff]
      refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
      obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt ha.ne
      have hmem : ω ∈ {ω' | (m : ℕ∞) < τ ω'} := by
        change (m : ℕ∞) < τ ω
        simp [h]
      have hterm : {ω' | (m : ℕ∞) < τ ω'}.indicator (fun _ ↦ ((m + 1 : ℕ) : ℝ≥0∞)) ω =
          ((m + 1 : ℕ) : ℝ≥0∞) := Set.indicator_of_mem hmem _
      have hm1 : (m : ℝ≥0∞) ≤ ((m + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.le_succ m
      exact hm.le.trans (hm1.trans (hterm ▸ le_iSup
        (fun n : ℕ ↦
          {ω' | (n : ℕ∞) < τ ω'}.indicator (fun _ ↦ ((n + 1 : ℕ) : ℝ≥0∞)) ω) m))
    | coe k =>
      rw [ENat.toENNReal_coe]
      refine le_antisymm ?_ ?_
      · cases k with
        | zero => simp
        | succ k =>
          have hmem : ω ∈ {ω' | (k : ℕ∞) < τ ω'} := by
            change (k : ℕ∞) < τ ω
            rw [h]
            exact_mod_cast Nat.lt_succ_self k
          have hterm : {ω' | (k : ℕ∞) < τ ω'}.indicator (fun _ ↦ ((k + 1 : ℕ) : ℝ≥0∞)) ω =
              ((k + 1 : ℕ) : ℝ≥0∞) := Set.indicator_of_mem hmem _
          exact hterm ▸ le_iSup
            (fun n : ℕ ↦
              {ω' | (n : ℕ∞) < τ ω'}.indicator (fun _ ↦ ((n + 1 : ℕ) : ℝ≥0∞)) ω) k
      · refine iSup_le fun n ↦ ?_
        by_cases hn : n < k
        · have hmem : ω ∈ {ω' | (n : ℕ∞) < τ ω'} := by
            change (n : ℕ∞) < τ ω
            rw [h]
            exact_mod_cast hn
          rw [Set.indicator_of_mem hmem]
          exact_mod_cast Nat.succ_le_of_lt hn
        · have hnot : ω ∉ {ω' | (n : ℕ∞) < τ ω'} := by
            change ¬ (n : ℕ∞) < τ ω
            rw [h]
            exact_mod_cast hn
          rw [Set.indicator_of_notMem hnot]
          exact zero_le
  rw [hsup]
  exact Measurable.iSup fun m ↦ measurable_const.indicator (hmeas m)

private lemma lintegral_enat_eq_tsum_tail (μ : Measure (ℕ → ABQMState N))
    (τ : (ℕ → ABQMState N) → ℕ∞)
    (hmeas : ∀ m : ℕ, MeasurableSet {ω | (m : ℕ∞) < τ ω}) :
    ∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ = ∑' m : ℕ, μ {ω | (m : ℕ∞) < τ ω} := by
  have heq : (fun ω ↦ (τ ω : ℝ≥0∞)) =
      fun ω ↦ ∑' m : ℕ, {ω' | (m : ℕ∞) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω :=
    funext (tsum_indicator_eq_toENNReal τ)
  rw [heq, lintegral_tsum]
  · refine tsum_congr fun m ↦ ?_
    rw [lintegral_indicator (hmeas m), setLIntegral_const, one_mul]
  · intro m
    exact (measurable_const.indicator (hmeas m)).aemeasurable

private lemma hasDerivAt_tanh_witness (x : ℝ) :
    HasDerivAt Real.tanh (1 / (Real.cosh x) ^ 2) x := by
  have hfun : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hdiv := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hnum : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    have hsq := Real.cosh_sq_sub_sinh_sq x
    linarith
  convert hdiv using 1
  rw [hnum, sq]

private lemma strictMono_tanh_witness : StrictMono Real.tanh := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_tanh_witness x).deriv]
  exact div_pos zero_lt_one (sq_pos_of_pos (Real.cosh_pos x))

private lemma dt_pos_of_threshold (p : NODParams N) (hN_pos : 0 < N) {mBar Δt_D : ℝ}
    (hm : 0 < mBar) (hlam : ∀ i, 0 < p.damping i)
    (hdt : ∀ i, (1 / p.damping i) *
      Real.log ((p.damping i + Real.tanh mBar) / Real.tanh mBar) < Δt_D) :
    0 < Δt_D := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN_pos
  let i₀ : Fin N := Classical.arbitrary (Fin N)
  have hlam₀ : 0 < p.damping i₀ := hlam i₀
  have hν : 0 < Real.tanh mBar := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hm) (Real.cosh_pos _)
  have hlog : 0 < Real.log ((p.damping i₀ + Real.tanh mBar) / Real.tanh mBar) :=
    Real.log_pos (by rw [one_lt_div hν]; linarith)
  exact lt_trans (mul_pos (one_div_pos.mpr hlam₀) hlog) (hdt i₀)

private lemma tanh_mBar_le_damping_of_two_le (p : NODParams N) (h2 : 2 ≤ N)
    (hinv : ∀ ℓ : Fin N → QueueLoc, IsBoxInvariantFor p (queueImbalance ℓ : ℝ))
    (hω : ∀ i, 0 ≤ p.selfWeight i) (hK : 0 ≤ p.attnGain)
    (hα : ∀ i, 0 ≤ p.socialWeight i) (hγ : ∀ i, 0 ≤ p.envWeight i) {mBar : ℝ}
    (hsuff : ∀ i, p.selfWeight i * (|p.basalAttn i| + p.attnGain) +
      p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2) :
    ∀ i, Real.tanh mBar ≤ p.damping i := by
  intro i
  let ℓ₀ : Fin N → QueueLoc := fun _ ↦ .A
  have hW : countW ℓ₀ = 0 := by simp [countW_def, ℓ₀]
  have hA : countA ℓ₀ = N := by simp [countA_def, ℓ₀]
  have hB : countB ℓ₀ = 0 := by simp [countB_def, ℓ₀]
  have himb : queueImbalance ℓ₀ = (N : ℤ) := by rw [queueImbalance_def, hA, hB]; simp
  have hnotN : ¬ inNashBand ℓ₀ := by
    intro hband
    have hle := hband.2
    have h1 : nashImbalanceBound N ≤ 1 := nashImbalanceBound_le_one N
    rw [himb, abs_of_nonneg (by positivity)] at hle
    omega
  have hpos_imb : 0 < (queueImbalance ℓ₀ : ℝ) := by
    rw [himb]; exact_mod_cast (by omega : 0 < N)
  have hσ : cheaperQueueDirection ℓ₀ = -1 := by
    rw [cheaperQueueDirection_def, Real.sign_of_pos hpos_imb]
  classical
  let z : Fin N → ℝ := fun j ↦ if j = i then -1 else 0
  have hz : ∀ j, |z j| ≤ 1 := fun j ↦ by by_cases h : j = i <;> simp [z, h]
  have halign := cheaperQueueInput_ge_of_abs_basalAttn hW hnotN hω hK hα hγ hsuff hz hz i
  rw [alignedInput_def, hσ] at halign
  have hin : nodInput p (queueImbalance ℓ₀ : ℝ) z z i ≤ -mBar := by linarith
  have ht1 : Real.tanh (nodInput p (queueImbalance ℓ₀ : ℝ) z z i) ≤ -Real.tanh mBar := by
    simpa [Real.tanh_neg] using strictMono_tanh_witness.monotone hin
  have hzi : z i = -1 := by simp [z]
  linarith [(hinv ℓ₀ z hz i).2 hzi]

private lemma nashHitTime_eq_waitPoolClearTime_of_card_le_one (hN1 : N ≤ 1)
    (ω : ℕ → ABQMState N) (hfin : waitPoolClearTime N ω ≠ ⊤) :
    nashHitTime N ω = waitPoolClearTime N ω := by
  obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hj' : waitPoolClearTime N ω = (j : ℕ) := hj.symm
  have hmemW : ω j ∈ waitPoolEmptySet N := by
    have hne : hittingAfter (fun k (x : ℕ → ABQMState N) ↦ x k) (waitPoolEmptySet N) 0 ω ≠ ⊤ := by
      rwa [← waitPoolClearTime_def]
    have hset := hittingAfter_mem_set_of_ne_top hne
    have huntop :
        (hittingAfter (fun k (x : ℕ → ABQMState N) ↦ x k) (waitPoolEmptySet N) 0 ω).untopA =
        j := by
      rw [← waitPoolClearTime_def, hj']; rfl
    simpa [huntop] using hset
  have hW0 : countW (ω j).2 = 0 := hmemW
  have himb1 : |queueImbalance (ω j).2| ≤ 1 := by
    rw [queueImbalance_def]
    have hA : (countA (ω j).2 : ℤ) ≤ 1 := by exact_mod_cast (countA_le (ω j).2).trans hN1
    have hB : (countB (ω j).2 : ℤ) ≤ 1 := by exact_mod_cast (countB_le (ω j).2).trans hN1
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hN_j : ω j ∈ nashBandStateSet N := by
    change inNashBand (ω j).2
    exact ⟨hW0, (abs_queueImbalance_le_nashImbalanceBound_iff hW0).mpr himb1⟩
  rw [nashHitTime_of_coe hj', hj']
  exact le_antisymm (hittingAfter_le_of_mem (le_refl j) hN_j) (le_hittingAfter ω)

private lemma thm1_params_bounds (p : NODParams N) (hN_pos : 0 < N) {mBar Δt_D ψ : ℝ}
    (hm : 0 < mBar) (hlam : ∀ i, 0 < p.damping i) (hm_le : ∀ i, Real.tanh mBar ≤ p.damping i)
    (hdt : ∀ i, (1 / p.damping i) *
      Real.log ((p.damping i + Real.tanh mBar) / Real.tanh mBar) < Δt_D)
    (hψ_lt : ψ < 1) :
    let β := uniformOpinionLowerBound p hN_pos mBar Δt_D
    let pN := nashHitMinProb N hN_pos β ψ
    0 < Δt_D ∧ 0 < β ∧ β < 1 ∧ 0 < pN ∧ pN ≤ 1 := by
  have hdt_pos : 0 < Δt_D := dt_pos_of_threshold p hN_pos hm hlam hdt
  have hβ_pos : 0 < uniformOpinionLowerBound p hN_pos mBar Δt_D :=
    uniformOpinionLowerBound_pos p hN_pos hlam hm hdt
  have hβ_lt : uniformOpinionLowerBound p hN_pos mBar Δt_D < 1 :=
    uniformOpinionLowerBound_lt_one p hN_pos hlam hm_le hdt_pos
  have hpN_pos : 0 < nashHitMinProb N hN_pos (uniformOpinionLowerBound p hN_pos mBar Δt_D) ψ :=
    nashHitMinProb_pos hN_pos hβ_pos hψ_lt
  have hpN_le : nashHitMinProb N hN_pos (uniformOpinionLowerBound p hN_pos mBar Δt_D) ψ ≤ 1 :=
    nashHitMinProb_le_one hN_pos hβ_lt.le
  exact ⟨hdt_pos, hβ_pos, hβ_lt, hpN_pos, hpN_le⟩

/-- Geometric tail decay for the post-waiting-pool hitting time $\Upsilon := \tau_{\mathcal{N}} -
\tau_W$ (**Theorem 1**, Eq. (14)):
$\mathbb{P}(\tau_{\mathcal{N}} - \tau_W > m) \le (1 - p_{\mathcal{N}})^m$ for all $m \in
\mathbb{N}$. -/
theorem prob_nashPostWaitTime_gt_le (p : NODParams N) (hN_pos : 0 < N)
    (Δt_D : ℝ) (s₀ : ABQMState N) (hs₀ : s₀ ∈ abqmOpinionBox N)
    {ζ : ℝ} (hζ : 0 < ζ)
    (hlam : ∀ i, 0 < p.damping i)
    (hinv : ∀ ℓ : Fin N → QueueLoc, IsBoxInvariantFor p (queueImbalance ℓ : ℝ))
    (hω : ∀ i, 0 ≤ p.selfWeight i) (hK : 0 ≤ p.attnGain)
    (hα : ∀ i, 0 ≤ p.socialWeight i) (hγ : ∀ i, 0 ≤ p.envWeight i)
    (hjoin : ∀ k : ℕ, ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), 0 < countW (ω k).2 →
      ∃ i : Fin N, (ω k).2 i = .W ∧ ζ ≤ |abqmNextOpinion p Δt_D (ω k) i|)
    {mBar ψ : ℝ} (hm : 0 < mBar)
    (hsuff : ∀ i, p.selfWeight i * (|p.basalAttn i| + p.attnGain) +
      p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2)
    (hdt : ∀ i, (1 / p.damping i) *
      Real.log ((p.damping i + Real.tanh mBar) / Real.tanh mBar) < Δt_D)
    (hψ_nn : 0 ≤ ψ) (hψ_lt : ψ < 1)
    (hupper : ∀ k : ℕ, ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀),
      countW (ω k).2 = 0 → ¬ inNashBand (ω k).2 →
        ∀ i, (if 0 < queueImbalance (ω k).2 then (ω k).2 i = .A else (ω k).2 i = .B) →
          |abqmNextOpinion p Δt_D (ω k) i| ≤ ψ)
    (m : ℕ) :
    abqmChainLaw p Δt_D s₀
        {ω | (m : ℕ∞) < nashHitTime N ω - waitPoolClearTime N ω} ≤
      ENNReal.ofReal
        ((1 - nashHitMinProb N hN_pos (uniformOpinionLowerBound p hN_pos mBar Δt_D) ψ) ^ m) := by
  let P := abqmChainLaw p Δt_D s₀
  let β := uniformOpinionLowerBound p hN_pos mBar Δt_D
  let pN := nashHitMinProb N hN_pos β ψ
  have hdt_pos : 0 < Δt_D := dt_pos_of_threshold p hN_pos hm hlam hdt
  have htop_null : P {ω | waitPoolClearTime N ω = ⊤} = 0 := by
    have hlt_top := (lintegral_waitPoolClearTime_le p Δt_D s₀ hζ hinv hdt_pos.le hs₀ hjoin).1
    rw [ae_iff] at hlt_top
    simpa [not_lt_top_iff] using hlt_top
  by_cases h2 : 2 ≤ N
  · have hm_le : ∀ i, Real.tanh mBar ≤ p.damping i :=
      tanh_mBar_le_damping_of_two_le p h2 hinv hω hK hα hγ hsuff
    obtain ⟨_, _, _, hpN_pos, hpN_le_one⟩ :=
      thm1_params_bounds p hN_pos hm hlam hm_le hdt hψ_lt
    have h1p_nonneg : 0 ≤ 1 - pN := sub_nonneg.mpr hpN_le_one
    have hslice_step : ∀ j r : ℕ,
        P {ω | waitPoolClearTime N ω = (j : ℕ) ∧ ((j + (r + 1) : ℕ) : ℕ∞) < nashHitTime N ω} ≤
          ENNReal.ofReal (1 - pN) *
            P {ω | waitPoolClearTime N ω = (j : ℕ) ∧ ((j + r : ℕ) : ℕ∞) < nashHitTime N ω} := by
      intro j r
      let B : Set (ℕ → ABQMState N) :=
        {ω | waitPoolClearTime N ω = (j : ℕ) ∧ ((j + r : ℕ) : ℕ∞) < nashHitTime N ω}
      let C : Set (ABQMState N) := (nashBandStateSet N)ᶜ
      have hB_m : MeasurableSet[Filtration.piLE (j + r)] B :=
        measurableSet_waitPoolClear_eq_and_nashHit_gt j r
      have hB_pi : MeasurableSet B := (Filtration.le _ (j + r)) _ hB_m
      have hC : MeasurableSet C := (measurableSet_nashBandStateSet N).compl
      have hsub_next :
          {ω | waitPoolClearTime N ω = (j : ℕ) ∧
              ((j + (r + 1) : ℕ) : ℕ∞) < nashHitTime N ω} ⊆
            B ∩ (fun ω : ℕ → ABQMState N ↦ ω (j + r + 1)) ⁻¹' C := by
        intro ω ⟨hW, hgt⟩
        refine ⟨⟨hW, lt_of_le_of_lt (by exact_mod_cast Nat.le_succ (j + r)) hgt⟩, ?_⟩
        change ω (j + r + 1) ∉ nashBandStateSet N
        rw [nashHitTime_of_coe hW] at hgt
        have hjr1 : j ≤ j + r + 1 := by omega
        have hnot : ω (j + r + 1) ∉ nashBandStateSet N := notMem_of_lt_hittingAfter hgt hjr1
        simpa [C] using hnot
      have hP_le :
          P {ω | waitPoolClearTime N ω = (j : ℕ) ∧
              ((j + (r + 1) : ℕ) : ℕ∞) < nashHitTime N ω} ≤
            ∫⁻ ω in B, abqmKernel p Δt_D (ω (j + r)) C ∂P := by
        calc
          P {ω | waitPoolClearTime N ω = (j : ℕ) ∧
              ((j + (r + 1) : ℕ) : ℕ∞) < nashHitTime N ω}
            ≤ P (B ∩ (fun ω : ℕ → ABQMState N ↦ ω (j + r + 1)) ⁻¹' C) := measure_mono hsub_next
          _ = ∫⁻ ω in B, abqmKernel p Δt_D (ω (j + r)) C ∂P := by
              change TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (abqmKernel p Δt_D)
                  (B ∩ (fun ω : ℕ → ABQMState N ↦ ω (j + r + 1)) ⁻¹' C) =
                ∫⁻ ω in B, abqmKernel p Δt_D (ω (j + r)) C
                  ∂(TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (abqmKernel p Δt_D))
              exact Measure.markovChainLaw_inter_preimage_eval_succ
                (Measure.dirac s₀) (abqmKernel p Δt_D) (j + r) hB_m hC
      have hae_ker : ∀ᵐ ω ∂P, ω ∈ B →
          abqmKernel p Δt_D (ω (j + r)) C ≤ ENNReal.ofReal (1 - pN) := by
        have hbox := markovChainLaw_ae_mem_opinionBox p Δt_D hinv hdt_pos.le hs₀
        have hmono := markovChainLaw_ae_countW_nonincreasing p Δt_D s₀
        have hup := hupper (j + r)
        filter_upwards [hbox, hmono, hup] with ω hω_box hω_mono hω_up hω_B
        obtain ⟨hW0, hnotN⟩ :=
          mem_waitPoolEmpty_and_not_inNashBand_of_nashHitTime_gt hω_B.1 hω_mono hω_B.2
        have hhit := abqmKernel_inNashBand_ge p hN_pos Δt_D (ω (j + r)) (hω_box (j + r))
          hW0 hnotN hlam (hinv (ω (j + r)).2) hω hK hα hγ hm hsuff hdt hψ_nn hψ_lt
          (hω_up hW0 hnotN)
        have hcompl_eq : abqmKernel p Δt_D (ω (j + r)) C =
            1 - abqmKernel p Δt_D (ω (j + r)) (nashBandStateSet N) := by
          change abqmKernel p Δt_D (ω (j + r)) (nashBandStateSet N)ᶜ = _
          rw [measure_compl (measurableSet_nashBandStateSet N) (measure_ne_top _ _), measure_univ]
        rw [hcompl_eq]
        calc
          1 - abqmKernel p Δt_D (ω (j + r)) (nashBandStateSet N)
            ≤ 1 - ENNReal.ofReal pN := tsub_le_tsub_left hhit 1
          _ = ENNReal.ofReal 1 - ENNReal.ofReal pN := by rw [ENNReal.ofReal_one]
          _ = ENNReal.ofReal (1 - pN) := (ENNReal.ofReal_sub 1 hpN_pos.le).symm
      calc
        P {ω | waitPoolClearTime N ω = (j : ℕ) ∧ ((j + (r + 1) : ℕ) : ℕ∞) < nashHitTime N ω}
          ≤ ∫⁻ ω in B, abqmKernel p Δt_D (ω (j + r)) C ∂P := hP_le
        _ ≤ ∫⁻ _ in B, ENNReal.ofReal (1 - pN) ∂P := setLIntegral_mono_ae' hB_pi hae_ker
        _ = ENNReal.ofReal (1 - pN) * P B := setLIntegral_const B _
    have hgeom_slice : ∀ r j : ℕ,
        P {ω | waitPoolClearTime N ω = (j : ℕ) ∧ ((j + r : ℕ) : ℕ∞) < nashHitTime N ω} ≤
          ENNReal.ofReal ((1 - pN) ^ r) * P {ω | waitPoolClearTime N ω = (j : ℕ)} := by
      intro r
      induction r with
      | zero =>
        intro j
        simp only [Nat.add_zero, pow_zero, ENNReal.ofReal_one, one_mul]
        exact measure_mono fun ω hω ↦ hω.1
      | succ r ih =>
        intro j
        calc
          P {ω | waitPoolClearTime N ω = (j : ℕ) ∧ ((j + (r + 1) : ℕ) : ℕ∞) < nashHitTime N ω}
            ≤ ENNReal.ofReal (1 - pN) *
                P {ω | waitPoolClearTime N ω = (j : ℕ) ∧ ((j + r : ℕ) : ℕ∞) < nashHitTime N ω} :=
              hslice_step j r
          _ ≤ ENNReal.ofReal (1 - pN) *
                (ENNReal.ofReal ((1 - pN) ^ r) * P {ω | waitPoolClearTime N ω = (j : ℕ)}) :=
              mul_le_mul_of_nonneg_left (ih j) zero_le
          _ = ENNReal.ofReal ((1 - pN) ^ (r + 1)) * P {ω | waitPoolClearTime N ω = (j : ℕ)} := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul h1p_nonneg, pow_succ']
    have hpart :
        {ω : ℕ → ABQMState N | ((m : ℕ∞) < nashHitTime N ω - waitPoolClearTime N ω)} ⊆
          {ω | waitPoolClearTime N ω = ⊤} ∪
            ⋃ j : ℕ, {ω | waitPoolClearTime N ω = (j : ℕ) ∧
              ((j + m : ℕ) : ℕ∞) < nashHitTime N ω} := by
      intro ω hω
      cases hW : waitPoolClearTime N ω with
      | top => left; exact hW
      | coe j =>
        right
        refine Set.mem_iUnion.mpr ⟨j, hW, ?_⟩
        change (m : ℕ∞) < nashHitTime N ω - waitPoolClearTime N ω at hω
        rw [hW, lt_tsub_iff_left] at hω
        simpa [Nat.cast_add] using hω
    have hdisj_j : Pairwise fun j₁ j₂ : ℕ ↦
        Disjoint {ω : ℕ → ABQMState N | waitPoolClearTime N ω = (j₁ : ℕ)}
          {ω : ℕ → ABQMState N | waitPoolClearTime N ω = (j₂ : ℕ)} := by
      intro j₁ j₂ hne
      refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
      change waitPoolClearTime N ω = (j₁ : ℕ) at h1
      change waitPoolClearTime N ω = (j₂ : ℕ) at h2
      rw [h1] at h2
      exact hne (ENat.natCast_inj.mp h2)
    have hmeas_j : ∀ j : ℕ, MeasurableSet {ω : ℕ → ABQMState N | waitPoolClearTime N ω = (j : ℕ)} :=
      fun j ↦ (Filtration.le _ j) _ ((isStoppingTime_waitPoolClearTime N).measurableSet_eq j)
    have hsum_j : ∑' j : ℕ, P {ω | waitPoolClearTime N ω = (j : ℕ)} ≤ 1 := by
      rw [← measure_iUnion hdisj_j hmeas_j]
      exact (measure_mono (Set.subset_univ _)).trans (by simp)
    calc
      P {ω | (m : ℕ∞) < nashHitTime N ω - waitPoolClearTime N ω}
        ≤ P ({ω | waitPoolClearTime N ω = ⊤} ∪
              ⋃ j : ℕ, {ω | waitPoolClearTime N ω = (j : ℕ) ∧
                ((j + m : ℕ) : ℕ∞) < nashHitTime N ω}) := measure_mono hpart
      _ ≤ P {ω | waitPoolClearTime N ω = ⊤} +
            P (⋃ j : ℕ, {ω | waitPoolClearTime N ω = (j : ℕ) ∧
              ((j + m : ℕ) : ℕ∞) < nashHitTime N ω}) := measure_union_le _ _
      _ ≤ 0 + ∑' j : ℕ, P {ω | waitPoolClearTime N ω = (j : ℕ) ∧
              ((j + m : ℕ) : ℕ∞) < nashHitTime N ω} := by
            rw [htop_null]
            exact add_le_add (le_refl 0) (measure_iUnion_le _)
      _ = ∑' j : ℕ, P {ω | waitPoolClearTime N ω = (j : ℕ) ∧
              ((j + m : ℕ) : ℕ∞) < nashHitTime N ω} := zero_add _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((1 - pN) ^ m) * P {ω | waitPoolClearTime N ω = (j : ℕ)} :=
            tsum_le_tsum fun j ↦ hgeom_slice m j
      _ = ENNReal.ofReal ((1 - pN) ^ m) * ∑' j : ℕ, P {ω | waitPoolClearTime N ω = (j : ℕ)} :=
            ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal ((1 - pN) ^ m) * 1 := mul_le_mul_of_nonneg_left hsum_j zero_le
      _ = ENNReal.ofReal ((1 - pN) ^ m) := mul_one _
  · have hN1 : N ≤ 1 := by omega
    cases m with
    | zero =>
      simp only [pow_zero, ENNReal.ofReal_one]
      exact (measure_mono (Set.subset_univ _)).trans (by simp)
    | succ r =>
      have hsub : {ω : ℕ → ABQMState N | ((r + 1 : ℕ) : ℕ∞) < nashHitTime N ω -
          waitPoolClearTime N ω} ⊆ {ω | waitPoolClearTime N ω = ⊤} := by
        intro ω hω
        by_contra hfin
        have heq := nashHitTime_eq_waitPoolClearTime_of_card_le_one hN1 ω hfin
        change ((r + 1 : ℕ) : ℕ∞) < nashHitTime N ω - waitPoolClearTime N ω at hω
        rw [heq, tsub_self] at hω
        exact not_lt_zero hω
      have hp0 : P {ω : ℕ → ABQMState N | ((r + 1 : ℕ) : ℕ∞) < nashHitTime N ω -
          waitPoolClearTime N ω} ≤ 0 := (measure_mono hsub).trans htop_null.le
      exact hp0.trans zero_le

/-- Post-waiting-pool expected hitting time bound
$\mathbb{E}[\tau_{\mathcal{N}} - \tau_W] \le 1 / p_{\mathcal{N}}$ (**Theorem 1**, Eq. (15)). -/
theorem lintegral_nashPostWaitTime_le (p : NODParams N) (hN_pos : 0 < N)
    (Δt_D : ℝ) (s₀ : ABQMState N) (hs₀ : s₀ ∈ abqmOpinionBox N)
    {ζ : ℝ} (hζ : 0 < ζ)
    (hlam : ∀ i, 0 < p.damping i)
    (hinv : ∀ ℓ : Fin N → QueueLoc, IsBoxInvariantFor p (queueImbalance ℓ : ℝ))
    (hω : ∀ i, 0 ≤ p.selfWeight i) (hK : 0 ≤ p.attnGain)
    (hα : ∀ i, 0 ≤ p.socialWeight i) (hγ : ∀ i, 0 ≤ p.envWeight i)
    (hjoin : ∀ k : ℕ, ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), 0 < countW (ω k).2 →
      ∃ i : Fin N, (ω k).2 i = .W ∧ ζ ≤ |abqmNextOpinion p Δt_D (ω k) i|)
    {mBar ψ : ℝ} (hm : 0 < mBar)
    (hsuff : ∀ i, p.selfWeight i * (|p.basalAttn i| + p.attnGain) +
      p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2)
    (hdt : ∀ i, (1 / p.damping i) *
      Real.log ((p.damping i + Real.tanh mBar) / Real.tanh mBar) < Δt_D)
    (hψ_nn : 0 ≤ ψ) (hψ_lt : ψ < 1)
    (hupper : ∀ k : ℕ, ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀),
      countW (ω k).2 = 0 → ¬ inNashBand (ω k).2 →
        ∀ i, (if 0 < queueImbalance (ω k).2 then (ω k).2 i = .A else (ω k).2 i = .B) →
          |abqmNextOpinion p Δt_D (ω k) i| ≤ ψ) :
    ∫⁻ ω, ((nashHitTime N ω - waitPoolClearTime N ω : ℕ∞) : ℝ≥0∞)
        ∂(abqmChainLaw p Δt_D s₀) ≤
      ENNReal.ofReal
        (1 / nashHitMinProb N hN_pos (uniformOpinionLowerBound p hN_pos mBar Δt_D) ψ) := by
  let P := abqmChainLaw p Δt_D s₀
  let β := uniformOpinionLowerBound p hN_pos mBar Δt_D
  let pN := nashHitMinProb N hN_pos β ψ
  have hdt_pos : 0 < Δt_D := dt_pos_of_threshold p hN_pos hm hlam hdt
  by_cases h2 : 2 ≤ N
  · have hm_le : ∀ i, Real.tanh mBar ≤ p.damping i :=
      tanh_mBar_le_damping_of_two_le p h2 hinv hω hK hα hγ hsuff
    obtain ⟨_, _, _, hpN_pos, hpN_le_one⟩ :=
      thm1_params_bounds p hN_pos hm hlam hm_le hdt hψ_lt
    have h1p_nonneg : 0 ≤ 1 - pN := sub_nonneg.mpr hpN_le_one
    rw [lintegral_enat_eq_tsum_tail P (fun ω ↦ nashHitTime N ω - waitPoolClearTime N ω)
      measurableSet_postWaitTime_gt]
    have htail : ∀ m : ℕ, P {ω | (m : ℕ∞) < nashHitTime N ω - waitPoolClearTime N ω} ≤
        ENNReal.ofReal (1 - pN) ^ m := fun m ↦ by
      have h1 := prob_nashPostWaitTime_gt_le p hN_pos Δt_D s₀ hs₀ hζ hlam hinv hω hK hα hγ hjoin
        hm hsuff hdt hψ_nn hψ_lt hupper m
      rwa [← ENNReal.ofReal_pow h1p_nonneg m]
    calc
      ∑' m : ℕ, P {ω | (m : ℕ∞) < nashHitTime N ω - waitPoolClearTime N ω}
        ≤ ∑' m : ℕ, ENNReal.ofReal (1 - pN) ^ m := tsum_le_tsum htail
      _ = (1 - ENNReal.ofReal (1 - pN))⁻¹ := ENNReal.tsum_geometric _
      _ = (ENNReal.ofReal pN)⁻¹ := by
            congr 1
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 h1p_nonneg]
            ring_nf
      _ = ENNReal.ofReal (1 / pN) := by
            rw [one_div, ENNReal.ofReal_inv_of_pos hpN_pos]
  · have hN1 : N ≤ 1 := by omega
    have hae0 : ∀ᵐ ω ∂P,
        ((nashHitTime N ω - waitPoolClearTime N ω : ℕ∞) : ℝ≥0∞) = 0 := by
      filter_upwards [(lintegral_waitPoolClearTime_le p Δt_D s₀ hζ hinv hdt_pos.le hs₀ hjoin).1]
        with ω hlt
      rw [nashHitTime_eq_waitPoolClearTime_of_card_le_one hN1 ω hlt.ne, tsub_self]
      simp
    rw [lintegral_congr_ae hae0, lintegral_zero]
    exact bot_le

/-- **Theorem 1** (`conference_101719.tex:241-291`, Eq. (16)): starting from $\mathcal{X}_0 \in
[-1, 1]^N \times \{W, A, B\}^N$ with $\lambda_i > 0$, `IsBoxInvariantFor`,
$\omega_i, K, \alpha_i, \gamma_i \ge 0$, wait-pool joining drift $\zeta > 0$, Lemma 1's sufficient
input separation with $\overline{m} > 0$, Lemma 2's decision interval threshold $\Delta t_D$, and
switching-probability upper bound $\psi \in [0, 1)$ on the more expensive queue when $n_W^k = 0$ and
$\mathcal{X}_k \notin \mathcal{N}$, the Nash hitting time $\tau_{\mathcal{N}}$ is almost surely
finite and satisfies
$$\mathbb{E}[\tau_{\mathcal{N}}] \le \frac{N}{\zeta} + \frac{1}{p_{\mathcal{N}}} < \infty.$$ -/
theorem finite_expected_nash_hitting_time (p : NODParams N) (hN_pos : 0 < N)
    (Δt_D : ℝ) (s₀ : ABQMState N) (hs₀ : s₀ ∈ abqmOpinionBox N)
    {ζ : ℝ} (hζ : 0 < ζ)
    (hlam : ∀ i, 0 < p.damping i)
    (hinv : ∀ ℓ : Fin N → QueueLoc, IsBoxInvariantFor p (queueImbalance ℓ : ℝ))
    (hω : ∀ i, 0 ≤ p.selfWeight i) (hK : 0 ≤ p.attnGain)
    (hα : ∀ i, 0 ≤ p.socialWeight i) (hγ : ∀ i, 0 ≤ p.envWeight i)
    (hjoin : ∀ k : ℕ, ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), 0 < countW (ω k).2 →
      ∃ i : Fin N, (ω k).2 i = .W ∧ ζ ≤ |abqmNextOpinion p Δt_D (ω k) i|)
    {mBar ψ : ℝ} (hm : 0 < mBar)
    (hsuff : ∀ i, p.selfWeight i * (|p.basalAttn i| + p.attnGain) +
      p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2)
    (hdt : ∀ i, (1 / p.damping i) *
      Real.log ((p.damping i + Real.tanh mBar) / Real.tanh mBar) < Δt_D)
    (hψ_nn : 0 ≤ ψ) (hψ_lt : ψ < 1)
    (hupper : ∀ k : ℕ, ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀),
      countW (ω k).2 = 0 → ¬ inNashBand (ω k).2 →
        ∀ i, (if 0 < queueImbalance (ω k).2 then (ω k).2 i = .A else (ω k).2 i = .B) →
          |abqmNextOpinion p Δt_D (ω k) i| ≤ ψ) :
    (∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), nashHitTime N ω < ⊤) ∧
      (∫⁻ ω, (nashHitTime N ω : ℝ≥0∞) ∂(abqmChainLaw p Δt_D s₀) ≠ ⊤) ∧
      (∫⁻ ω, (nashHitTime N ω : ℝ≥0∞) ∂(abqmChainLaw p Δt_D s₀)).toReal ≤
        (N : ℝ) / ζ +
          1 / nashHitMinProb N hN_pos (uniformOpinionLowerBound p hN_pos mBar Δt_D) ψ := by
  let P := abqmChainLaw p Δt_D s₀
  let pN := nashHitMinProb N hN_pos (uniformOpinionLowerBound p hN_pos mBar Δt_D) ψ
  have hdt_pos : 0 < Δt_D := dt_pos_of_threshold p hN_pos hm hlam hdt
  have hβ_pos : 0 < uniformOpinionLowerBound p hN_pos mBar Δt_D :=
    uniformOpinionLowerBound_pos p hN_pos hlam hm hdt
  have hpN_pos : 0 < pN := nashHitMinProb_pos hN_pos hβ_pos hψ_lt
  have hW_bd := lintegral_waitPoolClearTime_ennreal_le p Δt_D s₀ hζ hinv hdt_pos.le hs₀ hjoin
  have hY_bd := lintegral_nashPostWaitTime_le p hN_pos Δt_D s₀ hs₀ hζ hlam hinv hω hK hα hγ hjoin
    hm hsuff hdt hψ_nn hψ_lt hupper
  have hW_meas : Measurable (fun ω ↦ (waitPoolClearTime N ω : ℝ≥0∞)) :=
    measurable_toENNReal_stoppingTime (isStoppingTime_waitPoolClearTime N)
  have hN_meas : Measurable (fun ω ↦ (nashHitTime N ω : ℝ≥0∞)) :=
    measurable_enat_toENNReal_of_measurableSet_gt (nashHitTime N) measurableSet_nashHitTime_gt
  have hadd_eq : ∀ ω, (nashHitTime N ω : ℝ≥0∞) =
      (waitPoolClearTime N ω : ℝ≥0∞) +
        ((nashHitTime N ω - waitPoolClearTime N ω : ℕ∞) : ℝ≥0∞) := fun ω ↦ by
    have hle := waitPoolClearTime_le_nashHitTime ω
    rw [← ENat.toENNReal_add, add_tsub_cancel_of_le hle]
  have hlin_sum : ∫⁻ ω, (nashHitTime N ω : ℝ≥0∞) ∂P =
      (∫⁻ ω, (waitPoolClearTime N ω : ℝ≥0∞) ∂P) +
        ∫⁻ ω, ((nashHitTime N ω - waitPoolClearTime N ω : ℕ∞) : ℝ≥0∞) ∂P := by
    simp_rw [hadd_eq]
    exact lintegral_add_left hW_meas _
  have hN_enn : ∫⁻ ω, (nashHitTime N ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal ((N : ℝ) / ζ + 1 / pN) := by
    rw [hlin_sum, ENNReal.ofReal_add (div_nonneg (Nat.cast_nonneg N) hζ.le)
      (div_nonneg zero_le_one hpN_pos.le)]
    exact add_le_add hW_bd hY_bd
  have hN_ne_top : ∫⁻ ω, (nashHitTime N ω : ℝ≥0∞) ∂P ≠ ⊤ :=
    (hN_enn.trans_lt ENNReal.ofReal_lt_top).ne
  have hae_lt : ∀ᵐ ω ∂P, nashHitTime N ω < ⊤ := by
    filter_upwards [ae_lt_top hN_meas hN_ne_top] with ω hω
    exact ENat.toENNReal_lt_top.mp hω
  refine ⟨hae_lt, hN_ne_top, ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hN_enn
  have hsum_nn : 0 ≤ (N : ℝ) / ζ + 1 / pN :=
    add_nonneg (div_nonneg (Nat.cast_nonneg N) hζ.le) (div_nonneg zero_le_one hpN_pos.le)
  rwa [ENNReal.toReal_ofReal hsum_nn] at hreal

end Theorem1

/-! ### Part 4: Nontrivial $N = 2$ Intended-Domain Witnesses for Theorem 1 -/

section Witness

private lemma exp_two_ge_five : (5 : ℝ) ≤ Real.exp 2 := by
  have h := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial] at h
  norm_num at h
  exact h

private lemma exp_two_ge_seven : (7 : ℝ) ≤ Real.exp 2 := by
  have h := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial] at h
  norm_num at h
  exact h

private lemma tanh_of_exp_two_mul_ge {x a : ℝ} (ha : 1 ≤ a) (hexp : a ≤ Real.exp (2 * x)) :
    (a - 1) / (a + 1) ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have hx_pos : 0 < Real.exp x := Real.exp_pos x
  have hsq : Real.exp x * Real.exp x = Real.exp (2 * x) := by rw [← Real.exp_add, two_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hexp hx_pos.le, inv_mul_cancel₀ hx_pos.ne']

private lemma tanh_of_exp_two_mul_le {x b : ℝ} (hb : 0 < b) (hexp : Real.exp (2 * x) ≤ b) :
    Real.tanh x ≤ (b - 1) / (b + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have hx_pos : 0 < Real.exp x := Real.exp_pos x
  have hsq : Real.exp x * Real.exp x = Real.exp (2 * x) := by rw [← Real.exp_add, two_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hexp hx_pos.le, inv_mul_cancel₀ hx_pos.ne']

private lemma tanh_one_ge_two_thirds : (2 / 3 : ℝ) ≤ Real.tanh 1 :=
  (by norm_num : (2 / 3 : ℝ) ≤ (5 - 1) / (5 + 1)).trans
    (tanh_of_exp_two_mul_ge (by norm_num) (by simpa only [mul_one] using exp_two_ge_five))

private lemma tanh_two_ge_96_div_100 : (96 / 100 : ℝ) ≤ Real.tanh 2 := by
  have h4 : (49 : ℝ) ≤ Real.exp (2 * 2) := by
    rw [show (2 * 2 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith [exp_two_ge_seven]
  exact (by norm_num : (96 / 100 : ℝ) ≤ (49 - 1) / (49 + 1)).trans
    (tanh_of_exp_two_mul_ge (by norm_num) h4)

private noncomputable def witnessAdj : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ if a ≠ b then (1 : ℝ) else 0

private lemma witnessAdj_matrixLinftyNorm : matrixLinftyNorm witnessAdj = 1 := by
  rw [matrixLinftyNorm_eq_sup]
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, ‖witnessAdj i j‖₊ = 1 := fun i ↦ by
    fin_cases i <;> simp [witnessAdj, Fin.sum_univ_two]
  have hsup : ((Finset.univ : Finset (Fin 2)).sup fun i ↦ ∑ j : Fin 2, ‖witnessAdj i j‖₊) = 1 := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ by rw [hrow i]) ?_
    simpa [hrow 0] using
      Finset.le_sup (f := fun i ↦ ∑ j : Fin 2, ‖witnessAdj i j‖₊) (Finset.mem_univ 0)
  rw [hsup, NNReal.coe_one]

private noncomputable def witnessParams : NODParams 2 :=
  { damping := fun _ ↦ 4 / 3
    selfWeight := fun _ ↦ 1
    basalAttn := fun _ ↦ 10
    attnGain := 0
    socialWeight := fun _ ↦ 1
    envWeight := fun _ ↦ 12
    adj := witnessAdj }

private noncomputable def smallDampingParams : NODParams 2 :=
  { damping := fun _ ↦ 99999 / 100000
    selfWeight := fun _ ↦ 1
    basalAttn := fun _ ↦ 3 / 2
    attnGain := 0
    socialWeight := fun _ ↦ 1 / 10
    envWeight := fun _ ↦ 2
    adj := witnessAdj }

private lemma witness_ww_lower_aux (p : NODParams 2) (hinv : IsBoxInvariantFor p 0)
    (hdpos : ∀ z : Fin 2 → ℝ, (∀ j, 3 / 10 ≤ z j ∧ z j ≤ 1) → ∀ j, z j ≤ 2 / 5 →
      0 < nodCompleteVectorField p 0 z j)
    (z₀ : Fin 2 → ℝ) (hz_lb : ∀ i, 1 / 3 ≤ z₀ i) (hz_ub : ∀ i, z₀ i ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin 2) :
    1 / 3 ≤ nodFlow p 0 z₀ t i := by
  have hz₀ : ∀ j, |z₀ j| ≤ 1 := fun j ↦ abs_le.mpr ⟨by linarith [hz_lb j], hz_ub j⟩
  have hcont : ∀ j, Continuous fun s ↦ nodFlow p 0 z₀ s j := fun j ↦
    (continuous_apply j).comp
      ((continuous_nodFlow p 0).comp (continuous_const.prodMk continuous_id))
  by_contra hlt
  rw [not_le] at hlt
  let S : Set ℝ := {s | s ∈ Set.Icc 0 t ∧ ∀ j, 1 / 3 ≤ nodFlow p 0 z₀ s j}
  have h0S : 0 ∈ S := ⟨⟨le_rfl, ht⟩, fun j ↦ by simpa [nodFlow_zero] using hz_lb j⟩
  have hSbdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S := by
    have heq : S = Set.Icc 0 t ∩ ⋂ j : Fin 2, {s | 1 / 3 ≤ nodFlow p 0 z₀ s j} := by
      ext s; simp [S]
    rw [heq]
    exact isClosed_Icc.inter (isClosed_iInter fun j ↦ isClosed_le continuous_const (hcont j))
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hSbdd
  have hs₀_lt_t : s₀ < t := by
    refine lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ ?_
    have hge := hs₀_mem.2 i
    rw [heq] at hge
    linarith
  have hnhds : ∀ j, ∀ᶠ s in nhds s₀,
      3 / 10 ≤ nodFlow p 0 z₀ s j ∧
        (1 / 3 < nodFlow p 0 z₀ s₀ j → 1 / 3 ≤ nodFlow p 0 z₀ s j) ∧
        (nodFlow p 0 z₀ s₀ j = 1 / 3 → nodFlow p 0 z₀ s j ≤ 2 / 5) := by
    intro j
    have h1 : ∀ᶠ s in nhds s₀, 3 / 10 < nodFlow p 0 z₀ s j :=
      (hcont j).continuousAt.eventually (Ioi_mem_nhds (by linarith [hs₀_mem.2 j]))
    rcases eq_or_lt_of_le (hs₀_mem.2 j) with heq | hgt
    · have h2 : ∀ᶠ s in nhds s₀, nodFlow p 0 z₀ s j < 2 / 5 :=
        (hcont j).continuousAt.eventually (Iio_mem_nhds (by linarith))
      filter_upwards [h1, h2] with s hs1 hs2
      exact ⟨hs1.le, fun hlt' ↦ absurd hlt' (by linarith), fun _ ↦ hs2.le⟩
    · have h2 : ∀ᶠ s in nhds s₀, 1 / 3 < nodFlow p 0 z₀ s j :=
        (hcont j).continuousAt.eventually (Ioi_mem_nhds hgt)
      filter_upwards [h1, h2] with s hs1 hs2
      exact ⟨hs1.le, fun _ ↦ hs2.le, fun heq' ↦ absurd heq' hgt.ne'⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((hnhds 0).and (hnhds 1))
  let δ := min (r / 2) (t - s₀)
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (sub_pos.mpr hs₀_lt_t)
  have hδ_le : s₀ + δ ≤ t := by linarith [min_le_right (r / 2) (t - s₀)]
  have hnot_s : ∃ j, nodFlow p 0 z₀ (s₀ + δ) j < 1 / 3 := by
    by_contra hall
    push Not at hall
    have hmem : s₀ + δ ∈ S := ⟨⟨by linarith [hs₀_mem.1.1], hδ_le⟩, hall⟩
    linarith [le_csSup hSbdd hmem]
  obtain ⟨j₀, hj₀⟩ := hnot_s
  have hball_Icc : ∀ s ∈ Set.Icc s₀ (s₀ + δ), ∀ j : Fin 2,
      3 / 10 ≤ nodFlow p 0 z₀ s j ∧
        (1 / 3 < nodFlow p 0 z₀ s₀ j → 1 / 3 ≤ nodFlow p 0 z₀ s j) ∧
        (nodFlow p 0 z₀ s₀ j = 1 / 3 → nodFlow p 0 z₀ s j ≤ 2 / 5) := by
    intro s hs j
    have hdist : dist s s₀ < r := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have : s - s₀ ≤ r / 2 := (sub_le_iff_le_add'.mpr hs.2).trans (min_le_left _ _)
      linarith
    fin_cases j
    · exact (hball hdist).1
    · exact (hball hdist).2
  have hj₀_eq : nodFlow p 0 z₀ s₀ j₀ = 1 / 3 := by
    rcases eq_or_lt_of_le (hs₀_mem.2 j₀) with heq | hgt
    · exact heq.symm
    · exfalso
      have hge := (hball_Icc (s₀ + δ) ⟨by linarith, le_rfl⟩ j₀).2.1 hgt
      linarith
  let g : ℝ → ℝ := fun s ↦ nodFlow p 0 z₀ s j₀
  have hmvt := exists_hasDerivAt_eq_slope g
    (fun s ↦ nodCompleteVectorField p 0 (nodFlow p 0 z₀ s) j₀)
    (by linarith : s₀ < s₀ + δ) (hcont j₀).continuousOn
    (fun s hs ↦ hasDerivAt_nodFlow_coord p 0 hinv hz₀ (hs₀_mem.1.1.trans hs.1.le) j₀)
  obtain ⟨c, hc, hslope⟩ := hmvt
  have hslope_neg : (g (s₀ + δ) - g s₀) / (s₀ + δ - s₀) < 0 :=
    div_neg_of_neg_of_pos (by linarith [hj₀, hj₀_eq]) (by linarith)
  have hc_mem : c ∈ Set.Icc s₀ (s₀ + δ) := Set.Ioo_subset_Icc_self hc
  have hc_nonneg : 0 ≤ c := hs₀_mem.1.1.trans hc.1.le
  have hcz : ∀ j, 3 / 10 ≤ nodFlow p 0 z₀ c j ∧ nodFlow p 0 z₀ c j ≤ 1 := fun j ↦
    ⟨(hball_Icc c hc_mem j).1,
      (abs_le.mp (abs_nodFlow_le_one p 0 hinv hz₀ hc_nonneg j)).2⟩
  have hderiv_pos := hdpos (nodFlow p 0 z₀ c) hcz j₀ ((hball_Icc c hc_mem j₀).2.2 hj₀_eq)
  linarith

private lemma witness_ww_lower (z₀ : Fin 2 → ℝ) (hz_lb : ∀ i, 1 / 3 ≤ z₀ i)
    (hz_ub : ∀ i, z₀ i ≤ 1) (t : ℝ) (ht : 0 ≤ t) (i : Fin 2) :
    1 / 3 ≤ nodFlow witnessParams 0 z₀ t i := by
  let p := witnessParams
  have hlam : ∀ j, 1 ≤ p.damping j := fun _ ↦ by norm_num [p, witnessParams]
  refine witness_ww_lower_aux p (isBoxInvariantFor_of_one_le_damping p 0 hlam) ?_ z₀ hz_lb hz_ub t
    ht i
  intro z hz j hzj
  have hsoc : -1 ≤ ∑ k ∈ Finset.univ.erase j, p.adj j k * z k := by
    fin_cases j
    · have := (hz 1).1; simp [p, witnessParams, witnessAdj]; linarith
    · have := (hz 0).1; simp [p, witnessParams, witnessAdj]; linarith
  have hcinp : (2 : ℝ) ≤ nodInput p 0 z z j := by
    rw [nodInput_def]
    have hp_self : p.selfWeight j = 1 := rfl
    have hp_basal : p.basalAttn j = 10 := rfl
    have hp_gain : p.attnGain = 0 := rfl
    have hp_soc : p.socialWeight j = 1 := rfl
    have hp_env : p.envWeight j = 12 := rfl
    rw [hp_self, hp_basal, hp_gain, hp_soc, hp_env]
    nlinarith [(hz j).1]
  have htanh : (96 / 100 : ℝ) ≤ Real.tanh (nodInput p 0 z z j) :=
    tanh_two_ge_96_div_100.trans (strictMono_tanh_witness.monotone hcinp)
  rw [nodCompleteVectorField_apply]
  have hlam_eq : p.damping j = 4 / 3 := rfl
  rw [hlam_eq]
  linarith

private lemma witness_abs_nodFlow_le_of_tanh_bd (p : NODParams 2) (b : ℝ)
    (hinv : IsBoxInvariantFor p b) (z₀ : Fin 2 → ℝ) (hz₀ : ∀ j, |z₀ j| ≤ 1)
    {T M B : ℝ} (hT : 0 ≤ T) (i : Fin 2) (hlam_pos : 0 < p.damping i)
    (htanh : ∀ t ∈ Set.Icc 0 T,
      |Real.tanh (nodInput p b (nodFlow p b z₀ t) (nodFlow p b z₀ t) i)| ≤ M)
    (hbd : Real.exp (-p.damping i * T) * 1 +
      (M / p.damping i) * (1 - Real.exp (-p.damping i * T)) ≤ B) :
    |nodFlow p b z₀ T i| ≤ B := by
  have hexp_pos : 0 ≤ Real.exp (-p.damping i * T) := (Real.exp_pos _).le
  have hpos : nodFlow p b z₀ T i ≤ B := by
    have hint := integratingFactor_lower_bound (lam := p.damping i) (ν := -M) (t₀ := 0) (t₁ := T)
      hlam_pos hT (y := fun t ↦ -nodFlow p b z₀ t i)
      (y' := fun t ↦ -nodCompleteVectorField p b (nodFlow p b z₀ t) i)
      (fun t ht ↦ (hasDerivAt_nodFlow_coord p b hinv hz₀ ht.1 i).neg)
      (fun t ht ↦ by rw [nodCompleteVectorField_apply]; linarith [(abs_le.mp (htanh t ht)).2])
    have hprod := mul_le_mul_of_nonneg_left (abs_le.mp (hz₀ i)).2 hexp_pos
    rw [nodFlow_zero, sub_zero] at hint
    have heq : Real.exp (-p.damping i * T) * (-z₀ i) +
        (-M / p.damping i) * (1 - Real.exp (-p.damping i * T)) =
        -(Real.exp (-p.damping i * T) * z₀ i +
          M / p.damping i * (1 - Real.exp (-p.damping i * T))) := by ring
    linarith
  have hneg : -B ≤ nodFlow p b z₀ T i := by
    have hint := integratingFactor_lower_bound (lam := p.damping i) (ν := -M) (t₀ := 0) (t₁ := T)
      hlam_pos hT (y := fun t ↦ nodFlow p b z₀ t i)
      (y' := fun t ↦ nodCompleteVectorField p b (nodFlow p b z₀ t) i)
      (fun t ht ↦ hasDerivAt_nodFlow_coord p b hinv hz₀ ht.1 i)
      (fun t ht ↦ by rw [nodCompleteVectorField_apply]; linarith [(abs_le.mp (htanh t ht)).1])
    have hprod := mul_le_mul_of_nonneg_left (abs_le.mp (hz₀ i)).1 hexp_pos
    rw [nodFlow_zero, sub_zero] at hint
    have heq : Real.exp (-p.damping i * T) * z₀ i +
        (-M / p.damping i) * (1 - Real.exp (-p.damping i * T)) =
        Real.exp (-p.damping i * T) * z₀ i -
          M / p.damping i * (1 - Real.exp (-p.damping i * T)) := by ring
    linarith
  exact abs_le.mpr ⟨hneg, hpos⟩

private lemma witness_abs_le_four_fifths (z₀ : Fin 2 → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1)
    (b : ℝ) (i : Fin 2) :
    |nodFlow witnessParams b z₀ 3 i| ≤ 4 / 5 := by
  let p := witnessParams
  have hlam : ∀ j, 1 ≤ p.damping j := fun _ ↦ by norm_num [p, witnessParams]
  have hinv : IsBoxInvariantFor p b := isBoxInvariantFor_of_one_le_damping p b hlam
  have hlam_pos : (0 : ℝ) < p.damping i := by norm_num [p, witnessParams]
  have hexp4 : (25 : ℝ) ≤ Real.exp 4 := by
    have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    nlinarith [exp_two_ge_five]
  have hinv4 : Real.exp (-p.damping i * 3) ≤ 1 / 25 := by
    have hlam_eq : p.damping i = 4 / 3 := rfl
    rw [hlam_eq, show -(4 / 3 : ℝ) * 3 = -4 by norm_num, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp4
  refine witness_abs_nodFlow_le_of_tanh_bd p b hinv z₀ hz₀ (by norm_num) i hlam_pos
    (fun t _ ↦ abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩) ?_
  have hlam_eq : p.damping i = 4 / 3 := rfl
  rw [hlam_eq] at hinv4 ⊢
  linarith [hinv4]

private lemma ae_eval_zero_eq_self (p : NODParams 2) (Δt_D : ℝ) (s₀ : ABQMState 2) :
    ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), ω 0 = s₀ := by
  have hmap : abqmChainLaw p Δt_D s₀ ((fun ω : ℕ → ABQMState 2 ↦ ω 0) ⁻¹' {s₀}) = 1 := by
    change TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (abqmKernel p Δt_D)
      ((fun ω : ℕ → ABQMState 2 ↦ ω 0) ⁻¹' {s₀}) = 1
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton s₀),
      Measure.markovChainLaw_map_eval, pow_zero]
    change (Kernel.id ∘ₘ Measure.dirac s₀) {s₀} = 1
    simp
  rw [ae_iff]
  have hpre : {ω : ℕ → ABQMState 2 | ¬ ω 0 = s₀} =
      ((fun ω : ℕ → ABQMState 2 ↦ ω 0) ⁻¹' {s₀})ᶜ := rfl
  rw [hpre, measure_compl ((measurableSet_singleton s₀).preimage (measurable_pi_apply 0))
    (measure_ne_top _ _), hmap, measure_univ, tsub_self]

private lemma ae_eval_succ_fst_eq (p : NODParams 2) (Δt_D : ℝ) (s₀ : ABQMState 2) (k : ℕ) :
    ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), (ω (k + 1)).1 = abqmNextOpinion p Δt_D (ω k) := by
  let P := abqmChainLaw p Δt_D s₀
  have hjoint := TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd
    (Measure.dirac s₀) (abqmKernel p Δt_D) k
  let prefixFn : (ℕ → ABQMState 2) → Fin (k + 1) → ABQMState 2 := fun x i ↦ x i.1
  let pairFn : (ℕ → ABQMState 2) → (Fin (k + 1) → ABQMState 2) × ABQMState 2 :=
    fun x ↦ (prefixFn x, x (k + 1))
  have hpair_meas : Measurable pairFn := by fun_prop
  let E : Set ((Fin (k + 1) → ABQMState 2) × ABQMState 2) :=
    {q | q.2.1 = abqmNextOpinion p Δt_D (q.1 (Fin.last k))}
  have hm_next : Measurable (abqmNextOpinion p Δt_D) := measurable_abqmNextOpinion p Δt_D
  have hE_meas : MeasurableSet E := by
    have hf1 : Measurable fun q : (Fin (k + 1) → ABQMState 2) × ABQMState 2 ↦ q.2.1 :=
      measurable_fst.comp measurable_snd
    have hf2 : Measurable fun q : (Fin (k + 1) → ABQMState 2) × ABQMState 2 ↦
        abqmNextOpinion p Δt_D (q.1 (Fin.last k)) :=
      hm_next.comp ((measurable_pi_apply (Fin.last k)).comp measurable_fst)
    exact measurableSet_eq_fun hf1 hf2
  have hE_comp :
      ((P.map prefixFn) ⊗ₘ
        (abqmKernel p Δt_D).comap (fun w : Fin (k + 1) → ABQMState 2 ↦ w (Fin.last k))
          (measurable_pi_apply _)) E = 1 := by
    rw [Measure.compProd_apply hE_meas]
    have hsect : ∀ w : Fin (k + 1) → ABQMState 2,
        ((abqmKernel p Δt_D).comap (fun u : Fin (k + 1) → ABQMState 2 ↦ u (Fin.last k))
          (measurable_pi_apply _) w) (Prod.mk w ⁻¹' E) = 1 := by
      intro w
      rw [Kernel.comap_apply]
      let s := w (Fin.last k)
      have hmeas_set : MeasurableSet {y : ABQMState 2 | y.1 = abqmNextOpinion p Δt_D s} :=
        measurable_fst (measurableSet_singleton _)
      have hset_eq : Prod.mk w ⁻¹' E =
          {y : ABQMState 2 | y.1 = abqmNextOpinion p Δt_D s} := rfl
      rw [hset_eq, abqmKernel_apply p Δt_D s hmeas_set]
      have hif : ∀ ℓ' : Fin 2 → QueueLoc,
          (let _ : DecidablePred (· ∈ {y : ABQMState 2 | y.1 = abqmNextOpinion p Δt_D s}) :=
            Classical.decPred _
          if (abqmNextOpinion p Δt_D s, ℓ') ∈ {y : ABQMState 2 | y.1 = abqmNextOpinion p Δt_D s}
          then ENNReal.ofReal (abqmTransitionProb p Δt_D s ℓ') else 0) =
            ENNReal.ofReal (abqmTransitionProb p Δt_D s ℓ') := fun ℓ' ↦ by
        simp
      simp_rw [hif]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ℓ' _ ↦ abqmTransitionProb_nonneg p Δt_D s ℓ'),
        sum_abqmTransitionProb, ENNReal.ofReal_one]
    simp_rw [hsect]
    rw [lintegral_one, Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  have hmap1 : P (pairFn ⁻¹' E) = 1 := by
    rw [← Measure.map_apply hpair_meas hE_meas]
    have hjoint' : P.map pairFn =
        (P.map prefixFn) ⊗ₘ
          (abqmKernel p Δt_D).comap (fun w : Fin (k + 1) → ABQMState 2 ↦ w (Fin.last k))
            (measurable_pi_apply _) := by
      simpa [P, pairFn, prefixFn, abqmChainLaw_def] using hjoint
    rw [hjoint', hE_comp]
  have hpre : pairFn ⁻¹' E =
      {ω : ℕ → ABQMState 2 | (ω (k + 1)).1 = abqmNextOpinion p Δt_D (ω k)} := by
    ext ω
    simp [E, pairFn, prefixFn, Fin.last]
  rw [hpre] at hmap1
  rw [ae_iff]
  have hcompl : {ω : ℕ → ABQMState 2 | ¬ (ω (k + 1)).1 = abqmNextOpinion p Δt_D (ω k)} =
      {ω : ℕ → ABQMState 2 | (ω (k + 1)).1 = abqmNextOpinion p Δt_D (ω k)}ᶜ := rfl
  have hm_pre : MeasurableSet
      {ω : ℕ → ABQMState 2 | (ω (k + 1)).1 = abqmNextOpinion p Δt_D (ω k)} := by
    rw [← hpre]
    exact hpair_meas hE_meas
  rw [hcompl, measure_compl hm_pre (measure_ne_top _ _), hmap1, measure_univ, tsub_self]

private lemma ae_eval_succ_allW_imp (p : NODParams 2) (Δt_D : ℝ) (s₀ : ABQMState 2) (k : ℕ) :
    ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀),
      (ω (k + 1)).2 = (fun _ ↦ .W) → (ω k).2 = (fun _ ↦ .W) := by
  let P := abqmChainLaw p Δt_D s₀
  let hW_all : Fin 2 → QueueLoc := fun _ ↦ .W
  have hbad : ∀ ℓ₀ : Fin 2 → QueueLoc, ℓ₀ ≠ hW_all →
      P ({ω : ℕ → ABQMState 2 | (ω k).2 = ℓ₀} ∩
        (fun ω : ℕ → ABQMState 2 ↦ ω (k + 1)) ⁻¹' {s' : ABQMState 2 | s'.2 = hW_all}) = 0 := by
    intro ℓ₀ hne
    have hB : MeasurableSet[Filtration.piLE k] {ω : ℕ → ABQMState 2 | (ω k).2 = ℓ₀} := by
      have hm := (adapted_coord_piLE 2) k
      exact (measurable_snd.comp hm) (MeasurableSet.of_discrete (s := {ℓ₀}))
    have hB_pi : MeasurableSet {ω : ℕ → ABQMState 2 | (ω k).2 = ℓ₀} :=
      (Filtration.le _ k) _ hB
    have hC : MeasurableSet {s' : ABQMState 2 | s'.2 = hW_all} :=
      measurable_snd (MeasurableSet.of_discrete (s := {hW_all}))
    change TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (abqmKernel p Δt_D)
      ({ω : ℕ → ABQMState 2 | (ω k).2 = ℓ₀} ∩
        (fun ω : ℕ → ABQMState 2 ↦ ω (k + 1)) ⁻¹' {s' : ABQMState 2 | s'.2 = hW_all}) = 0
    rw [Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac s₀) (abqmKernel p Δt_D)
      k hB hC]
    have hzero : Set.EqOn
        (fun ω : ℕ → ABQMState 2 ↦
          abqmKernel p Δt_D (ω k) {s' : ABQMState 2 | s'.2 = hW_all})
        0 {ω : ℕ → ABQMState 2 | (ω k).2 = ℓ₀} := by
      intro ω hω
      have hne_ω : (ω k).2 ≠ hW_all := fun heq ↦ hne (hω ▸ heq)
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, (ω k).2 i₀ ≠ .W := by
        by_contra hall; push Not at hall; exact hne_ω (funext hall)
      have hwt0 : abqmAgentWeight ((ω k).2 i₀) (hW_all i₀)
          (abqmNextOpinion p Δt_D (ω k) i₀) = 0 := by
        cases hc : (ω k).2 i₀
        · exact absurd hc hi₀
        · simp [hW_all]
        · simp [hW_all]
      have hprob0 : abqmTransitionProb p Δt_D (ω k) hW_all = 0 :=
        abqmTransitionProb_def p Δt_D (ω k) hW_all ▸ Finset.prod_eq_zero (Finset.mem_univ i₀) hwt0
      change abqmKernel p Δt_D (ω k) {s' : ABQMState 2 | s'.2 = hW_all} = 0
      rw [abqmKernel_apply_snd_eq, hprob0, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun hB_pi hzero]
    simp
  have hsub : {ω : ℕ → ABQMState 2 | ¬ ((ω (k + 1)).2 = hW_all → (ω k).2 = hW_all)} ⊆
      ⋃ (ℓ₀ : Fin 2 → QueueLoc) (_ : ℓ₀ ≠ hW_all),
        ({ω : ℕ → ABQMState 2 | (ω k).2 = ℓ₀} ∩
          (fun ω : ℕ → ABQMState 2 ↦ ω (k + 1)) ⁻¹' {s' : ABQMState 2 | s'.2 = hW_all}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_imp] at hω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨(ω k).2, hω.2, rfl, hω.1⟩
  rw [ae_iff]
  exact measure_mono_null hsub (measure_iUnion_null fun ℓ₀ ↦
    measure_iUnion_null fun hne ↦ hbad ℓ₀ hne)

private lemma queueImbalance_allW_eq_zero :
    (queueImbalance (fun _ : Fin 2 ↦ QueueLoc.W) : ℝ) = 0 := by
  have hA0 : countA (fun _ : Fin 2 ↦ QueueLoc.W) = 0 := by simp [countA_def]
  have hB0 : countB (fun _ : Fin 2 ↦ QueueLoc.W) = 0 := by simp [countB_def]
  rw [queueImbalance_def, hA0, hB0]; simp

private lemma witness_ww_inv_ae (p : NODParams 2) (Δt_D : ℝ) (hΔt : 0 ≤ Δt_D)
    (hinv0 : IsBoxInvariantFor p 0) (s₀ : ABQMState 2) (hs₀ : ∀ i, 1 / 3 ≤ s₀.1 i ∧ s₀.1 i ≤ 1)
    (hww : ∀ z₀ : Fin 2 → ℝ, (∀ j, 1 / 3 ≤ z₀ j) → (∀ j, z₀ j ≤ 1) →
      ∀ i, 1 / 3 ≤ nodFlow p 0 z₀ Δt_D i)
    (k : ℕ) :
    ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀),
      (ω k).2 = (fun _ ↦ .W) → ∀ i, 1 / 3 ≤ (ω k).1 i ∧ (ω k).1 i ≤ 1 := by
  induction k with
  | zero =>
    filter_upwards [ae_eval_zero_eq_self p Δt_D s₀] with ω h0 _ i
    rw [h0]; exact hs₀ i
  | succ k ih =>
    filter_upwards [ih, ae_eval_succ_fst_eq p Δt_D s₀ k,
      ae_eval_succ_allW_imp p Δt_D s₀ k] with ω ihk hfst hallW hWsucc i
    have hWk := hallW hWsucc
    have hk_bd := ihk hWk
    rw [hfst, abqmNextOpinion_def, hWk, queueImbalance_allW_eq_zero]
    have hz_k : ∀ j, |(ω k).1 j| ≤ 1 := fun j ↦
      abs_le.mpr ⟨by linarith [(hk_bd j).1], (hk_bd j).2⟩
    exact ⟨hww (ω k).1 (fun j ↦ (hk_bd j).1) (fun j ↦ (hk_bd j).2) i,
      (abs_le.mp (abs_nodFlow_le_one p 0 hinv0 hz_k hΔt i)).2⟩

private lemma witness_hjoin_of_bounds (p : NODParams 2) (Δt_D : ℝ) (hΔt : 0 ≤ Δt_D)
    (hinv : ∀ ℓ : Fin 2 → QueueLoc, IsBoxInvariantFor p (queueImbalance ℓ : ℝ))
    (s₀ : ABQMState 2) (hs₀ : s₀ ∈ abqmOpinionBox 2)
    (hs₀_ww : ∀ i, 1 / 3 ≤ s₀.1 i ∧ s₀.1 i ≤ 1)
    (hww : ∀ z₀ : Fin 2 → ℝ, (∀ j, 1 / 3 ≤ z₀ j) → (∀ j, z₀ j ≤ 1) →
      ∀ i, 1 / 3 ≤ nodFlow p 0 z₀ Δt_D i)
    (ζ : ℝ)
    (hW1_step : ∀ (z₀ : Fin 2 → ℝ), (∀ j, |z₀ j| ≤ 1) → ∀ (ℓ : Fin 2 → QueueLoc),
      countW ℓ = 1 → ∃ i : Fin 2, ℓ i = .W ∧
        ζ ≤ |nodFlow p (queueImbalance ℓ : ℝ) z₀ Δt_D i|)
    (hW2_step : ∀ z₀ : Fin 2 → ℝ, (∀ j, 1 / 3 ≤ z₀ j) → (∀ j, z₀ j ≤ 1) →
      ζ ≤ |nodFlow p 0 z₀ Δt_D 0|)
    (k : ℕ) :
    ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), 0 < countW (ω k).2 →
      ∃ i : Fin 2, (ω k).2 i = .W ∧ ζ ≤ |abqmNextOpinion p Δt_D (ω k) i| := by
  have hinv0 : IsBoxInvariantFor p 0 := queueImbalance_allW_eq_zero ▸ hinv (fun _ ↦ .W)
  filter_upwards [markovChainLaw_ae_mem_opinionBox p Δt_D hinv hΔt hs₀,
    witness_ww_inv_ae p Δt_D hΔt hinv0 s₀ hs₀_ww hww k] with ω hω_box hω_ww hWpos
  have hW_le2 : countW (ω k).2 ≤ 2 := countW_le (ω k).2
  rcases (show countW (ω k).2 = 1 ∨ countW (ω k).2 = 2 by omega) with hW1 | hW2
  · obtain ⟨i₀, hi₀W, hlb⟩ := hW1_step (ω k).1 (hω_box k) (ω k).2 hW1
    exact ⟨i₀, hi₀W, by simpa [abqmNextOpinion_def] using hlb⟩
  · have hW_all : (ω k).2 = fun _ ↦ .W := by
      ext i; by_contra hne
      have hcard : countW (ω k).2 ≤ (Finset.univ.erase i : Finset (Fin 2)).card := by
        rw [countW_def]; refine Finset.card_le_card fun j hj ↦ ?_
        rw [Finset.mem_erase]; rw [Finset.mem_filter] at hj
        exact ⟨fun hij ↦ hne (hij ▸ hj.2), Finset.mem_univ _⟩
      simp at hcard; omega
    have hk_bd := hω_ww hW_all
    refine ⟨0, congrFun hW_all 0, ?_⟩
    rw [abqmNextOpinion_def, hW_all, queueImbalance_allW_eq_zero]
    exact hW2_step (ω k).1 (fun j ↦ (hk_bd j).1) (fun j ↦ (hk_bd j).2)

private lemma queueImbalance_abs_of_countW_eq_one {ℓ : Fin 2 → QueueLoc} (hW1 : countW ℓ = 1) :
    |(queueImbalance ℓ : ℝ)| = 1 ∧ |cheaperQueueDirection ℓ| = 1 := by
  have hsum := countW_add_countA_add_countB ℓ
  have hAB : countA ℓ + countB ℓ = 1 := by omega
  have himb : |(queueImbalance ℓ : ℝ)| = 1 := by
    rw [queueImbalance_def]
    rcases (show countA ℓ = 1 ∧ countB ℓ = 0 ∨ countA ℓ = 0 ∧ countB ℓ = 1 by omega) with
      ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> rw [hA, hB] <;> norm_num
  have hb_ne : (queueImbalance ℓ : ℝ) ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at himb; norm_num at himb
  have hσ : |cheaperQueueDirection ℓ| = 1 := by
    rw [cheaperQueueDirection_def, abs_neg]
    rcases Real.sign_apply_eq_of_ne_zero (queueImbalance ℓ : ℝ) hb_ne with h | h <;> simp [h]
  exact ⟨himb, hσ⟩

private lemma witness_hW1_linear_input (p : NODParams 2) {u0 soc env ν : ℝ}
    (hK : p.attnGain = 0) (hself : ∀ i, p.selfWeight i = 1) (hbasal : ∀ i, p.basalAttn i = u0)
    (hsocW : ∀ i, p.socialWeight i = soc) (henv : ∀ i, p.envWeight i = env)
    (hA : matrixLinftyNorm p.adj = 1) (hu0 : 0 ≤ u0) (hsoc_nn : 0 ≤ soc)
    (hbd : ν + u0 + soc ≤ env) (ℓ : Fin 2 → QueueLoc) (i₀ : Fin 2) (z : Fin 2 → ℝ)
    (hW1 : countW ℓ = 1) (hz : ∀ j, |z j| ≤ 1) :
    ν ≤ cheaperQueueDirection ℓ * nodInput p (queueImbalance ℓ : ℝ) z z i₀ := by
  obtain ⟨himb_abs, hσ_abs⟩ := queueImbalance_abs_of_countW_eq_one hW1
  let b : ℝ := (queueImbalance ℓ : ℝ)
  let σ : ℝ := cheaperQueueDirection ℓ
  have hsign : Real.sign b * b = |b| := by
    rcases lt_trichotomy b 0 with hlt | heq | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · rw [heq]; simp
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
  have hσb : σ * (-env * b) = env * |b| := by
    calc σ * (-env * b) = env * (Real.sign b * b) := by
          simp only [σ, cheaperQueueDirection_def]; ring
      _ = env * |b| := by rw [hsign]
  have hsoc := (abs_sum_erase_mul_le_matrixLinftyNorm p.adj hz i₀).trans hA.le
  have hsplit : σ * nodInput p b z z i₀ =
      σ * (-env * b) + σ * (u0 * z i₀ + soc * ∑ j ∈ Finset.univ.erase i₀, p.adj i₀ j * z j) := by
    rw [nodInput_def, hself, hbasal, hK, hsocW, henv]; ring
  have hpert : |σ * (u0 * z i₀ + soc * ∑ j ∈ Finset.univ.erase i₀, p.adj i₀ j * z j)| ≤
      u0 + soc := by
    rw [abs_mul, hσ_abs, one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hu0]; exact mul_le_of_le_one_right hu0 (hz i₀)
    · rw [abs_mul, abs_of_nonneg hsoc_nn]; exact mul_le_of_le_one_right hsoc_nn hsoc
  change ν ≤ σ * nodInput p b z z i₀
  rw [hsplit, hσb, himb_abs, mul_one]
  linarith [(abs_le.mp hpert).1]

private lemma witness_hW1_of_bound (p : NODParams 2)
    (hlam_pos : ∀ i, 0 < p.damping i)
    (hinv : ∀ ℓ : Fin 2 → QueueLoc, IsBoxInvariantFor p (queueImbalance ℓ : ℝ))
    {ν Δt_D ζ : ℝ} (hΔt : 0 ≤ Δt_D)
    (hinput : ∀ (ℓ : Fin 2 → QueueLoc) (i₀ : Fin 2) (z : Fin 2 → ℝ),
      countW ℓ = 1 → (∀ j, |z j| ≤ 1) →
        ν ≤ cheaperQueueDirection ℓ * nodInput p (queueImbalance ℓ : ℝ) z z i₀)
    (hlb : ∀ i₀ : Fin 2, ζ ≤
      Real.exp (-p.damping i₀ * Δt_D) * (-1) +
        (Real.tanh ν / p.damping i₀) * (1 - Real.exp (-p.damping i₀ * Δt_D)))
    (z₀ : Fin 2 → ℝ) (hz₀ : ∀ j, |z₀ j| ≤ 1) (ℓ : Fin 2 → QueueLoc) (hW1 : countW ℓ = 1) :
    ∃ i : Fin 2, ℓ i = .W ∧ ζ ≤ |nodFlow p (queueImbalance ℓ : ℝ) z₀ Δt_D i| := by
  have hposW : (Finset.univ.filter fun i ↦ ℓ i = .W).Nonempty :=
    Finset.card_pos.mp (by rw [← countW_def, hW1]; norm_num)
  obtain ⟨i₀, hi₀⟩ := hposW
  refine ⟨i₀, (Finset.mem_filter.mp hi₀).2, ?_⟩
  let b : ℝ := (queueImbalance ℓ : ℝ)
  let σ : ℝ := cheaperQueueDirection ℓ
  have hσ_abs : |σ| = 1 := (queueImbalance_abs_of_countW_eq_one hW1).2
  have hσ_tanh : ∀ x : ℝ, σ * Real.tanh x = Real.tanh (σ * x) := fun x ↦ by
    rcases (abs_eq zero_le_one).mp hσ_abs with h1 | hm1
    · simp [h1]
    · simp [hm1, Real.tanh_neg]
  have hderiv : ∀ t ∈ Set.Icc 0 Δt_D,
      HasDerivAt (fun s ↦ σ * nodFlow p b z₀ s i₀)
        (σ * nodCompleteVectorField p b (nodFlow p b z₀ t) i₀) t := fun t ht ↦
    (hasDerivAt_nodFlow_coord p b (hinv ℓ) hz₀ ht.1 i₀).const_mul σ
  have hineq : ∀ t ∈ Set.Icc 0 Δt_D,
      Real.tanh ν ≤ σ * nodCompleteVectorField p b (nodFlow p b z₀ t) i₀ +
        p.damping i₀ * (σ * nodFlow p b z₀ t i₀) := fun t ht ↦ by
    have hzt : ∀ j, |nodFlow p b z₀ t j| ≤ 1 :=
      fun j ↦ abs_nodFlow_le_one p b (hinv ℓ) hz₀ ht.1 j
    have heq_rhs : σ * nodCompleteVectorField p b (nodFlow p b z₀ t) i₀ +
        p.damping i₀ * (σ * nodFlow p b z₀ t i₀) =
        Real.tanh (σ * nodInput p b (nodFlow p b z₀ t) (nodFlow p b z₀ t) i₀) := by
      rw [nodCompleteVectorField_apply, mul_add, ← hσ_tanh]; ring
    rw [heq_rhs]
    exact strictMono_tanh_witness.monotone (hinput ℓ i₀ (nodFlow p b z₀ t) hW1 hzt)
  have hint := integratingFactor_lower_bound (hlam_pos i₀) hΔt hderiv hineq
  have hneg1 : -1 ≤ σ * z₀ i₀ :=
    (abs_le.mp (by rw [abs_mul, hσ_abs, one_mul]; exact hz₀ i₀)).1
  have hprod := mul_le_mul_of_nonneg_left hneg1 (Real.exp_pos (-p.damping i₀ * Δt_D)).le
  rw [nodFlow_zero, sub_zero] at hint
  have hlb' : ζ ≤ σ * nodFlow p b z₀ Δt_D i₀ := by have h1 := hlb i₀; linarith
  have habs_eq : |σ * nodFlow p b z₀ Δt_D i₀| = |nodFlow p b z₀ Δt_D i₀| := by
    rw [abs_mul, hσ_abs, one_mul]
  exact hlb'.trans (habs_eq ▸ le_abs_self _)

/-- Concrete $N = 2$ non-degenerate intended-domain witness for **Theorem 1**: two agents with
positive damping ($\lambda_i = 4/3 \ge 1$),
self-reinforcement ($\omega_i = 1$), basal attention ($u_{0_i} = 10$), social coupling
($\alpha_i = 1$ along the bidirectional adjacency graph $\mathbf{1}\mathbf{1}^T - I$),
environmental weight ($\gamma_i = 12$), decision step $\Delta t_D = 3$, starting state
$\boldsymbol{z}_0 = (1, 1)$ in the waiting pool $\boldsymbol{\ell}_0 = (W, W)$ satisfy every
hypothesis of `finite_expected_nash_hitting_time` jointly ($\zeta = 1/3$, $\overline{m} = 1$,
$\psi = 4/5$) and hit the Nash configuration band $\mathcal{N}$ almost surely in finite expected
time. -/
theorem theorem1_n2_intended_domain_witness :
    ∃ (p : NODParams 2) (Δt_D : ℝ) (s₀ : ABQMState 2) (ζ mBar ψ : ℝ),
      (∃ i j, p.adj i j ≠ 0) ∧ (∀ i, 0 < p.selfWeight i) ∧ (∀ i, 0 < p.socialWeight i) ∧
      (∀ i, 0 < p.envWeight i) ∧ ¬ inNashBand s₀.2 ∧
      s₀ ∈ abqmOpinionBox 2 ∧ 0 < ζ ∧ (∀ i, 1 ≤ p.damping i) ∧
      (∀ i, 0 ≤ p.selfWeight i) ∧ 0 ≤ p.attnGain ∧ (∀ i, 0 ≤ p.socialWeight i) ∧
      (∀ i, 0 ≤ p.envWeight i) ∧ 0 < mBar ∧
      (∀ i, p.selfWeight i * (|p.basalAttn i| + p.attnGain) +
        p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2) ∧
      (∀ i, (1 / p.damping i) *
        Real.log ((p.damping i + Real.tanh mBar) / Real.tanh mBar) < Δt_D) ∧
      0 ≤ ψ ∧ ψ < 1 ∧
      (∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), nashHitTime 2 ω < ⊤) ∧
      (∫⁻ ω, (nashHitTime 2 ω : ℝ≥0∞) ∂(abqmChainLaw p Δt_D s₀) ≠ ⊤) ∧
      (∫⁻ ω, (nashHitTime 2 ω : ℝ≥0∞) ∂(abqmChainLaw p Δt_D s₀)).toReal ≤
        (2 : ℝ) / ζ +
          1 / nashHitMinProb 2 (by decide) (uniformOpinionLowerBound p (by decide) mBar Δt_D)
            ψ := by
  let p : NODParams 2 := witnessParams
  let Δt_D : ℝ := 3
  let s₀ : ABQMState 2 := (fun _ ↦ 1, fun _ ↦ .W)
  let ζ : ℝ := 1 / 3
  let mBar : ℝ := 1
  let ψ : ℝ := 4 / 5
  have hlam : ∀ i, 1 ≤ p.damping i := fun _ ↦ by norm_num [p, witnessParams]
  have hlam_pos : ∀ i, 0 < p.damping i := fun i ↦ by linarith [hlam i]
  have hinv : ∀ ℓ : Fin 2 → QueueLoc, IsBoxInvariantFor p (queueImbalance ℓ : ℝ) := fun ℓ ↦
    isBoxInvariantFor_of_one_le_damping p _ hlam
  have hω : ∀ i, 0 ≤ p.selfWeight i := fun _ ↦ by norm_num [p, witnessParams]
  have hK : 0 ≤ p.attnGain := by norm_num [p, witnessParams]
  have hα : ∀ i, 0 ≤ p.socialWeight i := fun _ ↦ by norm_num [p, witnessParams]
  have hγ : ∀ i, 0 ≤ p.envWeight i := fun _ ↦ by norm_num [p, witnessParams]
  have hs₀ : s₀ ∈ abqmOpinionBox 2 := fun _ ↦ by norm_num [s₀]
  have hA_norm : matrixLinftyNorm p.adj = 1 := witnessAdj_matrixLinftyNorm
  have hsuff : ∀ i, p.selfWeight i * (|p.basalAttn i| + p.attnGain) +
      p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2 := fun _ ↦ by
    rw [hA_norm]; norm_num [p, witnessParams, mBar]
  have hdt : ∀ i, (1 / p.damping i) *
      Real.log ((p.damping i + Real.tanh mBar) / Real.tanh mBar) < Δt_D := fun _ ↦ by
    have htanh1 := tanh_one_ge_two_thirds
    have hrat : ((4 / 3 : ℝ) + Real.tanh 1) / Real.tanh 1 ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hlog := Real.log_le_log (by positivity) hrat
    have hexp4 : (3 : ℝ) < Real.exp 4 := by
      have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      nlinarith [exp_two_ge_five]
    have hlog3 : Real.log 3 < 4 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp4
    dsimp only [p, witnessParams, mBar, Δt_D]; linarith
  have hupper : ∀ k : ℕ, ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀),
      countW (ω k).2 = 0 → ¬ inNashBand (ω k).2 →
        ∀ i, (if 0 < queueImbalance (ω k).2 then (ω k).2 i = .A else (ω k).2 i = .B) →
          |abqmNextOpinion p Δt_D (ω k) i| ≤ ψ := fun k ↦ by
    filter_upwards [markovChainLaw_ae_mem_opinionBox p Δt_D hinv (by norm_num [Δt_D]) hs₀] with
      ω hω_box _ _ i _
    rw [abqmNextOpinion_def]
    exact witness_abs_le_four_fifths (ω k).1 (hω_box k) (queueImbalance (ω k).2 : ℝ) i
  have hW1_step : ∀ (z₀ : Fin 2 → ℝ), (∀ j, |z₀ j| ≤ 1) → ∀ (ℓ : Fin 2 → QueueLoc),
      countW ℓ = 1 → ∃ i : Fin 2, ℓ i = .W ∧
        ζ ≤ |nodFlow p (queueImbalance ℓ : ℝ) z₀ Δt_D i| := by
    refine witness_hW1_of_bound p hlam_pos hinv (ν := 1) (Δt_D := Δt_D) (ζ := ζ)
      (by norm_num [Δt_D])
      (witness_hW1_linear_input p (u0 := 10) (soc := 1) (env := 12) (ν := 1)
        rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        hA_norm (by norm_num) (by norm_num) (by norm_num)) ?_
    intro i₀
    have hexp4 : (25 : ℝ) ≤ Real.exp 4 := by
      have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      nlinarith [exp_two_ge_five]
    have hinv4 : Real.exp (-(4 / 3 : ℝ) * 3) ≤ 1 / 25 := by
      rw [show (-(4 / 3 : ℝ) * 3) = -4 by norm_num, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hexp4
    have htanh1 := tanh_one_ge_two_thirds
    have hexp4_pos : 0 < Real.exp (-(4 / 3 : ℝ) * 3) := Real.exp_pos _
    have hlam_eq : p.damping i₀ = 4 / 3 := rfl
    have hdt_eq : Δt_D = 3 := rfl
    rw [hlam_eq, hdt_eq]; nlinarith
  have hjoin := witness_hjoin_of_bounds p Δt_D (by norm_num [Δt_D]) hinv s₀ hs₀
    (fun _ ↦ by norm_num [s₀])
    (fun z₀ hlb hub i ↦ witness_ww_lower z₀ hlb hub Δt_D (by norm_num [Δt_D]) i)
    ζ hW1_step
    (fun z₀ hlb hub ↦ (show ζ ≤ 1 / 3 by norm_num [ζ]).trans
      ((witness_ww_lower z₀ hlb hub Δt_D (by norm_num [Δt_D]) 0).trans (le_abs_self _)))
  have hthm := finite_expected_nash_hitting_time p (by decide) Δt_D s₀ hs₀
    (by norm_num [ζ] : 0 < ζ) hlam_pos hinv hω hK hα hγ hjoin
    (by norm_num [mBar] : 0 < mBar) hsuff hdt
    (by norm_num [ψ] : 0 ≤ ψ) (by norm_num [ψ] : ψ < 1) hupper
  refine ⟨p, Δt_D, s₀, ζ, mBar, ψ, ⟨0, 1, by simp [p, witnessParams, witnessAdj]⟩,
    fun _ ↦ by norm_num [p, witnessParams], fun _ ↦ by norm_num [p, witnessParams],
    fun _ ↦ by norm_num [p, witnessParams], ?_, hs₀, by norm_num [ζ], hlam, hω, hK, hα,
    hγ, by norm_num [mBar], hsuff, hdt, by norm_num [ψ], by norm_num [ψ], hthm.1, hthm.2.1,
    hthm.2.2⟩
  intro hband
  have hW0 : countW s₀.2 = 0 := hband.1
  have hW2 : countW s₀.2 = 2 := by simp [s₀, countW_def]
  omega

private lemma exp_three_ge_fourteen : (14 : ℝ) ≤ Real.exp 3 := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.exp_add]
  nlinarith [exp_two_ge_seven]

private lemma smallDamping_tanh_abs_le {b : ℝ} (hb : |b| ≤ 2) {z : Fin 2 → ℝ}
    (hz : ∀ j, |z j| ≤ 1) (i : Fin 2) :
    |Real.tanh (nodInput smallDampingParams b z z i)| ≤ 165999 / 166001 := by
  let p := smallDampingParams
  have hexp1 : Real.exp 1 < 272 / 100 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp12 : Real.exp (2 * 6) ≤ 166000 := by
    rw [show Real.exp (2 * 6) = (Real.exp 1) ^ 12 by rw [← Real.exp_nat_mul]; norm_num]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le hexp1.le 12).trans (by norm_num)
  have h6 : Real.tanh 6 ≤ 165999 / 166001 :=
    (tanh_of_exp_two_mul_le (by norm_num) hexp12).trans_eq (by norm_num)
  have h1 : |p.selfWeight i * (p.basalAttn i + p.attnGain * z i ^ 2) * z i| ≤ 3 / 2 := by
    simp only [p, smallDampingParams, zero_mul, add_zero, one_mul]
    rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith [hz i]
  have h2 : |p.socialWeight i * ∑ j ∈ Finset.univ.erase i, p.adj i j * z j| ≤ 1 / 10 := by
    have hsoc := (abs_sum_erase_mul_le_matrixLinftyNorm p.adj hz i).trans
      witnessAdj_matrixLinftyNorm.le
    have hp_soc : p.socialWeight i = 1 / 10 := rfl
    rw [abs_mul, hp_soc, abs_of_nonneg (by norm_num)]; linarith
  have h3 : |p.envWeight i * b| ≤ 4 := by
    have hp_env : p.envWeight i = 2 := rfl
    rw [abs_mul, hp_env, abs_of_nonneg (by norm_num)]; linarith
  have hin : |nodInput p b z z i| ≤ 6 := by
    rw [nodInput_def, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans (by norm_num)
  have htanh_abs : |Real.tanh (nodInput p b z z i)| = Real.tanh |nodInput p b z z i| := by
    rcases le_total 0 (nodInput p b z z i) with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg
        (by simpa only [Real.tanh_zero] using strictMono_tanh_witness.monotone hx)]
    · have ht0 : Real.tanh (nodInput p b z z i) ≤ 0 := by
        simpa only [Real.tanh_zero] using strictMono_tanh_witness.monotone hx
      simp only [abs_of_nonpos hx, abs_of_nonpos ht0, Real.tanh_neg]
  rw [htanh_abs]
  exact (strictMono_tanh_witness.monotone hin).trans h6

private lemma smallDamping_boxInvariant (b : ℝ) (hb : |b| ≤ 2) :
    IsBoxInvariantFor smallDampingParams b := by
  refine isBoxInvariantFor_of_abs_tanh_le smallDampingParams b fun z hz i ↦ ?_
  have hle := smallDamping_tanh_abs_le hb hz i
  have hdamp : smallDampingParams.damping i = 99999 / 100000 := rfl
  rw [hdamp]; linarith

private lemma smallDamping_ww_lower (z₀ : Fin 2 → ℝ) (hz_lb : ∀ i, 1 / 3 ≤ z₀ i)
    (hz_ub : ∀ i, z₀ i ≤ 1) (t : ℝ) (ht : 0 ≤ t) (i : Fin 2) :
    1 / 3 ≤ nodFlow smallDampingParams 0 z₀ t i := by
  let p := smallDampingParams
  refine witness_ww_lower_aux p (smallDamping_boxInvariant 0 (by norm_num)) ?_ z₀ hz_lb hz_ub t ht
    i
  intro z hz j _
  have hexp : (5 / 2 : ℝ) ≤ Real.exp (2 * (12 / 25 : ℝ)) := by
    have h := Real.sum_le_exp_of_nonneg (x := (24 / 25 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at h
    norm_num at h; linarith [h]
  have htanh_lb : (3 / 7 : ℝ) ≤ Real.tanh (12 / 25) :=
    (by norm_num : (3 / 7 : ℝ) ≤ (5 / 2 - 1) / (5 / 2 + 1)).trans
      (tanh_of_exp_two_mul_ge (by norm_num) hexp)
  have hsoc : (3 / 10 : ℝ) ≤ ∑ k ∈ Finset.univ.erase j, p.adj j k * z k := by
    fin_cases j <;> simp [p, smallDampingParams, witnessAdj] <;>
      linarith [(hz 0).1, (hz 1).1]
  have hinp : (12 / 25 : ℝ) ≤ nodInput p 0 z z j := by
    rw [nodInput_def]
    have hp1 : p.selfWeight j = 1 := rfl
    have hp2 : p.basalAttn j = 3 / 2 := rfl
    have hp3 : p.attnGain = 0 := rfl
    have hp4 : p.socialWeight j = 1 / 10 := rfl
    have hp5 : p.envWeight j = 2 := rfl
    rw [hp1, hp2, hp3, hp4, hp5]
    simp only [zero_mul, add_zero, mul_zero, sub_zero, one_mul]; linarith [(hz j).1]
  have htanh := htanh_lb.trans (strictMono_tanh_witness.monotone hinp)
  rw [nodCompleteVectorField_apply]
  have hlam_eq : p.damping j = 99999 / 100000 := rfl
  rw [hlam_eq]; linarith

private lemma smallDamping_abs_le (z₀ : Fin 2 → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1)
    {b : ℝ} (hb : |b| ≤ 2) (i : Fin 2) :
    |nodFlow smallDampingParams b z₀ 4 i| ≤ 999999 / 1000000 := by
  let p := smallDampingParams
  have hinv : IsBoxInvariantFor p b := smallDamping_boxInvariant b hb
  have hlam_pos : (0 : ℝ) < p.damping i := by norm_num [p, smallDampingParams]
  have hexp_le : Real.exp (-p.damping i * 4) ≤ 1 / 14 := by
    have hlam_eq : p.damping i = 99999 / 100000 := rfl
    rw [hlam_eq]
    have hle := Real.exp_le_exp.mpr (show -(99999 / 100000 : ℝ) * 4 ≤ -3 by norm_num)
    rw [Real.exp_neg, ← one_div] at hle
    exact hle.trans (one_div_le_one_div_of_le (by norm_num) exp_three_ge_fourteen)
  refine witness_abs_nodFlow_le_of_tanh_bd p b hinv z₀ hz₀ (by norm_num) i hlam_pos
    (fun t ht ↦ smallDamping_tanh_abs_le hb (fun j ↦ abs_nodFlow_le_one p b hinv hz₀ ht.1 j) i) ?_
  let c : ℝ := (165999 / 166001 : ℝ) / (99999 / 100000)
  have hlam_eq : p.damping i = 99999 / 100000 := rfl
  rw [hlam_eq] at hexp_le ⊢
  have hmul := mul_le_mul_of_nonneg_left hexp_le (by norm_num [c] : (0 : ℝ) ≤ 1 - c)
  norm_num [c] at hmul ⊢; linarith

/-- Concrete $N = 2$ non-degenerate intended-domain witness for **Theorem 1** in the small-damping
regime ($0 < \lambda_i = 99999/100000 < 1$): invariance of $[-1, 1]^2$ is established via the
small-input bound `IsBoxInvariantFor`, with positive self-reinforcement ($\omega_i = 1$), basal
attention ($u_{0_i} = 3/2$), social coupling ($\alpha_i = 1/10$ along $\mathbf{1}\mathbf{1}^T - I$),
environmental weight ($\gamma_i = 2$), decision interval $\Delta t_D = 4$, waiting-pool drift
$\zeta = 1/20$, separation $\overline{m} = 1/5$, and upper bound $\psi = 999999/1000000 < 1$. -/
theorem theorem1_n2_small_damping_witness :
    ∃ (p : NODParams 2) (Δt_D : ℝ) (s₀ : ABQMState 2) (ζ mBar ψ : ℝ),
      (∃ i j, p.adj i j ≠ 0) ∧ (∀ i, 0 < p.selfWeight i) ∧ (∀ i, 0 < p.socialWeight i) ∧
      (∀ i, 0 < p.envWeight i) ∧ ¬ inNashBand s₀.2 ∧
      s₀ ∈ abqmOpinionBox 2 ∧ 0 < ζ ∧
      (∀ i, 0 < p.damping i ∧ p.damping i < 1) ∧
      (∀ ℓ : Fin 2 → QueueLoc, IsBoxInvariantFor p (queueImbalance ℓ : ℝ)) ∧
      (∀ i, 0 ≤ p.selfWeight i) ∧ 0 ≤ p.attnGain ∧ (∀ i, 0 ≤ p.socialWeight i) ∧
      (∀ i, 0 ≤ p.envWeight i) ∧ 0 < mBar ∧
      (∀ i, p.selfWeight i * (|p.basalAttn i| + p.attnGain) +
        p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2) ∧
      (∀ i, (1 / p.damping i) *
        Real.log ((p.damping i + Real.tanh mBar) / Real.tanh mBar) < Δt_D) ∧
      0 ≤ ψ ∧ ψ < 1 ∧
      (∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), nashHitTime 2 ω < ⊤) ∧
      (∫⁻ ω, (nashHitTime 2 ω : ℝ≥0∞) ∂(abqmChainLaw p Δt_D s₀) ≠ ⊤) ∧
      (∫⁻ ω, (nashHitTime 2 ω : ℝ≥0∞) ∂(abqmChainLaw p Δt_D s₀)).toReal ≤
        (2 : ℝ) / ζ +
          1 / nashHitMinProb 2 (by decide) (uniformOpinionLowerBound p (by decide) mBar Δt_D)
            ψ := by
  let p : NODParams 2 := smallDampingParams
  let Δt_D : ℝ := 4
  let s₀ : ABQMState 2 := (fun _ ↦ 1, fun _ ↦ .W)
  let ζ : ℝ := 1 / 20
  let mBar : ℝ := 1 / 5
  let ψ : ℝ := 999999 / 1000000
  have hlam : ∀ i, 0 < p.damping i ∧ p.damping i < 1 := fun _ ↦ by
    norm_num [p, smallDampingParams]
  have hlam_pos : ∀ i, 0 < p.damping i := fun i ↦ (hlam i).1
  have himb_le2 : ∀ ℓ : Fin 2 → QueueLoc, |(queueImbalance ℓ : ℝ)| ≤ 2 := fun ℓ ↦ by
    have hA : (countA ℓ : ℝ) ≤ 2 := by exact_mod_cast countA_le ℓ
    have hB : (countB ℓ : ℝ) ≤ 2 := by exact_mod_cast countB_le ℓ
    have heq : (queueImbalance ℓ : ℝ) = (countA ℓ : ℝ) - (countB ℓ : ℝ) := by
      rw [queueImbalance_def]; push_cast; ring
    rw [heq, abs_le]
    exact ⟨by linarith [show (0 : ℝ) ≤ countA ℓ from Nat.cast_nonneg _],
      by linarith [show (0 : ℝ) ≤ countB ℓ from Nat.cast_nonneg _]⟩
  have hinv : ∀ ℓ : Fin 2 → QueueLoc, IsBoxInvariantFor p (queueImbalance ℓ : ℝ) := fun ℓ ↦
    smallDamping_boxInvariant _ (himb_le2 ℓ)
  have hω : ∀ i, 0 ≤ p.selfWeight i := fun _ ↦ by norm_num [p, smallDampingParams]
  have hK : 0 ≤ p.attnGain := by norm_num [p, smallDampingParams]
  have hα : ∀ i, 0 ≤ p.socialWeight i := fun _ ↦ by norm_num [p, smallDampingParams]
  have hγ : ∀ i, 0 ≤ p.envWeight i := fun _ ↦ by norm_num [p, smallDampingParams]
  have hs₀ : s₀ ∈ abqmOpinionBox 2 := fun _ ↦ by norm_num [s₀]
  have hA_norm : matrixLinftyNorm p.adj = 1 := witnessAdj_matrixLinftyNorm
  have hsuff : ∀ i, p.selfWeight i * (|p.basalAttn i| + p.attnGain) +
      p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2 := fun _ ↦ by
    rw [hA_norm]; norm_num [p, smallDampingParams, mBar]
  have hdt : ∀ i, (1 / p.damping i) *
      Real.log ((p.damping i + Real.tanh mBar) / Real.tanh mBar) < Δt_D := fun _ ↦ by
    have hexp_25 : (7 / 5 : ℝ) ≤ Real.exp (2 * (1 / 5 : ℝ)) := by
      have h := Real.sum_le_exp_of_nonneg (x := (2 / 5 : ℝ)) (by norm_num) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial] at h
      norm_num at h; linarith [h]
    have htanh_lb : (1 / 6 : ℝ) ≤ Real.tanh (1 / 5) :=
      (by norm_num : (1 / 6 : ℝ) ≤ (7 / 5 - 1) / (7 / 5 + 1)).trans
        (tanh_of_exp_two_mul_ge (by norm_num) hexp_25)
    have hrat : ((99999 / 100000 : ℝ) + Real.tanh (1 / 5)) / Real.tanh (1 / 5) ≤ 7 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hlog_le := Real.log_le_log (by positivity) hrat
    have hlog7 : Real.log 7 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num)).mpr exp_two_ge_seven
    dsimp only [p, smallDampingParams, mBar, Δt_D]; linarith
  have hupper : ∀ k : ℕ, ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀),
      countW (ω k).2 = 0 → ¬ inNashBand (ω k).2 →
        ∀ i, (if 0 < queueImbalance (ω k).2 then (ω k).2 i = .A else (ω k).2 i = .B) →
          |abqmNextOpinion p Δt_D (ω k) i| ≤ ψ := fun k ↦ by
    filter_upwards [markovChainLaw_ae_mem_opinionBox p Δt_D hinv (by norm_num [Δt_D]) hs₀] with
      ω hω_box _ _ i _
    rw [abqmNextOpinion_def]
    exact smallDamping_abs_le (ω k).1 (hω_box k) (himb_le2 (ω k).2) i
  have hW1_step : ∀ (z₀ : Fin 2 → ℝ), (∀ j, |z₀ j| ≤ 1) → ∀ (ℓ : Fin 2 → QueueLoc),
      countW ℓ = 1 → ∃ i : Fin 2, ℓ i = .W ∧
        ζ ≤ |nodFlow p (queueImbalance ℓ : ℝ) z₀ Δt_D i| := by
    refine witness_hW1_of_bound p hlam_pos hinv (ν := 2 / 5) (Δt_D := Δt_D) (ζ := ζ)
      (by norm_num [Δt_D])
      (witness_hW1_linear_input p (u0 := 3 / 2) (soc := 1 / 10) (env := 2) (ν := 2 / 5)
        rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        hA_norm (by norm_num) (by norm_num) (by norm_num)) ?_
    intro i₀
    have hexp_le : Real.exp (-p.damping i₀ * Δt_D) ≤ 1 / 14 := by
      have hlam_eq : p.damping i₀ = 99999 / 100000 := rfl
      have hdt_eq : Δt_D = 4 := rfl
      rw [hlam_eq, hdt_eq]
      have hle := Real.exp_le_exp.mpr (show -(99999 / 100000 : ℝ) * 4 ≤ -3 by norm_num)
      rw [Real.exp_neg, ← one_div] at hle
      exact hle.trans (one_div_le_one_div_of_le (by norm_num) exp_three_ge_fourteen)
    have hexp_1mr : 0 ≤ 1 - Real.exp (-p.damping i₀ * Δt_D) := by linarith [hexp_le]
    have htanh_25 : (1 / 3 : ℝ) ≤ Real.tanh (2 / 5) := by
      have hexp45 : (2 : ℝ) ≤ Real.exp (2 * (2 / 5 : ℝ)) := by
        have h := Real.sum_le_exp_of_nonneg (x := (4 / 5 : ℝ)) (by norm_num) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial] at h
        norm_num at h; linarith [h]
      exact (by norm_num : (1 / 3 : ℝ) ≤ (2 - 1) / (2 + 1)).trans
        (tanh_of_exp_two_mul_ge (by norm_num) hexp45)
    have hlam_eq : p.damping i₀ = 99999 / 100000 := rfl
    rw [hlam_eq] at hexp_le hexp_1mr ⊢
    have hdiv_le : (1 / 3 : ℝ) / (99999 / 100000) ≤ Real.tanh (2 / 5) / (99999 / 100000) :=
      div_le_div_of_nonneg_right htanh_25 (by norm_num)
    have hmul_le := mul_le_mul_of_nonneg_right hdiv_le hexp_1mr
    linarith [hexp_le, hmul_le]
  have hjoin := witness_hjoin_of_bounds p Δt_D (by norm_num [Δt_D]) hinv s₀ hs₀
    (fun _ ↦ by norm_num [s₀])
    (fun z₀ hlb hub i ↦ smallDamping_ww_lower z₀ hlb hub Δt_D (by norm_num [Δt_D]) i)
    ζ hW1_step
    (fun z₀ hlb hub ↦ (show ζ ≤ 1 / 3 by norm_num [ζ]).trans
      ((smallDamping_ww_lower z₀ hlb hub Δt_D (by norm_num [Δt_D]) 0).trans (le_abs_self _)))
  have hthm := finite_expected_nash_hitting_time p (by decide) Δt_D s₀ hs₀
    (by norm_num [ζ] : 0 < ζ) hlam_pos hinv hω hK hα hγ hjoin
    (by norm_num [mBar] : 0 < mBar) hsuff hdt
    (by norm_num [ψ] : 0 ≤ ψ) (by norm_num [ψ] : ψ < 1) hupper
  refine ⟨p, Δt_D, s₀, ζ, mBar, ψ, ⟨0, 1, by simp [p, smallDampingParams, witnessAdj]⟩,
    fun _ ↦ by norm_num [p, smallDampingParams], fun _ ↦ by norm_num [p, smallDampingParams],
    fun _ ↦ by norm_num [p, smallDampingParams], ?_, hs₀, by norm_num [ζ], hlam, hinv, hω, hK,
    hα, hγ, by norm_num [mBar], hsuff, hdt, by norm_num [ψ], by norm_num [ψ], hthm.1, hthm.2.1,
    hthm.2.2⟩
  intro hband
  have hW0 : countW s₀.2 = 0 := hband.1
  have hW2 : countW s₀.2 = 2 := by simp [s₀, countW_def]
  omega

end Witness

end Papers.arxiv_2603_27972

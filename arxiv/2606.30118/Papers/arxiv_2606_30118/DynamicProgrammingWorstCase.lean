module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-hun Kim, Vianney Perchet, "Effective
   Horizons for Prophet Inequalities with Discounted I.I.D. Rewards", arXiv:2606.30118 (v2),
   https://arxiv.org/abs/2606.30118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30118.DynamicProgramming
public import Papers.arxiv_2606_30118.TwoPointScale

/-!
# Dynamic Programming Worst-Case Asymptotics and the $1/2$ Barrier

Formalizes Theorem 5 of `arXiv:2606.30118v2` (`DP.tex`, `proof_DP.tex`
Appendix A.6) on `twoPointUniformMeasure (1 / (n : ℝ) ^ 2)` under standard Lean axioms: analytic
cutoff/minimax optimization, probability-space Bellman reduction via `dpTailPhaseCutoffReward`,
exact convergence of $\mathrm{CR}_{S m}(\tau_{\mathrm{DP}})$, the universal `Filter.limsup` upper
bound for all natural-filtration stopping times, and the $1/2$ barrier.

## Main declarations

- Analytic cutoff/minimax: `dpPhaseCutoffReward`, `dpPhaseCutoffReward_le_max_endpoints`,
  `tendsto_dpPhaseCutoffReward`, `dpAsymptoticCR1`, `dpAsymptoticCRS`, `dpWorstCaseY`,
  `dpAsymptoticBound_le_max_dpAsymptoticCR`, `max_dpAsymptoticCR_dpWorstCaseY`.
- Bellman reduction & Theorem 5: `dpTailPhaseCutoffReward`,
  `dpBellmanValue_twoPoint_zero_eq_max_endpoints`,
  `tendsto_competitiveRatio_dpStoppingTime_dpWorstCaseY`,
  `limsup_competitiveRatio_le_dpAsymptoticBound`, `tendsto_dpAsymptoticBound_half`, `thm_dp_worst`.

## Source correspondence

- `DP.tex` (Section 5, Theorem 5) and `proof_DP.tex` (Appendix A.6).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2606_30118

/-! ### Analytic DP phase-cutoff reward and minimax optimization -/

/-- Step 1 of the DP worst-case analysis: when $V_{i+1} \le g^s n$ in phase $s$, the Bellman
maximum selects immediate acceptance of $g^s n$. -/
theorem dp_accept_rare_at_n {g : ℝ} {s n : ℕ} {V_next : ℝ} (hV : V_next ≤ g ^ s * (n : ℝ)) :
    max (g ^ s * (n : ℝ)) V_next = g ^ s * (n : ℝ) :=
  max_eq_left hV

private theorem dp_continue_common_of_pow_pos {g q y : ℝ} {s n : ℕ} {V_next : ℝ}
    (hgs : 0 < g ^ s) (hq : 0 < q) (hy : y < (n : ℝ))
    (hV : q * (g ^ s * (n : ℝ)) + (1 - q) * (g ^ s * y) ≤ V_next) :
    g ^ s * y < V_next ∧ max (g ^ s * y) V_next = V_next := by
  have hdecomp : q * (g ^ s * (n : ℝ)) + (1 - q) * (g ^ s * y) =
      g ^ s * y + q * g ^ s * ((n : ℝ) - y) := by ring
  have hlt : g ^ s * y < V_next := by
    linarith [mul_pos (mul_pos hq hgs) (sub_pos.mpr hy)]
  exact ⟨hlt, max_eq_right (le_of_lt hlt)⟩

/-- Step 2 of the DP worst-case analysis: strictly inside phase $s$ ($g > 0$, $q > 0$, $y < n$),
the one-step continuation value strictly exceeds $g^s y$. -/
theorem dp_continue_common_inside_phase {g q y : ℝ} {s n : ℕ} {V_next : ℝ}
    (hg : 0 < g) (hq : 0 < q) (hy : y < (n : ℝ))
    (hV : q * (g ^ s * (n : ℝ)) + (1 - q) * (g ^ s * y) ≤ V_next) :
    g ^ s * y < V_next ∧ max (g ^ s * y) V_next = V_next :=
  dp_continue_common_of_pow_pos (pow_pos hg s) hq hy hV

/-- Exact expected reward $\mathbb{E}[X_{\tau_K}]$ of the phase-boundary cutoff rule $\tau_K$ on
the two-point hard instance with per-phase length $m$, horizon $n$, and rare probability
$1 / n^2$. -/
noncomputable def dpPhaseCutoffReward (g : ℝ) (m n : ℕ) (y : ℝ) (K : ℕ) : ℝ :=
  ((1 - 1 / (n : ℝ) ^ 2) ^ m) ^ K * g ^ (K - 1) * y +
    ∑ s ∈ Finset.range K,
      ((1 - 1 / (n : ℝ) ^ 2) ^ m) ^ s * (1 - (1 - 1 / (n : ℝ) ^ 2) ^ m) * g ^ s * (n : ℝ)

theorem dpPhaseCutoffReward_def (g : ℝ) (m n : ℕ) (y : ℝ) (K : ℕ) :
    dpPhaseCutoffReward g m n y K =
      ((1 - 1 / (n : ℝ) ^ 2) ^ m) ^ K * g ^ (K - 1) * y +
        ∑ s ∈ Finset.range K, ((1 - 1 / (n : ℝ) ^ 2) ^ m) ^ s *
          (1 - (1 - 1 / (n : ℝ) ^ 2) ^ m) * g ^ s * (n : ℝ) := by rfl

/-- Step 5: one-step increment identity for `dpPhaseCutoffReward` at any $K \ge 1$. -/
theorem dpPhaseCutoffReward_succ_sub (g : ℝ) (m n : ℕ) (y : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    dpPhaseCutoffReward g m n y (K + 1) - dpPhaseCutoffReward g m n y K =
      ((1 - 1 / (n : ℝ) ^ 2) ^ m) ^ K * g ^ (K - 1) *
        (g * (n : ℝ) * (1 - (1 - 1 / (n : ℝ) ^ 2) ^ m) +
          y * (g * (1 - 1 / (n : ℝ) ^ 2) ^ m - 1)) := by
  rcases Nat.exists_eq_add_of_le' hK with ⟨K', rfl⟩
  rw [dpPhaseCutoffReward_def, dpPhaseCutoffReward_def, Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, pow_succ]; ring

/-- Endpoint optimality of `dpPhaseCutoffReward` over $K \in \{1, \dots, S\}$. -/
theorem dpPhaseCutoffReward_le_max_endpoints {g : ℝ} (hg : 0 ≤ g) (m : ℕ) {n : ℕ} (_hn : 1 ≤ n)
    (y : ℝ) {S K : ℕ} (hK1 : 1 ≤ K) (hKS : K ≤ S) :
    dpPhaseCutoffReward g m n y K ≤
      max (dpPhaseCutoffReward g m n y 1) (dpPhaseCutoffReward g m n y S) := by
  let r := (1 - 1 / (n : ℝ) ^ 2) ^ m
  have hr : 0 ≤ r := pow_nonneg (one_sub_inv_sq_nonneg n) m
  let D := g * (n : ℝ) * (1 - r) + y * (g * r - 1)
  rcases le_or_gt 0 D with hD | hD
  · refine le_max_of_le_right ?_
    have hmono : ∀ j : ℕ, dpPhaseCutoffReward g m n y K ≤ dpPhaseCutoffReward g m n y (K + j) := by
      intro j; induction j with
      | zero => simp
      | succ j ih =>
        have hstep := dpPhaseCutoffReward_succ_sub g m n y (le_trans hK1 (Nat.le_add_right K j))
        have hnn : 0 ≤ r ^ (K + j) * g ^ (K + j - 1) * D :=
          mul_nonneg (mul_nonneg (pow_nonneg hr _) (pow_nonneg hg _)) hD
        dsimp only [r, D] at hnn; rw [← Nat.add_assoc]; linarith
    simpa [Nat.add_sub_of_le hKS] using hmono (S - K)
  · refine le_max_of_le_left ?_
    have hanti : ∀ j : ℕ, dpPhaseCutoffReward g m n y (1 + j) ≤ dpPhaseCutoffReward g m n y 1 := by
      intro j; induction j with
      | zero => simp
      | succ j ih =>
        have hstep := dpPhaseCutoffReward_succ_sub g m n y (Nat.le_add_right 1 j)
        have hnp : r ^ (1 + j) * g ^ (1 + j - 1) * D ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (pow_nonneg hr _) (pow_nonneg hg _)) (le_of_lt hD)
        dsimp only [r, D] at hnp; rw [← Nat.add_assoc]; linarith
    simpa [Nat.add_sub_of_le hK1] using hanti (K - 1)

/-- Step 6: as $m \to \infty$ (with $n = S m$), `dpPhaseCutoffReward g m (S * m) y K` converges to
$g^{K-1} y + \frac{1}{S} \sum_{s=0}^{K-1} g^s$. -/
theorem tendsto_dpPhaseCutoffReward (g : ℝ) {S : ℕ} (hS : 0 < S) (y : ℝ) (K : ℕ) :
    Tendsto (fun m : ℕ ↦ dpPhaseCutoffReward g m (S * m) y K) atTop
      (𝓝 (g ^ (K - 1) * y + ∑ s ∈ Finset.range K, (S : ℝ)⁻¹ * g ^ s)) := by
  have hr := tendsto_dpPhaseSurvivalProb hS
  have hscale := tendsto_dpPhaseRareScale hS
  have hfirst : Tendsto
      (fun m : ℕ ↦ ((1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) ^ m) ^ K * g ^ (K - 1) * y)
      atTop (𝓝 (g ^ (K - 1) * y)) := by
    simpa using ((hr.pow K).mul_const (g ^ (K - 1))).mul_const y
  have hsum : Tendsto
      (fun m : ℕ ↦ ∑ s ∈ Finset.range K, ((1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) ^ m) ^ s *
        (1 - (1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) ^ m) * g ^ s * ((S * m : ℕ) : ℝ))
      atTop (𝓝 (∑ s ∈ Finset.range K, (S : ℝ)⁻¹ * g ^ s)) := by
    refine tendsto_finsetSum (Finset.range K) fun s _ ↦ ?_
    have h1 : Tendsto (fun m : ℕ ↦ ((1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) ^ m) ^ s *
          ((1 - (1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) ^ m) * ((S * m : ℕ) : ℝ)) * g ^ s)
        atTop (𝓝 (1 ^ s * (S : ℝ)⁻¹ * g ^ s)) := ((hr.pow s).mul hscale).mul_const (g ^ s)
    rw [one_pow, one_mul] at h1; exact h1.congr fun m ↦ by ring
  simpa only [dpPhaseCutoffReward_def] using hfirst.add hsum

/-- As $m \to \infty$, `dpPhaseCutoffReward g m (S * m) y 1` converges to $y + 1 / S$. -/
theorem tendsto_dpPhaseCutoffReward_one (g : ℝ) {S : ℕ} (hS : 0 < S) (y : ℝ) :
    Tendsto (fun m : ℕ ↦ dpPhaseCutoffReward g m (S * m) y 1) atTop (𝓝 (y + (S : ℝ)⁻¹)) := by
  simpa using tendsto_dpPhaseCutoffReward g hS y 1

/-- As $m \to \infty$, `dpPhaseCutoffReward g m (S * m) y S` converges to
$g^{S-1} y + c_{\widetilde{\gamma}}$. -/
theorem tendsto_dpPhaseCutoffReward_self (g : ℝ) {S : ℕ} (hS : 0 < S) (y : ℝ) :
    Tendsto (fun m : ℕ ↦ dpPhaseCutoffReward g m (S * m) y S) atTop
      (𝓝 (g ^ (S - 1) * y + canonicalDecayAvg g S)) := by
  have h := tendsto_dpPhaseCutoffReward g hS y S
  have heq : ∑ s ∈ Finset.range S, (S : ℝ)⁻¹ * g ^ s = canonicalDecayAvg g S := by
    rw [canonicalDecayAvg_def, ← Finset.mul_sum, div_eq_inv_mul]
  rwa [heq] at h

/-- Asymptotic competitive ratio $A(y) = \frac{y + 1/S}{y + c_{\widetilde{\gamma}}}$ of $\tau_1$. -/
noncomputable def dpAsymptoticCR1 (g : ℝ) (S : ℕ) (y : ℝ) : ℝ :=
  (y + (S : ℝ)⁻¹) / (y + canonicalDecayAvg g S)

theorem dpAsymptoticCR1_def (g : ℝ) (S : ℕ) (y : ℝ) :
    dpAsymptoticCR1 g S y = (y + (S : ℝ)⁻¹) / (y + canonicalDecayAvg g S) := by rfl

/-- Asymptotic competitive ratio $B(y) = \frac{\widetilde{\gamma}^{S-1} y + c_{\widetilde{\gamma}}}
{y + c_{\widetilde{\gamma}}}$ of $\tau_S$. -/
noncomputable def dpAsymptoticCRS (g : ℝ) (S : ℕ) (y : ℝ) : ℝ :=
  (g ^ (S - 1) * y + canonicalDecayAvg g S) / (y + canonicalDecayAvg g S)

theorem dpAsymptoticCRS_def (g : ℝ) (S : ℕ) (y : ℝ) :
    dpAsymptoticCRS g S y =
      (g ^ (S - 1) * y + canonicalDecayAvg g S) / (y + canonicalDecayAvg g S) := by rfl

/-- Worst-case common reward parameter $y^\star = \frac{\widetilde{\gamma}}{S(1 -
\widetilde{\gamma})}$ equalizing $A(y)$ and $B(y)$ for $\widetilde{\gamma} \in [0, 1)$. -/
noncomputable def dpWorstCaseY (g : ℝ) (S : ℕ) : ℝ :=
  g / ((S : ℝ) * (1 - g))

theorem dpWorstCaseY_def (g : ℝ) (S : ℕ) :
    dpWorstCaseY g S = g / ((S : ℝ) * (1 - g)) := by rfl

/-- Nonnegativity of `dpWorstCaseY g S` for $g \in [0, 1)$. -/
theorem dpWorstCaseY_nonneg {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (S : ℕ) :
    0 ≤ dpWorstCaseY g S :=
  div_nonneg hg0 (mul_nonneg (Nat.cast_nonneg S) (sub_nonneg.mpr (le_of_lt hg1)))

/-- For $S \ge 1$ and $g \ge 0$, $1 / S \le c_{\widetilde{\gamma}}$. -/
theorem inv_le_canonicalDecayAvg {g : ℝ} (hg : 0 ≤ g) {S : ℕ} (hS : 0 < S) :
    (S : ℝ)⁻¹ ≤ canonicalDecayAvg g S := by
  rw [canonicalDecayAvg_def, inv_eq_one_div, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hS)]
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hS) with ⟨S', rfl⟩
  rw [Finset.sum_range_succ']; simp only [pow_zero]
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range S') ↦ pow_nonneg hg (k + 1)]

/-- For $S \ge 1$ and $g \ge 0$, $A(y)$ is monotone non-decreasing on $[0, \infty)$. -/
theorem monotoneOn_dpAsymptoticCR1 {g : ℝ} (hg : 0 ≤ g) {S : ℕ} (hS : 0 < S) :
    MonotoneOn (dpAsymptoticCR1 g S) (Ici (0 : ℝ)) := by
  intro y₁ hy₁ y₂ hy₂ hy
  have hc_pos := canonicalDecayAvg_pos hg hS
  have hc_ge := inv_le_canonicalDecayAvg hg hS
  rw [dpAsymptoticCR1_def, dpAsymptoticCR1_def,
    div_le_div_iff₀ (add_pos_of_nonneg_of_pos hy₁ hc_pos) (add_pos_of_nonneg_of_pos hy₂ hc_pos)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hc_ge)]

/-- For $S \ge 1$ and $g \in [0, 1]$, $B(y)$ is antitone on $[0, \infty)$. -/
theorem antitoneOn_dpAsymptoticCRS {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) {S : ℕ} (hS : 0 < S) :
    AntitoneOn (dpAsymptoticCRS g S) (Ici (0 : ℝ)) := by
  intro y₁ hy₁ y₂ hy₂ hy
  have hc_pos := canonicalDecayAvg_pos hg0 hS
  have hg_pow : g ^ (S - 1) ≤ 1 := pow_le_one₀ hg0 hg1
  rw [dpAsymptoticCRS_def, dpAsymptoticCRS_def,
    div_le_div_iff₀ (add_pos_of_nonneg_of_pos hy₂ hc_pos) (add_pos_of_nonneg_of_pos hy₁ hc_pos)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hg_pow)) (le_of_lt hc_pos)]

/-- At $y^\star = \mathrm{dpWorstCaseY}\ g\ S$, $A(y^\star) = \frac{1}{1 + g - g^S}$. -/
theorem dpAsymptoticCR1_dpWorstCaseY {g : ℝ} (hg1 : g < 1) {S : ℕ} (hS : 0 < S) :
    dpAsymptoticCR1 g S (dpWorstCaseY g S) = dpAsymptoticBound g S := by
  have hSr_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS)
  have h1g : 1 - g ≠ 0 := sub_ne_zero.mpr (ne_of_lt hg1).symm
  rw [dpAsymptoticCR1_def, dpWorstCaseY_def, canonicalDecayAvg_eq_of_ne_one (ne_of_lt hg1) S,
    dpAsymptoticBound_def]
  have hnum : g / ((S : ℝ) * (1 - g)) + (S : ℝ)⁻¹ = 1 / ((S : ℝ) * (1 - g)) := by
    field_simp; ring
  have hden : g / ((S : ℝ) * (1 - g)) + (1 - g ^ S) / ((S : ℝ) * (1 - g)) =
      (1 + g - g ^ S) / ((S : ℝ) * (1 - g)) := by field_simp; ring
  rw [hnum, hden, div_div_div_cancel_right₀ (mul_ne_zero hSr_ne h1g), one_div]

/-- At $y^\star = \mathrm{dpWorstCaseY}\ g\ S$, $B(y^\star) = \frac{1}{1 + g - g^S}$. -/
theorem dpAsymptoticCRS_dpWorstCaseY {g : ℝ} (hg1 : g < 1) {S : ℕ} (hS : 0 < S) :
    dpAsymptoticCRS g S (dpWorstCaseY g S) = dpAsymptoticBound g S := by
  have hSr_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS)
  have h1g : 1 - g ≠ 0 := sub_ne_zero.mpr (ne_of_lt hg1).symm
  have hpow : g ^ (S - 1) * g = g ^ S := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hS) with ⟨S', rfl⟩; simp [pow_succ]
  rw [dpAsymptoticCRS_def, dpWorstCaseY_def, ← mul_div_assoc, hpow,
    canonicalDecayAvg_eq_of_ne_one (ne_of_lt hg1) S, dpAsymptoticBound_def]
  have hnum : g ^ S / ((S : ℝ) * (1 - g)) + (1 - g ^ S) / ((S : ℝ) * (1 - g)) =
      1 / ((S : ℝ) * (1 - g)) := by field_simp; ring
  have hden : g / ((S : ℝ) * (1 - g)) + (1 - g ^ S) / ((S : ℝ) * (1 - g)) =
      (1 + g - g ^ S) / ((S : ℝ) * (1 - g)) := by field_simp; ring
  rw [hnum, hden, div_div_div_cancel_right₀ (mul_ne_zero hSr_ne h1g), one_div]

/-- For all $y \ge 0$, $\max(A(y), B(y))$ is bounded below by `dpAsymptoticBound g S`. -/
theorem dpAsymptoticBound_le_max_dpAsymptoticCR {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) {S : ℕ}
    (hS : 0 < S) {y : ℝ} (hy : 0 ≤ y) :
    dpAsymptoticBound g S ≤ max (dpAsymptoticCR1 g S y) (dpAsymptoticCRS g S y) := by
  have hy_star := dpWorstCaseY_nonneg hg0 hg1 S
  rcases le_total (dpWorstCaseY g S) y with hle | hge
  · refine le_max_of_le_left ?_
    rw [← dpAsymptoticCR1_dpWorstCaseY hg1 hS]
    exact monotoneOn_dpAsymptoticCR1 hg0 hS hy_star hy hle
  · refine le_max_of_le_right ?_
    rw [← dpAsymptoticCRS_dpWorstCaseY hg1 hS]
    exact antitoneOn_dpAsymptoticCRS hg0 (le_of_lt hg1) hS hy hy_star hge

/-- Exact minimax attainment of `dpAsymptoticBound g S` at $y = \mathrm{dpWorstCaseY}\ g\ S$. -/
theorem max_dpAsymptoticCR_dpWorstCaseY {g : ℝ} (hg1 : g < 1) {S : ℕ} (hS : 0 < S) :
    max (dpAsymptoticCR1 g S (dpWorstCaseY g S)) (dpAsymptoticCRS g S (dpWorstCaseY g S)) =
      dpAsymptoticBound g S := by
  rw [dpAsymptoticCR1_dpWorstCaseY hg1 hS, dpAsymptoticCRS_dpWorstCaseY hg1 hS, max_self]

/-! ### Probability-space Bellman reduction on `twoPointUniformMeasure` -/

private theorem stagePhase_mono (n_s : ℕ → ℕ) (S : ℕ) : Monotone (stagePhase n_s S) := by
  intro _ _ hij; rw [stagePhase_def, stagePhase_def]
  exact Finset.card_le_card fun _ ht ↦ by
    simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, le_trans ht.2 hij⟩

/-- Step 1 on `twoPointUniformMeasure`: for every stage $i$, $V_{i+1} \le
g^{\mathrm{stagePhase}\ i} (S m)$. -/
theorem dpBellmanValue_twoPoint_le_stageDecay_mul {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (S m : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hyn : y ≤ ((S * m : ℕ) : ℝ)) (i : ℕ) :
    dpBellmanValue (twoPointUniformMeasure (1 / ((S * m : ℕ) : ℝ) ^ 2))
      (decayedReward (fun _ ↦ g) (fun _ ↦ m) S
        (twoPointBaseReward twoPointCanonicalRareEvent (S * m) y))
      (S * m) (i + 1) ≤ g ^ stagePhase (fun _ ↦ m) S i * ((S * m : ℕ) : ℝ) := by
  have : IsProbabilityMeasure (twoPointUniformMeasure (1 / ((S * m : ℕ) : ℝ) ^ 2)) :=
    isProbabilityMeasure_twoPointUniformMeasure_inv_sq (S * m)
  refine dpBellmanValue_le_const _ (mul_nonneg (pow_nonneg hg0 _) (Nat.cast_nonneg _)) ?_
  intro j hij _
  refine Eventually.of_forall fun ω ↦ ?_
  have hdec := pow_le_pow_of_le_one hg0 hg1 (stagePhase_mono (fun _ ↦ m) S (Nat.le_of_succ_le hij))
  have hbase_nn : 0 ≤ twoPointBaseReward twoPointCanonicalRareEvent (S * m) y j ω := by
    by_cases hE : ω ∈ twoPointCanonicalRareEvent j
    · rw [twoPointBaseReward_of_mem hE]; exact Nat.cast_nonneg _
    · rw [twoPointBaseReward_of_notMem hE]; exact hy0
  have hbase_le : twoPointBaseReward twoPointCanonicalRareEvent (S * m) y j ω ≤
      ((S * m : ℕ) : ℝ) := by
    by_cases hE : ω ∈ twoPointCanonicalRareEvent j
    · rw [twoPointBaseReward_of_mem hE]
    · rw [twoPointBaseReward_of_notMem hE]; exact hyn
  rw [decayedReward_def, stageDecay_def, cumDecay_const]
  exact mul_le_mul hdec hbase_le hbase_nn (pow_nonneg hg0 _)

private theorem dpBellmanValue_twoPoint_step_in_phase {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    {S m s i : ℕ} (hs : s < S) (hsi : s * m ≤ i) (his : i < (s + 1) * m)
    {y : ℝ} (hy0 : 0 ≤ y) (hyn : y ≤ ((S * m : ℕ) : ℝ)) :
    let q := 1 / ((S * m : ℕ) : ℝ) ^ 2
    let μ := twoPointUniformMeasure q
    let X := twoPointDecayedReward (fun _ ↦ g) (fun _ ↦ m) S (S * m) y twoPointCanonicalRareEvent
    dpBellmanValue μ X (S * m) i = q * (g ^ s * ((S * m : ℕ) : ℝ)) +
      (1 - q) * max (g ^ s * y) (dpBellmanValue μ X (S * m) (i + 1)) := by
  intro q μ X
  have : IsProbabilityMeasure μ := isProbabilityMeasure_twoPointUniformMeasure_inv_sq (S * m)
  have hi_mem : i ∈ phaseInterval (fun _ ↦ m) s := by
    rw [mem_phaseInterval, cumPhaseLen_const, cumPhaseLen_const]; exact ⟨hsi, his⟩
  have hstep1 : dpBellmanValue μ X (S * m) (i + 1) ≤ g ^ s * ((S * m : ℕ) : ℝ) := by
    have h := dpBellmanValue_twoPoint_le_stageDecay_mul hg0 hg1 S m hy0 hyn i
    rwa [stagePhase_of_mem_phaseInterval hi_mem hs] at h
  have hX_eq : ∀ ω, max (X i ω) (dpBellmanValue μ X (S * m) (i + 1)) =
      (fun z ↦ max (g ^ s * z) (dpBellmanValue μ X (S * m) (i + 1)))
        (twoPointBaseReward twoPointCanonicalRareEvent (S * m) y i ω) := fun ω ↦ by
    dsimp only [X]
    rw [twoPointDecayedReward_of_mem_phaseInterval _ _ _ _ hi_mem hs, cumDecay_const]
  rw [dpBellmanValue_of_lt μ X (lt_of_lt_of_le his (Nat.mul_le_mul_right m hs))]
  simp_rw [hX_eq]
  rw [integral_comp_twoPointBaseReward μ
      (fun z ↦ max (g ^ s * z) (dpBellmanValue μ X (S * m) (i + 1))) (S * m) y
      (measurableSet_twoPointCanonicalRareEvent i),
    measureReal_twoPointCanonicalRareEvent_inv_sq (S * m) i, dp_accept_rare_at_n hstep1]

private theorem dpBellmanValue_twoPoint_gt_inside_phase_aux {g : ℝ} {S m s i : ℕ}
    (hs : s < S) (hgs : 0 < g ^ s) (hsi : s * m ≤ i) (his : i + 1 < (s + 1) * m)
    {y : ℝ} (hy : y < ((S * m : ℕ) : ℝ)) :
    let μ := twoPointUniformMeasure (1 / ((S * m : ℕ) : ℝ) ^ 2)
    let X := twoPointDecayedReward (fun _ ↦ g) (fun _ ↦ m) S (S * m) y twoPointCanonicalRareEvent
    g ^ s * y < dpBellmanValue μ X (S * m) (i + 1) ∧
      max (g ^ s * y) (dpBellmanValue μ X (S * m) (i + 1)) =
        dpBellmanValue μ X (S * m) (i + 1) := by
  intro μ X
  have : IsProbabilityMeasure μ := isProbabilityMeasure_twoPointUniformMeasure_inv_sq (S * m)
  have hi1_mem : i + 1 ∈ phaseInterval (fun _ ↦ m) s := by
    rw [mem_phaseInterval, cumPhaseLen_const, cumPhaseLen_const]
    exact ⟨le_trans hsi (Nat.le_succ i), his⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h ↦ by simp [h] at his
  have hq_pos : 0 < 1 / ((S * m : ℕ) : ℝ) ^ 2 := by
    have : 0 < S * m := Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le s) hs) hm_pos; positivity
  have hX_eq : X (i + 1) = fun ω ↦
      g ^ s * twoPointBaseReward twoPointCanonicalRareEvent (S * m) y (i + 1) ω := by
    ext ω; dsimp only [X]
    rw [twoPointDecayedReward_of_mem_phaseInterval _ _ _ _ hi1_mem hs, cumDecay_const]
  have hInt : Integrable (X (i + 1)) μ := by
    rw [hX_eq]; exact integrable_comp_twoPointBaseReward μ (fun z ↦ g ^ s * z) (S * m) y
      (measurableSet_twoPointCanonicalRareEvent (i + 1))
  have hle := integral_le_dpBellmanValue_of_lt μ
    (lt_of_lt_of_le his (Nat.mul_le_mul_right m hs)) hInt
  rw [hX_eq, integral_comp_twoPointBaseReward μ (fun z ↦ g ^ s * z) (S * m) y
    (measurableSet_twoPointCanonicalRareEvent (i + 1)),
    measureReal_twoPointCanonicalRareEvent_inv_sq (S * m) (i + 1)] at hle
  exact dp_continue_common_of_pow_pos hgs hq_pos hy hle

/-- Step 2 on `twoPointUniformMeasure`: when $g > 0$ and $y < S m$, at every stage $i$ strictly
inside phase $s$ ($s m \le i$ and $i + 1 < (s + 1) m$), $V_{i+1} > g^s y$. -/
theorem dpBellmanValue_twoPoint_gt_inside_phase {g : ℝ} (hg : 0 < g) {S m s i : ℕ}
    (hs : s < S) (hsi : s * m ≤ i) (his : i + 1 < (s + 1) * m)
    {y : ℝ} (hy : y < ((S * m : ℕ) : ℝ)) :
    let μ := twoPointUniformMeasure (1 / ((S * m : ℕ) : ℝ) ^ 2)
    let X := decayedReward (fun _ ↦ g) (fun _ ↦ m) S
      (twoPointBaseReward twoPointCanonicalRareEvent (S * m) y)
    g ^ s * y < dpBellmanValue μ X (S * m) (i + 1) ∧
      max (g ^ s * y) (dpBellmanValue μ X (S * m) (i + 1)) =
        dpBellmanValue μ X (S * m) (i + 1) :=
  dpBellmanValue_twoPoint_gt_inside_phase_aux hs (pow_pos hg s) hsi his hy

private theorem dpBellmanValue_twoPoint_phase_sub {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    {S m s : ℕ} (hs : s < S) (hgs : 0 < g ^ s) {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y < ((S * m : ℕ) : ℝ)) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    let q := 1 / ((S * m : ℕ) : ℝ) ^ 2
    let μ := twoPointUniformMeasure q
    let X := twoPointDecayedReward (fun _ ↦ g) (fun _ ↦ m) S (S * m) y twoPointCanonicalRareEvent
    dpBellmanValue μ X (S * m) ((s + 1) * m - k) = (1 - (1 - q) ^ k) * (g ^ s * ((S * m : ℕ) : ℝ))
      + (1 - q) ^ k * max (g ^ s * y) (dpBellmanValue μ X (S * m) ((s + 1) * m)) := by
  intro q μ X; have hsm : (s + 1) * m = s * m + m := Nat.succ_mul s m
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk1 with hkeq | hkgt
    · have hk0 : k = 0 := by omega
      subst hk0
      have hstep := dpBellmanValue_twoPoint_step_in_phase hg0 hg1 hs
        (show s * m ≤ (s + 1) * m - 1 by rw [hsm]; omega)
        (show (s + 1) * m - 1 < (s + 1) * m by rw [hsm]; omega) hy0 (le_of_lt hy1)
      rw [show (s + 1) * m - 1 + 1 = (s + 1) * m by rw [hsm]; omega] at hstep
      rw [hstep, pow_one]; ring
    · have ihk := ih (by omega) (le_trans (Nat.le_succ k) hkm)
      have hsi : s * m ≤ (s + 1) * m - (k + 1) := by rw [hsm]; omega
      have his : (s + 1) * m - (k + 1) < (s + 1) * m := by rw [hsm]; omega
      have hinside : (s + 1) * m - (k + 1) + 1 < (s + 1) * m := by rw [hsm]; omega
      have hstep := dpBellmanValue_twoPoint_step_in_phase hg0 hg1 hs hsi his hy0 (le_of_lt hy1)
      have hcont := (dpBellmanValue_twoPoint_gt_inside_phase_aux hs hgs hsi hinside hy1).2
      rw [show (s + 1) * m - (k + 1) + 1 = (s + 1) * m - k by rw [hsm]; omega] at hstep hcont
      rw [hstep, hcont, ihk, pow_succ]; ring

/-- Phase-boundary backward-induction Bellman equation for $g \in (0, 1]$, $s < S$, and
$0 \le y < S m$. -/
theorem dpBellmanValue_twoPoint_phase_start {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1)
    {S m s : ℕ} (hs : s < S) (hm : 0 < m) {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y < ((S * m : ℕ) : ℝ)) :
    dpBellmanValue (twoPointUniformMeasure (1 / ((S * m : ℕ) : ℝ) ^ 2))
      (decayedReward (fun _ ↦ g) (fun _ ↦ m) S
        (twoPointBaseReward twoPointCanonicalRareEvent (S * m) y))
      (S * m) (s * m) =
      (1 - (1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) ^ m) * (g ^ s * ((S * m : ℕ) : ℝ)) +
        (1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) ^ m *
          max (g ^ s * y)
            (dpBellmanValue (twoPointUniformMeasure (1 / ((S * m : ℕ) : ℝ) ^ 2))
              (decayedReward (fun _ ↦ g) (fun _ ↦ m) S
                (twoPointBaseReward twoPointCanonicalRareEvent (S * m) y))
              (S * m) ((s + 1) * m)) := by
  have h := dpBellmanValue_twoPoint_phase_sub (le_of_lt hg0) hg1 hs (pow_pos hg0 s) hy0 hy1 hm
    le_rfl
  rwa [show (s + 1) * m - m = s * m by rw [Nat.succ_mul, Nat.add_sub_cancel]] at h

/-- Tail-phase cutoff reward from phase $s$ to phase $K$; equals `dpPhaseCutoffReward` at
$s = 0$. -/
noncomputable def dpTailPhaseCutoffReward (g : ℝ) (m n : ℕ) (y : ℝ) (s K : ℕ) : ℝ :=
  ((1 - 1 / (n : ℝ) ^ 2) ^ m) ^ (K - s) * g ^ (K - 1) * y +
    ∑ t ∈ Finset.Ico s K,
      ((1 - 1 / (n : ℝ) ^ 2) ^ m) ^ (t - s) * (1 - (1 - 1 / (n : ℝ) ^ 2) ^ m) * g ^ t * (n : ℝ)

theorem dpTailPhaseCutoffReward_def (g : ℝ) (m n : ℕ) (y : ℝ) (s K : ℕ) :
    dpTailPhaseCutoffReward g m n y s K =
      ((1 - 1 / (n : ℝ) ^ 2) ^ m) ^ (K - s) * g ^ (K - 1) * y +
        ∑ t ∈ Finset.Ico s K, ((1 - 1 / (n : ℝ) ^ 2) ^ m) ^ (t - s) *
          (1 - (1 - 1 / (n : ℝ) ^ 2) ^ m) * g ^ t * (n : ℝ) := by rfl

private theorem dpTailPhaseCutoffReward_zero (g : ℝ) (m n : ℕ) (y : ℝ) (K : ℕ) :
    dpTailPhaseCutoffReward g m n y 0 K = dpPhaseCutoffReward g m n y K := by
  simp [dpTailPhaseCutoffReward_def, dpPhaseCutoffReward_def, Nat.Ico_zero_eq_range]

private theorem dpTailPhaseCutoffReward_succ_self (g : ℝ) (m n : ℕ) (y : ℝ) (s : ℕ) :
    dpTailPhaseCutoffReward g m n y s (s + 1) =
      (1 - (1 - 1 / (n : ℝ) ^ 2) ^ m) * (g ^ s * (n : ℝ)) +
        (1 - 1 / (n : ℝ) ^ 2) ^ m * (g ^ s * y) := by
  rw [dpTailPhaseCutoffReward_def, Nat.Ico_succ_singleton]
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel, Finset.sum_singleton, pow_zero, pow_one,
    one_mul, Nat.sub_self]; ring

private theorem dpTailPhaseCutoffReward_eq_succ (g : ℝ) (m n : ℕ) (y : ℝ) {s K : ℕ}
    (hK : s + 1 < K) :
    dpTailPhaseCutoffReward g m n y s K =
      (1 - (1 - 1 / (n : ℝ) ^ 2) ^ m) * (g ^ s * (n : ℝ)) +
        (1 - 1 / (n : ℝ) ^ 2) ^ m * dpTailPhaseCutoffReward g m n y (s + 1) K := by
  let r := (1 - 1 / (n : ℝ) ^ 2) ^ m
  have hsum := Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_of_succ_lt hK)
    (fun t ↦ r ^ (t - s) * (1 - r) * g ^ t * (n : ℝ))
  have hshift : ∑ t ∈ Finset.Ico (s + 1) K, r ^ (t - s) * (1 - r) * g ^ t * (n : ℝ) =
      r * ∑ t ∈ Finset.Ico (s + 1) K, r ^ (t - (s + 1)) * (1 - r) * g ^ t * (n : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hts : s + 1 ≤ t := (Finset.mem_Ico.mp ht).1
    rw [show t - s = (t - (s + 1)) + 1 by omega, pow_succ']; ring
  rw [dpTailPhaseCutoffReward_def, dpTailPhaseCutoffReward_def]
  change r ^ (K - s) * g ^ (K - 1) * y +
      ∑ t ∈ Finset.Ico s K, r ^ (t - s) * (1 - r) * g ^ t * (n : ℝ) =
    (1 - r) * (g ^ s * (n : ℝ)) + r * (r ^ (K - (s + 1)) * g ^ (K - 1) * y +
      ∑ t ∈ Finset.Ico (s + 1) K, r ^ (t - (s + 1)) * (1 - r) * g ^ t * (n : ℝ))
  rw [hsum, hshift, show K - s = (K - (s + 1)) + 1 by omega, pow_succ']
  simp only [Nat.sub_self, pow_zero, one_mul]; ring

private theorem dpBellmanValue_twoPoint_tail_reduction {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1)
    {S m : ℕ} (hm : 0 < m) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < ((S * m : ℕ) : ℝ)) :
    ∀ d s, s + 1 + d = S →
      let μ := twoPointUniformMeasure (1 / ((S * m : ℕ) : ℝ) ^ 2)
      let X := twoPointDecayedReward (fun _ ↦ g) (fun _ ↦ m) S (S * m) y
        twoPointCanonicalRareEvent
      (∃ K, s + 1 ≤ K ∧ K ≤ S ∧
          dpBellmanValue μ X (S * m) (s * m) = dpTailPhaseCutoffReward g m (S * m) y s K) ∧
        (∀ K, s + 1 ≤ K → K ≤ S →
          dpTailPhaseCutoffReward g m (S * m) y s K ≤ dpBellmanValue μ X (S * m) (s * m)) := by
  intro d; induction d with
  | zero =>
    intro s hS μ X
    have hV_end : dpBellmanValue μ X (S * m) ((s + 1) * m) = 0 := by
      rw [show s + 1 = S by omega, dpBellmanValue_self]
    have hstart := dpBellmanValue_twoPoint_phase_start hg0 hg1 (show s < S by omega) hm hy0 hy1
    rw [← twoPointDecayedReward_def] at hstart
    rw [hV_end, max_eq_left (mul_nonneg (pow_nonneg (le_of_lt hg0) s) hy0),
      ← dpTailPhaseCutoffReward_succ_self g m (S * m) y s] at hstart
    exact ⟨⟨s + 1, le_rfl, by omega, hstart⟩,
      fun K hK1 hKS ↦ by rw [show K = s + 1 by omega]; exact le_of_eq hstart.symm⟩
  | succ d ih =>
    intro s hS μ X
    obtain ⟨⟨K, hK1, hKS, hVK⟩, hK_le⟩ := ih (s + 1) (by omega)
    have hstart := dpBellmanValue_twoPoint_phase_start hg0 hg1 (show s < S by omega) hm hy0 hy1
    rw [← twoPointDecayedReward_def] at hstart
    have hr0 := pow_nonneg (one_sub_inv_sq_nonneg (S * m)) m
    refine ⟨?_, ?_⟩
    · rcases le_total (dpBellmanValue μ X (S * m) ((s + 1) * m)) (g ^ s * y) with hle | hge
      · rw [max_eq_left hle, ← dpTailPhaseCutoffReward_succ_self g m (S * m) y s] at hstart
        exact ⟨s + 1, le_rfl, by omega, hstart⟩
      · rw [max_eq_right hge, hVK,
          ← dpTailPhaseCutoffReward_eq_succ g m (S * m) y (by omega)] at hstart
        exact ⟨K, by omega, hKS, hstart⟩
    · intro K' hK'1 hK'S
      rcases eq_or_lt_of_le hK'1 with hK'eq | hK'gt
      · rw [← hK'eq, dpTailPhaseCutoffReward_succ_self g m (S * m) y s, hstart]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) hr0)
      · rw [dpTailPhaseCutoffReward_eq_succ g m (S * m) y hK'gt, hstart]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (le_trans (hK_le K' hK'gt hK'S) (le_max_right _ _)) hr0)

private theorem dpBellmanValue_twoPoint_zero_eq {S m : ℕ} (hS : 0 < S) (hm : 0 < m)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < ((S * m : ℕ) : ℝ)) :
    let μ := twoPointUniformMeasure (1 / ((S * m : ℕ) : ℝ) ^ 2)
    let X := twoPointDecayedReward (fun _ ↦ (0 : ℝ)) (fun _ ↦ m) S (S * m) y
      twoPointCanonicalRareEvent
    dpBellmanValue μ X (S * m) 0 =
      max (dpPhaseCutoffReward 0 m (S * m) y 1) (dpPhaseCutoffReward 0 m (S * m) y S) := by
  intro μ X
  have : IsProbabilityMeasure μ := isProbabilityMeasure_twoPointUniformMeasure_inv_sq (S * m)
  have hVm_le : dpBellmanValue μ X (S * m) m ≤ 0 := by
    refine dpBellmanValue_le_const _ le_rfl fun j hj _ ↦ Eventually.of_forall fun ω ↦ ?_
    have h0_mem : 0 ∈ Finset.filter (fun t ↦ cumPhaseLen (fun _ ↦ m) (t + 1) ≤ j)
        (Finset.range S) := by
      simp only [Finset.mem_filter, Finset.mem_range, cumPhaseLen_const]; exact ⟨hS, by simpa⟩
    dsimp only [X]
    rw [twoPointDecayedReward_def, decayedReward_def, stageDecay_def, stagePhase_def,
      cumDecay_const, zero_pow (Nat.ne_of_gt (Finset.card_pos.mpr ⟨0, h0_mem⟩)), zero_mul]
  have hVm : dpBellmanValue μ X (S * m) m = 0 :=
    le_antisymm hVm_le (dpBellmanValue_nonneg _ _ _ m)
  have hphase0 := dpBellmanValue_twoPoint_phase_sub (g := 0) le_rfl zero_le_one hS
    (by simp : (0 : ℝ) < (0 : ℝ) ^ 0) hy0 hy1 hm le_rfl
  change dpBellmanValue μ X (S * m) ((0 + 1) * m - m) = _ at hphase0
  rw [show (0 + 1) * m - m = 0 by omega, show (0 + 1) * m = m by omega, hVm] at hphase0
  have hV0_eq1 : dpBellmanValue μ X (S * m) 0 = dpPhaseCutoffReward 0 m (S * m) y 1 := by
    rw [hphase0, max_eq_left (by simpa using hy0), dpPhaseCutoffReward_def]
    simp only [pow_zero, pow_one, Nat.sub_self, one_mul, Finset.range_one, Finset.sum_singleton]
    ring
  have hS_le_1 : dpPhaseCutoffReward 0 m (S * m) y S ≤ dpPhaseCutoffReward 0 m (S * m) y 1 := by
    rcases S with _ | _ | S'
    · omega
    · rfl
    · have hr0 := pow_nonneg (one_sub_inv_sq_nonneg ((S' + 2) * m)) m
      rw [dpPhaseCutoffReward_def, dpPhaseCutoffReward_def, Nat.succ_sub_one,
        zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul, zero_add, Finset.sum_range_succ']
      simp only [pow_zero, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul,
        Finset.sum_const_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_one,
        Nat.sub_self, one_mul]
      linarith [mul_nonneg hr0 hy0]
  rw [hV0_eq1, max_eq_left hS_le_1]

/-- Step 3 on `twoPointUniformMeasure`: for all $g \in [0, 1)$, $S \ge 1$, $m \ge 1$, and
$y \in [0, S m)$, $V_0 = \max(\mathrm{dpPhaseCutoffReward}\ g\ m\ (S m)\ y\ 1,
\mathrm{dpPhaseCutoffReward}\ g\ m\ (S m)\ y\ S)$. -/
theorem dpBellmanValue_twoPoint_zero_eq_max_endpoints {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    {S m : ℕ} (hS : 0 < S) (hm : 0 < m) {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y < ((S * m : ℕ) : ℝ)) :
    dpBellmanValue (twoPointUniformMeasure (1 / ((S * m : ℕ) : ℝ) ^ 2))
      (decayedReward (fun _ ↦ g) (fun _ ↦ m) S
        (twoPointBaseReward twoPointCanonicalRareEvent (S * m) y))
      (S * m) 0 =
      max (dpPhaseCutoffReward g m (S * m) y 1) (dpPhaseCutoffReward g m (S * m) y S) := by
  rw [← twoPointDecayedReward_def]
  rcases eq_or_lt_of_le hg0 with rfl | hg_pos
  · exact dpBellmanValue_twoPoint_zero_eq hS hm hy0 hy1
  · obtain ⟨⟨K, hK1, hKS, hVK⟩, hK_le⟩ :=
      dpBellmanValue_twoPoint_tail_reduction hg_pos (le_of_lt hg1) hm hy0 hy1 (S - 1) 0 (by omega)
    rw [Nat.zero_mul, dpTailPhaseCutoffReward_zero] at hVK
    simp_rw [Nat.zero_mul, dpTailPhaseCutoffReward_zero] at hK_le
    refine le_antisymm ?_ (max_le (hK_le 1 le_rfl hS) (hK_le S hS le_rfl))
    rw [hVK]; exact dpPhaseCutoffReward_le_max_endpoints hg0 m (Nat.mul_pos hS hm) y hK1 hKS

/-! ### Theorem 5: Probability-space DP optimality, worst-case asymptotics, and $1/2$ barrier -/

/-- Strong measurability of each stage observation of the canonical decayed two-point process. -/
theorem stronglyMeasurable_dpTwoPointReward (g : ℝ) (S m : ℕ) (y : ℝ) (i : ℕ) :
    StronglyMeasurable (decayedReward (fun _ ↦ g) (fun _ ↦ m) S
      (twoPointBaseReward twoPointCanonicalRareEvent (S * m) y) i) :=
  (measurable_decayedReward_twoPointBaseReward (fun _ ↦ g) (fun _ ↦ m) S (S * m) y
    (measurableSet_twoPointCanonicalRareEvent i)).stronglyMeasurable

private theorem integrable_dpTwoPointReward (g : ℝ) (S m : ℕ) (y : ℝ) (i : ℕ) :
    Integrable (decayedReward (fun _ ↦ g) (fun _ ↦ m) S
      (twoPointBaseReward twoPointCanonicalRareEvent (S * m) y) i)
      (twoPointUniformMeasure (1 / ((S * m : ℕ) : ℝ) ^ 2)) := by
  have : IsProbabilityMeasure (twoPointUniformMeasure (1 / ((S * m : ℕ) : ℝ) ^ 2)) :=
    isProbabilityMeasure_twoPointUniformMeasure_inv_sq (S * m)
  exact integrable_comp_twoPointBaseReward _
    (fun z ↦ stageDecay (fun _ ↦ g) (fun _ ↦ m) S i * z) (S * m) y
    (measurableSet_twoPointCanonicalRareEvent i)

/-- Exact finite-horizon expected stopped reward of $\tau_{\mathrm{DP}}$ on the canonical
two-point instance. -/
theorem expectedStoppedReward_dpStoppingTime_twoPoint_eq {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    {S m : ℕ} (hS : 0 < S) (hm : 0 < m) {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y < ((S * m : ℕ) : ℝ)) :
    let n := S * m
    let μ := twoPointUniformMeasure (1 / (n : ℝ) ^ 2)
    let X := decayedReward (fun _ ↦ g) (fun _ ↦ m) S
      (twoPointBaseReward twoPointCanonicalRareEvent n y)
    expectedStoppedReward μ X n (dpStoppingTime μ X n) =
      max (dpPhaseCutoffReward g m n y 1) (dpPhaseCutoffReward g m n y S) := by
  intro n μ X
  have : IsProbabilityMeasure μ := isProbabilityMeasure_twoPointUniformMeasure_inv_sq n
  have hIndep := iIndepFun_decayedReward_twoPointBaseReward
    (iIndepSet_twoPointCanonicalRareEvent (by positivity) (inv_sq_le_one n))
    (fun _ ↦ g) (fun _ ↦ m) S n y
  rw [expectedStoppedReward_dpStoppingTime_eq_dpBellmanValue μ X n
    (stronglyMeasurable_dpTwoPointReward g S m y) hIndep
    (fun i _ ↦ integrable_dpTwoPointReward g S m y i)]
  exact dpBellmanValue_twoPoint_zero_eq_max_endpoints hg0 hg1 hS hm hy0 hy1

/-- Exact finite-horizon competitive ratio of $\tau_{\mathrm{DP}}$ on the canonical two-point
instance. -/
theorem competitiveRatio_dpStoppingTime_twoPoint_eq {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    {S m : ℕ} (hS : 0 < S) (hm : 0 < m) {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y < ((S * m : ℕ) : ℝ)) :
    let n := S * m
    let μ := twoPointUniformMeasure (1 / (n : ℝ) ^ 2)
    let X := decayedReward (fun _ ↦ g) (fun _ ↦ m) S
      (twoPointBaseReward twoPointCanonicalRareEvent n y)
    competitiveRatio μ X n (dpStoppingTime μ X n) =
      max (dpPhaseCutoffReward g m n y 1) (dpPhaseCutoffReward g m n y S) /
        twoPointProphetMax (fun _ ↦ g) (fun _ ↦ m) S n y := by
  intro n μ X
  have hnum := expectedStoppedReward_dpStoppingTime_twoPoint_eq hg0 hg1 hS hm hy0 hy1
  have hden := expectedProphetMax_twoPointDecayedReward_canonical (γ := fun _ ↦ g)
    (n_s := fun _ ↦ m) (n := n) hS hm (fun _ ↦ hg0) (fun _ ↦ le_of_lt hg1) hy0 (le_of_lt hy1)
  rw [cumPhaseLen_const, twoPointDecayedReward_def] at hden
  rw [competitiveRatio_def, hnum, hden]

/-- Asymptotic competitive ratio $\lim_{m \to \infty} \mathrm{CR}_{S m}(\tau_{\mathrm{DP}}) =
\max(A(y), B(y))$ on the canonical two-point process for any fixed $y \ge 0$ and $g \in [0, 1)$. -/
theorem tendsto_competitiveRatio_dpStoppingTime_twoPoint {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    {S : ℕ} (hS : 0 < S) {y : ℝ} (hy0 : 0 ≤ y) :
    Tendsto
      (fun m : ℕ ↦
        let n := S * m
        let μ := twoPointUniformMeasure (1 / (n : ℝ) ^ 2)
        let X := decayedReward (fun _ ↦ g) (fun _ ↦ m) S
          (twoPointBaseReward twoPointCanonicalRareEvent n y)
        competitiveRatio μ X n (dpStoppingTime μ X n))
      atTop (𝓝 (max (dpAsymptoticCR1 g S y) (dpAsymptoticCRS g S y))) := by
  have hnum :=
    (tendsto_dpPhaseCutoffReward_one g hS y).max (tendsto_dpPhaseCutoffReward_self g hS y)
  have hden := tendsto_twoPointProphetMax_canonical hg0 hS tendsto_natCast_atTop_atTop hy0
  have hden_pos : 0 < y + canonicalDecayAvg g S :=
    add_pos_of_nonneg_of_pos hy0 (canonicalDecayAvg_pos hg0 hS)
  have hquot := hnum.div hden (ne_of_gt hden_pos)
  have hmax_div : max (y + (S : ℝ)⁻¹) (g ^ (S - 1) * y + canonicalDecayAvg g S) /
      (y + canonicalDecayAvg g S) = max (dpAsymptoticCR1 g S y) (dpAsymptoticCRS g S y) := by
    rw [dpAsymptoticCR1_def, dpAsymptoticCRS_def, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    exact max_mul_of_nonneg _ _ (inv_nonneg.mpr (le_of_lt hden_pos))
  rw [hmax_div] at hquot
  have hSm_atTop : Tendsto (fun m : ℕ ↦ ((S * m : ℕ) : ℝ)) atTop atTop :=
    (Tendsto.const_mul_atTop (Nat.cast_pos.mpr hS) tendsto_natCast_atTop_atTop).congr fun m ↦ by
      push_cast; rfl
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hSm_atTop.eventually_gt_atTop y] with m hm hyn
  exact (competitiveRatio_dpStoppingTime_twoPoint_eq hg0 hg1 hS hm hy0 hyn).symm

/-- Theorem 5, Part A: at $y^\star = \mathrm{dpWorstCaseY}\ g\ S$, the
competitive ratio of $\tau_{\mathrm{DP}}$ converges to `dpAsymptoticBound g S`. -/
theorem tendsto_competitiveRatio_dpStoppingTime_dpWorstCaseY {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    {S : ℕ} (hS : 0 < S) :
    Tendsto
      (fun m : ℕ ↦
        let n := S * m
        let μ := twoPointUniformMeasure (1 / (n : ℝ) ^ 2)
        let X := decayedReward (fun _ ↦ g) (fun _ ↦ m) S
          (twoPointBaseReward twoPointCanonicalRareEvent n (dpWorstCaseY g S))
        competitiveRatio μ X n (dpStoppingTime μ X n))
      atTop (𝓝 (dpAsymptoticBound g S)) := by
  simpa only [max_dpAsymptoticCR_dpWorstCaseY hg1 hS] using
    tendsto_competitiveRatio_dpStoppingTime_twoPoint hg0 hg1 hS (dpWorstCaseY_nonneg hg0 hg1 S)

/-- Finite-horizon optimality of $\tau_{\mathrm{DP}}$ on the canonical two-point process against
any natural-filtration stopping rule $\tau$. -/
theorem competitiveRatio_le_dpStoppingTime_twoPoint (g : ℝ) (S m : ℕ) {y : ℝ}
    (τ : (ℕ → Bool × ℝ) → ℕ)
    (hτ : IsStoppingTime
      (Filtration.natural
        (decayedReward (fun _ ↦ g) (fun _ ↦ m) S
          (twoPointBaseReward twoPointCanonicalRareEvent (S * m) y))
        (stronglyMeasurable_dpTwoPointReward g S m y))
      (fun ω ↦ (τ ω : ℕ∞))) :
    let n := S * m
    let μ := twoPointUniformMeasure (1 / (n : ℝ) ^ 2)
    let X := decayedReward (fun _ ↦ g) (fun _ ↦ m) S
      (twoPointBaseReward twoPointCanonicalRareEvent n y)
    competitiveRatio μ X n τ ≤ competitiveRatio μ X n (dpStoppingTime μ X n) := by
  intro n μ X
  have : IsProbabilityMeasure μ := isProbabilityMeasure_twoPointUniformMeasure_inv_sq n
  have hIndep := iIndepFun_decayedReward_twoPointBaseReward
    (iIndepSet_twoPointCanonicalRareEvent (by positivity) (inv_sq_le_one n))
    (fun _ ↦ g) (fun _ ↦ m) S n y
  exact competitiveRatio_le_dpStoppingTime μ X n τ
    (stronglyMeasurable_dpTwoPointReward g S m y) hIndep
    (fun i _ ↦ integrable_dpTwoPointReward g S m y i) hτ

/-- Theorem 5, Part B: for any $S \ge 1$, $g \in [0, 1)$, and any
sequence of stopping times $\tau_m$ adapted to the natural filtration at
$y^\star = \mathrm{dpWorstCaseY}\ g\ S$,
$\limsup_{m \to \infty} \mathrm{CR}_{S m}(\tau_m) \le \frac{1}{1 + g - g^S}$. -/
theorem limsup_competitiveRatio_le_dpAsymptoticBound {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    {S : ℕ} (hS : 0 < S) (τ : ℕ → (ℕ → Bool × ℝ) → ℕ)
    (hτ : ∀ m, IsStoppingTime
      (Filtration.natural
        (decayedReward (fun _ ↦ g) (fun _ ↦ m) S
          (twoPointBaseReward twoPointCanonicalRareEvent (S * m) (dpWorstCaseY g S)))
        (stronglyMeasurable_dpTwoPointReward g S m (dpWorstCaseY g S)))
      (fun ω ↦ (τ m ω : ℕ∞))) :
    Filter.limsup
      (fun m : ℕ ↦
        let n := S * m
        let μ := twoPointUniformMeasure (1 / (n : ℝ) ^ 2)
        let X := decayedReward (fun _ ↦ g) (fun _ ↦ m) S
          (twoPointBaseReward twoPointCanonicalRareEvent n (dpWorstCaseY g S))
        competitiveRatio μ X n (τ m))
      atTop ≤ dpAsymptoticBound g S := by
  have hu_nonneg (m : ℕ) : 0 ≤ competitiveRatio (twoPointUniformMeasure (1 / ((S * m : ℕ) : ℝ) ^ 2))
      (decayedReward (fun _ ↦ g) (fun _ ↦ m) S
        (twoPointBaseReward twoPointCanonicalRareEvent (S * m) (dpWorstCaseY g S)))
      (S * m) (τ m) := by
    simpa only [cumPhaseLen_const, twoPointDecayedReward_def] using
      competitiveRatio_twoPointDecayedReward_nonneg _ (fun _ ↦ hg0) (fun _ ↦ m) S (S * m)
        (dpWorstCaseY_nonneg hg0 hg1 S) twoPointCanonicalRareEvent (τ m)
  have hu_le := Eventually.of_forall (f := atTop) fun m ↦
    competitiveRatio_le_dpStoppingTime_twoPoint g S m (τ m) (hτ m)
  have htend := tendsto_competitiveRatio_dpStoppingTime_dpWorstCaseY hg0 hg1 hS
  have hu_cobdd := (isBoundedUnder_of_eventually_ge
    (Eventually.of_forall (f := atTop) hu_nonneg)).isCoboundedUnder_le
  rw [← htend.limsup_eq]
  exact Filter.limsup_le_limsup hu_le hu_cobdd htend.isBoundedUnder_le

/-- Theorem 5, Part C: along any joint regime $g_k \to 1$ and $S_k$
such that $g_k^{S_k} \to 0$, `dpAsymptoticBound (g_k k) (S_k k)` converges to $1 / 2$. -/
theorem tendsto_dpAsymptoticBound_half {g_k : ℕ → ℝ} {S_k : ℕ → ℕ}
    (hg : Tendsto g_k atTop (𝓝 1))
    (hpow : Tendsto (fun k ↦ (g_k k) ^ (S_k k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ dpAsymptoticBound (g_k k) (S_k k)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hdenom : Tendsto (fun k ↦ 1 + g_k k - (g_k k) ^ (S_k k)) atTop (𝓝 2) := by
    simpa [show (1 : ℝ) + 1 - 0 = 2 by norm_num] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add hg).sub hpow
  simpa [dpAsymptoticBound_def, one_div] using hdenom.inv₀ (by norm_num : (2 : ℝ) ≠ 0)

/-- Theorem 5 (`DP.tex`), joint-limit form: for any sequences
$g_k \in [0, 1)$ and $S_k \ge 1$ with $g_k \to 1$ and $g_k^{S_k} \to 0$, on the canonical
two-point decayed reward processes at $y_k = \mathrm{dpWorstCaseY}\ g_k\ S_k$, for each $k$ the
optimal dynamic-programming policy $\tau_{\mathrm{DP}}$ achieves limiting competitive ratio
$\mathrm{dpAsymptoticBound}\ g_k\ S_k = (1 + g_k - g_k^{S_k})^{-1}$ while every sequence of
natural-filtration stopping rules $(\tau_m)$ satisfies
$\limsup_{m \to \infty} \mathrm{CR}_{S_k m}(\tau_m) \le \mathrm{dpAsymptoticBound}\ g_k\ S_k$,
and $\lim_{k \to \infty} \mathrm{dpAsymptoticBound}\ g_k\ S_k = 1 / 2$. -/
theorem thm_dp_worst {g_k : ℕ → ℝ} {S_k : ℕ → ℕ}
    (hg0 : ∀ k, 0 ≤ g_k k) (hg1 : ∀ k, g_k k < 1) (hS : ∀ k, 0 < S_k k)
    (hg : Tendsto g_k atTop (𝓝 1))
    (hpow : Tendsto (fun k ↦ (g_k k) ^ (S_k k)) atTop (𝓝 0)) :
    (∀ k,
      let y_k := dpWorstCaseY (g_k k) (S_k k)
      Tendsto
        (fun m : ℕ ↦
          let n := S_k k * m
          let μ := twoPointUniformMeasure (1 / (n : ℝ) ^ 2)
          let X := decayedReward (fun _ ↦ g_k k) (fun _ ↦ m) (S_k k)
            (twoPointBaseReward twoPointCanonicalRareEvent n y_k)
          competitiveRatio μ X n (dpStoppingTime μ X n))
        atTop (𝓝 (dpAsymptoticBound (g_k k) (S_k k))) ∧
      ∀ (τ : ℕ → (ℕ → Bool × ℝ) → ℕ),
        (∀ m, IsStoppingTime
          (Filtration.natural
            (decayedReward (fun _ ↦ g_k k) (fun _ ↦ m) (S_k k)
              (twoPointBaseReward twoPointCanonicalRareEvent (S_k k * m) y_k))
            (stronglyMeasurable_dpTwoPointReward (g_k k) (S_k k) m y_k))
          (fun ω ↦ (τ m ω : ℕ∞))) →
        Filter.limsup
          (fun m : ℕ ↦
            let n := S_k k * m
            let μ := twoPointUniformMeasure (1 / (n : ℝ) ^ 2)
            let X := decayedReward (fun _ ↦ g_k k) (fun _ ↦ m) (S_k k)
              (twoPointBaseReward twoPointCanonicalRareEvent n y_k)
            competitiveRatio μ X n (τ m))
          atTop ≤ dpAsymptoticBound (g_k k) (S_k k)) ∧
    Tendsto (fun k ↦ dpAsymptoticBound (g_k k) (S_k k)) atTop (𝓝 (1 / 2 : ℝ)) :=
  ⟨fun k ↦ ⟨tendsto_competitiveRatio_dpStoppingTime_dpWorstCaseY (hg0 k) (hg1 k) (hS k),
    fun τ hτ ↦ limsup_competitiveRatio_le_dpAsymptoticBound (hg0 k) (hg1 k) (hS k) τ hτ⟩,
   tendsto_dpAsymptoticBound_half hg hpow⟩

end Papers.arxiv_2606_30118

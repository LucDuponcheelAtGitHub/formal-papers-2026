module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Andrea Pinamonti, Dung The
   Tran, Boqing Xue, "Sharp refined-direction Kakeya estimates in finite Heisenberg groups",
   arXiv:2608.14059v1, https://arxiv.org/abs/2608.14059v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14059.PhaseGeometry

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_14059.LevelSetEstimates
import Papers.arxiv_2608_14059.LowerBounds

/-!
# Critical Diagonal Estimate, Critical Input Line, and Six Vertex Exponents

This module establishes the logarithmic $\ell^{2n} \to \ell^{2n}$ diagonal estimate and exact
diagonal critical exponent for the refined-direction Kakeya maximal operator on the finite
Heisenberg group $\mathbb{H}_n(\mathbb{F}_q)$ ($n \ge 2$), proves pure-power estimates along the
punctured critical input line $u = 2n$, $v \neq 2n$, and determines the critical exponent at the
six canonical vertices of the reciprocal square $[0, 1]^2$ under standard Lean axioms.

## Main declarations

- `rearrangement_refinedMaximalOp_pow_le`, `rearrangement_refinedMaximalOp_le`: nonincreasing
  rearrangement bounds $a_j^{2n} \lesssim_n q^{2n-1} j^{-1} \|F\|_{\ell^{2n}}^{2n}$ and
  $a_j \lesssim_n q^{(2n-1)/(2n)} j^{-1/(2n)} \|F\|_{\ell^{2n}}$ from the level-set estimate.
- `diagonal_estimate`, `criticalExponent_diag`, `tildeCriticalExponent_vertP`: diagonal maximal
  estimate $\|\mathcal{M}^{\mathrm{rd}} F\|_{\ell^{2n}} \lesssim_n q^{(2n-1)/(2n)}
  (1 + \log q)^{1/(2n)} \|F\|_{\ell^{2n}}$ and critical exponent evaluation
  $A_n^{\mathrm{rd}}(2n, 2n) = \widetilde{A}_n^{\mathrm{rd}}(\frac{1}{2n}, \frac{1}{2n}) =
  \frac{2n - 1}{2n}$.
- `critical_input_line_lt`, `critical_input_line_gt`, `critical_input_line_phase`,
  `refinedMaximalOp_critical_input_of_ne`, `selectorOp_critical_input_of_ne`: pure-power maximal
  and selector bounds on the critical input line $u = 2n$, $v \neq 2n$ matching
  $q^{\Phi_n(1/(2n), 1/v)}$.
- `selectorOp_vertO`, `selectorOp_vertA`, `selectorOp_vertC`, `selectorOp_vertB`,
  `selectorOp_vertR`, `selectorOp_five_vertices`, `refinedMaximalOp_five_vertices`,
  `admissibleExponents_five_vertices`, `tildeCriticalExponent_five_vertices`,
  `tildeCriticalExponent_six_values`: pure-power attainment at $O, A, C, B, R$ and critical
  exponent values at all six vertices $O, A, C, B, P, R$.

## Source correspondence

- Section 8 (`sec:diagonal`, `eq:diagonal-point`, `thm:diagonal-estimate`, `eq:diagonal-estimate`,
  `eq:diagonal-value`): `rearrangement_refinedMaximalOp_pow_le`, `diagonal_estimate`,
  `criticalExponent_diag`, `tildeCriticalExponent_vertP`.
- Section 8 (`prop:critical-input-line`, `eq:critical-input-line`,
  `eq:critical-input-rearrangement`): `rearrangement_refinedMaximalOp_le`,
  `critical_input_line_lt`, `critical_input_line_gt`, `critical_input_line_phase`,
  `refinedMaximalOp_critical_input_of_ne`, `selectorOp_critical_input_of_ne`.
- Section 9 (`sec:mixed-norm-estimates`, `lem:six-values`, `eq:six-values`,
  `eq:value-infty-infty`–`eq:value-one-one`): `selectorOp_vertO`–`selectorOp_vertR`,
  `selectorOp_five_vertices`, `refinedMaximalOp_five_vertices`,
  `admissibleExponents_five_vertices`, `tildeCriticalExponent_six_values`.
-/

public section

namespace Papers.arxiv_2608_14059

open scoped ENNReal

/-! ### Internal reciprocal, logarithmic, finite-sum, and $\ell^p$ helpers -/

private theorem two_mul_nat_ne_top (n : ℕ) : (2 * n : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top n)

private theorem inv_two_mul_toReal (n : ℕ) :
    (((2 * n : ℝ≥0∞))⁻¹).toReal = 1 / (2 * (n : ℝ)) := by simp [one_div]

private theorem ofReal_one_div_two_mul_inv {n : ℕ} (hn : 1 ≤ n) :
    (ENNReal.ofReal (1 / (2 * (n : ℝ))))⁻¹ = (2 * n : ℝ≥0∞) := by
  have hu : 1 ≤ (2 * n : ℝ≥0∞) := by exact_mod_cast (by lia : 1 ≤ 2 * n)
  rw [← inv_two_mul_toReal n, ofReal_inv_toReal_inv hu]

private theorem rpow_inv_2n_pow {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / (2 * (n : ℝ)))) ^ (2 * n) = x := by
  have hr : (2 * (n : ℝ)) ≠ 0 := by positivity
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  rw [← Real.rpow_natCast, hcast, ← Real.rpow_mul hx, one_div_mul_cancel hr, Real.rpow_one]

private theorem rpow_diag_pow_2n {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 0 ≤ q) :
    (q ^ ((2 * (n : ℝ) - 1) / (2 * (n : ℝ)))) ^ (2 * n) = q ^ (2 * n - 1) := by
  have hr : (2 * (n : ℝ)) ≠ 0 := by positivity
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  have hr1 : 2 * (n : ℝ) - 1 = ((2 * n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by lia : 1 ≤ 2 * n)]; push_cast; ring
  rw [← Real.rpow_natCast, hcast, ← Real.rpow_mul hq, div_mul_cancel₀ _ hr, hr1,
    Real.rpow_natCast]

private theorem sum_fin_add_one_eq_sum_Icc {M : ℕ} (f : ℕ → ℝ) :
    ∑ j : Fin M, f ((j : ℕ) + 1) = ∑ k ∈ Finset.Icc 1 M, f k := by
  refine Finset.sum_bij (fun (j : Fin M) _ ↦ (j : ℕ) + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by lia, Nat.succ_le_of_lt j.isLt⟩)
    (fun _ _ _ _ hEq ↦ Fin.ext (Nat.add_right_cancel hEq))
    (fun k hk ↦ by
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkM⟩
      exact ⟨⟨k - 1, by lia⟩, Finset.mem_univ _, by dsimp; lia⟩)
    (fun _ _ ↦ rfl)

private theorem one_le_card_refinedDirection {n : ℕ} (hn : 1 ≤ n) {𝔽 : Type*} [Field 𝔽]
    [Fintype 𝔽] : 1 ≤ Fintype.card (RefinedDirection n 𝔽) :=
  (one_le_pow₀ Fintype.card_pos).trans (pow_le_card_refinedDirection hn)

private theorem one_add_log_card_refinedDirection_le {n : ℕ} (hn : 1 ≤ n) {𝔽 : Type*}
    [Field 𝔽] [Fintype 𝔽] :
    1 + Real.log (Fintype.card (RefinedDirection n 𝔽) : ℝ) ≤
      (1 + Real.log 2 + 2 * (n : ℝ)) * (1 + Real.log (Fintype.card 𝔽 : ℝ)) := by
  set M : ℕ := Fintype.card (RefinedDirection n 𝔽)
  set q : ℕ := Fintype.card 𝔽
  have hM_pos : 0 < (M : ℝ) := by exact_mod_cast one_le_card_refinedDirection (𝔽 := 𝔽) hn
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast Fintype.card_pos
  have hq_pos : 0 < (q : ℝ) := by positivity
  have hM_le : (M : ℝ) ≤ 2 * (q : ℝ) ^ (2 * n) := by
    exact_mod_cast (card_refinedDirection_lt_two_mul (𝔽 := 𝔽) hn).le
  have hlog_M : Real.log (M : ℝ) ≤ Real.log 2 + 2 * (n : ℝ) * Real.log (q : ℝ) := by
    calc
      Real.log (M : ℝ) ≤ Real.log (2 * (q : ℝ) ^ (2 * n)) := Real.log_le_log hM_pos hM_le
      _ = Real.log 2 + Real.log ((q : ℝ) ^ (2 * n)) :=
          Real.log_mul two_ne_zero (pow_ne_zero _ hq_pos.ne')
      _ = Real.log 2 + 2 * (n : ℝ) * Real.log (q : ℝ) := by
          rw [Real.log_pow]; push_cast; ring
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem exists_one_add_log_rpow_le {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℝ}, 1 ≤ q → (1 + Real.log q) ^ (1 / r) ≤ K * q ^ ε := by
  set δ : ℝ := ε * r
  have hδ : 0 < δ := mul_pos hε hr
  refine ⟨(1 + 1 / δ) ^ (1 / r), by positivity, fun {q} hq1 ↦ ?_⟩
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1
  have hqδ_pos : 0 < q ^ δ := Real.rpow_pos_of_pos hq_pos δ
  have h1_le_qδ : 1 ≤ q ^ δ := Real.one_le_rpow hq1 hδ.le
  have hlog_le : Real.log q ≤ (1 / δ) * q ^ δ := by
    have hsub := Real.log_le_sub_one_of_pos hqδ_pos
    rw [Real.log_rpow hq_pos δ] at hsub
    calc
      Real.log q = (1 / δ) * (δ * Real.log q) := by field_simp [hδ.ne']
      _ ≤ (1 / δ) * q ^ δ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hlog_nn : 0 ≤ 1 + Real.log q := by linarith [Real.log_nonneg hq1]
  calc
    (1 + Real.log q) ^ (1 / r)
      ≤ ((1 + 1 / δ) * q ^ δ) ^ (1 / r) :=
        Real.rpow_le_rpow hlog_nn (by linarith) (by positivity)
    _ = (1 + 1 / δ) ^ (1 / r) * (q ^ δ) ^ (1 / r) :=
        Real.mul_rpow (by positivity) hqδ_pos.le
    _ = (1 + 1 / δ) ^ (1 / r) * q ^ ε := by
        rw [← Real.rpow_mul hq_pos.le]; congr 2; dsimp [δ]; field_simp [hr.ne']

private theorem norm_toLp_rpow_eq_sum_of_nonneg {α : Type*} [Fintype α] {v : ℝ≥0∞}
    (hv1 : 1 ≤ v) (hvtop : v ≠ ⊤) {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ‖WithLp.toLp v g‖ ^ v.toReal = ∑ x : α, g x ^ v.toReal := by
  have hp_pos : 0 < v.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hv1).ne' hvtop
  rw [PiLp.norm_eq_sum hp_pos,
    ← Real.rpow_mul (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [WithLp.ofLp_toLp, Real.norm_of_nonneg (hg x)]

private theorem norm_toLp_pow_2n_of_nonneg {n : ℕ} (hn : 1 ≤ n) {α : Type*} [Fintype α]
    {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ‖WithLp.toLp (2 * n : ℝ≥0∞) g‖ ^ (2 * n) = ∑ x : α, g x ^ (2 * n) := by
  have hv1 : 1 ≤ (2 * n : ℝ≥0∞) := by exact_mod_cast (by lia : 1 ≤ 2 * n)
  have htoReal : (2 * n : ℝ≥0∞).toReal = ((2 * n : ℕ) : ℝ) := by simp
  have h := norm_toLp_rpow_eq_sum_of_nonneg hv1 (two_mul_nat_ne_top n) hg
  rw [htoReal, Real.rpow_natCast] at h
  exact h.trans (Finset.sum_congr rfl fun x _ ↦ Real.rpow_natCast (g x) (2 * n))

private theorem norm_toLp_congr_norm {α E₁ E₂ : Type*} [Fintype α]
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f₁ : α → E₁} {f₂ : α → E₂} (h : ∀ x, ‖f₁ x‖ = ‖f₂ x‖) :
    ‖WithLp.toLp p f₁‖ = ‖WithLp.toLp p f₂‖ := by
  rcases eq_or_ne p ⊤ with rfl | hptop
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    exact congrArg sSup (Set.ext fun y ↦ by simp [h])
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hptop
    rw [PiLp.norm_eq_sum hpos, PiLp.norm_eq_sum hpos]
    exact congrArg (· ^ (1 / p.toReal))
      (Finset.sum_congr rfl fun x _ ↦ by rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, h x])

private theorem norm_toLp_selectorOp_le_refinedMaximalOp {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    [Fintype 𝔽] {v : ℝ≥0∞} (hv : 1 ≤ v) (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ) :
    ‖WithLp.toLp v (selectorOp 𝒮 f)‖ ≤ ‖WithLp.toLp v (refinedMaximalOp f)‖ := by
  rcases eq_or_ne v ⊤ with rfl | hvtop
  · rw [PiLp.norm_toLp, PiLp.norm_toLp]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun ϑ ↦ ?_
    exact (norm_selectorOp_le_refinedMaximalOp 𝒮 f ϑ).trans <|
      (Real.norm_of_nonneg (refinedMaximalOp_nonneg f ϑ)).symm.trans_le
        (norm_le_pi_norm (refinedMaximalOp f) ϑ)
  · have hp : 0 < v.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hv).ne' hvtop
    rw [PiLp.norm_eq_sum hp, PiLp.norm_eq_sum hp]
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_le_sum fun ϑ _ ↦ ?_) (by positivity)
    rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, Real.norm_of_nonneg (refinedMaximalOp_nonneg f ϑ)]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_selectorOp_le_refinedMaximalOp 𝒮 f ϑ) hp.le

private theorem norm_toLp_refinedMaximalOp_le_of_selectorOp {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    [Fintype 𝔽] {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) {M : ℝ}
    (hSel : ∀ (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ),
      ‖WithLp.toLp v (selectorOp 𝒮 f)‖ ≤ M * ‖WithLp.toLp u f‖)
    (F : HeisenbergN n 𝔽 → ℂ) :
    ‖WithLp.toLp v (refinedMaximalOp F)‖ ≤ M * ‖WithLp.toLp u F‖ := by
  obtain ⟨𝒮, h𝒮⟩ := exists_maximizing_selector F
  let g : HeisenbergN n 𝔽 → ℂ := fun p ↦ (‖F p‖ : ℂ)
  have hout : ‖WithLp.toLp v (refinedMaximalOp F)‖ = ‖WithLp.toLp v (selectorOp 𝒮 g)‖ :=
    norm_toLp_congr_norm hv fun ϑ ↦ by
      rw [Real.norm_of_nonneg (refinedMaximalOp_nonneg F ϑ), (h𝒮 ϑ).symm]
  have hin : ‖WithLp.toLp u g‖ = ‖WithLp.toLp u F‖ :=
    norm_toLp_congr_norm hu fun p ↦ by simp [g]
  rw [hout, ← hin]
  exact hSel 𝒮 g

/-! ### Nonincreasing rearrangement bounds at the critical input exponent -/

/-- Nonincreasing rearrangement $2n$-th power bound for $\mathcal{M}^{\mathrm{rd}} F$ from the
level-set estimate: for $n \ge 2$, the $(j+1)$-st largest value $a_j$ satisfies
$a_j^{2n} \le C_n |\mathbb{F}|^{2n-1} (j+1)^{-1} \|F\|_{\ell^{2n}}^{2n}$. -/
theorem rearrangement_refinedMaximalOp_pow_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ C_n : ℝ, 0 < C_n ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (F : HeisenbergN n 𝔽 → ℂ)
        (j : Fin (Fintype.card (RefinedDirection n 𝔽))),
        refinedMaximalOp F (nonincreasingEnum (refinedMaximalOp F) j) ^ (2 * n) ≤
          C_n * (Fintype.card 𝔽 : ℝ) ^ (2 * n - 1) / ((j : ℝ) + 1) *
            ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ (2 * n) := by
  obtain ⟨C_n, hC_pos, hFunc⟩ := function_level_set_estimate hn
  refine ⟨C_n, hC_pos, fun {𝔽} _ _ F j ↦ ?_⟩
  let : Fact (1 ≤ (2 * n : ℝ≥0∞)) := ⟨by exact_mod_cast (by lia : 1 ≤ 2 * n)⟩
  set a : ℝ := refinedMaximalOp F (nonincreasingEnum (refinedMaximalOp F) j)
  have ha_nn : 0 ≤ a := refinedMaximalOp_nonneg F _
  have hj_pos : 0 < (j : ℝ) + 1 := by positivity
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · rw [← ha0, zero_pow (by lia : 2 * n ≠ 0)]; positivity
  · have hrank : (j : ℝ) + 1 ≤
        ((Finset.univ.filter fun ϑ : RefinedDirection n 𝔽 ↦
          a ≤ refinedMaximalOp F ϑ).card : ℝ) := by
      exact_mod_cast index_add_one_le_card_filter (refinedMaximalOp F) j
    have hlev := hrank.trans (hFunc F ha_pos)
    have hrpow_inv : a ^ (-(2 * (n : ℝ))) = (a ^ (2 * n))⁻¹ := by
      have hcast : 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
      rw [Real.rpow_neg ha_pos.le, hcast, Real.rpow_natCast]
    rw [hrpow_inv] at hlev
    have ha_pow_pos : 0 < a ^ (2 * n) := pow_pos ha_pos (2 * n)
    have hmul := mul_le_mul_of_nonneg_right hlev ha_pow_pos.le
    have hcancel :
        C_n * (Fintype.card 𝔽 : ℝ) ^ (2 * n - 1) * (a ^ (2 * n))⁻¹ *
            ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ (2 * n) * a ^ (2 * n) =
          C_n * (Fintype.card 𝔽 : ℝ) ^ (2 * n - 1) *
            ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ (2 * n) := by field_simp [ha_pow_pos.ne']
    rw [hcancel] at hmul
    rw [div_mul_eq_mul_div, le_div_iff₀ hj_pos]; linarith

/-- Pointwise nonincreasing rearrangement bound for $\mathcal{M}^{\mathrm{rd}} F$: for $n \ge 2$,
the $(j+1)$-st largest value $a_j$ satisfies
$a_j \le C_n |\mathbb{F}|^{(2n-1)/(2n)} (j+1)^{-1/(2n)} \|F\|_{\ell^{2n}}$. -/
theorem rearrangement_refinedMaximalOp_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ C_n : ℝ, 0 < C_n ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (F : HeisenbergN n 𝔽 → ℂ)
        (j : Fin (Fintype.card (RefinedDirection n 𝔽))),
        refinedMaximalOp F (nonincreasingEnum (refinedMaximalOp F) j) ≤
          C_n * (Fintype.card 𝔽 : ℝ) ^ ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) *
            ((j : ℝ) + 1) ^ (-(1 / (2 * (n : ℝ)))) *
            ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ := by
  obtain ⟨C₀, hC₀_pos, hPow⟩ := rearrangement_refinedMaximalOp_pow_le hn
  set r : ℝ := 2 * (n : ℝ)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  set C_n : ℝ := C₀ ^ (1 / r)
  refine ⟨C_n, Real.rpow_pos_of_pos hC₀_pos _, fun {𝔽} _ _ F j ↦ ?_⟩
  let : Fact (1 ≤ (2 * n : ℝ≥0∞)) := ⟨by exact_mod_cast (by lia : 1 ≤ 2 * n)⟩
  set q : ℝ := (Fintype.card 𝔽 : ℝ)
  have hj_pos : 0 < (j : ℝ) + 1 := by positivity
  set rhs : ℝ :=
    C_n * q ^ ((r - 1) / r) * ((j : ℝ) + 1) ^ (-(1 / r)) * ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖
  refine le_of_pow_le_pow_left₀ (by lia : 2 * n ≠ 0) (by dsimp [rhs]; positivity) ?_
  have hj_pow : (((j : ℝ) + 1) ^ (-(1 / r))) ^ (2 * n) = ((j : ℝ) + 1)⁻¹ := by
    have hrcast : ((2 * n : ℕ) : ℝ) = r := by dsimp [r]; push_cast; ring
    have hexp : -(1 / r) * r = -1 := by field_simp [hr_pos.ne']
    rw [← Real.rpow_natCast, hrcast, ← Real.rpow_mul hj_pos.le, hexp, Real.rpow_neg_one]
  have hrhs_pow : rhs ^ (2 * n) =
      C₀ * q ^ (2 * n - 1) / ((j : ℝ) + 1) * ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ (2 * n) := by
    dsimp [rhs]
    rw [mul_pow, mul_pow, mul_pow, rpow_inv_2n_pow (by lia) hC₀_pos.le,
      rpow_diag_pow_2n (by lia) (Nat.cast_nonneg _), hj_pow, div_eq_mul_inv]
  rw [hrhs_pow]; exact hPow F j

/-! ### Critical diagonal estimate and diagonal critical exponent -/

/-- Critical $\ell^{2n} \to \ell^{2n}$ diagonal maximal estimate on $\mathbb{H}_n(\mathbb{F}_q)$
for $n \ge 2$:
$\|\mathcal{M}^{\mathrm{rd}} F\|_{\ell^{2n}(\mathcal{D}_n)} \le C_n |\mathbb{F}|^{(2n-1)/(2n)}
(1 + \log |\mathbb{F}|)^{1/(2n)} \|F\|_{\ell^{2n}(\mathbb{H}_n(\mathbb{F}))}$. -/
theorem diagonal_estimate {n : ℕ} (hn : 2 ≤ n) :
    ∃ C_n : ℝ, 0 < C_n ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (F : HeisenbergN n 𝔽 → ℂ),
        ‖WithLp.toLp (2 * n : ℝ≥0∞) (refinedMaximalOp F)‖ ≤
          C_n * (Fintype.card 𝔽 : ℝ) ^ ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) *
            (1 + Real.log (Fintype.card 𝔽 : ℝ)) ^ (1 / (2 * (n : ℝ))) *
            ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ := by
  obtain ⟨C₀, hC₀_pos, hRearr⟩ := rearrangement_refinedMaximalOp_pow_le hn
  set r : ℝ := 2 * (n : ℝ)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  set K_n : ℝ := C₀ * (1 + Real.log 2 + r)
  have hK_pos : 0 < K_n := by dsimp [K_n, r]; positivity
  set C_n : ℝ := K_n ^ (1 / r)
  refine ⟨C_n, Real.rpow_pos_of_pos hK_pos _, fun {𝔽} _ _ F ↦ ?_⟩
  let : Fact (1 ≤ (2 * n : ℝ≥0∞)) := ⟨by exact_mod_cast (by lia : 1 ≤ 2 * n)⟩
  set q : ℝ := (Fintype.card 𝔽 : ℝ)
  have hq1 : 1 ≤ q := by dsimp [q]; exact_mod_cast Fintype.card_pos
  have hlogq_nn : 0 ≤ 1 + Real.log q := by linarith [Real.log_nonneg hq1]
  set rhs : ℝ :=
    C_n * q ^ ((r - 1) / r) * (1 + Real.log q) ^ (1 / r) * ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖
  refine le_of_pow_le_pow_left₀ (by lia : 2 * n ≠ 0) (by dsimp [rhs]; positivity) ?_
  rw [norm_toLp_pow_2n_of_nonneg (by lia : 1 ≤ n) (refinedMaximalOp_nonneg F),
    ← Equiv.sum_comp (nonincreasingEnum (refinedMaximalOp F))
      fun ϑ ↦ refinedMaximalOp F ϑ ^ (2 * n)]
  set M : ℕ := Fintype.card (RefinedDirection n 𝔽)
  have hharm : ∑ j : Fin M, (1 / ((j : ℝ) + 1)) ≤
      (1 + Real.log 2 + r) * (1 + Real.log q) := by
    have hbij : ∑ j : Fin M, (1 / ((j : ℝ) + 1)) = ∑ k ∈ Finset.Icc 1 M, (1 / (k : ℝ)) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        sum_fin_add_one_eq_sum_Icc (M := M) (fun k : ℕ ↦ 1 / (k : ℝ))
    rw [hbij]
    exact (sum_inv_Icc_le_one_add_log (one_le_card_refinedDirection (by lia : 1 ≤ n))).trans
      (one_add_log_card_refinedDirection_le (𝔽 := 𝔽) (by lia : 1 ≤ n))
  have hrhs_pow : rhs ^ (2 * n) =
      K_n * q ^ (2 * n - 1) * (1 + Real.log q) *
        ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ (2 * n) := by
    dsimp [rhs]
    rw [mul_pow, mul_pow, mul_pow, rpow_inv_2n_pow (by lia) hK_pos.le,
      rpow_diag_pow_2n (by lia) (zero_le_one.trans hq1), rpow_inv_2n_pow (by lia) hlogq_nn]
  rw [hrhs_pow]
  calc
    ∑ j : Fin M, refinedMaximalOp F (nonincreasingEnum (refinedMaximalOp F) j) ^ (2 * n)
      ≤ ∑ j : Fin M, C₀ * q ^ (2 * n - 1) / ((j : ℝ) + 1) *
          ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ (2 * n) := Finset.sum_le_sum fun j _ ↦ hRearr F j
    _ = C₀ * q ^ (2 * n - 1) * ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ (2 * n) *
          ∑ j : Fin M, (1 / ((j : ℝ) + 1)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ C₀ * q ^ (2 * n - 1) * ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ (2 * n) *
          ((1 + Real.log 2 + r) * (1 + Real.log q)) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = K_n * q ^ (2 * n - 1) * (1 + Real.log q) *
          ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ (2 * n) := by dsimp [K_n]; ring

/-- Exact value of the diagonal critical exponent $A_n^{\mathrm{rd}}(2n, 2n) = \frac{2n - 1}{2n}$
for $n \ge 2$. -/
theorem criticalExponent_diag {n : ℕ} (hn : 2 ≤ n) :
    criticalExponent n (2 * n : ℝ≥0∞) (2 * n : ℝ≥0∞) =
      (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
  have hu : 1 ≤ (2 * n : ℝ≥0∞) := by exact_mod_cast (by lia : 1 ≤ 2 * n)
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦
      criticalExponent_le (mem_admissibleExponents_iff.mpr ⟨?_, ?_⟩)
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by lia : 1 ≤ n)
      exact add_nonneg (div_nonneg (by linarith) (by positivity)) hε.le
    · obtain ⟨C_d, hC_d, hDiag⟩ := diagonal_estimate hn
      obtain ⟨K, hK, hLog⟩ := exists_one_add_log_rpow_le (by positivity : 0 < 2 * (n : ℝ)) hε
      refine ⟨C_d * K, mul_pos hC_d hK, fun 𝔽 _ _ _ F ↦ ?_⟩
      let : Fact (1 ≤ (2 * n : ℝ≥0∞)) := ⟨hu⟩
      set q : ℝ := (Fintype.card 𝔽 : ℝ)
      have hq1 : 1 ≤ q := by dsimp [q]; exact_mod_cast Fintype.card_pos
      calc
        ‖WithLp.toLp (2 * n : ℝ≥0∞) (refinedMaximalOp F)‖
          ≤ C_d * q ^ ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) *
              (1 + Real.log q) ^ (1 / (2 * (n : ℝ))) *
              ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ := hDiag F
        _ ≤ C_d * q ^ ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) * (K * q ^ ε) *
              ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ := by gcongr; exact hLog hq1
        _ = C_d * K * q ^ ((2 * (n : ℝ) - 1) / (2 * (n : ℝ)) + ε) *
              ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ := by
            rw [Real.rpow_add (zero_lt_one.trans_le hq1)]; ring
  · have hge := criticalExponent_ge_criticalPhase (n := n) (by lia : 1 ≤ n) hu hu
    rw [inv_two_mul_toReal] at hge
    have hP := (criticalPhase_six_vertices (n := n) (by lia : 1 ≤ n)).2.2.2.2.1
    rw [vertP_def] at hP
    exact hP ▸ hge

/-- Reciprocal-coordinate diagonal critical exponent
$\widetilde{A}_n^{\mathrm{rd}}(\frac{1}{2n}, \frac{1}{2n}) = \frac{2n - 1}{2n}$ for $n \ge 2$. -/
theorem tildeCriticalExponent_vertP {n : ℕ} (hn : 2 ≤ n) :
    tildeCriticalExponent n (1 / (2 * (n : ℝ))) (1 / (2 * (n : ℝ))) =
      (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
  rw [tildeCriticalExponent_def, ofReal_one_div_two_mul_inv (by lia : 1 ≤ n),
    criticalExponent_diag hn]

/-! ### Pure-power estimates along the critical input line $u = 2n$, $v \neq 2n$ -/

private theorem rearrangement_rpow_term_le {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    [Fact (1 ≤ (2 * n : ℝ≥0∞))] {C₁ p : ℝ} (hC₁ : 0 < C₁) (hp : 0 < p)
    (F : HeisenbergN n 𝔽 → ℂ) (j : Fin (Fintype.card (RefinedDirection n 𝔽)))
    (hRearr : refinedMaximalOp F (nonincreasingEnum (refinedMaximalOp F) j) ≤
      C₁ * (Fintype.card 𝔽 : ℝ) ^ ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) *
        ((j : ℝ) + 1) ^ (-(1 / (2 * (n : ℝ)))) * ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖) :
    refinedMaximalOp F (nonincreasingEnum (refinedMaximalOp F) j) ^ p ≤
      C₁ ^ p * ((Fintype.card 𝔽 : ℝ) ^ ((2 * (n : ℝ) - 1) / (2 * (n : ℝ)))) ^ p *
        ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ p *
        ((j : ℝ) + 1) ^ (-(p / (2 * (n : ℝ)))) := by
  have hj_pos : 0 < (j : ℝ) + 1 := by positivity
  refine (Real.rpow_le_rpow (refinedMaximalOp_nonneg F _) hRearr hp.le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (norm_nonneg _),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hC₁.le (by positivity), ← Real.rpow_mul hj_pos.le]
  have hexp : -(1 / (2 * (n : ℝ))) * p = -(p / (2 * (n : ℝ))) := by ring
  rw [hexp]; ring

/-- Subcritical input-line maximal estimate for $n \ge 2$ and $1 \le v < 2n$:
$\|\mathcal{M}^{\mathrm{rd}} F\|_{\ell^v(\mathcal{D}_n)} \le C_{n, v}
|\mathbb{F}|^{2n / v - 1 / (2n)} \|F\|_{\ell^{2n}(\mathbb{H}_n(\mathbb{F}))}$. -/
theorem critical_input_line_lt {n : ℕ} (hn : 2 ≤ n) {v : ℝ≥0∞} (hv1 : 1 ≤ v)
    (hvr : v < (2 * n : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (F : HeisenbergN n 𝔽 → ℂ),
        ‖WithLp.toLp v (refinedMaximalOp F)‖ ≤
          C * (Fintype.card 𝔽 : ℝ) ^ (2 * (n : ℝ) * (v⁻¹).toReal - 1 / (2 * (n : ℝ))) *
            ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ := by
  have hvtop : v ≠ ⊤ := ne_top_of_lt hvr
  set p : ℝ := v.toReal
  set r : ℝ := 2 * (n : ℝ)
  have hp_pos : 0 < p := ENNReal.toReal_pos (zero_lt_one.trans_le hv1).ne' hvtop
  have hpr : p < r := by
    simpa [p, r] using ENNReal.toReal_strict_mono (two_mul_nat_ne_top n) hvr
  have hr_pos : 0 < r := hp_pos.trans hpr
  set s : ℝ := p / r
  have hs1 : s < 1 := (div_lt_one hr_pos).mpr hpr
  obtain ⟨C₁, hC₁, hRearr⟩ := rearrangement_refinedMaximalOp_le hn
  obtain ⟨C₂, hC₂, hSum⟩ := exists_sum_rpow_neg_le_rpow (div_pos hp_pos hr_pos) hs1
  set C : ℝ := C₁ * (C₂ * (2 : ℝ) ^ (1 - s)) ^ (1 / p)
  have hbase_pos : 0 < C₂ * (2 : ℝ) ^ (1 - s) := mul_pos hC₂ (Real.rpow_pos_of_pos two_pos _)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun {𝔽} _ _ F ↦ ?_⟩
  let : Fact (1 ≤ v) := ⟨hv1⟩
  let : Fact (1 ≤ (2 * n : ℝ≥0∞)) := ⟨by exact_mod_cast (by lia : 1 ≤ 2 * n)⟩
  set q : ℝ := (Fintype.card 𝔽 : ℝ)
  have hq_pos : 0 < q := by dsimp [q]; exact_mod_cast Fintype.card_pos
  set rhs : ℝ := C * q ^ (r * (v⁻¹).toReal - 1 / r) * ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖
  refine (Real.rpow_le_rpow_iff (norm_nonneg _) (by dsimp [rhs]; positivity) hp_pos).mp ?_
  rw [norm_toLp_rpow_eq_sum_of_nonneg hv1 hvtop (refinedMaximalOp_nonneg F),
    sum_rpow_eq_sum_nonincreasingEnum (refinedMaximalOp F) p]
  set M : ℕ := Fintype.card (RefinedDirection n 𝔽)
  have hM_le : (M : ℝ) ≤ 2 * q ^ r := by
    have hlt : (M : ℝ) ≤ 2 * (Fintype.card 𝔽 : ℝ) ^ (2 * n) := by
      exact_mod_cast (card_refinedDirection_lt_two_mul (𝔽 := 𝔽) (by lia : 1 ≤ n)).le
    have hrcast : r = ((2 * n : ℕ) : ℝ) := by dsimp [r]; push_cast; ring
    rwa [hrcast, Real.rpow_natCast]
  have hsum_j : ∑ j : Fin M, ((j : ℝ) + 1) ^ (-s) ≤
      C₂ * (2 : ℝ) ^ (1 - s) * q ^ (r * (1 - s)) := by
    have hbij : ∑ j : Fin M, ((j : ℝ) + 1) ^ (-s) = ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-s) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        sum_fin_add_one_eq_sum_Icc (M := M) (fun k : ℕ ↦ (k : ℝ) ^ (-s))
    rw [hbij]
    calc
      ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-s)
        ≤ C₂ * (M : ℝ) ^ (1 - s) := hSum M (one_le_card_refinedDirection (by lia : 1 ≤ n))
      _ ≤ C₂ * (2 * q ^ r) ^ (1 - s) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le (sub_nonneg.mpr hs1.le)) hC₂.le
      _ = C₂ * (2 : ℝ) ^ (1 - s) * q ^ (r * (1 - s)) := by
          rw [Real.mul_rpow two_pos.le (Real.rpow_nonneg hq_pos.le r),
            ← Real.rpow_mul hq_pos.le]; ring
  have hCp : C ^ p = C₁ ^ p * (C₂ * (2 : ℝ) ^ (1 - s)) := by
    dsimp [C]
    rw [Real.mul_rpow hC₁.le (Real.rpow_nonneg hbase_pos.le _), ← Real.rpow_mul hbase_pos.le,
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hexp_q : ((r - 1) / r) * p + r * (1 - s) = (r * (v⁻¹).toReal - 1 / r) * p := by
    rw [ENNReal.toReal_inv, ← one_div p]
    dsimp [s]; field_simp [hr_pos.ne', hp_pos.ne']; ring
  calc
    ∑ j : Fin M, refinedMaximalOp F (nonincreasingEnum (refinedMaximalOp F) j) ^ p
      ≤ ∑ j : Fin M, C₁ ^ p * (q ^ ((r - 1) / r)) ^ p *
          ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ p * ((j : ℝ) + 1) ^ (-s) :=
        Finset.sum_le_sum fun j _ ↦ rearrangement_rpow_term_le hC₁ hp_pos F j (hRearr F j)
    _ = C₁ ^ p * q ^ (((r - 1) / r) * p) * ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ p *
          ∑ j : Fin M, ((j : ℝ) + 1) ^ (-s) := by
        rw [← Finset.mul_sum, ← Real.rpow_mul hq_pos.le]
    _ ≤ C₁ ^ p * q ^ (((r - 1) / r) * p) * ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ p *
          (C₂ * (2 : ℝ) ^ (1 - s) * q ^ (r * (1 - s))) :=
        mul_le_mul_of_nonneg_left hsum_j (by positivity)
    _ = C ^ p * (q ^ (((r - 1) / r) * p) * q ^ (r * (1 - s))) *
          ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ p := by rw [hCp]; ring
    _ = rhs ^ p := by
        rw [← Real.rpow_add hq_pos, hexp_q, Real.rpow_mul hq_pos.le]
        dsimp [rhs]
        rw [Real.mul_rpow (by positivity) (norm_nonneg _),
          Real.mul_rpow hC_pos.le (Real.rpow_nonneg hq_pos.le _)]

/-- Supercritical input-line maximal estimate for $n \ge 2$ and $2n < v \le \infty$:
$\|\mathcal{M}^{\mathrm{rd}} F\|_{\ell^v(\mathcal{D}_n)} \le C_{n, v}
|\mathbb{F}|^{(2n-1)/(2n)} \|F\|_{\ell^{2n}(\mathbb{H}_n(\mathbb{F}))}$. -/
theorem critical_input_line_gt {n : ℕ} (hn : 2 ≤ n) {v : ℝ≥0∞} (hvr : (2 * n : ℝ≥0∞) < v) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (F : HeisenbergN n 𝔽 → ℂ),
        ‖WithLp.toLp v (refinedMaximalOp F)‖ ≤
          C * (Fintype.card 𝔽 : ℝ) ^ ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) *
            ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ := by
  have hu2n : 1 ≤ (2 * n : ℝ≥0∞) := by exact_mod_cast (by lia : 1 ≤ 2 * n)
  have hv1 : 1 ≤ v := hu2n.trans hvr.le
  obtain ⟨C₁, hC₁, hRearr⟩ := rearrangement_refinedMaximalOp_le hn
  set r : ℝ := 2 * (n : ℝ)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  rcases eq_or_ne v ⊤ with rfl | hvtop
  · refine ⟨C₁, hC₁, fun {𝔽} _ _ F ↦ ?_⟩
    let : Fact (1 ≤ (2 * n : ℝ≥0∞)) := ⟨hu2n⟩
    let j₀ : Fin (Fintype.card (RefinedDirection n 𝔽)) :=
      ⟨0, one_le_card_refinedDirection (by lia : 1 ≤ n)⟩
    have ha₀ : refinedMaximalOp F (nonincreasingEnum (refinedMaximalOp F) j₀) ≤
        C₁ * (Fintype.card 𝔽 : ℝ) ^ ((r - 1) / r) * ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ := by
      simpa [j₀] using hRearr F j₀
    rw [PiLp.norm_toLp]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ϑ ↦ ?_
    rw [Real.norm_of_nonneg (refinedMaximalOp_nonneg F ϑ)]
    let j := (nonincreasingEnum (refinedMaximalOp F)).symm ϑ
    have hj : refinedMaximalOp F ϑ ≤
        refinedMaximalOp F (nonincreasingEnum (refinedMaximalOp F) j₀) := by
      have hj0 : j₀ ≤ j := Fin.mk_le_mk.mpr (Nat.zero_le _)
      simpa [j] using antitone_nonincreasingEnum (refinedMaximalOp F) hj0
    exact hj.trans ha₀
  · set p : ℝ := v.toReal
    have hrp : r < p := by simpa [p, r] using ENNReal.toReal_strict_mono hvtop hvr
    have hp_pos : 0 < p := hr_pos.trans hrp
    set s : ℝ := p / r
    obtain ⟨C₂, hC₂, hSum⟩ := exists_sum_rpow_neg_le_const ((one_lt_div hr_pos).mpr hrp)
    set C : ℝ := C₁ * C₂ ^ (1 / p)
    have hC_pos : 0 < C := by dsimp [C]; positivity
    refine ⟨C, hC_pos, fun {𝔽} _ _ F ↦ ?_⟩
    let : Fact (1 ≤ v) := ⟨hv1⟩
    let : Fact (1 ≤ (2 * n : ℝ≥0∞)) := ⟨hu2n⟩
    set q : ℝ := (Fintype.card 𝔽 : ℝ)
    set rhs : ℝ := C * q ^ ((r - 1) / r) * ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖
    refine (Real.rpow_le_rpow_iff (norm_nonneg _) (by dsimp [rhs]; positivity) hp_pos).mp ?_
    rw [norm_toLp_rpow_eq_sum_of_nonneg hv1 hvtop (refinedMaximalOp_nonneg F),
      sum_rpow_eq_sum_nonincreasingEnum (refinedMaximalOp F) p]
    set M : ℕ := Fintype.card (RefinedDirection n 𝔽)
    have hsum_j : ∑ j : Fin M, ((j : ℝ) + 1) ^ (-s) ≤ C₂ := by
      have hbij : ∑ j : Fin M, ((j : ℝ) + 1) ^ (-s) = ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-s) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          sum_fin_add_one_eq_sum_Icc (M := M) (fun k : ℕ ↦ (k : ℝ) ^ (-s))
      rw [hbij]; exact hSum M
    have hCp : C ^ p = C₁ ^ p * C₂ := by
      dsimp [C]
      rw [Real.mul_rpow hC₁.le (Real.rpow_nonneg hC₂.le _), ← Real.rpow_mul hC₂.le,
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    calc
      ∑ j : Fin M, refinedMaximalOp F (nonincreasingEnum (refinedMaximalOp F) j) ^ p
        ≤ ∑ j : Fin M, C₁ ^ p * (q ^ ((r - 1) / r)) ^ p *
            ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ p * ((j : ℝ) + 1) ^ (-s) :=
          Finset.sum_le_sum fun j _ ↦ rearrangement_rpow_term_le hC₁ hp_pos F j (hRearr F j)
      _ = C₁ ^ p * (q ^ ((r - 1) / r)) ^ p * ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ p *
            ∑ j : Fin M, ((j : ℝ) + 1) ^ (-s) := by rw [← Finset.mul_sum]
      _ ≤ C₁ ^ p * (q ^ ((r - 1) / r)) ^ p * ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ p * C₂ :=
          mul_le_mul_of_nonneg_left hsum_j (by positivity)
      _ = rhs ^ p := by
          dsimp [rhs]
          rw [Real.mul_rpow (by positivity) (norm_nonneg _),
            Real.mul_rpow hC_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _), hCp]
          ring

/-- Unified pure-power maximal estimate along the punctured critical input line $u = 2n$,
$1 \le v \le \infty$, $v \neq 2n$, with exact phase exponent $\Phi_n(\frac{1}{2n}, \frac{1}{v})$. -/
theorem critical_input_line_phase {n : ℕ} (hn : 2 ≤ n) {v : ℝ≥0∞} (hv1 : 1 ≤ v)
    (hvne : v ≠ (2 * n : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (F : HeisenbergN n 𝔽 → ℂ),
        ‖WithLp.toLp v (refinedMaximalOp F)‖ ≤
          C * (Fintype.card 𝔽 : ℝ) ^ criticalPhase n (1 / (2 * (n : ℝ))) (v⁻¹).toReal *
            ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ := by
  rcases lt_or_gt_of_ne hvne with hlt | hgt
  · have hvtop : v ≠ ⊤ := ne_top_of_lt hlt
    have hp_pos : 0 < v.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hv1).ne' hvtop
    have hpr : v.toReal < 2 * (n : ℝ) := by
      simpa using ENNReal.toReal_strict_mono (two_mul_nat_ne_top n) hlt
    have hphase : criticalPhase n (1 / (2 * (n : ℝ))) (v⁻¹).toReal =
        2 * (n : ℝ) * (v⁻¹).toReal - 1 / (2 * (n : ℝ)) := by
      rw [ENNReal.toReal_inv, ← one_div v.toReal, criticalPhase_critical_input_of_lt hp_pos hpr,
        div_eq_mul_one_div]
    rw [hphase]; exact critical_input_line_lt hn hv1 hlt
  · have hβ : (v⁻¹).toReal ≤ 1 / (2 * (n : ℝ)) := by
      have hinv : v⁻¹ ≤ (2 * n : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hgt.le
      have hne_top : (2 * n : ℝ≥0∞)⁻¹ ≠ ⊤ :=
        ENNReal.inv_ne_top.mpr (by exact_mod_cast (by lia : 2 * n ≠ 0))
      exact (ENNReal.toReal_mono hne_top hinv).trans_eq (inv_two_mul_toReal n)
    rw [criticalPhase_critical_input_of_le (by lia : 1 ≤ n) hβ]
    exact critical_input_line_gt hn hgt

/-- Reciprocal-coordinate pure-power maximal bound on the punctured vertical line
$\alpha = \frac{1}{2n}$, $\beta \in [0, 1] \setminus \{\frac{1}{2n}\}$ for $n \ge 2$. -/
theorem refinedMaximalOp_critical_input_of_ne {n : ℕ} (hn : 2 ≤ n) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hβne : β ≠ 1 / (2 * (n : ℝ))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (F : HeisenbergN n 𝔽 → ℂ),
        ‖WithLp.toLp (ENNReal.ofReal β)⁻¹ (refinedMaximalOp F)‖ ≤
          C * (Fintype.card 𝔽 : ℝ) ^ criticalPhase n (1 / (2 * (n : ℝ))) β *
            ‖WithLp.toLp (ENNReal.ofReal (1 / (2 * (n : ℝ))))⁻¹ F‖ := by
  have hv1 : 1 ≤ (ENNReal.ofReal β)⁻¹ := one_le_ofReal_inv hβ
  have hvne : (ENNReal.ofReal β)⁻¹ ≠ (2 * n : ℝ≥0∞) := fun hEq ↦ hβne <| by
    calc
      β = (((ENNReal.ofReal β)⁻¹)⁻¹).toReal := (toReal_inv_ofReal_inv hβ).symm
      _ = (((2 * n : ℝ≥0∞))⁻¹).toReal := by rw [hEq]
      _ = 1 / (2 * (n : ℝ)) := inv_two_mul_toReal n
  obtain ⟨C, hC, hPhase⟩ := critical_input_line_phase hn hv1 hvne
  rw [toReal_inv_ofReal_inv hβ] at hPhase
  rw [ofReal_one_div_two_mul_inv (by lia : 1 ≤ n)]
  exact ⟨C, hC, hPhase⟩

/-- Uniform pure-power selector operator bound on the punctured vertical line
$\alpha = \frac{1}{2n}$, $\beta \in [0, 1] \setminus \{\frac{1}{2n}\}$ for $n \ge 2$. -/
theorem selectorOp_critical_input_of_ne {n : ℕ} (hn : 2 ≤ n) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hβne : β ≠ 1 / (2 * (n : ℝ))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ),
        ‖WithLp.toLp (ENNReal.ofReal β)⁻¹ (selectorOp 𝒮 f)‖ ≤
          C * (Fintype.card 𝔽 : ℝ) ^ criticalPhase n (1 / (2 * (n : ℝ))) β *
            ‖WithLp.toLp (ENNReal.ofReal (1 / (2 * (n : ℝ))))⁻¹ f‖ := by
  obtain ⟨C, hC, hMax⟩ := refinedMaximalOp_critical_input_of_ne hn hβ hβne
  exact ⟨C, hC, fun 𝒮 f ↦
    (norm_toLp_selectorOp_le_refinedMaximalOp (one_le_ofReal_inv hβ) 𝒮 f).trans (hMax f)⟩

/-! ### Pure-power attainment at five vertices and six critical exponent values -/

/-- Pure-power selector operator bound at the origin vertex $O = (0, 0)$ with phase
$\Phi_n(0, 0) = 1$. -/
theorem selectorOp_vertO {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ),
        ‖WithLp.toLp (ENNReal.ofReal vertO.2)⁻¹ (selectorOp 𝒮 f)‖ ≤
          C * (Fintype.card 𝔽 : ℝ) ^ criticalPhase n vertO.1 vertO.2 *
            ‖WithLp.toLp (ENNReal.ofReal vertO.1)⁻¹ f‖ := by
  refine ⟨1, zero_lt_one, fun 𝒮 f ↦ ?_⟩
  rw [(criticalPhase_six_vertices hn).1, vertO_def]
  dsimp only
  rw [ENNReal.ofReal_zero, ENNReal.inv_zero, Real.rpow_one, one_mul]
  exact selectorOp_infty_infty_le 𝒮 f

/-- Pure-power selector operator bound at the vertex $A = (1, 0)$ with phase
$\Phi_n(1, 0) = 0$. -/
theorem selectorOp_vertA {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ),
        ‖WithLp.toLp (ENNReal.ofReal vertA.2)⁻¹ (selectorOp 𝒮 f)‖ ≤
          C * (Fintype.card 𝔽 : ℝ) ^ criticalPhase n vertA.1 vertA.2 *
            ‖WithLp.toLp (ENNReal.ofReal vertA.1)⁻¹ f‖ := by
  refine ⟨1, zero_lt_one, fun 𝒮 f ↦ ?_⟩
  rw [(criticalPhase_six_vertices hn).2.1, vertA_def]
  dsimp only
  rw [ENNReal.ofReal_zero, ENNReal.inv_zero, ENNReal.ofReal_one, inv_one,
    Real.rpow_zero, mul_one, one_mul]
  exact selectorOp_one_infty_le 𝒮 f

/-- Pure-power selector operator bound at the vertex $C = (0, 1)$ with phase
$\Phi_n(0, 1) = 2n + 1$. -/
theorem selectorOp_vertC {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ),
        ‖WithLp.toLp (ENNReal.ofReal vertC.2)⁻¹ (selectorOp 𝒮 f)‖ ≤
          C * (Fintype.card 𝔽 : ℝ) ^ criticalPhase n vertC.1 vertC.2 *
            ‖WithLp.toLp (ENNReal.ofReal vertC.1)⁻¹ f‖ := by
  refine ⟨2, two_pos, fun 𝒮 f ↦ ?_⟩
  rw [(criticalPhase_six_vertices hn).2.2.1, vertC_def]
  dsimp only
  have hexp : 2 * (n : ℝ) + 1 = ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [ENNReal.ofReal_zero, ENNReal.inv_zero, ENNReal.ofReal_one, inv_one, hexp, Real.rpow_natCast]
  exact selectorOp_infty_one_le hn 𝒮 f

/-- Pure-power selector operator bound at the vertex $B = (1, 1)$ with phase
$\Phi_n(1, 1) = 2n - 1$. -/
theorem selectorOp_vertB {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ),
        ‖WithLp.toLp (ENNReal.ofReal vertB.2)⁻¹ (selectorOp 𝒮 f)‖ ≤
          C * (Fintype.card 𝔽 : ℝ) ^ criticalPhase n vertB.1 vertB.2 *
            ‖WithLp.toLp (ENNReal.ofReal vertB.1)⁻¹ f‖ := by
  refine ⟨2, two_pos, fun 𝒮 f ↦ ?_⟩
  rw [(criticalPhase_six_vertices hn).2.2.2.1, vertB_def]
  dsimp only
  have hexp : 2 * (n : ℝ) - 1 = ((2 * n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by lia : 1 ≤ 2 * n)]; push_cast; ring
  rw [ENNReal.ofReal_one, inv_one, hexp, Real.rpow_natCast]
  exact selectorOp_one_one_le hn 𝒮 f

/-- Pure-power selector operator bound at the top-edge vertex $R = (\frac{1}{2n}, 1)$ for
$n \ge 2$ with phase $\Phi_n(\frac{1}{2n}, 1) = 2n - \frac{1}{2n}$. -/
theorem selectorOp_vertR {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ),
        ‖WithLp.toLp (ENNReal.ofReal (vertR n).2)⁻¹ (selectorOp 𝒮 f)‖ ≤
          C * (Fintype.card 𝔽 : ℝ) ^ criticalPhase n (vertR n).1 (vertR n).2 *
            ‖WithLp.toLp (ENNReal.ofReal (vertR n).1)⁻¹ f‖ := by
  have hne : (1 : ℝ) ≠ 1 / (2 * (n : ℝ)) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact ((div_lt_one (by positivity)).mpr (by linarith)).ne'
  obtain ⟨C, hC, hSel⟩ := selectorOp_critical_input_of_ne hn ⟨zero_le_one, le_rfl⟩ hne
  refine ⟨C, hC, fun 𝒮 f ↦ ?_⟩
  rw [vertR_def]
  exact hSel 𝒮 f

/-- Uniform pure-power selector operator bounds across all five non-diagonal vertices
$V \in \{O, A, C, B, R\}$ for $n \ge 2$. -/
theorem selectorOp_five_vertices {n : ℕ} (hn : 2 ≤ n) {V : ℝ × ℝ}
    (hV : V ∈ ({vertO, vertA, vertC, vertB, vertR n} : Set (ℝ × ℝ))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ),
        ‖WithLp.toLp (ENNReal.ofReal V.2)⁻¹ (selectorOp 𝒮 f)‖ ≤
          C * (Fintype.card 𝔽 : ℝ) ^ criticalPhase n V.1 V.2 *
            ‖WithLp.toLp (ENNReal.ofReal V.1)⁻¹ f‖ := by
  rcases hV with rfl | rfl | rfl | rfl | rfl
  · exact selectorOp_vertO (by lia)
  · exact selectorOp_vertA (by lia)
  · exact selectorOp_vertC (by lia)
  · exact selectorOp_vertB (by lia)
  · exact selectorOp_vertR hn

private theorem vertex_mem_unitSquare_of_five {n : ℕ} (hn : 1 ≤ n) {V : ℝ × ℝ}
    (hV : V ∈ ({vertO, vertA, vertC, vertB, vertR n} : Set (ℝ × ℝ))) :
    V ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rcases hV with rfl | rfl | rfl | rfl | rfl
  · rw [vertO_def]; exact ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  · rw [vertA_def]; exact ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
  · rw [vertC_def]; exact ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩
  · rw [vertB_def]; exact ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
  · rw [vertR_def]
    have hn1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact ⟨⟨by positivity, div_le_one_of_le₀ hn1 (by positivity)⟩, ⟨zero_le_one, le_rfl⟩⟩

/-- Pure-power maximal operator bounds across all five non-diagonal vertices
$V \in \{O, A, C, B, R\}$ for $n \ge 2$. -/
theorem refinedMaximalOp_five_vertices {n : ℕ} (hn : 2 ≤ n) {V : ℝ × ℝ}
    (hV : V ∈ ({vertO, vertA, vertC, vertB, vertR n} : Set (ℝ × ℝ))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (F : HeisenbergN n 𝔽 → ℂ),
        ‖WithLp.toLp (ENNReal.ofReal V.2)⁻¹ (refinedMaximalOp F)‖ ≤
          C * (Fintype.card 𝔽 : ℝ) ^ criticalPhase n V.1 V.2 *
            ‖WithLp.toLp (ENNReal.ofReal V.1)⁻¹ F‖ := by
  obtain ⟨hV1, hV2⟩ := vertex_mem_unitSquare_of_five (by lia : 1 ≤ n) hV
  obtain ⟨C, hC, hSel⟩ := selectorOp_five_vertices hn hV
  exact ⟨C, hC, fun F ↦
    norm_toLp_refinedMaximalOp_le_of_selectorOp (one_le_ofReal_inv hV1)
      (one_le_ofReal_inv hV2) hSel F⟩

/-- Attainment of the critical phase exponent $\Phi_n(V)$ in `admissibleExponents` at each of the
five non-diagonal vertices $V \in \{O, A, C, B, R\}$ for $n \ge 2$. -/
theorem admissibleExponents_five_vertices {n : ℕ} (hn : 2 ≤ n) {V : ℝ × ℝ}
    (hV : V ∈ ({vertO, vertA, vertC, vertB, vertR n} : Set (ℝ × ℝ))) :
    criticalPhase n V.1 V.2 ∈
      admissibleExponents n (ENNReal.ofReal V.1)⁻¹ (ENNReal.ofReal V.2)⁻¹ := by
  have hph_nn : 0 ≤ criticalPhase n V.1 V.2 := by
    rcases criticalPhase_six_vertices (n := n) (by lia : 1 ≤ n) with ⟨hO, hA, hC, hB, _, hR⟩
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rcases hV with rfl | rfl | rfl | rfl | rfl
    · rw [hO]; norm_num
    · rw [hA]
    · rw [hC]; linarith
    · rw [hB]; linarith
    · rw [hR]
      have hdiv : 1 / (2 * (n : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
  obtain ⟨C, hC, hMax⟩ := refinedMaximalOp_five_vertices hn hV
  exact mem_admissibleExponents_iff.mpr ⟨hph_nn, C, hC, fun 𝔽 _ _ _ F ↦ hMax F⟩

/-- Identification $\widetilde{A}_n^{\mathrm{rd}}(V) = \Phi_n(V)$ across the five non-diagonal
vertices $V \in \{O, A, C, B, R\}$ for $n \ge 2$. -/
theorem tildeCriticalExponent_five_vertices {n : ℕ} (hn : 2 ≤ n) {V : ℝ × ℝ}
    (hV : V ∈ ({vertO, vertA, vertC, vertB, vertR n} : Set (ℝ × ℝ))) :
    tildeCriticalExponent n V.1 V.2 = criticalPhase n V.1 V.2 := by
  obtain ⟨hV1, hV2⟩ := vertex_mem_unitSquare_of_five (by lia : 1 ≤ n) hV
  exact le_antisymm
    (tildeCriticalExponent_def n V.1 V.2 ▸
      criticalExponent_le (admissibleExponents_five_vertices hn hV))
    (tildeCriticalExponent_ge_criticalPhase (by lia : 1 ≤ n) hV1 hV2)

/-- Explicit values of $\widetilde{A}_n^{\mathrm{rd}}$ at the six canonical reciprocal exponent
pairs $(0, 0)$, $(1, 0)$, $(0, 1)$, $(1, 1)$, $(\frac{1}{2n}, \frac{1}{2n})$, and
$(\frac{1}{2n}, 1)$ for $n \ge 2$. -/
theorem tildeCriticalExponent_six_values {n : ℕ} (hn : 2 ≤ n) :
    tildeCriticalExponent n 0 0 = 1 ∧
      tildeCriticalExponent n 1 0 = 0 ∧
      tildeCriticalExponent n 0 1 = 2 * (n : ℝ) + 1 ∧
      tildeCriticalExponent n 1 1 = 2 * (n : ℝ) - 1 ∧
      tildeCriticalExponent n (1 / (2 * (n : ℝ))) (1 / (2 * (n : ℝ))) =
        (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) ∧
      tildeCriticalExponent n (1 / (2 * (n : ℝ))) 1 = 2 * (n : ℝ) - 1 / (2 * (n : ℝ)) := by
  rcases criticalPhase_six_vertices (n := n) (by lia : 1 ≤ n) with ⟨hO, hA, hC, hB, _, hR⟩
  refine ⟨?_, ?_, ?_, ?_, tildeCriticalExponent_vertP hn, ?_⟩
  · have h := (tildeCriticalExponent_five_vertices hn (V := vertO) (by simp)).trans hO
    rwa [vertO_def] at h
  · have h := (tildeCriticalExponent_five_vertices hn (V := vertA) (by simp)).trans hA
    rwa [vertA_def] at h
  · have h := (tildeCriticalExponent_five_vertices hn (V := vertC) (by simp)).trans hC
    rwa [vertC_def] at h
  · have h := (tildeCriticalExponent_five_vertices hn (V := vertB) (by simp)).trans hB
    rwa [vertB_def] at h
  · have h := (tildeCriticalExponent_five_vertices hn (V := vertR n) (by simp)).trans hR
    rwa [vertR_def] at h

end Papers.arxiv_2608_14059

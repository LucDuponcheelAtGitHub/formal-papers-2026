module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Knight, Julien Chhor, "Minimax
   optimal submatrix detection: Sharp non-asymptotic rates", arXiv:2605.09569,
   https://arxiv.org/abs/2605.09569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09569.LowerBoundGeneral
public import Papers.arxiv_2605_09569.Model
public import Papers.arxiv_2605_09569.UpperBoundTests

/-!
# Main Non-Asymptotic Minimax Submatrix Detection Theorem

Proves the paper's upper-bound proposition (`prop_ub`, Proposition 1) for the aggregated test
`deltaStar` and assembles both parts of the main minimax characterization (`thm_main`, Theorem 1)
of `arXiv:2605.09569v2` under standard Lean axioms.

## Main declarations

- `prop_ub`: risk upper bound `testRisk ≤ η` for `deltaStar` above `C * mainRate`.
- `thm_main`: matching lower and upper bounds on the squared minimax separation rate
  `minimaxSep η s₁ s₂ d₁ d₂ ^ 2`, together with explicit achievement by `deltaStar`.
- `minimaxSep_sq_bounds`: symmetric two-sided constant-factor sandwich `c * R ≤ (μ*)^2 ≤ C' * R`.

## Source correspondence

Corresponds to `arxiv-May182026.tex`: Section 2 (`thm_main`),
Section 3 (`prop_ub`), and Appendix B.5 (Proof of Proposition 1).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2605_09569

open scoped Matrix

private lemma div_sq_le_inv_log_two_mul_phi {s₁ s₂ d₁ d₂ : ℕ}
    (hlt : (d₂ : ℝ) / (s₂ : ℝ) ^ 2 < 1) :
    (d₁ : ℝ) * d₂ / ((s₁ : ℝ) ^ 2 * s₂ ^ 2) ≤ (Real.log 2)⁻¹ * phi s₁ s₂ d₁ d₂ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let r : ℝ := (d₂ : ℝ) / (s₂ : ℝ) ^ 2
  have hr_log : r * Real.log 2 ≤ Real.log (1 + r) := by
    simpa [mul_one, show (1 + 1 : ℝ) = 2 by norm_num] using
      mul_log_one_add_le_log_one_add_mul (x := 1) zero_le_one (by positivity) hlt.le
  have hr_le : r ≤ (Real.log 2)⁻¹ * Real.log (1 + r) := by
    calc r = (Real.log 2)⁻¹ * (r * Real.log 2) := by field_simp [hlog2.ne']
      _ ≤ (Real.log 2)⁻¹ * Real.log (1 + r) :=
          mul_le_mul_of_nonneg_left hr_log (inv_nonneg.mpr hlog2.le)
  have hmul := mul_le_mul_of_nonneg_left hr_le (by positivity : 0 ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2)
  rw [phi_def]
  calc (d₁ : ℝ) * d₂ / ((s₁ : ℝ) ^ 2 * s₂ ^ 2)
      = (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * r := by ring
    _ ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * ((Real.log 2)⁻¹ * Real.log (1 + r)) := hmul
    _ = (Real.log 2)⁻¹ * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2)) := by
        ring

private lemma psi_add_inv_mul_log_le {s₁ s₂ d₁ d₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₁d : s₁ ≤ d₁) (hs₂ : 1 ≤ s₂) (hs₂d : s₂ ≤ d₂)
    (hr1 : 1 ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁)) :
    (s₁ : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁)) +
      ((s₁ : ℝ) * s₂)⁻¹ * Real.log (Real.exp 1 * d₁.choose s₁) ≤
        (1 + (Real.log 2)⁻¹) * (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hs₂1 : (1 : ℝ) ≤ s₂ := by exact_mod_cast hs₂
  have hd₂p : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (hs₂.trans hs₂d)
  let L : ℝ := Real.log (Real.exp 1 * d₁.choose s₁)
  let r : ℝ := (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * L
  have hlog_bd : Real.log 2 ≤ Real.log (1 + r) :=
    Real.log_le_log two_pos (by linarith)
  have hinv_s1 : (s₁ : ℝ)⁻¹ ≤ (Real.log 2)⁻¹ * psi s₁ s₂ d₁ d₂ := by
    rw [psi_def]
    calc (s₁ : ℝ)⁻¹ = (Real.log 2)⁻¹ * ((s₁ : ℝ)⁻¹ * Real.log 2) := by
          rw [mul_left_comm, inv_mul_cancel₀ hlog2.ne', mul_one]
      _ ≤ (Real.log 2)⁻¹ * ((s₁ : ℝ)⁻¹ * Real.log (1 + r)) := by gcongr
  have hbeta_nn : 0 ≤ beta s₂ s₁ d₂ d₁ := beta_nonneg _ _ _ _
  rcases hr1.eq_or_lt with hr_eq | hr_lt
  · have hL_eq : L = (s₂ : ℝ) ^ 2 / d₂ := by
      have hr_eq' : (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * L = 1 := hr_eq.symm
      field_simp [hs₂p.ne', hd₂p.ne'] at hr_eq' ⊢
      linarith
    have hterm2 : ((s₁ : ℝ) * s₂)⁻¹ * L ≤ (s₁ : ℝ)⁻¹ := by
      have hs₂d₂ : (s₂ : ℝ) / d₂ ≤ 1 := (div_le_one hd₂p).mpr (Nat.cast_le.mpr hs₂d)
      calc ((s₁ : ℝ) * s₂)⁻¹ * L = (s₁ : ℝ)⁻¹ * ((s₂ : ℝ) / d₂) := by
            rw [hL_eq, mul_inv]; field_simp [hs₁p.ne', hs₂p.ne', hd₂p.ne']
        _ ≤ (s₁ : ℝ)⁻¹ * 1 := by gcongr
        _ = (s₁ : ℝ)⁻¹ := mul_one _
    have h1 : (s₁ : ℝ)⁻¹ * Real.log (1 + r) + ((s₁ : ℝ) * s₂)⁻¹ * L ≤
        (1 + (Real.log 2)⁻¹) * psi s₁ s₂ d₁ d₂ := by
      rw [← psi_def]; linarith
    exact h1.trans (by nlinarith [inv_nonneg.mpr hlog2.le])
  · have hbeta_eq : beta s₂ s₁ d₂ d₁ = ((s₁ : ℝ) * s₂)⁻¹ * Real.log (d₁.choose s₁ : ℝ) := by
      rw [beta_def, ite_eq_left_iff.mpr fun hn ↦ absurd hr_lt hn, mul_comm (s₂ : ℝ) (s₁ : ℝ)]
    have hch_pos : (0 : ℝ) < d₁.choose s₁ := by exact_mod_cast Nat.choose_pos hs₁d
    have hL_eq : L = 1 + Real.log (d₁.choose s₁ : ℝ) := by
      dsimp [L]; rw [Real.log_mul (Real.exp_pos 1).ne' hch_pos.ne', Real.log_exp]
    have hinv_s12 : ((s₁ : ℝ) * s₂)⁻¹ ≤ (s₁ : ℝ)⁻¹ := by
      rw [mul_inv, mul_comm (s₁ : ℝ)⁻¹]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hs₁p.le) (inv_le_one_of_one_le₀ hs₂1)
    have h1 : (s₁ : ℝ)⁻¹ * Real.log (1 + r) + ((s₁ : ℝ) * s₂)⁻¹ * L ≤
        (1 + (Real.log 2)⁻¹) * psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁ := by
      rw [hbeta_eq, hL_eq, mul_add, mul_one, ← psi_def]
      linarith
    exact h1.trans (by nlinarith [inv_nonneg.mpr hlog2.le])

private lemma div_mul_log_choose_le {s₁ s₂ d₁ d₂ : ℕ}
    (hlt : (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁) < 1) :
    (d₂ : ℝ) / ((s₁ : ℝ) * s₂ ^ 2) * Real.log (Real.exp 1 * d₁.choose s₁) ≤
      (Real.log 2)⁻¹ * (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let r : ℝ := (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁)
  have hr0 : 0 ≤ r := mul_nonneg (by positivity)
    (by
      rcases eq_or_ne (d₁.choose s₁) 0 with h0 | hne
      · simp [h0]
      · exact (Real.log_pos (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos)
          (le_mul_of_one_le_right (Real.exp_pos 1).le
            (by exact_mod_cast Nat.pos_of_ne_zero hne)))).le)
  have hr_log : r * Real.log 2 ≤ Real.log (1 + r) := by
    simpa [mul_one, show (1 + 1 : ℝ) = 2 by norm_num] using
      mul_log_one_add_le_log_one_add_mul (x := 1) zero_le_one hr0 hlt.le
  have hr_le : r ≤ (Real.log 2)⁻¹ * Real.log (1 + r) := by
    calc r = (Real.log 2)⁻¹ * (r * Real.log 2) := by field_simp [hlog2.ne']
      _ ≤ (Real.log 2)⁻¹ * Real.log (1 + r) :=
          mul_le_mul_of_nonneg_left hr_log (inv_nonneg.mpr hlog2.le)
  have hmul := mul_le_mul_of_nonneg_left hr_le (by positivity : 0 ≤ (s₁ : ℝ)⁻¹)
  have hbeta_nn : 0 ≤ beta s₂ s₁ d₂ d₁ := beta_nonneg _ _ _ _
  calc (d₂ : ℝ) / ((s₁ : ℝ) * s₂ ^ 2) * Real.log (Real.exp 1 * d₁.choose s₁)
      = (s₁ : ℝ)⁻¹ * r := by dsimp [r]; ring
    _ ≤ (s₁ : ℝ)⁻¹ * ((Real.log 2)⁻¹ * Real.log (1 + r)) := hmul
    _ = (Real.log 2)⁻¹ * psi s₁ s₂ d₁ d₂ := by rw [psi_def]; ring
    _ ≤ (Real.log 2)⁻¹ * (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hbeta_nn) (inv_nonneg.mpr hlog2.le)

/-- **Upper Bound on Risk of $\Delta^*$** (`prop_ub`, Proposition 1).
For any $\eta \in (0, 1)$, there exist constants $C, C_{h_1}, C_{h_1'}, C_{h_2}, C_{h_3}, C_{h_3'},
C_{h_4}, C_{h_4'} > 0$ depending only on $\eta$ such that whenever $\mu > 0$ and
$\mu^2 \ge C \cdot [(\psi_{12} + \psi_{21}) \land \phi_{12} \land \phi_{21}]$, the test
`deltaStar` implemented with these cutoffs has testing risk at most $\eta$. -/
theorem prop_ub {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C > (0 : ℝ), ∃ C_h₁ > (0 : ℝ), ∃ C_h₁' > (0 : ℝ), ∃ C_h₂ > (0 : ℝ),
      ∃ C_h₃ > (0 : ℝ), ∃ C_h₃' > (0 : ℝ), ∃ C_h₄ > (0 : ℝ), ∃ C_h₄' > (0 : ℝ),
      ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
        1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ → 0 < μ →
        C * mainRate s₁ s₂ d₁ d₂ ≤ μ ^ 2 →
        testRisk s₁ s₂ d₁ d₂ μ
          (deltaStar s₁ s₂ d₁ d₂ 2
            (C_h₁ * s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2))
            C_h₂
            (C_h₁' * s₁ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2))
            C_h₂
            (C_h₃ * (s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 *
                Real.log (Real.exp 1 * d₁.choose s₁)) +
              Real.log (Real.exp 1 * d₁.choose s₁)))
            (C_h₄ * √(Real.log (Real.exp 1 * d₁.choose s₁)))
            (C_h₃' * (s₁ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2 *
                Real.log (Real.exp 1 * d₂.choose s₂)) +
              Real.log (Real.exp 1 * d₂.choose s₂)))
            (C_h₄' * √(Real.log (Real.exp 1 * d₂.choose s₂)))) ≤ η := by
  obtain ⟨Cμ_lin, hCμ_lin, Ch_lin, hCh_lin, hlin⟩ := lem_linear_test hη0 hη1
  obtain ⟨Ch_ml₁, hCh_ml₁, Cμ_ml₁, hCμ_ml₁, hml₁⟩ := lem_maxlinear_test hη0 hη1
  obtain ⟨Ch_ml₂, hCh_ml₂, Cμ_ml₂, hCμ_ml₂, hml₂⟩ := lem_maxlinear_test₂ hη0 hη1
  obtain ⟨Cμ_tc₁, hCμ_tc₁, Ch_tc₁, hCh_tc₁, htc₁⟩ := lem_linear_trunc_test hη0 hη1 zero_lt_one
  obtain ⟨Cμ_tc₂, hCμ_tc₂, Ch_tc₂, hCh_tc₂, htc₂⟩ := lem_linear_trunc_test₂ hη0 hη1 zero_lt_one
  obtain ⟨Cμ_mt₁, hCμ_mt₁, Ch_mt₁, hCh_mt₁, hmt₁⟩ := lem_max_trunc_test hη0 hη1 zero_lt_one
  obtain ⟨Cμ_mt₂, hCμ_mt₂, Ch_mt₂, hCh_mt₂, hmt₂⟩ := lem_max_trunc_test₂ hη0 hη1 zero_lt_one
  obtain ⟨C_rate, hC_rate, hrate⟩ := lem_simplified_rate_for_UB
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K : ℝ := max (max (Cμ_lin / Real.log 2) (max Cμ_tc₁ Cμ_tc₂))
    (max (max (Cμ_ml₁ / Real.log 2) (Cμ_ml₂ / Real.log 2))
      (max (Cμ_mt₁ * (1 + (Real.log 2)⁻¹)) (Cμ_mt₂ * (1 + (Real.log 2)⁻¹))))
  have hK_pos : 0 < K := lt_of_lt_of_le (div_pos hCμ_lin hlog2)
    ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C_rate * K, mul_pos hC_rate hK_pos, Ch_tc₁, hCh_tc₁, Ch_tc₂, hCh_tc₂, Ch_lin, hCh_lin,
    Ch_mt₁, hCh_mt₁, Ch_mt₂, hCh_mt₂, Ch_ml₁, hCh_ml₁, Ch_ml₂, hCh_ml₂, ?_⟩
  intro s₁ s₂ d₁ d₂ μ hs₁ hs₁d hs₂ hs₂d hμ hcond
  have hub_le : K * ubRate s₁ s₂ d₁ d₂ ≤ μ ^ 2 := by
    calc K * ubRate s₁ s₂ d₁ d₂ ≤ K * (C_rate * mainRate s₁ s₂ d₁ d₂) :=
          mul_le_mul_of_nonneg_left (hrate hs₁ hs₁d hs₂ hs₂d) hK_pos.le
      _ = C_rate * K * mainRate s₁ s₂ d₁ d₂ := by ring
      _ ≤ μ ^ 2 := hcond
  have hlin_K : Cμ_lin / Real.log 2 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have htc₁_K : Cμ_tc₁ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have htc₂_K : Cμ_tc₂ ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hml₁_K : Cμ_ml₁ / Real.log 2 ≤ K :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hml₂_K : Cμ_ml₂ / Real.log 2 ≤ K :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hmt₁_K : Cμ_mt₁ * (1 + (Real.log 2)⁻¹) ≤ K :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hmt₂_K : Cμ_mt₂ * (1 + (Real.log 2)⁻¹) ≤ K :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  rw [deltaStar_def]
  split_ifs with h1 h2 h3
  · rw [deltaA_def]
    have hphi_le : K * phi s₁ s₂ d₁ d₂ ≤ μ ^ 2 := h1 ▸ hub_le
    have hphi_nn : 0 ≤ phi s₁ s₂ d₁ d₂ := phi_nonneg _ _ _ _
    split_ifs with hr
    · rw [← max_inv_log_one_add_one_eq_two]
      refine htc₁ hs₁ hs₁d hs₂ hs₂d hμ hr ?_
      calc Cμ_tc₁ * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2))
          = Cμ_tc₁ * phi s₁ s₂ d₁ d₂ := by rw [phi_def]
        _ ≤ K * phi s₁ s₂ d₁ d₂ := mul_le_mul_of_nonneg_right htc₁_K hphi_nn
        _ ≤ μ ^ 2 := hphi_le
    · push Not at hr
      refine hlin hs₁ hs₁d hs₂ hs₂d hμ ?_
      calc Cμ_lin * ((d₁ : ℝ) * d₂ / ((s₁ : ℝ) ^ 2 * s₂ ^ 2))
          ≤ Cμ_lin * ((Real.log 2)⁻¹ * phi s₁ s₂ d₁ d₂) :=
            mul_le_mul_of_nonneg_left (div_sq_le_inv_log_two_mul_phi hr) hCμ_lin.le
        _ = (Cμ_lin / Real.log 2) * phi s₁ s₂ d₁ d₂ := by ring
        _ ≤ K * phi s₁ s₂ d₁ d₂ := mul_le_mul_of_nonneg_right hlin_K hphi_nn
        _ ≤ μ ^ 2 := hphi_le
  · have hphi_le : K * phi s₂ s₁ d₂ d₁ ≤ μ ^ 2 := h2 ▸ hub_le
    have hphi_nn : 0 ≤ phi s₂ s₁ d₂ d₁ := phi_nonneg _ _ _ _
    have hb_eq : deltaB s₁ d₁ d₂ 2 (Ch_tc₂ * s₁ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2))
        Ch_lin = if 1 ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 then
          truncChiSqTest₂ (tauTruncChiSq₂ 2 s₁ d₁)
            (Ch_tc₂ * s₁ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2)) else linTest Ch_lin := by
      ext Y; rw [deltaB_apply]; split_ifs <;> rfl
    rw [hb_eq]
    split_ifs with hr
    · rw [← max_inv_log_one_add_one_eq_two]
      refine htc₂ hs₁ hs₁d hs₂ hs₂d hμ hr ?_
      calc Cμ_tc₂ * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2))
          = Cμ_tc₂ * phi s₂ s₁ d₂ d₁ := by rw [phi_def]
        _ ≤ K * phi s₂ s₁ d₂ d₁ := mul_le_mul_of_nonneg_right htc₂_K hphi_nn
        _ ≤ μ ^ 2 := hphi_le
    · push Not at hr
      rw [← testRisk_comp_transpose (linTest Ch_lin) (measurable_linTest Ch_lin)]
      have hlt_eq : (fun Y : Matrix (Fin d₂) (Fin d₁) ℝ ↦ linTest Ch_lin Yᵀ) =
          linTest Ch_lin := funext fun Y ↦ linTest_transpose Ch_lin Y
      rw [hlt_eq]
      refine hlin hs₂ hs₂d hs₁ hs₁d hμ ?_
      calc Cμ_lin * ((d₂ : ℝ) * d₁ / ((s₂ : ℝ) ^ 2 * s₁ ^ 2))
          ≤ Cμ_lin * ((Real.log 2)⁻¹ * phi s₂ s₁ d₂ d₁) :=
            mul_le_mul_of_nonneg_left (div_sq_le_inv_log_two_mul_phi hr) hCμ_lin.le
        _ = (Cμ_lin / Real.log 2) * phi s₂ s₁ d₂ d₁ := by ring
        _ ≤ K * phi s₂ s₁ d₂ d₁ := mul_le_mul_of_nonneg_right hlin_K hphi_nn
        _ ≤ μ ^ 2 := hphi_le
  · rw [deltaC_def]
    have hpb_le : K * (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁) ≤ μ ^ 2 := h3 ▸ hub_le
    have hpb_nn : 0 ≤ psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁ :=
      add_nonneg (psi_nonneg _ _ _ _) (beta_nonneg _ _ _ _)
    split_ifs with hr
    · rw [← max_inv_log_one_add_one_eq_two]
      refine hmt₁ hs₁ hs₁d hs₂ hs₂d hμ hr ?_
      calc Cμ_mt₁ * ((s₁ : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 *
                Real.log (Real.exp 1 * d₁.choose s₁)) +
              ((s₁ : ℝ) * s₂)⁻¹ * Real.log (Real.exp 1 * d₁.choose s₁))
          ≤ Cμ_mt₁ * ((1 + (Real.log 2)⁻¹) * (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁)) :=
            mul_le_mul_of_nonneg_left (psi_add_inv_mul_log_le hs₁ hs₁d hs₂ hs₂d hr) hCμ_mt₁.le
        _ = Cμ_mt₁ * (1 + (Real.log 2)⁻¹) * (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁) := by ring
        _ ≤ K * (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁) := mul_le_mul_of_nonneg_right hmt₁_K hpb_nn
        _ ≤ μ ^ 2 := hpb_le
    · push Not at hr
      refine hml₁ hs₁ hs₁d hs₂ hs₂d hμ ?_
      calc Cμ_ml₁ * ((d₂ : ℝ) / ((s₁ : ℝ) * s₂ ^ 2) * Real.log (Real.exp 1 * d₁.choose s₁))
          ≤ Cμ_ml₁ * ((Real.log 2)⁻¹ * (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁)) :=
            mul_le_mul_of_nonneg_left (div_mul_log_choose_le hr) hCμ_ml₁.le
        _ = (Cμ_ml₁ / Real.log 2) * (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁) := by ring
        _ ≤ K * (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁) := mul_le_mul_of_nonneg_right hml₁_K hpb_nn
        _ ≤ μ ^ 2 := hpb_le
  · have h4 := ubRate_eq_of_ne s₁ s₂ d₁ d₂ h1 h2 h3
    have hpb_le : K * (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂) ≤ μ ^ 2 := h4 ▸ hub_le
    have hpb_nn : 0 ≤ psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂ :=
      add_nonneg (psi_nonneg _ _ _ _) (beta_nonneg _ _ _ _)
    have hd_eq : deltaD s₁ s₂ d₁ d₂ 2
        (Ch_mt₂ * (s₁ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2 *
            Real.log (Real.exp 1 * d₂.choose s₂)) + Real.log (Real.exp 1 * d₂.choose s₂)))
        (Ch_ml₂ * √(Real.log (Real.exp 1 * d₂.choose s₂))) =
        if 1 ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂) then
          maxTruncChiSqTest₂ s₂ (tauMaxTruncChiSq₂ 2 s₁ s₂ d₁ d₂)
            (Ch_mt₂ * (s₁ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2 *
                Real.log (Real.exp 1 * d₂.choose s₂)) + Real.log (Real.exp 1 * d₂.choose s₂)))
        else maxLinTest₂ s₂ (Ch_ml₂ * √(Real.log (Real.exp 1 * d₂.choose s₂))) := by
      ext Y; rw [deltaD_apply]; split_ifs <;> rfl
    rw [hd_eq]
    split_ifs with hr
    · rw [← max_inv_log_one_add_one_eq_two]
      refine hmt₂ hs₁ hs₁d hs₂ hs₂d hμ hr ?_
      calc Cμ_mt₂ * ((s₂ : ℝ)⁻¹ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2 *
                Real.log (Real.exp 1 * d₂.choose s₂)) +
              ((s₂ : ℝ) * s₁)⁻¹ * Real.log (Real.exp 1 * d₂.choose s₂))
          ≤ Cμ_mt₂ * ((1 + (Real.log 2)⁻¹) * (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂)) :=
            mul_le_mul_of_nonneg_left (psi_add_inv_mul_log_le hs₂ hs₂d hs₁ hs₁d hr) hCμ_mt₂.le
        _ = Cμ_mt₂ * (1 + (Real.log 2)⁻¹) * (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂) := by ring
        _ ≤ K * (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂) := mul_le_mul_of_nonneg_right hmt₂_K hpb_nn
        _ ≤ μ ^ 2 := hpb_le
    · push Not at hr
      refine hml₂ hs₁ hs₁d hs₂ hs₂d hμ ?_
      calc Cμ_ml₂ * ((d₁ : ℝ) / ((s₂ : ℝ) * s₁ ^ 2) * Real.log (Real.exp 1 * d₂.choose s₂))
          ≤ Cμ_ml₂ * ((Real.log 2)⁻¹ * (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂)) :=
            mul_le_mul_of_nonneg_left (div_mul_log_choose_le hr) hCμ_ml₂.le
        _ = (Cμ_ml₂ / Real.log 2) * (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂) := by ring
        _ ≤ K * (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂) := mul_le_mul_of_nonneg_right hml₂_K hpb_nn
        _ ≤ μ ^ 2 := hpb_le

/-- **Main Minimax Characterization Theorem** (`thm_main`, Theorem 1).
For any $\eta \in (0, 1)$:
1. There exists $c > 0$ depending only on $\eta$ such that
   $c \cdot R(s_1, s_2, d_1, d_2) \le (\mu^*)^2$ for all $1 \le s_i \le d_i$.
2. There exist $C' > 0$ and cutoff constants $C_{h_1}, \dots, C_{h_4'} > 0$ depending only on
   $\eta$ such that whenever $\mu > 0$ satisfies $C' \cdot R(s_1, s_2, d_1, d_2) \le \mu^2$,
   $\mathcal{R}(\Delta^*, \mu) \le \eta$, and consequently $(\mu^*)^2 \le C' \cdot R(s_1, s_2,
   d_1, d_2)$. -/
theorem thm_main {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    (∃ c > (0 : ℝ), ∀ {s₁ s₂ d₁ d₂ : ℕ},
      1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ →
      c * mainRate s₁ s₂ d₁ d₂ ≤ minimaxSep η s₁ s₂ d₁ d₂ ^ 2) ∧
    (∃ C' > (0 : ℝ), ∃ C_h₁ > (0 : ℝ), ∃ C_h₁' > (0 : ℝ), ∃ C_h₂ > (0 : ℝ),
      ∃ C_h₃ > (0 : ℝ), ∃ C_h₃' > (0 : ℝ), ∃ C_h₄ > (0 : ℝ), ∃ C_h₄' > (0 : ℝ),
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ →
        (∀ {μ : ℝ}, 0 < μ → C' * mainRate s₁ s₂ d₁ d₂ ≤ μ ^ 2 →
          testRisk s₁ s₂ d₁ d₂ μ
            (deltaStar s₁ s₂ d₁ d₂ 2
              (C_h₁ * s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2))
              C_h₂
              (C_h₁' * s₁ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2))
              C_h₂
              (C_h₃ * (s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 *
                  Real.log (Real.exp 1 * d₁.choose s₁)) +
                Real.log (Real.exp 1 * d₁.choose s₁)))
              (C_h₄ * √(Real.log (Real.exp 1 * d₁.choose s₁)))
              (C_h₃' * (s₁ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2 *
                  Real.log (Real.exp 1 * d₂.choose s₂)) +
                Real.log (Real.exp 1 * d₂.choose s₂)))
              (C_h₄' * √(Real.log (Real.exp 1 * d₂.choose s₂)))) ≤ η) ∧
        minimaxSep η s₁ s₂ d₁ d₂ ^ 2 ≤ C' * mainRate s₁ s₂ d₁ d₂) := by
  obtain ⟨C', hC', C_h₁, hCh₁, C_h₁', hCh₁', C_h₂, hCh₂, C_h₃, hCh₃, C_h₃', hCh₃',
    C_h₄, hCh₄, C_h₄', hCh₄', hub⟩ := prop_ub (by linarith : 0 < η / 2) (by linarith : η / 2 < 1)
  obtain ⟨c, hc0, hlb⟩ := minimaxRisk_lower_bound hη1
  have hpart2 : ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ →
      (∀ {μ : ℝ}, 0 < μ → C' * mainRate s₁ s₂ d₁ d₂ ≤ μ ^ 2 →
        testRisk s₁ s₂ d₁ d₂ μ
          (deltaStar s₁ s₂ d₁ d₂ 2
            (C_h₁ * s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2))
            C_h₂
            (C_h₁' * s₁ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2))
            C_h₂
            (C_h₃ * (s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 *
                Real.log (Real.exp 1 * d₁.choose s₁)) +
              Real.log (Real.exp 1 * d₁.choose s₁)))
            (C_h₄ * √(Real.log (Real.exp 1 * d₁.choose s₁)))
            (C_h₃' * (s₁ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2 *
                Real.log (Real.exp 1 * d₂.choose s₂)) +
              Real.log (Real.exp 1 * d₂.choose s₂)))
            (C_h₄' * √(Real.log (Real.exp 1 * d₂.choose s₂)))) ≤ η) ∧
      minimaxSep η s₁ s₂ d₁ d₂ ^ 2 ≤ C' * mainRate s₁ s₂ d₁ d₂ := by
    intro s₁ s₂ d₁ d₂ hs₁ hs₁d hs₂ hs₂d
    let Δ := deltaStar s₁ s₂ d₁ d₂ 2
      (C_h₁ * s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2))
      C_h₂
      (C_h₁' * s₁ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2))
      C_h₂
      (C_h₃ * (s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 *
          Real.log (Real.exp 1 * d₁.choose s₁)) +
        Real.log (Real.exp 1 * d₁.choose s₁)))
      (C_h₄ * √(Real.log (Real.exp 1 * d₁.choose s₁)))
      (C_h₃' * (s₁ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2 *
          Real.log (Real.exp 1 * d₂.choose s₂)) +
        Real.log (Real.exp 1 * d₂.choose s₂)))
      (C_h₄' * √(Real.log (Real.exp 1 * d₂.choose s₂)))
    have hrisk : ∀ {μ : ℝ}, 0 < μ → C' * mainRate s₁ s₂ d₁ d₂ ≤ μ ^ 2 →
        testRisk s₁ s₂ d₁ d₂ μ Δ ≤ η / 2 := fun hμ hcond ↦
      hub hs₁ hs₁d hs₂ hs₂d hμ hcond
    refine ⟨fun hμ hcond ↦ (hrisk hμ hcond).trans (by linarith), ?_⟩
    have hRnn : 0 ≤ C' * mainRate s₁ s₂ d₁ d₂ :=
      mul_nonneg hC'.le (mainRate_nonneg s₁ s₂ d₁ d₂)
    have hsep_le : minimaxSep η s₁ s₂ d₁ d₂ ≤ √(C' * mainRate s₁ s₂ d₁ d₂) := by
      refine minimaxSep_le_of_forall_gt (Real.sqrt_nonneg _) fun μ hμ ↦ ?_
      have hμ0 : 0 < μ := lt_of_le_of_lt (Real.sqrt_nonneg _) hμ
      have hμsq : C' * mainRate s₁ s₂ d₁ d₂ ≤ μ ^ 2 := by
        calc C' * mainRate s₁ s₂ d₁ d₂ = (√(C' * mainRate s₁ s₂ d₁ d₂)) ^ 2 :=
              (Real.sq_sqrt hRnn).symm
          _ ≤ μ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hμ.le 2
      have hm := minimaxRisk_le_testRisk (s₁ := s₁) (s₂ := s₂) (d₁ := d₁) (d₂ := d₂) (μ := μ)
        (show IsBinaryTest Δ from isBinaryTest_deltaStar _ _ _ _ _ _ _ _ _ _ _ _ _)
      exact (hm.trans (hrisk hμ0 hμsq)).trans_lt (by linarith)
    calc minimaxSep η s₁ s₂ d₁ d₂ ^ 2 ≤ (√(C' * mainRate s₁ s₂ d₁ d₂)) ^ 2 :=
          pow_le_pow_left₀ (minimaxSep_nonneg _ _ _ _ _) hsep_le 2
      _ = C' * mainRate s₁ s₂ d₁ d₂ := Real.sq_sqrt hRnn
  refine ⟨⟨c, hc0, ?_⟩, ⟨C', hC', C_h₁, hCh₁, C_h₁', hCh₁', C_h₂, hCh₂, C_h₃, hCh₃, C_h₃', hCh₃',
    C_h₄, hCh₄, C_h₄', hCh₄', hpart2⟩⟩
  intro s₁ s₂ d₁ d₂ hs₁ hs₁d hs₂ hs₂d
  have hRnn : 0 ≤ C' * mainRate s₁ s₂ d₁ d₂ := mul_nonneg hC'.le (mainRate_nonneg _ _ _ _)
  have hne : ({μ : ℝ | 0 < μ ∧ minimaxRisk s₁ s₂ d₁ d₂ μ < η}).Nonempty := by
    let μ₀ : ℝ := √(C' * mainRate s₁ s₂ d₁ d₂) + 1
    have hμ₀ : 0 < μ₀ := by positivity
    have hμ₀_sq : C' * mainRate s₁ s₂ d₁ d₂ ≤ μ₀ ^ 2 := by
      have h1 : √(C' * mainRate s₁ s₂ d₁ d₂) ≤ μ₀ := by dsimp [μ₀]; linarith
      calc C' * mainRate s₁ s₂ d₁ d₂ = (√(C' * mainRate s₁ s₂ d₁ d₂)) ^ 2 :=
            (Real.sq_sqrt hRnn).symm
        _ ≤ μ₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    let Δ := deltaStar s₁ s₂ d₁ d₂ 2
      (C_h₁ * s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2))
      C_h₂
      (C_h₁' * s₁ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2))
      C_h₂
      (C_h₃ * (s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 *
          Real.log (Real.exp 1 * d₁.choose s₁)) +
        Real.log (Real.exp 1 * d₁.choose s₁)))
      (C_h₄ * √(Real.log (Real.exp 1 * d₁.choose s₁)))
      (C_h₃' * (s₁ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2 *
          Real.log (Real.exp 1 * d₂.choose s₂)) +
        Real.log (Real.exp 1 * d₂.choose s₂)))
      (C_h₄' * √(Real.log (Real.exp 1 * d₂.choose s₂)))
    have hm := minimaxRisk_le_testRisk (s₁ := s₁) (s₂ := s₂) (d₁ := d₁) (d₂ := d₂) (μ := μ₀)
      (show IsBinaryTest Δ from isBinaryTest_deltaStar _ _ _ _ _ _ _ _ _ _ _ _ _)
    exact ⟨μ₀, hμ₀, (hm.trans (hub hs₁ hs₁d hs₂ hs₂d hμ₀ hμ₀_sq)).trans_lt (by linarith)⟩
  have hcrnn : 0 ≤ c * mainRate s₁ s₂ d₁ d₂ := mul_nonneg hc0.le (mainRate_nonneg _ _ _ _)
  have hsep_ge : √(c * mainRate s₁ s₂ d₁ d₂) ≤ minimaxSep η s₁ s₂ d₁ d₂ := by
    refine le_minimaxSep_of_le_minimaxRisk hne fun μ hμ0 hlt ↦ ?_
    have hμsq : μ ^ 2 ≤ c * mainRate s₁ s₂ d₁ d₂ := by
      calc μ ^ 2 ≤ (√(c * mainRate s₁ s₂ d₁ d₂)) ^ 2 := pow_le_pow_left₀ hμ0.le hlt.le 2
        _ = c * mainRate s₁ s₂ d₁ d₂ := Real.sq_sqrt hcrnn
    exact hlb hs₁ hs₁d hs₂ hs₂d hμsq
  calc c * mainRate s₁ s₂ d₁ d₂ = (√(c * mainRate s₁ s₂ d₁ d₂)) ^ 2 := (Real.sq_sqrt hcrnn).symm
    _ ≤ minimaxSep η s₁ s₂ d₁ d₂ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsep_ge 2

/-- Two-sided non-asymptotic rate characterization `c * mainRate ≤ minimaxSep^2 ≤ C' * mainRate`
for `1 ≤ sᵢ ≤ dᵢ` (`\eqref{eq_our_rate}`). -/
theorem minimaxSep_sq_bounds {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ c > (0 : ℝ), ∃ C' > (0 : ℝ), ∀ {s₁ s₂ d₁ d₂ : ℕ},
      1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ →
      c * mainRate s₁ s₂ d₁ d₂ ≤ minimaxSep η s₁ s₂ d₁ d₂ ^ 2 ∧
        minimaxSep η s₁ s₂ d₁ d₂ ^ 2 ≤ C' * mainRate s₁ s₂ d₁ d₂ := by
  obtain ⟨⟨c, hc0, h1⟩, ⟨C', hC', _, _, _, _, _, _, _, _, _, _, _, _, _, _, h2⟩⟩ :=
    thm_main hη0 hη1
  exact ⟨c, hc0, C', hC', fun hs₁ hs₁d hs₂ hs₂d ↦
    ⟨h1 hs₁ hs₁d hs₂ hs₂d, (h2 hs₁ hs₁d hs₂ hs₂d).2⟩⟩

end Papers.arxiv_2605_09569

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis N. Páez-Chala, Alfred Peris,
   "Frequency Structure of AMM Liquidity Pools: A Multiresolution Analysis of Regime
   Transitions", arXiv:2610.29485, https://arxiv.org/abs/2610.29485. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29485.Prerequisites.Probability.MarkovChain.HamiltonFilter

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-State Markov Regime-Switching Model and Hamilton Filter (Section 4.5 and Section 7.4)

Formalization under standard Lean axioms of the two-state Gaussian Markov regime-switching model,
Hamilton filter recursion, turbulent-day classification, and 10-day isolated turbulence onset
criterion from Section 4.5 and Section 7.4 of Dennis N. Páez-Chala and Alfred Peris, *"Frequency
Structure of AMM Liquidity Pools: A Multiresolution Analysis of Regime Transitions"*
(`arXiv:2610.29485`):

1. **Daily Log Returns and Standardization**: `dailyLogReturn` ($r_d = \log(P_d) - \log(P_{d-1})$)
   and `standardizedReturn` ($z_d = (r_d - \overline{r}) / s_r$).
2. **Higher-Variance Regime Identification and Hamilton Filter**: `turbulentRegime` and
   `calmRegime` on `ProbabilityTheory.RegimeSwitchingChain`, filtered regime probability
   `filteredStateProb` with nonnegativity, simplex normalization, and strict prefix causality
   (`filteredStateProb_causal`).
3. **Turbulent Days and Isolated Onsets**: `isTurbulentDay`, `isTurbulenceOnset`,
   `isIsolatedTurbulenceOnset`, innovation-magnitude monotonicity (`isTurbulentDay_mono_of_abs_le`),
   calm/turbulent propagation lemmas for `ProbabilityTheory.benchmarkChain`, and a 12-day isolated
   onset witness (`exists_isolated_turbulence_onset_witness`).

## Main declarations

- `Papers.arxiv_2610_29485.dailyLogReturn`, `Papers.arxiv_2610_29485.dailyLogReturn_eq_log_div`,
  `Papers.arxiv_2610_29485.standardizedReturn`.
- `Papers.arxiv_2610_29485.turbulentRegime`, `Papers.arxiv_2610_29485.calmRegime`,
  `Papers.arxiv_2610_29485.filteredStateProb`,
  `Papers.arxiv_2610_29485.filteredStateProb_nonneg`,
  `Papers.arxiv_2610_29485.sum_filteredStateProb_eq_one`,
  `Papers.arxiv_2610_29485.filteredStateProb_le_one`,
  `Papers.arxiv_2610_29485.filteredStateProb_causal`.
- `Papers.arxiv_2610_29485.isTurbulentDay`, `Papers.arxiv_2610_29485.isTurbulenceOnset`,
  `Papers.arxiv_2610_29485.isIsolatedTurbulenceOnset`,
  `Papers.arxiv_2610_29485.isTurbulentDay_mono_of_abs_le`,
  `Papers.arxiv_2610_29485.benchmarkChain_calm_of_zero_prefix`,
  `Papers.arxiv_2610_29485.benchmarkChain_turbulent_of_shock_succ`,
  `Papers.arxiv_2610_29485.exists_isolated_turbulence_onset_witness`.

## Source correspondence

From `AMM_MRA.tex`:
- Section 4.5: `dailyLogReturn`, `standardizedReturn`,
  `turbulentRegime`, `calmRegime`, `filteredStateProb`, `isTurbulentDay`,
  `isTurbulentDay_mono_of_abs_le`.
- Section 7.4 (10-day separation rule for isolated turbulence onsets): `isTurbulenceOnset`,
  `isIsolatedTurbulenceOnset`, `exists_isolated_turbulence_onset_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29485

section MarkovRegimeModel

/-- Daily logarithmic return `r_d = log(P_d) - log(P_{d-1})` of a closing price series
`P : ℕ → ℝ`. -/
noncomputable def dailyLogReturn (P : ℕ → ℝ) (d : ℕ) : ℝ :=
  Real.log (P d) - Real.log (P (d - 1))

/-- Definitional unfolding of `dailyLogReturn`. -/
theorem dailyLogReturn_def (P : ℕ → ℝ) (d : ℕ) :
    dailyLogReturn P d = Real.log (P d) - Real.log (P (d - 1)) := by rfl

/-- At `d = 0`, `dailyLogReturn P 0` vanishes identically. -/
@[simp]
theorem dailyLogReturn_zero (P : ℕ → ℝ) :
    dailyLogReturn P 0 = 0 := by
  simp [dailyLogReturn_def]

/-- On any constant price series `fun _ ↦ c`, `dailyLogReturn` vanishes identically. -/
@[simp]
theorem dailyLogReturn_const (c : ℝ) (d : ℕ) :
    dailyLogReturn (fun _ ↦ c) d = 0 := by
  simp [dailyLogReturn_def]

/-- When `0 < P (d - 1)` and `0 < P d`, `dailyLogReturn P d` equals `Real.log (P d / P (d - 1))`.
-/
theorem dailyLogReturn_eq_log_div {P : ℕ → ℝ} {d : ℕ}
    (hd1 : 0 < P (d - 1)) (hd : 0 < P d) :
    dailyLogReturn P d = Real.log (P d / P (d - 1)) := by
  rw [dailyLogReturn_def, Real.log_div hd.ne' hd1.ne']

/-- Standardized daily return `z_d = (r_d - rBar) / sr` with location `rBar` and scale `sr`. -/
noncomputable def standardizedReturn (r : ℕ → ℝ) (rBar sr : ℝ) (d : ℕ) : ℝ :=
  (r d - rBar) / sr

/-- Definitional unfolding of `standardizedReturn`. -/
theorem standardizedReturn_def (r : ℕ → ℝ) (rBar sr : ℝ) (d : ℕ) :
    standardizedReturn r rBar sr d = (r d - rBar) / sr := by rfl

/-- When `sr = 0`, `standardizedReturn r rBar 0 d` vanishes by division totalization. -/
@[simp]
theorem standardizedReturn_zero_std (r : ℕ → ℝ) (rBar : ℝ) (d : ℕ) :
    standardizedReturn r rBar 0 d = 0 := by
  simp [standardizedReturn_def]

/-- When `sr = 1`, `standardizedReturn r rBar 1 d` equals `r d - rBar`. -/
@[simp]
theorem standardizedReturn_one (r : ℕ → ℝ) (rBar : ℝ) (d : ℕ) :
    standardizedReturn r rBar 1 d = r d - rBar := by
  simp [standardizedReturn_def]

/-- Turbulent (higher-variance) regime `i_turb = argmax_{i ∈ {0, 1}} σ_i^2` of a two-state
Gaussian Markov regime-switching chain `m`. -/
noncomputable def turbulentRegime (m : ProbabilityTheory.RegimeSwitchingChain) : Bool :=
  ProbabilityTheory.turbulentState m

/-- Definitional unfolding of `turbulentRegime`. -/
theorem turbulentRegime_def (m : ProbabilityTheory.RegimeSwitchingChain) :
    turbulentRegime m = ProbabilityTheory.turbulentState m := by rfl

/-- Simplification of `turbulentRegime m` to `ProbabilityTheory.turbulentState m`. -/
@[simp]
theorem turbulentRegime_eq (m : ProbabilityTheory.RegimeSwitchingChain) :
    turbulentRegime m = ProbabilityTheory.turbulentState m := by rfl

/-- Calm (lower-variance) regime of a two-state Gaussian Markov regime-switching chain `m`. -/
noncomputable def calmRegime (m : ProbabilityTheory.RegimeSwitchingChain) : Bool :=
  ProbabilityTheory.calmState m

/-- Definitional unfolding of `calmRegime`. -/
theorem calmRegime_def (m : ProbabilityTheory.RegimeSwitchingChain) :
    calmRegime m = ProbabilityTheory.calmState m := by rfl

/-- Simplification of `calmRegime m` to `ProbabilityTheory.calmState m`. -/
@[simp]
theorem calmRegime_eq (m : ProbabilityTheory.RegimeSwitchingChain) :
    calmRegime m = ProbabilityTheory.calmState m := by rfl

/-- Hamilton filtered regime probability `P(S_d = i | F_d)` on day `d` starting from initial
state distribution `ξ₀` under standardized return sequence `z`. -/
noncomputable def filteredStateProb (m : ProbabilityTheory.RegimeSwitchingChain)
    (ξ₀ : Bool → ℝ) (z : ℕ → ℝ) (d : ℕ) (i : Bool) : ℝ :=
  ProbabilityTheory.hamiltonFilteredProb m ξ₀ z d i

/-- Definitional unfolding of `filteredStateProb`. -/
theorem filteredStateProb_def (m : ProbabilityTheory.RegimeSwitchingChain)
    (ξ₀ : Bool → ℝ) (z : ℕ → ℝ) (d : ℕ) (i : Bool) :
    filteredStateProb m ξ₀ z d i = ProbabilityTheory.hamiltonFilteredProb m ξ₀ z d i := by rfl

/-- At `d = 0`, `filteredStateProb m ξ₀ z 0` equals the initial prior `ξ₀`. -/
@[simp]
theorem filteredStateProb_zero (m : ProbabilityTheory.RegimeSwitchingChain)
    (ξ₀ : Bool → ℝ) (z : ℕ → ℝ) :
    filteredStateProb m ξ₀ z 0 = ξ₀ := by
  ext i
  rw [filteredStateProb_def, ProbabilityTheory.hamiltonFilteredProb_zero]

/-- Recursive step `d + 1` of `filteredStateProb` via `ProbabilityTheory.hamiltonFilterStep`. -/
@[simp]
theorem filteredStateProb_succ (m : ProbabilityTheory.RegimeSwitchingChain)
    (ξ₀ : Bool → ℝ) (z : ℕ → ℝ) (d : ℕ) :
    filteredStateProb m ξ₀ z (d + 1) =
      ProbabilityTheory.hamiltonFilterStep m (filteredStateProb m ξ₀ z d) (z (d + 1)) := by
  ext i
  rw [filteredStateProb_def, ProbabilityTheory.hamiltonFilteredProb_succ]
  rfl

/-- Pointwise nonnegativity of `filteredStateProb` for any nonnegative initial distribution `ξ₀`.
-/
theorem filteredStateProb_nonneg (m : ProbabilityTheory.RegimeSwitchingChain)
    {ξ₀ : Bool → ℝ} (hξ₀ : ∀ i, 0 ≤ ξ₀ i) (z : ℕ → ℝ) (d : ℕ) (i : Bool) :
    0 ≤ filteredStateProb m ξ₀ z d i :=
  ProbabilityTheory.hamiltonFilteredProb_nonneg m hξ₀ z d i

/-- Simplex sum normalization `∑ i : Bool, filteredStateProb m ξ₀ z d i = 1` for any simplex
initial distribution `ξ₀`. -/
theorem sum_filteredStateProb_eq_one (m : ProbabilityTheory.RegimeSwitchingChain)
    {ξ₀ : Bool → ℝ} (hξ₀ : ∀ i, 0 ≤ ξ₀ i) (hsum : (∑ i : Bool, ξ₀ i) = 1)
    (z : ℕ → ℝ) (d : ℕ) :
    (∑ i : Bool, filteredStateProb m ξ₀ z d i) = 1 :=
  ProbabilityTheory.sum_hamiltonFilteredProb_eq_one m hξ₀ hsum z d

/-- Upper bound `filteredStateProb m ξ₀ z d i ≤ 1` for any simplex initial distribution `ξ₀`. -/
theorem filteredStateProb_le_one (m : ProbabilityTheory.RegimeSwitchingChain)
    {ξ₀ : Bool → ℝ} (hξ₀ : ∀ i, 0 ≤ ξ₀ i) (hsum : (∑ i : Bool, ξ₀ i) = 1)
    (z : ℕ → ℝ) (d : ℕ) (i : Bool) :
    filteredStateProb m ξ₀ z d i ≤ 1 :=
  ProbabilityTheory.hamiltonFilteredProb_le_one m hξ₀ hsum z d i

/-- Strict prefix causality of `filteredStateProb`: the filtered state distribution on day `d`
depends only on `ξ₀` and `z 1, ..., z d`. -/
theorem filteredStateProb_causal (m : ProbabilityTheory.RegimeSwitchingChain) (ξ₀ : Bool → ℝ)
    {z₁ z₂ : ℕ → ℝ} (d : ℕ) (hz : ∀ k : ℕ, 1 ≤ k → k ≤ d → z₁ k = z₂ k) :
    filteredStateProb m ξ₀ z₁ d = filteredStateProb m ξ₀ z₂ d := by
  ext i
  rw [filteredStateProb_def, filteredStateProb_def,
    ProbabilityTheory.hamiltonFilteredProb_congr_prefix m ξ₀ d hz]

/-- Operational classification of day `d` as turbulent:
`P(S_d = i_turb | F_d) > 0.5`. -/
def isTurbulentDay (m : ProbabilityTheory.RegimeSwitchingChain)
    (ξ₀ : Bool → ℝ) (z : ℕ → ℝ) (d : ℕ) : Prop :=
  (1 / 2 : ℝ) < filteredStateProb m ξ₀ z d (ProbabilityTheory.turbulentState m)

/-- Definitional unfolding of `isTurbulentDay`. -/
theorem isTurbulentDay_def (m : ProbabilityTheory.RegimeSwitchingChain)
    (ξ₀ : Bool → ℝ) (z : ℕ → ℝ) (d : ℕ) :
    isTurbulentDay m ξ₀ z d =
      ((1 / 2 : ℝ) < filteredStateProb m ξ₀ z d (ProbabilityTheory.turbulentState m)) := by rfl

/-- Characterization of `isTurbulentDay`. -/
theorem isTurbulentDay_iff (m : ProbabilityTheory.RegimeSwitchingChain)
    (ξ₀ : Bool → ℝ) (z : ℕ → ℝ) (d : ℕ) :
    isTurbulentDay m ξ₀ z d ↔
      (1 / 2 : ℝ) < filteredStateProb m ξ₀ z d (ProbabilityTheory.turbulentState m) :=
  Iff.rfl

/-- Turbulence episode onset on day `d`: `1 ≤ d`, day `d - 1` is calm (`¬ isTurbulentDay`), and
day `d` is turbulent (`isTurbulentDay`). -/
def isTurbulenceOnset (m : ProbabilityTheory.RegimeSwitchingChain)
    (ξ₀ : Bool → ℝ) (z : ℕ → ℝ) (d : ℕ) : Prop :=
  1 ≤ d ∧ ¬ isTurbulentDay m ξ₀ z (d - 1) ∧ isTurbulentDay m ξ₀ z d

/-- Definitional unfolding of `isTurbulenceOnset`. -/
theorem isTurbulenceOnset_def (m : ProbabilityTheory.RegimeSwitchingChain)
    (ξ₀ : Bool → ℝ) (z : ℕ → ℝ) (d : ℕ) :
    isTurbulenceOnset m ξ₀ z d =
      (1 ≤ d ∧ ¬ isTurbulentDay m ξ₀ z (d - 1) ∧ isTurbulentDay m ξ₀ z d) := by rfl

/-- Characterization of `isTurbulenceOnset`. -/
theorem isTurbulenceOnset_iff (m : ProbabilityTheory.RegimeSwitchingChain)
    (ξ₀ : Bool → ℝ) (z : ℕ → ℝ) (d : ℕ) :
    isTurbulenceOnset m ξ₀ z d ↔
      1 ≤ d ∧ ¬ isTurbulentDay m ξ₀ z (d - 1) ∧ isTurbulentDay m ξ₀ z d :=
  Iff.rfl

/-- Day `0` cannot be a turbulence onset. -/
@[simp]
theorem isTurbulenceOnset_zero (m : ProbabilityTheory.RegimeSwitchingChain)
    (ξ₀ : Bool → ℝ) (z : ℕ → ℝ) :
    ¬ isTurbulenceOnset m ξ₀ z 0 := by
  rw [isTurbulenceOnset_iff]
  omega

/-- Isolated turbulence onset on day `d` (Section 7.4): a turbulence onset on day `d` such that
no other turbulence onset occurred during the preceding ten days `d - 10, ..., d - 1`. -/
def isIsolatedTurbulenceOnset (m : ProbabilityTheory.RegimeSwitchingChain)
    (ξ₀ : Bool → ℝ) (z : ℕ → ℝ) (d : ℕ) : Prop :=
  isTurbulenceOnset m ξ₀ z d ∧
    ∀ k ∈ Finset.Icc 1 10, k ≤ d → ¬ isTurbulenceOnset m ξ₀ z (d - k)

/-- Definitional unfolding of `isIsolatedTurbulenceOnset`. -/
theorem isIsolatedTurbulenceOnset_def (m : ProbabilityTheory.RegimeSwitchingChain)
    (ξ₀ : Bool → ℝ) (z : ℕ → ℝ) (d : ℕ) :
    isIsolatedTurbulenceOnset m ξ₀ z d =
      (isTurbulenceOnset m ξ₀ z d ∧
        ∀ k ∈ Finset.Icc 1 10, k ≤ d → ¬ isTurbulenceOnset m ξ₀ z (d - k)) := by rfl

/-- Characterization of `isIsolatedTurbulenceOnset`. -/
theorem isIsolatedTurbulenceOnset_iff (m : ProbabilityTheory.RegimeSwitchingChain)
    (ξ₀ : Bool → ℝ) (z : ℕ → ℝ) (d : ℕ) :
    isIsolatedTurbulenceOnset m ξ₀ z d ↔
      isTurbulenceOnset m ξ₀ z d ∧
        ∀ k ∈ Finset.Icc 1 10, k ≤ d → ¬ isTurbulenceOnset m ξ₀ z (d - k) :=
  Iff.rfl

/-- Day `0` cannot be an isolated turbulence onset. -/
@[simp]
theorem isIsolatedTurbulenceOnset_zero (m : ProbabilityTheory.RegimeSwitchingChain)
    (ξ₀ : Bool → ℝ) (z : ℕ → ℝ) :
    ¬ isIsolatedTurbulenceOnset m ξ₀ z 0 := by
  rw [isIsolatedTurbulenceOnset_iff]
  rintro ⟨h0, _⟩
  exact isTurbulenceOnset_zero m ξ₀ z h0

private lemma hamiltonPredProb_pos_of_interior (m : ProbabilityTheory.RegimeSwitchingChain)
    (hstay0 : 0 < m.stayProb false) (hstay1 : 0 < m.stayProb true)
    (hlt0 : m.stayProb false < 1) (hlt1 : m.stayProb true < 1)
    {ξ : Bool → ℝ} (hξ : ∀ i, 0 ≤ ξ i) (hsum : (∑ i : Bool, ξ i) = 1) (j : Bool) :
    0 < ProbabilityTheory.hamiltonPredProb m ξ j := by
  have htrans : ∀ a b : Bool, 0 < ProbabilityTheory.transProb m a b := by
    intro a b
    cases a <;> cases b <;> simp <;> linarith
  have hsum' : ξ false + ξ true = 1 := by
    simpa [Fintype.sum_bool, add_comm] using hsum
  by_cases hf : 0 < ξ false
  · rw [ProbabilityTheory.hamiltonPredProb_def, Fintype.sum_bool]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (ProbabilityTheory.transProb_nonneg m true j) (hξ true))
      (mul_pos (htrans false j) hf)
  · have hf0 : ξ false ≤ 0 := le_of_not_gt hf
    have ht : 0 < ξ true := by linarith
    rw [ProbabilityTheory.hamiltonPredProb_def, Fintype.sum_bool]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (htrans true j) ht)
      (mul_nonneg (ProbabilityTheory.transProb_nonneg m false j) (hξ false))

/-- Monotonicity of turbulent-day classification under larger standardized innovation magnitude:
for an ergodic two-state chain with
`m.std (ProbabilityTheory.calmState m) < m.std (ProbabilityTheory.turbulentState m)` and interior
persistence probabilities `m.stayProb s ∈ (0, 1)`, if `z` and `z'` share the same history up to
`d - 1`, day `d` is turbulent under `z`, and `|z d - m.mean| ≤ |z' d - m.mean|`, then day `d` is
also turbulent under `z'`. -/
theorem isTurbulentDay_mono_of_abs_le (m : ProbabilityTheory.RegimeSwitchingChain)
    (hstd : m.std (ProbabilityTheory.calmState m) < m.std (ProbabilityTheory.turbulentState m))
    (hstay0 : 0 < m.stayProb false) (hstay1 : 0 < m.stayProb true)
    (hlt0 : m.stayProb false < 1) (hlt1 : m.stayProb true < 1)
    {ξ₀ : Bool → ℝ} (hξ₀ : ∀ i, 0 ≤ ξ₀ i) (hsum : (∑ i : Bool, ξ₀ i) = 1)
    {z z' : ℕ → ℝ} {d : ℕ}
    (hhist : ∀ k : ℕ, 1 ≤ k → k ≤ d - 1 → z k = z' k)
    (hturb : isTurbulentDay m ξ₀ z d)
    (habs : |z d - m.mean| ≤ |z' d - m.mean|) :
    isTurbulentDay m ξ₀ z' d := by
  cases d with
  | zero =>
    rw [isTurbulentDay_iff, filteredStateProb_zero] at hturb ⊢
    exact hturb
  | succ d' =>
    rw [isTurbulentDay_iff, filteredStateProb_succ] at hturb ⊢
    have hhist' : ∀ k : ℕ, 1 ≤ k → k ≤ d' → z k = z' k := fun k hk1 hkd' ↦
      hhist k hk1 (by omega)
    have hprev : filteredStateProb m ξ₀ z' d' = filteredStateProb m ξ₀ z d' :=
      (filteredStateProb_causal m ξ₀ d' hhist').symm
    rw [hprev]
    set ξ := filteredStateProb m ξ₀ z d'
    have hξ_nonneg : ∀ i, 0 ≤ ξ i := filteredStateProb_nonneg m hξ₀ z d'
    have hξ_sum : (∑ i : Bool, ξ i) = 1 := sum_filteredStateProb_eq_one m hξ₀ hsum z d'
    rcases lt_or_eq_of_le habs with hlt | heq
    · have hpred : ∀ j : Bool, 0 < ProbabilityTheory.hamiltonPredProb m ξ j :=
        hamiltonPredProb_pos_of_interior m hstay0 hstay1 hlt0 hlt1 hξ_nonneg hξ_sum
      have hstep := ProbabilityTheory.hamiltonFilterStep_turbulent_strictMono_of_pred_pos
        m hstd hpred (sq_lt_sq.mpr hlt)
      exact lt_trans hturb hstep
    · rcases abs_eq_abs.mp heq with hpos | hneg
      · have hz_eq : z' (d' + 1) = z (d' + 1) := by linarith
        rwa [hz_eq]
      · have hz1 : z (d' + 1) = m.mean + (z (d' + 1) - m.mean) := by ring
        have hz2 : z' (d' + 1) = m.mean - (z (d' + 1) - m.mean) := by linarith
        have hsymm := ProbabilityTheory.hamiltonFilterStep_symm m ξ
          (z (d' + 1) - m.mean) (ProbabilityTheory.turbulentState m)
        rw [← hz1, ← hz2] at hsymm
        rwa [hsymm]

private lemma benchmarkChain_emission_zero_false :
    ProbabilityTheory.emissionDensity ProbabilityTheory.benchmarkChain false 0 =
      (√(Real.pi / 2))⁻¹ := by
  rw [ProbabilityTheory.emissionDensity_eq]
  simp only [ProbabilityTheory.benchmarkChain_def, Bool.false_eq_true, ↓reduceIte, zero_sub,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero,
    mul_one]
  congr 2
  ring

private lemma benchmarkChain_emission_zero_true :
    ProbabilityTheory.emissionDensity ProbabilityTheory.benchmarkChain true 0 =
      (1 / 4 : ℝ) * (√(Real.pi / 2))⁻¹ := by
  rw [ProbabilityTheory.emissionDensity_eq]
  simp only [ProbabilityTheory.benchmarkChain_def, ↓reduceIte, zero_sub, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one]
  have hsq8 : √(2 * Real.pi * (2 : ℝ) ^ 2) = 4 * √(Real.pi / 2) := by
    have h16 : (2 : ℝ) * Real.pi * (2 : ℝ) ^ 2 = 4 ^ 2 * (Real.pi / 2) := by ring
    rw [h16, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsq8, mul_inv]
  ring

private lemma benchmarkChain_step_zero_eq {ξ : Bool → ℝ} :
    ProbabilityTheory.hamiltonFilterStep ProbabilityTheory.benchmarkChain ξ 0 true =
      ((1 / 4 : ℝ) * ((1 / 10 : ℝ) * ξ false + (4 / 5 : ℝ) * ξ true)) /
        (((9 / 10 : ℝ) * ξ false + (1 / 5 : ℝ) * ξ true) +
          (1 / 4 : ℝ) * ((1 / 10 : ℝ) * ξ false + (4 / 5 : ℝ) * ξ true)) := by
  have hp_false :
      ProbabilityTheory.hamiltonPredProb ProbabilityTheory.benchmarkChain ξ false =
        (9 / 10 : ℝ) * ξ false + (1 / 5 : ℝ) * ξ true := by
    rw [ProbabilityTheory.hamiltonPredProb_false, ProbabilityTheory.benchmarkChain_def]
    norm_num
  have hp_true :
      ProbabilityTheory.hamiltonPredProb ProbabilityTheory.benchmarkChain ξ true =
        (1 / 10 : ℝ) * ξ false + (4 / 5 : ℝ) * ξ true := by
    rw [ProbabilityTheory.hamiltonPredProb_true, ProbabilityTheory.benchmarkChain_def]
    norm_num
  rw [ProbabilityTheory.hamiltonFilterStep_def, ProbabilityTheory.hamiltonMarginalLik_eq_add,
    ProbabilityTheory.hamiltonJointLik_def, ProbabilityTheory.hamiltonJointLik_def,
    hp_false, hp_true, benchmarkChain_emission_zero_false, benchmarkChain_emission_zero_true]
  set s := (√(Real.pi / 2))⁻¹
  have hs_ne : s ≠ 0 := by positivity
  have hnum :
      (1 / 4 : ℝ) * s * ((1 / 10 : ℝ) * ξ false + (4 / 5 : ℝ) * ξ true) =
        s * ((1 / 4 : ℝ) * ((1 / 10 : ℝ) * ξ false + (4 / 5 : ℝ) * ξ true)) := by ring
  rw [hnum, ← mul_add, mul_div_mul_left _ _ hs_ne]

private lemma benchmarkChain_step_zero_le_one_ninth {ξ : Bool → ℝ}
    (hsum : (∑ i : Bool, ξ i) = 1) (htrue : ξ true ≤ 1 / 3) :
    ProbabilityTheory.hamiltonFilterStep ProbabilityTheory.benchmarkChain ξ 0 true ≤ 1 / 9 := by
  rw [benchmarkChain_step_zero_eq]
  have hsum' : ξ false + ξ true = 1 := by
    simpa [Fintype.sum_bool, add_comm] using hsum
  have hf_eq : ξ false = 1 - ξ true := by linarith
  have hden :
      0 < ((9 / 10 : ℝ) * ξ false + (1 / 5 : ℝ) * ξ true) +
        (1 / 4 : ℝ) * ((1 / 10 : ℝ) * ξ false + (4 / 5 : ℝ) * ξ true) := by
    rw [hf_eq]
    linarith
  rw [div_le_iff₀ hden, hf_eq]
  linarith

private lemma benchmarkChain_step_zero_le_three_div_55 {ξ : Bool → ℝ}
    (hsum : (∑ i : Bool, ξ i) = 1) (htrue : ξ true ≤ 1 / 8) :
    ProbabilityTheory.hamiltonFilterStep ProbabilityTheory.benchmarkChain ξ 0 true ≤
      3 / 55 := by
  rw [benchmarkChain_step_zero_eq]
  have hsum' : ξ false + ξ true = 1 := by
    simpa [Fintype.sum_bool, add_comm] using hsum
  have hf_eq : ξ false = 1 - ξ true := by linarith
  have hden :
      0 < ((9 / 10 : ℝ) * ξ false + (1 / 5 : ℝ) * ξ true) +
        (1 / 4 : ℝ) * ((1 / 10 : ℝ) * ξ false + (4 / 5 : ℝ) * ξ true) := by
    rw [hf_eq]
    linarith
  rw [div_le_iff₀ hden, hf_eq]
  linarith

private lemma benchmarkChain_step_three_turbulent {ξ : Bool → ℝ}
    (hξ : ∀ i, 0 ≤ ξ i) (hsum : (∑ i : Bool, ξ i) = 1) :
    (1 / 2 : ℝ) <
      ProbabilityTheory.hamiltonFilterStep ProbabilityTheory.benchmarkChain ξ 3
        (ProbabilityTheory.turbulentState ProbabilityTheory.benchmarkChain) := by
  rw [ProbabilityTheory.turbulentState_benchmarkChain]
  have hm_pos :
      0 < ProbabilityTheory.hamiltonMarginalLik ProbabilityTheory.benchmarkChain ξ 3 :=
    ProbabilityTheory.hamiltonMarginalLik_pos ProbabilityTheory.benchmarkChain hξ hsum 3
  rw [ProbabilityTheory.hamiltonFilterStep_def, lt_div_iff₀ hm_pos,
    ProbabilityTheory.hamiltonMarginalLik_eq_add]
  suffices hlt :
      ProbabilityTheory.hamiltonJointLik ProbabilityTheory.benchmarkChain ξ 3 false <
        ProbabilityTheory.hamiltonJointLik ProbabilityTheory.benchmarkChain ξ 3 true by
    linarith
  have hsum' : ξ false + ξ true = 1 := by
    simpa [Fintype.sum_bool, add_comm] using hsum
  have hf_eq : ξ false = 1 - ξ true := by linarith
  have htrue_nonneg : 0 ≤ ξ true := hξ true
  have hp_false :
      ProbabilityTheory.hamiltonPredProb ProbabilityTheory.benchmarkChain ξ false ≤ 9 / 10 := by
    rw [ProbabilityTheory.hamiltonPredProb_false, ProbabilityTheory.benchmarkChain_def, hf_eq]
    norm_num
    linarith
  have hp_true :
      (1 / 10 : ℝ) ≤
        ProbabilityTheory.hamiltonPredProb ProbabilityTheory.benchmarkChain ξ true := by
    rw [ProbabilityTheory.hamiltonPredProb_true, ProbabilityTheory.benchmarkChain_def, hf_eq]
    norm_num
    linarith
  have hd_false :
      ProbabilityTheory.emissionDensity ProbabilityTheory.benchmarkChain false 3 =
        (√(Real.pi / 2))⁻¹ * Real.exp (-18) := by
    rw [ProbabilityTheory.emissionDensity_eq]
    simp only [ProbabilityTheory.benchmarkChain_def, Bool.false_eq_true, ↓reduceIte, sub_zero]
    have hsq2 : (2 : ℝ) * Real.pi * (1 / 2 : ℝ) ^ 2 = Real.pi / 2 := by ring
    have hexp18 : -(3 : ℝ) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2) = -18 := by norm_num
    rw [hsq2, hexp18]
  have hd_true :
      ProbabilityTheory.emissionDensity ProbabilityTheory.benchmarkChain true 3 =
        (1 / 4 : ℝ) * (√(Real.pi / 2))⁻¹ * Real.exp (-9 / 8) := by
    rw [ProbabilityTheory.emissionDensity_eq]
    simp only [ProbabilityTheory.benchmarkChain_def, ↓reduceIte, sub_zero]
    have hsq8 : √(2 * Real.pi * (2 : ℝ) ^ 2) = 4 * √(Real.pi / 2) := by
      have h16 : (2 : ℝ) * Real.pi * (2 : ℝ) ^ 2 = 4 ^ 2 * (Real.pi / 2) := by ring
      rw [h16, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hsq8, mul_inv]
    ring_nf
  rw [ProbabilityTheory.hamiltonJointLik_def, ProbabilityTheory.hamiltonJointLik_def,
    hd_false, hd_true]
  have hsqrt_pos : 0 < (√(Real.pi / 2))⁻¹ := by positivity
  have hexp_neg_pos : 0 < Real.exp (-18) := Real.exp_pos _
  have hexp_half : (151 / 16 : ℝ) ≤ Real.exp (135 / 16) := by
    linarith [Real.add_one_le_exp (135 / 16 : ℝ)]
  have hexp_sq : (22801 / 256 : ℝ) ≤ Real.exp (135 / 8) := by
    have h135 : (135 / 8 : ℝ) = 135 / 16 + 135 / 16 := by ring
    rw [h135, Real.exp_add]
    nlinarith
  have hexp_rel :
      (9 / 10 : ℝ) * Real.exp (-18) < (1 / 40 : ℝ) * Real.exp (-9 / 8) := by
    have hmul :
        (9 / 10 : ℝ) * Real.exp (-18) <
          ((1 / 40 : ℝ) * Real.exp (135 / 8)) * Real.exp (-18) := by
      refine mul_lt_mul_of_pos_right ?_ hexp_neg_pos
      linarith
    have hcomb :
        ((1 / 40 : ℝ) * Real.exp (135 / 8)) * Real.exp (-18) =
          (1 / 40 : ℝ) * Real.exp (-9 / 8) := by
      rw [mul_assoc, ← Real.exp_add]
      norm_num
    exact hmul.trans_eq hcomb
  have hleft :
      (√(Real.pi / 2))⁻¹ * Real.exp (-18) *
          ProbabilityTheory.hamiltonPredProb ProbabilityTheory.benchmarkChain ξ false ≤
        (√(Real.pi / 2))⁻¹ * ((9 / 10 : ℝ) * Real.exp (-18)) := by
    have hpos : 0 ≤ (√(Real.pi / 2))⁻¹ * Real.exp (-18) := by positivity
    calc
      (√(Real.pi / 2))⁻¹ * Real.exp (-18) *
          ProbabilityTheory.hamiltonPredProb ProbabilityTheory.benchmarkChain ξ false
          ≤ (√(Real.pi / 2))⁻¹ * Real.exp (-18) * (9 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_left hp_false hpos
      _ = (√(Real.pi / 2))⁻¹ * ((9 / 10 : ℝ) * Real.exp (-18)) := by ring
  have hright :
      (√(Real.pi / 2))⁻¹ * ((1 / 40 : ℝ) * Real.exp (-9 / 8)) ≤
        (1 / 4 : ℝ) * (√(Real.pi / 2))⁻¹ * Real.exp (-9 / 8) *
          ProbabilityTheory.hamiltonPredProb ProbabilityTheory.benchmarkChain ξ true := by
    have hpos : 0 ≤ (1 / 4 : ℝ) * (√(Real.pi / 2))⁻¹ * Real.exp (-9 / 8) := by positivity
    calc
      (√(Real.pi / 2))⁻¹ * ((1 / 40 : ℝ) * Real.exp (-9 / 8))
          = (1 / 4 : ℝ) * (√(Real.pi / 2))⁻¹ * Real.exp (-9 / 8) * (1 / 10 : ℝ) := by ring
      _ ≤ (1 / 4 : ℝ) * (√(Real.pi / 2))⁻¹ * Real.exp (-9 / 8) *
          ProbabilityTheory.hamiltonPredProb ProbabilityTheory.benchmarkChain ξ true :=
        mul_le_mul_of_nonneg_left hp_true hpos
  exact lt_of_le_of_lt hleft (lt_of_lt_of_le (mul_lt_mul_of_pos_left hexp_rel hsqrt_pos) hright)

/-- On `ProbabilityTheory.benchmarkChain` started from its stationary distribution, any prefix
`z 1 = ... = z N = 0` keeps every day `n ≤ N` calm (`¬ isTurbulentDay`). -/
theorem benchmarkChain_calm_of_zero_prefix {z : ℕ → ℝ} {N : ℕ}
    (hz : ∀ k : ℕ, 1 ≤ k → k ≤ N → z k = 0) :
    ∀ n : ℕ, n ≤ N →
      ¬ isTurbulentDay ProbabilityTheory.benchmarkChain
        (ProbabilityTheory.stationaryDist ProbabilityTheory.benchmarkChain) z n := by
  let m := ProbabilityTheory.benchmarkChain
  let ξ₀ := ProbabilityTheory.stationaryDist m
  have hstay_lt : m.stayProb false + m.stayProb true < 2 := by
    simp [m, ProbabilityTheory.benchmarkChain_def]
    norm_num
  have hξ₀_nonneg : ∀ s, 0 ≤ ξ₀ s := ProbabilityTheory.stationaryDist_nonneg m
  have hξ₀_sum : (∑ s : Bool, ξ₀ s) = 1 := ProbabilityTheory.sum_stationaryDist_eq_one m hstay_lt
  have hle_eighth : ∀ n : ℕ, 1 ≤ n → n ≤ N → filteredStateProb m ξ₀ z n true ≤ 1 / 8 := by
    intro n hn1 hnN
    induction n with
    | zero => omega
    | succ k ih =>
      have hzk : z (k + 1) = 0 := hz (k + 1) (by omega) hnN
      rw [filteredStateProb_succ, hzk]
      rcases eq_or_lt_of_le hn1 with heq | hgt
      · have hk0 : k = 0 := by omega
        subst hk0
        rw [filteredStateProb_zero]
        have hstat_true : ξ₀ true = 1 / 3 :=
          (ProbabilityTheory.benchmarkChain_stationaryDist).2
        have h9 := benchmarkChain_step_zero_le_one_ninth hξ₀_sum (by linarith)
        linarith
      · have hk1 : 1 ≤ k := by omega
        have hk_le : k ≤ N := by omega
        have h355 := benchmarkChain_step_zero_le_three_div_55
          (sum_filteredStateProb_eq_one m hξ₀_nonneg hξ₀_sum z k)
          (ih hk1 hk_le)
        linarith
  intro n hn hturb
  rw [isTurbulentDay_iff, ProbabilityTheory.turbulentState_benchmarkChain] at hturb
  cases n with
  | zero =>
    rw [filteredStateProb_zero] at hturb
    have hstat_true : ξ₀ true = 1 / 3 :=
      (ProbabilityTheory.benchmarkChain_stationaryDist).2
    linarith
  | succ k =>
    have hle := hle_eighth (k + 1) (by omega) hn
    linarith

/-- On `ProbabilityTheory.benchmarkChain`, a standardized shock `z (d + 1) = 3` forces day
`d + 1` to be classified as turbulent for any simplex initial prior `ξ₀`. -/
theorem benchmarkChain_turbulent_of_shock_succ {ξ₀ : Bool → ℝ}
    (hξ₀ : ∀ s, 0 ≤ ξ₀ s) (hsum : (∑ s : Bool, ξ₀ s) = 1)
    {z : ℕ → ℝ} {d : ℕ} (hshock : z (d + 1) = 3) :
    isTurbulentDay ProbabilityTheory.benchmarkChain ξ₀ z (d + 1) := by
  rw [isTurbulentDay_iff, filteredStateProb_succ, hshock]
  exact benchmarkChain_step_three_turbulent
    (filteredStateProb_nonneg ProbabilityTheory.benchmarkChain hξ₀ z d)
    (sum_filteredStateProb_eq_one ProbabilityTheory.benchmarkChain hξ₀ hsum z d)

/-- Concrete non-degenerate witness of an isolated turbulence onset: on `benchmarkChain` started
from its stationary distribution `stationaryDist benchmarkChain` (`π false = 2 / 3`,
`π true = 1 / 3`), eleven calm observations `z 1 = ... = z 11 = 0` keep every day `0 ≤ n ≤ 11`
calm, and a single shock `z 12 = 3` triggers an isolated turbulence onset on day `12`. -/
theorem exists_isolated_turbulence_onset_witness :
    ∃ (m : ProbabilityTheory.RegimeSwitchingChain) (ξ₀ : Bool → ℝ) (z : ℕ → ℝ) (d : ℕ),
      (∀ s, 0 ≤ ξ₀ s) ∧ (∑ s : Bool, ξ₀ s) = 1 ∧
      1 ≤ d ∧ ¬ isTurbulentDay m ξ₀ z (d - 1) ∧ isIsolatedTurbulenceOnset m ξ₀ z d := by
  let m := ProbabilityTheory.benchmarkChain
  let ξ₀ := ProbabilityTheory.stationaryDist m
  let z : ℕ → ℝ := fun n ↦ if n = 12 then 3 else 0
  have hstay_lt : m.stayProb false + m.stayProb true < 2 := by
    simp [m, ProbabilityTheory.benchmarkChain_def]
    norm_num
  have hξ₀_nonneg : ∀ s, 0 ≤ ξ₀ s := ProbabilityTheory.stationaryDist_nonneg m
  have hξ₀_sum : (∑ s : Bool, ξ₀ s) = 1 := ProbabilityTheory.sum_stationaryDist_eq_one m hstay_lt
  have hcalm : ∀ n : ℕ, n ≤ 11 → ¬ isTurbulentDay m ξ₀ z n :=
    benchmarkChain_calm_of_zero_prefix fun k _ hk ↦ by
      have hk12 : k ≠ 12 := by omega
      simp [z, hk12]
  have h12_turb : isTurbulentDay m ξ₀ z 12 :=
    benchmarkChain_turbulent_of_shock_succ hξ₀_nonneg hξ₀_sum (d := 11) (by simp [z])
  have h12_onset : isTurbulenceOnset m ξ₀ z 12 :=
    ⟨by omega, hcalm 11 (by omega), h12_turb⟩
  have h12_iso : isIsolatedTurbulenceOnset m ξ₀ z 12 := by
    refine ⟨h12_onset, fun k hk hkd ↦ ?_⟩
    rw [Finset.mem_Icc] at hk
    rw [isTurbulenceOnset_iff]
    rintro ⟨_, _, hturb⟩
    exact hcalm (12 - k) (by omega) hturb
  exact ⟨m, ξ₀, z, 12, hξ₀_nonneg, hξ₀_sum, by omega, hcalm 11 (by omega), h12_iso⟩

end MarkovRegimeModel

end Papers.arxiv_2610_29485

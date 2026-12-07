module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gautam Neelakantan Memana, "A
   Counterexample to Fourier Alignment in Single-Neuron Modular Addition", arXiv:2608.04451v2,
   https://arxiv.org/abs/2608.04451v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04451.SymmetricChamber

/-!
# Fixed-Step Full-Batch Gradient Descent Counterexample (`arXiv:2608.04451`)

This module formalizes `thm:app-discrete` from `appendix.tex`:
for every prime `p ≥ 5` and fixed step size `η > 0`, there exists a nonempty open set
`U_{η,GD} ⊆ initActiveSet p` of positive conditional Gaussian probability such that full-batch
gradient descent under `ReLU'(0) = 0` sends every `θ₀ ∈ U_{η,GD}` in a single step into the
strictly dead interior, freezes `θ_n = θ_1` for all `n ≥ 1`, fails single-frequency purity, and
produces exact `2 / (p - 1)` Fourier energy fractions at `discreteBasePoint p η`.

## Main declarations

* `gdIter`: fixed-step full-batch gradient descent iterates under `ReLU'(0) = 0`.
* `discreteBasePoint`: symmetric base initialization for step size `η`.
* `thm_app_discrete`: one-step dead-neuron counterexample theorem (`thm:app-discrete`).

## Source correspondence

* `appendix.tex` (`\label{thm:app-discrete}`, `\label{app:discrete-update}`,
  `\label{app:discrete-condition}`)
-/

namespace Papers.arxiv_2608_04451

open Filter Function MeasureTheory Metric Set
open scoped ProbabilityTheory Topology

public section

section DiscreteDefs

/-- Fixed-step full-batch gradient descent iterates `θ_{n+1} = gdStep p η θ_n` under the
`ReLU'(0) = 0` convention. -/
noncomputable def gdIter (p : ℕ) [NeZero p] (η : ℝ) (θ₀ : ParamSpace p) : ℕ → ParamSpace p
  | 0 => θ₀
  | n + 1 => gdStep p η (gdIter p η θ₀ n)

/-- Canonical symmetric base point for fixed-step full-batch gradient descent with step size `η`.
-/
noncomputable def discreteBasePoint (p : ℕ) (η : ℝ) : ParamSpace p :=
  symmParam p (min 1 (min (η / (p : ℝ) ^ 2) (1 / (4 * η)))) p (-p) 0

/-- Definitional formula for `discreteBasePoint`. -/
theorem discreteBasePoint_def {p : ℕ} (η : ℝ) :
    discreteBasePoint p η =
      symmParam p (min 1 (min (η / (p : ℝ) ^ 2) (1 / (4 * η)))) p (-p) 0 := by rfl

variable {p : ℕ} [NeZero p]

/-- Initial iterate `gdIter p η θ₀ 0 = θ₀`. -/
@[simp]
theorem gdIter_zero (η : ℝ) (θ₀ : ParamSpace p) : gdIter p η θ₀ 0 = θ₀ := by rfl

/-- Step recurrence `gdIter p η θ₀ (n + 1) = gdStep p η (gdIter p η θ₀ n)`. -/
@[simp]
theorem gdIter_succ (η : ℝ) (θ₀ : ParamSpace p) (n : ℕ) :
    gdIter p η θ₀ (n + 1) = gdStep p η (gdIter p η θ₀ n) := by rfl

/-- If all preactivations are nonpositive, `gdStep p η θ = θ`. -/
theorem gdStep_eq_self_of_nonpos {η : ℝ} {θ : ParamSpace p}
    (h : ∀ a b : ZMod p, preact p θ a b ≤ 0) : gdStep p η θ = θ := by
  rw [gdStep_def, reluZeroGrad_eq_zero_of_nonpos h, smul_zero, sub_zero]

/-- If `(0, 0)` is the sole positive gate, `gdStep p η θ = θ + η • centralSmoothField p θ`. -/
theorem gdStep_eq_centralSmoothField {η : ℝ} {θ : ParamSpace p}
    (h0 : 0 < preact p θ 0 0)
    (hoff : ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p θ a b < 0) :
    gdStep p η θ = θ + η • centralSmoothField p θ := by
  rw [gdStep_def, reluZeroGrad_eq_centralSmoothField h0 hoff, smul_neg, sub_neg_eq_add]

end DiscreteDefs

/-- **Fixed-Step Gradient Descent Theorem (`thm:app-discrete`)**: for every prime `p ≥ 5` and
step size `η > 0`, there exist a margin `δ₀ > 0` and a nonempty open set
`U ⊆ initActiveSet p` with positive conditional Gaussian probability containing
`discreteBasePoint p η` such that from every `θ₀ ∈ U`, every gate becomes strictly negative after
one update, all iterates satisfy `θ_n = θ_1` (`n ≥ 1`), the normalized iterates converge to a
non-pure direction, and at `discreteBasePoint p η` all nonzero Fourier fractions equal
`2 / (p - 1)`. -/
theorem thm_app_discrete (p : ℕ) [NeZero p] (_hp_prime : p.Prime) (hp5 : 5 ≤ p)
    {η : ℝ} (hη : 0 < η) :
    ∃ U : Set (ParamSpace p), ∃ δ₀ : ℝ,
      0 < δ₀ ∧ IsOpen U ∧ U.Nonempty ∧ U ⊆ initActiveSet p ∧
      0 < (stdGaussianParam p)[U | initActiveSet p] ∧
      discreteBasePoint p η ∈ U ∧
      ∀ θ₀ ∈ U,
        (∀ a b : ZMod p, preact p (gdIter p η θ₀ 1) a b < 0) ∧
        (∀ n : ℕ, 1 ≤ n → gdIter p η θ₀ n = gdIter p η θ₀ 1) ∧
        gdIter p η θ₀ 1 ≠ 0 ∧
        0 < centeredNormSq p (gdIter p η θ₀ 1) ∧
        (∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
          fourierEnergyFrac p ζ (gdIter p η θ₀ 1) ≤ 1 - δ₀) ∧
        (∃ θhat : ParamSpace p,
          Tendsto (fun n : ℕ ↦ ‖gdIter p η θ₀ n‖⁻¹ • gdIter p η θ₀ n) atTop (𝓝 θhat) ∧
          ¬ ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧ ∀ δ > 0, IsFreqPure p δ ζ θhat) ∧
        (θ₀ = discreteBasePoint p η → ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
          fourierEnergyFrac p ζ (gdIter p η θ₀ 1) = 2 / ((p : ℝ) - 1)) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  have h1ne0 : (1 : ZMod p) ≠ 0 := by
    have : Fact (1 < p) := ⟨by omega⟩
    intro h; have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one] at hv; omega
  let δ₀ : ℝ := (1 - 2 / ((p : ℝ) - 1)) / 2
  have h2div : 2 / ((p : ℝ) - 1) < 1 := by
    rw [div_lt_one hp1_pos]
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  have hδ₀ : 0 < δ₀ := half_pos (sub_pos.mpr h2div)
  let s₀ : ℝ := min 1 (min (η / (p : ℝ) ^ 2) (1 / (4 * η)))
  have hs₀_pos : 0 < s₀ := lt_min zero_lt_one (lt_min (div_pos hη (by positivity))
    (div_pos zero_lt_one (by positivity)))
  have hs₀_le1 : s₀ ≤ 1 := min_le_left _ _
  have hs₀_le_step : s₀ ≤ η / (p : ℝ) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hs₀_le_inv : s₀ ≤ 1 / (4 * η) := (min_le_right _ _).trans (min_le_right _ _)
  let θ_b : ParamSpace p := discreteBasePoint p η
  have hθ_b_eq : θ_b = symmParam p s₀ p (-p) 0 := rfl
  have hbase_00 : 0 < preact p θ_b 0 0 := by
    rw [hθ_b_eq, preact_symmParam_zero_zero]; exact hs₀_pos
  have hbase_off : ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p θ_b a b < 0 := fun a b hab ↦ by
    rw [hθ_b_eq]
    have hlt : s₀ / 2 - (p : ℝ) < 0 := by
      have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      linarith
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun h ↦ hab (Prod.ext ha h)
      rw [ha, preact_symmParam_zero_ne _ _ _ _ hb]; exact hlt
    · by_cases hb : b = 0
      · rw [hb, preact_symmParam_ne_zero _ _ _ _ ha]; exact hlt
      · rw [preact_symmParam_ne_ne _ _ _ _ ha hb]; linarith
  let θ₁ : ParamSpace p := gdStep p η θ_b
  have hθ₁_eq : θ₁ = θ_b + η • centralSmoothField p θ_b :=
    gdStep_eq_centralSmoothField hbase_00 hbase_off
  let q₀ : ℝ := softmaxProb p s₀ (wPart p θ_b) 0
  have hq₀_pos : 0 < q₀ := softmaxProb_pos _ _ _
  have hq₀_le : q₀ ≤ 1 := softmaxProb_le_one _ _ _
  have hw_eq : ∀ c₁ c₂ : ZMod p, c₁ ≠ 0 → c₂ ≠ 0 → wPart p θ_b c₁ = wPart p θ_b c₂ := by
    intro c₁ c₂ hc₁ hc₂
    rw [hθ_b_eq, wPart_symmParam]
    simp [hc₁, hc₂]
  have hq_rest : ∀ c : ZMod p, c ≠ 0 →
      softmaxProb p s₀ (wPart p θ_b) c = (1 - q₀) / ((p : ℝ) - 1) := by
    intro c hc
    have hsum := sum_softmaxProb s₀ (wPart p θ_b)
    rw [← Finset.add_sum_erase Finset.univ
      (fun d : ZMod p ↦ softmaxProb p s₀ (wPart p θ_b) d) (Finset.mem_univ (0 : ZMod p))] at hsum
    have hcon : ∑ d ∈ Finset.univ.erase (0 : ZMod p), softmaxProb p s₀ (wPart p θ_b) d =
        ((p : ℝ) - 1) * softmaxProb p s₀ (wPart p θ_b) c := by
      have hconst : ∑ d ∈ Finset.univ.erase (0 : ZMod p), softmaxProb p s₀ (wPart p θ_b) d =
          ∑ _ ∈ Finset.univ.erase (0 : ZMod p), softmaxProb p s₀ (wPart p θ_b) c :=
        Finset.sum_congr rfl fun d hd ↦ by
          simp only [softmaxProb_def, hw_eq d c (Finset.ne_of_mem_erase hd) hc]
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
        Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub (NeZero.pos p), Nat.cast_one]
    change q₀ + ∑ d ∈ Finset.univ.erase (0 : ZMod p), softmaxProb p s₀ (wPart p θ_b) d = 1 at hsum
    rw [hcon] at hsum
    field_simp [hp1_pos.ne']; linarith
  have hls_pos : ((p : ℝ) - 1) ≤ lossSlope p 0 s₀ (wPart p θ_b) := by
    have hk := kinkSlope_le_lossSlope_of_nonneg (0 : ZMod p) hs₀_pos.le (wPart p θ_b)
    have hkeq : kinkSlope p 0 (wPart p θ_b) = (p : ℝ) - 1 := by
      rw [hθ_b_eq, wPart_symmParam, kinkSlope_twoLevel_zero]
      field_simp [hp_pos.ne']; ring
    linarith
  let s₁ : ℝ := s₀ - 2 * (η / (p : ℝ) ^ 2) * lossSlope p 0 s₀ (wPart p θ_b)
  let a₁ : ℝ := -(p : ℝ) + (η * s₀ / (p : ℝ) ^ 2) * (1 - q₀)
  let b₁ : ℝ := -(η * s₀ / (p : ℝ) ^ 2) * ((1 - q₀) / ((p : ℝ) - 1))
  have hs₁_neg : s₁ < 0 := by
    have h4 : (4 : ℝ) ≤ lossSlope p 0 s₀ (wPart p θ_b) := by
      have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      linarith
    have hstep : 0 < η / (p : ℝ) ^ 2 := div_pos hη (by positivity)
    nlinarith
  have hθ₁_symm : θ₁ = symmParam p s₁ p a₁ b₁ := by
    have hpre00 : preact p θ_b 0 0 = s₀ := by rw [hθ_b_eq, preact_symmParam_zero_zero]
    apply eq_of_parts_eq
    · ext j; by_cases hj : j = 0
      · subst hj
        rw [hθ₁_eq, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          centralSmoothField_def, gateGrad_def, hpre00]
        simp only [map_neg, map_smul, uPart_mkParam, PiLp.neg_apply, PiLp.smul_apply,
          ite_true, eVec_apply, smul_eq_mul, mul_one, add_zero]
        rw [show uPart p θ_b 0 = s₀ / 2 by rw [hθ_b_eq, uPart_symmParam]; simp]
        rw [show uPart p (symmParam p s₁ p a₁ b₁) 0 = s₁ / 2 by rw [uPart_symmParam]; simp]
        dsimp only [s₁]; ring
      · rw [hθ₁_eq, hθ_b_eq, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          uPart_symmParam, uPart_symmParam, centralSmoothField_def, gateGrad_def]
        simp [hj]
    · ext j; by_cases hj : j = 0
      · subst hj
        rw [hθ₁_eq, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          centralSmoothField_def, gateGrad_def, hpre00]
        simp only [map_neg, map_smul, vPart_mkParam, PiLp.neg_apply, PiLp.smul_apply,
          ite_true, eVec_apply, smul_eq_mul, mul_one, add_zero]
        rw [show vPart p θ_b 0 = s₀ / 2 by rw [hθ_b_eq, vPart_symmParam]; simp]
        rw [show vPart p (symmParam p s₁ p a₁ b₁) 0 = s₁ / 2 by rw [vPart_symmParam]; simp]
        dsimp only [s₁]; ring
      · rw [hθ₁_eq, hθ_b_eq, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          vPart_symmParam, vPart_symmParam, centralSmoothField_def, gateGrad_def]
        simp [hj]
    · ext j; by_cases hj : j = 0
      · subst hj
        rw [hθ₁_eq, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          centralSmoothField_def, gateGrad_def, hpre00]
        simp only [map_neg, map_smul, wPart_mkParam, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
          add_zero]
        rw [show wPart p θ_b 0 = -p by rw [hθ_b_eq, wPart_symmParam]; simp]
        rw [show wPart p (symmParam p s₁ p a₁ b₁) 0 = a₁ by rw [wPart_symmParam]; simp]
        rw [ite_true, show softmaxProb p s₀ (wPart p θ_b) 0 = q₀ from rfl]
        dsimp only [a₁]; ring
      · rw [hθ₁_eq, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          centralSmoothField_def, gateGrad_def, hpre00]
        simp only [map_neg, map_smul, wPart_mkParam, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
          add_zero]
        rw [show wPart p θ_b j = 0 by rw [hθ_b_eq, wPart_symmParam]; simp [hj]]
        rw [show wPart p (symmParam p s₁ p a₁ b₁) j = b₁ by rw [wPart_symmParam]; simp [hj]]
        rw [ite_eq_right hj, hq_rest j hj]
        dsimp only [b₁]; ring
  have hθ₁_dead : ∀ a b : ZMod p, preact p θ₁ a b < 0 := fun a b ↦ by
    rw [hθ₁_symm]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb; rw [preact_symmParam_zero_zero]; exact hs₁_neg
    · subst ha; rw [preact_symmParam_zero_ne _ _ _ _ hb]; linarith
    · subst hb; rw [preact_symmParam_ne_zero _ _ _ _ ha]; linarith
    · rw [preact_symmParam_ne_ne _ _ _ _ ha hb]; linarith
  have hab_diff : a₁ - b₁ ≠ 0 := by
    have hηs : η * s₀ ≤ 1 / 4 := by
      calc η * s₀ ≤ η * (1 / (4 * η)) := mul_le_mul_of_nonneg_left hs₀_le_inv hη.le
        _ = 1 / 4 := by field_simp [hη.ne']
    have hq_bd : (1 - q₀) ≤ 1 := by linarith
    have hq_nn : 0 ≤ 1 - q₀ := by linarith
    have hp20 : (20 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by
      have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      nlinarith
    have hdiff_eq : b₁ - a₁ =
        (p : ℝ) - (η * s₀ * (1 - q₀)) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) * p := by
      dsimp only [a₁, b₁]; field_simp [hp_pos.ne', hp1_pos.ne']; ring
    have hterm_le : (η * s₀ * (1 - q₀)) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hnum : η * s₀ * (1 - q₀) ≤ 1 / 4 := by nlinarith
      linarith
    have hpos : 0 < b₁ - a₁ := by
      have hsimp : (η * s₀ * (1 - q₀)) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) * p =
          (η * s₀ * (1 - q₀)) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        field_simp [hp_pos.ne', hp1_pos.ne']
      rw [hdiff_eq, hsimp]
      have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      linarith
    linarith
  have hθ₁_spec : 0 < centeredNormSq p θ₁ ∧
      ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
        fourierEnergyFrac p ζ θ₁ = 2 / ((p : ℝ) - 1) := by
    rw [hθ₁_symm]
    exact fourierEnergyFrac_symmParam hp5 (Or.inr hab_diff)
  let G_step : ParamSpace p → ParamSpace p := fun θ ↦ θ + η • centralSmoothField p θ
  have hG_cont : Continuous G_step :=
    (continuous_id : Continuous fun θ : ParamSpace p ↦ θ).add
      ((contDiff_centralSmoothField (p := p)).continuous.const_smul η)
  let W : Set (ParamSpace p) :=
    {θ : ParamSpace p |
      (∀ a b : ZMod p, preact p θ a b < 0) ∧
      0 < centeredNormSq p θ ∧
      ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 → fourierEnergyFrac p ζ θ < 1 - δ₀}
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro θ hθ
    have h1 : ∀ᶠ η in 𝓝 θ, ∀ a b : ZMod p, preact p η a b < 0 := by
      have ho : IsOpen {η : ParamSpace p | ∀ a b : ZMod p, preact p η a b < 0} := by
        have : {η : ParamSpace p | ∀ a b : ZMod p, preact p η a b < 0} =
            ⋂ a : ZMod p, ⋂ b : ZMod p, {η | preact p η a b < 0} := by ext; simp
        rw [this]
        exact isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦
          isOpen_lt (continuous_preact a b) continuous_const
      exact ho.mem_nhds hθ.1
    have h2 : ∀ᶠ η in 𝓝 θ, 0 < centeredNormSq p η :=
      (isOpen_lt continuous_const continuous_centeredNormSq).mem_nhds hθ.2.1
    have h3 : ∀ᶠ η in 𝓝 θ,
        ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 → fourierEnergyFrac p ζ η < 1 - δ₀ := by
      have hfin : ∀ ζ ∈ Finset.Icc 1 ((p - 1) / 2),
          ∀ᶠ η in 𝓝 θ, fourierEnergyFrac p ζ η < 1 - δ₀ := fun ζ hζ ↦ by
        rw [Finset.mem_Icc] at hζ
        exact (continuousAt_fourierEnergyFrac ζ hθ.2.1).tendsto.eventually
          (Iio_mem_nhds (hθ.2.2 ζ hζ.1 hζ.2))
      rw [← eventually_all_finset] at hfin
      exact hfin.mono fun _ h ζ h1' h2' ↦ h ζ (Finset.mem_Icc.mpr ⟨h1', h2'⟩)
    filter_upwards [h1, h2, h3] with η hη1 hη2 hη3
    exact ⟨hη1, hη2, hη3⟩
  let V_chamber : Set (ParamSpace p) :=
    {θ : ParamSpace p | 0 < preact p θ 0 0 ∧
      ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p θ a b < 0}
  have hV_open : IsOpen V_chamber := by
    have h0 : IsOpen {θ : ParamSpace p | 0 < preact p θ 0 0} :=
      isOpen_lt continuous_const (continuous_preact 0 0)
    have hoff :
        IsOpen {θ : ParamSpace p | ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p θ a b < 0} := by
      have : {θ : ParamSpace p | ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p θ a b < 0} =
          ⋂ a : ZMod p, ⋂ b : ZMod p, ⋂ (_ : (a, b) ≠ (0, 0)), {θ | preact p θ a b < 0} := by
        ext; simp
      rw [this]
      exact isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦
        isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_preact a b) continuous_const
    exact h0.inter hoff
  have hV_sub : V_chamber ⊆ initActiveSet p := fun _ hθ ↦
    mem_initActiveSet_iff.mpr (isInitiallyActive_iff.mpr ⟨0, 0, hθ.1⟩)
  have hθ₁_mem_W : θ₁ ∈ W := ⟨hθ₁_dead, hθ₁_spec.1, fun ζ h1 h2 ↦ by
    rw [hθ₁_spec.2 ζ h1 h2]; dsimp only [δ₀]; linarith⟩
  have hG_b : G_step θ_b = θ₁ := hθ₁_eq.symm
  let U : Set (ParamSpace p) := V_chamber ∩ G_step ⁻¹' W
  have hU_open : IsOpen U := hV_open.inter (hW_open.preimage hG_cont)
  have hbase_in_U : discreteBasePoint p η ∈ U :=
    ⟨⟨hbase_00, hbase_off⟩, by rw [mem_preimage]; change G_step θ_b ∈ W; rwa [hG_b]⟩
  have hU_sub : U ⊆ initActiveSet p := inter_subset_left.trans hV_sub
  refine ⟨U, δ₀, hδ₀, hU_open, ⟨discreteBasePoint p η, hbase_in_U⟩, hU_sub,
    cond_stdGaussianParam_pos_of_open_subset hU_open ⟨discreteBasePoint p η, hbase_in_U⟩ hU_sub,
    hbase_in_U, fun θ₀ hθ₀ ↦ ?_⟩
  have hstep1 : gdIter p η θ₀ 1 = G_step θ₀ := by
    rw [gdIter_succ, gdIter_zero, gdStep_eq_centralSmoothField hθ₀.1.1 hθ₀.1.2]
  have hW1 : gdIter p η θ₀ 1 ∈ W := by rw [hstep1]; exact hθ₀.2
  have hdead1 : ∀ a b : ZMod p, preact p (gdIter p η θ₀ 1) a b < 0 := hW1.1
  have hcn1 : 0 < centeredNormSq p (gdIter p η θ₀ 1) := hW1.2.1
  have hne01 : gdIter p η θ₀ 1 ≠ 0 := ne_zero_of_centeredNormSq_pos hcn1
  have hfrac1 : ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
      fourierEnergyFrac p ζ (gdIter p η θ₀ 1) < 1 - δ₀ := hW1.2.2
  have hfreeze : ∀ n : ℕ, 1 ≤ n → gdIter p η θ₀ n = gdIter p η θ₀ 1 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, gdIter_succ, ih (by omega),
        gdStep_eq_self_of_nonpos fun a b ↦ (hdead1 a b).le]
  let θhat : ParamSpace p := ‖gdIter p η θ₀ 1‖⁻¹ • gdIter p η θ₀ 1
  have htend : Tendsto (fun n : ℕ ↦ ‖gdIter p η θ₀ n‖⁻¹ • gdIter p η θ₀ n) atTop (𝓝 θhat) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [θhat, hfreeze n hn]
  have hnotpure : ¬ ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧ ∀ δ > 0, IsFreqPure p δ ζ θhat := by
    refine not_exists_isFreqPure_of_fourierEnergyFrac_lt_sub hδ₀ fun ζ h1 h2 ↦ ?_
    dsimp only [θhat]
    rw [fourierEnergyFrac_smul (inv_ne_zero (norm_ne_zero_iff.mpr hne01))]
    exact hfrac1 ζ h1 h2
  refine ⟨hdead1, hfreeze, hne01, hcn1, fun ζ h1 h2 ↦ (hfrac1 ζ h1 h2).le,
    ⟨θhat, htend, hnotpure⟩, fun hbase ζ h1 h2 ↦ ?_⟩
  rw [hstep1, hbase]; change fourierEnergyFrac p ζ (G_step θ_b) = 2 / ((p : ℝ) - 1)
  rw [hG_b]; exact hθ₁_spec.2 ζ h1 h2

end

end Papers.arxiv_2608_04451

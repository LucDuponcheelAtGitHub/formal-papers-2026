module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahryar Zehtabi, Dong-Jun Han, Seyyedali
   Hosseinalipour, Christopher Brinton, "Sporadic Gradient Tracking over Directed Graphs: A
   Theoretical Perspective on Decentralized Federated Learning", arXiv:2602.00791 (v1),
   https://arxiv.org/abs/2602.00791. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00791.ConcreteModels
public import Papers.arxiv_2602_00791.VanishingSchedule

/-!
# Intended-Domain Non-Vacuity Witnesses for `Spod-GT`

Concrete non-degenerate realizations on `finTwoAsymmMixingGraph` (an asymmetric,
non-doubly-stochastic 2-client directed graph with `φ̂ = ![3/5, 2/5] ≠ ![2/5, 3/5] = π̂`),
`quadPairLoss` / `quadPairDiv` (heterogeneous local quadratic objectives `F₀ ≠ F₁`), distinct
per-client initial models (`x₀ 0 ≠ x₀ 1`), sporadic participation (`p_i < 1`), sporadic
communication (`p̂_{ij} < 1`), and mini-batch stochastic gradient noise (`B_i < D_i`) inhabiting
all joint hypotheses of `lossDescent_constraints_sharp`, `convergence_constantLR`,
`convergence_asymptotic_limsup_constantLR`, and `corollary_vanishing_schedule`.

## Main declarations

* `asymm_prop49_and_thm410_witness`: non-degenerate constant-step witness satisfying every
  hypothesis of `Proposition 4.9` and `Theorem 4.10` with `φ̂ ≠ π̂`, strictly positive initial
  optimality gap `50`, strictly positive model consensus error `ς_0^(0) > 0`, strictly positive
  tracking consensus error `ς_1^(0) > 0`, and strictly positive asymptotic gap `> 0`.
* `asymm_corollary_vanishing_witness`: non-degenerate horizon-indexed process family satisfying
  every hypothesis of `Corollary 4.11` across all `K : ℕ` with `φ̂ ≠ π̂`,
  `0 < consensusErrVec (S K) 0 0`, and `0 < consensusErrVec (S K) 0 1` for every `K`.

## Source correspondence

Supports non-vacuity of `example_paper.tex`
(`Proposition 4.9`, `Theorem 4.10`, and `Corollary 4.11`).

## Formalization Notes

Uses repaired `Proposition 4.9` (`lossDescent_constraints_sharp`), `Theorem 4.10`
(`convergence_constantLR`), and `Corollary 4.11` (`corollary_vanishing_schedule`).
See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section WitnessParameters

/-- Sporadic link probability `q = 1 - 10⁻¹² ∈ (0, 1)` used in the asymmetric witnesses. -/
def qWitness : ℝ := 1 - 1 / (10 : ℝ) ^ 12

lemma qWitness_pos : 0 < qWitness := by norm_num [qWitness]
lemma qWitness_lt_one : qWitness < 1 := by norm_num [qWitness]
lemma half_le_qWitness : (1 / 2 : ℝ) ≤ qWitness := by norm_num [qWitness]

/-- Uniform edge communication probability matrix `p̂_{ij} = qWitness < 1`. -/
def pHatWitness : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ qWitness

lemma pHatWitness_pos (i j : Fin 2) : 0 < pHatWitness i j := qWitness_pos
lemma pHatWitness_le_one (i j : Fin 2) : pHatWitness i j ≤ 1 := qWitness_lt_one.le

/-- Local dataset sizes `D = ![4, 4]`. -/
def witnessD : Fin 2 → ℕ := ![4, 4]

/-- Additive SGD noise levels `σ₀ = ![1, 1]`. -/
def witnessSigma0 : Fin 2 → ℝ := ![1, 1]

/-- Multiplicative SGD noise levels `σ₁ = ![10⁻⁴, 10⁻⁴]`. -/
def witnessSigma1 : Fin 2 → ℝ := ![1 / (10 : ℝ) ^ 4, 1 / (10 : ℝ) ^ 4]

/-- Noise amplitudes `![1, 1]`. -/
def witnessNoiseAmp : Fin 2 → ℝ := ![1, 1]

/-- Heterogeneous per-client initial models `x₀ = ![11 e₀, (17 / 2) e₀]`, satisfying
`weightedAvg ![3/5, 2/5] x₀ = 10 e₀` (`F(x̄_{φ̂}^(0)) - F^* = 50`) and `ς_0^(0) = 3 / 2 > 0`. -/
def witnessX0 : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![(11 : ℝ) • e0Vec, (17 / 2 : ℝ) • e0Vec]

/-- Direct routing on `finTwoAsymmMixingGraph.A`. -/
def witnessRA : Matrix.DirectedRouting finTwoAsymmMixingGraph.A :=
  completeDirectedRouting finTwoAsymmMixingGraph_A_pos

/-- Direct routing on `finTwoAsymmMixingGraph.B`. -/
def witnessRB : Matrix.DirectedRouting finTwoAsymmMixingGraph.B :=
  completeDirectedRouting finTwoAsymmMixingGraph_B_pos

lemma witnessNoise_le (i : Fin 2) : witnessNoiseAmp i ^ 2 * ‖e0Vec‖ ^ 2 ≤ 1 := by
  have ha : witnessNoiseAmp i = 1 := by fin_cases i <;> rfl
  rw [ha, norm_sq_e0Vec]; norm_num

private lemma witnessX0_zero_norm_sq : ‖witnessX0 0‖ ^ 2 = 121 := by
  change ‖(11 : ℝ) • e0Vec‖ ^ 2 = 121
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_e0Vec, mul_one]
  norm_num

private lemma witnessX0_weightedAvg :
    weightedAvg ![(3 / 5 : ℝ), 2 / 5] witnessX0 = (10 : ℝ) • e0Vec := by
  rw [weightedAvg_def, Fin.sum_univ_two]
  change (3 / 5 : ℝ) • ((11 : ℝ) • e0Vec) + (2 / 5 : ℝ) • ((17 / 2 : ℝ) • e0Vec) =
    (10 : ℝ) • e0Vec
  ext j; fin_cases j
  norm_num [PiLp.add_apply, PiLp.smul_apply]; ring

private lemma witness_consensusErrVec_zero_zero_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (S : SpodGTProcess quadPairLoss finTwoAsymmMixingGraph μ)
    (hpHat : ∀ i j, S.pHat i j = qWitness) (hx₀ : S.x₀ = witnessX0) :
    0 < consensusErrVec S 0 0 := by
  obtain ⟨hphi, _⟩ := finTwoAsymmMixingGraph_statVecs S hpHat
  rw [consensusErrVec_zero_zero_eq, hx₀, hphi, witnessX0_weightedAvg,
    weightedRowNormSq_def, Fin.sum_univ_two]
  have h0 : ‖witnessX0 0 - (10 : ℝ) • e0Vec‖ ^ 2 = 1 := by
    change ‖(11 : ℝ) • e0Vec - (10 : ℝ) • e0Vec‖ ^ 2 = 1
    rw [show (11 : ℝ) • e0Vec - (10 : ℝ) • e0Vec = e0Vec by module, norm_sq_e0Vec]
  have h1 : ‖witnessX0 1 - (10 : ℝ) • e0Vec‖ ^ 2 = 9 / 4 := by
    change ‖(17 / 2 : ℝ) • e0Vec - (10 : ℝ) • e0Vec‖ ^ 2 = 9 / 4
    rw [show (17 / 2 : ℝ) • e0Vec - (10 : ℝ) • e0Vec = (-3 / 2 : ℝ) • e0Vec by module,
      norm_smul, Real.norm_eq_abs, norm_e0Vec, mul_one]
    norm_num
  rw [h0, h1]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma asymm_statVec_extremes {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : SpodGTProcess quadPairLoss finTwoAsymmMixingGraph μ)
    (hphi : phiHat S = ![(3 / 5 : ℝ), 2 / 5]) (hpi : piHat S = ![(2 / 5 : ℝ), 3 / 5]) :
    @Matrix.minVecEntry (Fin 2) _ ⟨0⟩ (fun i ↦ phiHat S i * piHat S i) = 6 / 25 ∧
      @Matrix.maxVecEntry (Fin 2) _ ⟨0⟩ (phiHat S) = 3 / 5 ∧
      @Matrix.minVecEntry (Fin 2) _ ⟨0⟩ (piHat S) = 2 / 5 ∧
      @Matrix.maxVecEntry (Fin 2) _ ⟨0⟩ (piHat S) = 3 / 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hphi, hpi, Matrix.minVecEntry_def]
    exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0) |>.trans_eq (by norm_num))
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num)
  · rw [hphi, Matrix.maxVecEntry_def]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num)
      (Finset.le_sup' _ (Finset.mem_univ 0) |>.trans_eq' (by norm_num))
  · rw [hpi, Matrix.minVecEntry_def]
    exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0) |>.trans_eq (by norm_num))
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num)
  · rw [hpi, Matrix.maxVecEntry_def]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num)
      (Finset.le_sup' _ (Finset.mem_univ 1) |>.trans_eq' (by norm_num))

private lemma lrBoundLossSharp_eq_of_shared_params {m n : ℕ} {P : DecentralizedLoss m n}
    (G : GradDiversity P) {M : MixingGraph m} {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B)
    (S₁ : SpodGTProcess P M μ₁) (S₂ : SpodGTProcess P M μ₂)
    (hD : ∀ i, S₁.D i = S₂.D i) (hB : ∀ i, S₁.B i = S₂.B i)
    (hσ₁ : ∀ i, S₁.σ₁ i = S₂.σ₁ i) (hp : ∀ i, S₁.p i = S₂.p i)
    (hpHat : ∀ i j, S₁.pHat i j = S₂.pHat i j) (Γ₂ Γ₃ : ℝ) :
    lrBoundLossSharp G S₁ R_A R_B Γ₂ Γ₃ = lrBoundLossSharp G S₂ R_A R_B Γ₂ Γ₃ := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  obtain ⟨⟨hphi, hpi⟩, hr0A, hr0B, _, _, hrTA, hrTB, hk3, hk6, hk7s, hcB0, _, hrem, _⟩ :=
    pHat_invariant_scalars R_A R_B S₁ S₂ hpHat Γ₂ Γ₃
  have hD' : S₁.D = S₂.D := funext hD
  have hB' : S₁.B = S₂.B := funext hB
  have hσ₁' : S₁.σ₁ = S₂.σ₁ := funext hσ₁
  have hp' : S₁.p = S₂.p := funext hp
  have hk1 : kappa1 S₁ = kappa1 S₂ := by
    change Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (S₁.p i / phiHat S₁ i) *
        (2 * ((1 - (S₁.B i : ℝ) / S₁.D i) * S₁.σ₁ i ^ 2 / S₁.B i) * globalLip P ^ 2 +
          3 * P.L i ^ 2)) =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (S₂.p i / phiHat S₂ i) *
        (2 * ((1 - (S₂.B i : ℝ) / S₂.D i) * S₂.σ₁ i ^ 2 / S₂.B i) * globalLip P ^ 2 +
          3 * P.L i ^ 2))
    simp only [hD', hB', hσ₁', hp', hphi]
  have hk2 : kappa2 G S₁ = kappa2 G S₂ := by
    simp only [kappa2_def, avgSigma1Sq_def, avgDelta1Sq_def, hD', hB', hσ₁', hp']
  have hk4s : kappa4Sharp S₁ = kappa4Sharp S₂ := by
    rw [kappa4Sharp_def, kappa4Sharp_def]; congr 1
    change Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (S₁.p i / phiHat S₁ i) *
        (2 * ((1 - (S₁.B i : ℝ) / S₁.D i) * S₁.σ₁ i ^ 2 / S₁.B i) * globalLip P ^ 2 +
          5 * P.L i ^ 2)) =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (S₂.p i / phiHat S₂ i) *
        (2 * ((1 - (S₂.B i : ℝ) / S₂.D i) * S₂.σ₁ i ^ 2 / S₂.B i) * globalLip P ^ 2 +
          5 * P.L i ^ 2))
    simp only [hD', hB', hσ₁', hp', hphi]
  have hk5s : kappa5Sharp S₁ = kappa5Sharp S₂ := by
    simp only [kappa5Sharp_def, hD', hB', hσ₁', hp']
  have ham1 : avgMixed1 G S₁ = avgMixed1 G S₂ := by
    simp only [avgMixed1_def, hD', hB', hσ₁', hp']
  have hlrSharp : lrBoundSharp S₁ R_A R_B = lrBoundSharp S₂ R_A R_B := by
    change ((1 / (2 * Real.sqrt (kappa3 S₁))) * min (min
        ((1 / (2 * Real.sqrt 2)) * ((1 - rhoTildeA S₁ R_A) / Real.sqrt (1 + rhoTildeA S₁ R_A)) *
          Real.sqrt ((1 - rhoTildeB S₁ R_B) / (kappa7Sharp S₁ R_B *
            (2 * kappa4Sharp S₁ + (m : ℝ) * kappa5Sharp S₁ * rho0A S₁) +
            cB0 S₁ R_B * (m : ℝ) * kappa1 S₁)))
        (Real.sqrt (1 - rhoTildeA S₁ R_A) / Real.sqrt (kappa5Sharp S₁)))
        ((1 / (2 * Real.sqrt ((m : ℝ) * ((Matrix.minVecEntry (piHat S₁))⁻¹ + (m : ℝ))))) *
          ((1 - rhoTildeB S₁ R_B) / Real.sqrt (1 + rhoTildeB S₁ R_B)) *
          (1 / Real.sqrt (kappa5Sharp S₁)))) =
      ((1 / (2 * Real.sqrt (kappa3 S₂))) * min (min
        ((1 / (2 * Real.sqrt 2)) * ((1 - rhoTildeA S₂ R_A) / Real.sqrt (1 + rhoTildeA S₂ R_A)) *
          Real.sqrt ((1 - rhoTildeB S₂ R_B) / (kappa7Sharp S₂ R_B *
            (2 * kappa4Sharp S₂ + (m : ℝ) * kappa5Sharp S₂ * rho0A S₂) +
            cB0 S₂ R_B * (m : ℝ) * kappa1 S₂)))
        (Real.sqrt (1 - rhoTildeA S₂ R_A) / Real.sqrt (kappa5Sharp S₂)))
        ((1 / (2 * Real.sqrt ((m : ℝ) * ((Matrix.minVecEntry (piHat S₂))⁻¹ + (m : ℝ))))) *
          ((1 - rhoTildeB S₂ R_B) / Real.sqrt (1 + rhoTildeB S₂ R_B)) *
          (1 / Real.sqrt (kappa5Sharp S₂))))
    simp only [hk3, hpi, hr0A, hrTA, hrTB, hk1, hk4s, hk5s, hk7s, hcB0]
  have hqCoeff : quadLossCoeffSharp G S₁ R_A R_B = quadLossCoeffSharp G S₂ R_A R_B := by
    rw [quadLossCoeffSharp_def, quadLossCoeffSharp_def]; dsimp only
    simp only [hlrSharp, hphi, hrTA, hrTB, hr0A, hr0B, hk1, hk2, hk3, hk4s, hk5s, hk6, hk7s,
      hcB0, ham1]
  rw [lrBoundLossSharp_def, lrBoundLossSharp_def, hlrSharp, hrem, hqCoeff]

private lemma asymm_witness_rate_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : SpodGTProcess quadPairLoss finTwoAsymmMixingGraph μ)
    (hpHat : ∀ i j, S.pHat i j = qWitness)
    (hσ₁ : ∀ i, S.σ₁ i = 1 / (10 : ℝ) ^ 4)
    (hp : ∀ i, (1 / 2 : ℝ) ≤ S.p i) :
    phiHat S = ![(3 / 5 : ℝ), 2 / 5] ∧ piHat S = ![(2 / 5 : ℝ), 3 / 5] ∧
      rhoTildeA S witnessRA < 1 ∧ rhoTildeB S witnessRB < 1 ∧
      (1 / 20 : ℝ) ≤ 1 - rhoTildeB S witnessRB ∧ rhoTildeB S witnessRB ≤ 1 ∧
      kappa7Sharp S witnessRB ≤ 360 ∧ lossGamma1 S witnessRB 2 ≤ 5 * (10 : ℝ) ^ 6 ∧
      kappa2 quadPairDiv S ≤ 10 ∧
      ∀ {Γ₃ : ℝ}, 0 < Γ₃ → Γ₃ ≤ 7 / 3 →
        rHatSharpB quadPairDiv S (lossGamma1 S witnessRB 2) Γ₃ ≤ qWitness := by
  obtain ⟨hphi, hpi⟩ := finTwoAsymmMixingGraph_statVecs S hpHat
  obtain ⟨hw, hphiMax, hpiMin, hpiMax⟩ := asymm_statVec_extremes S hphi hpi
  obtain ⟨_, _, _, _, hrtA, hrtB⟩ :=
    finTwoAsymm_rates S hpHat witnessRA witnessRB rfl rfl
  have hrtA_lt : rhoTildeA S witnessRA < 1 := by rw [hrtA]; norm_num [qWitness]
  have hrtB_lb : (1 / 20 : ℝ) ≤ 1 - rhoTildeB S witnessRB := by rw [hrtB]; norm_num [qWitness]
  have hrtB_lt : rhoTildeB S witnessRB < 1 := by linarith
  have hk7_le : kappa7Sharp S witnessRB ≤ 360 := by
    change 2 * ((Matrix.minVecEntry (piHat S))⁻¹ + (2 : ℝ)) * (1 + rhoTildeB S witnessRB) /
        (1 - rhoTildeB S witnessRB) ≤ 360
    rw [hpiMin]
    have hnum_le : 2 * (((2 / 5 : ℝ))⁻¹ + 2) * (1 + rhoTildeB S witnessRB) ≤ 18 := by nlinarith
    calc 2 * (((2 / 5 : ℝ))⁻¹ + 2) * (1 + rhoTildeB S witnessRB) / (1 - rhoTildeB S witnessRB)
        ≤ 18 / (1 / 20 : ℝ) := div_le_div₀ (by norm_num) hnum_le (by norm_num) hrtB_lb
      _ = 360 := by norm_num
  have hG1_le : lossGamma1 S witnessRB 2 ≤ 5 * (10 : ℝ) ^ 6 := by
    rw [lossGamma1_def]
    have hnum_le : (2048 / 3 : ℝ) * (2 * kappa7Sharp S witnessRB) ≤
        (2048 / 3 : ℝ) * (2 * 360) := by
      gcongr
    have hden_ge : (1 / 10 : ℝ) ≤ (2 : ℕ) * (1 - rhoTildeB S witnessRB) := by
      norm_num; linarith
    have hdiv : (2048 / 3 : ℝ) * (2 * kappa7Sharp S witnessRB) /
          ((2 : ℕ) * (1 - rhoTildeB S witnessRB)) ≤
        (2048 / 3 : ℝ) * (2 * 360) / (1 / 10 : ℝ) :=
      div_le_div₀ (by positivity [kappa7Sharp_pos S witnessRB hrtB_lt]) hnum_le
        (by norm_num) hden_ge
    linarith
  have hk2_le : kappa2 quadPairDiv S ≤ 10 := by
    rw [kappa2_def, avgSigma1Sq_def, avgDelta1Sq_def]
    have havg_c : ∀ C : ℝ, avgFin (fun _ : Fin 2 ↦ C) = C := fun C ↦ by
      rw [avgFin_def, Fin.sum_univ_two]; ring
    have hs1 : avgFin (fun i ↦ S.σ₁ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ *
        (1 - (S.B i : ℝ) / S.D i)) ≤ 1 / (10 : ℝ) ^ 8 := by
      refine (avgFin_le_of_le fun i ↦ ?_).trans_eq (havg_c _)
      have hb_nn := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (S.B i)))
        (one_sub_batch_ratio_nonneg S i)
      have h1 : S.p i * ((S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)) ≤ 1 :=
        (mul_le_of_le_one_left hb_nn (S.p_le_one i)).trans (batch_var_coeff_le_one S i)
      have h2 : S.σ₁ i ^ 2 * (S.p i * ((S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i))) ≤
          (1 / (10 : ℝ) ^ 4) ^ 2 * 1 := by
        rw [hσ₁ i]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith [show S.σ₁ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) =
          S.σ₁ i ^ 2 * (S.p i * ((S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i))) by ring]
    have hd1 : avgFin (fun i ↦ (1 - S.p i) * quadPairDiv.δ₁ i ^ 2) ≤ 2 := by
      refine (avgFin_le_of_le fun i ↦ ?_).trans_eq (havg_c _)
      rw [quadPairDiv_δ₁ i]; linarith [hp i]
    linarith
  have hrHat_le : ∀ {Γ₃ : ℝ}, 0 < Γ₃ → Γ₃ ≤ 7 / 3 →
      rHatSharpB quadPairDiv S (lossGamma1 S witnessRB 2) Γ₃ ≤ qWitness := by
    intro Γ₃ hΓ₃_pos hΓ₃_le
    set τ := tauHatSharpB quadPairDiv S (lossGamma1 S witnessRB 2) Γ₃
    have hmaxB_hi : (Finset.univ.sup' Finset.univ_nonempty fun e : Fin 2 × Fin 2 ↦
        finTwoAsymmMixingGraph.B e.1 e.2) ≤ 2 / 3 := by
      have hB : finTwoAsymmMixingGraph.B =
          Matrix.of ![![(1 / 2 : ℝ), 1 / 3], ![1 / 2, 2 / 3]] := rfl
      refine Finset.sup'_le _ _ fun ⟨a, b⟩ _ ↦ ?_
      rw [hB]; fin_cases a <;> fin_cases b <;> norm_num
    have hsupB_pos : 0 < Finset.univ.sup' Finset.univ_nonempty fun e : Fin 2 × Fin 2 ↦
        finTwoAsymmMixingGraph.B e.1 e.2 :=
      (finTwoAsymmMixingGraph.B_diag_pos 0).trans_le
        (Finset.le_sup' (f := fun e : Fin 2 × Fin 2 ↦ finTwoAsymmMixingGraph.B e.1 e.2)
          (Finset.mem_univ ((0, 0) : Fin 2 × Fin 2)))
    have hmaxB_sq : (Finset.univ.sup' Finset.univ_nonempty fun e : Fin 2 × Fin 2 ↦
        finTwoAsymmMixingGraph.B e.1 e.2) ^ 2 ≤ 4 / 9 := by nlinarith
    have hG1_pos : 0 < lossGamma1 S witnessRB 2 :=
      zero_lt_one.trans (one_lt_lossGamma1 S witnessRB hrtB_lt (by norm_num))
    have hk2_pos : 0 < kappa2 quadPairDiv S := by linarith [kappa2_ge_three quadPairDiv S]
    have hτ_eq : τ = ((4 : ℝ) / (9 * ((2 : ℝ) - 1) * kappa2 quadPairDiv S *
        lossGamma1 S witnessRB 2 * Γ₃ * (Finset.univ.sup' Finset.univ_nonempty
          fun e : Fin 2 × Fin 2 ↦ finTwoAsymmMixingGraph.B e.1 e.2) ^ 2)) *
          ((6 / 25 * (2 / 5)) / (3 / 5 * (3 / 5))) := by
      change (2 * (2 : ℝ) / (9 * ((2 : ℝ) - 1) * kappa2 quadPairDiv S *
          lossGamma1 S witnessRB 2 * Γ₃ * (Finset.univ.sup' Finset.univ_nonempty
            fun e : Fin 2 × Fin 2 ↦ finTwoAsymmMixingGraph.B e.1 e.2) ^ 2)) *
          (((@Matrix.minVecEntry (Fin 2) _ ⟨0⟩ fun i ↦ phiHat S i * piHat S i) *
            @Matrix.minVecEntry (Fin 2) _ ⟨0⟩ (piHat S)) /
            (@Matrix.maxVecEntry (Fin 2) _ ⟨0⟩ (phiHat S) *
              @Matrix.maxVecEntry (Fin 2) _ ⟨0⟩ (piHat S))) = _
      rw [hw, hpiMin, hphiMax, hpiMax]; norm_num
    have hden_le : 9 * ((2 : ℝ) - 1) * kappa2 quadPairDiv S * lossGamma1 S witnessRB 2 * Γ₃ *
        (Finset.univ.sup' Finset.univ_nonempty fun e : Fin 2 × Fin 2 ↦
          finTwoAsymmMixingGraph.B e.1 e.2) ^ 2 ≤
        9 * 1 * 10 * (5 * (10 : ℝ) ^ 6) * (7 / 3) * (4 / 9) := by
      have h1 := mul_le_mul hk2_le hG1_le hG1_pos.le (by norm_num)
      have h2 := mul_le_mul h1 hΓ₃_le hΓ₃_pos.le (by positivity)
      have h3 := mul_le_mul h2 hmaxB_sq (sq_nonneg _) (by positivity)
      linarith
    have hden_pos : 0 < 9 * ((2 : ℝ) - 1) * kappa2 quadPairDiv S *
        lossGamma1 S witnessRB 2 * Γ₃ *
        (Finset.univ.sup' Finset.univ_nonempty fun e : Fin 2 × Fin 2 ↦
          finTwoAsymmMixingGraph.B e.1 e.2) ^ 2 := by positivity
    have hτ_lb : 4 * qWitness * (1 - qWitness) ≤ τ := by
      have hq4 : 4 * qWitness * (1 - qWitness) ≤
          (4 / (9 * 1 * 10 * (5 * (10 : ℝ) ^ 6) * (7 / 3) * (4 / 9))) *
            ((6 / 25 * (2 / 5)) / (3 / 5 * (3 / 5))) := by norm_num [qWitness]
      refine hq4.trans ?_; rw [hτ_eq]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) hden_pos hden_le) (by norm_num)
    rw [rHatSharpB_def]
    change (1 + Real.sqrt (max 0 (1 - τ))) / 2 ≤ qWitness
    by_cases h1τ : 1 - τ ≤ 0
    · rw [max_eq_left h1τ, Real.sqrt_zero]; linarith [half_le_qWitness]
    · push Not at h1τ; rw [max_eq_right h1τ.le]
      have hsq : Real.sqrt (1 - τ) ≤ 2 * qWitness - 1 :=
        Real.sqrt_le_iff.mpr ⟨by linarith [half_le_qWitness], by nlinarith [hτ_lb]⟩
      linarith
  exact ⟨hphi, hpi, hrtA_lt, hrtB_lt, hrtB_lb, hrtB_lt.le, hk7_le, hG1_le, hk2_le, hrHat_le⟩

private lemma consensusErrVec_zero_one_pos_of_params {D B : Fin 2 → ℕ}
    (hD_pos : ∀ i, 1 ≤ D i) (hB : ∀ i, 1 ≤ B i) (hBD : ∀ i, B i ≤ D i)
    (hD : ∀ i, D i = 4) (σ₀ σ₁ : Fin 2 → ℝ)
    (hσ₀_pos : ∀ i, 0 < σ₀ i) (hσ₁_pos : ∀ i, 0 < σ₁ i)
    (hσ₀ : ∀ i, σ₀ i = 1) (hσ₁ : ∀ i, σ₁ i = 1 / (10 : ℝ) ^ 4)
    (p : Fin 2 → ℝ) (hp0 : ∀ i, 0 < p i) (hp_le : ∀ i, p i ≤ 1) (hp1 : ∀ i, p i < 1)
    (η : ℕ → Fin 2 → ℝ) (hη : ∀ k i, 0 ≤ η k i) :
    let S := mkInfinitePiSpodGTProcess quadPairLoss finTwoAsymmMixingGraph D B
      hD_pos hB hBD σ₀ σ₁ hσ₀_pos hσ₁_pos p hp0 hp_le pHatWitness
      pHatWitness_pos pHatWitness_le_one
      η hη witnessX0 witnessNoiseAmp e0Vec witnessNoise_le
    0 < consensusErrVec S 0 1 := by
  intro S
  have : IsProbabilityMeasure (prodMeasure p hp0 hp_le
      pHatWitness pHatWitness_pos pHatWitness_le_one) := S.prob
  have hpi_eq := (finTwoAsymmMixingGraph_statVecs S (fun _ _ ↦ rfl)).2
  let s : Finset (ProdIndex 2) := {(0, 0, 0, 0), (0, 0, 1, 1)}
  let val : ProdIndex 2 → Bool := fun idx ↦ decide (idx.2.2.1 = 0)
  let A : Set (ProdOmega 2) := Set.pi s fun idx ↦ {val idx}
  have hA_meas : MeasurableSet A :=
    MeasurableSet.pi s.countable_toSet fun idx _ ↦ measurableSet_singleton _
  have hA_prob : 0 < (prodMeasure p hp0 hp_le
      pHatWitness pHatWitness_pos pHatWitness_le_one).real A := by
    rw [prodMeasure_real_pi]
    have hne : ((0, 0, (0 : Fin 2), (0 : Fin 2)) : ProdIndex 2) ≠ (0, 0, 1, 1) := by decide
    have hprod : ∏ idx ∈ s, (coordMeas p hp0 hp_le
          pHatWitness pHatWitness_pos pHatWitness_le_one idx).real
          {val idx} = p 0 * (1 - p 1) := by
      dsimp only [s]
      rw [Finset.prod_pair hne]
      have h0 : (coordMeas p hp0 hp_le pHatWitness
            pHatWitness_pos pHatWitness_le_one
            (0, 0, 0, 0)).real {val (0, 0, 0, 0)} = p 0 := by
        change (ProbabilityTheory.bernoulliMeasure true false
          (pUnit p hp0 hp_le 0)).real {true} = p 0
        rw [bernoulliMeasure_real_singleton, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        rfl
      have h1 : (coordMeas p hp0 hp_le pHatWitness
            pHatWitness_pos pHatWitness_le_one
            (0, 0, 1, 1)).real {val (0, 0, 1, 1)} = 1 - p 1 := by
        change (ProbabilityTheory.bernoulliMeasure true false
          (pUnit p hp0 hp_le 1)).real {false} = 1 - p 1
        rw [bernoulliMeasure_real_singleton,
          ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)]
        rfl
      rw [h0, h1]
    rw [hprod]
    exact mul_pos (hp0 0) (sub_pos.mpr (hp1 1))
  have hf_int : Integrable (fun ω ↦ weightedRowNormSq (piHat S)
      (fun i ↦ (piHat S i)⁻¹ • S.Y 0 ω i - (2 : ℝ) • yBar S 0 ω))
      (prodMeasure p hp0 hp_le
        pHatWitness pHatWitness_pos pHatWitness_le_one) :=
    integrable_finsetSum _ fun i _ ↦ ((((Y_memLp S 0 i).const_smul (piHat S i)⁻¹).sub
      ((yBar_memLp S 0).const_smul (2 : ℝ))).integrable_norm_pow two_ne_zero).const_mul _
  have hf_nn : ∀ ω, 0 ≤ weightedRowNormSq (piHat S)
      (fun i ↦ (piHat S i)⁻¹ • S.Y 0 ω i - (2 : ℝ) • yBar S 0 ω) := fun ω ↦
    weightedRowNormSq_nonneg (fun i ↦ (piHat_pos S i).le) _
  have hc : ∀ ω ∈ A, (128 / 5 : ℝ) ≤ weightedRowNormSq (piHat S)
      (fun i ↦ (piHat S i)⁻¹ • S.Y 0 ω i - (2 : ℝ) • yBar S 0 ω) := by
    intro ω hω
    have h0mem : ω (0, 0, 0, 0) = true := by
      have h := hω (0, 0, 0, 0) (Finset.mem_insert_self _ _)
      simpa [val] using h
    have h1mem : ω (0, 0, 1, 1) = false := by
      have h := hω (0, 0, 1, 1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simpa [val] using h
    have hv0 : vFun 0 ω 0 = 1 := by simp [vFun_def, h0mem]
    have hv1 : vFun 0 ω 1 = 0 := by simp [vFun_def, h1mem]
    have hY1 : S.Y 0 ω 1 = 0 := by
      change vFun 0 ω 1 • gOfX quadPairLoss D B σ₀ σ₁ witnessNoiseAmp e0Vec 0 ω 1
        (witnessX0 1) = 0
      rw [hv1, zero_smul]
    have hyBar : yBar S 0 ω = (1 / 2 : ℝ) • S.Y 0 ω 0 := by
      rw [yBar_def, Fin.sum_univ_two, hY1, add_zero]; norm_num
    have hns_le : |gradNoiseScale quadPairLoss D B σ₀ σ₁ witnessNoiseAmp 0 (witnessX0 0)| ≤ 1 := by
      rw [gradNoiseScale_def]
      have hamp : witnessNoiseAmp 0 = 1 := rfl
      have hB0_ge : (1 : ℝ) ≤ B 0 := by exact_mod_cast hB 0
      have hB0_le : (B 0 : ℝ) ≤ 4 := by exact_mod_cast (hD 0 ▸ hBD 0)
      have hD0 : (D 0 : ℝ) = 4 := by rw [hD 0]; norm_num
      have hcoeff_nn : 0 ≤ (1 - (B 0 : ℝ) / D 0) / B 0 :=
        div_nonneg (sub_nonneg.mpr (by rw [hD0]; linarith)) (by linarith)
      have hcoeff_le : (1 - (B 0 : ℝ) / D 0) / B 0 ≤ 3 / 4 := by
        rw [hD0]
        calc (1 - (B 0 : ℝ) / 4) / (B 0 : ℝ)
            ≤ (1 - (1 : ℝ) / 4) / (1 : ℝ) := by
              refine div_le_div₀ (by norm_num) ?_ zero_lt_one hB0_ge
              linarith
          _ = 3 / 4 := by norm_num
      have hprod_le : ((1 - (B 0 : ℝ) / D 0) / B 0) *
          (σ₀ 0 ^ 2 + σ₁ 0 ^ 2 * ‖globalGrad quadPairLoss (witnessX0 0)‖ ^ 2) ≤ 1 := by
        rw [hσ₀ 0, hσ₁ 0, quadPairLoss_globalGrad, witnessX0_zero_norm_sq]
        nlinarith
      rw [hamp, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
    have hY0_norm : 8 ≤ ‖S.Y 0 ω 0‖ := by
      have hY0 : S.Y 0 ω 0 = (10 : ℝ) • e0Vec +
          (radFun 0 ω 0 * gradNoiseScale quadPairLoss D B σ₀ σ₁ witnessNoiseAmp 0 (witnessX0 0)) •
            e0Vec := by
        change vFun 0 ω 0 • (quadPairLoss.gradF 0 (witnessX0 0) + _) = _
        rw [hv0, one_smul, quadPairLoss_gradF_zero]
        have hx0 : witnessX0 0 = (11 : ℝ) • e0Vec := rfl
        rw [hx0]
        congr 1
        rw [show (11 : ℝ) • e0Vec - e0Vec = (10 : ℝ) • e0Vec by module]
      have hrad_le : ‖(radFun 0 ω 0 *
          gradNoiseScale quadPairLoss D B σ₀ σ₁ witnessNoiseAmp 0 (witnessX0 0)) • e0Vec‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, radFun_abs, one_mul, norm_e0Vec, mul_one]
        exact hns_le
      have h10 : ‖(10 : ℝ) • e0Vec‖ = 10 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_e0Vec, mul_one]
      have htri : ‖(10 : ℝ) • e0Vec‖ ≤ ‖S.Y 0 ω 0‖ +
          ‖(radFun 0 ω 0 * gradNoiseScale quadPairLoss D B σ₀ σ₁ witnessNoiseAmp 0
            (witnessX0 0)) • e0Vec‖ := by
        calc ‖(10 : ℝ) • e0Vec‖
            = ‖S.Y 0 ω 0 - (radFun 0 ω 0 *
                gradNoiseScale quadPairLoss D B σ₀ σ₁ witnessNoiseAmp 0 (witnessX0 0)) •
                  e0Vec‖ := by
              rw [hY0, add_sub_cancel_right]
          _ ≤ ‖S.Y 0 ω 0‖ + ‖(radFun 0 ω 0 *
                gradNoiseScale quadPairLoss D B σ₀ σ₁ witnessNoiseAmp 0 (witnessX0 0)) •
                  e0Vec‖ :=
              norm_sub_le _ _
      linarith
    have hterm1 : (128 / 5 : ℝ) ≤
        piHat S 1 * ‖(piHat S 1)⁻¹ • S.Y 0 ω 1 - (2 : ℝ) • yBar S 0 ω‖ ^ 2 := by
      rw [hpi_eq, hY1, smul_zero, zero_sub, norm_neg, hyBar, smul_smul]
      norm_num [Matrix.cons_val_one]
      nlinarith
    have hterm0 : 0 ≤ piHat S 0 * ‖(piHat S 0)⁻¹ • S.Y 0 ω 0 - (2 : ℝ) • yBar S 0 ω‖ ^ 2 :=
      mul_nonneg (piHat_pos S 0).le (sq_nonneg _)
    calc (128 / 5 : ℝ)
        ≤ piHat S 0 * ‖(piHat S 0)⁻¹ • S.Y 0 ω 0 - (2 : ℝ) • yBar S 0 ω‖ ^ 2 +
            piHat S 1 * ‖(piHat S 1)⁻¹ • S.Y 0 ω 1 - (2 : ℝ) • yBar S 0 ω‖ ^ 2 := by
          linarith
      _ = weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • S.Y 0 ω i - (2 : ℝ) • yBar S 0 ω) := by
          rw [weightedRowNormSq_def, Fin.sum_univ_two]
  rw [consensusErrVec_one]
  exact lt_of_lt_of_le (mul_pos (by norm_num) hA_prob)
    (integral_ge_const_mul_real_of_nonneg hf_int hf_nn hA_meas hc)

end WitnessParameters

section ConstantStepWitness

/-- Mini-batch sizes `B = ![3, 3]` for the constant-step witness. -/
def witnessB1 : Fin 2 → ℕ := ![3, 3]

/-- Participation probabilities `p = ![qWitness, qWitness]` for the constant-step witness. -/
def witnessP1 : Fin 2 → ℝ := ![qWitness, qWitness]

lemma witnessD_pos (i : Fin 2) : 1 ≤ witnessD i := by fin_cases i <;> decide
lemma witnessB1_pos (i : Fin 2) : 1 ≤ witnessB1 i := by fin_cases i <;> decide
lemma witnessB1_le_D (i : Fin 2) : witnessB1 i ≤ witnessD i := by fin_cases i <;> decide
lemma witnessSigma0_pos (i : Fin 2) : 0 < witnessSigma0 i := by
  fin_cases i <;> norm_num [witnessSigma0]
lemma witnessSigma1_pos (i : Fin 2) : 0 < witnessSigma1 i := by
  fin_cases i <;> norm_num [witnessSigma1]
lemma witnessP1_pos (i : Fin 2) : 0 < witnessP1 i := by
  fin_cases i <;> exact qWitness_pos
lemma witnessP1_le_one (i : Fin 2) : witnessP1 i ≤ 1 := by
  fin_cases i <;> exact qWitness_lt_one.le

/-- Zero-step-size template sharing `(D, B, σ₀, σ₁, p, p̂)` with `witnessS1` to extract the exact
step-size threshold `lrBoundLossSharp` without circularity. -/
def witnessS0 :
    SpodGTProcess quadPairLoss finTwoAsymmMixingGraph
      (prodMeasure witnessP1 witnessP1_pos witnessP1_le_one
        pHatWitness pHatWitness_pos pHatWitness_le_one) :=
  mkInfinitePiSpodGTProcess quadPairLoss finTwoAsymmMixingGraph witnessD witnessB1
    witnessD_pos witnessB1_pos witnessB1_le_D witnessSigma0 witnessSigma1
    witnessSigma0_pos witnessSigma1_pos witnessP1 witnessP1_pos witnessP1_le_one
    pHatWitness pHatWitness_pos pHatWitness_le_one
    (fun _ _ ↦ 0) (fun _ _ ↦ le_rfl) witnessX0 witnessNoiseAmp e0Vec witnessNoise_le

/-- Heterogeneous constant learning rate `η_0 = lrBoundLossSharp / 2`, `η_1 = (3 / 4) η_0`. -/
def witnessEta1 : ℕ → Fin 2 → ℝ := fun _ i ↦
  (if i = 0 then (1 : ℝ) else 3 / 4) *
    (lrBoundLossSharp quadPairDiv witnessS0 witnessRA witnessRB 2 2 / 2)

lemma witnessEta1_nonneg (k : ℕ) (i : Fin 2) : 0 ≤ witnessEta1 k i := by
  have ⟨_, _, hrtA, hrtB, _, _, _, _, _, _⟩ := asymm_witness_rate_bounds witnessS0
    (fun _ _ ↦ rfl) (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by fin_cases i <;> exact half_le_qWitness)
  have hpos := lrBoundLossSharp_pos quadPairDiv witnessS0 witnessRA witnessRB hrtA hrtB
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 2)
  rw [witnessEta1]
  fin_cases i <;> positivity

/-- Non-degenerate constant-step `SpodGTProcess` on `finTwoAsymmMixingGraph` and `quadPairLoss`. -/
def witnessS1 :
    SpodGTProcess quadPairLoss finTwoAsymmMixingGraph
      (prodMeasure witnessP1 witnessP1_pos witnessP1_le_one
        pHatWitness pHatWitness_pos pHatWitness_le_one) :=
  mkInfinitePiSpodGTProcess quadPairLoss finTwoAsymmMixingGraph witnessD witnessB1
    witnessD_pos witnessB1_pos witnessB1_le_D witnessSigma0 witnessSigma1
    witnessSigma0_pos witnessSigma1_pos witnessP1 witnessP1_pos witnessP1_le_one
    pHatWitness pHatWitness_pos pHatWitness_le_one
    witnessEta1 witnessEta1_nonneg witnessX0 witnessNoiseAmp e0Vec witnessNoise_le

/-- Joint intended-domain non-vacuity witness for `Proposition 4.9`
(`lossDescent_constraints_sharp`) and `Theorem 4.10` (`convergence_constantLR`,
`convergence_asymptotic_limsup_constantLR`) on the asymmetric directed graph
`finTwoAsymmMixingGraph` (`φ̂ ≠ π̂`) with heterogeneous loss `quadPairLoss`, heterogeneous
initial models (`ς_0^(0) > 0`), sporadic client/edge participation, mini-batch variance,
heterogeneous learning rates, positive initial optimality gap `50`, positive initial tracking
consensus error (`ς_1^(0) > 0`), and positive asymptotic stationarity gap. -/
theorem asymm_prop49_and_thm410_witness :
    phiHat witnessS1 ≠ piHat witnessS1 ∧
      (globalF quadPairLoss (weightedAvg (phiHat witnessS1) witnessS1.x₀) -
        FStar quadPairLoss = 50) ∧
      0 < consensusErrVec witnessS1 0 0 ∧
      0 < consensusErrVec witnessS1 0 1 ∧
      0 < asymptoticGap quadPairDiv witnessS1 witnessRA witnessRB 2 2 ∧
      (∀ k : ℕ, ((k : ℝ) + 1)⁻¹ *
          ∑ r ∈ Finset.range (k + 1), ∫ ω, ‖globalGrad quadPairLoss (xBar witnessS1 r ω)‖ ^ 2 ∂
            (prodMeasure witnessP1 witnessP1_pos witnessP1_le_one
              pHatWitness pHatWitness_pos pHatWitness_le_one) ≤
        (globalF quadPairLoss (weightedAvg (phiHat witnessS1) witnessS1.x₀) -
            FStar quadPairLoss) /
          (qSharp witnessS1 witnessRB 2 2 * maxEta witnessS1 0 * ((k : ℝ) + 1)) +
          convInitModelCoeff witnessS1 witnessRA witnessRB 2 2 *
            consensusErrVec witnessS1 0 0 / ((k : ℝ) + 1) +
          convInitGTCoeff witnessS1 witnessRA witnessRB 2 2 *
            consensusErrVec witnessS1 0 1 / ((k : ℝ) + 1) +
          asymptoticGap quadPairDiv witnessS1 witnessRA witnessRB 2 2) ∧
      Filter.limsup (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ *
          ∑ r ∈ Finset.range (k + 1), ∫ ω, ‖globalGrad quadPairLoss (xBar witnessS1 r ω)‖ ^ 2 ∂
            (prodMeasure witnessP1 witnessP1_pos witnessP1_le_one
              pHatWitness pHatWitness_pos pHatWitness_le_one)) atTop ≤
        asymptoticGap quadPairDiv witnessS1 witnessRA witnessRB 2 2 := by
  obtain ⟨hphi, hpi, hrtA, hrtB, _, _, _, hG1_le, _, hrHat⟩ :=
    asymm_witness_rate_bounds witnessS1 (fun _ _ ↦ rfl) (fun i ↦ by fin_cases i <;> rfl)
      (fun i ↦ by fin_cases i <;> exact half_le_qWitness)
  obtain ⟨hw, hphiMax, _, _⟩ := asymm_statVec_extremes witnessS1 hphi hpi
  have hlr_eq : lrBoundLossSharp quadPairDiv witnessS1 witnessRA witnessRB 2 2 =
      lrBoundLossSharp quadPairDiv witnessS0 witnessRA witnessRB 2 2 :=
    lrBoundLossSharp_eq_of_shared_params quadPairDiv witnessRA witnessRB witnessS1 witnessS0
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) 2 2
  have hlr_pos : 0 < lrBoundLossSharp quadPairDiv witnessS1 witnessRA witnessRB 2 2 :=
    lrBoundLossSharp_pos quadPairDiv witnessS1 witnessRA witnessRB hrtA hrtB
      (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 2)
  have hconst : ∀ k i, witnessS1.η k i = witnessS1.η 0 i := fun _ _ ↦ rfl
  have hhet : ∀ i, 1 / (2 : ℝ) ≤ avgFin (witnessS1.η 0) / witnessS1.η 0 i := fun i ↦ by
    set η₀ := lrBoundLossSharp quadPairDiv witnessS0 witnessRA witnessRB 2 2 / 2
    have hη₀_pos : 0 < η₀ := by dsimp only [η₀]; linarith [hlr_eq]
    have hη0 : witnessS1.η 0 0 = η₀ := by
      change witnessEta1 0 0 = η₀; rw [witnessEta1]; simp [η₀]
    have hη1 : witnessS1.η 0 1 = (3 / 4 : ℝ) * η₀ := by
      change witnessEta1 0 1 = (3 / 4 : ℝ) * η₀; rw [witnessEta1]; simp [η₀]
    have havg : avgFin (witnessS1.η 0) = (7 / 8 : ℝ) * η₀ := by
      rw [avgFin_def, Fin.sum_univ_two, hη0, hη1]; norm_num; ring
    rw [havg]
    fin_cases i
    · change 1 / (2 : ℝ) ≤ 7 / 8 * η₀ / witnessS1.η 0 0
      rw [hη0]; field_simp [hη₀_pos.ne']; norm_num
    · change 1 / (2 : ℝ) ≤ 7 / 8 * η₀ / witnessS1.η 0 1
      rw [hη1]; field_simp [hη₀_pos.ne']; norm_num
  have hG1_pos : 0 < lossGamma1 witnessS1 witnessRB 2 :=
    zero_lt_one.trans (one_lt_lossGamma1 witnessS1 witnessRB hrtB (by norm_num))
  have hp_req : ∀ i, 1 - (2 : ℝ) * (@Matrix.minVecEntry (Fin 2) _ ⟨⟨0, by omega⟩⟩
        fun j ↦ phiHat witnessS1 j * piHat witnessS1 j) /
      (9 * lossGamma1 witnessS1 witnessRB 2 * 2 * (@Matrix.maxVecEntry (Fin 2) _
        ⟨⟨0, by omega⟩⟩ (phiHat witnessS1)) * quadPairDiv.δ₁ i ^ 2) ≤ witnessS1.p i := fun i ↦ by
    have hdiv : (2 : ℝ) * (6 / 25) / (9 * (5 * (10 : ℝ) ^ 6) * 2 * (3 / 5) * 4) ≤
        (2 : ℝ) * (6 / 25) / (9 * lossGamma1 witnessS1 witnessRB 2 * 2 * (3 / 5) * 4) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have h1 : lossGamma1 witnessS1 witnessRB 2 * 2 ≤ 5 * (10 : ℝ) ^ 6 * 2 := by linarith
      nlinarith
    have hq1 : 1 - (2 : ℝ) * (6 / 25) / (9 * (5 * (10 : ℝ) ^ 6) * 2 * (3 / 5) * 4) ≤ qWitness := by
      norm_num [qWitness]
    have hp_val : witnessS1.p i = qWitness := by fin_cases i <;> rfl
    have hδ : quadPairDiv.δ₁ i = 2 := quadPairDiv_δ₁ i
    rw [hw, hphiMax, hδ, hp_val]
    linarith
  have hB_req : ∀ i, (witnessS1.D i : ℝ) / (1 + (2 : ℝ) * (@Matrix.minVecEntry (Fin 2) _
        ⟨⟨0, by omega⟩⟩ fun j ↦ phiHat witnessS1 j * piHat witnessS1 j) /
      (6 * lossGamma1 witnessS1 witnessRB 2 * 2 * (@Matrix.maxVecEntry (Fin 2) _
        ⟨⟨0, by omega⟩⟩ (phiHat witnessS1)) * witnessS1.σ₁ i ^ 2) * witnessS1.D i) ≤
      witnessS1.B i := fun i ↦ by
    have hD : (witnessS1.D i : ℝ) = 4 := by
      change ((witnessD i : ℕ) : ℝ) = 4; fin_cases i <;> norm_num [witnessD]
    have hB : (witnessS1.B i : ℝ) = 3 := by
      change ((witnessB1 i : ℕ) : ℝ) = 3; fin_cases i <;> norm_num [witnessB1]
    have hσ : witnessS1.σ₁ i = 1 / (10 : ℝ) ^ 4 := by
      change witnessSigma1 i = 1 / (10 : ℝ) ^ 4; fin_cases i <;> norm_num [witnessSigma1]
    rw [hw, hphiMax, hD, hB, hσ]
    have hden_ge : (1 : ℝ) ≤ (2 : ℝ) * (6 / 25) /
        (6 * lossGamma1 witnessS1 witnessRB 2 * 2 * (3 / 5) * (1 / (10 : ℝ) ^ 4) ^ 2) * 4 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) * (6 / 25) /
          (6 * (5 * (10 : ℝ) ^ 6) * 2 * (3 / 5) * (1 / (10 : ℝ) ^ 4) ^ 2) * 4 := by norm_num
      have hdiv : (2 : ℝ) * (6 / 25) /
            (6 * (5 * (10 : ℝ) ^ 6) * 2 * (3 / 5) * (1 / (10 : ℝ) ^ 4) ^ 2) ≤
          (2 : ℝ) * (6 / 25) /
            (6 * lossGamma1 witnessS1 witnessRB 2 * 2 * (3 / 5) * (1 / (10 : ℝ) ^ 4) ^ 2) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        have h2 := hG1_le
        have h3 : (0 : ℝ) < (1 / (10 : ℝ) ^ 4) ^ 2 := by positivity
        nlinarith
      linarith
    have hdiv_le : (4 : ℝ) / (1 + (2 : ℝ) * (6 / 25) /
          (6 * lossGamma1 witnessS1 witnessRB 2 * 2 * (3 / 5) * (1 / (10 : ℝ) ^ 4) ^ 2) * 4) ≤
        (4 : ℝ) / (1 + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hpHat_req : ∀ i j, rHatSharpB quadPairDiv witnessS1 (lossGamma1 witnessS1 witnessRB 2) 2 ≤
      witnessS1.pHat i j := fun i j ↦ (hrHat (by norm_num) (by norm_num)).trans_eq rfl
  have hη_req : ∀ i, witnessS1.η 0 i <
      lrBoundLossSharp quadPairDiv witnessS1 witnessRA witnessRB 2 2 := fun i ↦ by
    change witnessEta1 0 i < _
    rw [witnessEta1, ← hlr_eq]
    fin_cases i
    · simp; linarith
    · simp; linarith
  have hne : phiHat witnessS1 ≠ piHat witnessS1 :=
    finTwoAsymmMixingGraph_phiHat_ne_piHat witnessS1 (fun _ _ ↦ rfl)
  have hopt_gap :
      globalF quadPairLoss (weightedAvg (phiHat witnessS1) witnessS1.x₀) -
        FStar quadPairLoss = 50 := by
    have hx : witnessS1.x₀ = witnessX0 := rfl
    rw [hphi, hx, witnessX0_weightedAvg, quadPairLoss_globalF, quadPairLoss_FStar, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num), norm_e0Vec, mul_one]
    norm_num
  have hce0_pos : 0 < consensusErrVec witnessS1 0 0 :=
    witness_consensusErrVec_zero_zero_pos witnessS1 (fun _ _ ↦ rfl) rfl
  have hce1_pos : 0 < consensusErrVec witnessS1 0 1 :=
    consensusErrVec_zero_one_pos_of_params witnessD_pos witnessB1_pos witnessB1_le_D
      (fun i ↦ by fin_cases i <;> rfl) witnessSigma0 witnessSigma1 witnessSigma0_pos
      witnessSigma1_pos (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
      witnessP1 witnessP1_pos witnessP1_le_one (fun i ↦ by fin_cases i <;> exact qWitness_lt_one)
      witnessEta1 witnessEta1_nonneg
  have hgap_pos : 0 < asymptoticGap quadPairDiv witnessS1 witnessRA witnessRB 2 2 := by
    rw [asymptoticGap_def]
    have hsq_nn : 0 ≤ convSqCoeff witnessS1 witnessRA witnessRB 2 2 *
        (avgSigma0Sq witnessS1 + 3 * avgDelta0Sq quadPairDiv witnessS1) *
        maxEta witnessS1 0 ^ 2 := by
      have h1 := (convSqCoeff_pos witnessS1 witnessRA witnessRB hrtA hrtB
        (Γ₂ := 2) (Γ₃ := 2) (by norm_num) (by norm_num)).le
      have h2 := avgSigma0Sq_nonneg witnessS1
      have h3 := avgDelta0Sq_nonneg quadPairDiv witnessS1
      positivity
    have hconst_pos := convConstCoeff_pos witnessS1 witnessRA witnessRB hrtA hrtB
      (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 2)
    have hdel_pos : 0 < avgDelta0Sq quadPairDiv witnessS1 := by
      rw [avgDelta0Sq_def, avgFin_def, Fin.sum_univ_two]
      have hp0 : witnessS1.p 0 = qWitness := rfl
      have hp1 : witnessS1.p 1 = qWitness := rfl
      have hd0 : quadPairDiv.δ₀ 0 = 2 := rfl
      have hd1 : quadPairDiv.δ₀ 1 = 2 := rfl
      rw [hp0, hp1, hd0, hd1]
      norm_num [qWitness]
    have hs0_nn := avgSigma0Sq_nonneg witnessS1
    linarith [mul_pos hconst_pos (by linarith : 0 < avgSigma0Sq witnessS1 +
      5 * avgDelta0Sq quadPairDiv witnessS1)]
  refine ⟨hne, hopt_gap, hce0_pos, hce1_pos, hgap_pos, ?_, ?_⟩
  · intro k
    exact convergence_constantLR quadPairDiv witnessS1 witnessRA witnessRB
      quadPairLoss_bddBelow hrtA hrtB (by norm_num) (by norm_num) hconst hhet
      hp_req hB_req hpHat_req hη_req k
  · exact (convergence_asymptotic_limsup_constantLR quadPairDiv witnessS1 witnessRA witnessRB
      quadPairLoss_bddBelow hrtA hrtB (by norm_num) (by norm_num) hconst hhet
      hp_req hB_req hpHat_req hη_req).2

end ConstantStepWitness

section VanishingScheduleWitness

/-- Horizon-indexed participation probabilities `p_K = max(1/2, 1 - 1 / √(K + 1))`. -/
def witnessKp (K : ℕ) : Fin 2 → ℝ :=
  fun _ ↦ max (1 / 2 : ℝ) (1 - 1 / Real.sqrt ((K : ℝ) + 1))

lemma witnessKp_pos (K : ℕ) (i : Fin 2) : 0 < witnessKp K i :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

lemma witnessKp_lt_one (K : ℕ) (i : Fin 2) : witnessKp K i < 1 := by
  have hs : 0 < Real.sqrt ((K : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  exact max_lt (by norm_num) (by linarith [one_div_pos.mpr hs])

lemma witnessKp_le_one (K : ℕ) (i : Fin 2) : witnessKp K i ≤ 1 :=
  (witnessKp_lt_one K i).le

/-- Horizon-indexed mini-batch sizes `B_K = min 4 ⌈4 / (1 + 4 / √(K + 1))⌉`. -/
def witnessKB (K : ℕ) : Fin 2 → ℕ :=
  fun _ ↦ min 4 (Nat.ceil ((4 : ℝ) / (1 + 4 / Real.sqrt ((K : ℝ) + 1))))

lemma witnessKB_pos (K : ℕ) (i : Fin 2) : 1 ≤ witnessKB K i := by
  have hs : 0 < Real.sqrt ((K : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have h0 : 0 < (4 : ℝ) / (1 + 4 / Real.sqrt ((K : ℝ) + 1)) := by positivity
  exact le_min (by omega) (Nat.one_le_ceil_iff.mpr h0)

lemma witnessKB_le_D (K : ℕ) (i : Fin 2) : witnessKB K i ≤ witnessD i := by
  have hD : witnessD i = 4 := by fin_cases i <;> rfl
  rw [hD]; exact min_le_left _ _

/-- Horizon-indexed heterogeneous learning rates `(1, 4/3) / √(K + 1)`. -/
def witnessKeta (K : ℕ) : ℕ → Fin 2 → ℝ :=
  fun _ i ↦ (if i = 0 then (1 : ℝ) else 4 / 3) / Real.sqrt ((K : ℝ) + 1)

lemma witnessKeta_nonneg (K k : ℕ) (i : Fin 2) : 0 ≤ witnessKeta K k i := by
  have hs : 0 ≤ Real.sqrt ((K : ℝ) + 1) := Real.sqrt_nonneg _
  rw [witnessKeta]
  split_ifs <;> positivity

/-- Horizon-indexed `SpodGTProcess` family realizing `Corollary 4.11`. -/
def witnessSK (K : ℕ) :
    SpodGTProcess quadPairLoss finTwoAsymmMixingGraph
      (prodMeasure (witnessKp K) (witnessKp_pos K) (witnessKp_le_one K)
        pHatWitness pHatWitness_pos pHatWitness_le_one) :=
  mkInfinitePiSpodGTProcess quadPairLoss finTwoAsymmMixingGraph witnessD (witnessKB K)
    witnessD_pos (witnessKB_pos K) (witnessKB_le_D K) witnessSigma0 witnessSigma1
    witnessSigma0_pos witnessSigma1_pos (witnessKp K) (witnessKp_pos K) (witnessKp_le_one K)
    pHatWitness pHatWitness_pos pHatWitness_le_one
    (witnessKeta K) (witnessKeta_nonneg K) witnessX0 witnessNoiseAmp e0Vec witnessNoise_le

/-- Non-degenerate realization of `Corollary 4.11` (`corollary_vanishing_schedule`) on
`finTwoAsymmMixingGraph` (`φ̂ ≠ π̂`) and `quadPairLoss`: for all `K : ℕ`, initial optimality
error is `50`, both initial model and tracking consensus errors are strictly positive
(`consensusErrVec (witnessSK K) 0 0 > 0` and `consensusErrVec (witnessSK K) 0 1 > 0`), the
explicit `O(1 / √(K + 1))` finite-horizon rate holds for `K ≥ K₀`, and the Cesàro optimality
error tends to `0` as `K → ∞`. -/
theorem asymm_corollary_vanishing_witness :
    (∀ K, phiHat (witnessSK K) ≠ piHat (witnessSK K)) ∧
      (∀ K, globalF quadPairLoss (weightedAvg (phiHat (witnessSK K)) (witnessSK K).x₀) -
        FStar quadPairLoss = 50) ∧
      (∀ K, 0 < consensusErrVec (witnessSK K) 0 0) ∧
      (∀ K, 0 < consensusErrVec (witnessSK K) 0 1) ∧
      ∃ (K₀ : ℕ) (C_opt C_model C_model_sp C_init C_1 C_2 : ℝ),
        0 < C_opt ∧ 0 < C_model ∧ 0 < C_model_sp ∧ 0 < C_init ∧ 0 ≤ C_1 ∧ 0 ≤ C_2 ∧
        (∀ K ≥ K₀, ((K : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (K + 1),
            ∫ ω, ‖globalGrad quadPairLoss (xBar (witnessSK K) r ω)‖ ^ 2 ∂
              (prodMeasure (witnessKp K) (witnessKp_pos K) (witnessKp_le_one K)
                pHatWitness pHatWitness_pos pHatWitness_le_one) ≤
          C_opt * (globalF quadPairLoss
              (weightedAvg (phiHat (witnessSK 0)) (witnessSK 0).x₀) - FStar quadPairLoss) /
              Real.sqrt ((K : ℝ) + 1) +
            C_model * consensusErrVec (witnessSK K) 0 0 / ((K : ℝ) + 1) +
            C_model_sp * rho0A (witnessSK 0) * consensusErrVec (witnessSK K) 0 0 /
              Real.sqrt ((K : ℝ) + 1) +
            C_init * consensusErrVec (witnessSK K) 0 1 / ((K : ℝ) + 1) +
            C_1 * (avgFin (fun i ↦ (witnessSK 0).σ₀ i ^ 2 * (witnessSK K).p i) +
                5 * avgFin (fun i ↦ quadPairDiv.δ₀ i ^ 2)) / Real.sqrt ((K : ℝ) + 1) +
            C_2 * (avgFin (fun i ↦ (witnessSK 0).σ₀ i ^ 2 * (witnessSK K).p i) +
                5 * avgFin (fun i ↦ quadPairDiv.δ₀ i ^ 2)) /
              ((K : ℝ) + 1) ^ ((3 : ℝ) / 2)) ∧
        Tendsto (fun K : ℕ ↦ ((K : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (K + 1),
          ∫ ω, ‖globalGrad quadPairLoss (xBar (witnessSK K) r ω)‖ ^ 2 ∂
            (prodMeasure (witnessKp K) (witnessKp_pos K) (witnessKp_le_one K)
              pHatWitness pHatWitness_pos pHatWitness_le_one))
          atTop (𝓝 0) := by
  have ⟨_, _, hrtA0, hrtB0, _, _, _, _, _, _⟩ :=
    asymm_witness_rate_bounds (witnessSK 0) (fun _ _ ↦ rfl) (fun i ↦ by fin_cases i <;> rfl)
      (fun i ↦ le_max_left _ _)
  have hne : ∀ K, phiHat (witnessSK K) ≠ piHat (witnessSK K) := fun K ↦
    finTwoAsymmMixingGraph_phiHat_ne_piHat (witnessSK K) (fun _ _ ↦ rfl)
  have hopt : ∀ K, globalF quadPairLoss (weightedAvg (phiHat (witnessSK K)) (witnessSK K).x₀) -
      FStar quadPairLoss = 50 := fun K ↦ by
    obtain ⟨hphiK, _⟩ := finTwoAsymmMixingGraph_statVecs (witnessSK K) (fun _ _ ↦ rfl)
    have hxK : (witnessSK K).x₀ = witnessX0 := rfl
    rw [hphiK, hxK, witnessX0_weightedAvg, quadPairLoss_globalF, quadPairLoss_FStar, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num), norm_e0Vec, mul_one]
    norm_num
  have hce0 : ∀ K, 0 < consensusErrVec (witnessSK K) 0 0 := fun K ↦
    witness_consensusErrVec_zero_zero_pos (witnessSK K) (fun _ _ ↦ rfl) rfl
  have hce1 : ∀ K, 0 < consensusErrVec (witnessSK K) 0 1 := fun K ↦
    consensusErrVec_zero_one_pos_of_params witnessD_pos (witnessKB_pos K) (witnessKB_le_D K)
      (fun i ↦ by fin_cases i <;> rfl) witnessSigma0 witnessSigma1 witnessSigma0_pos
      witnessSigma1_pos (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
      (witnessKp K) (witnessKp_pos K) (witnessKp_le_one K) (witnessKp_lt_one K)
      (witnessKeta K) (witnessKeta_nonneg K)
  have hpHat_K : ∀ K i j, rHatSharpB quadPairDiv (witnessSK K)
      (lossGamma1 (witnessSK K) witnessRB 2) (max 2 ((4 / 3 : ℝ) / 1 + 1)) ≤
      (witnessSK K).pHat i j := fun K i j ↦ by
    have ⟨_, _, _, _, _, _, _, _, _, hrHat⟩ :=
      asymm_witness_rate_bounds (witnessSK K) (fun _ _ ↦ rfl) (fun l ↦ by fin_cases l <;> rfl)
        (fun l ↦ le_max_left _ _)
    have hmax_le : max 2 ((4 / 3 : ℝ) / 1 + 1) ≤ 7 / 3 := by norm_num
    have hmax_pos : 0 < max 2 ((4 / 3 : ℝ) / 1 + 1) := by norm_num
    exact (hrHat hmax_pos hmax_le).trans_eq rfl
  have hsched := corollary_vanishing_schedule quadPairDiv witnessRA witnessRB
    quadPairLoss_bddBelow (fun _ ↦ ProdOmega 2)
    (fun K ↦ prodMeasure (witnessKp K) (witnessKp_pos K) (witnessKp_le_one K)
      pHatWitness pHatWitness_pos pHatWitness_le_one)
    witnessSK (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ ↦ rfl)
    hrtA0 hrtB0 (by norm_num : (1 : ℝ) < 2) (c_lo := 1) (c_hi := 4 / 3) (c_p := 1) (c_B := 1)
    zero_lt_one (by norm_num) zero_le_one zero_le_one (fun _ _ _ ↦ rfl)
    (fun K i ↦ by
      change (1 : ℝ) / Real.sqrt ((K : ℝ) + 1) ≤ witnessKeta K 0 i
      rw [witnessKeta]
      split_ifs <;> exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
    (fun K i ↦ by
      change witnessKeta K 0 i ≤ (4 / 3 : ℝ) / Real.sqrt ((K : ℝ) + 1)
      rw [witnessKeta]
      split_ifs <;> exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
    (fun K i ↦ by
      change 1 - 1 / Real.sqrt ((K : ℝ) + 1) ≤ witnessKp K i
      exact le_max_right _ _)
    (fun K i ↦ by
      have hD : ((witnessSK 0).D i : ℝ) = 4 := by
        change ((witnessD i : ℕ) : ℝ) = 4; fin_cases i <;> norm_num [witnessD]
      have hs : 0 < Real.sqrt ((K : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hratio : (4 : ℝ) / (1 + 4 / Real.sqrt ((K : ℝ) + 1)) ≤ 4 :=
        div_le_self (by norm_num) (by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hs])
      have hceil : Nat.ceil ((4 : ℝ) / (1 + 4 / Real.sqrt ((K : ℝ) + 1))) ≤ 4 :=
        Nat.ceil_le.mpr (by simpa using hratio)
      have hmin_eq : min 4 (Nat.ceil ((4 : ℝ) / (1 + 4 / Real.sqrt ((K : ℝ) + 1)))) =
          Nat.ceil ((4 : ℝ) / (1 + 4 / Real.sqrt ((K : ℝ) + 1))) := min_eq_right hceil
      rw [hD]
      change (4 : ℝ) / (1 + 4 * 1 / Real.sqrt ((K : ℝ) + 1)) ≤
        ((witnessKB K i : ℕ) : ℝ)
      rw [witnessKB, hmin_eq]
      exact (show (4 : ℝ) / (1 + 4 * 1 / Real.sqrt ((K : ℝ) + 1)) =
        (4 : ℝ) / (1 + 4 / Real.sqrt ((K : ℝ) + 1)) by ring).trans_le (Nat.le_ceil _))
    hpHat_K
  exact ⟨hne, hopt, hce0, hce1, hsched⟩

end VanishingScheduleWitness

end

end Papers.arxiv_2602_00791

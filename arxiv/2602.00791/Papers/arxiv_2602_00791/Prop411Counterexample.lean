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

public import Papers.arxiv_2602_00791.ErrataCounterexamples

/-!
# Counterexamples to Verbatim `Lemma C.3` and `Proposition 4.9` in `arXiv:2602.00791v1`

Compiling Lean 4 counterexamples on genuine `SpodGTProcess`, `DecentralizedLoss`, `GradDiversity`,
and `MixingGraph` instances (satisfying every standing and local assumption `Assumptions 4.1–4.5`)
refuting verbatim `Lemma C.3`, the entrywise resolvent bound `∑ Ψ^t ≤ (1 - ρ_Ψ)⁻¹`, and verbatim
`Proposition 4.9`. For the `Corollary 4.11` model-consensus rate counterexample, see
`Papers.arxiv_2602_00791.Cor411Counterexample`.

## Main declarations

* `lemmaC3_verbatim_counterexample`: refutes verbatim `Lemma C.3` (`appendix.tex` `Eq. (37)`) under
  `η_i^(0) < lrBoundVerbatim` due to client-wise `φ̂_i η_i` averaging in `γ₀`/`ω₀` and the dropped
  `(L̄ / 2) E[‖x̄^(k+1) - x̄^(k)‖²]` smoothness term.
* `skewAsymmMixingGraph`: 2-client asymmetric directed `MixingGraph` with `φ̂ = ![1/5, 4/5]` and
  `π̂ = ![4/5, 1/5]` (uniform product `φ̂_i π̂_i = 4/25`).
* `prop49_verbatim_counterexample`: refutes both `(I - Ψ)⁻¹ ≤ (1 - ρ_Ψ)⁻¹` (`appendix.tex` lines
  1239, 1287) and verbatim `Proposition 4.9` (`example_paper.tex` lines 533–547) on a genuine
  `SpodGTProcess` satisfying every hypothesis of `Proposition 4.8` and `Proposition 4.9`.

## Source correspondence

Counterexamples to `example_paper.tex` (`Proposition 4.9`,
`Theorem 4.10`) and `appendix.tex` (`Lemma C.3`,
`Appendix G.2`, `Appendix H`).

## Formalization Notes

Each theorem corresponds directly to a numbered entry in `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section ErratumC3

/-- Counterexample to verbatim `Lemma C.3` (`appendix.tex` `Eq. (37)`, which averages `φ̂_i η_i`
client-wise in `γ₀`/`ω₀` instead of using `max_i(φ̂_i η_i)` and drops the `(L̄/2) E[‖x̄^(k+1) -
x̄^(k)‖²]` smoothness term): on `finTwoSymmMixingGraph`, `quadPairLoss`, `quadPairDiv`,
`p = ![1, 1/10]`, `B = D = 1`, `p̂ = 1`, `x₀ = fun _ ↦ e₀`, `η = ![1/1000, 0] < lrBoundVerbatim`,
at `k = 0`, the exact LHS equals `1 - 1/20000 + 1/80000000` while the literal RHS equals
`1 - 7/40000`. -/
theorem lemmaC3_verbatim_counterexample :
    let p : Fin 2 → ℝ := ![1, 1 / 10]
    let pHat : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let μ := prodMeasure p (fun i ↦ by fin_cases i <;> norm_num [p])
      (fun i ↦ by fin_cases i <;> norm_num [p]) pHat (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    let η : ℕ → Fin 2 → ℝ := fun _ ↦ ![1 / 1000, 0]
    let S := mkInfinitePiSpodGTProcess quadPairLoss finTwoSymmMixingGraph ![1, 1] ![1, 1]
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) ![1, 1] ![1, 1]
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      p (fun i ↦ by fin_cases i <;> norm_num [p]) (fun i ↦ by fin_cases i <;> norm_num [p])
      pHat (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      η (fun _ i ↦ by fin_cases i <;> norm_num [η]) (fun _ ↦ e0Vec) ![0, 0] e0Vec
      (fun i ↦ by fin_cases i <;> norm_num)
    let R_A := completeDirectedRouting finTwoSymmMixingGraph_A_pos
    let R_B := completeDirectedRouting finTwoSymmMixingGraph_B_pos
    (∀ i, S.η 0 i < lrBoundVerbatim quadPairDiv S R_A R_B) ∧
      ∫ ω, globalF quadPairLoss (xBar S 0 ω) ∂μ -
          gamma0 quadPairDiv S 0 * ∫ ω, ‖globalGrad quadPairLoss (xBar S 0 ω)‖ ^ 2 ∂μ +
        psi01 S 0 * ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X 0 ω i - xBar S 0 ω) ∂μ +
        psi02 S R_B 0 * ∫ ω, weightedRowNormSq (piHat S)
          (fun i ↦ (piHat S i)⁻¹ • S.Y 0 ω i - (2 : ℝ) • yBar S 0 ω) ∂μ +
        omega0 quadPairDiv S 0 <
      ∫ ω, globalF quadPairLoss (xBar S 1 ω) ∂μ := by
  intro p pHat μ η S R_A R_B
  have _ : IsProbabilityMeasure μ := S.prob
  obtain ⟨hphi, hpi⟩ := finTwoSymmMixingGraph_statVecs S rfl
  obtain ⟨_, _, hr0A, hr0B, hrtA, hrtB, hk3, _, _⟩ :=
    finTwoSymm_rates_one S (fun _ _ ↦ rfl) R_A R_B rfl rfl
  have hS_p : S.p 0 = 1 ∧ S.p 1 = 1 / 10 := ⟨rfl, rfl⟩
  have hS_BDσ : ∀ i : Fin 2, (S.B i : ℝ) = 1 ∧ (S.D i : ℝ) = 1 ∧ S.σ₀ i = 1 ∧ S.σ₁ i = 1 :=
    fun i ↦ by fin_cases i <;> exact ⟨Nat.cast_one, Nat.cast_one, rfl, rfl⟩
  have hS_η : S.η 0 0 = 1 / 1000 ∧ S.η 0 1 = 0 := ⟨rfl, rfl⟩
  have hk4 : kappa4 S = 10 := by
    change Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦
      (S.p i / phiHat S i) *
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip quadPairLoss ^ 2 +
          5 * quadPairLoss.L i ^ 2)) = 10
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · rw [hphi, quadPairLoss_globalLip, quadPairLoss_L i, (hS_BDσ i).1, (hS_BDσ i).2.1,
        (hS_BDσ i).2.2.2]
      fin_cases i
      · rw [show S.p ((fun i ↦ i) ⟨0, by decide⟩) = 1 from hS_p.1]; norm_num
      · rw [show S.p ((fun i ↦ i) ⟨1, by decide⟩) = 1 / 10 from hS_p.2]; norm_num
    · have h0 : (10 : ℝ) = (S.p 0 / phiHat S 0) *
          (2 * ((1 - (S.B 0 : ℝ) / S.D 0) * S.σ₁ 0 ^ 2 / S.B 0) * globalLip quadPairLoss ^ 2 +
            5 * quadPairLoss.L 0 ^ 2) := by
        rw [hphi, quadPairLoss_globalLip, quadPairLoss_L 0, hS_p.1, (hS_BDσ 0).1, (hS_BDσ 0).2.1,
          (hS_BDσ 0).2.2.2]
        norm_num
      exact h0.trans_le (Finset.le_sup' (f := fun i : Fin 2 ↦ (S.p i / phiHat S i) *
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip quadPairLoss ^ 2 +
          5 * quadPairLoss.L i ^ 2)) (Finset.mem_univ 0))
  have hk5 : kappa5 quadPairDiv S = 173 / 40 := by
    rw [kappa5_def, avgMixed1_def, avgFin_def, avgFin_def, Fin.sum_univ_two, Fin.sum_univ_two,
      quadPairLoss_globalLip, quadPairLoss_L 0, quadPairLoss_L 1, quadPairDiv_δ₁ 0,
      quadPairDiv_δ₁ 1, hS_p.1, hS_p.2, (hS_BDσ 0).1, (hS_BDσ 0).2.1, (hS_BDσ 0).2.2.2,
      (hS_BDσ 1).1, (hS_BDσ 1).2.1, (hS_BDσ 1).2.2.2]
    norm_num
  have hlr : ∀ i, S.η 0 i < lrBoundVerbatim quadPairDiv S R_A R_B := fun i ↦ by
    have hle : S.η 0 i ≤ 1 / 1000 := by
      fin_cases i
      · rw [show S.η 0 ((fun i ↦ i) ⟨0, by decide⟩) = 1 / 1000 from hS_η.1]
      · rw [show S.η 0 ((fun i ↦ i) ⟨1, by decide⟩) = 0 from hS_η.2]; norm_num
    refine hle.trans_lt ?_
    rw [lrBoundVerbatim_def, hk3, hrtA, hrtB, hr0A, hk4, hk5]
    have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs3 : Real.sqrt ((2 : ℕ) + 1 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hs15 : Real.sqrt (1 + 1 / 2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hs20 : Real.sqrt (2 * 10 + (2 : ℕ) * (173 / 40) * 0 : ℝ) ≤ 5 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hs5 : Real.sqrt (173 / 40 : ℝ) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hs6 : Real.sqrt ((2 : ℕ) * ((2 : ℕ) + 1) : ℝ) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt (1 - 1 / 2 : ℝ) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hpos3 : 0 < Real.sqrt ((2 : ℕ) + 1 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hpos15 : 0 < Real.sqrt (1 + 1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hpos20 : 0 < Real.sqrt (2 * 10 + (2 : ℕ) * (173 / 40) * 0 : ℝ) :=
      Real.sqrt_pos.mpr (by norm_num)
    have hpos5 : 0 < Real.sqrt (173 / 40 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hpos6 : 0 < Real.sqrt ((2 : ℕ) * ((2 : ℕ) + 1) : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    rw [h14, show (1 / (2 * (1 / 2 : ℝ))) = 1 by norm_num, one_mul]
    refine lt_min (lt_min ?_ ?_) ?_
    · have hb1 : 1 / 8 ≤ 1 / (4 * Real.sqrt ((2 : ℕ) + 1 : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      have hb2 : 1 / 4 ≤ (1 - 1 / 2) / Real.sqrt (1 + 1 / 2 : ℝ) := by
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) hpos15 hs15; linarith
      have hb3 : 1 / 5 ≤ 1 / Real.sqrt (2 * 10 + (2 : ℕ) * (173 / 40) * 0 : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one hpos20 hs20
      have h12 := mul_le_mul hb1 hb2 (by norm_num) (by positivity)
      have h123 := mul_le_mul h12 hb2 (by norm_num) (by positivity)
      have h1234 := mul_le_mul h123 hb3 (by norm_num) (by positivity)
      linarith
    · have h1 := div_le_div₀ (Real.sqrt_nonneg _) hhalf hpos5 hs5
      linarith
    · have hb1 : 1 / 6 ≤ 1 / (2 * Real.sqrt ((2 : ℕ) * ((2 : ℕ) + 1) : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      have hb2 : 1 / 4 ≤ (1 - 1 / 2) / Real.sqrt (1 + 1 / 2 : ℝ) := by
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) hpos15 hs15; linarith
      have hb3 : 1 / 3 ≤ 1 / Real.sqrt (173 / 40 : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one hpos5 hs5
      have h12 := mul_le_mul hb1 hb2 (by norm_num) (by positivity)
      have h123 := mul_le_mul h12 hb3 (by norm_num) (by positivity)
      linarith
  refine ⟨hlr, ?_⟩
  have hX0 : ∀ ω i, S.X 0 ω i = e0Vec := fun _ _ ↦ rfl
  have hxBar0 : ∀ ω, xBar S 0 ω = e0Vec := fun ω ↦ by
    rw [xBar_def]; simp_rw [hX0, ← Finset.sum_smul, phiHat_sum S, one_smul]
  have hxCons0 : ∀ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X 0 ω i - xBar S 0 ω) = 0 :=
    fun ω ↦ by simp [weightedRowNormSq_def, hX0, hxBar0]
  have hF0 : ∫ ω, globalF quadPairLoss (xBar S 0 ω) ∂μ = 1 := by
    simp_rw [hxBar0, quadPairLoss_globalF, norm_sq_e0Vec]
    rw [integral_const, probReal_univ, one_smul]; norm_num
  have hgg0 : ∫ ω, ‖globalGrad quadPairLoss (xBar S 0 ω)‖ ^ 2 ∂μ = 1 := by
    simp_rw [hxBar0, quadPairLoss_globalGrad, norm_sq_e0Vec]
    rw [integral_const, probReal_univ, one_smul]
  have hg00 : ∀ ω, S.g 0 ω 0 = 0 := fun ω ↦ by
    change quadPairLoss.gradF 0 e0Vec + (radFun 0 ω 0 * ((0 : ℝ) * _)) • e0Vec = 0
    rw [quadPairLoss_gradF_zero, sub_self, zero_mul, mul_zero, zero_smul, add_zero]
  have hg01 : ∀ ω, S.g 0 ω 1 = (2 : ℝ) • e0Vec := fun ω ↦ by
    change quadPairLoss.gradF 1 e0Vec + (radFun 0 ω 1 * ((0 : ℝ) * _)) • e0Vec = (2 : ℝ) • e0Vec
    rw [quadPairLoss_gradF_one, zero_mul, mul_zero, zero_smul, add_zero, two_smul]
  have hY00 : ∀ ω, S.Y 0 ω 0 = 0 := fun ω ↦ by rw [S.Y_zero, hg00, smul_zero]
  have hY01 : ∀ ω, S.Y 0 ω 1 = (2 * S.v 0 ω 1) • e0Vec := fun ω ↦ by
    rw [S.Y_zero, hg01, smul_smul]; ring_nf
  have hyb0 : ∀ ω, yBar S 0 ω = S.v 0 ω 1 • e0Vec := fun ω ↦ by
    rw [yBar_def, Fin.sum_univ_two, hY00, hY01, zero_add, smul_smul]; ring_nf
  have hv1_int : ∫ ω, S.v 0 ω 1 ∂μ = 1 / 10 := (S.v_mean 0 1).trans hS_p.2
  have hy_disp : ∫ ω, weightedRowNormSq (piHat S)
      (fun i ↦ (piHat S i)⁻¹ • S.Y 0 ω i - (2 : ℝ) • yBar S 0 ω) ∂μ = 2 / 5 := by
    have hpt : ∀ ω, weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • S.Y 0 ω i - (2 : ℝ) • yBar S 0 ω) = 4 * S.v 0 ω 1 := fun ω ↦ by
      rw [weightedRowNormSq_def, Fin.sum_univ_two, hpi]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hY00, hY01, hyb0, smul_zero, zero_sub,
        norm_neg, smul_smul]
      rw [show ((1 / 2 : ℝ)⁻¹ * (2 * S.v 0 ω 1)) • e0Vec - (2 * S.v 0 ω 1) • e0Vec =
          (2 * S.v 0 ω 1) • e0Vec by rw [← sub_smul]; congr 1; ring,
        norm_smul, norm_e0Vec, mul_one, Real.norm_eq_abs, sq_abs, mul_pow, v_sq_eq]
      ring
    simp_rw [hpt, integral_const_mul, hv1_int]; norm_num
  have hmaxEta0 : maxEta S 0 = 1 / 1000 := by
    change Matrix.maxVecEntry (![(1 / 1000 : ℝ), 0]) = 1 / 1000
    rw [Matrix.maxVecEntry_def]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num)
      ((Finset.le_sup' (f := (![(1 / 1000 : ℝ), 0])) (Finset.mem_univ 0)).trans_eq' (by norm_num))
  have hgamma0 : gamma0 quadPairDiv S 0 = 1 / 4000 := by
    rw [gamma0_def, avgFin_def, Fin.sum_univ_two, hphi, hpi, hr0B, hS_η.1, hS_η.2, hS_p.1,
      (hS_BDσ 0).1, (hS_BDσ 0).2.1, (hS_BDσ 0).2.2.2]
    norm_num
  have homega0 : omega0 quadPairDiv S 0 = 0 := by
    rw [omega0_def, avgFin_def, Fin.sum_univ_two, hphi, hr0B, hS_η.1, hS_η.2, hS_p.1,
      (hS_BDσ 0).1, (hS_BDσ 0).2.1, (hS_BDσ 0).2.2.1]
    norm_num
  have hpsi02 : psi02 S R_B 0 = 3 / 16000 := by
    change 3 * Matrix.maxVecEntry (phiHat S) * rhoTildeB S R_B / (2 * (2 : ℝ)) * maxEta S 0 =
      3 / 16000
    have hmaxPhi : @Matrix.maxVecEntry (Fin 2) _ ⟨0⟩ (phiHat S) = 1 / 2 := by
      rw [hphi, Matrix.maxVecEntry_def]
      exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num)
        ((Finset.le_sup' (f := ![(1 / 2 : ℝ), 1 / 2]) (Finset.mem_univ 0)).trans_eq' (by norm_num))
    rw [hmaxPhi, hrtB, hmaxEta0]; norm_num
  have hvHat_ae : ∀ᵐ ω ∂μ, ∀ i j : Fin 2, S.vHat 0 ω i j = 1 :=
    ae_all_fin2_fin2 fun i j ↦ vHatFun_ae_one p (fun i ↦ by fin_cases i <;> norm_num [p])
      (fun i ↦ by fin_cases i <;> norm_num [p]) pHat (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) 0 rfl
  have hF1 : ∫ ω, globalF quadPairLoss (xBar S 1 ω) ∂μ = 1 - 1 / 20000 + 1 / 80000000 := by
    have hae : (fun ω ↦ globalF quadPairLoss (xBar S 1 ω)) =ᵐ[μ]
        fun ω ↦ 1 + (-(1 / 2000 : ℝ) + 1 / 8000000) * S.v 0 ω 1 := by
      filter_upwards [hvHat_ae] with ω hvHat
      obtain ⟨hA, hB⟩ := symm_sporadic_of_ones hvHat
      have hX10 : S.X 1 ω 0 = (1 - (1 / 1000 : ℝ) * S.v 0 ω 1) • e0Vec := by
        rw [S.X_step, hA, hB, hS_η.1]
        simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          hX0, hY00, hY01, smul_zero, zero_add, smul_smul]
        rw [← add_smul, ← sub_smul]; congr 1; ring
      have hX11 : S.X 1 ω 1 = e0Vec := by
        rw [S.X_step, hA]
        change (∑ j, Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] 1 j • e0Vec) -
            (0 : ℝ) • _ = e0Vec
        rw [zero_smul, sub_zero, Fin.sum_univ_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← add_smul]
        norm_num
      have hxb1 : xBar S 1 ω = (1 - (1 / 2000 : ℝ) * S.v 0 ω 1) • e0Vec := by
        rw [xBar_def, Fin.sum_univ_two, hphi, hX10, hX11]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul, ← add_smul]
        congr 1; ring
      rw [hxb1, quadPairLoss_globalF, norm_smul, Real.norm_eq_abs, norm_e0Vec, mul_one, sq_abs]
      have hsq : S.v 0 ω 1 ^ 2 = S.v 0 ω 1 := v_sq_eq S 0 ω 1
      nlinarith
    have hint_v : Integrable (fun ω ↦ S.v 0 ω 1) μ :=
      Integrable.of_mem_Icc 0 1 (v_stronglyMeasurable S 0 1).aemeasurable
        (Eventually.of_forall fun ω ↦ process_v_bdd S)
    rw [integral_congr_ae hae, integral_add (integrable_const _) (hint_v.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hv1_int]
    norm_num
  simp_rw [hxCons0, integral_zero]
  rw [hF0, hgg0, hy_disp, hgamma0, homega0, hpsi02, hF1]
  norm_num

end ErratumC3

section ErratumProp411

/-- Skew asymmetric 2-client directed `MixingGraph` with `φ̂ = ![1/5, 4/5]` and `π̂ = ![4/5, 1/5]`
(so `φ̂_i π̂_i = 4/25` is uniform while `φ̂` and `π̂` are asymmetric). -/
def skewAsymmMixingGraph : MixingGraph 2 where
  hm := le_rfl
  A := Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 8, 7 / 8]]
  B := Matrix.of ![![(7 / 8 : ℝ), 1 / 2], ![1 / 8, 1 / 2]]
  A_rowStoch := Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num, fun i ↦ by
    fin_cases i <;> norm_num [Fin.sum_univ_two]⟩
  B_colStoch := Matrix.mem_colStochastic_iff_sum.mpr ⟨fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num, fun j ↦ by
    fin_cases j <;> norm_num [Fin.sum_univ_two]⟩
  A_diag_pos i := by fin_cases i <;> norm_num
  B_diag_pos i := by fin_cases i <;> norm_num
  A_irred := (Matrix.isIrreducible_iff_forall_hasAccess fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num).mpr fun i j ↦
    ⟨1, le_rfl, by fin_cases i <;> fin_cases j <;> norm_num⟩
  B_irred := (Matrix.isIrreducible_iff_forall_hasAccess fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num).mpr fun i j ↦
    ⟨1, le_rfl, by fin_cases i <;> fin_cases j <;> norm_num⟩

lemma skewAsymm_A_pos : ∀ i j : Fin 2, i ≠ j → 0 < skewAsymmMixingGraph.A i j := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [skewAsymmMixingGraph]

lemma skewAsymm_B_pos : ∀ i j : Fin 2, i ≠ j → 0 < skewAsymmMixingGraph.B i j := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [skewAsymmMixingGraph]

private lemma skewAsymm_statVecs_and_rates {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : SpodGTProcess quadPairLoss skewAsymmMixingGraph μ) (hpHat : ∀ i j, S.pHat i j = 1) :
    let R_A := completeDirectedRouting skewAsymm_A_pos
    let R_B := completeDirectedRouting skewAsymm_B_pos
    phiHat S = ![(1 / 5 : ℝ), 4 / 5] ∧ piHat S = ![(4 / 5 : ℝ), 1 / 5] ∧
      rhoHatA S R_A = 1019 / 1024 ∧ rhoHatB S R_B = 4091 / 4096 ∧
      rho0A S = 0 ∧ rho0B S = 0 ∧
      rhoTildeA S R_A = 1019 / 1024 ∧ rhoTildeB S R_B = 4091 / 4096 ∧
      kappa3 S = 64 / 25 ∧ kappa6 S R_A = 2043 / 5 ∧ kappa7 S R_B = 49122 / 5 := by
  intro R_A R_B
  have hrow : expectedRowMatrix skewAsymmMixingGraph S.pHat =
      Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 8, 7 / 8]] := by
    have hA : skewAsymmMixingGraph.A = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 8, 7 / 8]] := rfl
    ext i j; by_cases hij : i = j
    · subst hij; rw [expectedRowMatrix_apply_self]
      have hf : Finset.univ.filter (· ≠ i) = {1 - i} := by fin_cases i <;> decide
      rw [hf, Finset.sum_singleton, hpHat, hA]; fin_cases i <;> norm_num
    · rw [expectedRowMatrix_apply_ne _ _ hij, hpHat, hA]; fin_cases i <;> fin_cases j <;> simp_all
  have hcol : expectedColMatrix skewAsymmMixingGraph S.pHat =
      Matrix.of ![![(7 / 8 : ℝ), 1 / 2], ![1 / 8, 1 / 2]] := by
    have hB : skewAsymmMixingGraph.B = Matrix.of ![![(7 / 8 : ℝ), 1 / 2], ![1 / 8, 1 / 2]] := rfl
    ext i j; by_cases hij : i = j
    · subst hij; rw [expectedColMatrix_apply_self]
      have hf : Finset.univ.filter (· ≠ i) = {1 - i} := by fin_cases i <;> decide
      rw [hf, Finset.sum_singleton, hpHat, hB]; fin_cases i <;> norm_num
    · rw [expectedColMatrix_apply_ne _ _ hij, hpHat, hB]; fin_cases i <;> fin_cases j <;> simp_all
  have hphi : phiHat S = ![(1 / 5 : ℝ), 4 / 5] := by
    have huniq := Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
      (expectedRowMatrix_mem_rowStochastic skewAsymmMixingGraph
        (fun a b ↦ (S.pHat_pos a b).le) S.pHat_le_one)
      (expectedRowMatrix_isIrreducible skewAsymmMixingGraph S.pHat_pos S.pHat_le_one)
    refine huniq.unique ⟨phiHat_pos S, phiHat_sum S, phiHat_vecMul S⟩
      ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two], ?_⟩
    rw [hrow]; ext j
    fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hpi : piHat S = ![(4 / 5 : ℝ), 1 / 5] := by
    have huniq := Matrix.existsUnique_rightStationaryVec_of_isIrreducible_colStochastic
      (expectedColMatrix_mem_colStochastic skewAsymmMixingGraph
        (fun a b ↦ (S.pHat_pos a b).le) S.pHat_le_one)
      (expectedColMatrix_isIrreducible skewAsymmMixingGraph S.pHat_pos S.pHat_le_one)
    refine huniq.unique ⟨piHat_pos S, piHat_sum S, piHat_mulVec S⟩
      ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two], ?_⟩
    rw [hcol]; ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmin_phi : @Matrix.minVecEntry (Fin 2) _ ⟨0⟩ (phiHat S) = 1 / 5 := by
    rw [hphi, Matrix.minVecEntry_def]
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (by norm_num))
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num)
  have hmax_phi : @Matrix.maxVecEntry (Fin 2) _ ⟨0⟩ (phiHat S) = 4 / 5 := by
    rw [hphi, Matrix.maxVecEntry_def]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num)
      ((Finset.le_sup' _ (Finset.mem_univ 1)).trans_eq' (by norm_num))
  have hmin_pi : @Matrix.minVecEntry (Fin 2) _ ⟨0⟩ (piHat S) = 1 / 5 := by
    rw [hpi, Matrix.minVecEntry_def]
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 1)).trans_eq (by norm_num))
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num)
  have hmax_pi : @Matrix.maxVecEntry (Fin 2) _ ⟨0⟩ (piHat S) = 4 / 5 := by
    rw [hpi, Matrix.maxVecEntry_def]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num)
      ((Finset.le_sup' _ (Finset.mem_univ 0)).trans_eq' (by norm_num))
  have hlpeA : Matrix.leastPosEntry (expectedRowMatrix skewAsymmMixingGraph S.pHat) = 1 / 8 := by
    rw [hrow]
    exact le_antisymm (Matrix.leastPosEntry_le (i := 1) (j := 0) (by norm_num))
      (Matrix.le_leastPosEntry_of_pos ⟨1, 0, by norm_num⟩ fun i j _ ↦ by
        fin_cases i <;> fin_cases j <;> norm_num)
  have hlpeB : Matrix.leastPosEntry (expectedColMatrix skewAsymmMixingGraph S.pHat) = 1 / 8 := by
    rw [hcol]
    exact le_antisymm (Matrix.leastPosEntry_le (i := 1) (j := 0) (by norm_num))
      (Matrix.le_leastPosEntry_of_pos ⟨1, 0, by norm_num⟩ fun i j _ ↦ by
        fin_cases i <;> fin_cases j <;> norm_num)
  have hrA : rhoHatA S R_A = 1019 / 1024 := by
    change 1 - Matrix.minVecEntry (phiHat S) *
        (Matrix.leastPosEntry (expectedRowMatrix skewAsymmMixingGraph S.pHat)) ^ 2 /
        ((Matrix.maxVecEntry (phiHat S)) ^ 2 * R_A.maxLength * Matrix.maxEdgeUtility R_A) =
      1019 / 1024
    rw [hmin_phi, hmax_phi, hlpeA, completeDirectedRouting_maxLength le_rfl skewAsymm_A_pos,
      completeDirectedRouting_maxEdgeUtility le_rfl skewAsymm_A_pos]
    norm_num
  have hrB : rhoHatB S R_B = 4091 / 4096 := by
    change 1 - (Matrix.minVecEntry (piHat S)) ^ 2 *
        (Matrix.leastPosEntry (expectedColMatrix skewAsymmMixingGraph S.pHat)) ^ 2 /
        ((Matrix.maxVecEntry (piHat S)) ^ 3 * R_B.maxLength * Matrix.maxEdgeUtility R_B) =
      4091 / 4096
    rw [hmin_pi, hmax_pi, hlpeB, completeDirectedRouting_maxLength le_rfl skewAsymm_B_pos,
      completeDirectedRouting_maxEdgeUtility le_rfl skewAsymm_B_pos]
    norm_num
  have hr0A : rho0A S = 0 := by
    change 4 * ((2 : ℝ) - 1) * (Matrix.maxVecEntry (phiHat S) / Matrix.minVecEntry (phiHat S)) *
        (Finset.univ.sup' Finset.univ_nonempty fun e : Fin 2 × Fin 2 ↦
          skewAsymmMixingGraph.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) = 0
    have hs0 : Finset.univ.sup' Finset.univ_nonempty (fun e : Fin 2 × Fin 2 ↦
        skewAsymmMixingGraph.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) = 0 := by
      simp [hpHat]
    rw [hs0]; ring
  have hr0B : rho0B S = 0 := by
    change 2 * ((2 : ℝ) - 1) * (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
        (Finset.univ.sup' Finset.univ_nonempty fun e : Fin 2 × Fin 2 ↦
          skewAsymmMixingGraph.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) = 0
    have hs0 : Finset.univ.sup' Finset.univ_nonempty (fun e : Fin 2 × Fin 2 ↦
        skewAsymmMixingGraph.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) = 0 := by
      simp [hpHat]
    rw [hs0]; ring
  have hrtA : rhoTildeA S R_A = 1019 / 1024 := by rw [rhoTildeA_def, hrA, hr0A]; ring
  have hrtB : rhoTildeB S R_B = 4091 / 4096 := by rw [rhoTildeB_def, hrB, hr0B]; ring
  have hk3 : kappa3 S = 64 / 25 := by
    change Matrix.maxVecEntry (phiHat S) *
        (Matrix.maxVecEntry (piHat S) ^ 2 / Matrix.minVecEntry (piHat S) +
          2 * (2 : ℝ) * Matrix.maxVecEntry fun j ↦ piHat S j * colLinkVar S j) = 64 / 25
    have hclv : ∀ j, colLinkVar S j = 0 := fun j ↦ by simp [colLinkVar_def, avgFin_def, hpHat]
    have hm0 : @Matrix.maxVecEntry (Fin 2) _ ⟨0⟩ (fun j ↦ piHat S j * colLinkVar S j) = 0 := by
      simp [hclv]
    rw [hmax_phi, hmax_pi, hmin_pi, hm0]; norm_num
  have hk6 : kappa6 S R_A = 2043 / 5 := by rw [kappa6_def, hrA, hrtA]; norm_num
  have hk7 : kappa7 S R_B = 49122 / 5 := by rw [kappa7_def, hrtB]; norm_num
  exact ⟨hphi, hpi, hrA, hrB, hr0A, hr0B, hrtA, hrtB, hk3, hk6, hk7⟩

private lemma perronRoot_finTwo_lt_of_bounds {L : Matrix (Fin 2) (Fin 2) ℝ}
    (hL_nn : ∀ i j, 0 ≤ L i j) {r : ℝ} (hr : 0 < r) (h00 : L 0 0 < r) (h11 : L 1 1 < r)
    (hdet : L 0 1 * L 1 0 < (r - L 0 0) * (r - L 1 1)) :
    Matrix.perronRoot L < r := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := r • (1 : Matrix (Fin 2) (Fin 2) ℝ) - L
  have hZ : C.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [C]
  have hC00 : 0 < C 0 0 := by simp [C]; linarith
  have hC11 : 0 < C 1 1 := by simp [C]; linarith
  have hCdet : 0 < C.det := by
    rw [Matrix.det_fin_two]
    simp only [C, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, mul_zero, zero_sub, one_ne_zero]
    linarith
  have hM_iff : C.IsNonsingularMMatrix ↔ 0 < C 0 0 ∧ 0 < C 1 1 ∧ 0 < C.det :=
    (Matrix.isNonsingularMMatrix_finTwo_tfae hZ).out 1 2
  have hM : C.IsNonsingularMMatrix := hM_iff.mpr ⟨hC00, hC11, hCdet⟩
  have hP_iff : Matrix.perronRoot L < r ↔
      (r • (1 : Matrix (Fin 2) (Fin 2) ℝ) - L).IsNonsingularMMatrix :=
    (Matrix.tfae_perronRoot_lt hL_nn hr).out 1 2
  exact hP_iff.mpr hM

private lemma inv_one_sub_finTwo_entries {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : (1 - A 0 0) * (1 - A 1 1) - A 0 1 * A 1 0 ≠ 0) :
    (((1 : Matrix (Fin 2) (Fin 2) ℝ) - A)⁻¹ 1 0 =
        A 1 0 / ((1 - A 0 0) * (1 - A 1 1) - A 0 1 * A 1 0)) ∧
      (((1 : Matrix (Fin 2) (Fin 2) ℝ) - A)⁻¹ 1 1 =
        (1 - A 0 0) / ((1 - A 0 0) * (1 - A 1 1) - A 0 1 * A 1 0)) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ) - A
  have hc00 : C 0 0 = 1 - A 0 0 := by simp [C]
  have hc01 : C 0 1 = -A 0 1 := by simp [C]
  have hc10 : C 1 0 = -A 1 0 := by simp [C]
  have hc11 : C 1 1 = 1 - A 1 1 := by simp [C]
  have hcdet : C 0 0 * C 1 1 - C 0 1 * C 1 0 =
      (1 - A 0 0) * (1 - A 1 1) - A 0 1 * A 1 0 := by
    rw [hc00, hc01, hc10, hc11]; ring
  set d := C 0 0 * C 1 1 - C 0 1 * C 1 0
  have hd : d ≠ 0 := by rw [hcdet]; exact hdet
  let R : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![C 1 1 / d, -C 0 1 / d], ![-C 1 0 / d, C 0 0 / d]]
  have hright : C * R = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, R] <;>
      · field_simp [hd]; dsimp only [d]; ring
  have hinv : C⁻¹ = R := Matrix.inv_eq_right_inv hright
  refine ⟨?_, ?_⟩
  · change C⁻¹ 1 0 = _
    rw [hinv]; simp only [R, d, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      hcdet, hc10, neg_neg]
  · change C⁻¹ 1 1 = _
    rw [hinv]; simp only [R, d, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      hcdet, hc00]

/-- Counterexample to verbatim `Proposition 4.9` (`example_paper.tex` lines 533–547) and the
entrywise resolvent inequality `∑ Ψ^t ≤ (1 - ρ_Ψ)⁻¹` (`appendix.tex` lines 1239, 1287): on
`skewAsymmMixingGraph`, `quadPairLoss`, `quadPairDiv`, `p = ![1 - 1 / (3 · 10⁹), 1]`,
`B = D = ![1, 1]`, `p̂ = 1`, `η = ![10⁻¹² / 200, 10⁻¹²]`, `Γ₂ = 101 / 100`, `Γ₃ = 201 / 100`,
EVERY hypothesis of verbatim `Proposition 4.8` and verbatim `Proposition 4.9` holds, yet:
1. `(1 - ρ(Ψ))⁻¹ < ((I - Ψ)⁻¹)_{1,0}` (refuting `∑ Ψ^t ≤ (1 - ρ_Ψ)⁻¹`);
2. the asymptotic `Eq. (40)` loss-decrement coefficient `γ₀ - (ψ₀ᵀ (I - Ψ)⁻¹) γ` is strictly
   negative (`< 0`, refuting `≥ q max(η) > 0`); and
3. for all sufficiently large horizons `k ≥ k₀`, the finite-horizon `Eq. (40)` coefficient at
   `r = 0` is strictly negative (`< 0`). -/
theorem prop49_verbatim_counterexample :
    let p : Fin 2 → ℝ := ![1 - 1 / (3 * (10 : ℝ) ^ 9), 1]
    let pHat : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let η : ℕ → Fin 2 → ℝ := fun _ ↦ ![1 / (200 * (10 : ℝ) ^ 12), 1 / (10 : ℝ) ^ 12]
    let S := mkInfinitePiSpodGTProcess quadPairLoss skewAsymmMixingGraph ![1, 1] ![1, 1]
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) ![1, 1] ![1, 1]
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      p (fun i ↦ by fin_cases i <;> norm_num [p]) (fun i ↦ by fin_cases i <;> norm_num [p])
      pHat (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      η (fun _ i ↦ by fin_cases i <;> norm_num [η]) (fun _ ↦ e0Vec) ![0, 0] e0Vec
      (fun i ↦ by fin_cases i <;> norm_num)
    let R_A := completeDirectedRouting skewAsymm_A_pos
    let R_B := completeDirectedRouting skewAsymm_B_pos
    let Ψ := psiMat quadPairDiv S R_A R_B 0
    let ρΨ := Matrix.perronRoot Ψ
    let Γ₂ : ℝ := 101 / 100
    let Γ₃ : ℝ := 201 / 100
    let Γ₁ : ℝ := 1 + (8 * Γ₃ / 2) *
      ((@Matrix.maxVecEntry (Fin 2) _ ⟨0⟩ fun i ↦ phiHat S i * piHat S i) /
        (@Matrix.minVecEntry (Fin 2) _ ⟨0⟩ fun i ↦ phiHat S i * piHat S i)) *
      (Γ₂ * kappa7 S R_B * rhoTildeB S R_B / (1 - ρΨ))
    (∀ i, S.η 0 i < lrBoundVerbatim quadPairDiv S R_A R_B) ∧
      0 < ρΨ ∧ ρΨ < 1 ∧
      (∀ i, 1 - (2 : ℝ) * piHat S i / (9 * Γ₁ * quadPairDiv.δ₁ i ^ 2) ≤ S.p i) ∧
      (∀ i, (S.D i : ℝ) / (1 + (2 : ℝ) * piHat S i / (6 * Γ₁ * S.σ₁ i ^ 2) * S.D i) ≤ S.B i) ∧
      (∀ i j, max (max (rHatA skewAsymmMixingGraph R_A) (rHatB skewAsymmMixingGraph R_B))
          (rHatPrimeB quadPairDiv S Γ₁) ≤ S.pHat i j) ∧
      (∀ i, 1 / Γ₃ ≤ avgFin (S.η 0) / S.η 0 i) ∧
      (∀ i, S.η 0 i < Real.sqrt ((1 - 1 / Γ₃) / Γ₁ *
        (kappa10 quadPairDiv S / kappa9 quadPairDiv S R_A R_B) * (1 - ρΨ))) ∧
      (1 - ρΨ)⁻¹ < ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Ψ)⁻¹ 1 0 ∧
      gamma0 quadPairDiv S 0 -
        (psi0Vec S R_B 0 ᵥ* ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Ψ)⁻¹) ⬝ᵥ
          gammaVec quadPairDiv S R_A R_B 0 < 0 ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀,
        gamma0 quadPairDiv S 0 -
          (∑ s ∈ Finset.Icc 1 k, psi0Vec S R_B s ᵥ*
            matProdLeft (psiMat quadPairDiv S R_A R_B) 1 s) ⬝ᵥ
            gammaVec quadPairDiv S R_A R_B 0 < 0 := by
  intro p pHat η S R_A R_B Ψ ρΨ Γ₂ Γ₃ Γ₁
  obtain ⟨hphi, hpi, hrA, hrB, hr0A, hr0B, hrtA, hrtB, hk3, hk6, hk7⟩ :=
    skewAsymm_statVecs_and_rates S (fun _ _ ↦ rfl)
  set e : ℝ := 1 / (10 : ℝ) ^ 12
  set p0 : ℝ := 1 - 1 / (3 * (10 : ℝ) ^ 9)
  have hS_p : S.p 0 = p0 ∧ S.p 1 = 1 := ⟨rfl, rfl⟩
  have hS_BDσ : ∀ i : Fin 2, (S.B i : ℝ) = 1 ∧ (S.D i : ℝ) = 1 ∧ S.σ₀ i = 1 ∧ S.σ₁ i = 1 :=
    fun i ↦ by fin_cases i <;> exact ⟨Nat.cast_one, Nat.cast_one, rfl, rfl⟩
  have hS_η : S.η 0 0 = e / 200 ∧ S.η 0 1 = e :=
    ⟨by change 1 / (200 * (10 : ℝ) ^ 12) = e / 200; dsimp only [e]; ring, rfl⟩
  have hmaxEta : maxEta S 0 = e := by
    change Matrix.maxVecEntry (![1 / (200 * (10 : ℝ) ^ 12), 1 / (10 : ℝ) ^ 12]) = e
    rw [Matrix.maxVecEntry_def]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num [e])
      ((Finset.le_sup' (f := ![1 / (200 * (10 : ℝ) ^ 12), 1 / (10 : ℝ) ^ 12])
        (Finset.mem_univ 1)).trans_eq' (by norm_num [e]))
  have hphi_pi_eq : (fun i : Fin 2 ↦ phiHat S i * piHat S i) = fun _ ↦ (4 / 25 : ℝ) := by
    ext i; rw [hphi, hpi]; fin_cases i <;> norm_num
  have hmax_pp : @Matrix.maxVecEntry (Fin 2) _ ⟨0⟩ (fun i ↦ phiHat S i * piHat S i) = 4 / 25 := by
    rw [hphi_pi_eq]; exact Matrix.maxVecEntry_const _
  have hmin_pp : @Matrix.minVecEntry (Fin 2) _ ⟨0⟩ (fun i ↦ phiHat S i * piHat S i) = 4 / 25 := by
    rw [hphi_pi_eq]; exact Matrix.minVecEntry_const _
  have hmax_phi : @Matrix.maxVecEntry (Fin 2) _ ⟨0⟩ (phiHat S) = 4 / 5 := by
    rw [hphi, Matrix.maxVecEntry_def]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num)
      ((Finset.le_sup' (f := ![(1 / 5 : ℝ), 4 / 5]) (Finset.mem_univ 1)).trans_eq' (by norm_num))
  have hs1 : avgSigma1Sq S = 0 := by
    rw [avgSigma1Sq_def, avgFin_def, Fin.sum_univ_two, (hS_BDσ 0).1, (hS_BDσ 0).2.1,
      (hS_BDσ 1).1, (hS_BDσ 1).2.1]
    norm_num
  have hd1 : avgDelta1Sq quadPairDiv S = 2 * (1 - p0) := by
    rw [avgDelta1Sq_def, avgFin_def, Fin.sum_univ_two, quadPairDiv_δ₁ 0, quadPairDiv_δ₁ 1,
      hS_p.1, hS_p.2]
    ring
  have ham1 : avgMixed1 quadPairDiv S = 10 * p0 * (1 - p0) := by
    rw [avgMixed1_def, avgFin_def, Fin.sum_univ_two, quadPairDiv_δ₁ 0, quadPairDiv_δ₁ 1,
      hS_p.1, hS_p.2, (hS_BDσ 0).1, (hS_BDσ 0).2.1, (hS_BDσ 1).1, (hS_BDσ 1).2.1]
    ring
  have hk1 : kappa1 S = 15 * p0 := by
    change Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ (S.p i / phiHat S i) *
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip quadPairLoss ^ 2 +
          3 * quadPairLoss.L i ^ 2)) = 15 * p0
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · rw [hphi, quadPairLoss_globalLip, quadPairLoss_L i, (hS_BDσ i).1, (hS_BDσ i).2.1,
        (hS_BDσ i).2.2.2]
      fin_cases i
      · rw [show S.p ((fun i ↦ i) ⟨0, by decide⟩) = p0 from hS_p.1]; norm_num
      · rw [show S.p ((fun i ↦ i) ⟨1, by decide⟩) = 1 from hS_p.2]; norm_num [p0]
    · have h0 : 15 * p0 = (S.p 0 / phiHat S 0) *
          (2 * ((1 - (S.B 0 : ℝ) / S.D 0) * S.σ₁ 0 ^ 2 / S.B 0) * globalLip quadPairLoss ^ 2 +
            3 * quadPairLoss.L 0 ^ 2) := by
        rw [hphi, quadPairLoss_globalLip, quadPairLoss_L 0, hS_p.1, (hS_BDσ 0).1, (hS_BDσ 0).2.1,
          (hS_BDσ 0).2.2.2]
        norm_num
      exact h0.trans_le (Finset.le_sup' (f := fun i : Fin 2 ↦ (S.p i / phiHat S i) *
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip quadPairLoss ^ 2 +
          3 * quadPairLoss.L i ^ 2)) (Finset.mem_univ 0))
  have hk2 : kappa2 quadPairDiv S = 6 * (1 - p0) + 3 := by
    rw [kappa2_def, hs1, hd1]; ring
  have hk4 : kappa4 S = 25 * p0 := by
    change Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ (S.p i / phiHat S i) *
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip quadPairLoss ^ 2 +
          5 * quadPairLoss.L i ^ 2)) = 25 * p0
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · rw [hphi, quadPairLoss_globalLip, quadPairLoss_L i, (hS_BDσ i).1, (hS_BDσ i).2.1,
        (hS_BDσ i).2.2.2]
      fin_cases i
      · rw [show S.p ((fun i ↦ i) ⟨0, by decide⟩) = p0 from hS_p.1]; norm_num
      · rw [show S.p ((fun i ↦ i) ⟨1, by decide⟩) = 1 from hS_p.2]; norm_num [p0]
    · have h0 : 25 * p0 = (S.p 0 / phiHat S 0) *
          (2 * ((1 - (S.B 0 : ℝ) / S.D 0) * S.σ₁ 0 ^ 2 / S.B 0) * globalLip quadPairLoss ^ 2 +
            5 * quadPairLoss.L 0 ^ 2) := by
        rw [hphi, quadPairLoss_globalLip, quadPairLoss_L 0, hS_p.1, (hS_BDσ 0).1, (hS_BDσ 0).2.1,
          (hS_BDσ 0).2.2.2]
        norm_num
      exact h0.trans_le (Finset.le_sup' (f := fun i : Fin 2 ↦ (S.p i / phiHat S i) *
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip quadPairLoss ^ 2 +
          5 * quadPairLoss.L i ^ 2)) (Finset.mem_univ 0))
  have hk5 : kappa5 quadPairDiv S = 20 * p0 * (1 - p0) + 5 * (p0 ^ 2 + 1) / 2 := by
    rw [kappa5_def, ham1, quadPairLoss_globalLip, avgFin_def, Fin.sum_univ_two, quadPairLoss_L 0,
      quadPairLoss_L 1, hS_p.1, hS_p.2]
    ring
  have hk8 : kappa8 S = 3 := by
    change Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ S.p i *
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip quadPairLoss ^ 2 +
          3 * quadPairLoss.L i ^ 2)) = 3
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · rw [quadPairLoss_globalLip, quadPairLoss_L i, (hS_BDσ i).1, (hS_BDσ i).2.1, (hS_BDσ i).2.2.2]
      fin_cases i
      · rw [show S.p ((fun i ↦ i) ⟨0, by decide⟩) = p0 from hS_p.1]; norm_num [p0]
      · rw [show S.p ((fun i ↦ i) ⟨1, by decide⟩) = 1 from hS_p.2]; norm_num
    · have h1 : (3 : ℝ) = S.p 1 *
          (2 * ((1 - (S.B 1 : ℝ) / S.D 1) * S.σ₁ 1 ^ 2 / S.B 1) * globalLip quadPairLoss ^ 2 +
            3 * quadPairLoss.L 1 ^ 2) := by
        rw [quadPairLoss_globalLip, quadPairLoss_L 1, hS_p.2, (hS_BDσ 1).1, (hS_BDσ 1).2.1,
          (hS_BDσ 1).2.2.2]
        norm_num
      exact h1.trans_le (Finset.le_sup' (f := fun i : Fin 2 ↦ S.p i *
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip quadPairLoss ^ 2 +
          3 * quadPairLoss.L i ^ 2)) (Finset.mem_univ 1))
  have hlr48 : ∀ i, S.η 0 i < lrBoundVerbatim quadPairDiv S R_A R_B := fun i ↦ by
    have hle : S.η 0 i ≤ e := by
      fin_cases i
      · rw [show S.η 0 ((fun i ↦ i) ⟨0, by decide⟩) = e / 200 from hS_η.1]; norm_num [e]
      · rw [show S.η 0 ((fun i ↦ i) ⟨1, by decide⟩) = e from hS_η.2]
    refine hle.trans_lt ?_
    rw [lrBoundVerbatim_def, hk3, hrtA, hrtB, hr0A, hk4, hk5]
    have h64 : Real.sqrt (64 / 25 : ℝ) = 8 / 5 := by
      rw [show (64 / 25 : ℝ) = (8 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs3 : Real.sqrt ((2 : ℕ) + 1 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsA : Real.sqrt (1 + 1019 / 1024 : ℝ) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsB : Real.sqrt (1 + 4091 / 4096 : ℝ) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsK4 : Real.sqrt (2 * (25 * p0) + (2 : ℕ) *
        (20 * p0 * (1 - p0) + 5 * (p0 ^ 2 + 1) / 2) * 0) ≤ 8 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [p0]⟩
    have hsK5 : Real.sqrt (20 * p0 * (1 - p0) + 5 * (p0 ^ 2 + 1) / 2) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [p0]⟩
    have hs6 : Real.sqrt ((2 : ℕ) * ((2 : ℕ) + 1) : ℝ) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hpos3 : 0 < Real.sqrt ((2 : ℕ) + 1 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hposA : 0 < Real.sqrt (1 + 1019 / 1024 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hposB : 0 < Real.sqrt (1 + 4091 / 4096 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hposK4 : 0 < Real.sqrt (2 * (25 * p0) + (2 : ℕ) *
        (20 * p0 * (1 - p0) + 5 * (p0 ^ 2 + 1) / 2) * 0) :=
      Real.sqrt_pos.mpr (by norm_num [p0])
    have hposK5 : 0 < Real.sqrt (20 * p0 * (1 - p0) + 5 * (p0 ^ 2 + 1) / 2) :=
      Real.sqrt_pos.mpr (by norm_num [p0])
    have hpos6 : 0 < Real.sqrt ((2 : ℕ) * ((2 : ℕ) + 1) : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    rw [h64]
    have hc : (0 : ℝ) < 1 / (2 * (8 / 5)) := by norm_num
    rw [mul_min_of_nonneg _ _ hc.le, mul_min_of_nonneg _ _ hc.le]
    refine lt_min (lt_min ?_ ?_) ?_
    · have hb1 : 1 / 8 ≤ 1 / (4 * Real.sqrt ((2 : ℕ) + 1 : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      have hb2 : 5 / 2048 ≤ (1 - 1019 / 1024) / Real.sqrt (1 + 1019 / 1024 : ℝ) := by
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 - 1019 / 1024) hposA hsA
        linarith
      have hb3 : 5 / 8192 ≤ (1 - 4091 / 4096) / Real.sqrt (1 + 4091 / 4096 : ℝ) := by
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 - 4091 / 4096) hposB hsB
        linarith
      have hb4 : 1 / 8 ≤ 1 / Real.sqrt (2 * (25 * p0) + (2 : ℕ) *
          (20 * p0 * (1 - p0) + 5 * (p0 ^ 2 + 1) / 2) * 0) :=
        div_le_div_of_nonneg_left zero_le_one hposK4 hsK4
      have h12 := mul_le_mul hb1 hb2 (by norm_num) (by positivity)
      have h123 := mul_le_mul h12 hb3 (by norm_num) (by positivity)
      have h1234 := mul_le_mul h123 hb4 (by norm_num) (by positivity)
      linarith [mul_le_mul_of_nonneg_left h1234 hc.le, show e = 1 / (10 : ℝ) ^ 12 by rfl]
    · have hnum : (1 / 20 : ℝ) ≤ Real.sqrt (1 - 1019 / 1024 : ℝ) :=
        (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      have hdiv := div_le_div₀ (Real.sqrt_nonneg _) hnum hposK5 hsK5
      linarith [mul_le_mul_of_nonneg_left hdiv hc.le, show e = 1 / (10 : ℝ) ^ 12 by rfl]
    · have hb1 : 1 / 6 ≤ 1 / (2 * Real.sqrt ((2 : ℕ) * ((2 : ℕ) + 1) : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      have hb2 : 5 / 8192 ≤ (1 - 4091 / 4096) / Real.sqrt (1 + 4091 / 4096 : ℝ) := by
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 - 4091 / 4096) hposB hsB
        linarith
      have hb3 : 1 / 3 ≤ 1 / Real.sqrt (20 * p0 * (1 - p0) + 5 * (p0 ^ 2 + 1) / 2) :=
        div_le_div_of_nonneg_left zero_le_one hposK5 hsK5
      have h12 := mul_le_mul hb1 hb2 (by norm_num) (by positivity)
      have h123 := mul_le_mul h12 hb3 (by norm_num) (by positivity)
      linarith [mul_le_mul_of_nonneg_left h123 hc.le, show e = 1 / (10 : ℝ) ^ 12 by rfl]
  have hspec := spectralRadius_psiMat_lt_one quadPairDiv S R_A R_B (by rw [hrtA]; norm_num)
    (by rw [hrtB]; norm_num) 0 hlr48
  have hΨ_nn : ∀ i j, 0 ≤ Ψ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact psi11_nonneg S R_A (by rw [hrtA]; norm_num) 0
    · exact psi12_nonneg S R_A (by rw [hrtA]; norm_num) 0
    · change 0 ≤ psi21 quadPairDiv S R_A R_B 0
      rw [psi21_def, hk7, hk4, hk5, hk3, hk1, hr0A, hmaxEta, psi11_def, hrtA, hk1, hk6, hk3,
        hmaxEta]
      norm_num [p0, e]
    · change 0 ≤ psi22 quadPairDiv S R_A R_B 0
      rw [psi22_def, hrtB, hk7, hk4, hk5, hk3, hmaxEta, psi12_def, hk6, hk3, hmaxEta]
      norm_num [p0, e]
  set rHi : ℝ := 8187 / 8192 + 1 / (10 : ℝ) ^ 8
  have hp11_eq : Ψ 0 0 = 2043 / 2048 + 2 * (15 * p0) * (2043 / 5) * (64 / 25) * e ^ 2 := by
    change psi11 S R_A 0 = _
    rw [psi11_def, hrtA, hk1, hk6, hk3, hmaxEta]; norm_num
  have hp12_eq : Ψ 0 1 = (2043 / 5) * (64 / 25) * e ^ 2 := by
    change psi12 S R_A 0 = _; rw [psi12_def, hk6, hk3, hmaxEta]
  have hp21_eq : Ψ 1 0 = (49122 / 5) * (25 * p0) * (1 + Ψ 0 0) +
      (49122 / 5) * (20 * p0 * (1 - p0) + 5 * (p0 ^ 2 + 1) / 2) * (64 / 25) * (15 * p0) *
        e ^ 2 := by
    change psi21 quadPairDiv S R_A R_B 0 = _
    rw [psi21_def, hk7, hk4, hk5, hk3, hk1, hr0A, hmaxEta]; simp only [Ψ, psiMat_zero_zero]; ring
  have hp22_eq : Ψ 1 1 = 8187 / 8192 + (49122 / 5) * (25 * p0) * Ψ 0 1 +
      2 * (49122 / 5) * (20 * p0 * (1 - p0) + 5 * (p0 ^ 2 + 1) / 2) * (64 / 25) * e ^ 2 := by
    change psi22 quadPairDiv S R_A R_B 0 = _
    rw [psi22_def, hrtB, hk7, hk4, hk5, hk3, hmaxEta]; simp only [Ψ, psiMat_zero_one]; norm_num
  have hρ_lt : ρΨ < rHi := by
    refine perronRoot_finTwo_lt_of_bounds hΨ_nn (by norm_num [rHi]) ?_ ?_ ?_
    · rw [hp11_eq]; norm_num [p0, e, rHi]
    · rw [hp22_eq, hp12_eq]; norm_num [p0, e, rHi]
    · rw [hp12_eq, hp21_eq, hp22_eq, hp11_eq, hp12_eq]; norm_num [p0, e, rHi]
  have h1ρ_lb : 1 - rHi < 1 - ρΨ := by linarith
  have h1ρ_pos : 0 < 1 - ρΨ := sub_pos.mpr hspec.2
  have hG1_eq : Γ₁ = 1 + (8 * Γ₃ / 2) * (Γ₂ * (49122 / 5) * (4091 / 4096) / (1 - ρΨ)) := by
    dsimp only [Γ₁]; rw [hmax_pp, hmin_pp, div_self (by norm_num), mul_one, hk7, hrtB]
  set G1Hi : ℝ := 1 + (8 * Γ₃ / 2) * (Γ₂ * (49122 / 5) * (4091 / 4096) / (1 - rHi))
  have hG1_le : Γ₁ ≤ G1Hi := by
    rw [hG1_eq]
    dsimp only [G1Hi]
    have hdiv : Γ₂ * (49122 / 5) * (4091 / 4096) / (1 - ρΨ) ≤
        Γ₂ * (49122 / 5) * (4091 / 4096) / (1 - rHi) :=
      div_le_div_of_nonneg_left (by norm_num [Γ₂]) (by norm_num [rHi]) h1ρ_lb.le
    have h8 : 0 ≤ 8 * Γ₃ / 2 := by norm_num [Γ₃]
    linarith [mul_le_mul_of_nonneg_left hdiv h8]
  have hG1_pos : 0 < Γ₁ := by
    rw [hG1_eq]
    have h2 : 0 < Γ₂ := by norm_num [Γ₂]
    have h3 : 0 < Γ₃ := by norm_num [Γ₃]
    positivity
  have hp_cond : ∀ i, 1 - (2 : ℝ) * piHat S i / (9 * Γ₁ * quadPairDiv.δ₁ i ^ 2) ≤ S.p i :=
    fun i ↦ by
      rw [hpi, quadPairDiv_δ₁ i]
      fin_cases i
      · rw [show S.p ((fun i ↦ i) ⟨0, by decide⟩) = p0 from hS_p.1]
        change 1 - (2 : ℝ) * (4 / 5) / (9 * Γ₁ * 2 ^ 2) ≤ p0
        have hdiv : (2 : ℝ) * (4 / 5) / (9 * G1Hi * 2 ^ 2) ≤
            (2 : ℝ) * (4 / 5) / (9 * Γ₁ * 2 ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        have hnum : 1 - p0 ≤ (2 : ℝ) * (4 / 5) / (9 * G1Hi * 2 ^ 2) := by
          norm_num [p0, G1Hi, Γ₂, Γ₃, rHi]
        linarith
      · rw [show S.p ((fun i ↦ i) ⟨1, by decide⟩) = 1 from hS_p.2]
        change 1 - (2 : ℝ) * (1 / 5) / (9 * Γ₁ * 2 ^ 2) ≤ 1
        have hnn : 0 ≤ (2 : ℝ) * (1 / 5) / (9 * Γ₁ * 2 ^ 2) := by positivity
        linarith
  have hB_cond : ∀ i, (S.D i : ℝ) / (1 + (2 : ℝ) * piHat S i / (6 * Γ₁ * S.σ₁ i ^ 2) * S.D i) ≤
      S.B i := fun i ↦ by
    rw [(hS_BDσ i).1, (hS_BDσ i).2.1]
    have hterm : 0 ≤ (2 : ℝ) * piHat S i / (6 * Γ₁ * S.σ₁ i ^ 2) * 1 := by
      have hpi_nn : 0 ≤ piHat S i := (piHat_pos S i).le
      have hσ_nn : 0 ≤ S.σ₁ i := (S.σ₁_pos i).le
      positivity
    exact div_le_self zero_le_one (by linarith)
  have hpHat_cond : ∀ i j,
      max (max (rHatA skewAsymmMixingGraph R_A) (rHatB skewAsymmMixingGraph R_B))
        (rHatPrimeB quadPairDiv S Γ₁) ≤ S.pHat i j := fun i j ↦ by
    change _ ≤ (1 : ℝ)
    refine max_le (max_le (thresholdRoot_mem_Ioo _ _).2.le (thresholdRoot_mem_Ioo _ _).2.le) ?_
    rw [rHatPrimeB_def]
    have hτ_nn : 0 ≤ tauHatPrimeB quadPairDiv S Γ₁ := by
      rw [tauHatPrimeB_def]
      have hk2_pos : 0 < kappa2 quadPairDiv S := by linarith [kappa2_ge_three quadPairDiv S]
      have hpiMin := Matrix.minVecEntry_pos_of_pos (piHat_pos S)
      have hpiMax := Matrix.maxVecEntry_pos_of_pos (piHat_pos S)
      have hmaxB : 0 < Finset.univ.sup' Finset.univ_nonempty
          (fun e : Fin 2 × Fin 2 ↦ skewAsymmMixingGraph.B e.1 e.2) :=
        (skewAsymmMixingGraph.B_diag_pos 0).trans_le
          (Finset.le_sup' (f := fun e : Fin 2 × Fin 2 ↦ skewAsymmMixingGraph.B e.1 e.2)
            (Finset.mem_univ ((0, 0) : Fin 2 × Fin 2)))
      positivity
    have hle1 : max 0 (1 - tauHatPrimeB quadPairDiv S Γ₁) ≤ 1 := max_le zero_le_one (by linarith)
    have hsq : Real.sqrt (max 0 (1 - tauHatPrimeB quadPairDiv S Γ₁)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
    linarith
  have hhet : ∀ i, 1 / Γ₃ ≤ avgFin (S.η 0) / S.η 0 i := fun i ↦ by
    rw [avgFin_def, Fin.sum_univ_two, hS_η.1, hS_η.2]
    fin_cases i
    · rw [show S.η 0 ((fun i ↦ i) ⟨0, by decide⟩) = e / 200 from hS_η.1]; norm_num [Γ₃, e]
    · rw [show S.η 0 ((fun i ↦ i) ⟨1, by decide⟩) = e from hS_η.2]; norm_num [Γ₃, e]
  have hlr411 : ∀ i, S.η 0 i < Real.sqrt ((1 - 1 / Γ₃) / Γ₁ *
      (kappa10 quadPairDiv S / kappa9 quadPairDiv S R_A R_B) * (1 - ρΨ)) := fun i ↦ by
    have hle : S.η 0 i ≤ e := by
      fin_cases i
      · rw [show S.η 0 ((fun i ↦ i) ⟨0, by decide⟩) = e / 200 from hS_η.1]; norm_num [e]
      · rw [show S.η 0 ((fun i ↦ i) ⟨1, by decide⟩) = e from hS_η.2]
    refine hle.trans_lt (Real.lt_sqrt_of_sq_lt ?_)
    have hk9 : kappa9 quadPairDiv S R_A R_B =
        ((2 : ℝ) / (3 * (49122 / 5) * (4091 / 4096)) + 1) * (25 * p0) * (2043 / 5) +
          (20 * p0 * (1 - p0) + 5 * (p0 ^ 2 + 1) / 2) / 2 := by
      rw [kappa9_def, hr0B, hk7, hrtB, hk4, hk6, hk5]; ring
    have hk10 : kappa10 quadPairDiv S =
        8 / (3 * (6 * (1 - p0) + 3) * (64 / 25)) * ((4 / 25) / (4 / 5)) := by
      change 8 / (3 * kappa2 quadPairDiv S * kappa3 S) *
        ((@Matrix.maxVecEntry (Fin 2) _ ⟨0⟩ fun i ↦ phiHat S i * piHat S i) /
          @Matrix.maxVecEntry (Fin 2) _ ⟨0⟩ (phiHat S)) = _
      rw [hk2, hk3, hmax_pp, hmax_phi]
    have hfrac_le : (1 - 1 / Γ₃) / G1Hi * (1 - rHi) ≤ (1 - 1 / Γ₃) / Γ₁ * (1 - ρΨ) := by
      have h1 : (1 - 1 / Γ₃) / G1Hi ≤ (1 - 1 / Γ₃) / Γ₁ :=
        div_le_div_of_nonneg_left (by norm_num [Γ₃]) hG1_pos hG1_le
      have h1G3 : 0 ≤ 1 - 1 / Γ₃ := by norm_num [Γ₃]
      exact mul_le_mul h1 h1ρ_lb.le (by norm_num [rHi]) (by positivity)
    have hnum_lt : e ^ 2 < (1 - 1 / Γ₃) / G1Hi * (1 - rHi) *
        (kappa10 quadPairDiv S / kappa9 quadPairDiv S R_A R_B) := by
      rw [hk9, hk10]; norm_num [e, p0, Γ₂, Γ₃, G1Hi, rHi]
    have hkk_nn : 0 ≤ kappa10 quadPairDiv S / kappa9 quadPairDiv S R_A R_B := by
      rw [hk9, hk10]; norm_num [p0]
    have hmul := mul_le_mul_of_nonneg_right hfrac_le hkk_nn
    have hcomm : (1 - 1 / Γ₃) / Γ₁ * (1 - ρΨ) *
          (kappa10 quadPairDiv S / kappa9 quadPairDiv S R_A R_B) =
        (1 - 1 / Γ₃) / Γ₁ * (kappa10 quadPairDiv S / kappa9 quadPairDiv S R_A R_B) *
          (1 - ρΨ) := by ring
    exact hnum_lt.trans_le (hmul.trans_eq hcomm)
  set d := (1 - Ψ 0 0) * (1 - Ψ 1 1) - Ψ 0 1 * Ψ 1 0
  have hd_pos : 0 < d := by
    dsimp only [d]; rw [hp12_eq, hp21_eq, hp22_eq, hp11_eq, hp12_eq]; norm_num [p0, e]
  have hd_ub : d ≤ (1 - Ψ 0 0) * (1 - Ψ 1 1) :=
    sub_le_self _ (mul_nonneg (hΨ_nn 0 1) (hΨ_nn 1 0))
  obtain ⟨hR10, hR11⟩ := inv_one_sub_finTwo_entries hd_pos.ne'
  have h10_gt : (1 - ρΨ)⁻¹ < ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Ψ)⁻¹ 1 0 := by
    rw [hR10]
    have hinv_lt : (1 - ρΨ)⁻¹ < (1 - rHi)⁻¹ :=
      inv_strictAnti₀ (by norm_num [rHi]) h1ρ_lb
    have hr10_gt : (1 - rHi)⁻¹ < Ψ 1 0 / d := by
      dsimp only [d]; rw [hp12_eq, hp21_eq, hp22_eq, hp11_eq, hp12_eq]; norm_num [p0, e, rHi]
    exact hinv_lt.trans hr10_gt
  have hR_nn : ∀ i j, 0 ≤ ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Ψ)⁻¹ i j :=
    Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one hΨ_nn hspec.2
  have hpsi00 : psi0Vec S R_B 0 0 = 3 / 2 * e := by
    rw [psi0Vec_zero, psi01_def, hr0B, hk8, hmaxEta]; ring
  have hpsi01 : psi0Vec S R_B 0 1 = 3 * (4 / 5) * (4091 / 4096) / 4 * e := by
    rw [psi0Vec_one]
    change 3 * Matrix.maxVecEntry (phiHat S) * rhoTildeB S R_B / (2 * (2 : ℝ)) * maxEta S 0 = _
    rw [hmax_phi, hrtB, hmaxEta]; ring
  have hg0_eq : gamma0 quadPairDiv S 0 =
      (2 : ℝ) / 2 * ((2 : ℝ)⁻¹ * ((1 / 5) * (e / 200) * (2 * (4 / 5) - 3 * (1 - p0) * 2 ^ 2) +
        (4 / 5) * e * (2 * (1 / 5)))) := by
    rw [gamma0_def, avgFin_def, Fin.sum_univ_two, hphi, hpi, hr0B, quadPairDiv_δ₁ 0,
      quadPairDiv_δ₁ 1, hS_η.1, hS_η.2, hS_p.1, hS_p.2, (hS_BDσ 0).1, (hS_BDσ 0).2.1,
      (hS_BDσ 1).1, (hS_BDσ 1).2.1]
    norm_num
  have hgv0_nn : 0 ≤ gammaVec quadPairDiv S R_A R_B 0 0 := by
    rw [gammaVec_zero, gamma1_def, hk2, hk6, hk3, hmaxEta]; norm_num [p0, e]
  have hgv1_ge : 6 * (49122 / 5) * (10 * p0 * (1 - p0)) ≤ gammaVec quadPairDiv S R_A R_B 0 1 := by
    rw [gammaVec_one, gamma2_def, hk7, hk4, hk5, hk3, hk2, ham1, hmaxEta, gamma1_def, hk2, hk6,
      hk3, hmaxEta]
    norm_num [p0, e]
  have hR11_ge : 2 / (1 - 4091 / 4096 : ℝ) ≤ ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Ψ)⁻¹ 1 1 := by
    rw [hR11]
    have h10_pos : 0 < 1 - Ψ 0 0 := by rw [hp11_eq]; norm_num [p0, e]
    have h11_pos : 0 < 1 - Ψ 1 1 := by rw [hp22_eq, hp12_eq]; norm_num [p0, e]
    have h11_le : 1 - Ψ 1 1 ≤ (1 - 4091 / 4096 : ℝ) / 2 := by
      rw [hp22_eq, hp12_eq]; norm_num [p0, e]
    calc (2 : ℝ) / (1 - 4091 / 4096) = 1 / ((1 - 4091 / 4096) / 2) := by ring
      _ ≤ 1 / (1 - Ψ 1 1) := div_le_div_of_nonneg_left zero_le_one h11_pos h11_le
      _ = (1 - Ψ 0 0) / ((1 - Ψ 0 0) * (1 - Ψ 1 1)) := by field_simp [h10_pos.ne']
      _ ≤ (1 - Ψ 0 0) / d := div_le_div_of_nonneg_left h10_pos.le hd_pos hd_ub
  have hdot_gt : gamma0 quadPairDiv S 0 <
      (psi0Vec S R_B 0 ᵥ* ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Ψ)⁻¹) ⬝ᵥ
        gammaVec quadPairDiv S R_A R_B 0 := by
    have he_pos : 0 < e := by norm_num [e]
    have hterm_le : psi0Vec S R_B 0 1 * ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Ψ)⁻¹ 1 1 *
          gammaVec quadPairDiv S R_A R_B 0 1 ≤
        (psi0Vec S R_B 0 ᵥ* ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Ψ)⁻¹) ⬝ᵥ
          gammaVec quadPairDiv S R_A R_B 0 := by
      simp only [dotProduct, Matrix.vecMul, Fin.sum_univ_two]
      have h00 : 0 ≤ psi0Vec S R_B 0 0 := by rw [hpsi00]; positivity
      have h01 : 0 ≤ psi0Vec S R_B 0 1 := by rw [hpsi01]; positivity
      have h10 : 0 ≤ gammaVec quadPairDiv S R_A R_B 0 1 :=
        le_trans (by norm_num [p0]) hgv1_ge
      have ht0 : 0 ≤ (psi0Vec S R_B 0 0 * ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Ψ)⁻¹ 0 0 +
          psi0Vec S R_B 0 1 * ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Ψ)⁻¹ 1 0) *
          gammaVec quadPairDiv S R_A R_B 0 0 :=
        mul_nonneg (add_nonneg (mul_nonneg h00 (hR_nn 0 0)) (mul_nonneg h01 (hR_nn 1 0))) hgv0_nn
      have ht1 : psi0Vec S R_B 0 1 * ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Ψ)⁻¹ 1 1 ≤
          psi0Vec S R_B 0 0 * ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Ψ)⁻¹ 0 1 +
            psi0Vec S R_B 0 1 * ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Ψ)⁻¹ 1 1 :=
        le_add_of_nonneg_left (mul_nonneg h00 (hR_nn 0 1))
      exact le_add_of_nonneg_of_le ht0 (mul_le_mul_of_nonneg_right ht1 h10)
    have hlb1 : (3 * (4 / 5) * (4091 / 4096) / 4 * e) * (2 / (1 - 4091 / 4096)) *
          (6 * (49122 / 5) * (10 * p0 * (1 - p0))) ≤
        psi0Vec S R_B 0 1 * ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Ψ)⁻¹ 1 1 *
          gammaVec quadPairDiv S R_A R_B 0 1 := by
      rw [hpsi01]
      have hcoeff_nn : 0 ≤ (3 * (4 / 5) * (4091 / 4096) / 4 * e : ℝ) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hR11_ge hcoeff_nn
      have hR11_nn : 0 ≤ (3 * (4 / 5) * (4091 / 4096) / 4 * e) *
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Ψ)⁻¹ 1 1 :=
        mul_nonneg hcoeff_nn (hR_nn 1 1)
      exact mul_le_mul h1 hgv1_ge (by norm_num [p0]) hR11_nn
    have hnum : gamma0 quadPairDiv S 0 <
        (3 * (4 / 5) * (4091 / 4096) / 4 * e) * (2 / (1 - 4091 / 4096)) *
          (6 * (49122 / 5) * (10 * p0 * (1 - p0))) := by
      rw [hg0_eq]; norm_num [p0, e]
    exact hnum.trans_le (hlb1.trans hterm_le)
  have heventual : ∃ k₀ : ℕ, ∀ k ≥ k₀,
      gamma0 quadPairDiv S 0 -
        (∑ s ∈ Finset.Icc 1 k, psi0Vec S R_B s ᵥ*
          matProdLeft (psiMat quadPairDiv S R_A R_B) 1 s) ⬝ᵥ
          gammaVec quadPairDiv S R_A R_B 0 < 0 := by
    have hconst : ∀ t i, S.η t i = S.η 0 i := fun _ _ ↦ rfl
    have hc_eq := constLR_scalars_eq quadPairDiv S R_A R_B hconst
    have hprod_eq : ∀ s, matProdLeft (psiMat quadPairDiv S R_A R_B) 1 s = Ψ ^ (s - 1) := fun s ↦ by
      have hfn : psiMat quadPairDiv S R_A R_B = fun _ ↦ Ψ :=
        funext fun t ↦ (hc_eq t).2.2.1
      rw [hfn, matProdLeft_const]
    have hsum_eq : ∀ k : ℕ, (∑ s ∈ Finset.Icc 1 k, psi0Vec S R_B s ᵥ*
          matProdLeft (psiMat quadPairDiv S R_A R_B) 1 s) ⬝ᵥ
          gammaVec quadPairDiv S R_A R_B 0 =
        (psi0Vec S R_B 0 ᵥ* ∑ t ∈ Finset.range k, Ψ ^ t) ⬝ᵥ
          gammaVec quadPairDiv S R_A R_B 0 := fun k ↦ by
      have hcongr : ∑ s ∈ Finset.Icc 1 k, psi0Vec S R_B s ᵥ*
            matProdLeft (psiMat quadPairDiv S R_A R_B) 1 s =
          psi0Vec S R_B 0 ᵥ* ∑ t ∈ Finset.range k, Ψ ^ t := by
        have h1 : ∑ s ∈ Finset.Icc 1 k, psi0Vec S R_B s ᵥ*
              matProdLeft (psiMat quadPairDiv S R_A R_B) 1 s =
            ∑ t ∈ Finset.range k, psi0Vec S R_B 0 ᵥ* Ψ ^ t := by
          refine Finset.sum_bij (fun s _ ↦ s - 1) ?_ ?_ ?_ ?_
          · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
          · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_Icc] at hs₁ hs₂; omega
          · intro t ht; rw [Finset.mem_range] at ht
            exact ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro s _; rw [(hc_eq s).2.2.2.2.2.2.2.2.1, hprod_eq]
        rw [h1]; ext j
        simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, Matrix.sum_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hcongr]
    have hhas : HasSum (fun t : ℕ ↦ Ψ ^ t) ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Ψ)⁻¹ :=
      Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hspec.2
    have htend_mat : Tendsto (fun k : ℕ ↦ ∑ t ∈ Finset.range k, Ψ ^ t) atTop
        (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Ψ)⁻¹) :=
      hhas.tendsto_sum_nat
    have htend_val : Tendsto (fun k : ℕ ↦
        gamma0 quadPairDiv S 0 -
          (psi0Vec S R_B 0 ᵥ* ∑ t ∈ Finset.range k, Ψ ^ t) ⬝ᵥ
            gammaVec quadPairDiv S R_A R_B 0) atTop
        (𝓝 (gamma0 quadPairDiv S 0 -
          (psi0Vec S R_B 0 ᵥ* ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Ψ)⁻¹) ⬝ᵥ
            gammaVec quadPairDiv S R_A R_B 0)) := by
      have hcont : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
          gamma0 quadPairDiv S 0 - (psi0Vec S R_B 0 ᵥ* M) ⬝ᵥ gammaVec quadPairDiv S R_A R_B 0 := by
        simp only [dotProduct, Matrix.vecMul, Fin.sum_univ_two]
        fun_prop
      exact (hcont.tendsto _).comp htend_mat
    obtain ⟨k₀, hk₀⟩ :=
      Filter.eventually_atTop.mp (htend_val.eventually (Iio_mem_nhds (sub_neg.mpr hdot_gt)))
    exact ⟨k₀, fun k hk ↦ by rw [hsum_eq k]; exact hk₀ k hk⟩
  exact ⟨hlr48, hspec.1, hspec.2, hp_cond, hB_cond, hpHat_cond, hhet, hlr411, h10_gt,
    sub_neg.mpr hdot_gt, heventual⟩

end ErratumProp411

end

end Papers.arxiv_2602_00791

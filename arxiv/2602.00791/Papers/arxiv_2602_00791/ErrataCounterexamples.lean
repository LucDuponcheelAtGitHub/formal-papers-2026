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
public import Papers.arxiv_2602_00791.SpectralBounds

import Mathlib.Probability.Independence.Integration

/-!
# Counterexamples to Verbatim Lemma Statements in `arXiv:2602.00791v1`

Compiling Lean 4 counterexamples on genuine `SpodGTProcess`, `DecentralizedLoss`, `GradDiversity`,
and `MixingGraph` instances (satisfying every standing and local assumption `Assumptions 4.1–4.5`)
refuting literal intermediate statements from `appendix.tex` documented in
`README.md#formalization-notes`. For the `Lemma C.3` and `Proposition 4.9` counterexamples,
see `Papers.arxiv_2602_00791.Prop411Counterexample`, and for `Corollary 4.11`, see
`Papers.arxiv_2602_00791.Cor411Counterexample`.

## Main declarations

* `homQuadLoss`, `homQuadDiv`: homogeneous 2-client 1D quadratic objective `F₀(x) = F₁(x) = ‖x‖²/2`
  with `L_i = L̄ = 1` and `δ₀ = δ₁ = ![1, 1]`.
* `expectedContraction_uniform_zero_counterexample`: refutes the remark after `Lemma B.3`
  (`appendix.tex` line 282) claiming `ρ̂_A = ρ̂_B = 0` when `a_{ij} = b_{ij} = 1/m`, `p̂_{ij} = 1`.
* `lemmaB6_verbatim_counterexample`: refutes verbatim `Lemma B.6` (`appendix.tex` `Eq. (33)`), where
  the factor `m` on `1 ∇F(x̄^(k))` is omitted.
* `lemmaB5_iii_verbatim_counterexample`: refutes verbatim `Lemma B.5(iii)` (`appendix.tex`
  `Eq. (32)`) under `η_i^(0) < lrBoundVerbatim`.
* `lemmaC2_verbatim_counterexample`: refutes verbatim `Lemma C.2` (`appendix.tex` `Eq. (35)`), where
  the `c_{B0} m^2 E[‖ȳ^(k)‖²]` term from `Lemma B.4(ii)` is dropped.
* `eq36_transition_index_counterexample`: refutes the shifted transition product `Ψ^(k-1:r)` in
  `appendix.tex` `Eq. (36)` (line 439) at `k = 1` under
  time-varying learning rates (for both verbatim and repaired scalars).

## Source correspondence

Counterexamples to `appendix.tex` (`Lemmas B.3, B.5(iii), B.6, C.2`,
`Eq. (36)`).

## Formalization Notes

Each theorem corresponds directly to a numbered entry in `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section SharedModels

/-- Homogeneous 2-client 1D quadratic loss `F₀(x) = F₁(x) = ‖x‖² / 2` with `L_i = L̄ = 1`,
`gradF_i x = globalGrad x = x`, and `globalF x = ‖x‖² / 2`. -/
@[expose]
def homQuadLoss : DecentralizedLoss 2 1 :=
  mkQuadLoss (m := 2) (n := 1) ![1, 1] (fun i ↦ by fin_cases i <;> norm_num) ![0, 0]

lemma homQuadLoss_gradF (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    homQuadLoss.gradF i x = x := by
  have hw : (![1, 1] : Fin 2 → ℝ) i = 1 := by fin_cases i <;> rfl
  have hc : (![(0 : EuclideanSpace ℝ (Fin 1)), 0]) i = 0 := by fin_cases i <;> rfl
  change ((![1, 1] : Fin 2 → ℝ) i) • (x - (![(0 : EuclideanSpace ℝ (Fin 1)), 0]) i) = x
  rw [hw, hc, sub_zero, one_smul]

lemma homQuadLoss_L (i : Fin 2) : homQuadLoss.L i = 1 := by
  fin_cases i <;> rfl

lemma homQuadLoss_globalGrad (x : EuclideanSpace ℝ (Fin 1)) :
    globalGrad homQuadLoss x = x := by
  rw [globalGrad_def, Fin.sum_univ_two, homQuadLoss_gradF 0, homQuadLoss_gradF 1]
  ext j; fin_cases j; norm_num [PiLp.smul_apply, PiLp.add_apply]; ring

lemma homQuadLoss_globalLip : globalLip homQuadLoss = 1 := by
  rw [globalLip_def, Fin.sum_univ_two, homQuadLoss_L 0, homQuadLoss_L 1]; norm_num

/-- `GradDiversity` witness `δ₀ = δ₁ = ![1, 1]` for `homQuadLoss`. -/
@[expose]
def homQuadDiv : GradDiversity homQuadLoss where
  δ₀ := ![1, 1]
  δ₁ := ![1, 1]
  δ₀_pos i := by fin_cases i <;> norm_num
  δ₁_pos i := by fin_cases i <;> norm_num
  grad_sq_le i x := by
    rw [homQuadLoss_gradF, homQuadLoss_globalGrad]
    have h0 : (![(1 : ℝ), 1]) i = 1 := by fin_cases i <;> rfl
    rw [h0]; nlinarith [sq_nonneg ‖x‖]

lemma symm_sporadic_of_ones {vHat : Fin 2 → Fin 2 → ℝ} (hv : ∀ i j, vHat i j = 1) :
    sporadicRowMatrix finTwoSymmMixingGraph vHat =
        Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] ∧
      sporadicColMatrix finTwoSymmMixingGraph vHat =
        Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := by
  have hA : finTwoSymmMixingGraph.A = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := rfl
  have hB : finTwoSymmMixingGraph.B = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := rfl
  constructor
  · ext i j; by_cases hij : i = j
    · subst hij; rw [sporadicRowMatrix_apply_self]
      have hf : Finset.univ.filter (· ≠ i) = {1 - i} := by fin_cases i <;> decide
      rw [hf, Finset.sum_singleton, hv, hA]; fin_cases i <;> norm_num
    · rw [sporadicRowMatrix_apply_ne _ _ hij, hv, hA]; fin_cases i <;> fin_cases j <;> simp_all
  · ext i j; by_cases hij : i = j
    · subst hij; rw [sporadicColMatrix_apply_self]
      have hf : Finset.univ.filter (· ≠ i) = {1 - i} := by fin_cases i <;> decide
      rw [hf, Finset.sum_singleton, hv, hB]; fin_cases i <;> norm_num
    · rw [sporadicColMatrix_apply_ne _ _ hij, hv, hB]; fin_cases i <;> fin_cases j <;> simp_all

lemma ae_all_fin2 {α : Type*} [MeasurableSpace α] {μ : Measure α} {P : Fin 2 → α → Prop}
    (h : ∀ i, ∀ᵐ ω ∂μ, P i ω) : ∀ᵐ ω ∂μ, ∀ i, P i ω := by
  filter_upwards [h 0, h 1] with ω h0 h1 i
  fin_cases i
  · exact h0
  · exact h1

lemma ae_all_fin2_fin2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {P : Fin 2 → Fin 2 → α → Prop} (h : ∀ i j, ∀ᵐ ω ∂μ, P i j ω) :
    ∀ᵐ ω ∂μ, ∀ i j, P i j ω := by
  filter_upwards [ae_all_fin2 (h 0), ae_all_fin2 (h 1)] with ω h0 h1 i j
  fin_cases i
  · exact h0 j
  · exact h1 j

end SharedModels

section ErrataB6AndB3

/-- Refutation of the remark after `Lemma B.3` (`appendix.tex` line 282) claiming that a fully
connected graph with `a_{ij} = b_{ij} = 1 / m`, `D(𝒢) = K(𝒢) = 1`, and `p̂_{ij} = 1` yields
`ρ̂_A = ρ̂_B = 0`: the explicit `Lemma B.3` formulas evaluate to `1 / 2` on `finTwoSymmMixingGraph`.
-/
theorem expectedContraction_uniform_zero_counterexample :
    let p : Fin 2 → ℝ := ![1, 1]
    let pHat : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let S := mkInfinitePiSpodGTProcess quadPairLoss finTwoSymmMixingGraph ![1, 1] ![1, 1]
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) ![1, 1] ![1, 1]
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      p (fun i ↦ by fin_cases i <;> norm_num [p]) (fun i ↦ by fin_cases i <;> norm_num [p])
      pHat (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ 0) (fun _ _ ↦ le_rfl) (fun _ ↦ 0) ![0, 0] e0Vec
      (fun i ↦ by fin_cases i <;> norm_num)
    let R_A := completeDirectedRouting finTwoSymmMixingGraph_A_pos
    let R_B := completeDirectedRouting finTwoSymmMixingGraph_B_pos
    R_A.maxLength = 1 ∧ Matrix.maxEdgeUtility R_A = 1 ∧
      R_B.maxLength = 1 ∧ Matrix.maxEdgeUtility R_B = 1 ∧
      rhoHatA S R_A = 1 / 2 ∧ rhoHatB S R_B = 1 / 2 ∧
      rhoHatA S R_A ≠ 0 ∧ rhoHatB S R_B ≠ 0 := by
  intro p pHat S R_A R_B
  obtain ⟨hrA, hrB, _, _, _, _, _, _, _⟩ :=
    finTwoSymm_rates_one S (fun _ _ ↦ rfl) R_A R_B rfl rfl
  refine ⟨completeDirectedRouting_maxLength le_rfl finTwoSymmMixingGraph_A_pos,
    completeDirectedRouting_maxEdgeUtility le_rfl finTwoSymmMixingGraph_A_pos,
    completeDirectedRouting_maxLength le_rfl finTwoSymmMixingGraph_B_pos,
    completeDirectedRouting_maxEdgeUtility le_rfl finTwoSymmMixingGraph_B_pos,
    hrA, hrB, by rw [hrA]; norm_num, by rw [hrB]; norm_num⟩

/-- Counterexample to verbatim `Lemma B.6` (`appendix.tex` `Eq. (33)`, omitting the factor `m` on
`1 ∇F(x̄^(k))`): on `finTwoSymmMixingGraph`, `quadPairLoss`, `p = B = D = p̂ = 1`,
`x₀ = fun _ ↦ 10 e₀`, at `k = 0`, the literal LHS equals `100` while the literal RHS equals `6`. -/
theorem lemmaB6_verbatim_counterexample :
    let p : Fin 2 → ℝ := ![1, 1]
    let pHat : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let μ := prodMeasure p (fun i ↦ by fin_cases i <;> norm_num [p])
      (fun i ↦ by fin_cases i <;> norm_num [p]) pHat (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    let S := mkInfinitePiSpodGTProcess quadPairLoss finTwoSymmMixingGraph ![1, 1] ![1, 1]
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) ![1, 1] ![1, 1]
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      p (fun i ↦ by fin_cases i <;> norm_num [p]) (fun i ↦ by fin_cases i <;> norm_num [p])
      pHat (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ 0) (fun _ _ ↦ le_rfl) (fun _ ↦ (10 : ℝ) • e0Vec) ![0, 0] e0Vec
      (fun i ↦ by fin_cases i <;> norm_num)
    let R_B := completeDirectedRouting finTwoSymmMixingGraph_B_pos
    3 * (rhoHatB S R_B + rho0B S) *
        ∫ ω, weightedRowNormSq (piHat S)
          (fun i ↦ (piHat S i)⁻¹ • S.Y 0 ω i - (2 : ℝ) • yBar S 0 ω) ∂μ +
        (2 : ℝ) ^ 2 * (1 + 3 * rho0B S) * (avgSigma0Sq S + 3 * avgDelta0Sq quadPairDiv S) +
        (2 : ℝ) * (1 + 3 * rho0B S) * kappa1 S *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X 0 ω i - xBar S 0 ω) ∂μ +
        (2 : ℝ) ^ 2 * (2 * avgSigma1Sq S + 3 * avgDelta1Sq quadPairDiv S +
            3 * rho0B S * kappa2 quadPairDiv S) *
          ∫ ω, ‖globalGrad quadPairLoss (xBar S 0 ω)‖ ^ 2 ∂μ <
      ∫ ω, weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ •
          (∑ j, sporadicColMatrix finTwoSymmMixingGraph (S.vHat 0 ω) i j • S.Y 0 ω j) -
          globalGrad quadPairLoss (xBar S 0 ω)) ∂μ := by
  intro p pHat μ S R_B
  have _ : IsProbabilityMeasure μ := S.prob
  obtain ⟨hphi, hpi⟩ := finTwoSymmMixingGraph_statVecs S rfl
  obtain ⟨_, hrB, _, hr0B, _, _, _, _, _⟩ :=
    finTwoSymm_rates_one S (fun _ _ ↦ rfl)
      (completeDirectedRouting finTwoSymmMixingGraph_A_pos) R_B rfl rfl
  have hBD : ∀ i : Fin 2, (S.B i : ℝ) = 1 ∧ (S.D i : ℝ) = 1 := fun i ↦ by
    fin_cases i <;> exact ⟨Nat.cast_one, Nat.cast_one⟩
  have hp_one : ∀ i : Fin 2, S.p i = 1 := fun i ↦ by
    fin_cases i <;> rfl
  have hX0 : ∀ ω i, S.X 0 ω i = (10 : ℝ) • e0Vec := fun _ _ ↦ rfl
  have hxBar0 : ∀ ω, xBar S 0 ω = (10 : ℝ) • e0Vec := fun ω ↦ by
    rw [xBar_def]; simp_rw [hX0, ← Finset.sum_smul, phiHat_sum S, one_smul]
  have hxCons0 : ∀ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X 0 ω i - xBar S 0 ω) = 0 :=
    fun ω ↦ by simp [weightedRowNormSq_def, hX0, hxBar0]
  have hs0 : avgSigma0Sq S = 0 := by
    rw [avgSigma0Sq_def, avgFin_def, Fin.sum_univ_two, (hBD 0).1, (hBD 0).2, (hBD 1).1, (hBD 1).2]
    norm_num
  have hs1 : avgSigma1Sq S = 0 := by
    rw [avgSigma1Sq_def, avgFin_def, Fin.sum_univ_two, (hBD 0).1, (hBD 0).2, (hBD 1).1, (hBD 1).2]
    norm_num
  have hd0 : avgDelta0Sq quadPairDiv S = 0 := by
    rw [avgDelta0Sq_def, avgFin_def, Fin.sum_univ_two, hp_one 0, hp_one 1]; norm_num
  have hd1 : avgDelta1Sq quadPairDiv S = 0 := by
    rw [avgDelta1Sq_def, avgFin_def, Fin.sum_univ_two, hp_one 0, hp_one 1]; norm_num
  have hg0 : ∀ ω i, S.g 0 ω i = quadPairLoss.gradF i ((10 : ℝ) • e0Vec) := fun ω i ↦ by
    change quadPairLoss.gradF i ((10 : ℝ) • e0Vec) +
      (radFun 0 ω i * ((![(0 : ℝ), 0]) i * _)) • e0Vec = _
    have h0 : (![(0 : ℝ), 0]) i = 0 := by fin_cases i <;> rfl
    rw [h0, zero_mul, mul_zero, zero_smul, add_zero]
  have hv0_ae : ∀ᵐ ω ∂μ, ∀ i : Fin 2, S.v 0 ω i = 1 :=
    ae_all_fin2 fun i ↦ vFun_ae_one p (fun i ↦ by fin_cases i <;> norm_num [p])
      (fun i ↦ by fin_cases i <;> norm_num [p]) pHat (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) 0 (by fin_cases i <;> rfl)
  have hvHat_ae : ∀ᵐ ω ∂μ, ∀ i j : Fin 2, S.vHat 0 ω i j = 1 :=
    ae_all_fin2_fin2 fun i j ↦ vHatFun_ae_one p (fun i ↦ by fin_cases i <;> norm_num [p])
      (fun i ↦ by fin_cases i <;> norm_num [p]) pHat (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) 0 rfl
  have hY_ae : ∀ᵐ ω ∂μ, S.Y 0 ω 0 = (9 : ℝ) • e0Vec ∧ S.Y 0 ω 1 = (11 : ℝ) • e0Vec ∧
      yBar S 0 ω = (10 : ℝ) • e0Vec := by
    filter_upwards [hv0_ae] with ω hv
    have hy0 : S.Y 0 ω 0 = (9 : ℝ) • e0Vec := by
      rw [S.Y_zero, hv 0, one_smul, hg0, quadPairLoss_gradF_zero]
      rw [show (10 : ℝ) • e0Vec - e0Vec = (10 - 1 : ℝ) • e0Vec by rw [sub_smul, one_smul]]; norm_num
    have hy1 : S.Y 0 ω 1 = (11 : ℝ) • e0Vec := by
      rw [S.Y_zero, hv 1, one_smul, hg0, quadPairLoss_gradF_one]
      rw [show (10 : ℝ) • e0Vec + e0Vec = (10 + 1 : ℝ) • e0Vec by rw [add_smul, one_smul]]; norm_num
    have hyb : yBar S 0 ω = (10 : ℝ) • e0Vec := by
      rw [yBar_def, Fin.sum_univ_two, hy0, hy1, ← add_smul, smul_smul]; norm_num
    exact ⟨hy0, hy1, hyb⟩
  have hy_disp : ∫ ω, weightedRowNormSq (piHat S)
      (fun i ↦ (piHat S i)⁻¹ • S.Y 0 ω i - (2 : ℝ) • yBar S 0 ω) ∂μ = 4 := by
    have hae : (fun ω ↦ weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • S.Y 0 ω i - (2 : ℝ) • yBar S 0 ω)) =ᵐ[μ] fun _ ↦ (4 : ℝ) := by
      filter_upwards [hY_ae] with ω ⟨hy0, hy1, hyb⟩
      rw [weightedRowNormSq_def, Fin.sum_univ_two, hpi]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hy0, hy1, hyb, smul_smul]
      rw [show ((1 / 2 : ℝ)⁻¹ * 9) • e0Vec - (2 * 10 : ℝ) • e0Vec = (-2 : ℝ) • e0Vec by
          rw [← sub_smul]; norm_num,
        show ((1 / 2 : ℝ)⁻¹ * 11) • e0Vec - (2 * 10 : ℝ) • e0Vec = (2 : ℝ) • e0Vec by
          rw [← sub_smul]; norm_num,
        norm_smul, norm_smul, norm_e0Vec]
      norm_num
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hlhs_eq : ∫ ω, weightedRowNormSq (piHat S)
      (fun i ↦ (piHat S i)⁻¹ •
        (∑ j, sporadicColMatrix finTwoSymmMixingGraph (S.vHat 0 ω) i j • S.Y 0 ω j) -
        globalGrad quadPairLoss (xBar S 0 ω)) ∂μ = 100 := by
    have hae : (fun ω ↦ weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ •
          (∑ j, sporadicColMatrix finTwoSymmMixingGraph (S.vHat 0 ω) i j • S.Y 0 ω j) -
          globalGrad quadPairLoss (xBar S 0 ω))) =ᵐ[μ] fun _ ↦ (100 : ℝ) := by
      filter_upwards [hY_ae, hvHat_ae] with ω ⟨hy0, hy1, _⟩ hvHat
      have hB := (symm_sporadic_of_ones hvHat).2
      rw [weightedRowNormSq_def, Fin.sum_univ_two, hpi, hB, hxBar0, quadPairLoss_globalGrad]
      simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        hy0, hy1, smul_smul]
      rw [show ((1 / 2 : ℝ) * 9) • e0Vec + ((1 / 2 : ℝ) * 11) • e0Vec = (10 : ℝ) • e0Vec by
          rw [← add_smul]; norm_num,
        smul_smul,
        show ((1 / 2 : ℝ)⁻¹ * 10) • e0Vec - (10 : ℝ) • e0Vec = (10 : ℝ) • e0Vec by
          rw [← sub_smul]; norm_num,
        norm_smul, norm_e0Vec]
      norm_num
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  simp_rw [hxCons0, integral_zero]
  rw [hy_disp, hlhs_eq, hrB, hr0B, hs0, hs1, hd0, hd1]
  norm_num

end ErrataB6AndB3

section ErratumB5iii

/-- Counterexample to verbatim `Lemma B.5(iii)` (`appendix.tex` `Eq. (32)`): on
`finTwoSymmMixingGraph`, `homQuadLoss`, `homQuadDiv`, `p = 1`, `p̂ = 1`, `B = ![2, 2]`,
`D = ![4, 4]`, `σ₀ = σ₁ = ![2, 2]`, `x₀ = fun _ ↦ 0`, and `η = ![1/1000, 1/1000] <
lrBoundVerbatim`, at `k = 0`, the exact LHS equals `4 + 2 η + 2 η² = 4.002002` while the literal
RHS equals `4 + 9 η² = 4.000009`. -/
theorem lemmaB5_iii_verbatim_counterexample :
    let p : Fin 2 → ℝ := ![1, 1]
    let pHat : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let μ := prodMeasure p (fun i ↦ by fin_cases i <;> norm_num [p])
      (fun i ↦ by fin_cases i <;> norm_num [p]) pHat (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    let η : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 1000
    let S := mkInfinitePiSpodGTProcess homQuadLoss finTwoSymmMixingGraph ![4, 4] ![2, 2]
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) ![2, 2] ![2, 2]
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      p (fun i ↦ by fin_cases i <;> norm_num [p]) (fun i ↦ by fin_cases i <;> norm_num [p])
      pHat (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      η (fun _ _ ↦ by norm_num) (fun _ ↦ 0) ![1, 1] e0Vec
      (fun i ↦ by fin_cases i <;> simp [norm_sq_e0Vec])
    let R_A := completeDirectedRouting finTwoSymmMixingGraph_A_pos
    let R_B := completeDirectedRouting finTwoSymmMixingGraph_B_pos
    (∀ i, S.η 0 i < lrBoundVerbatim homQuadDiv S R_A R_B) ∧
      2 * (2 : ℝ) * avgMixed0 homQuadDiv S +
        kappa4 S * (∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X 1 ω i - xBar S 1 ω) ∂μ +
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X 0 ω i - xBar S 0 ω) ∂μ) +
        3 * (2 : ℝ) * avgMixed1 homQuadDiv S * ∫ ω, ‖globalGrad homQuadLoss (xBar S 0 ω)‖ ^ 2 ∂μ +
        (2 : ℝ) * kappa5 homQuadDiv S * ∫ ω, ‖xBar S 1 ω - xBar S 0 ω‖ ^ 2 ∂μ <
      ∫ ω, rowNormSq (fun i ↦ S.v 1 ω i • S.g 1 ω i - S.v 0 ω i • S.g 0 ω i) ∂μ := by
  intro p pHat μ η S R_A R_B
  have _ : IsProbabilityMeasure μ := S.prob
  obtain ⟨hphi, hpi⟩ := finTwoSymmMixingGraph_statVecs S rfl
  obtain ⟨_, _, hr0A, _, hrtA, hrtB, hk3, _, _⟩ :=
    finTwoSymm_rates_one S (fun _ _ ↦ rfl) R_A R_B rfl rfl
  have hS_params : ∀ i : Fin 2, S.p i = 1 ∧ (S.B i : ℝ) = 2 ∧ (S.D i : ℝ) = 4 ∧
      S.σ₀ i = 2 ∧ S.σ₁ i = 2 := fun i ↦ by
    fin_cases i <;> exact ⟨rfl, Nat.cast_ofNat, Nat.cast_ofNat, rfl, rfl⟩
  have ham0 : avgMixed0 homQuadDiv S = 1 := by
    rw [avgMixed0_def, avgFin_def, Fin.sum_univ_two, (hS_params 0).1, (hS_params 0).2.1,
      (hS_params 0).2.2.1, (hS_params 0).2.2.2.1, (hS_params 1).1, (hS_params 1).2.1,
      (hS_params 1).2.2.1, (hS_params 1).2.2.2.1]
    norm_num
  have ham1 : avgMixed1 homQuadDiv S = 2 := by
    rw [avgMixed1_def, avgFin_def, Fin.sum_univ_two, (hS_params 0).1, (hS_params 0).2.1,
      (hS_params 0).2.2.1, (hS_params 0).2.2.2.2, (hS_params 1).1, (hS_params 1).2.1,
      (hS_params 1).2.2.1, (hS_params 1).2.2.2.2]
    norm_num
  have hk4 : kappa4 S = 14 := by
    change Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦
      (S.p i / phiHat S i) *
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip homQuadLoss ^ 2 +
          5 * homQuadLoss.L i ^ 2)) = 14
    have hpt : ∀ i : Fin 2, (S.p i / phiHat S i) *
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip homQuadLoss ^ 2 +
          5 * homQuadLoss.L i ^ 2) = 14 := fun i ↦ by
      rw [hphi, homQuadLoss_globalLip, homQuadLoss_L i, (hS_params i).1, (hS_params i).2.1,
        (hS_params i).2.2.1, (hS_params i).2.2.2.2]
      fin_cases i <;> norm_num
    simp_rw [hpt]; exact Finset.sup'_const _ _
  have hk5 : kappa5 homQuadDiv S = 9 := by
    rw [kappa5_def, ham1, homQuadLoss_globalLip, avgFin_def, Fin.sum_univ_two, homQuadLoss_L 0,
      homQuadLoss_L 1, (hS_params 0).1, (hS_params 1).1]
    norm_num
  have hlr : ∀ i, S.η 0 i < lrBoundVerbatim homQuadDiv S R_A R_B := fun i ↦ by
    change (1 / 1000 : ℝ) < lrBoundVerbatim homQuadDiv S R_A R_B
    rw [lrBoundVerbatim_def, hk3, hrtA, hrtB, hr0A, hk4, hk5]
    have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h9 : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs3 : Real.sqrt ((2 : ℕ) + 1 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hs15 : Real.sqrt (1 + 1 / 2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hs28 : Real.sqrt (2 * 14 + (2 : ℕ) * 9 * 0 : ℝ) ≤ 6 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hs6 : Real.sqrt ((2 : ℕ) * ((2 : ℕ) + 1) : ℝ) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt (1 - 1 / 2 : ℝ) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hpos3 : 0 < Real.sqrt ((2 : ℕ) + 1 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hpos15 : 0 < Real.sqrt (1 + 1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hpos28 : 0 < Real.sqrt (2 * 14 + (2 : ℕ) * 9 * 0 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hpos6 : 0 < Real.sqrt ((2 : ℕ) * ((2 : ℕ) + 1) : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    rw [h14, show (1 / (2 * (1 / 2 : ℝ))) = 1 by norm_num, one_mul, h9]
    refine lt_min (lt_min ?_ ?_) ?_
    · have hb1 : 1 / 8 ≤ 1 / (4 * Real.sqrt ((2 : ℕ) + 1 : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      have hb2 : 1 / 4 ≤ (1 - 1 / 2) / Real.sqrt (1 + 1 / 2 : ℝ) := by
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) hpos15 hs15; linarith
      have hb3 : 1 / 6 ≤ 1 / Real.sqrt (2 * 14 + (2 : ℕ) * 9 * 0 : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one hpos28 hs28
      have h12 := mul_le_mul hb1 hb2 (by norm_num) (by positivity)
      have h123 := mul_le_mul h12 hb2 (by norm_num) (by positivity)
      have h1234 := mul_le_mul h123 hb3 (by norm_num) (by positivity)
      linarith
    · linarith
    · have hb1 : 1 / 6 ≤ 1 / (2 * Real.sqrt ((2 : ℕ) * ((2 : ℕ) + 1) : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      have hb2 : 1 / 4 ≤ (1 - 1 / 2) / Real.sqrt (1 + 1 / 2 : ℝ) := by
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) hpos15 hs15; linarith
      have h12 := mul_le_mul hb1 hb2 (by norm_num) (by positivity)
      linarith
  refine ⟨hlr, ?_⟩
  have hX0 : ∀ ω i, S.X 0 ω i = 0 := fun _ _ ↦ rfl
  have hxBar0 : ∀ ω, xBar S 0 ω = 0 := fun ω ↦ by
    rw [xBar_def]; simp_rw [hX0, smul_zero, Finset.sum_const_zero]
  have hxCons0 : ∀ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X 0 ω i - xBar S 0 ω) = 0 :=
    fun ω ↦ by simp [weightedRowNormSq_def, hX0, hxBar0]
  have hgg0 : ∀ ω, ‖globalGrad homQuadLoss (xBar S 0 ω)‖ ^ 2 = 0 := fun ω ↦ by
    rw [hxBar0, homQuadLoss_globalGrad]; simp
  have hg0 : ∀ ω i, S.g 0 ω i = radFun 0 ω i • e0Vec := fun ω i ↦ by
    have hns : gradNoiseScale homQuadLoss ![4, 4] ![2, 2] ![2, 2] ![2, 2] ![1, 1] i 0 = 1 := by
      rw [gradNoiseScale_def, homQuadLoss_globalGrad]
      fin_cases i <;>
        · change (1 : ℝ) * Real.sqrt (((1 - (2 : ℝ) / 4) / 2) * (2 ^ 2 + 2 ^ 2 * ‖(0 :
            EuclideanSpace ℝ (Fin 1))‖ ^ 2)) = 1
          norm_num
    change homQuadLoss.gradF i 0 +
      (radFun 0 ω i * gradNoiseScale homQuadLoss ![4, 4] ![2, 2] ![2, 2] ![2, 2] ![1, 1] i 0) •
        e0Vec = radFun 0 ω i • e0Vec
    rw [homQuadLoss_gradF, hns, zero_add, mul_one]
  have hv0_ae : ∀ᵐ ω ∂μ, ∀ i : Fin 2, S.v 0 ω i = 1 :=
    ae_all_fin2 fun i ↦ vFun_ae_one p (fun i ↦ by fin_cases i <;> norm_num [p])
      (fun i ↦ by fin_cases i <;> norm_num [p]) pHat (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) 0 (by fin_cases i <;> rfl)
  have hv1_ae : ∀ᵐ ω ∂μ, ∀ i : Fin 2, S.v 1 ω i = 1 :=
    ae_all_fin2 fun i ↦ vFun_ae_one p (fun i ↦ by fin_cases i <;> norm_num [p])
      (fun i ↦ by fin_cases i <;> norm_num [p]) pHat (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) 1 (by fin_cases i <;> rfl)
  have hvHat_ae : ∀ᵐ ω ∂μ, ∀ i j : Fin 2, S.vHat 0 ω i j = 1 :=
    ae_all_fin2_fin2 fun i j ↦ vHatFun_ae_one p (fun i ↦ by fin_cases i <;> norm_num [p])
      (fun i ↦ by fin_cases i <;> norm_num [p]) pHat (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) 0 rfl
  have hX1_ae : ∀ᵐ ω ∂μ, ∀ i : Fin 2, S.X 1 ω i =
      (-(1 / 2000 : ℝ) * (radFun 0 ω 0 + radFun 0 ω 1)) • e0Vec := by
    filter_upwards [hv0_ae, hvHat_ae] with ω hv0 hvHat i
    have hB := (symm_sporadic_of_ones hvHat).2
    rw [S.X_step, hB]
    simp_rw [hX0, smul_zero, Finset.sum_const_zero, zero_sub, Fin.sum_univ_two, S.Y_zero, hv0,
      one_smul, hg0]
    have hηi : S.η 0 i = 1 / 1000 := rfl
    rw [hηi]
    fin_cases i <;>
      · simp only [Matrix.of_apply, smul_smul, ← add_smul, ← neg_smul]
        congr 1
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
  have hxBar1_ae : ∀ᵐ ω ∂μ, xBar S 1 ω =
      (-(1 / 2000 : ℝ) * (radFun 0 ω 0 + radFun 0 ω 1)) • e0Vec := by
    filter_upwards [hX1_ae] with ω hX1
    rw [xBar_def]; simp_rw [hX1, ← Finset.sum_smul, phiHat_sum S, one_smul]
  have hxCons1_ae : (fun ω ↦ weightedRowNormSq (phiHat S) (fun i ↦ S.X 1 ω i - xBar S 1 ω)) =ᵐ[μ]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hX1_ae, hxBar1_ae] with ω hX1 hxb
    simp [weightedRowNormSq_def, hX1, hxb]
  have hrad_indep := radFun_iIndepFun p (fun i ↦ by fin_cases i <;> norm_num [p])
    (fun i ↦ by fin_cases i <;> norm_num [p]) pHat (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
  have hrad_prod_zero : ∫ ω, radFun 0 ω 0 * radFun 0 ω 1 ∂μ = 0 := by
    have hind : IndepFun (fun ω : ProdOmega 2 ↦ radFun 0 ω 0)
        (fun ω : ProdOmega 2 ↦ radFun 0 ω 1) μ :=
      hrad_indep.indepFun (show ((0, (0 : Fin 2)) : ℕ × Fin 2) ≠ (0, 1) by decide)
    have hm0 : Measurable (fun ω : ProdOmega 2 ↦ radFun 0 ω 0) :=
      ((radFun_stronglyMeasurable_filtH 0 0).mono (filtH_le 2 0)).measurable
    have hm1 : Measurable (fun ω : ProdOmega 2 ↦ radFun 0 ω 1) :=
      ((radFun_stronglyMeasurable_filtH 0 1).mono (filtH_le 2 0)).measurable
    rw [hind.integral_fun_mul_eq_mul_integral hm0.aestronglyMeasurable hm1.aestronglyMeasurable,
      integral_radFun, zero_mul]
  have hsum_rad_sq : ∫ ω, (radFun 0 ω 0 + radFun 0 ω 1) ^ 2 ∂μ = 2 := by
    have hpt : (fun ω : ProdOmega 2 ↦ (radFun 0 ω 0 + radFun 0 ω 1) ^ 2) =
        fun ω ↦ 2 + 2 * (radFun 0 ω 0 * radFun 0 ω 1) := by
      ext ω
      calc (radFun 0 ω 0 + radFun 0 ω 1) ^ 2
          = radFun 0 ω 0 ^ 2 + radFun 0 ω 1 ^ 2 + 2 * (radFun 0 ω 0 * radFun 0 ω 1) := by ring
        _ = 1 + 1 + 2 * (radFun 0 ω 0 * radFun 0 ω 1) := by
            rw [radFun_sq (m := 2) 0 ω 0, radFun_sq (m := 2) 0 ω 1]
        _ = 2 + 2 * (radFun 0 ω 0 * radFun 0 ω 1) := by ring
    have hint_p : Integrable (fun ω ↦ radFun 0 ω 0 * radFun 0 ω 1) μ :=
      Integrable.of_bound
        ((((radFun_stronglyMeasurable_filtH 0 0).mono (filtH_le 2 0)).mul
          ((radFun_stronglyMeasurable_filtH 0 1).mono (filtH_le 2 0))).aestronglyMeasurable) 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, radFun_abs, radFun_abs]; norm_num)
    rw [hpt, integral_add (integrable_const _) (hint_p.const_mul 2), integral_const, probReal_univ,
      one_smul, integral_const_mul, hrad_prod_zero, mul_zero, add_zero]
  have hstep_sq : ∫ ω, ‖xBar S 1 ω - xBar S 0 ω‖ ^ 2 ∂μ = 1 / 2000000 := by
    have hae : (fun ω ↦ ‖xBar S 1 ω - xBar S 0 ω‖ ^ 2) =ᵐ[μ]
        fun ω ↦ (1 / 4000000 : ℝ) * (radFun 0 ω 0 + radFun 0 ω 1) ^ 2 := by
      filter_upwards [hxBar1_ae] with ω hxb
      rw [hxb, hxBar0, sub_zero, norm_smul, Real.norm_eq_abs, norm_e0Vec, mul_one, sq_abs, mul_pow]
      ring
    rw [integral_congr_ae hae, integral_const_mul, hsum_rad_sq]; norm_num
  have hterm_i : ∀ i : Fin 2, ∫ ω, ‖S.v 1 ω i • S.g 1 ω i - S.v 0 ω i • S.g 0 ω i‖ ^ 2 ∂μ =
      2 + (1 / 1000 : ℝ) + (1 / 1000000 : ℝ) := fun i ↦ by
    let a : ProdOmega 2 → EuclideanSpace ℝ (Fin 1) := fun ω ↦ S.X 1 ω i - S.g 0 ω i
    let b : ProdOmega 2 → EuclideanSpace ℝ (Fin 1) := fun ω ↦
      (radFun 1 ω i * gradNoiseScale homQuadLoss ![4, 4] ![2, 2] ![2, 2] ![2, 2] ![1, 1] i
        (S.X 1 ω i)) • e0Vec
    have hg1_eq : ∀ ω, S.g 1 ω i = homQuadLoss.gradF i (S.X 1 ω i) + b ω := fun _ ↦ rfl
    have ha_mem : MemLp a 2 μ := (X_memLp S 1 i).sub (S.g_memLp 0 i)
    have hb_mem : MemLp b 2 μ := by
      have heq : b = fun ω ↦ S.g 1 ω i - homQuadLoss.gradF i (S.X 1 ω i) := by
        ext ω; rw [hg1_eq]; simp
      rw [heq]; exact (S.g_memLp 1 i).sub (gradF_X_memLp S 1 i)
    have hsplit_ae : (fun ω ↦ ‖S.v 1 ω i • S.g 1 ω i - S.v 0 ω i • S.g 0 ω i‖ ^ 2) =ᵐ[μ]
        fun ω ↦ (‖a ω‖ ^ 2 + ‖b ω‖ ^ 2) + 2 * ⟪a ω, b ω⟫ := by
      filter_upwards [hv0_ae, hv1_ae] with ω hv0 hv1
      have hrew : S.v 1 ω i • S.g 1 ω i - S.v 0 ω i • S.g 0 ω i = a ω + b ω := by
        rw [hv0, hv1, one_smul, one_smul, hg1_eq, homQuadLoss_gradF]
        dsimp only [a]; abel
      rw [hrew, norm_add_sq_real]; ring
    have ha_int : Integrable (fun ω ↦ ‖a ω‖ ^ 2) μ := ha_mem.integrable_norm_pow two_ne_zero
    have hb_int : Integrable (fun ω ↦ ‖b ω‖ ^ 2) μ := hb_mem.integrable_norm_pow two_ne_zero
    have hc_int : Integrable (fun ω ↦ 2 * ⟪a ω, b ω⟫) μ :=
      (memLp_integrable_inner ha_mem hb_mem).const_mul 2
    have hcross_zero : ∫ ω, ⟪a ω, b ω⟫ ∂μ = 0 := by
      have hrew : ∀ ω, ⟪a ω, b ω⟫ = ⟪S.g 1 ω i - homQuadLoss.gradF i (S.X 1 ω i), a ω⟫ :=
        fun ω ↦ by rw [real_inner_comm, hg1_eq, add_sub_cancel_left]
      simp_rw [hrew]
      have ha_meas : StronglyMeasurable[S.𝒢V 1] a :=
        ((S.X_meas 1 i).mono (S.𝒢_le_𝒢V 1)).sub
          ((S.g_meas 0 i).mono ((S.ℋ_le_𝒢_succ 0).trans (S.𝒢_le_𝒢V 1)))
      exact gradF_X_sub_g_integral_inner_eq_zero S 1 i ha_mem ha_meas
    have hb_sq : ∫ ω, ‖b ω‖ ^ 2 ∂μ = 1 + 1 / 2000000 := by
      have hae : (fun ω ↦ ‖b ω‖ ^ 2) =ᵐ[μ]
          fun ω ↦ 1 + (1 / 4000000 : ℝ) * (radFun 0 ω 0 + radFun 0 ω 1) ^ 2 := by
        filter_upwards [hX1_ae] with ω hX1
        have hns_sq : gradNoiseScale homQuadLoss ![4, 4] ![2, 2] ![2, 2] ![2, 2] ![1, 1] i
            (S.X 1 ω i) ^ 2 = 1 + ‖S.X 1 ω i‖ ^ 2 := by
          rw [gradNoiseScale_def, homQuadLoss_globalGrad]
          have hamp : (![(1 : ℝ), 1]) i = 1 := by fin_cases i <;> rfl
          have hB2 : ((![2, 2] : Fin 2 → ℕ) i : ℝ) = 2 := by fin_cases i <;> norm_num
          have hD4 : ((![4, 4] : Fin 2 → ℕ) i : ℝ) = 4 := by fin_cases i <;> norm_num
          have hσ2 : (![(2 : ℝ), 2]) i = 2 := by fin_cases i <;> rfl
          rw [hamp, hB2, hD4, hσ2, one_mul]
          have hnn : 0 ≤ (((1 - (2 : ℝ) / 4) / 2) * (2 ^ 2 + 2 ^ 2 * ‖S.X 1 ω i‖ ^ 2)) := by
            positivity
          rw [Real.sq_sqrt hnn]; ring
        have hb_n : ‖b ω‖ ^ 2 = 1 + ‖S.X 1 ω i‖ ^ 2 := by
          simp only [b, norm_smul, Real.norm_eq_abs, norm_e0Vec, mul_one, mul_pow, sq_abs,
            radFun_sq, one_mul, hns_sq]
        rw [hb_n, hX1 i, norm_smul, Real.norm_eq_abs, norm_e0Vec, mul_one, sq_abs, mul_pow]; ring
      have hint_r : Integrable (fun ω ↦ (radFun 0 ω 0 + radFun 0 ω 1) ^ 2) μ :=
        Integrable.of_bound
          ((((radFun_stronglyMeasurable_filtH 0 0).mono (filtH_le 2 0)).add
            ((radFun_stronglyMeasurable_filtH 0 1).mono (filtH_le 2 0))).pow 2).aestronglyMeasurable
          4 (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have h0 := radFun_sq 0 ω 0; have h1 := radFun_sq 0 ω 1
            nlinarith [sq_nonneg (radFun 0 ω 0 - radFun 0 ω 1)])
      rw [integral_congr_ae hae, integral_add (integrable_const _) (hint_r.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul, hsum_rad_sq]
      norm_num
    have ha_sq : ∫ ω, ‖a ω‖ ^ 2 ∂μ = 1 + 1 / 1000 + 1 / 2000000 := by
      have hae : (fun ω ↦ ‖a ω‖ ^ 2) =ᵐ[μ]
          fun ω ↦ (1 + 1 / 1000 + 1 / 2000000 : ℝ) +
            (1 / 1000 + 1 / 2000000 : ℝ) * (radFun 0 ω 0 * radFun 0 ω 1) := by
        filter_upwards [hX1_ae] with ω hX1
        have ha_eq : a ω = (-(1 / 2000 : ℝ) * (radFun 0 ω 0 + radFun 0 ω 1) - radFun 0 ω i) •
            e0Vec := by
          simp only [a, hX1 i, hg0, ← sub_smul]
        rw [ha_eq, norm_smul, Real.norm_eq_abs, norm_e0Vec, mul_one, sq_abs]
        have h0 : radFun 0 ω 0 ^ 2 = 1 := radFun_sq 0 ω 0
        have h1 : radFun 0 ω 1 ^ 2 = 1 := radFun_sq 0 ω 1
        fin_cases i
        · have : radFun 0 ω ((fun i ↦ i) ⟨0, by decide⟩) = radFun 0 ω 0 := rfl
          rw [this]; nlinarith
        · have : radFun 0 ω ((fun i ↦ i) ⟨1, by decide⟩) = radFun 0 ω 1 := rfl
          rw [this]; nlinarith
      have hint_p : Integrable (fun ω ↦ radFun 0 ω 0 * radFun 0 ω 1) μ :=
        Integrable.of_bound
          ((((radFun_stronglyMeasurable_filtH 0 0).mono (filtH_le 2 0)).mul
            ((radFun_stronglyMeasurable_filtH 0 1).mono (filtH_le 2 0))).aestronglyMeasurable) 1
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul, radFun_abs, radFun_abs]; norm_num)
      rw [integral_congr_ae hae, integral_add (integrable_const _) (hint_p.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul, hrad_prod_zero, mul_zero,
        add_zero]
    have hab_int : Integrable (fun ω ↦ ‖a ω‖ ^ 2 + ‖b ω‖ ^ 2) μ := ha_int.add hb_int
    rw [integral_congr_ae hsplit_ae, integral_add hab_int hc_int, integral_add ha_int hb_int,
      integral_const_mul, hcross_zero, mul_zero, add_zero, ha_sq, hb_sq]
    norm_num
  have hlhs : ∫ ω, rowNormSq (fun i ↦ S.v 1 ω i • S.g 1 ω i - S.v 0 ω i • S.g 0 ω i) ∂μ =
      4 + (2 / 1000 : ℝ) + (2 / 1000000 : ℝ) := by
    simp_rw [rowNormSq_def]
    have hsum_int : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        Integrable (fun ω ↦ ‖S.v 1 ω i • S.g 1 ω i - S.v 0 ω i • S.g 0 ω i‖ ^ 2) μ := fun i _ ↦
      ((v_memLp_smul S 1 i (S.g_memLp 1 i)).sub
        (v_memLp_smul S 0 i (S.g_memLp 0 i))).integrable_norm_pow two_ne_zero
    rw [integral_finsetSum _ hsum_int, Fin.sum_univ_two, hterm_i 0, hterm_i 1]
    norm_num
  rw [integral_congr_ae hxCons1_ae, integral_zero]
  simp_rw [hxCons0, hgg0, integral_zero]
  rw [ham0, ham1, hk5, hstep_sq, hlhs]
  norm_num

end ErratumB5iii

section ErratumC2

/-- Participation probability vector `![1, 1]` used in `lemmaC2_verbatim_counterexample`. -/
@[expose]
def lemmaC2P : Fin 2 → ℝ := ![1, 1]

/-- Communication probability matrix `3999 / 4000` used in `lemmaC2_verbatim_counterexample`. -/
@[expose]
def lemmaC2PHat : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 3999 / 4000

lemma lemmaC2_p_pos (i : Fin 2) : 0 < lemmaC2P i := by fin_cases i <;> norm_num [lemmaC2P]
lemma lemmaC2_p_le (i : Fin 2) : lemmaC2P i ≤ 1 := by fin_cases i <;> norm_num [lemmaC2P]
lemma lemmaC2_pHat_pos (i j : Fin 2) : 0 < lemmaC2PHat i j := by norm_num [lemmaC2PHat]
lemma lemmaC2_pHat_le (i j : Fin 2) : lemmaC2PHat i j ≤ 1 := by norm_num [lemmaC2PHat]

/-- Canonical 2-client `SpodGTProcess` realizing the `Lemma C.2` counterexample. -/
@[expose]
def lemmaC2S : SpodGTProcess homQuadLoss finTwoSymmMixingGraph
    (prodMeasure lemmaC2P lemmaC2_p_pos lemmaC2_p_le lemmaC2PHat lemmaC2_pHat_pos
      lemmaC2_pHat_le) :=
  mkInfinitePiSpodGTProcess homQuadLoss finTwoSymmMixingGraph ![1, 1] ![1, 1]
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) ![1, 1] ![1, 1]
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    lemmaC2P lemmaC2_p_pos lemmaC2_p_le lemmaC2PHat lemmaC2_pHat_pos lemmaC2_pHat_le
    (fun _ _ ↦ 0) (fun _ _ ↦ le_rfl) (fun _ ↦ e0Vec) ![0, 0] e0Vec
    (fun i ↦ by fin_cases i <;> norm_num)

private lemma lemmaC2_rHat_le :
    let R_A := completeDirectedRouting finTwoSymmMixingGraph_A_pos
    let R_B := completeDirectedRouting finTwoSymmMixingGraph_B_pos
    ∀ i j, rHatA finTwoSymmMixingGraph R_A ≤ lemmaC2S.pHat i j ∧
      rHatB finTwoSymmMixingGraph R_B ≤ lemmaC2S.pHat i j := by
  intro R_A R_B i j
  set q : ℝ := 3999 / 4000
  have hlpeA : Matrix.leastPosEntry finTwoSymmMixingGraph.A = 1 / 2 := by
    have hA : finTwoSymmMixingGraph.A = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := rfl
    rw [hA]
    exact le_antisymm (Matrix.leastPosEntry_le (i := 0) (j := 0) (by norm_num))
      (Matrix.le_leastPosEntry_of_pos ⟨0, 0, by norm_num⟩ fun a b _ ↦ by
        fin_cases a <;> fin_cases b <;> norm_num)
  have hmaxA : Finset.univ.sup' Finset.univ_nonempty
      (fun e : Fin 2 × Fin 2 ↦ finTwoSymmMixingGraph.A e.1 e.2) = 1 / 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun ⟨a, b⟩ _ ↦ by
      have hA : finTwoSymmMixingGraph.A = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := rfl
      rw [hA]; fin_cases a <;> fin_cases b <;> norm_num)
      ((show (1 / 2 : ℝ) = finTwoSymmMixingGraph.A 0 0 by rfl).trans_le
        (Finset.le_sup' (f := fun e : Fin 2 × Fin 2 ↦ finTwoSymmMixingGraph.A e.1 e.2)
          (Finset.mem_univ ((0, 0) : Fin 2 × Fin 2))))
  have hτA : tauHatA finTwoSymmMixingGraph R_A = 1024 := by
    change 16 * (2 : ℝ) ^ 2 * ((2 : ℝ) - 1) * (R_A.maxLength : ℝ) *
      (Matrix.maxEdgeUtility R_A : ℝ) *
      (Finset.univ.sup' Finset.univ_nonempty
        fun e : Fin 2 × Fin 2 ↦ finTwoSymmMixingGraph.A e.1 e.2) ^ 2 /
      Matrix.leastPosEntry finTwoSymmMixingGraph.A ^ (2 * (2 + 1)) = 1024
    rw [completeDirectedRouting_maxLength le_rfl finTwoSymmMixingGraph_A_pos,
      completeDirectedRouting_maxEdgeUtility le_rfl finTwoSymmMixingGraph_A_pos, hmaxA, hlpeA]
    norm_num
  have hτB : tauHatB finTwoSymmMixingGraph R_B = 2048 := by
    change 4 * (2 : ℝ) ^ 3 * ((2 : ℝ) - 1) * (R_B.maxLength : ℝ) *
      (Matrix.maxEdgeUtility R_B : ℝ) *
      (Finset.univ.sup' Finset.univ_nonempty
        fun e : Fin 2 × Fin 2 ↦ finTwoSymmMixingGraph.B e.1 e.2) ^ 2 /
      Matrix.leastPosEntry finTwoSymmMixingGraph.B ^ (3 * 2 + 2) = 2048
    have hAB : finTwoSymmMixingGraph.B = finTwoSymmMixingGraph.A := rfl
    rw [completeDirectedRouting_maxLength le_rfl finTwoSymmMixingGraph_B_pos,
      completeDirectedRouting_maxEdgeUtility le_rfl finTwoSymmMixingGraph_B_pos, hAB, hmaxA, hlpeA]
    norm_num
  have hpHij : lemmaC2S.pHat i j = q := rfl
  rw [hpHij]
  constructor
  · by_contra hlt; push Not at hlt
    have hmono := thresholdPoly_strictMono (d := 2 * (2 + 1))
      (tauHatA_pos finTwoSymmMixingGraph R_A) ⟨by norm_num [q], by norm_num [q]⟩
      ⟨(thresholdRoot_mem_Ioo _ _).1.le, (thresholdRoot_mem_Ioo _ _).2.le⟩ hlt
    rw [thresholdRoot_eq_zero, thresholdPoly_def, hτA] at hmono
    norm_num [q] at hmono
  · by_contra hlt; push Not at hlt
    have hmono := thresholdPoly_strictMono (d := 3 * 2 + 2)
      (tauHatB_pos finTwoSymmMixingGraph R_B) ⟨by norm_num [q], by norm_num [q]⟩
      ⟨(thresholdRoot_mem_Ioo _ _).1.le, (thresholdRoot_mem_Ioo _ _).2.le⟩ hlt
    rw [thresholdRoot_eq_zero, thresholdPoly_def, hτB] at hmono
    norm_num [q] at hmono

private lemma lemmaC2_rhs_eq_zero :
    let μ := prodMeasure lemmaC2P lemmaC2_p_pos lemmaC2_p_le lemmaC2PHat lemmaC2_pHat_pos
      lemmaC2_pHat_le
    let R_A := completeDirectedRouting finTwoSymmMixingGraph_A_pos
    let R_B := completeDirectedRouting finTwoSymmMixingGraph_B_pos
    psi21 homQuadDiv lemmaC2S R_A R_B 0 *
        ∫ ω, weightedRowNormSq (phiHat lemmaC2S)
          (fun i ↦ lemmaC2S.X 0 ω i - xBar lemmaC2S 0 ω) ∂μ +
      psi22 homQuadDiv lemmaC2S R_A R_B 0 *
        ∫ ω, weightedRowNormSq (piHat lemmaC2S)
          (fun i ↦ (piHat lemmaC2S i)⁻¹ • lemmaC2S.Y 0 ω i - (2 : ℝ) • yBar lemmaC2S 0 ω) ∂μ +
      gamma2 homQuadDiv lemmaC2S R_A R_B 0 *
        ∫ ω, ‖globalGrad homQuadLoss (xBar lemmaC2S 0 ω)‖ ^ 2 ∂μ +
      omega2 homQuadDiv lemmaC2S R_A R_B 0 = 0 := by
  intro μ R_A R_B
  have _ : IsProbabilityMeasure μ := lemmaC2S.prob
  obtain ⟨_, hpi⟩ := finTwoSymmMixingGraph_statVecs lemmaC2S rfl
  have hS_params : ∀ i : Fin 2,
      lemmaC2S.p i = 1 ∧ (lemmaC2S.B i : ℝ) = 1 ∧ (lemmaC2S.D i : ℝ) = 1 := fun i ↦ by
    fin_cases i <;> exact ⟨rfl, Nat.cast_one, Nat.cast_one⟩
  have hmaxEta0 : maxEta lemmaC2S 0 = 0 := by
    change Matrix.maxVecEntry (fun _ : Fin 2 ↦ (0 : ℝ)) = 0
    exact Matrix.maxVecEntry_const 0
  have ham0 : avgMixed0 homQuadDiv lemmaC2S = 0 := by
    rw [avgMixed0_def, avgFin_def, Fin.sum_univ_two, (hS_params 0).1, (hS_params 0).2.1,
      (hS_params 0).2.2, (hS_params 1).1, (hS_params 1).2.1, (hS_params 1).2.2]
    norm_num
  have ham1 : avgMixed1 homQuadDiv lemmaC2S = 0 := by
    rw [avgMixed1_def, avgFin_def, Fin.sum_univ_two, (hS_params 0).1, (hS_params 0).2.1,
      (hS_params 0).2.2, (hS_params 1).1, (hS_params 1).2.1, (hS_params 1).2.2]
    norm_num
  have hX0 : ∀ ω i, lemmaC2S.X 0 ω i = e0Vec := fun _ _ ↦ rfl
  have hxBar0 : ∀ ω, xBar lemmaC2S 0 ω = e0Vec := fun ω ↦ by
    rw [xBar_def]; simp_rw [hX0, ← Finset.sum_smul, phiHat_sum lemmaC2S, one_smul]
  have hxCons0 : ∀ ω,
      weightedRowNormSq (phiHat lemmaC2S) (fun i ↦ lemmaC2S.X 0 ω i - xBar lemmaC2S 0 ω) = 0 :=
    fun ω ↦ by simp [weightedRowNormSq_def, hX0, hxBar0]
  have hg_det : ∀ ω i, lemmaC2S.g 0 ω i = lemmaC2S.X 0 ω i := fun ω i ↦ by
    change homQuadLoss.gradF i (lemmaC2S.X 0 ω i) +
      (radFun 0 ω i * ((![(0 : ℝ), 0]) i * _)) • e0Vec = lemmaC2S.X 0 ω i
    have h0 : (![(0 : ℝ), 0]) i = 0 := by fin_cases i <;> rfl
    rw [homQuadLoss_gradF, h0, zero_mul, mul_zero, zero_smul, add_zero]
  have hv0_ae : ∀ᵐ ω ∂μ, ∀ i : Fin 2, lemmaC2S.v 0 ω i = 1 :=
    ae_all_fin2 fun i ↦ vFun_ae_one lemmaC2P lemmaC2_p_pos lemmaC2_p_le lemmaC2PHat
      lemmaC2_pHat_pos lemmaC2_pHat_le 0 (by fin_cases i <;> rfl)
  have hy0_disp : ∫ ω, weightedRowNormSq (piHat lemmaC2S)
      (fun i ↦ (piHat lemmaC2S i)⁻¹ • lemmaC2S.Y 0 ω i - (2 : ℝ) • yBar lemmaC2S 0 ω) ∂μ =
      0 := by
    have hae : (fun ω ↦ weightedRowNormSq (piHat lemmaC2S)
        (fun i ↦ (piHat lemmaC2S i)⁻¹ • lemmaC2S.Y 0 ω i - (2 : ℝ) • yBar lemmaC2S 0 ω)) =ᵐ[μ]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hv0_ae] with ω hv0
      have hYi : ∀ i, lemmaC2S.Y 0 ω i = e0Vec := fun i ↦ by
        rw [lemmaC2S.Y_zero, hv0 i, one_smul, hg_det, hX0]
      have hyb : yBar lemmaC2S 0 ω = e0Vec := by
        rw [yBar_def, Fin.sum_univ_two, hYi 0, hYi 1, ← two_smul ℝ e0Vec, smul_smul]; norm_num
      rw [weightedRowNormSq_def, Fin.sum_univ_two, hpi]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hYi, hyb]
      norm_num
    rw [integral_congr_ae hae, integral_zero]
  simp_rw [hxCons0, integral_zero]
  rw [hy0_disp, gamma2_def, omega2_def, gamma1_def, omega1_def, hmaxEta0, ham0, ham1]
  ring

private lemma lemmaC2_lhs_pos :
    let μ := prodMeasure lemmaC2P lemmaC2_p_pos lemmaC2_p_le lemmaC2PHat lemmaC2_pHat_pos
      lemmaC2_pHat_le
    0 < ∫ ω, weightedRowNormSq (piHat lemmaC2S)
      (fun i ↦ (piHat lemmaC2S i)⁻¹ • lemmaC2S.Y 1 ω i - (2 : ℝ) • yBar lemmaC2S 1 ω) ∂μ := by
  intro μ
  set q : ℝ := 3999 / 4000
  have _ : IsProbabilityMeasure μ := lemmaC2S.prob
  obtain ⟨_, hpi⟩ := finTwoSymmMixingGraph_statVecs lemmaC2S rfl
  have hX0 : ∀ ω i, lemmaC2S.X 0 ω i = e0Vec := fun _ _ ↦ rfl
  have hg_det : ∀ k ω i, lemmaC2S.g k ω i = lemmaC2S.X k ω i := fun k ω i ↦ by
    change homQuadLoss.gradF i (lemmaC2S.X k ω i) +
      (radFun k ω i * ((![(0 : ℝ), 0]) i * _)) • e0Vec = lemmaC2S.X k ω i
    have h0 : (![(0 : ℝ), 0]) i = 0 := by fin_cases i <;> rfl
    rw [homQuadLoss_gradF, h0, zero_mul, mul_zero, zero_smul, add_zero]
  have hX1 : ∀ ω i, lemmaC2S.X 1 ω i = e0Vec := fun ω i ↦ by
    rw [lemmaC2S.X_step]
    have hη0 : lemmaC2S.η 0 i = 0 := rfl
    have hsto := sporadicRowMatrix_mem_rowStochastic finTwoSymmMixingGraph
      (fun a b ↦ (process_vHat_bdd lemmaC2S (k := 0) (ω := ω) (i := a) (j := b)).1)
      (fun a b ↦ (process_vHat_bdd lemmaC2S (k := 0) (ω := ω) (i := a) (j := b)).2)
    rw [hη0, zero_smul, sub_zero]
    simp_rw [hX0, ← Finset.sum_smul, Matrix.sum_row_of_mem_rowStochastic hsto i, one_smul]
  have hv0_ae : ∀ᵐ ω ∂μ, ∀ i : Fin 2, lemmaC2S.v 0 ω i = 1 :=
    ae_all_fin2 fun i ↦ vFun_ae_one lemmaC2P lemmaC2_p_pos lemmaC2_p_le lemmaC2PHat
      lemmaC2_pHat_pos lemmaC2_pHat_le 0 (by fin_cases i <;> rfl)
  have hv1_ae : ∀ᵐ ω ∂μ, ∀ i : Fin 2, lemmaC2S.v 1 ω i = 1 :=
    ae_all_fin2 fun i ↦ vFun_ae_one lemmaC2P lemmaC2_p_pos lemmaC2_p_le lemmaC2PHat
      lemmaC2_pHat_pos lemmaC2_pHat_le 1 (by fin_cases i <;> rfl)
  have hB00_eq : ∀ ω, sporadicColMatrix finTwoSymmMixingGraph (lemmaC2S.vHat 0 ω) 0 0 =
      1 - (1 / 2 : ℝ) * lemmaC2S.vHat 0 ω 1 0 := fun ω ↦ by
    rw [sporadicColMatrix_apply_self]
    have hf : Finset.univ.filter (· ≠ (0 : Fin 2)) = {1} := by decide
    rw [hf, Finset.sum_singleton]
    have h10 : finTwoSymmMixingGraph.B 1 0 = 1 / 2 := rfl
    rw [h10]
  have hB01_eq : ∀ ω, sporadicColMatrix finTwoSymmMixingGraph (lemmaC2S.vHat 0 ω) 0 1 =
      (1 / 2 : ℝ) * lemmaC2S.vHat 0 ω 0 1 := fun ω ↦ by
    rw [sporadicColMatrix_apply_ne _ _ (by decide : (0 : Fin 2) ≠ 1)]
    have h01 : finTwoSymmMixingGraph.B 0 1 = 1 / 2 := rfl
    rw [h01]
  have hprod_vHat :
      ∫ ω, vHatFun 0 ω (0 : Fin 2) 1 * (1 - vHatFun 0 ω (1 : Fin 2) 0) ∂μ = q * (1 - q) := by
    have hind_vHat := vHatFun_iIndepFun lemmaC2P lemmaC2_p_pos lemmaC2_p_le lemmaC2PHat
      lemmaC2_pHat_pos lemmaC2_pHat_le 0
    have hind : (fun ω : ProdOmega 2 ↦ vHatFun 0 ω (0 : Fin 2) 1) ⟂ᵢ[μ]
        (fun ω : ProdOmega 2 ↦ 1 - vHatFun 0 ω (1 : Fin 2) 0) :=
      (hind_vHat.indepFun (show (((0 : Fin 2), (1 : Fin 2)) : Fin 2 × Fin 2) ≠
        (1, 0) by decide)).comp measurable_id (measurable_const.sub measurable_id)
    have hsm01 : StronglyMeasurable (fun ω : ProdOmega 2 ↦ vHatFun 0 ω (0 : Fin 2) 1) :=
      (vHatFun_stronglyMeasurable_filtG_succ 0 (0 : Fin 2) 1).mono (filtG_le 2 1)
    have hsm10 : StronglyMeasurable (fun ω : ProdOmega 2 ↦ vHatFun 0 ω (1 : Fin 2) 0) :=
      (vHatFun_stronglyMeasurable_filtG_succ 0 (1 : Fin 2) 0).mono (filtG_le 2 1)
    have hint10 : Integrable (fun ω : ProdOmega 2 ↦ vHatFun 0 ω (1 : Fin 2) 0) μ :=
      Integrable.of_mem_Icc 0 1 hsm10.aemeasurable
        (Eventually.of_forall fun ω ↦ vHatFun_bdd 0 ω 1 0)
    have hmean1 : ∫ ω, vHatFun 0 ω (0 : Fin 2) 1 ∂μ = q :=
      integral_vHatFun lemmaC2P lemmaC2_p_pos lemmaC2_p_le lemmaC2PHat lemmaC2_pHat_pos
        lemmaC2_pHat_le 0 0 1
    have hmean2 : ∫ ω, (1 - vHatFun 0 ω (1 : Fin 2) 0) ∂μ = 1 - q := by
      rw [integral_sub (integrable_const 1) hint10, integral_const, probReal_univ, one_smul,
        integral_vHatFun lemmaC2P lemmaC2_p_pos lemmaC2_p_le lemmaC2PHat lemmaC2_pHat_pos
          lemmaC2_pHat_le 0 1 0]
      rfl
    rw [hind.integral_fun_mul_eq_mul_integral hsm01.aestronglyMeasurable
      (stronglyMeasurable_const.sub hsm10).aestronglyMeasurable, hmean1, hmean2]
  have hlb_ae :
      (fun ω ↦ (1 / 2 : ℝ) * (vHatFun 0 ω (0 : Fin 2) 1 * (1 - vHatFun 0 ω (1 : Fin 2) 0))) ≤ᵐ[μ]
      fun ω ↦ weightedRowNormSq (piHat lemmaC2S)
        (fun i ↦ (piHat lemmaC2S i)⁻¹ • lemmaC2S.Y 1 ω i - (2 : ℝ) • yBar lemmaC2S 1 ω) := by
    filter_upwards [hv0_ae, hv1_ae] with ω hv0 hv1
    have hY0 : ∀ j, lemmaC2S.Y 0 ω j = e0Vec := fun j ↦ by
      rw [lemmaC2S.Y_zero, hv0 j, one_smul, hg_det, hX0]
    have hY10 : lemmaC2S.Y 1 ω 0 =
        (1 - (1 / 2 : ℝ) * lemmaC2S.vHat 0 ω 1 0 + (1 / 2 : ℝ) * lemmaC2S.vHat 0 ω 0 1) •
          e0Vec := by
      rw [lemmaC2S.Y_step, Fin.sum_univ_two, hB00_eq, hB01_eq, hY0 0, hY0 1, hv1 0, hv0 0,
        one_smul, one_smul, hg_det, hg_det, hX1, hX0, add_sub_cancel_right, ← add_smul]
    have hyb1 : yBar lemmaC2S 1 ω = e0Vec := by
      rw [yBar_eq_gBarV, gBarV_def, Fin.sum_univ_two, hv1 0, hv1 1, one_smul, one_smul, hg_det,
        hg_det, hX1, hX1, ← two_smul ℝ e0Vec, smul_smul]; norm_num
    rw [weightedRowNormSq_def, Fin.sum_univ_two, hpi]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hY10, hyb1, smul_smul]
    have hdiff : ((1 / 2 : ℝ)⁻¹ * (1 - 1 / 2 * lemmaC2S.vHat 0 ω 1 0 +
          1 / 2 * lemmaC2S.vHat 0 ω 0 1)) • e0Vec - (2 : ℝ) • e0Vec =
        (lemmaC2S.vHat 0 ω 0 1 - lemmaC2S.vHat 0 ω 1 0) • e0Vec := by
      rw [← sub_smul]; congr 1; ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, norm_e0Vec, mul_one, sq_abs]
    have hu_eq : lemmaC2S.vHat 0 ω 0 1 = vHatFun 0 ω (0 : Fin 2) 1 := rfl
    have hv_eq : lemmaC2S.vHat 0 ω 1 0 = vHatFun 0 ω (1 : Fin 2) 0 := rfl
    rw [hu_eq, hv_eq]
    set u := vHatFun 0 ω (0 : Fin 2) 1
    set v := vHatFun 0 ω (1 : Fin 2) 0
    have hu_sq : u ^ 2 = u := by
      rcases vHatFun_zero_or_one 0 ω (0 : Fin 2) 1 with h | h <;> simp [u, h]
    have hv_sq : v ^ 2 = v := by
      rcases vHatFun_zero_or_one 0 ω (1 : Fin 2) 0 with h | h <;> simp [v, h]
    have hu_bdd := vHatFun_bdd 0 ω (0 : Fin 2) 1
    have hv_bdd := vHatFun_bdd 0 ω (1 : Fin 2) 0
    have hsq_ge : u * (1 - v) ≤ (u - v) ^ 2 := by
      have hnonneg : 0 ≤ v * (1 - u) := mul_nonneg hv_bdd.1 (sub_nonneg.mpr hu_bdd.2)
      have hdecomp : (u - v) ^ 2 = u * (1 - v) + v * (1 - u) := by
        calc (u - v) ^ 2 = u ^ 2 - 2 * u * v + v ^ 2 := by ring
          _ = u - 2 * u * v + v := by rw [hu_sq, hv_sq]
          _ = u * (1 - v) + v * (1 - u) := by ring
      linarith
    have hterm1 :
        0 ≤ (1 / 2 : ℝ) * ‖((1 / 2 : ℝ)⁻¹ : ℝ) • lemmaC2S.Y 1 ω 1 - (2 : ℝ) • e0Vec‖ ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  have hint_lb : Integrable
      (fun ω ↦ (1 / 2 : ℝ) * (vHatFun 0 ω (0 : Fin 2) 1 * (1 - vHatFun 0 ω (1 : Fin 2) 0))) μ := by
    have hsm01 : StronglyMeasurable (fun ω : ProdOmega 2 ↦ vHatFun 0 ω (0 : Fin 2) 1) :=
      (vHatFun_stronglyMeasurable_filtG_succ 0 (0 : Fin 2) 1).mono (filtG_le 2 1)
    have hsm10 : StronglyMeasurable (fun ω : ProdOmega 2 ↦ vHatFun 0 ω (1 : Fin 2) 0) :=
      (vHatFun_stronglyMeasurable_filtG_succ 0 (1 : Fin 2) 0).mono (filtG_le 2 1)
    have hm : AEStronglyMeasurable
        (fun ω ↦ vHatFun 0 ω (0 : Fin 2) 1 * (1 - vHatFun 0 ω (1 : Fin 2) 0)) μ :=
      (hsm01.mul (stronglyMeasurable_const.sub hsm10)).aestronglyMeasurable
    refine (Integrable.of_bound hm 1 (Eventually.of_forall fun ω ↦ ?_)).const_mul _
    have h1 := vHatFun_bdd 0 ω (0 : Fin 2) 1
    have h2 := vHatFun_bdd 0 ω (1 : Fin 2) 0
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 (sub_nonneg.mpr h2.2))]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr h2.2) h1.2).trans (by linarith [h2.1])
  have hint_rhs : Integrable (fun ω ↦ weightedRowNormSq (piHat lemmaC2S)
      (fun i ↦ (piHat lemmaC2S i)⁻¹ • lemmaC2S.Y 1 ω i - (2 : ℝ) • yBar lemmaC2S 1 ω)) μ := by
    have hgen : ∀ (S : SpodGTProcess homQuadLoss finTwoSymmMixingGraph μ),
        Integrable (fun ω ↦ weightedRowNormSq (piHat S)
          (fun i ↦ (piHat S i)⁻¹ • S.Y 1 ω i - (2 : ℝ) • yBar S 1 ω)) μ := fun S ↦ by
      simp_rw [weightedRowNormSq_def]
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      have h1 : MemLp (fun ω ↦ (piHat S i)⁻¹ • S.Y 1 ω i) 2 μ :=
        (Y_memLp S 1 i).const_smul (piHat S i)⁻¹
      have h2 : MemLp (fun ω ↦ (2 : ℝ) • yBar S 1 ω) 2 μ :=
        (yBar_memLp S 1).const_smul (2 : ℝ)
      exact ((h1.sub h2).integrable_norm_pow two_ne_zero).const_mul (piHat S i)
    exact hgen lemmaC2S
  have hpos : 0 < (1 / 2 : ℝ) * (q * (1 - q)) := by norm_num [q]
  have hle := integral_mono_ae hint_lb hint_rhs hlb_ae
  rw [integral_const_mul, hprod_vHat] at hle
  exact hpos.trans_le hle

/-- Counterexample to verbatim `Lemma C.2` (`appendix.tex` `Eq. (35)`, omitting the
`c_{B0} m^2 E[‖ȳ^(k)‖²]` term propagated from `Lemma B.4(ii)`): on `finTwoSymmMixingGraph`,
`homQuadLoss`, `p = B = D = 1`, `p̂ = 3999 / 4000 ≥ max(r̂_A, r̂_B)`, `x₀ = fun _ ↦ e₀`, `η = 0`,
at `k = 0`, the literal RHS is identically `0` while the LHS is strictly positive
(`≥ q(1 - q) / 2`). -/
theorem lemmaC2_verbatim_counterexample :
    let μ := prodMeasure lemmaC2P lemmaC2_p_pos lemmaC2_p_le lemmaC2PHat lemmaC2_pHat_pos
      lemmaC2_pHat_le
    let S := lemmaC2S
    let R_A := completeDirectedRouting finTwoSymmMixingGraph_A_pos
    let R_B := completeDirectedRouting finTwoSymmMixingGraph_B_pos
    (∀ i j, rHatA finTwoSymmMixingGraph R_A ≤ S.pHat i j ∧
      rHatB finTwoSymmMixingGraph R_B ≤ S.pHat i j) ∧
      psi21 homQuadDiv S R_A R_B 0 *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X 0 ω i - xBar S 0 ω) ∂μ +
        psi22 homQuadDiv S R_A R_B 0 *
          ∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • S.Y 0 ω i - (2 : ℝ) • yBar S 0 ω) ∂μ +
        gamma2 homQuadDiv S R_A R_B 0 *
          ∫ ω, ‖globalGrad homQuadLoss (xBar S 0 ω)‖ ^ 2 ∂μ +
        omega2 homQuadDiv S R_A R_B 0 <
      ∫ ω, weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • S.Y 1 ω i - (2 : ℝ) • yBar S 1 ω) ∂μ :=
  ⟨lemmaC2_rHat_le, by rw [lemmaC2_rhs_eq_zero]; exact lemmaC2_lhs_pos⟩

end ErratumC2

section ErratumEq36

/-- Concrete lazy symmetric 2-client `MixingGraph` (`A = B = ![![3/4, 1/4], ![1/4, 3/4]]`). -/
@[expose]
def lazySymmMixingGraph : MixingGraph 2 where
  hm := le_rfl
  A := Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]]
  B := Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]]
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

lemma lazySymmMixingGraph_A_pos :
    ∀ i j : Fin 2, i ≠ j → 0 < lazySymmMixingGraph.A i j := by
  have hA : lazySymmMixingGraph.A = Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]] := rfl
  intro i j hij; rw [hA]; fin_cases i <;> fin_cases j <;> simp_all

lemma lazySymmMixingGraph_B_pos :
    ∀ i j : Fin 2, i ≠ j → 0 < lazySymmMixingGraph.B i j := by
  have hB : lazySymmMixingGraph.B = Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]] := rfl
  intro i j hij; rw [hB]; fin_cases i <;> fin_cases j <;> simp_all

private lemma lazySymmMixingGraph_statVecs {n : ℕ} {P : DecentralizedLoss 2 n}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : SpodGTProcess P lazySymmMixingGraph μ) (hq : ∀ i j, S.pHat i j = 1) :
    phiHat S = ![(1 / 2 : ℝ), 1 / 2] ∧ piHat S = ![(1 / 2 : ℝ), 1 / 2] := by
  let v : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
  have hv_pos : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hv_sum : ∑ i, v i = 1 := by norm_num [v, Fin.sum_univ_two]
  have hA : lazySymmMixingGraph.A = Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]] := rfl
  have hB : lazySymmMixingGraph.B = Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]] := rfl
  have huniqA := Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
    (expectedRowMatrix_mem_rowStochastic lazySymmMixingGraph
      (fun a b ↦ (S.pHat_pos a b).le) S.pHat_le_one)
    (expectedRowMatrix_isIrreducible lazySymmMixingGraph S.pHat_pos S.pHat_le_one)
  have huniqB := Matrix.existsUnique_rightStationaryVec_of_isIrreducible_colStochastic
    (expectedColMatrix_mem_colStochastic lazySymmMixingGraph
      (fun a b ↦ (S.pHat_pos a b).le) S.pHat_le_one)
    (expectedColMatrix_isIrreducible lazySymmMixingGraph S.pHat_pos S.pHat_le_one)
  have hvA0 : (v ᵥ* expectedRowMatrix lazySymmMixingGraph S.pHat) 0 = v 0 := by
    rw [Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two, Matrix.col_apply, Matrix.col_apply,
      expectedRowMatrix_apply_self, expectedRowMatrix_apply_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]
    simp only [hq, hA, v, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hf : Finset.univ.filter (· ≠ (0 : Fin 2)) = {1} := by decide
    rw [hf, Finset.sum_singleton]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hvA1 : (v ᵥ* expectedRowMatrix lazySymmMixingGraph S.pHat) 1 = v 1 := by
    rw [Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two, Matrix.col_apply, Matrix.col_apply,
      expectedRowMatrix_apply_ne _ _ (by decide : (0 : Fin 2) ≠ 1), expectedRowMatrix_apply_self]
    simp only [hq, hA, v, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hf : Finset.univ.filter (· ≠ (1 : Fin 2)) = {0} := by decide
    rw [hf, Finset.sum_singleton]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hvB0 : (expectedColMatrix lazySymmMixingGraph S.pHat *ᵥ v) 0 = v 0 := by
    rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two, Matrix.row_apply, Matrix.row_apply,
      expectedColMatrix_apply_self, expectedColMatrix_apply_ne _ _ (by decide : (0 : Fin 2) ≠ 1)]
    simp only [hq, hB, v, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hf : Finset.univ.filter (· ≠ (0 : Fin 2)) = {1} := by decide
    rw [hf, Finset.sum_singleton]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hvB1 : (expectedColMatrix lazySymmMixingGraph S.pHat *ᵥ v) 1 = v 1 := by
    rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two, Matrix.row_apply, Matrix.row_apply,
      expectedColMatrix_apply_ne _ _ (by decide : (1 : Fin 2) ≠ 0), expectedColMatrix_apply_self]
    simp only [hq, hB, v, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hf : Finset.univ.filter (· ≠ (1 : Fin 2)) = {0} := by decide
    rw [hf, Finset.sum_singleton]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hvA : v ᵥ* expectedRowMatrix lazySymmMixingGraph S.pHat = v := by
    ext j; fin_cases j <;> [exact hvA0; exact hvA1]
  have hvB : expectedColMatrix lazySymmMixingGraph S.pHat *ᵥ v = v := by
    ext i; fin_cases i <;> [exact hvB0; exact hvB1]
  exact ⟨huniqA.unique ⟨phiHat_pos S, phiHat_sum S, phiHat_vecMul S⟩ ⟨hv_pos, hv_sum, hvA⟩,
    huniqB.unique ⟨piHat_pos S, piHat_sum S, piHat_mulVec S⟩ ⟨hv_pos, hv_sum, hvB⟩⟩

private lemma lazySymm_sporadic_of_ones {vHat : Fin 2 → Fin 2 → ℝ} (hv : ∀ i j, vHat i j = 1) :
    sporadicRowMatrix lazySymmMixingGraph vHat =
        Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]] ∧
      sporadicColMatrix lazySymmMixingGraph vHat =
        Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]] := by
  have hA : lazySymmMixingGraph.A = Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]] := rfl
  have hB : lazySymmMixingGraph.B = Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]] := rfl
  constructor
  · ext i j; by_cases hij : i = j
    · subst hij; rw [sporadicRowMatrix_apply_self]
      have hf : Finset.univ.filter (· ≠ i) = {1 - i} := by fin_cases i <;> decide
      rw [hf, Finset.sum_singleton, hv, hA]; fin_cases i <;> norm_num
    · rw [sporadicRowMatrix_apply_ne _ _ hij, hv, hA]; fin_cases i <;> fin_cases j <;> simp_all
  · ext i j; by_cases hij : i = j
    · subst hij; rw [sporadicColMatrix_apply_self]
      have hf : Finset.univ.filter (· ≠ i) = {1 - i} := by fin_cases i <;> decide
      rw [hf, Finset.sum_singleton, hv, hB]; fin_cases i <;> norm_num
    · rw [sporadicColMatrix_apply_ne _ _ hij, hv, hB]; fin_cases i <;> fin_cases j <;> simp_all

/-- Template `SpodGTProcess` with `η 0 = ![2, 0]` and `η k = 0` (`k ≥ 1`) used to extract the
exact step-0 scalar upper bound in `eq36_transition_index_counterexample`. -/
@[expose]
def eq36S0 : SpodGTProcess homQuadLoss lazySymmMixingGraph
    (prodMeasure lemmaC2P lemmaC2_p_pos lemmaC2_p_le (fun _ _ ↦ 1)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)) :=
  mkInfinitePiSpodGTProcess homQuadLoss lazySymmMixingGraph ![1, 1] ![1, 1]
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) ![1, 1] ![1, 1]
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    lemmaC2P lemmaC2_p_pos lemmaC2_p_le (fun _ _ ↦ 1)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun k ↦ if k = 0 then ![2, 0] else 0)
    (fun k i ↦ by split_ifs <;> fin_cases i <;> norm_num)
    (fun _ ↦ e0Vec) ![0, 0] e0Vec (fun i ↦ by fin_cases i <;> norm_num)

/-- Counterexample to the shifted transition-product index `Ψ^(k-1:r)` in `appendix.tex` `Eq. (36)`
(line 439; propagated to `Eq. (40)`, line 475): at `k = 1`,
literal `Eq. (36)` writes `ς^(2) ≤ Ψ^(1:0) ς^(0) + ∑_{r=0}^1 Ψ^(0:r) (E[‖∇F(x̄^(r))‖²] γ^(r) +
ω^(r))`, omitting `Ψ^(1)` from the `r = 0` term. On `lazySymmMixingGraph`, `homQuadLoss`,
`p = B = D = p̂ = 1`, `x₀ = fun _ ↦ e₀`, and time-varying learning rates `η 0 = ![2, 0]`,
`η 1 = ![M₁, 0]`, we have `ς^(0) = 0`, `E[‖∇F(x̄^(1))‖²] = 0`, and `ω^(r) = ω'^(r) = 0`, so the
literal `Eq. (36)` RHS at `k = 1` is independent of `M₁`, whereas `ς_0^(2) = ((M₁ - 2) / 4)²`
exceeds both the verbatim and repaired literal RHSs. -/
theorem eq36_transition_index_counterexample :
    let μ := prodMeasure lemmaC2P lemmaC2_p_pos lemmaC2_p_le (fun _ _ ↦ 1)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    let R_A := completeDirectedRouting lazySymmMixingGraph_A_pos
    let R_B := completeDirectedRouting lazySymmMixingGraph_B_pos
    let M₁ : ℝ := 2 + 4 * Real.sqrt
      (max 0 ((psiMat homQuadDiv eq36S0 R_A R_B 0 *ᵥ
          gammaVec homQuadDiv eq36S0 R_A R_B 0) 0) +
        max 0 ((psiMatSharp eq36S0 R_A R_B 0 *ᵥ
          gammaVecSharp homQuadDiv eq36S0 R_A R_B 0) 0) + 1)
    let η : ℕ → Fin 2 → ℝ := fun k ↦ if k = 0 then ![2, 0] else ![M₁, 0]
    let S := mkInfinitePiSpodGTProcess homQuadLoss lazySymmMixingGraph ![1, 1] ![1, 1]
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) ![1, 1] ![1, 1]
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      lemmaC2P lemmaC2_p_pos lemmaC2_p_le (fun _ _ ↦ 1)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      η (fun k i ↦ by
        dsimp only [η]; split_ifs
        · fin_cases i <;> norm_num
        · fin_cases i
          · change 0 ≤ M₁; dsimp only [M₁]; positivity
          · norm_num)
      (fun _ ↦ e0Vec) ![0, 0] e0Vec (fun i ↦ by fin_cases i <;> norm_num)
    (∀ i j, rHatA lazySymmMixingGraph R_A ≤ S.pHat i j ∧
      rHatB lazySymmMixingGraph R_B ≤ S.pHat i j) ∧
      rhoTildeA S R_A < 1 ∧ rhoTildeB S R_B < 1 ∧
      (matProdLeft (psiMat homQuadDiv S R_A R_B) 0 2 *ᵥ consensusErrVec S 0 +
        ∑ r ∈ Finset.range 2, matProdLeft (psiMat homQuadDiv S R_A R_B) r 1 *ᵥ
          ((∫ ω, ‖globalGrad homQuadLoss (xBar S r ω)‖ ^ 2 ∂μ) •
            gammaVec homQuadDiv S R_A R_B r + omegaVec homQuadDiv S R_A R_B r)) 0 <
        consensusErrVec S 2 0 ∧
      (matProdLeft (psiMatSharp S R_A R_B) 0 2 *ᵥ consensusErrVec S 0 +
        ∑ r ∈ Finset.range 2, matProdLeft (psiMatSharp S R_A R_B) r 1 *ᵥ
          ((∫ ω, ‖globalGrad homQuadLoss (xBar S r ω)‖ ^ 2 ∂μ) •
            gammaVecSharp homQuadDiv S R_A R_B r + omegaVecSharp homQuadDiv S R_A R_B r)) 0 <
        consensusErrVec S 2 0 := by
  intro μ R_A R_B M₁ η S
  have _ : IsProbabilityMeasure μ := S.prob
  obtain ⟨hphi, hpi⟩ := lazySymmMixingGraph_statVecs S (fun _ _ ↦ rfl)
  obtain ⟨hphi0, hpi0⟩ := lazySymmMixingGraph_statVecs eq36S0 (fun _ _ ↦ rfl)
  have hphi_eq : phiHat S = phiHat eq36S0 := hphi.trans hphi0.symm
  have hpi_eq : piHat S = piHat eq36S0 := hpi.trans hpi0.symm
  have hrHat : ∀ i j, rHatA lazySymmMixingGraph R_A ≤ S.pHat i j ∧
      rHatB lazySymmMixingGraph R_B ≤ S.pHat i j := fun _ _ ↦
    ⟨(rHatA_mem_Ioo lazySymmMixingGraph R_A).2.le,
      (rHatB_mem_Ioo lazySymmMixingGraph R_B).2.le⟩
  have hrtA : rhoTildeA S R_A < 1 :=
    rhoTildeA_lt_one_of_rHatA_le S R_A fun a b ↦ (hrHat a b).1
  have hrtB : rhoTildeB S R_B < 1 :=
    rhoTildeB_lt_one_of_rHatB_le S R_B fun a b ↦ (hrHat a b).2
  have hr0B_zero : rho0B S = 0 := by
    have hsup : (Finset.univ.sup' Finset.univ_nonempty fun e : Fin 2 × Fin 2 ↦
        lazySymmMixingGraph.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) = 0 := by
      have hp1 : ∀ a b, S.pHat a b = 1 := fun _ _ ↦ rfl
      simp_rw [hp1, sub_self, mul_zero]; exact Finset.sup'_const _ _
    change 2 * ((2 : ℝ) - 1) * (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
        (Finset.univ.sup' Finset.univ_nonempty fun e : Fin 2 × Fin 2 ↦
          lazySymmMixingGraph.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) = 0
    rw [hsup, mul_zero]
  have hcB0_zero : cB0 S R_B = 0 := by
    rw [cB0_def, hr0B_zero]; split_ifs <;> ring
  have hS_params : ∀ i : Fin 2,
      S.p i = 1 ∧ (S.B i : ℝ) = 1 ∧ (S.D i : ℝ) = 1 := fun i ↦ by
    fin_cases i <;> exact ⟨rfl, Nat.cast_one, Nat.cast_one⟩
  have hs0 : avgSigma0Sq S = 0 := by
    rw [avgSigma0Sq_def, avgFin_def, Fin.sum_univ_two, (hS_params 0).2.1, (hS_params 0).2.2,
      (hS_params 1).2.1, (hS_params 1).2.2]; norm_num
  have hd0 : avgDelta0Sq homQuadDiv S = 0 := by
    rw [avgDelta0Sq_def, avgFin_def, Fin.sum_univ_two, (hS_params 0).1, (hS_params 1).1]; norm_num
  have ham0 : avgMixed0 homQuadDiv S = 0 := by
    rw [avgMixed0_def, avgFin_def, Fin.sum_univ_two, (hS_params 0).1, (hS_params 0).2.1,
      (hS_params 0).2.2, (hS_params 1).1, (hS_params 1).2.1, (hS_params 1).2.2]; norm_num
  have homega_zero : ∀ r, omegaVec homQuadDiv S R_A R_B r = 0 ∧
      omegaVecSharp homQuadDiv S R_A R_B r = 0 := fun r ↦ by
    have ho1 : omega1 homQuadDiv S R_A r = 0 := by
      rw [omega1_def, hs0, hd0]; ring
    have ho2 : omega2 homQuadDiv S R_A R_B r = 0 := by
      rw [omega2_def, ham0, ho1, hs0, hd0]; ring
    have ho2s : omega2Sharp homQuadDiv S R_A R_B r = 0 := by
      rw [omega2Sharp_def, ham0, ho1, hcB0_zero, hs0, hd0]; ring
    constructor
    · ext j; fin_cases j
      · exact (omegaVec_zero homQuadDiv S R_A R_B r).trans ho1
      · exact (omegaVec_one homQuadDiv S R_A R_B r).trans ho2
    · ext j; fin_cases j
      · exact (omegaVecSharp_zero homQuadDiv S R_A R_B r).trans ho1
      · exact (omegaVecSharp_one homQuadDiv S R_A R_B r).trans ho2s
  have hg_det : ∀ k ω i, S.g k ω i = S.X k ω i := fun k ω i ↦ by
    change homQuadLoss.gradF i (S.X k ω i) +
      (radFun k ω i * ((![(0 : ℝ), 0]) i * _)) • e0Vec = S.X k ω i
    have h0 : (![(0 : ℝ), 0]) i = 0 := by fin_cases i <;> rfl
    rw [homQuadLoss_gradF, h0, zero_mul, mul_zero, zero_smul, add_zero]
  have hX0 : ∀ ω i, S.X 0 ω i = e0Vec := fun _ _ ↦ rfl
  have hxBar0 : ∀ ω, xBar S 0 ω = e0Vec := fun ω ↦ by
    rw [xBar_def]; simp_rw [hX0, ← Finset.sum_smul, phiHat_sum S, one_smul]
  have hv0_ae : ∀ᵐ ω ∂μ, ∀ i : Fin 2, S.v 0 ω i = 1 :=
    ae_all_fin2 fun i ↦ vFun_ae_one lemmaC2P lemmaC2_p_pos lemmaC2_p_le (fun _ _ ↦ 1)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) 0 (by fin_cases i <;> rfl)
  have hv1_ae : ∀ᵐ ω ∂μ, ∀ i : Fin 2, S.v 1 ω i = 1 :=
    ae_all_fin2 fun i ↦ vFun_ae_one lemmaC2P lemmaC2_p_pos lemmaC2_p_le (fun _ _ ↦ 1)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) 1 (by fin_cases i <;> rfl)
  have hvHat0_ae : ∀ᵐ ω ∂μ, ∀ i j : Fin 2, S.vHat 0 ω i j = 1 :=
    ae_all_fin2_fin2 fun i j ↦ vHatFun_ae_one lemmaC2P lemmaC2_p_pos lemmaC2_p_le (fun _ _ ↦ 1)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) 0 rfl
  have hvHat1_ae : ∀ᵐ ω ∂μ, ∀ i j : Fin 2, S.vHat 1 ω i j = 1 :=
    ae_all_fin2_fin2 fun i j ↦ vHatFun_ae_one lemmaC2P lemmaC2_p_pos lemmaC2_p_le (fun _ _ ↦ 1)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) 1 rfl
  have hce0 : consensusErrVec S 0 = 0 := by
    ext j; fin_cases j
    · rw [Fin.zero_eta, consensusErrVec_zero_zero_eq]
      have hw : weightedAvg (phiHat S) S.x₀ = e0Vec := by
        rw [weightedAvg_def]; simp_rw [show S.x₀ = fun _ ↦ e0Vec from rfl, ← Finset.sum_smul,
          phiHat_sum S, one_smul]
      rw [hw]; simp [weightedRowNormSq_def, show S.x₀ = fun _ ↦ e0Vec from rfl]
    · rw [Fin.mk_one, consensusErrVec_one]
      have hae : (fun ω ↦ weightedRowNormSq (piHat S)
          (fun i ↦ (piHat S i)⁻¹ • S.Y 0 ω i - ((2 : ℕ) : ℝ) • yBar S 0 ω)) =ᵐ[μ]
            fun _ ↦ (0 : ℝ) := by
        filter_upwards [hv0_ae] with ω hv0
        have hYi : ∀ i, S.Y 0 ω i = e0Vec := fun i ↦ by
          rw [S.Y_zero, hv0 i, one_smul, hg_det, hX0]
        have hyb : yBar S 0 ω = e0Vec := by
          rw [yBar_def, Fin.sum_univ_two, hYi 0, hYi 1, ← two_smul ℝ e0Vec, smul_smul]; norm_num
        rw [weightedRowNormSq_def, Fin.sum_univ_two, hpi]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hYi, hyb, Nat.cast_ofNat]; norm_num
      exact (integral_congr_ae hae).trans (by simp)
  have hgg0 : ∫ ω, ‖globalGrad homQuadLoss (xBar S 0 ω)‖ ^ 2 ∂μ = 1 := by
    simp_rw [hxBar0, homQuadLoss_globalGrad, norm_sq_e0Vec]
    rw [integral_const, probReal_univ, one_smul]
  have hXY1_ae : ∀ᵐ ω ∂μ, S.X 1 ω 0 = -e0Vec ∧ S.X 1 ω 1 = e0Vec ∧
      S.Y 1 ω 0 = -e0Vec ∧ S.Y 1 ω 1 = e0Vec := by
    filter_upwards [hv0_ae, hv1_ae, hvHat0_ae] with ω hv0 hv1 hvHat0
    obtain ⟨hA0, hB0⟩ := lazySymm_sporadic_of_ones hvHat0
    have hY0 : ∀ j, S.Y 0 ω j = e0Vec := fun j ↦ by
      rw [S.Y_zero, hv0 j, one_smul, hg_det, hX0]
    have hX10 : S.X 1 ω 0 = -e0Vec := by
      rw [S.X_step, hA0, hB0, Fin.sum_univ_two, Fin.sum_univ_two, hX0, hX0, hY0, hY0]
      have hη00 : S.η 0 0 = 2 := rfl
      rw [hη00]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      module
    have hX11 : S.X 1 ω 1 = e0Vec := by
      rw [S.X_step, hA0, hB0, Fin.sum_univ_two, Fin.sum_univ_two, hX0, hX0, hY0, hY0]
      have hη01 : S.η 0 1 = 0 := rfl
      rw [hη01]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      module
    have hY10 : S.Y 1 ω 0 = -e0Vec := by
      rw [S.Y_step, hB0, Fin.sum_univ_two, hY0, hY0, hv1 0, hv0 0, one_smul, one_smul,
        hg_det, hg_det, hX10, hX0]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; module
    have hY11 : S.Y 1 ω 1 = e0Vec := by
      rw [S.Y_step, hB0, Fin.sum_univ_two, hY0, hY0, hv1 1, hv0 1, one_smul, one_smul,
        hg_det, hg_det, hX11, hX0]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; module
    exact ⟨hX10, hX11, hY10, hY11⟩
  have hgg1 : ∫ ω, ‖globalGrad homQuadLoss (xBar S 1 ω)‖ ^ 2 ∂μ = 0 := by
    have hae : (fun ω ↦ ‖globalGrad homQuadLoss (xBar S 1 ω)‖ ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hXY1_ae] with ω ⟨hX10, hX11, _, _⟩
      have hxb1 : xBar S 1 ω = 0 := by
        rw [xBar_def, Fin.sum_univ_two, hphi, hX10, hX11]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; module
      rw [hxb1, homQuadLoss_globalGrad]; simp
    rw [integral_congr_ae hae, integral_zero]
  have hce20 : consensusErrVec S 2 0 = ((M₁ - 2) / 4) ^ 2 := by
    rw [consensusErrVec_zero]
    have hae : (fun ω ↦ weightedRowNormSq (phiHat S) (fun i ↦ S.X 2 ω i - xBar S 2 ω)) =ᵐ[μ]
        fun _ ↦ ((M₁ - 2) / 4) ^ 2 := by
      filter_upwards [hXY1_ae, hvHat1_ae] with ω ⟨hX10, hX11, hY10, hY11⟩ hvHat1
      obtain ⟨hA1, hB1⟩ := lazySymm_sporadic_of_ones hvHat1
      have hX20 : S.X 2 ω 0 = ((M₁ - 1) / 2) • e0Vec := by
        rw [S.X_step, hA1, hB1, Fin.sum_univ_two, Fin.sum_univ_two, hX10, hX11, hY10, hY11]
        have hη10 : S.η 1 0 = M₁ := rfl
        rw [hη10]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        module
      have hX21 : S.X 2 ω 1 = (1 / 2 : ℝ) • e0Vec := by
        rw [S.X_step, hA1, hB1, Fin.sum_univ_two, Fin.sum_univ_two, hX10, hX11, hY10, hY11]
        have hη11 : S.η 1 1 = 0 := rfl
        rw [hη11]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        module
      have hxb2 : xBar S 2 ω = (M₁ / 4) • e0Vec := by
        rw [xBar_def, Fin.sum_univ_two, hphi, hX20, hX21]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; module
      rw [weightedRowNormSq_def, Fin.sum_univ_two, hphi, hX20, hX21, hxb2]
      have hd0_vec : ((M₁ - 1) / 2) • e0Vec - (M₁ / 4) • e0Vec = ((M₁ - 2) / 4) • e0Vec := by
        module
      have hd1_vec : (1 / 2 : ℝ) • e0Vec - (M₁ / 4) • e0Vec = (-((M₁ - 2) / 4)) • e0Vec := by
        module
      rw [hd0_vec, hd1_vec, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
        norm_e0Vec, mul_one, sq_abs]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hstep0_eq :
      psiMat homQuadDiv S R_A R_B 0 = psiMat homQuadDiv eq36S0 R_A R_B 0 ∧
      psiMatSharp S R_A R_B 0 = psiMatSharp eq36S0 R_A R_B 0 ∧
      gammaVec homQuadDiv S R_A R_B 0 = gammaVec homQuadDiv eq36S0 R_A R_B 0 ∧
      gammaVecSharp homQuadDiv S R_A R_B 0 = gammaVecSharp homQuadDiv eq36S0 R_A R_B 0 := by
    have hpH : S.pHat = eq36S0.pHat := rfl
    have hη0 : S.η 0 = eq36S0.η 0 := rfl
    have hme : maxEta S 0 = maxEta eq36S0 0 := congrArg Matrix.maxVecEntry hη0
    have hrA : rhoHatA S R_A = rhoHatA eq36S0 R_A := by
      change 1 - Matrix.minVecEntry (phiHat S) *
          (Matrix.leastPosEntry (expectedRowMatrix lazySymmMixingGraph S.pHat)) ^ 2 /
          ((Matrix.maxVecEntry (phiHat S)) ^ 2 * R_A.maxLength * Matrix.maxEdgeUtility R_A) = _
      rw [hphi_eq, hpH]; rfl
    have hrB : rhoHatB S R_B = rhoHatB eq36S0 R_B := by
      change 1 - (Matrix.minVecEntry (piHat S)) ^ 2 *
          (Matrix.leastPosEntry (expectedColMatrix lazySymmMixingGraph S.pHat)) ^ 2 /
          ((Matrix.maxVecEntry (piHat S)) ^ 3 * R_B.maxLength * Matrix.maxEdgeUtility R_B) = _
      rw [hpi_eq, hpH]; rfl
    have hr0A : rho0A S = rho0A eq36S0 := by
      change 4 * ((2 : ℝ) - 1) * (Matrix.maxVecEntry (phiHat S) / Matrix.minVecEntry (phiHat S)) *
          (Finset.univ.sup' Finset.univ_nonempty fun e : Fin 2 × Fin 2 ↦
            lazySymmMixingGraph.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) = _
      rw [hphi_eq, hpH]; rfl
    have hr0B : rho0B S = rho0B eq36S0 := by
      change 2 * ((2 : ℝ) - 1) * (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
          (Finset.univ.sup' Finset.univ_nonempty fun e : Fin 2 × Fin 2 ↦
            lazySymmMixingGraph.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) = _
      rw [hpi_eq, hpH]; rfl
    have hrTA : rhoTildeA S R_A = rhoTildeA eq36S0 R_A := by
      rw [rhoTildeA_def, rhoTildeA_def, hrA, hr0A]
    have hrTB : rhoTildeB S R_B = rhoTildeB eq36S0 R_B := by
      rw [rhoTildeB_def, rhoTildeB_def, hrB, hr0B]
    have hk1 : kappa1 S = kappa1 eq36S0 := by
      change Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (S.p i / phiHat S i) * _) = _
      rw [hphi_eq]; rfl
    have hk2 : kappa2 homQuadDiv S = kappa2 homQuadDiv eq36S0 := rfl
    have hclv : colLinkVar S = colLinkVar eq36S0 := rfl
    have hk3 : kappa3 S = kappa3 eq36S0 := by
      change Matrix.maxVecEntry (phiHat S) *
        (Matrix.maxVecEntry (piHat S) ^ 2 / Matrix.minVecEntry (piHat S) +
          2 * ((2 : ℕ) : ℝ) * Matrix.maxVecEntry fun j ↦ piHat S j * colLinkVar S j) = _
      rw [hphi_eq, hpi_eq, hclv]; rfl
    have hk4 : kappa4 S = kappa4 eq36S0 := by
      change Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (S.p i / phiHat S i) * _) = _
      rw [hphi_eq]; rfl
    have hk4s : kappa4Sharp S = kappa4Sharp eq36S0 := by
      rw [kappa4Sharp_def, kappa4Sharp_def, hk4]
    have hk5 : kappa5 homQuadDiv S = kappa5 homQuadDiv eq36S0 := rfl
    have hk5s : kappa5Sharp S = kappa5Sharp eq36S0 := rfl
    have ham1 : avgMixed1 homQuadDiv S = avgMixed1 homQuadDiv eq36S0 := rfl
    have hk6 : kappa6 S R_A = kappa6 eq36S0 R_A := by
      rw [kappa6_def, kappa6_def, hrA, hrTA]
    have hk7 : kappa7 S R_B = kappa7 eq36S0 R_B := by
      rw [kappa7_def, kappa7_def, hrTB]
    have hk7s : kappa7Sharp S R_B = kappa7Sharp eq36S0 R_B := by
      change 2 * ((Matrix.minVecEntry (piHat S))⁻¹ + (2 : ℝ)) * (1 + rhoTildeB S R_B) /
        (1 - rhoTildeB S R_B) = _
      rw [hpi_eq, hrTB]; rfl
    have hcB : cB0 S R_B = cB0 eq36S0 R_B := by
      rw [cB0_def, cB0_def, hr0B, hrTB]
    have hp11 : psi11 S R_A 0 = psi11 eq36S0 R_A 0 := by
      rw [psi11_def, psi11_def, hrTA, hk1, hk6, hk3, hme]
    have hp12 : psi12 S R_A 0 = psi12 eq36S0 R_A 0 := by
      rw [psi12_def, psi12_def, hk6, hk3, hme]
    have hg1 : gamma1 homQuadDiv S R_A 0 = gamma1 homQuadDiv eq36S0 R_A 0 := by
      rw [gamma1_def, gamma1_def, hk2, hk6, hk3, hme]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext a b; fin_cases a <;> fin_cases b
      · exact hp11
      · exact hp12
      · change psi21 homQuadDiv S R_A R_B 0 = psi21 homQuadDiv eq36S0 R_A R_B 0
        rw [psi21_def, psi21_def, hk7, hk4, hk5, hk3, hk1, hr0A, hp11, hme]
      · change psi22 homQuadDiv S R_A R_B 0 = psi22 homQuadDiv eq36S0 R_A R_B 0
        rw [psi22_def, psi22_def, hrTB, hk7, hk4, hk5, hk3, hp12, hme]
    · ext a b; fin_cases a <;> fin_cases b
      · exact hp11
      · exact hp12
      · change psi21Sharp S R_A R_B 0 = psi21Sharp eq36S0 R_A R_B 0
        rw [psi21Sharp_def, psi21Sharp_def, hk7s, hk4s, hk5s, hk3, hk1, hr0A, hp11, hcB, hme]
      · change psi22Sharp S R_A R_B 0 = psi22Sharp eq36S0 R_A R_B 0
        rw [psi22Sharp_def, psi22Sharp_def, hrTB, hk7s, hk4s, hk5s, hk3, hp12, hme]
    · ext a; fin_cases a
      · exact hg1
      · change gamma2 homQuadDiv S R_A R_B 0 = gamma2 homQuadDiv eq36S0 R_A R_B 0
        rw [gamma2_def, gamma2_def, hk7, ham1, hk4, hg1, hk5, hk3, hk2, hme]
    · ext a; fin_cases a
      · exact hg1
      · change gamma2Sharp homQuadDiv S R_A R_B 0 = gamma2Sharp homQuadDiv eq36S0 R_A R_B 0
        rw [gamma2Sharp_def, gamma2Sharp_def, hk7s, ham1, hk4s, hg1, hk5s, hk3, hk2, hcB, hme]
  have hce20_val : consensusErrVec S 2 0 =
      max 0 ((psiMat homQuadDiv eq36S0 R_A R_B 0 *ᵥ
          gammaVec homQuadDiv eq36S0 R_A R_B 0) 0) +
        max 0 ((psiMatSharp eq36S0 R_A R_B 0 *ᵥ
          gammaVecSharp homQuadDiv eq36S0 R_A R_B 0) 0) + 1 := by
    rw [hce20]
    have hsub : (M₁ - 2) / 4 = Real.sqrt
        (max 0 ((psiMat homQuadDiv eq36S0 R_A R_B 0 *ᵥ
            gammaVec homQuadDiv eq36S0 R_A R_B 0) 0) +
          max 0 ((psiMatSharp eq36S0 R_A R_B 0 *ᵥ
            gammaVecSharp homQuadDiv eq36S0 R_A R_B 0) 0) + 1) := by
      dsimp only [M₁]; ring
    rw [hsub, Real.sq_sqrt (by positivity)]
  have hrhs_v :
      (matProdLeft (psiMat homQuadDiv S R_A R_B) 0 2 *ᵥ consensusErrVec S 0 +
        ∑ r ∈ Finset.range 2, matProdLeft (psiMat homQuadDiv S R_A R_B) r 1 *ᵥ
          ((∫ ω, ‖globalGrad homQuadLoss (xBar S r ω)‖ ^ 2 ∂μ) •
            gammaVec homQuadDiv S R_A R_B r + omegaVec homQuadDiv S R_A R_B r)) 0 =
        (psiMat homQuadDiv eq36S0 R_A R_B 0 *ᵥ
          gammaVec homQuadDiv eq36S0 R_A R_B 0) 0 := by
    rw [hce0, Matrix.mulVec_zero, zero_add]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    rw [(homega_zero 0).1, (homega_zero 1).1, add_zero, add_zero, hgg0, hgg1, one_smul, zero_smul,
      Matrix.mulVec_zero, add_zero, matProdLeft_succ _ le_rfl, matProdLeft_self, mul_one,
      hstep0_eq.1, hstep0_eq.2.2.1]
  have hrhs_s :
      (matProdLeft (psiMatSharp S R_A R_B) 0 2 *ᵥ consensusErrVec S 0 +
        ∑ r ∈ Finset.range 2, matProdLeft (psiMatSharp S R_A R_B) r 1 *ᵥ
          ((∫ ω, ‖globalGrad homQuadLoss (xBar S r ω)‖ ^ 2 ∂μ) •
            gammaVecSharp homQuadDiv S R_A R_B r + omegaVecSharp homQuadDiv S R_A R_B r)) 0 =
        (psiMatSharp eq36S0 R_A R_B 0 *ᵥ
          gammaVecSharp homQuadDiv eq36S0 R_A R_B 0) 0 := by
    rw [hce0, Matrix.mulVec_zero, zero_add]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    rw [(homega_zero 0).2, (homega_zero 1).2, add_zero, add_zero, hgg0, hgg1, one_smul, zero_smul,
      Matrix.mulVec_zero, add_zero, matProdLeft_succ _ le_rfl, matProdLeft_self, mul_one,
      hstep0_eq.2.1, hstep0_eq.2.2.2]
  refine ⟨hrHat, hrtA, hrtB, ?_, ?_⟩
  · rw [hrhs_v, hce20_val]
    linarith [le_max_right (0 : ℝ) ((psiMat homQuadDiv eq36S0 R_A R_B 0 *ᵥ
        gammaVec homQuadDiv eq36S0 R_A R_B 0) 0),
      le_max_left (0 : ℝ) ((psiMatSharp eq36S0 R_A R_B 0 *ᵥ
        gammaVecSharp homQuadDiv eq36S0 R_A R_B 0) 0)]
  · rw [hrhs_s, hce20_val]
    linarith [le_max_left (0 : ℝ) ((psiMat homQuadDiv eq36S0 R_A R_B 0 *ᵥ
        gammaVec homQuadDiv eq36S0 R_A R_B 0) 0),
      le_max_right (0 : ℝ) ((psiMatSharp eq36S0 R_A R_B 0 *ᵥ
        gammaVecSharp homQuadDiv eq36S0 R_A R_B 0) 0)]

end ErratumEq36

end

end Papers.arxiv_2602_00791

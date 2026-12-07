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
public import Papers.arxiv_2602_00791.LossDescentConstraints

/-!
# Counterexample to the Verbatim Model-Consensus Rate in `Corollary 4.11` (`arXiv:2602.00791v1`)

Compiling Lean 4 counterexample on genuine `SpodGTProcess`, `DecentralizedLoss`, `GradDiversity`,
and `MixingGraph` instances (satisfying every standing assumption `Assumptions 4.1–4.5` and all
schedule hypotheses of `Corollary 4.11`) showing that under sporadic communication (`ρ̂_{0,A} > 0`)
and heterogeneous client initializations (`ς_0^(0) > 0`, `x̄_{φ̂}^(0) = x^*`), the Cesàro average
expected gradient norm under `η_i^(0) = c / √(K + 1)` obeys an `Ω(ρ̂_{0,A} ς_0^(0) / √(K + 1))`
lower bound rather than `O(ς_0^(0) / (K + 1))`.

## Main declarations

* `cor411S`: horizon- and initialization-indexed `SpodGTProcess` family on `homQuadLoss` and
  `finTwoSymmMixingGraph` with `η_K = cor411C0 / √(K + 1)` and `x₀(R) = ![R • e₀, -R • e₀]`.
* `corollary411_modelConsensus_rate_counterexample`: proves both the quantitative lower bound
  `(ρ̂_{0,A} / 32) ς_0^(0) / √(K + 1) ≤ (1 / (K + 1)) ∑_{r=0}^K E[‖∇F(x̄^(r))‖²]` for all `K ≥ 63`
  and the impossibility of initialization-independent constants satisfying `Eq. (19)` without the
  `O(ρ̂_{0,A} ς_0^(0) / √(K + 1))` term.

## Source correspondence

Counterexample to `example_paper.tex` (`Corollary 4.11`,
`Eq. (19)`, lines 595–601), propagating the omitted `(L̄ / 2) E[‖x̄^(k+1) - x̄^(k)‖²]` smoothness
term of `Lemma C.3` (`README.md#formalization-notes` Item #5).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section ErratumCor411

/-- Link communication probability `1 - 10⁻⁸` used in
`corollary411_modelConsensus_rate_counterexample`. -/
def cor411Q : ℝ := 1 - 1 / (10 : ℝ) ^ 8

/-- Link communication probability matrix `fun _ _ ↦ cor411Q`. -/
def cor411PHat : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ cor411Q

lemma cor411_pHat_pos (i j : Fin 2) : 0 < cor411PHat i j := by norm_num [cor411PHat, cor411Q]
lemma cor411_pHat_le (i j : Fin 2) : cor411PHat i j ≤ 1 := by norm_num [cor411PHat, cor411Q]

/-- Reference `SpodGTProcess` on `homQuadLoss` and `finTwoSymmMixingGraph` used to read off the
`η`/`x₀`-independent step-size ceiling `lrBoundLossSharp`. -/
def cor411S0 : SpodGTProcess homQuadLoss finTwoSymmMixingGraph
    (prodMeasure lemmaC2P lemmaC2_p_pos lemmaC2_p_le cor411PHat cor411_pHat_pos
      cor411_pHat_le) :=
  mkInfinitePiSpodGTProcess homQuadLoss finTwoSymmMixingGraph ![1, 1] ![1, 1]
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) ![1, 1] ![1, 1]
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    lemmaC2P lemmaC2_p_pos lemmaC2_p_le cor411PHat cor411_pHat_pos cor411_pHat_le
    (fun _ _ ↦ 0) (fun _ _ ↦ le_rfl) (fun _ ↦ 0) ![0, 0] e0Vec
    (fun i ↦ by fin_cases i <;> norm_num)

private lemma cor411_rates {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : SpodGTProcess homQuadLoss finTwoSymmMixingGraph μ)
    (hpH : S.pHat = cor411PHat) (hp : S.p = lemmaC2P)
    (hB : S.B = ![1, 1]) (hD : S.D = ![1, 1]) :
    let R_A := completeDirectedRouting finTwoSymmMixingGraph_A_pos
    let R_B := completeDirectedRouting finTwoSymmMixingGraph_B_pos
    phiHat S = ![(1 / 2 : ℝ), 1 / 2] ∧
      piHat S = ![(1 / 2 : ℝ), 1 / 2] ∧
      rho0A S = cor411Q * (1 - cor411Q) ∧
      rhoTildeA S R_A < 1 ∧
      rhoTildeB S R_B < 1 ∧
      (∀ i j, rHatSharpB homQuadDiv S (lossGamma1 S R_B 2) 2 ≤ S.pHat i j) := by
  intro R_A R_B
  have hq_ij : ∀ i j, S.pHat i j = cor411Q := fun i j ↦ by rw [hpH]; rfl
  obtain ⟨hphi, hpi⟩ := finTwoSymmMixingGraph_statVecs S (by rw [hq_ij 0 1, hq_ij 1 0])
  have hhalf_eq : (![(1 / 2 : ℝ), 1 / 2]) = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
    ext i; fin_cases i <;> rfl
  have hmin : Matrix.minVecEntry (![(1 / 2 : ℝ), 1 / 2]) = 1 / 2 := by
    rw [hhalf_eq, Matrix.minVecEntry_const]
  have hmax : Matrix.maxVecEntry (![(1 / 2 : ℝ), 1 / 2]) = 1 / 2 := by
    rw [hhalf_eq, Matrix.maxVecEntry_const]
  have hD_A := completeDirectedRouting_maxLength le_rfl finTwoSymmMixingGraph_A_pos
  have hK_A := completeDirectedRouting_maxEdgeUtility le_rfl finTwoSymmMixingGraph_A_pos
  have hD_B := completeDirectedRouting_maxLength le_rfl finTwoSymmMixingGraph_B_pos
  have hK_B := completeDirectedRouting_maxEdgeUtility le_rfl finTwoSymmMixingGraph_B_pos
  have hrow_eq : expectedRowMatrix finTwoSymmMixingGraph S.pHat =
      Matrix.of ![![1 - cor411Q / 2, cor411Q / 2], ![cor411Q / 2, 1 - cor411Q / 2]] := by
    have hA : finTwoSymmMixingGraph.A = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := rfl
    ext i j; by_cases hij : i = j
    · subst hij; rw [expectedRowMatrix_apply_self]
      have hf : Finset.univ.filter (· ≠ i) = {1 - i} := by fin_cases i <;> decide
      rw [hf, Finset.sum_singleton, hq_ij, hA]; fin_cases i <;> norm_num <;> ring
    · rw [expectedRowMatrix_apply_ne _ _ hij, hq_ij, hA]
      fin_cases i <;> fin_cases j <;> simp_all <;> ring
  have hcol_eq : expectedColMatrix finTwoSymmMixingGraph S.pHat =
      Matrix.of ![![1 - cor411Q / 2, cor411Q / 2], ![cor411Q / 2, 1 - cor411Q / 2]] := by
    have hBm : finTwoSymmMixingGraph.B = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := rfl
    ext i j; by_cases hij : i = j
    · subst hij; rw [expectedColMatrix_apply_self]
      have hf : Finset.univ.filter (· ≠ i) = {1 - i} := by fin_cases i <;> decide
      rw [hf, Finset.sum_singleton, hq_ij, hBm]; fin_cases i <;> norm_num <;> ring
    · rw [expectedColMatrix_apply_ne _ _ hij, hq_ij, hBm]
      fin_cases i <;> fin_cases j <;> simp_all <;> ring
  have hlpe : Matrix.leastPosEntry
      (Matrix.of ![![1 - cor411Q / 2, cor411Q / 2], ![cor411Q / 2, 1 - cor411Q / 2]]) =
      cor411Q / 2 := by
    refine le_antisymm (Matrix.leastPosEntry_le (i := 0) (j := 1) (by norm_num [cor411Q]))
      (Matrix.le_leastPosEntry_of_pos ⟨0, 1, by norm_num [cor411Q]⟩ fun i j _ ↦ by
        fin_cases i <;> fin_cases j <;> norm_num [cor411Q])
  have hrA : rhoHatA S R_A = 1 - cor411Q ^ 2 / 2 := by
    change 1 - Matrix.minVecEntry (phiHat S) *
        (Matrix.leastPosEntry (expectedRowMatrix finTwoSymmMixingGraph S.pHat)) ^ 2 /
        ((Matrix.maxVecEntry (phiHat S)) ^ 2 * R_A.maxLength * Matrix.maxEdgeUtility R_A) = _
    rw [hphi, hmin, hmax, hrow_eq, hlpe, hD_A, hK_A]; norm_num; ring
  have hrB : rhoHatB S R_B = 1 - cor411Q ^ 2 / 2 := by
    change 1 - (Matrix.minVecEntry (piHat S)) ^ 2 *
        (Matrix.leastPosEntry (expectedColMatrix finTwoSymmMixingGraph S.pHat)) ^ 2 /
        ((Matrix.maxVecEntry (piHat S)) ^ 3 * R_B.maxLength * Matrix.maxEdgeUtility R_B) = _
    rw [hpi, hmin, hmax, hcol_eq, hlpe, hD_B, hK_B]; norm_num; ring
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun e : Fin 2 × Fin 2 ↦
      finTwoSymmMixingGraph.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) =
      (1 / 4 : ℝ) * cor411Q * (1 - cor411Q) := by
    have hAm : finTwoSymmMixingGraph.A = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := rfl
    refine le_antisymm (Finset.sup'_le _ _ fun ⟨a, b⟩ _ ↦ by
      rw [hq_ij, hAm]; fin_cases a <;> fin_cases b <;> norm_num [cor411Q]) ?_
    have h00 : (1 / 4 : ℝ) * cor411Q * (1 - cor411Q) =
        finTwoSymmMixingGraph.A 0 0 ^ 2 * S.pHat 0 0 * (1 - S.pHat 0 0) := by
      rw [hq_ij 0 0, hAm]; norm_num [cor411Q]
    exact h00.trans_le (Finset.le_sup' (f := fun e : Fin 2 × Fin 2 ↦
      finTwoSymmMixingGraph.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2))
      (Finset.mem_univ ((0, 0) : Fin 2 × Fin 2)))
  have hr0A : rho0A S = cor411Q * (1 - cor411Q) := by
    change 4 * ((2 : ℝ) - 1) * (Matrix.maxVecEntry (phiHat S) / Matrix.minVecEntry (phiHat S)) *
        (Finset.univ.sup' Finset.univ_nonempty fun e : Fin 2 × Fin 2 ↦
          finTwoSymmMixingGraph.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) = _
    rw [hphi, hmin, hmax, hsup]; ring
  have hr0B : rho0B S = (1 / 2 : ℝ) * cor411Q * (1 - cor411Q) := by
    change 2 * ((2 : ℝ) - 1) * (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
        (Finset.univ.sup' Finset.univ_nonempty fun e : Fin 2 × Fin 2 ↦
          finTwoSymmMixingGraph.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) = _
    have hBA : finTwoSymmMixingGraph.B = finTwoSymmMixingGraph.A := rfl
    rw [hpi, hmin, hmax, hBA, hsup]; ring
  have hrtA : rhoTildeA S R_A < 1 := by
    rw [rhoTildeA_def, hrA, hr0A]; norm_num [cor411Q]
  have hrtB_le : rhoTildeB S R_B ≤ 3 / 5 := by
    rw [rhoTildeB_def, hrB, hr0B]; norm_num [cor411Q]
  have hrtB : rhoTildeB S R_B < 1 := hrtB_le.trans_lt (by norm_num)
  have hrHatS : ∀ i j, rHatSharpB homQuadDiv S (lossGamma1 S R_B 2) 2 ≤ S.pHat i j := by
    intro i j
    rw [hq_ij i j, rHatSharpB_def]
    have hk2 : kappa2 homQuadDiv S = 3 := by
      have hs1 : avgSigma1Sq S = 0 := by
        rw [avgSigma1Sq_def, avgFin_def, Fin.sum_univ_two, hB, hD]; norm_num
      have hd1 : avgDelta1Sq homQuadDiv S = 0 := by
        have hp0 : S.p 0 = 1 := hp ▸ rfl
        have hp1 : S.p 1 = 1 := hp ▸ rfl
        rw [avgDelta1Sq_def, avgFin_def, Fin.sum_univ_two, hp0, hp1]; norm_num
      rw [kappa2_def, hs1, hd1]; norm_num
    have hk7s : kappa7Sharp S R_B ≤ 40 := by
      change 2 * ((Matrix.minVecEntry (piHat S))⁻¹ + (2 : ℝ)) * (1 + rhoTildeB S R_B) /
          (1 - rhoTildeB S R_B) ≤ 40
      rw [hpi, hmin]
      have h1m : (2 / 5 : ℝ) ≤ 1 - rhoTildeB S R_B := by linarith
      calc 2 * (((1 / 2 : ℝ))⁻¹ + 2) * (1 + rhoTildeB S R_B) / (1 - rhoTildeB S R_B)
          ≤ 2 * (((1 / 2 : ℝ))⁻¹ + 2) * (1 + 3 / 5) / (2 / 5) := by
            refine div_le_div₀ (by norm_num) (by linarith) (by norm_num) h1m
        _ ≤ 40 := by norm_num
    have hΓ1_pos : 0 < lossGamma1 S R_B 2 :=
      zero_lt_one.trans (one_lt_lossGamma1 S R_B hrtB one_lt_two)
    have hΓ1_le : lossGamma1 S R_B 2 ≤ 70000 := by
      rw [lossGamma1_def]
      have h1m : (2 / 5 : ℝ) ≤ 1 - rhoTildeB S R_B := by linarith
      have hk7_nn : 0 ≤ kappa7Sharp S R_B := (kappa7Sharp_pos S R_B hrtB).le
      calc 1 + (2048 / 3 : ℝ) * (2 * kappa7Sharp S R_B) / ((2 : ℝ) * (1 - rhoTildeB S R_B))
          ≤ 1 + (2048 / 3 : ℝ) * (2 * 40) / ((2 : ℝ) * (2 / 5)) := by
            gcongr
        _ ≤ 70000 := by norm_num
    have hwMin : (Matrix.minVecEntry fun l ↦ phiHat S l * piHat S l) = 1 / 4 := by
      have hfn : (fun l ↦ phiHat S l * piHat S l) = fun _ : Fin 2 ↦ (1 / 4 : ℝ) := by
        ext l; rw [hphi, hpi]; fin_cases l <;> norm_num
      rw [hfn, Matrix.minVecEntry_const]
    have hmaxB : (Finset.univ.sup' Finset.univ_nonempty
        fun e : Fin 2 × Fin 2 ↦ finTwoSymmMixingGraph.B e.1 e.2) = 1 / 2 := by
      have hBm : finTwoSymmMixingGraph.B =
          Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := rfl
      refine le_antisymm (Finset.sup'_le _ _ fun ⟨a, b⟩ _ ↦ by
        rw [hBm]; fin_cases a <;> fin_cases b <;> norm_num) ?_
      exact ((show (1 / 2 : ℝ) = finTwoSymmMixingGraph.B 0 0 by rfl).trans_le
        (Finset.le_sup' (f := fun e : Fin 2 × Fin 2 ↦ finTwoSymmMixingGraph.B e.1 e.2)
          (Finset.mem_univ ((0, 0) : Fin 2 × Fin 2))))
    have hτ_ge : 1 / (10 : ℝ) ^ 6 ≤ tauHatSharpB homQuadDiv S (lossGamma1 S R_B 2) 2 := by
      have hdef : tauHatSharpB homQuadDiv S (lossGamma1 S R_B 2) 2 =
          (2 * (2 : ℝ) / (9 * ((2 : ℝ) - 1) * kappa2 homQuadDiv S * lossGamma1 S R_B 2 * 2 *
            (Finset.univ.sup' Finset.univ_nonempty
              fun e : Fin 2 × Fin 2 ↦ finTwoSymmMixingGraph.B e.1 e.2) ^ 2)) *
            (((Matrix.minVecEntry fun l ↦ phiHat S l * piHat S l) *
                Matrix.minVecEntry (piHat S)) /
              (Matrix.maxVecEntry (phiHat S) * Matrix.maxVecEntry (piHat S))) := rfl
      rw [hdef, hk2, hmaxB, hwMin, hphi, hpi, hmin, hmax]
      calc (1 / (10 : ℝ) ^ 6)
          ≤ (2 * (2 : ℝ) / (9 * ((2 : ℝ) - 1) * 3 * 70000 * 2 * (1 / 2) ^ 2)) *
              ((1 / 4 * (1 / 2)) / (1 / 2 * (1 / 2))) := by norm_num
        _ ≤ (2 * (2 : ℝ) / (9 * ((2 : ℝ) - 1) * 3 * lossGamma1 S R_B 2 * 2 * (1 / 2) ^ 2)) *
              ((1 / 4 * (1 / 2)) / (1 / 2 * (1 / 2))) := by
            gcongr
    have hsq_le : Real.sqrt (max 0 (1 - tauHatSharpB homQuadDiv S (lossGamma1 S R_B 2) 2)) ≤
        2 * cor411Q - 1 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num [cor411Q], max_le (by norm_num [cor411Q]) ?_⟩
      linarith [show 1 - (1 / (10 : ℝ) ^ 6) ≤ (2 * cor411Q - 1) ^ 2 by norm_num [cor411Q]]
    linarith
  exact ⟨hphi, hpi, hr0A, hrtA, hrtB, hrHatS⟩

/-- Step-size numerator `c₀ = min(1/4, lrBoundLossSharp / 2) > 0` for the `Corollary 4.11`
counterexample schedule `η_K = c₀ / √(K + 1)`. -/
def cor411C0 : ℝ :=
  min (1 / 4)
    (lrBoundLossSharp homQuadDiv cor411S0
      (completeDirectedRouting finTwoSymmMixingGraph_A_pos)
      (completeDirectedRouting finTwoSymmMixingGraph_B_pos) 2 2 / 2)

lemma cor411_c0_pos : 0 < cor411C0 := by
  obtain ⟨_, _, _, hrtA, hrtB, _⟩ := cor411_rates cor411S0 rfl rfl rfl rfl
  exact lt_min (by norm_num)
    (half_pos (lrBoundLossSharp_pos homQuadDiv cor411S0 _ _ hrtA hrtB one_lt_two one_lt_two))

lemma cor411_c0_le_quarter : cor411C0 ≤ 1 / 4 := min_le_left _ _

/-- Horizon- and initialization-indexed `SpodGTProcess` family on `homQuadLoss` and
`finTwoSymmMixingGraph` with `η_K = cor411C0 / √(K + 1)` and `x₀(R) = ![R • e₀, -R • e₀]`. -/
def cor411S (K : ℕ) (R : ℝ) : SpodGTProcess homQuadLoss finTwoSymmMixingGraph
    (prodMeasure lemmaC2P lemmaC2_p_pos lemmaC2_p_le cor411PHat cor411_pHat_pos
      cor411_pHat_le) :=
  mkInfinitePiSpodGTProcess homQuadLoss finTwoSymmMixingGraph ![1, 1] ![1, 1]
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) ![1, 1] ![1, 1]
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    lemmaC2P lemmaC2_p_pos lemmaC2_p_le cor411PHat cor411_pHat_pos cor411_pHat_le
    (fun _ _ ↦ cor411C0 / Real.sqrt ((K : ℝ) + 1))
    (fun _ _ ↦ div_nonneg cor411_c0_pos.le (Real.sqrt_nonneg _))
    ![R • e0Vec, -(R • e0Vec)] ![0, 0] e0Vec
    (fun i ↦ by fin_cases i <;> norm_num)

private lemma one_sub_nsmul_le_pow {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc 1 - ((n + 1 : ℕ) : ℝ) * x
        ≤ 1 - (n : ℝ) * x - x + (n : ℝ) * x ^ 2 := by
          push_cast; nlinarith [sq_nonneg x]
      _ = (1 - (n : ℝ) * x) * (1 - x) := by ring
      _ ≤ (1 - x) ^ n * (1 - x) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 - x) ^ (n + 1) := (pow_succ _ _).symm

private lemma cor411_xBar_step_norm_sq (K : ℕ) (R : ℝ) (r : ℕ) :
    let μ := prodMeasure lemmaC2P lemmaC2_p_pos lemmaC2_p_le cor411PHat cor411_pHat_pos
      cor411_pHat_le
    let S := cor411S K R
    let ηK := cor411C0 / Real.sqrt ((K : ℝ) + 1)
    ∫ ω, ‖xBar S (r + 1) ω‖ ^ 2 ∂μ =
      (1 - ηK) ^ 2 * ∫ ω, ‖xBar S r ω‖ ^ 2 ∂μ +
        ∑ e : Fin 2 × Fin 2, cor411Q * (1 - cor411Q) *
          ∫ ω, ‖(if e.1 = e.2 then (0 : EuclideanSpace ℝ (Fin 1))
            else (1 / 4 : ℝ) • (S.X r ω e.2 - S.X r ω e.1))‖ ^ 2 ∂μ := by
  intro μ S ηK
  have _ : IsProbabilityMeasure μ := S.prob
  obtain ⟨hphi, _, _, _, _, _⟩ := cor411_rates S rfl rfl rfl rfl
  have hη : ∀ i, S.η r i = ηK := fun _ ↦ rfl
  have hphi_η : ∀ i, phiHat S i * S.η r i = (1 / 2 : ℝ) * ηK := fun i ↦ by
    rw [hphi, hη]; fin_cases i <;> norm_num
  let u : ProdOmega 2 → EuclideanSpace ℝ (Fin 1) := fun ω ↦ xBar S r ω - ηK • yBar S r ω
  let w : ProdOmega 2 → Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 1) := fun ω e ↦
    if e.1 = e.2 then 0 else (1 / 4 : ℝ) • (S.X r ω e.2 - S.X r ω e.1)
  have hstep : ∀ ω, xBar S (r + 1) ω =
      u ω + ∑ e : Fin 2 × Fin 2, (S.vHat r ω e.1 e.2 - S.pHat e.1 e.2) • w ω e := fun ω ↦ by
    have hm := xBar_step_martingale_eq S r ω
    have hd_eq : (- ∑ i, (phiHat S i * S.η r i) •
          ∑ j, expectedColMatrix finTwoSymmMixingGraph S.pHat i j • S.Y r ω j) =
        - (ηK • yBar S r ω) := by
      simp_rw [hphi_η, ← Finset.smul_sum]
      have hcol := expectedColMatrix_mem_colStochastic finTwoSymmMixingGraph
        (fun a b ↦ (S.pHat_pos a b).le) S.pHat_le_one
      have hmix : ∑ i, ∑ j, expectedColMatrix finTwoSymmMixingGraph S.pHat i j • S.Y r ω j =
          ∑ j, S.Y r ω j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_smul, Matrix.sum_col_of_mem_colStochastic hcol j, one_smul]
      rw [hmix, yBar_def, smul_smul]; congr 2; norm_num; ring
    have hw_eq : ∀ e : Fin 2 × Fin 2,
        (if e.1 = e.2 then (0 : EuclideanSpace ℝ (Fin 1))
          else (phiHat S e.1 * finTwoSymmMixingGraph.A e.1 e.2) • (S.X r ω e.2 - S.X r ω e.1) -
            (finTwoSymmMixingGraph.B e.1 e.2 *
              (phiHat S e.1 * S.η r e.1 - phiHat S e.2 * S.η r e.2)) • S.Y r ω e.2) =
        w ω e := fun e ↦ by
      by_cases he : e.1 = e.2
      · simp [w, he]
      · simp only [w, he, ↓reduceIte, hphi_η, sub_self, mul_zero, zero_smul, sub_zero]
        have hAm : finTwoSymmMixingGraph.A e.1 e.2 = 1 / 2 := by
          rcases e with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
        have hp1 : phiHat S e.1 = 1 / 2 := by rw [hphi]; rcases e with ⟨a, _⟩; fin_cases a <;> rfl
        rw [hp1, hAm]; norm_num
    calc xBar S (r + 1) ω = xBar S r ω + (xBar S (r + 1) ω - xBar S r ω) :=
          (add_sub_cancel _ _).symm
      _ = u ω + ∑ e : Fin 2 × Fin 2, (S.vHat r ω e.1 e.2 - S.pHat e.1 e.2) • w ω e := by
          rw [hm, hd_eq]; simp_rw [hw_eq]; dsimp only [u]; abel
  have hx_mem : MemLp (fun ω ↦ xBar S r ω) 2 μ := by
    simp_rw [xBar_def]
    exact memLp_finsetSum Finset.univ fun i _ ↦ (X_memLp S r i).const_smul (phiHat S i)
  have hy_mem : MemLp (fun ω ↦ yBar S r ω) 2 μ := by
    simp_rw [yBar_def]
    exact (memLp_finsetSum Finset.univ fun i _ ↦ Y_memLp S r i).const_smul (((2 : ℕ) : ℝ)⁻¹)
  have hu_mem : MemLp u 2 μ := hx_mem.sub (hy_mem.const_smul ηK)
  have hu_meas : StronglyMeasurable[S.ℋ r] u :=
    (xBar_stronglyMeasurable_ℋ S r).sub ((yBar_stronglyMeasurable_ℋ S r).const_smul ηK)
  have hw_mem : ∀ e, MemLp (fun ω ↦ w ω e) 2 μ := fun e ↦ by
    by_cases he : e.1 = e.2
    · simp only [w, he, ↓reduceIte]; exact memLp_const _
    · simp only [w, he, ↓reduceIte]
      exact ((X_memLp S r e.2).sub (X_memLp S r e.1)).const_smul (1 / 4 : ℝ)
  have hw_meas : ∀ e, StronglyMeasurable[S.ℋ r] (fun ω ↦ w ω e) := fun e ↦ by
    by_cases he : e.1 = e.2
    · simp only [w, he, ↓reduceIte]; exact stronglyMeasurable_const
    · simp only [w, he, ↓reduceIte]
      exact ((X_stronglyMeasurable_ℋ S r e.2).sub
        (X_stronglyMeasurable_ℋ S r e.1)).const_smul (1 / 4 : ℝ)
  have hvHat_int_zero : ∀ e : Fin 2 × Fin 2,
      ∫ ω, S.vHat r ω e.1 e.2 - S.pHat e.1 e.2 ∂μ = 0 := fun e ↦ by
    rw [integral_sub (Integrable.of_mem_Icc 0 1 (vHat_stronglyMeasurable S r e.1 e.2).aemeasurable
        (Eventually.of_forall fun ω ↦ process_vHat_bdd S)) (integrable_const _),
      integral_const, probReal_univ, one_smul, S.vHat_mean, sub_self]
  have hcross_int : ∀ e : Fin 2 × Fin 2,
      Integrable (fun ω ↦ (S.vHat r ω e.1 e.2 - S.pHat e.1 e.2) * ⟪u ω, w ω e⟫) μ := fun e ↦
    (memLp_integrable_inner hu_mem (hw_mem e)).bdd_mul (c := 1)
      ((vHat_stronglyMeasurable S r e.1 e.2).sub stronglyMeasurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        have hb := process_vHat_bdd S (k := r) (ω := ω) (i := e.1) (j := e.2)
        have hp : S.pHat e.1 e.2 = cor411Q := rfl
        have hv : |S.vHat r ω e.1 e.2 - cor411Q| ≤ 1 :=
          abs_le.mpr ⟨by norm_num [cor411Q]; linarith [hb.1],
            by norm_num [cor411Q]; linarith [hb.2]⟩
        simpa only [Real.norm_eq_abs, hp] using hv)
  have hquad_int : ∀ e₁ e₂ : Fin 2 × Fin 2,
      Integrable (fun ω ↦
        ((S.vHat r ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) *
          (S.vHat r ω e₂.1 e₂.2 - S.pHat e₂.1 e₂.2)) * ⟪w ω e₁, w ω e₂⟫) μ := fun e₁ e₂ ↦
    (memLp_integrable_inner (hw_mem e₁) (hw_mem e₂)).bdd_mul (c := 1)
      (((vHat_stronglyMeasurable S r e₁.1 e₁.2).sub stronglyMeasurable_const).mul
        ((vHat_stronglyMeasurable S r e₂.1 e₂.2).sub
          stronglyMeasurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        have hb1 := process_vHat_bdd S (k := r) (ω := ω) (i := e₁.1) (j := e₁.2)
        have hb2 := process_vHat_bdd S (k := r) (ω := ω) (i := e₂.1) (j := e₂.2)
        have hp1 : S.pHat e₁.1 e₁.2 = cor411Q := rfl
        have hp2 : S.pHat e₂.1 e₂.2 = cor411Q := rfl
        have hv1 : |S.vHat r ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2| ≤ 1 := by
          rw [hp1]
          exact abs_le.mpr ⟨by norm_num [cor411Q]; linarith [hb1.1],
            by norm_num [cor411Q]; linarith [hb1.2]⟩
        have hv2 : |S.vHat r ω e₂.1 e₂.2 - S.pHat e₂.1 e₂.2| ≤ 1 := by
          rw [hp2]
          exact abs_le.mpr ⟨by norm_num [cor411Q]; linarith [hb2.1],
            by norm_num [cor411Q]; linarith [hb2.2]⟩
        simpa only [Real.norm_eq_abs, abs_mul] using
          (mul_le_mul hv1 hv2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hu_int : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ := hu_mem.integrable_norm_pow two_ne_zero
  have hexp_sq : ∀ ω, ‖xBar S (r + 1) ω‖ ^ 2 =
      ‖u ω‖ ^ 2 +
        2 * ∑ e : Fin 2 × Fin 2, (S.vHat r ω e.1 e.2 - S.pHat e.1 e.2) * ⟪u ω, w ω e⟫ +
        ∑ e₁ : Fin 2 × Fin 2, ∑ e₂ : Fin 2 × Fin 2,
          ((S.vHat r ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) *
            (S.vHat r ω e₂.1 e₂.2 - S.pHat e₂.1 e₂.2)) * ⟪w ω e₁, w ω e₂⟫ := fun ω ↦ by
    rw [hstep ω, norm_add_sq_real]
    have hcross : 2 * ⟪u ω, ∑ e : Fin 2 × Fin 2,
          (S.vHat r ω e.1 e.2 - S.pHat e.1 e.2) • w ω e⟫ =
        2 * ∑ e : Fin 2 × Fin 2, (S.vHat r ω e.1 e.2 - S.pHat e.1 e.2) * ⟪u ω, w ω e⟫ := by
      rw [inner_sum]; congr 1
      exact Finset.sum_congr rfl fun e _ ↦ real_inner_smul_right _ _ _
    have hquad : ‖∑ e : Fin 2 × Fin 2, (S.vHat r ω e.1 e.2 - S.pHat e.1 e.2) • w ω e‖ ^ 2 =
        ∑ e₁ : Fin 2 × Fin 2, ∑ e₂ : Fin 2 × Fin 2,
          ((S.vHat r ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) *
            (S.vHat r ω e₂.1 e₂.2 - S.pHat e₂.1 e₂.2)) * ⟪w ω e₁, w ω e₂⟫ := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    change ‖u ω‖ ^ 2 + 2 * ⟪u ω, ∑ e : Fin 2 × Fin 2,
          (S.vHat r ω e.1 e.2 - S.pHat e.1 e.2) • w ω e⟫ +
        ‖∑ e : Fin 2 × Fin 2, (S.vHat r ω e.1 e.2 - S.pHat e.1 e.2) • w ω e‖ ^ 2 = _
    rw [hcross, hquad]
  have i2 : Integrable (fun ω ↦
      2 * ∑ e : Fin 2 × Fin 2, (S.vHat r ω e.1 e.2 - S.pHat e.1 e.2) * ⟪u ω, w ω e⟫) μ :=
    (integrable_finsetSum _ fun e _ ↦ hcross_int e).const_mul 2
  have i3 : Integrable (fun ω ↦ ∑ e₁ : Fin 2 × Fin 2, ∑ e₂ : Fin 2 × Fin 2,
      ((S.vHat r ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) *
        (S.vHat r ω e₂.1 e₂.2 - S.pHat e₂.1 e₂.2)) * ⟪w ω e₁, w ω e₂⟫) μ :=
    integrable_finsetSum _ fun e₁ _ ↦ integrable_finsetSum _ fun e₂ _ ↦ hquad_int e₁ e₂
  simp_rw [hexp_sq]
  rw [integral_add
      (f := fun ω ↦ ‖u ω‖ ^ 2 + 2 * ∑ e : Fin 2 × Fin 2,
        (S.vHat r ω e.1 e.2 - S.pHat e.1 e.2) * ⟪u ω, w ω e⟫)
      (g := fun ω ↦ ∑ e₁ : Fin 2 × Fin 2, ∑ e₂ : Fin 2 × Fin 2,
        ((S.vHat r ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) *
          (S.vHat r ω e₂.1 e₂.2 - S.pHat e₂.1 e₂.2)) * ⟪w ω e₁, w ω e₂⟫)
      (hu_int.add i2) i3,
    integral_add (f := fun ω ↦ ‖u ω‖ ^ 2)
      (g := fun ω ↦ 2 * ∑ e : Fin 2 × Fin 2,
        (S.vHat r ω e.1 e.2 - S.pHat e.1 e.2) * ⟪u ω, w ω e⟫)
      hu_int i2,
    integral_const_mul, integral_finsetSum _ fun e _ ↦ hcross_int e]
  have hc0 : ∑ e : Fin 2 × Fin 2,
      ∫ ω, (S.vHat r ω e.1 e.2 - S.pHat e.1 e.2) * ⟪u ω, w ω e⟫ ∂μ = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by
      have hfm : Measurable fun v : Fin 2 → Fin 2 → ℝ ↦ v e.1 e.2 - S.pHat e.1 e.2 :=
        ((measurable_pi_apply e.2).comp
          (measurable_pi_apply e.1 : Measurable fun v : Fin 2 → Fin 2 → ℝ ↦ v e.1)).sub
            measurable_const
      rw [integral_vHat_mul_of_meas S hfm (hu_meas.inner (hw_meas e)), hvHat_int_zero e, zero_mul]
  rw [hc0, mul_zero, add_zero,
    integral_finsetSum _ fun e₁ _ ↦ integrable_finsetSum _ fun e₂ _ ↦ hquad_int e₁ e₂]
  have hu_eq : ∫ ω, ‖u ω‖ ^ 2 ∂μ = (1 - ηK) ^ 2 * ∫ ω, ‖xBar S r ω‖ ^ 2 ∂μ := by
    have hv_ae : ∀ᵐ ω ∂μ, ∀ i : Fin 2, S.v r ω i = 1 :=
      ae_all_fin2 fun i ↦ vFun_ae_one lemmaC2P lemmaC2_p_pos lemmaC2_p_le cor411PHat
        cor411_pHat_pos cor411_pHat_le r (by fin_cases i <;> rfl)
    have hg_det : ∀ ω i, S.g r ω i = S.X r ω i := fun ω i ↦ by
      change homQuadLoss.gradF i (S.X r ω i) +
        (radFun r ω i * ((![(0 : ℝ), 0]) i * _)) • e0Vec = S.X r ω i
      have h0 : (![(0 : ℝ), 0]) i = 0 := by fin_cases i <;> rfl
      rw [homQuadLoss_gradF, h0, zero_mul, mul_zero, zero_smul, add_zero]
    have hae : (fun ω ↦ ‖u ω‖ ^ 2) =ᵐ[μ] fun ω ↦ (1 - ηK) ^ 2 * ‖xBar S r ω‖ ^ 2 := by
      filter_upwards [hv_ae] with ω hv
      have hyb : yBar S r ω = xBar S r ω := by
        rw [yBar_eq_gBarV, gBarV_def, xBar_def, hphi, Fin.sum_univ_two, Fin.sum_univ_two,
          hv 0, hv 1, one_smul, one_smul, hg_det, hg_det]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; module
      have huω : u ω = (1 - ηK) • xBar S r ω := by
        dsimp only [u]; rw [hyb, sub_smul, one_smul]
      rw [huω, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [integral_congr_ae hae, integral_const_mul]
  rw [hu_eq]
  congr 1
  refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
  rw [integral_finsetSum _ fun e₂ _ ↦ hquad_int e₁ e₂]
  have hdiag : ∀ e₂ : Fin 2 × Fin 2,
      ∫ ω, ((S.vHat r ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) *
        (S.vHat r ω e₂.1 e₂.2 - S.pHat e₂.1 e₂.2)) * ⟪w ω e₁, w ω e₂⟫ ∂μ =
      if e₂ = e₁ then cor411Q * (1 - cor411Q) * ∫ ω, ‖w ω e₁‖ ^ 2 ∂μ
      else 0 := fun e₂ ↦ by
    have hfm : Measurable fun v : Fin 2 → Fin 2 → ℝ ↦
        (v e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) * (v e₂.1 e₂.2 - S.pHat e₂.1 e₂.2) :=
      (((measurable_pi_apply e₁.2).comp
          (measurable_pi_apply e₁.1 : Measurable fun v : Fin 2 → Fin 2 → ℝ ↦ v e₁.1)).sub
            measurable_const).mul
        (((measurable_pi_apply e₂.2).comp
          (measurable_pi_apply e₂.1 : Measurable fun v : Fin 2 → Fin 2 → ℝ ↦ v e₂.1)).sub
            measurable_const)
    rw [integral_vHat_mul_of_meas S hfm ((hw_meas e₁).inner (hw_meas e₂)),
      integral_vHat_sub_mul_vHat_sub S r e₁ e₂]
    by_cases he : e₂ = e₁
    · subst he
      have hp : S.pHat e₂.1 e₂.2 = cor411Q := rfl
      simp_rw [ite_true, real_inner_self_eq_norm_sq, hp]
      rfl
    · simp [he, Ne.symm he]
  simp_rw [hdiag, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- Counterexample to the verbatim `O(ς_0^(0) / (K + 1))` model-consensus denominator in
`Corollary 4.11` (`example_paper.tex` `Eq. (19)`, lines 595–601): on `homQuadLoss` and
`finTwoSymmMixingGraph` with sporadic link probability `cor411Q = 1 - 10⁻⁸` (`ρ̂_{0,A} > 0`),
coordinated step size `η_K = cor411C0 / √(K + 1)`, and heterogeneous zero-average client
initializations `x₀(R) = ![R • e₀, -R • e₀]`, every horizon family `K ↦ cor411S K R` satisfies
all hypotheses of `Corollary 4.11` (`corollary_vanishing_schedule`) with `F(x̄_{φ̂}^(0)) - F^* = 0`,
`ς_0^(0) = R²`, and `ς_1^(0) = 4 R²`, yet for all `K ≥ 63` the Cesàro gradient norm obeys the
lower bound `(ρ̂_{0,A} / 32) ς_0^(0) / √(K + 1)` — so no problem/graph-only constants
`(K₀, C_opt, C_model, C_init, C_1, C_2)` can satisfy `Eq. (19)` across initializations `R`
without the `O(ρ̂_{0,A} ς_0^(0) / √(K + 1))` term. -/
theorem corollary411_modelConsensus_rate_counterexample :
    let μ := prodMeasure lemmaC2P lemmaC2_p_pos lemmaC2_p_le cor411PHat cor411_pHat_pos
      cor411_pHat_le
    let R_A := completeDirectedRouting finTwoSymmMixingGraph_A_pos
    let R_B := completeDirectedRouting finTwoSymmMixingGraph_B_pos
    BddBelow (Set.range (globalF homQuadLoss)) ∧
      0 < cor411C0 ∧
      0 < rho0A (cor411S 0 0) ∧
      rhoTildeA (cor411S 0 0) R_A < 1 ∧
      rhoTildeB (cor411S 0 0) R_B < 1 ∧
      (∀ (R : ℝ) (K : ℕ) (i j : Fin 2),
        rHatSharpB homQuadDiv (cor411S K R) (lossGamma1 (cor411S K R) R_B 2)
          (max 2 (cor411C0 / cor411C0 + 1)) ≤ (cor411S K R).pHat i j) ∧
      (∀ (R : ℝ) (K : ℕ) (i : Fin 2),
        cor411C0 / Real.sqrt ((K : ℝ) + 1) ≤ (cor411S K R).η 0 i ∧
          (cor411S K R).η 0 i ≤ cor411C0 / Real.sqrt ((K : ℝ) + 1)) ∧
      (∀ R : ℝ,
        globalF homQuadLoss (weightedAvg (phiHat (cor411S 0 R)) (cor411S 0 R).x₀) -
          FStar homQuadLoss = 0) ∧
      (∀ (R : ℝ) (K : ℕ), consensusErrVec (cor411S K R) 0 0 = R ^ 2 ∧
        consensusErrVec (cor411S K R) 0 1 = 4 * R ^ 2) ∧
      (∀ (R : ℝ) {K : ℕ}, 63 ≤ K →
        (rho0A (cor411S 0 0) / 32) * consensusErrVec (cor411S K R) 0 0 /
            Real.sqrt ((K : ℝ) + 1) ≤
          ((K : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (K + 1),
            ∫ ω, ‖globalGrad homQuadLoss (xBar (cor411S K R) r ω)‖ ^ 2 ∂μ) ∧
      ¬ ∃ (K₀ : ℕ) (C_opt C_model C_init C_1 C_2 : ℝ),
        ∀ (R : ℝ) (K : ℕ), K ≥ K₀ →
          ((K : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (K + 1),
              ∫ ω, ‖globalGrad homQuadLoss (xBar (cor411S K R) r ω)‖ ^ 2 ∂μ ≤
            C_opt * (globalF homQuadLoss
                (weightedAvg (phiHat (cor411S 0 R)) (cor411S 0 R).x₀) - FStar homQuadLoss) /
                Real.sqrt ((K : ℝ) + 1) +
              C_model * consensusErrVec (cor411S K R) 0 0 / ((K : ℝ) + 1) +
              C_init * consensusErrVec (cor411S K R) 0 1 / ((K : ℝ) + 1) +
              C_1 * (avgFin (fun i ↦ (cor411S 0 R).σ₀ i ^ 2 * (cor411S K R).p i) +
                  5 * avgFin (fun i ↦ homQuadDiv.δ₀ i ^ 2)) /
                Real.sqrt ((K : ℝ) + 1) +
              C_2 * (avgFin (fun i ↦ (cor411S 0 R).σ₀ i ^ 2 * (cor411S K R).p i) +
                  5 * avgFin (fun i ↦ homQuadDiv.δ₀ i ^ 2)) /
                ((K : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
  intro μ R_A R_B
  have _ : IsProbabilityMeasure μ := (cor411S 0 0).prob
  have hF_eq : ∀ x, globalF homQuadLoss x = ‖x‖ ^ 2 / 2 := fun x ↦ by
    rw [globalF_def, Fin.sum_univ_two]
    change (2 : ℝ)⁻¹ * ((1 / 2) * ‖x - 0‖ ^ 2 + (1 / 2) * ‖x - 0‖ ^ 2) = ‖x‖ ^ 2 / 2
    rw [sub_zero]; ring
  have hbdd : BddBelow (Set.range (globalF homQuadLoss)) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; rw [hF_eq]; positivity⟩
  have hFStar : FStar homQuadLoss = 0 := by
    refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ by
      rw [← hx, hF_eq]; positivity)
    exact (FStar_le homQuadLoss hbdd (0 : EuclideanSpace ℝ (Fin 1))).trans_eq (by rw [hF_eq]; simp)
  obtain ⟨_, _, hr0A_0, hrtA_0, hrtB_0, _⟩ := cor411_rates (cor411S 0 0) rfl rfl rfl rfl
  have hr0A_pos : 0 < rho0A (cor411S 0 0) := by rw [hr0A_0]; norm_num [cor411Q]
  have hc0_pos : 0 < cor411C0 := cor411_c0_pos
  have hc0_max : max (2 : ℝ) (cor411C0 / cor411C0 + 1) = 2 := by
    rw [div_self hc0_pos.ne']; norm_num
  have hrHat_all : ∀ (R : ℝ) (K : ℕ) (i j : Fin 2),
      rHatSharpB homQuadDiv (cor411S K R) (lossGamma1 (cor411S K R) R_B 2)
        (max 2 (cor411C0 / cor411C0 + 1)) ≤ (cor411S K R).pHat i j := fun R K i j ↦ by
    rw [hc0_max]
    exact (cor411_rates (cor411S K R) rfl rfl rfl rfl).2.2.2.2.2 i j
  have hη_all : ∀ (R : ℝ) (K : ℕ) (i : Fin 2),
      cor411C0 / Real.sqrt ((K : ℝ) + 1) ≤ (cor411S K R).η 0 i ∧
        (cor411S K R).η 0 i ≤ cor411C0 / Real.sqrt ((K : ℝ) + 1) := fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩
  have hopt_zero : ∀ R : ℝ,
      globalF homQuadLoss (weightedAvg (phiHat (cor411S 0 R)) (cor411S 0 R).x₀) -
        FStar homQuadLoss = 0 := fun R ↦ by
    obtain ⟨hphi, _, _, _, _, _⟩ := cor411_rates (cor411S 0 R) rfl rfl rfl rfl
    have hw : weightedAvg (phiHat (cor411S 0 R)) (cor411S 0 R).x₀ = 0 := by
      rw [weightedAvg_def, hphi, Fin.sum_univ_two]
      change (1 / 2 : ℝ) • (R • e0Vec) + (1 / 2 : ℝ) • (-(R • e0Vec)) = 0
      module
    rw [hw, hF_eq, hFStar]; simp
  have hce : ∀ (R : ℝ) (K : ℕ), consensusErrVec (cor411S K R) 0 0 = R ^ 2 ∧
      consensusErrVec (cor411S K R) 0 1 = 4 * R ^ 2 := fun R K ↦ by
    obtain ⟨hphi, hpi, _, _, _, _⟩ := cor411_rates (cor411S K R) rfl rfl rfl rfl
    have hX0 : (cor411S K R).x₀ = ![R • e0Vec, -(R • e0Vec)] := rfl
    constructor
    · rw [consensusErrVec_zero_zero_eq, hphi, hX0]
      have hw : weightedAvg (![(1 / 2 : ℝ), 1 / 2]) ![R • e0Vec, -(R • e0Vec)] = 0 := by
        rw [weightedAvg_def, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; module
      rw [hw, weightedRowNormSq_def, Fin.sum_univ_two]
      simp only [sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, norm_smul,
        Real.norm_eq_abs, norm_e0Vec, mul_one, sq_abs]
      ring
    · rw [consensusErrVec_one]
      have hv0_ae : ∀ᵐ ω ∂μ, ∀ i : Fin 2, (cor411S K R).v 0 ω i = 1 :=
        ae_all_fin2 fun i ↦ vFun_ae_one lemmaC2P lemmaC2_p_pos lemmaC2_p_le cor411PHat
          cor411_pHat_pos cor411_pHat_le 0 (by fin_cases i <;> rfl)
      have hg0 : ∀ ω i, (cor411S K R).g 0 ω i = (cor411S K R).X 0 ω i := fun ω i ↦ by
        change homQuadLoss.gradF i ((cor411S K R).X 0 ω i) +
          (radFun 0 ω i * ((![(0 : ℝ), 0]) i * _)) • e0Vec = (cor411S K R).X 0 ω i
        have h0 : (![(0 : ℝ), 0]) i = 0 := by fin_cases i <;> rfl
        rw [homQuadLoss_gradF, h0, zero_mul, mul_zero, zero_smul, add_zero]
      have hae : (fun ω ↦ weightedRowNormSq (piHat (cor411S K R))
          (fun i ↦ (piHat (cor411S K R) i)⁻¹ • (cor411S K R).Y 0 ω i -
            ((2 : ℕ) : ℝ) • yBar (cor411S K R) 0 ω)) =ᵐ[μ] fun _ ↦ 4 * R ^ 2 := by
        filter_upwards [hv0_ae] with ω hv0
        have hY0 : ∀ i, (cor411S K R).Y 0 ω i = (![R • e0Vec, -(R • e0Vec)] : Fin 2 → _) i :=
          fun i ↦ by rw [(cor411S K R).Y_zero, hv0 i, one_smul, hg0, (cor411S K R).X_zero, hX0]
        have hyb : yBar (cor411S K R) 0 ω = 0 := by
          rw [yBar_def, Fin.sum_univ_two, hY0 0, hY0 1]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; module
        rw [weightedRowNormSq_def, Fin.sum_univ_two, hpi, hY0 0, hY0 1, hyb]
        simp only [smul_zero, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, smul_neg,
          norm_neg, norm_smul, Real.norm_eq_abs, norm_e0Vec, mul_one, mul_pow, sq_abs]
        norm_num; ring
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hlb : ∀ (R : ℝ) {K : ℕ}, 63 ≤ K →
      (rho0A (cor411S 0 0) / 32) * consensusErrVec (cor411S K R) 0 0 /
          Real.sqrt ((K : ℝ) + 1) ≤
        ((K : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (K + 1),
          ∫ ω, ‖globalGrad homQuadLoss (xBar (cor411S K R) r ω)‖ ^ 2 ∂μ := by
    intro R K hK
    set S := cor411S K R
    set s := Real.sqrt ((K : ℝ) + 1)
    set ηK := cor411C0 / s
    have hK_pos : 0 < (K : ℝ) + 1 := by positivity
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hK_pos
    have hs_sq : s ^ 2 = (K : ℝ) + 1 := Real.sq_sqrt hK_pos.le
    have hs8 : 8 ≤ s := by
      have h64 : (64 : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega : 64 ≤ K + 1)
      calc (8 : ℝ) = Real.sqrt (8 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ = Real.sqrt 64 := by norm_num
        _ ≤ s := Real.sqrt_le_sqrt h64
    have hηK_nn : 0 ≤ ηK := div_nonneg hc0_pos.le hs_pos.le
    have hηK_le : ηK ≤ (1 / 4 : ℝ) / s := div_le_div_of_nonneg_right cor411_c0_le_quarter hs_pos.le
    have hηK_le1 : ηK ≤ 1 := hηK_le.trans (by
      have : (1 / 4 : ℝ) / s ≤ (1 / 4 : ℝ) / 8 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs8
      linarith)
    have hstep1 : ∫ ω, ‖xBar S 1 ω‖ ^ 2 ∂μ = (cor411Q * (1 - cor411Q) / 2) * R ^ 2 := by
      obtain ⟨hphi, _, _, _, _, _⟩ := cor411_rates S rfl rfl rfl rfl
      have h0 : ∫ ω, ‖xBar S 1 ω‖ ^ 2 ∂μ =
          (1 - ηK) ^ 2 * ∫ ω, ‖xBar S 0 ω‖ ^ 2 ∂μ +
            ∑ e : Fin 2 × Fin 2, cor411Q * (1 - cor411Q) *
              ∫ ω, ‖(if e.1 = e.2 then (0 : EuclideanSpace ℝ (Fin 1))
                else (1 / 4 : ℝ) • (S.X 0 ω e.2 - S.X 0 ω e.1))‖ ^ 2 ∂μ :=
        cor411_xBar_step_norm_sq K R 0
      have hxb0 : ∀ ω, xBar S 0 ω = 0 := fun ω ↦ by
        rw [xBar_def, hphi, Fin.sum_univ_two, S.X_zero, S.X_zero]
        change (1 / 2 : ℝ) • (R • e0Vec) + (1 / 2 : ℝ) • (-(R • e0Vec)) = 0
        module
      have hxb0_int : ∫ ω, ‖xBar S 0 ω‖ ^ 2 ∂μ = 0 := by simp [hxb0]
      have hX00 : ∀ ω, S.X 0 ω 0 = R • e0Vec := fun _ ↦ rfl
      have hX01 : ∀ ω, S.X 0 ω 1 = -(R • e0Vec) := fun _ ↦ rfl
      have hw01 : ∫ _ : ProdOmega 2,
          ‖(1 / 4 : ℝ) • (-(R • e0Vec) - R • e0Vec)‖ ^ 2 ∂μ = R ^ 2 / 4 := by
        have hv : (1 / 4 : ℝ) • (-(R • e0Vec) - R • e0Vec) = (- (R / 2)) • e0Vec := by module
        rw [hv, norm_smul, Real.norm_eq_abs, abs_neg, norm_e0Vec, mul_one, sq_abs,
          integral_const, probReal_univ, one_smul]; ring
      have hw10 : ∫ _ : ProdOmega 2,
          ‖(1 / 4 : ℝ) • (R • e0Vec - -(R • e0Vec))‖ ^ 2 ∂μ = R ^ 2 / 4 := by
        have hv : (1 / 4 : ℝ) • (R • e0Vec - -(R • e0Vec)) = (R / 2) • e0Vec := by module
        rw [hv, norm_smul, Real.norm_eq_abs, norm_e0Vec, mul_one, sq_abs,
          integral_const, probReal_univ, one_smul]; ring
      rw [h0, hxb0_int, mul_zero, zero_add, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [↓reduceIte, Fin.isValue, show ¬((0 : Fin 2) = 1) by decide,
        show ¬((1 : Fin 2) = 0) by decide, norm_zero, zero_pow two_ne_zero, integral_zero,
        mul_zero, zero_add, add_zero, hX00, hX01, hw01, hw10]
      ring
    have hind : ∀ j : ℕ,
        (1 - ηK) ^ (2 * j) * ((cor411Q * (1 - cor411Q) / 2) * R ^ 2) ≤
          ∫ ω, ‖xBar S (j + 1) ω‖ ^ 2 ∂μ := by
      intro j
      induction j with
      | zero => rw [mul_zero, pow_zero, one_mul, hstep1]
      | succ j ih =>
        have hst := cor411_xBar_step_norm_sq K R (j + 1)
        dsimp only at hst
        have hrem_nn : 0 ≤ ∑ e : Fin 2 × Fin 2, cor411Q * (1 - cor411Q) *
            ∫ ω, ‖(if e.1 = e.2 then (0 : EuclideanSpace ℝ (Fin 1))
              else (1 / 4 : ℝ) • (S.X (j + 1) ω e.2 - S.X (j + 1) ω e.1))‖ ^ 2 ∂μ :=
          Finset.sum_nonneg fun e _ ↦ mul_nonneg (by norm_num [cor411Q])
            (integral_nonneg fun _ ↦ sq_nonneg _)
        calc (1 - ηK) ^ (2 * (j + 1)) * ((cor411Q * (1 - cor411Q) / 2) * R ^ 2)
            = (1 - ηK) ^ 2 *
                ((1 - ηK) ^ (2 * j) * ((cor411Q * (1 - cor411Q) / 2) * R ^ 2)) := by
              rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]; ring
          _ ≤ (1 - ηK) ^ 2 * ∫ ω, ‖xBar S (j + 1) ω‖ ^ 2 ∂μ :=
              mul_le_mul_of_nonneg_left ih (sq_nonneg _)
          _ ≤ ∫ ω, ‖xBar S (j + 2) ω‖ ^ 2 ∂μ := by linarith
    set MK := Nat.floor (s / 4)
    have hMK_le : (MK : ℝ) ≤ s / 4 := Nat.floor_le (by positivity)
    have hMK_ge : s / 8 ≤ (MK : ℝ) := by
      have hfl := Nat.sub_one_lt_floor (s / 4)
      linarith
    have hMK_le_K : MK ≤ K := by
      have h1 : s / 4 ≤ ((K : ℝ) + 1) / 32 := by nlinarith [hs_sq, hs8]
      have h2 : ((K : ℝ) + 1) / 32 ≤ (K : ℝ) := by
        have hK63 : (63 : ℝ) ≤ K := by exact_mod_cast hK
        linarith
      exact_mod_cast hMK_le.trans (h1.trans h2)
    have hterm_ge : ∀ j ∈ Finset.range MK,
        (cor411Q * (1 - cor411Q) / 4) * R ^ 2 ≤ ∫ ω, ‖xBar S (j + 1) ω‖ ^ 2 ∂μ := by
      intro j hj
      have hj_lt : (j : ℝ) ≤ MK := by exact_mod_cast (Finset.mem_range.mp hj).le
      have hpow_ge : (1 / 2 : ℝ) ≤ (1 - ηK) ^ (2 * j) := by
        have hb := one_sub_nsmul_le_pow hηK_le1 (2 * j)
        have hmul : ((2 * j : ℕ) : ℝ) * ηK ≤ 1 / 2 := by
          calc ((2 * j : ℕ) : ℝ) * ηK = 2 * (j : ℝ) * ηK := by push_cast; ring
            _ ≤ 2 * (s / 4) * ((1 / 4 : ℝ) / s) :=
                mul_le_mul (by linarith) hηK_le hηK_nn (by positivity)
            _ = 1 / 8 := by field_simp [hs_pos.ne']; ring
            _ ≤ 1 / 2 := by norm_num
        linarith
      calc (cor411Q * (1 - cor411Q) / 4) * R ^ 2
          = (1 / 2 : ℝ) * ((cor411Q * (1 - cor411Q) / 2) * R ^ 2) := by ring
        _ ≤ (1 - ηK) ^ (2 * j) * ((cor411Q * (1 - cor411Q) / 2) * R ^ 2) :=
            mul_le_mul_of_nonneg_right hpow_ge (mul_nonneg (by norm_num [cor411Q]) (sq_nonneg R))
        _ ≤ ∫ ω, ‖xBar S (j + 1) ω‖ ^ 2 ∂μ := hind j
    let shiftEmb : ℕ ↪ ℕ := ⟨(· + 1), add_left_injective 1⟩
    have hsub_map : (Finset.range MK).map shiftEmb ⊆ Finset.range (K + 1) := by
      intro r hr
      rcases Finset.mem_map.mp hr with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj ⊢
      change j + 1 < K + 1
      omega
    have hsum_ge : (cor411Q * (1 - cor411Q) / 32) * s * R ^ 2 ≤
        ∑ r ∈ Finset.range (K + 1), ∫ ω, ‖globalGrad homQuadLoss (xBar S r ω)‖ ^ 2 ∂μ := by
      simp_rw [homQuadLoss_globalGrad]
      calc (cor411Q * (1 - cor411Q) / 32) * s * R ^ 2
          = (s / 8) * ((cor411Q * (1 - cor411Q) / 4) * R ^ 2) := by ring
        _ ≤ (MK : ℝ) * ((cor411Q * (1 - cor411Q) / 4) * R ^ 2) :=
            mul_le_mul_of_nonneg_right hMK_ge (mul_nonneg (by norm_num [cor411Q]) (sq_nonneg R))
        _ = ∑ _ ∈ Finset.range MK, (cor411Q * (1 - cor411Q) / 4) * R ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range MK, ∫ ω, ‖xBar S (j + 1) ω‖ ^ 2 ∂μ :=
            Finset.sum_le_sum hterm_ge
        _ = ∑ r ∈ (Finset.range MK).map shiftEmb,
              ∫ ω, ‖xBar S r ω‖ ^ 2 ∂μ :=
            (Finset.sum_map (Finset.range MK) shiftEmb
              (fun r ↦ ∫ ω, ‖xBar S r ω‖ ^ 2 ∂μ)).symm
        _ ≤ ∑ r ∈ Finset.range (K + 1), ∫ ω, ‖xBar S r ω‖ ^ 2 ∂μ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_map fun _ _ _ ↦
              integral_nonneg fun _ ↦ sq_nonneg _
    rw [hr0A_0, (hce R K).1]
    calc (cor411Q * (1 - cor411Q) / 32) * R ^ 2 / s
        = ((K : ℝ) + 1)⁻¹ * ((cor411Q * (1 - cor411Q) / 32) * s * R ^ 2) := by
          rw [← hs_sq]; field_simp [hs_pos.ne']
      _ ≤ ((K : ℝ) + 1)⁻¹ *
            ∑ r ∈ Finset.range (K + 1), ∫ ω, ‖globalGrad homQuadLoss (xBar S r ω)‖ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hK_pos.le)
  have hrefute : ¬ ∃ (K₀ : ℕ) (C_opt C_model C_init C_1 C_2 : ℝ),
      ∀ (R : ℝ) (K : ℕ), K ≥ K₀ →
        ((K : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (K + 1),
            ∫ ω, ‖globalGrad homQuadLoss (xBar (cor411S K R) r ω)‖ ^ 2 ∂μ ≤
          C_opt * (globalF homQuadLoss
              (weightedAvg (phiHat (cor411S 0 R)) (cor411S 0 R).x₀) - FStar homQuadLoss) /
              Real.sqrt ((K : ℝ) + 1) +
            C_model * consensusErrVec (cor411S K R) 0 0 / ((K : ℝ) + 1) +
            C_init * consensusErrVec (cor411S K R) 0 1 / ((K : ℝ) + 1) +
            C_1 * (avgFin (fun i ↦ (cor411S 0 R).σ₀ i ^ 2 * (cor411S K R).p i) +
                5 * avgFin (fun i ↦ homQuadDiv.δ₀ i ^ 2)) /
              Real.sqrt ((K : ℝ) + 1) +
            C_2 * (avgFin (fun i ↦ (cor411S 0 R).σ₀ i ^ 2 * (cor411S K R).p i) +
                5 * avgFin (fun i ↦ homQuadDiv.δ₀ i ^ 2)) /
              ((K : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
    rintro ⟨K₀, C_opt, C_model, C_init, C_1, C_2, hbound⟩
    set α : ℝ := rho0A (cor411S 0 0) / 32
    have hα_pos : 0 < α := div_pos hr0A_pos (by norm_num)
    set M_init : ℝ := max 1 (C_model + 4 * C_init)
    have hM_pos : 0 < M_init := zero_lt_one.trans_le (le_max_left _ _)
    set K : ℕ := max K₀ (max 63 (Nat.ceil ((2 * M_init / α) ^ 2)))
    have hK0 : K₀ ≤ K := le_max_left _ _
    have hK63 : 63 ≤ K := (le_max_left 63 _).trans (le_max_right K₀ _)
    have hK_ceil : Nat.ceil ((2 * M_init / α) ^ 2) ≤ K :=
      (le_max_right 63 _).trans (le_max_right K₀ _)
    set s : ℝ := Real.sqrt ((K : ℝ) + 1)
    have hK_pos : 0 < (K : ℝ) + 1 := by positivity
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hK_pos
    have hs_sq : s ^ 2 = (K : ℝ) + 1 := Real.sq_sqrt hK_pos.le
    have hs_ge : 2 * M_init / α ≤ s := by
      have h1 : (2 * M_init / α) ^ 2 ≤ (Nat.ceil ((2 * M_init / α) ^ 2) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil ((2 * M_init / α) ^ 2) : ℝ) ≤ (K : ℝ) + 1 := by
        have hk : (Nat.ceil ((2 * M_init / α) ^ 2) : ℝ) ≤ K := by exact_mod_cast hK_ceil
        linarith
      exact (Real.le_sqrt (by positivity) hK_pos.le).mpr (h1.trans h2)
    have hinit_small : (C_model + 4 * C_init) / ((K : ℝ) + 1) ≤ (α / 2) / s := by
      have hle_M : C_model + 4 * C_init ≤ M_init := le_max_right _ _
      have hM_le : M_init ≤ (α / 2) * s := by
        have := (div_le_iff₀ hα_pos).mp hs_ge
        linarith
      calc (C_model + 4 * C_init) / ((K : ℝ) + 1)
          ≤ ((α / 2) * s) / s ^ 2 := by
            rw [hs_sq]
            exact div_le_div_of_nonneg_right (hle_M.trans hM_le) hK_pos.le
        _ = (α / 2) / s := by field_simp [hs_pos.ne']
    let noiseConst : ℝ :=
      C_1 * (avgFin (fun i ↦ (cor411S 0 0).σ₀ i ^ 2 * (cor411S K 0).p i) +
          5 * avgFin (fun i ↦ homQuadDiv.δ₀ i ^ 2)) / s +
        C_2 * (avgFin (fun i ↦ (cor411S 0 0).σ₀ i ^ 2 * (cor411S K 0).p i) +
          5 * avgFin (fun i ↦ homQuadDiv.δ₀ i ^ 2)) / ((K : ℝ) + 1) ^ ((3 : ℝ) / 2)
    set R : ℝ := 1 + Real.sqrt (max 0 (2 * s * (noiseConst + 1) / α))
    have hR_sq : 2 * s * (noiseConst + 1) / α < R ^ 2 := by
      have hrt_nn := Real.sqrt_nonneg (max 0 (2 * s * (noiseConst + 1) / α))
      have hmax_le : 2 * s * (noiseConst + 1) / α ≤
          Real.sqrt (max 0 (2 * s * (noiseConst + 1) / α)) ^ 2 := by
        rw [Real.sq_sqrt (le_max_left _ _)]
        exact le_max_right _ _
      nlinarith
    have hnoise_eq : ∀ r0 : ℝ,
        C_1 * (avgFin (fun i ↦ (cor411S 0 r0).σ₀ i ^ 2 * (cor411S K r0).p i) +
            5 * avgFin (fun i ↦ homQuadDiv.δ₀ i ^ 2)) / s +
          C_2 * (avgFin (fun i ↦ (cor411S 0 r0).σ₀ i ^ 2 * (cor411S K r0).p i) +
            5 * avgFin (fun i ↦ homQuadDiv.δ₀ i ^ 2)) / ((K : ℝ) + 1) ^ ((3 : ℝ) / 2) =
        noiseConst := fun _ ↦ rfl
    have hub := hbound R K hK0
    have hlb_R := hlb R hK63
    rw [hopt_zero R, mul_zero, zero_div, zero_add, (hce R K).1, (hce R K).2] at hub
    rw [(hce R K).1] at hlb_R
    have hub' : ((K : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (K + 1),
          ∫ ω, ‖globalGrad homQuadLoss (xBar (cor411S K R) r ω)‖ ^ 2 ∂μ ≤
        ((C_model + 4 * C_init) / ((K : ℝ) + 1)) * R ^ 2 + noiseConst := by
      have heq := hnoise_eq R
      dsimp only [s] at heq
      have hring : C_model * R ^ 2 / ((K : ℝ) + 1) + C_init * (4 * R ^ 2) / ((K : ℝ) + 1) =
          ((C_model + 4 * C_init) / ((K : ℝ) + 1)) * R ^ 2 := by ring
      linarith [hub, heq, hring]
    have hstep_ub : ((C_model + 4 * C_init) / ((K : ℝ) + 1)) * R ^ 2 + noiseConst ≤
        ((α / 2) / s) * R ^ 2 + noiseConst := by
      gcongr
    have hgt : ((α / 2) / s) * R ^ 2 + noiseConst < α * R ^ 2 / s := by
      have h1 : 2 * s * (noiseConst + 1) < R ^ 2 * α := (div_lt_iff₀ hα_pos).mp hR_sq
      have h2 : noiseConst < (α / 2) * R ^ 2 / s := by
        rw [lt_div_iff₀ hs_pos]
        nlinarith [hs_pos]
      linarith [show α * R ^ 2 / s - ((α / 2) / s) * R ^ 2 = (α / 2) * R ^ 2 / s by ring]
    have hlb_R' : α * R ^ 2 / s ≤ ((K : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (K + 1),
        ∫ ω, ‖globalGrad homQuadLoss (xBar (cor411S K R) r ω)‖ ^ 2 ∂μ := hlb_R
    linarith
  exact ⟨hbdd, hc0_pos, hr0A_pos, hrtA_0, hrtB_0, hrHat_all, hη_all, hopt_zero, hce,
    fun R _ hK ↦ hlb R hK, hrefute⟩

end ErratumCor411

end

end Papers.arxiv_2602_00791

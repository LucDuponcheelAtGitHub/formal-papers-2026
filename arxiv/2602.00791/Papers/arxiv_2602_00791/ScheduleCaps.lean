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

public import Papers.arxiv_2602_00791.ConvergenceCoeffs

/-!
# Horizon-Uniform Schedule Caps for `Spod-GT` (`Corollary 4.11`)

Uniform horizon-independent upper bounds on learning-rate thresholds and convergence coefficients
for the horizon-indexed schedule family of `Corollary 4.11` (`arXiv:2602.00791v1`).

## Main declarations

* `schedLrBoundSharpMin`, `schedQuadMax`, `schedConvInitModelLinNumMax`, `schedConvInitGTNumMax`,
  `schedConvSqNumMax`, `schedConvConstNumMax`: horizon-uniform scalar upper bounds depending only
  on `S 0`.
* `sched_lrBound_pos_and_le`, `sched_coeffs_pos_and_le`: positivity and uniform monotonicity
  bounds for any process `SK` sharing `(D, σ₁, pHat)` with `S₀` and satisfying `1 / 2 ≤ p`.

## Source correspondence

Supports the horizon-uniform coefficient estimates in the proof of `Corollary 4.11` in
`example_paper.tex`.

## Formalization Notes

* Uses repaired `LossDescentConstraints` (`quadLossCoeffSharp`) and `ConvergenceCoeffs`
  (`convInitModelLinNum`, `convInitGTNum`, `convSqNum`, `convConstNum`). See
  `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section UniformScheduleCaps

/-- Uniform upper bound on `κ₁(S_K)` across horizons. -/
@[expose]
def schedKappa1Max {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} (S₀ : SpodGTProcess P M μ₀) : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ (1 / phiHat S₀ i) *
    (2 * S₀.σ₁ i ^ 2 * globalLip P ^ 2 + 3 * P.L i ^ 2)

/-- Uniform upper bound on `κ₄'(S_K)` across horizons. -/
@[expose]
def schedKappa4SharpMax {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} (S₀ : SpodGTProcess P M μ₀) : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  2 * Finset.univ.sup' Finset.univ_nonempty fun i ↦ (1 / phiHat S₀ i) *
    (2 * S₀.σ₁ i ^ 2 * globalLip P ^ 2 + 5 * P.L i ^ 2)

/-- Uniform upper bound on `κ₅'(S_K)` across horizons. -/
@[expose]
def schedKappa5SharpMax {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} (S₀ : SpodGTProcess P M μ₀) : ℝ :=
  4 * avgFin (fun i ↦ S₀.σ₁ i ^ 2) * globalLip P ^ 2 + 10 * avgFin (fun i ↦ P.L i ^ 2)

/-- Uniform positive lower bound on `κ₅'(S_K)` when `1 / 2 ≤ p_i`. -/
@[expose]
def schedKappa5SharpMin {m n : ℕ} (P : DecentralizedLoss m n) : ℝ :=
  5 * avgFin (fun i ↦ P.L i ^ 2)

/-- Uniform upper bound on `avgMixed1(G, S_K)` across horizons. -/
@[expose]
def schedAvgMixed1Max {m n : ℕ} {P : DecentralizedLoss m n} (G : GradDiversity P)
    {M : MixingGraph m} {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}
    (S₀ : SpodGTProcess P M μ₀) : ℝ :=
  2 * avgFin (fun i ↦ S₀.σ₁ i ^ 2) + 5 * avgFin (fun i ↦ G.δ₁ i ^ 2)

/-- Uniform upper bound on `κ₂(G, S_K)` across horizons. -/
@[expose]
def schedKappa2Max {m n : ℕ} {P : DecentralizedLoss m n} (G : GradDiversity P)
    {M : MixingGraph m} {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}
    (S₀ : SpodGTProcess P M μ₀) : ℝ :=
  2 * avgFin (fun i ↦ S₀.σ₁ i ^ 2) + 3 * avgFin (fun i ↦ G.δ₁ i ^ 2) + 3

/-- Uniform upper bound on the `d₂₁` off-diagonal numerator across horizons. -/
@[expose]
def schedD21Max {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} (S₀ : SpodGTProcess P M μ₀)
    (R_B : Matrix.DirectedRouting M.B) : ℝ :=
  kappa7Sharp S₀ R_B *
    (2 * schedKappa4SharpMax S₀ + (m : ℝ) * schedKappa5SharpMax S₀ * rho0A S₀) +
    cB0 S₀ R_B * (m : ℝ) * schedKappa1Max S₀

/-- Uniform positive lower bound on `lrBoundSharp(S_K)` across horizons. -/
@[expose]
def schedLrBoundSharpMin {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} (S₀ : SpodGTProcess P M μ₀)
    (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B) : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  (1 / (2 * Real.sqrt (kappa3 S₀))) * min
    (min
      ((1 / (2 * Real.sqrt 2)) *
        ((1 - rhoTildeA S₀ R_A) / Real.sqrt (1 + rhoTildeA S₀ R_A)) *
        Real.sqrt ((1 - rhoTildeB S₀ R_B) / schedD21Max S₀ R_B))
      (Real.sqrt (1 - rhoTildeA S₀ R_A) / Real.sqrt (schedKappa5SharpMax S₀)))
    ((1 / (2 * Real.sqrt ((m : ℝ) * ((Matrix.minVecEntry (piHat S₀))⁻¹ + (m : ℝ))))) *
      ((1 - rhoTildeB S₀ R_B) / Real.sqrt (1 + rhoTildeB S₀ R_B)) *
      (1 / Real.sqrt (schedKappa5SharpMax S₀)))

/-- Uniform upper bound on `lrBoundSharp(S_K) / √2` when `1 / 2 ≤ p_i`. -/
@[expose]
def schedH0Max {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} (S₀ : SpodGTProcess P M μ₀)
    (R_A : Matrix.DirectedRouting M.A) : ℝ :=
  (1 / (2 * Real.sqrt (kappa3 S₀))) *
    (Real.sqrt (1 - rhoTildeA S₀ R_A) / Real.sqrt (schedKappa5SharpMin P)) / Real.sqrt 2

/-- Uniform upper bound on the linear step-size slope in `ψ₀₁'`. -/
@[expose]
def schedC01LinMax {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} (S₀ : SpodGTProcess P M μ₀)
    (R_A : Matrix.DirectedRouting M.A) : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  (1 + 3 * rho0B S₀) / 2 * schedKappa1Max S₀ * Matrix.maxVecEntry (phiHat S₀) +
    (globalLip P / 2) * (m : ℝ) * schedKappa1Max S₀ * kappa3 S₀ * schedH0Max S₀ R_A

/-- Uniform upper bound on `ψ₀₁'(S_K)`. -/
@[expose]
def schedPsi01CapMax {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} (S₀ : SpodGTProcess P M μ₀)
    (R_A : Matrix.DirectedRouting M.A) : ℝ :=
  (globalLip P / 2) * rho0A S₀ + schedC01LinMax S₀ R_A * schedH0Max S₀ R_A

/-- Uniform upper bound on the linear step-size slope in `ψ₀₂'`. -/
@[expose]
def schedC02LinMax {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} (S₀ : SpodGTProcess P M μ₀)
    (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B) : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  3 * Matrix.maxVecEntry (phiHat S₀) * rhoTildeB S₀ R_B / (2 * (m : ℝ)) +
    (globalLip P / 2) * kappa3 S₀ * schedH0Max S₀ R_A

/-- Uniform upper bound on `quadLossCoeffSharp(G, S_K)`. -/
@[expose]
def schedQuadMax {m n : ℕ} {P : DecentralizedLoss m n} (G : GradDiversity P)
    {M : MixingGraph m} {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}
    (S₀ : SpodGTProcess P M μ₀) (R_A : Matrix.DirectedRouting M.A)
    (R_B : Matrix.DirectedRouting M.B) : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  let r00 := 8 / (1 - rhoTildeA S₀ R_A)
  let r11 := 16 / (1 - rhoTildeB S₀ R_B)
  let r10 := 64 * schedD21Max S₀ R_B / ((1 - rhoTildeA S₀ R_A) * (1 - rhoTildeB S₀ R_B))
  let r01c := 64 * kappa6 S₀ R_A * kappa3 S₀ / ((1 - rhoTildeA S₀ R_A) * (1 - rhoTildeB S₀ R_B))
  let g1c := (m : ℝ) ^ 2 * schedKappa2Max G S₀ * kappa6 S₀ R_A * kappa3 S₀
  let g2Eta := kappa7Sharp S₀ R_B * schedKappa4SharpMax S₀ * g1c +
    (m : ℝ) * kappa7Sharp S₀ R_B * schedKappa5SharpMax S₀ * kappa3 S₀ * schedKappa2Max G S₀
  let g2Cap := 4 * (m : ℝ) * kappa7Sharp S₀ R_B * schedAvgMixed1Max G S₀ +
    cB0 S₀ R_B * (m : ℝ) ^ 2 * schedKappa2Max G S₀ + g2Eta * schedH0Max S₀ R_A ^ 2
  let c02 := 3 * Matrix.maxVecEntry (phiHat S₀) * rhoTildeB S₀ R_B / (2 * (m : ℝ))
  (globalLip P / 2) * (m : ℝ) ^ 2 * schedKappa2Max G S₀ * kappa3 S₀ +
    schedPsi01CapMax S₀ R_A * r00 * g1c +
    (schedC02LinMax S₀ R_A R_B * schedH0Max S₀ R_A) * r10 * g1c +
    schedPsi01CapMax S₀ R_A * r01c * g2Cap +
    c02 * schedH0Max S₀ R_A * r11 * g2Eta +
    (globalLip P / 2) * kappa3 S₀ * r11 * g2Cap

/-- Uniform upper bound on `convInitModelLinNum(S_K)`. -/
@[expose]
def schedConvInitModelLinNumMax {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} (S₀ : SpodGTProcess P M μ₀)
    (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B) : ℝ :=
  let r00 := 8 / (1 - rhoTildeA S₀ R_A)
  let r10 := 64 * schedD21Max S₀ R_B / ((1 - rhoTildeA S₀ R_A) * (1 - rhoTildeB S₀ R_B))
  schedC01LinMax S₀ R_A * r00 + schedC02LinMax S₀ R_A R_B * r10

/-- Uniform upper bound on `convInitGTNum(S_K)`. -/
@[expose]
def schedConvInitGTNumMax {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} (S₀ : SpodGTProcess P M μ₀)
    (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B) : ℝ :=
  let r11 := 16 / (1 - rhoTildeB S₀ R_B)
  let r01c := 64 * kappa6 S₀ R_A * kappa3 S₀ / ((1 - rhoTildeA S₀ R_A) * (1 - rhoTildeB S₀ R_B))
  schedPsi01CapMax S₀ R_A * r01c * schedH0Max S₀ R_A + schedC02LinMax S₀ R_A R_B * r11

/-- Uniform upper bound on `convSqNum(S_K)`. -/
@[expose]
def schedConvSqNumMax {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} (S₀ : SpodGTProcess P M μ₀)
    (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B) : ℝ :=
  let r00 := 8 / (1 - rhoTildeA S₀ R_A)
  let r11 := 16 / (1 - rhoTildeB S₀ R_B)
  let r10 := 64 * schedD21Max S₀ R_B / ((1 - rhoTildeA S₀ R_A) * (1 - rhoTildeB S₀ R_B))
  let r01c := 64 * kappa6 S₀ R_A * kappa3 S₀ / ((1 - rhoTildeA S₀ R_A) * (1 - rhoTildeB S₀ R_B))
  let om1c := (m : ℝ) ^ 2 * kappa6 S₀ R_A * kappa3 S₀
  let om2Eta := kappa7Sharp S₀ R_B * schedKappa4SharpMax S₀ * om1c +
    (m : ℝ) * kappa7Sharp S₀ R_B * schedKappa5SharpMax S₀ * kappa3 S₀
  schedC01LinMax S₀ R_A * r00 * om1c + schedC02LinMax S₀ R_A R_B * r10 * om1c +
    schedPsi01CapMax S₀ R_A * r01c * om2Eta * schedH0Max S₀ R_A +
    schedC02LinMax S₀ R_A R_B * r11 * om2Eta

/-- Uniform upper bound on `convConstNum(S_K)`. -/
@[expose]
def schedConvConstNumMax {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} (S₀ : SpodGTProcess P M μ₀)
    (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B) : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  let r00 := 8 / (1 - rhoTildeA S₀ R_A)
  let r11 := 16 / (1 - rhoTildeB S₀ R_B)
  let r01c := 64 * kappa6 S₀ R_A * kappa3 S₀ / ((1 - rhoTildeA S₀ R_A) * (1 - rhoTildeB S₀ R_B))
  let om1c := (m : ℝ) ^ 2 * kappa6 S₀ R_A * kappa3 S₀
  let om2Const := 4 * (m : ℝ) * kappa7Sharp S₀ R_B + cB0 S₀ R_B * (m : ℝ) ^ 2
  (globalLip P / 2) * rho0A S₀ * r00 * om1c * schedH0Max S₀ R_A +
    schedPsi01CapMax S₀ R_A * r01c * om2Const * schedH0Max S₀ R_A +
    schedC02LinMax S₀ R_A R_B * r11 * om2Const +
    (m : ℝ) / 2 * (1 + 3 * rho0B S₀) * Matrix.maxVecEntry (phiHat S₀) +
    (globalLip P / 2) * (m : ℝ) ^ 2 * kappa3 S₀ * schedH0Max S₀ R_A

private lemma sched_sigmaVar_le {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
    {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {μ₀ : Measure Ω₀} {μ₁ : Measure Ω₁} (S₀ : SpodGTProcess P M μ₀)
    (SK : SpodGTProcess P M μ₁) (hσ₁ : ∀ i, SK.σ₁ i = S₀.σ₁ i) (i : Fin m) :
    (1 - (SK.B i : ℝ) / SK.D i) * SK.σ₁ i ^ 2 / SK.B i ≤ S₀.σ₁ i ^ 2 := by
  calc (1 - (SK.B i : ℝ) / SK.D i) * SK.σ₁ i ^ 2 / SK.B i
      = ((SK.B i : ℝ)⁻¹ * (1 - (SK.B i : ℝ) / SK.D i)) * S₀.σ₁ i ^ 2 := by
        rw [hσ₁ i]; ring
    _ ≤ 1 * S₀.σ₁ i ^ 2 :=
        mul_le_mul_of_nonneg_right (batch_var_coeff_le_one SK i) (sq_nonneg _)
    _ = S₀.σ₁ i ^ 2 := one_mul _

/-- Uniform positivity and monotonicity bounds for client-averaged `κ` scalars. -/
lemma sched_kappa_bounds {m n : ℕ} {P : DecentralizedLoss m n} (G : GradDiversity P)
    {M : MixingGraph m} {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {μ₀ : Measure Ω₀} {μ₁ : Measure Ω₁} (S₀ : SpodGTProcess P M μ₀)
    (SK : SpodGTProcess P M μ₁) (hpHat : ∀ i j, SK.pHat i j = S₀.pHat i j)
    (hσ₁ : ∀ i, SK.σ₁ i = S₀.σ₁ i) :
    0 < schedKappa1Max S₀ ∧ 0 < schedKappa4SharpMax S₀ ∧ 0 < schedKappa5SharpMax S₀ ∧
      0 < schedKappa5SharpMin P ∧ 0 ≤ schedAvgMixed1Max G S₀ ∧ 0 < schedKappa2Max G S₀ ∧
      kappa1 SK ≤ schedKappa1Max S₀ ∧ kappa4Sharp SK ≤ schedKappa4SharpMax S₀ ∧
      kappa5Sharp SK ≤ schedKappa5SharpMax S₀ ∧ avgSigma1Sq SK ≤ avgFin (fun i ↦ S₀.σ₁ i ^ 2) ∧
      avgDelta1Sq G SK ≤ avgFin (fun i ↦ G.δ₁ i ^ 2) ∧
      avgMixed1 G SK ≤ schedAvgMixed1Max G S₀ ∧ kappa2 G SK ≤ schedKappa2Max G S₀ := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  have hL := globalLip_pos (by have hm := M.hm; omega) P
  have ⟨hphi_eq, _⟩ := statVecs_eq_of_pHat_eq SK S₀ hpHat
  have hk1 : kappa1 SK ≤ schedKappa1Max S₀ := by
    rw [kappa1_def, schedKappa1Max]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hp0 := (SK.p_pos i).le
    have hphi0 := phiHat_pos S₀ i
    have hp_div : SK.p i / phiHat SK i ≤ 1 / phiHat S₀ i := by
      rw [hphi_eq]; exact div_le_div_of_nonneg_right (SK.p_le_one i) hphi0.le
    have h1BD := one_sub_batch_ratio_nonneg SK i
    have hBD := sched_sigmaVar_le S₀ SK hσ₁ i
    have hterm : (SK.p i / phiHat SK i) *
          (2 * ((1 - (SK.B i : ℝ) / SK.D i) * SK.σ₁ i ^ 2 / SK.B i) * globalLip P ^ 2 +
            3 * P.L i ^ 2) ≤
        (1 / phiHat S₀ i) * (2 * S₀.σ₁ i ^ 2 * globalLip P ^ 2 + 3 * P.L i ^ 2) := by
      refine mul_le_mul hp_div ?_ (by positivity) (by positivity)
      gcongr
    exact hterm.trans (Finset.le_sup' (f := fun j ↦ (1 / phiHat S₀ j) *
      (2 * S₀.σ₁ j ^ 2 * globalLip P ^ 2 + 3 * P.L j ^ 2)) (Finset.mem_univ i))
  have hk4s : kappa4Sharp SK ≤ schedKappa4SharpMax S₀ := by
    rw [kappa4Sharp_def, kappa4_def, schedKappa4SharpMax]
    refine mul_le_mul_of_nonneg_left (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
      zero_le_two
    have hp0 := (SK.p_pos i).le
    have hphi0 := phiHat_pos S₀ i
    have hp_div : SK.p i / phiHat SK i ≤ 1 / phiHat S₀ i := by
      rw [hphi_eq]; exact div_le_div_of_nonneg_right (SK.p_le_one i) hphi0.le
    have h1BD := one_sub_batch_ratio_nonneg SK i
    have hBD := sched_sigmaVar_le S₀ SK hσ₁ i
    have hterm : (SK.p i / phiHat SK i) *
          (2 * ((1 - (SK.B i : ℝ) / SK.D i) * SK.σ₁ i ^ 2 / SK.B i) * globalLip P ^ 2 +
            5 * P.L i ^ 2) ≤
        (1 / phiHat S₀ i) * (2 * S₀.σ₁ i ^ 2 * globalLip P ^ 2 + 5 * P.L i ^ 2) := by
      refine mul_le_mul hp_div ?_ (by positivity) (by positivity)
      gcongr
    exact hterm.trans (Finset.le_sup' (f := fun j ↦ (1 / phiHat S₀ j) *
      (2 * S₀.σ₁ j ^ 2 * globalLip P ^ 2 + 5 * P.L j ^ 2)) (Finset.mem_univ i))
  have hk5s : kappa5Sharp SK ≤ schedKappa5SharpMax S₀ := by
    rw [kappa5Sharp_def, schedKappa5SharpMax]
    have h1 : avgFin (fun i ↦ SK.p i * SK.σ₁ i ^ 2 * (SK.B i : ℝ)⁻¹ *
          (1 - (SK.B i : ℝ) / SK.D i)) ≤ avgFin (fun i ↦ S₀.σ₁ i ^ 2) :=
      avgFin_le_of_le fun i ↦ by
        have hp0 := (SK.p_pos i).le
        have hBD := one_sub_batch_ratio_nonneg SK i
        calc SK.p i * SK.σ₁ i ^ 2 * (SK.B i : ℝ)⁻¹ * (1 - (SK.B i : ℝ) / SK.D i)
            = SK.p i * ((1 - (SK.B i : ℝ) / SK.D i) * SK.σ₁ i ^ 2 / SK.B i) := by ring
          _ ≤ 1 * ((1 - (SK.B i : ℝ) / SK.D i) * SK.σ₁ i ^ 2 / SK.B i) :=
              mul_le_mul_of_nonneg_right (SK.p_le_one i) (by positivity)
          _ ≤ S₀.σ₁ i ^ 2 := by rw [one_mul]; exact sched_sigmaVar_le S₀ SK hσ₁ i
    have h2 : avgFin (fun i ↦ SK.p i * P.L i ^ 2) ≤ avgFin (fun i ↦ P.L i ^ 2) :=
      avgFin_le_of_le fun i ↦ mul_le_of_le_one_left (sq_nonneg _) (SK.p_le_one i)
    gcongr
  have hsig : avgSigma1Sq SK ≤ avgFin (fun i ↦ S₀.σ₁ i ^ 2) := by
    rw [avgSigma1Sq_def]
    refine avgFin_le_of_le fun i ↦ ?_
    have hp0 := (SK.p_pos i).le
    have hBD := one_sub_batch_ratio_nonneg SK i
    calc SK.σ₁ i ^ 2 * SK.p i * (SK.B i : ℝ)⁻¹ * (1 - (SK.B i : ℝ) / SK.D i)
        = SK.p i * ((1 - (SK.B i : ℝ) / SK.D i) * SK.σ₁ i ^ 2 / SK.B i) := by ring
      _ ≤ 1 * ((1 - (SK.B i : ℝ) / SK.D i) * SK.σ₁ i ^ 2 / SK.B i) :=
          mul_le_mul_of_nonneg_right (SK.p_le_one i) (by positivity)
      _ ≤ S₀.σ₁ i ^ 2 := by rw [one_mul]; exact sched_sigmaVar_le S₀ SK hσ₁ i
  have hdel : avgDelta1Sq G SK ≤ avgFin (fun i ↦ G.δ₁ i ^ 2) := by
    rw [avgDelta1Sq_def]
    refine avgFin_le_of_le fun i ↦
      mul_le_of_le_one_left (sq_nonneg _) (by linarith only [(SK.p_pos i).le])
  have hmix : avgMixed1 G SK ≤ schedAvgMixed1Max G S₀ := by
    rw [schedAvgMixed1Max]
    exact (avgMixed1_le G SK).trans (by gcongr)
  have hk2 : kappa2 G SK ≤ schedKappa2Max G S₀ := by
    rw [kappa2_def, schedKappa2Max]; linarith only [hsig, hdel]
  have hk5Min_pos : 0 < schedKappa5SharpMin P := by
    rw [schedKappa5SharpMin, avgFin_def]
    exact mul_pos (by norm_num) (mul_pos (inv_pos.mpr hm0)
      (Finset.sum_pos (fun i _ ↦ pow_pos (P.L_pos i) 2) Finset.univ_nonempty))
  exact ⟨(kappa1_pos SK).trans_le hk1, (kappa4Sharp_pos SK).trans_le hk4s,
    (kappa5Sharp_pos SK).trans_le hk5s, hk5Min_pos, (avgMixed1_nonneg G SK).trans hmix,
    (by linarith only [kappa2_ge_three G SK] : 0 < kappa2 G SK).trans_le hk2,
    hk1, hk4s, hk5s, hsig, hdel, hmix, hk2⟩

/-- Uniform positivity, lower bound on `lrBoundSharp`, and `H₀` upper bound when `1 / 2 ≤ p_i`. -/
lemma sched_lrBound_pos_and_le {m n : ℕ} {P : DecentralizedLoss m n} (G : GradDiversity P)
    {M : MixingGraph m} {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {μ₀ : Measure Ω₀} {μ₁ : Measure Ω₁} (S₀ : SpodGTProcess P M μ₀)
    (SK : SpodGTProcess P M μ₁) (R_A : Matrix.DirectedRouting M.A)
    (R_B : Matrix.DirectedRouting M.B) (hA : rhoTildeA S₀ R_A < 1) (hB : rhoTildeB S₀ R_B < 1)
    (hpHat : ∀ i j, SK.pHat i j = S₀.pHat i j) (hσ₁ : ∀ i, SK.σ₁ i = S₀.σ₁ i) :
    0 < schedD21Max S₀ R_B ∧ 0 < schedLrBoundSharpMin S₀ R_A R_B ∧ 0 < schedH0Max S₀ R_A ∧
      schedLrBoundSharpMin S₀ R_A R_B ≤ lrBoundSharp SK R_A R_B ∧
      ((∀ i, (1 / 2 : ℝ) ≤ SK.p i) →
        lrBoundSharp SK R_A R_B / Real.sqrt 2 ≤ schedH0Max S₀ R_A) := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  obtain ⟨⟨hphi_eq, hpi_eq⟩, hr0A_eq, _, _, _, hrTA_eq, hrTB_eq, hk3_eq, _, hk7s_eq, hcB0_eq, _, _,
      _⟩ := pHat_invariant_scalars R_A R_B SK S₀ hpHat 2 2
  obtain ⟨hk1Max_pos, hk4sMax_pos, hk5sMax_pos, hk5Min_pos, _, _, hk1_le, hk4s_le, hk5s_le, _, _,
      _, _⟩ := sched_kappa_bounds G S₀ SK hpHat hσ₁
  have hk7_0 := kappa7Sharp_pos S₀ R_B hB
  have hr0A_0 := rho0A_nonneg S₀
  have hcB_0 := cB0_nonneg S₀ R_B
  have hd21Max_pos : 0 < schedD21Max S₀ R_B := by rw [schedD21Max]; positivity
  have hrA_0 := rhoTildeA_nonneg S₀ R_A
  have hrB_0 := rhoTildeB_nonneg S₀ R_B
  have hk3_0 := kappa3_pos S₀
  have hpi_0 := Matrix.minVecEntry_pos_of_pos (piHat_pos S₀)
  have hlrMin_pos : 0 < schedLrBoundSharpMin S₀ R_A R_B := by
    rw [schedLrBoundSharpMin]
    refine mul_pos (by positivity) (lt_min (lt_min ?_ ?_) ?_)
    · exact mul_pos (mul_pos (by positivity)
        (div_pos (sub_pos.mpr hA) (Real.sqrt_pos.mpr (by linarith only [hrA_0]))))
        (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hB) hd21Max_pos))
    · exact div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hA)) (Real.sqrt_pos.mpr hk5sMax_pos)
    · exact mul_pos (mul_pos (by positivity)
        (div_pos (sub_pos.mpr hB) (Real.sqrt_pos.mpr (by linarith only [hrB_0]))))
        (one_div_pos.mpr (Real.sqrt_pos.mpr hk5sMax_pos))
  have hH0Max_pos : 0 < schedH0Max S₀ R_A := by
    rw [schedH0Max]
    have h1 := sub_pos.mpr hA
    positivity
  have hlrMin_le : schedLrBoundSharpMin S₀ R_A R_B ≤ lrBoundSharp SK R_A R_B := by
    rw [schedLrBoundSharpMin, lrBoundSharp_def, hk3_eq, hpi_eq, hrTA_eq, hrTB_eq]
    have hd21_le : kappa7Sharp SK R_B *
          (2 * kappa4Sharp SK + (m : ℝ) * kappa5Sharp SK * rho0A SK) +
          cB0 SK R_B * (m : ℝ) * kappa1 SK ≤ schedD21Max S₀ R_B := by
      rw [hk7s_eq, hr0A_eq, hcB0_eq, schedD21Max]; gcongr
    have hd21_pos : 0 < kappa7Sharp SK R_B *
        (2 * kappa4Sharp SK + (m : ℝ) * kappa5Sharp SK * rho0A SK) +
        cB0 SK R_B * (m : ℝ) * kappa1 SK := by
      have := kappa7Sharp_pos SK R_B (by rw [hrTB_eq]; exact hB)
      have := kappa4Sharp_pos SK; have := kappa5Sharp_pos SK
      have := rho0A_nonneg SK; have := cB0_nonneg SK R_B; have := kappa1_pos SK
      positivity
    have hrtB := sub_pos.mpr hB
    have hsk5 := Real.sqrt_pos.mpr (kappa5Sharp_pos SK)
    refine mul_le_mul_of_nonneg_left (min_le_min (min_le_min ?_ ?_) ?_) (by positivity)
    · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_left hrtB.le hd21_pos hd21_le)) ?_
      exact mul_nonneg (by positivity) (div_nonneg (sub_pos.mpr hA).le (Real.sqrt_nonneg _))
    · exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hsk5 (Real.sqrt_le_sqrt hk5s_le)
    · refine mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left zero_le_one hsk5 (Real.sqrt_le_sqrt hk5s_le)) ?_
      exact mul_nonneg (by positivity) (div_nonneg hrtB.le (Real.sqrt_nonneg _))
  have hH0_of_half : (∀ i, (1 / 2 : ℝ) ≤ SK.p i) →
      lrBoundSharp SK R_A R_B / Real.sqrt 2 ≤ schedH0Max S₀ R_A := fun hp_half ↦ by
    have hk5_ge : schedKappa5SharpMin P ≤ kappa5Sharp SK := by
      rw [kappa5Sharp_def, schedKappa5SharpMin]
      have h1 : 0 ≤ 4 * avgFin (fun i ↦ SK.p i * SK.σ₁ i ^ 2 * (SK.B i : ℝ)⁻¹ *
          (1 - (SK.B i : ℝ) / SK.D i)) * globalLip P ^ 2 := by
        refine mul_nonneg (mul_nonneg (by norm_num) (avgFin_nonneg fun i ↦ ?_)) (sq_nonneg _)
        have hBD := one_sub_batch_ratio_nonneg SK i
        have hp0 := (SK.p_pos i).le
        positivity
      have h2 : 5 * avgFin (fun i ↦ P.L i ^ 2) ≤ 10 * avgFin (fun i ↦ SK.p i * P.L i ^ 2) := by
        have havg : (1 / 2 : ℝ) * avgFin (fun i ↦ P.L i ^ 2) ≤
            avgFin (fun i ↦ SK.p i * P.L i ^ 2) := by
          rw [avgFin_def, avgFin_def, mul_left_comm (1 / 2 : ℝ), Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hp_half i) (sq_nonneg _)) (inv_nonneg.mpr hm0.le)
        linarith only [havg]
      linarith only [h1, h2]
    have hlr_le : lrBoundSharp SK R_A R_B ≤
        (1 / (2 * Real.sqrt (kappa3 S₀))) *
          (Real.sqrt (1 - rhoTildeA S₀ R_A) / Real.sqrt (schedKappa5SharpMin P)) := by
      rw [lrBoundSharp_def, hk3_eq, hrTA_eq]
      refine mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _) |>.trans ?_)
        (by positivity)
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hk5Min_pos)
        (Real.sqrt_le_sqrt hk5_ge)
    rw [schedH0Max]
    exact div_le_div_of_nonneg_right hlr_le (Real.sqrt_nonneg _)
  exact ⟨hd21Max_pos, hlrMin_pos, hH0Max_pos, hlrMin_le, hH0_of_half⟩

/-- Uniform positivity and monotonicity bounds for `quadLossCoeffSharp`, `convInitModelLinNum`,
`convInitGTNum`, `convSqNum`, and `convConstNum` when `1 / 2 ≤ p_i`. -/
lemma sched_coeffs_pos_and_le {m n : ℕ} {P : DecentralizedLoss m n} (G : GradDiversity P)
    {M : MixingGraph m} {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {μ₀ : Measure Ω₀} {μ₁ : Measure Ω₁} (S₀ : SpodGTProcess P M μ₀)
    (SK : SpodGTProcess P M μ₁) (R_A : Matrix.DirectedRouting M.A)
    (R_B : Matrix.DirectedRouting M.B) (hA : rhoTildeA S₀ R_A < 1) (hB : rhoTildeB S₀ R_B < 1)
    (hpHat : ∀ i j, SK.pHat i j = S₀.pHat i j) (hσ₁ : ∀ i, SK.σ₁ i = S₀.σ₁ i) :
    0 < schedQuadMax G S₀ R_A R_B ∧ 0 < schedConvInitModelLinNumMax S₀ R_A R_B ∧
      0 < schedConvInitGTNumMax S₀ R_A R_B ∧
      0 ≤ schedConvSqNumMax S₀ R_A R_B ∧ 0 ≤ schedConvConstNumMax S₀ R_A R_B ∧
      ((∀ i, (1 / 2 : ℝ) ≤ SK.p i) →
        quadLossCoeffSharp G SK R_A R_B ≤ schedQuadMax G S₀ R_A R_B ∧
        convInitModelLinNum SK R_A R_B ≤ schedConvInitModelLinNumMax S₀ R_A R_B ∧
        convInitGTNum SK R_A R_B ≤ schedConvInitGTNumMax S₀ R_A R_B ∧
        convSqNum SK R_A R_B ≤ schedConvSqNumMax S₀ R_A R_B ∧
        convConstNum SK R_A R_B ≤ schedConvConstNumMax S₀ R_A R_B) := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  have hL := globalLip_pos (by have hm := M.hm; omega) P
  obtain ⟨⟨hphi_eq, _⟩, hr0A_eq, hr0B_eq, _, _, hrTA_eq, hrTB_eq, hk3_eq, hk6_eq, hk7s_eq, hcB0_eq,
      _, _, _⟩ := pHat_invariant_scalars R_A R_B SK S₀ hpHat 2 2
  obtain ⟨hk1Max_pos, hk4sMax_pos, hk5sMax_pos, _, ham1_nn, hk2Max_pos, hk1_le, hk4s_le, hk5s_le,
      _, _, ham1_le, hk2_le⟩ := sched_kappa_bounds G S₀ SK hpHat hσ₁
  obtain ⟨hd21_pos, _, hH0_pos, _, hH0_of_half⟩ :=
    sched_lrBound_pos_and_le G S₀ SK R_A R_B hA hB hpHat hσ₁
  have hk3_0 := kappa3_pos S₀; have hk6_0 := kappa6_pos S₀ R_A hA
  have hk7_0 := kappa7Sharp_pos S₀ R_B hB; have hr0A_0 := rho0A_nonneg S₀
  have hr0B_0 := rho0B_nonneg S₀; have hrtB_0 := rhoTildeB_nonneg S₀ R_B
  have hcB_0 := cB0_nonneg S₀ R_B; have hphi0 := Matrix.maxVecEntry_pos_of_pos (phiHat_pos S₀)
  have hrA_0 := sub_pos.mpr hA; have hrB_0 := sub_pos.mpr hB
  have hc01L_pos : 0 < schedC01LinMax S₀ R_A := by rw [schedC01LinMax]; positivity
  have hpsi01_pos : 0 < schedPsi01CapMax S₀ R_A := by rw [schedPsi01CapMax]; positivity
  have hc02L_pos : 0 < schedC02LinMax S₀ R_A R_B := by rw [schedC02LinMax]; positivity
  have hquad_pos : 0 < schedQuadMax G S₀ R_A R_B := by
    rw [schedQuadMax]
    refine add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ?_ ?_) ?_) ?_) ?_) ?_ <;> positivity
  have hmod_pos : 0 < schedConvInitModelLinNumMax S₀ R_A R_B := by
    rw [schedConvInitModelLinNumMax]; positivity
  have hinit_pos : 0 < schedConvInitGTNumMax S₀ R_A R_B := by
    rw [schedConvInitGTNumMax]; positivity
  have hsq_nn : 0 ≤ schedConvSqNumMax S₀ R_A R_B := by
    rw [schedConvSqNumMax]; positivity
  have hconst_nn : 0 ≤ schedConvConstNumMax S₀ R_A R_B := by
    rw [schedConvConstNumMax]; positivity
  refine ⟨hquad_pos, hmod_pos, hinit_pos, hsq_nn, hconst_nn, fun hp_half ↦ ?_⟩
  have hH0_le := hH0_of_half hp_half
  have hH0_K_nn : 0 ≤ lrBoundSharp SK R_A R_B / Real.sqrt 2 :=
    div_nonneg (lrBoundSharp_pos SK R_A R_B (by rw [hrTA_eq]; exact hA)
      (by rw [hrTB_eq]; exact hB)).le (Real.sqrt_nonneg _)
  have hk1_K_nn : 0 ≤ kappa1 SK := (kappa1_pos SK).le
  have hk2_K_nn : 0 ≤ kappa2 G SK := by linarith only [kappa2_ge_three G SK]
  have hk4s_K_nn : 0 ≤ kappa4Sharp SK := (kappa4Sharp_pos SK).le
  have hk5s_K_nn : 0 ≤ kappa5Sharp SK := (kappa5Sharp_pos SK).le
  have ham1_K_nn : 0 ≤ avgMixed1 G SK := avgMixed1_nonneg G SK
  have hc01_le : (1 + 3 * rho0B S₀) / 2 * kappa1 SK * Matrix.maxVecEntry (phiHat S₀) +
      (globalLip P / 2) * (m : ℝ) * kappa1 SK * kappa3 S₀ *
        (lrBoundSharp SK R_A R_B / Real.sqrt 2) ≤ schedC01LinMax S₀ R_A := by
    rw [schedC01LinMax]; gcongr
  have hpsi01_le : (1 + 3 * rho0B S₀) / 2 * kappa1 SK * Matrix.maxVecEntry (phiHat S₀) *
        (lrBoundSharp SK R_A R_B / Real.sqrt 2) +
      (globalLip P / 2) * (rho0A S₀ + (m : ℝ) * kappa1 SK * kappa3 S₀ *
        (lrBoundSharp SK R_A R_B / Real.sqrt 2) ^ 2) ≤ schedPsi01CapMax S₀ R_A := by
    calc _ = (globalLip P / 2) * rho0A S₀ +
          ((1 + 3 * rho0B S₀) / 2 * kappa1 SK * Matrix.maxVecEntry (phiHat S₀) +
            (globalLip P / 2) * (m : ℝ) * kappa1 SK * kappa3 S₀ *
              (lrBoundSharp SK R_A R_B / Real.sqrt 2)) *
            (lrBoundSharp SK R_A R_B / Real.sqrt 2) := by ring
      _ ≤ schedPsi01CapMax S₀ R_A := by rw [schedPsi01CapMax]; gcongr
  have hpsi01_alt : (globalLip P / 2) * rho0A S₀ +
      ((1 + 3 * rho0B S₀) / 2 * kappa1 SK * Matrix.maxVecEntry (phiHat S₀) +
        (globalLip P / 2) * (m : ℝ) * kappa1 SK * kappa3 S₀ *
          (lrBoundSharp SK R_A R_B / Real.sqrt 2)) *
        (lrBoundSharp SK R_A R_B / Real.sqrt 2) ≤ schedPsi01CapMax S₀ R_A := by
    rw [schedPsi01CapMax]; gcongr
  have hc02_le : 3 * Matrix.maxVecEntry (phiHat S₀) * rhoTildeB S₀ R_B / (2 * (m : ℝ)) +
      (globalLip P / 2) * kappa3 S₀ * (lrBoundSharp SK R_A R_B / Real.sqrt 2) ≤
      schedC02LinMax S₀ R_A R_B := by rw [schedC02LinMax]; gcongr
  have hpsi02_le : 3 * Matrix.maxVecEntry (phiHat S₀) * rhoTildeB S₀ R_B / (2 * (m : ℝ)) *
        (lrBoundSharp SK R_A R_B / Real.sqrt 2) +
      (globalLip P / 2) * kappa3 S₀ * (lrBoundSharp SK R_A R_B / Real.sqrt 2) ^ 2 ≤
      schedC02LinMax S₀ R_A R_B * schedH0Max S₀ R_A := by
    calc _ = (3 * Matrix.maxVecEntry (phiHat S₀) * rhoTildeB S₀ R_B / (2 * (m : ℝ)) +
          (globalLip P / 2) * kappa3 S₀ * (lrBoundSharp SK R_A R_B / Real.sqrt 2)) *
          (lrBoundSharp SK R_A R_B / Real.sqrt 2) := by ring
      _ ≤ schedC02LinMax S₀ R_A R_B * schedH0Max S₀ R_A := by gcongr
  have hr10_le : 64 * (kappa7Sharp S₀ R_B *
        (2 * kappa4Sharp SK + (m : ℝ) * kappa5Sharp SK * rho0A S₀) +
        cB0 S₀ R_B * (m : ℝ) * kappa1 SK) /
        ((1 - rhoTildeA S₀ R_A) * (1 - rhoTildeB S₀ R_B)) ≤
      64 * schedD21Max S₀ R_B / ((1 - rhoTildeA S₀ R_A) * (1 - rhoTildeB S₀ R_B)) := by
    rw [schedD21Max]; gcongr
  have hg1c_le : (m : ℝ) ^ 2 * kappa2 G SK * kappa6 S₀ R_A * kappa3 S₀ ≤
      (m : ℝ) ^ 2 * schedKappa2Max G S₀ * kappa6 S₀ R_A * kappa3 S₀ := by gcongr
  have hg2Eta_le : kappa7Sharp S₀ R_B * kappa4Sharp SK *
        ((m : ℝ) ^ 2 * kappa2 G SK * kappa6 S₀ R_A * kappa3 S₀) +
        (m : ℝ) * kappa7Sharp S₀ R_B * kappa5Sharp SK * kappa3 S₀ * kappa2 G SK ≤
      kappa7Sharp S₀ R_B * schedKappa4SharpMax S₀ *
        ((m : ℝ) ^ 2 * schedKappa2Max G S₀ * kappa6 S₀ R_A * kappa3 S₀) +
        (m : ℝ) * kappa7Sharp S₀ R_B * schedKappa5SharpMax S₀ * kappa3 S₀ *
          schedKappa2Max G S₀ := by gcongr
  have hg2Cap_le : 4 * (m : ℝ) * kappa7Sharp S₀ R_B * avgMixed1 G SK +
        cB0 S₀ R_B * (m : ℝ) ^ 2 * kappa2 G SK +
        (kappa7Sharp S₀ R_B * kappa4Sharp SK *
          ((m : ℝ) ^ 2 * kappa2 G SK * kappa6 S₀ R_A * kappa3 S₀) +
          (m : ℝ) * kappa7Sharp S₀ R_B * kappa5Sharp SK * kappa3 S₀ * kappa2 G SK) *
          (lrBoundSharp SK R_A R_B / Real.sqrt 2) ^ 2 ≤
      4 * (m : ℝ) * kappa7Sharp S₀ R_B * schedAvgMixed1Max G S₀ +
        cB0 S₀ R_B * (m : ℝ) ^ 2 * schedKappa2Max G S₀ +
        (kappa7Sharp S₀ R_B * schedKappa4SharpMax S₀ *
          ((m : ℝ) ^ 2 * schedKappa2Max G S₀ * kappa6 S₀ R_A * kappa3 S₀) +
          (m : ℝ) * kappa7Sharp S₀ R_B * schedKappa5SharpMax S₀ * kappa3 S₀ *
            schedKappa2Max G S₀) * schedH0Max S₀ R_A ^ 2 := by gcongr
  have hom2Eta_le : kappa7Sharp S₀ R_B * kappa4Sharp SK *
        ((m : ℝ) ^ 2 * kappa6 S₀ R_A * kappa3 S₀) +
        (m : ℝ) * kappa7Sharp S₀ R_B * kappa5Sharp SK * kappa3 S₀ ≤
      kappa7Sharp S₀ R_B * schedKappa4SharpMax S₀ *
        ((m : ℝ) ^ 2 * kappa6 S₀ R_A * kappa3 S₀) +
        (m : ℝ) * kappa7Sharp S₀ R_B * schedKappa5SharpMax S₀ * kappa3 S₀ := by gcongr
  have hnn_g1 : 0 ≤ (m : ℝ) ^ 2 * kappa2 G SK * kappa6 S₀ R_A * kappa3 S₀ := by positivity
  have hnn_g2E : 0 ≤ kappa7Sharp S₀ R_B * kappa4Sharp SK *
      ((m : ℝ) ^ 2 * kappa2 G SK * kappa6 S₀ R_A * kappa3 S₀) +
      (m : ℝ) * kappa7Sharp S₀ R_B * kappa5Sharp SK * kappa3 S₀ * kappa2 G SK := by positivity
  have hnn_g2C : 0 ≤ 4 * (m : ℝ) * kappa7Sharp S₀ R_B * avgMixed1 G SK +
      cB0 S₀ R_B * (m : ℝ) ^ 2 * kappa2 G SK +
      (kappa7Sharp S₀ R_B * kappa4Sharp SK *
        ((m : ℝ) ^ 2 * kappa2 G SK * kappa6 S₀ R_A * kappa3 S₀) +
        (m : ℝ) * kappa7Sharp S₀ R_B * kappa5Sharp SK * kappa3 S₀ * kappa2 G SK) *
        (lrBoundSharp SK R_A R_B / Real.sqrt 2) ^ 2 := by positivity
  have hnn_r10 : 0 ≤ 64 * (kappa7Sharp S₀ R_B *
      (2 * kappa4Sharp SK + (m : ℝ) * kappa5Sharp SK * rho0A S₀) +
      cB0 S₀ R_B * (m : ℝ) * kappa1 SK) /
      ((1 - rhoTildeA S₀ R_A) * (1 - rhoTildeB S₀ R_B)) := by positivity
  have hnn_p1 : 0 ≤ (globalLip P / 2) * rho0A S₀ +
      ((1 + 3 * rho0B S₀) / 2 * kappa1 SK * Matrix.maxVecEntry (phiHat S₀) +
        (globalLip P / 2) * (m : ℝ) * kappa1 SK * kappa3 S₀ *
          (lrBoundSharp SK R_A R_B / Real.sqrt 2)) *
        (lrBoundSharp SK R_A R_B / Real.sqrt 2) := by positivity
  have hnn_c2 : 0 ≤ 3 * Matrix.maxVecEntry (phiHat S₀) * rhoTildeB S₀ R_B / (2 * (m : ℝ)) +
      (globalLip P / 2) * kappa3 S₀ * (lrBoundSharp SK R_A R_B / Real.sqrt 2) := by positivity
  have hquad : quadLossCoeffSharp G SK R_A R_B ≤ schedQuadMax G S₀ R_A R_B := by
    rw [quadLossCoeffSharp_def, hphi_eq, hr0A_eq, hr0B_eq, hk3_eq, hrTA_eq, hrTB_eq, hk6_eq,
      hk7s_eq, hcB0_eq, schedQuadMax]
    dsimp only
    refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) ?_
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2_le (by positivity)) hk3_0.le
    · exact mul_le_mul (mul_le_mul_of_nonneg_right hpsi01_le (by positivity)) hg1c_le hnn_g1
        (by positivity)
    · exact mul_le_mul (mul_le_mul hpsi02_le hr10_le hnn_r10 (by positivity)) hg1c_le hnn_g1
        (by positivity)
    · exact mul_le_mul (mul_le_mul_of_nonneg_right hpsi01_le (by positivity)) hg2Cap_le hnn_g2C
        (by positivity)
    · exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH0_le
        (by positivity)) (by positivity)) hg2Eta_le hnn_g2E (by positivity)
    · exact mul_le_mul_of_nonneg_left hg2Cap_le (by positivity)
  have hmod : convInitModelLinNum SK R_A R_B ≤ schedConvInitModelLinNumMax S₀ R_A R_B := by
    rw [convInitModelLinNum_def, hphi_eq, hr0A_eq, hr0B_eq, hk3_eq, hrTA_eq, hrTB_eq, hk7s_eq,
      hcB0_eq, schedConvInitModelLinNumMax]
    dsimp only
    exact add_le_add (mul_le_mul_of_nonneg_right hc01_le (by positivity))
      (mul_le_mul hc02_le hr10_le hnn_r10 (by positivity))
  have hinit : convInitGTNum SK R_A R_B ≤ schedConvInitGTNumMax S₀ R_A R_B := by
    rw [convInitGTNum_def, hphi_eq, hr0A_eq, hr0B_eq, hk3_eq, hrTB_eq, hk6_eq, hrTA_eq,
      schedConvInitGTNumMax]
    dsimp only
    gcongr
  have hsq : convSqNum SK R_A R_B ≤ schedConvSqNumMax S₀ R_A R_B := by
    rw [convSqNum_def, hphi_eq, hr0A_eq, hr0B_eq, hk3_eq, hrTA_eq, hrTB_eq, hk6_eq, hk7s_eq,
      hcB0_eq, schedConvSqNumMax]
    dsimp only
    have hnn_c1 : 0 ≤ (1 + 3 * rho0B S₀) / 2 * kappa1 SK * Matrix.maxVecEntry (phiHat S₀) +
        (globalLip P / 2) * (m : ℝ) * kappa1 SK * kappa3 S₀ *
          (lrBoundSharp SK R_A R_B / Real.sqrt 2) := by positivity
    have hnn_om2 : 0 ≤ kappa7Sharp S₀ R_B * kappa4Sharp SK *
        ((m : ℝ) ^ 2 * kappa6 S₀ R_A * kappa3 S₀) +
        (m : ℝ) * kappa7Sharp S₀ R_B * kappa5Sharp SK * kappa3 S₀ := by positivity
    gcongr
  have hconst : convConstNum SK R_A R_B ≤ schedConvConstNumMax S₀ R_A R_B := by
    rw [convConstNum_def, hphi_eq, hr0A_eq, hr0B_eq, hk3_eq, hrTA_eq, hrTB_eq, hk6_eq, hk7s_eq,
      hcB0_eq, schedConvConstNumMax]
    dsimp only
    gcongr
  exact ⟨hquad, hmod, hinit, hsq, hconst⟩

end UniformScheduleCaps

end

end Papers.arxiv_2602_00791

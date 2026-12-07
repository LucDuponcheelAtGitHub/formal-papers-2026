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

public import Papers.arxiv_2602_00791.Defs

import Mathlib.Topology.Order.IntermediateValue

/-!
# Scalar Constants and Mixing Contraction Rates for `Spod-GT`

Exact `Table 2` auxiliary constants, mixing contraction rates, and communication-probability
thresholds together with their repaired counterparts (`κ₄'`, `κ₅'`, `κ₇'`, `c_{B0}`) for
`arXiv:2602.00791v1`.

## Main declarations

* `avgSigma0Sq`, `avgSigma1Sq`, `avgDelta0Sq`, `avgDelta1Sq`, `avgMixed0`, `avgMixed1`:
  client-averaged variance and gradient-diversity scalars.
* `kappa1`, `kappa2`, `kappa3`, `kappa4`, `kappa5`, `kappa8`, `kappa9`, `kappa10`:
  auxiliary scalars of `Table 2`.
* `kappa4Sharp`, `kappa5Sharp`, `kappa7Sharp`, `cB0`: repaired auxiliary constants for
  `Lemma B.5(iii)` and `min(π̂_i)⁻¹` in `Lemma C.2`.
* `rhoHatA`, `rhoHatB`, `rho0A`, `rho0B`, `rhoTildeA`, `rhoTildeB`, `kappa6`, `kappa7`,
  `tauHatA`, `tauHatB`, `rHatA`, `rHatB`, `tauHatPrimeB`, `rHatPrimeB`:
  mixing contraction rates and sporadic probability thresholds.

## Source correspondence

Corresponds to `appendix.tex` (`Appendix A.2`, `Table 2`) and `example_paper.tex`
(`Proposition 4.9`).

## Formalization Notes

Includes both the literal `Table 2` scalars (used in `ErrataCounterexamples`) and the repaired
`Sharp` scalars (used in `GainScalars`, `TrackingBounds`, `MainLemmas`, and `Convergence`).
-/

public section

open Filter MeasureTheory
open scoped Matrix Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section AuxiliaryAverages

variable {m n : ℕ} {P : DecentralizedLoss m n} (G : GradDiversity P) {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

/-- Mean mini-batch additive variance `(1/m) ∑_i σ_{0,i}^2 p_i B_i^{-1} (1 - B_i / D_i)`. -/
@[expose]
def avgSigma0Sq : ℝ :=
  avgFin fun i ↦ S.σ₀ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)

/-- Mean mini-batch multiplicative variance `(1/m) ∑_i σ_{1,i}^2 p_i B_i^{-1} (1 - B_i / D_i)`. -/
@[expose]
def avgSigma1Sq : ℝ :=
  avgFin fun i ↦ S.σ₁ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)

/-- Mean gradient diversity constant `(1/m) ∑_i (1 - p_i) δ_{0,i}^2`. -/
@[expose]
def avgDelta0Sq : ℝ := avgFin fun i ↦ (1 - S.p i) * G.δ₀ i ^ 2

/-- Mean gradient diversity slope `(1/m) ∑_i (1 - p_i) δ_{1,i}^2`. -/
@[expose]
def avgDelta1Sq : ℝ := avgFin fun i ↦ (1 - S.p i) * G.δ₁ i ^ 2

/-- Mixed additive error term
`(1/m) ∑_i p_i (σ_{0,i}^2 B_i^{-1}(1 - B_i/D_i) + 5(1-p_i)δ_{0,i}^2)`. -/
@[expose]
def avgMixed0 : ℝ :=
  avgFin fun i ↦ S.p i *
    (S.σ₀ i ^ 2 * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) + 5 * (1 - S.p i) * G.δ₀ i ^ 2)

/-- Mixed multiplicative error term
`(1/m) ∑_i p_i (2 σ_{1,i}^2 B_i^{-1}(1 - B_i/D_i) + 5(1-p_i)δ_{1,i}^2)`. -/
@[expose]
def avgMixed1 : ℝ :=
  avgFin fun i ↦ S.p i *
    (2 * S.σ₁ i ^ 2 * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) + 5 * (1 - S.p i) * G.δ₁ i ^ 2)

lemma avgSigma0Sq_nonneg : 0 ≤ avgSigma0Sq S := by
  refine avgFin_nonneg fun i ↦ ?_
  have hBD : (S.B i : ℝ) / S.D i ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (S.D_pos i))).mpr (Nat.cast_le.mpr (S.B_le_D i))
  positivity [S.p_pos i, sub_nonneg.mpr hBD]

lemma avgSigma1Sq_nonneg : 0 ≤ avgSigma1Sq S := by
  refine avgFin_nonneg fun i ↦ ?_
  have hBD : (S.B i : ℝ) / S.D i ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (S.D_pos i))).mpr (Nat.cast_le.mpr (S.B_le_D i))
  positivity [S.p_pos i, sub_nonneg.mpr hBD]

lemma avgDelta0Sq_nonneg : 0 ≤ avgDelta0Sq G S :=
  avgFin_nonneg fun i ↦ mul_nonneg (sub_nonneg.mpr (S.p_le_one i)) (sq_nonneg _)

lemma avgDelta1Sq_nonneg : 0 ≤ avgDelta1Sq G S :=
  avgFin_nonneg fun i ↦ mul_nonneg (sub_nonneg.mpr (S.p_le_one i)) (sq_nonneg _)

lemma avgMixed0_nonneg : 0 ≤ avgMixed0 G S := by
  refine avgFin_nonneg fun i ↦ ?_
  have hBD : 0 ≤ 1 - (S.B i : ℝ) / S.D i :=
    sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr (S.D_pos i))).mpr (Nat.cast_le.mpr (S.B_le_D i)))
  have hp0 : 0 ≤ S.p i := (S.p_pos i).le
  have hp1 : 0 ≤ 1 - S.p i := sub_nonneg.mpr (S.p_le_one i)
  positivity

lemma avgMixed1_nonneg : 0 ≤ avgMixed1 G S := by
  refine avgFin_nonneg fun i ↦ ?_
  have hBD : 0 ≤ 1 - (S.B i : ℝ) / S.D i :=
    sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr (S.D_pos i))).mpr (Nat.cast_le.mpr (S.B_le_D i)))
  have hp0 : 0 ≤ S.p i := (S.p_pos i).le
  have hp1 : 0 ≤ 1 - S.p i := sub_nonneg.mpr (S.p_le_one i)
  positivity

lemma avgSigma0Sq_def : avgSigma0Sq S =
    avgFin fun i ↦ S.σ₀ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) := rfl

lemma avgSigma1Sq_def : avgSigma1Sq S =
    avgFin fun i ↦ S.σ₁ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) := rfl

lemma avgDelta0Sq_def : avgDelta0Sq G S = avgFin fun i ↦ (1 - S.p i) * G.δ₀ i ^ 2 := rfl

lemma avgDelta1Sq_def : avgDelta1Sq G S = avgFin fun i ↦ (1 - S.p i) * G.δ₁ i ^ 2 := rfl

lemma avgMixed0_def : avgMixed0 G S = avgFin fun i ↦ S.p i *
    (S.σ₀ i ^ 2 * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) + 5 * (1 - S.p i) * G.δ₀ i ^ 2) :=
  rfl

lemma avgMixed1_def : avgMixed1 G S = avgFin fun i ↦ S.p i *
    (2 * S.σ₁ i ^ 2 * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) +
      5 * (1 - S.p i) * G.δ₁ i ^ 2) := rfl

end AuxiliaryAverages

section Table1Scalars

variable {m n : ℕ} {P : DecentralizedLoss m n} (G : GradDiversity P) {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

/-- `κ₁ = max_i ((p_i / φ̂_i)(2 ((1 - B_i/D_i) σ_{1,i}^2 / B_i) L̄^2 + 3 L_i^2))` (`Table 2`). -/
@[expose]
def kappa1 : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    (S.p i / phiHat S i) *
      (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
        3 * P.L i ^ 2)

/-- `κ₂ = 2 avg(σ₁^2 p B^{-1}(1 - B/D)) + 3 avg((1 - p) δ₁^2) + 3` (`Table 2`). -/
@[expose]
def kappa2 : ℝ := 2 * avgSigma1Sq S + 3 * avgDelta1Sq G S + 3

/-- Average link Bernoulli variance in column `j` of `B`:
`mean_i (b_{ij}^2 p̂_{ij} (1 - p̂_{ij}))`. -/
@[expose]
def colLinkVar (j : Fin m) : ℝ :=
  avgFin fun i ↦ M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j)

/-- `κ₃ = max(φ̂) (max(π̂)^2 / min(π̂) + 2 m max_j (π̂_j mean_i (b_{ij}^2 p̂_{ij} (1 - p̂_{ij}))))`
(`Table 2`). -/
@[expose]
def kappa3 : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  Matrix.maxVecEntry (phiHat S) *
    (Matrix.maxVecEntry (piHat S) ^ 2 / Matrix.minVecEntry (piHat S) +
      2 * (m : ℝ) * Matrix.maxVecEntry fun j ↦ piHat S j * colLinkVar S j)

/-- `κ₄ = max_i ((p_i / φ̂_i)(2 ((1 - B_i/D_i) σ_{1,i}^2 / B_i) L̄^2 + 5 L_i^2))` (`Table 2`). -/
@[expose]
def kappa4 : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    (S.p i / phiHat S i) *
      (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
        5 * P.L i ^ 2)

/-- Sharp repaired `κ₄' = 2 κ₄` accounting for the `X^(k)`/`G^(k)` coupling in `Lemma B.5(iii)`. -/
@[expose]
def kappa4Sharp : ℝ := 2 * kappa4 S

/-- `κ₅ = 2 avg(p(2 σ₁^2 B^{-1}(1-B/D) + 5(1-p)δ₁^2)) L̄^2 + 5 avg(p^2 L^2)` (`Table 2`). -/
@[expose]
def kappa5 : ℝ :=
  2 * avgMixed1 G S * globalLip P ^ 2 + 5 * avgFin fun i ↦ S.p i ^ 2 * P.L i ^ 2

/-- Sharp repaired `κ₅'` accounting for `v_i^(k)` dependence on `x̄^(k+1)` in `Lemma B.5(iii)`. -/
@[expose]
def kappa5Sharp : ℝ :=
  4 * avgFin (fun i ↦ S.p i * S.σ₁ i ^ 2 * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)) *
    globalLip P ^ 2 + 10 * avgFin fun i ↦ S.p i * P.L i ^ 2

/-- `κ₈ = max_i (p_i (2 ((1 - B_i/D_i) σ_{1,i}^2 / B_i) L̄^2 + 3 L_i^2))` (`Table 2`). -/
@[expose]
def kappa8 : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    S.p i *
      (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
        3 * P.L i ^ 2)

lemma kappa1_def : kappa1 S =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    Finset.univ.sup' Finset.univ_nonempty fun i ↦
      (S.p i / phiHat S i) *
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
          3 * P.L i ^ 2) := rfl

lemma kappa2_def : kappa2 G S = 2 * avgSigma1Sq S + 3 * avgDelta1Sq G S + 3 := rfl

lemma colLinkVar_def (j : Fin m) :
    colLinkVar S j = avgFin fun i ↦ M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j) := rfl

lemma kappa3_def : kappa3 S =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    Matrix.maxVecEntry (phiHat S) *
      (Matrix.maxVecEntry (piHat S) ^ 2 / Matrix.minVecEntry (piHat S) +
        2 * (m : ℝ) * Matrix.maxVecEntry fun j ↦ piHat S j * colLinkVar S j) := rfl

lemma kappa4_def : kappa4 S =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    Finset.univ.sup' Finset.univ_nonempty fun i ↦
      (S.p i / phiHat S i) *
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
          5 * P.L i ^ 2) := rfl

lemma kappa4Sharp_def : kappa4Sharp S = 2 * kappa4 S := rfl

lemma kappa5_def : kappa5 G S =
    2 * avgMixed1 G S * globalLip P ^ 2 + 5 * avgFin fun i ↦ S.p i ^ 2 * P.L i ^ 2 := rfl

lemma kappa5Sharp_def : kappa5Sharp S =
    4 * avgFin (fun i ↦ S.p i * S.σ₁ i ^ 2 * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)) *
      globalLip P ^ 2 + 10 * avgFin fun i ↦ S.p i * P.L i ^ 2 := rfl

lemma kappa8_def : kappa8 S =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    Finset.univ.sup' Finset.univ_nonempty fun i ↦
      S.p i *
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
          3 * P.L i ^ 2) := rfl

lemma le_kappa1 (i : Fin m) :
    (S.p i / phiHat S i) *
      (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
        3 * P.L i ^ 2) ≤ kappa1 S := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  exact Finset.le_sup' (f := fun j ↦ (S.p j / phiHat S j) *
    (2 * ((1 - (S.B j : ℝ) / S.D j) * S.σ₁ j ^ 2 / S.B j) * globalLip P ^ 2 +
      3 * P.L j ^ 2)) (Finset.mem_univ i)

lemma le_kappa4 (i : Fin m) :
    (S.p i / phiHat S i) *
      (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
        5 * P.L i ^ 2) ≤ kappa4 S := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  exact Finset.le_sup' (f := fun j ↦ (S.p j / phiHat S j) *
    (2 * ((1 - (S.B j : ℝ) / S.D j) * S.σ₁ j ^ 2 / S.B j) * globalLip P ^ 2 +
      5 * P.L j ^ 2)) (Finset.mem_univ i)

lemma kappa1_pos : 0 < kappa1 S := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hBD : (S.B 0 : ℝ) / S.D 0 ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (S.D_pos 0))).mpr (Nat.cast_le.mpr (S.B_le_D 0))
  have hterm : 0 < (S.p 0 / phiHat S 0) *
      (2 * ((1 - (S.B 0 : ℝ) / S.D 0) * S.σ₁ 0 ^ 2 / S.B 0) * globalLip P ^ 2 +
        3 * P.L 0 ^ 2) := by
    refine mul_pos (div_pos (S.p_pos 0) (phiHat_pos S 0)) ?_
    exact add_pos_of_nonneg_of_pos (by positivity [sub_nonneg.mpr hBD]) (by positivity [P.L_pos 0])
  exact hterm.trans_le (le_kappa1 S 0)

lemma kappa2_ge_three : 3 ≤ kappa2 G S := by
  unfold kappa2
  linarith [avgSigma1Sq_nonneg S, avgDelta1Sq_nonneg G S]

lemma colLinkVar_nonneg (j : Fin m) : 0 ≤ colLinkVar S j :=
  avgFin_nonneg fun i ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (S.pHat_pos i j).le) (sub_nonneg.mpr (S.pHat_le_one i j))

lemma kappa3_pos : 0 < kappa3 S := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hphi := Matrix.maxVecEntry_pos_of_pos (phiHat_pos S)
  have hpi_min := Matrix.minVecEntry_pos_of_pos (piHat_pos S)
  have hpi_max := Matrix.maxVecEntry_pos_of_pos (piHat_pos S)
  have hmax_nn : 0 ≤ Matrix.maxVecEntry fun j ↦ piHat S j * colLinkVar S j :=
    le_trans (mul_nonneg (piHat_pos S 0).le (colLinkVar_nonneg S 0))
      (Matrix.le_maxVecEntry (fun j ↦ piHat S j * colLinkVar S j) 0)
  have hterm1 : 0 < Matrix.maxVecEntry (piHat S) ^ 2 / Matrix.minVecEntry (piHat S) :=
    div_pos (pow_pos hpi_max 2) hpi_min
  exact mul_pos hphi (add_pos_of_pos_of_nonneg hterm1 (by positivity))

lemma kappa1_le_kappa4 : kappa1 S ≤ kappa4 S := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  unfold kappa1 kappa4
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  have hterm : (S.p i / phiHat S i) *
      (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
        3 * P.L i ^ 2) ≤
      (S.p i / phiHat S i) *
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
          5 * P.L i ^ 2) := by
    refine mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (P.L i)]) ?_
    exact div_nonneg (S.p_pos i).le (phiHat_pos S i).le
  exact hterm.trans (Finset.le_sup' (f := fun j ↦ (S.p j / phiHat S j) *
    (2 * ((1 - (S.B j : ℝ) / S.D j) * S.σ₁ j ^ 2 / S.B j) * globalLip P ^ 2 +
      5 * P.L j ^ 2)) (Finset.mem_univ i))

lemma kappa4_pos : 0 < kappa4 S := (kappa1_pos S).trans_le (kappa1_le_kappa4 S)
lemma kappa4Sharp_pos : 0 < kappa4Sharp S := by unfold kappa4Sharp; linarith [kappa4_pos S]

lemma kappa5_pos : 0 < kappa5 G S := by
  have hm0 : 0 < m := by have hm := M.hm; omega
  have : NeZero m := ⟨by omega⟩
  have h2 : 0 < avgFin fun i ↦ S.p i ^ 2 * P.L i ^ 2 := by
    refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hm0))
      (Finset.sum_pos (fun i _ ↦ mul_pos (pow_pos (S.p_pos i) 2) (pow_pos (P.L_pos i) 2))
        Finset.univ_nonempty)
  have h1 : 0 ≤ 2 * avgMixed1 G S * globalLip P ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_two (avgMixed1_nonneg G S)) (sq_nonneg _)
  unfold kappa5; linarith

lemma kappa5Sharp_pos : 0 < kappa5Sharp S := by
  have hm0 : 0 < m := by have hm := M.hm; omega
  have : NeZero m := ⟨by omega⟩
  have h2 : 0 < avgFin fun i ↦ S.p i * P.L i ^ 2 := by
    refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hm0))
      (Finset.sum_pos (fun i _ ↦ mul_pos (S.p_pos i) (pow_pos (P.L_pos i) 2))
        Finset.univ_nonempty)
  have h1 : 0 ≤ 4 * avgFin (fun i ↦
      S.p i * S.σ₁ i ^ 2 * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)) *
      globalLip P ^ 2 := by
    refine mul_nonneg (mul_nonneg (by norm_num) (avgFin_nonneg fun i ↦ ?_)) (sq_nonneg _)
    have hBD : 0 ≤ 1 - (S.B i : ℝ) / S.D i := sub_nonneg.mpr
      ((div_le_one (Nat.cast_pos.mpr (S.D_pos i))).mpr (Nat.cast_le.mpr (S.B_le_D i)))
    have hp := (S.p_pos i).le
    positivity
  unfold kappa5Sharp; linarith

lemma kappa8_pos : 0 < kappa8 S := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hBD : (S.B 0 : ℝ) / S.D 0 ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (S.D_pos 0))).mpr (Nat.cast_le.mpr (S.B_le_D 0))
  have h0 : 0 < S.p 0 *
      (2 * ((1 - (S.B 0 : ℝ) / S.D 0) * S.σ₁ 0 ^ 2 / S.B 0) * globalLip P ^ 2 +
        3 * P.L 0 ^ 2) :=
    mul_pos (S.p_pos 0) (add_pos_of_nonneg_of_pos (by positivity [sub_nonneg.mpr hBD])
      (by positivity [P.L_pos 0]))
  exact h0.trans_le (Finset.le_sup' (f := fun i ↦ S.p i *
    (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
      3 * P.L i ^ 2)) (Finset.mem_univ 0))

lemma kappa8_le_max_phi_mul_kappa1 :
    kappa8 S ≤ @Matrix.maxVecEntry (Fin m) _ ⟨⟨0, by have hm := M.hm; omega⟩⟩ (phiHat S) *
      kappa1 S := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have _ : Nonempty (Fin m) := ⟨0⟩
  unfold kappa8
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  set c := 2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
    3 * P.L i ^ 2
  have hBD : (S.B i : ℝ) / S.D i ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (S.D_pos i))).mpr (Nat.cast_le.mpr (S.B_le_D i))
  have hc : 0 ≤ c := add_nonneg (by positivity [sub_nonneg.mpr hBD]) (by positivity)
  have hle1 : S.p i / phiHat S i * c ≤ kappa1 S := le_kappa1 S i
  calc S.p i * c = phiHat S i * (S.p i / phiHat S i * c) := by
        field_simp [(phiHat_pos S i).ne']
    _ ≤ Matrix.maxVecEntry (phiHat S) * kappa1 S :=
        mul_le_mul (Matrix.le_maxVecEntry (phiHat S) i) hle1
          (mul_nonneg (div_nonneg (S.p_pos i).le (phiHat_pos S i).le) hc)
          (Matrix.maxVecEntry_pos_of_pos (phiHat_pos S)).le

end Table1Scalars

section MixingContractionScalars

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

/-- Row sporadic variance scalar `ρ̂_{0,A}` (`Table 2`). -/
@[expose]
def rho0A : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  4 * ((m : ℝ) - 1) * (Matrix.maxVecEntry (phiHat S) / Matrix.minVecEntry (phiHat S)) *
    Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦
      M.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)

/-- Column sporadic variance scalar `ρ̂_{0,B}` (`Table 2`). -/
@[expose]
def rho0B : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  2 * ((m : ℝ) - 1) * (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
    Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦
      M.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)

/-- Expected row contraction rate `ρ̂_A` (`Lemma B.3(i)`). -/
@[expose]
def rhoHatA (R_A : Matrix.DirectedRouting M.A) : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  Matrix.directedContractionCoeffRow (expectedRowMatrix M S.pHat) (phiHat S)
    R_A.maxLength (Matrix.maxEdgeUtility R_A)

/-- Expected column contraction rate `ρ̂_B` (`Lemma B.3(ii)`). -/
@[expose]
def rhoHatB (R_B : Matrix.DirectedRouting M.B) : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  Matrix.directedContractionCoeffCol (expectedColMatrix M S.pHat) (piHat S)
    R_B.maxLength (Matrix.maxEdgeUtility R_B)

/-- `ρ̃_A = ρ̂_A + 2 ρ̂_{0,A}` (`Table 2`). -/
@[expose]
def rhoTildeA (R_A : Matrix.DirectedRouting M.A) : ℝ := rhoHatA S R_A + 2 * rho0A S

/-- `ρ̃_B = ρ̂_B + ρ̂_{0,B}` (`Table 2`). -/
@[expose]
def rhoTildeB (R_B : Matrix.DirectedRouting M.B) : ℝ := rhoHatB S R_B + rho0B S

/-- `κ₆ = (1 + ρ̂_A) / (1 - ρ̃_A)` (`Table 2`). -/
@[expose]
def kappa6 (R_A : Matrix.DirectedRouting M.A) : ℝ := (1 + rhoHatA S R_A) / (1 - rhoTildeA S R_A)

/-- `κ₇ = 2(m + 1)(1 + ρ̃_B) / (1 - ρ̃_B)` (`Table 2`). -/
@[expose]
def kappa7 (R_B : Matrix.DirectedRouting M.B) : ℝ :=
  2 * ((m : ℝ) + 1) * (1 + rhoTildeB S R_B) / (1 - rhoTildeB S R_B)

/-- Repaired `κ₇' = 2 (min(π̂)⁻¹ + m) (1 + ρ̃_B) / (1 - ρ̃_B)` restoring `min(π̂_i)⁻¹`
(`Lemma C.2`). -/
@[expose]
def kappa7Sharp (R_B : Matrix.DirectedRouting M.B) : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  2 * ((Matrix.minVecEntry (piHat S))⁻¹ + m) * (1 + rhoTildeB S R_B) / (1 - rhoTildeB S R_B)

/-- Auxiliary `Lemma B.4(ii)` error propagation scalar
`c_{B0} = ((1 + ρ̃_B) / (2 ρ̃_B)) ρ̂_{0,B}` (vanishing when `ρ̃_B = 0`). -/
@[expose]
def cB0 (R_B : Matrix.DirectedRouting M.B) : ℝ :=
  if rhoTildeB S R_B = 0 then 0 else (1 + rhoTildeB S R_B) / (2 * rhoTildeB S R_B) * rho0B S

lemma rho0A_nonneg : 0 ≤ rho0A S := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast M.hm
    linarith
  have hphi := div_nonneg (Matrix.maxVecEntry_pos_of_pos (phiHat_pos S)).le
    (Matrix.minVecEntry_pos_of_pos (phiHat_pos S)).le
  have hsup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦
      M.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2) :=
    le_trans (mul_nonneg (mul_nonneg (sq_nonneg _) (S.pHat_pos 0 0).le)
      (sub_nonneg.mpr (S.pHat_le_one 0 0)))
      (Finset.le_sup'
        (f := fun e : Fin m × Fin m ↦ M.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2))
        (Finset.mem_univ ((0, 0) : Fin m × Fin m)))
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm1) hphi) hsup

lemma rho0B_nonneg : 0 ≤ rho0B S := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast M.hm
    linarith
  have hpi := div_nonneg (Matrix.maxVecEntry_pos_of_pos (piHat_pos S)).le
    (Matrix.minVecEntry_pos_of_pos (piHat_pos S)).le
  have hsup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦
      M.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2) :=
    le_trans (mul_nonneg (mul_nonneg (sq_nonneg _) (S.pHat_pos 0 0).le)
      (sub_nonneg.mpr (S.pHat_le_one 0 0)))
      (Finset.le_sup'
        (f := fun e : Fin m × Fin m ↦ M.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2))
        (Finset.mem_univ ((0, 0) : Fin m × Fin m)))
  exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hm1) hpi) hsup

/-- Polynomial `f(τ, x) = x^d + τ x - τ` defining `r̂_A` and `r̂_B` in `Lemma B.4`. -/
@[expose]
def thresholdPoly (d : ℕ) (τ x : ℝ) : ℝ := x ^ d + τ * x - τ

lemma thresholdPoly_strictMono {d : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    StrictMonoOn (thresholdPoly d τ) (Set.Icc 0 1) := by
  intro x hx y _ hxy
  unfold thresholdPoly
  have hp : x ^ d ≤ y ^ d := pow_le_pow_left₀ hx.1 hxy.le d
  linarith [mul_lt_mul_of_pos_left hxy hτ]

lemma exists_unique_thresholdRoot {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, thresholdPoly d τ r = 0 := by
  have hcont : ContinuousOn (thresholdPoly d τ) (Set.Icc 0 1) :=
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ d + τ * x - τ).continuousOn
  have h0 : thresholdPoly d τ 0 < 0 := by
    unfold thresholdPoly; rw [zero_pow (by omega), mul_zero, zero_add, zero_sub]; linarith
  have h1 : 0 < thresholdPoly d τ 1 := by
    unfold thresholdPoly; rw [one_pow, mul_one]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (thresholdPoly d τ 0) (thresholdPoly d τ 1) := ⟨h0.le, h1.le⟩
  obtain ⟨r, hr_icc, hr_eq⟩ := intermediate_value_Icc zero_le_one hcont hmem
  refine ⟨r, ⟨lt_of_le_of_ne hr_icc.1 fun h ↦ h0.ne (h ▸ hr_eq),
    lt_of_le_of_ne hr_icc.2 fun h ↦ h1.ne' (h ▸ hr_eq)⟩, hr_eq⟩

/-- Unique root `r ∈ (0, 1)` of `x^d + τ x - τ = 0` for `d ≥ 1` and `τ > 0`. -/
@[expose]
def thresholdRoot {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) : ℝ :=
  Classical.choose (exists_unique_thresholdRoot hd hτ)

lemma thresholdRoot_mem_Ioo {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    thresholdRoot hd hτ ∈ Set.Ioo (0 : ℝ) 1 :=
  (Classical.choose_spec (exists_unique_thresholdRoot hd hτ)).1

lemma thresholdRoot_eq_zero {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    thresholdPoly d τ (thresholdRoot hd hτ) = 0 :=
  (Classical.choose_spec (exists_unique_thresholdRoot hd hτ)).2

lemma thresholdPoly_nonneg_of_le {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) {x : ℝ}
    (hx_mem : x ∈ Set.Icc 0 1) (hrx : thresholdRoot hd hτ ≤ x) :
    0 ≤ thresholdPoly d τ x := by
  have hr_mem : thresholdRoot hd hτ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(thresholdRoot_mem_Ioo hd hτ).1.le, (thresholdRoot_mem_Ioo hd hτ).2.le⟩
  rw [← thresholdRoot_eq_zero hd hτ]
  exact (thresholdPoly_strictMono hτ).monotoneOn hr_mem hx_mem hrx

/-- `τ̂_A` (`Table 2` and `Lemma B.4(i)`). -/
@[expose]
def tauHatA (M : MixingGraph m) (R_A : Matrix.DirectedRouting M.A) : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  let maxA := Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦ M.A e.1 e.2
  16 * (m : ℝ) ^ 2 * ((m : ℝ) - 1) * (R_A.maxLength : ℝ) * (Matrix.maxEdgeUtility R_A : ℝ) *
    maxA ^ 2 / Matrix.leastPosEntry M.A ^ (2 * (m + 1))

/-- `τ̂_B` (`Table 2` and `Lemma B.4(ii)`). -/
@[expose]
def tauHatB (M : MixingGraph m) (R_B : Matrix.DirectedRouting M.B) : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  let maxB := Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦ M.B e.1 e.2
  4 * (m : ℝ) ^ 3 * ((m : ℝ) - 1) * (R_B.maxLength : ℝ) * (Matrix.maxEdgeUtility R_B : ℝ) *
    maxB ^ 2 / Matrix.leastPosEntry M.B ^ (3 * m + 2)

lemma tauHatA_pos (M : MixingGraph m) (R_A : Matrix.DirectedRouting M.A) :
    0 < tauHatA M R_A := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have _ : Nontrivial (Fin m) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by have hm := M.hm; simpa using (by omega : 1 < m))
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast M.hm
    linarith
  have hD : 1 ≤ R_A.maxLength := R_A.one_le_maxLength
  have hK : 1 ≤ Matrix.maxEdgeUtility R_A := R_A.one_le_maxEdgeUtility
  have hmin : 0 < Matrix.leastPosEntry M.A := Matrix.leastPosEntry_pos_of_isIrreducible M.A_irred
  have hmax : 0 < Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦ M.A e.1 e.2 :=
    (M.A_diag_pos 0).trans_le
      (Finset.le_sup' (f := fun e : Fin m × Fin m ↦ M.A e.1 e.2)
        (Finset.mem_univ ((0, 0) : Fin m × Fin m)))
  unfold tauHatA
  positivity

lemma tauHatB_pos (M : MixingGraph m) (R_B : Matrix.DirectedRouting M.B) :
    0 < tauHatB M R_B := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have _ : Nontrivial (Fin m) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by have hm := M.hm; simpa using (by omega : 1 < m))
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast M.hm
    linarith
  have hD : 1 ≤ R_B.maxLength := R_B.one_le_maxLength
  have hK : 1 ≤ Matrix.maxEdgeUtility R_B := R_B.one_le_maxEdgeUtility
  have hmin : 0 < Matrix.leastPosEntry M.B := Matrix.leastPosEntry_pos_of_isIrreducible M.B_irred
  have hmax : 0 < Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦ M.B e.1 e.2 :=
    (M.B_diag_pos 0).trans_le
      (Finset.le_sup' (f := fun e : Fin m × Fin m ↦ M.B e.1 e.2)
        (Finset.mem_univ ((0, 0) : Fin m × Fin m)))
  unfold tauHatB
  positivity

/-- Probability threshold `r̂_A ∈ (0, 1)` (`Lemma B.4(i)`). -/
@[expose]
def rHatA (M : MixingGraph m) (R_A : Matrix.DirectedRouting M.A) : ℝ :=
  thresholdRoot (by omega : 1 ≤ 2 * (m + 1)) (tauHatA_pos M R_A)

/-- Probability threshold `r̂_B ∈ (0, 1)` (`Lemma B.4(ii)`). -/
@[expose]
def rHatB (M : MixingGraph m) (R_B : Matrix.DirectedRouting M.B) : ℝ :=
  thresholdRoot (by have hm := M.hm; omega : 1 ≤ 3 * m + 2) (tauHatB_pos M R_B)

end MixingContractionScalars

section ThresholdAndRatioScalars

variable {m n : ℕ} {P : DecentralizedLoss m n} (G : GradDiversity P) {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

/-- `τ̂'_B` (`Table 2` and `Proposition 4.9`). -/
@[expose]
def tauHatPrimeB (Γ₁ : ℝ) : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  let maxB := Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦ M.B e.1 e.2
  (2 * (m : ℝ) / (9 * ((m : ℝ) - 1) * kappa2 G S * Γ₁ * maxB ^ 2)) *
    (Matrix.minVecEntry (piHat S) ^ 2 / Matrix.maxVecEntry (piHat S))

/-- `r̂'_B = (1 + √max(0, 1 - τ̂'_B)) / 2` (`Table 2` and `Proposition 4.9`). -/
@[expose]
def rHatPrimeB (Γ₁ : ℝ) : ℝ :=
  (1 + Real.sqrt (max 0 (1 - tauHatPrimeB G S Γ₁))) / 2

/-- Verbatim `κ₉` (`Proposition 4.9` and `Table 2`). -/
@[expose]
def kappa9 (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B) : ℝ :=
  ((m : ℝ) * (1 + 3 * rho0B S) / (3 * kappa7 S R_B * rhoTildeB S R_B) + 1) *
    kappa4 S * kappa6 S R_A + kappa5 G S / m

/-- Verbatim `κ₁₀` (`Proposition 4.9` and `Table 2`). -/
@[expose]
def kappa10 : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  8 / (3 * kappa2 G S * kappa3 S) *
    (Matrix.maxVecEntry (fun i ↦ phiHat S i * piHat S i) / Matrix.maxVecEntry (phiHat S))

end ThresholdAndRatioScalars

section MixingLemmas

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

lemma rho0A_def : rho0A S =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    4 * ((m : ℝ) - 1) * (Matrix.maxVecEntry (phiHat S) / Matrix.minVecEntry (phiHat S)) *
      Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦
        M.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2) := rfl

lemma rho0B_def : rho0B S =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    2 * ((m : ℝ) - 1) * (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
      Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦
        M.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2) := rfl

lemma rhoHatA_def (R_A : Matrix.DirectedRouting M.A) : rhoHatA S R_A =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    Matrix.directedContractionCoeffRow (expectedRowMatrix M S.pHat) (phiHat S)
      R_A.maxLength (Matrix.maxEdgeUtility R_A) := rfl

lemma rhoHatB_def (R_B : Matrix.DirectedRouting M.B) : rhoHatB S R_B =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    Matrix.directedContractionCoeffCol (expectedColMatrix M S.pHat) (piHat S)
      R_B.maxLength (Matrix.maxEdgeUtility R_B) := rfl

lemma rhoTildeA_def (R_A : Matrix.DirectedRouting M.A) :
    rhoTildeA S R_A = rhoHatA S R_A + 2 * rho0A S := rfl

lemma rhoTildeB_def (R_B : Matrix.DirectedRouting M.B) :
    rhoTildeB S R_B = rhoHatB S R_B + rho0B S := rfl

lemma kappa6_def (R_A : Matrix.DirectedRouting M.A) :
    kappa6 S R_A = (1 + rhoHatA S R_A) / (1 - rhoTildeA S R_A) := rfl

lemma kappa7_def (R_B : Matrix.DirectedRouting M.B) :
    kappa7 S R_B = 2 * ((m : ℝ) + 1) * (1 + rhoTildeB S R_B) / (1 - rhoTildeB S R_B) := rfl

lemma kappa7Sharp_def (R_B : Matrix.DirectedRouting M.B) : kappa7Sharp S R_B =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    2 * ((Matrix.minVecEntry (piHat S))⁻¹ + m) * (1 + rhoTildeB S R_B) /
      (1 - rhoTildeB S R_B) := rfl

lemma cB0_def (R_B : Matrix.DirectedRouting M.B) : cB0 S R_B =
    if rhoTildeB S R_B = 0 then 0 else (1 + rhoTildeB S R_B) / (2 * rhoTildeB S R_B) * rho0B S :=
  rfl

lemma thresholdPoly_def (d : ℕ) (τ x : ℝ) : thresholdPoly d τ x = x ^ d + τ * x - τ := rfl

lemma rHatA_def (M : MixingGraph m) (R_A : Matrix.DirectedRouting M.A) :
    rHatA M R_A = thresholdRoot (by omega : 1 ≤ 2 * (m + 1)) (tauHatA_pos M R_A) := rfl

lemma rHatB_def (M : MixingGraph m) (R_B : Matrix.DirectedRouting M.B) :
    rHatB M R_B =
      thresholdRoot (by have hm := M.hm; omega : 1 ≤ 3 * m + 2) (tauHatB_pos M R_B) := rfl

lemma tauHatPrimeB_def (G : GradDiversity P) (Γ₁ : ℝ) : tauHatPrimeB G S Γ₁ =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    let maxB := Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦ M.B e.1 e.2
    (2 * (m : ℝ) / (9 * ((m : ℝ) - 1) * kappa2 G S * Γ₁ * maxB ^ 2)) *
      (Matrix.minVecEntry (piHat S) ^ 2 / Matrix.maxVecEntry (piHat S)) := rfl

lemma rHatPrimeB_def (G : GradDiversity P) (Γ₁ : ℝ) :
    rHatPrimeB G S Γ₁ = (1 + Real.sqrt (max 0 (1 - tauHatPrimeB G S Γ₁))) / 2 := rfl

lemma kappa9_def (G : GradDiversity P) (R_A : Matrix.DirectedRouting M.A)
    (R_B : Matrix.DirectedRouting M.B) : kappa9 G S R_A R_B =
    ((m : ℝ) * (1 + 3 * rho0B S) / (3 * kappa7 S R_B * rhoTildeB S R_B) + 1) *
      kappa4 S * kappa6 S R_A + kappa5 G S / m := rfl

lemma kappa10_def (G : GradDiversity P) : kappa10 G S =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    8 / (3 * kappa2 G S * kappa3 S) *
      (Matrix.maxVecEntry (fun i ↦ phiHat S i * piHat S i) /
        Matrix.maxVecEntry (phiHat S)) := rfl

lemma rHatA_mem_Ioo (M : MixingGraph m) (R_A : Matrix.DirectedRouting M.A) :
    rHatA M R_A ∈ Set.Ioo (0 : ℝ) 1 :=
  thresholdRoot_mem_Ioo (by have hm := M.hm; omega) (tauHatA_pos M R_A)

lemma rHatB_mem_Ioo (M : MixingGraph m) (R_B : Matrix.DirectedRouting M.B) :
    rHatB M R_B ∈ Set.Ioo (0 : ℝ) 1 :=
  thresholdRoot_mem_Ioo (by have hm := M.hm; omega) (tauHatB_pos M R_B)

end MixingLemmas

end

end Papers.arxiv_2602_00791

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "A Bias-Corrected Weighted
   Logistic Model for Gene Regulatory Networks: Functional Equivalence with the
   Product-of-Logistics and Comparison with Weighted-Sum Formulations", arXiv:2606.04709,
   https://arxiv.org/abs/2606.04709. Original paper copyright (c) 2026 Ismail Belgacem, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2606_04709.Linearisation
public import PaperLib.Analysis.ODE.PlanarStability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Application: Two-Gene Negative-Feedback Oscillator with Self-Activation (§7)

Formalization of Section 7 (`subsec:hopf_motif`–`subsec:hopf_takeaway`,
`eq:hopf_thetaAB`–`eq:hopf_threshold_bcw`) of Ismail Belgacem, *A Bias-Corrected Weighted Logistic
Model for Gene Regulatory Networks: Functional Equivalence with the Product-of-Logistics and
Comparison with Weighted-Sum Formulations* (`arXiv:2606.04709`).

## Main declarations

- **Two-gene motif & self-consistent thresholds (`subsec:hopf_motif`)**:
  `twoGeneOscillatorW`, `twoGeneOscillator`, `twoGeneOscillator_isUnitMagnitude`,
  `twoGeneOscillator_inDegree`, `twoGeneOscillator_isSelfConsistent`,
  `twoGeneOscillator_hasPosParams`, `twoGeneOscillator_canonicalEquilibrium`.
- **Explicit four formulations (`subsec:hopf_four`)**:
  `twoGeneOscillator_prodVecField_apply`, `twoGeneOscillator_weightedSum_apply`,
  `twoGeneOscillator_bcwVecField_apply`, `twoGeneOscillator_wgtVecField_apply`,
  `twoGeneOscillator_samuilikCanonicalThreshold`, `twoGeneOscillator_samuilikVecField_apply`.
- **Equilibrium comparison (`subsec:hopf_equilibria`)**:
  `twoGeneOscillator_shared_equilibrium`, `twoGeneOscillator_wgt_equilibrium_mismatch`,
  `twoGeneOscillator_samuilik_half_eq_iff`, `twoGeneOscillator_samuilik_eq_iff`.
- **Linearisation, Hopf bifurcation & Hurwitz dichotomy (`subsec:hopf_linearisation`)**:
  `twoGeneOscillatorCoeffMatrix`, `hopfThresholdProd`, `hopfThresholdBcw`,
  `twoGeneOscillatorEigProd`, `twoGeneOscillatorEigBcw`, `moderate_asymmetry_iff`,
  `twoGeneOscillator_prodJacobian`, `twoGeneOscillator_bcwJacobian`,
  `twoGeneOscillator_eigenvalues`, `twoGeneOscillator_hurwitz_bifurcation`.
- **Numerical regime illustration (`subsec:hopf_numerics`, `subsec:hopf_takeaway`)**:
  `twoGeneOscillatorNum`, `twoGeneOscillatorNum_analysis`. (Note: the analytical equilibrium,
  eigenvalue, and Hurwitz bifurcation claims at `(κ_A, κ_B, γ, λ) = (1, 1.1, 1, 6.5)` are verified;
  numerical ODE solver trajectories of Fig. 2 are outside the scope of this formalization.)

## Source correspondence

From `journal_paper.tex` (`arXiv:2606.04709`):

- Section 7.1, Eq. (65)–(66) (`journal_paper.tex:2556–2614`):
  `twoGeneOscillatorW`, `twoGeneOscillator`, `twoGeneOscillator_isUnitMagnitude`,
  `twoGeneOscillator_inDegree`, `twoGeneOscillator_isSelfConsistent`,
  `twoGeneOscillator_canonicalEquilibrium`.
- Section 7.2, Eq. (67)–(71) (`journal_paper.tex:2624–2674`):
  `twoGeneOscillator_prodVecField_apply`, `twoGeneOscillator_bcwVecField_apply`,
  `twoGeneOscillator_wgtVecField_apply`, `twoGeneOscillator_samuilikVecField_apply`.
- Section 7.3 (`journal_paper.tex:2686–2720`):
  `twoGeneOscillator_shared_equilibrium`, `twoGeneOscillator_wgt_equilibrium_mismatch`,
  `twoGeneOscillator_samuilik_half_eq_iff`, `twoGeneOscillator_samuilik_eq_iff`.
- Section 7.4, Eq. (74)–(75) (`journal_paper.tex:2722–2794`):
  `hopfThresholdProd`, `hopfThresholdBcw`,
  `twoGeneOscillator_prodJacobian`, `twoGeneOscillator_bcwJacobian`,
  `twoGeneOscillator_eigenvalues`, `twoGeneOscillator_hurwitz_bifurcation`.
- Sections 7.5–7.6 (`journal_paper.tex:2795–2906`):
  `twoGeneOscillatorNum`, `twoGeneOscillatorNum_analysis`.

## Formalization Notes

None.
-/

public section

open Filter Function Matrix Polynomial Set
open scoped BigOperators Topology

namespace Papers.arxiv_2606_04709

/-! ### 1. Two-Gene Oscillator Topology and Self-Consistent Thresholds (`subsec:hopf_motif`) -/

section OscillatorMotif

/-- Signed regulatory wiring `W = [[1, -1], [1, 1]]` for the 2-gene motif (`subsec:hopf_motif`):
gene `0` (`A`) self-activates and is repressed by `1` (`B`); gene `1` (`B`) is activated by `0`
and self-activates. -/
@[expose, nolint defsWithUnderscore]
def twoGeneOscillatorW : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else -1) else 1

/-- Two-gene negative-feedback oscillator with self-activation (`subsec:hopf_motif`,
`eq:hopf_thetaAB`): uniform degradation `γ`, synthesis rates `κA, κB`, steepness `lam`, and
self-consistent thresholds `θA = κA / (4 γ)` (on regulator `0`) and `θB = κB / (4 γ)`
(on regulator `1`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoGeneOscillator (κA κB γ lam : ℝ) : RegulatoryNetwork 2 where
  κ := fun i ↦ if i = 0 then κA else κB
  γ := fun _ ↦ γ
  lam := lam
  w := twoGeneOscillatorW
  θ := Matrix.of fun _ j ↦ if j = 0 then κA / (4 * γ) else κB / (4 * γ)

lemma twoGeneOscillatorW_apply (i j : Fin 2) :
    twoGeneOscillatorW i j = if i = 0 then (if j = 0 then 1 else -1) else 1 := rfl

lemma twoGeneOscillator_κ_zero (κA κB γ lam : ℝ) : (twoGeneOscillator κA κB γ lam).κ 0 = κA := rfl

lemma twoGeneOscillator_κ_one (κA κB γ lam : ℝ) : (twoGeneOscillator κA κB γ lam).κ 1 = κB := rfl

lemma twoGeneOscillator_γ (κA κB γ lam : ℝ) (i : Fin 2) :
    (twoGeneOscillator κA κB γ lam).γ i = γ := rfl

lemma twoGeneOscillator_θ (κA κB γ lam : ℝ) (i j : Fin 2) :
    (twoGeneOscillator κA κB γ lam).θ i j = if j = 0 then κA / (4 * γ) else κB / (4 * γ) := rfl

/-- Every entry of `twoGeneOscillatorW` has magnitude `1`. -/
theorem twoGeneOscillator_isUnitMagnitude (κA κB γ lam : ℝ) :
    (twoGeneOscillator κA κB γ lam).IsUnitMagnitude := by
  intro i j _
  fin_cases i <;> fin_cases j <;> simp [twoGeneOscillator, twoGeneOscillatorW]

/-- Every gene in `twoGeneOscillator` has both genes `{0, 1}` as active regulators. -/
theorem twoGeneOscillator_regulators (κA κB γ lam : ℝ) (i : Fin 2) :
    (twoGeneOscillator κA κB γ lam).regulators i = Finset.univ := by
  ext j
  simp only [RegulatoryNetwork.mem_regulators_iff, Finset.mem_univ, iff_true, twoGeneOscillator]
  fin_cases i <;> fin_cases j <;> simp [twoGeneOscillatorW]

/-- Activators and repressors of genes `0` (`A`) and `1` (`B`) in `twoGeneOscillator`. -/
theorem twoGeneOscillator_activators_repressors (κA κB γ lam : ℝ) :
    (twoGeneOscillator κA κB γ lam).activators 0 = {0} ∧
      (twoGeneOscillator κA κB γ lam).repressors 0 = {1} ∧
      (twoGeneOscillator κA κB γ lam).activators 1 = Finset.univ ∧
      (twoGeneOscillator κA κB γ lam).repressors 1 = ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext j <;>
    simp only [RegulatoryNetwork.mem_activators_iff, RegulatoryNetwork.mem_repressors_iff,
      Finset.mem_singleton, Finset.mem_univ, Finset.notMem_empty, twoGeneOscillator,
      twoGeneOscillatorW, Matrix.of_apply] <;>
    fin_cases j <;> simp

/-- Both genes in `twoGeneOscillator` have in-degree `m_i = 2`. -/
theorem twoGeneOscillator_inDegree (κA κB γ lam : ℝ) (i : Fin 2) :
    (twoGeneOscillator κA κB γ lam).inDegree i = 2 := by
  rw [RegulatoryNetwork.inDegree_def, twoGeneOscillator_regulators, Finset.card_fin]

/-- Canonical critical-point equilibrium `x^* = (κA / (4 γ), κB / (4 γ))` (`eq:hopf_xstar`). -/
theorem twoGeneOscillator_canonicalEquilibrium (κA κB γ lam : ℝ) (i : Fin 2) :
    (twoGeneOscillator κA κB γ lam).canonicalEquilibrium i =
      if i = 0 then κA / (4 * γ) else κB / (4 * γ) := by
  rw [RegulatoryNetwork.canonicalEquilibrium_apply, twoGeneOscillator_inDegree]
  fin_cases i <;> simp [twoGeneOscillator] <;> ring

/-- Self-consistency of `twoGeneOscillator` (`eq:hopf_thetaAB`). -/
theorem twoGeneOscillator_isSelfConsistent (κA κB γ lam : ℝ) :
    (twoGeneOscillator κA κB γ lam).IsSelfConsistent := by
  rw [RegulatoryNetwork.isSelfConsistent_iff]
  intro i j _
  rw [twoGeneOscillator_canonicalEquilibrium]
  rfl

/-- Strict positivity `HasPosParams` for `twoGeneOscillator` when `0 < κA, κB, γ, lam`. -/
theorem twoGeneOscillator_hasPosParams {κA κB γ lam : ℝ} (hκA : 0 < κA) (hκB : 0 < κB)
    (hγ : 0 < γ) (hlam : 0 < lam) : (twoGeneOscillator κA κB γ lam).HasPosParams := by
  refine ⟨hlam, fun i ↦ ?_, fun _ ↦ hγ, fun i j ↦ ?_⟩
  · fin_cases i
    · exact hκA
    · exact hκB
  · fin_cases j
    · dsimp [twoGeneOscillator]; positivity
    · dsimp [twoGeneOscillator]; positivity

end OscillatorMotif

/-! ### 2. Explicit Four Formulations on the Two-Gene Motif (`subsec:hopf_four`) -/

section FourFormulations

/-- Product-of-logistics ODE right-hand side (`eq:hopf_prod_A`, `eq:hopf_prod_B`). -/
theorem twoGeneOscillator_prodVecField_apply (κA κB γ lam : ℝ) (x : Fin 2 → ℝ) :
    let G := twoGeneOscillator κA κB γ lam
    let θA := κA / (4 * γ)
    let θB := κB / (4 * γ)
    G.prodVecField x 0 =
      κA * (Real.sigmoid (lam * (x 0 - θA)) * Real.sigmoid (lam * (θB - x 1))) - γ * x 0 ∧
    G.prodVecField x 1 =
      κB * (Real.sigmoid (lam * (x 1 - θB)) * Real.sigmoid (lam * (x 0 - θA))) - γ * x 1 := by
  intro G θA θB
  obtain ⟨ha0, hr0, ha1, hr1⟩ := twoGeneOscillator_activators_repressors κA κB γ lam
  constructor
  · rw [RegulatoryNetwork.prodVecField_apply, RegulatoryNetwork.prodReg_def, ha0, hr0,
      Finset.prod_singleton, Finset.prod_singleton]
    rfl
  · rw [RegulatoryNetwork.prodVecField_apply, RegulatoryNetwork.prodReg_def, ha1, hr1,
      Finset.prod_empty, mul_one, Fin.prod_univ_two]
    dsimp only [G, twoGeneOscillator]
    simp only [logisticAct_def, one_ne_zero, ↓reduceIte, Matrix.of_apply]
    rw [mul_comm (Real.sigmoid (lam * (x 0 - θA)))]

/-- Signed weighted sums `S_A = (A - θ_A) - (B - θ_B)` and `S_B = (B - θ_B) + (A - θ_A)` and
combinatorial bias `-log 3 / λ` (`subsec:hopf_four`). -/
theorem twoGeneOscillator_weightedSum_and_bias (κA κB γ lam : ℝ) (x : Fin 2 → ℝ) :
    let G := twoGeneOscillator κA κB γ lam
    let θA := κA / (4 * γ)
    let θB := κB / (4 * γ)
    G.weightedSum 0 x = (x 0 - θA) - (x 1 - θB) ∧
      G.weightedSum 1 x = (x 1 - θB) + (x 0 - θA) ∧
      ∀ i : Fin 2, G.bcwBias i = -Real.log 3 / lam := by
  intro G θA θB
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · rw [RegulatoryNetwork.weightedSum_def, Fin.sum_univ_two]
    simp only [G, twoGeneOscillator, twoGeneOscillatorW, Matrix.of_apply]
    norm_num [θA, θB]; ring
  · rw [RegulatoryNetwork.weightedSum_def, Fin.sum_univ_two]
    simp only [G, twoGeneOscillator, twoGeneOscillatorW, Matrix.of_apply]
    norm_num [θA, θB]; ring
  · rw [RegulatoryNetwork.bcwBias_def, twoGeneOscillator_inDegree]
    dsimp only [G, twoGeneOscillator]
    norm_num

/-- Bias-corrected weighted ODE right-hand side (`eq:hopf_bcw`). -/
theorem twoGeneOscillator_bcwVecField_apply (κA κB γ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (x : Fin 2 → ℝ) :
    let G := twoGeneOscillator κA κB γ lam
    let SA := (x 0 - κA / (4 * γ)) - (x 1 - κB / (4 * γ))
    let SB := (x 1 - κB / (4 * γ)) + (x 0 - κA / (4 * γ))
    G.bcwVecField x 0 = κA * (1 / (1 + 3 * Real.exp (-lam * SA))) - γ * x 0 ∧
      G.bcwVecField x 1 = κB * (1 / (1 + 3 * Real.exp (-lam * SB))) - γ * x 1 := by
  intro G SA SB
  obtain ⟨hSA, hSB, _⟩ := twoGeneOscillator_weightedSum_and_bias κA κB γ lam x
  have hb0 : G.bcwReg 0 x = 1 / (1 + 3 * Real.exp (-lam * SA)) := by
    rw [G.bcwReg_eq_one_div (by rw [twoGeneOscillator_inDegree]; omega) hlam x,
      twoGeneOscillator_inDegree, hSA]
    simp [G, twoGeneOscillator, SA]
    norm_num [neg_mul]
  have hb1 : G.bcwReg 1 x = 1 / (1 + 3 * Real.exp (-lam * SB)) := by
    rw [G.bcwReg_eq_one_div (by rw [twoGeneOscillator_inDegree]; omega) hlam x,
      twoGeneOscillator_inDegree, hSB]
    simp [G, twoGeneOscillator, SB]
    norm_num [neg_mul]
  exact ⟨by rw [RegulatoryNetwork.bcwVecField_apply, hb0]; rfl,
    by rw [RegulatoryNetwork.bcwVecField_apply, hb1]; rfl⟩

/-- Unbiased weighted-logistic ODE right-hand side (`eq:hopf_wgt`). -/
theorem twoGeneOscillator_wgtVecField_apply (κA κB γ lam : ℝ) (x : Fin 2 → ℝ) :
    let G := twoGeneOscillator κA κB γ lam
    let SA := (x 0 - κA / (4 * γ)) - (x 1 - κB / (4 * γ))
    let SB := (x 1 - κB / (4 * γ)) + (x 0 - κA / (4 * γ))
    G.wgtVecField x 0 = κA * (1 / (1 + Real.exp (-lam * SA))) - γ * x 0 ∧
      G.wgtVecField x 1 = κB * (1 / (1 + Real.exp (-lam * SB))) - γ * x 1 := by
  intro G SA SB
  obtain ⟨hSA, hSB, _⟩ := twoGeneOscillator_weightedSum_and_bias κA κB γ lam x
  refine ⟨?_, ?_⟩
  · rw [RegulatoryNetwork.wgtVecField_apply, RegulatoryNetwork.wgtReg_def, hSA,
      Real.sigmoid_def, one_div]
    simp [G, twoGeneOscillator, SA, neg_mul]
  · rw [RegulatoryNetwork.wgtVecField_apply, RegulatoryNetwork.wgtReg_def, hSB,
      Real.sigmoid_def, one_div]
    simp [G, twoGeneOscillator, SB, neg_mul]

/-- Canonical Samuilik thresholds collapse to `θ_A^S = 0` and `θ_B^S = 1` (`subsec:hopf_four`). -/
theorem twoGeneOscillator_samuilikCanonicalThreshold :
    samuilikCanonicalThreshold twoGeneOscillatorW 0 = 0 ∧
      samuilikCanonicalThreshold twoGeneOscillatorW 1 = 1 := by
  constructor
  · rw [samuilikCanonicalThreshold_def, Fin.sum_univ_two]
    simp [twoGeneOscillatorW]
  · rw [samuilikCanonicalThreshold_def, Fin.sum_univ_two]
    simp [twoGeneOscillatorW]; norm_num

/-- Explicit Samuilik weighted-sum ODE right-hand side (`eq:hopf_sam`). -/
theorem twoGeneOscillator_samuilikVecField_apply (κA κB γ lam : ℝ) (x : Fin 2 → ℝ) :
    let G := twoGeneOscillator κA κB γ lam
    let V := samuilikVecField G.κ G.γ (fun _ ↦ lam) twoGeneOscillatorW
      (samuilikCanonicalThreshold twoGeneOscillatorW)
    V x 0 = κA * (1 / (1 + Real.exp (-lam * (x 0 - x 1)))) - γ * x 0 ∧
      V x 1 = κB * (1 / (1 + Real.exp (-lam * (x 0 + x 1 - 1)))) - γ * x 1 := by
  intro G V
  obtain ⟨hθ0, hθ1⟩ := twoGeneOscillator_samuilikCanonicalThreshold
  refine ⟨?_, ?_⟩
  · simp only [V, samuilikVecField_apply, samuilikReg_def, hθ0, Fin.sum_univ_two,
      twoGeneOscillatorW_apply, Real.sigmoid_def, one_div]
    simp only [G, twoGeneOscillator, ↓reduceIte, one_ne_zero, one_mul, neg_one_mul, sub_zero]
    congr 2; ring_nf
  · simp only [V, samuilikVecField_apply, samuilikReg_def, hθ1, Fin.sum_univ_two,
      twoGeneOscillatorW_apply, Real.sigmoid_def, one_div]
    simp only [G, twoGeneOscillator, one_ne_zero, ↓reduceIte, one_mul]
    congr 2; ring_nf

end FourFormulations

/-! ### 3. Equilibrium Structure Across the Four Formulations (`subsec:hopf_equilibria`) -/

section EquilibriumComparison

/-- Both `prodVecField` and `bcwVecField` share `x^* = (κA/(4γ), κB/(4γ))` as an equilibrium with
regulatory value `1/4` (`subsec:hopf_equilibria`). -/
theorem twoGeneOscillator_shared_equilibrium (κA κB γ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hγ : γ ≠ 0) :
    let G := twoGeneOscillator κA κB γ lam
    let xstar := G.canonicalEquilibrium
    (∀ i : Fin 2, G.prodReg i xstar = 1 / 4 ∧ G.bcwReg i xstar = 1 / 4) ∧
      G.prodVecField xstar = 0 ∧ G.bcwVecField xstar = 0 := by
  intro G xstar
  have hSC := twoGeneOscillator_isSelfConsistent κA κB γ lam
  have hm : ∀ i : Fin 2, 1 ≤ G.inDegree i := fun i ↦ by rw [twoGeneOscillator_inDegree]; omega
  refine ⟨fun i ↦ ?_, G.prodVecField_canonicalEquilibrium hSC fun _ ↦ hγ,
    G.bcwVecField_canonicalEquilibrium hSC hm hlam fun _ ↦ hγ⟩
  have hp := G.prodReg_canonicalEquilibrium hSC i
  have hb := G.bcwReg_canonicalEquilibrium hSC (hm i) hlam
  rw [twoGeneOscillator_inDegree] at hp hb
  norm_num at hp hb
  exact ⟨hp, hb⟩

/-- Unbiased weighted-logistic equilibrium mismatch (`subsec:hopf_equilibria`): at `x^*`,
`S_A = S_B = 0` so `f^{wgt}(x^*) = 1/2 ≠ 1/4` and `F^{wgt}(x^*) = (κA/4, κB/4)`. -/
theorem twoGeneOscillator_wgt_equilibrium_mismatch (κA κB γ lam : ℝ) (hγ : γ ≠ 0) :
    let G := twoGeneOscillator κA κB γ lam
    let xstar := G.canonicalEquilibrium
    (∀ i : Fin 2, G.weightedSum i xstar = 0 ∧ G.wgtReg i xstar = 1 / 2 ∧
        G.wgtReg i xstar ≠ (1 / 4 : ℝ)) ∧
      G.wgtVecField xstar 0 = κA / 4 ∧ G.wgtVecField xstar 1 = κB / 4 ∧
      (κA ≠ 0 ∨ κB ≠ 0 → G.wgtVecField xstar ≠ 0) := by
  intro G xstar
  have hSC := twoGeneOscillator_isSelfConsistent κA κB γ lam
  have hcp := G.isCriticalPointAt_canonicalEquilibrium hSC
  have hreg : ∀ i : Fin 2, G.weightedSum i xstar = 0 ∧ G.wgtReg i xstar = 1 / 2 ∧
      G.wgtReg i xstar ≠ (1 / 4 : ℝ) := fun i ↦ by
    refine ⟨G.weightedSum_at_criticalPoint (hcp i), G.wgtReg_at_criticalPoint (hcp i), ?_⟩
    rw [G.wgtReg_at_criticalPoint (hcp i)]; norm_num
  have h0 : G.wgtVecField xstar 0 = κA / 4 := by
    rw [RegulatoryNetwork.wgtVecField_apply, (hreg 0).2.1]
    change (twoGeneOscillator κA κB γ lam).κ 0 * (1 / 2) -
      (twoGeneOscillator κA κB γ lam).γ 0 *
        (twoGeneOscillator κA κB γ lam).canonicalEquilibrium 0 = κA / 4
    rw [twoGeneOscillator_canonicalEquilibrium]
    simp only [↓reduceIte]
    change κA * (1 / 2) - γ * (κA / (4 * γ)) = κA / 4
    field_simp [hγ]; ring
  have h1 : G.wgtVecField xstar 1 = κB / 4 := by
    rw [RegulatoryNetwork.wgtVecField_apply, (hreg 1).2.1]
    change (twoGeneOscillator κA κB γ lam).κ 1 * (1 / 2) -
      (twoGeneOscillator κA κB γ lam).γ 1 *
        (twoGeneOscillator κA κB γ lam).canonicalEquilibrium 1 = κB / 4
    rw [twoGeneOscillator_canonicalEquilibrium]
    simp only [one_ne_zero, ↓reduceIte]
    change κB * (1 / 2) - γ * (κB / (4 * γ)) = κB / 4
    field_simp [hγ]; ring
  refine ⟨hreg, h0, h1, fun hne heq ↦ ?_⟩
  rcases hne with hA | hB
  · have h0z : G.wgtVecField xstar 0 = 0 := congrFun heq 0
    rw [h0] at h0z; exact hA (by linarith)
  · have h1z : G.wgtVecField xstar 1 = 0 := congrFun heq 1
    rw [h1] at h1z; exact hB (by linarith)

/-- The canonical threshold point `(1/2, 1/2)` is a Samuilik equilibrium iff `κA = γ ∧ κB = γ`
(`subsec:hopf_equilibria`). -/
theorem twoGeneOscillator_samuilik_half_eq_iff (κA κB γ lam : ℝ) :
    let G := twoGeneOscillator κA κB γ lam
    let V := samuilikVecField G.κ G.γ (fun _ ↦ lam) twoGeneOscillatorW
      (samuilikCanonicalThreshold twoGeneOscillatorW)
    V (fun _ ↦ 1 / 2) = 0 ↔ κA = γ ∧ κB = γ := by
  intro G V
  obtain ⟨hV0, hV1⟩ := twoGeneOscillator_samuilikVecField_apply κA κB γ lam (fun _ ↦ 1 / 2)
  change V (fun _ ↦ 1 / 2) 0 = _ at hV0
  change V (fun _ ↦ 1 / 2) 1 = _ at hV1
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.zero_apply] at h0 h1
    rw [hV0] at h0
    rw [hV1] at h1
    norm_num at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    ext i
    fin_cases i
    · change V (fun _ ↦ 1 / 2) 0 = 0; rw [hV0]; norm_num
    · change V (fun _ ↦ 1 / 2) 1 = 0; rw [hV1]; norm_num

/-- General nonlinear Samuilik equilibrium characterization (`subsec:hopf_equilibria`): for `γ ≠ 0`,
`V^{sam}(x) = 0` iff `A = κA σ(λ(A - B)) / γ` and `B = κB σ(λ(A + B - 1)) / γ`. -/
theorem twoGeneOscillator_samuilik_eq_iff (κA κB γ lam : ℝ) (hγ : γ ≠ 0) (x : Fin 2 → ℝ) :
    let G := twoGeneOscillator κA κB γ lam
    let V := samuilikVecField G.κ G.γ (fun _ ↦ lam) twoGeneOscillatorW
      (samuilikCanonicalThreshold twoGeneOscillatorW)
    V x = 0 ↔
      x 0 = κA * Real.sigmoid (lam * (x 0 - x 1)) / γ ∧
        x 1 = κB * Real.sigmoid (lam * (x 0 + x 1 - 1)) / γ := by
  intro G V
  obtain ⟨hV0, hV1⟩ := twoGeneOscillator_samuilikVecField_apply κA κB γ lam x
  change V x 0 = _ at hV0
  change V x 1 = _ at hV1
  have hs0 : Real.sigmoid (lam * (x 0 - x 1)) = 1 / (1 + Real.exp (-lam * (x 0 - x 1))) := by
    rw [Real.sigmoid_def, one_div, show -(lam * (x 0 - x 1)) = -lam * (x 0 - x 1) by ring]
  have hs1 :
      Real.sigmoid (lam * (x 0 + x 1 - 1)) = 1 / (1 + Real.exp (-lam * (x 0 + x 1 - 1))) := by
    rw [Real.sigmoid_def, one_div,
      show -(lam * (x 0 + x 1 - 1)) = -lam * (x 0 + x 1 - 1) by ring]
  rw [← hs0] at hV0
  rw [← hs1] at hV1
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.zero_apply] at h0 h1
    rw [hV0] at h0
    rw [hV1] at h1
    exact ⟨by field_simp [hγ]; linarith, by field_simp [hγ]; linarith⟩
  · rintro ⟨hx0, hx1⟩
    ext i
    fin_cases i
    · change V x 0 = 0
      rw [hV0, (congrArg (γ * ·) hx0).trans (mul_div_cancel₀ _ hγ), sub_self]
    · change V x 1 = 0
      rw [hV1, (congrArg (γ * ·) hx1).trans (mul_div_cancel₀ _ hγ), sub_self]

end EquilibriumComparison

/-! ### 4. Linearisation, Eigenvalues, and Hopf Bifurcation (`subsec:hopf_linearisation`) -/

section HopfLinearisation

private lemma matrix_finTwo_isHurwitzStable_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.IsHurwitzStable ↔ M.trace < 0 ∧ 0 < M.det := by
  rw [Matrix.isHurwitzStable_iff]
  have heq : ∀ μ : ℂ, aeval μ M.charpoly = (M.map Complex.ofReal).charpoly.eval μ := fun μ ↦ by
    have hmap : M.map (algebraMap ℝ ℂ) = M.map Complex.ofReal := by ext i j; simp
    rw [← hmap, ← Polynomial.eval_map_algebraMap, Matrix.charpoly_map]
  simp_rw [heq]
  exact ODE.forall_re_neg_of_charpoly_finTwo_iff M

/-- Synthesis-weighted interaction matrix `K W` for `K = diag(κA, κB)` and `W = [[1, -1], [1, 1]]`
(`subsec:hopf_linearisation`). -/
@[nolint defsWithUnderscore]
def twoGeneOscillatorCoeffMatrix (κA κB : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun i ↦ if i = 0 then κA else κB) * twoGeneOscillatorW

lemma twoGeneOscillatorCoeffMatrix_apply (κA κB : ℝ) (i j : Fin 2) :
    twoGeneOscillatorCoeffMatrix κA κB i j =
      if i = 0 then (if j = 0 then κA else -κA) else κB := by
  rw [twoGeneOscillatorCoeffMatrix, Matrix.diagonal_mul, twoGeneOscillatorW_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Trace and determinant of `K W`: `tr(K W) = κA + κB` and `det(K W) = 2 κA κB`. -/
theorem twoGeneOscillatorCoeffMatrix_trace_det (κA κB : ℝ) :
    (twoGeneOscillatorCoeffMatrix κA κB).trace = κA + κB ∧
      (twoGeneOscillatorCoeffMatrix κA κB).det = 2 * κA * κB := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [twoGeneOscillatorCoeffMatrix_apply]
  norm_num; ring

/-- Moderate-asymmetry equivalence (`subsec:hopf_linearisation`): for `0 < κB`,
`3 - 2 √2 < κA / κB < 3 + 2 √2 ↔ 0 < 8 κA κB - (κA + κB)^2`. -/
theorem moderate_asymmetry_iff {κA κB : ℝ} (hκB : 0 < κB) :
    (3 - 2 * Real.sqrt 2 < κA / κB ∧ κA / κB < 3 + 2 * Real.sqrt 2) ↔
      0 < 8 * κA * κB - (κA + κB) ^ 2 := by
  have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hid : 8 * κA * κB - (κA + κB) ^ 2 =
      κB ^ 2 * (8 - (κA / κB - 3) ^ 2) := by
    field_simp [hκB.ne']
    ring
  rw [hid, mul_pos_iff_of_pos_left (sq_pos_of_pos hκB)]
  have habs : 3 - 2 * Real.sqrt 2 < κA / κB ∧ κA / κB < 3 + 2 * Real.sqrt 2 ↔
      |κA / κB - 3| < Real.sqrt 8 := by
    rw [hsqrt8, abs_lt]
    constructor <;> intro h <;> constructor <;> linarith
  rw [habs, ← Real.sqrt_sq_eq_abs]
  constructor
  · intro h
    have hsq := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rw [Real.sq_sqrt (sq_nonneg _), Real.sq_sqrt (by norm_num)] at hsq
    linarith
  · intro h
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

/-- Product-of-logistics Hopf threshold `λ^{prod}_{Hopf} = 16 γ / (κA + κB)`
(`eq:hopf_threshold_prod`). -/
@[nolint defsWithUnderscore]
noncomputable def hopfThresholdProd (κA κB γ : ℝ) : ℝ := 16 * γ / (κA + κB)

/-- Bias-corrected weighted Hopf threshold `λ^{bcw}_{Hopf} = 32 γ / (3 (κA + κB))`
(`eq:hopf_threshold_bcw`). -/
@[nolint defsWithUnderscore]
noncomputable def hopfThresholdBcw (κA κB γ : ℝ) : ℝ := 32 * γ / (3 * (κA + κB))

/-- The bcw Hopf threshold is exactly `2 / 3` of the product Hopf threshold. -/
theorem hopfThresholdBcw_eq_two_thirds_prod (κA κB γ : ℝ) :
    hopfThresholdBcw κA κB γ = (2 / 3 : ℝ) * hopfThresholdProd κA κB γ := by
  rw [hopfThresholdBcw, hopfThresholdProd, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- Closed-form eigenvalue `μ^{prod}_±` (`s = ±1`) of the product Jacobian at `x^*`. -/
@[nolint defsWithUnderscore]
noncomputable def twoGeneOscillatorEigProd (κA κB γ lam s : ℝ) : ℂ :=
  (((-γ + lam * (κA + κB) / 16 : ℝ) : ℂ)) +
    (s : ℂ) * Complex.I * (((lam * Real.sqrt (8 * κA * κB - (κA + κB) ^ 2) / 16 : ℝ) : ℂ))

/-- Closed-form eigenvalue `μ^{bcw}_±` (`s = ±1`) of the bcw Jacobian at `x^*`. -/
@[nolint defsWithUnderscore]
noncomputable def twoGeneOscillatorEigBcw (κA κB γ lam s : ℝ) : ℂ :=
  (((-γ + 3 * lam * (κA + κB) / 32 : ℝ) : ℂ)) +
    (s : ℂ) * Complex.I * (((3 * lam * Real.sqrt (8 * κA * κB - (κA + κB) ^ 2) / 32 : ℝ) : ℂ))

@[simp]
lemma twoGeneOscillatorEigProd_re (κA κB γ lam s : ℝ) :
    (twoGeneOscillatorEigProd κA κB γ lam s).re = -γ + lam * (κA + κB) / 16 := by
  simp [twoGeneOscillatorEigProd]

@[simp]
lemma twoGeneOscillatorEigProd_im (κA κB γ lam s : ℝ) :
    (twoGeneOscillatorEigProd κA κB γ lam s).im =
      s * (lam * Real.sqrt (8 * κA * κB - (κA + κB) ^ 2) / 16) := by
  simp [twoGeneOscillatorEigProd]

@[simp]
lemma twoGeneOscillatorEigBcw_re (κA κB γ lam s : ℝ) :
    (twoGeneOscillatorEigBcw κA κB γ lam s).re = -γ + 3 * lam * (κA + κB) / 32 := by
  simp [twoGeneOscillatorEigBcw]

@[simp]
lemma twoGeneOscillatorEigBcw_im (κA κB γ lam s : ℝ) :
    (twoGeneOscillatorEigBcw κA κB γ lam s).im =
      s * (3 * lam * Real.sqrt (8 * κA * κB - (κA + κB) ^ 2) / 32) := by
  simp [twoGeneOscillatorEigBcw]

/-- Exact Jacobian of `prodVecField` at `x^*`: `J^{prod}(x^*) = -γ I + (λ / 8) K W`
(`subsec:hopf_linearisation`). -/
theorem twoGeneOscillator_prodJacobian (κA κB γ lam : ℝ) :
    let G := twoGeneOscillator κA κB γ lam
    G.prodJacobian G.canonicalEquilibrium =
      -(γ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
        (lam / 8) • twoGeneOscillatorCoeffMatrix κA κB := by
  intro G
  have hcp := G.isCriticalPointAt_canonicalEquilibrium
    (twoGeneOscillator_isSelfConsistent κA κB γ lam)
  have hunit := twoGeneOscillator_isUnitMagnitude κA κB γ lam
  ext i l
  rw [G.prodJacobian_apply G.canonicalEquilibrium i l]
  have hl : l ∈ G.regulators i := by rw [twoGeneOscillator_regulators]; exact Finset.mem_univ l
  rw [G.fderiv_prodReg_apply_single_at_criticalPoint hl (hcp i), twoGeneOscillator_inDegree]
  have hwabs : |G.w i l| = 1 := hunit i l (G.mem_regulators_iff.mp hl)
  have hwsign : (if 0 < G.w i l then (1 : ℝ) else -1) = G.w i l := by
    split_ifs with hpos
    · rw [abs_of_pos hpos] at hwabs; exact hwabs.symm
    · have hneg : G.w i l < 0 := lt_of_le_of_ne (not_lt.mp hpos) (G.mem_regulators_iff.mp hl)
      rw [abs_of_neg hneg] at hwabs; linarith
  rw [hwsign]
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    twoGeneOscillatorCoeffMatrix_apply]
  fin_cases i <;> fin_cases l <;>
    simp [G, twoGeneOscillator, twoGeneOscillatorW] <;> ring

/-- Exact Jacobian of `bcwVecField` at `x^*` (`subsec:hopf_linearisation`):
`J^{bcw}(x^*) = (3 / 2) J^{prod}(x^*) + (γ / 2) I = -γ I + (3 λ / 16) K W`. -/
theorem twoGeneOscillator_bcwJacobian (κA κB γ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    let G := twoGeneOscillator κA κB γ lam
    G.bcwJacobian G.canonicalEquilibrium =
        (3 / 2 : ℝ) • G.prodJacobian G.canonicalEquilibrium +
          (γ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      G.bcwJacobian G.canonicalEquilibrium =
        -(γ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
          (3 * lam / 16) • twoGeneOscillatorCoeffMatrix κA κB := by
  intro G
  have hcp := G.isCriticalPointAt_canonicalEquilibrium
    (twoGeneOscillator_isSelfConsistent κA κB γ lam)
  have hB := G.bcwJacobian_homogeneous (twoGeneOscillator_isUnitMagnitude κA κB γ lam)
    (m := 2) (by norm_num) (twoGeneOscillator_inDegree κA κB γ lam) hlam (fun _ ↦ rfl) hcp
  have hs : slopeRatio 2 = 3 / 2 := (slopeRatio_examples).1
  have hz : (1 - (2 : ℝ) ^ (1 - ((2 : ℕ) : ℤ))) = 1 / 2 := by norm_num
  rw [hs, hz] at hB
  have hB' : G.bcwJacobian G.canonicalEquilibrium =
      (3 / 2 : ℝ) • G.prodJacobian G.canonicalEquilibrium +
        (γ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simpa [one_div_mul_eq_div, div_eq_mul_inv, mul_comm] using hB
  refine ⟨hB', ?_⟩
  rw [hB', twoGeneOscillator_prodJacobian]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoGeneOscillatorCoeffMatrix_apply] <;> ring

private lemma prodJacobian_trace_det (κA κB γ lam : ℝ) :
    let Jp := (twoGeneOscillator κA κB γ lam).prodJacobian
      (twoGeneOscillator κA κB γ lam).canonicalEquilibrium
    Jp.trace = -2 * γ + lam * (κA + κB) / 8 ∧
      Jp.det = γ ^ 2 - lam * γ * (κA + κB) / 8 + lam ^ 2 * κA * κB / 32 := by
  intro Jp
  have hJp := twoGeneOscillator_prodJacobian κA κB γ lam
  dsimp only at hJp
  dsimp only [Jp]
  rw [hJp, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    twoGeneOscillatorCoeffMatrix_apply]
  norm_num
  constructor <;> ring

private lemma bcwJacobian_trace_det (κA κB γ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    let Jb := (twoGeneOscillator κA κB γ lam).bcwJacobian
      (twoGeneOscillator κA κB γ lam).canonicalEquilibrium
    Jb.trace = -2 * γ + 3 * lam * (κA + κB) / 16 ∧
      Jb.det = γ ^ 2 - 3 * lam * γ * (κA + κB) / 16 + 9 * lam ^ 2 * κA * κB / 128 := by
  intro Jb
  have hJb := (twoGeneOscillator_bcwJacobian κA κB γ hlam).2
  dsimp only [Jb]
  rw [hJb, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    twoGeneOscillatorCoeffMatrix_apply]
  norm_num
  constructor <;> ring

private lemma charpoly_finTwo_roots_eq {M : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (htr : M.trace = 2 * a) (hdet : M.det = a ^ 2 + b ^ 2) (μ : ℂ) :
    aeval μ M.charpoly = 0 ↔
      μ = ((a : ℂ) + Complex.I * (b : ℂ)) ∨ μ = ((a : ℂ) - Complex.I * (b : ℂ)) := by
  rw [Matrix.charpoly_fin_two, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, aeval_C,
    Complex.coe_algebraMap, htr, hdet]
  have hfac : μ ^ 2 - ((2 * a : ℝ) : ℂ) * μ + ((a ^ 2 + b ^ 2 : ℝ) : ℂ) =
      (μ - ((a : ℂ) + Complex.I * (b : ℂ))) * (μ - ((a : ℂ) - Complex.I * (b : ℂ))) := by
    push_cast
    linear_combination ((b : ℂ) ^ 2) * (by simp [Complex.I_sq] : Complex.I ^ 2 + 1 = 0)
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Complete eigenvalue characterization and `3/2` frequency amplification at `x^*`
(`subsec:hopf_linearisation`, `eq:hopf_threshold_prod`, `eq:hopf_threshold_bcw`). -/
theorem twoGeneOscillator_eigenvalues (κA κB γ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hdisc : 0 ≤ 8 * κA * κB - (κA + κB) ^ 2) :
    let G := twoGeneOscillator κA κB γ lam
    let xstar := G.canonicalEquilibrium
    let Jp := G.prodJacobian xstar
    let Jb := G.bcwJacobian xstar
    (∀ μ : ℂ, aeval μ Jp.charpoly = 0 ↔
      μ = twoGeneOscillatorEigProd κA κB γ lam 1 ∨
        μ = twoGeneOscillatorEigProd κA κB γ lam (-1)) ∧
    (∀ μ : ℂ, aeval μ Jb.charpoly = 0 ↔
      μ = twoGeneOscillatorEigBcw κA κB γ lam 1 ∨
        μ = twoGeneOscillatorEigBcw κA κB γ lam (-1)) ∧
    (∀ s : ℝ, twoGeneOscillatorEigBcw κA κB γ lam s =
      (3 / 2 : ℂ) * twoGeneOscillatorEigProd κA κB γ lam s + ((γ / 2 : ℝ) : ℂ)) ∧
    (twoGeneOscillatorEigBcw κA κB γ lam 1).im =
      (3 / 2 : ℝ) * (twoGeneOscillatorEigProd κA κB γ lam 1).im ∧
    (0 < κA + κB →
      ((twoGeneOscillatorEigProd κA κB γ lam 1).re < 0 ↔ lam < hopfThresholdProd κA κB γ) ∧
      ((twoGeneOscillatorEigProd κA κB γ lam 1).re = 0 ↔ lam = hopfThresholdProd κA κB γ) ∧
      ((twoGeneOscillatorEigBcw κA κB γ lam 1).re < 0 ↔ lam < hopfThresholdBcw κA κB γ) ∧
      ((twoGeneOscillatorEigBcw κA κB γ lam 1).re = 0 ↔ lam = hopfThresholdBcw κA κB γ) ∧
      (0 < (twoGeneOscillatorEigBcw κA κB γ lam 1).re ↔ hopfThresholdBcw κA κB γ < lam)) := by
  intro G xstar Jp Jb
  have hsq : Real.sqrt (8 * κA * κB - (κA + κB) ^ 2) ^ 2 = 8 * κA * κB - (κA + κB) ^ 2 :=
    Real.sq_sqrt hdisc
  obtain ⟨htr_p, hdet_p⟩ := prodJacobian_trace_det κA κB γ lam
  obtain ⟨htr_b, hdet_b⟩ := bcwJacobian_trace_det κA κB γ hlam
  have hJp_roots : ∀ μ : ℂ, aeval μ Jp.charpoly = 0 ↔
      μ = twoGeneOscillatorEigProd κA κB γ lam 1 ∨
        μ = twoGeneOscillatorEigProd κA κB γ lam (-1) := fun μ ↦ by
    have htr2 : Jp.trace = 2 * (-γ + lam * (κA + κB) / 16) := by linarith
    have hdet2 : Jp.det = (-γ + lam * (κA + κB) / 16) ^ 2 +
        (lam * Real.sqrt (8 * κA * κB - (κA + κB) ^ 2) / 16) ^ 2 := by
      calc Jp.det = γ ^ 2 - lam * γ * (κA + κB) / 8 + lam ^ 2 * κA * κB / 32 := hdet_p
        _ = (-γ + lam * (κA + κB) / 16) ^ 2 +
            lam ^ 2 * (8 * κA * κB - (κA + κB) ^ 2) / 256 := by ring
        _ = (-γ + lam * (κA + κB) / 16) ^ 2 +
            (lam * Real.sqrt (8 * κA * κB - (κA + κB) ^ 2) / 16) ^ 2 := by
          rw [div_pow, mul_pow, hsq]; ring
    simpa [twoGeneOscillatorEigProd, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using
      charpoly_finTwo_roots_eq htr2 hdet2 μ
  have hJb_roots : ∀ μ : ℂ, aeval μ Jb.charpoly = 0 ↔
      μ = twoGeneOscillatorEigBcw κA κB γ lam 1 ∨
        μ = twoGeneOscillatorEigBcw κA κB γ lam (-1) := fun μ ↦ by
    have htr2 : Jb.trace = 2 * (-γ + 3 * lam * (κA + κB) / 32) := by linarith
    have hdet2 : Jb.det = (-γ + 3 * lam * (κA + κB) / 32) ^ 2 +
        (3 * lam * Real.sqrt (8 * κA * κB - (κA + κB) ^ 2) / 32) ^ 2 := by
      calc Jb.det = γ ^ 2 - 3 * lam * γ * (κA + κB) / 16 + 9 * lam ^ 2 * κA * κB / 128 := hdet_b
        _ = (-γ + 3 * lam * (κA + κB) / 32) ^ 2 +
            9 * lam ^ 2 * (8 * κA * κB - (κA + κB) ^ 2) / 1024 := by ring
        _ = (-γ + 3 * lam * (κA + κB) / 32) ^ 2 +
            (3 * lam * Real.sqrt (8 * κA * κB - (κA + κB) ^ 2) / 32) ^ 2 := by
          rw [div_pow, mul_pow, mul_pow, hsq]; ring
    simpa [twoGeneOscillatorEigBcw, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using
      charpoly_finTwo_roots_eq htr2 hdet2 μ
  have hmap : ∀ s : ℝ, twoGeneOscillatorEigBcw κA κB γ lam s =
      (3 / 2 : ℂ) * twoGeneOscillatorEigProd κA κB γ lam s + ((γ / 2 : ℝ) : ℂ) := fun s ↦ by
    simp only [twoGeneOscillatorEigBcw, twoGeneOscillatorEigProd]
    push_cast; ring
  have him : (twoGeneOscillatorEigBcw κA κB γ lam 1).im =
      (3 / 2 : ℝ) * (twoGeneOscillatorEigProd κA κB γ lam 1).im := by
    simp [twoGeneOscillatorEigBcw, twoGeneOscillatorEigProd]; ring
  refine ⟨hJp_roots, hJb_roots, hmap, him, fun hsum ↦ ?_⟩
  simp only [twoGeneOscillatorEigProd_re, twoGeneOscillatorEigBcw_re,
    hopfThresholdProd, hopfThresholdBcw]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro h
    · rw [lt_div_iff₀ hsum]; linarith
    · rw [lt_div_iff₀ hsum] at h; linarith
  · constructor <;> intro h
    · rw [eq_div_iff hsum.ne']; linarith
    · rw [eq_div_iff hsum.ne'] at h; linarith
  · constructor <;> intro h
    · rw [lt_div_iff₀ (by positivity)]; linarith
    · rw [lt_div_iff₀ (by positivity)] at h; linarith
  · constructor <;> intro h
    · rw [eq_div_iff (by positivity)]; linarith
    · rw [eq_div_iff (by positivity)] at h; linarith
  · constructor <;> intro h
    · rw [div_lt_iff₀ (by positivity)]; linarith
    · rw [div_lt_iff₀ (by positivity)] at h; linarith

/-- Complete Hopf stability dichotomy on `twoGeneOscillator` (`subsec:hopf_linearisation`):
under `0 < κA, κB, γ, lam` and moderate asymmetry `0 < 8 κA κB - (κA + κB)^2`:
- `0 < λ^{bcw}_{Hopf} < λ^{prod}_{Hopf}` with `λ^{bcw}_{Hopf} = (2/3) λ^{prod}_{Hopf}`;
- `J^{prod}(x^*)` is Hurwitz stable iff `λ < λ^{prod}_{Hopf}`, and `J^{bcw}(x^*)` is Hurwitz
  stable iff `λ < λ^{bcw}_{Hopf}`;
- in the intermediate regime `λ^{bcw}_{Hopf} ≤ λ < λ^{prod}_{Hopf}`, `J^{prod}(x^*)` is Hurwitz
  stable and `prodVecField` exhibits Poincaré–Lyapunov local exponential convergence onto `x^*`,
  whereas `J^{bcw}(x^*)` is NOT Hurwitz stable (with `0 < Re(μ^{bcw})` for `λ^{bcw}_{Hopf} < λ`). -/
theorem twoGeneOscillator_hurwitz_bifurcation {κA κB γ lam : ℝ} (hκA : 0 < κA) (hκB : 0 < κB)
    (hγ : 0 < γ) (hlam : 0 < lam) (hdisc : 0 < 8 * κA * κB - (κA + κB) ^ 2) :
    let G := twoGeneOscillator κA κB γ lam
    let xstar := G.canonicalEquilibrium
    let Jp := G.prodJacobian xstar
    let Jb := G.bcwJacobian xstar
    (0 < hopfThresholdBcw κA κB γ ∧
      hopfThresholdBcw κA κB γ < hopfThresholdProd κA κB γ) ∧
    (Jp.IsHurwitzStable ↔ lam < hopfThresholdProd κA κB γ) ∧
    (Jb.IsHurwitzStable ↔ lam < hopfThresholdBcw κA κB γ) ∧
    (hopfThresholdBcw κA κB γ ≤ lam → lam < hopfThresholdProd κA κB γ →
      Jp.IsHurwitzStable ∧ ¬ Jb.IsHurwitzStable ∧
      (hopfThresholdBcw κA κB γ < lam →
        0 < (twoGeneOscillatorEigBcw κA κB γ lam 1).re) ∧
      ∀ r > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (G.prodVecField (x t)) (Set.Ici 0) t) →
          ‖x 0 - xstar‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖x t - xstar‖ < r ∧
            ‖x t - xstar‖ ≤ K * Real.exp (-α * t) * ‖x 0 - xstar‖) := by
  intro G xstar Jp Jb
  have hsum : 0 < κA + κB := add_pos hκA hκB
  have hB_pos : 0 < hopfThresholdBcw κA κB γ := by
    rw [hopfThresholdBcw]; positivity
  have hP_pos : 0 < hopfThresholdProd κA κB γ := by
    rw [hopfThresholdProd]; positivity
  have hBP : hopfThresholdBcw κA κB γ < hopfThresholdProd κA κB γ := by
    rw [hopfThresholdBcw_eq_two_thirds_prod]; linarith
  obtain ⟨htr_p, hdet_p⟩ := prodJacobian_trace_det κA κB γ lam
  obtain ⟨htr_b, hdet_b⟩ := bcwJacobian_trace_det κA κB γ hlam.ne'
  have hdet_p_pos : 0 < Jp.det := by
    have h : Jp.det = (-γ + lam * (κA + κB) / 16) ^ 2 +
        lam ^ 2 * (8 * κA * κB - (κA + κB) ^ 2) / 256 := by linarith [hdet_p]
    rw [h]
    have h1 : 0 ≤ (-γ + lam * (κA + κB) / 16) ^ 2 := sq_nonneg _
    have h2 : 0 < lam ^ 2 * (8 * κA * κB - (κA + κB) ^ 2) / 256 := by positivity
    linarith
  have hdet_b_pos : 0 < Jb.det := by
    have h : Jb.det = (-γ + 3 * lam * (κA + κB) / 32) ^ 2 +
        9 * lam ^ 2 * (8 * κA * κB - (κA + κB) ^ 2) / 1024 := by linarith [hdet_b]
    rw [h]
    have h1 : 0 ≤ (-γ + 3 * lam * (κA + κB) / 32) ^ 2 := sq_nonneg _
    have h2 : 0 < 9 * lam ^ 2 * (8 * κA * κB - (κA + κB) ^ 2) / 1024 := by positivity
    linarith
  have hHurwitz_p : Jp.IsHurwitzStable ↔ lam < hopfThresholdProd κA κB γ := by
    rw [matrix_finTwo_isHurwitzStable_iff, and_iff_left hdet_p_pos, htr_p, hopfThresholdProd]
    constructor <;> intro h
    · rw [lt_div_iff₀ hsum]; linarith
    · rw [lt_div_iff₀ hsum] at h; linarith
  have hHurwitz_b : Jb.IsHurwitzStable ↔ lam < hopfThresholdBcw κA κB γ := by
    rw [matrix_finTwo_isHurwitzStable_iff, and_iff_left hdet_b_pos, htr_b, hopfThresholdBcw]
    constructor <;> intro h
    · rw [lt_div_iff₀ (by positivity)]; linarith
    · rw [lt_div_iff₀ (by positivity)] at h; linarith
  refine ⟨⟨hB_pos, hBP⟩, hHurwitz_p, hHurwitz_b, fun hge hlt ↦ ?_⟩
  have hJp_stable : Jp.IsHurwitzStable := hHurwitz_p.mpr hlt
  have hJb_unstable : ¬ Jb.IsHurwitzStable := by rw [hHurwitz_b]; linarith
  have hre_pos : hopfThresholdBcw κA κB γ < lam →
      0 < (twoGeneOscillatorEigBcw κA κB γ lam 1).re := by
    intro hgt
    have he := (twoGeneOscillator_eigenvalues κA κB γ hlam.ne' hdisc.le).2.2.2.2 hsum
    exact he.2.2.2.2.mpr hgt
  refine ⟨hJp_stable, hJb_unstable, hre_pos, fun r hr ↦ ?_⟩
  have hf0 : G.prodVecField xstar = 0 :=
    G.prodVecField_canonicalEquilibrium (twoGeneOscillator_isSelfConsistent κA κB γ lam)
      fun _ ↦ hγ.ne'
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr hf0
    (G.hasFDerivAt_prodVecField_matrix xstar) hJp_stable

end HopfLinearisation

/-! ### 5. Numerical Regime Illustration (`subsec:hopf_numerics`, `subsec:hopf_takeaway`) -/

section NumericalIllustration

/-- Concrete benchmark oscillator parameters (`subsec:hopf_numerics`):
`κA = 1`, `κB = 11 / 10` (`1.1`), `γ = 1`, and `lam = 13 / 2` (`6.5`). -/
@[nolint defsWithUnderscore]
noncomputable def twoGeneOscillatorNum : RegulatoryNetwork 2 :=
  twoGeneOscillator 1 (11 / 10) 1 (13 / 2)

/-- Verified mathematical predictions for the benchmark regime `(κA, κB, γ, λ) = (1, 1.1, 1, 6.5)`
(`subsec:hopf_numerics`, `subsec:hopf_takeaway`):
- `HasPosParams`, `IsUnitMagnitude`, `inDegree = 2`, `IsSelfConsistent`, and shared equilibrium
  `x^* = (1 / 4, 11 / 40)` (`(0.25, 0.275)`);
- moderate asymmetry `8 κA κB - (κA + κB)^2 = 439 / 100 > 0` and intermediate steepness
  `λ^{bcw}_{Hopf} = 320 / 63 < 13 / 2 < 160 / 21 = λ^{prod}_{Hopf}`;
- exact spectral real parts `Re(μ^{prod}) = -47 / 320 < 0` (`≈ -0.147`) and
  `Re(μ^{bcw}) = 179 / 640 > 0` (`≈ +0.280`), giving Hurwitz stability and local exponential
  convergence for `prodVecField` vs linear instability for `bcwVecField`;
- non-equilibrium at `x^*` for `wgtVecField` (`F^{wgt}(x^*) = (1/4, 11/40) ≠ 0`) and for
  `samuilikVecField` at both `(1/2, 1/2)` and `x^*`. -/
theorem twoGeneOscillatorNum_analysis :
    let G := twoGeneOscillatorNum
    let xstar := G.canonicalEquilibrium
    let Vsam := samuilikVecField G.κ G.γ (fun _ ↦ G.lam) twoGeneOscillatorW
      (samuilikCanonicalThreshold twoGeneOscillatorW)
    G.HasPosParams ∧ G.IsUnitMagnitude ∧ G.IsSelfConsistent ∧
      (xstar 0 = 1 / 4 ∧ xstar 1 = 11 / 40) ∧
      (8 * (1 : ℝ) * (11 / 10) - (1 + 11 / 10 : ℝ) ^ 2 = 439 / 100) ∧
      hopfThresholdBcw 1 (11 / 10) 1 = 320 / 63 ∧
      hopfThresholdProd 1 (11 / 10) 1 = 160 / 21 ∧
      (twoGeneOscillatorEigProd 1 (11 / 10) 1 (13 / 2) 1).re = -47 / 320 ∧
      (twoGeneOscillatorEigBcw 1 (11 / 10) 1 (13 / 2) 1).re = 179 / 640 ∧
      (G.prodVecField xstar = 0 ∧ G.bcwVecField xstar = 0) ∧
      (G.wgtVecField xstar 0 = 1 / 4 ∧ G.wgtVecField xstar 1 = 11 / 40 ∧
        G.wgtVecField xstar ≠ 0) ∧
      (Vsam (fun _ ↦ 1 / 2) ≠ 0 ∧ Vsam xstar ≠ 0) ∧
      (G.prodJacobian xstar).IsHurwitzStable ∧
      ¬ (G.bcwJacobian xstar).IsHurwitzStable ∧
      (∀ r > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (G.prodVecField (x t)) (Set.Ici 0) t) →
          ‖x 0 - xstar‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖x t - xstar‖ < r ∧
            ‖x t - xstar‖ ≤ K * Real.exp (-α * t) * ‖x 0 - xstar‖) := by
  intro G xstar Vsam
  have hpos := twoGeneOscillator_hasPosParams (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 11 / 10) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 13 / 2)
  have hunit := twoGeneOscillator_isUnitMagnitude 1 (11 / 10) 1 (13 / 2)
  have hSC := twoGeneOscillator_isSelfConsistent 1 (11 / 10) 1 (13 / 2)
  have hx0 : xstar 0 = 1 / 4 := by
    rw [show xstar = (twoGeneOscillator 1 (11 / 10) 1 (13 / 2)).canonicalEquilibrium from rfl,
      twoGeneOscillator_canonicalEquilibrium]; norm_num
  have hx1 : xstar 1 = 11 / 40 := by
    rw [show xstar = (twoGeneOscillator 1 (11 / 10) 1 (13 / 2)).canonicalEquilibrium from rfl,
      twoGeneOscillator_canonicalEquilibrium]; norm_num
  have hdisc_val : 8 * (1 : ℝ) * (11 / 10) - (1 + 11 / 10 : ℝ) ^ 2 = 439 / 100 := by norm_num
  have hdisc_pos : 0 < 8 * (1 : ℝ) * (11 / 10) - (1 + 11 / 10 : ℝ) ^ 2 := by norm_num
  have hB_val : hopfThresholdBcw 1 (11 / 10) 1 = 320 / 63 := by
    rw [hopfThresholdBcw]; norm_num
  have hP_val : hopfThresholdProd 1 (11 / 10) 1 = 160 / 21 := by
    rw [hopfThresholdProd]; norm_num
  have hre_p : (twoGeneOscillatorEigProd 1 (11 / 10) 1 (13 / 2) 1).re = -47 / 320 := by
    rw [twoGeneOscillatorEigProd_re]; norm_num
  have hre_b : (twoGeneOscillatorEigBcw 1 (11 / 10) 1 (13 / 2) 1).re = 179 / 640 := by
    rw [twoGeneOscillatorEigBcw_re]; norm_num
  obtain ⟨_, hP_eq, hB_eq⟩ := twoGeneOscillator_shared_equilibrium 1 (11 / 10) 1
    (lam := 13 / 2) (by norm_num) (by norm_num)
  obtain ⟨_, hw0, hw1, hwne⟩ := twoGeneOscillator_wgt_equilibrium_mismatch 1 (11 / 10) 1 (13 / 2)
    (by norm_num)
  have hsam_half : Vsam (fun _ ↦ 1 / 2) ≠ 0 := by
    intro h
    have heq := (twoGeneOscillator_samuilik_half_eq_iff 1 (11 / 10) 1 (13 / 2)).mp h
    norm_num at heq
  have hsam_xstar : Vsam xstar ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp only [Pi.zero_apply] at h0
    have hV0 := (twoGeneOscillator_samuilikVecField_apply 1 (11 / 10) 1 (13 / 2) xstar).1
    change Vsam xstar 0 = _ at hV0
    rw [h0, hx0, hx1] at hV0
    have hexp_lt : Real.exp (-(13 / 2) * (1 / 4 - 11 / 40)) < 3 := by
      have harg : -(13 / 2 : ℝ) * (1 / 4 - 11 / 40) = 13 / 80 := by norm_num
      rw [harg]
      exact (Real.exp_lt_exp.mpr (by norm_num : (13 / 80 : ℝ) < 1)).trans
        (Real.exp_one_lt_d9.trans (by norm_num))
    have hpos_d : (0 : ℝ) < 1 + Real.exp (-(13 / 2) * (1 / 4 - 11 / 40)) := by positivity
    have hdiv_gt : (1 / 4 : ℝ) < 1 * (1 / (1 + Real.exp (-(13 / 2) * (1 / 4 - 11 / 40)))) := by
      rw [one_mul, lt_div_iff₀ hpos_d]
      linarith
    linarith
  obtain ⟨_, _, _, hbranch⟩ := twoGeneOscillator_hurwitz_bifurcation (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 11 / 10) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 13 / 2)
    hdisc_pos
  obtain ⟨hJp, hJb, _, hdecay⟩ := hbranch (by rw [hB_val]; norm_num) (by rw [hP_val]; norm_num)
  exact ⟨hpos, hunit, hSC, ⟨hx0, hx1⟩, hdisc_val, hB_val, hP_val, hre_p, hre_b, ⟨hP_eq, hB_eq⟩,
    ⟨hw0, by norm_num at hw1; exact hw1, hwne (Or.inl one_ne_zero)⟩, ⟨hsam_half, hsam_xstar⟩, hJp,
    hJb, hdecay⟩

end NumericalIllustration

end Papers.arxiv_2606_04709

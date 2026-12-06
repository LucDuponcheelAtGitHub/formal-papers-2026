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

public import Papers.arxiv_2606_04709.Equilibrium
public import PaperLib.Analysis.ODE.LocalStability

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Linearised Dynamics and Spectral Dichotomy at Shared Equilibria (§6.2)

Formalization of Section 6.2 (`prop:linearisation`, `cor:stability_dichotomy`,
`ex:3node_eigenvalues`, `eq:jacobian_relation`–`eq:stability_shift`) of Ismail Belgacem,
*A Bias-Corrected Weighted Logistic Model for Gene Regulatory Networks: Functional Equivalence with
the Product-of-Logistics and Comparison with Weighted-Sum Formulations* (`arXiv:2606.04709`).

## Main declarations

- **Linearisation comparison (`prop:linearisation`)**:
  `RegulatoryNetwork.fderiv_bcwReg_eq_slopeRatio_mul_fderiv_prodReg_at_criticalPoint`,
  `RegulatoryNetwork.bcwJacobian_eq_slopeRatioDiag_mul`,
  `RegulatoryNetwork.bcwJacobian_offDiag_eq`,
  `RegulatoryNetwork.bcwJacobian_trace_sub_prodJacobian_trace`,
  `RegulatoryNetwork.bcwJacobian_trace_eq_of_no_self_reg`,
  `RegulatoryNetwork.bcwJacobian_homogeneous`,
  `RegulatoryNetwork.aeval_bcwJacobian_homogeneous_iff`,
  `RegulatoryNetwork.prop_linearisation`.
- **Stability dichotomy (`cor:stability_dichotomy`)**:
  `stability_margin_shift`, `RegulatoryNetwork.prodJacobian_homogeneous`,
  `RegulatoryNetwork.cor_stability_dichotomy`.
- **Three-node repressilator-with-activator motif (`ex:3node_eigenvalues`)**:
  `repressilatorAdj`, `repressilatorActivator3`,
  `repressilatorActivator3_isUnitMagnitude`, `repressilatorActivator3_inDegree`,
  `repressilatorActivator3_isSelfConsistent`, `repressilatorAdj_charpoly`,
  `aeval_repressilatorAdj_charpoly_iff`, `repressilatorActivator3_prodJacobian`,
  `repressilatorActivator3_bcwJacobian`, `repressilatorActivator3_eigenvalues`.

## Source correspondence

From `journal_paper.tex` (`arXiv:2606.04709`):

- Section 6.2, Proposition 11, Eq. (60)–(63) (`journal_paper.tex:2298–2381`):
  `RegulatoryNetwork.bcwJacobian_eq_slopeRatioDiag_mul`,
  `RegulatoryNetwork.bcwJacobian_offDiag_eq`,
  `RegulatoryNetwork.bcwJacobian_trace_eq_of_no_self_reg`,
  `RegulatoryNetwork.bcwJacobian_homogeneous`,
  `RegulatoryNetwork.aeval_bcwJacobian_homogeneous_iff`, `RegulatoryNetwork.prop_linearisation`.
- Corollary 7, Eq. (64) (`journal_paper.tex:2394–2439`):
  `stability_margin_shift`, `RegulatoryNetwork.prodJacobian_homogeneous`,
  `RegulatoryNetwork.cor_stability_dichotomy`.
- Example 1 (`journal_paper.tex:2453–2486`):
  `repressilatorAdj`, `repressilatorActivator3`, `repressilatorAdj_charpoly`,
  `repressilatorActivator3_prodJacobian`, `repressilatorActivator3_bcwJacobian`,
  `repressilatorActivator3_eigenvalues`.

## Formalization Notes

None.
-/

public section

open Filter Function Matrix Polynomial Set
open scoped BigOperators Topology

namespace Papers.arxiv_2606_04709

/-! ### 1. Linearisation Comparison at a Shared Equilibrium (`prop:linearisation`) -/

section Linearisation

private lemma eval_charpoly_smul_add_smul_one {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (s c : ℝ) (μ : ℂ) :
    ((s • P + c • (1 : Matrix (Fin n) (Fin n) ℝ)).map (algebraMap ℝ ℂ)).charpoly.eval
        ((s : ℂ) * μ + (c : ℂ)) =
      (s : ℂ) ^ n * (P.map (algebraMap ℝ ℂ)).charpoly.eval μ := by
  have hmat : Matrix.scalar (Fin n) ((s : ℂ) * μ + (c : ℂ)) -
      (s • P + c • (1 : Matrix (Fin n) (Fin n) ℝ)).map (algebraMap ℝ ℂ) =
      (s : ℂ) • (Matrix.scalar (Fin n) μ - P.map (algebraMap ℝ ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.scalar_apply]
      ring
    · simp [Matrix.scalar_apply, hij]
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, hmat, Matrix.det_smul, Fintype.card_fin]

private lemma aeval_charpoly_smul_add_smul_one_iff {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    {s : ℝ} (hs : s ≠ 0) (c : ℝ) (μ : ℂ) :
    aeval ((s : ℂ) * μ + (c : ℂ))
        (s • P + c • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly = 0 ↔
      aeval μ P.charpoly = 0 := by
  have ha1 : aeval ((s : ℂ) * μ + (c : ℂ))
      (s • P + c • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly =
      ((s • P + c • (1 : Matrix (Fin n) (Fin n) ℝ)).map (algebraMap ℝ ℂ)).charpoly.eval
        ((s : ℂ) * μ + (c : ℂ)) := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  have ha2 : aeval μ P.charpoly = (P.map (algebraMap ℝ ℂ)).charpoly.eval μ := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [ha1, ha2, eval_charpoly_smul_add_smul_one]
  have hs_ne : (s : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hs)
  simp [hs_ne]

private lemma aeval_charpoly_real_iff_map_complex {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (μ : ℂ) :
    aeval μ M.charpoly = 0 ↔ (M.map (algebraMap ℝ ℂ)).charpoly.eval μ = 0 := by
  have ha : aeval μ M.charpoly = (M.map (algebraMap ℝ ℂ)).charpoly.eval μ := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [ha]

namespace RegulatoryNetwork

variable {n : ℕ} (G : RegulatoryNetwork n)

/-- Critical-point signed derivative scaling: for every `i, l` at a critical point `x` of gene `i`
under `IsUnitMagnitude`, `1 ≤ m_i`, and `λ ≠ 0`,
`∂_{x_l} f_i^{wgt,bc}(x) = (2 - 2^{1 - m_i}) ∂_{x_l} f_i^{prod}(x)`. -/
theorem fderiv_bcwReg_eq_slopeRatio_mul_fderiv_prodReg_at_criticalPoint
    (hunit : G.IsUnitMagnitude) {i : Fin n} (hm : 1 ≤ G.inDegree i) (hlam : G.lam ≠ 0)
    {x : Fin n → ℝ} (hcp : G.IsCriticalPointAt i x) (l : Fin n) :
    (fderiv ℝ (G.bcwReg i) x) (Pi.single l 1) =
      slopeRatio (G.inDegree i) * (fderiv ℝ (G.prodReg i) x) (Pi.single l 1) := by
  rw [G.fderiv_bcwReg_apply_single_at_criticalPoint hm hlam hcp]
  by_cases hl : l ∈ G.regulators i
  · rw [G.fderiv_prodReg_apply_single_at_criticalPoint hl hcp, slopeRatio_eq_div hm]
    have hwabs : |G.w i l| = 1 := hunit i l (G.mem_regulators_iff.mp hl)
    have hwsign : (if 0 < G.w i l then (1 : ℝ) else -1) = G.w i l := by
      split_ifs with hpos
      · rw [abs_of_pos hpos] at hwabs; exact hwabs.symm
      · have hneg : G.w i l < 0 := lt_of_le_of_ne (not_lt.mp hpos) (G.mem_regulators_iff.mp hl)
        rw [abs_of_neg hneg] at hwabs; linarith
    rw [hwsign]
    have h4 : (4 : ℝ) ^ G.inDegree i = ((2 : ℝ) ^ G.inDegree i) ^ 2 := by
      rw [← pow_mul, mul_comm (G.inDegree i) 2, pow_mul]; norm_num
    have h2 : (2 : ℝ) ^ (G.inDegree i + 1) = 2 * (2 : ℝ) ^ G.inDegree i := by rw [pow_succ']
    have h2ne : (2 : ℝ) ^ G.inDegree i ≠ 0 := by positivity
    rw [h4, h2]
    field_simp [h2ne]
  · have hw0 : G.w i l = 0 := by rwa [mem_regulators_iff, not_not] at hl
    rw [G.fderiv_prodReg_apply_single i l x]
    simp only [hl, ↓reduceIte, hw0, zero_mul, zero_div, mul_zero]

/-- Linearisation transformation identity (`prop:linearisation`, `eq:jacobian_relation`):
at any shared critical point `x` of `G` under `IsUnitMagnitude`, `m_i ≥ 1`, and `λ ≠ 0`,
`J^{bcw}(x) = D (J^{prod}(x) + Γ) - Γ`. -/
theorem bcwJacobian_eq_slopeRatioDiag_mul (hunit : G.IsUnitMagnitude)
    (hm : ∀ i, 1 ≤ G.inDegree i) (hlam : G.lam ≠ 0) {x : Fin n → ℝ}
    (hcp : ∀ i, G.IsCriticalPointAt i x) :
    G.bcwJacobian x =
      G.slopeRatioDiag * (G.prodJacobian x + G.degradationDiag) - G.degradationDiag := by
  ext i l
  rw [Matrix.sub_apply, slopeRatioDiag_def, Matrix.diagonal_mul, Matrix.add_apply,
    degradationDiag_def, Matrix.diagonal_apply, G.bcwJacobian_apply x i l,
    G.prodJacobian_apply x i l, G.fderiv_bcwReg_eq_slopeRatio_mul_fderiv_prodReg_at_criticalPoint
      hunit (hm i) hlam (hcp i) l]
  by_cases hil : i = l <;> simp [hil, mul_left_comm]

/-- Canonical-equilibrium specialization of `bcwJacobian_eq_slopeRatioDiag_mul`. -/
theorem bcwJacobian_eq_slopeRatioDiag_mul_canonicalEquilibrium (hunit : G.IsUnitMagnitude)
    (hm : ∀ i, 1 ≤ G.inDegree i) (hlam : G.lam ≠ 0) (hSC : G.IsSelfConsistent) :
    G.bcwJacobian G.canonicalEquilibrium =
      G.slopeRatioDiag *
        (G.prodJacobian G.canonicalEquilibrium + G.degradationDiag) - G.degradationDiag :=
  G.bcwJacobian_eq_slopeRatioDiag_mul hunit hm hlam
    (G.isCriticalPointAt_canonicalEquilibrium hSC)

/-- Off-diagonal entry amplification (`prop:linearisation`, `eq:jacobian_offdiag`):
for `i ≠ l`, `J^{bcw}_{il}(x) = (2 - 2^{1 - m_i}) J^{prod}_{il}(x)`. -/
theorem bcwJacobian_offDiag_eq (hunit : G.IsUnitMagnitude) (hm : ∀ i, 1 ≤ G.inDegree i)
    (hlam : G.lam ≠ 0) {x : Fin n → ℝ} (hcp : ∀ i, G.IsCriticalPointAt i x)
    {i l : Fin n} (hil : i ≠ l) :
    G.bcwJacobian x i l = slopeRatio (G.inDegree i) * G.prodJacobian x i l := by
  rw [G.bcwJacobian_eq_slopeRatioDiag_mul hunit hm hlam hcp]
  simp [slopeRatioDiag_def, degradationDiag_def, Matrix.diagonal_mul, hil]

/-- Trace shift identity (Consequence 1 of `prop:linearisation`):
`tr(J^{bcw}) - tr(J^{prod}) = ∑_i (1 - 2^{1 - m_i}) (J^{prod}_{ii} + γ_i)`. -/
theorem bcwJacobian_trace_sub_prodJacobian_trace (hunit : G.IsUnitMagnitude)
    (hm : ∀ i, 1 ≤ G.inDegree i) (hlam : G.lam ≠ 0) {x : Fin n → ℝ}
    (hcp : ∀ i, G.IsCriticalPointAt i x) :
    (G.bcwJacobian x).trace - (G.prodJacobian x).trace =
      ∑ i : Fin n,
        (1 - (2 : ℝ) ^ (1 - (G.inDegree i : ℤ))) * (G.prodJacobian x i i + G.γ i) := by
  rw [G.bcwJacobian_eq_slopeRatioDiag_mul hunit hm hlam hcp]
  simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.diagonal_mul,
    slopeRatioDiag_def, Matrix.add_apply, degradationDiag_def, Matrix.diagonal_apply, ↓reduceIte,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [slopeRatio_def]
  ring

/-- Trace shift in terms of self-regulation partials `κ_i ∂_{x_i} f_i^{prod}`:
`tr(J^{bcw}) - tr(J^{prod}) = ∑_i (1 - 2^{1 - m_i}) κ_i ∂_{x_i} f_i^{prod}`. -/
theorem bcwJacobian_trace_sub_eq_sum_fderiv (hunit : G.IsUnitMagnitude)
    (hm : ∀ i, 1 ≤ G.inDegree i) (hlam : G.lam ≠ 0) {x : Fin n → ℝ}
    (hcp : ∀ i, G.IsCriticalPointAt i x) :
    (G.bcwJacobian x).trace - (G.prodJacobian x).trace =
      ∑ i : Fin n,
        (1 - (2 : ℝ) ^ (1 - (G.inDegree i : ℤ))) *
          (G.κ i * (fderiv ℝ (G.prodReg i) x) (Pi.single i 1)) := by
  rw [G.bcwJacobian_trace_sub_prodJacobian_trace hunit hm hlam hcp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [G.prodJacobian_apply x i i]
  simp

/-- Without self-regulation (`w_{ii} = 0`), the Jacobian trace is preserved exactly. -/
theorem bcwJacobian_trace_eq_of_no_self_reg (hunit : G.IsUnitMagnitude)
    (hm : ∀ i, 1 ≤ G.inDegree i) (hlam : G.lam ≠ 0) (hno : ∀ i, G.w i i = 0)
    {x : Fin n → ℝ} (hcp : ∀ i, G.IsCriticalPointAt i x) :
    (G.bcwJacobian x).trace = (G.prodJacobian x).trace := by
  have hsub := G.bcwJacobian_trace_sub_eq_sum_fderiv hunit hm hlam hcp
  have hzero : ∀ i : Fin n, (fderiv ℝ (G.prodReg i) x) (Pi.single i 1) = 0 := fun i ↦ by
    have hnot : i ∉ G.regulators i := by rw [mem_regulators_iff, not_not]; exact hno i
    rw [G.fderiv_prodReg_apply_single i i x]
    simp only [hnot, ↓reduceIte]
  have hsum0 : (∑ i : Fin n, (1 - (2 : ℝ) ^ (1 - (G.inDegree i : ℤ))) *
      (G.κ i * (fderiv ℝ (G.prodReg i) x) (Pi.single i 1))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hzero i, mul_zero, mul_zero]
  linarith

/-- Symmetric homogeneous Jacobian relation: when `m_i = m ≥ 1` and `γ_i = γ` for all `i`,
`J^{bcw}(x) = (2 - 2^{1 - m}) J^{prod}(x) + (1 - 2^{1 - m}) γ I`. -/
theorem bcwJacobian_homogeneous (hunit : G.IsUnitMagnitude) {m : ℕ} (hm_pos : 1 ≤ m)
    (hm : ∀ i, G.inDegree i = m) (hlam : G.lam ≠ 0) {γ : ℝ} (hγ : ∀ i, G.γ i = γ)
    {x : Fin n → ℝ} (hcp : ∀ i, G.IsCriticalPointAt i x) :
    G.bcwJacobian x =
      slopeRatio m • G.prodJacobian x +
        ((1 - (2 : ℝ) ^ (1 - (m : ℤ))) * γ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hm' : ∀ i, 1 ≤ G.inDegree i := fun i ↦ hm i ▸ hm_pos
  rw [G.bcwJacobian_eq_slopeRatioDiag_mul hunit hm' hlam hcp]
  ext i l
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    slopeRatioDiag_def, degradationDiag_def, Matrix.diagonal_mul, Matrix.diagonal_apply,
    Matrix.one_apply, hm i, hγ i, slopeRatio_def]
  by_cases hil : i = l <;> simp [hil]; ring

/-- Exact eigenvalue correspondence (`prop:linearisation`, `eq:eigenvalue_map`):
when `m_i = m ≥ 1` and `γ_i = γ` for all `i`, `μ` is an eigenvalue of `J^{prod}(x)` iff
`(2 - 2^{1 - m}) μ + (1 - 2^{1 - m}) γ` is an eigenvalue of `J^{bcw}(x)`. -/
theorem aeval_bcwJacobian_homogeneous_iff (hunit : G.IsUnitMagnitude) {m : ℕ} (hm_pos : 1 ≤ m)
    (hm : ∀ i, G.inDegree i = m) (hlam : G.lam ≠ 0) {γ : ℝ} (hγ : ∀ i, G.γ i = γ)
    {x : Fin n → ℝ} (hcp : ∀ i, G.IsCriticalPointAt i x) (μ : ℂ) :
    aeval ((slopeRatio m : ℂ) * μ + (((1 - (2 : ℝ) ^ (1 - (m : ℤ))) * γ : ℝ) : ℂ))
        (G.bcwJacobian x).charpoly = 0 ↔
      aeval μ (G.prodJacobian x).charpoly = 0 := by
  rw [G.bcwJacobian_homogeneous hunit hm_pos hm hlam hγ hcp]
  exact aeval_charpoly_smul_add_smul_one_iff (G.prodJacobian x)
    (by linarith [(slopeRatio_mem_Ico hm_pos).1]) _ μ

/-- Inverse-direction eigenvalue correspondence in the symmetric homogeneous case:
every complex eigenvalue `ν` of `J^{bcw}(x)` is `(2 - 2^{1 - m}) μ + (1 - 2^{1 - m}) γ` for a
unique eigenvalue `μ` of `J^{prod}(x)`. -/
theorem aeval_bcwJacobian_homogeneous_eq_zero_iff (hunit : G.IsUnitMagnitude) {m : ℕ}
    (hm_pos : 1 ≤ m) (hm : ∀ i, G.inDegree i = m) (hlam : G.lam ≠ 0) {γ : ℝ}
    (hγ : ∀ i, G.γ i = γ) {x : Fin n → ℝ} (hcp : ∀ i, G.IsCriticalPointAt i x) (ν : ℂ) :
    aeval ν (G.bcwJacobian x).charpoly = 0 ↔
      ∃ μ : ℂ,
        ν = (slopeRatio m : ℂ) * μ + (((1 - (2 : ℝ) ^ (1 - (m : ℤ))) * γ : ℝ) : ℂ) ∧
        aeval μ (G.prodJacobian x).charpoly = 0 := by
  have hs_ne : (slopeRatio m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [(slopeRatio_mem_Ico hm_pos).1])
  set c : ℂ := (((1 - (2 : ℝ) ^ (1 - (m : ℤ))) * γ : ℝ) : ℂ)
  constructor
  · intro hν
    refine ⟨(ν - c) / (slopeRatio m : ℂ), by field_simp [hs_ne]; ring, ?_⟩
    rw [← G.aeval_bcwJacobian_homogeneous_iff hunit hm_pos hm hlam hγ hcp]
    have hnu : (slopeRatio m : ℂ) * ((ν - c) / (slopeRatio m : ℂ)) + c = ν := by
      field_simp [hs_ne]; ring
    rwa [hnu]
  · rintro ⟨μ, rfl, hμ⟩
    exact (G.aeval_bcwJacobian_homogeneous_iff hunit hm_pos hm hlam hγ hcp μ).mpr hμ

/-- Full linearisation comparison proposition (`prop:linearisation`):
at `x^* = G.canonicalEquilibrium` under `IsSelfConsistent`, `IsUnitMagnitude`, `m_i ≥ 1`, and
`λ ≠ 0`, combines `J^{bcw} = D(J^{prod} + Γ) - Γ`, off-diagonal amplification by
`2 - 2^{1 - m_i} ∈ [1, 2)`, trace formula & no-self-regulation trace preservation, and the
homogeneous eigenvalue affine map `μ^{bcw} = (2 - 2^{1 - m}) μ^{prod} + (1 - 2^{1 - m}) γ`. -/
theorem prop_linearisation (hunit : G.IsUnitMagnitude) (hm : ∀ i, 1 ≤ G.inDegree i)
    (hlam : G.lam ≠ 0) (hSC : G.IsSelfConsistent) :
    let xstar := G.canonicalEquilibrium
    G.bcwJacobian xstar =
        G.slopeRatioDiag * (G.prodJacobian xstar + G.degradationDiag) - G.degradationDiag ∧
      (∀ i l, i ≠ l →
        G.bcwJacobian xstar i l = slopeRatio (G.inDegree i) * G.prodJacobian xstar i l ∧
        1 ≤ slopeRatio (G.inDegree i) ∧ slopeRatio (G.inDegree i) < 2) ∧
      ((G.bcwJacobian xstar).trace - (G.prodJacobian xstar).trace =
        ∑ i : Fin n, (1 - (2 : ℝ) ^ (1 - (G.inDegree i : ℤ))) *
          (G.κ i * (fderiv ℝ (G.prodReg i) xstar) (Pi.single i 1))) ∧
      ((∀ i, G.w i i = 0) → (G.bcwJacobian xstar).trace = (G.prodJacobian xstar).trace) ∧
      (∀ (m : ℕ) (γ : ℝ), 1 ≤ m → (∀ i, G.inDegree i = m) → (∀ i, G.γ i = γ) →
        G.bcwJacobian xstar = slopeRatio m • G.prodJacobian xstar +
          ((1 - (2 : ℝ) ^ (1 - (m : ℤ))) * γ) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
        ∀ μ : ℂ,
          aeval ((slopeRatio m : ℂ) * μ + (((1 - (2 : ℝ) ^ (1 - (m : ℤ))) * γ : ℝ) : ℂ))
            (G.bcwJacobian xstar).charpoly = 0 ↔
          aeval μ (G.prodJacobian xstar).charpoly = 0) := by
  have hcp := G.isCriticalPointAt_canonicalEquilibrium hSC
  refine ⟨G.bcwJacobian_eq_slopeRatioDiag_mul hunit hm hlam hcp,
    fun i l hil ↦ ⟨G.bcwJacobian_offDiag_eq hunit hm hlam hcp hil, slopeRatio_mem_Ico (hm i)⟩,
    G.bcwJacobian_trace_sub_eq_sum_fderiv hunit hm hlam hcp,
    fun hno ↦ G.bcwJacobian_trace_eq_of_no_self_reg hunit hm hlam hno hcp,
    fun m γ hm_pos hm_eq hγ_eq ↦ ⟨G.bcwJacobian_homogeneous hunit hm_pos hm_eq hlam hγ_eq hcp,
      fun μ ↦ G.aeval_bcwJacobian_homogeneous_iff hunit hm_pos hm_eq hlam hγ_eq hcp μ⟩⟩

end RegulatoryNetwork

end Linearisation

/-! ### 2. Stability Dichotomy at Shared Equilibria (`cor:stability_dichotomy`) -/

section StabilityDichotomy

/-- Algebraic stability-margin shift identity (`cor:stability_dichotomy`, `eq:stability_shift`):
if `μ^{bcw} = (2 - 2^{1 - m}) μ^{prod} + (1 - 2^{1 - m}) γ`, then
`Re(μ^{bcw}) - Re(μ^{prod}) = (1 - 2^{1 - m}) (Re(μ^{prod}) + γ)`,
`Im(μ^{bcw}) = (2 - 2^{1 - m}) Im(μ^{prod})`, and
`μ^{bcw} + γ = (2 - 2^{1 - m}) (μ^{prod} + γ)`. -/
theorem stability_margin_shift (m : ℕ) (γ : ℝ) (μProd : ℂ) :
    let μBcw : ℂ := (slopeRatio m : ℂ) * μProd + (((1 - (2 : ℝ) ^ (1 - (m : ℤ))) * γ : ℝ) : ℂ)
    μBcw.re - μProd.re = (1 - (2 : ℝ) ^ (1 - (m : ℤ))) * (μProd.re + γ) ∧
      μBcw.im = slopeRatio m * μProd.im ∧
      μBcw + (γ : ℂ) = (slopeRatio m : ℂ) * (μProd + (γ : ℂ)) := by
  intro μBcw
  have hs : slopeRatio m - 1 = 1 - (2 : ℝ) ^ (1 - (m : ℤ)) := by rw [slopeRatio_def]; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [μBcw, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [← hs]
    ring
  · simp only [μBcw, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
  · have hs_c : (slopeRatio m : ℂ) - 1 = (((1 - (2 : ℝ) ^ (1 - (m : ℤ))) : ℝ) : ℂ) := by
      exact_mod_cast hs
    have hc_c : (((1 - (2 : ℝ) ^ (1 - (m : ℤ))) * γ : ℝ) : ℂ) =
        (((1 - (2 : ℝ) ^ (1 - (m : ℤ))) : ℝ) : ℂ) * (γ : ℂ) := by
      push_cast; rfl
    dsimp only [μBcw]
    rw [hc_c, ← hs_c]
    ring

lemma one_sub_two_zpow_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < 1 - (2 : ℝ) ^ (1 - (m : ℤ)) := by
  have hm1 : (1 : ℝ) < slopeRatio m := by
    calc (1 : ℝ) = slopeRatio 1 := slopeRatio_one.symm
      _ < slopeRatio m := strictMono_slopeRatio (by omega)
  rw [slopeRatio_def] at hm1
  linarith

namespace RegulatoryNetwork

variable {n : ℕ} (G : RegulatoryNetwork n)

/-- Product Jacobian in the symmetric homogeneous case (`m_i = m`, `κ_i = κ`, `γ_i = γ`):
`J^{prod}(x) = -γ I + (κ λ / 2^{m + 1}) W`. -/
theorem prodJacobian_homogeneous (hunit : G.IsUnitMagnitude) {m : ℕ} (hm : ∀ i, G.inDegree i = m)
    {κ γ : ℝ} (hκ : ∀ i, G.κ i = κ) (hγ : ∀ i, G.γ i = γ) {x : Fin n → ℝ}
    (hcp : ∀ i, G.IsCriticalPointAt i x) :
    G.prodJacobian x =
      -(γ • (1 : Matrix (Fin n) (Fin n) ℝ)) + (κ * G.lam / (2 : ℝ) ^ (m + 1)) • G.w := by
  ext i l
  rw [G.prodJacobian_apply x i l]
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    hκ i, hγ i]
  by_cases hl : l ∈ G.regulators i
  · rw [G.fderiv_prodReg_apply_single_at_criticalPoint hl (hcp i), hm i]
    have hwabs : |G.w i l| = 1 := hunit i l (G.mem_regulators_iff.mp hl)
    have hwsign : (if 0 < G.w i l then (1 : ℝ) else -1) = G.w i l := by
      split_ifs with hpos
      · rw [abs_of_pos hpos] at hwabs; exact hwabs.symm
      · have hneg : G.w i l < 0 := lt_of_le_of_ne (not_lt.mp hpos) (G.mem_regulators_iff.mp hl)
        rw [abs_of_neg hneg] at hwabs; linarith
    rw [hwsign]
    by_cases hil : i = l <;> simp [hil] <;> ring
  · have hw0 : G.w i l = 0 := by rwa [mem_regulators_iff, not_not] at hl
    rw [G.fderiv_prodReg_apply_single i l x]
    simp only [hl, ↓reduceIte, hw0, mul_zero]
    by_cases hil : i = l <;> simp [hil]

/-- Stability dichotomy at shared equilibria (`cor:stability_dichotomy`):
for a symmetric homogeneous network (`m_i = m ≥ 2`, `γ_i = γ`) satisfying `IsUnitMagnitude`,
`λ ≠ 0`, and `IsSelfConsistent`, every eigenvalue `μ^{prod}` of `J^{prod}(x^*)` maps to
`μ^{bcw} = (2 - 2^{1 - m}) μ^{prod} + (1 - 2^{1 - m}) γ` of `J^{bcw}(x^*)` satisfying:
- exact shift `Re(μ^{bcw}) - Re(μ^{prod}) = (1 - 2^{1 - m}) (Re(μ^{prod}) + γ)` and
  `Im(μ^{bcw}) = (2 - 2^{1 - m}) Im(μ^{prod})`;
- (a) `Re(μ^{prod}) > -γ → Re(μ^{bcw}) > Re(μ^{prod})` (slow/unstable modes destabilised);
- (b) `Re(μ^{prod}) < -γ → Re(μ^{bcw}) < Re(μ^{prod})` (fast modes further stabilised);
- (c) `Re(μ^{prod}) = -γ → Re(μ^{bcw}) = -γ` (threshold modes preserved, including purely
  imaginary adjacency modes when `κ_i = κ` and `w_{ii} = 0`). -/
theorem cor_stability_dichotomy (hunit : G.IsUnitMagnitude) {m : ℕ} (hm2 : 2 ≤ m)
    (hm : ∀ i, G.inDegree i = m) (hlam : G.lam ≠ 0) {γ : ℝ} (hγ : ∀ i, G.γ i = γ)
    (hSC : G.IsSelfConsistent) :
    let xstar := G.canonicalEquilibrium
    (∀ μProd : ℂ, aeval μProd (G.prodJacobian xstar).charpoly = 0 →
      let μBcw : ℂ :=
        (slopeRatio m : ℂ) * μProd + (((1 - (2 : ℝ) ^ (1 - (m : ℤ))) * γ : ℝ) : ℂ)
      aeval μBcw (G.bcwJacobian xstar).charpoly = 0 ∧
      μBcw.re - μProd.re = (1 - (2 : ℝ) ^ (1 - (m : ℤ))) * (μProd.re + γ) ∧
      μBcw.im = slopeRatio m * μProd.im ∧
      (-γ < μProd.re → μProd.re < μBcw.re) ∧
      (μProd.re < -γ → μBcw.re < μProd.re) ∧
      (μProd.re = -γ → μBcw.re = -γ)) ∧
    (∀ {κ : ℝ}, (∀ i, G.κ i = κ) → (∀ i, G.w i i = 0) →
      G.w.trace = 0 ∧
      G.prodJacobian xstar =
        -(γ • (1 : Matrix (Fin n) (Fin n) ℝ)) + (κ * G.lam / (2 : ℝ) ^ (m + 1)) • G.w ∧
      (∀ i, G.prodJacobian xstar i i = -γ) ∧
      (G.bcwJacobian xstar).trace = (G.prodJacobian xstar).trace ∧
      ∀ ν : ℂ, ν.re = 0 → aeval ν G.w.charpoly = 0 →
        let μProd : ℂ := -(γ : ℂ) + ((κ * G.lam / (2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * ν
        let μBcw : ℂ :=
          (slopeRatio m : ℂ) * μProd + (((1 - (2 : ℝ) ^ (1 - (m : ℤ))) * γ : ℝ) : ℂ)
        aeval μProd (G.prodJacobian xstar).charpoly = 0 ∧
        aeval μBcw (G.bcwJacobian xstar).charpoly = 0 ∧
        μProd.re = -γ ∧ μBcw.re = -γ) := by
  intro xstar
  have hpos_fac : 0 < 1 - (2 : ℝ) ^ (1 - (m : ℤ)) := one_sub_two_zpow_pos hm2
  have hm1 : 1 ≤ m := by omega
  have hm_ge1 : ∀ i, 1 ≤ G.inDegree i := fun i ↦ hm i ▸ hm1
  have hcp := G.isCriticalPointAt_canonicalEquilibrium hSC
  refine ⟨fun μProd hμ ↦ ?_, fun {κ} hκ hno ↦ ?_⟩
  · have hshift := stability_margin_shift m γ μProd
    dsimp only at hshift ⊢
    refine ⟨(G.aeval_bcwJacobian_homogeneous_iff hunit hm1 hm hlam hγ hcp μProd).mpr hμ,
      hshift.1, hshift.2.1, fun ha ↦ ?_, fun hb ↦ ?_, fun hc ↦ ?_⟩
    · have hp : 0 < (1 - (2 : ℝ) ^ (1 - (m : ℤ))) * (μProd.re + γ) :=
        mul_pos hpos_fac (by linarith)
      linarith [hshift.1]
    · have hn : (1 - (2 : ℝ) ^ (1 - (m : ℤ))) * (μProd.re + γ) < 0 :=
        mul_neg_of_pos_of_neg hpos_fac (by linarith)
      linarith [hshift.1]
    · have hz : (1 - (2 : ℝ) ^ (1 - (m : ℤ))) * (μProd.re + γ) = 0 := by rw [hc]; ring
      linarith [hshift.1]
  · have hwtr : G.w.trace = 0 := Finset.sum_eq_zero fun i _ ↦ hno i
    have hJ := G.prodJacobian_homogeneous hunit hm hκ hγ hcp
    have hdiag : ∀ i, G.prodJacobian xstar i i = -γ := fun i ↦ by
      rw [hJ]
      simp [hno i]
    have htr_eq := G.bcwJacobian_trace_eq_of_no_self_reg hunit hm_ge1 hlam hno hcp
    refine ⟨hwtr, hJ, hdiag, htr_eq, fun ν hν_re hν ↦ ?_⟩
    have hμProd : aeval (-(γ : ℂ) + ((κ * G.lam / (2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * ν)
        (G.prodJacobian xstar).charpoly = 0 := by
      rw [hJ]
      have heq : -(γ : ℂ) + ((κ * G.lam / (2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * ν =
          ((κ * G.lam / (2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * ν + ((-γ : ℝ) : ℂ) := by
        push_cast; ring
      have ha1 : aeval (-(γ : ℂ) + ((κ * G.lam / (2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * ν)
          (-(γ • (1 : Matrix (Fin n) (Fin n) ℝ)) +
            (κ * G.lam / (2 : ℝ) ^ (m + 1)) • G.w).charpoly =
          ((-(γ • (1 : Matrix (Fin n) (Fin n) ℝ)) +
            (κ * G.lam / (2 : ℝ) ^ (m + 1)) • G.w).map (algebraMap ℝ ℂ)).charpoly.eval
              (((κ * G.lam / (2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * ν + ((-γ : ℝ) : ℂ)) := by
        rw [heq, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
      have ha2 : (G.w.map (algebraMap ℝ ℂ)).charpoly.eval ν = 0 := by
        rwa [← aeval_charpoly_real_iff_map_complex]
      have hmat : -(γ • (1 : Matrix (Fin n) (Fin n) ℝ)) +
          (κ * G.lam / (2 : ℝ) ^ (m + 1)) • G.w =
          (κ * G.lam / (2 : ℝ) ^ (m + 1)) • G.w + (-γ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j; simp; ring
      rw [ha1, hmat, eval_charpoly_smul_add_smul_one, ha2, mul_zero]
    have hμBcw := (G.aeval_bcwJacobian_homogeneous_iff hunit hm1 hm hlam hγ hcp _).mpr hμProd
    have hre_p : (-(γ : ℂ) + ((κ * G.lam / (2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * ν).re = -γ := by
      simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hν_re, mul_zero, add_zero]
    have hshift := stability_margin_shift m γ
      (-(γ : ℂ) + ((κ * G.lam / (2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * ν)
    dsimp only at hshift
    have hre_b : ((slopeRatio m : ℂ) *
        (-(γ : ℂ) + ((κ * G.lam / (2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * ν) +
        (((1 - (2 : ℝ) ^ (1 - (m : ℤ))) * γ : ℝ) : ℂ)).re = -γ := by
      have hz := hshift.1
      rw [hre_p] at hz
      linarith
    exact ⟨hμProd, hμBcw, hre_p, hre_b⟩

end RegulatoryNetwork

end StabilityDichotomy

/-! ### 3. 3-Node Repressilator-with-Activator Motif (`ex:3node_eigenvalues`) -/

section RepressilatorExample

/-- Signed adjacency matrix `A` for the 3-node repressilator-with-activator cyclic motif
(`ex:3node_eigenvalues`): `A_{12} = A_{23} = A_{31} = +1` and `A_{13} = A_{21} = A_{32} = -1`. -/
@[nolint defsWithUnderscore]
def repressilatorAdj : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 2 => 1
    | 2, 0 => 1
    | 0, 2 => -1
    | 1, 0 => -1
    | 2, 1 => -1
    | _, _ => 0

/-- 3-node repressilator-with-activator network (`ex:3node_eigenvalues`) with uniform kinetic
rates `κ, γ`, steepness `lam`, and self-consistent thresholds `θ_{ij} = κ / (4 γ)`. -/
@[nolint defsWithUnderscore]
noncomputable def repressilatorActivator3 (κ γ lam : ℝ) : RegulatoryNetwork 3 where
  κ := fun _ ↦ κ
  γ := fun _ ↦ γ
  lam := lam
  w := repressilatorAdj
  θ := Matrix.of fun _ _ ↦ κ / (4 * γ)

lemma repressilatorAdj_no_self_reg (i : Fin 3) : repressilatorAdj i i = 0 := by
  fin_cases i <;> rfl

/-- `repressilatorActivator3` satisfies `IsUnitMagnitude`. -/
theorem repressilatorActivator3_isUnitMagnitude (κ γ lam : ℝ) :
    (repressilatorActivator3 κ γ lam).IsUnitMagnitude := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [repressilatorActivator3, repressilatorAdj] at hij ⊢

/-- Every gene in `repressilatorActivator3` has in-degree `m_i = 2`. -/
theorem repressilatorActivator3_inDegree (κ γ lam : ℝ) (i : Fin 3) :
    (repressilatorActivator3 κ γ lam).inDegree i = 2 := by
  classical
  have hreg : (repressilatorActivator3 κ γ lam).regulators i =
      Finset.univ.filter fun j : Fin 3 ↦ j ≠ i := by
    ext j
    simp only [RegulatoryNetwork.mem_regulators_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      repressilatorActivator3]
    fin_cases i <;> fin_cases j <;> simp [repressilatorAdj]
  rw [RegulatoryNetwork.inDegree_def, hreg]
  fin_cases i <;> decide

/-- Under `γ ≠ 0`, `repressilatorActivator3` is self-consistent with `θ_{ij} = κ / (4 γ)`. -/
theorem repressilatorActivator3_isSelfConsistent (κ γ lam : ℝ) :
    (repressilatorActivator3 κ γ lam).IsSelfConsistent := by
  rw [RegulatoryNetwork.isSelfConsistent_iff]
  intro i j _
  rw [RegulatoryNetwork.canonicalEquilibrium_apply, repressilatorActivator3_inDegree]
  change κ / (4 * γ) = κ / (γ * (2 : ℝ) ^ 2)
  ring

/-- Under `0 < κ`, `0 < γ`, `0 < lam`, `repressilatorActivator3` satisfies `HasPosParams`. -/
theorem repressilatorActivator3_hasPosParams {κ γ lam : ℝ} (hκ : 0 < κ) (hγ : 0 < γ)
    (hlam : 0 < lam) : (repressilatorActivator3 κ γ lam).HasPosParams :=
  ⟨hlam, fun _ ↦ hκ, fun _ ↦ hγ, fun _ _ ↦ by
    dsimp [repressilatorActivator3]
    exact div_pos hκ (mul_pos (by norm_num) hγ)⟩

/-- Characteristic polynomial of the 3-node motif adjacency matrix `A`:
`det(X I - A) = X (X^2 + 3)`. -/
theorem repressilatorAdj_charpoly :
    repressilatorAdj.charpoly = X * (X ^ 2 + C 3) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, repressilatorAdj, Matrix.of_apply]
  norm_num
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, map_natCast, Nat.cast_ofNat]
  ring

/-- Exact complex spectrum `{0, ± i √3}` of `repressilatorAdj`. -/
theorem aeval_repressilatorAdj_charpoly_iff (μ : ℂ) :
    aeval μ repressilatorAdj.charpoly = 0 ↔
      μ = 0 ∨ μ = Complex.I * Real.sqrt 3 ∨ μ = -(Complex.I * Real.sqrt 3) := by
  rw [repressilatorAdj_charpoly, map_mul, map_add, map_pow, aeval_X, aeval_C]
  simp only [Complex.coe_algebraMap, mul_eq_zero]
  have hi : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -((3 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsq : μ ^ 2 + ((3 : ℝ) : ℂ) =
      (μ - Complex.I * Real.sqrt 3) * (μ + Complex.I * Real.sqrt 3) := by
    calc μ ^ 2 + ((3 : ℝ) : ℂ) = μ ^ 2 - (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 := by
          rw [hi, sub_neg_eq_add]
      _ = (μ - Complex.I * Real.sqrt 3) * (μ + Complex.I * Real.sqrt 3) := by ring
  rw [hsq, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Product Jacobian of `repressilatorActivator3` at `x^*`:
`J^{prod}(x^*) = -γ I + (κ λ / 8) A`. -/
theorem repressilatorActivator3_prodJacobian (κ γ lam : ℝ) :
    let G := repressilatorActivator3 κ γ lam
    G.prodJacobian G.canonicalEquilibrium =
      -(γ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) + (κ * lam / 8) • repressilatorAdj := by
  intro G
  have hcp := G.isCriticalPointAt_canonicalEquilibrium
    (repressilatorActivator3_isSelfConsistent κ γ lam)
  have hJ := G.prodJacobian_homogeneous (repressilatorActivator3_isUnitMagnitude κ γ lam)
    (repressilatorActivator3_inDegree κ γ lam) (fun _ ↦ rfl) (fun _ ↦ rfl) hcp
  simpa [G, repressilatorActivator3, show (2 : ℝ) ^ (2 + 1) = 8 by norm_num] using hJ

/-- Bias-corrected weighted Jacobian of `repressilatorActivator3` at `x^*`:
`J^{bcw}(x^*) = -γ I + (3 κ λ / 16) A`. -/
theorem repressilatorActivator3_bcwJacobian (κ γ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    let G := repressilatorActivator3 κ γ lam
    G.bcwJacobian G.canonicalEquilibrium =
      -(γ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) +
        (3 * κ * lam / 16) • repressilatorAdj := by
  intro G
  have hcp := G.isCriticalPointAt_canonicalEquilibrium
    (repressilatorActivator3_isSelfConsistent κ γ lam)
  have hB := G.bcwJacobian_homogeneous (repressilatorActivator3_isUnitMagnitude κ γ lam)
    (m := 2) (by norm_num) (repressilatorActivator3_inDegree κ γ lam) hlam (fun _ ↦ rfl) hcp
  rw [repressilatorActivator3_prodJacobian κ γ lam] at hB
  rw [hB]
  have hs : slopeRatio 2 = 3 / 2 := (slopeRatio_examples).1
  have hz : (1 - (2 : ℝ) ^ (1 - ((2 : ℕ) : ℤ))) = 1 / 2 := by norm_num
  rw [hs, hz]
  ext i j
  simp [repressilatorAdj]
  ring

/-- Complete spectral characterization of the 3-node repressilator-with-activator motif
(`ex:3node_eigenvalues`):
- `J^{prod}(x^*)` has eigenvalues `-γ` and `-γ ± i (√3 κ λ / 8)`;
- `J^{bcw}(x^*)` has eigenvalues `-γ` and `-γ ± i (3 √3 κ λ / 16)`;
- all eigenvalues of both matrices lie on `Re(μ) = -γ` (preserved by `cor_stability_dichotomy`(c)),
  and the oscillation frequency is amplified by `3 / 2`;
- whenever `0 < γ`, both `J^{prod}(x^*)` and `J^{bcw}(x^*)` are Hurwitz stable. -/
theorem repressilatorActivator3_eigenvalues (κ γ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    let G := repressilatorActivator3 κ γ lam
    let xstar := G.canonicalEquilibrium
    let Jp := G.prodJacobian xstar
    let Jb := G.bcwJacobian xstar
    (∀ μ : ℂ, aeval μ Jp.charpoly = 0 ↔
      μ = -(γ : ℂ) ∨
        μ = -(γ : ℂ) + Complex.I * (((Real.sqrt 3 * κ * lam / 8 : ℝ) : ℂ)) ∨
        μ = -(γ : ℂ) - Complex.I * (((Real.sqrt 3 * κ * lam / 8 : ℝ) : ℂ))) ∧
    (∀ μ : ℂ, aeval μ Jb.charpoly = 0 ↔
      μ = -(γ : ℂ) ∨
        μ = -(γ : ℂ) + Complex.I * (((3 * Real.sqrt 3 * κ * lam / 16 : ℝ) : ℂ)) ∨
        μ = -(γ : ℂ) - Complex.I * (((3 * Real.sqrt 3 * κ * lam / 16 : ℝ) : ℂ))) ∧
    (∀ μ : ℂ, aeval μ Jp.charpoly = 0 → μ.re = -γ) ∧
    (∀ μ : ℂ, aeval μ Jb.charpoly = 0 → μ.re = -γ) ∧
    ((3 * Real.sqrt 3 * κ * lam / 16 : ℝ) = (3 / 2 : ℝ) * (Real.sqrt 3 * κ * lam / 8)) ∧
    (0 < γ → Jp.IsHurwitzStable ∧ Jb.IsHurwitzStable) := by
  intro G xstar Jp Jb
  have hJp_eq : Jp = -(γ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) + (κ * lam / 8) • repressilatorAdj :=
    repressilatorActivator3_prodJacobian κ γ lam
  have hJb_eq : Jb = -(γ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) +
      (3 * κ * lam / 16) • repressilatorAdj :=
    repressilatorActivator3_bcwJacobian κ γ hlam
  have hspec_shift : ∀ (c : ℝ) (μ : ℂ),
      aeval μ (-(γ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) + c • repressilatorAdj).charpoly = 0 ↔
        ∃ ν : ℂ, μ = -(γ : ℂ) + (c : ℂ) * ν ∧ aeval ν repressilatorAdj.charpoly = 0 := by
    intro c μ
    have hmat : -(γ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) + c • repressilatorAdj =
        c • repressilatorAdj + (-γ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j; simp; ring
    by_cases hc : c = 0
    · subst hc
      have hm0 : -(γ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) + (0 : ℝ) • repressilatorAdj =
          (-γ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        ext i j; simp
      have ha0 : aeval μ (-(γ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) +
          (0 : ℝ) • repressilatorAdj).charpoly =
          (((-γ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).map (algebraMap ℝ ℂ)).charpoly.eval μ := by
        rw [hm0, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
      have hz : Matrix.scalar (Fin 3) μ -
          ((-γ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).map (algebraMap ℝ ℂ) =
          Matrix.diagonal (fun _ ↦ μ + (γ : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
      rw [ha0, Matrix.eval_charpoly, hz, Matrix.det_diagonal, Fin.prod_univ_three,
        show (μ + (γ : ℂ)) * (μ + (γ : ℂ)) * (μ + (γ : ℂ)) = (μ + (γ : ℂ)) ^ 3 by ring,
        pow_eq_zero_iff (by norm_num), add_eq_zero_iff_eq_neg]
      constructor
      · intro hμ0
        exact ⟨0, by simp [hμ0], (aeval_repressilatorAdj_charpoly_iff 0).mpr (Or.inl rfl)⟩
      · rintro ⟨ν, hν_eq, _⟩
        simpa using hν_eq
    · have hμ' : μ = (c : ℂ) * ((μ + (γ : ℂ)) / (c : ℂ)) + ((-γ : ℝ) : ℂ) := by
        have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
        push_cast; field_simp [hc']; ring
      have ha_iff : aeval μ (c • repressilatorAdj +
            (-γ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).charpoly = 0 ↔
          aeval ((μ + (γ : ℂ)) / (c : ℂ)) repressilatorAdj.charpoly = 0 := by
        conv_lhs => rw [hμ']
        exact aeval_charpoly_smul_add_smul_one_iff repressilatorAdj hc (-γ)
          ((μ + (γ : ℂ)) / (c : ℂ))
      rw [hmat, ha_iff]
      constructor
      · intro hν
        have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
        exact ⟨(μ + (γ : ℂ)) / (c : ℂ), by field_simp [hc']; ring, hν⟩
      · rintro ⟨ν, hν_eq, hν⟩
        have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
        have hdiv : (μ + (γ : ℂ)) / (c : ℂ) = ν := by
          rw [hν_eq]; field_simp [hc']; ring
        rwa [hdiv]
  have hJp_iff : ∀ μ : ℂ, aeval μ Jp.charpoly = 0 ↔
      μ = -(γ : ℂ) ∨
        μ = -(γ : ℂ) + Complex.I * (((Real.sqrt 3 * κ * lam / 8 : ℝ) : ℂ)) ∨
        μ = -(γ : ℂ) - Complex.I * (((Real.sqrt 3 * κ * lam / 8 : ℝ) : ℂ)) := by
    intro μ
    rw [hJp_eq, hspec_shift (κ * lam / 8) μ]
    simp_rw [aeval_repressilatorAdj_charpoly_iff]
    constructor
    · rintro ⟨ν, rfl, rfl | rfl | rfl⟩
      · left; simp
      · right; left; push_cast; ring
      · right; right; push_cast; ring
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp, Or.inl rfl⟩
      · exact ⟨Complex.I * Real.sqrt 3, by push_cast; ring, Or.inr (Or.inl rfl)⟩
      · exact ⟨-(Complex.I * Real.sqrt 3), by push_cast; ring, Or.inr (Or.inr rfl)⟩
  have hJb_iff : ∀ μ : ℂ, aeval μ Jb.charpoly = 0 ↔
      μ = -(γ : ℂ) ∨
        μ = -(γ : ℂ) + Complex.I * (((3 * Real.sqrt 3 * κ * lam / 16 : ℝ) : ℂ)) ∨
        μ = -(γ : ℂ) - Complex.I * (((3 * Real.sqrt 3 * κ * lam / 16 : ℝ) : ℂ)) := by
    intro μ
    rw [hJb_eq, hspec_shift (3 * κ * lam / 16) μ]
    simp_rw [aeval_repressilatorAdj_charpoly_iff]
    constructor
    · rintro ⟨ν, rfl, rfl | rfl | rfl⟩
      · left; simp
      · right; left; push_cast; ring
      · right; right; push_cast; ring
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp, Or.inl rfl⟩
      · exact ⟨Complex.I * Real.sqrt 3, by push_cast; ring, Or.inr (Or.inl rfl)⟩
      · exact ⟨-(Complex.I * Real.sqrt 3), by push_cast; ring, Or.inr (Or.inr rfl)⟩
  have hre_p : ∀ μ : ℂ, aeval μ Jp.charpoly = 0 → μ.re = -γ := by
    intro μ hμ
    rcases (hJp_iff μ).mp hμ with rfl | rfl | rfl <;> simp
  have hre_b : ∀ μ : ℂ, aeval μ Jb.charpoly = 0 → μ.re = -γ := by
    intro μ hμ
    rcases (hJb_iff μ).mp hμ with rfl | rfl | rfl <;> simp
  refine ⟨hJp_iff, hJb_iff, hre_p, hre_b, by ring, fun hγ_pos ↦ ?_⟩
  rw [Matrix.isHurwitzStable_iff, Matrix.isHurwitzStable_iff]
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hre_p z hz]; linarith
  · rw [hre_b z hz]; linarith

end RepressilatorExample

end Papers.arxiv_2606_04709

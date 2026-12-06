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

public import Papers.arxiv_2606_04709.WellPosedness

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Samuilik Weighted-Sum Comparison and Positive-Weight Product Rescaling (§§3, 5)

Formalization of Section 3 (comparison with the Samuilik weighted-sum model: repression midpoint
pathology and canonical mixed two-regulator inflection collapse) and Section 5 (equivalence of
fixed-weight and real-weight product-of-logistics under positive parameter rescaling, with
parameter non-identifiability) of Ismail Belgacem, *A Bias-Corrected Weighted Logistic Model for
Gene Regulatory Networks: Functional Equivalence with the Product-of-Logistics and Comparison with
Weighted-Sum Formulations* (`arXiv:2606.04709`).

## Main declarations

- **Samuilik weighted-sum comparison (§3)**:
  `samuilikSingleRep`, `samuilikSingleRep_eq_half_iff`, `samuilikSingleRep_midpoint_neg`,
  `samuilikSingleRep_antitone`, `samuilikSingleRep_lt_half_of_nonneg`,
  `samuilikSingleRep_concrete_zero`, `samuilikSingleRep_concrete_le`,
  `RegulatoryNetwork.bcwReg_mixed_two`, `RegulatoryNetwork.bcwReg_mixed_two_at_thresholds`,
  `samuilikCanonicalThreshold_mixed_two`, `samuilikReg_mixed_two_canonical`,
  `samuilikReg_mixed_two_eq_half_iff`.
- **Positive-weight parameter rescaling and identifiability (§5)**:
  `weightedProdGeneRhs`, `weightedProdGeneRhs_eq_rescaled`, `weightedProdGeneRhs_scale_invariant`,
  `weightedProdGeneTrajectory_eq_rescaled`, `weightedProdTwoReg`, `weightedProdTwoVecField`,
  `rescaledTwoReg`, `rescaledTwoVecField`, `weightedProdRescaledPos`,
  `weightedProdTwoReg_eq_rescaled`, `weightedProdTwoVecField_eq_rescaled`,
  `weightedProdTwoTrajectory_eq_rescaled`, `weightedProdMultiReg`,
  `weightedProdMultiReg_eq_rescaled`.

## Source correspondence

From `journal_paper.tex` (`arXiv:2606.04709`):

- Section 3, Eq. (21)–(23) (`journal_paper.tex:1052–1164`): `samuilikSingleRep`,
  `samuilikSingleRep_eq_half_iff`,
  `samuilikSingleRep_midpoint_neg`, `samuilikSingleRep_lt_half_of_nonneg`,
  `samuilikSingleRep_concrete_zero`, `samuilikSingleRep_concrete_le`,
  `RegulatoryNetwork.bcwReg_mixed_two`, `RegulatoryNetwork.bcwReg_mixed_two_at_thresholds`,
  `samuilikCanonicalThreshold_mixed_two`, `samuilikReg_mixed_two_canonical`,
  `samuilikReg_mixed_two_eq_half_iff`.
- Section 5, Proposition 9, Eq. (44)–(46), Remark 7 (`journal_paper.tex:1978–2053`):
  `weightedProdGeneRhs`, `weightedProdRescaledPos`, `weightedProdGeneRhs_eq_rescaled`,
  `weightedProdGeneRhs_scale_invariant`, `weightedProdGeneTrajectory_eq_rescaled`,
  `weightedProdTwoReg`, `weightedProdTwoVecField`, `rescaledTwoReg`, `rescaledTwoVecField`,
  `weightedProdTwoReg_eq_rescaled`, `weightedProdTwoVecField_eq_rescaled`,
  `weightedProdTwoTrajectory_eq_rescaled`, `weightedProdMultiReg`,
  `weightedProdMultiReg_eq_rescaled`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2606_04709

/-! ### 1. Structural Comparison with the Samuilik Weighted-Sum Model (§3) -/

section SamuilikComparison

/-- Single-repressor Samuilik regulatory output `f^S(x) = σ(μ (w^S x - θ^S))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def samuilikSingleRep (μ wS θS x : ℝ) : ℝ :=
  Real.sigmoid (μ * (wS * x - θS))

lemma samuilikSingleRep_def (μ wS θS x : ℝ) :
    samuilikSingleRep μ wS θS x = Real.sigmoid (μ * (wS * x - θS)) := rfl

/-- Half-maximal characterization for `samuilikSingleRep`: for `μ ≠ 0` and `w^S ≠ 0`,
`f^S(x) = 1 / 2` if and only if `x = θ^S / w^S`. -/
theorem samuilikSingleRep_eq_half_iff {μ wS : ℝ} (hμ : μ ≠ 0) (hw : wS ≠ 0) (θS x : ℝ) :
    samuilikSingleRep μ wS θS x = 1 / 2 ↔ x = θS / wS := by
  rw [samuilikSingleRep_def, show (1 / 2 : ℝ) = Real.sigmoid 0 by rw [Real.sigmoid_zero]; norm_num,
    Real.sigmoid_inj, mul_eq_zero, or_iff_right hμ, sub_eq_zero]
  exact ⟨fun h ↦ by rw [← h, mul_div_cancel_left₀ x hw], fun h ↦ by rw [h, mul_div_cancel₀ θS hw]⟩

/-- Repression pathology: for a repressor (`w^S < 0`) with positive threshold (`θ^S > 0`), the
half-maximal concentration `x_c = θ^S / w^S` is strictly negative, hence lies outside the
biological concentration domain `x ≥ 0`. -/
theorem samuilikSingleRep_midpoint_neg {wS θS : ℝ} (hw : wS < 0) (hθ : 0 < θS) :
    θS / wS < 0 :=
  div_neg_of_pos_of_neg hθ hw

/-- On `ℝ`, `samuilikSingleRep μ wS θS` is monotonically decreasing when `0 < μ` and `w^S < 0`. -/
theorem samuilikSingleRep_antitone {μ wS : ℝ} (hμ : 0 < μ) (hw : wS < 0) (θS : ℝ) :
    Antitone (samuilikSingleRep μ wS θS) := by
  intro x y hxy
  rw [samuilikSingleRep_def, samuilikSingleRep_def]
  have hwxy : wS * y - θS ≤ wS * x - θS := by nlinarith
  exact Real.sigmoid_le (mul_le_mul_of_nonneg_left hwxy hμ.le)

/-- Over all non-negative biological concentrations `x ≥ 0`, `samuilikSingleRep` with `0 < μ`,
`w^S < 0`, and `0 < θ^S` never reaches `1 / 2` (`f^S(x) ≤ f^S(0) < 1 / 2`). -/
theorem samuilikSingleRep_lt_half_of_nonneg {μ wS θS x : ℝ} (hμ : 0 < μ) (hw : wS < 0)
    (hθ : 0 < θS) (hx : 0 ≤ x) :
    samuilikSingleRep μ wS θS x ≤ samuilikSingleRep μ wS θS 0 ∧
      samuilikSingleRep μ wS θS 0 < 1 / 2 := by
  refine ⟨samuilikSingleRep_antitone hμ hw θS hx, ?_⟩
  rw [samuilikSingleRep_def, mul_zero, zero_sub,
    show (1 / 2 : ℝ) = Real.sigmoid 0 by rw [Real.sigmoid_zero]; norm_num]
  exact Real.sigmoid_lt (by nlinarith)

/-- Concrete single-repressor benchmark (`w = -1`, `μ = 4`, `θ = 3`): at `x = 0`,
`f^{S,-}(0) = 1 / (1 + exp 12)`. -/
theorem samuilikSingleRep_concrete_zero :
    samuilikSingleRep 4 (-1) 3 0 = 1 / (1 + Real.exp 12) := by
  rw [samuilikSingleRep_def, Real.sigmoid_def, one_div]
  congr 2; ring_nf

/-- Concrete single-repressor upper bound: for `w = -1`, `μ = 4`, `θ = 3`, and every `x ≥ 0`,
`f^{S,-}(x) = 1 / (1 + exp (4(x + 3))) ≤ 1 / (1 + exp 12) < 7 * 10⁻⁶`. -/
theorem samuilikSingleRep_concrete_le {x : ℝ} (hx : 0 ≤ x) :
    samuilikSingleRep 4 (-1) 3 x = 1 / (1 + Real.exp (4 * (x + 3))) ∧
      samuilikSingleRep 4 (-1) 3 x ≤ 1 / (1 + Real.exp 12) ∧
      1 / (1 + Real.exp 12) < 7 / 1000000 := by
  have heq : samuilikSingleRep 4 (-1) 3 x = 1 / (1 + Real.exp (4 * (x + 3))) := by
    rw [samuilikSingleRep_def, Real.sigmoid_def, one_div]
    congr 2; ring_nf
  have hmono := (samuilikSingleRep_lt_half_of_nonneg (by norm_num : (0 : ℝ) < 4)
    (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 3) hx).1
  rw [samuilikSingleRep_concrete_zero] at hmono
  refine ⟨heq, hmono, ?_⟩
  have hexp12 : (150000 : ℝ) < Real.exp 12 := by
    have hpow : (2.71 : ℝ) ^ 12 < (Real.exp 1) ^ 12 :=
      pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by decide)
    have h12 : (Real.exp 1) ^ 12 = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h12] at hpow
    linarith [show (150000 : ℝ) < (2.71 : ℝ) ^ 12 by norm_num]
  have hpos : (0 : ℝ) < 1 + Real.exp 12 := by positivity
  rw [div_lt_iff₀ hpos]
  linarith

/-- Mixed two-regulator bcw output: when gene `i` has active regulators `{j₁, j₂}` (`j₁ ≠ j₂`)
with `w_{i j₁} = 1` (activator), `w_{i j₂} = -1` (repressor), and `λ ≠ 0`,
`f_i^{wgt,bc}(x) = 1 / (1 + 3 exp (-λ ((x_{j₁} - θ_{i j₁}) - (x_{j₂} - θ_{i j₂}))))`. -/
theorem RegulatoryNetwork.bcwReg_mixed_two {n : ℕ} (G : RegulatoryNetwork n)
    {i j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (hreg : G.regulators i = {j₁, j₂})
    (hw1 : G.w i j₁ = 1) (hw2 : G.w i j₂ = -1) (hlam : G.lam ≠ 0) (x : Fin n → ℝ) :
    G.bcwReg i x =
      1 / (1 + 3 * Real.exp (-G.lam * ((x j₁ - G.θ i j₁) - (x j₂ - G.θ i j₂)))) := by
  have hm : G.inDegree i = 2 := by
    rw [RegulatoryNetwork.inDegree_def, hreg, Finset.card_pair hne]
  rw [G.bcwReg_eq_one_div (by omega) hlam x, hm, G.weightedSum_eq_sum_regulators i x, hreg,
    Finset.sum_pair hne, hw1, hw2]
  congr 2
  rw [show (2 : ℝ) ^ 2 - 1 = 3 by norm_num]
  congr 2; ring

/-- At `x_{j₁} = θ_{i j₁}` and `x_{j₂} = θ_{i j₂}`, the mixed two-regulator bcw output equals
`1 / 4`, matching the product-of-logistics critical-point value `(1 / 2)^2`. -/
theorem RegulatoryNetwork.bcwReg_mixed_two_at_thresholds {n : ℕ} (G : RegulatoryNetwork n)
    {i j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (hreg : G.regulators i = {j₁, j₂})
    (hw1 : G.w i j₁ = 1) (hw2 : G.w i j₂ = -1) (hlam : G.lam ≠ 0) (x : Fin n → ℝ)
    (hx1 : x j₁ = G.θ i j₁) (hx2 : x j₂ = G.θ i j₂) :
    G.bcwReg i x = 1 / 4 := by
  rw [G.bcwReg_mixed_two hne hreg hw1 hw2 hlam x, hx1, hx2]
  norm_num

/-- Canonical Samuilik threshold collapse for mixed two-regulator regulation: when gene `i` has
weights `w^S_{i j₁} = 1`, `w^S_{i j₂} = -1` (`j₁ ≠ j₂`), and `0` elsewhere,
`θ_i^S = (1 / 2) ∑_j w^S_{ij} = 0`. -/
theorem samuilikCanonicalThreshold_mixed_two {n : ℕ} (wS : Matrix (Fin n) (Fin n) ℝ)
    {i j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (hw1 : wS i j₁ = 1) (hw2 : wS i j₂ = -1)
    (hother : ∀ j, j ≠ j₁ → j ≠ j₂ → wS i j = 0) :
    samuilikCanonicalThreshold wS i = 0 := by
  classical
  rw [samuilikCanonicalThreshold_def]
  have hsum : (∑ j, wS i j) = ∑ j ∈ ({j₁, j₂} : Finset (Fin n)), wS i j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hother j hj.1 hj.2
  rw [hsum, Finset.sum_pair hne, hw1, hw2]; ring

/-- Mixed two-regulator Samuilik formula under the canonical threshold prescription:
`f_i^S(x) = 1 / (1 + exp (-μ_i (x_{j₁} - x_{j₂})))`. -/
theorem samuilikReg_mixed_two_canonical {n : ℕ} (μ : Fin n → ℝ) (wS : Matrix (Fin n) (Fin n) ℝ)
    {i j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (hw1 : wS i j₁ = 1) (hw2 : wS i j₂ = -1)
    (hother : ∀ j, j ≠ j₁ → j ≠ j₂ → wS i j = 0) (x : Fin n → ℝ) :
    samuilikReg μ wS (samuilikCanonicalThreshold wS) i x =
      1 / (1 + Real.exp (-μ i * (x j₁ - x j₂))) := by
  classical
  rw [samuilikReg_def, samuilikCanonicalThreshold_mixed_two wS hne hw1 hw2 hother, sub_zero]
  have hsum : (∑ j, wS i j * x j) = ∑ j ∈ ({j₁, j₂} : Finset (Fin n)), wS i j * x j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [hother j hj.1 hj.2, zero_mul]
  rw [hsum, Finset.sum_pair hne, hw1, hw2, Real.sigmoid_def, one_div]
  congr 2; ring_nf

/-- Scale-free inflection hyperplane of the canonical mixed Samuilik formulation: for `μ_i ≠ 0`,
`f_i^S(x) = 1 / 2` holds if and only if `x_{j₁} = x_{j₂}`, independent of any biological scale. -/
theorem samuilikReg_mixed_two_eq_half_iff {n : ℕ} (μ : Fin n → ℝ) (wS : Matrix (Fin n) (Fin n) ℝ)
    {i j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (hw1 : wS i j₁ = 1) (hw2 : wS i j₂ = -1)
    (hother : ∀ j, j ≠ j₁ → j ≠ j₂ → wS i j = 0) (hμ : μ i ≠ 0) (x : Fin n → ℝ) :
    samuilikReg μ wS (samuilikCanonicalThreshold wS) i x = 1 / 2 ↔ x j₁ = x j₂ := by
  rw [samuilikReg_mixed_two_canonical μ wS hne hw1 hw2 hother x]
  have hsig : 1 / (1 + Real.exp (-μ i * (x j₁ - x j₂))) =
      Real.sigmoid (μ i * (x j₁ - x j₂)) := by
    rw [Real.sigmoid_def, one_div, show -(μ i * (x j₁ - x j₂)) = -μ i * (x j₁ - x j₂) by ring]
  rw [hsig, show (1 / 2 : ℝ) = Real.sigmoid 0 by rw [Real.sigmoid_zero]; norm_num,
    Real.sigmoid_inj, mul_eq_zero, or_iff_right hμ, sub_eq_zero]

end SamuilikComparison

/-! ### 2. Parameter-Rescaling Equivalence for Positive-Weight Product Models (§5) -/

section WeightRescaling

/-- Positive-weight two-regulator product-of-logistics ODE right-hand side for gene `i` in an
`n`-gene network regulated by activator `j` (`w_{ij} > 0`, steepness `λ_{ij}`, threshold `θ_{ij}`)
and repressor `k` (`w_{ik} > 0`, steepness `λ_{ik}`, threshold `θ_{ik}`):
`κ_i [σ(λ_{ij}(w_{ij} x_j - θ_{ij})) · σ(λ_{ik}(θ_{ik} - w_{ik} x_k))] - γ_i x_i`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightedProdGeneRhs {n : ℕ}
    (κ_i γ_i lam_ij w_ij θ_ij lam_ik w_ik θ_ik : ℝ) (i j k : Fin n) (x : Fin n → ℝ) : ℝ :=
  κ_i * (Real.sigmoid (lam_ij * (w_ij * x j - θ_ij)) *
      Real.sigmoid (lam_ik * (θ_ik - w_ik * x k))) - γ_i * x i

lemma weightedProdGeneRhs_def {n : ℕ} (κ_i γ_i lam_ij w_ij θ_ij lam_ik w_ik θ_ik : ℝ)
    (i j k : Fin n) (x : Fin n → ℝ) :
    weightedProdGeneRhs κ_i γ_i lam_ij w_ij θ_ij lam_ik w_ik θ_ik i j k x =
      κ_i * (Real.sigmoid (lam_ij * (w_ij * x j - θ_ij)) *
          Real.sigmoid (lam_ik * (θ_ik - w_ik * x k))) - γ_i * x i := rfl

/-- Parameter-rescaling identity for a gene `i` regulated by activator `j` (`w_{ij} > 0`) and
repressor `k` (`w_{ik} > 0`) with heterogeneous steepnesses `λ_{ij}, λ_{ik} > 0` and thresholds
`θ_{ij}, θ_{ik} > 0`: under `λ'_{ij} = λ_{ij} w_{ij} > 0`, `θ'_{ij} = θ_{ij} / w_{ij} > 0`,
`λ'_{ik} = λ_{ik} w_{ik} > 0`, and `θ'_{ik} = θ_{ik} / w_{ik} > 0`, the weighted product dynamics
coincide identically with the unit-weight product dynamics. -/
theorem weightedProdGeneRhs_eq_rescaled {n : ℕ}
    {κ_i γ_i lam_ij w_ij θ_ij lam_ik w_ik θ_ik : ℝ}
    (hlam_ij : 0 < lam_ij) (hw_ij : 0 < w_ij) (hθ_ij : 0 < θ_ij)
    (hlam_ik : 0 < lam_ik) (hw_ik : 0 < w_ik) (hθ_ik : 0 < θ_ik)
    (i j k : Fin n) (x : Fin n → ℝ) :
    (0 < lam_ij * w_ij ∧ 0 < θ_ij / w_ij ∧ 0 < lam_ik * w_ik ∧ 0 < θ_ik / w_ik) ∧
      weightedProdGeneRhs κ_i γ_i lam_ij w_ij θ_ij lam_ik w_ik θ_ik i j k x =
        weightedProdGeneRhs κ_i γ_i (lam_ij * w_ij) 1 (θ_ij / w_ij)
          (lam_ik * w_ik) 1 (θ_ik / w_ik) i j k x := by
  refine ⟨⟨mul_pos hlam_ij hw_ij, div_pos hθ_ij hw_ij,
    mul_pos hlam_ik hw_ik, div_pos hθ_ik hw_ik⟩, ?_⟩
  simp only [weightedProdGeneRhs_def]
  congr 2
  congr 1
  · congr 1; field_simp [hw_ij.ne']
  · congr 1; field_simp [hw_ik.ne']

/-- Non-identifiability of individual `(λ, θ, w)` triples (`rem:identifiability`): scaling
`(λ, w, θ) ↦ (λ / α, α w, α θ)` with `α > 0` preserves the products `λ w`, ratios `θ / w`, and
the entire ODE right-hand side identically. -/
theorem weightedProdGeneRhs_scale_invariant {n : ℕ}
    {κ_i γ_i lam_ij w_ij θ_ij lam_ik w_ik θ_ik α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (i j k : Fin n) (x : Fin n → ℝ) :
    (lam_ij / α) * (α * w_ij) = lam_ij * w_ij ∧
      (α * θ_ij) / (α * w_ij) = θ_ij / w_ij ∧
      (lam_ik / β) * (β * w_ik) = lam_ik * w_ik ∧
      (β * θ_ik) / (β * w_ik) = θ_ik / w_ik ∧
      weightedProdGeneRhs κ_i γ_i (lam_ij / α) (α * w_ij) (α * θ_ij)
          (lam_ik / β) (β * w_ik) (β * θ_ik) i j k x =
        weightedProdGeneRhs κ_i γ_i lam_ij w_ij θ_ij lam_ik w_ik θ_ik i j k x := by
  refine ⟨by field_simp [hα], by field_simp [hα], by field_simp [hβ], by field_simp [hβ], ?_⟩
  simp only [weightedProdGeneRhs_def]
  congr 2
  congr 1
  · congr 1; field_simp [hα]
  · congr 1; field_simp [hβ]

/-- Trajectory equivalence for `weightedProdGeneRhs`: any trajectory `x : ℝ → ℝ^n` satisfies gene
`i`'s positive-weight product ODE on `S ⊆ ℝ` if and only if it satisfies the rescaled unit-weight
ODE on `S`. -/
theorem weightedProdGeneTrajectory_eq_rescaled {n : ℕ}
    {κ_i γ_i lam_ij w_ij θ_ij lam_ik w_ik θ_ik : ℝ}
    (hw_ij : 0 < w_ij) (hw_ik : 0 < w_ik)
    (i j k : Fin n) (S : Set ℝ) (x : ℝ → Fin n → ℝ) :
    (∀ t ∈ S, HasDerivWithinAt (fun s ↦ x s i)
        (weightedProdGeneRhs κ_i γ_i lam_ij w_ij θ_ij lam_ik w_ik θ_ik i j k (x t)) S t) ↔
      (∀ t ∈ S, HasDerivWithinAt (fun s ↦ x s i)
        (weightedProdGeneRhs κ_i γ_i (lam_ij * w_ij) 1 (θ_ij / w_ij)
          (lam_ik * w_ik) 1 (θ_ik / w_ik) i j k (x t)) S t) := by
  refine forall₂_congr fun t _ ↦ ?_
  have h1 : lam_ij * (w_ij * x t j - θ_ij) = (lam_ij * w_ij) * (1 * x t j - θ_ij / w_ij) := by
    field_simp [hw_ij.ne']
  have h2 : lam_ik * (θ_ik - w_ik * x t k) = (lam_ik * w_ik) * (θ_ik / w_ik - 1 * x t k) := by
    field_simp [hw_ik.ne']
  simp only [weightedProdGeneRhs_def, h1, h2]

/-- Two-gene positive-weight product-of-logistics regulatory function: gene `0` (`x_1`) is
activated by `x_1` (`w_{11} > 0`) and repressed by `x_2` (`w_{12} > 0`), while gene `1` (`x_2`) is
activated by `x_1` (`w_{21} > 0`) and self-repressed by `x_2` (`w_{22} > 0`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightedProdTwoReg (lam : ℝ) (w θ : Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => Real.sigmoid (lam * (w 0 0 * x 0 - θ 0 0)) *
      Real.sigmoid (lam * (θ 0 1 - w 0 1 * x 1))
  | 1 => Real.sigmoid (lam * (w 1 0 * x 0 - θ 1 0)) *
      Real.sigmoid (lam * (θ 1 1 - w 1 1 * x 1))

/-- Two-gene positive-weight product-of-logistics ODE right-hand side. -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightedProdTwoVecField (κ γ : Fin 2 → ℝ) (lam : ℝ)
    (w θ : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ κ i * weightedProdTwoReg lam w θ x i - γ i * x i

lemma weightedProdTwoVecField_def (κ γ : Fin 2 → ℝ) (lam : ℝ)
    (w θ : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    weightedProdTwoVecField κ γ lam w θ x =
      fun i ↦ κ i * weightedProdTwoReg lam w θ x i - γ i * x i := rfl

/-- Rescaled unit-weight product-of-logistics factor output with per-interaction steepness
`λ̃_{ij} = λ w_{ij}` and rescaled threshold `θ̃_{ij} = θ_{ij} / w_{ij}`. -/
@[nolint defsWithUnderscore]
noncomputable def rescaledTwoReg (lamTilde θTilde : Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => logisticAct (x 0) (θTilde 0 0) (lamTilde 0 0) *
      logisticRep (x 1) (θTilde 0 1) (lamTilde 0 1)
  | 1 => logisticAct (x 0) (θTilde 1 0) (lamTilde 1 0) *
      logisticRep (x 1) (θTilde 1 1) (lamTilde 1 1)

/-- Rescaled unit-weight two-gene product-of-logistics ODE right-hand side. -/
@[nolint defsWithUnderscore]
noncomputable def rescaledTwoVecField (κ γ : Fin 2 → ℝ)
    (lamTilde θTilde : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ κ i * rescaledTwoReg lamTilde θTilde x i - γ i * x i

/-- Positivity preservation of rescaled parameters: for `λ > 0`, `w_{ij} > 0`, and `θ_{ij} > 0`,
both `λ̃_{ij} = λ w_{ij} > 0` and `θ̃_{ij} = θ_{ij} / w_{ij} > 0`. -/
theorem weightedProdRescaledPos {n : ℕ} {lam : ℝ} {w θ : Matrix (Fin n) (Fin n) ℝ}
    (hlam : 0 < lam) (hw : ∀ i j, 0 < w i j) (hθ : ∀ i j, 0 < θ i j) (i j : Fin n) :
    0 < lam * w i j ∧ 0 < θ i j / w i j :=
  ⟨mul_pos hlam (hw i j), div_pos (hθ i j) (hw i j)⟩

/-- Exact regulatory-output identity under `λ̃_{ij} = λ w_{ij}` and `θ̃_{ij} = θ_{ij} / w_{ij}`. -/
theorem weightedProdTwoReg_eq_rescaled (lam : ℝ) {w : Matrix (Fin 2) (Fin 2) ℝ}
    (hw : ∀ i j, 0 < w i j) (θ : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    weightedProdTwoReg lam w θ x =
      rescaledTwoReg (fun i j ↦ lam * w i j) (fun i j ↦ θ i j / w i j) x := by
  ext i
  fin_cases i <;>
  · simp only [weightedProdTwoReg, rescaledTwoReg, logisticAct_def, logisticRep_def]
    congr 1
    · congr 1; field_simp [(hw _ _).ne']
    · congr 1; field_simp [(hw _ _).ne']

/-- Exact vector-field identity on all of `ℝ^2` between the positive-weight product-of-logistics
system and the unit-weight rescaled product-of-logistics system. -/
theorem weightedProdTwoVecField_eq_rescaled (κ γ : Fin 2 → ℝ) (lam : ℝ)
    {w : Matrix (Fin 2) (Fin 2) ℝ} (hw : ∀ i j, 0 < w i j) (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    weightedProdTwoVecField κ γ lam w θ =
      rescaledTwoVecField κ γ (fun i j ↦ lam * w i j) (fun i j ↦ θ i j / w i j) := by
  ext x i
  simp [weightedProdTwoVecField, rescaledTwoVecField, weightedProdTwoReg_eq_rescaled lam hw θ x]

/-- Exact trajectory equivalence: every trajectory `x : ℝ → ℝ^2` solving the positive-weight
product-of-logistics ODE on a set `S ⊆ ℝ` (`S = ℝ` or `S = [0, ∞)`) is a solution of the rescaled
unit-weight system, and vice versa. -/
theorem weightedProdTwoTrajectory_eq_rescaled (κ γ : Fin 2 → ℝ) (lam : ℝ)
    {w : Matrix (Fin 2) (Fin 2) ℝ} (hw : ∀ i j, 0 < w i j) (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (S : Set ℝ) (x : ℝ → Fin 2 → ℝ) :
    (∀ t ∈ S, HasDerivWithinAt x (weightedProdTwoVecField κ γ lam w θ (x t)) S t) ↔
      (∀ t ∈ S, HasDerivWithinAt x
        (rescaledTwoVecField κ γ (fun i j ↦ lam * w i j) (fun i j ↦ θ i j / w i j) (x t)) S t) := by
  rw [weightedProdTwoVecField_eq_rescaled κ γ lam hw θ]

/-- General `n`-gene positive-weight product-of-logistics regulatory function with activator set
`𝒜`, repressor set `ℛ`, positive weights `w_{ij} > 0`, and raw thresholds `θ_{ij}`. -/
@[nolint defsWithUnderscore]
noncomputable def weightedProdMultiReg {n : ℕ} (𝒜 ℛ : Finset (Fin n)) (lam : ℝ)
    (w θ : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∏ j ∈ 𝒜, Real.sigmoid (lam * (w j * x j - θ j))) *
    (∏ k ∈ ℛ, Real.sigmoid (lam * (θ k - w k * x k)))

/-- General `n`-gene parameter-rescaling identity: for positive weights `w_j > 0`,
`weightedProdMultiReg` coincides identically on `ℝ^n` with the unit-weight product using
per-regulator steepnesses `λ̃_j = λ w_j` and thresholds `θ̃_j = θ_j / w_j`. -/
theorem weightedProdMultiReg_eq_rescaled {n : ℕ} (𝒜 ℛ : Finset (Fin n)) (lam : ℝ)
    {w : Fin n → ℝ} (hw : ∀ j, 0 < w j) (θ x : Fin n → ℝ) :
    weightedProdMultiReg 𝒜 ℛ lam w θ x =
      (∏ j ∈ 𝒜, logisticAct (x j) (θ j / w j) (lam * w j)) *
        (∏ k ∈ ℛ, logisticRep (x k) (θ k / w k) (lam * w k)) := by
  simp only [weightedProdMultiReg, logisticAct_def, logisticRep_def]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1; field_simp [(hw j).ne']
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 1; field_simp [(hw k).ne']

end WeightRescaling

end Papers.arxiv_2606_04709

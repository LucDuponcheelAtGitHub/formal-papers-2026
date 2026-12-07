module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Luo, Pedro Henrique Silva Coutinho,
   Victor Hugo Pereira Rodrigues, Tiago Roux Oliveira, Miroslav Krstic, "Towards Co-Designed
   Event-Triggered Extremum Seeking", arXiv:2608.10246v1, https://arxiv.org/abs/2608.10246v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2608_10246.CoDesignLMI
public import Papers.arxiv_2608_10246.ProblemFormulation

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Convex Co-Design Optimization Problem and 2D Numerical Benchmark

Formalizes Section III-C (`\label{optproblem}`, `\label{eq:min_tr}`–`\label{eq:min_matriz}`) and
Section IV (`\label{sec:sim_siso}`) of Luo, Coutinho, Rodrigues, Oliveira, and Krstic,
*"Towards Co-Designed Event-Triggered Extremum Seeking"* (`arXiv:2608.10246`):

1. **Co-design SDP formulation & Schur-complement equivalence**
   (`\label{eq:min_tr}`–`\label{eq:min_matriz}`, `line 716`):
   `schurInverseBoundBlock`, `coDesignTraceObjective`, `CoDesignSDPFeasible`,
   `DiagCoDesignSDPFeasible`, `schur_complement_neg_block_iff` (`W⁻¹ ≺ Q`),
   `trace_bound_implies_eigenvalue_bounds`, and `diag_sdp_feasible_imp_full_feasible`.
2. **Exact 2D simulation benchmark & non-vacuity certificate** (`\label{sec:sim_siso}`):
   nominal Hessian `benchmarkH0 = !![100, 30; 30, 20]`, positive definiteness `benchmarkH0_posDef`,
   interval-uncertainty polytope `benchmarkHVerts` (`σ̄ = 0.6`), non-resonant rational frequency
   ratios `benchmarkOmegaRatio = ![1, 7]` (`benchmarkOmegaRatio_nonResonant`), and an explicit
   full-matrix co-design SDP certificate `(benchmarkW, benchmarkZ, benchmarkQ, benchmarkQtildeE,
   benchmarkQtildeG)` with `η = 1` and trace objective `249 / 25 ≤ 10`
   (`benchmark_coDesign_sdp_certificate`).

## Main declarations

- `schurInverseBoundBlock`, `coDesignTraceObjective`, `CoDesignSDPFeasible`,
  `DiagCoDesignSDPFeasible`
- `schur_complement_neg_block_iff`, `trace_bound_implies_eigenvalue_bounds`,
  `diag_sdp_feasible_imp_full_feasible`
- `benchmarkH0`, `benchmarkH0_posDef`, `benchmarkSigmaBar`, `benchmarkHVerts`,
  `benchmarkHVerts_posDef`, `benchmarkOmegaRatio`, `benchmarkOmegaRatio_nonResonant`,
  `benchmarkW`, `benchmarkZ`, `benchmarkQ`, `benchmarkQtildeE`, `benchmarkQtildeG`,
  `benchmark_coDesign_sdp_certificate`

## Source correspondence

Corresponds to `L_CSS2026.tex`, Section III-C
(`\label{optproblem}`, `\label{eq:min_tr}`–`\label{eq:min_matriz}`) and Section IV
(`\label{sec:sim_siso}`).

-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_10246

noncomputable section

/-! ### 1. Convex Co-Design SDP Formulation and Schur-Complement Reduction -/

section CoDesignOptimization

variable {n N : ℕ}

/-- The `2n × 2n` Schur-complement matrix constraint `[[ -Q, I ], [ I, -W ]]`
(`\label{eq:min_matriz}`). -/
def schurInverseBoundBlock (Q W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (-Q) 1 1 (-W)

/-- Linear trace objective `tr(Q̃_e + Q̃_G + Q)` minimized in `\label{eq:min_tr}`. -/
def coDesignTraceObjective (QtildeE QtildeG Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (QtildeE + QtildeG + Q)

/-- Full-structure co-design SDP feasibility (`\label{eq:min_tr}`–`\label{eq:min_matriz}`):
positive definite `W, Q, Q̃_e, Q̃_G`, Schur-complement LMI `[[ -Q, I ], [ I, -W ]] ≺ 0`,
and polytopic co-design LMI `CoDesignLMIFeasible HVerts W Z Q̃_e Q̃_G η`. -/
def CoDesignSDPFeasible (HVerts : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (W Z Q QtildeE QtildeG : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) : Prop :=
  W.PosDef ∧ Q.PosDef ∧ QtildeE.PosDef ∧ QtildeG.PosDef ∧
    (-schurInverseBoundBlock Q W).PosDef ∧
    CoDesignLMIFeasible HVerts W Z QtildeE QtildeG η

/-- Diagonal-structure co-design SDP feasibility (`Remark 1` and `Section IV`):
restricts `(W, Z, Q, Q̃_e, Q̃_G)` to diagonal matrices. -/
def DiagCoDesignSDPFeasible (HVerts : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (w z q qtildeE qtildeG : Fin n → ℝ) (η : ℝ) : Prop :=
  CoDesignSDPFeasible HVerts (Matrix.diagonal w) (Matrix.diagonal z)
    (Matrix.diagonal q) (Matrix.diagonal qtildeE) (Matrix.diagonal qtildeG) η

/-- Any feasible diagonal co-design solution embeds into `CoDesignSDPFeasible` with the
identical trace objective (`Section IV`, `line 741`). -/
theorem diag_sdp_feasible_imp_full_feasible
    {HVerts : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {w z q qtildeE qtildeG : Fin n → ℝ} {η : ℝ}
    (hDiag : DiagCoDesignSDPFeasible HVerts w z q qtildeE qtildeG η) :
    ∃ W Z Q QtildeE QtildeG : Matrix (Fin n) (Fin n) ℝ,
      CoDesignSDPFeasible HVerts W Z Q QtildeE QtildeG η ∧
        coDesignTraceObjective QtildeE QtildeG Q =
          coDesignTraceObjective (Matrix.diagonal qtildeE) (Matrix.diagonal qtildeG)
            (Matrix.diagonal q) :=
  ⟨Matrix.diagonal w, Matrix.diagonal z, Matrix.diagonal q,
    Matrix.diagonal qtildeE, Matrix.diagonal qtildeG, hDiag, rfl⟩

/-- **Schur-complement equivalence (`\label{eq:min_matriz}`, `line 716`)**:
when `W.PosDef`, `(-schurInverseBoundBlock Q W).PosDef` holds if and only if `(Q - W⁻¹).PosDef`
(i.e. `W⁻¹ ≺ Q`). -/
theorem schur_complement_neg_block_iff {Q W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef) :
    (-schurInverseBoundBlock Q W).PosDef ↔ (Q - W⁻¹).PosDef := by
  let _ : Invertible W := hW.isUnit.invertible
  have hPW : W⁻¹ * W = 1 := Matrix.inv_mul_of_invertible W
  have hWP : W * W⁻¹ = 1 := Matrix.mul_inv_of_invertible W
  let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks 1 0 (-W⁻¹) 1
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_fromBlocks_zero₁₂]
    exact ⟨isUnit_one, isUnit_one⟩
  have hconj : star U * Matrix.fromBlocks (Q - W⁻¹) 0 0 W * U = -schurInverseBoundBlock Q W := by
    have hstar : star U = Matrix.fromBlocks 1 (-W⁻¹) 0 1 := by
      ext r c
      rcases r with r₁ | r₂ <;> rcases c with c₁ | c₂
      · simp [U, Matrix.one_apply, eq_comm]
      · simpa [U] using (hW.inv.isHermitian.apply c₂ r₁).symm
      · simp [U]
      · simp [U, Matrix.one_apply, eq_comm]
    rw [hstar]
    simp only [U, schurInverseBoundBlock, Matrix.fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.neg_mul, Matrix.mul_neg, hPW, hWP]
    ext r c
    rcases r with r₁ | r₂ <;> rcases c with c₁ | c₂ <;> simp [sub_eq_add_neg]
  rw [← hconj, Matrix.IsUnit.posDef_star_left_conjugate_iff hU_unit]
  have h_elim_dot : ∀ (a₁ b₁ a₂ b₂ : Fin n → ℝ),
      Sum.elim a₁ a₂ ⬝ᵥ Sum.elim b₁ b₂ = a₁ ⬝ᵥ b₁ + a₂ ⬝ᵥ b₂ := fun a₁ b₁ a₂ b₂ ↦ by
    simp [dotProduct, Fintype.sum_sum_type]
  constructor
  · intro hBlk
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · have hH := hBlk.isHermitian
      rw [Matrix.IsHermitian] at hH ⊢
      ext i j
      simpa using congr_fun (congr_fun hH (Sum.inl i)) (Sum.inl j)
    · have hne : (Sum.elim x (0 : Fin n → ℝ)) ≠ 0 := fun h0 ↦
        hx (funext fun i ↦ congr_fun h0 (Sum.inl i))
      have hpos := hBlk.dotProduct_mulVec_pos hne
      simpa [Matrix.fromBlocks_mulVec, h_elim_dot] using hpos
  · intro hDiff
    have hHerm : (Matrix.fromBlocks (Q - W⁻¹) 0 0 W).IsHermitian := by
      rw [Matrix.IsHermitian]
      ext r c
      rcases r with r₁ | r₂ <;> rcases c with c₁ | c₂
      · simpa using (hDiff.isHermitian.apply c₁ r₁).symm
      · simp
      · simp
      · simpa using (hW.isHermitian.apply c₂ r₂).symm
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
    let u : Fin n → ℝ := fun i ↦ v (Sum.inl i)
    let w : Fin n → ℝ := fun i ↦ v (Sum.inr i)
    have hv_eq : v = Sum.elim u w := funext fun x ↦ by rcases x with i | i <;> rfl
    rw [hv_eq] at hv ⊢
    simp only [star_trivial, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.zero_mulVec, add_zero, zero_add, h_elim_dot]
    by_cases hu : u = 0
    · have hw : w ≠ 0 := fun hw0 ↦ hv (by ext x; rcases x with i | i <;> simp [hu, hw0])
      simp only [hu, zero_dotProduct, zero_add]
      exact hW.dotProduct_mulVec_pos hw
    · exact add_pos_of_pos_of_nonneg (hDiff.dotProduct_mulVec_pos hu)
        (hW.posSemidef.dotProduct_mulVec_nonneg w)

/-- **Trace-to-eigenvalue bound (`line 715`–`717`)**:
for any positive definite matrix `M`, `λ_max(M) ≤ tr(M)`, so bounding the trace objective
`tr(Q̃_e + Q̃_G + Q) ≤ J` simultaneously bounds `λ_max(Q̃_e)`, `λ_max(Q̃_G)`, and `λ_max(Q)`
by `J`. -/
theorem trace_bound_implies_eigenvalue_bounds [NeZero n]
    {Q QtildeE QtildeG : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (hQe : QtildeE.PosDef) (hQG : QtildeG.PosDef)
    {J : ℝ} (hJ : coDesignTraceObjective QtildeE QtildeG Q ≤ J) :
    hQe.isHermitian.maxEigenvalue ≤ J ∧
      hQG.isHermitian.maxEigenvalue ≤ J ∧
      hQ.isHermitian.maxEigenvalue ≤ J := by
  have heig_pos : ∀ {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (i : Fin n),
      0 < hM.isHermitian.eigenvalues i := fun hM i ↦
    (hM.isHermitian.posDef_iff_eigenvalues_pos.mp hM) i
  have hle_tr : ∀ {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef),
      hM.isHermitian.maxEigenvalue ≤ M.trace := by
    intro M hM
    rw [hM.isHermitian.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    obtain ⟨i₀, hi₀⟩ := hM.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    rw [← hi₀]
    exact Finset.single_le_sum (fun i _ ↦ (heig_pos hM i).le) (Finset.mem_univ i₀)
  have htr_pos : ∀ {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef), 0 ≤ M.trace := by
    intro M hM
    have hmin_pos : 0 < hM.isHermitian.minEigenvalue :=
      hM.isHermitian.posDef_iff_minEigenvalue_pos.mp hM
    have hmin_max : hM.isHermitian.minEigenvalue ≤ hM.isHermitian.maxEigenvalue := by
      rw [hM.isHermitian.maxEigenvalue_def]
      exact hM.isHermitian.minEigenvalue_le_eigenvalues₀ ⟨0, Fintype.card_pos⟩
    exact le_trans hmin_pos.le (le_trans hmin_max (hle_tr hM))
  have hsum : coDesignTraceObjective QtildeE QtildeG Q =
      QtildeE.trace + QtildeG.trace + Q.trace := by
    simp [coDesignTraceObjective, Matrix.trace_add]
  have h1 := hle_tr hQe
  have h2 := hle_tr hQG
  have h3 := hle_tr hQ
  have hp1 := htr_pos hQe
  have hp2 := htr_pos hQG
  have hp3 := htr_pos hQ
  exact ⟨by linarith, by linarith, by linarith⟩

end CoDesignOptimization

/-! ### 2. Section IV: Exact 2D Simulation Benchmark and Co-Design Certificate -/

section Benchmark2D

/-- Nominal `2 × 2` Hessian matrix `H₀ = [[100, 30], [30, 20]]` (`Section IV`, `line 725`). -/
def benchmarkH0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![100, 30], ![30, 20]]

/-- Relative Hessian uncertainty bound `σ̄ = 0.6` (`Section IV`, `line 731`). -/
def benchmarkSigmaBar : ℝ := 3 / 5

/-- Two-vertex Hessian uncertainty polytope `[H₁, H₂]` with `H₁ = (1 - σ̄) H₀` and
`H₂ = (1 + σ̄) H₀` (`Section IV`, `line 723`). -/
def benchmarkHVerts : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![((1 - benchmarkSigmaBar) • benchmarkH0), ((1 + benchmarkSigmaBar) • benchmarkH0)]

/-- Perturbation frequency ratios `ω' = [1, 7]` (`Section IV`, `line 731`). -/
def benchmarkOmegaRatio : Fin 2 → ℚ := ![1, 7]

/-- Perturbation amplitudes `a = [0.1, 0.1]` (`Section IV`, `line 731`). -/
def benchmarkAmp : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 10, 1 / 10]

/-- Optimal map value `Q* = 100` (`Section IV`, `line 731`). -/
def benchmarkQStar : ℝ := 100

/-- Optimal parameter vector `θ* = [2, 4]ᵀ` (`Section IV`, `line 731`). -/
def benchmarkThetaStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2, 4]

/-- Initial parameter estimate `θ̂(0) = [2.5, 5]ᵀ` (`Section IV`, `line 731`). -/
def benchmarkThetaHat0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![5 / 2, 5]

/-- `benchmarkH0` is symmetric positive definite (`trace = 120 > 0`, `det = 1100 > 0`). -/
theorem benchmarkH0_posDef : benchmarkH0.PosDef := by
  have hsymm : benchmarkH0.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [benchmarkH0]
  have hherm : benchmarkH0.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsymm
  rw [hherm.posDef_fin_two_iff_trace_pos_and_det_pos]
  constructor
  · simp [benchmarkH0, Matrix.trace_fin_two]; norm_num
  · simp [benchmarkH0, Matrix.det_fin_two]; norm_num

private lemma posDef_smul {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    {c : ℝ} (hc : 0 < c) : (c • A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, (hA.isHermitian).eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hc (hA.dotProduct_mulVec_pos hx)

/-- Both polytope vertices `H₁ = 0.4 H₀` and `H₂ = 1.6 H₀` are symmetric positive definite. -/
theorem benchmarkHVerts_posDef (i : Fin 2) : (benchmarkHVerts i).PosDef := by
  fin_cases i
  · simpa [benchmarkHVerts, benchmarkSigmaBar] using
      posDef_smul benchmarkH0_posDef (by norm_num : (0 : ℝ) < 1 - 3 / 5)
  · simpa [benchmarkHVerts, benchmarkSigmaBar] using
      posDef_smul benchmarkH0_posDef (by norm_num : (0 : ℝ) < 1 + 3 / 5)

/-- Verification of Assumption 1 (`NonResonantFrequencyRatio`) for `ω' = [1, 7]`. -/
theorem benchmarkOmegaRatio_nonResonant : NonResonantFrequencyRatio benchmarkOmegaRatio := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [benchmarkOmegaRatio]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [benchmarkOmegaRatio]
  · intro i j k _; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [benchmarkOmegaRatio] <;> norm_num
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [benchmarkOmegaRatio]
  · intro i k l; fin_cases i <;> fin_cases k <;> fin_cases l <;>
      norm_num [benchmarkOmegaRatio]
  · intro i k l hkl; fin_cases i <;> fin_cases k <;> fin_cases l <;>
      simp_all [benchmarkOmegaRatio] <;> norm_num

private lemma scalarBlock3_posDef {a₁₁ a₁₂ a₂₂ a₁₃ a₃₃ : ℝ}
    (h1 : 0 < a₁₁) (h2 : 0 < a₁₁ * a₂₂ - a₁₂ ^ 2)
    (h3 : 0 < a₃₃ * (a₁₁ * a₂₂ - a₁₂ ^ 2) - a₁₃ ^ 2 * a₂₂) :
    (Matrix.fromBlocks
      (Matrix.fromBlocks (a₁₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (a₁₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (a₁₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (a₂₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      (Matrix.of fun r c ↦ Sum.elim (fun r₁ ↦ (a₁₃ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) r₁ c)
        (fun _ ↦ 0) r)
      (Matrix.of fun r c ↦ Sum.elim (fun c₁ ↦ (a₁₃ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) r c₁)
        (fun _ ↦ 0) c)
      (a₃₃ • (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosDef := by
  set M := Matrix.fromBlocks
    (Matrix.fromBlocks (a₁₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (a₁₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (a₁₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (a₂₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    (Matrix.of fun r c ↦ Sum.elim (fun r₁ ↦ (a₁₃ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) r₁ c)
      (fun _ ↦ 0) r)
    (Matrix.of fun r c ↦ Sum.elim (fun c₁ ↦ (a₁₃ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) r c₁)
      (fun _ ↦ 0) c)
    (a₃₃ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hHerm : M.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext r c
    rcases r with (r₁ | r₂) | r₃ <;> rcases c with (c₁ | c₂) | c₃ <;>
      simp [M, Matrix.one_apply, eq_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  have hne10 : ¬ ((1 : Fin 2) = 0) := by decide
  have hquad : star v ⬝ᵥ M *ᵥ v =
      ∑ j : Fin 2,
        (a₁₁ * (v (Sum.inl (Sum.inl j))) ^ 2 +
         2 * a₁₂ * v (Sum.inl (Sum.inl j)) * v (Sum.inl (Sum.inr j)) +
         a₂₂ * (v (Sum.inl (Sum.inr j))) ^ 2 +
         2 * a₁₃ * v (Sum.inl (Sum.inl j)) * v (Sum.inr j) +
         a₃₃ * (v (Sum.inr j)) ^ 2) := by
    simp only [M, star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two,
      Fin.zero_ne_one, hne10, ↓reduceIte]
    ring
  rw [hquad]
  have hscale : 0 < a₁₁ * (a₁₁ * a₂₂ - a₁₂ ^ 2) := mul_pos h1 h2
  refine lt_of_mul_lt_mul_left ?_ hscale.le
  rw [mul_zero, Finset.mul_sum]
  have hsq_id : ∀ x y z : ℝ, (a₁₁ * (a₁₁ * a₂₂ - a₁₂ ^ 2)) *
      (a₁₁ * x ^ 2 + 2 * a₁₂ * x * y + a₂₂ * y ^ 2 + 2 * a₁₃ * x * z + a₃₃ * z ^ 2) =
      (a₁₁ * a₂₂ - a₁₂ ^ 2) * (a₁₁ * x + a₁₂ * y + a₁₃ * z) ^ 2 +
      (a₁₂ * a₁₃ * z - (a₁₁ * a₂₂ - a₁₂ ^ 2) * y) ^ 2 +
      a₁₁ * (a₃₃ * (a₁₁ * a₂₂ - a₁₂ ^ 2) - a₁₃ ^ 2 * a₂₂) * z ^ 2 := fun x y z ↦ by ring
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      0 ≤ (a₁₁ * (a₁₁ * a₂₂ - a₁₂ ^ 2)) *
        (a₁₁ * (v (Sum.inl (Sum.inl j))) ^ 2 +
         2 * a₁₂ * v (Sum.inl (Sum.inl j)) * v (Sum.inl (Sum.inr j)) +
         a₂₂ * (v (Sum.inl (Sum.inr j))) ^ 2 +
         2 * a₁₃ * v (Sum.inl (Sum.inl j)) * v (Sum.inr j) +
         a₃₃ * (v (Sum.inr j)) ^ 2) := by
    intro j _
    rw [hsq_id]
    have t1 : 0 ≤ (a₁₁ * a₂₂ - a₁₂ ^ 2) *
        (a₁₁ * v (Sum.inl (Sum.inl j)) + a₁₂ * v (Sum.inl (Sum.inr j)) +
          a₁₃ * v (Sum.inr j)) ^ 2 := mul_nonneg h2.le (sq_nonneg _)
    have t2 : 0 ≤ (a₁₂ * a₁₃ * v (Sum.inr j) -
        (a₁₁ * a₂₂ - a₁₂ ^ 2) * v (Sum.inl (Sum.inr j))) ^ 2 := sq_nonneg _
    have t3 : 0 ≤ a₁₁ * (a₃₃ * (a₁₁ * a₂₂ - a₁₂ ^ 2) - a₁₃ ^ 2 * a₂₂) *
        (v (Sum.inr j)) ^ 2 := mul_nonneg (mul_nonneg h1.le h3.le) (sq_nonneg _)
    linarith
  have hex : ∃ j ∈ (Finset.univ : Finset (Fin 2)),
      0 < (a₁₁ * (a₁₁ * a₂₂ - a₁₂ ^ 2)) *
        (a₁₁ * (v (Sum.inl (Sum.inl j))) ^ 2 +
         2 * a₁₂ * v (Sum.inl (Sum.inl j)) * v (Sum.inl (Sum.inr j)) +
         a₂₂ * (v (Sum.inl (Sum.inr j))) ^ 2 +
         2 * a₁₃ * v (Sum.inl (Sum.inl j)) * v (Sum.inr j) +
         a₃₃ * (v (Sum.inr j)) ^ 2) := by
    have hv_ne : ∃ j : Fin 2,
        v (Sum.inl (Sum.inl j)) ≠ 0 ∨ v (Sum.inl (Sum.inr j)) ≠ 0 ∨ v (Sum.inr j) ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hv
      ext idx
      rcases idx with (j | j) | j
      · exact (h0 j).1
      · exact (h0 j).2.1
      · exact (h0 j).2.2
    obtain ⟨j, hj⟩ := hv_ne
    refine ⟨j, Finset.mem_univ j, ?_⟩
    rw [hsq_id]
    set x := v (Sum.inl (Sum.inl j))
    set y := v (Sum.inl (Sum.inr j))
    set z := v (Sum.inr j)
    have t1 : 0 ≤ (a₁₁ * a₂₂ - a₁₂ ^ 2) * (a₁₁ * x + a₁₂ * y + a₁₃ * z) ^ 2 :=
      mul_nonneg h2.le (sq_nonneg _)
    have t2 : 0 ≤ (a₁₂ * a₁₃ * z - (a₁₁ * a₂₂ - a₁₂ ^ 2) * y) ^ 2 := sq_nonneg _
    have t3 : 0 ≤ a₁₁ * (a₃₃ * (a₁₁ * a₂₂ - a₁₂ ^ 2) - a₁₃ ^ 2 * a₂₂) * z ^ 2 :=
      mul_nonneg (mul_nonneg h1.le h3.le) (sq_nonneg _)
    rcases hj with hx0 | hy0 | hz0
    · by_cases hz : z = 0
      · by_cases hy : y = 0
        · have tp : 0 < (a₁₁ * a₂₂ - a₁₂ ^ 2) * (a₁₁ * x + a₁₂ * y + a₁₃ * z) ^ 2 := by
            rw [hy, hz]
            refine mul_pos h2 (sq_pos_of_ne_zero ?_)
            simp [mul_ne_zero h1.ne' hx0]
          linarith
        · have tp : 0 < (a₁₂ * a₁₃ * z - (a₁₁ * a₂₂ - a₁₂ ^ 2) * y) ^ 2 := by
            rw [hz]; refine sq_pos_of_ne_zero ?_
            simp [mul_ne_zero h2.ne' hy]
          linarith
      · have tp : 0 < a₁₁ * (a₃₃ * (a₁₁ * a₂₂ - a₁₂ ^ 2) - a₁₃ ^ 2 * a₂₂) * z ^ 2 :=
          mul_pos (mul_pos h1 h3) (sq_pos_of_ne_zero hz)
        linarith
    · by_cases hz : z = 0
      · have tp : 0 < (a₁₂ * a₁₃ * z - (a₁₁ * a₂₂ - a₁₂ ^ 2) * y) ^ 2 := by
          rw [hz]; refine sq_pos_of_ne_zero ?_
          simp [mul_ne_zero h2.ne' hy0]
        linarith
      · have tp : 0 < a₁₁ * (a₃₃ * (a₁₁ * a₂₂ - a₁₂ ^ 2) - a₁₃ ^ 2 * a₂₂) * z ^ 2 :=
          mul_pos (mul_pos h1 h3) (sq_pos_of_ne_zero hz)
        linarith
    · have tp : 0 < a₁₁ * (a₃₃ * (a₁₁ * a₂₂ - a₁₂ ^ 2) - a₁₃ ^ 2 * a₂₂) * z ^ 2 :=
        mul_pos (mul_pos h1 h3) (sq_pos_of_ne_zero hz0)
      linarith
  exact Finset.sum_pos' hnonneg hex

/-- Explicit full-matrix co-design decision matrix `W = (11/20) I₂` for Section IV (`η = 1`). -/
def benchmarkW : Matrix (Fin 2) (Fin 2) ℝ :=
  (11 / 20 : ℝ) • 1

/-- Explicit full-matrix co-design decision matrix `Z = -(23/10) H₀⁻¹` for Section IV,
yielding off-diagonal coupling `K = Z W⁻¹ = [[-46/605, 69/605], [69/605, -46/121]]`. -/
def benchmarkZ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-23 / 550, 69 / 1100], ![69 / 1100, -23 / 110]]

/-- Explicit Schur-bound matrix `Q = (183/100) I₂` (`W⁻¹ = (20/11) I₂ ≺ Q`). -/
def benchmarkQ : Matrix (Fin 2) (Fin 2) ℝ :=
  (183 / 100 : ℝ) • 1

/-- Explicit triggering decision matrix `Q̃_e = (23/10) I₂`. -/
def benchmarkQtildeE : Matrix (Fin 2) (Fin 2) ℝ :=
  (23 / 10 : ℝ) • 1

/-- Explicit triggering decision matrix `Q̃_G = (17/20) I₂`. -/
def benchmarkQtildeG : Matrix (Fin 2) (Fin 2) ℝ :=
  (17 / 20 : ℝ) • 1

/-- **Constructive 2D Co-Design SDP Certificate (`Section IV`, `line 743`–`751`)**:
for the 2D benchmark polytope `benchmarkHVerts` (`σ̄ = 0.6`) and decay rate `η = 1`,
`(benchmarkW, benchmarkZ, benchmarkQ, benchmarkQtildeE, benchmarkQtildeG)` satisfies every
constraint of `CoDesignSDPFeasible`, has trace objective `249 / 25 ≤ 10`, and synthesizes a
controller gain `K = benchmarkZ * benchmarkW⁻¹` with non-zero off-diagonal coupling `K 0 1 ≠ 0`. -/
theorem benchmark_coDesign_sdp_certificate :
    CoDesignSDPFeasible benchmarkHVerts benchmarkW benchmarkZ benchmarkQ
      benchmarkQtildeE benchmarkQtildeG 1 ∧
      coDesignTraceObjective benchmarkQtildeE benchmarkQtildeG benchmarkQ = 249 / 25 ∧
      coDesignTraceObjective benchmarkQtildeE benchmarkQtildeG benchmarkQ ≤ 10 ∧
      (benchmarkZ * benchmarkW⁻¹) 0 1 ≠ 0 := by
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
    rw [Matrix.one_mulVec, star_trivial, dotProduct, Fin.sum_univ_two]
    have hx2 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hx
      ext i; fin_cases i <;> simp [h0]
    rcases hx2 with h0 | h1
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h1)
  have hW : benchmarkW.PosDef :=
    posDef_smul hone (by norm_num : (0 : ℝ) < 11 / 20)
  have hQ : benchmarkQ.PosDef :=
    posDef_smul hone (by norm_num : (0 : ℝ) < 183 / 100)
  have hQe : benchmarkQtildeE.PosDef :=
    posDef_smul hone (by norm_num : (0 : ℝ) < 23 / 10)
  have hQG : benchmarkQtildeG.PosDef :=
    posDef_smul hone (by norm_num : (0 : ℝ) < 17 / 20)
  have hWinv : benchmarkW⁻¹ = (20 / 11 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    let _ : Invertible benchmarkW := hW.isUnit.invertible
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [benchmarkW]
  have hSchur : (-schurInverseBoundBlock benchmarkQ benchmarkW).PosDef := by
    rw [schur_complement_neg_block_iff hW, hWinv]
    have hdiff : benchmarkQ - (20 / 11 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (13 / 1100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [benchmarkQ] <;> norm_num
    rw [hdiff]
    exact posDef_smul hone (by norm_num : (0 : ℝ) < 13 / 1100)
  have hH0Z : benchmarkH0 * benchmarkZ = (-23 / 10 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [benchmarkH0, benchmarkZ, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hZTH0 : benchmarkZᵀ * benchmarkH0 = (-23 / 10 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [benchmarkH0, benchmarkZ, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hLMI : CoDesignLMIFeasible benchmarkHVerts benchmarkW benchmarkZ
      benchmarkQtildeE benchmarkQtildeG 1 := by
    intro idx
    fin_cases idx
    · change (-coDesignLMIBlock (benchmarkHVerts 0) benchmarkW benchmarkZ
        benchmarkQtildeE benchmarkQtildeG 1).PosDef
      have heq : -coDesignLMIBlock (benchmarkHVerts 0) benchmarkW benchmarkZ
          benchmarkQtildeE benchmarkQtildeG 1 =
          Matrix.fromBlocks
            (Matrix.fromBlocks ((37 / 50 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
              ((23 / 25 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
              ((23 / 25 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
              ((23 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
            (Matrix.of fun r c ↦
              Sum.elim (fun r₁ ↦ ((-11 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) r₁ c)
                (fun _ ↦ 0) r)
            (Matrix.of fun r c ↦
              Sum.elim (fun c₁ ↦ ((-11 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) r c₁)
                (fun _ ↦ 0) c)
            ((17 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
        simp only [coDesignLMIBlock_def, benchmarkHVerts, benchmarkSigmaBar,
          Matrix.cons_val_zero, Matrix.smul_mul, Matrix.mul_smul, hH0Z, hZTH0,
          benchmarkW, benchmarkQtildeE, benchmarkQtildeG]
        ext r c
        rcases r with (r₁ | r₂) | r₃ <;> rcases c with (c₁ | c₂) | c₃
        · by_cases h : r₁ = c₁
          · simp [Matrix.one_apply, h]; norm_num
          · simp [Matrix.one_apply, h]
        · by_cases h : r₁ = c₂
          · simp [Matrix.one_apply, h]; norm_num
          · simp [Matrix.one_apply, h]
        · by_cases h : r₁ = c₃
          · simp [Matrix.one_apply, h]; norm_num
          · simp [Matrix.one_apply, h]
        · by_cases h : r₂ = c₁
          · simp [Matrix.one_apply, h]; norm_num
          · simp [Matrix.one_apply, h]
        · by_cases h : r₂ = c₂ <;> simp [Matrix.one_apply, h]
        · simp
        · by_cases h : r₃ = c₁
          · simp [Matrix.one_apply, h]; norm_num
          · simp [Matrix.one_apply, h]
        · simp
        · by_cases h : r₃ = c₃ <;> simp [Matrix.one_apply, h]
      rw [heq]
      exact scalarBlock3_posDef (by norm_num) (by norm_num) (by norm_num)
    · change (-coDesignLMIBlock (benchmarkHVerts 1) benchmarkW benchmarkZ
        benchmarkQtildeE benchmarkQtildeG 1).PosDef
      have heq : -coDesignLMIBlock (benchmarkHVerts 1) benchmarkW benchmarkZ
          benchmarkQtildeE benchmarkQtildeG 1 =
          Matrix.fromBlocks
            (Matrix.fromBlocks ((313 / 50 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
              ((92 / 25 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
              ((92 / 25 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
              ((23 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
            (Matrix.of fun r c ↦
              Sum.elim (fun r₁ ↦ ((-11 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) r₁ c)
                (fun _ ↦ 0) r)
            (Matrix.of fun r c ↦
              Sum.elim (fun c₁ ↦ ((-11 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) r c₁)
                (fun _ ↦ 0) c)
            ((17 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
        simp only [coDesignLMIBlock_def, benchmarkHVerts, benchmarkSigmaBar,
          Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.smul_mul, Matrix.mul_smul,
          hH0Z, hZTH0, benchmarkW, benchmarkQtildeE, benchmarkQtildeG]
        ext r c
        rcases r with (r₁ | r₂) | r₃ <;> rcases c with (c₁ | c₂) | c₃
        · by_cases h : r₁ = c₁
          · simp [Matrix.one_apply, h]; norm_num
          · simp [Matrix.one_apply, h]
        · by_cases h : r₁ = c₂
          · simp [Matrix.one_apply, h]; norm_num
          · simp [Matrix.one_apply, h]
        · by_cases h : r₁ = c₃
          · simp [Matrix.one_apply, h]; norm_num
          · simp [Matrix.one_apply, h]
        · by_cases h : r₂ = c₁
          · simp [Matrix.one_apply, h]; norm_num
          · simp [Matrix.one_apply, h]
        · by_cases h : r₂ = c₂ <;> simp [Matrix.one_apply, h]
        · simp
        · by_cases h : r₃ = c₁
          · simp [Matrix.one_apply, h]; norm_num
          · simp [Matrix.one_apply, h]
        · simp
        · by_cases h : r₃ = c₃ <;> simp [Matrix.one_apply, h]
      rw [heq]
      exact scalarBlock3_posDef (by norm_num) (by norm_num) (by norm_num)
  have htr : coDesignTraceObjective benchmarkQtildeE benchmarkQtildeG benchmarkQ = 249 / 25 := by
    simp [coDesignTraceObjective, benchmarkQtildeE, benchmarkQtildeG, benchmarkQ]
    norm_num
  have hK01 : (benchmarkZ * benchmarkW⁻¹) 0 1 ≠ 0 := by
    rw [hWinv]
    simp [benchmarkZ, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨⟨hW, hQ, hQe, hQG, hSchur, hLMI⟩, htr, by linarith, hK01⟩

end Benchmark2D

end

end Papers.arxiv_2608_10246

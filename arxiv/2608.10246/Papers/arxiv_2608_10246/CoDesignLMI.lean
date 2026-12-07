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
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2608_10246.ProblemFormulation

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Co-Design Linear Matrix Inequality and Average Closed-Loop Stability

Formalizes Section III-A (`\label{lema1}`, `\label{rem:diag}`) of Luo, Coutinho, Rodrigues,
Oliveira, and Krstic, *"Towards Co-Designed Event-Triggered Extremum Seeking"*
(`arXiv:2608.10246`):

1. **Co-design LMI block & feasibility** (`\label{lema2:condition}`):
   `coDesignLMIBlock`, `CoDesignLMIFeasible`, and polytopic convex combination invariance
   `neg_coDesignLMIBlock_posDef_of_inHessianPolytope`.
2. **Congruence transformation & Schur complement** (`\label{lema2:eq2}`):
   `coDesignCongruence`, `coDesignSchurBlock`, `neg_coDesignSchurBlock_posDef`, and the
   Lyapunov quadratic dissipation inequality `lyapunov_dissipation_bound`.
3. **Lemma 1 (`coDesign_average_exp_stability`, `\label{lema1}`)**:
   exponential stability `‖Ĝ_av(t)‖ ≤ κ e^{-η t} ‖Ĝ_av(0)‖` with
   `κ = √(λ_max(P) / λ_min(P))` for the average event-triggered closed-loop system under
   polytopic Hessian uncertainty.
4. **Remark 1 (`diag_coDesign_gain_diagonal`, `\label{rem:diag}`)**:
   diagonal structure of `K = Z W⁻¹` when `W` and `Z` are diagonal.

## Main declarations

- `coDesignLMIBlock`, `CoDesignLMIFeasible`, `coDesignSchurBlock`
- `neg_coDesignLMIBlock_posDef_of_inHessianPolytope`, `neg_coDesignSchurBlock_posDef`
- `lyapunov_dissipation_bound`, `triggerFunction_self_neg_of_coDesignSchur`,
  `coDesign_Qe_sub_QG_posDef`, `coDesign_average_exp_stability`, `diag_coDesign_gain_diagonal`

## Source correspondence

Corresponds to `L_CSS2026.tex`, Section III-A, Lemma 1
(`\label{lema1}`), equations `\label{lema2:condition}`–`\label{eq:v_gav}`, and Remark 1
(`\label{rem:diag}`).

## Formalization notes

See `README.md#formalization-notes`: the Schur condition (`Eq. (39)`) forces
`Q_G ≺ Q_e` (`coDesign_Qe_sub_QG_posDef`), causing immediate Zeno collapse at `t = 0` on
the actual event-triggered system (`StabilityAndZeno`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2608_10246

noncomputable section

/-! ### 1. Co-Design Block LMI and Polytopic Convex Combination -/

section CoDesignLMIBlock

variable {n N : ℕ}

/-- The `3n × 3n` co-design LMI matrix (`\label{lema2:condition}`):
`[[Zᵀ H + H Z + 2η W, H Z, W], [Zᵀ H, -Q̃_e, 0], [W, 0, -Q̃_G]]`. -/
def coDesignLMIBlock (H W Z QtildeE QtildeG : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ Fin n) ((Fin n ⊕ Fin n) ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (Zᵀ * H + H * Z + (2 * η) • W) (H * Z) (Zᵀ * H) (-QtildeE))
    (Matrix.of fun r c ↦ Sum.elim (fun r₁ ↦ W r₁ c) (fun _ ↦ 0) r)
    (Matrix.of fun r c ↦ Sum.elim (fun c₁ ↦ W r c₁) (fun _ ↦ 0) c)
    (-QtildeG)

/-- Definitional equation for `coDesignLMIBlock`. -/
theorem coDesignLMIBlock_def (H W Z QtildeE QtildeG : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    coDesignLMIBlock H W Z QtildeE QtildeG η =
      Matrix.fromBlocks
        (Matrix.fromBlocks (Zᵀ * H + H * Z + (2 * η) • W) (H * Z) (Zᵀ * H) (-QtildeE))
        (Matrix.of fun r c ↦ Sum.elim (fun r₁ ↦ W r₁ c) (fun _ ↦ 0) r)
        (Matrix.of fun r c ↦ Sum.elim (fun c₁ ↦ W r c₁) (fun _ ↦ 0) c)
        (-QtildeG) :=
  rfl

/-- Feasibility of the co-design LMI (`\label{lema2:condition}`) across all vertices
`H_1, ..., H_N` of the Hessian polytope. -/
def CoDesignLMIFeasible (HVerts : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (W Z QtildeE QtildeG : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) : Prop :=
  ∀ i : Fin N, (-coDesignLMIBlock (HVerts i) W Z QtildeE QtildeG η).PosDef

private lemma sum_smul_coDesignLMIBlock_finset (s : Finset (Fin N))
    (HVerts : Fin N → Matrix (Fin n) (Fin n) ℝ) (α : Fin N → ℝ)
    (W Z QtildeE QtildeG : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    ∑ i ∈ s, α i • coDesignLMIBlock (HVerts i) W Z QtildeE QtildeG η =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (Zᵀ * (∑ i ∈ s, α i • HVerts i) + (∑ i ∈ s, α i • HVerts i) * Z +
            (2 * η) • ((∑ i ∈ s, α i) • W))
          ((∑ i ∈ s, α i • HVerts i) * Z)
          (Zᵀ * (∑ i ∈ s, α i • HVerts i))
          (-((∑ i ∈ s, α i) • QtildeE)))
        (Matrix.of fun r c ↦ Sum.elim (fun r₁ ↦ ((∑ i ∈ s, α i) • W) r₁ c) (fun _ ↦ 0) r)
        (Matrix.of fun r c ↦ Sum.elim (fun c₁ ↦ ((∑ i ∈ s, α i) • W) r c₁) (fun _ ↦ 0) c)
        (-((∑ i ∈ s, α i) • QtildeG)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      ext r c
      rcases r with (r₁ | r₂) | r₃ <;> rcases c with (c₁ | c₂) | c₃ <;> simp
  | @insert x s' hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx, ih]
      ext r c
      rcases r with (r₁ | r₂) | r₃ <;> rcases c with (c₁ | c₂) | c₃ <;>
        simp [coDesignLMIBlock_def, Matrix.mul_add, Matrix.add_mul] <;> ring

/-- Convex combination of `coDesignLMIBlock` across weights summing to `1` equals
`coDesignLMIBlock` evaluated at `polytopicHessian HVerts α`. -/
theorem sum_smul_coDesignLMIBlock {HVerts : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {α : Fin N → ℝ} (hα : ∑ i : Fin N, α i = 1)
    (W Z QtildeE QtildeG : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    ∑ i : Fin N, α i • coDesignLMIBlock (HVerts i) W Z QtildeE QtildeG η =
      coDesignLMIBlock (polytopicHessian HVerts α) W Z QtildeE QtildeG η := by
  rw [sum_smul_coDesignLMIBlock_finset Finset.univ HVerts α W Z QtildeE QtildeG η, hα, one_smul,
    one_smul, one_smul]
  rfl

/-- If the co-design LMI holds at every vertex of the polytope, then `-coDesignLMIBlock`
is positive definite at every convex combination `H* ∈ InHessianPolytope HVerts`. -/
theorem neg_coDesignLMIBlock_posDef_of_inHessianPolytope
    {HVerts : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {W Z QtildeE QtildeG : Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    (hLMI : CoDesignLMIFeasible HVerts W Z QtildeE QtildeG η)
    {HStar : Matrix (Fin n) (Fin n) ℝ} (hHStar : InHessianPolytope HVerts HStar) :
    (-coDesignLMIBlock HStar W Z QtildeE QtildeG η).PosDef := by
  obtain ⟨α, rfl⟩ := hHStar
  have hα_sum : ∑ i : Fin N, α.weights i = 1 := by
    rw [← α.total, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  rw [← sum_smul_coDesignLMIBlock hα_sum, ← Finset.sum_neg_distrib]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hHi : (coDesignLMIBlock (HVerts i) W Z QtildeE QtildeG η).IsSymm :=
      neg_injective (by
        simpa [Matrix.conjTranspose_neg, Matrix.conjTranspose_eq_transpose_of_trivial] using
          ((hLMI i).isHermitian).eq)
    rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, hHi.eq]
  · simp only [Matrix.sum_mulVec, dotProduct_sum]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ star x ⬝ᵥ (-(α.weights i • coDesignLMIBlock (HVerts i) W Z QtildeE QtildeG η)) *ᵥ x :=
      fun i _ ↦ by
        rw [← smul_neg, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg (α.nonneg i) ((hLMI i).posSemidef.dotProduct_mulVec_nonneg x)
    have hpos_i : ∃ i ∈ (Finset.univ : Finset (Fin N)),
        0 < star x ⬝ᵥ
          (-(α.weights i • coDesignLMIBlock (HVerts i) W Z QtildeE QtildeG η)) *ᵥ x := by
      have hne0 : ∃ i : Fin N, α.weights i ≠ 0 := by
        by_contra h0
        push Not at h0
        have hsum0 : ∑ i : Fin N, α.weights i = 0 := Finset.sum_eq_zero fun i _ ↦ h0 i
        linarith
      obtain ⟨i, hi⟩ := hne0
      refine ⟨i, Finset.mem_univ i, ?_⟩
      rw [← smul_neg, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (lt_of_le_of_ne (α.nonneg i) hi.symm)
        ((hLMI i).dotProduct_mulVec_pos hx)
    exact Finset.sum_pos' hnonneg hpos_i

end CoDesignLMIBlock

/-! ### 2. Congruence Transformation, Schur Complement & Lyapunov Inequality -/

section CongruenceAndSchur

variable {n : ℕ}

/-- Block congruence matrix `diag(P, P, I)` used in the proof of Lemma 1 (`line 436`). -/
def coDesignCongruence (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ Fin n) ((Fin n ⊕ Fin n) ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks P 0 0 P) 0 0 1

/-- The `2n × 2n` Schur-complement matrix (`\label{lema2:eq2}`):
`[[Kᵀ H* P + P H* K + 2η P + Q_G, P H* K], [Kᵀ H* P, -Q_e]]`. -/
def coDesignSchurBlock (H K P QG Qe : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (Kᵀ * H * P + P * H * K + (2 * η) • P + QG)
    (P * H * K)
    (Kᵀ * H * P)
    (-Qe)

/-- `coDesignCongruence P` is symmetric whenever `P` is symmetric. -/
theorem coDesignCongruence_isSymm {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) :
    (coDesignCongruence P).IsSymm := by
  ext r c
  rcases r with (r₁ | r₂) | r₃ <;> rcases c with (c₁ | c₂) | c₃ <;>
    simp [coDesignCongruence, hP.apply, Matrix.one_apply, eq_comm]

/-- `coDesignCongruence P` is invertible whenever `P.PosDef`. -/
theorem coDesignCongruence_isUnit {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    IsUnit (coDesignCongruence P) := by
  rw [coDesignCongruence, Matrix.isUnit_fromBlocks_zero₂₁, Matrix.isUnit_fromBlocks_zero₁₂]
  exact ⟨⟨hP.isUnit, hP.isUnit⟩, isUnit_one⟩

/-- Algebraic block identity for `coDesignCongruence P * coDesignLMIBlock H W Z QtildeE QtildeG η *
coDesignCongruence P` with `P = W⁻¹`, `K = Z * W⁻¹`, `QG = QtildeG⁻¹`, `Qe = W⁻¹ * QtildeE * W⁻¹`
(`line 436`). -/
theorem coDesignCongruence_mul_coDesignLMIBlock_mul
    {H W Z QtildeE QtildeG : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) (hQG : QtildeG.PosDef) (η : ℝ) :
    let P := W⁻¹
    let K := Z * W⁻¹
    let QG := QtildeG⁻¹
    let Qe := W⁻¹ * QtildeE * W⁻¹
    coDesignCongruence P * coDesignLMIBlock H W Z QtildeE QtildeG η * coDesignCongruence P =
      Matrix.fromBlocks
        (Matrix.fromBlocks (Kᵀ * H * P + P * H * K + (2 * η) • P) (P * H * K)
          (Kᵀ * H * P) (-Qe))
        (Matrix.of fun r c ↦ Sum.elim (fun r₁ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) r₁ c) (fun _ ↦ 0) r)
        (Matrix.of fun r c ↦ Sum.elim (fun c₁ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) r c₁) (fun _ ↦ 0) c)
        (-QG⁻¹) := by
  intro P K QG Qe
  let _ : Invertible W := hW.isUnit.invertible
  let _ : Invertible QtildeG := hQG.isUnit.invertible
  have hPW : P * W = 1 := Matrix.inv_mul_of_invertible W
  have hWP : W * P = 1 := Matrix.mul_inv_of_invertible W
  have hPsymm : Pᵀ = P := Matrix.isHermitian_iff_isSymm.mp hW.inv.isHermitian
  have hKT : Kᵀ = P * Zᵀ := by dsimp [K]; rw [Matrix.transpose_mul, hPsymm]
  have hQinv : QG⁻¹ = QtildeG := Matrix.inv_inv_of_invertible QtildeG
  have h11 : P * (Zᵀ * H + H * Z + (2 * η) • W) * P =
      Kᵀ * H * P + P * H * K + (2 * η) • P := by
    calc P * (Zᵀ * H + H * Z + (2 * η) • W) * P
        = (P * Zᵀ) * H * P + P * H * (Z * P) + (2 * η) • (P * W * P) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_assoc]
      _ = Kᵀ * H * P + P * H * K + (2 * η) • P := by
            rw [← hKT, hPW, Matrix.one_mul]
  have h12 : P * (H * Z) * P = P * H * K := by
    dsimp [K, P]; simp only [Matrix.mul_assoc]
  have h21 : P * (Zᵀ * H) * P = Kᵀ * H * P := by
    rw [hKT]; simp only [Matrix.mul_assoc]
  have h22 : P * (-QtildeE) * P = -Qe := by
    dsimp [Qe, P]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  simp only [coDesignCongruence, coDesignLMIBlock, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one,
    h11, h12, h21, h22, hQinv]
  congr 1
  · ext r c
    rcases r with r₁ | r₂
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      simpa [Matrix.mul_apply] using congr_fun (congr_fun hPW r₁) c
    · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · ext r c
    rcases c with c₁ | c₂
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      simpa [Matrix.mul_apply] using congr_fun (congr_fun hWP r) c₁
    · simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- Schur complement step (`\label{lema2:eq2}`): under
`(-coDesignLMIBlock H W Z QtildeE QtildeG η).PosDef`
with positive definite `W, QtildeG`, the negated `2n × 2n` Schur-complement
matrix `(-coDesignSchurBlock H K P QG Qe η)` is positive definite. -/
theorem neg_coDesignSchurBlock_posDef
    {H W Z QtildeE QtildeG : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) (hQG : QtildeG.PosDef) {η : ℝ}
    (hNegLMI : (-coDesignLMIBlock H W Z QtildeE QtildeG η).PosDef) :
    let P := W⁻¹
    let K := Z * W⁻¹
    let QG := QtildeG⁻¹
    let Qe := W⁻¹ * QtildeE * W⁻¹
    (-coDesignSchurBlock H K P QG Qe η).PosDef := by
  intro P K QG Qe
  have hP : P.PosDef := hW.inv
  have hCongUnit := coDesignCongruence_isUnit hP
  have hCongSymm : (coDesignCongruence P).IsSymm :=
    coDesignCongruence_isSymm (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian)
  have hCongPos : (-(coDesignCongruence P * coDesignLMIBlock H W Z QtildeE QtildeG η *
      coDesignCongruence P)).PosDef := by
    have hconj : star (coDesignCongruence P) * (-coDesignLMIBlock H W Z QtildeE QtildeG η) *
        coDesignCongruence P =
        -(coDesignCongruence P * coDesignLMIBlock H W Z QtildeE QtildeG η *
          coDesignCongruence P) := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        hCongSymm.eq]
      simp
    rw [← hconj]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hCongUnit).mpr hNegLMI
  rw [coDesignCongruence_mul_coDesignLMIBlock_mul hW hQG η] at hCongPos
  have hQGSymm : QG.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQG.inv.isHermitian
  have hHermSchur : (-coDesignSchurBlock H K P QG Qe η).IsHermitian := by
    have hH' := hCongPos.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hH'
    have hSymm3 := neg_injective hH'
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    congr 1
    ext r c
    have hrc := congr_fun (congr_fun hSymm3 (Sum.inl c)) (Sum.inl r)
    dsimp [P, K]
    rcases r with r₁ | r₂ <;> rcases c with c₁ | c₂
    · simp only [coDesignSchurBlock, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.add_apply] at hrc ⊢
      linarith [hQGSymm.apply r₁ c₁]
    · simpa [coDesignSchurBlock] using hrc.symm
    · simpa [coDesignSchurBlock] using hrc.symm
    · simpa [coDesignSchurBlock] using hrc.symm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHermSchur fun v hv ↦ ?_
  let u : Fin n → ℝ := fun i ↦ v (Sum.inl i)
  let w : Fin n → ℝ := fun i ↦ v (Sum.inr i)
  have hv_eq : v = Sum.elim u w := funext fun x ↦ by rcases x with i | i <;> rfl
  rw [hv_eq] at hv ⊢
  have hne : Sum.elim (Sum.elim u w) (QG *ᵥ u) ≠ 0 := by
    intro h0
    apply hv
    ext i
    rcases i with i | i
    · exact congr_fun h0 (Sum.inl (Sum.inl i))
    · exact congr_fun h0 (Sum.inl (Sum.inr i))
  have hpos := hCongPos.dotProduct_mulVec_pos hne
  let _ : Invertible QtildeG := hQG.isUnit.invertible
  have hQinv : QG⁻¹ = QtildeG := Matrix.inv_inv_of_invertible QtildeG
  have hQcancel : QtildeG *ᵥ (QG *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible QtildeG, Matrix.one_mulVec]
  have hquad_eq :
      star (Sum.elim (Sum.elim u w) (QG *ᵥ u)) ⬝ᵥ
        (-(Matrix.fromBlocks
            (Matrix.fromBlocks (Kᵀ * H * P + P * H * K + (2 * η) • P) (P * H * K)
              (Kᵀ * H * P) (-Qe))
            (Matrix.of fun r c ↦
              Sum.elim (fun r₁ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) r₁ c) (fun _ ↦ 0) r)
            (Matrix.of fun r c ↦
              Sum.elim (fun c₁ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) r c₁) (fun _ ↦ 0) c)
            (-QG⁻¹))) *ᵥ
        (Sum.elim (Sum.elim u w) (QG *ᵥ u)) =
      star (Sum.elim u w) ⬝ᵥ (-coDesignSchurBlock H K P QG Qe η) *ᵥ (Sum.elim u w) := by
    rw [hQinv]
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg]
    congr 1
    have h_elim_dot : ∀ (a₁ b₁ : Fin n ⊕ Fin n → ℝ) (a₂ b₂ : Fin n → ℝ),
        Sum.elim a₁ a₂ ⬝ᵥ Sum.elim b₁ b₂ = a₁ ⬝ᵥ b₁ + a₂ ⬝ᵥ b₂ := fun a₁ b₁ a₂ b₂ ↦ by
      simp [dotProduct, Fintype.sum_sum_type]
    have h_elim2_dot : ∀ (a₁ b₁ a₂ b₂ : Fin n → ℝ),
        Sum.elim a₁ a₂ ⬝ᵥ Sum.elim b₁ b₂ = a₁ ⬝ᵥ b₁ + a₂ ⬝ᵥ b₂ := fun a₁ b₁ a₂ b₂ ↦ by
      simp [dotProduct, Fintype.sum_sum_type]
    have hB12 : (Matrix.of fun (r : Fin n ⊕ Fin n) (c : Fin n) ↦
        Sum.elim (fun r₁ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) r₁ c) (fun _ ↦ 0) r) *ᵥ (QG *ᵥ u) =
        Sum.elim (QG *ᵥ u) 0 := by
      ext x; rcases x with i | i <;> simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    have hB21 : (Matrix.of fun r c ↦
        Sum.elim (fun c₁ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) r c₁) (fun _ ↦ 0) c) *ᵥ (Sum.elim u w) =
        u := by
      ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hB12, hB21,
      Matrix.neg_mulVec, hQcancel, h_elim_dot, dotProduct_add, dotProduct_add, h_elim2_dot,
      dotProduct_zero, add_zero, dotProduct_neg]
    simp only [coDesignSchurBlock, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      h_elim2_dot, dotProduct_add, Matrix.add_mulVec, dotProduct_add]
    ring
  rwa [hquad_eq] at hpos

private lemma coDesignSchurBlock_quad_form
    {H K P QG Qe : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (hP : P.IsSymm) (η : ℝ)
    (g e : EuclideanSpace ℝ (Fin n)) :
    star (Sum.elim g.ofLp e.ofLp) ⬝ᵥ (-coDesignSchurBlock H K P QG Qe η) *ᵥ
        (Sum.elim g.ofLp e.ofLp) =
      -(⟪g, (Kᵀ * H * P + P * H * K).toEuclideanLin g⟫_ℝ +
        2 * ⟪g, (P * H * K).toEuclideanLin e⟫_ℝ +
        (2 * η) * ⟪g, P.toEuclideanLin g⟫_ℝ + triggerFunction QG Qe g e) := by
  have hsymm_cross : e.ofLp ⬝ᵥ ((Kᵀ * H * P) *ᵥ g.ofLp) =
      g.ofLp ⬝ᵥ ((P * H * K) *ᵥ e.ofLp) := by
    have hT : (Kᵀ * H * P)ᵀ = P * H * K := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hP.eq, hH.eq, Matrix.mul_assoc]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← hT, Matrix.vecMul_transpose]
  have h_elim_dot : ∀ (a₁ b₁ a₂ b₂ : Fin n → ℝ),
      Sum.elim a₁ a₂ ⬝ᵥ Sum.elim b₁ b₂ = a₁ ⬝ᵥ b₁ + a₂ ⬝ᵥ b₂ := fun a₁ b₁ a₂ b₂ ↦ by
    simp [dotProduct, Fintype.sum_sum_type]
  have hinner_dot : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)),
      ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := fun M x y ↦ by
    simp [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply,
      dotProduct, mul_comm]
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, coDesignSchurBlock,
    Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, h_elim_dot,
    dotProduct_add, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    hsymm_cross, triggerFunction_def, hinner_dot]
  ring

/-- Quadratic Lyapunov dissipation bound (`\label{lema2:eq2}` → `\label{eq:v_gav}`):
when `(-coDesignSchurBlock H K P QG Qe η).PosDef` and `H.IsSymm`, `P.IsSymm`,
`⟪g, (Kᵀ H P + P H K) g⟫ + 2 ⟪g, P H K e⟫ ≤ -2η ⟪g, P g⟫ - Γ(g, e)` for all `g, e`. -/
theorem lyapunov_dissipation_bound
    {H K P QG Qe : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (hP : P.IsSymm) {η : ℝ}
    (hSchur : (-coDesignSchurBlock H K P QG Qe η).PosDef)
    (g e : EuclideanSpace ℝ (Fin n)) :
    ⟪g, (Kᵀ * H * P + P * H * K).toEuclideanLin g⟫_ℝ +
      2 * ⟪g, (P * H * K).toEuclideanLin e⟫_ℝ ≤
      -(2 * η) * ⟪g, P.toEuclideanLin g⟫_ℝ - triggerFunction QG Qe g e := by
  have hnonneg : 0 ≤ star (Sum.elim g.ofLp e.ofLp) ⬝ᵥ
      (-coDesignSchurBlock H K P QG Qe η) *ᵥ (Sum.elim g.ofLp e.ofLp) :=
    hSchur.posSemidef.dotProduct_mulVec_nonneg (Sum.elim g.ofLp e.ofLp)
  rw [coDesignSchurBlock_quad_form hH hP η g e] at hnonneg
  linarith

/-- **Schur triggering-matrix obstruction (`\label{lema2:eq2}`)**:
evaluating `-coDesignSchurBlock H K P QG Qe η` on `[g; -g]` cancels the `Kᵀ H P` and `P H K`
terms identically, forcing `triggerFunction QG Qe g (-g) < 0` and `0 < ⟪g, (Qe - QG) g⟫` for
every nonzero `g` whenever `H.IsSymm`, `P.PosDef`, and `0 ≤ η`. -/
theorem triggerFunction_self_neg_of_coDesignSchur
    {H K P QG Qe : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (hP : P.PosDef) {η : ℝ}
    (hη : 0 ≤ η) (hSchur : (-coDesignSchurBlock H K P QG Qe η).PosDef)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    triggerFunction QG Qe g (-g) < 0 ∧
      0 < ⟪g, (Qe - QG).toEuclideanLin g⟫_ℝ := by
  have hPsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hne : Sum.elim g.ofLp (-g).ofLp ≠ 0 := fun h0 ↦
    hg (by ext i; exact congr_fun h0 (Sum.inl i))
  have hpos := hSchur.dotProduct_mulVec_pos hne
  rw [coDesignSchurBlock_quad_form hH hPsymm η g (-g)] at hpos
  have hT : (Kᵀ * H * P)ᵀ = P * H * K := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hPsymm.eq, hH.eq, Matrix.mul_assoc]
  have hinner_dot : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)),
      ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := fun M x y ↦ by
    simp [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply,
      dotProduct, mul_comm]
  have hcross_eq : ⟪g, (Kᵀ * H * P).toEuclideanLin g⟫_ℝ =
      ⟪g, (P * H * K).toEuclideanLin g⟫_ℝ := by
    rw [hinner_dot, hinner_dot, ← hT, Matrix.mulVec_transpose,
      dotProduct_comm g.ofLp (g.ofLp ᵥ* (Kᵀ * H * P)), Matrix.dotProduct_mulVec]
  have hcancel : ⟪g, (Kᵀ * H * P + P * H * K).toEuclideanLin g⟫_ℝ +
      2 * ⟪g, (P * H * K).toEuclideanLin (-g)⟫_ℝ = 0 := by
    rw [map_add Matrix.toEuclideanLin, LinearMap.add_apply, inner_add_right, hcross_eq,
      map_neg, inner_neg_right]
    ring
  have hPnn : 0 ≤ (2 * η) * ⟪g, P.toEuclideanLin g⟫_ℝ := by
    refine mul_nonneg (by positivity) ?_
    have hdot := hP.posSemidef.dotProduct_mulVec_nonneg g.ofLp
    simpa [hinner_dot] using hdot
  have htrig : triggerFunction QG Qe g (-g) < 0 := by linarith
  have hdiff : ⟪g, (Qe - QG).toEuclideanLin g⟫_ℝ = -triggerFunction QG Qe g (-g) := by
    simp only [triggerFunction_def, map_sub Matrix.toEuclideanLin, LinearMap.sub_apply,
      map_neg, inner_sub_right, inner_neg_right, inner_neg_left, neg_neg]
    ring
  exact ⟨htrig, by linarith⟩

/-- **Universal triggering-matrix ordering `Q_G ≺ Q_e` under the co-design LMI**:
for any Hessian polytope with symmetric vertices, any feasible `(W, Z, Q̃_e, Q̃_G)` with
`W.PosDef`, `Q̃_G.PosDef`, `η ≥ 0`, and any `H* ∈ InHessianPolytope HVerts`, the synthesized
triggering matrices `Q_G = Q̃_G⁻¹` and `Q_e = W⁻¹ Q̃_e W⁻¹` always satisfy `(Q_e - Q_G).PosDef`
and `triggerFunction Q_G Q_e g (-g) < 0` for all `g ≠ 0`. -/
theorem coDesign_Qe_sub_QG_posDef {N : ℕ}
    {HVerts : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hVertSymm : ∀ i : Fin N, (HVerts i).IsSymm)
    {W Z QtildeE QtildeG : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) (hQG : QtildeG.PosDef) {η : ℝ} (hη : 0 ≤ η)
    (hLMI : CoDesignLMIFeasible HVerts W Z QtildeE QtildeG η)
    {HStar : Matrix (Fin n) (Fin n) ℝ} (hHStar : InHessianPolytope HVerts HStar) :
    let QG := QtildeG⁻¹
    let Qe := W⁻¹ * QtildeE * W⁻¹
    (Qe - QG).PosDef ∧ ∀ g : EuclideanSpace ℝ (Fin n), g ≠ 0 →
      triggerFunction QG Qe g (-g) < 0 := by
  intro QG Qe
  have hHSymm : HStar.IsSymm := by
    obtain ⟨α, rfl⟩ := hHStar
    ext r c
    simp [polytopicHessian_def, Matrix.sum_apply, (hVertSymm _).apply]
  have hNegLMI : (-coDesignLMIBlock HStar W Z QtildeE QtildeG η).PosDef :=
    neg_coDesignLMIBlock_posDef_of_inHessianPolytope hLMI hHStar
  have hSchur : (-coDesignSchurBlock HStar (Z * W⁻¹) W⁻¹ QG Qe η).PosDef :=
    neg_coDesignSchurBlock_posDef hW hQG hNegLMI
  have hQe_herm : Qe.IsHermitian := by
    have hH := hSchur.isHermitian
    rw [Matrix.IsHermitian] at hH ⊢
    ext i j
    have hrc := congr_fun (congr_fun hH (Sum.inr i)) (Sum.inr j)
    simpa [coDesignSchurBlock] using hrc
  have hQG_herm : QG.IsHermitian := hQG.inv.isHermitian
  have hdiff_posDef : (Qe - QG).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (hQe_herm.sub hQG_herm) fun x hx ↦ ?_
    have hg : WithLp.toLp 2 x ≠ 0 := fun h0 ↦ hx (by
      ext i; exact congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) h0)
    have hpos := (triggerFunction_self_neg_of_coDesignSchur hHSymm hW.inv hη hSchur hg).2
    simpa [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
      Matrix.toLpLin_apply, Matrix.sub_mulVec, dotProduct, mul_comm] using hpos
  exact ⟨hdiff_posDef, fun g hg ↦
    (triggerFunction_self_neg_of_coDesignSchur hHSymm hW.inv hη hSchur hg).1⟩

end CongruenceAndSchur

/-! ### 3. Lemma 1: Exponential Stability of the Average Closed-Loop System -/

section AverageExponentialStability

variable {n N : ℕ}

/-- Quadratic Lyapunov function `V(Ĝ) = Ĝᵀ P Ĝ` (`line 505`). -/
def quadraticLyapunov (P : Matrix (Fin n) (Fin n) ℝ) (GHat : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪GHat, P.toEuclideanLin GHat⟫_ℝ

/-- Derivative of `t ↦ quadraticLyapunov P (GHatAv t)` along the average closed-loop dynamics
`Ĝ'_av = H* K Ĝ_av + H* K e_av` for symmetric `H*` and `P`. -/
theorem hasDerivWithinAt_quadraticLyapunov {HStar K P : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.IsSymm) (hP : P.IsSymm) {GHatAv eAv : ℝ → EuclideanSpace ℝ (Fin n)} {s : ℝ}
    (hd : HasDerivWithinAt GHatAv
      ((HStar * K).toEuclideanLin (GHatAv s) + (HStar * K).toEuclideanLin (eAv s)) (Ici s) s) :
    HasDerivWithinAt (fun u ↦ quadraticLyapunov P (GHatAv u))
      (⟪GHatAv s, (Kᵀ * HStar * P + P * HStar * K).toEuclideanLin (GHatAv s)⟫_ℝ +
       2 * ⟪GHatAv s, (P * HStar * K).toEuclideanLin (eAv s)⟫_ℝ) (Ici s) s := by
  have hlin : HasDerivWithinAt (fun u ↦ P.toEuclideanLin (GHatAv u))
      (P.toEuclideanLin ((HStar * K).toEuclideanLin (GHatAv s) +
        (HStar * K).toEuclideanLin (eAv s))) (Ici s) s :=
    (P.toEuclideanLin.toContinuousLinearMap.hasFDerivAt).comp_hasDerivWithinAt s hd
  have hinner := HasDerivWithinAt.inner ℝ hd hlin
  refine hinner.congr_deriv ?_
  have hPsymm : LinearMap.IsSymmetric P.toEuclideanLin :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hP)
  have hadj : ⟪(HStar * K).toEuclideanLin (GHatAv s), P.toEuclideanLin (GHatAv s)⟫_ℝ =
      ⟪GHatAv s, (Kᵀ * HStar * P).toEuclideanLin (GHatAv s)⟫_ℝ := by
    rw [← hPsymm _ (GHatAv s), real_inner_comm]
    have hmul : P.toEuclideanLin ((HStar * K).toEuclideanLin (GHatAv s)) =
        (P * HStar * K).toEuclideanLin (GHatAv s) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
    rw [hmul, ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
      hP.eq, hH.eq, Matrix.mul_assoc, real_inner_comm]
  have hadj2 : ⟪(HStar * K).toEuclideanLin (eAv s), P.toEuclideanLin (GHatAv s)⟫_ℝ =
      ⟪GHatAv s, (P * HStar * K).toEuclideanLin (eAv s)⟫_ℝ := by
    rw [← hPsymm _ (GHatAv s), real_inner_comm]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
  have hmul_sum : P.toEuclideanLin ((HStar * K).toEuclideanLin (GHatAv s) +
      (HStar * K).toEuclideanLin (eAv s)) =
      (P * HStar * K).toEuclideanLin (GHatAv s) + (P * HStar * K).toEuclideanLin (eAv s) := by
    rw [map_add]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
  rw [hmul_sum, inner_add_right, inner_add_left, hadj, hadj2, map_add Matrix.toEuclideanLin,
    LinearMap.add_apply, inner_add_right]
  ring

/-- **Lemma 1 (`\label{lema1}`)**: Under the polytopic co-design LMI (`\label{lema2:condition}`),
the origin of the average closed-loop system is exponentially stable with decay rate `η`:
`‖Ĝ_av(s)‖ ≤ √(λ_max(P) / λ_min(P)) * exp(-η * s) * ‖Ĝ_av(0)‖`
for all `s ≥ 0`, with `P = W⁻¹`, `K = Z W⁻¹`, `Q_G = Q̃_G⁻¹`, and `Q_e = W⁻¹ Q̃_e W⁻¹`. -/
theorem coDesign_average_exp_stability [NeZero n]
    {HVerts : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hVertSymm : ∀ i : Fin N, (HVerts i).IsSymm)
    {W Z QtildeE QtildeG : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) (hQG : QtildeG.PosDef)
    {η : ℝ}
    (hLMI : CoDesignLMIFeasible HVerts W Z QtildeE QtildeG η)
    {HStar : Matrix (Fin n) (Fin n) ℝ} (hHStar : InHessianPolytope HVerts HStar)
    {t : ℕ → ℝ} {GHatAv θTildeAv eAv : ℝ → EuclideanSpace ℝ (Fin n)}
    (hTraj : IsAverageClosedLoopTrajectory HStar
      (Z * W⁻¹) (QtildeG⁻¹) (W⁻¹ * QtildeE * W⁻¹) t GHatAv θTildeAv eAv)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖GHatAv s‖ ≤
      Real.sqrt ((hW.inv).isHermitian.maxEigenvalue / (hW.inv).isHermitian.minEigenvalue) *
        Real.exp (-η * s) * ‖GHatAv 0‖ := by
  let P := W⁻¹
  let K := Z * W⁻¹
  let QG := QtildeG⁻¹
  let Qe := W⁻¹ * QtildeE * W⁻¹
  have hP : P.PosDef := hW.inv
  have hPsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hHSymm : HStar.IsSymm := by
    obtain ⟨α, rfl⟩ := hHStar
    ext r c
    simp [polytopicHessian_def, Matrix.sum_apply, (hVertSymm _).apply]
  have hNegLMI : (-coDesignLMIBlock HStar W Z QtildeE QtildeG η).PosDef :=
    neg_coDesignLMIBlock_posDef_of_inHessianPolytope hLMI hHStar
  have hSchur : (-coDesignSchurBlock HStar K P QG Qe η).PosDef :=
    neg_coDesignSchurBlock_posDef hW hQG hNegLMI
  let V : ℝ → ℝ := fun u ↦ quadraticLyapunov P (GHatAv u)
  let V' : ℝ → ℝ := fun u ↦
    ⟪GHatAv u, (Kᵀ * HStar * P + P * HStar * K).toEuclideanLin (GHatAv u)⟫_ℝ +
      2 * ⟪GHatAv u, (P * HStar * K).toEuclideanLin (eAv u)⟫_ℝ
  have hV_cont : ContinuousOn V (Ici 0) :=
    ContinuousOn.inner hTraj.2.1
      ((P.toEuclideanLin.toContinuousLinearMap.continuous).comp_continuousOn hTraj.2.1)
  have hV_deriv : ∀ k : ℕ, ∀ u ∈ Ico (t k) (t (k + 1)), HasDerivWithinAt V (V' u) (Ici u) u :=
    fun k u hu ↦ hasDerivWithinAt_quadraticLyapunov hHSymm hPsymm (hTraj.2.2.1 k u hu)
  have hV_le : ∀ k : ℕ, ∀ u ∈ Ico (t k) (t (k + 1)), V' u ≤ -(2 * η) * V u := by
    intro k u hu
    have hdiss := lyapunov_dissipation_bound hHSymm hPsymm hSchur (GHatAv u) (eAv u)
    have htrig : 0 ≤ triggerFunction QG Qe (GHatAv u) (eAv u) := hTraj.2.2.2.2.2 k u hu
    dsimp [V', V, quadraticLyapunov]
    linarith
  have hV_exp : V s ≤ V 0 * Real.exp (-(2 * η * (s - 0))) :=
    ODE.piecewise_le_mul_exp_of_hasDerivWithinAt hTraj.1.2.1.monotone hTraj.1.2.2 hTraj.1.1
      hV_cont hV_deriv hV_le hs
  simp only [sub_zero] at hV_exp
  have hlam_min_pos : 0 < hP.isHermitian.minEigenvalue :=
    (hP.isHermitian.posDef_iff_minEigenvalue_pos).mp hP
  have hray_low : hP.isHermitian.minEigenvalue * ‖GHatAv s‖ ^ 2 ≤ V s := by
    rw [hP.isHermitian.minEigenvalue_eq_eigenvalues₀_last]
    exact hP.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin (GHatAv s)
  have hray_up : V 0 ≤ hP.isHermitian.maxEigenvalue * ‖GHatAv 0‖ ^ 2 := by
    rw [hP.isHermitian.maxEigenvalue_def]
    exact hP.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq (GHatAv 0)
  have hlam_max_nonneg : 0 ≤ hP.isHermitian.maxEigenvalue := by
    rw [hP.isHermitian.maxEigenvalue_def]
    exact le_trans (le_of_lt hlam_min_pos)
      (hP.isHermitian.minEigenvalue_le_eigenvalues₀ ⟨0, Fintype.card_pos⟩)
  have hsq : ‖GHatAv s‖ ^ 2 ≤
      (Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
        Real.exp (-η * s) * ‖GHatAv 0‖) ^ 2 := by
    have hexp_sq : (Real.exp (-η * s)) ^ 2 = Real.exp (-(2 * η * s)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hlam_max_nonneg hlam_min_pos.le), hexp_sq]
    have h1 : hP.isHermitian.minEigenvalue * ‖GHatAv s‖ ^ 2 ≤
        (hP.isHermitian.maxEigenvalue * ‖GHatAv 0‖ ^ 2) * Real.exp (-(2 * η * s)) :=
      hray_low.trans (hV_exp.trans (mul_le_mul_of_nonneg_right hray_up (Real.exp_pos _).le))
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlam_min_pos]
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- **Remark 1 (`\label{rem:diag}`)**: When `W = diag(w_1, ..., w_n)` and
`Z = diag(z_1, ..., z_n)` are diagonal matrices, the synthesized controller gain
`K = Z W⁻¹ = diag(z_1 / w_1, ..., z_n / w_n)` is diagonal. -/
theorem diag_coDesign_gain_diagonal {w z : Fin n → ℝ} (hw : ∀ i, w i ≠ 0) :
    Matrix.diagonal z * (Matrix.diagonal w)⁻¹ = Matrix.diagonal (fun i ↦ z i * (w i)⁻¹) := by
  have hunit : IsUnit w := Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr (hw i)
  have hinv : ∀ i, Ring.inverse w i = (w i)⁻¹ := fun i ↦
    (inv_eq_of_mul_eq_one_right (congr_fun (Ring.mul_inverse_cancel w hunit) i)).symm
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.inv_diagonal, hinv]
  · simp [Matrix.inv_diagonal, hij]

end AverageExponentialStability

end

end Papers.arxiv_2608_10246

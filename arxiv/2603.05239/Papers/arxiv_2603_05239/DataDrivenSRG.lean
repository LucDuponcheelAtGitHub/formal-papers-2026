module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talitha Nauta, Richard Pates, "Computing
   Scaled Relative Graphs of Discrete-time LTI Systems from Data", arXiv:2603.05239 (v2),
   https://arxiv.org/abs/2603.05239, DOI: https://doi.org/10.1109/LCSYS.2026.3700680. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05239.BehavioralHankel
public import Papers.arxiv_2603_05239.StateSpaceSRG

import Papers.arxiv_2603_05239.AvailableStorageKYP
import PaperLib.Optimization.Conic.SProcedure
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Data-Driven Gain LMIs and Scaled Relative Graphs from Noise-Free Trajectories

Formalizes Section III (`sections/results.tex:172-252`, Theorem 2 at
`sections/results.tex:221-238`, Eqs. (29) and (32) at `sections/results.tex:223-235`, and
Remarks 2–3 at `sections/results.tex:245-252`) of Talitha Nauta and Richard Pates, *Computing
Scaled Relative Graphs of Discrete-time LTI Systems from Data*, `arXiv:2603.05239v2`.

## Main declarations

- `dataMaxGainLMI`, `dataMinGainLMI`, `quadForm_dataMaxGainLMI_eq`, `quadForm_dataMinGainLMI_eq`:
  extended-state data-driven gain LMI matrices and their quadratic forms.
- `isLagUpperBound_iff_systemLag_le`, `exists_stateReconstruct_of_isLagUpperBound`:
  lag equivalence and arbitrary-initial-state reconstruction `x (k + l) = M *ᵥ ξ_{k + l}`.
- `dataStateInputHankel`, `rank_dataStateInputHankel_eq`, `surjective_mulVec_dataStateInputHankel`,
  `exists_dataXi_mulVec_eq`: depth-`(l + 1)` Willems' Fundamental Lemma and trajectory matching.
- `exists_posSemidef_dataMaxGainLMI_iff`, `exists_posSemidef_dataMinGainLMI_iff`,
  `exists_symm_dataMaxGainLMI_iff`, `exists_symm_dataMinGainLMI_iff`: exact equivalences between
  data-driven and state-space gain LMIs (`Koch22`, Theorems 1 & 5, Remarks 1 & 8).
- `iSup_maxGain_truncL2Op_eq_dataLMI`, `iInf_minGain_truncL2Op_eq_dataLMI`,
  `maxGain_l2Op_eq_dataLMI`, `minGain_l2Op_eq_dataLMI`: Theorem 2 (`sections/results.tex:221-238`).
- `setLimit_linearSRG_truncL2Op_eq_dataLMI`, `closure_linearSRG_l2Op_eq_dataLMI`: Remark 2
  output-shifted data-driven SRG formulas (`sections/results.tex:245-247`).
- `iSup_maxGain_truncL2Op_eq_dataLMI_stateDim`, `iInf_minGain_truncL2Op_eq_dataLMI_stateDim`,
  `maxGain_l2Op_eq_dataLMI_stateDim`, `minGain_l2Op_eq_dataLMI_stateDim`,
  `setLimit_linearSRG_truncL2Op_eq_dataLMI_stateDim`,
  `closure_linearSRG_l2Op_eq_dataLMI_stateDim`: Remark 3 state-dimension lag upper bound `l = n`
  (`sections/results.tex:249-252`).
- `exists_dataDrivenSRG_witness`: minimal two-state joint non-vacuity and sharpness witness.

## Source correspondence

Corresponds to Section III (`sections/results.tex:172-252`, Theorem 2 at
`sections/results.tex:221-238`, and Remarks 2–3 at `sections/results.tex:245-252`) of Talitha
Nauta and Richard Pates, *Computing Scaled Relative Graphs of Discrete-time LTI Systems from Data*,
`arXiv:2603.05239v2`.

## Formalization Notes

The Remark 3 specializations (`*_stateDim`, setting `l = n`) carry the explicit non-degeneracy
hypothesis `1 ≤ n`, matching Definition 4 (`sections/results.tex:193`), which defines lag
over `l ∈ {1, 2, 3, ...}`.
-/

public section

open Filter Matrix Metric Set Submodule Topology
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal Real

namespace Papers.arxiv_2603_05239

/-! ### Section 1: Data-Driven Gain LMI Matrices and Quadratic Forms -/

section DataGainLMIs

/-- Data-driven maximum-gain LMI matrix (Eq. (29), `sections/results.tex:223`):
`Ξ_+ᵀ P Ξ_+ - Ξᵀ P Ξ + Y_Ξᵀ Y_Ξ - γ² U_Ξᵀ U_Ξ`. -/
def dataMaxGainLMI {m : ℕ} (u y : ℕ → Fin m → ℝ) (l N : ℕ)
    (P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ)
    (γ : ℝ) : Matrix (Fin (N - l)) (Fin (N - l)) ℝ :=
  (dataXiPlus u y l N)ᵀ * P * dataXiPlus u y l N - (dataXi u y l N)ᵀ * P * dataXi u y l N +
    (dataYXi y l N)ᵀ * dataYXi y l N - (γ ^ 2) • ((dataUXi u l N)ᵀ * dataUXi u l N)

/-- Definitional unfolding of `dataMaxGainLMI`. -/
theorem dataMaxGainLMI_def {m : ℕ} (u y : ℕ → Fin m → ℝ) (l N : ℕ)
    (P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ)
    (γ : ℝ) :
    dataMaxGainLMI u y l N P γ =
      (dataXiPlus u y l N)ᵀ * P * dataXiPlus u y l N - (dataXi u y l N)ᵀ * P * dataXi u y l N +
        (dataYXi y l N)ᵀ * dataYXi y l N - (γ ^ 2) • ((dataUXi u l N)ᵀ * dataUXi u l N) := by rfl

/-- Data-driven minimum-gain LMI matrix (Eq. (32), `sections/results.tex:230`):
`Ξ_+ᵀ P Ξ_+ - Ξᵀ P Ξ - Y_Ξᵀ Y_Ξ + ζ² U_Ξᵀ U_Ξ`. -/
def dataMinGainLMI {m : ℕ} (u y : ℕ → Fin m → ℝ) (l N : ℕ)
    (P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ)
    (ζ : ℝ) : Matrix (Fin (N - l)) (Fin (N - l)) ℝ :=
  (dataXiPlus u y l N)ᵀ * P * dataXiPlus u y l N - (dataXi u y l N)ᵀ * P * dataXi u y l N -
    (dataYXi y l N)ᵀ * dataYXi y l N + (ζ ^ 2) • ((dataUXi u l N)ᵀ * dataUXi u l N)

/-- Definitional unfolding of `dataMinGainLMI`. -/
theorem dataMinGainLMI_def {m : ℕ} (u y : ℕ → Fin m → ℝ) (l N : ℕ)
    (P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ)
    (ζ : ℝ) :
    dataMinGainLMI u y l N P ζ =
      (dataXiPlus u y l N)ᵀ * P * dataXiPlus u y l N - (dataXi u y l N)ᵀ * P * dataXi u y l N -
        (dataYXi y l N)ᵀ * dataYXi y l N + (ζ ^ 2) • ((dataUXi u l N)ᵀ * dataUXi u l N) := by rfl

/-- Symmetry of `dataMaxGainLMI u y l N P γ` when `P` is symmetric. -/
theorem dataMaxGainLMI_isSymm {m l N : ℕ} {u y : ℕ → Fin m → ℝ}
    {P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ}
    (hP : P.IsSymm) (γ : ℝ) : (dataMaxGainLMI u y l N P γ).IsSymm := by
  rw [Matrix.IsSymm, dataMaxGainLMI_def]
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq, Matrix.mul_assoc]

/-- Symmetry of `dataMinGainLMI u y l N P ζ` when `P` is symmetric. -/
theorem dataMinGainLMI_isSymm {m l N : ℕ} {u y : ℕ → Fin m → ℝ}
    {P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ}
    (hP : P.IsSymm) (ζ : ℝ) : (dataMinGainLMI u y l N P ζ).IsSymm := by
  rw [Matrix.IsSymm, dataMinGainLMI_def]
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq, Matrix.mul_assoc]

private lemma dotProduct_transpose_mul_self_mulVec {R C : Type*} [Fintype R] [Fintype C]
    (K : Matrix R C ℝ) (α : C → ℝ) : α ⬝ᵥ ((Kᵀ * K) *ᵥ α) = (K *ᵥ α) ⬝ᵥ (K *ᵥ α) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma dotProduct_transpose_mul_mid_mulVec {R C : Type*} [Fintype R] [Fintype C]
    (K : Matrix R C ℝ) (P : Matrix R R ℝ) (α : C → ℝ) :
    α ⬝ᵥ ((Kᵀ * P * K) *ᵥ α) = (K *ᵥ α) ⬝ᵥ (P *ᵥ (K *ᵥ α)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    Matrix.mulVec_mulVec]

/-- Quadratic form expansion of `dataMaxGainLMI u y l N P γ` at `α : Fin (N - l) → ℝ`. -/
theorem quadForm_dataMaxGainLMI_eq {m : ℕ} (u y : ℕ → Fin m → ℝ) (l N : ℕ)
    (P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ)
    (γ : ℝ) (α : Fin (N - l) → ℝ) :
    α ⬝ᵥ (dataMaxGainLMI u y l N P γ *ᵥ α) =
      (dataXiPlus u y l N *ᵥ α) ⬝ᵥ (P *ᵥ (dataXiPlus u y l N *ᵥ α)) -
        (dataXi u y l N *ᵥ α) ⬝ᵥ (P *ᵥ (dataXi u y l N *ᵥ α)) +
        (dataYXi y l N *ᵥ α) ⬝ᵥ (dataYXi y l N *ᵥ α) -
        γ ^ 2 * ((dataUXi u l N *ᵥ α) ⬝ᵥ (dataUXi u l N *ᵥ α)) := by
  rw [dataMaxGainLMI_def]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mul_mid_mulVec,
    dotProduct_transpose_mul_self_mulVec]

/-- Quadratic form expansion of `dataMinGainLMI u y l N P ζ` at `α : Fin (N - l) → ℝ`. -/
theorem quadForm_dataMinGainLMI_eq {m : ℕ} (u y : ℕ → Fin m → ℝ) (l N : ℕ)
    (P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ)
    (ζ : ℝ) (α : Fin (N - l) → ℝ) :
    α ⬝ᵥ (dataMinGainLMI u y l N P ζ *ᵥ α) =
      (dataXiPlus u y l N *ᵥ α) ⬝ᵥ (P *ᵥ (dataXiPlus u y l N *ᵥ α)) -
        (dataXi u y l N *ᵥ α) ⬝ᵥ (P *ᵥ (dataXi u y l N *ᵥ α)) -
        (dataYXi y l N *ᵥ α) ⬝ᵥ (dataYXi y l N *ᵥ α) +
        ζ ^ 2 * ((dataUXi u l N *ᵥ α) ⬝ᵥ (dataUXi u l N *ᵥ α)) := by
  rw [dataMinGainLMI_def]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mul_mid_mulVec,
    dotProduct_transpose_mul_self_mulVec]

end DataGainLMIs

/-! ### Section 2: Arbitrary-Initial-State Reconstruction and Extended Willems' Lemma -/

section ExtendedWillems

/-- For an observable pair `(A, C)`, `IsLagUpperBound A C l` holds iff `systemLag A C ≤ l`. -/
theorem isLagUpperBound_iff_systemLag_le {n m l : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} (hObs : Matrix.IsObservable A C) :
    IsLagUpperBound A C l ↔ systemLag A C ≤ l :=
  ⟨systemLag_le_of_isLagUpperBound, isLagUpperBound_mono (isLagUpperBound_systemLag hObs)⟩

private lemma mulVec_sum_smul {R C ι : Type*} [Fintype C] [Fintype ι]
    (M : Matrix R C ℝ) (α : ι → ℝ) (v : ι → C → ℝ) :
    M *ᵥ (∑ j : ι, α j • v j) = ∑ j : ι, α j • (M *ᵥ v j) := by
  simpa only [Matrix.mulVecLin_apply, LinearMap.map_smul] using
    map_sum M.mulVecLin (fun j ↦ α j • v j) Finset.univ

private lemma rollout_window_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (k s : ℕ) (hx : ∀ t, k ≤ t → t < k + s → x (t + 1) = A *ᵥ x t + B *ᵥ u t) :
    x (k + s) = A ^ s *ᵥ x k +
      ∑ j ∈ Finset.range s, (A ^ (s - 1 - j) * B) *ᵥ u (k + j) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← add_assoc, hx (k + s) (by omega) (by omega), ih fun t h1 h2 ↦ hx t h1 (by omega),
      mulVec_add, mulVec_mulVec, ← pow_succ', Finset.sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, Matrix.one_mul, add_assoc,
      show A *ᵥ ∑ j ∈ Finset.range s, (A ^ (s - 1 - j) * B) *ᵥ u (k + j) =
        ∑ j ∈ Finset.range s, A *ᵥ ((A ^ (s - 1 - j) * B) *ᵥ u (k + j)) from
          map_sum A.mulVecLin _ _]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjs : j < s := Finset.mem_range.mp hj
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', show s - j = s - 1 - j + 1 by omega]

private lemma sum_fin_lt_eq_range (l : ℕ) (i : Fin l) (f : ℕ → ℝ) :
    (∑ j : Fin l, if j.1 < i.1 then f j.1 else 0) = ∑ j ∈ Finset.range i.1, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < i.1 then f j else 0) l, ← Finset.sum_filter]
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- Arbitrary-initial-state reconstruction at times `k + l`: if `IsLagUpperBound sys.A sys.C l`,
there exists a linear map `M` reconstructing `x (k + l) = M *ᵥ extendedStateVec u y l (k + l)`
along every trajectory `(x, u, y)` of `sys` on `[k, k + l)` regardless of `x 0`. -/
theorem exists_stateReconstruct_of_isLagUpperBound {n m l : ℕ}
    (sys : StateSpaceSystem n m) (hlag : IsLagUpperBound sys.A sys.C l) :
    ∃ M : Matrix (Fin n) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ,
      ∀ (x : ℕ → Fin n → ℝ) (u y : ℕ → Fin m → ℝ) (k : ℕ),
        (∀ t, k ≤ t → t < k + l → x (t + 1) = sys.A *ᵥ x t + sys.B *ᵥ u t) →
        (∀ t, k ≤ t → t < k + l → y t = sys.C *ᵥ x t + sys.D *ᵥ u t) →
        x (k + l) = M *ᵥ extendedStateVec u y l (k + l) := by
  let O := observabilityBlockMat sys.A sys.C l
  have hinj : Function.Injective O.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective O).mp
      (((isLagUpperBound_iff sys.A sys.C l).mp hlag).2.trans (Fintype.card_fin n).symm)
  have hPos : (Oᵀ * O).PosDef := Matrix.PosDef.conjTranspose_mul_self O hinj
  have hdet : IsUnit (Oᵀ * O).det := (Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit
  let L : Matrix (Fin n) (Fin l × Fin m) ℝ := (Oᵀ * O)⁻¹ * Oᵀ
  have hLO : L * O = 1 := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
  let Tblk : Matrix (Fin l × Fin m) (Fin l × Fin m) ℝ := Matrix.of fun p q ↦
    if q.1.1 < p.1.1 then (sys.C * sys.A ^ (p.1.1 - 1 - q.1.1) * sys.B) p.2 q.2
    else if q.1.1 = p.1.1 then sys.D p.2 q.2 else 0
  let Cblk : Matrix (Fin n) (Fin l × Fin m) ℝ :=
    Matrix.of fun i q ↦ (sys.A ^ (l - 1 - q.1.1) * sys.B) i q.2
  let Mu : Matrix (Fin n) (Fin l × Fin m) ℝ := Cblk - sys.A ^ l * L * Tblk
  let My : Matrix (Fin n) (Fin l × Fin m) ℝ := sys.A ^ l * L
  refine ⟨Matrix.fromCols Mu My, fun x u y k hx hy ↦ ?_⟩
  let uWin : Fin l × Fin m → ℝ := fun p ↦ u (k + p.1.1) p.2
  let yWin : Fin l × Fin m → ℝ := fun p ↦ y (k + p.1.1) p.2
  have hyWin : yWin = O *ᵥ x k + Tblk *ᵥ uWin := by
    ext ⟨i, c⟩
    have hyi := congrFun (hy (k + i.1) (by omega) (by omega)) c
    rw [rollout_window_eq sys.A sys.B x u k i.1 (fun t h1 h2 ↦ hx t h1 (by omega)),
      mulVec_add, mulVec_mulVec,
      show sys.C *ᵥ ∑ j ∈ Finset.range i.1, (sys.A ^ (i.1 - 1 - j) * sys.B) *ᵥ u (k + j) =
        ∑ j ∈ Finset.range i.1, sys.C *ᵥ ((sys.A ^ (i.1 - 1 - j) * sys.B) *ᵥ u (k + j)) from
          map_sum sys.C.mulVecLin _ _] at hyi
    simp only [Pi.add_apply, Finset.sum_apply, mulVec_mulVec, ← Matrix.mul_assoc] at hyi
    have hT : (Tblk *ᵥ uWin) (i, c) = (∑ j ∈ Finset.range i.1,
        ((sys.C * sys.A ^ (i.1 - 1 - j) * sys.B) *ᵥ u (k + j)) c) +
        (sys.D *ᵥ u (k + i.1)) c := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Tblk, Matrix.of_apply, uWin]
      let f : ℕ → ℝ := fun j ↦ ((sys.C * sys.A ^ (i.1 - 1 - j) * sys.B) *ᵥ u (k + j)) c
      have hsum_j : (∑ j : Fin l, ∑ d : Fin m,
          (if j.1 < i.1 then (sys.C * sys.A ^ (i.1 - 1 - j.1) * sys.B) c d
           else if j.1 = i.1 then sys.D c d else 0) * u (k + j.1) d) =
          (∑ j : Fin l, if j.1 < i.1 then f j.1 else 0) +
          (∑ j : Fin l, if j = i then (sys.D *ᵥ u (k + i.1)) c else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h1 : j.1 < i.1
        · simp [f, h1, show j ≠ i from fun h ↦ by subst h; omega, Matrix.mulVec, dotProduct]
        · by_cases h2 : j.1 = i.1
          · simp [f, Fin.ext h2, Matrix.mulVec, dotProduct]
          · simp [f, h1, h2, show j ≠ i from fun h ↦ h2 (congrArg Fin.val h)]
      rw [hsum_j, sum_fin_lt_eq_range l i f, Finset.sum_ite_eq' Finset.univ i]
      simp [f, Matrix.mulVec, dotProduct]
    rw [Pi.add_apply, observabilityBlockMat_mulVec_apply, hT]
    simpa [yWin, add_assoc] using hyi
  have hxk : x k = L *ᵥ yWin - (L * Tblk) *ᵥ uWin := by
    have h1 : L *ᵥ yWin = x k + (L * Tblk) *ᵥ uWin := by
      rw [hyWin, mulVec_add, mulVec_mulVec, hLO, Matrix.one_mulVec, mulVec_mulVec]
    exact eq_sub_of_add_eq h1.symm
  have hCblk : Cblk *ᵥ uWin =
      ∑ j ∈ Finset.range l, (sys.A ^ (l - 1 - j) * sys.B) *ᵥ u (k + j) := by
    ext r
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Cblk, uWin, Finset.sum_apply,
      ← Fin.sum_univ_eq_sum_range]
  have hroll := rollout_window_eq sys.A sys.B x u k l hx
  rw [← hCblk, hxk, mulVec_sub, mulVec_mulVec, mulVec_mulVec] at hroll
  have hM : Matrix.fromCols Mu My *ᵥ extendedStateVec u y l (k + l) =
      Mu *ᵥ uWin + My *ᵥ yWin := by
    ext r
    simp [Matrix.mulVec, dotProduct, Matrix.fromCols, uWin, yWin]
  rw [hM, hroll]
  dsimp only [Mu, My]
  rw [sub_mulVec, ← Matrix.mul_assoc (sys.A ^ l) L Tblk]
  abel

/-- Stacked state-and-depth-`(l + 1)`-input data matrix `[X_[0..N-l-1] ; H_{l+1}(u)]` of size
`(Fin n ⊕ (Fin (l + 1) × Fin m)) × Fin (N - l)`. -/
def dataStateInputHankel {n m : ℕ} (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (l N : ℕ) :
    Matrix (Fin n ⊕ (Fin (l + 1) × Fin m)) (Fin (N - l)) ℝ :=
  Matrix.fromRows (Matrix.of fun i j ↦ x j.1 i)
    (Matrix.of fun p j ↦ u (p.1.1 + j.1) p.2)

/-- Definitional unfolding of `dataStateInputHankel`. -/
theorem dataStateInputHankel_def {n m : ℕ} (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (l N : ℕ) :
    dataStateInputHankel x u l N =
      Matrix.fromRows (Matrix.of fun i j ↦ x j.1 i)
        (Matrix.of fun p j ↦ u (p.1.1 + j.1) p.2) := by rfl

@[simp, grind =]
lemma dataStateInputHankel_apply_inl {n m : ℕ} (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (l N : ℕ) (i : Fin n) (j : Fin (N - l)) :
    dataStateInputHankel x u l N (Sum.inl i) j = x j.1 i := by rfl

@[simp, grind =]
lemma dataStateInputHankel_apply_inr {n m : ℕ} (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (l N : ℕ) (p : Fin (l + 1) × Fin m) (j : Fin (N - l)) :
    dataStateInputHankel x u l N (Sum.inr p) j = u (p.1.1 + j.1) p.2 := by rfl

private lemma stateDim_eq_zero_of_isControllable_zero_inputs {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 0) ℝ}
    (hCtrl : Matrix.IsControllable A B) : n = 0 := by
  by_contra hn
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  rw [Matrix.isControllable_iff_forall_exists_control_zero] at hCtrl
  obtain ⟨K, u₀, hu₀⟩ := hCtrl (Pi.single ⟨0, hpos⟩ 1)
  have hu0 : u₀ = 0 := by ext t c; exact c.elim0
  rw [hu0, Matrix.controlTrajectory_zero_control, Matrix.mulVec_zero] at hu₀
  have h01 := congrFun hu₀ ⟨0, hpos⟩
  simp at h01

private lemma le_of_isPersistentlyExciting_pos {m N L : ℕ} {u : ℕ → Fin m → ℝ}
    (hm : 0 < m) (hL : 0 < L) (hPE : IsPersistentlyExciting u N L) : L ≤ N := by
  have h := le_sub_of_isPersistentlyExciting hPE
  have hLm : L ≤ L * m := Nat.le_mul_of_pos_right L hm
  omega

private lemma sum_range_lt_to_fin (L s : ℕ) (hs : s ≤ L) (f : ℕ → ℝ) :
    (∑ q ∈ Finset.range s, f q) = ∑ p : Fin L, if p.1 < s then f p.1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun p ↦ if p < s then f p else 0) L,
    show L = s + (L - s) by omega, Finset.sum_range_add]
  have hhi : (∑ x ∈ Finset.range (L - s), if s + x < s then f (s + x) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp [show ¬ (s + x < s) by omega]
  rw [hhi, add_zero]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  simp [Finset.mem_range.mp hq]

/-- Left-nullspace triviality of `dataStateInputHankel x u l N` under controllability of `(A, B)`
and persistency of excitation of `u` of order `n + l + 1`. -/
theorem vecMul_dataStateInputHankel_eq_zero {n m l N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ k < N, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + l + 1))
    (w : Fin n ⊕ (Fin (l + 1) × Fin m) → ℝ)
    (hw : w ᵥ* dataStateInputHankel x u l N = 0) : w = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hn0 := stateDim_eq_zero_of_isControllable_zero_inputs hCtrl; subst hn0
    ext (i | ⟨_, c⟩)
    · exact i.elim0
    · exact c.elim0
  have hN : n + l + 1 ≤ N := le_of_isPersistentlyExciting_pos hm (by omega) hPE
  let ξ : Fin n → ℝ := fun i ↦ w (Sum.inl i)
  let η : Fin (l + 1) → Fin m → ℝ := fun r d ↦ w (Sum.inr (r, d))
  have hcol : ∀ t < N - l, ξ ⬝ᵥ x t + ∑ r : Fin (l + 1), η r ⬝ᵥ u (r.1 + t) = 0 := fun t ht ↦ by
    simpa [ξ, η, vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type] using
      congrFun hw ⟨t, ht⟩
  let c : ℕ → ℝ := fun s ↦ A.charpoly.coeff s
  have hchar : ∑ s ∈ Finset.range (n + 1), c s • A ^ s = 0 := by
    have h := Matrix.aeval_self_charpoly A
    rwa [Polynomial.aeval_eq_sum_range, A.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  have hcn : c n = 1 := by
    have h := A.charpoly_monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, A.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  let vX : ℕ → Fin m → ℝ := fun p ↦
    ∑ s ∈ Finset.range (n + 1), if p < s then c s • (ξ ᵥ* (A ^ (s - 1 - p) * B)) else 0
  let vU : Fin (n + l + 1) → Fin m → ℝ := fun p ↦
    ∑ s ∈ Finset.range (n + 1), ∑ r : Fin (l + 1), if r.1 + s = p.1 then c s • η r else 0
  let v : Fin (n + l + 1) × Fin m → ℝ := fun p ↦ vX p.1.1 p.2 + vU p.1 p.2
  have hv_zero : v ᵥ* blockHankelMat u N (n + l + 1) = 0 := by
    ext j; have hj_lt : j.1 < N + 1 - (n + l + 1) := j.isLt
    have hs_eq : ∀ s ∈ Finset.range (n + 1),
        c s * ((ξ ᵥ* A ^ s) ⬝ᵥ x j.1) +
          (∑ q ∈ Finset.range s, c s * ((ξ ᵥ* (A ^ (s - 1 - q) * B)) ⬝ᵥ u (j.1 + q))) +
          (∑ r : Fin (l + 1), c s * (η r ⬝ᵥ u (r.1 + (j.1 + s)))) = 0 := fun s hs ↦ by
      have hsn : s < n + 1 := Finset.mem_range.mp hs
      have hcs := hcol (j.1 + s) (by omega)
      rw [rollout_window_eq A B x u j.1 s (fun t _ h2 ↦ hx t (by omega)), dotProduct_add,
        dotProduct_sum, dotProduct_mulVec,
        Finset.sum_congr rfl fun q _ ↦ dotProduct_mulVec _ _ _] at hcs
      have hmul := congrArg (c s * ·) hcs
      rwa [mul_zero, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum] at hmul
    have htot := Finset.sum_eq_zero hs_eq; simp only [Finset.sum_add_distrib] at htot
    have hchar_term : (∑ s ∈ Finset.range (n + 1), c s * ((ξ ᵥ* A ^ s) ⬝ᵥ x j.1)) = 0 := by
      rw [show (∑ s ∈ Finset.range (n + 1), c s * ((ξ ᵥ* A ^ s) ⬝ᵥ x j.1)) =
          (ξ ᵥ* ∑ s ∈ Finset.range (n + 1), c s • A ^ s) ⬝ᵥ x j.1 from by
        rw [vecMul_sum, sum_dotProduct]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [vecMul_smul, smul_dotProduct, smul_eq_mul],
        hchar, vecMul_zero, zero_dotProduct]
    have hx_rew : (∑ s ∈ Finset.range (n + 1), ∑ q ∈ Finset.range s,
        c s * ((ξ ᵥ* (A ^ (s - 1 - q) * B)) ⬝ᵥ u (j.1 + q))) =
        ∑ p : Fin (n + l + 1), vX p.1 ⬝ᵥ u (p.1 + j.1) := by
      have h1 : ∀ s ∈ Finset.range (n + 1),
          (∑ q ∈ Finset.range s, c s * ((ξ ᵥ* (A ^ (s - 1 - q) * B)) ⬝ᵥ u (j.1 + q))) =
          ∑ p : Fin (n + l + 1),
            (if p.1 < s then c s • (ξ ᵥ* (A ^ (s - 1 - p.1) * B)) else 0) ⬝ᵥ u (p.1 + j.1) := by
        intro s hs; have hsn : s < n + 1 := Finset.mem_range.mp hs
        rw [sum_range_lt_to_fin (n + l + 1) s (by omega)
          (fun q ↦ c s * ((ξ ᵥ* (A ^ (s - 1 - q) * B)) ⬝ᵥ u (j.1 + q)))]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs with hps
        · simp [smul_dotProduct, smul_eq_mul, Nat.add_comm p.1 j.1]
        · simp
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [vX, sum_dotProduct]
    have hu_rew : (∑ s ∈ Finset.range (n + 1), ∑ r : Fin (l + 1),
        c s * (η r ⬝ᵥ u (r.1 + (j.1 + s)))) =
        ∑ p : Fin (n + l + 1), vU p ⬝ᵥ u (p.1 + j.1) := by
      have h1 : ∀ s ∈ Finset.range (n + 1), ∀ r : Fin (l + 1),
          c s * (η r ⬝ᵥ u (r.1 + (j.1 + s))) = ∑ p : Fin (n + l + 1),
            (if r.1 + s = p.1 then c s • η r else 0) ⬝ᵥ u (p.1 + j.1) := by
        intro s hs r; have hsn : s < n + 1 := Finset.mem_range.mp hs
        let p₀ : Fin (n + l + 1) := ⟨r.1 + s, by omega⟩
        rw [Finset.sum_eq_single p₀]
        · simp [p₀, smul_dotProduct, smul_eq_mul, show r.1 + (j.1 + s) = r.1 + s + j.1 by omega]
        · intro p _ hp; simp [show r.1 + s ≠ p.1 from fun h ↦ hp (Fin.ext h.symm)]
        · exact fun h ↦ False.elim (h (Finset.mem_univ p₀))
      calc (∑ s ∈ Finset.range (n + 1), ∑ r : Fin (l + 1), c s * (η r ⬝ᵥ u (r.1 + (j.1 + s))))
          = ∑ s ∈ Finset.range (n + 1), ∑ r : Fin (l + 1), ∑ p : Fin (n + l + 1),
              (if r.1 + s = p.1 then c s • η r else 0) ⬝ᵥ u (p.1 + j.1) :=
            Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun r _ ↦ h1 s hs r
        _ = ∑ s ∈ Finset.range (n + 1), ∑ p : Fin (n + l + 1), ∑ r : Fin (l + 1),
              (if r.1 + s = p.1 then c s • η r else 0) ⬝ᵥ u (p.1 + j.1) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p : Fin (n + l + 1), ∑ s ∈ Finset.range (n + 1), ∑ r : Fin (l + 1),
              (if r.1 + s = p.1 then c s • η r else 0) ⬝ᵥ u (p.1 + j.1) := Finset.sum_comm
        _ = ∑ p : Fin (n + l + 1), vU p ⬝ᵥ u (p.1 + j.1) :=
            Finset.sum_congr rfl fun p _ ↦ by simp [vU, sum_dotProduct]
    rw [hchar_term, zero_add, hx_rew, hu_rew, ← Finset.sum_add_distrib] at htot
    simp only [vecMul, dotProduct, Fintype.sum_prod_type, blockHankelMat_apply, Pi.zero_apply]
    rw [← htot]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    change (vX p.1 + vU p) ⬝ᵥ u (p.1 + j.1) = _; rw [add_dotProduct]
  have hv0 : v = 0 := vecMul_eq_zero_of_isPersistentlyExciting hPE v hv_zero
  have hv_sum0 : ∀ p : Fin (n + l + 1), vX p.1 + vU p = 0 := fun p ↦
    funext fun d ↦ congrFun hv0 (p, d)
  have hvX_hi : ∀ q : ℕ, n ≤ q → vX q = 0 := fun q hq ↦ Finset.sum_eq_zero fun s hs ↦ by
    have hsn : s < n + 1 := Finset.mem_range.mp hs; simp [show ¬ (q < s) by omega]
  have heta_rev : ∀ k ≤ l, η ⟨l - k, by omega⟩ = 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkl; let p : Fin (n + l + 1) := ⟨n + (l - k), by omega⟩
      have hp0 := hv_sum0 p
      rw [hvX_hi p.1 (by simp [p]), zero_add] at hp0
      dsimp only [vU, p] at hp0; rw [Finset.sum_range_succ] at hp0
      have hlow : (∑ s ∈ Finset.range n, ∑ r : Fin (l + 1),
          if r.1 + s = n + (l - k) then c s • η r else 0) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun r _ ↦ by
          have hsn : s < n := Finset.mem_range.mp hs
          split_ifs with heq
          · have hk' : l - r.1 < k := by omega
            have hr_eq : r = ⟨l - (l - r.1), by omega⟩ := Fin.ext (by simp; omega)
            rw [hr_eq, ih (l - r.1) hk' (by omega), smul_zero]
          · rfl
      rw [hlow, zero_add] at hp0
      have htop : (∑ r : Fin (l + 1), if r.1 + n = n + (l - k) then c n • η r else 0) =
          η ⟨l - k, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨l - k, by omega⟩]
        · simp [hcn, Nat.add_comm (l - k) n]
        · intro r _ hr; simp [show r.1 + n ≠ n + (l - k) from fun h ↦ hr (Fin.ext (by simp; omega))]
        · exact fun h ↦ False.elim (h (Finset.mem_univ _))
      rwa [htop] at hp0
  have heta : ∀ r : Fin (l + 1), η r = 0 := fun r ↦ by
    have hr_eq : (⟨l - (l - r.1), by omega⟩ : Fin (l + 1)) = r := Fin.ext (by simp; omega)
    exact hr_eq ▸ heta_rev (l - r.1) (by omega)
  have hvU0 : ∀ p : Fin (n + l + 1), vU p = 0 := fun p ↦
    Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun r _ ↦ by simp [heta r]
  have hxi_pow : ∀ k < n, ξ ᵥ* (A ^ k * B) = 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkn; let p : Fin (n + l + 1) := ⟨n - 1 - k, by omega⟩
      have hp0 := hv_sum0 p; rw [hvU0 p, add_zero] at hp0
      dsimp only [vX, p] at hp0; rw [Finset.sum_range_succ] at hp0
      have hlow : (∑ s ∈ Finset.range n,
          if n - 1 - k < s then c s • (ξ ᵥ* (A ^ (s - 1 - (n - 1 - k)) * B)) else 0) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          have hsn : s < n := Finset.mem_range.mp hs
          split_ifs with hlt
          · have hk' : s - 1 - (n - 1 - k) < k := by omega
            rw [ih (s - 1 - (n - 1 - k)) hk' (lt_trans hk' hkn), smul_zero]
          · rfl
      rw [hlow, zero_add] at hp0
      simpa [show n - 1 - k < n by omega, show n - 1 - (n - 1 - k) = k by omega, hcn] using hp0
  have hxi : ξ = 0 := by
    have htop : reachableSubmoduleUpTo A B n = ⊤ := by
      simpa using (Matrix.isControllable_iff_reachableSubmoduleUpTo_card (A := A) (B := B)).mp hCtrl
    obtain ⟨u₀, hu₀⟩ := Matrix.mem_reachableSubmoduleUpTo_iff_exists_control.mp
      (htop ▸ Submodule.mem_top : ξ ∈ reachableSubmoduleUpTo A B n)
    rw [Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add] at hu₀
    refine dotProduct_self_eq_zero.mp ?_
    conv_lhs => rhs; rw [← hu₀]
    rw [dotProduct_sum]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have hk' : k < n := Finset.mem_range.mp hk
      rw [dotProduct_mulVec, hxi_pow (n - 1 - k) (by omega), zero_dotProduct]
  ext (i | ⟨r, d⟩)
  · exact congrFun hxi i
  · exact congrFun (heta r) d

/-- Full row rank `n + (l + 1) * m` of `dataStateInputHankel x u l N`. -/
theorem rank_dataStateInputHankel_eq {n m l N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ k < N, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) :
    Matrix.rank (dataStateInputHankel x u l N) = n + (l + 1) * m := by
  have hinj : Function.Injective (dataStateInputHankel x u l N).vecMul := by
    rw [← Matrix.coe_vecMulLinear, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun w hw ↦ vecMul_dataStateInputHankel_eq_zero hCtrl hx hPE w hw
  exact ((Matrix.rank_eq_card_iff_vecMul_injective _).mpr hinj).trans (by simp)

/-- Surjectivity of `mulVec` by `dataStateInputHankel x u l N` under controllability of `(A, B)`
and persistency of excitation of `u` of order `n + l + 1`. -/
theorem surjective_mulVec_dataStateInputHankel {n m l N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ k < N, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) :
    Function.Surjective (dataStateInputHankel x u l N).mulVec := by
  let H := dataStateInputHankel x u l N
  have hinj_tr : Function.Injective Hᵀ.mulVec := by
    rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun w hw ↦ vecMul_dataStateInputHankel_eq_zero hCtrl hx hPE w
      (by rwa [← Matrix.mulVec_transpose])
  have hPos : (H * Hᵀ).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self Hᵀ hinj_tr
  have hdet : IsUnit (H * Hᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit
  refine fun b ↦ ⟨Hᵀ *ᵥ ((H * Hᵀ)⁻¹ *ᵥ b), ?_⟩
  change H *ᵥ (Hᵀ *ᵥ ((H * Hᵀ)⁻¹ *ᵥ b)) = b
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Behavioral trajectory-matching corollary: any window
`(ξ'_{k+l}, ξ'_{k+l+1}, u'_{k+l}, y'_{k+l})` of any trajectory `(x', u', y')` of `sys` is a column
combination `α : Fin (N - l) → ℝ` of `(dataXi, dataXiPlus, dataUXi, dataYXi)` when `(A, B)` is
controllable and `u` is persistently exciting of order `n + l + 1`. -/
theorem exists_dataXi_mulVec_eq {n m l N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + l + 1))
    (x' : ℕ → Fin n → ℝ) (u' y' : ℕ → Fin m → ℝ) (k : ℕ)
    (hx' : ∀ t, x' (t + 1) = sys.A *ᵥ x' t + sys.B *ᵥ u' t)
    (hy' : ∀ t, y' t = sys.C *ᵥ x' t + sys.D *ᵥ u' t) :
    ∃ α : Fin (N - l) → ℝ,
      dataXi u y l N *ᵥ α = extendedStateVec u' y' l (k + l) ∧
      dataXiPlus u y l N *ᵥ α = extendedStateVec u' y' l (k + l + 1) ∧
      dataUXi u l N *ᵥ α = u' (k + l) ∧ dataYXi y l N *ᵥ α = y' (k + l) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, by ext (⟨_, c⟩ | ⟨_, c⟩) <;> exact c.elim0,
      by ext (⟨_, c⟩ | ⟨_, c⟩) <;> exact c.elim0, by ext c; exact c.elim0, by ext c; exact c.elim0⟩
  have hN : n + l + 1 ≤ N := le_of_isPersistentlyExciting_pos hm (by omega) hPE
  obtain ⟨α, hα⟩ := surjective_mulVec_dataStateInputHankel hCtrl hx hPE
    (Sum.elim (x' k) (fun p : Fin (l + 1) × Fin m ↦ u' (k + p.1.1) p.2))
  have hx0_match : (∑ j : Fin (N - l), α j • x j.1) = x' k := by
    ext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hα (Sum.inl i)
  have hu_match : ∀ r ≤ l, (∑ j : Fin (N - l), α j • u (j.1 + r)) = u' (k + r) := fun r hr ↦ by
    ext c
    simpa [Matrix.mulVec, dotProduct, mul_comm, Nat.add_comm r] using
      congrFun hα (Sum.inr (⟨r, by omega⟩, c))
  have hx_match : ∀ r ≤ l + 1, (∑ j : Fin (N - l), α j • x (j.1 + r)) = x' (k + r) := by
    intro r
    induction r with
    | zero => intro _; simpa using hx0_match
    | succ r ih =>
      intro hr
      have hstep : (∑ j : Fin (N - l), α j • x (j.1 + (r + 1))) =
          sys.A *ᵥ (∑ j : Fin (N - l), α j • x (j.1 + r)) +
            sys.B *ᵥ (∑ j : Fin (N - l), α j • u (j.1 + r)) := by
        rw [mulVec_sum_smul, mulVec_sum_smul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← add_assoc, hx (j.1 + r) (by omega), smul_add]
      rw [hstep, ih (by omega), hu_match r (by omega), ← add_assoc, hx' (k + r)]
  have hy_match : ∀ r ≤ l, (∑ j : Fin (N - l), α j • y (j.1 + r)) = y' (k + r) := fun r hr ↦ by
    have hstep : (∑ j : Fin (N - l), α j • y (j.1 + r)) =
        sys.C *ᵥ (∑ j : Fin (N - l), α j • x (j.1 + r)) +
          sys.D *ᵥ (∑ j : Fin (N - l), α j • u (j.1 + r)) := by
      rw [mulVec_sum_smul, mulVec_sum_smul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hy (j.1 + r) (by omega), smul_add]
    rw [hstep, hx_match r (by omega), hu_match r hr, hy' (k + r)]
  refine ⟨α, ?_, ?_, ?_, ?_⟩
  · ext (⟨i, c⟩ | ⟨i, c⟩)
    · simpa [Matrix.mulVec, dotProduct, extendedStateVec_l_add_inl, mul_comm] using
        congrFun (hu_match i.1 (by omega)) c
    · simpa [Matrix.mulVec, dotProduct, extendedStateVec_l_add_inr, mul_comm] using
        congrFun (hy_match i.1 (by omega)) c
  · ext (⟨i, c⟩ | ⟨i, c⟩)
    · calc (dataXiPlus u y l N *ᵥ α) (Sum.inl (i, c))
          = ∑ j : Fin (N - l), α j * u (j.1 + (i.1 + 1)) c := by
              simp only [Matrix.mulVec, dotProduct, dataXiPlus_apply]
              exact Finset.sum_congr rfl fun j _ ↦ by
                rw [show l + 1 + j.1 = (j.1 + 1) + l by omega, extendedStateVec_add_inl,
                  show j.1 + 1 + i.1 = j.1 + (i.1 + 1) by omega, mul_comm]
        _ = u' (k + (i.1 + 1)) c := by
              simpa [Finset.sum_apply] using congrFun (hu_match (i.1 + 1) (by omega)) c
        _ = extendedStateVec u' y' l (k + l + 1) (Sum.inl (i, c)) := by
              rw [show k + l + 1 = (k + 1) + l by omega, extendedStateVec_add_inl,
                show k + 1 + i.1 = k + (i.1 + 1) by omega]
    · calc (dataXiPlus u y l N *ᵥ α) (Sum.inr (i, c))
          = ∑ j : Fin (N - l), α j * y (j.1 + (i.1 + 1)) c := by
              simp only [Matrix.mulVec, dotProduct, dataXiPlus_apply]
              exact Finset.sum_congr rfl fun j _ ↦ by
                rw [show l + 1 + j.1 = (j.1 + 1) + l by omega, extendedStateVec_add_inr,
                  show j.1 + 1 + i.1 = j.1 + (i.1 + 1) by omega, mul_comm]
        _ = y' (k + (i.1 + 1)) c := by
              simpa [Finset.sum_apply] using congrFun (hy_match (i.1 + 1) (by omega)) c
        _ = extendedStateVec u' y' l (k + l + 1) (Sum.inr (i, c)) := by
              rw [show k + l + 1 = (k + 1) + l by omega, extendedStateVec_add_inr,
                show k + 1 + i.1 = k + (i.1 + 1) by omega]
  · ext c; simpa [Matrix.mulVec, dotProduct, Nat.add_comm l, mul_comm] using
      congrFun (hu_match l le_rfl) c
  · ext c; simpa [Matrix.mulVec, dotProduct, Nat.add_comm l, mul_comm] using
      congrFun (hy_match l le_rfl) c

end ExtendedWillems

/-! ### Section 3: Exact Equivalence of Data-Driven and State-Space Gain LMIs -/

section LMIEquivalences

private lemma neg_symm_posSemidef_iff {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) :
    (-Q).PosSemidef ↔ ∀ v : ι → ℝ, v ⬝ᵥ (Q *ᵥ v) ≤ 0 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHerm : (-Q).IsHermitian := hQ.neg
  simp only [hHerm, true_and, star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg]

private lemma transpose_mul_mul_isSymm {R C : Type*} [Fintype R] {P : Matrix R R ℝ}
    (hP : P.IsSymm) (M : Matrix R C ℝ) : (Mᵀ * P * M).IsSymm := by
  rw [Matrix.IsSymm]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq, Matrix.mul_assoc]

private lemma transpose_mul_mul_posSemidef {R C : Type*} [Fintype R]
    {P : Matrix R R ℝ} (hP : P.PosSemidef) (M : Matrix R C ℝ) : (Mᵀ * P * M).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.conjTranspose_mul_mul_same M

private lemma mulVec_eq_sum_smul_cols {R C : Type*} [Fintype C] (K : Matrix R C ℝ) (α : C → ℝ) :
    K *ᵥ α = ∑ j : C, α j • fun i ↦ K i j := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma data_col_combination_eq {n m l N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ}
    {M : Matrix (Fin n) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ}
    (hM : ∀ (x : ℕ → Fin n → ℝ) (u y : ℕ → Fin m → ℝ) (k : ℕ),
      (∀ t, k ≤ t → t < k + l → x (t + 1) = sys.A *ᵥ x t + sys.B *ᵥ u t) →
      (∀ t, k ≤ t → t < k + l → y t = sys.C *ᵥ x t + sys.D *ᵥ u t) →
      x (k + l) = M *ᵥ extendedStateVec u y l (k + l))
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k) (α : Fin (N - l) → ℝ) :
    let xα := dataStateXi x l N *ᵥ α
    let uα := dataUXi u l N *ᵥ α
    M *ᵥ (dataXiPlus u y l N *ᵥ α) = sys.A *ᵥ xα + sys.B *ᵥ uα ∧
      M *ᵥ (dataXi u y l N *ᵥ α) = xα ∧ dataYXi y l N *ᵥ α = sys.C *ᵥ xα + sys.D *ᵥ uα := by
  intro xα uα
  have hX : dataStateXi x l N = M * dataXi u y l N := dataStateXi_eq_mul_dataXi M x u y fun j ↦ by
    rw [Nat.add_comm l j.1]
    exact hM x u y j.1 (fun t _ h2 ↦ hx t (by omega)) (fun t _ h2 ↦ hy t (by omega))
  have hXplus : dataStateXi (fun k ↦ x (k + 1)) l N = M * dataXiPlus u y l N :=
    dataStateXi_succ_eq_mul_dataXiPlus M x u y fun j ↦ by
      rw [show l + 1 + j.1 = (j.1 + 1) + l by omega]
      exact hM x u y (j.1 + 1) (fun t _ h2 ↦ hx t (by omega)) (fun t _ h2 ↦ hy t (by omega))
  refine ⟨?_, by rw [Matrix.mulVec_mulVec, ← hX], ?_⟩
  · rw [Matrix.mulVec_mulVec, ← hXplus, mulVec_eq_sum_smul_cols]
    dsimp only [xα, uα]
    rw [mulVec_eq_sum_smul_cols (dataStateXi x l N), mulVec_eq_sum_smul_cols (dataUXi u l N),
      mulVec_sum_smul, mulVec_sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [dataStateXi_apply, dataUXi_apply]
    change α j • x (l + j.1 + 1) = _; rw [hx (l + j.1) (by omega), smul_add]
  · rw [mulVec_eq_sum_smul_cols]
    dsimp only [xα, uα]
    rw [mulVec_eq_sum_smul_cols (dataStateXi x l N), mulVec_eq_sum_smul_cols (dataUXi u l N),
      mulVec_sum_smul, mulVec_sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [dataYXi_apply, dataStateXi_apply, dataUXi_apply]
    change α j • y (l + j.1) = _; rw [hy (l + j.1) (by omega), smul_add]

private lemma zeroPadLeft_traj {n m : ℕ} (sys : StateSpaceSystem n m) (l : ℕ)
    (u₀ : ℕ → Fin m → ℝ) :
    let uPad : ℕ → Fin m → ℝ := fun t ↦ if t < l then 0 else u₀ (t - l)
    (∀ t ≤ l, stateSeq sys 0 uPad t = 0) ∧ (∀ t < l, outputSeq sys 0 uPad t = 0) ∧
    (∀ k, stateSeq sys 0 uPad (k + l) = stateSeq sys 0 u₀ k) ∧
    (∀ k, outputSeq sys 0 uPad (k + l) = outputSeq sys 0 u₀ k) := by
  intro uPad
  have hx_lo : ∀ t ≤ l, stateSeq sys 0 uPad t = 0 := by
    intro t ht; induction t with
    | zero => simp [stateSeq_zero]
    | succ t ih => rw [stateSeq_succ, ih (by omega)]; simp [uPad, show t < l by omega]
  have hy_lo : ∀ t < l, outputSeq sys 0 uPad t = 0 := fun t ht ↦ by
    rw [outputSeq_apply, hx_lo t (le_of_lt ht)]; simp [uPad, ht]
  have hx_hi : ∀ k, stateSeq sys 0 uPad (k + l) = stateSeq sys 0 u₀ k := fun k ↦ by
    induction k with
    | zero => simp [hx_lo l le_rfl]
    | succ k ih =>
      rw [show k + 1 + l = (k + l) + 1 by omega, stateSeq_succ, ih, stateSeq_succ]
      simp [uPad, show ¬ (k + l < l) by omega]
  have hy_hi : ∀ k, outputSeq sys 0 uPad (k + l) = outputSeq sys 0 u₀ k := fun k ↦ by
    rw [outputSeq_apply, hx_hi k, outputSeq_apply]; simp [uPad, show ¬ (k + l < l) by omega]
  exact ⟨hx_lo, hy_lo, hx_hi, hy_hi⟩

private lemma telescope_data_dissipation {n m l N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + l + 1))
    (P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ)
    (q r : ℝ)
    (hData : ∀ α : Fin (N - l) → ℝ,
      (dataXiPlus u y l N *ᵥ α) ⬝ᵥ (P *ᵥ (dataXiPlus u y l N *ᵥ α)) -
        (dataXi u y l N *ᵥ α) ⬝ᵥ (P *ᵥ (dataXi u y l N *ᵥ α)) +
        q * ((dataYXi y l N *ᵥ α) ⬝ᵥ (dataYXi y l N *ᵥ α)) +
        r * ((dataUXi u l N *ᵥ α) ⬝ᵥ (dataUXi u l N *ᵥ α)) ≤ 0)
    (u₀ : ℕ → Fin m → ℝ) :
    let uPad : ℕ → Fin m → ℝ := fun t ↦ if t < l then 0 else u₀ (t - l)
    let yPad : ℕ → Fin m → ℝ := outputSeq sys 0 uPad
    ∀ K : ℕ, extendedStateVec uPad yPad l (K + l) ⬝ᵥ (P *ᵥ extendedStateVec uPad yPad l (K + l)) +
      ∑ k ∈ Finset.range K,
        (q * (outputSeq sys 0 u₀ k ⬝ᵥ outputSeq sys 0 u₀ k) + r * (u₀ k ⬝ᵥ u₀ k)) ≤ 0 := by
  intro uPad yPad
  obtain ⟨_, hy_lo, _, hy_hi⟩ := zeroPadLeft_traj sys l u₀
  have hxi0 : extendedStateVec uPad yPad l l = 0 := by
    ext (⟨i, c⟩ | ⟨i, c⟩)
    · simpa [uPad, i.isLt] using extendedStateVec_l_add_inl uPad yPad l 0 (i, c)
    · exact (extendedStateVec_l_add_inr uPad yPad l 0 (i, c)).trans
        (by rw [zero_add]; exact congrFun (hy_lo i.1 i.isLt) c)
  have hstep : ∀ k : ℕ,
      extendedStateVec uPad yPad l (k + 1 + l) ⬝ᵥ
          (P *ᵥ extendedStateVec uPad yPad l (k + 1 + l)) -
        extendedStateVec uPad yPad l (k + l) ⬝ᵥ (P *ᵥ extendedStateVec uPad yPad l (k + l)) +
        q * (outputSeq sys 0 u₀ k ⬝ᵥ outputSeq sys 0 u₀ k) + r * (u₀ k ⬝ᵥ u₀ k) ≤ 0 := fun k ↦ by
    obtain ⟨α, hXi, hXiP, hU, hY⟩ := exists_dataXi_mulVec_eq sys hCtrl hx hy hPE
      (stateSeq sys 0 uPad) uPad yPad k (fun _ ↦ stateSeq_succ sys 0 uPad _)
      (fun t ↦ outputSeq_apply sys 0 uPad t)
    have h := hData α
    have hu_k : uPad (k + l) = u₀ k := by simp [uPad, show ¬ (k + l < l) by omega]
    have hy_k : yPad (k + l) = outputSeq sys 0 u₀ k := hy_hi k
    rw [hXi, hXiP, hU, hY, hu_k, hy_k, show k + l + 1 = k + 1 + l by omega] at h
    exact h
  intro K
  induction K with
  | zero => rw [zero_add, hxi0]; simp
  | succ K ih => rw [Finset.sum_range_succ]; linarith [hstep K]

private lemma tendsto_coord_of_summable_dotProduct {m : ℕ} {f : ℕ → Fin m → ℝ}
    (hf : Summable (fun k ↦ f k ⬝ᵥ f k)) (c : Fin m) :
    Tendsto (fun k ↦ f k c) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ (f k c) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ (sq (f k c)).trans_le
        (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (f k i)) (Finset.mem_univ c)))
      hf.tendsto_atTop_zero
  have habs : Tendsto (fun k ↦ |f k c|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)

private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma quadForm_continuous {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) :
    Continuous (fun v : ι → ℝ ↦ v ⬝ᵥ (P *ᵥ v)) := by
  change Continuous (fun v : ι → ℝ ↦ ∑ i : ι, v i * ∑ j : ι, P i j * v j)
  exact continuous_finset_sum_real Finset.univ _ fun i _ ↦ (continuous_apply i).mul
    (continuous_finset_sum_real Finset.univ _ fun j _ ↦ continuous_const.mul (continuous_apply j))

private lemma l2_supply_of_data_dissipation {n m l N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hCtrl : Matrix.IsControllable sys.A sys.B)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + l + 1))
    (P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ)
    (q r : ℝ)
    (hData : ∀ α : Fin (N - l) → ℝ,
      (dataXiPlus u y l N *ᵥ α) ⬝ᵥ (P *ᵥ (dataXiPlus u y l N *ᵥ α)) -
        (dataXi u y l N *ᵥ α) ⬝ᵥ (P *ᵥ (dataXi u y l N *ᵥ α)) +
        q * ((dataYXi y l N *ᵥ α) ⬝ᵥ (dataYXi y l N *ᵥ α)) +
        r * ((dataUXi u l N *ᵥ α) ⬝ᵥ (dataUXi u l N *ᵥ α)) ≤ 0)
    {u₀ : ℕ → Fin m → ℝ} (hu : Summable (fun k ↦ u₀ k ⬝ᵥ u₀ k))
    (hy₀ : Summable (fun k ↦ outputSeq sys 0 u₀ k ⬝ᵥ outputSeq sys 0 u₀ k)) :
    q * ∑' k, (outputSeq sys 0 u₀ k ⬝ᵥ outputSeq sys 0 u₀ k) +
      r * ∑' k, (u₀ k ⬝ᵥ u₀ k) ≤ 0 := by
  let uPad : ℕ → Fin m → ℝ := fun t ↦ if t < l then 0 else u₀ (t - l)
  let yPad : ℕ → Fin m → ℝ := outputSeq sys 0 uPad
  obtain ⟨_, _, _, hy_hi⟩ := zeroPadLeft_traj sys l u₀
  have huPad_lim : ∀ c : Fin m, Tendsto (fun t ↦ uPad t c) atTop (𝓝 0) := fun c ↦ by
    rw [← tendsto_add_atTop_iff_nat l, show (fun k ↦ uPad (k + l) c) = fun k ↦ u₀ k c from by
      ext k; simp [uPad, show ¬ (k + l < l) by omega]]
    exact tendsto_coord_of_summable_dotProduct hu c
  have hyPad_lim : ∀ c : Fin m, Tendsto (fun t ↦ yPad t c) atTop (𝓝 0) := fun c ↦ by
    rw [← tendsto_add_atTop_iff_nat l,
      show (fun k ↦ yPad (k + l) c) = fun k ↦ outputSeq sys 0 u₀ k c from
        funext fun k ↦ congrFun (hy_hi k) c]
    exact tendsto_coord_of_summable_dotProduct hy₀ c
  have hxi_lim : Tendsto (fun K ↦ extendedStateVec uPad yPad l (K + l)) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; rintro (⟨i, c⟩ | ⟨i, c⟩)
    · simpa only [extendedStateVec_add_inl, Pi.zero_apply] using
        (tendsto_add_atTop_iff_nat i.1).mpr (huPad_lim c)
    · simpa only [extendedStateVec_add_inr, Pi.zero_apply] using
        (tendsto_add_atTop_iff_nat i.1).mpr (hyPad_lim c)
  have hV_lim : Tendsto (fun K ↦
      extendedStateVec uPad yPad l (K + l) ⬝ᵥ (P *ᵥ extendedStateVec uPad yPad l (K + l)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Matrix.mulVec_zero, dotProduct_zero] using
      ((quadForm_continuous P).tendsto 0).comp hxi_lim
  have htot := hV_lim.add ((hy₀.mul_left q).add (hu.mul_left r)).hasSum.tendsto_sum_nat
  rw [zero_add] at htot
  have hle := le_of_tendsto htot
    (Eventually.of_forall (telescope_data_dissipation sys hCtrl hx hy hPE P q r hData u₀))
  rwa [(hy₀.mul_left q).tsum_add (hu.mul_left r), tsum_mul_left, tsum_mul_left] at hle

private lemma invSystem_real_traj {n m : ℕ} {sys : StateSpaceSystem n m} (hD : IsUnit sys.D)
    (y : ℕ → Fin m → ℝ) :
    ∀ k : ℕ, stateSeq sys 0 (outputSeq sys.invSystem 0 y) k = stateSeq sys.invSystem 0 y k ∧
      outputSeq sys 0 (outputSeq sys.invSystem 0 y) k = y k := by
  have hdet : IsUnit sys.D.det := (Matrix.isUnit_iff_isUnit_det sys.D).mp hD
  have hDD : sys.D * sys.D⁻¹ = 1 := Matrix.mul_nonsing_inv sys.D hdet
  have step : ∀ k, stateSeq sys 0 (outputSeq sys.invSystem 0 y) k = stateSeq sys.invSystem 0 y k →
      outputSeq sys 0 (outputSeq sys.invSystem 0 y) k = y k := fun k hst ↦ by
    rw [outputSeq_apply, hst, outputSeq_apply, StateSpaceSystem.invSystem_C,
      StateSpaceSystem.invSystem_D, Matrix.mulVec_add, Matrix.neg_mul, Matrix.neg_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hDD,
      Matrix.one_mul, Matrix.one_mulVec]
    abel
  intro k
  induction k with
  | zero =>
    have h0 : stateSeq sys 0 (outputSeq sys.invSystem 0 y) 0 = stateSeq sys.invSystem 0 y 0 := by
      simp [stateSeq_zero]
    exact ⟨h0, step 0 h0⟩
  | succ k ih =>
    have hsucc : stateSeq sys 0 (outputSeq sys.invSystem 0 y) (k + 1) =
        stateSeq sys.invSystem 0 y (k + 1) := by
      rw [stateSeq_succ, ih.1, outputSeq_apply, StateSpaceSystem.invSystem_C,
        StateSpaceSystem.invSystem_D, stateSeq_succ, StateSpaceSystem.invSystem_A,
        StateSpaceSystem.invSystem_B, Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.neg_mul,
        Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc]
      abel
    exact ⟨hsucc, step (k + 1) hsucc⟩

private lemma exists_posSemidef_minGainLMI_of_truncGain {n m : ℕ} (sys : StateSpaceSystem n m)
    (hmin : sys.IsMinimal) (ζ : ℝ)
    (hGain : ∀ (K : ℕ) (u : ℕ → Fin m → ℝ),
      ζ ^ 2 * ∑ k ∈ Finset.range K, (u k ⬝ᵥ u k) ≤
        ∑ k ∈ Finset.range K, (outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k)) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosSemidef ∧ (-minGainLMI sys P ζ).PosSemidef := by
  by_cases hζ0 : ζ = 0
  · subst hζ0
    refine ⟨0, Matrix.PosSemidef.zero,
      (neg_symm_posSemidef_iff (minGainLMI_isSymm Matrix.isSymm_zero 0)).mpr fun v ↦ ?_⟩
    rw [← Sum.elim_comp_inl_inr v, quadForm_minGainLMI_eq]
    simp only [Matrix.zero_mulVec, dotProduct_zero, sub_self, zero_sub, zero_pow two_ne_zero,
      zero_mul, add_zero, Left.neg_nonpos_iff]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hζ_abs : 0 < |ζ| := abs_pos.mpr hζ0
  have hζ2 : 0 < ζ ^ 2 := sq_pos_of_ne_zero hζ0
  have hD : IsUnit sys.D := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
    obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have h1 := hGain 1 (fun _ ↦ v)
    simp only [Finset.sum_range_one, outputSeq_apply, stateSeq_zero, Matrix.mulVec_zero, zero_add,
      hv, dotProduct_zero] at h1
    have hvv : 0 < v ⬝ᵥ v := lt_of_le_of_ne
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
      (fun h ↦ hv_ne (dotProduct_self_eq_zero.mp h.symm))
    nlinarith
  have hInvGain : ∀ (K : ℕ) (y : ℕ → Fin m → ℝ),
      ∑ k ∈ Finset.range K, (outputSeq sys.invSystem 0 y k ⬝ᵥ outputSeq sys.invSystem 0 y k) ≤
        (|ζ|⁻¹) ^ 2 * ∑ k ∈ Finset.range K, (y k ⬝ᵥ y k) := fun K y ↦ by
    have h := hGain K (outputSeq sys.invSystem 0 y)
    have hy_eq : ∑ k ∈ Finset.range K, (outputSeq sys 0 (outputSeq sys.invSystem 0 y) k ⬝ᵥ
        outputSeq sys 0 (outputSeq sys.invSystem 0 y) k) =
        ∑ k ∈ Finset.range K, (y k ⬝ᵥ y k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [(invSystem_real_traj hD y k).2]
    rw [hy_eq] at h; rwa [inv_pow, sq_abs, inv_mul_eq_div, le_div_iff₀ hζ2, mul_comm]
  obtain ⟨Ptilde, hPtilde, hLMI_inv⟩ :=
    exists_posSemidef_maxGainLMI_of_truncGain sys.invSystem
      ((StateSpaceSystem.isMinimal_iff sys.invSystem).mp (isMinimal_invSystem hD hmin)).1
      (|ζ|⁻¹) hInvGain
  obtain ⟨P, hP, hLMI_abs⟩ :=
    (minGainLMI_iff_maxGainLMI_invSystem hD hζ_abs).mpr ⟨Ptilde, hPtilde, hLMI_inv⟩
  have hmin_eq : minGainLMI sys P |ζ| = minGainLMI sys P ζ := by simp only [minGainLMI_def, sq_abs]
  exact ⟨P, hP, hmin_eq ▸ hLMI_abs⟩

private lemma dataMaxGainLMI_dissipation {m l N : ℕ} {u y : ℕ → Fin m → ℝ}
    {P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ}
    (hPsymm : P.IsSymm) {γ : ℝ} (hData : (-dataMaxGainLMI u y l N P γ).PosSemidef)
    (α : Fin (N - l) → ℝ) :
    (dataXiPlus u y l N *ᵥ α) ⬝ᵥ (P *ᵥ (dataXiPlus u y l N *ᵥ α)) -
      (dataXi u y l N *ᵥ α) ⬝ᵥ (P *ᵥ (dataXi u y l N *ᵥ α)) +
      1 * ((dataYXi y l N *ᵥ α) ⬝ᵥ (dataYXi y l N *ᵥ α)) +
      (-(γ ^ 2)) * ((dataUXi u l N *ᵥ α) ⬝ᵥ (dataUXi u l N *ᵥ α)) ≤ 0 := by
  have h := (neg_symm_posSemidef_iff (dataMaxGainLMI_isSymm hPsymm γ)).mp hData α
  rw [quadForm_dataMaxGainLMI_eq] at h; linarith

private lemma dataMinGainLMI_dissipation {m l N : ℕ} {u y : ℕ → Fin m → ℝ}
    {P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ}
    (hPsymm : P.IsSymm) {ζ : ℝ} (hData : (-dataMinGainLMI u y l N P ζ).PosSemidef)
    (α : Fin (N - l) → ℝ) :
    (dataXiPlus u y l N *ᵥ α) ⬝ᵥ (P *ᵥ (dataXiPlus u y l N *ᵥ α)) -
      (dataXi u y l N *ᵥ α) ⬝ᵥ (P *ᵥ (dataXi u y l N *ᵥ α)) +
      (-1) * ((dataYXi y l N *ᵥ α) ⬝ᵥ (dataYXi y l N *ᵥ α)) +
      (ζ ^ 2) * ((dataUXi u l N *ᵥ α) ⬝ᵥ (dataUXi u l N *ᵥ α)) ≤ 0 := by
  have h := (neg_symm_posSemidef_iff (dataMinGainLMI_isSymm hPsymm ζ)).mp hData α
  rw [quadForm_dataMinGainLMI_eq] at h; linarith

private lemma dataMaxGainLMI_pullback {n m l N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hlag : IsLagUpperBound sys.A sys.C l)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    {P_ss : Matrix (Fin n) (Fin n) ℝ} (hPsymm : P_ss.IsSymm) {γ : ℝ}
    (hLMI : (-maxGainLMI sys P_ss γ).PosSemidef) :
    ∃ M : Matrix (Fin n) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ,
      (-dataMaxGainLMI u y l N (Mᵀ * P_ss * M) γ).PosSemidef := by
  obtain ⟨M, hM⟩ := exists_stateReconstruct_of_isLagUpperBound sys hlag
  refine ⟨M, (neg_symm_posSemidef_iff
    (dataMaxGainLMI_isSymm (transpose_mul_mul_isSymm hPsymm M) γ)).mpr fun α ↦ ?_⟩
  obtain ⟨hxplus, hx_eq, hy_eq⟩ := data_col_combination_eq sys hM hx hy α
  rw [quadForm_dataMaxGainLMI_eq, dotProduct_transpose_mul_mid_mulVec,
    dotProduct_transpose_mul_mid_mulVec, hxplus, hx_eq, hy_eq, ← quadForm_maxGainLMI_eq]
  have hle : maxGainLMI sys P_ss γ ≤ 0 := by rw [Matrix.le_iff, zero_sub]; exact hLMI
  exact Matrix.dotProduct_mulVec_nonpos_of_le_zero hle _

private lemma dataMinGainLMI_pullback {n m l N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hlag : IsLagUpperBound sys.A sys.C l)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    {P_ss : Matrix (Fin n) (Fin n) ℝ} (hPsymm : P_ss.IsSymm) {ζ : ℝ}
    (hLMI : (-minGainLMI sys P_ss ζ).PosSemidef) :
    ∃ M : Matrix (Fin n) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ,
      (-dataMinGainLMI u y l N (Mᵀ * P_ss * M) ζ).PosSemidef := by
  obtain ⟨M, hM⟩ := exists_stateReconstruct_of_isLagUpperBound sys hlag
  refine ⟨M, (neg_symm_posSemidef_iff
    (dataMinGainLMI_isSymm (transpose_mul_mul_isSymm hPsymm M) ζ)).mpr fun α ↦ ?_⟩
  obtain ⟨hxplus, hx_eq, hy_eq⟩ := data_col_combination_eq sys hM hx hy α
  rw [quadForm_dataMinGainLMI_eq, dotProduct_transpose_mul_mid_mulVec,
    dotProduct_transpose_mul_mid_mulVec, hxplus, hx_eq, hy_eq, ← quadForm_minGainLMI_eq]
  have hle : minGainLMI sys P_ss ζ ≤ 0 := by rw [Matrix.le_iff, zero_sub]; exact hLMI
  exact Matrix.dotProduct_mulVec_nonpos_of_le_zero hle _

/-- **Data-Driven vs. State-Space Maximum-Gain LMI Equivalence (`P ⪰ 0`, `Koch22` Theorem 1)**:
under minimality, lag upper bound `l`, and persistency of excitation of order `n + l + 1`,
`dataMaxGainLMI u y l N P_ext γ ⪯ 0` is feasible with `P_ext ⪰ 0` iff `maxGainLMI sys P_ss γ ⪯ 0`
is feasible with `P_ss ⪰ 0`. -/
theorem exists_posSemidef_dataMaxGainLMI_iff {n m l N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hmin : sys.IsMinimal)
    (hlag : IsLagUpperBound sys.A sys.C l)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) (γ : ℝ) :
    (∃ P_ext : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ,
      P_ext.PosSemidef ∧ (-dataMaxGainLMI u y l N P_ext γ).PosSemidef) ↔
      (∃ P_ss : Matrix (Fin n) (Fin n) ℝ,
        P_ss.PosSemidef ∧ (-maxGainLMI sys P_ss γ).PosSemidef) := by
  constructor
  · rintro ⟨P_ext, hPext, hData⟩
    have hPsymm := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPext).1
    refine exists_posSemidef_maxGainLMI_of_truncGain sys
      ((StateSpaceSystem.isMinimal_iff sys).mp hmin).1 γ fun K u₀ ↦ ?_
    let uPad : ℕ → Fin m → ℝ := fun t ↦ if t < l then 0 else u₀ (t - l)
    let ξK := extendedStateVec uPad (outputSeq sys 0 uPad) l (K + l)
    have htel := telescope_data_dissipation sys ((StateSpaceSystem.isMinimal_iff sys).mp hmin).1
      hx hy hPE P_ext 1 (-(γ ^ 2)) (dataMaxGainLMI_dissipation hPsymm hData) u₀ K
    have hV_nn : 0 ≤ ξK ⬝ᵥ (P_ext *ᵥ ξK) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPext).2 ξK
    simp only [one_mul, neg_mul, ← sub_eq_add_neg, Finset.sum_sub_distrib,
      ← Finset.mul_sum] at htel
    linarith
  · rintro ⟨P_ss, hPss, hLMI⟩
    obtain ⟨M, hM⟩ := dataMaxGainLMI_pullback sys hlag hx hy
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPss).1 hLMI
    exact ⟨Mᵀ * P_ss * M, transpose_mul_mul_posSemidef hPss M, hM⟩

/-- **Data-Driven vs. State-Space Minimum-Gain LMI Equivalence (`P ⪰ 0`, `Koch22` Theorem 5)**:
under minimality, lag upper bound `l`, and persistency of excitation of order `n + l + 1`,
`dataMinGainLMI u y l N P_ext ζ ⪯ 0` is feasible with `P_ext ⪰ 0` iff `minGainLMI sys P_ss ζ ⪯ 0`
is feasible with `P_ss ⪰ 0`. -/
theorem exists_posSemidef_dataMinGainLMI_iff {n m l N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hmin : sys.IsMinimal)
    (hlag : IsLagUpperBound sys.A sys.C l)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) (ζ : ℝ) :
    (∃ P_ext : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ,
      P_ext.PosSemidef ∧ (-dataMinGainLMI u y l N P_ext ζ).PosSemidef) ↔
      (∃ P_ss : Matrix (Fin n) (Fin n) ℝ,
        P_ss.PosSemidef ∧ (-minGainLMI sys P_ss ζ).PosSemidef) := by
  constructor
  · rintro ⟨P_ext, hPext, hData⟩
    have hPsymm := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPext).1
    refine exists_posSemidef_minGainLMI_of_truncGain sys hmin ζ fun K u₀ ↦ ?_
    let uPad : ℕ → Fin m → ℝ := fun t ↦ if t < l then 0 else u₀ (t - l)
    let ξK := extendedStateVec uPad (outputSeq sys 0 uPad) l (K + l)
    have htel := telescope_data_dissipation sys ((StateSpaceSystem.isMinimal_iff sys).mp hmin).1
      hx hy hPE P_ext (-1) (ζ ^ 2) (dataMinGainLMI_dissipation hPsymm hData) u₀ K
    have hV_nn : 0 ≤ ξK ⬝ᵥ (P_ext *ᵥ ξK) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPext).2 ξK
    simp only [neg_mul, one_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum] at htel
    linarith
  · rintro ⟨P_ss, hPss, hLMI⟩
    obtain ⟨M, hM⟩ := dataMinGainLMI_pullback sys hlag hx hy
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPss).1 hLMI
    exact ⟨Mᵀ * P_ss * M, transpose_mul_mul_posSemidef hPss M, hM⟩

/-- **Data-Driven vs. State-Space Maximum-Gain LMI Equivalence (symmetric `P`, `Koch22` Remark 1)**:
under minimality, lag upper bound `l`, and persistency of excitation of order `n + l + 1`,
`dataMaxGainLMI u y l N P_ext γ ⪯ 0` is feasible with symmetric `P_ext` iff
`maxGainLMI sys P_ss γ ⪯ 0` is feasible with symmetric `P_ss`. -/
theorem exists_symm_dataMaxGainLMI_iff {n m l N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hmin : sys.IsMinimal)
    (hlag : IsLagUpperBound sys.A sys.C l)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) (γ : ℝ) :
    (∃ P_ext : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ,
      P_ext.IsSymm ∧ (-dataMaxGainLMI u y l N P_ext γ).PosSemidef) ↔
      (∃ P_ss : Matrix (Fin n) (Fin n) ℝ,
        P_ss.IsSymm ∧ (-maxGainLMI sys P_ss γ).PosSemidef) := by
  constructor
  · rintro ⟨P_ext, hPsymm, hData⟩
    have hCtrl := ((StateSpaceSystem.isMinimal_iff sys).mp hmin).1
    refine exists_symm_maxGainLMI_of_l2Gain sys hCtrl γ fun u₀ hu hy₀ ↦ ?_
    linarith [l2_supply_of_data_dissipation sys hCtrl hx hy hPE P_ext 1 (-(γ ^ 2))
      (dataMaxGainLMI_dissipation hPsymm hData) hu hy₀]
  · rintro ⟨P_ss, hPsymm, hLMI⟩
    obtain ⟨M, hM⟩ := dataMaxGainLMI_pullback sys hlag hx hy hPsymm hLMI
    exact ⟨Mᵀ * P_ss * M, transpose_mul_mul_isSymm hPsymm M, hM⟩

/-- **Data-Driven vs. State-Space Minimum-Gain LMI Equivalence (symmetric `P`, `Koch22` Remark 8)**:
under minimality, lag upper bound `l`, and persistency of excitation of order `n + l + 1`,
`dataMinGainLMI u y l N P_ext ζ ⪯ 0` is feasible with symmetric `P_ext` iff
`minGainLMI sys P_ss ζ ⪯ 0` is feasible with symmetric `P_ss`. -/
theorem exists_symm_dataMinGainLMI_iff {n m l N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hmin : sys.IsMinimal)
    (hlag : IsLagUpperBound sys.A sys.C l)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) (ζ : ℝ) :
    (∃ P_ext : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ,
      P_ext.IsSymm ∧ (-dataMinGainLMI u y l N P_ext ζ).PosSemidef) ↔
      (∃ P_ss : Matrix (Fin n) (Fin n) ℝ,
        P_ss.IsSymm ∧ (-minGainLMI sys P_ss ζ).PosSemidef) := by
  constructor
  · rintro ⟨P_ext, hPsymm, hData⟩
    have hCtrl := ((StateSpaceSystem.isMinimal_iff sys).mp hmin).1
    refine exists_symm_minGainLMI_of_l2Gain sys hCtrl ζ fun u₀ hu hy₀ ↦ ?_
    linarith [l2_supply_of_data_dissipation sys hCtrl hx hy hPE P_ext (-1) (ζ ^ 2)
      (dataMinGainLMI_dissipation hPsymm hData) hu hy₀]
  · rintro ⟨P_ss, hPsymm, hLMI⟩
    obtain ⟨M, hM⟩ := dataMinGainLMI_pullback sys hlag hx hy hPsymm hLMI
    exact ⟨Mᵀ * P_ss * M, transpose_mul_mul_isSymm hPsymm M, hM⟩

end LMIEquivalences

/-! ### Section 4: Theorem 2 (`sections/results.tex:221-238`) and Remarks 2–3 -/

section Theorem2AndRemarks

/-- **Theorem 2 (part 1 — truncated maximum gain, `sections/results.tex:221-228`)**:
`lim_{τ → ∞} maxGain(T^τ)` equals `inf {γ ≥ 0 | ∃ P ⪰ 0, dataMaxGainLMI u y l N P γ ⪯ 0}`. -/
theorem iSup_maxGain_truncL2Op_eq_dataLMI {n m l N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hmin : sys.IsMinimal)
    (hlag : IsLagUpperBound sys.A sys.C l)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) :
    (⨆ τ : ℕ, maxGain (truncL2Op sys (τ + 1))) =
      ⨅ (γ : ℝ≥0) (_ : ∃ P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m))
          ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ,
        P.PosSemidef ∧ (-dataMaxGainLMI u y l N P γ).PosSemidef), (γ : ℝ≥0∞) := by
  rw [iSup_maxGain_truncL2Op_eq sys hmin]
  exact iInf_congr fun γ ↦ by rw [exists_posSemidef_dataMaxGainLMI_iff sys hmin hlag hx hy hPE γ]

/-- **Theorem 2 (part 2 — truncated minimum gain, `sections/results.tex:221-235`)**:
`lim_{τ → ∞} minGain(T^τ)` equals `sup {ζ ≥ 0 | ∃ P ⪰ 0, dataMinGainLMI u y l N P ζ ⪯ 0}`. -/
theorem iInf_minGain_truncL2Op_eq_dataLMI {n m l N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hmin : sys.IsMinimal)
    (hlag : IsLagUpperBound sys.A sys.C l)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) :
    (⨅ τ : ℕ, minGain (truncL2Op sys (τ + 1))) =
      ⨆ (ζ : ℝ≥0) (_ : ∃ P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m))
          ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ,
        P.PosSemidef ∧ (-dataMinGainLMI u y l N P ζ).PosSemidef), (ζ : ℝ≥0∞) := by
  rw [iInf_minGain_truncL2Op_eq sys hmin]
  exact iSup_congr fun ζ ↦ by rw [exists_posSemidef_dataMinGainLMI_iff sys hmin hlag hx hy hPE ζ]

/-- **Theorem 2 (part 3 — infinite-horizon maximum gain, `sections/results.tex:221-238`)**:
`maxGain(T)` equals `inf {γ ≥ 0 | ∃ P = Pᵀ, dataMaxGainLMI u y l N P γ ⪯ 0}`. -/
theorem maxGain_l2Op_eq_dataLMI {n m l N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hmin : sys.IsMinimal)
    (hlag : IsLagUpperBound sys.A sys.C l)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) :
    maxGain (l2Op sys) =
      ⨅ (γ : ℝ≥0) (_ : ∃ P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m))
          ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ,
        P.IsSymm ∧ (-dataMaxGainLMI u y l N P γ).PosSemidef), (γ : ℝ≥0∞) := by
  rw [maxGain_l2Op_eq sys hmin]
  exact iInf_congr fun γ ↦ by rw [exists_symm_dataMaxGainLMI_iff sys hmin hlag hx hy hPE γ]

/-- **Theorem 2 (part 4 — infinite-horizon minimum gain, `sections/results.tex:221-238`)**:
`minGain(T)` equals `sup {ζ ≥ 0 | ∃ P = Pᵀ, dataMinGainLMI u y l N P ζ ⪯ 0}`. -/
theorem minGain_l2Op_eq_dataLMI {n m l N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hmin : sys.IsMinimal)
    (hlag : IsLagUpperBound sys.A sys.C l)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) :
    minGain (l2Op sys) =
      ⨆ (ζ : ℝ≥0) (_ : ∃ P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m))
          ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ,
        P.IsSymm ∧ (-dataMinGainLMI u y l N P ζ).PosSemidef), (ζ : ℝ≥0∞) := by
  rw [minGain_l2Op_eq sys hmin]
  exact iSup_congr fun ζ ↦ by rw [exists_symm_dataMinGainLMI_iff sys hmin hlag hx hy hPE ζ]

private lemma shiftOutput_output_eq {n m N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ}
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k) (α : ℝ) :
    ∀ k < N, y k - α • u k = (sys.shiftOutput α).C *ᵥ x k + (sys.shiftOutput α).D *ᵥ u k :=
  fun k hk ↦ by
    rw [hy k hk, StateSpaceSystem.shiftOutput_C, StateSpaceSystem.shiftOutput_D,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    abel

/-- **Remark 2 (truncated maximum gain of `T^τ - α I`, `sections/results.tex:245-247`)**:
replacing `y_k` by `y_k - α • u_k` in the data matrices computes
`lim_{τ → ∞} maxGain(T^τ - α I)`. -/
theorem iSup_maxGain_truncL2Op_sub_eq_dataLMI {n m l N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hmin : sys.IsMinimal)
    (hlag : IsLagUpperBound sys.A sys.C l)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) (α : ℝ) :
    (⨆ τ : ℕ, maxGain (truncL2Op sys (τ + 1) -
        (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤)) =
      ⨅ (γ : ℝ≥0) (_ : ∃ P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m))
          ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ,
        P.PosSemidef ∧ (-dataMaxGainLMI u (fun k ↦ y k - α • u k) l N P γ).PosSemidef),
        (γ : ℝ≥0∞) := by
  simp_rw [← truncL2Op_shiftOutput sys _ α]
  exact iSup_maxGain_truncL2Op_eq_dataLMI (sys.shiftOutput α) (isMinimal_shiftOutput hmin α)
    (by simpa [isLagUpperBound_iff] using hlag) (by simpa using hx)
    (shiftOutput_output_eq sys hy α) hPE

/-- **Remark 2 (truncated minimum gain of `T^τ - α I`, `sections/results.tex:245-247`)**:
replacing `y_k` by `y_k - α • u_k` in the data matrices computes
`lim_{τ → ∞} minGain(T^τ - α I)`. -/
theorem iInf_minGain_truncL2Op_sub_eq_dataLMI {n m l N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hmin : sys.IsMinimal)
    (hlag : IsLagUpperBound sys.A sys.C l)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) (α : ℝ) :
    (⨅ τ : ℕ, minGain (truncL2Op sys (τ + 1) -
        (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤)) =
      ⨆ (ζ : ℝ≥0) (_ : ∃ P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m))
          ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ,
        P.PosSemidef ∧ (-dataMinGainLMI u (fun k ↦ y k - α • u k) l N P ζ).PosSemidef),
        (ζ : ℝ≥0∞) := by
  simp_rw [← truncL2Op_shiftOutput sys _ α]
  exact iInf_minGain_truncL2Op_eq_dataLMI (sys.shiftOutput α) (isMinimal_shiftOutput hmin α)
    (by simpa [isLagUpperBound_iff] using hlag) (by simpa using hx)
    (shiftOutput_output_eq sys hy α) hPE

/-- **Remark 2 (infinite-horizon maximum gain of `T - α I`, `sections/results.tex:245-247`)**:
replacing `y_k` by `y_k - α • u_k` in the data matrices computes `maxGain(T - α I)`. -/
theorem maxGain_l2Op_sub_eq_dataLMI {n m l N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hmin : sys.IsMinimal)
    (hlag : IsLagUpperBound sys.A sys.C l)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) (α : ℝ) :
    maxGain (l2Op sys - (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤) =
      ⨅ (γ : ℝ≥0) (_ : ∃ P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m))
          ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ,
        P.IsSymm ∧ (-dataMaxGainLMI u (fun k ↦ y k - α • u k) l N P γ).PosSemidef), (γ : ℝ≥0∞) := by
  rw [← l2Op_shiftOutput sys α]
  exact maxGain_l2Op_eq_dataLMI (sys.shiftOutput α) (isMinimal_shiftOutput hmin α)
    (by simpa [isLagUpperBound_iff] using hlag) (by simpa using hx)
    (shiftOutput_output_eq sys hy α) hPE

/-- **Remark 2 (infinite-horizon minimum gain of `T - α I`, `sections/results.tex:245-247`)**:
replacing `y_k` by `y_k - α • u_k` in the data matrices computes `minGain(T - α I)`. -/
theorem minGain_l2Op_sub_eq_dataLMI {n m l N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hmin : sys.IsMinimal)
    (hlag : IsLagUpperBound sys.A sys.C l)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) (α : ℝ) :
    minGain (l2Op sys - (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤) =
      ⨆ (ζ : ℝ≥0) (_ : ∃ P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m))
          ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ,
        P.IsSymm ∧ (-dataMinGainLMI u (fun k ↦ y k - α • u k) l N P ζ).PosSemidef), (ζ : ℝ≥0∞) := by
  rw [← l2Op_shiftOutput sys α]
  exact minGain_l2Op_eq_dataLMI (sys.shiftOutput α) (isMinimal_shiftOutput hmin α)
    (by simpa [isLagUpperBound_iff] using hlag) (by simpa using hx)
    (shiftOutput_output_eq sys hy α) hPE

/-- **Data-Driven SRG Characterization of `lim_{τ → ∞} SRG(T^τ)` (Theorem 2 + Remark 2 +
Corollary 1)**: expresses `lim_{τ → ∞} SRG(T^τ)` purely from a single noise-free trajectory
`(u_k, y_k)_{k=0}^{N-1}` via output-shifted data LMIs with `P ⪰ 0`. -/
theorem setLimit_linearSRG_truncL2Op_eq_dataLMI {n m l N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hmin : sys.IsMinimal)
    (hlag : IsLagUpperBound sys.A sys.C l)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) :
    setLimit (fun τ ↦ linearSRG (truncL2Op sys (τ + 1))) =
      ⋂ α : ℝ, srgAnnulus α
        (⨆ (ζ : ℝ≥0) (_ : ∃ P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m))
          ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ,
          P.PosSemidef ∧ (-dataMinGainLMI u (fun k ↦ y k - α • u k) l N P ζ).PosSemidef),
          (ζ : ℝ≥0∞))
        (⨅ (γ : ℝ≥0) (_ : ∃ P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m))
          ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ,
          P.PosSemidef ∧ (-dataMaxGainLMI u (fun k ↦ y k - α • u k) l N P γ).PosSemidef),
          (γ : ℝ≥0∞)) := by
  rw [setLimit_linearSRG_truncL2Op sys]
  exact iInter_congr fun α ↦ by
    rw [iInf_minGain_truncL2Op_sub_eq_dataLMI sys hmin hlag hx hy hPE α,
      iSup_maxGain_truncL2Op_sub_eq_dataLMI sys hmin hlag hx hy hPE α]

/-- **Data-Driven SRG Characterization of `cl SRG(T)` (Theorem 2 + Remark 2 + Corollary 1)**:
expresses `cl SRG(T)` purely from a single noise-free trajectory `(u_k, y_k)_{k=0}^{N-1}` via
output-shifted data LMIs with symmetric `P`. -/
theorem closure_linearSRG_l2Op_eq_dataLMI {n m l N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hmin : sys.IsMinimal)
    (hlag : IsLagUpperBound sys.A sys.C l)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) :
    closure (linearSRG (l2Op sys)) =
      ⋂ α : ℝ, srgAnnulus α
        (⨆ (ζ : ℝ≥0) (_ : ∃ P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m))
          ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ,
          P.IsSymm ∧ (-dataMinGainLMI u (fun k ↦ y k - α • u k) l N P ζ).PosSemidef),
          (ζ : ℝ≥0∞))
        (⨅ (γ : ℝ≥0) (_ : ∃ P : Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m))
          ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ,
          P.IsSymm ∧ (-dataMaxGainLMI u (fun k ↦ y k - α • u k) l N P γ).PosSemidef),
          (γ : ℝ≥0∞)) := by
  rw [closure_linearSRG_l2Op sys]
  exact iInter_congr fun α ↦ by
    rw [minGain_l2Op_sub_eq_dataLMI sys hmin hlag hx hy hPE α,
      maxGain_l2Op_sub_eq_dataLMI sys hmin hlag hx hy hPE α]

/-- **Remark 3 (`l = n` specialization for truncated maximum gain,
`sections/results.tex:249-252`)**: for `1 ≤ n`, choosing `l = n` requires persistency of
excitation of order `2 * n + 1`. -/
theorem iSup_maxGain_truncL2Op_eq_dataLMI_stateDim {n m N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hn : 1 ≤ n) (hmin : sys.IsMinimal)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + n + 1)) :
    (⨆ τ : ℕ, maxGain (truncL2Op sys (τ + 1))) =
      ⨅ (γ : ℝ≥0) (_ : ∃ P : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m))
          ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℝ,
        P.PosSemidef ∧ (-dataMaxGainLMI u y n N P γ).PosSemidef), (γ : ℝ≥0∞) :=
  iSup_maxGain_truncL2Op_eq_dataLMI sys hmin
    (isLagUpperBound_stateDim hn ((StateSpaceSystem.isMinimal_iff sys).mp hmin).2) hx hy hPE

/-- **Remark 3 (`l = n` specialization for truncated minimum gain)**. -/
theorem iInf_minGain_truncL2Op_eq_dataLMI_stateDim {n m N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hn : 1 ≤ n) (hmin : sys.IsMinimal)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + n + 1)) :
    (⨅ τ : ℕ, minGain (truncL2Op sys (τ + 1))) =
      ⨆ (ζ : ℝ≥0) (_ : ∃ P : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m))
          ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℝ,
        P.PosSemidef ∧ (-dataMinGainLMI u y n N P ζ).PosSemidef), (ζ : ℝ≥0∞) :=
  iInf_minGain_truncL2Op_eq_dataLMI sys hmin
    (isLagUpperBound_stateDim hn ((StateSpaceSystem.isMinimal_iff sys).mp hmin).2) hx hy hPE

/-- **Remark 3 (`l = n` specialization for infinite-horizon maximum gain)**. -/
theorem maxGain_l2Op_eq_dataLMI_stateDim {n m N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hn : 1 ≤ n) (hmin : sys.IsMinimal)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + n + 1)) :
    maxGain (l2Op sys) =
      ⨅ (γ : ℝ≥0) (_ : ∃ P : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m))
          ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℝ,
        P.IsSymm ∧ (-dataMaxGainLMI u y n N P γ).PosSemidef), (γ : ℝ≥0∞) :=
  maxGain_l2Op_eq_dataLMI sys hmin
    (isLagUpperBound_stateDim hn ((StateSpaceSystem.isMinimal_iff sys).mp hmin).2) hx hy hPE

/-- **Remark 3 (`l = n` specialization for infinite-horizon minimum gain)**. -/
theorem minGain_l2Op_eq_dataLMI_stateDim {n m N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hn : 1 ≤ n) (hmin : sys.IsMinimal)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + n + 1)) :
    minGain (l2Op sys) =
      ⨆ (ζ : ℝ≥0) (_ : ∃ P : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m))
          ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℝ,
        P.IsSymm ∧ (-dataMinGainLMI u y n N P ζ).PosSemidef), (ζ : ℝ≥0∞) :=
  minGain_l2Op_eq_dataLMI sys hmin
    (isLagUpperBound_stateDim hn ((StateSpaceSystem.isMinimal_iff sys).mp hmin).2) hx hy hPE

/-- **Remark 3 (`l = n` specialization for `lim_{τ → ∞} SRG(T^τ)`)**. -/
theorem setLimit_linearSRG_truncL2Op_eq_dataLMI_stateDim {n m N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hn : 1 ≤ n) (hmin : sys.IsMinimal)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + n + 1)) :
    setLimit (fun τ ↦ linearSRG (truncL2Op sys (τ + 1))) =
      ⋂ α : ℝ, srgAnnulus α
        (⨆ (ζ : ℝ≥0) (_ : ∃ P : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m))
          ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℝ,
          P.PosSemidef ∧ (-dataMinGainLMI u (fun k ↦ y k - α • u k) n N P ζ).PosSemidef),
          (ζ : ℝ≥0∞))
        (⨅ (γ : ℝ≥0) (_ : ∃ P : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m))
          ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℝ,
          P.PosSemidef ∧ (-dataMaxGainLMI u (fun k ↦ y k - α • u k) n N P γ).PosSemidef),
          (γ : ℝ≥0∞)) :=
  setLimit_linearSRG_truncL2Op_eq_dataLMI sys hmin
    (isLagUpperBound_stateDim hn ((StateSpaceSystem.isMinimal_iff sys).mp hmin).2) hx hy hPE

/-- **Remark 3 (`l = n` specialization for `cl SRG(T)`)**. -/
theorem closure_linearSRG_l2Op_eq_dataLMI_stateDim {n m N : ℕ} (sys : StateSpaceSystem n m)
    {x : ℕ → Fin n → ℝ} {u y : ℕ → Fin m → ℝ} (hn : 1 ≤ n) (hmin : sys.IsMinimal)
    (hx : ∀ k < N, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k)
    (hy : ∀ k < N, y k = sys.C *ᵥ x k + sys.D *ᵥ u k)
    (hPE : IsPersistentlyExciting u N (n + n + 1)) :
    closure (linearSRG (l2Op sys)) =
      ⋂ α : ℝ, srgAnnulus α
        (⨆ (ζ : ℝ≥0) (_ : ∃ P : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m))
          ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℝ,
          P.IsSymm ∧ (-dataMinGainLMI u (fun k ↦ y k - α • u k) n N P ζ).PosSemidef),
          (ζ : ℝ≥0∞))
        (⨅ (γ : ℝ≥0) (_ : ∃ P : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m))
          ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℝ,
          P.IsSymm ∧ (-dataMaxGainLMI u (fun k ↦ y k - α • u k) n N P γ).PosSemidef),
          (γ : ℝ≥0∞)) :=
  closure_linearSRG_l2Op_eq_dataLMI sys hmin
    (isLagUpperBound_stateDim hn ((StateSpaceSystem.isMinimal_iff sys).mp hmin).2) hx hy hPE

end Theorem2AndRemarks

/-! ### Section 5: Joint Non-Vacuity and Sharpness Witness -/

section BenchmarkWitness

/-- Concrete minimal two-state shift system `sys : StateSpaceSystem 2 1` (`y_k = u_{k-2}` from
initial state `x 0 ≠ 0`) and finite trajectory `(x, u, y)` of length `N = 9` with exact lag
`systemLag = 2` and persistency of excitation of order `2 + 2 + 1 = 5`, jointly satisfying all
hypotheses of Theorem 2 and certifying exact data-driven LMI values `1, 0, 1, 1` (with strict
separation `0 < 1` between the `P ⪰ 0` and symmetric-`P` minimum-gain LMIs). -/
theorem exists_dataDrivenSRG_witness :
    ∃ (sys : StateSpaceSystem 2 1) (x : ℕ → Fin 2 → ℝ) (u y : ℕ → Fin 1 → ℝ),
      sys.IsMinimal ∧ x 0 ≠ 0 ∧ systemLag sys.A sys.C = 2 ∧ IsLagUpperBound sys.A sys.C 2 ∧
      (∀ k < 9, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k) ∧
      (∀ k < 9, y k = sys.C *ᵥ x k + sys.D *ᵥ u k) ∧
      IsPersistentlyExciting u 9 (2 + 2 + 1) ∧
      (⨅ (γ : ℝ≥0) (_ : ∃ P : Matrix ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1))
          ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1)) ℝ,
        P.PosSemidef ∧ (-dataMaxGainLMI u y 2 9 P γ).PosSemidef), (γ : ℝ≥0∞)) = 1 ∧
      (⨆ (ζ : ℝ≥0) (_ : ∃ P : Matrix ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1))
          ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1)) ℝ,
        P.PosSemidef ∧ (-dataMinGainLMI u y 2 9 P ζ).PosSemidef), (ζ : ℝ≥0∞)) = 0 ∧
      (⨅ (γ : ℝ≥0) (_ : ∃ P : Matrix ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1))
          ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1)) ℝ,
        P.IsSymm ∧ (-dataMaxGainLMI u y 2 9 P γ).PosSemidef), (γ : ℝ≥0∞)) = 1 ∧
      (⨆ (ζ : ℝ≥0) (_ : ∃ P : Matrix ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1))
          ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1)) ℝ,
        P.IsSymm ∧ (-dataMinGainLMI u y 2 9 P ζ).PosSemidef), (ζ : ℝ≥0∞)) = 1 := by
  let sys : StateSpaceSystem 2 1 :=
    { A := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
      B := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
      C := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
      D := 0 }
  let x₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  let u : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 4 then 1 else 0
  let x : ℕ → Fin 2 → ℝ := stateSeq sys x₀ u
  let y : ℕ → Fin 1 → ℝ := outputSeq sys x₀ u
  have hx0_ne : x 0 ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [x, x₀] at h0
  have hCtrl : Matrix.IsControllable sys.A sys.B := by
    rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Submodule.eq_top_iff']
    intro z
    rw [Fintype.card_fin, Matrix.mem_reachableSubmoduleUpTo_iff_exists_control]
    refine ⟨fun k _ ↦ if k = 0 then z 0 else z 1, ?_⟩
    rw [Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add,
      Finset.sum_range_succ, Finset.sum_range_one]
    ext i; fin_cases i <;> simp [sys, Matrix.mulVec, Matrix.mul_apply, dotProduct]
  have hLag2 : IsLagUpperBound sys.A sys.C 2 := by
    rw [isLagUpperBound_iff]
    refine ⟨by decide, ?_⟩
    have hinj : Function.Injective (observabilityBlockMat sys.A sys.C 2).mulVec := fun x₁ x₂ h ↦ by
      ext i; fin_cases i
      · simpa [sys, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h (0, 0)
      · simpa [sys, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          congrFun h (1, 0)
    exact ((Matrix.rank_eq_card_iff_mulVec_injective _).mpr hinj).trans (Fintype.card_fin 2)
  have hObs : Matrix.IsObservable sys.A sys.C := isObservable_of_isLagUpperBound hLag2
  have hmin : sys.IsMinimal := (StateSpaceSystem.isMinimal_iff sys).mpr ⟨hCtrl, hObs⟩
  have hNotLag1 : ¬ IsLagUpperBound sys.A sys.C 1 := by
    intro h1; obtain ⟨_, hrank⟩ := (isLagUpperBound_iff sys.A sys.C 1).mp h1
    have hinj : Function.Injective (observabilityBlockMat sys.A sys.C 1).mulVec :=
      (Matrix.rank_eq_card_iff_mulVec_injective _).mp (by simpa using hrank)
    have h1 := congrFun (hinj (by
      ext ⟨i, c⟩; fin_cases i; fin_cases c; simp [sys, Matrix.mulVec, dotProduct] :
      (observabilityBlockMat sys.A sys.C 1) *ᵥ (Pi.single 1 (1 : ℝ)) =
        (observabilityBlockMat sys.A sys.C 1) *ᵥ 0)) 1
    simp at h1
  have hSysLag : systemLag sys.A sys.C = 2 := by
    refine le_antisymm (systemLag_le_of_isLagUpperBound hLag2) ?_
    have hpos := pos_systemLag_of_isObservable hObs
    by_contra hlt
    exact hNotLag1 (isLagUpperBound_mono (isLagUpperBound_systemLag hObs) (by omega))
  have hPE : IsPersistentlyExciting u 9 (2 + 2 + 1) := by
    rw [isPersistentlyExciting_iff_vecMul_injective u 9 (2 + 2 + 1) (by omega),
      ← Matrix.coe_vecMulLinear, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv; ext ⟨i, c⟩; fin_cases c
    have hvj := congrFun hv ⟨4 - i.1, by omega⟩
    simp only [Matrix.vecMulLinear_apply, vecMul, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_one, blockHankelMat_apply, u, Pi.zero_apply] at hvj
    rw [Finset.sum_eq_single i] at hvj
    · simpa [show i.1 + (4 - i.1) = 4 by omega] using hvj
    · intro k _ hki; simp [show k.1 + (4 - i.1) ≠ 4 from fun h ↦ hki (Fin.ext (by omega))]
    · exact fun h ↦ False.elim (h (Finset.mem_univ i))
  have hx : ∀ k < 9, x (k + 1) = sys.A *ᵥ x k + sys.B *ᵥ u k := fun k _ ↦ stateSeq_succ sys x₀ u k
  have hy : ∀ k < 9, y k = sys.C *ᵥ x k + sys.D *ᵥ u k := fun k _ ↦ outputSeq_apply sys x₀ u k
  have hMaxLMI_one : (-maxGainLMI sys 1 1).PosSemidef :=
    (neg_symm_posSemidef_iff (maxGainLMI_isSymm Matrix.isSymm_one 1)).mpr fun v ↦ by
      rw [← Sum.elim_comp_inl_inr v, quadForm_maxGainLMI_eq]
      simp [sys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
  have hMinLMI_neg_one : (-minGainLMI sys (-1) 1).PosSemidef :=
    (neg_symm_posSemidef_iff (minGainLMI_isSymm Matrix.isSymm_one.neg 1)).mpr fun v ↦ by
      rw [← Sum.elim_comp_inl_inr v, quadForm_minGainLMI_eq]
      simp [sys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
  have htrunc_le : (⨆ τ : ℕ, maxGain (truncL2Op sys (τ + 1))) ≤ 1 :=
    (iSup_maxGain_truncL2Op_eq sys hmin).symm ▸
      iInf₂_le (1 : ℝ≥0) ⟨1, Matrix.PosSemidef.one, by simpa using hMaxLMI_one⟩
  let g : ℕ → Fin 1 → ℂ := fun k ↦ if k < 1 then (fun _ ↦ 1) else 0
  have hg_sum : Summable (fun k : ℕ ↦ ∑ i : Fin 1, ‖g k i‖ ^ 2) :=
    summable_trunc_vec (τ := 1) (fun _ _ ↦ (1 : ℂ))
  have htrunc_ge : (1 : ℝ≥0∞) ≤ ⨆ τ : ℕ, maxGain (truncL2Op sys (τ + 1)) := by
    refine le_trans ?_ (le_iSup (fun τ ↦ maxGain (truncL2Op sys (τ + 1))) 2)
    have hg_mem : l2SeqOfVec g hg_sum ∈ TruncatedL2Seqℂ 1 3 := by
      rw [mem_truncatedL2Seqℂ_iff]; intro k hk; ext i; simp [g, show k ≠ 0 by omega]
    let uℂ : (truncL2Op sys 3).domain := ⟨l2SeqOfVec g hg_sum, hg_mem⟩
    have hu_norm : ‖(uℂ : L2Seqℂ 1)‖ = 1 := by
      have hsq := norm_sq_truncatedL2Seq_eq 3 (⟨uℂ.1, hg_mem⟩ : TruncatedL2Seqℂ 1 3)
      rw [← Submodule.norm_coe ⟨uℂ.1, hg_mem⟩, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at hsq
      nlinarith [norm_nonneg (uℂ : L2Seqℂ 1), show ‖(uℂ : L2Seqℂ 1)‖ ^ 2 = 1 by
        simpa [uℂ, g, l2SeqToVec_apply] using hsq]
    have hy_norm : ‖truncL2Op sys 3 uℂ‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_truncL2Op_apply,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [sys, uℂ, g, Matrix.mulVec, Matrix.mul_apply, dotProduct]
    simpa [hu_norm, hy_norm] using
      le_maxGain (by rw [← norm_ne_zero_iff, hu_norm]; exact one_ne_zero : (uℂ : L2Seqℂ 1) ≠ 0)
  have htrunc_min : (⨅ τ : ℕ, minGain (truncL2Op sys (τ + 1))) = 0 := by
    refine le_antisymm ((iInf_le _ 0).trans ?_) bot_le
    have hg_mem : l2SeqOfVec g hg_sum ∈ TruncatedL2Seqℂ 1 1 := by
      rw [mem_truncatedL2Seqℂ_iff]; intro k hk; ext i; simp [g, show k ≠ 0 by omega]
    let uℂ : (truncL2Op sys 1).domain := ⟨l2SeqOfVec g hg_sum, hg_mem⟩
    have hu_norm : ‖(uℂ : L2Seqℂ 1)‖ = 1 := by
      have hsq := norm_sq_truncatedL2Seq_eq 1 (⟨uℂ.1, hg_mem⟩ : TruncatedL2Seqℂ 1 1)
      rw [← Submodule.norm_coe ⟨uℂ.1, hg_mem⟩, Finset.sum_range_one] at hsq
      nlinarith [norm_nonneg (uℂ : L2Seqℂ 1), show ‖(uℂ : L2Seqℂ 1)‖ ^ 2 = 1 by
        simpa [uℂ, g, l2SeqToVec_apply] using hsq]
    have hy_norm : ‖truncL2Op sys 1 uℂ‖ = 0 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) le_rfl, zero_pow two_ne_zero, norm_sq_truncL2Op_apply]
      simp [sys]
    simpa [hu_norm, hy_norm] using minGain_le (u := uℂ)
      (by rw [← norm_ne_zero_iff, hu_norm]; exact one_ne_zero)
  have hl2_max_le : maxGain (l2Op sys) ≤ 1 :=
    (maxGain_l2Op_eq sys hmin).symm ▸
      iInf₂_le (1 : ℝ≥0) ⟨1, Matrix.isSymm_one, by simpa using hMaxLMI_one⟩
  have hl2_min_ge : (1 : ℝ≥0∞) ≤ minGain (l2Op sys) :=
    (minGain_l2Op_eq sys hmin).symm ▸ le_iSup₂ (f := fun (ζ : ℝ≥0)
      (_ : ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.IsSymm ∧ (-minGainLMI sys P ζ).PosSemidef) ↦
        (ζ : ℝ≥0∞)) (1 : ℝ≥0) ⟨-1, Matrix.isSymm_one.neg, by simpa using hMinLMI_neg_one⟩
  have hl2_min_le_max : minGain (l2Op sys) ≤ maxGain (l2Op sys) := by
    have hl2_ne_bot : (l2Op sys).domain ≠ ⊥ := fun hbot ↦
      not_finiteDimensional_l2Op_domain sys (by decide) (by rw [hbot]; infer_instance)
    obtain ⟨u₀, hu₀⟩ := exists_unit_mem_of_ne_bot hl2_ne_bot
    exact (minGain_le (by rw [← norm_ne_zero_iff, hu₀]; exact one_ne_zero)).trans
      (le_maxGain (by rw [← norm_ne_zero_iff, hu₀]; exact one_ne_zero))
  refine ⟨sys, x, u, y, hmin, hx0_ne, hSysLag, hLag2, hx, hy, hPE, ?_, ?_, ?_, ?_⟩
  · rw [← iSup_maxGain_truncL2Op_eq_dataLMI sys hmin hLag2 hx hy hPE]
    exact le_antisymm htrunc_le htrunc_ge
  · rw [← iInf_minGain_truncL2Op_eq_dataLMI sys hmin hLag2 hx hy hPE]; exact htrunc_min
  · rw [← maxGain_l2Op_eq_dataLMI sys hmin hLag2 hx hy hPE]
    exact le_antisymm hl2_max_le (hl2_min_ge.trans hl2_min_le_max)
  · rw [← minGain_l2Op_eq_dataLMI sys hmin hLag2 hx hy hPE]
    exact le_antisymm (hl2_min_le_max.trans hl2_max_le) hl2_min_ge
end BenchmarkWitness
end Papers.arxiv_2603_05239

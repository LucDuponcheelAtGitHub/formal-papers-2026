module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Ghaemi-Dizicheh, Shahram Dehdashti,
   Janis Nötzel, "Transport in spinful non-Hermitian gauge lattices", arXiv:2610.40317 (v2),
   https://arxiv.org/abs/2610.40317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2610_40317.AbelianSpectra
public import Papers.arxiv_2610_40317.SpinfulAlgebra
public import Papers.arxiv_2610_40317.SpinfulModel
public import Papers.arxiv_2610_40317.TransferFramework

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Analytical Abelian Transport Equations and Spin-Resolved Boundary Conditions

Sec. II--III active-channel bridge, Sec. IV finite-length transfer matrices, and Sec. IV.A of
`arXiv:2610.40317v2` (`V3.tex` L1991--2168, 2458--2465, 2608--2624, 2728--2860):
`leftLeadTransfer`, `rightLeadTransfer`, `spinfulTransportTransfer`, `spinfulModalTransfer`,
`abelianTransportTransfer`, `modalTransfer1x1`, `abelianFPlus`--`abelianTRL`).
-/

public section
namespace Papers.arxiv_2610_40317
open Matrix Complex Polynomial
open scoped ComplexConjugate

/-! ### Section II--III active-channel bridge -/
/-- Empty inactive-subspace basis `Y : Matrix (Fin 2 ⊕ Fin 2) Empty ℂ` for the spinful model. -/
def spinfulInactiveY : Matrix (Fin 2 ⊕ Fin 2) Empty ℂ := 0
/-- Definitional equation for `spinfulInactiveY`. -/
theorem spinfulInactiveY_def : spinfulInactiveY = 0 := by unfold spinfulInactiveY; rfl
/-- Constant bases `(basisV₀, basisW₀, spinfulInactiveY)` satisfy `ActiveChannelDecomp`. -/
theorem spinful_activeChannelDecomp : ActiveChannelDecomp basisV₀ basisW₀ spinfulInactiveY :=
  ⟨basisV₀_conjTranspose_mul_self, basisW₀_conjTranspose_mul_self, by ext i; exact i.elim,
    basisV₀_conjTranspose_mul_basisW₀, by ext _ j; exact j.elim, by ext _ j; exact j.elim, by
    rw [spinfulInactiveY_def]; simp [basisV₀_proj_add_basisW₀_proj]⟩
/-- Bridge between Sec. II `reducedTransfer` and Sec. III `spinfulSupercellTransfer`. -/
theorem spinfulSupercellTransfer_eq_reducedTransfer (E : ℂ) (Vprev Vcurr : Matrix (Fin 2) (Fin 2) ℂ)
    (t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) :
    spinfulSupercellTransfer E Vprev Vcurr t₁ μ θ t₂ ν φ = reducedTransfer basisV₀ basisW₀
      spinfulInactiveY (E • 1 - spinfulK Vprev Vcurr t₁ μ θ t₂ ν φ) (hopL t₁ μ θ)
      (hopR t₂ ν φ) := by
  rw [reducedTransfer_noInactive_eq spinful_activeChannelDecomp, spinfulSupercellTransfer_def]
  simp only [projBlock_def]

/-! ### Finite-length spinful transport transfer matrix -/
/-- Left-interface spinful transfer matrix `T₁(E)` coupling site `1` to the left lead (`w I₂`). -/
noncomputable def leftLeadTransfer (E t₁ : ℂ) (μ : SpinAxis) (θ w : ℂ)
    (V : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks ((hopL t₁ μ θ)⁻¹ * (E • 1 - V)) (-(w • (hopL t₁ μ θ)⁻¹)) 1 0
/-- Definitional equation for `leftLeadTransfer`. -/
theorem leftLeadTransfer_def (E t₁ : ℂ) (μ : SpinAxis) (θ w : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    leftLeadTransfer E t₁ μ θ w V = fromBlocks ((hopL t₁ μ θ)⁻¹ * (E • 1 - V))
      (-(w • (hopL t₁ μ θ)⁻¹)) 1 0 := by unfold leftLeadTransfer; rfl
/-- Right-interface transfer matrix `T_N(E)` coupling site `N` to the right lead (`w I₂`). -/
noncomputable def rightLeadTransfer (E t₂ : ℂ) (ν : SpinAxis) (φ w : ℂ)
    (V : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks (w⁻¹ • (E • 1 - V)) (-(w⁻¹ • hopR t₂ ν φ)) 1 0
/-- Definitional equation for `rightLeadTransfer`. -/
theorem rightLeadTransfer_def (E t₂ : ℂ) (ν : SpinAxis) (φ w : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    rightLeadTransfer E t₂ ν φ w V =
      fromBlocks (w⁻¹ • (E • 1 - V)) (-(w⁻¹ • hopR t₂ ν φ)) 1 0 := by unfold rightLeadTransfer; rfl
/-- `leftLeadTransfer` equals `oneSiteTransfer` with right hopping `w • 1 = hopR w ν 0`. -/
theorem leftLeadTransfer_eq_oneSiteTransfer (E t₁ : ℂ) (μ : SpinAxis) (θ w : ℂ) (ν : SpinAxis)
    (V : Matrix (Fin 2) (Fin 2) ℂ) :
    leftLeadTransfer E t₁ μ θ w V = oneSiteTransfer E t₁ μ θ w ν 0 V := by
  rw [leftLeadTransfer_def, oneSiteTransfer_eq, hopR_eq, gaugeMatrix_zero,
    Matrix.mul_smul, Matrix.mul_one]
/-- `rightLeadTransfer` equals `oneSiteTransfer` with left hopping `w • 1 = hopL w μ 0`. -/
theorem rightLeadTransfer_eq_oneSiteTransfer (E t₂ : ℂ) (ν : SpinAxis) (φ w : ℂ) (μ : SpinAxis)
    (V : Matrix (Fin 2) (Fin 2) ℂ) :
    rightLeadTransfer E t₂ ν φ w V = oneSiteTransfer E w μ 0 t₂ ν φ V := by
  rw [rightLeadTransfer_def, oneSiteTransfer_eq, hopL_inv, neg_zero, gaugeMatrix_zero,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul]
/-- Determinant of `leftLeadTransfer`. -/
@[simp] theorem det_leftLeadTransfer (E t₁ : ℂ) (μ : SpinAxis) (θ w : ℂ)
    (V : Matrix (Fin 2) (Fin 2) ℂ) : (leftLeadTransfer E t₁ μ θ w V).det = (w / t₁) ^ 2 := by
  rw [leftLeadTransfer_eq_oneSiteTransfer _ _ _ _ _ μ, det_oneSiteTransfer]
/-- Determinant of `rightLeadTransfer`. -/
@[simp] theorem det_rightLeadTransfer (E t₂ : ℂ) (ν : SpinAxis) (φ w : ℂ)
    (V : Matrix (Fin 2) (Fin 2) ℂ) : (rightLeadTransfer E t₂ ν φ w V).det = (t₂ / w) ^ 2 := by
  rw [rightLeadTransfer_eq_oneSiteTransfer _ _ _ _ _ ν, det_oneSiteTransfer]
/-- Equivalence between the site-1 boundary recursion and `leftLeadTransfer`. -/
theorem leftLeadTransfer_mulVec_iff (E : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0) (μ : SpinAxis) (θ w : ℂ)
    (V : Matrix (Fin 2) (Fin 2) ℂ) (ψprev ψcurr ψnext : Fin 2 → ℂ) :
    E • ψcurr = V *ᵥ ψcurr + hopL t₁ μ θ *ᵥ ψnext + w • ψprev ↔
      Sum.elim ψnext ψcurr = leftLeadTransfer E t₁ μ θ w V *ᵥ Sum.elim ψcurr ψprev := by
  rw [leftLeadTransfer_eq_oneSiteTransfer _ _ _ _ _ μ, ← oneSiteTransfer_mulVec_iff E ht₁ μ θ w μ
    0 V ψprev ψcurr ψnext, hopR_eq, gaugeMatrix_zero, Matrix.smul_mulVec, Matrix.one_mulVec]
/-- Equivalence between the site-`N` boundary recursion and `rightLeadTransfer`. -/
theorem rightLeadTransfer_mulVec_iff (E t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) {w : ℂ} (hw : w ≠ 0)
    (V : Matrix (Fin 2) (Fin 2) ℂ) (ψprev ψcurr ψnext : Fin 2 → ℂ) :
    E • ψcurr = V *ᵥ ψcurr + w • ψnext + hopR t₂ ν φ *ᵥ ψprev ↔
      Sum.elim ψnext ψcurr = rightLeadTransfer E t₂ ν φ w V *ᵥ Sum.elim ψcurr ψprev := by
  rw [rightLeadTransfer_eq_oneSiteTransfer _ _ _ _ _ ν, ← oneSiteTransfer_mulVec_iff E hw ν 0 t₂ ν
    φ V ψprev ψcurr ψnext, hopL_eq, gaugeMatrix_zero, Matrix.smul_mulVec, Matrix.one_mulVec]
/-- Total real-space spinful transfer matrix `M_N(E) = T_N(E) T^{N-2}(E) T₁(E)` (`2 ≤ N`). -/
noncomputable def spinfulTransportTransfer (N : ℕ) (E t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ)
    (ν : SpinAxis) (φ w : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  rightLeadTransfer E t₂ ν φ w V * oneSiteTransfer E t₁ μ θ t₂ ν φ V ^ (N - 2) *
    leftLeadTransfer E t₁ μ θ w V
/-- Definitional equation for `spinfulTransportTransfer`. -/
theorem spinfulTransportTransfer_def (N : ℕ) (E t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis)
    (φ w : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) : spinfulTransportTransfer N E t₁ μ θ t₂ ν φ w V =
      rightLeadTransfer E t₂ ν φ w V * oneSiteTransfer E t₁ μ θ t₂ ν φ V ^ (N - 2) *
        leftLeadTransfer E t₁ μ θ w V := by unfold spinfulTransportTransfer; rfl
/-- Determinant of `spinfulTransportTransfer` equals `(t₂ / t₁)^(2 (N - 1))` (`w ≠ 0, 2 ≤ N`). -/
theorem det_spinfulTransportTransfer (N : ℕ) (E t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis)
    (φ : ℂ) {w : ℂ} (hw : w ≠ 0) (V : Matrix (Fin 2) (Fin 2) ℂ) (hN : 2 ≤ N) :
    (spinfulTransportTransfer N E t₁ μ θ t₂ ν φ w V).det = (t₂ / t₁) ^ (2 * (N - 1)) := by
  rw [spinfulTransportTransfer_def, det_mul, det_mul, det_pow, det_rightLeadTransfer,
    det_oneSiteTransfer, det_leftLeadTransfer]
  by_cases ht₁ : t₁ = 0
  · subst ht₁; simp [show N - 1 ≠ 0 by omega]
  · rw [mul_right_comm, show (t₂ / w) ^ 2 * (w / t₁) ^ 2 = (t₂ / t₁) ^ 2 by field_simp [hw, ht₁],
      mul_comm, ← pow_succ, show N - 2 + 1 = N - 1 by omega, ← pow_mul]
/-- Chain solution `ψ : ℕ → Fin 2 → ℂ` on sites `1..N` satisfies `Φ_{N+1} = M_N(E) Φ₁`. -/
theorem spinfulTransportTransfer_mulVec_of_chain {N : ℕ} (hN : 2 ≤ N) (E : ℂ) {t₁ : ℂ}
    (ht₁ : t₁ ≠ 0) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) {w : ℂ} (hw : w ≠ 0)
    (V : Matrix (Fin 2) (Fin 2) ℂ) (ψ : ℕ → Fin 2 → ℂ)
    (h1 : E • ψ 1 = V *ᵥ ψ 1 + hopL t₁ μ θ *ᵥ ψ 2 + w • ψ 0) (hbulk : ∀ k < N - 2,
      E • ψ (k + 2) = V *ᵥ ψ (k + 2) + hopL t₁ μ θ *ᵥ ψ (k + 3) + hopR t₂ ν φ *ᵥ ψ (k + 1))
    (hright : E • ψ N = V *ᵥ ψ N + w • ψ (N + 1) + hopR t₂ ν φ *ᵥ ψ (N - 1)) :
    Sum.elim (ψ (N + 1)) (ψ N) =
      spinfulTransportTransfer N E t₁ μ θ t₂ ν φ w V *ᵥ Sum.elim (ψ 1) (ψ 0) := by
  have hmid : ∀ m ≤ N - 2, (oneSiteTransfer E t₁ μ θ t₂ ν φ V ^ m) *ᵥ Sum.elim (ψ 2) (ψ 1) =
      Sum.elim (ψ (m + 2)) (ψ (m + 1)) := fun m hm => by induction m with
    | zero => simp | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega),
        ← (oneSiteTransfer_mulVec_iff E ht₁ μ θ t₂ ν φ V _ _ _).mp (hbulk k (by omega))]
  rw [spinfulTransportTransfer_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← (leftLeadTransfer_mulVec_iff E ht₁ μ θ w V _ _ _).mp h1, hmid (N - 2) le_rfl,
    show N - 2 + 2 = N by omega, show N - 2 + 1 = N - 1 by omega,
    ← (rightLeadTransfer_mulVec_iff E t₂ ν φ hw V _ _ _).mp hright]
/-- Propagating-wave transfer matrix `ℳ_N(E) = Q⁻¹ M_N(E) Q` of the `N`-site spinful chain. -/
noncomputable def spinfulModalTransfer (N : ℕ) (E t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis)
    (φ w : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  modalTransfer (spinfulTransportTransfer N E t₁ μ θ t₂ ν φ w V)
/-- Definitional equation for `spinfulModalTransfer`. -/
theorem spinfulModalTransfer_def (N : ℕ) (E t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis)
    (φ w : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) : spinfulModalTransfer N E t₁ μ θ t₂ ν φ w V =
      modalTransfer (spinfulTransportTransfer N E t₁ μ θ t₂ ν φ w V) := by
  unfold spinfulModalTransfer; rfl
/-- Determinant of `spinfulModalTransfer` equals `(t₂ / t₁)^(2 (N - 1))` (`w ≠ 0, 2 ≤ N`). -/
theorem det_spinfulModalTransfer (N : ℕ) (E t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis)
    (φ : ℂ) {w : ℂ} (hw : w ≠ 0) (V : Matrix (Fin 2) (Fin 2) ℂ) (hN : 2 ≤ N) :
    (spinfulModalTransfer N E t₁ μ θ t₂ ν φ w V).det = (t₂ / t₁) ^ (2 * (N - 1)) := by
  rw [spinfulModalTransfer_def, modalTransfer_def, det_mul, det_mul, mul_right_comm, ← det_mul,
    modalBasisQInv_mul_modalBasisQ, det_one, one_mul, det_spinfulTransportTransfer N E t₁ μ θ t₂ ν φ
    hw V hN]

/-! ### Abelian transport decoupling and `1×1`-channel modal transformation -/
/-- Scalar left-interface transfer matrix `T_{1,s}(E)` for spin sector `s`. -/
noncomputable def abelianLeftLead (E a w V : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(E - V) / a, -(w / a)], ![1, 0]]
/-- Definitional equation for `abelianLeftLead`. -/
theorem abelianLeftLead_def (E a w V : ℂ) : abelianLeftLead E a w V =
    Matrix.of ![![(E - V) / a, -(w / a)], ![1, 0]] := by unfold abelianLeftLead; rfl
/-- Identification `abelianLeftLead E a w V = abelianSectorTransfer E a w V`. -/
theorem abelianLeftLead_eq_abelianSectorTransfer (E a w V : ℂ) : abelianLeftLead E a w V =
    abelianSectorTransfer E a w V := by rw [abelianLeftLead_def, abelianSectorTransfer_def]
/-- Determinant of `abelianLeftLead`. -/
@[simp] theorem det_abelianLeftLead (E a w V : ℂ) : (abelianLeftLead E a w V).det = w / a := by
  rw [abelianLeftLead_eq_abelianSectorTransfer, det_abelianSectorTransfer]
/-- Scalar right-interface transfer matrix `T_{N,s}(E)` for spin sector `s`. -/
noncomputable def abelianRightLead (E b w V : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(E - V) / w, -(b / w)], ![1, 0]]
/-- Definitional equation for `abelianRightLead`. -/
theorem abelianRightLead_def (E b w V : ℂ) : abelianRightLead E b w V =
    Matrix.of ![![(E - V) / w, -(b / w)], ![1, 0]] := by unfold abelianRightLead; rfl
/-- Identification `abelianRightLead E b w V = abelianSectorTransfer E w b V`. -/
theorem abelianRightLead_eq_abelianSectorTransfer (E b w V : ℂ) : abelianRightLead E b w V =
    abelianSectorTransfer E w b V := by rw [abelianRightLead_def, abelianSectorTransfer_def]
/-- Determinant of `abelianRightLead`. -/
@[simp] theorem det_abelianRightLead (E b w V : ℂ) : (abelianRightLead E b w V).det = b / w := by
  rw [abelianRightLead_eq_abelianSectorTransfer, det_abelianSectorTransfer]
/-- Scalar finite-length real-space transfer matrix `M_s(E) = T_{N,s} T_s^{N-2} T_{1,s}`. -/
noncomputable def abelianTransportTransfer (N : ℕ) (E a b w V : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  abelianRightLead E b w V * abelianSectorTransfer E a b V ^ (N - 2) * abelianLeftLead E a w V
/-- Definitional equation for `abelianTransportTransfer`. -/
theorem abelianTransportTransfer_def (N : ℕ) (E a b w V : ℂ) : abelianTransportTransfer N E a b w V
    = abelianRightLead E b w V * abelianSectorTransfer E a b V ^ (N - 2) * abelianLeftLead E a w V
  := by unfold abelianTransportTransfer; rfl
/-- Single-channel propagating-wave basis matrix `Q₁ = !![i, 1; 1, i]`. -/
noncomputable def modalBasisQ1x1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![I, 1], ![1, I]]
/-- Definitional equation for `modalBasisQ1x1`. -/
theorem modalBasisQ1x1_def : modalBasisQ1x1 = Matrix.of ![![I, 1], ![1, I]] := by
  unfold modalBasisQ1x1; rfl
/-- Inverse single-channel propagating-wave basis matrix `Q₁⁻¹ = (1/2) !![-i, 1; 1, -i]`. -/
noncomputable def modalBasisQ1x1Inv : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • Matrix.of ![![-I, 1], ![1, -I]]
/-- Definitional equation for `modalBasisQ1x1Inv`. -/
theorem modalBasisQ1x1Inv_def : modalBasisQ1x1Inv =
    (1 / 2 : ℂ) • Matrix.of ![![-I, 1], ![1, -I]] := by unfold modalBasisQ1x1Inv; rfl
/-- Right-inverse identity `Q₁ Q₁⁻¹ = 1`. -/
@[simp] theorem modalBasisQ1x1_mul_inv : modalBasisQ1x1 * modalBasisQ1x1Inv = 1 := by
  rw [modalBasisQ1x1_def, modalBasisQ1x1Inv_def, Matrix.mul_smul]; ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num
/-- Left-inverse identity `Q₁⁻¹ Q₁ = 1`. -/
@[simp] theorem modalBasisQ1x1Inv_mul : modalBasisQ1x1Inv * modalBasisQ1x1 = 1 := by
  rw [modalBasisQ1x1_def, modalBasisQ1x1Inv_def, Matrix.smul_mul]; ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num
/-- Single-channel modal transfer matrix `ℳ_s = Q₁⁻¹ M_s Q₁` on `Fin 2`. -/
noncomputable def modalTransfer1x1 (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  modalBasisQ1x1Inv * M * modalBasisQ1x1
/-- Definitional equation for `modalTransfer1x1`. -/
theorem modalTransfer1x1_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    modalTransfer1x1 M = modalBasisQ1x1Inv * M * modalBasisQ1x1 := by unfold modalTransfer1x1; rfl
/-- Determinant invariance `det (modalTransfer1x1 M) = det M`. -/
@[simp] theorem det_modalTransfer1x1 (M : Matrix (Fin 2) (Fin 2) ℂ) : (modalTransfer1x1 M).det
    = M.det := by rw [modalTransfer1x1_def, det_mul, det_mul, mul_right_comm, ← det_mul,
  modalBasisQ1x1Inv_mul, det_one, one_mul]
/-- `modalTransfer1x1` matches `TransferFramework.modalTransfer` at `ρ = 1`. -/
theorem modalTransfer1x1_eq_modalTransfer (M : Matrix (Fin 2) (Fin 2) ℂ) :
    modalTransfer1x1 M = Matrix.reindex (finSumFinEquiv (m := 1) (n := 1))
      (finSumFinEquiv (m := 1) (n := 1)) (modalTransfer (Matrix.reindex
        (finSumFinEquiv (m := 1) (n := 1)).symm (finSumFinEquiv (m := 1) (n := 1)).symm M)) := by
  set e := finSumFinEquiv (m := 1) (n := 1)
  rw [modalTransfer1x1_def, modalTransfer_fromBlocks, modalBasisQ1x1_def, modalBasisQ1x1Inv_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.mul_apply,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two, show e (Sum.inl 0) = 0 from rfl,
    show e (Sum.inr 0) = 1 from rfl, show e.symm 0 = Sum.inl 0 from rfl,
    show e.symm 1 = Sum.inr 0 from rfl] <;> ring_nf <;> simp only [I_sq] <;> ring
/-- Unitary decoupling of `leftLeadTransfer` into `abelianLeftLead` on each spin sector. -/
theorem leftLeadTransfer_abelian_decoupling (E t₁ : ℂ) (μ : SpinAxis) (θ w : ℂ)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hcomm : Commute V (pauliMat μ)) :
    (abelianDecouplingUnitary μ)ᴴ * leftLeadTransfer E t₁ μ θ w V * abelianDecouplingUnitary μ =
      fromBlocks (abelianLeftLead E (abelianCoeffA t₁ θ true) w (spinSectorVal μ V true)) 0 0
        (abelianLeftLead E (abelianCoeffA t₁ θ false) w (spinSectorVal μ V false)) := by
  rw [leftLeadTransfer_eq_oneSiteTransfer _ _ _ _ _ μ, oneSiteTransfer_abelian_decoupling E t₁ μ θ
    w 0 hcomm]; simp [abelianCoeffB_def, abelianLeftLead_eq_abelianSectorTransfer]
/-- Unitary decoupling of `rightLeadTransfer` into `abelianRightLead` on each spin sector. -/
theorem rightLeadTransfer_abelian_decoupling (E t₂ : ℂ) (μ : SpinAxis) (φ w : ℂ)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hcomm : Commute V (pauliMat μ)) :
    (abelianDecouplingUnitary μ)ᴴ * rightLeadTransfer E t₂ μ φ w V * abelianDecouplingUnitary μ =
      fromBlocks (abelianRightLead E (abelianCoeffB t₂ φ true) w (spinSectorVal μ V true)) 0 0
        (abelianRightLead E (abelianCoeffB t₂ φ false) w (spinSectorVal μ V false)) := by
  rw [rightLeadTransfer_eq_oneSiteTransfer _ _ _ _ _ μ, oneSiteTransfer_abelian_decoupling E w μ 0
    t₂ φ hcomm]; simp [abelianCoeffA_def, abelianRightLead_eq_abelianSectorTransfer]
private theorem spinSectorSwap_inv' : spinSectorSwap⁻¹ = spinSectorSwap := by
  ext x; rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  rcases x with i | i <;> fin_cases i <;> simp [spinSectorSwap_def]
private theorem permMatrix_conj_fromBlocks_diag' (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    spinSectorSwap.permMatrix ℂ * fromBlocks A 0 0 B * (spinSectorSwap.permMatrix ℂ)ᴴ =
      fromBlocks (diagonal ![A 0 0, B 0 0]) (diagonal ![A 0 1, B 0 1])
        (diagonal ![A 1 0, B 1 0]) (diagonal ![A 1 1, B 1 1]) := by
  rw [conjTranspose_permMatrix, spinSectorSwap_inv']; ext (x | x) (y | y) <;> fin_cases x <;>
    fin_cases y <;> simp [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, spinSectorSwap_def]
private theorem abelianDecouplingUnitary_mul_conj (μ : SpinAxis) :
    abelianDecouplingUnitary μ * (abelianDecouplingUnitary μ)ᴴ = 1 := by
  simpa [mem_unitaryGroup_iff, star_eq_conjTranspose] using
    abelianDecouplingUnitary_mem_unitaryGroup μ
private theorem unitary_conj_mul3 {n : Type*} [Fintype n] [DecidableEq n] {U A B C : Matrix n n ℂ}
    (hU : U * Uᴴ = 1) : Uᴴ * (A * B * C) * U = (Uᴴ * A * U) * (Uᴴ * B * U) * (Uᴴ * C * U) := by
  symm; simp only [Matrix.mul_assoc]; simp only [← Matrix.mul_assoc U, hU, Matrix.one_mul]
private theorem abelianDecouplingUnitary_conj_fromBlocks_scalar (μ : SpinAxis) (a b : ℂ) :
    (abelianDecouplingUnitary μ)ᴴ * fromBlocks (a • 1) (b • 1) (b • 1) (a • 1) *
        abelianDecouplingUnitary μ =
      fromBlocks (Matrix.of ![![a, b], ![b, a]]) 0 0 (Matrix.of ![![a, b], ![b, a]]) := by
  have hU₂ : (fromBlocks (spinDiagUnitary μ) 0 0 (spinDiagUnitary μ))ᴴ * (fromBlocks (a • 1)
      (b • 1) (b • 1) (a • 1) * fromBlocks (spinDiagUnitary μ) 0 0 (spinDiagUnitary μ)) =
      fromBlocks (a • 1) (b • 1) (b • 1) (a • 1) := by
    rw [← Matrix.mul_assoc]; simp [fromBlocks_conjTranspose, fromBlocks_multiply]
  simp only [abelianDecouplingUnitary_def, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (fromBlocks (a • 1) _ _ _), ← Matrix.mul_assoc _ (_ * fromBlocks _ 0 0 _),
    hU₂, conjTranspose_permMatrix, spinSectorSwap_inv']
  ext (x | x) (y | y) <;> fin_cases x <;> fin_cases y <;> simp [Matrix.mul_apply,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, spinSectorSwap_def]
section
variable (N : ℕ) (E t₁ : ℂ) (μ : SpinAxis) (θ t₂ φ w : ℂ) {V : Matrix (Fin 2) (Fin 2) ℂ}
  (hcomm : Commute V (pauliMat μ))
include hcomm
/-- Unitary block diagonalization of `spinfulTransportTransfer` in the Abelian limit. -/
theorem abelianTransportTransfer_decoupling : (abelianDecouplingUnitary μ)ᴴ *
    spinfulTransportTransfer N E t₁ μ θ t₂ μ φ w V * abelianDecouplingUnitary μ =
      fromBlocks (abelianTransportTransfer N E (abelianCoeffA t₁ θ true) (abelianCoeffB t₂ φ true) w
          (spinSectorVal μ V true)) 0 0
        (abelianTransportTransfer N E (abelianCoeffA t₁ θ false) (abelianCoeffB t₂ φ false) w
          (spinSectorVal μ V false)) := by
  set U := abelianDecouplingUnitary μ; have hU2 := abelianDecouplingUnitary_mul_conj μ
  have hpow : ∀ M k, Uᴴ * M ^ k * U = (Uᴴ * M * U) ^ k := fun M k => by induction k with
    | zero => simpa [U, mem_unitaryGroup_iff', star_eq_conjTranspose] using
        abelianDecouplingUnitary_mem_unitaryGroup μ
    | succ k ih => rw [pow_succ, pow_succ, ← ih]; simp only [Matrix.mul_assoc]
                   rw [← Matrix.mul_assoc U, hU2, Matrix.one_mul]
  have hblk : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, ∀ k : ℕ, fromBlocks A 0 0 B ^ k =
      fromBlocks (A ^ k) 0 0 (B ^ k) := fun A B k => by induction k with
    | zero => simp [← fromBlocks_one] | succ k ih => simp [pow_succ, ih, fromBlocks_multiply]
  rw [spinfulTransportTransfer_def, unitary_conj_mul3 hU2,
    rightLeadTransfer_abelian_decoupling E t₂ μ φ w hcomm, hpow,
    oneSiteTransfer_abelian_decoupling E t₁ μ θ t₂ φ hcomm, hblk,
    leftLeadTransfer_abelian_decoupling E t₁ μ θ w hcomm, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, zero_mul, add_zero, zero_add, abelianTransportTransfer_def]
/-- Unitary block diagonalization of `spinfulModalTransfer` in the Abelian limit. -/
theorem spinfulModalTransfer_decoupling : (abelianDecouplingUnitary μ)ᴴ *
    spinfulModalTransfer N E t₁ μ θ t₂ μ φ w V * abelianDecouplingUnitary μ =
      fromBlocks (modalTransfer1x1 (abelianTransportTransfer N E (abelianCoeffA t₁ θ true)
          (abelianCoeffB t₂ φ true) w (spinSectorVal μ V true))) 0 0
        (modalTransfer1x1 (abelianTransportTransfer N E (abelianCoeffA t₁ θ false)
          (abelianCoeffB t₂ φ false) w (spinSectorVal μ V false))) := by
  have hQ : (abelianDecouplingUnitary μ)ᴴ * modalBasisQ (Fin 2) * abelianDecouplingUnitary μ =
      fromBlocks modalBasisQ1x1 0 0 modalBasisQ1x1 := by rw [modalBasisQ_def]; simpa
    [modalBasisQ1x1_def] using abelianDecouplingUnitary_conj_fromBlocks_scalar μ I 1
  have hQI : (abelianDecouplingUnitary μ)ᴴ * modalBasisQInv (Fin 2) * abelianDecouplingUnitary μ =
      fromBlocks modalBasisQ1x1Inv 0 0 modalBasisQ1x1Inv := by
    rw [modalBasisQInv_def, Matrix.mul_smul, Matrix.smul_mul, modalBasisQ1x1Inv_def]
    simpa [fromBlocks_smul] using congrArg ((1 / 2 : ℂ) • ·)
      (abelianDecouplingUnitary_conj_fromBlocks_scalar μ (-I) 1)
  rw [spinfulModalTransfer_def, modalTransfer_def, unitary_conj_mul3
    (abelianDecouplingUnitary_mul_conj μ), hQI, hQ, abelianTransportTransfer_decoupling N E t₁ μ θ
    t₂ φ w hcomm, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, zero_mul, add_zero, zero_add, modalTransfer1x1_def]
/-- `2 × 2` blocks of `spinfulModalTransfer` diagonalized by `spinDiagUnitary μ`. -/
theorem modalBlocks_spinfulModalTransfer_abelian :
    let ℳ := spinfulModalTransfer N E t₁ μ θ t₂ μ φ w V; let U := spinDiagUnitary μ
    let ℳp := modalTransfer1x1 (abelianTransportTransfer N E (abelianCoeffA t₁ θ true)
      (abelianCoeffB t₂ φ true) w (spinSectorVal μ V true))
    let ℳm := modalTransfer1x1 (abelianTransportTransfer N E (abelianCoeffA t₁ θ false)
      (abelianCoeffB t₂ φ false) w (spinSectorVal μ V false))
    modalBlock₁₁ ℳ = U * diagonal ![ℳp 0 0, ℳm 0 0] * Uᴴ ∧ modalBlock₁₂ ℳ = U * diagonal
        ![ℳp 0 1, ℳm 0 1] * Uᴴ ∧ modalBlock₂₁ ℳ = U * diagonal ![ℳp 1 0, ℳm 1 0] * Uᴴ ∧
      modalBlock₂₂ ℳ = U * diagonal ![ℳp 1 1, ℳm 1 1] * Uᴴ := by
  intro ℳ U ℳp ℳm; set P := spinSectorSwap.permMatrix ℂ
  have h := congrArg (fun X => abelianDecouplingUnitary μ * X * (abelianDecouplingUnitary μ)ᴴ)
    (spinfulModalTransfer_decoupling N E t₁ μ θ t₂ φ w hcomm)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, abelianDecouplingUnitary_mul_conj, Matrix.one_mul,
    Matrix.mul_assoc, abelianDecouplingUnitary_mul_conj, Matrix.mul_one] at h
  simp only [abelianDecouplingUnitary_def, conjTranspose_mul, Matrix.mul_assoc] at h
  rw [← Matrix.mul_assoc _ Pᴴ, ← Matrix.mul_assoc P, ← Matrix.mul_assoc P,
    permMatrix_conj_fromBlocks_diag', fromBlocks_conjTranspose, conjTranspose_zero,
    fromBlocks_multiply, fromBlocks_multiply] at h
  simp only [Matrix.mul_zero, zero_mul, add_zero, zero_add] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [modalBlock₁₁_def, modalBlock₁₂_def, modalBlock₂₁_def,
    modalBlock₂₂_def, ℳ, U, ℳp, ℳm, h, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.mul_assoc]
end

/-! ### Exact Chebyshev real-space and modal formulas and Cassini identity -/
private theorem chebyshev_lead_mul {ω z δ : ℂ} (hδ : δ ≠ 0) (hω : ω ≠ 0) (u : ℤ → ℂ)
    (hrec : ∀ k, u k = 2 * z * u (k - 1) - u (k - 2)) (n : ℤ) :
    Matrix.of ![![2 * ω * z, -(ω * δ)], ![1, 0]] * Matrix.of ![![u (n - 2), -δ * u (n - 3)],
      ![δ⁻¹ * u (n - 3), -u (n - 4)]] * Matrix.of ![![2 * z * δ, -(δ * ω⁻¹)], ![1, 0]] =
      δ • Matrix.of ![![ω * u n, -u (n - 1)], ![u (n - 1), -ω⁻¹ * u (n - 2)]] := by
  rw [hrec n, hrec (n - 1), show n - 1 - 1 = n - 2 by ring, show n - 1 - 2 = n - 3 by ring,
    hrec (n - 2), show n - 2 - 1 = n - 3 by ring, show n - 2 - 2 = n - 4 by ring]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hδ, hω] <;> ring
/-- Abelian transport factor `ℱ_s^+(E) = ω_s U_N(z_s) - ω_s⁻¹ U_{N-2}(z_s) + 2i U_{N-1}(z_s)`. -/
noncomputable def abelianFPlus (N : ℕ) (E V q w : ℂ) : ℂ := let z := (E - V) / (2 * q)
  (q / w) * (Chebyshev.U ℂ (N : ℤ)).eval z - (q / w)⁻¹ * (Chebyshev.U ℂ ((N : ℤ) - 2)).eval z +
    2 * I * (Chebyshev.U ℂ ((N : ℤ) - 1)).eval z
/-- Definitional equation for `abelianFPlus`. -/
theorem abelianFPlus_def (N : ℕ) (E V q w : ℂ) : abelianFPlus N E V q w =
    (q / w) * (Chebyshev.U ℂ (N : ℤ)).eval ((E - V) / (2 * q)) - (q / w)⁻¹ *
    (Chebyshev.U ℂ ((N : ℤ) - 2)).eval ((E - V) / (2 * q)) + 2 * I *
    (Chebyshev.U ℂ ((N : ℤ) - 1)).eval ((E - V) / (2 * q)) := by unfold abelianFPlus; rfl
/-- Abelian transport factor `ℱ_s^-(E) = ω_s U_N(z_s) - ω_s⁻¹ U_{N-2}(z_s) - 2i U_{N-1}(z_s)`. -/
noncomputable def abelianFMinus (N : ℕ) (E V q w : ℂ) : ℂ := let z := (E - V) / (2 * q)
  (q / w) * (Chebyshev.U ℂ (N : ℤ)).eval z - (q / w)⁻¹ * (Chebyshev.U ℂ ((N : ℤ) - 2)).eval z -
    2 * I * (Chebyshev.U ℂ ((N : ℤ) - 1)).eval z
/-- Definitional equation for `abelianFMinus`. -/
theorem abelianFMinus_def (N : ℕ) (E V q w : ℂ) : abelianFMinus N E V q w =
    (q / w) * (Chebyshev.U ℂ (N : ℤ)).eval ((E - V) / (2 * q)) - (q / w)⁻¹ *
    (Chebyshev.U ℂ ((N : ℤ) - 2)).eval ((E - V) / (2 * q)) - 2 * I *
    (Chebyshev.U ℂ ((N : ℤ) - 1)).eval ((E - V) / (2 * q)) := by unfold abelianFMinus; rfl
/-- Abelian reflection factor `ℛ_s(E) = ω_s U_N(z_s) + ω_s⁻¹ U_{N-2}(z_s)`. -/
noncomputable def abelianR (N : ℕ) (E V q w : ℂ) : ℂ :=
  (q / w) * (Chebyshev.U ℂ (N : ℤ)).eval ((E - V) / (2 * q)) +
    (q / w)⁻¹ * (Chebyshev.U ℂ ((N : ℤ) - 2)).eval ((E - V) / (2 * q))
/-- Definitional equation for `abelianR`. -/
theorem abelianR_def (N : ℕ) (E V q w : ℂ) : abelianR N E V q w =
    (q / w) * (Chebyshev.U ℂ (N : ℤ)).eval ((E - V) / (2 * q)) +
    (q / w)⁻¹ * (Chebyshev.U ℂ ((N : ℤ) - 2)).eval ((E - V) / (2 * q)) := by unfold abelianR; rfl
/-- Chebyshev-`U` Cassini identity `(U_{n-1}(z))² - U_n(z) U_{n-2}(z) = 1` for every `n : ℤ`. -/
theorem chebyshevU_cassini (n : ℤ) (z : ℂ) : (Chebyshev.U ℂ (n - 1)).eval z ^ 2 -
    (Chebyshev.U ℂ n).eval z * (Chebyshev.U ℂ (n - 2)).eval z = 1 := by
  have hS := congrArg (eval (2 * z)) (Chebyshev.S_sq_add_S_sq ℂ (n - 1))
  have hrec := congrArg (eval z) (Chebyshev.U_sub_two ℂ n)
  simp only [eval_sub, eval_add, eval_pow, eval_mul, eval_X, eval_one, eval_ofNat,
    show n - 1 + 1 = n by ring, chebyshevS_eval_two_mul] at hS hrec
  linear_combination hS - (Chebyshev.U ℂ n).eval z * hrec
/-- Determinant identity `ℱ_s^+ ℱ_s^- - ℛ_s² = 4` whenever `q ≠ 0` and `w ≠ 0`. -/
theorem abelianFPlus_mul_abelianFMinus_sub_sq (N : ℕ) (E V : ℂ) {q w : ℂ} (hq : q ≠ 0)
    (hw : w ≠ 0) :
    abelianFPlus N E V q w * abelianFMinus N E V q w - abelianR N E V q w ^ 2 = 4 := by
  set z := (E - V) / (2 * q); rw [abelianFPlus_def, abelianFMinus_def, abelianR_def]
  linear_combination 4 * chebyshevU_cassini (N : ℤ) z -
    4 * ((Chebyshev.U ℂ ((N : ℤ) - 1)).eval z) ^ 2 * I_sq - 4 * (Chebyshev.U ℂ (N : ℤ)).eval z *
    (Chebyshev.U ℂ ((N : ℤ) - 2)).eval z * mul_inv_cancel₀ (div_ne_zero hq hw)
/-- Determinant of `abelianTransportTransfer` equals `(b / a)^(N - 1)` (`w ≠ 0`, `2 ≤ N`). -/
theorem det_abelianTransportTransfer {N : ℕ} (hN : 2 ≤ N) (E a b : ℂ) {w : ℂ} (hw : w ≠ 0)
    (V : ℂ) : (abelianTransportTransfer N E a b w V).det = (b / a) ^ (N - 1) := by
  rw [abelianTransportTransfer_def, det_mul, det_mul, det_pow, det_abelianRightLead,
    det_abelianSectorTransfer, det_abelianLeftLead]
  by_cases ha : a = 0
  · subst ha; simp [show N - 1 ≠ 0 by omega]
  · rw [mul_right_comm, show (b / w) * (w / a) = b / a by field_simp [hw, ha], mul_comm,
      ← pow_succ, show N - 2 + 1 = N - 1 by omega]
/-- Gauge compatibility: `δ_s = δ₀ exp(i s (φ - θ)/2)` and `q_s = q₀ exp(i s (θ + φ)/2)`. -/
theorem abelianSqrtData_of_gauge {t₁ : ℂ} (ht₁ : t₁ ≠ 0) {t₂ : ℂ} (ht₂ : t₂ ≠ 0) (θ φ : ℂ)
    {δ₀ q₀ : ℂ} (hδ₀ : δ₀ ^ 2 = t₂ / t₁) (hq₀ : q₀ = t₁ * δ₀) (s : Bool) :
    let δs := δ₀ * Complex.exp (I * ((spinSign s : ℝ) : ℂ) * (φ - θ) / 2)
    let qs := q₀ * Complex.exp (I * ((spinSign s : ℝ) : ℂ) * (θ + φ) / 2)
    δs ≠ 0 ∧ qs ≠ 0 ∧ δs ^ 2 = abelianCoeffB t₂ φ s / abelianCoeffA t₁ θ s ∧
      qs = abelianCoeffA t₁ θ s * δs ∧ qs ^ 2 = abelianCoeffA t₁ θ s * abelianCoeffB t₂ φ s := by
  intro δs qs; have hδ₀0 : δ₀ ≠ 0 := fun h => div_ne_zero ht₂ ht₁ (by rw [← hδ₀, h]; norm_num)
  have hδ2 : δs ^ 2 = abelianCoeffB t₂ φ s / abelianCoeffA t₁ θ s := by
    rw [abelianCoeffB_div_abelianCoeffA, ← hδ₀]; dsimp [δs]
    rw [mul_pow, sq (Complex.exp _), ← Complex.exp_add]; congr 2; ring
  have hqeq : qs = abelianCoeffA t₁ θ s * δs := by
    rw [abelianCoeffA_def]; dsimp [qs, δs]; rw [hq₀, mul_mul_mul_comm, ← Complex.exp_add]
    congr 2; ring
  refine ⟨mul_ne_zero hδ₀0 (Complex.exp_ne_zero _), mul_ne_zero (hq₀ ▸ mul_ne_zero ht₁ hδ₀0)
    (Complex.exp_ne_zero _), hδ2, hqeq, ?_⟩
  rw [hqeq, mul_pow, hδ2, sq, mul_assoc, mul_div_cancel₀ _ (abelianCoeffA_ne_zero ht₁ θ s)]

/-! ### Abelian scattering amplitudes, `d_s`-invariance, transparency, and invisibility -/
/-- Scalar left reflection amplitude `r_L = -ℳ₂₁ / ℳ₂₂`. -/
noncomputable def abelianRL (ℳ : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := -(ℳ 1 0 / ℳ 1 1)
/-- Definitional equation for `abelianRL`. -/
theorem abelianRL_def (ℳ : Matrix (Fin 2) (Fin 2) ℂ) : abelianRL ℳ = -(ℳ 1 0 / ℳ 1 1) := by
  unfold abelianRL; rfl
/-- Scalar right reflection amplitude `r_R = ℳ₁₂ / ℳ₂₂`. -/
noncomputable def abelianRR (ℳ : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := ℳ 0 1 / ℳ 1 1
/-- Definitional equation for `abelianRR`. -/
theorem abelianRR_def (ℳ : Matrix (Fin 2) (Fin 2) ℂ) : abelianRR ℳ = ℳ 0 1 / ℳ 1 1 := by
  unfold abelianRR; rfl
/-- Scalar left-to-right transmission amplitude `t_{L→R} = ℳ₁₁ - ℳ₁₂ ℳ₂₁ / ℳ₂₂`. -/
noncomputable def abelianTLR (ℳ : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := ℳ 0 0 - ℳ 0 1 * ℳ 1 0 / ℳ 1 1
/-- Definitional equation for `abelianTLR`. -/
theorem abelianTLR_def (ℳ : Matrix (Fin 2) (Fin 2) ℂ) :
    abelianTLR ℳ = ℳ 0 0 - ℳ 0 1 * ℳ 1 0 / ℳ 1 1 := by unfold abelianTLR; rfl
/-- Scalar right-to-left transmission amplitude `t_{R→L} = ℳ₂₂⁻¹`. -/
noncomputable def abelianTRL (ℳ : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := (ℳ 1 1)⁻¹
/-- Definitional equation for `abelianTRL`. -/
theorem abelianTRL_def (ℳ : Matrix (Fin 2) (Fin 2) ℂ) : abelianTRL ℳ = (ℳ 1 1)⁻¹ := by
  unfold abelianTRL; rfl
/-- Whenever `ℳ 1 1 ≠ 0`, `abelianTLR ℳ = ℳ.det / ℳ 1 1`. -/
theorem abelianTLR_eq_det_div {ℳ : Matrix (Fin 2) (Fin 2) ℂ} (h22 : ℳ 1 1 ≠ 0) :
    abelianTLR ℳ = ℳ.det / ℳ 1 1 := by rw [abelianTLR_def, det_fin_two]; field_simp [h22]
private theorem zpow_neg_sub_one {N : ℕ} (hN : 1 ≤ N) (δ : ℂ) :
    δ ^ (-((N : ℤ) - 1)) = (δ ^ (N - 1))⁻¹ := by
  rw [_root_.zpow_neg, show ((N : ℤ) - 1) = ((N - 1 : ℕ) : ℤ) by omega, zpow_natCast]
private theorem div_eq_iff_eq_mul_inv {x y τ₀ : ℂ} (hx : x ≠ 0) (hτ : τ₀ ≠ 0) :
    y / x = τ₀ ↔ x = y * τ₀⁻¹ := by rw [div_eq_iff hx, mul_comm, eq_comm, eq_mul_inv_iff_mul_eq₀ hτ]
section AbelianSector
variable {N : ℕ} (hN : 2 ≤ N) (E : ℂ) {a : ℂ} (ha : a ≠ 0) (b : ℂ) {w : ℂ} (hw : w ≠ 0)
  (V : ℂ) {δ q : ℂ} (hδ : δ ≠ 0) (hδ_sq : δ ^ 2 = b / a) (hq : q = a * δ)
include hN ha hw hδ hδ_sq hq
/-- Exact Chebyshev-`U` formula for the `N`-site Abelian sector transfer matrix when `2 ≤ N`. -/
theorem abelianTransportTransfer_eq_chebyshevU : let ω := q / w; let z := (E - V) / (2 * q)
    abelianTransportTransfer N E a b w V = δ ^ (N - 1) • Matrix.of
      ![![ω * (Chebyshev.U ℂ (N : ℤ)).eval z, -(Chebyshev.U ℂ ((N : ℤ) - 1)).eval z],
        ![(Chebyshev.U ℂ ((N : ℤ) - 1)).eval z, -ω⁻¹ * (Chebyshev.U ℂ ((N : ℤ) - 2)).eval z]] := by
  intro ω z; have hq0 : q ≠ 0 := hq ▸ mul_ne_zero ha hδ
  rw [abelianTransportTransfer_def, abelianSectorTransfer_pow_entries E ha b V hδ hδ_sq hq (N - 2),
    Matrix.mul_smul, Matrix.smul_mul,
    show δ ^ (N - 1) = δ ^ (N - 2) * δ from by rw [← pow_succ, show N - 2 + 1 = N - 1 by omega],
    ← smul_smul]; congr 1; rw [abelianRightLead_def, abelianLeftLead_def,
    show ((N - 2 : ℕ) : ℤ) = (N : ℤ) - 2 by omega, show (N : ℤ) - 2 - 1 = (N : ℤ) - 3 by ring,
    show (N : ℤ) - 2 - 2 = (N : ℤ) - 4 by ring,
    show (E - V) / a = 2 * z * δ from by dsimp [z]; rw [hq]; field_simp [ha, hδ],
    show w / a = δ * ω⁻¹ from by dsimp [ω]; rw [hq]; field_simp [ha, hδ, hw],
    show (E - V) / w = 2 * ω * z from by dsimp [ω, z]; field_simp [hw, hq0],
    show b / w = ω * δ from by dsimp [ω]; rw [(div_eq_iff ha).mp hδ_sq.symm, hq]; field_simp [hw]]
  exact chebyshev_lead_mul hδ (div_ne_zero hq0 hw) (fun m => (Chebyshev.U ℂ m).eval z)
    (fun m => by simpa using congrArg (eval z) (Chebyshev.U_eq ℂ m)) N
/-- Exact Chebyshev formula for the `2 × 2` Abelian modal transfer matrix `ℳ_s`. -/
theorem modalTransfer1x1_abelianTransportTransfer :
    modalTransfer1x1 (abelianTransportTransfer N E a b w V) = (δ ^ (N - 1) / 2) • Matrix.of
      ![![abelianFPlus N E V q w, -(I * abelianR N E V q w)],
        ![I * abelianR N E V q w, abelianFMinus N E V q w]] := by
  rw [abelianTransportTransfer_eq_chebyshevU hN E ha b hw V hδ hδ_sq hq, modalTransfer1x1_def,
    modalBasisQ1x1_def, modalBasisQ1x1Inv_def, abelianFPlus_def, abelianFMinus_def, abelianR_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> rw [I_sq] <;> ring
private theorem abelian_m11_ne_zero (hF : abelianFMinus N E V q w ≠ 0) :
    (modalTransfer1x1 (abelianTransportTransfer N E a b w V)) 1 1 ≠ 0 := by
  rw [modalTransfer1x1_abelianTransportTransfer hN E ha b hw V hδ hδ_sq hq]
  exact mul_ne_zero (div_ne_zero (pow_ne_zero (N - 1) hδ) two_ne_zero) hF
/-- Exact scalar amplitudes `r_{L,s}`, `r_{R,s}`, `t_{L→R,s}`, `t_{R→L,s}` (`ℱ_s^- ≠ 0`). -/
theorem abelian_scattering_eq (hF : abelianFMinus N E V q w ≠ 0) :
    let ℳ := modalTransfer1x1 (abelianTransportTransfer N E a b w V)
    abelianRL ℳ = -I * abelianR N E V q w / abelianFMinus N E V q w ∧
      abelianRR ℳ = -I * abelianR N E V q w / abelianFMinus N E V q w ∧
      abelianTLR ℳ = 2 * δ ^ (N - 1) / abelianFMinus N E V q w ∧
      abelianTRL ℳ = 2 * δ ^ (-((N : ℤ) - 1)) / abelianFMinus N E V q w := by
  intro ℳ; dsimp only [ℳ]; have hd := pow_ne_zero (N - 1) hδ
  have hmat := modalTransfer1x1_abelianTransportTransfer hN E ha b hw V hδ hδ_sq hq
  refine ⟨by rw [abelianRL_def, hmat]; simp; field_simp [hd, hF],
    by rw [abelianRR_def, hmat]; simp; field_simp [hd, hF], ?_,
    by rw [abelianTRL_def, hmat, zpow_neg_sub_one (by omega)]; simp; field_simp [hd, hF]⟩
  rw [abelianTLR_eq_det_div (abelian_m11_ne_zero hN E ha b hw V hδ hδ_sq hq hF),
    det_modalTransfer1x1, det_abelianTransportTransfer hN E a b hw V,
    hmat, ← hδ_sq, ← pow_mul, mul_comm 2 (N - 1), pow_mul]; simp; field_simp [hd, hF]
/-- Zero equivalences for entries of `ℳ_s`: `ℳ₂₂ ↔ ℱ_s^-`, `ℳ₁₁ ↔ ℱ_s^+`, `ℳ₂₁,ℳ₁₂ ↔ ℛ_s`. -/
theorem modalTransfer1x1_entry_eq_zero_iff :
    let ℳ := modalTransfer1x1 (abelianTransportTransfer N E a b w V)
    (ℳ 1 1 = 0 ↔ abelianFMinus N E V q w = 0) ∧ (ℳ 0 0 = 0 ↔ abelianFPlus N E V q w = 0) ∧
      (ℳ 1 0 = 0 ↔ abelianR N E V q w = 0) ∧ (ℳ 0 1 = 0 ↔ abelianR N E V q w = 0) := by
  intro ℳ; dsimp only [ℳ]; rw [modalTransfer1x1_abelianTransportTransfer hN E ha b hw V hδ hδ_sq hq]
  simp [pow_ne_zero (N - 1) hδ, I_ne_zero]
/-- Left transparency `t_{L→R,s} = τ₀ ↔ ℱ_s^- = 2 δ_s^(N-1) τ₀⁻¹` (`ℱ_s^- ≠ 0, τ₀ ≠ 0`). -/
theorem abelian_leftTransparent_iff (hF : abelianFMinus N E V q w ≠ 0) {τ₀ : ℂ} (hτ : τ₀ ≠ 0) :
    abelianTLR (modalTransfer1x1 (abelianTransportTransfer N E a b w V)) = τ₀ ↔
      abelianFMinus N E V q w = 2 * δ ^ (N - 1) * τ₀⁻¹ := by
  rw [(abelian_scattering_eq hN E ha b hw V hδ hδ_sq hq hF).2.2.1, div_eq_iff_eq_mul_inv hF hτ]
/-- Right transparency `t_{R→L,s} = τ₀ ↔ ℱ_s^- = 2 δ_s^(-(N-1)) τ₀⁻¹` (`ℱ_s^- ≠ 0, τ₀ ≠ 0`). -/
theorem abelian_rightTransparent_iff (hF : abelianFMinus N E V q w ≠ 0) {τ₀ : ℂ} (hτ : τ₀ ≠ 0) :
    abelianTRL (modalTransfer1x1 (abelianTransportTransfer N E a b w V)) = τ₀ ↔
      abelianFMinus N E V q w = 2 * δ ^ (-((N : ℤ) - 1)) * τ₀⁻¹ := by
  rw [(abelian_scattering_eq hN E ha b hw V hδ hδ_sq hq hF).2.2.2, div_eq_iff_eq_mul_inv hF hτ]
/-- Simultaneous L&R transparency holds iff `ℱ_s^- = 2 δ_s^(N-1) τ₀⁻¹` and `d_s^(N - 1) = 1`. -/
theorem abelian_bothTransparent_iff (hF : abelianFMinus N E V q w ≠ 0) {τ₀ : ℂ} (hτ : τ₀ ≠ 0) :
    (abelianTLR (modalTransfer1x1 (abelianTransportTransfer N E a b w V)) = τ₀ ∧
        abelianTRL (modalTransfer1x1 (abelianTransportTransfer N E a b w V)) = τ₀) ↔
      (abelianFMinus N E V q w = 2 * δ ^ (N - 1) * τ₀⁻¹ ∧ (b / a) ^ (N - 1) = 1) := by
  rw [abelian_leftTransparent_iff hN E ha b hw V hδ hδ_sq hq hF hτ,
    abelian_rightTransparent_iff hN E ha b hw V hδ hδ_sq hq hF hτ, zpow_neg_sub_one (by omega),
    ← hδ_sq, ← pow_mul, mul_comm 2 (N - 1), pow_mul]
  refine ⟨fun ⟨h1, h2⟩ => ⟨h1, ?_⟩, fun ⟨h1, hsq⟩ =>
    ⟨h1, by rw [inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq), h1]⟩⟩
  rw [sq]; nth_rw 2 [mul_left_cancel₀ (mul_ne_zero two_ne_zero (inv_ne_zero hτ)) (show
    2 * τ₀⁻¹ * δ ^ (N - 1) = 2 * τ₀⁻¹ * (δ ^ (N - 1))⁻¹ by linear_combination h1.symm.trans h2)]
  exact mul_inv_cancel₀ (pow_ne_zero _ hδ)
/-- Left and right invisibility equivalences in an Abelian spin sector (`ℱ_s^- ≠ 0`, `τ₀ ≠ 0`). -/
theorem abelian_invisible_iff (hF : abelianFMinus N E V q w ≠ 0) {τ₀ : ℂ} (hτ : τ₀ ≠ 0) :
    let ℳ := modalTransfer1x1 (abelianTransportTransfer N E a b w V)
    ((abelianRL ℳ = 0 ∧ abelianTLR ℳ = τ₀) ↔
        (abelianR N E V q w = 0 ∧ abelianFMinus N E V q w = 2 * δ ^ (N - 1) * τ₀⁻¹)) ∧
      ((abelianRR ℳ = 0 ∧ abelianTRL ℳ = τ₀) ↔
        (abelianR N E V q w = 0 ∧ abelianFMinus N E V q w = 2 * δ ^ (-((N : ℤ) - 1)) * τ₀⁻¹)) := by
  intro ℳ; obtain ⟨hrL, hrR, _, _⟩ := abelian_scattering_eq hN E ha b hw V hδ hδ_sq hq hF
  rw [hrL, hrR, abelian_leftTransparent_iff hN E ha b hw V hδ hδ_sq hq hF hτ,
    abelian_rightTransparent_iff hN E ha b hw V hδ hδ_sq hq hF hτ, div_eq_zero_iff,
    or_iff_left hF, mul_eq_zero, or_iff_right (neg_ne_zero.mpr I_ne_zero)]; exact ⟨Iff.rfl, Iff.rfl⟩
/-- Modal-block L&R invisibility equivalences in an Abelian spin sector (without `ℱ_s^- ≠ 0`). -/
theorem abelian_invisible_modal_iff {τ₀ : ℂ} (hτ : τ₀ ≠ 0) :
    let ℳ := modalTransfer1x1 (abelianTransportTransfer N E a b w V); ((ℳ 1 0 = 0 ∧ ℳ 0 0 = τ₀) ↔
        (abelianR N E V q w = 0 ∧ abelianFMinus N E V q w = 2 * δ ^ (N - 1) * τ₀⁻¹)) ∧
      ((ℳ 0 1 = 0 ∧ ℳ 1 1 = τ₀⁻¹) ↔
        (abelianR N E V q w = 0 ∧ abelianFMinus N E V q w = 2 * δ ^ (-((N : ℤ) - 1)) * τ₀⁻¹)) := by
  intro ℳ; dsimp only [ℳ]; have hd := pow_ne_zero (N - 1) hδ
  obtain ⟨_, _, h10, h01⟩ := modalTransfer1x1_entry_eq_zero_iff hN E ha b hw V hδ hδ_sq hq
  rw [h10, h01, modalTransfer1x1_abelianTransportTransfer hN E ha b hw V hδ hδ_sq hq,
    zpow_neg_sub_one (by omega)]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]
  refine ⟨and_congr_right fun hR => ?_, and_congr_right fun _ =>
    ⟨fun h => by rw [← h]; field_simp [hd, hτ], fun h => by rw [h]; field_simp [hd, hτ]⟩⟩
  have hrel := abelianFPlus_mul_abelianFMinus_sub_sq N E V (hq ▸ mul_ne_zero ha hδ) hw
  rw [hR, sq, mul_zero, sub_zero] at hrel; refine ⟨fun h0 => ?_, fun hF => ?_⟩
  · linear_combination (δ ^ (N - 1) / 2 * τ₀⁻¹) * hrel - abelianFMinus N E V q w * τ₀⁻¹ * h0 -
      abelianFMinus N E V q w * inv_mul_cancel₀ hτ
  · linear_combination (τ₀ / 4) * hrel - abelianFPlus N E V q w * (τ₀ / 4) * hF -
      abelianFPlus N E V q w * (δ ^ (N - 1) / 2) * mul_inv_cancel₀ hτ
end AbelianSector
/-- Directional amplification `‖t_{L→R,s} / t_{R→L,s}‖ = ‖b_s / a_s‖^(N-1) = r_s^(2(N-1))`. -/
theorem norm_abelianTLR_div_abelianTRL_eq_gbz {N : ℕ} (hN : 2 ≤ N) (E : ℂ) {t₁ : ℂ}
    (ht₁ : t₁ ≠ 0) (μ : SpinAxis) (θ t₂ φ : ℂ) {w : ℂ} (hw : w ≠ 0)
    (V : Matrix (Fin 2) (Fin 2) ℂ) (s : Bool) {δ q : ℂ} (hδ : δ ≠ 0)
    (hδ_sq : δ ^ 2 = abelianCoeffB t₂ φ s / abelianCoeffA t₁ θ s)
    (hq : q = abelianCoeffA t₁ θ s * δ) (hF : abelianFMinus N E (spinSectorVal μ V s) q w ≠ 0) :
    let ℳs := modalTransfer1x1 (abelianTransportTransfer N E (abelianCoeffA t₁ θ s)
      (abelianCoeffB t₂ φ s) w (spinSectorVal μ V s))
    ‖abelianTLR ℳs / abelianTRL ℳs‖ = ‖abelianCoeffB t₂ φ s / abelianCoeffA t₁ θ s‖ ^ (N - 1) ∧
      ‖abelianTLR ℳs / abelianTRL ℳs‖ = abelianGBZRadius t₁ t₂ θ φ s ^ (2 * (N - 1)) := by
  intro ℳs; obtain ⟨_, _, htLR, htRL⟩ := abelian_scattering_eq hN E (abelianCoeffA_ne_zero ht₁ θ s)
    _ hw _ hδ hδ_sq hq hF
  have hn : ‖abelianTLR ℳs / abelianTRL ℳs‖ = ‖abelianCoeffB t₂ φ s / abelianCoeffA t₁ θ s‖ ^
      (N - 1) := by rw [htLR, htRL, zpow_neg_sub_one (by omega), div_div_div_cancel_right₀ hF,
    mul_div_mul_left _ _ two_ne_zero, div_inv_eq_mul, ← pow_two, ← pow_mul, mul_comm, pow_mul,
    ← hδ_sq, norm_pow]
  exact ⟨hn, by rw [hn, abelianGBZRadius_eq_sqrt_norm_div, pow_mul, Real.sq_sqrt (norm_nonneg _)]⟩
/-- Exact `d_s`-invariance of `ℳ₂₂ = 0`, `ℳ₁₁ = 0`, and `ℳ₂₁ = 0` at fixed `(q, V, w, N)`. -/
theorem abelian_conditions_ds_invariant {N : ℕ} (hN : 2 ≤ N) (E V : ℂ) {w : ℂ} (hw : w ≠ 0)
    {a₁ a₂ b₁ b₂ δ₁ δ₂ q : ℂ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hδ₁ : δ₁ ≠ 0) (hδ₂ : δ₂ ≠ 0)
    (hsq₁ : δ₁ ^ 2 = b₁ / a₁) (hsq₂ : δ₂ ^ 2 = b₂ / a₂) (hq₁ : q = a₁ * δ₁) (hq₂ : q = a₂ * δ₂) :
    let ℳ₁ := modalTransfer1x1 (abelianTransportTransfer N E a₁ b₁ w V)
    let ℳ₂ := modalTransfer1x1 (abelianTransportTransfer N E a₂ b₂ w V)
    (ℳ₁ 1 1 = 0 ↔ ℳ₂ 1 1 = 0) ∧ (ℳ₁ 0 0 = 0 ↔ ℳ₂ 0 0 = 0) ∧ (ℳ₁ 1 0 = 0 ↔ ℳ₂ 1 0 = 0) := by
  intro ℳ₁ ℳ₂; have h1 := modalTransfer1x1_entry_eq_zero_iff hN E ha₁ b₁ hw V hδ₁ hsq₁ hq₁
  have h2 := modalTransfer1x1_entry_eq_zero_iff hN E ha₂ b₂ hw V hδ₂ hsq₂ hq₂
  exact ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm, h1.2.2.1.trans h2.2.2.1.symm⟩

/-! ### Spinful `2 × 2` eigenchannel vs. strong Abelian transport conditions -/
private theorem conj_spinDiag_det (μ : SpinAxis) (d₁ d₂ : ℂ) :
    (spinDiagUnitary μ * diagonal ![d₁, d₂] * (spinDiagUnitary μ)ᴴ).det = d₁ * d₂ := by
  rw [det_mul, det_mul, mul_right_comm, ← det_mul, spinDiagUnitary_mul_conjTranspose]; simp
private theorem conj_spinDiag_eq_zero_iff (μ : SpinAxis) (d₁ d₂ : ℂ) :
    spinDiagUnitary μ * diagonal ![d₁, d₂] * (spinDiagUnitary μ)ᴴ = 0 ↔ d₁ = 0 ∧ d₂ = 0 := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; simp [show (![(0 : ℂ), 0] : Fin 2 → ℂ) = 0 from
    funext fun i => by fin_cases i <;> rfl]⟩
  have h' := congrArg (fun M => (spinDiagUnitary μ)ᴴ * M * spinDiagUnitary μ) h
  simp only [Matrix.mul_zero, zero_mul, ← Matrix.mul_assoc, spinDiagUnitary_conjTranspose_mul_self,
    Matrix.one_mul] at h'
  rw [Matrix.mul_assoc, spinDiagUnitary_conjTranspose_mul_self, Matrix.mul_one] at h'
  exact ⟨by simpa using congr_fun₂ h' 0 0, by simpa using congr_fun₂ h' 1 1⟩
private theorem conj_spinDiag_sub_smul (μ : SpinAxis) (d₁ d₂ c : ℂ) :
    spinDiagUnitary μ * diagonal ![d₁, d₂] * (spinDiagUnitary μ)ᴴ - c • 1 =
      spinDiagUnitary μ * diagonal ![d₁ - c, d₂ - c] * (spinDiagUnitary μ)ᴴ := by
  rw [show diagonal ![d₁ - c, d₂ - c] = diagonal ![d₁, d₂] - c • 1 by ext i j; fin_cases i <;>
    fin_cases j <;> simp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]; simp
private theorem conj_spinDiag_mul (μ : SpinAxis) (a₁ a₂ b₁ b₂ : ℂ) :
    (spinDiagUnitary μ * diagonal ![a₁, a₂] * (spinDiagUnitary μ)ᴴ) *
        (spinDiagUnitary μ * diagonal ![b₁, b₂] * (spinDiagUnitary μ)ᴴ) =
      spinDiagUnitary μ * diagonal ![a₁ * b₁, a₂ * b₂] * (spinDiagUnitary μ)ᴴ := by
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (spinDiagUnitary μ)ᴴ,
    spinDiagUnitary_conjTranspose_mul_self, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal]; congr 2; ext i; fin_cases i <;> rfl
private theorem conj_spinDiag_inv (μ : SpinAxis) {d₁ d₂ : ℂ} (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0) :
    (spinDiagUnitary μ * diagonal ![d₁, d₂] * (spinDiagUnitary μ)ᴴ)⁻¹ =
      spinDiagUnitary μ * diagonal ![d₁⁻¹, d₂⁻¹] * (spinDiagUnitary μ)ᴴ :=
  Matrix.inv_eq_right_inv (by rw [conj_spinDiag_mul, mul_inv_cancel₀ h₁, mul_inv_cancel₀ h₂,
    show (![(1 : ℂ), 1] : Fin 2 → ℂ) = 1 from funext fun i => by fin_cases i <;> rfl]; simp)
private theorem conj_spinDiag_neg (μ : SpinAxis) (d₁ d₂ : ℂ) :
    -(spinDiagUnitary μ * diagonal ![d₁, d₂] * (spinDiagUnitary μ)ᴴ) =
      spinDiagUnitary μ * diagonal ![-d₁, -d₂] * (spinDiagUnitary μ)ᴴ := by
  rw [← Matrix.neg_mul, ← Matrix.mul_neg]; congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp
private theorem conj_spinDiag_common_null_iff (μ : SpinAxis) (a₁ a₂ b₁ b₂ : ℂ) :
    (∃ χ : Fin 2 → ℂ, χ ≠ 0 ∧ (spinDiagUnitary μ * diagonal ![a₁, a₂] *
        (spinDiagUnitary μ)ᴴ) *ᵥ χ = 0 ∧ (spinDiagUnitary μ * diagonal ![b₁, b₂] *
        (spinDiagUnitary μ)ᴴ) *ᵥ χ = 0) ↔ (a₁ = 0 ∧ b₁ = 0) ∨ (a₂ = 0 ∧ b₂ = 0) := by
  set U := spinDiagUnitary μ; have hU : Uᴴ * U = 1 := spinDiagUnitary_conjTranspose_mul_self μ
  have hinj : ∀ v : Fin 2 → ℂ, U *ᵥ v = 0 ↔ v = 0 := fun v =>
    ⟨fun h => by simpa [U, Matrix.mulVec_mulVec] using congrArg (Uᴴ *ᵥ ·) h, fun h => by simp [h]⟩
  have hspec : ∀ d₁ d₂ y, (U * diagonal ![d₁, d₂] * Uᴴ) *ᵥ (U *ᵥ y) = 0 ↔
      d₁ * y 0 = 0 ∧ d₂ * y 1 = 0 := fun d₁ d₂ y => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc _ Uᴴ U, hU, Matrix.mul_one, ← Matrix.mulVec_mulVec,
      hinj, funext_iff, Fin.forall_fin_two, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]; simp
  refine ⟨fun ⟨χ, hne, ha, hb⟩ => ?_, fun h => ?_⟩
  · set c := Uᴴ *ᵥ χ; have hχ : χ = U *ᵥ c := by simp [U, c, Matrix.mulVec_mulVec]
    rw [hχ, hspec] at ha hb; by_cases hc0 : c 0 = 0
    · have hc1 : c 1 ≠ 0 := fun hc1 => hne <| hχ.trans
        (by rw [show c = 0 from funext fun i => by fin_cases i <;> assumption]; simp)
      exact Or.inr ⟨by simpa [hc1] using ha.2, by simpa [hc1] using hb.2⟩
    · exact Or.inl ⟨by simpa [hc0] using ha.1, by simpa [hc0] using hb.1⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨U *ᵥ ![1, 0], fun h => by simpa using congrFun ((hinj _).mp h) 0,
        (hspec _ _ _).mpr (by simp), (hspec _ _ _).mpr (by simp)⟩
    · exact ⟨U *ᵥ ![0, 1], fun h => by simpa using congrFun ((hinj _).mp h) 1,
        (hspec _ _ _).mpr (by simp), (hspec _ _ _).mpr (by simp)⟩
private theorem spinful_invis_aux (μ : SpinAxis) {A B : Matrix (Fin 2) (Fin 2) ℂ}
    {a₁ a₂ b₁ b₂ c : ℂ} {P₁ P₂ : Prop}
    (hA : A = spinDiagUnitary μ * diagonal ![a₁, a₂] * (spinDiagUnitary μ)ᴴ)
    (hB : B = spinDiagUnitary μ * diagonal ![b₁, b₂] * (spinDiagUnitary μ)ᴴ)
    (hp : (a₁ = 0 ∧ b₁ = c) ↔ P₁) (hm : (a₂ = 0 ∧ b₂ = c) ↔ P₂) : ((A = 0 ∧ B = c • 1) ↔ P₁ ∧ P₂) ∧
      ((∃ v : Fin 2 → ℂ, v ≠ 0 ∧ A *ᵥ v = 0 ∧ (B - c • 1) *ᵥ v = 0) ↔ P₁ ∨ P₂) :=
  ⟨by rw [hA, hB, conj_spinDiag_eq_zero_iff, ← sub_eq_zero (b := c • 1), conj_spinDiag_sub_smul,
      conj_spinDiag_eq_zero_iff, sub_eq_zero, sub_eq_zero, and_and_and_comm]; exact hp.and hm,
    by rw [hA, hB, conj_spinDiag_sub_smul, conj_spinDiag_common_null_iff, sub_eq_zero,
      sub_eq_zero]; exact hp.or hm⟩
/-- Equality `r_R = r_L` of left and right reflection matrices in the Abelian limit. -/
theorem spinfulModalTransfer_abelian_rR_eq_rL {N : ℕ} (hN : 2 ≤ N) (E : ℂ) {t₁ : ℂ}
    (ht₁ : t₁ ≠ 0) (μ : SpinAxis) (θ : ℂ) {t₂ : ℂ} (ht₂ : t₂ ≠ 0) (φ : ℂ) {w : ℂ} (hw : w ≠ 0)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hcomm : Commute V (pauliMat μ)) :
    let ℳ := spinfulModalTransfer N E t₁ μ θ t₂ μ φ w V; rR ℳ = rL ℳ := by
  intro ℳ; dsimp only [ℳ]; let ℳs (s : Bool) := modalTransfer1x1 (abelianTransportTransfer N E
    (abelianCoeffA t₁ θ s) (abelianCoeffB t₂ φ s) w (spinSectorVal μ V s))
  have h01 : ∀ s : Bool, (ℳs s) 0 1 = -(ℳs s) 1 0 := fun s => by
    obtain ⟨δ, _, hδ, _, hsq, hq, _⟩ := exists_consistent_sqrt_data
      (abelianCoeffA_ne_zero ht₁ θ s) (abelianCoeffB_ne_zero ht₂ φ s)
    simp [ℳs, modalTransfer1x1_abelianTransportTransfer hN E
      (abelianCoeffA_ne_zero ht₁ θ s) _ hw _ hδ hsq hq]
  obtain ⟨_, hb12, hb21, hb22⟩ := modalBlocks_spinfulModalTransfer_abelian N E t₁ μ θ t₂ φ w hcomm
  by_cases h0 : (ℳs true) 1 1 = 0 ∨ (ℳs false) 1 1 = 0
  · rw [rR_def, rL_def, Matrix.nonsing_inv_apply_not_isUnit _ (by
      rw [hb22, conj_spinDiag_det, isUnit_iff_ne_zero, not_not, mul_eq_zero]; exact h0)]; simp
  · rw [not_or] at h0; dsimp only [ℳs] at h0 h01
    rw [rR_def, rL_def, hb12, h01 true, h01 false, ← conj_spinDiag_neg, Matrix.neg_mul, hb21, hb22,
      conj_spinDiag_inv μ h0.1 h0.2, conj_spinDiag_mul, conj_spinDiag_mul]
    congr 3; ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
section AbelianSpinful
variable {N : ℕ} (hN : 2 ≤ N) (E : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0) (μ : SpinAxis) (θ t₂ φ : ℂ)
  {w : ℂ} (hw : w ≠ 0) {V : Matrix (Fin 2) (Fin 2) ℂ} (hcomm : Commute V (pauliMat μ))
  {δp qp δm qm : ℂ} (hδp : δp ≠ 0)
  (hδp_sq : δp ^ 2 = abelianCoeffB t₂ φ true / abelianCoeffA t₁ θ true)
  (hqp : qp = abelianCoeffA t₁ θ true * δp) (hδm : δm ≠ 0)
  (hδm_sq : δm ^ 2 = abelianCoeffB t₂ φ false / abelianCoeffA t₁ θ false)
  (hqm : qm = abelianCoeffA t₁ θ false * δm)
include hN ht₁ hw hcomm hδp hδp_sq hqp hδm hδm_sq hqm
/-- Eigenchannel (`det = 0`), strong (`= 0`), and `IsUnit` equivalences for `ℳ₂₂`. -/
theorem spinfulModalTransfer_abelian_block₂₂_iff :
    let ℳ₂₂ := modalBlock₂₂ (spinfulModalTransfer N E t₁ μ θ t₂ μ φ w V)
    let Fp := abelianFMinus N E (spinSectorVal μ V true) qp w
    let Fm := abelianFMinus N E (spinSectorVal μ V false) qm w
    (ℳ₂₂.det = 0 ↔ Fp = 0 ∨ Fm = 0) ∧ (ℳ₂₂ = 0 ↔ Fp = 0 ∧ Fm = 0) ∧
      (IsUnit ℳ₂₂ ↔ Fp ≠ 0 ∧ Fm ≠ 0) := by
  intro ℳ₂₂ Fp Fm; obtain ⟨hp, _⟩ := modalTransfer1x1_entry_eq_zero_iff hN E
    (abelianCoeffA_ne_zero ht₁ θ true) _ hw (spinSectorVal μ V true) hδp hδp_sq hqp
  obtain ⟨hm, _⟩ := modalTransfer1x1_entry_eq_zero_iff hN E (abelianCoeffA_ne_zero ht₁ θ false) _
    hw (spinSectorVal μ V false) hδm hδm_sq hqm
  obtain ⟨_, _, _, hblk⟩ := modalBlocks_spinfulModalTransfer_abelian N E t₁ μ θ t₂ φ w hcomm
  refine ⟨?_, ?_, ?_⟩ <;> simp only [ℳ₂₂, Fp, Fm, hblk, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, ne_eq, conj_spinDiag_det, conj_spinDiag_eq_zero_iff, mul_eq_zero, hp, hm,
    not_or]
/-- Eigenchannel (`det = 0`) and strong (`= 0`) equivalences for `ℳ₁₁`, `ℳ₂₁`, `ℳ₁₂`. -/
theorem spinfulModalTransfer_abelian_blocks_iff :
    let ℳ := spinfulModalTransfer N E t₁ μ θ t₂ μ φ w V
    let Fp := abelianFPlus N E (spinSectorVal μ V true) qp w
    let Fm := abelianFPlus N E (spinSectorVal μ V false) qm w
    let Rp := abelianR N E (spinSectorVal μ V true) qp w
    let Rm := abelianR N E (spinSectorVal μ V false) qm w
    ((modalBlock₁₁ ℳ).det = 0 ↔ Fp = 0 ∨ Fm = 0) ∧ (modalBlock₁₁ ℳ = 0 ↔ Fp = 0 ∧ Fm = 0) ∧
      ((modalBlock₂₁ ℳ).det = 0 ↔ Rp = 0 ∨ Rm = 0) ∧ (modalBlock₂₁ ℳ = 0 ↔ Rp = 0 ∧ Rm = 0) ∧
      ((modalBlock₁₂ ℳ).det = 0 ↔ Rp = 0 ∨ Rm = 0) ∧ (modalBlock₁₂ ℳ = 0 ↔ Rp = 0 ∧ Rm = 0) := by
  intro ℳ Fp Fm Rp Rm; obtain ⟨_, h00p, h10p, h01p⟩ := modalTransfer1x1_entry_eq_zero_iff hN E
    (abelianCoeffA_ne_zero ht₁ θ true) _ hw (spinSectorVal μ V true) hδp hδp_sq hqp
  obtain ⟨_, h00m, h10m, h01m⟩ := modalTransfer1x1_entry_eq_zero_iff hN E
    (abelianCoeffA_ne_zero ht₁ θ false) _ hw (spinSectorVal μ V false) hδm hδm_sq hqm
  obtain ⟨hb11, hb12, hb21, _⟩ := modalBlocks_spinfulModalTransfer_abelian N E t₁ μ θ t₂ φ w hcomm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [ℳ, Fp, Fm, Rp, Rm, hb11, hb12, hb21,
    conj_spinDiag_det, conj_spinDiag_eq_zero_iff, mul_eq_zero, h00p, h00m, h10p, h10m, h01p, h01m]
/-- Diagonalization of `rL` and `tLR` of `spinfulModalTransfer` when `ℱ_+^- ≠ 0, ℱ_-^- ≠ 0`. -/
theorem spinfulModalTransfer_abelian_rL_tLR_eq
    (hFp : abelianFMinus N E (spinSectorVal μ V true) qp w ≠ 0)
    (hFm : abelianFMinus N E (spinSectorVal μ V false) qm w ≠ 0) :
    let ℳ := spinfulModalTransfer N E t₁ μ θ t₂ μ φ w V; let U := spinDiagUnitary μ
    rL ℳ = U * diagonal ![-I * abelianR N E (spinSectorVal μ V true) qp w / abelianFMinus N E
        (spinSectorVal μ V true) qp w, -I * abelianR N E (spinSectorVal μ V false) qm w /
        abelianFMinus N E (spinSectorVal μ V false) qm w] * Uᴴ ∧
      tLR ℳ = U * diagonal ![2 * δp ^ (N - 1) / abelianFMinus N E (spinSectorVal μ V true) qp w,
        2 * δm ^ (N - 1) / abelianFMinus N E (spinSectorVal μ V false) qm w] * Uᴴ := by
  intro ℳ U
  have hap := abelianCoeffA_ne_zero ht₁ θ true; have ham := abelianCoeffA_ne_zero ht₁ θ false
  have h1p := abelian_m11_ne_zero hN E hap _ hw _ hδp hδp_sq hqp hFp
  have h1m := abelian_m11_ne_zero hN E ham _ hw _ hδm hδm_sq hqm hFm
  obtain ⟨hrLp, _, htLRp, _⟩ := abelian_scattering_eq hN E hap _ hw _ hδp hδp_sq hqp hFp
  obtain ⟨hrLm, _, htLRm, _⟩ := abelian_scattering_eq hN E ham _ hw _ hδm hδm_sq hqm hFm
  obtain ⟨h11, h12, h21, h22⟩ := modalBlocks_spinfulModalTransfer_abelian N E t₁ μ θ t₂ φ w hcomm
  refine ⟨?_, ?_⟩ <;> [rw [rL_def, h22, h21, conj_spinDiag_inv μ h1p h1m, conj_spinDiag_mul,
    conj_spinDiag_neg, ← hrLp, ← hrLm, abelianRL_def, abelianRL_def]; rw [tLR_def, h11, h12,
    h22, h21, conj_spinDiag_inv μ h1p h1m, conj_spinDiag_mul, conj_spinDiag_mul, ← Matrix.sub_mul,
    ← Matrix.mul_sub, ← htLRp, ← htLRm, abelianTLR_def, abelianTLR_def]] <;>
    (congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv] <;> ring)
/-- Strong (`r_L = 0`, `t_{L→R} = τ₀ I₂`) vs. eigenchannel (`det`) scattering conditions. -/
theorem spinfulModalTransfer_abelian_scattering_iff
    (hFp : abelianFMinus N E (spinSectorVal μ V true) qp w ≠ 0)
    (hFm : abelianFMinus N E (spinSectorVal μ V false) qm w ≠ 0) {τ₀ : ℂ} (hτ : τ₀ ≠ 0) :
    let ℳ := spinfulModalTransfer N E t₁ μ θ t₂ μ φ w V
    let Rp := abelianR N E (spinSectorVal μ V true) qp w
    let Rm := abelianR N E (spinSectorVal μ V false) qm w
    let Fp := abelianFMinus N E (spinSectorVal μ V true) qp w
    let Fm := abelianFMinus N E (spinSectorVal μ V false) qm w
    (rL ℳ = 0 ↔ Rp = 0 ∧ Rm = 0) ∧ ((rL ℳ).det = 0 ↔ Rp = 0 ∨ Rm = 0) ∧
    (tLR ℳ = τ₀ • 1 ↔ Fp = 2 * δp ^ (N - 1) * τ₀⁻¹ ∧ Fm = 2 * δm ^ (N - 1) * τ₀⁻¹) ∧
    ((tLR ℳ - τ₀ • 1).det = 0 ↔ Fp = 2 * δp ^ (N - 1) * τ₀⁻¹ ∨ Fm = 2 * δm ^ (N - 1) * τ₀⁻¹) := by
  intro ℳ Rp Rm Fp Fm; obtain ⟨hrL, htLR⟩ := spinfulModalTransfer_abelian_rL_tLR_eq hN E ht₁ μ θ
    t₂ φ hw hcomm hδp hδp_sq hqp hδm hδm_sq hqm hFp hFm
  rw [hrL, htLR, conj_spinDiag_eq_zero_iff, conj_spinDiag_det, ← sub_eq_zero (b := τ₀ • 1),
    conj_spinDiag_sub_smul, conj_spinDiag_eq_zero_iff, conj_spinDiag_det, mul_eq_zero, mul_eq_zero,
    sub_eq_zero, sub_eq_zero, div_eq_iff_eq_mul_inv hFp hτ, div_eq_iff_eq_mul_inv hFm hτ]
  simp [hFp, hFm, I_ne_zero, Rp, Rm, Fp, Fm]
/-- Strong vs. eigenchannel left-invisibility in the Abelian limit. -/
theorem spinfulModalTransfer_abelian_leftInvisible_iff {τ₀ : ℂ} (hτ : τ₀ ≠ 0) :
    let ℳ := spinfulModalTransfer N E t₁ μ θ t₂ μ φ w V
    let Pp := abelianR N E (spinSectorVal μ V true) qp w = 0 ∧
      abelianFMinus N E (spinSectorVal μ V true) qp w = 2 * δp ^ (N - 1) * τ₀⁻¹
    let Pm := abelianR N E (spinSectorVal μ V false) qm w = 0 ∧
      abelianFMinus N E (spinSectorVal μ V false) qm w = 2 * δm ^ (N - 1) * τ₀⁻¹
    ((modalBlock₂₁ ℳ = 0 ∧ modalBlock₁₁ ℳ = τ₀ • 1) ↔ Pp ∧ Pm) ∧
      ((∃ χL : Fin 2 → ℂ, χL ≠ 0 ∧ modalBlock₂₁ ℳ *ᵥ χL = 0 ∧
        (modalBlock₁₁ ℳ - τ₀ • 1) *ᵥ χL = 0) ↔ Pp ∨ Pm) := by
  intro ℳ Pp Pm; obtain ⟨h11, _, h21, _⟩ :=
    modalBlocks_spinfulModalTransfer_abelian N E t₁ μ θ t₂ φ w hcomm
  exact spinful_invis_aux μ h21 h11
    (abelian_invisible_modal_iff hN E (abelianCoeffA_ne_zero ht₁ θ true) _ hw _ hδp hδp_sq hqp hτ).1
    (abelian_invisible_modal_iff hN E (abelianCoeffA_ne_zero ht₁ θ false) _ hw _
      hδm hδm_sq hqm hτ).1
/-- Strong vs. eigenchannel right-invisibility in the Abelian limit. -/
theorem spinfulModalTransfer_abelian_rightInvisible_iff {τ₀ : ℂ} (hτ : τ₀ ≠ 0) :
    let ℳ := spinfulModalTransfer N E t₁ μ θ t₂ μ φ w V
    let Pp := abelianR N E (spinSectorVal μ V true) qp w = 0 ∧
      abelianFMinus N E (spinSectorVal μ V true) qp w = 2 * δp ^ (-((N : ℤ) - 1)) * τ₀⁻¹
    let Pm := abelianR N E (spinSectorVal μ V false) qm w = 0 ∧
      abelianFMinus N E (spinSectorVal μ V false) qm w = 2 * δm ^ (-((N : ℤ) - 1)) * τ₀⁻¹
    ((modalBlock₁₂ ℳ = 0 ∧ modalBlock₂₂ ℳ = τ₀⁻¹ • 1) ↔ Pp ∧ Pm) ∧
      ((∃ ηL : Fin 2 → ℂ, ηL ≠ 0 ∧ modalBlock₁₂ ℳ *ᵥ ηL = 0 ∧
        (modalBlock₂₂ ℳ - τ₀⁻¹ • 1) *ᵥ ηL = 0) ↔ Pp ∨ Pm) := by
  intro ℳ Pp Pm; obtain ⟨_, h12, _, h22⟩ :=
    modalBlocks_spinfulModalTransfer_abelian N E t₁ μ θ t₂ φ w hcomm
  exact spinful_invis_aux μ h12 h22
    (abelian_invisible_modal_iff hN E (abelianCoeffA_ne_zero ht₁ θ true) _ hw _ hδp hδp_sq hqp hτ).2
    (abelian_invisible_modal_iff hN E (abelianCoeffA_ne_zero ht₁ θ false) _ hw _
      hδm hδm_sq hqm hτ).2
end AbelianSpinful
end Papers.arxiv_2610_40317

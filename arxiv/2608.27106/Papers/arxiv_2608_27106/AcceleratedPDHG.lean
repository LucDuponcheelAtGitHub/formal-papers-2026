module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana-Elena Mirciu, Martin Benning, Elena
   Resmerita, "Primal–dual methods and acceleration for Morozov and equality constrained
   regularization", arXiv:2608.27106, https://arxiv.org/abs/2608.27106. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27106.Defs
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Section 4: Accelerated PDHG with Noisy Data in Hilbert Spaces

Formalization of Section 4 (lines 825–1165 of the compiled manuscript) of
Mirciu–Benning–Resmerita (2026) under standard Lean axioms: strong convexity `(A9)`
(`IsStronglyConvexSubgrad`), non-accelerated step (`lemma_non_acc`, Eq. (37)), Algorithm 2
(`accPDHGSeq`, `accTau`, `accTheta`, `accSigma`, `acc_tau_mul_sigma`), step-size asymptotics
(`tendsto_nat_mul_gamma_mul_accTau`), recursive/norm/dual estimates (`acc_recursive_ineq`,
`acc_norm_ineq`, `acc_dual_norm_le`), and Theorem 4.5 (`acc_primal_norm_sq_le`,
`acc_primal_error_asymp_bound`, `acc_primal_stopping_rule_isBigO`, `acc_primal_exact_bigO`).
-/

public section

open Filter Finset Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2608_27106

/-! ### Assumption (A9): Strong convexity via subgradients -/

section StrongConvexityA9

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Subgradient strong convexity (Assumption `(A9)`, L831–836): `γ > 0` and at every
`u₂ ∈ dom R` with `ξ ∈ ∂R(u₂)`, `R(u₂) + ⟨ξ, u₁ - u₂⟩ + (γ / 2) ‖u₁ - u₂‖^2 ≤ R(u₁)`. -/
@[expose]
def IsStronglyConvexSubgrad (R : X → EReal) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ u₁ u₂ : X, R u₂ ≠ ⊤ → ∀ ξ ∈ TauCeti.subdifferential (innerₗ X) R u₂,
    R u₂ + ((⟪ξ, u₁ - u₂⟫_ℝ + (γ / 2) * ‖u₁ - u₂‖ ^ 2 : ℝ) : EReal) ≤ R u₁

theorem isStronglyConvexSubgrad_def (R : X → EReal) (γ : ℝ) :
    IsStronglyConvexSubgrad R γ = (0 < γ ∧ ∀ u₁ u₂ : X, R u₂ ≠ ⊤ →
      ∀ ξ ∈ TauCeti.subdifferential (innerₗ X) R u₂,
        R u₂ + ((⟪ξ, u₁ - u₂⟫_ℝ + (γ / 2) * ‖u₁ - u₂‖ ^ 2 : ℝ) : EReal) ≤ R u₁) := rfl

@[simp, grind =] theorem isStronglyConvexSubgrad_iff {R : X → EReal} {γ : ℝ} :
    IsStronglyConvexSubgrad R γ ↔ 0 < γ ∧ ∀ u₁ u₂ : X, R u₂ ≠ ⊤ →
      ∀ ξ ∈ TauCeti.subdifferential (innerₗ X) R u₂,
        R u₂ + ((⟪ξ, u₁ - u₂⟫_ℝ + (γ / 2) * ‖u₁ - u₂‖ ^ 2 : ℝ) : EReal) ≤ R u₁ := Iff.rfl

theorem IsStronglyConvexSubgrad.pos {R : X → EReal} {γ : ℝ} (hR : IsStronglyConvexSubgrad R γ) :
    0 < γ := hR.1

/-- Real-representative strong convexity inequality guarded by `R u₁ ≠ ⊤`. -/
theorem IsStronglyConvexSubgrad.toReal_add_inner_add_sq_le {R : X → EReal} {γ : ℝ}
    (hR : IsStronglyConvexSubgrad R γ) {u₁ u₂ ξ : X}
    (hξ : ξ ∈ TauCeti.subdifferential (innerₗ X) R u₂) (hu₁ : R u₁ ≠ ⊤) :
    (R u₂).toReal + ⟪ξ, u₁ - u₂⟫_ℝ + (γ / 2) * ‖u₁ - u₂‖ ^ 2 ≤ (R u₁).toReal := by
  have hineq := hR.2 u₁ u₂ (TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hξ) ξ hξ
  rw [← EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hξ)
      (TauCeti.ne_bot_of_mem_subdifferential (innerₗ X) hξ),
    ← EReal.coe_toReal hu₁ (TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ X) hξ u₁),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq; linarith

/-- Equivalence between `IsStronglyConvexSubgrad` and the guarded real-representative inequality. -/
theorem isStronglyConvexSubgrad_iff_toReal {R : X → EReal} {γ : ℝ} :
    IsStronglyConvexSubgrad R γ ↔ 0 < γ ∧ ∀ u₁ u₂ : X, R u₁ ≠ ⊤ → R u₂ ≠ ⊤ →
      ∀ ξ ∈ TauCeti.subdifferential (innerₗ X) R u₂,
        (R u₂).toReal + ⟪ξ, u₁ - u₂⟫_ℝ + (γ / 2) * ‖u₁ - u₂‖ ^ 2 ≤ (R u₁).toReal := by
  refine ⟨fun h ↦ ⟨h.pos, fun _ _ hu₁ _ _ hξ ↦ h.toReal_add_inner_add_sq_le hξ hu₁⟩, ?_⟩
  rintro ⟨hγ, hreal⟩; refine ⟨hγ, fun u₁ u₂ hu₂ ξ hξ ↦ ?_⟩
  rcases eq_or_ne (R u₁) ⊤ with hu₁ | hu₁
  · rw [hu₁]; exact le_top
  · have hle := hreal u₁ u₂ hu₁ hu₂ ξ hξ
    rw [← EReal.coe_toReal hu₂ (TauCeti.ne_bot_of_mem_subdifferential (innerₗ X) hξ),
      ← EReal.coe_toReal hu₁ (TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ X) hξ u₁),
      ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- The scaled quadratic `(γ / 2) * ‖·‖^2` satisfies `IsStronglyConvexSubgrad` for `γ > 0`. -/
theorem isStronglyConvexSubgrad_half_sq {γ : ℝ} (hγ : 0 < γ) :
    IsStronglyConvexSubgrad (fun u : X ↦ ((γ / 2 * ‖u‖ ^ 2 : ℝ) : EReal)) γ := by
  refine isStronglyConvexSubgrad_iff_toReal.2 ⟨hγ, fun u₁ u₂ _ _ ξ hξ ↦ ?_⟩
  simp only [EReal.toReal_coe]; rw [TauCeti.mem_subdifferential_coe_iff] at hξ
  let w : X := ξ - γ • u₂; have hpt := hξ (u₂ + γ⁻¹ • w)
  simp only [innerₗ_apply_apply, add_sub_cancel_left, real_inner_smul_left] at hpt
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow] at hpt
  have hw_ip : ⟪w, ξ⟫_ℝ - γ * ⟪u₂, w⟫_ℝ = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq w]; simp only [w, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm u₂ ξ]; ring
  have hexp : γ / 2 * (‖u₂‖ ^ 2 + 2 * (γ⁻¹ * ⟪u₂, w⟫_ℝ) + γ⁻¹ ^ 2 * ‖w‖ ^ 2) =
      γ / 2 * ‖u₂‖ ^ 2 + ⟪u₂, w⟫_ℝ + (2 * γ)⁻¹ * ‖w‖ ^ 2 := by field_simp [hγ.ne']
  have hmul : γ⁻¹ * ‖w‖ ^ 2 = γ⁻¹ * ⟪w, ξ⟫_ℝ - ⟪u₂, w⟫_ℝ := by
    rw [← hw_ip, mul_sub, inv_mul_cancel_left₀ hγ.ne']
  have hw0 : w = 0 := norm_eq_zero.1 <| sq_eq_zero_iff.1 <| le_antisymm (nonpos_of_mul_nonpos_right
    (by linarith [(show γ⁻¹ * ‖w‖ ^ 2 - (2 * γ)⁻¹ * ‖w‖ ^ 2 = (2 * γ)⁻¹ * ‖w‖ ^ 2 by
      field_simp [hγ.ne']; ring)] : (2 * γ)⁻¹ * ‖w‖ ^ 2 ≤ 0) (by positivity)) (sq_nonneg _)
  rw [show ξ = γ • u₂ from sub_eq_zero.1 hw0, real_inner_smul_left, norm_sub_sq_real,
    inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm u₁ u₂]; linarith

end StrongConvexityA9

/-! ### Non-accelerated one-step descent inequality (Lemma `lemma-non-acc`) -/

section NonAcceleratedLemma

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma three_point_norm_sq {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c : H) : ⟪a - b, c - b⟫_ℝ = ‖a - b‖ ^ 2 / 2 + ‖c - b‖ ^ 2 / 2 - ‖c - a‖ ^ 2 / 2 := by
  have h := norm_sub_sq_real (c - b) (a - b); rw [show c - b - (a - b) = c - a by abel] at h
  linarith [real_inner_comm (a - b) (c - b)]

/-- The proximal iterates of Eq. (35) (L869) lie in `dom H_{f^\delta}^*` and `dom R`. -/
theorem lemma_non_acc_ne_top {Hfs_conj : Y → EReal} {R : X → EReal}
    (hHfs_conj : VariationalAnalysis.InGamma0 Hfs_conj) (hR : VariationalAnalysis.InGamma0 R)
    (K : X →L[ℝ] Y) {σ τ : ℝ≥0} (hσ : 0 < σ) (hτ : 0 < τ) (uPrev uTilde : X) (vPrev vTilde : Y) :
    Hfs_conj (VariationalAnalysis.proximalOp Hfs_conj σ (vPrev + (σ : ℝ) • K uTilde)) ≠ ⊤ ∧
      R (VariationalAnalysis.proximalOp R τ (uPrev - (τ : ℝ) • K.adjoint vTilde)) ≠ ⊤ :=
  ⟨VariationalAnalysis.apply_proximalOp_ne_top hHfs_conj.1 hHfs_conj.2.2 hHfs_conj.2.1 hσ _,
   VariationalAnalysis.apply_proximalOp_ne_top hR.1 hR.2.2 hR.2.1 hτ _⟩

/-- Lemma 4.1 (L878–882, Eq. (37)): one-step primal–dual inequality for Eq. (35) under
`γ`-strong convexity of `R`. -/
theorem lemma_non_acc (K : X →L[ℝ] Y) {Hfs_conj : Y → EReal} {R : X → EReal} {γ : ℝ}
    (hHfs_conj : VariationalAnalysis.InGamma0 Hfs_conj) (hR : VariationalAnalysis.InGamma0 R)
    (hR_sc : IsStronglyConvexSubgrad R γ) {σ τ : ℝ≥0} (hσ : 0 < σ) (hτ : 0 < τ)
    (uPrev uTilde uDag : X) (vPrev vTilde vDag : Y) (hvDag : Hfs_conj vDag ≠ ⊤)
    (huDag : R uDag ≠ ⊤) :
    let vNext := VariationalAnalysis.proximalOp Hfs_conj σ (vPrev + (σ : ℝ) • K uTilde)
    let uNext := VariationalAnalysis.proximalOp R τ (uPrev - (τ : ℝ) • K.adjoint vTilde)
    let d_v := ‖vPrev - vNext‖ ^ 2 / 2 + ‖vDag - vNext‖ ^ 2 / 2 - ‖vDag - vPrev‖ ^ 2 / 2
    let d_u := ‖uPrev - uNext‖ ^ 2 / 2 + ‖uDag - uNext‖ ^ 2 / 2 - ‖uDag - uPrev‖ ^ 2 / 2
    (Hfs_conj vNext).toReal - (Hfs_conj vDag).toReal - ⟪K uDag, vNext - vDag⟫_ℝ +
        (R uNext).toReal - (R uDag).toReal + ⟪K.adjoint vDag, uNext - uDag⟫_ℝ +
        ⟪K (uNext - uTilde), vNext - vDag⟫_ℝ - ⟪K (uNext - uDag), vNext - vTilde⟫_ℝ +
        (1 / (σ : ℝ)) * d_v + (1 / (τ : ℝ)) * d_u + (γ / 2) * ‖uDag - uNext‖ ^ 2 ≤ 0 := by
  intro vNext uNext d_v d_u
  have hv_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Y)
    (VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hHfs_conj.1 hHfs_conj.2.2
      hHfs_conj.2.1 hσ (vPrev + (σ : ℝ) • K uTilde)) hvDag
  have hu_ineq := hR_sc.toReal_add_inner_add_sq_le
    (VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hR.1 hR.2.2 hR.2.1 hτ
      (uPrev - (τ : ℝ) • K.adjoint vTilde)) huDag
  rw [innerₗ_apply_apply, show (σ : ℝ)⁻¹ • (vPrev + (σ : ℝ) • K uTilde - vNext) =
      (σ : ℝ)⁻¹ • (vPrev - vNext) + K uTilde by rw [add_sub_right_comm, smul_add, smul_smul,
        inv_mul_cancel₀ (NNReal.coe_pos.2 hσ).ne', one_smul],
    inner_add_right, real_inner_smul_right, three_point_norm_sq vDag vNext vPrev,
    norm_sub_rev vPrev vDag] at hv_ineq
  rw [show (τ : ℝ)⁻¹ • (uPrev - (τ : ℝ) • K.adjoint vTilde - uNext) =
      (τ : ℝ)⁻¹ • (uPrev - uNext) - K.adjoint vTilde by rw [sub_right_comm, smul_sub, smul_smul,
        inv_mul_cancel₀ (NNReal.coe_pos.2 hτ).ne', one_smul],
    inner_sub_left, real_inner_smul_left, three_point_norm_sq uPrev uNext uDag,
    ContinuousLinearMap.adjoint_inner_left] at hu_ineq
  have hid : ⟪vDag - vNext, K uTilde⟫_ℝ - ⟪vTilde, K (uDag - uNext)⟫_ℝ =
      -⟪K uDag, vNext - vDag⟫_ℝ + ⟪K.adjoint vDag, uNext - uDag⟫_ℝ +
        ⟪K (uNext - uTilde), vNext - vDag⟫_ℝ - ⟪K (uNext - uDag), vNext - vTilde⟫_ℝ := by
    rw [real_inner_comm (K uTilde) (vDag - vNext), real_inner_comm (K (uDag - uNext)) vTilde]
    simp only [ContinuousLinearMap.adjoint_inner_left, map_sub, inner_sub_left, inner_sub_right]
    rw [real_inner_comm vDag (K uNext), real_inner_comm vDag (K uDag)]; ring
  rw [one_div, one_div]; dsimp only [vNext, uNext, d_v, d_u] at *; linarith

end NonAcceleratedLemma

/-! ### Accelerated PDHG sequences and step-size identities (Algorithm 2) -/

section AcceleratedAlgorithm

/-- Primal step-size sequence `τ_k` in Algorithm 2 (L839). -/
@[expose]
noncomputable def accTau (τ₀ γ : ℝ) : ℕ → ℝ
  | 0 => τ₀
  | k + 1 => accTau τ₀ γ k / Real.sqrt (1 + 2 * γ * accTau τ₀ γ k)
@[simp] theorem accTau_zero (τ₀ γ : ℝ) : accTau τ₀ γ 0 = τ₀ := rfl
theorem accTau_succ (τ₀ γ : ℝ) (k : ℕ) :
    accTau τ₀ γ (k + 1) = accTau τ₀ γ k / Real.sqrt (1 + 2 * γ * accTau τ₀ γ k) := rfl

/-- Extrapolation parameter `θ_k = 1 / √(1 + 2 γ τ_k)` in Algorithm 2 (L839). -/
@[expose]
noncomputable def accTheta (τ₀ γ : ℝ) (k : ℕ) : ℝ := 1 / Real.sqrt (1 + 2 * γ * accTau τ₀ γ k)
theorem accTheta_def (τ₀ γ : ℝ) (k : ℕ) :
    accTheta τ₀ γ k = 1 / Real.sqrt (1 + 2 * γ * accTau τ₀ γ k) := rfl

/-- Dual step-size sequence `σ_k` in Algorithm 2 (L839). -/
@[expose]
noncomputable def accSigma (τ₀ σ₀ γ : ℝ) : ℕ → ℝ
  | 0 => σ₀
  | k + 1 => accSigma τ₀ σ₀ γ k / accTheta τ₀ γ k
@[simp] theorem accSigma_zero (τ₀ σ₀ γ : ℝ) : accSigma τ₀ σ₀ γ 0 = σ₀ := rfl
theorem accSigma_succ (τ₀ σ₀ γ : ℝ) (k : ℕ) :
    accSigma τ₀ σ₀ γ (k + 1) = accSigma τ₀ σ₀ γ k / accTheta τ₀ γ k := rfl

theorem accTau_pos {τ₀ γ : ℝ} (hτ₀ : 0 < τ₀) (hγ : 0 < γ) : ∀ k : ℕ, 0 < accTau τ₀ γ k
  | 0 => hτ₀
  | k + 1 => div_pos (accTau_pos hτ₀ hγ k) (Real.sqrt_pos.2 (by nlinarith [accTau_pos hτ₀ hγ k]))
theorem accTheta_pos {τ₀ γ : ℝ} (hτ₀ : 0 < τ₀) (hγ : 0 < γ) (k : ℕ) : 0 < accTheta τ₀ γ k :=
  div_pos one_pos (Real.sqrt_pos.2 (by nlinarith [accTau_pos hτ₀ hγ k]))
theorem accTheta_lt_one {τ₀ γ : ℝ} (hτ₀ : 0 < τ₀) (hγ : 0 < γ) (k : ℕ) : accTheta τ₀ γ k < 1 := by
  rw [accTheta_def, div_lt_one (Real.sqrt_pos.2 (by nlinarith [accTau_pos hτ₀ hγ k]))]
  exact Real.lt_sqrt_of_sq_lt (by nlinarith [accTau_pos hτ₀ hγ k])
theorem accSigma_pos {τ₀ σ₀ γ : ℝ} (hτ₀ : 0 < τ₀) (hσ₀ : 0 < σ₀) (hγ : 0 < γ) :
    ∀ k : ℕ, 0 < accSigma τ₀ σ₀ γ k
  | 0 => hσ₀
  | k + 1 => div_pos (accSigma_pos hτ₀ hσ₀ hγ k) (accTheta_pos hτ₀ hγ k)
theorem accTau_succ_eq_mul_accTheta (τ₀ γ : ℝ) (k : ℕ) :
    accTau τ₀ γ (k + 1) = accTheta τ₀ γ k * accTau τ₀ γ k := by
  rw [accTau_succ, accTheta_def, one_div_mul_eq_div]

/-- Product invariant `τ_k σ_k = τ₀ σ₀`. -/
theorem accTau_mul_accSigma {τ₀ σ₀ γ : ℝ} (hτ₀ : 0 < τ₀) (hγ : 0 < γ) :
    ∀ k : ℕ, accTau τ₀ γ k * accSigma τ₀ σ₀ γ k = τ₀ * σ₀
  | 0 => rfl
  | k + 1 => by
      rw [accTau_succ_eq_mul_accTheta, accSigma_succ, ← accTau_mul_accSigma hτ₀ hγ k]
      field_simp [(accTheta_pos hτ₀ hγ k).ne']
private lemma accSigma_mul_accTau {τ₀ σ₀ γ : ℝ} (hτ₀ : 0 < τ₀) (hγ : 0 < γ) (k : ℕ) :
    accSigma τ₀ σ₀ γ k * accTau τ₀ γ k = σ₀ * τ₀ := by
  rw [mul_comm, mul_comm σ₀ τ₀]; exact accTau_mul_accSigma hτ₀ hγ k

/-- Step-size identities (Eq. (45)): `σ_{k+1}/σ_k = (τ_{k+1}/τ_k)(1 + 2 γ τ_k) = τ_k /
τ_{k+1}`. -/
theorem accTau_seq_choice {τ₀ σ₀ γ : ℝ} (hτ₀ : 0 < τ₀) (hσ₀ : 0 < σ₀) (hγ : 0 < γ) (k : ℕ) :
    accSigma τ₀ σ₀ γ (k + 1) / accSigma τ₀ σ₀ γ k =
        (accTau τ₀ γ (k + 1) / accTau τ₀ γ k) * (1 + 2 * γ * accTau τ₀ γ k) ∧
      (accTau τ₀ γ (k + 1) / accTau τ₀ γ k) * (1 + 2 * γ * accTau τ₀ γ k) =
        accTau τ₀ γ k / accTau τ₀ γ (k + 1) := by
  have hτk := (accTau_pos hτ₀ hγ k).ne'; have hσk := (accSigma_pos hτ₀ hσ₀ hγ k).ne'
  have hθ := (accTheta_pos hτ₀ hγ k).ne'
  have hsq : 1 + 2 * γ * accTau τ₀ γ k = (accTheta τ₀ γ k ^ 2)⁻¹ := by
    rw [accTheta_def, div_pow, one_pow, Real.sq_sqrt (by nlinarith [accTau_pos hτ₀ hγ k]), one_div,
      inv_inv]
  rw [accSigma_succ, accTau_succ_eq_mul_accTheta, hsq]
  exact ⟨by field_simp [hσk, hθ, hτk], by field_simp [hθ, hτk]⟩

section BetaAndDelta
variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- Constant `β = σ₀ τ₀ / (1 - ‖K‖^2 σ₀ τ₀)` in Eq. (48) and Theorem 4.5. -/
@[expose]
noncomputable def accBeta [NormedSpace ℝ X] [NormedSpace ℝ Y] (K : X →L[ℝ] Y) (τ₀ σ₀ : ℝ) : ℝ :=
  σ₀ * τ₀ / (1 - ‖K‖ ^ 2 * σ₀ * τ₀)
theorem accBeta_def [NormedSpace ℝ X] [NormedSpace ℝ Y] (K : X →L[ℝ] Y) (τ₀ σ₀ : ℝ) :
    accBeta K τ₀ σ₀ = σ₀ * τ₀ / (1 - ‖K‖ ^ 2 * σ₀ * τ₀) := rfl
theorem accBeta_pos [NormedSpace ℝ X] [NormedSpace ℝ Y] (K : X →L[ℝ] Y) {τ₀ σ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hσ₀ : 0 < σ₀) (hstep : τ₀ * σ₀ * ‖K‖ ^ 2 < 1) : 0 < accBeta K τ₀ σ₀ :=
  div_pos (mul_pos hσ₀ hτ₀) (sub_pos.2 (by linarith))
/-- Equation (46): `τ_k σ_k ‖K‖^2 = τ₀ σ₀ ‖K‖^2`. -/
theorem acc_tau_mul_sigma [NormedSpace ℝ X] [NormedSpace ℝ Y] (K : X →L[ℝ] Y) {τ₀ σ₀ γ : ℝ}
    (hτ₀ : 0 < τ₀) (hγ : 0 < γ) (k : ℕ) :
    accTau τ₀ γ k * accSigma τ₀ σ₀ γ k * ‖K‖ ^ 2 = τ₀ * σ₀ * ‖K‖ ^ 2 := by
  rw [accTau_mul_accSigma hτ₀ hγ k]

/-- Weighted quadratic residual `Δ_k = ‖v† - v^k‖^2 / σ_k + ‖u† - u^k‖^2 / τ_k`. -/
@[expose]
noncomputable def accDelta (τ₀ σ₀ γ : ℝ) (u : ℕ → X) (v : ℕ → Y) (uDag : X) (vDag : Y) (k : ℕ) :
    ℝ := ‖vDag - v k‖ ^ 2 / accSigma τ₀ σ₀ γ k + ‖uDag - u k‖ ^ 2 / accTau τ₀ γ k
theorem accDelta_def (τ₀ σ₀ γ : ℝ) (u : ℕ → X) (v : ℕ → Y) (uDag : X) (vDag : Y) (k : ℕ) :
    accDelta τ₀ σ₀ γ u v uDag vDag k =
      ‖vDag - v k‖ ^ 2 / accSigma τ₀ σ₀ γ k + ‖uDag - u k‖ ^ 2 / accTau τ₀ γ k := rfl
theorem accDelta_nonneg {τ₀ σ₀ γ : ℝ} (hτ₀ : 0 < τ₀) (hσ₀ : 0 < σ₀) (hγ : 0 < γ)
    (u : ℕ → X) (v : ℕ → Y) (uDag : X) (vDag : Y) (k : ℕ) :
    0 ≤ accDelta τ₀ σ₀ γ u v uDag vDag k :=
  add_nonneg (div_nonneg (sq_nonneg _) (accSigma_pos hτ₀ hσ₀ hγ k).le)
    (div_nonneg (sq_nonneg _) (accTau_pos hτ₀ hγ k).le)
end BetaAndDelta

section SequenceDefs
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (K : X →L[ℝ] Y) (R : X → EReal) (Hfs_conj : Y → EReal) (τ₀ σ₀ γ : ℝ) (u₀ : X) (v₀ : Y)

/-- Accelerated PDHG iterate sequence `k ↦ (u^k, ũ^k, v^k)` of Algorithm 2 (L839). -/
@[expose]
noncomputable def accPDHGSeq : ℕ → X × X × Y
  | 0 => (u₀, u₀, v₀)
  | k + 1 => let prev := accPDHGSeq k
      let vNext := VariationalAnalysis.proximalOp Hfs_conj (Real.toNNReal (accSigma τ₀ σ₀ γ k))
        (prev.2.2 + accSigma τ₀ σ₀ γ k • K prev.2.1)
      let uNext := VariationalAnalysis.proximalOp R (Real.toNNReal (accTau τ₀ γ k))
        (prev.1 - accTau τ₀ γ k • K.adjoint vNext)
      (uNext, uNext + accTheta τ₀ γ k • (uNext - prev.1), vNext)

/-- Primal iterate `u^k` of `accPDHGSeq`. -/
@[expose]
noncomputable def accU (k : ℕ) : X := (accPDHGSeq K R Hfs_conj τ₀ σ₀ γ u₀ v₀ k).1
/-- Extrapolated primal iterate `ũ^k` of `accPDHGSeq`. -/
@[expose]
noncomputable def accUTilde (k : ℕ) : X := (accPDHGSeq K R Hfs_conj τ₀ σ₀ γ u₀ v₀ k).2.1
/-- Dual iterate `v^k` of `accPDHGSeq`. -/
@[expose]
noncomputable def accV (k : ℕ) : Y := (accPDHGSeq K R Hfs_conj τ₀ σ₀ γ u₀ v₀ k).2.2
@[simp] theorem accU_zero : accU K R Hfs_conj τ₀ σ₀ γ u₀ v₀ 0 = u₀ := rfl
@[simp] theorem accUTilde_zero : accUTilde K R Hfs_conj τ₀ σ₀ γ u₀ v₀ 0 = u₀ := rfl
@[simp] theorem accV_zero : accV K R Hfs_conj τ₀ σ₀ γ u₀ v₀ 0 = v₀ := rfl
theorem accV_succ (k : ℕ) : accV K R Hfs_conj τ₀ σ₀ γ u₀ v₀ (k + 1) =
    VariationalAnalysis.proximalOp Hfs_conj (Real.toNNReal (accSigma τ₀ σ₀ γ k))
      (accV K R Hfs_conj τ₀ σ₀ γ u₀ v₀ k +
        accSigma τ₀ σ₀ γ k • K (accUTilde K R Hfs_conj τ₀ σ₀ γ u₀ v₀ k)) := rfl
theorem accU_succ (k : ℕ) : accU K R Hfs_conj τ₀ σ₀ γ u₀ v₀ (k + 1) =
    VariationalAnalysis.proximalOp R (Real.toNNReal (accTau τ₀ γ k))
      (accU K R Hfs_conj τ₀ σ₀ γ u₀ v₀ k -
        accTau τ₀ γ k • K.adjoint (accV K R Hfs_conj τ₀ σ₀ γ u₀ v₀ (k + 1))) := rfl
theorem accUTilde_succ (k : ℕ) : accUTilde K R Hfs_conj τ₀ σ₀ γ u₀ v₀ (k + 1) =
    accU K R Hfs_conj τ₀ σ₀ γ u₀ v₀ (k + 1) + accTheta τ₀ γ k •
      (accU K R Hfs_conj τ₀ σ₀ γ u₀ v₀ (k + 1) - accU K R Hfs_conj τ₀ σ₀ γ u₀ v₀ k) := rfl
end SequenceDefs

end AcceleratedAlgorithm

/-! ### Assumption (A8), helper schedules, and step-size asymptotics -/

section AsymptoticPrelims

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Assumption `(A8)` (L606–609): conjugate stability condition along iterates `k ≥ 1`
with constant `C > 0` and noise level `δ`. -/
@[expose]
def NoisyDualStability (Hf Hfs : Y → EReal) (v : ℕ → Y) (vDag : Y) (C δ : ℝ) : Prop :=
  0 < C ∧ TauCeti.fenchelConjugate (innerₗ Y) Hfs vDag ≠ ⊤ ∧ ∀ k : ℕ, 1 ≤ k →
    TauCeti.fenchelConjugate (innerₗ Y) Hf (v k) ≠ ⊤ ∧
      (TauCeti.fenchelConjugate (innerₗ Y) Hfs vDag).toReal -
        (TauCeti.fenchelConjugate (innerₗ Y) Hfs (v k)).toReal +
        (TauCeti.fenchelConjugate (innerₗ Y) Hf (v k)).toReal -
        (TauCeti.fenchelConjugate (innerₗ Y) Hf vDag).toReal ≤ C * δ * ‖v k - vDag‖

omit [CompleteSpace Y] in
theorem noisyDualStability_def (Hf Hfs : Y → EReal) (v : ℕ → Y) (vDag : Y) (C δ : ℝ) :
    NoisyDualStability Hf Hfs v vDag C δ = (0 < C ∧
      TauCeti.fenchelConjugate (innerₗ Y) Hfs vDag ≠ ⊤ ∧ ∀ k : ℕ, 1 ≤ k →
        TauCeti.fenchelConjugate (innerₗ Y) Hf (v k) ≠ ⊤ ∧
          (TauCeti.fenchelConjugate (innerₗ Y) Hfs vDag).toReal -
            (TauCeti.fenchelConjugate (innerₗ Y) Hfs (v k)).toReal +
            (TauCeti.fenchelConjugate (innerₗ Y) Hf (v k)).toReal -
            (TauCeti.fenchelConjugate (innerₗ Y) Hf vDag).toReal ≤ C * δ * ‖v k - vDag‖) := rfl

omit [CompleteSpace Y] in
@[simp, grind =] theorem noisyDualStability_iff {Hf Hfs : Y → EReal} {v : ℕ → Y} {vDag : Y}
    {C δ : ℝ} : NoisyDualStability Hf Hfs v vDag C δ ↔ 0 < C ∧
      TauCeti.fenchelConjugate (innerₗ Y) Hfs vDag ≠ ⊤ ∧ ∀ k : ℕ, 1 ≤ k →
        TauCeti.fenchelConjugate (innerₗ Y) Hf (v k) ≠ ⊤ ∧
          (TauCeti.fenchelConjugate (innerₗ Y) Hfs vDag).toReal -
            (TauCeti.fenchelConjugate (innerₗ Y) Hfs (v k)).toReal +
            (TauCeti.fenchelConjugate (innerₗ Y) Hf (v k)).toReal -
            (TauCeti.fenchelConjugate (innerₗ Y) Hf vDag).toReal ≤ C * δ * ‖v k - vDag‖ := Iff.rfl

/-- Exact data (`δ = 0`, `H_{f^\delta} = H_f`) satisfies `NoisyDualStability` (`C = 1, δ = 0`). -/
theorem noisyDualStability_exact (K : X →L[ℝ] Y) {R : X → EReal} {Hf : Y → EReal} {γ : ℝ}
    (hHf : VariationalAnalysis.InGamma0 Hf) (hγ : 0 < γ)
    {uDag : X} {vDag : Y} (hvDag : vDag ∈ TauCeti.subdifferential (innerₗ Y) Hf (K uDag))
    {τ₀ σ₀ : ℝ} (hτ₀ : 0 < τ₀) (hσ₀ : 0 < σ₀) (u₀ : X) (v₀ : Y) :
    NoisyDualStability Hf Hf
      (accV K R (TauCeti.fenchelConjugate (innerₗ Y) Hf) τ₀ σ₀ γ u₀ v₀) vDag 1 0 := by
  have hreg := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hHf.1 hHf.2.2 hHf.2.1
  refine ⟨one_pos, TauCeti.ne_top_of_mem_subdifferential (innerₗ Y)
    ((mem_subdifferential_exact_iff_conjugate hHf K uDag vDag).1 hvDag), fun k hk ↦ ⟨?_, by simp⟩⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk)
  exact VariationalAnalysis.apply_proximalOp_ne_top hreg.1 hreg.2.1 hreg.2.2
    (Real.toNNReal_pos.2 (accSigma_pos hτ₀ hσ₀ hγ m)) _

omit [InnerProductSpace ℝ X] [CompleteSpace X] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
theorem accDelta_zero_div (τ₀ σ₀ γ : ℝ) (u : ℕ → X) (v : ℕ → Y) (uDag : X) (vDag : Y) :
    accDelta τ₀ σ₀ γ u v uDag vDag 0 / τ₀ =
      ‖vDag - v 0‖ ^ 2 / (σ₀ * τ₀) + ‖uDag - u 0‖ ^ 2 / τ₀ ^ 2 := by
  rw [accDelta_def, accSigma_zero, accTau_zero, add_div, div_div, div_div, ← sq τ₀]

private lemma accTau_inv_sq_succ {τ₀ γ : ℝ} (hτ₀ : 0 < τ₀) (hγ : 0 < γ) (k : ℕ) :
    (accTau τ₀ γ (k + 1))⁻¹ ^ 2 = (accTau τ₀ γ k)⁻¹ ^ 2 + 2 * γ * (accTau τ₀ γ k)⁻¹ := by
  have ht := accTau_pos hτ₀ hγ k
  rw [accTau_succ, inv_div, div_pow, Real.sq_sqrt (by positivity)]; field_simp [ht.ne']

private lemma accTau_inv_step {τ₀ γ : ℝ} (hτ₀ : 0 < τ₀) (hγ : 0 < γ) (k : ℕ) :
    (accTau τ₀ γ k)⁻¹ < (accTau τ₀ γ (k + 1))⁻¹ ∧
      (accTau τ₀ γ (k + 1))⁻¹ < (accTau τ₀ γ k)⁻¹ + γ := by
  set x := (accTau τ₀ γ k)⁻¹; set x1 := (accTau τ₀ γ (k + 1))⁻¹
  have hx : 0 < x := inv_pos.2 (accTau_pos hτ₀ hγ k)
  have hx1 : 0 < x1 := inv_pos.2 (accTau_pos hτ₀ hγ (k + 1))
  have hsq := accTau_inv_sq_succ hτ₀ hγ k
  exact ⟨lt_of_pow_lt_pow_left₀ 2 hx1.le (by nlinarith),
    lt_of_pow_lt_pow_left₀ 2 (add_pos hx hγ).le (by nlinarith)⟩

/-- Reciprocal step-size linear upper bound `τ_k⁻¹ ≤ τ₀⁻¹ + k γ` (`1 / (τ₀⁻¹ + k γ) ≤ τ_k`). -/
theorem accTau_inv_le {τ₀ γ : ℝ} (hτ₀ : 0 < τ₀) (hγ : 0 < γ) :
    ∀ k : ℕ, (accTau τ₀ γ k)⁻¹ ≤ τ₀⁻¹ + (k : ℝ) * γ
  | 0 => by simp
  | k + 1 => by
      have := (accTau_inv_step hτ₀ hγ k).2; have := accTau_inv_le hτ₀ hγ k; push_cast; linarith

private lemma accTau_inv_diff_ge {τ₀ γ : ℝ} (hτ₀ : 0 < τ₀) (hγ : 0 < γ) (k : ℕ) :
    2 * γ * (accTau τ₀ γ k)⁻¹ / (2 * (accTau τ₀ γ k)⁻¹ + γ) ≤
      (accTau τ₀ γ (k + 1))⁻¹ - (accTau τ₀ γ k)⁻¹ := by
  set x := (accTau τ₀ γ k)⁻¹; set x1 := (accTau τ₀ γ (k + 1))⁻¹
  have hx : 0 < x := inv_pos.2 (accTau_pos hτ₀ hγ k)
  have hx1 : 0 < x1 := inv_pos.2 (accTau_pos hτ₀ hγ (k + 1))
  have hsq := accTau_inv_sq_succ hτ₀ hγ k
  rw [show x1 - x = 2 * γ * x / (x1 + x) by rw [eq_div_iff (by positivity)]; linarith]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by linarith [(accTau_inv_step hτ₀ hγ k).2])

private lemma accTau_inv_ge_linear {τ₀ γ : ℝ} (hτ₀ : 0 < τ₀) (hγ : 0 < γ) :
    ∀ k : ℕ, τ₀⁻¹ + (k : ℝ) * (2 * γ * τ₀⁻¹ / (2 * τ₀⁻¹ + γ)) ≤ (accTau τ₀ γ k)⁻¹
  | 0 => by simp
  | k + 1 => by
      have ih := accTau_inv_ge_linear hτ₀ hγ k
      have hx : 0 < (accTau τ₀ γ k)⁻¹ := inv_pos.2 (accTau_pos hτ₀ hγ k)
      have h0 : τ₀⁻¹ ≤ (accTau τ₀ γ k)⁻¹ := by
        linarith [show (0 : ℝ) ≤ (k : ℝ) * (2 * γ * τ₀⁻¹ / (2 * τ₀⁻¹ + γ)) by positivity]
      have hc : 2 * γ * τ₀⁻¹ / (2 * τ₀⁻¹ + γ) ≤
          2 * γ * (accTau τ₀ γ k)⁻¹ / (2 * (accTau τ₀ γ k)⁻¹ + γ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg γ]
      have hs := hc.trans (accTau_inv_diff_ge hτ₀ hγ k); push_cast; linarith

private lemma tendsto_accTau_inv_diff {τ₀ γ : ℝ} (hτ₀ : 0 < τ₀) (hγ : 0 < γ) :
    Tendsto (fun k : ℕ ↦ (accTau τ₀ γ (k + 1))⁻¹ - (accTau τ₀ γ k)⁻¹) atTop (𝓝 γ) := by
  set c₀ := 2 * γ * τ₀⁻¹ / (2 * τ₀⁻¹ + γ); have hc₀ : 0 < c₀ := by positivity
  have htop : Tendsto (fun k : ℕ ↦ (accTau τ₀ γ k)⁻¹) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ let ⟨N, hN⟩ := exists_nat_gt ((b - τ₀⁻¹) / c₀); ⟨N, fun k hk ↦
      (by linarith [(div_lt_iff₀ hc₀).1 (hN.trans_le (Nat.cast_le.2 hk))] :
        b ≤ τ₀⁻¹ + (k : ℝ) * c₀).trans (accTau_inv_ge_linear hτ₀ hγ k)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by
    simpa only [sub_zero] using (tendsto_const_nhds (x := γ)).sub
      ((tendsto_const_nhds (x := γ ^ 2)).div_atTop
        ((htop.const_mul_atTop zero_lt_two).atTop_add (tendsto_const_nhds (x := γ)))))
    tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ by linarith [(accTau_inv_step hτ₀ hγ k).2])
  set x := (accTau τ₀ γ k)⁻¹; have hx : 0 < x := inv_pos.2 (accTau_pos hτ₀ hγ k)
  rw [show γ - γ ^ 2 / (2 * x + γ) = 2 * γ * x / (2 * x + γ) by
    field_simp [show 2 * x + γ ≠ 0 by positivity]; ring]; exact accTau_inv_diff_ge hτ₀ hγ k

private lemma tendsto_accTau_inv_div_nat_mul_gamma {τ₀ γ : ℝ} (hτ₀ : 0 < τ₀) (hγ : 0 < γ) :
    Tendsto (fun k : ℕ ↦ (accTau τ₀ γ k)⁻¹ / ((k : ℝ) * γ)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_accTau_inv_diff hτ₀ hγ) ((ε / 2) * γ)
    (by positivity)
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (|(accTau τ₀ γ N)⁻¹ - (N : ℝ) * γ| / ((ε / 2) * γ))
  refine ⟨max (N + 1) K₁, fun k hk ↦ ?_⟩
  have hkN : N ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hs := Finset.sum_range_sub (fun j ↦ (accTau τ₀ γ (N + j))⁻¹) (k - N)
  rw [Nat.add_sub_cancel' hkN, Nat.add_zero] at hs
  have heq : (accTau τ₀ γ k)⁻¹ - (k : ℝ) * γ = ((accTau τ₀ γ N)⁻¹ - (N : ℝ) * γ) +
      ∑ j ∈ Finset.range (k - N),
        (((accTau τ₀ γ (N + j + 1))⁻¹ - (accTau τ₀ γ (N + j))⁻¹) - γ) := by
    rw [Finset.sum_sub_distrib, show ∑ j ∈ Finset.range (k - N), ((accTau τ₀ γ (N + j + 1))⁻¹ -
        (accTau τ₀ γ (N + j))⁻¹) = (accTau τ₀ γ k)⁻¹ - (accTau τ₀ γ N)⁻¹ by
        simpa [add_assoc] using hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_sub hkN]; ring
  have hsum_le : |∑ j ∈ Finset.range (k - N), (((accTau τ₀ γ (N + j + 1))⁻¹ -
      (accTau τ₀ γ (N + j))⁻¹) - γ)| ≤ (k : ℝ) * ((ε / 2) * γ) := by
    have h2 : ∑ j ∈ Finset.range (k - N),
        |((accTau τ₀ γ (N + j + 1))⁻¹ - (accTau τ₀ γ (N + j))⁻¹) - γ| ≤
        ∑ _ ∈ Finset.range (k - N), (ε / 2) * γ :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [← Real.dist_eq]; exact (hN (N + j) (Nat.le_add_right N j)).le
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    exact (Finset.abs_sum_le_sum_abs _ _).trans (h2.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (Nat.sub_le k N)) (by positivity)))
  have hK1_lt := (div_lt_iff₀ (by positivity : 0 < (ε / 2) * γ)).1
    (hK₁.trans_le (Nat.cast_le.2 ((le_max_right _ _).trans hk)))
  rw [Real.dist_eq, show (accTau τ₀ γ k)⁻¹ / ((k : ℝ) * γ) - 1 =
    ((accTau τ₀ γ k)⁻¹ - (k : ℝ) * γ) / ((k : ℝ) * γ) by field_simp [hk_pos.ne', hγ.ne'],
    abs_div, abs_of_pos (mul_pos hk_pos hγ), div_lt_iff₀ (mul_pos hk_pos hγ)]
  linarith [heq ▸ (abs_add_le _ _).trans (add_le_add le_rfl hsum_le)]

/-- Step-size asymptotic `k γ τ_k → 1` (`τ_k ~ 1 / (γ k)`), proved from the `accTau` recurrence.
-/
theorem tendsto_nat_mul_gamma_mul_accTau {τ₀ γ : ℝ} (hτ₀ : 0 < τ₀) (hγ : 0 < γ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * γ * accTau τ₀ γ k) atTop (𝓝 1) := by
  have hinv := (tendsto_accTau_inv_div_nat_mul_gamma hτ₀ hγ).inv₀ one_ne_zero
  rw [inv_one] at hinv; exact hinv.congr fun k ↦ by rw [inv_div, div_inv_eq_mul, mul_comm]

/-- Leading asymptotic upper bound from Theorem 4.5 (L1091, Eq. (50)). -/
@[expose] noncomputable def accAsympBound (C γ β D₀ δ : ℝ) (n : ℕ) : ℝ :=
  (1 / (γ ^ 2 * (n : ℝ) ^ 2)) * (D₀ + C * γ * Real.sqrt (β * D₀) * δ * (n : ℝ) ^ 2 +
    (1 / 2 : ℝ) * C ^ 2 * β * γ ^ 2 * δ ^ 2 * (n : ℝ) ^ 4)

theorem accAsympBound_def (C γ β D₀ δ : ℝ) (n : ℕ) :
    accAsympBound C γ β D₀ δ n =
      (1 / (γ ^ 2 * (n : ℝ) ^ 2)) * (D₀ + C * γ * Real.sqrt (β * D₀) * δ * (n : ℝ) ^ 2 +
        (1 / 2 : ℝ) * C ^ 2 * β * γ ^ 2 * δ ^ 2 * (n : ℝ) ^ 4) := rfl

private lemma two_mul_sum_Icc_mul_prefix (a : ℕ → ℝ) :
    ∀ n : ℕ, 2 * ∑ k ∈ Finset.Icc 1 n, a k * ∑ i ∈ Finset.Icc 1 k, a i =
      (∑ k ∈ Finset.Icc 1 n, a k) ^ 2 + ∑ k ∈ Finset.Icc 1 n, a k ^ 2
  | 0 => by simp
  | n + 1 => by
      have ih := two_mul_sum_Icc_mul_prefix a n
      rw [Finset.sum_Icc_succ_top n.succ_pos, Finset.sum_Icc_succ_top n.succ_pos,
        Finset.sum_Icc_succ_top n.succ_pos]; linarith

private lemma sum_Icc_accTau_inv_le {τ₀ γ : ℝ} (hτ₀ : 0 < τ₀) (hγ : 0 < γ) :
    ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (accTau τ₀ γ (k - 1))⁻¹ ≤ (n : ℝ) * τ₀⁻¹ + γ * (n : ℝ) ^ 2 / 2
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_Icc_succ_top n.succ_pos, Nat.add_sub_cancel]
      have := sum_Icc_accTau_inv_le hτ₀ hγ n; have := accTau_inv_le hτ₀ hγ n; push_cast; linarith

/-- Uniform asymptotic bounds on `τ_n²`, `∑_{k=1}^n τ_{k-1}⁻¹`, and `∑_{k=1}^n τ_{k-1}⁻¹ ∑_{i=1}^k
τ_{i-1}⁻¹`. -/
theorem accTau_asymp_sum_bounds {τ₀ γ ε : ℝ} (hτ₀ : 0 < τ₀) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      (accTau τ₀ γ n) ^ 2 ≤ (1 + ε) / (γ ^ 2 * (n : ℝ) ^ 2) ∧
        ∑ k ∈ Finset.Icc 1 n, (accTau τ₀ γ (k - 1))⁻¹ ≤ (1 + ε) * (γ * (n : ℝ) ^ 2 / 2) ∧
        ∑ k ∈ Finset.Icc 1 n, (accTau τ₀ γ (k - 1))⁻¹ *
          ∑ i ∈ Finset.Icc 1 k, (accTau τ₀ γ (i - 1))⁻¹ ≤ (1 + ε) * (γ ^ 2 * (n : ℝ) ^ 4 / 8) := by
  set ε₁ := min ε 1; have hε₁ : 0 < ε₁ := lt_min hε zero_lt_one
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1
    (by simpa using (tendsto_nat_mul_gamma_mul_accTau hτ₀ hγ).pow 2) ε₁ hε₁
  refine ⟨max 1 (max N₁ (max (Nat.ceil (8 / (ε₁ * γ * τ₀))) (Nat.ceil (64 / ε₁)))),
    le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hn_ceil : max (Nat.ceil (8 / (ε₁ * γ * τ₀))) (Nat.ceil (64 / ε₁)) ≤ n :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hτn_sq : (accTau τ₀ γ n) ^ 2 ≤ (1 + ε) / (γ ^ 2 * (n : ℝ) ^ 2) := by
    have hd := hN₁ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
    rw [Real.dist_eq, abs_lt] at hd
    rw [show (accTau τ₀ γ n) ^ 2 = ((n : ℝ) * γ * accTau τ₀ γ n) ^ 2 / (γ ^ 2 * (n : ℝ) ^ 2) by
      field_simp [hγ.ne', hn_pos.ne']]
    exact div_le_div_of_nonneg_right (by linarith [min_le_left ε 1]) (by positivity)
  have h8' : 8 * τ₀⁻¹ ≤ (n : ℝ) * (ε₁ * γ) := by
    have := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).1
      (Nat.ceil_le.1 ((le_max_left _ _).trans hn_ceil))) (inv_nonneg.2 hτ₀.le)
    rwa [mul_assoc, mul_assoc, mul_inv_cancel₀ hτ₀.ne', mul_one] at this
  have hτ_inv : (n : ℝ) * τ₀⁻¹ ≤ (ε₁ / 4) * (γ * (n : ℝ) ^ 2 / 2) := by nlinarith [hn_pos]
  have hτ_le_nγ : τ₀⁻¹ ≤ (n : ℝ) * γ := by nlinarith [min_le_right ε 1, hn_pos, hγ, inv_pos.2 hτ₀]
  let a : ℕ → ℝ := fun k ↦ (accTau τ₀ γ (k - 1))⁻¹
  have hS1_tight : ∑ k ∈ Finset.Icc 1 n, a k ≤ (1 + ε₁ / 4) * (γ * (n : ℝ) ^ 2 / 2) := by
    linarith [sum_Icc_accTau_inv_le hτ₀ hγ n]
  have hsq_sum : ∑ k ∈ Finset.Icc 1 n, a k ^ 2 ≤ 4 * γ ^ 2 * (n : ℝ) ^ 3 := by
    have h1 : ∑ k ∈ Finset.Icc 1 n, a k ^ 2 ≤ ∑ _ ∈ Finset.Icc 1 n, (2 * (n : ℝ) * γ) ^ 2 :=
      Finset.sum_le_sum fun k hk ↦ pow_le_pow_left₀ (inv_nonneg.2 (accTau_pos hτ₀ hγ _).le)
        (by linarith [accTau_inv_le hτ₀ hγ (k - 1), mul_le_mul_of_nonneg_right (Nat.cast_le.2
          (by have := (Finset.mem_Icc.1 hk).2; omega) : ((k - 1 : ℕ) : ℝ) ≤ n) hγ.le]) 2
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
    exact h1.trans_eq (by ring)
  have hsq_bound : 4 * γ ^ 2 * (n : ℝ) ^ 3 ≤ (ε₁ / 4) * (γ ^ 2 * (n : ℝ) ^ 4 / 4) := by
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hε₁).1 (Nat.ceil_le.1
      ((le_max_right _ _).trans hn_ceil))) (by positivity : 0 ≤ γ ^ 2 * (n : ℝ) ^ 3)]
  have hS1_sq : (∑ k ∈ Finset.Icc 1 n, a k) ^ 2 ≤ (1 + ε₁ / 4) ^ 2 * (γ ^ 2 * (n : ℝ) ^ 4 / 4) :=
    (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ inv_nonneg.2 (accTau_pos hτ₀ hγ _).le)
      hS1_tight 2).trans_eq (by ring)
  have hmul_ε : ((1 + ε₁ / 4) ^ 2 + ε₁ / 4) * (γ ^ 2 * (n : ℝ) ^ 4 / 4) ≤
      (1 + ε₁) * (γ ^ 2 * (n : ℝ) ^ 4 / 4) :=
    mul_le_mul_of_nonneg_right (by nlinarith [min_le_right ε 1]) (by positivity)
  rw [add_mul] at hmul_ε
  have h3_tight : ∑ k ∈ Finset.Icc 1 n, a k * ∑ i ∈ Finset.Icc 1 k, a i ≤
      (1 + ε₁) * (γ ^ 2 * (n : ℝ) ^ 4 / 8) := by
    have := two_mul_sum_Icc_mul_prefix a n
    linarith [show (1 + ε₁) * (γ ^ 2 * (n : ℝ) ^ 4 / 4) =
      2 * ((1 + ε₁) * (γ ^ 2 * (n : ℝ) ^ 4 / 8)) by ring]
  exact ⟨hτn_sq, hS1_tight.trans (mul_le_mul_of_nonneg_right (by linarith [min_le_left ε 1])
    (by positivity)), h3_tight.trans (mul_le_mul_of_nonneg_right (by linarith [min_le_left ε 1])
    (by positivity))⟩

/-- Helper indexing `x_{-1} = x_0` for `k = 0` and `x_{k-1}` for `k ≥ 1`. -/
def prevOrInit {α : Type*} (x : ℕ → α) (k : ℕ) : α := if k = 0 then x 0 else x (k - 1)
/-- Helper indexing `τ_{-1} = τ₀` for `k = 0` and `τ_{k-1}` for `k ≥ 1`. -/
@[expose] noncomputable def tauPrevOrInit (τ₀ γ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then τ₀ else accTau τ₀ γ (k - 1)
theorem tauPrevOrInit_def (τ₀ γ : ℝ) (k : ℕ) :
    tauPrevOrInit τ₀ γ k = if k = 0 then τ₀ else accTau τ₀ γ (k - 1) := rfl
lemma tauPrevOrInit_pos {τ₀ γ : ℝ} (hτ₀ : 0 < τ₀) (hγ : 0 < γ) (k : ℕ) :
    0 < tauPrevOrInit τ₀ γ k := by
  by_cases hk : k = 0 <;> simp [tauPrevOrInit, hk, hτ₀, accTau_pos, hγ]

private lemma accUTilde_eq_prevOrInit (K : X →L[ℝ] Y) (R : X → EReal) (Hfs_conj : Y → EReal)
    {τ₀ σ₀ γ : ℝ} (hτ₀ : 0 < τ₀) (hγ : 0 < γ) (u₀ : X) (v₀ : Y) (k : ℕ) :
    let u := accU K R Hfs_conj τ₀ σ₀ γ u₀ v₀
    accUTilde K R Hfs_conj τ₀ σ₀ γ u₀ v₀ k =
      u k + (accTau τ₀ γ k / tauPrevOrInit τ₀ γ k) • (u k - prevOrInit u k) := by
  intro u; cases k with
  | zero => simp [prevOrInit, u]
  | succ m =>
      have hdiv : accTau τ₀ γ (m + 1) / tauPrevOrInit τ₀ γ (m + 1) = accTheta τ₀ γ m := by
        simp [tauPrevOrInit, accTau_succ_eq_mul_accTheta, (accTau_pos hτ₀ hγ m).ne']
      rw [show accUTilde K R Hfs_conj τ₀ σ₀ γ u₀ v₀ (m + 1) =
        u (m + 1) + accTheta τ₀ γ m • (u (m + 1) - u m) from accUTilde_succ _ _ _ _ _ _ _ _ m,
        ← hdiv]; simp [prevOrInit]

private lemma young_sq_div {a b s : ℝ} (hs : 0 < s) : a * b ≤ b ^ 2 / (2 * s) + a ^ 2 * s / 2 := by
  have h2 := two_mul_le_add_sq (a * Real.sqrt s) (b / Real.sqrt s)
  rw [mul_pow, div_pow, Real.sq_sqrt hs.le, show 2 * (a * Real.sqrt s) * (b / Real.sqrt s) =
    2 * a * b by field_simp [(Real.sqrt_pos.2 hs).ne']] at h2
  linarith [show b ^ 2 / s = 2 * (b ^ 2 / (2 * s)) by ring]

private lemma acc_recursive_step_real {A dV_cur dV_next dV_diff dU_cur dU_next dU_diff dU_prev
    ipCur ipPrev ipCross normV_next τk τk1 σk σk1 τprev γ C δ normKsq : ℝ}
    (hτk : 0 < τk) (hτk1 : 0 < τk1) (hσk : 0 < σk) (hτprev : 0 < τprev)
    (hstep : τk * σk * normKsq ≤ 1) (hdU_prev : 0 ≤ dU_prev) (hprod : σk1 * τk1 = σk * τk)
    (htau_sq : τk1 ^ 2 * (1 + 2 * γ * τk) = τk ^ 2)
    (hstep1 : A + (ipCur - ipCross) + (1 / σk) * (dV_diff / 2 + dV_next / 2 - dV_cur / 2) +
        (1 / τk) * (dU_diff / 2 + dU_next / 2 - dU_cur / 2) + (γ / 2) * dU_next ≤ 0)
    (hsplit : (γ / 2) * dU_next - C * δ * normV_next ≤ A) (hyoung : ipCross ≤ dV_diff / (2 * σk) +
        (τk / τprev) ^ 2 * normKsq * dU_prev * σk / 2 + (τk / τprev) * ipPrev) :
    (dV_next / σk1 + dU_next / τk1) / τk1 + (2 / τk) * ipCur - (2 / τprev) * ipPrev -
        τprev⁻¹ ^ 2 * dU_prev + dU_diff / τk ^ 2 - 2 * C * δ * normV_next / τk ≤
      (dV_cur / σk + dU_cur / τk) / τk := by
  have hcomb : dV_next / σk + (1 / τk + 2 * γ) * dU_next + 2 * ipCur - 2 * (τk / τprev) * ipPrev -
      (τk / τprev) ^ 2 * normKsq * dU_prev * σk + dU_diff / τk - 2 * C * δ * normV_next ≤
      dV_cur / σk + dU_cur / τk := by
    rw [show (1 / σk) * (dV_diff / 2 + dV_next / 2 - dV_cur / 2) = dV_diff / (2 * σk) +
        (1 / 2) * (dV_next / σk) - (1 / 2) * (dV_cur / σk) by ring,
      show (1 / τk) * (dU_diff / 2 + dU_next / 2 - dU_cur / 2) = (1 / 2) * (dU_diff / τk) +
        (1 / 2) * (dU_next / τk) - (1 / 2) * (dU_cur / τk) by ring] at hstep1
    linarith [show (1 / τk + 2 * γ) * dU_next = dU_next / τk + 2 * γ * dU_next by ring]
  have hdiv := div_le_div_of_nonneg_right hcomb hτk.le
  have h12 : 1 + 2 * γ * τk ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at htau_sq; exact (sq_pos_of_pos hτk).ne' htau_sq.symm
  have hu_id : ((1 / τk + 2 * γ) * dU_next) / τk = (dU_next / τk1) / τk1 := by
    rw [show ((1 / τk + 2 * γ) * dU_next) / τk = dU_next * (1 + 2 * γ * τk) / τk ^ 2 by
      field_simp [hτk.ne'], ← htau_sq]; field_simp [hτk1.ne', h12]
  have hprod_le : ((τk / τprev) ^ 2 * normKsq * dU_prev * σk) / τk ≤ τprev⁻¹ ^ 2 * dU_prev := by
    rw [show ((τk / τprev) ^ 2 * normKsq * dU_prev * σk) / τk =
      (τk * σk * normKsq) * (τprev⁻¹ ^ 2 * dU_prev) by field_simp [hτk.ne', hτprev.ne']]
    exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) hdU_prev) hstep
  rw [show (dV_next / σk1 + dU_next / τk1) / τk1 =
    (dV_next / σk) / τk + ((1 / τk + 2 * γ) * dU_next) / τk by rw [add_div, hu_id, div_div, hprod,
      ← div_div], add_div]; simp only [add_div, sub_div] at hdiv
  linarith [hdiv, hprod_le, show (2 * ipCur) / τk = (2 / τk) * ipCur by ring,
    show (2 * (τk / τprev) * ipPrev) / τk = (2 / τprev) * ipPrev by
      field_simp [hτk.ne', hτprev.ne'], show (dU_diff / τk) / τk = dU_diff / τk ^ 2 by ring]

end AsymptoticPrelims

/-! ### Recursive bounds, norm estimates, and Main Theorem 4.5 -/

section MainPDHG

private lemma sum_range_succ_eq_Icc {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, f (k + 1) = ∑ k ∈ Finset.Icc 1 n, f k
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, sum_range_succ_eq_Icc f n, Finset.sum_Icc_succ_top n.succ_pos]

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (K : X →L[ℝ] Y) {R : X → EReal} {Hf : Y → EReal} {γ : ℝ}
  (hR : VariationalAnalysis.InGamma0 R) (hHf : VariationalAnalysis.InGamma0 Hf)
  (hR_sc : IsStronglyConvexSubgrad R γ) {uDag : X} {vDag : Y}
  (hSC : SourceCondition K R (fun _ ↦ 0) uDag vDag)
  (hvDag : vDag ∈ TauCeti.subdifferential (innerₗ Y) Hf (K uDag))
  {τ₀ σ₀ : ℝ} (hτ₀ : 0 < τ₀) (hσ₀ : 0 < σ₀) (hstep : τ₀ * σ₀ * ‖K‖ ^ 2 < 1)
  (u₀ : X) (v₀ : Y)

include hR hHf hR_sc hSC hvDag hτ₀ hσ₀ hstep u₀ v₀

/-- Lemma 4.2 (L917–923): one-step weighted recursive inequality for Algorithm 2 (L839,
using `u⁻¹ = u⁰` at `k = 0`). -/
theorem acc_recursive_ineq {Hfs : Y → EReal} (hHfs : VariationalAnalysis.InGamma0 Hfs) {C δ : ℝ}
    (hA8 : NoisyDualStability Hf Hfs
      (accV K R (TauCeti.fenchelConjugate (innerₗ Y) Hfs) τ₀ σ₀ γ u₀ v₀) vDag C δ) (k : ℕ) :
    let Hfs_conj := TauCeti.fenchelConjugate (innerₗ Y) Hfs
    let u := accU K R Hfs_conj τ₀ σ₀ γ u₀ v₀
    let v := accV K R Hfs_conj τ₀ σ₀ γ u₀ v₀
    accDelta τ₀ σ₀ γ u v uDag vDag (k + 1) / accTau τ₀ γ (k + 1) +
        (2 / accTau τ₀ γ k) * ⟪K (u (k + 1) - u k), v (k + 1) - vDag⟫_ℝ -
        (2 / tauPrevOrInit τ₀ γ k) * ⟪K (u k - prevOrInit u k), v k - vDag⟫_ℝ -
        (tauPrevOrInit τ₀ γ k)⁻¹ ^ 2 * ‖u k - prevOrInit u k‖ ^ 2 +
        ‖u k - u (k + 1)‖ ^ 2 / (accTau τ₀ γ k) ^ 2 -
        2 * C * δ * ‖v (k + 1) - vDag‖ / accTau τ₀ γ k ≤
      accDelta τ₀ σ₀ γ u v uDag vDag k / accTau τ₀ γ k := by
  intro Hfs_conj u v; have hγ := hR_sc.pos; set uTilde := accUTilde K R Hfs_conj τ₀ σ₀ γ u₀ v₀ k
  have hHfs_reg := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hHfs.1 hHfs.2.2 hHfs.2.1
  have hHfs_in : VariationalAnalysis.InGamma0 Hfs_conj := ⟨hHfs_reg.1, hHfs_reg.2.2, hHfs_reg.2.1⟩
  have hSC_R : -(K.adjoint vDag) ∈ TauCeti.subdifferential (innerₗ X) R uDag := by
    rw [sourceCondition_iff] at hSC; simpa using hSC
  have hσk := accSigma_pos hτ₀ hσ₀ hγ k; have hτk := accTau_pos hτ₀ hγ k
  have hσk_nn := Real.toNNReal_pos.2 hσk; have hτk_nn := Real.toNNReal_pos.2 hτk
  have hstep1 := lemma_non_acc K hHfs_in hR hR_sc hσk_nn hτk_nn (u k) uTilde uDag (v k)
    (v (k + 1)) vDag hA8.2.1 (TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hSC_R)
  dsimp only at hstep1
  rw [Real.coe_toNNReal _ hσk.le, Real.coe_toNNReal _ hτk.le, ← accV_succ, ← accU_succ] at hstep1
  have hv_breg := bregmanDiv_nonneg_of_mem_subdifferential (innerₗ Y)
    ((mem_subdifferential_exact_iff_conjugate hHf K uDag vDag).1 hvDag)
    (hA8.2.2 (k + 1) k.succ_pos).1
  rw [bregmanDiv_def, innerₗ_apply_apply, real_inner_comm] at hv_breg
  have hu_ne := (lemma_non_acc_ne_top hHfs_in hR K hσk_nn hτk_nn (u k) uTilde (v k) (v (k + 1))).2
  rw [Real.coe_toNNReal _ hτk.le, ← accU_succ] at hu_ne
  have hu_breg := hR_sc.toReal_add_inner_add_sq_le hSC_R hu_ne; rw [inner_neg_left] at hu_breg
  have hsplit : (γ / 2) * ‖uDag - u (k + 1)‖ ^ 2 - C * δ * ‖v (k + 1) - vDag‖ ≤
      (Hfs_conj (v (k + 1))).toReal - (Hfs_conj vDag).toReal - ⟪K uDag, v (k + 1) - vDag⟫_ℝ +
        (R (u (k + 1))).toReal - (R uDag).toReal + ⟪K.adjoint vDag, u (k + 1) - uDag⟫_ℝ := by
    rw [norm_sub_rev uDag (u (k + 1))]; linarith [hv_breg, hu_breg, (hA8.2.2 (k + 1) k.succ_pos).2]
  set θPrev : ℝ := accTau τ₀ γ k / tauPrevOrInit τ₀ γ k
  have htilde := accUTilde_eq_prevOrInit K R Hfs_conj (σ₀ := σ₀) hτ₀ hγ u₀ v₀ k
  have hcross_u : ⟪K (u (k + 1) - uTilde), v (k + 1) - vDag⟫_ℝ =
      ⟪K (u (k + 1) - u k), v (k + 1) - vDag⟫_ℝ -
        θPrev * ⟪K (u k - prevOrInit u k), v (k + 1) - vDag⟫_ℝ := by
    rw [show u (k + 1) - uTilde = (u (k + 1) - u k) - θPrev • (u k - prevOrInit u k) by
      dsimp only [u, uTilde] at htilde ⊢; rw [htilde]; abel, map_sub, map_smul, inner_sub_left,
      real_inner_smul_left]
  rw [hcross_u, show v (k + 1) - v (k + 1) = 0 by abel, inner_zero_right, sub_zero] at hstep1
  have hyoung : θPrev * ⟪K (u k - prevOrInit u k), v (k + 1) - vDag⟫_ℝ ≤
      ‖v k - v (k + 1)‖ ^ 2 / (2 * accSigma τ₀ σ₀ γ k) +
        θPrev ^ 2 * ‖K‖ ^ 2 * ‖u k - prevOrInit u k‖ ^ 2 * accSigma τ₀ σ₀ γ k / 2 +
        θPrev * ⟪K (u k - prevOrInit u k), v k - vDag⟫_ℝ := by
    have hcs : ⟪K (u k - prevOrInit u k), v (k + 1) - v k⟫_ℝ ≤
        ‖K‖ * ‖u k - prevOrInit u k‖ * ‖v k - v (k + 1)‖ := by
      rw [norm_sub_rev (v k) (v (k + 1))]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (K.le_opNorm _)
        (norm_nonneg _))
    have hy := young_sq_div (a := θPrev * ‖K‖ * ‖u k - prevOrInit u k‖) (b := ‖v k - v (k + 1)‖) hσk
    rw [show ⟪K (u k - prevOrInit u k), v (k + 1) - vDag⟫_ℝ =
        ⟪K (u k - prevOrInit u k), v (k + 1) - v k⟫_ℝ +
          ⟪K (u k - prevOrInit u k), v k - vDag⟫_ℝ by rw [← inner_add_right, sub_add_sub_cancel],
      mul_add]
    have := mul_le_mul_of_nonneg_left hcs (div_nonneg hτk.le (tauPrevOrInit_pos hτ₀ hγ k).le)
    linarith [show (θPrev * ‖K‖ * ‖u k - prevOrInit u k‖) ^ 2 * accSigma τ₀ σ₀ γ k / 2 =
      θPrev ^ 2 * ‖K‖ ^ 2 * ‖u k - prevOrInit u k‖ ^ 2 * accSigma τ₀ σ₀ γ k / 2 by ring]
  have htau_sq : accTau τ₀ γ (k + 1) ^ 2 * (1 + 2 * γ * accTau τ₀ γ k) = accTau τ₀ γ k ^ 2 := by
    rw [accTau_succ, div_pow, Real.sq_sqrt (by nlinarith)]
    field_simp [show 1 + 2 * γ * accTau τ₀ γ k ≠ 0 by positivity]
  rw [accDelta_def, accDelta_def]
  exact acc_recursive_step_real (σk1 := accSigma τ₀ σ₀ γ (k + 1)) hτk (accTau_pos hτ₀ hγ (k + 1))
    hσk (tauPrevOrInit_pos hτ₀ hγ k) (by rw [accTau_mul_accSigma hτ₀ hγ k]; exact hstep.le)
    (sq_nonneg _) (by rw [accSigma_mul_accTau hτ₀ hγ, accSigma_mul_accTau hτ₀ hγ])
    htau_sq hstep1 hsplit hyoung

/-- Equation (47): intermediate estimate for `‖v† - v^n‖^2` and
`‖u† - u^n‖^2` for all `n ≥ 1`. -/
theorem acc_norm_ineq {Hfs : Y → EReal} (hHfs : VariationalAnalysis.InGamma0 Hfs) {C δ : ℝ}
    (hA8 : NoisyDualStability Hf Hfs
      (accV K R (TauCeti.fenchelConjugate (innerₗ Y) Hfs) τ₀ σ₀ γ u₀ v₀) vDag C δ)
    {n : ℕ} (hn : 1 ≤ n) :
    let Hfs_conj := TauCeti.fenchelConjugate (innerₗ Y) Hfs
    let u := accU K R Hfs_conj τ₀ σ₀ γ u₀ v₀
    let v := accV K R Hfs_conj τ₀ σ₀ γ u₀ v₀
    (1 - ‖K‖ ^ 2 * accSigma τ₀ σ₀ γ n * accTau τ₀ γ n) /
        (accSigma τ₀ σ₀ γ n * accTau τ₀ γ n) * ‖vDag - v n‖ ^ 2 +
        ‖uDag - u n‖ ^ 2 / (accTau τ₀ γ n) ^ 2 ≤
      accDelta τ₀ σ₀ γ u v uDag vDag 0 / τ₀ +
        2 * C * δ * ∑ k ∈ Finset.Icc 1 n, ‖v k - vDag‖ / accTau τ₀ γ (k - 1) := by
  intro Hfs_conj u v; have hγ := hR_sc.pos
  let fD : ℕ → ℝ := fun k ↦ accDelta τ₀ σ₀ γ u v uDag vDag k / accTau τ₀ γ k
  let fC : ℕ → ℝ := fun k ↦ (2 / tauPrevOrInit τ₀ γ k) * ⟪K (u k - prevOrInit u k), v k - vDag⟫_ℝ
  let fU : ℕ → ℝ := fun k ↦ (tauPrevOrInit τ₀ γ k)⁻¹ ^ 2 * ‖u k - prevOrInit u k‖ ^ 2
  have hstep_k (k : ℕ) : fD (k + 1) - fD k + (fC (k + 1) - fC k) + (fU (k + 1) - fU k) ≤
      2 * C * δ * ‖v (k + 1) - vDag‖ / accTau τ₀ γ k := by
    have hr := acc_recursive_ineq K hR hHf hR_sc hSC hvDag hτ₀ hσ₀ hstep u₀ v₀ hHfs hA8 k
    have hc1 : fC (k + 1) = (2 / accTau τ₀ γ k) * ⟪K (u (k + 1) - u k), v (k + 1) - vDag⟫_ℝ := by
      simp [fC, tauPrevOrInit, prevOrInit]
    have hu1 : fU (k + 1) = ‖u k - u (k + 1)‖ ^ 2 / (accTau τ₀ γ k) ^ 2 := by
      simp [fU, tauPrevOrInit, prevOrInit, norm_sub_rev (u (k + 1)) (u k), div_eq_mul_inv]; ring
    dsimp only [fD] at *; linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦ hstep_k k
  simp only [Finset.sum_add_distrib, Finset.sum_range_sub] at hsum
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.1 hn
  have hfC_n : fC n = (2 / accTau τ₀ γ (n - 1)) * ⟪K (u n - u (n - 1)), v n - vDag⟫_ℝ := by
    simp [fC, tauPrevOrInit, prevOrInit, hn0]
  have hfU_n : fU n = ‖u (n - 1) - u n‖ ^ 2 / (accTau τ₀ γ (n - 1)) ^ 2 := by
    simp [fU, tauPrevOrInit, prevOrInit, hn0, norm_sub_rev (u n) (u (n - 1)), div_eq_mul_inv]; ring
  have hsum_icc : ∑ k ∈ Finset.range n, (2 * C * δ * ‖v (k + 1) - vDag‖ / accTau τ₀ γ k) =
      2 * C * δ * ∑ k ∈ Finset.Icc 1 n, ‖v k - vDag‖ / accTau τ₀ γ (k - 1) := by
    simp_rw [mul_div_assoc, ← Finset.mul_sum]
    rw [← sum_range_succ_eq_Icc (fun k ↦ ‖v k - vDag‖ / accTau τ₀ γ (k - 1)) n]; simp
  rw [show fC 0 = 0 by simp [fC, prevOrInit], show fU 0 = 0 by simp [fU, prevOrInit],
    sub_zero, sub_zero, hfC_n, hfU_n, hsum_icc] at hsum
  have hyoung_n : -((2 / accTau τ₀ γ (n - 1)) * ⟪K (u n - u (n - 1)), v n - vDag⟫_ℝ) ≤
      ‖u (n - 1) - u n‖ ^ 2 / (accTau τ₀ γ (n - 1)) ^ 2 + ‖K‖ ^ 2 * ‖vDag - v n‖ ^ 2 := by
    have hτn1 := accTau_pos hτ₀ hγ (n - 1)
    have h0 : ⟪K (u (n - 1) - u n), v n - vDag⟫_ℝ ≤ ‖K‖ * ‖u (n - 1) - u n‖ * ‖vDag - v n‖ := by
      rw [norm_sub_rev vDag (v n)]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (K.le_opNorm _)
        (norm_nonneg _))
    have h2 := two_mul_le_add_sq (‖u (n - 1) - u n‖ / accTau τ₀ γ (n - 1)) (‖K‖ * ‖vDag - v n‖)
    rw [div_pow, mul_pow] at h2
    have hmul := mul_le_mul_of_nonneg_left h0 (div_nonneg zero_le_two hτn1.le)
    rw [show -((2 / accTau τ₀ γ (n - 1)) * ⟪K (u n - u (n - 1)), v n - vDag⟫_ℝ) =
        (2 / accTau τ₀ γ (n - 1)) * ⟪K (u (n - 1) - u n), v n - vDag⟫_ℝ by
      rw [← mul_neg, ← inner_neg_left, ← map_neg, neg_sub]]
    linarith [show (2 / accTau τ₀ γ (n - 1)) * (‖K‖ * ‖u (n - 1) - u n‖ * ‖vDag - v n‖) =
      2 * (‖u (n - 1) - u n‖ / accTau τ₀ γ (n - 1)) * (‖K‖ * ‖vDag - v n‖) by ring]
  have hfD_n : fD n = ‖vDag - v n‖ ^ 2 / (accSigma τ₀ σ₀ γ n * accTau τ₀ γ n) +
      ‖uDag - u n‖ ^ 2 / (accTau τ₀ γ n) ^ 2 := by dsimp only [fD]; rw [accDelta_def]; ring
  have hlhs : (1 - ‖K‖ ^ 2 * accSigma τ₀ σ₀ γ n * accTau τ₀ γ n) /
      (accSigma τ₀ σ₀ γ n * accTau τ₀ γ n) * ‖vDag - v n‖ ^ 2 =
      ‖vDag - v n‖ ^ 2 / (accSigma τ₀ σ₀ γ n * accTau τ₀ γ n) - ‖K‖ ^ 2 * ‖vDag - v n‖ ^ 2 := by
    field_simp [(accSigma_pos hτ₀ hσ₀ hγ n).ne', (accTau_pos hτ₀ hγ n).ne']
  rw [hfD_n, show fD 0 = accDelta τ₀ σ₀ γ u v uDag vDag 0 / τ₀ by simp [fD]] at hsum; linarith

/-- Equation (48): uniform upper bound on `‖v† - v^n‖` via `lemma_schmidt`
for all `n ≥ 1`. -/
theorem acc_dual_norm_le {Hfs : Y → EReal} (hHfs : VariationalAnalysis.InGamma0 Hfs) {C δ : ℝ}
    (hδ : 0 ≤ δ) (hA8 : NoisyDualStability Hf Hfs
      (accV K R (TauCeti.fenchelConjugate (innerₗ Y) Hfs) τ₀ σ₀ γ u₀ v₀) vDag C δ)
    {n : ℕ} (hn : 1 ≤ n) :
    let Hfs_conj := TauCeti.fenchelConjugate (innerₗ Y) Hfs
    let u := accU K R Hfs_conj τ₀ σ₀ γ u₀ v₀
    let v := accV K R Hfs_conj τ₀ σ₀ γ u₀ v₀
    let β := accBeta K τ₀ σ₀
    ‖vDag - v n‖ ≤ 2 * C * δ * β * ∑ k ∈ Finset.Icc 1 n, (accTau τ₀ γ (k - 1))⁻¹ +
      Real.sqrt (β * (accDelta τ₀ σ₀ γ u v uDag vDag 0 / τ₀)) := by
  intro Hfs_conj u v β; have hγ := hR_sc.pos
  have hβ := accBeta_pos K hτ₀ hσ₀ hstep; have hC := hA8.1
  let a : ℕ → ℝ := fun k ↦ ‖vDag - v k‖
  let lam : ℕ → ℝ := fun k ↦ 2 * C * δ * β / accTau τ₀ γ (k - 1)
  let S : ℕ → ℝ := fun _ ↦ β * (accDelta τ₀ σ₀ γ u v uDag vDag 0 / τ₀)
  have hineq (m : ℕ) (hm : 1 ≤ m) : a m ^ 2 ≤ S m + ∑ k ∈ Finset.Icc 1 m, lam k * a k := by
    have hnorm := acc_norm_ineq K hR hHf hR_sc hSC hvDag hτ₀ hσ₀ hstep u₀ v₀ hHfs hA8 hm
    dsimp only at hnorm
    have hcoeff : (1 - ‖K‖ ^ 2 * accSigma τ₀ σ₀ γ m * accTau τ₀ γ m) /
        (accSigma τ₀ σ₀ γ m * accTau τ₀ γ m) = β⁻¹ := by
      dsimp only [β]; rw [mul_assoc (‖K‖ ^ 2), accSigma_mul_accTau hτ₀ hγ m, accBeta_def]
      field_simp [hτ₀.ne', hσ₀.ne']
    have hle1 : β⁻¹ * a m ^ 2 ≤ accDelta τ₀ σ₀ γ u v uDag vDag 0 / τ₀ +
        2 * C * δ * ∑ k ∈ Finset.Icc 1 m, ‖v k - vDag‖ / accTau τ₀ γ (k - 1) := by
      rw [← hcoeff]; exact (le_add_of_nonneg_right (by positivity :
        0 ≤ ‖uDag - u m‖ ^ 2 / (accTau τ₀ γ m) ^ 2)).trans hnorm
    have hmul := mul_le_mul_of_nonneg_left hle1 hβ.le
    rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul, mul_add] at hmul
    have hsum_eq : β * (2 * C * δ * ∑ k ∈ Finset.Icc 1 m, ‖v k - vDag‖ / accTau τ₀ γ (k - 1)) =
        ∑ k ∈ Finset.Icc 1 m, lam k * a k := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_sub_rev (v k) vDag]; dsimp only [lam, a]; ring
    dsimp only [S]; linarith
  have hsch := lemma_schmidt (fun _ _ ↦ norm_nonneg _)
    (fun m _ ↦ div_nonneg (by positivity) (accTau_pos hτ₀ hγ (m - 1)).le)
    (fun _ _ _ _ ↦ le_rfl) hineq n hn
  set L : ℝ := ∑ k ∈ Finset.Icc 1 n, lam k
  have hL_nn : 0 ≤ L :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (by positivity) (accTau_pos hτ₀ hγ (k - 1)).le
  have hS_nn : 0 ≤ S n :=
    mul_nonneg hβ.le (div_nonneg (accDelta_nonneg hτ₀ hσ₀ hγ u v uDag vDag 0) hτ₀.le)
  have hsqrt : Real.sqrt (S n + ((1 / 2 : ℝ) * L) ^ 2) ≤ Real.sqrt (S n) + (1 / 2 : ℝ) * L :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sqrt_nonneg (S n), Real.sq_sqrt hS_nn]⟩
  have hL_eq : L = 2 * C * δ * β * ∑ k ∈ Finset.Icc 1 n, (accTau τ₀ γ (k - 1))⁻¹ := by
    dsimp only [L, lam]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp only [a, S] at hsch hsqrt; linarith

/-- Equation (51): exact non-asymptotic squared primal error bound for Algorithm 2 (L839)
for all `n ≥ 1`. -/
theorem acc_primal_norm_sq_le {Hfs : Y → EReal} (hHfs : VariationalAnalysis.InGamma0 Hfs) {C δ : ℝ}
    (hδ : 0 ≤ δ) (hA8 : NoisyDualStability Hf Hfs
      (accV K R (TauCeti.fenchelConjugate (innerₗ Y) Hfs) τ₀ σ₀ γ u₀ v₀) vDag C δ)
    {n : ℕ} (hn : 1 ≤ n) :
    let Hfs_conj := TauCeti.fenchelConjugate (innerₗ Y) Hfs
    let u := accU K R Hfs_conj τ₀ σ₀ γ u₀ v₀
    let v := accV K R Hfs_conj τ₀ σ₀ γ u₀ v₀
    let β := accBeta K τ₀ σ₀
    let D₀ := accDelta τ₀ σ₀ γ u v uDag vDag 0 / τ₀
    ‖uDag - u n‖ ^ 2 ≤ (accTau τ₀ γ n) ^ 2 * (D₀ + 2 * C * δ * ∑ k ∈ Finset.Icc 1 n,
      (accTau τ₀ γ (k - 1))⁻¹ * (2 * C * δ * β * ∑ i ∈ Finset.Icc 1 k, (accTau τ₀ γ (i - 1))⁻¹ +
        Real.sqrt (β * D₀))) := by
  intro Hfs_conj u v β D₀; have hγ := hR_sc.pos
  have hnorm := acc_norm_ineq K hR hHf hR_sc hSC hvDag hτ₀ hσ₀ hstep u₀ v₀ hHfs hA8 hn
  dsimp only at hnorm
  have hv_nn : 0 ≤ (1 - ‖K‖ ^ 2 * accSigma τ₀ σ₀ γ n * accTau τ₀ γ n) /
      (accSigma τ₀ σ₀ γ n * accTau τ₀ γ n) * ‖vDag - v n‖ ^ 2 := by
    rw [mul_assoc (‖K‖ ^ 2), accSigma_mul_accTau hτ₀ hγ n]
    exact mul_nonneg (div_nonneg (sub_nonneg.2 (by linarith)) (mul_pos hσ₀ hτ₀).le) (sq_nonneg _)
  have hτn_sq : 0 < (accTau τ₀ γ n) ^ 2 := sq_pos_of_pos (accTau_pos hτ₀ hγ n)
  have hu_sq : ‖uDag - u n‖ ^ 2 ≤ (accTau τ₀ γ n) ^ 2 *
      (D₀ + 2 * C * δ * ∑ k ∈ Finset.Icc 1 n, ‖v k - vDag‖ / accTau τ₀ γ (k - 1)) := by
    rw [mul_comm]; exact (div_le_iff₀ hτn_sq).1 ((le_add_of_nonneg_left hv_nn).trans hnorm)
  have hC := hA8.1
  refine hu_sq.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity))) hτn_sq.le)
  rw [div_eq_inv_mul, norm_sub_rev (v k) vDag]
  exact mul_le_mul_of_nonneg_left (acc_dual_norm_le K hR hHf hR_sc hSC hvDag hτ₀ hσ₀ hstep u₀ v₀
    hHfs hδ hA8 (Finset.mem_Icc.1 hk).1) (inv_nonneg.2 (accTau_pos hτ₀ hγ (k - 1)).le)

/-- Theorem 4.5 (L1091, Eq. (50)): uniform asymptotic upper bound on
`‖u† - u^n‖^2` with `N₀` depending only on `τ₀`, `γ`, and `ε`. -/
theorem acc_primal_error_asymp_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (Hfs : Y → EReal) (C δ : ℝ),
      VariationalAnalysis.InGamma0 Hfs → 0 ≤ δ →
      NoisyDualStability Hf Hfs
        (accV K R (TauCeti.fenchelConjugate (innerₗ Y) Hfs) τ₀ σ₀ γ u₀ v₀) vDag C δ →
      ∀ n : ℕ, N₀ ≤ n →
        let u := accU K R (TauCeti.fenchelConjugate (innerₗ Y) Hfs) τ₀ σ₀ γ u₀ v₀
        let β := accBeta K τ₀ σ₀
        let D₀ := ‖vDag - v₀‖ ^ 2 / (σ₀ * τ₀) + ‖uDag - u₀‖ ^ 2 / τ₀ ^ 2
        ‖uDag - u n‖ ^ 2 ≤ (1 + ε) * accAsympBound C γ β D₀ δ n := by
  have hγ := hR_sc.pos; set ε₁ := min (ε / 3) 1
  have hε₁ : 0 < ε₁ := lt_min (by positivity) zero_lt_one
  obtain ⟨N₀, hN₀_one, hbounds⟩ := accTau_asymp_sum_bounds hτ₀ hγ hε₁
  refine ⟨N₀, hN₀_one, fun Hfs C δ hHfs hδ hA8 n hn ↦ ?_⟩; intro u β D₀
  have hC := hA8.1; have hβ := accBeta_pos K hτ₀ hσ₀ hstep; have hD₀ : 0 ≤ D₀ := by positivity
  have h1 := acc_primal_norm_sq_le K hR hHf hR_sc hSC hvDag hτ₀ hσ₀ hstep u₀ v₀ hHfs hδ hA8
    (hN₀_one.trans hn)
  dsimp only at h1; rw [accDelta_zero_div, accU_zero, accV_zero] at h1
  change ‖uDag - u n‖ ^ 2 ≤ (accTau τ₀ γ n) ^ 2 * _ at h1
  obtain ⟨hτn, hS1, hS2⟩ := hbounds n hn
  have hsum_exp : ∑ k ∈ Finset.Icc 1 n, (accTau τ₀ γ (k - 1))⁻¹ *
      (2 * C * δ * β * ∑ i ∈ Finset.Icc 1 k, (accTau τ₀ γ (i - 1))⁻¹ + Real.sqrt (β * D₀)) =
      2 * C * δ * β * ∑ k ∈ Finset.Icc 1 n, (accTau τ₀ γ (k - 1))⁻¹ *
          ∑ i ∈ Finset.Icc 1 k, (accTau τ₀ γ (i - 1))⁻¹ +
        Real.sqrt (β * D₀) * ∑ k ∈ Finset.Icc 1 n, (accTau τ₀ γ (k - 1))⁻¹ := by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm _ (2 * C * δ * β),
      mul_comm _ (Real.sqrt (β * D₀)), ← Finset.mul_sum]
  have hinner : D₀ + 2 * C * δ * ∑ k ∈ Finset.Icc 1 n, (accTau τ₀ γ (k - 1))⁻¹ *
      (2 * C * δ * β * ∑ i ∈ Finset.Icc 1 k, (accTau τ₀ γ (i - 1))⁻¹ + Real.sqrt (β * D₀)) ≤
      (1 + ε₁) * (D₀ + C * γ * Real.sqrt (β * D₀) * δ * (n : ℝ) ^ 2 +
        (1 / 2 : ℝ) * C ^ 2 * β * γ ^ 2 * δ ^ 2 * (n : ℝ) ^ 4) := by
    rw [hsum_exp]
    have ha := mul_le_mul_of_nonneg_left hS2 (by positivity : 0 ≤ 4 * C ^ 2 * δ ^ 2 * β)
    have hb := mul_le_mul_of_nonneg_left hS1 (by positivity : 0 ≤ 2 * C * δ * Real.sqrt (β * D₀))
    have hc : D₀ ≤ (1 + ε₁) * D₀ := le_mul_of_one_le_left hD₀ (by linarith)
    linarith [show 4 * C ^ 2 * δ ^ 2 * β * ((1 + ε₁) * (γ ^ 2 * (n : ℝ) ^ 4 / 8)) =
        (1 + ε₁) * ((1 / 2 : ℝ) * C ^ 2 * β * γ ^ 2 * δ ^ 2 * (n : ℝ) ^ 4) by ring,
      show 2 * C * δ * Real.sqrt (β * D₀) * ((1 + ε₁) * (γ * (n : ℝ) ^ 2 / 2)) =
        (1 + ε₁) * (C * γ * Real.sqrt (β * D₀) * δ * (n : ℝ) ^ 2) by ring]
  have hsum_nn : 0 ≤ D₀ + 2 * C * δ * ∑ k ∈ Finset.Icc 1 n, (accTau τ₀ γ (k - 1))⁻¹ *
      (2 * C * δ * β * ∑ i ∈ Finset.Icc 1 k, (accTau τ₀ γ (i - 1))⁻¹ + Real.sqrt (β * D₀)) :=
    add_nonneg hD₀ (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
      (inv_nonneg.2 (accTau_pos hτ₀ hγ _).le) (add_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.2 (accTau_pos hτ₀ hγ _).le))
        (Real.sqrt_nonneg _))))
  have hmul := mul_le_mul hτn hinner hsum_nn (by positivity)
  have hsq_le : (1 + ε₁) * (1 + ε₁) ≤ 1 + ε := by
    nlinarith [min_le_left (ε / 3) 1, min_le_right (ε / 3) 1]
  refine h1.trans (hmul.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hsq_le
    (by rw [accAsympBound]; positivity))))
  rw [accAsympBound]; exact (by ring : _ = _).le

/-- Stopping-rule convergence rate `‖u† - u^{n_δ}‖^2 ≤ M δ` for `n_δ ~ 1 / √δ` near `δ = 0⁺`. -/
theorem acc_primal_stopping_rule_bound (Hfs : ℝ → Y → EReal) (C : ℝ) (nFun : ℝ → ℕ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hHfs : ∀ᶠ δ in 𝓝[>] (0 : ℝ), VariationalAnalysis.InGamma0 (Hfs δ) ∧
      NoisyDualStability Hf (Hfs δ)
        (accV K R (TauCeti.fenchelConjugate (innerₗ Y) (Hfs δ)) τ₀ σ₀ γ u₀ v₀) vDag C δ)
    (hrule : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      c₁ / Real.sqrt δ ≤ (nFun δ : ℝ) ∧ (nFun δ : ℝ) ≤ c₂ / Real.sqrt δ) :
    let β := accBeta K τ₀ σ₀
    let D₀ := ‖vDag - v₀‖ ^ 2 / (σ₀ * τ₀) + ‖uDag - u₀‖ ^ 2 / τ₀ ^ 2
    let M := 2 * (D₀ / (γ ^ 2 * c₁ ^ 2) + C * Real.sqrt (β * D₀) / γ +
      (1 / 2 : ℝ) * C ^ 2 * β * c₂ ^ 2)
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖uDag - accU K R (TauCeti.fenchelConjugate (innerₗ Y) (Hfs δ)) τ₀ σ₀ γ u₀ v₀ (nFun δ)‖ ^ 2 ≤
        M * δ := by
  intro β D₀ M; have hγ := hR_sc.pos
  obtain ⟨N₀, hN₀_one, hasymp⟩ :=
    acc_primal_error_asymp_bound K hR hHf hR_sc hSC hvDag hτ₀ hσ₀ hstep u₀ v₀ one_pos
  refine (hHfs.and (hrule.and (Ioo_mem_nhdsGT (by positivity :
    0 < (c₁ / (N₀ : ℝ)) ^ 2)))).mono fun δ ⟨⟨hHfs_in, hA8⟩, ⟨hlow, hup⟩, hδ_mem⟩ ↦ ?_
  have hδ : 0 < δ := hδ_mem.1; have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hsqrt_lt : Real.sqrt δ < c₁ / (N₀ : ℝ) := by
    rw [Real.sqrt_lt' (by positivity)]; exact hδ_mem.2
  have hN₀_le_n : N₀ ≤ nFun δ := Nat.cast_le.1 (((lt_div_iff₀ hsqrt_pos).2 (by
    simpa [mul_comm] using (lt_div_iff₀ (by positivity : (0 : ℝ) < N₀)).1 hsqrt_lt)).le.trans hlow)
  have h1 := hasymp (Hfs δ) C δ hHfs_in hδ.le hA8 (nFun δ) hN₀_le_n; dsimp only at h1
  have hn_pos : (0 : ℝ) < nFun δ := Nat.cast_pos.2 (hN₀_one.trans hN₀_le_n)
  have hC := hA8.1; have hβ := accBeta_pos K hτ₀ hσ₀ hstep; have hD₀ : 0 ≤ D₀ := by positivity
  have hsq1 : c₁ ^ 2 / δ ≤ (nFun δ : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hlow 2; rwa [div_pow, Real.sq_sqrt hδ.le] at this
  have hterm1 : D₀ / (γ ^ 2 * (nFun δ : ℝ) ^ 2) ≤ (D₀ / (γ ^ 2 * c₁ ^ 2)) * δ :=
    (div_le_div_of_nonneg_left hD₀ (by positivity) (mul_le_mul_of_nonneg_left hsq1
      (by positivity))).trans_eq (by field_simp [hγ.ne', hc₁.ne', hδ.ne'])
  have hsq3 : (nFun δ : ℝ) ^ 2 ≤ c₂ ^ 2 / δ := by
    have := pow_le_pow_left₀ hn_pos.le hup 2; rwa [div_pow, Real.sq_sqrt hδ.le] at this
  have hterm3 : (1 / 2 : ℝ) * C ^ 2 * β * δ ^ 2 * (nFun δ : ℝ) ^ 2 ≤
      ((1 / 2 : ℝ) * C ^ 2 * β * c₂ ^ 2) * δ :=
    (mul_le_mul_of_nonneg_left hsq3 (by positivity)).trans_eq (by field_simp [hδ.ne'])
  have heq : accAsympBound C γ β D₀ δ (nFun δ) = D₀ / (γ ^ 2 * (nFun δ : ℝ) ^ 2) +
      (C * Real.sqrt (β * D₀) / γ) * δ + (1 / 2 : ℝ) * C ^ 2 * β * δ ^ 2 * (nFun δ : ℝ) ^ 2 := by
    rw [accAsympBound]; field_simp [hγ.ne', hn_pos.ne']
  exact h1.trans (by dsimp only [M] at *; linarith)

/-- `Asymptotics.IsBigO` formulation of stopping-rule convergence `‖u† - u^{n_δ}‖^2 = O(δ)`. -/
theorem acc_primal_stopping_rule_isBigO (Hfs : ℝ → Y → EReal) (C : ℝ) (nFun : ℝ → ℕ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hHfs : ∀ᶠ δ in 𝓝[>] (0 : ℝ), VariationalAnalysis.InGamma0 (Hfs δ) ∧
      NoisyDualStability Hf (Hfs δ)
        (accV K R (TauCeti.fenchelConjugate (innerₗ Y) (Hfs δ)) τ₀ σ₀ γ u₀ v₀) vDag C δ)
    (hrule : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      c₁ / Real.sqrt δ ≤ (nFun δ : ℝ) ∧ (nFun δ : ℝ) ≤ c₂ / Real.sqrt δ) :
    (fun δ ↦ ‖uDag - accU K R (TauCeti.fenchelConjugate (innerₗ Y) (Hfs δ)) τ₀ σ₀ γ u₀ v₀
        (nFun δ)‖ ^ 2) =O[𝓝[>] (0 : ℝ)] id := by
  have hb := acc_primal_stopping_rule_bound K hR hHf hR_sc hSC hvDag hτ₀ hσ₀ hstep u₀ v₀
    Hfs C nFun hc₁ hHfs hrule
  set D₀ := ‖vDag - v₀‖ ^ 2 / (σ₀ * τ₀) + ‖uDag - u₀‖ ^ 2 / τ₀ ^ 2
  set M := 2 * (D₀ / (γ ^ 2 * c₁ ^ 2) + C * Real.sqrt (accBeta K τ₀ σ₀ * D₀) / γ +
    (1 / 2 : ℝ) * C ^ 2 * accBeta K τ₀ σ₀ * c₂ ^ 2)
  refine Asymptotics.isBigO_iff.2 ⟨M, (hb.and self_mem_nhdsWithin).mono fun δ ⟨h1, hδ⟩ ↦ ?_⟩
  rwa [Real.norm_of_nonneg (sq_nonneg _), id_eq, Real.norm_of_nonneg (le_of_lt hδ)]

/-- Explicit stopping rule `n_δ = max N₀ ⌈c / √δ⌉` satisfies `acc_primal_stopping_rule_isBigO`. -/
theorem acc_primal_stopping_rule_ceil_isBigO (Hfs : ℝ → Y → EReal) (C : ℝ) (N₀ : ℕ) {c : ℝ}
    (hc : 0 < c) (hHfs : ∀ᶠ δ in 𝓝[>] (0 : ℝ), VariationalAnalysis.InGamma0 (Hfs δ) ∧
      NoisyDualStability Hf (Hfs δ)
        (accV K R (TauCeti.fenchelConjugate (innerₗ Y) (Hfs δ)) τ₀ σ₀ γ u₀ v₀) vDag C δ) :
    (fun δ ↦ ‖uDag - accU K R (TauCeti.fenchelConjugate (innerₗ Y) (Hfs δ)) τ₀ σ₀ γ u₀ v₀
        (max N₀ (Nat.ceil (c / Real.sqrt δ)))‖ ^ 2) =O[𝓝[>] (0 : ℝ)] id := by
  refine acc_primal_stopping_rule_isBigO K hR hHf hR_sc hSC hvDag hτ₀ hσ₀ hstep u₀ v₀ Hfs C
    (fun δ ↦ max N₀ (Nat.ceil (c / Real.sqrt δ))) (c₂ := 2 * c) hc hHfs ?_
  refine eventually_of_mem (Ioo_mem_nhdsGT (by positivity :
    0 < min (c ^ 2) ((c / (max N₀ 1 : ℕ)) ^ 2))) fun δ hδ ↦ ?_
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ.1
  have hlt1 : Real.sqrt δ < c := by rw [Real.sqrt_lt' hc]; exact hδ.2.trans_le (min_le_left _ _)
  have hlt2 : Real.sqrt δ < c / (max N₀ 1 : ℕ) := by
    rw [Real.sqrt_lt' (by positivity)]; exact hδ.2.trans_le (min_le_right _ _)
  have hge1 : 1 < c / Real.sqrt δ := (one_lt_div hsqrt_pos).2 hlt1
  have hgeN : (N₀ : ℝ) ≤ c / Real.sqrt δ := (Nat.cast_le.2 (le_max_left N₀ 1)).trans
    ((lt_div_iff₀ hsqrt_pos).2 (by
      simpa [mul_comm] using (lt_div_iff₀ (by positivity : (0 : ℝ) < (max N₀ 1 : ℕ))).1 hlt2)).le
  rw [max_eq_right (Nat.cast_le.1 (hgeN.trans (Nat.le_ceil _)))]
  refine ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans ?_⟩
  rw [show 2 * c / Real.sqrt δ = c / Real.sqrt δ + c / Real.sqrt δ by ring]; linarith

/-- Exact-data (`δ = 0`) Remark after Theorem 4.5 (L1091):
`‖u† - u^n‖^2 ≤ τ_n^2 (‖v† - v^0‖^2 / (σ₀ τ₀) + ‖u† - u^0‖^2 / τ₀^2)` for all `n ≥ 1`. -/
theorem acc_primal_exact_norm_sq_le {n : ℕ} (hn : 1 ≤ n) :
    let Hf_conj := TauCeti.fenchelConjugate (innerₗ Y) Hf
    let u := accU K R Hf_conj τ₀ σ₀ γ u₀ v₀
    let D₀ := ‖vDag - v₀‖ ^ 2 / (σ₀ * τ₀) + ‖uDag - u₀‖ ^ 2 / τ₀ ^ 2
    ‖uDag - u n‖ ^ 2 ≤ (accTau τ₀ γ n) ^ 2 * D₀ := by
  intro Hf_conj u D₀
  have h1 := acc_primal_norm_sq_le K hR hHf hR_sc hSC hvDag hτ₀ hσ₀ hstep u₀ v₀ hHf le_rfl
    (noisyDualStability_exact K hHf hR_sc.pos hvDag hτ₀ hσ₀ u₀ v₀) hn
  dsimp only at h1; rw [accDelta_zero_div, accU_zero, accV_zero] at h1
  simpa only [mul_zero, zero_mul, add_zero] using h1

/-- Exact-data (`δ = 0`) `O(1 / n^2)` rate from the Remark after Theorem 4.5 (L1091). -/
theorem acc_primal_exact_bigO :
    (fun n : ℕ ↦
        ‖uDag - accU K R (TauCeti.fenchelConjugate (innerₗ Y) Hf) τ₀ σ₀ γ u₀ v₀ n‖ ^ 2)
      =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  have hγ := hR_sc.pos; set D₀ := ‖vDag - v₀‖ ^ 2 / (σ₀ * τ₀) + ‖uDag - u₀‖ ^ 2 / τ₀ ^ 2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
    (by simpa using (tendsto_nat_mul_gamma_mul_accTau hτ₀ hγ).pow 2) 1 one_pos
  refine Asymptotics.isBigO_iff.2 ⟨2 * D₀ / γ ^ 2,
    (eventually_ge_atTop (max N 1)).mono fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hsq : ((n : ℝ) * γ * accTau τ₀ γ n) ^ 2 ≤ 2 := by
    have := (abs_lt.1 (by simpa [Real.dist_eq] using hN n ((le_max_left _ _).trans hn))).2; linarith
  have hτn : (accTau τ₀ γ n) ^ 2 ≤ 2 / (γ ^ 2 * (n : ℝ) ^ 2) := by
    rw [show (accTau τ₀ γ n) ^ 2 = ((n : ℝ) * γ * accTau τ₀ γ n) ^ 2 / (γ ^ 2 * (n : ℝ) ^ 2) by
      field_simp [hγ.ne', hn_pos.ne']]
    exact div_le_div_of_nonneg_right hsq (by positivity)
  have hb := acc_primal_exact_norm_sq_le K hR hHf hR_sc hSC hvDag hτ₀ hσ₀ hstep u₀ v₀ hn1
  dsimp only at hb; rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact (hb.trans (mul_le_mul_of_nonneg_right hτn (by positivity))).trans_eq (by ring)

end MainPDHG

end Papers.arxiv_2608_27106

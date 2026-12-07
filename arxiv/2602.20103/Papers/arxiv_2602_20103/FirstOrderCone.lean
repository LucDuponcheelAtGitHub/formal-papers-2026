module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Local
   Second-Order Limit Dynamics of the Alternating Direction Method of Multipliers for
   Semidefinite Programming", arXiv:2602.20103 (v3), https://arxiv.org/abs/2602.20103. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.MinimalDisplacement
public import Papers.arxiv_2602_20103.PsdProjDeriv
public import Papers.arxiv_2602_20103.SdpSetup

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local First-Order ADMM Dynamics and Residual Kernel Cone $\mathcal{C}$

Formalizes Sections 4.2–4.3 (`sections/second_order_analysis.tex`) of Kang & Yang
(`arXiv:2602.20103v3`) up to Proposition 2: directional derivatives of `StandardSdp.admmResidual`,
local first- and second-order dynamics (`def:soa:fod-sod`, `eq:soa:fod`, `eq:soa:sod`), firm
nonexpansiveness and convergence (`lem:soa:convergent-fod`), the residual kernel cone $\mathcal{C}$
(`eq:soa:coneC`), inner-product stability (`lem:soa:X-inrpod-S`), block-submatrix PSD helpers
(`psd_submatrix_of_eq`), and the block-decomposed structure of $\mathcal{C} = \mathcal{C}_X +
\mathcal{C}_S$ (`prop:soa:coneC`).

## Formalization Notes

In `eq:soa:coneC-XS`, block $(3,4)$ of $\mathcal{C}_S$ is printed as $H_{24}$;
`StandardSdp.coneCS` leaves block $(3,4)$ unconstrained.
-/

public section

namespace Papers.arxiv_2602_20103

open Filter Topology
open Matrix (SymmFrobenius orthogonalGroup)
open scoped Matrix Pointwise

/-! ### 1. Directional derivatives of `admmResidual` and local dynamics (Definition 1) -/

section LocalDynamics
variable {n m : Type*} [Fintype n] [Fintype m]

/-- First-order directional derivative $\delta'(\bar{Z}; H)$ (`eq:soa:delta-first-dd`). -/
noncomputable def StandardSdp.deltaFirst (P : StandardSdp n m)
    (Zbar H : SymmFrobenius n) : SymmFrobenius n :=
  -P.projA (firstDirDeriv SymmFrobenius.posPart Zbar H) -
    P.projAPerp (firstDirDeriv SymmFrobenius.negPart Zbar H)

lemma StandardSdp.deltaFirst_def (P : StandardSdp n m) (Zbar H : SymmFrobenius n) :
    P.deltaFirst Zbar H = -P.projA (firstDirDeriv SymmFrobenius.posPart Zbar H) -
      P.projAPerp (firstDirDeriv SymmFrobenius.negPart Zbar H) := by rfl

/-- Parabolic second-order directional derivative $\delta''(\bar{Z}; H, W)$
(`eq:soa:delta-second-dd`). -/
noncomputable def StandardSdp.deltaSecond (P : StandardSdp n m)
    (Zbar H W : SymmFrobenius n) : SymmFrobenius n :=
  -P.projA (secondDirDeriv SymmFrobenius.posPart Zbar H W) -
    P.projAPerp (secondDirDeriv SymmFrobenius.negPart Zbar H W)

lemma StandardSdp.deltaSecond_def (P : StandardSdp n m) (Zbar H W : SymmFrobenius n) :
    P.deltaSecond Zbar H W = -P.projA (secondDirDeriv SymmFrobenius.posPart Zbar H W) -
      P.projAPerp (secondDirDeriv SymmFrobenius.negPart Zbar H W) := by rfl

/-- Parabolic second-order directional derivative of `P.admmResidual σ Xtilde`. -/
theorem StandardSdp.hasSecondDirDeriv_admmResidual (P : StandardSdp n m) (σ : ℝ)
    (Xtilde Z H W : SymmFrobenius n) :
    HasSecondDirDeriv (P.admmResidual σ Xtilde) Z H W
      (-P.projA (firstDirDeriv SymmFrobenius.posPart Z H) -
        P.projAPerp (firstDirDeriv SymmFrobenius.negPart Z H))
      (-P.projA (secondDirDeriv SymmFrobenius.posPart Z H W) -
        P.projAPerp (secondDirDeriv SymmFrobenius.negPart Z H W)) := by
  have hsub := ((((hasSecondDirDeriv_posPart Z H W).sub
    (hasSecondDirDeriv_const Xtilde Z H W)).continuousLinearMap_comp P.projA).smul (-1 : ℝ)).sub
    (((hasSecondDirDeriv_negPart Z H W).add
      (hasSecondDirDeriv_const (σ • P.C) Z H W)).continuousLinearMap_comp P.projAPerp)
  simp only [sub_zero, add_zero, neg_one_smul] at hsub
  rwa [show (fun x ↦ -P.projA (x.posPart - Xtilde) - P.projAPerp (x.negPart + σ • P.C)) =
    P.admmResidual σ Xtilde from funext fun x ↦ (P.admmResidual_def σ Xtilde x).symm] at hsub

/-- First-order directional derivative of `P.admmResidual σ Xtilde`. -/
theorem StandardSdp.hasFirstDirDeriv_admmResidual (P : StandardSdp n m) (σ : ℝ)
    (Xtilde Z H : SymmFrobenius n) :
    HasFirstDirDeriv (P.admmResidual σ Xtilde) Z H
      (-P.projA (firstDirDeriv SymmFrobenius.posPart Z H) -
        P.projAPerp (firstDirDeriv SymmFrobenius.negPart Z H)) :=
  (P.hasSecondDirDeriv_admmResidual σ Xtilde Z H 0).1

theorem StandardSdp.deltaFirst_eq_firstDirDeriv (P : StandardSdp n m) (σ : ℝ)
    (Xtilde Zbar H : SymmFrobenius n) :
    P.deltaFirst Zbar H = firstDirDeriv (P.admmResidual σ Xtilde) Zbar H :=
  (P.hasFirstDirDeriv_admmResidual σ Xtilde Zbar H).firstDirDeriv_eq.symm

theorem StandardSdp.deltaSecond_eq_secondDirDeriv (P : StandardSdp n m) (σ : ℝ)
    (Xtilde Zbar H W : SymmFrobenius n) :
    P.deltaSecond Zbar H W = secondDirDeriv (P.admmResidual σ Xtilde) Zbar H W :=
  (P.hasSecondDirDeriv_admmResidual σ Xtilde Zbar H W).secondDirDeriv_eq.symm

@[simp] theorem StandardSdp.deltaFirst_zero (P : StandardSdp n m) (Zbar : SymmFrobenius n) :
    P.deltaFirst Zbar 0 = 0 := by simp [deltaFirst_def]

theorem StandardSdp.deltaFirst_smul_nonneg (P : StandardSdp n m) (Zbar H : SymmFrobenius n)
    {t : ℝ} (ht : 0 ≤ t) : P.deltaFirst Zbar (t • H) = t • P.deltaFirst Zbar H := by
  rw [deltaFirst_def, deltaFirst_def, firstDirDeriv_posPart_smul_dir Zbar H ht,
    firstDirDeriv_negPart_smul_dir Zbar H ht, map_smul, map_smul, smul_sub, smul_neg]

theorem StandardSdp.deltaFirst_conjOrth [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (Zbar H : SymmFrobenius n) :
    (P.conjOrth Q).deltaFirst (arxiv_2602_20103.conjOrth Q⁻¹ Zbar)
      (arxiv_2602_20103.conjOrth Q⁻¹ H) =
      arxiv_2602_20103.conjOrth Q⁻¹ (P.deltaFirst Zbar H) := by
  rw [deltaFirst_def, deltaFirst_def, firstDirDeriv_posPart_conjOrth,
    firstDirDeriv_negPart_conjOrth, inv_inv, conjOrth_conjOrth_inv, conjOrth_projA,
    conjOrth_projAPerp, conjOrth_conjOrth_inv, conjOrth_conjOrth_inv,
    ← conjOrthLinearIsometryEquiv_apply, ← conjOrthLinearIsometryEquiv_apply,
    ← conjOrthLinearIsometryEquiv_apply, ← map_neg, ← map_sub]

theorem StandardSdp.deltaSecond_conjOrth [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (Zbar H W : SymmFrobenius n) :
    (P.conjOrth Q).deltaSecond (arxiv_2602_20103.conjOrth Q⁻¹ Zbar)
      (arxiv_2602_20103.conjOrth Q⁻¹ H) (arxiv_2602_20103.conjOrth Q⁻¹ W) =
      arxiv_2602_20103.conjOrth Q⁻¹ (P.deltaSecond Zbar H W) := by
  rw [deltaSecond_def, deltaSecond_def, secondDirDeriv_posPart_conjOrth,
    secondDirDeriv_negPart_conjOrth, inv_inv, conjOrth_conjOrth_inv, conjOrth_conjOrth_inv,
    conjOrth_projA, conjOrth_projAPerp, conjOrth_conjOrth_inv, conjOrth_conjOrth_inv,
    ← conjOrthLinearIsometryEquiv_apply, ← conjOrthLinearIsometryEquiv_apply,
    ← conjOrthLinearIsometryEquiv_apply, ← map_neg, ← map_sub]

/-- Local first-order ADMM step $H \mapsto H + \delta'(\bar{Z}; H)$ (`eq:soa:fod`). -/
noncomputable def StandardSdp.firstOrderStep (P : StandardSdp n m)
    (Zbar H : SymmFrobenius n) : SymmFrobenius n := H + P.deltaFirst Zbar H

lemma StandardSdp.firstOrderStep_def (P : StandardSdp n m) (Zbar H : SymmFrobenius n) :
    P.firstOrderStep Zbar H = H + P.deltaFirst Zbar H := by rfl

@[simp] lemma StandardSdp.firstOrderStep_sub_self (P : StandardSdp n m)
    (Zbar H : SymmFrobenius n) : P.firstOrderStep Zbar H - H = P.deltaFirst Zbar H := by
  rw [firstOrderStep_def, add_sub_cancel_left]

theorem StandardSdp.firstOrderStep_eq_proj (P : StandardSdp n m) (Zbar H : SymmFrobenius n) :
    P.firstOrderStep Zbar H = P.projAPerp (firstDirDeriv SymmFrobenius.posPart Zbar H) +
      P.projA (firstDirDeriv SymmFrobenius.negPart Zbar H) := by
  rw [firstOrderStep_def, deltaFirst_def, P.projAPerp_apply, P.projAPerp_apply]
  have h := firstDirDeriv_posPart_add_negPart Zbar H
  set U := firstDirDeriv SymmFrobenius.posPart Zbar H
  set V := firstDirDeriv SymmFrobenius.negPart Zbar H; rw [← h]; abel

@[simp] theorem StandardSdp.firstOrderStep_zero (P : StandardSdp n m) (Zbar : SymmFrobenius n) :
    P.firstOrderStep Zbar 0 = 0 := by rw [firstOrderStep_def, deltaFirst_zero, add_zero]

theorem StandardSdp.firstOrderStep_smul_nonneg (P : StandardSdp n m) (Zbar H : SymmFrobenius n)
    {t : ℝ} (ht : 0 ≤ t) : P.firstOrderStep Zbar (t • H) = t • P.firstOrderStep Zbar H := by
  rw [firstOrderStep_def, firstOrderStep_def, P.deltaFirst_smul_nonneg Zbar H ht, smul_add]

theorem StandardSdp.firstOrderStep_conjOrth [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (Zbar H : SymmFrobenius n) :
    (P.conjOrth Q).firstOrderStep (arxiv_2602_20103.conjOrth Q⁻¹ Zbar)
      (arxiv_2602_20103.conjOrth Q⁻¹ H) =
      arxiv_2602_20103.conjOrth Q⁻¹ (P.firstOrderStep Zbar H) := by
  rw [firstOrderStep_def, firstOrderStep_def, deltaFirst_conjOrth, conjOrth_add]

/-- Local second-order ADMM step $W \mapsto W + \delta''(\bar{Z}; H, W)$ (`eq:soa:sod`). -/
noncomputable def StandardSdp.secondOrderStep (P : StandardSdp n m)
    (Zbar H W : SymmFrobenius n) : SymmFrobenius n := W + P.deltaSecond Zbar H W

lemma StandardSdp.secondOrderStep_def (P : StandardSdp n m) (Zbar H W : SymmFrobenius n) :
    P.secondOrderStep Zbar H W = W + P.deltaSecond Zbar H W := by rfl

@[simp] lemma StandardSdp.secondOrderStep_sub_self (P : StandardSdp n m)
    (Zbar H W : SymmFrobenius n) : P.secondOrderStep Zbar H W - W = P.deltaSecond Zbar H W := by
  rw [secondOrderStep_def, add_sub_cancel_left]

theorem StandardSdp.secondOrderStep_eq_proj (P : StandardSdp n m) (Zbar H W : SymmFrobenius n) :
    P.secondOrderStep Zbar H W = P.projAPerp (secondDirDeriv SymmFrobenius.posPart Zbar H W) +
      P.projA (secondDirDeriv SymmFrobenius.negPart Zbar H W) := by
  rw [secondOrderStep_def, deltaSecond_def, P.projAPerp_apply, P.projAPerp_apply]
  have h := secondDirDeriv_posPart_add_negPart Zbar H W
  set U := secondDirDeriv SymmFrobenius.posPart Zbar H W
  set V := secondDirDeriv SymmFrobenius.negPart Zbar H W; rw [← h]; abel

theorem StandardSdp.secondOrderStep_conjOrth [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (Zbar H W : SymmFrobenius n) :
    (P.conjOrth Q).secondOrderStep (arxiv_2602_20103.conjOrth Q⁻¹ Zbar)
      (arxiv_2602_20103.conjOrth Q⁻¹ H) (arxiv_2602_20103.conjOrth Q⁻¹ W) =
      arxiv_2602_20103.conjOrth Q⁻¹ (P.secondOrderStep Zbar H W) := by
  rw [secondOrderStep_def, secondOrderStep_def, deltaSecond_conjOrth, conjOrth_add]

end LocalDynamics

/-! ### 2. Convergence of local first-order dynamics (Lemma 1) -/

section FirstOrderConvergence
variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Lemma 1 (`lem:soa:convergent-fod`), Part (i)**: `P.firstOrderStep Zbar` is firmly
nonexpansive. -/
theorem StandardSdp.isFirmlyNonexpansive_firstOrderStep (P : StandardSdp n m)
    (Zbar : SymmFrobenius n) :
    ∀ H G : SymmFrobenius n,
      ‖P.firstOrderStep Zbar H - P.firstOrderStep Zbar G‖ ^ 2 +
        ‖(H - P.firstOrderStep Zbar H) - (G - P.firstOrderStep Zbar G)‖ ^ 2 ≤
        ‖H - G‖ ^ 2 := by
  intro H G
  set U := firstDirDeriv SymmFrobenius.posPart Zbar H - firstDirDeriv SymmFrobenius.posPart Zbar G
  set V := firstDirDeriv SymmFrobenius.negPart Zbar H - firstDirDeriv SymmFrobenius.negPart Zbar G
  have hUV : U + V = H - G := by
    rw [← firstDirDeriv_posPart_add_negPart Zbar H, ← firstDirDeriv_posPart_add_negPart Zbar G]
    dsimp only [U, V]; abel
  have hT : P.firstOrderStep Zbar H - P.firstOrderStep Zbar G = P.projAPerp U + P.projA V := by
    simp only [firstOrderStep_eq_proj, U, V, map_sub]; abel
  have hI : (H - P.firstOrderStep Zbar H) - (G - P.firstOrderStep Zbar G) =
      P.projA U + P.projAPerp V := by
    simp only [firstOrderStep_def, deltaFirst_def, U, V, map_sub]; abel
  have hn1 : ‖P.projAPerp U + P.projA V‖ ^ 2 = ‖P.projAPerp U‖ ^ 2 + ‖P.projA V‖ ^ 2 := by
    rw [norm_add_sq_real, P.inner_projAPerp_projA, mul_zero, add_zero]
  have hn2 : ‖P.projA U + P.projAPerp V‖ ^ 2 = ‖P.projA U‖ ^ 2 + ‖P.projAPerp V‖ ^ 2 := by
    rw [norm_add_sq_real, P.inner_projA_projAPerp, mul_zero, add_zero]
  linarith [hT ▸ hn1, hI ▸ hn2, show ‖H - G‖ ^ 2 = ‖U‖ ^ 2 + 2 * inner ℝ U V + ‖V‖ ^ 2 by
    rw [← hUV, norm_add_sq_real], P.norm_sq_eq_projA_add_projAPerp U,
    P.norm_sq_eq_projA_add_projAPerp V, inner_firstDirDeriv_posPart_negPart_sub_nonneg Zbar H G]

/-- **Lemma 1 (`lem:soa:convergent-fod`), Part (ii)**: Iterates of `P.firstOrderStep Zbar` converge
to a fixed point. -/
theorem StandardSdp.exists_fixedPoint_tendsto_firstOrderStep (P : StandardSdp n m)
    (Zbar H₀ : SymmFrobenius n) :
    ∃ Hbar ∈ Function.fixedPoints (P.firstOrderStep Zbar),
      Tendsto (fun k ↦ (P.firstOrderStep Zbar)^[k] H₀) atTop (𝓝 Hbar) :=
  MonotoneOperator.exists_mem_fixedPoints_tendsto_iterate
    (P.isFirmlyNonexpansive_firstOrderStep Zbar) ⟨0, P.firstOrderStep_zero Zbar⟩ H₀

end FirstOrderConvergence

/-! ### 3. Residual kernel cone $\mathcal{C}$ and inner-product stability (Lemma 2) -/

section ConeCAndLemma2
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Closed convex cone $\mathcal{C} = \ker \delta'(\bar{Z}; \cdot)$
(`eq:soa:coneC`, `prop:soa:coneC` Part 1). -/
noncomputable def StandardSdp.coneC (P : StandardSdp n m) (Zbar : SymmFrobenius n) :
    ProperCone ℝ (SymmFrobenius n) :=
  MonotoneOperator.fixedPointsCone (P.isFirmlyNonexpansive_firstOrderStep Zbar)
    (fun _ hc H ↦ P.firstOrderStep_smul_nonneg Zbar H hc)

lemma StandardSdp.coneC_def (P : StandardSdp n m) (Zbar : SymmFrobenius n) :
    (P.coneC Zbar : Set (SymmFrobenius n)) = Function.fixedPoints (P.firstOrderStep Zbar) := by rfl

@[simp] theorem StandardSdp.mem_coneC_iff (P : StandardSdp n m) (Zbar H : SymmFrobenius n) :
    H ∈ P.coneC Zbar ↔ P.deltaFirst Zbar H = 0 := by
  change P.firstOrderStep Zbar H = H ↔ P.deltaFirst Zbar H = 0
  rw [← sub_eq_zero, firstOrderStep_sub_self]

theorem StandardSdp.mem_coneC_iff_proj (P : StandardSdp n m) (Zbar H : SymmFrobenius n) :
    H ∈ P.coneC Zbar ↔ P.projA (firstDirDeriv SymmFrobenius.posPart Zbar H) = 0 ∧
      P.projAPerp (firstDirDeriv SymmFrobenius.negPart Zbar H) = 0 := by
  rw [mem_coneC_iff, deltaFirst_def]
  exact ⟨fun h ↦ ⟨by simpa [P.projA_idem, P.projA_projAPerp] using congrArg P.projA h,
      by simpa [P.projAPerp_projA, P.projAPerp_idem] using congrArg P.projAPerp h⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2, neg_zero, sub_zero]⟩

theorem StandardSdp.mem_coneC_conjOrth_iff [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (Zbar H : SymmFrobenius n) :
    H ∈ (P.conjOrth Q).coneC (arxiv_2602_20103.conjOrth Q⁻¹ Zbar) ↔
      arxiv_2602_20103.conjOrth Q H ∈ P.coneC Zbar := by
  rw [mem_coneC_iff, mem_coneC_iff]
  have h := P.deltaFirst_conjOrth Q Zbar (arxiv_2602_20103.conjOrth Q H)
  rw [conjOrth_inv_conjOrth] at h; rw [h]
  exact ⟨fun h0 ↦ by
      simpa [← conjOrthLinearIsometryEquiv_apply] using congrArg (arxiv_2602_20103.conjOrth Q) h0,
    fun h0 ↦ by rw [h0, ← conjOrthLinearIsometryEquiv_apply, map_zero]⟩

theorem StandardSdp.coneC_conjOrth [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (Zbar : SymmFrobenius n) :
    ((P.conjOrth Q).coneC (arxiv_2602_20103.conjOrth Q⁻¹ Zbar) : Set (SymmFrobenius n)) =
      arxiv_2602_20103.conjOrth Q⁻¹ '' (P.coneC Zbar : Set (SymmFrobenius n)) := by
  ext H; simp only [SetLike.mem_coe, mem_coneC_conjOrth_iff, Set.mem_image]
  exact ⟨fun h ↦ ⟨arxiv_2602_20103.conjOrth Q H, h, conjOrth_inv_conjOrth Q H⟩,
    fun ⟨K, hK, hKH⟩ ↦ by rwa [← hKH, conjOrth_conjOrth_inv]⟩

private lemma abs_inner_le_of_selfAdjoint_proj
    (L : SymmFrobenius n →L[ℝ] SymmFrobenius n) (hL : ∀ A B, inner ℝ (L A) B = inner ℝ A (L B))
    {Ybar Y G : SymmFrobenius n} {ε : ℝ} (hproj : L (Y - Ybar) = Y - Ybar)
    (hnorm : ‖L G‖ ≤ ε) (horth : inner ℝ G Ybar = 0) : |inner ℝ G Y| ≤ ‖Y - Ybar‖ * ε := by
  rw [show inner ℝ G Y = inner ℝ (L G) (Y - Ybar) by
    rw [hL, hproj, inner_sub_right, horth, sub_zero], mul_comm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

/-- **Lemma 2 (`lem:soa:X-inrpod-S`), Part (1)**: Inner-product stability against dual optimal
slacks. -/
theorem StandardSdp.abs_inner_le_of_norm_projA_le (P : StandardSdp n m)
    {Sbar G : SymmFrobenius n} {ε : ℝ} (hSbar : Sbar ∈ P.dualOptSet) (hnorm : ‖P.projA G‖ ≤ ε)
    (horth : inner ℝ G Sbar = 0) {S : SymmFrobenius n} (hS : S ∈ P.dualOptSet) :
    |inner ℝ G S| ≤ ‖S - Sbar‖ * ε := by
  obtain ⟨_, ybar, hKbar⟩ := (P.mem_dualOptSet_iff Sbar).mp hSbar
  obtain ⟨_, y, hK⟩ := (P.mem_dualOptSet_iff S).mp hS
  exact abs_inner_le_of_selfAdjoint_proj P.projA P.inner_projA_left
    (by rw [show S - Sbar = P.A.adjoint (ybar - y) by
      rw [map_sub, eq_sub_of_add_eq' ((P.isKktPoint_iff _ y S).mp hK).2.1,
        eq_sub_of_add_eq' ((P.isKktPoint_iff _ ybar Sbar).mp hKbar).2.1]; abel, P.projA_adjoint])
    hnorm horth

/-- **Lemma 2 (`lem:soa:X-inrpod-S`), Part (2)**: Inner-product stability against primal optimal
solutions. -/
theorem StandardSdp.abs_inner_le_of_norm_projAPerp_le (P : StandardSdp n m)
    {Xbar G : SymmFrobenius n} {ε : ℝ} (hXbar : Xbar ∈ P.primalOptSet)
    (hnorm : ‖P.projAPerp G‖ ≤ ε) (horth : inner ℝ G Xbar = 0)
    {X : SymmFrobenius n} (hX : X ∈ P.primalOptSet) : |inner ℝ G X| ≤ ‖X - Xbar‖ * ε := by
  obtain ⟨ybar, Sbar, hKbar⟩ := (P.mem_primalOptSet_iff Xbar).mp hXbar
  obtain ⟨y, S, hK⟩ := (P.mem_primalOptSet_iff X).mp hX
  exact abs_inner_le_of_selfAdjoint_proj P.projAPerp P.inner_projAPerp_left
    (by rw [P.projAPerp_apply, (P.projA_eq_zero_iff _).mpr (by rw [map_sub,
      ((P.isKktPoint_iff X y S).mp hK).1, ((P.isKktPoint_iff Xbar ybar Sbar).mp hKbar).1,
      sub_self]), sub_zero]) hnorm horth

end ConeCAndLemma2

/-! ### 4. Block-decomposed structure of $\mathcal{C}$ (Proposition 2) -/

section ConeCStructure
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Linear map extracting the principal submatrix indexed by predicate `p`. -/
def principalSubmatrixLM (p : n → Prop) :
    SymmFrobenius n →ₗ[ℝ] SymmFrobenius {i // p i} where
  toFun := principalSubmatrix p
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp

omit [Fintype n] in
@[simp] lemma principalSubmatrixLM_apply (p : n → Prop) (X : SymmFrobenius n) :
    principalSubmatrixLM p X = principalSubmatrix p X := by rfl

/-- The set of symmetric matrices whose `p`-principal submatrix is positive semidefinite is
closed. -/
lemma isClosed_principalSubmatrix_posSemidef (p : n → Prop) :
    IsClosed {H : SymmFrobenius n | (principalSubmatrix p H).toMatrix.PosSemidef} := by
  classical
  exact (ProperCone.psdCone {i // p i}).isClosed.preimage
    (principalSubmatrixLM p).continuous_of_finiteDimensional

/-- The set of symmetric matrices vanishing on all pairs satisfying `r` is closed. -/
lemma isClosed_forall_entries_zero (r : n → n → Prop) :
    IsClosed {H : SymmFrobenius n | ∀ i j, r i j → H.toMatrix i j = 0} := by
  rw [show {H : SymmFrobenius n | ∀ i j, r i j → H.toMatrix i j = 0} =
      ⋂ i, ⋂ j, ⋂ (_ : r i j), {H : SymmFrobenius n | H.toMatrix i j = 0} by ext H; simp]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((continuous_apply j).comp
      ((continuous_apply i).comp SymmFrobenius.continuous_toMatrix)) continuous_const

/-- Helper constructing a `ProperCone` defined by a linear kernel condition, vanishing block
entries, and a positive semidefinite block constraint. -/
noncomputable def mkBlockCone {α : Type*} [Fintype α]
    (s : Set (SymmFrobenius n)) (L : SymmFrobenius n →L[ℝ] SymmFrobenius n)
    (r : n → n → Prop) (S : SymmFrobenius n →L[ℝ] SymmFrobenius α)
    (hs : ∀ H, H ∈ s ↔ L H = 0 ∧ (∀ i j, r i j → H.toMatrix i j = 0) ∧
      S H ∈ ProperCone.psdCone α) : ProperCone ℝ (SymmFrobenius n) where
  carrier := s
  zero_mem' := (hs 0).mpr ⟨map_zero _, fun _ _ _ ↦ by simp, by simp⟩
  add_mem' hx hy := by
    have hx := (hs _).mp hx; have hy := (hs _).mp hy
    exact (hs _).mpr ⟨by simp [hx.1, hy.1], fun i j h ↦ by simp [hx.2.1 i j h, hy.2.1 i j h],
      by rw [map_add]; exact (ProperCone.psdCone α).add_mem hx.2.2 hy.2.2⟩
  smul_mem' c x hx := by
    have hx := (hs x).mp hx
    exact (hs _).mpr ⟨by change L ((c : ℝ) • x) = 0; simp [hx.1],
      fun i j h ↦ by change ((c : ℝ) • x).toMatrix i j = 0; simp [hx.2.1 i j h],
      by change S ((c : ℝ) • x) ∈ _; rw [map_smul]
         exact (ProperCone.psdCone α).smul_mem hx.2.2 c.2⟩
  isClosed' := by
    rw [show s = L ⁻¹' {0} ∩ ({H : SymmFrobenius n | ∀ i j, r i j → H.toMatrix i j = 0} ∩
        S ⁻¹' (ProperCone.psdCone α : Set _)) by ext H; simpa using hs H]
    exact (isClosed_singleton.preimage L.continuous).inter <|
      (isClosed_forall_entries_zero r).inter
        ((ProperCone.psdCone α).isClosed.preimage S.continuous)

lemma mkBlockCone_coe {α : Type*} [Fintype α]
    (s : Set (SymmFrobenius n)) (L : SymmFrobenius n →L[ℝ] SymmFrobenius n)
    (r : n → n → Prop) (S : SymmFrobenius n →L[ℝ] SymmFrobenius α)
    (hs : ∀ H, H ∈ s ↔ L H = 0 ∧ (∀ i j, r i j → H.toMatrix i j = 0) ∧
      S H ∈ ProperCone.psdCone α) :
    (mkBlockCone s L r S hs : Set (SymmFrobenius n)) = s := by rfl

@[simp] lemma mem_mkBlockCone_iff {α : Type*} [Fintype α]
    (s : Set (SymmFrobenius n)) (L : SymmFrobenius n →L[ℝ] SymmFrobenius n)
    (r : n → n → Prop) (S : SymmFrobenius n →L[ℝ] SymmFrobenius α)
    (hs : ∀ H, H ∈ s ↔ L H = 0 ∧ (∀ i j, r i j → H.toMatrix i j = 0) ∧
      S H ∈ ProperCone.psdCone α) (H : SymmFrobenius n) :
    H ∈ mkBlockCone s L r S hs ↔ H ∈ s := by rfl

/-- Orthogonal conjugation commutes with negation on `SymmFrobenius n`. -/
lemma conjOrth_neg_eq [DecidableEq n] (Q : orthogonalGroup n ℝ) (X : SymmFrobenius n) :
    conjOrth Q (-X) = -conjOrth Q X := by simpa using conjOrth_smul Q (-1) X

/-- Scaled negative part of a diagonal matrix in `SymmFrobenius n`. -/
lemma diagSymm_negPart_scaled [DecidableEq n] (σ : ℝ) (d : n → ℝ) :
    σ⁻¹ • (-(diagSymm d).negPart) = diagSymm (fun i ↦ σ⁻¹ * (-min (d i) 0)) := by
  rw [negPart_diagSymm]; ext i j
  simp only [map_smul, map_neg, toMatrix_diagSymm, Matrix.smul_apply, Matrix.neg_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij]

/-- A sum over `α` restricts to `{k // p k}` when terms vanish outside `p`. -/
lemma sum_eq_sum_subtype_of_zero {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) (h0 : ∀ i, ¬ p i → f i = 0) : ∑ i : α, f i = ∑ i : {k // p k}, f i.1 :=
  (Finset.sum_subset (Finset.filter_subset p Finset.univ) fun i _ hi ↦
    h0 i fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).symm.trans
    (Finset.sum_subtype _ (p := p) (by simp) f)

/-- Inner product with `diagSymm e` vanishes when every diagonal product `A i i * e i` is zero. -/
lemma inner_diagSymm_eq_zero_of_diag_zero [DecidableEq n] (A : SymmFrobenius n)
    (e : n → ℝ) (h0 : ∀ i, A.toMatrix i i * e i = 0) : inner ℝ A (diagSymm e) = 0 := by
  rw [SymmFrobenius.inner_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [toMatrix_diagSymm, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simpa using h0 i
  · simp [hij]

/-- Frobenius inner product restricts to a `p`-principal submatrix when products vanish outside
`p × p`. -/
lemma inner_principalSubmatrix_eq_of_zero_outside (p : n → Prop) [DecidablePred p]
    (A B : SymmFrobenius n) (h0 : ∀ i j, ¬(p i ∧ p j) → A.toMatrix i j * B.toMatrix i j = 0) :
    inner ℝ (principalSubmatrix p A) (principalSubmatrix p B) = inner ℝ A B := by
  rw [SymmFrobenius.inner_eq_sum, SymmFrobenius.inner_eq_sum]; symm
  rw [sum_eq_sum_subtype_of_zero p _ fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ h0 i j (hi ·.1)]
  exact Finset.sum_congr rfl fun i _ ↦
    sum_eq_sum_subtype_of_zero p _ fun j hj ↦ h0 i.1 j (hj ·.2)

omit [Fintype n] [Fintype m] in
/-- A matrix whose entries match a submatrix of a positive semidefinite matrix is positive
semidefinite. -/
lemma psd_submatrix_of_eq {α β : Type*} {A : Matrix β β ℝ} (hA : A.PosSemidef)
    (f : α → β) {B : Matrix α α ℝ} (hB : ∀ a b, B a b = A (f a) (f b)) : B.PosSemidef := by
  rw [show B = A.submatrix f f by ext a b; exact hB a b]; exact hA.submatrix f

omit [Fintype n] in
/-- Positive definiteness passes from a `q`-principal submatrix to any smaller `p`-principal
submatrix. -/
lemma posDef_principalSubmatrix_of_imp {p q : n → Prop} (hpq : ∀ i, p i → q i)
    {M : SymmFrobenius n} (hM : (principalSubmatrix q M).toMatrix.PosDef) :
    (principalSubmatrix p M).toMatrix.PosDef := by
  rw [show (principalSubmatrix p M).toMatrix = (principalSubmatrix q M).toMatrix.submatrix
    (fun a : {k // p k} ↦ ⟨a.1, hpq a.1 a.2⟩) (fun a ↦ ⟨a.1, hpq a.1 a.2⟩) by ext a b; rfl]
  exact hM.submatrix fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val (p := q)) h)

/-- A positive semidefinite matrix orthogonal to a positive definite matrix is zero. -/
lemma eq_zero_of_psd_inner_posDef {α : Type*} [Fintype α]
    {A B : SymmFrobenius α} (hA : A.toMatrix.PosSemidef) (hB : B.toMatrix.PosDef)
    (hAB : inner ℝ A B = 0) : A = 0 := by
  classical
  exact SymmFrobenius.toMatrix_eq_zero_iff.mp <|
    (hB.posSemidef.posDef_iff_isUnit.mp hB).mul_left_eq_zero.mp <|
      (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone
        (ProperCone.mem_psdCone_iff.mpr hA) (ProperCone.mem_psdCone_iff.mpr hB.posSemidef)).mp hAB

/-- Rows and columns of a positive semidefinite matrix vanish whenever the corresponding diagonal
entries vanish. -/
lemma zero_block_of_psd_diag {α : Type*} [Finite α]
    {A : SymmFrobenius α} (hA : A.toMatrix.PosSemidef) {q : α → Prop}
    (hdiag : ∀ c, q c → A.toMatrix c c = 0) {a b : α} (hab : q a ∨ q b) : A.toMatrix a b = 0 := by
  classical
  have := Fintype.ofFinite α
  have hrow : ∀ i j, q i → A.toMatrix i j = 0 := fun i j hi ↦ by
    have hv : A.toMatrix *ᵥ Pi.single i (1 : ℝ) = 0 := hA.dotProduct_mulVec_zero_iff.mp <| by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply, hdiag i hi]
    have hji := congrFun hv j
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hji
    rwa [A.toMatrix_apply_comm]
  exact hab.elim (hrow a b) (fun hb ↦ by rw [A.toMatrix_apply_comm]; exact hrow b a hb)

/-- Vanishing of a block of a zero-eigenvalue PSD submatrix from orthogonality against a
`q`-positive-definite matrix. -/
lemma zero_block_of_inner_posDef {d : n → ℝ} {q : n → Prop}
    {A : SymmFrobenius {k // d k = 0}} {M B : SymmFrobenius n}
    (hA : A.toMatrix.PosSemidef) (hB_pd : (principalSubmatrix q B).toMatrix.PosDef)
    (hMB : inner ℝ M B = 0)
    (hMA : ∀ a b : {k // d k = 0}, M.toMatrix a.1 b.1 = A.toMatrix a b)
    (h0 : ∀ i j, ¬((d i = 0 ∧ q i) ∧ (d j = 0 ∧ q j)) → M.toMatrix i j * B.toMatrix i j = 0)
    {a b : {k // d k = 0}} (hab : q a.1 ∨ q b.1) : A.toMatrix a b = 0 := by
  classical
  have hsub : principalSubmatrix (fun i ↦ d i = 0 ∧ q i) M = 0 :=
    eq_zero_of_psd_inner_posDef (psd_submatrix_of_eq hA (fun c ↦ ⟨c.1, c.2.1⟩) fun c₁ c₂ ↦ by
        rw [toMatrix_principalSubmatrix_apply]; exact hMA ⟨c₁.1, c₁.2.1⟩ ⟨c₂.1, c₂.2.1⟩)
      (posDef_principalSubmatrix_of_imp (fun _ h ↦ h.2) hB_pd)
      ((inner_principalSubmatrix_eq_of_zero_outside _ M B h0).trans hMB)
  exact zero_block_of_psd_diag hA (q := fun c ↦ q c.1) (fun c hc ↦ by
    rw [← hMA c c]
    exact congrArg (fun X : SymmFrobenius _ ↦ X.toMatrix ⟨c.1, c.2, hc⟩ ⟨c.1, c.2, hc⟩) hsub) hab

/-- A symmetric matrix vanishing outside `p × p` is positive semidefinite if its `p`-principal
submatrix is positive semidefinite. -/
lemma psd_of_zero_outside {α : Type*} [Finite α] (p : α → Prop)
    {M : SymmFrobenius α} (h0 : ∀ i j, (¬ p i ∨ ¬ p j) → M.toMatrix i j = 0)
    (hsub : (principalSubmatrix p M).toMatrix.PosSemidef) : M.toMatrix.PosSemidef := by
  classical
  have := Fintype.ofFinite α
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨M.isHermitian_toMatrix, fun x ↦ ?_⟩
  rw [star_trivial]
  have hq : x ⬝ᵥ (M.toMatrix *ᵥ x) =
      (fun k : {i // p i} ↦ x k.1) ⬝ᵥ ((principalSubmatrix p M).toMatrix *ᵥ fun k ↦ x k.1) := by
    simp only [dotProduct, Matrix.mulVec, toMatrix_principalSubmatrix_apply]
    rw [sum_eq_sum_subtype_of_zero p _ fun i hi ↦ by
      rw [Finset.sum_eq_zero fun j _ ↦ by rw [h0 i j (Or.inl hi), zero_mul], mul_zero]]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (x i.1 * ·) <|
      sum_eq_sum_subtype_of_zero p _ fun j hj ↦ by rw [h0 i.1 j (Or.inr hj), zero_mul]
  rw [hq]; simpa only [star_trivial] using hsub.dotProduct_mulVec_nonneg _

/-- Entries of `posPartFirstDerivDiag d H` with a negative eigenvalue index vanish when the
`(+,-)` off-diagonal block of `H` vanishes. -/
lemma posPartFirstDerivDiag_eq_zero_of_neg (d : n → ℝ)
    {H : SymmFrobenius n} (h14 : ∀ i j, ((0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j)) →
      H.toMatrix i j = 0) {i j : n} (hij : d i < 0 ∨ d j < 0) :
    (posPartFirstDerivDiag d H).toMatrix i j = 0 := by
  rcases hij with hi | hj
  · rcases le_or_gt (d j) 0 with hj | hj
    · exact toMatrix_posPartFirstDerivDiag_neg_nonpos d H hi hj
    · rw [toMatrix_posPartFirstDerivDiag_neg_pos d H hi hj, h14 i j (Or.inr ⟨hi, hj⟩), mul_zero]
  · rcases lt_trichotomy (d i) 0 with hi | hi | hi
    · exact toMatrix_posPartFirstDerivDiag_neg_nonpos d H hi hj.le
    · exact toMatrix_posPartFirstDerivDiag_zero_neg d H hi hj
    · rw [toMatrix_posPartFirstDerivDiag_pos_neg d H hi hj, h14 i j (Or.inl ⟨hi, hj⟩), mul_zero]

/-- Entries of `negPartFirstDerivDiag d H` with a positive eigenvalue index vanish when the
`(+,-)` off-diagonal block of `H` vanishes. -/
lemma negPartFirstDerivDiag_eq_zero_of_pos (d : n → ℝ)
    {H : SymmFrobenius n} (h14 : ∀ i j, ((0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j)) →
      H.toMatrix i j = 0) {i j : n} (hij : 0 < d i ∨ 0 < d j) :
    (negPartFirstDerivDiag d H).toMatrix i j = 0 := by
  rcases hij with hi | hj
  · rcases lt_or_ge (d j) 0 with hj | hj
    · rw [toMatrix_negPartFirstDerivDiag_pos_neg d H hi hj, h14 i j (Or.inl ⟨hi, hj⟩), mul_zero]
    · exact toMatrix_negPartFirstDerivDiag_pos_nonneg d H hi hj
  · rcases lt_trichotomy (d i) 0 with hi | hi | hi
    · rw [toMatrix_negPartFirstDerivDiag_neg_pos d H hi hj, h14 i j (Or.inr ⟨hi, hj⟩), mul_zero]
    · exact toMatrix_negPartFirstDerivDiag_zero_pos d H hi hj
    · exact toMatrix_negPartFirstDerivDiag_pos_nonneg d H hi hj.le

/-- Primal component cone $\mathcal{C}_X$ in aligned coordinates (`eq:soa:coneC-XS`). -/
noncomputable def StandardSdp.coneCX (P : StandardSdp n m) (isP : n → Prop) (d : n → ℝ) :
    ProperCone ℝ (SymmFrobenius n) := by
  classical
  exact mkBlockCone
    {H | P.projA H = 0 ∧ (∀ i j, (d i < 0 ∨ d j < 0) → H.toMatrix i j = 0) ∧
      (∀ i j, d i = 0 → d j = 0 → (¬ isP i ∨ ¬ isP j) → H.toMatrix i j = 0) ∧
      (principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) H).toMatrix.PosSemidef}
    P.projA (fun i j ↦ (d i < 0 ∨ d j < 0) ∨ (d i = 0 ∧ d j = 0 ∧ (¬ isP i ∨ ¬ isP j)))
    (principalSubmatrixLM (fun i ↦ d i = 0 ∧ isP i)).toContinuousLinearMap fun H ↦ by
      simp only [Set.mem_ofPred_eq, ProperCone.mem_psdCone_iff,
        LinearMap.coe_toContinuousLinearMap', principalSubmatrixLM_apply, or_imp, forall_and,
        and_imp, and_assoc]

lemma StandardSdp.coneCX_def (P : StandardSdp n m) (isP : n → Prop) (d : n → ℝ) :
    (P.coneCX isP d : Set (SymmFrobenius n)) =
      {H | P.projA H = 0 ∧ (∀ i j, (d i < 0 ∨ d j < 0) → H.toMatrix i j = 0) ∧
        (∀ i j, d i = 0 → d j = 0 → (¬ isP i ∨ ¬ isP j) → H.toMatrix i j = 0) ∧
        (principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) H).toMatrix.PosSemidef} := by rfl

@[simp] lemma StandardSdp.mem_coneCX_iff (P : StandardSdp n m) (isP : n → Prop) (d : n → ℝ)
    (H : SymmFrobenius n) :
    H ∈ P.coneCX isP d ↔ P.projA H = 0 ∧ (∀ i j, (d i < 0 ∨ d j < 0) → H.toMatrix i j = 0) ∧
      (∀ i j, d i = 0 → d j = 0 → (¬ isP i ∨ ¬ isP j) → H.toMatrix i j = 0) ∧
      (principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) H).toMatrix.PosSemidef := by rfl

/-- Dual component cone $\mathcal{C}_S$ in aligned coordinates (`eq:soa:coneC-XS`). -/
noncomputable def StandardSdp.coneCS (P : StandardSdp n m) (isP : n → Prop) (d : n → ℝ) :
    ProperCone ℝ (SymmFrobenius n) := by
  classical
  exact mkBlockCone
    {H | P.projAPerp H = 0 ∧ (∀ i j, (0 < d i ∨ 0 < d j) → H.toMatrix i j = 0) ∧
      (∀ i j, d i = 0 → d j = 0 → (isP i ∨ isP j) → H.toMatrix i j = 0) ∧
      (-(principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) H).toMatrix).PosSemidef}
    P.projAPerp (fun i j ↦ (0 < d i ∨ 0 < d j) ∨ (d i = 0 ∧ d j = 0 ∧ (isP i ∨ isP j)))
    (-(principalSubmatrixLM (fun i ↦ d i = 0 ∧ ¬ isP i)).toContinuousLinearMap) fun H ↦ by
      simp only [Set.mem_ofPred_eq, ProperCone.mem_psdCone_iff, neg_apply, map_neg,
        LinearMap.coe_toContinuousLinearMap', principalSubmatrixLM_apply, or_imp, forall_and,
        and_imp, and_assoc]

lemma StandardSdp.coneCS_def (P : StandardSdp n m) (isP : n → Prop) (d : n → ℝ) :
    (P.coneCS isP d : Set (SymmFrobenius n)) =
      {H | P.projAPerp H = 0 ∧ (∀ i j, (0 < d i ∨ 0 < d j) → H.toMatrix i j = 0) ∧
        (∀ i j, d i = 0 → d j = 0 → (isP i ∨ isP j) → H.toMatrix i j = 0) ∧
        (-(principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) H).toMatrix).PosSemidef} := by rfl

@[simp] lemma StandardSdp.mem_coneCS_iff (P : StandardSdp n m) (isP : n → Prop) (d : n → ℝ)
    (H : SymmFrobenius n) :
    H ∈ P.coneCS isP d ↔ P.projAPerp H = 0 ∧ (∀ i j, (0 < d i ∨ 0 < d j) → H.toMatrix i j = 0) ∧
      (∀ i j, d i = 0 → d j = 0 → (isP i ∨ isP j) → H.toMatrix i j = 0) ∧
      (-(principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) H).toMatrix).PosSemidef := by rfl

/-- Off-diagonal `(+,-)` entries of any `H ∈ P.coneC (diagSymm d)` vanish. -/
theorem StandardSdp.coneC_diag_pos_neg_zero [DecidableEq n] (P : StandardSdp n m) (d : n → ℝ)
    {H : SymmFrobenius n} (hH : H ∈ P.coneC (diagSymm d))
    {i j : n} (hij : (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j)) : H.toMatrix i j = 0 := by
  obtain ⟨hpA, hpP⟩ := (P.mem_coneC_iff_proj (diagSymm d) H).mp hH
  rw [firstDirDeriv_posPart_diag] at hpA; rw [firstDirDeriv_negPart_diag] at hpP
  set U := posPartFirstDerivDiag d H; set V := negPartFirstDerivDiag d H
  set H0 := principalSubmatrix (fun k ↦ d k = 0) H
  let f : n → n → ℝ := fun a b ↦ U.toMatrix a b * V.toMatrix a b
  have hUV : inner ℝ U V = 0 := by
    rw [P.inner_eq_projA_add_projAPerp, hpA, hpP, inner_zero_left, inner_zero_right, add_zero]
  have hpn : ∀ a b, 0 < d a → d b < 0 →
      f a b = (d a * (-d b) / (d a - d b) ^ 2) * (H.toMatrix a b) ^ 2 := fun a b ha hb ↦ by
    dsimp only [f, U, V]; rw [toMatrix_posPartFirstDerivDiag_pos_neg d H ha hb,
      toMatrix_negPartFirstDerivDiag_pos_neg d H ha hb]
    have : d a - d b ≠ 0 := by linarith
    field_simp [this]
  have hnn : ∀ a b, 0 ≤ if d a = 0 ∧ d b = 0 then 0 else f a b := fun a b ↦ by
    split_ifs with h0
    · rfl
    · rcases lt_trichotomy (d a) 0 with ha | ha | ha <;>
        rcases lt_trichotomy (d b) 0 with hb | hb | hb
      · simp [f, U, toMatrix_posPartFirstDerivDiag_neg_nonpos d H ha hb.le]
      · simp [f, U, toMatrix_posPartFirstDerivDiag_neg_nonpos d H ha hb.le]
      · rw [show f a b = f b a by dsimp [f]; rw [U.toMatrix_apply_comm, V.toMatrix_apply_comm],
          hpn b a hb ha]; have : 0 < -d a := neg_pos.mpr ha; positivity
      · simp [f, U, toMatrix_posPartFirstDerivDiag_zero_neg d H ha hb]
      · exact absurd ⟨ha, hb⟩ h0
      · simp [f, V, toMatrix_negPartFirstDerivDiag_zero_pos d H ha hb]
      · rw [hpn a b ha hb]; have : 0 < -d b := neg_pos.mpr hb; positivity
      · simp [f, V, toMatrix_negPartFirstDerivDiag_pos_nonneg d H ha hb.ge]
      · simp [f, V, toMatrix_negPartFirstDerivDiag_pos_nonneg d H ha hb.le]
  have hoff : ∑ a : n, ∑ b : n, (if d a = 0 ∧ d b = 0 then 0 else f a b) = 0 := by
    have h0blk : ∑ a : n, ∑ b : n, (if d a = 0 ∧ d b = 0 then f a b else 0) = 0 := by
      rw [sum_eq_sum_subtype_of_zero (fun k ↦ d k = 0) _ fun _ ha ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [ha]]
      have heq : ∑ a : {k // d k = 0}, ∑ b : n, (if d a.1 = 0 ∧ d b = 0 then f a.1 b else 0) =
          inner ℝ H0.posPart H0.negPart := by
        rw [SymmFrobenius.inner_eq_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [sum_eq_sum_subtype_of_zero (fun k ↦ d k = 0) _ fun _ hb ↦ by simp [hb]]
        exact Finset.sum_congr rfl fun b _ ↦ by simp [f, U, V, H0, a.2, b.2]
      rw [heq, H0.inner_posPart_negPart]
    have hsplit : inner ℝ U V = (∑ a : n, ∑ b : n, if d a = 0 ∧ d b = 0 then f a b else 0) +
        ∑ a : n, ∑ b : n, if d a = 0 ∧ d b = 0 then 0 else f a b := by
      rw [SymmFrobenius.inner_eq_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦
        (Finset.sum_congr rfl fun b _ ↦ by
          dsimp only [f]; by_cases h : d a = 0 ∧ d b = 0 <;> simp [h]).trans Finset.sum_add_distrib
    linarith
  have hpair : ∀ a b, 0 < d a → d b < 0 → H.toMatrix a b = 0 := fun a b ha hb ↦ by
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ hnn x y).mp hoff a (Finset.mem_univ a)
    have hent := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnn a y).mp hrow b (Finset.mem_univ b)
    simp only [show ¬(d a = 0 ∧ d b = 0) from fun h ↦ ha.ne' h.1, ↓reduceIte, hpn a b ha hb]
      at hent
    have : 0 < -d b := neg_pos.mpr hb; have : 0 < d a - d b := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hent).resolve_left (by positivity : (0 : ℝ) < _).ne')
  exact hij.elim (fun ⟨hi, hj⟩ ↦ hpair i j hi hj)
    (fun ⟨hi, hj⟩ ↦ by rw [H.toMatrix_apply_comm]; exact hpair j i hj hi)

/-- Under alignment, `U ∈ P.coneCX isP d` and `V ∈ P.coneCS isP d` are recovered by the
first-order directional derivatives of `posPart` and `negPart` at `Zbar` along `U + V`. -/
theorem StandardSdp.coneCX_add_coneCS_deriv [DecidableEq n] {P : StandardSdp n m} {σ : ℝ}
    {Zbar Xsc Ssc : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) {U V : SymmFrobenius n}
    (hU : U ∈ P.coneCX isP d) (hV : V ∈ P.coneCS isP d) :
    firstDirDeriv SymmFrobenius.posPart Zbar (U + V) = U ∧
      firstDirDeriv SymmFrobenius.negPart Zbar (U + V) = V := by
  rw [hAlign.Zbar_eq, firstDirDeriv_posPart_diag, firstDirDeriv_negPart_diag]
  obtain ⟨_, hU_neg, hU_z, hU_psd⟩ := (P.mem_coneCX_iff isP d U).mp hU
  obtain ⟨_, hV_pos, hV_z, hV_nsd⟩ := (P.mem_coneCS_iff isP d V).mp hV
  set U0 := principalSubmatrix (fun k ↦ d k = 0) U
  set V0 := principalSubmatrix (fun k ↦ d k = 0) V
  have hU0_psd : U0 ∈ ProperCone.psdCone {k // d k = 0} :=
    ProperCone.mem_psdCone_iff.mpr <| psd_of_zero_outside (fun k : {k // d k = 0} ↦ isP k.1)
      (fun a b hab ↦ hU_z a.1 b.1 a.2 b.2 hab) <|
        psd_submatrix_of_eq hU_psd (fun a ↦ ⟨a.1.1, a.1.2, a.2⟩) (fun _ _ ↦ rfl)
  have hV0_pol : V0 ∈ (ProperCone.psdCone {k // d k = 0}).polar :=
    ProperCone.mem_polar_psdCone_iff.mpr <| ProperCone.mem_psdCone_iff.mpr <|
      psd_of_zero_outside (fun k : {k // d k = 0} ↦ ¬ isP k.1) (fun a b hab ↦ by
        simp [V0, hV_z a.1 b.1 a.2 b.2 (hab.imp not_not.mp not_not.mp)]) <|
        psd_submatrix_of_eq hV_nsd (fun a ↦ ⟨a.1.1, a.1.2, a.2⟩) (fun _ _ ↦ by simp [V0])
  have hU0V0 : inner ℝ U0 V0 = 0 := by
    rw [SymmFrobenius.inner_eq_sum]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases ha : isP a.1
    · rw [show V0.toMatrix a b = 0 from hV_z a.1 b.1 a.2 b.2 (Or.inl ha), mul_zero]
    · rw [show U0.toMatrix a b = 0 from hU_z a.1 b.1 a.2 b.2 (Or.inl ha), zero_mul]
  have hmor := (ProperCone.eq_proj_and_polar_proj_iff (K := ProperCone.psdCone {k // d k = 0})
    (z := U0 + V0) (x := U0) (y := V0)).mpr ⟨hU0_psd, hV0_pol, hU0V0, rfl⟩
  rw [ProperCone.psdCone_proj_eq_posPart, ProperCone.polar_psdCone_proj_eq_negPart] at hmor
  have hpos : posPartFirstDerivDiag d (U + V) = U := by
    ext i j
    rcases lt_trichotomy (d i) 0 with hi | hi | hi <;>
      rcases lt_trichotomy (d j) 0 with hj | hj | hj
    · rw [toMatrix_posPartFirstDerivDiag_neg_nonpos d _ hi hj.le, hU_neg i j (Or.inl hi)]
    · rw [toMatrix_posPartFirstDerivDiag_neg_nonpos d _ hi hj.le, hU_neg i j (Or.inl hi)]
    · rw [toMatrix_posPartFirstDerivDiag_neg_pos d _ hi hj, map_add, Matrix.add_apply,
        hU_neg i j (Or.inl hi), hV_pos i j (Or.inr hj), add_zero, mul_zero]
    · rw [toMatrix_posPartFirstDerivDiag_zero_neg d _ hi hj, hU_neg i j (Or.inr hj)]
    · rw [toMatrix_posPartFirstDerivDiag_zero_zero d (U + V) hi hj,
        show principalSubmatrix (fun k ↦ d k = 0) (U + V) = U0 + V0 by ext a b; simp [U0, V0],
        ← hmor.1]; rfl
    · rw [toMatrix_posPartFirstDerivDiag_zero_pos d _ hi hj, map_add, Matrix.add_apply,
        hV_pos i j (Or.inr hj), add_zero]
    · rw [toMatrix_posPartFirstDerivDiag_pos_neg d _ hi hj, map_add, Matrix.add_apply,
        hU_neg i j (Or.inr hj), hV_pos i j (Or.inl hi), add_zero, mul_zero]
    · rw [toMatrix_posPartFirstDerivDiag_pos_nonneg d _ hi hj.ge, map_add, Matrix.add_apply,
        hV_pos i j (Or.inl hi), add_zero]
    · rw [toMatrix_posPartFirstDerivDiag_pos_nonneg d _ hi hj.le, map_add, Matrix.add_apply,
        hV_pos i j (Or.inl hi), add_zero]
  have hsum := posPartFirstDerivDiag_add_negPartFirstDerivDiag d (U + V)
  rw [hpos] at hsum; exact ⟨hpos, add_left_cancel hsum⟩

/-- Under alignment, every `H ∈ P.coneC Zbar` splits via `firstDirDeriv posPart` and
`firstDirDeriv negPart` into `P.coneCX isP d` and `P.coneCS isP d`, with vanishing `(1,4)` and
`(2,3)` blocks and semidefinite `(2,2)` and `(3,3)` blocks (`prop:soa:coneC` Part 2). -/
theorem StandardSdp.mem_coneC_aligned_decomp [DecidableEq n] {P : StandardSdp n m} {σ : ℝ}
    {Zbar Xsc Ssc : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) {H : SymmFrobenius n} (hH : H ∈ P.coneC Zbar) :
    firstDirDeriv SymmFrobenius.posPart Zbar H ∈ P.coneCX isP d ∧
      firstDirDeriv SymmFrobenius.negPart Zbar H ∈ P.coneCS isP d ∧
      (∀ i j, ((0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j)) → H.toMatrix i j = 0) ∧
      (∀ i j, d i = 0 → d j = 0 → ((isP i ∧ ¬ isP j) ∨ (¬ isP i ∧ isP j)) → H.toMatrix i j = 0) ∧
      (principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) H).toMatrix.PosSemidef ∧
      (-(principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) H).toMatrix).PosSemidef := by
  classical
  obtain ⟨hpA, hpP⟩ := (P.mem_coneC_iff_proj Zbar H).mp hH
  have h14 : ∀ i j, ((0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j)) → H.toMatrix i j = 0 :=
    fun _ _ hij ↦ P.coneC_diag_pos_neg_zero d (hAlign.Zbar_eq ▸ hH) hij
  set U := firstDirDeriv SymmFrobenius.posPart Zbar H
  set V := firstDirDeriv SymmFrobenius.negPart Zbar H
  have hU_eq : U = posPartFirstDerivDiag d H := by
    simp only [U, hAlign.Zbar_eq, firstDirDeriv_posPart_diag]
  have hV_eq : V = negPartFirstDerivDiag d H := by
    simp only [V, hAlign.Zbar_eq, firstDirDeriv_negPart_diag]
  set H0 := principalSubmatrix (fun k ↦ d k = 0) H
  have hU_Ssc : inner ℝ U Ssc = 0 := by
    have hU_Sbar : inner ℝ U (σ⁻¹ • (-Zbar.negPart)) = 0 := by
      rw [hAlign.Zbar_eq, diagSymm_negPart_scaled]
      refine inner_diagSymm_eq_zero_of_diag_zero U _ fun i ↦ ?_
      rcases lt_or_ge (d i) 0 with hi | hi
      · simp [hU_eq, toMatrix_posPartFirstDerivDiag_neg_nonpos d H hi hi.le]
      · simp [min_eq_right hi]
    have hle := P.abs_inner_le_of_norm_projA_le hAlign.Sbar_mem_dualOptSet
      (by rw [hpA, norm_zero] : ‖P.projA U‖ ≤ 0) hU_Sbar hAlign.Ssc_mem
    rw [mul_zero] at hle; exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  have hH0pos_zero : ∀ a b : {k // d k = 0}, (¬ isP a.1 ∨ ¬ isP b.1) →
      H0.posPart.toMatrix a b = 0 := fun a b hab ↦
    zero_block_of_inner_posDef (ProperCone.mem_psdCone_iff.mp H0.posPart_mem_psdCone)
      hAlign.Ssc_posDef hU_Ssc (fun c₁ c₂ ↦ by simp [hU_eq, c₁.2, c₂.2, H0]) (fun i j hnot ↦ by
        by_cases hpi : isP i; · simp [hAlign.Ssc_zero i j (Or.inl hpi)]
        by_cases hpj : isP j; · simp [hAlign.Ssc_zero i j (Or.inr hpj)]
        rcases lt_or_eq_of_le (hAlign.d_nonpos_of_not_isP i hpi) with hlt | heqi
        · simp [hU_eq, hlt, hAlign.d_nonpos_of_not_isP j hpj]
        · rcases lt_or_eq_of_le (hAlign.d_nonpos_of_not_isP j hpj) with hltj | heqj
          · simp [hU_eq, heqi, hltj]
          · exact absurd ⟨⟨heqi, hpi⟩, ⟨heqj, hpj⟩⟩ hnot) hab
  have hV_Xsc : inner ℝ (-V) Xsc = 0 := by
    have hV_Xbar : inner ℝ V Zbar.posPart = 0 := by
      rw [hAlign.Zbar_eq, posPart_diagSymm]
      refine inner_diagSymm_eq_zero_of_diag_zero V _ fun i ↦ ?_
      rcases le_or_gt (d i) 0 with hi | hi
      · simp [max_eq_right hi]
      · simp [hV_eq, toMatrix_negPartFirstDerivDiag_pos_nonneg d H hi hi.le]
    have hle := P.abs_inner_le_of_norm_projAPerp_le hAlign.Xbar_mem_primalOptSet
      (by rw [hpP, norm_zero] : ‖P.projAPerp V‖ ≤ 0) hV_Xbar hAlign.Xsc_mem
    rw [mul_zero] at hle
    rw [inner_neg_left, abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)), neg_zero]
  have hH0neg_zero : ∀ a b : {k // d k = 0}, (isP a.1 ∨ isP b.1) →
      H0.negPart.toMatrix a b = 0 := fun a b hab ↦ by
    have h0 := zero_block_of_inner_posDef
      (ProperCone.mem_psdCone_iff.mp H0.neg_negPart_mem_psdCone)
      hAlign.Xsc_posDef hV_Xsc (fun c₁ c₂ ↦ by simp [hV_eq, c₁.2, c₂.2, H0]) (fun i j hnot ↦ by
        by_cases hpi : isP i
        · by_cases hpj : isP j
          · rcases eq_or_lt_of_le (hAlign.d_nonneg_of_isP i hpi) with heqi | hlti
            · rcases eq_or_lt_of_le (hAlign.d_nonneg_of_isP j hpj) with heqj | hltj
              · exact absurd ⟨⟨heqi.symm, hpi⟩, ⟨heqj.symm, hpj⟩⟩ hnot
              · simp [hV_eq, heqi.symm, hltj]
            · simp [hV_eq, hlti, hAlign.d_nonneg_of_isP j hpj]
          · simp [hAlign.Xsc_zero i j (Or.inr hpj)]
        · simp [hAlign.Xsc_zero i j (Or.inl hpi)]) hab
    simpa using h0
  have hU_mem : U ∈ P.coneCX isP d := (P.mem_coneCX_iff isP d U).mpr ⟨hpA,
    fun _ _ hij ↦ hU_eq ▸ posPartFirstDerivDiag_eq_zero_of_neg d h14 hij,
    fun i j hi hj hnp ↦ by simpa [hU_eq, hi, hj, H0] using hH0pos_zero ⟨i, hi⟩ ⟨j, hj⟩ hnp,
    psd_submatrix_of_eq (ProperCone.mem_psdCone_iff.mp H0.posPart_mem_psdCone)
      (fun a ↦ ⟨a.1, a.2.1⟩) fun a b ↦ by simp [hU_eq, a.2.1, b.2.1, H0]⟩
  have hV_mem : V ∈ P.coneCS isP d := (P.mem_coneCS_iff isP d V).mpr ⟨hpP,
    fun _ _ hij ↦ hV_eq ▸ negPartFirstDerivDiag_eq_zero_of_pos d h14 hij,
    fun i j hi hj hp ↦ by simpa [hV_eq, hi, hj, H0] using hH0neg_zero ⟨i, hi⟩ ⟨j, hj⟩ hp,
    psd_submatrix_of_eq (ProperCone.mem_psdCone_iff.mp H0.neg_negPart_mem_psdCone)
      (fun a ↦ ⟨a.1, a.2.1⟩) fun a b ↦ by simp [hV_eq, a.2.1, b.2.1, H0]⟩
  have hH0_sum : ∀ a b : {k // d k = 0},
      H0.posPart.toMatrix a b + H0.negPart.toMatrix a b = H.toMatrix a.1 b.1 := fun a b ↦ by
    simpa only [map_add, Matrix.add_apply, toMatrix_principalSubmatrix_apply, H0] using
      congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix a b) H0.posPart_add_negPart
  refine ⟨hU_mem, hV_mem, h14, fun i j hi hj hcross ↦ ?_,
    psd_submatrix_of_eq ((P.mem_coneCX_iff isP d U).mp hU_mem).2.2.2 id fun a b ↦ by
      simp [hU_eq, a.2.1, b.2.1, ← hH0_sum ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩,
        hH0neg_zero ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩ (Or.inl a.2.2), H0],
    psd_submatrix_of_eq ((P.mem_coneCS_iff isP d V).mp hV_mem).2.2.2 id fun a b ↦ by
      simp [hV_eq, a.2.1, b.2.1, ← hH0_sum ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩,
        hH0pos_zero ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩ (Or.inl a.2.2), H0]⟩
  rw [← hH0_sum ⟨i, hi⟩ ⟨j, hj⟩]
  rcases hcross with ⟨hpi, hnj⟩ | ⟨hni, hpj⟩
  · rw [hH0pos_zero ⟨i, hi⟩ ⟨j, hj⟩ (Or.inr hnj), hH0neg_zero ⟨i, hi⟩ ⟨j, hj⟩ (Or.inl hpi),
      add_zero]
  · rw [hH0pos_zero ⟨i, hi⟩ ⟨j, hj⟩ (Or.inl hni), hH0neg_zero ⟨i, hi⟩ ⟨j, hj⟩ (Or.inr hpj),
      add_zero]

/-- **Proposition 2 (`prop:soa:coneC`), Part (2)**: Under alignment,
$\mathcal{C} = \mathcal{C}_X + \mathcal{C}_S$. -/
theorem StandardSdp.coneC_eq_coneCX_add_coneCS [DecidableEq n] {P : StandardSdp n m} {σ : ℝ}
    {Zbar Xsc Ssc : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) :
    (P.coneC Zbar : Set (SymmFrobenius n)) =
      (P.coneCX isP d : Set (SymmFrobenius n)) + (P.coneCS isP d : Set (SymmFrobenius n)) := by
  ext H; simp only [SetLike.mem_coe, Set.mem_add]
  refine ⟨fun hH ↦ ?_, ?_⟩
  · obtain ⟨hU, hV, _, _, _, _⟩ := P.mem_coneC_aligned_decomp hAlign hH
    exact ⟨_, hU, _, hV, firstDirDeriv_posPart_add_negPart Zbar H⟩
  · rintro ⟨U, hU, V, hV, rfl⟩
    obtain ⟨hp, hn⟩ := P.coneCX_add_coneCS_deriv hAlign hU hV
    rw [P.mem_coneC_iff_proj, hp, hn]
    exact ⟨((P.mem_coneCX_iff isP d U).mp hU).1, ((P.mem_coneCS_iff isP d V).mp hV).1⟩

/-- Uniqueness of the $\mathcal{C}_X + \mathcal{C}_S$ decomposition for `H ∈ P.coneC Zbar`. -/
theorem StandardSdp.existsUnique_coneCX_add_coneCS_of_mem_coneC [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) {H : SymmFrobenius n} (hH : H ∈ P.coneC Zbar) :
    ∃! p : SymmFrobenius n × SymmFrobenius n,
      p.1 ∈ P.coneCX isP d ∧ p.2 ∈ P.coneCS isP d ∧ H = p.1 + p.2 := by
  obtain ⟨hU, hV, _, _, _, _⟩ := P.mem_coneC_aligned_decomp hAlign hH
  refine ⟨(_, _), ⟨hU, hV, (firstDirDeriv_posPart_add_negPart Zbar H).symm⟩, ?_⟩
  rintro ⟨U, V⟩ ⟨hUm, hVm, rfl⟩
  obtain ⟨hp, hn⟩ := P.coneCX_add_coneCS_deriv hAlign hUm hVm
  exact Prod.ext hp.symm hn.symm

end ConeCStructure

end Papers.arxiv_2602_20103

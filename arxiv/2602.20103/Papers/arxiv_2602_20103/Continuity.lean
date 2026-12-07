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

public import Papers.arxiv_2602_20103.AffineGeometry
public import Papers.arxiv_2602_20103.Kernel
public import Papers.arxiv_2602_20103.PrimalDualMdv

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Almost-Sure Continuity of the Local Second-Order Limit Map $\phi(\bar{Z}; \cdot)$

Formalizes Section 8.2 (`sections/mdvZ_continuity.tex`, lines 89–233) of Kang & Yang
(`arXiv:2602.20103v3`) under standard Lean axioms:

1. **Lemma 11** (`lem:mdvZ-continuity:nonsingular-H00`): Continuity of $\phi(\bar{Z}; \cdot)$
   (and $\phi_{\mathsf{P}}$, $\phi_{\mathsf{D}}$) within $\mathcal{C}(\bar{Z})$ at every
   $\bar{H} \in \mathcal{C}(\bar{Z})$ whose $(\alpha_0, \alpha_0)$ principal block is nonsingular,
   in aligned (`StandardSdp.IsAlignedDiag.continuousWithinAt_mdvZ_of_det_ne_zero`), diagonalized
   (`StandardSdp.continuousWithinAt_mdvZ_of_diag_det_ne_zero`), coordinate-free kernel
   (`StandardSdp.continuousWithinAt_mdvZ_of_nondegenerate_ker`), and nonsingular-$\bar{Z}$
   (`StandardSdp.continuousWithinAt_mdvZ_of_det_ne_zero`) forms.
2. **Proposition 10** (`prop:mdvZ-continuity:measure-zero`): The locus of discontinuity points of
   $\phi(\bar{Z}; \cdot)$ in $\mathcal{C}(\bar{Z})$ has $\rho_{\mathcal{L}}$-measure zero on
   $\mathcal{L} = \mathrm{span}(\mathcal{C}(\bar{Z}))$
   (`StandardSdp.subspaceLebesgue_discontinuity_mdvZ_eq_zero`).
3. **Proposition 11** (`prop:mdvZ-continuity:coneC-divide-coneT`): Either
   $\mathcal{T} = \mathcal{C}$, or $\mathcal{T} \subsetneq \mathcal{C}$ and
   $\rho_{\mathcal{L}}(\mathcal{C} \setminus \mathcal{T}) = \infty$
   (`StandardSdp.coneT_eq_coneC_or_subspaceLebesgue_diff_eq_top`).
-/

public section

namespace Papers.arxiv_2602_20103

open Filter MeasureTheory Topology
open Matrix (SymmFrobenius orthogonalGroup)
open scoped Matrix

/-! ### 1. Continuity of `posPart`, `upsilon`, `calE`, and `calEP` on `coneC` -/

section OperatorContinuity
variable {n m : Type*} [Fintype n] [Fintype m]

private lemma tendsto_finset_sum_univ {α β : Type*} [Fintype α] {l : Filter β}
    {f : α → β → ℝ} {b : α → ℝ} (hf : ∀ a, Tendsto (f a) l (𝓝 (b a))) :
    Tendsto (fun x ↦ ∑ a : α, f a x) l (𝓝 (∑ a : α, b a)) := by
  classical
  have h : ∀ s : Finset α, Tendsto (fun x ↦ ∑ a ∈ s, f a x) l (𝓝 (∑ a ∈ s, b a)) := fun s ↦
    Finset.induction_on s (by simp [tendsto_const_nhds]) fun a s ha ih ↦ by
      simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  exact h Finset.univ

private lemma continuous_finset_sum_univ {α β : Type*} [Fintype α] [TopologicalSpace β]
    {f : α → β → ℝ} (hf : ∀ a, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a : α, f a x) := by
  rw [continuous_iff_continuousAt]
  exact fun x ↦ tendsto_finset_sum_univ fun a ↦ (hf a).continuousAt

private lemma tendsto_of_toMatrix_tendsto_filter {α β : Type*} [Fintype α]
    {l : Filter β} {F : β → SymmFrobenius α} {B : SymmFrobenius α}
    (h : ∀ i j : α, Tendsto (fun x ↦ (F x).toMatrix i j) l (𝓝 (B.toMatrix i j))) :
    Tendsto F l (𝓝 B) := by
  classical
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Tendsto (fun x ↦ ∑ i : α, ∑ j : α,
      ((F x).toMatrix i j - B.toMatrix i j) ^ 2) l (𝓝 0) := by
    simpa using tendsto_finset_sum_univ fun i ↦
      tendsto_finset_sum_univ fun j ↦ ((h i j).sub_const (B.toMatrix i j)).pow 2
  exact (by simpa using hsum.sqrt : Tendsto (fun x ↦ √(∑ i, ∑ j,
    ((F x).toMatrix i j - B.toMatrix i j) ^ 2)) l (𝓝 0)).congr fun x ↦ by
    rw [SymmFrobenius.norm_eq_sqrt_sum_sq]; congr 1

/-- `upsilon Zbar` is continuous on `SymmFrobenius n`. -/
theorem continuous_upsilon (Zbar : SymmFrobenius n) : Continuous (upsilon Zbar) := by
  classical
  rw [continuous_iff_continuousAt]
  intro Hbar
  refine tendsto_of_toMatrix_tendsto_filter fun i j ↦ ?_
  have hmat : Continuous (fun H : SymmFrobenius n ↦ (upsilon Zbar H).toMatrix) := by
    simp_rw [upsilon_def]
    exact ((((continuous_const.mul SymmFrobenius.continuous_toMatrix).mul
      continuous_const).mul SymmFrobenius.continuous_toMatrix).mul
      continuous_const).const_smul (2 : ℝ)
  exact ((continuous_apply j).comp ((continuous_apply i).comp hmat)).continuousAt.tendsto

/-- On the subspace where the `(+,-)` and `(-,+)` off-diagonal blocks vanish, `calE (diagSymm d)`
is continuous. -/
theorem continuousOn_calE_diag_offZero [DecidableEq n] (d : n → ℝ) :
    ContinuousOn (calE (diagSymm d))
      {H : SymmFrobenius n |
        ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0} := by
  intro Hbar hHbar
  refine tendsto_of_toMatrix_tendsto_filter fun i j ↦ ?_
  have hSub : Continuous (principalSubmatrix (fun m ↦ d m = 0) :
      SymmFrobenius n → SymmFrobenius {m // d m = 0}) := by
    rw [continuous_iff_continuousAt]
    intro H0
    refine tendsto_of_toMatrix_tendsto_filter fun a b ↦ ?_
    simpa only [toMatrix_principalSubmatrix_apply] using
      (SymmFrobenius.continuous_toMatrix_apply a.1 b.1).continuousAt.tendsto
  have hPosPart : Continuous (SymmFrobenius.posPart :
      SymmFrobenius {m // d m = 0} → SymmFrobenius {m // d m = 0}) := by
    rw [show (SymmFrobenius.posPart :
        SymmFrobenius {m // d m = 0} → SymmFrobenius {m // d m = 0}) =
        (ProperCone.psdCone {m // d m = 0}).proj from
      funext fun X ↦ (ProperCone.psdCone_proj_eq_posPart X).symm]
    exact (ProperCone.psdCone {m // d m = 0}).continuous_proj
  have hP0 := fun a b ↦ (SymmFrobenius.continuous_toMatrix_apply a b).comp (hPosPart.comp hSub)
  have hN0 := fun a b ↦ (SymmFrobenius.continuous_toMatrix_apply a b).comp (hPosPart.comp hSub.neg)
  have hEnt := SymmFrobenius.continuous_toMatrix_apply (n := n)
  have hSubSum : ∀ (f : {k // d k = 0} → SymmFrobenius n → ℝ),
      (∀ k, Continuous (f k)) → ∀ c : ℝ,
      ContinuousWithinAt (fun H ↦ c * ∑ k : {k // d k = 0}, f k H)
        {H | ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0} Hbar :=
    fun f hf c ↦ (continuous_const.mul (continuous_finset_sum_univ hf)).continuousWithinAt
  have hFullSum : ∀ (c : ℝ) (w : n → ℝ),
      ContinuousWithinAt (fun H : SymmFrobenius n ↦ c * ∑ k : n,
        w k * H.toMatrix i k * H.toMatrix k j)
        {H | ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0} Hbar :=
    fun c w ↦ (continuous_const.mul <| continuous_finset_sum_univ fun k ↦
      (continuous_const.mul (hEnt i k)).mul (hEnt k j)).continuousWithinAt
  rcases lt_trichotomy (d i) 0 with hi | hi | hi <;>
    rcases lt_trichotomy (d j) 0 with hj | hj | hj
  · exact continuous_const.continuousWithinAt.congr
      (fun H hH ↦ toMatrix_calE_diag_neg_neg d hH hi hj) (toMatrix_calE_diag_neg_neg d hHbar hi hj)
  · exact (hSubSum (fun k H ↦ H.toMatrix i k.1 * (principalSubmatrix (fun m ↦ d m =
    0) H).posPart.toMatrix k ⟨j, hj⟩)
      (fun k ↦ (hEnt i k.1).mul (hP0 k ⟨j, hj⟩)) (2 / (-d i))).congr
      (fun H hH ↦ toMatrix_calE_diag_neg_zero d hH hi hj)
        (toMatrix_calE_diag_neg_zero d hHbar hi hj)
  · exact (hFullSum 2 fun k ↦ if d k = 0 then 1 / (d j - d i) else 0).congr
      (fun H hH ↦ by rw [toMatrix_calE_diag_neg_pos d hH hi hj, Finset.sum_filter]; simp)
      (by rw [toMatrix_calE_diag_neg_pos d hHbar hi hj, Finset.sum_filter]; simp)
  · exact (hSubSum (fun k H ↦ (principalSubmatrix (fun m ↦ d m =
    0) H).posPart.toMatrix ⟨i, hi⟩ k * H.toMatrix k.1 j)
      (fun k ↦ (hP0 ⟨i, hi⟩ k).mul (hEnt k.1 j)) (2 / (-d j))).congr
      (fun H hH ↦ toMatrix_calE_diag_zero_neg d hH hi hj)
        (toMatrix_calE_diag_zero_neg d hHbar hi hj)
  · exact (hFullSum 2 fun k ↦ if 0 < d k then 1 / d k else 0).congr
      (fun H _ ↦ by rw [toMatrix_calE_diag_zero_zero d H hi hj, Finset.sum_filter]; simp)
      (by rw [toMatrix_calE_diag_zero_zero d Hbar hi hj, Finset.sum_filter]; simp)
  · exact (hSubSum (fun k H ↦ (-principalSubmatrix (fun m ↦ d m =
    0) H).posPart.toMatrix ⟨i, hi⟩ k * H.toMatrix k.1 j)
      (fun k ↦ (hN0 ⟨i, hi⟩ k).mul (hEnt k.1 j)) (-(2 / d j))).congr
      (fun H hH ↦ toMatrix_calE_diag_zero_pos d hH hi hj)
        (toMatrix_calE_diag_zero_pos d hHbar hi hj)
  · exact (hFullSum 2 fun k ↦ if d k = 0 then 1 / (d i - d j) else 0).congr
      (fun H hH ↦ by rw [toMatrix_calE_diag_pos_neg d hH hi hj, Finset.sum_filter]; simp)
      (by rw [toMatrix_calE_diag_pos_neg d hHbar hi hj, Finset.sum_filter]; simp)
  · exact (hSubSum (fun k H ↦ H.toMatrix i k.1 * (-principalSubmatrix (fun m ↦ d m =
    0) H).posPart.toMatrix k ⟨j, hj⟩)
      (fun k ↦ (hEnt i k.1).mul (hN0 k ⟨j, hj⟩)) (-(2 / d i))).congr
      (fun H hH ↦ toMatrix_calE_diag_pos_zero d hH hi hj)
        (toMatrix_calE_diag_pos_zero d hHbar hi hj)
  · exact continuous_const.continuousWithinAt.congr
      (fun H hH ↦ toMatrix_calE_diag_pos_pos d hH hi hj) (toMatrix_calE_diag_pos_pos d hHbar hi hj)

/-- `calE Zbar` is continuous on the first-order critical cone `P.coneC Zbar`. -/
theorem StandardSdp.continuousOn_calE_coneC (P : StandardSdp n m) (Zbar : SymmFrobenius n) :
    ContinuousOn (calE Zbar) (P.coneC Zbar : Set (SymmFrobenius n)) := by
  classical
  obtain ⟨Q, d, hZ⟩ := exists_conjOrth_eq_diagSymm Zbar
  have hmaps : Set.MapsTo (conjOrthLinearIsometryEquiv Q⁻¹).toContinuousLinearMap
      (P.coneC Zbar : Set (SymmFrobenius n))
      {H | ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0} := by
    intro H hH i j hij
    have hm := (P.mem_coneC_conjOrth_iff Q Zbar (arxiv_2602_20103.conjOrth Q⁻¹ H)).mpr
      (by rwa [conjOrth_conjOrth_inv])
    rw [show arxiv_2602_20103.conjOrth Q⁻¹ Zbar = diagSymm d by
      simpa using congrArg (arxiv_2602_20103.conjOrth Q⁻¹) hZ] at hm
    exact (P.conjOrth Q).coneC_diag_pos_neg_zero d hm hij
  refine ((conjOrthLinearIsometryEquiv Q).toContinuousLinearMap.continuous.comp_continuousOn
    ((continuousOn_calE_diag_offZero d).comp
      (conjOrthLinearIsometryEquiv Q⁻¹).toContinuousLinearMap.continuous.continuousOn
      hmaps)).congr fun H _ ↦ ?_
  change calE Zbar H = arxiv_2602_20103.conjOrth Q
    (calE (diagSymm d) (arxiv_2602_20103.conjOrth Q⁻¹ H))
  rw [← calE_conjOrth Q (diagSymm d) (arxiv_2602_20103.conjOrth Q⁻¹ H), ← hZ,
    conjOrth_conjOrth_inv]

/-- `calEP Zbar` is continuous on the first-order critical cone `P.coneC Zbar`. -/
theorem StandardSdp.continuousOn_calEP_coneC (P : StandardSdp n m) (Zbar : SymmFrobenius n) :
    ContinuousOn (calEP Zbar) (P.coneC Zbar : Set (SymmFrobenius n)) :=
  ((continuous_upsilon Zbar).continuousOn.sub (P.continuousOn_calE_coneC Zbar)).congr fun H _ ↦
    eq_sub_of_add_eq' (calE_add_calEP Zbar H)

end OperatorContinuity

/-! ### 2. Fixed decoupled cones at nonsingular `H00` and Lemma 11 -/

section Lemma11
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Orthogonal equivariance of `StandardSdp.mdvX`. -/
theorem StandardSdp.mdvX_conjOrth [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (Zbar H : SymmFrobenius n) :
    (P.conjOrth Q).mdvX (arxiv_2602_20103.conjOrth Q⁻¹ Zbar)
      (arxiv_2602_20103.conjOrth Q⁻¹ H) =
      arxiv_2602_20103.conjOrth Q⁻¹ (P.mdvX Zbar H) := by
  rw [mdvX_def, mdvX_def, P.mdvZ_conjOrth, thetaPos_conjOrth]

/-- Orthogonal equivariance of `StandardSdp.mdvS`. -/
theorem StandardSdp.mdvS_conjOrth [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (σ : ℝ) (Zbar H : SymmFrobenius n) :
    (P.conjOrth Q).mdvS σ (arxiv_2602_20103.conjOrth Q⁻¹ Zbar)
      (arxiv_2602_20103.conjOrth Q⁻¹ H) =
      arxiv_2602_20103.conjOrth Q⁻¹ (P.mdvS σ Zbar H) := by
  rw [mdvS_def, mdvS_def, P.mdvZ_conjOrth, thetaNeg_conjOrth, conjOrth_smul]

private noncomputable def fixedDecoupledCone
    (proj : SymmFrobenius n →ₗ[ℝ] SymmFrobenius m)
    (offZero : n → Prop) (d : n → ℝ) (q : n → Prop) : ProperCone ℝ (SymmFrobenius n) where
  carrier := {W | proj W = 0 ∧ (∀ i j, offZero i ∨ offZero j → W.toMatrix i j = 0) ∧
    (∀ i j, d i = 0 → d j = 0 → (q i ∨ q j) → W.toMatrix i j = 0)}
  zero_mem' := ⟨map_zero _, fun _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], fun i j h ↦ by simp [hx.2.1 i j h, hy.2.1 i j h],
    fun i j hi hj h ↦ by simp [hx.2.2 i j hi hj h, hy.2.2 i j hi hj h]⟩
  smul_mem' c x hx := ⟨by change proj ((c : ℝ) • x) = 0; simp [hx.1],
    fun i j h ↦ by change ((c : ℝ) • x).toMatrix i j = 0; simp [hx.2.1 i j h],
    fun i j hi hj h ↦ by change ((c : ℝ) • x).toMatrix i j = 0; simp [hx.2.2 i j hi hj h]⟩
  isClosed' := by
    rw [show {W : SymmFrobenius n | proj W = 0 ∧
        (∀ i j, offZero i ∨ offZero j → W.toMatrix i j = 0) ∧
        (∀ i j, d i = 0 → d j = 0 → (q i ∨ q j) → W.toMatrix i j = 0)} =
        proj ⁻¹' {0} ∩ ({W | ∀ i j, offZero i ∨ offZero j → W.toMatrix i j = 0} ∩
          {W | ∀ i j, (d i = 0 ∧ d j = 0 ∧ (q i ∨ q j)) → W.toMatrix i j = 0}) by
      ext W
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, and_imp]]
    exact (isClosed_singleton.preimage proj.continuous_of_finiteDimensional).inter
      ((isClosed_forall_entries_zero _).inter (isClosed_forall_entries_zero _))

private lemma conjOrth_blockDiag_zero_off {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) (Q : orthogonalGroup α ℝ) (hQ : ∀ a b, p a ≠ p b → Q.1 a b = 0)
    (M : SymmFrobenius α) (hM : ∀ a b, (¬ p a ∨ ¬ p b) → M.toMatrix a b = 0)
    {a b : α} (hab : ¬ p a ∨ ¬ p b) : (conjOrth Q M).toMatrix a b = 0 := by
  classical
  rw [conjOrth_toMatrix, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hc : p c <;> by_cases hd : p d
  · rcases hab with ha | hb
    · rw [hQ a c (by simp [ha, hc]), zero_mul, zero_mul]
    · rw [Matrix.transpose_apply, hQ b d (by simp [hb, hd]), mul_zero]
  all_goals simp [hM, hc, hd]

private lemma fixedDecoupledCone_eq_of_empty [DecidableEq n]
    (C : ProperCone ℝ (SymmFrobenius n)) (proj : SymmFrobenius n →ₗ[ℝ] SymmFrobenius m)
    (offZero q : n → Prop) (d : n → ℝ) (Q0 : orthogonalGroup {i // d i = 0} ℝ)
    (p0 neg0 : {i // d i = 0} → Prop) [IsEmpty {a // p0 a}]
    (hQ0 : ∀ a b : {i // d i = 0}, q a.1 ≠ q b.1 → Q0.1 a b = 0)
    (hneg : ∀ a : {i // d i = 0}, neg0 a ↔ q a.1) (hp0_false : ∀ a : {i // d i = 0}, ¬ p0 a)
    (hmem : ∀ W : SymmFrobenius n, W ∈ C ↔
      proj W = 0 ∧ (∀ i j, offZero i ∨ offZero j → W.toMatrix i j = 0) ∧
      (∀ a b : {i // d i = 0}, neg0 a ∨ neg0 b ∨ (p0 a ∧ p0 b) →
        (conjOrth Q0⁻¹ (principalSubmatrix (fun k ↦ d k = 0) W)).toMatrix a b = 0) ∧
      (principalSubmatrix (fun a ↦ p0 a)
        (conjOrth Q0⁻¹ (principalSubmatrix (fun k ↦ d k = 0) W))).toMatrix.PosSemidef) :
    C = fixedDecoupledCone proj offZero d q := by
  classical
  apply SetLike.coe_injective; ext W
  rw [SetLike.mem_coe, SetLike.mem_coe, hmem W]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨h0, _⟩ i j hi hj hq ↦ ?_,
    fun hW0 ↦ ⟨fun a b hab ↦ ?_, Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨by ext i; exact IsEmpty.elim ‹IsEmpty {a // p0 a}› i,
        fun x ↦ by simp [Subsingleton.elim x 0]⟩⟩⟩
  · have hzero := conjOrth_blockDiag_zero_off (fun c : {k // d k = 0} ↦ ¬ q c.1) Q0
      (fun a b hab ↦ hQ0 a b fun h ↦ hab (by simp [h]))
      (conjOrth Q0⁻¹ (principalSubmatrix (fun k ↦ d k = 0) W))
      (fun a b hq' ↦ h0 a b (hq'.elim (fun ha ↦ Or.inl ((hneg a).mpr (not_not.mp ha)))
        (fun hb ↦ Or.inr (Or.inl ((hneg b).mpr (not_not.mp hb))))))
      (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) (hq.imp not_not.mpr not_not.mpr)
    rwa [conjOrth_conjOrth_inv] at hzero
  · have hq : q a.1 ∨ q b.1 := hab.elim (Or.inl ∘ (hneg a).mp) fun h ↦
      h.elim (Or.inr ∘ (hneg b).mp) fun ⟨ha0, _⟩ ↦ absurd ha0 (hp0_false a)
    exact conjOrth_blockDiag_zero_off (fun c : {k // d k = 0} ↦ ¬ q c.1) Q0⁻¹
      (fun a b hab ↦ by rw [orth_inv_val,
        Matrix.transpose_apply]; exact hQ0 b a fun h ↦ hab (by simp [h]))
      (principalSubmatrix (fun k ↦ d k = 0) W)
      (fun u v huv ↦ hW0 u.1 v.1 u.2 v.2 (huv.imp not_not.mp not_not.mp))
      (hq.imp not_not.mpr not_not.mpr)

private lemma mdv_eq_fixedProj_of_aligned_det_ne_zero [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc H : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ} (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    (hH : H ∈ P.coneC Zbar)
    (hdet : (principalSubmatrix (fun i ↦ d i = 0) H).toMatrix.det ≠ 0) :
    P.mdvX Zbar H =
      (fixedDecoupledCone (P.projA : SymmFrobenius n →ₗ[ℝ] SymmFrobenius n)
        (fun i ↦ d i < 0) d (fun i ↦ ¬ isP i)).proj (-calEP Zbar H) ∧
    P.mdvS σ Zbar H =
      -σ⁻¹ • (fixedDecoupledCone (P.projAPerp : SymmFrobenius n →ₗ[ℝ] SymmFrobenius n)
        (fun i ↦ 0 < d i) d isP).proj (-calE Zbar H) ∧
    P.mdvZ Zbar H =
      (fixedDecoupledCone (P.projA : SymmFrobenius n →ₗ[ℝ] SymmFrobenius n)
        (fun i ↦ d i < 0) d (fun i ↦ ¬ isP i)).proj (-calEP Zbar H) +
      (fixedDecoupledCone (P.projAPerp : SymmFrobenius n →ₗ[ℝ] SymmFrobenius n)
        (fun i ↦ 0 < d i) d isP).proj (-calE Zbar H) := by
  obtain ⟨Q0, e0, hQ0_blk, hH00, he0_P, he0_D⟩ := exists_blockDiag_orth_diag_H00 hAlign hH
  have he0_ne : ∀ a, e0 a ≠ 0 := fun a ↦ Finset.prod_ne_zero_iff.mp ((by
    rw [hH00, conjOrth_toMatrix, toMatrix_diagSymm, Matrix.det_mul, Matrix.det_mul,
      mul_right_comm, ← Matrix.det_mul, orth_mul_transpose, Matrix.det_one, one_mul,
      Matrix.det_diagonal] :
      (principalSubmatrix (fun i ↦ d i = 0) H).toMatrix.det = ∏ k, e0 k) ▸ hdet)
    a (Finset.mem_univ a)
  have : IsEmpty {a : {i // d i = 0} // e0 a = 0 ∧ isP a.1} := ⟨fun a ↦ he0_ne a.1 a.2.1⟩
  have : IsEmpty {a : {i // d i = 0} // e0 a = 0 ∧ ¬ isP a.1} := ⟨fun a ↦ he0_ne a.1 a.2.1⟩
  have hKPX_mem : ∀ W : SymmFrobenius n, W ∈ P.coneKPX isP d Q0 e0 ↔
      P.projA W = 0 ∧ (∀ i j, d i < 0 ∨ d j < 0 → W.toMatrix i j = 0) ∧
      (∀ a b : {i // d i = 0},
        e0 a < 0 ∨ e0 b < 0 ∨ (e0 a = 0 ∧ isP a.1) ∧ (e0 b = 0 ∧ isP b.1) →
        (conjOrth Q0⁻¹ (principalSubmatrix (fun k ↦ d k = 0) W)).toMatrix a b = 0) ∧
      (principalSubmatrix (fun a ↦ e0 a = 0 ∧ isP a.1)
        (conjOrth Q0⁻¹ (principalSubmatrix (fun k ↦ d k = 0) W))).toMatrix.PosSemidef := fun W ↦ by
    rw [P.mem_coneKPX_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
      forall₂_congr fun a b ↦ imp_congr_left ?_
    simp [he0_ne a]
  have hKPS_mem : ∀ W : SymmFrobenius n, W ∈ P.coneKPS isP d Q0 e0 ↔
      P.projAPerp W = 0 ∧ (∀ i j, 0 < d i ∨ 0 < d j → W.toMatrix i j = 0) ∧
      (∀ a b : {i // d i = 0},
        0 < e0 a ∨ 0 < e0 b ∨ (e0 a = 0 ∧ ¬ isP a.1) ∧ (e0 b = 0 ∧ ¬ isP b.1) →
        (conjOrth Q0⁻¹ (principalSubmatrix (fun k ↦ d k = 0) W)).toMatrix a b = 0) ∧
      (principalSubmatrix (fun a ↦ e0 a = 0 ∧ ¬ isP a.1)
        (conjOrth Q0⁻¹ (principalSubmatrix (fun k ↦ d k = 0) W))).toMatrix.PosSemidef := fun W ↦ by
    rw [P.mem_coneKPS_iff, show -(principalSubmatrix (fun a ↦ e0 a = 0 ∧ ¬ isP a.1)
        (conjOrth Q0⁻¹ (principalSubmatrix (fun k ↦ d k = 0) W))).toMatrix =
        (principalSubmatrix (fun a ↦ e0 a = 0 ∧ ¬ isP a.1)
        (conjOrth Q0⁻¹ (principalSubmatrix (fun k ↦ d k = 0) W))).toMatrix from
        Matrix.ext fun i ↦ IsEmpty.elim ‹IsEmpty {a : {i // d i = 0} // e0 a = 0 ∧ ¬ isP a.1}› i]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
      forall₂_congr fun a b ↦ imp_congr_left ?_
    simp [he0_ne a]
  rw [P.mdvX_eq_proj_coneKPX hAlign hQ0_blk hH00 he0_P he0_D,
    P.mdvS_eq_smul_proj_coneKPS hAlign hQ0_blk hH00 he0_P he0_D,
    P.mdvZ_eq_proj_coneKPX_add_coneKPS hAlign hQ0_blk hH00 he0_P he0_D,
    fixedDecoupledCone_eq_of_empty (P.coneKPX isP d Q0 e0)
      (P.projA : SymmFrobenius n →ₗ[ℝ] SymmFrobenius n) (fun i ↦ d i < 0)
      (fun i ↦ ¬ isP i) d Q0 (fun a ↦ e0 a = 0 ∧ isP a.1) (fun a ↦ e0 a < 0)
      (fun a b hab ↦ hQ0_blk a b fun h ↦ hab (by simp [h]))
      (fun a ↦ ⟨fun hlt hp ↦ (he0_P a hp).not_gt hlt,
        fun hnp ↦ lt_of_le_of_ne (he0_D a hnp) (he0_ne a)⟩)
      (fun a h ↦ he0_ne a h.1) hKPX_mem,
    fixedDecoupledCone_eq_of_empty (P.coneKPS isP d Q0 e0)
      (P.projAPerp : SymmFrobenius n →ₗ[ℝ] SymmFrobenius n) (fun i ↦ 0 < d i)
      isP d Q0 (fun a ↦ e0 a = 0 ∧ ¬ isP a.1) (fun a ↦ 0 < e0 a) hQ0_blk
      (fun a ↦ ⟨fun hgt ↦ by_contra fun hnp ↦ (he0_D a hnp).not_gt hgt,
        fun hp ↦ lt_of_le_of_ne (he0_P a hp) (he0_ne a).symm⟩)
      (fun a h ↦ he0_ne a h.1) hKPS_mem]
  exact ⟨rfl, rfl, rfl⟩

private lemma aligned_continuousWithinAt_aux [DecidableEq n]
    {P : StandardSdp n m} {Zbar Hbar : SymmFrobenius n} (d : n → ℝ)
    (hHbar : Hbar ∈ P.coneC Zbar)
    (hdet : (principalSubmatrix (fun i ↦ d i = 0) Hbar).toMatrix.det ≠ 0)
    (f g : SymmFrobenius n → SymmFrobenius n)
    (hg_cont : ContinuousWithinAt g (P.coneC Zbar : Set (SymmFrobenius n)) Hbar)
    (hfg : ∀ H ∈ P.coneC Zbar,
      (principalSubmatrix (fun i ↦ d i = 0) H).toMatrix.det ≠ 0 → f H = g H) :
    ContinuousWithinAt f (P.coneC Zbar : Set (SymmFrobenius n)) Hbar := by
  refine hg_cont.congr_of_eventuallyEq ?_ (hfg Hbar hHbar hdet)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((isOpen_ne.preimage ((continuous_matrix
    fun i j : {i // d i =
      0} ↦ SymmFrobenius.continuous_toMatrix_apply i.1 j.1).matrix_det)).mem_nhds
    hdet)] with H hH hHdet
  exact hfg H hH hHdet

/-- **Lemma 11 (`lem:mdvZ-continuity:nonsingular-H00`)**, aligned primal part. -/
theorem StandardSdp.IsAlignedDiag.continuousWithinAt_mdvX_of_det_ne_zero [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc Hbar : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ} (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    (hHbar : Hbar ∈ P.coneC Zbar)
    (hdet : (principalSubmatrix (fun i ↦ d i = 0) Hbar).toMatrix.det ≠ 0) :
    ContinuousWithinAt (P.mdvX Zbar) (P.coneC Zbar : Set (SymmFrobenius n)) Hbar :=
  aligned_continuousWithinAt_aux d hHbar hdet (P.mdvX Zbar) _
    ((fixedDecoupledCone (P.projA : SymmFrobenius n →ₗ[ℝ] SymmFrobenius n)
      (fun i ↦ d i < 0) d (fun i ↦ ¬ isP i)).continuous_proj.continuousAt.comp_continuousWithinAt
      (P.continuousOn_calEP_coneC Zbar Hbar hHbar).neg)
    fun _ hH hHdet ↦ (mdv_eq_fixedProj_of_aligned_det_ne_zero hAlign hH hHdet).1

/-- **Lemma 11 (`lem:mdvZ-continuity:nonsingular-H00`)**, aligned dual part. -/
theorem StandardSdp.IsAlignedDiag.continuousWithinAt_mdvS_of_det_ne_zero [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc Hbar : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ} (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    (hHbar : Hbar ∈ P.coneC Zbar)
    (hdet : (principalSubmatrix (fun i ↦ d i = 0) Hbar).toMatrix.det ≠ 0) :
    ContinuousWithinAt (P.mdvS σ Zbar) (P.coneC Zbar : Set (SymmFrobenius n)) Hbar :=
  aligned_continuousWithinAt_aux d hHbar hdet (P.mdvS σ Zbar) _
    (((fixedDecoupledCone (P.projAPerp : SymmFrobenius n →ₗ[ℝ] SymmFrobenius n)
      (fun i ↦ 0 < d i) d isP).continuous_proj.continuousAt.comp_continuousWithinAt
      (P.continuousOn_calE_coneC Zbar Hbar hHbar).neg).const_smul (-σ⁻¹))
    fun _ hH hHdet ↦ (mdv_eq_fixedProj_of_aligned_det_ne_zero hAlign hH hHdet).2.1

/-- **Lemma 11 (`lem:mdvZ-continuity:nonsingular-H00`)**, aligned form: if `Hbar ∈ P.coneC Zbar`
has nonsingular `(0,0)` principal block, then `P.mdvZ Zbar` is continuous within `P.coneC Zbar` at
`Hbar`. -/
theorem StandardSdp.IsAlignedDiag.continuousWithinAt_mdvZ_of_det_ne_zero [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc Hbar : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ} (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    (hHbar : Hbar ∈ P.coneC Zbar)
    (hdet : (principalSubmatrix (fun i ↦ d i = 0) Hbar).toMatrix.det ≠ 0) :
    ContinuousWithinAt (P.mdvZ Zbar) (P.coneC Zbar : Set (SymmFrobenius n)) Hbar :=
  aligned_continuousWithinAt_aux d hHbar hdet (P.mdvZ Zbar) _
    (((fixedDecoupledCone (P.projA : SymmFrobenius n →ₗ[ℝ] SymmFrobenius n)
      (fun i ↦ d i < 0) d (fun i ↦ ¬ isP i)).continuous_proj.continuousAt.comp_continuousWithinAt
      (P.continuousOn_calEP_coneC Zbar Hbar hHbar).neg).add
      ((fixedDecoupledCone (P.projAPerp : SymmFrobenius n →ₗ[ℝ] SymmFrobenius n)
        (fun i ↦ 0 < d i) d isP).continuous_proj.continuousAt.comp_continuousWithinAt
        (P.continuousOn_calE_coneC Zbar Hbar hHbar).neg))
    fun _ hH hHdet ↦ (mdv_eq_fixedProj_of_aligned_det_ne_zero hAlign hH hHdet).2.2

theorem nondegenerate_ker_iff_det_zeroBlock_ne_zero [DecidableEq n]
    {Zbar Hbar : SymmFrobenius n} {Q : orthogonalGroup n ℝ} {d : n → ℝ}
    (hZ : Zbar = arxiv_2602_20103.conjOrth Q (diagSymm d)) :
    (∀ v : n → ℝ, Zbar.toMatrix *ᵥ v = 0 →
        (∀ w : n → ℝ, Zbar.toMatrix *ᵥ w = 0 → w ⬝ᵥ (Hbar.toMatrix *ᵥ v) = 0) → v = 0) ↔
      (principalSubmatrix (fun i ↦ d i = 0)
        (arxiv_2602_20103.conjOrth Q⁻¹ Hbar)).toMatrix.det ≠ 0 := by
  let H' := arxiv_2602_20103.conjOrth Q⁻¹ Hbar
  let A := (principalSubmatrix (fun i ↦ d i = 0) H').toMatrix
  have hker : ∀ u : n → ℝ, Zbar.toMatrix *ᵥ u = 0 ↔ ∀ i, d i ≠ 0 → (Q.1ᵀ *ᵥ u) i = 0 := fun u ↦ by
    rw [hZ, conjOrth_toMatrix, toMatrix_diagSymm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
    · have h1 := congrArg (Q.1ᵀ *ᵥ ·) h
      rw [Matrix.mulVec_mulVec, orth_transpose_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact (mul_eq_zero.mp (by simpa [Matrix.mulVec_diagonal] using congrFun h1 i)).resolve_left hi
    · have hd : Matrix.diagonal d *ᵥ (Q.1ᵀ *ᵥ u) = 0 := by
        ext i; rw [Matrix.mulVec_diagonal]; by_cases hi : d i = 0 <;> simp [hi, h i]
      rw [hd, Matrix.mulVec_zero]
  have hpair : ∀ w v : n → ℝ, Zbar.toMatrix *ᵥ w = 0 → Zbar.toMatrix *ᵥ v = 0 →
      w ⬝ᵥ (Hbar.toMatrix *ᵥ v) = (fun a : {i // d i = 0} ↦ (Q.1ᵀ *ᵥ w) a.1) ⬝ᵥ
        (A *ᵥ fun a : {i // d i = 0} ↦ (Q.1ᵀ *ᵥ v) a.1) := fun w v hw hv ↦ by
    have hwv : w ⬝ᵥ (Hbar.toMatrix *ᵥ v) = (Q.1ᵀ *ᵥ w) ⬝ᵥ (H'.toMatrix *ᵥ (Q.1ᵀ *ᵥ v)) := by
      rw [(conjOrth_conjOrth_inv Q Hbar).symm, conjOrth_toMatrix, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [hwv]
    let qw : n → ℝ := Q.1ᵀ *ᵥ w
    let qv : n → ℝ := Q.1ᵀ *ᵥ v
    change qw ⬝ᵥ (H'.toMatrix *ᵥ qv) =
      (fun a : {i // d i = 0} ↦ qw a.1) ⬝ᵥ (A *ᵥ fun a : {i // d i = 0} ↦ qv a.1)
    simp only [dotProduct, Matrix.mulVec, toMatrix_principalSubmatrix_apply, A]
    rw [sum_eq_sum_subtype_of_zero (fun i ↦ d i = 0) _ fun i hi ↦ by
      dsimp only [qw]; rw [(hker w).mp hw i hi, zero_mul]]
    exact Finset.sum_congr rfl fun a _ ↦ congrArg (qw a.1 * ·)
      (sum_eq_sum_subtype_of_zero (fun i ↦ d i = 0) _ fun j hj ↦ by
        dsimp only [qv]; rw [(hker v).mp hv j hj, mul_zero])
  let lift : ({i // d i = 0} → ℝ) → n → ℝ := fun z ↦
    Q.1 *ᵥ (fun i ↦ if hi : d i = 0 then z ⟨i, hi⟩ else 0)
  have hlift : ∀ z, Zbar.toMatrix *ᵥ lift z = 0 ∧
      (fun a : {i // d i = 0} ↦ (Q.1ᵀ *ᵥ lift z) a.1) = z := fun z ↦ by
    have hQ : Q.1ᵀ *ᵥ lift z = fun i ↦ if hi : d i = 0 then z ⟨i, hi⟩ else 0 := by
      rw [Matrix.mulVec_mulVec, orth_transpose_mul, Matrix.one_mulVec]
    exact ⟨(hker _).mpr fun i hi ↦ by simp [hQ, hi], funext fun a ↦ by simp [hQ, a.2]⟩
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun hnon ⟨x, hx_ne, hx⟩ ↦ hx_ne (funext fun a ↦ ?_), fun hinj v hv hbil ↦ ?_⟩
  · have hv0 : lift x = 0 := hnon _ (hlift x).1 fun w hw ↦ by
      rw [hpair w _ hw (hlift x).1, (hlift x).2, hx, dotProduct_zero]
    have hQ := congrFun (congrArg (Q.1ᵀ *ᵥ ·) hv0) a.1
    rw [Matrix.mulVec_mulVec, orth_transpose_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at hQ
    simpa [lift, a.2] using hQ
  · let x : {i // d i = 0} → ℝ := fun a ↦ (Q.1ᵀ *ᵥ v) a.1
    have hAx : A *ᵥ x = 0 := by
      have h0 := hbil _ (hlift (A *ᵥ x)).1
      rw [hpair _ v (hlift (A *ᵥ x)).1 hv, (hlift (A *ᵥ x)).2] at h0
      exact funext fun i ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        sq_nonneg _).mp (by simpa only [dotProduct, sq] using h0) i (Finset.mem_univ i))
    have hx0 : x = 0 := by by_contra hne; exact hinj ⟨x, hne, hAx⟩
    have hQv0 : Q.1ᵀ *ᵥ v = 0 := funext fun i ↦
      if hi : d i = 0 then congrFun hx0 ⟨i, hi⟩ else (hker v).mp hv i hi
    calc v = (Q.1 * Q.1ᵀ) *ᵥ v := by rw [orth_mul_transpose, Matrix.one_mulVec]
      _ = Q.1 *ᵥ (Q.1ᵀ *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hQv0, Matrix.mulVec_zero]

private lemma continuousWithinAt_of_conjOrth_iff [DecidableEq n] (Q : orthogonalGroup n ℝ)
    (F F' : SymmFrobenius n → SymmFrobenius n) (s s' : Set (SymmFrobenius n))
    (Hbar : SymmFrobenius n) (hs' : s' = arxiv_2602_20103.conjOrth Q⁻¹ '' s)
    (hF : ∀ H, F' (arxiv_2602_20103.conjOrth Q⁻¹ H) = arxiv_2602_20103.conjOrth Q⁻¹ (F H))
    (hc : ContinuousWithinAt F' s' (arxiv_2602_20103.conjOrth Q⁻¹ Hbar)) :
    ContinuousWithinAt F s Hbar := by
  let eQ := (conjOrthLinearIsometryEquiv Q).toContinuousLinearMap
  let eQinv := (conjOrthLinearIsometryEquiv Q⁻¹).toContinuousLinearMap
  refine (eQ.continuous.continuousAt.comp_continuousWithinAt
    (hc.comp eQinv.continuous.continuousWithinAt fun H hH ↦ by rw [hs']; exact ⟨H, hH, rfl⟩)).congr
    (fun H _ ↦ ?_) ?_
  · change F H = conjOrth Q (F' (conjOrth Q⁻¹ H)); rw [hF H, conjOrth_conjOrth_inv]
  · change F Hbar = conjOrth Q (F' (conjOrth Q⁻¹ Hbar)); rw [hF Hbar, conjOrth_conjOrth_inv]

private lemma continuousWithinAt_of_nondegenerate_ker_aux [DecidableEq n]
    {P : StandardSdp n m} (hSC : P.HasStrictComplementarity) {σ : ℝ} (hσ : 0 < σ)
    {Zbar Hbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ) (hHbar : Hbar ∈ P.coneC Zbar)
    (hker : ∀ v : n → ℝ, Zbar.toMatrix *ᵥ v = 0 →
      (∀ w : n → ℝ, Zbar.toMatrix *ᵥ w = 0 → w ⬝ᵥ (Hbar.toMatrix *ᵥ v) = 0) → v = 0)
    (f : StandardSdp n m → SymmFrobenius n → SymmFrobenius n → SymmFrobenius n)
    (hconj : ∀ Q Z H, f (P.conjOrth Q) (arxiv_2602_20103.conjOrth Q⁻¹ Z)
      (arxiv_2602_20103.conjOrth Q⁻¹ H) = arxiv_2602_20103.conjOrth Q⁻¹ (f P Z H))
    (halign : ∀ {Q : orthogonalGroup n ℝ} {Xsc' Ssc' : SymmFrobenius n}
      {isP : n → Prop} {d : n → ℝ},
      (P.conjOrth Q).IsAlignedDiag σ (arxiv_2602_20103.conjOrth Q⁻¹ Zbar) Xsc' Ssc' isP d →
      ∀ H' ∈ (P.conjOrth Q).coneC (arxiv_2602_20103.conjOrth Q⁻¹ Zbar),
        (principalSubmatrix (fun i ↦ d i = 0) H').toMatrix.det ≠ 0 →
        ContinuousWithinAt (f (P.conjOrth Q) (arxiv_2602_20103.conjOrth Q⁻¹ Zbar))
          ((P.conjOrth Q).coneC (arxiv_2602_20103.conjOrth Q⁻¹ Zbar) : Set (SymmFrobenius n))
          H') :
    ContinuousWithinAt (f P Zbar) (P.coneC Zbar : Set (SymmFrobenius n)) Hbar := by
  obtain ⟨Q, Xsc', Ssc', isP, d, hAlign⟩ := P.exists_orth_isAlignedDiag hSC hσ hZbar
  have hdet := (nondegenerate_ker_iff_det_zeroBlock_ne_zero
    (by rw [← hAlign.Zbar_eq, conjOrth_conjOrth_inv] :
      Zbar = arxiv_2602_20103.conjOrth Q (diagSymm d))).mp hker
  exact continuousWithinAt_of_conjOrth_iff Q (f P Zbar)
    (f (P.conjOrth Q) (arxiv_2602_20103.conjOrth Q⁻¹ Zbar))
    (P.coneC Zbar : Set (SymmFrobenius n))
    ((P.conjOrth Q).coneC (arxiv_2602_20103.conjOrth Q⁻¹ Zbar) : Set (SymmFrobenius n))
    Hbar (P.coneC_conjOrth Q Zbar) (hconj Q Zbar)
    (halign hAlign _ ((P.mem_coneC_conjOrth_iff Q Zbar _).mpr (by rwa [conjOrth_conjOrth_inv]))
      hdet)

/-- **Lemma 11 (`lem:mdvZ-continuity:nonsingular-H00`)**, coordinate-free kernel form: under
strict complementarity, `P.mdvZ Zbar` is continuous within `P.coneC Zbar` at every `Hbar ∈
P.coneC Zbar` whose restriction to $\ker \bar{Z}$ is nondegenerate. -/
theorem StandardSdp.continuousWithinAt_mdvZ_of_nondegenerate_ker
    (P : StandardSdp n m) (hSC : P.HasStrictComplementarity) {σ : ℝ} (hσ : 0 < σ)
    {Zbar Hbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ) (hHbar : Hbar ∈ P.coneC Zbar)
    (hker : ∀ v : n → ℝ, Zbar.toMatrix *ᵥ v = 0 →
      (∀ w : n → ℝ, Zbar.toMatrix *ᵥ w = 0 → w ⬝ᵥ (Hbar.toMatrix *ᵥ v) = 0) → v = 0) :
    ContinuousWithinAt (P.mdvZ Zbar) (P.coneC Zbar : Set (SymmFrobenius n)) Hbar := by
  classical
  exact continuousWithinAt_of_nondegenerate_ker_aux hSC hσ hZbar hHbar hker StandardSdp.mdvZ
    (P.mdvZ_conjOrth) fun hAlign _ hH' hdet ↦
      hAlign.continuousWithinAt_mdvZ_of_det_ne_zero hH' hdet

/-- **Lemma 11 (`lem:mdvZ-continuity:nonsingular-H00`)**, coordinate-free kernel form for `mdvX`. -/
theorem StandardSdp.continuousWithinAt_mdvX_of_nondegenerate_ker
    (P : StandardSdp n m) (hSC : P.HasStrictComplementarity) {σ : ℝ} (hσ : 0 < σ)
    {Zbar Hbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ) (hHbar : Hbar ∈ P.coneC Zbar)
    (hker : ∀ v : n → ℝ, Zbar.toMatrix *ᵥ v = 0 →
      (∀ w : n → ℝ, Zbar.toMatrix *ᵥ w = 0 → w ⬝ᵥ (Hbar.toMatrix *ᵥ v) = 0) → v = 0) :
    ContinuousWithinAt (P.mdvX Zbar) (P.coneC Zbar : Set (SymmFrobenius n)) Hbar := by
  classical
  exact continuousWithinAt_of_nondegenerate_ker_aux hSC hσ hZbar hHbar hker StandardSdp.mdvX
    (P.mdvX_conjOrth) fun hAlign _ hH' hdet ↦
      hAlign.continuousWithinAt_mdvX_of_det_ne_zero hH' hdet

/-- **Lemma 11 (`lem:mdvZ-continuity:nonsingular-H00`)**, coordinate-free kernel form for `mdvS`. -/
theorem StandardSdp.continuousWithinAt_mdvS_of_nondegenerate_ker
    (P : StandardSdp n m) (hSC : P.HasStrictComplementarity) {σ : ℝ} (hσ : 0 < σ)
    {Zbar Hbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ) (hHbar : Hbar ∈ P.coneC Zbar)
    (hker : ∀ v : n → ℝ, Zbar.toMatrix *ᵥ v = 0 →
      (∀ w : n → ℝ, Zbar.toMatrix *ᵥ w = 0 → w ⬝ᵥ (Hbar.toMatrix *ᵥ v) = 0) → v = 0) :
    ContinuousWithinAt (P.mdvS σ Zbar) (P.coneC Zbar : Set (SymmFrobenius n)) Hbar := by
  classical
  exact continuousWithinAt_of_nondegenerate_ker_aux hSC hσ hZbar hHbar hker (fun P ↦ P.mdvS σ)
    (fun Q ↦ P.mdvS_conjOrth Q σ) fun hAlign _ hH' hdet ↦
      hAlign.continuousWithinAt_mdvS_of_det_ne_zero hH' hdet

/-- **Lemma 11 (`lem:mdvZ-continuity:nonsingular-H00`)**, spectral diagonalization form. -/
theorem StandardSdp.continuousWithinAt_mdvZ_of_diag_det_ne_zero [DecidableEq n]
    (P : StandardSdp n m) (hSC : P.HasStrictComplementarity) {σ : ℝ} (hσ : 0 < σ)
    {Zbar Hbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ) (hHbar : Hbar ∈ P.coneC Zbar)
    {Q : orthogonalGroup n ℝ} {d : n → ℝ}
    (hZ : Zbar = arxiv_2602_20103.conjOrth Q (diagSymm d))
    (hdet : (principalSubmatrix (fun i ↦ d i = 0)
      (arxiv_2602_20103.conjOrth Q⁻¹ Hbar)).toMatrix.det ≠ 0) :
    ContinuousWithinAt (P.mdvZ Zbar) (P.coneC Zbar : Set (SymmFrobenius n)) Hbar :=
  P.continuousWithinAt_mdvZ_of_nondegenerate_ker hSC hσ hZbar hHbar
    ((nondegenerate_ker_iff_det_zeroBlock_ne_zero hZ).mpr hdet)

private lemma continuousWithinAt_of_det_ne_zero_aux [DecidableEq n]
    (P : StandardSdp n m) {σ : ℝ} (hσ : 0 < σ)
    {Zbar Hbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ) (hHbar : Hbar ∈ P.coneC Zbar)
    (hdet : Zbar.toMatrix.det ≠ 0) (g : SymmFrobenius n → SymmFrobenius n)
    (hg : ∀ H ∈ P.coneT σ Zbar, g H = 0) :
    ContinuousWithinAt g (P.coneC Zbar : Set (SymmFrobenius n)) Hbar :=
  continuousWithinAt_const.congr
    (fun _ hH ↦ hg _ ((P.coneC_eq_coneT_of_det_ne_zero hσ hZbar hdet) ▸ hH))
    (hg _ ((P.coneC_eq_coneT_of_det_ne_zero hσ hZbar hdet) ▸ hHbar))

/-- Nonsingular-$\bar{Z}$ continuity: if `Zbar.toMatrix.det ≠ 0`, then $\mathcal{C} = \mathcal{T}$
and `P.mdvZ Zbar` vanishes identically on `P.coneC Zbar`. -/
theorem StandardSdp.continuousWithinAt_mdvZ_of_det_ne_zero [DecidableEq n]
    (P : StandardSdp n m) (hSC : P.HasStrictComplementarity) {σ : ℝ} (hσ : 0 < σ)
    {Zbar Hbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ) (hHbar : Hbar ∈ P.coneC Zbar)
    (hdet : Zbar.toMatrix.det ≠ 0) :
    ContinuousWithinAt (P.mdvZ Zbar) (P.coneC Zbar : Set (SymmFrobenius n)) Hbar :=
  continuousWithinAt_of_det_ne_zero_aux P hσ hZbar hHbar hdet (P.mdvZ Zbar)
    fun _ hH ↦ P.mdvZ_eq_zero_of_mem_coneT hSC hσ hZbar hH

/-- Nonsingular-$\bar{Z}$ continuity for `P.mdvX`. -/
theorem StandardSdp.continuousWithinAt_mdvX_of_det_ne_zero [DecidableEq n]
    (P : StandardSdp n m) (hSC : P.HasStrictComplementarity) {σ : ℝ} (hσ : 0 < σ)
    {Zbar Hbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ) (hHbar : Hbar ∈ P.coneC Zbar)
    (hdet : Zbar.toMatrix.det ≠ 0) :
    ContinuousWithinAt (P.mdvX Zbar) (P.coneC Zbar : Set (SymmFrobenius n)) Hbar :=
  continuousWithinAt_of_det_ne_zero_aux P hσ hZbar hHbar hdet (P.mdvX Zbar)
    fun _ hH ↦ by rw [P.mdvX_def, P.mdvZ_eq_zero_of_mem_coneT hSC hσ hZbar hH, thetaPos_zero]

/-- Nonsingular-$\bar{Z}$ continuity for `P.mdvS`. -/
theorem StandardSdp.continuousWithinAt_mdvS_of_det_ne_zero [DecidableEq n]
    (P : StandardSdp n m) (hSC : P.HasStrictComplementarity) {σ : ℝ} (hσ : 0 < σ)
    {Zbar Hbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ) (hHbar : Hbar ∈ P.coneC Zbar)
    (hdet : Zbar.toMatrix.det ≠ 0) :
    ContinuousWithinAt (P.mdvS σ Zbar) (P.coneC Zbar : Set (SymmFrobenius n)) Hbar :=
  continuousWithinAt_of_det_ne_zero_aux P hσ hZbar hHbar hdet (P.mdvS σ Zbar)
    fun _ hH ↦ by
      rw [P.mdvS_def, P.mdvZ_eq_zero_of_mem_coneT hSC hσ hZbar hH, thetaNeg_zero, smul_zero]

end Lemma11

/-! ### 3. Measure-zero discontinuity and full-measure non-tangent region (Propositions 10–11) -/

section MeasureResults
variable {n m : Type*} [Fintype n] [Fintype m]

private lemma zero_subblock_of_posDef_mulVec (d : n → ℝ) (q : n → Prop)
    (H00 : Matrix {i // d i = 0} {i // d i = 0} ℝ) (M : SymmFrobenius n) {s : ℝ} (hs : s ≠ 0)
    (hPos : (principalSubmatrix (fun i ↦ d i = 0 ∧ q i) M).toMatrix.PosDef)
    (hEq_pos : ∀ a b : {i // d i = 0}, q a.1 → q b.1 → H00 a b = s * M.toMatrix a.1 b.1)
    (hEq_zero : ∀ a b : {i // d i = 0}, q a.1 → ¬ q b.1 → H00 a b = 0)
    {v : {i // d i = 0} → ℝ} (hv0 : H00 *ᵥ v = 0)
    (a : {i // d i = 0}) (ha : q a.1) : v a = 0 := by
  classical
  let vq : {i // d i = 0 ∧ q i} → ℝ := fun c ↦ v ⟨c.1, c.2.1⟩
  have hsum : s * (vq ⬝ᵥ
      ((principalSubmatrix (fun i ↦ d i = 0 ∧ q i) M).toMatrix *ᵥ vq)) =
      ∑ c : {i // d i = 0 ∧ q i}, vq c * (H00 *ᵥ v) ⟨c.1, c.2.1⟩ := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [mul_left_comm]; congr 1
    simp only [Matrix.mulVec, dotProduct, toMatrix_principalSubmatrix_apply, Finset.mul_sum]
    let eSub : {i // d i = 0 ∧ q i} ≃ {x : {i // d i = 0} // q x.1} :=
      ⟨fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun x ↦ ⟨x.1.1, x.1.2, x.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have h1 : (∑ b : {i // d i = 0 ∧ q i}, s * (M.toMatrix c.1 b.1 * vq b)) =
        ∑ x : {x : {i // d i = 0} // q x.1}, H00 ⟨c.1, c.2.1⟩ x.1 * v x.1 := by
      rw [← eSub.sum_comp (fun x : {x : {i // d i = 0} // q x.1} ↦ H00 ⟨c.1, c.2.1⟩ x.1 * v x.1)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      change s * (M.toMatrix c.1 b.1 * v ⟨b.1, b.2.1⟩) =
        H00 ⟨c.1, c.2.1⟩ ⟨b.1, b.2.1⟩ * v ⟨b.1, b.2.1⟩
      rw [hEq_pos ⟨c.1, c.2.1⟩ ⟨b.1, b.2.1⟩ c.2.2 b.2.2, mul_assoc]
    rw [h1]
    exact (sum_eq_sum_subtype_of_zero (fun b : {i // d i = 0} ↦ q b.1)
      (fun b ↦ H00 ⟨c.1, c.2.1⟩ b * v b)
      fun b hb ↦ by rw [hEq_zero ⟨c.1, c.2.1⟩ b c.2.2 hb, zero_mul]).symm
  rw [show (∑ c : {i // d i = 0 ∧ q i}, vq c * (H00 *ᵥ v) ⟨c.1, c.2.1⟩) = 0 by simp [hv0]] at hsum
  have hvq0 : vq = 0 := by
    by_contra hne
    have hpos := hPos.dotProduct_mulVec_pos hne
    simp only [star_trivial] at hpos
    exact absurd ((mul_eq_zero.mp hsum).resolve_left hs) hpos.ne'
  exact congrFun hvq0 ⟨a.1, a.2, ha⟩

private lemma Htilde_mem_coneC_and_det_ne_zero [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ} (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) :
    let Htilde := (Xsc - Zbar.posPart) - (Ssc - σ⁻¹ • (-Zbar.negPart))
    Htilde ∈ P.coneC Zbar ∧ (principalSubmatrix (fun i ↦ d i = 0) Htilde).toMatrix.det ≠ 0 := by
  intro Htilde
  let Xbar := Zbar.posPart; let Sbar := σ⁻¹ • (-Zbar.negPart)
  have hXbar0 : ∀ i j, d i = 0 → Xbar.toMatrix i j = 0 := fun i j hi ↦ by
    rw [show Xbar = diagSymm (fun k ↦ max (d k) 0) by
      dsimp only [Xbar]; rw [hAlign.Zbar_eq, posPart_diagSymm],
      toMatrix_diagSymm, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  have hSbar0 : ∀ i j, d i = 0 → Sbar.toMatrix i j = 0 := fun i j hi ↦ by
    rw [show Sbar = diagSymm (fun k ↦ σ⁻¹ * (-min (d k) 0)) by
      dsimp only [Sbar]; rw [hAlign.Zbar_eq, diagSymm_negPart_scaled],
      toMatrix_diagSymm, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  have hU : Xsc - Xbar ∈ P.coneCX isP d := by
    obtain ⟨y₁, S₁, hK₁⟩ := (P.mem_primalOptSet_iff _).mp hAlign.Xsc_mem
    obtain ⟨y₂, S₂, hK₂⟩ := (P.mem_primalOptSet_iff _).mp hAlign.Xbar_mem_primalOptSet
    refine (P.mem_coneCX_iff isP d _).mpr ⟨(P.projA_eq_zero_iff _).mpr ?_,
      fun i j hij ↦ ?_, fun i j _ _ hij ↦ ?_, ?_⟩
    · rw [map_sub, ((P.isKktPoint_iff _ _ _).mp hK₁).1,
        ((P.isKktPoint_iff _ _ _).mp hK₂).1, sub_self]
    · have hij' := hij.imp hAlign.not_isP_of_neg hAlign.not_isP_of_neg
      dsimp only [Xbar]
      rw [map_sub, Matrix.sub_apply, hAlign.primal_zero_of_not_isP hAlign.Xsc_mem hij',
        hAlign.primal_zero_of_not_isP hAlign.Xbar_mem_primalOptSet hij', sub_zero]
    · dsimp only [Xbar]
      rw [map_sub, Matrix.sub_apply, hAlign.primal_zero_of_not_isP hAlign.Xsc_mem hij,
        hAlign.primal_zero_of_not_isP hAlign.Xbar_mem_primalOptSet hij, sub_zero]
    · rw [show principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) (Xsc - Xbar) =
          principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) Xsc from
        SymmFrobenius.ext fun a b ↦ by simp [hXbar0 a.1 b.1 a.2.1]]
      exact (posDef_principalSubmatrix_of_imp (fun _ h ↦ h.2) hAlign.Xsc_posDef).posSemidef
  have hV : Sbar - Ssc ∈ P.coneCS isP d := by
    refine (P.mem_coneCS_iff isP d _).mpr ⟨?_, fun i j hij ↦ ?_, fun i j _ _ hij ↦ ?_, ?_⟩
    · have hSbar_mem : Sbar ∈ P.dualOptSet := hAlign.Sbar_mem_dualOptSet
      rw [P.dualOptSet_eq_of_mem_primalOptSet hAlign.Xsc_mem] at hSbar_mem
      have hSsc_mem : Ssc ∈ P.dualOptSet := hAlign.Ssc_mem
      rw [P.dualOptSet_eq_of_mem_primalOptSet hAlign.Xsc_mem] at hSsc_mem
      rw [show Sbar - Ssc = (Sbar - P.C) - (Ssc - P.C) by abel, map_sub,
        hSbar_mem.1, hSsc_mem.1, sub_self]
    · have hij' := hij.imp hAlign.isP_of_pos hAlign.isP_of_pos
      dsimp only [Sbar]
      rw [map_sub, Matrix.sub_apply, hAlign.dual_zero_of_isP hAlign.Sbar_mem_dualOptSet hij',
        hAlign.Ssc_zero i j hij', sub_zero]
    · dsimp only [Sbar]
      rw [map_sub, Matrix.sub_apply, hAlign.dual_zero_of_isP hAlign.Sbar_mem_dualOptSet hij,
        hAlign.Ssc_zero i j hij, sub_zero]
    · rw [show -(principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) (Sbar - Ssc)).toMatrix =
          (principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) Ssc).toMatrix from
        Matrix.ext fun a b ↦ by simp [hSbar0 a.1 b.1 a.2.1]]
      exact (posDef_principalSubmatrix_of_imp (fun _ h ↦ h.2) hAlign.Ssc_posDef).posSemidef
  refine ⟨by rw [show Htilde = (Xsc - Xbar) + (Sbar - Ssc) by dsimp [Htilde, Xbar, Sbar]; abel,
    ← SetLike.mem_coe, P.coneC_eq_coneCX_add_coneCS hAlign]; exact ⟨_, hU, _, hV, rfl⟩, ?_⟩
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v, hv_ne, hv0⟩
  have hH00 : ∀ a b : {i // d i = 0},
      (principalSubmatrix (fun i ↦ d i = 0) Htilde).toMatrix a b =
        Xsc.toMatrix a.1 b.1 - Ssc.toMatrix a.1 b.1 := fun a b ↦ by
    rw [toMatrix_principalSubmatrix_apply]
    change ((Xsc - Xbar) - (Ssc - Sbar)).toMatrix a.1 b.1 = _
    simp only [map_sub, Matrix.sub_apply, hXbar0 a.1 b.1 a.2, hSbar0 a.1 b.1 a.2, sub_zero]
  refine hv_ne (funext fun a ↦ ?_)
  by_cases ha : isP a.1
  · exact zero_subblock_of_posDef_mulVec d isP _ Xsc one_ne_zero
      (posDef_principalSubmatrix_of_imp (fun _ h ↦ h.2) hAlign.Xsc_posDef)
      (fun u w hu _ ↦ by
        rw [hH00, hAlign.Ssc_zero u.1 w.1 (Or.inl hu), sub_zero, one_mul])
      (fun u w hu hw ↦ by
        rw [hH00, hAlign.Xsc_zero u.1 w.1 (Or.inr hw), hAlign.Ssc_zero u.1 w.1 (Or.inl hu),
          sub_zero])
      hv0 a ha
  · exact zero_subblock_of_posDef_mulVec d (fun i ↦ ¬ isP i) _ Ssc (neg_ne_zero.mpr one_ne_zero)
      (posDef_principalSubmatrix_of_imp (fun _ h ↦ h.2) hAlign.Ssc_posDef)
      (fun u w hu _ ↦ by
        rw [hH00, hAlign.Xsc_zero u.1 w.1 (Or.inl hu), zero_sub, neg_one_mul])
      (fun u w hu hw ↦ by
        rw [hH00, hAlign.Xsc_zero u.1 w.1 (Or.inl hu),
          hAlign.Ssc_zero u.1 w.1 (Or.inr (not_not.mp hw)), sub_zero])
      hv0 a ha

private lemma subspaceLebesgue_discontinuity_eq_zero_aux [DecidableEq n]
    [MeasurableSpace (SymmFrobenius n)] [BorelSpace (SymmFrobenius n)]
    {P : StandardSdp n m} (hSC : P.HasStrictComplementarity) {σ : ℝ} (hσ : 0 < σ)
    {Zbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ)
    {dL : ℕ} (F : EuclideanSpace ℝ (Fin dL) ≃ₗ[ℝ]
      Submodule.span ℝ (P.coneC Zbar : Set (SymmFrobenius n)))
    (f : StandardSdp n m → SymmFrobenius n → SymmFrobenius n → SymmFrobenius n)
    (hconj : ∀ Q Z H, f (P.conjOrth Q) (arxiv_2602_20103.conjOrth Q⁻¹ Z)
      (arxiv_2602_20103.conjOrth Q⁻¹ H) = arxiv_2602_20103.conjOrth Q⁻¹ (f P Z H))
    (hcont' : ∀ {Q : orthogonalGroup n ℝ} {Xsc' Ssc' : SymmFrobenius n}
      {isP : n → Prop} {d : n → ℝ},
      (P.conjOrth Q).IsAlignedDiag σ (arxiv_2602_20103.conjOrth Q⁻¹ Zbar) Xsc' Ssc' isP d →
      ∀ H' ∈ (P.conjOrth Q).coneC (arxiv_2602_20103.conjOrth Q⁻¹ Zbar),
        (principalSubmatrix (fun i ↦ d i = 0) H').toMatrix.det ≠ 0 →
        ContinuousWithinAt (f (P.conjOrth Q) (arxiv_2602_20103.conjOrth Q⁻¹ Zbar))
          ((P.conjOrth Q).coneC (arxiv_2602_20103.conjOrth Q⁻¹ Zbar) : Set (SymmFrobenius n))
          H') :
    subspaceLebesgue (Submodule.span ℝ (P.coneC Zbar : Set (SymmFrobenius n))) F
      {Hbar : SymmFrobenius n | Hbar ∈ P.coneC Zbar ∧
        ¬ ContinuousWithinAt (f P Zbar) (P.coneC Zbar : Set (SymmFrobenius n)) Hbar} = 0 := by
  obtain ⟨Q, Xsc', Ssc', isP, d, hAlign⟩ := P.exists_orth_isAlignedDiag hSC hσ hZbar
  let L := Submodule.span ℝ (P.coneC Zbar : Set (SymmFrobenius n))
  let L' := Submodule.span ℝ ((P.conjOrth Q).coneC
    (arxiv_2602_20103.conjOrth Q⁻¹ Zbar) : Set (SymmFrobenius n))
  let e : SymmFrobenius n ≃ₗ[ℝ] SymmFrobenius n := (conjOrthLinearIsometryEquiv Q⁻¹).toLinearEquiv
  have hL' : L' = L.map e.toLinearMap := by
    dsimp [L', L]; rw [P.coneC_conjOrth Q Zbar]
    exact (Submodule.map_span e.toLinearMap (P.coneC Zbar : Set (SymmFrobenius n))).symm
  let F' : EuclideanSpace ℝ (Fin dL) ≃ₗ[ℝ] L' := F.trans
    { toFun := fun x ↦ ⟨e x.1, hL' ▸ Submodule.mem_map_of_mem x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        have hy : y.1 ∈ L.map e.toLinearMap := hL' ▸ y.2
        obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy
        simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (e.map_smul c x.1) }
  obtain ⟨hHtilde_C, hHtilde_det⟩ := Htilde_mem_coneC_and_det_ne_zero hAlign
  rw [show ∀ A : Set (SymmFrobenius n), subspaceLebesgue L F A =
    subspaceLebesgue L' F' (e '' A) from
    fun A ↦ by
      rw [subspaceLebesgue_apply, subspaceLebesgue_apply]; congr 1; ext x
      simp only [Set.mem_preimage, Set.mem_image, F', LinearEquiv.trans_apply]
      exact ⟨fun hx ↦ ⟨_, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ (e.injective hyx) ▸ hy⟩]
  refine measure_mono_null (fun x hx ↦ ?_)
    (subspaceLebesgue_principalSubmatrix_det_zero (fun i ↦ d i = 0) L' F'
      ⟨_, Submodule.subset_span hHtilde_C, hHtilde_det⟩)
  rcases hx with ⟨Hbar, ⟨_, hdisc⟩, rfl⟩
  change (principalSubmatrix (fun i ↦ d i = 0) (arxiv_2602_20103.conjOrth Q⁻¹ Hbar)).toMatrix.det
    = 0
  by_contra hne
  exact hdisc (continuousWithinAt_of_conjOrth_iff Q (f P Zbar)
    (f (P.conjOrth Q) (arxiv_2602_20103.conjOrth Q⁻¹ Zbar))
    (P.coneC Zbar : Set (SymmFrobenius n))
    ((P.conjOrth Q).coneC (arxiv_2602_20103.conjOrth Q⁻¹ Zbar) : Set (SymmFrobenius n))
    Hbar (P.coneC_conjOrth Q Zbar) (hconj Q Zbar)
    (hcont' hAlign _ ((P.mem_coneC_conjOrth_iff Q Zbar _).mpr (by rwa [conjOrth_conjOrth_inv]))
      hne))

/-- **Proposition 10 (`prop:mdvZ-continuity:measure-zero`)**: Under strict complementarity, for any
$\bar{Z} \in \mathcal{Z}_\star$, the set of discontinuity points of $\phi(\bar{Z}; \cdot)$ in
$\mathcal{C}(\bar{Z})$ has $\rho_{\mathcal{L}}$-measure zero on
$\mathcal{L} = \mathrm{span}(\mathcal{C}(\bar{Z}))$. -/
theorem StandardSdp.subspaceLebesgue_discontinuity_mdvZ_eq_zero
    [MeasurableSpace (SymmFrobenius n)] [BorelSpace (SymmFrobenius n)]
    (P : StandardSdp n m) (hSC : P.HasStrictComplementarity) {σ : ℝ} (hσ : 0 < σ)
    {Zbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ)
    {d : ℕ} (F : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ]
      Submodule.span ℝ (P.coneC Zbar : Set (SymmFrobenius n))) :
    subspaceLebesgue (Submodule.span ℝ (P.coneC Zbar : Set (SymmFrobenius n))) F
      {Hbar : SymmFrobenius n | Hbar ∈ P.coneC Zbar ∧
        ¬ ContinuousWithinAt (P.mdvZ Zbar) (P.coneC Zbar : Set (SymmFrobenius n)) Hbar} = 0 := by
  classical
  exact subspaceLebesgue_discontinuity_eq_zero_aux hSC hσ hZbar F StandardSdp.mdvZ
    (P.mdvZ_conjOrth) fun hAlign _ hH' hdet ↦
      hAlign.continuousWithinAt_mdvZ_of_det_ne_zero hH' hdet

/-- **Proposition 10 (`prop:mdvZ-continuity:measure-zero`)** for `P.mdvX`. -/
theorem StandardSdp.subspaceLebesgue_discontinuity_mdvX_eq_zero
    [MeasurableSpace (SymmFrobenius n)] [BorelSpace (SymmFrobenius n)]
    (P : StandardSdp n m) (hSC : P.HasStrictComplementarity) {σ : ℝ} (hσ : 0 < σ)
    {Zbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ)
    {d : ℕ} (F : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ]
      Submodule.span ℝ (P.coneC Zbar : Set (SymmFrobenius n))) :
    subspaceLebesgue (Submodule.span ℝ (P.coneC Zbar : Set (SymmFrobenius n))) F
      {Hbar : SymmFrobenius n | Hbar ∈ P.coneC Zbar ∧
        ¬ ContinuousWithinAt (P.mdvX Zbar) (P.coneC Zbar : Set (SymmFrobenius n)) Hbar} = 0 := by
  classical
  exact subspaceLebesgue_discontinuity_eq_zero_aux hSC hσ hZbar F StandardSdp.mdvX
    (P.mdvX_conjOrth) fun hAlign _ hH' hdet ↦
      hAlign.continuousWithinAt_mdvX_of_det_ne_zero hH' hdet

/-- **Proposition 10 (`prop:mdvZ-continuity:measure-zero`)** for `P.mdvS`. -/
theorem StandardSdp.subspaceLebesgue_discontinuity_mdvS_eq_zero
    [MeasurableSpace (SymmFrobenius n)] [BorelSpace (SymmFrobenius n)]
    (P : StandardSdp n m) (hSC : P.HasStrictComplementarity) {σ : ℝ} (hσ : 0 < σ)
    {Zbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ)
    {d : ℕ} (F : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ]
      Submodule.span ℝ (P.coneC Zbar : Set (SymmFrobenius n))) :
    subspaceLebesgue (Submodule.span ℝ (P.coneC Zbar : Set (SymmFrobenius n))) F
      {Hbar : SymmFrobenius n | Hbar ∈ P.coneC Zbar ∧
        ¬ ContinuousWithinAt (P.mdvS σ Zbar) (P.coneC Zbar : Set (SymmFrobenius n)) Hbar} = 0 := by
  classical
  exact subspaceLebesgue_discontinuity_eq_zero_aux hSC hσ hZbar F (fun P ↦ P.mdvS σ)
    (fun Q ↦ P.mdvS_conjOrth Q σ) fun hAlign _ hH' hdet ↦
      hAlign.continuousWithinAt_mdvS_of_det_ne_zero hH' hdet

/-- **Proposition 11 (`prop:mdvZ-continuity:coneC-divide-coneT`)**: Under strict complementarity,
for any $\bar{Z} \in \mathcal{Z}_\star$ and $\mathcal{L} = \mathrm{span}(\mathcal{C}(\bar{Z}))$,
either $\mathcal{T} = \mathcal{C}$, or $\mathcal{T} \subsetneq \mathcal{C}$ and
$\rho_{\mathcal{L}}(\mathcal{C} \setminus \mathcal{T}) = \infty$. -/
theorem StandardSdp.coneT_eq_coneC_or_subspaceLebesgue_diff_eq_top
    [MeasurableSpace (SymmFrobenius n)] [BorelSpace (SymmFrobenius n)]
    (P : StandardSdp n m) (hSC : P.HasStrictComplementarity) {σ : ℝ} (hσ : 0 < σ)
    {Zbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ)
    {dL : ℕ} (F : EuclideanSpace ℝ (Fin dL) ≃ₗ[ℝ]
      Submodule.span ℝ (P.coneC Zbar : Set (SymmFrobenius n))) :
    P.coneT σ Zbar = (P.coneC Zbar : Set (SymmFrobenius n)) ∨
      (P.coneT σ Zbar ⊂ (P.coneC Zbar : Set (SymmFrobenius n)) ∧
        subspaceLebesgue (Submodule.span ℝ (P.coneC Zbar : Set (SymmFrobenius n))) F
          ((P.coneC Zbar : Set (SymmFrobenius n)) \ P.coneT σ Zbar) = ⊤) := by
  classical
  by_cases hEq : P.coneT σ Zbar = (P.coneC Zbar : Set (SymmFrobenius n))
  · exact Or.inl hEq
  · have hssub : P.coneT σ Zbar ⊂ (P.coneC Zbar : Set (SymmFrobenius n)) :=
      ssubset_iff_subset_ne.mpr ⟨P.coneT_subset_coneC hσ hZbar, hEq⟩
    obtain ⟨Hbar, hHbarC, hHbarT⟩ := Set.exists_of_ssubset hssub
    obtain ⟨Q, Xsc', Ssc', isP, d, hAlign⟩ := P.exists_orth_isAlignedDiag hSC hσ hZbar
    let M : Submodule ℝ (SymmFrobenius n) := Submodule.comap
      (conjOrthLinearIsometryEquiv Q⁻¹).toLinearMap
      { carrier := {H | (∀ i j, 0 < d i → d j = 0 → ¬ isP j → H.toMatrix i j = 0) ∧
          (∀ i j, d i = 0 → isP i → d j < 0 → H.toMatrix i j = 0)}
        zero_mem' := ⟨fun _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp⟩
        add_mem' hA hB := ⟨fun i j hi hj hnj ↦ by simp [hA.1 i j hi hj hnj, hB.1 i j hi hj hnj],
          fun i j hi hpi hj ↦ by simp [hA.2 i j hi hpi hj, hB.2 i j hi hpi hj]⟩
        smul_mem' c H hH := ⟨fun i j hi hj hnj ↦ by simp [hH.1 i j hi hj hnj],
          fun i j hi hpi hj ↦ by simp [hH.2 i j hi hpi hj]⟩ }
    have hTM : P.coneT σ Zbar ⊆ (M : Set (SymmFrobenius n)) := fun H hH ↦
      ((Set.ext_iff.mp ((P.conjOrth Q).coneT_eq_coneC_inter_zero_blocks hAlign)
          (arxiv_2602_20103.conjOrth Q⁻¹ H)).mp
        ((P.mem_coneT_conjOrth_iff Q σ Zbar (arxiv_2602_20103.conjOrth Q⁻¹ H)).mpr
          (by rwa [conjOrth_conjOrth_inv]))).2
    have hHbar_notM : Hbar ∉ M := fun hHM ↦ hHbarT <| by
      have h := (P.mem_coneT_conjOrth_iff Q σ Zbar (arxiv_2602_20103.conjOrth Q⁻¹ Hbar)).mp
        ((Set.ext_iff.mp ((P.conjOrth Q).coneT_eq_coneC_inter_zero_blocks hAlign)
            (arxiv_2602_20103.conjOrth Q⁻¹ Hbar)).mpr
          ⟨(P.mem_coneC_conjOrth_iff Q Zbar (arxiv_2602_20103.conjOrth Q⁻¹ Hbar)).mpr
            (by rwa [conjOrth_conjOrth_inv]), hHM⟩)
      rwa [conjOrth_conjOrth_inv] at h
    have hdL_ne : dL ≠ 0 := by
      rintro rfl
      have h0 : (⟨Hbar, Submodule.subset_span hHbarC⟩ :
          Submodule.span ℝ (P.coneC Zbar : Set (SymmFrobenius n))) = F 0 := by
        have := F.apply_symm_apply ⟨Hbar, Submodule.subset_span hHbarC⟩
        rwa [Subsingleton.elim (F.symm ⟨Hbar, Submodule.subset_span hHbarC⟩) 0, eq_comm] at this
      exact hHbar_notM (by
        have hv : Hbar = 0 := by simpa using congrArg Subtype.val h0
        rw [hv]; exact M.zero_mem)
    exact Or.inr ⟨hssub, subspaceLebesgue_diff_eq_top_of_eq_top_of_eq_zero F
      (subspaceLebesgue_cone_eq_top hdL_ne F (P.coneC Zbar).convex
        (fun t ht x hx ↦ (P.coneC Zbar).smul_mem hx ht) Submodule.subset_span
        (affineSpan_eq_toAffineSubspace_span_of_zero_mem (P.coneC Zbar).zero_mem))
      (measure_mono_null Submodule.subset_span
        (subspaceLebesgue_apply_eq_zero_of_proper_submodule F <| lt_of_le_of_ne
          (Submodule.span_le.mpr ((P.coneT_subset_coneC hσ hZbar).trans Submodule.subset_span))
          fun heq ↦ hHbar_notM ((Submodule.span_le.mpr hTM)
            (heq ▸ Submodule.subset_span hHbarC))))⟩

end MeasureResults

end Papers.arxiv_2602_20103

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, "The Multiple Timescales
   of Gradient Descent on the Edge of Stability: A Perturbative Derivation of the Central Flow",
   arXiv:2609.01034 (v1), https://arxiv.org/abs/2609.01034. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SymmetricFrobenius
public import Mathlib.Algebra.Algebra.StrictPositivity
public import Papers.arxiv_2609_01034.Defs
public import Papers.arxiv_2609_01034.SecularLemmas

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Module
import Papers.arxiv_2609_01034.MultiscaleTaylor
import TauCeti.Analysis.Calculus.Gradient

/-!
# Arbitrary-Codimension Self-Stabilization, Persistence, and Loss Expansion (`arXiv:2609.01034v1`)

This module formalizes Section 6 and Appendices C--D of Raphaël Berthier, *"The Multiple
Timescales of Gradient Descent on the Edge of Stability: A Perturbative Derivation of the Central
Flow"* (`arXiv:2609.01034v1`), under standard Lean axioms (with Figure 2 persistence and the
globally valid sharp-valley witness in `Papers.arxiv_2609_01034.ArbitraryCodimExamples`).

## Main results

* `Papers.arxiv_2609_01034.result_general`: Result 6.1, establishing
  the $C \oplus^\perp C^\perp$ spectral split of $x_1$, the arbitrary-codimension
  self-stabilization system Eq. (6.1) for $(a_1, U_1)$, unconditional
  existence of a multiplier curve $\Sigma(t_3) \in \mathrm{Sym}_+ X$, and ergodic identification
  $\Sigma = \iota_C \langle a_1 a_1^\top \rangle_{t_2} P_C$.
* `Papers.arxiv_2609_01034.comp_adjoint_eq_smul_id_of_finrank_eq_one`,
  `Papers.arxiv_2609_01034.range_comp_adjoint_eq_range`,
  `Papers.arxiv_2609_01034.exists_criticalCompression_comp_adjoint_eq_neg_two_smul`:
  codimension-one reduction ($\Psi \Psi^* = c\,\mathrm{Id}$) and general Hilbert-space image
  identity $\mathrm{im}(\Psi \Psi^*) = \mathrm{im}(\Psi)$ proving solvability of
  $\Psi \Psi^*[\widetilde{\Sigma}] = -2\,\Psi[\nabla_y h(0, y_0)]$.
* `Papers.arxiv_2609_01034.coro_general`: Corollary 6.2, establishing
  $f_\varepsilon = \min g + \varepsilon f_2 + o(\varepsilon)$, fast-time convergence
  $f_2 \to h(0, y_0) + \|a_1\|^2 / \eta$, and both limit orders for the $t_2$-ergodic average
  $\langle f_2 \rangle_{t_2} \to h(0, y_0) + \mathrm{Tr}(\Sigma) / \eta$.
* `Papers.arxiv_2609_01034.ArbitraryCodimExamples`: split companion module containing
  `fig2_two_eigenvalues_persistence` (Figure 2 rank-one obstruction and rank-two PSD solvability
  on $\mathbb{R}^2 \times \mathbb{R}^3$) and `witness_joint_nonvacuity` (globally valid non-vacuity
  witness satisfying every hypothesis of Result 6.1 and Corollary 6.2 simultaneously).

## Source correspondence (`arXiv:2609.01034v1`)

* `notes.tex`, Section 6 (Result 6.1, Eq. (6.1), Corollary 6.2, lines 488--547).
* `notes.tex`, Appendices C--D (lines 833--998).

## Formalization Notes

* `coro_general` proves both the ergodic $t_2$-average of the $t_1 \to \infty$ limit
  (`notes.tex:543`) and the $t_1 \to \infty$ limit of the $t_2$-average (`notes.tex:545`).
-/

public section

namespace Papers.arxiv_2609_01034

open Filter Topology Asymptotics InnerProductSpace
open scoped RealInnerProductSpace ContDiff

/-! ### 1. Analytical, Smoothness, and Cone-Geometry Helpers -/

section Helpers

private theorem tendsto_sqrt_Ioi_zero' : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

private theorem orthogonalProjectionOnto_eq_subtypeL_adjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : Submodule ℝ E) :
    U.orthogonalProjectionOnto = U.subtypeL.adjoint := by
  rw [← U.adjoint_orthogonalProjection_eq_subtypeL, ContinuousLinearMap.adjoint_adjoint]

private theorem contDiff_valleyY {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {n : WithTop ℕ∞} :
    ContDiff ℝ n (valleyY : ValleySpace X Y → Y) :=
  (funext fun z ↦ (valleySnd_apply X Y z).symm) ▸ (valleySnd X Y).contDiff

private theorem isClosed_isPositive (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] : IsClosed {M : SymmetricFrobenius A | M.IsPositive} := by
  rw [show {M : SymmetricFrobenius A | M.IsPositive} =
      ⋂ x : A, {M | 0 ≤ ⟪M, SymmetricFrobenius.rankOneSelf x⟫_ℝ} from Set.ext fun M ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, SymmetricFrobenius.inner_rankOneSelf]
    exact SymmetricFrobenius.isPositive_iff_forall_inner_nonneg M]
  exact isClosed_iInter fun x ↦ isClosed_Ici.preimage
    ((innerSL ℝ (SymmetricFrobenius.rankOneSelf x)).continuous.congr fun _ ↦ real_inner_comm _ _)

end Helpers

/-! ### 2. Result 6.1: Arbitrary-Codimension Self-Stabilization and Central Flow -/

section ResultGeneral

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private theorem differentiable_valley_z₁ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ValleySpace X Y →L[ℝ] E) {Q : ValleySpace X Y → E} (hPQ : ∀ z, P z = Q z)
    {g h : ValleySpace X Y → ℝ} {η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y}
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (t₁ : ℕ) (t₃ : ℝ) :
    Differentiable ℝ (fun s ↦ Q (z₁ t₁ s t₃)) := by
  simpa only [Function.comp_def, id_eq, hPQ] using (P.contDiff.comp ((he.contDiff_z₁ t₁).comp
    (contDiff_id.prodMk (contDiff_const (c := t₃))))).differentiable one_ne_zero

private theorem clm_partialT2_of_differentiable {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {φ : ℝ → ℝ → E} {t₂ t₃ : ℝ} (hφ : DifferentiableAt ℝ (fun s ↦ φ s t₃) t₂) :
    L (partialT2 φ t₂ t₃) = partialT2 (fun u v ↦ L (φ u v)) t₂ t₃ := by
  rw [partialT2_def, partialT2_def]
  exact ((L.hasFDerivAt (x := φ t₂ t₃)).comp_hasDerivAt t₂ hφ.hasDerivAt).deriv.symm

private theorem isBounded_range_map {ι Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Z →L[ℝ] E) {φ : ι → Z}
    (hbdd : Bornology.IsBounded (Set.range φ)) :
    Bornology.IsBounded (Set.range fun k : ι ↦ L (φ k)) :=
  (L.lipschitzWith.isBounded_image hbdd).subset fun _ ⟨k, hk⟩ ↦ ⟨φ k, Set.mem_range_self k, hk⟩

/-- Fast-timescale spectral split of $x_1$ into alternating critical amplitude
$P_C x_1 = (-1)^{t_1} a_1$ and summably decaying orthogonal transient $P_{C^\perp} x_1 \to 0$
(`notes.tex`, Result 6.1(ii), line 502 and line 865). -/
theorem arbitraryCodim_x₁_split {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) (t₂ t₃ : ℝ) :
    let y₀ := valleyY (z₀ 0 0 t₃); let C := criticalSubspace g η y₀
    let a₁ := C.orthogonalProjectionOnto (valleyX (z₁ 0 t₂ t₃))
    (∀ t₁ : ℕ, C.orthogonalProjectionOnto (valleyX (z₁ t₁ t₂ t₃)) = (-1 : ℝ) ^ t₁ • a₁) ∧
      Tendsto (fun t₁ : ℕ ↦ Cᗮ.orthogonalProjectionOnto (valleyX (z₁ t₁ t₂ t₃))) atTop (𝓝 0) ∧
      Summable (fun t₁ : ℕ ↦ ‖Cᗮ.orthogonalProjectionOnto (valleyX (z₁ t₁ t₂ t₃))‖) :=
  let hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  let hs := fun t₁ ↦ order_half_sharp_eq hg hh hV he hx₀ t₁ t₂ t₃
  let hle := ((mem_stableValley_iff g η _).mp (hstable 0 0 t₃)).2
  ⟨fun t₁ ↦ orthogonalProjection_criticalSubspace_eq_alternating hg2 hs t₁,
    tendsto_orthogonalProjection_criticalSubspace_orthogonal hg2 hη (hsp t₃) hle hs,
    summable_norm_orthogonalProjection_criticalSubspace_orthogonal hg2 hη (hsp t₃) hle hs⟩

/-- First self-stabilization ODE $\partial_{t_2} a_1 = \eta U_1 a_1$ (`notes.tex`,
Eq. (6.1), line 511). -/
theorem arbitraryCodim_selfStab_a₁ {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) (t₂ t₃ : ℝ) :
    let y₀ := valleyY (z₀ 0 0 t₃); let C := criticalSubspace g η y₀
    let a₁ := fun s ↦ C.orthogonalProjectionOnto (valleyX (z₁ 0 s t₃))
    let U₁ := criticalCompression g η y₀ (valleyY (z₁ 0 t₂ t₃))
    HasDerivAt a₁ (η • U₁.toCLM (a₁ t₂)) t₂ := by
  intro y₀ C a₁ U₁
  let P_C := C.orthogonalProjectionOnto; let φ : ℕ → C := fun k ↦ P_C (valleyX (z₂ k t₂ t₃))
  have hS_proj (x : X) : η • P_C (sharpHessianOp g (valleyPoint 0 y₀) x) = (2 : ℝ) • P_C x := by
    refine ext_inner_right ℝ fun u ↦ ?_; simp only [P_C, real_inner_smul_left]
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, ← ContinuousLinearMap.coe_coe,
      isSymmetric_sharpHessianOp (hg.of_le (by norm_num)) (valleyPoint 0 y₀) x u,
      ContinuousLinearMap.coe_coe, ← real_inner_smul_right,
      (mem_criticalSubspace_iff g η y₀ u).mp u.2, real_inner_smul_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  have hsplit := fun s ↦ arbitraryCodim_x₁_split hg hh hV hη hsp he hx₀ hstable s t₃
  let v₁ : X := C.subtypeL (a₁ t₂)
  let w : ℕ → X := fun t₁ ↦ Cᗮ.subtypeL (Cᗮ.orthogonalProjectionOnto (valleyX (z₁ t₁ t₂ t₃)))
  have hw_summ : Summable (fun t₁ ↦ ‖w t₁‖) :=
    (hsplit t₂).2.2.congr fun _ ↦ (Submodule.norm_coe _).symm
  obtain ⟨M, hM⟩ := hw_summ.tendsto_atTop_zero.cauchySeq.isBounded_range.exists_pos_norm_le
  have hx₁_decomp (t₁ : ℕ) : valleyX (z₁ t₁ t₂ t₃) = (-1 : ℝ) ^ t₁ • v₁ + w t₁ :=
    (eq_subtypeL_orthogonalProjection_add_orthogonal C _).trans (by rw [(hsplit t₂).1 t₁]; rfl)
  have hdx₁ (t₁ : ℕ) := differentiable_valley_z₁ (valleyFst X Y) (valleyFst_apply X Y) he t₁ t₃
  have hda₁ : Differentiable ℝ a₁ := fun s ↦ P_C.differentiableAt.comp s (hdx₁ 0 s)
  let Dₓ := sharpHessianDerivX g 0 y₀
  let D_y₁ := (sharpHessianDerivY g 0 y₀ (valleyY (z₁ 0 t₂ t₃))).toCLM
  let α : C := -η • P_C (gradX h 0 y₀) - (η * 2⁻¹) • P_C ((Dₓ v₁).toCLM v₁)
  let β : C := deriv a₁ t₂ - η • U₁.toCLM (a₁ t₂)
  let γ : ℕ → C := fun t₁ ↦ -((η * 2⁻¹) • P_C ((-1 : ℝ) ^ t₁ • ((Dₓ v₁).toCLM (w t₁) +
    (Dₓ (w t₁)).toCLM v₁) + (Dₓ (w t₁)).toCLM (w t₁)) + η • P_C (D_y₁ (w t₁)))
  have hγ_summ : Summable (fun t₁ ↦ ‖γ t₁‖) := by
    let B := SymmetricFrobenius.toCLMCLM.comp Dₓ
    have hDx (u₁ u₂ : X) : ‖(Dₓ u₁).toCLM u₂‖ ≤ ‖B‖ * ‖u₁‖ * ‖u₂‖ :=
      SymmetricFrobenius.toCLMCLM_apply (Dₓ u₁) ▸ ((B u₁).le_opNorm u₂).trans
        (mul_le_mul_of_nonneg_right (B.le_opNorm u₁) (norm_nonneg _))
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t₁ ↦ ?_)
      (hw_summ.mul_left (|η * 2⁻¹| * (2 * ‖B‖ * ‖v₁‖ + ‖B‖ * M) + |η| * ‖D_y₁‖))
    have h1 : ‖P_C ((-1 : ℝ) ^ t₁ • ((Dₓ v₁).toCLM (w t₁) + (Dₓ (w t₁)).toCLM v₁) +
        (Dₓ (w t₁)).toCLM (w t₁))‖ ≤ (2 * ‖B‖ * ‖v₁‖ + ‖B‖ * M) * ‖w t₁‖ := by
      refine (Submodule.norm_orthogonalProjectionOnto_apply_le C _).trans
        ((norm_add_le _ _).trans ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      linarith [(norm_add_le _ _).trans (add_le_add (hDx v₁ (w t₁)) (hDx (w t₁) v₁)),
        (hDx (w t₁) (w t₁)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by simpa [abs_of_nonneg (norm_nonneg _)] using hM.2 ‖w t₁‖ ⟨t₁, rfl⟩)
          (norm_nonneg B)) (norm_nonneg _))]
    have h2 :=
      (Submodule.norm_orthogonalProjectionOnto_apply_le C _).trans (D_y₁.le_opNorm (w t₁))
    rw [norm_neg]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg (η * 2⁻¹), abs_nonneg η]
  have hsecular (t₁ : ℕ) : discreteDiff φ t₁ + (2 : ℝ) • φ t₁ = α + (-1 : ℝ) ^ t₁ • β + γ t₁ := by
    have hone := congrArg P_C (order_one_sharp_eq hg hh hV he hx₀ t₁ t₂ t₃)
    have hp2_x1 :
        P_C (partialT2 (fun u v ↦ valleyX (z₁ t₁ u v)) t₂ t₃) = (-1 : ℝ) ^ t₁ • deriv a₁ t₂ := by
      rw [clm_partialT2_of_differentiable P_C (hdx₁ t₁ t₂), partialT2_def,
        funext fun s ↦ (hsplit s).1 t₁]
      exact ((hda₁ t₂).hasDerivAt.const_smul ((-1 : ℝ) ^ t₁)).deriv
    have hp2_dx1 : P_C (partialT2 (fun u v ↦ discreteDiff (fun k ↦ valleyX (z₁ k u v)) t₁)
        t₂ t₃) = (-2 * (-1 : ℝ) ^ t₁) • deriv a₁ t₂ := by
      rw [clm_partialT2_of_differentiable P_C ((funext fun s ↦
          (discreteDiff_apply (fun k ↦ valleyX (z₁ k s t₃)) t₁).symm) ▸
          (hdx₁ (t₁ + 1) t₂).sub (hdx₁ t₁ t₂)), partialT2_def,
        show (fun s ↦ P_C (discreteDiff (fun k ↦ valleyX (z₁ k s t₃)) t₁)) =
          fun s ↦ (-2 * (-1 : ℝ) ^ t₁) • a₁ s from funext fun s ↦ by
          simp only [discreteDiff_apply, map_sub]
          rw [(hsplit s).1 (t₁ + 1), (hsplit s).1 t₁, pow_succ, ← sub_smul]; congr 1; ring]
      exact ((hda₁ t₂).hasDerivAt.const_smul (-2 * (-1 : ℝ) ^ t₁)).deriv
    have hU₁a₁ : P_C (D_y₁ v₁) = U₁.toCLM (a₁ t₂) := by
      simp [U₁, D_y₁, v₁, P_C, C, a₁, y₀, toCLM_criticalCompression_apply]
    have hDx_expand : (Dₓ (valleyX (z₁ t₁ t₂ t₃))).toCLM (valleyX (z₁ t₁ t₂ t₃)) =
        (Dₓ v₁).toCLM v₁ + (-1 : ℝ) ^ t₁ • ((Dₓ v₁).toCLM (w t₁) + (Dₓ (w t₁)).toCLM v₁) +
          (Dₓ (w t₁)).toCLM (w t₁) := by
      rw [hx₁_decomp t₁, Dₓ.map_add, Dₓ.map_smul, SymmetricFrobenius.toCLM_add,
        SymmetricFrobenius.toCLM_smul, add_apply, smul_apply]
      simp only [map_add, map_smul, smul_add, smul_smul, ← pow_add, ← two_mul, pow_mul,
        neg_one_sq, one_pow, one_smul]; abel
    rw [hDx_expand, hx₁_decomp t₁, map_add D_y₁, map_smul D_y₁] at hone
    simp only [map_add, map_smul, smul_add, hp2_x1, hp2_dx1, hU₁a₁] at hone
    simp only [neg_smul, discreteDiff_apply, map_sub] at hone ⊢; rw [hS_proj] at hone
    rw [show φ (t₁ + 1) - φ t₁ + (2 : ℝ) • φ t₁ = (P_C (valleyX (z₂ (t₁ + 1) t₂ t₃)) -
        P_C (valleyX (z₂ t₁ t₂ t₃)) + (-1 : ℝ) ^ t₁ • deriv a₁ t₂ +
          (-2 * (-1 : ℝ) ^ t₁) • deriv a₁ t₂) - ((-1 : ℝ) ^ t₁ • deriv a₁ t₂ +
        (-2 * (-1 : ℝ) ^ t₁) • deriv a₁ t₂) + (2 : ℝ) • φ t₁ from by module, hone]
    simp only [α, β, γ, Dₓ, D_y₁, y₀, map_add, map_smul, neg_smul, smul_add, smul_neg,
      smul_smul, sub_eq_add_neg, neg_mul]; module
  exact (sub_eq_zero.mp (beta_eq_zero_of_isBounded_secular_euclidean hγ_summ hsecular <| by
    simpa [φ, P_C, valleyFst_apply] using
      isBounded_range_map (P_C.comp (valleyFst X Y)) (he.isBounded_t₁_z₂ t₂ t₃))) ▸
    (hda₁ t₂).hasDerivAt

/-- Auxiliary $Y$-direction equation (`notes.tex`, Eq. (C.3), line 937):
$\partial_{t_2} y_1 + \partial_{t_3} y_0 = -\eta(\nabla_y h(0, y_0) +
\tfrac{1}{2}\Psi^*[a_1 a_1^\top])$. -/
theorem arbitraryCodim_y₁_aux {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) (t₂ t₃ : ℝ) :
    let y₀ := fun s ↦ valleyY (z₀ 0 0 s); let C := criticalSubspace g η (y₀ t₃)
    let a₁ := C.orthogonalProjectionOnto (valleyX (z₁ 0 t₂ t₃))
    let Ψ := criticalCompression g η (y₀ t₃)
    deriv (fun s ↦ valleyY (z₁ 0 s t₃)) t₂ + deriv y₀ t₃ =
      -η • (gradY h 0 (y₀ t₃) + (2⁻¹ : ℝ) • Ψ.adjoint (SymmetricFrobenius.rankOneSelf a₁)) := by
  intro y₀ C a₁ Ψ; let φ : ℕ → Y := fun k ↦ valleyY (z₂ k t₂ t₃)
  let L : Y := -(deriv (fun s ↦ valleyY (z₁ 0 s t₃)) t₂ + deriv y₀ t₃ +
      η • (gradY h 0 (y₀ t₃) + (2⁻¹ : ℝ) • Ψ.adjoint (SymmetricFrobenius.rankOneSelf a₁)))
  have hrank_lim : Tendsto (fun t₁ : ℕ ↦ SymmetricFrobenius.rankOneSelf (valleyX (z₁ t₁ t₂ t₃)))
      atTop (𝓝 (SymmetricFrobenius.rankOneSelf (C.subtypeL a₁))) := by
    have hsplit := arbitraryCodim_x₁_split hg hh hV hη hsp he hx₀ hstable t₂ t₃; dsimp at hsplit
    let w : ℕ → X := fun t₁ ↦ Cᗮ.subtypeL (Cᗮ.orthogonalProjectionOnto (valleyX (z₁ t₁ t₂ t₃)))
    have hlim : Tendsto (fun t₁ : ℕ ↦ SymmetricFrobenius.rankOneSelf (C.subtypeL a₁ +
        (-1 : ℝ) ^ t₁ • w t₁)) atTop (𝓝 (SymmetricFrobenius.rankOneSelf (C.subtypeL a₁))) := by
      have hw0 : Tendsto (fun t₁ : ℕ ↦ (-1 : ℝ) ^ t₁ • w t₁) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr <| hsplit.2.2.tendsto_atTop_zero.congr fun t₁ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          rfl
      exact ((SymmetricFrobenius.contDiff_rankOneSelf (n := ⊤)).continuous.tendsto _).comp
        (by simpa only [add_zero] using (tendsto_const_nhds (x := C.subtypeL a₁)).add hw0)
    refine hlim.congr fun t₁ ↦
      SymmetricFrobenius.toCLM_inj.mp (ContinuousLinearMap.ext fun x ↦ ?_)
    have hx₁ : valleyX (z₁ t₁ t₂ t₃) =
        (-1 : ℝ) ^ t₁ • (C.subtypeL a₁ + (-1 : ℝ) ^ t₁ • w t₁) := by
      rw [smul_add, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
      exact (eq_subtypeL_orthogonalProjection_add_orthogonal C _).trans (by rw [hsplit.1 t₁]; rfl)
    rw [hx₁]; simp only [SymmetricFrobenius.toCLM_rankOneSelf, InnerProductSpace.rankOne_apply,
      inner_smul_left, RCLike.conj_to_real, smul_smul]; congr 1
    rw [mul_right_comm, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hdiff_lim : Tendsto (discreteDiff φ) atTop (𝓝 L) := by
    rw [show discreteDiff φ = fun t₁ : ℕ ↦ L - (η * 2⁻¹) •
        (sharpHessianDerivY g 0 (y₀ t₃)).adjoint
          (SymmetricFrobenius.rankOneSelf (valleyX (z₁ t₁ t₂ t₃)) -
            SymmetricFrobenius.rankOneSelf (C.subtypeL a₁)) from funext fun t₁ ↦ by
      have ho := order_one_valley_eq hg hh hV he hx₀ t₁ t₂ t₃; rw [partialT2_def] at ho
      rw [eq_sub_of_add_eq (by dsimp only [φ, y₀]; rw [← add_assoc]; exact ho :
        discreteDiff φ t₁ + (deriv (fun s ↦ valleyY (z₁ 0 s t₃)) t₂ + deriv y₀ t₃) =
          -η • ((2⁻¹ : ℝ) • (sharpHessianDerivY g 0 (y₀ t₃)).adjoint
            (SymmetricFrobenius.rankOneSelf (valleyX (z₁ t₁ t₂ t₃))) + gradY h 0 (y₀ t₃))),
        map_sub, ← SymmetricFrobenius.conjCLM_adjoint_rankOneSelf,
        ← orthogonalProjectionOnto_eq_subtypeL_adjoint C, ← adjoint_criticalCompression_apply]
      simp only [L]; module]
    have h1 := ((sharpHessianDerivY g 0 (y₀ t₃)).adjoint.continuous.tendsto _).comp
      (hrank_lim.sub (tendsto_const_nhds (x := SymmetricFrobenius.rankOneSelf (C.subtypeL a₁))))
    rw [sub_self, map_zero] at h1
    simpa using (tendsto_const_nhds (x := L)).sub (h1.const_smul (η * 2⁻¹))
  rw [neg_smul]; exact eq_neg_of_add_eq_zero_left <| by
    simpa [L] using neg_eq_zero.mp (eq_zero_of_tendsto_discreteDiff_of_isBounded hdiff_lim <| by
      simpa [φ, valleySnd_apply] using isBounded_range_map (valleySnd X Y)
        (he.isBounded_t₁_z₂ t₂ t₃))

/-- Second self-stabilization ODE
$\partial_{t_2} U_1 = -\eta(\Psi[\nabla_y h(0, y_0)] + \tfrac{1}{2}\Psi \Psi^*[a_1 a_1^\top])$
(`notes.tex`, Eq. (6.1), line 512). -/
theorem arbitraryCodim_selfStab_U₁ {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) (t₂ t₃ : ℝ) :
    let y₀ := valleyY (z₀ 0 0 t₃); let C := criticalSubspace g η y₀
    let a₁ := C.orthogonalProjectionOnto (valleyX (z₁ 0 t₂ t₃))
    let Ψ := criticalCompression g η y₀; let U₁ := fun s ↦ Ψ (valleyY (z₁ 0 s t₃))
    HasDerivAt U₁ (-η • (Ψ (gradY h 0 y₀) +
      (2⁻¹ : ℝ) • Ψ (Ψ.adjoint (SymmetricFrobenius.rankOneSelf a₁)))) t₂ := by
  intro y₀ C a₁ Ψ U₁
  have hΨ_y₀ : Ψ (deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃) = 0 :=
    criticalCompression_deriv_eq_zero hg ((contDiff_valleyY.comp ((he.contDiff_z₀ 0).comp
      (contDiff_const.prodMk contDiff_id))).differentiable (by norm_num) t₃)
      fun s₃ ↦ hstable 0 0 s₃
  have haux := congrArg Ψ (arbitraryCodim_y₁_aux hg hh hV hη hsp he hx₀ hstable t₂ t₃)
  simp only [map_add, map_smul, hΨ_y₀, add_zero] at haux
  exact haux ▸ (Ψ.hasFDerivAt.comp_hasDerivAt t₂
    ((differentiable_valley_z₁ (valleySnd X Y) (valleySnd_apply X Y)
      he 0 t₃ t₂).hasDerivAt)).congr_deriv rfl

private theorem cont_rankOneSelf_a₁ {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (t₃ : ℝ) :
    let C := criticalSubspace g η (valleyY (z₀ 0 0 t₃))
    let a₁ : ℝ → C := fun s ↦ C.orthogonalProjectionOnto (valleyX (z₁ 0 s t₃))
    Continuous a₁ ∧ Continuous (fun s ↦ SymmetricFrobenius.rankOneSelf (a₁ s)) :=
  let C := criticalSubspace g η (valleyY (z₀ 0 0 t₃))
  let ha₁ : Continuous (fun s ↦ C.orthogonalProjectionOnto (valleyX (z₁ 0 s t₃))) := by
    simpa [Function.comp_def, valleyFst_apply] using
      (C.orthogonalProjectionOnto.comp (valleyFst X Y)).continuous.comp
        ((he.contDiff_z₁ 0).continuous.comp (continuous_id.prodMk continuous_const))
  ⟨ha₁, (SymmetricFrobenius.contDiff_rankOneSelf (n := ⊤)).continuous.comp ha₁⟩

private theorem arbitraryCodim_cesaro_average_eq {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) (t₃ : ℝ) :
    let y₀ := fun s ↦ valleyY (z₀ 0 0 s); let C := criticalSubspace g η (y₀ t₃)
    let a₁ : ℝ → C := fun s ↦ C.orthogonalProjectionOnto (valleyX (z₁ 0 s t₃))
    let Ψ := criticalCompression g η (y₀ t₃)
    HasErgodicAverage (fun s ↦ ((η * 2⁻¹) • Ψ.adjoint) (SymmetricFrobenius.rankOneSelf (a₁ s)))
      (-(deriv y₀ t₃ + η • gradY h 0 (y₀ t₃))) := by
  intro y₀ C a₁ Ψ; let c₀ : Y := -(deriv y₀ t₃ + η • gradY h 0 (y₀ t₃))
  let L : SymmetricFrobenius C →L[ℝ] Y := (η * 2⁻¹) • Ψ.adjoint
  let ψ : ℝ → Y := fun s ↦ c₀ - L (SymmetricFrobenius.rankOneSelf (a₁ s))
  have hF_deriv (s : ℝ) : HasDerivAt (fun r ↦ valleyY (z₁ 0 r t₃)) (ψ s) s :=
    (show deriv (fun r ↦ valleyY (z₁ 0 r t₃)) s = ψ s from by
      have haux := arbitraryCodim_y₁_aux hg hh hV hη hsp he hx₀ hstable s t₃
      dsimp only [ψ, c₀, L, a₁, Ψ, C, y₀]; rw [smul_apply, eq_sub_of_add_eq haux]; module) ▸
      (differentiable_valley_z₁ (valleySnd X Y) (valleySnd_apply X Y) he 0 t₃ s).hasDerivAt
  have hψ_cont : Continuous ψ :=
    continuous_const.sub (L.continuous.comp (cont_rankOneSelf_a₁ he t₃).2)
  have hsub := (hasErgodicAverage_const c₀).sub continuous_const hψ_cont
    (hasErgodicAverage_deriv_zero_of_isBounded hF_deriv hψ_cont <| by
      simpa [valleySnd_apply] using isBounded_range_map (valleySnd X Y) (he.isBounded_t₂_z₁ 0 t₃))
  rw [hasErgodicAverage_iff] at hsub ⊢; simpa [ψ, c₀, L] using hsub

private theorem arbitraryCodim_centralFlow_of_mem_isPositive {g : ValleySpace X Y → ℝ} {η : ℝ}
    {h : ValleySpace X Y → ℝ} {z₀ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (t₃ : ℝ)
    {SigmaTilde : SymmetricFrobenius (criticalSubspace g η (valleyY (z₀ 0 0 t₃)))}
    (hpos : SigmaTilde.IsPositive)
    (heq : -(deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃ + η • gradY h 0 (valleyY (z₀ 0 0 t₃))) =
      ((η * 2⁻¹) • (criticalCompression g η (valleyY (z₀ 0 0 t₃))).adjoint) SigmaTilde) :
    let y₀ := fun s ↦ valleyY (z₀ 0 0 s); let C := criticalSubspace g η (y₀ t₃)
    let Sigmam := SymmetricFrobenius.conjCLM C.orthogonalProjectionOnto SigmaTilde
    Sigmam.IsPositive ∧
      ⟪Sigmam, (2 : ℝ) • SymmetricFrobenius.id X - η • sharpHessian g (valleyPoint 0 (y₀ t₃))⟫_ℝ =
        0 ∧ deriv y₀ t₃ = -η • (gradY h 0 (y₀ t₃) +
          (2⁻¹ : ℝ) • (sharpHessianDerivY g 0 (y₀ t₃)).adjoint Sigmam) := by
  intro y₀ C Sigmam
  refine ⟨hpos.conjCLM _, SymmetricFrobenius.inner_conjCLM_orthogonalProjection_eq_zero_of_le_ker
    (fun x hx ↦ by
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, SymmetricFrobenius.toCLM_sub,
        SymmetricFrobenius.toCLM_smul, SymmetricFrobenius.toCLM_id, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply,
        toCLM_sharpHessian_eq_sharpHessianOp (hg.of_le (by norm_num))]
      exact sub_eq_zero.mpr ((mem_criticalSubspace_iff g η (y₀ t₃) x).mp hx).symm) SigmaTilde, ?_⟩
  rw [smul_apply, adjoint_criticalCompression_apply] at heq
  rw [show deriv y₀ t₃ = -(-(deriv y₀ t₃ + η • gradY h 0 (y₀ t₃)) + η • gradY h 0 (y₀ t₃)) from by
    module, heq]; module

/-- Part (i) of Result 6.1 (`notes.tex:497-501`): unconditional existence
of a positive semidefinite Lagrange multiplier curve $\Sigma(t_3) \in \mathrm{Sym}_+ X$ satisfying
complementarity slackness and the constrained central-flow ODE. -/
theorem arbitraryCodim_centralFlow_exists {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) :
    let y₀ := fun s ↦ valleyY (z₀ 0 0 s)
    ∃ Sigmaf : ℝ → SymmetricFrobenius X, ∀ t₃ : ℝ,
      (Sigmaf t₃).IsPositive ∧
        ⟪Sigmaf t₃,
          (2 : ℝ) • SymmetricFrobenius.id X - η • sharpHessian g (valleyPoint 0 (y₀ t₃))⟫_ℝ = 0 ∧
        deriv y₀ t₃ = -η • (gradY h 0 (y₀ t₃) +
          (2⁻¹ : ℝ) • (sharpHessianDerivY g 0 (y₀ t₃)).adjoint (Sigmaf t₃)) := by
  intro y₀
  refine Classical.skolem.mp (fun t₃ ↦ ?_ : ∀ t₃ : ℝ, ∃ M : SymmetricFrobenius X, M.IsPositive ∧
    ⟪M, (2 : ℝ) • SymmetricFrobenius.id X - η • sharpHessian g (valleyPoint 0 (y₀ t₃))⟫_ℝ = 0 ∧
    deriv y₀ t₃ = -η • (gradY h 0 (y₀ t₃) +
      (2⁻¹ : ℝ) • (sharpHessianDerivY g 0 (y₀ t₃)).adjoint M))
  let C := criticalSubspace g η (y₀ t₃)
  let a₁ : ℝ → C := fun s ↦ C.orthogonalProjectionOnto (valleyX (z₁ 0 s t₃))
  obtain ⟨M, hM⟩ := (show Bornology.IsBounded (Set.range a₁) from by
    simpa [a₁, valleyFst_apply] using isBounded_range_map
      (C.orthogonalProjectionOnto.comp (valleyFst X Y))
      (he.isBounded_t₂_z₁ 0 t₃)).exists_pos_norm_le
  have hφ_bdd : Bornology.IsBounded
      ((fun s ↦ SymmetricFrobenius.rankOneSelf (a₁ s)) '' Set.Ici 0) :=
    (Metric.isBounded_iff_subset_closedBall (0 : SymmetricFrobenius C)).mpr ⟨M ^ 2, by
      rintro _ ⟨s, _, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, SymmetricFrobenius.norm_rankOneSelf]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM.2 (a₁ s) ⟨s, rfl⟩) 2⟩
  obtain ⟨_, _, hpos, hu_top, _, hu_lim⟩ := exists_seq_tendsto_cesaro_integral_mem_of_isBounded
    (fun _ hM _ hN _ _ ha hb _ ↦ (hM.smul_of_nonneg ha).add (hN.smul_of_nonneg hb))
    (isClosed_isPositive C) (cont_rankOneSelf_a₁ he t₃).2 hφ_bdd
    fun s _ ↦ SymmetricFrobenius.isPositive_rankOneSelf _
  exact ⟨_, arbitraryCodim_centralFlow_of_mem_isPositive hg t₃ hpos
    ((arbitraryCodim_cesaro_average_eq hg hh hV hη hsp he hx₀ hstable
      t₃).eq_map_of_tendsto_cesaro_subseq (cont_rankOneSelf_a₁ he t₃).2 hu_top hu_lim)⟩

/-- Ergodic-average identification (`notes.tex`, Result 6.1(ii), line 515): when
$\langle a_1 a_1^\top \rangle_{t_2} = \overline{\Sigma}$, taking
$\Sigma = \iota_C \overline{\Sigma} P_C$ yields positivity, complementarity slackness, and the
constrained central-flow equation. -/
theorem arbitraryCodim_centralFlow_of_hasErgodicAverage {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) (t₃ : ℝ)
    {SigmaBar : SymmetricFrobenius (criticalSubspace g η (valleyY (z₀ 0 0 t₃)))}
    (herg : HasErgodicAverage (fun s ↦ SymmetricFrobenius.rankOneSelf
      ((criticalSubspace g η (valleyY (z₀ 0 0 t₃))).orthogonalProjectionOnto
        (valleyX (z₁ 0 s t₃)))) SigmaBar) :
    let y₀ := fun s ↦ valleyY (z₀ 0 0 s); let C := criticalSubspace g η (y₀ t₃)
    let Sigmam := SymmetricFrobenius.conjCLM C.orthogonalProjectionOnto SigmaBar
    Sigmam.IsPositive ∧
      ⟪Sigmam, (2 : ℝ) • SymmetricFrobenius.id X - η • sharpHessian g (valleyPoint 0 (y₀ t₃))⟫_ℝ =
        0 ∧
      deriv y₀ t₃ = -η • (gradY h 0 (y₀ t₃) +
        (2⁻¹ : ℝ) • (sharpHessianDerivY g 0 (y₀ t₃)).adjoint Sigmam) := by
  intro y₀ C
  exact arbitraryCodim_centralFlow_of_mem_isPositive hg t₃
    ((isClosed_isPositive C).mem_of_tendsto ((hasErgodicAverage_iff _ _).mp herg) <| by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      simpa [periodAverage_apply] using periodAverage_mem_of_convex
        (fun _ hM _ hN _ _ ha hb _ ↦ (hM.smul_of_nonneg ha).add (hN.smul_of_nonneg hb))
        (isClosed_isPositive C) hT (cont_rankOneSelf_a₁ he t₃).2.continuousOn fun s _ ↦
        SymmetricFrobenius.isPositive_rankOneSelf _)
    (tendsto_nhds_unique ((hasErgodicAverage_iff _ _).mp
        (arbitraryCodim_cesaro_average_eq hg hh hV hη hsp he hx₀ hstable t₃))
      ((hasErgodicAverage_iff _ _).mp (ContinuousLinearMap.hasErgodicAverage_comp
        ((η * 2⁻¹) • (criticalCompression g η (y₀ t₃)).adjoint)
        (cont_rankOneSelf_a₁ he t₃).2 herg)))

/-- **Result 6.1** (`notes.tex:493-517`): complete characterization of
the multiscale hierarchy along the stable valley in arbitrary codimension, including timescale
decoupling of $y_0(t_3)$ and $y_1(t_2, t_3)$, unconditional constrained central flow with a
complementary $\Sigma(t_3) \in \mathrm{Sym}_+ X$, spectral decomposition on
$C \oplus^\perp C^\perp$, the self-stabilization ODE system Eq. (6.1), and
the ergodic identification of $\Sigma$. -/
theorem result_general {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) :
    let y₀ := fun t₃ ↦ valleyY (z₀ 0 0 t₃); let y₁ := fun t₂ t₃ ↦ valleyY (z₁ 0 t₂ t₃)
    let C := fun t₃ ↦ criticalSubspace g η (y₀ t₃)
    let a₁ := fun t₂ t₃ ↦ (C t₃).orthogonalProjectionOnto (valleyX (z₁ 0 t₂ t₃))
    let x₁perp := fun t₁ t₂ t₃ ↦ (C t₃)ᗮ.orthogonalProjectionOnto (valleyX (z₁ t₁ t₂ t₃))
    let Ψ := fun t₃ ↦ criticalCompression g η (y₀ t₃)
    let U₁ := fun t₂ t₃ ↦ Ψ t₃ (y₁ t₂ t₃)
    (∀ t₁ t₂ t₃, valleyY (z₀ t₁ t₂ t₃) = y₀ t₃) ∧
      (∀ t₁ t₂ t₃, valleyY (z₁ t₁ t₂ t₃) = y₁ t₂ t₃) ∧
      (∃ Sigmaf : ℝ → SymmetricFrobenius X, ∀ t₃ : ℝ, (Sigmaf t₃).IsPositive ∧
        ⟪Sigmaf t₃, (2 : ℝ) • SymmetricFrobenius.id X -
          η • sharpHessian g (valleyPoint 0 (y₀ t₃))⟫_ℝ = 0 ∧
        deriv y₀ t₃ = -η • (gradY h 0 (y₀ t₃) +
          (2⁻¹ : ℝ) • (sharpHessianDerivY g 0 (y₀ t₃)).adjoint (Sigmaf t₃))) ∧
      (∀ t₂ t₃,
        (∀ t₁ : ℕ, (C t₃).orthogonalProjectionOnto (valleyX (z₁ t₁ t₂ t₃)) =
          (-1 : ℝ) ^ t₁ • a₁ t₂ t₃) ∧
        Tendsto (fun t₁ : ℕ ↦ x₁perp t₁ t₂ t₃) atTop (𝓝 0) ∧
        Summable (fun t₁ : ℕ ↦ ‖x₁perp t₁ t₂ t₃‖)) ∧
      (∀ t₂ t₃, HasDerivAt (fun s ↦ a₁ s t₃) (η • (U₁ t₂ t₃).toCLM (a₁ t₂ t₃)) t₂ ∧
        HasDerivAt (fun s ↦ U₁ s t₃) (-η • (Ψ t₃ (gradY h 0 (y₀ t₃)) +
          (2⁻¹ : ℝ) • Ψ t₃ ((Ψ t₃).adjoint (SymmetricFrobenius.rankOneSelf (a₁ t₂ t₃))))) t₂) ∧
      (∀ t₃ SigmaBar, HasErgodicAverage (fun s ↦ SymmetricFrobenius.rankOneSelf (a₁ s t₃))
        SigmaBar →
        let Sigmam := SymmetricFrobenius.conjCLM (C t₃).orthogonalProjectionOnto SigmaBar
        Sigmam.IsPositive ∧ ⟪Sigmam, (2 : ℝ) • SymmetricFrobenius.id X -
          η • sharpHessian g (valleyPoint 0 (y₀ t₃))⟫_ℝ = 0 ∧
          deriv y₀ t₃ = -η • (gradY h 0 (y₀ t₃) +
            (2⁻¹ : ℝ) • (sharpHessianDerivY g 0 (y₀ t₃)).adjoint Sigmam)) :=
  ⟨valleyY_z₀_eq_of_isMultiscaleExpansion2 hg hh hV he hx₀,
    valleyY_z₁_eq_of_isMultiscaleExpansion2 hg hh hV he hx₀,
    arbitraryCodim_centralFlow_exists hg hh hV hη hsp he hx₀ hstable,
    arbitraryCodim_x₁_split hg hh hV hη hsp he hx₀ hstable,
    fun t₂ t₃ ↦ ⟨arbitraryCodim_selfStab_a₁ hg hh hV hη hsp he hx₀ hstable t₂ t₃,
      arbitraryCodim_selfStab_U₁ hg hh hV hη hsp he hx₀ hstable t₂ t₃⟩,
    fun t₃ _ ↦ arbitraryCodim_centralFlow_of_hasErgodicAverage hg hh hV hη hsp he hx₀ hstable t₃⟩

end ResultGeneral

/-! ### 3. One-Dimensional Critical Subspace Reduction & Persistence (`notes.tex:521-526`) -/

section CriticalReductionAndPersistence

/-- When $\dim_{\mathbb{R}} W = 1$, for any continuous linear map $\Psi : Y \to_L \mathrm{Sym}\,W$
from a Hilbert space $Y$, the composite $\Psi \Psi^*$ acts as scalar multiplication by
$c = \|\Psi^*[\mathrm{Id}_W]\|^2 \ge 0$ (`notes.tex`, line 521). -/
theorem comp_adjoint_eq_smul_id_of_finrank_eq_one {W Y : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (hdim : Module.finrank ℝ W = 1) (Ψ : Y →L[ℝ] SymmetricFrobenius W) :
    let c := ‖Ψ.adjoint (SymmetricFrobenius.id W)‖ ^ 2
    0 ≤ c ∧ Ψ.comp Ψ.adjoint = c • ContinuousLinearMap.id ℝ (SymmetricFrobenius W) := by
  refine ⟨sq_nonneg _, ContinuousLinearMap.ext fun M ↦ ?_⟩
  have hid : Ψ (Ψ.adjoint (SymmetricFrobenius.id W)) =
      ‖Ψ.adjoint (SymmetricFrobenius.id W)‖ ^ 2 • SymmetricFrobenius.id W := by
    rw [eq_traceCLM_smul_id_of_finrank_eq_one hdim (Ψ (Ψ.adjoint (SymmetricFrobenius.id W))),
      SymmetricFrobenius.traceCLM_def, innerSL_apply_apply,
      ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  conv_lhs => rw [eq_traceCLM_smul_id_of_finrank_eq_one hdim M]
  conv_rhs => rw [eq_traceCLM_smul_id_of_finrank_eq_one hdim M]
  rw [ContinuousLinearMap.comp_apply, map_smul, map_smul, hid, smul_comm]; rfl

/-- Specialization of `comp_adjoint_eq_smul_id_of_finrank_eq_one` to `criticalCompression g η y₀`
when $\dim_{\mathbb{R}} C(y_0) = 1$ (`notes.tex`, line 521). -/
theorem criticalCompression_comp_adjoint_eq_smul_id_of_finrank_eq_one {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (g : ValleySpace X Y → ℝ) (η : ℝ) (y₀ : Y)
    (hdim : Module.finrank ℝ (criticalSubspace g η y₀) = 1) :
    let Ψ := criticalCompression g η y₀
    ∃ c : ℝ, 0 ≤ c ∧ Ψ.comp Ψ.adjoint =
      c • ContinuousLinearMap.id ℝ (SymmetricFrobenius (criticalSubspace g η y₀)) :=
  let ⟨h0, heq⟩ := comp_adjoint_eq_smul_id_of_finrank_eq_one hdim (criticalCompression g η y₀)
  ⟨_, h0, heq⟩

/-- For any continuous linear map $T : Y \to_L W$ from a complete inner product space $Y$ into a
finite-dimensional inner product space $W$, $\mathrm{im}(T T^*) = \mathrm{im}(T)$ (`notes.tex`,
line 525). -/
theorem range_comp_adjoint_eq_range {W Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (T : Y →L[ℝ] W) :
    LinearMap.range (T.comp T.adjoint).toLinearMap = LinearMap.range T.toLinearMap := by
  refine le_antisymm (by rintro _ ⟨w, rfl⟩; exact ⟨T.adjoint w, rfl⟩) ?_
  rintro _ ⟨y, rfl⟩; let R := LinearMap.range (T.comp T.adjoint).toLinearMap
  let p := R.orthogonalProjectionOnto (T y); let q := Rᗮ.orthogonalProjectionOnto (T y)
  have hsplit : T y = (p : W) + (q : W) := eq_subtypeL_orthogonalProjection_add_orthogonal R (T y)
  have hTadj_q : T.adjoint (q : W) = 0 := inner_self_eq_zero.mp <| by
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact Submodule.inner_right_of_mem_orthogonal (⟨(q : W), rfl⟩ : T (T.adjoint q) ∈ R) q.2
  have hq : (q : W) = 0 := inner_self_eq_zero.mp <| by
    rw [show ⟪(q : W), (q : W)⟫_ℝ = ⟪T y - (p : W), q⟫_ℝ from
        congrArg (⟪·, (q : W)⟫_ℝ) (eq_sub_of_add_eq' hsplit.symm), inner_sub_left,
      ← ContinuousLinearMap.adjoint_inner_right, hTadj_q, inner_zero_right,
      Submodule.inner_right_of_mem_orthogonal p.2 q.2, sub_zero]
  change T y ∈ R; rw [hsplit, hq, add_zero]; exact p.2

/-- Image equality $\mathrm{im}(\Psi) = \mathrm{im}(\Psi \Psi^*)$ for `Ψ = criticalCompression g η
y₀` (`notes.tex`, line 525). -/
theorem range_criticalCompression_eq_range_comp_adjoint {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (g : ValleySpace X Y → ℝ) (η : ℝ) (y₀ : Y) :
    LinearMap.range (criticalCompression g η y₀).toLinearMap =
      LinearMap.range
        ((criticalCompression g η y₀).comp (criticalCompression g η y₀).adjoint).toLinearMap :=
  (range_comp_adjoint_eq_range (criticalCompression g η y₀)).symm

/-- **Persistence solvability** (`notes.tex`, line 525): for any $g, h, \eta, y_0$, there always
exists $\widetilde{\Sigma} \in \mathrm{Sym}\,C$ satisfying the fixed-point balance equation
$\Psi \Psi^*[\widetilde{\Sigma}] = -2\,\Psi[\nabla_y h(0, y_0)]$. -/
theorem exists_criticalCompression_comp_adjoint_eq_neg_two_smul {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (g h : ValleySpace X Y → ℝ) (η : ℝ) (y₀ : Y) :
    ∃ SigmaTilde : SymmetricFrobenius (criticalSubspace g η y₀),
      criticalCompression g η y₀ ((criticalCompression g η y₀).adjoint SigmaTilde) =
        (-2 : ℝ) • criticalCompression g η y₀ (gradY h 0 y₀) := by
  change (-2 : ℝ) • criticalCompression g η y₀ (gradY h 0 y₀) ∈ LinearMap.range
    ((criticalCompression g η y₀).comp (criticalCompression g η y₀).adjoint).toLinearMap
  rw [← range_criticalCompression_eq_range_comp_adjoint]; exact ⟨_, map_smul _ (-2 : ℝ) _⟩

end CriticalReductionAndPersistence

/-! ### 4. Corollary 6.2: Perturbed-Loss Asymptotic Expansion and Ergodic Average -/

section CorollaryGeneralDef

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Leading $O(\varepsilon)$ loss coefficient $f_2 = h(0, y_0) + \tfrac{1}{2} \langle x_1,
S(0, y_0) x_1 \rangle$ in Corollary 6.2 (`notes.tex`, line 993). -/
noncomputable def orderOneLossTerm (g h : ValleySpace X Y → ℝ)
    (z₀ z₁ : ℕ → ℝ → ℝ → ValleySpace X Y) (t₁ : ℕ) (t₂ t₃ : ℝ) : ℝ :=
  h (valleyPoint 0 (valleyY (z₀ 0 0 t₃))) + (2⁻¹ : ℝ) *
    ⟪valleyX (z₁ t₁ t₂ t₃), sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))
      (valleyX (z₁ t₁ t₂ t₃))⟫_ℝ

theorem orderOneLossTerm_def (g h : ValleySpace X Y → ℝ) (z₀ z₁ : ℕ → ℝ → ℝ → ValleySpace X Y) :
    orderOneLossTerm g h z₀ z₁ = fun t₁ t₂ t₃ ↦ h (valleyPoint 0 (valleyY (z₀ 0 0 t₃))) +
      (2⁻¹ : ℝ) * ⟪valleyX (z₁ t₁ t₂ t₃), sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))
        (valleyX (z₁ t₁ t₂ t₃))⟫_ℝ := by rfl

@[simp] theorem orderOneLossTerm_apply (g h : ValleySpace X Y → ℝ)
    (z₀ z₁ : ℕ → ℝ → ℝ → ValleySpace X Y) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    orderOneLossTerm g h z₀ z₁ t₁ t₂ t₃ = h (valleyPoint 0 (valleyY (z₀ 0 0 t₃))) +
      (2⁻¹ : ℝ) * ⟪valleyX (z₁ t₁ t₂ t₃), sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))
        (valleyX (z₁ t₁ t₂ t₃))⟫_ℝ := by rfl

end CorollaryGeneralDef

section CorollaryGeneralHilbert

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private theorem gradient_valleyPoint_zero_eq_zero' {g : ValleySpace X Y → ℝ}
    (hd_g : Differentiable ℝ g) (hV : minimizerValley g = zeroSharpSubspace X Y) (y : Y) :
    gradient g (valleyPoint 0 y) = 0 := by
  have h0 : (0 : ValleySpace X Y) = gradient (-g) (valleyPoint 0 y) :=
    TauCeti.eq_gradient_of_forall_le Filter.univ_mem (hd_g _).neg fun w _ ↦ by
      simp [(apply_valleyPoint_zero_eq hV y).trans_le (le_apply_of_minimizerValley_eq hV w)]
  rw [TauCeti.gradient_neg] at h0; exact neg_eq_zero.mp h0.symm

private theorem fderiv_gradient_valleyPoint_zero_inner_self {g : ValleySpace X Y → ℝ}
    (hg : ContDiff ℝ 2 g) (hV : minimizerValley g = zeroSharpSubspace X Y)
    (y₀ : Y) (z : ValleySpace X Y) :
    ⟪fderiv ℝ (gradient g) (valleyPoint 0 y₀) z, z⟫_ℝ =
      ⟪valleyX z, sharpHessianOp g (valleyPoint 0 y₀) (valleyX z)⟫_ℝ := by
  have hd_g := hg.differentiable (by norm_num)
  have hd_grad := (hg.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hsymm := TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Filter.Eventually.of_forall hd_g) (hd_grad (valleyPoint 0 y₀)).hasFDerivAt
  have hinr_zero (dy : Y) : fderiv ℝ (gradient g) (valleyPoint 0 y₀) (valleyInr X Y dy) = 0 := by
    have hconst : HasFDerivAt (gradient g ∘ valleyInr X Y)
        ((fderiv ℝ (gradient g) (valleyPoint 0 y₀)).comp (valleyInr X Y)) y₀ := by
      simpa only [valleyInr_apply] using (hd_grad (valleyInr X Y y₀)).hasFDerivAt.comp y₀
        ((valleyInr X Y).hasFDerivAt (x := y₀))
    exact DFunLike.congr_fun (hconst.unique
      ((show gradient g ∘ valleyInr X Y = fun _ ↦ 0 from funext fun y ↦ by
        simp [gradient_valleyPoint_zero_eq_zero' hd_g hV y]) ▸ hasFDerivAt_const 0 y₀)) dy
  have hfst : valleyX (fderiv ℝ (gradient g) (valleyPoint 0 y₀) (valleyInl X Y (valleyX z))) =
      sharpHessianOp g (valleyPoint 0 y₀) (valleyX z) := by
    have h2 : HasFDerivAt (fun x' : X ↦ valleyPoint x' y₀) (valleyInl X Y) 0 := by
      convert (valleyInl X Y).hasFDerivAt.add (hasFDerivAt_const (valleyPoint (0 : X) y₀) 0)
        using 1 <;> [ext x'; skip] <;> simp
    have hder := (((valleyFst X Y).hasFDerivAt.comp (valleyPoint 0 y₀)
      (hd_grad _).hasFDerivAt).comp 0 h2).fderiv
    rw [← show (fun x' : X ↦ gradX g x' y₀) = ((valleyFst X Y) ∘ gradient g) ∘
        (fun x' : X ↦ valleyPoint x' y₀) from
      funext fun _ ↦ by simp [gradient_valleyPoint (hd_g _)]] at hder
    rw [sharpHessianOp_def]
    simpa [valleyY_valleyPoint, valleyX_valleyPoint] using (DFunLike.congr_fun hder _).symm
  have hz_split : z = valleyInl X Y (valleyX z) + valleyInr X Y (valleyY z) :=
    ValleySpace.ext (by simp) (by simp)
  nth_rw 1 [hz_split]; rw [map_add, hinr_zero, add_zero]; nth_rw 2 [hz_split]
  rw [inner_add_right, show ⟪fderiv ℝ (gradient g) (valleyPoint 0 y₀)
      (valleyInl X Y (valleyX z)), valleyInr X Y (valleyY z)⟫_ℝ = 0 by
    rw [← ContinuousLinearMap.coe_coe, hsymm _ _, ContinuousLinearMap.coe_coe, hinr_zero,
      inner_zero_right], add_zero, ← valleyPoint_valleyX_valleyY
    (fderiv ℝ (gradient g) (valleyPoint 0 y₀) (valleyInl X Y (valleyX z))), hfst,
    valleyInl_apply, inner_valleyPoint, inner_zero_right, add_zero, real_inner_comm]

/-- Asymptotic perturbed-loss expansion $f_\varepsilon(Z_\varepsilon) = \min g + \varepsilon f_2
+ o(\varepsilon)$ (`notes.tex`, Corollary 6.2, line 535 and Appendix D, lines 982--994). -/
theorem perturbedLoss_multiscaleApprox2_isLittleO {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    (fun ε : ℝ ↦ perturbedLoss g h ε (multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃) -
      (g 0 + ε * orderOneLossTerm g h z₀ z₁ t₁ t₂ t₃)) =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  let y₀ := valleyY (z₀ 0 0 t₃); let w₀ := valleyPoint (0 : X) y₀
  let w₁ := z₁ t₁ t₂ t₃; let w₂ := z₂ t₁ t₂ t₃
  have hz₀_eq : z₀ t₁ t₂ t₃ = w₀ := ValleySpace.ext (by simp [hx₀, w₀]) <|
    (valleyY_z₀_eq_of_isMultiscaleExpansion2 hg hh hV he hx₀ t₁ t₂ t₃).trans
      (valleyY_valleyPoint 0 y₀).symm
  let γ : ℝ → ValleySpace X Y := fun s ↦ w₀ + s • w₁ + (s ^ 2) • w₂; let φ : ℝ → ℝ := g ∘ γ
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hd_g := hg2.differentiable (by norm_num)
  have hd_grad := (hg2.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hγ_deriv (s : ℝ) : HasDerivAt γ (w₁ + (2 * s) • w₂) s :=
    (by simpa using ((hasDerivAt_id' s).smul_const w₁).const_add w₀ :
      HasDerivAt (fun r : ℝ ↦ w₀ + r • w₁) w₁ s).add
      (by simpa using ((hasDerivAt_id' s).pow 2).smul_const w₂)
  have hφ_deriv : deriv φ = fun s ↦ ⟪gradient g (γ s), w₁ + (2 * s) • w₂⟫_ℝ := funext fun s ↦ by
    simpa [φ, Function.comp_def, toDual_apply_apply, real_inner_comm] using
      ((hd_g (γ s)).hasGradientAt.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)).deriv
  have hgrad_w0 : gradient g w₀ = 0 := gradient_valleyPoint_zero_eq_zero' hd_g hV y₀
  have hd2_at0 : HasDerivAt (deriv φ) ⟪fderiv ℝ (gradient g) w₀ w₁, w₁⟫_ℝ 0 := by
    rw [hφ_deriv]
    have hl : HasDerivAt (fun s ↦ gradient g (γ s)) (fderiv ℝ (gradient g) w₀ w₁) 0 :=
      ((hd_grad (γ 0)).hasFDerivAt.comp_hasDerivAt 0 (hγ_deriv 0)).congr_deriv (by simp [γ])
    have hr : HasDerivAt (fun s : ℝ ↦ w₁ + (2 * s) • w₂) ((2 : ℝ) • w₂) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).smul_const w₂).const_add w₁).congr_deriv (by simp)
    exact (hl.inner ℝ hr).congr_deriv (by simp [γ, hgrad_w0])
  have hiter1 : iteratedDeriv 1 φ 0 = 0 := by rw [iteratedDeriv_one, hφ_deriv]; simp [γ, hgrad_w0]
  have hiter2 : iteratedDeriv 2 φ 0 = ⟪valleyX w₁, sharpHessianOp g w₀ (valleyX w₁)⟫_ℝ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2_at0.deriv]
    exact fderiv_gradient_valleyPoint_zero_inner_self hg2 hV y₀ w₁
  have hg_o : (fun ε : ℝ ↦ g (multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃) -
      (g 0 + ε * ((2⁻¹ : ℝ) * ⟪valleyX w₁, sharpHessianOp g w₀ (valleyX w₁)⟫_ℝ)))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    have hφ : ContDiff ℝ 2 φ := hg2.comp ((contDiff_const.add
      (contDiff_id.smul contDiff_const)).add ((contDiff_id.pow 2).smul contDiff_const))
    refine ((taylor_isLittleO_univ (x₀ := 0) (n := 2) hφ).comp_tendsto
      tendsto_sqrt_Ioi_zero').congr' ?_
      (by filter_upwards [self_mem_nhdsWithin] with ε hε using by simp [Real.sq_sqrt hε.le])
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Function.comp_apply, taylorWithinEval_succ, taylor_within_zero_eval,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, zero_add, mul_one, sub_zero, pow_one,
      iteratedDerivWithin_univ, hiter1, hiter2, φ, γ, Real.sq_sqrt hε.le, multiscaleApprox2_apply,
      hz₀_eq, w₀, w₁, w₂, y₀, zero_pow (by decide : 2 ≠ 0), zero_smul, smul_zero, add_zero]
    rw [apply_valleyPoint_zero_eq hV y₀]; norm_num; ring
  have hh_o : (fun ε : ℝ ↦ ε * (h (multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃) - h w₀))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    have hlim : Tendsto (fun ε ↦ multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃) (𝓝[>] 0) (𝓝 w₀) := by
      rw [← hz₀_eq]; simpa [multiscaleApprox2_apply, w₁, w₂] using
        (tendsto_const_nhds.add (tendsto_sqrt_Ioi_zero'.smul_const w₁)).add
          ((tendsto_id.mono_left nhdsWithin_le_nhds).smul_const w₂)
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [(tendsto_sub_nhds_zero_iff.mpr
      (hh.continuous.continuousAt.tendsto.comp hlim)).eventually (Metric.ball_mem_nhds 0 hc)]
      with ε hε
    rw [dist_zero_right] at hε; rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hε.le (norm_nonneg ε)).trans_eq (mul_comm _ _)
  refine (hg_o.add hh_o).congr' ?_ EventuallyEq.rfl
  filter_upwards with ε; simp only [perturbedLoss_apply, orderOneLossTerm_apply, w₀, w₁, y₀]; ring

private theorem orderOneLossTerm_sub_limit_eq {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η)
    (t₁ : ℕ) (t₂ t₃ : ℝ) :
    let y₀ := valleyY (z₀ 0 0 t₃); let C := criticalSubspace g η y₀
    let a₁ := C.orthogonalProjectionOnto (valleyX (z₁ 0 t₂ t₃))
    let S := sharpHessianOp g (valleyPoint 0 y₀)
    let w := Cᗮ.subtypeL (Cᗮ.orthogonalProjectionOnto (valleyX (z₁ t₁ t₂ t₃)))
    orderOneLossTerm g h z₀ z₁ t₁ t₂ t₃ - (h (valleyPoint 0 y₀) + ‖a₁‖ ^ 2 / η) =
      (2⁻¹ : ℝ) * ⟪w, S w⟫_ℝ := by
  intro y₀ C a₁ S w
  let u : X := C.subtypeL a₁
  have hSu : S u = (2 / η) • u := by
    rw [div_eq_inv_mul, mul_smul, ← (mem_criticalSubspace_iff g η y₀ u).mp a₁.2, smul_smul,
      inv_mul_cancel₀ hη.ne', one_smul]
  have hsplit := arbitraryCodim_x₁_split hg hh hV hη hsp he hx₀ hstable t₂ t₃
  dsimp only at hsplit
  have hx₁ : valleyX (z₁ t₁ t₂ t₃) = (-1 : ℝ) ^ t₁ • u + w :=
    (eq_subtypeL_orthogonalProjection_add_orthogonal C _).trans (by rw [hsplit.1 t₁]; rfl)
  have huw : ⟪u, w⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal a₁.2 (Submodule.coe_mem _)
  have hSw_u : ⟪w, S u⟫_ℝ = 0 := by
    rw [hSu, inner_smul_right, (real_inner_comm _ _).trans huw, mul_zero]
  have hSu_w : ⟪u, S w⟫_ℝ = 0 := by
    rw [← ContinuousLinearMap.coe_coe,
      ← isSymmetric_sharpHessianOp (hg.of_le (by norm_num)) (valleyPoint 0 y₀) u w,
      ContinuousLinearMap.coe_coe, real_inner_comm]; exact hSw_u
  have hquad : (2⁻¹ : ℝ) * ⟪valleyX (z₁ t₁ t₂ t₃), S (valleyX (z₁ t₁ t₂ t₃))⟫_ℝ =
      ‖a₁‖ ^ 2 / η + (2⁻¹ : ℝ) * ⟪w, S w⟫_ℝ := by
    rw [hx₁, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      hSu_w, hSw_u, hSu, inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖u‖ = ‖a₁‖ from Submodule.norm_coe a₁,
      show (-1 : ℝ) ^ t₁ * ((-1 : ℝ) ^ t₁ * (2 / η * ‖a₁‖ ^ 2)) = 2 / η * ‖a₁‖ ^ 2 from by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num]
    ring
  simp only [orderOneLossTerm_apply, y₀, S]; rw [hquad]; ring

/-- Fast-timescale convergence $f_2(t_1, t_2, t_3) \to h(0, y_0) + \|a_1\|^2 / \eta$ as
$t_1 \to +\infty$ (`notes.tex`, Corollary 6.2, line 539 and Appendix D, lines 995--998). -/
theorem tendsto_orderOneLossTerm {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) (t₂ t₃ : ℝ) :
    let y₀ := valleyY (z₀ 0 0 t₃); let C := criticalSubspace g η y₀
    let a₁ := C.orthogonalProjectionOnto (valleyX (z₁ 0 t₂ t₃))
    Tendsto (fun t₁ : ℕ ↦ orderOneLossTerm g h z₀ z₁ t₁ t₂ t₃) atTop
      (𝓝 (h (valleyPoint 0 y₀) + ‖a₁‖ ^ 2 / η)) := by
  intro y₀ C a₁; let S := sharpHessianOp g (valleyPoint 0 y₀)
  have hsplit := arbitraryCodim_x₁_split hg hh hV hη hsp he hx₀ hstable t₂ t₃
  dsimp only at hsplit
  rw [show (fun t₁ : ℕ ↦ orderOneLossTerm g h z₀ z₁ t₁ t₂ t₃) = fun t₁ ↦ (h (valleyPoint 0 y₀) +
      ‖a₁‖ ^ 2 / η) + (2⁻¹ : ℝ) * ⟪Cᗮ.subtypeL (Cᗮ.orthogonalProjectionOnto
        (valleyX (z₁ t₁ t₂ t₃))), S (Cᗮ.subtypeL (Cᗮ.orthogonalProjectionOnto
        (valleyX (z₁ t₁ t₂ t₃))))⟫_ℝ from funext fun t₁ ↦
    eq_add_of_sub_eq' (orderOneLossTerm_sub_limit_eq hg hh hV hη hsp he hx₀ hstable t₁ t₂ t₃)]
  simpa [Function.comp_def] using tendsto_const_nhds.add
    (((continuous_const (y := (2⁻¹ : ℝ)).mul (continuous_id.inner S.continuous)).tendsto 0).comp
      ((Cᗮ.subtypeL.continuous.tendsto 0).comp hsplit.2.1))

/-- Ergodic average of the fast-time limiting excess loss (`notes.tex`, line 543):
$\langle h(0, y_0) + \|a_1\|^2 / \eta \rangle_{t_2} = h(0, y_0) + \mathrm{Tr}(\Sigma) / \eta$. -/
theorem hasErgodicAverage_orderOneLossLimit {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (t₃ : ℝ) {SigmaBar : SymmetricFrobenius (criticalSubspace g η (valleyY (z₀ 0 0 t₃)))}
    (herg : HasErgodicAverage (fun s ↦ SymmetricFrobenius.rankOneSelf
      ((criticalSubspace g η (valleyY (z₀ 0 0 t₃))).orthogonalProjectionOnto
        (valleyX (z₁ 0 s t₃)))) SigmaBar) :
    let y₀ := valleyY (z₀ 0 0 t₃); let C := criticalSubspace g η y₀
    let a₁ := fun s ↦ C.orthogonalProjectionOnto (valleyX (z₁ 0 s t₃))
    let Sigmam := SymmetricFrobenius.conjCLM C.orthogonalProjectionOnto SigmaBar
    HasErgodicAverage (fun s ↦ h (valleyPoint 0 y₀) + ‖a₁ s‖ ^ 2 / η)
      (h (valleyPoint 0 y₀) + SymmetricFrobenius.traceCLM Sigmam / η) := by
  intro y₀ C a₁ Sigmam
  have hL := ContinuousLinearMap.hasErgodicAverage_comp (η⁻¹ • SymmetricFrobenius.traceCLM)
    (cont_rankOneSelf_a₁ he t₃).2 herg
  simp only [Function.comp_def, smul_apply, smul_eq_mul, SymmetricFrobenius.traceCLM_rankOneSelf,
    ← div_eq_inv_mul] at hL
  rw [SymmetricFrobenius.traceCLM_conjCLM_orthogonalProjection C SigmaBar]
  exact (hasErgodicAverage_const (h (valleyPoint 0 y₀))).add continuous_const
    ((continuous_norm.comp (cont_rankOneSelf_a₁ he t₃).1).pow 2 |>.div_const η) hL

private theorem cesaro_orderOneLossTerm_uniform_bound {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) (t₃ : ℝ) :
    let y₀ := valleyY (z₀ 0 0 t₃); let C := criticalSubspace g η y₀
    let a₁ := fun s ↦ C.orthogonalProjectionOnto (valleyX (z₁ 0 s t₃))
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ (t₁ : ℕ) {T₂ : ℝ}, 0 < T₂ →
      |(T₂⁻¹ * ∫ s in (0 : ℝ)..T₂, orderOneLossTerm g h z₀ z₁ t₁ s t₃) -
        (T₂⁻¹ * ∫ s in (0 : ℝ)..T₂, (h (valleyPoint 0 y₀) + ‖a₁ s‖ ^ 2 / η))| ≤ err t₁ := by
  intro y₀ C a₁; let S := sharpHessianOp g (valleyPoint 0 y₀)
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  obtain ⟨c, hc_nn, hc_sum, hc_bd⟩ :=
    exists_summable_bound_orthogonalProjection_ker_two_sub_orthogonal
      (sharpHessian g (valleyPoint 0 y₀)) hη
      (by rw [toCLM_sharpHessian_eq_sharpHessianOp hg2]; exact hsp t₃)
      (by rw [toCLM_sharpHessian_eq_sharpHessianOp hg2]
          exact ((mem_stableValley_iff g η _).mp (hstable 0 0 t₃)).2)
  obtain ⟨R, hR⟩ :=
    (isBounded_range_map (valleyFst X Y) (he.isBounded_t₂_z₁ 0 t₃)).exists_pos_norm_le
  refine ⟨fun t₁ ↦ (2⁻¹ : ℝ) * ‖S‖ * (c t₁ * R) ^ 2, ?_, fun t₁ {T₂} hT₂ ↦ ?_⟩
  · simpa using (tendsto_const_nhds.mul ((hc_sum.tendsto_atTop_zero.mul_const R).pow 2))
  · have hzx : Continuous (fun s ↦ valleyX (z₁ t₁ s t₃)) := by
      simpa [Function.comp_def, valleyFst_apply] using
        (valleyFst X Y).continuous.comp ((he.contDiff_z₁ t₁).continuous.comp
          (continuous_id.prodMk (continuous_const (y := t₃))))
    have hcont₁ : Continuous (fun s ↦ orderOneLossTerm g h z₀ z₁ t₁ s t₃) := by
      rw [show (fun s ↦ orderOneLossTerm g h z₀ z₁ t₁ s t₃) = fun s ↦ h (valleyPoint 0 y₀) +
          (2⁻¹ : ℝ) * ⟪valleyX (z₁ t₁ s t₃), S (valleyX (z₁ t₁ s t₃))⟫_ℝ from
        funext fun s ↦ orderOneLossTerm_apply g h z₀ z₁ t₁ s t₃]
      exact (continuous_const (y := h (valleyPoint 0 y₀))).add
        ((continuous_const (y := (2⁻¹ : ℝ))).mul (hzx.inner (S.continuous.comp hzx)))
    have hcont₂ : Continuous (fun s ↦ h (valleyPoint 0 y₀) + ‖a₁ s‖ ^ 2 / η) :=
      continuous_const.add
        ((continuous_norm.comp (cont_rankOneSelf_a₁ he t₃).1).pow 2 |>.div_const η)
    have hint : ∀ s, |orderOneLossTerm g h z₀ z₁ t₁ s t₃ -
        (h (valleyPoint 0 y₀) + ‖a₁ s‖ ^ 2 / η)| ≤ (2⁻¹ : ℝ) * ‖S‖ * (c t₁ * R) ^ 2 := fun s ↦ by
      rw [orderOneLossTerm_sub_limit_eq hg hh hV hη hsp he hx₀ hstable t₁ s t₃, abs_mul,
        abs_of_nonneg (by norm_num)]
      let w := Cᗮ.subtypeL (Cᗮ.orthogonalProjectionOnto (valleyX (z₁ t₁ s t₃)))
      have hw_le : ‖w‖ ≤ c t₁ * R := by
        have hC : C = LinearMap.ker (((2 : ℝ) • ContinuousLinearMap.id ℝ X -
            η • (sharpHessian g (valleyPoint 0 y₀)).toCLM : X →L[ℝ] X) : X →ₗ[ℝ] X) := by
          dsimp only [C]
          rw [criticalSubspace_def, ← toCLM_sharpHessian_eq_sharpHessianOp hg2]
        have hs' := hc_bd (fun k ↦ valleyX (z₁ k s t₃)) (fun k ↦ by
          simpa [toCLM_sharpHessian_eq_sharpHessianOp hg2] using
            order_half_sharp_eq hg hh hV he hx₀ k s t₃) t₁
        rw [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply] at hs'
        dsimp only [w]
        rw [Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply, hC]
        exact hs'.trans (mul_le_mul_of_nonneg_left
          (by simpa [valleyFst_apply] using hR.2 _ ⟨s, rfl⟩) (hc_nn t₁))
      have hsq : ‖w‖ * ‖S w‖ ≤ ‖S‖ * (c t₁ * R) ^ 2 := by
        calc ‖w‖ * ‖S w‖
            ≤ ‖w‖ * (‖S‖ * ‖w‖) := mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _)
          _ = ‖S‖ * ‖w‖ ^ 2 := by rw [mul_left_comm, ← sq]
          _ ≤ ‖S‖ * (c t₁ * R) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_le 2) (norm_nonneg S)
      rw [mul_assoc (2⁻¹ : ℝ)]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans hsq) (by norm_num)
    rw [← mul_sub, ← intervalIntegral.integral_sub (hcont₁.intervalIntegrable 0 T₂)
      (hcont₂.intervalIntegrable 0 T₂), abs_mul, abs_of_pos (inv_pos.mpr hT₂)]
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T₂)
      (f := fun s ↦ orderOneLossTerm g h z₀ z₁ t₁ s t₃ - (h (valleyPoint 0 y₀) + ‖a₁ s‖ ^ 2 / η))
      (fun s _ ↦ hint s)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT₂] at hni
    calc T₂⁻¹ * |∫ s in (0 : ℝ)..T₂, orderOneLossTerm g h z₀ z₁ t₁ s t₃ -
            (h (valleyPoint 0 y₀) + ‖a₁ s‖ ^ 2 / η)|
        ≤ T₂⁻¹ * ((2⁻¹ : ℝ) * ‖S‖ * (c t₁ * R) ^ 2 * T₂) :=
          mul_le_mul_of_nonneg_left hni (inv_nonneg.mpr hT₂.le)
      _ = (2⁻¹ : ℝ) * ‖S‖ * (c t₁ * R) ^ 2 := by rw [mul_comm _ T₂, inv_mul_cancel_left₀ hT₂.ne']

/-- Iterated Cesàro limit order $\lim_{t_1 \to \infty} \langle f_2 \rangle_{t_2} =
h(0, y_0) + \mathrm{Tr}(\Sigma) / \eta$ (`notes.tex`, line 545). -/
theorem tendsto_iterated_cesaro_orderOneLossTerm {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) (t₃ : ℝ)
    {SigmaBar : SymmetricFrobenius (criticalSubspace g η (valleyY (z₀ 0 0 t₃)))}
    (herg : HasErgodicAverage (fun s ↦ SymmetricFrobenius.rankOneSelf
      ((criticalSubspace g η (valleyY (z₀ 0 0 t₃))).orthogonalProjectionOnto
        (valleyX (z₁ 0 s t₃)))) SigmaBar) :
    let y₀ := valleyY (z₀ 0 0 t₃); let C := criticalSubspace g η y₀
    let Sigmam := SymmetricFrobenius.conjCLM C.orthogonalProjectionOnto SigmaBar
    ∀ δ > 0, ∀ᶠ t₁ : ℕ in atTop, ∀ᶠ T₂ : ℝ in atTop,
      dist (T₂⁻¹ * ∫ s in (0 : ℝ)..T₂, orderOneLossTerm g h z₀ z₁ t₁ s t₃)
        (h (valleyPoint 0 y₀) + SymmetricFrobenius.traceCLM Sigmam / η) < δ := by
  intro y₀ C Sigmam δ hδ
  let a₁ : ℝ → C := fun s ↦ C.orthogonalProjectionOnto (valleyX (z₁ 0 s t₃))
  obtain ⟨err, herr_lim, herr⟩ :=
    cesaro_orderOneLossTerm_uniform_bound hg hh hV hη hsp he hx₀ hstable t₃
  have hL : Tendsto
      (fun T₂ : ℝ ↦ T₂⁻¹ * ∫ s in (0 : ℝ)..T₂, (h (valleyPoint 0 y₀) + ‖a₁ s‖ ^ 2 / η))
      atTop (𝓝 (h (valleyPoint 0 y₀) + SymmetricFrobenius.traceCLM Sigmam / η)) := by
    simpa only [smul_eq_mul] using
      (hasErgodicAverage_iff _ _).mp (hasErgodicAverage_orderOneLossLimit he t₃ herg)
  filter_upwards [herr_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hδ))] with t₁ ht₁
  rw [dist_zero_right, Real.norm_eq_abs] at ht₁
  have h1 : err t₁ < δ / 2 := (le_abs_self _).trans_lt ht₁
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hL (δ / 2) (half_pos hδ)
  refine eventually_atTop.mpr ⟨max T₀ 1, fun T₂ hT₂ ↦ ?_⟩
  have hT₂_pos : 0 < T₂ := (lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)).trans_le hT₂
  have h2 := hT₀ T₂ ((le_max_left T₀ 1).trans hT₂)
  have h3 := herr t₁ hT₂_pos
  rw [Real.dist_eq] at h2 ⊢
  linarith [abs_sub_le (T₂⁻¹ * ∫ s in (0 : ℝ)..T₂, orderOneLossTerm g h z₀ z₁ t₁ s t₃)
    (T₂⁻¹ * ∫ s in (0 : ℝ)..T₂, (h (valleyPoint 0 y₀) + ‖a₁ s‖ ^ 2 / η))
    (h (valleyPoint 0 y₀) + SymmetricFrobenius.traceCLM Sigmam / η)]

/-- Fast-timescale convergence of the $t_2$-ergodic average $\langle f_2 \rangle_{t_2} \to
h(0, y_0) + \mathrm{Tr}(\Sigma) / \eta$ as $t_1 \to \infty$ (`notes.tex`, line 545). -/
theorem tendsto_ergodicAverage_orderOneLossTerm {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) (t₃ : ℝ)
    {SigmaBar : SymmetricFrobenius (criticalSubspace g η (valleyY (z₀ 0 0 t₃)))}
    (herg : HasErgodicAverage (fun s ↦ SymmetricFrobenius.rankOneSelf
      ((criticalSubspace g η (valleyY (z₀ 0 0 t₃))).orthogonalProjectionOnto
        (valleyX (z₁ 0 s t₃)))) SigmaBar)
    {avg : ℕ → ℝ}
    (havg : ∀ᶠ t₁ : ℕ in atTop,
      HasErgodicAverage (fun s ↦ orderOneLossTerm g h z₀ z₁ t₁ s t₃) (avg t₁)) :
    let y₀ := valleyY (z₀ 0 0 t₃); let C := criticalSubspace g η y₀
    let Sigmam := SymmetricFrobenius.conjCLM C.orthogonalProjectionOnto SigmaBar
    Tendsto avg atTop
      (𝓝 (h (valleyPoint 0 y₀) + SymmetricFrobenius.traceCLM Sigmam / η)) := by
  intro y₀ C Sigmam
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (havg.and
    (tendsto_iterated_cesaro_orderOneLossTerm hg hh hV hη hsp he hx₀ hstable t₃ herg
      (δ / 2) (half_pos hδ)))
  refine ⟨N, fun t₁ ht₁ ↦ ?_⟩
  obtain ⟨ht₁_erg, ht₁_ces⟩ := hN t₁ ht₁
  have hlim : ∀ᶠ T₂ : ℝ in atTop,
      dist (T₂⁻¹ * ∫ s in (0 : ℝ)..T₂, orderOneLossTerm g h z₀ z₁ t₁ s t₃)
        (h (valleyPoint 0 y₀) + SymmetricFrobenius.traceCLM Sigmam / η) ≤ δ / 2 ∧
      dist (T₂⁻¹ * ∫ s in (0 : ℝ)..T₂, orderOneLossTerm g h z₀ z₁ t₁ s t₃) (avg t₁) < δ / 2 :=
    (ht₁_ces.mono fun _ h ↦ h.le).and (((hasErgodicAverage_iff _ _).mp ht₁_erg).eventually
      (Metric.ball_mem_nhds (avg t₁) (half_pos hδ)))
  obtain ⟨T₂, h₁, h₂⟩ := hlim.exists
  exact ((dist_triangle (avg t₁) (T₂⁻¹ * ∫ s in (0 : ℝ)..T₂, orderOneLossTerm g h z₀ z₁ t₁ s t₃)
    (h (valleyPoint 0 y₀) + SymmetricFrobenius.traceCLM Sigmam / η)).trans_lt
      (add_lt_add_of_lt_of_le (by rwa [dist_comm]) h₁)).trans_eq (add_halves δ)

/-- **Corollary 6.2** (`notes.tex:531-547`): $O(\varepsilon)$ expansion of the perturbed loss,
fast-time limit $f_2 \to h(0, y_0) + \|a_1\|^2 / \eta$, and both limit orders for the
$t_2$-ergodic average $\langle f_2 \rangle_{t_2} \to h(0, y_0) + \mathrm{Tr}(\Sigma) / \eta$. -/
theorem coro_general {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) :
    let y₀ := fun t₃ ↦ valleyY (z₀ 0 0 t₃); let C := fun t₃ ↦ criticalSubspace g η (y₀ t₃)
    let a₁ := fun t₂ t₃ ↦ (C t₃).orthogonalProjectionOnto (valleyX (z₁ 0 t₂ t₃))
    let f₂ := orderOneLossTerm g h z₀ z₁
    (∀ (t₁ : ℕ) (t₂ t₃ : ℝ), (fun ε : ℝ ↦
      perturbedLoss g h ε (multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃) - (g 0 + ε * f₂ t₁ t₂ t₃))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) ∧
      (∀ t₂ t₃ : ℝ, Tendsto (fun t₁ : ℕ ↦ f₂ t₁ t₂ t₃) atTop
        (𝓝 (h (valleyPoint 0 (y₀ t₃)) + ‖a₁ t₂ t₃‖ ^ 2 / η))) ∧
      (∀ (t₃ : ℝ) (SigmaBar : SymmetricFrobenius (C t₃)),
        HasErgodicAverage (fun s ↦ SymmetricFrobenius.rankOneSelf (a₁ s t₃)) SigmaBar →
        let Sigmam := SymmetricFrobenius.conjCLM (C t₃).orthogonalProjectionOnto SigmaBar
        HasErgodicAverage (fun s ↦ h (valleyPoint 0 (y₀ t₃)) + ‖a₁ s t₃‖ ^ 2 / η)
          (h (valleyPoint 0 (y₀ t₃)) + SymmetricFrobenius.traceCLM Sigmam / η) ∧
        (∀ δ > 0, ∀ᶠ t₁ : ℕ in atTop, ∀ᶠ T₂ : ℝ in atTop,
          dist (T₂⁻¹ * ∫ s in (0 : ℝ)..T₂, f₂ t₁ s t₃)
            (h (valleyPoint 0 (y₀ t₃)) + SymmetricFrobenius.traceCLM Sigmam / η) < δ) ∧
        (∀ avg : ℕ → ℝ, (∀ᶠ t₁ : ℕ in atTop, HasErgodicAverage (fun s ↦ f₂ t₁ s t₃) (avg t₁)) →
          Tendsto avg atTop
            (𝓝 (h (valleyPoint 0 (y₀ t₃)) + SymmetricFrobenius.traceCLM Sigmam / η)))) :=
  ⟨fun t₁ t₂ t₃ ↦ perturbedLoss_multiscaleApprox2_isLittleO hg hh hV he hx₀ t₁ t₂ t₃,
    fun t₂ t₃ ↦ tendsto_orderOneLossTerm hg hh hV hη hsp he hx₀ hstable t₂ t₃,
    fun t₃ _ herg ↦ ⟨hasErgodicAverage_orderOneLossLimit he t₃ herg,
      tendsto_iterated_cesaro_orderOneLossTerm hg hh hV hη hsp he hx₀ hstable t₃ herg,
      fun _ havg ↦ tendsto_ergodicAverage_orderOneLossTerm hg hh hV hη hsp he hx₀ hstable t₃
        herg havg⟩⟩

end CorollaryGeneralHilbert

end Papers.arxiv_2609_01034

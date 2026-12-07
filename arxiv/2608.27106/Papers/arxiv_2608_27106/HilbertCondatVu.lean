module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana-Elena Mirciu, Martin Benning, Elena
   Resmerita, "Primal-dual methods and acceleration for Morozov and equality constrained
   regularization", arXiv:2608.27106, https://arxiv.org/abs/2608.27106. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2608_27106.Defs

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Section 3: The Condat–Vũ Algorithm with Noisy Data in Hilbert Spaces

Formalization of Section 3 (lines 542–826 of the compiled manuscript) of `arXiv:2608.27106v1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the
subgradient-anchoring counterexample showing why literal `(A7)` must be anchored at
`K u† ∈ ∂H_f^*(v†)` (`(A7')`).
-/

public section

open Filter Finset Set Topology
open ContinuousLinearMap (adjoint adjoint_inner_left)
open TauCeti (fenchelConjugate subdifferential mem_subdifferential_iff mem_subdifferential_coe_iff)
open VariationalAnalysis (InGamma0 charIndicator proximalOp halfNormSq halfNormSq_apply
  fenchelConjugate_charIndicator supportFun_apply supportFun_zero_right le_supportFun)
open scoped InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2608_27106

/-! ### Metric potential `B` (Eq. (19), L565) and strict convexity -/
section MetricPotential
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Condat–Vũ metric potential `B(u, v) = (2τ)⁻¹ ‖u‖² + (2σ)⁻¹ ‖v‖² - ⟨v, K u⟩ - G(u)`. -/
@[expose]
noncomputable def condatVuB (K : X →L[ℝ] Y) (G : X → ℝ) (τ σ : ℝ) (w : X × Y) : ℝ :=
  (2 * τ)⁻¹ * ‖w.1‖ ^ 2 + (2 * σ)⁻¹ * ‖w.2‖ ^ 2 - ⟪w.2, K w.1⟫_ℝ - G w.1

theorem condatVuB_def (K : X →L[ℝ] Y) (G : X → ℝ) (τ σ : ℝ) (w : X × Y) : condatVuB K G τ σ w =
    (2 * τ)⁻¹ * ‖w.1‖ ^ 2 + (2 * σ)⁻¹ * ‖w.2‖ ^ 2 - ⟪w.2, K w.1⟫_ℝ - G w.1 := rfl

@[simp, grind =] theorem condatVuB_apply (K : X →L[ℝ] Y) (G : X → ℝ) (τ σ : ℝ) (u : X) (v : Y) :
    condatVuB K G τ σ (u, v) = (2 * τ)⁻¹ * ‖u‖ ^ 2 + (2 * σ)⁻¹ * ‖v‖ ^ 2 - ⟪v, K u⟫_ℝ - G u := rfl

/-- Explicit Fréchet derivative of `condatVuB K G τ σ` at `w : X × Y`. -/
theorem hasFDerivAt_condatVuB (K : X →L[ℝ] Y) {G : X → ℝ} {G' : X →L[ℝ] ℝ} {w : X × Y}
    (hG : HasFDerivAt G G' w.1) (τ σ : ℝ) : HasFDerivAt (condatVuB K G τ σ)
      ((τ⁻¹ • innerSL ℝ w.1).comp (ContinuousLinearMap.fst ℝ X Y) +
        (σ⁻¹ • innerSL ℝ w.2).comp (ContinuousLinearMap.snd ℝ X Y) -
        ((innerSL ℝ w.2).comp (K.comp (ContinuousLinearMap.fst ℝ X Y)) +
          (innerSL ℝ (K w.1)).comp (ContinuousLinearMap.snd ℝ X Y)) -
        G'.comp (ContinuousLinearMap.fst ℝ X Y)) w := by
  let π₁ := ContinuousLinearMap.fst ℝ X Y; let π₂ := ContinuousLinearMap.snd ℝ X Y
  have hfst := π₁.hasFDerivAt (x := w); have hsnd := π₂.hasFDerivAt (x := w)
  have h1 : HasFDerivAt (fun z : X × Y ↦ (2 * τ)⁻¹ * ‖z.1‖ ^ 2) ((τ⁻¹ • innerSL ℝ w.1).comp π₁) w :=
    (((hasFDerivAt_half_norm_sq w.1).const_mul τ⁻¹).comp w hfst).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp; ring)
  have h2 : HasFDerivAt (fun z : X × Y ↦ (2 * σ)⁻¹ * ‖z.2‖ ^ 2) ((σ⁻¹ • innerSL ℝ w.2).comp π₂) w :=
    (((hasFDerivAt_half_norm_sq w.2).const_mul σ⁻¹).comp w hsnd).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp; ring)
  have h3 : HasFDerivAt (fun z : X × Y ↦ ⟪z.2, K z.1⟫_ℝ)
      ((innerSL ℝ w.2).comp (K.comp π₁) + (innerSL ℝ (K w.1)).comp π₂) w := by
    have hin := hsnd.inner ℝ (K.hasFDerivAt.comp w hfst)
    rwa [show fderivInnerCLM ℝ (π₂ w, (⇑K ∘ ⇑π₁) w) ∘SL π₂.prod (K.comp π₁) = (innerSL ℝ w.2).comp
        (K.comp π₁) + (innerSL ℝ (K w.1)).comp π₂ from ContinuousLinearMap.ext fun _ ↦ by
      simp [add_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, real_inner_comm, π₁,
        π₂]] at hin
  exact ((h1.add h2).sub h3).sub (hG.comp w hfst)

/-- Exact Bregman divergence formula for `condatVuB K G τ σ`. -/
theorem bregmanDivergence_condatVuB (K : X →L[ℝ] Y) {G : X → ℝ} (hG : Differentiable ℝ G)
    (τ σ : ℝ) (w₁ w₂ : X × Y) : bregmanDivergence (condatVuB K G τ σ) w₁ w₂ =
      (2 * τ)⁻¹ * ‖w₁.1 - w₂.1‖ ^ 2 + (2 * σ)⁻¹ * ‖w₁.2 - w₂.2‖ ^ 2 +
        ⟪w₁.2 - w₂.2, K (w₂.1 - w₁.1)⟫_ℝ - bregmanDivergence G w₁.1 w₂.1 := by
  have hf : ∀ z : X × Y, ContinuousLinearMap.fst ℝ X Y z = z.1 := fun _ ↦ rfl
  have hs : ∀ z : X × Y, ContinuousLinearMap.snd ℝ X Y z = z.2 := fun _ ↦ rfl
  rw [(hasFDerivAt_condatVuB K (hG w₂.1).hasFDerivAt τ σ).bregmanDivergence_eq w₁,
    condatVuB_def, condatVuB_def, bregmanDivergence_def]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, hf, hs, smul_apply,
    innerSL_apply_apply, smul_eq_mul, map_sub]
  have h1 : ‖w₁.1 - w₂.1‖ ^ 2 = ‖w₁.1‖ ^ 2 - 2 * ⟪w₂.1, w₁.1 - w₂.1⟫_ℝ - ‖w₂.1‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm w₁.1]; ring
  have h2 : ‖w₁.2 - w₂.2‖ ^ 2 = ‖w₁.2‖ ^ 2 - 2 * ⟪w₂.2, w₁.2 - w₂.2⟫_ℝ - ‖w₂.2‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm w₁.2]; ring
  have h3 : ⟪w₁.2 - w₂.2, K w₂.1 - K w₁.1⟫_ℝ = -⟪w₁.2, K w₁.1⟫_ℝ + ⟪w₂.2, K w₂.1⟫_ℝ +
      ⟪w₂.2, K w₁.1 - K w₂.1⟫_ℝ + ⟪K w₂.1, w₁.2 - w₂.2⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm (K w₂.1) w₁.2, real_inner_comm (K w₂.1) w₂.2]; ring
  rw [h1, h2, h3]; simp only [inner_sub_right]; ring

/-- Coercivity lower bound Eq. (30) parameterized by `εbar > 0`. -/
theorem bregmanDivergence_condatVuB_ge_of_between (K : X →L[ℝ] Y) {G : X → ℝ} {L : ℝ}
    (hG : IsExpSmooth G 2 L) {τ σ εbar : ℝ} (hε : 0 < εbar) (w₁ w₂ : X × Y) :
    (τ⁻¹ - L - εbar * ‖K‖ ^ 2) * ‖w₁.1 - w₂.1‖ ^ 2 / 2 +
        (σ⁻¹ - εbar⁻¹) * ‖w₁.2 - w₂.2‖ ^ 2 / 2 ≤ bregmanDivergence (condatVuB K G τ σ) w₁ w₂ := by
  rw [bregmanDivergence_condatVuB K hG.2.1 τ σ w₁ w₂]
  have hG_le : bregmanDivergence G w₁.1 w₂.1 ≤ L / 2 * ‖w₁.1 - w₂.1‖ ^ 2 := by
    simpa using hG.bregmanDivergence_le w₁.1 w₂.1
  have hcs : -(‖w₁.2 - w₂.2‖ * (‖K‖ * ‖w₁.1 - w₂.1‖)) ≤ ⟪w₁.2 - w₂.2, K (w₂.1 - w₁.1)⟫_ℝ := by
    linarith [(abs_le.mp (abs_real_inner_le_norm (w₁.2 - w₂.2) (K (w₂.1 - w₁.1)))).1,
      mul_le_mul_of_nonneg_left ((K.le_opNorm (w₂.1 - w₁.1)).trans_eq (by rw [norm_sub_rev]))
        (norm_nonneg (w₁.2 - w₂.2))]
  have hdiv := div_nonneg (sq_nonneg (‖w₁.2 - w₂.2‖ - εbar * (‖K‖ * ‖w₁.1 - w₂.1‖)))
    (mul_pos two_pos hε).le
  rw [show (‖w₁.2 - w₂.2‖ - εbar * (‖K‖ * ‖w₁.1 - w₂.1‖)) ^ 2 / (2 * εbar) =
      εbar⁻¹ * ‖w₁.2 - w₂.2‖ ^ 2 / 2 + εbar * ‖K‖ ^ 2 * ‖w₁.1 - w₂.1‖ ^ 2 / 2 -
        ‖w₁.2 - w₂.2‖ * (‖K‖ * ‖w₁.1 - w₂.1‖) by field_simp [hε.ne']; ring] at hdiv
  linarith [show (2 * τ)⁻¹ * ‖w₁.1 - w₂.1‖ ^ 2 = τ⁻¹ * ‖w₁.1 - w₂.1‖ ^ 2 / 2 by ring,
    show (2 * σ)⁻¹ * ‖w₁.2 - w₂.2‖ ^ 2 = σ⁻¹ * ‖w₁.2 - w₂.2‖ ^ 2 / 2 by ring]

private lemma exists_coercive_pair_condatVuB (K : X →L[ℝ] Y) {G : X → ℝ} {L τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hG : IsExpSmooth G 2 L) (hstep : τ * (σ * ‖K‖ ^ 2 + L) < 1) :
    ∃ μ ν : ℝ, 0 < μ ∧ 0 < ν ∧ ν < σ⁻¹ ∧ ∀ w₁ w₂ : X × Y, μ * ‖w₁.1 - w₂.1‖ ^ 2 / 2 +
      ν * ‖w₁.2 - w₂.2‖ ^ 2 / 2 ≤ bregmanDivergence (condatVuB K G τ σ) w₁ w₂ := by
  by_cases hK : ‖K‖ = 0
  · refine ⟨τ⁻¹ - L, σ⁻¹ - (σ + 1)⁻¹, ?_, sub_pos.2 (inv_strictAnti₀ hσ (by linarith)),
      by linarith [inv_pos.2 (show (0 : ℝ) < σ + 1 by linarith)], fun w₁ w₂ ↦ ?_⟩
    · rw [inv_eq_one_div, sub_pos, lt_div_iff₀ hτ]; simp [hK] at hstep; linarith
    · have hb := bregmanDivergence_condatVuB_ge_of_between K hG (τ := τ) (σ := σ) (εbar := σ + 1)
        (by linarith) w₁ w₂
      simpa [hK] using hb
  · have hden : 0 < τ * ‖K‖ ^ 2 := mul_pos hτ (sq_pos_iff.2 hK)
    have hσ_lt : σ < (1 - L * τ) / (τ * ‖K‖ ^ 2) := (lt_div_iff₀ hden).2 (by linarith)
    set εbar := (σ + (1 - L * τ) / (τ * ‖K‖ ^ 2)) / 2
    have hε_gt : σ < εbar := by dsimp [εbar]; linarith
    have hε_pos : 0 < εbar := hσ.trans hε_gt
    refine ⟨τ⁻¹ - L - εbar * ‖K‖ ^ 2, σ⁻¹ - εbar⁻¹, ?_, sub_pos.2 (inv_strictAnti₀ hσ hε_gt),
      by linarith [inv_pos.2 hε_pos], fun w₁ w₂ ↦ bregmanDivergence_condatVuB_ge_of_between K hG
        hε_pos w₁ w₂⟩
    have h1 := (lt_div_iff₀ hden).1 (by dsimp [εbar]; linarith : εbar < (1 - L * τ) / (τ * ‖K‖ ^ 2))
    have h2 : εbar * ‖K‖ ^ 2 + L < τ⁻¹ := by rw [inv_eq_one_div, lt_div_iff₀ hτ]; linarith
    linarith

/-- Dual quadratic coercivity, nonnegativity, strict positivity, and joint (strict) convexity. -/
theorem exists_pos_norm_sq_le_bregmanDivergence_condatVuB (K : X →L[ℝ] Y) {G : X → ℝ}
    {L τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hG : IsExpSmooth G 2 L)
    (hstep : τ * (σ * ‖K‖ ^ 2 + L) < 1) : ∃ ν > 0, ν < σ⁻¹ ∧ ∀ w₁ w₂ : X × Y,
      ν * ‖w₁.2 - w₂.2‖ ^ 2 / 2 ≤ bregmanDivergence (condatVuB K G τ σ) w₁ w₂ :=
  let ⟨_, ν, _, hν, hν_lt, hle⟩ := exists_coercive_pair_condatVuB K hτ hσ hG hstep
  ⟨ν, hν, hν_lt, fun w₁ w₂ ↦ le_trans (le_add_of_nonneg_left (by positivity)) (hle w₁ w₂)⟩

theorem bregmanDivergence_condatVuB_nonneg (K : X →L[ℝ] Y) {G : X → ℝ} {L τ σ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ) (hG : IsExpSmooth G 2 L) (hstep : τ * (σ * ‖K‖ ^ 2 + L) < 1) (w₁ w₂ : X × Y) :
    0 ≤ bregmanDivergence (condatVuB K G τ σ) w₁ w₂ :=
  let ⟨_, _, _, hle⟩ := exists_pos_norm_sq_le_bregmanDivergence_condatVuB K hτ hσ hG hstep
  le_trans (by positivity) (hle w₁ w₂)

theorem bregmanDivergence_condatVuB_pos_of_norm_pos (K : X →L[ℝ] Y) {G : X → ℝ} {L τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hG : IsExpSmooth G 2 L) (hstep : τ * (σ * ‖K‖ ^ 2 + L) < 1)
    {w₁ w₂ : X × Y} (hw : 0 < ‖w₁ - w₂‖) : 0 < bregmanDivergence (condatVuB K G τ σ) w₁ w₂ := by
  obtain ⟨μ, ν, hμ, hν, -, hle⟩ := exists_coercive_pair_condatVuB K hτ hσ hG hstep
  have hne : w₁ ≠ w₂ := sub_ne_zero.1 (norm_pos_iff.1 hw)
  by_cases h1 : w₁.1 = w₂.1
  · exact lt_of_lt_of_le (by have := norm_sub_pos_iff.2 fun h2 ↦ hne (Prod.ext h1 h2); positivity)
      (hle w₁ w₂)
  · exact lt_of_lt_of_le (by have := norm_sub_pos_iff.2 h1; positivity) (hle w₁ w₂)

theorem convexOn_condatVuB (K : X →L[ℝ] Y) {G : X → ℝ} {L τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hG : IsExpSmooth G 2 L) (hstep : τ * (σ * ‖K‖ ^ 2 + L) < 1) :
    ConvexOn ℝ Set.univ (condatVuB K G τ σ) :=
  (convexOn_univ_iff_bregmanDivergence_nonneg fun w ↦
    (hasFDerivAt_condatVuB K (hG.2.1 w.1).hasFDerivAt τ σ).differentiableAt).2
    (bregmanDivergence_condatVuB_nonneg K hτ hσ hG hstep)

theorem strictConvexOn_condatVuB (K : X →L[ℝ] Y) {G : X → ℝ} {L τ σ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ) (hG : IsExpSmooth G 2 L) (hstep : τ * (σ * ‖K‖ ^ 2 + L) < 1) :
    StrictConvexOn ℝ Set.univ (condatVuB K G τ σ) :=
  (strictConvexOn_univ_iff_bregmanDivergence_pos fun w ↦
    (hasFDerivAt_condatVuB K (hG.2.1 w.1).hasFDerivAt τ σ).differentiableAt).2 fun _ _ hne ↦
    bregmanDivergence_condatVuB_pos_of_norm_pos K hτ hσ hG hstep (norm_sub_pos_iff.2 hne)
end MetricPotential

/-! ### Algorithm 1 (L580) and fixed-point inclusions -/
section Algorithm1
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- One step and iterate sequence of the Hilbert-space Condat–Vũ iteration (Algorithm 1). -/
@[expose]
noncomputable def condatVuStep (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (Hfs : Y → EReal)
    (τ σ : ℝ≥0) (w : X × Y) : X × Y :=
  let uNext := proximalOp R τ (w.1 - (τ : ℝ) • (adjoint K w.2 + gradient G w.1))
  (uNext, proximalOp (fenchelConjugate (innerₗ Y) Hfs) σ
    (w.2 + (σ : ℝ) • K ((2 : ℝ) • uNext - w.1)))

theorem condatVuStep_def (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (Hfs : Y → EReal)
    (τ σ : ℝ≥0) (w : X × Y) : condatVuStep K R G Hfs τ σ w =
      (proximalOp R τ (w.1 - (τ : ℝ) • (adjoint K w.2 + gradient G w.1)),
       proximalOp (fenchelConjugate (innerₗ Y) Hfs) σ (w.2 + (σ : ℝ) • K
         ((2 : ℝ) • proximalOp R τ (w.1 - (τ : ℝ) • (adjoint K w.2 + gradient G w.1)) - w.1))) :=
  rfl

/-- Iterate sequence `n ↦ (u^n, v^n)` generated by `n`-fold application of `condatVuStep` from
`w₀`. -/
@[expose]
noncomputable def condatVuSeq (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (Hfs : Y → EReal)
    (τ σ : ℝ≥0) (w₀ : X × Y) (n : ℕ) : X × Y := (condatVuStep K R G Hfs τ σ)^[n] w₀

@[simp] theorem condatVuSeq_zero (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (Hfs : Y → EReal)
    (τ σ : ℝ≥0) (w₀ : X × Y) : condatVuSeq K R G Hfs τ σ w₀ 0 = w₀ := rfl

theorem condatVuSeq_succ (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (Hfs : Y → EReal)
    (τ σ : ℝ≥0) (w₀ : X × Y) (k : ℕ) : condatVuSeq K R G Hfs τ σ w₀ (k + 1) =
      condatVuStep K R G Hfs τ σ (condatVuSeq K R G Hfs τ σ w₀ k) :=
  Function.iterate_succ_apply' _ k w₀

/-- Primal and dual optimality inclusions Eq. (20) for Algorithm 1. -/
theorem condatVuSeq_primal_mem_subdifferential {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {Hfs : Y → EReal} {τ σ : ℝ≥0} (hR : InGamma0 R) (hτ : 0 < τ) (w₀ : X × Y) (k : ℕ) :
    let w := condatVuSeq K R G Hfs τ σ w₀; (τ : ℝ)⁻¹ • ((w k).1 - (w (k + 1)).1) -
      adjoint K (w k).2 - gradient G (w k).1 ∈ subdifferential (innerₗ X) R (w (k + 1)).1 := by
  intro w
  have hp := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hR.isProperPotential
    hR.convex_epigraph hR.lowerSemicontinuous hτ
    ((w k).1 - (τ : ℝ) • (adjoint K (w k).2 + gradient G (w k).1))
  rw [← show (w (k + 1)).1 = proximalOp R τ ((w k).1 - (τ : ℝ) • (adjoint K (w k).2 +
      gradient G (w k).1)) by dsimp [w]; rw [condatVuSeq_succ, condatVuStep_def]] at hp
  rwa [show (τ : ℝ)⁻¹ • ((w k).1 - (τ : ℝ) • (adjoint K (w k).2 + gradient G (w k).1) -
      (w (k + 1)).1) = (τ : ℝ)⁻¹ • ((w k).1 - (w (k + 1)).1) - adjoint K (w k).2 -
      gradient G (w k).1 by rw [sub_right_comm, smul_sub, smul_smul,
        inv_mul_cancel₀ (NNReal.coe_pos.2 hτ).ne', one_smul]; abel] at hp

theorem condatVuSeq_dual_mem_subdifferential {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {Hfs : Y → EReal} {τ σ : ℝ≥0} (hHfs : InGamma0 Hfs) (hσ : 0 < σ) (w₀ : X × Y) (k : ℕ) :
    let w := condatVuSeq K R G Hfs τ σ w₀; K ((2 : ℝ) • (w (k + 1)).1 - (w k).1) +
      (σ : ℝ)⁻¹ • ((w k).2 - (w (k + 1)).2) ∈
      subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) Hfs) (w (k + 1)).2 := by
  intro w
  obtain ⟨hP, hC, hL⟩ := VariationalAnalysis.fenchelConjugate_innerₗ_regularity
    hHfs.isProperPotential hHfs.convex_epigraph hHfs.lowerSemicontinuous
  have hu : (w (k + 1)).1 = proximalOp R τ ((w k).1 - (τ : ℝ) • (adjoint K (w k).2 +
      gradient G (w k).1)) := by dsimp [w]; rw [condatVuSeq_succ, condatVuStep_def]
  have hp := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hP hC hL hσ
    ((w k).2 + (σ : ℝ) • K ((2 : ℝ) • (w (k + 1)).1 - (w k).1))
  rw [← show (w (k + 1)).2 = proximalOp (fenchelConjugate (innerₗ Y) Hfs) σ ((w k).2 + (σ : ℝ) •
      K ((2 : ℝ) • (w (k + 1)).1 - (w k).1)) by
    dsimp [w]; rw [condatVuSeq_succ, condatVuStep_def, ← hu]] at hp
  rwa [show (σ : ℝ)⁻¹ • ((w k).2 + (σ : ℝ) • K ((2 : ℝ) • (w (k + 1)).1 - (w k).1) -
        (w (k + 1)).2) = K ((2 : ℝ) • (w (k + 1)).1 - (w k).1) + (σ : ℝ)⁻¹ • ((w k).2 -
      (w (k + 1)).2) by rw [add_sub_right_comm, add_comm ((w k).2 - _), smul_add, smul_smul,
        inv_mul_cancel₀ (NNReal.coe_pos.2 hσ).ne', one_smul]] at hp

/-- Every positive-index iterate `(u^k, v^k)` (`k ≥ 1`) lies in `dom R × dom H_{f^δ}^*`. -/
theorem condatVuSeq_apply_ne_top {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ} {Hfs : Y → EReal}
    {τ σ : ℝ≥0} (hR : InGamma0 R) (hHfs : InGamma0 Hfs) (hτ : 0 < τ) (hσ : 0 < σ) (w₀ : X × Y)
    {k : ℕ} (hk : 1 ≤ k) : let w := condatVuSeq K R G Hfs τ σ w₀;
    R (w k).1 ≠ ⊤ ∧ fenchelConjugate (innerₗ Y) Hfs (w k).2 ≠ ⊤ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  exact ⟨TauCeti.ne_top_of_mem_subdifferential (innerₗ X) (condatVuSeq_primal_mem_subdifferential hR
    hτ w₀ m), TauCeti.ne_top_of_mem_subdifferential (innerₗ Y)
    (condatVuSeq_dual_mem_subdifferential hHfs hσ w₀ m)⟩

/-- Componentwise Riesz gradient of `condatVuB K G τ σ` at `w : X × Y`. -/
@[expose]
noncomputable def condatVuGradB (K : X →L[ℝ] Y) (G : X → ℝ) (τ σ : ℝ) (w : X × Y) : X × Y :=
  (τ⁻¹ • w.1 - adjoint K w.2 - gradient G w.1, σ⁻¹ • w.2 - K w.1)

@[simp, grind =] theorem condatVuGradB_fst (K : X →L[ℝ] Y) (G : X → ℝ) (τ σ : ℝ) (w : X × Y) :
    (condatVuGradB K G τ σ w).1 = τ⁻¹ • w.1 - adjoint K w.2 - gradient G w.1 := rfl

@[simp, grind =] theorem condatVuGradB_snd (K : X →L[ℝ] Y) (G : X → ℝ) (τ σ : ℝ) (w : X × Y) :
    (condatVuGradB K G τ σ w).2 = σ⁻¹ • w.2 - K w.1 := rfl

theorem fderiv_condatVuB_apply (K : X →L[ℝ] Y) {G : X → ℝ} (hG : Differentiable ℝ G) (τ σ : ℝ)
    (w h : X × Y) : fderiv ℝ (condatVuB K G τ σ) w h =
      ⟪(condatVuGradB K G τ σ w).1, h.1⟫_ℝ + ⟪(condatVuGradB K G τ σ w).2, h.2⟫_ℝ := by
  have hf : ∀ z : X × Y, ContinuousLinearMap.fst ℝ X Y z = z.1 := fun _ ↦ rfl
  have hs : ∀ z : X × Y, ContinuousLinearMap.snd ℝ X Y z = z.2 := fun _ ↦ rfl
  rw [(hasFDerivAt_condatVuB K (hG w.1).hasFDerivAt τ σ).fderiv]
  simp only [condatVuGradB_fst, condatVuGradB_snd, sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, hf, hs, smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [inner_sub_left, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    adjoint_inner_left, show fderiv ℝ G w.1 h.1 = ⟪gradient G w.1, h.1⟫_ℝ by
      rw [gradient, InnerProductSpace.toDual_symm_apply]]; ring

/-- Fixed-point subdifferential inclusion Eq. (16) for Algorithm 1. -/
theorem condatVuSeq_fixedPoint_inclusion {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {Hfs : Y → EReal} {τ σ : ℝ≥0} (hR : InGamma0 R) (hHfs : InGamma0 Hfs) (hτ : 0 < τ)
    (hσ : 0 < σ) (w₀ : X × Y) (k : ℕ) : let w := condatVuSeq K R G Hfs τ σ w₀;
    let g1 := condatVuGradB K G (τ : ℝ) (σ : ℝ) (w (k + 1));
    let g0 := condatVuGradB K G (τ : ℝ) (σ : ℝ) (w k);
    -(gradient G (w (k + 1)).1 + adjoint K (w (k + 1)).2 + (g1.1 - g0.1)) ∈
        subdifferential (innerₗ X) R (w (k + 1)).1 ∧ -(-K (w (k + 1)).1 + (g1.2 - g0.2)) ∈
        subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) Hfs) (w (k + 1)).2 := by
  set w := condatVuSeq K R G Hfs τ σ w₀; set g1 := condatVuGradB K G (τ : ℝ) (σ : ℝ) (w (k + 1))
  set g0 := condatVuGradB K G (τ : ℝ) (σ : ℝ) (w k); refine ⟨?_, ?_⟩
  · have hp := condatVuSeq_primal_mem_subdifferential (K := K) (G := G) (Hfs := Hfs) (σ := σ)
      hR hτ w₀ k
    rwa [show -(gradient G (w (k + 1)).1 + adjoint K (w (k + 1)).2 + (g1.1 - g0.1)) =
        (τ : ℝ)⁻¹ • ((w k).1 - (w (k + 1)).1) - adjoint K (w k).2 - gradient G (w k).1 by
      simp only [g1, g0, condatVuGradB_fst]; rw [smul_sub]; abel]
  · have hd := condatVuSeq_dual_mem_subdifferential (K := K) (R := R) (G := G) (τ := τ)
      hHfs hσ w₀ k
    rwa [show -(-K (w (k + 1)).1 + (g1.2 - g0.2)) = K ((2 : ℝ) • (w (k + 1)).1 - (w k).1) +
        (σ : ℝ)⁻¹ • ((w k).2 - (w (k + 1)).2) by simp only [g1, g0, condatVuGradB_snd]; rw
      [two_smul, add_sub_assoc, map_add, map_sub, smul_sub]; abel]
end Algorithm1

/-! ### Stability assumptions `(A7)`, anchored `(A7')`, `(A8)`, and Remark 1 -/
section StabilityAssumptions
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Literal `(A7)` (L602–605): `∃ ζd ∈ ∂H_{f^δ}^*(v†), ∃ ζ ∈ ∂H_f^*(v†), ...`. -/
@[expose]
def SubdiffNoiseBound (Hf Hfs : Y → EReal) (vDag : Y) (v : ℕ → Y) (C δ : ℝ) : Prop :=
  0 < C ∧ ∃ ζd ∈ subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) Hfs) vDag,
    ∃ ζ ∈ subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) Hf) vDag,
      ∀ k : ℕ, ⟪ζd - ζ, vDag - v k⟫_ℝ ≤ C * δ * ‖vDag - v k‖

theorem subdiffNoiseBound_def (Hf Hfs : Y → EReal) (vDag : Y) (v : ℕ → Y) (C δ : ℝ) :
    SubdiffNoiseBound Hf Hfs vDag v C δ = (0 < C ∧ ∃ ζd ∈ subdifferential (innerₗ Y)
      (fenchelConjugate (innerₗ Y) Hfs) vDag, ∃ ζ ∈ subdifferential (innerₗ Y) (fenchelConjugate
        (innerₗ Y) Hf) vDag, ∀ k : ℕ, ⟪ζd - ζ, vDag - v k⟫_ℝ ≤ C * δ * ‖vDag - v k‖) := rfl

@[simp, grind =] theorem subdiffNoiseBound_iff {Hf Hfs : Y → EReal} {vDag : Y} {v : ℕ → Y}
    {C δ : ℝ} : SubdiffNoiseBound Hf Hfs vDag v C δ ↔ 0 < C ∧ ∃ ζd ∈ subdifferential (innerₗ Y)
      (fenchelConjugate (innerₗ Y) Hfs) vDag, ∃ ζ ∈ subdifferential (innerₗ Y) (fenchelConjugate
        (innerₗ Y) Hf) vDag, ∀ k : ℕ, ⟪ζd - ζ, vDag - v k⟫_ℝ ≤ C * δ * ‖vDag - v k‖ := Iff.rfl

/-- Dual-difference noise condition `(A8)` (L606–609): conjugate stability, with finiteness. -/
@[expose]
def DualDiffNoiseBound (Hf Hfs : Y → EReal) (vDag : Y) (v : ℕ → Y) (C δ : ℝ) : Prop :=
  0 < C ∧ fenchelConjugate (innerₗ Y) Hfs vDag ≠ ⊤ ∧ ∀ k : ℕ, 1 ≤ k →
    fenchelConjugate (innerₗ Y) Hf (v k) ≠ ⊤ ∧ (fenchelConjugate (innerₗ Y) Hfs vDag).toReal -
      (fenchelConjugate (innerₗ Y) Hfs (v k)).toReal + (fenchelConjugate (innerₗ Y) Hf
        (v k)).toReal - (fenchelConjugate (innerₗ Y) Hf vDag).toReal ≤ C * δ * ‖v k - vDag‖

theorem dualDiffNoiseBound_def (Hf Hfs : Y → EReal) (vDag : Y) (v : ℕ → Y) (C δ : ℝ) :
    DualDiffNoiseBound Hf Hfs vDag v C δ = (0 < C ∧ fenchelConjugate (innerₗ Y) Hfs vDag ≠ ⊤ ∧
      ∀ k : ℕ, 1 ≤ k → fenchelConjugate (innerₗ Y) Hf (v k) ≠ ⊤ ∧ (fenchelConjugate (innerₗ Y) Hfs
        vDag).toReal - (fenchelConjugate (innerₗ Y) Hfs (v k)).toReal + (fenchelConjugate
          (innerₗ Y) Hf (v k)).toReal - (fenchelConjugate (innerₗ Y) Hf vDag).toReal ≤
        C * δ * ‖v k - vDag‖) := rfl

@[simp, grind =] theorem dualDiffNoiseBound_iff {Hf Hfs : Y → EReal} {vDag : Y} {v : ℕ → Y}
    {C δ : ℝ} : DualDiffNoiseBound Hf Hfs vDag v C δ ↔ 0 < C ∧ fenchelConjugate (innerₗ Y) Hfs vDag
      ≠ ⊤ ∧ ∀ k : ℕ, 1 ≤ k → fenchelConjugate (innerₗ Y) Hf (v k) ≠ ⊤ ∧ (fenchelConjugate
        (innerₗ Y) Hfs vDag).toReal - (fenchelConjugate (innerₗ Y) Hfs (v k)).toReal +
        (fenchelConjugate (innerₗ Y) Hf (v k)).toReal - (fenchelConjugate (innerₗ Y) Hf
          vDag).toReal ≤ C * δ * ‖v k - vDag‖ := Iff.rfl

private lemma fenchelConjugate_exactDataFidelity (f v : Y) :
    fenchelConjugate (innerₗ Y) (exactDataFidelity f) v = ((⟪f, v⟫_ℝ : ℝ) : EReal) := by
  rw [exactDataFidelity_def, fenchelConjugate_charIndicator, supportFun_apply]
  exact le_antisymm (iSup₂_le fun z hz ↦ by rw [Set.mem_singleton_iff.1 hz, innerₗ_apply_apply])
    (by simp [innerₗ_apply_apply])

private lemma subdifferential_fenchelConjugate_exactDataFidelity (f v : Y) :
    subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) (exactDataFidelity f)) v = {f} := by
  ext ζ; rw [show fenchelConjugate (innerₗ Y) (exactDataFidelity f) = fun z ↦ ((⟪f, z⟫_ℝ : ℝ) :
      EReal) from funext (fenchelConjugate_exactDataFidelity f), mem_subdifferential_coe_iff,
    Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h z ↦ ?_⟩
  · have h1 := h (v + (ζ - f))
    simp only [innerₗ_apply_apply, add_sub_cancel_left, inner_add_right, inner_sub_left,
      inner_sub_right] at h1
    have hsq : ‖f - ζ‖ ^ 2 ≤ 0 := by rw [← real_inner_self_eq_norm_sq, inner_sub_left,
      inner_sub_right, inner_sub_right, real_inner_comm f ζ]; linarith
    exact (sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (f - ζ)]))).symm
  · subst h; rw [innerₗ_apply_apply, inner_sub_left, real_inner_comm z ζ, real_inner_comm v ζ]
    linarith

/-- Remark 1 (L615), part 2: specialization of `(A8)` to `i_{\{f\}}`. -/
theorem remark_particularCases_A8 (Hfs : Y → EReal) (f vDag : Y) (v : ℕ → Y) (C δ : ℝ) :
    DualDiffNoiseBound (exactDataFidelity f) Hfs vDag v C δ ↔ 0 < C ∧
      fenchelConjugate (innerₗ Y) Hfs vDag ≠ ⊤ ∧ ∀ k : ℕ, 1 ≤ k →
        (fenchelConjugate (innerₗ Y) Hfs vDag).toReal - (fenchelConjugate (innerₗ Y) Hfs
          (v k)).toReal + ⟪f, v k - vDag⟫_ℝ ≤ C * δ * ‖v k - vDag‖ := by
  simp only [dualDiffNoiseBound_iff, fenchelConjugate_exactDataFidelity, ne_eq, EReal.coe_ne_top,
    not_false_eq_true, EReal.toReal_coe, true_and, inner_sub_right]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ by constructor <;> intro h <;> linarith

section Anchored
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Anchored `(A7')`: pairs Eq. (8) (`K u† ∈ ∂H_f^*(v†)`) with stability at `K u†`. -/
@[expose]
def AnchoredSubdiffNoiseBound (K : X →L[ℝ] Y) (Hf Hfs : Y → EReal) (uDag : X) (vDag : Y)
    (v : ℕ → Y) (C δ : ℝ) : Prop :=
  0 < C ∧ K uDag ∈ subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) Hf) vDag ∧
    ∃ ζd ∈ subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) Hfs) vDag,
      ∀ k : ℕ, ⟪ζd - K uDag, vDag - v k⟫_ℝ ≤ C * δ * ‖vDag - v k‖

theorem anchoredSubdiffNoiseBound_def (K : X →L[ℝ] Y) (Hf Hfs : Y → EReal) (uDag : X) (vDag : Y)
    (v : ℕ → Y) (C δ : ℝ) : AnchoredSubdiffNoiseBound K Hf Hfs uDag vDag v C δ = (0 < C ∧ K uDag ∈
      subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) Hf) vDag ∧ ∃ ζd ∈ subdifferential
        (innerₗ Y) (fenchelConjugate (innerₗ Y) Hfs) vDag,
        ∀ k : ℕ, ⟪ζd - K uDag, vDag - v k⟫_ℝ ≤ C * δ * ‖vDag - v k‖) := rfl

@[simp, grind =] theorem anchoredSubdiffNoiseBound_iff {K : X →L[ℝ] Y} {Hf Hfs : Y → EReal}
    {uDag : X} {vDag : Y} {v : ℕ → Y} {C δ : ℝ} : AnchoredSubdiffNoiseBound K Hf Hfs uDag vDag v
      C δ ↔ 0 < C ∧ K uDag ∈ subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) Hf) vDag ∧
      ∃ ζd ∈ subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) Hfs) vDag,
        ∀ k : ℕ, ⟪ζd - K uDag, vDag - v k⟫_ℝ ≤ C * δ * ‖vDag - v k‖ := Iff.rfl

theorem AnchoredSubdiffNoiseBound.toSubdiffNoiseBound {K : X →L[ℝ] Y} {Hf Hfs : Y → EReal}
    {uDag : X} {vDag : Y} {v : ℕ → Y} {C δ : ℝ}
    (h : AnchoredSubdiffNoiseBound K Hf Hfs uDag vDag v C δ) :
    SubdiffNoiseBound Hf Hfs vDag v C δ :=
  ⟨h.1, let ⟨ζd, hζd, hb⟩ := h.2.2; ⟨ζd, hζd, K uDag, h.2.1, hb⟩⟩

/-- Remark 1 (L615), part 1: literal `(A7)` = `(A7')` for `i_{\{f\}}`. -/
theorem remark_particularCases_A7 (K : X →L[ℝ] Y) (Hfs : Y → EReal) {f : Y} {uDag : X}
    (hKu : K uDag = f) (vDag : Y) (v : ℕ → Y) (C δ : ℝ) :
    SubdiffNoiseBound (exactDataFidelity f) Hfs vDag v C δ ↔
      AnchoredSubdiffNoiseBound K (exactDataFidelity f) Hfs uDag vDag v C δ := by
  simp only [subdiffNoiseBound_iff, anchoredSubdiffNoiseBound_iff,
    subdifferential_fenchelConjugate_exactDataFidelity, Set.mem_singleton_iff, hKu]
  exact ⟨fun ⟨hC, ζd, hζd, ζ, hζ, hb⟩ ↦ ⟨hC, trivial, ζd, hζd, fun k ↦ hζ ▸ hb k⟩,
    fun ⟨hC, _, ζd, hζd, hb⟩ ↦ ⟨hC, ζd, hζd, f, rfl, hb⟩⟩
end Anchored
end StabilityAssumptions

/-! ### Auxiliary convex calculus & Schmidt telescoping helpers -/
section AuxiliaryHelpers

private lemma subdifferential_coe_eq_singleton_gradient {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {G : X → ℝ} (hG_diff : Differentiable ℝ G)
    (hG_conv : ConvexOn ℝ Set.univ G) (u : X) :
    subdifferential (innerₗ X) (fun z ↦ (G z : EReal)) u = {gradient G u} := by
  ext ξ; rw [Set.mem_singleton_iff]; refine ⟨fun hξ ↦ ?_, fun h ↦ ?_⟩
  · set d : X := ξ - gradient G u
    have hd_le : ∀ t : ℝ, 0 < t → ⟪ξ, d⟫_ℝ ≤ t⁻¹ * (G (u + t • d) - G u) := fun t ht ↦ by
      have h1 := (mem_subdifferential_coe_iff (innerₗ X) G).1 hξ (u + t • d)
      rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left, real_inner_comm] at h1
      rw [← div_eq_inv_mul, le_div_iff₀ ht]; linarith
    have hd_G : HasDerivAt (fun t : ℝ ↦ u + t • d) d (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add u
    have hf : HasFDerivAt G (fderiv ℝ G u) ((fun t : ℝ ↦ u + t • d) 0) := by
      simpa using (hG_diff u).hasFDerivAt
    have htend := (hf.comp_hasDerivAt (0 : ℝ) hd_G).tendsto_slope_zero_right
    simp only [Function.comp_apply, zero_add, smul_eq_mul, zero_smul, add_zero,
      show fderiv ℝ G u d = ⟪gradient G u, d⟫_ℝ by
        rw [gradient, InnerProductSpace.toDual_symm_apply]] at htend
    have hlim := ge_of_tendsto htend
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ hd_le t ht)
    have hsq : ‖ξ - gradient G u‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left]
      change ⟪ξ, d⟫_ℝ - ⟪gradient G u, d⟫_ℝ ≤ 0; linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (ξ - gradient G u)]))
  · subst h; rw [mem_subdifferential_coe_iff]; intro z
    have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
      (fun w _ ↦ (hG_diff w).hasFDerivAt.hasFDerivWithinAt)).1 hG_conv z (mem_univ _) u (mem_univ _)
    rwa [innerₗ_apply_apply, ← show fderiv ℝ G u (z - u) = ⟪z - u, gradient G u⟫_ℝ by
      rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]]

private lemma primal_source_decomp {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ} (hR : InGamma0 R)
    (hG_diff : Differentiable ℝ G) (hG_conv : ConvexOn ℝ Set.univ G) {uDag : X} {vDag : Y}
    (hSC : SourceCondition K R G uDag vDag) :
    -(adjoint K vDag + gradient G uDag) ∈ subdifferential (innerₗ X) R uDag := by
  obtain ⟨x₀, hx₀⟩ := hR.exists_ne_top
  have hG_in : InGamma0 (fun z ↦ (G z : EReal)) := ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0,
    EReal.coe_ne_top _⟩, continuous_coe_real_ereal.comp hG_diff.continuous |>.lowerSemicontinuous,
    by simpa using hG_conv.convex_epigraph⟩
  have hsum := TauCeti.subdifferential_innerₗ_add_eq hR.convex_epigraph hG_in.convex_epigraph
    hR.ne_bot hG_in.ne_bot ⟨x₀, hx₀, EReal.coe_ne_top _, G x₀ + 1,
      ((hG_diff.continuous.tendsto x₀).eventually (gt_mem_nhds (by linarith))).mono
        fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le⟩ uDag
  have hmem : -(adjoint K vDag) ∈ subdifferential (innerₗ X) R uDag +
      subdifferential (innerₗ X) (fun z ↦ (G z : EReal)) uDag := by
    change -(adjoint K vDag) ∈ subdifferential (innerₗ X) (R + fun z ↦ (G z : EReal)) uDag at hSC
    rwa [← hsum]
  obtain ⟨ξ, hξ, η, hη, heq⟩ := Set.mem_add.1 hmem
  rw [subdifferential_coe_eq_singleton_gradient hG_diff hG_conv uDag, Set.mem_singleton_iff] at hη
  subst hη; rwa [show ξ = -(adjoint K vDag + gradient G uDag) by
    rw [eq_neg_iff_add_eq_zero, add_left_comm, heq, add_neg_cancel]] at hξ

private lemma primal_bregman_le_symm {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {R : X → EReal} {G : X → ℝ} {L : ℝ}
    (hG : IsExpSmooth G 2 L) {u uDag ξR ξRDag gradDag : X}
    (hξR : ξR ∈ subdifferential (innerₗ X) R u)
    (hξRDag : ξRDag ∈ subdifferential (innerₗ X) R uDag)
    (hsum : ξRDag + gradient G uDag = gradDag) :
    bregmanDiv (innerₗ X) (fun z ↦ R z + (G z : EReal)) gradDag u uDag ≤
      symmBregmanDiv (innerₗ X) R ξR ξRDag u uDag +
        (bregmanDivergence G u uDag + bregmanDivergence G uDag u) := by
  have hadd : ∀ {x ξ η : X}, ξ ∈ subdifferential (innerₗ X) R x → η ∈ subdifferential (innerₗ X)
      (fun z ↦ (G z : EReal)) x → ξ + η ∈ subdifferential (innerₗ X) (fun z ↦ R z + (G z : EReal))
      x := fun hx hη ↦ by
    rw [mem_subdifferential_iff]
    refine ⟨EReal.add_ne_bot_iff.2 ⟨TauCeti.ne_bot_of_mem_subdifferential (innerₗ X) hx,
      EReal.coe_ne_bot _⟩, EReal.add_ne_top (TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hx)
      (EReal.coe_ne_top _), fun z ↦ ?_⟩
    rw [map_add (innerₗ X (z - _)), EReal.coe_add, add_add_add_comm]
    exact add_le_add (TauCeti.add_le_of_mem_subdifferential (innerₗ X) hx z)
      (TauCeti.add_le_of_mem_subdifferential (innerₗ X) hη z)
  have h1 := hadd hξR (hG.gradient_mem_subdifferential u)
  have h2 : gradDag ∈ subdifferential (innerₗ X) (fun z ↦ R z + (G z : EReal)) uDag := by
    simpa [hsum] using hadd hξRDag (hG.gradient_mem_subdifferential uDag)
  have hle := bregmanDiv_le_symmBregmanDiv (innerₗ X) h1 h2
  rw [← hsum, symmBregmanDiv_add_coe, show symmBregmanDiv (innerₗ X) (fun z ↦ (G z : EReal))
      (gradient G u) (gradient G uDag) u uDag = bregmanDivergence G u uDag +
      bregmanDivergence G uDag u by rw [symmBregmanDiv_def, bregmanDiv_innerₗ_gradient_eq,
        bregmanDiv_innerₗ_gradient_eq]] at hle
  rwa [hsum] at hle

private lemma sum_Icc_one_succ_eq_sum_range {α : Type*} [AddCommMonoid α] (g : ℕ → α) (n : ℕ) :
    ∑ k ∈ Finset.range n, g (k + 1) = ∑ k ∈ Finset.Icc 1 n, g k := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

private lemma sum_Icc_one_nat_cast (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]; push_cast; ring

private lemma schmidt_dual_bound {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ n → 0 ≤ a n)
    {C δ ν D0 : ℝ} (hC : 0 < C) (hδ : 0 ≤ δ) (hν : 0 < ν) (hD0 : 0 ≤ D0)
    (hineq : ∀ n, 1 ≤ n → a n ^ 2 ≤ (2 * C * δ / ν) * ∑ k ∈ Finset.Icc 1 n, a k + 2 / ν * D0)
    {n : ℕ} (hn : 1 ≤ n) :
    a n ≤ δ * (n : ℝ) * C / ν + Real.sqrt (2 * D0 / ν + (δ * (n : ℝ) * C / ν) ^ 2) ∧
      δ * (n : ℝ) * C / ν + Real.sqrt (2 * D0 / ν + (δ * (n : ℝ) * C / ν) ^ 2) ≤
        2 * δ * (n : ℝ) * C / ν + Real.sqrt (2 * D0 / ν) := by
  let lam : ℕ → ℝ := fun _ ↦ 2 * C * δ / ν; let S : ℕ → ℝ := fun _ ↦ 2 / ν * D0
  have hs := lemma_schmidt (lam := lam) (S := S) ha (fun _ _ ↦ by dsimp [lam]; positivity)
    (fun _ _ _ _ ↦ le_rfl) (fun k hk ↦ by
      have h1 := hineq k hk; simp only [lam, ← Finset.mul_sum] at *; linarith) n hn
  have hlam_eq : (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, lam k = δ * (n : ℝ) * C / ν := by
    simp only [lam, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  have hS_eq : S n = 2 * D0 / ν := by dsimp [S]; ring
  rw [hlam_eq, hS_eq] at hs
  refine ⟨hs, ?_⟩; have hb : 0 ≤ δ * (n : ℝ) * C / ν := by positivity
  have hsqrt : Real.sqrt (2 * D0 / ν + (δ * (n : ℝ) * C / ν) ^ 2) ≤
      Real.sqrt (2 * D0 / ν) + δ * (n : ℝ) * C / ν := Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * D0 / ν),
      mul_nonneg (Real.sqrt_nonneg (2 * D0 / ν)) hb]⟩
  linarith [show 2 * δ * (n : ℝ) * C / ν = δ * (n : ℝ) * C / ν + δ * (n : ℝ) * C / ν by ring]
end AuxiliaryHelpers

/-! ### Step 1–4 estimates, Theorem 3.1 (L631–637), and Remarks -/
section MainTheoremAndRemarks
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Step 1 (Eq. (28), L672): exact one-step symmetric-Bregman identity for Algorithm 1. -/
theorem condatVuSeq_bregman_identity {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {Hfs : Y → EReal} {L : ℝ} {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (hR : InGamma0 R)
    (hHfs : InGamma0 Hfs) (hG : IsExpSmooth G 2 L) {uDag : X} {vDag : Y}
    (hSC : SourceCondition K R G uDag vDag) (w₀ : X × Y) (ζd : Y) (k : ℕ) :
    let w := condatVuSeq K R G Hfs τ σ w₀; ∃ (ξR ξRDag : X) (ζd' : Y),
      ξR ∈ subdifferential (innerₗ X) R (w (k + 1)).1 ∧ ξRDag ∈ subdifferential (innerₗ X) R uDag ∧
      ζd' ∈ subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) Hfs) (w (k + 1)).2 ∧
      ξRDag + gradient G uDag = -(adjoint K vDag) ∧
      symmBregmanDiv (innerₗ X) R ξR ξRDag (w (k + 1)).1 uDag +
          (bregmanDivergence G (w (k + 1)).1 uDag + bregmanDivergence G uDag (w (k + 1)).1) +
          symmBregmanDiv (innerₗ Y) (fenchelConjugate (innerₗ Y) Hfs) ζd' ζd (w (k + 1)).2 vDag =
        ⟪ζd - K uDag, vDag - (w (k + 1)).2⟫_ℝ -
          bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) (w (k + 1)) -
          bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (w (k + 1)) (w k) +
          bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) (w k) := by
  intro w; set g1 := condatVuGradB K G (τ : ℝ) (σ : ℝ) (w (k + 1))
  set g0 := condatVuGradB K G (τ : ℝ) (σ : ℝ) (w k)
  set ξR := -(gradient G (w (k + 1)).1 + adjoint K (w (k + 1)).2 + (g1.1 - g0.1))
  set ξRDag := -(adjoint K vDag + gradient G uDag); set ζd' := -(-K (w (k + 1)).1 + (g1.2 - g0.2))
  obtain ⟨hξR, hζd'⟩ := condatVuSeq_fixedPoint_inclusion hR hHfs hτ hσ w₀ k
  refine ⟨ξR, ξRDag, ζd', hξR, primal_source_decomp hR hG.2.1 hG.2.2.1 hSC, hζd',
    by dsimp [ξRDag]; abel, ?_⟩
  rw [symmBregmanDiv_eq_pairing, symmBregmanDiv_eq_pairing, symmBregmanDiv_fderiv_eq,
    innerₗ_apply_apply, innerₗ_apply_apply, real_inner_comm (ξR - ξRDag),
    real_inner_comm (ζd' - ζd),
    show (fderiv ℝ G (w (k + 1)).1 - fderiv ℝ G uDag) ((w (k + 1)).1 - uDag) =
      ⟪gradient G (w (k + 1)).1 - gradient G uDag, (w (k + 1)).1 - uDag⟫_ℝ by
      simp only [sub_apply, gradient, InnerProductSpace.toDual_symm_apply, inner_sub_left]]
  let dB := fun z : X × Y ↦ hasFDerivAt_condatVuB K (hG.2.1 z.1).hasFDerivAt (τ : ℝ) (σ : ℝ)
  have hB3 := (dB (w (k + 1))).bregmanDivergence_three_point (dB (w k)) (uDag, vDag)
  rw [← (dB (w (k + 1))).fderiv, ← (dB (w k)).fderiv] at hB3
  have hB_diff : (fderiv ℝ (condatVuB K G (τ : ℝ) (σ : ℝ)) (w (k + 1)) - fderiv ℝ
        (condatVuB K G (τ : ℝ) (σ : ℝ)) (w k)) ((uDag, vDag) - w (k + 1)) =
      -(⟪g1.1 - g0.1, (w (k + 1)).1 - uDag⟫_ℝ + ⟪g1.2 - g0.2, (w (k + 1)).2 - vDag⟫_ℝ) := by
    rw [sub_apply, fderiv_condatVuB_apply K hG.2.1 _ _ (w (k + 1)),
      fderiv_condatVuB_apply K hG.2.1 _ _ (w k)]
    simp only [Prod.fst_sub, Prod.snd_sub, inner_sub_left, inner_sub_right]; ring
  have hK_cancel : ⟪adjoint K (vDag - (w (k + 1)).2), (w (k + 1)).1 - uDag⟫_ℝ +
      ⟪K ((w (k + 1)).1 - uDag), (w (k + 1)).2 - vDag⟫_ℝ = 0 := by
    rw [adjoint_inner_left, real_inner_comm (K ((w (k + 1)).1 - uDag)), ← inner_add_right,
      show (vDag - (w (k + 1)).2) + ((w (k + 1)).2 - vDag) = 0 by abel, inner_zero_right]
  have hP1 : ⟪ξR - ξRDag, (w (k + 1)).1 - uDag⟫_ℝ + ⟪gradient G (w (k + 1)).1 - gradient G uDag,
        (w (k + 1)).1 - uDag⟫_ℝ = ⟪adjoint K (vDag - (w (k + 1)).2), (w (k + 1)).1 - uDag⟫_ℝ -
      ⟪g1.1 - g0.1, (w (k + 1)).1 - uDag⟫_ℝ := by
    rw [← inner_sub_left, ← inner_add_left]; congr 1; dsimp [ξR, ξRDag]; rw [map_sub]; abel
  have hP2 : ⟪ζd' - ζd, (w (k + 1)).2 - vDag⟫_ℝ - ⟪ζd - K uDag, vDag - (w (k + 1)).2⟫_ℝ =
      ⟪K ((w (k + 1)).1 - uDag), (w (k + 1)).2 - vDag⟫_ℝ - ⟪g1.2 - g0.2, (w (k + 1)).2 - vDag⟫_ℝ :=
    by rw [sub_eq_add_neg, show -⟪ζd - K uDag, vDag - (w (k + 1)).2⟫_ℝ = ⟪ζd - K uDag,
        (w (k + 1)).2 - vDag⟫_ℝ by rw [← inner_neg_right, neg_sub], ← inner_add_left,
      ← inner_sub_left]; congr 1; dsimp [ζd']; rw [map_sub]; abel
  rw [hB_diff] at hB3; linarith [hB3, hP1, hP2, hK_cancel]

/-- Step 2a (Eq. (29), L691): telescoping Bregman potential bound for Algorithm 1. -/
theorem condatVuSeq_bregman_telescope {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {Hfs : Y → EReal} {L : ℝ} {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (hR : InGamma0 R)
    (hHfs : InGamma0 Hfs) (hG : IsExpSmooth G 2 L) (hstep : (τ : ℝ) * ((σ : ℝ) * ‖K‖ ^ 2 + L) < 1)
    {uDag : X} {vDag ζd : Y} (hSC : SourceCondition K R G uDag vDag)
    (hζd : ζd ∈ subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) Hfs) vDag) (w₀ : X × Y)
    (n : ℕ) : let w := condatVuSeq K R G Hfs τ σ w₀;
    bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) (w n) ≤
      ∑ k ∈ Finset.Icc 1 n, ⟪ζd - K uDag, vDag - (w k).2⟫_ℝ +
        bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀ := by
  intro w; set D := fun k ↦ bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) (w k)
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦
      show D (k + 1) - D k ≤ ⟪ζd - K uDag, vDag - (w (k + 1)).2⟫_ℝ by
    obtain ⟨ξR, ξRDag, ζd', hξR, hξRDag, hζd', _, hid⟩ :=
      condatVuSeq_bregman_identity hτ hσ hR hHfs hG hSC w₀ ζd k
    have hc := (convexOn_univ_iff_bregmanDivergence_nonneg hG.2.1).1 hG.2.2.1
    linarith [symmBregmanDiv_nonneg_of_mem_subdifferential (innerₗ X) hξR hξRDag,
      add_nonneg (hc (w (k + 1)).1 uDag) (hc uDag (w (k + 1)).1),
      symmBregmanDiv_nonneg_of_mem_subdifferential (innerₗ Y) hζd' hζd,
      bregmanDivergence_condatVuB_nonneg K (NNReal.coe_pos.2 hτ) (NNReal.coe_pos.2 hσ)
        hG hstep (w (k + 1)) (w k)]
  rw [Finset.sum_range_sub D n,
    sum_Icc_one_succ_eq_sum_range (fun k ↦ ⟪ζd - K uDag, vDag - (w k).2⟫_ℝ) n] at hsum
  linarith [show D 0 = bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀ from rfl]

/-- Step 2b (Eq. (31), L722): quadratic recursive bound on `‖v† - v^n‖ ^ 2`. -/
theorem condatVuSeq_dual_norm_sq_le {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {Hf Hfs : Y → EReal} {L : ℝ} {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (hR : InGamma0 R)
    (hHfs : InGamma0 Hfs) (hG : IsExpSmooth G 2 L) (hstep : (τ : ℝ) * ((σ : ℝ) * ‖K‖ ^ 2 + L) < 1)
    {uDag : X} {vDag : Y} {C δ ν : ℝ} (hν : 0 < ν) (hB_lb : ∀ w₁ w₂ : X × Y,
      ν * ‖w₁.2 - w₂.2‖ ^ 2 / 2 ≤ bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) w₁ w₂)
    (hSC : SourceCondition K R G uDag vDag) (w₀ : X × Y) (hA7' : AnchoredSubdiffNoiseBound K Hf
      Hfs uDag vDag (fun k ↦ (condatVuSeq K R G Hfs τ σ w₀ k).2) C δ) (n : ℕ) :
    let w := condatVuSeq K R G Hfs τ σ w₀; ‖vDag - (w n).2‖ ^ 2 ≤
      (2 * C * δ / ν) * ∑ k ∈ Finset.Icc 1 n, ‖vDag - (w k).2‖ +
        (2 / ν) * bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀ := by
  intro w; obtain ⟨_, _, ζd, hζd, hbound⟩ := hA7'
  have hsum_le : ∑ k ∈ Finset.Icc 1 n, ⟪ζd - K uDag, vDag - (w k).2⟫_ℝ ≤
      C * δ * ∑ k ∈ Finset.Icc 1 n, ‖vDag - (w k).2‖ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hbound k
  have hmul := mul_le_mul_of_nonneg_left ((hB_lb (uDag, vDag) (w n)).trans
    ((condatVuSeq_bregman_telescope hτ hσ hR hHfs hG hstep hSC hζd w₀ n).trans
      (add_le_add hsum_le le_rfl))) (show 0 ≤ 2 / ν by positivity)
  rw [show (2 / ν) * (ν * ‖vDag - (w n).2‖ ^ 2 / 2) = ‖vDag - (w n).2‖ ^ 2 by
    field_simp [hν.ne']] at hmul
  linarith [hmul, show (2 / ν) * (C * δ * ∑ k ∈ Finset.Icc 1 n, ‖vDag - (w k).2‖ +
      bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀) =
      (2 * C * δ / ν) * ∑ k ∈ Finset.Icc 1 n, ‖vDag - (w k).2‖ +
        (2 / ν) * bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀ by ring]

/-- Step 3 (Eq. (32), L740): explicit Schmidt bound on `‖v† - v^n‖` for `1 ≤ n`. -/
theorem condatVuSeq_dual_norm_le {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {Hf Hfs : Y → EReal} {L : ℝ} {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (hR : InGamma0 R)
    (hHfs : InGamma0 Hfs) (hG : IsExpSmooth G 2 L) (hstep : (τ : ℝ) * ((σ : ℝ) * ‖K‖ ^ 2 + L) < 1)
    {uDag : X} {vDag : Y} {C δ ν : ℝ} (hδ : 0 ≤ δ) (hν : 0 < ν) (hB_lb : ∀ w₁ w₂ : X × Y,
      ν * ‖w₁.2 - w₂.2‖ ^ 2 / 2 ≤ bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) w₁ w₂)
    (hSC : SourceCondition K R G uDag vDag) (w₀ : X × Y) (hA7' : AnchoredSubdiffNoiseBound K Hf
      Hfs uDag vDag (fun k ↦ (condatVuSeq K R G Hfs τ σ w₀ k).2) C δ) {n : ℕ} (hn : 1 ≤ n) :
    let w := condatVuSeq K R G Hfs τ σ w₀;
    let D0 := bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀;
    ‖vDag - (w n).2‖ ≤ δ * (n : ℝ) * C / ν + Real.sqrt (2 * D0 / ν + (δ * (n : ℝ) * C / ν) ^ 2) ∧
      δ * (n : ℝ) * C / ν + Real.sqrt (2 * D0 / ν + (δ * (n : ℝ) * C / ν) ^ 2) ≤
        2 * δ * (n : ℝ) * C / ν + Real.sqrt (2 * D0 / ν) :=
  schmidt_dual_bound (fun _ _ ↦ norm_nonneg _) hA7'.1 hδ hν (bregmanDivergence_condatVuB_nonneg K
    (NNReal.coe_pos.2 hτ) (NNReal.coe_pos.2 hσ) hG hstep (uDag, vDag) w₀)
    (fun m _ ↦ condatVuSeq_dual_norm_sq_le hτ hσ hR hHfs hG hstep hν hB_lb hSC w₀ hA7' m) hn

private def ErgodicEstimate (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (Hfs gDual : Y → EReal)
    (τ σ : ℝ≥0) (w₀ : X × Y) (uDag : X) (vDag ζDual : Y) (C δ ν : ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄, 1 ≤ n → let w := condatVuSeq K R G Hfs τ σ w₀;
    let uBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1;
    let vBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).2;
    R uBar ≠ ⊤ ∧ (R uBar + (G uBar : EReal)) ≠ ⊤ ∧ gDual vBar ≠ ⊤ ∧
      bregmanDiv (innerₗ X) (fun z ↦ R z + (G z : EReal)) (-(adjoint K vDag)) uBar uDag +
        bregmanDiv (innerₗ Y) gDual ζDual vBar vDag ≤ (n : ℝ)⁻¹ * bregmanDivergence
          (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀ + C ^ 2 / ν * δ ^ 2 * ((n : ℝ) + 1) +
          C * δ * Real.sqrt (2 * bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ))
            (uDag, vDag) w₀ / ν)

private lemma condatVuSeq_ergodic_telescope_core {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {Hfs gDual : Y → EReal} {L : ℝ} {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (hR : InGamma0 R)
    (hHfs : InGamma0 Hfs) (hG : IsExpSmooth G 2 L) {uDag : X} {vDag ζDual : Y} {C δ ν : ℝ}
    (hC : 0 < C) (hδ : 0 ≤ δ) (hν : 0 < ν) (hB_lb : ∀ w₁ w₂ : X × Y,
      ν * ‖w₁.2 - w₂.2‖ ^ 2 / 2 ≤ bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) w₁ w₂)
    (hSC : SourceCondition K R G uDag vDag) (hg_bot : ∀ y, gDual y ≠ ⊥)
    (hg_conv : Convex ℝ {p : Y × ℝ | gDual p.1 ≤ (p.2 : EReal)})
    (hζDual : ζDual ∈ subdifferential (innerₗ Y) gDual vDag) (w₀ : X × Y)
    (hg_fin : ∀ k : ℕ, 1 ≤ k → gDual (condatVuSeq K R G Hfs τ σ w₀ k).2 ≠ ⊤)
    (hstep_div : ∀ k : ℕ, bregmanDiv (innerₗ X) (fun z ↦ R z + (G z : EReal))
        (-(adjoint K vDag)) (condatVuSeq K R G Hfs τ σ w₀ (k + 1)).1 uDag +
        bregmanDiv (innerₗ Y) gDual ζDual (condatVuSeq K R G Hfs τ σ w₀ (k + 1)).2 vDag ≤
        C * δ * ‖vDag - (condatVuSeq K R G Hfs τ σ w₀ (k + 1)).2‖ - (bregmanDivergence
          (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) (condatVuSeq K R G Hfs τ σ w₀ (k + 1)) -
          bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag)
            (condatVuSeq K R G Hfs τ σ w₀ k))) :
    ErgodicEstimate K R G Hfs gDual τ σ w₀ uDag vDag ζDual C δ ν := by
  intro n hn w uBar vBar
  set D := fun k ↦ bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) (w k)
  set D0 := D 0
  have hD_nonneg : ∀ k, 0 ≤ D k := fun k ↦ le_trans (by positivity) (hB_lb (uDag, vDag) (w k))
  have htel_div : ∀ m : ℕ, D m ≤ C * δ * ∑ k ∈ Finset.Icc 1 m, ‖vDag - (w k).2‖ + D0 := fun m ↦ by
    have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.range m) ↦
        show D (k + 1) - D k ≤ C * δ * ‖vDag - (w (k + 1)).2‖ by
      have ht := condatVuSeq_apply_ne_top (K := K) (G := G) hR hHfs hτ hσ w₀ (by omega : 1 ≤ k + 1)
      linarith [hstep_div k, bregmanDiv_nonneg_of_mem_subdifferential (innerₗ X) hSC
        (EReal.add_ne_top ht.1 (EReal.coe_ne_top _)),
        bregmanDiv_nonneg_of_mem_subdifferential (innerₗ Y) hζDual (hg_fin (k + 1) (by omega))]
    rw [Finset.sum_range_sub D m,
      sum_Icc_one_succ_eq_sum_range (fun k ↦ C * δ * ‖vDag - (w k).2‖) m, ← Finset.mul_sum] at hs
    linarith
  have hdual_sq : ∀ m : ℕ, 1 ≤ m → ‖vDag - (w m).2‖ ^ 2 ≤
      (2 * C * δ / ν) * ∑ k ∈ Finset.Icc 1 m, ‖vDag - (w k).2‖ + 2 / ν * D0 := fun m _ ↦ by
    have hmul := mul_le_mul_of_nonneg_left ((hB_lb (uDag, vDag) (w m)).trans (htel_div m))
      (show 0 ≤ 2 / ν by positivity)
    rw [show (2 / ν) * (ν * ‖vDag - (w m).2‖ ^ 2 / 2) = ‖vDag - (w m).2‖ ^ 2 by
      field_simp [hν.ne']] at hmul
    linarith [hmul, show (2 / ν) * (C * δ * ∑ k ∈ Finset.Icc 1 m, ‖vDag - (w k).2‖ + D0) =
      (2 * C * δ / ν) * ∑ k ∈ Finset.Icc 1 m, ‖vDag - (w k).2‖ + 2 / ν * D0 by ring]
  have hdual_bd : ∀ k : ℕ, 1 ≤ k → ‖vDag - (w k).2‖ ≤ 2 * δ * (k : ℝ) * C / ν +
      Real.sqrt (2 * D0 / ν) := fun k hk ↦ (schmidt_dual_bound (fun _ _ ↦ norm_nonneg _)
    hC hδ hν (hD_nonneg 0) hdual_sq hk).1.trans (schmidt_dual_bound (fun _ _ ↦ norm_nonneg _)
      hC hδ hν (hD_nonneg 0) hdual_sq hk).2
  have hsum_all := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦
    (hstep_div k).trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (hdual_bd (k + 1) (by omega))
      (by positivity)) _)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_range_sub D n,
    sum_Icc_one_succ_eq_sum_range (fun k ↦ bregmanDiv (innerₗ X) (fun z ↦ R z + (G z : EReal))
      (-(adjoint K vDag)) (w k).1 uDag) n, sum_Icc_one_succ_eq_sum_range (fun k ↦ bregmanDiv
      (innerₗ Y) gDual ζDual (w k).2 vDag) n, sum_Icc_one_succ_eq_sum_range (fun k ↦ C * δ *
      (2 * δ * (k : ℝ) * C / ν + Real.sqrt (2 * D0 / ν))) n, show ∑ k ∈ Finset.Icc 1 n, C * δ *
      (2 * δ * (k : ℝ) * C / ν + Real.sqrt (2 * D0 / ν)) = C ^ 2 / ν * δ ^ 2 * (n : ℝ) *
      ((n : ℝ) + 1) + (n : ℝ) * (C * δ * Real.sqrt (2 * D0 / ν)) by
      simp_rw [mul_add, Finset.sum_add_distrib, show ∀ k : ℕ, C * δ * (2 * δ * (k : ℝ) * C / ν) =
        (2 * C ^ 2 * δ ^ 2 / ν) * (k : ℝ) from fun _ ↦ by ring, ← Finset.mul_sum,
        sum_Icc_one_nat_cast, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp [hν.ne']] at hsum_all
  have hRG_in := hR.add_of_exists_ne_top hG.inGamma0
    (let ⟨x₀, hx₀⟩ := hR.exists_ne_top; ⟨x₀, hx₀, EReal.coe_ne_top _⟩)
  have hR_erg := bregmanDiv_ergodic_le (innerₗ X) hR.ne_bot hR.convex_epigraph hn (fun k hk ↦
    (condatVuSeq_apply_ne_top (K := K) (G := G) hR hHfs hτ hσ w₀ (Finset.mem_Icc.1 hk).1).1)
    (-(adjoint K vDag)) uDag
  have hRG_erg := bregmanDiv_ergodic_le (innerₗ X) hRG_in.ne_bot hRG_in.convex_epigraph hn
    (fun k hk ↦ EReal.add_ne_top (condatVuSeq_apply_ne_top (K := K) (G := G) hR hHfs hτ hσ w₀
      (Finset.mem_Icc.1 hk).1).1 (EReal.coe_ne_top _)) (-(adjoint K vDag)) uDag
  have hg_erg := bregmanDiv_ergodic_le (innerₗ Y) hg_bot hg_conv hn
    (fun k hk ↦ hg_fin k (Finset.mem_Icc.1 hk).1) ζDual vDag
  refine ⟨hR_erg.1, hRG_erg.1, hg_erg.1, ?_⟩; have hn_pos : (0 : ℝ) < n := by positivity
  have htail : C ^ 2 / ν * δ ^ 2 * (n : ℝ) * ((n : ℝ) + 1) + (n : ℝ) * (C * δ * Real.sqrt
      (2 * D0 / ν)) - (D n - D 0) ≤ C ^ 2 / ν * δ ^ 2 * (n : ℝ) * ((n : ℝ) + 1) + (n : ℝ) *
      (C * δ * Real.sqrt (2 * D0 / ν)) + D 0 := by linarith [hD_nonneg n]
  have hdiv_n := mul_le_mul_of_nonneg_left (hsum_all.trans htail) (inv_nonneg.2 hn_pos.le)
  have hj_sum := add_le_add hRG_erg.2 hg_erg.2; rw [← mul_add] at hj_sum
  exact hj_sum.trans (hdiv_n.trans_eq (by
    dsimp only [D0, D, w]; rw [condatVuSeq_zero]; field_simp [hn_pos.ne']; ring))

private theorem condatVuSeq_ergodic_core {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {Hfs : Y → EReal} {L : ℝ} {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (hR : InGamma0 R)
    (hHfs : InGamma0 Hfs) (hG : IsExpSmooth G 2 L) {uDag : X} {vDag : Y} {C δ ν : ℝ}
    (hC : 0 < C) (hδ : 0 ≤ δ) (hν : 0 < ν) (hB_lb : ∀ w₁ w₂ : X × Y,
      ν * ‖w₁.2 - w₂.2‖ ^ 2 / 2 ≤ bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) w₁ w₂)
    (hSC : SourceCondition K R G uDag vDag) (w₀ : X × Y) (ζd : Y)
    (hζd : ζd ∈ subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) Hfs) vDag)
    (hbound : ∀ k : ℕ, ⟪ζd - K uDag, vDag - (condatVuSeq K R G Hfs τ σ w₀ k).2⟫_ℝ ≤
      C * δ * ‖vDag - (condatVuSeq K R G Hfs τ σ w₀ k).2‖) :
    ErgodicEstimate K R G Hfs (fenchelConjugate (innerₗ Y) Hfs) τ σ w₀ uDag vDag ζd C δ ν := by
  obtain ⟨hP, hC_epi, _⟩ := VariationalAnalysis.fenchelConjugate_innerₗ_regularity
    hHfs.isProperPotential hHfs.convex_epigraph hHfs.lowerSemicontinuous
  refine condatVuSeq_ergodic_telescope_core hτ hσ hR hHfs hG hC hδ hν hB_lb hSC hP.ne_bot hC_epi
    hζd w₀ (fun k hk ↦ (condatVuSeq_apply_ne_top hR hHfs hτ hσ w₀ hk).2) fun k ↦ ?_
  obtain ⟨ξR, ξRDag, ζd', hξR, hξRDag, hζd', hsum_dag, hid⟩ :=
    condatVuSeq_bregman_identity hτ hσ hR hHfs hG hSC w₀ ζd k
  linarith [primal_bregman_le_symm hG hξR hξRDag hsum_dag,
    bregmanDiv_le_symmBregmanDiv (innerₗ Y) hζd' hζd, hbound (k + 1),
    le_trans (by positivity)
      (hB_lb (condatVuSeq K R G Hfs τ σ w₀ (k + 1)) (condatVuSeq K R G Hfs τ σ w₀ k))]

/-- **Main Theorem (Theorem 3.1, L631–637, Eq. (24))** under `(A1)`–`(A4)`,
`(A6)` (`SourceCondition`), anchored `(A7')`, and `τ * (σ * ‖K‖ ^ 2 + L) < 1`. -/
theorem condatVuSeq_ergodic_error_bound {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {Hf Hfs : Y → EReal} {L : ℝ} {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (hR : InGamma0 R)
    (hHfs : InGamma0 Hfs) (hG : IsExpSmooth G 2 L) (hstep : (τ : ℝ) * ((σ : ℝ) * ‖K‖ ^ 2 + L) < 1)
    {uDag : X} {vDag : Y} {C δ : ℝ} (hδ : 0 ≤ δ) (hSC : SourceCondition K R G uDag vDag)
    (w₀ : X × Y) (hA7' : AnchoredSubdiffNoiseBound K Hf Hfs uDag vDag
      (fun k ↦ (condatVuSeq K R G Hfs τ σ w₀ k).2) C δ) :
    ∃ ν > 0, (ν < (σ : ℝ)⁻¹) ∧
      ∃ ζd ∈ subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) Hfs) vDag,
        ∀ ⦃n : ℕ⦄, 1 ≤ n → let w := condatVuSeq K R G Hfs τ σ w₀;
          let uBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1;
          let vBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).2;
          R uBar ≠ ⊤ ∧ (R uBar + (G uBar : EReal)) ≠ ⊤ ∧
            fenchelConjugate (innerₗ Y) Hfs vBar ≠ ⊤ ∧
            bregmanDiv (innerₗ X) (fun z ↦ R z + (G z : EReal)) (-(adjoint K vDag)) uBar uDag +
              bregmanDiv (innerₗ Y) (fenchelConjugate (innerₗ Y) Hfs) ζd vBar vDag ≤ (n : ℝ)⁻¹ *
                bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀ +
                C ^ 2 / ν * δ ^ 2 * ((n : ℝ) + 1) + C * δ * Real.sqrt (2 *
                  bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀ / ν) := by
  obtain ⟨ν, hν, hν_lt, hB_lb⟩ := exists_pos_norm_sq_le_bregmanDivergence_condatVuB
    K (NNReal.coe_pos.2 hτ) (NNReal.coe_pos.2 hσ) hG hstep
  obtain ⟨hC, _, ζd, hζd, hbound⟩ := hA7'
  exact ⟨ν, hν, hν_lt, ζd, hζd, condatVuSeq_ergodic_core hτ hσ hR hHfs hG hC hδ hν hB_lb hSC w₀
    ζd hζd hbound⟩

/-- **Theorem 3.1** (literal `(A7)` for `H_f = i_{\{f\}}`, `K u† = f`): Remark 1 reduces literal
`(A7)` (`SubdiffNoiseBound`) to anchored `(A7')`. -/
theorem condatVuSeq_ergodic_error_bound_exactData {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {Hfs : Y → EReal} {L : ℝ} {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (hR : InGamma0 R)
    (hHfs : InGamma0 Hfs) (hG : IsExpSmooth G 2 L) (hstep : (τ : ℝ) * ((σ : ℝ) * ‖K‖ ^ 2 + L) < 1)
    {uDag : X} {vDag f : Y} {C δ : ℝ} (hKu : K uDag = f) (hδ : 0 ≤ δ)
    (hSC : SourceCondition K R G uDag vDag) (w₀ : X × Y)
    (hA7 : SubdiffNoiseBound (exactDataFidelity f) Hfs vDag
      (fun k ↦ (condatVuSeq K R G Hfs τ σ w₀ k).2) C δ) :
    ∃ ν > 0, (ν < (σ : ℝ)⁻¹) ∧
      ∃ ζd ∈ subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) Hfs) vDag,
        ∀ ⦃n : ℕ⦄, 1 ≤ n →
          let uBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (condatVuSeq K R G Hfs τ σ w₀ k).1
          let vBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (condatVuSeq K R G Hfs τ σ w₀ k).2
          R uBar ≠ ⊤ ∧ (R uBar + (G uBar : EReal)) ≠ ⊤ ∧
            fenchelConjugate (innerₗ Y) Hfs vBar ≠ ⊤ ∧
            bregmanDiv (innerₗ X) (fun z ↦ R z + (G z : EReal)) (-(adjoint K vDag)) uBar uDag +
              bregmanDiv (innerₗ Y) (fenchelConjugate (innerₗ Y) Hfs) ζd vBar vDag ≤
              (n : ℝ)⁻¹ * bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀ +
                C ^ 2 / ν * δ ^ 2 * ((n : ℝ) + 1) + C * δ * Real.sqrt
                  (2 * bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀ / ν) :=
  condatVuSeq_ergodic_error_bound hτ hσ hR hHfs hG hstep hδ hSC w₀
    ((remark_particularCases_A7 K Hfs hKu vDag _ C δ).mp hA7)

/-- Derivation of `(A6)` (`SourceCondition`) and `K u† ∈ ∂H_f^*(v†)` from `(A5)`. -/
theorem sourceCondition_of_A5 {K : X →L[ℝ] Y} {Hf : Y → EReal} {R : X → EReal} {G : X → ℝ}
    {p L : ℝ} (hHf : InGamma0 Hf) (hR : InGamma0 R) (hG : IsExpSmooth G p L)
    (hA5 : ∃ uBar : X, Hf (K uBar) ≠ ⊤ ∧ R uBar ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ u in 𝓝 uBar, R u + (G u : EReal) ≤ (M : EReal))
    (hHf_cont : ∃ x₀ : X, Hf (K x₀) ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ y in 𝓝 (K x₀), Hf y ≤ (M : EReal))
    {uDag : X} (hopt : (0 : X) ∈ subdifferential (innerₗ X)
      (fun u ↦ Hf (K u) + (R u + (G u : EReal))) uDag) : ∃ vDag : Y,
      SourceCondition K R G uDag vDag ∧ K uDag ∈ subdifferential (innerₗ Y)
        (fenchelConjugate (innerₗ Y) Hf) vDag := by
  obtain ⟨ξ, hξ, hneg⟩ := exact_optimality_from_A5 K hHf hR hG hA5 hopt
  obtain ⟨x₀, hx₀_top, M, hM⟩ := hHf_cont
  have h0_in : InGamma0 (fun _ : X ↦ (0 : EReal)) := ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0,
    EReal.coe_ne_top _⟩, continuous_const.lowerSemicontinuous, fun _ hp _ hq a b ha hb _ ↦ by
      simp only [Set.mem_ofPred_eq, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hp hq ⊢
      exact EReal.coe_nonneg.2 (add_nonneg (mul_nonneg ha (EReal.coe_nonneg.1 hp))
        (mul_nonneg hb (EReal.coe_nonneg.1 hq)))⟩
  have hcomp := TauCeti.subdifferential_innerₗ_add_comp_eq K h0_in.convex_epigraph
    hHf.convex_epigraph h0_in.ne_bot hHf.ne_bot ⟨x₀, EReal.coe_ne_top _, hx₀_top, M, hM⟩ uDag
  have hξ_sum : ξ ∈ subdifferential (innerₗ X) (fun z ↦ (0 : EReal) + Hf (K z)) uDag := by
    simpa only [zero_add] using hξ
  rw [hcomp, Set.mem_add] at hξ_sum; obtain ⟨η₀, hη₀, _, ⟨vDag, hvDag, rfl⟩, hadd⟩ := hξ_sum
  have hη0_zero : η₀ = 0 := by
    have hle := (mem_subdifferential_coe_iff (innerₗ X) (fun _ : X ↦ (0 : ℝ))).1 hη₀ (uDag + η₀)
    rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at hle
    exact norm_le_zero_iff.1 (by nlinarith)
  rw [hη0_zero, zero_add] at hadd; subst hadd
  exact ⟨vDag, hneg, (mem_subdifferential_exact_iff_conjugate hHf K uDag vDag).1 hvDag⟩

/-- Variant of Theorem 3.1 deriving `(A6)` from `(A5)`. -/
theorem condatVuSeq_ergodic_error_bound_of_A5 {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {Hf Hfs : Y → EReal} {L : ℝ} {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (hHf : InGamma0 Hf)
    (hHfs : InGamma0 Hfs) (hR : InGamma0 R) (hG : IsExpSmooth G 2 L)
    (hstep : (τ : ℝ) * ((σ : ℝ) * ‖K‖ ^ 2 + L) < 1)
    (hA5 : ∃ uBar : X, Hf (K uBar) ≠ ⊤ ∧ R uBar ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ u in 𝓝 uBar, R u + (G u : EReal) ≤ (M : EReal))
    (hHf_cont : ∃ x₀ : X, Hf (K x₀) ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ y in 𝓝 (K x₀), Hf y ≤ (M : EReal))
    {uDag : X} (hopt : (0 : X) ∈ subdifferential (innerₗ X)
      (fun u ↦ Hf (K u) + (R u + (G u : EReal))) uDag) {C δ : ℝ} (hδ : 0 ≤ δ) (w₀ : X × Y)
    (hA7' : ∀ vDag : Y, SourceCondition K R G uDag vDag →
      K uDag ∈ subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) Hf) vDag →
      AnchoredSubdiffNoiseBound K Hf Hfs uDag vDag
        (fun k ↦ (condatVuSeq K R G Hfs τ σ w₀ k).2) C δ) :
    ∃ vDag : Y, ∃ ν > 0, (ν < (σ : ℝ)⁻¹) ∧
      ∃ ζd ∈ subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) Hfs) vDag,
        ∀ ⦃n : ℕ⦄, 1 ≤ n → let w := condatVuSeq K R G Hfs τ σ w₀;
          let uBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1;
          let vBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).2;
          R uBar ≠ ⊤ ∧ (R uBar + (G uBar : EReal)) ≠ ⊤ ∧
            fenchelConjugate (innerₗ Y) Hfs vBar ≠ ⊤ ∧
            bregmanDiv (innerₗ X) (fun z ↦ R z + (G z : EReal)) (-(adjoint K vDag)) uBar uDag +
              bregmanDiv (innerₗ Y) (fenchelConjugate (innerₗ Y) Hfs) ζd vBar vDag ≤ (n : ℝ)⁻¹ *
                bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀ +
                C ^ 2 / ν * δ ^ 2 * ((n : ℝ) + 1) + C * δ * Real.sqrt (2 *
                  bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀ / ν) :=
  let ⟨vDag, hSC, hvDag⟩ := sourceCondition_of_A5 hHf hR hG hA5 hHf_cont hopt
  ⟨vDag, condatVuSeq_ergodic_error_bound hτ hσ hR hHfs hG hstep hδ hSC w₀
    (hA7' vDag hSC hvDag)⟩

/-- Remark 2 (`δ = 0`, exact data): ergodic `O(1 / n)` convergence rate. -/
theorem condatVuSeq_ergodic_exact_bound {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {Hf : Y → EReal} {L : ℝ} {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (hR : InGamma0 R)
    (hHf : InGamma0 Hf) (hG : IsExpSmooth G 2 L) (hstep : (τ : ℝ) * ((σ : ℝ) * ‖K‖ ^ 2 + L) < 1)
    {uDag : X} {vDag : Y} (hSC : SourceCondition K R G uDag vDag)
    (hKu : K uDag ∈ subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) Hf) vDag)
    (w₀ : X × Y) : ∃ ν > 0, (ν < (σ : ℝ)⁻¹) ∧ ∀ ⦃n : ℕ⦄, 1 ≤ n →
      let w := condatVuSeq K R G Hf τ σ w₀;
      let uBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1;
      let vBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).2;
      R uBar ≠ ⊤ ∧ (R uBar + (G uBar : EReal)) ≠ ⊤ ∧ fenchelConjugate (innerₗ Y) Hf vBar ≠ ⊤ ∧
        bregmanDiv (innerₗ X) (fun z ↦ R z + (G z : EReal)) (-(adjoint K vDag)) uBar uDag +
          bregmanDiv (innerₗ Y) (fenchelConjugate (innerₗ Y) Hf) (K uDag) vBar vDag ≤
            (n : ℝ)⁻¹ * bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀ := by
  obtain ⟨ν, hν, hν_lt, hB_lb⟩ := exists_pos_norm_sq_le_bregmanDivergence_condatVuB
    K (NNReal.coe_pos.2 hτ) (NNReal.coe_pos.2 hσ) hG hstep
  refine ⟨ν, hν, hν_lt, fun n hn ↦ ?_⟩
  have hcore := condatVuSeq_ergodic_core hτ hσ hR hHf hG zero_lt_one le_rfl hν hB_lb hSC w₀
    (K uDag) hKu (fun _ ↦ by simp) hn
  exact ⟨hcore.1, hcore.2.1, hcore.2.2.1, by simpa using hcore.2.2.2⟩

/-- Remark 3 (L775, Eq. (34), L777): `n_δ = Nat.ceil (c / δ)` gives `O(δ)`. -/
theorem condatVuSeq_ergodic_stopping_rule {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {Hf : Y → EReal} (Hfs : ℝ → Y → EReal) {L : ℝ} {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hR : InGamma0 R) (hG : IsExpSmooth G 2 L) (hstep : (τ : ℝ) * ((σ : ℝ) * ‖K‖ ^ 2 + L) < 1)
    {uDag : X} {vDag : Y} {C : ℝ} (hC : 0 < C) (hSC : SourceCondition K R G uDag vDag)
    (w₀ : X × Y) (hHfs : ∀ δ, 0 < δ → InGamma0 (Hfs δ))
    (hA7' : ∀ δ, 0 < δ → AnchoredSubdiffNoiseBound K Hf (Hfs δ) uDag vDag
      (fun k ↦ (condatVuSeq K R G (Hfs δ) τ σ w₀ k).2) C δ) {c : ℝ} (hc : 0 < c) :
    ∃ ζd : ℝ → Y, (∀ δ, 0 < δ → ζd δ ∈ subdifferential (innerₗ Y)
        (fenchelConjugate (innerₗ Y) (Hfs δ)) vDag) ∧
      (fun δ : ℝ ↦ let n := Nat.ceil (c / δ); let w := condatVuSeq K R G (Hfs δ) τ σ w₀;
        let uBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1;
        let vBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).2;
        bregmanDiv (innerₗ X) (fun z ↦ R z + (G z : EReal)) (-(adjoint K vDag)) uBar uDag +
          bregmanDiv (innerₗ Y) (fenchelConjugate (innerₗ Y) (Hfs δ)) (ζd δ) vBar vDag) =O[𝓝[>]
        (0 : ℝ)] (fun δ : ℝ ↦ δ) := by
  classical
  obtain ⟨ν, hν, -, hB_lb⟩ := exists_pos_norm_sq_le_bregmanDivergence_condatVuB
    K (NNReal.coe_pos.2 hτ) (NNReal.coe_pos.2 hσ) hG hstep
  let ζd : ℝ → Y := fun δ ↦ if h : 0 < δ then (hA7' δ h).2.2.choose else 0
  have hζd : ∀ δ, 0 < δ → ζd δ ∈ subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y)
      (Hfs δ)) vDag := fun δ hδ ↦ by simpa [ζd, hδ] using (hA7' δ hδ).2.2.choose_spec.1
  set D0 := bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀
  refine ⟨ζd, hζd, Asymptotics.IsBigO.of_bound
    (D0 / c + C ^ 2 / ν * (c + 2) + C * Real.sqrt (2 * D0 / ν)) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with δ ⟨hδ_pos, hδ_le⟩
  set n : ℕ := Nat.ceil (c / δ)
  have hζ_eq : ζd δ = (hA7' δ hδ_pos).2.2.choose := by simp only [ζd, hδ_pos, ↓reduceDIte]
  have hcore := condatVuSeq_ergodic_core hτ hσ hR (hHfs δ hδ_pos) hG hC hδ_pos.le hν hB_lb hSC w₀
    (ζd δ) (hζd δ hδ_pos) (fun k ↦ hζ_eq ▸ (hA7' δ hδ_pos).2.2.choose_spec.2 k)
    (Nat.ceil_pos.2 (div_pos hc hδ_pos))
  have hnonneg := add_nonneg (bregmanDiv_nonneg_of_mem_subdifferential (innerₗ X) hSC hcore.2.1)
    (bregmanDiv_nonneg_of_mem_subdifferential (innerₗ Y) (hζd δ hδ_pos) hcore.2.2.1)
  have hn_lt : (n : ℝ) < c / δ + 1 := Nat.ceil_lt_add_one (div_pos hc hδ_pos).le
  have hinv_le : (n : ℝ)⁻¹ ≤ δ / c := by
    rw [← one_div, div_le_div_iff₀ (by positivity) hc]
    linarith [(div_le_iff₀ hδ_pos).1 (Nat.le_ceil (c / δ))]
  have ht1 : (n : ℝ)⁻¹ * D0 ≤ (D0 / c) * δ :=
    (mul_le_mul_of_nonneg_right hinv_le (le_trans (by positivity) (hB_lb _ _))).trans_eq (by ring)
  have ht2 : C ^ 2 / ν * δ ^ 2 * ((n : ℝ) + 1) ≤ (C ^ 2 / ν * (c + 2)) * δ := by
    have h1 : δ ^ 2 * ((n : ℝ) + 1) ≤ c * δ + 2 * δ ^ 2 := by
      calc δ ^ 2 * ((n : ℝ) + 1) ≤ δ ^ 2 * (c / δ + 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg δ)
        _ = c * δ + 2 * δ ^ 2 := by field_simp [hδ_pos.ne']
    nlinarith [show C ^ 2 / ν * δ ^ 2 * ((n : ℝ) + 1) = (C ^ 2 / ν) * (δ ^ 2 * ((n : ℝ) + 1)) by
      ring, mul_le_mul_of_nonneg_left (by nlinarith : δ ^ 2 * ((n : ℝ) + 1) ≤ (c + 2) * δ)
        (by positivity : 0 ≤ C ^ 2 / ν)]
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hδ_pos.le]
  linarith [hcore.2.2.2, ht1, ht2, show C * δ * Real.sqrt (2 * D0 / ν) =
    (C * Real.sqrt (2 * D0 / ν)) * δ by ring]

/-- Remark 4 (L784–796): under `(A8)` and Eq. (8), bounds `D_{R+G} + D_{H_f^*}` and equates it
with the Lagrangian primal–dual gap `L(ū^n, v†) - L(u†, v̄^n)`. -/
theorem condatVuSeq_ergodic_error_bound_of_A8 {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {Hf Hfs : Y → EReal} {L : ℝ} {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (hHf : InGamma0 Hf)
    (hHfs : InGamma0 Hfs) (hR : InGamma0 R) (hG : IsExpSmooth G 2 L)
    (hstep : (τ : ℝ) * ((σ : ℝ) * ‖K‖ ^ 2 + L) < 1) {uDag : X} {vDag : Y} {C δ : ℝ}
    (hδ : 0 ≤ δ) (hSC : SourceCondition K R G uDag vDag)
    (hKu : K uDag ∈ subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) Hf) vDag)
    (w₀ : X × Y) (hA8 : DualDiffNoiseBound Hf Hfs vDag (fun k ↦ (condatVuSeq K R G Hfs τ σ w₀
      k).2) C δ) : ∃ ν > 0, (ν < (σ : ℝ)⁻¹) ∧ ∀ ⦃n : ℕ⦄, 1 ≤ n →
      let w := condatVuSeq K R G Hfs τ σ w₀;
      let uBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1;
      let vBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).2;
      R uBar ≠ ⊤ ∧ (R uBar + (G uBar : EReal)) ≠ ⊤ ∧ fenchelConjugate (innerₗ Y) Hf vBar ≠ ⊤ ∧
        (lagrangian Hf R G K uBar vDag - lagrangian Hf R G K uDag vBar).toReal =
          bregmanDiv (innerₗ X) (fun z ↦ R z + (G z : EReal)) (-(adjoint K vDag)) uBar uDag +
            bregmanDiv (innerₗ Y) (fenchelConjugate (innerₗ Y) Hf) (K uDag) vBar vDag ∧
        bregmanDiv (innerₗ X) (fun z ↦ R z + (G z : EReal)) (-(adjoint K vDag)) uBar uDag +
          bregmanDiv (innerₗ Y) (fenchelConjugate (innerₗ Y) Hf) (K uDag) vBar vDag ≤ (n : ℝ)⁻¹ *
            bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀ + C ^ 2 / ν * δ ^ 2 *
            ((n : ℝ) + 1) + C * δ * Real.sqrt (2 * bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ))
              (uDag, vDag) w₀ / ν) := by
  obtain ⟨ν, hν, hν_lt, hB_lb⟩ := exists_pos_norm_sq_le_bregmanDivergence_condatVuB
    K (NNReal.coe_pos.2 hτ) (NNReal.coe_pos.2 hσ) hG hstep
  obtain ⟨hC, hHfs_dag_top, hA8_step⟩ := hA8
  obtain ⟨hP_f, hC_f, _⟩ := VariationalAnalysis.fenchelConjugate_innerₗ_regularity
    hHf.isProperPotential hHf.convex_epigraph hHf.lowerSemicontinuous
  have hcore := condatVuSeq_ergodic_telescope_core hτ hσ hR hHfs hG hC hδ hν hB_lb hSC hP_f.ne_bot
    hC_f hKu w₀ (fun k hk ↦ (hA8_step k hk).1) fun k ↦ by
    set w := condatVuSeq K R G Hfs τ σ w₀
    obtain ⟨ξR, ξRDag, ζd', hξR, hξRDag, hζd', hsum_dag, hid⟩ :=
      condatVuSeq_bregman_identity hτ hσ hR hHfs hG hSC w₀ (K uDag) k
    have h1 := primal_bregman_le_symm hG hξR hξRDag hsum_dag
    have hsub_ineq := bregmanDiv_nonneg_of_mem_subdifferential (innerₗ Y) hζd' hHfs_dag_top
    rw [bregmanDiv_def, innerₗ_apply_apply, real_inner_comm,
      show vDag - (w (k + 1)).2 = -((w (k + 1)).2 - vDag) by abel, inner_neg_right] at hsub_ineq
    have hA8_k := (hA8_step (k + 1) (by omega)).2; rw [norm_sub_rev] at hA8_k
    have hdual_lb : bregmanDiv (innerₗ Y) (fenchelConjugate (innerₗ Y) Hf) (K uDag)
          (w (k + 1)).2 vDag - C * δ * ‖vDag - (w (k + 1)).2‖ ≤ symmBregmanDiv (innerₗ Y)
          (fenchelConjugate (innerₗ Y) Hfs) ζd' (K uDag) (w (k + 1)).2 vDag := by
      rw [symmBregmanDiv_eq_pairing, innerₗ_apply_apply, real_inner_comm, inner_sub_left,
        bregmanDiv_def, innerₗ_apply_apply, real_inner_comm ((w (k + 1)).2 - vDag) (K uDag)]
      linarith
    have h5 : 0 ≤ bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (w (k + 1)) (w k) :=
      le_trans (by positivity) (hB_lb (w (k + 1)) (w k))
    rw [sub_self, inner_zero_left] at hid; linarith
  have hRD_top : R uDag ≠ ⊤ := fun hr ↦ by
    have htop := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hSC
    rw [hr, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at htop; exact htop rfl
  refine ⟨ν, hν, hν_lt, fun n hn ↦ ?_⟩
  obtain ⟨hR_bar, hRG_bar, hHf_bar, hbound⟩ := hcore hn
  exact ⟨hR_bar, hRG_bar, hHf_bar, lagrangian_gap_eq_bregmanDiv (H_f := Hf) (R := R) (G := G)
    (K := K) (hR.ne_bot _) hR_bar (hR.ne_bot _) hRD_top (hP_f.ne_bot _) hHf_bar (hP_f.ne_bot _)
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hKu), hbound⟩

omit [CompleteSpace Y] in
/-- Morozov ball remark (final remark of Section 3): for `H_{f^δ} = i_{closedBall f^δ δ}`,
`D_{H_{f^δ}^*}^{ζ^δ}(v, v†) = δ D_{‖·‖}^{η}(v, v†)` with `η = δ⁻¹ • (ζ^δ - f^δ) ∈ ∂‖·‖(v†)`. -/
theorem bregmanDiv_morozov_ball_conjugate {fd vDag : Y} {δ : ℝ} (hδ : 0 < δ) {ζd : Y}
    (hζd : ζd ∈ subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y)
      (charIndicator (Metric.closedBall fd δ))) vDag) :
    δ⁻¹ • (ζd - fd) ∈ subdifferential (innerₗ Y) (fun z : Y ↦ (‖z‖ : EReal)) vDag ∧
      ∀ v : Y, bregmanDiv (innerₗ Y) (fenchelConjugate (innerₗ Y)
          (charIndicator (Metric.closedBall fd δ))) ζd v vDag =
        δ * bregmanDiv (innerₗ Y) (fun z : Y ↦ (‖z‖ : EReal)) (δ⁻¹ • (ζd - fd)) v vDag := by
  have hfc : ∀ z : Y, fenchelConjugate (innerₗ Y) (charIndicator (Metric.closedBall fd δ)) z =
      ((⟪fd, z⟫_ℝ + δ * ‖z‖ : ℝ) : EReal) := fun z ↦ by
    rw [fenchelConjugate_charIndicator, supportFun_apply]
    refine le_antisymm (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.2 ?_) ?_
    · rw [innerₗ_apply_apply]
      have hdist : ‖x - fd‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hx
      calc ⟪x, z⟫_ℝ = ⟪fd, z⟫_ℝ + ⟪x - fd, z⟫_ℝ := by rw [← inner_add_left, add_sub_cancel]
        _ ≤ ⟪fd, z⟫_ℝ + ‖x - fd‖ * ‖z‖ := add_le_add le_rfl (real_inner_le_norm _ _)
        _ ≤ ⟪fd, z⟫_ℝ + δ * ‖z‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hdist (norm_nonneg _))
    · by_cases hz : z = 0
      · subst hz; simp only [inner_zero_right, norm_zero, mul_zero, add_zero]
        rw [← supportFun_apply, supportFun_zero_right (innerₗ Y)
          ⟨fd, Metric.mem_closedBall_self hδ.le⟩]; rfl
      · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
        have hmem : fd + (δ / ‖z‖) • z ∈ Metric.closedBall fd δ := by
          rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg
            (div_nonneg hδ.le (norm_nonneg _)), div_mul_cancel₀ _ hnz]
        have hs := le_supportFun (innerₗ Y) hmem z
        rw [innerₗ_apply_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          show (δ / ‖z‖) * ‖z‖ ^ 2 = δ * ‖z‖ by field_simp [hnz]] at hs
        simpa [supportFun_apply] using hs
  rw [show fenchelConjugate (innerₗ Y) (charIndicator (Metric.closedBall fd δ)) =
      fun z ↦ ((⟪fd, z⟫_ℝ + δ * ‖z‖ : ℝ) : EReal) from funext hfc] at hζd ⊢
  rw [mem_subdifferential_coe_iff] at hζd ⊢; refine ⟨fun z ↦ ?_, fun v ↦ ?_⟩
  · have h1 := hζd z; rw [innerₗ_apply_apply] at h1
    rw [innerₗ_apply_apply, inner_smul_right, inner_sub_right]
    have hmul : δ * (δ⁻¹ * (⟪z - vDag, ζd⟫_ℝ - ⟪z - vDag, fd⟫_ℝ)) =
        ⟪z - vDag, ζd⟫_ℝ - ⟪z - vDag, fd⟫_ℝ := by field_simp [hδ.ne']
    have hin : ⟪z - vDag, fd⟫_ℝ = ⟪fd, z⟫_ℝ - ⟪fd, vDag⟫_ℝ := by
      rw [real_inner_comm fd (z - vDag), inner_sub_right]
    exact le_of_mul_le_mul_left (by linarith :
      δ * (‖vDag‖ + δ⁻¹ * (⟪z - vDag, ζd⟫_ℝ - ⟪z - vDag, fd⟫_ℝ)) ≤ δ * ‖z‖) hδ
  · simp only [bregmanDiv_def, EReal.toReal_coe, innerₗ_apply_apply, inner_smul_right,
      inner_sub_right]
    rw [real_inner_comm fd (v - vDag), inner_sub_right]; field_simp [hδ.ne']; ring
end MainTheoremAndRemarks

/-! ### Counterexample: necessity of anchoring `(A7)` at `K u†` -/
section LiteralA7Counterexample

private lemma real_inner_eq_mul (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by
  rw [RCLike.inner_apply]; change b * a = a * b; exact mul_comm b a

private lemma proximalOp_halfNormSq_real (τ : ℝ≥0) (hτ : 0 < τ) (x : ℝ) :
    proximalOp (halfNormSq : ℝ → EReal) τ x = (1 + (τ : ℝ))⁻¹ * x := by
  have h_in := VariationalAnalysis.inGamma0_halfNormSq (E := ℝ); symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential h_in.isProperPotential
      h_in.convex_epigraph h_in.lowerSemicontinuous hτ,
    show (halfNormSq : ℝ → EReal) = fun z ↦ (((2 : ℝ)⁻¹ * ‖z‖ ^ 2 : ℝ) : EReal)
      from funext halfNormSq_apply, mem_subdifferential_coe_iff]
  intro z; rw [innerₗ_apply_apply, real_inner_eq_mul]
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  rw [show (τ : ℝ)⁻¹ * (x - (1 + (τ : ℝ))⁻¹ * x) = (1 + (τ : ℝ))⁻¹ * x by
    field_simp [(NNReal.coe_pos.2 hτ).ne', show (1 + (τ : ℝ)) ≠ 0 by positivity]; ring]
  nlinarith [sq_nonneg (z - (1 + (τ : ℝ))⁻¹ * x)]

private lemma proximalOp_coe_id_real (σ : ℝ≥0) (hσ : 0 < σ) (y : ℝ) :
    proximalOp (fun z : ℝ ↦ (z : EReal)) σ y = y - (σ : ℝ) := by
  have hconv : Convex ℝ {p : ℝ × ℝ | (p.1 : EReal) ≤ (p.2 : EReal)} :=
    fun p hp q hq a b ha hb _ ↦ by
      simp only [Set.mem_ofPred_eq, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢; nlinarith
  symm; rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩ hconv
    continuous_coe_real_ereal.lowerSemicontinuous hσ, mem_subdifferential_coe_iff]
  intro z; rw [innerₗ_apply_apply, real_inner_eq_mul, smul_eq_mul, sub_sub_cancel,
    inv_mul_cancel₀ (NNReal.coe_pos.2 hσ).ne']; linarith

/-- **Counterexample to literal `(A7)`**: under literal `(A7)` (`∃ ζ ∈ ∂H_f^*(v†)`) rather than
anchored `(A7')` (`ζ = K u† ∈ ∂H_f^*(v†)`), all hypotheses `(A1)`–`(A6)`, `‖f - f^δ‖ ≤ δ`,
`K u† ∈ ∂H_f^*(v†)`, and `τ(σ‖K‖^2 + L) < 1` hold on `X = Y = ℝ` with `δ = 0`, yet Theorem 3.1's
ergodic estimate (Eq. (24), L635) fails at `n = 2` (`1 / 288 > 0`) for every `ν > 0`. -/
theorem exists_counterexample_literal_A7_main_theo_part :
    ∃ (K : ℝ →L[ℝ] ℝ) (R : ℝ → EReal) (G : ℝ → ℝ) (Hf Hfs : ℝ → EReal)
      (f fd uDag vDag : ℝ) (w₀ : ℝ × ℝ) (τ σ : ℝ≥0) (L C δ : ℝ),
      0 < τ ∧ 0 < σ ∧ InGamma0 Hf ∧ InGamma0 Hfs ∧ InGamma0 R ∧ IsExpSmooth G 2 L ∧
        (τ : ℝ) * ((σ : ℝ) * ‖K‖ ^ 2 + L) < 1 ∧
        (∃ uBar : ℝ, Hf (K uBar) ≠ ⊤ ∧ R uBar ≠ ⊤ ∧
          ∃ M : ℝ, ∀ᶠ u in 𝓝 uBar, R u + (G u : EReal) ≤ (M : EReal)) ∧
        (0 : ℝ) ∈ subdifferential (innerₗ ℝ) (fun u ↦ Hf (K u) + (R u + (G u : EReal))) uDag ∧
        SourceCondition K R G uDag vDag ∧ ‖f - fd‖ ≤ δ ∧ 0 ≤ δ ∧
        K uDag ∈ subdifferential (innerₗ ℝ) (fenchelConjugate (innerₗ ℝ) Hf) vDag ∧
        SubdiffNoiseBound Hf Hfs vDag (fun k ↦ (condatVuSeq K R G Hfs τ σ w₀ k).2) C δ ∧
        ∀ ν > 0, ∀ ζd ∈ subdifferential (innerₗ ℝ) (fenchelConjugate (innerₗ ℝ) Hfs) vDag,
          let w := condatVuSeq K R G Hfs τ σ w₀;
          let uBar := (2 : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 2, (w k).1;
          let vBar := (2 : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 2, (w k).2;
          (2 : ℝ)⁻¹ * bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀ +
              C ^ 2 / ν * δ ^ 2 * ((2 : ℝ) + 1) + C * δ * Real.sqrt
                (2 * bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀ / ν) <
            bregmanDiv (innerₗ ℝ) (fun z ↦ R z + (G z : EReal)) (-(adjoint K vDag)) uBar uDag +
              bregmanDiv (innerₗ ℝ) (fenchelConjugate (innerₗ ℝ) Hfs) ζd vBar vDag := by
  let K := ContinuousLinearMap.id ℝ ℝ; let R : ℝ → EReal := halfNormSq
  let G : ℝ → ℝ := fun _ ↦ 0; let Hf : ℝ → EReal := charIndicator (Set.Icc (-1 : ℝ) 1)
  let Hfs : ℝ → EReal := exactDataFidelity (1 : ℝ); let τ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  let σ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  refine ⟨K, R, G, Hf, Hfs, 0, 0, 0, 0, (0, 0), τ, σ, 0, 1, 0, ?_⟩
  have hτ : 0 < τ := by change (0 : ℝ) < 1 / 2; norm_num
  have hσ : 0 < σ := by change (0 : ℝ) < 1 / 2; norm_num
  have hτv : (τ : ℝ) = 1 / 2 := rfl; have hσv : (σ : ℝ) = 1 / 2 := rfl
  have hR : InGamma0 R := VariationalAnalysis.inGamma0_halfNormSq
  have hstep : (τ : ℝ) * ((σ : ℝ) * ‖K‖ ^ 2 + 0) < 1 := by
    have hKn : ‖K‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp [K]
    change (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖K‖ ^ 2 + 0) < 1
    nlinarith [norm_nonneg K, hKn, sq_nonneg ‖K‖]
  have hA5 : ∃ uBar : ℝ, Hf (K uBar) ≠ ⊤ ∧ R uBar ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ u in 𝓝 uBar, R u + (G u : EReal) ≤ (M : EReal) :=
    ⟨0, by simp [Hf, K], VariationalAnalysis.halfNormSq_ne_top 0, 1,
      Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
          (by norm_num : (0 : ℝ) < 1)) fun u hu ↦ by
        simp only [R, G, halfNormSq_apply, Real.norm_eq_abs, sq_abs, EReal.coe_zero, add_zero,
          EReal.coe_le_coe_iff]; nlinarith [hu.1, hu.2]⟩
  have hopt :
      (0 : ℝ) ∈ subdifferential (innerₗ ℝ) (fun u ↦ Hf (K u) + (R u + (G u : EReal))) 0 := by
    rw [mem_subdifferential_iff]; refine ⟨by simp [Hf, K, R, G], by simp [Hf, K, R, G], fun u ↦ ?_⟩
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · simp only [K, ContinuousLinearMap.id_apply, Hf, VariationalAnalysis.charIndicator_of_mem hu,
        VariationalAnalysis.charIndicator_of_mem (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1),
        zero_add, R, halfNormSq_apply, G, EReal.coe_zero, add_zero, sub_zero, innerₗ_apply_apply,
        real_inner_eq_mul, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]; rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity
    · simp [K, Hf, VariationalAnalysis.charIndicator_of_notMem hu,
        EReal.top_add_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨hR.ne_bot u, EReal.coe_ne_bot _⟩)]
  have hSC : SourceCondition K R G 0 0 := by
    rw [sourceCondition_iff, ContinuousLinearMap.adjoint_id, map_zero, neg_zero,
      mem_subdifferential_iff]; refine ⟨by simp [R, G], by simp [R, G], fun u ↦ ?_⟩
    simp only [R, G, halfNormSq_apply, EReal.coe_zero, add_zero, sub_zero, innerₗ_apply_apply,
      real_inner_eq_mul, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]; rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity
  have hHf_conj_sub : ∀ ζ ∈ Set.Icc (-1 : ℝ) 1,
      ζ ∈ subdifferential (innerₗ ℝ) (fenchelConjugate (innerₗ ℝ) Hf) 0 := fun ζ hζ ↦ by
    rw [mem_subdifferential_iff, show fenchelConjugate (innerₗ ℝ) Hf 0 = 0 by
      dsimp only [Hf]; rw [fenchelConjugate_charIndicator,
        supportFun_zero_right (innerₗ ℝ) ⟨0, by norm_num⟩]]
    refine ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun z ↦ ?_⟩
    rw [zero_add, sub_zero, innerₗ_apply_apply, real_inner_eq_mul]; dsimp only [Hf]
    rw [fenchelConjugate_charIndicator]
    rcases le_or_gt 0 z with hz | hz
    · have hmul : z * ζ ≤ 1 * z := by nlinarith [hζ.1, hζ.2]
      have hsup := le_supportFun (innerₗ ℝ)
        (Set.right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)) z
      rw [innerₗ_apply_apply, real_inner_eq_mul] at hsup
      exact (EReal.coe_le_coe_iff.2 hmul).trans hsup
    · have hmul : z * ζ ≤ (-1) * z := by nlinarith [hζ.1, hζ.2]
      have hsup := le_supportFun (innerₗ ℝ)
        (Set.left_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)) z
      rw [innerₗ_apply_apply, real_inner_eq_mul] at hsup
      exact (EReal.coe_le_coe_iff.2 hmul).trans hsup
  have hHfs_conj : fenchelConjugate (innerₗ ℝ) Hfs = fun z : ℝ ↦ (z : EReal) := by
    ext z; simp [Hfs, fenchelConjugate_exactDataFidelity]
  have hHfs_sub : ∀ v, subdifferential (innerₗ ℝ) (fenchelConjugate (innerₗ ℝ) Hfs) v = {1} :=
    fun v ↦ by simp [Hfs, subdifferential_fenchelConjugate_exactDataFidelity]
  refine ⟨hτ, hσ, VariationalAnalysis.inGamma0_charIndicator_iff.2
      ⟨⟨0, by norm_num⟩, isClosed_Icc, convex_Icc _ _⟩,
    VariationalAnalysis.inGamma0_charIndicator_iff.2
      ⟨⟨1, Set.mem_singleton 1⟩, isClosed_singleton, convex_singleton _⟩,
    hR, isExpSmooth_zero 2, hstep, hA5, hopt, hSC, by simp, le_rfl,
    by simpa [K] using hHf_conj_sub 0 (by norm_num),
    ⟨zero_lt_one, 1, by rw [hHfs_sub]; exact Set.mem_singleton 1,
      1, hHf_conj_sub 1 (by norm_num), fun _ ↦ by simp⟩, ?_⟩
  intro ν _ ζd hζd; rw [hHfs_sub, Set.mem_singleton_iff] at hζd; subst hζd
  have hgrad0 : ∀ x : ℝ, gradient G x = 0 := fun x ↦ by simp [G, gradient]
  have hw1 : condatVuSeq K R G Hfs τ σ (0, 0) 1 = (0, -(1 / 2 : ℝ)) := by
    rw [condatVuSeq_succ, condatVuSeq_zero, condatVuStep_def, hHfs_conj,
      ContinuousLinearMap.adjoint_id]
    simp only [R, K, ContinuousLinearMap.id_apply, hgrad0, add_zero, sub_zero,
      proximalOp_halfNormSq_real τ hτ, mul_zero, proximalOp_coe_id_real σ hσ, smul_eq_mul, hσv]
    norm_num
  have hw2 : condatVuSeq K R G Hfs τ σ (0, 0) 2 = ((1 / 6 : ℝ), -(5 / 6 : ℝ)) := by
    rw [condatVuSeq_succ, hw1, condatVuStep_def, hHfs_conj, ContinuousLinearMap.adjoint_id]
    simp only [R, K, ContinuousLinearMap.id_apply, hgrad0, add_zero, smul_eq_mul,
      proximalOp_halfNormSq_real τ hτ, proximalOp_coe_id_real σ hσ, hτv, hσv]; ext <;> norm_num
  have hsum1 : ∑ k ∈ Finset.Icc 1 2, (condatVuSeq K R G Hfs τ σ (0, 0) k).1 = 1 / 6 := by
    rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton, hw1,
      hw2]; norm_num
  have hsum2 : ∑ k ∈ Finset.Icc 1 2, (condatVuSeq K R G Hfs τ σ (0, 0) k).2 = -(4 / 3 : ℝ) := by
    rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton, hw1,
      hw2]; norm_num
  simp only [bregmanDivergence_self, mul_zero, Real.sqrt_zero, add_zero, zero_div]
  rw [hsum1, hsum2, bregmanDiv_def, bregmanDiv_def, hHfs_conj]
  simp only [R, G, halfNormSq_apply, Real.norm_eq_abs, sq_abs, EReal.coe_zero, add_zero,
    EReal.toReal_coe, map_zero, neg_zero, innerₗ_apply_apply, sub_zero, smul_eq_mul]; norm_num
end LiteralA7Counterexample

end Papers.arxiv_2608_27106

end

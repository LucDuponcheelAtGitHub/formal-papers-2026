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

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Papers.arxiv_2608_27106.AcceleratedPDHG
public import Papers.arxiv_2608_27106.Defs
public import Papers.arxiv_2608_27106.HilbertCondatVu

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Section 5: Equality Constraint and Morozov Regularization in Hilbert Spaces

Formalization of Section 5 (compiled `.tex` lines 1166–1294) of `arXiv:2608.27106v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- **Equality constraint (`H_{f^δ} = i_{\{f^δ\}}`)**:
  `inGamma0_exactDataFidelity`, `fenchelConjugate_exactDataFidelity`,
  `subdifferential_fenchelConjugate_exactDataFidelity`,
  `anchoredSubdiffNoiseBound_exactDataFidelity`, `subdiffNoiseBound_exactDataFidelity`,
  `dualDiffNoiseBound_exactDataFidelity`, `noisyDualStability_exactDataFidelity`,
  `proximalOp_fenchelConjugate_exactDataFidelity`, `condatVuEqStep`, `condatVuEqSeq`,
  `condatVuEqStep_eq_condatVuStep`, `condatVuEqSeq_eq_condatVuSeq`,
  `accV_exactDataFidelity_succ`, `bregmanDiv_fenchelConjugate_exactDataFidelity`,
  `condatVuEqSeq_ergodic_error_bound`, `condatVuEqSeq_ergodic_stopping_rule`,
  `accPDHG_exactDataFidelity_asymp_bound`, `accPDHG_exactDataFidelity_stopping_rule_isBigO`.
- **Morozov regularization (`H_{f^δ} = i_{closedBall f^δ δ}`)**:
  `morozovDataFidelity`, `inGamma0_morozovDataFidelity`, `morozovDataFidelity_eq_erealIndicator`,
  `morozov_problem_equiv_composite`, `fenchelConjugate_morozovDataFidelity`,
  `subdifferential_fenchelConjugate_morozovDataFidelity_of_ne_zero`,
  `subdifferential_fenchelConjugate_morozovDataFidelity_zero`,
  `fd_mem_subdifferential_morozovDataFidelity_zero`,
  `fd_add_morozov_dir_mem_subdifferential_of_ne_zero`, `morozov_subdiff_noise_bound_forall`,
  `anchoredSubdiffNoiseBound_morozovDataFidelity`, `subdiffNoiseBound_morozovDataFidelity`,
  `dualDiffNoiseBound_morozovDataFidelity`, `noisyDualStability_morozovDataFidelity`,
  `max_sub_smul_eq_ite`, `proximalOp_fenchelConjugate_morozovDataFidelity`,
  `condatVuMorozovStep`, `condatVuMorozovSeq`, `condatVuMorozovStep_eq_condatVuStep`,
  `condatVuMorozovSeq_eq_condatVuSeq`, `accV_morozovDataFidelity_succ`,
  `condatVuMorozovSeq_ergodic_error_bound`, `condatVuMorozovSeq_ergodic_error_bound_of_A8`,
  `condatVuMorozovSeq_ergodic_stopping_rule`, `accPDHG_morozov_asymp_bound`,
  `accPDHG_morozov_stopping_rule_isBigO`.

## Source correspondence
- Subsection 5.1: Algorithm 3 (L1183), dual update `v^{k+1}` of accelerated PDHG,
  and verification of `(A7)`, `(A7')`, `(A8)`.
- Subsection 5.2: Eq. (12) (Morozov regularization), conjugate and subdifferential of
  `i_{closedBall f^δ δ}`, verification of `(A7)`, `(A7')`, `(A8)` with `C = 2`, Algorithm 4
  (L1261), and instantiated convergence/stopping-rule estimates.
-/

public section

namespace Papers.arxiv_2608_27106

open Filter Finset Set Topology
open ContinuousLinearMap (adjoint)
open TauCeti (fenchelConjugate subdifferential mem_subdifferential_iff
  mem_subdifferential_coe_iff)
open VariationalAnalysis (InGamma0 charIndicator proximalOp)
open scoped InnerProductSpace NNReal

/-! ### Subsection 5.1: Equality constraint (`H_{f^δ} = i_{\{f^δ\}}`) -/

section EqualityConstraint

section EqualityConvexity
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The singleton indicator `exactDataFidelity f = i_{\{f\}}` belongs to `Γ₀(Y)`. -/
theorem inGamma0_exactDataFidelity (f : Y) : InGamma0 (exactDataFidelity f) := by
  rw [exactDataFidelity_def, VariationalAnalysis.inGamma0_charIndicator_iff]
  exact ⟨Set.singleton_nonempty f, isClosed_singleton, convex_singleton f⟩

/-- The Fenchel conjugate of `exactDataFidelity fd` is `(⟪fd, z⟫_ℝ : EReal)`. -/
theorem fenchelConjugate_exactDataFidelity (fd z : Y) :
    fenchelConjugate (innerₗ Y) (exactDataFidelity fd) z = ((⟪fd, z⟫_ℝ : ℝ) : EReal) := by
  rw [exactDataFidelity_def, VariationalAnalysis.fenchelConjugate_charIndicator,
    VariationalAnalysis.supportFun_apply]
  exact le_antisymm
    (iSup₂_le fun w hw ↦ by rw [Set.mem_singleton_iff.1 hw, innerₗ_apply_apply])
    (by simp [innerₗ_apply_apply])

/-- The subdifferential of `(exactDataFidelity fd)^*` at any point is the singleton `{fd}`. -/
theorem subdifferential_fenchelConjugate_exactDataFidelity (fd z : Y) :
    subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) (exactDataFidelity fd)) z = {fd} := by
  ext ζ
  rw [show fenchelConjugate (innerₗ Y) (exactDataFidelity fd) =
      fun w ↦ ((⟪fd, w⟫_ℝ : ℝ) : EReal) from funext (fenchelConjugate_exactDataFidelity fd),
    mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h w ↦ ?_⟩
  · have h1 := h (z + (ζ - fd))
    simp only [innerₗ_apply_apply, add_sub_cancel_left, inner_add_right, inner_sub_left,
      inner_sub_right] at h1
    have hsq : ‖fd - ζ‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm fd ζ]
      linarith
    exact (sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (fd - ζ)]))).symm
  · subst h
    rw [innerₗ_apply_apply, inner_sub_left, real_inner_comm w ζ, real_inner_comm z ζ]
    linarith

/-- Verification of anchored subdifferential noise stability for equality constraints
(`C = 1`). -/
theorem anchoredSubdiffNoiseBound_exactDataFidelity {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (K : X →L[ℝ] Y) {f fd : Y} {uDag : X} (hKu : K uDag = f) (vDag : Y)
    (v : ℕ → Y) {δ : ℝ} (hnoise : ‖f - fd‖ ≤ δ) :
    AnchoredSubdiffNoiseBound K (exactDataFidelity f) (exactDataFidelity fd) uDag vDag v 1 δ := by
  refine ⟨one_pos, ?_, fd, ?_, fun k ↦ ?_⟩
  · rw [subdifferential_fenchelConjugate_exactDataFidelity, Set.mem_singleton_iff, hKu]
  · rw [subdifferential_fenchelConjugate_exactDataFidelity, Set.mem_singleton_iff]
  · rw [hKu, one_mul]
    calc ⟪fd - f, vDag - v k⟫_ℝ ≤ ‖fd - f‖ * ‖vDag - v k‖ := real_inner_le_norm _ _
      _ = ‖f - fd‖ * ‖vDag - v k‖ := by rw [norm_sub_rev]
      _ ≤ δ * ‖vDag - v k‖ := mul_le_mul_of_nonneg_right hnoise (norm_nonneg _)

/-- Verification of literal subdifferential noise stability for equality constraints (`C = 1`). -/
theorem subdiffNoiseBound_exactDataFidelity {f fd : Y} (vDag : Y) (v : ℕ → Y) {δ : ℝ}
    (hnoise : ‖f - fd‖ ≤ δ) :
    SubdiffNoiseBound (exactDataFidelity f) (exactDataFidelity fd) vDag v 1 δ :=
  (anchoredSubdiffNoiseBound_exactDataFidelity (ContinuousLinearMap.id ℝ Y) rfl vDag v
    hnoise).toSubdiffNoiseBound

/-- Verification of dual-difference noise stability for equality constraints (`C = 1`). -/
theorem dualDiffNoiseBound_exactDataFidelity {f fd : Y} (vDag : Y) (v : ℕ → Y) {δ : ℝ}
    (hnoise : ‖f - fd‖ ≤ δ) :
    DualDiffNoiseBound (exactDataFidelity f) (exactDataFidelity fd) vDag v 1 δ := by
  rw [remark_particularCases_A8]
  refine ⟨one_pos, by rw [fenchelConjugate_exactDataFidelity]; exact EReal.coe_ne_top _,
    fun k _ ↦ ?_⟩
  rw [fenchelConjugate_exactDataFidelity, fenchelConjugate_exactDataFidelity,
    EReal.toReal_coe, EReal.toReal_coe, one_mul]
  have hid : ⟪fd, vDag⟫_ℝ - ⟪fd, v k⟫_ℝ + ⟪f, v k - vDag⟫_ℝ = ⟪f - fd, v k - vDag⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  rw [hid]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnoise (norm_nonneg _))

/-- Verification of `NoisyDualStability` for equality constraints (`C = 1`). -/
theorem noisyDualStability_exactDataFidelity {f fd : Y} (v : ℕ → Y) (vDag : Y) {δ : ℝ}
    (hnoise : ‖f - fd‖ ≤ δ) :
    NoisyDualStability (exactDataFidelity f) (exactDataFidelity fd) v vDag 1 δ :=
  noisyDualStability_iff.2 (dualDiffNoiseBound_iff.1
    (dualDiffNoiseBound_exactDataFidelity vDag v hnoise))

/-- The dual Bregman divergence of `(exactDataFidelity fd)^*` vanishes identically. -/
theorem bregmanDiv_fenchelConjugate_exactDataFidelity (fd v vDag : Y) :
    bregmanDiv (innerₗ Y) (fenchelConjugate (innerₗ Y) (exactDataFidelity fd)) fd v vDag = 0 := by
  rw [bregmanDiv_def, fenchelConjugate_exactDataFidelity, fenchelConjugate_exactDataFidelity,
    EReal.toReal_coe, EReal.toReal_coe, innerₗ_apply_apply, real_inner_comm fd (v - vDag),
    inner_sub_right]
  ring

end EqualityConvexity

section EqualityAlgAndConvergence
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Closed-form proximal operator of `(exactDataFidelity fd)^*` for `σ > 0`: `y - σ • fd`. -/
theorem proximalOp_fenchelConjugate_exactDataFidelity {fd : Y} {σ : ℝ≥0} (hσ : 0 < σ) (y : Y) :
    proximalOp (fenchelConjugate (innerₗ Y) (exactDataFidelity fd)) σ y = y - (σ : ℝ) • fd := by
  have hγ := inGamma0_exactDataFidelity fd
  have hreg := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hγ.isProperPotential
    hγ.convex_epigraph hγ.lowerSemicontinuous
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hreg.1 hreg.2.1 hreg.2.2 hσ,
    subdifferential_fenchelConjugate_exactDataFidelity, Set.mem_singleton_iff,
    sub_sub_cancel, smul_smul, inv_mul_cancel₀ (NNReal.coe_pos.2 hσ).ne', one_smul]

/-- One step of the equality-constrained Condat–Vũ iteration (Algorithm 3). -/
@[expose] noncomputable def condatVuEqStep (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (fd : Y)
    (τ σ : ℝ≥0) (w : X × Y) : X × Y :=
  let uNext := proximalOp R τ (w.1 - (τ : ℝ) • (adjoint K w.2 + gradient G w.1))
  (uNext, w.2 + (σ : ℝ) • K ((2 : ℝ) • uNext - w.1) - (σ : ℝ) • fd)

/-- Definitional unfolding of `condatVuEqStep`. -/
theorem condatVuEqStep_def (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (fd : Y) (τ σ : ℝ≥0)
    (w : X × Y) :
    condatVuEqStep K R G fd τ σ w =
      (proximalOp R τ (w.1 - (τ : ℝ) • (adjoint K w.2 + gradient G w.1)),
       w.2 + (σ : ℝ) • K ((2 : ℝ) • proximalOp R τ
         (w.1 - (τ : ℝ) • (adjoint K w.2 + gradient G w.1)) - w.1) - (σ : ℝ) • fd) := rfl

/-- Iterate sequence `n ↦ (u^n, v^n)` generated by the equality-constrained Condat–Vũ step. -/
@[expose] noncomputable def condatVuEqSeq (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (fd : Y)
    (τ σ : ℝ≥0) (w₀ : X × Y) (n : ℕ) : X × Y :=
  (condatVuEqStep K R G fd τ σ)^[n] w₀

/-- Zeroth iterate of `condatVuEqSeq`. -/
@[simp, grind =]
theorem condatVuEqSeq_zero (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (fd : Y) (τ σ : ℝ≥0)
    (w₀ : X × Y) : condatVuEqSeq K R G fd τ σ w₀ 0 = w₀ := rfl

/-- Recursive step of `condatVuEqSeq`. -/
theorem condatVuEqSeq_succ (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (fd : Y) (τ σ : ℝ≥0)
    (w₀ : X × Y) (k : ℕ) :
    condatVuEqSeq K R G fd τ σ w₀ (k + 1) =
      condatVuEqStep K R G fd τ σ (condatVuEqSeq K R G fd τ σ w₀ k) :=
  Function.iterate_succ_apply' _ k w₀

/-- For `σ > 0`, the equality-constrained Condat–Vũ step equals the general Condat–Vũ step for
`exactDataFidelity fd`. -/
theorem condatVuEqStep_eq_condatVuStep (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (fd : Y)
    (τ : ℝ≥0) {σ : ℝ≥0} (hσ : 0 < σ) (w : X × Y) :
    condatVuEqStep K R G fd τ σ w = condatVuStep K R G (exactDataFidelity fd) τ σ w := by
  rw [condatVuEqStep_def, condatVuStep_def, proximalOp_fenchelConjugate_exactDataFidelity hσ]

/-- For `σ > 0`, `condatVuEqSeq` equals `condatVuSeq` with `H_{f^δ} = exactDataFidelity fd`. -/
theorem condatVuEqSeq_eq_condatVuSeq (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (fd : Y)
    (τ : ℝ≥0) {σ : ℝ≥0} (hσ : 0 < σ) (w₀ : X × Y) (n : ℕ) :
    condatVuEqSeq K R G fd τ σ w₀ n = condatVuSeq K R G (exactDataFidelity fd) τ σ w₀ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [condatVuEqSeq_succ, condatVuSeq_succ, ih, condatVuEqStep_eq_condatVuStep _ _ _ _ _ hσ]

/-- Dual iterate update of accelerated PDHG specialized to the equality constraint. -/
theorem accV_exactDataFidelity_succ (K : X →L[ℝ] Y) (R : X → EReal) (fd : Y) {τ₀ σ₀ γ : ℝ}
    (hτ₀ : 0 < τ₀) (hσ₀ : 0 < σ₀) (hγ : 0 < γ) (u₀ : X) (v₀ : Y) (k : ℕ) :
    let Hfs_conj := fenchelConjugate (innerₗ Y) (exactDataFidelity fd)
    accV K R Hfs_conj τ₀ σ₀ γ u₀ v₀ (k + 1) =
      accV K R Hfs_conj τ₀ σ₀ γ u₀ v₀ k +
        accSigma τ₀ σ₀ γ k • K (accUTilde K R Hfs_conj τ₀ σ₀ γ u₀ v₀ k) -
        accSigma τ₀ σ₀ γ k • fd := by
  intro Hfs_conj
  have hσk := accSigma_pos hτ₀ hσ₀ hγ k
  rw [accV_succ,
    proximalOp_fenchelConjugate_exactDataFidelity (Real.toNNReal_pos.2 hσk),
    Real.coe_toNNReal _ hσk.le]

/-- Instantiated ergodic Bregman convergence bound for the equality-constrained Condat–Vũ
iteration (`C = 1`, with vanishing dual Bregman divergence). -/
theorem condatVuEqSeq_ergodic_error_bound {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {f fd : Y} {L : ℝ} {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (hR : InGamma0 R)
    (hG : IsExpSmooth G 2 L) (hstep : (τ : ℝ) * ((σ : ℝ) * ‖K‖ ^ 2 + L) < 1)
    {uDag : X} {vDag : Y} {δ : ℝ} (hKu : K uDag = f) (hnoise : ‖f - fd‖ ≤ δ)
    (hSC : SourceCondition K R G uDag vDag) (w₀ : X × Y) :
    ∃ ν > 0, ν < (σ : ℝ)⁻¹ ∧ ∀ ⦃n : ℕ⦄, 1 ≤ n →
      let w := condatVuEqSeq K R G fd τ σ w₀
      let uBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1
      R uBar ≠ ⊤ ∧ (R uBar + (G uBar : EReal)) ≠ ⊤ ∧
        bregmanDiv (innerₗ X) (fun z ↦ R z + (G z : EReal)) (-(adjoint K vDag)) uBar uDag ≤
          (n : ℝ)⁻¹ * bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀ +
            (1 / ν) * δ ^ 2 * ((n : ℝ) + 1) +
            δ * Real.sqrt (2 * bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ))
              (uDag, vDag) w₀ / ν) := by
  have hδ : 0 ≤ δ := (norm_nonneg (f - fd)).trans hnoise
  have hA7' := anchoredSubdiffNoiseBound_exactDataFidelity K hKu vDag
    (fun k ↦ (condatVuSeq K R G (exactDataFidelity fd) τ σ w₀ k).2) hnoise
  obtain ⟨ν, hν, hν_lt, ζd, hζd, hbound⟩ := condatVuSeq_ergodic_error_bound hτ hσ hR
    (inGamma0_exactDataFidelity fd) hG hstep hδ hSC w₀ hA7'
  rw [subdifferential_fenchelConjugate_exactDataFidelity, Set.mem_singleton_iff] at hζd
  rw [hζd] at hbound
  refine ⟨ν, hν, hν_lt, fun n hn ↦ ?_⟩
  obtain ⟨hR_bar, hRG_bar, _, hle⟩ := hbound hn
  have hseq : ∀ k, condatVuEqSeq K R G fd τ σ w₀ k =
      condatVuSeq K R G (exactDataFidelity fd) τ σ w₀ k :=
    condatVuEqSeq_eq_condatVuSeq K R G fd τ hσ w₀
  rw [bregmanDiv_fenchelConjugate_exactDataFidelity, add_zero] at hle
  simp only [hseq]
  refine ⟨hR_bar, hRG_bar, ?_⟩
  simpa only [one_pow, one_mul] using hle

/-- Instantiated `O(δ)` ergodic stopping-rule convergence rate (`n_δ = ⌈c / δ⌉`) for the
equality-constrained Condat–Vũ iteration. -/
theorem condatVuEqSeq_ergodic_stopping_rule {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {f : Y} (fdFun : ℝ → Y) {L : ℝ} {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (hR : InGamma0 R)
    (hG : IsExpSmooth G 2 L) (hstep : (τ : ℝ) * ((σ : ℝ) * ‖K‖ ^ 2 + L) < 1)
    {uDag : X} {vDag : Y} {c : ℝ} (hc : 0 < c) (hKu : K uDag = f)
    (hnoise : ∀ δ, 0 < δ → ‖f - fdFun δ‖ ≤ δ)
    (hSC : SourceCondition K R G uDag vDag) (w₀ : X × Y) :
    (fun δ : ℝ ↦ let n := Nat.ceil (c / δ)
      let w := condatVuEqSeq K R G (fdFun δ) τ σ w₀
      let uBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1
      bregmanDiv (innerₗ X) (fun z ↦ R z + (G z : EReal)) (-(adjoint K vDag)) uBar uDag)
      =O[𝓝[>] (0 : ℝ)] (fun δ : ℝ ↦ δ) := by
  obtain ⟨ζd, hζd, hbig⟩ := condatVuSeq_ergodic_stopping_rule
    (fun δ ↦ exactDataFidelity (fdFun δ)) hτ hσ hR hG hstep one_pos hSC w₀
    (fun δ _ ↦ inGamma0_exactDataFidelity (fdFun δ))
    (fun δ hδ ↦ anchoredSubdiffNoiseBound_exactDataFidelity K hKu vDag _ (hnoise δ hδ)) hc
  refine hbig.congr' (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦ ?_)
    EventuallyEq.rfl
  have hζ_eq : ζd δ = fdFun δ := by
    have hm := hζd δ hδ
    rwa [subdifferential_fenchelConjugate_exactDataFidelity, Set.mem_singleton_iff] at hm
  simp only [condatVuEqSeq_eq_condatVuSeq K R G (fdFun δ) τ hσ w₀, hζ_eq,
    bregmanDiv_fenchelConjugate_exactDataFidelity, add_zero]

/-- Instantiated uniform asymptotic error estimate for accelerated PDHG under equality
constraints (`C = 1`, `G = 0`). -/
theorem accPDHG_exactDataFidelity_asymp_bound {K : X →L[ℝ] Y} {R : X → EReal} {γ : ℝ}
    (hR : InGamma0 R) (hR_sc : IsStronglyConvexSubgrad R γ)
    {f : Y} {uDag : X} {vDag : Y}
    (hSC : SourceCondition K R (fun _ ↦ 0) uDag vDag) (hKu : K uDag = f)
    {τ₀ σ₀ : ℝ} (hτ₀ : 0 < τ₀) (hσ₀ : 0 < σ₀) (hstep : τ₀ * σ₀ * ‖K‖ ^ 2 < 1)
    (u₀ : X) (v₀ : Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (fd : Y) (δ : ℝ), ‖f - fd‖ ≤ δ → ∀ n : ℕ, N₀ ≤ n →
      let u := accU K R (fenchelConjugate (innerₗ Y) (exactDataFidelity fd)) τ₀ σ₀ γ u₀ v₀
      let β := accBeta K τ₀ σ₀
      let D₀ := ‖vDag - v₀‖ ^ 2 / (σ₀ * τ₀) + ‖uDag - u₀‖ ^ 2 / τ₀ ^ 2
      ‖uDag - u n‖ ^ 2 ≤ (1 + ε) * accAsympBound 1 γ β D₀ δ n := by
  obtain ⟨N₀, hN₀, hbound⟩ := acc_primal_error_asymp_bound K hR (inGamma0_exactDataFidelity f)
    hR_sc hSC (exact_data_subdiff_incl hKu vDag) hτ₀ hσ₀ hstep u₀ v₀ hε
  exact ⟨N₀, hN₀, fun fd δ hnoise n hn ↦ hbound (exactDataFidelity fd) 1 δ
    (inGamma0_exactDataFidelity fd) ((norm_nonneg _).trans hnoise)
    (noisyDualStability_exactDataFidelity _ vDag hnoise) n hn⟩

/-- Instantiated `O(δ)` stopping-rule rate for accelerated PDHG under equality constraints. -/
theorem accPDHG_exactDataFidelity_stopping_rule_isBigO {K : X →L[ℝ] Y} {R : X → EReal} {γ : ℝ}
    (hR : InGamma0 R) (hR_sc : IsStronglyConvexSubgrad R γ)
    {f : Y} {uDag : X} {vDag : Y}
    (hSC : SourceCondition K R (fun _ ↦ 0) uDag vDag) (hKu : K uDag = f)
    {τ₀ σ₀ : ℝ} (hτ₀ : 0 < τ₀) (hσ₀ : 0 < σ₀) (hstep : τ₀ * σ₀ * ‖K‖ ^ 2 < 1)
    (u₀ : X) (v₀ : Y) (fdFun : ℝ → Y) (nFun : ℝ → ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hnoise : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖f - fdFun δ‖ ≤ δ)
    (hrule : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      c₁ / Real.sqrt δ ≤ (nFun δ : ℝ) ∧ (nFun δ : ℝ) ≤ c₂ / Real.sqrt δ) :
    (fun δ ↦ ‖uDag - accU K R (fenchelConjugate (innerₗ Y) (exactDataFidelity (fdFun δ)))
      τ₀ σ₀ γ u₀ v₀ (nFun δ)‖ ^ 2) =O[𝓝[>] (0 : ℝ)] id :=
  acc_primal_stopping_rule_isBigO K hR (inGamma0_exactDataFidelity f) hR_sc hSC
    (exact_data_subdiff_incl hKu vDag) hτ₀ hσ₀ hstep u₀ v₀
    (fun δ ↦ exactDataFidelity (fdFun δ)) 1 nFun hc₁
    (hnoise.mono fun δ h ↦ ⟨inGamma0_exactDataFidelity (fdFun δ),
      noisyDualStability_exactDataFidelity _ vDag h⟩)
    hrule

end EqualityAlgAndConvergence

end EqualityConstraint

/-! ### Subsection 5.2: Inequality constraint / Morozov regularization -/

section MorozovRegularization

section MorozovDefinitions
variable {Y : Type*} [NormedAddCommGroup Y]

/-- Morozov discrepancy ball indicator data fidelity `H_{f^δ} = i_{closedBall f^δ δ}`. -/
@[expose] noncomputable def morozovDataFidelity (fd : Y) (δ : ℝ) : Y → EReal :=
  charIndicator (Metric.closedBall fd δ)

/-- Definitional unfolding of `morozovDataFidelity`. -/
theorem morozovDataFidelity_def (fd : Y) (δ : ℝ) :
    morozovDataFidelity fd δ = charIndicator (Metric.closedBall fd δ) := rfl

/-- On the Morozov closed ball `‖z - fd‖ ≤ δ`, `morozovDataFidelity fd δ z = 0`. -/
@[simp, grind =]
theorem morozovDataFidelity_of_mem {fd z : Y} {δ : ℝ} (hz : ‖z - fd‖ ≤ δ) :
    morozovDataFidelity fd δ z = 0 :=
  VariationalAnalysis.charIndicator_of_mem (Metric.mem_closedBall.2 (by rwa [dist_eq_norm]))

/-- Outside the Morozov closed ball `δ < ‖z - fd‖`, `morozovDataFidelity fd δ z = ⊤`. -/
@[simp, grind =]
theorem morozovDataFidelity_of_notMem {fd z : Y} {δ : ℝ} (hz : δ < ‖z - fd‖) :
    morozovDataFidelity fd δ z = ⊤ :=
  VariationalAnalysis.charIndicator_of_notMem
    (by simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using hz)

/-- For `δ = 0`, `morozovDataFidelity fd 0` coincides with `exactDataFidelity fd`. -/
theorem morozovDataFidelity_zero (fd : Y) :
    morozovDataFidelity fd 0 = exactDataFidelity fd := by
  rw [morozovDataFidelity_def, exactDataFidelity_def, Metric.closedBall_zero]

/-- Bridge between `morozovDataFidelity` and `TauCeti.erealIndicator`. -/
theorem morozovDataFidelity_eq_erealIndicator (fd : Y) (δ : ℝ) :
    morozovDataFidelity fd δ = TauCeti.erealIndicator (Metric.closedBall fd δ) := by
  ext z
  by_cases hz : z ∈ Metric.closedBall fd δ
  · rw [morozovDataFidelity_def, VariationalAnalysis.charIndicator_of_mem hz,
      TauCeti.erealIndicator_of_mem hz]
  · rw [morozovDataFidelity_def, VariationalAnalysis.charIndicator_of_notMem hz,
      TauCeti.erealIndicator_of_notMem hz]

end MorozovDefinitions

section MorozovConvexity
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- For `0 ≤ δ`, the Morozov data fidelity `morozovDataFidelity fd δ` belongs to `Γ₀(Y)`. -/
theorem inGamma0_morozovDataFidelity {fd : Y} {δ : ℝ} (hδ : 0 ≤ δ) :
    InGamma0 (morozovDataFidelity fd δ) := by
  rw [morozovDataFidelity_def, VariationalAnalysis.inGamma0_charIndicator_iff]
  exact ⟨⟨fd, Metric.mem_closedBall_self hδ⟩, Metric.isClosed_closedBall, convex_closedBall fd δ⟩

/-- Equivalence between the Morozov constrained problem `inf_{‖K u - f^δ‖ ≤ δ} (R u + G u)` and
its unconstrained composite formulation `inf_u (morozovDataFidelity f^δ δ (K u) + R u + G u)`. -/
theorem morozov_problem_equiv_composite {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (K : X →L[ℝ] Y) (fd : Y) (δ : ℝ) (R : X → EReal) (G : X → ℝ)
    (hR_bot : ∀ u, R u ≠ ⊥) :
    (⨅ u : {u : X // ‖K u - fd‖ ≤ δ}, (R u.1 + (G u.1 : EReal))) =
      ⨅ u : X, (morozovDataFidelity fd δ (K u) + R u + (G u : EReal)) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun u ↦ ?_
    by_cases hu : ‖K u - fd‖ ≤ δ
    · simpa [morozovDataFidelity_of_mem hu] using
        iInf_le (fun w : {w : X // ‖K w - fd‖ ≤ δ} ↦ R w.1 + (G w.1 : EReal)) ⟨u, hu⟩
    · rw [morozovDataFidelity_of_notMem (not_le.1 hu), EReal.top_add_of_ne_bot (hR_bot u),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  · refine le_iInf fun ⟨u, hu⟩ ↦ ?_
    simpa [morozovDataFidelity_of_mem hu] using
      iInf_le (fun w : X ↦ morozovDataFidelity fd δ (K w) + R w + (G w : EReal)) u

/-- For `0 ≤ δ`, the Fenchel conjugate of `morozovDataFidelity fd δ` is `⟪fd, z⟫_ℝ + δ * ‖z‖`. -/
theorem fenchelConjugate_morozovDataFidelity {fd : Y} {δ : ℝ} (hδ : 0 ≤ δ) (z : Y) :
    fenchelConjugate (innerₗ Y) (morozovDataFidelity fd δ) z =
      ((⟪fd, z⟫_ℝ + δ * ‖z‖ : ℝ) : EReal) := by
  rw [morozovDataFidelity_def, VariationalAnalysis.fenchelConjugate_charIndicator,
    VariationalAnalysis.supportFun_apply]
  refine le_antisymm (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.2 ?_) ?_
  · rw [innerₗ_apply_apply]
    have hdist : ‖x - fd‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hx
    calc ⟪x, z⟫_ℝ = ⟪fd, z⟫_ℝ + ⟪x - fd, z⟫_ℝ := by rw [← inner_add_left, add_sub_cancel]
      _ ≤ ⟪fd, z⟫_ℝ + ‖x - fd‖ * ‖z‖ := add_le_add le_rfl (real_inner_le_norm _ _)
      _ ≤ ⟪fd, z⟫_ℝ + δ * ‖z‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hdist (norm_nonneg _))
  · by_cases hz : z = 0
    · subst hz
      simp only [inner_zero_right, norm_zero, mul_zero, add_zero]
      rw [← VariationalAnalysis.supportFun_apply,
        VariationalAnalysis.supportFun_zero_right (innerₗ Y) ⟨fd, Metric.mem_closedBall_self hδ⟩]
      rfl
    · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
      have hmem : fd + (δ / ‖z‖) • z ∈ Metric.closedBall fd δ := by
        rw [Metric.mem_closedBall, dist_self_add_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg hδ (norm_nonneg _)), div_mul_cancel₀ _ hnz]
      have hs := VariationalAnalysis.le_supportFun (innerₗ Y) hmem z
      rw [innerₗ_apply_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        show (δ / ‖z‖) * ‖z‖ ^ 2 = δ * ‖z‖ by field_simp [hnz]] at hs
      simpa [VariationalAnalysis.supportFun_apply] using hs

private lemma mem_subdifferential_innerₗ_norm_of_ne_zero_iff {v xStar : Y} (hv : v ≠ 0) :
    xStar ∈ subdifferential (innerₗ Y) (fun z : Y ↦ (‖z‖ : EReal)) v ↔
      ⟪xStar, v⟫_ℝ = ‖v‖ ∧ ‖xStar‖ = 1 := by
  rw [mem_subdifferential_coe_iff]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  constructor
  · intro h
    have h0 := h 0
    rw [norm_zero, zero_sub, innerₗ_apply_apply, inner_neg_left, real_inner_comm] at h0
    have h1 := h (v + xStar)
    rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at h1
    have hnorm_sq : ‖xStar‖ ^ 2 ≤ ‖xStar‖ := by
      have := h1.trans (norm_add_le v xStar); linarith
    have hnorm_le : ‖xStar‖ ≤ 1 := by
      rcases eq_or_lt_of_le (norm_nonneg xStar) with hzero | hpos
      · linarith
      · rw [sq] at hnorm_sq
        exact le_of_mul_le_mul_right (by linarith) hpos
    have hcs : ⟪xStar, v⟫_ℝ ≤ ‖v‖ :=
      (real_inner_le_norm xStar v).trans (by nlinarith [norm_nonneg v])
    have hip : ⟪xStar, v⟫_ℝ = ‖v‖ := by linarith
    refine ⟨hip, le_antisymm hnorm_le ?_⟩
    exact le_of_mul_le_mul_right (by linarith [real_inner_le_norm xStar v]) hv_pos
  · rintro ⟨hip, hnorm⟩ z
    rw [innerₗ_apply_apply, inner_sub_left, real_inner_comm xStar z,
      real_inner_comm xStar v, hip]
    linarith [(real_inner_le_norm xStar z).trans (by rw [hnorm, one_mul])]

/-- Subdifferential of `(morozovDataFidelity fd δ)^*` at any nonzero `vDag ≠ 0` (`0 ≤ δ`). -/
theorem subdifferential_fenchelConjugate_morozovDataFidelity_of_ne_zero
    {fd vDag : Y} {δ : ℝ} (hδ : 0 ≤ δ) (hv : vDag ≠ 0) (ζ : Y) :
    ζ ∈ subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) (morozovDataFidelity fd δ)) vDag ↔
      ∃ xStar : Y, ⟪xStar, vDag⟫_ℝ = ‖vDag‖ ∧ ‖xStar‖ = 1 ∧ ζ = fd + δ • xStar := by
  have hfc : fenchelConjugate (innerₗ Y) (morozovDataFidelity fd δ) =
      fun z ↦ ((⟪fd, z⟫_ℝ + δ * ‖z‖ : ℝ) : EReal) :=
    funext (fenchelConjugate_morozovDataFidelity hδ)
  rw [hfc, mem_subdifferential_coe_iff]
  have hinner_diff : ∀ z : Y, (⟪fd, vDag⟫_ℝ + δ * ‖vDag‖) + (innerₗ Y) (z - vDag) ζ ≤
      ⟪fd, z⟫_ℝ + δ * ‖z‖ ↔ δ * ‖vDag‖ + ⟪z - vDag, ζ - fd⟫_ℝ ≤ δ * ‖z‖ := fun z ↦ by
    rw [innerₗ_apply_apply, inner_sub_right, real_inner_comm fd (z - vDag), inner_sub_right]
    constructor <;> intro h <;> linarith
  simp_rw [hinner_diff]
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · simp only [zero_mul, zero_add, zero_smul, add_zero]
    constructor
    · intro h
      have hsq : ‖ζ - fd‖ ^ 2 ≤ 0 := by
        simpa [real_inner_self_eq_norm_sq] using h (vDag + (ζ - fd))
      have hζ : ζ = fd := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
        (le_antisymm hsq (sq_nonneg _))))
      refine ⟨‖vDag‖⁻¹ • vDag, ?_, ?_, hζ⟩
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.2 hv]
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    · rintro ⟨_, _, _, rfl⟩ z
      simp
  · constructor
    · intro h
      have hnorm_sub : δ⁻¹ • (ζ - fd) ∈
          subdifferential (innerₗ Y) (fun z : Y ↦ (‖z‖ : EReal)) vDag := by
        rw [mem_subdifferential_coe_iff]
        intro z
        rw [innerₗ_apply_apply, inner_smul_right]
        exact le_of_mul_le_mul_left (by
          have := h z
          field_simp [hδ_pos.ne'] at this ⊢
          linarith) hδ_pos
      obtain ⟨hip, hnorm⟩ := (mem_subdifferential_innerₗ_norm_of_ne_zero_iff hv).1 hnorm_sub
      refine ⟨δ⁻¹ • (ζ - fd), hip, hnorm, ?_⟩
      rw [smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul, add_sub_cancel]
    · rintro ⟨xStar, hip, hnorm, rfl⟩ z
      have hsub := (mem_subdifferential_coe_iff (innerₗ Y) (fun w : Y ↦ ‖w‖)).1
        ((mem_subdifferential_innerₗ_norm_of_ne_zero_iff hv).2 ⟨hip, hnorm⟩) z
      rw [innerₗ_apply_apply] at hsub
      have hmul := mul_le_mul_of_nonneg_left hsub hδ_pos.le
      rw [mul_add, ← real_inner_smul_right] at hmul
      rwa [add_sub_cancel_left]

/-- Subdifferential of `(morozovDataFidelity fd δ)^*` at `0`: closed ball `‖ζ - fd‖ ≤ δ`. -/
theorem subdifferential_fenchelConjugate_morozovDataFidelity_zero {fd : Y} {δ : ℝ} (hδ : 0 ≤ δ)
    (ζ : Y) :
    ζ ∈ subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) (morozovDataFidelity fd δ)) 0 ↔
      ‖ζ - fd‖ ≤ δ := by
  have hfc : fenchelConjugate (innerₗ Y) (morozovDataFidelity fd δ) =
      fun z ↦ ((⟪fd, z⟫_ℝ + δ * ‖z‖ : ℝ) : EReal) :=
    funext (fenchelConjugate_morozovDataFidelity hδ)
  rw [hfc, mem_subdifferential_coe_iff]
  simp only [inner_zero_right, norm_zero, mul_zero, add_zero, zero_add, sub_zero,
    innerₗ_apply_apply]
  constructor
  · intro h
    have hz := h (ζ - fd)
    have hsub : ‖ζ - fd‖ ^ 2 ≤ δ * ‖ζ - fd‖ := by
      have : ⟪ζ - fd, ζ - fd⟫_ℝ = ⟪ζ - fd, ζ⟫_ℝ - ⟪fd, ζ - fd⟫_ℝ := by
        rw [inner_sub_right, real_inner_comm fd]
      rw [← real_inner_self_eq_norm_sq, this]
      linarith
    rcases eq_or_lt_of_le (norm_nonneg (ζ - fd)) with h0 | hpos
    · linarith
    · exact le_of_mul_le_mul_right (by linarith [sq (‖ζ - fd‖)]) hpos
  · intro h z
    have hcs : ⟪z, ζ - fd⟫_ℝ ≤ δ * ‖z‖ := by
      calc ⟪z, ζ - fd⟫_ℝ ≤ ‖z‖ * ‖ζ - fd‖ := real_inner_le_norm _ _
        _ ≤ ‖z‖ * δ := mul_le_mul_of_nonneg_left h (norm_nonneg _)
        _ = δ * ‖z‖ := mul_comm _ _
    rw [inner_sub_right, real_inner_comm fd z] at hcs
    linarith

/-- Explicit unit-ball parameterization of `∂(morozovDataFidelity fd δ)^*(0)` for all `0 ≤ δ`. -/
theorem subdifferential_fenchelConjugate_morozovDataFidelity_zero_iff_exists {fd : Y} {δ : ℝ}
    (hδ : 0 ≤ δ) (ζ : Y) :
    ζ ∈ subdifferential (innerₗ Y) (fenchelConjugate (innerₗ Y) (morozovDataFidelity fd δ)) 0 ↔
      ∃ xStar : Y, ‖xStar‖ ≤ 1 ∧ ζ = fd + δ • xStar := by
  rw [subdifferential_fenchelConjugate_morozovDataFidelity_zero hδ]
  constructor
  · intro h
    rcases eq_or_lt_of_le hδ with rfl | hδ_pos
    · have hζ : ζ = fd := sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h (norm_nonneg _)))
      exact ⟨0, by simp, by simp [hζ]⟩
    · refine ⟨δ⁻¹ • (ζ - fd), ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ_pos.le)]
        exact (inv_mul_le_one₀ hδ_pos).2 h
      · rw [smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul, add_sub_cancel]
  · rintro ⟨xStar, hx, rfl⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ]
    exact mul_le_of_le_one_right hδ hx

/-- Canonical subgradient `fd ∈ ∂(morozovDataFidelity fd δ)^*(0)` when `0 ≤ δ`. -/
theorem fd_mem_subdifferential_morozovDataFidelity_zero {fd : Y} {δ : ℝ} (hδ : 0 ≤ δ) :
    fd ∈ subdifferential (innerₗ Y)
      (fenchelConjugate (innerₗ Y) (morozovDataFidelity fd δ)) 0 := by
  rw [subdifferential_fenchelConjugate_morozovDataFidelity_zero hδ, sub_self, norm_zero]
  exact hδ

/-- Canonical subgradient `fd + (δ / ‖vDag‖) • vDag ∈ ∂(morozovDataFidelity fd δ)^*(vDag)` for
nonzero `vDag ≠ 0` when `0 ≤ δ`. -/
theorem fd_add_morozov_dir_mem_subdifferential_of_ne_zero {fd vDag : Y} {δ : ℝ} (hδ : 0 ≤ δ)
    (hv : vDag ≠ 0) :
    fd + (δ / ‖vDag‖) • vDag ∈ subdifferential (innerₗ Y)
      (fenchelConjugate (innerₗ Y) (morozovDataFidelity fd δ)) vDag := by
  rw [subdifferential_fenchelConjugate_morozovDataFidelity_of_ne_zero hδ hv]
  refine ⟨‖vDag‖⁻¹ • vDag, ?_, ?_, ?_⟩
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.2 hv]
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  · rw [smul_smul, div_eq_mul_inv]

/-- Every subgradient `ζd ∈ ∂(morozovDataFidelity fd δ)^*(vDag)` satisfies `‖ζd - fd‖ ≤ δ` and
hence `⟪ζd - f, vDag - v⟫_ℝ ≤ 2 * δ * ‖vDag - v‖` for all `vDag, v : Y`. -/
theorem morozov_subdiff_noise_bound_forall {f fd : Y} {δ : ℝ} (hδ : 0 ≤ δ)
    (hnoise : ‖f - fd‖ ≤ δ) {vDag ζd : Y}
    (hζd : ζd ∈ subdifferential (innerₗ Y)
      (fenchelConjugate (innerₗ Y) (morozovDataFidelity fd δ)) vDag) (v : Y) :
    ⟪ζd - f, vDag - v⟫_ℝ ≤ 2 * δ * ‖vDag - v‖ := by
  have hζd_ball : ‖ζd - fd‖ ≤ δ := by
    by_cases hv : vDag = 0
    · subst hv
      exact (subdifferential_fenchelConjugate_morozovDataFidelity_zero hδ ζd).1 hζd
    · obtain ⟨xStar, _, hx_norm, rfl⟩ :=
        (subdifferential_fenchelConjugate_morozovDataFidelity_of_ne_zero hδ hv ζd).1 hζd
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ, hx_norm, mul_one]
  calc ⟪ζd - f, vDag - v⟫_ℝ
      = ⟪ζd - fd, vDag - v⟫_ℝ + ⟪fd - f, vDag - v⟫_ℝ := by
          rw [← inner_add_left, sub_add_sub_cancel]
    _ ≤ ‖ζd - fd‖ * ‖vDag - v‖ + ‖fd - f‖ * ‖vDag - v‖ :=
          add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _)
    _ ≤ δ * ‖vDag - v‖ + δ * ‖vDag - v‖ := by
          rw [norm_sub_rev fd f]
          exact add_le_add (mul_le_mul_of_nonneg_right hζd_ball (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hnoise (norm_nonneg _))
    _ = 2 * δ * ‖vDag - v‖ := by ring

/-- Verification of anchored subdifferential noise stability for Morozov regularization
(`C = 2`, for every `vDag : Y`). -/
theorem anchoredSubdiffNoiseBound_morozovDataFidelity {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (K : X →L[ℝ] Y) {f fd : Y} {uDag : X} (hKu : K uDag = f)
    (vDag : Y) (v : ℕ → Y) {δ : ℝ} (hδ : 0 ≤ δ) (hnoise : ‖f - fd‖ ≤ δ) :
    AnchoredSubdiffNoiseBound K (exactDataFidelity f) (morozovDataFidelity fd δ)
      uDag vDag v 2 δ := by
  have hmem : ∀ v0 : Y, ∃ ζd ∈ subdifferential (innerₗ Y)
      (fenchelConjugate (innerₗ Y) (morozovDataFidelity fd δ)) v0, True := fun v0 ↦ by
    by_cases hv : v0 = 0
    · exact ⟨fd, hv ▸ fd_mem_subdifferential_morozovDataFidelity_zero hδ, trivial⟩
    · exact ⟨fd + (δ / ‖v0‖) • v0, fd_add_morozov_dir_mem_subdifferential_of_ne_zero hδ hv,
        trivial⟩
  obtain ⟨ζd, hζd, -⟩ := hmem vDag
  refine ⟨two_pos, ?_, ζd, hζd, fun k ↦ ?_⟩
  · rw [subdifferential_fenchelConjugate_exactDataFidelity, Set.mem_singleton_iff, hKu]
  · rw [hKu]
    exact morozov_subdiff_noise_bound_forall hδ hnoise hζd (v k)

/-- Verification of literal subdifferential noise stability for Morozov regularization
(`C = 2`, for every `vDag : Y`). -/
theorem subdiffNoiseBound_morozovDataFidelity {f fd : Y} (vDag : Y) (v : ℕ → Y) {δ : ℝ}
    (hδ : 0 ≤ δ) (hnoise : ‖f - fd‖ ≤ δ) :
    SubdiffNoiseBound (exactDataFidelity f) (morozovDataFidelity fd δ) vDag v 2 δ :=
  (anchoredSubdiffNoiseBound_morozovDataFidelity (ContinuousLinearMap.id ℝ Y) rfl vDag v hδ
    hnoise).toSubdiffNoiseBound

/-- Verification of dual-difference noise stability for Morozov regularization
(`C = 2`, for every `vDag : Y`). -/
theorem dualDiffNoiseBound_morozovDataFidelity {f fd : Y} (vDag : Y) (v : ℕ → Y) {δ : ℝ}
    (hδ : 0 ≤ δ) (hnoise : ‖f - fd‖ ≤ δ) :
    DualDiffNoiseBound (exactDataFidelity f) (morozovDataFidelity fd δ) vDag v 2 δ := by
  rw [remark_particularCases_A8]
  refine ⟨two_pos, by rw [fenchelConjugate_morozovDataFidelity hδ]; exact EReal.coe_ne_top _,
    fun k _ ↦ ?_⟩
  rw [fenchelConjugate_morozovDataFidelity hδ, fenchelConjugate_morozovDataFidelity hδ,
    EReal.toReal_coe, EReal.toReal_coe]
  have hid : (⟪fd, vDag⟫_ℝ + δ * ‖vDag‖) - (⟪fd, v k⟫_ℝ + δ * ‖v k‖) + ⟪f, v k - vDag⟫_ℝ =
      ⟪f - fd, v k - vDag⟫_ℝ + δ * (‖vDag‖ - ‖v k‖) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  rw [hid]
  have h1 : ⟪f - fd, v k - vDag⟫_ℝ ≤ δ * ‖v k - vDag‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnoise (norm_nonneg _))
  have h2 : δ * (‖vDag‖ - ‖v k‖) ≤ δ * ‖v k - vDag‖ := by
    rw [norm_sub_rev (v k) vDag]
    exact mul_le_mul_of_nonneg_left (norm_sub_norm_le vDag (v k)) hδ
  linarith

/-- Verification of `NoisyDualStability` for Morozov regularization
(`C = 2`, for every `vDag : Y`). -/
theorem noisyDualStability_morozovDataFidelity {f fd : Y} (v : ℕ → Y) (vDag : Y) {δ : ℝ}
    (hδ : 0 ≤ δ) (hnoise : ‖f - fd‖ ≤ δ) :
    NoisyDualStability (exactDataFidelity f) (morozovDataFidelity fd δ) v vDag 2 δ :=
  noisyDualStability_iff.2 (dualDiffNoiseBound_iff.1
    (dualDiffNoiseBound_morozovDataFidelity vDag v hδ hnoise))

/-- Piecewise characterization of radial soft-thresholding shrinkage `max (1 - r / ‖z‖) 0 • z`. -/
theorem max_sub_smul_eq_ite {r : ℝ} (hr : 0 ≤ r) (z : Y) :
    max (1 - r / ‖z‖) 0 • z = if ‖z‖ ≤ r then 0 else (1 - r / ‖z‖) • z := by
  split_ifs with hz
  · rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hz_pos
    · have : z = 0 := norm_eq_zero.1 hz0.symm
      simp [this]
    · have hle : 1 - r / ‖z‖ ≤ 0 := sub_nonpos.2 ((one_le_div hz_pos).2 hz)
      rw [max_eq_right hle, zero_smul]
  · have hlt : r < ‖z‖ := not_le.1 hz
    have hz_pos : 0 < ‖z‖ := hr.trans_lt hlt
    have hpos : 0 ≤ 1 - r / ‖z‖ := sub_nonneg.2 ((div_le_one hz_pos).2 hlt.le)
    rw [max_eq_left hpos]

end MorozovConvexity

section MorozovAlgAndConvergence
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Closed-form dual proximal update of `(morozovDataFidelity fd δ)^*` for `σ > 0` and `0 ≤ δ`:
shifted radial soft-thresholding `max (1 - σ δ / ‖y - σ f^δ‖) 0 • (y - σ f^δ)`. -/
theorem proximalOp_fenchelConjugate_morozovDataFidelity {fd : Y} {δ : ℝ} (hδ : 0 ≤ δ)
    {σ : ℝ≥0} (hσ : 0 < σ) (y : Y) :
    proximalOp (fenchelConjugate (innerₗ Y) (morozovDataFidelity fd δ)) σ y =
      max (1 - (σ : ℝ) * δ / ‖y - (σ : ℝ) • fd‖) 0 • (y - (σ : ℝ) • fd) := by
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · rw [morozovDataFidelity_zero, proximalOp_fenchelConjugate_exactDataFidelity hσ y]
    simp
  · let τ : ℝ≥0 := ⟨(σ : ℝ) * δ, mul_nonneg hσ_pos.le hδ_pos.le⟩
    have hτ : 0 < τ := mul_pos hσ_pos hδ_pos
    let z : Y := y - (σ : ℝ) • fd
    let p : Y := proximalOp (fun w : Y ↦ (‖w‖ : EReal)) τ z
    have hp_eq : p = max (1 - (σ : ℝ) * δ / ‖z‖) 0 • z := by
      dsimp only [p]
      rw [VariationalAnalysis.proximalOp_norm hτ z,
        max_sub_smul_eq_ite (mul_nonneg hσ_pos.le hδ_pos.le) z]
      rfl
    have hp_sub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
      ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
      (by
        have hconv : ConvexOn ℝ Set.univ (fun w : Y ↦ ‖w‖) :=
          ⟨convex_univ, fun a _ b _ c d hc hd _ ↦ (norm_add_le _ _).trans_eq <| by
            simp only [smul_eq_mul, norm_smul, Real.norm_of_nonneg hc, Real.norm_of_nonneg hd]⟩
        convert hconv.convex_epigraph using 1; ext ⟨w, r⟩; simp [EReal.coe_le_coe_iff])
      (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous hτ z
    have hγ := inGamma0_morozovDataFidelity hδ_pos.le (fd := fd)
    have hreg := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hγ.isProperPotential
      hγ.convex_epigraph hγ.lowerSemicontinuous
    rw [← hp_eq]
    symm
    rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hreg.1 hreg.2.1 hreg.2.2 hσ,
      show fenchelConjugate (innerₗ Y) (morozovDataFidelity fd δ) =
        fun w ↦ ((⟪fd, w⟫_ℝ + δ * ‖w‖ : ℝ) : EReal) from
        funext (fenchelConjugate_morozovDataFidelity hδ_pos.le),
      mem_subdifferential_coe_iff]
    intro w
    have hw := (mem_subdifferential_coe_iff (innerₗ Y) (fun q : Y ↦ ‖q‖)).1 hp_sub w
    rw [innerₗ_apply_apply] at hw ⊢
    have hmul := mul_le_mul_of_nonneg_left hw hδ_pos.le
    have hτ_val : (τ : ℝ) = (σ : ℝ) * δ := rfl
    have hcoef : δ • ((τ : ℝ)⁻¹ • (z - p)) = (σ : ℝ)⁻¹ • (y - p) - fd := by
      dsimp only [z]
      rw [hτ_val, smul_smul, smul_sub, smul_sub, smul_smul,
        show δ * ((σ : ℝ) * δ)⁻¹ = (σ : ℝ)⁻¹ by field_simp [hσ_pos.ne', hδ_pos.ne'],
        inv_mul_cancel₀ hσ_pos.ne', one_smul, smul_sub]
      abel
    have hid : ⟪w - p, (σ : ℝ)⁻¹ • (y - p)⟫_ℝ =
        ⟪w - p, fd⟫_ℝ + δ * ⟪w - p, (τ : ℝ)⁻¹ • (z - p)⟫_ℝ := by
      rw [← real_inner_smul_right, ← inner_add_right, add_comm fd, hcoef, sub_add_cancel]
    have hfd : ⟪fd, w⟫_ℝ - ⟪fd, p⟫_ℝ = ⟪w - p, fd⟫_ℝ := by
      rw [inner_sub_left, real_inner_comm fd w, real_inner_comm fd p]
    linarith

/-- One step of the Condat–Vũ algorithm for Morozov regularization (Algorithm 4). -/
@[expose]
noncomputable def condatVuMorozovStep (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (fd : Y)
    (δ : ℝ) (τ σ : ℝ≥0) (w : X × Y) : X × Y :=
  let uNext := proximalOp R τ (w.1 - (τ : ℝ) • (adjoint K w.2 + gradient G w.1))
  let z := w.2 + (σ : ℝ) • K ((2 : ℝ) • uNext - w.1) - (σ : ℝ) • fd
  (uNext, max (1 - (σ : ℝ) * δ / ‖z‖) 0 • z)

/-- Definitional unfolding of `condatVuMorozovStep`. -/
theorem condatVuMorozovStep_def (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (fd : Y)
    (δ : ℝ) (τ σ : ℝ≥0) (w : X × Y) :
    condatVuMorozovStep K R G fd δ τ σ w =
      (let uNext := proximalOp R τ (w.1 - (τ : ℝ) • (adjoint K w.2 + gradient G w.1))
       let z := w.2 + (σ : ℝ) • K ((2 : ℝ) • uNext - w.1) - (σ : ℝ) • fd
       (uNext, max (1 - (σ : ℝ) * δ / ‖z‖) 0 • z)) := rfl

/-- Iterate sequence `n ↦ (u^n, v^n)` generated by the Morozov Condat–Vũ step. -/
@[expose]
noncomputable def condatVuMorozovSeq (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (fd : Y)
    (δ : ℝ) (τ σ : ℝ≥0) (w₀ : X × Y) (n : ℕ) : X × Y :=
  (condatVuMorozovStep K R G fd δ τ σ)^[n] w₀

/-- Zeroth iterate of `condatVuMorozovSeq`. -/
@[simp, grind =]
theorem condatVuMorozovSeq_zero (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (fd : Y)
    (δ : ℝ) (τ σ : ℝ≥0) (w₀ : X × Y) : condatVuMorozovSeq K R G fd δ τ σ w₀ 0 = w₀ := rfl

/-- Recursive step of `condatVuMorozovSeq`. -/
theorem condatVuMorozovSeq_succ (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ) (fd : Y)
    (δ : ℝ) (τ σ : ℝ≥0) (w₀ : X × Y) (k : ℕ) :
    condatVuMorozovSeq K R G fd δ τ σ w₀ (k + 1) =
      condatVuMorozovStep K R G fd δ τ σ (condatVuMorozovSeq K R G fd δ τ σ w₀ k) :=
  Function.iterate_succ_apply' _ k w₀

/-- For `σ > 0` and `0 ≤ δ`, the Morozov Condat–Vũ step equals the general Condat–Vũ step for
`morozovDataFidelity fd δ`. -/
theorem condatVuMorozovStep_eq_condatVuStep (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ)
    (fd : Y) {δ : ℝ} (hδ : 0 ≤ δ) (τ : ℝ≥0) {σ : ℝ≥0} (hσ : 0 < σ) (w : X × Y) :
    condatVuMorozovStep K R G fd δ τ σ w =
      condatVuStep K R G (morozovDataFidelity fd δ) τ σ w := by
  rw [condatVuMorozovStep_def, condatVuStep_def,
    proximalOp_fenchelConjugate_morozovDataFidelity hδ hσ]

/-- For `σ > 0` and `0 ≤ δ`, `condatVuMorozovSeq` equals `condatVuSeq` with
`H_{f^δ} = morozovDataFidelity fd δ`. -/
theorem condatVuMorozovSeq_eq_condatVuSeq (K : X →L[ℝ] Y) (R : X → EReal) (G : X → ℝ)
    (fd : Y) {δ : ℝ} (hδ : 0 ≤ δ) (τ : ℝ≥0) {σ : ℝ≥0} (hσ : 0 < σ) (w₀ : X × Y) (n : ℕ) :
    condatVuMorozovSeq K R G fd δ τ σ w₀ n =
      condatVuSeq K R G (morozovDataFidelity fd δ) τ σ w₀ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [condatVuMorozovSeq_succ, condatVuSeq_succ, ih,
        condatVuMorozovStep_eq_condatVuStep _ _ _ _ hδ _ hσ]

/-- Dual iterate update of accelerated PDHG specialized to Morozov regularization. -/
theorem accV_morozovDataFidelity_succ (K : X →L[ℝ] Y) (R : X → EReal) (fd : Y) {δ : ℝ}
    (hδ : 0 ≤ δ) {τ₀ σ₀ γ : ℝ} (hτ₀ : 0 < τ₀) (hσ₀ : 0 < σ₀) (hγ : 0 < γ)
    (u₀ : X) (v₀ : Y) (k : ℕ) :
    let Hfs_conj := fenchelConjugate (innerₗ Y) (morozovDataFidelity fd δ)
    let σk := accSigma τ₀ σ₀ γ k
    let z := accV K R Hfs_conj τ₀ σ₀ γ u₀ v₀ k +
      σk • K (accUTilde K R Hfs_conj τ₀ σ₀ γ u₀ v₀ k) - σk • fd
    accV K R Hfs_conj τ₀ σ₀ γ u₀ v₀ (k + 1) = max (1 - σk * δ / ‖z‖) 0 • z := by
  intro Hfs_conj σk z
  have hσk := accSigma_pos hτ₀ hσ₀ hγ k
  rw [accV_succ,
    proximalOp_fenchelConjugate_morozovDataFidelity hδ (Real.toNNReal_pos.2 hσk),
    Real.coe_toNNReal _ hσk.le]

/-- Instantiated ergodic Bregman convergence bound for the Morozov Condat–Vũ iteration
(`C = 2`). -/
theorem condatVuMorozovSeq_ergodic_error_bound {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {f fd : Y} {L : ℝ} {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (hR : InGamma0 R)
    (hG : IsExpSmooth G 2 L) (hstep : (τ : ℝ) * ((σ : ℝ) * ‖K‖ ^ 2 + L) < 1)
    {uDag : X} {vDag : Y} {δ : ℝ} (hKu : K uDag = f) (hnoise : ‖f - fd‖ ≤ δ)
    (hSC : SourceCondition K R G uDag vDag) (w₀ : X × Y) :
    ∃ ν > 0, ν < (σ : ℝ)⁻¹ ∧
      ∃ ζd ∈ subdifferential (innerₗ Y)
          (fenchelConjugate (innerₗ Y) (morozovDataFidelity fd δ)) vDag,
        ∀ ⦃n : ℕ⦄, 1 ≤ n →
          let w := condatVuMorozovSeq K R G fd δ τ σ w₀
          let uBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1
          let vBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).2
          R uBar ≠ ⊤ ∧ (R uBar + (G uBar : EReal)) ≠ ⊤ ∧
            bregmanDiv (innerₗ X) (fun z ↦ R z + (G z : EReal)) (-(adjoint K vDag)) uBar uDag +
              bregmanDiv (innerₗ Y) (fenchelConjugate (innerₗ Y) (morozovDataFidelity fd δ))
                ζd vBar vDag ≤
              (n : ℝ)⁻¹ * bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀ +
                (4 / ν) * δ ^ 2 * ((n : ℝ) + 1) +
                2 * δ * Real.sqrt (2 * bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ))
                  (uDag, vDag) w₀ / ν) := by
  have hδ : 0 ≤ δ := (norm_nonneg (f - fd)).trans hnoise
  have hA7' := anchoredSubdiffNoiseBound_morozovDataFidelity K hKu vDag
    (fun k ↦ (condatVuSeq K R G (morozovDataFidelity fd δ) τ σ w₀ k).2) hδ hnoise
  obtain ⟨ν, hν, hν_lt, ζd, hζd, hbound⟩ := condatVuSeq_ergodic_error_bound hτ hσ hR
    (inGamma0_morozovDataFidelity hδ) hG hstep hδ hSC w₀ hA7'
  refine ⟨ν, hν, hν_lt, ζd, hζd, fun n hn ↦ ?_⟩
  obtain ⟨hR_bar, hRG_bar, _, hle⟩ := hbound hn
  have hseq : ∀ k, condatVuMorozovSeq K R G fd δ τ σ w₀ k =
      condatVuSeq K R G (morozovDataFidelity fd δ) τ σ w₀ k :=
    condatVuMorozovSeq_eq_condatVuSeq K R G fd hδ τ hσ w₀
  simp only [hseq]
  refine ⟨hR_bar, hRG_bar, ?_⟩
  simpa only [show (2 : ℝ) ^ 2 / ν = 4 / ν by norm_num, mul_assoc] using hle

/-- Instantiated ergodic Bregman convergence bound for the Morozov Condat–Vũ iteration derived via
`(A8)`, simplifying the LHS to the primal Bregman divergence (`C = 2`). -/
theorem condatVuMorozovSeq_ergodic_error_bound_of_A8 {K : X →L[ℝ] Y} {R : X → EReal}
    {G : X → ℝ} {f fd : Y} {L : ℝ} {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (hR : InGamma0 R)
    (hG : IsExpSmooth G 2 L) (hstep : (τ : ℝ) * ((σ : ℝ) * ‖K‖ ^ 2 + L) < 1)
    {uDag : X} {vDag : Y} {δ : ℝ} (hKu : K uDag = f) (hnoise : ‖f - fd‖ ≤ δ)
    (hSC : SourceCondition K R G uDag vDag) (w₀ : X × Y) :
    ∃ ν > 0, ν < (σ : ℝ)⁻¹ ∧ ∀ ⦃n : ℕ⦄, 1 ≤ n →
      let w := condatVuMorozovSeq K R G fd δ τ σ w₀
      let uBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1
      R uBar ≠ ⊤ ∧ (R uBar + (G uBar : EReal)) ≠ ⊤ ∧
        bregmanDiv (innerₗ X) (fun z ↦ R z + (G z : EReal)) (-(adjoint K vDag)) uBar uDag ≤
          (n : ℝ)⁻¹ * bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ)) (uDag, vDag) w₀ +
            (4 / ν) * δ ^ 2 * ((n : ℝ) + 1) +
            2 * δ * Real.sqrt (2 * bregmanDivergence (condatVuB K G (τ : ℝ) (σ : ℝ))
              (uDag, vDag) w₀ / ν) := by
  have hδ : 0 ≤ δ := (norm_nonneg (f - fd)).trans hnoise
  have hA8 := dualDiffNoiseBound_morozovDataFidelity vDag
    (fun k ↦ (condatVuSeq K R G (morozovDataFidelity fd δ) τ σ w₀ k).2) hδ hnoise
  have hKu_sub : K uDag ∈ subdifferential (innerₗ Y)
      (fenchelConjugate (innerₗ Y) (exactDataFidelity f)) vDag := by
    rw [subdifferential_fenchelConjugate_exactDataFidelity, Set.mem_singleton_iff, hKu]
  obtain ⟨ν, hν, hν_lt, hbound⟩ := condatVuSeq_ergodic_error_bound_of_A8 hτ hσ
    (inGamma0_exactDataFidelity f) (inGamma0_morozovDataFidelity hδ) hR hG hstep hδ hSC
    hKu_sub w₀ hA8
  refine ⟨ν, hν, hν_lt, fun n hn ↦ ?_⟩
  obtain ⟨hR_bar, hRG_bar, _, _, hle⟩ := hbound hn
  have hseq : ∀ k, condatVuMorozovSeq K R G fd δ τ σ w₀ k =
      condatVuSeq K R G (morozovDataFidelity fd δ) τ σ w₀ k :=
    condatVuMorozovSeq_eq_condatVuSeq K R G fd hδ τ hσ w₀
  rw [hKu, bregmanDiv_fenchelConjugate_exactDataFidelity, add_zero] at hle
  simp only [hseq]
  refine ⟨hR_bar, hRG_bar, ?_⟩
  simpa only [show (2 : ℝ) ^ 2 / ν = 4 / ν by norm_num, mul_assoc] using hle

/-- Instantiated `O(δ)` ergodic stopping-rule convergence rate (`n_δ = ⌈c / δ⌉`) for the Morozov
Condat–Vũ iteration. -/
theorem condatVuMorozovSeq_ergodic_stopping_rule {K : X →L[ℝ] Y} {R : X → EReal} {G : X → ℝ}
    {f : Y} (fdFun : ℝ → Y) {L : ℝ} {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (hR : InGamma0 R)
    (hG : IsExpSmooth G 2 L) (hstep : (τ : ℝ) * ((σ : ℝ) * ‖K‖ ^ 2 + L) < 1)
    {uDag : X} {vDag : Y} {c : ℝ} (hc : 0 < c) (hKu : K uDag = f)
    (hnoise : ∀ δ, 0 < δ → ‖f - fdFun δ‖ ≤ δ)
    (hSC : SourceCondition K R G uDag vDag) (w₀ : X × Y) :
    ∃ ζd : ℝ → Y,
      (∀ δ, 0 < δ → ζd δ ∈ subdifferential (innerₗ Y)
        (fenchelConjugate (innerₗ Y) (morozovDataFidelity (fdFun δ) δ)) vDag) ∧
      (fun δ : ℝ ↦ let n := Nat.ceil (c / δ)
        let w := condatVuMorozovSeq K R G (fdFun δ) δ τ σ w₀
        let uBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).1
        let vBar := (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (w k).2
        bregmanDiv (innerₗ X) (fun z ↦ R z + (G z : EReal)) (-(adjoint K vDag)) uBar uDag +
          bregmanDiv (innerₗ Y) (fenchelConjugate (innerₗ Y) (morozovDataFidelity (fdFun δ) δ))
            (ζd δ) vBar vDag) =O[𝓝[>] (0 : ℝ)] (fun δ : ℝ ↦ δ) := by
  obtain ⟨ζd, hζd, hbig⟩ := condatVuSeq_ergodic_stopping_rule
    (fun δ ↦ morozovDataFidelity (fdFun δ) δ) hτ hσ hR hG hstep two_pos hSC w₀
    (fun δ hδ ↦ inGamma0_morozovDataFidelity hδ.le)
    (fun δ hδ ↦ anchoredSubdiffNoiseBound_morozovDataFidelity K hKu vDag _ hδ.le (hnoise δ hδ)) hc
  refine ⟨ζd, hζd, hbig.congr' (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦ ?_)
    EventuallyEq.rfl⟩
  simp only [condatVuMorozovSeq_eq_condatVuSeq K R G (fdFun δ) hδ.le τ hσ w₀]

/-- Instantiated uniform asymptotic error estimate for accelerated PDHG under Morozov
regularization (`C = 2`, `G = 0`). -/
theorem accPDHG_morozov_asymp_bound {K : X →L[ℝ] Y} {R : X → EReal} {γ : ℝ}
    (hR : InGamma0 R) (hR_sc : IsStronglyConvexSubgrad R γ)
    {f : Y} {uDag : X} {vDag : Y}
    (hSC : SourceCondition K R (fun _ ↦ 0) uDag vDag) (hKu : K uDag = f)
    {τ₀ σ₀ : ℝ} (hτ₀ : 0 < τ₀) (hσ₀ : 0 < σ₀) (hstep : τ₀ * σ₀ * ‖K‖ ^ 2 < 1)
    (u₀ : X) (v₀ : Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (fd : Y) (δ : ℝ), ‖f - fd‖ ≤ δ → ∀ n : ℕ, N₀ ≤ n →
      let u := accU K R (fenchelConjugate (innerₗ Y) (morozovDataFidelity fd δ))
        τ₀ σ₀ γ u₀ v₀
      let β := accBeta K τ₀ σ₀
      let D₀ := ‖vDag - v₀‖ ^ 2 / (σ₀ * τ₀) + ‖uDag - u₀‖ ^ 2 / τ₀ ^ 2
      ‖uDag - u n‖ ^ 2 ≤ (1 + ε) * accAsympBound 2 γ β D₀ δ n := by
  obtain ⟨N₀, hN₀, hbound⟩ := acc_primal_error_asymp_bound K hR (inGamma0_exactDataFidelity f)
    hR_sc hSC (exact_data_subdiff_incl hKu vDag) hτ₀ hσ₀ hstep u₀ v₀ hε
  refine ⟨N₀, hN₀, fun fd δ hnoise n hn ↦ ?_⟩
  have hδ : 0 ≤ δ := (norm_nonneg (f - fd)).trans hnoise
  exact hbound (morozovDataFidelity fd δ) 2 δ (inGamma0_morozovDataFidelity hδ) hδ
    (noisyDualStability_morozovDataFidelity _ vDag hδ hnoise) n hn

/-- Instantiated `O(δ)` stopping-rule rate for accelerated PDHG under Morozov regularization. -/
theorem accPDHG_morozov_stopping_rule_isBigO {K : X →L[ℝ] Y} {R : X → EReal} {γ : ℝ}
    (hR : InGamma0 R) (hR_sc : IsStronglyConvexSubgrad R γ)
    {f : Y} {uDag : X} {vDag : Y}
    (hSC : SourceCondition K R (fun _ ↦ 0) uDag vDag) (hKu : K uDag = f)
    {τ₀ σ₀ : ℝ} (hτ₀ : 0 < τ₀) (hσ₀ : 0 < σ₀) (hstep : τ₀ * σ₀ * ‖K‖ ^ 2 < 1)
    (u₀ : X) (v₀ : Y) (fdFun : ℝ → Y) (nFun : ℝ → ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hnoise : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖f - fdFun δ‖ ≤ δ)
    (hrule : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      c₁ / Real.sqrt δ ≤ (nFun δ : ℝ) ∧ (nFun δ : ℝ) ≤ c₂ / Real.sqrt δ) :
    (fun δ ↦ ‖uDag - accU K R (fenchelConjugate (innerₗ Y) (morozovDataFidelity (fdFun δ) δ))
      τ₀ σ₀ γ u₀ v₀ (nFun δ)‖ ^ 2) =O[𝓝[>] (0 : ℝ)] id :=
  acc_primal_stopping_rule_isBigO K hR (inGamma0_exactDataFidelity f) hR_sc hSC
    (exact_data_subdiff_incl hKu vDag) hτ₀ hσ₀ hstep u₀ v₀
    (fun δ ↦ morozovDataFidelity (fdFun δ) δ) 2 nFun hc₁
    ((hnoise.and self_mem_nhdsWithin).mono fun δ ⟨h, hδ⟩ ↦
      ⟨inGamma0_morozovDataFidelity (fd := fdFun δ) (le_of_lt hδ),
        noisyDualStability_morozovDataFidelity _ vDag (le_of_lt hδ) h⟩)
    hrule

end MorozovAlgAndConvergence

end MorozovRegularization

end Papers.arxiv_2608_27106

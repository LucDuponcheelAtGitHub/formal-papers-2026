module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arushi Arushi, Naresh Kumar, "A High-Order
   Conformal FEM for Multidimensional Nonlinear Collisional Breakage Equations: Analysis and
   Computation", arXiv:2604.10613v1, https://arxiv.org/abs/2604.10613. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.LagrangeProjection
public import Papers.arxiv_2604_10613.FullyDiscreteStability
public import Papers.arxiv_2604_10613.SemidiscreteError
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fully Discrete $\mathrm{BDF}2$ Convergence Analysis

Optimal $O(h^{2(s+1)} + \tau^4)$ squared $L^2(\mathcal{D})$ convergence estimates for the fully
discrete $\mathrm{BDF}2$ Galerkin scheme (`IsBDF2Solution`) under standard Lean axioms.

## Main declarations
- Domain transport & projection intertwining: `truncL2Equiv_norm`, `truncL2Equiv_inner`,
  `starProjection_truncLagrangeL2Submodule_apply`.
- Vector-valued integration by parts & temporal truncation errors:
  `integral_deriv_smul_eq_sub`, `backwardEulerDiff_truncation_error_sq_le`,
  `backwardEulerDiff_truncation_error_weighted_sq_le`, `bdf2Diff_truncation_error_eq`,
  `bdf2Diff_truncation_error_sq_le`, `sum_bdf2Diff_truncation_error_sq_le`.
- Spatial $L^2$-projection error & time-difference bounds: `lagrangeL2Proj_error_sq_le`,
  `backwardEulerDiff_lagrangeL2Proj_error_weighted_sq_le`,
  `sum_bdf2Diff_lagrangeL2Proj_error_sq_le`.
- Discrete Grönwall & Theorem 4.2 convergence: `discrete_gronwall_le_of_step_le`,
  `bdf2_convergence_weak_top_sq_le`, `bdf2_convergence_weak_top_degree_sq_le`,
  `bdf2_convergence_weak_top_bootstrap_sq_le`, `bdf2_convergence_sq_le`,
  `bdf2_convergence_top_degree_sq_le`, `bdf2_convergence_bootstrap_sq_le`.

## Source correspondence
- `arXiv:2604.10613v1` (`NCFE.tex`, Section 4.1, Theorem 4.2,
  lines 1162–1376): error splitting $U_h^n - u^n = \theta^n + \eta^n$, step-1 backward Euler
  and $\mathrm{BDF}2$ Taylor truncation errors, spatial $L^2$-projection difference bounds
  Eqs. (15)–(16), discrete Grönwall lemma, and $O(h^{2(s+1)} + \tau^4)$ bounds.

## Formalization Notes
- `arXiv:2604.10613v1`, Theorem 4.2 (`NCFE.tex`, lines 1171–1184): requires bounding discrete
  iterates on a ball $\|U_h^m\| \le R$ (to avoid parasitic $O(1/\tau)$ roots of the quadratic
  system; closed unconditionally via `bdf2_convergence_bootstrap_sq_le`) and reconciles the
  assumed $H^{s+1}$ regularity ($s \in \{1, \dots, r\}$, extended to $0 \le s \le r$) with
  $h^{2(s+1)}$ instead of $h^{2(r+1)}$ (`README.md#formalization-notes` §6).
-/

public section

namespace Papers.arxiv_2604_10613

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Canonical $L^2(\mathcal{D})$ Transport and Orthogonal Projection Intertwining -/

section DomainAndTransport
variable {d : ℕ}

/-- Norm preservation for `truncL2Equiv`. -/
theorem truncL2Equiv_norm (xMax : Fin d → ℝ)
    (v : Lp ℝ 2 (volume.restrict (truncDomain xMax : Set Euc[d]))) :
    ‖truncL2Equiv xMax v‖ = ‖v‖ := (truncL2Equiv xMax).norm_map v

/-- Inner product preservation for `truncL2Equiv`. -/
theorem truncL2Equiv_inner (xMax : Fin d → ℝ)
    (v w : Lp ℝ 2 (volume.restrict (truncDomain xMax : Set Euc[d]))) :
    inner ℝ (truncL2Equiv xMax v) (truncL2Equiv xMax w) = inner ℝ v w :=
  (truncL2Equiv xMax).inner_map_map v w

/-- Orthogonal projection onto `truncLagrangeL2Submodule T r` intertwines `truncL2Equiv` with
`T.lagrangeL2Proj`. -/
theorem starProjection_truncLagrangeL2Submodule_apply {xMax : Fin d → ℝ}
    (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)) (r : ℕ)
    (v : Lp ℝ 2 (volume.restrict (truncDomain xMax : Set Euc[d]))) :
    (truncLagrangeL2Submodule T r).starProjection (truncL2Equiv xMax v) =
      truncL2Equiv xMax (T.lagrangeL2Proj (isBounded_truncDomain xMax) r v) := by
  let V_h := truncLagrangeL2Submodule T r; let hbd := isBounded_truncDomain xMax
  let w := truncL2Equiv xMax (T.lagrangeL2Proj hbd r v)
  let z := V_h.starProjection (truncL2Equiv xMax v) - w
  have hz : z ∈ V_h := V_h.sub_mem (V_h.starProjection_apply_mem _)
    ((mem_truncLagrangeL2Submodule_iff T).mpr (by simpa [w] using T.lagrangeL2Proj_mem hbd r v))
  refine sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ).mp ?_)
  rw [show inner ℝ z z = inner ℝ (truncL2Equiv xMax v - w) z -
        inner ℝ (truncL2Equiv xMax v - V_h.starProjection (truncL2Equiv xMax v)) z by
      rw [← inner_sub_left]; congr 1; dsimp [z]; abel,
    V_h.starProjection_inner_eq_zero _ z hz, sub_zero,
    show truncL2Equiv xMax v - w = truncL2Equiv xMax (v - T.lagrangeL2Proj hbd r v) by simp [w],
    ← (truncL2Equiv xMax).apply_symm_apply z, truncL2Equiv_inner]
  exact T.inner_sub_lagrangeL2Proj_eq_zero _ r v ((mem_truncLagrangeL2Submodule_iff T).mp hz)

end DomainAndTransport

/-! ### 2. Vector-Valued Integration by Parts and Temporal Truncation Errors -/

section TemporalTruncationError

private lemma integrableOn_of_hasWeakLineDerivOn_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w w' : ℝ → E} {T_time : ℝ}
    (hWeak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ w w' 1)
    (hT : 0 ≤ T_time) (hInt : IntervalIntegrable (fun s' ↦ ‖w' s'‖ ^ 2) volume 0 T_time) :
    IntegrableOn w' (Ioo 0 T_time) :=
  ((integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne).add
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp hInt)).mono'
    hWeak.locallyIntegrableOn_deriv.aestronglyMeasurable (Filter.Eventually.of_forall
      fun s' ↦ by dsimp; nlinarith [sq_nonneg (‖w' s'‖ - 1), norm_nonneg (w' s')])

private lemma integrableOn_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {w : ℝ → E} {T_time : ℝ} (hw : ContinuousOn w (Icc 0 T_time)) :
    IntegrableOn w (Ioo 0 T_time) :=
  (hw.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

private lemma intervalIntegrable_mono_Icc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {a b c d : ℝ} (hab : a ≤ b) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b)
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable f volume c d :=
  hf.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ hc) (uIcc_of_le hab ▸ hd))

private lemma sq_intervalIntegral_mul_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc a b)))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioc a b)))
    (hf2 : IntervalIntegrable (fun s ↦ f s ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun s ↦ g s ^ 2) volume a b) :
    (∫ s in a..b, f s * g s) ^ 2 ≤ (∫ s in a..b, f s ^ 2) * (∫ s in a..b, g s ^ 2) := by
  have hfg : IntervalIntegrable (fun s ↦ f s * g s) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hf2 hg2 ⊢
    refine (hf2.add hg2).mono' (hf.mul hg) (Filter.Eventually.of_forall fun s ↦ by
      rw [Pi.add_apply, Real.norm_eq_abs]
      nlinarith [sq_nonneg (|f s| - |g s|), abs_mul (f s) (g s), sq_abs (f s), sq_abs (g s)])
  set A := ∫ s in a..b, f s ^ 2; set B := ∫ s in a..b, f s * g s; set C := ∫ s in a..b, g s ^ 2
  have hQuad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    have hEq := intervalIntegral.integral_nonneg hab (μ := volume)
      fun s _ ↦ sq_nonneg (t * f s - g s)
    rwa [show (fun s ↦ (t * f s - g s) ^ 2) = fun s ↦ (t ^ 2 * f s ^ 2 - 2 * t * (f s * g s)) +
        g s ^ 2 from funext fun _ ↦ by ring,
      intervalIntegral.integral_add ((hf2.const_mul _).sub (hfg.const_mul _)) hg2,
      intervalIntegral.integral_sub (hf2.const_mul _) (hfg.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hEq
  rcases (intervalIntegral.integral_nonneg hab (μ := volume)
      fun s _ ↦ sq_nonneg (f s)).eq_or_lt with h0 | hP
  · have hA0 : A = 0 := h0.symm; suffices B = 0 by rw [this, hA0]; norm_num
    by_contra h; have hq := hQuad ((C + 1) / (2 * B))
    rw [hA0, mul_zero, zero_sub,
      show 2 * ((C + 1) / (2 * B)) * B = C + 1 by field_simp [h]] at hq; linarith
  · have hq := hQuad (B / A)
    rw [show (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A by
      field_simp [hP.ne']; ring] at hq
    exact ((div_le_iff₀ hP).mp (by linarith)).trans_eq (mul_comm C A)

private lemma sq_intervalIntegral_one_mul_le {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioc a b)))
    (hg2 : IntervalIntegrable (fun s ↦ g s ^ 2) volume a b) :
    (∫ s in a..b, g s) ^ 2 ≤ (b - a) * ∫ s in a..b, g s ^ 2 := by
  simpa using sq_intervalIntegral_mul_le hab (f := fun _ ↦ (1 : ℝ))
    aestronglyMeasurable_const hg (continuous_const.intervalIntegrable a b) hg2

private lemma norm_intervalIntegral_smul_le_const_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b M : ℝ} (hab : a ≤ b) (φ : ℝ → ℝ) {w : ℝ → E}
    (hφ : ContinuousOn φ (Icc a b)) (hw : IntervalIntegrable w volume a b)
    (hbd : ∀ s ∈ Icc a b, |φ s| ≤ M) : ‖∫ s in a..b, φ s • w s‖ ≤ M * ∫ s in a..b, ‖w s‖ := by
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab
    (hw.continuousOn_smul (by rwa [uIcc_of_le hab])).norm (hw.norm.const_mul M) fun s hs ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hbd s hs) (norm_nonneg _)

/-- Vector-valued integration by parts on `[a, b]` for functions with an integrable weak
derivative on `(a, b)` and continuous on `[a, b]`. -/
theorem integral_deriv_smul_eq_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {w w' : ℝ → E}
    (hw : ContinuousOn w (Icc a b))
    (hWeak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w w' 1)
    (hw' : IntegrableOn w' (Ioo a b)) :
    ∫ t in a..b, deriv φ t • w t = φ b • w b - φ a • w a - ∫ t in a..b, φ t • w' t := by
  have := hWeak.completeSpace
  have hL : IntervalIntegrable (fun t ↦ deriv φ t • w t) volume a b :=
    ((hφ.continuous_deriv le_rfl).continuousOn.smul
      (hw.mono (by rw [uIcc_of_le hab]))).intervalIntegrable
  have hR := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hw').continuousOn_smul
    hφ.continuous.continuousOn
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]; intro ℓ
  rw [← ℓ.intervalIntegral_comp_comm hL, map_sub, map_sub, map_smul, map_smul,
    ← ℓ.intervalIntegral_comp_comm hR]
  simpa only [Function.comp_def, map_smul] using (hWeak.clm_comp ℓ).integral_deriv_smul_eq_sub
    (ℓ.integrable_comp hw') (ℓ.continuous.comp_continuousOn hw) Filter.EventuallyEq.rfl hab hφ

private lemma ibp_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T_time a b : ℝ}
    {φ : ℝ → ℝ} {w w' : ℝ → E} (ha : a ∈ Icc 0 T_time) (hb : b ∈ Icc 0 T_time) (hab : a ≤ b)
    (hφ : ContDiff ℝ 1 φ) (hw : ContinuousOn w (Icc 0 T_time)) (hWeak : TauCeti.HasWeakLineDerivOn
      volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ w w' 1) (hw' : IntegrableOn w' (Ioo 0 T_time)) :
    ∫ t in a..b, deriv φ t • w t = φ b • w b - φ a • w a - ∫ t in a..b, φ t • w' t :=
  integral_deriv_smul_eq_sub hab hφ (hw.mono (Icc_subset_Icc ha.1 hb.2))
    (hWeak.mono (Ω' := ⟨Ioo a b, isOpen_Ioo⟩) (Ioo_subset_Ioo ha.1 hb.2))
    (hw'.mono_set (Ioo_subset_Ioo ha.1 hb.2))

private lemma ibp_linear_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T_time a b : ℝ}
    (c : ℝ) {w w' : ℝ → E} (ha : a ∈ Icc 0 T_time) (hb : b ∈ Icc 0 T_time) (hab : a ≤ b)
    (hw : ContinuousOn w (Icc 0 T_time)) (hWeak : TauCeti.HasWeakLineDerivOn volume
      ⟨Ioo 0 T_time, isOpen_Ioo⟩ w w' 1) (hw' : IntegrableOn w' (Ioo 0 T_time)) :
    ∫ s' in a..b, w s' = (b - c) • w b - (a - c) • w a - ∫ s' in a..b, (s' - c) • w' s' := by
  simpa [deriv_sub_const] using
    ibp_sub ha hb hab (φ := fun s' ↦ s' - c) (contDiff_id.sub contDiff_const) hw hWeak hw'

/-- Step-1 backward Euler temporal truncation error bound in $O(\tau)$:
$\|\delta_t u^1 - u_t(t^1)\|^2 \le \frac{\tau}{3} \int_0^{t^1} \|u_{tt}(s)\|^2\, ds$. -/
theorem backwardEulerDiff_truncation_error_sq_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u u_t u_tt : ℝ → E} {T_time : ℝ} {N : ℕ} (hT : 0 < T_time) (hN : 1 ≤ N)
    (hu : ContinuousOn u (Icc 0 T_time)) (hu_t : ContinuousOn u_t (Icc 0 T_time))
    (hu_tt : ContinuousOn u_tt (Icc 0 T_time))
    (hWeak1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u u_t 1)
    (hWeak2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_t u_tt 1) :
    ‖backwardEulerDiff (timeStep T_time N) (fun k ↦ u (timeNode T_time N k)) 1 -
        u_t (timeNode T_time N 1)‖ ^ 2 ≤
      (timeStep T_time N / 3) * ∫ s' in (0 : ℝ)..timeNode T_time N 1, ‖u_tt s'‖ ^ 2 := by
  have := hWeak1.completeSpace; let τ := timeStep T_time N; have hτ := timeStep_pos hT hN
  have ht₁ : timeNode T_time N 1 = τ := by simp [τ, timeNode_apply]
  have ht₁_mem : τ ∈ Icc 0 T_time := ht₁ ▸ timeNode_mem_Icc hT.le hN hN
  have hIBP := ibp_linear_sub 0 (left_mem_Icc.mpr hT.le) ht₁_mem hτ.le hu_t hWeak2
    (integrableOn_of_continuousOn_Icc hu_tt)
  simp only [sub_zero, zero_smul] at hIBP
  have hNorm : ‖backwardEulerDiff τ (fun k ↦ u (timeNode T_time N k)) 1 - u_t τ‖ ≤
      τ⁻¹ * ∫ s' in (0 : ℝ)..τ, s' * ‖u_tt s'‖ := by
    rw [backwardEulerDiff_apply, Nat.sub_self, timeNode_zero, ht₁,
      ← hWeak1.integral_eq_sub (integrableOn_of_continuousOn_Icc hu_t) hu
        Filter.EventuallyEq.rfl (left_mem_Icc.mpr hT.le) ht₁_mem,
      hIBP, smul_sub, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul, sub_sub_cancel_left,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ)]
    exact mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_integral_norm
      hτ.le).trans_eq (intervalIntegral.integral_congr fun s' hs' ↦ by
        rw [uIcc_of_le hτ.le] at hs'; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs'.1]))
      (inv_nonneg.mpr hτ.le)
  have hu_tt_τ := hu_tt.mono (Icc_subset_Icc le_rfl ht₁_mem.2)
  have hP2 := (continuous_pow 2).intervalIntegrable (μ := volume) 0 τ
  have hCS := sq_intervalIntegral_mul_le hτ.le (f := fun s : ℝ ↦ s)
    continuous_id.aestronglyMeasurable
    (hu_tt_τ.norm.intervalIntegrable_of_Icc hτ.le).1.aestronglyMeasurable hP2
    ((hu_tt_τ.norm.pow 2).intervalIntegrable_of_Icc hτ.le)
  rw [show (∫ s' in (0 : ℝ)..τ, s' ^ 2) = τ ^ 3 / 3 by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (b := τ) (f := fun x : ℝ ↦ x ^ 3 / 3)
      (fun s' _ ↦ by convert ((hasDerivAt_pow 3 s').div_const 3) using 1; push_cast; ring)
      hP2]; ring] at hCS
  rw [ht₁]; exact ((pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans <| (mul_pow _ _ 2).trans_le <|
    mul_le_mul_of_nonneg_left hCS (sq_nonneg _)).trans_eq (by dsimp [τ]; field_simp [hτ.ne'])

/-- Weighted step-1 backward Euler truncation error estimate in $O(\tau^4)$ via the $W^{1,1}$
pointwise bound on $u_{tt}$. -/
theorem backwardEulerDiff_truncation_error_weighted_sq_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u u_t u_tt u_ttt : ℝ → E} {T_time : ℝ} {N : ℕ} (hT : 0 < T_time)
    (hN : 1 ≤ N) (hu : ContinuousOn u (Icc 0 T_time)) (hu_t : ContinuousOn u_t (Icc 0 T_time))
    (hu_tt : ContinuousOn u_tt (Icc 0 T_time))
    (hWeak1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u u_t 1)
    (hWeak2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_t u_tt 1)
    (hWeak3 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_tt u_ttt 1)
    (hInt3 : IntervalIntegrable (fun s' ↦ ‖u_ttt s'‖ ^ 2) volume 0 T_time) :
    (timeStep T_time N) ^ 2 * ‖backwardEulerDiff (timeStep T_time N) (fun k ↦
        u (timeNode T_time N k)) 1 - u_t (timeNode T_time N 1)‖ ^ 2 ≤
      (2 / 3 * max T_time⁻¹ T_time) * (timeStep T_time N) ^ 4 * ((∫ s' in (0 : ℝ)..T_time,
        ‖u_tt s'‖ ^ 2) + ∫ s' in (0 : ℝ)..T_time, ‖u_ttt s'‖ ^ 2) := by
  let τ := timeStep T_time N; have hτ := timeStep_pos hT hN
  have ht₁ : timeNode T_time N 1 = τ := by simp [τ, timeNode_apply]
  have hτ_le : τ ≤ T_time := ht₁ ▸ (timeNode_mem_Icc hT.le hN hN).2
  have hu_ttt_int := integrableOn_of_hasWeakLineDerivOn_sq hWeak3 hT.le hInt3
  set I2 := ∫ s' in (0 : ℝ)..T_time, ‖u_tt s'‖ ^ 2
  set I3 := ∫ s' in (0 : ℝ)..T_time, ‖u_ttt s'‖ ^ 2
  have hCS2 : (T_time⁻¹ * ∫ s' in (0 : ℝ)..T_time, ‖u_tt s'‖) ^ 2 ≤ T_time⁻¹ * I2 :=
    (mul_pow _ _ 2).trans_le <| (mul_le_mul_of_nonneg_left (sq_intervalIntegral_one_mul_le hT.le
      (hu_tt.norm.intervalIntegrable_of_Icc hT.le).1.aestronglyMeasurable
      ((hu_tt.norm.pow 2).intervalIntegrable_of_Icc hT.le)) (sq_nonneg _)).trans_eq
      (by dsimp [I2]; rw [sub_zero]; field_simp [hT.ne'])
  have hCS3 : (∫ s' in (0 : ℝ)..T_time, ‖u_ttt s'‖) ^ 2 ≤ T_time * I3 := by
    simpa using sq_intervalIntegral_one_mul_le hT.le
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
        hu_ttt_int.norm).1.aestronglyMeasurable hInt3
  have hI2 : 0 ≤ I2 := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hI3 : 0 ≤ I3 := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hPt : ∀ s' ∈ Icc (0 : ℝ) τ, ‖u_tt s'‖ ^ 2 ≤ 2 * max T_time⁻¹ T_time * (I2 + I3) := by
    intro s' hs'
    have hW11 := hWeak3.norm_le_setAverage_add_integral hT hu_ttt_int hu_tt
      Filter.EventuallyEq.rfl ⟨hs'.1, hs'.2.trans hτ_le⟩
    simp_rw [setAverage_eq, show volume.real (Ioo (0 : ℝ) T_time) = T_time by
        simp [Measure.real, hT.le], smul_eq_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hT.le] at hW11
    nlinarith [pow_le_pow_left₀ (norm_nonneg (u_tt s')) hW11 2, sq_nonneg (T_time⁻¹ *
      (∫ s' in (0 : ℝ)..T_time, ‖u_tt s'‖) - ∫ s' in (0 : ℝ)..T_time, ‖u_ttt s'‖),
      le_max_left T_time⁻¹ T_time, le_max_right T_time⁻¹ T_time]
  have hIntTau : ∫ s' in (0 : ℝ)..τ, ‖u_tt s'‖ ^ 2 ≤ τ * (2 * max T_time⁻¹ T_time * (I2 + I3)) :=
    (intervalIntegral.integral_mono_on hτ.le (((hu_tt.mono (Icc_subset_Icc le_rfl hτ_le)).norm.pow
      2).intervalIntegrable_of_Icc hτ.le) (continuous_const.intervalIntegrable 0 τ) hPt).trans_eq
      (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])
  rw [ht₁]; exact (mul_le_mul_of_nonneg_left ((ht₁ ▸ backwardEulerDiff_truncation_error_sq_le
    hT hN hu hu_t hu_tt hWeak1 hWeak2).trans (mul_le_mul_of_nonneg_left hIntTau (by positivity)))
    (sq_nonneg τ)).trans_eq (by ring)

private lemma bdf2_nodes_setup {T_time : ℝ} {N n : ℕ} (hT : 0 < T_time) (hN : 1 ≤ N)
    (hn2 : 2 ≤ n) (hnN : n ≤ N) :
    let τ := timeStep T_time N; let a := timeNode T_time N (n - 2)
    let m := timeNode T_time N (n - 1); let b := timeNode T_time N n
    a ∈ Icc 0 T_time ∧ m ∈ Icc 0 T_time ∧ b ∈ Icc 0 T_time ∧
      m - a = τ ∧ b - m = τ ∧ b - a = 2 * τ ∧ a ≤ m ∧ m ≤ b := by
  have hτ := timeStep_pos hT hN
  have hm := timeNode_succ_sub T_time N (n - 2); have hb := timeNode_succ_sub T_time N (n - 1)
  rw [show n - 2 + 1 = n - 1 by omega] at hm; rw [show n - 1 + 1 = n by omega] at hb
  exact ⟨timeNode_mem_Icc hT.le hN (by omega), timeNode_mem_Icc hT.le hN (by omega),
    timeNode_mem_Icc hT.le hN hnN, hm, hb, by linarith, by linarith, by linarith⟩

/-- Exact integral remainder identity for the $\mathrm{BDF}2$ difference quotient at step
$2 \le n \le N$. -/
theorem bdf2Diff_truncation_error_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u u_t u_tt u_ttt : ℝ → E} {T_time : ℝ} {N n : ℕ} (hT : 0 < T_time) (hN : 1 ≤ N)
    (hn2 : 2 ≤ n) (hnN : n ≤ N) (hu : ContinuousOn u (Icc 0 T_time))
    (hu_t : ContinuousOn u_t (Icc 0 T_time)) (hu_tt : ContinuousOn u_tt (Icc 0 T_time))
    (hWeak1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u u_t 1)
    (hWeak2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_t u_tt 1)
    (hWeak3 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_tt u_ttt 1)
    (hInt3 : IntervalIntegrable (fun s' ↦ ‖u_ttt s'‖ ^ 2) volume 0 T_time) :
    (2 * timeStep T_time N) • (bdf2Diff (timeStep T_time N)
        (fun k ↦ u (timeNode T_time N k)) n - u_t (timeNode T_time N n)) =
      -((∫ s' in timeNode T_time N (n - 2)..timeNode T_time N (n - 1),
          ((1 / 2 : ℝ) * (s' - timeNode T_time N (n - 2)) ^ 2) • u_ttt s') +
        ∫ s' in timeNode T_time N (n - 1)..timeNode T_time N n,
          ((1 / 2 : ℝ) * (s' - timeNode T_time N (n - 2)) ^ 2 -
            2 * (s' - timeNode T_time N (n - 1)) ^ 2) • u_ttt s') := by
  let τ := timeStep T_time N; let a := timeNode T_time N (n - 2)
  let m := timeNode T_time N (n - 1); let b := timeNode T_time N n; have hτ := timeStep_pos hT hN
  obtain ⟨ha_mem, hm_mem, hb_mem, hm_sub, hb_sub, hba_sub, ham, hmb⟩ :=
    bdf2_nodes_setup hT hN hn2 hnN
  have hu_t_i := integrableOn_of_continuousOn_Icc hu_t
  have hu_tt_i := integrableOn_of_continuousOn_Icc hu_tt
  have hu_ttt_i := integrableOn_of_hasWeakLineDerivOn_sq hWeak3 hT.le hInt3
  have hds (c s' : ℝ) : HasDerivAt (fun x ↦ (x - c) ^ 2) (2 * (s' - c)) s' :=
    (((hasDerivAt_id s').sub_const c).pow 2).congr_deriv (by simp)
  have hIBP1 := ibp_linear_sub a ha_mem hm_mem ham hu_t hWeak2 hu_tt_i
  rw [sub_self, zero_smul, sub_zero, hm_sub] at hIBP1
  have hIBP2 := ibp_linear_sub (m + (1 / 3 : ℝ) * τ) hm_mem hb_mem hmb hu_t hWeak2 hu_tt_i
  simp_rw [sub_add_eq_sub_sub] at hIBP2
  rw [show b - m - (1 / 3 : ℝ) * τ = (2 / 3 : ℝ) * τ by linarith,
    show m - m - (1 / 3 : ℝ) * τ = -(1 / 3 : ℝ) * τ by ring] at hIBP2
  let φ₁ : ℝ → ℝ := fun s' ↦ (1 / 2 : ℝ) * (s' - a) ^ 2
  let φ₂ : ℝ → ℝ := fun s' ↦ (1 / 2 : ℝ) * (s' - a) ^ 2 - 2 * (s' - m) ^ 2
  have hIBP3 := ibp_sub ha_mem hm_mem ham (φ := φ₁) (by fun_prop) hu_tt hWeak3 hu_ttt_i
  have hIBP4 := ibp_sub hm_mem hb_mem hmb (φ := φ₂) (by fun_prop) hu_tt hWeak3 hu_ttt_i
  simp_rw [show ∀ s', deriv φ₁ s' = s' - a from fun s' ↦
    ((hds a s').const_mul (1 / 2 : ℝ)).deriv.trans (by ring)] at hIBP3
  rw [show φ₁ a = 0 by dsimp [φ₁]; ring,
    show φ₁ m = (1 / 2 : ℝ) * τ ^ 2 by dsimp [φ₁]; rw [hm_sub], zero_smul, sub_zero] at hIBP3
  simp_rw [show ∀ s', deriv φ₂ s' = -3 * ((s' - m) - (1 / 3 : ℝ) * τ) from fun s' ↦
    (((hds a s').const_mul (1 / 2 : ℝ)).sub ((hds m s').const_mul 2)).deriv.trans (by linarith),
    mul_smul] at hIBP4
  rw [intervalIntegral.integral_smul, neg_smul,
    show φ₂ b = 0 by dsimp [φ₂]; rw [hba_sub, hb_sub]; ring,
    show φ₂ m = (1 / 2 : ℝ) * τ ^ 2 by dsimp [φ₂]; rw [hm_sub, sub_self]; ring,
    zero_smul, zero_sub, sub_eq_add_neg, ← neg_add, neg_inj] at hIBP4
  change _ = -((∫ s' in a..m, φ₁ s' • u_ttt s') + ∫ s' in m..b, φ₂ s' • u_ttt s')
  rw [bdf2Diff_apply, smul_sub, smul_smul, mul_inv_cancel₀ (by positivity), one_smul,
    show (3 : ℝ) • u b - (4 : ℝ) • u m + u a = (3 : ℝ) • (u b - u m) - (u m - u a) by module,
    ← hWeak1.integral_eq_sub hu_t_i hu Filter.EventuallyEq.rfl hm_mem hb_mem, hIBP2, smul_sub,
    smul_sub, smul_smul, smul_smul, show (3 : ℝ) * ((2 / 3 : ℝ) * τ) = 2 * τ by ring,
    show (3 : ℝ) * (-(1 / 3 : ℝ) * τ) = -τ by ring, neg_smul, sub_neg_eq_add, hIBP4,
    ← hWeak1.integral_eq_sub hu_t_i hu Filter.EventuallyEq.rfl ha_mem hm_mem, hIBP1, hIBP3]; abel

/-- Pointwise step-$n$ ($2 \le n \le N$) $\mathrm{BDF}2$ temporal truncation error bound:
$\|D_t^{(2)} u^n - u_t(t^n)\|^2 \le 8 \tau^3 \int_{t^{n-2}}^{t^n} \|u_{ttt}(s)\|^2\, ds$. -/
theorem bdf2Diff_truncation_error_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u u_t u_tt u_ttt : ℝ → E} {T_time : ℝ} {N n : ℕ} (hT : 0 < T_time) (hN : 1 ≤ N)
    (hn2 : 2 ≤ n) (hnN : n ≤ N) (hu : ContinuousOn u (Icc 0 T_time))
    (hu_t : ContinuousOn u_t (Icc 0 T_time)) (hu_tt : ContinuousOn u_tt (Icc 0 T_time))
    (hWeak1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u u_t 1)
    (hWeak2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_t u_tt 1)
    (hWeak3 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_tt u_ttt 1)
    (hInt3 : IntervalIntegrable (fun s' ↦ ‖u_ttt s'‖ ^ 2) volume 0 T_time) :
    ‖bdf2Diff (timeStep T_time N) (fun k ↦ u (timeNode T_time N k)) n - u_t
        (timeNode T_time N n)‖ ^ 2 ≤ 8 * (timeStep T_time N) ^ 3 *
      ∫ s' in timeNode T_time N (n - 2)..timeNode T_time N n, ‖u_ttt s'‖ ^ 2 := by
  let τ := timeStep T_time N; let a := timeNode T_time N (n - 2)
  let m := timeNode T_time N (n - 1); let b := timeNode T_time N n; have hτ := timeStep_pos hT hN
  obtain ⟨ha_mem, hm_mem, hb_mem, _, _, hba_sub, ham, hmb⟩ := bdf2_nodes_setup hT hN hn2 hnN
  have hu_ttt_ii : IntervalIntegrable u_ttt volume 0 T_time :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
      (integrableOn_of_hasWeakLineDerivOn_sq hWeak3 hT.le hInt3)
  have hNormLe : ‖bdf2Diff τ (fun k ↦ u (timeNode T_time N k)) n - u_t b‖ ≤
      τ * ∫ s' in a..b, ‖u_ttt s'‖ := by
    have hI1 := norm_intervalIntegral_smul_le_const_mul ham (M := 2 * τ ^ 2)
      (fun s' ↦ (1 / 2 : ℝ) * (s' - a) ^ 2) (by fun_prop)
      (intervalIntegrable_mono_Icc hT.le ha_mem hm_mem hu_ttt_ii) fun s' hs' ↦ by
        rw [abs_of_nonneg (by positivity)]
        nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr hs'.1)
          (show s' - a ≤ τ by linarith [hs'.2]) 2]
    have hI2 := norm_intervalIntegral_smul_le_const_mul hmb (M := 2 * τ ^ 2)
      (fun s' ↦ (1 / 2 : ℝ) * (s' - a) ^ 2 - 2 * (s' - m) ^ 2) (by fun_prop)
      (intervalIntegrable_mono_Icc hT.le hm_mem hb_mem hu_ttt_ii) fun s' hs' ↦ by
        refine abs_le.mpr ⟨?_, ?_⟩
        · nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr hs'.1)
            (show s' - m ≤ τ by linarith [hs'.2]) 2, sq_nonneg (s' - a)]
        · nlinarith [pow_le_pow_left₀ (show 0 ≤ s' - a by linarith [hs'.1])
            (show s' - a ≤ 2 * τ by linarith [hs'.2]) 2, sq_nonneg (s' - m)]
    have hAdj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mono_Icc hT.le ha_mem hm_mem hu_ttt_ii).norm
      (intervalIntegrable_mono_Icc hT.le hm_mem hb_mem hu_ttt_ii).norm
    have hEq := congrArg norm (bdf2Diff_truncation_error_eq hT hN hn2 hnN hu hu_t hu_tt
      hWeak1 hWeak2 hWeak3 hInt3)
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * τ)] at hEq
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * τ)
    linarith [hEq ▸ norm_add_le _ _, show 2 * τ ^ 2 * (∫ s' in a..m, ‖u_ttt s'‖) +
      2 * τ ^ 2 * (∫ s' in m..b, ‖u_ttt s'‖) = (2 * τ) * (τ * ∫ s' in a..b, ‖u_ttt s'‖) by
        rw [← mul_add, hAdj]; ring]
  have hCS := sq_intervalIntegral_one_mul_le (ham.trans hmb) (intervalIntegrable_mono_Icc hT.le
    ha_mem hb_mem hu_ttt_ii).norm.1.aestronglyMeasurable
    (intervalIntegrable_mono_Icc hT.le ha_mem hb_mem hInt3)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hNormLe 2, hCS.trans_eq (by rw [hba_sub]),
    pow_nonneg hτ.le 3, intervalIntegral.integral_nonneg (ham.trans hmb) (μ := volume)
      fun s' _ ↦ sq_nonneg ‖u_ttt s'‖]

private lemma sum_Icc_two_intervalIntegral_le {T_time : ℝ} {N : ℕ} (hT : 0 < T_time)
    (hN : 1 ≤ N) {f : ℝ → ℝ} (hf_nn : ∀ s', 0 ≤ f s')
    (hf_int : IntervalIntegrable f volume 0 T_time) :
    ∑ n ∈ Finset.Icc 2 N, ∫ s' in timeNode T_time N (n - 2)..timeNode T_time N n, f s' ≤
      2 * ∫ s' in (0 : ℝ)..T_time, f s' := by
  have hSub (k l : ℕ) (hkN : k ≤ N) (hlN : l ≤ N) := intervalIntegrable_mono_Icc hT.le
    (timeNode_mem_Icc hT.le hN hkN) (timeNode_mem_Icc hT.le hN hlN) hf_int
  have hInd : ∀ M ≤ N, ∑ n ∈ Finset.Icc 2 M,
      ∫ s' in timeNode T_time N (n - 2)..timeNode T_time N n, f s' ≤
        (∫ s' in (0 : ℝ)..timeNode T_time N (M - 1), f s') +
          ∫ s' in (0 : ℝ)..timeNode T_time N M, f s' := fun M ↦ by
    induction M with | zero => simp | succ M ih =>
      intro hM1; rcases Nat.eq_zero_or_pos M with rfl | hMpos
      · simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 < 2), Finset.sum_empty,
          Nat.sub_self, timeNode_zero, intervalIntegral.integral_same, zero_add]
        exact intervalIntegral.integral_nonneg (timeNode_mem_Icc hT.le hN hM1).1 fun _ _ ↦ hf_nn _
      · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ M + 1), Nat.add_sub_cancel,
          show M + 1 - 2 = M - 1 by omega]
        have h0 (k : ℕ) (hk : k ≤ N) := timeNode_zero T_time N ▸ hSub 0 k (Nat.zero_le N) hk
        have h1 := hSub (M - 1) M (by omega) (by omega); have h2 := hSub M (M + 1) (by omega) hM1
        linarith [ih (Nat.le_of_succ_le hM1), intervalIntegral.integral_add_adjacent_intervals
          h1 h2, intervalIntegral.integral_add_adjacent_intervals (h0 (M - 1) (by omega)) h1,
          intervalIntegral.integral_add_adjacent_intervals (h0 M (by omega)) h2]
  have hEnd := hInd N le_rfl; rw [timeNode_self (by omega)] at hEnd
  linarith [hEnd, intervalIntegral.integral_mono_interval (le_refl 0)
    (timeNode_mem_Icc hT.le hN (Nat.sub_le N 1)).1 (timeNode_mem_Icc hT.le hN (Nat.sub_le N 1)).2
    (Filter.Eventually.of_forall hf_nn) hf_int]

/-- Finite-overlap summed $\mathrm{BDF}2$ temporal truncation error bound: $\tau \sum_{n=2}^N
\|D_t^{(2)} u^n - u_t(t^n)\|^2 \le 16 \tau^4 \int_0^T \|u_{ttt}(s)\|^2\, ds$. -/
theorem sum_bdf2Diff_truncation_error_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u u_t u_tt u_ttt : ℝ → E} {T_time : ℝ} {N : ℕ} (hT : 0 < T_time) (hN : 1 ≤ N)
    (hu : ContinuousOn u (Icc 0 T_time)) (hu_t : ContinuousOn u_t (Icc 0 T_time))
    (hu_tt : ContinuousOn u_tt (Icc 0 T_time))
    (hWeak1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u u_t 1)
    (hWeak2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_t u_tt 1)
    (hWeak3 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_tt u_ttt 1)
    (hInt3 : IntervalIntegrable (fun s' ↦ ‖u_ttt s'‖ ^ 2) volume 0 T_time) :
    (timeStep T_time N) * ∑ n ∈ Finset.Icc 2 N, ‖bdf2Diff (timeStep T_time N) (fun k ↦
        u (timeNode T_time N k)) n - u_t (timeNode T_time N n)‖ ^ 2 ≤
      16 * (timeStep T_time N) ^ 4 * ∫ s' in (0 : ℝ)..T_time, ‖u_ttt s'‖ ^ 2 := by
  let τ := timeStep T_time N; have hτ := timeStep_pos hT hN
  have hSum_le := ((Finset.sum_le_sum fun n hn ↦ bdf2Diff_truncation_error_sq_le hT hN
    (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2 hu hu_t hu_tt hWeak1 hWeak2 hWeak3
    hInt3).trans_eq (by rw [← Finset.mul_sum])).trans (mul_le_mul_of_nonneg_left
      (sum_Icc_two_intervalIntegral_le hT hN (fun s' ↦ sq_nonneg ‖u_ttt s'‖) hInt3)
      (by positivity : 0 ≤ 8 * τ ^ 3))
  exact (mul_le_mul_of_nonneg_left hSum_le hτ.le).trans_eq (by ring)

end TemporalTruncationError

/-! ### 3. Spatial $L^2$-Projection Error and Time-Difference Bounds -/

section SpatialProjectionTimeBounds

private noncomputable def projErrCLM {d : ℕ} {xMax : Fin d → ℝ}
    (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)) (r s : ℕ) :
    TauCeti.Wkp volume (truncDomain xMax) 2 (s + 1) →L[ℝ] TruncL2 xMax :=
  (truncL2Equiv xMax).toLinearIsometry.toContinuousLinearMap.comp
    ((T.lagrangeL2Proj (isBounded_truncDomain xMax) r - .id ℝ _).comp
      (TauCeti.Wkp.valueL (s + 1)))

private lemma projErrCLM_apply {d : ℕ} {xMax : Fin d → ℝ}
    (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)) (r s : ℕ)
    (w : TauCeti.Wkp volume (truncDomain xMax) 2 (s + 1)) : projErrCLM T r s w =
      (truncLagrangeL2Submodule T r).starProjection
          (truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) w)) -
        truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) w) := by
  simp only [projErrCLM, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [TauCeti.Wkp.valueL_apply, map_sub, starProjection_truncLagrangeL2Submodule_apply]

private lemma lagrangeProj_err_const {d : ℕ} (hd : 0 < d) {γ₁ γ₂ c_reg : ℝ} (hγ₁ : 0 < γ₁)
    (hγ₁₂ : γ₁ ≤ γ₂) (hcreg : 0 < c_reg) (r s : ℕ) (hr : 1 ≤ r) (hs : s ≤ r) :
    ∃ C > 0, ∀ {xMax : Fin d → ℝ} (T : FiniteElement.SimplicialTriangulation d
      (truncDomain xMax)), T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg → ∀ w :
      TauCeti.Wkp volume (truncDomain xMax) 2 (s + 1),
      ‖projErrCLM T r s w‖ ≤ C * T.meshSize ^ (s + 1) * ‖w‖ := by
  obtain ⟨C, hC, hbd⟩ := FiniteElement.SimplicialTriangulation.exists_lagrangeL2Proj_norm_error_le
    hd hγ₁ hγ₁₂ hcreg r s hr hs
  refine ⟨C, hC, fun {xMax} T hreg w ↦ ?_⟩
  rw [projErrCLM_apply, starProjection_truncLagrangeL2Submodule_apply, ← map_sub,
    truncL2Equiv_norm, norm_sub_rev]
  exact hbd (truncDomain xMax) (isBounded_truncDomain xMax) (convex_truncDomain xMax) T hreg w

private lemma projErrCLM_sub_sq_le {d : ℕ} (hd : 0 < d) {xMax : Fin d → ℝ}
    (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)) {r s : ℕ} {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hbd : ∀ w : TauCeti.Wkp volume (truncDomain xMax) 2 (s + 1),
      ‖projErrCLM T r s w‖ ≤ C₀ * T.meshSize ^ (s + 1) * ‖w‖) {T_time a b : ℝ} (hT : 0 < T_time)
    (ha : a ∈ Icc 0 T_time) (hb : b ∈ Icc 0 T_time) (hab : a ≤ b)
    {u_wkp u_t_wkp : ℝ → TauCeti.Wkp volume (truncDomain xMax) 2 (s + 1)}
    (hu_cont : ContinuousOn u_wkp (Icc 0 T_time))
    (hWeak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_wkp u_t_wkp 1)
    (hInt : IntervalIntegrable (fun s' ↦ ‖u_t_wkp s'‖ ^ 2) volume 0 T_time) :
    ‖projErrCLM T r s (u_wkp b) - projErrCLM T r s (u_wkp a)‖ ^ 2 ≤
      C₀ ^ 2 * T.meshSize ^ (2 * (s + 1)) * (b - a) * ∫ s' in a..b, ‖u_t_wkp s'‖ ^ 2 := by
  have hm_nn := (T.meshSize_pos hd).le
  have hu_t_int := integrableOn_of_hasWeakLineDerivOn_sq hWeak hT.le hInt
  have hNorm : ‖projErrCLM T r s (u_wkp b) - projErrCLM T r s (u_wkp a)‖ ≤
      C₀ * T.meshSize ^ (s + 1) * ∫ s' in a..b, ‖u_t_wkp s'‖ := by
    rw [← map_sub, ← hWeak.integral_eq_sub hu_t_int hu_cont Filter.EventuallyEq.rfl ha hb]
    exact (hbd _).trans (mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm hab) (by positivity))
  have hCS := sq_intervalIntegral_one_mul_le hab (intervalIntegrable_mono_Icc hT.le ha hb
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
      hu_t_int.norm)).1.aestronglyMeasurable (intervalIntegrable_mono_Icc hT.le ha hb hInt)
  exact ((pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans_eq (by rw [mul_pow, mul_pow, ← pow_mul,
    show (s + 1) * 2 = 2 * (s + 1) by ring])).trans
    ((mul_le_mul_of_nonneg_left hCS (by positivity)).trans_eq (by ring))

/-- Optimal $O(h^{2(s+1)})$ squared $L^2(\mathcal{D})$-projection error bound at any
$t \in [0, T]$ in terms of $\|u(0)\|_{H^{s+1}}^2 + \int_0^T \|u_t\|_{H^{s+1}}^2\, ds$. -/
theorem lagrangeL2Proj_error_sq_le {d : ℕ} (hd : 0 < d) {γ₁ γ₂ c_reg : ℝ} (hγ₁ : 0 < γ₁)
    (hγ₁₂ : γ₁ ≤ γ₂) (hcreg : 0 < c_reg) (r s : ℕ) (hr : 1 ≤ r) (hs : s ≤ r) : ∃ C > 0,
    ∀ {xMax : Fin d → ℝ} (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)),
      T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg → ∀ {T_time : ℝ}, 0 < T_time →
      ∀ {u_wkp u_t_wkp : ℝ → TauCeti.Wkp volume (truncDomain xMax) 2 (s + 1)},
      ContinuousOn u_wkp (Icc 0 T_time) →
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_wkp u_t_wkp 1 →
      IntervalIntegrable (fun s' ↦ ‖u_t_wkp s'‖ ^ 2) volume 0 T_time → ∀ t ∈ Icc 0 T_time,
        ‖(truncLagrangeL2Submodule T r).starProjection
            (truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp t))) -
          truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp t))‖ ^ 2 ≤
          C * max 1 T_time * T.meshSize ^ (2 * (s + 1)) *
            (‖u_wkp 0‖ ^ 2 + ∫ s' in (0 : ℝ)..T_time, ‖u_t_wkp s'‖ ^ 2) := by
  obtain ⟨C₀, hC₀, hbd⟩ := lagrangeProj_err_const hd hγ₁ hγ₁₂ hcreg r s hr hs
  refine ⟨2 * C₀ ^ 2, by positivity, fun {xMax} T hreg {T_time} hT {u_wkp u_t_wkp}
      hu_cont hWeak hInt t ht ↦ ?_⟩
  have hm_nn := (T.meshSize_pos hd).le; set e₀ := projErrCLM T r s (u_wkp 0)
  set dt := projErrCLM T r s (u_wkp t) - e₀; set K := C₀ ^ 2 * T.meshSize ^ (2 * (s + 1))
  set I := ∫ s' in (0 : ℝ)..T_time, ‖u_t_wkp s'‖ ^ 2
  have hSq0 : ‖e₀‖ ^ 2 ≤ K * ‖u_wkp 0‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hbd T hreg (u_wkp 0)) 2).trans_eq
      (by dsimp [K]; rw [mul_pow, mul_pow, ← pow_mul, show (s + 1) * 2 = 2 * (s + 1) by ring])
  have hSub := projErrCLM_sub_sq_le hd T hC₀.le (hbd T hreg) hT (left_mem_Icc.mpr hT.le) ht ht.1
    hu_cont hWeak hInt
  rw [sub_zero, mul_assoc] at hSub
  have hSq1 : ‖dt‖ ^ 2 ≤ T_time * (K * I) := (hSub.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul ht.2 (intervalIntegral.integral_mono_interval (le_refl 0) ht.1 ht.2
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hInt)
      (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _) hT.le)
    (by positivity))).trans_eq (by ring)
  rw [← projErrCLM_apply, show projErrCLM T r s (u_wkp t) = e₀ + dt by dsimp [e₀, dt]; abel,
    show 2 * C₀ ^ 2 * max 1 T_time * T.meshSize ^ (2 * (s + 1)) * (‖u_wkp 0‖ ^ 2 + I) =
      2 * max 1 T_time * (K * ‖u_wkp 0‖ ^ 2 + K * I) by dsimp [K, I]; ring]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le e₀ dt) 2, sq_nonneg (‖e₀‖ - ‖dt‖),
    hSq0, hSq1, le_max_left 1 T_time, le_max_right 1 T_time,
    show 0 ≤ K * ‖u_wkp 0‖ ^ 2 by positivity, show 0 ≤ K * I from mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)]

/-- Weighted step-1 backward Euler spatial projection difference bound. -/
theorem backwardEulerDiff_lagrangeL2Proj_error_weighted_sq_le {d : ℕ} (hd : 0 < d)
    {γ₁ γ₂ c_reg : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hcreg : 0 < c_reg) (r s : ℕ)
    (hr : 1 ≤ r) (hs : s ≤ r) : ∃ C > 0,
    ∀ {xMax : Fin d → ℝ} (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)),
      T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg → ∀ {T_time : ℝ} {N : ℕ}, 0 < T_time → 1 ≤ N →
      ∀ {u_wkp u_t_wkp : ℝ → TauCeti.Wkp volume (truncDomain xMax) 2 (s + 1)},
      ContinuousOn u_wkp (Icc 0 T_time) →
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_wkp u_t_wkp 1 →
      IntervalIntegrable (fun s' ↦ ‖u_t_wkp s'‖ ^ 2) volume 0 T_time →
      (timeStep T_time N) * ‖backwardEulerDiff (timeStep T_time N) (fun k ↦
        (truncLagrangeL2Submodule T r).starProjection (truncL2Equiv xMax (TauCeti.Wkp.value
          (s + 1) (u_wkp (timeNode T_time N k)))) - truncL2Equiv xMax (TauCeti.Wkp.value
          (s + 1) (u_wkp (timeNode T_time N k)))) 1‖ ^ 2 ≤
        C * T.meshSize ^ (2 * (s + 1)) * ∫ s' in (0 : ℝ)..T_time, ‖u_t_wkp s'‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hbd⟩ := lagrangeProj_err_const hd hγ₁ hγ₁₂ hcreg r s hr hs
  refine ⟨C₀ ^ 2, by positivity, fun {xMax} T hreg {T_time} {N} hT hN {u_wkp u_t_wkp}
      hu_cont hWeak hInt ↦ ?_⟩
  have hm_nn := (T.meshSize_pos hd).le; let τ := timeStep T_time N; have hτ := timeStep_pos hT hN
  have ht₁ : timeNode T_time N 1 = τ := by simp [τ, timeNode_apply]
  have ht₁_mem : τ ∈ Icc 0 T_time := ht₁ ▸ timeNode_mem_Icc hT.le hN hN
  have hStep := projErrCLM_sub_sq_le hd T hC₀.le (hbd T hreg) hT (left_mem_Icc.mpr hT.le)
    ht₁_mem hτ.le hu_cont hWeak hInt
  simp_rw [← projErrCLM_apply]; rw [sub_zero] at hStep
  rw [backwardEulerDiff_apply, Nat.sub_self, timeNode_zero, ht₁, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hτ), mul_pow]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hStep.trans
    (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval (le_refl 0) hτ.le
      ht₁_mem.2 (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hInt) (by positivity)))
    (sq_nonneg τ⁻¹)) hτ.le).trans_eq (by dsimp [τ]; field_simp [hτ.ne'])

private lemma norm_three_sub_four_add_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a m b : E) : ‖(3 : ℝ) • b - (4 : ℝ) • m + a‖ ^ 2 ≤ 18 * ‖b - m‖ ^ 2 + 2 * ‖m - a‖ ^ 2 := by
  have hTri : ‖(3 : ℝ) • b - (4 : ℝ) • m + a‖ ≤ 3 * ‖b - m‖ + ‖m - a‖ :=
    (show (3 : ℝ) • b - (4 : ℝ) • m + a = (3 : ℝ) • (b - m) - (m - a) by module) ▸
      (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)])
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hTri 2, sq_nonneg (3 * ‖b - m‖ - ‖m - a‖)]

/-- Summed $\mathrm{BDF}2$ spatial projection time-difference bound (`NCFE.tex`, Eq. (16)):
$\tau \sum_{n=2}^N \|D_t^{(2)} \eta^n\|^2 \le
C h^{2(s+1)} \int_0^T \|u_t(s)\|_{H^{s+1}}^2\, ds$. -/
theorem sum_bdf2Diff_lagrangeL2Proj_error_sq_le {d : ℕ} (hd : 0 < d) {γ₁ γ₂ c_reg : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hcreg : 0 < c_reg) (r s : ℕ) (hr : 1 ≤ r) (hs : s ≤ r) :
    ∃ C > 0, ∀ {xMax : Fin d → ℝ}
      (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)),
      T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg → ∀ {T_time : ℝ} {N : ℕ}, 0 < T_time → 1 ≤ N →
      ∀ {u_wkp u_t_wkp : ℝ → TauCeti.Wkp volume (truncDomain xMax) 2 (s + 1)},
      ContinuousOn u_wkp (Icc 0 T_time) →
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_wkp u_t_wkp 1 →
      IntervalIntegrable (fun s' ↦ ‖u_t_wkp s'‖ ^ 2) volume 0 T_time →
      (timeStep T_time N) * ∑ n ∈ Finset.Icc 2 N, ‖bdf2Diff (timeStep T_time N) (fun k ↦
        (truncLagrangeL2Submodule T r).starProjection (truncL2Equiv xMax (TauCeti.Wkp.value
          (s + 1) (u_wkp (timeNode T_time N k)))) - truncL2Equiv xMax (TauCeti.Wkp.value
          (s + 1) (u_wkp (timeNode T_time N k)))) n‖ ^ 2 ≤
        C * T.meshSize ^ (2 * (s + 1)) * ∫ s' in (0 : ℝ)..T_time, ‖u_t_wkp s'‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hbd⟩ := lagrangeProj_err_const hd hγ₁ hγ₁₂ hcreg r s hr hs
  refine ⟨9 * C₀ ^ 2, by positivity, fun {xMax} T hreg {T_time} {N} hT hN {u_wkp u_t_wkp}
      hu_cont hWeak hInt ↦ ?_⟩
  have hm_nn := (T.meshSize_pos hd).le; let τ := timeStep T_time N; have hτ := timeStep_pos hT hN
  simp_rw [← projErrCLM_apply]
  have hS {c d : ℝ} (hc : c ∈ Icc 0 T_time) (hd' : d ∈ Icc 0 T_time) (hcd : c ≤ d) :=
    projErrCLM_sub_sq_le hd T hC₀.le (hbd T hreg) hT hc hd' hcd hu_cont hWeak hInt
  have hNN {c d : ℝ} (hcd : c ≤ d) :=
    intervalIntegral.integral_nonneg hcd (μ := volume) fun s' _ ↦ sq_nonneg ‖u_t_wkp s'‖
  have hTerm : ∀ n ∈ Finset.Icc 2 N,
      ‖bdf2Diff τ (fun k ↦ projErrCLM T r s (u_wkp (timeNode T_time N k))) n‖ ^ 2 ≤
        (9 / (2 * τ)) * C₀ ^ 2 * T.meshSize ^ (2 * (s + 1)) *
          ∫ s' in timeNode T_time N (n - 2)..timeNode T_time N n, ‖u_t_wkp s'‖ ^ 2 := by
    intro n hn; obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hn; let b := timeNode T_time N n
    let a := timeNode T_time N (n - 2); let m := timeNode T_time N (n - 1)
    obtain ⟨ha_mem, hm_mem, hb_mem, hm_sub, hb_sub, _, ham, hmb⟩ := bdf2_nodes_setup hT hN hn2 hnN
    have hAdj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mono_Icc hT.le ha_mem hm_mem hInt)
      (intervalIntegrable_mono_Icc hT.le hm_mem hb_mem hInt)
    rw [bdf2Diff_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * τ)), mul_pow]
    refine (mul_le_mul_of_nonneg_left (c := 18 * (C₀ ^ 2 * T.meshSize ^ (2 * (s + 1)) * τ *
      ∫ s' in a..b, ‖u_t_wkp s'‖ ^ 2)) ?_ (sq_nonneg _)).trans_eq (by field_simp [hτ.ne']; ring)
    rw [← hAdj]
    nlinarith [norm_three_sub_four_add_sq_le (projErrCLM T r s (u_wkp a))
        (projErrCLM T r s (u_wkp m)) (projErrCLM T r s (u_wkp b)),
      hb_sub ▸ hS hm_mem hb_mem hmb, hm_sub ▸ hS ha_mem hm_mem ham, hNN hmb, hNN ham,
      show 0 ≤ C₀ ^ 2 * T.meshSize ^ (2 * (s + 1)) * τ by positivity]
  have hSum := ((Finset.sum_le_sum hTerm).trans_eq (by rw [← Finset.mul_sum])).trans
    (mul_le_mul_of_nonneg_left (sum_Icc_two_intervalIntegral_le hT hN
      (fun s' ↦ sq_nonneg ‖u_t_wkp s'‖) hInt) (by positivity))
  exact (mul_le_mul_of_nonneg_left hSum hτ.le).trans_eq (by dsimp [τ]; field_simp [hτ.ne'])

end SpatialProjectionTimeBounds

/-! ### 4. Implicit Discrete Grönwall Lemma and Fully Discrete Convergence (Theorem 4.2) -/

section DiscreteGronwallAndConvergence

/-- Discrete Grönwall lemma for implicit step inequalities $a_k - a_{k-1} \le \alpha a_k + g_k$
with $0 \le \alpha \le \frac{1}{2}$, $a_k \ge 0$, and $g_k \ge 0$. -/
theorem discrete_gronwall_le_of_step_le {a g : ℕ → ℝ} {α : ℝ} {n : ℕ}
    (hα0 : 0 ≤ α) (hαHalf : α ≤ 1 / 2) (hn1 : 1 ≤ n) (ha : ∀ k, 0 ≤ a k) (hg : ∀ k, 0 ≤ g k)
    (hStep : ∀ k, 2 ≤ k → k ≤ n → a k - a (k - 1) ≤ α * a k + g k) :
    a n ≤ Real.exp (2 * α * ((n : ℝ) - 1)) * (a 1 + 2 * ∑ j ∈ Finset.Icc 2 n, g j) := by
  have hPos : 0 < 1 - α := by linarith
  have hInv2 : (1 - α)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hPos (by norm_num)]; linarith
  have hInvExp : (1 - α)⁻¹ ≤ Real.exp (2 * α) :=
    (show (1 - α)⁻¹ = α / (1 - α) + 1 by field_simp [hPos.ne']; ring) ▸
      (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr (by rw [div_le_iff₀ hPos]; nlinarith))
  suffices hInd : ∀ k, 1 ≤ k → k ≤ n →
      a k ≤ Real.exp (2 * α * ((k : ℝ) - 1)) * (a 1 + 2 * ∑ j ∈ Finset.Icc 2 k, g j) from
    hInd n hn1 le_rfl
  intro k hk1; induction k, hk1 using Nat.le_induction with
  | base => intro _; simp
  | succ k _ ih =>
      intro hk1n; have hRec := hStep (k + 1) (by omega) hk1n; rw [Nat.add_sub_cancel] at hRec
      have hA := (mul_le_mul_of_nonneg_left (show (1 - α) * a (k + 1) ≤ a k + g (k + 1) by
        linarith) (inv_nonneg.mpr hPos.le)).trans_eq (mul_add _ _ _)
      rw [inv_mul_cancel_left₀ hPos.ne'] at hA
      have hT1 : (1 - α)⁻¹ * a k ≤
          Real.exp (2 * α * k) * (a 1 + 2 * ∑ j ∈ Finset.Icc 2 k, g j) :=
        (mul_le_mul_of_nonneg_right hInvExp (ha k)).trans <| (mul_le_mul_of_nonneg_left
          (ih (Nat.le_of_succ_le hk1n)) (Real.exp_nonneg _)).trans_eq
            (by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring)
      have hT2 : (1 - α)⁻¹ * g (k + 1) ≤ Real.exp (2 * α * k) * (2 * g (k + 1)) :=
        (mul_le_mul_of_nonneg_right hInv2 (hg _)).trans (le_mul_of_one_le_left
          (mul_nonneg two_pos.le (hg (k + 1))) (Real.one_le_exp (by positivity)))
      rw [show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by push_cast; ring,
        Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1)]; linarith

private lemma nonlinear_step_error_le {d : ℕ} {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ : ℝ} (R R_u : ℝ)
    (V_h : Submodule ℝ (TruncL2 xMax)) [CompleteSpace V_h] (hx : ∀ i, 0 ≤ xMax i)
    (hβ : IsBoundedBreakageKernel xMax β b₀) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (u_k w_k : TruncL2 xMax) (hu_bd : ‖u_k‖ ≤ R) (hw_bd : ‖w_k‖ ≤ R_u) :
    let θ_k := u_k - V_h.starProjection w_k; let η_k := V_h.starProjection w_k - w_k
    let M := stabilityConst xMax C₀ b₀ * (R + R_u)
    |(breakForm xMax β Γ u_k u_k θ_k - breakForm xMax β Γ w_k w_k θ_k) -
      (aggForm xMax Γ u_k u_k θ_k - aggForm xMax Γ w_k w_k θ_k)| ≤
      (3 / 2 : ℝ) * M * ‖θ_k‖ ^ 2 + (M / 2) * ‖η_k‖ ^ 2 := by
  intro θ_k η_k M
  have hK := stabilityConst_nonneg hx (isBoundedCollisionKernel_iff.mp hΓ).1
    (isBoundedBreakageKernel_iff.mp hβ).1
  have hM : 0 ≤ M := mul_nonneg hK (add_nonneg ((norm_nonneg _).trans hu_bd)
    ((norm_nonneg _).trans hw_bd))
  have hF (a b : TruncL2 xMax) : |breakForm xMax β Γ a b θ_k - aggForm xMax Γ a b θ_k| ≤
      stabilityConst xMax C₀ b₀ * ‖a‖ * ‖b‖ * ‖θ_k‖ := by
    rw [← Real.norm_eq_abs, ← nonlinearFunctional_apply (hx := hx) (hβ := hβ) (hΓ := hΓ)]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_nonlinearFunctional_le a b) (norm_nonneg _))
  have hAB : |(breakForm xMax β Γ u_k u_k θ_k - breakForm xMax β Γ w_k w_k θ_k) -
      (aggForm xMax Γ u_k u_k θ_k - aggForm xMax Γ w_k w_k θ_k)| ≤
      stabilityConst xMax C₀ b₀ * (‖u_k‖ + ‖w_k‖) * ‖u_k - w_k‖ * ‖θ_k‖ := by
    rw [breakForm_diag_sub_diag hβ hΓ, aggForm_diag_sub_diag hΓ, add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add (hF _ u_k) (hF w_k _)).trans_eq (by ring))
  nlinarith [sq_nonneg (‖θ_k‖ - ‖η_k‖), mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
    (add_le_add hu_bd hw_bd) hK) ((show u_k - w_k = θ_k + η_k by dsimp [θ_k, η_k]; abel) ▸
    norm_add_le _ _) (norm_nonneg _) hM) (le_refl ‖θ_k‖) (norm_nonneg _) (by positivity)]

private lemma inner_proj_diff_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V_h : Submodule ℝ E} [CompleteSpace V_h] (w : E) {v : E} (hv : v ∈ V_h) :
    inner ℝ (V_h.starProjection w - w) v = 0 := by
  rw [← neg_sub w, inner_neg_left, V_h.starProjection_inner_eq_zero _ _ hv, neg_zero]

private lemma step_residual_inner_eq {d : ℕ} {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ}
    {dθ dU du dη u_t_k U_k u_k θ_k : TruncL2 xMax} (hD : dU - du = dθ + dη)
    (hO : inner ℝ dη θ_k = 0) (hS : inner ℝ dU θ_k + aggForm xMax Γ U_k U_k θ_k =
      breakForm xMax β Γ U_k U_k θ_k) (hW : inner ℝ u_t_k θ_k + aggForm xMax Γ u_k u_k θ_k =
      breakForm xMax β Γ u_k u_k θ_k) : inner ℝ dθ θ_k = -inner ℝ (du - u_t_k) θ_k +
      ((breakForm xMax β Γ U_k U_k θ_k - breakForm xMax β Γ u_k u_k θ_k) -
        (aggForm xMax Γ U_k U_k θ_k - aggForm xMax Γ u_k u_k θ_k)) := by
  rw [show inner ℝ dθ θ_k = inner ℝ dU θ_k - inner ℝ du θ_k by
      rw [← inner_sub_left, hD, inner_add_left, hO, add_zero],
    show inner ℝ du θ_k = inner ℝ (du - u_t_k) θ_k + inner ℝ u_t_k θ_k by
      rw [← inner_add_left]; congr 1; abel]; linarith

private lemma bdf2_convergence_step1_le {d : ℕ} {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ : ℝ} (R R_u τ : ℝ)
    (V_h : Submodule ℝ (TruncL2 xMax)) [CompleteSpace V_h] (u₀ : TruncL2 xMax) (U_h u_seq
    u_t_seq : ℕ → TruncL2 xMax) (hx : ∀ i, 0 ≤ xMax i) (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (hτ : 0 < τ) (hU₀ : U_h 0 = V_h.starProjection u₀)
    (hu₀ : u_seq 0 = u₀) (hU1_mem : U_h 1 ∈ V_h) (hU1_norm : ‖U_h 1‖ ≤ R)
    (hu1_norm : ‖u_seq 1‖ ≤ R_u) (h3M : 3 * (stabilityConst xMax C₀ b₀ * (R + R_u)) * τ ≤ 1 / 2)
    (hStep1 : ∀ φ_h ∈ V_h, inner ℝ (backwardEulerDiff τ U_h 1) φ_h + aggForm xMax Γ (U_h 1)
      (U_h 1) φ_h = breakForm xMax β Γ (U_h 1) (U_h 1) φ_h) (hWeak1 : ∀ φ, inner ℝ (u_t_seq 1) φ +
      aggForm xMax Γ (u_seq 1) (u_seq 1) φ = breakForm xMax β Γ (u_seq 1) (u_seq 1) φ) :
    let θ := fun k ↦ U_h k - V_h.starProjection (u_seq k)
    let η := fun k ↦ V_h.starProjection (u_seq k) - u_seq k
    bdf2TripleNormSq (θ 1) (θ 0) ≤ 10 * τ ^ 2 * ‖backwardEulerDiff τ u_seq 1 - u_t_seq 1‖ ^ 2 +
      5 * (stabilityConst xMax C₀ b₀ * (R + R_u)) * τ * ‖η 1‖ ^ 2 := by
  intro θ η; let TE₁ := backwardEulerDiff τ u_seq 1 - u_t_seq 1
  have hθ0 : θ 0 = 0 := by dsimp [θ]; rw [hU₀, hu₀, sub_self]
  have hθ1 : θ 1 ∈ V_h := V_h.sub_mem hU1_mem (V_h.starProjection_apply_mem _)
  have hMul := congrArg (fun x ↦ 2 * τ * x) (step_residual_inner_eq
    (dη := backwardEulerDiff τ η 1) (by rw [← backwardEulerDiff_sub, ← backwardEulerDiff_add,
      show U_h - u_seq = θ + η from funext fun k ↦ by dsimp [θ, η]; abel])
    (by rw [backwardEulerDiff_apply, inner_smul_left, RCLike.conj_to_real, inner_sub_left,
      inner_proj_diff_eq_zero _ hθ1, inner_proj_diff_eq_zero _ hθ1, sub_zero, mul_zero])
    (hStep1 _ hθ1) (hWeak1 _))
  rw [inner_backwardEulerDiff_self, Nat.sub_self, hθ0, sub_zero, norm_zero,
    zero_pow two_ne_zero, sub_zero, mul_inv_cancel_left₀ (by positivity), ← two_mul] at hMul
  rw [bdf2TripleNormSq_apply, hθ0, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
  nlinarith [hMul, (le_abs_self _).trans (nonlinear_step_error_le R R_u V_h hx hβ hΓ
      (U_h 1) (u_seq 1) hU1_norm hu1_norm), hτ.le,
    mul_le_mul_of_nonneg_right h3M (sq_nonneg ‖θ 1‖), sq_nonneg (2 * (τ * ‖TE₁‖) - ‖θ 1‖),
    mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (abs_real_inner_le_norm TE₁ (θ 1)))
      (mul_nonneg two_pos.le hτ.le)]

private lemma bdf2_convergence_step_rec {d : ℕ} {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ : ℝ} (R R_u τ : ℝ)
    (V_h : Submodule ℝ (TruncL2 xMax)) [CompleteSpace V_h] (k : ℕ) (U_h u_seq u_t_seq : ℕ →
    TruncL2 xMax) (hx : ∀ i, 0 ≤ xMax i) (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (hτ : 0 < τ) (hUk_mem : U_h k ∈ V_h)
    (hUk_norm : ‖U_h k‖ ≤ R) (huk_norm : ‖u_seq k‖ ≤ R_u) (hStepk : ∀ φ_h ∈ V_h, inner ℝ
      (bdf2Diff τ U_h k) φ_h + aggForm xMax Γ (U_h k) (U_h k) φ_h = breakForm xMax β Γ (U_h k)
      (U_h k) φ_h) (hWeakk : ∀ φ, inner ℝ (u_t_seq k) φ + aggForm xMax Γ (u_seq k) (u_seq k) φ =
      breakForm xMax β Γ (u_seq k) (u_seq k) φ) :
    let θ := fun j ↦ U_h j - V_h.starProjection (u_seq j)
    let η := fun j ↦ V_h.starProjection (u_seq j) - u_seq j
    let M := stabilityConst xMax C₀ b₀ * (R + R_u)
    bdf2TripleNormSq (θ k) (θ (k - 1)) - bdf2TripleNormSq (θ (k - 1)) (θ (k - 2)) ≤
      ((2 + 6 * M) * τ) * bdf2TripleNormSq (θ k) (θ (k - 1)) +
        (2 * τ * ‖bdf2Diff τ u_seq k - u_t_seq k‖ ^ 2 + 2 * M * τ * ‖η k‖ ^ 2) := by
  intro θ η M; let TE_k := bdf2Diff τ u_seq k - u_t_seq k
  have hθk : θ k ∈ V_h := V_h.sub_mem hUk_mem (V_h.starProjection_apply_mem _)
  have hMul := congrArg (fun x ↦ 4 * τ * x) (step_residual_inner_eq (dη := bdf2Diff τ η k)
    (by rw [← bdf2Diff_sub, ← bdf2Diff_add,
      show U_h - u_seq = θ + η from funext fun j ↦ by dsimp [θ, η]; abel])
    (by rw [bdf2Diff_apply, inner_smul_left, RCLike.conj_to_real, inner_add_left, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, inner_proj_diff_eq_zero _ hθk,
      inner_proj_diff_eq_zero _ hθk, inner_proj_diff_eq_zero _ hθk]; ring)
    (hStepk _ hθk) (hWeakk _))
  rw [inner_bdf2Diff_self, mul_inv_cancel_left₀ (by positivity)] at hMul
  have hM : 0 ≤ M := mul_nonneg (stabilityConst_nonneg hx (isBoundedCollisionKernel_iff.mp hΓ).1
    (isBoundedBreakageKernel_iff.mp hβ).1)
    (add_nonneg ((norm_nonneg _).trans hUk_norm) ((norm_nonneg _).trans huk_norm))
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left
    (norm_sq_le_bdf2TripleNormSq (θ k) (θ (k - 1))) (show 0 ≤ (2 + 6 * M) * τ by positivity)) _)
  nlinarith [hMul, (le_abs_self _).trans (nonlinear_step_error_le R R_u V_h hx hβ hΓ
      (U_h k) (u_seq k) hUk_norm huk_norm),
    sq_nonneg ‖θ k - (2 : ℝ) • θ (k - 1) + θ (k - 2)‖, hτ.le, sq_nonneg (‖TE_k‖ - ‖θ k‖),
    mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (abs_real_inner_le_norm TE_k (θ k)))
      (show 0 ≤ 4 * τ by positivity)]

private noncomputable def bdf2ConvConst (M T_time C_η C₁ : ℝ) : ℝ :=
  let C_exp := Real.exp (2 * (2 + 6 * M) * T_time)
  max (2 * C_exp * (10 * C₁ + 64)) (2 * C_exp * (9 * M * T_time * C_η) + 2 * C_η)

private lemma bdf2_gronwall_combine {d : ℕ} {xMax : Fin d → ℝ}
    (θ η : ℕ → TruncL2 xMax) (TE₁ : TruncL2 xMax) (TE : ℕ → TruncL2 xMax)
    {T_time τ M C_η C₁ S_space S_time : ℝ} {N n : ℕ}
    (hτ : 0 < τ) (hτ_T : τ ≤ T_time) (hNτ : (N : ℝ) * τ = T_time) (hM : 0 ≤ M)
    (hSs : 0 ≤ S_space) (hSt : 0 ≤ S_time) (hα : (2 + 6 * M) * τ ≤ 1 / 2)
    (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hE1 : bdf2TripleNormSq (θ 1) (θ 0) ≤ 10 * τ ^ 2 * ‖TE₁‖ ^ 2 + 5 * M * τ * ‖η 1‖ ^ 2)
    (hRec : ∀ k, 2 ≤ k → k ≤ n → bdf2TripleNormSq (θ k) (θ (k - 1)) -
      bdf2TripleNormSq (θ (k - 1)) (θ (k - 2)) ≤ ((2 + 6 * M) * τ) *
        bdf2TripleNormSq (θ k) (θ (k - 1)) + (2 * τ * ‖TE k‖ ^ 2 + 2 * M * τ * ‖η k‖ ^ 2))
    (hη_bd : ∀ k ≤ N, ‖η k‖ ^ 2 ≤ C_η * S_space) (hTE₁_bd : τ ^ 2 * ‖TE₁‖ ^ 2 ≤ C₁ * S_time)
    (hSum_TE : τ * ∑ j ∈ Finset.Icc 2 N, ‖TE j‖ ^ 2 ≤ 16 * S_time) :
    ‖θ n + η n‖ ^ 2 ≤ bdf2ConvConst M T_time C_η C₁ * (S_space + S_time) := by
  let C_exp := Real.exp (2 * (2 + 6 * M) * T_time)
  have hE1_tot : bdf2TripleNormSq (θ 1) (θ 0) ≤
      10 * C₁ * S_time + 5 * M * T_time * C_η * S_space := by
    have hη1 : 0 ≤ C_η * S_space := (sq_nonneg _).trans (hη_bd 1 (hn1.trans hnN))
    nlinarith [hE1, hTE₁_bd, hη_bd 1 (hn1.trans hnN),
      mul_le_mul_of_nonneg_left hτ_T (show 0 ≤ 5 * M by positivity),
      show 0 ≤ 5 * M * τ by positivity]
  let a_seq := fun k ↦ bdf2TripleNormSq (θ k) (θ (k - 1))
  let g_seq := fun k ↦ 2 * τ * ‖TE k‖ ^ 2 + 2 * M * τ * ‖η k‖ ^ 2
  have hGron := discrete_gronwall_le_of_step_le (a := a_seq) (g := g_seq) (by positivity) hα hn1
    (fun _ ↦ bdf2TripleNormSq_nonneg _ _) (fun _ ↦ by positivity) hRec
  have hExp_bd : Real.exp (2 * ((2 + 6 * M) * τ) * ((n : ℝ) - 1)) ≤ C_exp := Real.exp_le_exp.mpr
    (by nlinarith [show 0 ≤ 2 * (2 + 6 * M) by positivity, (mul_le_mul_of_nonneg_right
      ((sub_le_self _ zero_le_one).trans (Nat.cast_le.mpr hnN)) hτ.le).trans_eq hNτ])
  have hSum_η : τ * ∑ k ∈ Finset.Icc 2 N, ‖η k‖ ^ 2 ≤ T_time * C_η * S_space := by
    have h0 : ∑ _ ∈ Finset.Icc 2 N, C_η * S_space ≤ (N : ℝ) * (C_η * S_space) := by
      simpa [Nat.card_Icc] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
        ((sq_nonneg _).trans (hη_bd 0 (Nat.zero_le N)))
    exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k hk ↦
      hη_bd k (Finset.mem_Icc.mp hk).2).trans h0) hτ.le).trans_eq
      (by rw [← mul_assoc, mul_comm τ (N : ℝ), hNτ, mul_assoc])
  have hSum_g :
      ∑ j ∈ Finset.Icc 2 n, g_seq j ≤ 32 * S_time + 2 * M * T_time * C_η * S_space := by
    have hSub := Finset.sum_le_sum_of_subset_of_nonneg (f := g_seq)
      (Finset.Icc_subset_Icc_right (a := 2) hnN) fun _ _ _ ↦ by dsimp [g_seq]; positivity
    simp only [g_seq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hSub ⊢
    nlinarith [hSub, hSum_TE, hSum_η, hM]
  have ha_n : a_seq n ≤ C_exp * ((10 * C₁ + 64) * S_time + 9 * M * T_time * C_η * S_space) :=
    hGron.trans <| mul_le_mul hExp_bd ((add_le_add hE1_tot (mul_le_mul_of_nonneg_left hSum_g
      (by norm_num))).trans_eq (by ring)) (add_nonneg (bdf2TripleNormSq_nonneg _ _)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by dsimp [g_seq]; positivity)))
      (Real.exp_pos _).le
  refine (le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hSs)
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hSt))).trans_eq (by dsimp [bdf2ConvConst]; ring)
  linarith [norm_sq_le_bdf2TripleNormSq (θ n) (θ (n - 1)), pow_le_pow_left₀ (norm_nonneg _)
    (norm_add_le (θ n) (η n)) 2, sq_nonneg (‖θ n‖ - ‖η n‖), hη_bd n hnN,
    mul_le_mul_of_nonneg_left ha_n (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Theorem 4.2 (Conditional $\mathrm{BDF}2$ Convergence on $L^2(\mathcal{D})$ Test Space)**:
for any exact solution $u \in H^1(0, T; H^{s+1}(\mathcal{D})) \cap H^3(0, T; L^2(\mathcal{D}))$
of the weak formulation (`IsWeakSolutionOn xMax β Γ ⊤`) and any bounded-amplitude fully discrete
$\mathrm{BDF}2$ solution $U_h^n$ ($\|U_h^m\| \le R$) on a quasi-uniform shape-regular simplicial
triangulation of degree $r \ge 1$ ($s \le r$),
$\|U_h^n - u(t^n)\|^2 \le C (h^{2(s+1)} (\|u_0\|_{H^{s+1}}^2 + \int_0^T \|u_t\|_{H^{s+1}}^2\, ds)
+ \tau^4 (\int_0^T \|u_{tt}\|^2\, ds + \int_0^T \|u_{ttt}\|^2\, ds))$ for $\tau \le \tau_0$. -/
theorem bdf2_convergence_weak_top_sq_le {d r s : ℕ} {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ}
    {b₀ C₀ γ₁ γ₂ c_reg T_time R : ℝ} (hd : 0 < d) (hx : ∀ i, 0 < xMax i) (hγ₁ : 0 < γ₁)
    (hγ₁₂ : γ₁ ≤ γ₂) (hcreg : 0 < c_reg) (hr : 1 ≤ r) (hs : s ≤ r)
    (hβ : IsBoundedBreakageKernel xMax β b₀) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (hT : 0 < T_time) (hR : 0 ≤ R)
    (u_wkp u_t_wkp : ℝ → TauCeti.Wkp volume (truncDomain xMax) 2 (s + 1))
    (hu_wkp_cont : ContinuousOn u_wkp (Icc 0 T_time))
    (hWeak_wkp : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_wkp u_t_wkp 1)
    (hInt_wkp : IntervalIntegrable (fun s' ↦ ‖u_t_wkp s'‖ ^ 2) volume 0 T_time)
    (u_t u_tt u_ttt : ℝ → TruncL2 xMax) (hu_t_cont : ContinuousOn u_t (Icc 0 T_time))
    (hu_tt_cont : ContinuousOn u_tt (Icc 0 T_time))
    (hWeak1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩
      (fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp t))) u_t 1)
    (hWeak2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_t u_tt 1)
    (hWeak3 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_tt u_ttt 1)
    (hInt3 : IntervalIntegrable (fun s' ↦ ‖u_ttt s'‖ ^ 2) volume 0 T_time) {u₀ : TruncL2 xMax}
    (hSol : IsWeakSolutionOn xMax β Γ ⊤
      (fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp t))) u_t u₀ T_time) :
    ∃ C > 0, ∃ τ₀ > 0, ∀ (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)),
      T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg → ∀ (N : ℕ), 1 ≤ N → timeStep T_time N ≤ τ₀ →
      ∀ (U_h : ℕ → TruncL2 xMax), IsBDF2Solution xMax β Γ (truncLagrangeL2Submodule T r)
        (timeStep T_time N) N u₀ U_h → (∀ m ≤ N, ‖U_h m‖ ≤ R) → ∀ n ≤ N, ‖U_h n -
        truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp (timeNode T_time N n)))‖ ^ 2 ≤
        C * (T.meshSize ^ (2 * (s + 1)) * (‖u_wkp 0‖ ^ 2 + ∫ s' in (0 : ℝ)..T_time,
          ‖u_t_wkp s'‖ ^ 2) + (timeStep T_time N) ^ 4 * ((∫ s' in (0 : ℝ)..T_time,
          ‖u_tt s'‖ ^ 2) + ∫ s' in (0 : ℝ)..T_time, ‖u_ttt s'‖ ^ 2)) := by
  let u : ℝ → TruncL2 xMax := fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp t))
  have hu_cont : ContinuousOn u (Icc 0 T_time) :=
    ((truncL2Equiv xMax).continuous.comp_continuousOn ((TauCeti.Wkp.valueL
      (s + 1)).continuous.comp_continuousOn hu_wkp_cont)).congr
      fun t _ ↦ by dsimp [u, Function.comp]; rw [TauCeti.Wkp.valueL_apply]
  have hx_nn : ∀ i, 0 ≤ xMax i := fun i ↦ (hx i).le
  let R_u : ℝ := ‖u 0‖ + ∫ s' in (0 : ℝ)..T_time, ‖u_t s'‖
  have hu_t_i := integrableOn_of_continuousOn_Icc hu_t_cont
  have hu_bound : ∀ t ∈ Icc 0 T_time, ‖u t‖ ≤ R_u := fun t ht ↦ by
    linarith [(hWeak1.integral_eq_sub hu_t_i hu_cont Filter.EventuallyEq.rfl
        (left_mem_Icc.mpr hT.le) ht) ▸ intervalIntegral.norm_integral_le_integral_norm ht.1,
      intervalIntegral.integral_mono_interval (le_refl 0) ht.1 ht.2
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hu_t_i).norm,
      show ‖u t‖ ≤ ‖u 0‖ + ‖u t - u 0‖ by simpa using norm_add_le (u 0) (u t - u 0)]
  let M := stabilityConst xMax C₀ b₀ * (R + R_u)
  have hM : 0 ≤ M := mul_nonneg (stabilityConst_nonneg hx_nn (isBoundedCollisionKernel_iff.mp
    hΓ).1 (isBoundedBreakageKernel_iff.mp hβ).1) (add_nonneg hR (add_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ norm_nonneg _)))
  let τ₀ := (2 * (2 + 6 * M))⁻¹; have hτ₀ : 0 < τ₀ := by positivity
  obtain ⟨C_proj, hC_proj, hProj⟩ := lagrangeL2Proj_error_sq_le hd hγ₁ hγ₁₂ hcreg r s hr hs
  let C_η := C_proj * max 1 T_time; let C₁ := 2 / 3 * max T_time⁻¹ T_time
  refine ⟨bdf2ConvConst M T_time C_η C₁, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    τ₀, hτ₀, fun T hreg N hN hτ_le U_h hBDF2 hUm n hnN ↦ ?_⟩
  let V_h := truncLagrangeL2Submodule T r; let τ := timeStep T_time N
  have hτ := timeStep_pos hT hN
  have hIn {E : Type} [NormedAddCommGroup E] (f : ℝ → E) : 0 ≤ ∫ s' in (0 : ℝ)..T_time,
    ‖f s'‖ ^ 2 := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  let S_space := T.meshSize ^ (2 * (s + 1)) *
    (‖u_wkp 0‖ ^ 2 + ∫ s' in (0 : ℝ)..T_time, ‖u_t_wkp s'‖ ^ 2)
  let S_time := τ ^ 4 *
    ((∫ s' in (0 : ℝ)..T_time, ‖u_tt s'‖ ^ 2) + ∫ s' in (0 : ℝ)..T_time, ‖u_ttt s'‖ ^ 2)
  have hSs : 0 ≤ S_space := mul_nonneg (pow_nonneg (T.meshSize_pos hd).le _)
    (add_nonneg (sq_nonneg _) (hIn u_t_wkp))
  have hSt : 0 ≤ S_time := mul_nonneg (pow_nonneg hτ.le _) (add_nonneg (hIn u_tt) (hIn u_ttt))
  have hα_half : (2 + 6 * M) * τ ≤ 1 / 2 := by linarith [(mul_le_mul_of_nonneg_left hτ_le
    (by positivity : 0 ≤ 2 * (2 + 6 * M))).trans_eq (mul_inv_cancel₀ (by positivity))]
  obtain ⟨hSol0, hSolEq⟩ := isWeakSolutionOn_iff.mp hSol
  obtain ⟨hMem, hU₀, hStep1, hStep2⟩ := isBDF2Solution_iff.mp hBDF2
  let u_seq := fun k ↦ u (timeNode T_time N k); let u_t_seq := fun k ↦ u_t (timeNode T_time N k)
  let η := fun k ↦ V_h.starProjection (u_seq k) - u_seq k
  let θ := fun k ↦ U_h k - V_h.starProjection (u_seq k)
  have hη_bd : ∀ k ≤ N, ‖η k‖ ^ 2 ≤ C_η * S_space := fun k hk ↦
    (hProj T hreg hT hu_wkp_cont hWeak_wkp hInt_wkp (timeNode T_time N k)
      (timeNode_mem_Icc hT.le hN hk)).trans_eq (by dsimp [C_η, S_space]; ring)
  have hTE₁_bd : τ ^ 2 * ‖backwardEulerDiff τ u_seq 1 - u_t_seq 1‖ ^ 2 ≤ C₁ * S_time :=
    (backwardEulerDiff_truncation_error_weighted_sq_le hT hN hu_cont hu_t_cont
      hu_tt_cont hWeak1 hWeak2 hWeak3 hInt3).trans_eq (by dsimp [C₁, S_time, τ]; ring)
  have hSum_TE : τ * ∑ j ∈ Finset.Icc 2 N, ‖bdf2Diff τ u_seq j - u_t_seq j‖ ^ 2 ≤ 16 * S_time :=
    ((sum_bdf2Diff_truncation_error_sq_le hT hN hu_cont hu_t_cont hu_tt_cont hWeak1 hWeak2 hWeak3
      hInt3).trans_eq (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hIn u_tt)) (pow_nonneg hτ.le _))
        (by norm_num))
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
  · rw [show U_h 0 - u (timeNode T_time N 0) = η 0 by
      dsimp [η, u_seq, u]; rw [hU₀, timeNode_zero, hSol0]]
    change ‖η 0‖ ^ 2 ≤ bdf2ConvConst M T_time C_η C₁ * (S_space + S_time)
    nlinarith only [hη_bd 0 (Nat.zero_le N), show 0 < C_η by positivity, hSs, hSt,
      show 2 * C_η ≤ bdf2ConvConst M T_time C_η C₁ from
        (le_add_of_nonneg_left (by positivity)).trans (le_max_right _ _)]
  · change ‖U_h n - u_seq n‖ ^ 2 ≤ bdf2ConvConst M T_time C_η C₁ * (S_space + S_time)
    rw [show U_h n - u_seq n = θ n + η n by dsimp [θ, η]; abel]
    have hW (k) (hk : k ≤ N) (φ) := hSolEq _ (timeNode_mem_Icc hT.le hN hk) φ Submodule.mem_top
    exact bdf2_gronwall_combine θ η (backwardEulerDiff τ u_seq 1 - u_t_seq 1)
      (fun k ↦ bdf2Diff τ u_seq k - u_t_seq k) hτ
      (by simpa [τ, timeNode_apply] using (timeNode_mem_Icc hT.le hN hN).2)
      (by rw [← timeNode_apply, timeNode_self (by omega)]) hM hSs hSt hα_half hn_pos hnN
      (bdf2_convergence_step1_le R R_u τ V_h u₀ U_h u_seq u_t_seq hx_nn hβ hΓ hτ hU₀
        (by dsimp [u_seq, u]; rw [timeNode_zero]; exact hSol0) (hMem 1 hN) (hUm 1 hN)
        (hu_bound _ (timeNode_mem_Icc hT.le hN hN)) (by nlinarith only [hα_half, hτ, hM])
        (hStep1 hN) (hW 1 hN))
      (fun k hk2 hkn ↦ bdf2_convergence_step_rec R R_u τ V_h k U_h u_seq u_t_seq hx_nn hβ hΓ hτ
        (hMem k (hkn.trans hnN)) (hUm k (hkn.trans hnN))
        (hu_bound _ (timeNode_mem_Icc hT.le hN (hkn.trans hnN))) (hStep2 k hk2 (hkn.trans hnN))
        (hW k (hkn.trans hnN))) hη_bd hTE₁_bd hSum_TE

/-- **Theorem 4.2 (Top-Degree $s = r$ Specialization)**: optimal $O(h^{2(r+1)} + \tau^4)$
fully discrete $\mathrm{BDF}2$ convergence for `IsWeakSolutionOn xMax β Γ ⊤`. -/
theorem bdf2_convergence_weak_top_degree_sq_le {d r : ℕ} {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ}
    {b₀ C₀ γ₁ γ₂ c_reg T_time R : ℝ} (hd : 0 < d) (hx : ∀ i, 0 < xMax i) (hγ₁ : 0 < γ₁)
    (hγ₁₂ : γ₁ ≤ γ₂) (hcreg : 0 < c_reg) (hr : 1 ≤ r) (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (hT : 0 < T_time) (hR : 0 ≤ R)
    (u_wkp u_t_wkp : ℝ → TauCeti.Wkp volume (truncDomain xMax) 2 (r + 1))
    (hu_wkp_cont : ContinuousOn u_wkp (Icc 0 T_time))
    (hWeak_wkp : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_wkp u_t_wkp 1)
    (hInt_wkp : IntervalIntegrable (fun s' ↦ ‖u_t_wkp s'‖ ^ 2) volume 0 T_time)
    (u_t u_tt u_ttt : ℝ → TruncL2 xMax) (hu_t_cont : ContinuousOn u_t (Icc 0 T_time))
    (hu_tt_cont : ContinuousOn u_tt (Icc 0 T_time))
    (hWeak1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩
      (fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (r + 1) (u_wkp t))) u_t 1)
    (hWeak2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_t u_tt 1)
    (hWeak3 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_tt u_ttt 1)
    (hInt3 : IntervalIntegrable (fun s' ↦ ‖u_ttt s'‖ ^ 2) volume 0 T_time) {u₀ : TruncL2 xMax}
    (hSol : IsWeakSolutionOn xMax β Γ ⊤
      (fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (r + 1) (u_wkp t))) u_t u₀ T_time) :
    ∃ C > 0, ∃ τ₀ > 0, ∀ (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)),
      T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg → ∀ (N : ℕ), 1 ≤ N → timeStep T_time N ≤ τ₀ →
      ∀ (U_h : ℕ → TruncL2 xMax), IsBDF2Solution xMax β Γ (truncLagrangeL2Submodule T r)
        (timeStep T_time N) N u₀ U_h → (∀ m ≤ N, ‖U_h m‖ ≤ R) → ∀ n ≤ N, ‖U_h n -
        truncL2Equiv xMax (TauCeti.Wkp.value (r + 1) (u_wkp (timeNode T_time N n)))‖ ^ 2 ≤
        C * (T.meshSize ^ (2 * (r + 1)) * (‖u_wkp 0‖ ^ 2 + ∫ s' in (0 : ℝ)..T_time,
          ‖u_t_wkp s'‖ ^ 2) + (timeStep T_time N) ^ 4 * ((∫ s' in (0 : ℝ)..T_time,
          ‖u_tt s'‖ ^ 2) + ∫ s' in (0 : ℝ)..T_time, ‖u_ttt s'‖ ^ 2)) :=
  bdf2_convergence_weak_top_sq_le hd hx hγ₁ hγ₁₂ hcreg hr le_rfl hβ hΓ hT hR
    u_wkp u_t_wkp hu_wkp_cont hWeak_wkp hInt_wkp u_t u_tt u_ttt hu_t_cont hu_tt_cont
    hWeak1 hWeak2 hWeak3 hInt3 hSol

/-- **Unconditional Bootstrap $\mathrm{BDF}2$ Existence, Uniqueness, and Convergence**:
combining `existsUnique_bdf2Solution_in_ball_and_norm_le` with `bdf2_convergence_weak_top_sq_le`
under $4 K R \tau \le \frac{1}{2}$ and $\frac{5}{3} K_T \|u_0\| \le \frac{2}{3} R$ (noting
$\|\Pi_h u_0\| \le \|u_0\|$), removes all a priori boundedness assumptions on $U_h^m$. -/
theorem bdf2_convergence_weak_top_bootstrap_sq_le {d r s : ℕ} {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ}
    {b₀ C₀ γ₁ γ₂ c_reg T_time R : ℝ} (hd : 0 < d) (hx : ∀ i, 0 < xMax i) (hγ₁ : 0 < γ₁)
    (hγ₁₂ : γ₁ ≤ γ₂) (hcreg : 0 < c_reg) (hr : 1 ≤ r) (hs : s ≤ r)
    (hβ : IsBoundedBreakageKernel xMax β b₀) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (hT : 0 < T_time) (hR : 0 < R)
    (u_wkp u_t_wkp : ℝ → TauCeti.Wkp volume (truncDomain xMax) 2 (s + 1))
    (hu_wkp_cont : ContinuousOn u_wkp (Icc 0 T_time))
    (hWeak_wkp : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_wkp u_t_wkp 1)
    (hInt_wkp : IntervalIntegrable (fun s' ↦ ‖u_t_wkp s'‖ ^ 2) volume 0 T_time)
    (u_t u_tt u_ttt : ℝ → TruncL2 xMax) (hu_t_cont : ContinuousOn u_t (Icc 0 T_time))
    (hu_tt_cont : ContinuousOn u_tt (Icc 0 T_time))
    (hWeak1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩
      (fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp t))) u_t 1)
    (hWeak2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_t u_tt 1)
    (hWeak3 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_tt u_ttt 1)
    (hInt3 : IntervalIntegrable (fun s' ↦ ‖u_ttt s'‖ ^ 2) volume 0 T_time) {u₀ : TruncL2 xMax}
    (hSol : IsWeakSolutionOn xMax β Γ ⊤
      (fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp t))) u_t u₀ T_time)
    (hInit : (5 / 3 : ℝ) * bdf2StabilityFactor (stabilityConst xMax C₀ b₀) R T_time *
      ‖u₀‖ ≤ (2 / 3 : ℝ) * R) :
    ∃ C > 0, ∃ τ₀ > 0, ∀ (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)),
      T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg → ∀ (N : ℕ), 1 ≤ N → timeStep T_time N ≤ τ₀ →
      4 * stabilityConst xMax C₀ b₀ * R * timeStep T_time N ≤ 1 / 2 →
      (∃ U_h : ℕ → TruncL2 xMax, IsBDF2Solution xMax β Γ (truncLagrangeL2Submodule T r)
        (timeStep T_time N) N u₀ U_h ∧ (∀ n ≤ N, ‖U_h n‖ ≤ R) ∧ (∀ n ≤ N, ‖U_h n -
        truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp (timeNode T_time N n)))‖ ^ 2 ≤
        C * (T.meshSize ^ (2 * (s + 1)) * (‖u_wkp 0‖ ^ 2 + ∫ s' in (0 : ℝ)..T_time,
          ‖u_t_wkp s'‖ ^ 2) + (timeStep T_time N) ^ 4 * ((∫ s' in (0 : ℝ)..T_time,
          ‖u_tt s'‖ ^ 2) + ∫ s' in (0 : ℝ)..T_time, ‖u_ttt s'‖ ^ 2)))) ∧
      ∀ U₁ U₂ : ℕ → TruncL2 xMax,
        IsBDF2Solution xMax β Γ (truncLagrangeL2Submodule T r) (timeStep T_time N) N u₀ U₁ →
        IsBDF2Solution xMax β Γ (truncLagrangeL2Submodule T r) (timeStep T_time N) N u₀ U₂ →
        (∀ n ≤ N, ‖U₁ n‖ ≤ R) → (∀ n ≤ N, ‖U₂ n‖ ≤ R) → ∀ n ≤ N, U₁ n = U₂ n := by
  obtain ⟨C, hC, τ₀, hτ₀, hConv⟩ := bdf2_convergence_weak_top_sq_le hd hx hγ₁ hγ₁₂ hcreg hr hs
    hβ hΓ hT hR.le u_wkp u_t_wkp hu_wkp_cont hWeak_wkp hInt_wkp u_t u_tt u_ttt
    hu_t_cont hu_tt_cont hWeak1 hWeak2 hWeak3 hInt3 hSol
  refine ⟨C, hC, τ₀, hτ₀, fun T hreg N hN hτ_le hτK ↦ ?_⟩
  obtain ⟨⟨U_h, hBDF2, hBall, _⟩, hUniq⟩ := existsUnique_bdf2Solution_in_ball_and_norm_le
    (fun i ↦ (hx i).le) hβ hΓ (truncLagrangeL2Submodule T r) u₀ hT hN hR hτK
    ((mul_le_mul_of_nonneg_left ((truncLagrangeL2Submodule T r).norm_starProjection_apply_le u₀)
      (mul_nonneg (by norm_num) (bdf2StabilityFactor_pos _ _ _).le)).trans hInit)
  exact ⟨⟨U_h, hBDF2, hBall, hConv T hreg N hN hτ_le U_h hBDF2 hBall⟩, hUniq⟩

/-- **Theorem 4.2 (Conditional $\mathrm{BDF}2$ Convergence on $H^1_0(\mathcal{D})$ Test Space)**:
for any exact weak solution (`IsWeakSolutionOn xMax β Γ (truncH10Submodule xMax)`) with
$u \in H^1(0, T; H^{s+1}(\mathcal{D})) \cap H^3(0, T; L^2(\mathcal{D}))$ ($0 \le s \le r$,
$r \ge 1$) and any bounded-amplitude $\mathrm{BDF}2$ solution $U_h^n$ ($\|U_h^m\| \le R$),
$\|U_h^n - u(t^n)\|^2 \le C (h^{2(s+1)} (\|u_0\|_{H^{s+1}}^2 + \int_0^T \|u_t\|_{H^{s+1}}^2\, ds)
+ \tau^4 (\int_0^T \|u_{tt}\|^2\, ds + \int_0^T \|u_{ttt}\|^2\, ds))$ for $\tau \le \tau_0$. -/
theorem bdf2_convergence_sq_le {d r s : ℕ} {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ}
    {b₀ C₀ γ₁ γ₂ c_reg T_time R : ℝ} (hd : 0 < d) (hx : ∀ i, 0 < xMax i) (hγ₁ : 0 < γ₁)
    (hγ₁₂ : γ₁ ≤ γ₂) (hcreg : 0 < c_reg) (hr : 1 ≤ r) (hs : s ≤ r)
    (hβ : IsBoundedBreakageKernel xMax β b₀) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (hT : 0 < T_time) (hR : 0 ≤ R)
    (u_wkp u_t_wkp : ℝ → TauCeti.Wkp volume (truncDomain xMax) 2 (s + 1))
    (hu_wkp_cont : ContinuousOn u_wkp (Icc 0 T_time))
    (hWeak_wkp : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_wkp u_t_wkp 1)
    (hInt_wkp : IntervalIntegrable (fun s' ↦ ‖u_t_wkp s'‖ ^ 2) volume 0 T_time)
    (u_t u_tt u_ttt : ℝ → TruncL2 xMax) (hu_t_cont : ContinuousOn u_t (Icc 0 T_time))
    (hu_tt_cont : ContinuousOn u_tt (Icc 0 T_time))
    (hWeak1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩
      (fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp t))) u_t 1)
    (hWeak2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_t u_tt 1)
    (hWeak3 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_tt u_ttt 1)
    (hInt3 : IntervalIntegrable (fun s' ↦ ‖u_ttt s'‖ ^ 2) volume 0 T_time) {u₀ : TruncL2 xMax}
    (hSol : IsWeakSolutionOn xMax β Γ (truncH10Submodule xMax)
      (fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp t))) u_t u₀ T_time) :
    ∃ C > 0, ∃ τ₀ > 0, ∀ (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)),
      T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg → ∀ (N : ℕ), 1 ≤ N → timeStep T_time N ≤ τ₀ →
      ∀ (U_h : ℕ → TruncL2 xMax), IsBDF2Solution xMax β Γ (truncLagrangeL2Submodule T r)
        (timeStep T_time N) N u₀ U_h → (∀ m ≤ N, ‖U_h m‖ ≤ R) → ∀ n ≤ N, ‖U_h n -
        truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp (timeNode T_time N n)))‖ ^ 2 ≤
        C * (T.meshSize ^ (2 * (s + 1)) * (‖u_wkp 0‖ ^ 2 + ∫ s' in (0 : ℝ)..T_time,
          ‖u_t_wkp s'‖ ^ 2) + (timeStep T_time N) ^ 4 * ((∫ s' in (0 : ℝ)..T_time,
          ‖u_tt s'‖ ^ 2) + ∫ s' in (0 : ℝ)..T_time, ‖u_ttt s'‖ ^ 2)) :=
  bdf2_convergence_weak_top_sq_le hd hx hγ₁ hγ₁₂ hcreg hr hs hβ hΓ hT hR u_wkp u_t_wkp
    hu_wkp_cont hWeak_wkp hInt_wkp u_t u_tt u_ttt hu_t_cont hu_tt_cont hWeak1 hWeak2 hWeak3 hInt3
    ((isWeakSolutionOn_truncH10Submodule_iff_top (fun i ↦ (hx i).le) hβ hΓ).mp hSol)

/-- **Theorem 4.2 (Top-Degree $s = r$ Specialization on $H^1_0(\mathcal{D})$)**: optimal
$O(h^{2(r+1)} + \tau^4)$ fully discrete $\mathrm{BDF}2$ convergence. -/
theorem bdf2_convergence_top_degree_sq_le {d r : ℕ} {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ}
    {b₀ C₀ γ₁ γ₂ c_reg T_time R : ℝ} (hd : 0 < d) (hx : ∀ i, 0 < xMax i) (hγ₁ : 0 < γ₁)
    (hγ₁₂ : γ₁ ≤ γ₂) (hcreg : 0 < c_reg) (hr : 1 ≤ r) (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (hT : 0 < T_time) (hR : 0 ≤ R)
    (u_wkp u_t_wkp : ℝ → TauCeti.Wkp volume (truncDomain xMax) 2 (r + 1))
    (hu_wkp_cont : ContinuousOn u_wkp (Icc 0 T_time))
    (hWeak_wkp : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_wkp u_t_wkp 1)
    (hInt_wkp : IntervalIntegrable (fun s' ↦ ‖u_t_wkp s'‖ ^ 2) volume 0 T_time)
    (u_t u_tt u_ttt : ℝ → TruncL2 xMax) (hu_t_cont : ContinuousOn u_t (Icc 0 T_time))
    (hu_tt_cont : ContinuousOn u_tt (Icc 0 T_time))
    (hWeak1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩
      (fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (r + 1) (u_wkp t))) u_t 1)
    (hWeak2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_t u_tt 1)
    (hWeak3 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_tt u_ttt 1)
    (hInt3 : IntervalIntegrable (fun s' ↦ ‖u_ttt s'‖ ^ 2) volume 0 T_time) {u₀ : TruncL2 xMax}
    (hSol : IsWeakSolutionOn xMax β Γ (truncH10Submodule xMax)
      (fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (r + 1) (u_wkp t))) u_t u₀ T_time) :
    ∃ C > 0, ∃ τ₀ > 0, ∀ (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)),
      T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg → ∀ (N : ℕ), 1 ≤ N → timeStep T_time N ≤ τ₀ →
      ∀ (U_h : ℕ → TruncL2 xMax), IsBDF2Solution xMax β Γ (truncLagrangeL2Submodule T r)
        (timeStep T_time N) N u₀ U_h → (∀ m ≤ N, ‖U_h m‖ ≤ R) → ∀ n ≤ N, ‖U_h n -
        truncL2Equiv xMax (TauCeti.Wkp.value (r + 1) (u_wkp (timeNode T_time N n)))‖ ^ 2 ≤
        C * (T.meshSize ^ (2 * (r + 1)) * (‖u_wkp 0‖ ^ 2 + ∫ s' in (0 : ℝ)..T_time,
          ‖u_t_wkp s'‖ ^ 2) + (timeStep T_time N) ^ 4 * ((∫ s' in (0 : ℝ)..T_time,
          ‖u_tt s'‖ ^ 2) + ∫ s' in (0 : ℝ)..T_time, ‖u_ttt s'‖ ^ 2)) :=
  bdf2_convergence_sq_le hd hx hγ₁ hγ₁₂ hcreg hr le_rfl hβ hΓ hT hR u_wkp u_t_wkp
    hu_wkp_cont hWeak_wkp hInt_wkp u_t u_tt u_ttt hu_t_cont hu_tt_cont hWeak1 hWeak2 hWeak3 hInt3
    hSol

/-- **Unconditional Bootstrap $\mathrm{BDF}2$ Existence, Uniqueness, and Convergence on
$H^1_0(\mathcal{D})$**: removes all a priori boundedness assumptions on $U_h^m$ under
$4 K R \tau \le \frac{1}{2}$ and $\frac{5}{3} K_T \|u_0\| \le \frac{2}{3} R$. -/
theorem bdf2_convergence_bootstrap_sq_le {d r s : ℕ} {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ}
    {b₀ C₀ γ₁ γ₂ c_reg T_time R : ℝ} (hd : 0 < d) (hx : ∀ i, 0 < xMax i) (hγ₁ : 0 < γ₁)
    (hγ₁₂ : γ₁ ≤ γ₂) (hcreg : 0 < c_reg) (hr : 1 ≤ r) (hs : s ≤ r)
    (hβ : IsBoundedBreakageKernel xMax β b₀) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (hT : 0 < T_time) (hR : 0 < R)
    (u_wkp u_t_wkp : ℝ → TauCeti.Wkp volume (truncDomain xMax) 2 (s + 1))
    (hu_wkp_cont : ContinuousOn u_wkp (Icc 0 T_time))
    (hWeak_wkp : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_wkp u_t_wkp 1)
    (hInt_wkp : IntervalIntegrable (fun s' ↦ ‖u_t_wkp s'‖ ^ 2) volume 0 T_time)
    (u_t u_tt u_ttt : ℝ → TruncL2 xMax) (hu_t_cont : ContinuousOn u_t (Icc 0 T_time))
    (hu_tt_cont : ContinuousOn u_tt (Icc 0 T_time))
    (hWeak1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩
      (fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp t))) u_t 1)
    (hWeak2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_t u_tt 1)
    (hWeak3 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T_time, isOpen_Ioo⟩ u_tt u_ttt 1)
    (hInt3 : IntervalIntegrable (fun s' ↦ ‖u_ttt s'‖ ^ 2) volume 0 T_time) {u₀ : TruncL2 xMax}
    (hSol : IsWeakSolutionOn xMax β Γ (truncH10Submodule xMax)
      (fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp t))) u_t u₀ T_time)
    (hInit : (5 / 3 : ℝ) * bdf2StabilityFactor (stabilityConst xMax C₀ b₀) R T_time *
      ‖u₀‖ ≤ (2 / 3 : ℝ) * R) :
    ∃ C > 0, ∃ τ₀ > 0, ∀ (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)),
      T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg → ∀ (N : ℕ), 1 ≤ N → timeStep T_time N ≤ τ₀ →
      4 * stabilityConst xMax C₀ b₀ * R * timeStep T_time N ≤ 1 / 2 →
      (∃ U_h : ℕ → TruncL2 xMax, IsBDF2Solution xMax β Γ (truncLagrangeL2Submodule T r)
        (timeStep T_time N) N u₀ U_h ∧ (∀ n ≤ N, ‖U_h n‖ ≤ R) ∧ (∀ n ≤ N, ‖U_h n -
        truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp (timeNode T_time N n)))‖ ^ 2 ≤
        C * (T.meshSize ^ (2 * (s + 1)) * (‖u_wkp 0‖ ^ 2 + ∫ s' in (0 : ℝ)..T_time,
          ‖u_t_wkp s'‖ ^ 2) + (timeStep T_time N) ^ 4 * ((∫ s' in (0 : ℝ)..T_time,
          ‖u_tt s'‖ ^ 2) + ∫ s' in (0 : ℝ)..T_time, ‖u_ttt s'‖ ^ 2)))) ∧
      ∀ U₁ U₂ : ℕ → TruncL2 xMax,
        IsBDF2Solution xMax β Γ (truncLagrangeL2Submodule T r) (timeStep T_time N) N u₀ U₁ →
        IsBDF2Solution xMax β Γ (truncLagrangeL2Submodule T r) (timeStep T_time N) N u₀ U₂ →
        (∀ n ≤ N, ‖U₁ n‖ ≤ R) → (∀ n ≤ N, ‖U₂ n‖ ≤ R) → ∀ n ≤ N, U₁ n = U₂ n :=
  bdf2_convergence_weak_top_bootstrap_sq_le hd hx hγ₁ hγ₁₂ hcreg hr hs hβ hΓ hT hR u_wkp u_t_wkp
    hu_wkp_cont hWeak_wkp hInt_wkp u_t u_tt u_ttt hu_t_cont hu_tt_cont hWeak1 hWeak2 hWeak3 hInt3
    ((isWeakSolutionOn_truncH10Submodule_iff_top (fun i ↦ (hx i).le) hβ hΓ).mp hSol) hInit

end DiscreteGronwallAndConvergence

end

end Papers.arxiv_2604_10613

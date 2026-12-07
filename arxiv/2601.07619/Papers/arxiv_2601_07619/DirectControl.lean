module

/- Source paper attribution (adapted work):
   Adapted from Luisa Estrada, Sasha Glendinning, Andrew Nugent
   (https://arxiv.org/abs/2601.07619); copyright (c) 2026 the author(s), CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties. Modifications:
   formalized in Lean 4; no endorsement implied. See README.md.
-/

public import PaperLib.Analysis.ODE.GlobalRay

import PaperLib.Analysis.ODE.PeanoDissipative
import PaperLib.Analysis.ODE.Razumikhin
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Direct Control of Continuous Opinion Dynamics (`arXiv:2601.07619`)

Formalization of the microscopic and macroscopic Hegselmann--Krause (HK) continuous opinion dynamics
models, bounded confidence kernel, direct optimal control, sparse $\ell_1$ control, mean-field
Fokker--Planck drift and cost functionals, Proposition 1 (global direct controllability to any
target opinion $x_d \in [-1, 1]$), and Appendix A's gradient-flow Lyapunov analysis together with
compiling errata disproofs and an intended-domain witness.

## Main declarations

- **Uncontrolled HK model**: `Papers.arxiv_2601_07619.boundedConfidenceKernel`,
  `Papers.arxiv_2601_07619.hkDrift`, `Papers.arxiv_2601_07619.IsHKSol`,
  `Papers.arxiv_2601_07619.clampKernel`,
  `Papers.arxiv_2601_07619.hk_mem_Icc_of_initial_mem_Icc`,
  `Papers.arxiv_2601_07619.hk_mem_Icc_of_initial_mem_Icc_of_lipschitz`,
  `Papers.arxiv_2601_07619.hk_existsUnique_global`,
  `Papers.arxiv_2601_07619.hk_spread_le_exp_of_pos`,
  `Papers.arxiv_2601_07619.hk_consensus_of_pos`,
  `Papers.arxiv_2601_07619.hk_consensus_of_pos_Icc`,
  `Papers.arxiv_2601_07619.hk_mean_eq_of_even`.
- **Direct control & mean-field**: `Papers.arxiv_2601_07619.directControlDrift`,
  `Papers.arxiv_2601_07619.IsDirectControlSol`, `Papers.arxiv_2601_07619.directControlCost`,
  `Papers.arxiv_2601_07619.directControlSparseCost`,
  `Papers.arxiv_2601_07619.meanFieldInteractionDrift`,
  `Papers.arxiv_2601_07619.meanFieldDirectControlDrift`,
  `Papers.arxiv_2601_07619.meanFieldControlCost`,
  `Papers.arxiv_2601_07619.IsWeakDirectControlFokkerPlanckSol`,
  `Papers.arxiv_2601_07619.integral_meanFieldInteractionDrift_eq_zero_of_even`.
- **Proposition 1, Appendix A, errata, & witness**:
  `Papers.arxiv_2601_07619.prop_direct_controllability`,
  `Papers.arxiv_2601_07619.prop_direct_controllability_exp_rate`,
  `Papers.arxiv_2601_07619.appPhi`, `Papers.arxiv_2601_07619.appLyapunov`,
  `Papers.arxiv_2601_07619.hasDerivAt_appLyapunov_update`,
  `Papers.arxiv_2601_07619.hasDerivAt_appLyapunov_update_of_even`,
  `Papers.arxiv_2601_07619.hasFDerivAt_appLyapunov_of_even`,
  `Papers.arxiv_2601_07619.directFeedback_eq_zero_iff`,
  `Papers.arxiv_2601_07619.appLyapunov_critical_point_iff_of_even`,
  `Papers.arxiv_2601_07619.isMinOn_appLyapunov_const_target`,
  `Papers.arxiv_2601_07619.appLyapunov_eq_zero_iff`,
  `Papers.arxiv_2601_07619.appendixA_gradient_counterexample_non_even`,
  `Papers.arxiv_2601_07619.directControl_unbounded_initial_counterexample`,
  `Papers.arxiv_2601_07619.hk_box_escape_counterexample_of_neg_outside`,
  `Papers.arxiv_2601_07619.directControl_witness_fin3`.

## Source correspondence

Source paper: `Manuscript.tex`.
- Section 2.1 (Eq. (1), Eq. (2)):
  `boundedConfidenceKernel`, `hkDrift`, `IsHKSol`, `hk_mem_Icc_of_initial_mem_Icc`,
  `hk_existsUnique_global`, `hk_consensus_of_pos`.
- Section 2.2 (Eq. (9), Eq. (10), Remark 1, Eq. (12), Eq. (13), sparse
  cost): `directControlDrift`, `IsDirectControlSol`, `prop_direct_controllability`,
  `directControlCost`, `directControlSparseCost`, `meanFieldInteractionDrift`,
  `meanFieldDirectControlDrift`, `meanFieldControlCost`, `IsWeakDirectControlFokkerPlanckSol`.
- Appendix A: `appPhi`, `appLyapunov`,
  `hasDerivAt_appLyapunov_update_of_even`, `directFeedback_eq_zero_iff`,
  `appLyapunov_critical_point_iff_of_even`.

## Formalization Notes

1. Proposition 1 writes $u : \mathbb{R}^+ \to [-2, 2]^{N \times N}$, whereas the direct-control
   dynamics take $u(t) \in [-2, 2]^N$; formalized with $u : \mathbb{R} \to \mathrm{Fin}\, N \to
   \mathbb{R}$.
2. Proposition 1 omits $x_i(0) \in [-1, 1]$ from Section 2.1; without it, $x_0(0) - x_1(0)$ and
   $u_i(0) = x_d - x_i(0)$ can leave $[-2, 2]$ (`directControl_unbounded_initial_counterexample`).
3. Appendix A's $\partial V / \partial x_\ell = -(\mathrm{hkDrift} + (x_d - x_\ell))$ requires
   $\phi$ even and fails for non-even continuous $\phi : [-2, 2] \to [0, 1]$
   (`appendixA_gradient_counterexample_non_even`). Proposition 1 is proved without symmetry or
   Lipschitz assumptions via Cauchy--Peano existence and Dini trapping.
-/
public section
namespace Papers.arxiv_2601_07619
open Filter MeasureTheory Metric Set Topology
open scoped NNReal

/-! ## Section 1: Uncontrolled Hegselmann--Krause Model and Bounded Confidence Kernel -/
section BoundedConfidence

/-- The bounded confidence kernel $\phi_R(r) = \mathbf{1}_{|r| < R}$ with confidence radius `R`. -/
noncomputable def boundedConfidenceKernel (R r : ℝ) : ℝ := if |r| < R then (1 : ℝ) else 0
theorem boundedConfidenceKernel_def (R r : ℝ) :
    boundedConfidenceKernel R r = if |r| < R then (1 : ℝ) else 0 := by rfl
@[simp, grind =] theorem boundedConfidenceKernel_apply (R r : ℝ) :
    boundedConfidenceKernel R r = if |r| < R then (1 : ℝ) else 0 := by rfl
theorem boundedConfidenceKernel_of_abs_lt {R r : ℝ} (h : |r| < R) :
    boundedConfidenceKernel R r = 1 := by
  rw [boundedConfidenceKernel_apply, ite_eq_left_iff]; exact fun hn ↦ (hn h).elim
theorem boundedConfidenceKernel_of_le_abs {R r : ℝ} (h : R ≤ |r|) :
    boundedConfidenceKernel R r = 0 := by
  rw [boundedConfidenceKernel_apply, ite_eq_right_iff]; exact fun hl ↦ (not_lt.mpr h hl).elim
/-- Symmetry of the bounded confidence kernel: $\phi_R(-r) = \phi_R(r)$. -/
theorem boundedConfidenceKernel_neg (R r : ℝ) :
    boundedConfidenceKernel R (-r) = boundedConfidenceKernel R r := by simp [abs_neg]
theorem boundedConfidenceKernel_zero {R : ℝ} (hR : 0 < R) :
    boundedConfidenceKernel R 0 = 1 := by simp [hR]
theorem boundedConfidenceKernel_of_nonpos {R : ℝ} (hR : R ≤ 0) (r : ℝ) :
    boundedConfidenceKernel R r = 0 := boundedConfidenceKernel_of_le_abs (hR.trans (abs_nonneg r))
/-- The bounded confidence kernel takes values in `[0, 1]`. -/
theorem boundedConfidenceKernel_mem_Icc (R r : ℝ) :
    boundedConfidenceKernel R r ∈ Set.Icc (0 : ℝ) 1 := by
  rw [boundedConfidenceKernel_apply]; split_ifs <;> norm_num
/-- Measurability of `Papers.arxiv_2601_07619.boundedConfidenceKernel R`. -/
theorem measurable_boundedConfidenceKernel (R : ℝ) : Measurable (boundedConfidenceKernel R) :=
  Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
    measurable_const measurable_const
end BoundedConfidence

section HKModel

/-- The uncontrolled Hegselmann--Krause drift
$(N^{-1} \sum_{j=1}^N \phi(x_j - x_i)(x_j - x_i))_{i=1}^N$ on `Fin N → ℝ`. -/
noncomputable def hkDrift (N : ℕ) (φ : ℝ → ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, φ (x j - x i) * (x j - x i)
theorem hkDrift_def (N : ℕ) (φ : ℝ → ℝ) (x : Fin N → ℝ) (i : Fin N) :
    hkDrift N φ x i = (N : ℝ)⁻¹ * ∑ j : Fin N, φ (x j - x i) * (x j - x i) := by rfl
@[simp, grind =] theorem hkDrift_apply (N : ℕ) (φ : ℝ → ℝ) (x : Fin N → ℝ) (i : Fin N) :
    hkDrift N φ x i = (N : ℝ)⁻¹ * ∑ j : Fin N, φ (x j - x i) * (x j - x i) := by rfl
theorem hkDrift_const (N : ℕ) (φ : ℝ → ℝ) (c : ℝ) (i : Fin N) :
    hkDrift N φ (fun _ ↦ c) i = 0 := by simp [hkDrift_apply]

/-- Continuity of the Hegselmann--Krause drift when `φ` is continuous. -/
theorem continuous_hkDrift (N : ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (hkDrift N φ) := by
  rw [continuous_pi_iff]; intro i
  change Continuous (fun x : Fin N → ℝ ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, φ (x j - x i) * (x j - x i))
  fun_prop

/-- At a maximal opinion coordinate `x i`, the HK drift is nonpositive whenever `φ ≥ 0`. -/
theorem hkDrift_le_zero_of_isMax {N : ℕ} {φ : ℝ → ℝ} (hφ : ∀ r, 0 ≤ φ r)
    {x : Fin N → ℝ} {i : Fin N} (hmax : ∀ j : Fin N, x j ≤ x i) : hkDrift N φ x i ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hφ _) (sub_nonpos.mpr (hmax j)))

/-- At a minimal opinion coordinate `x i`, the HK drift is nonnegative whenever `φ ≥ 0`. -/
theorem zero_le_hkDrift_of_isMin {N : ℕ} {φ : ℝ → ℝ} (hφ : ∀ r, 0 ≤ φ r)
    {x : Fin N → ℝ} {i : Fin N} (hmin : ∀ j : Fin N, x i ≤ x j) : 0 ≤ hkDrift N φ x i :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hφ _) (sub_nonneg.mpr (hmin j)))

/-- For an even interaction kernel `φ (-r) = φ r`, the HK drift sums to zero across all agents. -/
theorem sum_hkDrift_eq_zero_of_even (N : ℕ) {φ : ℝ → ℝ} (hφ : ∀ r, φ (-r) = φ r)
    (x : Fin N → ℝ) : ∑ i : Fin N, hkDrift N φ x i = 0 := by
  simp only [hkDrift_apply, ← Finset.mul_sum]
  suffices h : ∑ i : Fin N, ∑ j : Fin N, φ (x j - x i) * (x j - x i) = 0 by rw [h, mul_zero]
  have hswap : (∑ i : Fin N, ∑ j : Fin N, φ (x j - x i) * (x j - x i)) =
      ∑ i : Fin N, ∑ j : Fin N, -(φ (x j - x i) * (x j - x i)) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show x a - x b = -(x b - x a) by ring, hφ]; ring
  simp only [Finset.sum_neg_distrib] at hswap; linarith

/-- Global solution predicate on `[0, ∞)` for the uncontrolled Hegselmann--Krause ODE. -/
def IsHKSol (N : ℕ) (φ : ℝ → ℝ) (x₀ : Fin N → ℝ) (x : ℝ → Fin N → ℝ) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧ x 0 = x₀ ∧
    ∀ t ≥ 0, HasDerivWithinAt x (hkDrift N φ (x t)) (Set.Ici 0) t

theorem isHKSol_def (N : ℕ) (φ : ℝ → ℝ) (x₀ : Fin N → ℝ) (x : ℝ → Fin N → ℝ) :
    IsHKSol N φ x₀ x = (ContinuousOn x (Set.Ici 0) ∧ x 0 = x₀ ∧
      ∀ t ≥ 0, HasDerivWithinAt x (hkDrift N φ (x t)) (Set.Ici 0) t) := by rfl
@[grind =] theorem isHKSol_iff {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ} {x : ℝ → Fin N → ℝ} :
    IsHKSol N φ x₀ x ↔ ContinuousOn x (Set.Ici 0) ∧ x 0 = x₀ ∧
      ∀ t ≥ 0, HasDerivWithinAt x (hkDrift N φ (x t)) (Set.Ici 0) t := Iff.rfl
/-- Equivalence between `Papers.arxiv_2601_07619.IsHKSol` and `ODE.IsGlobalODESolutionIci`. -/
theorem isHKSol_iff_isGlobalODESolutionIci {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} :
    IsHKSol N φ x₀ x ↔ ODE.IsGlobalODESolutionIci (fun _ y ↦ hkDrift N φ y) x₀ x := by
  rw [isHKSol_iff, ODE.isGlobalODESolutionIci_iff]; rfl

/-- Clamped extension of `φ : [-2, 2] → [0, 1]` to `ℝ` via `Set.projIcc (-2) 2`. -/
noncomputable def clampKernel (φ : Set.Icc (-2 : ℝ) 2 → Set.Icc (0 : ℝ) 1) (r : ℝ) : ℝ :=
  (φ (Set.projIcc (-2) 2 (by norm_num) r) : ℝ)
theorem clampKernel_def (φ : Set.Icc (-2 : ℝ) 2 → Set.Icc (0 : ℝ) 1) (r : ℝ) :
    clampKernel φ r = (φ (Set.projIcc (-2) 2 (by norm_num) r) : ℝ) := by rfl
@[simp, grind =] theorem clampKernel_apply (φ : Set.Icc (-2 : ℝ) 2 → Set.Icc (0 : ℝ) 1) (r : ℝ) :
    clampKernel φ r = (φ (Set.projIcc (-2) 2 (by norm_num) r) : ℝ) := by rfl
theorem clampKernel_eq_of_mem_Icc (φ : Set.Icc (-2 : ℝ) 2 → Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : r ∈ Set.Icc (-2 : ℝ) 2) : clampKernel φ r = (φ ⟨r, hr⟩ : ℝ) := by
  rw [clampKernel_apply, Set.projIcc_of_mem (by norm_num) hr]
theorem clampKernel_mem_Icc (φ : Set.Icc (-2 : ℝ) 2 → Set.Icc (0 : ℝ) 1) (r : ℝ) :
    clampKernel φ r ∈ Set.Icc (0 : ℝ) 1 := (φ (Set.projIcc (-2) 2 (by norm_num) r)).2
/-- Continuity of `Papers.arxiv_2601_07619.clampKernel φ` when `φ : [-2, 2] → [0, 1]` is
continuous. -/
theorem continuous_clampKernel {φ : Set.Icc (-2 : ℝ) 2 → Set.Icc (0 : ℝ) 1} (hφ : Continuous φ) :
    Continuous (clampKernel φ) := continuous_subtype_val.comp (hφ.comp continuous_projIcc)

private lemma lipschitzWith_coe_projIcc {a b : ℝ} (h : a ≤ b) :
    LipschitzWith 1 (fun r : ℝ ↦ (Set.projIcc a b h r : ℝ)) := by
  refine LipschitzWith.of_le_add_mul 1 fun r s ↦ ?_
  simp only [NNReal.coe_one, one_mul, Set.coe_projIcc, Real.dist_eq]
  refine max_le ((le_max_left a (min b s)).trans (le_add_of_nonneg_right (abs_nonneg _))) ?_
  rcases le_total b s with hbs | hsb
  · linarith [min_le_left b r, min_eq_left hbs, le_max_right a (min b s), abs_nonneg (r - s)]
  · linarith [min_le_right b r, min_eq_right hsb, le_max_right a (min b s), le_abs_self (r - s)]

private lemma global_ode_box_bounds {N : ℕ} (hN : 0 < N) {x₀ : Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    {v : (Fin N → ℝ) → (Fin N → ℝ)} (hx_cont : ContinuousOn x (Set.Ici 0)) (hx_zero : x 0 = x₀)
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (v (x t)) (Set.Ici 0) t)
    (hmax_nonpos : ∀ z : Fin N → ℝ, ∀ i : Fin N, (∀ j, z j ≤ z i) → v z i ≤ 0)
    (hmin_nonneg : ∀ z : Fin N → ℝ, ∀ i : Fin N, (∀ j, z i ≤ z j) → 0 ≤ v z i)
    {a b : ℝ} (ha : ∀ i, a ≤ x₀ i) (hb : ∀ i, x₀ i ≤ b) :
    ∀ t ≥ 0, ∀ i : Fin N, x t i ∈ Set.Icc a b := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let M : ℝ → ℝ := fun t ↦ Finset.univ.sup' hne (fun i ↦ x t i)
  let mNeg : ℝ → ℝ := fun t ↦ Finset.univ.sup' hne (fun i ↦ -x t i)
  have hderiv : ∀ t ≥ 0, ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ x s i) (v (x t) i) (Set.Ici t) t := fun t ht i ↦
    (hasDerivWithinAt_pi.1 ((hx_deriv t ht).mono (Ici_subset_Ici.mpr ht))) i
  have hM_dini : ∀ t ∈ Set.Ici (0 : ℝ),
      Real.upperRightDini M t ≤ ((-0 * M t : ℝ) : EReal) := fun t ht ↦ by
    rw [show ((-0 * M t : ℝ) : EReal) = 0 by simp]
    refine Real.upperRightDini_finset_sup'_le hne
      (fun i _ ↦ (hderiv t ht i).continuousWithinAt) fun i _ hi ↦ ?_
    rw [Real.upperRightDini_eq_of_hasDerivWithinAt (hderiv t ht i), EReal.coe_nonpos]
    exact hmax_nonpos (x t) i fun j ↦ by
      rw [hi]; exact Finset.le_sup' (fun k ↦ x t k) (Finset.mem_univ j)
  have hm_dini : ∀ t ∈ Set.Ici (0 : ℝ),
      Real.upperRightDini mNeg t ≤ ((-0 * mNeg t : ℝ) : EReal) := fun t ht ↦ by
    rw [show ((-0 * mNeg t : ℝ) : EReal) = 0 by simp]
    refine Real.upperRightDini_finset_sup'_le hne
      (fun i _ ↦ (hderiv t ht i).neg.continuousWithinAt) fun i _ hi ↦ ?_
    have hd : HasDerivWithinAt (fun s ↦ -x s i) (-v (x t) i) (Set.Ici t) t := (hderiv t ht i).neg
    rw [Real.upperRightDini_eq_of_hasDerivWithinAt hd, EReal.coe_nonpos, neg_nonpos]
    exact hmin_nonneg (x t) i fun j ↦ by
      linarith [hi ▸ Finset.le_sup' (fun k ↦ -x t k) (Finset.mem_univ j)]
  have hM_cont : ContinuousOn M (Set.Ici 0) :=
    ContinuousOn.finset_sup'_apply hne fun i _ ↦ (continuousOn_pi.1 hx_cont) i
  have hm_cont : ContinuousOn mNeg (Set.Ici 0) :=
    ContinuousOn.finset_sup'_apply hne fun i _ ↦ ((continuousOn_pi.1 hx_cont) i).neg
  have hM_le := Real.le_mul_exp_of_upperRightDini_le_neg_mul hM_cont hM_dini
  have hm_le := Real.le_mul_exp_of_upperRightDini_le_neg_mul hm_cont hm_dini
  intro t ht i
  have hM0 : M 0 ≤ b := Finset.sup'_le hne _ fun j _ ↦ by rw [hx_zero]; exact hb j
  have hm0 : mNeg 0 ≤ -a := Finset.sup'_le hne _ fun j _ ↦ by rw [hx_zero]; exact neg_le_neg (ha j)
  have hMt : M t ≤ M 0 := by
    simpa only [neg_zero, zero_mul, sub_zero, Real.exp_zero, mul_one] using hM_le t ht
  have hmt : mNeg t ≤ mNeg 0 := by
    simpa only [neg_zero, zero_mul, sub_zero, Real.exp_zero, mul_one] using hm_le t ht
  exact ⟨by linarith [Finset.le_sup' (fun k ↦ -x t k) (Finset.mem_univ i)],
    by linarith [Finset.le_sup' (fun k ↦ x t k) (Finset.mem_univ i)]⟩

/-- **Box invariance of `[-1, 1]^N` for the uncontrolled HK ODE**: if `φ ≥ 0` everywhere and
`x₀ i ∈ [-1, 1]`, every global solution stays in `[-1, 1]^N` for all `t ≥ 0`. -/
theorem hk_mem_Icc_of_initial_mem_Icc {N : ℕ} {φ : ℝ → ℝ} (hφ : ∀ r, 0 ≤ φ r)
    {x₀ : Fin N → ℝ} (hx₀ : ∀ i : Fin N, x₀ i ∈ Set.Icc (-1 : ℝ) 1)
    {x : ℝ → Fin N → ℝ} (hx : IsHKSol N φ x₀ x) :
    ∀ t ≥ 0, ∀ i : Fin N, x t i ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hN : N = 0
  · subst hN; intro _ _ i; exact Fin.elim0 i
  · exact global_ode_box_bounds (Nat.pos_of_ne_zero hN) hx.1 hx.2.1 hx.2.2
      (fun _ _ hmax ↦ hkDrift_le_zero_of_isMax hφ hmax)
      (fun _ _ hmin ↦ zero_le_hkDrift_of_isMin hφ hmin) (fun i ↦ (hx₀ i).1) (fun i ↦ (hx₀ i).2)

private lemma hkDrift_lipschitzOnWith_closedBall {N : ℕ} (hN : 0 < N) {φ : ℝ → ℝ} {K : ℝ≥0}
    {R : ℝ} (hR : 0 ≤ R) (hφ_lip : LipschitzOnWith K φ (Set.Icc (-2 * R) (2 * R))) :
    ∃ L : ℝ≥0, LipschitzOnWith L (hkDrift N φ) (Metric.closedBall (0 : Fin N → ℝ) R) := by
  let M : ℝ := |φ 0| + 2 * (K : ℝ) * R
  let L : ℝ≥0 := (2 * (M + 2 * (K : ℝ) * R)).toNNReal
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, hkDrift_apply, hkDrift_apply, ← mul_sub, ← Finset.sum_sub_distrib,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  have hmem : ∀ z ∈ Metric.closedBall (0 : Fin N → ℝ) R, ∀ k : Fin N, |z k| ≤ R := fun z hz k ↦ by
    have hk := norm_le_pi_norm z k; rw [Real.norm_eq_abs] at hk
    exact hk.trans (mem_closedBall_zero_iff.mp hz)
  have hdiff_mem : ∀ z ∈ Metric.closedBall (0 : Fin N → ℝ) R, ∀ k l : Fin N,
      z k - z l ∈ Set.Icc (-2 * R) (2 * R) := fun z hz k l ↦ by
    have h1 : |z k - z l| ≤ 2 * R :=
      (abs_sub (z k) (z l)).trans (by linarith [hmem z hz k, hmem z hz l])
    exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
  have hbound : ∀ j : Fin N,
      |φ (x j - x i) * (x j - x i) - φ (y j - y i) * (y j - y i)| ≤
        (2 * (M + 2 * (K : ℝ) * R)) * ‖x - y‖ := fun j ↦ by
    have hrx := hdiff_mem x hx j i; have hry := hdiff_mem y hy j i
    have hφ_rx : |φ (x j - x i)| ≤ M := by
      have hd := hφ_lip.dist_le_mul (x j - x i) hrx 0 ⟨by linarith, by linarith⟩
      simp only [Real.dist_eq, sub_zero] at hd
      have h2 : |x j - x i| ≤ 2 * R := by rw [abs_le]; exact ⟨by linarith [hrx.1], hrx.2⟩
      nlinarith [abs_sub_abs_le_abs_sub (φ (x j - x i)) (φ 0), K.coe_nonneg]
    have hφ_diff : |φ (x j - x i) - φ (y j - y i)| ≤ (K : ℝ) * |(x j - x i) - (y j - y i)| := by
      have hd := hφ_lip.dist_le_mul (x j - x i) hrx (y j - y i) hry
      rw [Real.dist_eq, Real.dist_eq] at hd; exact hd
    have hr_diff : |(x j - x i) - (y j - y i)| ≤ 2 * ‖x - y‖ := by
      have hj : |(x - y) j| ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) j
      have hi : |(x - y) i| ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
      rw [show (x j - x i) - (y j - y i) = (x - y) j - (x - y) i by simp [Pi.sub_apply]; ring]
      exact (abs_sub _ _).trans (by linarith)
    rw [show φ (x j - x i) * (x j - x i) - φ (y j - y i) * (y j - y i) =
      φ (x j - x i) * ((x j - x i) - (y j - y i)) +
        (φ (x j - x i) - φ (y j - y i)) * (y j - y i) by ring]
    have ht1 := mul_le_mul hφ_rx hr_diff (abs_nonneg _) (by positivity : 0 ≤ M)
    have ht2 := mul_le_mul (hφ_diff.trans (mul_le_mul_of_nonneg_left hr_diff K.coe_nonneg))
      (abs_le.mpr ⟨by linarith [hry.1], hry.2⟩) (abs_nonneg _)
      (by positivity : 0 ≤ (K : ℝ) * (2 * ‖x - y‖))
    rw [← abs_mul] at ht1 ht2
    exact (abs_add_le _ _).trans (by linarith)
  have hsum_le : |∑ j : Fin N, (φ (x j - x i) * (x j - x i) - φ (y j - y i) * (y j - y i))| ≤
      N * ((2 * (M + 2 * (K : ℝ) * R)) * ‖x - y‖) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hbound j).trans_eq (by simp))
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Real.coe_toNNReal _ (by positivity)]
  calc (N : ℝ)⁻¹ * |∑ j : Fin N, (φ (x j - x i) * (x j - x i) - φ (y j - y i) * (y j - y i))|
    _ ≤ (N : ℝ)⁻¹ * (N * ((2 * (M + 2 * (K : ℝ) * R)) * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg N))
    _ = (2 * (M + 2 * (K : ℝ) * R)) * ‖x - y‖ := by
        rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]

/-- **Global existence and uniqueness for the uncontrolled HK ODE**: if `φ : ℝ → ℝ` is
globally Lipschitz and nonnegative (`0 ≤ φ r`), then for any initial state `x₀ : Fin N → ℝ`
there exists a unique global solution on `[0, ∞)`. -/
theorem hk_existsUnique_global {N : ℕ} {φ : ℝ → ℝ} {K : ℝ≥0} (hφ_lip : LipschitzWith K φ)
    (hφ_nonneg : ∀ r, 0 ≤ φ r) (x₀ : Fin N → ℝ) :
    ∃ x : ℝ → Fin N → ℝ, IsHKSol N φ x₀ x ∧
      ∀ y : ℝ → Fin N → ℝ, IsHKSol N φ x₀ y → Set.EqOn y x (Set.Ici 0) := by
  by_cases hN : N = 0
  · subst hN; refine ⟨fun _ ↦ x₀, ⟨continuousOn_const, rfl, fun t _ ↦ ?_⟩, fun _ _ _ _ ↦ ?_⟩
    · rw [hasDerivWithinAt_pi]; intro i; exact Fin.elim0 i
    · ext i; exact Fin.elim0 i
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let R : ℝ := ‖x₀‖
    let proj : (Fin N → ℝ) → (Fin N → ℝ) :=
      fun z i ↦ (Set.projIcc (-R) R (by linarith [norm_nonneg x₀]) (z i) : ℝ)
    let vTrunc : (Fin N → ℝ) → (Fin N → ℝ) := fun z ↦ hkDrift N φ (proj z)
    have hproj_mem : ∀ z : Fin N → ℝ, proj z ∈ Metric.closedBall (0 : Fin N → ℝ) R := fun z ↦ by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (norm_nonneg x₀)]
      intro i; rw [Real.norm_eq_abs, abs_le]
      exact (Set.projIcc (-R) R (by linarith [norm_nonneg x₀]) (z i)).2
    have hproj_lip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i; rw [Pi.sub_apply, Real.norm_eq_abs, ← Real.dist_eq]
      have h1 := (lipschitzWith_coe_projIcc
        (by linarith [norm_nonneg x₀] : -R ≤ R)).dist_le_mul (z₁ i) (z₂ i)
      rw [NNReal.coe_one, one_mul] at h1
      exact h1.trans (by simpa [Real.dist_eq, Real.norm_eq_abs] using norm_le_pi_norm (z₁ - z₂) i)
    obtain ⟨L, hL_lip⟩ := hkDrift_lipschitzOnWith_closedBall hNpos
      (norm_nonneg x₀) hφ_lip.lipschitzOnWith
    have hv_lip : LipschitzWith L vTrunc := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      have hd := hproj_lip.dist_le_mul z₁ z₂; rw [NNReal.coe_one, one_mul] at hd
      exact (hL_lip.dist_le_mul _ (hproj_mem z₁) _ (hproj_mem z₂)).trans
        (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
    obtain ⟨x, hx_sol, -⟩ := ODE.existsUnique_isGlobalODESolutionIci (E := Fin N → ℝ)
      (f := fun _ z ↦ vTrunc z) (L := fun _ ↦ (L : ℝ)) continuousOn_const
      (fun _ ↦ continuousOn_const)
      (fun _ _ u v ↦ by simpa [dist_eq_norm] using hv_lip.dist_le_mul u v) x₀
    have hx₀_bds : ∀ i : Fin N, -R ≤ x₀ i ∧ x₀ i ≤ R := fun i ↦
      abs_le.mp (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x₀ i)
    have hx_box := global_ode_box_bounds hNpos hx_sol.continuousOn hx_sol.apply_zero
      (fun t ht ↦ hx_sol.hasDerivWithinAt ht)
      (fun _ _ hmax ↦ hkDrift_le_zero_of_isMax hφ_nonneg fun j ↦
        Subtype.coe_le_coe.mpr (Set.monotone_projIcc (by linarith [norm_nonneg x₀]) (hmax j)))
      (fun _ _ hmin ↦ zero_le_hkDrift_of_isMin hφ_nonneg fun j ↦
        Subtype.coe_le_coe.mpr (Set.monotone_projIcc (by linarith [norm_nonneg x₀]) (hmin j)))
      (fun i ↦ (hx₀_bds i).1) (fun i ↦ (hx₀_bds i).2)
    have hproj_eq : ∀ {z : Fin N → ℝ}, (∀ i, z i ∈ Set.Icc (-R) R) → proj z = z := fun hz ↦ by
      ext i; exact congrArg Subtype.val (Set.projIcc_of_mem (by linarith [norm_nonneg x₀]) (hz i))
    refine ⟨x, ⟨hx_sol.continuousOn, hx_sol.apply_zero, fun t ht ↦ by
      have hd := hx_sol.hasDerivWithinAt ht
      change HasDerivWithinAt x (hkDrift N φ (proj (x t))) (Set.Ici 0) t at hd
      rwa [hproj_eq (hx_box t ht)] at hd⟩, fun y hy ↦ ?_⟩
    have hy_box := global_ode_box_bounds hNpos hy.1 hy.2.1 hy.2.2
      (fun _ _ hmax ↦ hkDrift_le_zero_of_isMax hφ_nonneg hmax)
      (fun _ _ hmin ↦ zero_le_hkDrift_of_isMin hφ_nonneg hmin)
      (fun i ↦ (hx₀_bds i).1) (fun i ↦ (hx₀_bds i).2)
    have hy_trunc : ODE.IsGlobalODESolutionIci (fun _ z ↦ vTrunc z) x₀ y := by
      rw [ODE.isGlobalODESolutionIci_iff]; refine ⟨hy.1, hy.2.1, fun t ht ↦ ?_⟩
      change HasDerivWithinAt y (hkDrift N φ (proj (y t))) (Set.Ici 0) t
      rw [hproj_eq (hy_box t ht)]; exact hy.2.2 t ht
    exact ODE.eqOn_of_isGlobalODESolutionIci (L := fun _ ↦ (L : ℝ)) continuousOn_const
      (fun _ _ u v ↦ by simpa [dist_eq_norm] using hv_lip.dist_le_mul u v) hy_trunc hx_sol

/-- **Box invariance for Lipschitz interaction functions only known to be nonnegative on
`[-2, 2]`**: if `φ : ℝ → ℝ` is globally Lipschitz and `φ r ∈ [0, 1]` on `[-2, 2]`, then any HK
solution starting in `[-1, 1]^N` stays in `[-1, 1]^N` for all `t ≥ 0`. -/
theorem hk_mem_Icc_of_initial_mem_Icc_of_lipschitz {N : ℕ} {φ : ℝ → ℝ} {K : ℝ≥0}
    (hφ_lip : LipschitzWith K φ) (hφ_mem : ∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r ∈ Set.Icc (0 : ℝ) 1)
    {x₀ : Fin N → ℝ} (hx₀ : ∀ i : Fin N, x₀ i ∈ Set.Icc (-1 : ℝ) 1)
    {x : ℝ → Fin N → ℝ} (hx : IsHKSol N φ x₀ x) :
    ∀ t ≥ 0, ∀ i : Fin N, x t i ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hN : N = 0
  · subst hN; intro _ _ i; exact Fin.elim0 i
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let φc : ℝ → ℝ := fun r ↦ φ (Set.projIcc (-2) 2 (by norm_num) r)
    have hφc_lip : LipschitzWith K φc := by
      simpa only [mul_one, Function.comp_def] using
        hφ_lip.comp (lipschitzWith_coe_projIcc (by norm_num : (-2 : ℝ) ≤ 2))
    have hφc_nonneg : ∀ r, 0 ≤ φc r := fun r ↦ (hφ_mem _ (Set.projIcc (-2) 2 (by norm_num) r).2).1
    obtain ⟨xc, hxc, -⟩ := hk_existsUnique_global hφc_lip hφc_nonneg x₀
    have hxc_box := hk_mem_Icc_of_initial_mem_Icc hφc_nonneg hx₀ hxc
    have hxc_orig : IsHKSol N φ x₀ xc := ⟨hxc.1, hxc.2.1, fun t ht ↦ by
      have hdrift : hkDrift N φc (xc t) = hkDrift N φ (xc t) := by
        ext i; simp only [hkDrift_apply]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdiff : xc t j - xc t i ∈ Set.Icc (-2 : ℝ) 2 :=
          ⟨by linarith [(hxc_box t ht j).1, (hxc_box t ht i).2],
            by linarith [(hxc_box t ht j).2, (hxc_box t ht i).1]⟩
        simp only [φc, Set.projIcc_of_mem (by norm_num) hdiff]
      rw [← hdrift]; exact hxc.2.2 t ht⟩
    intro t ht i
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hx.1.mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Set.Ici 0))
    let R : ℝ := max C 1
    obtain ⟨L, hL⟩ := hkDrift_lipschitzOnWith_closedBall hNpos
      (le_trans zero_le_one (le_max_right C 1)) hφ_lip.lipschitzOnWith
    have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ z ↦ hkDrift N φ z)
      (s := fun _ ↦ Metric.closedBall (0 : Fin N → ℝ) R) (K := L) (fun _ _ ↦ hL)
      (hx.1.mono Icc_subset_Ici_self) (fun s hs ↦ (hx.2.2 s hs.1).mono (Ici_subset_Ici.mpr hs.1))
      (fun s hs ↦ mem_closedBall_zero_iff.mpr
        ((hC s (Ico_subset_Icc_self hs)).trans (le_max_left _ _)))
      (hxc_orig.1.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hxc_orig.2.2 s hs.1).mono (Ici_subset_Ici.mpr hs.1))
      (fun s hs ↦ mem_closedBall_zero_iff.mpr (by
        rw [pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_right C 1))]; intro k
        have hk := hxc_box s hs.1 k; rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hk.1, le_max_right C 1], by linarith [hk.2, le_max_right C 1]⟩))
      (by rw [hx.2.1, hxc_orig.2.1, dist_self]) t ⟨ht, le_rfl⟩
    rw [zero_mul] at hdist; rw [show x t = xc t from dist_le_zero.mp hdist]; exact hxc_box t ht i

/-- Exponential diameter decay for the uncontrolled HK ODE when `φ ≥ c`. -/
theorem hk_spread_le_exp_of_pos {N : ℕ} [NeZero N] {φ : ℝ → ℝ} {c : ℝ}
    (hφ : ∀ r, c ≤ φ r) {x₀ : Fin N → ℝ} {x : ℝ → Fin N → ℝ} (hx : IsHKSol N φ x₀ x) :
    let D₀ : ℝ :=
      Finset.univ.sup' Finset.univ_nonempty (fun p : Fin N × Fin N ↦ x₀ p.1 - x₀ p.2)
    ∀ t ≥ 0, ∀ i j : Fin N, x t i - x t j ≤ D₀ * Real.exp (-c * t) := by
  intro D₀ t ht i j
  have hne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty := Finset.univ_nonempty
  let D : ℝ → ℝ := fun s ↦ Finset.univ.sup' hne (fun p : Fin N × Fin N ↦ x s p.1 - x s p.2)
  have hderiv : ∀ s ≥ 0, ∀ p : Fin N × Fin N,
      HasDerivWithinAt (fun τ ↦ x τ p.1 - x τ p.2)
        (hkDrift N φ (x s) p.1 - hkDrift N φ (x s) p.2) (Set.Ici s) s := fun s hs p ↦
    ((hasDerivWithinAt_pi.1 ((hx.2.2 s hs).mono (Ici_subset_Ici.mpr hs))) p.1).sub
      ((hasDerivWithinAt_pi.1 ((hx.2.2 s hs).mono (Ici_subset_Ici.mpr hs))) p.2)
  have hD_dini : ∀ s ∈ Set.Ici (0 : ℝ),
      Real.upperRightDini D s ≤ ((-c * D s : ℝ) : EReal) := fun s hs ↦ by
    refine Real.upperRightDini_finset_sup'_le hne
      (fun p _ ↦ (hderiv s hs p).continuousWithinAt) fun p _ hp ↦ ?_
    rw [Real.upperRightDini_eq_of_hasDerivWithinAt (hderiv s hs p), EReal.coe_le_coe_iff]
    have hmax : ∀ k : Fin N, x s k ≤ x s p.1 := fun k ↦ by
      linarith [hp ▸ Finset.le_sup' (fun q : Fin N × Fin N ↦ x s q.1 - x s q.2)
        (Finset.mem_univ (k, p.2))]
    have hmin : ∀ k : Fin N, x s p.2 ≤ x s k := fun k ↦ by
      linarith [hp ▸ Finset.le_sup' (fun q : Fin N × Fin N ↦ x s q.1 - x s q.2)
        (Finset.mem_univ (p.1, k))]
    have h1 : hkDrift N φ (x s) p.1 ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, c * (x s k - x s p.1) := by
      rw [hkDrift_apply]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
        nlinarith [hφ (x s k - x s p.1), hmax k]) (inv_nonneg.mpr (Nat.cast_nonneg N))
    have h2 : (N : ℝ)⁻¹ * ∑ k : Fin N, c * (x s k - x s p.2) ≤ hkDrift N φ (x s) p.2 := by
      rw [hkDrift_apply]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
        nlinarith [hφ (x s k - x s p.2), hmin k]) (inv_nonneg.mpr (Nat.cast_nonneg N))
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    calc hkDrift N φ (x s) p.1 - hkDrift N φ (x s) p.2
      _ ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, c * (x s k - x s p.1) -
            (N : ℝ)⁻¹ * ∑ k : Fin N, c * (x s k - x s p.2) := sub_le_sub h1 h2
      _ = (N : ℝ)⁻¹ * ∑ _k : Fin N, (-c * (x s p.1 - x s p.2)) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = -c * D s := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul, hp]
  have hD_cont : ContinuousOn D (Set.Ici 0) := ContinuousOn.finset_sup'_apply hne fun p _ ↦
    ((continuousOn_pi.1 hx.1) p.1).sub ((continuousOn_pi.1 hx.1) p.2)
  have hle := Real.le_mul_exp_of_upperRightDini_le_neg_mul hD_cont hD_dini t ht
  rw [show D 0 = D₀ by simp only [D, D₀, hx.2.1], sub_zero] at hle
  exact (Finset.le_sup' (fun q : Fin N × Fin N ↦ x t q.1 - x t q.2)
    (Finset.mem_univ (i, j))).trans hle

/-- **Unconditional consensus for strictly positive interaction kernels**: if `0 < c ≤ φ r` for
all `r`, then every global HK solution converges to a common consensus opinion `L`. -/
theorem hk_consensus_of_pos {N : ℕ} [NeZero N] {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hφ : ∀ r, c ≤ φ r) {x₀ : Fin N → ℝ} {x : ℝ → Fin N → ℝ} (hx : IsHKSol N φ x₀ x) :
    ∃ L : ℝ, ∀ i : Fin N, Filter.Tendsto (fun t ↦ x t i) Filter.atTop (nhds L) := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  let M : ℝ → ℝ := fun t ↦ Finset.univ.sup' hne (fun i ↦ x t i)
  have hφ_nonneg : ∀ r, 0 ≤ φ r := fun r ↦ hc.le.trans (hφ r)
  have hderiv : ∀ t ≥ 0, ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ x s i) (hkDrift N φ (x t) i) (Set.Ici t) t := fun t ht i ↦
    (hasDerivWithinAt_pi.1 ((hx.2.2 t ht).mono (Ici_subset_Ici.mpr ht))) i
  have hM_cont : ContinuousOn M (Set.Ici 0) :=
    ContinuousOn.finset_sup'_apply hne fun i _ ↦ (continuousOn_pi.1 hx.1) i
  have hM_anti : AntitoneOn M (Set.Ici 0) := fun s hs t ht hst ↦ by
    have hM_dini : ∀ τ ∈ Set.Ici s,
        Real.upperRightDini M τ ≤ ((-0 * M τ : ℝ) : EReal) := fun τ hτ ↦ by
      rw [show ((-0 * M τ : ℝ) : EReal) = 0 by simp]
      refine Real.upperRightDini_finset_sup'_le hne
        (fun i _ ↦ (hderiv τ (hs.trans hτ) i).continuousWithinAt) fun i _ hi ↦ ?_
      rw [Real.upperRightDini_eq_of_hasDerivWithinAt (hderiv τ (hs.trans hτ) i), EReal.coe_nonpos]
      exact hkDrift_le_zero_of_isMax hφ_nonneg fun j ↦ by
        rw [hi]; exact Finset.le_sup' (fun k ↦ x τ k) (Finset.mem_univ j)
    simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using
      Real.le_mul_exp_of_upperRightDini_le_neg_mul
        (hM_cont.mono (Ici_subset_Ici.mpr hs)) hM_dini t hst
  let m₀ : ℝ := Finset.univ.inf' hne x₀
  have hM_bdd : BddBelow (M '' Set.Ici 0) := by
    refine ⟨m₀, ?_⟩; rintro y ⟨t, ht, rfl⟩
    obtain ⟨j₀, -, -⟩ := Finset.exists_mem_eq_inf' hne x₀
    have ha : ∀ i, m₀ ≤ x₀ i := fun i ↦ Finset.inf'_le x₀ (Finset.mem_univ i)
    have hb : ∀ i, x₀ i ≤ Finset.univ.sup' hne x₀ := fun i ↦ Finset.le_sup' x₀ (Finset.mem_univ i)
    have hbox := global_ode_box_bounds (NeZero.pos N) hx.1 hx.2.1 hx.2.2
      (fun _ _ hmax ↦ hkDrift_le_zero_of_isMax hφ_nonneg hmax)
      (fun _ _ hmin ↦ zero_le_hkDrift_of_isMin hφ_nonneg hmin) ha hb t ht j₀
    linarith [hbox.1, Finset.le_sup' (fun k ↦ x t k) (Finset.mem_univ j₀)]
  let L : ℝ := sInf (M '' Set.Ici 0)
  have hM_tend : Filter.Tendsto M Filter.atTop (nhds L) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨y, ⟨T, hT, rfl⟩, hLT⟩ := exists_lt_of_csInf_lt
      (⟨M 0, 0, self_mem_Ici, rfl⟩ : (M '' Set.Ici 0).Nonempty) (lt_add_of_pos_right L hε)
    refine ⟨T, fun t ht ↦ ?_⟩; have ht0 : 0 ≤ t := (mem_Ici.mp hT).trans ht
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hM_bdd ⟨t, ht0, rfl⟩))]
    linarith [hM_anti hT ht0 ht]
  let D₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : Fin N × Fin N ↦ x₀ p.1 - x₀ p.2)
  have hD_tend : Filter.Tendsto (fun t ↦ D₀ * Real.exp (-c * t)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) Filter.tendsto_id)).const_mul D₀
  refine ⟨L, fun i ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hM_tend.sub hD_tend) hM_tend ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' hne (fun j ↦ x t j)
    have hspread := hk_spread_le_exp_of_pos hφ hx t ht k i
    have hMk : M t = x t k := hk
    rw [show -(c * t) = -c * t by ring]; linarith
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
    exact Finset.le_sup' (fun j ↦ x t j) (Finset.mem_univ i)

/-- Consensus for strictly positive kernels on `[-2, 2]` with initial opinions in `[-1, 1]`. -/
theorem hk_consensus_of_pos_Icc {N : ℕ} [NeZero N] {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hφ_nonneg : ∀ r, 0 ≤ φ r) (hφ_pos : ∀ r ∈ Set.Icc (-2 : ℝ) 2, c ≤ φ r)
    {x₀ : Fin N → ℝ} (hx₀ : ∀ i : Fin N, x₀ i ∈ Set.Icc (-1 : ℝ) 1)
    {x : ℝ → Fin N → ℝ} (hx : IsHKSol N φ x₀ x) :
    ∃ L : ℝ, ∀ i : Fin N, Filter.Tendsto (fun t ↦ x t i) Filter.atTop (nhds L) := by
  let φExt : ℝ → ℝ := fun r ↦ max c (φ r)
  have hbox := hk_mem_Icc_of_initial_mem_Icc hφ_nonneg hx₀ hx
  refine hk_consensus_of_pos hc (fun r ↦ le_max_left c (φ r)) ⟨hx.1, hx.2.1, fun t ht ↦ ?_⟩
  have heq : hkDrift N φ (x t) = hkDrift N φExt (x t) := by
    ext i; simp only [hkDrift_apply]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdiff : x t j - x t i ∈ Set.Icc (-2 : ℝ) 2 :=
      ⟨by linarith [(hbox t ht j).1, (hbox t ht i).2],
        by linarith [(hbox t ht j).2, (hbox t ht i).1]⟩
    simp only [φExt, max_eq_right (hφ_pos _ hdiff)]
  rw [← heq]; exact hx.2.2 t ht

/-- Conservation of the population mean opinion for even interaction kernels `φ (-r) = φ r`. -/
theorem hk_mean_eq_of_even {N : ℕ} {φ : ℝ → ℝ} (hφ : ∀ r, φ (-r) = φ r)
    {x₀ : Fin N → ℝ} {x : ℝ → Fin N → ℝ} (hx : IsHKSol N φ x₀ x) :
    ∀ t ≥ 0, (N : ℝ)⁻¹ * ∑ i : Fin N, x t i = (N : ℝ)⁻¹ * ∑ i : Fin N, x₀ i := by
  intro t ht
  let m : ℝ → ℝ := fun s ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, x s i
  have hm_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt m 0 (Set.Icc 0 t) s := fun s hs ↦ by
    have hsum : HasDerivWithinAt (fun τ ↦ ∑ i : Fin N, x τ i)
        (∑ i : Fin N, hkDrift N φ (x s) i) (Set.Icc 0 t) s :=
      HasDerivWithinAt.fun_sum fun i _ ↦
        (hasDerivWithinAt_pi.1 ((hx.2.2 s hs.1).mono Icc_subset_Ici_self)) i
    have hmul := hsum.const_mul (N : ℝ)⁻¹
    rwa [sum_hkDrift_eq_zero_of_even N hφ (x s), mul_zero] at hmul
  have hm_cont : ContinuousOn m (Set.Icc 0 t) := by
    have hx_i : ∀ i : Fin N, ContinuousOn (fun s ↦ x s i) (Set.Icc 0 t) :=
      continuousOn_pi.1 (hx.1.mono Icc_subset_Ici_self)
    fun_prop
  have hftc : ∫ _ in (0 : ℝ)..t, (0 : ℝ) = m t - m 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right (by rwa [uIcc_of_le ht]) (fun s hs ↦ by
      rw [min_eq_left ht, max_eq_right ht] at hs
      exact ((hm_deriv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  linarith [show m 0 = (N : ℝ)⁻¹ * ∑ i : Fin N, x₀ i by simp [m, hx.2.1]]
end HKModel

/-! ## Section 2: Directly Controlled HK ODE, Cost Functionals, and Mean-Field Drift -/
section DirectControlModel

/-- Directly controlled HK drift
$(N^{-1} \sum_{j=1}^N \phi(x_j - x_i)(x_j - x_i) + u_i(t))_{i=1}^N$. -/
noncomputable def directControlDrift (N : ℕ) (φ : ℝ → ℝ) (u : ℝ → Fin N → ℝ)
    (x : Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ := hkDrift N φ x i + u t i
theorem directControlDrift_def (N : ℕ) (φ : ℝ → ℝ) (u : ℝ → Fin N → ℝ)
    (x : Fin N → ℝ) (t : ℝ) (i : Fin N) :
    directControlDrift N φ u x t i = hkDrift N φ x i + u t i := by rfl
@[simp, grind =] theorem directControlDrift_apply (N : ℕ) (φ : ℝ → ℝ) (u : ℝ → Fin N → ℝ)
    (x : Fin N → ℝ) (t : ℝ) (i : Fin N) :
    directControlDrift N φ u x t i = hkDrift N φ x i + u t i := by rfl
@[simp] theorem directControlDrift_zero (N : ℕ) (φ : ℝ → ℝ) (x : Fin N → ℝ) (t : ℝ) :
    directControlDrift N φ 0 x t = hkDrift N φ x := by ext i; simp

/-- Global solution predicate on `[0, ∞)` for the directly controlled HK ODE. -/
def IsDirectControlSol (N : ℕ) (φ : ℝ → ℝ) (u : ℝ → Fin N → ℝ)
    (x₀ : Fin N → ℝ) (x : ℝ → Fin N → ℝ) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧ x 0 = x₀ ∧
    ∀ t ≥ 0, HasDerivWithinAt x (directControlDrift N φ u (x t) t) (Set.Ici 0) t
theorem isDirectControlSol_def (N : ℕ) (φ : ℝ → ℝ) (u : ℝ → Fin N → ℝ)
    (x₀ : Fin N → ℝ) (x : ℝ → Fin N → ℝ) :
    IsDirectControlSol N φ u x₀ x = (ContinuousOn x (Set.Ici 0) ∧ x 0 = x₀ ∧
      ∀ t ≥ 0, HasDerivWithinAt x (directControlDrift N φ u (x t) t) (Set.Ici 0) t) := by rfl
@[grind =] theorem isDirectControlSol_iff {N : ℕ} {φ : ℝ → ℝ} {u : ℝ → Fin N → ℝ}
    {x₀ : Fin N → ℝ} {x : ℝ → Fin N → ℝ} :
    IsDirectControlSol N φ u x₀ x ↔ ContinuousOn x (Set.Ici 0) ∧ x 0 = x₀ ∧
      ∀ t ≥ 0, HasDerivWithinAt x (directControlDrift N φ u (x t) t) (Set.Ici 0) t := Iff.rfl
/-- Equivalence between `Papers.arxiv_2601_07619.IsDirectControlSol` and
`ODE.IsGlobalODESolutionIci`. -/
theorem isDirectControlSol_iff_isGlobalODESolutionIci {N : ℕ} {φ : ℝ → ℝ} {u : ℝ → Fin N → ℝ}
    {x₀ : Fin N → ℝ} {x : ℝ → Fin N → ℝ} : IsDirectControlSol N φ u x₀ x ↔
      ODE.IsGlobalODESolutionIci (fun t y ↦ directControlDrift N φ u y t) x₀ x := by
  rw [isDirectControlSol_iff, ODE.isGlobalODESolutionIci_iff]; rfl
theorem isHKSol_iff_isDirectControlSol_zero {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} : IsHKSol N φ x₀ x ↔ IsDirectControlSol N φ 0 x₀ x := by
  simp [isHKSol_iff, isDirectControlSol_iff]

/-- The quadratic optimal control cost functional $\mathcal{J}(x, u)$. -/
noncomputable def directControlCost (N : ℕ) (x_d ν T : ℝ) (x u : ℝ → Fin N → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    ((∑ i : Fin N, (1 / 2 : ℝ) * (x t i - x_d) ^ 2) + (ν / 2) * ∑ i : Fin N, (u t i) ^ 2)
theorem directControlCost_def (N : ℕ) (x_d ν T : ℝ) (x u : ℝ → Fin N → ℝ) :
    directControlCost N x_d ν T x u = ∫ t in (0 : ℝ)..T, ((∑ i : Fin N, (1 / 2 : ℝ) *
      (x t i - x_d) ^ 2) + (ν / 2) * ∑ i : Fin N, (u t i) ^ 2) := by rfl
@[simp, grind =] theorem directControlCost_apply (N : ℕ) (x_d ν T : ℝ) (x u : ℝ → Fin N → ℝ) :
    directControlCost N x_d ν T x u = ∫ t in (0 : ℝ)..T, ((∑ i : Fin N, (1 / 2 : ℝ) *
      (x t i - x_d) ^ 2) + (ν / 2) * ∑ i : Fin N, (u t i) ^ 2) := by rfl
/-- Nonnegativity of `Papers.arxiv_2601_07619.directControlCost` when `0 ≤ ν` and `0 ≤ T`. -/
theorem directControlCost_nonneg {N : ℕ} {x_d ν T : ℝ} {x u : ℝ → Fin N → ℝ}
    (hν : 0 ≤ ν) (hT : 0 ≤ T) : 0 ≤ directControlCost N x_d ν T x u := by
  rw [directControlCost_apply]
  exact intervalIntegral.integral_nonneg hT fun t _ ↦ add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
theorem directControlCost_const_target_zero (N : ℕ) (x_d ν T : ℝ) :
    directControlCost N x_d ν T (fun _ _ ↦ x_d) (fun _ _ ↦ 0) = 0 := by
  simp [directControlCost_apply]

/-- The sparse $\ell_1$ control cost functional $\mathcal{J}_1(x, u)$. -/
noncomputable def directControlSparseCost (N : ℕ) (x_d ν T : ℝ) (x u : ℝ → Fin N → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    ((∑ i : Fin N, (1 / 2 : ℝ) * (x t i - x_d) ^ 2) + (ν / 2) * ∑ i : Fin N, |u t i|)
theorem directControlSparseCost_def (N : ℕ) (x_d ν T : ℝ) (x u : ℝ → Fin N → ℝ) :
    directControlSparseCost N x_d ν T x u = ∫ t in (0 : ℝ)..T, ((∑ i : Fin N, (1 / 2 : ℝ) *
      (x t i - x_d) ^ 2) + (ν / 2) * ∑ i : Fin N, |u t i|) := by rfl
@[simp, grind =] theorem directControlSparseCost_apply (N : ℕ) (x_d ν T : ℝ)
    (x u : ℝ → Fin N → ℝ) :
    directControlSparseCost N x_d ν T x u = ∫ t in (0 : ℝ)..T, ((∑ i : Fin N, (1 / 2 : ℝ) *
      (x t i - x_d) ^ 2) + (ν / 2) * ∑ i : Fin N, |u t i|) := by rfl
/-- Nonnegativity of `Papers.arxiv_2601_07619.directControlSparseCost` when `0 ≤ ν` and
`0 ≤ T`. -/
theorem directControlSparseCost_nonneg {N : ℕ} {x_d ν T : ℝ} {x u : ℝ → Fin N → ℝ}
    (hν : 0 ≤ ν) (hT : 0 ≤ T) : 0 ≤ directControlSparseCost N x_d ν T x u := by
  rw [directControlSparseCost_apply]
  exact intervalIntegral.integral_nonneg hT fun t _ ↦ add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Mean-field interaction drift
$\mathcal{P}[\mu](x) = \int_{-1}^1 \phi(y - x)(y - x)\mu(y, t)\, dy$. -/
noncomputable def meanFieldInteractionDrift (φ : ℝ → ℝ) (μ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, φ (y - x) * (y - x) * μ y t
theorem meanFieldInteractionDrift_def (φ : ℝ → ℝ) (μ : ℝ → ℝ → ℝ) (t x : ℝ) :
    meanFieldInteractionDrift φ μ t x = ∫ y in (-1 : ℝ)..1, φ (y - x) * (y - x) * μ y t := by rfl
@[simp, grind =] theorem meanFieldInteractionDrift_apply (φ : ℝ → ℝ) (μ : ℝ → ℝ → ℝ) (t x : ℝ) :
    meanFieldInteractionDrift φ μ t x = ∫ y in (-1 : ℝ)..1, φ (y - x) * (y - x) * μ y t := by rfl

/-- For an even kernel `φ (-r) = φ r` and continuous `μ (·, t)` on `[-1, 1]`,
$\int_{-1}^1 \mathcal{P}[\mu](x)\,\mu(x, t)\, dx = 0$. -/
theorem integral_meanFieldInteractionDrift_eq_zero_of_even {φ : ℝ → ℝ}
    (hφ_even : ∀ r, φ (-r) = φ r) (hφ_cont : Continuous φ)
    {μ : ℝ → ℝ → ℝ} {t : ℝ} (hμ_cont : ContinuousOn (fun x ↦ μ x t) (Set.Icc (-1 : ℝ) 1)) :
    ∫ x in (-1 : ℝ)..1, meanFieldInteractionDrift φ μ t x * μ x t = 0 := by
  let F : ℝ → ℝ → ℝ := fun x y ↦ φ (y - x) * (y - x) * μ y t * μ x t
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
    (((hφ_cont.comp_continuousOn (continuousOn_snd.sub continuousOn_fst)).mul
      (continuousOn_snd.sub continuousOn_fst)).mul
        (hμ_cont.comp continuousOn_snd
          fun (_ : ℝ × ℝ) (hp : _ ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ↦ hp.2)).mul
          (hμ_cont.comp continuousOn_fst
            fun (_ : ℝ × ℝ) (hp : _ ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ↦ hp.1)
  have hF_int : IntegrableOn (Function.uncurry F) (Set.uIoc (-1 : ℝ) 1 ×ˢ Set.uIoc (-1 : ℝ) 1) := by
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap
    (a := (-1 : ℝ)) (b := 1) (c := (-1 : ℝ)) (d := 1) hF_int
  have hlhs : (∫ x in (-1 : ℝ)..1, meanFieldInteractionDrift φ μ t x * μ x t) =
      ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, F x y := by
    congr 1; ext x; rw [meanFieldInteractionDrift_apply, ← intervalIntegral.integral_mul_const]
  have hrhs : (∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, F x y) =
      -(∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, F x y) := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext y; rw [← intervalIntegral.integral_neg]
    congr 1; ext x; dsimp only [F]; rw [show y - x = -(x - y) by ring, hφ_even]; ring
  rw [hlhs]; rw [hrhs] at hswap; linarith

/-- Mean-field direct-control drift $\mathcal{H}[\mu](x) = \kappa^{-1}(x_d - x)$. -/
noncomputable def meanFieldDirectControlDrift (κ x_d x : ℝ) : ℝ := κ⁻¹ * (x_d - x)
theorem meanFieldDirectControlDrift_def (κ x_d x : ℝ) :
    meanFieldDirectControlDrift κ x_d x = κ⁻¹ * (x_d - x) := by rfl
@[simp, grind =] theorem meanFieldDirectControlDrift_apply (κ x_d x : ℝ) :
    meanFieldDirectControlDrift κ x_d x = κ⁻¹ * (x_d - x) := by rfl
theorem meanFieldDirectControlDrift_eq_zero_iff {κ : ℝ} (hκ : κ ≠ 0) (x_d x : ℝ) :
    meanFieldDirectControlDrift κ x_d x = 0 ↔ x = x_d := by
  rw [meanFieldDirectControlDrift_apply, mul_eq_zero, inv_eq_zero, or_iff_right hκ,
    sub_eq_zero, eq_comm]

/-- Mean-field optimal control cost functional $\tilde{\mathcal{J}}(\mu, f)$. -/
noncomputable def meanFieldControlCost (x_d ν T : ℝ) (μ f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ((1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, (x - x_d) ^ 2 * μ x t) +
    (ν / 2) * (∫ x in (-1 : ℝ)..1, (f x t) ^ 2 * μ x t))
theorem meanFieldControlCost_def (x_d ν T : ℝ) (μ f : ℝ → ℝ → ℝ) :
    meanFieldControlCost x_d ν T μ f = ∫ t in (0 : ℝ)..T, ((1 / 2 : ℝ) *
      (∫ x in (-1 : ℝ)..1, (x - x_d) ^ 2 * μ x t) +
      (ν / 2) * (∫ x in (-1 : ℝ)..1, (f x t) ^ 2 * μ x t)) := by rfl
@[simp, grind =] theorem meanFieldControlCost_apply (x_d ν T : ℝ) (μ f : ℝ → ℝ → ℝ) :
    meanFieldControlCost x_d ν T μ f = ∫ t in (0 : ℝ)..T, ((1 / 2 : ℝ) *
      (∫ x in (-1 : ℝ)..1, (x - x_d) ^ 2 * μ x t) +
      (ν / 2) * (∫ x in (-1 : ℝ)..1, (f x t) ^ 2 * μ x t)) := by rfl

/-- Nonnegativity of `meanFieldControlCost` for nonnegative `μ`, `0 ≤ ν`, `0 ≤ T`. -/
theorem meanFieldControlCost_nonneg {x_d ν T : ℝ} {μ f : ℝ → ℝ → ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T)
    (hμ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ μ x t) :
    0 ≤ meanFieldControlCost x_d ν T μ f :=
  intervalIntegral.integral_nonneg hT fun t ht ↦ add_nonneg
    (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦
      mul_nonneg (sq_nonneg _) (hμ t ht x hx)))
    (mul_nonneg (by linarith) (intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦
      mul_nonneg (sq_nonneg _) (hμ t ht x hx)))

/-- Weak formulation on `(-1, 1)` of the controlled Fokker--Planck PDE tested against $C^2$
functions compactly supported in `(-1, 1)`. -/
def IsWeakDirectControlFokkerPlanckSol (φ : ℝ → ℝ) (κ x_d sigmaSq : ℝ) (D : ℝ → ℝ)
    (μ : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ μ x t) ∧ (∫ x in (-1 : ℝ)..1, μ x t) = 1) ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo (-1 : ℝ) 1 →
      ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, ψ x * μ x s)
        ((∫ x in (-1 : ℝ)..1, deriv ψ x *
            (meanFieldInteractionDrift φ μ t x + meanFieldDirectControlDrift κ x_d x) * μ x t) +
          (sigmaSq / 2) * ∫ x in (-1 : ℝ)..1, deriv (deriv ψ) x * (D x) ^ 2 * μ x t) (Set.Ici 0) t
theorem isWeakDirectControlFokkerPlanckSol_def (φ : ℝ → ℝ) (κ x_d sigmaSq : ℝ) (D : ℝ → ℝ)
    (μ : ℝ → ℝ → ℝ) : IsWeakDirectControlFokkerPlanckSol φ κ x_d sigmaSq D μ =
      ((∀ t ≥ 0, (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ μ x t) ∧ (∫ x in (-1 : ℝ)..1, μ x t) = 1) ∧
        ∀ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo (-1 : ℝ) 1 →
          ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, ψ x * μ x s)
            ((∫ x in (-1 : ℝ)..1, deriv ψ x *
                (meanFieldInteractionDrift φ μ t x + meanFieldDirectControlDrift κ x_d x) *
                μ x t) +
              (sigmaSq / 2) * ∫ x in (-1 : ℝ)..1, deriv (deriv ψ) x * (D x) ^ 2 * μ x t)
            (Set.Ici 0) t) := by rfl
@[grind =] theorem isWeakDirectControlFokkerPlanckSol_iff {φ : ℝ → ℝ} {κ x_d sigmaSq : ℝ}
    {D : ℝ → ℝ} {μ : ℝ → ℝ → ℝ} : IsWeakDirectControlFokkerPlanckSol φ κ x_d sigmaSq D μ ↔
      (∀ t ≥ 0, (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ μ x t) ∧ (∫ x in (-1 : ℝ)..1, μ x t) = 1) ∧
        ∀ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo (-1 : ℝ) 1 →
          ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, ψ x * μ x s)
            ((∫ x in (-1 : ℝ)..1, deriv ψ x *
                (meanFieldInteractionDrift φ μ t x + meanFieldDirectControlDrift κ x_d x) *
                μ x t) +
              (sigmaSq / 2) * ∫ x in (-1 : ℝ)..1, deriv (deriv ψ) x * (D x) ^ 2 * μ x t)
            (Set.Ici 0) t := Iff.rfl
end DirectControlModel

/-! ## Section 3: Proposition 1 — Global Direct Controllability via Cauchy--Peano and Dini -/
section DirectControllability

private lemma feedback_bound_closedBall_two {N : ℕ} [NeZero N] {φExt : ℝ → ℝ}
    (hφ : ∀ r, φExt r ∈ Set.Icc (0 : ℝ) 1) {x_d : ℝ} (hx_d : x_d ∈ Set.Icc (-1 : ℝ) 1)
    {z : Fin N → ℝ} (hz : z ∈ Metric.closedBall (0 : Fin N → ℝ) 2) :
    ‖fun i ↦ hkDrift N φExt z i + (x_d - z i)‖ ≤ 7 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro i; rw [Real.norm_eq_abs]
  have hz_le : ∀ k : Fin N, |z k| ≤ 2 := fun k ↦ by
    have hk := norm_le_pi_norm z k; rw [Real.norm_eq_abs] at hk
    exact hk.trans (mem_closedBall_zero_iff.mp hz)
  have hdrift_bound : |hkDrift N φExt z i| ≤ 4 := by
    rw [hkDrift_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    have hsum : |∑ j : Fin N, φExt (z j - z i) * (z j - z i)| ≤ N * 4 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin N, |φExt (z j - z i) * (z j - z i)|
        _ ≤ ∑ _j : Fin N, (4 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (hφ _).1]
            have hsub : |z j - z i| ≤ 4 :=
              (abs_sub (z j) (z i)).trans (by linarith [hz_le j, hz_le i])
            exact (mul_le_mul (hφ _).2 hsub (abs_nonneg _) zero_le_one).trans_eq (one_mul 4)
        _ = N * 4 := by simp
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    calc (N : ℝ)⁻¹ * |∑ j : Fin N, φExt (z j - z i) * (z j - z i)|
      _ ≤ (N : ℝ)⁻¹ * (N * 4) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = 4 := by rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
  have hctrl : |x_d - z i| ≤ 3 :=
    (abs_sub x_d (z i)).trans (by linarith [abs_le.mpr hx_d, hz_le i])
  exact (abs_add_le _ _).trans (by linarith)

private lemma excess_max_le_one_on_Icc {N : ℕ} [NeZero N] {t₀ δ : ℝ} (hδ : 0 ≤ δ)
    {f : ℝ → Fin N → ℝ} {f' : ℝ → Fin N → ℝ} (hf_cont : Continuous f)
    (hf_deriv : ∀ t ∈ Set.Ico t₀ (t₀ + δ), ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ f s i) (f' t i) (Set.Ici t) t)
    (hf_init : ∀ i : Fin N, f t₀ i ≤ 1)
    (hf_act : ∀ t ∈ Set.Ico t₀ (t₀ + δ), ∀ i : Fin N,
      f t i = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f t j) →
      1 < f t i → f' t i ≤ 1 - f t i) :
    ∀ t ∈ Set.Icc t₀ (t₀ + δ), ∀ i : Fin N, f t i ≤ 1 := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  let M : ℝ → ℝ := fun t ↦ Finset.univ.sup' hne (fun i ↦ f t i)
  let V : ℝ → ℝ := fun t ↦ max (M t - 1) 0
  have hM_cont : Continuous M :=
    Continuous.finset_sup'_apply hne fun i _ ↦ (continuous_apply i).comp hf_cont
  have hM_dini : ∀ t ∈ Set.Ico t₀ (t₀ + δ), 0 < V t →
      Real.upperRightDini V t < 0 := fun t ht hVt ↦ by
    have h1lt : 1 < M t := by
      dsimp only [V] at hVt; rcases le_or_gt (M t - 1) 0 with hle | hgt
      · rw [max_eq_right hle] at hVt; exact absurd hVt (lt_irrefl 0)
      · linarith
    have hev : V =ᶠ[𝓝[>] t] fun s ↦ M s - 1 := by
      filter_upwards [nhdsWithin_le_nhds (hM_cont.continuousAt.eventually (lt_mem_nhds h1lt))]
        with s hs
      dsimp only [V]; exact max_eq_left (by linarith)
    rw [Real.upperRightDini_congr hev (by dsimp only [V]; exact max_eq_left (by linarith)),
      show Real.upperRightDini (fun s ↦ M s - 1) t = Real.upperRightDini M t by
        simpa [sub_eq_add_neg] using Real.upperRightDini_add_linear M 0 (-1) t]
    have hM_dini : Real.upperRightDini M t ≤ ((1 - M t : ℝ) : EReal) := by
      refine Real.upperRightDini_finset_sup'_le hne
        (fun i _ ↦ (hf_deriv t ht i).continuousWithinAt) fun i _ hi ↦ ?_
      rw [Real.upperRightDini_eq_of_hasDerivWithinAt (hf_deriv t ht i), EReal.coe_le_coe_iff]
      simpa [hi] using hf_act t ht i hi (by linarith)
    exact hM_dini.trans_lt (EReal.coe_neg'.mpr (by linarith))
  have hV_anti := Real.antitoneOn_of_pos_of_upperRightDini_neg_Icc
    ((hM_cont.sub continuous_const).max continuous_const).continuousOn
    (fun _ _ ↦ le_max_right _ _) hM_dini
  have hV0 : V t₀ = 0 := by
    dsimp only [V, M]; rw [max_eq_right]; linarith [Finset.sup'_le hne _ fun j _ ↦ hf_init j]
  intro t ht i
  have hVt : V t ≤ 0 := hV0 ▸ hV_anti ⟨le_rfl, by linarith⟩ ht ht.1
  exact (Finset.le_sup' (fun k ↦ f t k) (Finset.mem_univ i)).trans
    (by linarith [le_max_left (M t - 1) 0 |>.trans hVt])

private lemma exists_local_feedback_step {N : ℕ} [NeZero N] {φExt : ℝ → ℝ}
    (hφ_cont : Continuous φExt) (hφ_mem : ∀ r, φExt r ∈ Set.Icc (0 : ℝ) 1)
    {x_d : ℝ} (hx_d : x_d ∈ Set.Icc (-1 : ℝ) 1) (t₀ : ℝ) {y₀ : Fin N → ℝ}
    (hy₀ : ∀ i : Fin N, y₀ i ∈ Set.Icc (-1 : ℝ) 1) :
    let v : (Fin N → ℝ) → (Fin N → ℝ) := fun z i ↦ hkDrift N φExt z i + (x_d - z i)
    ∃ α : ℝ → Fin N → ℝ, Continuous α ∧ α t₀ = y₀ ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + (1 / 8 : ℝ)), ∀ i : Fin N, α t i ∈ Set.Icc (-1 : ℝ) 1) ∧
      IsIntegralCurveOn α (fun _ ↦ v) (Set.Icc t₀ (t₀ + (1 / 8 : ℝ))) := by
  intro v
  have hv_cont : Continuous v := by
    rw [continuous_pi_iff]; intro i
    exact ((continuous_pi_iff.1 (continuous_hkDrift N hφ_cont)) i).add
      (continuous_const.sub (continuous_apply i))
  have hy₀_norm : ‖y₀‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; rw [Real.norm_eq_abs, abs_le]; exact hy₀ i
  have hball_sub : Metric.closedBall y₀ 1 ⊆ Metric.closedBall (0 : Fin N → ℝ) 2 := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    calc ‖z‖ = ‖(z - y₀) + y₀‖ := by simp
      _ ≤ ‖z - y₀‖ + ‖y₀‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (mem_closedBall.mp hz) hy₀_norm
      _ = 2 := by norm_num
  have hmul : (7 : ℝ) * max ((t₀ + (1 / 8 : ℝ)) - t₀) (t₀ - t₀) ≤ 1 := by
    rw [show max ((t₀ + (1 / 8 : ℝ)) - t₀) (t₀ - t₀) = (1 / 8 : ℝ) by norm_num]; norm_num
  obtain ⟨α, hα_cont, hα_t₀, -, hα_ic⟩ := ODE.exists_isIntegralCurveOn_Icc_of_continuousOn
    (f := fun _ : ℝ ↦ v) (tmin := t₀) (tmax := t₀ + (1 / 8 : ℝ)) (t₀ := t₀) (a := 1) (L := 7)
    (x₀ := y₀) ⟨le_rfl, by norm_num⟩ zero_le_one (by norm_num) hmul
    (hv_cont.comp continuous_snd).continuousOn
    fun _ _ z hz ↦ feedback_bound_closedBall_two hφ_mem hx_d (hball_sub hz)
  have hα_deriv_Ici : ∀ t ∈ Set.Ico t₀ (t₀ + (1 / 8 : ℝ)), ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ α s i) (v (α t) i) (Set.Ici t) t := fun t ht i ↦ by
    have hmem : Set.Icc t₀ (t₀ + (1 / 8 : ℝ)) ∈ 𝓝[Set.Ici t] t :=
      mem_of_superset (inter_mem_nhdsWithin (Set.Ici t) (Iio_mem_nhds ht.2))
        fun s hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩
    exact (hasDerivWithinAt_pi.1 ((hα_ic t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hmem)) i
  have hM_le_one := excess_max_le_one_on_Icc (by norm_num) hα_cont hα_deriv_Ici
    (fun i ↦ by rw [hα_t₀]; exact (hy₀ i).2) fun t ht i hi _ ↦ by
      have hdrift := hkDrift_le_zero_of_isMax (x := α t) (i := i) (fun r ↦ (hφ_mem r).1)
        fun j ↦ by rw [hi]; exact Finset.le_sup' (fun k ↦ α t k) (Finset.mem_univ j)
      dsimp only [v]; linarith [hx_d.2]
  have hm_ge_neg_one := excess_max_le_one_on_Icc (f := fun t i ↦ -α t i)
    (f' := fun t i ↦ -v (α t) i) (by norm_num) hα_cont.neg (fun t ht i ↦ (hα_deriv_Ici t ht i).neg)
    (fun i ↦ by rw [hα_t₀]; exact neg_le.mp (hy₀ i).1) fun t ht i hi _ ↦ by
      have hdrift := zero_le_hkDrift_of_isMin (x := α t) (i := i) (fun r ↦ (hφ_mem r).1)
        fun j ↦ by linarith [hi ▸ Finset.le_sup' (fun k ↦ -α t k) (Finset.mem_univ j)]
      dsimp only [v]; linarith [hx_d.1]
  exact ⟨α, hα_cont, hα_t₀, fun t ht i ↦ ⟨by linarith [hm_ge_neg_one t ht i], hM_le_one t ht i⟩,
    hα_ic⟩

private noncomputable def buildFeedbackSeg {N : ℕ} [NeZero N] {φExt : ℝ → ℝ}
    (hφ_cont : Continuous φExt) (hφ_mem : ∀ r, φExt r ∈ Set.Icc (0 : ℝ) 1)
    {x_d : ℝ} (hx_d : x_d ∈ Set.Icc (-1 : ℝ) 1) {x₀ : Fin N → ℝ}
    (hx₀ : ∀ i : Fin N, x₀ i ∈ Set.Icc (-1 : ℝ) 1) : (k : ℕ) →
      { α : ℝ → Fin N → ℝ // Continuous α ∧
        (∀ t ∈ Set.Icc ((k : ℝ) * (1 / 8 : ℝ)) (((k + 1 : ℕ) : ℝ) * (1 / 8 : ℝ)),
          ∀ i : Fin N, α t i ∈ Set.Icc (-1 : ℝ) 1) ∧
        IsIntegralCurveOn α (fun _ z i ↦ hkDrift N φExt z i + (x_d - z i))
          (Set.Icc ((k : ℝ) * (1 / 8 : ℝ)) (((k + 1 : ℕ) : ℝ) * (1 / 8 : ℝ))) }
  | 0 => let hex := exists_local_feedback_step hφ_cont hφ_mem hx_d 0 hx₀
    ⟨Classical.choose hex, by have h := Classical.choose_spec hex; simpa using And.intro h.1 h.2.2⟩
  | k + 1 =>
    let prev := buildFeedbackSeg hφ_cont hφ_mem hx_d hx₀ k
    let tMid : ℝ := ((k + 1 : ℕ) : ℝ) * (1 / 8 : ℝ)
    let hex := exists_local_feedback_step hφ_cont hφ_mem hx_d tMid
      (prev.2.2.1 tMid ⟨by dsimp only [tMid]; push_cast; linarith, le_rfl⟩)
    ⟨Classical.choose hex, by
      have hspec := Classical.choose_spec hex
      have hadd : tMid + (1 / 8 : ℝ) = (((k + 1 + 1 : ℕ) : ℝ) * (1 / 8 : ℝ)) := by
        dsimp only [tMid]; push_cast; ring
      refine ⟨hspec.1, ?_, ?_⟩
      · simpa only [tMid, hadd] using hspec.2.2.1
      · simpa only [tMid, hadd] using hspec.2.2.2⟩

private lemma buildFeedbackSeg_zero {N : ℕ} [NeZero N] {φExt : ℝ → ℝ}
    (hφ_cont : Continuous φExt) (hφ_mem : ∀ r, φExt r ∈ Set.Icc (0 : ℝ) 1)
    {x_d : ℝ} (hx_d : x_d ∈ Set.Icc (-1 : ℝ) 1) {x₀ : Fin N → ℝ}
    (hx₀ : ∀ i : Fin N, x₀ i ∈ Set.Icc (-1 : ℝ) 1) :
    (buildFeedbackSeg hφ_cont hφ_mem hx_d hx₀ 0).1 0 = x₀ :=
  (Classical.choose_spec (exists_local_feedback_step hφ_cont hφ_mem hx_d 0 hx₀)).2.1

private lemma buildFeedbackSeg_seam {N : ℕ} [NeZero N] {φExt : ℝ → ℝ}
    (hφ_cont : Continuous φExt) (hφ_mem : ∀ r, φExt r ∈ Set.Icc (0 : ℝ) 1)
    {x_d : ℝ} (hx_d : x_d ∈ Set.Icc (-1 : ℝ) 1) {x₀ : Fin N → ℝ}
    (hx₀ : ∀ i : Fin N, x₀ i ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    (buildFeedbackSeg hφ_cont hφ_mem hx_d hx₀ (k + 1)).1 (((k + 1 : ℕ) : ℝ) * (1 / 8 : ℝ)) =
      (buildFeedbackSeg hφ_cont hφ_mem hx_d hx₀ k).1 (((k + 1 : ℕ) : ℝ) * (1 / 8 : ℝ)) := by
  let prev := buildFeedbackSeg hφ_cont hφ_mem hx_d hx₀ k
  let tMid : ℝ := ((k + 1 : ℕ) : ℝ) * (1 / 8 : ℝ)
  exact (Classical.choose_spec (exists_local_feedback_step hφ_cont hφ_mem hx_d tMid
    (prev.2.2.1 tMid ⟨by dsimp only [tMid]; push_cast; linarith, le_rfl⟩))).2.1

private lemma exists_global_feedback_sol {N : ℕ} [NeZero N] {φExt : ℝ → ℝ}
    (hφ_cont : Continuous φExt) (hφ_mem : ∀ r, φExt r ∈ Set.Icc (0 : ℝ) 1)
    {x_d : ℝ} (hx_d : x_d ∈ Set.Icc (-1 : ℝ) 1) {x₀ : Fin N → ℝ}
    (hx₀ : ∀ i : Fin N, x₀ i ∈ Set.Icc (-1 : ℝ) 1) :
    let v : (Fin N → ℝ) → (Fin N → ℝ) := fun z i ↦ hkDrift N φExt z i + (x_d - z i)
    ∃ x : ℝ → Fin N → ℝ, Continuous x ∧ x 0 = x₀ ∧
      (∀ t : ℝ, ∀ i : Fin N, x t i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ t ≥ 0, HasDerivWithinAt x (v (x t)) (Set.Ici 0) t) := by
  intro v
  let seg := buildFeedbackSeg hφ_cont hφ_mem hx_d hx₀
  let x : ℝ → Fin N → ℝ := fun t ↦ if t ≤ 0 then x₀ else (seg (Nat.floor (t / (1 / 8 : ℝ)))).1 t
  have hx_zero : x 0 = x₀ := by dsimp only [x]; rw [ite_eq_left_iff]; exact fun h ↦ (h le_rfl).elim
  have hδ : (0 : ℝ) < 1 / 8 := by norm_num
  have hx_eq_seg : ∀ (k : ℕ) {s : ℝ},
      s ∈ Set.Ico ((k : ℝ) * (1 / 8 : ℝ)) (((k + 1 : ℕ) : ℝ) * (1 / 8 : ℝ)) →
      x s = (seg k).1 s := fun k s hs ↦ by
    by_cases hs0 : s ≤ 0
    · have hk0 : k = 0 := by
        by_contra hkne
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hkne
        linarith [hs.1, mul_le_mul_of_nonneg_right hk1 hδ.le]
      subst hk0
      rw [show s = 0 from le_antisymm hs0 (by simpa using hs.1), hx_zero, buildFeedbackSeg_zero]
    · have hk_floor : Nat.floor (s / (1 / 8 : ℝ)) = k := by
        rw [Nat.floor_eq_iff (div_nonneg (not_le.mp hs0).le hδ.le)]
        refine ⟨(le_div_iff₀ hδ).mpr hs.1, (div_lt_iff₀ hδ).mpr ?_⟩
        simpa [Nat.cast_add, Nat.cast_one] using hs.2
      dsimp only [x]; rw [ite_eq_right_iff.mpr fun h ↦ (hs0 h).elim, hk_floor]
  have hx_eq_seg_right : ∀ (k : ℕ) {s : ℝ},
      s ∈ Set.Icc ((k : ℝ) * (1 / 8 : ℝ)) (((k + 1 : ℕ) : ℝ) * (1 / 8 : ℝ)) →
      x s = (seg k).1 s := fun k s hs ↦ by
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact hx_eq_seg k ⟨hs.1, hlt⟩
    · rw [heq, hx_eq_seg (k + 1) ⟨le_rfl, by push_cast; linarith⟩, buildFeedbackSeg_seam]
  have floor_ico : ∀ {t : ℝ}, 0 ≤ t →
      t ∈ Set.Ico ((Nat.floor (t / (1 / 8 : ℝ)) : ℝ) * (1 / 8 : ℝ))
        (((Nat.floor (t / (1 / 8 : ℝ)) + 1 : ℕ) : ℝ) * (1 / 8 : ℝ)) := fun {t} ht ↦ by
    refine ⟨(le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg ht hδ.le)), (div_lt_iff₀ hδ).mp ?_⟩
    push_cast; exact Nat.lt_floor_add_one (t / (1 / 8 : ℝ))
  have hx_mem : ∀ t : ℝ, ∀ i : Fin N, x t i ∈ Set.Icc (-1 : ℝ) 1 := fun t i ↦ by
    by_cases ht0 : t ≤ 0
    · dsimp only [x]; rw [ite_eq_left_iff.mpr fun h ↦ (h ht0).elim]; exact hx₀ i
    · have ht_ico := floor_ico (not_le.mp ht0).le
      rw [hx_eq_seg _ ht_ico]; exact (seg _).2.2.1 t (Ico_subset_Icc_self ht_ico) i
  have hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (v (x t)) (Set.Ici 0) t := fun t ht ↦ by
    let k : ℕ := Nat.floor (t / (1 / 8 : ℝ))
    have ht_ico := floor_ico ht
    rcases eq_or_lt_of_le ht_ico.1 with heq | hstrict
    · by_cases hk0 : k = 0
      · have ht0 : t = 0 := by rw [← heq]; dsimp only [k] at hk0; rw [hk0]; simp
        subst ht0
        have hcongr : HasDerivWithinAt x (v (x 0)) (Set.Ico 0 (1 / 8 : ℝ)) 0 := by
          refine ((((seg 0).2.2.2 0 ⟨by norm_num, by norm_num⟩).mono
            (fun (_ : ℝ) (hs : _ ∈ Set.Ico (0 : ℝ) (1 / 8 : ℝ)) ↦
              ⟨by linarith [hs.1], by linarith [hs.2]⟩)).congr
            (fun s hs ↦ hx_eq_seg 0 (s := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
            (by rw [hx_zero, buildFeedbackSeg_zero])).congr_deriv ?_
          rw [hx_zero, buildFeedbackSeg_zero]
        exact hcongr.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds hδ))
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hk0
        have heq_m : ((m + 1 : ℕ) : ℝ) * (1 / 8 : ℝ) = t := by rw [← hm]; exact heq
        have hm_le : (m : ℝ) * (1 / 8 : ℝ) ≤ t := by rw [← heq_m]; push_cast; linarith
        have hm2_ge : t ≤ (((m + 1 + 1 : ℕ) : ℝ) * (1 / 8 : ℝ)) := by
          rw [← heq_m]; push_cast; linarith
        have hleft : HasDerivWithinAt x (v (x t))
            (Set.Icc ((m : ℝ) * (1 / 8 : ℝ)) (((m + 1 : ℕ) : ℝ) * (1 / 8 : ℝ))) t := by
          refine (((seg m).2.2.2 t ⟨hm_le, heq_m.symm.le⟩).congr (fun s hs ↦ hx_eq_seg_right m hs)
            (hx_eq_seg_right m ⟨hm_le, heq_m.symm.le⟩)).congr_deriv ?_
          rw [hx_eq_seg_right m ⟨hm_le, heq_m.symm.le⟩]
        have hright : HasDerivWithinAt x (v (x t)) (Set.Icc (((m + 1 : ℕ) : ℝ) * (1 / 8 : ℝ))
            (((m + 1 + 1 : ℕ) : ℝ) * (1 / 8 : ℝ))) t := by
          refine (((seg (m + 1)).2.2.2 t ⟨heq_m.le, hm2_ge⟩).congr
            (fun s hs ↦ hx_eq_seg_right (m + 1) hs)
            (hx_eq_seg_right (m + 1) ⟨heq_m.le, hm2_ge⟩)).congr_deriv ?_
          rw [hx_eq_seg_right (m + 1) ⟨heq_m.le, hm2_ge⟩]
        have hIcc_eq : Set.Icc ((m : ℝ) * (1 / 8 : ℝ)) (((m + 1 : ℕ) : ℝ) * (1 / 8 : ℝ)) ∪
            Set.Icc (((m + 1 : ℕ) : ℝ) * (1 / 8 : ℝ)) (((m + 1 + 1 : ℕ) : ℝ) * (1 / 8 : ℝ)) =
            Set.Icc ((m : ℝ) * (1 / 8 : ℝ)) (((m + 1 + 1 : ℕ) : ℝ) * (1 / 8 : ℝ)) := by
          ext s; constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [exact ⟨h1, h2.trans (by push_cast; linarith)⟩;
              exact ⟨(by push_cast; linarith : (m : ℝ) * (1 / 8 : ℝ) ≤
                ((m + 1 : ℕ) : ℝ) * (1 / 8 : ℝ)).trans h1, h2⟩]
          · intro ⟨h1, h2⟩; rcases le_total s (((m + 1 : ℕ) : ℝ) * (1 / 8 : ℝ)) with hle | hge
            · exact Or.inl ⟨h1, hle⟩
            · exact Or.inr ⟨hge, h2⟩
        have hunion := hleft.union hright; rw [hIcc_eq] at hunion
        exact (hunion.hasDerivAt (Icc_mem_nhds (by rw [← heq_m]; push_cast; linarith)
          (by rw [← heq_m]; push_cast; linarith))).hasDerivWithinAt
    · have hcongr : HasDerivWithinAt x (v (x t))
          (Set.Ioo ((k : ℝ) * (1 / 8 : ℝ)) (((k + 1 : ℕ) : ℝ) * (1 / 8 : ℝ))) t := by
        refine ((((seg k).2.2.2 t (Ico_subset_Icc_self ht_ico)).mono Ioo_subset_Icc_self).congr
          (fun s hs ↦ hx_eq_seg k ⟨hs.1.le, hs.2⟩) (hx_eq_seg k ht_ico)).congr_deriv ?_
        rw [hx_eq_seg k ht_ico]
      exact (hcongr.hasDerivAt (Ioo_mem_nhds hstrict ht_ico.2)).hasDerivWithinAt
  have hx_cont : Continuous x := by
    have hleft : ContinuousOn x (Set.Iic 0) := continuousOn_const.congr fun s hs ↦ by
      dsimp only [x]; rw [ite_eq_left_iff]; exact fun h ↦ (h hs).elim
    simpa [Set.Iic_union_Ici] using hleft.union_of_isClosed
      (fun t ht ↦ (hx_deriv t ht).continuousWithinAt) isClosed_Iic isClosed_Ici
  exact ⟨x, hx_cont, hx_zero, hx_mem, hx_deriv⟩

private theorem feedback_exp_decay {N : ℕ} [NeZero N] {φExt : ℝ → ℝ}
    (hφ_mem : ∀ r, φExt r ∈ Set.Icc (0 : ℝ) 1) {x_d : ℝ} {x : ℝ → Fin N → ℝ}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x
      (fun i ↦ hkDrift N φExt (x t) i + (x_d - x t i)) (Set.Ici 0) t) :
    ∀ t ≥ 0, ‖fun i ↦ x t i - x_d‖ ≤ ‖fun i ↦ x 0 i - x_d‖ * Real.exp (-t) := by
  let w : ℝ → Fin N → ℝ := fun t i ↦ x t i - x_d
  have hw_deriv : ∀ t ≥ 0, ∀ i : Fin N, HasDerivWithinAt (fun s ↦ w s i)
      (hkDrift N φExt (x t) i + (x_d - x t i)) (Set.Ici t) t := fun t ht i ↦
    ((hasDerivWithinAt_pi.1 ((hx_deriv t ht).mono (Ici_subset_Ici.mpr ht))) i).sub_const x_d
  have hw_dini : ∀ t ∈ Set.Ici (0 : ℝ),
      Real.upperRightDini (fun s ↦ ‖w s‖) t ≤ ((-1 * ‖w t‖ : ℝ) : EReal) := fun t ht ↦ by
    refine Real.upperRightDini_pi_norm_le_of_hasDerivWithinAt (hw_deriv t ht) fun i hi ↦ ?_
    rw [EReal.coe_le_coe_iff]; split_ifs with hpos hneg
    · have hw_abs : x t i - x_d = ‖w t‖ := by rw [← hi, abs_of_pos hpos]
      have hdrift := hkDrift_le_zero_of_isMax (x := x t) (i := i) (fun r ↦ (hφ_mem r).1) fun j ↦ by
        linarith [(abs_le.mp (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (w t) j)).2, hw_abs]
      linarith [hw_abs]
    · have hw_abs : x_d - x t i = ‖w t‖ := by rw [← hi, abs_of_neg hneg]; ring
      have hdrift := zero_le_hkDrift_of_isMin (x := x t) (i := i) (fun r ↦ (hφ_mem r).1) fun j ↦ by
        linarith [(abs_le.mp (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (w t) j)).1, hw_abs]
      linarith [hw_abs]
    · have hnorm0 : ‖w t‖ = 0 := by
        rw [← hi, le_antisymm (not_lt.mp hpos) (not_lt.mp hneg), abs_zero]
      have hall0 : ∀ j : Fin N, x t j = x_d := fun j ↦ by
        have hj : |w t j| ≤ ‖w t‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (w t) j
        rw [hnorm0, abs_nonpos_iff] at hj; exact sub_eq_zero.mp hj
      simp [hkDrift_apply, hall0, hnorm0]
  have hw_cont : ContinuousOn (fun t ↦ ‖w t‖) (Set.Ici 0) := (hx_cont.sub continuousOn_const).norm
  intro t ht; simpa using Real.le_mul_exp_of_upperRightDini_le_neg_mul hw_cont hw_dini t ht

/-- **Quantitative direct controllability with exponential rate**: for `[NeZero N]`,
any `x₀ : Fin N → ℝ` in `[-1, 1]`, any continuous `φ : [-2, 2] → [0, 1]`, and any
`x_d ∈ [-1, 1]`, there exists a continuous control `u : ℝ → Fin N → ℝ` valued in `[-2, 2]` and a
global solution `x` to the directly controlled HK ODE staying in `[-1, 1]^N` such that
`|x t i - x_d| ≤ ‖x₀ - const x_d‖ * exp (-t)` and `x t i → x_d` as `t → +∞` for every `i`. -/
theorem prop_direct_controllability_exp_rate {N : ℕ} [NeZero N] {x₀ : Fin N → ℝ}
    (hx₀ : ∀ i : Fin N, x₀ i ∈ Set.Icc (-1 : ℝ) 1)
    {φ : Set.Icc (-2 : ℝ) 2 → Set.Icc (0 : ℝ) 1} (hφ : Continuous φ)
    {x_d : ℝ} (hx_d : x_d ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ u : ℝ → Fin N → ℝ, ∃ x : ℝ → Fin N → ℝ,
      Continuous u ∧ (∀ t ≥ 0, ∀ i : Fin N, u t i ∈ Set.Icc (-2 : ℝ) 2) ∧
      IsDirectControlSol N (clampKernel φ) u x₀ x ∧
      (∀ t ≥ 0, ∀ i : Fin N, x t i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ t ≥ 0, ∀ i : Fin N, |x t i - x_d| ≤ ‖fun j ↦ x₀ j - x_d‖ * Real.exp (-t)) ∧
      (∀ i : Fin N, Filter.Tendsto (fun t ↦ x t i) Filter.atTop (nhds x_d)) := by
  obtain ⟨x, hx_cont, hx_zero, hx_mem, hx_deriv⟩ :=
    exists_global_feedback_sol (continuous_clampKernel hφ) (clampKernel_mem_Icc φ) hx_d hx₀
  let u : ℝ → Fin N → ℝ := fun t i ↦ x_d - x t i
  have hu_cont : Continuous u := by
    rw [continuous_pi_iff]; intro i; exact continuous_const.sub ((continuous_apply i).comp hx_cont)
  have hexp_bound := feedback_exp_decay (clampKernel_mem_Icc φ) hx_cont.continuousOn hx_deriv
  have hrate : ∀ t ≥ 0, ∀ i : Fin N,
      |x t i - x_d| ≤ ‖fun j ↦ x₀ j - x_d‖ * Real.exp (-t) := fun t ht i ↦ by
    have h1 : |x t i - x_d| ≤ ‖fun j ↦ x t j - x_d‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun j ↦ x t j - x_d) i
    have h2 := hexp_bound t ht; rw [hx_zero] at h2; exact h1.trans h2
  refine ⟨u, x, hu_cont, fun t _ i ↦ ⟨by linarith [hx_d.1, (hx_mem t i).2],
      by linarith [hx_d.2, (hx_mem t i).1]⟩, ⟨hx_cont.continuousOn, hx_zero, hx_deriv⟩,
    fun t _ i ↦ hx_mem t i, hrate, fun i ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hexp_zero : Filter.Tendsto
      (fun t : ℝ ↦ ‖fun j ↦ x₀ j - x_d‖ * Real.exp (-t)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp
      Filter.tendsto_neg_atTop_atBot).const_mul ‖fun j ↦ x₀ j - x_d‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [Real.norm_eq_abs] using hrate t ht i

/-- **Global direct controllability**: for `[NeZero N]`, any `x₀ : Fin N → ℝ` in
`[-1, 1]`, any continuous `φ : [-2, 2] → [0, 1]`, and any `x_d ∈ [-1, 1]`, there exists a
continuous control `u : ℝ → Fin N → ℝ` valued in `[-2, 2]` and a global solution `x` to the
directly controlled HK ODE staying in `[-1, 1]^N` such that `x t i → x_d` as `t → +∞` for all
`i`. -/
theorem prop_direct_controllability {N : ℕ} [NeZero N] {x₀ : Fin N → ℝ}
    (hx₀ : ∀ i : Fin N, x₀ i ∈ Set.Icc (-1 : ℝ) 1)
    {φ : Set.Icc (-2 : ℝ) 2 → Set.Icc (0 : ℝ) 1} (hφ : Continuous φ)
    {x_d : ℝ} (hx_d : x_d ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ u : ℝ → Fin N → ℝ, ∃ x : ℝ → Fin N → ℝ,
      Continuous u ∧ (∀ t ≥ 0, ∀ i : Fin N, u t i ∈ Set.Icc (-2 : ℝ) 2) ∧
      IsDirectControlSol N (clampKernel φ) u x₀ x ∧
      (∀ t ≥ 0, ∀ i : Fin N, x t i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ i : Fin N, Filter.Tendsto (fun t ↦ x t i) Filter.atTop (nhds x_d)) := by
  obtain ⟨u, x, hu_cont, hu_mem, hx_sol, hx_mem, -, htend⟩ :=
    prop_direct_controllability_exp_rate hx₀ hφ hx_d
  exact ⟨u, x, hu_cont, hu_mem, hx_sol, hx_mem, htend⟩

end DirectControllability

/-! ## Section 4: Gradient-Flow Lyapunov Function, Critical Points, and Errata Disproofs -/
section LyapunovGradient

/-- Interaction potential antiderivative $\Phi(r) = \int_0^r \phi(s) s\, ds$. -/
noncomputable def appPhi (φ : ℝ → ℝ) (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, φ s * s
theorem appPhi_def (φ : ℝ → ℝ) (r : ℝ) : appPhi φ r = ∫ s in (0 : ℝ)..r, φ s * s := by rfl
@[simp, grind =] theorem appPhi_apply (φ : ℝ → ℝ) (r : ℝ) :
    appPhi φ r = ∫ s in (0 : ℝ)..r, φ s * s := by rfl
theorem appPhi_zero (φ : ℝ → ℝ) : appPhi φ 0 = 0 := by simp [appPhi_apply]
/-- Derivative of `Papers.arxiv_2601_07619.appPhi φ` when `φ` is continuous:
$\Phi'(r) = \phi(r) r$. -/
theorem hasDerivAt_appPhi {φ : ℝ → ℝ} (hφ : Continuous φ) (r : ℝ) :
    HasDerivAt (appPhi φ) (φ r * r) r := by
  have hcont : Continuous (fun s : ℝ ↦ φ s * s) := hφ.mul continuous_id
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 r)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 r)) hcont.continuousAt
/-- Nonnegativity of `Papers.arxiv_2601_07619.appPhi φ r` when `φ ≥ 0`. -/
theorem appPhi_nonneg {φ : ℝ → ℝ} (hφ : ∀ s, 0 ≤ φ s) (r : ℝ) : 0 ≤ appPhi φ r := by
  rw [appPhi_apply]; rcases le_total 0 r with hr | hr
  · exact intervalIntegral.integral_nonneg hr fun s hs ↦ mul_nonneg (hφ s) hs.1
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hr fun s hs ↦ by
      have hle : φ s * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hφ s) hs.2; linarith

/-- Direct-control Lyapunov candidate
$V(x) = \frac{1}{2N} \sum_{i,j=1}^N \Phi(x_j - x_i) + \frac{1}{2} \sum_{i=1}^N (x_d - x_i)^2$. -/
noncomputable def appLyapunov (N : ℕ) (φ : ℝ → ℝ) (x_d : ℝ) (x : Fin N → ℝ) : ℝ :=
  (2 * N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, appPhi φ (x j - x i) +
    (1 / 2 : ℝ) * ∑ i : Fin N, (x_d - x i) ^ 2
theorem appLyapunov_def (N : ℕ) (φ : ℝ → ℝ) (x_d : ℝ) (x : Fin N → ℝ) :
    appLyapunov N φ x_d x = (2 * N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, appPhi φ (x j - x i) +
      (1 / 2 : ℝ) * ∑ i : Fin N, (x_d - x i) ^ 2 := by rfl
@[simp, grind =] theorem appLyapunov_apply (N : ℕ) (φ : ℝ → ℝ) (x_d : ℝ) (x : Fin N → ℝ) :
    appLyapunov N φ x_d x = (2 * N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, appPhi φ (x j - x i) +
      (1 / 2 : ℝ) * ∑ i : Fin N, (x_d - x i) ^ 2 := by rfl
theorem appLyapunov_const_target (N : ℕ) (φ : ℝ → ℝ) (x_d : ℝ) :
    appLyapunov N φ x_d (fun _ ↦ x_d) = 0 := by simp [appLyapunov_apply]
/-- Nonnegativity of `Papers.arxiv_2601_07619.appLyapunov` when `φ ≥ 0`. -/
theorem appLyapunov_nonneg (N : ℕ) {φ : ℝ → ℝ} (hφ : ∀ s, 0 ≤ φ s) (x_d : ℝ) (x : Fin N → ℝ) :
    0 ≤ appLyapunov N φ x_d x := by
  rw [appLyapunov_apply]
  exact add_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ appPhi_nonneg hφ _))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
/-- Consensus `fun _ ↦ x_d` is a global minimizer of `appLyapunov` whenever `φ ≥ 0`. -/
theorem isMinOn_appLyapunov_const_target (N : ℕ) {φ : ℝ → ℝ} (hφ : ∀ s, 0 ≤ φ s) (x_d : ℝ) :
    IsMinOn (appLyapunov N φ x_d) Set.univ (fun _ ↦ x_d) := fun x _ ↦ by
  rw [appLyapunov_const_target]; exact appLyapunov_nonneg N hφ x_d x
/-- Zero characterization of `appLyapunov` when `φ ≥ 0`. -/
theorem appLyapunov_eq_zero_iff (N : ℕ) {φ : ℝ → ℝ} (hφ : ∀ s, 0 ≤ φ s) (x_d : ℝ)
    (x : Fin N → ℝ) : appLyapunov N φ x_d x = 0 ↔ ∀ i : Fin N, x i = x_d := by
  refine ⟨fun h0 ↦ ?_, fun heq ↦ by
    have hfun : x = fun _ ↦ x_d := funext heq; rw [hfun, appLyapunov_const_target]⟩
  have h1 : 0 ≤ (2 * N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, appPhi φ (x j - x i) :=
    mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ appPhi_nonneg hφ _)
  have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin N, (x_d - x i) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [appLyapunov_apply] at h0
  have hq : ∑ i : Fin N, (x_d - x i) ^ 2 = 0 := by linarith
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (x_d - x j)).mp hq i
    (Finset.mem_univ i)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hi)).symm

/-- Exact coordinate partial derivative of `Papers.arxiv_2601_07619.appLyapunov` without
assuming symmetry of `φ`. -/
theorem hasDerivAt_appLyapunov_update {N : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) (x_d : ℝ)
    (x : Fin N → ℝ) (l : Fin N) :
    HasDerivAt (fun t ↦ appLyapunov N φ x_d (Function.update x l t))
      ((2 * N : ℝ)⁻¹ *
          ∑ j : Fin N, (-φ (x j - x l) * (x j - x l) + φ (x l - x j) * (x l - x j)) -
        (x_d - x l)) (x l) := by
  have hpair : ∀ i j : Fin N,
      HasDerivAt (fun t ↦ appPhi φ (Function.update x l t j - Function.update x l t i))
        ((if i = l then -φ (x j - x l) * (x j - x l) else 0) +
          (if j = l then φ (x l - x i) * (x l - x i) else 0)) (x l) := fun i j ↦ by
    by_cases hi : i = l <;> by_cases hj : j = l
    · rw [show (fun t ↦ appPhi φ (Function.update x l t j - Function.update x l t i)) = fun _ ↦ 0
        by ext t; simp [hi, hj], hi, hj]
      simp only [ite_true, sub_self, mul_zero, add_zero]; exact hasDerivAt_const (x l) (0 : ℝ)
    · rw [show (fun t ↦ appPhi φ (Function.update x l t j - Function.update x l t i)) =
        fun t ↦ appPhi φ (x j - t) by ext t; simp [hi, hj], hi]
      simp only [ite_true, hj, ite_false, add_zero]
      exact ((hasDerivAt_appPhi hφ (x j - x l)).comp (x l)
        ((hasDerivAt_id (x l)).const_sub (x j))).congr_deriv (by ring)
    · rw [show (fun t ↦ appPhi φ (Function.update x l t j - Function.update x l t i)) =
        fun t ↦ appPhi φ (t - x i) by ext t; simp [hi, hj], hj]
      simp only [hi, ite_false, ite_true, zero_add]
      refine ((hasDerivAt_appPhi hφ (x l - x i)).comp (x l)
        ((hasDerivAt_id (x l)).sub_const (x i))).congr_deriv ?_; rw [mul_one]
    · rw [show (fun t ↦ appPhi φ (Function.update x l t j - Function.update x l t i)) =
        fun _ ↦ appPhi φ (x j - x i) by ext t; simp [hi, hj]]
      simp only [hi, hj, ite_false, add_zero]; exact hasDerivAt_const (x l) _
  have hsum1 : HasDerivAt (fun t ↦ (2 * N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        appPhi φ (Function.update x l t j - Function.update x l t i))
      ((2 * N : ℝ)⁻¹ * ∑ j : Fin N, (-φ (x j - x l) * (x j - x l) + φ (x l - x j) * (x l - x j)))
      (x l) := by
    refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ HasDerivAt.fun_sum (u := Finset.univ)
      fun j _ ↦ hpair i j).const_mul (2 * N : ℝ)⁻¹).congr_deriv ?_; congr 1
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_add_distrib]
  have hquad_term : ∀ i : Fin N, HasDerivAt (fun t ↦ (x_d - Function.update x l t i) ^ 2)
      (if i = l then -2 * (x_d - x l) else 0) (x l) := fun i ↦ by
    by_cases hi : i = l
    · rw [show (fun t ↦ (x_d - Function.update x l t i) ^ 2) = fun t ↦ (x_d - t) ^ 2 by
        ext t; simp [hi], hi]; simp only [ite_true]
      exact ((hasDerivAt_pow 2 (x_d - x l)).comp (x l)
        ((hasDerivAt_id (x l)).const_sub x_d)).congr_deriv (by norm_num)
    · rw [show (fun t ↦ (x_d - Function.update x l t i) ^ 2) = fun _ ↦ (x_d - x i) ^ 2 by
        ext t; simp [hi]]; simp only [hi, ite_false]; exact hasDerivAt_const (x l) _
  have hsum2 : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ∑ i : Fin N, (x_d - Function.update x l t i) ^ 2)
      (-(x_d - x l)) (x l) := by
    refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hquad_term i).const_mul
      (1 / 2 : ℝ)).congr_deriv ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
  have hadd : HasDerivAt (fun t ↦ (2 * N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          appPhi φ (Function.update x l t j - Function.update x l t i) +
        (1 / 2 : ℝ) * ∑ i : Fin N, (x_d - Function.update x l t i) ^ 2)
      ((2 * N : ℝ)⁻¹ * ∑ j : Fin N, (-φ (x j - x l) * (x j - x l) + φ (x l - x j) * (x l - x j)) -
        (x_d - x l)) (x l) := (hsum1.add hsum2).congr_deriv (by ring)
  simpa only [appLyapunov_apply] using hadd

/-- **Coordinate gradient identity for even interaction kernels**: if `φ` is continuous and even,
the `l`-th partial derivative of `appLyapunov N φ x_d` at `x` equals
`-(hkDrift N φ x l + (x_d - x l))`. -/
theorem hasDerivAt_appLyapunov_update_of_even {N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_even : ∀ r, φ (-r) = φ r) (x_d : ℝ) (x : Fin N → ℝ)
    (l : Fin N) : HasDerivAt (fun t ↦ appLyapunov N φ x_d (Function.update x l t))
      (-(hkDrift N φ x l + (x_d - x l))) (x l) := by
  refine (hasDerivAt_appLyapunov_update hφ_cont x_d x l).congr_deriv ?_
  have hsum_even :
      (∑ j : Fin N, (-φ (x j - x l) * (x j - x l) + φ (x l - x j) * (x l - x j))) =
        -2 * ∑ j : Fin N, φ (x j - x l) * (x j - x l) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show x l - x j = -(x j - x l) by ring, hφ_even]; ring
  rw [hsum_even, hkDrift_apply]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N); field_simp [hNpos.ne']; ring

/-- **Full Fréchet gradient identity** $\dot{x} = -\nabla V(x)$ for even continuous `φ`. -/
theorem hasFDerivAt_appLyapunov_of_even {N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_even : ∀ r, φ (-r) = φ r) (x_d : ℝ) (x : Fin N → ℝ) :
    HasFDerivAt (appLyapunov N φ x_d)
      (∑ l : Fin N, (-(hkDrift N φ x l + (x_d - x l))) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) l)) x := by
  have hpair : ∀ i j : Fin N, HasFDerivAt (fun y : Fin N → ℝ ↦ appPhi φ (y j - y i))
      ((φ (x j - x i) * (x j - x i)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i)) x := fun i j ↦ by
    let Lij : (Fin N → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i
    refine ((hasDerivAt_appPhi hφ_cont (x j - x i)).hasFDerivAt.comp x
      Lij.hasFDerivAt).congr_fderiv ?_; ext h; simp [Lij]; ring
  have hsum1 : HasFDerivAt
      (fun y : Fin N → ℝ ↦ (2 * N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, appPhi φ (y j - y i))
      ((2 * N : ℝ)⁻¹ • ∑ i : Fin N, ∑ j : Fin N, ((φ (x j - x i) * (x j - x i)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i))) x :=
    (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hpair i j).const_smul
      (2 * N : ℝ)⁻¹
  have hquad : ∀ i : Fin N, HasFDerivAt (fun y : Fin N → ℝ ↦ (x_d - y i) ^ 2)
      ((-2 * (x_d - x i)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i)) x := fun i ↦ by
    let Li : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i
    have hd : HasDerivAt (fun r : ℝ ↦ (x_d - r) ^ 2) (-2 * (x_d - x i)) (x i) :=
      ((hasDerivAt_pow 2 (x_d - x i)).comp (x i) ((hasDerivAt_id (x i)).const_sub x_d)).congr_deriv
        (by norm_num)
    refine (hd.hasFDerivAt.comp x Li.hasFDerivAt).congr_fderiv ?_; ext h; simp [Li]; ring
  have hsum2 : HasFDerivAt
      (fun y : Fin N → ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin N, (x_d - y i) ^ 2)
      ((1 / 2 : ℝ) • ∑ i : Fin N, (-2 * (x_d - x i)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i)) x :=
    (HasFDerivAt.fun_sum fun i _ ↦ hquad i).const_smul (1 / 2 : ℝ)
  refine (hsum1.add hsum2).congr_fderiv ?_; ext h
  simp only [add_apply, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hpart1 :
      (2 * N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, φ (x j - x i) * (x j - x i) * (h j - h i) =
        ∑ l : Fin N, -hkDrift N φ x l * h l := by
    let S : Fin N → ℝ := fun l ↦ ∑ j : Fin N, φ (x j - x l) * (x j - x l) * h l
    have hsplit : (∑ i : Fin N, ∑ j : Fin N, φ (x j - x i) * (x j - x i) * (h j - h i)) =
        (∑ j : Fin N, ∑ i : Fin N, φ (x j - x i) * (x j - x i) * h j) - ∑ i : Fin N, S i := by
      simp only [mul_sub, Finset.sum_sub_distrib, S]; congr 1; rw [Finset.sum_comm]
    have heven_sum : (∑ j : Fin N, ∑ i : Fin N, φ (x j - x i) * (x j - x i) * h j) =
        -∑ l : Fin N, S l := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [S]; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show x l - x j = -(x j - x l) by ring, hφ_even]; ring
    have hcombine : -(∑ l : Fin N, S l) - ∑ i : Fin N, S i = ∑ l : Fin N, -2 * S l := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsplit, heven_sum, hcombine, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [S]; rw [hkDrift_apply, ← Finset.sum_mul]; field_simp [hNpos.ne']
  have hpart2 : (1 / 2 : ℝ) * ∑ i : Fin N, -2 * (x_d - x i) * h i =
      ∑ l : Fin N, -(x_d - x l) * h l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  simpa [mul_assoc] using show (2 * N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      φ (x j - x i) * (x j - x i) * (h j - h i) +
      (1 / 2 : ℝ) * ∑ i : Fin N, -2 * (x_d - x i) * h i =
      ∑ l : Fin N, -(hkDrift N φ x l + (x_d - x l)) * h l by
    rw [hpart1, hpart2, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- **Unique equilibrium of the direct feedback drift**: for `[NeZero N]` and `φ ≥ 0`, the
feedback vector field vanishes at `x` if and only if all opinions equal `x_d`. -/
theorem directFeedback_eq_zero_iff {N : ℕ} [NeZero N] {φ : ℝ → ℝ} (hφ : ∀ r, 0 ≤ φ r)
    (x_d : ℝ) (x : Fin N → ℝ) :
    (∀ i : Fin N, hkDrift N φ x i + (x_d - x i) = 0) ↔ ∀ i : Fin N, x i = x_d := by
  refine ⟨fun hzero ↦ ?_, fun heq i ↦ by simp [hkDrift_apply, heq]⟩
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  obtain ⟨iMin, -, hiMin⟩ := Finset.exists_mem_eq_inf' hne x
  obtain ⟨iMax, -, hiMax⟩ := Finset.exists_mem_eq_sup' hne x
  have hmin_ge : x_d ≤ x iMin := by
    by_contra! hlt
    have hdrift := zero_le_hkDrift_of_isMin hφ fun j ↦
      hiMin.symm ▸ Finset.inf'_le x (Finset.mem_univ j)
    linarith [hzero iMin]
  have hmax_le : x iMax ≤ x_d := by
    by_contra! hlt
    have hdrift := hkDrift_le_zero_of_isMax hφ fun j ↦
      hiMax.symm ▸ Finset.le_sup' x (Finset.mem_univ j)
    linarith [hzero iMax]
  intro i
  linarith [hiMin.symm ▸ Finset.inf'_le x (Finset.mem_univ i),
    hiMax.symm ▸ Finset.le_sup' x (Finset.mem_univ i)]

/-- **Unique critical point of `appLyapunov`**: when `φ` is continuous, nonnegative,
and even, `x` is a critical point of `appLyapunov N φ x_d` if and only if `∀ i, x i = x_d`. -/
theorem appLyapunov_critical_point_iff_of_even {N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_nonneg : ∀ r, 0 ≤ φ r) (hφ_even : ∀ r, φ (-r) = φ r)
    (x_d : ℝ) (x : Fin N → ℝ) :
    (∀ l : Fin N, HasDerivAt (fun t ↦ appLyapunov N φ x_d (Function.update x l t)) 0 (x l)) ↔
      ∀ i : Fin N, x i = x_d := by
  constructor
  · intro hcrit; rw [← directFeedback_eq_zero_iff hφ_nonneg x_d x]; intro l
    linarith [(hcrit l).unique (hasDerivAt_appLyapunov_update_of_even hφ_cont hφ_even x_d x l)]
  · intro heq l
    have h0 : -(hkDrift N φ x l + (x_d - x l)) = 0 := by simp [hkDrift_apply, heq]
    simpa only [h0] using hasDerivAt_appLyapunov_update_of_even hφ_cont hφ_even x_d x l

/-! ### Counterexamples and Sharpness Disproofs -/
/-- **Non-even kernel gradient counterexample**: on `N = 2` with `φ(r) = max 0 r / 2`, `x_d = 0`,
and `x = ![0, 1]`, the `0`-th partial derivative of `appLyapunov` is `-1 / 8 ≠ -1 / 4 =
-(hkDrift 2 φ x 0 + (x_d - x 0))`. -/
theorem appendixA_gradient_counterexample_non_even :
    let φ : ℝ → ℝ := fun r ↦ max 0 r / 2
    let x : Fin 2 → ℝ := ![0, 1]
    let x_d : ℝ := 0
    Continuous φ ∧ (∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r ∈ Set.Icc (0 : ℝ) 1) ∧
      HasDerivAt (fun t ↦ appLyapunov 2 φ x_d (Function.update x 0 t)) (-1 / 8 : ℝ) (x 0) ∧
      -(hkDrift 2 φ x 0 + (x_d - x 0)) = (-1 / 4 : ℝ) ∧ (-1 / 8 : ℝ) ≠ (-1 / 4 : ℝ) := by
  intro φ x x_d
  have hφ_cont : Continuous φ := (continuous_const.max continuous_id).div_const 2
  have hd_val : (2 * (2 : ℕ) : ℝ)⁻¹ * ∑ j : Fin 2, (-φ (x j - x 0) * (x j - x 0) +
      φ (x 0 - x j) * (x 0 - x j)) - (x_d - x 0) = (-1 / 8 : ℝ) := by
    rw [Fin.sum_univ_two]; norm_num [φ, x, x_d]
  refine ⟨hφ_cont, fun r hr ↦ ⟨by dsimp only [φ]; positivity, by
      dsimp only [φ]; linarith [max_le (by norm_num : (0 : ℝ) ≤ 2) hr.2]⟩,
    by simpa only [hd_val] using hasDerivAt_appLyapunov_update hφ_cont x_d x 0,
    by simp only [hkDrift_apply, Fin.sum_univ_two]; norm_num [φ, x, x_d], by norm_num⟩

/-- **Unbounded initial-opinion counterexample**: without `x₀ i ∈ [-1, 1]`, `x₀ = ![5, 0]` and
`x_d = 0` violate `u 0 0 ∈ [-2, 2]` and `x₀ 0 - x₀ 1 ∈ [-2, 2]`. -/
theorem directControl_unbounded_initial_counterexample :
    let x₀ : Fin 2 → ℝ := ![5, 0]
    let x_d : ℝ := 0
    let u : ℝ → Fin 2 → ℝ := fun _ i ↦ x_d - x₀ i
    x₀ 0 ∉ Set.Icc (-1 : ℝ) 1 ∧ u 0 0 = (-5 : ℝ) ∧ u 0 0 ∉ Set.Icc (-2 : ℝ) 2 ∧
      x₀ 0 - x₀ 1 = (5 : ℝ) ∧ x₀ 0 - x₀ 1 ∉ Set.Icc (-2 : ℝ) 2 := by
  intro x₀ x_d u
  exact ⟨by norm_num [x₀], by norm_num [u, x₀, x_d], by norm_num [u, x₀, x_d],
    by norm_num [x₀], by norm_num [x₀]⟩

/-- **Box-invariance sharpness counterexample**: a continuous kernel taking `[0, 1]` values on
`[-2, 2]` that is negative for `|r| > 2` allows a solution to escape `[-1, 1]^2`. -/
theorem hk_box_escape_counterexample_of_neg_outside :
    let φ : ℝ → ℝ := fun r ↦ -Real.sqrt (8 * max 0 (|r| - 2)) / max 1 |r|
    let x₀ : Fin 2 → ℝ := ![-1, 1]
    let x : ℝ → Fin 2 → ℝ := fun t ↦ ![-1 - t ^ 2, 1 + t ^ 2]
    Continuous φ ∧ (∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i : Fin 2, x₀ i ∈ Set.Icc (-1 : ℝ) 1) ∧ IsHKSol 2 φ x₀ x ∧
      x 1 1 ∉ Set.Icc (-1 : ℝ) 1 := by
  intro φ x₀ x
  have hφ_cont : Continuous φ :=
    ((Real.continuous_sqrt.comp (continuous_const.mul
      (continuous_const.max (continuous_abs.sub continuous_const)))).neg).div
      (continuous_const.max continuous_abs)
      fun r ↦ (lt_of_lt_of_le zero_lt_one (le_max_left 1 |r|)).ne'
  have hφ_mem : ∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r ∈ Set.Icc (0 : ℝ) 1 := fun r hr ↦ by
    have h0 : φ r = 0 := by
      dsimp only [φ]; rw [max_eq_left (by linarith [abs_le.mpr hr] : |r| - 2 ≤ 0), mul_zero,
        Real.sqrt_zero, neg_zero, zero_div]
    rw [h0]; exact ⟨le_rfl, zero_le_one⟩
  have hx₀_mem : ∀ i : Fin 2, x₀ i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by fin_cases i <;> norm_num [x₀]
  have hx_sol : IsHKSol 2 φ x₀ x := by
    refine ⟨?_, ?_, fun t ht ↦ ?_⟩
    · rw [continuousOn_pi]; intro i; fin_cases i
      · exact (continuous_const.sub (continuous_pow 2)).continuousOn
      · exact (continuous_const.add (continuous_pow 2)).continuousOn
    · ext i; fin_cases i <;> norm_num [x, x₀]
    · rw [hasDerivWithinAt_pi]; intro i
      have hdiff_eq : x t 1 - x t 0 = 2 + 2 * t ^ 2 := by
        simp only [x, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      have hφ_pos : φ (x t 1 - x t 0) = -(4 * t) / (2 + 2 * t ^ 2) := by
        dsimp only [φ]
        rw [hdiff_eq, abs_of_pos (by positivity), show 2 + 2 * t ^ 2 - 2 = 2 * t ^ 2 by ring,
          max_eq_right (by positivity), max_eq_right (by linarith [sq_nonneg t]),
          show 8 * (2 * t ^ 2) = (4 * t) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      have hφ_neg : φ (x t 0 - x t 1) = -(4 * t) / (2 + 2 * t ^ 2) := by
        have heven : φ (-(x t 1 - x t 0)) = φ (x t 1 - x t 0) := by
          dsimp only [φ]; simp only [abs_neg]
        rwa [show x t 0 - x t 1 = -(x t 1 - x t 0) by ring, heven]
      have hden_ne : 2 + 2 * t ^ 2 ≠ 0 := by positivity
      fin_cases i
      · have hd : HasDerivAt (fun s : ℝ ↦ -1 - s ^ 2) (-2 * t) t :=
          ((hasDerivAt_pow 2 t).const_sub (-1 : ℝ)).congr_deriv (by norm_num)
        refine hd.hasDerivWithinAt.congr_deriv ?_; simp only [hkDrift_apply, Fin.sum_univ_two]
        have h00 : x t 0 - x t ⟨0, by decide⟩ = 0 := sub_self _
        have h10 : x t 1 - x t ⟨0, by decide⟩ = x t 1 - x t 0 := rfl
        rw [h00, h10, mul_zero, zero_add, hφ_pos, hdiff_eq]; field_simp [hden_ne]; ring
      · have hd : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t :=
          ((hasDerivAt_pow 2 t).const_add (1 : ℝ)).congr_deriv (by norm_num)
        refine hd.hasDerivWithinAt.congr_deriv ?_; simp only [hkDrift_apply, Fin.sum_univ_two]
        have h11 : x t 1 - x t ⟨1, by decide⟩ = 0 := sub_self _
        have h01 : x t 0 - x t ⟨1, by decide⟩ = x t 0 - x t 1 := rfl
        rw [h11, h01, mul_zero, add_zero, hφ_neg,
          show x t 0 - x t 1 = -(2 + 2 * t ^ 2) by linarith [hdiff_eq]]
        field_simp [hden_ne]; ring
  exact ⟨hφ_cont, hφ_mem, hx₀_mem, hx_sol, by norm_num [x]⟩
end LyapunovGradient

/-! ## Section 5: Intended-Domain Joint Non-Vacuity Witness -/
section Witness

/-- **Intended-domain joint non-vacuity witness for global direct controllability**: for `N = 3`,
non-constant `x₀ = ![-1 / 2, 0, 1]`, smooth non-constant `φ(r) = 1 / (1 + r ^ 2)` on `[-2, 2]`,
and `x_d = 1 / 3` satisfy all hypotheses of `Papers.arxiv_2601_07619.prop_direct_controllability`.
-/
theorem directControl_witness_fin3 :
    let x₀ : Fin 3 → ℝ := ![-1 / 2, 0, 1]
    let φ : Set.Icc (-2 : ℝ) 2 → Set.Icc (0 : ℝ) 1 :=
      fun r ↦ ⟨1 / (1 + (r : ℝ) ^ 2), by
        refine ⟨by positivity, ?_⟩; rw [div_le_one (by positivity)]; linarith [sq_nonneg (r : ℝ)]⟩
    let x_d : ℝ := 1 / 3
    (∀ i : Fin 3, x₀ i ∈ Set.Icc (-1 : ℝ) 1) ∧ x₀ 0 ≠ x₀ 1 ∧ x₀ 1 ≠ x₀ 2 ∧
      Continuous φ ∧ φ ⟨0, by norm_num⟩ ≠ φ ⟨1, by norm_num⟩ ∧ x_d ∈ Set.Icc (-1 : ℝ) 1 ∧
      (∃ u : ℝ → Fin 3 → ℝ, ∃ x : ℝ → Fin 3 → ℝ, Continuous u ∧
        (∀ t ≥ 0, ∀ i : Fin 3, u t i ∈ Set.Icc (-2 : ℝ) 2) ∧
        IsDirectControlSol 3 (clampKernel φ) u x₀ x ∧
        (∀ t ≥ 0, ∀ i : Fin 3, x t i ∈ Set.Icc (-1 : ℝ) 1) ∧
        (∀ i : Fin 3, Filter.Tendsto (fun t ↦ x t i) Filter.atTop (nhds x_d))) := by
  intro x₀ φ x_d
  have hx₀ : ∀ i : Fin 3, x₀ i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by fin_cases i <;> norm_num [x₀]
  have hφ_cont : Continuous φ := Continuous.subtype_mk (continuous_const.div
    (continuous_const.add (continuous_subtype_val.pow 2)) fun r ↦
      (by positivity : (0 : ℝ) < 1 + (r : ℝ) ^ 2).ne') _
  have hφ_ne : φ ⟨0, by norm_num⟩ ≠ φ ⟨1, by norm_num⟩ := fun h ↦ by
    have hv := congrArg Subtype.val h; norm_num [φ] at hv
  exact ⟨hx₀, by norm_num [x₀], by norm_num [x₀], hφ_cont, hφ_ne, by norm_num [x_d],
    prop_direct_controllability hx₀ hφ_cont (by norm_num [x_d])⟩
end Witness

end Papers.arxiv_2601_07619

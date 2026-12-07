module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Tadej, Ricardo Martinez-Garcia,
   Michael Hecht, "Extinction and persistence criteria in non-local Klausmeier model of
   vegetation dynamics on flat landscapes", arXiv:2601.06681 (v2),
   https://arxiv.org/abs/2601.06681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2601_06681.DispersalOperator
public import Papers.arxiv_2601_06681.FunctionSpaces
public import Papers.arxiv_2601_06681.KineticStates
public import Papers.arxiv_2601_06681.Model
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Perturbative Stationary Vegetation Profiles (`arXiv:2601.06681v2`)

This module formalizes the stationary vegetation existence theorem from Section 3.2 of Tadej,
Martinez-Garcia, and Hecht (`arXiv:2601.06681v2`), proved under standard Lean axioms:

- **Perturbative existence of nontrivial stationary solutions**: a Banach contraction proof around
  a constant nonzero profile $v_* \mathbf{1}_\Omega$ for sufficiently small $d_v > 0$
  (`existsUnique_stationary_solution_near`, `stationarySolutionsExistTheorem`,
  `exists_pos_stationary_solution_near`), together with a multiplication operator inversion helper
  (`isInvertible_neg_mulOp_of_le_neg`).
- **General-$n$ local-water reaction and 1D witness**: `localKineticMap`,
  `localKineticDerivMultiplier`, `fderiv_localKineticMap_apply`, and
  `existsUnique_localKinetic_stationary` verify joint consistency of all abstract hypotheses of
  `stationarySolutionsExistTheorem` on arbitrary bounded nonempty open domains
  $\Omega \subset \mathbb{R}^n$ at the upper kinetic steady state $v_{*,3}$ (`vStar3 A B`) in
  the reduced local-water ($d_w = 0$) limit, and `existsUnique_localKinetic_stationary_1D`
  specializes the construction to $\Omega = (-L, L)$ (`intervalHalfWidthDomain L`) with kernel
  $J_1$ (`kernelJ1`). For the boundary-layer failure of the full $d_w > 0$ map in $L^\infty$
  and the nonexistence of $L^\infty$-close coupled solutions, see `WaterProfileRegularity` and
  `ClassicalSolutionErrata`.

## Main declarations

- `isInvertible_neg_mulOp_of_le_neg`, `pos_on_of_mem_closedBall_constIndicator`
- `existsUnique_stationary_solution_near`, `stationarySolutionsExistTheorem`,
  `exists_pos_stationary_solution_near`
- `localKineticMap`, `localKineticMap_apply`, `localKineticDerivMultiplier`,
  `localKineticDerivMultiplier_apply_mem`, `localKineticDerivMultiplier_apply_notMem`,
  `contDiff_localKineticMap`, `norm_iteratedFDeriv_two_localKineticMap_le`,
  `fderiv_localKineticMap_apply`, `fderiv_localKineticMap_constIndicator`,
  `existsUnique_localKinetic_stationary`, `existsUnique_localKinetic_stationary_1D`

## Source correspondence

- `main.tex`, Section 3.2
  (`\label{thm:Stationary-Solutions-Existence}`): `stationarySolutionsExistTheorem`,
  `existsUnique_stationary_solution_near`, `exists_pos_stationary_solution_near`,
  `existsUnique_localKinetic_stationary`, `existsUnique_localKinetic_stationary_1D`.

## Formalization notes

- For why `\label{thm:Stationary-Solutions-Existence}` cannot apply directly in $L^\infty$ to
  the coupled nonlocal Klausmeier water profile $W(v)$ at $v_* \mathbf{1}_\Omega$
  (`\label{prp:nonlinearity_f_properties_at_v_star}`), see `WaterProfileRegularity` and
  `ClassicalSolutionErrata`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2601_06681

/-! ### Private Taylor remainder helper -/

section PrivateHelpers

private theorem norm_sub_fderiv_sub_le_of_iteratedFDeriv_two {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} (hf : ContDiff ℝ 2 f) {v₀ : E} {R M : ℝ} (hR : 0 ≤ R)
    (hM : ∀ φ ∈ Metric.closedBall (0 : E) R, ‖iteratedFDeriv ℝ 2 f (v₀ + φ)‖ ≤ M) :
    (∀ φ ∈ Metric.closedBall (0 : E) R,
      ‖f (v₀ + φ) - f v₀ - fderiv ℝ f v₀ φ‖ ≤ (M / 2) * ‖φ‖ ^ 2) ∧
    (∀ φ ∈ Metric.closedBall (0 : E) R, ∀ ψ ∈ Metric.closedBall (0 : E) R,
      ‖(f (v₀ + φ) - f v₀ - fderiv ℝ f v₀ φ) -
        (f (v₀ + ψ) - f v₀ - fderiv ℝ f v₀ ψ)‖ ≤ (M * R) * ‖φ - ψ‖) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self hR))
  refine ⟨fun φ hφ ↦ ?_, fun φ hφ ψ hψ ↦ ?_⟩
  · have hφ_norm : ‖φ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hφ
    have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (x := v₀) (y := φ)
      (fun t _ ↦ hf.contDiffAt)
    have hsum : ∑ k ∈ Finset.range (1 + 1),
        (Nat.factorial k : ℝ)⁻¹ • iteratedFDeriv ℝ k f v₀ (fun _ ↦ φ) = f v₀ + fderiv ℝ f v₀ φ := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply]
    rw [hsum] at htaylor
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one] at htaylor
    rw [show f (v₀ + φ) - f v₀ - fderiv ℝ f v₀ φ =
        ∫ t in (0 : ℝ)..1, (1 - t) • iteratedFDeriv ℝ 2 f (v₀ + t • φ) (fun _ ↦ φ) by
      rw [htaylor]; abel]
    have hbound : ∀ᵐ t ∂volume, t ∈ Set.Ioc (0 : ℝ) 1 →
        ‖(1 - t) • iteratedFDeriv ℝ 2 f (v₀ + t • φ) (fun _ ↦ φ)‖ ≤
          (1 - t) * (M * ‖φ‖ ^ 2) := Eventually.of_forall fun t ht ↦ by
      have htφ : t • φ ∈ Metric.closedBall (0 : E) R := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg φ) ht.2).trans hφ_norm
      have h_op : ‖iteratedFDeriv ℝ 2 f (v₀ + t • φ) (fun _ ↦ φ)‖ ≤ M * ‖φ‖ ^ 2 :=
        (ContinuousMultilinearMap.le_opNorm _ _).trans <| by
          rw [Finset.prod_const, Finset.card_fin]
          exact mul_le_mul_of_nonneg_right (hM _ htφ) (sq_nonneg _)
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
      exact mul_le_mul_of_nonneg_left h_op (sub_nonneg.2 ht.2)
    have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one hbound
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
    have hid : ∫ t in (0 : ℝ)..1, (1 - t : ℝ) = 1 / 2 := by
      have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t :=
        fun t _ ↦ by
          simpa [show (1 : ℝ) - 2 * t ^ (2 - 1) / 2 = 1 - t by ring] using
            (hasDerivAt_id t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]; norm_num
    exact hle.trans_eq (by rw [intervalIntegral.integral_mul_const, hid]; ring)
  · let g : E → F := fun z ↦ f (v₀ + z)
    have hadd : ∀ z, HasFDerivAt (fun w : E ↦ v₀ + w) (ContinuousLinearMap.id ℝ E) z :=
      fun z ↦ (hasFDerivAt_id z).const_add v₀
    have hg_diff : ∀ z ∈ Metric.closedBall (0 : E) R, DifferentiableAt ℝ g z := fun z _ ↦
      (hf.differentiable (by norm_num) (v₀ + z)).comp z
        ((differentiableAt_const v₀).add differentiableAt_id)
    have hfg : ∀ z, fderiv ℝ g z = fderiv ℝ f (v₀ + z) := fun z ↦ by
      have h1 : HasFDerivAt f (fderiv ℝ f (v₀ + z)) (v₀ + z) :=
        (hf.differentiable (by norm_num) _).hasFDerivAt
      simpa [Function.comp_def] using (h1.comp z (hadd z)).fderiv
    have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    have h_fderiv_norm : ∀ z ∈ Metric.closedBall (0 : E) R,
        ‖fderiv ℝ (fun η : E ↦ fderiv ℝ f (v₀ + η)) z‖ ≤ M := fun z hz ↦ by
      have hhas : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (v₀ + z)) (v₀ + z) :=
        (h1.differentiable (by norm_num) _).hasFDerivAt
      have heq : fderiv ℝ (fun η : E ↦ fderiv ℝ f (v₀ + η)) z =
          fderiv ℝ (fderiv ℝ f) (v₀ + z) := by
        simpa [Function.comp_def] using (hhas.comp z (hadd z)).fderiv
      rw [heq, ← norm_iteratedFDeriv_one (fderiv ℝ f), norm_iteratedFDeriv_fderiv]; exact hM z hz
    have hbound : ∀ z ∈ Metric.closedBall (0 : E) R, ‖fderiv ℝ g z - fderiv ℝ f v₀‖ ≤ M * R :=
      fun z hz ↦ by
        rw [hfg z]
        have hz_norm : ‖z - 0‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have hmvt := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
          (fun η _ ↦ (h1.differentiable (by norm_num)).comp
            ((differentiable_const v₀).add differentiable_id) η)
          h_fderiv_norm (Metric.mem_closedBall_self hR) hz
        simpa only [Function.comp_def, Pi.add_apply, id_eq, add_zero, sub_zero] using
          hmvt.trans (mul_le_mul_of_nonneg_left hz_norm hM0)
    rw [show (f (v₀ + φ) - f v₀ - fderiv ℝ f v₀ φ) - (f (v₀ + ψ) - f v₀ - fderiv ℝ f v₀ ψ) =
        g φ - g ψ - fderiv ℝ f v₀ (φ - ψ) by simp only [g, map_sub]; abel]
    exact (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le'
      hg_diff hbound hψ hφ

end PrivateHelpers

/-! ### Existence of nontrivial stationary solutions -/

section StationaryExistence

/-- If a continuous linear operator $T$ on $C_{0,\Omega}(\mathbb{R}^n)$ acts pointwise on
$\Omega$ by multiplication by a function $a : \mathbb{R}^n \to \mathbb{R}$ satisfying $a(x) \le -m$
on $\Omega$ with $m > 0$, then $-T$ is invertible and $\|(-T)^{-1}\| \le 1 / m$. -/
theorem isInvertible_neg_mulOp_of_le_neg {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (T : CZeroOmega Ω →L[ℝ] CZeroOmega Ω)
    (a : EuclideanSpace ℝ (Fin n) → ℝ) {m : ℝ} (hm : 0 < m)
    (ha : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), a x ≤ -m)
    (hT : ∀ (u : CZeroOmega Ω), ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      T u x = a x * u x) :
    (-T).IsInvertible ∧ ‖(-T).inverse‖ ≤ 1 / m := by
  classical
  let a₁ := T (CZeroOmega.constIndicator Ω 1)
  have ha_eq : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), a x = a₁ x := fun x hx ↦ by
    have h := hT (CZeroOmega.constIndicator Ω 1) x hx
    rw [CZeroOmega.constIndicator_apply_mem Ω 1 hx, mul_one] at h; exact h.symm
  have ha₁_neg : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), m ≤ -a₁ x := fun x hx ↦ by
    rw [← ha_eq x hx]; linarith [ha x hx]
  have hcont_inv : ContinuousOn (fun x ↦ (-a₁ x)⁻¹) (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    a₁.continuousOn.neg.inv₀ fun x hx ↦ ne_of_gt (lt_of_lt_of_le hm (ha₁_neg x hx))
  let S : CZeroOmega Ω →L[ℝ] CZeroOmega Ω :=
    LinearMap.mkContinuous
      { toFun u :=
          { toFun x := if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) then (-a₁ x)⁻¹ * u x else 0
            continuousOn' := (hcont_inv.mul u.continuousOn).congr fun x hx ↦ by simp [hx]
            bddAbove' := by
              refine ⟨(1 / m) * ‖u‖, ?_⟩
              rintro _ ⟨x, rfl⟩
              dsimp only
              split_ifs with hmem
              · rw [abs_mul, abs_inv, abs_of_nonneg (by linarith [ha₁_neg x.1 x.2])]
                exact mul_le_mul (by rw [one_div]; exact inv_anti₀ hm (ha₁_neg x.1 x.2))
                  (u.norm_apply_le x.1) (abs_nonneg _) (by positivity)
              · exact absurd x.2 hmem
            zero_outside' x hx := by simp [hx] }
        map_add' u v := by
          ext x
          change (if x ∈ (Ω : Set _) then (-a₁ x)⁻¹ * (u x + v x) else 0) =
            (if x ∈ (Ω : Set _) then (-a₁ x)⁻¹ * u x else 0) +
            (if x ∈ (Ω : Set _) then (-a₁ x)⁻¹ * v x else 0)
          split_ifs <;> ring
        map_smul' c u := by
          ext x
          change (if x ∈ (Ω : Set _) then (-a₁ x)⁻¹ * (c * u x) else 0) =
            c * (if x ∈ (Ω : Set _) then (-a₁ x)⁻¹ * u x else 0)
          split_ifs <;> ring }
      (1 / m) fun u ↦ CZeroOmega.norm_le_iff_mem.2
        ⟨mul_nonneg (by positivity) (norm_nonneg u), fun x hx ↦ by
          change |if x ∈ (Ω : Set _) then (-a₁ x)⁻¹ * u x else 0| ≤ (1 / m) * ‖u‖
          rw [ite_eq_left hx, abs_mul, abs_inv, abs_of_nonneg (by linarith [ha₁_neg x hx])]
          exact mul_le_mul (by rw [one_div]; exact inv_anti₀ hm (ha₁_neg x hx))
            (u.norm_apply_le x) (abs_nonneg _) (by positivity)⟩
  have hcomp1 : (-T) ∘L S = ContinuousLinearMap.id ℝ (CZeroOmega Ω) := by
    ext u x
    rw [ContinuousLinearMap.comp_apply, neg_apply, CZeroOmega.neg_apply,
      ContinuousLinearMap.id_apply]
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · have hS : S u x = (-a₁ x)⁻¹ * u x := by
        change (if x ∈ (Ω : Set _) then (-a₁ x)⁻¹ * u x else 0) = _
        rw [ite_eq_left hx]
      rw [hT (S u) x hx, ha_eq x hx, hS]
      have hne : -a₁ x ≠ 0 := by linarith [ha₁_neg x hx]
      calc -(a₁ x * ((-a₁ x)⁻¹ * u x)) = (-a₁ x * (-a₁ x)⁻¹) * u x := by ring
        _ = u x := by rw [mul_inv_cancel₀ hne, one_mul]
    · rw [CZeroOmega.zero_of_notMem _ hx, neg_zero, u.zero_of_notMem hx]
  have hcomp2 : S ∘L (-T) = ContinuousLinearMap.id ℝ (CZeroOmega Ω) := by
    ext u x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · have hS : S ((-T) u) x = (-a₁ x)⁻¹ * -(T u x) := by
        change (if x ∈ (Ω : Set _) then (-a₁ x)⁻¹ * ((-T) u x) else 0) = _
        rw [ite_eq_left hx, neg_apply, CZeroOmega.neg_apply]
      rw [hS, hT u x hx, ha_eq x hx]
      have hne : -a₁ x ≠ 0 := by linarith [ha₁_neg x hx]
      calc (-a₁ x)⁻¹ * -(a₁ x * u x) = ((-a₁ x)⁻¹ * (-a₁ x)) * u x := by ring
        _ = u x := by rw [inv_mul_cancel₀ hne, one_mul]
    · rw [CZeroOmega.zero_of_notMem _ hx, u.zero_of_notMem hx]
  refine ⟨ContinuousLinearMap.IsInvertible.of_inverse hcomp1 hcomp2, ?_⟩
  rw [ContinuousLinearMap.inverse_eq hcomp1 hcomp2]
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Positivity on $\Omega$ for any function in the closed ball around $v_* \mathbf{1}_\Omega$
when $v_* > 0$ and $8 \varepsilon < m v_*$. -/
theorem pos_on_of_mem_closedBall_constIndicator {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {v_star ε m : ℝ} (hv_pos : 0 < v_star) (hm : 0 < m) (h_nz : 8 * ε < m * |v_star|)
    {V : CZeroOmega Ω} (hV : V ∈ Metric.closedBall (CZeroOmega.constIndicator Ω v_star) (4 * ε / m))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    v_star / 2 < V x := by
  have hnorm : ‖V - CZeroOmega.constIndicator Ω v_star‖ ≤ 4 * ε / m := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hV
  have hpt := ((V - CZeroOmega.constIndicator Ω v_star).norm_apply_le x).trans hnorm
  rw [CZeroOmega.sub_apply, CZeroOmega.constIndicator_apply_mem Ω v_star hx] at hpt
  rw [abs_of_pos hv_pos] at h_nz
  have hlt : 4 * ε / m < v_star / 2 := by rw [div_lt_div_iff₀ hm two_pos]; linarith
  linarith [(abs_le.1 hpt).1]

private theorem stationarySolutionsExist_explicit {n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {v_star : ℝ} {f : CZeroOmega Ω → CZeroOmega Ω} (hf_c2 : ContDiff ℝ 2 f)
    {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (h_disc : 16 * M * ε < m ^ 2) (h_nz : 8 * ε < m * |v_star|)
    (hf_vbar : ‖f (CZeroOmega.constIndicator Ω v_star)‖ ≤ ε)
    (h_inv : (-fderiv ℝ f (CZeroOmega.constIndicator Ω v_star)).IsInvertible)
    (h_inv_norm : ‖(-fderiv ℝ f (CZeroOmega.constIndicator Ω v_star)).inverse‖ ≤ 1 / m)
    (h_f2 : ∀ φ ∈ Metric.closedBall (0 : CZeroOmega Ω) (4 * ε / m),
      ‖iteratedFDeriv ℝ 2 f (CZeroOmega.constIndicator Ω v_star + φ)‖ ≤ M) :
    ∃ D_v > 0, ∀ {d_v : ℝ}, 0 < d_v → d_v < D_v →
      ∃! V : CZeroOmega Ω,
        V ∈ Metric.closedBall (CZeroOmega.constIndicator Ω v_star) (4 * ε / m) ∧
        V ≠ 0 ∧ d_v • dispersalOp hJ Ω hΩb V + f V = 0 := by
  let v_bar : CZeroOmega Ω := CZeroOmega.constIndicator Ω v_star
  let R_star : ℝ := 4 * ε / m
  have hR_pos : 0 < R_star := div_pos (by positivity) hm
  have hv_abs_pos : 0 < |v_star| := pos_of_mul_pos_right (lt_trans (by positivity) h_nz) hm.le
  let D_v : ℝ := min (m / 8) ((3 * ε) / (4 * |v_star|))
  have h_taylor := norm_sub_fderiv_sub_le_of_iteratedFDeriv_two hf_c2 (v₀ := v_bar) hR_pos.le h_f2
  refine ⟨D_v, lt_min (by positivity) (by positivity), fun {d_v} hd_v hd_v_lt ↦ ?_⟩
  have hd_m : d_v < m / 8 := lt_of_lt_of_le hd_v_lt (min_le_left _ _)
  have hd_eps : d_v < (3 * ε) / (4 * |v_star|) := lt_of_lt_of_le hd_v_lt (min_le_right _ _)
  let A₀ : CZeroOmega Ω →L[ℝ] CZeroOmega Ω := -fderiv ℝ f v_bar
  let L : CZeroOmega Ω →L[ℝ] CZeroOmega Ω := -(d_v • dispersalOp hJ Ω hΩb) - fderiv ℝ f v_bar
  have hL_diff_norm : ‖L - A₀‖ ≤ 2 * d_v := by
    rw [show L - A₀ = -(d_v • dispersalOp hJ Ω hΩb) by ext; simp [L, A₀], norm_neg, norm_smul,
      Real.norm_of_nonneg hd_v.le]
    exact (mul_le_mul_of_nonneg_left (norm_dispersalOp_le hJ Ω hΩb) hd_v.le).trans_eq (by ring)
  have h_diff_m : ‖L - A₀‖ ≤ m / 4 := hL_diff_norm.trans (by linarith)
  have h_pert_le : (1 / m) * ‖L - A₀‖ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left h_diff_m (by positivity)).trans_eq (by field_simp)
  have h_pert_lt_one : (1 / m) * ‖L - A₀‖ < 1 := h_pert_le.trans_lt (by norm_num)
  have hL_inv : L.IsInvertible := h_inv.of_mul_norm_sub_lt h_inv_norm h_pert_lt_one
  have hden : (3 / 4 : ℝ) ≤ 1 - (1 / m) * ‖L - A₀‖ := by linarith
  have hL_inv_norm : ‖L.inverse‖ ≤ 4 / (3 * m) :=
    (h_inv.norm_inverse_le_of_mul_norm_sub_lt h_inv_norm h_pert_lt_one).trans
      ((div_le_div_of_nonneg_left (by positivity) (by norm_num) hden).trans_eq (by field_simp))
  let N : CZeroOmega Ω → CZeroOmega Ω := fun φ ↦ f (v_bar + φ) - f v_bar - fderiv ℝ f v_bar φ
  let c₀ : CZeroOmega Ω := d_v • v_star • dispersalOp hJ Ω hΩb (CZeroOmega.constIndicator Ω 1)
  let F : CZeroOmega Ω → CZeroOmega Ω := fun φ ↦ L.inverse (c₀ + f v_bar + N φ)
  have hc₀_norm : ‖c₀‖ ≤ 3 * ε / 2 := by
    have h2 : ‖dispersalOp hJ Ω hΩb (CZeroOmega.constIndicator Ω 1)‖ ≤ 2 :=
      (ContinuousLinearMap.le_opNorm _ _).trans <| (mul_le_mul (norm_dispersalOp_le hJ Ω hΩb)
        (by simpa using CZeroOmega.norm_constIndicator_le Ω 1) (norm_nonneg _)
        zero_le_two).trans_eq (mul_one 2)
    calc ‖c₀‖ = d_v * (|v_star| * ‖dispersalOp hJ Ω hΩb (CZeroOmega.constIndicator Ω 1)‖) := by
          simp only [c₀, norm_smul, Real.norm_of_nonneg hd_v.le, Real.norm_eq_abs]
      _ ≤ ((3 * ε) / (4 * |v_star|)) * (|v_star| * 2) := by gcongr
      _ = 3 * ε / 2 := by field_simp [hv_abs_pos.ne']; ring
  have hF_maps : Set.MapsTo F (Metric.closedBall (0 : CZeroOmega Ω) R_star)
      (Metric.closedBall (0 : CZeroOmega Ω) R_star) := fun φ hφ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hφ ⊢
    have hN_le : ‖N φ‖ ≤ ε / 2 := by
      have hsq : ‖φ‖ ^ 2 ≤ R_star ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hφ 2
      have h8 : 8 * M * ε ≤ m ^ 2 / 2 := by linarith
      have h2 : (M / 2) * R_star ^ 2 ≤ ε / 2 := by
        rw [show (M / 2) * R_star ^ 2 = (8 * M * ε) * (ε / m ^ 2) by dsimp [R_star]; ring]
        exact (mul_le_mul_of_nonneg_right h8 (by positivity)).trans_eq (by field_simp [hm.ne'])
      exact (h_taylor.1 φ (by simpa [dist_zero_right] using hφ)).trans
        ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans h2)
    calc ‖F φ‖ ≤ ‖L.inverse‖ * ‖c₀ + f v_bar + N φ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (4 / (3 * m)) * (‖c₀‖ + ‖f v_bar‖ + ‖N φ‖) := mul_le_mul hL_inv_norm
          (by linarith [norm_add_le (c₀ + f v_bar) (N φ), norm_add_le c₀ (f v_bar)])
          (norm_nonneg _) (by positivity)
      _ ≤ (4 / (3 * m)) * (3 * ε / 2 + ε + ε / 2) := by gcongr
      _ = R_star := by dsimp only [R_star]; field_simp [hm.ne']; ring
  let K_real : ℝ := (4 / (3 * m)) * (M * R_star)
  have hK_lt : K_real < 1 := by
    rw [show K_real = (16 * M * ε) / (3 * m ^ 2) by
      dsimp only [K_real, R_star]; field_simp [hm.ne']; ring, div_lt_one (by positivity)]
    nlinarith [sq_pos_of_pos hm]
  let K : ℝ≥0 := ⟨K_real, by positivity⟩
  have hF_contr : ContractingWith K
      (hF_maps.restrict F (Metric.closedBall (0 : CZeroOmega Ω) R_star)
        (Metric.closedBall (0 : CZeroOmega Ω) R_star)) := by
    refine ⟨Subtype.mk_lt_mk.2 hK_lt, fun φ ψ ↦ ?_⟩
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Subtype.dist_eq, dist_eq_norm]
    change ‖F φ.1 - F ψ.1‖ ≤ K_real * ‖φ.1 - ψ.1‖
    rw [show F φ.1 - F ψ.1 = L.inverse (N φ.1 - N ψ.1) by simp only [F, ← map_sub]; congr 1; abel,
      show K_real * ‖φ.1 - ψ.1‖ = (4 / (3 * m)) * (M * R_star * ‖φ.1 - ψ.1‖) by
        dsimp [K_real]; ring]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hL_inv_norm (h_taylor.2 φ.1 φ.2 ψ.1 ψ.2) (norm_nonneg _) (by positivity))
  obtain ⟨φ₀, hφ₀_mem, hφ₀_fix, _⟩ := hF_contr.exists_fixedPoint' isClosed_closedBall.isComplete
    hF_maps (Metric.mem_closedBall_self hR_pos.le) (edist_ne_top _ _)
  have heq_iff : ∀ φ : CZeroOmega Ω,
      F φ = φ ↔ d_v • dispersalOp hJ Ω hΩb (v_bar + φ) + f (v_bar + φ) = 0 := fun φ ↦ by
    have h_op : L φ - (c₀ + f v_bar + N φ) =
        -(d_v • dispersalOp hJ Ω hΩb (v_bar + φ) + f (v_bar + φ)) := by
      have h_vbar_eq : v_bar = v_star • CZeroOmega.constIndicator Ω 1 := by
        ext x; by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) <;> simp [v_bar, hx]
      have hc₀' : c₀ = d_v • dispersalOp hJ Ω hΩb v_bar := by
        dsimp only [c₀]; rw [h_vbar_eq, map_smul]
      rw [map_add, smul_add, ← hc₀']; simp only [L, N, sub_apply, neg_apply, smul_apply]; abel
    refine ⟨fun hfix ↦ ?_, fun hsol ↦ ?_⟩
    · have h1 : L (F φ) = c₀ + f v_bar + N φ := hL_inv.self_apply_inverse _
      rw [hfix] at h1; exact neg_eq_zero.1 ((sub_eq_zero.2 h1).symm.trans h_op |>.symm)
    · have h2 : L φ = c₀ + f v_bar + N φ := sub_eq_zero.1 (by rw [h_op, hsol, neg_zero])
      calc F φ = L.inverse (c₀ + f v_bar + N φ) := rfl
        _ = L.inverse (L φ) := by rw [← h2]
        _ = φ := hL_inv.inverse_apply_self φ
  have h_nonzero : ∀ V ∈ Metric.closedBall v_bar R_star, V ≠ 0 := fun V hV hV0 ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, hV0, zero_sub, norm_neg] at hV
    have hnorm_vbar : ‖v_bar‖ = |v_star| := CZeroOmega.norm_constIndicator_of_nonempty hΩne v_star
    have hlt : R_star < |v_star| / 2 := by
      dsimp only [R_star]; rw [div_lt_div_iff₀ hm two_pos]; linarith
    linarith
  have hV_mem : v_bar + φ₀ ∈ Metric.closedBall v_bar R_star := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hφ₀_mem
  refine ⟨v_bar + φ₀, ⟨hV_mem, h_nonzero _ hV_mem, (heq_iff φ₀).1 hφ₀_fix.eq⟩, ?_⟩
  rintro V ⟨hV_mem', _, hV_sol⟩
  let φ : CZeroOmega Ω := V - v_bar
  have hφ_mem : φ ∈ Metric.closedBall (0 : CZeroOmega Ω) R_star := by
    simpa [φ, Metric.mem_closedBall, dist_eq_norm] using hV_mem'
  have hV_eq : v_bar + φ = V := by simp [φ]
  have huniq := hF_contr.fixedPoint_unique'
    (x := (⟨φ, hφ_mem⟩ : Metric.closedBall (0 : CZeroOmega Ω) R_star))
    (y := (⟨φ₀, hφ₀_mem⟩ : Metric.closedBall (0 : CZeroOmega Ω) R_star))
    (Subtype.ext ((heq_iff φ).2 (by simpa [hV_eq] using hV_sol))) (Subtype.ext hφ₀_fix.eq)
  have hφ_eq : φ = φ₀ := congrArg Subtype.val huniq
  rw [← hV_eq, hφ_eq]

/-- Perturbative existence and uniqueness of a nontrivial stationary solution near a constant
profile $v_* \mathbf{1}_\Omega$ via the Banach fixed-point theorem, including strict positivity on
$\Omega$ when $v_* > 0$. -/
theorem stationarySolutionsExistTheorem {n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {v_star : ℝ}
    {f : CZeroOmega Ω → CZeroOmega Ω} (hf_c2 : ContDiff ℝ 2 f)
    {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (h_disc : 16 * M * ε < m ^ 2) (h_nz : 8 * ε < m * |v_star|)
    (hf_vbar : ‖f (CZeroOmega.constIndicator Ω v_star)‖ ≤ ε)
    (h_inv : (-fderiv ℝ f (CZeroOmega.constIndicator Ω v_star)).IsInvertible)
    (h_inv_norm : ‖(-fderiv ℝ f (CZeroOmega.constIndicator Ω v_star)).inverse‖ ≤ 1 / m)
    (h_f2 : ∀ φ ∈ Metric.closedBall (0 : CZeroOmega Ω) (4 * ε / m),
      ‖iteratedFDeriv ℝ 2 f (CZeroOmega.constIndicator Ω v_star + φ)‖ ≤ M) :
    ∃ R_star > 0, ∃ D_v > 0, ∀ {d_v : ℝ}, 0 < d_v → d_v < D_v →
      ∃! V : CZeroOmega Ω,
        V ∈ Metric.closedBall (CZeroOmega.constIndicator Ω v_star) R_star ∧
        V ≠ 0 ∧ (0 < v_star → ∀ x ∈ (Ω : Set _), v_star / 2 < V x) ∧
        d_v • dispersalOp hJ Ω hΩb V + f V = 0 := by
  obtain ⟨D_v, hD_pos, huniq⟩ := stationarySolutionsExist_explicit hJ Ω hΩb hΩne hf_c2 hε hm hM
    h_disc h_nz hf_vbar h_inv h_inv_norm h_f2
  refine ⟨4 * ε / m, div_pos (by positivity) hm, D_v, hD_pos, fun {d_v} hd_v hd_v_lt ↦ ?_⟩
  obtain ⟨V, ⟨hV_mem, hV_ne, hV_sol⟩, hV_uniq⟩ := huniq hd_v hd_v_lt
  refine ⟨V, ⟨hV_mem, hV_ne, fun hv_pos x hx ↦
    pos_on_of_mem_closedBall_constIndicator hv_pos hm h_nz hV_mem hx, hV_sol⟩,
    fun V' ⟨hV'_mem, hV'_ne, _, hV'_sol⟩ ↦ hV_uniq V' ⟨hV'_mem, hV'_ne, hV'_sol⟩⟩

/-- Existence and uniqueness of a nontrivial stationary solution near
$v_* \mathbf{1}_\Omega$ (without the pointwise positivity clause). -/
theorem existsUnique_stationary_solution_near {n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {v_star : ℝ}
    {f : CZeroOmega Ω → CZeroOmega Ω} (hf_c2 : ContDiff ℝ 2 f)
    {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (h_disc : 16 * M * ε < m ^ 2) (h_nz : 8 * ε < m * |v_star|)
    (hf_vbar : ‖f (CZeroOmega.constIndicator Ω v_star)‖ ≤ ε)
    (h_inv : (-fderiv ℝ f (CZeroOmega.constIndicator Ω v_star)).IsInvertible)
    (h_inv_norm : ‖(-fderiv ℝ f (CZeroOmega.constIndicator Ω v_star)).inverse‖ ≤ 1 / m)
    (h_f2 : ∀ φ ∈ Metric.closedBall (0 : CZeroOmega Ω) (4 * ε / m),
      ‖iteratedFDeriv ℝ 2 f (CZeroOmega.constIndicator Ω v_star + φ)‖ ≤ M) :
    ∃ R_star > 0, ∃ D_v > 0, ∀ {d_v : ℝ}, 0 < d_v → d_v < D_v →
      ∃! V : CZeroOmega Ω,
        V ∈ Metric.closedBall (CZeroOmega.constIndicator Ω v_star) R_star ∧
        V ≠ 0 ∧ d_v • dispersalOp hJ Ω hΩb V + f V = 0 := by
  obtain ⟨D_v, hD_pos, huniq⟩ := stationarySolutionsExist_explicit hJ Ω hΩb hΩne hf_c2 hε hm hM
    h_disc h_nz hf_vbar h_inv h_inv_norm h_f2
  exact ⟨4 * ε / m, div_pos (by positivity) hm, D_v, hD_pos, huniq⟩

/-- Positivity-guaranteed stationary solution theorem when $v_* > 0$. -/
theorem exists_pos_stationary_solution_near {n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {v_star : ℝ} (hv_pos : 0 < v_star)
    {f : CZeroOmega Ω → CZeroOmega Ω} (hf_c2 : ContDiff ℝ 2 f)
    {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (h_disc : 16 * M * ε < m ^ 2) (h_nz : 8 * ε < m * |v_star|)
    (hf_vbar : ‖f (CZeroOmega.constIndicator Ω v_star)‖ ≤ ε)
    (h_inv : (-fderiv ℝ f (CZeroOmega.constIndicator Ω v_star)).IsInvertible)
    (h_inv_norm : ‖(-fderiv ℝ f (CZeroOmega.constIndicator Ω v_star)).inverse‖ ≤ 1 / m)
    (h_f2 : ∀ φ ∈ Metric.closedBall (0 : CZeroOmega Ω) (4 * ε / m),
      ‖iteratedFDeriv ℝ 2 f (CZeroOmega.constIndicator Ω v_star + φ)‖ ≤ M) :
    ∃ R_star > 0, ∃ D_v > 0, ∀ {d_v : ℝ}, 0 < d_v → d_v < D_v →
      ∃! V : CZeroOmega Ω,
        V ∈ Metric.closedBall (CZeroOmega.constIndicator Ω v_star) R_star ∧
        (∀ x ∈ (Ω : Set _), v_star / 2 < V x) ∧
        d_v • dispersalOp hJ Ω hΩb V + f V = 0 := by
  obtain ⟨R_star, hR_pos, D_v, hD_pos, huniq⟩ := stationarySolutionsExistTheorem hJ Ω hΩb
    hΩne hf_c2 hε hm hM h_disc h_nz hf_vbar h_inv h_inv_norm h_f2
  refine ⟨R_star, hR_pos, D_v, hD_pos, fun {d_v} hd_v hd_v_lt ↦ ?_⟩
  obtain ⟨V, ⟨hV_mem, _, hV_pos, hV_sol⟩, hV_uniq⟩ := huniq hd_v hd_v_lt
  refine ⟨V, ⟨hV_mem, hV_pos hv_pos, hV_sol⟩, fun V' ⟨hV'_mem, hV'_pos, hV'_sol⟩ ↦ ?_⟩
  refine hV_uniq V' ⟨hV'_mem, fun h0 ↦ ?_, fun _ ↦ hV'_pos, hV'_sol⟩
  obtain ⟨x, hx⟩ := hΩne; have := hV'_pos x hx; rw [h0, CZeroOmega.zero_apply] at this; linarith

end StationaryExistence

/-! ### Local-water kinetic reaction and stationary solutions -/

section ConcreteWitness1D

/-- Reduced local-water kinetic reaction map
$g_{\mathrm{kin}}(v)(x) = v(x)^2 \frac{A}{v(x)^2 + 1} - B v(x)$ on $C_{0,\Omega}(\mathbb{R}^n)$.
This corresponds to the $d_w = 0$ local-water limit and serves to verify joint consistency of the
abstract hypotheses of `stationarySolutionsExistTheorem` on bounded nonempty open domains
$\Omega \subset \mathbb{R}^n$ at the upper steady state $v_{*,3}$. -/
@[expose]
def localKineticMap {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (A B : ℝ) :
    CZeroOmega Ω → CZeroOmega Ω := fun v ↦
  { toFun x := v x ^ 2 * (A / (v x ^ 2 + 1)) - B * v x
    continuousOn' := by
      have hden : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), v x ^ 2 + 1 ≠ 0 :=
        fun _ _ ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one)
      exact ((v.continuousOn.pow 2).mul (continuousOn_const.div
        ((v.continuousOn.pow 2).add continuousOn_const) hden)).sub
        (continuousOn_const.mul v.continuousOn)
    bddAbove' := by
      refine ⟨|A| + |B| * ‖v‖, ?_⟩
      rintro _ ⟨x, rfl⟩
      dsimp only
      have hpos : 0 < v x.1 ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one
      have hfrac : |v x.1 ^ 2 * (A / (v x.1 ^ 2 + 1))| ≤ |A| := by
        rw [abs_mul, abs_div, abs_of_pos hpos, abs_of_nonneg (sq_nonneg _), mul_div_assoc',
          mul_comm (v x.1 ^ 2) |A|, ← mul_div_assoc']
        exact mul_le_of_le_one_right (abs_nonneg A) ((div_le_one hpos).2 (by linarith))
      calc |v x.1 ^ 2 * (A / (v x.1 ^ 2 + 1)) - B * v x.1|
          ≤ |v x.1 ^ 2 * (A / (v x.1 ^ 2 + 1))| + |B * v x.1| := abs_sub _ _
        _ ≤ |A| + |B| * ‖v‖ := by
            gcongr; rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (v.norm_apply_le x.1) (abs_nonneg B)
    zero_outside' x hx := by simp [v.zero_of_notMem hx] }

/-- Pointwise evaluation formula for `localKineticMap`. -/
@[simp]
theorem localKineticMap_apply {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (A B : ℝ)
    (v : CZeroOmega Ω) (x : EuclideanSpace ℝ (Fin n)) :
    localKineticMap Ω A B v x = v x ^ 2 * (A / (v x ^ 2 + 1)) - B * v x := rfl

/-- Pointwise derivative multiplier $x \mapsto \frac{2 A V(x)}{(1 + V(x)^2)^2} - B$ (extended by
$0$ outside $\Omega$) representing the Fréchet derivative of `localKineticMap Ω A B` at `V` via
multiplication in $C_{0,\Omega}(\mathbb{R}^n)$. -/
@[expose]
def localKineticDerivMultiplier {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (A B : ℝ)
    (V : CZeroOmega Ω) : CZeroOmega Ω where
  toFun := (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
    fun x ↦ 2 * A * V x / (1 + (V x) ^ 2) ^ 2 - B
  continuousOn' := by
    have hden : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), (1 + (V x) ^ 2) ^ 2 ≠ 0 := by
      intro x _; positivity
    have hcont : ContinuousOn (fun x ↦ 2 * A * V x / (1 + (V x) ^ 2) ^ 2 - B)
        (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      ((continuousOn_const.mul V.continuousOn).div
        ((continuousOn_const.add (V.continuousOn.pow 2)).pow 2) hden).sub continuousOn_const
    exact hcont.congr fun x hx ↦ Set.indicator_of_mem hx _
  bddAbove' := by
    refine ⟨2 * |A| * ‖V‖ + |B|, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [Set.indicator_of_mem x.2]
    have hden : 1 ≤ (1 + (V x.1) ^ 2) ^ 2 := by
      have h1 : 1 ≤ 1 + (V x.1) ^ 2 := by linarith [sq_nonneg (V x.1)]
      nlinarith
    have hdiv : |2 * A * V x.1 / (1 + (V x.1) ^ 2) ^ 2| ≤ 2 * |A| * ‖V‖ := by
      rw [abs_div, abs_of_pos (zero_lt_one.trans_le hden)]
      refine (div_le_self (abs_nonneg _) hden).trans ?_
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (V.norm_apply_le x.1) (by positivity)
    exact (abs_sub _ _).trans (add_le_add hdiv le_rfl)
  zero_outside' x hx := Set.indicator_of_notMem hx _

/-- Pointwise evaluation of `localKineticDerivMultiplier` inside $\Omega$. -/
@[simp]
theorem localKineticDerivMultiplier_apply_mem {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (A B : ℝ) (V : CZeroOmega Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    localKineticDerivMultiplier Ω A B V x = 2 * A * V x / (1 + (V x) ^ 2) ^ 2 - B := by
  simpa [localKineticDerivMultiplier] using
    Set.indicator_of_mem hx fun x ↦ 2 * A * V x / (1 + (V x) ^ 2) ^ 2 - B

/-- Pointwise vanishing of `localKineticDerivMultiplier` outside $\Omega$. -/
@[simp]
theorem localKineticDerivMultiplier_apply_notMem {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (A B : ℝ) (V : CZeroOmega Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    localKineticDerivMultiplier Ω A B V x = 0 := by
  simpa [localKineticDerivMultiplier] using
    Set.indicator_of_notMem hx fun x ↦ 2 * A * V x / (1 + (V x) ^ 2) ^ 2 - B

private noncomputable def cZeroOmegaEquivBCF {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    CZeroOmega Ω ≃ₗᵢ[ℝ] BoundedContinuousFunction ↥(Ω : Set (EuclideanSpace ℝ (Fin n))) ℝ := by
  classical
  refine
    { toFun v := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ v x.1)
        v.continuousOn.domRestrict ‖v‖ fun x ↦ v.norm_apply_le x.1
      map_add' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl
      invFun g :=
        { toFun x := if hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) then g ⟨x, hx⟩ else 0
          continuousOn' := by
            rw [continuousOn_iff_continuous_domRestrict]
            convert g.continuous using 1
            ext ⟨x, hx⟩; exact dite_eq_left hx
          bddAbove' := ⟨‖g‖, by
            rintro _ ⟨x, rfl⟩
            simpa [dite_eq_left x.2] using g.norm_coe_le_norm x⟩
          zero_outside' x hx := dite_eq_right hx }
      left_inv v := by
        ext x; by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
        · exact dite_eq_left hx
        · exact (dite_eq_right hx).trans (v.zero_of_notMem hx).symm
      right_inv g := by ext ⟨x, hx⟩; exact dite_eq_left hx
      norm_map' v := by
        let F : BoundedContinuousFunction ↥(Ω : Set (EuclideanSpace ℝ (Fin n))) ℝ :=
          BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ v x.1)
            v.continuousOn.domRestrict ‖v‖ fun x ↦ v.norm_apply_le x.1
        change ‖F‖ = ‖v‖
        exact le_antisymm
          (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg v)
            fun x ↦ v.norm_apply_le x.1)
          (CZeroOmega.norm_le_iff_mem.2 ⟨norm_nonneg _, fun x hx ↦
            F.norm_coe_le_norm ⟨x, hx⟩⟩) }

private theorem cZeroOmegaEquivBCF_apply {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (v : CZeroOmega Ω) (x : ↥(Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    cZeroOmegaEquivBCF Ω v x = v x.1 := by
  classical
  rfl

private theorem cZeroOmegaEquivBCF_symm_apply_mem {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (g : BoundedContinuousFunction ↥(Ω : Set (EuclideanSpace ℝ (Fin n))) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    (cZeroOmegaEquivBCF Ω).symm g x = g ⟨x, hx⟩ := by
  classical
  change (if hx' : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) then g ⟨x, hx'⟩ else 0) = g ⟨x, hx⟩
  exact dite_eq_left hx

private theorem cZeroOmegaEquivBCF_symm_apply_notMem {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (g : BoundedContinuousFunction ↥(Ω : Set (EuclideanSpace ℝ (Fin n))) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    (cZeroOmegaEquivBCF Ω).symm g x = 0 := by
  classical
  change (if hx' : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) then g ⟨x, hx'⟩ else 0) = 0
  exact dite_eq_right hx

private def invOneAddSqBCF {α : Type*} [TopologicalSpace α]
    (u : BoundedContinuousFunction α ℝ) : BoundedContinuousFunction α ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ((u x) ^ 2 + 1)⁻¹)
    (((u.continuous.pow 2).add continuous_const).inv₀
      fun _ ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one)) 1 fun x ↦ by
      rw [Real.norm_of_nonneg (inv_nonneg.2 (add_nonneg (sq_nonneg _) zero_le_one))]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg (u x)])

@[simp] private theorem invOneAddSqBCF_apply {α : Type*} [TopologicalSpace α]
    (u : BoundedContinuousFunction α ℝ) (x : α) :
    invOneAddSqBCF u x = ((u x) ^ 2 + 1)⁻¹ := rfl

private def unitOneAddSqBCF {α : Type*} [TopologicalSpace α]
    (u : BoundedContinuousFunction α ℝ) : (BoundedContinuousFunction α ℝ)ˣ where
  val := u ^ 2 + 1
  inv := invOneAddSqBCF u
  val_inv := by
    ext x; simp only [FunLike.coe_mul, FunLike.coe_add, FunLike.coe_pow, FunLike.coe_one,
      Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Pi.one_apply, invOneAddSqBCF_apply]
    exact mul_inv_cancel₀ (by positivity)
  inv_val := by
    ext x; simp only [FunLike.coe_mul, FunLike.coe_add, FunLike.coe_pow, FunLike.coe_one,
      Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Pi.one_apply, invOneAddSqBCF_apply]
    exact inv_mul_cancel₀ (by positivity)

private theorem ringInverse_one_add_sq_eq {α : Type*} [TopologicalSpace α]
    (u : BoundedContinuousFunction α ℝ) : Ring.inverse (u ^ 2 + 1) = invOneAddSqBCF u := by
  have hunit : (unitOneAddSqBCF u : BoundedContinuousFunction α ℝ) = u ^ 2 + 1 := rfl
  rw [← hunit, Ring.inverse_unit]; rfl

private theorem norm_ringInverse_one_add_sq_le {α : Type*} [TopologicalSpace α]
    (u : BoundedContinuousFunction α ℝ) : ‖Ring.inverse (u ^ 2 + 1)‖ ≤ 1 := by
  rw [ringInverse_one_add_sq_eq]
  refine BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one fun x ↦ ?_
  rw [Real.norm_of_nonneg (inv_nonneg.2 (add_nonneg (sq_nonneg _) zero_le_one))]
  exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg (u x)])

private def localKineticBCF {α : Type*} [TopologicalSpace α] (A B : ℝ)
    (u : BoundedContinuousFunction α ℝ) : BoundedContinuousFunction α ℝ :=
  BoundedContinuousFunction.const α A - A • Ring.inverse (u ^ 2 + 1) - B • u

private theorem localKineticMap_eq_conj {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (A B : ℝ)
    (v : CZeroOmega Ω) :
    localKineticMap Ω A B v =
      (cZeroOmegaEquivBCF Ω).symm (localKineticBCF A B (cZeroOmegaEquivBCF Ω v)) := by
  ext x
  by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
  · have hinv_x : (Ring.inverse (cZeroOmegaEquivBCF Ω v ^ 2 + 1) :
        BoundedContinuousFunction ↥(Ω : Set (EuclideanSpace ℝ (Fin n))) ℝ) ⟨x, hx⟩ =
        (v x ^ 2 + 1)⁻¹ := by
      rw [ringInverse_one_add_sq_eq, invOneAddSqBCF_apply, cZeroOmegaEquivBCF_apply]
    have h_rhs : (cZeroOmegaEquivBCF Ω).symm (localKineticBCF A B (cZeroOmegaEquivBCF Ω v)) x =
        A - A * (v x ^ 2 + 1)⁻¹ - B * v x := by
      rw [cZeroOmegaEquivBCF_symm_apply_mem Ω _ hx]
      simp only [localKineticBCF, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
        Pi.smul_apply, BoundedContinuousFunction.const_apply, smul_eq_mul, hinv_x,
        cZeroOmegaEquivBCF_apply]
    rw [localKineticMap_apply, h_rhs]; field_simp [show v x ^ 2 + 1 ≠ 0 by positivity]; ring
  · rw [localKineticMap_apply, v.zero_of_notMem hx,
      cZeroOmegaEquivBCF_symm_apply_notMem Ω _ hx]
    ring

private theorem contDiff_localKineticBCF {α : Type*} [TopologicalSpace α] (A B : ℝ) :
    ContDiff ℝ ⊤ (localKineticBCF (α := α) A B) :=
  ((contDiff_const (c := BoundedContinuousFunction.const α A)).sub
    ((((contDiff_id.pow 2).add contDiff_const).inverse
      fun u ↦ (unitOneAddSqBCF u).isUnit).const_smul A)).sub (contDiff_id.const_smul B)

private theorem hasFDerivAt_ringInverse_one_add_sq {α : Type*} [TopologicalSpace α]
    (u : BoundedContinuousFunction α ℝ) :
    HasFDerivAt (fun w : BoundedContinuousFunction α ℝ ↦ Ring.inverse (w ^ 2 + 1))
      (ContinuousLinearMap.mul ℝ (BoundedContinuousFunction α ℝ)
        (-((2 : ℝ) • (u * Ring.inverse (u ^ 2 + 1) ^ 2)))) u := by
  have hsq : HasFDerivAt (fun w : BoundedContinuousFunction α ℝ ↦ w ^ 2 + 1)
      (ContinuousLinearMap.mul ℝ (BoundedContinuousFunction α ℝ) ((2 : ℝ) • u)) u := by
    refine (((hasFDerivAt_id u).mul (hasFDerivAt_id u)).add
      (hasFDerivAt_const (1 : BoundedContinuousFunction α ℝ) u) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [sq])).congr_fderiv ?_
    ext h x
    simp only [add_apply, add_zero, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.mul_apply', FunLike.coe_mul, FunLike.coe_smul, Pi.mul_apply,
      Pi.smul_apply, smul_eq_mul, id_eq]; ring
  refine ((hasFDerivAt_ringInverse (unitOneAddSqBCF u)).comp u hsq).congr_fderiv ?_
  ext h x
  have hunit : (unitOneAddSqBCF u : BoundedContinuousFunction α ℝ) = u ^ 2 + 1 := rfl
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    ContinuousLinearMap.mul_apply', ← Ring.inverse_unit (unitOneAddSqBCF u), hunit,
    FunLike.coe_neg, FunLike.coe_mul, FunLike.coe_smul, FunLike.coe_pow, Pi.neg_apply,
    Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]; ring

private theorem hasFDerivAt_localKineticBCF {α : Type*} [TopologicalSpace α] (A B : ℝ)
    (u : BoundedContinuousFunction α ℝ) :
    HasFDerivAt (localKineticBCF A B)
      (ContinuousLinearMap.mul ℝ (BoundedContinuousFunction α ℝ)
        ((2 * A) • (u * Ring.inverse (u ^ 2 + 1) ^ 2) - B • 1)) u := by
  refine (((hasFDerivAt_const (BoundedContinuousFunction.const α A) u).sub
    ((hasFDerivAt_ringInverse_one_add_sq u).const_smul A)).sub
    ((hasFDerivAt_id u).const_smul B)).congr_fderiv ?_
  ext h x
  simp only [sub_apply, zero_apply, smul_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.id_apply, FunLike.coe_sub, FunLike.coe_mul, FunLike.coe_smul,
    FunLike.coe_neg, FunLike.coe_pow, FunLike.coe_one, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply,
    Pi.neg_apply, Pi.pow_apply, Pi.one_apply, smul_eq_mul]; ring

private theorem norm_iteratedFDeriv_two_localKineticBCF_le {α : Type*} [TopologicalSpace α]
    (A B : ℝ) (u : BoundedContinuousFunction α ℝ) :
    ‖iteratedFDeriv ℝ 2 (localKineticBCF (α := α) A B) u‖ ≤ 2 * |A| * (1 + 4 * ‖u‖ ^ 2) := by
  let q : BoundedContinuousFunction α ℝ → BoundedContinuousFunction α ℝ :=
    fun w ↦ Ring.inverse (w ^ 2 + 1)
  have hq : ∀ w, HasFDerivAt q (ContinuousLinearMap.mul ℝ (BoundedContinuousFunction α ℝ)
      (-((2 : ℝ) • (w * q w ^ 2)))) w := hasFDerivAt_ringInverse_one_add_sq
  have hq2 : HasFDerivAt (fun w : BoundedContinuousFunction α ℝ ↦ q w ^ 2)
      (ContinuousLinearMap.mul ℝ (BoundedContinuousFunction α ℝ)
        (-((4 : ℝ) • (u * q u ^ 3)))) u := by
    refine (((hq u).mul (hq u)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [sq])).congr_fderiv ?_
    ext h x
    simp only [add_apply, smul_apply, ContinuousLinearMap.mul_apply', FunLike.coe_mul,
      FunLike.coe_neg, FunLike.coe_smul, FunLike.coe_pow, Pi.mul_apply, Pi.neg_apply,
      Pi.smul_apply, Pi.pow_apply, smul_eq_mul]; ring
  have huq2 : HasFDerivAt (fun w : BoundedContinuousFunction α ℝ ↦ w * q w ^ 2)
      (ContinuousLinearMap.mul ℝ (BoundedContinuousFunction α ℝ)
        (q u ^ 2 - (4 : ℝ) • (u ^ 2 * q u ^ 3))) u := by
    refine ((hasFDerivAt_id u).mul hq2).congr_fderiv ?_
    ext h x
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.mul_apply',
      FunLike.coe_sub, FunLike.coe_mul, FunLike.coe_neg, FunLike.coe_smul, FunLike.coe_pow,
      Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, id_eq]
    ring
  have h_lin : HasFDerivAt
      (fun w : BoundedContinuousFunction α ℝ ↦ (2 * A) • (w * q w ^ 2) - B • 1)
      (ContinuousLinearMap.mul ℝ (BoundedContinuousFunction α ℝ)
        ((2 * A) • (q u ^ 2 - (4 : ℝ) • (u ^ 2 * q u ^ 3)))) u := by
    refine ((huq2.const_smul (2 * A)).sub
      (hasFDerivAt_const (B • (1 : BoundedContinuousFunction α ℝ)) u)).congr_fderiv ?_
    ext h x
    simp only [smul_apply, ContinuousLinearMap.mul_apply', FunLike.coe_sub,
      FunLike.coe_mul, FunLike.coe_smul, FunLike.coe_pow, Pi.sub_apply, Pi.mul_apply,
      Pi.smul_apply, Pi.pow_apply, smul_eq_mul, sub_zero]; ring
  have h_fderiv : fderiv ℝ (localKineticBCF (α := α) A B) =
      fun w ↦ ContinuousLinearMap.mul ℝ (BoundedContinuousFunction α ℝ)
        ((2 * A) • (w * q w ^ 2) - B • 1) :=
    funext fun w ↦ (hasFDerivAt_localKineticBCF A B w).fderiv
  have h_second : HasFDerivAt (fderiv ℝ (localKineticBCF (α := α) A B))
      ((ContinuousLinearMap.mul ℝ (BoundedContinuousFunction α ℝ)).comp
        (ContinuousLinearMap.mul ℝ (BoundedContinuousFunction α ℝ)
          ((2 * A) • (q u ^ 2 - (4 : ℝ) • (u ^ 2 * q u ^ 3))))) u := by
    rw [h_fderiv]
    exact (ContinuousLinearMap.mul ℝ (BoundedContinuousFunction α ℝ)).hasFDerivAt.comp u h_lin
  rw [show ‖iteratedFDeriv ℝ 2 (localKineticBCF (α := α) A B) u‖ =
      ‖fderiv ℝ (fderiv ℝ (localKineticBCF (α := α) A B)) u‖ by
      rw [← norm_iteratedFDeriv_one (fderiv ℝ (localKineticBCF A B)), norm_iteratedFDeriv_fderiv],
    h_second.fderiv]
  have h_sq_le : ∀ x : BoundedContinuousFunction α ℝ, ‖x ^ 2‖ ≤ ‖x‖ ^ 2 := fun x ↦ by
    rw [sq, sq]; exact norm_mul_le x x
  have hq_norm : ‖q u‖ ≤ 1 := norm_ringInverse_one_add_sq_le u
  have hq2_norm : ‖q u ^ 2‖ ≤ 1 := (h_sq_le (q u)).trans (by nlinarith [norm_nonneg (q u)])
  have hq3_norm : ‖q u ^ 3‖ ≤ 1 := by
    rw [pow_succ]; exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (q u)])
  have hz_norm : ‖(2 * A) • (q u ^ 2 - (4 : ℝ) • (u ^ 2 * q u ^ 3))‖ ≤
      2 * |A| * (1 + 4 * ‖u‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖q u ^ 2 - (4 : ℝ) • (u ^ 2 * q u ^ 3)‖
        ≤ ‖q u ^ 2‖ + ‖(4 : ℝ) • (u ^ 2 * q u ^ 3)‖ := norm_sub_le _ _
      _ ≤ 1 + 4 * ‖u ^ 2 * q u ^ 3‖ := by
          gcongr; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ 1 + 4 * (‖u ^ 2‖ * ‖q u ^ 3‖) := by gcongr; exact norm_mul_le _ _
      _ ≤ 1 + 4 * (‖u‖ ^ 2 * 1) := by gcongr; exact h_sq_le u
      _ = 1 + 4 * ‖u‖ ^ 2 := by ring
  calc ‖(ContinuousLinearMap.mul ℝ (BoundedContinuousFunction α ℝ)).comp
          (ContinuousLinearMap.mul ℝ (BoundedContinuousFunction α ℝ)
            ((2 * A) • (q u ^ 2 - (4 : ℝ) • (u ^ 2 * q u ^ 3))))‖
      ≤ ‖ContinuousLinearMap.mul ℝ (BoundedContinuousFunction α ℝ)‖ *
          ‖ContinuousLinearMap.mul ℝ (BoundedContinuousFunction α ℝ)
            ((2 * A) • (q u ^ 2 - (4 : ℝ) • (u ^ 2 * q u ^ 3)))‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖(2 * A) • (q u ^ 2 - (4 : ℝ) • (u ^ 2 * q u ^ 3))‖ :=
        mul_le_mul (ContinuousLinearMap.opNorm_mul_le ℝ (BoundedContinuousFunction α ℝ))
          (ContinuousLinearMap.opNorm_mul_apply_le ℝ (BoundedContinuousFunction α ℝ) _)
          (norm_nonneg _) zero_le_one
    _ ≤ 2 * |A| * (1 + 4 * ‖u‖ ^ 2) := (one_mul _).le.trans hz_norm

/-- Smoothness (`C^∞`, hence `C^2`) of `localKineticMap`. -/
theorem contDiff_localKineticMap {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (A B : ℝ) :
    ContDiff ℝ 2 (localKineticMap Ω A B) := by
  rw [show localKineticMap Ω A B = (cZeroOmegaEquivBCF Ω).symm ∘ localKineticBCF A B ∘
    cZeroOmegaEquivBCF Ω from funext (localKineticMap_eq_conj Ω A B)]
  exact (cZeroOmegaEquivBCF Ω).symm.contDiff.comp
    (((contDiff_localKineticBCF A B).of_le le_top).comp (cZeroOmegaEquivBCF Ω).contDiff)

/-- Explicit second-derivative norm bound for `localKineticMap`:
$\|D^2 g_{\mathrm{kin}}(v)\| \le 2 |A| (1 + 4 \|v\|^2)$. -/
theorem norm_iteratedFDeriv_two_localKineticMap_le {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (A B : ℝ) (v : CZeroOmega Ω) :
    ‖iteratedFDeriv ℝ 2 (localKineticMap Ω A B) v‖ ≤ 2 * |A| * (1 + 4 * ‖v‖ ^ 2) := by
  rw [show localKineticMap Ω A B = (cZeroOmegaEquivBCF Ω).symm ∘ localKineticBCF A B ∘
      cZeroOmegaEquivBCF Ω from funext (localKineticMap_eq_conj Ω A B),
    (cZeroOmegaEquivBCF Ω).symm.norm_iteratedFDeriv_comp_left _ v 2,
    (cZeroOmegaEquivBCF Ω).norm_iteratedFDeriv_comp_right (localKineticBCF A B) v 2]
  simpa only [(cZeroOmegaEquivBCF Ω).norm_map] using
    norm_iteratedFDeriv_two_localKineticBCF_le A B (cZeroOmegaEquivBCF Ω v)

/-- Explicit Fréchet derivative formula for `localKineticMap`: at any `V` and direction `h`,
`fderiv ℝ (localKineticMap Ω A B) V h` equals pointwise multiplication by
`localKineticDerivMultiplier Ω A B V`. -/
theorem fderiv_localKineticMap_apply {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (A B : ℝ)
    (V h : CZeroOmega Ω) :
    fderiv ℝ (localKineticMap Ω A B) V h = (localKineticDerivMultiplier Ω A B V).mul h := by
  let e := cZeroOmegaEquivBCF Ω
  have hbcf := hasFDerivAt_localKineticBCF A B (e V)
  have h_e₁ := e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := V)
  have h_e₂ := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    (x := localKineticBCF A B (e V))
  have hmap : localKineticMap Ω A B = e.symm ∘ localKineticBCF A B ∘ e :=
    funext (localKineticMap_eq_conj Ω A B)
  have hderiv : fderiv ℝ (localKineticMap Ω A B) V =
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ContinuousLinearMap.mul ℝ
            (BoundedContinuousFunction ↥(Ω : Set (EuclideanSpace ℝ (Fin n))) ℝ)
            ((2 * A) • (e V * Ring.inverse (e V ^ 2 + 1) ^ 2) - B • 1)).comp
          e.toContinuousLinearEquiv.toContinuousLinearMap) := by
    rw [hmap]
    exact ((h_e₂.comp (e V) hbcf).comp V h_e₁).fderiv
  rw [hderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearMap.mul_apply']
  ext x
  by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
  · have hinv_x : (Ring.inverse (e V ^ 2 + 1) :
        BoundedContinuousFunction ↥(Ω : Set (EuclideanSpace ℝ (Fin n))) ℝ) ⟨x, hx⟩ =
        (V x ^ 2 + 1)⁻¹ := by
      rw [ringInverse_one_add_sq_eq, invOneAddSqBCF_apply, cZeroOmegaEquivBCF_apply]
    rw [cZeroOmegaEquivBCF_symm_apply_mem Ω _ hx]
    dsimp only [e] at hinv_x ⊢
    simp only [FunLike.coe_mul, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_pow,
      FunLike.coe_one, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, Pi.one_apply,
      smul_eq_mul, hinv_x, cZeroOmegaEquivBCF_apply, CZeroOmega.mul_apply,
      localKineticDerivMultiplier_apply_mem Ω A B V hx]
    have hden : 1 + V x ^ 2 ≠ 0 := by positivity
    rw [show V x ^ 2 + 1 = 1 + V x ^ 2 by ring]
    field_simp [hden]
  · rw [cZeroOmegaEquivBCF_symm_apply_notMem Ω _ hx, CZeroOmega.mul_apply,
      localKineticDerivMultiplier_apply_notMem Ω A B V hx, zero_mul]

/-- Exact Fréchet derivative of `localKineticMap` at $v_* \mathbf{1}_\Omega$ when
$(v_*, w_*)$ satisfies the uniform steady-state system:
$D g_{\mathrm{kin}}(v_* \mathbf{1}_\Omega) = \frac{B(1 - v_*^2)}{1 + v_*^2} \mathrm{Id}$. -/
theorem fderiv_localKineticMap_constIndicator {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) {A B : ℝ} (hB : 0 < B) (hAB : 2 * B < A) :
    fderiv ℝ (localKineticMap Ω A B) (CZeroOmega.constIndicator Ω (vStar3 A B)) =
      (B * (1 - vStar3 A B ^ 2) / (1 + vStar3 A B ^ 2)) •
        ContinuousLinearMap.id ℝ (CZeroOmega Ω) := by
  let v_star := vStar3 A B
  let e := cZeroOmegaEquivBCF Ω
  let u_star := e (CZeroOmega.constIndicator Ω v_star)
  have hu_eq : u_star = BoundedContinuousFunction.const _ v_star := by
    ext ⟨x, hx⟩
    rw [cZeroOmegaEquivBCF_apply, CZeroOmega.constIndicator_apply_mem Ω v_star hx]
    rfl
  have hbcf : HasFDerivAt (localKineticBCF A B)
      ((B * (1 - v_star ^ 2) / (1 + v_star ^ 2)) • ContinuousLinearMap.id ℝ _) u_star := by
    refine (hasFDerivAt_localKineticBCF A B u_star).congr_fderiv ?_
    ext h ⟨x, hx⟩
    have hinv_x : (Ring.inverse (u_star ^ 2 + 1) :
        BoundedContinuousFunction ↥(Ω : Set (EuclideanSpace ℝ (Fin n))) ℝ) ⟨x, hx⟩ =
        (v_star ^ 2 + 1)⁻¹ := by
      rw [ringInverse_one_add_sq_eq, invOneAddSqBCF_apply, hu_eq,
        BoundedContinuousFunction.const_apply]
    have hss := isConstantSteadyState_vStar3 hB hAB
    have hden : v_star ^ 2 + 1 ≠ 0 := by positivity
    have h1 : wStar3 A B = A / (v_star ^ 2 + 1) := wStar_eq_div hss
    have hA_eq : A = wStar3 A B * (v_star ^ 2 + 1) := by rw [h1, div_mul_cancel₀ _ hden]
    have hscalar : (2 * A * (v_star * (v_star ^ 2 + 1)⁻¹ ^ 2) - B) =
        B * (1 - v_star ^ 2) / (1 + v_star ^ 2) := by
      rw [hA_eq]
      calc 2 * (wStar3 A B * (v_star ^ 2 + 1)) * (v_star * (v_star ^ 2 + 1)⁻¹ ^ 2) - B
          = 2 * (v_star * wStar3 A B) / (v_star ^ 2 + 1) - B := by field_simp [hden]
        _ = 2 * B / (v_star ^ 2 + 1) - B := by rw [vStar3_mul_wStar3 hB hAB]
        _ = B * (1 - v_star ^ 2) / (1 + v_star ^ 2) := by field_simp [hden]; ring
    simp only [ContinuousLinearMap.mul_apply', smul_apply, ContinuousLinearMap.id_apply,
      FunLike.coe_mul, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_pow, FunLike.coe_one,
      Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, Pi.one_apply, smul_eq_mul]
    rw [hinv_x, hu_eq, BoundedContinuousFunction.const_apply]
    dsimp only
    rw [mul_one, hscalar]
  rw [show localKineticMap Ω A B = e.symm ∘ localKineticBCF A B ∘ e from
    funext (localKineticMap_eq_conj Ω A B)]
  have h_e₁ := e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    (x := CZeroOmega.constIndicator Ω v_star)
  have h_e₂ := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    (x := localKineticBCF A B u_star)
  refine (((h_e₂.comp u_star hbcf).comp _ h_e₁).congr_fderiv ?_).fderiv
  ext h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, e.symm_apply_apply]; rfl

private theorem existsUnique_localKinetic_stationary_strict {n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {A B : ℝ} (hB : 0 < B) (hAB : 2 * B < A) :
    ∃ R_star > 0, ∃ D_v > 0, ∃ c > 0,
      (∀ V ∈ Metric.closedBall (CZeroOmega.constIndicator Ω (vStar3 A B)) R_star,
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
          localKineticDerivMultiplier Ω A B V x ≤ -c) ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), vStar3 A B / 2 < V x)) ∧
      (∀ d_v : ℝ, 0 < d_v → d_v < D_v →
        ∃! V : CZeroOmega Ω,
          V ∈ Metric.closedBall (CZeroOmega.constIndicator Ω (vStar3 A B)) R_star ∧
          V ≠ 0 ∧ d_v • dispersalOp hJ Ω hΩb V + localKineticMap Ω A B V = 0) := by
  let v_star := vStar3 A B
  let v_bar : CZeroOmega Ω := CZeroOmega.constIndicator Ω v_star
  have hv_pos : 0 < v_star := zero_lt_one.trans (one_lt_vStar3 hB hAB)
  have hA_pos : 0 < A := by linarith
  let m : ℝ := -(B * (1 - v_star ^ 2) / (1 + v_star ^ 2))
  have hm : 0 < m := neg_pos.2 (kinetic_deriv_vStar3_neg hB hAB)
  let M : ℝ := 2 * A * (1 + 4 * (v_star + 1) ^ 2)
  have hM : 0 < M := by positivity
  let ε : ℝ := min (m / 4) (min (m ^ 2 / (32 * M)) (m * v_star / 16))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have h_disc : 16 * M * ε < m ^ 2 := by
    have h1 : ε ≤ m ^ 2 / (32 * M) := (min_le_right _ _).trans (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_lt <| by
      rw [show 16 * M * (m ^ 2 / (32 * M)) = m ^ 2 / 2 by field_simp [hM.ne']; ring]
      exact half_lt_self (sq_pos_of_pos hm)
  have h_nz : 8 * ε < m * |v_star| := by
    have h1 : ε ≤ m * v_star / 16 := (min_le_right _ _).trans (min_le_right _ _)
    rw [abs_of_pos hv_pos]
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_lt <| by
      linarith [mul_pos hm hv_pos]
  have hf_vbar : ‖localKineticMap Ω A B v_bar‖ ≤ ε := by
    have hzero : localKineticMap Ω A B v_bar = 0 := by
      ext x; by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
      · rw [localKineticMap_apply, CZeroOmega.constIndicator_apply_mem Ω v_star hx,
          CZeroOmega.zero_apply]
        have hss := isConstantSteadyState_vStar3 hB hAB; rw [← wStar_eq_div hss]; exact hss.1
      · rw [localKineticMap_apply, CZeroOmega.constIndicator_apply_notMem Ω v_star hx,
          CZeroOmega.zero_apply]; simp
    rw [hzero, norm_zero]; exact hε.le
  have hfderiv_eq := fderiv_localKineticMap_constIndicator Ω hB hAB
  obtain ⟨h_inv, h_inv_norm⟩ := isInvertible_neg_mulOp_of_le_neg
    (fderiv ℝ (localKineticMap Ω A B) v_bar)
    (fun _ ↦ -m) hm (fun _ _ ↦ le_rfl) fun u x _ ↦ by
      rw [hfderiv_eq, smul_apply, ContinuousLinearMap.id_apply, CZeroOmega.smul_apply]
      dsimp only [m, v_star]; ring
  have h_f2 : ∀ φ ∈ Metric.closedBall (0 : CZeroOmega Ω) (4 * ε / m),
      ‖iteratedFDeriv ℝ 2 (localKineticMap Ω A B) (v_bar + φ)‖ ≤ M := fun φ hφ ↦ by
    have hφ_norm : ‖φ‖ ≤ 4 * ε / m := by simpa [Metric.mem_closedBall, dist_eq_norm] using hφ
    have hε_le : ε ≤ m / 4 := min_le_left _ _
    have hnorm_sum : ‖v_bar + φ‖ ≤ v_star + 1 :=
      (norm_add_le _ _).trans (add_le_add
        ((CZeroOmega.norm_constIndicator_le Ω v_star).trans_eq (abs_of_pos hv_pos))
        (hφ_norm.trans ((div_le_one hm).2 (by linarith))))
    calc ‖iteratedFDeriv ℝ 2 (localKineticMap Ω A B) (v_bar + φ)‖
        ≤ 2 * |A| * (1 + 4 * ‖v_bar + φ‖ ^ 2) :=
          norm_iteratedFDeriv_two_localKineticMap_le Ω A B _
      _ ≤ 2 * A * (1 + 4 * (v_star + 1) ^ 2) := by rw [abs_of_pos hA_pos]; gcongr
      _ = M := rfl
  obtain ⟨D_v, hD_pos, huniq⟩ := stationarySolutionsExist_explicit hJ Ω hΩb hΩne
    (contDiff_localKineticMap Ω A B) hε hm hM h_disc h_nz hf_vbar h_inv h_inv_norm h_f2
  let R_star : ℝ := 4 * ε / m
  have hR_pos : 0 < R_star := div_pos (by positivity) hm
  refine ⟨R_star, hR_pos, D_v, hD_pos, m / 2, half_pos hm, fun V hV ↦ ⟨fun x hx ↦ ?_,
      fun x hx ↦ pos_on_of_mem_closedBall_constIndicator hv_pos hm h_nz hV hx⟩,
    fun d_v hd_v hd_v_lt ↦ huniq hd_v hd_v_lt⟩
  have h1 : ContDiff ℝ 1 (fderiv ℝ (localKineticMap Ω A B)) :=
    (contDiff_localKineticMap Ω A B).fderiv_right (by norm_num)
  have h_fderiv_bound : ∀ W ∈ Metric.closedBall v_bar R_star,
      ‖fderiv ℝ (fderiv ℝ (localKineticMap Ω A B)) W‖ ≤ M := fun W hW ↦ by
    have hW_mem : W - v_bar ∈ Metric.closedBall (0 : CZeroOmega Ω) R_star := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hW
    rw [← norm_iteratedFDeriv_one (fderiv ℝ (localKineticMap Ω A B)), norm_iteratedFDeriv_fderiv]
    simpa only [add_sub_cancel] using h_f2 (W - v_bar) hW_mem
  have hmvt : ‖fderiv ℝ (localKineticMap Ω A B) V - fderiv ℝ (localKineticMap Ω A B) v_bar‖ ≤
      M * ‖V - v_bar‖ :=
    (convex_closedBall v_bar R_star).norm_image_sub_le_of_norm_fderiv_le
      (fun W _ ↦ h1.differentiable (by norm_num) W) h_fderiv_bound
      (Metric.mem_closedBall_self hR_pos.le) hV
  have hV_norm : ‖V - v_bar‖ ≤ R_star := by simpa [Metric.mem_closedBall, dist_eq_norm] using hV
  have h_op_le : ‖fderiv ℝ (localKineticMap Ω A B) V - fderiv ℝ (localKineticMap Ω A B) v_bar‖ ≤
      m / 2 := by
    refine hmvt.trans ((mul_le_mul_of_nonneg_left hV_norm hM.le).trans ?_)
    have hMR : M * R_star = (16 * M * ε) / (4 * m) := by
      dsimp only [R_star]; field_simp [hm.ne']; ring
    rw [hMR]
    calc (16 * M * ε) / (4 * m) ≤ m ^ 2 / (4 * m) :=
          div_le_div_of_nonneg_right h_disc.le (by positivity)
      _ = m / 4 := by field_simp [hm.ne']
      _ ≤ m / 2 := by linarith
  let h₁ : CZeroOmega Ω := CZeroOmega.constIndicator Ω 1
  have hh₁_norm : ‖h₁‖ ≤ 1 := by simpa using CZeroOmega.norm_constIndicator_le Ω 1
  have h_diff_pt :
      |((fderiv ℝ (localKineticMap Ω A B) V - fderiv ℝ (localKineticMap Ω A B) v_bar) h₁) x| ≤
        m / 2 := by
    refine (((fderiv ℝ (localKineticMap Ω A B) V -
      fderiv ℝ (localKineticMap Ω A B) v_bar) h₁).norm_apply_le x).trans ?_
    exact (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul h_op_le hh₁_norm (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have h_eval :
      ((fderiv ℝ (localKineticMap Ω A B) V - fderiv ℝ (localKineticMap Ω A B) v_bar) h₁) x =
        localKineticDerivMultiplier Ω A B V x + m := by
    rw [sub_apply, CZeroOmega.sub_apply, fderiv_localKineticMap_apply,
      CZeroOmega.mul_apply, CZeroOmega.constIndicator_apply_mem Ω 1 hx, mul_one, hfderiv_eq,
      smul_apply, ContinuousLinearMap.id_apply, CZeroOmega.smul_apply,
      CZeroOmega.constIndicator_apply_mem Ω 1 hx, mul_one]
    dsimp only [m, v_star]; ring
  rw [h_eval] at h_diff_pt
  linarith [(abs_le.1 h_diff_pt).2]

/-- General-$n$ perturbative existence and uniqueness of a nontrivial positive stationary solution
for the reduced local-water reaction `localKineticMap` near $v_{*,3} \mathbf{1}_\Omega$ on any
bounded nonempty open domain $\Omega \subset \mathbb{R}^n$ when $B > 0$ and $A > 2 B$, together
with a uniform negative upper bound on `localKineticDerivMultiplier` across the contraction ball. -/
theorem existsUnique_localKinetic_stationary {n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {A B : ℝ} (hB : 0 < B) (hAB : 2 * B < A) :
    ∃ R_star > 0, ∃ D_v > 0, ∃ c > 0,
      (∀ V ∈ Metric.closedBall (CZeroOmega.constIndicator Ω (vStar3 A B)) R_star,
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
          localKineticDerivMultiplier Ω A B V x ≤ -c) ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), vStar3 A B / 2 ≤ V x)) ∧
      (∀ d_v : ℝ, 0 < d_v → d_v < D_v →
        ∃! V : CZeroOmega Ω,
          V ∈ Metric.closedBall (CZeroOmega.constIndicator Ω (vStar3 A B)) R_star ∧
          V ≠ 0 ∧ d_v • dispersalOp hJ Ω hΩb V + localKineticMap Ω A B V = 0) := by
  obtain ⟨R_star, hR_pos, D_v, hD_pos, c, hc_pos, hball, huniq⟩ :=
    existsUnique_localKinetic_stationary_strict hJ hΩb hΩne hB hAB
  exact ⟨R_star, hR_pos, D_v, hD_pos, c, hc_pos,
    fun V hV ↦ ⟨(hball V hV).1, fun x hx ↦ ((hball V hV).2 x hx).le⟩, huniq⟩

/-- Concrete 1D non-vacuity witness on $\Omega = (-L, L)$ (`intervalHalfWidthDomain L`),
dispersal kernel $J_1$ (`kernelJ1`), and upper nontrivial steady state $v_{*,3}$ (`vStar3 A B`)
when $L > 0$, $B > 0$, and $A > 2 B$. Derived from the general-$n$ local-kinetic existence theorem,
yielding a unique positive nontrivial stationary solution $V \in C_{0,(-L,L)}(\mathbb{R})$ near
$v_{*,3} \mathbf{1}_{(-L,L)}$ for all sufficiently small $d_v > 0$. -/
theorem existsUnique_localKinetic_stationary_1D {L A B : ℝ}
    (hL : 0 < L) (hB : 0 < B) (hAB : 2 * B < A) :
    ∃ R_star > 0, ∃ D_v > 0, ∀ {d_v : ℝ}, 0 < d_v → d_v < D_v →
      ∃! V : CZeroOmega (intervalHalfWidthDomain L),
        V ∈ Metric.closedBall
          (CZeroOmega.constIndicator (intervalHalfWidthDomain L) (vStar3 A B)) R_star ∧
        V ≠ 0 ∧
        (∀ x ∈ (intervalHalfWidthDomain L : Set (EuclideanSpace ℝ (Fin 1))),
          vStar3 A B / 2 < V x) ∧
        d_v • dispersalOp isKlausmeierKernel_kernelJ1 (intervalHalfWidthDomain L)
          (isBounded_intervalHalfWidthDomain L) V +
          localKineticMap (intervalHalfWidthDomain L) A B V = 0 := by
  obtain ⟨R_star, hR_pos, D_v, hD_pos, _, _, hball, huniq⟩ :=
    existsUnique_localKinetic_stationary_strict isKlausmeierKernel_kernelJ1
      (isBounded_intervalHalfWidthDomain L) (nonempty_intervalHalfWidthDomain hL) hB hAB
  refine ⟨R_star, hR_pos, D_v, hD_pos, fun {d_v} hd_v hd_v_lt ↦ ?_⟩
  obtain ⟨V, ⟨hV_mem, hV_ne, hV_sol⟩, hV_uniq⟩ := huniq d_v hd_v hd_v_lt
  exact ⟨V, ⟨hV_mem, hV_ne, (hball V hV_mem).2, hV_sol⟩,
    fun V' ⟨hV'_mem, hV'_ne, _, hV'_sol⟩ ↦ hV_uniq V' ⟨hV'_mem, hV'_ne, hV'_sol⟩⟩

end ConcreteWitness1D

end Papers.arxiv_2601_06681

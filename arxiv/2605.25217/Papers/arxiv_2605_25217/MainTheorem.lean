module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, "Backstepping
   Control of First-Order Hyperbolic Equations in Arbitrary Dimensions with Non-Trapping
   Characteristics", arXiv:2605.25217 (v3), https://arxiv.org/abs/2605.25217. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25217.Characteristics
public import Papers.arxiv_2605_25217.CharacteristicReduction
public import Papers.arxiv_2605_25217.BacksteppingControl
public import PaperLib.Analysis.PDE.BacksteppingKernel.WellPosedness

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed-Loop Stabilization, Uniqueness, and Well-Posedness (Section 4, Theorem 2)

This module formalizes Theorem 2 of Section 4 of Belhadjoudja
(`arXiv:2605.25217v3`):
1. `Papers.arxiv_2605_25217.theorem_2_stabilization_and_uniqueness`: under mere coefficient
   continuity along characteristics (`ContinuityAlongCharacteristics`, Assumption 4),
   any characteristic solution under the backstepping feedback law `backsteppingFeedbackLaw` is
   unique on $(\bar{\Omega} \setminus \Gamma^o) \times [0, +\infty)$ and vanishes identically for
   all $t \ge T_{\max}$.
2. `Papers.arxiv_2605_25217.theorem_2_main`: under leafwise $C^1$ coefficients along
   characteristics (`C1CoefficientsAlongCharacteristics`) and first-order compatible initial data
   (`CompatibleInitialData`), the closed-loop hyperbolic system admits a unique characteristic
   solution starting from $v_o$, and this solution vanishes identically for all $t \ge T_{\max}$.

## Main declarations

* `Papers.arxiv_2605_25217.leafAbsorbedInitialData`
* `Papers.arxiv_2605_25217.CompatibleInitialData`
* `Papers.arxiv_2605_25217.CompatibleInitialData.initialDataRegularAlongCharacteristics`
* `Papers.arxiv_2605_25217.CompatibleInitialData.isBacksteppingCompatibleInit`
* `Papers.arxiv_2605_25217.compatibleInitialData_zero`
* `Papers.arxiv_2605_25217.compatibleInitialData_zeroCoeffs_quadratic`
* `Papers.arxiv_2605_25217.theorem_2_stabilization_and_uniqueness`
* `Papers.arxiv_2605_25217.theorem_2_main`

## Source correspondence

* `Paper_1.tex` (`arXiv:2605.25217v3`):
  - Section 4, Theorem 2 (lines 845–854): `leafAbsorbedInitialData`,
    `CompatibleInitialData`, `theorem_2_stabilization_and_uniqueness`, `theorem_2_main`.

## Formalization Notes

* In `Paper_1.tex`, Theorem 2 (`thm_main`, line 850) asserts characteristic solvability under
  only zero-order boundary compatibility $v_o(z) = U(v_o, z)$ on $\Gamma^+$ and leafwise
  $C([0, T(\rho)]) \cap C^1(0, T(\rho))$ initial regularity, omitting the first-order
  compatibility condition $(\mathcal{T}_{k(\cdot,\cdot;\rho)} w_0(\cdot; \rho))'(1^-) = 0$ and
  leafwise $C^1([0, T(\rho)])$ endpoint regularity (as well as leafwise $C^1$ regularity of the
  coefficients/velocity along characteristics for kernel differentiability on lines 785–786). Both
  missing conditions are recorded in `README.md#formalization-notes` with explicit
  counterexamples in `Papers/arxiv_2605_25217/UnitDiskExample.lean`
  (`compat_erratum_unitInterval` and `coeff_c1_erratum`), and `theorem_2_main` formalizes the
  repaired statement under `C1CoefficientsAlongCharacteristics` and `CompatibleInitialData`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace NNReal Real

namespace Papers.arxiv_2605_25217

section Helpers

private lemma outflowBoundary_mem_closure_sub_tangential {n : ℕ} (D : NonTrappingDomain n)
    {ρ : EuclideanSpace ℝ (Fin n)} (hρ : ρ ∈ outflowBoundary D.Ω D.a) :
    ρ ∈ closure D.Ω \ tangentialBoundary D.Ω D.a :=
  ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp hρ).1,
    Set.disjoint_left.mp (outflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hρ⟩

private lemma transitTime_pos_of_outflow {n : ℕ} (D : NonTrappingDomain n)
    {ρ : EuclideanSpace ℝ (Fin n)} (hρ : ρ ∈ outflowBoundary D.Ω D.a) :
    0 < transitTime D.Ω D.a ρ :=
  transitTime_pos D (outflowBoundary_mem_closure_sub_tangential D hρ)

private lemma mapsTo_mul_Icc {T : ℝ} (hT : 0 < T) :
    Set.MapsTo (fun s : ℝ ↦ T * s) (Set.Icc 0 1) (Set.Icc 0 T) := fun _ hs ↦
  ⟨mul_nonneg hT.le hs.1, by simpa using mul_le_mul_of_nonneg_left hs.2 hT.le⟩

private lemma mapsTo_div_Icc {T : ℝ} (hT : 0 < T) :
    Set.MapsTo (fun σ : ℝ ↦ σ / T) (Set.Icc 0 T) (Set.Icc 0 1) := fun _ hσ ↦
  ⟨div_nonneg hσ.1 hT.le, (div_le_one hT).mpr hσ.2⟩

private lemma exp_neg_mul_exp (x : ℝ) : Real.exp (-x) * Real.exp x = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma exp_mul_exp_neg (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma hasDerivWithinAt_integral_Icc {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 1)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x ↦ ∫ ξ in (0 : ℝ)..x, h ξ) (h s) (Set.Icc 0 1) s := by
  let he : ℝ → ℝ := fun x ↦ h (projIcc 0 1 zero_le_one x)
  have hhe : Continuous he :=
    hh.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one)))
      fun x ↦ (projIcc 0 1 zero_le_one x).2
  have hd : HasDerivAt (fun x ↦ ∫ ξ in (0 : ℝ)..x, he ξ) (he s) s :=
    intervalIntegral.integral_hasDerivAt_right (hhe.intervalIntegrable 0 s)
      hhe.aestronglyMeasurable.stronglyMeasurableAtFilter hhe.continuousAt
  refine ((by simpa [he, projIcc_of_mem zero_le_one hs] using hd.hasDerivWithinAt :
    HasDerivWithinAt (fun x ↦ ∫ ξ in (0 : ℝ)..x, he ξ) (h s) (Set.Icc 0 1) s)).congr
    (fun x hx ↦ intervalIntegral.integral_congr fun ξ hξ ↦ by
      rw [Set.uIcc_of_le hx.1] at hξ
      simp [he, projIcc_of_mem zero_le_one ⟨hξ.1, hξ.2.trans hx.2⟩])
    (intervalIntegral.integral_congr fun ξ hξ ↦ by
      rw [Set.uIcc_of_le hs.1] at hξ
      simp [he, projIcc_of_mem zero_le_one ⟨hξ.1, hξ.2.trans hs.2⟩])

private lemma contDiffOn_integral_Icc {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Set.Icc 0 1)) :
    ContDiffOn ℝ 1 (fun s ↦ ∫ ξ in (0 : ℝ)..s, h ξ) (Set.Icc 0 1) := by
  refine contDiffOn_succ_of_fderivWithin (n := 0)
    (fun s hs ↦ (hasDerivWithinAt_integral_Icc hh.continuousOn hs).differentiableWithinAt)
    (by simp) ?_
  rw [contDiffOn_zero]
  have heq : Set.EqOn (fderivWithin ℝ (fun s ↦ ∫ ξ in (0 : ℝ)..s, h ξ) (Set.Icc 0 1))
      (fun s ↦ h s • ContinuousLinearMap.id ℝ ℝ) (Set.Icc 0 1) := fun s hs ↦ by
    rw [(hasDerivWithinAt_integral_Icc hh.continuousOn hs).hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)]
    ext; simp
  exact (hh.continuousOn.smul continuousOn_const).congr fun s hs ↦ heq hs

private lemma backsteppingFeedbackLaw_leaf_eq_exp_mul {n : ℕ} (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ)
    {ρ : EuclideanSpace ℝ (Fin n)} (hρ : ρ ∈ outflowBoundary D.Ω D.a) :
    backsteppingFeedbackLaw D lam g f v (charFlow D.a (transitTime D.Ω D.a ρ) ρ) =
      Real.exp (-reactionExponent D lam 1 ρ) *
        ∫ ybar in (0 : ℝ)..1,
          leafBacksteppingKernel D lam g f ρ (1, ybar) *
            (Real.exp (reactionExponent D lam ybar ρ) *
              v (charFlow D.a (transitTime D.Ω D.a ρ * ybar) ρ)) := by
  set T : ℝ := transitTime D.Ω D.a ρ
  have hT : 0 < T := transitTime_pos_of_outflow D hρ
  rw [backsteppingFeedbackLaw_def, recirculationPoint_charFlow D hρ ⟨hT.le, le_rfl⟩]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun σ ↦ charFeedbackGain D lam g f σ ρ * v (charFlow D.a σ ρ)) hT.ne' (a := 0) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  have hgain_int :
      (∫ σ in (0 : ℝ)..T, charFeedbackGain D lam g f σ ρ * v (charFlow D.a σ ρ)) =
      T * ∫ ybar in (0 : ℝ)..1,
        charFeedbackGain D lam g f (T * ybar) ρ * v (charFlow D.a (T * ybar) ρ) := by
    rw [hsub]; field_simp [hT.ne']
  rw [hgain_int, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ybar _ ↦ ?_
  simp only [charFeedbackGain_def, T]
  rw [mul_div_cancel_left₀ _ hT.ne']
  have hexp_eq :
      Real.exp (reactionExponent D lam ybar ρ - reactionExponent D lam 1 ρ) =
      Real.exp (-reactionExponent D lam 1 ρ) * Real.exp (reactionExponent D lam ybar ρ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hTT : T * (1 / T) = 1 := by field_simp [hT.ne']
  calc T * ((1 / T) * leafBacksteppingKernel D lam g f ρ (1, ybar) *
            Real.exp (reactionExponent D lam ybar ρ - reactionExponent D lam 1 ρ) *
            v (charFlow D.a (T * ybar) ρ))
      = (T * (1 / T)) * leafBacksteppingKernel D lam g f ρ (1, ybar) *
          (Real.exp (-reactionExponent D lam 1 ρ) * Real.exp (reactionExponent D lam ybar ρ)) *
          v (charFlow D.a (T * ybar) ρ) := by rw [hexp_eq]; ring
    _ = Real.exp (-reactionExponent D lam 1 ρ) *
          (leafBacksteppingKernel D lam g f ρ (1, ybar) *
            (Real.exp (reactionExponent D lam ybar ρ) * v (charFlow D.a (T * ybar) ρ))) := by
        rw [hTT]; ring

private lemma leafBacksteppingKernel_eq {n : ℕ} (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin n)) :
    leafBacksteppingKernel D lam g f ρ =
      BacksteppingKernel.backsteppingKernel
        (fun s ↦ absorbedG D lam g s ρ)
        (fun s y ↦ absorbedF D lam f s ρ y) :=
  funext fun p ↦ leafBacksteppingKernel_def D lam g f ρ p

end Helpers

/-! ### Main Stabilization and Well-Posedness Theorems (Theorem 2, Theorem 2) -/

section Theorem2

variable {n : ℕ}

/-- The leafwise absorbed initial datum
$w_0(\bar{\sigma}; \rho) = e^{\Lambda(\bar{\sigma}, \rho)}\,v_o(\phi(T(\rho)\bar{\sigma}; \rho))$
on $[0, 1]$. -/
@[nolint defsWithUnderscore]
def leafAbsorbedInitialData (D : NonTrappingDomain n) (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : EuclideanSpace ℝ (Fin n)) (σbar : ℝ) : ℝ :=
  Real.exp (reactionExponent D lam σbar ρ) *
    v₀ (charFlow D.a (transitTime D.Ω D.a ρ * σbar) ρ)

/-- Definitional unfolding of `leafAbsorbedInitialData`. -/
theorem leafAbsorbedInitialData_def (D : NonTrappingDomain n) (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : EuclideanSpace ℝ (Fin n)) (σbar : ℝ) :
    leafAbsorbedInitialData D lam v₀ ρ σbar =
      Real.exp (reactionExponent D lam σbar ρ) *
        v₀ (charFlow D.a (transitTime D.Ω D.a ρ * σbar) ρ) := by
  rw [leafAbsorbedInitialData]

/-- Compatibility and leafwise $C^1$ regularity of the initial datum $v_o$ for classical
closed-loop solvability under the backstepping feedback law `backsteppingFeedbackLaw`: along every
characteristic leaf $\rho \in \Gamma^-$, $\sigma \mapsto v_o(\phi(\sigma; \rho))$ belongs to
$C^1([0, T(\rho)])$ and verifies both the zero-order boundary compatibility
$v_o(\phi(T(\rho); \rho)) = U(v_o, \phi(T(\rho); \rho))$ on $\Gamma^+$ and the first-order
target derivative compatibility $(\mathcal{T}_{k(\cdot,\cdot;\rho)} w_0(\cdot; \rho))'(1^-) = 0$.
-/
@[nolint defsWithUnderscore]
def CompatibleInitialData (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ ρ ∈ outflowBoundary D.Ω D.a,
    ContDiffOn ℝ 1 (fun σ : ℝ ↦ v₀ (charFlow D.a σ ρ))
      (Set.Icc 0 (transitTime D.Ω D.a ρ)) ∧
    v₀ (charFlow D.a (transitTime D.Ω D.a ρ) ρ) =
      backsteppingFeedbackLaw D lam g f v₀ (charFlow D.a (transitTime D.Ω D.a ρ) ρ) ∧
    derivWithin
      (fun σbar : ℝ ↦ leafAbsorbedInitialData D lam v₀ ρ σbar -
        ∫ ybar in (0 : ℝ)..σbar,
          leafBacksteppingKernel D lam g f ρ (σbar, ybar) *
            leafAbsorbedInitialData D lam v₀ ρ ybar)
      (Set.Icc 0 1) 1 = 0

/-- Definitional unfolding of `CompatibleInitialData`. -/
theorem compatibleInitialData_def (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin n) → ℝ) :
    CompatibleInitialData D lam g f v₀ =
      (∀ ρ ∈ outflowBoundary D.Ω D.a,
        ContDiffOn ℝ 1 (fun σ : ℝ ↦ v₀ (charFlow D.a σ ρ))
          (Set.Icc 0 (transitTime D.Ω D.a ρ)) ∧
        v₀ (charFlow D.a (transitTime D.Ω D.a ρ) ρ) =
          backsteppingFeedbackLaw D lam g f v₀ (charFlow D.a (transitTime D.Ω D.a ρ) ρ) ∧
        derivWithin
          (fun σbar : ℝ ↦ leafAbsorbedInitialData D lam v₀ ρ σbar -
            ∫ ybar in (0 : ℝ)..σbar,
              leafBacksteppingKernel D lam g f ρ (σbar, ybar) *
                leafAbsorbedInitialData D lam v₀ ρ ybar)
          (Set.Icc 0 1) 1 = 0) := by
  rw [CompatibleInitialData]

/-- Compatible initial data automatically satisfy `InitialDataRegularAlongCharacteristics`. -/
theorem CompatibleInitialData.initialDataRegularAlongCharacteristics {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv₀ : CompatibleInitialData D lam g f v₀) :
    InitialDataRegularAlongCharacteristics D v₀ := by
  rw [initialDataRegularAlongCharacteristics_def]
  intro ρ hρ
  exact ⟨(hv₀ ρ hρ).1.continuousOn, (hv₀ ρ hρ).1.mono Set.Ioo_subset_Icc_self⟩

/-- Under `C1CoefficientsAlongCharacteristics`, `CompatibleInitialData` implies leafwise
`BacksteppingKernel.IsBacksteppingCompatibleInit` on every leaf $\rho \in \Gamma^-$. -/
theorem CompatibleInitialData.isBacksteppingCompatibleInit {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeff : C1CoefficientsAlongCharacteristics D lam g f)
    (hv₀ : CompatibleInitialData D lam g f v₀)
    {ρ : EuclideanSpace ℝ (Fin n)} (hρ : ρ ∈ outflowBoundary D.Ω D.a) :
    BacksteppingKernel.IsBacksteppingCompatibleInit
      (fun s ↦ absorbedG D lam g s ρ)
      (fun s y ↦ absorbedF D lam f s ρ y)
      (leafAbsorbedInitialData D lam v₀ ρ) := by
  set T : ℝ := transitTime D.Ω D.a ρ
  have hT : 0 < T := transitTime_pos_of_outflow D hρ
  obtain ⟨hv₀_c1, hv₀_bc0, hv₀_bc1⟩ := hv₀ ρ hρ
  rw [c1CoefficientsAlongCharacteristics_def] at hcoeff
  obtain ⟨hlam, _, _, _⟩ := hcoeff ρ hρ
  rw [← transitTime_eq_entryTime_of_mem_outflowBoundary D hρ] at hlam
  have hscale := mapsTo_mul_Icc hT
  have hlam_bar : ContDiffOn ℝ 1 (fun s ↦ rescaledLambda D lam s ρ) (Set.Icc 0 1) :=
    (contDiffOn_const.mul (hlam.comp (contDiff_const.mul contDiff_id).contDiffOn hscale)).congr
      fun s _ ↦ by simp only [rescaledLambda_def, transformedLambda_def, T]; rfl
  have hΛ : ContDiffOn ℝ 1 (fun s ↦ reactionExponent D lam s ρ) (Set.Icc 0 1) :=
    (contDiffOn_integral_Icc hlam_bar).congr fun s _ ↦ reactionExponent_def D lam s ρ
  rw [leafBacksteppingKernel_eq] at hv₀_bc1
  refine ⟨?_, ?_, hv₀_bc1⟩
  · exact (hΛ.exp.mul (hv₀_c1.comp (contDiff_const.mul contDiff_id).contDiffOn hscale)).congr
      fun _ _ ↦ rfl
  · rw [backsteppingFeedbackLaw_leaf_eq_exp_mul D lam g f v₀ hρ] at hv₀_bc0
    rw [leafAbsorbedInitialData_def, mul_one, ← leafBacksteppingKernel_eq]
    change Real.exp (reactionExponent D lam 1 ρ) * v₀ (charFlow D.a T ρ) =
      ∫ ybar in (0 : ℝ)..1,
        leafBacksteppingKernel D lam g f ρ (1, ybar) *
          leafAbsorbedInitialData D lam v₀ ρ ybar
    rw [hv₀_bc0, ← mul_assoc, exp_mul_exp_neg, one_mul]; rfl

/-- The zero initial datum satisfies `CompatibleInitialData` for arbitrary coefficients. -/
theorem compatibleInitialData_zero (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    CompatibleInitialData D lam g f (fun _ ↦ 0) := by
  intro ρ _
  exact ⟨contDiffOn_const, by simp [backsteppingFeedbackLaw_def],
    by simp [leafAbsorbedInitialData_def]⟩

/-- Non-vacuity witness for `CompatibleInitialData`: on any non-trapping domain $D$ with zero
interior couplings $(\lambda, g, f) = (0, 0, 0)$, the non-trivial profile
$v_o(x) = (1 - \sigma(x) / T(\rho(x)))^2$ satisfies `CompatibleInitialData` and takes the value
$1 \ne 0$ along the outflow boundary $\Gamma^-$. -/
theorem compatibleInitialData_zeroCoeffs_quadratic (D : NonTrappingDomain n) :
    CompatibleInitialData D 0 0 0
      (fun x ↦ (1 - timeToExit D.Ω D.a x /
        transitTime D.Ω D.a (recirculationPoint D.Ω D.a x)) ^ 2) ∧
    ∀ ρ ∈ outflowBoundary D.Ω D.a,
      (1 - timeToExit D.Ω D.a ρ /
        transitTime D.Ω D.a (recirculationPoint D.Ω D.a ρ)) ^ 2 = 1 := by
  let v₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (1 - timeToExit D.Ω D.a x / transitTime D.Ω D.a (recirculationPoint D.Ω D.a x)) ^ 2
  have hleaf : ∀ ρ ∈ outflowBoundary D.Ω D.a,
      Set.EqOn (fun σ : ℝ ↦ v₀ (charFlow D.a σ ρ))
        (fun σ : ℝ ↦ (1 - σ / transitTime D.Ω D.a ρ) ^ 2)
        (Set.Icc 0 (transitTime D.Ω D.a ρ)) := by
    intro ρ hρ σ hσ; dsimp [v₀]
    rw [timeToExit_charFlow D hρ hσ, recirculationPoint_charFlow D hρ hσ]
  have hlam0 : ∀ s ρ, rescaledLambda D 0 s ρ = 0 := fun s ρ ↦ by
    simp [rescaledLambda_def, transformedLambda_def]
  have hΛ0 : ∀ s ρ, reactionExponent D 0 s ρ = 0 := fun s ρ ↦ by
    simp [reactionExponent_def, hlam0]
  have habsG0 : absorbedG D 0 0 = fun _ _ ↦ 0 := by
    ext s ρ; simp [absorbedG_def, rescaledG_def, transformedG_def]
  have habsF0 : absorbedF D 0 0 = fun _ _ _ ↦ 0 := by
    ext s ρ y; simp [absorbedF_def, rescaledF_def, transformedF_def]
  have hk0 : ∀ ρ p, leafBacksteppingKernel D 0 0 0 ρ p = 0 := fun ρ p ↦ by
    rw [leafBacksteppingKernel_def, habsG0, habsF0]
    exact BacksteppingKernel.backsteppingKernel_zero_zero p
  refine ⟨fun ρ hρ ↦ ?_, fun ρ hρ ↦ ?_⟩
  · set T : ℝ := transitTime D.Ω D.a ρ
    have hT : 0 < T := transitTime_pos_of_outflow D hρ
    refine ⟨?_, ?_, ?_⟩
    · exact ((contDiff_const.sub (contDiff_id.div_const T)).pow 2).contDiffOn.congr
        fun σ hσ ↦ hleaf ρ hρ hσ
    · have hleaf_T : v₀ (charFlow D.a T ρ) = (1 - T / T) ^ 2 := hleaf ρ hρ ⟨hT.le, le_rfl⟩
      change v₀ (charFlow D.a T ρ) = backsteppingFeedbackLaw D 0 0 0 v₀ (charFlow D.a T ρ)
      rw [hleaf_T, div_self hT.ne', sub_self, sq, zero_mul]
      simp [backsteppingFeedbackLaw_def, charFeedbackGain_def, hk0]
    · have hfn : Set.EqOn
          (fun σbar : ℝ ↦ leafAbsorbedInitialData D 0 v₀ ρ σbar -
            ∫ ybar in (0 : ℝ)..σbar,
              leafBacksteppingKernel D 0 0 0 ρ (σbar, ybar) *
                leafAbsorbedInitialData D 0 v₀ ρ ybar)
          (fun σbar : ℝ ↦ (1 - σbar) ^ 2) (Set.Icc 0 1) := by
        intro σbar hσbar
        have hleaf_pt : v₀ (charFlow D.a (T * σbar) ρ) = (1 - (T * σbar) / T) ^ 2 :=
          hleaf ρ hρ (mapsTo_mul_Icc hT hσbar)
        simp only [hk0, zero_mul, intervalIntegral.integral_zero, sub_zero,
          leafAbsorbedInitialData_def, hΛ0, Real.exp_zero, one_mul]
        change v₀ (charFlow D.a (T * σbar) ρ) = (1 - σbar) ^ 2
        rw [hleaf_pt, mul_div_cancel_left₀ _ hT.ne']
      have hd : HasDerivAt (fun σbar : ℝ ↦ (1 - σbar) ^ 2) (-2 * (1 - (1 : ℝ))) 1 := by
        have h1 : HasDerivAt (fun σbar : ℝ ↦ 1 - σbar) (-1) 1 := by
          simpa using (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (1 : ℝ))
        simpa [mul_comm] using (h1.fun_pow 2).congr_deriv (by ring)
      rw [derivWithin_congr hfn (hfn ⟨zero_le_one, le_rfl⟩),
        hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)]
      ring
  · rw [timeToExit_eq_zero_of_mem_outflowBoundary D hρ, zero_div, sub_zero, one_pow]

/-- **Theorem 2 (Finite-time stabilization and uniqueness under Assumption 4, Theorem 2)**:
for any non-trapping domain $D$ and coefficients $(\lambda, g, f)$ continuous along
characteristics (`ContinuityAlongCharacteristics`), and any initial datum $v_o$, any
characteristic solution $v$ under the backstepping feedback law `backsteppingFeedbackLaw` is
unique on $(\bar{\Omega} \setminus \Gamma^o) \times [0, +\infty)$ and satisfies
$v(x, t) = 0$ for all $x \in \bar{\Omega} \setminus \Gamma^o$ and all $t \ge T_{\max}$. -/
theorem theorem_2_stabilization_and_uniqueness {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeff : ContinuityAlongCharacteristics D lam g f)
    {v₀ : EuclideanSpace ℝ (Fin n) → ℝ} :
    (∀ {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
      IsCharacteristicSolution D lam g f (backsteppingFeedbackLaw D lam g f) v₀ v₁ →
      IsCharacteristicSolution D lam g f (backsteppingFeedbackLaw D lam g f) v₀ v₂ →
      ∀ x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a, ∀ t ∈ Set.Ici (0 : ℝ),
        v₁ x t = v₂ x t) ∧
    (∀ {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
      IsCharacteristicSolution D lam g f (backsteppingFeedbackLaw D lam g f) v₀ v →
      ∀ x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a, ∀ t ≥ maxTransitTime D,
        v x t = 0) := by
  have hleaf_sol : ∀ {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
      SatisfiesReducedSystem D lam g f (backsteppingFeedbackLaw D lam g f) v₀ u →
      ∀ ρ ∈ outflowBoundary D.Ω D.a,
        BacksteppingKernel.IsNormalizedHyperbolicSol
          (fun s ↦ absorbedG D lam g s ρ)
          (fun s y ↦ absorbedF D lam f s ρ y)
          (leafAbsorbedInitialData D lam v₀ ρ)
          (BacksteppingKernel.backsteppingFeedbackBdry
            (BacksteppingKernel.backsteppingKernel
              (fun s ↦ absorbedG D lam g s ρ)
              (fun s y ↦ absorbedF D lam f s ρ y))
            (fun s τ ↦ absorbedCharState D lam u s ρ τ))
          (fun σbar tbar ↦ absorbedCharState D lam u σbar ρ tbar) := by
    intro u hu ρ hρ
    set T : ℝ := transitTime D.Ω D.a ρ
    have hT : 0 < T := transitTime_pos_of_outflow D hρ
    have hraw := isNormalizedHyperbolicSol_absorbedCharState hcoeff hu hρ
    refine ⟨hraw.1, hraw.2.1, hraw.2.2.1, ?_, hraw.2.2.2.2⟩
    intro tbar htbar
    have hbc_phys := hu.bc ρ hρ (T * tbar) (mul_nonneg hT.le (Set.mem_Ici.mp htbar))
    have hiff := (backsteppingFeedbackLaw_iff_normalizedFeedback (lam := lam) (g := g)
      (f := f) (u := u) hρ (T * tbar)).mp hbc_phys
    rw [leafBacksteppingKernel_eq] at hiff
    rwa [mul_div_cancel_left₀ _ hT.ne'] at hiff
  refine ⟨?_, ?_⟩
  · intro v₁ v₂ hv₁ hv₂ x hx t ht
    obtain ⟨u₁, hvu₁, hu₁⟩ := hv₁.exists_charState
    obtain ⟨u₂, hvu₂, hu₂⟩ := hv₂.exists_charState
    set ρ : EuclideanSpace ℝ (Fin n) := recirculationPoint D.Ω D.a x
    set σ : ℝ := timeToExit D.Ω D.a x
    have hρ : ρ ∈ outflowBoundary D.Ω D.a := recirculationPoint_mem_outflowBoundary D hx
    have hσ : σ ∈ Set.Icc 0 (transitTime D.Ω D.a ρ) := timeToExit_mem_Icc D hx
    set T : ℝ := transitTime D.Ω D.a ρ
    have hT : 0 < T := transitTime_pos_of_outflow D hρ
    obtain ⟨hG, hF⟩ := continuousOn_absorbedCoeffs hcoeff hρ
    have heq_w := BacksteppingKernel.isNormalizedHyperbolicSol_eqOn_of_eqOn hG hF
      (hleaf_sol hu₁ ρ hρ) (hleaf_sol hu₂ ρ hρ) (fun _ _ ↦ rfl)
    have hmem : (σ / T, t / T) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ) :=
      ⟨mapsTo_div_Icc hT hσ, Set.mem_Ici.mpr (div_nonneg (Set.mem_Ici.mp ht) hT.le)⟩
    have hw_eq := heq_w hmem
    simp only [Function.uncurry, absorbedCharState_def, normalizedCharState_def, T] at hw_eq
    rw [mul_div_cancel₀ _ hT.ne', mul_div_cancel₀ _ hT.ne'] at hw_eq
    rw [hvu₁ x hx t ht, hvu₂ x hx t ht, charRecoveredState_of_mem D u₁ hx t,
      charRecoveredState_of_mem D u₂ hx t]
    exact mul_left_cancel₀ (Real.exp_ne_zero _) hw_eq
  · intro v hv x hx t ht
    obtain ⟨u, hvu, hu⟩ := hv.exists_charState
    set ρ : EuclideanSpace ℝ (Fin n) := recirculationPoint D.Ω D.a x
    set σ : ℝ := timeToExit D.Ω D.a x
    have hρ : ρ ∈ outflowBoundary D.Ω D.a := recirculationPoint_mem_outflowBoundary D hx
    have hσ : σ ∈ Set.Icc 0 (transitTime D.Ω D.a ρ) := timeToExit_mem_Icc D hx
    set T : ℝ := transitTime D.Ω D.a ρ
    have hT : 0 < T := transitTime_pos_of_outflow D hρ
    have hT_le : T ≤ maxTransitTime D :=
      transitTime_le_maxTransitTime D (outflowBoundary_mem_closure_sub_tangential D hρ)
    obtain ⟨hG, hF⟩ := continuousOn_absorbedCoeffs hcoeff hρ
    have hw0 := BacksteppingKernel.finiteTimeStabilization_of_isNormalizedHyperbolicSol
      hG hF (hleaf_sol hu ρ hρ) (mapsTo_div_Icc hT hσ)
      ((one_le_div hT).mpr (hT_le.trans ht))
    simp only [absorbedCharState_def, normalizedCharState_def, T] at hw0
    rw [mul_div_cancel₀ _ hT.ne', mul_div_cancel₀ _ hT.ne', mul_eq_zero] at hw0
    rw [hvu x hx t (Set.mem_Ici.mpr ((maxTransitTime_pos D).le.trans ht)),
      charRecoveredState_of_mem D u hx t]
    exact hw0.resolve_left (Real.exp_ne_zero _)

/-- **Theorem 2 (Full closed-loop existence, uniqueness, and finite-time stabilization,
Theorem 2)**: under `C1CoefficientsAlongCharacteristics D lam g f` and
`CompatibleInitialData D lam g f v₀`, the closed-loop hyperbolic system with the backstepping
feedback law `backsteppingFeedbackLaw D lam g f` admits a unique characteristic solution $v$
starting from $v_o$, and this solution satisfies $v(x, t) = 0$ for all
$x \in \bar{\Omega} \setminus \Gamma^o$ and all $t \ge T_{\max}$. -/
theorem theorem_2_main {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeff : C1CoefficientsAlongCharacteristics D lam g f)
    {v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv₀ : CompatibleInitialData D lam g f v₀) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      IsCharacteristicSolution D lam g f (backsteppingFeedbackLaw D lam g f) v₀ v ∧
      (∀ v' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        IsCharacteristicSolution D lam g f (backsteppingFeedbackLaw D lam g f) v₀ v' →
        ∀ x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a, ∀ t ∈ Set.Ici (0 : ℝ),
          v' x t = v x t) ∧
      (∀ x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a, ∀ t ≥ maxTransitTime D,
        v x t = 0) := by
  let wLeaf : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ := fun ρ ↦
    BacksteppingKernel.backsteppingClassicalSol
      (fun s ↦ absorbedG D lam g s ρ)
      (fun s y ↦ absorbedF D lam f s ρ y)
      (leafAbsorbedInitialData D lam v₀ ρ)
  let u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := unabsorbedCharState D lam wLeaf
  let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := charRecoveredState D u
  have hwLeaf_sol : ∀ ρ ∈ outflowBoundary D.Ω D.a,
      BacksteppingKernel.IsNormalizedHyperbolicSol
        (fun s ↦ absorbedG D lam g s ρ)
        (fun s y ↦ absorbedF D lam f s ρ y)
        (leafAbsorbedInitialData D lam v₀ ρ)
        (BacksteppingKernel.backsteppingFeedbackBdry
          (BacksteppingKernel.backsteppingKernel
            (fun s ↦ absorbedG D lam g s ρ)
            (fun s y ↦ absorbedF D lam f s ρ y))
          (wLeaf ρ))
        (wLeaf ρ) := fun ρ hρ ↦ by
    obtain ⟨hG, hF⟩ := contDiffOn_absorbedCoeffs hcoeff hρ
    exact BacksteppingKernel.isNormalizedHyperbolicSol_backsteppingClassicalSol hG hF
      (hv₀.isBacksteppingCompatibleInit hcoeff hρ)
  have hu_sys : SatisfiesReducedSystem D lam g f (backsteppingFeedbackLaw D lam g f) v₀ u := by
    refine satisfiesReducedSystem_of_normalizedHyperbolicSol
      hcoeff.continuityAlongCharacteristics fun ρ hρ ↦ ?_
    set T : ℝ := transitTime D.Ω D.a ρ
    have hT : 0 < T := transitTime_pos_of_outflow D hρ
    have hsol := hwLeaf_sol ρ hρ
    refine ⟨hsol.1, hsol.2.1, hsol.2.2.1, ?_, hsol.2.2.2.2⟩
    intro tbar htbar
    have habs_eq : ∀ s τ, absorbedCharState D lam u s ρ τ = wLeaf ρ s τ := by
      intro s τ
      simp only [absorbedCharState_def, normalizedCharState_def, u, unabsorbedCharState_def]
      change Real.exp (reactionExponent D lam s ρ) *
          (Real.exp (-reactionExponent D lam (T * s / T) ρ) *
            wLeaf ρ (T * s / T) (T * τ / T)) = wLeaf ρ s τ
      rw [mul_div_cancel_left₀ _ hT.ne', mul_div_cancel_left₀ _ hT.ne',
        ← mul_assoc, exp_mul_exp_neg, one_mul]
    have hbdry_eq :
        BacksteppingKernel.backsteppingFeedbackBdry
          (BacksteppingKernel.backsteppingKernel
            (fun s ↦ absorbedG D lam g s ρ)
            (fun s y ↦ absorbedF D lam f s ρ y))
          (wLeaf ρ) tbar =
        BacksteppingKernel.backsteppingFeedbackBdry (leafBacksteppingKernel D lam g f ρ)
          (fun s τ ↦ absorbedCharState D lam u s ρ τ) tbar := by
      rw [leafBacksteppingKernel_eq, BacksteppingKernel.backsteppingFeedbackBdry_apply,
        BacksteppingKernel.backsteppingFeedbackBdry_apply]
      exact intervalIntegral.integral_congr fun ybar _ ↦ by rw [habs_eq]
    have htbar_eq : (T * tbar) / T = tbar := mul_div_cancel_left₀ _ hT.ne'
    have hcond : absorbedCharState D lam u 1 ρ ((T * tbar) / T) =
        BacksteppingKernel.backsteppingFeedbackBdry (leafBacksteppingKernel D lam g f ρ)
          (fun s τ ↦ absorbedCharState D lam u s ρ τ) ((T * tbar) / T) := by
      rw [htbar_eq, habs_eq, hsol.2.2.2.1 tbar htbar, hbdry_eq]
    have hphys := (backsteppingFeedbackLaw_iff_normalizedFeedback (lam := lam) (g := g)
      (f := f) (u := u) hρ (T * tbar)).mpr hcond
    dsimp only
    calc wLeaf ρ 1 tbar = absorbedCharState D lam u 1 ρ tbar := (habs_eq 1 tbar).symm
      _ = Real.exp (reactionExponent D lam 1 ρ) * u (T * 1) ρ (T * tbar) := by
          rw [absorbedCharState_def, normalizedCharState_def]
      _ = Real.exp (reactionExponent D lam 1 ρ) *
            backsteppingFeedbackLaw D lam g f
              (fun y ↦ charRecoveredState D u y (T * tbar)) (charFlow D.a T ρ) := by
          rw [mul_one, hphys]
  have hv_char :
      IsCharacteristicSolution D lam g f (backsteppingFeedbackLaw D lam g f) v₀ v :=
    ⟨hv₀.initialDataRegularAlongCharacteristics, ⟨u, fun _ _ _ _ ↦ rfl, hu_sys⟩⟩
  obtain ⟨huniq, hstab⟩ := theorem_2_stabilization_and_uniqueness
    hcoeff.continuityAlongCharacteristics
  exact ⟨v, hv_char, fun v' hv' ↦ huniq hv' hv_char, hstab hv_char⟩

end Theorem2

end Papers.arxiv_2605_25217

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Julia Kalosha, "Analytical
   and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation", arXiv:2607.15802v1,
   https://arxiv.org/abs/2607.15802. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15802.ResolventOperator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Resolvent Uniqueness for the Timoshenko Operator

Formalization of Remark 2.1 (`Preprint.tex:192-211`) of Alexander Zuyev and Julia Kalosha,
*Analytical and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation*
(`arXiv:2607.15802v1`, `Preprint.tex`).

## Main declarations

- `embedLaplaceBVP`: canonical embedding of `LaplaceBVP P s U` into `TimoshenkoStateSpace P`.
- `unique_laplaceBVP_of_resolvent`: proof of Remark 2.1 directly from
  `s ∈ (timoshenkoOperator P).resolventSet`.

## Source correspondence

- `Preprint.tex:192-211` (Remark 2.1): `embedLaplaceBVP`, `unique_laplaceBVP_of_resolvent`
  (see `ResolventZero.lean` for the non-vacuity witness `zero_mem_resolventSet_timoshenkoOperator`).

## Formalization Notes

None for the items formalized in this file.
-/

public section

namespace Papers.arxiv_2607_15802

open Filter MeasureTheory NormedSpace Set Matrix Topology

/-- Canonical state-space embedding of a Laplace BVP solution `sol : LaplaceBVP P s U` into
`\mathcal{H}` via `\hat{ξ} = (W, sW, Ψ, sΨ, W(\ell_0), s W(\ell_0))` (`Preprint.tex:205-209`). -/
noncomputable def embedLaplaceBVP (P : TimoshenkoBeamParams) (s U : ℂ)
    (sol : LaplaceBVP P s U) : TimoshenkoStateSpace P :=
  have hu_mem : MemLp (fun x ↦ if x ≤ P.shakerPos then sol.wL x else sol.wR x) 2
      (beamMeasure P) :=
    TimoshenkoDomainData.memLp_piecewise_of_continuousOn
      (fun x hx ↦ (sol.hasDerivAt_wL x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (sol.hasDerivAt_wR x hx).continuousAt.continuousWithinAt)
  have hf_mem : MemLp (fun x ↦ if x ≤ P.shakerPos then sol.ψL x else sol.ψR x) 2
      (beamMeasure P) :=
    TimoshenkoDomainData.memLp_piecewise_of_continuousOn
      (fun x hx ↦ (sol.hasDerivAt_ψL x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (sol.hasDerivAt_ψR x hx).continuousAt.continuousWithinAt)
  let wLp : L2Beam P := hu_mem.toLp _
  let ψLp : L2Beam P := hf_mem.toLp _
  mkState wLp (s • wLp) ψLp (s • ψLp) (sol.wL P.shakerPos) (s * sol.wL P.shakerPos)

private lemma continuousOn_wxxL {P : TimoshenkoBeamParams} {s U : ℂ} (sol : LaplaceBVP P s U) :
    ContinuousOn sol.wxxL (Icc 0 P.shakerPos) := by
  have hK : (P.shearStiffness : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.shearStiffness_pos)
  have heq : EqOn sol.wxxL
      (fun x ↦ sol.ψxL x + ((P.linearDensity : ℂ) * s ^ 2 / P.shearStiffness) * sol.wL x)
      (Icc 0 P.shakerPos) := by
    intro x hx
    have hode := sol.ode_wL x hx
    rw [← sub_eq_zero]
    calc
      sol.wxxL x - (sol.ψxL x + (P.linearDensity : ℂ) * s ^ 2 / P.shearStiffness * sol.wL x)
        = ((P.shearStiffness : ℂ) * (sol.wxxL x - sol.ψxL x) -
            (P.linearDensity : ℂ) * s ^ 2 * sol.wL x) / P.shearStiffness := by
            field_simp [hK]; ring
      _ = 0 := by rw [hode, zero_div]
  refine ContinuousOn.congr ?_ heq
  exact ContinuousOn.add (fun x hx ↦ (sol.hasDerivAt_ψxL x hx).continuousAt.continuousWithinAt)
    (continuousOn_const.mul (fun x hx ↦ (sol.hasDerivAt_wL x hx).continuousAt.continuousWithinAt))

private lemma continuousOn_wxxR {P : TimoshenkoBeamParams} {s U : ℂ} (sol : LaplaceBVP P s U) :
    ContinuousOn sol.wxxR (Icc P.shakerPos P.length) := by
  have hK : (P.shearStiffness : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.shearStiffness_pos)
  have heq : EqOn sol.wxxR
      (fun x ↦ sol.ψxR x + ((P.linearDensity : ℂ) * s ^ 2 / P.shearStiffness) * sol.wR x)
      (Icc P.shakerPos P.length) := by
    intro x hx
    have hode := sol.ode_wR x hx
    rw [← sub_eq_zero]
    calc
      sol.wxxR x - (sol.ψxR x + (P.linearDensity : ℂ) * s ^ 2 / P.shearStiffness * sol.wR x)
        = ((P.shearStiffness : ℂ) * (sol.wxxR x - sol.ψxR x) -
            (P.linearDensity : ℂ) * s ^ 2 * sol.wR x) / P.shearStiffness := by
            field_simp [hK]; ring
      _ = 0 := by rw [hode, zero_div]
  refine ContinuousOn.congr ?_ heq
  exact ContinuousOn.add (fun x hx ↦ (sol.hasDerivAt_ψxR x hx).continuousAt.continuousWithinAt)
    (continuousOn_const.mul (fun x hx ↦ (sol.hasDerivAt_wR x hx).continuousAt.continuousWithinAt))

private lemma continuousOn_ψxxL {P : TimoshenkoBeamParams} {s U : ℂ} (sol : LaplaceBVP P s U) :
    ContinuousOn sol.ψxxL (Icc 0 P.shakerPos) := by
  have hEI : (P.bendingStiffness : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt P.bendingStiffness_pos)
  have heq : EqOn sol.ψxxL
      (fun x ↦ ((P.rotaryInertia : ℂ) * s ^ 2 / P.bendingStiffness) * sol.ψL x -
        ((P.shearStiffness : ℂ) / P.bendingStiffness) * (sol.wxL x - sol.ψL x))
      (Icc 0 P.shakerPos) := by
    intro x hx
    have hode := sol.ode_ψL x hx
    rw [← sub_eq_zero]
    calc
      sol.ψxxL x - ((P.rotaryInertia : ℂ) * s ^ 2 / P.bendingStiffness * sol.ψL x -
          (P.shearStiffness : ℂ) / P.bendingStiffness * (sol.wxL x - sol.ψL x))
        = ((P.bendingStiffness : ℂ) * sol.ψxxL x +
            (P.shearStiffness : ℂ) * (sol.wxL x - sol.ψL x) -
            (P.rotaryInertia : ℂ) * s ^ 2 * sol.ψL x) / P.bendingStiffness := by
            field_simp [hEI]; ring
      _ = 0 := by rw [hode, zero_div]
  refine ContinuousOn.congr ?_ heq
  exact ContinuousOn.sub
    (continuousOn_const.mul (fun x hx ↦ (sol.hasDerivAt_ψL x hx).continuousAt.continuousWithinAt))
    (continuousOn_const.mul (ContinuousOn.sub
      (fun x hx ↦ (sol.hasDerivAt_wxL x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (sol.hasDerivAt_ψL x hx).continuousAt.continuousWithinAt)))

private lemma continuousOn_ψxxR {P : TimoshenkoBeamParams} {s U : ℂ} (sol : LaplaceBVP P s U) :
    ContinuousOn sol.ψxxR (Icc P.shakerPos P.length) := by
  have hEI : (P.bendingStiffness : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt P.bendingStiffness_pos)
  have heq : EqOn sol.ψxxR
      (fun x ↦ ((P.rotaryInertia : ℂ) * s ^ 2 / P.bendingStiffness) * sol.ψR x -
        ((P.shearStiffness : ℂ) / P.bendingStiffness) * (sol.wxR x - sol.ψR x))
      (Icc P.shakerPos P.length) := by
    intro x hx
    have hode := sol.ode_ψR x hx
    rw [← sub_eq_zero]
    calc
      sol.ψxxR x - ((P.rotaryInertia : ℂ) * s ^ 2 / P.bendingStiffness * sol.ψR x -
          (P.shearStiffness : ℂ) / P.bendingStiffness * (sol.wxR x - sol.ψR x))
        = ((P.bendingStiffness : ℂ) * sol.ψxxR x +
            (P.shearStiffness : ℂ) * (sol.wxR x - sol.ψR x) -
            (P.rotaryInertia : ℂ) * s ^ 2 * sol.ψR x) / P.bendingStiffness := by
            field_simp [hEI]; ring
      _ = 0 := by rw [hode, zero_div]
  refine ContinuousOn.congr ?_ heq
  exact ContinuousOn.sub
    (continuousOn_const.mul (fun x hx ↦ (sol.hasDerivAt_ψR x hx).continuousAt.continuousWithinAt))
    (continuousOn_const.mul (ContinuousOn.sub
      (fun x hx ↦ (sol.hasDerivAt_wxR x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (sol.hasDerivAt_ψR x hx).continuousAt.continuousWithinAt)))

private lemma embedLaplaceBVP_mem_and_eq (P : TimoshenkoBeamParams) (s U : ℂ)
    (sol : LaplaceBVP P s U) :
    ∃ hmem : embedLaplaceBVP P s U sol ∈ (timoshenkoOperator P).domain,
      s • embedLaplaceBVP P s U sol - timoshenkoOperator P ⟨embedLaplaceBVP P s U sol, hmem⟩ =
        mkState 0 0 0 0 0 (U / P.shakerMass) := by
  let uxx : L2Beam P := (TimoshenkoDomainData.memLp_piecewise_of_continuousOn
    (continuousOn_wxxL sol) (continuousOn_wxxR sol)).toLp _
  let fxx : L2Beam P := (TimoshenkoDomainData.memLp_piecewise_of_continuousOn
    (continuousOn_ψxxL sol) (continuousOn_ψxxR sol)).toLp _
  let d : TimoshenkoDomainData P :=
    ⟨uxx, fxx, sol.wxL 0, sol.wxR P.length, sol.ψL 0, sol.ψR P.length⟩
  have huxx_ae : (uxx : ℝ → ℂ) =ᵐ[beamMeasure P]
      (fun t ↦ if t ≤ P.shakerPos then sol.wxxL t else sol.wxxR t) := MemLp.coeFn_toLp _
  have hfxx_ae : (fxx : ℝ → ℂ) =ᵐ[beamMeasure P]
      (fun t ↦ if t ≤ P.shakerPos then sol.ψxxL t else sol.ψxxR t) := MemLp.coeFn_toLp _
  have huxxL : ∀ x ∈ Icc 0 P.shakerPos,
      ∫ t in (0 : ℝ)..x, (uxx : ℝ → ℂ) t = sol.wxL x - sol.wxL 0 := by
    intro x hx
    rw [intervalIntegral_piecewise_left huxx_ae hx]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ sol.hasDerivAt_wxL t (Icc_subset_Icc_right hx.2 (uIcc_of_le hx.1 ▸ ht)))
      (((continuousOn_wxxL sol).mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
  have huxxR : ∀ x ∈ Icc P.shakerPos P.length,
      ∫ t in x..P.length, (uxx : ℝ → ℂ) t = sol.wxR P.length - sol.wxR x := by
    intro x hx
    rw [intervalIntegral_piecewise_right huxx_ae hx]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ sol.hasDerivAt_wxR t (Icc_subset_Icc_left hx.1 (uIcc_of_le hx.2 ▸ ht)))
      (((continuousOn_wxxR sol).mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2)
  have hfxxL : ∀ x ∈ Icc 0 P.shakerPos,
      ∫ t in (0 : ℝ)..x, (fxx : ℝ → ℂ) t = sol.ψxL x := by
    intro x hx
    rw [intervalIntegral_piecewise_left hfxx_ae hx]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ sol.hasDerivAt_ψxL t (Icc_subset_Icc_right hx.2 (uIcc_of_le hx.1 ▸ ht)))
      (((continuousOn_ψxxL sol).mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    simpa [sol.bc_ψx_zero] using hftc
  have hfxxR : ∀ x ∈ Icc P.shakerPos P.length,
      ∫ t in x..P.length, (fxx : ℝ → ℂ) t = -sol.ψxR x := by
    intro x hx
    rw [intervalIntegral_piecewise_right hfxx_ae hx]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ sol.hasDerivAt_ψxR t (Icc_subset_Icc_left hx.1 (uIcc_of_le hx.2 ▸ ht)))
      (((continuousOn_ψxxR sol).mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2)
    simpa [sol.bc_ψx_length] using hftc
  have huxL : ∀ x ∈ Icc 0 P.shakerPos, d.uxL x = sol.wxL x := fun x hx ↦ by
    rw [TimoshenkoDomainData.uxL_def, huxxL x hx]; ring
  have huxR : ∀ x ∈ Icc P.shakerPos P.length, d.uxR x = sol.wxR x := fun x hx ↦ by
    rw [TimoshenkoDomainData.uxR_def, huxxR x hx]; ring
  have hfxL : ∀ x ∈ Icc 0 P.shakerPos, d.fxL x = sol.ψxL x := fun x hx ↦ by
    rw [TimoshenkoDomainData.fxL_def, hfxxL x hx]
  have hfxR : ∀ x ∈ Icc P.shakerPos P.length, d.fxR x = sol.ψxR x := fun x hx ↦ by
    rw [TimoshenkoDomainData.fxR_def, hfxxR x hx]; ring
  have hcont_wxL : ContinuousOn sol.wxL (Icc 0 P.shakerPos) :=
    fun t ht ↦ (sol.hasDerivAt_wxL t ht).continuousAt.continuousWithinAt
  have hcont_wxR : ContinuousOn sol.wxR (Icc P.shakerPos P.length) :=
    fun t ht ↦ (sol.hasDerivAt_wxR t ht).continuousAt.continuousWithinAt
  have hcont_ψxL : ContinuousOn sol.ψxL (Icc 0 P.shakerPos) :=
    fun t ht ↦ (sol.hasDerivAt_ψxL t ht).continuousAt.continuousWithinAt
  have hcont_ψxR : ContinuousOn sol.ψxR (Icc P.shakerPos P.length) :=
    fun t ht ↦ (sol.hasDerivAt_ψxR t ht).continuousAt.continuousWithinAt
  have huL : ∀ x ∈ Icc 0 P.shakerPos, d.uL x = sol.wL x := fun x hx ↦ by
    rw [TimoshenkoDomainData.uL_def]
    rw [intervalIntegral.integral_congr (fun t ht ↦ huxL t
      (Icc_subset_Icc_right hx.2 (uIcc_of_le hx.1 ▸ ht)))]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ sol.hasDerivAt_wL t (Icc_subset_Icc_right hx.2 (uIcc_of_le hx.1 ▸ ht)))
      ((hcont_wxL.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    simpa [sol.bc_w_zero] using hftc
  have huR : ∀ x ∈ Icc P.shakerPos P.length, d.uR x = sol.wR x := fun x hx ↦ by
    rw [TimoshenkoDomainData.uR_def]
    rw [intervalIntegral.integral_congr (fun t ht ↦ huxR t
      (Icc_subset_Icc_left hx.1 (uIcc_of_le hx.2 ▸ ht)))]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ sol.hasDerivAt_wR t (Icc_subset_Icc_left hx.1 (uIcc_of_le hx.2 ▸ ht)))
      ((hcont_wxR.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2)
    rw [hftc, sol.bc_w_length]; ring
  have hfL : ∀ x ∈ Icc 0 P.shakerPos, d.fL x = sol.ψL x := fun x hx ↦ by
    rw [TimoshenkoDomainData.fL_def]
    rw [intervalIntegral.integral_congr (fun t ht ↦ hfxL t
      (Icc_subset_Icc_right hx.2 (uIcc_of_le hx.1 ▸ ht)))]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ sol.hasDerivAt_ψL t (Icc_subset_Icc_right hx.2 (uIcc_of_le hx.1 ▸ ht)))
      ((hcont_ψxL.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    rw [hftc]; ring
  have hfR : ∀ x ∈ Icc P.shakerPos P.length, d.fR x = sol.ψR x := fun x hx ↦ by
    rw [TimoshenkoDomainData.fR_def]
    rw [intervalIntegral.integral_congr (fun t ht ↦ hfxR t
      (Icc_subset_Icc_left hx.1 (uIcc_of_le hx.2 ▸ ht)))]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ sol.hasDerivAt_ψR t (Icc_subset_Icc_left hx.1 (uIcc_of_le hx.2 ▸ ht)))
      ((hcont_ψxR.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2)
    rw [hftc]; ring
  have hadm : d.IsAdmissible := by
    rw [TimoshenkoDomainData.isAdmissible_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [huL _ ⟨le_of_lt P.shakerPos_pos, le_rfl⟩, huR _ ⟨le_rfl, le_of_lt P.shakerPos_lt_length⟩,
        sol.ifc_w]
    · rw [hfL _ ⟨le_of_lt P.shakerPos_pos, le_rfl⟩, hfR _ ⟨le_rfl, le_of_lt P.shakerPos_lt_length⟩,
        sol.ifc_ψ]
    · rw [hfxL _ ⟨le_of_lt P.shakerPos_pos, le_rfl⟩,
        hfxR _ ⟨le_rfl, le_of_lt P.shakerPos_lt_length⟩, sol.ifc_ψx]
  have huLp : stateU (embedLaplaceBVP P s U sol) = d.uLp := by
    unfold embedLaplaceBVP; rw [stateU_mkState]
    exact d.toLp_eq_uLp _ (fun x hx ↦ by simp [hx.2, huL x hx])
      (fun x hx ↦ by
        by_cases hle : x ≤ P.shakerPos
        · have heq : x = P.shakerPos := le_antisymm hle hx.1
          subst heq
          simp [sol.ifc_w, huR _ ⟨le_rfl, le_of_lt P.shakerPos_lt_length⟩]
        · simp [hle, huR x hx])
  have hfLp : stateF (embedLaplaceBVP P s U sol) = d.fLp := by
    unfold embedLaplaceBVP; rw [stateF_mkState]
    exact d.toLp_eq_fLp _ (fun x hx ↦ by simp [hx.2, hfL x hx])
      (fun x hx ↦ by
        by_cases hle : x ≤ P.shakerPos
        · have heq : x = P.shakerPos := le_antisymm hle hx.1
          subst heq
          simp [sol.ifc_ψ, hfR _ ⟨le_rfl, le_of_lt P.shakerPos_lt_length⟩]
        · simp [hle, hfR x hx])
  have hp : stateP (embedLaplaceBVP P s U sol) = d.uL P.shakerPos := by
    unfold embedLaplaceBVP
    rw [stateP_mkState, huL _ ⟨le_of_lt P.shakerPos_pos, le_rfl⟩]
  have hmem : embedLaplaceBVP P s U sol ∈ (timoshenkoOperator P).domain :=
    (timoshenkoOperator_domain_eq P).symm ▸ (mem_timoshenkoOperatorDomain_iff _).mpr
      ⟨d, hadm, huLp, hfLp, hp⟩
  refine ⟨hmem, ?_⟩
  rw [timoshenkoOperator_apply_eq _ d hadm huLp hfLp hp]
  have hρ : (P.linearDensity : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.linearDensity_pos)
  have hIρ : (P.rotaryInertia : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.rotaryInertia_pos)
  have hm : (P.shakerMass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.shakerMass_pos)
  let wLp : L2Beam P := (TimoshenkoDomainData.memLp_piecewise_of_continuousOn
    (fun x hx ↦ (sol.hasDerivAt_wL x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (sol.hasDerivAt_wR x hx).continuousAt.continuousWithinAt)).toLp _
  let ψLp : L2Beam P := (TimoshenkoDomainData.memLp_piecewise_of_continuousOn
    (fun x hx ↦ (sol.hasDerivAt_ψL x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (sol.hasDerivAt_ψR x hx).continuousAt.continuousWithinAt)).toLp _
  apply state_ext
  · unfold embedLaplaceBVP; simp
  · unfold embedLaplaceBVP
    simp only [stateV_sub, stateV_smul, stateV_mkState, TimoshenkoDomainData.stateV_applyWithData]
    rw [smul_smul, sub_eq_zero]
    apply Lp.ext
    have hae_fx : (d.fxLp : ℝ → ℂ) =ᵐ[beamMeasure P]
        (fun t ↦ if t ≤ P.shakerPos then d.fxL t else d.fxR t) := d.fxLp_coeFn
    have hae_u : (wLp : ℝ → ℂ) =ᵐ[beamMeasure P]
        (fun t ↦ if t ≤ P.shakerPos then sol.wL t else sol.wR t) := MemLp.coeFn_toLp _
    have hae_smul1 := Lp.coeFn_smul (s * s) wLp
    have hae_smul2 := Lp.coeFn_smul ((P.shearStiffness : ℂ) / P.linearDensity) (uxx - d.fxLp)
    have hae_sub := Lp.coeFn_sub uxx d.fxLp
    simp only [Filter.EventuallyEq, ae_beamMeasure_iff] at huxx_ae hae_fx hae_u ⊢
    simp only [Filter.EventuallyEq, ae_beamMeasure_iff] at hae_smul1 hae_smul2 hae_sub
    filter_upwards [huxx_ae, hae_fx, hae_u, hae_smul1, hae_smul2, hae_sub] with
      t h1 h2 h3 h4 h5 h6 ht
    change (((s * s) • wLp : L2Beam P) : ℝ → ℂ) t =
      ((((P.shearStiffness : ℂ) / P.linearDensity) • (uxx - d.fxLp) : L2Beam P) : ℝ → ℂ) t
    rw [h4 ht, h5 ht]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h6 ht]
    simp only [Pi.sub_apply]
    rw [h1 ht, h2 ht, h3 ht]
    by_cases hle : t ≤ P.shakerPos
    · simp only [hle, ↓reduceIte]
      rw [hfxL t ⟨ht.1, hle⟩]
      have hode := sol.ode_wL t ⟨ht.1, hle⟩
      field_simp [hρ]; linear_combination -hode
    · simp only [hle, ↓reduceIte]
      rw [hfxR t ⟨le_of_not_ge hle, ht.2⟩]
      have hode := sol.ode_wR t ⟨le_of_not_ge hle, ht.2⟩
      field_simp [hρ]; linear_combination -hode
  · unfold embedLaplaceBVP; simp
  · unfold embedLaplaceBVP
    simp only [stateG_sub, stateG_smul, stateG_mkState, TimoshenkoDomainData.stateG_applyWithData]
    rw [smul_smul, sub_eq_zero]
    apply Lp.ext
    have hae_ux : (d.uxLp : ℝ → ℂ) =ᵐ[beamMeasure P]
        (fun t ↦ if t ≤ P.shakerPos then d.uxL t else d.uxR t) := d.uxLp_coeFn
    have hae_f : (ψLp : ℝ → ℂ) =ᵐ[beamMeasure P]
        (fun t ↦ if t ≤ P.shakerPos then sol.ψL t else sol.ψR t) := MemLp.coeFn_toLp _
    have hae_dF : (d.fLp : ℝ → ℂ) =ᵐ[beamMeasure P]
        (fun t ↦ if t ≤ P.shakerPos then d.fL t else d.fR t) := d.fLp_coeFn
    have hae_smul1 := Lp.coeFn_smul (s * s) ψLp
    have hae_add := Lp.coeFn_add
      (((P.bendingStiffness : ℂ) / P.rotaryInertia) • fxx)
      (((P.shearStiffness : ℂ) / P.rotaryInertia) • (d.uxLp - d.fLp))
    have hae_smul2 := Lp.coeFn_smul ((P.bendingStiffness : ℂ) / P.rotaryInertia) fxx
    have hae_smul3 := Lp.coeFn_smul ((P.shearStiffness : ℂ) / P.rotaryInertia) (d.uxLp - d.fLp)
    have hae_sub := Lp.coeFn_sub d.uxLp d.fLp
    simp only [Filter.EventuallyEq, ae_beamMeasure_iff] at hfxx_ae hae_ux hae_f hae_dF ⊢
    simp only [Filter.EventuallyEq, ae_beamMeasure_iff] at hae_smul1 hae_add
    simp only [Filter.EventuallyEq, ae_beamMeasure_iff] at hae_smul2 hae_smul3 hae_sub
    filter_upwards [hfxx_ae, hae_ux, hae_f, hae_dF, hae_smul1, hae_add, hae_smul2, hae_smul3,
      hae_sub] with t h1 h2 h3 h4 h5 h6 h7 h8 h9 ht
    change (((s * s) • ψLp : L2Beam P) : ℝ → ℂ) t =
      ((((P.bendingStiffness : ℂ) / P.rotaryInertia) • fxx +
        ((P.shearStiffness : ℂ) / P.rotaryInertia) • (d.uxLp - d.fLp) : L2Beam P) : ℝ → ℂ) t
    rw [h5 ht, h6 ht]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h7 ht, h8 ht]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h9 ht]
    simp only [Pi.sub_apply]
    rw [h1 ht, h2 ht, h3 ht, h4 ht]
    by_cases hle : t ≤ P.shakerPos
    · simp only [hle, ↓reduceIte]
      rw [huxL t ⟨ht.1, hle⟩, hfL t ⟨ht.1, hle⟩]
      have hode := sol.ode_ψL t ⟨ht.1, hle⟩
      field_simp [hIρ]; linear_combination -hode
    · simp only [hle, ↓reduceIte]
      rw [huxR t ⟨le_of_not_ge hle, ht.2⟩, hfR t ⟨le_of_not_ge hle, ht.2⟩]
      have hode := sol.ode_ψR t ⟨le_of_not_ge hle, ht.2⟩
      field_simp [hIρ]; linear_combination -hode
  · unfold embedLaplaceBVP; simp
  · unfold embedLaplaceBVP
    simp only [stateQ_sub, stateQ_smul, stateQ_mkState, stateP_mkState,
      TimoshenkoDomainData.stateQ_applyWithData]
    rw [huxL _ ⟨le_of_lt P.shakerPos_pos, le_rfl⟩, huxR _ ⟨le_rfl, le_of_lt P.shakerPos_lt_length⟩]
    have hifc := sol.ifc_force
    field_simp [hm]
    linear_combination hifc

/-- Remark 2.1 (`Preprint.tex:192-211`): if `s` belongs to the resolvent set of the unbounded
Timoshenko differential operator `\mathrm{A} = \mathrm{timoshenkoOperator}\ P` on the state Hilbert
space `\mathcal{H} = \mathrm{TimoshenkoStateSpace}\ P`, then the boundary-value problem
`(2.5)`–`(2.7)` (`LaplaceBVP P s U`) has a unique solution for every `U ∈ ℂ` and
`\det(\mathcal{M}(s)) ≠ 0` (`s ∈ S`, `Preprint.tex:254-255`). -/
theorem unique_laplaceBVP_of_resolvent (P : TimoshenkoBeamParams) {s : ℂ}
    (hs : s ∈ (timoshenkoOperator P).resolventSet) :
    (∀ U : ℂ, ∃ sol : LaplaceBVP P s U, ∀ sol' : LaplaceBVP P s U,
      (∀ x ∈ Icc 0 P.shakerPos, sol'.wL x = sol.wL x ∧ sol'.ψL x = sol.ψL x) ∧
      (∀ x ∈ Icc P.shakerPos P.length, sol'.wR x = sol.wR x ∧ sol'.ψR x = sol.ψR x)) ∧
      s ∈ regularFreqSet P := by
  have hinj := (LinearPMap.isResolventAt_resolvent hs).smul_sub_injective
  have huniq : ∀ U (sol₁ sol₂ : LaplaceBVP P s U),
      (∀ x ∈ Icc 0 P.shakerPos, sol₁.wL x = sol₂.wL x ∧ sol₁.ψL x = sol₂.ψL x) ∧
      (∀ x ∈ Icc P.shakerPos P.length, sol₁.wR x = sol₂.wR x ∧ sol₁.ψR x = sol₂.ψR x) := by
    intro U sol₁ sol₂
    obtain ⟨hm1, heq1⟩ := embedLaplaceBVP_mem_and_eq P s U sol₁
    obtain ⟨hm2, heq2⟩ := embedLaplaceBVP_mem_and_eq P s U sol₂
    have heq_sub :
        (⟨embedLaplaceBVP P s U sol₁, hm1⟩ : (timoshenkoOperator P).domain) =
          ⟨embedLaplaceBVP P s U sol₂, hm2⟩ :=
      hinj (heq1.trans heq2.symm)
    have hemb : embedLaplaceBVP P s U sol₁ = embedLaplaceBVP P s U sol₂ :=
      congrArg Subtype.val heq_sub
    have hu_eq : stateU (embedLaplaceBVP P s U sol₁) = stateU (embedLaplaceBVP P s U sol₂) :=
      congrArg stateU hemb
    have hf_eq : stateF (embedLaplaceBVP P s U sol₁) = stateF (embedLaplaceBVP P s U sol₂) :=
      congrArg stateF hemb
    have hu_ae : (fun x ↦ if x ≤ P.shakerPos then sol₁.wL x else sol₁.wR x) =ᵐ[beamMeasure P]
        (fun x ↦ if x ≤ P.shakerPos then sol₂.wL x else sol₂.wR x) := by
      have hae1 := MemLp.coeFn_toLp (TimoshenkoDomainData.memLp_piecewise_of_continuousOn
        (fun x hx ↦ (sol₁.hasDerivAt_wL x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (sol₁.hasDerivAt_wR x hx).continuousAt.continuousWithinAt))
      have hae2 := MemLp.coeFn_toLp (TimoshenkoDomainData.memLp_piecewise_of_continuousOn
        (fun x hx ↦ (sol₂.hasDerivAt_wL x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (sol₂.hasDerivAt_wR x hx).continuousAt.continuousWithinAt))
      unfold embedLaplaceBVP at hu_eq
      rw [stateU_mkState, stateU_mkState] at hu_eq
      exact hae1.symm.trans (by rw [hu_eq]; exact hae2)
    have hf_ae : (fun x ↦ if x ≤ P.shakerPos then sol₁.ψL x else sol₁.ψR x) =ᵐ[beamMeasure P]
        (fun x ↦ if x ≤ P.shakerPos then sol₂.ψL x else sol₂.ψR x) := by
      have hae1 := MemLp.coeFn_toLp (TimoshenkoDomainData.memLp_piecewise_of_continuousOn
        (fun x hx ↦ (sol₁.hasDerivAt_ψL x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (sol₁.hasDerivAt_ψR x hx).continuousAt.continuousWithinAt))
      have hae2 := MemLp.coeFn_toLp (TimoshenkoDomainData.memLp_piecewise_of_continuousOn
        (fun x hx ↦ (sol₂.hasDerivAt_ψL x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (sol₂.hasDerivAt_ψR x hx).continuousAt.continuousWithinAt))
      unfold embedLaplaceBVP at hf_eq
      rw [stateF_mkState, stateF_mkState] at hf_eq
      exact hae1.symm.trans (by rw [hf_eq]; exact hae2)
    obtain ⟨hwL, hwR⟩ := piecewise_eqOn_of_ae_eq
      (fun x hx ↦ (sol₁.hasDerivAt_wL x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (sol₁.hasDerivAt_wR x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (sol₂.hasDerivAt_wL x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (sol₂.hasDerivAt_wR x hx).continuousAt.continuousWithinAt) hu_ae
    obtain ⟨hψL, hψR⟩ := piecewise_eqOn_of_ae_eq
      (fun x hx ↦ (sol₁.hasDerivAt_ψL x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (sol₁.hasDerivAt_ψR x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (sol₂.hasDerivAt_ψL x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (sol₂.hasDerivAt_ψR x hx).continuousAt.continuousWithinAt) hf_ae
    exact ⟨fun x hx ↦ ⟨hwL hx, hψL hx⟩, fun x hx ↦ ⟨hwR hx, hψR hx⟩⟩
  have hreg : s ∈ regularFreqSet P := by
    refine mem_regularFreqSet_of_unique_laplaceBVP P s fun sol ↦ ?_
    let zeroSol : LaplaceBVP P s 0 :=
      { wL := fun _ ↦ 0, wxL := fun _ ↦ 0, wxxL := fun _ ↦ 0
        ψL := fun _ ↦ 0, ψxL := fun _ ↦ 0, ψxxL := fun _ ↦ 0
        wR := fun _ ↦ 0, wxR := fun _ ↦ 0, wxxR := fun _ ↦ 0
        ψR := fun _ ↦ 0, ψxR := fun _ ↦ 0, ψxxR := fun _ ↦ 0
        hasDerivAt_wL := fun x _ ↦ hasDerivAt_const x 0
        hasDerivAt_wxL := fun x _ ↦ hasDerivAt_const x 0
        hasDerivAt_ψL := fun x _ ↦ hasDerivAt_const x 0
        hasDerivAt_ψxL := fun x _ ↦ hasDerivAt_const x 0
        hasDerivAt_wR := fun x _ ↦ hasDerivAt_const x 0
        hasDerivAt_wxR := fun x _ ↦ hasDerivAt_const x 0
        hasDerivAt_ψR := fun x _ ↦ hasDerivAt_const x 0
        hasDerivAt_ψxR := fun x _ ↦ hasDerivAt_const x 0
        ode_wL := fun _ _ ↦ by ring
        ode_ψL := fun _ _ ↦ by ring
        ode_wR := fun _ _ ↦ by ring
        ode_ψR := fun _ _ ↦ by ring
        bc_w_zero := rfl, bc_ψx_zero := rfl, bc_w_length := rfl, bc_ψx_length := rfl
        ifc_w := rfl, ifc_ψ := rfl, ifc_ψx := rfl, ifc_force := by ring }
    obtain ⟨hL, hR⟩ := huniq 0 sol zeroSol
    have hwL0 : EqOn sol.wL 0 (Icc 0 P.shakerPos) := fun x hx ↦ (hL x hx).1
    have hψL0 : EqOn sol.ψL 0 (Icc 0 P.shakerPos) := fun x hx ↦ (hL x hx).2
    have hwR0 : EqOn sol.wR 0 (Icc P.shakerPos P.length) := fun x hx ↦ (hR x hx).1
    have hψR0 : EqOn sol.ψR 0 (Icc P.shakerPos P.length) := fun x hx ↦ (hR x hx).2
    have hwx0 : sol.wxL 0 = 0 := by
      have hd1 : HasDerivWithinAt sol.wL (sol.wxL 0) (Icc 0 P.shakerPos) 0 :=
        (sol.hasDerivAt_wL 0 ⟨le_rfl, le_of_lt P.shakerPos_pos⟩).hasDerivWithinAt
      have hd2 : HasDerivWithinAt sol.wL 0 (Icc 0 P.shakerPos) 0 :=
        (hasDerivWithinAt_const 0 (Icc 0 P.shakerPos) (0 : ℂ)).congr hwL0
          (hwL0 ⟨le_rfl, le_of_lt P.shakerPos_pos⟩)
      exact (uniqueDiffOn_Icc P.shakerPos_pos 0 ⟨le_rfl, le_of_lt P.shakerPos_pos⟩).eq_deriv
        _ hd1 hd2
    have hψ0 : sol.ψL 0 = 0 := hψL0 ⟨le_rfl, le_of_lt P.shakerPos_pos⟩
    have hwxℓ : sol.wxR P.length = 0 := by
      have hd1 : HasDerivWithinAt sol.wR (sol.wxR P.length) (Icc P.shakerPos P.length) P.length :=
        (sol.hasDerivAt_wR P.length ⟨le_of_lt P.shakerPos_lt_length, le_rfl⟩).hasDerivWithinAt
      have hd2 : HasDerivWithinAt sol.wR 0 (Icc P.shakerPos P.length) P.length :=
        (hasDerivWithinAt_const P.length (Icc P.shakerPos P.length) (0 : ℂ)).congr hwR0
          (hwR0 ⟨le_of_lt P.shakerPos_lt_length, le_rfl⟩)
      exact (uniqueDiffOn_Icc P.shakerPos_lt_length P.length
        ⟨le_of_lt P.shakerPos_lt_length, le_rfl⟩).eq_deriv _ hd1 hd2
    have hψℓ : sol.ψR P.length = 0 := hψR0 ⟨le_of_lt P.shakerPos_lt_length, le_rfl⟩
    exact ⟨hwx0, hψ0, hwxℓ, hψℓ⟩
  exact ⟨fun U ↦ existsUnique_laplaceBVP_of_mem_regularFreqSet P hreg U, hreg⟩

end Papers.arxiv_2607_15802

end

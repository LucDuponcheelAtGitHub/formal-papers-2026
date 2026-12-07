module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justo E. Karell, "Update-Magnitude State
   Redistribution (UM-SRD): A Shut-off Extension of Weighted SRD for Cut-Cell Methods",
   arXiv:2605.04863, https://arxiv.org/abs/2605.04863v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Justo E. Karell,
"Update-Magnitude State Redistribution (UM-SRD): A Shut-off Extension of Weighted SRD for
Cut-Cell Methods", arXiv:2605.04863 (v2), https://arxiv.org/abs/2605.04863v2.
Original paper copyright (c) 2026 Justo E. Karell, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.StateRedistribution
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Update-Magnitude State Redistribution Framework

Dimension-independent algebraic and analytic formulation of Update-Magnitude State Redistribution
(UM-SRD) for cut-cell finite-volume discretizations (`arXiv:2605.04863v2`, Sections 1, 3, and 6),
together with polymorphic one-dimensional single-cut-cell left-merging realizations:

1. **Base finite-volume update**: explicit face-flux update `baseFVUpdate`, zero-timestep and
   zero-net-flux fixed-point characterizations, and global discrete conservation under total
   face-flux cancellation (`sum_smul_baseFVUpdate_eq`).
2. **Neighborhood-localized SRD operator**: `localSRDOp` built from `weightedNeighborhoodVol`,
   `neighborhoodAvg`, and `stateRedistribute`, with inside/outside neighborhood evaluations and
   constant-state reproduction (`localSRDOp_const`).
3. **Update-magnitude indicator and shut-off blending**: neighborhood update norm `maxUpdateMag`,
   normalized indicator `normUpdateIndicator` and `neighborhoodIndicator`, and smooth shut-off
   blending `shutoffBlend` and `neighborhoodBlend`, including `[0, 1]` bounds, exact zero-update
   characterizations, strict monotonicity, singular limits as `ε → 0⁺` and `τ → 0⁺`, and
   smoothness on `[0, 1]` and `(0, 1]`.
4. **Local and global blended redistribution operators**: `localBlendedRedistOp` and
   `globalBlendedRedistOp`, the base-scheme perturbation identity (`localBlendedRedistOp_sub_self`),
   and exact shut-off when neighborhood updates vanish
   (`localBlendedRedistOp_neighborhoodBlend_eq_of_eq`).
5. **Discrete conservation**: local neighborhood conservation for single-neighborhood cells
   (`sum_smul_localBlendedRedistOp_disjoint`) and closed SRD clusters
   (`sum_smul_localBlendedRedistOp_cluster`), plus global mesh conservation across pairwise
   disjoint active neighborhoods (`sum_smul_globalBlendedRedistOp`).
6. **Algorithmic realization**: single-step UM-SRD operator `umsrdAlgorithmStep`, global
   conservation (`sum_smul_umsrdAlgorithmStep`), local and global zero-update reduction to the
   base finite-volume update, and exact steady-state preservation under vanishing net face fluxes.
7. **One-small-cell left-merging realizations**: polymorphic cut-cell volume profile
   `oneSmallCellVol` over `[AddCommGroupWithOne ι] [DecidableEq ι]`, together with closed-form
   evaluations, perturbation identities, and two-cell conservation for both Berger–Giuliani
   monotone-weight SRD (`srdMonotoneLeftOp`, `umsrdMonotoneLeftBlendOp`) and disjoint-neighborhood
   cell-merging SRD (`srdDisjointLeftOp`, `umsrdDisjointLeftBlendOp`).

## Main declarations

- `Papers.arxiv_2605_04863`:
  - Base finite-volume update: `baseFVUpdate`, `baseFVUpdate_def`, `baseFVUpdate_zero_dt`,
    `baseFVUpdate_eq_self_of_sum_eq_zero`, `baseFVUpdate_eq_self_iff`, `sum_smul_baseFVUpdate_eq`.
  - Local SRD operator: `localSRDOp`, `localSRDOp_def`, `localSRDOp_of_mem`,
    `localSRDOp_of_notMem`, `localSRDOp_const`.
  - Update indicators and shut-off blending: `maxUpdateMag`, `maxUpdateMag_def`,
    `maxUpdateMag_nonneg`, `maxUpdateMag_self`, `maxUpdateMag_eq_sup'`,
    `norm_sub_le_maxUpdateMag`, `exists_mem_eq_maxUpdateMag`, `maxUpdateMag_eq_zero_iff`,
    `normUpdateIndicator`, `normUpdateIndicator_def`, `normUpdateIndicator_zero`,
    `normUpdateIndicator_nonneg`, `normUpdateIndicator_lt_one`, `normUpdateIndicator_mem_Icc`,
    `normUpdateIndicator_eq_zero_iff`, `strictMonoOn_normUpdateIndicator`,
    `tendsto_normUpdateIndicator_nhdsWithin_zero`, `neighborhoodIndicator`,
    `neighborhoodIndicator_def`, `neighborhoodIndicator_nonneg`, `neighborhoodIndicator_lt_one`,
    `neighborhoodIndicator_mem_Icc`, `neighborhoodIndicator_self`,
    `neighborhoodIndicator_eq_zero_iff`, `shutoffBlend`, `shutoffBlend_def`, `shutoffBlend_zero`,
    `shutoffBlend_nonneg`, `shutoffBlend_lt_one`, `shutoffBlend_mem_Icc`,
    `shutoffBlend_eq_zero_iff`, `strictMonoOn_shutoffBlend_Ici`, `strictMonoOn_shutoffBlend`,
    `tendsto_shutoffBlend_nhdsWithin_zero`, `contDiffOn_shutoffBlend_nat`,
    `contDiffOn_shutoffBlend_Ioc`, `contDiffOn_one_shutoffBlend`, `neighborhoodBlend`,
    `neighborhoodBlend_def`, `neighborhoodBlend_nonneg`, `neighborhoodBlend_lt_one`,
    `neighborhoodBlend_mem_Icc`, `neighborhoodBlend_self`, `neighborhoodBlend_eq_zero_of_eq`,
    `neighborhoodBlend_eq_zero_iff`.
  - Blended redistribution operators: `localBlendedRedistOp`, `localBlendedRedistOp_def`,
    `localBlendedRedistOp_of_mem`, `localBlendedRedistOp_of_notMem`,
    `localBlendedRedistOp_zero_blend`, `localBlendedRedistOp_one_blend`,
    `localBlendedRedistOp_sub_self`, `localBlendedRedistOp_neighborhoodBlend_eq_of_eq`,
    `globalBlendedRedistOp`, `globalBlendedRedistOp_def`, `globalBlendedRedistOp_of_mem`,
    `globalBlendedRedistOp_apply_of_mem`, `globalBlendedRedistOp_of_forall_notMem`,
    `globalBlendedRedistOp_singleton`.
  - Discrete conservation: `sum_smul_localBlendedRedistOp_disjoint`,
    `sum_mul_localBlendedRedistOp_disjoint`, `sum_smul_stateRedistribute_neighborhoodAvg_cluster`,
    `sum_smul_localBlendedRedistOp_cluster`, `sum_mul_localBlendedRedistOp_cluster`,
    `sum_smul_globalBlendedRedistOp`.
  - Algorithmic realization: `umsrdAlgorithmStep`, `umsrdAlgorithmStep_def`,
    `sum_smul_umsrdAlgorithmStep_eq_baseFVUpdate`, `sum_smul_umsrdAlgorithmStep`,
    `umsrdAlgorithmStep_apply_of_zero_update`, `umsrdAlgorithmStep_eq_baseFVUpdate_of_zero_update`,
    `umsrdAlgorithmStep_eq_self_of_zero_flux`.
  - One-small-cell left-merging realizations: `oneSmallCellVol`, `oneSmallCellVol_def`,
    `oneSmallCellVol_self`, `oneSmallCellVol_of_ne`, `monotoneLeftMergingNhbd`,
    `monotoneLeftMergingNhbd_def`, `monotoneLeftUpdateSet`, `monotoneLeftUpdateSet_def`,
    `monotoneLeftWeight`, `monotoneLeftWeight_def`, `srdMonotoneLeftOp`, `srdMonotoneLeftOp_def`,
    `srdMonotoneLeftOp_apply_left`, `srdMonotoneLeftOp_apply_left_real`,
    `srdMonotoneLeftOp_apply_cut`, `srdMonotoneLeftOp_apply_cut_real`,
    `srdMonotoneLeftOp_apply_other`, `srdMonotoneLeftOp_sub_apply_left`,
    `srdMonotoneLeftOp_sub_apply_cut`, `umsrdMonotoneLeftBlendOp`, `umsrdMonotoneLeftBlendOp_def`,
    `umsrdMonotoneLeftBlendOp_apply_other`, `umsrdMonotoneLeftBlendOp_eq_add_smul`,
    `sum_smul_umsrdMonotoneLeftBlendOp_pair`, `sum_mul_umsrdMonotoneLeftBlendOp_pair`,
    `disjointLeftMergingNhbd`, `disjointLeftMergingNhbd_def`, `disjointLeftUpdateSet`,
    `disjointLeftUpdateSet_def`, `disjointLeftWeight`, `disjointLeftWeight_def`,
    `srdDisjointLeftOp`, `srdDisjointLeftOp_def`, `srdDisjointLeftOp_apply_left`,
    `srdDisjointLeftOp_apply_left_real`, `srdDisjointLeftOp_apply_cut`,
    `srdDisjointLeftOp_apply_cut_real`, `srdDisjointLeftOp_apply_other`,
    `srdDisjointLeftOp_sub_apply_left`, `srdDisjointLeftOp_sub_apply_cut`,
    `umsrdDisjointLeftBlendOp`, `umsrdDisjointLeftBlendOp_def`,
    `umsrdDisjointLeftBlendOp_apply_other`, `umsrdDisjointLeftBlendOp_eq_add_smul`,
    `sum_smul_umsrdDisjointLeftBlendOp_pair`, `sum_mul_umsrdDisjointLeftBlendOp_pair`.

## Source correspondence

- `umsrd_draft_v1.tex`:
  - `\eqref{eq:fv-update}`: `baseFVUpdate`, `baseFVUpdate_eq_self_of_sum_eq_zero`,
    `baseFVUpdate_eq_self_iff`, `sum_smul_baseFVUpdate_eq`.
  - `\eqref{eq:Qhat}` and `\eqref{eq:SRD-op}`: `weightedNeighborhoodVol`, `neighborhoodAvg`,
    `stateRedistribute`, `localSRDOp`, `localSRDOp_const`.
  - `\eqref{eq:DUmax}`: `maxUpdateMag`, `maxUpdateMag_eq_sup'`, `exists_mem_eq_maxUpdateMag`,
    `maxUpdateMag_eq_zero_iff`.
  - `\eqref{eq:eta}`: `normUpdateIndicator`, `neighborhoodIndicator`,
    `strictMonoOn_normUpdateIndicator`, `tendsto_normUpdateIndicator_nhdsWithin_zero`,
    `neighborhoodIndicator_eq_zero_iff`.
  - `\eqref{eq:shutoff}`: `shutoffBlend`, `neighborhoodBlend`, `strictMonoOn_shutoffBlend`,
    `tendsto_shutoffBlend_nhdsWithin_zero`, `contDiffOn_shutoffBlend_nat`,
    `contDiffOn_shutoffBlend_Ioc`, `contDiffOn_one_shutoffBlend`,
    `neighborhoodBlend_eq_zero_iff`.
  - `\eqref{eq:Rj}`, `\eqref{eq:UMSRD-update}`, and `\eqref{eq:perturbation}`:
    `localBlendedRedistOp`, `localBlendedRedistOp_sub_self`,
    `localBlendedRedistOp_neighborhoodBlend_eq_of_eq`, `globalBlendedRedistOp`.
  - `\label{prop:conservation}`: `sum_smul_localBlendedRedistOp_disjoint`,
    `sum_mul_localBlendedRedistOp_disjoint`, `sum_smul_localBlendedRedistOp_cluster`,
    `sum_mul_localBlendedRedistOp_cluster`, `sum_smul_globalBlendedRedistOp`.
  - `\label{alg:umsrd}`: `umsrdAlgorithmStep`, `sum_smul_umsrdAlgorithmStep`,
    `umsrdAlgorithmStep_apply_of_zero_update`, `umsrdAlgorithmStep_eq_baseFVUpdate_of_zero_update`,
    `umsrdAlgorithmStep_eq_self_of_zero_flux`.
  - One-small-cell left-merging configurations: `oneSmallCellVol`,
    `srdMonotoneLeftOp`, `umsrdMonotoneLeftBlendOp`, `srdDisjointLeftOp`,
    `umsrdDisjointLeftBlendOp`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2605_04863

open NumericalAnalysis.FiniteVolume

/-! ### 1. Base Finite-Volume Update -/

section BaseFVUpdate

variable {ι φ E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Base explicit finite-volume update
$U^*_i = U_i - (\Delta t / V_i) \sum_{f \in \partial I_i} F_{i, f}$ over cell faces `faces i`,
timestep `dt`, cell volumes `V`, and numerical face fluxes `F`. -/
noncomputable def baseFVUpdate (faces : ι → Finset φ) (dt : ℝ) (V : ι → ℝ)
    (F : ι → φ → E) (U : ι → E) (i : ι) : E :=
  U i - (dt / V i) • ∑ f ∈ faces i, F i f

/-- Definitional unfolding of `baseFVUpdate`. -/
theorem baseFVUpdate_def (faces : ι → Finset φ) (dt : ℝ) (V : ι → ℝ)
    (F : ι → φ → E) (U : ι → E) (i : ι) :
    baseFVUpdate faces dt V F U i = U i - (dt / V i) • ∑ f ∈ faces i, F i f := rfl

/-- With zero timestep `dt = 0`, `baseFVUpdate` leaves every cell state unchanged. -/
@[simp, grind =]
theorem baseFVUpdate_zero_dt (faces : ι → Finset φ) (V : ι → ℝ)
    (F : ι → φ → E) (U : ι → E) (i : ι) :
    baseFVUpdate faces 0 V F U i = U i := by
  simp [baseFVUpdate_def]

/-- Zero net face flux `∑ f ∈ faces i, F i f = 0` leaves cell `i` unchanged under
`baseFVUpdate`. -/
theorem baseFVUpdate_eq_self_of_sum_eq_zero {faces : ι → Finset φ} {dt : ℝ} {V : ι → ℝ}
    {F : ι → φ → E} {U : ι → E} {i : ι} (hF : ∑ f ∈ faces i, F i f = 0) :
    baseFVUpdate faces dt V F U i = U i := by
  simp [baseFVUpdate_def, hF]

/-- Over a torsion-free real module, for nonzero timestep `dt ≠ 0` and cell volume `V i ≠ 0`,
`baseFVUpdate` fixes cell `i` if and only if the net numerical face flux vanishes. -/
theorem baseFVUpdate_eq_self_iff [Module.IsTorsionFree ℝ E] {faces : ι → Finset φ}
    {dt : ℝ} {V : ι → ℝ} {F : ι → φ → E} {U : ι → E} {i : ι}
    (hdt : dt ≠ 0) (hV : V i ≠ 0) :
    baseFVUpdate faces dt V F U i = U i ↔ ∑ f ∈ faces i, F i f = 0 := by
  rw [baseFVUpdate_def, sub_eq_self, smul_eq_zero_iff_right (div_ne_zero hdt hV)]

/-- Global discrete conservation of `baseFVUpdate` when cell volumes are nonzero and total
numerical face fluxes cancel across the mesh (`∑ i, ∑ f ∈ faces i, F i f = 0`). -/
theorem sum_smul_baseFVUpdate_eq [Fintype ι] {faces : ι → Finset φ} {dt : ℝ} {V : ι → ℝ}
    {F : ι → φ → E} (hV : ∀ i, V i ≠ 0) (hF : ∑ i : ι, ∑ f ∈ faces i, F i f = 0)
    (U : ι → E) :
    ∑ i : ι, V i • baseFVUpdate faces dt V F U i = ∑ i : ι, V i • U i := by
  have hcell : ∀ i : ι, V i • baseFVUpdate faces dt V F U i =
      V i • U i - dt • ∑ f ∈ faces i, F i f := fun i ↦ by
    rw [baseFVUpdate_def, smul_sub, smul_smul, mul_div_cancel₀ dt (hV i)]
  simp_rw [hcell]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hF, smul_zero, sub_zero]

end BaseFVUpdate

/-! ### 2. Neighborhood-Localized SRD Operator -/

section LocalSRDOp

variable {ι E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Neighborhood-localized weighted state redistribution operator $S_j$, applying
`stateRedistribute W w (neighborhoodAvg M w V UStar)` on cells `i ∈ M j` and acting as the
identity outside `M j`. -/
noncomputable def localSRDOp [DecidableEq ι] (M W : ι → Finset ι) (w : ι → ι → ℝ)
    (V : ι → ℝ) (j : ι) (UStar : ι → E) (i : ι) : E :=
  if i ∈ M j then stateRedistribute W w (neighborhoodAvg M w V UStar) i else UStar i

/-- Definitional unfolding of `localSRDOp`. -/
theorem localSRDOp_def [DecidableEq ι] (M W : ι → Finset ι) (w : ι → ι → ℝ)
    (V : ι → ℝ) (j : ι) (UStar : ι → E) (i : ι) :
    localSRDOp M W w V j UStar i =
      if i ∈ M j then stateRedistribute W w (neighborhoodAvg M w V UStar) i else UStar i := rfl

@[simp, grind =]
theorem localSRDOp_of_mem [DecidableEq ι] {M W : ι → Finset ι} {w : ι → ι → ℝ} {V : ι → ℝ}
    {j : ι} {UStar : ι → E} {i : ι} (hi : i ∈ M j) :
    localSRDOp M W w V j UStar i =
      stateRedistribute W w (neighborhoodAvg M w V UStar) i := by
  simp [localSRDOp_def, hi]

@[simp, grind =]
theorem localSRDOp_of_notMem [DecidableEq ι] {M W : ι → Finset ι} {w : ι → ι → ℝ} {V : ι → ℝ}
    {j : ι} {UStar : ι → E} {i : ι} (hi : i ∉ M j) :
    localSRDOp M W w V j UStar i = UStar i := by
  simp [localSRDOp_def, hi]

/-- Constant-state reproduction of `localSRDOp` when redistribution weights on `W m` sum to `1`
and referenced neighborhood volumes are nonzero for every `m ∈ M j`. -/
theorem localSRDOp_const [DecidableEq ι] {M W : ι → Finset ι} {w : ι → ι → ℝ} {V : ι → ℝ}
    {j : ι} (hw : ∀ m ∈ M j, ∑ k ∈ W m, w m k = 1)
    (hV : ∀ m ∈ M j, ∀ k ∈ W m, weightedNeighborhoodVol M w V k ≠ 0) (c : E) (i : ι) :
    localSRDOp M W w V j (fun _ ↦ c) i = c := by
  by_cases hi : i ∈ M j
  · rw [localSRDOp_of_mem hi, stateRedistribute_def]
    calc
      ∑ k ∈ W i, w i k • neighborhoodAvg M w V (fun _ ↦ c) k
        = ∑ k ∈ W i, w i k • c :=
          Finset.sum_congr rfl fun k hk ↦ by rw [neighborhoodAvg_const (hV i hi k hk)]
      _ = (∑ k ∈ W i, w i k) • c := by rw [Finset.sum_smul]
      _ = c := by rw [hw i hi, one_smul]
  · exact localSRDOp_of_notMem hi

end LocalSRDOp

/-! ### 3. Update-Magnitude Indicator, Normalized Indicator, and Shut-Off Blending -/

section ScalarIndicatorsAndBlending

/-- Normalized scalar update indicator $\eta(\delta) = \delta / (\varepsilon + \delta)$ with
regularization parameter `ε`. -/
noncomputable def normUpdateIndicator (ε δ : ℝ) : ℝ :=
  δ / (ε + δ)

/-- Definitional unfolding of `normUpdateIndicator`. -/
theorem normUpdateIndicator_def (ε δ : ℝ) :
    normUpdateIndicator ε δ = δ / (ε + δ) := rfl

@[simp, grind =]
theorem normUpdateIndicator_zero (ε : ℝ) :
    normUpdateIndicator ε 0 = 0 := by
  simp [normUpdateIndicator_def]

/-- Nonnegativity of `normUpdateIndicator ε δ` for `0 < ε` and `0 ≤ δ`. -/
theorem normUpdateIndicator_nonneg {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    0 ≤ normUpdateIndicator ε δ := by
  rw [normUpdateIndicator_def]
  exact div_nonneg hδ (by linarith)

/-- Strict upper bound `normUpdateIndicator ε δ < 1` for `0 < ε` and `0 ≤ δ`. -/
theorem normUpdateIndicator_lt_one {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    normUpdateIndicator ε δ < 1 := by
  rw [normUpdateIndicator_def, div_lt_one (by linarith)]
  linarith

/-- Membership of `normUpdateIndicator ε δ` in `[0, 1]` for `0 < ε` and `0 ≤ δ`. -/
theorem normUpdateIndicator_mem_Icc {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    normUpdateIndicator ε δ ∈ Set.Icc 0 1 :=
  ⟨normUpdateIndicator_nonneg hε hδ, (normUpdateIndicator_lt_one hε hδ).le⟩

/-- For `0 < ε` and `0 ≤ δ`, `normUpdateIndicator ε δ` vanishes if and only if `δ = 0`. -/
theorem normUpdateIndicator_eq_zero_iff {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    normUpdateIndicator ε δ = 0 ↔ δ = 0 := by
  rw [normUpdateIndicator_def, div_eq_zero_iff]
  have hpos : ε + δ ≠ 0 := by linarith
  tauto

/-- Strict monotonicity of `δ ↦ normUpdateIndicator ε δ` on `[0, ∞)` for `0 < ε`. -/
theorem strictMonoOn_normUpdateIndicator {ε : ℝ} (hε : 0 < ε) :
    StrictMonoOn (normUpdateIndicator ε) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  rw [normUpdateIndicator_def, normUpdateIndicator_def,
    div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- For any strictly positive update magnitude `0 < δ`, `normUpdateIndicator ε δ → 1` as
`ε → 0⁺`. -/
theorem tendsto_normUpdateIndicator_nhdsWithin_zero {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun ε ↦ normUpdateIndicator ε δ) (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun ε : ℝ ↦ δ / (ε + δ)) 0 :=
    continuousAt_const.div (continuousAt_id.add continuousAt_const) (by linarith)
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ normUpdateIndicator ε δ) (𝓝 0) (𝓝 1) := by
    simpa [normUpdateIndicator_def, div_self hδ.ne'] using hcont.tendsto
  exact tendsto_nhdsWithin_of_tendsto_nhds hlim

/-- Smooth shut-off blending function $s(\eta) = \eta^p / (\eta^p + \tau^p)$ parameterized by
exponent `p` and threshold `τ`. -/
noncomputable def shutoffBlend (p τ η : ℝ) : ℝ :=
  η ^ p / (η ^ p + τ ^ p)

/-- Definitional unfolding of `shutoffBlend`. -/
theorem shutoffBlend_def (p τ η : ℝ) :
    shutoffBlend p τ η = η ^ p / (η ^ p + τ ^ p) := rfl

@[simp, grind =]
theorem shutoffBlend_zero {p : ℝ} (hp : 0 < p) (τ : ℝ) :
    shutoffBlend p τ 0 = 0 := by
  rw [shutoffBlend_def, Real.zero_rpow hp.ne', zero_div]

/-- Nonnegativity of `shutoffBlend p τ η` for `0 < τ` and `0 ≤ η`. -/
theorem shutoffBlend_nonneg {p τ η : ℝ} (hτ : 0 < τ) (hη : 0 ≤ η) :
    0 ≤ shutoffBlend p τ η := by
  rw [shutoffBlend_def]
  have hηp : 0 ≤ η ^ p := Real.rpow_nonneg hη p
  have hτp : 0 < τ ^ p := Real.rpow_pos_of_pos hτ p
  exact div_nonneg hηp (by linarith)

/-- Strict upper bound `shutoffBlend p τ η < 1` for `0 < τ` and `0 ≤ η`. -/
theorem shutoffBlend_lt_one {p τ η : ℝ} (hτ : 0 < τ) (hη : 0 ≤ η) :
    shutoffBlend p τ η < 1 := by
  rw [shutoffBlend_def]
  have hηp : 0 ≤ η ^ p := Real.rpow_nonneg hη p
  have hτp : 0 < τ ^ p := Real.rpow_pos_of_pos hτ p
  rw [div_lt_one (by linarith)]
  linarith

/-- Membership of `shutoffBlend p τ η` in `[0, 1]` for `0 < τ` and `0 ≤ η`. -/
theorem shutoffBlend_mem_Icc {p τ η : ℝ} (hτ : 0 < τ) (hη : 0 ≤ η) :
    shutoffBlend p τ η ∈ Set.Icc 0 1 :=
  ⟨shutoffBlend_nonneg hτ hη, (shutoffBlend_lt_one hτ hη).le⟩

/-- For `0 < p`, `0 < τ`, and `0 ≤ η`, `shutoffBlend p τ η = 0` if and only if `η = 0`. -/
theorem shutoffBlend_eq_zero_iff {p τ η : ℝ} (hp : 0 < p) (hτ : 0 < τ) (hη : 0 ≤ η) :
    shutoffBlend p τ η = 0 ↔ η = 0 := by
  rw [shutoffBlend_def, div_eq_zero_iff]
  have hηp : 0 ≤ η ^ p := Real.rpow_nonneg hη p
  have hτp : 0 < τ ^ p := Real.rpow_pos_of_pos hτ p
  have hden : η ^ p + τ ^ p ≠ 0 := by linarith
  simp only [hden, or_false]
  exact Real.rpow_eq_zero hη hp.ne'

/-- Strict monotonicity of `η ↦ shutoffBlend p τ η` on `[0, ∞)` for `0 < p` and `0 < τ`. -/
theorem strictMonoOn_shutoffBlend_Ici {p τ : ℝ} (hp : 0 < p) (hτ : 0 < τ) :
    StrictMonoOn (shutoffBlend p τ) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx p
  have hyp : 0 ≤ y ^ p := Real.rpow_nonneg hy p
  have hlt : x ^ p < y ^ p := Real.rpow_lt_rpow hx hxy hp
  have hτp : 0 < τ ^ p := Real.rpow_pos_of_pos hτ p
  rw [shutoffBlend_def, shutoffBlend_def, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Strict monotonicity of `η ↦ shutoffBlend p τ η` on `[0, 1]` for `1 ≤ p` and `0 < τ`. -/
theorem strictMonoOn_shutoffBlend {p τ : ℝ} (hp : 1 ≤ p) (hτ : 0 < τ) :
    StrictMonoOn (shutoffBlend p τ) (Set.Icc 0 1) :=
  (strictMonoOn_shutoffBlend_Ici (lt_of_lt_of_le zero_lt_one hp) hτ).mono Set.Icc_subset_Ici_self

/-- For `0 < p` and `0 < η`, `shutoffBlend p τ η → 1` as `τ → 0⁺`. -/
theorem tendsto_shutoffBlend_nhdsWithin_zero {p η : ℝ} (hp : 0 < p) (hη : 0 < η) :
    Filter.Tendsto (fun τ ↦ shutoffBlend p τ η) (𝓝[>] 0) (𝓝 1) := by
  have hηp : 0 < η ^ p := Real.rpow_pos_of_pos hη p
  have hcont_rpow : ContinuousAt (fun τ : ℝ ↦ τ ^ p) 0 :=
    Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  have hcont : ContinuousAt (fun τ : ℝ ↦ η ^ p / (η ^ p + τ ^ p)) 0 :=
    continuousAt_const.div (continuousAt_const.add hcont_rpow) (by
      rw [Real.zero_rpow hp.ne', add_zero]
      exact hηp.ne')
  have hlim : Filter.Tendsto (fun τ : ℝ ↦ shutoffBlend p τ η) (𝓝 0) (𝓝 1) := by
    simpa [shutoffBlend_def, Real.zero_rpow hp.ne', div_self hηp.ne'] using hcont.tendsto
  exact tendsto_nhdsWithin_of_tendsto_nhds hlim

/-- For any natural exponent `k : ℕ` and threshold `0 < τ`, `shutoffBlend (k : ℝ) τ` is `C^∞` on
`[0, 1]`. -/
theorem contDiffOn_shutoffBlend_nat (k : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ContDiffOn ℝ ⊤ (shutoffBlend (k : ℝ) τ) (Set.Icc 0 1) := by
  have heq : shutoffBlend (k : ℝ) τ = fun η : ℝ ↦ η ^ k / (η ^ k + τ ^ (k : ℝ)) := by
    ext η
    simp [shutoffBlend_def, Real.rpow_natCast]
  rw [heq]
  have hpow : ContDiffOn ℝ ⊤ (fun η : ℝ ↦ η ^ k) (Set.Icc 0 1) :=
    (contDiff_id.pow k).contDiffOn
  exact hpow.div (hpow.add contDiffOn_const) fun η hη ↦ by
    have hηk : 0 ≤ η ^ k := pow_nonneg hη.1 k
    have hτk : 0 < τ ^ (k : ℝ) := Real.rpow_pos_of_pos hτ k
    linarith

/-- For any real exponent `p : ℝ` and threshold `0 < τ`, `shutoffBlend p τ` is `C^∞` on
`(0, 1]`. -/
theorem contDiffOn_shutoffBlend_Ioc (p : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ContDiffOn ℝ ⊤ (shutoffBlend p τ) (Set.Ioc 0 1) := by
  have hrpow : ContDiffOn ℝ ⊤ (fun η : ℝ ↦ η ^ p) (Set.Ioc 0 1) := fun η hη ↦
    (Real.contDiffAt_rpow_const_of_ne hη.1.ne').contDiffWithinAt
  change ContDiffOn ℝ ⊤ (fun η : ℝ ↦ η ^ p / (η ^ p + τ ^ p)) (Set.Ioc 0 1)
  exact hrpow.div (hrpow.add contDiffOn_const) fun η hη ↦ by
    have hηp : 0 < η ^ p := Real.rpow_pos_of_pos hη.1 p
    have hτp : 0 < τ ^ p := Real.rpow_pos_of_pos hτ p
    linarith

/-- For any real exponent `1 ≤ p` and threshold `0 < τ`, `shutoffBlend p τ` is `C^1` on `[0, 1]`.
-/
theorem contDiffOn_one_shutoffBlend {p τ : ℝ} (hp : 1 ≤ p) (hτ : 0 < τ) :
    ContDiffOn ℝ 1 (shutoffBlend p τ) (Set.Icc 0 1) := by
  have hrpow : ContDiffOn ℝ 1 (fun η : ℝ ↦ η ^ p) (Set.Icc 0 1) :=
    (Real.contDiff_rpow_const_of_le (n := 1) (by simpa using hp)).contDiffOn
  change ContDiffOn ℝ 1 (fun η : ℝ ↦ η ^ p / (η ^ p + τ ^ p)) (Set.Icc 0 1)
  exact hrpow.div (hrpow.add contDiffOn_const) fun η hη ↦ by
    have hηp : 0 ≤ η ^ p := Real.rpow_nonneg hη.1 p
    have hτp : 0 < τ ^ p := Real.rpow_pos_of_pos hτ p
    linarith

end ScalarIndicatorsAndBlending

section NeighborhoodIndicatorsAndBlending

variable {ι E : Type*} [NormedAddCommGroup E]

/-- Maximum update norm $\Delta U_{\max, j} = \max_{i \in M_j} \|U^*_i - U^n_i\|$ across the
merging neighborhood `M j` (equal to `0` when `M j` is empty). -/
noncomputable def maxUpdateMag (M : ι → Finset ι) (Un UStar : ι → E) (j : ι) : ℝ :=
  ↑((M j).sup fun i ↦ ‖UStar i - Un i‖₊)

/-- Definitional unfolding of `maxUpdateMag`. -/
theorem maxUpdateMag_def (M : ι → Finset ι) (Un UStar : ι → E) (j : ι) :
    maxUpdateMag M Un UStar j = ↑((M j).sup fun i ↦ ‖UStar i - Un i‖₊) := rfl

/-- Nonnegativity of `maxUpdateMag`. -/
theorem maxUpdateMag_nonneg (M : ι → Finset ι) (Un UStar : ι → E) (j : ι) :
    0 ≤ maxUpdateMag M Un UStar j :=
  NNReal.coe_nonneg _

@[simp, grind =]
theorem maxUpdateMag_self (M : ι → Finset ι) (Un : ι → E) (j : ι) :
    maxUpdateMag M Un Un j = 0 := by
  simp [maxUpdateMag_def]

/-- On a nonempty neighborhood `M j`, `maxUpdateMag` agrees with `Finset.sup'` of the cellwise
update norms `‖UStar i - Un i‖`. -/
theorem maxUpdateMag_eq_sup' {M : ι → Finset ι} (Un UStar : ι → E) {j : ι}
    (hM : (M j).Nonempty) :
    maxUpdateMag M Un UStar j = (M j).sup' hM fun i ↦ ‖UStar i - Un i‖ := by
  rw [maxUpdateMag_def, ← Finset.sup'_eq_sup hM]
  exact Finset.apply_sup'_eq_sup'_comp hM NNReal.toReal fun _ _ ↦ NNReal.coe_max _ _

/-- Every cell `i ∈ M j` has update norm bounded by `maxUpdateMag M Un UStar j`. -/
theorem norm_sub_le_maxUpdateMag {M : ι → Finset ι} (Un UStar : ι → E) {j i : ι}
    (hi : i ∈ M j) :
    ‖UStar i - Un i‖ ≤ maxUpdateMag M Un UStar j := by
  rw [maxUpdateMag_def]
  exact_mod_cast Finset.le_sup (f := fun m ↦ ‖UStar m - Un m‖₊) hi

/-- On a nonempty neighborhood `M j`, some cell `i ∈ M j` attains `maxUpdateMag M Un UStar j`. -/
theorem exists_mem_eq_maxUpdateMag {M : ι → Finset ι} (Un UStar : ι → E) {j : ι}
    (hM : (M j).Nonempty) :
    ∃ i ∈ M j, ‖UStar i - Un i‖ = maxUpdateMag M Un UStar j := by
  rw [maxUpdateMag_eq_sup' Un UStar hM]
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hM fun m ↦ ‖UStar m - Un m‖
  exact ⟨i, hi, heq.symm⟩

@[simp, grind =]
theorem maxUpdateMag_eq_zero_iff {M : ι → Finset ι} {Un UStar : ι → E} {j : ι} :
    maxUpdateMag M Un UStar j = 0 ↔ ∀ i ∈ M j, UStar i = Un i := by
  rw [maxUpdateMag_def, NNReal.coe_eq_zero, ← bot_eq_zero, Finset.sup_eq_bot_iff]
  simp [sub_eq_zero]

/-- Neighborhood normalized update indicator
$\eta_j = \Delta U_{\max, j} / (\varepsilon + \Delta U_{\max, j})$. -/
noncomputable def neighborhoodIndicator (M : ι → Finset ι) (ε : ℝ) (Un UStar : ι → E)
    (j : ι) : ℝ :=
  normUpdateIndicator ε (maxUpdateMag M Un UStar j)

/-- Definitional unfolding of `neighborhoodIndicator`. -/
theorem neighborhoodIndicator_def (M : ι → Finset ι) (ε : ℝ) (Un UStar : ι → E) (j : ι) :
    neighborhoodIndicator M ε Un UStar j =
      normUpdateIndicator ε (maxUpdateMag M Un UStar j) := rfl

/-- Nonnegativity of `neighborhoodIndicator` for `0 < ε`. -/
theorem neighborhoodIndicator_nonneg {M : ι → Finset ι} {ε : ℝ} (hε : 0 < ε)
    (Un UStar : ι → E) (j : ι) :
    0 ≤ neighborhoodIndicator M ε Un UStar j :=
  normUpdateIndicator_nonneg hε (maxUpdateMag_nonneg M Un UStar j)

/-- Strict upper bound `neighborhoodIndicator < 1` for `0 < ε`. -/
theorem neighborhoodIndicator_lt_one {M : ι → Finset ι} {ε : ℝ} (hε : 0 < ε)
    (Un UStar : ι → E) (j : ι) :
    neighborhoodIndicator M ε Un UStar j < 1 :=
  normUpdateIndicator_lt_one hε (maxUpdateMag_nonneg M Un UStar j)

/-- Membership of `neighborhoodIndicator` in `[0, 1]` for `0 < ε`. -/
theorem neighborhoodIndicator_mem_Icc {M : ι → Finset ι} {ε : ℝ} (hε : 0 < ε)
    (Un UStar : ι → E) (j : ι) :
    neighborhoodIndicator M ε Un UStar j ∈ Set.Icc 0 1 :=
  normUpdateIndicator_mem_Icc hε (maxUpdateMag_nonneg M Un UStar j)

@[simp, grind =]
theorem neighborhoodIndicator_self (M : ι → Finset ι) (ε : ℝ) (Un : ι → E) (j : ι) :
    neighborhoodIndicator M ε Un Un j = 0 := by
  simp [neighborhoodIndicator_def]

/-- For `0 < ε`, `neighborhoodIndicator` vanishes if and only if `UStar i = Un i` for all
`i ∈ M j`. -/
theorem neighborhoodIndicator_eq_zero_iff {M : ι → Finset ι} {ε : ℝ} (hε : 0 < ε)
    {Un UStar : ι → E} {j : ι} :
    neighborhoodIndicator M ε Un UStar j = 0 ↔ ∀ i ∈ M j, UStar i = Un i := by
  rw [neighborhoodIndicator_def,
    normUpdateIndicator_eq_zero_iff hε (maxUpdateMag_nonneg M Un UStar j),
    maxUpdateMag_eq_zero_iff]

/-- Neighborhood shut-off blending parameter $s_j = \eta_j^p / (\eta_j^p + \tau^p)$. -/
noncomputable def neighborhoodBlend (M : ι → Finset ι) (p τ ε : ℝ) (Un UStar : ι → E)
    (j : ι) : ℝ :=
  shutoffBlend p τ (neighborhoodIndicator M ε Un UStar j)

/-- Definitional unfolding of `neighborhoodBlend`. -/
theorem neighborhoodBlend_def (M : ι → Finset ι) (p τ ε : ℝ) (Un UStar : ι → E) (j : ι) :
    neighborhoodBlend M p τ ε Un UStar j =
      shutoffBlend p τ (neighborhoodIndicator M ε Un UStar j) := rfl

/-- Nonnegativity of `neighborhoodBlend` for `0 < τ` and `0 < ε`. -/
theorem neighborhoodBlend_nonneg {M : ι → Finset ι} {p τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε)
    (Un UStar : ι → E) (j : ι) :
    0 ≤ neighborhoodBlend M p τ ε Un UStar j :=
  shutoffBlend_nonneg hτ (neighborhoodIndicator_nonneg hε Un UStar j)

/-- Strict upper bound `neighborhoodBlend < 1` for `0 < τ` and `0 < ε`. -/
theorem neighborhoodBlend_lt_one {M : ι → Finset ι} {p τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε)
    (Un UStar : ι → E) (j : ι) :
    neighborhoodBlend M p τ ε Un UStar j < 1 :=
  shutoffBlend_lt_one hτ (neighborhoodIndicator_nonneg hε Un UStar j)

/-- Membership of `neighborhoodBlend` in `[0, 1]` for `0 < τ` and `0 < ε`. -/
theorem neighborhoodBlend_mem_Icc {M : ι → Finset ι} {p τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε)
    (Un UStar : ι → E) (j : ι) :
    neighborhoodBlend M p τ ε Un UStar j ∈ Set.Icc 0 1 :=
  shutoffBlend_mem_Icc hτ (neighborhoodIndicator_nonneg hε Un UStar j)

@[simp, grind =]
theorem neighborhoodBlend_self {p : ℝ} (hp : 0 < p) (M : ι → Finset ι) (τ ε : ℝ)
    (Un : ι → E) (j : ι) :
    neighborhoodBlend M p τ ε Un Un j = 0 := by
  simp [neighborhoodBlend_def, hp]

/-- When all updates in `M j` vanish (`∀ i ∈ M j, UStar i = Un i`) and `0 < p`,
`neighborhoodBlend` is identically `0`. -/
theorem neighborhoodBlend_eq_zero_of_eq {M : ι → Finset ι} {p : ℝ} (hp : 0 < p) (τ ε : ℝ)
    {Un UStar : ι → E} {j : ι} (hEq : ∀ i ∈ M j, UStar i = Un i) :
    neighborhoodBlend M p τ ε Un UStar j = 0 := by
  rw [neighborhoodBlend_def, neighborhoodIndicator_def, maxUpdateMag_eq_zero_iff.mpr hEq,
    normUpdateIndicator_zero, shutoffBlend_zero hp]

/-- For `0 < p`, `0 < τ`, and `0 < ε`, `neighborhoodBlend` vanishes if and only if
`UStar i = Un i` for all `i ∈ M j`. -/
theorem neighborhoodBlend_eq_zero_iff {M : ι → Finset ι} {p τ ε : ℝ}
    (hp : 0 < p) (hτ : 0 < τ) (hε : 0 < ε) {Un UStar : ι → E} {j : ι} :
    neighborhoodBlend M p τ ε Un UStar j = 0 ↔ ∀ i ∈ M j, UStar i = Un i := by
  rw [neighborhoodBlend_def,
    shutoffBlend_eq_zero_iff hp hτ (neighborhoodIndicator_nonneg hε Un UStar j),
    neighborhoodIndicator_eq_zero_iff hε]

end NeighborhoodIndicatorsAndBlending

/-! ### 4. Blended Redistribution Operators -/

section BlendedRedistOperators

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Local blended redistribution operator $R_j(s) = (1 - s)\,\mathrm{Id} + s\,S_j$ on merging
neighborhood `M j`. -/
noncomputable def localBlendedRedistOp [DecidableEq ι] (M W : ι → Finset ι)
    (w : ι → ι → ℝ) (V : ι → ℝ) (j : ι) (s : ℝ) (UStar : ι → E) (i : ι) : E :=
  (1 - s) • UStar i + s • localSRDOp M W w V j UStar i

/-- Definitional unfolding of `localBlendedRedistOp`. -/
theorem localBlendedRedistOp_def [DecidableEq ι] (M W : ι → Finset ι)
    (w : ι → ι → ℝ) (V : ι → ℝ) (j : ι) (s : ℝ) (UStar : ι → E) (i : ι) :
    localBlendedRedistOp M W w V j s UStar i =
      (1 - s) • UStar i + s • localSRDOp M W w V j UStar i := rfl

@[simp, grind =]
theorem localBlendedRedistOp_of_mem [DecidableEq ι] {M W : ι → Finset ι} {w : ι → ι → ℝ}
    {V : ι → ℝ} {j : ι} {s : ℝ} {UStar : ι → E} {i : ι} (hi : i ∈ M j) :
    localBlendedRedistOp M W w V j s UStar i =
      (1 - s) • UStar i + s • stateRedistribute W w (neighborhoodAvg M w V UStar) i := by
  rw [localBlendedRedistOp_def, localSRDOp_of_mem hi]

@[simp, grind =]
theorem localBlendedRedistOp_of_notMem [DecidableEq ι] {M W : ι → Finset ι} {w : ι → ι → ℝ}
    {V : ι → ℝ} {j : ι} {s : ℝ} {UStar : ι → E} {i : ι} (hi : i ∉ M j) :
    localBlendedRedistOp M W w V j s UStar i = UStar i := by
  rw [localBlendedRedistOp_def, localSRDOp_of_notMem hi]
  module

@[simp, grind =]
theorem localBlendedRedistOp_zero_blend [DecidableEq ι] (M W : ι → Finset ι)
    (w : ι → ι → ℝ) (V : ι → ℝ) (j : ι) (UStar : ι → E) (i : ι) :
    localBlendedRedistOp M W w V j 0 UStar i = UStar i := by
  simp [localBlendedRedistOp_def]

@[simp, grind =]
theorem localBlendedRedistOp_one_blend [DecidableEq ι] (M W : ι → Finset ι)
    (w : ι → ι → ℝ) (V : ι → ℝ) (j : ι) (UStar : ι → E) (i : ι) :
    localBlendedRedistOp M W w V j 1 UStar i = localSRDOp M W w V j UStar i := by
  simp [localBlendedRedistOp_def]

/-- Perturbation identity $R_j(s) U - U = s (S_j U - U)$ expressing blended redistribution as an
`s`-scaled perturbation of the base state field. -/
theorem localBlendedRedistOp_sub_self [DecidableEq ι] (M W : ι → Finset ι)
    (w : ι → ι → ℝ) (V : ι → ℝ) (j : ι) (s : ℝ) (UBase : ι → E) (i : ι) :
    localBlendedRedistOp M W w V j s UBase i - UBase i =
      s • (localSRDOp M W w V j UBase i - UBase i) := by
  rw [localBlendedRedistOp_def]
  module

/-- Global blended redistribution operator across a finite set `J` of active merging
neighborhoods, adding `s j • (stateRedistribute W w (neighborhoodAvg M w V UStar) i - UStar i)`
over active neighborhoods `j ∈ J` containing cell `i`. -/
noncomputable def globalBlendedRedistOp [DecidableEq ι] (J : Finset ι) (M W : ι → Finset ι)
    (w : ι → ι → ℝ) (V s : ι → ℝ) (UStar : ι → E) (i : ι) : E :=
  UStar i +
    ∑ j ∈ J with i ∈ M j,
      s j • (stateRedistribute W w (neighborhoodAvg M w V UStar) i - UStar i)

/-- Definitional unfolding of `globalBlendedRedistOp`. -/
theorem globalBlendedRedistOp_def [DecidableEq ι] (J : Finset ι) (M W : ι → Finset ι)
    (w : ι → ι → ℝ) (V s : ι → ℝ) (UStar : ι → E) (i : ι) :
    globalBlendedRedistOp J M W w V s UStar i =
      UStar i +
        ∑ j ∈ J with i ∈ M j,
          s j • (stateRedistribute W w (neighborhoodAvg M w V UStar) i - UStar i) := rfl

/-- When the active neighborhoods `{M j}_{j ∈ J}` are pairwise disjoint, `globalBlendedRedistOp`
reduces on any cell `i ∈ M j` (`j ∈ J`) to `localBlendedRedistOp M W w V j (s j)`. -/
theorem globalBlendedRedistOp_of_mem [DecidableEq ι] {J : Finset ι} {M W : ι → Finset ι}
    {w : ι → ι → ℝ} {V s : ι → ℝ} (hJ : (J : Set ι).PairwiseDisjoint M)
    {j : ι} (hj : j ∈ J) {i : ι} (hi : i ∈ M j) (UStar : ι → E) :
    globalBlendedRedistOp J M W w V s UStar i =
      localBlendedRedistOp M W w V j (s j) UStar i := by
  have hfilt : {j' ∈ J | i ∈ M j'} = {j} := by
    ext j'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hj', hi'⟩ ↦ ?_, fun h ↦ h ▸ ⟨hj, hi⟩⟩
    by_contra hne
    exact Finset.not_disjoint_iff.mpr ⟨i, hi', hi⟩ (hJ hj' hj hne)
  rw [globalBlendedRedistOp_def, hfilt, Finset.sum_singleton, localBlendedRedistOp_of_mem hi]
  module

/-- Explicit component formula for `globalBlendedRedistOp` on `i ∈ M j` (`j ∈ J`) when
`{M j}_{j ∈ J}` are pairwise disjoint. -/
theorem globalBlendedRedistOp_apply_of_mem [DecidableEq ι] {J : Finset ι} {M W : ι → Finset ι}
    {w : ι → ι → ℝ} {V s : ι → ℝ} (hJ : (J : Set ι).PairwiseDisjoint M)
    {j : ι} (hj : j ∈ J) {i : ι} (hi : i ∈ M j) (UStar : ι → E) :
    globalBlendedRedistOp J M W w V s UStar i =
      (1 - s j) • UStar i + s j • stateRedistribute W w (neighborhoodAvg M w V UStar) i := by
  rw [globalBlendedRedistOp_of_mem hJ hj hi, localBlendedRedistOp_of_mem hi]

/-- Outside all active neighborhoods `{M j}_{j ∈ J}`, `globalBlendedRedistOp` acts as the
identity. -/
theorem globalBlendedRedistOp_of_forall_notMem [DecidableEq ι] {J : Finset ι}
    {M W : ι → Finset ι} {w : ι → ι → ℝ} {V s : ι → ℝ} {i : ι}
    (hi : ∀ j ∈ J, i ∉ M j) (UStar : ι → E) :
    globalBlendedRedistOp J M W w V s UStar i = UStar i := by
  have hfilt : ({j ∈ J | i ∈ M j} : Finset ι) = ∅ := Finset.filter_eq_empty_iff.mpr hi
  rw [globalBlendedRedistOp_def, hfilt, Finset.sum_empty, add_zero]

@[simp, grind =]
theorem globalBlendedRedistOp_singleton [DecidableEq ι] (j : ι) (M W : ι → Finset ι)
    (w : ι → ι → ℝ) (V s : ι → ℝ) (UStar : ι → E) (i : ι) :
    globalBlendedRedistOp {j} M W w V s UStar i =
      localBlendedRedistOp M W w V j (s j) UStar i := by
  by_cases hi : i ∈ M j
  · exact globalBlendedRedistOp_of_mem (by simp)
      (Finset.mem_singleton_self j) hi UStar
  · rw [globalBlendedRedistOp_of_forall_notMem (fun k hk ↦ by
      rw [Finset.mem_singleton.mp hk]; exact hi), localBlendedRedistOp_of_notMem hi]

end BlendedRedistOperators

section LocalBlendedShutoff

variable {ι E : Type*} [NormedAddCommGroup E] [Module ℝ E]

/-- Exact shut-off of `localBlendedRedistOp` under `neighborhoodBlend` whenever all updates in
`M j` vanish (`∀ m ∈ M j, UStar m = Un m`) and `0 < p`. -/
theorem localBlendedRedistOp_neighborhoodBlend_eq_of_eq [DecidableEq ι]
    {M : ι → Finset ι} (W : ι → Finset ι) (w : ι → ι → ℝ) (V : ι → ℝ)
    {j : ι} {p : ℝ} (hp : 0 < p) (τ ε : ℝ) {Un UStar : ι → E}
    (hEq : ∀ m ∈ M j, UStar m = Un m) (i : ι) :
    localBlendedRedistOp M W w V j (neighborhoodBlend M p τ ε Un UStar j) UStar i = UStar i := by
  rw [neighborhoodBlend_eq_zero_of_eq hp τ ε hEq, localBlendedRedistOp_zero_blend]

end LocalBlendedShutoff

/-! ### 5. Discrete Conservation -/

section Conservation

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Local neighborhood conservation of `localBlendedRedistOp` when every cell in `M j` belongs
solely to neighborhood `j` (`W i = {j}`) with unit weight (`w i j = 1`) and nonzero weighted
neighborhood volume (`weightedNeighborhoodVol M w V j ≠ 0`), valid for every blending scalar
`s : ℝ` (including all `s ∈ Set.Icc 0 1`). -/
theorem sum_smul_localBlendedRedistOp_disjoint [DecidableEq ι] {M W : ι → Finset ι}
    {w : ι → ι → ℝ} {V : ι → ℝ} {j : ι} (hW : ∀ i ∈ M j, W i = {j})
    (hw : ∀ i ∈ M j, w i j = 1) (hV : weightedNeighborhoodVol M w V j ≠ 0)
    (s : ℝ) (UStar : ι → E) :
    ∑ i ∈ M j, V i • localBlendedRedistOp M W w V j s UStar i =
      ∑ i ∈ M j, V i • UStar i := by
  have hterm : ∀ i ∈ M j,
      V i • localBlendedRedistOp M W w V j s UStar i =
        (1 - s) • (V i • UStar i) + s • (V i • neighborhoodAvg M w V UStar j) := fun i hi ↦ by
    rw [localBlendedRedistOp_of_mem hi, stateRedistribute_def, hW i hi, Finset.sum_singleton,
      hw i hi, one_smul, smul_add, smul_comm (V i) (1 - s), smul_comm (V i) s]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
    ← Finset.sum_smul]
  have hVol : ∑ i ∈ M j, V i = weightedNeighborhoodVol M w V j := by
    rw [weightedNeighborhoodVol_def]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hw i hi, one_mul]
  have hAvg : weightedNeighborhoodVol M w V j • neighborhoodAvg M w V UStar j =
      ∑ i ∈ M j, V i • UStar i := by
    rw [weightedNeighborhoodVol_smul_neighborhoodAvg hV UStar]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hw i hi, one_mul]
  rw [hVol, hAvg]
  module

/-- Scalar specialization of `sum_smul_localBlendedRedistOp_disjoint` on `ℝ`. -/
theorem sum_mul_localBlendedRedistOp_disjoint [DecidableEq ι] {M W : ι → Finset ι}
    {w : ι → ι → ℝ} {V : ι → ℝ} {j : ι} (hW : ∀ i ∈ M j, W i = {j})
    (hw : ∀ i ∈ M j, w i j = 1) (hV : weightedNeighborhoodVol M w V j ≠ 0)
    (s : ℝ) (UStar : ι → ℝ) :
    ∑ i ∈ M j, V i * localBlendedRedistOp M W w V j s UStar i =
      ∑ i ∈ M j, V i * UStar i := by
  simpa only [smul_eq_mul] using sum_smul_localBlendedRedistOp_disjoint hW hw hV s UStar

/-- Local closed-cluster conservation for weighted state redistribution over a merging
neighborhood `M j` closed under `(M, W)` with neighborhood cluster `K`. -/
theorem sum_smul_stateRedistribute_neighborhoodAvg_cluster {M W : ι → Finset ι}
    {w : ι → ι → ℝ} {V : ι → ℝ} {j : ι} {K : Finset ι}
    (hMW : ∀ i ∈ M j, ∀ k ∈ W i, k ∈ K ∧ i ∈ M k)
    (hWM : ∀ k ∈ K, ∀ m ∈ M k, m ∈ M j ∧ k ∈ W m)
    (hw : ∀ i ∈ M j, ∑ k ∈ W i, w i k = 1)
    (hV : ∀ k ∈ K, weightedNeighborhoodVol M w V k ≠ 0) (UStar : ι → E) :
    ∑ i ∈ M j, V i • stateRedistribute W w (neighborhoodAvg M w V UStar) i =
      ∑ i ∈ M j, V i • UStar i := by
  have hswap : ∀ F : ι → ι → E,
      ∑ i ∈ M j, ∑ k ∈ W i, F i k = ∑ k ∈ K, ∑ m ∈ M k, F m k := fun F ↦ by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_sigma] at hp ⊢
      exact hMW p.1 hp.1 p.2 hp.2
    · cases p₁; cases p₂
      injection h with h₂ h₁
      subst h₁ h₂; rfl
    · rw [Finset.mem_sigma] at hq
      exact ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr (hWM q.1 hq.1 q.2 hq.2), rfl⟩
  calc
    ∑ i ∈ M j, V i • stateRedistribute W w (neighborhoodAvg M w V UStar) i
      = ∑ i ∈ M j, ∑ k ∈ W i, (w i k * V i) • neighborhoodAvg M w V UStar k := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [stateRedistribute_def, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [smul_smul, mul_comm (V i) (w i k)]
    _ = ∑ k ∈ K, ∑ m ∈ M k, (w m k * V m) • neighborhoodAvg M w V UStar k :=
        hswap fun i k ↦ (w i k * V i) • neighborhoodAvg M w V UStar k
    _ = ∑ k ∈ K, ∑ m ∈ M k, (w m k * V m) • UStar m := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.sum_smul, ← weightedNeighborhoodVol_def,
          weightedNeighborhoodVol_smul_neighborhoodAvg (hV k hk) UStar]
    _ = ∑ i ∈ M j, ∑ k ∈ W i, (w i k * V i) • UStar i :=
        (hswap fun i k ↦ (w i k * V i) • UStar i).symm
    _ = ∑ i ∈ M j, V i • UStar i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← Finset.sum_smul, ← Finset.sum_mul, hw i hi, one_mul]

/-- Local neighborhood conservation of `localBlendedRedistOp` when `M j` forms a closed cluster
under `(M, W)` with neighborhood index set `K`, unit weight sums on `M j`, and nonzero weighted
neighborhood volumes across `K`. -/
theorem sum_smul_localBlendedRedistOp_cluster [DecidableEq ι] {M W : ι → Finset ι}
    {w : ι → ι → ℝ} {V : ι → ℝ} {j : ι} {K : Finset ι}
    (hMW : ∀ i ∈ M j, ∀ k ∈ W i, k ∈ K ∧ i ∈ M k)
    (hWM : ∀ k ∈ K, ∀ m ∈ M k, m ∈ M j ∧ k ∈ W m)
    (hw : ∀ i ∈ M j, ∑ k ∈ W i, w i k = 1)
    (hV : ∀ k ∈ K, weightedNeighborhoodVol M w V k ≠ 0) (s : ℝ) (UStar : ι → E) :
    ∑ i ∈ M j, V i • localBlendedRedistOp M W w V j s UStar i =
      ∑ i ∈ M j, V i • UStar i := by
  have hterm : ∀ i ∈ M j,
      V i • localBlendedRedistOp M W w V j s UStar i =
        (1 - s) • (V i • UStar i) +
          s • (V i • stateRedistribute W w (neighborhoodAvg M w V UStar) i) := fun i hi ↦ by
    rw [localBlendedRedistOp_of_mem hi, smul_add, smul_comm (V i) (1 - s), smul_comm (V i) s]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
    sum_smul_stateRedistribute_neighborhoodAvg_cluster hMW hWM hw hV UStar]
  module

/-- Scalar specialization of `sum_smul_localBlendedRedistOp_cluster` on `ℝ`. -/
theorem sum_mul_localBlendedRedistOp_cluster [DecidableEq ι] {M W : ι → Finset ι}
    {w : ι → ι → ℝ} {V : ι → ℝ} {j : ι} {K : Finset ι}
    (hMW : ∀ i ∈ M j, ∀ k ∈ W i, k ∈ K ∧ i ∈ M k)
    (hWM : ∀ k ∈ K, ∀ m ∈ M k, m ∈ M j ∧ k ∈ W m)
    (hw : ∀ i ∈ M j, ∑ k ∈ W i, w i k = 1)
    (hV : ∀ k ∈ K, weightedNeighborhoodVol M w V k ≠ 0) (s : ℝ) (UStar : ι → ℝ) :
    ∑ i ∈ M j, V i * localBlendedRedistOp M W w V j s UStar i =
      ∑ i ∈ M j, V i * UStar i := by
  simpa only [smul_eq_mul] using
    sum_smul_localBlendedRedistOp_cluster hMW hWM hw hV s UStar

/-- Global discrete conservation of `globalBlendedRedistOp` across a finite mesh `ι` when the
active neighborhoods `{M j}_{j ∈ J}` are pairwise disjoint and each `M j` (`j ∈ J`) is a closed
SRD cluster with cluster index set `K j`. -/
theorem sum_smul_globalBlendedRedistOp [Fintype ι] [DecidableEq ι] {J : Finset ι}
    {M W K : ι → Finset ι} {w : ι → ι → ℝ} {V s : ι → ℝ}
    (hJ : (J : Set ι).PairwiseDisjoint M)
    (hMW : ∀ j ∈ J, ∀ i ∈ M j, ∀ k ∈ W i, k ∈ K j ∧ i ∈ M k)
    (hWM : ∀ j ∈ J, ∀ k ∈ K j, ∀ m ∈ M k, m ∈ M j ∧ k ∈ W m)
    (hw : ∀ j ∈ J, ∀ i ∈ M j, ∑ k ∈ W i, w i k = 1)
    (hV : ∀ j ∈ J, ∀ k ∈ K j, weightedNeighborhoodVol M w V k ≠ 0) (UStar : ι → E) :
    ∑ i : ι, V i • globalBlendedRedistOp J M W w V s UStar i = ∑ i : ι, V i • UStar i := by
  rw [← Finset.sum_sdiff (Finset.subset_univ (J.biUnion M)),
    ← Finset.sum_sdiff (s₁ := J.biUnion M) (Finset.subset_univ (J.biUnion M))]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_biUnion, not_exists] at hi
    rw [globalBlendedRedistOp_of_forall_notMem (fun j hj hmem ↦ hi.2 j ⟨hj, hmem⟩) UStar]
  · rw [Finset.sum_biUnion hJ, Finset.sum_biUnion hJ]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    calc
      ∑ i ∈ M j, V i • globalBlendedRedistOp J M W w V s UStar i
        = ∑ i ∈ M j, V i • localBlendedRedistOp M W w V j (s j) UStar i :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [globalBlendedRedistOp_of_mem hJ hj hi]
      _ = ∑ i ∈ M j, V i • UStar i :=
          sum_smul_localBlendedRedistOp_cluster (hMW j hj) (hWM j hj) (hw j hj) (hV j hj)
            (s j) UStar

end Conservation

/-! ### 6. Algorithmic Realization -/

section AlgorithmicRealization

variable {ι φ E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [Module ℝ E]

/-- Complete single-step Update-Magnitude State Redistribution (UM-SRD) operator mapping `Un` to
`U^{n+1}` by computing `UStar := baseFVUpdate faces dt V F Un` and applying
`globalBlendedRedistOp` with the local update-magnitude blending parameters `neighborhoodBlend`. -/
noncomputable def umsrdAlgorithmStep (faces : ι → Finset φ) (J : Finset ι)
    (M W : ι → Finset ι) (w : ι → ι → ℝ) (dt : ℝ) (V : ι → ℝ) (p τ ε : ℝ)
    (F : ι → φ → E) (Un : ι → E) : ι → E :=
  let UStar := baseFVUpdate faces dt V F Un
  globalBlendedRedistOp J M W w V (neighborhoodBlend M p τ ε Un UStar) UStar

/-- Definitional unfolding of `umsrdAlgorithmStep`. -/
theorem umsrdAlgorithmStep_def (faces : ι → Finset φ) (J : Finset ι)
    (M W : ι → Finset ι) (w : ι → ι → ℝ) (dt : ℝ) (V : ι → ℝ) (p τ ε : ℝ)
    (F : ι → φ → E) (Un : ι → E) :
    umsrdAlgorithmStep faces J M W w dt V p τ ε F Un =
      globalBlendedRedistOp J M W w V
        (neighborhoodBlend M p τ ε Un (baseFVUpdate faces dt V F Un))
        (baseFVUpdate faces dt V F Un) := rfl

/-- Redistribution-stage conservation of `umsrdAlgorithmStep` relative to `baseFVUpdate`. -/
theorem sum_smul_umsrdAlgorithmStep_eq_baseFVUpdate [Fintype ι] {faces : ι → Finset φ}
    {J : Finset ι} {M W K : ι → Finset ι} {w : ι → ι → ℝ} {dt : ℝ} {V : ι → ℝ}
    {p τ ε : ℝ} {F : ι → φ → E} (hJ : (J : Set ι).PairwiseDisjoint M)
    (hMW : ∀ j ∈ J, ∀ i ∈ M j, ∀ k ∈ W i, k ∈ K j ∧ i ∈ M k)
    (hWM : ∀ j ∈ J, ∀ k ∈ K j, ∀ m ∈ M k, m ∈ M j ∧ k ∈ W m)
    (hw : ∀ j ∈ J, ∀ i ∈ M j, ∑ k ∈ W i, w i k = 1)
    (hV : ∀ j ∈ J, ∀ k ∈ K j, weightedNeighborhoodVol M w V k ≠ 0) (Un : ι → E) :
    ∑ i : ι, V i • umsrdAlgorithmStep faces J M W w dt V p τ ε F Un i =
      ∑ i : ι, V i • baseFVUpdate faces dt V F Un i :=
  sum_smul_globalBlendedRedistOp hJ hMW hWM hw hV (baseFVUpdate faces dt V F Un)

/-- Full-step global discrete conservation of `umsrdAlgorithmStep` from `Un` to `U^{n+1}` under
total face-flux cancellation and pairwise disjoint closed SRD clusters. -/
theorem sum_smul_umsrdAlgorithmStep [Fintype ι] {faces : ι → Finset φ}
    {J : Finset ι} {M W K : ι → Finset ι} {w : ι → ι → ℝ} {dt : ℝ} {V : ι → ℝ}
    {p τ ε : ℝ} {F : ι → φ → E} (hV_cell : ∀ i, V i ≠ 0)
    (hF : ∑ i : ι, ∑ f ∈ faces i, F i f = 0)
    (hJ : (J : Set ι).PairwiseDisjoint M)
    (hMW : ∀ j ∈ J, ∀ i ∈ M j, ∀ k ∈ W i, k ∈ K j ∧ i ∈ M k)
    (hWM : ∀ j ∈ J, ∀ k ∈ K j, ∀ m ∈ M k, m ∈ M j ∧ k ∈ W m)
    (hw : ∀ j ∈ J, ∀ i ∈ M j, ∑ k ∈ W i, w i k = 1)
    (hV_nhbd : ∀ j ∈ J, ∀ k ∈ K j, weightedNeighborhoodVol M w V k ≠ 0) (Un : ι → E) :
    ∑ i : ι, V i • umsrdAlgorithmStep faces J M W w dt V p τ ε F Un i =
      ∑ i : ι, V i • Un i := by
  rw [sum_smul_umsrdAlgorithmStep_eq_baseFVUpdate hJ hMW hWM hw hV_nhbd Un,
    sum_smul_baseFVUpdate_eq hV_cell hF Un]

/-- Local zero-update reduction: if all finite-volume updates vanish on neighborhood `M j`
(`j ∈ J`) under pairwise disjoint active neighborhoods, then `umsrdAlgorithmStep` coincides with
`baseFVUpdate` on every cell `i ∈ M j`. -/
theorem umsrdAlgorithmStep_apply_of_zero_update {faces : ι → Finset φ} {J : Finset ι}
    {M W : ι → Finset ι} {w : ι → ι → ℝ} {dt : ℝ} {V : ι → ℝ} {p : ℝ} (hp : 0 < p)
    (τ ε : ℝ) {F : ι → φ → E} {Un : ι → E} (hJ : (J : Set ι).PairwiseDisjoint M)
    {j : ι} (hj : j ∈ J) {i : ι} (hi : i ∈ M j)
    (hZero : ∀ m ∈ M j, baseFVUpdate faces dt V F Un m = Un m) :
    umsrdAlgorithmStep faces J M W w dt V p τ ε F Un i =
      baseFVUpdate faces dt V F Un i := by
  rw [umsrdAlgorithmStep_def, globalBlendedRedistOp_of_mem hJ hj hi,
    localBlendedRedistOp_neighborhoodBlend_eq_of_eq W w V hp τ ε hZero i]

/-- Global zero-update reduction: if finite-volume updates vanish on every active neighborhood
`M j` (`j ∈ J`), `umsrdAlgorithmStep` reduces identically to `baseFVUpdate` across the entire
mesh. -/
theorem umsrdAlgorithmStep_eq_baseFVUpdate_of_zero_update {faces : ι → Finset φ} {J : Finset ι}
    {M W : ι → Finset ι} {w : ι → ι → ℝ} {dt : ℝ} {V : ι → ℝ} {p : ℝ} (hp : 0 < p)
    (τ ε : ℝ) {F : ι → φ → E} {Un : ι → E}
    (hZero : ∀ j ∈ J, ∀ m ∈ M j, baseFVUpdate faces dt V F Un m = Un m) :
    umsrdAlgorithmStep faces J M W w dt V p τ ε F Un =
      baseFVUpdate faces dt V F Un := by
  ext i
  rw [umsrdAlgorithmStep_def, globalBlendedRedistOp_def]
  have hsum : ∑ j ∈ J with i ∈ M j,
      neighborhoodBlend M p τ ε Un (baseFVUpdate faces dt V F Un) j •
        (stateRedistribute W w (neighborhoodAvg M w V (baseFVUpdate faces dt V F Un)) i -
          baseFVUpdate faces dt V F Un i) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    rw [neighborhoodBlend_eq_zero_of_eq hp τ ε (hZero j hj.1), zero_smul]
  rw [hsum, add_zero]

/-- Exact steady-state preservation: when net face fluxes vanish on every cell
(`∀ i, ∑ f ∈ faces i, F i f = 0`) and `0 < p`, `umsrdAlgorithmStep` fixes `Un` pointwise. -/
theorem umsrdAlgorithmStep_eq_self_of_zero_flux {faces : ι → Finset φ} (J : Finset ι)
    (M W : ι → Finset ι) (w : ι → ι → ℝ) (dt : ℝ) (V : ι → ℝ) {p : ℝ} (hp : 0 < p)
    (τ ε : ℝ) {F : ι → φ → E} (hFlux : ∀ i, ∑ f ∈ faces i, F i f = 0) (Un : ι → E) :
    umsrdAlgorithmStep faces J M W w dt V p τ ε F Un = Un := by
  have hBase : ∀ i, baseFVUpdate faces dt V F Un i = Un i := fun i ↦
    baseFVUpdate_eq_self_of_sum_eq_zero (hFlux i)
  rw [umsrdAlgorithmStep_eq_baseFVUpdate_of_zero_update hp τ ε fun _ _ m _ ↦ hBase m]
  ext i
  exact hBase i

end AlgorithmicRealization

/-! ### 7. One-Small-Cell Left-Merging Realizations in 1D -/

section OneSmallCellVolume

variable {ι : Type*} [DecidableEq ι]

/-- One-dimensional cut-cell volume profile $V_i$ with a single cut cell at index `j` of volume
$\alpha h$ and uniform background cell width $h$ elsewhere. -/
def oneSmallCellVol (α h : ℝ) (j i : ι) : ℝ :=
  if i = j then α * h else h

/-- Definitional unfolding of `oneSmallCellVol`. -/
theorem oneSmallCellVol_def (α h : ℝ) (j i : ι) :
    oneSmallCellVol α h j i = if i = j then α * h else h := rfl

@[simp, grind =]
theorem oneSmallCellVol_self (α h : ℝ) (j : ι) :
    oneSmallCellVol α h j j = α * h := by
  simp [oneSmallCellVol_def]

@[simp, grind =]
theorem oneSmallCellVol_of_ne {α h : ℝ} {j i : ι} (hi : i ≠ j) :
    oneSmallCellVol α h j i = h := by
  simp [oneSmallCellVol_def, hi]

end OneSmallCellVolume

section MonotoneLeftTopology

variable {ι : Type*} [AddCommGroupWithOne ι] [DecidableEq ι]

/-- Berger–Giuliani left-merging neighborhood family $M_k$ around cut cell `j`, merging `{j - 1, j}`
at `k = j` and keeping singleton neighborhoods `{k}` elsewhere. -/
def monotoneLeftMergingNhbd (j k : ι) : Finset ι :=
  if k = j then {j - 1, j} else {k}

/-- Definitional unfolding of `monotoneLeftMergingNhbd`. -/
theorem monotoneLeftMergingNhbd_def (j k : ι) :
    monotoneLeftMergingNhbd j k = if k = j then {j - 1, j} else {k} := rfl

/-- Berger–Giuliani reciprocal update-neighborhood family $W_i$ around cut cell `j`, assigning
`{j - 1, j}` to the left neighbor `j - 1` and `{i}` elsewhere. -/
def monotoneLeftUpdateSet (j i : ι) : Finset ι :=
  if i = j - 1 then {j - 1, j} else {i}

/-- Definitional unfolding of `monotoneLeftUpdateSet`. -/
theorem monotoneLeftUpdateSet_def (j i : ι) :
    monotoneLeftUpdateSet j i = if i = j - 1 then {j - 1, j} else {i} := rfl

/-- Berger–Giuliani monotone redistribution weights ($w_{j-1, j-1} = \alpha$,
$w_{j-1, j} = 1 - \alpha$, and $w_{i, i} = 1$ for $i \ne j - 1$). -/
def monotoneLeftWeight (α : ℝ) (j i k : ι) : ℝ :=
  if i = j - 1 then (if k = j - 1 then α else if k = j then 1 - α else 0)
  else if k = i then 1 else 0

/-- Definitional unfolding of `monotoneLeftWeight`. -/
theorem monotoneLeftWeight_def (α : ℝ) (j i k : ι) :
    monotoneLeftWeight α j i k =
      if i = j - 1 then (if k = j - 1 then α else if k = j then 1 - α else 0)
      else if k = i then 1 else 0 := rfl

/-- Disjoint left-merging neighborhood family $M_k$ around cut cell `j`, merging `{j - 1, j}` at
`k = j`, vacating `k = j - 1`, and keeping `{k}` elsewhere. -/
def disjointLeftMergingNhbd (j k : ι) : Finset ι :=
  if k = j then {j - 1, j} else if k = j - 1 then ∅ else {k}

/-- Definitional unfolding of `disjointLeftMergingNhbd`. -/
theorem disjointLeftMergingNhbd_def (j k : ι) :
    disjointLeftMergingNhbd j k =
      if k = j then {j - 1, j} else if k = j - 1 then ∅ else {k} := rfl

/-- Disjoint left-merging update-neighborhood family $W_i$, assigning `{j}` to both `j - 1` and `j`
and `{i}` elsewhere. -/
def disjointLeftUpdateSet (j i : ι) : Finset ι :=
  if i = j - 1 ∨ i = j then {j} else {i}

/-- Definitional unfolding of `disjointLeftUpdateSet`. -/
theorem disjointLeftUpdateSet_def (j i : ι) :
    disjointLeftUpdateSet j i = if i = j - 1 ∨ i = j then {j} else {i} := rfl

/-- Disjoint left-merging redistribution weights assigning unit weight to neighborhood `j` on
`{j - 1, j}` and unit self-weight elsewhere. -/
def disjointLeftWeight (j i k : ι) : ℝ :=
  if i = j - 1 ∨ i = j then (if k = j then 1 else 0) else if k = i then 1 else 0

/-- Definitional unfolding of `disjointLeftWeight`. -/
theorem disjointLeftWeight_def (j i k : ι) :
    disjointLeftWeight j i k =
      if i = j - 1 ∨ i = j then (if k = j then 1 else 0) else if k = i then 1 else 0 := rfl

end MonotoneLeftTopology

section MonotoneLeftSRDOp

variable {ι E : Type*} [AddCommGroupWithOne ι] [DecidableEq ι] [AddCommMonoid E] [Module ℝ E]

/-- Berger–Giuliani monotone-weight SRD operator on the single-cut-cell left-merging stencil
`{j - 1, j}`. -/
noncomputable def srdMonotoneLeftOp (α h : ℝ) (j : ι) (U : ι → E) : ι → E :=
  localSRDOp (monotoneLeftMergingNhbd j) (monotoneLeftUpdateSet j) (monotoneLeftWeight α j)
    (oneSmallCellVol α h j) j U

/-- Definitional unfolding of `srdMonotoneLeftOp`. -/
theorem srdMonotoneLeftOp_def (α h : ℝ) (j : ι) (U : ι → E) :
    srdMonotoneLeftOp α h j U =
      localSRDOp (monotoneLeftMergingNhbd j) (monotoneLeftUpdateSet j) (monotoneLeftWeight α j)
        (oneSmallCellVol α h j) j U := rfl

private lemma weightedNeighborhoodVol_monotoneLeft_left {α h : ℝ} {j : ι} (hne : j - 1 ≠ j) :
    weightedNeighborhoodVol (monotoneLeftMergingNhbd j) (monotoneLeftWeight α j)
      (oneSmallCellVol α h j) (j - 1) = α * h := by
  rw [weightedNeighborhoodVol_def]
  simp [monotoneLeftMergingNhbd_def, monotoneLeftWeight_def, hne]

private lemma weightedNeighborhoodVol_monotoneLeft_cut {α h : ℝ} {j : ι} (hne : j - 1 ≠ j) :
    weightedNeighborhoodVol (monotoneLeftMergingNhbd j) (monotoneLeftWeight α j)
      (oneSmallCellVol α h j) j = h := by
  have hm : monotoneLeftMergingNhbd j j = {j - 1, j} := by simp [monotoneLeftMergingNhbd_def]
  rw [weightedNeighborhoodVol_def, hm, Finset.sum_pair hne]
  simp only [monotoneLeftWeight_def, ↓reduceIte, hne.symm, oneSmallCellVol_of_ne hne,
    oneSmallCellVol_self]
  ring

private lemma neighborhoodAvg_monotoneLeft_left {α h : ℝ} (hh : 0 < h) (hα : 0 < α) {j : ι}
    (hne : j - 1 ≠ j) (U : ι → E) :
    neighborhoodAvg (monotoneLeftMergingNhbd j) (monotoneLeftWeight α j)
      (oneSmallCellVol α h j) U (j - 1) = U (j - 1) := by
  have hm : monotoneLeftMergingNhbd j (j - 1) = {j - 1} := by
    simp [monotoneLeftMergingNhbd_def, hne]
  have hVol := weightedNeighborhoodVol_monotoneLeft_left (α := α) (h := h) hne
  have hne0 : α * h ≠ 0 := (mul_pos hα hh).ne'
  have hsmul := weightedNeighborhoodVol_smul_neighborhoodAvg (E := E)
    (by rw [hVol]; exact hne0) U
  rw [hVol, hm, Finset.sum_singleton] at hsmul
  simp only [monotoneLeftWeight_def, ↓reduceIte, oneSmallCellVol_of_ne hne] at hsmul
  calc
    neighborhoodAvg (monotoneLeftMergingNhbd j) (monotoneLeftWeight α j)
        (oneSmallCellVol α h j) U (j - 1)
      = (α * h)⁻¹ • ((α * h) • neighborhoodAvg (monotoneLeftMergingNhbd j)
          (monotoneLeftWeight α j) (oneSmallCellVol α h j) U (j - 1)) := by
        rw [inv_smul_smul₀ hne0]
    _ = U (j - 1) := by rw [hsmul, inv_smul_smul₀ hne0]

private lemma neighborhoodAvg_monotoneLeft_cut {α h : ℝ} (hh : 0 < h) {j : ι}
    (hne : j - 1 ≠ j) (U : ι → E) :
    neighborhoodAvg (monotoneLeftMergingNhbd j) (monotoneLeftWeight α j)
      (oneSmallCellVol α h j) U j = (1 - α) • U (j - 1) + α • U j := by
  have hm : monotoneLeftMergingNhbd j j = {j - 1, j} := by simp [monotoneLeftMergingNhbd_def]
  have hVol := weightedNeighborhoodVol_monotoneLeft_cut (α := α) (h := h) hne
  have hsmul := weightedNeighborhoodVol_smul_neighborhoodAvg (E := E)
    (by rw [hVol]; exact hh.ne') U
  rw [hVol, hm, Finset.sum_pair hne] at hsmul
  simp only [monotoneLeftWeight_def, ↓reduceIte, hne.symm, oneSmallCellVol_of_ne hne,
    oneSmallCellVol_self, one_mul] at hsmul
  have hc₁ : h⁻¹ * ((1 - α) * h) = 1 - α := by
    calc
      h⁻¹ * ((1 - α) * h) = (1 - α) * (h⁻¹ * h) := by ring
      _ = 1 - α := by rw [inv_mul_cancel₀ hh.ne', mul_one]
  have hc₂ : h⁻¹ * (α * h) = α := by
    calc
      h⁻¹ * (α * h) = α * (h⁻¹ * h) := by ring
      _ = α := by rw [inv_mul_cancel₀ hh.ne', mul_one]
  calc
    neighborhoodAvg (monotoneLeftMergingNhbd j) (monotoneLeftWeight α j)
        (oneSmallCellVol α h j) U j
      = h⁻¹ • (h • neighborhoodAvg (monotoneLeftMergingNhbd j) (monotoneLeftWeight α j)
          (oneSmallCellVol α h j) U j) := by
        rw [inv_smul_smul₀ hh.ne']
    _ = h⁻¹ • (((1 - α) * h) • U (j - 1) + (α * h) • U j) := by rw [hsmul]
    _ = (1 - α) • U (j - 1) + α • U j := by
        rw [smul_add, smul_smul, smul_smul, hc₁, hc₂]

/-- Closed-form evaluation of `srdMonotoneLeftOp` at the left neighbor `j - 1`:
$[S_j U]_{j - 1} = (1 - \alpha + \alpha^2) U_{j - 1} + \alpha(1 - \alpha) U_j$. -/
theorem srdMonotoneLeftOp_apply_left {α h : ℝ} (hh : 0 < h) (hα : 0 < α) {j : ι}
    (hne : j - 1 ≠ j) (U : ι → E) :
    srdMonotoneLeftOp α h j U (j - 1) =
      (1 - α + α ^ 2) • U (j - 1) + (α * (1 - α)) • U j := by
  have hmem : j - 1 ∈ monotoneLeftMergingNhbd j j := by
    simp [monotoneLeftMergingNhbd_def]
  have hw_set : monotoneLeftUpdateSet j (j - 1) = {j - 1, j} := by
    simp [monotoneLeftUpdateSet_def]
  rw [srdMonotoneLeftOp_def, localSRDOp_of_mem hmem, stateRedistribute_def, hw_set,
    Finset.sum_pair hne, neighborhoodAvg_monotoneLeft_left hh hα hne U,
    neighborhoodAvg_monotoneLeft_cut hh hne U]
  simp only [monotoneLeftWeight_def, ↓reduceIte, hne.symm]
  rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
  congr 2 <;> ring

/-- Scalar specialization of `srdMonotoneLeftOp_apply_left` on `ℝ`. -/
theorem srdMonotoneLeftOp_apply_left_real {α h : ℝ} (hh : 0 < h) (hα : 0 < α) {j : ι}
    (hne : j - 1 ≠ j) (U : ι → ℝ) :
    srdMonotoneLeftOp α h j U (j - 1) =
      (1 - α + α ^ 2) * U (j - 1) + α * (1 - α) * U j := by
  simpa only [smul_eq_mul] using srdMonotoneLeftOp_apply_left hh hα hne U

/-- Closed-form evaluation of `srdMonotoneLeftOp` at the cut cell `j`:
$[S_j U]_j = (1 - \alpha) U_{j - 1} + \alpha U_j$. -/
theorem srdMonotoneLeftOp_apply_cut (α : ℝ) {h : ℝ} (hh : 0 < h) {j : ι}
    (hne : j - 1 ≠ j) (U : ι → E) :
    srdMonotoneLeftOp α h j U j = (1 - α) • U (j - 1) + α • U j := by
  have hmem : j ∈ monotoneLeftMergingNhbd j j := by
    simp [monotoneLeftMergingNhbd_def]
  have hw_set : monotoneLeftUpdateSet j j = {j} := by
    simp [monotoneLeftUpdateSet_def, hne.symm]
  rw [srdMonotoneLeftOp_def, localSRDOp_of_mem hmem, stateRedistribute_def, hw_set,
    Finset.sum_singleton, neighborhoodAvg_monotoneLeft_cut hh hne U]
  simp [monotoneLeftWeight_def, hne.symm]

/-- Scalar specialization of `srdMonotoneLeftOp_apply_cut` on `ℝ`. -/
theorem srdMonotoneLeftOp_apply_cut_real (α : ℝ) {h : ℝ} (hh : 0 < h) {j : ι}
    (hne : j - 1 ≠ j) (U : ι → ℝ) :
    srdMonotoneLeftOp α h j U j = (1 - α) * U (j - 1) + α * U j := by
  simpa only [smul_eq_mul] using srdMonotoneLeftOp_apply_cut α hh hne U

/-- Outside `{j - 1, j}`, `srdMonotoneLeftOp` acts unconditionally as the identity. -/
theorem srdMonotoneLeftOp_apply_other (α h : ℝ) {j i : ι} (hi₁ : i ≠ j - 1) (hi₂ : i ≠ j)
    (U : ι → E) :
    srdMonotoneLeftOp α h j U i = U i := by
  have hnotMem : i ∉ monotoneLeftMergingNhbd j j := by
    simp [monotoneLeftMergingNhbd_def, hi₁, hi₂]
  rw [srdMonotoneLeftOp_def, localSRDOp_of_notMem hnotMem]

/-- Disjoint-neighborhood cell-merging SRD operator on `{j - 1, j}`. -/
noncomputable def srdDisjointLeftOp (α h : ℝ) (j : ι) (U : ι → E) : ι → E :=
  localSRDOp (disjointLeftMergingNhbd j) (disjointLeftUpdateSet j) (disjointLeftWeight j)
    (oneSmallCellVol α h j) j U

/-- Definitional unfolding of `srdDisjointLeftOp`. -/
theorem srdDisjointLeftOp_def (α h : ℝ) (j : ι) (U : ι → E) :
    srdDisjointLeftOp α h j U =
      localSRDOp (disjointLeftMergingNhbd j) (disjointLeftUpdateSet j) (disjointLeftWeight j)
        (oneSmallCellVol α h j) j U := rfl

private lemma weightedNeighborhoodVol_disjointLeft {α h : ℝ} {j : ι} (hne : j - 1 ≠ j) :
    weightedNeighborhoodVol (disjointLeftMergingNhbd j) (disjointLeftWeight j)
      (oneSmallCellVol α h j) j = (1 + α) * h := by
  have hm : disjointLeftMergingNhbd j j = {j - 1, j} := by simp [disjointLeftMergingNhbd_def]
  rw [weightedNeighborhoodVol_def, hm, Finset.sum_pair hne]
  simp only [disjointLeftWeight_def, true_or, or_true, ↓reduceIte, oneSmallCellVol_of_ne hne,
    oneSmallCellVol_self]
  ring

private lemma neighborhoodAvg_disjointLeft {α h : ℝ} (hh : 0 < h) (hα : 0 ≤ α) {j : ι}
    (hne : j - 1 ≠ j) (U : ι → E) :
    neighborhoodAvg (disjointLeftMergingNhbd j) (disjointLeftWeight j)
      (oneSmallCellVol α h j) U j = (1 + α)⁻¹ • (U (j - 1) + α • U j) := by
  have hm : disjointLeftMergingNhbd j j = {j - 1, j} := by simp [disjointLeftMergingNhbd_def]
  have h1α : 0 < 1 + α := by linarith
  have hne0 : (1 + α) * h ≠ 0 := (mul_pos h1α hh).ne'
  have hVol := weightedNeighborhoodVol_disjointLeft (α := α) (h := h) hne
  have hsmul := weightedNeighborhoodVol_smul_neighborhoodAvg (E := E)
    (by rw [hVol]; exact hne0) U
  rw [hVol, hm, Finset.sum_pair hne] at hsmul
  simp only [disjointLeftWeight_def, true_or, or_true, ↓reduceIte, oneSmallCellVol_of_ne hne,
    oneSmallCellVol_self, one_mul] at hsmul
  have hc₁ : ((1 + α) * h)⁻¹ * h = (1 + α)⁻¹ := by
    calc
      ((1 + α) * h)⁻¹ * h = (1 + α)⁻¹ * (h⁻¹ * h) := by rw [mul_inv_rev]; ring
      _ = (1 + α)⁻¹ := by rw [inv_mul_cancel₀ hh.ne', mul_one]
  have hc₂ : ((1 + α) * h)⁻¹ * (α * h) = (1 + α)⁻¹ * α := by
    calc
      ((1 + α) * h)⁻¹ * (α * h) = (1 + α)⁻¹ * α * (h⁻¹ * h) := by rw [mul_inv_rev]; ring
      _ = (1 + α)⁻¹ * α := by rw [inv_mul_cancel₀ hh.ne', mul_one]
  calc
    neighborhoodAvg (disjointLeftMergingNhbd j) (disjointLeftWeight j)
        (oneSmallCellVol α h j) U j
      = ((1 + α) * h)⁻¹ • (((1 + α) * h) • neighborhoodAvg (disjointLeftMergingNhbd j)
          (disjointLeftWeight j) (oneSmallCellVol α h j) U j) := by
        rw [inv_smul_smul₀ hne0]
    _ = ((1 + α) * h)⁻¹ • (h • U (j - 1) + (α * h) • U j) := by rw [hsmul]
    _ = (1 + α)⁻¹ • (U (j - 1) + α • U j) := by
        rw [smul_add, smul_smul, smul_smul, hc₁, hc₂, ← smul_smul, ← smul_add]

/-- Closed-form evaluation of `srdDisjointLeftOp` at the left neighbor `j - 1`:
$[S_j U]_{j - 1} = (1 + \alpha)^{-1} (U_{j - 1} + \alpha U_j)$. -/
theorem srdDisjointLeftOp_apply_left {α h : ℝ} (hh : 0 < h) (hα : 0 ≤ α) {j : ι}
    (hne : j - 1 ≠ j) (U : ι → E) :
    srdDisjointLeftOp α h j U (j - 1) = (1 + α)⁻¹ • (U (j - 1) + α • U j) := by
  have hmem : j - 1 ∈ disjointLeftMergingNhbd j j := by
    simp [disjointLeftMergingNhbd_def]
  have hw_set : disjointLeftUpdateSet j (j - 1) = {j} := by
    simp [disjointLeftUpdateSet_def]
  rw [srdDisjointLeftOp_def, localSRDOp_of_mem hmem, stateRedistribute_def, hw_set,
    Finset.sum_singleton, neighborhoodAvg_disjointLeft hh hα hne U]
  simp [disjointLeftWeight_def]

/-- Scalar specialization of `srdDisjointLeftOp_apply_left` on `ℝ`. -/
theorem srdDisjointLeftOp_apply_left_real {α h : ℝ} (hh : 0 < h) (hα : 0 ≤ α) {j : ι}
    (hne : j - 1 ≠ j) (U : ι → ℝ) :
    srdDisjointLeftOp α h j U (j - 1) = (U (j - 1) + α * U j) / (1 + α) := by
  rw [srdDisjointLeftOp_apply_left hh hα hne U, smul_eq_mul, smul_eq_mul, inv_mul_eq_div]

/-- Closed-form evaluation of `srdDisjointLeftOp` at the cut cell `j`:
$[S_j U]_j = (1 + \alpha)^{-1} (U_{j - 1} + \alpha U_j)$. -/
theorem srdDisjointLeftOp_apply_cut {α h : ℝ} (hh : 0 < h) (hα : 0 ≤ α) {j : ι}
    (hne : j - 1 ≠ j) (U : ι → E) :
    srdDisjointLeftOp α h j U j = (1 + α)⁻¹ • (U (j - 1) + α • U j) := by
  have hmem : j ∈ disjointLeftMergingNhbd j j := by
    simp [disjointLeftMergingNhbd_def]
  have hw_set : disjointLeftUpdateSet j j = {j} := by
    simp [disjointLeftUpdateSet_def]
  rw [srdDisjointLeftOp_def, localSRDOp_of_mem hmem, stateRedistribute_def, hw_set,
    Finset.sum_singleton, neighborhoodAvg_disjointLeft hh hα hne U]
  simp [disjointLeftWeight_def]

/-- Scalar specialization of `srdDisjointLeftOp_apply_cut` on `ℝ`. -/
theorem srdDisjointLeftOp_apply_cut_real {α h : ℝ} (hh : 0 < h) (hα : 0 ≤ α) {j : ι}
    (hne : j - 1 ≠ j) (U : ι → ℝ) :
    srdDisjointLeftOp α h j U j = (U (j - 1) + α * U j) / (1 + α) := by
  rw [srdDisjointLeftOp_apply_cut hh hα hne U, smul_eq_mul, smul_eq_mul, inv_mul_eq_div]

/-- Outside `{j - 1, j}`, `srdDisjointLeftOp` acts unconditionally as the identity. -/
theorem srdDisjointLeftOp_apply_other (α h : ℝ) {j i : ι} (hi₁ : i ≠ j - 1) (hi₂ : i ≠ j)
    (U : ι → E) :
    srdDisjointLeftOp α h j U i = U i := by
  have hnotMem : i ∉ disjointLeftMergingNhbd j j := by
    simp [disjointLeftMergingNhbd_def, hi₁, hi₂]
  rw [srdDisjointLeftOp_def, localSRDOp_of_notMem hnotMem]

end MonotoneLeftSRDOp

section OneSmallCellBlendedOps

variable {ι E : Type*} [AddCommGroupWithOne ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]

/-- Perturbation increment $[(S_j - \mathrm{Id}) U]_{j - 1} = \alpha(1 - \alpha)(U_j - U_{j - 1})$
for Berger–Giuliani monotone-weight SRD at the left neighbor `j - 1`. -/
theorem srdMonotoneLeftOp_sub_apply_left {α h : ℝ} (hh : 0 < h) (hα : 0 < α) {j : ι}
    (hne : j - 1 ≠ j) (U : ι → E) :
    srdMonotoneLeftOp α h j U (j - 1) - U (j - 1) = (α * (1 - α)) • (U j - U (j - 1)) := by
  rw [srdMonotoneLeftOp_apply_left hh hα hne U]
  module

/-- Perturbation increment $[(S_j - \mathrm{Id}) U]_j = (1 - \alpha)(U_{j - 1} - U_j)$ for
Berger–Giuliani monotone-weight SRD at the cut cell `j`. -/
theorem srdMonotoneLeftOp_sub_apply_cut (α : ℝ) {h : ℝ} (hh : 0 < h) {j : ι}
    (hne : j - 1 ≠ j) (U : ι → E) :
    srdMonotoneLeftOp α h j U j - U j = (1 - α) • (U (j - 1) - U j) := by
  rw [srdMonotoneLeftOp_apply_cut α hh hne U]
  module

/-- Blended UM-SRD operator $R_j(s) = (1 - s)\,\mathrm{Id} + s\,S_j$ for the Berger–Giuliani
monotone-weight left-merging stencil. -/
noncomputable def umsrdMonotoneLeftBlendOp (α h : ℝ) (j : ι) (s : ℝ) (U : ι → E) : ι → E :=
  localBlendedRedistOp (monotoneLeftMergingNhbd j) (monotoneLeftUpdateSet j)
    (monotoneLeftWeight α j) (oneSmallCellVol α h j) j s U

/-- Definitional unfolding of `umsrdMonotoneLeftBlendOp`. -/
theorem umsrdMonotoneLeftBlendOp_def (α h : ℝ) (j : ι) (s : ℝ) (U : ι → E) :
    umsrdMonotoneLeftBlendOp α h j s U =
      localBlendedRedistOp (monotoneLeftMergingNhbd j) (monotoneLeftUpdateSet j)
        (monotoneLeftWeight α j) (oneSmallCellVol α h j) j s U := rfl

/-- Outside `{j - 1, j}`, `umsrdMonotoneLeftBlendOp` acts unconditionally as the identity. -/
theorem umsrdMonotoneLeftBlendOp_apply_other (α h : ℝ) {j i : ι} (hi₁ : i ≠ j - 1)
    (hi₂ : i ≠ j) (s : ℝ) (U : ι → E) :
    umsrdMonotoneLeftBlendOp α h j s U i = U i := by
  have hnotMem : i ∉ monotoneLeftMergingNhbd j j := by
    simp [monotoneLeftMergingNhbd_def, hi₁, hi₂]
  rw [umsrdMonotoneLeftBlendOp_def, localBlendedRedistOp_of_notMem hnotMem]

/-- Perturbation decomposition $R_j(s) U_i = U_i + s ([S_j U]_i - U_i)$ for
`umsrdMonotoneLeftBlendOp`. -/
theorem umsrdMonotoneLeftBlendOp_eq_add_smul (α h : ℝ) (j : ι) (s : ℝ) (U : ι → E) (i : ι) :
    umsrdMonotoneLeftBlendOp α h j s U i =
      U i + s • (srdMonotoneLeftOp α h j U i - U i) := by
  rw [umsrdMonotoneLeftBlendOp_def, srdMonotoneLeftOp_def, localBlendedRedistOp_def]
  module

/-- Exact two-cell mass conservation of `umsrdMonotoneLeftBlendOp` across `{j - 1, j}`. -/
theorem sum_smul_umsrdMonotoneLeftBlendOp_pair {α h : ℝ} (hh : 0 < h) (hα : 0 < α) {j : ι}
    (hne : j - 1 ≠ j) (s : ℝ) (U : ι → E) :
    h • umsrdMonotoneLeftBlendOp α h j s U (j - 1) +
        (α * h) • umsrdMonotoneLeftBlendOp α h j s U j =
      h • U (j - 1) + (α * h) • U j := by
  rw [umsrdMonotoneLeftBlendOp_eq_add_smul, umsrdMonotoneLeftBlendOp_eq_add_smul,
    srdMonotoneLeftOp_sub_apply_left hh hα hne U, srdMonotoneLeftOp_sub_apply_cut α hh hne U]
  module

/-- Scalar specialization of `sum_smul_umsrdMonotoneLeftBlendOp_pair` on `ℝ`. -/
theorem sum_mul_umsrdMonotoneLeftBlendOp_pair {α h : ℝ} (hh : 0 < h) (hα : 0 < α) {j : ι}
    (hne : j - 1 ≠ j) (s : ℝ) (U : ι → ℝ) :
    h * umsrdMonotoneLeftBlendOp α h j s U (j - 1) +
        (α * h) * umsrdMonotoneLeftBlendOp α h j s U j =
      h * U (j - 1) + (α * h) * U j := by
  simpa only [smul_eq_mul] using sum_smul_umsrdMonotoneLeftBlendOp_pair hh hα hne s U

/-- Perturbation increment $[(S_j - \mathrm{Id}) U]_{j - 1} = (\alpha / (1 + \alpha))
(U_j - U_{j - 1})$ for disjoint-neighborhood left-merging SRD at `j - 1`. -/
theorem srdDisjointLeftOp_sub_apply_left {α h : ℝ} (hh : 0 < h) (hα : 0 ≤ α) {j : ι}
    (hne : j - 1 ≠ j) (U : ι → E) :
    srdDisjointLeftOp α h j U (j - 1) - U (j - 1) =
      (α / (1 + α)) • (U j - U (j - 1)) := by
  have h1α : 1 + α ≠ 0 := by linarith
  rw [srdDisjointLeftOp_apply_left hh hα hne U, div_eq_mul_inv, mul_comm α (1 + α)⁻¹]
  calc
    (1 + α)⁻¹ • (U (j - 1) + α • U j) - U (j - 1)
      = (1 + α)⁻¹ • (U (j - 1) + α • U j) - ((1 + α)⁻¹ * (1 + α)) • U (j - 1) := by
        rw [inv_mul_cancel₀ h1α, one_smul]
    _ = ((1 + α)⁻¹ * α) • (U j - U (j - 1)) := by module

/-- Perturbation increment $[(S_j - \mathrm{Id}) U]_j = (1 + \alpha)^{-1} (U_{j - 1} - U_j)$ for
disjoint-neighborhood left-merging SRD at the cut cell `j`. -/
theorem srdDisjointLeftOp_sub_apply_cut {α h : ℝ} (hh : 0 < h) (hα : 0 ≤ α) {j : ι}
    (hne : j - 1 ≠ j) (U : ι → E) :
    srdDisjointLeftOp α h j U j - U j = (1 + α)⁻¹ • (U (j - 1) - U j) := by
  have h1α : 1 + α ≠ 0 := by linarith
  rw [srdDisjointLeftOp_apply_cut hh hα hne U]
  calc
    (1 + α)⁻¹ • (U (j - 1) + α • U j) - U j
      = (1 + α)⁻¹ • (U (j - 1) + α • U j) - ((1 + α)⁻¹ * (1 + α)) • U j := by
        rw [inv_mul_cancel₀ h1α, one_smul]
    _ = (1 + α)⁻¹ • (U (j - 1) - U j) := by module

/-- Blended UM-SRD operator $R_j(s) = (1 - s)\,\mathrm{Id} + s\,S_j$ for the disjoint-neighborhood
left-merging stencil. -/
noncomputable def umsrdDisjointLeftBlendOp (α h : ℝ) (j : ι) (s : ℝ) (U : ι → E) : ι → E :=
  localBlendedRedistOp (disjointLeftMergingNhbd j) (disjointLeftUpdateSet j)
    (disjointLeftWeight j) (oneSmallCellVol α h j) j s U

/-- Definitional unfolding of `umsrdDisjointLeftBlendOp`. -/
theorem umsrdDisjointLeftBlendOp_def (α h : ℝ) (j : ι) (s : ℝ) (U : ι → E) :
    umsrdDisjointLeftBlendOp α h j s U =
      localBlendedRedistOp (disjointLeftMergingNhbd j) (disjointLeftUpdateSet j)
        (disjointLeftWeight j) (oneSmallCellVol α h j) j s U := rfl

/-- Outside `{j - 1, j}`, `umsrdDisjointLeftBlendOp` acts unconditionally as the identity. -/
theorem umsrdDisjointLeftBlendOp_apply_other (α h : ℝ) {j i : ι} (hi₁ : i ≠ j - 1)
    (hi₂ : i ≠ j) (s : ℝ) (U : ι → E) :
    umsrdDisjointLeftBlendOp α h j s U i = U i := by
  have hnotMem : i ∉ disjointLeftMergingNhbd j j := by
    simp [disjointLeftMergingNhbd_def, hi₁, hi₂]
  rw [umsrdDisjointLeftBlendOp_def, localBlendedRedistOp_of_notMem hnotMem]

/-- Perturbation decomposition $R_j(s) U_i = U_i + s ([S_j U]_i - U_i)$ for
`umsrdDisjointLeftBlendOp`. -/
theorem umsrdDisjointLeftBlendOp_eq_add_smul (α h : ℝ) (j : ι) (s : ℝ) (U : ι → E) (i : ι) :
    umsrdDisjointLeftBlendOp α h j s U i =
      U i + s • (srdDisjointLeftOp α h j U i - U i) := by
  rw [umsrdDisjointLeftBlendOp_def, srdDisjointLeftOp_def, localBlendedRedistOp_def]
  module

/-- Exact two-cell mass conservation of `umsrdDisjointLeftBlendOp` across `{j - 1, j}`, deduced
directly from `sum_smul_localBlendedRedistOp_disjoint`. -/
theorem sum_smul_umsrdDisjointLeftBlendOp_pair {α h : ℝ} (hh : 0 < h) (hα : 0 ≤ α) {j : ι}
    (hne : j - 1 ≠ j) (s : ℝ) (U : ι → E) :
    h • umsrdDisjointLeftBlendOp α h j s U (j - 1) +
        (α * h) • umsrdDisjointLeftBlendOp α h j s U j =
      h • U (j - 1) + (α * h) • U j := by
  have h1α : 0 < 1 + α := by linarith
  have hVol : weightedNeighborhoodVol (disjointLeftMergingNhbd j) (disjointLeftWeight j)
      (oneSmallCellVol α h j) j ≠ 0 := by
    rw [weightedNeighborhoodVol_disjointLeft hne]
    exact (mul_pos h1α hh).ne'
  have hcon := sum_smul_localBlendedRedistOp_disjoint
    (M := disjointLeftMergingNhbd j) (W := disjointLeftUpdateSet j)
    (w := disjointLeftWeight j) (V := oneSmallCellVol α h j) (j := j)
    (fun i hi ↦ by
      simp only [disjointLeftMergingNhbd_def, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at hi
      simp [disjointLeftUpdateSet_def, hi])
    (fun i hi ↦ by
      simp only [disjointLeftMergingNhbd_def, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at hi
      simp [disjointLeftWeight_def, hi])
    hVol s U
  simpa only [disjointLeftMergingNhbd_def, ↓reduceIte, Finset.sum_pair hne,
    oneSmallCellVol_of_ne hne, oneSmallCellVol_self, umsrdDisjointLeftBlendOp_def] using hcon

/-- Scalar specialization of `sum_smul_umsrdDisjointLeftBlendOp_pair` on `ℝ`. -/
theorem sum_mul_umsrdDisjointLeftBlendOp_pair {α h : ℝ} (hh : 0 < h) (hα : 0 ≤ α) {j : ι}
    (hne : j - 1 ≠ j) (s : ℝ) (U : ι → ℝ) :
    h * umsrdDisjointLeftBlendOp α h j s U (j - 1) +
        (α * h) * umsrdDisjointLeftBlendOp α h j s U j =
      h * U (j - 1) + (α * h) * U j := by
  simpa only [smul_eq_mul] using sum_smul_umsrdDisjointLeftBlendOp_pair hh hα hne s U

end OneSmallCellBlendedOps

end Papers.arxiv_2605_04863

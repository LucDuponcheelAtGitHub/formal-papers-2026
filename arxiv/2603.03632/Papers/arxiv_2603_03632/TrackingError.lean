/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emiliano Dall'Anese,
   "Local Safety Filters for Networked Systems via Two-Time-Scale Design",
   arXiv:2603.03632 (v3), https://arxiv.org/abs/2603.03632. Original paper
   copyright (c) 2026 Emiliano Dall'Anese, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md. -/

public import Papers.arxiv_2603_03632.DirtyDerivative

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Dynamic Filter Actuation Sensitivity and Tracking Error Bound (Proposition 1)

Formalizes Proposition 1 (`lem:z_tracks_s_bound`) and the actuation mismatch bound
(`\eqref{eq:G_diff_bound}`) of Sections 3.2 and 4.1 of
*Local Safety Filters for Networked Systems via Two-Time-Scale Design* (`arXiv:2603.03632v3`,
lines 484–514 and 561–649):

1. **Actuation sensitivity and pointwise filter mismatch (`eq:G_diff_bound`)**:
   `Papers.arxiv_2603_03632.filterActuationGain`,
   `Papers.arxiv_2603_03632.norm_perturbedStaticFilter_sub_staticFilter_le`, and
   `Papers.arxiv_2603_03632.norm_dynamicFilterMap_sub_staticFilter_le` under
   `Papers.arxiv_2603_03632.IsBlockMonotone`.
2. **Continuity and compact supremum bounds**:
   `Papers.arxiv_2603_03632.continuousAt_filterActuationGain`,
   `Papers.arxiv_2603_03632.filterGainSup`, `Papers.arxiv_2603_03632.le_filterGainSup`,
   `Papers.arxiv_2603_03632.filteredFieldSupOn`, and
   `Papers.arxiv_2603_03632.le_filteredFieldSupOn`.
3. **Dynamic filter tracking error bound (`lem:z_tracks_s_bound`, Proposition 1)**:
   `Papers.arxiv_2603_03632.dynamicFilterErrorBound`,
   `Papers.arxiv_2603_03632.prop_dynamicFilterError`, and
   `Papers.arxiv_2603_03632.prop_dynamicFilterError_exists_lipschitz`.

## Main declarations

* `Papers.arxiv_2603_03632.filterActuationGain`,
  `Papers.arxiv_2603_03632.norm_perturbedStaticFilter_sub_staticFilter_le`,
  `Papers.arxiv_2603_03632.norm_dynamicFilterMap_sub_staticFilter_le`.
* `Papers.arxiv_2603_03632.continuousAt_filterActuationGain`,
  `Papers.arxiv_2603_03632.filterGainSup`, `Papers.arxiv_2603_03632.le_filterGainSup`,
  `Papers.arxiv_2603_03632.filteredFieldSupOn`,
  `Papers.arxiv_2603_03632.le_filteredFieldSupOn`.
* `Papers.arxiv_2603_03632.dynamicFilterErrorBound`,
  `Papers.arxiv_2603_03632.prop_dynamicFilterError`,
  `Papers.arxiv_2603_03632.prop_dynamicFilterError_exists_lipschitz`.

## Source correspondence

* `main_final_long.tex` (`arXiv:2603.03632v3`), Section 3.2
  (lines 489–514) and Section 4.1 (lines 561–649): `lem:z_tracks_s_bound`, `eq:z_bound`, and
  `eq:pairing_contraction`–`eq:Dini_ey_final_pairing`.

## Formalization Notes

* Requires `Papers.arxiv_2603_03632.IsBlockMonotone` on `νU`,
  `Papers.arxiv_2603_03632.IsStrongWellPosedFilter` on `D`, and time-invariant disturbance `w`;
  see `Papers/arxiv_2603_03632/Counterexamples.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric NormedSpace ODE Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2603_03632

/-! ### 1. Actuation Sensitivity and Pointwise Filter Mismatch Bounds -/

section FilterMismatch

variable {N : ℕ} {E U : Fin N → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)] [∀ i, FiniteDimensional ℝ (U i)]

/-- Continuous linear actuation-gain operator `d(x) ∇h(x)ᵀ` mapping `e : WithNorm (∀ i, E i) νE`
to `i ↦ ⟪∇hᵢ(xᵢ), eᵢ⟫_ℝ • dᵢ(xᵢ)` (`\eqref{eq:G_diff_bound}`). -/
noncomputable def filterActuationGain (νE : Seminorm ℝ (∀ i, E i)) [IsDefiniteSeminorm νE]
    (νU : Seminorm ℝ (∀ i, U i))
    (B : ∀ i, U i →L[ℝ] E i) (h : ∀ i, E i → ℝ)
    (x : WithNorm (∀ i, E i) νE) :
    WithNorm (∀ i, E i) νE →L[ℝ] WithNorm (∀ i, U i) νU :=
  actuationGainOperator νE νU
    (fun i ↦ rieGrad (h i) (x.val i))
    (fun i ↦ normalizedControlDir (B i) (h i) (x.val i))

/-- Definitional expansion of `filterActuationGain`. -/
theorem filterActuationGain_def (νE : Seminorm ℝ (∀ i, E i)) [IsDefiniteSeminorm νE]
    (νU : Seminorm ℝ (∀ i, U i))
    (B : ∀ i, U i →L[ℝ] E i) (h : ∀ i, E i → ℝ)
    (x : WithNorm (∀ i, E i) νE) :
    filterActuationGain νE νU B h x =
      actuationGainOperator νE νU
        (fun i ↦ rieGrad (h i) (x.val i))
        (fun i ↦ normalizedControlDir (B i) (h i) (x.val i)) := rfl

/-- Componentwise evaluation formula for `filterActuationGain`. -/
@[simp, grind =]
theorem filterActuationGain_apply (νE : Seminorm ℝ (∀ i, E i)) [IsDefiniteSeminorm νE]
    (νU : Seminorm ℝ (∀ i, U i))
    (B : ∀ i, U i →L[ℝ] E i) (h : ∀ i, E i → ℝ)
    (x e : WithNorm (∀ i, E i) νE) (i : Fin N) :
    (filterActuationGain νE νU B h x e).val i =
      ⟪rieGrad (h i) (x.val i), e.val i⟫_ℝ • normalizedControlDir (B i) (h i) (x.val i) := rfl

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) :
    |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
    exact le_trans (by linarith) (le_abs_self (a - b))
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
    exact le_trans (by linarith) (neg_le_abs (a - b))
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

/-- **Pointwise filter perturbation bound (`\eqref{eq:G_diff_bound}`)**: whenever `νU` is
block-monotone (`IsBlockMonotone νU`),
`‖s_e(x, e) - s(x)‖ ≤ ‖d(x) ∇h(x)ᵀ‖ * ‖e‖`. -/
theorem norm_perturbedStaticFilter_sub_staticFilter_le {νE : Seminorm ℝ (∀ i, E i)}
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νE]
    (hblock : IsBlockMonotone νU)
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x e : WithNorm (∀ i, E i) νE) :
    ‖perturbedStaticFilter νE νU f B κ w h α x e -
        staticFilter νE νU f B κ w h α x‖ ≤
      ‖filterActuationGain νE νU B h x‖ * ‖e‖ := by
  let δ : Fin N → ℝ := fun i ↦ ⟪rieGrad (h i) (x.val i), e.val i⟫_ℝ
  let Δ : Fin N → ℝ := fun i ↦
    max 0 (-cbfResidual νE f B κ w h α i x - δ i) -
      max 0 (-cbfResidual νE f B κ w h α i x)
  let θ : Fin N → ℝ := fun i ↦ if δ i = 0 then 0 else Δ i / δ i
  have hθ : ∀ i : Fin N, |θ i| ≤ 1 := fun i ↦ by
    dsimp [θ]
    split_ifs with hδ
    · norm_num
    · have hlip : |Δ i| ≤ |δ i| := by
        dsimp [Δ]
        simpa [sub_neg_eq_add] using
          abs_max_zero_sub_max_zero_le
            (-cbfResidual νE f B κ w h α i x - δ i)
            (-cbfResidual νE f B κ w h α i x)
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr hδ)).mpr hlip
  have hval : (perturbedStaticFilter νE νU f B κ w h α x e -
        staticFilter νE νU f B κ w h α x).val =
      fun i ↦ θ i • (filterActuationGain νE νU B h x e).val i := by
    ext i
    change perturbedStaticFilterSub νE f B κ w h α i x e -
        staticFilterSub νE f B κ w h α i x =
      θ i • (δ i • normalizedControlDir (B i) (h i) (x.val i))
    rw [perturbedStaticFilterSub_def, staticFilterSub_def, ← sub_smul]
    change Δ i • normalizedControlDir (B i) (h i) (x.val i) =
      θ i • (δ i • normalizedControlDir (B i) (h i) (x.val i))
    dsimp [θ]
    split_ifs with hδ
    · dsimp [Δ]
      simp [hδ]
    · rw [smul_smul (Δ i / δ i) (δ i), div_mul_cancel₀ (Δ i) hδ]
  have hmon : ‖perturbedStaticFilter νE νU f B κ w h α x e -
        staticFilter νE νU f B κ w h α x‖ ≤
      ‖filterActuationGain νE νU B h x e‖ := by
    change νU _ ≤ νU _
    rw [hval]
    exact hblock (filterActuationGain νE νU B h x e).val θ hθ
  exact hmon.trans ((filterActuationGain νE νU B h x).le_opNorm e)

/-- **Pointwise dynamic-filter mismatch bound (`\eqref{eq:G_diff_bound}`)**:
when `ẋ = F(x) + B z + w`, `e = x̂̇ - ẋ`, and `IsBlockMonotone νU`,
`‖s̃(x, z; x̂̇) - s(x)‖ ≤ ‖d(x) ∇h(x)ᵀ‖ * ‖e‖`. -/
theorem norm_dynamicFilterMap_sub_staticFilter_le {νE : Seminorm ℝ (∀ i, E i)}
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νE]
    (hblock : IsBlockMonotone νU)
    {f : ∀ i, (∀ j, E j) → E i} (B : ∀ i, U i →L[ℝ] E i) {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    {x e : WithNorm (∀ i, E i) νE} {z : WithNorm (∀ i, U i) νU}
    {xDot xHatDot : ∀ i, E i}
    (hxDot : ∀ i : Fin N, xDot i = f i x.val + B i (κ i (x.val i)) + B i (z.val i) + w i)
    (herr : ∀ i : Fin N, e.val i = xHatDot i - xDot i) :
    ‖dynamicFilterMap νE νU B h α x z xHatDot - staticFilter νE νU f B κ w h α x‖ ≤
      ‖filterActuationGain νE νU B h x‖ * ‖e‖ := by
  rw [dynamicFilterMap_eq_perturbedStaticFilter νU hxDot herr]
  exact norm_perturbedStaticFilter_sub_staticFilter_le νU hblock f B κ w h α x e

/-- **Continuity of `filterActuationGain` on the nonvanishing actuation locus**:
if each `hᵢ` is `C¹` and `Bᵢ* ∇hᵢ(x₀,ᵢ) ≠ 0` for all `i`, then
`x ↦ filterActuationGain νE νU B h x` is continuous at `x₀`. -/
theorem continuousAt_filterActuationGain (νE : Seminorm ℝ (∀ i, E i)) [IsDefiniteSeminorm νE]
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    (B : ∀ i, U i →L[ℝ] E i) {h : ∀ i, E i → ℝ} (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    {x₀ : WithNorm (∀ i, E i) νE}
    (ha : ∀ i : Fin N, controlLieVec (B i) (h i) (x₀.val i) ≠ 0) :
    ContinuousAt (filterActuationGain νE νU B h) x₀ := by
  let eU := WithNorm.equivCLE (∀ i, U i) νU
  let esymm : (∀ i, U i) →L[ℝ] WithNorm (∀ i, U i) νU :=
    (eU.symm : (∀ i, U i) →L[ℝ] WithNorm (∀ i, U i) νU)
  let proj : ∀ i : Fin N, WithNorm (∀ j, E j) νE →L[ℝ] E i := fun i ↦
    let lm : WithNorm (∀ j, E j) νE →ₗ[ℝ] E i :=
      { toFun := fun z ↦ z.val i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toLinearMap := lm, cont := lm.continuous_of_finiteDimensional }
  let g : ∀ i : Fin N, WithNorm (∀ j, E j) νE → E i := fun i x ↦ rieGrad (h i) (proj i x)
  let d : ∀ i : Fin N, WithNorm (∀ j, E j) νE → U i :=
    fun i x ↦ normalizedControlDir (B i) (h i) (proj i x)
  have hg_cont : ∀ i : Fin N, ContinuousAt (g i) x₀ := fun i ↦
    (continuous_rieGrad (hh i)).continuousAt.comp (proj i).continuous.continuousAt
  have hd_cont : ∀ i : Fin N, ContinuousAt (d i) x₀ := fun i ↦ by
    dsimp only [d]
    exact (continuousAt_normalizedControlDir (B i) (hh i) (ha i)).comp
      (proj i).continuous.continuousAt
  let φ : WithNorm (∀ j, E j) νE → ℝ := fun x ↦
    ‖esymm‖ * ∑ i : Fin N,
      (‖g i x - g i x₀‖ * ‖d i x‖ + ‖g i x₀‖ * ‖d i x - d i x₀‖) * ‖proj i‖
  have hφ_cont : ContinuousAt φ x₀ := by
    have hterm : ∀ i : Fin N, ContinuousAt (fun x ↦
        (‖g i x - g i x₀‖ * ‖d i x‖ + ‖g i x₀‖ * ‖d i x - d i x₀‖) * ‖proj i‖) x₀ := fun i ↦
      (((((hg_cont i).sub continuousAt_const).norm).mul (hd_cont i).norm).add
        (continuousAt_const.mul ((hd_cont i).sub continuousAt_const).norm)).mul
        continuousAt_const
    have hsum : ∀ s : Finset (Fin N), ContinuousAt (fun x ↦
        ∑ i ∈ s, (‖g i x - g i x₀‖ * ‖d i x‖ + ‖g i x₀‖ * ‖d i x - d i x₀‖) * ‖proj i‖) x₀ :=
      fun s ↦ Finset.induction_on s continuousAt_const fun a s ha ih ↦ by
        have hins : (fun x ↦ ∑ i ∈ insert a s,
            (‖g i x - g i x₀‖ * ‖d i x‖ + ‖g i x₀‖ * ‖d i x - d i x₀‖) * ‖proj i‖) =
            fun x ↦ (‖g a x - g a x₀‖ * ‖d a x‖ + ‖g a x₀‖ * ‖d a x - d a x₀‖) * ‖proj a‖ +
              ∑ i ∈ s, (‖g i x - g i x₀‖ * ‖d i x‖ + ‖g i x₀‖ * ‖d i x - d i x₀‖) * ‖proj i‖ :=
          funext fun x ↦ Finset.sum_insert ha
        rw [hins]
        exact (hterm a).add ih
    exact continuousAt_const.mul (hsum Finset.univ)
  have hφ_zero : φ x₀ = 0 := by simp [φ]
  have hbound : ∀ x : WithNorm (∀ j, E j) νE,
      ‖filterActuationGain νE νU B h x - filterActuationGain νE νU B h x₀‖ ≤ φ x := by
    intro x
    have hφ_nn : 0 ≤ φ x := mul_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ by positivity)
    refine ContinuousLinearMap.opNorm_le_bound _ hφ_nn fun v ↦ ?_
    let w : ∀ i, U i := fun i ↦
      ⟪g i x - g i x₀, proj i v⟫_ℝ • d i x + ⟪g i x₀, proj i v⟫_ℝ • (d i x - d i x₀)
    have hdiff_eq : (filterActuationGain νE νU B h x - filterActuationGain νE νU B h x₀) v =
        esymm w := by
      ext i
      change (filterActuationGain νE νU B h x v).val i -
          (filterActuationGain νE νU B h x₀ v).val i = (esymm w).val i
      rw [filterActuationGain_apply, filterActuationGain_apply]
      change ⟪g i x, proj i v⟫_ℝ • d i x - ⟪g i x₀, proj i v⟫_ℝ • d i x₀ =
        ⟪g i x - g i x₀, proj i v⟫_ℝ • d i x + ⟪g i x₀, proj i v⟫_ℝ • (d i x - d i x₀)
      rw [inner_sub_left, smul_sub, sub_smul]
      abel
    let r : ℝ := ∑ i : Fin N,
      (‖g i x - g i x₀‖ * ‖d i x‖ + ‖g i x₀‖ * ‖d i x - d i x₀‖) * ‖proj i‖ * ‖v‖
    have hr_nn : 0 ≤ r := Finset.sum_nonneg fun i _ ↦ by positivity
    have hw_norm : ‖w‖ ≤ r := by
      rw [pi_norm_le_iff_of_nonneg hr_nn]
      intro i
      have hi_le : ‖w i‖ ≤
          (‖g i x - g i x₀‖ * ‖d i x‖ + ‖g i x₀‖ * ‖d i x - d i x₀‖) * ‖proj i‖ * ‖v‖ := by
        have hpv : ‖proj i v‖ ≤ ‖proj i‖ * ‖v‖ := (proj i).le_opNorm v
        calc ‖w i‖
          _ ≤ ‖⟪g i x - g i x₀, proj i v⟫_ℝ • d i x‖ +
                ‖⟪g i x₀, proj i v⟫_ℝ • (d i x - d i x₀)‖ := norm_add_le _ _
          _ = |⟪g i x - g i x₀, proj i v⟫_ℝ| * ‖d i x‖ +
                |⟪g i x₀, proj i v⟫_ℝ| * ‖d i x - d i x₀‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ (‖g i x - g i x₀‖ * ‖proj i v‖) * ‖d i x‖ +
                (‖g i x₀‖ * ‖proj i v‖) * ‖d i x - d i x₀‖ :=
              add_le_add
                (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _))
                (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _))
          _ ≤ (‖g i x - g i x₀‖ * (‖proj i‖ * ‖v‖)) * ‖d i x‖ +
                (‖g i x₀‖ * (‖proj i‖ * ‖v‖)) * ‖d i x - d i x₀‖ := by
              gcongr
          _ = (‖g i x - g i x₀‖ * ‖d i x‖ + ‖g i x₀‖ * ‖d i x - d i x₀‖) *
                ‖proj i‖ * ‖v‖ := by
              ring
      exact hi_le.trans
        (Finset.single_le_sum
          (f := fun j ↦ (‖g j x - g j x₀‖ * ‖d j x‖ + ‖g j x₀‖ * ‖d j x - d j x₀‖) *
            ‖proj j‖ * ‖v‖)
          (fun j _ ↦ by positivity) (Finset.mem_univ i))
    have hφ_eq : ‖esymm‖ * r = φ x * ‖v‖ := by
      simp only [φ, r, Finset.sum_mul, mul_assoc]
    rw [hdiff_eq]
    calc ‖esymm w‖
      _ ≤ ‖esymm‖ * ‖w‖ := esymm.le_opNorm w
      _ ≤ ‖esymm‖ * r := mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)
      _ = φ x * ‖v‖ := hφ_eq
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hφ_lt : ∀ᶠ x in 𝓝 x₀, φ x < ε :=
    hφ_cont.tendsto.eventually (gt_mem_nhds (hφ_zero ▸ hε))
  filter_upwards [hφ_lt] with x hx
  rw [dist_eq_norm]
  exact (hbound x).trans_lt hx

end FilterMismatch

/-! ### 2. Compact Supremum Constants and Dynamic Filter Error Bound (Proposition 1) -/

section PropositionOne

variable {N : ℕ} {E U : Fin N → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)] [∀ i, FiniteDimensional ℝ (U i)]

/-- Supremum actuation gain `ℓ_{s,e} := sup_{x ∈ X} ‖d(x) ∇h(x)ᵀ‖` over a subset
`X : Set (WithNorm (∀ i, E i) νE)` (Proposition 1, `\eqref{eq:G_diff_bound}`). -/
noncomputable def filterGainSup (νE : Seminorm ℝ (∀ i, E i)) [IsDefiniteSeminorm νE]
    (νU : Seminorm ℝ (∀ i, U i))
    (B : ∀ i, U i →L[ℝ] E i) (h : ∀ i, E i → ℝ)
    (X : Set (WithNorm (∀ i, E i) νE)) : ℝ :=
  sSup ((fun x ↦ ‖filterActuationGain νE νU B h x‖) '' X)

/-- Definitional expansion of `filterGainSup`. -/
theorem filterGainSup_def (νE : Seminorm ℝ (∀ i, E i)) [IsDefiniteSeminorm νE]
    (νU : Seminorm ℝ (∀ i, U i))
    (B : ∀ i, U i →L[ℝ] E i) (h : ∀ i, E i → ℝ)
    (X : Set (WithNorm (∀ i, E i) νE)) :
    filterGainSup νE νU B h X =
      sSup ((fun x ↦ ‖filterActuationGain νE νU B h x‖) '' X) := rfl

/-- Pointwise upper bound `‖filterActuationGain νE νU B h x‖ ≤ filterGainSup νE νU B h X`
on a compact set `X` where `Bᵢ* ∇hᵢ` never vanishes and `hᵢ` is `C¹`. -/
theorem le_filterGainSup {νE : Seminorm ℝ (∀ i, E i)} [IsDefiniteSeminorm νE]
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    (B : ∀ i, U i →L[ℝ] E i) {h : ∀ i, E i → ℝ} (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    {X : Set (WithNorm (∀ i, E i) νE)} (hX : IsCompact X)
    (ha : ∀ x ∈ X, ∀ i : Fin N, controlLieVec (B i) (h i) (x.val i) ≠ 0)
    {x : WithNorm (∀ i, E i) νE} (hx : x ∈ X) :
    ‖filterActuationGain νE νU B h x‖ ≤ filterGainSup νE νU B h X := by
  have hcont : ContinuousOn (fun y ↦ ‖filterActuationGain νE νU B h y‖) X :=
    fun y hy ↦ (continuousAt_filterActuationGain νE νU B hh (ha y hy)).continuousWithinAt.norm
  exact le_csSup (hX.image_of_continuousOn hcont).bddAbove (mem_image_of_mem _ hx)

/-- Supremum norm `N̄(t₁) := sup_{τ ∈ [t₀, t₁]} ‖N(x(τ))‖` of the ideal filtered vector field
along a trajectory `x` over `[t₀, t₁]` (Proposition 1). -/
noncomputable def filteredFieldSupOn (νE : Seminorm ℝ (∀ i, E i))
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x : ℝ → WithNorm (∀ i, E i) νE) (t₀ t₁ : ℝ) : ℝ :=
  sSup ((fun τ ↦ ‖filteredVectorField νE νU f B κ w h α (x τ)‖) '' Icc t₀ t₁)

/-- Definitional expansion of `filteredFieldSupOn`. -/
theorem filteredFieldSupOn_def (νE : Seminorm ℝ (∀ i, E i))
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x : ℝ → WithNorm (∀ i, E i) νE) (t₀ t₁ : ℝ) :
    filteredFieldSupOn νE νU f B κ w h α x t₀ t₁ =
      sSup ((fun τ ↦ ‖filteredVectorField νE νU f B κ w h α (x τ)‖) '' Icc t₀ t₁) := rfl

/-- Pointwise bound `‖filteredVectorField ... (x τ)‖ ≤ filteredFieldSupOn ... x t₀ t₁` for
continuous `x` on `[t₀, t₁]` inside `D` under `IsStrongWellPosedFilter`, `C¹` `h`, and continuous
`f`, `κ`, `α`. -/
theorem le_filteredFieldSupOn {νE : Seminorm ℝ (∀ i, E i)} [IsDefiniteSeminorm νE]
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {D : Set (WithNorm (∀ i, E i) νE)}
    (hf : ∀ i : Fin N, ContinuousOn (fun y : WithNorm (∀ j, E j) νE ↦ f i y.val) D)
    (hκ : ∀ i : Fin N, Continuous (κ i))
    (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hα : ∀ i : Fin N, Continuous (α i))
    (hstrong : IsStrongWellPosedFilter νE f B κ w h α D)
    {x : ℝ → WithNorm (∀ i, E i) νE} {t₀ t₁ : ℝ}
    (hx_cont : ContinuousOn x (Icc t₀ t₁)) (hxD : ∀ τ ∈ Icc t₀ t₁, x τ ∈ D)
    {τ : ℝ} (hτ : τ ∈ Icc t₀ t₁) :
    ‖filteredVectorField νE νU f B κ w h α (x τ)‖ ≤
      filteredFieldSupOn νE νU f B κ w h α x t₀ t₁ := by
  have hN_contOn : ContinuousOn (filteredVectorField νE νU f B κ w h α) D :=
    continuousOn_filteredVectorField νU hf hκ hh hα hstrong
  have hcomp_cont :
      ContinuousOn (fun σ ↦ ‖filteredVectorField νE νU f B κ w h α (x σ)‖) (Icc t₀ t₁) :=
    (hN_contOn.comp hx_cont hxD).norm
  exact le_csSup (isCompact_Icc.image_of_continuousOn hcomp_cont).bddAbove
    (mem_image_of_mem _ hτ)

/-- Asymptotic dynamic-filter tracking error envelope
`E(ε, t₁) := (ε * l_{s,x} * N̄ + l_{s,e} * ē) / (1 - ε * l_{s,x} * ‖B‖)` (Proposition 1). -/
noncomputable def dynamicFilterErrorBound (ε l_sx normB N_bar l_se e_bar : ℝ) : ℝ :=
  (ε * l_sx * N_bar + l_se * e_bar) / (1 - ε * l_sx * normB)

/-- Definitional expansion of `dynamicFilterErrorBound`. -/
theorem dynamicFilterErrorBound_def (ε l_sx normB N_bar l_se e_bar : ℝ) :
    dynamicFilterErrorBound ε l_sx normB N_bar l_se e_bar =
      (ε * l_sx * N_bar + l_se * e_bar) / (1 - ε * l_sx * normB) := rfl

private lemma superiorWeakPairing_neg_smul_self {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℝ} (hc : 0 < c) (v : F) :
    superiorWeakPairing ((-c) • v) v = -c * ‖v‖ ^ 2 := by
  rw [superiorWeakPairing_apply]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hev : (fun h : ℝ ↦ (‖v + h • ((-c) • v)‖ - ‖v‖) / h) =ᶠ[𝓝[>] 0]
        fun _ ↦ -c * ‖v‖ := by
      filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hc)] with h (hh : h ∈ Ioo 0 c⁻¹)
      have hpos : 0 < 1 - h * c := by
        have hlt : h * c < 1 := by
          rw [← lt_div_iff₀ hc, one_div]
          exact hh.2
        linarith
      have hvec : v + h • ((-c) • v) = (1 - h * c) • v := by
        calc v + h • ((-c) • v)
          _ = (1 : ℝ) • v + (h * -c) • v := by rw [one_smul, smul_smul]
          _ = (1 - h * c) • v := by
              rw [← add_smul]
              congr 1
              ring
      rw [hvec, norm_smul, Real.norm_of_nonneg hpos.le]
      field_simp [hh.1.ne']
      ring
    have htan : NormedSpace.normTangentPos v ((-c) • v) = -c * ‖v‖ :=
      tendsto_nhds_unique (NormedSpace.tendsto_norm_sub_div_nhdsGT_zero v ((-c) • v))
        ((tendsto_const_nhds (x := -c * ‖v‖)).congr' hev.symm)
    rw [htan]
    ring

private lemma norm_deriv_comp_le_of_lipschitzOnWith {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {X : Set E₁} {s : E₁ → E₂} {l : ℝ}
    (hl : ∀ a ∈ X, ∀ b ∈ X, ‖s a - s b‖ ≤ l * ‖a - b‖)
    {x : ℝ → E₁} {t₀ t₁ : ℝ} (hxX : ∀ τ ∈ Icc t₀ t₁, x τ ∈ X)
    {t : ℝ} (ht : t ∈ Ioo t₀ t₁)
    (hg_d : DifferentiableAt ℝ (fun τ ↦ s (x τ)) t) (hx_d : DifferentiableAt ℝ x t) :
    ‖deriv (fun τ ↦ s (x τ)) t‖ ≤ l * ‖deriv x t‖ := by
  have h1 : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (s (x (t + h)) - s (x t))‖)
      (𝓝[>] 0) (𝓝 ‖deriv (fun τ ↦ s (x τ)) t‖) :=
    ((hasDerivAt_iff_tendsto_slope_zero.mp hg_d.hasDerivAt).mono_left
      (nhdsWithin_mono 0 fun _ ↦ ne_of_gt)).norm
  have h2 : Tendsto (fun h : ℝ ↦ l * ‖h⁻¹ • (x (t + h) - x t)‖)
      (𝓝[>] 0) (𝓝 (l * ‖deriv x t‖)) :=
    tendsto_const_nhds.mul
      ((hasDerivAt_iff_tendsto_slope_zero.mp hx_d.hasDerivAt).mono_left
        (nhdsWithin_mono 0 fun _ ↦ ne_of_gt)).norm
  have hshift : ContinuousAt (fun h : ℝ ↦ t + h) 0 := continuousAt_const.add continuousAt_id
  have hnb : (fun h : ℝ ↦ t + h) ⁻¹' Ioo t₀ t₁ ∈ 𝓝 (0 : ℝ) :=
    hshift.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa using ht))
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ‖h⁻¹ • (s (x (t + h)) - s (x t))‖ ≤ l * ‖h⁻¹ • (x (t + h) - x t)‖ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnb] with h (hh : 0 < h) hth
    have hxt : x t ∈ X := hxX t (Ioo_subset_Icc_self ht)
    have hxth : x (t + h) ∈ X := hxX (t + h) (Ioo_subset_Icc_self hth)
    rw [norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hh.le]
    calc h⁻¹ * ‖s (x (t + h)) - s (x t)‖
      _ ≤ h⁻¹ * (l * ‖x (t + h) - x t‖) :=
          mul_le_mul_of_nonneg_left (hl (x (t + h)) hxth (x t) hxt) (inv_nonneg.mpr hh.le)
      _ = l * (h⁻¹ * ‖x (t + h) - x t‖) := by ring
  exact le_of_tendsto_of_tendsto h1 h2 hev

/-- **Dynamic filter tracking bound (`Proposition lem:z_tracks_s_bound`)**:
along any two-time-scale trajectory `(x, z)` on `[t₀, t₁]` staying in a compact subset `X ⊆ D`
where the static filter `s` has Lipschitz constant `l_{s,x}`, if `ε⁻¹ > l_{s,x} * ‖B‖` and `νU` is
block-monotone, then for all `t ∈ [t₀, t₁]`,
`‖z(t) - s(x(t))‖ ≤ exp (-(ε⁻¹ - l_{s,x} * ‖B‖) * (t - t₀)) * ‖z(t₀) - s(x(t₀))‖ + E(ε, t₁)`. -/
theorem prop_dynamicFilterError {νE : Seminorm ℝ (∀ i, E i)} [IsDefiniteSeminorm νE]
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU] (hblock : IsBlockMonotone νU)
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {D X : Set (WithNorm (∀ i, E i) νE)} (hXD : X ⊆ D) (hX : IsCompact X)
    (hf : ∀ i : Fin N, ContinuousOn (fun y : WithNorm (∀ j, E j) νE ↦ f i y.val) D)
    (hκ : ∀ i : Fin N, Continuous (κ i))
    (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hα : ∀ i : Fin N, Continuous (α i))
    (hwell : IsStrongWellPosedFilter νE f B κ w h α D)
    {l_sx : ℝ} (hl_sx_nn : 0 ≤ l_sx)
    (hl_sx : ∀ x ∈ X, ∀ y ∈ X,
      ‖staticFilter νE νU f B κ w h α x - staticFilter νE νU f B κ w h α y‖ ≤
        l_sx * ‖x - y‖)
    {ε t₀ t₁ : ℝ} {x : ℝ → WithNorm (∀ i, E i) νE} {z : ℝ → WithNorm (∀ i, U i) νU}
    {xHatDot : ℝ → (∀ i, E i)}
    (htraj : IsTwoTimeScaleTraj νE νU f B κ w h α D ε t₀ t₁ x z xHatDot)
    (hxX : ∀ t ∈ Icc t₀ t₁, x t ∈ X)
    (he_meas : AEStronglyMeasurable (estimationError νE x xHatDot)
      (volume.restrict (Icc t₀ t₁)))
    (he_ess : MeasureTheory.eLpNorm (estimationError νE x xHatDot) ⊤
      (volume.restrict (Icc t₀ t₁)) ≠ ⊤)
    (hgain : ε⁻¹ > l_sx * ‖blockDiagCLM νU νE B‖)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ‖z t - staticFilter νE νU f B κ w h α (x t)‖ ≤
      Real.exp (-((ε⁻¹ - l_sx * ‖blockDiagCLM νU νE B‖) * (t - t₀))) *
          ‖z t₀ - staticFilter νE νU f B κ w h α (x t₀)‖ +
        dynamicFilterErrorBound ε l_sx ‖blockDiagCLM νU νE B‖
          (filteredFieldSupOn νE νU f B κ w h α x t₀ t₁)
          (filterGainSup νE νU B h X)
          (essSupNormOn (estimationError νE x xHatDot) (Icc t₀ t₁)) := by
  obtain ⟨hε, ht₀₁, hx_ac, hz_ac, hxD, hx_ode, hz_ode⟩ := htraj
  let B_clm := blockDiagCLM νU νE B
  let s := staticFilter νE νU f B κ w h α
  let N_bar := filteredFieldSupOn νE νU f B κ w h α x t₀ t₁
  let l_se := filterGainSup νE νU B h X
  let e_bar := essSupNormOn (estimationError νE x xHatDot) (Icc t₀ t₁)
  let lam : ℝ := ε⁻¹ - l_sx * ‖B_clm‖
  have hlam : 0 < lam := sub_pos.mpr hgain
  let lsx_nn : ℝ≥0 := ⟨l_sx, hl_sx_nn⟩
  have hs_lipOn : LipschitzOnWith lsx_nn s X := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact hl_sx a ha b hb
  have hx_map : MapsTo x (uIcc t₀ t₁) X := fun τ hτ ↦ hxX τ ((uIcc_of_le ht₀₁) ▸ hτ)
  have hsx_ac : AbsolutelyContinuousOnInterval (fun τ ↦ s (x τ)) t₀ t₁ :=
    hs_lipOn.comp_absolutelyContinuousOnInterval hx_map hx_ac
  let zTilde : ℝ → WithNorm (∀ i, U i) νU := fun τ ↦ z τ - s (x τ)
  have hzTilde_ac : AbsolutelyContinuousOnInterval zTilde t₀ t₁ := hz_ac.sub hsx_ac
  let u : ℝ → ℝ := fun τ ↦ ‖zTilde τ‖
  have hu_ac : AbsolutelyContinuousOnInterval u t₀ t₁ :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hzTilde_ac
  have hx_cont : ContinuousOn x (Icc t₀ t₁) := (uIcc_of_le ht₀₁).symm ▸ hx_ac.continuousOn
  have ha_well : ∀ y ∈ X, ∀ i : Fin N, controlLieVec (B i) (h i) (y.val i) ≠ 0 :=
    fun y hy ↦ hwell.2 y (hXD hy)
  have hN_nn : 0 ≤ N_bar :=
    (norm_nonneg _).trans
      (le_filteredFieldSupOn νU hf hκ hh hα hwell hx_cont hxD ⟨le_rfl, ht₀₁⟩)
  have hlse_nn : 0 ≤ l_se :=
    (norm_nonneg _).trans
      (le_filterGainSup νU B hh hX ha_well (hxX t₀ ⟨le_rfl, ht₀₁⟩))
  have he_nn : 0 ≤ e_bar := essSupNormOn_nonneg _ _
  let bConst : ℝ := l_sx * N_bar + ε⁻¹ * l_se * e_bar
  have hbConst_nn : 0 ≤ bConst := by positivity
  have hioo : ∀ᵐ τ ∂volume.restrict (Icc t₀ t₁), τ ∈ Ioo t₀ t₁ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hcnt : ({t₀, t₁} : Set ℝ).Countable := by simp
    filter_upwards [compl_mem_ae_iff.mpr (hcnt.measure_zero volume)] with τ hne hτ
    exact ⟨lt_of_le_of_ne hτ.1 (Ne.symm fun h0 ↦ hne (Or.inl h0)),
      lt_of_le_of_ne hτ.2 fun h1 ↦ hne (Or.inr h1)⟩
  have hae_e := ae_norm_le_essSupNormOn he_meas he_ess
  have hae_s_eq := ae_dynamicFilterMap_eq_perturbedStaticFilter νU
    ⟨hε, ht₀₁, hx_ac, hz_ac, hxD, hx_ode, hz_ode⟩
  have hae_deriv : ∀ᵐ τ ∂volume.restrict (Icc t₀ t₁),
      DifferentiableAt ℝ u τ → deriv u τ ≤ (-lam) * u τ + bConst := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have h1 := (ae_restrict_iff' measurableSet_Icc).mp hioo
    have h2 := hz_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    have h3 := hsx_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    have h4 := hx_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    have h5 := (ae_restrict_iff' measurableSet_Icc).mp hz_ode
    have h6 := (ae_restrict_iff' measurableSet_Icc).mp hx_ode
    have h7 := (ae_restrict_iff' measurableSet_Icc).mp hae_e
    have h8 := (ae_restrict_iff' measurableSet_Icc).mp hae_s_eq
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8] with
      τ hτ_ioo hz_d hsx_d hx_d hτ_zode hτ_xode hτ_e hτ_seq hτ_icc hu_d
    rcases eq_or_ne (zTilde τ) 0 with hz0 | hz_ne
    · have hu0 : u τ = 0 := by simp [u, hz0]
      have hmin : IsLocalMin u τ := Filter.Eventually.of_forall fun σ ↦ by
        rw [hu0]
        exact norm_nonneg _
      rw [hmin.deriv_eq_zero, hu0, mul_zero, zero_add]
      exact hbConst_nn
    · have hu_pos : 0 < u τ := norm_pos_iff.mpr hz_ne
      have huicc : τ ∈ uIcc t₀ t₁ := (uIcc_of_le ht₀₁).symm ▸ hτ_icc
      have hz_d' := hz_d huicc
      have hsx_d' := hsx_d huicc
      have hx_d' := hx_d huicc
      have hzTilde_d : HasDerivAt zTilde (deriv z τ - deriv (fun σ ↦ s (x σ)) τ) τ :=
        hz_d'.hasDerivAt.sub hsx_d'.hasDerivAt
      have hwp_eq : u τ * deriv u τ =
          superiorWeakPairing (deriv z τ - deriv (fun σ ↦ s (x σ)) τ) (zTilde τ) :=
        norm_mul_deriv_norm_eq_weakPairing
          isCompatibleWeakPairing_superiorWeakPairing hzTilde_d hu_d
      have hwp_sub : superiorWeakPairing (deriv z τ - deriv (fun σ ↦ s (x σ)) τ) (zTilde τ) ≤
          superiorWeakPairing (deriv z τ) (zTilde τ) +
            ‖deriv (fun σ ↦ s (x σ)) τ‖ * u τ :=
        isCompatibleWeakPairing_superiorWeakPairing.sub_le_add_norm_mul_norm _ _ _
      let G := idealFastFilterField νE νU f B κ w h α ε
      let Gtilde := dynamicFastFilterField νE νU B h α ε
      have hz_deriv_eq : deriv z τ =
          G (x τ) (z τ) + (Gtilde (x τ) (z τ) (xHatDot τ) - G (x τ) (z τ)) := by
        rw [(hτ_zode hτ_icc).deriv]
        abel
      have hG_eq : G (x τ) (z τ) = (-ε⁻¹) • zTilde τ := by
        dsimp [G, zTilde, s]
        rw [idealFastFilterField_def, neg_smul, ← smul_neg]
        congr 1
        abel
      have hwp_z : superiorWeakPairing (deriv z τ) (zTilde τ) ≤
          -ε⁻¹ * u τ ^ 2 + ‖Gtilde (x τ) (z τ) (xHatDot τ) - G (x τ) (z τ)‖ * u τ := by
        rw [hz_deriv_eq]
        refine (isCompatibleWeakPairing_superiorWeakPairing.add_left _ _ _).trans ?_
        rw [hG_eq, superiorWeakPairing_neg_smul_self (inv_pos.mpr hε)]
        exact add_le_add le_rfl
          (isCompatibleWeakPairing_superiorWeakPairing.le_norm_mul_norm _ _)
      have hG_mismatch : ‖Gtilde (x τ) (z τ) (xHatDot τ) - G (x τ) (z τ)‖ ≤
          ε⁻¹ * l_se * e_bar := by
        have hsub : Gtilde (x τ) (z τ) (xHatDot τ) - G (x τ) (z τ) =
            ε⁻¹ • (dynamicFilterMap νE νU B h α (x τ) (z τ) (xHatDot τ) - s (x τ)) :=
          dynamicFastFilterField_sub_idealFastFilterField νE νU f B κ w h α ε
            (x τ) (z τ) (xHatDot τ)
        rw [hsub, hτ_seq hτ_icc, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε).le]
        have hm1 := norm_perturbedStaticFilter_sub_staticFilter_le νU hblock f B κ w h α
          (x τ) (estimationError νE x xHatDot τ)
        have hm2 := le_filterGainSup νU B hh hX ha_well (hxX τ hτ_icc)
        have hm3 := hτ_e hτ_icc
        calc ε⁻¹ * ‖perturbedStaticFilter νE νU f B κ w h α (x τ)
              (estimationError νE x xHatDot τ) - s (x τ)‖
          _ ≤ ε⁻¹ * (‖filterActuationGain νE νU B h (x τ)‖ *
                ‖estimationError νE x xHatDot τ‖) :=
              mul_le_mul_of_nonneg_left hm1 (inv_pos.mpr hε).le
          _ ≤ ε⁻¹ * (l_se * e_bar) := by
              gcongr
          _ = ε⁻¹ * l_se * e_bar := by ring
      have hsx_norm : ‖deriv (fun σ ↦ s (x σ)) τ‖ ≤ l_sx * ‖deriv x τ‖ :=
        norm_deriv_comp_le_of_lipschitzOnWith hl_sx hxX (hτ_ioo hτ_icc) hsx_d' hx_d'
      have hx_norm : ‖deriv x τ‖ ≤ N_bar + ‖B_clm‖ * u τ := by
        have hx_split : deriv x τ =
            filteredVectorField νE νU f B κ w h α (x τ) + B_clm (zTilde τ) := by
          rw [(hτ_xode hτ_icc).deriv, filteredVectorField_def]
          dsimp [B_clm, zTilde, s]
          rw [map_sub]
          abel
        rw [hx_split]
        have hN_le := le_filteredFieldSupOn νU hf hκ hh hα hwell hx_cont hxD hτ_icc
        calc ‖filteredVectorField νE νU f B κ w h α (x τ) + B_clm (zTilde τ)‖
          _ ≤ ‖filteredVectorField νE νU f B κ w h α (x τ)‖ + ‖B_clm (zTilde τ)‖ :=
              norm_add_le _ _
          _ ≤ N_bar + ‖B_clm‖ * u τ :=
              add_le_add hN_le (B_clm.le_opNorm _)
      have hsx_prod : ‖deriv (fun σ ↦ s (x σ)) τ‖ * u τ ≤
          (l_sx * N_bar + l_sx * ‖B_clm‖ * u τ) * u τ := by
        calc ‖deriv (fun σ ↦ s (x σ)) τ‖ * u τ
          _ ≤ (l_sx * ‖deriv x τ‖) * u τ :=
              mul_le_mul_of_nonneg_right hsx_norm hu_pos.le
          _ ≤ (l_sx * (N_bar + ‖B_clm‖ * u τ)) * u τ := by
              gcongr
          _ = (l_sx * N_bar + l_sx * ‖B_clm‖ * u τ) * u τ := by ring
      have hmul_le : deriv u τ * u τ ≤ ((-lam) * u τ + bConst) * u τ := by
        calc deriv u τ * u τ
          _ = u τ * deriv u τ := mul_comm _ _
          _ = superiorWeakPairing (deriv z τ - deriv (fun σ ↦ s (x σ)) τ) (zTilde τ) := hwp_eq
          _ ≤ superiorWeakPairing (deriv z τ) (zTilde τ) +
                ‖deriv (fun σ ↦ s (x σ)) τ‖ * u τ := hwp_sub
          _ ≤ (-ε⁻¹ * u τ ^ 2 + ‖Gtilde (x τ) (z τ) (xHatDot τ) - G (x τ) (z τ)‖ * u τ) +
                (l_sx * N_bar + l_sx * ‖B_clm‖ * u τ) * u τ := add_le_add hwp_z hsx_prod
          _ ≤ (-ε⁻¹ * u τ ^ 2 + (ε⁻¹ * l_se * e_bar) * u τ) +
                (l_sx * N_bar + l_sx * ‖B_clm‖ * u τ) * u τ := by
              gcongr
          _ = ((-lam) * u τ + bConst) * u τ := by
              dsimp [lam, bConst]
              ring
      exact le_of_mul_le_mul_right hmul_le hu_pos
  have hvoc := le_variation_of_constants_of_ae_deriv_le ht₀₁ hu_ac
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ -lam) volume t₀ t₁)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ bConst) volume t₀ t₁)
    hae_deriv ht
  have hexp_eval : ∫ σ in t₀..t, (-lam : ℝ) = -(lam * (t - t₀)) := by
    simp [mul_comm]
  have hint_le : ∫ τ in t₀..t, Real.exp (∫ σ in τ..t, (-lam : ℝ)) * bConst ≤
      bConst * (1 / lam) := by
    have heq : ∫ τ in t₀..t, Real.exp (∫ σ in τ..t, (-lam : ℝ)) * bConst =
        bConst * ∫ τ in t₀..t, Real.exp (-lam * (t - τ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp [mul_comm]
    rw [heq]
    exact mul_le_mul_of_nonneg_left (intervalIntegral_exp_neg_mul_sub_le hlam) hbConst_nn
  have hdiv_eq : bConst * (1 / lam) =
      dynamicFilterErrorBound ε l_sx ‖B_clm‖ N_bar l_se e_bar := by
    have hden_ne : 1 - ε * l_sx * ‖B_clm‖ ≠ 0 := by
      have hden_pos : 0 < 1 - ε * l_sx * ‖B_clm‖ := by
        have h1 : ε * (ε⁻¹ - l_sx * ‖B_clm‖) = 1 - ε * l_sx * ‖B_clm‖ := by
          field_simp [hε.ne']
        rw [← h1]
        exact mul_pos hε hlam
      exact hden_pos.ne'
    dsimp [bConst, lam]
    rw [dynamicFilterErrorBound_def]
    field_simp [hε.ne', hden_ne]
  rw [hexp_eval] at hvoc
  exact hvoc.trans (add_le_add le_rfl (hint_le.trans_eq hdiv_eq))

/-- **Dynamic filter tracking bound (`Proposition lem:z_tracks_s_bound`)** obtaining the compact
Lipschitz constant `l_{s,x}` automatically from
`exists_lipschitzOnWith_staticFilter_of_isCompact`. -/
theorem prop_dynamicFilterError_exists_lipschitz {νE : Seminorm ℝ (∀ i, E i)}
    [IsDefiniteSeminorm νE] (νU : Seminorm ℝ (∀ i, U i))
    [IsDefiniteSeminorm νU] (hblock : IsBlockMonotone νU)
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {D X : Set (WithNorm (∀ i, E i) νE)} (hXD : X ⊆ D) (hX : IsCompact X)
    (hf : ∀ i : Fin N, ∀ x ∈ D, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x,
      LipschitzOnWith C (fun y : WithNorm (∀ j, E j) νE ↦ f i y.val) s)
    (hκ : ∀ i : Fin N, ∀ xi : E i, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 xi, LipschitzOnWith C (κ i) s)
    (hh : ∀ i : Fin N, ContDiff ℝ 2 (h i))
    (hα : ∀ i : Fin N, ∀ r : ℝ, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 r, LipschitzOnWith C (α i) s)
    (hwell : IsStrongWellPosedFilter νE f B κ w h α D) :
    ∃ l_sx : ℝ, 0 ≤ l_sx ∧
      (∀ x ∈ X, ∀ y ∈ X,
        ‖staticFilter νE νU f B κ w h α x - staticFilter νE νU f B κ w h α y‖ ≤
          l_sx * ‖x - y‖) ∧
      ∀ {ε t₀ t₁ : ℝ} {x : ℝ → WithNorm (∀ i, E i) νE} {z : ℝ → WithNorm (∀ i, U i) νU}
        {xHatDot : ℝ → (∀ i, E i)},
        IsTwoTimeScaleTraj νE νU f B κ w h α D ε t₀ t₁ x z xHatDot →
        (∀ t ∈ Icc t₀ t₁, x t ∈ X) →
        AEStronglyMeasurable (estimationError νE x xHatDot) (volume.restrict (Icc t₀ t₁)) →
        MeasureTheory.eLpNorm (estimationError νE x xHatDot) ⊤ (volume.restrict (Icc t₀ t₁)) ≠ ⊤ →
        ε⁻¹ > l_sx * ‖blockDiagCLM νU νE B‖ →
        ∀ t ∈ Icc t₀ t₁,
          ‖z t - staticFilter νE νU f B κ w h α (x t)‖ ≤
            Real.exp (-((ε⁻¹ - l_sx * ‖blockDiagCLM νU νE B‖) * (t - t₀))) *
                ‖z t₀ - staticFilter νE νU f B κ w h α (x t₀)‖ +
              dynamicFilterErrorBound ε l_sx ‖blockDiagCLM νU νE B‖
                (filteredFieldSupOn νE νU f B κ w h α x t₀ t₁)
                (filterGainSup νE νU B h X)
                (essSupNormOn (estimationError νE x xHatDot) (Icc t₀ t₁)) := by
  obtain ⟨lsx, hlsx⟩ :=
    exists_lipschitzOnWith_staticFilter_of_isCompact νU hXD hX hf hκ hh hα hwell
  have hf_cont : ∀ i : Fin N, ContinuousOn (fun y : WithNorm (∀ j, E j) νE ↦ f i y.val) D :=
    fun i y hy ↦ by
      obtain ⟨C, s, hs, hlip⟩ := hf i y hy
      exact (hlip.continuousOn.continuousWithinAt (mem_of_mem_nhds hs)).mono_of_mem_nhdsWithin
        (nhdsWithin_le_nhds hs)
  have hκ_cont : ∀ i : Fin N, Continuous (κ i) := fun i ↦
    continuous_iff_continuousAt.mpr fun xi ↦ by
      obtain ⟨C, s, hs, hlip⟩ := hκ i xi
      exact hlip.continuousOn.continuousAt hs
  have hh_c1 : ∀ i : Fin N, ContDiff ℝ 1 (h i) := fun i ↦ (hh i).of_le one_le_two
  have hα_cont : ∀ i : Fin N, Continuous (α i) := fun i ↦
    continuous_iff_continuousAt.mpr fun r ↦ by
      obtain ⟨C, s, hs, hlip⟩ := hα i r
      exact hlip.continuousOn.continuousAt hs
  have hlip : ∀ a ∈ X, ∀ b ∈ X,
      ‖staticFilter νE νU f B κ w h α a - staticFilter νE νU f B κ w h α b‖ ≤
        (lsx : ℝ) * ‖a - b‖ := fun a ha b hb ↦ by
    simpa only [dist_eq_norm] using hlsx.dist_le_mul a ha b hb
  exact ⟨lsx, lsx.2, hlip, fun htraj hxX he_meas he_ess hgain t ht ↦
    prop_dynamicFilterError νU hblock hXD hX hf_cont hκ_cont hh_c1 hα_cont hwell lsx.2 hlip
      htraj hxX he_meas he_ess hgain ht⟩

end PropositionOne

end Papers.arxiv_2603_03632

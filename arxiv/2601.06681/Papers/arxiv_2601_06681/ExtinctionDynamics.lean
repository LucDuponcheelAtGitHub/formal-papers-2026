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

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.PDE.DirichletSemigroup.BoundarySemigroup
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2601_06681.DispersalOperator
public import Papers.arxiv_2601_06681.EllipticWater
public import Papers.arxiv_2601_06681.FunctionSpaces
public import Papers.arxiv_2601_06681.KineticStates
public import Papers.arxiv_2601_06681.LocalWellPosedness
public import Papers.arxiv_2601_06681.Model
public import Papers.arxiv_2601_06681.WaterDuhamel

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2601_06681.WellPosedness
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Resolvent.Basic

/-!
# Global Extinction Below the Critical Biomass Threshold (`arXiv:2601.06681v2`)

This module formalizes the global vegetation extinction criterion in Section 4.1 of Tadej,
Martinez-Garcia, and Hecht (`arXiv:2601.06681v2`), proved under standard Lean axioms:

- **Desert equilibrium**: `W₀ := waterProfile hΩ.isC11Domain hd_w A 0` is invariant under
  `waterDuhamel` (`waterDuhamel_waterProfile_zero`, `isMildKlausmeierSolution_desert`).
- **Quantitative $L^\infty$ decay**: for mild solutions with nonnegative `(v₀, w₀)` and
  `‖v₀‖ < B / R₁` (`R₁ = max ‖w₀‖ A`), we prove `norm_vegetation_le_logisticUpperBound`,
  `norm_water_sub_waterProfile_zero_le`, the resonance-free bound for all `B > 0`
  (`norm_water_sub_waterProfile_zero_le_split`), and closed-form `B ≠ 1` / `B = 1` bounds
  (`norm_water_sub_waterProfile_zero_le_of_ne_one`,
  `norm_water_sub_waterProfile_zero_le_of_eq_one`).
- **Global extinction**: uniform and pointwise convergence `(v(t), w(t)) → (0, W₀)`
  (`extinction_of_vegetation`, `tendsto_pointwise_of_extinction`), global well-posedness with
  extinction (`exists_unique_global_extinction_solution`), and a 1D positive-biomass witness
  (`exists_positive_initial_extinction_1D`).
- **Sharpness and erratum witnesses**: boundary constancy
  `logisticUpperBound_eq_const_at_threshold` and counterexample
  `exists_mildSolution_violating_max_v0_bound` for `M = max ‖v₀‖ A`.

## Main declarations

- `waterDuhamel_waterProfile_zero`, `isMildKlausmeierSolution_desert`
- `integral_exp_conv_le_split`, `integral_exp_conv_eq_of_ne_one`, `integral_exp_conv_eq_one`
- `norm_vegetation_le_logisticUpperBound`, `norm_water_sub_waterProfile_zero_le`,
  `norm_water_sub_waterProfile_zero_le_split`, `norm_water_sub_waterProfile_zero_le_of_ne_one`,
  `norm_water_sub_waterProfile_zero_le_of_eq_one`
- `extinction_of_vegetation`, `tendsto_pointwise_of_extinction`,
  `exists_unique_global_extinction_solution`, `exists_positive_initial_extinction_1D`
- `logisticUpperBound_eq_const_at_threshold`, `exists_mildSolution_violating_max_v0_bound`

## Source correspondence

- `main.tex`, Section 4.1 (`\label{thm:Exinction-Of-Vegetation}`):
  `waterDuhamel_waterProfile_zero`, `isMildKlausmeierSolution_desert`,
  `norm_vegetation_le_logisticUpperBound`, `norm_water_sub_waterProfile_zero_le`,
  `norm_water_sub_waterProfile_zero_le_split`, `norm_water_sub_waterProfile_zero_le_of_ne_one`,
  `norm_water_sub_waterProfile_zero_le_of_eq_one`, `extinction_of_vegetation`,
  `tendsto_pointwise_of_extinction`, `exists_unique_global_extinction_solution`,
  `exists_positive_initial_extinction_1D`, `logisticUpperBound_eq_const_at_threshold`,
  `exists_mildSolution_violating_max_v0_bound`.

### Statement Discrepancies Documented

- In Section 4.1 (`\label{thm:Exinction-Of-Vegetation}`), `M = max{‖v₀‖_∞, A}` is a slip for
  `R₁ = max{‖w₀‖_∞, A}` from Section 2.2 (`\label{thm:Non-negativity}`); see
  `exists_mildSolution_violating_max_v0_bound`.
- At `‖v₀‖_∞ = B / R₁`, the logistic upper bound stays constant at `B / R₁ > 0`; strict
  `‖v₀‖ < B / max ‖w₀‖ A` is required (`logisticUpperBound_eq_const_at_threshold`).
- Step 2 of `\label{thm:Exinction-Of-Vegetation}` divides by `B - 1`, which is singular at
  `B = 1` (or `2 * B = 1`); both the resonance-free bound for all `B > 0` and exact
  `B ≠ 1` / `B = 1` bounds are proved here.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2601_06681

open TauCeti TauCeti.PDE TauCeti.Semigroups

attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p
  W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Section 1: Stationary desert water invariance under `waterDuhamel` -/

section DesertEquilibrium

variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0}

private theorem toLp_two_waterProfile_zero_eq_resolvent {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n)))) {d_w : ℝ} (hd_w : 0 < d_w)
    (A : ℝ) : dirichletC0ToL2 hΩ.isBounded (waterProfile hΩ hd_w A 0) =
      dirichletResolventL2 Ω (inv_pos.mpr hd_w)
        (d_w⁻¹ • CZeroOmega.toLp Ω 2 hΩ.isBounded (CZeroOmega.constIndicator Ω A)) := by
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, A₂ = CZeroOmega.toLp Ω 2 hΩ.isBounded (CZeroOmega.constIndicator Ω A) :=
    ⟨_, rfl⟩
  obtain ⟨u, ⟨hu_weak, hu_ae⟩, -⟩ := existsUnique_waterProfile_weak hΩ hd_w A 0
  rw [← hA₂]
  have hu_res : u = dirichletResolventW1p0 Ω (inv_pos.mpr hd_w) (d_w⁻¹ • A₂) := by
    refine eq_dirichletResolventW1p0 Ω (inv_pos.mpr hd_w) fun v ↦ mul_left_cancel₀ hd_w.ne' ?_
    have hu_eq := hu_weak.energyFormH1_eq_dirichletForcing v; rw [← hA₂] at hu_eq
    have hrhs : dirichletForcing A₂ v = d_w * ⟪d_w⁻¹ • A₂, W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
      rw [dirichletForcing_apply, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hd_w.ne',
        one_mul]
    have hlhs : d_w * dirichletForm Ω d_w⁻¹ u v =
        energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
          (fun x ↦ (0 : CZeroOmega Ω) x ^ 2 + 1) (u : W1p volume Ω 2) (v : W1p volume Ω 2) := by
      rw [dirichletForm_eq_setIntegral, ← integral_const_mul, energyFormH1_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [CZeroOmega.zero_apply, energyIntegrand_apply, jetField_apply, driftForm_apply,
        Pi.zero_apply, zero_mul, add_zero, massForm_apply, matrixBilinearForm_apply,
        Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_zero, dotProduct_zero]
      rw [dotProduct_comm]; field_simp [hd_w.ne']; ring
    exact hlhs.trans (hu_eq.trans hrhs)
  rw [dirichletResolventL2_apply, ← hu_res]
  exact Lp.ext ((coeFn_dirichletC0ToL2 hΩ.isBounded _).trans hu_ae)

private theorem contractionSemigroup_resolvent_duhamel_eq {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : ContractionSemigroup X) {d_w t : ℝ} (hd_w : 0 < d_w) (ht : 0 ≤ t) (f : X) {x : X}
    (hx : x = S.resolvent d_w⁻¹ (inv_pos.mpr hd_w) (d_w⁻¹ • f)) :
    x = Real.exp (-t) • S (d_w * t).toNNReal x +
      ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • S (d_w * (t - s)).toNNReal f := by
  let S₀ := S.toStronglyContinuousSemigroup
  have hlam : 0 < d_w⁻¹ := inv_pos.mpr hd_w
  have hx_dom : x ∈ S₀.domain := hx ▸ S.resolvent_mem_domain d_w⁻¹ hlam (d_w⁻¹ • f)
  have hx_gen : S₀.generator ⟨x, by rw [S₀.generator_domain]; exact hx_dom⟩ = d_w⁻¹ • (x - f) := by
    subst hx; have hinv := S.resolventRightInv d_w⁻¹ hlam (d_w⁻¹ • f)
    change d_w⁻¹ • _ - S₀.generator ⟨_, _⟩ = d_w⁻¹ • f at hinv
    exact (eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hinv).symm).trans (smul_sub _ _ _).symm
  let k : ℝ → X := fun r ↦ Real.exp (-r) • S₀.realOperator (d_w * r) x
  let k' : ℝ → X := fun r ↦ -(Real.exp (-r) • S₀.realOperator (d_w * r) f)
  have hk_cont : Continuous k := (Real.continuous_exp.comp continuous_neg).smul
    ((S₀.continuous_realOperator_apply x).comp (continuous_const.mul continuous_id))
  have hk'_cont : Continuous k' := (((Real.continuous_exp.comp continuous_neg).smul
    ((S₀.continuous_realOperator_apply f).comp (continuous_const.mul continuous_id)))).neg
  have hderiv : ∀ r ∈ Set.Ioo 0 t, HasDerivWithinAt k (k' r) (Set.Ioi r) r := fun r hr ↦ by
    have hdr_pos : 0 < d_w * r := mul_pos hd_w hr.1
    have horb := S₀.realOperator_hasDerivWithinAt_Ici ⟨x, hx_dom⟩ hdr_pos.le
    rw [S₀.realOperator_generator_map ⟨x, hx_dom⟩, hx_gen] at horb
    have hscale : HasDerivAt (fun q : ℝ ↦ d_w * q) d_w r := by
      simpa using (hasDerivAt_id r).const_mul d_w
    have hexp : HasDerivAt (fun q : ℝ ↦ Real.exp (-q)) (-Real.exp (-r)) r := by
      simpa using (hasDerivAt_neg r).exp
    refine (hexp.smul (HasDerivAt.scomp r (horb.hasDerivAt (Ici_mem_nhds hdr_pos))
      hscale)).hasDerivWithinAt.congr_deriv ?_
    dsimp only [k', Function.comp_def]
    rw [map_smul, smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hd_w.ne', mul_one,
      map_sub, smul_sub, neg_smul]; abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    hk_cont.continuousOn hderiv (hk'_cont.intervalIntegrable (μ := volume) 0 t)
  have hchg : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • S₀.realOperator (d_w * (t - s)) f =
      ∫ r in (0 : ℝ)..t, Real.exp (-r) • S₀.realOperator (d_w * r) f := by
    simpa only [sub_zero, sub_self] using intervalIntegral.integral_comp_sub_left
      (fun r ↦ Real.exp (-r) • S₀.realOperator (d_w * r) f) t (a := 0) (b := t)
  have hk0 : k 0 = x := by
    dsimp only [k]; rw [neg_zero, Real.exp_zero, mul_zero, S₀.realOperator_zero_apply, one_smul]
  have hkt : k t = Real.exp (-t) • S (d_w * t).toNNReal x := by
    dsimp only [k]
    rw [S₀.realOperator_def, ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  have hreal_congr : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • S (d_w * (t - s)).toNNReal f =
      ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • S₀.realOperator (d_w * (t - s)) f :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [S₀.realOperator_def, ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  rw [hk0, hkt, intervalIntegral.integral_neg, ← hchg, ← hreal_congr] at hftc
  exact sub_eq_iff_eq_add'.mp (by rw [← neg_sub, ← hftc, neg_neg])

private theorem lpTwoToOne_dirichletSemigroupL2 {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (τ : ℝ≥0)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    lpTwoToOne hΩb (dirichletSemigroupL2 Ω τ f) =
      dirichletSemigroupL1 (Ω := Ω) hΩb τ (lpTwoToOne hΩb f) := by
  have hf2 : MemLp (lpTwoToOne hΩb f : EuclideanSpace ℝ (Fin n) → ℝ) 2
      (volume.restrict (Ω : Set _)) := (Lp.memLp f).ae_eq (coeFn_lpTwoToOne hΩb f).symm
  have h1 := dirichletSemigroupL1_apply_of_memLp_two (Ω := Ω) hΩb τ (lpTwoToOne hΩb f) hf2
  rw [show hf2.toLp (lpTwoToOne hΩb f) = f from
    Lp.ext (hf2.coeFn_toLp.trans (coeFn_lpTwoToOne hΩb f))] at h1
  exact Lp.ext ((coeFn_lpTwoToOne hΩb _).trans h1.symm)

/-- The desert stationary water profile `W₀ := waterProfile hΩ.isC11Domain hd_w A 0` is a
fixed point of `waterDuhamel` under constant rainfall forcing `A 1_Ω` on `[0, T]`. -/
theorem waterDuhamel_waterProfile_zero (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T : ℝ} (hd_w : 0 < d_w) (hT : 0 < T) (A : ℝ)
    (hg : ContinuousOn (fun _ : ℝ ↦ CZeroOmega.constIndicator Ω A) (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    waterDuhamel hα hα1 hΩ hd_w hT (waterProfile hΩ.isC11Domain hd_w A 0) hg t =
      waterProfile hΩ.isC11Domain hd_w A 0 := by
  obtain ⟨W₀, hW₀⟩ : ∃ W₀, W₀ = waterProfile hΩ.isC11Domain hd_w A 0 := ⟨_, rfl⟩
  obtain ⟨gA, hgA⟩ : ∃ gA, gA = CZeroOmega.constIndicator Ω A := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, A₂ = CZeroOmega.toLp Ω 2 hΩ.isBounded gA := ⟨_, rfl⟩
  obtain ⟨W₂, hW₂⟩ : ∃ W₂, W₂ = dirichletC0ToL2 hΩ.isBounded W₀ := ⟨_, rfl⟩
  have hW₂_res : W₂ = (dirichletSemigroupL2 Ω).resolvent d_w⁻¹ (inv_pos.mpr hd_w) (d_w⁻¹ • A₂) := by
    rw [hW₂, hA₂, hW₀, hgA, dirichletSemigroupL2_resolvent Ω (inv_pos.mpr hd_w)]
    exact toLp_two_waterProfile_zero_eq_resolvent hΩ.isC11Domain hd_w A
  have hL2 := contractionSemigroup_resolvent_duhamel_eq (dirichletSemigroupL2 Ω) hd_w ht.1 A₂
    hW₂_res
  have hW₁ : lpTwoToOne hΩ.isBounded W₂ = dirichletC0ToL1 hΩ.isBounded W₀ := by
    rw [hW₂, lpTwoToOne_dirichletC0ToL2]
  have hA₁ : lpTwoToOne hΩ.isBounded A₂ = CZeroOmega.toLp Ω 1 hΩ.isBounded gA := by
    rw [hA₂]; exact Lp.ext ((coeFn_lpTwoToOne hΩ.isBounded _).trans
      ((CZeroOmega.coeFn_toLp Ω 2 hΩ.isBounded gA).trans
        (CZeroOmega.coeFn_toLp Ω 1 hΩ.isBounded gA).symm))
  have hint : IntervalIntegrable
      (fun s ↦ Real.exp (-(t - s)) • dirichletSemigroupL2 Ω (d_w * (t - s)).toNNReal A₂)
      volume 0 t := by
    have hc : Continuous (fun s ↦ Real.exp (-(t - s)) •
        dirichletSemigroupL2 Ω (d_w * (t - s)).toNNReal A₂) := by
      have hc0 : Continuous (fun s ↦ Real.exp (-(t - s)) •
          (dirichletSemigroupL2 Ω).realOperator (d_w * (t - s)) A₂) :=
        (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).smul
          (((dirichletSemigroupL2 Ω).continuous_realOperator_apply A₂).comp
            (continuous_const.mul (continuous_const.sub continuous_id)))
      refine hc0.congr fun s ↦ ?_
      rw [StronglyContinuousSemigroup.realOperator_def,
        ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    exact hc.intervalIntegrable 0 t
  rw [← hW₀]
  apply dirichletC0ToL1_injective Ω.isOpen hΩ.isBounded
  rw [toLp_one_waterDuhamel_Icc hα hα1 hΩ hd_w hT W₀ hg ht]
  have hpush := congrArg (lpTwoToOne hΩ.isBounded) hL2
  rw [map_add, map_smul, lpTwoToOne_dirichletSemigroupL2, hW₁,
    ← (lpTwoToOne hΩ.isBounded).intervalIntegral_comp_comm hint] at hpush
  refine Eq.trans ?_ hpush.symm
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [map_smul, lpTwoToOne_dirichletSemigroupL2, hA₁, hgA]

/-- The spatially inhomogeneous desert state `(0, waterProfile hΩ.isC11Domain hd_w A 0)` is a
stationary mild solution of the coupled non-local Klausmeier system on `[0, T]`. -/
theorem isMildKlausmeierSolution_desert (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) (A B : ℝ) (hB : 0 ≤ B) {T : ℝ} (hT : 0 < T) :
    IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT
      0 (waterProfile hΩ.isC11Domain hd_w A 0)
      (fun _ ↦ 0) (fun _ ↦ waterProfile hΩ.isC11Domain hd_w A 0) := by
  let W₀ := waterProfile hΩ.isC11Domain hd_w A 0
  have hzero_mul : ∀ w : CZeroOmega Ω, ((0 : CZeroOmega Ω).mul 0).mul w = 0 := fun _ ↦ by
    ext x; simp
  have hforce : (fun _ : ℝ ↦ -(((0 : CZeroOmega Ω).mul 0).mul (dirichletC0ToCZeroOmega Ω W₀)) +
      CZeroOmega.constIndicator Ω A) = fun _ ↦ CZeroOmega.constIndicator Ω A := by ext s x; simp
  refine (isMildKlausmeierSolution_iff hα hα1 hJ hΩ hd_v hd_w A B hB hT 0 W₀ _ _).2
    ⟨continuousOn_const, continuousOn_const, ?_⟩
  rw [hforce]
  exact ⟨continuousOn_const, fun t ht ↦
    ⟨by simp only [hzero_mul, map_zero, intervalIntegral.integral_zero, add_zero],
      (waterDuhamel_waterProfile_zero hα hα1 hΩ hd_w hT A continuousOn_const ht).symm⟩⟩

end DesertEquilibrium

/-! ### Section 2: Quantitative finite-time $L^\infty$ decay bounds -/

section QuantitativeBounds

variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0}

private theorem intervalIntegrable_exp_mul_of_continuousOn {t T : ℝ} (ht : t ∈ Set.Icc 0 T)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) :
    IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) * g s) volume 0 t :=
  ((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn.mul
    (hg.mono (Set.Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1

private theorem intervalIntegrable_const_exp_conv (C κ t : ℝ) :
    IntervalIntegrable (fun s ↦ C * (Real.exp (-(t - s)) * Real.exp (-κ * s))) volume 0 t :=
  (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 t

/-- Resonance-free split-integral estimate for `∫₀ᵗ e^{-(t-s)} e^{-κ s} ds`, valid for every
decay rate `κ > 0` and `t ≥ 0` without case splits at `κ = 1`. -/
theorem integral_exp_conv_le_split {κ t : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * Real.exp (-κ * s) ≤
      (t / 2) * Real.exp (-(t / 2)) + (t / 2) * Real.exp (-κ * (t / 2)) := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (-(t - s)) * Real.exp (-κ * s)
  have hf : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 (t / 2)) (hf.intervalIntegrable (μ := volume) (t / 2) t)
  have h1 : ∫ s in (0 : ℝ)..(t / 2), f s ≤ (t / 2) * Real.exp (-(t / 2)) := by
    refine (intervalIntegral.integral_mono_on (by linarith)
      (hf.intervalIntegrable (μ := volume) 0 (t / 2))
      (intervalIntegrable_const (c := Real.exp (-(t / 2))) (μ := volume)) fun s hs ↦ ?_).trans_eq ?_
    · exact (mul_le_mul (Real.exp_le_exp.mpr (by linarith [hs.2]))
        (Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hκ.le]))
        (Real.exp_nonneg _) (Real.exp_nonneg _)).trans_eq (mul_one _)
    · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h2 : ∫ s in (t / 2)..t, f s ≤ (t / 2) * Real.exp (-κ * (t / 2)) := by
    refine (intervalIntegral.integral_mono_on (by linarith)
      (hf.intervalIntegrable (μ := volume) (t / 2) t)
      (intervalIntegrable_const (c := Real.exp (-κ * (t / 2))) (μ := volume))
      fun s hs ↦ ?_).trans_eq ?_
    · exact (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith [hs.2]))
        (Real.exp_le_exp.mpr (by nlinarith [hs.1, hκ.le]))
        (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  linarith

/-- Exact closed-form evaluation of `∫₀ᵗ e^{-(t-s)} e^{-κ s} ds` for `κ ≠ 1`. -/
theorem integral_exp_conv_eq_of_ne_one {κ : ℝ} (hκ : κ ≠ 1) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * Real.exp (-κ * s) =
      (Real.exp (-t) - Real.exp (-κ * t)) / (κ - 1) := by
  have hsub_ne : κ - 1 ≠ 0 := sub_ne_zero.mpr hκ
  let F : ℝ → ℝ := fun s ↦ -((κ - 1)⁻¹ * Real.exp (-t + (1 - κ) * s))
  let f : ℝ → ℝ := fun s ↦ Real.exp (-(t - s)) * Real.exp (-κ * s)
  have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt F (f s) s := fun s _ ↦ by
    have hl : HasDerivAt (fun r : ℝ ↦ -t + (1 - κ) * r) (1 - κ) s := by
      simpa using ((hasDerivAt_id s).const_mul (1 - κ)).const_add (-t)
    refine (hl.exp.const_mul (κ - 1)⁻¹).neg.congr_deriv ?_
    dsimp only [f]; rw [← Real.exp_add, show -(t - s) + -κ * s = -t + (1 - κ) * s by ring]
    field_simp [hsub_ne]; ring
  have hf_int : IntervalIntegrable f volume 0 t := by
    simpa only [one_mul] using intervalIntegrable_const_exp_conv 1 κ t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf_int]
  dsimp only [F]; rw [mul_zero, add_zero, show -t + (1 - κ) * t = -κ * t by ring]
  field_simp [hsub_ne]; ring

/-- Exact closed-form evaluation of `∫₀ᵗ e^{-(t-s)} e^{-s} ds = t e^{-t}` at `κ = 1`. -/
theorem integral_exp_conv_eq_one (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * Real.exp (-s) = t * Real.exp (-t) := by
  rw [intervalIntegral.integral_congr fun s _ ↦ by
      rw [← Real.exp_add, show -(t - s) + -s = -t by ring],
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Quantitative finite-time $L^\infty$ decay of biomass: for any mild solution `(v, w)` on
`[0, T]` with nonnegative `(v₀, w₀)` and `‖v₀‖ < B / max ‖w₀‖ A`, both the logistic comparison
bound and its exponential upper bound hold in `CZeroOmega Ω` norm. -/
theorem norm_vegetation_le_logisticUpperBound (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w A B T : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) (hA : 0 < A) (hB : 0 < B) (hT : 0 < T)
    {v₀ : CZeroOmega Ω} {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hv₀ : ∀ x, 0 ≤ v₀ x) (hw₀ : ∀ x, 0 ≤ w₀ x) (hv₀_lt : ‖v₀‖ < B / max ‖w₀‖ A)
    {v : ℝ → CZeroOmega Ω} {w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB.le hT v₀ w₀ v w)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖v t‖ ≤ logisticUpperBound (max ‖w₀‖ A) B ‖v₀‖ t ∧
      ‖v t‖ ≤ (B * ‖v₀‖ / (B - max ‖w₀‖ A * ‖v₀‖)) * Real.exp (-B * t) := by
  have hR₁ : 0 < max ‖w₀‖ A := lt_of_lt_of_le hA (le_max_right _ _)
  have hpos := nonneg_and_water_le_of_isMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w hA.le B
    hB.le hT hv₀ hw₀ h t ht
  have hlog := le_logisticUpperBound_of_isMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w hA hB hT
    hv₀ hw₀ hv₀_lt.le h t ht
  have hnn := logisticUpperBound_nonneg hR₁ hB (norm_nonneg v₀) hv₀_lt.le t
  have hnorm_le : ‖v t‖ ≤ logisticUpperBound (max ‖w₀‖ A) B ‖v₀‖ t :=
    CZeroOmega.norm_le_iff.mpr ⟨hnn, fun x ↦ abs_le.2 ⟨by linarith [hpos.1 x], (hlog x).1⟩⟩
  exact ⟨hnorm_le, hnorm_le.trans (logisticUpperBound_le_exp_of_lt hR₁ hB (norm_nonneg _) hv₀_lt t)⟩

/-- Duhamel $L^\infty$ deviation estimate between `w(t)` and the desert stationary water profile
`W₀ := waterProfile hΩ.isC11Domain hd_w A 0` on `[0, T]`. -/
theorem norm_water_sub_waterProfile_zero_le (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w A B T : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) (hA : 0 < A) (hB : 0 ≤ B) (hT : 0 < T)
    {v₀ : CZeroOmega Ω} {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hv₀ : ∀ x, 0 ≤ v₀ x) (hw₀ : ∀ x, 0 ≤ w₀ x)
    {v : ℝ → CZeroOmega Ω} {w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ w₀ v w)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖w t - waterProfile hΩ.isC11Domain hd_w A 0‖ ≤
      Real.exp (-t) * ‖w₀ - waterProfile hΩ.isC11Domain hd_w A 0‖ +
        max ‖w₀‖ A * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖v s‖ ^ 2 := by
  let R₁ := max ‖w₀‖ A
  have hR₁ : 0 ≤ R₁ := hA.le.trans (le_max_right _ _)
  have hpos := nonneg_and_water_le_of_isMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w hA.le B hB
    hT hv₀ hw₀ h
  have hgA : ContinuousOn (fun _ : ℝ ↦ CZeroOmega.constIndicator Ω A) (Set.Icc 0 T) :=
    continuousOn_const
  have hsub := norm_waterDuhamel_sub_le hα hα1 hΩ hd_w hT w₀
    (waterProfile hΩ.isC11Domain hd_w A 0) h.continuousOn_waterForcing hgA ht
  rw [← h.w_eq ht h.continuousOn_waterForcing,
    waterDuhamel_waterProfile_zero hα hα1 hΩ hd_w hT A hgA ht] at hsub
  have hint1 := intervalIntegrable_exp_mul_of_continuousOn ht
    ((h.continuousOn_waterForcing.sub hgA).norm)
  have hint2 :=
    (intervalIntegrable_exp_mul_of_continuousOn ht (h.continuousOn_fst.norm.pow 2)).const_mul R₁
  have hmono : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) *
        ‖(-(((v s).mul (v s)).mul (dirichletC0ToCZeroOmega Ω (w s))) +
            CZeroOmega.constIndicator Ω A) -
          CZeroOmega.constIndicator Ω A‖ ≤
      R₁ * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖v s‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.1 hint1 hint2 fun s hs ↦ ?_
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hw_norm : ‖dirichletC0ToCZeroOmega Ω (w s)‖ ≤ R₁ := by
      rw [(dirichletC0ToCZeroOmega Ω).norm_map]
      exact (DirichletC0Space.norm_le_iff (w s) hR₁).2 fun x ↦
        abs_le.2 ⟨by linarith [((hpos s hsT).2 x).1], ((hpos s hsT).2 x).2⟩
    have hdiff : (-(((v s).mul (v s)).mul (dirichletC0ToCZeroOmega Ω (w s))) +
          CZeroOmega.constIndicator Ω A) - CZeroOmega.constIndicator Ω A =
        -(((v s).mul (v s)).mul (dirichletC0ToCZeroOmega Ω (w s))) := by abel
    have hreact : ‖((v s).mul (v s)).mul (dirichletC0ToCZeroOmega Ω (w s))‖ ≤ R₁ * ‖v s‖ ^ 2 :=
      (CZeroOmega.norm_mul_le _ _).trans
        ((mul_le_mul ((CZeroOmega.norm_mul_le _ _).trans_eq (sq _).symm) hw_norm
          (norm_nonneg _) (sq_nonneg _)).trans_eq (mul_comm _ _))
    rw [hdiff, norm_neg]
    exact (mul_le_mul_of_nonneg_left hreact (Real.exp_nonneg _)).trans_eq (by ring)
  linarith

/-- Uniform resonance-free quantitative $L^\infty$ bound on `‖w t - W₀‖` valid for all `B > 0`
(including `2 * B = 1` and `B = 1`). -/
theorem norm_water_sub_waterProfile_zero_le_split (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w A B T : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) (hA : 0 < A) (hB : 0 < B) (hT : 0 < T)
    {v₀ : CZeroOmega Ω} {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hv₀ : ∀ x, 0 ≤ v₀ x) (hw₀ : ∀ x, 0 ≤ w₀ x) (hv₀_lt : ‖v₀‖ < B / max ‖w₀‖ A)
    {v : ℝ → CZeroOmega Ω} {w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB.le hT v₀ w₀ v w)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖w t - waterProfile hΩ.isC11Domain hd_w A 0‖ ≤
      Real.exp (-t) * ‖w₀ - waterProfile hΩ.isC11Domain hd_w A 0‖ +
        max ‖w₀‖ A * (B * ‖v₀‖ / (B - max ‖w₀‖ A * ‖v₀‖)) ^ 2 *
          ((t / 2) * Real.exp (-(t / 2)) + (t / 2) * Real.exp (-B * t)) := by
  let R₁ := max ‖w₀‖ A
  let C₀ := B * ‖v₀‖ / (B - R₁ * ‖v₀‖)
  have hR₁ : 0 < R₁ := lt_of_lt_of_le hA (le_max_right _ _)
  have hbase := norm_water_sub_waterProfile_zero_le hα hα1 hJ hΩ hd_v hd_w hA hB.le hT hv₀ hw₀ h ht
  have hint1 := intervalIntegrable_exp_mul_of_continuousOn ht (h.continuousOn_fst.norm.pow 2)
  have hint2 := intervalIntegrable_const_exp_conv (C₀ ^ 2) (2 * B) t
  have hmono : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖v s‖ ^ 2 ≤
      C₀ ^ 2 * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * Real.exp (-(2 * B) * s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.1 hint1 hint2 fun s hs ↦ ?_
    have hvs := (norm_vegetation_le_logisticUpperBound hα hα1 hJ hΩ hd_v hd_w hA hB hT
      hv₀ hw₀ hv₀_lt h ⟨hs.1, hs.2.trans ht.2⟩).2
    have hsq : ‖v s‖ ^ 2 ≤ C₀ ^ 2 * Real.exp (-(2 * B) * s) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hvs 2).trans_eq ?_
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 1; congr 1; ring
    exact (mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg _)).trans_eq (by ring)
  have hsp := integral_exp_conv_le_split (κ := 2 * B) (by positivity) ht.1
  rw [show -(2 * B) * (t / 2) = -B * t by ring] at hsp
  linarith [hbase, mul_le_mul_of_nonneg_left hmono hR₁.le,
    mul_le_mul_of_nonneg_left hsp (show 0 ≤ R₁ * C₀ ^ 2 by positivity)]

private theorem norm_water_sub_le_linear_integral (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w A B T : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) (hA : 0 < A) (hB : 0 < B) (hT : 0 < T)
    {v₀ : CZeroOmega Ω} {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hv₀ : ∀ x, 0 ≤ v₀ x) (hw₀ : ∀ x, 0 ≤ w₀ x) (hv₀_lt : ‖v₀‖ < B / max ‖w₀‖ A)
    {v : ℝ → CZeroOmega Ω} {w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB.le hT v₀ w₀ v w)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖w t - waterProfile hΩ.isC11Domain hd_w A 0‖ ≤
      Real.exp (-t) * ‖w₀ - waterProfile hΩ.isC11Domain hd_w A 0‖ +
        (B ^ 2 * ‖v₀‖ / (B - max ‖w₀‖ A * ‖v₀‖)) *
          ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * Real.exp (-B * s) := by
  let R₁ := max ‖w₀‖ A
  let K₀ := B ^ 2 * ‖v₀‖ / (B - R₁ * ‖v₀‖)
  have hR₁ : 0 < R₁ := lt_of_lt_of_le hA (le_max_right _ _)
  have hbase := norm_water_sub_waterProfile_zero_le hα hα1 hJ hΩ hd_v hd_w hA hB.le hT hv₀ hw₀ h ht
  have hint1 :=
    (intervalIntegrable_exp_mul_of_continuousOn ht (h.continuousOn_fst.norm.pow 2)).const_mul R₁
  have hint2 := intervalIntegrable_const_exp_conv K₀ B t
  have hmono : R₁ * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖v s‖ ^ 2 ≤
      K₀ * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * Real.exp (-B * s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.1 hint1 hint2 fun s hs ↦ ?_
    obtain ⟨hlog, hexp⟩ := norm_vegetation_le_logisticUpperBound hα hα1 hJ hΩ hd_v hd_w hA hB hT
      hv₀ hw₀ hv₀_lt h ⟨hs.1, hs.2.trans ht.2⟩
    have hR₁_vs : R₁ * ‖v s‖ ≤ B :=
      (mul_le_mul_of_nonneg_left
        (hlog.trans (logisticUpperBound_le hR₁ hB (norm_nonneg _) hv₀_lt.le s))
        hR₁.le).trans_eq (mul_div_cancel₀ B hR₁.ne')
    have hprod : R₁ * ‖v s‖ ^ 2 ≤ K₀ * Real.exp (-B * s) := by
      calc R₁ * ‖v s‖ ^ 2 = (R₁ * ‖v s‖) * ‖v s‖ := by ring
        _ ≤ B * ((B * ‖v₀‖ / (B - R₁ * ‖v₀‖)) * Real.exp (-B * s)) :=
            mul_le_mul hR₁_vs hexp (norm_nonneg _) hB.le
        _ = K₀ * Real.exp (-B * s) := by dsimp [K₀]; ring
    exact (by ring : R₁ * (Real.exp (-(t - s)) * ‖v s‖ ^ 2) =
      Real.exp (-(t - s)) * (R₁ * ‖v s‖ ^ 2)).trans_le
      ((mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg _)).trans_eq (by ring))
  linarith

/-- Closed-form finite-time $L^\infty$ water deviation bound for `B ≠ 1`, using the invariant-box
estimate `R₁ * ‖v s‖ ^ 2 ≤ B * ‖v s‖`. -/
theorem norm_water_sub_waterProfile_zero_le_of_ne_one (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w A B T : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) (hA : 0 < A) (hB : 0 < B)
    (hB_ne : B ≠ 1) (hT : 0 < T)
    {v₀ : CZeroOmega Ω} {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hv₀ : ∀ x, 0 ≤ v₀ x) (hw₀ : ∀ x, 0 ≤ w₀ x) (hv₀_lt : ‖v₀‖ < B / max ‖w₀‖ A)
    {v : ℝ → CZeroOmega Ω} {w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB.le hT v₀ w₀ v w)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖w t - waterProfile hΩ.isC11Domain hd_w A 0‖ ≤
      Real.exp (-t) * ‖w₀ - waterProfile hΩ.isC11Domain hd_w A 0‖ +
        (B ^ 2 * ‖v₀‖ / ((B - max ‖w₀‖ A * ‖v₀‖) * (B - 1))) *
          (Real.exp (-t) - Real.exp (-B * t)) := by
  have hlin := norm_water_sub_le_linear_integral hα hα1 hJ hΩ hd_v hd_w hA hB hT
    hv₀ hw₀ hv₀_lt h ht
  rw [integral_exp_conv_eq_of_ne_one hB_ne t] at hlin
  refine hlin.trans_eq ?_; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Closed-form finite-time $L^\infty$ water deviation bound at the resonant mortality rate
`B = 1`. -/
theorem norm_water_sub_waterProfile_zero_le_of_eq_one (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w A T : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) (hA : 0 < A) (hT : 0 < T)
    {v₀ : CZeroOmega Ω} {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hv₀ : ∀ x, 0 ≤ v₀ x) (hw₀ : ∀ x, 0 ≤ w₀ x) (hv₀_lt : ‖v₀‖ < 1 / max ‖w₀‖ A)
    {v : ℝ → CZeroOmega Ω} {w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (h : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A 1 zero_le_one hT v₀ w₀ v w)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖w t - waterProfile hΩ.isC11Domain hd_w A 0‖ ≤
      Real.exp (-t) * ‖w₀ - waterProfile hΩ.isC11Domain hd_w A 0‖ +
        (‖v₀‖ / (1 - max ‖w₀‖ A * ‖v₀‖)) * t * Real.exp (-t) := by
  have hlin := norm_water_sub_le_linear_integral hα hα1 hJ hΩ hd_v hd_w hA one_pos hT
    hv₀ hw₀ hv₀_lt h ht
  simp only [neg_one_mul, one_pow, one_mul] at hlin
  rw [integral_exp_conv_eq_one t] at hlin
  exact hlin.trans_eq (by ring)

end QuantitativeBounds

/-! ### Section 3: Global extinction of vegetation and convergence to `W(0)` -/

section GlobalExtinction

variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0}

private theorem tendsto_mul_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ t * Real.exp (-c * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
    simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := (h1.comp (tendsto_id.const_mul_atTop hc)).const_mul c⁻¹
  rw [mul_zero] at h2
  refine h2.congr fun t ↦ ?_
  dsimp only [Function.comp_def, id_eq]; rw [← mul_assoc, inv_mul_cancel_left₀ hc.ne', neg_mul]

/-- Global extinction of vegetation: for any global mild solution `(v, w)` with `A > 0`, `B > 0`,
nonnegative initial data `(v₀, w₀)`, and `‖v₀‖ < B / max ‖w₀‖ A`, `v(t) → 0` in `CZeroOmega Ω`
and `w(t) → waterProfile hΩ.isC11Domain hd_w A 0` in `DirichletC0Space ↑Ω` as `t → ∞`. -/
theorem extinction_of_vegetation (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w A B : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) (hA : 0 < A) (hB : 0 < B)
    {v₀ : CZeroOmega Ω} {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hv₀ : ∀ x, 0 ≤ v₀ x) (hw₀ : ∀ x, 0 ≤ w₀ x) (hv₀_lt : ‖v₀‖ < B / max ‖w₀‖ A)
    {v : ℝ → CZeroOmega Ω} {w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hsol : ∀ T (hT : 0 < T),
      IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB.le hT v₀ w₀ v w) :
    Tendsto v atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 (waterProfile hΩ.isC11Domain hd_w A 0)) := by
  let R₁ := max ‖w₀‖ A
  let C₀ := B * ‖v₀‖ / (B - R₁ * ‖v₀‖)
  let W₀ := waterProfile hΩ.isC11Domain hd_w A 0
  have hR₁ : 0 < R₁ := lt_of_lt_of_le hA (le_max_right _ _)
  refine ⟨?_, ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_logisticUpperBound_atTop hR₁ hB hv₀_lt)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (norm_vegetation_le_logisticUpperBound hα hα1 hJ hΩ hd_v hd_w hA hB (by linarith)
      hv₀ hw₀ hv₀_lt (hsol (t + 1) (by linarith)) ⟨ht, by linarith⟩).1
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t) * ‖w₀ - W₀‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const ‖w₀ - W₀‖
    have ht1 : Tendsto (fun t : ℝ ↦ (t / 2) * Real.exp (-(t / 2))) atTop (𝓝 0) := by
      have h0 := (tendsto_mul_exp_neg_mul_atTop (c := 1 / 2) (by positivity)).const_mul (1 / 2)
      rw [mul_zero] at h0
      exact h0.congr fun t ↦ by rw [show -(1 / 2 : ℝ) * t = -(t / 2) by ring]; ring
    have ht2 : Tendsto (fun t : ℝ ↦ (t / 2) * Real.exp (-B * t)) atTop (𝓝 0) := by
      have h0 := (tendsto_mul_exp_neg_mul_atTop hB).const_mul (1 / 2)
      rw [mul_zero] at h0; exact h0.congr fun t ↦ by ring
    have hrhs : Tendsto (fun t : ℝ ↦ Real.exp (-t) * ‖w₀ - W₀‖ +
        R₁ * C₀ ^ 2 * ((t / 2) * Real.exp (-(t / 2)) + (t / 2) * Real.exp (-B * t)))
        atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using hexp.add ((ht1.add ht2).const_mul (R₁ * C₀ ^ 2))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact norm_water_sub_waterProfile_zero_le_split hα hα1 hJ hΩ hd_v hd_w hA hB (by linarith)
      hv₀ hw₀ hv₀_lt (hsol (t + 1) (by linarith)) ⟨ht, by linarith⟩

/-- Pointwise extinction corollary: under the hypotheses of `extinction_of_vegetation`, as `t → ∞`,
`v(t, x) → 0` for every `x ∈ ℝⁿ`, `w(t, x) → W₀(x)` for every `x ∈ closure Ω`, and
`(w t).extendZero x → W₀.extendZero x` for every `x ∈ ℝⁿ`. -/
theorem tendsto_pointwise_of_extinction (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w A B : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) (hA : 0 < A) (hB : 0 < B)
    {v₀ : CZeroOmega Ω} {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hv₀ : ∀ x, 0 ≤ v₀ x) (hw₀ : ∀ x, 0 ≤ w₀ x) (hv₀_lt : ‖v₀‖ < B / max ‖w₀‖ A)
    {v : ℝ → CZeroOmega Ω} {w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hsol : ∀ T (hT : 0 < T),
      IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB.le hT v₀ w₀ v w) :
    (∀ x : EuclideanSpace ℝ (Fin n), Tendsto (fun t ↦ v t x) atTop (𝓝 0)) ∧
      (∀ x : closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
        Tendsto (fun t ↦ w t x) atTop (𝓝 (waterProfile hΩ.isC11Domain hd_w A 0 x))) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        Tendsto (fun t ↦ (w t).extendZero x) atTop
          (𝓝 ((waterProfile hΩ.isC11Domain hd_w A 0).extendZero x))) := by
  let W₀ := waterProfile hΩ.isC11Domain hd_w A 0
  obtain ⟨hv_lim, hw_lim⟩ :=
    extinction_of_vegetation hα hα1 hJ hΩ hd_v hd_w hA hB hv₀ hw₀ hv₀_lt hsol
  rw [tendsto_zero_iff_norm_tendsto_zero] at hv_lim
  rw [tendsto_iff_norm_sub_tendsto_zero] at hw_lim
  refine ⟨fun x ↦ tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ by rw [Real.norm_eq_abs]; exact (v t).norm_apply_le x) hv_lim),
    fun x ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ by
        rw [Real.norm_eq_abs, ← DirichletC0Space.sub_apply]
        exact (w t - W₀).abs_apply_le x) hw_lim),
    fun x ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ by
        rw [Real.norm_eq_abs, ← dirichletC0ToCZeroOmega_apply Ω (w t),
          ← dirichletC0ToCZeroOmega_apply Ω W₀, ← CZeroOmega.sub_apply,
          ← (dirichletC0ToCZeroOmega Ω).map_sub]
        exact ((dirichletC0ToCZeroOmega Ω (w t - W₀)).norm_apply_le x).trans_eq
          ((dirichletC0ToCZeroOmega Ω).norm_map _)) hw_lim)⟩

/-- Global well-posedness and asymptotic extinction below the critical biomass threshold: for
nonnegative initial data `(v₀, w₀)` satisfying `‖v₀‖ < B / max ‖w₀‖ A`, there exists a unique
global mild solution `(v, w)` on `[0, ∞)`, with `v` differentiable in time on `[0, ∞)`, confined to
the invariant box `[0, B / R₁] × [0, R₁]`, and converging uniformly to `(0, W₀)` as `t → ∞`. -/
theorem exists_unique_global_extinction_solution (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w A B : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) (hA : 0 < A) (hB : 0 < B)
    {v₀ : CZeroOmega Ω} {w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hv₀ : ∀ x, 0 ≤ v₀ x) (hw₀ : ∀ x, 0 ≤ w₀ x) (hv₀_lt : ‖v₀‖ < B / max ‖w₀‖ A) :
    ∃ (v : ℝ → CZeroOmega Ω) (w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      (∀ T (hT : 0 < T),
        IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB.le hT v₀ w₀ v w) ∧
      (∀ t ≥ 0, HasDerivWithinAt v (d_v • dispersalOp hJ Ω hΩ.isBounded (v t) +
        ((v t).mul (v t)).mul (dirichletC0ToCZeroOmega Ω (w t)) - B • v t) (Set.Ici 0) t) ∧
      (∀ t ≥ 0, (∀ x, 0 ≤ v t x ∧ v t x ≤ B / max ‖w₀‖ A) ∧
        ∀ x, 0 ≤ w t x ∧ w t x ≤ max ‖w₀‖ A) ∧
      (Tendsto v atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 (waterProfile hΩ.isC11Domain hd_w A 0))) ∧
      (∀ T (hT : 0 < T) v' w',
        IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB.le hT v₀ w₀ v' w' →
        ∀ t ∈ Set.Icc 0 T, v' t = v t ∧ w' t = w t) := by
  obtain ⟨v, w, hsol, hderiv, hinv, huniq⟩ := exists_unique_global_mildKlausmeierSolution
    hα hα1 hJ hΩ hd_v hd_w hA hB hv₀ hw₀ hv₀_lt.le
  exact ⟨v, w, hsol, hderiv, hinv,
    extinction_of_vegetation hα hα1 hJ hΩ hd_v hd_w hA hB hv₀ hw₀ hv₀_lt hsol, huniq⟩

/-- Concrete 1D non-vacuity witness on `Ω = (-1, 1)` with Laplace kernel `kernelJ1`: there exist
nontrivial positive initial biomass `v₀ ≠ 0`, nonnegative initial water `w₀`, and a global mild
solution `(v, w)` converging uniformly to `(0, W₀)` as `t → ∞`. -/
theorem exists_positive_initial_extinction_1D :
    ∃ (v₀ : CZeroOmega (intervalHalfWidthDomain 1))
      (w₀ : DirichletC0Space (intervalHalfWidthDomain 1 : Set (EuclideanSpace ℝ (Fin 1))))
      (v : ℝ → CZeroOmega (intervalHalfWidthDomain 1))
      (w : ℝ → DirichletC0Space (intervalHalfWidthDomain 1 : Set (EuclideanSpace ℝ (Fin 1)))),
      v₀ ≠ 0 ∧ (∀ T (hT : 0 < T),
        IsMildKlausmeierSolution (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num)
          isKlausmeierKernel_kernelJ1
          (isC2AlphaDomain_intervalHalfWidthDomain (α := (1 / 2 : ℝ≥0)) one_pos (by norm_num))
          zero_le_one one_pos 1 1 zero_le_one hT v₀ w₀ v w) ∧
      Tendsto v atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 (waterProfile
        (isC2AlphaDomain_intervalHalfWidthDomain (α := (1 / 2 : ℝ≥0)) one_pos
          (by norm_num)).isC11Domain one_pos 1 0)) := by
  let Ω := intervalHalfWidthDomain 1
  have hΩ := isC2AlphaDomain_intervalHalfWidthDomain (α := (1 / 2 : ℝ≥0)) one_pos (by norm_num)
  let v₀ : CZeroOmega Ω := CZeroOmega.constIndicator Ω (1 / 2)
  have hv₀_nn : ∀ x, 0 ≤ v₀ x := fun x ↦ by
    by_cases hx : x ∈ (Ω : Set _)
    · rw [CZeroOmega.constIndicator_apply_mem Ω (1 / 2) hx]; norm_num
    · rw [CZeroOmega.constIndicator_apply_notMem Ω (1 / 2) hx]
  have hv₀_norm : ‖v₀‖ = 1 / 2 := by
    rw [CZeroOmega.norm_constIndicator_of_nonempty (nonempty_intervalHalfWidthDomain one_pos)]
    norm_num
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv₀_norm; norm_num at hv₀_norm
  have hv₀_lt : ‖v₀‖ <
      (1 : ℝ) / max ‖(0 : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin 1))))‖ (1 : ℝ) := by
    rw [hv₀_norm, norm_zero]; norm_num
  obtain ⟨v, w, hsol, -, -, ⟨hv_ext, hw_ext⟩, -⟩ :=
    exists_unique_global_extinction_solution (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num)
      isKlausmeierKernel_kernelJ1 hΩ (d_v := 1) (d_w := 1) zero_le_one one_pos one_pos one_pos
      hv₀_nn (fun _ ↦ le_rfl) hv₀_lt
  exact ⟨v₀, 0, v, w, hv₀_ne, hsol, hv_ext, hw_ext⟩

end GlobalExtinction

/-! ### Section 4: Threshold sharpness and `max ‖v₀‖ A` erratum counterexample -/

section SharpnessAndErrata

variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0}

/-- Boundary sharpness at `ν₀ = B / R₁`: for `R₁ > 0` and `B > 0`, the logistic upper bound
remains constant equal to `B / R₁ > 0` for all `t ∈ ℝ` and does not converge to `0` as `t → ∞`. -/
theorem logisticUpperBound_eq_const_at_threshold {R₁ B : ℝ} (hR₁ : 0 < R₁) (hB : 0 < B) :
    (∀ t : ℝ, logisticUpperBound R₁ B (B / R₁) t = B / R₁) ∧
      0 < B / R₁ ∧ ¬ Tendsto (logisticUpperBound R₁ B (B / R₁)) atTop (𝓝 0) := by
  have hconst : ∀ t : ℝ, logisticUpperBound R₁ B (B / R₁) t = B / R₁ :=
    fun _ ↦ logisticUpperBound_eq_of_eq hR₁.ne' hB.ne'
  have hpos : 0 < B / R₁ := div_pos hB hR₁
  exact ⟨hconst, hpos, fun hlim ↦ hpos.ne'
    (tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ (hconst t).symm) hlim)⟩

/-- Erratum counterexample for replacing `R₁ = max ‖w₀‖ A` by `M = max ‖v₀‖ A`: on any bounded
$C^{2,\alpha}$ domain `Ω` and Klausmeier kernel `J`, for every `d_v ≥ 0` and `d_w > 0` (with
`A = 1`, `B = 2`), there exist nonnegative initial data `(v₀, w₀)` with
`‖v₀‖ < B / max ‖v₀‖ A` whose unique local mild solution `(v, w)` satisfies both
`max ‖v₀‖ A < ‖w t₁‖` and `logisticUpperBound (max ‖v₀‖ A) B ‖v₀‖ t₁ < v t₁ x₀` at a positive
time `t₁ ∈ (0, T)`. -/
theorem exists_mildSolution_violating_max_v0_bound (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) :
    ∃ (v₀ : CZeroOmega Ω) (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (T : ℝ) (hT : 0 < T)
      (v : ℝ → CZeroOmega Ω) (w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (t₁ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)),
      (∀ x, 0 ≤ v₀ x) ∧ (∀ x, 0 ≤ w₀ x) ∧ ‖v₀‖ < (2 : ℝ) / max ‖v₀‖ (1 : ℝ) ∧
      IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w 1 2 (by norm_num) hT v₀ w₀ v w ∧
      t₁ ∈ Set.Ioo 0 T ∧ x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      max ‖v₀‖ (1 : ℝ) < ‖w t₁‖ ∧
      logisticUpperBound (max ‖v₀‖ (1 : ℝ)) 2 ‖v₀‖ t₁ < v t₁ x₀ ∧ ‖v₀‖ < ‖v t₁‖ := by
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  let b : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let v₀ : CZeroOmega Ω := CZeroOmega.constIndicator Ω 1
  have hv₀_nn : ∀ x, 0 ≤ v₀ x := fun x ↦ by
    by_cases hx : x ∈ (Ω : Set _)
    · rw [CZeroOmega.constIndicator_apply_mem Ω 1 hx]; exact zero_le_one
    · rw [CZeroOmega.constIndicator_apply_notMem Ω 1 hx]
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [CZeroOmega.norm_constIndicator_of_nonempty ⟨x₀, hx₀⟩ 1, abs_one]
  have hv₀_x₀ : v₀ x₀ = 1 := CZeroOmega.constIndicator_apply_mem Ω 1 hx₀
  let w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    DirichletC0Space.ofContinuousOn (u := fun z ↦ (d_v + 4) * b z) hΩ.isCompact_closure
      (continuous_const.mul b.continuous).continuousOn
      fun z hz ↦ by
        simp [b.zero_of_le_dist (not_lt.mp fun hlt ↦
          hz.2 (Ω.isOpen.interior_eq.symm ▸ hball (Metric.mem_ball.mpr hlt)))]
  have hw₀_nn : ∀ x, 0 ≤ w₀ x := fun x ↦ by
    rw [DirichletC0Space.ofContinuousOn_apply]
    exact mul_nonneg (by linarith) b.nonneg
  have hw₀_ext_x₀ : w₀.extendZero x₀ = d_v + 4 := by
    rw [w₀.extendZero_of_mem_closure (subset_closure hx₀), DirichletC0Space.ofContinuousOn_apply,
      b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le), mul_one]
  obtain ⟨T, hT, v, w, hsol, hderiv, -⟩ := exists_unique_mildKlausmeierSolution
    hα hα1 hJ hΩ hd_v hd_w 1 2 (by norm_num) v₀ w₀
  let ev := evalCLM_cZeroOmega Ω x₀
  have hv0_eq : v 0 x₀ = 1 := by rw [hsol.apply_zero_fst, hv₀_x₀]
  have hw0_ext_eq : (w 0).extendZero x₀ = d_v + 4 := by rw [hsol.apply_zero_snd, hw₀_ext_x₀]
  let D₀ : ℝ := ev (d_v • dispersalOp hJ Ω hΩ.isBounded (v 0) +
    ((v 0).mul (v 0)).mul (dirichletC0ToCZeroOmega Ω (w 0)) - (2 : ℝ) • v 0)
  have hD₀_gt : 1 < D₀ := by
    change 1 < d_v * dispersalOp hJ Ω hΩ.isBounded (v 0) x₀ +
      v 0 x₀ * v 0 x₀ * (w 0).extendZero x₀ - 2 * v 0 x₀
    rw [hsol.apply_zero_fst, hsol.apply_zero_snd, dispersalOp_def]
    change 1 < d_v * (dispersalKernelOp hJ Ω hΩ.isBounded v₀ x₀ - v₀ x₀) +
      v₀ x₀ * v₀ x₀ * w₀.extendZero x₀ - 2 * v₀ x₀
    rw [hv₀_x₀, hw₀_ext_x₀]; nlinarith [dispersalKernelOp_nonneg hJ Ω hΩ.isBounded hv₀_nn x₀]
  have hd0 := hasDerivWithinAt_iff_tendsto_slope.mp
    (ev.hasFDerivAt.comp_hasDerivWithinAt 0 (hderiv 0 ⟨le_rfl, hT⟩))
  have hsdiff : Set.Ico (0 : ℝ) T \ {0} = Set.Ioo 0 T := by
    ext t; simp only [Set.mem_sdiff, Set.mem_Ico, Set.mem_singleton_iff, Set.mem_Ioo]
    exact ⟨fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1.ne'⟩⟩
  rw [hsdiff] at hd0
  have hw_cont : ContinuousWithinAt (fun t ↦ (w t).extendZero x₀) (Set.Icc 0 T) 0 :=
    (ev.continuous.comp_continuousOn
      ((dirichletC0ToCZeroOmega Ω).continuous.comp_continuousOn hsol.continuousOn_snd))
      0 ⟨le_rfl, hT.le⟩
  have hw_ten : Tendsto (fun t ↦ (w t).extendZero x₀) (𝓝[Set.Ioo 0 T] 0) (𝓝 (d_v + 4)) := by
    rw [← hw0_ext_eq]; exact hw_cont.mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
  have hne : NeBot (𝓝[Set.Ioo 0 T] 0) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hT.ne]; exact ⟨le_rfl, hT.le⟩)
  obtain ⟨t₁, ht₁_sl, ht₁_w, ht₁_Ioo⟩ := (((tendsto_order.1 hd0).1 1 hD₀_gt).and
    (((tendsto_order.1 hw_ten).1 1 (by linarith)).and self_mem_nhdsWithin)).exists
  rw [slope_def_field, sub_zero] at ht₁_sl
  change 1 < (v t₁ x₀ - v 0 x₀) / t₁ at ht₁_sl; rw [hv0_eq] at ht₁_sl
  have hvt₁_gt : 1 < v t₁ x₀ := by linarith [(lt_div_iff₀ ht₁_Ioo.1).mp ht₁_sl, ht₁_Ioo.1]
  have hmax : max ‖v₀‖ (1 : ℝ) = 1 := by rw [hv₀_norm, max_self]
  have hlog_lt : logisticUpperBound (max ‖v₀‖ (1 : ℝ)) 2 ‖v₀‖ t₁ < 1 := by
    rw [hmax, hv₀_norm, logisticUpperBound_def, div_lt_one (by
      linarith [Real.one_lt_exp_iff.mpr (show (0 : ℝ) < 2 * t₁ by linarith [ht₁_Ioo.1])])]
    linarith [Real.one_lt_exp_iff.mpr (show (0 : ℝ) < 2 * t₁ by linarith [ht₁_Ioo.1])]
  refine ⟨v₀, w₀, T, hT, v, w, t₁, x₀, hv₀_nn, hw₀_nn, ?_, hsol, ht₁_Ioo, hx₀, ?_, ?_, ?_⟩
  · rw [hv₀_norm, max_self]; norm_num
  · rw [hmax]; exact ht₁_w.trans_le ((le_abs_self _).trans ((w t₁).abs_extendZero_le x₀))
  · exact hlog_lt.trans hvt₁_gt
  · rw [hv₀_norm]; exact hvt₁_gt.trans_le ((le_abs_self _).trans ((v t₁).norm_apply_le x₀))

end SharpnessAndErrata

end Papers.arxiv_2601_06681

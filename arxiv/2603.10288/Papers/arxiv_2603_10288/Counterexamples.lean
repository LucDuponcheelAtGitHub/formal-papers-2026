module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Oliveira Cavalcante, Alexandre
   Galvão Patriota, "Version-Robust Methods for Identifying Minimal Sufficient Statistics",
   arXiv:2603.10288, https://arxiv.org/abs/2603.10288. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10288.SufficiencyInfra
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Counterexamples to Pointwise Minimal-Sufficiency Criteria

This module formalizes Section 2 (`sec:counterexamples`) and Section 1's discussion of Criteria 1
and 2 from *Version-Robust Methods for Identifying Minimal Sufficient Statistics*
(`arXiv:2603.10288`).

## Main declarations

- `counterexample_crit_1`: **Counterexample (`ex:3.1`)** refuting Criterion 1 (`crit:2.1`). For any
  `n ≥ 2` and any surjection `g : ℝ → (Fin n → ℝ)`, perturbing the `N(θ, 1)^⊗n` density on the
  single point `{g θ}` yields valid densities `f θ` of the exact `N(θ, 1)^⊗n` i.i.d. model for
  which the proportionality relation `y ∈ propLocusUniv f x` holds iff `x = y`, even though the
  identity statistic `id : (Fin n → ℝ) → (Fin n → ℝ)` is *not* minimal sufficient (its sample sum
  `∑ i, x i` is sufficient, and Steinhaus's theorem prevents `x = u (∑ i, x i)` a.e.).
- `counterexample_crit_2`: **Counterexample (`ex:3.2`)** refuting Pfanzagl's Criterion 2
  (`crit:2.6`) on the 4-point space `Fin 4` with parameter space `Θ = Set.Ioo (0 : ℝ) 1`,
  rational countable subset `Θ₀ = {θ ∈ Θ | θ ∈ Set.range ((↑) : ℚ → ℝ)}`, sufficient statistic
  `T = {0, 1}.indicator 1`, and non-minimal-sufficient identity statistic `U = id`.
- `counterexample_crit_2_equiv_prob`: The normalized-probability-measure strengthening (Section 2,
  final paragraph) showing Criterion 2 remains false even when `μ` is an equivalent probability
  measure (`ModelEquivMeasure P μ`).

## Source correspondence

Source file: `Cavalcante-Patriota.tex` (`arXiv:2603.10288v2`).

- Criterion 1 (`\label{crit:2.1}`) & Counterexample (`\label{ex:3.1}`): `gaussianProdDensity`,
  `gaussianProdDensityPerturbed`, `isDensity_gaussianProdDensityPerturbed`,
  `sum_isSufficientStat_gaussianProd`, `not_isMinimalSufficientStat_id_gaussianProd`,
  `counterexample_crit_1`.
- Criterion 2 (`\label{crit:2.6}`) & Counterexample (`\label{ex:3.2}`): `fourPtMeasure`,
  `fourPtDensity`, `fourPtIndicator`, `counterexample_crit_2`,
  `counterexample_crit_2_equiv_prob`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2603_10288

/-! ### Counterexample to Criterion 1 (Gaussian Single-Point Perturbation & Steinhaus) -/

section Counterexample1

/-- Standard `n`-fold i.i.d. normal `N(θ, 1)^⊗n` statistical model on `Fin n → ℝ`. -/
noncomputable def gaussianProdModel (n : ℕ) : ℝ → Measure (Fin n → ℝ) :=
  iidSampleLaw n (fun θ : ℝ ↦ gaussianReal θ 1)

/-- Definitional unfolding of `gaussianProdModel`. -/
theorem gaussianProdModel_def (n : ℕ) (θ : ℝ) :
    gaussianProdModel n θ = Measure.pi (fun _ : Fin n ↦ gaussianReal θ 1) :=
  rfl

/-- Each `gaussianProdModel n θ` is a probability measure. -/
instance (n : ℕ) (θ : ℝ) : IsProbabilityMeasure (gaussianProdModel n θ) := by
  rw [gaussianProdModel_def]
  infer_instance

/-- The standard `n`-fold `N(θ, 1)` density on `Fin n → ℝ` with respect to Lebesgue volume. -/
noncomputable def gaussianProdDensity (n : ℕ) (θ : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, gaussianPDFReal θ 1 (x i)

/-- Definitional unfolding of `gaussianProdDensity`. -/
theorem gaussianProdDensity_def (n : ℕ) (θ : ℝ) (x : Fin n → ℝ) :
    gaussianProdDensity n θ x = ∏ i : Fin n, gaussianPDFReal θ 1 (x i) :=
  rfl

/-- `gaussianProdDensity n θ` is strictly positive everywhere. -/
theorem gaussianProdDensity_pos (n : ℕ) (θ : ℝ) (x : Fin n → ℝ) :
    0 < gaussianProdDensity n θ x :=
  Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos θ 1 (x i) one_ne_zero

/-- `gaussianProdDensity n θ` is measurable. -/
theorem measurable_gaussianProdDensity (n : ℕ) (θ : ℝ) :
    Measurable (gaussianProdDensity n θ) :=
  Finset.measurable_prod Finset.univ fun i _ ↦
    (measurable_gaussianPDFReal θ 1).comp (measurable_pi_apply i)

/-- `gaussianProdDensity n θ` is a valid density of `gaussianProdModel n θ` with respect to
Lebesgue measure `volume` on `Fin n → ℝ`. -/
theorem isDensity_gaussianProdDensity (n : ℕ) (θ : ℝ) :
    IsDensity (gaussianProdModel n θ) (volume : Measure (Fin n → ℝ))
      (gaussianProdDensity n θ) := by
  refine ⟨measurable_gaussianProdDensity n θ,
    fun x ↦ (gaussianProdDensity_pos n θ x).le, ?_⟩
  rw [gaussianProdModel_def]
  have hfac : (fun _ : Fin n ↦ gaussianReal θ 1) =
      fun _ : Fin n ↦ volume.withDensity (gaussianPDF θ 1) := by
    ext1 i
    exact gaussianReal_of_var_ne_zero θ one_ne_zero
  have _ : IsProbabilityMeasure (volume.withDensity (gaussianPDF θ 1)) := by
    rw [← gaussianReal_of_var_ne_zero θ one_ne_zero]
    infer_instance
  rw [hfac, TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ))
    (fun _ ↦ measurable_gaussianPDF θ 1), ← volume_pi]
  refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hprod : ∏ i : Fin n, gaussianPDF θ 1 (x i) =
      ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal θ 1 (x i)) := by
    dsimp [gaussianPDF]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg θ 1 (x i))]
  exact hprod

/-- The perturbed Gaussian joint density `f_θ` equal to `gaussianProdDensity n θ` everywhere
except at `{g θ}`, where it is set to `0`. -/
noncomputable def gaussianProdDensityPerturbed (n : ℕ) (g : ℝ → (Fin n → ℝ))
    (θ : ℝ) (x : Fin n → ℝ) : ℝ :=
  if x = g θ then 0 else gaussianProdDensity n θ x

/-- Definitional unfolding of `gaussianProdDensityPerturbed`. -/
theorem gaussianProdDensityPerturbed_def (n : ℕ) (g : ℝ → (Fin n → ℝ))
    (θ : ℝ) (x : Fin n → ℝ) :
    gaussianProdDensityPerturbed n g θ x =
      if x = g θ then 0 else gaussianProdDensity n θ x :=
  rfl

/-- Perturbing at the single point `{g θ}` still yields a valid density of `gaussianProdModel n θ`
w.r.t. `volume` when `n ≥ 1`. -/
theorem isDensity_gaussianProdDensityPerturbed {n : ℕ} (hn : 1 ≤ n)
    (g : ℝ → (Fin n → ℝ)) (θ : ℝ) :
    IsDensity (gaussianProdModel n θ) (volume : Measure (Fin n → ℝ))
      (gaussianProdDensityPerturbed n g θ) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have _ : NullSingletonClass (volume : Measure (Fin n → ℝ)) := inferInstance
  refine (isDensity_gaussianProdDensity n θ).congr_ae ?_ ?_ ?_
  · refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const (measurable_gaussianProdDensity n θ)
  · intro x
    dsimp [gaussianProdDensityPerturbed]
    split_ifs
    · exact le_rfl
    · exact (gaussianProdDensity_pos n θ x).le
  · filter_upwards [Measure.ae_ne (volume : Measure (Fin n → ℝ)) (g θ)] with x hx
    simp [gaussianProdDensityPerturbed, hx]

/-- Exponential-family factorization of `gaussianProdDensity n θ x`: it equals
`exp (θ * ∑ i, x i - (n : ℝ) * θ ^ 2 / 2) * ((√(2 * π))⁻¹ ^ n * exp (- (∑ i, x i ^ 2) / 2))`.
-/
private lemma gaussianProdDensity_eq_exp_factor (n : ℕ) (θ : ℝ) (x : Fin n → ℝ) :
    gaussianProdDensity n θ x =
      Real.exp (θ * (∑ i : Fin n, x i) - (n : ℝ) * θ ^ 2 / 2) *
        (((Real.sqrt (2 * Real.pi))⁻¹ ^ n) *
          Real.exp (-(∑ i : Fin n, x i ^ 2) / 2)) := by
  unfold gaussianProdDensity gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    ← Real.exp_sum]
  have hsum : ∑ i : Fin n, -(x i - θ) ^ 2 / 2 =
      (θ * (∑ i : Fin n, x i) - (n : ℝ) * θ ^ 2 / 2) + (-(∑ i : Fin n, x i ^ 2) / 2) := by
    have hexp : ∀ i : Fin n, -(x i - θ) ^ 2 / 2 = -(x i ^ 2 / 2) + θ * x i - θ ^ 2 / 2 :=
      fun i ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  rw [hsum, Real.exp_add]
  ring

/-- The sample sum `S x = ∑ i : Fin n, x i` is sufficient for `gaussianProdModel n` (via the
Neyman–Fisher Factorization Theorem). -/
theorem sum_isSufficientStat_gaussianProd (n : ℕ) :
    IsSufficientStat (gaussianProdModel n) (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i) := by
  let h : (Fin n → ℝ) → ℝ := fun x ↦
    ((Real.sqrt (2 * Real.pi))⁻¹ ^ n) * Real.exp (-(∑ i : Fin n, x i ^ 2) / 2)
  let g : ℝ → ℝ → ℝ := fun θ s ↦ Real.exp (θ * s - (n : ℝ) * θ ^ 2 / 2)
  have hh_meas : Measurable h := measurable_const.mul
    (((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).pow_const 2).neg.div_const 2).exp)
  refine isSufficientStat_of_factorization (gaussianProdModel n)
    (volume : Measure (Fin n → ℝ)) ⟨0⟩
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
    (isDensity_gaussianProdDensity n) (g := g) (fun θ ↦ by fun_prop)
    (fun θ s ↦ (Real.exp_pos _).le) hh_meas
    (fun x ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _)
      (Real.exp_pos _).le)
    (gaussianProdDensity_eq_exp_factor n)

/-- There exists a surjection `g : ℝ → (Fin n → ℝ)` (since `#ℝ = 𝔠 = 𝔠 ^ n = #(Fin n → ℝ)` for
`n ≥ 1`). -/
theorem exists_surjective_real_to_fin_real (n : ℕ) :
    ∃ g : ℝ → (Fin n → ℝ), Function.Surjective g := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ _ ↦ 0, fun y ↦ ⟨0, funext fun i ↦ Fin.elim0 i⟩⟩
  · have hcard : Cardinal.mk (Fin n → ℝ) = Cardinal.mk ℝ := by
      rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_fin, Cardinal.mk_real,
        Cardinal.lift_id, Cardinal.lift_natCast,
        Cardinal.power_natCast, Cardinal.power_nat_eq Cardinal.aleph0_le_continuum hn]
    obtain ⟨e⟩ := Quotient.exact hcard
    exact ⟨e.symm, e.symm.surjective⟩

/-- For `n ≥ 2` and any surjection `g : ℝ → (Fin n → ℝ)`, the perturbed Gaussian densities satisfy
`y ∈ propLocusUniv (gaussianProdDensityPerturbed n g) x ↔ x = y`. -/
theorem mem_propLocusUniv_gaussianProdDensityPerturbed_iff {n : ℕ}
    {g : ℝ → (Fin n → ℝ)} (hg : Function.Surjective g) (x y : Fin n → ℝ) :
    y ∈ propLocusUniv (gaussianProdDensityPerturbed n g) x ↔ x = y := by
  constructor
  · rintro ⟨c, hc, hce⟩
    by_contra hne
    obtain ⟨θ, hθ⟩ := hg y
    have h1 := hce θ (Set.mem_univ θ)
    have hgd : gaussianProdDensityPerturbed n g θ y = 0 := by
      simp [gaussianProdDensityPerturbed, hθ]
    have hgx : gaussianProdDensityPerturbed n g θ x = gaussianProdDensity n θ x := by
      have hne_x : x ≠ g θ := by rwa [hθ]
      simp [gaussianProdDensityPerturbed, hne_x]
    rw [hgd, hgx] at h1
    have hpos : 0 < gaussianProdDensity n θ x * c :=
      mul_pos (gaussianProdDensity_pos n θ x) hc
    linarith
  · rintro rfl
    exact self_mem_propLocus _ x Set.univ

/-- For `n ≥ 2`, the identity statistic `id : (Fin n → ℝ) → (Fin n → ℝ)` is *not* minimal
sufficient for `gaussianProdModel n` (proved via Steinhaus's theorem: `A = {x | u (∑ i, x i) = x}`
cannot have full Lebesgue measure because `A - A` cannot contain a neighborhood of `0` inside
`{z | ∑ i, z i = 0}`). -/
theorem not_isMinimalSufficientStat_id_gaussianProd {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsMinimalSufficientStat (gaussianProdModel n) (id : (Fin n → ℝ) → (Fin n → ℝ)) := by
  intro hmin
  let Tsum : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin n, x i
  have hsuff : IsSufficientStat (gaussianProdModel n) Tsum :=
    sum_isSufficientStat_gaussianProd n
  obtain ⟨u, hu_meas, hu_ae⟩ := hmin.2 Tsum hsuff
  let vol : Measure (Fin n → ℝ) := volume
  have hae_vol : (id : (Fin n → ℝ) → (Fin n → ℝ)) =ᵐ[vol] (u ∘ Tsum) := by
    have hP0 : gaussianProdModel n 0 = vol.withDensity (fun x ↦
        ENNReal.ofReal (gaussianProdDensity n 0 x)) :=
      (isDensity_gaussianProdDensity n 0).withDensity_eq
    have hae_P0 := hu_ae 0
    rw [EventuallyEq, ae_iff] at hae_P0 ⊢
    have hmeas_ne : MeasurableSet {x : Fin n → ℝ | x ≠ u (Tsum x)} :=
      ((measurable_id.prodMk (hu_meas.comp (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_pi_apply i))) measurableSet_diagonal).compl
    rw [hP0] at hae_P0
    change (vol.withDensity fun x ↦ ENNReal.ofReal (gaussianProdDensity n 0 x))
      {x : Fin n → ℝ | x ≠ u (Tsum x)} = 0 at hae_P0
    rw [withDensity_apply _ hmeas_ne,
      lintegral_eq_zero_iff (f := fun x ↦ ENNReal.ofReal (gaussianProdDensity n 0 x))
        ((measurable_gaussianProdDensity n 0).ennreal_ofReal)] at hae_P0
    have h_ae_zero : ∀ᵐ x ∂vol.restrict {x : Fin n → ℝ | x ≠ u (Tsum x)},
        ENNReal.ofReal (gaussianProdDensity n 0 x) = 0 := hae_P0
    rw [ae_restrict_iff' hmeas_ne] at h_ae_zero
    rw [ae_iff] at h_ae_zero
    refine measure_mono_null (fun x hx ↦ ?_) h_ae_zero
    intro hne
    exact (ENNReal.ofReal_pos.mpr (gaussianProdDensity_pos n 0 x)).ne' (hne hx)
  let A : Set (Fin n → ℝ) := {x : Fin n → ℝ | u (Tsum x) = x}
  have hA_meas : MeasurableSet A :=
    ((hu_meas.comp (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_pi_apply i)).prodMk measurable_id) measurableSet_diagonal
  have hAc_null : vol Aᶜ = 0 := by
    rw [show Aᶜ = {x : Fin n → ℝ | x ≠ u (Tsum x)} by ext x; simp [A, eq_comm]]
    exact ae_iff.mp hae_vol
  have hA_pos : 0 < vol A := by
    by_contra hle
    have hA0 : vol A = 0 := le_antisymm (not_lt.mp hle) bot_le
    have huniv : vol (Set.univ : Set (Fin n → ℝ)) = 0 := by
      rw [← Set.union_compl_self A]
      exact measure_union_null hA0 hAc_null
    have hIcc : vol (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) = 1 := by
      dsimp [vol]
      rw [volume_pi_pi]
      simp
    have hle1 : (1 : ℝ≥0∞) ≤ 0 := by
      calc
        (1 : ℝ≥0∞) = vol (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := hIcc.symm
        _ ≤ vol (Set.univ : Set (Fin n → ℝ)) := measure_mono (Set.subset_univ _)
        _ = 0 := huniv
    exact one_ne_zero (le_antisymm hle1 bot_le)
  have _ : vol.IsAddHaarMeasure := isAddHaarMeasure_volume_pi (Fin n)
  have hSteinhaus : A - A ∈ 𝓝 (0 : Fin n → ℝ) :=
    MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos vol A hA_meas hA_pos
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hSteinhaus
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let z : Fin n → ℝ := fun i ↦ if i = i0 then r / 2 else if i = i1 then -(r / 2) else 0
  have hz_ball : z ∈ Metric.ball (0 : Fin n → ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr_pos]
    intro i
    dsimp [z]
    split_ifs
    · rw [abs_of_pos (half_pos hr_pos)]
      exact half_lt_self hr_pos
    · rw [abs_neg, abs_of_pos (half_pos hr_pos)]
      exact half_lt_self hr_pos
    · simpa using hr_pos
  have hz_diff : z ∈ A - A := hr_sub hz_ball
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_sub.mp hz_diff
  have hz_sum : Tsum z = 0 := by
    have hsplit : Tsum z = z i0 + z i1 + ∑ i ∈ (Finset.univ.erase i0).erase i1, z i := by
      have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
        Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
      dsimp only [Tsum]
      rw [← Finset.add_sum_erase _ z (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ z hi1_mem, add_assoc]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, z i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [z, hi0, hi1]
    have hzi0 : z i0 = r / 2 := ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
    have hzi1 : z i1 = -(r / 2) := by simp [z, hi01.symm]
    rw [hsplit, hzi0, hzi1, hrest, add_neg_cancel, zero_add]
  have hab_sum : Tsum a = Tsum b := by
    have hsub : Tsum z = Tsum a - Tsum b := by
      rw [← hab]
      simp [Tsum, Finset.sum_sub_distrib]
    linarith
  have ha_eq : a = u (Tsum a) := ha.symm
  have hb_eq : b = u (Tsum b) := hb.symm
  have hab_eq : a = b := by rw [ha_eq, hb_eq, hab_sum]
  have hz_zero : z = 0 := by
    rw [← hab, hab_eq, sub_self]
  have hzi0_eq := congr_fun hz_zero i0
  simp [z] at hzi0_eq
  linarith

/-- **Counterexample to Criterion 1** (`ex:3.1`): For every `n ≥ 2`, there exists a density choice
`f : ℝ → (Fin n → ℝ) → ℝ` of the i.i.d. `N(θ, 1)^⊗n` model w.r.t. Lebesgue volume such that
`id` satisfies Criterion 1's proportionality condition everywhere (`y ∈ propLocusUniv f x ↔ x = y`),
yet `id` is *not* minimal sufficient for `gaussianProdModel n`. -/
theorem counterexample_crit_1 {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : ℝ → (Fin n → ℝ) → ℝ,
      (∀ θ : ℝ, IsDensity (gaussianProdModel n θ) (volume : Measure (Fin n → ℝ)) (f θ)) ∧
      (∀ x y : Fin n → ℝ, x = y ↔ y ∈ propLocusUniv f x) ∧
      ¬ IsMinimalSufficientStat (gaussianProdModel n) (id : (Fin n → ℝ) → (Fin n → ℝ)) := by
  obtain ⟨g, hg⟩ := exists_surjective_real_to_fin_real n
  refine ⟨gaussianProdDensityPerturbed n g,
    fun θ ↦ isDensity_gaussianProdDensityPerturbed (by omega) g θ,
    fun x y ↦ (mem_propLocusUniv_gaussianProdDensityPerturbed_iff hg x y).symm,
    not_isMinimalSufficientStat_id_gaussianProd hn⟩

end Counterexample1

/-! ### Counterexample to Criterion 2 (Pfanzagl's Criterion on a 4-Point Space) -/

section Counterexample2

/-- The parameter space `Θ = (0, 1) ⊆ ℝ` for Counterexample 2 (`ex:3.2`). -/
abbrev FourPtParam : Type := Set.Ioo (0 : ℝ) 1

/-- The rational subset `Θ₀ = (0, 1) ∩ ℚ ⊆ Θ` in Counterexample 2 (`ex:3.2`). -/
def fourPtRatSet : Set FourPtParam :=
  {θ : FourPtParam | (θ : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)}

/-- Definitional unfolding of `fourPtRatSet`. -/
theorem fourPtRatSet_def :
    fourPtRatSet = {θ : FourPtParam | (θ : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)} :=
  rfl

/-- `fourPtRatSet` is nonempty (e.g. `1/2 ∈ fourPtRatSet`) and countable. -/
theorem fourPtRatSet_nonempty : fourPtRatSet.Nonempty :=
  ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by push_cast; rfl⟩⟩

theorem fourPtRatSet_countable : fourPtRatSet.Countable := by
  have hinj : Function.Injective (fun θ : fourPtRatSet ↦ (θ.1 : ℝ)) :=
    Subtype.val_injective.comp Subtype.val_injective
  have hsub : Set.range (fun θ : fourPtRatSet ↦ (θ.1 : ℝ)) ⊆ Set.range ((↑) : ℚ → ℝ) := by
    rintro _ ⟨θ, rfl⟩
    exact θ.2
  have _ : Countable (Set.range (fun θ : fourPtRatSet ↦ (θ.1 : ℝ))) :=
    (Set.countable_range ((↑) : ℚ → ℝ)).mono hsub
  exact Set.countable_iff_exists_injective.mpr
    (Countable.exists_injective_nat (Set.range (fun θ : fourPtRatSet ↦ (θ.1 : ℝ))) |>
      fun ⟨e, he⟩ ↦ ⟨fun x ↦ e ⟨(x : ℝ), x, rfl⟩,
        fun a b hab ↦ Subtype.ext (Subtype.ext (by
          have := he hab
          simpa using congrArg Subtype.val this))⟩)

/-- Pointwise PMF weights on `Fin 4` (`1 ↦ 0, 2 ↦ 1, 3 ↦ 2, 4 ↦ 3`) for parameter `θ ∈ (0, 1)`:
`p_θ(0) = θ / 3`, `p_θ(1) = 2θ / 3`, `p_θ(2) = (1 - θ) / 3`, `p_θ(3) = 2(1 - θ) / 3`. -/
noncomputable def fourPtDensity (θ : FourPtParam) : Fin 4 → ℝ
  | 0 => (θ : ℝ) / 3
  | 1 => 2 * (θ : ℝ) / 3
  | 2 => (1 - (θ : ℝ)) / 3
  | 3 => 2 * (1 - (θ : ℝ)) / 3

/-- Definitional unfolding of `fourPtDensity`. -/
theorem fourPtDensity_def (θ : FourPtParam) :
    fourPtDensity θ = fun x : Fin 4 ↦ match x with
      | 0 => (θ : ℝ) / 3
      | 1 => 2 * (θ : ℝ) / 3
      | 2 => (1 - (θ : ℝ)) / 3
      | 3 => 2 * (1 - (θ : ℝ)) / 3 := by
  ext x
  fin_cases x <;> rfl

/-- Every value `fourPtDensity θ x` is strictly positive for `θ ∈ (0, 1)`. -/
theorem fourPtDensity_pos (θ : FourPtParam) (x : Fin 4) : 0 < fourPtDensity θ x := by
  have h0 : 0 < (θ : ℝ) := θ.2.1
  have h1 : (θ : ℝ) < 1 := θ.2.2
  fin_cases x <;> dsimp [fourPtDensity] <;> linarith

/-- The discrete probability measure `P_θ` on `Fin 4` with weights `fourPtDensity θ`. -/
noncomputable def fourPtMeasure (θ : FourPtParam) : Measure (Fin 4) :=
  Measure.count.withDensity (fun x ↦ ENNReal.ofReal (fourPtDensity θ x))

/-- Definitional unfolding of `fourPtMeasure`. -/
theorem fourPtMeasure_def (θ : FourPtParam) :
    fourPtMeasure θ = Measure.count.withDensity (fun x ↦ ENNReal.ofReal (fourPtDensity θ x)) :=
  rfl

/-- `fourPtDensity θ` is a density of `fourPtMeasure θ` with respect to counting measure. -/
theorem isDensity_fourPtDensity (θ : FourPtParam) :
    IsDensity (fourPtMeasure θ) Measure.count (fourPtDensity θ) :=
  ⟨measurable_of_countable _, fun x ↦ (fourPtDensity_pos θ x).le, rfl⟩

/-- Each `fourPtMeasure θ` is a probability measure on `Fin 4`. -/
instance (θ : FourPtParam) : IsProbabilityMeasure (fourPtMeasure θ) := by
  refine ⟨?_⟩
  rw [fourPtMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_count, tsum_fintype]
  have hsum : (∑ x : Fin 4, ENNReal.ofReal (fourPtDensity θ x)) =
      ENNReal.ofReal (∑ x : Fin 4, fourPtDensity θ x) :=
    (ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ (fourPtDensity_pos θ x).le)).symm
  have h1 : (∑ x : Fin 4, fourPtDensity θ x) = 1 := by
    rw [Fin.sum_univ_four]
    dsimp [fourPtDensity]
    ring
  rw [hsum, h1, ENNReal.ofReal_one]

/-- The indicator statistic `T : Fin 4 → Fin 2` mapping `{0, 1} ↦ 1` and `{2, 3} ↦ 0`. -/
def fourPtIndicator : Fin 4 → Fin 2
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => 0

/-- Definitional unfolding of `fourPtIndicator`. -/
theorem fourPtIndicator_def :
    fourPtIndicator = fun x : Fin 4 ↦ match x with
      | 0 => (1 : Fin 2)
      | 1 => 1
      | 2 => 0
      | 3 => 0 := by
  ext x
  fin_cases x <;> rfl

/-- The `Fin 4`-valued factor `h(0)=h(2)=1/3`, `h(1)=h(3)=2/3` and `Fin 2`-valued factor
`g θ 0 = 1 - θ`, `g θ 1 = θ`. -/
noncomputable def fourPtFactorH : Fin 4 → ℝ
  | 0 => 1 / 3
  | 1 => 2 / 3
  | 2 => 1 / 3
  | 3 => 2 / 3

/-- Parameter-dependent factor `g θ` in the Neyman–Fisher factorization of `fourPtDensity`. -/
noncomputable def fourPtFactorG (θ : FourPtParam) : Fin 2 → ℝ
  | 0 => 1 - (θ : ℝ)
  | 1 => (θ : ℝ)

/-- `fourPtDensity θ x = fourPtFactorG θ (fourPtIndicator x) * fourPtFactorH x`. -/
theorem fourPtDensity_eq_factor (θ : FourPtParam) (x : Fin 4) :
    fourPtDensity θ x = fourPtFactorG θ (fourPtIndicator x) * fourPtFactorH x := by
  fin_cases x <;> dsimp [fourPtDensity, fourPtIndicator, fourPtFactorG, fourPtFactorH] <;> ring

/-- The statistic `fourPtIndicator` is sufficient for `fourPtMeasure`. -/
theorem fourPtIndicator_isSufficientStat :
    IsSufficientStat fourPtMeasure fourPtIndicator := by
  refine isSufficientStat_of_factorization fourPtMeasure Measure.count
    ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩ (measurable_of_countable _)
    isDensity_fourPtDensity (fun θ ↦ measurable_of_countable _)
    (fun θ y ↦ by
      fin_cases y <;> dsimp [fourPtFactorG] <;> linarith [θ.2.1, θ.2.2])
    (measurable_of_countable _) (fun x ↦ by fin_cases x <;> norm_num [fourPtFactorH])
    fourPtDensity_eq_factor

/-- Separating property of `fourPtDensity` on `fourPtRatSet`: if `fourPtDensity θ x =
fourPtDensity θ y` for all `θ ∈ fourPtRatSet`, then `x = y`. -/
theorem fourPtDensity_eq_on_rat_imp_eq {x y : Fin 4}
    (h : ∀ θ ∈ fourPtRatSet, fourPtDensity θ x = fourPtDensity θ y) : x = y := by
  let p1 : FourPtParam := ⟨1 / 4, by norm_num, by norm_num⟩
  let p2 : FourPtParam := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp1 : p1 ∈ fourPtRatSet := ⟨1 / 4, by push_cast; rfl⟩
  have hp2 : p2 ∈ fourPtRatSet := ⟨1 / 2, by push_cast; rfl⟩
  have h1 := h p1 hp1
  have h2 := h p2 hp2
  fin_cases x <;> fin_cases y <;>
    dsimp [fourPtDensity, p1, p2] at h1 h2 <;>
    first | rfl | linarith

/-- The identity statistic `id : Fin 4 → Fin 4` is *not* minimal sufficient for `fourPtMeasure`.
-/
theorem not_isMinimalSufficientStat_id_fourPtMeasure :
    ¬ IsMinimalSufficientStat fourPtMeasure (id : Fin 4 → Fin 4) := by
  intro hmin
  obtain ⟨f, _, hf_ae⟩ := hmin.2 fourPtIndicator fourPtIndicator_isSufficientStat
  let θ₀ : FourPtParam := ⟨1 / 2, by norm_num, by norm_num⟩
  have hae := hf_ae θ₀
  have hpt : ∀ x : Fin 4, x = f (fourPtIndicator x) := fun x ↦ by
    by_contra hne
    have hx_null : fourPtMeasure θ₀ {x} = 0 := by
      have hsub : {x} ⊆ {z : Fin 4 | z ≠ f (fourPtIndicator z)} := by
        intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        exact hne
      rw [EventuallyEq, ae_iff] at hae
      exact measure_mono_null hsub hae
    have hpos : 0 < fourPtMeasure θ₀ {x} := by
      rw [fourPtMeasure_def, withDensity_apply _ (measurableSet_singleton x),
        lintegral_singleton]
      simpa using ENNReal.ofReal_pos.mpr (fourPtDensity_pos θ₀ x)
    exact hpos.ne' hx_null
  have h0 := hpt 0
  have h1 := hpt 1
  simp only [fourPtIndicator] at h0 h1
  have : (0 : Fin 4) = 1 := h0.trans h1.symm
  exact absurd this (by decide)

/-- **Counterexample to Criterion 2 (`ex:3.2`)**: On the standard Borel space `Fin 4` with
counting measure `μ = Measure.count` (`SigmaFinite`), `fourPtMeasure` has densities
`fourPtDensity θ` satisfying Pfanzagl's factorization
`fourPtDensity θ x = (fourPtDensity θ) (id x) * 1` and countable separation on `fourPtRatSet`
(`fourPtDensity_eq_on_rat_imp_eq`), yet `id` is *not* minimal sufficient. -/
theorem counterexample_crit_2 :
    StandardBorelSpace (Fin 4) ∧
    SigmaFinite (Measure.count : Measure (Fin 4)) ∧
    IsStatisticalModel fourPtMeasure ∧
    (∀ θ : FourPtParam, IsDensity (fourPtMeasure θ) Measure.count (fourPtDensity θ)) ∧
    (∀ θ : FourPtParam, ∀ x : Fin 4,
      fourPtDensity θ x = fourPtDensity θ (id x) * (1 : ℝ)) ∧
    fourPtRatSet.Nonempty ∧
    fourPtRatSet.Countable ∧
    (∀ x y : Fin 4, (∀ θ ∈ fourPtRatSet, fourPtDensity θ x = fourPtDensity θ y) → x = y) ∧
    ¬ IsMinimalSufficientStat fourPtMeasure (id : Fin 4 → Fin 4) :=
  ⟨inferInstance, inferInstance, ⟨⟨⟨1 / 2, by norm_num, by norm_num⟩⟩, inferInstance⟩,
    isDensity_fourPtDensity, fun _ _ ↦ (mul_one _).symm,
    fourPtRatSet_nonempty, fourPtRatSet_countable,
    fun _ _ h ↦ fourPtDensity_eq_on_rat_imp_eq h,
    not_isMinimalSufficientStat_id_fourPtMeasure⟩

/-- Normalized uniform probability measure on `Fin 4` (`(1 / 4) • Measure.count`), equivalent to
`fourPtMeasure`. -/
noncomputable def fourPtUniform : Measure (Fin 4) :=
  ((4 : ℝ≥0∞)⁻¹) • (Measure.count : Measure (Fin 4))

/-- Definitional unfolding of `fourPtUniform`. -/
theorem fourPtUniform_def :
    fourPtUniform = ((4 : ℝ≥0∞)⁻¹) • (Measure.count : Measure (Fin 4)) :=
  rfl

/-- `fourPtUniform` is a probability measure on `Fin 4`. -/
instance : IsProbabilityMeasure fourPtUniform := by
  refine ⟨?_⟩
  rw [fourPtUniform_def, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  simp [ENNReal.inv_mul_cancel]

/-- `fourPtUniform` is equivalent to `fourPtMeasure` (`ModelEquivMeasure fourPtMeasure
fourPtUniform`). -/
theorem modelEquivMeasure_fourPtUniform :
    ModelEquivMeasure fourPtMeasure fourPtUniform := by
  constructor
  · intro E _ hE θ
    rw [fourPtUniform_def, smul_apply, smul_eq_mul, mul_eq_zero] at hE
    have hcount : (Measure.count : Measure (Fin 4)) E = 0 :=
      hE.resolve_left (ENNReal.inv_ne_zero.mpr (by simp))
    rw [Measure.count_eq_zero_iff] at hcount
    subst hcount
    simp
  · intro E _ hP
    have hθ := hP ⟨1 / 2, by norm_num, by norm_num⟩
    have hE_empty : E = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have hpos : 0 < fourPtMeasure ⟨1 / 2, by norm_num, by norm_num⟩ E := by
        refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hx))
        rw [fourPtMeasure_def, withDensity_apply _ (measurableSet_singleton x),
          lintegral_singleton]
        simpa using ENNReal.ofReal_pos.mpr
          (fourPtDensity_pos ⟨1 / 2, by norm_num, by norm_num⟩ x)
      exact hpos.ne' hθ
    rw [hE_empty, measure_empty]

/-- **Equivalent-probability-measure strengthening of Counterexample 2** (Section 2, last
paragraph): Multiplying the densities by `4` gives valid densities `4 * fourPtDensity θ` w.r.t.
the equivalent probability measure `fourPtUniform`, still satisfying all hypotheses of Criterion 2
with `id` not minimal sufficient. -/
theorem counterexample_crit_2_equiv_prob :
    ModelEquivMeasure fourPtMeasure fourPtUniform ∧
    IsProbabilityMeasure fourPtUniform ∧
    (∀ θ : FourPtParam,
      IsDensity (fourPtMeasure θ) fourPtUniform (fun x ↦ 4 * fourPtDensity θ x)) ∧
    (∀ x y : Fin 4,
      (∀ θ ∈ fourPtRatSet, 4 * fourPtDensity θ x = 4 * fourPtDensity θ y) → x = y) ∧
    ¬ IsMinimalSufficientStat fourPtMeasure (id : Fin 4 → Fin 4) := by
  refine ⟨modelEquivMeasure_fourPtUniform, inferInstance, fun θ ↦ ?_, fun x y h ↦ ?_,
    not_isMinimalSufficientStat_id_fourPtMeasure⟩
  · refine ⟨measurable_of_countable _, fun x ↦ by linarith [fourPtDensity_pos θ x], ?_⟩
    ext E _
    rw [fourPtMeasure_def, withDensity_apply _ (MeasurableSet.of_discrete),
      withDensity_apply _ (MeasurableSet.of_discrete)]
    rw [fourPtUniform_def, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    have h_mul : (fun x : Fin 4 ↦ ENNReal.ofReal (4 * fourPtDensity θ x)) =
        fun x ↦ (4 : ℝ≥0∞) * ENNReal.ofReal (fourPtDensity θ x) := by
      ext x
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    simp_rw [h_mul, lintegral_const_mul _ (measurable_of_countable _)]
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  · refine fourPtDensity_eq_on_rat_imp_eq fun θ hθ ↦ ?_
    have h4 := h θ hθ
    linarith

end Counterexample2

end Papers.arxiv_2603_10288

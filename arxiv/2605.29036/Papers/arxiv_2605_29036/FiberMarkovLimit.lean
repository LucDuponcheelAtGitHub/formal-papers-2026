module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Pitcho, "On the existence of
   Markovian measures on continuous paths", arXiv:2605.29036v2 (v4),
   https://arxiv.org/abs/2605.29036. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29036.RestrictedPaths

import Mathlib.Topology.TietzeExtension

/-!
# Propagating Invariance Under the Fiber Markov Operator

Formalization of Section 6.4 (`\label{lem_markov_op_cont}`, `(Obs-Φ)`, and
`\label{lem_markov_limit}`) of Jules Pitcho, *On the existence of Markovian measures on continuous
paths* (`arXiv:2605.29036v2`): fiber-concentration preservation under vague limits, the fiberwise
Markov operator `fiberMarkovOp` (`M_{t, x}`) on `VagueProb Γ`, vague continuity of `M_{t, x}` along
converging points and measures, equivariance and vague continuity of `vagueProbShift` (`(b_h)_#`),
compact-support precompactness `(Obs-Φ)`, and propagation of Markov invariance along vague limits.

## Main declarations

- **Concentration under vague limits**: `evalAt_compl_null_of_tendsto`.
- **Fiber Markov operator `M_{t, x}`**: `fiberMarkovOp`, `fiberMarkovOp_def`,
  `toMeasure_fiberMarkovOp`, `fiberMarkovOp_congr`, `fiberMarkovOp_evalAt_compl_null`,
  `fiberMarkovOp_idem`.
- **Continuity of `M_{t, x}`, converse counterexample, and repair**:
  `tendsto_fiberMarkovOp_of_tendsto_point`, `tendsto_fiberMarkovOp`,
  `continuous_fiberMarkovOp_comp`, `exists_not_tendsto_of_tendsto_fiberMarkovOp_lipschitz`,
  `tendsto_fiberMarkovOp_iff_of_fixed`.
- **Time-shift pushforward, `(Obs-Φ)`, and `\label{lem_markov_limit}`**: `shiftRestriction`,
  `shiftRestriction_def`, `shiftRestriction_apply`, `shiftRestriction_restrictTo`,
  `continuous_shiftRestriction`, `measurable_shiftRestriction`,
  `exists_isCompact_tsupport_comp_shift_subset`, `isCompact_closure_comp_shift_Ioo`,
  `eventually_abs_comp_shift_sub_lt`, `tendsto_sup_abs_comp_shift_sub`, `vagueProbShift`,
  `vagueProbShift_def`, `toMeasure_vagueProbShift`, `vagueProbShift_zero`, `vagueProbShift_add`,
  `vagueProbShift_evalAt_compl_null`, `vagueProbShift_fiberMarkovOp`, `continuous_vagueProbShift`,
  `tendsto_vagueProbShift_zero`, `tendsto_vagueProbShift_sub_of_tendsto`,
  `tendsto_fiberMarkovOp_of_tendsto_time_point`, `fiberMarkovOp_eq_self_of_tendsto`,
  `exists_fiberMarkovOp_eq_self_of_tendsto`.

## Source correspondence

Source: `markov_measure_v4.tex` (`arXiv:2605.29036v2`),
Section 6.4 (lines 1784–1890).

- Fiber Markov operator `M_{t, x}` (lines 1785–1789): `fiberMarkovOp`,
  `fiberMarkovOp_evalAt_compl_null`, `fiberMarkovOp_idem`.
- Lemma `\label{lem_markov_op_cont}` (lines 1791–1831): `tendsto_fiberMarkovOp_of_tendsto_point`,
  `tendsto_fiberMarkovOp`, `continuous_fiberMarkovOp_comp`,
  `exists_not_tendsto_of_tendsto_fiberMarkovOp_lipschitz`, `tendsto_fiberMarkovOp_iff_of_fixed`.
- Restricted shifts and `(Obs-Φ)` (lines 1833–1836): `shiftRestriction`,
  `exists_isCompact_tsupport_comp_shift_subset`, `isCompact_closure_comp_shift_Ioo`,
  `eventually_abs_comp_shift_sub_lt`, `tendsto_sup_abs_comp_shift_sub`.
- Lemma `\label{lem_markov_limit}` (lines 1839–1889): Step 1 (`vagueProbShift_fiberMarkovOp`),
  Step 2 (`continuous_vagueProbShift`), Step 2.bis (`tendsto_vagueProbShift_zero`),
  Step 3 (`tendsto_vagueProbShift_sub_of_tendsto`),
  Step 3.bis (`tendsto_fiberMarkovOp_of_tendsto_time_point`, `fiberMarkovOp_eq_self_of_tendsto`).

## Formalization Notes

- In `markov_measure_v4.tex` (`arXiv:2605.29036v2`, Lemma `\label{lem_markov_op_cont}`,
  lines 1791–1831), vague convergence `M_{t, x} ν_n → M_{t, x} ν` is stated as an equivalence with
  `ν_n → ν` on `𝒫(Γ_{t, x})` by identifying the joint splitting pushforward `(f_t)_# ν` with the
  product of marginals `ν^{(-∞, t]} × ν^{[t, +∞)} = (f_t)_# (M_{t, x} ν)`. Because `M_{t, x}` is an
  idempotent projection forgetting past-future correlations across `t`, the converse implication
  does not hold on general measures in `𝒫(Γ_{t, x})`, as witnessed on `lipschitzPathSpace 1` at
  `t = 0`, `x = 0` (`exists_not_tendsto_of_tendsto_fiberMarkovOp_lipschitz`). The forward
  implication (`tendsto_fiberMarkovOp`, `tendsto_fiberMarkovOp_of_tendsto_point`) holds
  unconditionally and is the only direction used downstream, while the equivalence holds on
  `M_{t, x}`-fixed points (`tendsto_fiberMarkovOp_iff_of_fixed`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2605_29036

open MeasureTheory ProbabilityTheory Filter Function Set TopologicalSpace Topology
  CompactlySupportedContinuousMap
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported Uniformity

private lemma isProbabilityMeasure_map_of_measurable {X Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Z] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → Z} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-! ### 1. Preservation of Fiber Concentration Under Vague Limits -/

section ConcentrationLimit

/-- If `t i → t₀` in `ℝ`, `x i → x₀` in `Y`, and `ν i → ν₀` vaguely in `VagueProb Γ` along a
non-trivial filter `l` with `ν i` eventually concentrated on `{γ ∈ Γ | γ(t i) = x i}`, then `ν₀`
is concentrated on `{γ ∈ Γ | γ(t₀) = x₀}`. -/
theorem evalAt_compl_null_of_tendsto {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [WeaklyLocallyCompactSpace Y] {Γ : AdmissiblePathSpace Y} {ι : Type*} {l : Filter ι} [NeBot l]
    {t : ι → ℝ} {t₀ : ℝ} {x : ι → Y} {x₀ : Y} {ν : ι → VagueProb Γ} {ν₀ : VagueProb Γ}
    (ht : Tendsto t l (𝓝 t₀)) (hx : Tendsto x l (𝓝 x₀)) (hν : Tendsto ν l (𝓝 ν₀))
    (hconc : ∀ᶠ i in l, (ν i).toMeasure (Γ.evalAt (t i) ⁻¹' {x i})ᶜ = 0) :
    ν₀.toMeasure (Γ.evalAt t₀ ⁻¹' {x₀})ᶜ = 0 := by
  by_contra hpos
  let U : Set Γ := (Γ.evalAt t₀ ⁻¹' {x₀})ᶜ
  have hU_open : IsOpen U := (isClosed_singleton.preimage (Γ.continuous_evalAt t₀)).isOpen_compl
  obtain ⟨L, hLU, hL_comp, hL_pos⟩ :=
    ν₀.1.regular.innerRegular hU_open 0 (pos_iff_ne_zero.mpr hpos)
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hL_comp hU_open hLU
  let Φ : C_c(Γ, ℝ) := ⟨g, hasCompactSupport_def.mpr hg2⟩
  let K : Set Γ := tsupport (g : Γ → ℝ)
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hg2
  let Z : Set ((ℝ × Y) × K) := {r | r.2.1.1 r.1.1 = r.1.2}
  have hZ_closed : IsClosed Z := isClosed_eq
    (continuous_eval.comp ((continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd)).prodMk (continuous_fst.comp continuous_fst)))
    (continuous_snd.comp continuous_fst)
  have hS_closed : IsClosed (Prod.fst '' Z) := isClosedMap_fst_of_compactSpace Z hZ_closed
  have hnotS : (t₀, x₀) ∈ (Prod.fst '' Z)ᶜ := by
    rintro ⟨⟨⟨s, y⟩, ⟨γ, hγK⟩⟩, hEq, hfst⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfst; exact hg3 hγK hEq
  have hev_zero : ∀ᶠ i in l, ∫ γ, Φ γ ∂(ν i).toMeasure = 0 := by
    filter_upwards [(ht.prodMk_nhds hx).eventually (hS_closed.isOpen_compl.mem_nhds hnotS),
      hconc] with i hiS hiconc
    refine integral_eq_zero_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hiconc] with γ hγ
    exact image_eq_zero_of_notMem_tsupport fun hγK ↦
      hiS ⟨((t i, x i), ⟨γ, hγK⟩), not_not.mp hγ, rfl⟩
  have hint_zero : ∫ γ, Φ γ ∂ν₀.toMeasure = 0 :=
    tendsto_nhds_unique (VagueProb.tendsto_iff.mp hν Φ)
      (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
  have hint_pos : 0 < ∫ γ, Φ γ ∂ν₀.toMeasure := lt_of_lt_of_le
    (ENNReal.toReal_pos hL_pos.ne' hL_comp.measure_lt_top.ne)
    (measureReal_le_integral_of_cutoff hL_comp hg1 fun γ ↦ (hg4 γ).1)
  linarith

end ConcentrationLimit

/-! ### 2. The Fiber Markov Operator `M_{t, x}` (`fiberMarkovOp`) -/

section FiberMarkovOp
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [WeaklyLocallyCompactSpace Y]
  [SecondCountableTopology Y]

/-- The fiberwise Markov operator `M_{t, x} : 𝒫(Γ_{t, x}) → 𝒫(Γ_{t, x})`, sending `ν`
concentrated on `Γ.evalAt t ⁻¹' {x}` to `ν^{(-∞, t]} ⊗_{(t, x)} ν^{[t, +∞)}` in `VagueProb Γ`. -/
def fiberMarkovOp (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (t : ℝ) (x : Y)
    (ν : VagueProb Γ) (hν : ν.toMeasure (Γ.evalAt t ⁻¹' {x})ᶜ = 0) : VagueProb Γ :=
  let _ : IsProbabilityMeasure (ν.toMeasure.map (restrictTo Γ (Iic t))) :=
    ⟨by rw [Measure.map_apply (measurable_restrictTo Γ (Iic t)) .univ, preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure (ν.toMeasure.map (restrictTo Γ (Ici t))) :=
    ⟨by rw [Measure.map_apply (measurable_restrictTo Γ (Ici t)) .univ, preimage_univ, measure_univ]⟩
  let _ := isProbabilityMeasure_markovTensorAt hΓ t _ _
    (map_restrictTo_fiber_null le_rfl hν) (map_restrictTo_fiber_null le_rfl hν)
  VagueProb.ofMeasure (markovTensorAt Γ t (ν.toMeasure.map (restrictTo Γ (Iic t)))
    (ν.toMeasure.map (restrictTo Γ (Ici t))))
/-- Definitional unfolding of `fiberMarkovOp`. -/
theorem fiberMarkovOp_def (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (t : ℝ) (x : Y)
    (ν : VagueProb Γ) (hν : ν.toMeasure (Γ.evalAt t ⁻¹' {x})ᶜ = 0) :
    fiberMarkovOp Γ hΓ t x ν hν =
      (let _ : IsProbabilityMeasure (ν.toMeasure.map (restrictTo Γ (Iic t))) :=
        ⟨by rw [Measure.map_apply (measurable_restrictTo Γ (Iic t)) .univ, preimage_univ,
          measure_univ]⟩
      let _ : IsProbabilityMeasure (ν.toMeasure.map (restrictTo Γ (Ici t))) :=
        ⟨by rw [Measure.map_apply (measurable_restrictTo Γ (Ici t)) .univ, preimage_univ,
          measure_univ]⟩
      let _ := isProbabilityMeasure_markovTensorAt hΓ t _ _
        (map_restrictTo_fiber_null le_rfl hν) (map_restrictTo_fiber_null le_rfl hν)
      VagueProb.ofMeasure (markovTensorAt Γ t (ν.toMeasure.map (restrictTo Γ (Iic t)))
        (ν.toMeasure.map (restrictTo Γ (Ici t))))) := rfl
/-- Underlying measure of `fiberMarkovOp Γ hΓ t x ν hν`. -/
@[simp] theorem toMeasure_fiberMarkovOp {Γ : AdmissiblePathSpace Y} {hΓ : Γ.IsGluingClosed}
    {t : ℝ} {x : Y} {ν : VagueProb Γ} {hν : ν.toMeasure (Γ.evalAt t ⁻¹' {x})ᶜ = 0} :
    (fiberMarkovOp Γ hΓ t x ν hν).toMeasure =
      markovTensorAt Γ t (ν.toMeasure.map (restrictTo Γ (Iic t)))
        (ν.toMeasure.map (restrictTo Γ (Ici t))) := rfl
/-- Congruence for `fiberMarkovOp` across equal times, evaluation points, and measures. -/
theorem fiberMarkovOp_congr {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed)
    {t₁ t₂ : ℝ} (ht : t₁ = t₂) {x₁ x₂ : Y} (hx : x₁ = x₂) {ν₁ ν₂ : VagueProb Γ} (hν : ν₁ = ν₂)
    (h₁ : ν₁.toMeasure (Γ.evalAt t₁ ⁻¹' {x₁})ᶜ = 0)
    (h₂ : ν₂.toMeasure (Γ.evalAt t₂ ⁻¹' {x₂})ᶜ = 0) :
    fiberMarkovOp Γ hΓ t₁ x₁ ν₁ h₁ = fiberMarkovOp Γ hΓ t₂ x₂ ν₂ h₂ := by subst ht hx hν; rfl
/-- `fiberMarkovOp Γ hΓ t x ν hν` remains concentrated on `Γ.evalAt t ⁻¹' {x}`. -/
theorem fiberMarkovOp_evalAt_compl_null (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (t : ℝ) (x : Y) (ν : VagueProb Γ) (hν : ν.toMeasure (Γ.evalAt t ⁻¹' {x})ᶜ = 0) :
    (fiberMarkovOp Γ hΓ t x ν hν).toMeasure (Γ.evalAt t ⁻¹' {x})ᶜ = 0 := by
  have _ := isProbabilityMeasure_map_of_measurable (μ := ν.toMeasure)
    (measurable_restrictTo Γ (Ici t))
  exact markovTensorAt_evalAt_compl_null hΓ t _ _
    (map_restrictTo_fiber_null le_rfl hν) (map_restrictTo_fiber_null le_rfl hν)
/-- Idempotence of the fiber Markov operator: `M_{t, x} (M_{t, x} ν) = M_{t, x} ν`. -/
theorem fiberMarkovOp_idem (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (t : ℝ) (x : Y) (ν : VagueProb Γ) (hν : ν.toMeasure (Γ.evalAt t ⁻¹' {x})ᶜ = 0) :
    fiberMarkovOp Γ hΓ t x (fiberMarkovOp Γ hΓ t x ν hν)
      (fiberMarkovOp_evalAt_compl_null Γ hΓ t x ν hν) = fiberMarkovOp Γ hΓ t x ν hν := by
  ext1
  have _ := isProbabilityMeasure_map_of_measurable (μ := ν.toMeasure)
    (measurable_restrictTo Γ (Iic t))
  have _ := isProbabilityMeasure_map_of_measurable (μ := ν.toMeasure)
    (measurable_restrictTo Γ (Ici t))
  have h1 := map_restrictTo_fiber_null (I := Iic t) le_rfl hν
  have h2 := map_restrictTo_fiber_null (I := Ici t) le_rfl hν
  simp only [toMeasure_fiberMarkovOp, markovTensorAt_fst_map hΓ t _ _ h1 h2,
    markovTensorAt_snd_map hΓ t _ _ h1 h2]
end FiberMarkovOp

/-! ### 3. Vague Continuity of `M_{t, x}` and Converse Sharpness -/

section FiberMarkovOpContinuity

private lemma abs_integral_prob_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {δ : ℝ} (_hδ : 0 ≤ δ) (hfg : ∀ x, |f x - g x| ≤ δ) :
    |(∫ x, f x ∂μ) - (∫ x, g x ∂μ)| ≤ δ := by
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  calc ‖∫ x, (f x - g x) ∂μ‖
      ≤ ∫ x, ‖f x - g x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _, δ ∂μ := integral_mono (hf.sub hg).norm (integrable_const δ) fun x ↦ by
        simpa [Real.norm_eq_abs] using hfg x
    _ = δ := by simp

private def sliceCompactlySupported {X : Type*} [TopologicalSpace X] [T2Space X]
    (Ψ : C_c(X × X, ℝ)) (x : X) : C_c(X, ℝ) where
  toFun y := Ψ (x, y)
  continuous_toFun := Ψ.continuous.comp (continuous_const.prodMk continuous_id)
  hasCompactSupport' := by
    have hK₂ : IsCompact (Prod.snd '' tsupport (Ψ : X × X → ℝ)) :=
      Ψ.hasCompactSupport.image continuous_snd
    exact hK₂.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun y hy ↦ ⟨(x, y), subset_tsupport _ hy, rfl⟩) hK₂.isClosed)
@[simp] private lemma sliceCompactlySupported_apply {X : Type*} [TopologicalSpace X] [T2Space X]
    (Ψ : C_c(X × X, ℝ)) (x y : X) : sliceCompactlySupported Ψ x y = Ψ (x, y) := rfl

private theorem tendsto_integral_prod_of_tendsto {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} {l : Filter ι} {u v : ι → VagueProb X} {u₀ v₀ : VagueProb X}
    (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀)) (Ψ : C_c(X × X, ℝ)) :
    Tendsto (fun i ↦ ∫ p, Ψ p ∂((u i).toMeasure.prod (v i).toMeasure)) l
      (𝓝 (∫ p, Ψ p ∂(u₀.toMeasure.prod v₀.toMeasure))) := by
  let K₁ : Set X := Prod.fst '' tsupport (Ψ : X × X → ℝ)
  let K₂ : Set X := Prod.snd '' tsupport (Ψ : X × X → ℝ)
  have hK₁ : IsCompact K₁ := Ψ.hasCompactSupport.image continuous_fst
  have hK₂ : IsCompact K₂ := Ψ.hasCompactSupport.image continuous_snd
  have hzero₁ {x y : X} (hx : x ∉ K₁) : Ψ (x, y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx ⟨(x, y), hm, rfl⟩
  have hzero₂ {x y : X} (hy : y ∉ K₂) : Ψ (x, y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hy ⟨(x, y), hm, rfl⟩
  let S : X → C(X, ℝ) := fun x ↦
    ⟨fun y ↦ Ψ (x, y), Ψ.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hS_cont : Continuous S := ContinuousMap.continuous_of_continuous_uncurry S Ψ.continuous
  have hslice_nhds (x₀ : X) {δ : ℝ} (hδ : 0 < δ) :
      {x : X | ∀ y : X, |Ψ (x, y) - Ψ (x₀, y)| ≤ δ} ∈ 𝓝 x₀ := by
    have hent : {fg : C(X, ℝ) × C(X, ℝ) | ∀ y ∈ K₂, dist (fg.1 y) (fg.2 y) < δ} ∈ 𝓤 C(X, ℝ) := by
      rw [ContinuousMap.mem_compactConvergence_entourage_iff]
      exact ⟨K₂, _, hK₂, Metric.dist_mem_uniformity hδ, fun _ hpq y hy ↦ hpq y hy⟩
    filter_upwards [hS_cont.continuousAt (mem_nhds_right (S x₀) hent)] with x hx y
    by_cases hy : y ∈ K₂
    · exact (by simpa [S, Real.dist_eq] using hx y hy : |Ψ (x, y) - Ψ (x₀, y)| < δ).le
    · simp [hzero₂ hy, hδ.le]
  let G : VagueProb X → X → ℝ := fun μ x ↦ ∫ y, sliceCompactlySupported Ψ x y ∂μ.toMeasure
  have hG_diff (μ : VagueProb X) {x x₀ : X} {δ : ℝ} (hδ : 0 ≤ δ)
      (h : ∀ y : X, |Ψ (x, y) - Ψ (x₀, y)| ≤ δ) : |G μ x - G μ x₀| ≤ δ :=
    abs_integral_prob_le μ.toMeasure (sliceCompactlySupported Ψ x).integrable
      (sliceCompactlySupported Ψ x₀).integrable hδ h
  have hG_cont (μ : VagueProb X) : Continuous (G μ) :=
    continuous_iff_continuousAt.mpr fun x₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦
      Filter.mem_of_superset (hslice_nhds x₀ (half_pos hε)) fun x hx ↦
        lt_of_le_of_lt (hG_diff μ (half_pos hε).le hx) (half_lt_self hε)
  have hG_zero (μ : VagueProb X) {x : X} (hx : x ∉ K₁) : G μ x = 0 := by simp [G, hzero₁ hx]
  let Gv₀ : C_c(X, ℝ) := ⟨⟨G v₀, hG_cont v₀⟩, hK₁.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx ↦ by by_contra h; exact hx (hG_zero v₀ h)) hK₁.isClosed)⟩
  have hfub (μ₁ μ₂ : VagueProb X) :
      ∫ p, Ψ p ∂(μ₁.toMeasure.prod μ₂.toMeasure) = ∫ x, G μ₂ x ∂μ₁.toMeasure := by
    simpa [G] using integral_prod Ψ Ψ.integrable
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨F, _, hF_cov⟩ := hK₁.elim_nhds_subcover
    (fun x ↦ {z : X | ∀ y : X, |Ψ (z, y) - Ψ (x, y)| ≤ ε / 6})
    (fun x _ ↦ hslice_nhds x (by positivity))
  have hev_F : ∀ᶠ i in l, ∀ x₀ ∈ F, |G (v i) x₀ - G v₀ x₀| < ε / 6 :=
    Filter.eventually_all_finset F |>.mpr fun x₀ _ ↦ by
      simpa [Real.dist_eq, G] using Metric.tendsto_nhds.mp
        (VagueProb.tendsto_iff.mp hv (sliceCompactlySupported Ψ x₀)) (ε / 6) (by positivity)
  have hev_u : ∀ᶠ i in l, |(∫ x, Gv₀ x ∂(u i).toMeasure) - (∫ x, Gv₀ x ∂u₀.toMeasure)| < ε / 2 := by
    simpa [Real.dist_eq] using
      Metric.tendsto_nhds.mp (VagueProb.tendsto_iff.mp hu Gv₀) (ε / 2) (half_pos hε)
  filter_upwards [hev_F, hev_u] with i hiF hiu
  rw [Real.dist_eq, hfub (u i) (v i), hfub u₀ v₀]
  have hunif : ∀ x : X, |G (v i) x - G v₀ x| ≤ ε / 2 := fun x ↦ by
    by_cases hx : x ∈ K₁
    · obtain ⟨x₀, hx₀F, hxU⟩ := mem_iUnion₂.mp (hF_cov hx)
      have h1 := hG_diff (v i) (by positivity) hxU
      have h2 : |G v₀ x₀ - G v₀ x| ≤ ε / 6 := by
        rw [abs_sub_comm]; exact hG_diff v₀ (by positivity) hxU
      linarith [(hiF x₀ hx₀F).le, abs_sub_le (G (v i) x) (G (v i) x₀) (G v₀ x),
        abs_sub_le (G (v i) x₀) (G v₀ x₀) (G v₀ x)]
    · simp [hG_zero (v i) hx, hG_zero v₀ hx, (half_pos hε).le]
  have hGi_int : Integrable (G (v i)) (u i).toMeasure :=
    ((Gv₀.integrable (μ := (u i).toMeasure)).norm.add (integrable_const (ε / 2))).mono'
      (hG_cont (v i)).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        have h : |G (v i) x| ≤ |G (v i) x - G v₀ x| + |G v₀ x| := by
          simpa using abs_sub_le (G (v i) x) (G v₀ x) 0
        have h1 := hunif x
        change |G (v i) x| ≤ |G v₀ x| + ε / 2; linarith)
  have hterm1 : |(∫ x, G (v i) x ∂(u i).toMeasure) - (∫ x, G v₀ x ∂(u i).toMeasure)| ≤ ε / 2 :=
    abs_integral_prob_le (u i).toMeasure hGi_int Gv₀.integrable (half_pos hε).le hunif
  have hiu' : |(∫ x, G v₀ x ∂(u i).toMeasure) - (∫ x, G v₀ x ∂u₀.toMeasure)| < ε / 2 := hiu
  linarith [abs_sub_le (∫ x, G (v i) x ∂(u i).toMeasure)
    (∫ x, G v₀ x ∂(u i).toMeasure) (∫ x, G v₀ x ∂u₀.toMeasure)]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [WeaklyLocallyCompactSpace Y]
  [SecondCountableTopology Y]

private theorem integral_fiberMarkovOp_eq_integral_prod {Γ : AdmissiblePathSpace Y}
    (hΓ : Γ.IsGluingClosed) (t : ℝ) (y : Y) (μ : VagueProb Γ)
    (hμ : μ.toMeasure (Γ.evalAt t ⁻¹' {y})ᶜ = 0) (Φ : C_c(Γ, ℝ)) (Ψ : C_c(Γ × Γ, ℝ))
    (hΨ : ∀ (γ₁ γ₂ : Γ) (h : γ₁.1 t = γ₂.1 t),
      Γ.evalAt t γ₁ = y → Γ.evalAt t γ₂ = y → Ψ (γ₁, γ₂) = Φ (Γ.glue hΓ t γ₁ γ₂ h)) :
    ∫ γ, Φ γ ∂(fiberMarkovOp Γ hΓ t y μ hμ).toMeasure =
      ∫ q, Ψ q ∂(μ.toMeasure.prod μ.toMeasure) := by
  have hF_meas : MeasurableSet (Γ.evalAt t ⁻¹' {y}) :=
    (isClosed_singleton.preimage (Γ.continuous_evalAt t)).measurableSet
  let μF : Measure (Γ.evalAt t ⁻¹' {y}) :=
    μ.toMeasure.comap (Subtype.val : (Γ.evalAt t ⁻¹' {y}) → Γ)
  have hμF_map : μF.map (Subtype.val : (Γ.evalAt t ⁻¹' {y}) → Γ) = μ.toMeasure := by
    rw [map_comap_subtype_coe hF_meas, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)]
  have _ : IsFiniteMeasure μF := ⟨by
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun _ hs ↦ hF_meas.subtype_image hs) _ MeasurableSet.univ]
    exact lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top _ _)⟩
  have hprod_map : (μF.prod μF).map
      (Prod.map (Subtype.val : (Γ.evalAt t ⁻¹' {y}) → Γ)
        (Subtype.val : (Γ.evalAt t ⁻¹' {y}) → Γ)) = μ.toMeasure.prod μ.toMeasure := by
    rw [← Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe, hμF_map]
  rw [toMeasure_fiberMarkovOp, markovTensorAt_eq_map_glue hΓ t μ.toMeasure μ.toMeasure hμ hμ,
    integral_map (continuous_glue_fiber hΓ t y).aemeasurable
      (map_continuous Φ).aestronglyMeasurable,
    ← hprod_map, integral_map (continuous_subtype_val.prodMap continuous_subtype_val).aemeasurable
      (map_continuous Ψ).aestronglyMeasurable]
  congr 1; ext ⟨⟨γ₁, hγ₁⟩, ⟨γ₂, hγ₂⟩⟩
  exact (hΨ γ₁ γ₂ (hγ₁.trans hγ₂.symm) hγ₁ hγ₂).symm

/-- Vague continuity of `fiberMarkovOp` along simultaneously converging evaluation points `x i → x₀`
and concentrated probability measures `ν i → ν₀` at fixed time `t`. -/
theorem tendsto_fiberMarkovOp_of_tendsto_point {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed)
    {ι : Type*} {l : Filter ι} (t : ℝ) {x : ι → Y} {x₀ : Y}
    {ν : ι → VagueProb Γ} {ν₀ : VagueProb Γ}
    (hν : ∀ i, (ν i).toMeasure (Γ.evalAt t ⁻¹' {x i})ᶜ = 0)
    (hν₀ : ν₀.toMeasure (Γ.evalAt t ⁻¹' {x₀})ᶜ = 0)
    (hx : Tendsto x l (𝓝 x₀)) (hlim : Tendsto ν l (𝓝 ν₀)) :
    Tendsto (fun i ↦ fiberMarkovOp Γ hΓ t (x i) (ν i) (hν i)) l
      (𝓝 (fiberMarkovOp Γ hΓ t x₀ ν₀ hν₀)) := by
  rw [VagueProb.tendsto_iff]; intro Φ
  obtain ⟨L, hL_comp, hL_nhds⟩ := exists_compact_mem_nhds x₀
  let K : Set Γ := Γ.evalAt t ⁻¹' L
  have hK_comp : IsCompact K := Γ.isCompact_evalAt_preimage t hL_comp
  let _ : PseudoMetricSpace (Γ × Γ) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (Γ × Γ)
  let D : Set (Γ × Γ) := {p : Γ × Γ | p.1.1 t = p.2.1 t}
  have hD_closed : IsClosed D := isClosed_eq ((Γ.continuous_evalAt t).comp continuous_fst)
    ((Γ.continuous_evalAt t).comp continuous_snd)
  obtain ⟨F_ext, hF_ext⟩ :=
    (Φ.toContinuousMap.comp ⟨_, continuous_glue_diag hΓ t⟩).exists_restrict_eq hD_closed
  obtain ⟨χ₀, hχ1, hχ2, _, _⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (hK_comp.prod hK_comp) isOpen_univ (subset_univ _)
  let Ψ : C_c(Γ × Γ, ℝ) := F_ext • (⟨χ₀, hasCompactSupport_def.mpr hχ2⟩ : C_c(Γ × Γ, ℝ))
  have hΨ_on {y : Y} (hy : y ∈ L) (γ₁ γ₂ : Γ) (h : γ₁.1 t = γ₂.1 t)
      (h₁ : Γ.evalAt t γ₁ = y) (h₂ : Γ.evalAt t γ₂ = y) :
      Ψ (γ₁, γ₂) = Φ (Γ.glue hΓ t γ₁ γ₂ h) := by
    have hχ_eq : χ₀ (γ₁, γ₂) = 1 :=
      hχ1 ⟨show Γ.evalAt t γ₁ ∈ L by rwa [h₁], show Γ.evalAt t γ₂ ∈ L by rwa [h₂]⟩
    have hF_eq : F_ext (γ₁, γ₂) = Φ (Γ.glue hΓ t γ₁ γ₂ h) :=
      congrArg (fun g : C(D, ℝ) ↦ g ⟨(γ₁, γ₂), h⟩) hF_ext
    change F_ext (γ₁, γ₂) * χ₀ (γ₁, γ₂) = _; rw [hχ_eq, mul_one, hF_eq]
  rw [integral_fiberMarkovOp_eq_integral_prod hΓ t x₀ ν₀ hν₀ Φ Ψ
    (hΨ_on (mem_of_mem_nhds hL_nhds))]
  refine (tendsto_integral_prod_of_tendsto hlim hlim Ψ).congr' ?_
  filter_upwards [hx hL_nhds] with i hxi
  exact (integral_fiberMarkovOp_eq_integral_prod hΓ t (x i) (ν i) (hν i) Φ Ψ (hΨ_on hxi)).symm
/-- If `ν n → ν₀` vaguely in `VagueProb Γ` with all `ν n` and `ν₀` concentrated on
`Γ.evalAt t ⁻¹' {x}`, then `fiberMarkovOp Γ hΓ t x (ν n) (hν n) → fiberMarkovOp Γ hΓ t x ν₀ hν₀`
vaguely. -/
theorem tendsto_fiberMarkovOp {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed) (t : ℝ) (x : Y)
    {ν : ℕ → VagueProb Γ} {ν₀ : VagueProb Γ} (hν : ∀ n, (ν n).toMeasure (Γ.evalAt t ⁻¹' {x})ᶜ = 0)
    (hν₀ : ν₀.toMeasure (Γ.evalAt t ⁻¹' {x})ᶜ = 0) (hlim : Tendsto ν atTop (𝓝 ν₀)) :
    Tendsto (fun n ↦ fiberMarkovOp Γ hΓ t x (ν n) (hν n)) atTop
      (𝓝 (fiberMarkovOp Γ hΓ t x ν₀ hν₀)) :=
  tendsto_fiberMarkovOp_of_tendsto_point hΓ t hν hν₀ tendsto_const_nhds hlim
/-- Joint continuity of `a ↦ fiberMarkovOp Γ hΓ t (p a) (f a) (hf a)` for continuous `p : α → Y`
and `f : α → VagueProb Γ`. -/
@[fun_prop] theorem continuous_fiberMarkovOp_comp {α : Type*} [TopologicalSpace α]
    {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed) (t : ℝ) {p : α → Y} (hp : Continuous p)
    {f : α → VagueProb Γ} (hf_cont : Continuous f)
    (hf : ∀ a, (f a).toMeasure (Γ.evalAt t ⁻¹' {p a})ᶜ = 0) :
    Continuous (fun a ↦ fiberMarkovOp Γ hΓ t (p a) (f a) (hf a)) :=
  continuous_iff_continuousAt.mpr fun a ↦
    tendsto_fiberMarkovOp_of_tendsto_point hΓ t hf (hf a) hp.continuousAt hf_cont.continuousAt

/-- Non-injectivity counterexample for `fiberMarkovOp` on `lipschitzPathSpace 1` at `t = 0`,
`x = 0`: `μ_mix = (1/2) δ_{s ↦ s} + (1/2) δ_{s ↦ -s}` and `ν₀ = fiberMarkovOp _ _ 0 0 μ_mix _`
satisfy `M_{0, 0} μ_mix = M_{0, 0} ν₀` while distinguishing `{γ | γ(-1) < 0 ∧ γ(1) < 0}`, so
vague convergence of `M_{0, 0} (ν n)` does not imply vague convergence of `ν n`. -/
theorem exists_not_tendsto_of_tendsto_fiberMarkovOp_lipschitz :
    ∃ (ν : ℕ → VagueProb (lipschitzPathSpace 1)) (ν₀ : VagueProb (lipschitzPathSpace 1))
      (hν : ∀ n, (ν n).toMeasure ((lipschitzPathSpace 1).evalAt 0 ⁻¹' {0})ᶜ = 0)
      (hν₀ : ν₀.toMeasure ((lipschitzPathSpace 1).evalAt 0 ⁻¹' {0})ᶜ = 0),
      Tendsto (fun n ↦ fiberMarkovOp (lipschitzPathSpace 1)
        (isGluingClosed_lipschitzPathSpace 1) 0 0 (ν n) (hν n)) atTop
        (𝓝 (fiberMarkovOp (lipschitzPathSpace 1)
          (isGluingClosed_lipschitzPathSpace 1) 0 0 ν₀ hν₀)) ∧ ¬ Tendsto ν atTop (𝓝 ν₀) := by
  let Γ := lipschitzPathSpace 1
  have hΓ := isGluingClosed_lipschitzPathSpace 1
  let γ_pos : Γ := ⟨ContinuousMap.id ℝ, LipschitzWith.id⟩
  let γ_neg : Γ := ⟨-ContinuousMap.id ℝ, fun s₁ s₂ ↦ by simp [edist_dist, Real.dist_eq]⟩
  let μ_raw : Measure Γ := (2⁻¹ : ℝ≥0∞) • Measure.dirac γ_pos + (2⁻¹ : ℝ≥0∞) • Measure.dirac γ_neg
  have _ : IsProbabilityMeasure μ_raw := ⟨by simp [μ_raw, ENNReal.inv_two_add_inv_two]⟩
  let μ_mix : VagueProb Γ := VagueProb.ofMeasure μ_raw
  have hF_meas : MeasurableSet (Γ.evalAt 0 ⁻¹' {(0 : ℝ)})ᶜ :=
    (isClosed_singleton.preimage (Γ.continuous_evalAt 0)).measurableSet.compl
  have hμ_mix : μ_mix.toMeasure (Γ.evalAt 0 ⁻¹' {(0 : ℝ)})ᶜ = 0 := by
    have hp : γ_pos ∉ (Γ.evalAt 0 ⁻¹' {(0 : ℝ)})ᶜ := by simp [γ_pos]
    have hn : γ_neg ∉ (Γ.evalAt 0 ⁻¹' {(0 : ℝ)})ᶜ := by simp [γ_neg]
    simp [μ_mix, μ_raw, Measure.dirac_apply' _ hF_meas, hp, hn]
  let ν₀ : VagueProb Γ := fiberMarkovOp Γ hΓ 0 0 μ_mix hμ_mix
  have hν₀ := fiberMarkovOp_evalAt_compl_null Γ hΓ 0 0 μ_mix hμ_mix
  refine ⟨fun _ ↦ μ_mix, ν₀, fun _ ↦ hμ_mix, hν₀, ?_, ?_⟩
  · rw [fiberMarkovOp_idem Γ hΓ 0 0 μ_mix hμ_mix]; exact tendsto_const_nhds
  · intro hlim
    have heq : μ_mix = ν₀ := tendsto_nhds_unique tendsto_const_nhds hlim
    let A₁ : Set (PathRestriction Γ (Iic 0)) := {g | evalRestriction Γ (-1) (by norm_num) g < 0}
    let A₂ : Set (PathRestriction Γ (Ici 0)) := {g | evalRestriction Γ 1 (by norm_num) g < 0}
    have hA₁ : MeasurableSet A₁ :=
      (isOpen_Iio.preimage (continuous_evalRestriction Γ (-1) _)).measurableSet
    have hA₂ : MeasurableSet A₂ :=
      (isOpen_Iio.preimage (continuous_evalRestriction Γ 1 _)).measurableSet
    let A : Set Γ := splitAt Γ 0 ⁻¹' (A₁ ×ˢ A₂)
    have hA_meas : MeasurableSet A := measurable_splitAt Γ 0 (hA₁.prod hA₂)
    have hA_mix : μ_mix.toMeasure A = 0 := by
      have hp : γ_pos ∉ A := by simp [A, splitAt_def, A₁, A₂, γ_pos]
      have hn : γ_neg ∉ A := by simp [A, splitAt_def, A₁, A₂, γ_neg]
      simp [μ_mix, μ_raw, Measure.dirac_apply' _ hA_meas, hp, hn]
    have hA_ν₀ : ν₀.toMeasure A ≠ 0 := by
      have _ := isProbabilityMeasure_map_of_measurable (μ := μ_mix.toMeasure)
        (measurable_restrictTo Γ (Ici 0))
      rw [show ν₀.toMeasure A = (ν₀.toMeasure.map (splitAt Γ 0)) (A₁ ×ˢ A₂) from
        (Measure.map_apply (measurable_splitAt Γ 0) (hA₁.prod hA₂)).symm,
        toMeasure_fiberMarkovOp, map_markovTensorAt hΓ 0 _ _
          (map_restrictTo_fiber_null le_rfl hμ_mix) (map_restrictTo_fiber_null le_rfl hμ_mix),
        Measure.prod_prod, Measure.map_apply (measurable_restrictTo Γ _) hA₁,
        Measure.map_apply (measurable_restrictTo Γ _) hA₂]
      have hp₁ : γ_pos ∈ restrictTo Γ (Iic 0) ⁻¹' A₁ := by simp [A₁, γ_pos]
      have hn₂ : γ_neg ∈ restrictTo Γ (Ici 0) ⁻¹' A₂ := by simp [A₂, γ_neg]
      have hpos₁ : μ_mix.toMeasure (restrictTo Γ (Iic 0) ⁻¹' A₁) ≠ 0 := by
        simp [μ_mix, μ_raw, Measure.dirac_apply' _ (measurable_restrictTo Γ _ hA₁), hp₁]
      have hpos₂ : μ_mix.toMeasure (restrictTo Γ (Ici 0) ⁻¹' A₂) ≠ 0 := by
        simp [μ_mix, μ_raw, Measure.dirac_apply' _ (measurable_restrictTo Γ _ hA₂), hn₂]
      exact mul_ne_zero hpos₁ hpos₂
    exact hA_ν₀ (heq ▸ hA_mix)
/-- For `fiberMarkovOp`-fixed probability measures concentrated on `Γ.evalAt t ⁻¹' {x}`, vague
convergence of `fiberMarkovOp Γ hΓ t x (ν n) (hν n)` is equivalent to vague convergence of `ν n`. -/
theorem tendsto_fiberMarkovOp_iff_of_fixed {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed)
    (t : ℝ) (x : Y) {ν : ℕ → VagueProb Γ} {ν₀ : VagueProb Γ}
    (hν : ∀ n, (ν n).toMeasure (Γ.evalAt t ⁻¹' {x})ᶜ = 0)
    (hν₀ : ν₀.toMeasure (Γ.evalAt t ⁻¹' {x})ᶜ = 0)
    (hfix : ∀ n, fiberMarkovOp Γ hΓ t x (ν n) (hν n) = ν n)
    (hfix₀ : fiberMarkovOp Γ hΓ t x ν₀ hν₀ = ν₀) :
    Tendsto (fun n ↦ fiberMarkovOp Γ hΓ t x (ν n) (hν n)) atTop
      (𝓝 (fiberMarkovOp Γ hΓ t x ν₀ hν₀)) ↔ Tendsto ν atTop (𝓝 ν₀) := by simp only [hfix, hfix₀]
end FiberMarkovOpContinuity

/-! ### 4. Time-Shift Pushforward `vagueProbShift`, `(Obs-Φ)`, and `\label{lem_markov_limit}` -/

section TimeShiftAndMarkovLimit

/-- Restricted time-shift map `b_h : Γ|_I → Γ|_J` defined by `(b_h g)(t) = g(t - h)` whenever
`∀ t ∈ J, t - h ∈ I`. -/
def shiftRestriction {Y : Type*} [TopologicalSpace Y] (Γ : AdmissiblePathSpace Y) (h : ℝ)
    {I J : Set ℝ} (hIJ : ∀ t ∈ J, t - h ∈ I) (g : PathRestriction Γ I) : PathRestriction Γ J :=
  ⟨g.1.comp ⟨fun t : J ↦ ⟨t.1 - h, hIJ t.1 t.2⟩,
      Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _⟩, by
    obtain ⟨γ, hγ⟩ := g.2; refine ⟨Γ.shift h γ, ?_⟩
    ext ⟨t, ht⟩; simpa using congrArg (fun f : C(I, Y) ↦ f ⟨t - h, hIJ t ht⟩) hγ⟩
/-- Definitional unfolding of `shiftRestriction`. -/
theorem shiftRestriction_def {Y : Type*} [TopologicalSpace Y] (Γ : AdmissiblePathSpace Y) (h : ℝ)
    {I J : Set ℝ} (hIJ : ∀ t ∈ J, t - h ∈ I) (g : PathRestriction Γ I) :
    (shiftRestriction Γ h hIJ g).1 = g.1.comp ⟨fun t : J ↦ ⟨t.1 - h, hIJ t.1 t.2⟩,
      Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _⟩ := rfl
/-- Pointwise evaluation of `shiftRestriction`. -/
@[simp] theorem shiftRestriction_apply {Y : Type*} [TopologicalSpace Y] (Γ : AdmissiblePathSpace Y)
    (h : ℝ) {I J : Set ℝ} (hIJ : ∀ t ∈ J, t - h ∈ I) (g : PathRestriction Γ I) (t : J) :
    (shiftRestriction Γ h hIJ g).1 t = g.1 ⟨t.1 - h, hIJ t.1 t.2⟩ := rfl
/-- Compatibility of `shiftRestriction` with `restrictTo` and `Γ.shift`. -/
@[simp] theorem shiftRestriction_restrictTo {Y : Type*} [TopologicalSpace Y]
    (Γ : AdmissiblePathSpace Y) (h : ℝ) {I J : Set ℝ} (hIJ : ∀ t ∈ J, t - h ∈ I) (γ : Γ) :
    shiftRestriction Γ h hIJ (restrictTo Γ I γ) = restrictTo Γ J (Γ.shift h γ) := by
  ext ⟨_, _⟩; rfl
/-- Continuity of `shiftRestriction Γ h hIJ`. -/
@[fun_prop] theorem continuous_shiftRestriction {Y : Type*} [TopologicalSpace Y]
    (Γ : AdmissiblePathSpace Y) (h : ℝ) {I J : Set ℝ} (hIJ : ∀ t ∈ J, t - h ∈ I) :
    Continuous (shiftRestriction Γ h hIJ) := by
  refine Continuous.subtype_mk ?_ _
  exact (ContinuousMap.continuous_precomp (⟨fun t : J ↦ ⟨t.1 - h, hIJ t.1 t.2⟩,
    Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _⟩ : C(J, I))).comp
    continuous_subtype_val
/-- Borel measurability of `shiftRestriction Γ h hIJ`. -/
@[fun_prop] theorem measurable_shiftRestriction {Y : Type*} [TopologicalSpace Y]
    (Γ : AdmissiblePathSpace Y) (h : ℝ) {I J : Set ℝ} (hIJ : ∀ t ∈ J, t - h ∈ I) :
    Measurable (shiftRestriction Γ h hIJ) :=
  (continuous_shiftRestriction Γ h hIJ).measurable

private def compShiftContinuousMap {Y : Type*} [TopologicalSpace Y]
    (Γ : AdmissiblePathSpace Y) (Φ : C_c(Γ, ℝ)) (h : ℝ) : C(Γ, ℝ) :=
  ⟨fun γ ↦ Φ (Γ.shift h γ), Φ.continuous.comp (Γ.continuous_shift h)⟩
private lemma continuous_compShiftContinuousMap {Y : Type*} [TopologicalSpace Y]
    (Γ : AdmissiblePathSpace Y) (Φ : C_c(Γ, ℝ)) :
    Continuous (compShiftContinuousMap Γ Φ) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (Φ.continuous.comp Γ.continuous_uncurry_shift)

/-- Uniform compact support of small time shifts: for any `Φ : C_c(Γ, ℝ)`, the shifted family
`{γ ↦ Φ (Γ.shift h γ) | h ∈ [-1, 1]}` is supported inside a single compact subset `K ⊆ Γ`. -/
theorem exists_isCompact_tsupport_comp_shift_subset {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (Γ : AdmissiblePathSpace Y) (Φ : C_c(Γ, ℝ)) :
    ∃ K : Set Γ, IsCompact K ∧
      ∀ h ∈ Icc (-1 : ℝ) 1, tsupport (fun γ : Γ ↦ Φ (Γ.shift h γ)) ⊆ K := by
  let K : Set Γ := (fun p : ℝ × Γ ↦ Γ.shift p.1 p.2) '' (Icc (-1 : ℝ) 1 ×ˢ tsupport (Φ : Γ → ℝ))
  have hK : IsCompact K :=
    (isCompact_Icc.prod Φ.hasCompactSupport).image Γ.continuous_uncurry_shift
  refine ⟨K, hK, fun h hh ↦ closure_minimal (fun γ hγ ↦ ?_) hK.isClosed⟩
  exact ⟨(-h, Γ.shift h γ), ⟨⟨by linarith [hh.2], by linarith [hh.1]⟩, subset_tsupport _ hγ⟩,
    Γ.shift_neg_shift h γ⟩
/-- Precompactness of small time shifts in `C(Γ, ℝ)`: for any `Φ : C_c(Γ, ℝ)`, the family
`{γ ↦ Φ (Γ.shift h γ) | h ∈ (-1, 1)}` has compact closure in `C(Γ, ℝ)`. -/
theorem isCompact_closure_comp_shift_Ioo {Y : Type*} [TopologicalSpace Y]
    (Γ : AdmissiblePathSpace Y) (Φ : C_c(Γ, ℝ)) :
    IsCompact (closure {g : C(Γ, ℝ) | ∃ h ∈ Ioo (-1 : ℝ) 1, ∀ γ, g γ = Φ (Γ.shift h γ)}) := by
  have hcomp : IsCompact (compShiftContinuousMap Γ Φ '' Icc (-1 : ℝ) 1) :=
    isCompact_Icc.image (continuous_compShiftContinuousMap Γ Φ)
  refine hcomp.of_isClosed_subset isClosed_closure (closure_minimal ?_ hcomp.isClosed)
  rintro g ⟨h, hh, hg⟩
  exact ⟨h, Ioo_subset_Icc_self hh, ContinuousMap.ext fun γ ↦ (hg γ).symm⟩
/-- Uniform convergence of time-shifted compactly supported test functions: for every
`Φ : C_c(Γ, ℝ)` and `ε > 0`, eventually as `h → 0` one has
`∀ γ : Γ, |Φ (Γ.shift h γ) - Φ γ| < ε`. -/
theorem eventually_abs_comp_shift_sub_lt {Y : Type*} [TopologicalSpace Y]
    (Γ : AdmissiblePathSpace Y) (Φ : C_c(Γ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ γ : Γ, |Φ (Γ.shift h γ) - Φ γ| < ε := by
  let K : Set Γ := (fun p : ℝ × Γ ↦ Γ.shift p.1 p.2) '' (Icc (-1 : ℝ) 1 ×ˢ tsupport (Φ : Γ → ℝ))
  have hK : IsCompact K :=
    (isCompact_Icc.prod Φ.hasCompactSupport).image Γ.continuous_uncurry_shift
  have hent : {fg : C(Γ, ℝ) × C(Γ, ℝ) | ∀ γ ∈ K, dist (fg.1 γ) (fg.2 γ) < ε} ∈ 𝓤 C(Γ, ℝ) := by
    rw [ContinuousMap.mem_compactConvergence_entourage_iff]
    exact ⟨K, _, hK, Metric.dist_mem_uniformity hε, fun _ hpq γ hγ ↦ hpq γ hγ⟩
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1),
    (continuous_compShiftContinuousMap Γ Φ).continuousAt
      (mem_nhds_right (compShiftContinuousMap Γ Φ 0) hent)] with h hh hdist γ
  by_cases hγ : γ ∈ K
  · simpa [compShiftContinuousMap, Real.dist_eq] using hdist γ hγ
  · have h1 : Φ (Γ.shift h γ) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
      hγ ⟨(-h, Γ.shift h γ), ⟨⟨by linarith [hh.2], by linarith [hh.1]⟩, hm⟩, Γ.shift_neg_shift h γ⟩
    have h0 : Φ γ = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
      hγ ⟨(0, γ), ⟨⟨by norm_num, by norm_num⟩, hm⟩, Γ.shift_zero γ⟩
    simp [h1, h0, hε]
/-- Supremum-norm convergence `⨆ γ : Γ, |Φ (Γ.shift h γ) - Φ γ| → 0` as `h → 0` for every
`Φ : C_c(Γ, ℝ)`. -/
theorem tendsto_sup_abs_comp_shift_sub {Y : Type*} [TopologicalSpace Y]
    (Γ : AdmissiblePathSpace Y) (Φ : C_c(Γ, ℝ)) :
    Tendsto (fun h : ℝ ↦ ⨆ γ : Γ, |Φ (Γ.shift h γ) - Φ γ|) (𝓝 0) (𝓝 0) := by
  by_cases hne : Nonempty Γ
  · have _ : Nonempty Γ := hne
    obtain ⟨C, hC⟩ := Φ.hasCompactSupport.exists_bound_of_continuous Φ.continuous
    have hbdd (h : ℝ) : BddAbove (range fun γ : Γ ↦ |Φ (Γ.shift h γ) - Φ γ|) := by
      refine ⟨2 * C, ?_⟩; rintro _ ⟨γ, rfl⟩; dsimp only
      have h1 : |Φ (Γ.shift h γ)| ≤ C := by simpa [Real.norm_eq_abs] using hC (Γ.shift h γ)
      have h2 : |Φ γ| ≤ C := by simpa [Real.norm_eq_abs] using hC γ
      have htri : |Φ (Γ.shift h γ) - Φ γ| ≤ |Φ (Γ.shift h γ)| + |Φ γ| := by
        simpa using abs_sub_le (Φ (Γ.shift h γ)) 0 (Φ γ)
      linarith
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [eventually_abs_comp_shift_sub_lt Γ Φ (half_pos hε)] with h hh
    have hnonneg : 0 ≤ ⨆ γ : Γ, |Φ (Γ.shift h γ) - Φ γ| :=
      le_trans (abs_nonneg _) (le_ciSup (hbdd h) (Classical.arbitrary Γ))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact lt_of_le_of_lt (ciSup_le fun γ ↦ (hh γ).le) (half_lt_self hε)
  · have _ : IsEmpty Γ := not_nonempty_iff.mp hne; simp

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [WeaklyLocallyCompactSpace Y]
  [SecondCountableTopology Y]

/-- Pushforward `(b_h)_# : VagueProb Γ → VagueProb Γ` along `Γ.shift h`. -/
def vagueProbShift (Γ : AdmissiblePathSpace Y) (h : ℝ) (ν : VagueProb Γ) : VagueProb Γ :=
  let _ : IsProbabilityMeasure (ν.toMeasure.map (Γ.shift h)) :=
    ⟨by rw [Measure.map_apply (Γ.measurable_shift h) .univ, preimage_univ, measure_univ]⟩
  VagueProb.ofMeasure (ν.toMeasure.map (Γ.shift h))
/-- Definitional unfolding of `vagueProbShift`. -/
theorem vagueProbShift_def (Γ : AdmissiblePathSpace Y) (h : ℝ) (ν : VagueProb Γ) :
    vagueProbShift Γ h ν =
      (let _ : IsProbabilityMeasure (ν.toMeasure.map (Γ.shift h)) :=
        ⟨by rw [Measure.map_apply (Γ.measurable_shift h) .univ, preimage_univ, measure_univ]⟩
      VagueProb.ofMeasure (ν.toMeasure.map (Γ.shift h))) := rfl
/-- Underlying measure of `vagueProbShift Γ h ν`. -/
@[simp] theorem toMeasure_vagueProbShift {Γ : AdmissiblePathSpace Y} {h : ℝ} {ν : VagueProb Γ} :
    (vagueProbShift Γ h ν).toMeasure = ν.toMeasure.map (Γ.shift h) := rfl
/-- Identity action of `vagueProbShift` at `h = 0`. -/
@[simp] theorem vagueProbShift_zero (Γ : AdmissiblePathSpace Y) (ν : VagueProb Γ) :
    vagueProbShift Γ 0 ν = ν := by ext1; simp [show Γ.shift 0 = id from funext (Γ.shift_zero)]
/-- Additive action `vagueProbShift Γ (h₁ + h₂) ν = vagueProbShift Γ h₁ (vagueProbShift Γ h₂ ν)`. -/
theorem vagueProbShift_add (Γ : AdmissiblePathSpace Y) (h₁ h₂ : ℝ) (ν : VagueProb Γ) :
    vagueProbShift Γ (h₁ + h₂) ν = vagueProbShift Γ h₁ (vagueProbShift Γ h₂ ν) := by
  ext1; rw [toMeasure_vagueProbShift, toMeasure_vagueProbShift, toMeasure_vagueProbShift,
    Measure.map_map (Γ.measurable_shift h₁) (Γ.measurable_shift h₂)]
  congr 1; funext γ; exact Γ.shift_add h₁ h₂ γ
/-- Pushing `ν` concentrated on `{γ(s) = x}` along `Γ.shift h` concentrates on `{γ(s + h) = x}`. -/
theorem vagueProbShift_evalAt_compl_null (Γ : AdmissiblePathSpace Y) (s h : ℝ) (x : Y)
    (ν : VagueProb Γ) (hν : ν.toMeasure (Γ.evalAt s ⁻¹' {x})ᶜ = 0) :
    (vagueProbShift Γ h ν).toMeasure (Γ.evalAt (s + h) ⁻¹' {x})ᶜ = 0 := by
  rw [toMeasure_vagueProbShift, Measure.map_apply (Γ.measurable_shift h)
    (isClosed_singleton.preimage (Γ.continuous_evalAt (s + h))).measurableSet.compl]
  have hpre : Γ.shift h ⁻¹' (Γ.evalAt (s + h) ⁻¹' {x})ᶜ = (Γ.evalAt s ⁻¹' {x})ᶜ := by
    ext γ; simp [add_sub_cancel_right]
  rwa [hpre]

/-- Equivariance `(b_h)_# (M_{s, x} ν) = M_{s + h, x} ((b_h)_# ν)` of the fiber Markov operator
under time shifts. -/
theorem vagueProbShift_fiberMarkovOp (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (s h : ℝ) (x : Y) (ν : VagueProb Γ) (hν : ν.toMeasure (Γ.evalAt s ⁻¹' {x})ᶜ = 0) :
    vagueProbShift Γ h (fiberMarkovOp Γ hΓ s x ν hν) =
      fiberMarkovOp Γ hΓ (s + h) x (vagueProbShift Γ h ν)
        (vagueProbShift_evalAt_compl_null Γ s h x ν hν) := by
  ext1
  let g₁ := shiftRestriction Γ h (I := Iic s) (J := Iic (s + h)) fun _ ht ↦ sub_le_iff_le_add.mpr ht
  let g₂ := shiftRestriction Γ h (I := Ici s) (J := Ici (s + h)) fun _ ht ↦ le_sub_iff_add_le.mpr ht
  have hg₁ : Measurable g₁ := measurable_shiftRestriction _ _ _
  have hg₂ : Measurable g₂ := measurable_shiftRestriction _ _ _
  have _ := isProbabilityMeasure_map_of_measurable (μ := ν.toMeasure)
    (measurable_restrictTo Γ (Ici s))
  have hcomm : splitAt Γ (s + h) ∘ Γ.shift h = Prod.map g₁ g₂ ∘ splitAt Γ s := by
    ext γ ⟨t, ht⟩ <;> rfl
  have hmap₁ : (ν.toMeasure.map (restrictTo Γ (Iic s))).map g₁ =
      (vagueProbShift Γ h ν).toMeasure.map (restrictTo Γ (Iic (s + h))) := by
    rw [toMeasure_vagueProbShift, Measure.map_map hg₁ (measurable_restrictTo Γ _),
      Measure.map_map (measurable_restrictTo Γ _) (Γ.measurable_shift h)]; rfl
  have hmap₂ : (ν.toMeasure.map (restrictTo Γ (Ici s))).map g₂ =
      (vagueProbShift Γ h ν).toMeasure.map (restrictTo Γ (Ici (s + h))) := by
    rw [toMeasure_vagueProbShift, Measure.map_map hg₂ (measurable_restrictTo Γ _),
      Measure.map_map (measurable_restrictTo Γ _) (Γ.measurable_shift h)]; rfl
  rw [toMeasure_vagueProbShift, toMeasure_fiberMarkovOp, toMeasure_fiberMarkovOp,
    markovTensorAt_def, markovTensorAt_def, ← hmap₁, ← hmap₂]
  exact (tensorThrough_map_map (injective_splitAt Γ s) (comap_splitAt_eq Γ s)
    (comap_splitAt_eq Γ (s + h)) hg₁ hg₂ (Γ.measurable_shift h) hcomm _ _
    (markovTensorAt_hsupp hΓ s (map_restrictTo_fiber_null le_rfl hν)
      (map_restrictTo_fiber_null le_rfl hν))).symm

private def compShiftCompactlySupported (Γ : AdmissiblePathSpace Y) (h : ℝ)
    (Φ : C_c(Γ, ℝ)) : C_c(Γ, ℝ) where
  toFun γ := Φ (Γ.shift h γ)
  continuous_toFun := Φ.continuous.comp (Γ.continuous_shift h)
  hasCompactSupport' := by
    have hK : IsCompact (Γ.shift (-h) '' tsupport (Φ : Γ → ℝ)) :=
      Φ.hasCompactSupport.image (Γ.continuous_shift (-h))
    exact hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun γ hγ ↦ ⟨Γ.shift h γ, subset_tsupport _ hγ, Γ.shift_neg_shift h γ⟩) hK.isClosed)
/-- Vague continuity of the time-shift pushforward `vagueProbShift Γ h` on `VagueProb Γ`. -/
@[fun_prop] theorem continuous_vagueProbShift (Γ : AdmissiblePathSpace Y) (h : ℝ) :
    Continuous (vagueProbShift Γ h) := by
  refine continuous_iff_continuousAt.mpr fun ν₀ ↦ VagueProb.tendsto_iff.mpr fun Φ ↦ ?_
  have hint (ν : VagueProb Γ) : ∫ γ, Φ γ ∂(vagueProbShift Γ h ν).toMeasure =
      ∫ γ, compShiftCompactlySupported Γ h Φ γ ∂ν.toMeasure := by
    rw [toMeasure_vagueProbShift,
      integral_map (Γ.measurable_shift h).aemeasurable (map_continuous Φ).aestronglyMeasurable]
    rfl
  simp_rw [hint]
  exact (VagueProb.continuous_integral (compShiftCompactlySupported Γ h Φ)).continuousAt

private lemma abs_integral_vagueProbShift_sub_le {Γ : AdmissiblePathSpace Y} (ν : VagueProb Γ)
    (Φ : C_c(Γ, ℝ)) (h : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hfg : ∀ γ : Γ, |Φ (Γ.shift h γ) - Φ γ| ≤ δ) :
    |(∫ γ, Φ γ ∂(vagueProbShift Γ h ν).toMeasure) - (∫ γ, Φ γ ∂ν.toMeasure)| ≤ δ := by
  rw [toMeasure_vagueProbShift,
    integral_map (Γ.measurable_shift h).aemeasurable (map_continuous Φ).aestronglyMeasurable]
  exact abs_integral_prob_le ν.toMeasure (compShiftCompactlySupported Γ h Φ).integrable
    Φ.integrable hδ hfg
/-- Vague convergence `vagueProbShift Γ h ν → ν` as `h → 0`. -/
theorem tendsto_vagueProbShift_zero (Γ : AdmissiblePathSpace Y) (ν : VagueProb Γ) :
    Tendsto (fun h : ℝ ↦ vagueProbShift Γ h ν) (𝓝 0) (𝓝 ν) := by
  rw [VagueProb.tendsto_iff]; intro Φ; rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_abs_comp_shift_sub_lt Γ Φ (half_pos hε)] with h hh
  rw [Real.dist_eq]
  exact lt_of_le_of_lt
    (abs_integral_vagueProbShift_sub_le ν Φ h (half_pos hε).le fun γ ↦ (hh γ).le)
    (half_lt_self hε)
/-- If `tseq i → t` in `ℝ` and `ν i → ν₀` vaguely in `VagueProb Γ`, then
`vagueProbShift Γ (t - tseq i) (ν i) → ν₀` vaguely. -/
theorem tendsto_vagueProbShift_sub_of_tendsto {Γ : AdmissiblePathSpace Y} {ι : Type*}
    {l : Filter ι} {tseq : ι → ℝ} {t : ℝ} {ν : ι → VagueProb Γ} {ν₀ : VagueProb Γ}
    (ht : Tendsto tseq l (𝓝 t)) (hν : Tendsto ν l (𝓝 ν₀)) :
    Tendsto (fun i ↦ vagueProbShift Γ (t - tseq i) (ν i)) l (𝓝 ν₀) := by
  rw [VagueProb.tendsto_iff]; intro Φ; rw [Metric.tendsto_nhds]; intro ε hε
  have h0 : Tendsto (fun i ↦ t - tseq i) l (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := t)).sub ht
  have hev_shift := h0.eventually (eventually_abs_comp_shift_sub_lt Γ Φ (half_pos hε))
  have hev_ν : ∀ᶠ i in l, |(∫ γ, Φ γ ∂(ν i).toMeasure) - (∫ γ, Φ γ ∂ν₀.toMeasure)| < ε / 2 := by
    simpa [Real.dist_eq] using
      Metric.tendsto_nhds.mp (VagueProb.tendsto_iff.mp hν Φ) (ε / 2) (half_pos hε)
  filter_upwards [hev_shift, hev_ν] with i his hiν
  rw [Real.dist_eq]
  linarith [abs_integral_vagueProbShift_sub_le (ν i) Φ (t - tseq i) (half_pos hε).le
    fun γ ↦ (his γ).le,
    abs_sub_le (∫ γ, Φ γ ∂(vagueProbShift Γ (t - tseq i) (ν i)).toMeasure)
      (∫ γ, Φ γ ∂(ν i).toMeasure) (∫ γ, Φ γ ∂ν₀.toMeasure)]

/-- Joint continuity of `fiberMarkovOp` along simultaneously converging times `tseq i → t`,
basepoints `xseq i → x₀`, and concentrated probability measures `ν i → ν₀`. -/
theorem tendsto_fiberMarkovOp_of_tendsto_time_point {Γ : AdmissiblePathSpace Y}
    (hΓ : Γ.IsGluingClosed) {ι : Type*} {l : Filter ι} {tseq : ι → ℝ} {t : ℝ}
    {xseq : ι → Y} {x₀ : Y} {ν : ι → VagueProb Γ} {ν₀ : VagueProb Γ}
    (hconc : ∀ i, (ν i).toMeasure (Γ.evalAt (tseq i) ⁻¹' {xseq i})ᶜ = 0)
    (hconc₀ : ν₀.toMeasure (Γ.evalAt t ⁻¹' {x₀})ᶜ = 0)
    (ht : Tendsto tseq l (𝓝 t)) (hx : Tendsto xseq l (𝓝 x₀)) (hν : Tendsto ν l (𝓝 ν₀)) :
    Tendsto (fun i ↦ fiberMarkovOp Γ hΓ (tseq i) (xseq i) (ν i) (hconc i)) l
      (𝓝 (fiberMarkovOp Γ hΓ t x₀ ν₀ hconc₀)) := by
  have hμ_conc (i : ι) :
      (vagueProbShift Γ (t - tseq i) (ν i)).toMeasure (Γ.evalAt t ⁻¹' {xseq i})ᶜ = 0 := by
    simpa [add_sub_cancel] using
      vagueProbShift_evalAt_compl_null Γ (tseq i) (t - tseq i) (xseq i) (ν i) (hconc i)
  have hfwd := tendsto_fiberMarkovOp_of_tendsto_point hΓ t hμ_conc hconc₀ hx
    (tendsto_vagueProbShift_sub_of_tendsto ht hν)
  have heq_shift (i : ι) :
      fiberMarkovOp Γ hΓ t (xseq i) (vagueProbShift Γ (t - tseq i) (ν i)) (hμ_conc i) =
        vagueProbShift Γ (t - tseq i) (fiberMarkovOp Γ hΓ (tseq i) (xseq i) (ν i) (hconc i)) :=
    (fiberMarkovOp_congr hΓ (add_sub_cancel (tseq i) t).symm rfl rfl _ _).trans
      (vagueProbShift_fiberMarkovOp Γ hΓ (tseq i) (t - tseq i) (xseq i) (ν i) (hconc i)).symm
  simp_rw [heq_shift] at hfwd
  have ht' : Tendsto (fun i ↦ 2 * t - tseq i) l (𝓝 t) := by
    simpa [two_mul] using (tendsto_const_nhds (x := 2 * t)).sub ht
  refine (tendsto_vagueProbShift_sub_of_tendsto ht' hfwd).congr fun i ↦ ?_
  rw [← vagueProbShift_add, show t - (2 * t - tseq i) + (t - tseq i) = 0 by ring,
    vagueProbShift_zero]
/-- Propagation of fiber Markov invariance along vague limits: if `ν n` is concentrated on
`Γ.evalAt (tseq n) ⁻¹' {x}` and fixed by `fiberMarkovOp Γ hΓ (tseq n) x` for every `n`, and if
`tseq n → t` and `ν n → ν₀` vaguely as `n → ∞`, then `ν₀` is concentrated on `Γ.evalAt t ⁻¹' {x}`
and fixed by `fiberMarkovOp Γ hΓ t x`. -/
theorem fiberMarkovOp_eq_self_of_tendsto {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed)
    {tseq : ℕ → ℝ} {t : ℝ} {x : Y} {ν : ℕ → VagueProb Γ} {ν₀ : VagueProb Γ}
    (hconc : ∀ n, (ν n).toMeasure (Γ.evalAt (tseq n) ⁻¹' {x})ᶜ = 0)
    (ht : Tendsto tseq atTop (𝓝 t)) (hν : Tendsto ν atTop (𝓝 ν₀))
    (hfix : ∀ n, fiberMarkovOp Γ hΓ (tseq n) x (ν n) (hconc n) = ν n)
    (hconc₀ : ν₀.toMeasure (Γ.evalAt t ⁻¹' {x})ᶜ = 0 :=
      evalAt_compl_null_of_tendsto ht tendsto_const_nhds hν (Eventually.of_forall hconc)) :
    fiberMarkovOp Γ hΓ t x ν₀ hconc₀ = ν₀ :=
  tendsto_nhds_unique
    ((tendsto_fiberMarkovOp_of_tendsto_time_point hΓ hconc hconc₀ ht tendsto_const_nhds hν).congr'
      (Eventually.of_forall fun n ↦ hfix n)) hν
/-- Bundled concentration and invariance form of `fiberMarkovOp_eq_self_of_tendsto`, asserting both
`ν₀.toMeasure (Γ.evalAt t ⁻¹' {x})ᶜ = 0` and `fiberMarkovOp Γ hΓ t x ν₀ hconc₀ = ν₀`. -/
theorem exists_fiberMarkovOp_eq_self_of_tendsto {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed)
    {tseq : ℕ → ℝ} {t : ℝ} {x : Y} {ν : ℕ → VagueProb Γ} {ν₀ : VagueProb Γ}
    (hconc : ∀ n, (ν n).toMeasure (Γ.evalAt (tseq n) ⁻¹' {x})ᶜ = 0)
    (ht : Tendsto tseq atTop (𝓝 t)) (hν : Tendsto ν atTop (𝓝 ν₀))
    (hfix : ∀ n, fiberMarkovOp Γ hΓ (tseq n) x (ν n) (hconc n) = ν n) :
    ∃ hconc₀ : ν₀.toMeasure (Γ.evalAt t ⁻¹' {x})ᶜ = 0,
      fiberMarkovOp Γ hΓ t x ν₀ hconc₀ = ν₀ :=
  let hconc₀ := evalAt_compl_null_of_tendsto ht tendsto_const_nhds hν (Eventually.of_forall hconc)
  ⟨hconc₀, fiberMarkovOp_eq_self_of_tendsto hΓ hconc ht hν hfix hconc₀⟩

end TimeShiftAndMarkovLimit

end Papers.arxiv_2605_29036

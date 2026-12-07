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

public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Papers.arxiv_2605_29036.DisintegrationClass

import PaperLib.MeasureTheory.Measure.VagueCompactness

/-!
# The Disintegration Map `δ` and Continuous Disintegrations `𝒳_μ`

Formalization of Sections 6.2 and 6.3 (`\label{subsec_C_c(R;Z_mu)}`, and
`\label{subsec_uniform_C_c(R;X_mu)}`, plus the first half of
`\label{lem_iota*}`) of Jules Pitcho, *On the existence of Markovian measures on continuous paths*
(`arXiv:2605.29036v2`): uniform continuity and range compactness of the disintegration map
`disintegrationMap Γ μ` (`δ`) from `MuInvariantMeasure Γ μ` to `C(ℝ, DisintegrationClass Γ μ)`, and
the compact-convergence space `ContinuousDisintegration Γ μ` (`𝒳_μ`) with its uniformly continuous
injective canonical maps `canonicalInjection` (`ι`) and `compCanonicalInjection` (`ι*`).

## Main declarations

- **The disintegration map `δ`**: `disintegrationAt`,
  `disintegrationAt_eq_of_isRadonDisintegration`, `integral_testIntegral_disintegrationAt`,
  `uniformContinuous_disintegrationAt`, `equicontinuousOn_disintegrationAt`, `disintegrationMap`,
  `uniformContinuous_disintegrationMap`, `continuous_disintegrationMap`,
  `isCompact_range_disintegrationMap`, `isCompact_closure_range_disintegrationMap`,
  `totallyBounded_range_disintegrationMap`.
- **Continuous disintegrations `𝒳_μ`, `ι`, and `ι*`**: `ContinuousDisintegration`,
  `instIsCountablyGeneratedUniformityContinuousDisintegration`,
  `instSecondCountableTopologyContinuousDisintegration`,
  `metrizableSpace_continuousDisintegration`,
  `metrizableSpace_continuousMap_continuousDisintegration`, `canonicalInjection`,
  `injective_canonicalInjection`, `uniformEquicontinuous_testIntegral_of_common_compact_support`,
  `uniformContinuous_testIntegral_comp_canonicalInjection`,
  `uniformContinuous_canonicalInjection`, `continuous_canonicalInjection`,
  `compCanonicalInjection`, `uniformContinuous_compCanonicalInjection`,
  `continuous_compCanonicalInjection`, `injective_compCanonicalInjection`.
- **Equicontinuity counterexample**:
  `not_equicontinuous_testIntegral_comp_canonicalInjection_lipschitz`,
  `not_uniformEquicontinuous_testIntegral_comp_canonicalInjection_lipschitz`.

## Source correspondence

Source: `markov_measure_v4.tex` (`arXiv:2605.29036v2`).

- Section 6.2: `disintegrationAt`,
  `disintegrationMap`, `uniformContinuous_disintegrationMap`,
  `isCompact_closure_range_disintegrationMap`, `totallyBounded_range_disintegrationMap`.
- Section 6.3:
  `ContinuousDisintegration`, `canonicalInjection`, `injective_canonicalInjection`,
  `uniformEquicontinuous_testIntegral_of_common_compact_support`,
  `uniformContinuous_canonicalInjection`,
  `not_equicontinuous_testIntegral_comp_canonicalInjection_lipschitz`.
- Section 6.5 (`\label{lem_iota*}`, part 1): `compCanonicalInjection`,
  `uniformContinuous_compCanonicalInjection`, `continuous_compCanonicalInjection`,
  `injective_compCanonicalInjection`.

## Formalization Notes

- In `markov_measure_v4.tex` (`arXiv:2605.29036v2`,
  lines 1736–1766),
  `{ℐ_φ ∘ ι : 𝒳_μ → 𝒫(Γ)}_{φ ∈ 𝒯}` is stated to be uniformly equicontinuous by fixing one compact
  `K ⊆ supp μ` and restricting `∫ · φ dμ` to `K` for all `φ ∈ 𝒯`. On `Y = ℝ`, `μ = volume`,
  `Γ = lipschitzPathSpace 1`, no compact set contains all supports in an `L¹(volume)`-dense `𝒯`,
  and `{ℐ_ψ ∘ ι}_{ψ ∈ 𝒯}` fails even pointwise equicontinuity on `𝒳_μ`
  (`not_equicontinuous_testIntegral_comp_canonicalInjection_lipschitz`). Uniform equicontinuity
  holds on any subfamily supported in a common compact `K ⊆ Y`
  (`uniformEquicontinuous_testIntegral_of_common_compact_support`), and individual uniform
  continuity (`uniformContinuous_testIntegral_comp_canonicalInjection`) yields uniform continuity
  of `ι : 𝒳_μ → 𝒵_μ` (`\label{lem_canonic_inject_cont}`, `uniformContinuous_canonicalInjection`)
  unconditionally.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_29036

open MeasureTheory ProbabilityTheory Filter Function Set TopologicalSpace Topology
  CompactlySupportedContinuousMap
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported Uniformity

private lemma abs_sub_three_le (a b c d : ℝ) : |a - d| ≤ |a - b| + |b - c| + |d - c| := by
  have h1 := abs_sub_le a b d; have h2 := abs_sub_le b c d; rw [abs_sub_comm c d] at h2; linarith

/-! ### 1. The Disintegration Map `δ : MuInvariantMeasure Γ μ → C(ℝ, DisintegrationClass Γ μ)` -/

section DisintegrationMapSection

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Chosen raw disintegration representative of `η ∈ ℳ_μ(Γ)` along `Γ.evalAt t`. -/
def MuInvariantMeasure.rawDisintegrationAt {Γ : AdmissiblePathSpace Y} {μ : VagueRadon Y}
    (η : MuInvariantMeasure Γ μ) (t : ℝ) : RawDisintegration Γ μ :=
  @dite _ (Nonempty μ.toMeasure.support) (Classical.propDecidable _)
    (fun hne ↦
      let x₀ : μ.toMeasure.support := Classical.choice hne
      let _ : Nonempty Γ := ⟨(η.nonempty_fiber_of_mem_support t x₀.2).1.some⟩
      let h := exists_isRadonDisintegration_on_range (Γ.continuous_evalAt t) (η.map_evalAt t)
      let κ : Kernel Y Γ := Classical.choose h
      have hspec := Classical.choose_spec h
      have _ : IsMarkovKernel κ := hspec.1.isMarkovKernel
      ⟨fun x ↦ VagueProb.ofMeasure (κ x.1),
        (VagueProb.measurable_of_isMarkovKernel κ).comp measurable_subtype_coe,
        ⟨t, fun x ↦ hspec.2 x.1 (η.support_subset_range_evalAt t x.2)⟩⟩)
    (fun hne ↦
      have _ : IsEmpty μ.toMeasure.support := not_nonempty_iff.mp hne
      ⟨isEmptyElim, Measurable.of_discrete, ⟨t, isEmptyElim⟩⟩)

private lemma rawDisintegrationAt_ae_eq {Γ : AdmissiblePathSpace Y} {μ : VagueRadon Y}
    (η : MuInvariantMeasure Γ μ) (t : ℝ) {κ : Kernel Y Γ}
    (hκ : IsRadonDisintegration (Γ.evalAt t) η.toMeasure μ.toMeasure κ) :
    ∀ᵐ x ∂(μ.toMeasure.comap Subtype.val),
      ((η.rawDisintegrationAt t) x).toMeasure = κ x.1 := by
  by_cases hne : Nonempty μ.toMeasure.support
  · let x₀ : μ.toMeasure.support := Classical.choice hne
    let _ : Nonempty Γ := ⟨(η.nonempty_fiber_of_mem_support t x₀.2).1.some⟩
    let hex := exists_isRadonDisintegration_on_range (Γ.continuous_evalAt t) (η.map_evalAt t)
    have hae_Y : Classical.choose hex =ᵐ[μ.toMeasure] κ :=
      (Classical.choose_spec hex).1.ae_eq (Γ.measurable_evalAt t) hκ
    refine (ae_support_comap_of_ae hae_Y).mono fun x hx ↦ ?_
    simpa [MuInvariantMeasure.rawDisintegrationAt, hne] using hx
  · have _ : IsEmpty μ.toMeasure.support := not_nonempty_iff.mp hne
    exact Eventually.of_forall isEmptyElim

/-- Disintegration class `η_t ∈ DisintegrationClass Γ μ` of `η ∈ ℳ_μ(Γ)` along `Γ.evalAt t`. -/
def disintegrationAt (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) (t : ℝ)
    (η : MuInvariantMeasure Γ μ) : DisintegrationClass Γ μ :=
  ⟦η.rawDisintegrationAt t⟧

theorem disintegrationAt_def (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) (t : ℝ)
    (η : MuInvariantMeasure Γ μ) :
    disintegrationAt Γ μ t η = ⟦η.rawDisintegrationAt t⟧ := rfl

/-- Uniqueness characterization of `disintegrationAt` via `IsRadonDisintegration`. -/
theorem disintegrationAt_eq_of_isRadonDisintegration {Γ : AdmissiblePathSpace Y}
    {μ : VagueRadon Y} {t : ℝ} {η : MuInvariantMeasure Γ μ} {κ : Kernel Y Γ}
    (hκ : IsRadonDisintegration (Γ.evalAt t) η.toMeasure μ.toMeasure κ)
    {ν : RawDisintegration Γ μ}
    (hν : ∀ᵐ x ∂(μ.toMeasure.comap Subtype.val), (ν x).toMeasure = κ x.1) :
    disintegrationAt Γ μ t η = ⟦ν⟧ := by
  apply Quotient.sound; rw [RawDisintegration.equiv_iff, RawDisintegration.aeEq_iff]
  exact ((rawDisintegrationAt_ae_eq η t hκ).and hν).mono fun x ⟨hx1, hx2⟩ ↦
    VagueProb.ext (hx1.trans hx2.symm)

/-- Direct integration identity `∫ Φ d(ℐ_φ(η_t)) = ∫ Φ(γ) φ(γ(t)) dη(γ)`. -/
theorem integral_testIntegral_disintegrationAt {Γ : AdmissiblePathSpace Y} {μ : VagueRadon Y}
    (φ : TestDensity μ) (t : ℝ) (η : MuInvariantMeasure Γ μ) (Φ : C_c(Γ, ℝ)) :
    ∫ γ, Φ γ ∂(testIntegral φ (disintegrationAt Γ μ t η)).toMeasure =
      ∫ γ, Φ γ * φ.1 (Γ.evalAt t γ) ∂η.toMeasure := by
  have hμ_ne : μ.toMeasure ≠ 0 := fun h0 ↦ by
    have h1 : ∫ y, φ.1 y ∂(0 : Measure Y) = 1 := h0 ▸ φ.integral_eq_one
    simp at h1
  have hne : Nonempty μ.toMeasure.support := (Measure.nonempty_support hμ_ne).to_subtype
  let x₀ : μ.toMeasure.support := Classical.choice hne
  have _ : Nonempty Γ := ⟨(η.nonempty_fiber_of_mem_support t x₀.2).1.some⟩
  obtain ⟨κ, hdis, -⟩ :=
    exists_isRadonDisintegration_on_range (Γ.continuous_evalAt t) (η.map_evalAt t)
  have _ : IsMarkovKernel κ := hdis.isMarkovKernel
  rw [disintegrationAt_def,
    integral_testIntegral_of_kernel φ (rawDisintegrationAt_ae_eq η t hdis) Φ]
  let Ψ : C_c(Γ, ℝ) := Φ * Γ.compEvalAt t φ.1
  change ∫ y, (∫ γ, Φ γ ∂(κ y)) * φ.1 y ∂μ.toMeasure = ∫ γ, Ψ γ ∂η.toMeasure
  rw [hdis.integral_eq Ψ.integrable]
  refine integral_congr_ae (hdis.ae_fiber_compl_null.mono fun y hy ↦ ?_)
  dsimp only
  rw [← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hy] with γ hγ
  have hγ' : Γ.evalAt t γ = y := not_not.mp hγ
  dsimp only [Ψ, CompactlySupportedContinuousMap.coe_mul, Pi.mul_apply,
    AdmissiblePathSpace.compEvalAt_apply]
  rw [hγ']

/-- Uniform continuity of `η ↦ disintegrationAt Γ μ t η` at each fixed time `t : ℝ`. -/
theorem uniformContinuous_disintegrationAt (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y)
    (t : ℝ) : UniformContinuous (fun η : MuInvariantMeasure Γ μ ↦ disintegrationAt Γ μ t η) := by
  refine uniformContinuous_iInf_rng.mpr fun φ ↦ ?_
  rw [uniformContinuous_iff_le_comap, ← UniformSpace.comap_comap, ← uniformContinuous_iff_le_comap]
  intro u hu
  obtain ⟨J, α, hα, hJ⟩ := VagueProb.mem_uniformity_iff.mp hu
  classical
  let J' : Finset C_c(Γ, ℝ) := J.image (fun Φ ↦ Φ * Γ.compEvalAt t φ.1)
  have hW := VagueRadon.mem_uniformity_iff.mpr ⟨J', α, hα, Subset.rfl⟩
  refine Filter.mem_map.mpr (Filter.mem_of_superset (Filter.mem_comap.mpr ⟨_, hW, fun _ h ↦ h⟩) ?_)
  rintro ⟨η₁, η₂⟩ h12
  refine hJ fun Φ hΦ ↦ ?_
  dsimp only [Prod.map_apply, Function.comp_apply]
  rw [integral_testIntegral_disintegrationAt, integral_testIntegral_disintegrationAt]
  exact h12 (Φ * Γ.compEvalAt t φ.1) (Finset.mem_image.mpr ⟨Φ, hΦ, rfl⟩)

private lemma uniform_time_continuity_integral_disintegrationAt (Γ : AdmissiblePathSpace Y)
    (μ : VagueRadon Y) {I : Set ℝ} (hI : IsCompact I) (φ : TestDensity μ) (Φ : C_c(Γ, ℝ))
    {α : ℝ} (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t₁ ∈ I, ∀ t₂ ∈ I, dist t₁ t₂ < δ → ∀ η : MuInvariantMeasure Γ μ,
      |(∫ γ, Φ γ ∂(testIntegral φ (disintegrationAt Γ μ t₁ η)).toMeasure) -
        (∫ γ, Φ γ ∂(testIntegral φ (disintegrationAt Γ μ t₂ η)).toMeasure)| < α := by
  let K : Set Γ := tsupport (Φ : Γ → ℝ)
  have hK : IsCompact K := Φ.hasCompactSupport
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp hI
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let G : C(I, C(K, ℝ)) :=
    ⟨fun t ↦ ⟨fun γ ↦ Φ γ.1 * φ.1 (Γ.evalAt t.1 γ.1),
        (Φ.continuous.comp continuous_subtype_val).mul
          (φ.1.continuous.comp ((Γ.continuous_evalAt t.1).comp continuous_subtype_val))⟩,
      ContinuousMap.continuous_of_continuous_uncurry _ <|
        (Φ.continuous.comp (continuous_subtype_val.comp continuous_snd)).mul <|
          φ.1.continuous.comp (continuous_eval.comp
            ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).prodMk
              (continuous_subtype_val.comp continuous_fst)))⟩
  let L : Set Y := Γ.evalAt 0 '' K
  have hL : IsCompact L := hK.image (Γ.continuous_evalAt 0)
  let M : ℝ := (μ.toMeasure L).toReal + 1
  have hM_pos : 0 < M := by positivity
  let ε : ℝ := α / M
  have hε_pos : 0 < ε := div_pos hα hM_pos
  have hEnt : {fg : C(K, ℝ) × C(K, ℝ) | ∀ γ : K, dist (fg.1 γ) (fg.2 γ) < ε} ∈ 𝓤 C(K, ℝ) :=
    ContinuousMap.hasBasis_compactConvergenceUniformity_of_compact.mem_of_mem
      (Metric.dist_mem_uniformity hε_pos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformity_basis_dist.mem_iff.mp
    (Filter.mem_map.mp (CompactSpace.uniformContinuous_of_continuous G.continuous hEnt))
  refine ⟨δ, hδ_pos, fun t₁ ht₁ t₂ ht₂ hdist η ↦ ?_⟩
  have hηK : η.toMeasure K ≤ μ.toMeasure L := by
    calc η.toMeasure K ≤ η.toMeasure (Γ.evalAt 0 ⁻¹' L) := measure_mono (subset_preimage_image _ _)
      _ = (η.toMeasure.map (Γ.evalAt 0)) L :=
          (Measure.map_apply (Γ.measurable_evalAt 0) hL.isClosed.measurableSet).symm
      _ = μ.toMeasure L := by rw [η.map_evalAt 0]
  rw [integral_testIntegral_disintegrationAt, integral_testIntegral_disintegrationAt]
  let f₁ : C_c(Γ, ℝ) := Φ * Γ.compEvalAt t₁ φ.1
  let f₂ : C_c(Γ, ℝ) := Φ * Γ.compEvalAt t₂ φ.1
  have hpt_all (γ : Γ) : |f₁ γ - f₂ γ| ≤ ε := by
    by_cases hγ : γ ∈ K
    · have hpair : ((⟨t₁, ht₁⟩ : I), (⟨t₂, ht₂⟩ : I)) ∈ {p : I × I | dist p.1 p.2 < δ} := hdist
      have hlt : dist (G ⟨t₁, ht₁⟩ ⟨γ, hγ⟩) (G ⟨t₂, ht₂⟩ ⟨γ, hγ⟩) < ε := hδ hpair ⟨γ, hγ⟩
      rw [Real.dist_eq] at hlt
      exact (show |f₁ γ - f₂ γ| < ε from hlt).le
    · simp [f₁, f₂, image_eq_zero_of_notMem_tsupport hγ, hε_pos.le]
  calc |(∫ γ, f₁ γ ∂η.toMeasure) - (∫ γ, f₂ γ ∂η.toMeasure)|
      ≤ ε * (η.toMeasure K).toReal :=
        abs_integral_sub_le_of_tsupport_subset hK tsupport_mul_subset_left
          tsupport_mul_subset_left hpt_all
    _ ≤ ε * (μ.toMeasure L).toReal :=
        mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hL.measure_lt_top.ne hηK) hε_pos.le
    _ < ε * M := mul_lt_mul_of_pos_left (lt_add_one _) hε_pos
    _ = α := div_mul_cancel₀ α hM_pos.ne'

private lemma uniform_time_entourage_disintegrationAt (Γ : AdmissiblePathSpace Y)
    (μ : VagueRadon Y) {I : Set ℝ} (hI : IsCompact I) {U : Set (DisintegrationClass Γ μ × _)}
    (hU : U ∈ 𝓤 (DisintegrationClass Γ μ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t₁ ∈ I, ∀ t₂ ∈ I, dist t₁ t₂ < δ → ∀ η : MuInvariantMeasure Γ μ,
      (disintegrationAt Γ μ t₁ η, disintegrationAt Γ μ t₂ η) ∈ U := by
  rw [uniformity_disintegrationClass_eq] at hU
  rcases Filter.mem_iInf.mp hU with ⟨s, hs_fin, V, hV, hinter⟩
  have h_each (φ : s) : ∃ δ > 0, ∀ t₁ ∈ I, ∀ t₂ ∈ I, dist t₁ t₂ < δ →
      ∀ η : MuInvariantMeasure Γ μ,
        (disintegrationAt Γ μ t₁ η, disintegrationAt Γ μ t₂ η) ∈ V φ := by
    obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.mp (hV φ)
    obtain ⟨J, α, hα, hJ⟩ := VagueProb.mem_uniformity_iff.mp hW
    choose δ hδ_pos hδ_est using fun Φ : {Φ // Φ ∈ J} ↦
      uniform_time_continuity_integral_disintegrationAt Γ μ hI φ.1 Φ.1 hα
    by_cases hJne : J.Nonempty
    · classical
      let δ_min : ℝ := J.attach.inf' (Finset.attach_nonempty_iff.mpr hJne) δ
      have hmin_pos : 0 < δ_min := (Finset.lt_inf'_iff _).mpr fun Φ _ ↦ hδ_pos Φ
      refine ⟨δ_min, hmin_pos, fun t₁ ht₁ t₂ ht₂ hd η ↦ hWV (hJ fun Φ hΦ ↦ ?_)⟩
      exact hδ_est ⟨Φ, hΦ⟩ t₁ ht₁ t₂ ht₂
        (hd.trans_le (Finset.inf'_le δ (Finset.mem_attach J ⟨Φ, hΦ⟩))) η
    · refine ⟨1, one_pos, fun _ _ _ _ _ _ ↦ hWV (hJ fun Φ hΦ ↦ absurd ⟨Φ, hΦ⟩ hJne)⟩
  choose δφ hδφ_pos hδφ_est using h_each
  let _ : Fintype s := hs_fin.fintype
  by_cases hsne : (Finset.univ : Finset s).Nonempty
  · refine ⟨Finset.univ.inf' hsne δφ, (Finset.lt_inf'_iff _).mpr fun φ _ ↦ hδφ_pos φ,
      fun t₁ ht₁ t₂ ht₂ hd η ↦ hinter ▸ mem_iInter.mpr fun φ ↦
        hδφ_est φ t₁ ht₁ t₂ ht₂ (hd.trans_le (Finset.inf'_le δφ (Finset.mem_univ φ))) η⟩
  · refine ⟨1, one_pos, fun _ _ _ _ _ _ ↦ hinter ▸ mem_iInter.mpr fun φ ↦
      absurd ⟨φ, Finset.mem_univ φ⟩ hsne⟩

/-- Equicontinuity on every compact `I ⊆ ℝ` of `t ↦ disintegrationAt Γ μ t η` uniformly in `η`. -/
theorem equicontinuousOn_disintegrationAt (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y)
    {I : Set ℝ} (hI : IsCompact I) :
    EquicontinuousOn (fun (η : MuInvariantMeasure Γ μ) (t : ℝ) ↦ disintegrationAt Γ μ t η) I := by
  intro t₀ ht₀ U hU
  obtain ⟨δ, hδ_pos, hδ⟩ := uniform_time_entourage_disintegrationAt Γ μ hI hU
  filter_upwards [inter_mem_nhdsWithin I (Metric.ball_mem_nhds t₀ hδ_pos)] with t ⟨htI, htb⟩ η
  rw [Metric.mem_ball, dist_comm] at htb
  exact hδ t₀ ht₀ t htI htb η

/-- Continuity of `t ↦ disintegrationAt Γ μ t η` for every `η : MuInvariantMeasure Γ μ`. -/
@[fun_prop] theorem continuous_disintegrationAt (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y)
    (η : MuInvariantMeasure Γ μ) :
    Continuous (fun t : ℝ ↦ disintegrationAt Γ μ t η) := by
  rw [continuous_iff_continuousAt]; intro t₀
  have hK : Icc (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have heq := equicontinuousOn_disintegrationAt Γ μ (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1))
    t₀ ⟨by linarith, by linarith⟩
  rw [ContinuousAt, tendsto_iff_forall_eventually_mem]; intro S hS
  obtain ⟨U, hU, hUS⟩ := UniformSpace.mem_nhds_iff.mp hS
  have hUsym : Prod.swap ⁻¹' U ∈ 𝓤 (DisintegrationClass Γ μ) := symm_le_uniformity hU
  filter_upwards [hK, eventually_nhdsWithin_iff.mp (heq _ hUsym)] with t htI ht
  exact hUS (ht htI η)

/-- The disintegration map `δ : MuInvariantMeasure Γ μ → C(ℝ, DisintegrationClass Γ μ)`. -/
def disintegrationMap (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y)
    (η : MuInvariantMeasure Γ μ) : C(ℝ, DisintegrationClass Γ μ) :=
  ⟨fun t ↦ disintegrationAt Γ μ t η, continuous_disintegrationAt Γ μ η⟩
theorem disintegrationMap_def (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y)
    (η : MuInvariantMeasure Γ μ) :
    disintegrationMap Γ μ η =
      ⟨fun t ↦ disintegrationAt Γ μ t η, continuous_disintegrationAt Γ μ η⟩ := rfl
@[simp] theorem disintegrationMap_apply (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y)
    (η : MuInvariantMeasure Γ μ) (t : ℝ) :
    disintegrationMap Γ μ η t = disintegrationAt Γ μ t η := rfl

/-- Uniform continuity of `disintegrationMap Γ μ` (`δ`). -/
theorem uniformContinuous_disintegrationMap (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) :
    UniformContinuous (disintegrationMap Γ μ) := by
  refine ((𝓤 _).basis_sets.uniformContinuous_iff
    ContinuousMap.hasBasis_compactConvergenceUniformity).mpr ?_
  rintro ⟨I, U⟩ ⟨hI, hU⟩
  rcases comp_comp_symm_mem_uniformity_sets hU with ⟨V, hV, hVsymm, hVU⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := uniform_time_entourage_disintegrationAt Γ μ hI hV
  obtain ⟨F, hFI, hF_fin, hcov⟩ :=
    hI.totallyBounded.exists_subset (Metric.dist_mem_uniformity hδ_pos)
  have hE : (⋂ t₀ ∈ F, (Prod.map (disintegrationAt Γ μ t₀) (disintegrationAt Γ μ t₀)) ⁻¹' V) ∈
      𝓤 (MuInvariantMeasure Γ μ) :=
    (Filter.biInter_mem hF_fin).mpr fun t₀ _ ↦ uniformContinuous_disintegrationAt Γ μ t₀ hV
  refine ⟨_, hE, fun η₁ η₂ h12 t htI ↦ ?_⟩
  obtain ⟨t₀, ht₀F, htb⟩ := mem_iUnion₂.mp (hcov htI)
  have h1 : (disintegrationAt Γ μ t η₁, disintegrationAt Γ μ t₀ η₁) ∈ V :=
    hδ t htI t₀ (hFI ht₀F) htb η₁
  have h2 : (disintegrationAt Γ μ t₀ η₁, disintegrationAt Γ μ t₀ η₂) ∈ V :=
    mem_iInter₂.mp h12 t₀ ht₀F
  have h3 : (disintegrationAt Γ μ t₀ η₂, disintegrationAt Γ μ t η₂) ∈ V :=
    SetRel.symm V (hδ t htI t₀ (hFI ht₀F) htb η₂)
  exact hVU (SetRel.prodMk_mem_comp (SetRel.prodMk_mem_comp h1 h2) h3)

/-- Continuity of `disintegrationMap Γ μ` (`δ`). -/
@[fun_prop] theorem continuous_disintegrationMap (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) :
    Continuous (disintegrationMap Γ μ) :=
  (uniformContinuous_disintegrationMap Γ μ).continuous
/-- Compactness of `Set.range (disintegrationMap Γ μ)` in `C(ℝ, DisintegrationClass Γ μ)`. -/
theorem isCompact_range_disintegrationMap (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) :
    IsCompact (Set.range (disintegrationMap Γ μ)) :=
  isCompact_range (continuous_disintegrationMap Γ μ)
/-- Precompactness (`IsCompact (closure ...)`) of `Set.range (disintegrationMap Γ μ)`. -/
theorem isCompact_closure_range_disintegrationMap (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) :
    IsCompact (closure (Set.range (disintegrationMap Γ μ))) := by
  rw [(isCompact_range_disintegrationMap Γ μ).isClosed.closure_eq]
  exact isCompact_range_disintegrationMap Γ μ
/-- Total boundedness of `Set.range (disintegrationMap Γ μ)` in `C(ℝ, DisintegrationClass Γ μ)`. -/
theorem totallyBounded_range_disintegrationMap (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) :
    TotallyBounded (Set.range (disintegrationMap Γ μ)) :=
  (isCompact_range_disintegrationMap Γ μ).totallyBounded
end DisintegrationMapSection

/-! ### 2. Continuous Disintegrations `𝒳_μ`, Canonical Injection `ι`, and `ι*` -/

section ContinuousDisintegrations

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]

/-- The uniform space `𝒳_μ` of continuous fiberwise probability disintegrations on `Γ` over
`μ.toMeasure.support`, endowed with compact convergence. -/
abbrev ContinuousDisintegration (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) :=
  {ν : C(μ.toMeasure.support, VagueProb Γ) //
    ∃ t : ℝ, ∀ x : μ.toMeasure.support, (ν x).toMeasure (Γ.evalAt t ⁻¹' {x.1})ᶜ = 0}

variable [BorelSpace Y]

/-- Underlying `RawDisintegration` of a `ContinuousDisintegration`. -/
def ContinuousDisintegration.toRawDisintegration {Γ : AdmissiblePathSpace Y} {μ : VagueRadon Y}
    (ν : ContinuousDisintegration Γ μ) : RawDisintegration Γ μ :=
  ⟨ν.1, ν.1.continuous.measurable, ν.2⟩

theorem ContinuousDisintegration.toRawDisintegration_def {Γ : AdmissiblePathSpace Y}
    {μ : VagueRadon Y} (ν : ContinuousDisintegration Γ μ) :
    ν.toRawDisintegration = ⟨ν.1, ν.1.continuous.measurable, ν.2⟩ := rfl

omit [BorelSpace Y] in
@[simp] theorem ContinuousDisintegration.toRawDisintegration_apply {Γ : AdmissiblePathSpace Y}
    {μ : VagueRadon Y} [BorelSpace Y] (ν : ContinuousDisintegration Γ μ)
    (x : μ.toMeasure.support) :
    ν.toRawDisintegration x = ν.1 x := rfl

/-- Canonical injection `ι : ContinuousDisintegration Γ μ → DisintegrationClass Γ μ`. -/
def canonicalInjection (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y)
    (ν : ContinuousDisintegration Γ μ) : DisintegrationClass Γ μ :=
  ⟦ν.toRawDisintegration⟧

theorem canonicalInjection_def (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y)
    (ν : ContinuousDisintegration Γ μ) :
    canonicalInjection Γ μ ν = ⟦ν.toRawDisintegration⟧ := rfl

end ContinuousDisintegrations

section CanonicalInjectionSection

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Countably generated compact-convergence uniformity on `ContinuousDisintegration Γ μ`. -/
instance instIsCountablyGeneratedUniformityContinuousDisintegration
    (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) :
    (𝓤 (ContinuousDisintegration Γ μ)).IsCountablyGenerated := by
  have _ : LocallyCompactSpace μ.toMeasure.support :=
    μ.toMeasure.isClosed_support.locallyCompactSpace
  rw [uniformity_subtype]; infer_instance

/-- Second-countability (hence separability) of `ContinuousDisintegration Γ μ`. -/
instance instSecondCountableTopologyContinuousDisintegration
    (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) :
    SecondCountableTopology (ContinuousDisintegration Γ μ) := by
  have _ : LocallyCompactSpace μ.toMeasure.support :=
    μ.toMeasure.isClosed_support.locallyCompactSpace
  infer_instance

omit [BorelSpace Y] in
/-- Metrizability of `ContinuousDisintegration Γ μ`. -/
theorem metrizableSpace_continuousDisintegration (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) :
    MetrizableSpace (ContinuousDisintegration Γ μ) :=
  have := instIsCountablyGeneratedUniformityContinuousDisintegration Γ μ
  UniformSpace.metrizableSpace

/-- Countably generated compact-convergence uniformity on `C(ℝ, ContinuousDisintegration Γ μ)`. -/
instance instIsCountablyGeneratedUniformityContinuousMapContinuousDisintegration
    (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) :
    (𝓤 C(ℝ, ContinuousDisintegration Γ μ)).IsCountablyGenerated :=
  inferInstance

/-- Second-countability of `C(ℝ, ContinuousDisintegration Γ μ)`. -/
instance instSecondCountableTopologyContinuousMapContinuousDisintegration
    (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) :
    SecondCountableTopology C(ℝ, ContinuousDisintegration Γ μ) :=
  inferInstance

omit [BorelSpace Y] in
/-- Metrizability of `C(ℝ, ContinuousDisintegration Γ μ)`. -/
theorem metrizableSpace_continuousMap_continuousDisintegration
    (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) :
    MetrizableSpace C(ℝ, ContinuousDisintegration Γ μ) :=
  have := instIsCountablyGeneratedUniformityContinuousMapContinuousDisintegration Γ μ
  UniformSpace.metrizableSpace

/-- Injectivity of `canonicalInjection Γ μ` (`ι`). -/
theorem injective_canonicalInjection (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) :
    Function.Injective (canonicalInjection Γ μ) := by
  intro ν₁ ν₂ h
  have hae : (ν₁.1 : μ.toMeasure.support → VagueProb Γ) =ᵐ[μ.toMeasure.comap Subtype.val]
      (ν₂.1 : μ.toMeasure.support → VagueProb Γ) := Quotient.exact h
  refine Subtype.ext (ContinuousMap.ext fun x₀ ↦ ?_)
  by_contra hne
  obtain ⟨U, hU_open, hWU⟩ :=
    isOpen_induced_iff.mp (isOpen_ne_fun ν₁.1.continuous ν₂.1.continuous)
  have hx₀U : x₀.1 ∈ U := by
    have hx₀W : x₀ ∈ {x : μ.toMeasure.support | ν₁.1 x ≠ ν₂.1 x} := hne
    rw [← hWU] at hx₀W; exact hx₀W
  have hU_pos : 0 < μ.toMeasure U :=
    (Measure.mem_support_iff_forall x₀.1).mp x₀.2 U (hU_open.mem_nhds hx₀U)
  have hemb := MeasurableEmbedding.subtype_coe μ.toMeasure.isClosed_support.measurableSet
  have hW0 : (μ.toMeasure.comap Subtype.val) {x : μ.toMeasure.support | ν₁.1 x ≠ ν₂.1 x} = 0 :=
    mem_ae_iff.mp hae
  rw [hemb.comap_apply, ← hWU, Subtype.image_preimage_coe] at hW0
  classical
  have hcov : U ⊆ μ.toMeasure.support ∩ U ∪ μ.toMeasure.supportᶜ := fun y hy ↦
    if hys : y ∈ μ.toMeasure.support then Or.inl ⟨hys, hy⟩ else Or.inr hys
  exact hU_pos.ne' (measure_mono_null hcov
    (measure_union_null hW0 (Measure.measure_compl_support (μ := μ.toMeasure))))

/-- Repaired uniform equicontinuity for `{ℐ_φ ∘ ι}_{φ ∈ S}` on any subfamily `S ⊆ TestDensity μ`
supported inside a single compact set `K ⊆ Y`. -/
theorem uniformEquicontinuous_testIntegral_of_common_compact_support
    (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) {K : Set Y} (hK : IsCompact K)
    {S : Set (TestDensity μ)} (hS : ∀ φ ∈ S, tsupport (φ.1 : Y → ℝ) ⊆ K) :
    UniformEquicontinuous (fun (φ : S) (ν : ContinuousDisintegration Γ μ) ↦
      testIntegral φ.1 (canonicalInjection Γ μ ν)) := by
  intro U hU
  obtain ⟨J, α, hα, hJ⟩ := VagueProb.mem_uniformity_iff.mp hU
  let L : Set μ.toMeasure.support := Subtype.val ⁻¹' K
  have hL_comp : IsCompact L := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe]
    exact hK.inter_left μ.toMeasure.isClosed_support
  let V_prob : Set (VagueProb Γ × VagueProb Γ) :=
    {pq | ∀ Φ ∈ J, |(∫ γ, Φ γ ∂pq.1.toMeasure) - (∫ γ, Φ γ ∂pq.2.toMeasure)| < α / 2}
  have hV_prob : V_prob ∈ 𝓤 (VagueProb Γ) :=
    VagueProb.mem_uniformity_iff.mpr ⟨J, α / 2, half_pos hα, Subset.rfl⟩
  have hE_map : {fg : C(μ.toMeasure.support, VagueProb Γ) × C(μ.toMeasure.support, VagueProb Γ) |
      ∀ x ∈ L, (fg.1 x, fg.2 x) ∈ V_prob} ∈ 𝓤 C(μ.toMeasure.support, VagueProb Γ) :=
    (ContinuousMap.hasBasis_compactConvergenceUniformity
      (α := μ.toMeasure.support) (β := VagueProb Γ)).mem_of_mem
        (i := (L, V_prob)) ⟨hL_comp, hV_prob⟩
  refine Filter.mem_of_superset (Filter.mem_comap.mpr ⟨_, hE_map, fun _ h ↦ h⟩) ?_
  rintro ⟨ν₀, ν₁⟩ h01 φ
  refine hJ fun Φ hΦ ↦ ?_
  dsimp only
  rw [canonicalInjection_def, canonicalInjection_def, integral_testIntegral, integral_testIntegral]
  simp only [ContinuousDisintegration.toRawDisintegration_apply]
  have hint (ν : ContinuousDisintegration Γ μ) := integrable_support_comap_bdd_mul
    (g := fun x : μ.toMeasure.support ↦ ∫ γ, Φ γ ∂(ν.1 x).toMeasure)
    (((VagueProb.continuous_integral Φ).comp ν.1.continuous).aestronglyMeasurable)
    (fun x ↦ VagueProb.abs_integral_le (ν.1 x) Φ) φ.1.1.integrable
  have hφ_sub := integrable_support_comap_of_integrable (μ := μ) φ.1.1.integrable
  rw [← integral_sub (hint ν₀) (hint ν₁), ← Real.norm_eq_abs]
  calc ‖∫ x : μ.toMeasure.support,
          ((∫ γ, Φ γ ∂(ν₀.1 x).toMeasure) * φ.1.1 x.1 -
            (∫ γ, Φ γ ∂(ν₁.1 x).toMeasure) * φ.1.1 x.1) ∂(μ.toMeasure.comap Subtype.val)‖
      ≤ ∫ x : μ.toMeasure.support,
          ‖(∫ γ, Φ γ ∂(ν₀.1 x).toMeasure) * φ.1.1 x.1 -
            (∫ γ, Φ γ ∂(ν₁.1 x).toMeasure) * φ.1.1 x.1‖ ∂(μ.toMeasure.comap Subtype.val) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : μ.toMeasure.support, (α / 2) * φ.1.1 x.1 ∂(μ.toMeasure.comap Subtype.val) := by
        refine integral_mono ((hint ν₀).sub (hint ν₁)).norm (hφ_sub.const_mul (α / 2)) fun x ↦ ?_
        rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.1.nonneg x.1)]
        by_cases hxL : x ∈ L
        · exact mul_le_mul_of_nonneg_right (h01 x hxL Φ hΦ).le (φ.1.nonneg x.1)
        · rw [image_eq_zero_of_notMem_tsupport (fun hts ↦ hxL (hS φ.1 φ.2 hts)), mul_zero, mul_zero]
    _ = α / 2 := by
        rw [integral_const_mul, integral_support_comap_eq μ (fun y ↦ φ.1.1 y),
          φ.1.integral_eq_one, mul_one]
    _ < α := half_lt_self hα

/-- Uniform continuity of `ν ↦ testIntegral φ (canonicalInjection Γ μ ν)` for each `φ`. -/
theorem uniformContinuous_testIntegral_comp_canonicalInjection (Γ : AdmissiblePathSpace Y)
    {μ : VagueRadon Y} (φ : TestDensity μ) :
    UniformContinuous (fun ν : ContinuousDisintegration Γ μ ↦
      testIntegral φ (canonicalInjection Γ μ ν)) :=
  (uniformEquicontinuous_testIntegral_of_common_compact_support Γ μ φ.1.hasCompactSupport
    (S := {φ}) fun _ h ↦ h ▸ Subset.rfl).uniformContinuous ⟨φ, rfl⟩

/-- Uniform continuity of `canonicalInjection Γ μ` (`ι : 𝒳_μ → 𝒵_μ`). -/
theorem uniformContinuous_canonicalInjection (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) :
    UniformContinuous (canonicalInjection Γ μ) := by
  refine uniformContinuous_iInf_rng.mpr fun φ ↦ ?_
  rw [uniformContinuous_iff_le_comap, ← UniformSpace.comap_comap, ← uniformContinuous_iff_le_comap]
  exact uniformContinuous_testIntegral_comp_canonicalInjection Γ φ

/-- Continuity of `canonicalInjection Γ μ`. -/
@[fun_prop] theorem continuous_canonicalInjection (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) :
    Continuous (canonicalInjection Γ μ) :=
  (uniformContinuous_canonicalInjection Γ μ).continuous

/-- Induced post-composition map
`ι* : C(ℝ, ContinuousDisintegration Γ μ) → C(ℝ, DisintegrationClass Γ μ)`. -/
def compCanonicalInjection (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y)
    (f : C(ℝ, ContinuousDisintegration Γ μ)) : C(ℝ, DisintegrationClass Γ μ) :=
  (⟨canonicalInjection Γ μ, continuous_canonicalInjection Γ μ⟩ :
    C(ContinuousDisintegration Γ μ, DisintegrationClass Γ μ)).comp f
theorem compCanonicalInjection_def (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y)
    (f : C(ℝ, ContinuousDisintegration Γ μ)) :
    compCanonicalInjection Γ μ f = (⟨canonicalInjection Γ μ, continuous_canonicalInjection Γ μ⟩ :
      C(ContinuousDisintegration Γ μ, DisintegrationClass Γ μ)).comp f := rfl
@[simp] theorem compCanonicalInjection_apply (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y)
    (f : C(ℝ, ContinuousDisintegration Γ μ)) (t : ℝ) :
    compCanonicalInjection Γ μ f t = canonicalInjection Γ μ (f t) := rfl

/-- Uniform continuity of `compCanonicalInjection Γ μ` (`ι*`). -/
theorem uniformContinuous_compCanonicalInjection (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) :
    UniformContinuous (compCanonicalInjection Γ μ) :=
  ContinuousMap.uniformContinuous_comp ⟨canonicalInjection Γ μ, continuous_canonicalInjection Γ μ⟩
    (uniformContinuous_canonicalInjection Γ μ)
/-- Continuity of `compCanonicalInjection Γ μ` (`ι*`). -/
@[fun_prop] theorem continuous_compCanonicalInjection (Γ : AdmissiblePathSpace Y)
    (μ : VagueRadon Y) : Continuous (compCanonicalInjection Γ μ) :=
  (uniformContinuous_compCanonicalInjection Γ μ).continuous
/-- Injectivity of `compCanonicalInjection Γ μ` (`ι*`). -/
theorem injective_compCanonicalInjection (Γ : AdmissiblePathSpace Y) (μ : VagueRadon Y) :
    Function.Injective (compCanonicalInjection Γ μ) :=
  fun _ _ h ↦ ContinuousMap.ext fun t ↦
    injective_canonicalInjection Γ μ (DFunLike.congr_fun h t)
end CanonicalInjectionSection

/-! ### 3. Counterexample to Unconditional Equicontinuity in `\label{lem_uniform_equicont}` -/

section EquicontinuityCounterexample
private lemma continuous_dirac_vagueProb {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] :
    Continuous (fun x : X ↦ VagueProb.ofMeasure (Measure.dirac x)) :=
  continuous_iff_continuousAt.mpr fun x₀ ↦
    VagueProb.tendsto_iff.mpr fun Φ ↦ by simpa [integral_dirac] using Φ.continuous.tendsto x₀

private def mkDiracContinuousDisintegration {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {Γ : AdmissiblePathSpace Y} (μ : VagueRadon Y) (p : C(Y, Γ)) (t : ℝ)
    (hp : ∀ y : Y, Γ.evalAt t (p y) = y) : ContinuousDisintegration Γ μ :=
  ⟨⟨fun x ↦ VagueProb.ofMeasure (Measure.dirac (p x.1)),
      continuous_dirac_vagueProb.comp (p.continuous.comp continuous_subtype_val)⟩,
    t, fun x ↦ by
      simp only [ContinuousMap.coe_mk, VagueProb.toMeasure_ofMeasure]
      rw [Measure.dirac_apply' _ ((Γ.measurable_evalAt t) (measurableSet_singleton x.1)).compl]
      exact indicator_of_notMem
        (fun h ↦ by simp only [mem_compl_iff, mem_preimage, mem_singleton_iff] at h; exact h (hp _))
        _⟩

/-- On `Y = ℝ`, `μ = volume`, and `Γ = lipschitzPathSpace 1`, for any `L¹(volume)`-dense subset
`T` of `TestDensity μ`, the family `{ℐ_ψ ∘ ι}_{ψ ∈ T}` fails pointwise equicontinuity on
`ContinuousDisintegration Γ μ`. -/
theorem not_equicontinuous_testIntegral_comp_canonicalInjection_lipschitz
    {T : Set (TestDensity (VagueRadon.ofRegular (volume : Measure ℝ)))}
    (hT : ∀ φ : TestDensity (VagueRadon.ofRegular (volume : Measure ℝ)), ∀ ε : ℝ, 0 < ε →
      ∃ ψ ∈ T, ∫ y, |φ.1 y - ψ.1 y| ∂(volume : Measure ℝ) < ε) :
    ¬ Equicontinuous (fun (ψ : T)
        (ν : ContinuousDisintegration (lipschitzPathSpace 1)
          (VagueRadon.ofRegular (volume : Measure ℝ))) ↦
      testIntegral ψ.1
        (canonicalInjection (lipschitzPathSpace 1)
          (VagueRadon.ofRegular (volume : Measure ℝ)) ν)) := by
  intro hequi
  let Γ := lipschitzPathSpace 1
  let μ₀ := VagueRadon.ofRegular (volume : Measure ℝ)
  let p₀ : C(ℝ, Γ) :=
    ⟨fun x ↦ ⟨ContinuousMap.const ℝ x, LipschitzWith.const' x⟩,
      Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst) _⟩
  have hp₀_eval (x : ℝ) : Γ.evalAt 0 (p₀ x) = x := by simp [p₀]
  let ν₀ : ContinuousDisintegration Γ μ₀ := mkDiracContinuousDisintegration μ₀ p₀ 0 hp₀_eval
  let γ_zero : Γ := p₀ 0
  obtain ⟨gΦ, hgΦ1, hgΦ2, -, hgΦ4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton (x := γ_zero)) isOpen_univ (subset_univ _)
  let Φ : C_c(Γ, ℝ) := ⟨gΦ, hasCompactSupport_def.mpr hgΦ2⟩
  have hΦ_zero : Φ γ_zero = 1 := hgΦ1 rfl
  have hΦ_norm : ‖Φ.toBoundedContinuousFunction‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).mpr fun γ ↦ by
      change ‖gΦ γ‖ ≤ 1; rw [Real.norm_eq_abs, abs_of_nonneg (hgΦ4 γ).1]; exact (hgΦ4 γ).2
  obtain ⟨B₀, hB₀⟩ :=
    (Φ.hasCompactSupport.image (Γ.continuous_evalAt 0)).isBounded.subset_closedBall 0
  let B : ℝ := max B₀ 0
  have hΦ_far (γ : Γ) (hγ : B < |γ.1 0|) : Φ γ = 0 :=
    image_eq_zero_of_notMem_tsupport fun hts ↦ by
      have hm : γ.1 0 ∈ Metric.closedBall (0 : ℝ) B₀ := hB₀ ⟨γ, hts, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
      linarith [le_max_left B₀ 0]
  have hΦ_open : {γ : Γ | (1 / 2 : ℝ) < Φ γ} ∈ 𝓝 γ_zero :=
    (isOpen_lt continuous_const Φ.continuous).mem_nhds
      (show (1 / 2 : ℝ) < Φ γ_zero by rw [hΦ_zero]; norm_num)
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hΦ_open
  obtain ⟨V_C, hVC_nhds, hVC_sub⟩ := hΦ_open
  obtain ⟨W_C, hWC_ent, hWC_sub⟩ := UniformSpace.mem_nhds_iff.mp hVC_nhds
  obtain ⟨⟨I₀, E_R⟩, ⟨hI₀, hER⟩, hIE_sub⟩ :=
    ContinuousMap.hasBasis_compactConvergenceUniformity.mem_iff.mp hWC_ent
  obtain ⟨M₀, hM₀⟩ := hI₀.isBounded.subset_closedBall 0
  let M : ℝ := max M₀ 1
  have hΦ_near (γ : Γ) (hγ : ∀ s ∈ Icc (-M) M, γ.1 s = 0) : (1 / 2 : ℝ) < Φ γ := by
    refine hVC_sub (hWC_sub (hIE_sub fun s hsI₀ ↦ ?_))
    have hsM₀ : |s| ≤ M₀ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hM₀ hsI₀
    rcases abs_le.mp (hsM₀.trans (le_max_left M₀ 1)) with ⟨h1, h2⟩
    have heq0 : γ.1 s = γ_zero.1 s := by simp [γ_zero, p₀, hγ s ⟨h1, h2⟩]
    simpa [heq0] using refl_mem_uniformity hER
  have hU_prob : {pq : VagueProb Γ × VagueProb Γ |
      |(∫ γ, Φ γ ∂pq.1.toMeasure) - (∫ γ, Φ γ ∂pq.2.toMeasure)| < 1 / 6} ∈ 𝓤 (VagueProb Γ) :=
    VagueProb.mem_uniformity_iff.mpr ⟨{Φ}, 1 / 6, by norm_num, fun _ h ↦ h Φ (by simp)⟩
  have heq_mem : {x : ContinuousDisintegration Γ μ₀ |
      ∀ i : T, (testIntegral i.1 (canonicalInjection Γ μ₀ ν₀),
        testIntegral i.1 (canonicalInjection Γ μ₀ x)) ∈ _} ∈ 𝓝 ν₀ := hequi ν₀ _ hU_prob
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at heq_mem
  obtain ⟨V_X, hVX_nhds, hVX_sub⟩ := heq_mem
  obtain ⟨W_X, hWX_ent, hWX_sub⟩ := UniformSpace.mem_nhds_iff.mp hVX_nhds
  obtain ⟨⟨K_supp, E_P⟩, ⟨hK_supp, hEP⟩, hKE_sub⟩ :=
    ContinuousMap.hasBasis_compactConvergenceUniformity.mem_iff.mp hWX_ent
  obtain ⟨R₀, hR₀⟩ := (hK_supp.image continuous_subtype_val).isBounded.subset_closedBall 0
  let R : ℝ := max R₀ (max B 1)
  have hR_ge_B : B ≤ R := (le_max_left B 1).trans (le_max_right R₀ _)
  have hR_ge_one : 1 ≤ R := (le_max_right B 1).trans (le_max_right R₀ _)
  have hK_le_R (x : μ₀.toMeasure.support) (hx : x ∈ K_supp) : x.1 ≤ R := by
    have hb : |x.1| ≤ R₀ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR₀ ⟨x, hx, rfl⟩
    exact (le_abs_self x.1).trans (hb.trans (le_max_left R₀ _))
  let t_star : ℝ := M + R + 5
  let θ : ℝ → ℝ := fun x ↦ max 0 (min 1 (x - R))
  have hθ_cont : Continuous θ :=
    continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))
  have hθ_Icc (x : ℝ) : θ x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let rawPath (x : ℝ) : C(ℝ, ℝ) :=
    ⟨fun s ↦ x - θ x * max 0 (min x (t_star - s)),
      continuous_const.sub (continuous_const.mul
        (continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))))⟩
  have hraw_lip (x : ℝ) : LipschitzWith 1 (rawPath x) := fun s₁ s₂ ↦ by
    simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq, rawPath, ContinuousMap.coe_mk]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (x - θ x * max 0 (min x (t_star - s₁))) - (x - θ x * max 0 (min x (t_star - s₂))) =
        θ x * (max (min x (t_star - s₂)) 0 - max (min x (t_star - s₁)) 0) by
      rw [max_comm 0, max_comm 0]; ring, abs_mul, abs_of_nonneg (hθ_Icc x).1]
    have hm1 := abs_max_sub_max_le_abs (min x (t_star - s₂)) (min x (t_star - s₁)) 0
    have hm2 : |min x (t_star - s₂) - min x (t_star - s₁)| ≤ |s₁ - s₂| := by
      have hneg : min x (t_star - s₂) - min x (t_star - s₁) =
          max (-(t_star - s₁)) (-x) - max (-(t_star - s₂)) (-x) := by
        simp only [min_def, max_def]; split_ifs <;> linarith
      rw [hneg]; exact (abs_max_sub_max_le_abs _ _ (-x)).trans_eq (by ring_nf)
    exact (mul_le_mul_of_nonneg_right (hθ_Icc x).2 (abs_nonneg _)).trans
      (by rw [one_mul]; exact hm1.trans hm2)
  let p₁ : C(ℝ, Γ) :=
    ⟨fun x ↦ ⟨rawPath x, hraw_lip x⟩,
      Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ <|
        continuous_fst.sub ((hθ_cont.comp continuous_fst).mul (continuous_const.max
          (continuous_fst.min (continuous_const.sub continuous_snd))))) _⟩
  have hp₁_eval (x : ℝ) : Γ.evalAt t_star (p₁ x) = x := by
    change x - θ x * max 0 (min x (t_star - t_star)) = x
    have hmin0 : max 0 (min x (0 : ℝ)) = 0 := by
      rcases le_total 0 x with hx | hx
      · rw [min_eq_right hx, max_self]
      · rw [min_eq_left hx, max_eq_left hx]
    rw [sub_self, hmin0, mul_zero, sub_zero]
  let ν₁ : ContinuousDisintegration Γ μ₀ := mkDiracContinuousDisintegration μ₀ p₁ t_star hp₁_eval
  have hν_agree : ∀ x ∈ K_supp, ν₁.1 x = ν₀.1 x := fun x hx ↦ by
    have hθ0 : θ x.1 = 0 := max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr (hK_le_R x hx)))
    have hp_eq : p₁ x.1 = p₀ x.1 := by ext s; change x.1 - θ x.1 * _ = x.1; simp [hθ0]
    simp [ν₀, ν₁, mkDiracContinuousDisintegration, hp_eq]
  have hν₁_close : ∀ ψ : T,
      |(∫ γ, Φ γ ∂(testIntegral ψ.1 (canonicalInjection Γ μ₀ ν₀)).toMeasure) -
        (∫ γ, Φ γ ∂(testIntegral ψ.1 (canonicalInjection Γ μ₀ ν₁)).toMeasure)| < 1 / 6 :=
    fun ψ ↦ hVX_sub (hWX_sub (hKE_sub fun x hx ↦ by
      rw [hν_agree x hx]; exact refl_mem_uniformity hEP)) ψ
  obtain ⟨gχ, hgχ1, hgχ2, hgχ3, hgχ4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_Icc (a := R + 2) (b := R + 3)) (isOpen_Ioo (a := R + 1) (b := R + 4))
    (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  let χ : C_c(ℝ, ℝ) := ⟨gχ, hasCompactSupport_def.mpr hgχ2⟩
  have hχ_pos : 0 < ∫ y, χ y ∂(volume : Measure ℝ) :=
    (show (0 : ℝ) < ((volume : Measure ℝ) (Icc (R + 2) (R + 3))).toReal by
      rw [Real.volume_Icc]; norm_num).trans_le
      (measureReal_le_integral_of_cutoff isCompact_Icc hgχ1 fun y ↦ (hgχ4 y).1)
  let φ_R : TestDensity μ₀ := ⟨(∫ y, χ y ∂(volume : Measure ℝ))⁻¹ • χ,
    fun y ↦ mul_nonneg (inv_nonneg.mpr hχ_pos.le) ((hgχ4 y).1), by
      simp [μ₀, CompactlySupportedContinuousMap.coe_smul, integral_const_mul,
        inv_mul_cancel₀ hχ_pos.ne']⟩
  have hφR_supp : tsupport (φ_R.1 : ℝ → ℝ) ⊆ Ioo (R + 1) (R + 4) :=
    (closure_minimal (fun _ hy ↦ by
      by_contra h0; exact hy (by simp [φ_R, χ, image_eq_zero_of_notMem_tsupport h0]))
      (isClosed_tsupport _)).trans hgχ3
  obtain ⟨ψ, hψT, hψ_dist⟩ := hT φ_R (1 / 6) (by norm_num)
  have hint_dirac (p : C(ℝ, Γ)) (t : ℝ) (hp : ∀ y, Γ.evalAt t (p y) = y) :
      ∫ γ, Φ γ ∂(testIntegral φ_R
          (canonicalInjection Γ μ₀ (mkDiracContinuousDisintegration μ₀ p t hp))).toMeasure =
        ∫ y, Φ (p y) * φ_R.1 y ∂(volume : Measure ℝ) := by
    rw [canonicalInjection_def, integral_testIntegral]
    have hc : (fun x : μ₀.toMeasure.support ↦
        (∫ γ, Φ γ ∂(mkDiracContinuousDisintegration μ₀ p t hp |>.toRawDisintegration x).toMeasure) *
          φ_R.1 x.1) = fun x ↦ Φ (p x.1) * φ_R.1 x.1 := by
      ext x; simp [mkDiracContinuousDisintegration, integral_dirac]
    rw [hc, integral_support_comap_eq μ₀ (fun y ↦ Φ (p y) * φ_R.1 y)]; rfl
  have hI0 : ∫ γ, Φ γ ∂(testIntegral φ_R (canonicalInjection Γ μ₀ ν₀)).toMeasure = 0 := by
    dsimp only [ν₀]; rw [hint_dirac]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [Pi.zero_apply]
    by_cases hy : y ∈ tsupport (φ_R.1 : ℝ → ℝ)
    · have hyI := hφR_supp hy
      have hy_gt : B < |(p₀ y).1 0| := by
        change B < |y|; rw [abs_of_pos (by linarith [hyI.1, hR_ge_one])]; linarith [hyI.1, hR_ge_B]
      rw [hΦ_far (p₀ y) hy_gt, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hI1 : (1 / 2 : ℝ) ≤
      ∫ γ, Φ γ ∂(testIntegral φ_R (canonicalInjection Γ μ₀ ν₁)).toMeasure := by
    dsimp only [ν₁]; rw [hint_dirac]
    have hle : ∀ y : ℝ, (1 / 2 : ℝ) * φ_R.1 y ≤ Φ (p₁ y) * φ_R.1 y := fun y ↦ by
      by_cases hy : y ∈ tsupport (φ_R.1 : ℝ → ℝ)
      · have hyI := hφR_supp hy
        have hp1_zero : ∀ s ∈ Icc (-M) M, (p₁ y).1 s = 0 := fun s hs ↦ by
          change y - θ y * max 0 (min y (t_star - s)) = 0
          have hθ1 : θ y = 1 := by
            simp only [θ]; rw [min_eq_left (by linarith [hyI.1]), max_eq_right zero_le_one]
          rw [hθ1, one_mul, min_eq_left (by dsimp [t_star]; linarith [hyI.2, hs.2]),
            max_eq_right (by linarith [hyI.1, hR_ge_one]), sub_self]
        exact mul_le_mul_of_nonneg_right (hΦ_near (p₁ y) hp1_zero).le (φ_R.nonneg y)
      · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero]
    have hint_rhs :=
      (φ_R.1.integrable (μ := (volume : Measure ℝ))).bdd_mul
        (Φ.continuous.comp p₁.continuous).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by
          change ‖gΦ (p₁ y)‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg (hgΦ4 _).1]; exact (hgΦ4 _).2)
    have hφ1 : ∫ y, φ_R.1 y ∂(volume : Measure ℝ) = 1 := φ_R.integral_eq_one
    calc (1 / 2 : ℝ) = ∫ y, (1 / 2 : ℝ) * φ_R.1 y ∂(volume : Measure ℝ) := by
          rw [integral_const_mul, hφ1, mul_one]
      _ ≤ ∫ y, Φ (p₁ y) * φ_R.1 y ∂(volume : Measure ℝ) :=
          integral_mono ((φ_R.1.integrable (μ := (volume : Measure ℝ))).const_mul _) hint_rhs hle
  have herr (ν : ContinuousDisintegration Γ μ₀) :
      |(∫ γ, Φ γ ∂(testIntegral φ_R (canonicalInjection Γ μ₀ ν)).toMeasure) -
        (∫ γ, Φ γ ∂(testIntegral ψ (canonicalInjection Γ μ₀ ν)).toMeasure)| ≤ 1 / 6 :=
    (abs_integral_testIntegral_sub_le φ_R ψ _ Φ).trans
      ((mul_le_mul hΦ_norm hψ_dist.le (integral_nonneg fun _ ↦ abs_nonneg _) zero_le_one).trans
        (by norm_num))
  have herr0 := herr ν₀
  rw [hI0] at herr0
  have htri := abs_sub_three_le
    (∫ γ, Φ γ ∂(testIntegral φ_R (canonicalInjection Γ μ₀ ν₀)).toMeasure)
    (∫ γ, Φ γ ∂(testIntegral ψ (canonicalInjection Γ μ₀ ν₀)).toMeasure)
    (∫ γ, Φ γ ∂(testIntegral ψ (canonicalInjection Γ μ₀ ν₁)).toMeasure)
    (∫ γ, Φ γ ∂(testIntegral φ_R (canonicalInjection Γ μ₀ ν₁)).toMeasure)
  rw [hI0, zero_sub, abs_neg, abs_of_nonneg (by linarith [hI1])] at htri
  linarith [hI1, herr0, herr ν₁, hν₁_close ⟨ψ, hψT⟩]

/-- For any `L¹(volume)`-dense `T`, `{ℐ_ψ ∘ ι}_{ψ ∈ T}` is not uniformly equicontinuous on
`ContinuousDisintegration (lipschitzPathSpace 1) (VagueRadon.ofRegular volume)`. -/
theorem not_uniformEquicontinuous_testIntegral_comp_canonicalInjection_lipschitz
    {T : Set (TestDensity (VagueRadon.ofRegular (volume : Measure ℝ)))}
    (hT : ∀ φ : TestDensity (VagueRadon.ofRegular (volume : Measure ℝ)), ∀ ε : ℝ, 0 < ε →
      ∃ ψ ∈ T, ∫ y, |φ.1 y - ψ.1 y| ∂(volume : Measure ℝ) < ε) :
    ¬ UniformEquicontinuous (fun (ψ : T)
        (ν : ContinuousDisintegration (lipschitzPathSpace 1)
          (VagueRadon.ofRegular (volume : Measure ℝ))) ↦
      testIntegral ψ.1
        (canonicalInjection (lipschitzPathSpace 1)
          (VagueRadon.ofRegular (volume : Measure ℝ)) ν)) :=
  fun h ↦ not_equicontinuous_testIntegral_comp_canonicalInjection_lipschitz hT h.equicontinuous
end EquicontinuityCounterexample

end Papers.arxiv_2605_29036

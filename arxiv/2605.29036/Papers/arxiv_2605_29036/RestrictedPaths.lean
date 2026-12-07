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

public import Mathlib.Probability.Kernel.Composition.Prod
public import Papers.arxiv_2605_29036.PathSpace
public import Papers.arxiv_2605_29036.TensorProduct

import PaperLib.Topology.CompactOpen.Ascoli
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Restricted Path Spaces, Splitting Embeddings, and Single-Time Markovianisation

Topological, uniform, and Borel properties of restricted path spaces `Γ|_I`, closed and measurable
embeddings of interval-splitting maps, fibered tensor products of path-restriction measures, and
single-time Markovianisation `M_t` and `IsMarkovMeasure` on `MuInvariantMeasure Γ μ`.

## Main declarations

- **Restricted path spaces**: `restrictPath`, `PathRestriction`, `restrictTo`,
  `surjective_restrictTo`, `evalRestriction`, `restrictSub`, `pathRestrictionUnivHomeomorph`,
  `evalRestriction_preimage_eq_image`, `isCompact_evalRestriction_preimage`,
  `locallyCompactSpace_pathRestriction`, `isProperMap_restrictTo`, `isQuotientMap_restrictTo`,
  `secondCountableTopology_pathRestriction`, `isClosed_range_restrictPath`,
  `surjective_map_restrictTo`, `uniformContinuous_evalRestriction`, `completeSpace_pathRestriction`.
- **Splitting maps & coverage**: `splitPair`, `injective_splitPair`, `isProperMap_splitPair`,
  `isClosedEmbedding_splitPair`, `measurableEmbedding_splitPair`, `comap_splitPair_eq`,
  `mem_range_splitPair_of_eval_eq`, `compl_eval_prod_subset_range_splitPair`, `splitAt`,
  `splitAt_eq_splitPair_comp`, `injective_splitAt`, `isClosedEmbedding_splitAt`,
  `measurableEmbedding_splitAt`, `comap_splitAt_eq`, `compl_eval_prod_subset_range_splitAt`,
  `not_compl_prod_subset_range_splitAt_lipschitz`.
- **Tensor products & single-time Markovianisation**: `tensorAt`, `markovTensorAt`, `map_tensorAt`,
  `isProbabilityMeasure_tensorAt`, `tensorAt_fst_map`, `tensorAt_snd_map`, `map_markovTensorAt`,
  `isProbabilityMeasure_markovTensorAt`, `markovTensorAt_fst_map`, `markovTensorAt_snd_map`,
  `markovTensorAt_eq_map_tensorAt`, `markovTensorAt_evalAt_compl_null`, `continuous_glue_fiber`,
  `markovTensorAt_eq_map_glue`, `comapRight_prod_apply_eq_tensorThrough`,
  `exists_markovKernel_ae_eq`, `map_restrictTo_fiber_null`, `markovTensorKernel`,
  `markovTensorKernel_apply_eq`, `markovOp`, `markovOp_toMeasure_eq`, `markovOp_apply_eq_lintegral`,
  `markovOp_map_splitAt`, `exists_isRadonDisintegration_markovOp`, `markovOp_idem`,
  `markovOp_map_restrictTo_of_subset_Iic`, `markovOp_map_restrictTo_of_subset_Ici`,
  `IsMarkovMeasure`, `isMarkovMeasure_def`, `isMarkovMeasure_iff`.

## Source correspondence

Source: `markov_measure_v4.tex` (`arXiv:2605.29036v2`),
Section `\label{subsect_def_markov}` and Section 1.1 (`IsMarkovMeasure`).

## Formalization Notes

- Coverage of `r^{I₁} × r^{I₂}` in `\label{subsect_def_markov}` requires `Γ.IsGluingClosed`
  (`PathSpace.lean`). Moreover, for `S₁ = {γ ∈ Γ|_{(-∞, t]} : γ(t) ≠ 0}` and
  `S₂ = {γ ∈ Γ|_{[t, +∞)} : γ(t) ≠ 0}`, `(S₁ ×ˢ S₂)ᶜ ⊆ range (splitAt (lipschitzPathSpace L) t)`
  fails at `(0, 1)` (`not_compl_prod_subset_range_splitAt_lipschitz`), whereas
  `S₁ᶜ ×ˢ S₂ᶜ ⊆ range (splitAt Γ t)` holds under `Γ.IsGluingClosed`
  (`compl_eval_prod_subset_range_splitAt`).
-/

public section
noncomputable section
namespace Papers.arxiv_2605_29036

open MeasureTheory ProbabilityTheory Filter Function Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-! ### 1. Restricted Path Spaces `Γ|_I`, Quotient Topology, and Completeness -/

section PathRestrictions
variable {Y : Type*} [TopologicalSpace Y] (Γ : AdmissiblePathSpace Y)

/-- Restriction map `r^I : Γ → C(I, Y)` restricting a continuous path in `Γ` to `I ⊆ ℝ`. -/
@[expose] def restrictPath (I : Set ℝ) (γ : Γ) : C(I, Y) :=
  γ.1.comp ⟨Subtype.val, continuous_subtype_val⟩
theorem restrictPath_def (I : Set ℝ) (γ : Γ) :
    restrictPath Γ I γ = γ.1.comp ⟨Subtype.val, continuous_subtype_val⟩ := rfl
@[simp] theorem restrictPath_apply (I : Set ℝ) (γ : Γ) (t : I) :
    restrictPath Γ I γ t = γ.1 t.1 := rfl
@[fun_prop] theorem continuous_restrictPath (I : Set ℝ) : Continuous (restrictPath Γ I) :=
  (ContinuousMap.continuous_precomp ⟨Subtype.val, continuous_subtype_val⟩).comp
    continuous_subtype_val

/-- Space `Γ|_I` of restrictions of paths in `Γ` to `I ⊆ ℝ`, with subspace topology of `C(I, Y)`. -/
abbrev PathRestriction (I : Set ℝ) : Type _ := {g : C(I, Y) // g ∈ range (restrictPath Γ I)}

/-- Surjective restriction map `r^I : Γ → Γ|_I`. -/
@[expose] def restrictTo (I : Set ℝ) (γ : Γ) : PathRestriction Γ I := ⟨restrictPath Γ I γ, ⟨γ, rfl⟩⟩
theorem restrictTo_def (I : Set ℝ) (γ : Γ) :
    restrictTo Γ I γ = ⟨restrictPath Γ I γ, ⟨γ, rfl⟩⟩ := rfl
@[simp] theorem restrictTo_coe (I : Set ℝ) (γ : Γ) :
    (restrictTo Γ I γ : C(I, Y)) = restrictPath Γ I γ := rfl
@[simp] theorem restrictTo_apply (I : Set ℝ) (γ : Γ) (t : I) : (restrictTo Γ I γ).1 t = γ.1 t.1 :=
  rfl
/-- Surjectivity of `restrictTo Γ I : Γ → PathRestriction Γ I`. -/
theorem surjective_restrictTo (I : Set ℝ) : Surjective (restrictTo Γ I) :=
  fun ⟨_, γ, hγ⟩ ↦ ⟨γ, Subtype.ext hγ⟩
@[fun_prop] theorem continuous_restrictTo (I : Set ℝ) : Continuous (restrictTo Γ I) :=
  (continuous_restrictPath Γ I).subtype_mk _
@[fun_prop] theorem measurable_restrictTo (I : Set ℝ) : Measurable (restrictTo Γ I) :=
  (continuous_restrictTo Γ I).measurable

/-- Evaluation map `e_t : Γ|_I → Y` at `t ∈ I`. -/
@[expose] def evalRestriction {I : Set ℝ} (t : ℝ) (ht : t ∈ I) (γ : PathRestriction Γ I) : Y :=
  γ.1 ⟨t, ht⟩
theorem evalRestriction_def {I : Set ℝ} (t : ℝ) (ht : t ∈ I) (γ : PathRestriction Γ I) :
    evalRestriction Γ t ht γ = γ.1 ⟨t, ht⟩ := rfl
@[simp] theorem evalRestriction_restrictTo {I : Set ℝ} (t : ℝ) (ht : t ∈ I) (γ : Γ) :
    evalRestriction Γ t ht (restrictTo Γ I γ) = Γ.evalAt t γ := rfl
@[fun_prop] theorem continuous_evalRestriction {I : Set ℝ} (t : ℝ) (ht : t ∈ I) :
    Continuous (evalRestriction Γ t ht) :=
  (continuous_eval_const (⟨t, ht⟩ : I)).comp continuous_subtype_val
@[fun_prop] theorem measurable_evalRestriction [MeasurableSpace Y] [BorelSpace Y] {I : Set ℝ}
    (t : ℝ) (ht : t ∈ I) : Measurable (evalRestriction Γ t ht) :=
  (continuous_evalRestriction Γ t ht).measurable

/-- Sub-interval restriction map `r^J_I : Γ|_I → Γ|_J` for `J ⊆ I`. -/
@[expose] def restrictSub {J I : Set ℝ} (hJI : J ⊆ I) (γ : PathRestriction Γ I) :
    PathRestriction Γ J := ⟨γ.1.comp ⟨inclusion hJI, continuous_inclusion hJI⟩, by
  obtain ⟨g, hg⟩ := γ.2; refine ⟨g, ?_⟩; ext ⟨s, hs⟩
  simpa [restrictPath] using congrArg (fun f : C(I, Y) ↦ f ⟨s, hJI hs⟩) hg⟩
theorem restrictSub_def {J I : Set ℝ} (hJI : J ⊆ I) (γ : PathRestriction Γ I) :
    (restrictSub Γ hJI γ).1 = γ.1.comp ⟨inclusion hJI, continuous_inclusion hJI⟩ := rfl
@[simp] theorem restrictSub_apply {J I : Set ℝ} (hJI : J ⊆ I) (γ : PathRestriction Γ I) (t : J) :
    (restrictSub Γ hJI γ).1 t = γ.1 ⟨t.1, hJI t.2⟩ := rfl
@[simp] theorem restrictSub_restrictTo {J I : Set ℝ} (hJI : J ⊆ I) (γ : Γ) :
    restrictSub Γ hJI (restrictTo Γ I γ) = restrictTo Γ J γ := by ext ⟨_, _⟩; rfl
@[simp] theorem restrictSub_comp {K J I : Set ℝ} (hKJ : K ⊆ J) (hJI : J ⊆ I)
    (γ : PathRestriction Γ I) :
    restrictSub Γ hKJ (restrictSub Γ hJI γ) = restrictSub Γ (hKJ.trans hJI) γ := by ext ⟨_, _⟩; rfl
@[simp] theorem restrictSub_rfl {I : Set ℝ} (γ : PathRestriction Γ I) :
    restrictSub Γ Subset.rfl γ = γ := by ext ⟨_, _⟩; rfl
@[simp] theorem evalRestriction_restrictSub {J I : Set ℝ} (hJI : J ⊆ I) (t : ℝ) (ht : t ∈ J)
    (γ : PathRestriction Γ I) :
    evalRestriction Γ t ht (restrictSub Γ hJI γ) = evalRestriction Γ t (hJI ht) γ := rfl
@[fun_prop] theorem continuous_restrictSub {J I : Set ℝ} (hJI : J ⊆ I) :
    Continuous (restrictSub Γ hJI) :=
  ((ContinuousMap.continuous_precomp ⟨inclusion hJI, continuous_inclusion hJI⟩).comp
    continuous_subtype_val).subtype_mk _
@[fun_prop] theorem measurable_restrictSub {J I : Set ℝ} (hJI : J ⊆ I) :
    Measurable (restrictSub Γ hJI) := (continuous_restrictSub Γ hJI).measurable

private def toUnivMap : C(ℝ, (univ : Set ℝ)) :=
  ⟨fun s ↦ ⟨s, trivial⟩, Continuous.subtype_mk continuous_id fun _ ↦ trivial⟩
private lemma pathRestrictionUniv_mem (g : PathRestriction Γ univ) : g.1.comp toUnivMap ∈ Γ := by
  obtain ⟨γ, hγ⟩ := g.2
  have heq : g.1.comp toUnivMap = γ.1 := by
    ext s; simpa [restrictPath, toUnivMap] using
      congrArg (fun f : C((univ : Set ℝ), Y) ↦ f ⟨s, trivial⟩) hγ.symm
  exact heq ▸ γ.2

/-- Canonical homeomorphism `Γ|_{univ} ≃ₜ Γ`. -/
def pathRestrictionUnivHomeomorph : PathRestriction Γ univ ≃ₜ Γ :=
  ⟨⟨fun g ↦ ⟨g.1.comp toUnivMap, pathRestrictionUniv_mem Γ g⟩, restrictTo Γ univ,
    fun _ ↦ by ext ⟨_, _⟩; rfl, fun _ ↦ by ext _; rfl⟩,
    ((ContinuousMap.continuous_precomp toUnivMap).comp continuous_subtype_val).subtype_mk
      (pathRestrictionUniv_mem Γ), continuous_restrictTo Γ univ⟩
@[simp] theorem pathRestrictionUnivHomeomorph_restrictTo (γ : Γ) :
    pathRestrictionUnivHomeomorph Γ (restrictTo Γ univ γ) = γ :=
  (pathRestrictionUnivHomeomorph Γ).right_inv γ
@[simp] theorem pathRestrictionUnivHomeomorph_symm_apply (γ : Γ) :
    (pathRestrictionUnivHomeomorph Γ).symm γ = restrictTo Γ univ γ := by rfl

/-- Preimage of `K ⊆ Y` under `evalRestriction Γ t ht` as an image under `restrictTo Γ I`. -/
theorem evalRestriction_preimage_eq_image {I : Set ℝ} (t : ℝ) (ht : t ∈ I) (K : Set Y) :
    evalRestriction Γ t ht ⁻¹' K = restrictTo Γ I '' (Γ.evalAt t ⁻¹' K) := by
  ext g; simp only [mem_preimage, mem_image]
  exact ⟨fun hg ↦ let ⟨γ, hγ⟩ := surjective_restrictTo Γ I g; ⟨γ, by rwa [← hγ] at hg, hγ⟩,
    by rintro ⟨γ, hγ, rfl⟩; exact hγ⟩
/-- Compactness of `evalRestriction Γ t ht ⁻¹' K` for compact `K ⊆ Y`. -/
theorem isCompact_evalRestriction_preimage {I : Set ℝ} (t : ℝ) (ht : t ∈ I) {K : Set Y}
    (hK : IsCompact K) : IsCompact (evalRestriction Γ t ht ⁻¹' K) := by
  rw [evalRestriction_preimage_eq_image]
  exact (Γ.isCompact_evalAt_preimage t hK).image (continuous_restrictTo Γ I)
/-- Local compactness of `PathRestriction Γ I` for nonempty `I` and locally compact T2 `Y`. -/
theorem locallyCompactSpace_pathRestriction [T2Space Y] [WeaklyLocallyCompactSpace Y] {I : Set ℝ}
    (hI : I.Nonempty) : LocallyCompactSpace (PathRestriction Γ I) := by
  obtain ⟨t₀, ht₀⟩ := hI; refine ⟨fun γ n hn ↦ ?_⟩
  obtain ⟨K, hKc, hK_nhds⟩ := exists_compact_mem_nhds (evalRestriction Γ t₀ ht₀ γ)
  let M : Set (PathRestriction Γ I) := evalRestriction Γ t₀ ht₀ ⁻¹' K
  have hM_comp : IsCompact M := isCompact_evalRestriction_preimage Γ t₀ ht₀ hKc
  have hM_nhds : M ∈ 𝓝 γ := (continuous_evalRestriction Γ t₀ ht₀).continuousAt hK_nhds
  obtain ⟨U, hUn, hUo, hγU⟩ := mem_nhds_iff.mp hn
  obtain ⟨V, W, hVo, hWo, hMU_V, hγW, hVW⟩ :=
    (hM_comp.diff hUo).separation_of_notMem (fun (h : γ ∈ M \ U) ↦ h.2 hγU)
  refine ⟨M ∩ Vᶜ, inter_mem hM_nhds (mem_of_superset (hWo.mem_nhds hγW) fun x hxW hxV ↦
    Disjoint.le_bot hVW ⟨hxV, hxW⟩), fun x hx ↦ hUn ?_, hM_comp.inter_right hVo.isClosed_compl⟩
  by_contra hxU; exact hx.2 (hMU_V ⟨hx.1, hxU⟩)
/-- Properness of `restrictTo Γ I : Γ → PathRestriction Γ I` for nonempty `I ⊆ ℝ`. -/
theorem isProperMap_restrictTo [T2Space Y] [WeaklyLocallyCompactSpace Y] {I : Set ℝ}
    (hI : I.Nonempty) : IsProperMap (restrictTo Γ I) := by
  have _ := locallyCompactSpace_pathRestriction Γ hI; obtain ⟨t₀, ht₀⟩ := hI
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_restrictTo Γ I, fun K hK ↦ ?_⟩
  exact (Γ.isCompact_evalAt_preimage t₀
    (hK.image (continuous_evalRestriction Γ t₀ ht₀))).of_isClosed_subset
    (hK.isClosed.preimage (continuous_restrictTo Γ I)) fun γ hγ ↦ ⟨restrictTo Γ I γ, hγ, rfl⟩
/-- Quotient-map property of `restrictTo Γ I` for nonempty `I ⊆ ℝ`. -/
theorem isQuotientMap_restrictTo [T2Space Y] [WeaklyLocallyCompactSpace Y] {I : Set ℝ}
    (hI : I.Nonempty) : IsQuotientMap (restrictTo Γ I) :=
  (isProperMap_restrictTo Γ hI).isClosedMap.isQuotientMap
    (continuous_restrictTo Γ I) (surjective_restrictTo Γ I)
/-- Second-countability of `PathRestriction Γ I` when `I` is locally compact. -/
theorem secondCountableTopology_pathRestriction [SecondCountableTopology Y] {I : Set ℝ}
    [LocallyCompactSpace I] : SecondCountableTopology (PathRestriction Γ I) :=
  let _ : SecondCountableTopology C(I, Y) := ContinuousMap.instSecondCountableTopology
  Subtype.secondCountableTopology _
/-- Closedness of `range (restrictPath Γ I)` in `C(I, Y)` for nonempty locally compact `I`. -/
theorem isClosed_range_restrictPath [T2Space Y] [WeaklyLocallyCompactSpace Y]
    [SecondCountableTopology Y] {I : Set ℝ} [LocallyCompactSpace I] (hI : I.Nonempty) :
    IsClosed (range (restrictPath Γ I)) := by
  have _ : SecondCountableTopology C(I, Y) := ContinuousMap.instSecondCountableTopology
  obtain ⟨t₀, ht₀⟩ := hI
  exact (isProperMap_iff_isCompact_preimage.mpr ⟨continuous_restrictPath Γ I, fun K hK ↦
    (Γ.isCompact_evalAt_preimage t₀
      (hK.image (continuous_eval_const (⟨t₀, ht₀⟩ : I)))).of_isClosed_subset
      (hK.isClosed.preimage (continuous_restrictPath Γ I))
      fun γ hγ ↦ ⟨restrictPath Γ I γ, hγ, rfl⟩⟩).isClosed_range
/-- Surjectivity of pushforward along `restrictTo Γ I` on `VagueProb` for nonempty `I ⊆ ℝ`. -/
theorem surjective_map_restrictTo [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    {I : Set ℝ} (hI : I.Nonempty) (ν : VagueProb (PathRestriction Γ I)) :
    ∃ η : VagueProb Γ, η.toMeasure.map (restrictTo Γ I) = ν.toMeasure := by
  have _ := locallyCompactSpace_pathRestriction Γ hI
  have _ : Nonempty Γ := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    have _ : IsEmpty (PathRestriction Γ I) := ⟨fun g ↦ let ⟨γ, _⟩ := g.2; hempty.false γ⟩
    exact one_ne_zero (by
      rw [← measure_univ (μ := ν.toMeasure), Measure.eq_zero_of_isEmpty (μ := ν.toMeasure)]; simp)
  obtain ⟨sel, hsel_meas, hsel_inv⟩ := exists_borel_section_on_range (continuous_restrictTo Γ I)
  refine ⟨VagueProb.ofMeasure (ν.toMeasure.map sel), ?_⟩
  rw [VagueProb.toMeasure_ofMeasure, Measure.map_map (measurable_restrictTo Γ I) hsel_meas,
    show restrictTo Γ I ∘ sel = id from funext fun g ↦ hsel_inv g (surjective_restrictTo Γ I g),
    Measure.map_id]
end PathRestrictions

section PathRestrictionsUniform
variable {Y : Type*} [UniformSpace Y] (Γ : AdmissiblePathSpace Y)
/-- Uniform continuity of `evalRestriction Γ t ht` for compact convergence. -/
theorem uniformContinuous_evalRestriction {I : Set ℝ} (t : ℝ) (ht : t ∈ I) :
    UniformContinuous (evalRestriction Γ t ht) :=
  (PaperLib.ContinuousMap.uniformContinuous_eval_const (⟨t, ht⟩ : I)).comp
    uniformContinuous_subtype_val
/-- Completeness of `PathRestriction Γ I` for nonempty `I ⊆ ℝ` when `Y` is locally compact
complete. -/
theorem completeSpace_pathRestriction [WeaklyLocallyCompactSpace Y] [CompleteSpace Y] {I : Set ℝ}
    (hI : I.Nonempty) : CompleteSpace (PathRestriction Γ I) := by
  obtain ⟨t₀, ht₀⟩ := hI; refine ⟨fun {l} hl ↦ ?_⟩
  obtain ⟨y, hy⟩ := CompleteSpace.complete (hl.map (uniformContinuous_evalRestriction Γ t₀ ht₀))
  obtain ⟨K, hKc, hK_nhds⟩ := exists_compact_mem_nhds y
  obtain ⟨γ, _, hγ⟩ := (isCompact_evalRestriction_preimage Γ t₀ ht₀ hKc).isComplete l hl
    (le_principal_iff.mpr (hy hK_nhds)); exact ⟨γ, hγ⟩
end PathRestrictionsUniform

/-! ### 2. Splitting Maps `splitPair`, `splitAt`, and Coverage Counterexample -/

section SplittingMaps
variable {Y : Type*} [TopologicalSpace Y] (Γ : AdmissiblePathSpace Y)

/-- Splitting map `r^{I₁} × r^{I₂} : Γ|_I → Γ|_{I₁} × Γ|_{I₂}` for `I₁ ∪ I₂ = I`. -/
@[expose] def splitPair {I₁ I₂ I : Set ℝ} (hI : I₁ ∪ I₂ = I) (γ : PathRestriction Γ I) :
    PathRestriction Γ I₁ × PathRestriction Γ I₂ :=
  (restrictSub Γ (hI ▸ subset_union_left) γ, restrictSub Γ (hI ▸ subset_union_right) γ)
theorem splitPair_def {I₁ I₂ I : Set ℝ} (hI : I₁ ∪ I₂ = I) (γ : PathRestriction Γ I) :
    splitPair Γ hI γ =
      (restrictSub Γ (hI ▸ subset_union_left) γ, restrictSub Γ (hI ▸ subset_union_right) γ) := rfl
@[simp] theorem splitPair_fst {I₁ I₂ I : Set ℝ} (hI : I₁ ∪ I₂ = I) (γ : PathRestriction Γ I) :
    (splitPair Γ hI γ).1 = restrictSub Γ (hI ▸ subset_union_left) γ := rfl
@[simp] theorem splitPair_snd {I₁ I₂ I : Set ℝ} (hI : I₁ ∪ I₂ = I) (γ : PathRestriction Γ I) :
    (splitPair Γ hI γ).2 = restrictSub Γ (hI ▸ subset_union_right) γ := rfl
/-- Injectivity of `splitPair Γ hI` when `I₁ ∪ I₂ = I`. -/
theorem injective_splitPair {I₁ I₂ I : Set ℝ} (hI : I₁ ∪ I₂ = I) : Injective (splitPair Γ hI) :=
  fun _ _ h ↦ by
    ext ⟨s, hs⟩; rcases (hI.symm ▸ hs : s ∈ I₁ ∪ I₂) with hs₁ | hs₂
    · exact congrArg (fun p : PathRestriction Γ I₁ × PathRestriction Γ I₂ ↦ p.1.1 ⟨s, hs₁⟩) h
    · exact congrArg (fun p : PathRestriction Γ I₁ × PathRestriction Γ I₂ ↦ p.2.1 ⟨s, hs₂⟩) h
@[fun_prop] theorem continuous_splitPair {I₁ I₂ I : Set ℝ} (hI : I₁ ∪ I₂ = I) :
    Continuous (splitPair Γ hI) := (continuous_restrictSub Γ _).prodMk (continuous_restrictSub Γ _)
@[fun_prop] theorem measurable_splitPair {I₁ I₂ I : Set ℝ} (hI : I₁ ∪ I₂ = I) :
    Measurable (splitPair Γ hI) := (measurable_restrictSub Γ _).prodMk (measurable_restrictSub Γ _)
/-- Properness of `splitPair Γ hI` for nonempty `I₁, I₂`. -/
theorem isProperMap_splitPair [T2Space Y] [WeaklyLocallyCompactSpace Y] {I₁ I₂ I : Set ℝ}
    (hI : I₁ ∪ I₂ = I) (hI₁ : I₁.Nonempty) (hI₂ : I₂.Nonempty) : IsProperMap (splitPair Γ hI) := by
  have _ := locallyCompactSpace_pathRestriction Γ hI₁
  have _ := locallyCompactSpace_pathRestriction Γ hI₂; obtain ⟨t₀, ht₀⟩ := hI₁
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_splitPair Γ hI, fun K hK ↦ ?_⟩
  exact (isCompact_evalRestriction_preimage Γ t₀ (hI ▸ Or.inl ht₀)
    ((hK.image continuous_fst).image (continuous_evalRestriction Γ t₀ ht₀))).of_isClosed_subset
    (hK.isClosed.preimage (continuous_splitPair Γ hI))
    fun γ hγ ↦ ⟨(splitPair Γ hI γ).1, ⟨splitPair Γ hI γ, hγ, rfl⟩, rfl⟩
/-- Closed-embedding property of `splitPair Γ hI` for nonempty `I₁, I₂`. -/
theorem isClosedEmbedding_splitPair [T2Space Y] [WeaklyLocallyCompactSpace Y] {I₁ I₂ I : Set ℝ}
    (hI : I₁ ∪ I₂ = I) (hI₁ : I₁.Nonempty) (hI₂ : I₂.Nonempty) :
    IsClosedEmbedding (splitPair Γ hI) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_splitPair Γ hI)
    (injective_splitPair Γ hI) (isProperMap_splitPair Γ hI hI₁ hI₂).isClosedMap
/-- Measurable-embedding property of `splitPair Γ hI` for nonempty locally compact `I₁, I₂`. -/
theorem measurableEmbedding_splitPair [T2Space Y] [WeaklyLocallyCompactSpace Y]
    [SecondCountableTopology Y] {I₁ I₂ I : Set ℝ} (hI : I₁ ∪ I₂ = I) [LocallyCompactSpace I₁]
    [LocallyCompactSpace I₂] (hI₁ : I₁.Nonempty) (hI₂ : I₂.Nonempty) :
    MeasurableEmbedding (splitPair Γ hI) :=
  let _ := secondCountableTopology_pathRestriction Γ (I := I₁)
  let _ := secondCountableTopology_pathRestriction Γ (I := I₂)
  (isClosedEmbedding_splitPair Γ hI hI₁ hI₂).measurableEmbedding
/-- The Borel measurable space on `PathRestriction Γ I` is the pullback along `splitPair Γ hI`. -/
theorem comap_splitPair_eq [T2Space Y] [WeaklyLocallyCompactSpace Y] [SecondCountableTopology Y]
    {I₁ I₂ I : Set ℝ} (hI : I₁ ∪ I₂ = I) [LocallyCompactSpace I₁] [LocallyCompactSpace I₂]
    (hI₁ : I₁.Nonempty) (hI₂ : I₂.Nonempty) :
    (inferInstance : MeasurableSpace (PathRestriction Γ I)) =
      MeasurableSpace.comap (splitPair Γ hI) inferInstance :=
  (measurableEmbedding_splitPair Γ hI hI₁ hI₂).comap_eq.symm

/-- Splitting map `r^{(-∞, t]} × r^{[t, +∞)} : Γ → Γ|_{(-∞, t]} × Γ|_{[t, +∞)}` at time `t`. -/
@[expose] def splitAt (t : ℝ) (γ : Γ) : PathRestriction Γ (Iic t) × PathRestriction Γ (Ici t) :=
  (restrictTo Γ (Iic t) γ, restrictTo Γ (Ici t) γ)
theorem splitAt_def (t : ℝ) (γ : Γ) :
    splitAt Γ t γ = (restrictTo Γ (Iic t) γ, restrictTo Γ (Ici t) γ) := rfl
@[simp] theorem splitAt_fst (t : ℝ) (γ : Γ) : (splitAt Γ t γ).1 = restrictTo Γ (Iic t) γ := rfl
@[simp] theorem splitAt_snd (t : ℝ) (γ : Γ) : (splitAt Γ t γ).2 = restrictTo Γ (Ici t) γ := rfl
/-- Factorization of `splitAt Γ t` through `(pathRestrictionUnivHomeomorph Γ).symm`. -/
theorem splitAt_eq_splitPair_comp (t : ℝ) :
    splitAt Γ t = splitPair Γ (Iic_union_Ici (a := t)) ∘ (pathRestrictionUnivHomeomorph Γ).symm :=
  by ext γ ⟨s, hs⟩ <;> rfl
/-- Injectivity of `splitAt Γ t`. -/
theorem injective_splitAt (t : ℝ) : Injective (splitAt Γ t) := by
  rw [splitAt_eq_splitPair_comp]
  exact (injective_splitPair Γ _).comp (pathRestrictionUnivHomeomorph Γ).symm.injective
@[fun_prop] theorem continuous_splitAt (t : ℝ) : Continuous (splitAt Γ t) :=
  (continuous_restrictTo Γ _).prodMk (continuous_restrictTo Γ _)
@[fun_prop] theorem measurable_splitAt (t : ℝ) : Measurable (splitAt Γ t) :=
  (measurable_restrictTo Γ _).prodMk (measurable_restrictTo Γ _)
/-- Closed-embedding property of `splitAt Γ t`. -/
theorem isClosedEmbedding_splitAt [T2Space Y] [WeaklyLocallyCompactSpace Y] (t : ℝ) :
    IsClosedEmbedding (splitAt Γ t) := by
  rw [splitAt_eq_splitPair_comp]
  exact (isClosedEmbedding_splitPair Γ (Iic_union_Ici (a := t)) ⟨t, le_rfl⟩ ⟨t, le_rfl⟩).comp
    (pathRestrictionUnivHomeomorph Γ).symm.isClosedEmbedding
/-- Measurable-embedding property of `splitAt Γ t`. -/
theorem measurableEmbedding_splitAt [T2Space Y] [WeaklyLocallyCompactSpace Y]
    [SecondCountableTopology Y] (t : ℝ) : MeasurableEmbedding (splitAt Γ t) :=
  let _ : LocallyCompactSpace (Iic t) := isClosed_Iic.locallyCompactSpace
  let _ : LocallyCompactSpace (Ici t) := isClosed_Ici.locallyCompactSpace
  let _ := secondCountableTopology_pathRestriction Γ (I := Iic t)
  let _ := secondCountableTopology_pathRestriction Γ (I := Ici t)
  (isClosedEmbedding_splitAt Γ t).measurableEmbedding
/-- The Borel measurable space on `Γ` equals the pullback along `splitAt Γ t`. -/
theorem comap_splitAt_eq [T2Space Y] [WeaklyLocallyCompactSpace Y] [SecondCountableTopology Y]
    (t : ℝ) : (inferInstance : MeasurableSpace Γ) =
      MeasurableSpace.comap (splitAt Γ t) inferInstance :=
  (measurableEmbedding_splitAt Γ t).comap_eq.symm
end SplittingMaps

section SplittingCoverage
variable {Y : Type*} [TopologicalSpace Y] {Γ : AdmissiblePathSpace Y}
/-- Under gluing closure, any pair `(γ₁, γ₂) ∈ Γ|_{I₁} × Γ|_{I₂}` agreeing at `t ∈ I₁ ∩ I₂`
(with `I₁ ≤ I₂`) lies in `range (splitPair Γ hI)`. -/
theorem mem_range_splitPair_of_eval_eq (hΓ : Γ.IsGluingClosed) {I₁ I₂ I : Set ℝ} (hI : I₁ ∪ I₂ = I)
    {t : ℝ} (ht₁ : t ∈ I₁) (ht₂ : t ∈ I₂) (hle : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, t₁ ≤ t₂)
    {γ₁ : PathRestriction Γ I₁} {γ₂ : PathRestriction Γ I₂}
    (heq : evalRestriction Γ t ht₁ γ₁ = evalRestriction Γ t ht₂ γ₂) :
    (γ₁, γ₂) ∈ range (splitPair Γ hI) := by
  obtain ⟨g₁, rfl⟩ := surjective_restrictTo Γ I₁ γ₁
  obtain ⟨g₂, rfl⟩ := surjective_restrictTo Γ I₂ γ₂
  refine ⟨restrictTo Γ I (Γ.glue hΓ t g₁ g₂ heq), Prod.ext ?_ ?_⟩
  · ext ⟨s, hs⟩; exact gluePath_apply_of_le g₁.1 g₂.1 heq (hle s hs t ht₂)
  · ext ⟨s, hs⟩; exact gluePath_apply_of_ge g₁.1 g₂.1 heq (hle t ht₁ s hs)
/-- Coverage `S₁ᶜ ×ˢ S₂ᶜ ⊆ range (splitPair Γ hI)` for `{γ | γ(t) ≠ x}` under gluing closure. -/
theorem compl_eval_prod_subset_range_splitPair (hΓ : Γ.IsGluingClosed) {I₁ I₂ I : Set ℝ}
    (hI : I₁ ∪ I₂ = I) {t : ℝ} (ht₁ : t ∈ I₁) (ht₂ : t ∈ I₂) (hle : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, t₁ ≤ t₂)
    (x : Y) : {γ : PathRestriction Γ I₁ | evalRestriction Γ t ht₁ γ ≠ x}ᶜ ×ˢ
      {γ : PathRestriction Γ I₂ | evalRestriction Γ t ht₂ γ ≠ x}ᶜ ⊆ range (splitPair Γ hI) :=
  fun ⟨_, _⟩ ⟨h₁, h₂⟩ ↦
    mem_range_splitPair_of_eval_eq hΓ hI ht₁ ht₂ hle ((not_not.mp h₁).trans (not_not.mp h₂).symm)
/-- Coverage `S₁ᶜ ×ˢ S₂ᶜ ⊆ range (splitAt Γ t)` for `{γ | γ(t) ≠ x}` on gluing-closed `Γ`. -/
theorem compl_eval_prod_subset_range_splitAt (hΓ : Γ.IsGluingClosed) (t : ℝ) (x : Y) :
    {γ : PathRestriction Γ (Iic t) | evalRestriction Γ t le_rfl γ ≠ x}ᶜ ×ˢ
      {γ : PathRestriction Γ (Ici t) | evalRestriction Γ t le_rfl γ ≠ x}ᶜ ⊆
      range (splitAt Γ t) := by
  rw [splitAt_eq_splitPair_comp, range_comp,
    (pathRestrictionUnivHomeomorph Γ).symm.surjective.range_eq, image_univ]
  exact compl_eval_prod_subset_range_splitPair hΓ (Iic_union_Ici (a := t)) le_rfl le_rfl
    (fun _ h₁ _ h₂ ↦ le_trans h₁ h₂) x
end SplittingCoverage

/-- Counterexample refuting `(S₁ ×ˢ S₂)ᶜ ⊆ range (splitAt (lipschitzPathSpace L) t)` for
`S₁ = {γ ∈ Γ|_{(-∞, t]} : γ(t) ≠ 0}` and `S₂ = {γ ∈ Γ|_{[t, +∞)} : γ(t) ≠ 0}`, witnessed by
constant paths `0` on `(-∞, t]` and `1` on `[t, +∞)`. -/
theorem not_compl_prod_subset_range_splitAt_lipschitz (L : ℝ≥0) (t : ℝ) :
    ¬ (({γ : PathRestriction (lipschitzPathSpace L) (Iic t) |
          evalRestriction (lipschitzPathSpace L) t le_rfl γ ≠ 0} ×ˢ
        {γ : PathRestriction (lipschitzPathSpace L) (Ici t) |
          evalRestriction (lipschitzPathSpace L) t le_rfl γ ≠ 0})ᶜ ⊆
      range (splitAt (lipschitzPathSpace L) t)) := by
  intro hsub; let Γ := lipschitzPathSpace L
  let c0 : Γ := ⟨ContinuousMap.const ℝ (0 : ℝ), (LipschitzWith.const 0).weaken (zero_le : 0 ≤ L)⟩
  let c1 : Γ := ⟨ContinuousMap.const ℝ (1 : ℝ), (LipschitzWith.const 1).weaken (zero_le : 0 ≤ L)⟩
  obtain ⟨γ, hγ⟩ := hsub (a := (restrictTo Γ (Iic t) c0, restrictTo Γ (Ici t) c1))
    (fun hmem ↦ hmem.1 rfl)
  exact zero_ne_one ((congrArg (evalRestriction Γ t le_rfl) (congrArg Prod.fst hγ)).symm.trans
    (congrArg (evalRestriction Γ t le_rfl) (congrArg Prod.snd hγ)))

/-! ### 3. Tensor Products `tensorAt` and `markovTensorAt` at `(t, x)` -/

section TensorAt
variable {Y : Type*} [TopologicalSpace Y]

/-- Tensor product `ν₁ ⊗ ν₂` on `PathRestriction Γ I` via `tensorThrough (splitPair Γ hI)`. -/
@[expose] def tensorAt (Γ : AdmissiblePathSpace Y) {I₁ I₂ I : Set ℝ} (hI : I₁ ∪ I₂ = I)
    (ν₁ : Measure (PathRestriction Γ I₁)) (ν₂ : Measure (PathRestriction Γ I₂)) :
    Measure (PathRestriction Γ I) := tensorThrough (splitPair Γ hI) ν₁ ν₂
theorem tensorAt_def (Γ : AdmissiblePathSpace Y) {I₁ I₂ I : Set ℝ} (hI : I₁ ∪ I₂ = I)
    (ν₁ : Measure (PathRestriction Γ I₁)) (ν₂ : Measure (PathRestriction Γ I₂)) :
    tensorAt Γ hI ν₁ ν₂ = tensorThrough (splitPair Γ hI) ν₁ ν₂ := rfl

/-- Tensor product `ν₁ ⊗_t ν₂` on `Γ` via `tensorThrough (splitAt Γ t)`. -/
@[expose] def markovTensorAt (Γ : AdmissiblePathSpace Y) (t : ℝ)
    (ν₁ : Measure (PathRestriction Γ (Iic t))) (ν₂ : Measure (PathRestriction Γ (Ici t))) :
    Measure Γ := tensorThrough (splitAt Γ t) ν₁ ν₂
theorem markovTensorAt_def (Γ : AdmissiblePathSpace Y) (t : ℝ)
    (ν₁ : Measure (PathRestriction Γ (Iic t))) (ν₂ : Measure (PathRestriction Γ (Ici t))) :
    markovTensorAt Γ t ν₁ ν₂ = tensorThrough (splitAt Γ t) ν₁ ν₂ := rfl

private lemma measurableSet_evalRestriction_ne [T1Space Y]
    (Γ : AdmissiblePathSpace Y) {I : Set ℝ} (t : ℝ) (ht : t ∈ I) (x : Y) :
    MeasurableSet {γ : PathRestriction Γ I | evalRestriction Γ t ht γ ≠ x} :=
  ((isClosed_singleton (x := x)).preimage (continuous_evalRestriction Γ t ht)).measurableSet.compl

/-- Support-coverage witness for `tensorAt` when `ν₁` and `ν₂` concentrate on `{γ(t) = x}`. -/
theorem tensorAt_hsupp [T1Space Y] {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed)
    {I₁ I₂ I : Set ℝ} (hI : I₁ ∪ I₂ = I) {t : ℝ} (ht₁ : t ∈ I₁) (ht₂ : t ∈ I₂)
    (hle : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, t₁ ≤ t₂) {x : Y}
    {ν₁ : Measure (PathRestriction Γ I₁)} {ν₂ : Measure (PathRestriction Γ I₂)}
    (hν₁ : ν₁ {γ | evalRestriction Γ t ht₁ γ ≠ x} = 0)
    (hν₂ : ν₂ {γ | evalRestriction Γ t ht₂ γ ≠ x} = 0) :
    ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ range (splitPair Γ hI) ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0 :=
  ⟨_, _, measurableSet_evalRestriction_ne Γ t ht₁ x, measurableSet_evalRestriction_ne Γ t ht₂ x,
    compl_eval_prod_subset_range_splitPair hΓ hI ht₁ ht₂ hle x, hν₁, hν₂⟩

/-- Support-coverage witness for `markovTensorAt` when `ν₁` and `ν₂` concentrate on `{γ(t) = x}`. -/
theorem markovTensorAt_hsupp [T1Space Y] {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed)
    (t : ℝ) {x : Y} {ν₁ : Measure (PathRestriction Γ (Iic t))}
    {ν₂ : Measure (PathRestriction Γ (Ici t))}
    (hν₁ : ν₁ {γ | evalRestriction Γ t le_rfl γ ≠ x} = 0)
    (hν₂ : ν₂ {γ | evalRestriction Γ t le_rfl γ ≠ x} = 0) :
    ∃ S₁ S₂, MeasurableSet S₁ ∧ MeasurableSet S₂ ∧
      S₁ᶜ ×ˢ S₂ᶜ ⊆ range (splitAt Γ t) ∧ ν₁ S₁ = 0 ∧ ν₂ S₂ = 0 :=
  ⟨_, _, measurableSet_evalRestriction_ne Γ t le_rfl x,
    measurableSet_evalRestriction_ne Γ t le_rfl x,
    compl_eval_prod_subset_range_splitAt hΓ t x, hν₁, hν₂⟩

/-- Continuity of piecewise gluing `(γ₁, γ₂) ↦ Γ.glue hΓ t γ₁ γ₂ _` on `(Γ.evalAt t ⁻¹' {x})²`. -/
@[fun_prop] theorem continuous_glue_fiber {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed)
    (t : ℝ) (x : Y) : Continuous (fun p : (Γ.evalAt t ⁻¹' {x}) × (Γ.evalAt t ⁻¹' {x}) ↦
      Γ.glue hΓ t p.1.1 p.2.1 (p.1.2.trans p.2.2.symm)) := by
  let φ : (Γ.evalAt t ⁻¹' {x}) × (Γ.evalAt t ⁻¹' {x}) → {q : Γ × Γ // q.1.1 t = q.2.1 t} :=
    fun p ↦ ⟨(p.1.1, p.2.1), p.1.2.trans p.2.2.symm⟩
  exact (continuous_glue_diag hΓ t).comp (((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _ : Continuous φ)

variable [T2Space Y] [WeaklyLocallyCompactSpace Y] [SecondCountableTopology Y]
  {Γ : AdmissiblePathSpace Y}

section TensorAtProps
variable {I₁ I₂ I : Set ℝ} [LocallyCompactSpace I₁] [LocallyCompactSpace I₂] {t : ℝ} {x : Y}
/-- Characterizing pushforward `(tensorAt Γ hI ν₁ ν₂).map (splitPair Γ hI) = ν₁.prod ν₂`. -/
theorem map_tensorAt (hΓ : Γ.IsGluingClosed) (hI : I₁ ∪ I₂ = I) (ht₁ : t ∈ I₁) (ht₂ : t ∈ I₂)
    (hle : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, t₁ ≤ t₂) (ν₁ : Measure (PathRestriction Γ I₁))
    (ν₂ : Measure (PathRestriction Γ I₂)) [SFinite ν₂]
    (hν₁ : ν₁ {γ | evalRestriction Γ t ht₁ γ ≠ x} = 0)
    (hν₂ : ν₂ {γ | evalRestriction Γ t ht₂ γ ≠ x} = 0) :
    (tensorAt Γ hI ν₁ ν₂).map (splitPair Γ hI) = ν₁.prod ν₂ :=
  map_tensorThrough (injective_splitPair Γ hI) (comap_splitPair_eq Γ hI ⟨t, ht₁⟩ ⟨t, ht₂⟩)
    ν₁ ν₂ (tensorAt_hsupp hΓ hI ht₁ ht₂ hle hν₁ hν₂)
/-- Probability-measure preservation for `tensorAt`. -/
theorem isProbabilityMeasure_tensorAt (hΓ : Γ.IsGluingClosed) (hI : I₁ ∪ I₂ = I) (ht₁ : t ∈ I₁)
    (ht₂ : t ∈ I₂) (hle : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, t₁ ≤ t₂) (ν₁ : Measure (PathRestriction Γ I₁))
    (ν₂ : Measure (PathRestriction Γ I₂)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hν₁ : ν₁ {γ | evalRestriction Γ t ht₁ γ ≠ x} = 0)
    (hν₂ : ν₂ {γ | evalRestriction Γ t ht₂ γ ≠ x} = 0) :
    IsProbabilityMeasure (tensorAt Γ hI ν₁ ν₂) :=
  isProbabilityMeasure_tensorThrough (injective_splitPair Γ hI)
    (comap_splitPair_eq Γ hI ⟨t, ht₁⟩ ⟨t, ht₂⟩) ν₁ ν₂ (tensorAt_hsupp hΓ hI ht₁ ht₂ hle hν₁ hν₂)
/-- First marginal of `tensorAt Γ hI ν₁ ν₂` when `ν₂` is a probability measure. -/
theorem tensorAt_fst_map (hΓ : Γ.IsGluingClosed) (hI : I₁ ∪ I₂ = I) (ht₁ : t ∈ I₁) (ht₂ : t ∈ I₂)
    (hle : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, t₁ ≤ t₂) (ν₁ : Measure (PathRestriction Γ I₁))
    (ν₂ : Measure (PathRestriction Γ I₂)) [IsProbabilityMeasure ν₂]
    (hν₁ : ν₁ {γ | evalRestriction Γ t ht₁ γ ≠ x} = 0)
    (hν₂ : ν₂ {γ | evalRestriction Γ t ht₂ γ ≠ x} = 0) :
    (tensorAt Γ hI ν₁ ν₂).map (restrictSub Γ (hI ▸ subset_union_left)) = ν₁ :=
  tensorThrough_fst_map (injective_splitPair Γ hI)
    (comap_splitPair_eq Γ hI ⟨t, ht₁⟩ ⟨t, ht₂⟩) ν₁ ν₂ (tensorAt_hsupp hΓ hI ht₁ ht₂ hle hν₁ hν₂)
/-- Second marginal of `tensorAt Γ hI ν₁ ν₂` when `ν₁` is a probability measure. -/
theorem tensorAt_snd_map (hΓ : Γ.IsGluingClosed) (hI : I₁ ∪ I₂ = I) (ht₁ : t ∈ I₁) (ht₂ : t ∈ I₂)
    (hle : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, t₁ ≤ t₂) (ν₁ : Measure (PathRestriction Γ I₁))
    (ν₂ : Measure (PathRestriction Γ I₂)) [IsProbabilityMeasure ν₁] [SFinite ν₂]
    (hν₁ : ν₁ {γ | evalRestriction Γ t ht₁ γ ≠ x} = 0)
    (hν₂ : ν₂ {γ | evalRestriction Γ t ht₂ γ ≠ x} = 0) :
    (tensorAt Γ hI ν₁ ν₂).map (restrictSub Γ (hI ▸ subset_union_right)) = ν₂ :=
  tensorThrough_snd_map (injective_splitPair Γ hI)
    (comap_splitPair_eq Γ hI ⟨t, ht₁⟩ ⟨t, ht₂⟩) ν₁ ν₂ (tensorAt_hsupp hΓ hI ht₁ ht₂ hle hν₁ hν₂)
end TensorAtProps

section MarkovTensorAtProps
variable {x : Y}
/-- Characterizing pushforward `(markovTensorAt Γ t ν₁ ν₂).map (splitAt Γ t) = ν₁.prod ν₂`. -/
theorem map_markovTensorAt (hΓ : Γ.IsGluingClosed) (t : ℝ)
    (ν₁ : Measure (PathRestriction Γ (Iic t))) (ν₂ : Measure (PathRestriction Γ (Ici t)))
    [SFinite ν₂] (hν₁ : ν₁ {γ | evalRestriction Γ t le_rfl γ ≠ x} = 0)
    (hν₂ : ν₂ {γ | evalRestriction Γ t le_rfl γ ≠ x} = 0) :
    (markovTensorAt Γ t ν₁ ν₂).map (splitAt Γ t) = ν₁.prod ν₂ :=
  map_tensorThrough (injective_splitAt Γ t) (comap_splitAt_eq Γ t) ν₁ ν₂
    (markovTensorAt_hsupp hΓ t hν₁ hν₂)
/-- Probability-measure preservation for `markovTensorAt`. -/
theorem isProbabilityMeasure_markovTensorAt (hΓ : Γ.IsGluingClosed) (t : ℝ)
    (ν₁ : Measure (PathRestriction Γ (Iic t))) (ν₂ : Measure (PathRestriction Γ (Ici t)))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hν₁ : ν₁ {γ | evalRestriction Γ t le_rfl γ ≠ x} = 0)
    (hν₂ : ν₂ {γ | evalRestriction Γ t le_rfl γ ≠ x} = 0) :
    IsProbabilityMeasure (markovTensorAt Γ t ν₁ ν₂) :=
  isProbabilityMeasure_tensorThrough (injective_splitAt Γ t) (comap_splitAt_eq Γ t) ν₁ ν₂
    (markovTensorAt_hsupp hΓ t hν₁ hν₂)
/-- Past marginal `(markovTensorAt Γ t ν₁ ν₂).map (restrictTo Γ (Iic t)) = ν₁`. -/
theorem markovTensorAt_fst_map (hΓ : Γ.IsGluingClosed) (t : ℝ)
    (ν₁ : Measure (PathRestriction Γ (Iic t))) (ν₂ : Measure (PathRestriction Γ (Ici t)))
    [IsProbabilityMeasure ν₂] (hν₁ : ν₁ {γ | evalRestriction Γ t le_rfl γ ≠ x} = 0)
    (hν₂ : ν₂ {γ | evalRestriction Γ t le_rfl γ ≠ x} = 0) :
    (markovTensorAt Γ t ν₁ ν₂).map (restrictTo Γ (Iic t)) = ν₁ :=
  tensorThrough_fst_map (injective_splitAt Γ t) (comap_splitAt_eq Γ t) ν₁ ν₂
    (markovTensorAt_hsupp hΓ t hν₁ hν₂)
/-- Future marginal `(markovTensorAt Γ t ν₁ ν₂).map (restrictTo Γ (Ici t)) = ν₂`. -/
theorem markovTensorAt_snd_map (hΓ : Γ.IsGluingClosed) (t : ℝ)
    (ν₁ : Measure (PathRestriction Γ (Iic t))) (ν₂ : Measure (PathRestriction Γ (Ici t)))
    [IsProbabilityMeasure ν₁] [SFinite ν₂] (hν₁ : ν₁ {γ | evalRestriction Γ t le_rfl γ ≠ x} = 0)
    (hν₂ : ν₂ {γ | evalRestriction Γ t le_rfl γ ≠ x} = 0) :
    (markovTensorAt Γ t ν₁ ν₂).map (restrictTo Γ (Ici t)) = ν₂ :=
  tensorThrough_snd_map (injective_splitAt Γ t) (comap_splitAt_eq Γ t) ν₁ ν₂
    (markovTensorAt_hsupp hΓ t hν₁ hν₂)
/-- Compatibility between `markovTensorAt` and `tensorAt` via `pathRestrictionUnivHomeomorph Γ`. -/
theorem markovTensorAt_eq_map_tensorAt (hΓ : Γ.IsGluingClosed) (t : ℝ)
    (ν₁ : Measure (PathRestriction Γ (Iic t))) (ν₂ : Measure (PathRestriction Γ (Ici t)))
    [SFinite ν₂] (hν₁ : ν₁ {γ | evalRestriction Γ t le_rfl γ ≠ x} = 0)
    (hν₂ : ν₂ {γ | evalRestriction Γ t le_rfl γ ≠ x} = 0) : markovTensorAt Γ t ν₁ ν₂ =
      (tensorAt Γ (Iic_union_Ici (a := t)) ν₁ ν₂).map (pathRestrictionUnivHomeomorph Γ) := by
  have _ : LocallyCompactSpace (Iic t) := isClosed_Iic.locallyCompactSpace
  have _ : LocallyCompactSpace (Ici t) := isClosed_Ici.locallyCompactSpace
  have hcomm : splitAt Γ t ∘ pathRestrictionUnivHomeomorph Γ =
      Prod.map id id ∘ splitPair Γ (Iic_union_Ici (a := t)) := by ext g ⟨s, hs⟩ <;> rfl
  rw [markovTensorAt_def, tensorAt_def]
  simpa only [Measure.map_id] using (tensorThrough_map_map (injective_splitPair Γ _)
    (comap_splitPair_eq Γ (Iic_union_Ici (a := t)) ⟨t, le_rfl⟩ ⟨t, le_rfl⟩)
    (comap_splitAt_eq Γ t) measurable_id measurable_id
    (pathRestrictionUnivHomeomorph Γ).continuous.measurable hcomm ν₁ ν₂
    (tensorAt_hsupp hΓ (Iic_union_Ici (a := t)) le_rfl le_rfl
      (fun _ h₁ _ h₂ ↦ le_trans h₁ h₂) hν₁ hν₂))
/-- Concentration of `markovTensorAt Γ t ν₁ ν₂` on `Γ.evalAt t ⁻¹' {x}`. -/
theorem markovTensorAt_evalAt_compl_null (hΓ : Γ.IsGluingClosed) (t : ℝ)
    (ν₁ : Measure (PathRestriction Γ (Iic t))) (ν₂ : Measure (PathRestriction Γ (Ici t)))
    [SFinite ν₂] (hν₁ : ν₁ {γ | evalRestriction Γ t le_rfl γ ≠ x} = 0)
    (hν₂ : ν₂ {γ | evalRestriction Γ t le_rfl γ ≠ x} = 0) :
    markovTensorAt Γ t ν₁ ν₂ (Γ.evalAt t ⁻¹' {x})ᶜ = 0 :=
  tensorThrough_null_fst (injective_splitAt Γ t) (comap_splitAt_eq Γ t) ν₁ ν₂
    (markovTensorAt_hsupp hΓ t hν₁ hν₂) hν₁
/-- Fiber-product gluing formula for `markovTensorAt` on `F := Γ.evalAt t ⁻¹' {x}`. -/
theorem markovTensorAt_eq_map_glue (hΓ : Γ.IsGluingClosed) (t : ℝ) (μ₁ μ₂ : Measure Γ)
    [IsFiniteMeasure μ₂] (hμ₁ : μ₁ (Γ.evalAt t ⁻¹' {x})ᶜ = 0)
    (hμ₂ : μ₂ (Γ.evalAt t ⁻¹' {x})ᶜ = 0) :
    markovTensorAt Γ t (μ₁.map (restrictTo Γ (Iic t))) (μ₂.map (restrictTo Γ (Ici t))) =
      ((μ₁.comap (Subtype.val : (Γ.evalAt t ⁻¹' {x}) → Γ)).prod
        (μ₂.comap (Subtype.val : (Γ.evalAt t ⁻¹' {x}) → Γ))).map
        (fun p : (Γ.evalAt t ⁻¹' {x}) × (Γ.evalAt t ⁻¹' {x}) ↦
          Γ.glue hΓ t p.1.1 p.2.1 (p.1.2.trans p.2.2.symm)) := by
  let F : Set Γ := Γ.evalAt t ⁻¹' {x}
  have hF_meas : MeasurableSet F :=
    ((isClosed_singleton (x := x)).preimage (Γ.continuous_evalAt t)).measurableSet
  let glueF : F × F → Γ := fun p ↦ Γ.glue hΓ t p.1.1 p.2.1 (p.1.2.trans p.2.2.symm)
  have hcomp : splitAt Γ t ∘ glueF = Prod.map (restrictTo Γ (Iic t) ∘ (Subtype.val : F → Γ))
      (restrictTo Γ (Ici t) ∘ (Subtype.val : F → Γ)) := by
    ext p ⟨s, hs⟩
    · exact gluePath_apply_of_le p.1.1.1 p.2.1.1 (p.1.2.trans p.2.2.symm) hs
    · exact gluePath_apply_of_ge p.1.1.1 p.2.1.1 (p.1.2.trans p.2.2.symm) hs
  rw [markovTensorAt_def]; refine (eq_tensorThrough_of_map_eq (comap_splitAt_eq Γ t) ?_).symm
  rw [Measure.map_map (measurable_splitAt Γ t) (continuous_glue_fiber hΓ t x).measurable, hcomp,
    ← Measure.map_prod_map _ _ ((measurable_restrictTo Γ _).comp measurable_subtype_coe)
      ((measurable_restrictTo Γ _).comp measurable_subtype_coe),
    ← Measure.map_map (measurable_restrictTo Γ _) measurable_subtype_coe,
    ← Measure.map_map (measurable_restrictTo Γ _) measurable_subtype_coe,
    map_comap_subtype_coe hF_meas, map_comap_subtype_coe hF_meas,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ₁),
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ₂)]
end MarkovTensorAtProps
end TensorAt

/-! ### 4. Kernel Pullback Helpers, Single-Time Markovianisation `M_t`, and `IsMarkovMeasure` -/

section KernelPullback
/-- Pointwise identity `Kernel.comapRight (κ₁ ×ₖ κ₂) hf a = tensorThrough f (κ₁ a) (κ₂ a)`. -/
theorem comapRight_prod_apply_eq_tensorThrough {α X X₁ X₂ : Type*} [MeasurableSpace α]
    [MeasurableSpace X] [MeasurableSpace X₁] [MeasurableSpace X₂] {f : X → X₁ × X₂}
    (hf : MeasurableEmbedding f) (κ₁ : Kernel α X₁) (κ₂ : Kernel α X₂) [IsSFiniteKernel κ₁]
    [IsSFiniteKernel κ₂] {a : α} {S₁ : Set X₁} {S₂ : Set X₂} (hsub : S₁ᶜ ×ˢ S₂ᶜ ⊆ range f)
    (h₁ : κ₁ a S₁ = 0) (h₂ : κ₂ a S₂ = 0) :
    Kernel.comapRight (κ₁ ×ₖ κ₂) hf a = tensorThrough f (κ₁ a) (κ₂ a) := by
  refine eq_tensorThrough_of_map_eq hf.comap_eq.symm ?_
  rw [Kernel.comapRight_apply, Kernel.prod_apply, hf.map_comap]
  refine Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ?_)
  have hcompl : (range f)ᶜ ⊆ S₁ ×ˢ univ ∪ univ ×ˢ S₂ := fun ⟨_, _⟩ hx ↦ by
    by_contra hnot; simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or] at hnot
    exact hx (hsub ⟨hnot.1, hnot.2⟩)
  refine measure_mono_null hcompl (measure_union_null ?_ ?_) <;> simp [Measure.prod_prod, h₁, h₂]
/-- Modification of a kernel `K` on a `μ`-null set to a Markov kernel `K' =ᵐ[μ] K`. -/
theorem exists_markovKernel_ae_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Nonempty β] (μ : Measure α) (K : Kernel α β) (hprob : ∀ᵐ a ∂μ, K a univ = 1) :
    ∃ K' : Kernel α β, IsMarkovKernel K' ∧ K' =ᵐ[μ] K := by
  classical
  let N : Set α := {a : α | K a univ ≠ 1}
  have hN_meas : MeasurableSet N :=
    (Kernel.measurable_coe K MeasurableSet.univ) (measurableSet_singleton 1).compl
  let K' : Kernel α β :=
    Kernel.piecewise hN_meas (Kernel.const α (Measure.dirac (Classical.arbitrary β))) K
  refine ⟨K', ⟨fun a ↦ by
    by_cases ha : a ∈ N
    · simp only [K', Kernel.piecewise_apply, ha, ite_true, Kernel.const_apply]; infer_instance
    · simp only [K', Kernel.piecewise_apply, ha, ite_false]; exact ⟨not_not.mp ha⟩⟩, ?_⟩
  have hN0 : μ N = 0 := by simpa [N] using ae_iff.mp hprob
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN0] with a ha
  simp only [K', Kernel.piecewise_apply, ha, ↓reduceIte]
/-- Pushing `ν : Measure Γ` concentrated on `Γ.evalAt t ⁻¹' {x}` forward along `restrictTo Γ I`
concentrates on `{γ ∈ Γ|_I | γ(t) = x}`. -/
theorem map_restrictTo_fiber_null {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    {Γ : AdmissiblePathSpace Y} {I : Set ℝ} {t : ℝ} (ht : t ∈ I) {ν : Measure Γ} {x : Y}
    (hν : ν (Γ.evalAt t ⁻¹' {x})ᶜ = 0) :
    (ν.map (restrictTo Γ I)) {γ | evalRestriction Γ t ht γ ≠ x} = 0 := by
  rwa [Measure.map_apply (measurable_restrictTo Γ I) (measurableSet_evalRestriction_ne Γ t ht x)]
private lemma isFiniteMeasureOnCompacts_of_map_evalAt {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {Γ : AdmissiblePathSpace Y} {μ : VagueRadon Y}
    {ν : Measure Γ} (h0 : ν.map (Γ.evalAt 0) = μ.toMeasure) : IsFiniteMeasureOnCompacts ν :=
  ⟨fun K hK ↦ by
    have hKc : IsCompact (Γ.evalAt 0 '' K) := hK.image (Γ.continuous_evalAt 0)
    calc ν K ≤ ν (Γ.evalAt 0 ⁻¹' (Γ.evalAt 0 '' K)) := measure_mono (subset_preimage_image _ _)
      _ = μ.toMeasure (Γ.evalAt 0 '' K) := by
          rw [← h0, Measure.map_apply (Γ.measurable_evalAt 0) hKc.isClosed.measurableSet]
      _ < ⊤ := hKc.measure_lt_top⟩
end KernelPullback

section SingleTimeMarkovOp
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y]

/-- Kernel obtained from `κ : Kernel Y Γ` by tensoring past and future restrictions at `t`. -/
@[expose] def markovTensorKernel (Γ : AdmissiblePathSpace Y) (t : ℝ) (κ : Kernel Y Γ) :
    Kernel Y Γ :=
  Kernel.comapRight (κ.map (restrictTo Γ (Iic t)) ×ₖ κ.map (restrictTo Γ (Ici t)))
    (measurableEmbedding_splitAt Γ t)
theorem markovTensorKernel_def (Γ : AdmissiblePathSpace Y) (t : ℝ) (κ : Kernel Y Γ) :
    markovTensorKernel Γ t κ = Kernel.comapRight
      (κ.map (restrictTo Γ (Iic t)) ×ₖ κ.map (restrictTo Γ (Ici t)))
      (measurableEmbedding_splitAt Γ t) := rfl
/-- Pointwise evaluation of `markovTensorKernel Γ t κ x` as `markovTensorAt`. -/
theorem markovTensorKernel_apply_eq {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed)
    (t : ℝ) (κ : Kernel Y Γ) [IsSFiniteKernel κ] {x : Y} (hx : κ x (Γ.evalAt t ⁻¹' {x})ᶜ = 0) :
    markovTensorKernel Γ t κ x = markovTensorAt Γ t ((κ x).map (restrictTo Γ (Iic t)))
      ((κ x).map (restrictTo Γ (Ici t))) := by
  have h1 : (κ.map (restrictTo Γ (Iic t)) x) {γ | evalRestriction Γ t le_rfl γ ≠ x} = 0 := by
    rw [Kernel.map_apply _ (measurable_restrictTo Γ _)]; exact map_restrictTo_fiber_null le_rfl hx
  have h2 : (κ.map (restrictTo Γ (Ici t)) x) {γ | evalRestriction Γ t le_rfl γ ≠ x} = 0 := by
    rw [Kernel.map_apply _ (measurable_restrictTo Γ _)]; exact map_restrictTo_fiber_null le_rfl hx
  rw [markovTensorKernel_def, comapRight_prod_apply_eq_tensorThrough
    (measurableEmbedding_splitAt Γ t) _ _ (compl_eval_prod_subset_range_splitAt hΓ t x) h1 h2,
    Kernel.map_apply _ (measurable_restrictTo Γ _),
    Kernel.map_apply _ (measurable_restrictTo Γ _), markovTensorAt_def]

variable [BorelSpace Y]

private lemma markovTensorAt_map_evalAt {Γ : AdmissiblePathSpace Y} (hΓ : Γ.IsGluingClosed)
    (t s : ℝ) {x : Y} {ν : Measure Γ} [IsProbabilityMeasure ν]
    (hν : ν (Γ.evalAt t ⁻¹' {x})ᶜ = 0) :
    (markovTensorAt Γ t (ν.map (restrictTo Γ (Iic t)))
      (ν.map (restrictTo Γ (Ici t)))).map (Γ.evalAt s) = ν.map (Γ.evalAt s) := by
  have h1 := map_restrictTo_fiber_null (I := Iic t) le_rfl hν
  have h2 := map_restrictTo_fiber_null (I := Ici t) le_rfl hν
  rcases le_total s t with hst | hts
  · change (markovTensorAt Γ t _ _).map (evalRestriction Γ s hst ∘ restrictTo Γ (Iic t)) = _
    rw [← Measure.map_map (measurable_evalRestriction Γ s hst) (measurable_restrictTo Γ _),
      markovTensorAt_fst_map hΓ t _ _ h1 h2,
      Measure.map_map (measurable_evalRestriction Γ s hst) (measurable_restrictTo Γ _)]; rfl
  · change (markovTensorAt Γ t _ _).map (evalRestriction Γ s hts ∘ restrictTo Γ (Ici t)) = _
    rw [← Measure.map_map (measurable_evalRestriction Γ s hts) (measurable_restrictTo Γ _),
      markovTensorAt_snd_map hΓ t _ _ h1 h2,
      Measure.map_map (measurable_evalRestriction Γ s hts) (measurable_restrictTo Γ _)]; rfl
private lemma markovTensorKernel_bind_map_evalAt {Γ : AdmissiblePathSpace Y}
    (hΓ : Γ.IsGluingClosed) {μ : VagueRadon Y} {η : MuInvariantMeasure Γ μ} {t : ℝ}
    {κ : Kernel Y Γ} (hκ : IsRadonDisintegration (Γ.evalAt t) η.toMeasure μ.toMeasure κ)
    (s : ℝ) : (markovTensorKernel Γ t κ ∘ₘ μ.toMeasure).map (Γ.evalAt s) = μ.toMeasure := by
  have _ := hκ.isMarkovKernel; ext A hA
  rw [Measure.map_apply (Γ.measurable_evalAt s) hA,
    Measure.bind_apply (Γ.measurable_evalAt s hA) (markovTensorKernel Γ t κ).aemeasurable]
  have hae : ∀ᵐ x ∂μ.toMeasure,
      markovTensorKernel Γ t κ x (Γ.evalAt s ⁻¹' A) = κ x (Γ.evalAt s ⁻¹' A) := by
    filter_upwards [hκ.ae_fiber_compl_null] with x hx
    rw [← Measure.map_apply (Γ.measurable_evalAt s) hA,
      ← Measure.map_apply (Γ.measurable_evalAt s) hA,
      markovTensorKernel_apply_eq hΓ t κ hx, markovTensorAt_map_evalAt hΓ t s hx]
  rw [lintegral_congr_ae hae, hκ.lintegral_apply_eq (Γ.measurable_evalAt s hA),
    ← Measure.map_apply (Γ.measurable_evalAt s) hA, η.map_evalAt s]
private lemma markovTensorKernel_bind_eq_of_isDisint {Γ : AdmissiblePathSpace Y}
    (hΓ : Γ.IsGluingClosed) {μ : VagueRadon Y} {η : MuInvariantMeasure Γ μ} {t : ℝ}
    {κ₁ κ₂ : Kernel Y Γ} (hκ₁ : IsRadonDisintegration (Γ.evalAt t) η.toMeasure μ.toMeasure κ₁)
    (hκ₂ : IsRadonDisintegration (Γ.evalAt t) η.toMeasure μ.toMeasure κ₂) :
    markovTensorKernel Γ t κ₁ ∘ₘ μ.toMeasure = markovTensorKernel Γ t κ₂ ∘ₘ μ.toMeasure := by
  have _ := hκ₁.isMarkovKernel; have _ := hκ₂.isMarkovKernel
  ext B hB; rw [Measure.bind_apply hB (markovTensorKernel Γ t κ₁).aemeasurable,
    Measure.bind_apply hB (markovTensorKernel Γ t κ₂).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hκ₁.ae_eq (Γ.measurable_evalAt t) hκ₂, hκ₁.ae_fiber_compl_null,
    hκ₂.ae_fiber_compl_null] with x hxeq hx₁ hx₂
  rw [markovTensorKernel_apply_eq hΓ t κ₁ hx₁, markovTensorKernel_apply_eq hΓ t κ₂ hx₂, hxeq]

/-- Single-time Markovianisation `M_t : MuInvariantMeasure Γ μ → MuInvariantMeasure Γ μ`. -/
def markovOp (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (μ : VagueRadon Y)
    (t : ℝ) (η : MuInvariantMeasure Γ μ) : MuInvariantMeasure Γ μ := by
  classical
  exact if hne : Nonempty Γ then
    let _ : Nonempty Γ := hne
    let hdis := exists_isRadonDisintegration (Γ.measurable_evalAt t) (η.map_evalAt t)
    have hκ := hdis.choose_spec
    have _ := isFiniteMeasureOnCompacts_of_map_evalAt (markovTensorKernel_bind_map_evalAt hΓ hκ 0)
    ⟨VagueRadon.ofMeasure (markovTensorKernel Γ t hdis.choose ∘ₘ μ.toMeasure),
      fun s ↦ markovTensorKernel_bind_map_evalAt hΓ hκ s⟩
  else η

section MarkovOpProps
variable {Γ : AdmissiblePathSpace Y} {μ : VagueRadon Y}
/-- Well-definedness and disintegration-independence of `markovOp`. -/
theorem markovOp_toMeasure_eq (hΓ : Γ.IsGluingClosed) (t : ℝ) (η : MuInvariantMeasure Γ μ)
    {κ : Kernel Y Γ} (hκ : IsRadonDisintegration (Γ.evalAt t) η.toMeasure μ.toMeasure κ) :
    (markovOp Γ hΓ μ t η).toMeasure = markovTensorKernel Γ t κ ∘ₘ μ.toMeasure := by
  classical
  by_cases hne : Nonempty Γ
  · simp only [markovOp, dite_eq_left_of_eq_true (eq_true hne)]
    exact markovTensorKernel_bind_eq_of_isDisint hΓ
      (exists_isRadonDisintegration (Γ.measurable_evalAt t) (η.map_evalAt t)).choose_spec hκ
  · have _ : IsEmpty Γ := not_nonempty_iff.mp hne
    exact (Measure.eq_zero_of_isEmpty _).trans (Measure.eq_zero_of_isEmpty _).symm
/-- Set-evaluation Lebesgue integral formula for `markovOp` against a Radon disintegration `κ`. -/
theorem markovOp_apply_eq_lintegral (hΓ : Γ.IsGluingClosed) (t : ℝ) (η : MuInvariantMeasure Γ μ)
    {κ : Kernel Y Γ} (hκ : IsRadonDisintegration (Γ.evalAt t) η.toMeasure μ.toMeasure κ)
    {B : Set Γ} (hB : MeasurableSet B) : (markovOp Γ hΓ μ t η).toMeasure B =
      ∫⁻ x, markovTensorAt Γ t ((κ x).map (restrictTo Γ (Iic t)))
        ((κ x).map (restrictTo Γ (Ici t))) B ∂μ.toMeasure := by
  have _ := hκ.isMarkovKernel
  rw [markovOp_toMeasure_eq hΓ t η hκ,
    Measure.bind_apply hB (markovTensorKernel Γ t κ).aemeasurable]
  exact lintegral_congr_ae (by
    filter_upwards [hκ.ae_fiber_compl_null] with x hx; rw [markovTensorKernel_apply_eq hΓ t κ hx])
/-- Pushing `markovOp Γ hΓ μ t η` along `splitAt Γ t` gives the `μ`-average of product kernels. -/
theorem markovOp_map_splitAt (hΓ : Γ.IsGluingClosed) (t : ℝ) (η : MuInvariantMeasure Γ μ)
    {κ : Kernel Y Γ} (hκ : IsRadonDisintegration (Γ.evalAt t) η.toMeasure μ.toMeasure κ) :
    (markovOp Γ hΓ μ t η).toMeasure.map (splitAt Γ t) =
      (κ.map (restrictTo Γ (Iic t)) ×ₖ κ.map (restrictTo Γ (Ici t))) ∘ₘ μ.toMeasure := by
  have _ := hκ.isMarkovKernel; ext C hC
  rw [Measure.map_apply (measurable_splitAt Γ t) hC,
    markovOp_apply_eq_lintegral hΓ t η hκ (measurable_splitAt Γ t hC),
    Measure.bind_apply hC (Kernel.aemeasurable _)]
  refine lintegral_congr_ae ?_; filter_upwards [hκ.ae_fiber_compl_null] with x hx
  rw [← Measure.map_apply (measurable_splitAt Γ t) hC,
    map_markovTensorAt hΓ t _ _ (map_restrictTo_fiber_null le_rfl hx)
      (map_restrictTo_fiber_null le_rfl hx),
    Kernel.prod_apply, Kernel.map_apply _ (measurable_restrictTo Γ _),
    Kernel.map_apply _ (measurable_restrictTo Γ _)]
/-- Existence of a Radon disintegration of `markovOp Γ hΓ μ t η` a.e.-equal to
`markovTensorKernel Γ t κ`. -/
theorem exists_isRadonDisintegration_markovOp (hΓ : Γ.IsGluingClosed) [Nonempty Γ] (t : ℝ)
    (η : MuInvariantMeasure Γ μ) {κ : Kernel Y Γ}
    (hκ : IsRadonDisintegration (Γ.evalAt t) η.toMeasure μ.toMeasure κ) :
    ∃ K : Kernel Y Γ, IsRadonDisintegration (Γ.evalAt t) (markovOp Γ hΓ μ t η).toMeasure
      μ.toMeasure K ∧ K =ᵐ[μ.toMeasure] markovTensorKernel Γ t κ := by
  have _ := hκ.isMarkovKernel
  have hprob : ∀ᵐ x ∂μ.toMeasure, markovTensorKernel Γ t κ x univ = 1 := by
    filter_upwards [hκ.ae_fiber_compl_null] with x hx
    rw [markovTensorKernel_apply_eq hΓ t κ hx]
    have _ := isProbabilityMeasure_markovTensorAt hΓ t _ _
      (map_restrictTo_fiber_null le_rfl hx) (map_restrictTo_fiber_null le_rfl hx)
    exact measure_univ
  obtain ⟨K, hKmark, hKae⟩ := exists_markovKernel_ae_eq μ.toMeasure (markovTensorKernel Γ t κ) hprob
  refine ⟨K, isRadonDisintegration_iff.mpr ⟨hKmark, ?_, fun B hB ↦ ?_⟩, hKae⟩
  · filter_upwards [hKae, hκ.ae_fiber_compl_null] with x hxK hx
    rw [hxK, markovTensorKernel_apply_eq hΓ t κ hx]
    exact markovTensorAt_evalAt_compl_null hΓ t _ _
      (map_restrictTo_fiber_null le_rfl hx) (map_restrictTo_fiber_null le_rfl hx)
  · rw [markovOp_toMeasure_eq hΓ t η hκ,
      Measure.bind_apply hB (markovTensorKernel Γ t κ).aemeasurable]
    exact lintegral_congr_ae (by filter_upwards [hKae] with x hx; rw [hx])

private lemma markovOp_map_restrictTo_aux (hΓ : Γ.IsGluingClosed) {t : ℝ} {J I : Set ℝ}
    (hsub : I ⊆ J) (η : MuInvariantMeasure Γ μ)
    (hside : ∀ (x : Y) (ν : Measure Γ) [IsProbabilityMeasure ν], ν (Γ.evalAt t ⁻¹' {x})ᶜ = 0 →
      (markovTensorAt Γ t (ν.map (restrictTo Γ (Iic t))) (ν.map (restrictTo Γ (Ici t)))).map
        (restrictTo Γ J) = ν.map (restrictTo Γ J)) :
    (markovOp Γ hΓ μ t η).toMeasure.map (restrictTo Γ I) = η.toMeasure.map (restrictTo Γ I) := by
  by_cases hne : Nonempty Γ
  · obtain ⟨κ, hκ⟩ := exists_isRadonDisintegration (Γ.measurable_evalAt t) (η.map_evalAt t)
    have _ := hκ.isMarkovKernel
    have hc : restrictTo Γ I = restrictSub Γ hsub ∘ restrictTo Γ J := by ext γ ⟨s, hs⟩; rfl
    rw [hc, ← Measure.map_map (measurable_restrictSub Γ hsub) (measurable_restrictTo Γ _),
      ← Measure.map_map (measurable_restrictSub Γ hsub) (measurable_restrictTo Γ _)]
    congr 1; ext A hA
    rw [Measure.map_apply (measurable_restrictTo Γ _) hA,
      Measure.map_apply (measurable_restrictTo Γ _) hA,
      markovOp_apply_eq_lintegral hΓ t η hκ (measurable_restrictTo Γ _ hA),
      ← hκ.lintegral_apply_eq (measurable_restrictTo Γ _ hA)]
    refine lintegral_congr_ae ?_; filter_upwards [hκ.ae_fiber_compl_null] with x hx
    rw [← Measure.map_apply (measurable_restrictTo Γ _) hA,
      ← Measure.map_apply (measurable_restrictTo Γ _) hA, hside x (κ x) hx]
  · have _ : IsEmpty Γ := not_nonempty_iff.mp hne
    have _ : IsEmpty (PathRestriction Γ I) := ⟨fun g ↦ let ⟨γ, _⟩ := g.2; ‹IsEmpty Γ›.false γ⟩
    exact (Measure.eq_zero_of_isEmpty _).trans (Measure.eq_zero_of_isEmpty _).symm

/-- Restricting `markovOp Γ hΓ μ t η` to any `I ⊆ (-∞, t]` preserves the marginal of `η`. -/
theorem markovOp_map_restrictTo_of_subset_Iic (hΓ : Γ.IsGluingClosed) {t : ℝ} {I : Set ℝ}
    (hsub : I ⊆ Iic t) (η : MuInvariantMeasure Γ μ) :
    (markovOp Γ hΓ μ t η).toMeasure.map (restrictTo Γ I) = η.toMeasure.map (restrictTo Γ I) :=
  markovOp_map_restrictTo_aux hΓ hsub η fun _ _ _ hx ↦ markovTensorAt_fst_map hΓ t _ _
    (map_restrictTo_fiber_null le_rfl hx) (map_restrictTo_fiber_null le_rfl hx)
/-- Restricting `markovOp Γ hΓ μ t η` to any `I ⊆ [t, +∞)` preserves the marginal of `η`. -/
theorem markovOp_map_restrictTo_of_subset_Ici (hΓ : Γ.IsGluingClosed) {t : ℝ} {I : Set ℝ}
    (hsub : I ⊆ Ici t) (η : MuInvariantMeasure Γ μ) :
    (markovOp Γ hΓ μ t η).toMeasure.map (restrictTo Γ I) = η.toMeasure.map (restrictTo Γ I) :=
  markovOp_map_restrictTo_aux hΓ hsub η fun _ _ _ hx ↦ markovTensorAt_snd_map hΓ t _ _
    (map_restrictTo_fiber_null le_rfl hx) (map_restrictTo_fiber_null le_rfl hx)
end MarkovOpProps

/-- Idempotence of single-time Markovianisation: `M_t (M_t η) = M_t η`. -/
theorem markovOp_idem (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (μ : VagueRadon Y)
    (t : ℝ) (η : MuInvariantMeasure Γ μ) :
    markovOp Γ hΓ μ t (markovOp Γ hΓ μ t η) = markovOp Γ hΓ μ t η := by
  by_cases hne : Nonempty Γ
  · obtain ⟨κ, hκ⟩ := exists_isRadonDisintegration (Γ.measurable_evalAt t) (η.map_evalAt t)
    have _ := hκ.isMarkovKernel
    obtain ⟨K, hKdis, hKae⟩ := exists_isRadonDisintegration_markovOp hΓ t η hκ
    have _ := hKdis.isMarkovKernel; refine MuInvariantMeasure.ext ?_; ext B hB
    rw [markovOp_apply_eq_lintegral hΓ t (markovOp Γ hΓ μ t η) hKdis hB,
      markovOp_apply_eq_lintegral hΓ t η hκ hB]
    refine lintegral_congr_ae ?_; filter_upwards [hKae, hκ.ae_fiber_compl_null] with x hxK hx
    rw [hxK, markovTensorKernel_apply_eq hΓ t κ hx,
      markovTensorAt_fst_map hΓ t _ _ (map_restrictTo_fiber_null le_rfl hx)
        (map_restrictTo_fiber_null le_rfl hx),
      markovTensorAt_snd_map hΓ t _ _ (map_restrictTo_fiber_null le_rfl hx)
        (map_restrictTo_fiber_null le_rfl hx)]
  · have _ : IsEmpty Γ := not_nonempty_iff.mp hne
    exact MuInvariantMeasure.ext
      ((Measure.eq_zero_of_isEmpty _).trans (Measure.eq_zero_of_isEmpty _).symm)

/-- Markov property on `MuInvariantMeasure Γ μ`: fixed-point condition under `markovOp`. -/
@[expose] def IsMarkovMeasure (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed) (μ : VagueRadon Y)
    (η : MuInvariantMeasure Γ μ) : Prop := ∀ t : ℝ, markovOp Γ hΓ μ t η = η
theorem isMarkovMeasure_def (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (μ : VagueRadon Y) (η : MuInvariantMeasure Γ μ) :
    IsMarkovMeasure Γ hΓ μ η = (∀ t : ℝ, markovOp Γ hΓ μ t η = η) := rfl
@[simp] theorem isMarkovMeasure_iff {Γ : AdmissiblePathSpace Y} {hΓ : Γ.IsGluingClosed}
    {μ : VagueRadon Y} {η : MuInvariantMeasure Γ μ} :
    IsMarkovMeasure Γ hΓ μ η ↔ ∀ t : ℝ, markovOp Γ hΓ μ t η = η := Iff.rfl
end SingleTimeMarkovOp

end Papers.arxiv_2605_29036

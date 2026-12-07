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

public import Papers.arxiv_2605_29036.ContinuousDisintegrationMap

import PaperLib.Topology.CompactOpen.Ascoli
import Mathlib.Topology.Sequences

/-!
# Precompactness, Strong Markov Property on the Markov Hull, and Main Existence Theorem

Formalization of Section 6.5 (`\label{lem_compact_valued}`, existence of subset orderings) and
Theorem 1.2 of Jules Pitcho, *On the existence of Markovian measures on
continuous paths* (`arXiv:2605.29036v2`), proved under standard Lean axioms.

## Main declarations

- **Compact-valued continuity**:
  `IsMarkovRegular.hasContinuousDisintegration_markovOpFinset`,
  `IsMarkovRegular.hasContinuousDisintegration`,
  `exists_isCompact_continuousDisintegrationMap_mem`,
  `exists_isCompact_continuousMap_continuousDisintegrationMap`,
  `isMarkovRegular_iff_continuousDisintegrationMap_mem`.
- **Subset orderings**: `infinite_of_dense_real`, `IsSubsetOrdering.iUnion_eq`,
  `IsSubsetOrdering.countable`, `IsSubsetOrdering.infinite`,
  `exists_isSubsetOrdering_of_countable_infinite`, `exists_isSubsetOrdering_iff`,
  `exists_isSubsetOrdering`.
- **Limit lifting & precompactness**:
  `tendsto_continuousDisintegrationMap_of_isMarkovRegular`,
  `isCompact_closure_range_continuousDisintegrationMap_markovOpFinset`,
  `totallyBounded_range_continuousDisintegrationMap_markovOpFinset`.
- **Strong Markov property & main theorem**: `mem_markovDHull_iff_exists_subseq`,
  `fiberMarkovOp_continuousDisintegrationMap_eq_of_markovOp_eq`,
  `isStrongMarkovMeasure_of_mem_markovDHull`, `isStrongMarkovMeasure_of_mem_markovHull`,
  `nonempty_markovDHull`, `nonempty_markovHull`, `markovDHull_nonempty_and_strongMarkov`,
  `markovHull_nonempty_and_strongMarkov`.

## Source correspondence

Source: `markov_measure_v4.tex` (`arXiv:2605.29036v2`),
Section 1.3.9 (`\label{thm_main_strong_markov}`, lines 378–380) and Section 6.5 (lines 2108–2259):
`\label{lem_compact_valued}` (lines 2108–2124), subset orderings (line 2126),
`\label{lem_precompact}` (lines 2130–2144), `\label{lem_markov_all_times}` (lines 2171–2197), and
`\label{thm_main_strong_markov}` (lines 378–380, 2255–2259).

## Formalization Notes

- In `markov_measure_v4.tex` (`arXiv:2605.29036v2`, `\label{def_markov_regular}` and Lemmas
  `\label{lem_compact_valued}`, lines
  2105–2173), Markov regularity is phrased for `η ∈ 𝒴_μ`, whereas Section 1.3.8 (line 375) and
  `\label{thm_main_strong_markov}` (lines 378–380) assume only `η ∈ ℳ_μ(Γ)` is Markov regular.
  The compact-embedding proof of `\label{lem_compact_valued}` establishes `M_F(η) ∈ 𝒴_μ` for every
  `F` (including `η = M_∅(η) ∈ 𝒴_μ`) directly from `IsMarkovRegular`
  (`IsMarkovRegular.hasContinuousDisintegration_markovOpFinset`,
  `IsMarkovRegular.hasContinuousDisintegration`).
- Step 1 of `\label{lem_markov_all_times}` (lines 2179–2184) and `\label{lem_precompact}` (lines
  2130–2144) rely on compact-valued uniform continuity of `δ'`
  (`uniformContinuousOn_continuousDisintegrationMap_of_compact_valued`) rather than unconditional
  continuity on `𝒴_μ`, and Step 2 of `\label{lem_markov_all_times}` (lines 2186–2197) uses the
  exhaustion clause `⋃ n, D_n = D` of `IsSubsetOrdering` to locate `s_m ∈ D_{N_m}` converging to
  `t`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_29036

open MeasureTheory ProbabilityTheory Filter Function Set TopologicalSpace Topology
  CompactlySupportedContinuousMap
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported Uniformity

/-! ### 1. Compact-Valued Continuity for Markov-Regular Measures -/

section CompactValuedContinuity

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

private lemma hasContinuousDisintegration_of_forall_isCompact_mem
    {Γ : AdmissiblePathSpace Y} {μ : VagueRadon Y} {ξ : MuInvariantMeasure Γ μ}
    (hξ : ∀ I : Set ℝ, IsCompact I → ∃ K : Set (ContinuousDisintegration Γ μ),
      IsCompact K ∧ ∀ t ∈ I, disintegrationAt Γ μ t ξ ∈ canonicalInjection Γ μ '' K) :
    HasContinuousDisintegration Γ μ ξ := by
  have hpt (t : ℝ) : ∃ ν : ContinuousDisintegration Γ μ,
      canonicalInjection Γ μ ν = disintegrationAt Γ μ t ξ := by
    obtain ⟨K, -, hKt⟩ := hξ {t} isCompact_singleton
    obtain ⟨ν, -, hν⟩ := hKt t (mem_singleton t); exact ⟨ν, hν⟩
  choose ν hν using hpt
  refine hasContinuousDisintegration_iff.mpr ⟨ν, hν, continuous_iff_continuousAt.mpr fun t₀ ↦ ?_⟩
  let I : Set ℝ := Icc (t₀ - 1) (t₀ + 1)
  have hI_nhds : I ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨K, hK, hIK⟩ := hξ I isCompact_Icc
  have hνK (t : ℝ) (ht : t ∈ I) : ν t ∈ K := by
    obtain ⟨ν', hν'K, hν'_eq⟩ := hIK t ht
    exact injective_canonicalInjection Γ μ (hν'_eq.trans (hν t).symm) ▸ hν'K
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let fK : K → DisintegrationClass Γ μ := fun k ↦ canonicalInjection Γ μ k.1
  have huemb : IsUniformEmbedding fK :=
    isUniformEmbedding_of_continuous_injective_compact
      ((continuous_canonicalInjection Γ μ).comp continuous_subtype_val)
      ((injective_canonicalInjection Γ μ).comp Subtype.val_injective)
  let gI : I → K := fun t ↦ ⟨ν t.1, hνK t.1 t.2⟩
  have hcomp_cont : Continuous (fK ∘ gI) := by
    rw [show fK ∘ gI = fun t : I ↦ disintegrationAt Γ μ t.1 ξ from funext fun t ↦ hν t.1]
    exact (continuous_disintegrationAt Γ μ ξ).comp continuous_subtype_val
  have hgI_cont : Continuous gI := huemb.isEmbedding.continuous_iff.mpr hcomp_cont
  have hcontOn : ContinuousOn ν I :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hgI_cont)
  exact hcontOn.continuousAt hI_nhds
private lemma continuousDisintegrationMap_apply_mem_of_disintegrationAt_mem
    {Γ : AdmissiblePathSpace Y} {μ : VagueRadon Y} {ζ : ContinuousDisintegrationMeasure Γ μ}
    {K : Set (ContinuousDisintegration Γ μ)} {t : ℝ}
    (hmem : disintegrationAt Γ μ t ζ.1 ∈ canonicalInjection Γ μ '' K) :
    continuousDisintegrationMap Γ μ ζ t ∈ K := by
  obtain ⟨ν, hνK, hν_eq⟩ := hmem
  exact eq_continuousDisintegrationMap_apply_of_canonicalInjection_eq hν_eq ▸ hνK
/-- If `η` is Markov regular, then for every finite set of times `F : Finset ℝ`, the multi-time
Markovianisation `markovOpFinset Γ hΓ μ F η` admits a time-continuous family of continuous
disintegrations (`HasContinuousDisintegration`). -/
theorem IsMarkovRegular.hasContinuousDisintegration_markovOpFinset
    {Γ : AdmissiblePathSpace Y} {hΓ : Γ.IsGluingClosed} {μ : VagueRadon Y}
    {η : MuInvariantMeasure Γ μ} (hreg : IsMarkovRegular Γ hΓ μ η) (F : Finset ℝ) :
    HasContinuousDisintegration Γ μ (markovOpFinset Γ hΓ μ F η) := by
  rw [isMarkovRegular_def] at hreg
  refine hasContinuousDisintegration_of_forall_isCompact_mem fun I hI ↦ ?_
  obtain ⟨K, hK, hFK⟩ := hreg I hI; exact ⟨K, hK, hFK F⟩
/-- Every Markov-regular path measure `η` belongs to `𝒴_μ` (`HasContinuousDisintegration`). -/
theorem IsMarkovRegular.hasContinuousDisintegration
    {Γ : AdmissiblePathSpace Y} {hΓ : Γ.IsGluingClosed} {μ : VagueRadon Y}
    {η : MuInvariantMeasure Γ μ} (hreg : IsMarkovRegular Γ hΓ μ η) :
    HasContinuousDisintegration Γ μ η := by
  simpa only [markovOpFinset_empty] using hreg.hasContinuousDisintegration_markovOpFinset ∅
/-- For any Markov-regular measure `η` and compact `I ⊆ ℝ`, there exists a compact set
`K ⊆ ContinuousDisintegration Γ μ` containing `δ'(M_F(η))(t)` for all `F : Finset ℝ` and
`t ∈ I`. -/
theorem exists_isCompact_continuousDisintegrationMap_mem
    {Γ : AdmissiblePathSpace Y} {hΓ : Γ.IsGluingClosed} {μ : VagueRadon Y}
    {η : MuInvariantMeasure Γ μ} (hreg : IsMarkovRegular Γ hΓ μ η) {I : Set ℝ}
    (hI : IsCompact I) :
    ∃ K : Set (ContinuousDisintegration Γ μ), IsCompact K ∧
      ∀ (F : Finset ℝ), ∀ t ∈ I,
        continuousDisintegrationMap Γ μ
          ⟨markovOpFinset Γ hΓ μ F η,
            hreg.hasContinuousDisintegration_markovOpFinset F⟩ t ∈ K := by
  have hreg' := hreg; rw [isMarkovRegular_def] at hreg'
  obtain ⟨K, hK, hFK⟩ := hreg' I hI
  exact ⟨K, hK, fun F t ht ↦
    continuousDisintegrationMap_apply_mem_of_disintegrationAt_mem (hFK F t ht)⟩

/-- Bundled continuous-map form of compact-valuedness: for any Markov-regular `η` and compact
`I ⊆ ℝ`, there exists a compact `K ⊆ ContinuousDisintegration Γ μ` such that for every
`F : Finset ℝ`, restricting `δ'(M_F(η))` to `I` defines a unique element of `C(I, K)`. -/
theorem exists_isCompact_continuousMap_continuousDisintegrationMap
    {Γ : AdmissiblePathSpace Y} {hΓ : Γ.IsGluingClosed} {μ : VagueRadon Y}
    {η : MuInvariantMeasure Γ μ} (hreg : IsMarkovRegular Γ hΓ μ η) {I : Set ℝ}
    (hI : IsCompact I) :
    ∃ K : Set (ContinuousDisintegration Γ μ), IsCompact K ∧
      ∀ F : Finset ℝ, ∃! g : C(I, K), ∀ t : I,
        (g t).1 = continuousDisintegrationMap Γ μ
          ⟨markovOpFinset Γ hΓ μ F η,
            hreg.hasContinuousDisintegration_markovOpFinset F⟩ t.1 := by
  obtain ⟨K, hK, hmem⟩ := exists_isCompact_continuousDisintegrationMap_mem hreg hI
  refine ⟨K, hK, fun F ↦ ?_⟩
  let u := continuousDisintegrationMap Γ μ
    ⟨markovOpFinset Γ hΓ μ F η, hreg.hasContinuousDisintegration_markovOpFinset F⟩
  exact ⟨⟨fun t ↦ ⟨u t.1, hmem F t.1 t.2⟩,
      Continuous.subtype_mk (u.continuous.comp continuous_subtype_val) _⟩,
    fun _ ↦ rfl, fun g hg ↦ ContinuousMap.ext fun t ↦ Subtype.ext (hg t)⟩

/-- Characterization of `IsMarkovRegular Γ hΓ μ η` in terms of `HasContinuousDisintegration` for
all finite-set Markovianisations `M_F(η)` and uniform compact-valuedness of `δ'(M_F(η))` on
compact subsets of `ℝ`. -/
theorem isMarkovRegular_iff_continuousDisintegrationMap_mem
    {Γ : AdmissiblePathSpace Y} {hΓ : Γ.IsGluingClosed} {μ : VagueRadon Y}
    {η : MuInvariantMeasure Γ μ} :
    IsMarkovRegular Γ hΓ μ η ↔
      ∃ hF : ∀ F : Finset ℝ, HasContinuousDisintegration Γ μ (markovOpFinset Γ hΓ μ F η),
        ∀ I : Set ℝ, IsCompact I →
          ∃ K : Set (ContinuousDisintegration Γ μ), IsCompact K ∧
            ∀ (F : Finset ℝ), ∀ t ∈ I,
              continuousDisintegrationMap Γ μ ⟨markovOpFinset Γ hΓ μ F η, hF F⟩ t ∈ K := by
  refine ⟨fun hreg ↦ ⟨hreg.hasContinuousDisintegration_markovOpFinset,
    fun _ hI ↦ exists_isCompact_continuousDisintegrationMap_mem hreg hI⟩, ?_⟩
  rintro ⟨hF, hK⟩; rw [isMarkovRegular_def]; intro I hI
  obtain ⟨K, hKc, hmem⟩ := hK I hI
  exact ⟨K, hKc, fun F t ht ↦
    ⟨continuousDisintegrationMap Γ μ ⟨markovOpFinset Γ hΓ μ F η, hF F⟩ t, hmem F t ht,
      canonicalInjection_continuousDisintegrationMap_apply Γ μ
        ⟨markovOpFinset Γ hΓ μ F η, hF F⟩ t⟩⟩

end CompactValuedContinuity

/-! ### 2. Existence and Characterization of Subset Orderings -/

section SubsetOrderings
/-- Every dense subset `D ⊆ ℝ` is infinite. -/
theorem infinite_of_dense_real {D : Set ℝ} (hD : Dense D) : D.Infinite := by
  intro hfin
  have huniv : D = univ := by rw [← hfin.isClosed.closure_eq, hD.closure_eq]
  exact infinite_univ (huniv ▸ hfin)
/-- Exhaustion identity `⋃ n, Dseq n = D` for a subset ordering `Dseq` of `D`. -/
theorem IsSubsetOrdering.iUnion_eq {D : Set ℝ} {Dseq : ℕ → Finset ℝ}
    (h : IsSubsetOrdering D Dseq) : (⋃ n : ℕ, (Dseq n : Set ℝ)) = D := by
  rw [isSubsetOrdering_def] at h; exact h.2.2
/-- Every subset `D ⊆ ℝ` admitting a subset ordering is countable. -/
theorem IsSubsetOrdering.countable {D : Set ℝ} {Dseq : ℕ → Finset ℝ}
    (h : IsSubsetOrdering D Dseq) : D.Countable := by
  rw [← h.iUnion_eq]; exact countable_iUnion fun n ↦ (Dseq n).countable_toSet
/-- Every subset `D ⊆ ℝ` admitting a subset ordering is infinite. -/
theorem IsSubsetOrdering.infinite {D : Set ℝ} {Dseq : ℕ → Finset ℝ}
    (h : IsSubsetOrdering D Dseq) : D.Infinite := by
  intro hfin
  let n : ℕ := hfin.toFinset.card
  have hle : (Dseq n).card ≤ n :=
    Finset.card_le_card fun x hx ↦ hfin.mem_toFinset.mpr (h.subset n hx)
  have hcard : (Dseq n).card = n + 1 := h.card_eq n; omega
/-- Every countable infinite subset `D ⊆ ℝ` admits a subset ordering `Dseq : ℕ → Finset ℝ`. -/
theorem exists_isSubsetOrdering_of_countable_infinite {D : Set ℝ}
    (hD_count : D.Countable) (hD_inf : D.Infinite) :
    ∃ Dseq : ℕ → Finset ℝ, IsSubsetOrdering D Dseq := by
  classical
  obtain ⟨f, hf_surj⟩ := (Set.countable_iff_exists_surjective hD_inf.nonempty).mp hD_count
  let g : ℕ → ℝ := fun k ↦ (f k).1
  have hex (F : Finset ℝ) : ∃ k : ℕ, g k ∉ F := by
    by_contra! hall
    refine hD_inf (F.finite_toSet.subset fun x hx ↦ ?_)
    obtain ⟨k, hk⟩ := hf_surj ⟨x, hx⟩
    have hgk : g k = x := congrArg Subtype.val hk
    rw [← hgk]; exact hall k
  let nextIdx (F : Finset ℝ) : ℕ := Nat.find (hex F)
  have hnext_notMem (F : Finset ℝ) : g (nextIdx F) ∉ F := Nat.find_spec (hex F)
  let Dseq : ℕ → Finset ℝ := fun n ↦
    Nat.rec {g (nextIdx ∅)} (fun _ F ↦ insert (g (nextIdx F)) F) n
  have hcard (n : ℕ) : (Dseq n).card = n + 1 := by
    induction n with
    | zero => exact Finset.card_singleton _
    | succ m ih =>
      change (insert (g (nextIdx (Dseq m))) (Dseq m)).card = m + 2
      rw [Finset.card_insert_of_notMem (hnext_notMem (Dseq m)), ih]
  have hsub_D (n : ℕ) : ∀ x ∈ Dseq n, x ∈ D := by
    induction n with
    | zero => intro x hx; rw [Finset.mem_singleton.mp hx]; exact (f (nextIdx ∅)).2
    | succ m ih =>
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxm
      · exact (f (nextIdx (Dseq m))).2
      · exact ih x hxm
  refine ⟨Dseq, ?_⟩; rw [isSubsetOrdering_def]
  refine ⟨Finset.card_singleton _, fun n ↦ ⟨Finset.subset_insert _ _, ?_⟩, ?_⟩
  · have hsdiff : insert (g (nextIdx (Dseq n))) (Dseq n) \ Dseq n = {g (nextIdx (Dseq n))} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hnot⟩ ↦ hx.resolve_right hnot,
        fun hx ↦ ⟨Or.inl hx, hx ▸ hnext_notMem (Dseq n)⟩⟩
    change (insert (g (nextIdx (Dseq n))) (Dseq n) \ Dseq n).card = 1
    rw [hsdiff, Finset.card_singleton]
  · refine Subset.antisymm (iUnion_subset fun n x hx ↦ hsub_D n x (Finset.mem_coe.mp hx))
      fun x hx ↦ ?_
    obtain ⟨k, hk⟩ := hf_surj ⟨x, hx⟩
    have hgk : g k = x := congrArg Subtype.val hk
    rw [← hgk, mem_iUnion]; by_contra! hnot
    have hbound (n : ℕ) : Dseq n ⊆ (Finset.range (k + 1)).image g := by
      induction n with
      | zero =>
        intro y hy; rw [Finset.mem_singleton.mp hy]
        exact Finset.mem_image_of_mem g
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.find_le (Finset.notMem_empty (g k)))))
      | succ m ih =>
        intro y hy; rcases Finset.mem_insert.mp hy with rfl | hym
        · exact Finset.mem_image_of_mem g
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.find_le (hnot m))))
        · exact ih hym
    have hle1 := Finset.card_le_card (hbound (k + 1))
    have hle2 : ((Finset.range (k + 1)).image g).card ≤ k + 1 :=
      Finset.card_image_le.trans (by simp)
    have hc := hcard (k + 1); omega

/-- A subset `D ⊆ ℝ` admits a subset ordering if and only if `D` is countable and infinite. -/
theorem exists_isSubsetOrdering_iff {D : Set ℝ} :
    (∃ Dseq : ℕ → Finset ℝ, IsSubsetOrdering D Dseq) ↔ D.Countable ∧ D.Infinite :=
  ⟨fun ⟨_, h⟩ ↦ ⟨h.countable, h.infinite⟩,
    fun ⟨hc, hi⟩ ↦ exists_isSubsetOrdering_of_countable_infinite hc hi⟩

/-- Every countable dense subset `D ⊆ ℝ` admits a subset ordering. -/
theorem exists_isSubsetOrdering {D : Set ℝ} (hD_count : D.Countable) (hD_dense : Dense D) :
    ∃ Dseq : ℕ → Finset ℝ, IsSubsetOrdering D Dseq :=
  exists_isSubsetOrdering_of_countable_infinite hD_count (infinite_of_dense_real hD_dense)

end SubsetOrderings

/-! ### 3. Limit Lifting and Precompactness of `δ'(M_{D_N}(η))` -/

section Precompactness

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

private lemma closure_disintegrationAt_mem_image {Γ : AdmissiblePathSpace Y} {μ : VagueRadon Y}
    {A : Set (MuInvariantMeasure Γ μ)} {K : Set (ContinuousDisintegration Γ μ)}
    (hK : IsCompact K) {t : ℝ}
    (hA : ∀ ξ ∈ A, disintegrationAt Γ μ t ξ ∈ canonicalInjection Γ μ '' K) :
    ∀ ξ ∈ closure A, disintegrationAt Γ μ t ξ ∈ canonicalInjection Γ μ '' K :=
  have hsub : A ⊆ (disintegrationAt Γ μ t) ⁻¹' (canonicalInjection Γ μ '' K) := hA
  closure_minimal hsub <| (hK.image (continuous_canonicalInjection Γ μ)).isClosed.preimage
    (uniformContinuous_disintegrationAt Γ μ t).continuous

/-- If `η` is Markov regular and a sequence of multi-time Markovianisations `M_{Fs k}(η)`
converges vaguely to `ηBar` in `MuInvariantMeasure Γ μ`, then `ηBar` belongs to `𝒴_μ` and
`δ'(M_{Fs k}(η))` converges to `δ'(ηBar)` in `C(ℝ, ContinuousDisintegration Γ μ)`. -/
theorem tendsto_continuousDisintegrationMap_of_isMarkovRegular
    {Γ : AdmissiblePathSpace Y} {hΓ : Γ.IsGluingClosed} {μ : VagueRadon Y}
    {η ηBar : MuInvariantMeasure Γ μ} (hreg : IsMarkovRegular Γ hΓ μ η) (Fs : ℕ → Finset ℝ)
    (hlim : Tendsto (fun k ↦ markovOpFinset Γ hΓ μ (Fs k) η) atTop (𝓝 ηBar)) :
    ∃ hBar : HasContinuousDisintegration Γ μ ηBar,
      Tendsto (fun k ↦ continuousDisintegrationMap Γ μ
        ⟨markovOpFinset Γ hΓ μ (Fs k) η, hreg.hasContinuousDisintegration_markovOpFinset (Fs k)⟩)
        atTop (𝓝 (continuousDisintegrationMap Γ μ ⟨ηBar, hBar⟩)) := by
  have hreg' := hreg; rw [isMarkovRegular_def] at hreg'
  have hηBar_mem : ∀ I : Set ℝ, IsCompact I → ∃ K : Set (ContinuousDisintegration Γ μ),
      IsCompact K ∧ (∀ F : Finset ℝ, ∀ t ∈ I,
        disintegrationAt Γ μ t (markovOpFinset Γ hΓ μ F η) ∈ canonicalInjection Γ μ '' K) ∧
      ∀ t ∈ I, disintegrationAt Γ μ t ηBar ∈ canonicalInjection Γ μ '' K := fun I hI ↦ by
    obtain ⟨K, hK, hFK⟩ := hreg' I hI
    refine ⟨K, hK, hFK, fun t ht ↦ ?_⟩
    have hclosed : IsClosed (canonicalInjection Γ μ '' K) :=
      (hK.image (continuous_canonicalInjection Γ μ)).isClosed
    have hdis_lim : Tendsto (fun k ↦ disintegrationAt Γ μ t (markovOpFinset Γ hΓ μ (Fs k) η))
        atTop (𝓝 (disintegrationAt Γ μ t ηBar)) :=
      ((uniformContinuous_disintegrationAt Γ μ t).continuous.tendsto ηBar).comp hlim
    exact hclosed.mem_of_tendsto hdis_lim (Filter.Eventually.of_forall fun k ↦ hFK (Fs k) t ht)
  have hBar : HasContinuousDisintegration Γ μ ηBar :=
    hasContinuousDisintegration_of_forall_isCompact_mem fun I hI ↦ by
      obtain ⟨K, hK, -, hBarI⟩ := hηBar_mem I hI; exact ⟨K, hK, hBarI⟩
  let u : ℕ → ContinuousDisintegrationMeasure Γ μ := fun k ↦
    ⟨markovOpFinset Γ hΓ μ (Fs k) η, hreg.hasContinuousDisintegration_markovOpFinset (Fs k)⟩
  let uBar : ContinuousDisintegrationMeasure Γ μ := ⟨ηBar, hBar⟩
  let S : Set (ContinuousDisintegrationMeasure Γ μ) := insert uBar (Set.range u)
  have huc : UniformContinuousOn (continuousDisintegrationMap Γ μ) S := by
    refine uniformContinuousOn_continuousDisintegrationMap_of_compact_valued fun I hI ↦ ?_
    obtain ⟨K, hK, hFK, hBarI⟩ := hηBar_mem I hI
    refine ⟨K, hK, fun ζ hζ t ht ↦ ?_⟩
    rcases mem_insert_iff.mp hζ with rfl | ⟨k, rfl⟩
    · exact continuousDisintegrationMap_apply_mem_of_disintegrationAt_mem (hBarI t ht)
    · exact continuousDisintegrationMap_apply_mem_of_disintegrationAt_mem (hFK (Fs k) t ht)
  have hu_within : Tendsto u atTop (𝓝[S] uBar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_subtype_rng.mpr hlim)
      (Filter.Eventually.of_forall fun k ↦ mem_insert_of_mem uBar ⟨k, rfl⟩)
  exact ⟨hBar, (huc.continuousOn uBar (mem_insert uBar _)).tendsto.comp hu_within⟩

/-- Relative compactness of `{δ'(M_{Dseq n}(η)) | n ∈ ℕ}` in `C(ℝ, ContinuousDisintegration Γ μ)`
for any Markov-regular measure `η` and sequence of finite sets `Dseq : ℕ → Finset ℝ`. -/
theorem isCompact_closure_range_continuousDisintegrationMap_markovOpFinset
    {Γ : AdmissiblePathSpace Y} {hΓ : Γ.IsGluingClosed} {μ : VagueRadon Y}
    {η : MuInvariantMeasure Γ μ} (hreg : IsMarkovRegular Γ hΓ μ η) (Dseq : ℕ → Finset ℝ) :
    IsCompact (closure (Set.range fun n ↦ continuousDisintegrationMap Γ μ
      ⟨markovOpFinset Γ hΓ μ (Dseq n) η,
        hreg.hasContinuousDisintegration_markovOpFinset (Dseq n)⟩)) := by
  have hreg' := hreg; rw [isMarkovRegular_def] at hreg'
  let M : Set (MuInvariantMeasure Γ μ) :=
    closure (Set.range fun n ↦ markovOpFinset Γ hΓ μ (Dseq n) η)
  have hM_comp : IsCompact M := isClosed_closure.isCompact
  have hM_mem : ∀ I : Set ℝ, IsCompact I → ∃ K : Set (ContinuousDisintegration Γ μ),
      IsCompact K ∧ ∀ ξ ∈ M, ∀ t ∈ I,
        disintegrationAt Γ μ t ξ ∈ canonicalInjection Γ μ '' K := fun I hI ↦ by
    obtain ⟨K, hK, hFK⟩ := hreg' I hI
    refine ⟨K, hK, fun ξ hξ t ht ↦ closure_disintegrationAt_mem_image hK ?_ ξ hξ⟩
    rintro _ ⟨n, rfl⟩; exact hFK (Dseq n) t ht
  have hM_cont (ξ : MuInvariantMeasure Γ μ) (hξ : ξ ∈ M) : HasContinuousDisintegration Γ μ ξ :=
    hasContinuousDisintegration_of_forall_isCompact_mem fun I hI ↦ by
      obtain ⟨K, hK, hMK⟩ := hM_mem I hI; exact ⟨K, hK, hMK ξ hξ⟩
  let _ : CompactSpace M := isCompact_iff_compactSpace.mp hM_comp
  let liftM : M → ContinuousDisintegrationMeasure Γ μ := fun ξ ↦ ⟨ξ.1, hM_cont ξ.1 ξ.2⟩
  let S : Set (ContinuousDisintegrationMeasure Γ μ) := Set.range liftM
  have hS_comp : IsCompact S := isCompact_range (Continuous.subtype_mk continuous_subtype_val _)
  have huc : UniformContinuousOn (continuousDisintegrationMap Γ μ) S := by
    refine uniformContinuousOn_continuousDisintegrationMap_of_compact_valued fun I hI ↦ ?_
    obtain ⟨K, hK, hMK⟩ := hM_mem I hI
    refine ⟨K, hK, ?_⟩; rintro _ ⟨ξ, rfl⟩ t ht
    exact continuousDisintegrationMap_apply_mem_of_disintegrationAt_mem (hMK ξ.1 ξ.2 t ht)
  have himg_comp : IsCompact (continuousDisintegrationMap Γ μ '' S) :=
    hS_comp.image_of_continuousOn huc.continuousOn
  refine himg_comp.of_isClosed_subset isClosed_closure (closure_minimal ?_ himg_comp.isClosed)
  rintro _ ⟨n, rfl⟩
  exact ⟨⟨markovOpFinset Γ hΓ μ (Dseq n) η,
    hreg.hasContinuousDisintegration_markovOpFinset (Dseq n)⟩,
    ⟨⟨markovOpFinset Γ hΓ μ (Dseq n) η, subset_closure ⟨n, rfl⟩⟩, Subtype.ext rfl⟩, rfl⟩

/-- Precompactness (`TotallyBounded`) of `{δ'(M_{Dseq n}(η)) | n ∈ ℕ}` in the uniform space
`C(ℝ, ContinuousDisintegration Γ μ)` of compact convergence for any Markov-regular measure `η` and
sequence `Dseq : ℕ → Finset ℝ`. -/
theorem totallyBounded_range_continuousDisintegrationMap_markovOpFinset
    {Γ : AdmissiblePathSpace Y} {hΓ : Γ.IsGluingClosed} {μ : VagueRadon Y}
    {η : MuInvariantMeasure Γ μ} (hreg : IsMarkovRegular Γ hΓ μ η) (Dseq : ℕ → Finset ℝ) :
    TotallyBounded (Set.range fun n ↦ continuousDisintegrationMap Γ μ
      ⟨markovOpFinset Γ hΓ μ (Dseq n) η,
        hreg.hasContinuousDisintegration_markovOpFinset (Dseq n)⟩) :=
  (isCompact_closure_range_continuousDisintegrationMap_markovOpFinset hreg Dseq).totallyBounded
    |>.subset subset_closure

end Precompactness

/-! ### 4. Strong Markov Property on the Markov Hull and Main Existence Theorem -/

section StrongMarkovHull

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Sequential subsequence characterization of membership in the Markov `D`-hull `markovDHull`. -/
theorem mem_markovDHull_iff_exists_subseq {Γ : AdmissiblePathSpace Y} {hΓ : Γ.IsGluingClosed}
    {μ : VagueRadon Y} {D : Set ℝ} {η ηBar : MuInvariantMeasure Γ μ} :
    ηBar ∈ markovDHull Γ hΓ μ D η ↔
      ∃ Dseq : ℕ → Finset ℝ, IsSubsetOrdering D Dseq ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun k ↦ markovOpFinset Γ hΓ μ (Dseq (φ k)) η) atTop (𝓝 ηBar) := by
  rw [mem_markovDHull_iff]
  refine ⟨fun ⟨Dseq, hOrd, hcl⟩ ↦ ?_, fun ⟨Dseq, hOrd, φ, hφ_mono, hlim⟩ ↦ ?_⟩
  · obtain ⟨φ, hφ_mono, hlim⟩ := Filter.subseq_tendsto_of_neBot hcl
    exact ⟨Dseq, hOrd, φ, hφ_mono, hlim⟩
  · refine ⟨Dseq, hOrd, ?_⟩
    rw [MapClusterPt, ClusterPt]
    let seq : ℕ → MuInvariantMeasure Γ μ := fun n ↦ markovOpFinset Γ hΓ μ (Dseq n) η
    have hcomp : map (seq ∘ φ) atTop ≤ map seq atTop := by
      rw [← Filter.map_map]; exact Filter.map_mono hφ_mono.tendsto_atTop
    exact Filter.neBot_of_le (le_inf hlim hcomp)

/-- If `ξ ∈ 𝒴_μ` is fixed by single-time Markovianisation `markovOp Γ hΓ μ s` at time `s`, then
every fiber `((δ' ξ s).1 x)` over `x ∈ supp μ` is fixed by `fiberMarkovOp Γ hΓ s x.1`. -/
theorem fiberMarkovOp_continuousDisintegrationMap_eq_of_markovOp_eq
    {Γ : AdmissiblePathSpace Y} {hΓ : Γ.IsGluingClosed} {μ : VagueRadon Y}
    {ξ : MuInvariantMeasure Γ μ} (hξ : HasContinuousDisintegration Γ μ ξ) {s : ℝ}
    (hM : markovOp Γ hΓ μ s ξ = ξ) (x : μ.toMeasure.support) :
    fiberMarkovOp Γ hΓ s x.1 ((continuousDisintegrationMap Γ μ ⟨ξ, hξ⟩ s).1 x)
      (continuousDisintegrationMap_evalAt_compl_null ⟨ξ, hξ⟩ s x) =
      (continuousDisintegrationMap Γ μ ⟨ξ, hξ⟩ s).1 x := by
  have _ : Nonempty Γ := ⟨(ξ.nonempty_fiber_of_mem_support s x.2).1.some⟩
  have hconc (y : μ.toMeasure.support) :
      ((continuousDisintegrationMap Γ μ ⟨ξ, hξ⟩ s).1 y).toMeasure (Γ.evalAt s ⁻¹' {y.1})ᶜ = 0 :=
    continuousDisintegrationMap_evalAt_compl_null ⟨ξ, hξ⟩ s y
  obtain ⟨κ, hκ, hκ_supp⟩ :=
    exists_isRadonDisintegration_of_canonicalInjection_eq_disintegrationAt
      (canonicalInjection_continuousDisintegrationMap_apply Γ μ ⟨ξ, hξ⟩ s)
  have _ : IsMarkovKernel κ := hκ.isMarkovKernel
  obtain ⟨K, hKdis, hKae⟩ := exists_isRadonDisintegration_markovOp hΓ s ξ hκ
  let νM : ContinuousDisintegration Γ μ :=
    ⟨⟨fun y ↦ fiberMarkovOp Γ hΓ s y.1 ((continuousDisintegrationMap Γ μ ⟨ξ, hξ⟩ s).1 y)
        (hconc y),
      continuous_fiberMarkovOp_comp hΓ s continuous_subtype_val
        (continuousDisintegrationMap Γ μ ⟨ξ, hξ⟩ s).1.continuous hconc⟩,
      s, fun y ↦ fiberMarkovOp_evalAt_compl_null Γ hΓ s y.1
        ((continuousDisintegrationMap Γ μ ⟨ξ, hξ⟩ s).1 y) (hconc y)⟩
  have hcan_eq : canonicalInjection Γ μ νM = disintegrationAt Γ μ s (markovOp Γ hΓ μ s ξ) := by
    rw [canonicalInjection_def]
    refine (disintegrationAt_eq_of_isRadonDisintegration hKdis ?_).symm
    filter_upwards [ae_support_comap_of_ae hKae] with y hyK
    have hκ_null : κ y.1 (Γ.evalAt s ⁻¹' {y.1})ᶜ = 0 := hκ_supp y ▸ hconc y
    rw [ContinuousDisintegration.toRawDisintegration_apply]
    dsimp only [νM, ContinuousMap.coe_mk]
    rw [toMeasure_fiberMarkovOp, hyK, markovTensorKernel_apply_eq hΓ s κ hκ_null, hκ_supp y]
  rw [hM] at hcan_eq
  have hνM_eq : νM = continuousDisintegrationMap Γ μ ⟨ξ, hξ⟩ s :=
    eq_continuousDisintegrationMap_apply_of_canonicalInjection_eq hcan_eq
  exact congrArg (fun w : ContinuousDisintegration Γ μ ↦ w.1 x) hνM_eq

/-- For any dense subset `D ⊆ ℝ` and Markov-regular measure `η`, every element `ηBar` of the
Markov `D`-hull `markovDHull Γ hΓ μ D η` satisfies `IsStrongMarkovMeasure Γ hΓ μ ηBar`. -/
theorem isStrongMarkovMeasure_of_mem_markovDHull
    {Γ : AdmissiblePathSpace Y} {hΓ : Γ.IsGluingClosed} {μ : VagueRadon Y}
    {D : Set ℝ} (hD_dense : Dense D) {η : MuInvariantMeasure Γ μ}
    (hreg : IsMarkovRegular Γ hΓ μ η) {ηBar : MuInvariantMeasure Γ μ}
    (hηBar : ηBar ∈ markovDHull Γ hΓ μ D η) :
    IsStrongMarkovMeasure Γ hΓ μ ηBar := by
  obtain ⟨Dseq, hOrd, φ, hφ_mono, hlim⟩ := mem_markovDHull_iff_exists_subseq.mp hηBar
  obtain ⟨hBar, hu_lim⟩ :=
    tendsto_continuousDisintegrationMap_of_isMarkovRegular hreg (fun k ↦ Dseq (φ k)) hlim
  rw [isStrongMarkovMeasure_def]; refine ⟨hBar, fun t x ↦ ?_⟩
  let u : ℕ → C(ℝ, ContinuousDisintegration Γ μ) := fun k ↦
    continuousDisintegrationMap Γ μ ⟨markovOpFinset Γ hΓ μ (Dseq (φ k)) η,
      hreg.hasContinuousDisintegration_markovOpFinset (Dseq (φ k))⟩
  let uBar : C(ℝ, ContinuousDisintegration Γ μ) := continuousDisintegrationMap Γ μ ⟨ηBar, hBar⟩
  obtain ⟨V, hV_basis⟩ := (𝓤 (VagueProb Γ)).exists_antitone_basis
  have hfx_cont : Continuous (fun s : ℝ ↦ (uBar s).1 x) :=
    ((continuous_eval_const x).comp continuous_subtype_val).comp uBar.continuous
  have hstep (m : ℕ) : ∃ (s : ℝ) (k : ℕ),
      |s - t| < 1 / ((m : ℝ) + 1) ∧ s ∈ Dseq (φ k) ∧
        (((u k s).1 x), ((uBar t).1 x)) ∈ V m := by
    obtain ⟨W, hW_ent, -, hWW⟩ := comp_symm_of_uniformity (hV_basis.mem m)
    have hrad : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    let U : Set ℝ := {s : ℝ | ((uBar s).1 x, (uBar t).1 x) ∈ W} ∩
      Ioo (t - 1 / ((m : ℝ) + 1)) (t + 1 / ((m : ℝ) + 1)) ∩ Icc (t - 1) (t + 1)
    have hU_nhds : U ∈ 𝓝 t := Filter.inter_mem
      (Filter.inter_mem (hfx_cont.continuousAt (mem_nhds_right ((uBar t).1 x) hW_ent))
        (Ioo_mem_nhds (by linarith) (by linarith)))
      (Icc_mem_nhds (by linarith) (by linarith))
    obtain ⟨s, hs_int, hsD⟩ := hD_dense.inter_open_nonempty (interior U) isOpen_interior
      ⟨t, mem_interior_iff_mem_nhds.mpr hU_nhds⟩
    obtain ⟨⟨hsW, hs_Ioo⟩, hs_Icc⟩ := interior_subset hs_int
    have hs_abs : |s - t| < 1 / ((m : ℝ) + 1) :=
      abs_sub_lt_iff.mpr ⟨by linarith [hs_Ioo.2], by linarith [hs_Ioo.1]⟩
    obtain ⟨n₀, hsn₀⟩ := mem_iUnion.mp (hOrd.iUnion_eq.symm ▸ hsD)
    let EX : Set (ContinuousDisintegration Γ μ × ContinuousDisintegration Γ μ) :=
      {pq | (pq.1.1 x, pq.2.1 x) ∈ W}
    have hEX : EX ∈ 𝓤 (ContinuousDisintegration Γ μ) :=
      ((PaperLib.ContinuousMap.uniformContinuous_eval_const x).comp
        uniformContinuous_subtype_val) hW_ent
    have hEC : {fg : C(ℝ, ContinuousDisintegration Γ μ) × C(ℝ, ContinuousDisintegration Γ μ) |
        ∀ r ∈ Icc (t - 1) (t + 1), (fg.1 r, fg.2 r) ∈ EX} ∈
          𝓤 C(ℝ, ContinuousDisintegration Γ μ) :=
      ContinuousMap.hasBasis_compactConvergenceUniformity.mem_of_mem
        (i := (Icc (t - 1) (t + 1), EX)) ⟨isCompact_Icc, hEX⟩
    have hev_u : ∀ᶠ k in atTop,
        ∀ r ∈ Icc (t - 1) (t + 1), (((u k r).1 x), ((uBar r).1 x)) ∈ W :=
      hu_lim.eventually (mem_nhds_right uBar hEC)
    have hev_φ : ∀ᶠ k in atTop, n₀ ≤ φ k :=
      hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop n₀)
    obtain ⟨k, hk_u, hk_φ⟩ := (hev_u.and hev_φ).exists
    exact ⟨s, k, hs_abs, hOrd.monotone hk_φ hsn₀, hWW ⟨(uBar s).1 x, hk_u s hs_Icc, hsW⟩⟩
  choose s k hs_abs hsk_mem hsk_V using hstep
  have hs_lim : Tendsto s atTop (𝓝 t) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨m₀, hm₀⟩ :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).exists
    filter_upwards [eventually_ge_atTop m₀] with m hm
    have hle_inv : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((m₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    exact (Real.dist_eq (s m) t ▸ hs_abs m).trans (hle_inv.trans_lt hm₀)
  have hν_lim : Tendsto (fun m ↦ (u (k m) (s m)).1 x) atTop (𝓝 ((uBar t).1 x)) := by
    rw [tendsto_iff_forall_eventually_mem]; intro N hN
    obtain ⟨U, hU_ent, hU_sub⟩ := UniformSpace.mem_nhds_iff.mp hN
    obtain ⟨m₀, -, hm₀_sub⟩ := hV_basis.toHasBasis.mem_iff.mp hU_ent
    filter_upwards [eventually_ge_atTop m₀] with m hm
    exact hU_sub (hm₀_sub (hV_basis.antitone hm (hsk_V m)))
  have hconc (m : ℕ) : ((u (k m) (s m)).1 x).toMeasure (Γ.evalAt (s m) ⁻¹' {x.1})ᶜ = 0 :=
    continuousDisintegrationMap_evalAt_compl_null _ (s m) x
  have hfix (m : ℕ) :
      fiberMarkovOp Γ hΓ (s m) x.1 ((u (k m) (s m)).1 x) (hconc m) = (u (k m) (s m)).1 x :=
    fiberMarkovOp_continuousDisintegrationMap_eq_of_markovOp_eq
      (hreg.hasContinuousDisintegration_markovOpFinset (Dseq (φ (k m))))
      (markovOp_markovOpFinset_of_mem Γ hΓ μ (hsk_mem m) η) x
  exact fiberMarkovOp_eq_self_of_tendsto hΓ hconc hs_lim hν_lim hfix
    (continuousDisintegrationMap_evalAt_compl_null ⟨ηBar, hBar⟩ t x)
/-- Every element of the Markov hull `markovHull Γ hΓ μ η` of a Markov-regular path measure `η`
satisfies the strong Markov property `IsStrongMarkovMeasure`. -/
theorem isStrongMarkovMeasure_of_mem_markovHull
    {Γ : AdmissiblePathSpace Y} {hΓ : Γ.IsGluingClosed} {μ : VagueRadon Y}
    {η : MuInvariantMeasure Γ μ} (hreg : IsMarkovRegular Γ hΓ μ η)
    {ηBar : MuInvariantMeasure Γ μ} (hηBar : ηBar ∈ markovHull Γ hΓ μ η) :
    IsStrongMarkovMeasure Γ hΓ μ ηBar := by
  obtain ⟨D, ⟨-, hD_dense⟩, hmem⟩ := mem_markovHull_iff.mp hηBar
  exact isStrongMarkovMeasure_of_mem_markovDHull hD_dense hreg hmem
/-- For any countable dense subset `D ⊆ ℝ` and any `η : MuInvariantMeasure Γ μ`, the Markov
`D`-hull `markovDHull Γ hΓ μ D η` is nonempty. -/
theorem nonempty_markovDHull (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (μ : VagueRadon Y) {D : Set ℝ} (hD_count : D.Countable) (hD_dense : Dense D)
    (η : MuInvariantMeasure Γ μ) :
    (markovDHull Γ hΓ μ D η).Nonempty := by
  obtain ⟨Dseq, hOrd⟩ := exists_isSubsetOrdering hD_count hD_dense
  obtain ⟨ηBar, -, hcl⟩ := isCompact_univ.exists_clusterPt
    (f := map (fun n ↦ markovOpFinset Γ hΓ μ (Dseq n) η) atTop) (le_principal_iff.mpr univ_mem)
  exact ⟨ηBar, mem_markovDHull_iff.mpr ⟨Dseq, hOrd, hcl⟩⟩
/-- For any `η : MuInvariantMeasure Γ μ`, the Markov hull `markovHull Γ hΓ μ η` is nonempty. -/
theorem nonempty_markovHull (Γ : AdmissiblePathSpace Y) (hΓ : Γ.IsGluingClosed)
    (μ : VagueRadon Y) (η : MuInvariantMeasure Γ μ) :
    (markovHull Γ hΓ μ η).Nonempty := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense ℝ
  obtain ⟨ηBar, hmem⟩ := nonempty_markovDHull Γ hΓ μ hD_count hD_dense η
  exact ⟨ηBar, mem_markovHull_iff.mpr ⟨D, ⟨hD_count, hD_dense⟩, hmem⟩⟩
/-- For any countable dense subset `D ⊆ ℝ` and Markov-regular measure `η`, the Markov `D`-hull
`markovDHull Γ hΓ μ D η` is nonempty and every element satisfies the strong Markov property. -/
theorem markovDHull_nonempty_and_strongMarkov {Γ : AdmissiblePathSpace Y}
    {hΓ : Γ.IsGluingClosed} {μ : VagueRadon Y} {D : Set ℝ}
    (hD_count : D.Countable) (hD_dense : Dense D) {η : MuInvariantMeasure Γ μ}
    (hreg : IsMarkovRegular Γ hΓ μ η) :
    (markovDHull Γ hΓ μ D η).Nonempty ∧
      ∀ ηBar ∈ markovDHull Γ hΓ μ D η, IsStrongMarkovMeasure Γ hΓ μ ηBar :=
  ⟨nonempty_markovDHull Γ hΓ μ hD_count hD_dense η,
    fun _ hηBar ↦ isStrongMarkovMeasure_of_mem_markovDHull hD_dense hreg hηBar⟩

/-- If a `μ`-invariant Radon path measure `η` on a gluing-closed admissible path space `Γ` is
Markov regular, then its Markov hull `markovHull Γ hΓ μ η` is nonempty and every element of the
Markov hull satisfies the strong Markov property. -/
theorem markovHull_nonempty_and_strongMarkov {Γ : AdmissiblePathSpace Y}
    {hΓ : Γ.IsGluingClosed} {μ : VagueRadon Y} {η : MuInvariantMeasure Γ μ}
    (hreg : IsMarkovRegular Γ hΓ μ η) :
    (markovHull Γ hΓ μ η).Nonempty ∧
      ∀ ηBar ∈ markovHull Γ hΓ μ η, IsStrongMarkovMeasure Γ hΓ μ ηBar :=
  ⟨nonempty_markovHull Γ hΓ μ η,
    fun _ hηBar ↦ isStrongMarkovMeasure_of_mem_markovHull hreg hηBar⟩
end StrongMarkovHull
end Papers.arxiv_2605_29036

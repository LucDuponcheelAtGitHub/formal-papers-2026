module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Lillo, Giulia Livieri, Gianluca
   Palmari, "Online Learning of Scale Parameters in Score-Driven Filters", arXiv:2608.09218
   (v4), https://arxiv.org/abs/2608.09218. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Papers.arxiv_2608_09218.ConditionalGain

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Oracle Benchmarks, Excess-Risk Decomposition, and Bregman Diameter Geometry

Formalization of Section 5.2 of Fabrizio Lillo, Giulia Livieri, and Gianluca Palmari, *"Online
Learning of Scale Parameters in Score-Driven Filters"* (`arXiv:2608.09218v4`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `oracleReachableRisk`, `oracleGlobalRisk`, `measurable_oracleGlobalRisk`,
  `measurable_oracleReachableRisk`.
- `exists_measurable_oracle_selector`, `reachableOracleSelector`, `reachableOracleSelector_spec`,
  `exists_measurable_oracle_selector_ae`, `reachableOracleSelectorAE`,
  `reachableOracleSelectorAE_spec`.
- `algGap`, `realGap`, `excessRisk_eq_algGap_add_realGap`, `algGap_nonneg`, `realGap_nonneg`.
- `bregmanDiam`, `bregmanPathInc`, `HasFiniteBregmanDiam`, `hasFiniteBregmanDiam_of_isCompact`,
  `hasFiniteBregmanDiam_of_contDiffOn`, `bddAbove_bregmanPathInc`, `bregmanPathInc_nonneg`.

## Source correspondence

- Section 5.2 (`eq::unpredictableGain`, `eq::unpredictableGain2`,
  `eq:benchmark_decomposition_biom`, `eq::Omega`, `eq::bregmanincrements`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09218

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Real Topology

noncomputable section

section OracleAndDecomposition

variable {Ω Λ : Type*}

/-- Reachable oracle risk $R^\star_{t+1} = \inf_{\alpha \in \mathcal{A}} J_{t+1\mid t}(\alpha)$
(Eq. `eq::unpredictableGain`). -/
def oracleReachableRisk {k : ℕ} (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (𝒜 : Set (EuclideanSpace ℝ (Fin k))) (ω : Ω) : ℝ :=
  sInf (J ω '' 𝒜)

theorem oracleReachableRisk_def {k : ℕ} (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (𝒜 : Set (EuclideanSpace ℝ (Fin k))) (ω : Ω) :
    oracleReachableRisk J 𝒜 ω = sInf (J ω '' 𝒜) := rfl

theorem oracleReachableRisk_eq_sInf_reachableSet {m k : ℕ}
    (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ) (𝒜 : Set (EuclideanSpace ℝ (Fin k)))
    (R : Ω → EuclideanSpace ℝ (Fin m) → ℝ) (b : Ω → EuclideanSpace ℝ (Fin m))
    (H : Ω → Matrix (Fin m) (Fin k) ℝ) (ω : Ω)
    (hJR : ∀ α ∈ 𝒜, J ω α = R ω (hatLambda (b ω) (H ω) α)) :
    oracleReachableRisk J 𝒜 ω = sInf (R ω '' reachableSet (b ω) (H ω) 𝒜) := by
  rw [oracleReachableRisk_def]
  congr 1
  ext z
  simp only [Set.mem_image, mem_reachableSet_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact ⟨hatLambda (b ω) (H ω) α, ⟨α, hα, rfl⟩, (hJR α hα).symm⟩
  · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    exact ⟨α, hα, hJR α hα⟩

theorem oracleReachableRisk_le {k : ℕ} (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (𝒜 : Set (EuclideanSpace ℝ (Fin k))) (ω : Ω)
    (hbdd : BddBelow (J ω '' 𝒜)) {α : EuclideanSpace ℝ (Fin k)} (hα : α ∈ 𝒜) :
    oracleReachableRisk J 𝒜 ω ≤ J ω α :=
  csInf_le hbdd (Set.mem_image_of_mem _ hα)

theorem le_oracleReachableRisk {k : ℕ} (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (𝒜 : Set (EuclideanSpace ℝ (Fin k))) (ω : Ω) (h𝒜 : 𝒜.Nonempty) {c : ℝ}
    (hc : ∀ α ∈ 𝒜, c ≤ J ω α) :
    c ≤ oracleReachableRisk J 𝒜 ω :=
  le_csInf (h𝒜.image _) (by rintro _ ⟨α, hα, rfl⟩; exact hc α hα)

/-- Global oracle risk $R^\dagger_{t+1} = \inf_{\lambda \in \Lambda} R_{t+1}(\lambda)$
(Eq. `eq::unpredictableGain2`). -/
def oracleGlobalRisk (R : Ω → Λ → ℝ) (S : Set Λ) (ω : Ω) : ℝ :=
  sInf (R ω '' S)

theorem oracleGlobalRisk_def (R : Ω → Λ → ℝ) (S : Set Λ) (ω : Ω) :
    oracleGlobalRisk R S ω = sInf (R ω '' S) := rfl

theorem oracleGlobalRisk_le (R : Ω → Λ → ℝ) (S : Set Λ) (ω : Ω)
    (hbdd : BddBelow (R ω '' S)) {lam : Λ} (hlam : lam ∈ S) :
    oracleGlobalRisk R S ω ≤ R ω lam :=
  csInf_le hbdd (Set.mem_image_of_mem _ hlam)

theorem le_oracleGlobalRisk (R : Ω → Λ → ℝ) (S : Set Λ) (ω : Ω) (hS : S.Nonempty) {c : ℝ}
    (hc : ∀ lam ∈ S, c ≤ R ω lam) :
    c ≤ oracleGlobalRisk R S ω :=
  le_csInf (hS.image _) (by rintro _ ⟨lam, hlam, rfl⟩; exact hc lam hlam)

/-- Infimum of a continuous bounded-below function on `S` coincides with its infimum over any
nonempty dense subset `D ⊆ S`. -/
theorem sInf_image_eq_sInf_image_dense [TopologicalSpace Λ] {S D : Set Λ} {f : Λ → ℝ}
    (hDS : D ⊆ S) (hDne : D.Nonempty) (hSD : S ⊆ closure D)
    (hf : ContinuousOn f S) (hbdd : BddBelow (f '' S)) :
    sInf (f '' S) = sInf (f '' D) := by
  have hbddD : BddBelow (f '' D) := hbdd.mono (Set.image_mono hDS)
  refine le_antisymm (csInf_le_csInf hbdd (hDne.image f) (Set.image_mono hDS)) ?_
  refine le_csInf ((hDne.mono hDS).image f) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hnb : (nhdsWithin x D).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hSD hx)
  have htend : Filter.Tendsto f (nhdsWithin x D) (nhds (f x)) :=
    (hf x hx).mono_left (nhdsWithin_mono x hDS)
  have hev : ∀ᶠ y in nhdsWithin x D, sInf (f '' D) ≤ f y :=
    eventually_nhdsWithin_of_forall fun y hy ↦ csInf_le hbddD (Set.mem_image_of_mem f hy)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend hev

private lemma measurable_sInf_countable {Ω Λ : Type*} [MeasurableSpace Ω]
    (f : Λ → Ω → ℝ) (D : Set Λ) (hD : D.Countable)
    (hf : ∀ x ∈ D, Measurable (fun ω ↦ f x ω)) :
    Measurable (fun ω ↦ sInf ((fun x ↦ f x ω) '' D)) :=
  Measurable.sInf hD hf

private lemma measurableSet_le_space {Ω : Type*} [MeasurableSpace Ω]
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {ω | f ω ≤ g ω} :=
  measurableSet_le hf hg

theorem measurable_sInf_image_of_separable [TopologicalSpace Λ] [TopologicalSpace.SeparableSpace Λ]
    [TopologicalSpace.PseudoMetrizableSpace Λ] (mℱ : MeasurableSpace Ω) {S : Set Λ}
    (hS : S.Nonempty) (R : Ω → Λ → ℝ)
    (hR_meas : ∀ lam ∈ S, Measurable[mℱ] (fun ω ↦ R ω lam))
    (hR_cont : ∀ ω, ContinuousOn (R ω) S)
    (hR_bdd : ∀ ω, BddBelow (R ω '' S)) :
    Measurable[mℱ] (fun ω ↦ sInf (R ω '' S)) := by
  obtain ⟨D, hDS, hDcount, hSD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  have hDne : D.Nonempty := by
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty] at hEmp
    have : S = ∅ := Set.eq_empty_of_subset (by simpa [hEmp] using hSD) rfl
    exact hS.ne_empty this
  have heq : (fun ω ↦ sInf (R ω '' S)) =
      fun ω ↦ sInf ((fun (lam : Λ) ↦ (fun (l : Λ) (ω' : Ω) ↦ R ω' l) lam ω) '' D) := by
    ext ω
    exact sInf_image_eq_sInf_image_dense hDS hDne hSD (hR_cont ω) (hR_bdd ω)
  rw [heq]
  exact @measurable_sInf_countable Ω Λ mℱ (fun lam ω ↦ R ω lam) D hDcount
    fun lam hlam ↦ hR_meas lam (hDS hlam)

/-- Measurability of the global oracle $R^\dagger_{t+1}$ for Carath\'eodory objectives on a
nonempty subset of a separable metric space (`eq::unpredictableGain2`). -/
theorem measurable_oracleGlobalRisk [MetricSpace Λ] [TopologicalSpace.SeparableSpace Λ]
    (mℱ : MeasurableSpace Ω) {S : Set Λ} (hS : S.Nonempty) (R : Ω → Λ → ℝ)
    (hR_meas : ∀ lam ∈ S, Measurable[mℱ] (fun ω ↦ R ω lam))
    (hR_cont : ∀ ω, ContinuousOn (R ω) S)
    (hR_bdd : ∀ ω, BddBelow (R ω '' S)) :
    Measurable[mℱ] (oracleGlobalRisk R S) :=
  measurable_sInf_image_of_separable mℱ hS R hR_meas hR_cont hR_bdd

/-- Measurability of `oracleGlobalRisk` from a pointwise lower bound `M ω ≤ R ω lam`. -/
theorem measurable_oracleGlobalRisk_of_lowerBound [MetricSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (mℱ : MeasurableSpace Ω) {S : Set Λ} (hS : S.Nonempty)
    (R : Ω → Λ → ℝ) (M : Ω → ℝ) (hM : ∀ ω, ∀ lam ∈ S, M ω ≤ R ω lam)
    (hR_meas : ∀ lam ∈ S, Measurable[mℱ] (fun ω ↦ R ω lam))
    (hR_cont : ∀ ω, ContinuousOn (R ω) S) :
    Measurable[mℱ] (oracleGlobalRisk R S) :=
  measurable_oracleGlobalRisk mℱ hS R hR_meas hR_cont
    fun ω ↦ ⟨M ω, by rintro _ ⟨lam, hlam, rfl⟩; exact hM ω lam hlam⟩

theorem measurable_sInf_image_of_isCompact [TopologicalSpace Λ]
    [TopologicalSpace.PseudoMetrizableSpace Λ] (mℱ : MeasurableSpace Ω) {C : Set Λ}
    (hC : IsCompact C) (f : Ω → Λ → ℝ)
    (hf_meas : ∀ x ∈ C, Measurable[mℱ] (fun ω ↦ f ω x))
    (hf_cont : ∀ ω, ContinuousOn (f ω) C) :
    Measurable[mℱ] (fun ω ↦ sInf (f ω '' C)) := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp only [Set.image_empty, Real.sInf_empty]
    exact @measurable_const ℝ Ω _ mℱ 0
  · obtain ⟨D, hDC, hDcount, hCD⟩ := hC.exists_countable_dense_subset
    have hDne : D.Nonempty := by
      by_contra hEmp
      rw [Set.not_nonempty_iff_eq_empty] at hEmp
      exact hCne.ne_empty (Set.eq_empty_of_subset (by simpa [hEmp] using hCD) rfl)
    have heq : (fun ω ↦ sInf (f ω '' C)) =
        fun ω ↦ sInf ((fun (x : Λ) ↦ (fun (y : Λ) (ω' : Ω) ↦ f ω' y) x ω) '' D) := by
      ext ω
      exact sInf_image_eq_sInf_image_dense hDC hDne hCD (hf_cont ω)
        (hC.bddBelow_image (hf_cont ω))
    rw [heq]
    exact @measurable_sInf_countable Ω Λ mℱ (fun x ω ↦ f ω x) D hDcount
      fun x hx ↦ hf_meas x (hDC hx)

/-- Measurability of the reachable oracle $R^\star_{t+1}$ for Carath\'eodory objectives on a
compact gain set `𝒜`. -/
theorem measurable_oracleReachableRisk (mℱ : MeasurableSpace Ω) {k : ℕ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜 : IsCompact 𝒜)
    (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (hJ_meas : ∀ α ∈ 𝒜, Measurable[mℱ] (fun ω ↦ J ω α))
    (hJ_cont : ∀ ω, ContinuousOn (J ω) 𝒜) :
    Measurable[mℱ] (oracleReachableRisk J 𝒜) :=
  measurable_sInf_image_of_isCompact mℱ h𝒜 J hJ_meas hJ_cont

/-- Carath\'eodory measurable minimum and selector theorem: on a nonempty compact gain set `𝒜`,
an `mℱ`-Carath\'eodory objective admits an `mℱ`-measurable selector attaining
`oracleReachableRisk J 𝒜` everywhere. -/
theorem exists_measurable_oracle_selector (mℱ : MeasurableSpace Ω) {k : ℕ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜_ne : 𝒜.Nonempty) (h𝒜_compact : IsCompact 𝒜)
    (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (hJ_meas : ∀ α ∈ 𝒜, Measurable[mℱ] (fun ω ↦ J ω α))
    (hJ_cont : ∀ ω, ContinuousOn (J ω) 𝒜) :
    ∃ αStar : Ω → EuclideanSpace ℝ (Fin k),
      Measurable[mℱ] αStar ∧ ∀ ω, αStar ω ∈ 𝒜 ∧ IsMinOn (J ω) 𝒜 (αStar ω) := by
  let Φ : Ω → Set (EuclideanSpace ℝ (Fin k)) :=
    fun ω ↦ {α ∈ 𝒜 | J ω α ≤ oracleReachableRisk J 𝒜 ω}
  have hΦ_ne : ∀ ω, (Φ ω).Nonempty := fun ω ↦ by
    obtain ⟨α₀, hα₀, hmin⟩ := h𝒜_compact.exists_isMinOn h𝒜_ne (hJ_cont ω)
    have hle : J ω α₀ ≤ oracleReachableRisk J 𝒜 ω :=
      le_oracleReachableRisk J 𝒜 ω h𝒜_ne fun α hα ↦ hmin hα
    exact ⟨α₀, hα₀, hle⟩
  have hΦ_closed : ∀ ω, IsClosed (Φ ω) := fun ω ↦
    (hJ_cont ω).preimage_isClosed_of_isClosed h𝒜_compact.isClosed isClosed_Iic
  have hm_meas : Measurable[mℱ] (oracleReachableRisk J 𝒜) :=
    measurable_oracleReachableRisk mℱ h𝒜_compact J hJ_meas hJ_cont
  have hΦ_effros : @MeasureTheory.IsEffrosMeasurable Ω (EuclideanSpace ℝ (Fin k)) mℱ _ Φ := by
    intro U hU
    obtain ⟨F, hF_closed, -, rfl, -⟩ := hU.exists_iUnion_isClosed
    have hpre : SetValuedMap.preimage Φ (⋃ n, F n) =
        ⋃ n : ℕ, {ω | (Φ ω ∩ F n).Nonempty} := by
      ext ω
      rw [SetValuedMap.mem_preimage_iff, Set.mem_iUnion]
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨α, hαΦ, hαU⟩
        rw [Set.mem_iUnion] at hαU
        obtain ⟨n, hn⟩ := hαU
        exact ⟨n, α, hαΦ, hn⟩
      · rintro ⟨n, α, hαΦ, hn⟩
        exact ⟨α, hαΦ, Set.mem_iUnion.mpr ⟨n, hn⟩⟩
    rw [hpre]
    refine @MeasurableSet.iUnion _ _ mℱ _ _ fun n ↦ ?_
    rcases (𝒜 ∩ F n).eq_empty_or_nonempty with hEmp | hCne
    · have hEmpty : {ω : Ω | (Φ ω ∩ F n).Nonempty} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨α, ⟨hα𝒜, -⟩, hαF⟩
        have : α ∈ 𝒜 ∩ F n := ⟨hα𝒜, hαF⟩
        rw [hEmp] at this
        exact this
      rw [hEmpty]
      exact @MeasurableSet.empty Ω mℱ
    · have hCcompact : IsCompact (𝒜 ∩ F n) := h𝒜_compact.inter_right (hF_closed n)
      have hC_meas : Measurable[mℱ] (fun ω ↦ sInf (J ω '' (𝒜 ∩ F n))) :=
        measurable_sInf_image_of_isCompact mℱ hCcompact J
          (fun α hα ↦ hJ_meas α hα.1) (fun ω ↦ (hJ_cont ω).mono Set.inter_subset_left)
      have hset : {ω | (Φ ω ∩ F n).Nonempty} =
          {ω | sInf (J ω '' (𝒜 ∩ F n)) ≤ oracleReachableRisk J 𝒜 ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨α, ⟨hα𝒜, hle⟩, hαF⟩
          exact (csInf_le (hCcompact.bddBelow_image ((hJ_cont ω).mono Set.inter_subset_left))
            (Set.mem_image_of_mem _ ⟨hα𝒜, hαF⟩)).trans hle
        · intro hle
          obtain ⟨α, ⟨hα𝒜, hαF⟩, hmin⟩ :=
            hCcompact.exists_isMinOn hCne ((hJ_cont ω).mono Set.inter_subset_left)
          have hJeq : J ω α ≤ sInf (J ω '' (𝒜 ∩ F n)) :=
            le_csInf (hCne.image _) (by rintro _ ⟨β, hβ, rfl⟩; exact hmin hβ)
          exact ⟨α, ⟨hα𝒜, hJeq.trans hle⟩, hαF⟩
      rw [hset]
      exact @measurableSet_le_space Ω mℱ _ _ hC_meas hm_meas
  obtain ⟨αStar, hαStar_meas, hαStar_mem⟩ :=
    @MeasureTheory.exists_everywhereMeasurableSelection_of_isEffrosMeasurable
      Ω (EuclideanSpace ℝ (Fin k)) mℱ _ _ _ _ Φ hΦ_ne hΦ_closed hΦ_effros
  refine ⟨αStar, hαStar_meas, fun ω ↦ ?_⟩
  have hmem := hαStar_mem ω
  refine ⟨hmem.1, fun β hβ ↦ ?_⟩
  exact hmem.2.trans (oracleReachableRisk_le J 𝒜 ω (h𝒜_compact.bddBelow_image (hJ_cont ω)) hβ)

/-- Canonical `mℱ`-measurable selector attaining the reachable minimum everywhere. -/
def reachableOracleSelector (mℱ : MeasurableSpace Ω) {k : ℕ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜_ne : 𝒜.Nonempty) (h𝒜_compact : IsCompact 𝒜)
    (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (hJ_meas : ∀ α ∈ 𝒜, Measurable[mℱ] (fun ω ↦ J ω α))
    (hJ_cont : ∀ ω, ContinuousOn (J ω) 𝒜) :
    Ω → EuclideanSpace ℝ (Fin k) :=
  (exists_measurable_oracle_selector mℱ h𝒜_ne h𝒜_compact J hJ_meas hJ_cont).choose

theorem reachableOracleSelector_spec (mℱ : MeasurableSpace Ω) {k : ℕ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜_ne : 𝒜.Nonempty) (h𝒜_compact : IsCompact 𝒜)
    (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (hJ_meas : ∀ α ∈ 𝒜, Measurable[mℱ] (fun ω ↦ J ω α))
    (hJ_cont : ∀ ω, ContinuousOn (J ω) 𝒜) :
    Measurable[mℱ] (reachableOracleSelector mℱ h𝒜_ne h𝒜_compact J hJ_meas hJ_cont) ∧
      ∀ ω, reachableOracleSelector mℱ h𝒜_ne h𝒜_compact J hJ_meas hJ_cont ω ∈ 𝒜 ∧
        IsMinOn (J ω) 𝒜 (reachableOracleSelector mℱ h𝒜_ne h𝒜_compact J hJ_meas hJ_cont ω) :=
  (exists_measurable_oracle_selector mℱ h𝒜_ne h𝒜_compact J hJ_meas hJ_cont).choose_spec

theorem measurable_ambient_reachableOracleSelector {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℤ mΩ) (t : ℤ) {k : ℕ} {𝒜 : Set (EuclideanSpace ℝ (Fin k))}
    (h𝒜_ne : 𝒜.Nonempty) (h𝒜_compact : IsCompact 𝒜)
    (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (hJ_meas : ∀ α ∈ 𝒜, Measurable[ℱ t] (fun ω ↦ J ω α))
    (hJ_cont : ∀ ω, ContinuousOn (J ω) 𝒜) :
    Measurable[mΩ] (reachableOracleSelector (ℱ t) h𝒜_ne h𝒜_compact J hJ_meas hJ_cont) :=
  (reachableOracleSelector_spec (ℱ t) h𝒜_ne h𝒜_compact J hJ_meas hJ_cont).1.mono
    (ℱ.le t) le_rfl

/-- Everywhere-Carath\'eodory `mℱ`-measurable surrogate built from a pointwise-`mℱ`-measurable
objective on a compact set `𝒜` via uniform extension off a countable dense subset. -/
private lemma exists_caratheodory_surrogate_of_isCompact [MeasurableSpace Ω] {k : ℕ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜_compact : IsCompact 𝒜)
    (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (hJ_meas : ∀ α ∈ 𝒜, Measurable (fun ω ↦ J ω α)) :
    ∃ Jtilde : Ω → EuclideanSpace ℝ (Fin k) → ℝ,
      (∀ α ∈ 𝒜, Measurable (fun ω ↦ Jtilde ω α)) ∧
      (∀ ω, ContinuousOn (Jtilde ω) 𝒜) ∧
      (∀ ω, ContinuousOn (J ω) 𝒜 → ∀ α ∈ 𝒜, Jtilde ω α = J ω α) := by
  classical
  obtain ⟨D, hD𝒜, hDcount, h𝒜D⟩ := h𝒜_compact.exists_countable_dense_subset
  let ι : D → 𝒜 := fun d ↦ ⟨d.1, hD𝒜 d.2⟩
  have hι_ui : IsUniformInducing ι :=
    ⟨by simp [ι, uniformity_subtype, Filter.comap_comap, Function.comp_def]⟩
  have hι_dense : DenseRange ι := by
    rintro ⟨x, hx⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, hyD, hyx⟩ := Metric.mem_closure_iff.mp (h𝒜D hx) ε hε
    exact ⟨⟨y, hD𝒜 hyD⟩, ⟨⟨y, hyD⟩, rfl⟩, hyx⟩
  let di := hι_ui.isDenseInducing hι_dense
  let E : Set Ω := {ω | ∀ n : ℕ, ∃ m : ℕ, ∀ x ∈ D, ∀ y ∈ D,
    dist x y < ((m : ℝ) + 1)⁻¹ → dist (J ω x) (J ω y) < ((n : ℝ) + 1)⁻¹}
  have hE_meas : MeasurableSet E := by
    have hpair : (D ×ˢ D).Countable := hDcount.prod hDcount
    have hE_eq : E = ⋂ n : ℕ, ⋃ m : ℕ, ⋂ p ∈ D ×ˢ D,
        {ω : Ω | dist p.1 p.2 < ((m : ℝ) + 1)⁻¹ → dist (J ω p.1) (J ω p.2) < ((n : ℝ) + 1)⁻¹} := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_prod, Prod.forall]
      exact ⟨fun h n ↦ let ⟨m, hm⟩ := h n; ⟨m, fun a b ⟨ha, hb⟩ ↦ hm a ha b hb⟩,
        fun h n ↦ let ⟨m, hm⟩ := h n; ⟨m, fun a ha b hb ↦ hm a b ⟨ha, hb⟩⟩⟩
    rw [hE_eq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun m ↦
      MeasurableSet.biInter hpair fun p hp ↦ ?_
    by_cases hdist : dist p.1 p.2 < ((m : ℝ) + 1)⁻¹
    · simp only [hdist, true_implies]
      have hm1 := hJ_meas p.1 (hD𝒜 hp.1)
      have hm2 := hJ_meas p.2 (hD𝒜 hp.2)
      exact measurableSet_lt (continuous_dist.measurable.comp (hm1.prodMk hm2)) measurable_const
    · simp only [hdist, false_implies, Set.ofPred_true]
      exact MeasurableSet.univ
  have hcont_mem : ∀ ω, ContinuousOn (J ω) 𝒜 → ω ∈ E := fun ω hcont n ↦ by
    have huc := h𝒜_compact.uniformContinuousOn_of_continuous hcont
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (((n : ℝ) + 1)⁻¹)
      (inv_pos.mpr (by positivity))
    obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
    refine ⟨m, fun x hx y hy hxy ↦ hδ_uc x (hD𝒜 hx) y (hD𝒜 hy) (hxy.trans ?_)⟩
    exact inv_lt_of_inv_lt₀ hδ (hm.trans (by exact_mod_cast Nat.lt_succ_self m))
  have hmem_uc : ∀ ω ∈ E, UniformContinuous (fun d : D ↦ J ω d.1) := fun ω hω ↦
    Metric.uniformContinuous_iff.mpr fun ε hε ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
      obtain ⟨m, hm⟩ := hω n
      refine ⟨((m : ℝ) + 1)⁻¹, inv_pos.mpr (by positivity), fun a b hab ↦ (hm a.1 a.2 b.1 b.2
        hab).trans ?_⟩
      exact inv_lt_of_inv_lt₀ hε (hn.trans (by exact_mod_cast Nat.lt_succ_self n))
  let Jtilde : Ω → EuclideanSpace ℝ (Fin k) → ℝ := fun ω α ↦
    if ω ∈ E then
      if hα : α ∈ 𝒜 then di.extend (fun d : D ↦ J ω d.1) ⟨α, hα⟩ else 0
    else 0
  refine ⟨Jtilde, fun α hα ↦ ?_, fun ω ↦ ?_, fun ω hcont α hα ↦ ?_⟩
  · obtain ⟨u, huD, hu_lim⟩ := mem_closure_iff_seq_limit.mp (h𝒜D hα)
    let fseq : ℕ → Ω → ℝ := fun n ω ↦ if ω ∈ E then J ω (u n) else 0
    have hf_meas : ∀ n, Measurable (fseq n) := fun n ↦
      Measurable.ite hE_meas (hJ_meas (u n) (hD𝒜 (huD n))) measurable_const
    have hf_lim : ∀ ω, Filter.Tendsto (fun n ↦ fseq n ω) Filter.atTop (𝓝 (Jtilde ω α)) := by
      intro ω
      by_cases hω : ω ∈ E
      · simp only [fseq, Jtilde, hω, hα, ↓reduceIte, ↓reduceDIte]
        have hspec := uniformly_extend_spec hι_ui hι_dense (hmem_uc ω hω) ⟨α, hα⟩
        have hu_sub : Filter.Tendsto (fun n : ℕ ↦ (⟨u n, huD n⟩ : D)) Filter.atTop
            (Filter.comap ι (𝓝 ⟨α, hα⟩)) := by
          rw [Filter.tendsto_comap_iff]
          exact tendsto_subtype_rng.mpr hu_lim
        exact hspec.comp hu_sub
      · simp [fseq, Jtilde, hω]
    exact measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr hf_lim)
  · by_cases hω : ω ∈ E
    · have hcext : Continuous (di.extend (fun d : D ↦ J ω d.1)) :=
        (uniformContinuous_uniformly_extend hι_ui hι_dense (hmem_uc ω hω)).continuous
      rw [continuousOn_iff_continuous_domRestrict]
      refine hcext.congr fun ⟨α, hα⟩ ↦ ?_
      simp [Set.domRestrict, Jtilde, hω, hα]
    · have : Set.EqOn (Jtilde ω) 0 𝒜 := fun α _ ↦ by simp [Jtilde, hω]
      exact continuousOn_const.congr this
  · have hω := hcont_mem ω hcont
    have hg_cont : Continuous (fun x : 𝒜 ↦ J ω x.1) :=
      continuousOn_iff_continuous_domRestrict.mp hcont
    have hext_eq := di.extend_unique (f := fun d : D ↦ J ω d.1) (g := fun x : 𝒜 ↦ J ω x.1)
      (fun d ↦ rfl) hg_cont
    simp [Jtilde, hω, hα, hext_eq]

/-- Almost-sure Carath\'eodory measurable selector theorem (`eq::unpredictableGain`): on a nonempty
compact gain set `𝒜`, if `ω ↦ J ω α` is `mℱ`-measurable for every `α ∈ 𝒜` and `J ω` is continuous
on `𝒜` `P`-almost surely, there exists an `mℱ`-measurable selector `αStar` valued in `𝒜` everywhere
and minimizing `J ω` on `𝒜` `P`-almost surely. -/
theorem exists_measurable_oracle_selector_ae (mℱ : MeasurableSpace Ω) {_ : MeasurableSpace Ω}
    (P : Measure Ω) {k : ℕ} {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜_ne : 𝒜.Nonempty)
    (h𝒜_compact : IsCompact 𝒜) (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (hJ_meas : ∀ α ∈ 𝒜, Measurable[mℱ] (fun ω ↦ J ω α))
    (hJ_cont : ∀ᵐ ω ∂P, ContinuousOn (J ω) 𝒜) :
    ∃ αStar : Ω → EuclideanSpace ℝ (Fin k),
      Measurable[mℱ] αStar ∧ (∀ ω, αStar ω ∈ 𝒜) ∧ ∀ᵐ ω ∂P, IsMinOn (J ω) 𝒜 (αStar ω) := by
  obtain ⟨Jtilde, hJt_meas, hJt_cont, hJt_eq⟩ :=
    @exists_caratheodory_surrogate_of_isCompact Ω mℱ k 𝒜 h𝒜_compact J hJ_meas
  obtain ⟨αStar, hα_meas, hα_spec⟩ :=
    exists_measurable_oracle_selector mℱ h𝒜_ne h𝒜_compact Jtilde hJt_meas hJt_cont
  refine ⟨αStar, hα_meas, fun ω ↦ (hα_spec ω).1, hJ_cont.mono fun ω hcont β hβ ↦ ?_⟩
  have hmin : Jtilde ω (αStar ω) ≤ Jtilde ω β := (hα_spec ω).2 hβ
  rwa [hJt_eq ω hcont (αStar ω) (hα_spec ω).1, hJt_eq ω hcont β hβ] at hmin

/-- Canonical `mℱ`-measurable reachable-oracle selector under `P`-almost-sure continuity on `𝒜`. -/
def reachableOracleSelectorAE (mℱ : MeasurableSpace Ω) {_ : MeasurableSpace Ω} (P : Measure Ω)
    {k : ℕ} {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜_ne : 𝒜.Nonempty)
    (h𝒜_compact : IsCompact 𝒜) (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (hJ_meas : ∀ α ∈ 𝒜, Measurable[mℱ] (fun ω ↦ J ω α))
    (hJ_cont : ∀ᵐ ω ∂P, ContinuousOn (J ω) 𝒜) :
    Ω → EuclideanSpace ℝ (Fin k) :=
  (exists_measurable_oracle_selector_ae mℱ P h𝒜_ne h𝒜_compact J hJ_meas hJ_cont).choose

/-- Specification of `reachableOracleSelectorAE`: `mℱ`-measurable, everywhere in `𝒜`, and
`P`-almost surely minimizing `J ω` over `𝒜`. -/
theorem reachableOracleSelectorAE_spec (mℱ : MeasurableSpace Ω) {_ : MeasurableSpace Ω}
    (P : Measure Ω) {k : ℕ} {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜_ne : 𝒜.Nonempty)
    (h𝒜_compact : IsCompact 𝒜) (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (hJ_meas : ∀ α ∈ 𝒜, Measurable[mℱ] (fun ω ↦ J ω α))
    (hJ_cont : ∀ᵐ ω ∂P, ContinuousOn (J ω) 𝒜) :
    Measurable[mℱ] (reachableOracleSelectorAE mℱ P h𝒜_ne h𝒜_compact J hJ_meas hJ_cont) ∧
      (∀ ω, reachableOracleSelectorAE mℱ P h𝒜_ne h𝒜_compact J hJ_meas hJ_cont ω ∈ 𝒜) ∧
      ∀ᵐ ω ∂P, IsMinOn (J ω) 𝒜
        (reachableOracleSelectorAE mℱ P h𝒜_ne h𝒜_compact J hJ_meas hJ_cont ω) :=
  (exists_measurable_oracle_selector_ae mℱ P h𝒜_ne h𝒜_compact J hJ_meas hJ_cont).choose_spec

/-- Algorithmic excess risk gap $\mathcal{E}_t^{\mathrm{alg}}(\alpha) =
J_{t+1\mid t}(\alpha) - R^\star_{t+1}$ (Eq. `eq:benchmark_decomposition_biom`). -/
def algGap {k : ℕ} (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (𝒜 : Set (EuclideanSpace ℝ (Fin k))) (ω : Ω) (α : EuclideanSpace ℝ (Fin k)) : ℝ :=
  J ω α - oracleReachableRisk J 𝒜 ω

theorem algGap_def {k : ℕ} (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (𝒜 : Set (EuclideanSpace ℝ (Fin k))) (ω : Ω) (α : EuclideanSpace ℝ (Fin k)) :
    algGap J 𝒜 ω α = J ω α - oracleReachableRisk J 𝒜 ω := rfl

/-- Realisability gap $\mathcal{E}_t^{\mathrm{real}} =
R^\star_{t+1} - R^\dagger_{t+1}$ (Eq. `eq:benchmark_decomposition_biom`). -/
def realGap {k : ℕ} (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (𝒜 : Set (EuclideanSpace ℝ (Fin k))) (R : Ω → Λ → ℝ) (S : Set Λ) (ω : Ω) : ℝ :=
  oracleReachableRisk J 𝒜 ω - oracleGlobalRisk R S ω

theorem realGap_def {k : ℕ} (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (𝒜 : Set (EuclideanSpace ℝ (Fin k))) (R : Ω → Λ → ℝ) (S : Set Λ) (ω : Ω) :
    realGap J 𝒜 R S ω = oracleReachableRisk J 𝒜 ω - oracleGlobalRisk R S ω := rfl

/-- Decomposition of total excess predictive risk over the global state oracle into the sum of
the algorithmic gap `algGap` and the realisability gap `realGap`. -/
theorem excessRisk_eq_algGap_add_realGap {k : ℕ} (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (𝒜 : Set (EuclideanSpace ℝ (Fin k))) (R : Ω → Λ → ℝ) (S : Set Λ) (ω : Ω)
    (α : EuclideanSpace ℝ (Fin k)) :
    J ω α - oracleGlobalRisk R S ω = algGap J 𝒜 ω α + realGap J 𝒜 R S ω := by
  rw [algGap_def, realGap_def]; ring

/-- The algorithmic excess risk gap is non-negative for every admissible gain `α ∈ 𝒜` when
`J ω '' 𝒜` is bounded below. -/
theorem algGap_nonneg {k : ℕ} (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (𝒜 : Set (EuclideanSpace ℝ (Fin k))) (ω : Ω) (hbdd : BddBelow (J ω '' 𝒜))
    {α : EuclideanSpace ℝ (Fin k)} (hα : α ∈ 𝒜) :
    0 ≤ algGap J 𝒜 ω α :=
  sub_nonneg.mpr (oracleReachableRisk_le J 𝒜 ω hbdd hα)

/-- The realisability gap is non-negative whenever the reachable state set lies inside the global
state set `S` and `R ω '' S` is bounded below. -/
theorem realGap_nonneg {m k : ℕ} (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (𝒜 : Set (EuclideanSpace ℝ (Fin k))) (h𝒜 : 𝒜.Nonempty)
    (R : Ω → EuclideanSpace ℝ (Fin m) → ℝ) (S : Set (EuclideanSpace ℝ (Fin m)))
    (b : Ω → EuclideanSpace ℝ (Fin m)) (H : Ω → Matrix (Fin m) (Fin k) ℝ) (ω : Ω)
    (hreach : reachableSet (b ω) (H ω) 𝒜 ⊆ S) (hbdd : BddBelow (R ω '' S))
    (hJR : ∀ α ∈ 𝒜, J ω α = R ω (hatLambda (b ω) (H ω) α)) :
    0 ≤ realGap J 𝒜 R S ω := by
  rw [realGap_def, sub_nonneg, oracleReachableRisk_eq_sInf_reachableSet J 𝒜 R b H ω hJR]
  exact csInf_le_csInf hbdd ((h𝒜.image _).image _) (Set.image_mono hreach)

end OracleAndDecomposition

section BregmanDiameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bregman diameter $\Omega_{\Psi,\mathcal{K}} =
\sup_{\alpha,\beta \in \mathcal{K}} \mathcal{B}_\Psi(\alpha, \beta)$ (Eq. `eq::Omega`). -/
def bregmanDiam (Ψ : E → ℝ) (𝒦 : Set E) : ℝ :=
  sSup ((fun p : E × E ↦ bregmanDivergence Ψ p.1 p.2) '' (𝒦 ×ˢ 𝒦))

theorem bregmanDiam_def (Ψ : E → ℝ) (𝒦 : Set E) :
    bregmanDiam Ψ 𝒦 =
      sSup ((fun p : E × E ↦ bregmanDivergence Ψ p.1 p.2) '' (𝒦 ×ˢ 𝒦)) := rfl

/-- One-sided Bregman path increment $\Delta_{\Psi,\mathcal{K}}(u, v) =
\sup_{\alpha \in \mathcal{K}} \{\mathcal{B}_\Psi(u,\alpha) - \mathcal{B}_\Psi(v,\alpha)\}$
(Eq. `eq::bregmanincrements`). -/
def bregmanPathInc (Ψ : E → ℝ) (𝒦 : Set E) (u v : E) : ℝ :=
  sSup ((fun α ↦ bregmanDivergence Ψ u α - bregmanDivergence Ψ v α) '' 𝒦)

theorem bregmanPathInc_def (Ψ : E → ℝ) (𝒦 : Set E) (u v : E) :
    bregmanPathInc Ψ 𝒦 u v =
      sSup ((fun α ↦ bregmanDivergence Ψ u α - bregmanDivergence Ψ v α) '' 𝒦) := rfl

/-- Explicit upper-boundedness guard for `bregmanDiam Ψ 𝒦`, ensuring `sSup` is non-totalized. -/
def HasFiniteBregmanDiam (Ψ : E → ℝ) (𝒦 : Set E) : Prop :=
  BddAbove ((fun p : E × E ↦ bregmanDivergence Ψ p.1 p.2) '' (𝒦 ×ˢ 𝒦))

theorem hasFiniteBregmanDiam_def (Ψ : E → ℝ) (𝒦 : Set E) :
    HasFiniteBregmanDiam Ψ 𝒦 =
      BddAbove ((fun p : E × E ↦ bregmanDivergence Ψ p.1 p.2) '' (𝒦 ×ˢ 𝒦)) := rfl

theorem hasFiniteBregmanDiam_iff {Ψ : E → ℝ} {𝒦 : Set E} :
    HasFiniteBregmanDiam Ψ 𝒦 ↔
      BddAbove ((fun p : E × E ↦ bregmanDivergence Ψ p.1 p.2) '' (𝒦 ×ˢ 𝒦)) := Iff.rfl

theorem bregmanDivergence_le_bregmanDiam {Ψ : E → ℝ} {𝒦 : Set E}
    (hfin : HasFiniteBregmanDiam Ψ 𝒦) {u v : E} (hu : u ∈ 𝒦) (hv : v ∈ 𝒦) :
    bregmanDivergence Ψ u v ≤ bregmanDiam Ψ 𝒦 :=
  le_csSup hfin ⟨(u, v), ⟨hu, hv⟩, rfl⟩

theorem bregmanDiam_nonneg {Ψ : E → ℝ} {𝒦 : Set E} (hne : 𝒦.Nonempty)
    (hfin : HasFiniteBregmanDiam Ψ 𝒦) :
    0 ≤ bregmanDiam Ψ 𝒦 := by
  obtain ⟨u, hu⟩ := hne
  simpa [bregmanDivergence_self] using bregmanDivergence_le_bregmanDiam hfin hu hu

private lemma continuousOn_bregmanDivergence {Ψ : E → ℝ} {𝒦 : Set E}
    (hΨ : ContinuousOn Ψ 𝒦) (hΨ' : ContinuousOn (fderiv ℝ Ψ) 𝒦) :
    ContinuousOn (fun p : E × E ↦ bregmanDivergence Ψ p.1 p.2) (𝒦 ×ˢ 𝒦) := by
  have heq : (fun p : E × E ↦ bregmanDivergence Ψ p.1 p.2) =
      fun p : E × E ↦ Ψ p.1 - Ψ p.2 - (fderiv ℝ Ψ p.2) (p.1 - p.2) := by
    ext p; exact bregmanDivergence_def Ψ p.1 p.2
  rw [heq]
  have h1 : ContinuousOn (fun p : E × E ↦ Ψ p.1) (𝒦 ×ˢ 𝒦) :=
    hΨ.comp continuousOn_fst fun _ hp ↦ hp.1
  have h2 : ContinuousOn (fun p : E × E ↦ Ψ p.2) (𝒦 ×ˢ 𝒦) :=
    hΨ.comp continuousOn_snd fun _ hp ↦ hp.2
  have h3a : ContinuousOn (fun p : E × E ↦ fderiv ℝ Ψ p.2) (𝒦 ×ˢ 𝒦) :=
    hΨ'.comp continuousOn_snd fun _ hp ↦ hp.2
  have h3 : ContinuousOn (fun p : E × E ↦ (fderiv ℝ Ψ p.2) (p.1 - p.2)) (𝒦 ×ˢ 𝒦) :=
    h3a.clm_apply (continuousOn_fst.sub continuousOn_snd)
  exact (h1.sub h2).sub h3

/-- Compactness and continuous differentiability on `𝒦` guarantee finite Bregman diameter
(covering compact interior localisations $\mathcal{A}_\varepsilon$). -/
theorem hasFiniteBregmanDiam_of_isCompact {Ψ : E → ℝ} {𝒦 : Set E} (h𝒦 : IsCompact 𝒦)
    (hΨ : ContinuousOn Ψ 𝒦) (hΨ' : ContinuousOn (fderiv ℝ Ψ) 𝒦) :
    HasFiniteBregmanDiam Ψ 𝒦 :=
  (h𝒦.prod h𝒦).bddAbove_image (continuousOn_bregmanDivergence hΨ hΨ')

/-- Finite Bregman diameter when `Ψ` is $C^1$ on an open neighbourhood of a compact set `𝒦`. -/
theorem hasFiniteBregmanDiam_of_contDiffOn {Ψ : E → ℝ} {𝒦 U : Set E} (h𝒦 : IsCompact 𝒦)
    (hU : IsOpen U) (h𝒦U : 𝒦 ⊆ U) (hΨ : ContDiffOn ℝ 1 Ψ U) :
    HasFiniteBregmanDiam Ψ 𝒦 :=
  hasFiniteBregmanDiam_of_isCompact h𝒦 (hΨ.continuousOn.mono h𝒦U)
    ((hΨ.continuousOn_fderiv_of_isOpen hU le_rfl).mono h𝒦U)

/-- Nonnegativity of `bregmanDivergence` on `𝒦` for convex potentials differentiable on `𝒦`. -/
theorem bregmanDivergence_nonneg_of_convexOn {Ψ : E → ℝ} {𝒦 : Set E}
    (hconv : ConvexOn ℝ 𝒦 Ψ) (hdiff : ∀ α ∈ 𝒦, DifferentiableAt ℝ Ψ α)
    {x y : E} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) :
    0 ≤ bregmanDivergence Ψ x y := by
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt hconv.1
    (fun z hz ↦ (hdiff z hz).hasFDerivAt.hasFDerivWithinAt)).mp hconv x hx y hy
  rw [bregmanDivergence_def]
  linarith

/-- Finite Bregman diameter and convexity yield upper-boundedness of `bregmanPathInc`
(Eq. `eq::bregmanincrements`). -/
theorem bddAbove_bregmanPathInc {Ψ : E → ℝ} {𝒦 : Set E}
    (hfin : HasFiniteBregmanDiam Ψ 𝒦) (hconv : ConvexOn ℝ 𝒦 Ψ)
    (hdiff : ∀ α ∈ 𝒦, DifferentiableAt ℝ Ψ α) {u v : E} (hu : u ∈ 𝒦) (hv : v ∈ 𝒦) :
    BddAbove ((fun α ↦ bregmanDivergence Ψ u α - bregmanDivergence Ψ v α) '' 𝒦) := by
  refine ⟨bregmanDiam Ψ 𝒦, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  have hnn := bregmanDivergence_nonneg_of_convexOn hconv hdiff hv hα
  have hle := bregmanDivergence_le_bregmanDiam hfin hu hα
  linarith

theorem bddAbove_bregmanPathInc_of_isCompact {Ψ : E → ℝ} {𝒦 : Set E} (h𝒦 : IsCompact 𝒦)
    (hΨ : ContinuousOn Ψ 𝒦) (hΨ' : ContinuousOn (fderiv ℝ Ψ) 𝒦) (u v : E) :
    BddAbove ((fun α ↦ bregmanDivergence Ψ u α - bregmanDivergence Ψ v α) '' 𝒦) := by
  have hcont_at : ∀ x : E,
      ContinuousOn (fun α ↦ bregmanDivergence Ψ x α) 𝒦 := fun x ↦ by
    have heq : (fun α ↦ bregmanDivergence Ψ x α) =
        fun α ↦ Ψ x - Ψ α - (fderiv ℝ Ψ α) (x - α) := by
      ext α; exact bregmanDivergence_def Ψ x α
    rw [heq]
    exact (continuousOn_const.sub hΨ).sub
      (hΨ'.clm_apply (continuousOn_const.sub continuousOn_id))
  exact h𝒦.bddAbove_image ((hcont_at u).sub (hcont_at v))

theorem bregmanPathInc_le_bregmanDiam {Ψ : E → ℝ} {𝒦 : Set E} (hne : 𝒦.Nonempty)
    (hfin : HasFiniteBregmanDiam Ψ 𝒦) (hconv : ConvexOn ℝ 𝒦 Ψ)
    (hdiff : ∀ α ∈ 𝒦, DifferentiableAt ℝ Ψ α) {u v : E} (hu : u ∈ 𝒦) (hv : v ∈ 𝒦) :
    bregmanPathInc Ψ 𝒦 u v ≤ bregmanDiam Ψ 𝒦 := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨α, hα, rfl⟩
  have hnn := bregmanDivergence_nonneg_of_convexOn hconv hdiff hv hα
  have hle := bregmanDivergence_le_bregmanDiam hfin hu hα
  linarith

theorem bregmanDivergence_sub_le_bregmanPathInc {Ψ : E → ℝ} {𝒦 : Set E} {u v α : E}
    (hbdd : BddAbove ((fun β ↦ bregmanDivergence Ψ u β - bregmanDivergence Ψ v β) '' 𝒦))
    (hα : α ∈ 𝒦) :
    bregmanDivergence Ψ u α - bregmanDivergence Ψ v α ≤ bregmanPathInc Ψ 𝒦 u v :=
  le_csSup hbdd (Set.mem_image_of_mem _ hα)

/-- Lower bound $\Delta_{\Psi,\mathcal{K}}(u, v) \ge \mathcal{B}_\Psi(u, v)$ (`main.tex:2658`). -/
theorem bregmanDivergence_le_bregmanPathInc {Ψ : E → ℝ} {𝒦 : Set E} {u v : E}
    (hbdd : BddAbove ((fun β ↦ bregmanDivergence Ψ u β - bregmanDivergence Ψ v β) '' 𝒦))
    (hv : v ∈ 𝒦) :
    bregmanDivergence Ψ u v ≤ bregmanPathInc Ψ 𝒦 u v := by
  have h := bregmanDivergence_sub_le_bregmanPathInc hbdd hv
  simpa [bregmanDivergence_self] using h

theorem bregmanPathInc_nonneg {Ψ : E → ℝ} {𝒦 : Set E} {u v : E}
    (hbdd : BddAbove ((fun β ↦ bregmanDivergence Ψ u β - bregmanDivergence Ψ v β) '' 𝒦))
    (hconv : ConvexOn ℝ 𝒦 Ψ) (hdiff : ∀ α ∈ 𝒦, DifferentiableAt ℝ Ψ α)
    (hu : u ∈ 𝒦) (hv : v ∈ 𝒦) :
    0 ≤ bregmanPathInc Ψ 𝒦 u v :=
  (bregmanDivergence_nonneg_of_convexOn hconv hdiff hu hv).trans
    (bregmanDivergence_le_bregmanPathInc hbdd hv)

@[simp]
theorem bregmanPathInc_self {Ψ : E → ℝ} {𝒦 : Set E} (hne : 𝒦.Nonempty) (u : E) :
    bregmanPathInc Ψ 𝒦 u u = 0 := by
  rw [bregmanPathInc_def]
  have himg : ((fun α ↦ bregmanDivergence Ψ u α - bregmanDivergence Ψ u α) '' 𝒦) = {0} := by
    ext x
    simp only [Set.mem_image, sub_self, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨α, hα⟩ := hne; ⟨α, hα, h.symm⟩⟩
  rw [himg, csSup_singleton]

end BregmanDiameter

end

end Papers.arxiv_2608_09218

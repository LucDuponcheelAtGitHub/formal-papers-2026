module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës,
"An Information Theoretic Proof of the Radon-Nikodym Theorem",
arXiv:2601.09308 (v2), https://arxiv.org/abs/2601.09308.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Topology.DomainTopology.ContinuousValuation
public import PaperLib.Topology.DomainTopology.PrevisionFunctor
public import PaperLib.Topology.DomainTopology.Subcontinuation
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.UrysohnsLemma

/-!
# Continuous Valuations, Valuation Integrals, and Borel Extensions

Formalization of the topological continuous-valuation and integration material in the latter part
of Section II-C (`RadonArXiv.tex` lines 331–371) of Peter Harremoës, *An Information Theoretic
Proof of the Radon-Nikodym Theorem* (`arXiv:2601.09308v2`).

We formalize:
1. **$\tau$-smooth measures and continuous valuations** (`RadonArXiv.tex` lines 331–340):
   the $\tau$-smoothness predicate `IsTauSmooth` on a measure (preservation of directed suprema of
   open sets) and the bridge `isTauSmooth_of_eq_continuousValuation` (together with
   `continuousValuationOfMeasure`).
2. **Valuation integral of lower semicontinuous functions** (`RadonArXiv.tex` lines 356–371):
   `valuationIntegral` via the layer-cake integral over superlevel open sets, monotonicity, scaling,
   indicator evaluation (`valuationIntegral_indicator`), dyadic step approximation, Scott continuity
   (`valuationIntegral_scottContinuous`), finite modularity telescoping for additivity
   (`valuationIntegral_add`), linear combinations of open indicators
   (`valuationIntegral_list_sum_smul_indicator`), simple-function supremum characterization
   (`valuationIntegral_eq_iSup_simple`), and the induced linear prevision
   `continuousValuationPrevision`.
3. **Example 5** (`RadonArXiv.tex` lines 342–345):
   `existsUnique_regular_tauSmooth_measure_of_isBounded_compact_t2`, extending any bounded
   continuous valuation on a compact Hausdorff space to a unique regular $\tau$-smooth Borel
   measure via Riesz–Markov–Kakutani (`NNRealRMK.rieszMeasure`).
4. **Example 6** (`RadonArXiv.tex` lines 347–350):
   `existsUnique_weaklyRegular_tauSmooth_measure_of_isLocallyFinite_metric`, extending any
   locally finite continuous valuation on a metric space to a unique weakly regular, locally
   finite, $\tau$-smooth Borel measure via Carathéodory's metric outer measure criterion, plus
   `existsUnique_regular_tauSmooth_measure_of_isLocallyFinite_metric_locallyCompact` when the
   metric space is locally compact.
5. **Non-vacuity witnesses** on `Bool` (Example 5) and `ℝ` (Example 6).

## Main declarations

All public declarations below live in `namespace Papers.arxiv_2601_09308`:

* `IsTauSmooth`, `isTauSmooth_of_eq_continuousValuation`, `continuousValuationOfMeasure`
* `valuationIntegral`, `valuationIntegral_zero`, `valuationIntegral_mono`,
  `valuationIntegral_indicator`, `valuationIntegral_smul`, `valuationIntegral_scottContinuous`,
  `valuationIntegral_add`, `valuationIntegral_list_sum_smul_indicator`,
  `valuationIntegral_eq_iSup_simple`, `continuousValuationPrevision`
* `existsUnique_regular_tauSmooth_measure_of_isBounded_compact_t2`
* `existsUnique_weaklyRegular_tauSmooth_measure_of_isLocallyFinite_metric`
* `existsUnique_regular_tauSmooth_measure_of_isLocallyFinite_metric_locallyCompact`
* `witness_example5_bool`, `witness_example6_real`

## Source correspondence

* `RadonArXiv.tex` (`arXiv:2601.09308v2`, Section II-C,
  lines 331–371):
  - Lines 331–340: `IsTauSmooth`, `isTauSmooth_of_eq_continuousValuation`,
    `continuousValuationOfMeasure`.
  - Example 5 (lines 342–345):
    `existsUnique_regular_tauSmooth_measure_of_isBounded_compact_t2`.
  - Example 6 (lines 347–350):
    `existsUnique_weaklyRegular_tauSmooth_measure_of_isLocallyFinite_metric`,
    `existsUnique_regular_tauSmooth_measure_of_isLocallyFinite_metric_locallyCompact`.
  - Lines 356–371: `valuationIntegral`, `valuationIntegral_indicator`,
    `valuationIntegral_list_sum_smul_indicator`, `valuationIntegral_eq_iSup_simple`,
    `continuousValuationPrevision`.
-/

public section

open MeasureTheory TopologicalSpace Filter Set Function
open scoped ENNReal NNReal Topology CompactlySupported

namespace Papers.arxiv_2601_09308

/-! ### 1. $\tau$-Smooth Measures and Continuous Valuations -/

section TauSmooth

/-- A Borel measure $\mu$ on a topological space $X$ is *$\tau$-smooth* if it preserves
directed suprema of open sets: $\mu(\bigcup_{U \in d} U) = \sup_{U \in d} \mu(U)$ for every
nonempty directed family $d \subseteq \mathcal{O}(X)$. -/
@[expose]
def IsTauSmooth {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ {d : Set (Opens X)}, d.Nonempty → DirectedOn (· ≤ ·) d →
    μ (sSup d : Opens X) = ⨆ U ∈ d, μ U

/-- A $\tau$-smooth measure preserves directed suprema of nonempty directed families of open sets.
-/
theorem IsTauSmooth.map_sSup_of_directedOn {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsTauSmooth μ) {d : Set (Opens X)} (hne : d.Nonempty)
    (hdir : DirectedOn (· ≤ ·) d) :
    μ (sSup d : Opens X) = ⨆ U ∈ d, μ U :=
  hμ hne hdir

/-- A $\tau$-smooth measure preserves indexed suprema of nonempty directed families of open sets.
-/
theorem IsTauSmooth.map_iSup_of_directed {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsTauSmooth μ) {ι : Sort*} [Nonempty ι] {U : ι → Opens X}
    (hdir : Directed (· ≤ ·) U) :
    μ (⨆ i, U i : Opens X) = ⨆ i, μ (U i) := by
  have hne : (Set.range U).Nonempty := Set.range_nonempty U
  have hdir' : DirectedOn (· ≤ ·) (Set.range U) := hdir.directedOn_range
  rw [← sSup_range, hμ.map_sSup_of_directedOn hne hdir', iSup_range]

/-- Any measure agreeing with a continuous valuation on all open sets is $\tau$-smooth. -/
theorem isTauSmooth_of_eq_continuousValuation {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {ν : ContinuousValuation X}
    (hμν : ∀ U : Opens X, μ U = ν U) : IsTauSmooth μ := by
  intro d hne hdir
  rw [hμν (sSup d), ν.map_sSup_of_directedOn hne hdir, sSup_image]
  simp only [hμν]

/-- A $\tau$-smooth Borel measure restricts on open sets to a continuous valuation. -/
@[expose]
noncomputable def continuousValuationOfMeasure {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) (hμ : IsTauSmooth μ) :
    ContinuousValuation X where
  toFun U := μ (U : Set X)
  map_bot' := by simp
  modular' U V := by
    have hUV := measure_union_add_inter (μ := μ) (U : Set X) V.isOpen.measurableSet
    simpa [Opens.coe_sup, Opens.coe_inf] using hUV.symm
  scottContinuous' := by
    intro d hne hdir W hW
    have hWeq : W = sSup d := hW.unique (isLUB_sSup d)
    refine ⟨?_, ?_⟩
    · rintro _ ⟨U, hUd, rfl⟩
      exact μ.mono (hW.1 hUd)
    · intro b hb
      dsimp only
      rw [hWeq, hμ hne hdir]
      exact iSup₂_le fun U hUd ↦ hb ⟨U, hUd, rfl⟩

/-- Evaluation of `continuousValuationOfMeasure μ hμ` at an open set `U`. -/
@[simp]
theorem continuousValuationOfMeasure_apply {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) (hμ : IsTauSmooth μ) (U : Opens X) :
    continuousValuationOfMeasure μ hμ U = μ U :=
  rfl

end TauSmooth

/-! ### 2. Valuation Integral of Lower Semicontinuous Functions -/

section ValuationIntegral

private lemma isOpen_ofReal_lt {X : Type*} [TopologicalSpace X]
    (g : LowerSemicontinuous X) (t : ℝ) : IsOpen {x : X | ENNReal.ofReal t < g x} := by
  simpa only [ENNReal.ofReal] using g.isOpen_preimage_Ioi t.toNNReal

private def openSuperlevel {X : Type*} [TopologicalSpace X]
    (g : LowerSemicontinuous X) (t : ℝ) : Opens X :=
  ⟨{x : X | ENNReal.ofReal t < g x}, isOpen_ofReal_lt g t⟩

private lemma openSuperlevel_antitone_threshold {X : Type*} [TopologicalSpace X]
    (g : LowerSemicontinuous X) : Antitone (openSuperlevel g) :=
  fun _ _ hst _ hx ↦ lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hst) hx

private lemma openSuperlevel_monotone_fun {X : Type*} [TopologicalSpace X]
    {g₁ g₂ : LowerSemicontinuous X} (hle : g₁ ≤ g₂) (t : ℝ) :
    openSuperlevel g₁ t ≤ openSuperlevel g₂ t := fun _ hx ↦
  lt_of_lt_of_le hx (hle _)

private lemma measurable_valuation_openSuperlevel {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) (g : LowerSemicontinuous X) :
    Measurable fun t : ℝ ↦ ν (openSuperlevel g t) :=
  (ν.monotone.comp_antitone (openSuperlevel_antitone_threshold g)).measurable

/-- The Choquet/layer-cake integral of a lower semicontinuous function $g : \mathcal{L}(X)$
against a continuous valuation $\nu$:
$\int g\,\mathrm{d}\nu = \int_0^\infty \nu(\{x \mid t < g(x)\})\,\mathrm{d}t$. -/
noncomputable def valuationIntegral {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) (g : LowerSemicontinuous X) : ℝ≥0∞ :=
  ∫⁻ t : ℝ in Set.Ioi (0 : ℝ), ν (openSuperlevel g t)

/-- The valuation integral of the zero function vanishes. -/
@[simp]
theorem valuationIntegral_zero {X : Type*} [TopologicalSpace X] (ν : ContinuousValuation X) :
    valuationIntegral ν 0 = 0 := by
  simp only [valuationIntegral]
  have hzero : ∀ t ∈ Set.Ioi (0 : ℝ), ν (openSuperlevel (0 : LowerSemicontinuous X) t) = 0 := by
    intro t _
    have hbot : openSuperlevel (0 : LowerSemicontinuous X) t = ⊥ := by
      ext x
      simp [openSuperlevel]
    rw [hbot, ν.map_bot]
  rw [setLIntegral_congr_fun measurableSet_Ioi hzero]
  simp

/-- Monotonicity of the valuation integral with respect to the pointwise order on lower
semicontinuous functions. -/
@[gcongr]
theorem valuationIntegral_mono {X : Type*} [TopologicalSpace X] (ν : ContinuousValuation X)
    {g₁ g₂ : LowerSemicontinuous X} (h : g₁ ≤ g₂) :
    valuationIntegral ν g₁ ≤ valuationIntegral ν g₂ :=
  lintegral_mono fun t ↦ ν.mono (openSuperlevel_monotone_fun h t)

/-- Monotonicity of `valuationIntegral ν` as a `Monotone` predicate. -/
theorem valuationIntegral_monotone {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) : Monotone (valuationIntegral ν) :=
  fun _ _ h ↦ valuationIntegral_mono ν h

/-- The valuation integral of an open-set indicator $\mathbf{1}_U$ equals $\nu(U)$. -/
@[simp]
theorem valuationIntegral_indicator {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) (U : Opens X) :
    valuationIntegral ν (LowerSemicontinuous.indicator U) = ν U := by
  simp only [valuationIntegral]
  have heq : Set.EqOn (fun t : ℝ ↦ ν (openSuperlevel (LowerSemicontinuous.indicator U) t))
      ((Set.Ioo (0 : ℝ) 1).indicator fun _ ↦ ν U) (Set.Ioi (0 : ℝ)) := by
    intro t ht
    by_cases ht1 : t < 1
    · have hmem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht, ht1⟩
      have hopen : openSuperlevel (LowerSemicontinuous.indicator U) t = U := by
        ext x
        simp only [openSuperlevel, Opens.coe_mk, Set.mem_ofPred_eq,
          LowerSemicontinuous.indicator_apply]
        by_cases hx : x ∈ U <;> simp [hx, ht1]
      simp [hmem, hopen]
    · have hnot : t ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ ht1 h.2
      have h1 : (1 : ENNReal) ≤ ENNReal.ofReal t := by
        simpa using ENNReal.ofReal_le_ofReal (not_lt.mp ht1)
      have hopen : openSuperlevel (LowerSemicontinuous.indicator U) t = ⊥ := by
        ext x
        simp only [openSuperlevel, Opens.coe_mk, Set.mem_ofPred_eq,
          LowerSemicontinuous.indicator_apply, Opens.coe_bot, Set.mem_empty_iff_false, iff_false,
          not_lt]
        by_cases hx : x ∈ U
        · simpa [hx] using h1
        · simp [hx]
      simp [hnot, hopen]
  rw [setLIntegral_congr_fun measurableSet_Ioi heq, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
  simp

/-- Positive homogeneity of the valuation integral with respect to `NNReal` scalars. -/
theorem valuationIntegral_smul {X : Type*} [TopologicalSpace X] (ν : ContinuousValuation X)
    (c : NNReal) (g : LowerSemicontinuous X) :
    valuationIntegral ν (c • g) = c • valuationIntegral ν g := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
  have hsuper : ∀ u : ℝ, openSuperlevel (c • g) ((c : ℝ) * u) = openSuperlevel g u := by
    intro u
    ext x
    simp only [openSuperlevel, Opens.coe_mk, Set.mem_ofPred_eq, LowerSemicontinuous.smul_apply]
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal,
      ENNReal.smul_def, smul_eq_mul, mul_comm _ (ENNReal.ofReal u), mul_comm _ (g x)]
    exact ENNReal.mul_lt_mul_iff_left (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top
  have hmap : Measure.map (fun t : ℝ ↦ (c : ℝ) * t) (volume : Measure ℝ) =
      ENNReal.ofReal (|((c : ℝ)⁻¹)|) • (volume : Measure ℝ) := by
    simpa [smul_eq_mul, Module.finrank_self] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hc_pos.ne'
  have hcoe_inv : ENNReal.ofReal (|((c : ℝ)⁻¹)|) = (c : ENNReal)⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr hc_pos), ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal,
      ENNReal.coe_inv hc]
  have hmeas_int : Measurable fun t : ℝ ↦ ν (openSuperlevel (c • g) t) :=
    measurable_valuation_openSuperlevel ν (c • g)
  have hmap_eq :
      (c : ENNReal)⁻¹ * ∫⁻ t : ℝ in Set.Ioi (0 : ℝ), ν (openSuperlevel (c • g) t) =
        ∫⁻ u : ℝ in Set.Ioi (0 : ℝ), ν (openSuperlevel g u) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    have hL :
        (c : ENNReal)⁻¹ *
            ∫⁻ t : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun s ↦ ν (openSuperlevel (c • g) s)) t =
          ∫⁻ t : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun s ↦ ν (openSuperlevel (c • g) s)) t
            ∂(Measure.map (fun u : ℝ ↦ (c : ℝ) * u) volume) := by
      rw [hmap, hcoe_inv, lintegral_smul_measure]
      rfl
    rw [hL, lintegral_map (hmeas_int.indicator measurableSet_Ioi) (measurable_const_mul (c : ℝ))]
    have hind_eq :
        (fun u : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator
          (fun s ↦ ν (openSuperlevel (c • g) s)) ((c : ℝ) * u)) =
          (Set.Ioi (0 : ℝ)).indicator (fun u ↦ ν (openSuperlevel g u)) := by
      ext u
      by_cases hu : 0 < u
      · have hcu : (c : ℝ) * u ∈ Set.Ioi (0 : ℝ) := mul_pos hc_pos hu
        simp [hu, hcu, hsuper u]
      · have hcu : (c : ℝ) * u ∉ Set.Ioi (0 : ℝ) := by
          simpa [mul_pos_iff_of_pos_left hc_pos] using hu
        simp [hu, hcu]
    rw [hind_eq, lintegral_indicator measurableSet_Ioi]
  calc
    valuationIntegral ν (c • g)
        = (c : ENNReal) * ((c : ENNReal)⁻¹ * valuationIntegral ν (c • g)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top,
            one_mul]
    _ = (c : ENNReal) * valuationIntegral ν g := by
          simpa only [valuationIntegral] using congrArg ((c : ENNReal) * ·) hmap_eq
    _ = c • valuationIntegral ν g := rfl

private lemma lsc_sum_apply {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → LowerSemicontinuous X) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma card_filter_fin_lt (N m : ℕ) (hm : m ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ i.1 < m).card = m := by
  let e : {i : Fin N // i.1 < m} ≃ Fin m :=
    ⟨fun i ↦ ⟨i.1.1, i.2⟩, fun j ↦ ⟨⟨j.1, j.2.trans_le hm⟩, j.2⟩,
      fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩
  rw [← Fintype.card_coe]
  simpa using Fintype.card_congr e

private lemma antitone_indicator_card_iff {X : Type*} [TopologicalSpace X]
    {M : ℕ} {U : Fin M → Opens X} (hU : Antitone U) (x : X) (k : Fin M)
    [DecidablePred fun i : Fin M ↦ x ∈ U i] :
    k.1 + 1 ≤ (Finset.univ.filter fun i : Fin M ↦ x ∈ U i).card ↔ x ∈ U k := by
  let S := Finset.univ.filter fun i : Fin M ↦ x ∈ U i
  constructor
  · intro hk
    by_contra hxk
    have hsub : S ⊆ Finset.univ.filter fun i : Fin M ↦ i.1 < k.1 := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi ⊢
      by_contra hge
      exact hxk (hU (not_lt.mp hge) hi)
    have hle := (Finset.card_le_card hsub).trans_eq (card_filter_fin_lt M k.1 k.2.le)
    dsimp only [S] at hle
    omega
  · intro hxk
    have hsub : (Finset.univ.filter fun i : Fin M ↦ i.1 ≤ k.1) ⊆ S := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi ⊢
      exact hU hi hxk
    have hfilt : (Finset.univ.filter fun i : Fin M ↦ i.1 ≤ k.1) =
        Finset.univ.filter fun i : Fin M ↦ i.1 < k.1 + 1 := by
      ext i
      simp
    rw [hfilt] at hsub
    exact (card_filter_fin_lt M (k.1 + 1) k.2) ▸ Finset.card_le_card hsub

private lemma valuationIntegral_nestedIndicators {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) {M : ℕ} {U : Fin M → Opens X} (hU : Antitone U) :
    valuationIntegral ν (∑ k : Fin M, LowerSemicontinuous.indicator (U k)) =
      ∑ k : Fin M, ν (U k) := by
  classical
  by_cases hM : M = 0
  · subst hM
    simp
  let g : LowerSemicontinuous X := ∑ k : Fin M, LowerSemicontinuous.indicator (U k)
  let A : Fin M → Set ℝ := fun k ↦ Set.Ico (k.1 : ℝ) (k.1 + 1 : ℝ) ∩ Set.Ioi (0 : ℝ)
  let T : Set ℝ := Set.Ici (M : ℝ) ∩ Set.Ioi (0 : ℝ)
  have hA_meas : ∀ k : Fin M, MeasurableSet (A k) := fun _ ↦
    measurableSet_Ico.inter measurableSet_Ioi
  have hT_meas : MeasurableSet T := measurableSet_Ici.inter measurableSet_Ioi
  have hA_disj : Set.Pairwise (Finset.univ : Finset (Fin M)) (Disjoint on A) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro t hti htj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have hle : (i.1 + 1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hti.1.2, htj.1.1]
    · have hle : (j.1 + 1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [htj.1.2, hti.1.1]
  have hAT_disj : Disjoint (⋃ k ∈ (Finset.univ : Finset (Fin M)), A k) T := by
    rw [Set.disjoint_left]
    intro t htu htT
    simp only [Finset.mem_univ, Set.mem_iUnion, exists_prop, true_and, Set.mem_inter_iff,
      Set.mem_Ico, A] at htu
    simp only [Set.mem_inter_iff, Set.mem_Ici, T] at htT
    rcases htu with ⟨k, ⟨_, htk⟩, _⟩
    have hkM : (k.1 + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.2
    linarith
  have hcover : Set.Ioi (0 : ℝ) = (⋃ k ∈ (Finset.univ : Finset (Fin M)), A k) ∪ T := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff,
      Set.mem_Ico, Set.mem_Ici, A, T]
    constructor
    · intro ht
      by_cases htM : (M : ℝ) ≤ t
      · exact Or.inr ⟨htM, ht⟩
      · push Not at htM
        have hklt : Nat.floor t < M := (Nat.floor_lt ht.le).mpr htM
        exact Or.inl ⟨⟨Nat.floor t, hklt⟩, trivial, ⟨Nat.floor_le ht.le, Nat.lt_floor_add_one t⟩,
          ht⟩
    · rintro (⟨_, _, _, ht⟩ | ⟨_, ht⟩) <;> exact ht
  have hvol : ∀ k : Fin M, volume (A k) = 1 := by
    intro k
    by_cases hk0 : k.1 = 0
    · have hA0 : A k = Set.Ioo (0 : ℝ) 1 := by
        ext t
        simp only [A, Set.mem_inter_iff, Set.mem_Ico, hk0, Nat.cast_zero, zero_add, Set.mem_Ioi,
          Set.mem_Ioo]
        exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.le, h.2⟩, h.1⟩⟩
      rw [hA0, Real.volume_Ioo]
      simp
    · have hk1 : (1 : ℝ) ≤ k.1 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      have hsub : Set.Ico (k.1 : ℝ) (k.1 + 1 : ℝ) ⊆ Set.Ioi (0 : ℝ) :=
        fun t ht ↦ lt_of_lt_of_le (by positivity) (hk1.trans ht.1)
      have hAk : A k = Set.Ico (k.1 : ℝ) (k.1 + 1 : ℝ) := Set.inter_eq_left.mpr hsub
      rw [hAk, Real.volume_Ico]
      simp
  have hval_on_A : ∀ (k : Fin M) (t : ℝ), t ∈ A k → ν (openSuperlevel g t) = ν (U k) := by
    intro k t htk
    congr 1
    ext x
    simp only [openSuperlevel, Opens.coe_mk, Set.mem_ofPred_eq]
    have hx_val : g x = ((Finset.univ.filter fun i : Fin M ↦ x ∈ U i).card : ENNReal) := by
      simp only [g, lsc_sum_apply, LowerSemicontinuous.indicator_apply]
      rw [Finset.sum_boole]
    rw [hx_val]
    have hlt_iff :
        ENNReal.ofReal t < ((Finset.univ.filter fun i : Fin M ↦ x ∈ U i).card : ENNReal) ↔
          k.1 + 1 ≤ (Finset.univ.filter fun i : Fin M ↦ x ∈ U i).card := by
      have ht_nonneg : 0 ≤ t := le_trans (Nat.cast_nonneg k.1) htk.1.1
      rw [ENNReal.ofReal_lt_iff_lt_toReal ht_nonneg (ENNReal.natCast_ne_top _),
        ENNReal.toReal_natCast]
      constructor
      · intro hlt
        exact Nat.succ_le_of_lt (Nat.cast_lt.mp (htk.1.1.trans_lt hlt))
      · intro hle
        exact lt_of_lt_of_le htk.1.2 (by exact_mod_cast hle)
    exact hlt_iff.trans (antitone_indicator_card_iff hU x k)
  have hval_on_T : ∀ t ∈ T, ν (openSuperlevel g t) = 0 := by
    intro t htT
    have hbot : openSuperlevel g t = ⊥ := by
      ext x
      simp only [openSuperlevel, Opens.coe_mk, Set.mem_ofPred_eq, Opens.coe_bot,
        Set.mem_empty_iff_false, iff_false, not_lt]
      have hx_le : g x ≤ (M : ENNReal) := by
        simp only [g, lsc_sum_apply, LowerSemicontinuous.indicator_apply]
        calc
          (∑ i : Fin M, if x ∈ U i then (1 : ENNReal) else 0)
              ≤ ∑ _ : Fin M, (1 : ENNReal) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp
          _ = (M : ENNReal) := by simp
      exact hx_le.trans (by simpa using ENNReal.ofReal_le_ofReal htT.1)
    rw [hbot, ν.map_bot]
  calc
    valuationIntegral ν g
        = ∫⁻ t in (⋃ k ∈ (Finset.univ : Finset (Fin M)), A k) ∪ T, ν (openSuperlevel g t) := by
          rw [valuationIntegral, ← hcover]
    _ = (∫⁻ t in (⋃ k ∈ (Finset.univ : Finset (Fin M)), A k), ν (openSuperlevel g t)) +
          ∫⁻ t in T, ν (openSuperlevel g t) :=
          lintegral_union hT_meas hAT_disj
    _ = (∑ k : Fin M, ∫⁻ t in A k, ν (openSuperlevel g t)) + 0 := by
          congr 1
          · exact lintegral_biUnion_finset hA_disj (fun k _ ↦ hA_meas k) _
          · rw [setLIntegral_congr_fun hT_meas hval_on_T]
            simp
    _ = ∑ k : Fin M, ν (U k) := by
          rw [add_zero]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [setLIntegral_congr_fun (hA_meas k) (hval_on_A k), setLIntegral_const, hvol k,
            mul_one]

private noncomputable def approxLSC {X : Type*} [TopologicalSpace X]
    (g : LowerSemicontinuous X) (n : ℕ) : LowerSemicontinuous X :=
  ((2⁻¹ : NNReal) ^ n) •
    ∑ k : Fin (n * 2 ^ n),
      LowerSemicontinuous.indicator
        (openSuperlevel g (((k.1 : ℝ) + 1) / (2 : ℝ) ^ n))

private lemma approxLSC_apply {X : Type*} [TopologicalSpace X]
    (g : LowerSemicontinuous X) (n : ℕ) (x : X) :
    approxLSC g n x =
      (((2⁻¹ : NNReal) ^ n : NNReal) : ENNReal) *
        ((Finset.univ.filter fun k : Fin (n * 2 ^ n) ↦
          ENNReal.ofReal (((k.1 : ℝ) + 1) / (2 : ℝ) ^ n) < g x).card : ENNReal) := by
  classical
  simp only [approxLSC, LowerSemicontinuous.smul_apply, lsc_sum_apply,
    LowerSemicontinuous.indicator_apply, ENNReal.smul_def, smul_eq_mul, openSuperlevel,
    Opens.mem_mk, Set.mem_ofPred_eq]
  rw [Finset.sum_boole]

private lemma approxLSC_le {X : Type*} [TopologicalSpace X]
    (g : LowerSemicontinuous X) (n : ℕ) : approxLSC g n ≤ g := by
  classical
  intro x
  rw [approxLSC_apply]
  set S := Finset.univ.filter fun k : Fin (n * 2 ^ n) ↦
    ENNReal.ofReal (((k.1 : ℝ) + 1) / (2 : ℝ) ^ n) < g x
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · simp [h0]
  have hmax : ∃ k ∈ S, k.1 + 1 = S.card := by
    have hanti : Antitone fun k : Fin (n * 2 ^ n) ↦
        openSuperlevel g (((k.1 : ℝ) + 1) / (2 : ℝ) ^ n) := by
      intro a b hab
      refine openSuperlevel_antitone_threshold g ?_
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hab) (by positivity)
    have hle_univ : S.card ≤ n * 2 ^ n := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (n * 2 ^ n))) _
    have hlt : S.card - 1 < n * 2 ^ n := lt_of_lt_of_le (Nat.sub_lt hpos Nat.one_pos) hle_univ
    refine ⟨⟨S.card - 1, hlt⟩, ?_, Nat.sub_add_cancel hpos⟩
    have hcard_ge : (⟨S.card - 1, hlt⟩ : Fin (n * 2 ^ n)).1 + 1 ≤ S.card := by
      simpa using (Nat.sub_add_cancel hpos).le
    have hmem := (antitone_indicator_card_iff hanti x ⟨S.card - 1, hlt⟩).mp
      (by simpa [S, openSuperlevel] using hcard_ge)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
  rcases hmax with ⟨k, hkS, hkcard⟩
  have hlt_gx : ENNReal.ofReal (((k.1 : ℝ) + 1) / (2 : ℝ) ^ n) < g x :=
    (Finset.mem_filter.mp hkS).2
  have heq :
      (((2⁻¹ : NNReal) ^ n : NNReal) : ENNReal) * (S.card : ENNReal) =
        ENNReal.ofReal (((k.1 : ℝ) + 1) / (2 : ℝ) ^ n) := by
    rw [← hkcard, ← Nat.cast_add_one (R := ℝ) k.1, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      div_eq_mul_inv, ENNReal.coe_pow, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat,
      ENNReal.inv_pow, mul_comm ((2 : ENNReal)⁻¹ ^ n)]
  exact heq ▸ hlt_gx.le

private lemma approxLSC_mono {X : Type*} [TopologicalSpace X]
    (g : LowerSemicontinuous X) : Monotone (approxLSC g) := by
  refine monotone_nat_of_le_succ fun n x ↦ ?_
  rw [approxLSC_apply, approxLSC_apply]
  set S₁ := Finset.univ.filter fun k : Fin (n * 2 ^ n) ↦
    ENNReal.ofReal (((k.1 : ℝ) + 1) / (2 : ℝ) ^ n) < g x
  set S₂ := Finset.univ.filter fun k : Fin ((n + 1) * 2 ^ (n + 1)) ↦
    ENNReal.ofReal (((k.1 : ℝ) + 1) / (2 : ℝ) ^ (n + 1)) < g x
  have hbound : 2 * (n * 2 ^ n) ≤ (n + 1) * 2 ^ (n + 1) := by
    rw [pow_succ']
    nlinarith [Nat.one_le_two_pow (n := n)]
  let f : Fin (n * 2 ^ n) × Fin 2 → Fin ((n + 1) * 2 ^ (n + 1)) := fun p ↦
    ⟨2 * p.1.1 + p.2.1, by have h1 := p.1.2; have h2 := p.2.2; omega⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hval : 2 * a₁.1 + b₁.1 = 2 * a₂.1 + b₂.1 := congrArg Fin.val h
    have hb₁ := b₁.2
    have hb₂ := b₂.2
    ext <;> dsimp only <;> omega
  have hf_maps : Set.MapsTo f ((S₁ ×ˢ (Finset.univ : Finset (Fin 2)) : Finset _) : Set _)
      (S₂ : Set _) := by
    rintro ⟨k, b⟩ hkb
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and, S₁] at hkb
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S₂, f]
    have hle : (((2 * k.1 + b.1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) ≤
        ((k.1 : ℝ) + 1) / (2 : ℝ) ^ n := by
      have hb : (b.1 : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ b.2
      rw [pow_succ', div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hle) hkb.1
  have hcard : 2 * S₁.card ≤ S₂.card := by
    have h1 := Finset.card_le_card_of_injOn f hf_maps (fun _ _ _ _ h ↦ hf_inj h)
    simpa [Finset.card_product, mul_comm] using h1
  have hpow : (2⁻¹ : NNReal) ^ n = (2⁻¹ : NNReal) ^ (n + 1) * (2 : NNReal) := by
    rw [pow_succ, mul_assoc, inv_mul_cancel₀ (by norm_num), mul_one]
  calc
    (((2⁻¹ : NNReal) ^ n : NNReal) : ENNReal) * (S₁.card : ENNReal)
        = (((2⁻¹ : NNReal) ^ (n + 1) : NNReal) : ENNReal) * ((2 * S₁.card : ℕ) : ENNReal) := by
          rw [hpow, ENNReal.coe_mul, Nat.cast_mul, mul_assoc]
          congr 1
    _ ≤ (((2⁻¹ : NNReal) ^ (n + 1) : NNReal) : ENNReal) * (S₂.card : ENNReal) := by gcongr

private lemma iSup_approxLSC {X : Type*} [TopologicalSpace X]
    (g : LowerSemicontinuous X) : ⨆ n : ℕ, approxLSC g n = g := by
  ext x
  rw [LowerSemicontinuous.iSup_apply]
  refine le_antisymm (iSup_le fun n ↦ approxLSC_le g n x) ?_
  refine le_of_forall_lt fun r hr ↦ ?_
  obtain ⟨q, hrq, hqg⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  have hqr_pos : (0 : ℝ) < (q : ℝ) - r.toReal := by
    have hr_lt_top : r < ⊤ := hrq.trans ENNReal.coe_lt_top
    have hlt : r.toReal < (q : ℝ) := by
      simpa [ENNReal.coe_toReal] using
        (ENNReal.toReal_lt_toReal hr_lt_top.ne ENNReal.coe_ne_top).mpr hrq
    linarith
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (q : ℝ)
  obtain ⟨n₂, hn₂⟩ := exists_pow_lt_of_lt_one hqr_pos (by norm_num : (2⁻¹ : ℝ) < 1)
  let n := max n₁ n₂
  have hn_q : (q : ℝ) ≤ n := hn₁.trans (by exact_mod_cast le_max_left n₁ n₂)
  have hn_pow : (2⁻¹ : ℝ) ^ n < (q : ℝ) - r.toReal :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right n₁ n₂)) hn₂
  let m : ℕ := Nat.floor ((q : ℝ) * (2 : ℝ) ^ n)
  have hm_le : (m : ℝ) ≤ (q : ℝ) * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
  have hm_gt : (q : ℝ) * (2 : ℝ) ^ n - 1 < m := by
    linarith [Nat.lt_floor_add_one ((q : ℝ) * (2 : ℝ) ^ n)]
  have hm_le_n : m ≤ n * 2 ^ n := by
    have h1 : (m : ℝ) ≤ (n * 2 ^ n : ℕ) := by
      calc (m : ℝ) ≤ (q : ℝ) * (2 : ℝ) ^ n := hm_le
        _ ≤ (n : ℝ) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hn_q (by positivity)
        _ = ((n * 2 ^ n : ℕ) : ℝ) := by push_cast; rfl
    exact_mod_cast h1
  set S := Finset.univ.filter fun k : Fin (n * 2 ^ n) ↦
    ENNReal.ofReal (((k.1 : ℝ) + 1) / (2 : ℝ) ^ n) < g x
  have hsub : (Finset.univ.filter fun k : Fin (n * 2 ^ n) ↦ k.1 < m) ⊆ S := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hk ⊢
    have hk_le : ((k.1 : ℝ) + 1) / (2 : ℝ) ^ n ≤ q := by
      have hk1 : (k.1 : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hk
      rw [div_le_iff₀ (by positivity)]
      exact hk1.trans hm_le
    exact lt_of_le_of_lt (by simpa using ENNReal.ofReal_le_ofReal hk_le) hqg
  have hm_le_S : m ≤ S.card :=
    (card_filter_fin_lt (n * 2 ^ n) m hm_le_n) ▸ Finset.card_le_card hsub
  have hr_lt_approx : r < approxLSC g n x := by
    rw [approxLSC_apply]
    have hr_eq : r = ENNReal.ofReal r.toReal :=
      (ENNReal.ofReal_toReal (hrq.trans ENNReal.coe_lt_top).ne).symm
    have hreal_lt : r.toReal < (2⁻¹ : ℝ) ^ n * m := by
      have hdiv : (q : ℝ) - (2⁻¹ : ℝ) ^ n = (2⁻¹ : ℝ) ^ n * ((q : ℝ) * (2 : ℝ) ^ n - 1) := by
        rw [inv_pow]
        field_simp
      have h1 : (q : ℝ) - (2⁻¹ : ℝ) ^ n < (2⁻¹ : ℝ) ^ n * m := by
        rw [hdiv]
        exact mul_lt_mul_of_pos_left hm_gt (by positivity)
      linarith
    have hval_eq :
        (((2⁻¹ : NNReal) ^ n : NNReal) : ENNReal) * (m : ENNReal) =
          ENNReal.ofReal ((2⁻¹ : ℝ) ^ n * m) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_natCast, ENNReal.coe_pow, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
    have hpos_prod : (0 : ℝ) < (2⁻¹ : ℝ) ^ n * m :=
      lt_of_le_of_lt ENNReal.toReal_nonneg hreal_lt
    calc r = ENNReal.ofReal r.toReal := hr_eq
      _ < ENNReal.ofReal ((2⁻¹ : ℝ) ^ n * m) :=
          (ENNReal.ofReal_lt_ofReal_iff hpos_prod).mpr hreal_lt
      _ = (((2⁻¹ : NNReal) ^ n : NNReal) : ENNReal) * (m : ENNReal) := hval_eq.symm
      _ ≤ (((2⁻¹ : NNReal) ^ n : NNReal) : ENNReal) * (S.card : ENNReal) := by gcongr
  exact lt_of_lt_of_le hr_lt_approx (le_iSup (fun k ↦ approxLSC g k x) n)

private lemma valuationIntegral_approxLSC {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) (g : LowerSemicontinuous X) (n : ℕ) :
    valuationIntegral ν (approxLSC g n) =
      (((2⁻¹ : NNReal) ^ n : NNReal) : ENNReal) *
        ∑ k : Fin (n * 2 ^ n), ν (openSuperlevel g (((k.1 : ℝ) + 1) / (2 : ℝ) ^ n)) := by
  have hanti : Antitone fun k : Fin (n * 2 ^ n) ↦
      openSuperlevel g (((k.1 : ℝ) + 1) / (2 : ℝ) ^ n) := by
    intro a b hab
    refine openSuperlevel_antitone_threshold g ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hab) (by positivity)
  rw [approxLSC, valuationIntegral_smul, ENNReal.smul_def, smul_eq_mul,
    valuationIntegral_nestedIndicators ν hanti]

private lemma valuationIntegral_eq_iSup_approxLSC {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) (g : LowerSemicontinuous X) :
    valuationIntegral ν g = ⨆ n : ℕ, valuationIntegral ν (approxLSC g n) := by
  have hopen_eq : ∀ t : ℝ,
      openSuperlevel g t = ⨆ n : ℕ, openSuperlevel (approxLSC g n) t := by
    intro t
    ext x
    simp only [openSuperlevel, Opens.coe_mk, Set.mem_ofPred_eq, Opens.coe_iSup, Set.mem_iUnion]
    constructor
    · intro hlt
      rw [← iSup_approxLSC g, LowerSemicontinuous.iSup_apply] at hlt
      exact lt_iSup_iff.mp hlt
    · rintro ⟨n, hn⟩
      exact lt_of_lt_of_le hn (approxLSC_le g n x)
  have hopen_dir : ∀ t : ℝ, Directed (· ≤ ·) fun n : ℕ ↦ openSuperlevel (approxLSC g n) t := by
    intro t a b
    exact ⟨max a b,
      openSuperlevel_monotone_fun (approxLSC_mono g (le_max_left a b)) t,
      openSuperlevel_monotone_fun (approxLSC_mono g (le_max_right a b)) t⟩
  have hval_eq : ∀ t : ℝ,
      ν (openSuperlevel g t) = ⨆ n : ℕ, ν (openSuperlevel (approxLSC g n) t) := by
    intro t
    rw [hopen_eq t, ν.map_iSup_of_directed (hopen_dir t)]
  have hmeas : ∀ n : ℕ, Measurable fun t : ℝ ↦ ν (openSuperlevel (approxLSC g n) t) :=
    fun n ↦ measurable_valuation_openSuperlevel ν (approxLSC g n)
  have hmono : Monotone fun n : ℕ ↦ fun t : ℝ ↦ ν (openSuperlevel (approxLSC g n) t) :=
    fun _ _ hab t ↦ ν.mono (openSuperlevel_monotone_fun (approxLSC_mono g hab) t)
  simp only [valuationIntegral]
  simp_rw [hval_eq]
  exact lintegral_iSup hmeas hmono

/-- The valuation integral is Scott-continuous on `LowerSemicontinuous X`. -/
theorem valuationIntegral_scottContinuous {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) : ScottContinuous (valuationIntegral ν) := by
  intro d hne hdir g hg
  have hgeq : g = sSup d := hg.unique (isLUB_sSup d)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨h, hhd, rfl⟩
    exact valuationIntegral_mono ν (hg.1 hhd)
  · intro b hb
    rw [hgeq, valuationIntegral_eq_iSup_approxLSC ν (sSup d)]
    refine iSup_le fun n ↦ ?_
    rw [valuationIntegral_approxLSC]
    have hsup_open : ∀ t : ℝ,
        openSuperlevel (sSup d) t = sSup ((fun h ↦ openSuperlevel h t) '' d) := by
      intro t
      ext x
      simp only [openSuperlevel, Opens.coe_mk, Set.mem_ofPred_eq, LowerSemicontinuous.sSup_apply,
        Opens.coe_sSup, Set.mem_iUnion, Set.mem_image, exists_prop]
      constructor
      · intro hlt
        obtain ⟨_, ⟨h, rfl⟩, h1⟩ := lt_sSup_iff.mp hlt
        obtain ⟨_, ⟨hh, rfl⟩, h2⟩ := lt_sSup_iff.mp h1
        exact ⟨openSuperlevel h t, ⟨h, hh, rfl⟩, h2⟩
      · rintro ⟨_, ⟨h, hh, rfl⟩, hlt⟩
        exact lt_of_lt_of_le hlt (le_iSup₂ (f := fun f (_ : f ∈ d) ↦ f x) h hh)
    have hdir_open : ∀ t : ℝ,
        DirectedOn (· ≤ ·) ((fun h ↦ openSuperlevel h t) '' d) := by
      rintro t _ ⟨h₁, hh₁, rfl⟩ _ ⟨h₂, hh₂, rfl⟩
      obtain ⟨h₃, hh₃, h₁₃, h₂₃⟩ := hdir h₁ hh₁ h₂ hh₂
      exact ⟨openSuperlevel h₃ t, ⟨h₃, hh₃, rfl⟩,
        openSuperlevel_monotone_fun h₁₃ t, openSuperlevel_monotone_fun h₂₃ t⟩
    have hval_sup : ∀ t : ℝ,
        ν (openSuperlevel (sSup d) t) = ⨆ h ∈ d, ν (openSuperlevel h t) := by
      intro t
      rw [hsup_open t, ν.map_sSup_of_directedOn (hne.image _) (hdir_open t), sSup_image,
        iSup_image]
    simp_rw [hval_sup]
    have hfin_directed : ∀ (s : Finset (Fin (n * 2 ^ n))) (t : Fin (n * 2 ^ n) → ℝ),
        (∑ k ∈ s, ⨆ h ∈ d, ν (openSuperlevel h (t k))) ≤
          ⨆ h ∈ d, ∑ k ∈ s, ν (openSuperlevel h (t k)) := by
      intro s t
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine le_trans (add_le_add le_rfl ih) ?_
        have : Nonempty d := hne.to_subtype
        simp_rw [iSup_subtype']
        refine ENNReal.iSup_add_iSup_le fun h₁ h₂ ↦ ?_
        obtain ⟨h₃, hh₃, h₁₃, h₂₃⟩ := hdir h₁.1 h₁.2 h₂.1 h₂.2
        calc
          ν (openSuperlevel h₁.1 (t a)) + ∑ k ∈ s, ν (openSuperlevel h₂.1 (t k))
              ≤ ν (openSuperlevel h₃ (t a)) + ∑ k ∈ s, ν (openSuperlevel h₃ (t k)) := by
                gcongr
                · exact ν.mono (openSuperlevel_monotone_fun h₁₃ (t a))
                · exact ν.mono (openSuperlevel_monotone_fun h₂₃ (t _))
          _ = ∑ k ∈ insert a s, ν (openSuperlevel h₃ (t k)) := by rw [Finset.sum_insert ha]
          _ ≤ ⨆ h : d, ∑ k ∈ insert a s, ν (openSuperlevel h.1 (t k)) :=
                le_iSup (fun h : d ↦ ∑ k ∈ insert a s, ν (openSuperlevel h.1 (t k))) ⟨h₃, hh₃⟩
    calc
      (((2⁻¹ : NNReal) ^ n : NNReal) : ENNReal) *
          ∑ k : Fin (n * 2 ^ n), ⨆ h ∈ d, ν (openSuperlevel h (((k.1 : ℝ) + 1) / (2 : ℝ) ^ n))
          ≤ (((2⁻¹ : NNReal) ^ n : NNReal) : ENNReal) *
              ⨆ h ∈ d, ∑ k : Fin (n * 2 ^ n),
                ν (openSuperlevel h (((k.1 : ℝ) + 1) / (2 : ℝ) ^ n)) := by
            gcongr
            exact hfin_directed Finset.univ _
      _ = ⨆ h ∈ d, (((2⁻¹ : NNReal) ^ n : NNReal) : ENNReal) *
            ∑ k : Fin (n * 2 ^ n), ν (openSuperlevel h (((k.1 : ℝ) + 1) / (2 : ℝ) ^ n)) := by
            simp only [ENNReal.mul_iSup]
      _ = ⨆ h ∈ d, valuationIntegral ν (approxLSC h n) := by
            congr 1 with h
            congr 1 with _
            exact (valuationIntegral_approxLSC ν h n).symm
      _ ≤ b := iSup₂_le fun h hh ↦ (valuationIntegral_mono ν (approxLSC_le h n)).trans
            (hb ⟨h, hh, rfl⟩)

private lemma nestedIndicators_add_indicator {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) {M : ℕ} {U : Fin M → Opens X} (hU : Antitone U) (V : Opens X) :
    ∃ W : Fin (M + 1) → Opens X, Antitone W ∧
      (∑ k : Fin M, LowerSemicontinuous.indicator (U k)) + LowerSemicontinuous.indicator V =
        ∑ k : Fin (M + 1), LowerSemicontinuous.indicator (W k) ∧
      ∑ k : Fin (M + 1), ν (W k) = (∑ k : Fin M, ν (U k)) + ν V := by
  let Uext : ℕ → Opens X := fun i ↦
    if i = 0 then ⊤ else if h : i - 1 < M then U ⟨i - 1, h⟩ else ⊥
  have hUext_anti : Antitone Uext := by
    intro i j hij
    by_cases hi0 : i = 0
    · simp [Uext, hi0]
    · have hj0 : j ≠ 0 := by omega
      simp only [Uext, hi0, ↓reduceIte, hj0]
      split_ifs with hj hi
      · exact hU (by exact_mod_cast Nat.sub_le_sub_right hij 1)
      · omega
      · exact bot_le
      · exact le_rfl
  let W : Fin (M + 1) → Opens X := fun k ↦ Uext (k.1 + 1) ⊔ (Uext k.1 ⊓ V)
  have hW_anti : Antitone W := fun _ _ hab ↦
    sup_le_sup (hUext_anti (Nat.succ_le_succ hab)) (inf_le_inf_right V (hUext_anti hab))
  refine ⟨W, hW_anti, ?_, ?_⟩
  · ext x
    rw [LowerSemicontinuous.add_apply, lsc_sum_apply, lsc_sum_apply,
      LowerSemicontinuous.indicator_apply]
    simp only [LowerSemicontinuous.indicator_apply]
    classical
    rw [Finset.sum_boole, Finset.sum_boole]
    set m := (Finset.univ.filter fun k : Fin M ↦ x ∈ U k).card
    have hm_le : m ≤ M := by
      simpa [m] using Finset.card_filter_le (Finset.univ : Finset (Fin M)) _
    have hP_iff : ∀ i : ℕ, x ∈ Uext i ↔ i ≤ m := by
      intro i
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [Uext]
      · simp only [Uext, hi0, ↓reduceIte]
        split_ifs with him
        · have hmem := (antitone_indicator_card_iff hU x ⟨i - 1, him⟩).symm
          have hi1 : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0)
          simpa [m, hi1] using hmem
        · refine ⟨by simp, fun him' ↦ ?_⟩
          omega
    by_cases hxV : x ∈ V
    · have hW_filt :
          (Finset.univ.filter fun k : Fin (M + 1) ↦ x ∈ W k) =
            Finset.univ.filter fun k : Fin (M + 1) ↦ k.1 < m + 1 := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, W, Opens.mem_sup, Opens.mem_inf,
          hxV, and_true, hP_iff]
        omega
      rw [hW_filt, card_filter_fin_lt (M + 1) (m + 1) (Nat.succ_le_succ hm_le)]
      simp [hxV]
    · have hW_filt :
          (Finset.univ.filter fun k : Fin (M + 1) ↦ x ∈ W k) =
            Finset.univ.filter fun k : Fin (M + 1) ↦ k.1 < m := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, W, Opens.mem_sup, Opens.mem_inf,
          hxV, and_false, or_false, hP_iff]
        omega
      rw [hW_filt, card_filter_fin_lt (M + 1) m (hm_le.trans (Nat.le_succ M))]
      simp [hxV]
  · by_cases hVtop : ν V = ⊤
    · have hW0 : V ≤ W 0 := by
        simp only [W, Fin.val_zero, Uext, ↓reduceIte, top_inf_eq]
        exact le_sup_right
      have hWtop : (∑ k : Fin (M + 1), ν (W k)) = ⊤ :=
        top_unique ((hVtop ▸ ν.mono hW0).trans
          (Finset.single_le_sum (f := fun k ↦ ν (W k))
            (fun _ _ ↦ zero_le) (Finset.mem_univ (0 : Fin (M + 1)))))
      rw [hWtop, hVtop, add_top]
    · have hUext_V_lt : ∀ i : ℕ, ν (Uext i ⊓ V) < ⊤ := fun i ↦
        (ν.mono inf_le_right).trans_lt (lt_top_iff_ne_top.mpr hVtop)
      let S : ℝ≥0∞ := ∑ k : Fin (M + 1), ν (Uext (k.1 + 1) ⊓ V)
      have hS_ne_top : S ≠ ⊤ :=
        (ENNReal.sum_lt_top.mpr fun k _ ↦ hUext_V_lt (k.1 + 1)).ne
      have hmod : ∀ k : Fin (M + 1),
          ν (W k) + ν (Uext (k.1 + 1) ⊓ V) = ν (Uext (k.1 + 1)) + ν (Uext k.1 ⊓ V) := by
        intro k
        have hinf : Uext (k.1 + 1) ⊓ (Uext k.1 ⊓ V) = Uext (k.1 + 1) ⊓ V := by
          rw [← inf_assoc, inf_of_le_left (hUext_anti (Nat.le_succ k.1))]
        rw [← hinf]
        exact (ν.modular (Uext (k.1 + 1)) (Uext k.1 ⊓ V)).symm
      have hsum_mod :
          (∑ k : Fin (M + 1), ν (W k)) + S =
            (∑ k : Fin (M + 1), ν (Uext (k.1 + 1))) + ∑ k : Fin (M + 1), ν (Uext k.1 ⊓ V) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ hmod k
      have hsum1 : (∑ k : Fin (M + 1), ν (Uext (k.1 + 1))) = ∑ k : Fin M, ν (U k) := by
        rw [Fin.sum_univ_castSucc, Fin.val_last]
        have hlast : Uext (M + 1) = ⊥ := by simp [Uext]
        rw [hlast, ν.map_bot, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Uext, k.2]
      have hsum2 : (∑ k : Fin (M + 1), ν (Uext k.1 ⊓ V)) = ν V + S := by
        have hbot : Uext (M + 1) = ⊥ := by simp [Uext]
        have hlast : ν (Uext ((Fin.last M).1 + 1) ⊓ V) = 0 := by
          rw [Fin.val_last, hbot, bot_inf_eq, ν.map_bot]
        have hS_split : S = ∑ k : Fin M, ν (Uext (k.1 + 1) ⊓ V) := by
          simp only [S, Fin.sum_univ_castSucc, hlast, add_zero]
          rfl
        rw [Fin.sum_univ_succ, hS_split]
        simp [Uext]
      rw [hsum1, hsum2, ← add_assoc] at hsum_mod
      exact (ENNReal.add_left_inj hS_ne_top).mp hsum_mod

private lemma valuationIntegral_list_sum_indicator {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) (L : List (Opens X)) :
    (∃ M : ℕ, ∃ U : Fin M → Opens X, Antitone U ∧
      (L.map LowerSemicontinuous.indicator).sum =
        ∑ k : Fin M, LowerSemicontinuous.indicator (U k)) ∧
      valuationIntegral ν (L.map LowerSemicontinuous.indicator).sum = (L.map fun U ↦ ν U).sum := by
  induction L with
  | nil =>
    refine ⟨⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩, by simp⟩
  | cons V L ih =>
    rcases ih with ⟨⟨M, U, hU, hL⟩, hint⟩
    obtain ⟨W, hW, hsum, hval⟩ := nestedIndicators_add_indicator ν hU V
    refine ⟨⟨M + 1, W, hW, ?_⟩, ?_⟩
    · simp only [List.map_cons, List.sum_cons, hL, add_comm (LowerSemicontinuous.indicator V)]
      exact hsum
    · have hsum_eq :
          ((V :: L).map LowerSemicontinuous.indicator).sum =
            ∑ k : Fin (M + 1), LowerSemicontinuous.indicator (W k) := by
        simp only [List.map_cons, List.sum_cons, hL, add_comm (LowerSemicontinuous.indicator V)]
        exact hsum
      rw [hsum_eq, valuationIntegral_nestedIndicators ν hW, hval]
      have hU_val : (∑ k : Fin M, ν (U k)) = (L.map fun U ↦ ν U).sum := by
        rw [← valuationIntegral_nestedIndicators ν hU, ← hL, hint]
      rw [hU_val, add_comm]
      simp only [List.map_cons, List.sum_cons]

/-- Additivity of the valuation integral on lower semicontinuous functions. -/
theorem valuationIntegral_add {X : Type*} [TopologicalSpace X] (ν : ContinuousValuation X)
    (g₁ g₂ : LowerSemicontinuous X) :
    valuationIntegral ν (g₁ + g₂) = valuationIntegral ν g₁ + valuationIntegral ν g₂ := by
  let hseq : ℕ → LowerSemicontinuous X := fun n ↦ approxLSC g₁ n + approxLSC g₂ n
  have hmono : Monotone hseq := fun _ _ hab x ↦
    add_le_add (approxLSC_mono g₁ hab x) (approxLSC_mono g₂ hab x)
  have hdir : DirectedOn (· ≤ ·) (Set.range hseq) := hmono.directed_le.directedOn_range
  have hsup : sSup (Set.range hseq) = g₁ + g₂ := by
    ext x
    rw [LowerSemicontinuous.sSup_apply, LowerSemicontinuous.add_apply]
    simp_rw [iSup_range]
    have h1 := congrArg (fun f : LowerSemicontinuous X ↦ f x) (iSup_approxLSC g₁)
    have h2 := congrArg (fun f : LowerSemicontinuous X ↦ f x) (iSup_approxLSC g₂)
    rw [LowerSemicontinuous.iSup_apply] at h1 h2
    simp only [hseq, LowerSemicontinuous.add_apply]
    rw [← ENNReal.iSup_add_iSup_of_monotone (fun _ _ hab ↦ approxLSC_mono g₁ hab x)
      (fun _ _ hab ↦ approxLSC_mono g₂ hab x), h1, h2]
  have hscott : valuationIntegral ν (g₁ + g₂) = ⨆ n : ℕ, valuationIntegral ν (hseq n) := by
    have hlub := (valuationIntegral_scottContinuous ν) (Set.range_nonempty hseq) hdir
      (isLUB_sSup (Set.range hseq))
    rw [← hsup, ← hlub.sSup_eq, sSup_image, iSup_range]
  have hstep : ∀ n : ℕ,
      valuationIntegral ν (hseq n) =
        valuationIntegral ν (approxLSC g₁ n) + valuationIntegral ν (approxLSC g₂ n) := by
    intro n
    let L₁ : List (Opens X) := (List.finRange (n * 2 ^ n)).map fun k ↦
      openSuperlevel g₁ (((k.1 : ℝ) + 1) / (2 : ℝ) ^ n)
    let L₂ : List (Opens X) := (List.finRange (n * 2 ^ n)).map fun k ↦
      openSuperlevel g₂ (((k.1 : ℝ) + 1) / (2 : ℝ) ^ n)
    have hL₁_sum : (L₁.map LowerSemicontinuous.indicator).sum =
        ∑ k : Fin (n * 2 ^ n),
          LowerSemicontinuous.indicator (openSuperlevel g₁ (((k.1 : ℝ) + 1) / (2 : ℝ) ^ n)) := by
      simp [L₁, List.map_map, Function.comp_def, Fin.sum_univ_def]
    have hL₂_sum : (L₂.map LowerSemicontinuous.indicator).sum =
        ∑ k : Fin (n * 2 ^ n),
          LowerSemicontinuous.indicator (openSuperlevel g₂ (((k.1 : ℝ) + 1) / (2 : ℝ) ^ n)) := by
      simp [L₂, List.map_map, Function.comp_def, Fin.sum_univ_def]
    have hhseq_eq : hseq n =
        ((2⁻¹ : NNReal) ^ n) • ((L₁ ++ L₂).map LowerSemicontinuous.indicator).sum := by
      simp only [hseq, approxLSC, ← smul_add, List.map_append, List.sum_append, hL₁_sum, hL₂_sum]
    rw [hhseq_eq, valuationIntegral_smul, (valuationIntegral_list_sum_indicator ν (L₁ ++ L₂)).2]
    simp only [List.map_append, List.sum_append]
    rw [← (valuationIntegral_list_sum_indicator ν L₁).2,
      ← (valuationIntegral_list_sum_indicator ν L₂).2, hL₁_sum, hL₂_sum, smul_add]
    simp only [← valuationIntegral_smul, approxLSC]
  rw [hscott]
  simp_rw [hstep]
  rw [← ENNReal.iSup_add_iSup_of_monotone
    (fun _ _ hab ↦ valuationIntegral_mono ν (approxLSC_mono g₁ hab))
    (fun _ _ hab ↦ valuationIntegral_mono ν (approxLSC_mono g₂ hab)),
    ← valuationIntegral_eq_iSup_approxLSC ν g₁, ← valuationIntegral_eq_iSup_approxLSC ν g₂]

/-- Integral of a finite nonnegative linear combination of open-set indicators
(`RadonArXiv.tex` line 362). -/
theorem valuationIntegral_list_sum_smul_indicator {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) (L : List (NNReal × Opens X)) :
    valuationIntegral ν (L.map fun p ↦ p.1 • LowerSemicontinuous.indicator p.2).sum =
      (L.map fun p ↦ p.1 • ν p.2).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp [valuationIntegral_add, valuationIntegral_smul, valuationIntegral_indicator, ih]

/-- Supremum formula for the valuation integral of any lower semicontinuous function over
simple combinations of open indicators bounded below it (`RadonArXiv.tex` line 367). -/
theorem valuationIntegral_eq_iSup_simple {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) (g : LowerSemicontinuous X) :
    valuationIntegral ν g =
      ⨆ (L : List (NNReal × Opens X))
        (_ : (L.map fun p ↦ p.1 • LowerSemicontinuous.indicator p.2).sum ≤ g),
        (L.map fun p ↦ p.1 • ν p.2).sum := by
  refine le_antisymm ?_ ?_
  · rw [valuationIntegral_eq_iSup_approxLSC ν g]
    refine iSup_le fun n ↦ ?_
    let L : List (NNReal × Opens X) := (List.finRange (n * 2 ^ n)).map fun k ↦
      ((2⁻¹ : NNReal) ^ n, openSuperlevel g (((k.1 : ℝ) + 1) / (2 : ℝ) ^ n))
    have hL_eq : (L.map fun p ↦ p.1 • LowerSemicontinuous.indicator p.2).sum = approxLSC g n := by
      simp only [L, approxLSC, Fin.sum_univ_def]
      rw [List.smul_sum, List.map_map, List.map_map]
      rfl
    have hL_le : (L.map fun p ↦ p.1 • LowerSemicontinuous.indicator p.2).sum ≤ g :=
      hL_eq ▸ approxLSC_le g n
    have hval : valuationIntegral ν (approxLSC g n) = (L.map fun p ↦ p.1 • ν p.2).sum := by
      rw [← hL_eq, valuationIntegral_list_sum_smul_indicator]
    rw [hval]
    exact le_iSup₂ (f := fun (L : List (NNReal × Opens X))
      (_ : (L.map fun p ↦ p.1 • LowerSemicontinuous.indicator p.2).sum ≤ g) ↦
        (L.map fun p ↦ p.1 • ν p.2).sum) L hL_le
  · refine iSup₂_le fun L hL ↦ ?_
    rw [← valuationIntegral_list_sum_smul_indicator ν L]
    exact valuationIntegral_mono ν hL

/-- The canonical linear prevision induced by a continuous valuation $\nu$ via `valuationIntegral`.
-/
@[expose]
noncomputable def continuousValuationPrevision {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) : LinearPrevision X :=
  ⟨{ toFun := valuationIntegral ν
     scottContinuous' := valuationIntegral_scottContinuous ν
     posHom' := valuationIntegral_smul ν },
    valuationIntegral_add ν⟩

/-- Evaluation of `continuousValuationPrevision ν` at a lower semicontinuous function `g`. -/
@[simp]
theorem continuousValuationPrevision_apply {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) (g : LowerSemicontinuous X) :
    (continuousValuationPrevision ν).1 g = valuationIntegral ν g :=
  rfl

end ValuationIntegral

/-! ### 3. Example 5: Extension on Compact Hausdorff Spaces -/

section Example5

private def compactlySupportedToLSC {X : Type*} [TopologicalSpace X]
    (f : C_c(X, ℝ≥0)) : LowerSemicontinuous X :=
  LowerSemicontinuous.ofForallIsOpenIoi (fun x ↦ (f x : ENNReal)) fun r ↦ by
    have heq : {x : X | (r : ENNReal) < (f x : ENNReal)} = f ⁻¹' Set.Ioi r := by
      ext x
      simp
    rw [heq]
    exact isOpen_Ioi.preimage f.continuous

private lemma valuationIntegral_compactlySupported_lt_top {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) (hν : ν.IsBounded) (f : C_c(X, ℝ≥0)) :
    valuationIntegral ν (compactlySupportedToLSC f) < ⊤ := by
  obtain ⟨C, hC⟩ := f.hasCompactSupport.isCompact_range f.continuous |>.bddAbove
  let M : NNReal := max C 0
  have hle : compactlySupportedToLSC f ≤ M • LowerSemicontinuous.indicator ⊤ := by
    intro x
    simp only [compactlySupportedToLSC, LowerSemicontinuous.ofForallIsOpenIoi_apply,
      LowerSemicontinuous.smul_apply, LowerSemicontinuous.indicator_apply, Opens.mem_top,
        ↓reduceIte,
      ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.coe_le_coe]
    exact (hC ⟨x, rfl⟩).trans (le_max_left C 0)
  refine (valuationIntegral_mono ν hle).trans_lt ?_
  rw [valuationIntegral_smul, valuationIntegral_indicator]
  exact ENNReal.nnreal_smul_lt_top hν

private noncomputable def boundedValuationLinearMap {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) (hν : ν.IsBounded) : C_c(X, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0 where
  toFun f := (valuationIntegral ν (compactlySupportedToLSC f)).toNNReal
  map_add' f₁ f₂ := by
    have hadd : compactlySupportedToLSC (f₁ + f₂) =
        compactlySupportedToLSC f₁ + compactlySupportedToLSC f₂ := by
      ext x
      simp [compactlySupportedToLSC]
    rw [hadd, valuationIntegral_add, ENNReal.toNNReal_add
      (valuationIntegral_compactlySupported_lt_top ν hν f₁).ne
      (valuationIntegral_compactlySupported_lt_top ν hν f₂).ne]
  map_smul' c f := by
    have hsmul : compactlySupportedToLSC (c • f) = c • compactlySupportedToLSC f := by
      ext x
      simp [compactlySupportedToLSC, ENNReal.smul_def]
    rw [hsmul, valuationIntegral_smul, ENNReal.smul_def, smul_eq_mul,
      ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
    rfl

/-- **Example 5** (`RadonArXiv.tex` lines 342–345): any bounded continuous valuation on a compact
Hausdorff space extends uniquely to a regular $\tau$-smooth Borel measure. -/
theorem existsUnique_regular_tauSmooth_measure_of_isBounded_compact_t2 {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (ν : ContinuousValuation X) (hν : ν.IsBounded) :
    ∃! μ : Measure X, μ.Regular ∧ IsTauSmooth μ ∧ ∀ U : Opens X, μ U = ν U := by
  let Λ := boundedValuationLinearMap ν hν
  let μ := NNRealRMK.rieszMeasure Λ
  have hμ_reg : μ.Regular := NNRealRMK.rieszMeasure_regular Λ
  have hμ_int : ∀ f : C_c(X, ℝ≥0),
      ∫⁻ x : X, (f x : ENNReal) ∂μ = valuationIntegral ν (compactlySupportedToLSC f) := by
    intro f
    rw [NNRealRMK.lintegral_rieszMeasure Λ f]
    simp [Λ, boundedValuationLinearMap,
      ENNReal.coe_toNNReal (valuationIntegral_compactlySupported_lt_top ν hν f).ne]
  have hμ_eq : ∀ U : Opens X, μ U = ν U := by
    intro U
    refine le_antisymm ?_ ?_
    · rw [U.isOpen.measure_eq_iSup_isCompact μ]
      refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
      obtain ⟨f₀, hf₀_one, _, hf₀_supp, hf₀_icc⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hK U.isOpen hKU
      let f : C_c(X, ℝ≥0) :=
        ⟨⟨fun x ↦ (f₀ x).toNNReal, by fun_prop⟩, HasCompactSupport.of_support_subset_isCompact
          isCompact_univ (Set.subset_univ _)⟩
      have hK_le_f :
          (K : Set X).indicator (fun _ ↦ (1 : ENNReal)) ≤ fun x ↦ (f x : ENNReal) := by
        intro x
        by_cases hx : x ∈ K
        · simp [hx, f, hf₀_one hx]
        · simp [hx]
      have hf_le_U : compactlySupportedToLSC f ≤ LowerSemicontinuous.indicator U := by
        intro x
        simp only [compactlySupportedToLSC, LowerSemicontinuous.ofForallIsOpenIoi_apply,
          LowerSemicontinuous.indicator_apply]
        by_cases hxU : x ∈ U
        · simp only [hxU, ↓reduceIte, f, CompactlySupportedContinuousMap.coe_mk,
            ContinuousMap.coe_mk, ENNReal.coe_le_one_iff]
          exact Real.toNNReal_le_one.mpr (hf₀_icc x).2
        · have hx_supp : x ∉ tsupport f₀ := fun h ↦ hxU (hf₀_supp h)
          have hf0_zero : f₀ x = 0 := image_eq_zero_of_notMem_tsupport hx_supp
          simp [hxU, f, hf0_zero]
      calc
        μ K = ∫⁻ x : X, K.indicator (fun _ ↦ (1 : ENNReal)) x ∂μ :=
            (lintegral_indicator_one hK.measurableSet).symm
        _ ≤ ∫⁻ x : X, (f x : ENNReal) ∂μ := lintegral_mono hK_le_f
        _ = valuationIntegral ν (compactlySupportedToLSC f) := hμ_int f
        _ ≤ valuationIntegral ν (LowerSemicontinuous.indicator U) :=
            valuationIntegral_mono ν hf_le_U
        _ = ν U := valuationIntegral_indicator ν U
    · let d : Set (Opens X) := {V : Opens X | closure (V : Set X) ⊆ U}
      have hd_ne : d.Nonempty := ⟨⊥, by simp [d]⟩
      have hd_dir : DirectedOn (· ≤ ·) d := by
        intro V₁ hV₁ V₂ hV₂
        refine ⟨V₁ ⊔ V₂, ?_, le_sup_left, le_sup_right⟩
        change closure ((V₁ ⊔ V₂ : Opens X) : Set X) ⊆ U
        rw [Opens.coe_sup, closure_union]
        exact Set.union_subset hV₁ hV₂
      have hd_sup : sSup d = U := by
        refine le_antisymm (sSup_le fun V hV ↦ subset_closure.trans hV) fun x hxU ↦ ?_
        obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset U.isOpen hxU
        let V : Opens X := ⟨interior K, isOpen_interior⟩
        have hV_mem : V ∈ d := by
          have hcl : closure (V : Set X) ⊆ K :=
            (IsClosed.closure_subset_iff hK.isClosed).mpr interior_subset
          exact hcl.trans hKU
        exact Opens.mem_sSup.mpr ⟨V, hV_mem, hxK⟩
      conv_lhs => rw [← hd_sup]
      rw [ν.map_sSup_of_directedOn hd_ne hd_dir, sSup_image]
      refine iSup₂_le fun V hVd ↦ ?_
      have hK_cpt : IsCompact (closure (V : Set X)) := isClosed_closure.isCompact
      obtain ⟨f₀, hf₀_one, _, hf₀_supp, hf₀_icc⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hK_cpt U.isOpen hVd
      let f : C_c(X, ℝ≥0) :=
        ⟨⟨fun x ↦ (f₀ x).toNNReal, by fun_prop⟩, HasCompactSupport.of_support_subset_isCompact
          isCompact_univ (Set.subset_univ _)⟩
      have hV_le_f : LowerSemicontinuous.indicator V ≤ compactlySupportedToLSC f := by
        intro x
        simp only [LowerSemicontinuous.indicator_apply, compactlySupportedToLSC,
          LowerSemicontinuous.ofForallIsOpenIoi_apply]
        by_cases hxV : x ∈ V
        · simp [hxV, f, hf₀_one (subset_closure hxV)]
        · simp [hxV]
      have hf_le_U :
          (fun x ↦ (f x : ENNReal)) ≤ (U : Set X).indicator (fun _ ↦ (1 : ENNReal)) := by
        intro x
        by_cases hxU : x ∈ U
        · simp [hxU, f, Real.toNNReal_le_one.mpr (hf₀_icc x).2]
        · have hx_supp : x ∉ tsupport f₀ := fun h ↦ hxU (hf₀_supp h)
          have hf0_zero : f₀ x = 0 := image_eq_zero_of_notMem_tsupport hx_supp
          simp [hxU, f, hf0_zero]
      calc
        ν V = valuationIntegral ν (LowerSemicontinuous.indicator V) :=
            (valuationIntegral_indicator ν V).symm
        _ ≤ valuationIntegral ν (compactlySupportedToLSC f) := valuationIntegral_mono ν hV_le_f
        _ = ∫⁻ x : X, (f x : ENNReal) ∂μ := (hμ_int f).symm
        _ ≤ ∫⁻ x : X, (U : Set X).indicator (fun _ ↦ (1 : ENNReal)) x ∂μ :=
            lintegral_mono hf_le_U
        _ = μ U := lintegral_indicator_one U.isOpen.measurableSet
  refine ⟨μ, ⟨hμ_reg, isTauSmooth_of_eq_continuousValuation hμ_eq, hμ_eq⟩, ?_⟩
  rintro μ' ⟨hμ'_reg, -, hμ'_eq⟩
  exact Measure.OuterRegular.ext_isOpen fun U hU ↦
    (hμ'_eq ⟨U, hU⟩).trans (hμ_eq ⟨U, hU⟩).symm

end Example5

/-! ### 4. Example 6: Extension on Metric Spaces -/

section Example6

private lemma continuousValuation_iSup_le_tsum {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) (U : ℕ → Opens X) :
    ν (⨆ n : ℕ, U n) ≤ ∑' n : ℕ, ν (U n) := by
  let V : ℕ → Opens X := fun N ↦ (Finset.range N).sup U
  have hV_mono : Monotone V := fun _ _ hab ↦ Finset.sup_mono (Finset.range_mono hab)
  have hV_sup : ⨆ N : ℕ, V N = ⨆ n : ℕ, U n := by
    refine le_antisymm (iSup_le fun N ↦ Finset.sup_le fun n _ ↦ le_iSup U n)
      (iSup_le fun n ↦ le_trans (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self n)))
        (le_iSup V (n + 1)))
  have hfin : ∀ N : ℕ, ν (V N) ≤ ∑ n ∈ Finset.range N, ν (U n) := by
    intro N
    induction N with
    | zero => simp [V]
    | succ N ih =>
      have hVsucc : V (N + 1) = V N ⊔ U N := by
        simp only [V, Finset.range_add_one, Finset.sup_insert, sup_comm]
      have hsub : ν (V N ⊔ U N) ≤ ν (V N) + ν (U N) := by
        calc ν (V N ⊔ U N) ≤ ν (V N ⊔ U N) + ν (V N ⊓ U N) := le_self_add
          _ = ν (V N) + ν (U N) := (ν.modular (V N) (U N)).symm
      rw [hVsucc, Finset.sum_range_succ]
      exact hsub.trans (add_le_add ih le_rfl)
  rw [← hV_sup, ν.map_iSup_of_directed hV_mono.directed_le]
  exact iSup_le fun N ↦ (hfin N).trans (sum_le_tsum _)

private noncomputable def valuationOuterMeasure {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) : OuterMeasure X where
  measureOf A := ⨅ (U : Opens X) (_ : A ⊆ (U : Set X)), ν U
  empty := by
    rw [← nonpos_iff_eq_zero]
    exact iInf₂_le_of_le ⊥ (Set.empty_subset _) (by simp)
  mono {A B} hAB := le_iInf₂ fun U hBU ↦ iInf₂_le U (hAB.trans hBU)
  iUnion_nat s _ := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε hsum ↦ ?_
    obtain ⟨δ, hδ_pos, hδ_sum⟩ :=
      ENNReal.exists_pos_sum_of_countable' (ENNReal.coe_pos.mpr hε).ne' ℕ
    have hchoose : ∀ n : ℕ, ∃ U : Opens X, s n ⊆ (U : Set X) ∧
        ν U < (⨅ (V : Opens X) (_ : s n ⊆ (V : Set X)), ν V) + δ n := by
      intro n
      have hfin : (⨅ (V : Opens X) (_ : s n ⊆ (V : Set X)), ν V) < ∞ :=
        lt_of_le_of_lt (le_tsum (f := fun i ↦ ⨅ (V : Opens X) (_ : s i ⊆ (V : Set X)), ν V) n) hsum
      have hlt :
          (⨅ (V : Opens X) (_ : s n ⊆ (V : Set X)), ν V) <
            (⨅ (V : Opens X) (_ : s n ⊆ (V : Set X)), ν V) + δ n :=
        ENNReal.lt_add_right hfin.ne (hδ_pos n).ne'
      simpa only [iInf_lt_iff, exists_prop] using hlt
    choose U hsU hU using hchoose
    have hUnion : (⋃ n : ℕ, s n) ⊆ ((⨆ n : ℕ, U n : Opens X) : Set X) := by
      rw [Opens.coe_iSup]
      exact Set.iUnion_mono hsU
    calc
      ⨅ (V : Opens X) (_ : (⋃ n : ℕ, s n) ⊆ (V : Set X)), ν V
          ≤ ν (⨆ n : ℕ, U n) := iInf₂_le (⨆ n : ℕ, U n) hUnion
      _ ≤ ∑' n : ℕ, ν (U n) := continuousValuation_iSup_le_tsum ν U
      _ ≤ ∑' n : ℕ, ((⨅ (V : Opens X) (_ : s n ⊆ (V : Set X)), ν V) + δ n) :=
          tsum_le_tsum fun n ↦ (hU n).le
      _ = (∑' n : ℕ, ⨅ (V : Opens X) (_ : s n ⊆ (V : Set X)), ν V) + ∑' n : ℕ, δ n := tsum_add
      _ ≤ (∑' n : ℕ, ⨅ (V : Opens X) (_ : s n ⊆ (V : Set X)), ν V) + ε :=
          add_le_add le_rfl hδ_sum.le

private lemma valuationOuterMeasure_opens {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) (U : Opens X) :
    valuationOuterMeasure ν (U : Set X) = ν U := by
  change (⨅ (V : Opens X) (_ : (U : Set X) ⊆ (V : Set X)), ν V) = ν U
  exact le_antisymm (iInf₂_le U Subset.rfl) (le_iInf₂ fun V hUV ↦ ν.mono hUV)

private lemma valuationOuterMeasure_isMetric {X : Type*} [MetricSpace X]
    (ν : ContinuousValuation X) : (valuationOuterMeasure ν).IsMetric := by
  intro s t ⟨r, hr0, hr⟩
  refine le_antisymm (measure_union_le s t) ?_
  obtain ⟨d, hd0, hdr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (pos_iff_ne_zero.mpr hr0)
  have hd_pos : (0 : ℝ) < d := ENNReal.coe_pos.mp hd0
  let δ : ℝ := (d : ℝ) / 2
  have hδ_pos : 0 < δ := half_pos hd_pos
  let U₀ : Opens X := ⟨⋃ x ∈ s, Metric.ball x δ, isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball⟩
  let V₀ : Opens X := ⟨⋃ y ∈ t, Metric.ball y δ, isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball⟩
  have hdisj : U₀ ⊓ V₀ = ⊥ := by
    rw [Opens.ext_iff]
    ext z
    simp only [Opens.coe_inf, Set.mem_inter_iff, Opens.coe_mk, Set.mem_iUnion, exists_prop,
      Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and, U₀, V₀]
    rintro ⟨x, hxs, hzx⟩ ⟨y, hyt, hzy⟩
    have hxy_dist : dist x y < d := by
      calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
        _ = dist z x + dist z y := by rw [dist_comm x z]
        _ < δ + δ := add_lt_add hzx hzy
        _ = d := add_halves (d : ℝ)
    have hxy_edist : edist x y < r := by
      rw [edist_dist]
      have hlt : ENNReal.ofReal (dist x y) < (d : ENNReal) := by
        simpa [ENNReal.ofReal_coe_nnreal] using (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr hxy_dist
      exact hlt.trans hdr
    exact absurd (hr x hxs y hyt) (not_le.mpr hxy_edist)
  change valuationOuterMeasure ν s + valuationOuterMeasure ν t ≤
    ⨅ (W : Opens X) (_ : s ∪ t ⊆ (W : Set X)), ν W
  refine le_iInf₂ fun W hsWt ↦ ?_
  let U : Opens X := U₀ ⊓ W
  let V : Opens X := V₀ ⊓ W
  have hsU : s ⊆ (U : Set X) := fun x hx ↦
    ⟨Set.mem_biUnion hx (Metric.mem_ball_self hδ_pos), hsWt (Or.inl hx)⟩
  have htV : t ⊆ (V : Set X) := fun y hy ↦
    ⟨Set.mem_biUnion hy (Metric.mem_ball_self hδ_pos), hsWt (Or.inr hy)⟩
  have hUV_bot : U ⊓ V = ⊥ := by
    rw [Opens.ext_iff]
    ext z
    simp only [U, V, Opens.coe_inf, Set.mem_inter_iff, Opens.coe_bot, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨hzU₀, _⟩, ⟨hzV₀, _⟩⟩
    have hz : z ∈ (U₀ ⊓ V₀ : Opens X) := ⟨hzU₀, hzV₀⟩
    rw [hdisj] at hz
    exact hz
  have hUV_le_W : U ⊔ V ≤ W := sup_le inf_le_right inf_le_right
  have hs_le : valuationOuterMeasure ν s ≤ ν U := by
    change (⨅ (W' : Opens X) (_ : s ⊆ (W' : Set X)), ν W') ≤ ν U
    exact iInf₂_le U hsU
  have ht_le : valuationOuterMeasure ν t ≤ ν V := by
    change (⨅ (W' : Opens X) (_ : t ⊆ (W' : Set X)), ν W') ≤ ν V
    exact iInf₂_le V htV
  calc
    valuationOuterMeasure ν s + valuationOuterMeasure ν t ≤ ν U + ν V := add_le_add hs_le ht_le
    _ = ν (U ⊔ V) + ν (U ⊓ V) := ν.modular U V
    _ = ν (U ⊔ V) := by rw [hUV_bot, ν.map_bot, add_zero]
    _ ≤ ν W := ν.mono hUV_le_W

private lemma innerRegularWRT_isClosed_isOpen_of_metric {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (μ : Measure X) :
    Measure.InnerRegularWRT μ IsClosed IsOpen := by
  intro U hU r hr
  by_cases hUc : Uᶜ = ∅
  · have hU_univ : U = Set.univ := compl_empty_iff.mp hUc
    subst hU_univ
    exact ⟨Set.univ, Subset.rfl, isClosed_univ, hr⟩
  · have hUc_ne : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hUc
    let F : ℕ → Set X := fun n ↦ {x : X | ((n : ℝ) + 1)⁻¹ ≤ Metric.infDist x Uᶜ}
    have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦
      isClosed_Ici.preimage (Metric.continuous_infDist_pt Uᶜ)
    have hF_sub : ∀ n : ℕ, F n ⊆ U := by
      intro n x hx
      by_contra hnx
      have hzero : Metric.infDist x Uᶜ = 0 :=
        Metric.infDist_zero_of_mem_closure (subset_closure hnx)
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith [show ((n : ℝ) + 1)⁻¹ ≤ 0 from hzero ▸ hx]
    have hF_mono : Monotone F := fun m n hmn x hx ↦
      le_trans (inv_anti₀ (by positivity)
        (show ((m : ℝ) + 1) ≤ (n : ℝ) + 1 from by exact_mod_cast Nat.succ_le_succ hmn)) hx
    have hF_union : ⋃ n : ℕ, F n = U := by
      refine Subset.antisymm (Set.iUnion_subset hF_sub) fun x hx ↦ ?_
      have hpos : 0 < Metric.infDist x Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp (by simpa using hx)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      simpa only [F, Set.mem_ofPred_eq, one_div] using hn.le
    have hmeas : μ U = ⨆ n : ℕ, μ (F n) := by
      rw [← hF_mono.measure_iUnion, hF_union]
    rw [hmeas] at hr
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hr
    exact ⟨F n, hF_sub n, hF_closed n, hn⟩

/-- **Example 6** (`RadonArXiv.tex` lines 347–350): any locally finite continuous valuation on a
metric space extends uniquely to a weakly regular, locally finite, $\tau$-smooth Borel measure. -/
theorem existsUnique_weaklyRegular_tauSmooth_measure_of_isLocallyFinite_metric {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : ContinuousValuation X) (hν : ν.IsLocallyFinite) :
    ∃! μ : Measure X,
      μ.WeaklyRegular ∧ IsLocallyFiniteMeasure μ ∧ IsTauSmooth μ ∧ ∀ U : Opens X, μ U = ν U := by
  let c := valuationOuterMeasure ν
  have hc_metric : c.IsMetric := valuationOuterMeasure_isMetric ν
  have hle : ‹MeasurableSpace X› ≤ c.caratheodory := by
    rw [BorelSpace.measurable_eq (α := X)]
    exact hc_metric.borel_le_caratheodory
  let μ : Measure X := c.toMeasure hle
  have hμ_eq : ∀ U : Opens X, μ U = ν U := fun U ↦ by
    rw [MeasureTheory.toMeasure_apply c hle U.isOpen.measurableSet]
    exact valuationOuterMeasure_opens ν U
  have hμ_outer : μ.OuterRegular := by
    refine ⟨fun A hA r hr ↦ ?_⟩
    rw [MeasureTheory.toMeasure_apply c hle hA] at hr
    change (⨅ (U : Opens X) (_ : A ⊆ (U : Set X)), ν U) < r at hr
    simp only [iInf_lt_iff, exists_prop] at hr
    obtain ⟨U, hAU, hνU⟩ := hr
    exact ⟨U, hAU, U.isOpen, (hμ_eq U).symm ▸ hνU⟩
  have hμ_weak : μ.WeaklyRegular :=
    { outerRegular := hμ_outer.outerRegular
      innerRegular := innerRegularWRT_isClosed_isOpen_of_metric μ }
  have hμ_locfin : IsLocallyFiniteMeasure μ := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨U, hxU, hνU⟩ := hν x
    exact ⟨U, U.isOpen.mem_nhds hxU, (hμ_eq U).symm ▸ hνU⟩
  refine ⟨μ, ⟨hμ_weak, hμ_locfin, isTauSmooth_of_eq_continuousValuation hμ_eq, hμ_eq⟩, ?_⟩
  rintro μ' ⟨hμ'_weak, -, -, hμ'_eq⟩
  exact Measure.OuterRegular.ext_isOpen fun U hU ↦
    (hμ'_eq ⟨U, hU⟩).trans (hμ_eq ⟨U, hU⟩).symm

private lemma innerRegularWRT_isCompact_isOpen_of_isTauSmooth {X : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsTauSmooth μ) :
    Measure.InnerRegularWRT μ IsCompact IsOpen := by
  intro U hU r hr
  let U₀ : Opens X := ⟨U, hU⟩
  let d : Set (Opens X) := {V : Opens X | IsCompact (closure (V : Set X)) ∧ closure (V : Set X) ⊆ U}
  have hd_ne : d.Nonempty := ⟨⊥, by simp [d]⟩
  have hd_dir : DirectedOn (· ≤ ·) d := by
    intro V₁ ⟨hK₁, hsub₁⟩ V₂ ⟨hK₂, hsub₂⟩
    refine ⟨V₁ ⊔ V₂, ⟨?_, ?_⟩, le_sup_left, le_sup_right⟩
    · rw [Opens.coe_sup, closure_union]
      exact hK₁.union hK₂
    · rw [Opens.coe_sup, closure_union]
      exact Set.union_subset hsub₁ hsub₂
  have hd_sup : sSup d = U₀ := by
    refine le_antisymm (sSup_le fun V ⟨_, hV⟩ ↦ subset_closure.trans hV) fun x hxU ↦ ?_
    obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU hxU
    let V : Opens X := ⟨interior K, isOpen_interior⟩
    have hcl_sub : closure (V : Set X) ⊆ K :=
      (IsClosed.closure_subset_iff hK.isClosed).mpr interior_subset
    have hV_mem : V ∈ d :=
      ⟨hK.of_isClosed_subset isClosed_closure hcl_sub, hcl_sub.trans hKU⟩
    exact Opens.mem_sSup.mpr ⟨V, hV_mem, hxK⟩
  have hμU : μ U = ⨆ V ∈ d, μ V := by
    have h := hμ hd_ne hd_dir
    rw [hd_sup] at h
    exact h
  rw [hμU] at hr
  simp only [lt_iSup_iff, exists_prop] at hr
  obtain ⟨V, hVd, hV_lt⟩ := hr
  exact ⟨closure (V : Set X), hVd.2, hVd.1, hV_lt.trans_le (μ.mono subset_closure)⟩

/-- **Example 6 (locally compact case)** (`RadonArXiv.tex` lines 347–350): on a locally compact
metric space, any locally finite continuous valuation extends uniquely to a regular $\tau$-smooth
Borel measure. -/
theorem existsUnique_regular_tauSmooth_measure_of_isLocallyFinite_metric_locallyCompact
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : ContinuousValuation X) (hν : ν.IsLocallyFinite) :
    ∃! μ : Measure X, μ.Regular ∧ IsTauSmooth μ ∧ ∀ U : Opens X, μ U = ν U := by
  obtain ⟨μ, ⟨hμ_weak, hμ_locfin, hμ_tau, hμ_eq⟩, _⟩ :=
    existsUnique_weaklyRegular_tauSmooth_measure_of_isLocallyFinite_metric ν hν
  have hμ_reg : μ.Regular :=
    { toIsFiniteMeasureOnCompacts := inferInstance
      outerRegular := hμ_weak.outerRegular
      innerRegular := innerRegularWRT_isCompact_isOpen_of_isTauSmooth hμ_tau }
  refine ⟨μ, ⟨hμ_reg, hμ_tau, hμ_eq⟩, ?_⟩
  rintro μ' ⟨hμ'_reg, -, hμ'_eq⟩
  exact Measure.OuterRegular.ext_isOpen fun U hU ↦
    (hμ'_eq ⟨U, hU⟩).trans (hμ_eq ⟨U, hU⟩).symm

end Example6

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for Example 5 on `Bool`: the bounded Dirac valuation at `true` extends
uniquely to `Measure.dirac true`, which is regular, $\tau$-smooth, and nontrivial. -/
theorem witness_example5_bool :
    ∃ (ν : ContinuousValuation Bool) (μ : Measure Bool),
      ν.IsBounded ∧
      (∃! m : Measure Bool, m.Regular ∧ IsTauSmooth m ∧ ∀ U : Opens Bool, m U = ν U) ∧
      μ.Regular ∧ IsTauSmooth μ ∧ (∀ U : Opens Bool, μ U = ν U) ∧
      μ {true} = 1 ∧ μ {false} = 0 := by
  let ν : ContinuousValuation Bool := ContinuousValuation.dirac true
  have hν_bdd : ν.IsBounded := ContinuousValuation.isBounded_dirac true
  have huniq := existsUnique_regular_tauSmooth_measure_of_isBounded_compact_t2 ν hν_bdd
  obtain ⟨μ, ⟨hμ_reg, hμ_tau, hμ_eq⟩, hμ_uniq⟩ := huniq
  have hdirac_eq : ∀ U : Opens Bool, Measure.dirac true (U : Set Bool) = ν U := by
    intro U
    by_cases ht : true ∈ U
    · simp [ν, ht]
    · simp [ν, ht]
  have hdirac_tau : IsTauSmooth (Measure.dirac true) :=
    isTauSmooth_of_eq_continuousValuation hdirac_eq
  have hdirac_reg : (Measure.dirac (true : Bool)).Regular := inferInstance
  have hμ_is_dirac : μ = Measure.dirac true :=
    (hμ_uniq (Measure.dirac true) ⟨hdirac_reg, hdirac_tau, hdirac_eq⟩).symm
  refine ⟨ν, μ, hν_bdd, ⟨μ, ⟨hμ_reg, hμ_tau, hμ_eq⟩, hμ_uniq⟩, hμ_reg, hμ_tau, hμ_eq, ?_, ?_⟩
  · simp [hμ_is_dirac]
  · simp [hμ_is_dirac]

/-- Non-vacuity witness for Example 6 on `ℝ`: `ContinuousValuation.dirac 0` is locally finite and
extends uniquely to `Measure.dirac 0`, which is regular, weakly regular, locally finite, and
$\tau$-smooth. -/
theorem witness_example6_real :
    ∃ (ν : ContinuousValuation ℝ) (μ : Measure ℝ),
      ν.IsLocallyFinite ∧
      (∃! m : Measure ℝ,
        m.WeaklyRegular ∧ IsLocallyFiniteMeasure m ∧ IsTauSmooth m ∧ ∀ U : Opens ℝ, m U = ν U) ∧
      (∃! m : Measure ℝ, m.Regular ∧ IsTauSmooth m ∧ ∀ U : Opens ℝ, m U = ν U) ∧
      μ.Regular ∧ μ.WeaklyRegular ∧ IsLocallyFiniteMeasure μ ∧ IsTauSmooth μ ∧
      (∀ U : Opens ℝ, μ U = ν U) ∧ μ {0} = 1 ∧ μ (Set.Ioo (1 : ℝ) 2) = 0 := by
  let ν : ContinuousValuation ℝ := ContinuousValuation.dirac (0 : ℝ)
  have hν_lf : ν.IsLocallyFinite := ContinuousValuation.isLocallyFinite_dirac 0
  have huniq_w := existsUnique_weaklyRegular_tauSmooth_measure_of_isLocallyFinite_metric ν hν_lf
  have huniq_r :=
    existsUnique_regular_tauSmooth_measure_of_isLocallyFinite_metric_locallyCompact ν hν_lf
  obtain ⟨μ, ⟨hμ_weak, hμ_lf, hμ_tau, hμ_eq⟩, hμ_uniq_w⟩ := huniq_w
  obtain ⟨μr, ⟨hμr_reg, hμr_tau, hμr_eq⟩, hμr_uniq⟩ := huniq_r
  have hdirac_eq : ∀ U : Opens ℝ, Measure.dirac (0 : ℝ) (U : Set ℝ) = ν U := by
    intro U
    by_cases h0 : (0 : ℝ) ∈ U
    · simp [ν, h0]
    · simp [ν, h0]
  have hdirac_tau : IsTauSmooth (Measure.dirac (0 : ℝ)) :=
    isTauSmooth_of_eq_continuousValuation hdirac_eq
  have hdirac_reg : (Measure.dirac (0 : ℝ)).Regular := inferInstance
  have hdirac_weak : (Measure.dirac (0 : ℝ)).WeaklyRegular := inferInstance
  have hdirac_lf : IsLocallyFiniteMeasure (Measure.dirac (0 : ℝ)) := inferInstance
  have hμ_is_dirac : μ = Measure.dirac (0 : ℝ) :=
    (hμ_uniq_w (Measure.dirac 0) ⟨hdirac_weak, hdirac_lf, hdirac_tau, hdirac_eq⟩).symm
  have hμr_is_dirac : μr = Measure.dirac (0 : ℝ) :=
    (hμr_uniq (Measure.dirac 0) ⟨hdirac_reg, hdirac_tau, hdirac_eq⟩).symm
  refine ⟨ν, μ, hν_lf, ⟨μ, ⟨hμ_weak, hμ_lf, hμ_tau, hμ_eq⟩, hμ_uniq_w⟩,
    ⟨μr, ⟨hμr_reg, hμr_tau, hμr_eq⟩, hμr_uniq⟩, ?_, hμ_weak, hμ_lf, hμ_tau, hμ_eq, ?_, ?_⟩
  · rw [hμ_is_dirac]
    exact hdirac_reg
  · simp [hμ_is_dirac]
  · simp [hμ_is_dirac]

end Witnesses

end Papers.arxiv_2601_09308

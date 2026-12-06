module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trajan Murphy, "Karhunen Loève Expansions
   of Hilbert Space-Valued Random Elements", arXiv:2604.12042 (v1),
   https://arxiv.org/abs/2604.12042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.PettisDunford
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Mathlib.MeasureTheory.Measure.Tight

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.SetTheory.Ordinal.Basic
import Papers.arxiv_2604_12042.BorelMeasurability
import TauCeti.MeasureTheory.Constructions.Polish.Perfect
import TauCeti.MeasureTheory.Function.Lusin

/-!
# Tight Borel Measures and Essential Separable Valuedness

Formalizes the second half of Section 2.5 (`H-valued_functions/Borel-measurable_functions.tex`) of
Trajan Murphy's *Karhunen Loève Expansions of Hilbert Space-Valued Random Elements*
(`arXiv:2604.12042v1`) under standard Lean axioms: tight Borel measures, Ulam's $\omega_1$-matrix
theorem for finite measures on separable metric spaces under the Continuum Hypothesis, and the
unconditional proof under standard Lean axioms that Borel measurable maps on metric spaces with
tight finite Borel measures are almost everywhere separably valued.

## Main declarations

- `Papers.arxiv_2604_12042.IsTightBorelMeasure`,
  `Papers.arxiv_2604_12042.isTightBorelMeasure_iff_isTightMeasureSet`: tight Borel measures on
  metric spaces and equivalence with `MeasureTheory.IsTightMeasureSet {P}`.
- `Papers.arxiv_2604_12042.isAESeparablyValued_of_separable_of_ch`: Ulam's $\omega_1$-matrix
  theorem establishing essential separable valuedness for finite measures on arbitrary measurable
  spaces over separable metric spaces under `Cardinal.ContinuumHypothesis`.
- `Papers.arxiv_2604_12042.isAESeparablyValued_of_compactSpace`: unconditional proof under
  standard Lean axioms of essential separable valuedness on compact metric Borel spaces with finite
  measures.
- `Papers.arxiv_2604_12042.isAESeparablyValued_of_isTightMeasure`,
  `Papers.arxiv_2604_12042.isAESeparablyValued_of_isTightMeasureSet`: unconditional proof under
  standard Lean axioms that every Borel measurable map out of a metric space with a tight finite
  Borel measure is almost everywhere separably valued (via Lusin's theorem, Alexandrov–Hausdorff
  perfect sets, and separable measure approximation, avoiding `Cardinal.ContinuumHypothesis`).

## Source correspondence

- `H-valued_functions/Borel-measurable_functions.tex`:
  - Lemma 2.2 (lines 71–73; finite-measure form under CH without requiring `BorelSpace Ω`):
    `isAESeparablyValued_of_separable_of_ch`
  - Definition 2.6 (Tight Measure, lines 90–91): `IsTightBorelMeasure`,
    `isTightBorelMeasure_iff_isTightMeasureSet`
  - Proposition 2.2 (tight Borel measure implies ESV, lines 93–95):
    `isAESeparablyValued_of_compactSpace`, `isAESeparablyValued_of_isTightMeasure`,
    `isAESeparablyValued_of_isTightMeasureSet`

## Formalization notes

None for Proposition 2.2 itself: although the source proof invokes Lemma 2.2 on the
$\sigma$-compact union $K_\infty = \bigcup_n K_n$ (writing $1 / n$ for $n \in \mathbb{N}$, i.e.
$1 / (n + 1)$), whose Borel-cardinality proof uses `Cardinal.ContinuumHypothesis`, Proposition 2.2
holds unconditionally under standard Lean axioms (`isAESeparablyValued_of_isTightMeasure`) without
assuming `Cardinal.ContinuumHypothesis`, while Ulam's $\omega_1$-matrix theorem
(`isAESeparablyValued_of_separable_of_ch`) covers general separable metric domains under CH.
-/

public section

open Filter MeasureTheory TopologicalSpace
open scoped Cardinal ENNReal MeasureTheory Topology

namespace Papers.arxiv_2604_12042

section TightMeasures

/-- A Borel measure `P` on a metric space `Ω` is tight if for every `ε > 0`, there exists a
measurable compact set `K` such that `P Kᶜ < ENNReal.ofReal ε`. -/
def IsTightBorelMeasure {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] (P : Measure Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set Ω, IsCompact K ∧ MeasurableSet K ∧ P Kᶜ < ENNReal.ofReal ε

/-- Definitional equality for `IsTightBorelMeasure`. -/
theorem isTightBorelMeasure_def {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] (P : Measure Ω) :
    IsTightBorelMeasure P =
      (∀ ε : ℝ, 0 < ε → ∃ K : Set Ω, IsCompact K ∧ MeasurableSet K ∧ P Kᶜ < ENNReal.ofReal ε) := by
  rfl

/-- Characterization of `IsTightBorelMeasure`. -/
@[simp, grind =]
theorem isTightBorelMeasure_iff {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] {P : Measure Ω} :
    IsTightBorelMeasure P ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : Set Ω, IsCompact K ∧ MeasurableSet K ∧ P Kᶜ < ENNReal.ofReal ε := by
  rfl

/-- On a metric Borel space, `IsTightBorelMeasure P` is equivalent to
`MeasureTheory.IsTightMeasureSet {P}`. -/
theorem isTightBorelMeasure_iff_isTightMeasureSet {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {P : Measure Ω} :
    IsTightBorelMeasure P ↔ IsTightMeasureSet {P} := by
  rw [isTightBorelMeasure_iff, isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  constructor
  · intro hP ε hε
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨∅, isCompact_empty, by simp⟩
    · have hr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      obtain ⟨K, hKc, -, hKP⟩ := hP ε.toReal hr
      refine ⟨K, hKc, fun μ hμ ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp hμ]
      exact (hKP.le).trans_eq (ENNReal.ofReal_toReal htop)
  · intro hP ε hε
    have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
    obtain ⟨K, hKc, hKP⟩ := hP (ENNReal.ofReal (ε / 2)) hε2
    refine ⟨K, hKc, hKc.isClosed.measurableSet, ?_⟩
    have hlt : ENNReal.ofReal (ε / 2) < ENNReal.ofReal ε :=
      (ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)
    exact (hKP P (Set.mem_singleton P)).trans_lt hlt

end TightMeasures

section UnconditionalTight

private lemma ennreal_eq_zero_of_forall_pos_gt {x : ℝ≥0∞}
    (h : ∀ r : ℝ≥0∞, 0 < r → x < r) : x = 0 := by
  by_contra hx
  exact (h x (pos_iff_ne_zero.mpr hx)).false

private def wellOrderBall {M : Type*} [MetricSpace M] (k m : ℕ) (x : M) : Set M :=
  interior {w : M | dist w x ≤ (2⁻¹ : ℝ) ^ k - (2⁻¹ : ℝ) ^ m ∧
    ∀ y : M, WellOrderingRel y x → (2⁻¹ : ℝ) ^ k - (2⁻¹ : ℝ) ^ (m + 1) ≤ dist w y}

private lemma isOpen_wellOrderBall {M : Type*} [MetricSpace M] (k m : ℕ) (x : M) :
    IsOpen (wellOrderBall k m x) :=
  isOpen_interior

private lemma wellOrderBall_subset_closedBall {M : Type*} [MetricSpace M] (k m : ℕ) (x : M) :
    wellOrderBall k m x ⊆ Metric.closedBall x ((2⁻¹ : ℝ) ^ k) := by
  intro w hw
  have h1 := (interior_subset hw).1
  have hm : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ m := by positivity
  rw [Metric.mem_closedBall]
  linarith

private lemma disjoint_wellOrderBall {M : Type*} [MetricSpace M] (k m : ℕ) :
    Pairwise (Function.onFun Disjoint (wellOrderBall (M := M) k m)) := by
  intro x y hxy
  rw [Function.onFun, Set.disjoint_left]
  intro w hwx hwy
  have h1 := interior_subset hwx
  have h2 := interior_subset hwy
  have hpow : (2⁻¹ : ℝ) ^ (m + 1) < (2⁻¹ : ℝ) ^ m :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self m)
  rcases trichotomous_of WellOrderingRel x y with hlt | rfl | hgt
  · have ha := h2.2 x hlt
    have hb := h1.1
    linarith
  · exact hxy rfl
  · have ha := h1.2 y hgt
    have hb := h2.1
    linarith

private lemma mem_iUnion_wellOrderBall {M : Type*} [MetricSpace M] (k : ℕ) (w₀ : M) :
    ∃ m : ℕ, k < m ∧ ∃ x : M, w₀ ∈ wellOrderBall k m x := by
  let S : Set M := {z : M | dist w₀ z < (2⁻¹ : ℝ) ^ k}
  have hSne : S.Nonempty := ⟨w₀, by simp only [S, Set.mem_ofPred_eq, dist_self]; positivity⟩
  let x : M := WellOrderingRel.isWellOrder.wf.min S hSne
  have hxS : x ∈ S := WellOrderingRel.isWellOrder.wf.min_mem S hSne
  have hmin : ∀ y : M, WellOrderingRel y x → (2⁻¹ : ℝ) ^ k ≤ dist w₀ y := by
    intro y hy
    by_contra hlt
    push Not at hlt
    exact WellOrderingRel.isWellOrder.wf.not_lt_min S hlt hy
  have hη : 0 < (2⁻¹ : ℝ) ^ k - dist w₀ x := sub_pos.mpr hxS
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (half_pos hη) (show (2⁻¹ : ℝ) < 1 by norm_num)
  let m : ℕ := m₀ + k + 1
  have hkm : k < m := by omega
  have hm_lt : (2⁻¹ : ℝ) ^ m < ((2⁻¹ : ℝ) ^ k - dist w₀ x) / 2 := by
    calc (2⁻¹ : ℝ) ^ m
        ≤ (2⁻¹ : ℝ) ^ m₀ :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      _ < ((2⁻¹ : ℝ) ^ k - dist w₀ x) / 2 := hm₀
  let δ : ℝ := (2⁻¹ : ℝ) ^ (m + 1)
  have hδ : 0 < δ := by positivity
  refine ⟨m, hkm, x, mem_interior.mpr ⟨Metric.ball w₀ δ, fun w hw ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self hδ⟩⟩
  have hw_dist : dist w w₀ < δ := Metric.mem_ball.mp hw
  refine ⟨?_, fun y hy ↦ ?_⟩
  · have htri : dist w x ≤ dist w w₀ + dist w₀ x := dist_triangle w w₀ x
    have hδm : δ + (2⁻¹ : ℝ) ^ m < (2⁻¹ : ℝ) ^ k - dist w₀ x := by
      have hhalf : δ = (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ m := by simp [δ, pow_succ']
      linarith
    linarith
  · have hy_dist : (2⁻¹ : ℝ) ^ k ≤ dist w₀ y := hmin y hy
    have htri : dist w₀ y ≤ dist w₀ w + dist w y := dist_triangle w₀ w y
    dsimp only [δ] at hw_dist
    rw [dist_comm w₀ w] at htri
    linarith

private lemma countable_measure_pos_wellOrderBall {K M : Type*} [MeasurableSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [MetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {f : K → M} (hf : Measurable f) (k m : ℕ) :
    {x : M | 0 < μ (f ⁻¹' wellOrderBall k m x)}.Countable :=
  Measure.countable_meas_pos_of_disjoint_iUnion
    (fun x ↦ hf (isOpen_wellOrderBall k m x).measurableSet)
    ((disjoint_wellOrderBall k m).mono fun _ _ h ↦ h.preimage f)

private lemma isAESeparablyValued_of_forall_wellOrderBall_null {Ω M : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    [MetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {v : Ω → M} (hv : Measurable v)
    (hnull : ∀ k m : ℕ,
      P (v ⁻¹' ⋃ x ∈ {x : M | P (v ⁻¹' wellOrderBall k m x) = 0}, wellOrderBall k m x) = 0) :
    IsAESeparablyValued v P := by
  let A (k m : ℕ) : Set M := {x : M | 0 < P (v ⁻¹' wellOrderBall k m x)}
  let D : Set M := ⋃ (k : ℕ) (m : ℕ), A k m
  have hD_cnt : D.Countable := Set.countable_iUnion fun k ↦ Set.countable_iUnion fun m ↦
    countable_measure_pos_wellOrderBall P hv k m
  let N : Set Ω := ⋃ (k : ℕ) (m : ℕ) (_ : k < m),
    v ⁻¹' ⋃ x ∈ {x : M | P (v ⁻¹' wellOrderBall k m x) = 0}, wellOrderBall k m x
  have hN_null : P N = 0 := by
    refine measure_iUnion_null fun k ↦ measure_iUnion_null fun m ↦ measure_iUnion_null fun _ ↦ ?_
    exact hnull k m
  refine ⟨closure D, ⟨D, hD_cnt, subset_rfl⟩, ?_⟩
  refine measure_mono_null (fun ω (hωD : v ω ∉ closure D) ↦ ?_) hN_null
  by_contra hω
  apply hωD
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (2⁻¹ : ℝ) < 1 by norm_num)
  obtain ⟨m, hkm, x, hfx⟩ := mem_iUnion_wellOrderBall k (v ω)
  have hxA : x ∈ A k m := by
    by_contra hxR
    have hx0 : P (v ⁻¹' wellOrderBall k m x) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hxR)
    exact hω (Set.mem_iUnion₂.mpr ⟨k, m,
      Set.mem_iUnion.mpr ⟨hkm, Set.mem_iUnion₂.mpr ⟨x, hx0, hfx⟩⟩⟩)
  refine ⟨x, Set.mem_iUnion₂.mpr ⟨k, m, hxA⟩, ?_⟩
  have hdist : dist (v ω) x ≤ (2⁻¹ : ℝ) ^ k :=
    Metric.mem_closedBall.mp (wellOrderBall_subset_closedBall k m x hfx)
  exact hdist.trans_lt hk

private lemma ofReal_one_div_nat_add_one_eq (n : ℕ) :
    ENNReal.ofReal (1 / ((n : ℝ) + 1)) = ((n : ℝ≥0∞) + 1)⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
    ENNReal.ofReal_one]

private lemma mk_le_continuum_of_separable_metric.{u} (Ω : Type u)
    [MetricSpace Ω] [SeparableSpace Ω] :
    Cardinal.mk Ω ≤ Cardinal.continuum.{u} := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense Ω
  have : Countable ↥D := hD_cnt.to_subtype
  let φ : Ω → (↥D → ULift.{u} ℝ) := fun ω d ↦ ULift.up (dist ω d.1)
  have hφ_inj : Function.Injective φ := by
    intro ω₁ ω₂ hφ
    refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨d, hd1, hdD⟩ := Metric.dense_iff.mp hD_dense ω₁ (ε / 2) (half_pos hε)
    have hd1_lt : dist ω₁ d < ε / 2 := Metric.mem_ball'.mp hd1
    have hd_eq : dist ω₁ d = dist ω₂ d := congrArg ULift.down (congr_fun hφ ⟨d, hdD⟩)
    calc dist ω₁ ω₂
        ≤ dist ω₁ d + dist d ω₂ := dist_triangle _ _ _
      _ = dist ω₁ d + dist ω₂ d := by rw [dist_comm d]
      _ = dist ω₁ d + dist ω₁ d := by rw [← hd_eq]
      _ ≤ ε / 2 + ε / 2 := add_le_add hd1_lt.le hd1_lt.le
      _ = ε := add_halves ε
  have hD_le : Cardinal.mk ↥D ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hR : Cardinal.mk (ULift.{u} ℝ) = Cardinal.continuum.{u} := by
    simp [Cardinal.mk_real]
  calc Cardinal.mk Ω
      ≤ Cardinal.mk (↥D → ULift.{u} ℝ) := Cardinal.mk_le_of_injective hφ_inj
    _ = Cardinal.continuum.{u} ^ Cardinal.mk ↥D := by simp [hR]
    _ ≤ Cardinal.continuum.{u} ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_left (Cardinal.continuum_pos.ne') hD_le
    _ = (2 ^ Cardinal.aleph0) ^ Cardinal.aleph0 := by rw [← Cardinal.two_power_aleph0]
    _ = 2 ^ (Cardinal.aleph0 * Cardinal.aleph0) := Cardinal.power_mul.symm
    _ = 2 ^ Cardinal.aleph0 := by rw [Cardinal.aleph0_mul_aleph0]
    _ = Cardinal.continuum.{u} := Cardinal.two_power_aleph0

private lemma measure_biUnion_wellOrderBall_eq_zero_of_separable_of_ch.{u₁, u₂}
    {Ω : Type u₁} {M : Type u₂} [MetricSpace Ω] [SeparableSpace Ω] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (hCH : Cardinal.ContinuumHypothesis)
    [MetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {v : Ω → M} (hv : Measurable v) (k m : ℕ) :
    P (v ⁻¹' ⋃ x ∈ {x : M | P (v ⁻¹' wellOrderBall k m x) = 0}, wellOrderBall k m x) = 0 := by
  let R' : Set M := {x : M | P (v ⁻¹' wellOrderBall k m x) = 0}
  let B : Set Ω := v ⁻¹' ⋃ x ∈ R', wellOrderBall k m x
  change P B = 0
  have hmemB : ∀ ω : ↥B, ∃ x : ↥R', v ω.1 ∈ wellOrderBall k m x.1 := by
    rintro ⟨ω, hω⟩
    simp only [B, Set.mem_preimage, Set.mem_iUnion, exists_prop] at hω
    obtain ⟨x, hxR', hfx⟩ := hω
    exact ⟨⟨x, hxR'⟩, hfx⟩
  choose h hh using hmemB
  let Q : Type u₁ := Quotient (Setoid.ker h)
  let π : ↥B → Q := Quotient.mk (Setoid.ker h)
  let valQ : Q → ↥R' := Quotient.lift h fun _ _ hab ↦ hab
  let preS (S : Set Q) : Set Ω := Subtype.val '' (π ⁻¹' S)
  have hpreS_eq : ∀ S : Set Q,
      preS S = v ⁻¹' ⋃ x ∈ (fun q : Q ↦ (valQ q).1) '' S, wellOrderBall k m x := by
    intro S
    ext ω
    constructor
    · rintro ⟨ωB, hωS, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨(h ωB).1, ⟨π ωB, hωS, rfl⟩, hh ωB⟩
    · intro hω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image] at hω
      obtain ⟨_, ⟨q, hqS, rfl⟩, hfx⟩ := hω
      obtain ⟨ω₀, rfl⟩ := Quotient.exists_rep q
      have hωB : ω ∈ B := Set.mem_iUnion₂.mpr ⟨(h ω₀).1, (h ω₀).2, hfx⟩
      refine ⟨⟨ω, hωB⟩, ?_, rfl⟩
      have heq_val : (h ⟨ω, hωB⟩).1 = (h ω₀).1 := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_wellOrderBall k m hne) (hh ⟨ω, hωB⟩) hfx
      have hker : Setoid.ker h ⟨ω, hωB⟩ ω₀ := Subtype.ext heq_val
      have hπ : π ⟨ω, hωB⟩ = π ω₀ := Quotient.sound hker
      rw [Set.mem_preimage, hπ]
      exact hqS
  have hpreS_meas : ∀ S : Set Q, MeasurableSet (preS S) := fun S ↦ by
    rw [hpreS_eq]
    exact hv (isOpen_biUnion fun _ _ ↦ isOpen_wellOrderBall k m _).measurableSet
  have hpreS_singleton : ∀ q : Q, P (preS {q}) = 0 := fun q ↦ by
    rw [hpreS_eq, Set.image_singleton, Set.biUnion_singleton]
    exact (valQ q).2
  have hpreS_univ : preS Set.univ = B := by
    ext ω
    simp [preS]
  have hQ_le_aleph1 : Cardinal.mk Q ≤ Cardinal.aleph 1 := by
    have hπ_surj : Function.Surjective π := Quotient.mk_surjective
    have hQB : Cardinal.mk Q ≤ Cardinal.mk ↥B := Cardinal.mk_le_of_surjective hπ_surj
    have hBΩ : Cardinal.mk ↥B ≤ Cardinal.mk Ω := Cardinal.mk_subtype_le _
    have hΩc : Cardinal.mk Ω ≤ Cardinal.continuum.{u₁} := mk_le_continuum_of_separable_metric Ω
    have hch : Cardinal.continuum.{u₁} = Cardinal.aleph 1 :=
      Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.mp hCH
    exact hQB.trans (hBΩ.trans (hΩc.trans_eq hch))
  by_cases hQ_cnt : Countable Q
  · have huniv : B = ⋃ q : Q, preS {q} := by
      rw [← hpreS_univ]
      ext ω
      simp [preS]
    rw [huniv]
    exact measure_iUnion_null hpreS_singleton
  · have haleph0_lt : Cardinal.aleph0 < Cardinal.mk Q :=
      Cardinal.aleph0_lt_mk_iff.mpr (not_countable_iff.mp hQ_cnt)
    have haleph1_le : Cardinal.aleph 1 ≤ Cardinal.mk Q := by
      rw [← Cardinal.succ_aleph0]
      exact Order.succ_le_of_lt haleph0_lt
    have hQ_eq : Cardinal.mk Q = Cardinal.aleph 1 := le_antisymm hQ_le_aleph1 haleph1_le
    obtain ⟨r, hr, hord⟩ := Cardinal.exists_ord_eq Q
    let Iic_r (y : Q) : Set Q := insert y {x : Q | r x y}
    have hIic_cnt : ∀ y : Q, (Iic_r y).Countable := by
      intro y
      refine Set.Countable.insert y ?_
      have hcard_lt : Cardinal.mk ↥{x : Q | r x y} < Cardinal.aleph 1 := by
        have hlt := @Cardinal.card_typein_lt Q r hr y hord
        rw [@Ordinal.card_typein Q r hr y, hQ_eq] at hlt
        exact hlt
      rw [← Cardinal.succ_aleph0, Order.lt_succ_iff] at hcard_lt
      exact Cardinal.le_aleph0_iff_set_countable.mp hcard_lt
    have hseq : ∀ y : Q, ∃ s : ℕ → Q, ∀ x ∈ Iic_r y, ∃ n : ℕ, s n = x := by
      intro y
      have : Countable ↥(Iic_r y) := (hIic_cnt y).to_subtype
      have : Nonempty ↥(Iic_r y) := ⟨⟨y, Set.mem_insert y _⟩⟩
      obtain ⟨f, hf⟩ := exists_surjective_nat ↥(Iic_r y)
      refine ⟨fun n ↦ (f n).1, fun x hx ↦ ?_⟩
      obtain ⟨n, hn⟩ := hf ⟨x, hx⟩
      exact ⟨n, congrArg Subtype.val hn⟩
    choose seq hseq_surj using hseq
    let UlamSet (n : ℕ) (x : Q) : Set Q := {y : Q | seq y n = x}
    have hUlam_disj :
        ∀ n : ℕ, Pairwise (Function.onFun Disjoint fun x : Q ↦ preS (UlamSet n x)) := by
      intro n x₁ x₂ hx
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨ωB₁, h₁, rfl⟩ ⟨ωB₂, h₂, hval⟩
      have hωeq : ωB₁ = ωB₂ := Subtype.ext hval.symm
      rw [hωeq] at h₁
      exact hx (h₁.symm.trans h₂)
    have hPos_cnt : ∀ n : ℕ, {x : Q | 0 < P (preS (UlamSet n x))}.Countable := fun n ↦
      Measure.countable_meas_pos_of_disjoint_iUnion (fun x ↦ hpreS_meas (UlamSet n x))
        (hUlam_disj n)
    let Bad : Set Q := ⋃ n : ℕ, {x : Q | 0 < P (preS (UlamSet n x))}
    have hBad_cnt : Bad.Countable := Set.countable_iUnion hPos_cnt
    have hex_good : ∃ x₀ : Q, x₀ ∉ Bad := by
      by_contra hall
      push Not at hall
      have huniv_eq : Bad = Set.univ := Set.eq_univ_of_forall hall
      rw [huniv_eq] at hBad_cnt
      exact hQ_cnt (Set.countable_univ_iff.mp hBad_cnt)
    obtain ⟨x₀, hx₀⟩ := hex_good
    have hx₀_null : ∀ n : ℕ, P (preS (UlamSet n x₀)) = 0 := fun n ↦ by
      by_contra hne
      exact hx₀ (Set.mem_iUnion.mpr ⟨n, pos_iff_ne_zero.mpr hne⟩)
    have hcover : B ⊆ (⋃ y ∈ Iic_r x₀, preS {y}) ∪ ⋃ n : ℕ, preS (UlamSet n x₀) := by
      intro ω hωB
      let q : Q := π ⟨ω, hωB⟩
      let _ : IsWellOrder Q r := hr
      rcases trichotomous_of r q x₀ with hlt | heq | hgt
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨q, Or.inr hlt, ⟨ω, hωB⟩, rfl, rfl⟩)
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨q, Or.inl heq, ⟨ω, hωB⟩, rfl, rfl⟩)
      · obtain ⟨n, hn⟩ := hseq_surj q x₀ (Or.inr hgt)
        exact Or.inr (Set.mem_iUnion.mpr ⟨n, ⟨ω, hωB⟩, hn, rfl⟩)
    have hnull₁ : P (⋃ y ∈ Iic_r x₀, preS {y}) = 0 :=
      (measure_biUnion_null_iff (hIic_cnt x₀)).mpr fun y _ ↦ hpreS_singleton y
    have hnull₂ : P (⋃ n : ℕ, preS (UlamSet n x₀)) = 0 :=
      measure_iUnion_null hx₀_null
    refine measure_mono_null hcover ?_
    rw [measure_union_null_iff]
    exact ⟨hnull₁, hnull₂⟩

/-- **Ulam's $\omega_1$-matrix theorem for separable metric domains under CH.**
Under the Continuum Hypothesis, for any separable metric space `Ω` equipped with *any*
measurable space structure (in particular whenever `borel Ω ≤ mΩ`) and any finite measure `P`,
every measurable map `v : Ω → M` into a metric space with open sets measurable is `P`-almost
everywhere separably valued. -/
theorem isAESeparablyValued_of_separable_of_ch {Ω M : Type*}
    [MetricSpace Ω] [SeparableSpace Ω] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (hCH : Cardinal.ContinuumHypothesis)
    [MetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {v : Ω → M} (hv : Measurable v) :
    IsAESeparablyValued v P :=
  isAESeparablyValued_of_forall_wellOrderBall_null P hv
    (measure_biUnion_wellOrderBall_eq_zero_of_separable_of_ch P hCH hv)

private lemma measure_biUnion_wellOrderBall_eq_zero.{u₁, u₂} {K : Type u₁} {M : Type u₂}
    [MetricSpace K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    [MetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {f : K → M} (hf : Measurable f)
    (k m : ℕ) :
    μ (f ⁻¹' ⋃ x ∈ {x : M | μ (f ⁻¹' wellOrderBall k m x) = 0}, wellOrderBall k m x) = 0 := by
  let R' : Set M := {x : M | μ (f ⁻¹' wellOrderBall k m x) = 0}
  let B : Set K := f ⁻¹' ⋃ x ∈ R', wellOrderBall k m x
  change μ B = 0
  by_contra hB_ne
  have hB_pos : 0 < μ B := pos_iff_ne_zero.mpr hB_ne
  have hB_meas : MeasurableSet B :=
    hf (isOpen_biUnion fun x _ ↦ isOpen_wellOrderBall k m x).measurableSet
  have hmemB : ∀ ω : ↥B, ∃ x : ↥R', f ω.1 ∈ wellOrderBall k m x.1 := by
    rintro ⟨ω, hω⟩
    simp only [B, Set.mem_preimage, Set.mem_iUnion, exists_prop] at hω
    obtain ⟨x, hxR', hfx⟩ := hω
    exact ⟨⟨x, hxR'⟩, hfx⟩
  choose h hh using hmemB
  let preJ (J : Set ↥R') : Set K := Subtype.val '' (h ⁻¹' J)
  have hpreJ_eq : ∀ J : Set ↥R',
      preJ J = f ⁻¹' ⋃ x ∈ (Subtype.val '' J), wellOrderBall k m x := by
    intro J
    ext ω
    constructor
    · rintro ⟨⟨ω, hωB⟩, hωJ, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨(h ⟨ω, hωB⟩).1, ⟨_, hωJ, rfl⟩, hh ⟨ω, hωB⟩⟩
    · intro hω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Subtype.exists, exists_and_right,
        exists_eq_right, exists_prop] at hω
      obtain ⟨x, ⟨hxR', hxJ⟩, hfx⟩ := hω
      have hωB : ω ∈ B := Set.mem_iUnion₂.mpr ⟨x, hxR', hfx⟩
      refine ⟨⟨ω, hωB⟩, ?_, rfl⟩
      have heq_val : (h ⟨ω, hωB⟩).1 = x := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_wellOrderBall k m hne) (hh ⟨ω, hωB⟩) hfx
      have hsub : h ⟨ω, hωB⟩ = ⟨x, hxR'⟩ := Subtype.ext heq_val
      rw [Set.mem_preimage, hsub]
      exact hxJ
  have hpreJ_meas : ∀ J : Set ↥R', MeasurableSet (preJ J) := fun J ↦ by
    rw [hpreJ_eq]
    exact hf (isOpen_biUnion fun _ _ ↦ isOpen_wellOrderBall k m _).measurableSet
  have hpreJ_singleton_null : ∀ x : ↥R', μ (preJ {x}) = 0 := fun x ↦ by
    rw [hpreJ_eq, Set.image_singleton, Set.biUnion_singleton]
    exact x.2
  have hpreJ_iInter : ∀ J : ℕ → Set ↥R', preJ (⋂ n, J n) = ⋂ n, preJ (J n) := by
    intro J
    ext ω
    simp only [preJ, Set.mem_image, Set.mem_preimage, Set.mem_iInter, Subtype.exists,
      exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨hωB, hωJ⟩ n
      exact ⟨hωB, hωJ n⟩
    · intro hωJ
      obtain ⟨hωB, _⟩ := hωJ 0
      exact ⟨hωB, fun n ↦ (hωJ n).2⟩
  have : SecondCountableTopology K := UniformSpace.secondCountable_of_separable K
  obtain ⟨𝒜, h𝒜_cnt, h𝒜_dense⟩ := MeasureTheory.exists_countable_measureDense μ
  have h𝒜_ne : 𝒜.Nonempty := h𝒜_dense.nonempty
  have : Countable ↥𝒜 := h𝒜_cnt.to_subtype
  have : Nonempty ↥𝒜 := h𝒜_ne.to_subtype
  let pickL : ↥𝒜 × ℕ → Set ↥R' := fun ⟨t, q⟩ ↦ by
    classical
    exact if hex : ∃ L : Set ↥R', μ (symmDiff (preJ L) t.1) < ENNReal.ofReal (1 / ((q : ℝ) + 1))
      then hex.choose else ∅
  obtain ⟨e, he_surj⟩ := exists_surjective_nat (↥𝒜 × ℕ)
  let Jseq : ℕ → Set ↥R' := fun n ↦ pickL (e n)
  have hJseq_approx : ∀ (L : Set ↥R') (ε : ℝ), 0 < ε →
      ∃ n : ℕ, μ (symmDiff (preJ L) (preJ (Jseq n))) < ENNReal.ofReal ε := by
    intro L ε hε
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt (half_pos hε)
    have hq_pos : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
    obtain ⟨t, ht𝒜, ht_approx⟩ :=
      h𝒜_dense.approx (preJ L) (hpreJ_meas L) (measure_ne_top μ _) (1 / ((q : ℝ) + 1)) hq_pos
    obtain ⟨n, hn⟩ := he_surj (⟨t, ht𝒜⟩, q)
    refine ⟨n, ?_⟩
    have hpick : μ (symmDiff (preJ (Jseq n)) t) < ENNReal.ofReal (1 / ((q : ℝ) + 1)) := by
      change μ (symmDiff (preJ (pickL (e n))) t) < ENNReal.ofReal (1 / ((q : ℝ) + 1))
      rw [hn]
      dsimp only [pickL]
      split_ifs with hex
      · exact hex.choose_spec
      · exact False.elim (hex ⟨L, ht_approx⟩)
    calc μ (symmDiff (preJ L) (preJ (Jseq n)))
        ≤ μ (symmDiff (preJ L) t) + μ (symmDiff t (preJ (Jseq n))) :=
          measure_symmDiff_le (preJ L) t (preJ (Jseq n))
      _ = μ (symmDiff (preJ L) t) + μ (symmDiff (preJ (Jseq n)) t) := by rw [symmDiff_comm t]
      _ < ENNReal.ofReal (1 / ((q : ℝ) + 1)) + ENNReal.ofReal (1 / ((q : ℝ) + 1)) :=
          ENNReal.add_lt_add ht_approx hpick
      _ ≤ ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add hq_pos.le hq_pos.le]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  let φ : K → (ℕ → Bool) := fun ω n ↦ by classical exact decide (ω ∈ preJ (Jseq n))
  have hφ_meas : Measurable φ := by
    refine measurable_pi_iff.mpr fun n ↦ ?_
    classical
    have h_eq : (fun ω : K ↦ φ ω n) = fun ω ↦ if ω ∈ preJ (Jseq n) then true else false := by
      ext ω
      by_cases hω : ω ∈ preJ (Jseq n) <;> simp [φ, hω]
    rw [h_eq]
    exact Measurable.ite (hpreJ_meas (Jseq n)) measurable_const measurable_const
  by_cases hcase1 : ∃ b : ℕ → Bool, 0 < μ (B ∩ φ ⁻¹' {b})
  · obtain ⟨b, hb_pos⟩ := hcase1
    let E : Set K := B ∩ φ ⁻¹' {b}
    have hE_meas : MeasurableSet E :=
      hB_meas.inter (hφ_meas (measurableSet_singleton b))
    have h01 : ∀ L : Set ↥R', μ (E ∩ preJ L) = 0 ∨ μ (E ∩ preJ L) = μ E := by
      intro L
      have hchoose : ∀ k : ℕ, ∃ n : ℕ,
          μ (symmDiff (preJ L) (preJ (Jseq n))) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
        fun k ↦ hJseq_approx L (1 / ((k : ℝ) + 1)) (by positivity)
      choose n hn using hchoose
      by_cases hinf : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → b (n k) = true
      · right
        obtain ⟨k₀, hk₀⟩ := hinf
        have hdiff0 : μ (E \ preJ L) = 0 := by
          refine ennreal_eq_zero_of_forall_pos_gt fun r hr ↦ ?_
          obtain ⟨k₁, hk₁⟩ := ENNReal.exists_inv_nat_lt hr.ne'
          let k : ℕ := max k₀ k₁
          have hsub : E \ preJ L ⊆ symmDiff (preJ L) (preJ (Jseq (n k))) := by
            intro ω ⟨hωE, hωL⟩
            refine Or.inr ⟨?_, hωL⟩
            have hφb : φ ω (n k) = b (n k) := congr_fun hωE.2 (n k)
            rw [hk₀ k (le_max_left _ _)] at hφb
            classical
            simpa [φ] using hφb
          have hk_le : ENNReal.ofReal (1 / ((k : ℝ) + 1)) < r := by
            rw [ofReal_one_div_nat_add_one_eq]
            have hle : (k₁ : ℝ≥0∞) ≤ (k : ℝ≥0∞) + 1 :=
              (Nat.cast_le.mpr (le_max_right _ _)).trans le_self_add
            exact (ENNReal.inv_le_inv.mpr hle).trans_lt hk₁
          exact (measure_mono hsub).trans_lt ((hn k).trans hk_le)
        have hunion := measure_inter_add_sdiff (μ := μ) E (hpreJ_meas L)
        rw [hdiff0, add_zero] at hunion
        exact hunion
      · left
        push Not at hinf
        refine ennreal_eq_zero_of_forall_pos_gt fun r hr ↦ ?_
        obtain ⟨k₁, hk₁⟩ := ENNReal.exists_inv_nat_lt hr.ne'
        obtain ⟨k, hk_ge, hbk⟩ := hinf k₁
        have hbk_false : b (n k) = false := Bool.eq_false_iff.mpr hbk
        have hsub : E ∩ preJ L ⊆ symmDiff (preJ L) (preJ (Jseq (n k))) := by
          intro ω ⟨hωE, hωL⟩
          refine Or.inl ⟨hωL, ?_⟩
          have hφb : φ ω (n k) = b (n k) := congr_fun hωE.2 (n k)
          rw [hbk_false] at hφb
          classical
          simpa [φ] using hφb
        have hk_le : ENNReal.ofReal (1 / ((k : ℝ) + 1)) < r := by
          rw [ofReal_one_div_nat_add_one_eq]
          have hle : (k₁ : ℝ≥0∞) ≤ (k : ℝ≥0∞) + 1 :=
            (Nat.cast_le.mpr hk_ge).trans le_self_add
          exact (ENNReal.inv_le_inv.mpr hle).trans_lt hk₁
        exact (measure_mono hsub).trans_lt ((hn k).trans hk_le)
    let Rb : Set ↥R' := {x : ↥R' | ∃ ω : ↥B, ω.1 ∈ E ∧ h ω = x}
    have hK_le : Cardinal.mk K ≤ Cardinal.continuum := by
      have hinjK : Function.Injective (fun x : K ↦ (⟨{x}, measurableSet_singleton x⟩ :
          {s : Set K | MeasurableSet s})) :=
        fun _ _ hxy ↦ Set.singleton_injective (congr_arg Subtype.val hxy)
      exact (Cardinal.mk_le_of_injective hinjK).trans (mk_borel_le_continuum (K := K))
    have hK_embed : ∃ ι : K → (ℕ → Bool), Function.Injective ι := by
      have hle : Cardinal.lift.{0} (Cardinal.mk K) ≤
          Cardinal.lift.{u₁} (Cardinal.mk (ℕ → Bool)) := by
        calc Cardinal.lift.{0} (Cardinal.mk K)
            ≤ Cardinal.lift.{u₁} Cardinal.continuum.{0} := by
              simpa using Cardinal.lift_le.{0}.mpr hK_le
          _ = Cardinal.lift.{u₁} (Cardinal.mk (ℕ → Bool)) := by simp
      obtain ⟨eK⟩ := Cardinal.lift_mk_le'.mp hle
      exact ⟨eK, eK.injective⟩
    obtain ⟨ι, hι_inj⟩ := hK_embed
    choose ωb hωbE hωbh using fun x : ↥Rb ↦ x.2
    let ψ : ↥Rb → (ℕ → Bool) := fun x ↦ ι (ωb x).1
    have hψ_inj : Function.Injective ψ := fun x y hxy ↦ by
      have hval : (ωb x).1 = (ωb y).1 := hι_inj hxy
      have hsub : ωb x = ωb y := Subtype.ext hval
      exact Subtype.ext (by rw [← hωbh x, ← hωbh y, hsub])
    let Ln (b₀ : Bool) (n : ℕ) : Set ↥R' := {x : ↥R' | ∃ hx : x ∈ Rb, ψ ⟨x, hx⟩ n = b₀}
    let g : ℕ → Bool := fun n ↦ by classical exact decide (μ (E ∩ preJ (Ln true n)) = μ E)
    have hLn_full : ∀ n : ℕ, μ (E ∩ preJ (Ln (g n) n)) = μ E := by
      intro n
      have hdisj : Disjoint (E ∩ preJ (Ln true n)) (E ∩ preJ (Ln false n)) := by
        rw [Set.disjoint_left]
        rintro ω ⟨_, ⟨ω', ⟨_, ht2⟩, hω'1⟩⟩ ⟨_, ⟨ω'', ⟨_, hf2⟩, hω''1⟩⟩
        have hωeq : ω' = ω'' := Subtype.ext (hω'1.trans hω''1.symm)
        subst hωeq
        exact Bool.noConfusion (ht2.symm.trans hf2)
      have hunion : (E ∩ preJ (Ln true n)) ∪ (E ∩ preJ (Ln false n)) = E := by
        ext ω
        constructor
        · rintro (h1 | h1) <;> exact h1.1
        · intro hωE
          have hxRb : h ⟨ω, hωE.1⟩ ∈ Rb := ⟨⟨ω, hωE.1⟩, hωE, rfl⟩
          cases hbn : ψ ⟨h ⟨ω, hωE.1⟩, hxRb⟩ n
          · exact Or.inr ⟨hωE, ⟨⟨ω, hωE.1⟩, ⟨hxRb, hbn⟩, rfl⟩⟩
          · exact Or.inl ⟨hωE, ⟨⟨ω, hωE.1⟩, ⟨hxRb, hbn⟩, rfl⟩⟩
      have hsum : μ (E ∩ preJ (Ln true n)) + μ (E ∩ preJ (Ln false n)) = μ E := by
        rw [← measure_union hdisj (hE_meas.inter (hpreJ_meas _)), hunion]
      rcases h01 (Ln true n) with htrue0 | htrueE
      · have hfalseE : μ (E ∩ preJ (Ln false n)) = μ E := by simpa [htrue0] using hsum
        have hgfalse : g n = false := by
          classical
          have hne : (0 : ℝ≥0∞) ≠ μ E := hb_pos.ne
          simp [g, htrue0, hne]
        rwa [hgfalse]
      · have hgtrue : g n = true := by classical simp [g, htrueE]
        rwa [hgtrue]
    let Ssing : Set ↥R' := ⋂ n, Ln (g n) n
    have hdiff_null : μ (E \ preJ Ssing) = 0 := by
      have hsub : E \ preJ Ssing = ⋃ n, (E \ preJ (Ln (g n) n)) := by
        rw [hpreJ_iInter]; ext ω; simp [Set.mem_iInter, Set.mem_iUnion]
      rw [hsub]
      refine measure_iUnion_null fun n ↦ ?_
      have hunion := measure_inter_add_sdiff (μ := μ) E (hpreJ_meas (Ln (g n) n))
      rw [hLn_full n] at hunion
      exact (ENNReal.add_right_inj (measure_ne_top μ E)).mp (by simpa using hunion)
    have hSsing_pos : 0 < μ (E ∩ preJ Ssing) := by
      have hunion := measure_inter_add_sdiff (μ := μ) E (hpreJ_meas Ssing)
      rw [hdiff_null, add_zero] at hunion; rwa [hunion]
    have hSsing_ne : Ssing.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty; simp [hempty, preJ] at hSsing_pos
    have hSsing_sub : Ssing.Subsingleton := fun x hx y hy ↦ by
      have hx0 := Set.mem_iInter.mp hx 0
      have hy0 := Set.mem_iInter.mp hy 0
      have hψeq : ψ ⟨x, hx0.1⟩ = ψ ⟨y, hy0.1⟩ :=
        funext fun n ↦ ((Set.mem_iInter.mp hx n).2).trans ((Set.mem_iInter.mp hy n).2).symm
      exact congr_arg Subtype.val (hψ_inj hψeq)
    obtain ⟨x₀, hx₀⟩ := hSsing_ne
    rw [hSsing_sub.eq_singleton_of_mem hx₀] at hSsing_pos
    have hle : μ (E ∩ preJ {x₀}) ≤ μ (preJ {x₀}) := measure_mono Set.inter_subset_right
    rw [hpreJ_singleton_null x₀] at hle
    exact (lt_of_lt_of_le hSsing_pos hle).false
  · push Not at hcase1
    have hnull_fibers : ∀ b : ℕ → Bool, μ (B ∩ φ ⁻¹' {b}) = 0 :=
      fun b ↦ nonpos_iff_eq_zero.mp (hcase1 b)
    obtain ⟨F, hFB, hF_closed, hF_diff, hF_cont⟩ :=
      hφ_meas.exists_isClosed_measure_sdiff_lt_continuousOn hB_meas.nullMeasurableSet
        (measure_ne_top μ B) hB_pos.ne'
    have hF_pos : 0 < μ F := by
      by_contra hF0
      have hF_zero : μ F = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hF0)
      have hB_sub : B ⊆ F ∪ (B \ F) := fun x hx ↦ by
        classical exact if hxF : x ∈ F then Or.inl hxF else Or.inr ⟨hx, hxF⟩
      have hle : μ B ≤ μ F + μ (B \ F) :=
        (measure_mono hB_sub).trans (measure_union_le F (B \ F))
      rw [hF_zero, zero_add] at hle
      exact hF_diff.not_ge hle
    have himg_meas : MeasurableSet (φ '' F) :=
      (hF_closed.isCompact.image_of_continuousOn hF_cont).isClosed.measurableSet
    have himg_unc : ¬ (φ '' F).Countable := fun himg_cnt ↦ by
      have hsub : F ⊆ ⋃ b ∈ φ '' F, (B ∩ φ ⁻¹' {b}) := fun ω hωF ↦
        Set.mem_iUnion₂.mpr ⟨φ ω, Set.mem_image_of_mem φ hωF, hFB hωF, rfl⟩
      exact hF_pos.ne'
        (measure_mono_null hsub ((measure_biUnion_null_iff himg_cnt).mpr fun b _ ↦ hnull_fibers b))
    have himg_card : Cardinal.mk (↥(φ '' F)) = Cardinal.continuum.{0} :=
      himg_meas.mk_eq_continuum_of_not_countable himg_unc
    let R'' : Set ↥R' := {x : ↥R' | ∃ ω : ↥B, ω.1 ∈ F ∧ h ω = x}
    choose ωF hωFF hωFh using fun b : ↥(φ '' F) ↦ b.2
    let α : ↥(φ '' F) → ↥R'' := fun b ↦
      ⟨h ⟨ωF b, hFB (hωFF b)⟩, ⟨⟨ωF b, hFB (hωFF b)⟩, hωFF b, rfl⟩⟩
    have hα_inj : Function.Injective α := fun b₁ b₂ hab ↦ by
      have hh_eq : h ⟨ωF b₁, hFB (hωFF b₁)⟩ = h ⟨ωF b₂, hFB (hωFF b₂)⟩ :=
        congr_arg Subtype.val hab
      have hφ_eq : φ (ωF b₁) = φ (ωF b₂) := by
        funext n
        classical
        have hmem : ∀ ω : ↥B, ω.1 ∈ preJ (Jseq n) ↔ h ω ∈ Jseq n := fun ω ↦ by
          simp only [preJ, Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨ω', hω'J, hω'eq⟩ ↦ Subtype.ext hω'eq ▸ hω'J, fun hJ ↦ ⟨ω, hJ, rfl⟩⟩
        have hiff : ωF b₁ ∈ preJ (Jseq n) ↔ ωF b₂ ∈ preJ (Jseq n) := by
          rw [hmem ⟨ωF b₁, hFB (hωFF b₁)⟩, hmem ⟨ωF b₂, hFB (hωFF b₂)⟩, hh_eq]
        dsimp only [φ]
        exact decide_eq_decide.mpr hiff
      exact Subtype.ext (by rw [← hωFh b₁, ← hωFh b₂, hφ_eq])
    have hc_le_R'' : Cardinal.continuum ≤ Cardinal.mk ↥R'' := by
      have hlift := Cardinal.lift_mk_le'.mpr ⟨⟨α, hα_inj⟩⟩
      rw [himg_card] at hlift
      simpa using hlift
    let β : Set ↥R'' → {s : Set K | MeasurableSet s} :=
      fun J ↦ ⟨preJ (Subtype.val '' J), hpreJ_meas _⟩
    have hβ_inj : Function.Injective β := fun J₁ J₂ hJ ↦ by
      have hJ' : preJ (Subtype.val '' J₁) = preJ (Subtype.val '' J₂) :=
        congr_arg Subtype.val hJ
      ext x
      constructor <;> intro hx
      · obtain ⟨ω, _, hωx⟩ := x.2
        have hmem : ω.1 ∈ preJ (Subtype.val '' J₁) := ⟨ω, ⟨x, hx, hωx.symm⟩, rfl⟩
        rw [hJ'] at hmem
        obtain ⟨ω', hω'J₂, hω'eq⟩ := hmem
        have hωeq : ω' = ω := Subtype.ext hω'eq
        rw [Set.mem_preimage, hωeq, hωx] at hω'J₂
        obtain ⟨y, hyJ₂, hyx⟩ := hω'J₂
        exact (Subtype.ext hyx) ▸ hyJ₂
      · obtain ⟨ω, _, hωx⟩ := x.2
        have hmem : ω.1 ∈ preJ (Subtype.val '' J₂) := ⟨ω, ⟨x, hx, hωx.symm⟩, rfl⟩
        rw [← hJ'] at hmem
        obtain ⟨ω', hω'J₁, hω'eq⟩ := hmem
        have hωeq : ω' = ω := Subtype.ext hω'eq
        rw [Set.mem_preimage, hωeq, hωx] at hω'J₁
        obtain ⟨y, hyJ₁, hyx⟩ := hω'J₁
        exact (Subtype.ext hyx) ▸ hyJ₁
    have hset_le : Cardinal.lift.{u₁} (Cardinal.mk (Set ↥R'')) ≤
        Cardinal.lift.{u₂} (Cardinal.mk {s : Set K | MeasurableSet s}) :=
      Cardinal.lift_mk_le'.mpr ⟨⟨β, hβ_inj⟩⟩
    have h2c : (2 : Cardinal) ^ Cardinal.continuum ≤ Cardinal.mk (Set ↥R'') := by
      rw [Cardinal.mk_set]
      exact Cardinal.power_le_power_left (by norm_num) hc_le_R''
    have h2c_lift : (2 : Cardinal) ^ Cardinal.continuum ≤
        Cardinal.lift.{u₁} (Cardinal.mk (Set ↥R'')) := by
      simpa using Cardinal.lift_le.{u₁}.mpr h2c
    have hborel_lift :
        Cardinal.lift.{u₂} (Cardinal.mk {s : Set K | MeasurableSet s}) ≤ Cardinal.continuum := by
      simpa using Cardinal.lift_le.{u₂}.mpr (mk_borel_le_continuum (K := K))
    exact (Cardinal.cantor Cardinal.continuum).not_ge
      (h2c_lift.trans (hset_le.trans hborel_lift))

/-- Every Borel measurable map from a compact metric Borel space with a finite measure into a
metric space is almost everywhere separably valued (unconditionally under standard Lean axioms). -/
theorem isAESeparablyValued_of_compactSpace {K M : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    [MetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {f : K → M} (hf : Measurable f) :
    IsAESeparablyValued f μ :=
  isAESeparablyValued_of_forall_wellOrderBall_null μ hf
    (measure_biUnion_wellOrderBall_eq_zero μ hf)

/-- **Tight Borel measures yield essentially separably valued functions.**
If `P` is a tight finite Borel measure on a metric space `Ω` and `v : Ω → M` is Borel measurable
into a metric space `M`, then `v` is `P`-almost everywhere separably valued (proved unconditionally
under standard Lean axioms without assuming the Continuum Hypothesis). -/
theorem isAESeparablyValued_of_isTightMeasure {Ω M : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (hP : IsTightBorelMeasure P)
    [MetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {v : Ω → M} (hv : Measurable v) :
    IsAESeparablyValued v P := by
  have hcomp : ∀ n : ℕ, ∃ K : Set Ω,
      IsCompact K ∧ MeasurableSet K ∧ P Kᶜ < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    fun n ↦ hP (1 / ((n : ℝ) + 1)) (by positivity)
  choose K hKc hKm hKP using hcomp
  have hsub : ∀ n : ℕ, ∃ S : Set M,
      TopologicalSpace.IsSeparable S ∧ ∀ᵐ x ∂(P.comap (Subtype.val : ↥(K n) → Ω)),
        v x.1 ∈ S := by
    intro n
    have : CompactSpace ↥(K n) := isCompact_iff_compactSpace.mp (hKc n)
    have hfin : IsFiniteMeasure (P.comap (Subtype.val : ↥(K n) → Ω)) := by
      refine ⟨?_⟩
      rw [(MeasurableEmbedding.subtype_coe (hKm n)).comap_apply]
      exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top P Set.univ)
    exact isAESeparablyValued_of_compactSpace (P.comap (Subtype.val : ↥(K n) → Ω))
      (hv.comp measurable_subtype_coe)
  choose S hSs hSae using hsub
  let Mnull (n : ℕ) : Set ↥(K n) := toMeasurable (P.comap Subtype.val) {x | v x.1 ∉ S n}
  have hMnull_meas : ∀ n, P (Subtype.val '' Mnull n) = 0 := fun n ↦ by
    rw [← (MeasurableEmbedding.subtype_coe (hKm n)).comap_apply]
    simpa [Mnull, measure_toMeasurable] using ae_iff.mp (hSae n)
  let N : Set Ω := (⋃ n, K n)ᶜ ∪ ⋃ n, Subtype.val '' Mnull n
  have hcompl_null : P (⋃ n, K n)ᶜ = 0 := by
    refine ennreal_eq_zero_of_forall_pos_gt fun r hr ↦ ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hr.ne'
    have hmono : P (⋃ m, K m)ᶜ ≤ P (K n)ᶜ :=
      measure_mono (Set.compl_subset_compl.mpr (Set.subset_iUnion K n))
    have hlt : ENNReal.ofReal (1 / ((n : ℝ) + 1)) < r := by
      rw [ofReal_one_div_nat_add_one_eq]
      exact (ENNReal.inv_le_inv.mpr le_self_add).trans_lt hn
    exact hmono.trans_lt ((hKP n).trans hlt)
  have hN_null : P N = 0 := by
    rw [measure_union_null_iff]
    exact ⟨hcompl_null, measure_iUnion_null hMnull_meas⟩
  refine ⟨⋃ n, S n, TopologicalSpace.IsSeparable.iUnion hSs, ?_⟩
  refine measure_mono_null (fun ω (hωS : v ω ∉ ⋃ n, S n) ↦ ?_) hN_null
  by_contra hωN
  have hωU : ω ∈ ⋃ n, K n := by
    by_contra hcompl
    exact hωN (Or.inl hcompl)
  obtain ⟨n, hωK⟩ := Set.mem_iUnion.mp hωU
  have hωM : (⟨ω, hωK⟩ : ↥(K n)) ∉ Mnull n := fun hm ↦
    hωN (Or.inr (Set.mem_iUnion.mpr ⟨n, ⟨⟨ω, hωK⟩, hm, rfl⟩⟩))
  have hvS : v ω ∈ S n := by
    by_contra hvSn
    exact hωM (subset_toMeasurable _ _ hvSn)
  exact hωS (Set.mem_iUnion.mpr ⟨n, hvS⟩)

/-- Tight finite Borel measures in the sense of `MeasureTheory.IsTightMeasureSet` also make
every Borel measurable map into a metric space almost everywhere separably valued. -/
theorem isAESeparablyValued_of_isTightMeasureSet {Ω M : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (hP : IsTightMeasureSet {P})
    [MetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {v : Ω → M} (hv : Measurable v) :
    IsAESeparablyValued v P :=
  isAESeparablyValued_of_isTightMeasure P (isTightBorelMeasure_iff_isTightMeasureSet.mpr hP) hv

end UnconditionalTight

end Papers.arxiv_2604_12042

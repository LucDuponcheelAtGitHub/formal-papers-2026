module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Kaiser, Tobias Sutter, "A Recursive
   Domain- and Objective-Adaptive Frank-Wolfe Algorithm", arXiv:2606.03383 (v2),
   https://arxiv.org/abs/2606.03383. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Measurable Correspondences and Set Operations (Appendix A, Part 1)

Formalizes the correspondence measurability definitions, metric-space equivalences
(`LEM:correspondenceDefinitionsEqual`), and preservation under set operations
(`LEM:correspondenceSetOperations`) from Appendix A (`\label{SEC:setValuedMaps}`) of
Kaiser–Sutter (`arXiv:2606.03383`).
-/

public section

namespace Papers.arxiv_2606_03383

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology Pointwise

section BasicDefinitions

variable {S X Y : Type*}

/-- Lower inverse $\varphi^\ell(A) = \{s \in S \mid \varphi(s) \cap A \neq \emptyset\}$
(`SEC:setValuedMaps`). -/
def lowerInverse (φ : S → Set X) (A : Set X) : Set S :=
  SetValuedMap.preimage φ A

/-- Unfolding lemma for `lowerInverse`. -/
theorem lowerInverse_def (φ : S → Set X) (A : Set X) :
    lowerInverse φ A = SetValuedMap.preimage φ A := by rfl

/-- Membership characterization for `lowerInverse`. -/
@[simp]
theorem mem_lowerInverse_iff {φ : S → Set X} {A : Set X} {s : S} :
    s ∈ lowerInverse φ A ↔ (φ s ∩ A).Nonempty := by rfl

/-- Weak measurability of a correspondence (`DEF` in `SEC:setValuedMaps`): lower inverse of every
open set is measurable. -/
def IsWeaklyMeasurable [MeasurableSpace S] [TopologicalSpace X] (φ : S → Set X) : Prop :=
  IsEffrosMeasurable φ

/-- Unfolding lemma for `IsWeaklyMeasurable`. -/
theorem isWeaklyMeasurable_def [MeasurableSpace S] [TopologicalSpace X] (φ : S → Set X) :
    IsWeaklyMeasurable φ = IsEffrosMeasurable φ := by rfl

/-- Equivalence characterization of `IsWeaklyMeasurable`. -/
@[simp]
theorem isWeaklyMeasurable_iff [MeasurableSpace S] [TopologicalSpace X] {φ : S → Set X} :
    IsWeaklyMeasurable φ ↔ ∀ U : Set X, IsOpen U → MeasurableSet (lowerInverse φ U) := by rfl

/-- Closed-set measurability of a correspondence (`DEF` in `SEC:setValuedMaps`): lower inverse of
every closed set is measurable. -/
def IsClosedMeasurable [MeasurableSpace S] [TopologicalSpace X] (φ : S → Set X) : Prop :=
  ∀ F : Set X, IsClosed F → MeasurableSet (lowerInverse φ F)

/-- Unfolding lemma for `IsClosedMeasurable`. -/
theorem isClosedMeasurable_def [MeasurableSpace S] [TopologicalSpace X] (φ : S → Set X) :
    IsClosedMeasurable φ = (∀ F : Set X, IsClosed F → MeasurableSet (lowerInverse φ F)) := by rfl

/-- Equivalence characterization of `IsClosedMeasurable`. -/
@[simp]
theorem isClosedMeasurable_iff [MeasurableSpace S] [TopologicalSpace X] {φ : S → Set X} :
    IsClosedMeasurable φ ↔ ∀ F : Set X, IsClosed F → MeasurableSet (lowerInverse φ F) := by rfl

/-- A Carathéodory function $f : S \times X \to Y$ is measurable in $s$ and continuous in $x$
(`DEF` in Section 3.4 & Appendix A). -/
def IsCaratheodory [MeasurableSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] (f : S → X → Y) : Prop :=
  (∀ x : X, Measurable (fun s ↦ f s x)) ∧ (∀ s : S, Continuous (fun x ↦ f s x))

/-- Unfolding lemma for `IsCaratheodory`. -/
theorem isCaratheodory_def [MeasurableSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] (f : S → X → Y) :
    IsCaratheodory f = ((∀ x : X, Measurable (fun s ↦ f s x)) ∧
      (∀ s : S, Continuous (fun x ↦ f s x))) := by rfl

/-- Equivalence characterization of `IsCaratheodory`. -/
@[simp]
theorem isCaratheodory_iff [MeasurableSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] {f : S → X → Y} :
    IsCaratheodory f ↔ (∀ x : X, Measurable (fun s ↦ f s x)) ∧
      (∀ s : S, Continuous (fun x ↦ f s x)) := by rfl

private lemma inter_compl_eq_empty_iff {α : Type*} {A B : Set α} :
    A ∩ Bᶜ = ∅ ↔ A ⊆ B := by
  rw [← Set.sdiff_eq, Set.sdiff_eq_empty]

end BasicDefinitions

section CorrespondenceEquiv

variable {S X : Type*} [MeasurableSpace S] [MetricSpace X]

/-- `LEM:correspondenceDefinitionsEqual` (part 1): closed-measurable correspondences into a metric
space are weakly measurable. -/
theorem isWeaklyMeasurable_of_isClosedMeasurable {φ : S → Set X}
    (hφ : IsClosedMeasurable φ) : IsWeaklyMeasurable φ := by
  rw [isWeaklyMeasurable_iff]
  intro U hU
  rcases eq_or_ne U Set.univ with rfl | hne
  · exact hφ Set.univ isClosed_univ
  · have hcne : Uᶜ.Nonempty := Set.nonempty_compl.mpr hne
    let F : ℕ → Set X := fun n ↦ {x : X | ((n : ℝ) + 1)⁻¹ ≤ Metric.infDist x Uᶜ}
    have hF_cl : ∀ n, IsClosed (F n) := fun n ↦
      isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)
    have hU_eq : U = ⋃ n : ℕ, F n := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, F]
      constructor
      · intro hx
        have hpos : 0 < Metric.infDist x Uᶜ :=
          (hU.isClosed_compl.notMem_iff_infDist_pos hcne).mp (by simpa using hx)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        exact ⟨n, by simpa [one_div] using hn.le⟩
      · rintro ⟨n, hn⟩
        by_contra hx
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        have hzero : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hx
        linarith
    have hpre : lowerInverse φ U = ⋃ n : ℕ, lowerInverse φ (F n) := by
      rw [lowerInverse_def, hU_eq, SetValuedMap.preimage_iUnion]
      rfl
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦ hφ (F n) (hF_cl n)

/-- `LEM:correspondenceDefinitionsEqual` (part 2): compact-valued weakly measurable correspondences
into a metric space are closed-measurable. -/
theorem isClosedMeasurable_of_isWeaklyMeasurable_of_isCompact {φ : S → Set X}
    (hcomp : ∀ s, IsCompact (φ s)) (hφ : IsWeaklyMeasurable φ) : IsClosedMeasurable φ := by
  rw [isClosedMeasurable_iff]
  intro F hF
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp [lowerInverse_def]
  · let G : ℕ → Set X := fun n ↦ {x : X | Metric.infDist x F < ((n : ℝ) + 1)⁻¹}
    have hG_open : ∀ n, IsOpen (G n) := fun n ↦
      isOpen_lt (Metric.continuous_infDist_pt F) continuous_const
    have hinter : lowerInverse φ F = ⋂ n : ℕ, lowerInverse φ (G n) := by
      ext s
      simp only [mem_lowerInverse_iff, Set.mem_iInter]
      constructor
      · rintro ⟨x, hxφ, hxF⟩ n
        exact ⟨x, hxφ, by
          change Metric.infDist x F < ((n : ℝ) + 1)⁻¹
          rw [Metric.infDist_zero_of_mem hxF]; positivity⟩
      · intro h
        choose x hxφ hxG using h
        obtain ⟨x₀, hx₀φ, sub, hsub, hlim⟩ := (hcomp s).tendsto_subseq hxφ
        refine ⟨x₀, hx₀φ, ?_⟩
        rw [hF.mem_iff_infDist_zero hFne]
        have hlim_dist : Tendsto (fun k ↦ Metric.infDist (x (sub k)) F) atTop
            (𝓝 (Metric.infDist x₀ F)) :=
          (Metric.continuous_infDist_pt F).continuousAt.tendsto.comp hlim
        have hlim_inv : Tendsto (fun k : ℕ ↦ ((sub k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop.comp hsub.tendsto_atTop).atTop_add tendsto_const_nhds)
        refine le_antisymm (le_of_tendsto_of_tendsto' hlim_dist hlim_inv fun k ↦
          (hxG (sub k)).le) Metric.infDist_nonneg
    rw [hinter]
    exact MeasurableSet.iInter fun n ↦ (isWeaklyMeasurable_iff.mp hφ) (G n) (hG_open n)

/-- In a proper metric space (such as any finite-dimensional real Hilbert space), every
closed-valued weakly measurable correspondence is closed-measurable. -/
theorem isClosedMeasurable_of_isWeaklyMeasurable_of_isClosed_properSpace [ProperSpace X]
    {φ : S → Set X} (hcl : ∀ s, IsClosed (φ s)) (hφ : IsWeaklyMeasurable φ) :
    IsClosedMeasurable φ := by
  rw [isClosedMeasurable_iff]
  intro F hF
  rcases isEmpty_or_nonempty X with _ | hXne
  · have : F = ∅ := Set.eq_empty_of_isEmpty F
    subst this; simp [lowerInverse_def]
  · obtain ⟨x₀⟩ := hXne
    let K : ℕ → Set X := fun R ↦ F ∩ Metric.closedBall x₀ R
    have hK_comp : ∀ R, IsCompact (K R) := fun R ↦ (isCompact_closedBall x₀ R).inter_left hF
    have hF_eq : F = ⋃ R : ℕ, K R := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, K]
      exact ⟨fun hx ↦ ⟨⌈dist x x₀⌉₊, hx, Nat.le_ceil _⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    have hpre : lowerInverse φ F = ⋃ R : ℕ, lowerInverse φ (K R) := by
      rw [lowerInverse_def, hF_eq, SetValuedMap.preimage_iUnion]
      rfl
    rw [hpre]
    refine MeasurableSet.iUnion fun R ↦ ?_
    rcases (K R).eq_empty_or_nonempty with hKe | hKne
    · rw [hKe]; simp [lowerInverse_def]
    · let G : ℕ → Set X := fun n ↦ {x : X | Metric.infDist x (K R) < ((n : ℝ) + 1)⁻¹}
      have hG_open : ∀ n, IsOpen (G n) := fun n ↦
        isOpen_lt (Metric.continuous_infDist_pt (K R)) continuous_const
      have hsub_ball : ∀ n, G n ⊆ Metric.closedBall x₀ ((R : ℝ) + 1) := fun n x hx ↦ by
        obtain ⟨y, hyK, hxy⟩ := (Metric.infDist_lt_iff hKne).mp hx
        have h1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hyb : dist y x₀ ≤ R := Metric.mem_closedBall.mp hyK.2
        have htri : dist x x₀ ≤ dist x y + dist y x₀ := dist_triangle x y x₀
        exact Metric.mem_closedBall.mpr (by linarith)
      have hinter : lowerInverse φ (K R) = ⋂ n : ℕ, lowerInverse φ (G n) := by
        ext s
        simp only [mem_lowerInverse_iff, Set.mem_iInter]
        constructor
        · rintro ⟨x, hxφ, hxK⟩ n
          exact ⟨x, hxφ, by
            change Metric.infDist x (K R) < ((n : ℝ) + 1)⁻¹
            rw [Metric.infDist_zero_of_mem hxK]; positivity⟩
        · intro h
          choose x hxφ hxG using h
          have hx_ball : ∀ n, x n ∈ Metric.closedBall x₀ ((R : ℝ) + 1) :=
            fun n ↦ hsub_ball n (hxG n)
          obtain ⟨x₁, _, sub, hsub, hlim⟩ :=
            (isCompact_closedBall x₀ ((R : ℝ) + 1)).tendsto_subseq hx_ball
          have hx₁φ : x₁ ∈ φ s := (hcl s).mem_of_tendsto hlim (Eventually.of_forall fun k ↦ hxφ _)
          refine ⟨x₁, hx₁φ, ?_⟩
          rw [(hK_comp R).isClosed.mem_iff_infDist_zero hKne]
          have hlim_dist : Tendsto (fun k ↦ Metric.infDist (x (sub k)) (K R)) atTop
              (𝓝 (Metric.infDist x₁ (K R))) :=
            (Metric.continuous_infDist_pt (K R)).continuousAt.tendsto.comp hlim
          have hlim_inv : Tendsto (fun k : ℕ ↦ ((sub k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              ((tendsto_natCast_atTop_atTop.comp hsub.tendsto_atTop).atTop_add tendsto_const_nhds)
          exact le_antisymm (le_of_tendsto_of_tendsto' hlim_dist hlim_inv fun k ↦
            (hxG (sub k)).le) Metric.infDist_nonneg
      rw [hinter]
      exact MeasurableSet.iInter fun n ↦ (isWeaklyMeasurable_iff.mp hφ) (G n) (hG_open n)

end CorrespondenceEquiv

section SetOperations

/-- `LEM:correspondenceSetOperations` (bullet 1): closure preserves and reflects weak
measurability. -/
theorem isWeaklyMeasurable_closure_iff {S X : Type*} [MeasurableSpace S] [TopologicalSpace X]
    {φ : S → Set X} :
    IsWeaklyMeasurable (fun s ↦ closure (φ s)) ↔ IsWeaklyMeasurable φ := by
  simp only [isWeaklyMeasurable_iff]
  have hpre : ∀ U : Set X, IsOpen U → lowerInverse (fun s ↦ closure (φ s)) U = lowerInverse φ U :=
    fun U hU ↦ by
      ext s
      simp only [mem_lowerInverse_iff, closure_inter_open_nonempty_iff hU]
  constructor <;> intro h U hU
  · rw [← hpre U hU]; exact h U hU
  · rw [hpre U hU]; exact h U hU

/-- `LEM:correspondenceSetOperations` (bullet 2): convex hull preserves weak measurability in any
second-countable real normed space. -/
theorem isWeaklyMeasurable_convexHull {S H : Type*} [MeasurableSpace S]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [SecondCountableTopology H]
    {φ : S → Set H} (hφ : IsWeaklyMeasurable φ) :
    IsWeaklyMeasurable (fun s ↦ convexHull ℝ (φ s)) := by
  rw [isWeaklyMeasurable_iff]
  intro U hU
  obtain ⟨B, hB_cnt, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis H
  have hB_open : ∀ b ∈ B, IsOpen b := fun b hb ↦ hB_basis.isOpen hb
  let I := {p : (k : ℕ) × (Fin k → ℚ) × (Fin k → {b : Set H // b ∈ B}) //
    (∀ i, 0 ≤ p.2.1 i) ∧ ∑ i, p.2.1 i = 1 ∧
    ∀ y : Fin p.1 → H, (∀ i, y i ∈ (p.2.2 i : Set H)) →
      ∑ i, (p.2.1 i : ℝ) • y i ∈ U}
  have : Countable {b : Set H // b ∈ B} := hB_cnt.to_subtype
  have : Countable I := Subtype.countable
  have heq : lowerInverse (fun s ↦ convexHull ℝ (φ s)) U =
      ⋃ p : I, ⋂ i : Fin p.1.1, lowerInverse φ (p.1.2.2 i : Set H) := by
    ext s
    simp only [mem_lowerInverse_iff, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨x, hx_hull, hxU⟩
      rw [convexHull_eq] at hx_hull
      obtain ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩ := hx_hull
      let tpos := t.filter (fun i ↦ 0 < w i)
      have htpos_ne : tpos.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hzero : ∑ i ∈ t, w i = 0 := Finset.sum_eq_zero fun i hi ↦ by
          have : ¬ (0 < w i) := fun hpos ↦ by
            have : i ∈ tpos := Finset.mem_filter.mpr ⟨hi, hpos⟩
            simp [hne] at this
          linarith [hw0 i hi]
        linarith
      have hsum_pos : ∑ i ∈ tpos, w i = 1 := by
        rw [← hw1]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni ↦ ?_
        have hle : w i ≤ 0 := not_lt.mp fun hpos ↦ hni (Finset.mem_filter.mpr ⟨hi, hpos⟩)
        linarith [hw0 i hi]
      have hcomb_eq : t.centerMass w z = tpos.centerMass w z := by
        simp only [Finset.centerMass, hw1, hsum_pos, inv_one, one_smul]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni ↦ ?_
        have hle : w i ≤ 0 := not_lt.mp fun hpos ↦ hni (Finset.mem_filter.mpr ⟨hi, hpos⟩)
        have : w i = 0 := le_antisymm hle (hw0 i hi)
        simp [this]
      rw [hcomb_eq, Finset.centerMass, hsum_pos, inv_one, one_smul] at hxU
      let e := tpos.equivFin
      let k := tpos.card
      have hk : 0 < k := Finset.card_pos.mpr htpos_ne
      let w' : Fin k → ℝ := fun j ↦ w (e.symm j).1
      let z' : Fin k → H := fun j ↦ z (e.symm j).1
      have hw'_pos : ∀ j, 0 < w' j := fun j ↦ (Finset.mem_filter.mp (e.symm j).2).2
      have hw'_sum : ∑ j : Fin k, w' j = 1 := by
        calc ∑ j : Fin k, w' j = ∑ a : tpos, w a.1 := Equiv.sum_comp e.symm (fun a : tpos ↦ w a.1)
          _ = ∑ i ∈ tpos, w i := Finset.sum_coe_sort tpos w
          _ = 1 := hsum_pos
      have hz'_mem : ∀ j, z' j ∈ φ s := fun j ↦ hz _ (Finset.mem_filter.mp (e.symm j).2).1
      have hxU' : ∑ j : Fin k, w' j • z' j ∈ U := by
        have hsum_z : ∑ j : Fin k, w' j • z' j = ∑ i ∈ tpos, w i • z i := by
          calc ∑ j : Fin k, w' j • z' j
              = ∑ a : tpos, w a.1 • z a.1 :=
                Equiv.sum_comp e.symm (fun a : tpos ↦ w a.1 • z a.1)
            _ = ∑ i ∈ tpos, w i • z i := Finset.sum_coe_sort tpos (fun i ↦ w i • z i)
        rwa [hsum_z]
      have hcont_w : Continuous (fun v : Fin k → ℝ ↦ ∑ j : Fin k, v j • z' j) := by fun_prop
      obtain ⟨δ, hδpos, hδU⟩ := Metric.isOpen_iff.mp (hU.preimage hcont_w) w' hxU'
      have hq_ex : ∀ j : Fin k, j ≠ ⟨0, hk⟩ →
          ∃ q : ℚ, 0 ≤ q ∧ |(q : ℝ) - w' j| < min (δ / (k : ℝ)) (w' ⟨0, hk⟩ / (k : ℝ)) := by
        intro j _
        set r := min (δ / (k : ℝ)) (w' ⟨0, hk⟩ / (k : ℝ))
        have hr : 0 < r := lt_min (div_pos hδpos (Nat.cast_pos.mpr hk))
          (div_pos (hw'_pos ⟨0, hk⟩) (Nat.cast_pos.mpr hk))
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt (hw'_pos j) (by linarith : w' j - r < w' j))
        refine ⟨q, Rat.cast_nonneg.mp (le_trans (le_max_left _ _) hq1.le), ?_⟩
        rw [abs_lt]
        have hlo : w' j - r < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
        exact ⟨by linarith, by linarith⟩
      let q_rest : Fin k → ℚ := fun j ↦
        if hj : j = ⟨0, hk⟩ then 0 else (hq_ex j hj).choose
      let q : Fin k → ℚ := fun j ↦
        if j = ⟨0, hk⟩ then 1 - ∑ i ∈ Finset.univ.erase ⟨0, hk⟩, q_rest i else q_rest j
      have hq_sum : ∑ j : Fin k, q j = 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hk⟩)]
        have h1 : q ⟨0, hk⟩ = 1 - ∑ i ∈ Finset.univ.erase ⟨0, hk⟩, q_rest i := by simp [q]
        have h2 : ∑ i ∈ Finset.univ.erase ⟨0, hk⟩, q i =
            ∑ i ∈ Finset.univ.erase ⟨0, hk⟩, q_rest i :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp [q, Finset.ne_of_mem_erase hi]
        rw [h1, h2]; ring
      have hq_close_ne : ∀ j : Fin k, j ≠ ⟨0, hk⟩ →
          |(q j : ℝ) - w' j| < min (δ / (k : ℝ)) (w' ⟨0, hk⟩ / (k : ℝ)) := fun j hj ↦ by
        simp only [q, q_rest, hj, ↓reduceDIte, ↓reduceIte]
        exact (hq_ex j hj).choose_spec.2
      have hq_nonneg_ne : ∀ j : Fin k, j ≠ ⟨0, hk⟩ → 0 ≤ q j := fun j hj ↦ by
        simp only [q, q_rest, hj, ↓reduceDIte, ↓reduceIte]
        exact (hq_ex j hj).choose_spec.1
      have hq0_diff : |(q ⟨0, hk⟩ : ℝ) - w' ⟨0, hk⟩| < min δ (w' ⟨0, hk⟩) := by
        have hdiff_eq : (q ⟨0, hk⟩ : ℝ) - w' ⟨0, hk⟩ =
            - ∑ i ∈ Finset.univ.erase ⟨0, hk⟩, ((q i : ℝ) - w' i) := by
          have hqR : ∑ j : Fin k, (q j : ℝ) = 1 := by exact_mod_cast hq_sum
          have h1 := Finset.add_sum_erase _ (fun j ↦ (q j : ℝ)) (Finset.mem_univ ⟨0, hk⟩)
          have h2 := Finset.add_sum_erase _ w' (Finset.mem_univ ⟨0, hk⟩)
          rw [hqR] at h1; rw [hw'_sum] at h2
          rw [Finset.sum_sub_distrib]; linarith
        rw [hdiff_eq, abs_neg]
        calc |∑ i ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k), ((q i : ℝ) - w' i)|
            ≤ ∑ i ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k), |(q i : ℝ) - w' i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k),
                min (δ / (k : ℝ)) (w' ⟨0, hk⟩ / (k : ℝ)) :=
              Finset.sum_le_sum fun i hi ↦ (hq_close_ne i (Finset.ne_of_mem_erase hi)).le
          _ = ((k - 1 : ℕ) : ℝ) * min (δ / (k : ℝ)) (w' ⟨0, hk⟩ / (k : ℝ)) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (⟨0, hk⟩ : Fin k)),
                Finset.card_fin, nsmul_eq_mul]
          _ < (k : ℝ) * min (δ / (k : ℝ)) (w' ⟨0, hk⟩ / (k : ℝ)) := by
              have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by
                exact_mod_cast Nat.sub_lt hk Nat.one_pos
              have hmpos : 0 < min (δ / (k : ℝ)) (w' ⟨0, hk⟩ / (k : ℝ)) :=
                lt_min (div_pos hδpos (Nat.cast_pos.mpr hk))
                  (div_pos (hw'_pos ⟨0, hk⟩) (Nat.cast_pos.mpr hk))
              exact mul_lt_mul_of_pos_right hlt hmpos
          _ ≤ min δ (w' ⟨0, hk⟩) := by
              have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
              rw [le_min_iff]
              constructor
              · calc (k : ℝ) * min (δ / (k : ℝ)) (w' ⟨0, hk⟩ / (k : ℝ))
                    ≤ (k : ℝ) * (δ / (k : ℝ)) := by gcongr; exact min_le_left _ _
                  _ = δ := mul_div_cancel₀ δ hkpos.ne'
              · calc (k : ℝ) * min (δ / (k : ℝ)) (w' ⟨0, hk⟩ / (k : ℝ))
                    ≤ (k : ℝ) * (w' ⟨0, hk⟩ / (k : ℝ)) := by gcongr; exact min_le_right _ _
                  _ = w' ⟨0, hk⟩ := mul_div_cancel₀ _ hkpos.ne'
      have hq_nonneg : ∀ j : Fin k, 0 ≤ q j := fun j ↦ by
        by_cases hj : j = ⟨0, hk⟩
        · subst hj
          have : |(q ⟨0, hk⟩ : ℝ) - w' ⟨0, hk⟩| < w' ⟨0, hk⟩ :=
            lt_of_lt_of_le hq0_diff (min_le_right _ _)
          have : (0 : ℝ) ≤ (q ⟨0, hk⟩ : ℝ) := by linarith [(abs_lt.mp this).1]
          exact_mod_cast this
        · exact hq_nonneg_ne j hj
      have hqU : ∑ j : Fin k, (q j : ℝ) • z' j ∈ U := by
        apply hδU
        rw [Metric.mem_ball, dist_pi_lt_iff hδpos]
        intro j
        rw [Real.dist_eq]
        by_cases hj : j = ⟨0, hk⟩
        · subst hj
          exact lt_of_lt_of_le hq0_diff (min_le_left _ _)
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          calc |(q j : ℝ) - w' j|
              < min (δ / (k : ℝ)) (w' ⟨0, hk⟩ / (k : ℝ)) := hq_close_ne j hj
            _ ≤ δ / (k : ℝ) := min_le_left _ _
            _ ≤ δ := div_le_self hδpos.le hk1
      have hcont_y : Continuous (fun y : Fin k → H ↦ ∑ j : Fin k, (q j : ℝ) • y j) := by fun_prop
      have hopen_pre : IsOpen ((fun y : Fin k → H ↦ ∑ j : Fin k, (q j : ℝ) • y j) ⁻¹' U) :=
        hU.preimage hcont_y
      rw [isOpen_pi_iff] at hopen_pre
      obtain ⟨J, V, hV_open, hV_sub⟩ := hopen_pre z' hqU
      have hB_pick : ∀ j : Fin k, ∃ b : {b : Set H // b ∈ B},
          z' j ∈ (b : Set H) ∧ (b : Set H) ⊆ if j ∈ J then V j else Set.univ := by
        intro j
        by_cases hj : j ∈ J
        · obtain ⟨b, hbB, hzb, hbV⟩ := hB_basis.mem_nhds_iff.mp
            ((hV_open j hj).1.mem_nhds (hV_open j hj).2)
          exact ⟨⟨b, hbB⟩, hzb, by simpa [hj] using hbV⟩
        · obtain ⟨b, hbB, hzb, _⟩ := hB_basis.mem_nhds_iff.mp (isOpen_univ.mem_nhds (mem_univ _))
          exact ⟨⟨b, hbB⟩, hzb, by simp [hj]⟩
      choose b hzb hbV using hB_pick
      refine ⟨⟨⟨k, q, b⟩, hq_nonneg, hq_sum, fun y hy ↦ ?_⟩, fun j ↦ ⟨z' j, hz'_mem j, hzb j⟩⟩
      exact hV_sub fun j hj ↦ by
        have hmem := hbV j (hy j)
        simpa [Finset.mem_coe.mp hj] using hmem
    · rintro ⟨⟨⟨k, q, b⟩, hq0, hq1, hbU⟩, hhit⟩
      choose y hyφ hyb using hhit
      refine ⟨∑ j : Fin k, (q j : ℝ) • y j, ?_, hbU y hyb⟩
      have hq1R : ∑ j : Fin k, (q j : ℝ) = 1 := by
        have h := congrArg ((↑) : ℚ → ℝ) hq1
        simpa using h
      rw [convexHull_eq]
      refine ⟨Fin k, Finset.univ, fun j ↦ (q j : ℝ), y, fun j _ ↦ Rat.cast_nonneg.mpr (hq0 j),
        hq1R, fun j _ ↦ hyφ j, ?_⟩
      simp [Finset.centerMass, hq1R]
  rw [heq]
  exact MeasurableSet.iUnion fun p ↦ MeasurableSet.iInter fun i ↦
    (isWeaklyMeasurable_iff.mp hφ) (p.1.2.2 i : Set H) (hB_open _ (p.1.2.2 i).2)

/-- `LEM:correspondenceSetOperations` (bullet 3, binary): product of two weakly measurable
correspondences into second-countable spaces is weakly measurable. -/
theorem isWeaklyMeasurable_prod {S X Y : Type*} [MeasurableSpace S]
    [TopologicalSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [SecondCountableTopology Y]
    {φ : S → Set X} {ψ : S → Set Y}
    (hφ : IsWeaklyMeasurable φ) (hψ : IsWeaklyMeasurable ψ) :
    IsWeaklyMeasurable (fun s ↦ φ s ×ˢ ψ s) := by
  rw [isWeaklyMeasurable_iff]
  intro W hW
  obtain ⟨BX, hBX_cnt, -, hBX_basis⟩ := TopologicalSpace.exists_countable_basis X
  obtain ⟨BY, hBY_cnt, -, hBY_basis⟩ := TopologicalSpace.exists_countable_basis Y
  have : Countable {u : Set X // u ∈ BX} := hBX_cnt.to_subtype
  have : Countable {v : Set Y // v ∈ BY} := hBY_cnt.to_subtype
  let I := {p : {u : Set X // u ∈ BX} × {v : Set Y // v ∈ BY} //
    (p.1 : Set X) ×ˢ (p.2 : Set Y) ⊆ W}
  have : Countable I := Subtype.countable
  have hW_eq : W = ⋃ p : I, (p.1.1 : Set X) ×ˢ (p.1.2 : Set Y) := by
    ext ⟨x, y⟩
    simp only [Set.mem_iUnion, Set.mem_prod]
    constructor
    · intro hxy
      obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := isOpen_prod_iff.mp hW x y hxy
      obtain ⟨u, huB, hxu, huU⟩ := hBX_basis.mem_nhds_iff.mp (hU.mem_nhds hxU)
      obtain ⟨v, hvB, hyv, hvV⟩ := hBY_basis.mem_nhds_iff.mp (hV.mem_nhds hyV)
      exact ⟨⟨(⟨u, huB⟩, ⟨v, hvB⟩), (Set.prod_mono huU hvV).trans hUV⟩, hxu, hyv⟩
    · rintro ⟨p, hx, hy⟩
      exact p.2 ⟨hx, hy⟩
  have hpre : lowerInverse (fun s ↦ φ s ×ˢ ψ s) W =
      ⋃ p : I, lowerInverse φ (p.1.1 : Set X) ∩ lowerInverse ψ (p.1.2 : Set Y) := by
    ext s
    simp only [mem_lowerInverse_iff, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hxφ, hyψ⟩, hxy⟩
      rw [hW_eq] at hxy
      obtain ⟨p, hxu, hyv⟩ := Set.mem_iUnion.mp hxy
      exact ⟨p, ⟨x, hxφ, hxu⟩, ⟨y, hyψ, hyv⟩⟩
    · rintro ⟨p, ⟨x, hxφ, hxu⟩, ⟨y, hyψ, hyv⟩⟩
      refine ⟨(x, y), ⟨hxφ, hyψ⟩, ?_⟩
      rw [hW_eq]
      exact Set.mem_iUnion.mpr ⟨p, hxu, hyv⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun p ↦
    ((isWeaklyMeasurable_iff.mp hφ) _ (hBX_basis.isOpen p.1.1.2)).inter
      ((isWeaklyMeasurable_iff.mp hψ) _ (hBY_basis.isOpen p.1.2.2))

/-- `LEM:correspondenceSetOperations` (bullet 3, finite product): finite product of weakly
measurable correspondences into second-countable spaces is weakly measurable. -/
theorem isWeaklyMeasurable_pi {S : Type*} {N : ℕ} {X : Fin N → Type*} [MeasurableSpace S]
    [∀ i, TopologicalSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    {φ : ∀ i : Fin N, S → Set (X i)} (hφ : ∀ i, IsWeaklyMeasurable (φ i)) :
    IsWeaklyMeasurable (fun s ↦ Set.univ.pi (fun i ↦ φ i s)) := by
  rw [isWeaklyMeasurable_iff]
  intro W hW
  have hB : ∀ i : Fin N, ∃ B : Set (Set (X i)), B.Countable ∧ IsTopologicalBasis B := fun i ↦ by
    obtain ⟨B, hBc, -, hBb⟩ := TopologicalSpace.exists_countable_basis (X i)
    exact ⟨B, hBc, hBb⟩
  choose B hB_cnt hB_basis using hB
  have : ∀ i, Countable {u : Set (X i) // u ∈ B i} := fun i ↦ (hB_cnt i).to_subtype
  let I := {u : ∀ i : Fin N, {v : Set (X i) // v ∈ B i} //
    Set.univ.pi (fun i ↦ (u i : Set (X i))) ⊆ W}
  have : Countable I := Subtype.countable
  have hW_eq : W = ⋃ u : I, Set.univ.pi (fun i ↦ (u.1 i : Set (X i))) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hxW
      obtain ⟨J, V, hV, hVW⟩ := isOpen_pi_iff.mp hW x hxW
      have hpick : ∀ i : Fin N, ∃ v : {v : Set (X i) // v ∈ B i},
          x i ∈ (v : Set (X i)) ∧ (v : Set (X i)) ⊆ if i ∈ J then V i else Set.univ := by
        intro i
        by_cases hi : i ∈ J
        · obtain ⟨v, hvB, hxv, hvV⟩ := (hB_basis i).mem_nhds_iff.mp
            ((hV i hi).1.mem_nhds (hV i hi).2)
          exact ⟨⟨v, hvB⟩, hxv, by simpa [hi] using hvV⟩
        · obtain ⟨v, hvB, hxv, _⟩ := (hB_basis i).mem_nhds_iff.mp
            (isOpen_univ.mem_nhds (mem_univ _))
          exact ⟨⟨v, hvB⟩, hxv, by simp [hi]⟩
      choose v hxv hvsub using hpick
      refine ⟨⟨v, fun y hy ↦ hVW fun i hi ↦ ?_⟩, hxv⟩
      have hmem := hvsub i (hy i trivial)
      simpa [Finset.mem_coe.mp hi] using hmem
    · rintro ⟨u, hx⟩
      exact u.2 fun i _ ↦ hx i
  have hpre : lowerInverse (fun s ↦ Set.univ.pi (fun i ↦ φ i s)) W =
      ⋃ u : I, ⋂ i : Fin N, lowerInverse (φ i) (u.1 i : Set (X i)) := by
    ext s
    simp only [mem_lowerInverse_iff, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨x, hxφ, hxW⟩
      rw [hW_eq] at hxW
      obtain ⟨u, hxu⟩ := Set.mem_iUnion.mp hxW
      exact ⟨u, fun i ↦ ⟨x i, hxφ i trivial, hxu i trivial⟩⟩
    · rintro ⟨u, hu⟩
      choose x hxφ hxu using hu
      refine ⟨x, fun i _ ↦ hxφ i, ?_⟩
      rw [hW_eq]
      exact Set.mem_iUnion.mpr ⟨u, fun i _ ↦ hxu i⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun u ↦ MeasurableSet.iInter fun i ↦
    (isWeaklyMeasurable_iff.mp (hφ i)) _ ((hB_basis i).isOpen (u.1 i).2)

/-- `LEM:correspondenceSetOperations` (bullet 4, weak): countable union preserves weak
measurability. -/
theorem isWeaklyMeasurable_iUnion {S X : Type*} [MeasurableSpace S] [TopologicalSpace X]
    {φ : ℕ → S → Set X} (hφ : ∀ n, IsWeaklyMeasurable (φ n)) :
    IsWeaklyMeasurable (fun s ↦ ⋃ n, φ n s) := by
  rw [isWeaklyMeasurable_iff]
  intro U hU
  have hpre : lowerInverse (fun s ↦ ⋃ n, φ n s) U = ⋃ n, lowerInverse (φ n) U := by
    ext s
    simp only [mem_lowerInverse_iff, Set.mem_iUnion, Set.iUnion_inter, Set.nonempty_iUnion]
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (isWeaklyMeasurable_iff.mp (hφ n)) U hU

/-- `LEM:correspondenceSetOperations` (bullet 4, closed): countable union preserves closed-set
measurability. -/
theorem isClosedMeasurable_iUnion {S X : Type*} [MeasurableSpace S] [TopologicalSpace X]
    {φ : ℕ → S → Set X} (hφ : ∀ n, IsClosedMeasurable (φ n)) :
    IsClosedMeasurable (fun s ↦ ⋃ n, φ n s) := by
  rw [isClosedMeasurable_iff]
  intro F hF
  have hpre : lowerInverse (fun s ↦ ⋃ n, φ n s) F = ⋃ n, lowerInverse (φ n) F := by
    ext s
    simp only [mem_lowerInverse_iff, Set.mem_iUnion, Set.iUnion_inter, Set.nonempty_iUnion]
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (isClosedMeasurable_iff.mp (hφ n)) F hF

/-- `LEM:correspondenceSetOperations` (bullet 5, general Polish space): countable intersection of
closed-valued closed-measurable correspondences with at least one compact value per point is
closed-measurable. -/
theorem isClosedMeasurable_iInter_of_isClosed_of_exists_isCompact {S X : Type*} [MeasurableSpace S]
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    {φ : ℕ → S → Set X} (hφ : ∀ n, IsClosedMeasurable (φ n))
    (hcl : ∀ n s, IsClosed (φ n s)) (hcomp : ∀ s, ∃ k, IsCompact (φ k s)) :
    IsClosedMeasurable (fun s ↦ ⋂ n, φ n s) := by
  rw [isClosedMeasurable_iff]
  intro F hF
  rcases isEmpty_or_nonempty X with _ | _
  · have : F = ∅ := Set.eq_empty_of_isEmpty F
    subst this; simp [lowerInverse_def]
  · let d : ℕ → X := denseSeq X
    have hd : DenseRange d := denseRange_denseSeq X
    have hcomp_meas : ∀ k : ℕ, MeasurableSet {s : S | IsCompact (φ k s)} := fun k ↦ by
      have heq : {s : S | IsCompact (φ k s)} =
          ⋂ m : ℕ, ⋃ J : Finset ℕ,
            (lowerInverse (φ k) (⋃ j ∈ J, Metric.closedBall (d j) ((m : ℝ) + 1)⁻¹)ᶜ)ᶜ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_compl_iff,
          mem_lowerInverse_iff, Set.not_nonempty_iff_eq_empty, inter_compl_eq_empty_iff]
        constructor
        · intro hK m
          have hcov : φ k s ⊆ ⋃ j : ℕ, Metric.ball (d j) ((m : ℝ) + 1)⁻¹ := fun x _ ↦ by
            obtain ⟨j, hj⟩ := hd.exists_dist_lt x (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹)
            exact Set.mem_iUnion.mpr ⟨j, by simpa [Metric.mem_ball, dist_comm] using hj⟩
          obtain ⟨J, hJ⟩ := hK.elim_finite_subcover (fun j ↦ Metric.ball (d j) ((m : ℝ) + 1)⁻¹)
            (fun _ ↦ Metric.isOpen_ball) hcov
          exact ⟨J, hJ.trans (Set.iUnion₂_mono fun _ _ ↦ Metric.ball_subset_closedBall)⟩
        · intro htb
          refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, (hcl k s).isComplete⟩
          rw [Metric.totallyBounded_iff]
          intro ε hε
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
          obtain ⟨J, hJ⟩ := htb m
          refine ⟨d '' (J : Set ℕ), J.finite_toSet.image d, ?_⟩
          intro x hx
          obtain ⟨j, hjJ, hxj⟩ := Set.mem_iUnion₂.mp (hJ hx)
          refine Set.mem_iUnion₂.mpr ⟨d j, ⟨j, hjJ, rfl⟩, ?_⟩
          rw [Metric.mem_ball]
          have hxj' : dist x (d j) ≤ ((m : ℝ) + 1)⁻¹ := Metric.mem_closedBall.mp hxj
          have : ((m : ℝ) + 1)⁻¹ < ε / 2 := by simpa [one_div] using hm
          linarith
      rw [heq]
      refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun J ↦ ?_
      have hopen : IsOpen (⋃ j ∈ J, Metric.closedBall (d j) ((m : ℝ) + 1)⁻¹)ᶜ :=
        (J.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall).isOpen_compl
      exact ((isWeaklyMeasurable_iff.mp
        (isWeaklyMeasurable_of_isClosedMeasurable (hφ k))) _ hopen).compl
    let rad : ℕ → ℝ := fun q ↦ ((q : ℝ) + 1)⁻¹
    let finEmpty (k N : ℕ) : Set S :=
      ⋃ J : Finset (ℕ × ℕ),
        (lowerInverse (φ k) (⋃ p ∈ J, Metric.ball (d p.1) (rad p.2))ᶜ)ᶜ ∩
        ⋂ p ∈ J,
          ((lowerInverse (fun _ : S ↦ F) (Metric.closedBall (d p.1) (rad p.2)))ᶜ ∪
            ⋃ i ≤ N, (lowerInverse (φ i) (Metric.closedBall (d p.1) (rad p.2)))ᶜ)
    have hfinEmpty_meas : ∀ k N, MeasurableSet (finEmpty k N) := fun k N ↦ by
      refine MeasurableSet.iUnion fun J ↦ ?_
      have hcl_cov : IsClosed (⋃ p ∈ J, Metric.ball (d p.1) (rad p.2))ᶜ :=
        (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).isClosed_compl
      refine ((hφ k _ hcl_cov).compl).inter (MeasurableSet.biInter J.countable_toSet fun p _ ↦ ?_)
      have hconst : MeasurableSet
          (lowerInverse (fun _ : S ↦ F) (Metric.closedBall (d p.1) (rad p.2))) := by
        by_cases hne : (F ∩ Metric.closedBall (d p.1) (rad p.2)).Nonempty
        · convert MeasurableSet.univ; ext s; simp [hne]
        · convert MeasurableSet.empty; ext s; simp [hne]
      exact hconst.compl.union (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦
        (hφ i _ Metric.isClosed_closedBall).compl)
    have hfinEmpty_iff : ∀ k N s, IsCompact (φ k s) →
        (s ∈ finEmpty k N ↔ (φ k s ∩ (⋂ i ≤ N, φ i s) ∩ F) = ∅) := fun k N s hK ↦ by
      simp only [finEmpty, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff,
        mem_lowerInverse_iff, Set.not_nonempty_iff_eq_empty, inter_compl_eq_empty_iff,
        Set.mem_iInter, Set.mem_union]
      constructor
      · rintro ⟨J, hcov, hmiss⟩
        rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨⟨hxk, hxi⟩, hxF⟩
        obtain ⟨p, hpJ, hxp⟩ := Set.mem_iUnion₂.mp (hcov hxk)
        have hxp_cl : x ∈ Metric.closedBall (d p.1) (rad p.2) := Metric.ball_subset_closedBall hxp
        rcases hmiss p hpJ with hFmiss | ⟨i, hiN, himiss⟩
        · exact Set.eq_empty_iff_forall_notMem.mp hFmiss x ⟨hxF, hxp_cl⟩
        · exact Set.eq_empty_iff_forall_notMem.mp himiss x
            ⟨Set.mem_iInter₂.mp hxi i hiN, hxp_cl⟩
      · intro hempty
        have hpt : ∀ x ∈ φ k s, ∃ p : ℕ × ℕ, x ∈ Metric.ball (d p.1) (rad p.2) ∧
            (F ∩ Metric.closedBall (d p.1) (rad p.2) = ∅ ∨
              ∃ i ≤ N, φ i s ∩ Metric.closedBall (d p.1) (rad p.2) = ∅) := fun x hxk ↦ by
          have hnot : ¬ (x ∈ (⋂ i ≤ N, φ i s) ∧ x ∈ F) := fun ⟨h1, h2⟩ ↦
            Set.eq_empty_iff_forall_notMem.mp hempty x ⟨⟨hxk, h1⟩, h2⟩
          by_cases hxF : x ∈ F
          · have hnoti : ¬ (∀ i ≤ N, x ∈ φ i s) := fun h ↦ hnot ⟨Set.mem_iInter₂.mpr h, hxF⟩
            push Not at hnoti
            obtain ⟨i, hiN, hxi⟩ := hnoti
            obtain ⟨r, hrpos, hrdisj⟩ := Metric.isOpen_iff.mp (hcl i s).isOpen_compl x hxi
            obtain ⟨q, hq⟩ := exists_nat_one_div_lt (half_pos hrpos)
            have hrad : rad q < r / 2 := by simpa [rad, one_div] using hq
            obtain ⟨j, hj⟩ := hd.exists_dist_lt x (by positivity : (0 : ℝ) < rad q)
            refine ⟨(j, q), by simpa [Metric.mem_ball, dist_comm] using hj, Or.inr ⟨i, hiN, ?_⟩⟩
            rw [Set.eq_empty_iff_forall_notMem]
            rintro y ⟨hyi, hycl⟩
            have hxy : dist y x < r := by
              have h1 : dist y (d j) ≤ rad q := Metric.mem_closedBall.mp hycl
              have h2 : dist (d j) x < rad q := by simpa [dist_comm] using hj
              linarith [dist_triangle y (d j) x]
            exact hrdisj (Metric.mem_ball.mpr hxy) hyi
          · obtain ⟨r, hrpos, hrdisj⟩ := Metric.isOpen_iff.mp hF.isOpen_compl x hxF
            obtain ⟨q, hq⟩ := exists_nat_one_div_lt (half_pos hrpos)
            have hrad : rad q < r / 2 := by simpa [rad, one_div] using hq
            obtain ⟨j, hj⟩ := hd.exists_dist_lt x (by positivity : (0 : ℝ) < rad q)
            refine ⟨(j, q), by simpa [Metric.mem_ball, dist_comm] using hj, Or.inl ?_⟩
            rw [Set.eq_empty_iff_forall_notMem]
            rintro y ⟨hyF, hycl⟩
            have hxy : dist y x < r := by
              have h1 : dist y (d j) ≤ rad q := Metric.mem_closedBall.mp hycl
              have h2 : dist (d j) x < rad q := by simpa [dist_comm] using hj
              linarith [dist_triangle y (d j) x]
            exact hrdisj (Metric.mem_ball.mpr hxy) hyF
        let Pset : Set (ℕ × ℕ) := {p : ℕ × ℕ |
          F ∩ Metric.closedBall (d p.1) (rad p.2) = ∅ ∨
            ∃ i ≤ N, φ i s ∩ Metric.closedBall (d p.1) (rad p.2) = ∅}
        have hcov : φ k s ⊆ ⋃ p ∈ Pset, Metric.ball (d p.1) (rad p.2) := fun x hxk ↦ by
          obtain ⟨p, hxp, hp⟩ := hpt x hxk
          exact Set.mem_iUnion₂.mpr ⟨p, hp, hxp⟩
        obtain ⟨Jset, hJsub, hJfin, hJcov⟩ := hK.elim_finite_subcover_image
          (fun p _ ↦ Metric.isOpen_ball) hcov
        refine ⟨hJfin.toFinset, ?_, fun p hpJ ↦ by
          simpa [Pset] using hJsub (hJfin.mem_toFinset.mp hpJ)⟩
        intro x hxk
        obtain ⟨p, hpJ, hxp⟩ := Set.mem_iUnion₂.mp (hJcov hxk)
        exact Set.mem_iUnion₂.mpr ⟨p, hJfin.mem_toFinset.mpr hpJ, hxp⟩
    have hmain : lowerInverse (fun s ↦ ⋂ n, φ n s) F =
        ⋃ k : ℕ, {s : S | IsCompact (φ k s)} ∩ ⋂ N : ℕ, (finEmpty k N)ᶜ := by
      ext s
      simp only [mem_lowerInverse_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · rintro ⟨x, hxall, hxF⟩
        obtain ⟨k, hK⟩ := hcomp s
        refine ⟨k, hK, fun N hmem ↦ ?_⟩
        rw [hfinEmpty_iff k N s hK] at hmem
        exact Set.eq_empty_iff_forall_notMem.mp hmem x
          ⟨⟨Set.mem_iInter.mp hxall k, Set.mem_iInter₂.mpr fun i _ ↦ Set.mem_iInter.mp hxall i⟩,
            hxF⟩
      · rintro ⟨k, hK, hnonempty⟩
        have hne_fin : ∀ N : ℕ, (φ k s ∩ (⋂ i ≤ N, φ i s) ∩ F).Nonempty := fun N ↦ by
          rw [Set.nonempty_iff_ne_empty]
          intro hempty
          exact hnonempty N ((hfinEmpty_iff k N s hK).mpr hempty)
        have hcl_le : ∀ N : ℕ, IsClosed (⋂ i ≤ N, φ i s) := fun N ↦
          isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ hcl i s
        have hK0 : IsCompact (φ k s ∩ (⋂ i ≤ 0, φ i s) ∩ F) :=
          (hK.inter_right (hcl_le 0)).inter_right hF
        obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          (fun N ↦ φ k s ∩ (⋂ i ≤ N, φ i s) ∩ F)
          (fun N ↦ by
            intro y ⟨⟨hyk, hyi⟩, hyF⟩
            exact ⟨⟨hyk, Set.mem_iInter₂.mpr fun i hi ↦
              Set.mem_iInter₂.mp hyi i (Nat.le_succ_of_le hi)⟩, hyF⟩)
          hne_fin hK0
          (fun N ↦ ((hcl k s).inter (hcl_le N)).inter hF)
        have hx0 := Set.mem_iInter.mp hx 0
        refine ⟨x, Set.mem_iInter.mpr fun n ↦ ?_, hx0.2⟩
        exact Set.mem_iInter₂.mp (Set.mem_iInter.mp hx n).1.2 n le_rfl
    rw [hmain]
    exact MeasurableSet.iUnion fun k ↦ (hcomp_meas k).inter
      (MeasurableSet.iInter fun N ↦ (hfinEmpty_meas k N).compl)

/-- `LEM:correspondenceSetOperations` (bullet 5, proper metric space): countable intersection of
closed-valued weakly measurable correspondences in a proper space (such as finite-dim $H$) is
closed-measurable. -/
theorem isClosedMeasurable_iInter_of_isWeaklyMeasurable_of_isClosed_properSpace {S X : Type*}
    [MeasurableSpace S] [MetricSpace X] [ProperSpace X]
    {φ : ℕ → S → Set X} (hφ : ∀ n, IsWeaklyMeasurable (φ n))
    (hcl : ∀ n s, IsClosed (φ n s)) (hcomp : ∀ s, ∃ k, IsCompact (φ k s)) :
    IsClosedMeasurable (fun s ↦ ⋂ n, φ n s) :=
  isClosedMeasurable_iInter_of_isClosed_of_exists_isCompact
    (fun n ↦ isClosedMeasurable_of_isWeaklyMeasurable_of_isClosed_properSpace (hcl n) (hφ n))
    hcl hcomp

/-- `LEM:correspondenceSetOperations` (bullet 5, compact-valued): countable intersection of
compact-valued weakly measurable correspondences into a Polish metric space is closed-measurable. -/
theorem isClosedMeasurable_iInter_of_isWeaklyMeasurable_of_isCompact {S X : Type*}
    [MeasurableSpace S] [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    {φ : ℕ → S → Set X} (hφ : ∀ n, IsWeaklyMeasurable (φ n))
    (hcomp : ∀ n s, IsCompact (φ n s)) :
    IsClosedMeasurable (fun s ↦ ⋂ n, φ n s) :=
  isClosedMeasurable_iInter_of_isClosed_of_exists_isCompact
    (fun n ↦ isClosedMeasurable_of_isWeaklyMeasurable_of_isCompact (hcomp n) (hφ n))
    (fun n s ↦ (hcomp n s).isClosed) (fun s ↦ ⟨0, hcomp 0 s⟩)

end SetOperations

end Papers.arxiv_2606_03383

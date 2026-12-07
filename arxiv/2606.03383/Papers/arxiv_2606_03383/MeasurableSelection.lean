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

public import Papers.arxiv_2606_03383.Correspondences
public import PaperLib.MeasureTheory.Constructions.MeasurableProjection
public import PaperLib.MeasureTheory.Constructions.BergeMaximum
public import PaperLib.MeasureTheory.Constructions.CaratheodoryJoint
public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Topology.Hyperspace.Vietoris

/-!
# Measurable Selection, Hyperspace Equivalences, and Maximum Theorem (Appendix A, Part 2)

Formalizes `LEM:correspondenceOpenSet`, `THM:measurabilityViaDistanceFunction`,
`THM:measurableGraph`, `THM:correspondenceEquivalences` (with `ConvexBody` equivalences),
`THM:measurableMaximumTheorem`, `LEM:convexCombinationConstantMeasurable`, and inclusion
measurability (`EQ:correspondenceInclusionMeasurable`, complete-space graph projections) from
Appendix A and Appendix B of Kaiser–Sutter (`arXiv:2606.03383`).
-/

public section

namespace Papers.arxiv_2606_03383

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology Pointwise

private lemma inter_compl_eq_empty_iff' {α : Type*} {A B : Set α} :
    A ∩ Bᶜ = ∅ ↔ A ⊆ B := by
  rw [← Set.sdiff_eq, Set.sdiff_eq_empty]

section CaratheodoryAndDistance

/-- `LEM:correspondenceOpenSet`: for a Carathéodory map $f : S \times X \to Y$ into a space with
open sets measurable and an open set $G \subseteq Y$, $s \mapsto \{x \in X \mid f(s, x) \in G\}$
is closed-measurable (and hence weakly measurable). -/
theorem isClosedMeasurable_preimage_open_of_isCaratheodory {S X Y : Type*}
    [MeasurableSpace S] [TopologicalSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : S → X → Y} (hf : IsCaratheodory f) {G : Set Y} (hG : IsOpen G) :
    IsClosedMeasurable (fun s ↦ {x : X | f s x ∈ G}) := by
  obtain ⟨hf_meas, hf_cont⟩ := isCaratheodory_iff.mp hf
  rw [isClosedMeasurable_iff]
  intro F _hF
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp [lowerInverse_def]
  · have : Nonempty F := hFne.to_subtype
    obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq F
    have heq : lowerInverse (fun s ↦ {x : X | f s x ∈ G}) F =
        ⋃ n : ℕ, (fun s ↦ f s (q n).1) ⁻¹' G := by
      ext s
      simp only [mem_lowerInverse_iff, Set.mem_iUnion, Set.mem_preimage]
      constructor
      · rintro ⟨x, hxG, hxF⟩
        have hopen_sub : IsOpen {y : F | f s y.1 ∈ G} :=
          hG.preimage ((hf_cont s).comp continuous_subtype_val)
        obtain ⟨n, hnG⟩ := hq.exists_mem_open hopen_sub ⟨⟨x, hxF⟩, hxG⟩
        exact ⟨n, hnG⟩
      · rintro ⟨n, hnG⟩
        exact ⟨(q n).1, hnG, (q n).2⟩
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦ (hf_meas (q n).1) hG.measurableSet

/-- Weak-measurability corollary of `isClosedMeasurable_preimage_open_of_isCaratheodory`. -/
theorem isWeaklyMeasurable_preimage_open_of_isCaratheodory {S X Y : Type*}
    [MeasurableSpace S] [MetricSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : S → X → Y} (hf : IsCaratheodory f) {G : Set Y} (hG : IsOpen G) :
    IsWeaklyMeasurable (fun s ↦ {x : X | f s x ∈ G}) :=
  isWeaklyMeasurable_of_isClosedMeasurable
    (isClosedMeasurable_preimage_open_of_isCaratheodory hf hG)

/-- `THM:measurabilityViaDistanceFunction`: a nonempty-valued correspondence into a separable
metric space is weakly measurable iff its distance function $(s, x) \mapsto d_X(x, \varphi(s))$ is
Carathéodory. -/
theorem isWeaklyMeasurable_iff_isCaratheodory_infDist {S X : Type*}
    [MeasurableSpace S] [MetricSpace X] [SeparableSpace X]
    {φ : S → Set X} (hne : ∀ s, (φ s).Nonempty) :
    IsWeaklyMeasurable φ ↔ IsCaratheodory (fun s x ↦ Metric.infDist x (φ s)) := by
  constructor
  · intro hφ
    rw [isCaratheodory_iff]
    refine ⟨fun x ↦ ?_, fun s ↦ Metric.continuous_infDist_pt (φ s)⟩
    refine measurable_of_Iio fun r ↦ ?_
    have heq : (fun s ↦ Metric.infDist x (φ s)) ⁻¹' Set.Iio r =
        lowerInverse φ (Metric.ball x r) := by
      ext s
      simp only [Set.mem_preimage, Set.mem_Iio, mem_lowerInverse_iff,
        Metric.infDist_lt_iff (hne s), Set.Nonempty, Set.mem_inter_iff, Metric.mem_ball,
        dist_comm]
    rw [heq]
    exact (isWeaklyMeasurable_iff.mp hφ) _ Metric.isOpen_ball
  · intro hcar
    obtain ⟨hcar_meas, _⟩ := isCaratheodory_iff.mp hcar
    rw [isWeaklyMeasurable_iff]
    intro U hU
    rcases isEmpty_or_nonempty X with _ | _
    · have : U = ∅ := Set.eq_empty_of_isEmpty U
      subst this; simp [lowerInverse_def]
    · let d : ℕ → X := denseSeq X
      have hd : DenseRange d := denseRange_denseSeq X
      let I := {p : ℕ × ℕ // Metric.ball (d p.1) ((p.2 : ℝ) + 1)⁻¹ ⊆ U}
      have : Countable I := Subtype.countable
      have hU_eq : U = ⋃ p : I, Metric.ball (d p.1.1) ((p.1.2 : ℝ) + 1)⁻¹ := by
        ext x
        simp only [Set.mem_iUnion]
        constructor
        · intro hxU
          obtain ⟨r, hrpos, hrU⟩ := Metric.isOpen_iff.mp hU x hxU
          obtain ⟨q, hq⟩ := exists_nat_one_div_lt (half_pos hrpos)
          have hrad : ((q : ℝ) + 1)⁻¹ < r / 2 := by simpa [one_div] using hq
          obtain ⟨j, hj⟩ := hd.exists_dist_lt x (by positivity : (0 : ℝ) < ((q : ℝ) + 1)⁻¹)
          refine ⟨⟨(j, q), fun y hy ↦ hrU (Metric.mem_ball.mpr ?_)⟩,
            by simpa [Metric.mem_ball, dist_comm] using hj⟩
          have hy' : dist y (d j) < ((q : ℝ) + 1)⁻¹ := Metric.mem_ball.mp hy
          have hj' : dist (d j) x < ((q : ℝ) + 1)⁻¹ := by simpa [dist_comm] using hj
          linarith [dist_triangle y (d j) x]
        · rintro ⟨p, hxp⟩
          exact p.2 hxp
      have hpre : lowerInverse φ U =
          ⋃ p : I, (fun s ↦ Metric.infDist (d p.1.1) (φ s)) ⁻¹' Set.Iio ((p.1.2 : ℝ) + 1)⁻¹ := by
        ext s
        simp only [mem_lowerInverse_iff, Set.mem_iUnion, Set.mem_preimage, Set.mem_Iio,
          Metric.infDist_lt_iff (hne s)]
        constructor
        · rintro ⟨x, hxφ, hxU⟩
          rw [hU_eq] at hxU
          obtain ⟨p, hxp⟩ := Set.mem_iUnion.mp hxU
          exact ⟨p, x, hxφ, by simpa [Metric.mem_ball, dist_comm] using hxp⟩
        · rintro ⟨p, x, hxφ, hxd⟩
          refine ⟨x, hxφ, ?_⟩
          rw [hU_eq]
          exact Set.mem_iUnion.mpr ⟨p, by simpa [Metric.mem_ball, dist_comm] using hxd⟩
      rw [hpre]
      exact MeasurableSet.iUnion fun p ↦ (hcar_meas (d p.1.1)) measurableSet_Iio

/-- `THM:measurableGraph`: for a weakly measurable correspondence into a separable Polish Borel
space, the closure correspondence has a measurable graph in $\Sigma_S \otimes \mathcal{B}(X)$. -/
theorem measurableSet_graph_closure_of_isWeaklyMeasurable {S X : Type*}
    [MeasurableSpace S] [TopologicalSpace X] [PseudoMetrizableSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {φ : S → Set X} (hφ : IsWeaklyMeasurable φ) :
    MeasurableSet (SetValuedMap.graph (fun s ↦ closure (φ s))) := by
  have hcl : IsEffrosMeasurable (fun s ↦ closure (φ s)) := by
    rw [← isWeaklyMeasurable_def]
    exact isWeaklyMeasurable_closure_iff.mpr hφ
  exact hcl.measurableSet_graph fun _ ↦ isClosed_closure

end CaratheodoryAndDistance

section HyperspaceEquivalences

/-- `THM:correspondenceEquivalences`: for a nonempty compact-valued correspondence into a separable
metric space, weak measurability, closed measurability, and Borel measurability into
`NonemptyCompacts X` are equivalent. -/
theorem isWeaklyMeasurable_tfae_nonemptyCompacts {S X : Type*}
    [MeasurableSpace S] [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace (NonemptyCompacts X)] [BorelSpace (NonemptyCompacts X)]
    (φ : S → NonemptyCompacts X) :
    List.TFAE [IsWeaklyMeasurable (fun s ↦ (φ s : Set X)),
      IsClosedMeasurable (fun s ↦ (φ s : Set X)),
      Measurable φ] := by
  tfae_have 1 → 2 := isClosedMeasurable_of_isWeaklyMeasurable_of_isCompact fun s ↦ (φ s).isCompact
  tfae_have 2 → 1 := isWeaklyMeasurable_of_isClosedMeasurable
  tfae_have 3 → 1 := fun hmeas ↦ by
    rw [isWeaklyMeasurable_iff]
    intro U hU
    have heq : lowerInverse (fun s ↦ (φ s : Set X)) U = φ ⁻¹' NonemptyCompacts.vietorisLower U := by
      ext s; simp
    rw [heq]
    exact hmeas (NonemptyCompacts.isOpen_vietorisLower hU).measurableSet
  tfae_have 2 → 3 := fun hcl ↦ by
    have hweak := isWeaklyMeasurable_of_isClosedMeasurable hcl
    obtain ⟨BX, hBX_cnt, -, hBX_basis⟩ := TopologicalSpace.exists_countable_basis X
    have : Countable {u : Set X // u ∈ BX} := hBX_cnt.to_subtype
    have hbasis := NonemptyCompacts.isTopologicalBasis_vietorisBasicBasis (X := X)
    refine measurable_of_isOpen fun W hW ↦ ?_
    let I := {p : (k : ℕ) × (Fin k → {u : Set X // u ∈ BX}) //
      NonemptyCompacts.vietorisBasic (fun j ↦ (p.2 j : Set X)) ⊆ W}
    have : Countable I := Subtype.countable
    have hW_eq : W = ⋃ p : I, NonemptyCompacts.vietorisBasic (fun j ↦ (p.1.2 j : Set X)) := by
      ext K
      simp only [Set.mem_iUnion]
      constructor
      · intro hKW
        obtain ⟨B, hBmem, hKB, hBW⟩ := hbasis.mem_nhds_iff.mp (hW.mem_nhds hKW)
        obtain ⟨m, _, V, hVopen, rfl⟩ := hBmem
        rw [NonemptyCompacts.mem_vietorisBasic_iff] at hKB
        have hcov_pt : ∀ x ∈ (K : Set X), ∃ j : Fin m, ∃ u : {u : Set X // u ∈ BX},
            x ∈ (u : Set X) ∧ (u : Set X) ⊆ V j := fun x hxK ↦ by
          obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hKB.1 hxK)
          obtain ⟨u, huB, hxu, huV⟩ := hBX_basis.mem_nhds_iff.mp ((hVopen j).mem_nhds hxj)
          exact ⟨j, ⟨u, huB⟩, hxu, huV⟩
        have hcov : (K : Set X) ⊆
            ⋃ u ∈ {u : {u : Set X // u ∈ BX} | ∃ j : Fin m, (u : Set X) ⊆ V j},
              (u : Set X) := fun x hxK ↦ by
          obtain ⟨j, u, hxu, huV⟩ := hcov_pt x hxK
          exact Set.mem_iUnion₂.mpr ⟨u, ⟨j, huV⟩, hxu⟩
        obtain ⟨Jset, hJsub, hJfin, hJcov⟩ := K.isCompact.elim_finite_subcover_image
          (fun u _ ↦ hBX_basis.isOpen u.2) hcov
        have hhit_pt : ∀ j : Fin m, ∃ u : {u : Set X // u ∈ BX},
            ((K : Set X) ∩ (u : Set X)).Nonempty ∧ (u : Set X) ⊆ V j := fun j ↦ by
          obtain ⟨x, hxK, hxV⟩ := hKB.2 j
          obtain ⟨u, huB, hxu, huV⟩ := hBX_basis.mem_nhds_iff.mp ((hVopen j).mem_nhds hxV)
          exact ⟨⟨u, huB⟩, ⟨x, hxK, hxu⟩, huV⟩
        choose uHit huHit_ne huHit_sub using hhit_pt
        classical
        let J : Finset {u : Set X // u ∈ BX} := hJfin.toFinset
        let Jpos : Finset {u : Set X // u ∈ BX} :=
          J.filter (fun u : {u : Set X // u ∈ BX} ↦ ((K : Set X) ∩ (u : Set X)).Nonempty)
        let eJ := Jpos.equivFin
        let k := Jpos.card + m
        let U : Fin k → {u : Set X // u ∈ BX} := fun i ↦
          if hi : i.1 < Jpos.card then (eJ.symm ⟨i.1, hi⟩).1
          else uHit ⟨i.1 - Jpos.card, by omega⟩
        have hKU : K ∈ NonemptyCompacts.vietorisBasic (fun i ↦ (U i : Set X)) := by
          rw [NonemptyCompacts.mem_vietorisBasic_iff]
          constructor
          · intro x hxK
            obtain ⟨u, huJset, hxu⟩ := Set.mem_iUnion₂.mp (hJcov hxK)
            have huJ : u ∈ J := hJfin.mem_toFinset.mpr huJset
            have huJpos : u ∈ Jpos := Finset.mem_filter.mpr ⟨huJ, ⟨x, hxK, hxu⟩⟩
            let idx := eJ ⟨u, huJpos⟩
            refine Set.mem_iUnion.mpr ⟨⟨idx.1, Nat.lt_add_right m idx.2⟩, ?_⟩
            have hUeq : U ⟨idx.1, Nat.lt_add_right m idx.2⟩ = u := by
              simp [U, idx.2, idx]
            rwa [hUeq]
          · intro i
            by_cases hi : i.1 < Jpos.card
            · simp only [U, hi, ↓reduceDIte]
              exact (Finset.mem_filter.mp (eJ.symm ⟨i.1, hi⟩).2).2
            · simp only [U, hi, ↓reduceDIte]
              exact huHit_ne ⟨i.1 - Jpos.card, by omega⟩
        have hUW : NonemptyCompacts.vietorisBasic (fun i ↦ (U i : Set X)) ⊆ W := by
          intro L hLU
          apply hBW
          rw [NonemptyCompacts.mem_vietorisBasic_iff] at hLU ⊢
          constructor
          · intro x hxL
            obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hLU.1 hxL)
            by_cases hi : i.1 < Jpos.card
            · simp only [U, hi, ↓reduceDIte] at hxi
              have huJ : (eJ.symm ⟨i.1, hi⟩).1 ∈ J :=
                (Finset.mem_filter.mp (eJ.symm ⟨i.1, hi⟩).2).1
              obtain ⟨j, hj⟩ := hJsub (hJfin.mem_toFinset.mp huJ)
              exact Set.mem_iUnion.mpr ⟨j, hj hxi⟩
            · simp only [U, hi, ↓reduceDIte] at hxi
              exact Set.mem_iUnion.mpr
                ⟨⟨i.1 - Jpos.card, by omega⟩, huHit_sub ⟨i.1 - Jpos.card, by omega⟩ hxi⟩
          · intro j
            have hlt : Jpos.card + j.1 < k := Nat.add_lt_add_left j.2 Jpos.card
            obtain ⟨x, hxL, hxU⟩ := hLU.2 ⟨Jpos.card + j.1, hlt⟩
            have hnot : ¬ (Jpos.card + j.1 < Jpos.card) := by omega
            simp only [U, hnot, ↓reduceDIte] at hxU
            have hsub : (⟨Jpos.card + j.1 - Jpos.card, by omega⟩ : Fin m) = j := by
              ext; simp
            rw [hsub] at hxU
            exact ⟨x, hxL, huHit_sub j hxU⟩
        exact ⟨⟨⟨k, U⟩, hUW⟩, hKU⟩
      · rintro ⟨p, hp⟩
        exact p.2 hp
    have hpre : φ ⁻¹' W = ⋃ p : I,
        (lowerInverse (fun s ↦ (φ s : Set X)) (⋃ j, (p.1.2 j : Set X))ᶜ)ᶜ ∩
        ⋂ j : Fin p.1.1, lowerInverse (fun s ↦ (φ s : Set X)) (p.1.2 j : Set X) := by
      ext s
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff,
        mem_lowerInverse_iff, Set.not_nonempty_iff_eq_empty, inter_compl_eq_empty_iff',
        Set.mem_iInter]
      constructor
      · intro hs
        rw [hW_eq] at hs
        obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hs
        rw [NonemptyCompacts.mem_vietorisBasic_iff] at hp
        exact ⟨p, hp⟩
      · rintro ⟨p, hp⟩
        rw [hW_eq]
        exact Set.mem_iUnion.mpr ⟨p, (NonemptyCompacts.mem_vietorisBasic_iff).mpr hp⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun p ↦ ?_
    have hcl_u : IsClosed (⋃ j, (p.1.2 j : Set X))ᶜ :=
      (isOpen_iUnion fun j ↦ hBX_basis.isOpen (p.1.2 j).2).isClosed_compl
    exact (((isClosedMeasurable_iff.mp hcl) _ hcl_u).compl).inter
      (MeasurableSet.iInter fun j ↦
        (isWeaklyMeasurable_iff.mp hweak) (p.1.2 j : Set X) (hBX_basis.isOpen (p.1.2 j).2))
  tfae_finish

/-- A map into `ConvexBody H` is Borel measurable iff the underlying correspondence is weakly
measurable. -/
theorem measurable_convexBody_iff_isWeaklyMeasurable {S H : Type*}
    [MeasurableSpace S] [NormedAddCommGroup H] [NormedSpace ℝ H] [SeparableSpace H]
    [MeasurableSpace (ConvexBody H)] [BorelSpace (ConvexBody H)]
    (D : S → ConvexBody H) :
    Measurable D ↔ IsWeaklyMeasurable (fun s ↦ (D s : Set H)) := by
  let _ : MeasurableSpace (NonemptyCompacts H) := borel (NonemptyCompacts H)
  have : BorelSpace (NonemptyCompacts H) := ⟨rfl⟩
  have hemb := ConvexBody.isClosedEmbedding_toNonemptyCompacts (V := H)
  have h1 : Measurable D ↔ Measurable (fun s ↦ (D s).toNonemptyCompacts) :=
    ⟨fun h ↦ hemb.continuous.measurable.comp h,
      fun h ↦ hemb.measurableEmbedding.measurable_comp_iff.mp h⟩
  rw [h1]
  have htfae := isWeaklyMeasurable_tfae_nonemptyCompacts (fun s ↦ (D s).toNonemptyCompacts)
  have hcoe : (fun s ↦ ((D s).toNonemptyCompacts : Set H)) = (fun s ↦ (D s : Set H)) := by
    funext s; exact ConvexBody.coe_toNonemptyCompacts (D s)
  rw [hcoe] at htfae
  exact htfae.out 3 1

/-- A map into `ConvexBody H` is Borel measurable iff the underlying correspondence is
closed-measurable. -/
theorem measurable_convexBody_iff_isClosedMeasurable {S H : Type*}
    [MeasurableSpace S] [NormedAddCommGroup H] [NormedSpace ℝ H] [SeparableSpace H]
    [MeasurableSpace (ConvexBody H)] [BorelSpace (ConvexBody H)]
    (D : S → ConvexBody H) :
    Measurable D ↔ IsClosedMeasurable (fun s ↦ (D s : Set H)) := by
  rw [measurable_convexBody_iff_isWeaklyMeasurable]
  exact ⟨isClosedMeasurable_of_isWeaklyMeasurable_of_isCompact fun s ↦ (D s).isCompact,
    isWeaklyMeasurable_of_isClosedMeasurable⟩

end HyperspaceEquivalences

section MeasurableMaximum

variable {S X : Type*} [MeasurableSpace S] [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X]

omit [CompleteSpace X] in
/-- Joint measurability of a Carathéodory function $g : S \times X \to \mathbb{R}$ on a Polish
metric space. -/
theorem measurable_uncurry_of_isCaratheodory {g : S → X → ℝ} (hg : IsCaratheodory g) :
    Measurable (Function.uncurry g) := by
  obtain ⟨hg_meas, hg_cont⟩ := isCaratheodory_iff.mp hg
  rcases isEmpty_or_nonempty X with _ | _
  · exact measurable_of_empty _
  · exact measurable_of_continuous_right_of_measurable_denseSeq (denseRange_denseSeq X)
      hg_cont (fun i ↦ hg_meas (denseSeq X i))

/-- `THM:measurableMaximumTheorem`: measurable optimal value function, measurable nonempty
compact-valued argmax correspondence, and existence of a measurable optimal selector for a
Carathéodory objective over a nonempty compact-valued weakly measurable correspondence. -/
theorem measurableMaximumTheorem {φ : S → Set X} {g : S → X → ℝ}
    (hne : ∀ s, (φ s).Nonempty) (hcomp : ∀ s, IsCompact (φ s))
    (hφ : IsWeaklyMeasurable φ) (hg : IsCaratheodory g) :
    Measurable (correspondenceSup φ g) ∧
    (∀ s, (argmaxCorrespondence φ g s).Nonempty ∧ IsCompact (argmaxCorrespondence φ g s)) ∧
    IsClosedMeasurable (argmaxCorrespondence φ g) ∧
    ∃ σ : S → X, Measurable σ ∧ ∀ s, σ s ∈ argmaxCorrespondence φ g s := by
  obtain ⟨_, hg_cont⟩ := isCaratheodory_iff.mp hg
  have hφ_eff : IsEffrosMeasurable φ := by rwa [← isWeaklyMeasurable_def]
  have hcl : ∀ s, IsClosed (φ s) := fun s ↦ (hcomp s).isClosed
  let τ : ℕ → S → X := castaingSeq hne hcl hφ_eff
  have hτ_meas : ∀ k, Measurable (τ k) := measurable_castaingSeq hne hcl hφ_eff
  have hτ_mem : ∀ k s, τ k s ∈ φ s := castaingSeq_mem hne hcl hφ_eff
  have hτ_dense : ∀ s, closure (Set.range (fun k ↦ τ k s)) = φ s :=
    closure_range_castaingSeq_eq hne hcl hφ_eff
  have hg_joint : Measurable (Function.uncurry g) := measurable_uncurry_of_isCaratheodory hg
  have hgτ_meas : ∀ k, Measurable (fun s ↦ g s (τ k s)) := fun k ↦
    hg_joint.comp (measurable_id.prodMk (hτ_meas k))
  have hm_eq : ∀ s, correspondenceSup φ g s = ⨆ k : ℕ, g s (τ k s) := fun s ↦ by
    have hbdd_img : BddAbove (g s '' φ s) :=
      ((hcomp s).image (hg_cont s)).bddAbove
    have hbdd_rng : BddAbove (Set.range fun k ↦ g s (τ k s)) :=
      hbdd_img.mono (by rintro _ ⟨k, rfl⟩; exact ⟨τ k s, hτ_mem k s, rfl⟩)
    apply le_antisymm
    · refine correspondenceSup_le_of_forall_le (hne s) fun x hx ↦ ?_
      rw [← hτ_dense s] at hx
      have hmem : g s x ∈ closure (g s '' Set.range (fun k ↦ τ k s)) :=
        image_closure_subset_closure_image (hg_cont s) ⟨x, hx, rfl⟩
      have hsub : g s '' Set.range (fun k ↦ τ k s) ⊆ Set.Iic (⨆ k : ℕ, g s (τ k s)) := by
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        exact le_ciSup hbdd_rng k
      exact isClosed_Iic.closure_subset_iff.mpr hsub hmem
    · exact ciSup_le fun k ↦
        le_correspondenceSup_of_mem (hcomp s) (hg_cont s).continuousOn (hτ_mem k s)
  have hm_meas : Measurable (correspondenceSup φ g) := by
    have : correspondenceSup φ g = fun s ↦ ⨆ k : ℕ, g s (τ k s) := funext hm_eq
    rw [this]
    exact Measurable.iSup hgτ_meas
  have harg_ne_comp : ∀ s, (argmaxCorrespondence φ g s).Nonempty ∧
      IsCompact (argmaxCorrespondence φ g s) := fun s ↦ by
    obtain ⟨x₀, hx₀, hmax⟩ := (hcomp s).exists_isMaxOn (hne s) (hg_cont s).continuousOn
    refine ⟨⟨x₀, hx₀, hmax⟩, ?_⟩
    have heq : argmaxCorrespondence φ g s =
        φ s ∩ (g s) ⁻¹' {correspondenceSup φ g s} := by
      ext x
      exact mem_argmaxCorrespondence_iff_eq_correspondenceSup (hcomp s) (hg_cont s).continuousOn
    rw [heq]
    exact (hcomp s).inter_right (isClosed_singleton.preimage (hg_cont s))
  have harg_clmeas : IsClosedMeasurable (argmaxCorrespondence φ g) := by
    rw [isClosedMeasurable_iff]
    intro F hF
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · simp [lowerInverse_def]
    · let G : ℕ → Set X := fun k ↦ {x : X | Metric.infDist x F < ((k : ℝ) + 1)⁻¹}
      have hG_open : ∀ k, IsOpen (G k) := fun k ↦
        isOpen_lt (Metric.continuous_infDist_pt F) continuous_const
      have heq : lowerInverse (argmaxCorrespondence φ g) F =
          ⋂ n : ℕ, ⋃ j : ℕ,
            ((τ j) ⁻¹' G n) ∩
            {s : S | correspondenceSup φ g s - ((n : ℝ) + 1)⁻¹ < g s (τ j s)} := by
        ext s
        simp only [mem_lowerInverse_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_preimage, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨x, hxarg, hxF⟩ n
          have hxφ : x ∈ φ s := hxarg.1
          have hgx : g s x = correspondenceSup φ g s :=
            eq_correspondenceSup_of_mem_argmaxCorrespondence (hcomp s)
              (hg_cont s).continuousOn hxarg
          let U := G n ∩ {y : X | correspondenceSup φ g s - ((n : ℝ) + 1)⁻¹ < g s y}
          have hU_open : IsOpen U := (hG_open n).inter
            (isOpen_lt continuous_const (hg_cont s))
          have hxU : x ∈ U := ⟨by
            change Metric.infDist x F < ((n : ℝ) + 1)⁻¹
            rw [Metric.infDist_zero_of_mem hxF]; positivity,
            by change correspondenceSup φ g s - ((n : ℝ) + 1)⁻¹ < g s x
               rw [hgx]; linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]⟩
          have hne_cl : (closure (Set.range (fun j ↦ τ j s)) ∩ U).Nonempty := by
            rw [hτ_dense s]; exact ⟨x, hxφ, hxU⟩
          obtain ⟨_, ⟨j, rfl⟩, hjU⟩ := (closure_inter_open_nonempty_iff hU_open).mp hne_cl
          exact ⟨j, hjU.1, hjU.2⟩
        · intro hall
          choose j hjG hjg using hall
          obtain ⟨x₀, hx₀φ, sub, hsub, hlim⟩ :=
            (hcomp s).tendsto_subseq (fun n ↦ hτ_mem (j n) s)
          have hx₀F : x₀ ∈ F := by
            rw [hF.mem_iff_infDist_zero hFne]
            have h1 : Tendsto (fun k ↦ Metric.infDist (τ (j (sub k)) s) F) atTop
                (𝓝 (Metric.infDist x₀ F)) :=
              (Metric.continuous_infDist_pt F).continuousAt.tendsto.comp hlim
            have h2 : Tendsto (fun k : ℕ ↦ ((sub k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp
                ((tendsto_natCast_atTop_atTop.comp hsub.tendsto_atTop).atTop_add tendsto_const_nhds)
            exact le_antisymm (le_of_tendsto_of_tendsto' h1 h2 fun k ↦ (hjG (sub k)).le)
              Metric.infDist_nonneg
          have hgx₀ : g s x₀ = correspondenceSup φ g s := by
            apply le_antisymm
            · exact le_correspondenceSup_of_mem (hcomp s) (hg_cont s).continuousOn hx₀φ
            · have h1 : Tendsto (fun k ↦ correspondenceSup φ g s - ((sub k : ℝ) + 1)⁻¹) atTop
                  (𝓝 (correspondenceSup φ g s - 0)) :=
                tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
                  ((tendsto_natCast_atTop_atTop.comp hsub.tendsto_atTop).atTop_add
                    tendsto_const_nhds))
              rw [sub_zero] at h1
              have h2 : Tendsto (fun k ↦ g s (τ (j (sub k)) s)) atTop (𝓝 (g s x₀)) :=
                (hg_cont s).continuousAt.tendsto.comp hlim
              exact le_of_tendsto_of_tendsto' h1 h2 fun k ↦ (hjg (sub k)).le
          refine ⟨x₀, ?_, hx₀F⟩
          exact (mem_argmaxCorrespondence_iff_eq_correspondenceSup
            (hcomp s) (hg_cont s).continuousOn).mpr ⟨hx₀φ, hgx₀⟩
      rw [heq]
      refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun j ↦ ?_
      exact ((hτ_meas j) (hG_open n).measurableSet).inter
        (measurableSet_lt (hm_meas.sub measurable_const) (hgτ_meas j))
  have harg_eff : IsEffrosMeasurable (argmaxCorrespondence φ g) := by
    rw [← isWeaklyMeasurable_def]
    exact isWeaklyMeasurable_of_isClosedMeasurable harg_clmeas
  obtain ⟨σ, hσ⟩ := exists_everywhereMeasurableSelection_of_isEffrosMeasurable
    (fun s ↦ (harg_ne_comp s).1) (fun s ↦ (harg_ne_comp s).2.isClosed) harg_eff
  exact ⟨hm_meas, harg_ne_comp, harg_clmeas, ⟨σ, hσ.1, hσ.2⟩⟩

end MeasurableMaximum

section PiecewiseAndInclusion

/-- `LEM:convexCombinationConstantMeasurable` (piecewise indicator form): switching between a
closed-measurable correspondence $\varphi$ on a measurable set $A$ and a constant set $G$ outside
$A$ preserves closed-set measurability. -/
theorem isClosedMeasurable_ite_const {S X : Type*} [MeasurableSpace S] [TopologicalSpace X]
    {φ : S → Set X} (hφ : IsClosedMeasurable φ) {A : Set S} (hA : MeasurableSet A) (G : Set X)
    [DecidablePred (· ∈ A)] :
    IsClosedMeasurable (fun s ↦ if s ∈ A then φ s else G) := by
  classical
  rw [isClosedMeasurable_iff]
  intro F hF
  have heq : lowerInverse (fun s ↦ if s ∈ A then φ s else G) F =
      (lowerInverse φ F ∩ A) ∪ (if (G ∩ F).Nonempty then Aᶜ else ∅) := by
    ext s
    by_cases hs : s ∈ A
    · simp [hs]
    · by_cases hGF : (G ∩ F).Nonempty <;> simp [hs, hGF]
  rw [heq]
  refine (((isClosedMeasurable_iff.mp hφ) F hF).inter hA).union ?_
  split_ifs
  · exact hA.compl
  · exact MeasurableSet.empty

/-- `LEM:convexCombinationConstantMeasurable` (weakly measurable variant). -/
theorem isWeaklyMeasurable_ite_const {S X : Type*} [MeasurableSpace S] [TopologicalSpace X]
    {φ : S → Set X} (hφ : IsWeaklyMeasurable φ) {A : Set S} (hA : MeasurableSet A) (G : Set X)
    [DecidablePred (· ∈ A)] :
    IsWeaklyMeasurable (fun s ↦ if s ∈ A then φ s else G) := by
  classical
  rw [isWeaklyMeasurable_iff]
  intro U hU
  have heq : lowerInverse (fun s ↦ if s ∈ A then φ s else G) U =
      (lowerInverse φ U ∩ A) ∪ (if (G ∩ U).Nonempty then Aᶜ else ∅) := by
    ext s
    by_cases hs : s ∈ A
    · simp [hs]
    · by_cases hGU : (G ∩ U).Nonempty <;> simp [hs, hGU]
  rw [heq]
  refine (((isWeaklyMeasurable_iff.mp hφ) U hU).inter hA).union ?_
  split_ifs
  · exact hA.compl
  · exact MeasurableSet.empty

/-- `EQ:correspondenceInclusionMeasurable` (closed target): if $\varphi$ is weakly measurable and
$G$ is closed, then $\{s \mid \varphi(s) \subseteq G\}$ is measurable. -/
theorem measurableSet_subset_of_isClosed {S X : Type*} [MeasurableSpace S] [TopologicalSpace X]
    {φ : S → Set X} (hφ : IsWeaklyMeasurable φ) {G : Set X} (hG : IsClosed G) :
    MeasurableSet {s : S | φ s ⊆ G} := by
  have heq : {s : S | φ s ⊆ G} = (lowerInverse φ Gᶜ)ᶜ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, mem_lowerInverse_iff,
      Set.not_nonempty_iff_eq_empty, inter_compl_eq_empty_iff']
  rw [heq]
  exact ((isWeaklyMeasurable_iff.mp hφ) Gᶜ hG.isOpen_compl).compl

/-- `EQ:correspondenceInclusionMeasurable` (open target): if $\varphi$ is closed-measurable and
$G$ is open, then $\{s \mid \varphi(s) \subseteq G\}$ is measurable. -/
theorem measurableSet_subset_of_isOpen {S X : Type*} [MeasurableSpace S] [TopologicalSpace X]
    {φ : S → Set X} (hφ : IsClosedMeasurable φ) {G : Set X} (hG : IsOpen G) :
    MeasurableSet {s : S | φ s ⊆ G} := by
  have heq : {s : S | φ s ⊆ G} = (lowerInverse φ Gᶜ)ᶜ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, mem_lowerInverse_iff,
      Set.not_nonempty_iff_eq_empty, inter_compl_eq_empty_iff']
  rw [heq]
  exact ((isClosedMeasurable_iff.mp hφ) Gᶜ hG.isClosed_compl).compl

/-- Over a complete $s$-finite measure space $(\Omega, \Sigma, \mu)$, if $\varphi$ and $\psi$ are
closed-valued weakly measurable correspondences into a Polish Borel space $X$, then
$\{\omega \mid \varphi(\omega) \subseteq \psi(\omega)\}$ is measurable (used in
`REM:weakerAssumptionKnownObjective`). -/
theorem measurableSet_corresp_subset_of_isComplete {Ω X : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] [μ.IsComplete]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ ψ : Ω → Set X} (hφ : IsWeaklyMeasurable φ) (hφ_cl : ∀ ω, IsClosed (φ ω))
    (hψ : IsWeaklyMeasurable ψ) (hψ_cl : ∀ ω, IsClosed (ψ ω)) :
    MeasurableSet {ω : Ω | φ ω ⊆ ψ ω} := by
  have hφ_eff : IsEffrosMeasurable φ := by rwa [← isWeaklyMeasurable_def]
  have hψ_eff : IsEffrosMeasurable ψ := by rwa [← isWeaklyMeasurable_def]
  have hGφ : MeasurableSet (SetValuedMap.graph φ) := hφ_eff.measurableSet_graph hφ_cl
  have hGψ : MeasurableSet (SetValuedMap.graph ψ) := hψ_eff.measurableSet_graph hψ_cl
  have heq : {ω : Ω | φ ω ⊆ ψ ω} =
      (Prod.fst '' (SetValuedMap.graph φ \ SetValuedMap.graph ψ))ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, Set.mem_sdiff,
      SetValuedMap.mem_graph_iff, Prod.exists, exists_and_right, exists_eq_right, not_exists,
      not_and, not_not]
    rfl
  rw [heq]
  exact (hGφ.diff hGψ).measurableSet_fst_image_of_isComplete μ |>.compl

/-- For a measurable $Y : \Omega \to X$ and a closed-valued weakly measurable correspondence
$\psi$ into a Polish Borel space $X$, $\{\omega \mid Y(\omega) \in \psi(\omega)\}$ is measurable
(used in `REM:setAdaptation`). -/
theorem measurableSet_mem_corresp {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {Y : Ω → X} (hY : Measurable Y)
    {ψ : Ω → Set X} (hψ : IsWeaklyMeasurable ψ) (hψ_cl : ∀ ω, IsClosed (ψ ω)) :
    MeasurableSet {ω : Ω | Y ω ∈ ψ ω} := by
  have hψ_eff : IsEffrosMeasurable ψ := by rwa [← isWeaklyMeasurable_def]
  have hGψ : MeasurableSet (SetValuedMap.graph ψ) := hψ_eff.measurableSet_graph hψ_cl
  have heq : {ω : Ω | Y ω ∈ ψ ω} = (fun ω ↦ (ω, Y ω)) ⁻¹' SetValuedMap.graph ψ := rfl
  rw [heq]
  exact (measurable_id.prodMk hY) hGψ

end PiecewiseAndInclusion

end Papers.arxiv_2606_03383

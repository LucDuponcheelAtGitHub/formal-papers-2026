module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabor Riccardi, Ambrogio Maria Bernardelli,
   Stefano Gualandi, "Theoretical Perspectives on Jabr-Type Convex Relaxations for AC Optimal
   Power Flow", arXiv:2604.00664 (v1), https://arxiv.org/abs/2604.00664. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00664.CycleConstraints

/-!
# Section 3.2: Decomposition of Cycle Constraints into 3- and 4-Cycles

Formalization of Section 3.2 (Decomposition of cycle constraint into 3- and 4-cycle constraints,
including Figure 1 and the degree-two bilinear split systems) of Gabor Riccardi, Ambrogio Maria
Bernardelli, and Stefano Gualandi, *Theoretical Perspectives on Jabr-Type Convex Relaxations for
AC Optimal Power Flow*, `arXiv:2604.00664v1`.

## Main declarations

- Chordal decomposition into 3- and 4-cycles, general `Fin L` cycle partitions (`L ≥ 3`), and
  Figure 1:
  `Papers.arxiv_2604_00664.CycleSegment`, `Papers.arxiv_2604_00664.segmentAngleSum`,
  `Papers.arxiv_2604_00664.auxCycleAngleSum`,
  `Papers.arxiv_2604_00664.IsSimpleCyclePartition`,
  `Papers.arxiv_2604_00664.auxCycleLength_eq_three_or_four`,
  `Papers.arxiv_2604_00664.cycleAngleSum_eq_zero_iff_exists_chordAngles`,
  `Papers.arxiv_2604_00664.cycleAngleSum_addCircle_eq_zero_iff_exists_chordAngles`,
  `Papers.arxiv_2604_00664.cycleAngleSum_real_coe_eq_zero_iff_exists_chordAngles`,
  `Papers.arxiv_2604_00664.cycleAngleSum_eq_zero_iff_exists_antisymm_chords`,
  `Papers.arxiv_2604_00664.singleArcCyclePartition`,
  `Papers.arxiv_2604_00664.isSimpleCyclePartition_singleArcCyclePartition`,
  `Papers.arxiv_2604_00664.twoPathCyclePartition`,
  `Papers.arxiv_2604_00664.isSimpleCyclePartition_twoPathCyclePartition`,
  `Papers.arxiv_2604_00664.exists_isSimpleCyclePartition_fin`,
  `Papers.arxiv_2604_00664.fin_cycleAngleSum_eq_zero_iff_exists_chordAngles`,
  `Papers.arxiv_2604_00664.fig1Partition`,
  `Papers.arxiv_2604_00664.isSimpleCyclePartition_fig1Partition`,
  `Papers.arxiv_2604_00664.fig1Partition_auxCycleLengths`,
  `Papers.arxiv_2604_00664.fig1Partition_angleSum_eq_zero_iff`.
- Explicit 3- and 4-cycle polynomials, trigonometric split equivalence, and Jabr-manifold
  sum-of-squares equivalences:
  `Papers.arxiv_2604_00664.threeCyclePoly`, `Papers.arxiv_2604_00664.fourCyclePoly`,
  `Papers.arxiv_2604_00664.cycleCosPoly_three_sub_eq_threeCyclePoly`,
  `Papers.arxiv_2604_00664.cycleCosPoly_four_sub_eq_fourCyclePoly`,
  `Papers.arxiv_2604_00664.fourCycle_sum_coe_eq_zero_iff_sin_cos_eq`,
  `Papers.arxiv_2604_00664.fourCycleSplitSin`, `Papers.arxiv_2604_00664.fourCycleSplitCos`,
  `Papers.arxiv_2604_00664.threeCycleSplitSin`, `Papers.arxiv_2604_00664.threeCycleSplitCos`,
  `Papers.arxiv_2604_00664.fourCycleSplit_sq_add_sq_eq_neg_two_mul_fourCyclePoly`,
  `Papers.arxiv_2604_00664.fourCycleSplit_eq_zero_iff_fourCyclePoly_eq_zero`,
  `Papers.arxiv_2604_00664.threeCycleSplit_sq_add_sq_eq_neg_two_mul_threeCyclePoly`,
  `Papers.arxiv_2604_00664.threeCycleSplit_eq_zero_iff_threeCyclePoly_eq_zero`.

## Source correspondence

- Section 3.2 chordal decomposition (`main.tex` lines 486–503) and `\label{fig:decomposition}`
  (`main.tex` lines 720–796):
  `Papers.arxiv_2604_00664.cycleAngleSum_eq_zero_iff_exists_chordAngles`,
  `Papers.arxiv_2604_00664.cycleAngleSum_eq_zero_iff_exists_antisymm_chords`,
  `Papers.arxiv_2604_00664.exists_isSimpleCyclePartition_fin`,
  `Papers.arxiv_2604_00664.fin_cycleAngleSum_eq_zero_iff_exists_chordAngles`,
  `Papers.arxiv_2604_00664.fig1Partition`,
  `Papers.arxiv_2604_00664.fig1Partition_angleSum_eq_zero_iff`.
- `\label{eq: 3 cycle constraint}`, and
  `\label{eq: 3 cycle constr var}` (`main.tex` lines 504–544):
  `Papers.arxiv_2604_00664.threeCyclePoly`, `Papers.arxiv_2604_00664.fourCyclePoly`,
  `Papers.arxiv_2604_00664.fourCycle_sum_coe_eq_zero_iff_sin_cos_eq`,
  `Papers.arxiv_2604_00664.fourCycleSplit_eq_zero_iff_fourCyclePoly_eq_zero`,
  `Papers.arxiv_2604_00664.threeCycleSplit_eq_zero_iff_threeCyclePoly_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00664

/-! ### Section 3.2: Decomposition of Cycle Constraints into 3- and 4-Cycles -/

section ChordalDecomposition

/-- An element `P` of a cycle arc partition into single arcs (1-paths) and 2-paths: `single u v`
induces a 3-cycle `(v₁, u, v, v₁)` and `twoPath u m v` induces a 4-cycle `(v₁, u, m, v, v₁)`. -/
inductive CycleSegment (V : Type*) where
  /-- A single directed arc `(u, v)` along the cycle, inducing a 3-cycle with chords to `v₁`. -/
  | single (u v : V)
  /-- A directed 2-path `(u, m, v)` along the cycle, inducing a 4-cycle with chords to `v₁`. -/
  | twoPath (u m v : V)
  deriving DecidableEq, Repr

namespace CycleSegment

/-- Initial vertex of a `CycleSegment`. -/
def startVert {V : Type*} : CycleSegment V → V
  | single u _ => u
  | twoPath u _ _ => u

@[simp, grind =]
theorem startVert_single {V : Type*} (u v : V) : (single u v).startVert = u := by rfl

@[simp, grind =]
theorem startVert_twoPath {V : Type*} (u m v : V) : (twoPath u m v).startVert = u := by rfl

/-- Terminal vertex of a `CycleSegment`. -/
def endVert {V : Type*} : CycleSegment V → V
  | single _ v => v
  | twoPath _ _ v => v

@[simp, grind =]
theorem endVert_single {V : Type*} (u v : V) : (single u v).endVert = v := by rfl

@[simp, grind =]
theorem endVert_twoPath {V : Type*} (u m v : V) : (twoPath u m v).endVert = v := by rfl

/-- Length of the auxiliary cycle `C_P = ((v₁, P.startVert), P, (P.endVert, v₁))`: `3` for a single
arc and `4` for a 2-path. -/
def auxCycleLength {V : Type*} : CycleSegment V → ℕ
  | single _ _ => 3
  | twoPath _ _ _ => 4

@[simp, grind =]
theorem auxCycleLength_single {V : Type*} (u v : V) : (single u v).auxCycleLength = 3 := by rfl

@[simp, grind =]
theorem auxCycleLength_twoPath {V : Type*} (u m v : V) :
    (twoPath u m v).auxCycleLength = 4 := by rfl

end CycleSegment

/-- Every `CycleSegment` induces an auxiliary cycle of length `3` or `4`. -/
theorem auxCycleLength_eq_three_or_four {V : Type*} (P : CycleSegment V) :
    P.auxCycleLength = 3 ∨ P.auxCycleLength = 4 := by cases P <;> simp

/-- Sum of edge angle differences along a `CycleSegment`: `θ u v` for `single u v` and
`θ u m + θ m v` for `twoPath u m v`. -/
def segmentAngleSum {V A : Type*} [Add A] (θ : V → V → A) : CycleSegment V → A
  | .single u v => θ u v
  | .twoPath u m v => θ u m + θ m v

@[simp, grind =]
theorem segmentAngleSum_single {V A : Type*} [Add A] (θ : V → V → A) (u v : V) :
    segmentAngleSum θ (.single u v) = θ u v := by rfl

@[simp, grind =]
theorem segmentAngleSum_twoPath {V A : Type*} [Add A] (θ : V → V → A) (u m v : V) :
    segmentAngleSum θ (.twoPath u m v) = θ u m + θ m v := by rfl

/-- Angle sum around the auxiliary cycle `C_P` formed by concatenating the chord `(v₁, P.startVert)`
of angle `θChord P.startVert`, `P`, and the reverse chord `(P.endVert, v₁)` of angle
`-θChord P.endVert`. -/
def auxCycleAngleSum {V A : Type*} [AddGroup A] (θ : V → V → A) (θChord : V → A)
    (P : CycleSegment V) : A :=
  θChord P.startVert + segmentAngleSum θ P - θChord P.endVert

theorem auxCycleAngleSum_def {V A : Type*} [AddGroup A] (θ : V → V → A) (θChord : V → A)
    (P : CycleSegment V) :
    auxCycleAngleSum θ θChord P = θChord P.startVert + segmentAngleSum θ P - θChord P.endVert := by
  rfl

@[simp, grind =]
theorem auxCycleAngleSum_single {V A : Type*} [AddGroup A] (θ : V → V → A) (θChord : V → A)
    (u v : V) :
    auxCycleAngleSum θ θChord (.single u v) = θChord u + θ u v - θChord v := by rfl

@[simp, grind =]
theorem auxCycleAngleSum_twoPath {V A : Type*} [AddGroup A] (θ : V → V → A) (θChord : V → A)
    (u m v : V) :
    auxCycleAngleSum θ θChord (.twoPath u m v) = θChord u + (θ u m + θ m v) - θChord v := by rfl

/-- `IsSimpleCyclePartition v₁ segs` states that `segs` is a nonempty chain of 1-path and 2-path
segments starting and ending at `v₁`, with consecutive terminal and initial vertices matching and
pairwise distinct segment start vertices along the cycle. -/
def IsSimpleCyclePartition {V : Type*} (v₁ : V) (segs : List (CycleSegment V)) : Prop :=
  segs ≠ [] ∧ (segs.map CycleSegment.startVert).head? = some v₁ ∧
    segs.IsChain (fun P Q ↦ P.endVert = Q.startVert) ∧
    (segs.map CycleSegment.endVert).getLast? = some v₁ ∧
    (segs.map CycleSegment.startVert).Nodup

theorem isSimpleCyclePartition_def {V : Type*} (v₁ : V) (segs : List (CycleSegment V)) :
    IsSimpleCyclePartition v₁ segs =
      (segs ≠ [] ∧ (segs.map CycleSegment.startVert).head? = some v₁ ∧
        segs.IsChain (fun P Q ↦ P.endVert = Q.startVert) ∧
        (segs.map CycleSegment.endVert).getLast? = some v₁ ∧
        (segs.map CycleSegment.startVert).Nodup) := by rfl

@[simp, grind =]
theorem isSimpleCyclePartition_iff {V : Type*} (v₁ : V) (segs : List (CycleSegment V)) :
    IsSimpleCyclePartition v₁ segs ↔
      segs ≠ [] ∧ (segs.map CycleSegment.startVert).head? = some v₁ ∧
        segs.IsChain (fun P Q ↦ P.endVert = Q.startVert) ∧
        (segs.map CycleSegment.endVert).getLast? = some v₁ ∧
        (segs.map CycleSegment.startVert).Nodup := by rfl

private lemma map_endVert_eq_append {V : Type*} (v₁ : V) :
    ∀ (P₀ : CycleSegment V) (rest : List (CycleSegment V)),
      (P₀ :: rest).IsChain (fun P Q ↦ P.endVert = Q.startVert) →
      ((P₀ :: rest).map CycleSegment.endVert).getLast? = some v₁ →
      (P₀ :: rest).map CycleSegment.endVert = rest.map CycleSegment.startVert ++ [v₁]
  | P₀, [], _, hlast => by
    simp only [List.map_cons, List.map_nil, List.getLast?_singleton, Option.some.injEq] at hlast
    simp [hlast]
  | P₀, P₁ :: rest', hchain, hlast => by
    rw [List.isChain_cons_cons] at hchain
    simp [hchain.1, map_endVert_eq_append v₁ P₁ rest' hchain.2 (by simpa using hlast)]

private def buildChordPairs {V A : Type*} [Add A] (θ : V → V → A) :
    List (CycleSegment V) → A → List (V × A)
  | [], _ => []
  | P :: ps, acc => (P.startVert, acc) :: buildChordPairs θ ps (acc + segmentAngleSum θ P)

private lemma map_fst_buildChordPairs {V A : Type*} [Add A] (θ : V → V → A) :
    ∀ (l : List (CycleSegment V)) (acc : A),
      (buildChordPairs θ l acc).map Prod.fst = l.map CycleSegment.startVert
  | [], _ => rfl
  | _ :: ps, _ => by simp [buildChordPairs, map_fst_buildChordPairs θ ps]

private def lookupChord {V A : Type*} [DecidableEq V] [Zero A] : List (V × A) → V → A
  | [], _ => 0
  | (u, val) :: rest, x => if x = u then val else lookupChord rest x

private lemma lookupChord_mem_of_nodup {V A : Type*} [DecidableEq V] [Zero A] :
    ∀ {pairs : List (V × A)}, (pairs.map Prod.fst).Nodup →
      ∀ {u : V} {val : A}, (u, val) ∈ pairs → lookupChord pairs u = val
  | [], _, _, _, hmem => by cases hmem
  | (u₀, _) :: rest, hnodup, u, val, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead; simp [lookupChord]
    · have hne : u ≠ u₀ := fun heq ↦ hnodup.1 (List.mem_map.mpr ⟨(u, val), htail, heq⟩)
      simp [lookupChord, hne, lookupChord_mem_of_nodup hnodup.2 htail]

private lemma auxCycleAngleSum_eq_zero_of_lookup {V A : Type*} [AddCommGroup A]
    (θ : V → V → A) (θChord : V → A) (v₁ : V) :
    ∀ (l : List (CycleSegment V)) (acc : A) (hne : l ≠ []),
      l.IsChain (fun P Q ↦ P.endVert = Q.startVert) →
      (l.map CycleSegment.endVert).getLast? = some v₁ →
      (∀ u val, (u, val) ∈ buildChordPairs θ l acc → θChord u = val) →
      ∀ P ∈ l,
        (P = l.getLast hne → θChord v₁ = acc + (l.map (segmentAngleSum θ)).sum) →
        auxCycleAngleSum θ θChord P = 0
  | [], _, hne, _, _, _, _, _, _ => (hne rfl).elim
  | [_], acc, _, _, hlast, hmem_lookup, Q, hQ, hclose => by
    rcases List.mem_singleton.mp hQ with rfl
    simp only [List.map_cons, List.map_nil, List.getLast?_singleton, Option.some.injEq] at hlast
    have hstart : θChord Q.startVert = acc :=
      hmem_lookup Q.startVert acc (by simp [buildChordPairs])
    have hend : θChord Q.endVert = acc + segmentAngleSum θ Q := by rw [hlast, hclose rfl]; simp
    rw [auxCycleAngleSum_def, hstart, hend]; abel
  | P :: R :: rest', acc, _, hchain, hlast, hmem_lookup, Q, hQ, hclose => by
    rw [List.isChain_cons_cons] at hchain
    rcases List.mem_cons.mp hQ with rfl | htail
    · have hstart : θChord Q.startVert = acc :=
        hmem_lookup Q.startVert acc (by simp [buildChordPairs])
      have hend : θChord Q.endVert = acc + segmentAngleSum θ Q := by
        rw [hchain.1]
        exact hmem_lookup R.startVert (acc + segmentAngleSum θ Q) (by simp [buildChordPairs])
      rw [auxCycleAngleSum_def, hstart, hend]; abel
    · refine auxCycleAngleSum_eq_zero_of_lookup θ θChord v₁ (R :: rest')
        (acc + segmentAngleSum θ P) (List.cons_ne_nil _ _) hchain.2 (by simpa using hlast)
        (fun u val hm ↦ hmem_lookup u val (List.mem_cons_of_mem _ hm)) Q htail fun hQlast ↦ ?_
      rw [hclose (by simpa using hQlast), List.map_cons, List.sum_cons, add_assoc]

private lemma sum_map_sub_chord {V A : Type*} [AddCommGroup A] (θChord : V → A) :
    ∀ l : List (CycleSegment V),
      (l.map (fun P ↦ θChord P.endVert - θChord P.startVert)).sum =
        ((l.map CycleSegment.endVert).map θChord).sum -
          ((l.map CycleSegment.startVert).map θChord).sum
  | [] => by simp
  | _ :: ps => by
    rw [List.map_cons, List.sum_cons, sum_map_sub_chord θChord ps]
    simp only [List.map_cons, List.sum_cons]; abel

/-- Chordal 3- and 4-cycle decomposition theorem: on any simple cycle partition
`IsSimpleCyclePartition v₁ segs` over an additive commutative group `A`, `(segs.map
(segmentAngleSum θ)).sum = 0` holds if and only if there exist chord angles `θChord : V → A`
normalized by `θChord v₁ = 0` such that every auxiliary 3- or 4-cycle has zero angle sum. -/
theorem cycleAngleSum_eq_zero_iff_exists_chordAngles {V A : Type*} [AddCommGroup A]
    {v₁ : V} {segs : List (CycleSegment V)} (hpart : IsSimpleCyclePartition v₁ segs)
    (θ : V → V → A) :
    (segs.map (segmentAngleSum θ)).sum = 0 ↔
      ∃ θChord : V → A, θChord v₁ = 0 ∧ ∀ P ∈ segs, auxCycleAngleSum θ θChord P = 0 := by
  rcases hpart with ⟨hne, hhead, hchain, hlast, hnodup⟩
  cases segs with
  | nil => exact (hne rfl).elim
  | cons P₀ rest =>
    simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hhead
    have hend_eq := map_endVert_eq_append v₁ P₀ rest hchain hlast
    constructor
    · intro hsum
      classical
      let pairs := buildChordPairs θ (P₀ :: rest) 0
      let θChord : V → A := lookupChord pairs
      have hnodup_pairs : (pairs.map Prod.fst).Nodup := by
        simpa [pairs, map_fst_buildChordPairs] using hnodup
      have hlookup : ∀ u val, (u, val) ∈ pairs → θChord u = val :=
        fun _ _ hm ↦ lookupChord_mem_of_nodup hnodup_pairs hm
      have hv₁ : θChord v₁ = 0 := by
        rw [← hhead]; exact hlookup P₀.startVert 0 (by simp [pairs, buildChordPairs])
      exact ⟨θChord, hv₁, fun P hP ↦ auxCycleAngleSum_eq_zero_of_lookup θ θChord v₁ (P₀ :: rest) 0
        (List.cons_ne_nil _ _) hchain hlast hlookup P hP fun _ ↦ by rw [hv₁, hsum, zero_add]⟩
    · rintro ⟨θChord, _, haux⟩
      have hseg_eq : (P₀ :: rest).map (segmentAngleSum θ) =
          (P₀ :: rest).map (fun P ↦ θChord P.endVert - θChord P.startVert) :=
        List.map_congr_left fun P hP ↦ eq_sub_of_add_eq' (sub_eq_zero.mp (haux P hP))
      rw [hseg_eq, sum_map_sub_chord, hend_eq]
      simp [hhead, add_comm]

/-- Specialization of `cycleAngleSum_eq_zero_iff_exists_chordAngles` to `AddCircle (2 * π)`. -/
theorem cycleAngleSum_addCircle_eq_zero_iff_exists_chordAngles {V : Type*}
    {v₁ : V} {segs : List (CycleSegment V)} (hpart : IsSimpleCyclePartition v₁ segs)
    (θ : V → V → AddCircle (2 * Real.pi)) :
    (segs.map (segmentAngleSum θ)).sum = 0 ↔
      ∃ θChord : V → AddCircle (2 * Real.pi),
        θChord v₁ = 0 ∧ ∀ P ∈ segs, auxCycleAngleSum θ θChord P = 0 :=
  cycleAngleSum_eq_zero_iff_exists_chordAngles hpart θ

private lemma coe_sum_map_segmentAngleSum {V : Type*} (θ : V → V → ℝ) :
    ∀ l : List (CycleSegment V),
      (((l.map (segmentAngleSum θ)).sum : ℝ) : AddCircle (2 * Real.pi)) =
        (l.map (segmentAngleSum (fun u w ↦ (θ u w : AddCircle (2 * Real.pi))))).sum
  | [] => by simp
  | P :: ps => by
    rw [List.map_cons, List.sum_cons, QuotientAddGroup.mk_add, coe_sum_map_segmentAngleSum θ ps,
      List.map_cons, List.sum_cons]
    congr 1; cases P <;> simp

/-- Real-angle lift version of the chordal 3- and 4-cycle decomposition modulo `2π`: for real edge
angles `θ : V → V → ℝ`, the cycle angle sum vanishes in `AddCircle (2 * π)` if and only if there
exist real chord angles `θChord : V → ℝ` with `θChord v₁ = 0` such that every auxiliary 3- or
4-cycle angle sum vanishes in `AddCircle (2 * π)`. -/
theorem cycleAngleSum_real_coe_eq_zero_iff_exists_chordAngles {V : Type*}
    {v₁ : V} {segs : List (CycleSegment V)} (hpart : IsSimpleCyclePartition v₁ segs)
    (θ : V → V → ℝ) :
    (((segs.map (segmentAngleSum θ)).sum : ℝ) : AddCircle (2 * Real.pi)) = 0 ↔
      ∃ θChord : V → ℝ, θChord v₁ = 0 ∧
        ∀ P ∈ segs, ((auxCycleAngleSum θ θChord P : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
  rw [coe_sum_map_segmentAngleSum, cycleAngleSum_eq_zero_iff_exists_chordAngles hpart]
  constructor
  · rintro ⟨φ, hφv₁, haux⟩
    classical
    have hrep : ∀ z : AddCircle (2 * Real.pi), ∃ r : ℝ, (r : AddCircle (2 * Real.pi)) = z :=
      fun z ↦ QuotientAddGroup.induction_on z fun r ↦ ⟨r, rfl⟩
    let θChord : V → ℝ := fun u ↦ if u = v₁ then 0 else Classical.choose (hrep (φ u))
    have hcoe (u : V) : (θChord u : AddCircle (2 * Real.pi)) = φ u := by
      by_cases hu : u = v₁
      · subst hu; simp [θChord, hφv₁]
      · simp only [θChord, hu, ↓reduceIte]; exact Classical.choose_spec (hrep (φ u))
    refine ⟨θChord, by simp [θChord], fun P hP ↦ ?_⟩
    have hcast : ((auxCycleAngleSum θ θChord P : ℝ) : AddCircle (2 * Real.pi)) =
        auxCycleAngleSum (fun u w ↦ (θ u w : AddCircle (2 * Real.pi))) φ P := by
      cases P <;> simp [hcoe]
    rw [hcast, haux P hP]
  · rintro ⟨θChord, hv₁, haux⟩
    refine ⟨fun u ↦ (θChord u : AddCircle (2 * Real.pi)), by simp [hv₁], fun P hP ↦ ?_⟩
    have hcast : auxCycleAngleSum (fun u w ↦ (θ u w : AddCircle (2 * Real.pi)))
        (fun u ↦ (θChord u : AddCircle (2 * Real.pi))) P =
        ((auxCycleAngleSum θ θChord P : ℝ) : AddCircle (2 * Real.pi)) := by cases P <;> simp
    rw [hcast, haux P hP]

/-- Antisymmetric two-argument chord formulation of the 3- and 4-cycle decomposition:
`(segs.map (segmentAngleSum θ)).sum = 0` holds if and only if there exists an antisymmetric
assignment `α : V → V → A` (`α w u = -α u w`) on chords `(v₁, v)` and `(w, v₁)` such that
`α v₁ P.startVert + segmentAngleSum θ P + α P.endVert v₁ = 0` for every `P ∈ segs`. -/
theorem cycleAngleSum_eq_zero_iff_exists_antisymm_chords {V A : Type*} [AddCommGroup A]
    {v₁ : V} {segs : List (CycleSegment V)} (hpart : IsSimpleCyclePartition v₁ segs)
    (θ : V → V → A) :
    (segs.map (segmentAngleSum θ)).sum = 0 ↔
      ∃ α : V → V → A, (∀ u w, α w u = -α u w) ∧
        ∀ P ∈ segs, α v₁ P.startVert + segmentAngleSum θ P + α P.endVert v₁ = 0 := by
  rw [cycleAngleSum_eq_zero_iff_exists_chordAngles hpart]
  constructor
  · rintro ⟨θChord, hv₁, haux⟩
    refine ⟨fun u w ↦ θChord w - θChord u, fun u w ↦ (neg_sub _ _).symm, fun P hP ↦ ?_⟩
    dsimp only; rw [hv₁, sub_zero, zero_sub, ← sub_eq_add_neg]; exact haux P hP
  · rintro ⟨α, hanti, haux⟩
    refine ⟨fun u ↦ α v₁ u - α v₁ v₁, sub_self _, fun P hP ↦ ?_⟩
    have hP0 := haux P hP; rw [hanti v₁ P.endVert] at hP0; rw [auxCycleAngleSum_def]
    calc (α v₁ P.startVert - α v₁ v₁) + segmentAngleSum θ P - (α v₁ P.endVert - α v₁ v₁)
        = α v₁ P.startVert + segmentAngleSum θ P + -α v₁ P.endVert := by abel
      _ = 0 := hP0

/-! ### General Cycle Partitions on `Fin L` (`L ≥ 3`) and Figure 1 (`L = 12`) -/

/-- Canonical partition of the directed `L`-cycle on `Fin L` (`L ≠ 0`) into `L` single-arc
segments `(i, cycSucc i)`, inducing `L` auxiliary 3-cycles anchored at `0`. -/
def singleArcCyclePartition (L : ℕ) [NeZero L] : List (CycleSegment (Fin L)) :=
  (List.finRange L).map fun i ↦ .single i (cycSucc i)

theorem singleArcCyclePartition_def (L : ℕ) [NeZero L] :
    singleArcCyclePartition L = (List.finRange L).map fun i ↦ .single i (cycSucc i) := by rfl

@[simp, grind =]
theorem length_singleArcCyclePartition (L : ℕ) [NeZero L] :
    (singleArcCyclePartition L).length = L := by simp [singleArcCyclePartition_def]

private lemma cycSucc_mk_of_succ_lt {L k : ℕ} [NeZero L] (hk : k + 1 < L) :
    cycSucc (⟨k, by omega⟩ : Fin L) = ⟨k + 1, hk⟩ :=
  Fin.ext (by rw [val_cycSucc, Nat.mod_eq_of_lt hk])

/-- `singleArcCyclePartition L` is a valid simple cycle partition of `Fin L` anchored at `0`. -/
theorem isSimpleCyclePartition_singleArcCyclePartition (L : ℕ) [NeZero L] :
    IsSimpleCyclePartition (0 : Fin L) (singleArcCyclePartition L) := by
  have hpos : 0 < L := NeZero.pos L
  have hstart : (singleArcCyclePartition L).map CycleSegment.startVert = List.finRange L := by
    simp [singleArcCyclePartition_def, Function.comp_def]
  have hend : (singleArcCyclePartition L).map CycleSegment.endVert =
      (List.finRange L).map cycSucc := by
    simp [singleArcCyclePartition_def, Function.comp_def]
  rw [isSimpleCyclePartition_iff]
  refine ⟨List.ne_nil_of_length_pos (by simp [hpos]), ?_, ?_, ?_, ?_⟩
  · rw [hstart]
    rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne L) with ⟨m, rfl⟩
    simp [List.finRange_succ]
  · rw [List.isChain_iff_getElem]
    intro k hk
    simp only [length_singleArcCyclePartition] at hk
    simp [singleArcCyclePartition_def, cycSucc_mk_of_succ_lt (L := L) hk]
  · rw [hend]
    have hne : (List.finRange L).map (cycSucc (n := L)) ≠ [] :=
      List.ne_nil_of_length_pos (by simp [hpos])
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
    congr 1
    exact Fin.ext (by simp [val_cycSucc, Nat.sub_add_cancel hpos])
  · rw [hstart]; exact List.nodup_finRange L

/-- Segment angle sums of `singleArcCyclePartition L` add up to `∑ i : Fin L, θ i (cycSucc i)`. -/
theorem sum_segmentAngleSum_singleArcCyclePartition {L : ℕ} [NeZero L]
    {A : Type*} [AddCommMonoid A] (θ : Fin L → Fin L → A) :
    ((singleArcCyclePartition L).map (segmentAngleSum θ)).sum =
      ∑ i : Fin L, θ i (cycSucc i) := by
  simp [Fin.sum_univ_def, singleArcCyclePartition_def, Function.comp_def]

/-- Partition of the directed `L`-cycle on `Fin L` (`4 ≤ L`) combining the single arc `(0, 1)`,
the 2-path `(1, 2, 3)` (inducing an auxiliary 4-cycle), and the remaining `L - 3` single arcs
`(i, cycSucc i)` for `3 ≤ i < L`. -/
def twoPathCyclePartition (L : ℕ) [NeZero L] (hL : 4 ≤ L) : List (CycleSegment (Fin L)) :=
  .single ⟨0, by omega⟩ ⟨1, by omega⟩ ::
    .twoPath ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ::
    ((List.finRange L).drop 3).map fun i ↦ .single i (cycSucc i)

theorem twoPathCyclePartition_def (L : ℕ) [NeZero L] (hL : 4 ≤ L) :
    twoPathCyclePartition L hL =
      .single ⟨0, by omega⟩ ⟨1, by omega⟩ ::
        .twoPath ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ::
        ((List.finRange L).drop 3).map fun i ↦ .single i (cycSucc i) := by rfl

@[simp, grind =]
theorem length_twoPathCyclePartition (L : ℕ) [NeZero L] (hL : 4 ≤ L) :
    (twoPathCyclePartition L hL).length = L - 1 := by
  simp only [twoPathCyclePartition_def, List.length_cons, List.length_map, List.length_drop,
    List.length_finRange]
  omega

private lemma drop_finRange_eq_cons {L i : ℕ} (hi : i < L) :
    (List.finRange L).drop i = ⟨i, hi⟩ :: (List.finRange L).drop (i + 1) := by
  have hlen : i < (List.finRange L).length := by simp [hi]
  rw [List.drop_eq_getElem_cons hlen]; simp [List.getElem_finRange]

private lemma finRange_eq_three_cons_drop {L : ℕ} (hL : 4 ≤ L) :
    List.finRange L =
      ⟨0, by omega⟩ :: ⟨1, by omega⟩ :: ⟨2, by omega⟩ :: (List.finRange L).drop 3 := by
  calc List.finRange L
      = (List.finRange L).drop 0 := rfl
    _ = ⟨0, by omega⟩ :: (List.finRange L).drop 1 := drop_finRange_eq_cons (by omega)
    _ = ⟨0, by omega⟩ :: ⟨1, by omega⟩ :: (List.finRange L).drop 2 := by
        rw [drop_finRange_eq_cons (by omega)]
    _ = ⟨0, by omega⟩ :: ⟨1, by omega⟩ :: ⟨2, by omega⟩ :: (List.finRange L).drop 3 := by
        rw [drop_finRange_eq_cons (by omega)]

/-- `twoPathCyclePartition L hL` is a valid simple cycle partition of `Fin L` anchored at `0`. -/
theorem isSimpleCyclePartition_twoPathCyclePartition (L : ℕ) [NeZero L] (hL : 4 ≤ L) :
    IsSimpleCyclePartition (0 : Fin L) (twoPathCyclePartition L hL) := by
  have hdrop3 : (List.finRange L).drop 3 = ⟨3, by omega⟩ :: (List.finRange L).drop 4 :=
    drop_finRange_eq_cons (by omega)
  have hpart1 := isSimpleCyclePartition_singleArcCyclePartition L
  rw [isSimpleCyclePartition_iff] at hpart1 ⊢
  rcases hpart1 with ⟨_, _, hchain1, hlast1, _⟩
  have htail_eq : (((List.finRange L).drop 3).map fun i : Fin L ↦ .single i (cycSucc i)) =
      (singleArcCyclePartition L).drop 3 := by rw [singleArcCyclePartition_def, List.map_drop]
  refine ⟨List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩
  · have hchain_tail : ((singleArcCyclePartition L).drop 3).IsChain
        (fun P Q ↦ P.endVert = Q.startVert) := hchain1.drop 3
    rw [twoPathCyclePartition_def, htail_eq]
    have hcons : (singleArcCyclePartition L).drop 3 =
        .single ⟨3, by omega⟩ (cycSucc ⟨3, by omega⟩) ::
          (((List.finRange L).drop 4).map fun i ↦ .single i (cycSucc i)) := by
      rw [← htail_eq, hdrop3, List.map_cons]
    rw [hcons] at hchain_tail ⊢
    exact List.isChain_cons_cons.mpr ⟨rfl, List.isChain_cons_cons.mpr ⟨rfl, hchain_tail⟩⟩
  · have hmap_end : (twoPathCyclePartition L hL).map CycleSegment.endVert =
        ⟨1, by omega⟩ :: ⟨3, by omega⟩ ::
          ((singleArcCyclePartition L).map CycleSegment.endVert).drop 3 := by
      simp only [twoPathCyclePartition_def, htail_eq, List.map_cons, CycleSegment.endVert_single,
        CycleSegment.endVert_twoPath, List.map_drop]
    have hne_drop : ((singleArcCyclePartition L).map CycleSegment.endVert).drop 3 ≠ [] :=
      List.ne_nil_of_length_pos (by simp; omega)
    have hdrop_last : (((singleArcCyclePartition L).map CycleSegment.endVert).drop 3).getLast? =
        ((singleArcCyclePartition L).map CycleSegment.endVert).getLast? := by
      have hsplit := List.take_append_drop 3 ((singleArcCyclePartition L).map CycleSegment.endVert)
      conv_rhs => rw [← hsplit, List.getLast?_append_of_ne_nil _ hne_drop]
    rw [hmap_end, List.getLast?_cons_cons, List.getLast?_cons_of_ne_nil hne_drop, hdrop_last,
      hlast1]
  · have hmap_start : (twoPathCyclePartition L hL).map CycleSegment.startVert =
        ⟨0, by omega⟩ :: ⟨1, by omega⟩ :: (List.finRange L).drop 3 := by
      simp [twoPathCyclePartition_def, Function.comp_def]
    have hsub : List.Sublist
        (⟨0, by omega⟩ :: ⟨1, by omega⟩ :: (List.finRange L).drop 3) (List.finRange L) := by
      conv_rhs => rw [finRange_eq_three_cons_drop hL]
      exact List.Sublist.cons_cons _
        (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _)))
    rw [hmap_start]
    exact hsub.nodup (List.nodup_finRange L)

/-- `twoPathCyclePartition L hL` contains an explicit 2-path inducing an auxiliary 4-cycle. -/
theorem exists_twoPath_mem_twoPathCyclePartition {L : ℕ} [NeZero L] (hL : 4 ≤ L) :
    ∃ P ∈ twoPathCyclePartition L hL, P.auxCycleLength = 4 :=
  ⟨.twoPath ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩, by simp [twoPathCyclePartition_def], by simp⟩

/-- Segment angle sums of `twoPathCyclePartition L hL` add up to `∑ i : Fin L, θ i (cycSucc i)`. -/
theorem sum_segmentAngleSum_twoPathCyclePartition {L : ℕ} [NeZero L] (hL : 4 ≤ L)
    {A : Type*} [AddCommMonoid A] (θ : Fin L → Fin L → A) :
    ((twoPathCyclePartition L hL).map (segmentAngleSum θ)).sum =
      ∑ i : Fin L, θ i (cycSucc i) := by
  have hc0 : cycSucc (⟨0, by omega⟩ : Fin L) = ⟨1, by omega⟩ := cycSucc_mk_of_succ_lt (by omega)
  have hc1 : cycSucc (⟨1, by omega⟩ : Fin L) = ⟨2, by omega⟩ := cycSucc_mk_of_succ_lt (by omega)
  have hc2 : cycSucc (⟨2, by omega⟩ : Fin L) = ⟨3, by omega⟩ := cycSucc_mk_of_succ_lt (by omega)
  rw [Fin.sum_univ_def, finRange_eq_three_cons_drop hL, twoPathCyclePartition_def]
  simp only [List.map_cons, List.sum_cons, segmentAngleSum_single, segmentAngleSum_twoPath,
    List.map_map, Function.comp_def, hc0, hc1, hc2, add_assoc]

universe u in
/-- Every simple cycle of length `L ≥ 3` on `Fin L` admits an explicit chordal partition into
single arcs and 2-paths anchored at `0` (with `3 ≤ segs.length`, and containing a 2-path auxiliary
4-cycle whenever `4 ≤ L`) whose segment angle sums equal `∑ i : Fin L, θ i (cycSucc i)`. -/
theorem exists_isSimpleCyclePartition_fin {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    ∃ segs : List (CycleSegment (Fin L)),
      IsSimpleCyclePartition (0 : Fin L) segs ∧
      3 ≤ segs.length ∧
      (4 ≤ L → ∃ P ∈ segs, P.auxCycleLength = 4) ∧
      ∀ {A : Type u} [AddCommGroup A] (θ : Fin L → Fin L → A),
        ∑ i : Fin L, θ i (cycSucc i) = (segs.map (segmentAngleSum θ)).sum := by
  by_cases h4 : 4 ≤ L
  · exact ⟨twoPathCyclePartition L h4, isSimpleCyclePartition_twoPathCyclePartition L h4,
      by simp; omega, fun _ ↦ exists_twoPath_mem_twoPathCyclePartition h4,
      fun θ ↦ (sum_segmentAngleSum_twoPathCyclePartition h4 θ).symm⟩
  · exact ⟨singleArcCyclePartition L, isSimpleCyclePartition_singleArcCyclePartition L,
      by simp [hL], fun h4' ↦ (h4 h4').elim,
      fun θ ↦ (sum_segmentAngleSum_singleArcCyclePartition θ).symm⟩

universe u in
/-- General `Fin L` chordal 3- and 4-cycle decomposition theorem (`L ≥ 3`): there exists an
explicit partition `segs` of the `L`-cycle into single arcs and 2-paths such that for every
additive commutative group `A` and edge angles `θ : Fin L → Fin L → A`, `∑ i, θ i (cycSucc i) = 0`
holds if and only if there exist chord angles `θChord : Fin L → A` with `θChord 0 = 0` making all
auxiliary 3- and 4-cycle angle sums vanish. -/
theorem fin_cycleAngleSum_eq_zero_iff_exists_chordAngles {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    ∃ segs : List (CycleSegment (Fin L)),
      IsSimpleCyclePartition (0 : Fin L) segs ∧
      (∀ P ∈ segs, P.auxCycleLength = 3 ∨ P.auxCycleLength = 4) ∧
      ∀ {A : Type u} [AddCommGroup A] (θ : Fin L → Fin L → A),
        (∑ i : Fin L, θ i (cycSucc i) = 0 ↔
          ∃ θChord : Fin L → A, θChord 0 = 0 ∧
            ∀ P ∈ segs, auxCycleAngleSum θ θChord P = 0) := by
  obtain ⟨segs, hpart, _, _, hsum⟩ := exists_isSimpleCyclePartition_fin.{u} hL
  refine ⟨segs, hpart, fun P _ ↦ auxCycleLength_eq_three_or_four P, fun θ ↦ ?_⟩
  rw [hsum θ]
  exact cycleAngleSum_eq_zero_iff_exists_chordAngles hpart θ

/-- Eight-element partition of the directed 12-cycle on `Fin 12` into four single arcs and four
2-paths. -/
def fig1Partition : List (CycleSegment (Fin 12)) :=
  [.single 0 1, .twoPath 1 2 3, .twoPath 3 4 5, .single 5 6,
    .twoPath 6 7 8, .single 8 9, .twoPath 9 10 11, .single 11 0]

theorem fig1Partition_def :
    fig1Partition =
      [.single 0 1, .twoPath 1 2 3, .twoPath 3 4 5, .single 5 6,
        .twoPath 6 7 8, .single 8 9, .twoPath 9 10 11, .single 11 0] := by rfl

@[simp, grind =]
theorem length_fig1Partition : fig1Partition.length = 8 := by rfl

/-- `fig1Partition` is a valid simple cycle partition of the 12-cycle anchored at vertex `0`. -/
theorem isSimpleCyclePartition_fig1Partition : IsSimpleCyclePartition 0 fig1Partition := by
  rw [isSimpleCyclePartition_iff]; decide

/-- The 8 elements of `fig1Partition` induce auxiliary cycles of lengths `[3, 4, 4, 3, 4, 3, 4, 3]`,
comprising four 3-cycles and four 4-cycles. -/
theorem fig1Partition_auxCycleLengths :
    fig1Partition.map CycleSegment.auxCycleLength = [3, 4, 4, 3, 4, 3, 4, 3] ∧
      fig1Partition.countP (fun P ↦ P.auxCycleLength = 3) = 4 ∧
      fig1Partition.countP (fun P ↦ P.auxCycleLength = 4) = 4 ∧
      ∀ P ∈ fig1Partition, P.auxCycleLength = 3 ∨ P.auxCycleLength = 4 := by decide

/-- On `Fin 12`, `∑ i, θ i (cycSucc i) = 0` holds if and only if there exist chord angles
`θChord : Fin 12 → A` with `θChord 0 = 0` making all eight auxiliary 3- and 4-cycle angle sums in
`fig1Partition` vanish. -/
theorem fig1Partition_angleSum_eq_zero_iff {A : Type*} [AddCommGroup A]
    (θ : Fin 12 → Fin 12 → A) :
    ∑ i : Fin 12, θ i (cycSucc i) = 0 ↔
      ∃ θChord : Fin 12 → A, θChord 0 = 0 ∧
        ∀ P ∈ fig1Partition, auxCycleAngleSum θ θChord P = 0 := by
  have hc (i j : Fin 12) (h : (i.1 + 1) % 12 = j.1) : cycSucc i = j :=
    Fin.ext (by rw [val_cycSucc, h])
  have hfin12 : List.finRange 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
  have hsum : ∑ i : Fin 12, θ i (cycSucc i) = (fig1Partition.map (segmentAngleSum θ)).sum := by
    rw [Fin.sum_univ_def, hfin12, fig1Partition_def]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      segmentAngleSum_single, segmentAngleSum_twoPath,
      hc 0 1 rfl, hc 1 2 rfl, hc 2 3 rfl, hc 3 4 rfl, hc 4 5 rfl, hc 5 6 rfl,
      hc 6 7 rfl, hc 7 8 rfl, hc 8 9 rfl, hc 9 10 rfl, hc 10 11 rfl, hc 11 0 rfl]
    abel
  rw [hsum]
  exact cycleAngleSum_eq_zero_iff_exists_chordAngles isSimpleCyclePartition_fig1Partition θ

end ChordalDecomposition

/-! ### Section 3.2: Explicit 3- and 4-Cycle Polynomials and Split Bilinear Systems -/

section ThreeFourCyclePolynomials

/-- Explicit cubic 3-cycle polynomial in diagonal bus variables `c₁₁, c₂₂, c₃₃` and edge variables
`c₁₂, c₂₃, c₃₁, s₁₂, s₂₃, s₃₁`. -/
def threeCyclePoly (c₁₁ c₂₂ c₃₃ c₁₂ c₂₃ c₃₁ s₁₂ s₂₃ s₃₁ : ℝ) : ℝ :=
  c₁₂ * (c₂₃ * c₃₁ - s₂₃ * s₃₁) - s₁₂ * (s₂₃ * c₃₁ + c₂₃ * s₃₁) - c₁₁ * c₂₂ * c₃₃

theorem threeCyclePoly_def (c₁₁ c₂₂ c₃₃ c₁₂ c₂₃ c₃₁ s₁₂ s₂₃ s₃₁ : ℝ) :
    threeCyclePoly c₁₁ c₂₂ c₃₃ c₁₂ c₂₃ c₃₁ s₁₂ s₂₃ s₃₁ =
      c₁₂ * (c₂₃ * c₃₁ - s₂₃ * s₃₁) - s₁₂ * (s₂₃ * c₃₁ + c₂₃ * s₃₁) - c₁₁ * c₂₂ * c₃₃ := by rfl

/-- Explicit quartic 4-cycle polynomial in diagonal bus variables `c₁₁, c₂₂, c₃₃, c₄₄` and edge
variables `c₁₂, c₂₃, c₃₄, c₄₁, s₁₂, s₂₃, s₃₄, s₄₁`. -/
def fourCyclePoly (c₁₁ c₂₂ c₃₃ c₄₄ c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁ : ℝ) : ℝ :=
  (c₁₂ * c₃₄ - s₁₂ * s₃₄) * (c₂₃ * c₄₁ - s₂₃ * s₄₁) -
    (s₁₂ * c₃₄ + c₁₂ * s₃₄) * (s₂₃ * c₄₁ + c₂₃ * s₄₁) - c₁₁ * c₂₂ * c₃₃ * c₄₄

theorem fourCyclePoly_def (c₁₁ c₂₂ c₃₃ c₄₄ c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁ : ℝ) :
    fourCyclePoly c₁₁ c₂₂ c₃₃ c₄₄ c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁ =
      (c₁₂ * c₃₄ - s₁₂ * s₃₄) * (c₂₃ * c₄₁ - s₂₃ * s₄₁) -
        (s₁₂ * c₃₄ + c₁₂ * s₃₄) * (s₂₃ * c₄₁ + c₂₃ * s₄₁) - c₁₁ * c₂₂ * c₃₃ * c₄₄ := by rfl

/-- Specialization of `cycleCosPoly 3 c s - ∏ i, cDiag i` to `threeCyclePoly`. -/
theorem cycleCosPoly_three_sub_eq_threeCyclePoly (cDiag c s : Fin 3 → ℝ) :
    cycleCosPoly 3 c s - ∏ i : Fin 3, cDiag i =
      threeCyclePoly (cDiag 0) (cDiag 1) (cDiag 2) (c 0) (c 1) (c 2) (s 0) (s 1) (s 2) := by
  rw [cycleCosPoly_three, Fin.prod_univ_three, threeCyclePoly_def]

/-- Specialization of `cycleCosPoly 4 c s - ∏ i, cDiag i` to `fourCyclePoly`. -/
theorem cycleCosPoly_four_sub_eq_fourCyclePoly (cDiag c s : Fin 4 → ℝ) :
    cycleCosPoly 4 c s - ∏ i : Fin 4, cDiag i =
      fourCyclePoly (cDiag 0) (cDiag 1) (cDiag 2) (cDiag 3)
        (c 0) (c 1) (c 2) (c 3) (s 0) (s 1) (s 2) (s 3) := by
  rw [cycleCosPoly_four, Fin.prod_univ_four, fourCyclePoly_def]

private lemma cos_eq_one_iff_coe_addCircle_eq_zero (x : ℝ) :
    Real.cos x = 1 ↔ (x : AddCircle (2 * Real.pi)) = 0 := by
  rw [Real.cos_eq_one_iff, AddCircle.coe_eq_zero_iff]; simp_rw [zsmul_eq_mul]

/-- Trigonometric split equivalence for a 4-cycle: `θ₁₂ + θ₂₃ + θ₃₄ + θ₄₁` vanishes in
`AddCircle (2 * π)` if and only if `sin (θ₁₂ + θ₃₄) = sin (-θ₂₃ - θ₄₁)` and
`cos (θ₁₂ + θ₃₄) = cos (-θ₂₃ - θ₄₁)`. -/
theorem fourCycle_sum_coe_eq_zero_iff_sin_cos_eq (θ₁₂ θ₂₃ θ₃₄ θ₄₁ : ℝ) :
    ((θ₁₂ + θ₂₃ + θ₃₄ + θ₄₁ : ℝ) : AddCircle (2 * Real.pi)) = 0 ↔
      Real.sin (θ₁₂ + θ₃₄) = Real.sin (-θ₂₃ - θ₄₁) ∧
        Real.cos (θ₁₂ + θ₃₄) = Real.cos (-θ₂₃ - θ₄₁) := by
  have hsum : θ₁₂ + θ₂₃ + θ₃₄ + θ₄₁ = (θ₁₂ + θ₃₄) - (-θ₂₃ - θ₄₁) := by ring
  rw [hsum, ← cos_eq_one_iff_coe_addCircle_eq_zero]
  constructor
  · intro hcos1
    rw [cos_eq_one_iff_coe_addCircle_eq_zero, AddCircle.coe_eq_zero_iff] at hcos1
    obtain ⟨k, hk⟩ := hcos1
    have hα : θ₁₂ + θ₃₄ = (-θ₂₃ - θ₄₁) + (k : ℝ) * (2 * Real.pi) := by
      rw [zsmul_eq_mul] at hk; linarith
    rw [hα]; exact ⟨Real.sin_add_int_mul_two_pi _ k, Real.cos_add_int_mul_two_pi _ k⟩
  · rintro ⟨hsin, hcos⟩
    rw [Real.cos_sub, hsin, hcos]; simpa only [sq] using Real.cos_sq_add_sin_sq (-θ₂₃ - θ₄₁)

/-- Sine-type bilinear 4-cycle polynomial `s₁₂ c₃₄ + c₁₂ s₃₄ + s₂₃ c₄₁ + c₂₃ s₄₁`. -/
def fourCycleSplitSin (c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁ : ℝ) : ℝ :=
  s₁₂ * c₃₄ + c₁₂ * s₃₄ + s₂₃ * c₄₁ + c₂₃ * s₄₁

theorem fourCycleSplitSin_def (c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁ : ℝ) :
    fourCycleSplitSin c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁ =
      s₁₂ * c₃₄ + c₁₂ * s₃₄ + s₂₃ * c₄₁ + c₂₃ * s₄₁ := by rfl

/-- Cosine-type bilinear 4-cycle polynomial `c₁₂ c₃₄ - s₁₂ s₃₄ - c₂₃ c₄₁ + s₂₃ s₄₁`. -/
def fourCycleSplitCos (c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁ : ℝ) : ℝ :=
  c₁₂ * c₃₄ - s₁₂ * s₃₄ - c₂₃ * c₄₁ + s₂₃ * s₄₁

theorem fourCycleSplitCos_def (c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁ : ℝ) :
    fourCycleSplitCos c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁ =
      c₁₂ * c₃₄ - s₁₂ * s₃₄ - c₂₃ * c₄₁ + s₂₃ * s₄₁ := by rfl

/-- Sine-type bilinear 3-cycle polynomial `s₁₂ c₃₃ + c₂₃ s₃₁ + s₂₃ c₃₁`. -/
def threeCycleSplitSin (c₃₃ c₂₃ c₃₁ s₁₂ s₂₃ s₃₁ : ℝ) : ℝ :=
  s₁₂ * c₃₃ + c₂₃ * s₃₁ + s₂₃ * c₃₁

theorem threeCycleSplitSin_def (c₃₃ c₂₃ c₃₁ s₁₂ s₂₃ s₃₁ : ℝ) :
    threeCycleSplitSin c₃₃ c₂₃ c₃₁ s₁₂ s₂₃ s₃₁ = s₁₂ * c₃₃ + c₂₃ * s₃₁ + s₂₃ * c₃₁ := by rfl

/-- Cosine-type bilinear 3-cycle polynomial `c₁₂ c₃₃ - c₂₃ c₃₁ + s₂₃ s₃₁`. -/
def threeCycleSplitCos (c₃₃ c₁₂ c₂₃ c₃₁ s₂₃ s₃₁ : ℝ) : ℝ :=
  c₁₂ * c₃₃ - c₂₃ * c₃₁ + s₂₃ * s₃₁

theorem threeCycleSplitCos_def (c₃₃ c₁₂ c₂₃ c₃₁ s₂₃ s₃₁ : ℝ) :
    threeCycleSplitCos c₃₃ c₁₂ c₂₃ c₃₁ s₂₃ s₃₁ = c₁₂ * c₃₃ - c₂₃ * c₃₁ + s₂₃ * s₃₁ := by rfl

/-- On the 4-cycle Jabr equality manifold (`c₁₂² + s₁₂² = c₁₁ c₂₂`, `c₂₃² + s₂₃² = c₂₂ c₃₃`,
`c₃₄² + s₃₄² = c₃₃ c₄₄`, `c₄₁² + s₄₁² = c₄₄ c₁₁`), `(q⁴₁)² + (q⁴₂)² = -2 * p₄`. -/
theorem fourCycleSplit_sq_add_sq_eq_neg_two_mul_fourCyclePoly
    {c₁₁ c₂₂ c₃₃ c₄₄ c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁ : ℝ}
    (hj₁₂ : c₁₂ ^ 2 + s₁₂ ^ 2 = c₁₁ * c₂₂) (hj₂₃ : c₂₃ ^ 2 + s₂₃ ^ 2 = c₂₂ * c₃₃)
    (hj₃₄ : c₃₄ ^ 2 + s₃₄ ^ 2 = c₃₃ * c₄₄) (hj₄₁ : c₄₁ ^ 2 + s₄₁ ^ 2 = c₄₄ * c₁₁) :
    fourCycleSplitSin c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁ ^ 2 +
        fourCycleSplitCos c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁ ^ 2 =
      -2 * fourCyclePoly c₁₁ c₂₂ c₃₃ c₄₄ c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁ := by
  rw [fourCycleSplitSin_def, fourCycleSplitCos_def, fourCyclePoly_def]
  have h13 : (c₁₂ ^ 2 + s₁₂ ^ 2) * (c₃₄ ^ 2 + s₃₄ ^ 2) = c₁₁ * c₂₂ * c₃₃ * c₄₄ := by
    rw [hj₁₂, hj₃₄]; ring
  have h24 : (c₂₃ ^ 2 + s₂₃ ^ 2) * (c₄₁ ^ 2 + s₄₁ ^ 2) = c₁₁ * c₂₂ * c₃₃ * c₄₄ := by
    rw [hj₂₃, hj₄₁]; ring
  linarith [show (s₁₂ * c₃₄ + c₁₂ * s₃₄ + s₂₃ * c₄₁ + c₂₃ * s₄₁) ^ 2 +
      (c₁₂ * c₃₄ - s₁₂ * s₃₄ - c₂₃ * c₄₁ + s₂₃ * s₄₁) ^ 2 =
    (c₁₂ ^ 2 + s₁₂ ^ 2) * (c₃₄ ^ 2 + s₃₄ ^ 2) + (c₂₃ ^ 2 + s₂₃ ^ 2) * (c₄₁ ^ 2 + s₄₁ ^ 2) -
      2 * ((c₁₂ * c₃₄ - s₁₂ * s₃₄) * (c₂₃ * c₄₁ - s₂₃ * s₄₁) -
        (s₁₂ * c₃₄ + c₁₂ * s₃₄) * (s₂₃ * c₄₁ + c₂₃ * s₄₁)) by ring]

/-- On the 4-cycle Jabr equality manifold, `q⁴₁ = 0 ∧ q⁴₂ = 0` holds if and only if `p₄ = 0`. -/
theorem fourCycleSplit_eq_zero_iff_fourCyclePoly_eq_zero
    {c₁₁ c₂₂ c₃₃ c₄₄ c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁ : ℝ}
    (hj₁₂ : c₁₂ ^ 2 + s₁₂ ^ 2 = c₁₁ * c₂₂) (hj₂₃ : c₂₃ ^ 2 + s₂₃ ^ 2 = c₂₂ * c₃₃)
    (hj₃₄ : c₃₄ ^ 2 + s₃₄ ^ 2 = c₃₃ * c₄₄) (hj₄₁ : c₄₁ ^ 2 + s₄₁ ^ 2 = c₄₄ * c₁₁) :
    (fourCycleSplitSin c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁ = 0 ∧
        fourCycleSplitCos c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁ = 0) ↔
      fourCyclePoly c₁₁ c₂₂ c₃₃ c₄₄ c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁ = 0 := by
  have hsos := fourCycleSplit_sq_add_sq_eq_neg_two_mul_fourCyclePoly hj₁₂ hj₂₃ hj₃₄ hj₄₁
  constructor
  · rintro ⟨h1, h2⟩; rw [h1, h2] at hsos; linarith
  · intro hp4; rw [hp4, mul_zero] at hsos
    exact ⟨by nlinarith [sq_nonneg (fourCycleSplitCos c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁)],
      by nlinarith [sq_nonneg (fourCycleSplitSin c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁)]⟩

/-- On the 3-cycle Jabr equality manifold (`c₁₂² + s₁₂² = c₁₁ c₂₂`, `c₂₃² + s₂₃² = c₂₂ c₃₃`,
`c₃₁² + s₃₁² = c₃₃ c₁₁`), `(q¹₃)² + (q²₃)² = -2 * c₃₃ * p₃`. -/
theorem threeCycleSplit_sq_add_sq_eq_neg_two_mul_threeCyclePoly
    {c₁₁ c₂₂ c₃₃ c₁₂ c₂₃ c₃₁ s₁₂ s₂₃ s₃₁ : ℝ}
    (hj₁₂ : c₁₂ ^ 2 + s₁₂ ^ 2 = c₁₁ * c₂₂) (hj₂₃ : c₂₃ ^ 2 + s₂₃ ^ 2 = c₂₂ * c₃₃)
    (hj₃₁ : c₃₁ ^ 2 + s₃₁ ^ 2 = c₃₃ * c₁₁) :
    threeCycleSplitSin c₃₃ c₂₃ c₃₁ s₁₂ s₂₃ s₃₁ ^ 2 +
        threeCycleSplitCos c₃₃ c₁₂ c₂₃ c₃₁ s₂₃ s₃₁ ^ 2 =
      -2 * c₃₃ * threeCyclePoly c₁₁ c₂₂ c₃₃ c₁₂ c₂₃ c₃₁ s₁₂ s₂₃ s₃₁ := by
  rw [threeCycleSplitSin_def, threeCycleSplitCos_def, threeCyclePoly_def]
  have h12 : (c₁₂ ^ 2 + s₁₂ ^ 2) * c₃₃ ^ 2 = c₁₁ * c₂₂ * c₃₃ ^ 2 := by rw [hj₁₂]
  have h231 : (c₂₃ ^ 2 + s₂₃ ^ 2) * (c₃₁ ^ 2 + s₃₁ ^ 2) = c₁₁ * c₂₂ * c₃₃ ^ 2 := by
    rw [hj₂₃, hj₃₁]; ring
  linarith [show (s₁₂ * c₃₃ + c₂₃ * s₃₁ + s₂₃ * c₃₁) ^ 2 +
      (c₁₂ * c₃₃ - c₂₃ * c₃₁ + s₂₃ * s₃₁) ^ 2 =
    (c₁₂ ^ 2 + s₁₂ ^ 2) * c₃₃ ^ 2 + (c₂₃ ^ 2 + s₂₃ ^ 2) * (c₃₁ ^ 2 + s₃₁ ^ 2) -
      2 * c₃₃ * (c₁₂ * (c₂₃ * c₃₁ - s₂₃ * s₃₁) - s₁₂ * (s₂₃ * c₃₁ + c₂₃ * s₃₁)) by ring]

/-- On the 3-cycle Jabr equality manifold (`c₁₂² + s₁₂² = c₁₁ c₂₂`, `c₂₃² + s₂₃² = c₂₂ c₃₃`,
`c₃₁² + s₃₁² = c₃₃ c₁₁`), `q¹₃ = 0 ∧ q²₃ = 0` holds if and only if `p₃ = 0`. -/
theorem threeCycleSplit_eq_zero_iff_threeCyclePoly_eq_zero
    {c₁₁ c₂₂ c₃₃ c₁₂ c₂₃ c₃₁ s₁₂ s₂₃ s₃₁ : ℝ}
    (hj₁₂ : c₁₂ ^ 2 + s₁₂ ^ 2 = c₁₁ * c₂₂) (hj₂₃ : c₂₃ ^ 2 + s₂₃ ^ 2 = c₂₂ * c₃₃)
    (hj₃₁ : c₃₁ ^ 2 + s₃₁ ^ 2 = c₃₃ * c₁₁) :
    (threeCycleSplitSin c₃₃ c₂₃ c₃₁ s₁₂ s₂₃ s₃₁ = 0 ∧
        threeCycleSplitCos c₃₃ c₁₂ c₂₃ c₃₁ s₂₃ s₃₁ = 0) ↔
      threeCyclePoly c₁₁ c₂₂ c₃₃ c₁₂ c₂₃ c₃₁ s₁₂ s₂₃ s₃₁ = 0 := by
  by_cases hc₃₃ : c₃₃ = 0
  · have hc₂₃ : c₂₃ = 0 := by
      have : c₂₃ ^ 2 + s₂₃ ^ 2 = 0 := by rw [hj₂₃, hc₃₃, mul_zero]
      nlinarith [sq_nonneg s₂₃]
    have hs₂₃ : s₂₃ = 0 := by
      have : c₂₃ ^ 2 + s₂₃ ^ 2 = 0 := by rw [hj₂₃, hc₃₃, mul_zero]
      nlinarith [sq_nonneg c₂₃]
    have hc₃₁ : c₃₁ = 0 := by
      have : c₃₁ ^ 2 + s₃₁ ^ 2 = 0 := by rw [hj₃₁, hc₃₃, zero_mul]
      nlinarith [sq_nonneg s₃₁]
    have hs₃₁ : s₃₁ = 0 := by
      have : c₃₁ ^ 2 + s₃₁ ^ 2 = 0 := by rw [hj₃₁, hc₃₃, zero_mul]
      nlinarith [sq_nonneg c₃₁]
    simp [threeCycleSplitSin_def, threeCycleSplitCos_def, threeCyclePoly_def,
      hc₃₃, hc₂₃, hs₂₃, hc₃₁, hs₃₁]
  · have hsos := threeCycleSplit_sq_add_sq_eq_neg_two_mul_threeCyclePoly hj₁₂ hj₂₃ hj₃₁
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2] at hsos
      have hmul : (-2 * c₃₃) * threeCyclePoly c₁₁ c₂₂ c₃₃ c₁₂ c₂₃ c₃₁ s₁₂ s₂₃ s₃₁ = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hc₃₃)
    · intro hp3; rw [hp3, mul_zero] at hsos
      exact ⟨by nlinarith [sq_nonneg (threeCycleSplitCos c₃₃ c₁₂ c₂₃ c₃₁ s₂₃ s₃₁)],
        by nlinarith [sq_nonneg (threeCycleSplitSin c₃₃ c₂₃ c₃₁ s₁₂ s₂₃ s₃₁)]⟩

end ThreeFourCyclePolynomials

end Papers.arxiv_2604_00664

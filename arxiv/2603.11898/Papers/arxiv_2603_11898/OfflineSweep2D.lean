module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Frank Staals, "On
   strictly output sensitive color frequency reporting", arXiv:2603.11898,
   https://arxiv.org/abs/2603.11898, DOI: https://doi.org/10.46298/dmtcs.17715. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11898.OfflinePathFC
public import Papers.arxiv_2603_11898.SweepSkeleton

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 Support: Streaming Bucket Primitives and 2D Linear-Space Dominance Sweep

Provides the shared streaming/bucket infrastructure (`totalOutputComplexity`, `streamEmptyQueries`,
`answerBucket`, `sliceBuckets`, `offlineCorrect_of_perm`) and the linear-space `O(n + m)` 2D
offline dominance sweep (`sweep2D`, `dominanceOfflineSweep2D`) used by `OfflineSweep.lean`
(`lem:dominanceOfflineSweep`) and `OfflineTwinSweep.lean` / `OfflineThreeSided.lean`.

## Main definitions

* `totalOutputComplexity`, `streamEmptyQueries`, `answerBucket`, `sliceBuckets`.
* `stackLiveSpace`, `stackCatSum`, `headCatSize`, `stackDsSize`, `sweep2D`,
  `dominanceOfflineSweep2D`.

## Main results

* `streamEmptyQueries_spec`, `answerBucket_spec`, `offlineCorrect_of_perm`, `sweep2D_spec`,
  `logBase_two_le_self`, `colorWeight_eq_zero_of_compress`.
-/

public section

namespace Papers.arxiv_2603_11898

/-! ### Common Output-Complexity, Streaming, and Bucket-Slice Helpers -/

/-- Total output complexity `K = ∑_{q ∈ Qs} k_q` across an offline query batch `Qs`. -/
@[expose] public def totalOutputComplexity {d φ : ℕ} {α W γ : Type*} [AddCommMonoid W]
    [DecidableEq W] (P : PointSet d φ α W) (pred : γ → (Fin d → α) → Prop)
    [∀ q, DecidablePred (pred q)] (Qs : List γ) : ℕ :=
  (Qs.map fun q ↦ outputComplexity P (pred q)).sum

/-- Total output complexity of the empty query batch is `0`. -/
@[simp] public theorem totalOutputComplexity_nil {d φ : ℕ} {α W γ : Type*} [AddCommMonoid W]
    [DecidableEq W] (P : PointSet d φ α W) (pred : γ → (Fin d → α) → Prop)
    [∀ q, DecidablePred (pred q)] :
    totalOutputComplexity P pred ([] : List γ) = 0 := rfl

/-- Total output complexity of `q :: Qs`. -/
@[simp] public theorem totalOutputComplexity_cons {d φ : ℕ} {α W γ : Type*} [AddCommMonoid W]
    [DecidableEq W] (P : PointSet d φ α W) (pred : γ → (Fin d → α) → Prop)
    [∀ q, DecidablePred (pred q)] (q : γ) (Qs : List γ) :
    totalOutputComplexity P pred (q :: Qs) =
      outputComplexity P (pred q) + totalOutputComplexity P pred Qs := rfl

/-- Stream empty reports `[]` for queries known to contain no points. -/
public def streamEmptyQueries {φ : ℕ} {W γq : Type*} (baseSpace : ℕ) :
    List (ℕ × γq) → StreamRun (List (ℕ × List (Fin φ × W)))
  | [] => ⟨[], 1, baseSpace⟩
  | (qid, _) :: rest =>
    let r := streamEmptyQueries baseSpace rest
    ⟨(qid, []) :: r.trace, r.steps + 1, max baseSpace r.peakSpace⟩

/-- Stream answers one query at a time for a leaf bucket `b` using a single reusable `ColorAcc`
(charged inside `baseSpace`), decompressing each query's report immediately into the write-only
output stream and clearing `ColorAcc` before the next query. -/
public def answerBucket {φ n' : ℕ} {W γq : Type*} [AddCommMonoid W] [DecidableEq W]
    (origColor : Array (Fin φ)) (baseSpace : ℕ)
    (solveOne : γq → ColorAcc n' W → Timed (ColorAcc n' W)) :
    List (ℕ × γq) → StreamRun (List (ℕ × List (Fin φ × W)))
  | [] => ⟨[], 1, baseSpace⟩
  | (qid, q) :: rest =>
    let r1 := solveOne q (ColorAcc.empty n' W)
    let rRep := r1.val.report
    let rDec := decompressReport origColor rRep.val
    let rRest := answerBucket origColor baseSpace solveOne rest
    ⟨(qid, rDec.val) :: rRest.trace,
      r1.steps + rRep.steps + rDec.steps + rRep.steps + rRest.steps + 1,
      max baseSpace rRest.peakSpace⟩

/-- Concatenation of leaf buckets in the index interval `[id0, id1)`. -/
@[expose] public def sliceBuckets {γq : Type*} (buckets : Array (List (ℕ × γq)))
    (id0 id1 : ℕ) : List (ℕ × γq) :=
  ((buckets.toList.drop id0).take (id1 - id0)).flatten

public theorem sliceBuckets_self {γq : Type*} (buckets : Array (List (ℕ × γq))) (i : ℕ) :
    sliceBuckets buckets i i = [] := by
  simp [sliceBuckets]

public theorem sliceBuckets_succ {γq : Type*} (buckets : Array (List (ℕ × γq))) (i : ℕ)
    (hi : i < buckets.size) : sliceBuckets buckets i (i + 1) = buckets[i] := by
  have hlt : i < buckets.toList.length := by simpa using hi
  simp only [sliceBuckets, Nat.add_sub_cancel_left]
  rw [List.drop_eq_getElem_cons hlt]
  simp

public theorem sliceBuckets_append {γq : Type*} (buckets : Array (List (ℕ × γq)))
    {id0 idm id1 : ℕ} (h1 : id0 ≤ idm) (h2 : idm ≤ id1) :
    sliceBuckets buckets id0 id1 =
      sliceBuckets buckets id0 idm ++ sliceBuckets buckets idm id1 := by
  simp only [sliceBuckets, ← List.flatten_append]
  congr 1
  have hsub : id1 - id0 = (idm - id0) + (id1 - idm) := by omega
  rw [hsub, List.take_add, List.drop_drop]
  have hadd : id0 + (idm - id0) = idm := by omega
  rw [hadd]

public theorem sliceBuckets_all {γq : Type*} (buckets : Array (List (ℕ × γq))) :
    sliceBuckets buckets 0 buckets.size = buckets.toList.flatten := by
  simp [sliceBuckets, List.take_of_length_le]


public theorem streamEmptyQueries_spec {d φ : ℕ} {α W γq : Type*} [AddCommMonoid W] [DecidableEq W]
    (P : PointSet d φ α W) (pred : γq → (Fin d → α) → Prop) [∀ q, DecidablePred (pred q)]
    (baseSpace : ℕ) (emptyQs : List (ℕ × γq))
    (hzero : ∀ e ∈ emptyQs, ∀ c : Fin φ, colorWeight P (pred e.2) c = 0) :
    let r := streamEmptyQueries (φ := φ) (W := W) baseSpace emptyQs
    r.trace.map Prod.fst = emptyQs.map Prod.fst ∧
      r.steps = emptyQs.length + 1 ∧
      r.peakSpace = baseSpace ∧
      ∀ e ∈ emptyQs, ∃ out, (e.1, out) ∈ r.trace ∧ CorrectReport P (pred e.2) out := by
  induction emptyQs with
  | nil => exact ⟨rfl, rfl, rfl, fun _ h ↦ by cases h⟩
  | cons a tl ih =>
    rcases a with ⟨qid, q⟩
    obtain ⟨hfst, hst, hpk, hcorr⟩ := ih (fun e he ↦ hzero e (List.mem_cons_of_mem _ he))
    refine ⟨by simp [streamEmptyQueries, hfst], by simp [streamEmptyQueries, hst],
      by simp [streamEmptyQueries, hpk], ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | htl
    · refine ⟨[], List.mem_cons_self, ⟨List.nodup_nil, fun _ _ h ↦ (by cases h), fun c hc ↦ ?_⟩⟩
      exact absurd (hzero (qid, q) List.mem_cons_self c) hc
    · obtain ⟨out, hout, hcr⟩ := hcorr e htl
      exact ⟨out, List.mem_cons_of_mem _ hout, hcr⟩

public theorem answerBucket_spec {d φ : ℕ} {α W γq : Type*} [AddCommMonoid W] [DecidableEq W]
    (P : PointSet d φ α W) (pred : γq → (Fin d → α) → Prop) [∀ q, DecidablePred (pred q)]
    (cp : CompressedPointSet d φ α W)
    (hcomp : ∀ q : γq,
      outputComplexity cp.points (pred q) = outputComplexity P (pred q) ∧
      ∀ out : List (Fin cp.numColors × W),
        CorrectReport cp.points (pred q) out →
        CorrectReport P (pred q) (decompressReport cp.origColor out).val ∧
        (decompressReport cp.origColor out).steps = outputComplexity P (pred q) + 1)
    (baseSpace Q0 Q1 : ℕ)
    (solveOne : γq → ColorAcc cp.numColors W → Timed (ColorAcc cp.numColors W))
    (b : List (ℕ × γq))
    (hsolve : ∀ e ∈ b,
      let r := solveOne e.2 (ColorAcc.empty cp.numColors W)
      r.val.Valid ∧
      (∀ c : Fin cp.numColors, r.val.totals c = colorWeight cp.points (pred e.2) c) ∧
      r.steps ≤ Q0 + Q1 * outputComplexity cp.points (pred e.2)) :
    let r := answerBucket cp.origColor baseSpace solveOne b
    r.trace.map Prod.fst = b.map Prod.fst ∧
      r.peakSpace = baseSpace ∧
      r.steps ≤ b.length * (Q0 + 4) +
        (Q1 + 3) * (b.map fun e ↦ outputComplexity P (pred e.2)).sum + 1 ∧
      ∀ e ∈ b, ∃ out, (e.1, out) ∈ r.trace ∧ CorrectReport P (pred e.2) out := by
  induction b with
  | nil =>
    exact ⟨rfl, rfl, by simp [answerBucket], fun _ h ↦ by cases h⟩
  | cons a tl ih =>
    rcases a with ⟨qid, q⟩
    obtain ⟨hv, htot, hst1⟩ := hsolve (qid, q) List.mem_cons_self
    obtain ⟨hrep_corr, hrep_st⟩ := ColorAcc.report_correct hv htot
    obtain ⟨hk_eq, hdec⟩ := hcomp q
    obtain ⟨hdec_corr, hdec_st⟩ := hdec _ hrep_corr
    obtain ⟨hfst, hpk, hst_tl, hcorr_tl⟩ := ih (fun e he ↦ hsolve e (List.mem_cons_of_mem _ he))
    refine ⟨by simp [answerBucket, hfst], by simp [answerBucket, hpk], ?_, ?_⟩
    · simp only [answerBucket, List.length_cons, List.map_cons, List.sum_cons]
      dsimp only at hst1 hrep_st hdec_st
      rw [hk_eq] at hst1 hrep_st
      rw [hrep_st, hdec_st]
      have hmul1 : (tl.length + 1) * (Q0 + 4) = tl.length * (Q0 + 4) + (Q0 + 4) := by ring
      have hmul2 : (Q1 + 3) * (outputComplexity P (pred q) +
            (tl.map fun e ↦ outputComplexity P (pred e.2)).sum) =
          (Q1 + 3) * outputComplexity P (pred q) +
          (Q1 + 3) * (tl.map fun e ↦ outputComplexity P (pred e.2)).sum := by ring
      have hmul3 : (Q1 + 3) * outputComplexity P (pred q) =
          Q1 * outputComplexity P (pred q) + 3 * outputComplexity P (pred q) := by ring
      omega
    · intro e he
      rcases List.mem_cons.mp he with rfl | htl
      · exact ⟨_, List.mem_cons_self, hdec_corr⟩
      · obtain ⟨out, hout, hcr⟩ := hcorr_tl e htl
        exact ⟨out, List.mem_cons_of_mem _ hout, hcr⟩

/-- Assemble `OfflineCorrect` from a trace whose query indices are a permutation of
`(indexQueriesAux 0 Qs).val` and whose entries are all `CorrectReport`s. -/
public theorem offlineCorrect_of_perm {d φ : ℕ} {α W γq : Type*} [AddCommMonoid W] [DecidableEq W]
    (P : PointSet d φ α W) (pred : γq → (Fin d → α) → Prop) [∀ q, DecidablePred (pred q)]
    (Qs : List γq) (allQs : List (ℕ × γq))
    (trace : List (ℕ × List (Fin φ × W)))
    (hperm : allQs.Perm (indexQueriesAux 0 Qs).val)
    (hfst : trace.map Prod.fst = allQs.map Prod.fst)
    (hcorr : ∀ e ∈ allQs, ∃ out, (e.1, out) ∈ trace ∧ CorrectReport P (pred e.2) out) :
    OfflineCorrect P pred Qs trace := by
  obtain ⟨hlen_i, _, hnd_i, _, hmem_i, _, _⟩ := indexQueriesAux_props 0 Qs
  refine ⟨?_, ?_, ?_⟩
  · have h1 : trace.length = (trace.map Prod.fst).length := (List.length_map _).symm
    rw [h1, hfst, List.length_map, hperm.length_eq, hlen_i]
  · rw [hfst]
    exact (hperm.map Prod.fst).nodup_iff.mpr hnd_i
  · intro i
    have hi_mem : (i.val, Qs[i]) ∈ allQs := by
      have h := hmem_i i; simp only [zero_add] at h
      exact hperm.symm.subset h
    exact hcorr (i.val, Qs[i]) hi_mem


/-! ### Part 1: Linear-Space 2D Offline Dominance Sweep (`sweep2D`) -/

/-- Total live space of all `PathFrame`s currently on the active root-to-leaf stack. -/
@[expose] public def stackLiveSpace {φ : ℕ} {α W : Type*} : List (PathFrame φ α W) → ℕ
  | [] => 0
  | f :: rest => f.size + stackLiveSpace rest

/-- Live space of the empty stack is `0`. -/
@[simp] public theorem stackLiveSpace_nil {φ : ℕ} {α W : Type*} :
    stackLiveSpace ([] : List (PathFrame φ α W)) = 0 := rfl

/-- Live space of `f :: rest`. -/
@[simp] public theorem stackLiveSpace_cons {φ : ℕ} {α W : Type*} (f : PathFrame φ α W)
    (rest : List (PathFrame φ α W)) :
    stackLiveSpace (f :: rest) = f.size + stackLiveSpace rest := rfl

/-- Total cascaded catalog entries across all frames currently on the active stack. -/
@[expose] public def stackCatSum {φ : ℕ} {α W : Type*} : List (PathFrame φ α W) → ℕ
  | [] => 0
  | f :: rest => f.cat.size + stackCatSum rest

/-- Catalog sum of the empty stack is `0`. -/
@[simp] public theorem stackCatSum_nil {φ : ℕ} {α W : Type*} :
    stackCatSum ([] : List (PathFrame φ α W)) = 0 := rfl

/-- Catalog sum of `f :: rest`. -/
@[simp] public theorem stackCatSum_cons {φ : ℕ} {α W : Type*} (f : PathFrame φ α W)
    (rest : List (PathFrame φ α W)) :
    stackCatSum (f :: rest) = f.cat.size + stackCatSum rest := rfl

/-- Size of the head (bottom-most) catalog on the active stack (`0` if empty). -/
@[expose] public def headCatSize {φ : ℕ} {α W : Type*} : List (PathFrame φ α W) → ℕ
  | [] => 0
  | f :: _ => f.cat.size

/-- Head catalog size of the empty stack is `0`. -/
@[simp] public theorem headCatSize_nil {φ : ℕ} {α W : Type*} :
    headCatSize ([] : List (PathFrame φ α W)) = 0 := rfl

/-- Head catalog size of `f :: rest`. -/
@[simp] public theorem headCatSize_cons {φ : ℕ} {α W : Type*} (f : PathFrame φ α W)
    (rest : List (PathFrame φ α W)) : headCatSize (f :: rest) = f.cat.size := rfl

/-- Total size of all 1D hive-graph structures currently on the active stack. -/
@[expose] public def stackDsSize {φ : ℕ} {α W : Type*} : List (PathFrame φ α W) → ℕ
  | [] => 0
  | f :: rest => (match f.dsY with | none => 0 | some ds => ds.size) + stackDsSize rest

/-- DS size sum of the empty stack is `0`. -/
@[simp] public theorem stackDsSize_nil {φ : ℕ} {α W : Type*} :
    stackDsSize ([] : List (PathFrame φ α W)) = 0 := rfl

/-- DS size sum of `f :: rest`. -/
@[simp] public theorem stackDsSize_cons {φ : ℕ} {α W : Type*} (f : PathFrame φ α W)
    (rest : List (PathFrame φ α W)) :
    stackDsSize (f :: rest) =
      (match f.dsY with | none => 0 | some ds => ds.size) + stackDsSize rest := rfl

public theorem stackLiveSpace_eq {φ : ℕ} {α W : Type*} (st : List (PathFrame φ α W)) :
    stackLiveSpace st = stackCatSum st + stackDsSize st + st.length := by
  induction st with
  | nil => rfl
  | cons f rest ih =>
    rcases f with ⟨cat, dsY⟩
    cases dsY <;>
      simp only [stackLiveSpace, PathFrame.size_eq_add, stackCatSum, stackDsSize,
        List.length_cons] <;>
      omega

/-- Push a newly built `PathFrame` onto `stack` while preserving the telescoping catalog bound
`3 * stackCatSum + headCatSize ≤ 4 * stackOrigSum`. -/
public theorem push_cat_telescope {φ : ℕ} {α W : Type*}
    (f : PathFrame φ α W) (st : List (PathFrame φ α W)) (o origSum : ℕ)
    (hcat : f.cat.size ≤ o + headCatSize st / 4)
    (htel : 3 * stackCatSum st + headCatSize st ≤ 4 * origSum) :
    3 * stackCatSum (f :: st) + headCatSize (f :: st) ≤ 4 * (o + origSum) := by
  cases f
  dsimp only at hcat
  simp only [stackCatSum, headCatSize]
  omega

/-- Left-to-right streaming 2D offline dominance sweep over a `SweepSkel`, maintaining an active
root-to-leaf `PathFrame` stack (`OfflinePathFC`) and destroying every sibling's structures before
entering the next sibling. -/
public def sweep2D {φ n' : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W] [DecidableEq W]
    (origColor : Array (Fin φ))
    (buckets : Array (List (ℕ × DominanceQuery 2 α))) :
    SweepSkel α (ColoredPoint 2 n' α W) →
      List (PathFrame n' α W) → PointSet 2 n' α W → ℕ →
      StreamRun (List (ℕ × List (Fin φ × W)))
  | .empty, _, _, curSpace => ⟨[], 1, curSpace⟩
  | .xLeaf lid _ pts, stack, _, curSpace =>
    let proj := pts.map ColoredPoint.dropHead
    let rDs := OneDimDominanceDS.buildTimed proj
    let parentCat := (stack.head?.map PathFrame.cat).getD #[]
    let rCat := buildPathCatTimed rDs.val.hive.topCatalog parentCat
    let frame : PathFrame n' α W := ⟨rCat.val, some rDs.val⟩
    let stack' := frame :: stack
    let leafSpace := curSpace + frame.size
    let b := buckets[lid]?.getD []
    let rAns := answerBucket origColor leafSpace
      (fun q acc ↦ queryActivePath2D stack' (q.corner 1) acc) b
    ⟨rAns.trace, pts.length + rDs.steps + rCat.steps + rAns.steps + 2, rAns.peakSpace⟩
  | .level root, stack, _, curSpace =>
    let r := sweep2D origColor buckets root stack [] curSpace
    ⟨r.trace, r.steps + 1, r.peakSpace⟩
  | .router _ l r, stack, prefAcc, curSpace =>
    let parentCat := (stack.head?.map PathFrame.cat).getD #[]
    let rCat := buildPathCatTimed [] parentCat
    let frame : PathFrame n' α W := ⟨rCat.val, none⟩
    let stack' := frame :: stack
    let midSpace := curSpace + frame.size
    let rL := sweep2D origColor buckets l stack' prefAcc midSpace
    let lPts := l.points
    let prefR := prefAcc ++ lPts
    let transSpace := midSpace + prefAcc.length + lPts.length + 1
    let rR := sweep2D origColor buckets r stack' prefR (midSpace + lPts.length)
    ⟨rL.trace ++ rR.trace,
      rCat.steps + rL.steps + prefAcc.length + l.size + rR.steps + 2,
      max (max rL.peakSpace transSpace) rR.peakSpace⟩
  | .strip _ child, stack, prefAcc, curSpace =>
    let proj := prefAcc.map ColoredPoint.dropHead
    let rDs := OneDimDominanceDS.buildTimed proj
    let parentCat := (stack.head?.map PathFrame.cat).getD #[]
    let rCat := buildPathCatTimed rDs.val.hive.topCatalog parentCat
    let frame : PathFrame n' α W := ⟨rCat.val, some rDs.val⟩
    let stack' := frame :: stack
    let rCh := sweep2D origColor buckets child stack' [] (curSpace + frame.size)
    ⟨rCh.trace, prefAcc.length + rDs.steps + rCat.steps + rCh.steps + 2, rCh.peakSpace⟩

/-- Helper: pushing a frame built with `buildPathCatTimed` onto a valid `PathStackValid` stack
preserves `PathStackValid` when `dsY` is `none` (router) or `some ds` (strip/leaf). -/
public theorem push_pathStackValid_none {n' : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W]
    {stack : List (PathFrame n' α W)} {stackPts : List (PointSet 1 n' α W)}
    (hval : PathStackValid stack stackPts) :
    let parentCat := (stack.head?.map PathFrame.cat).getD #[]
    let rCat := buildPathCatTimed ([] : List (α × Option ℕ)) parentCat
    PathStackValid (⟨rCat.val, none⟩ :: stack) ([] :: stackPts) := by
  cases stack with
  | nil =>
    cases stackPts with
    | nil =>
      obtain ⟨_, _, hpw, _⟩ := buildPathCatTimed_spec ([] : List (α × Option ℕ)) #[]
        List.Pairwise.nil List.Pairwise.nil
      exact ⟨hpw, rfl⟩
    | cons _ _ => exact False.elim hval
  | cons fPar rest =>
    have hpwP : (fPar.cat.toList.map PathEntry.key).Pairwise (· < ·) := by
      cases rest with
      | nil =>
        cases stackPts with
        | nil => exact False.elim hval
        | cons _ tl => cases tl with | nil => exact hval.1 | cons _ _ => exact False.elim hval
      | cons _ _ =>
        cases stackPts with
        | nil => exact False.elim hval
        | cons _ tl => cases tl with | nil => exact False.elim hval | cons _ _ => exact hval.1
    obtain ⟨_, _, hpw, hstep⟩ := buildPathCatTimed_spec ([] : List (α × Option ℕ)) fPar.cat
      List.Pairwise.nil hpwP
    cases stackPts with
    | nil => cases rest <;> exact False.elim hval
    | cons PPar restP =>
      exact ⟨hpw, fun qy pos hpos ↦ ⟨(hstep qy pos hpos).2.1, rfl⟩, hval⟩

public theorem push_pathStackValid_some {n' : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    {stack : List (PathFrame n' α W)} {stackPts : List (PointSet 1 n' α W)}
    (hval : PathStackValid stack stackPts) (P1 : PointSet 1 n' α W) :
    let ds := (OneDimDominanceDS.buildTimed P1).val
    let parentCat := (stack.head?.map PathFrame.cat).getD #[]
    let rCat := buildPathCatTimed ds.hive.topCatalog parentCat
    PathStackValid (⟨rCat.val, some ds⟩ :: stack) (P1 :: stackPts) := by
  obtain ⟨_, _, hpwO, _, hqO, _⟩ := lemma_1d_dominance_fc_weighted hzero P1
  set ds := (OneDimDominanceDS.buildTimed P1).val
  cases stack with
  | nil =>
    cases stackPts with
    | nil =>
      obtain ⟨_, _, hpw, hstep⟩ := buildPathCatTimed_spec ds.hive.topCatalog #[]
        hpwO List.Pairwise.nil
      refine ⟨hpw, fun qy pos hpos ↦ ?_⟩
      dsimp only [List.head?, Option.map_none, Option.getD_none]
      have horig := (hstep qy pos hpos).1
      rw [horig]
      exact hqO qy
    | cons _ _ => exact False.elim hval
  | cons fPar rest =>
    have hpwP : (fPar.cat.toList.map PathEntry.key).Pairwise (· < ·) := by
      cases rest with
      | nil =>
        cases stackPts with
        | nil => exact False.elim hval
        | cons _ tl => cases tl with | nil => exact hval.1 | cons _ _ => exact False.elim hval
      | cons _ _ =>
        cases stackPts with
        | nil => exact False.elim hval
        | cons _ tl => cases tl with | nil => exact False.elim hval | cons _ _ => exact hval.1
    obtain ⟨_, _, hpw, hstep⟩ := buildPathCatTimed_spec ds.hive.topCatalog fPar.cat hpwO hpwP
    cases stackPts with
    | nil => cases rest <;> exact False.elim hval
    | cons PPar restP =>
      refine ⟨hpw, fun qy pos hpos ↦ ?_, hval⟩
      obtain ⟨horig, hup, _⟩ := hstep qy pos hpos
      dsimp only [List.head?, Option.map_some, Option.getD_some]
      refine ⟨hup, ?_⟩
      rw [horig]
      exact hqO qy

public theorem headCatSize_eq {n' : ℕ} {α W : Type*} (st : List (PathFrame n' α W)) :
    ((st.head?.map PathFrame.cat).getD #[]).size = headCatSize st := by
  cases st <;> rfl

public theorem pathStackValid_head_pw {n' : ℕ} {α W : Type*} [LinearOrder α]
    [AddCommMonoid W] [DecidableEq W]
    {st : List (PathFrame n' α W)} {ps : List (PointSet 1 n' α W)}
    (hv : PathStackValid st ps) :
    (((st.head?.map PathFrame.cat).getD #[]).toList.map PathEntry.key).Pairwise (· < ·) := by
  cases st with
  | nil => exact List.Pairwise.nil
  | cons f rest =>
    cases rest with
    | nil =>
      cases ps with
      | nil => exact False.elim hv
      | cons _ tl => cases tl with | nil => exact hv.1 | cons _ _ => exact False.elim hv
    | cons _ _ =>
      cases ps with
      | nil => exact False.elim hv
      | cons _ tl => cases tl with | nil => exact False.elim hv | cons _ _ => exact hv.1

/-- Mutual correctness, peak-space, and step-bound theorem for `sweep2D`. -/
public theorem sweep2D_spec {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (P : PointSet 2 φ α W) (cp : CompressedPointSet 2 φ α W)
    (hcomp : ∀ q : DominanceQuery 2 α,
      outputComplexity cp.points q.contains = outputComplexity P q.contains ∧
      ∀ out : List (Fin cp.numColors × W),
        CorrectReport cp.points q.contains out →
        CorrectReport P q.contains (decompressReport cp.origColor out).val ∧
        (decompressReport cp.origColor out).steps = outputComplexity P q.contains + 1)
    (rootSkel : SweepSkel α (ColoredPoint 2 cp.numColors α W))
    (hroot_perm : rootSkel.points.Perm cp.points)
    (buckets : Array (List (ℕ × DominanceQuery 2 α)))
    (numLeaves s maxDepth baseSpace : ℕ)
    (hB_sz : buckets.size = numLeaves)
    (hB_rt : ∀ (lid : Fin numLeaves) (b : List (ℕ × DominanceQuery 2 α))
      (e : ℕ × DominanceQuery 2 α),
      buckets[lid.val]? = some b → e ∈ b →
        (routeSweepQuery rootSkel (e.2.corner 0)).val = some lid.val)
    (nd : SweepSkel α (ColoredPoint 2 cp.numColors α W)) :
    let N := cp.points.length
    let G := max 1 (Nat.clog 2 (max 1 N))
    let C1d := 42 * G + 180
    let Q0 := Nat.clog 2 (8 * N + 1) + 7 * (maxDepth * (Nat.clog 2 s + 2) + 1) + 7
    let Q1 := 2 * (maxDepth + 1) + 3
    let maxPeak := baseSpace + 12 * N + 2 * (maxDepth * (Nat.clog 2 s + 2) + 1) + 4
    -- Part 1: `ValidTree`
    (∀ {depth id0 id1 : ℕ}, depth ≤ maxDepth → id1 ≤ numLeaves →
      nd.ValidTree (fun p ↦ p.coord 0) s depth id0 id1 →
      ∀ (stack : List (PathFrame cp.numColors α W))
        (stackPts : List (PointSet 1 cp.numColors α W))
        (ancPts rightPts : PointSet 2 cp.numColors α W)
        (activePref curSpace : ℕ),
        PathStackValid stack stackPts →
        stackPts.flatten.Perm (ancPts.map ColoredPoint.dropHead) →
        (ancPts ++ nd.points ++ rightPts).Perm rootSkel.points →
        (∀ p ∈ ancPts, ∀ u ∈ nd.points, p.coord 0 < u.coord 0) →
        (∀ qx lid, id0 ≤ lid → lid < id1 →
          (routeSweepQuery rootSkel qx).val = some lid →
          (routeSweepQuery nd qx).val = some lid ∧ ∀ p ∈ rightPts, qx < p.coord 0) →
        stack.length + depth * (Nat.clog 2 s + 2) ≤ maxDepth * (Nat.clog 2 s + 2) →
        activeDsCount stack + depth ≤ maxDepth →
        stackDsSize stack ≤ 6 * ancPts.length + activeDsCount stack →
        3 * stackCatSum stack + headCatSize stack ≤ 8 * ancPts.length →
        activePref ≤ ancPts.length →
        curSpace ≤ baseSpace + stackLiveSpace stack + activePref →
        let r := sweep2D cp.origColor buckets nd stack [] curSpace
        let bs := sliceBuckets buckets id0 id1
        r.trace.map Prod.fst = bs.map Prod.fst ∧
          (∀ e ∈ bs, ∃ out, (e.1, out) ∈ r.trace ∧ CorrectReport P e.2.contains out) ∧
          r.peakSpace ≤ maxPeak ∧
          r.steps ≤ headCatSize stack + (depth * (4 * s) + 1) * C1d * nd.points.length +
            60 * nd.nodeCount +
            bs.length * Q0 + Q1 * (bs.map fun e ↦ outputComplexity P e.2.contains).sum) ∧
    -- Part 2: `ValidRouter`
    (∀ {depth rtH strips id0 id1 : ℕ}, depth + 1 ≤ maxDepth →
      rtH ≤ Nat.clog 2 s + 1 → id1 ≤ numLeaves →
      nd.ValidRouter (fun p ↦ p.coord 0) s depth rtH strips id0 id1 →
      ∀ (stack : List (PathFrame cp.numColors α W))
        (stackPts : List (PointSet 1 cp.numColors α W))
        (ancPts prefAcc rightPts : PointSet 2 cp.numColors α W)
        (activePref curSpace M_lvl : ℕ),
        PathStackValid stack stackPts →
        stackPts.flatten.Perm (ancPts.map ColoredPoint.dropHead) →
        (ancPts ++ prefAcc ++ nd.points ++ rightPts).Perm rootSkel.points →
        (∀ p ∈ ancPts, ∀ u ∈ prefAcc ++ nd.points, p.coord 0 < u.coord 0) →
        (∀ p ∈ prefAcc, ∀ u ∈ nd.points, p.coord 0 < u.coord 0) →
        (∀ qx lid, id0 ≤ lid → lid < id1 →
          (routeSweepQuery rootSkel qx).val = some lid →
          (routeSweepQuery nd qx).val = some lid ∧ ∀ p ∈ rightPts, qx < p.coord 0) →
        prefAcc.length + nd.points.length ≤ M_lvl →
        stack.length + rtH + 1 + depth * (Nat.clog 2 s + 2) ≤ maxDepth * (Nat.clog 2 s + 2) →
        activeDsCount stack + depth + 1 ≤ maxDepth →
        stackDsSize stack ≤ 6 * ancPts.length + activeDsCount stack →
        3 * stackCatSum stack + headCatSize stack ≤ 8 * ancPts.length →
        activePref ≤ ancPts.length →
        curSpace ≤ baseSpace + stackLiveSpace stack + activePref + prefAcc.length →
        let r := sweep2D cp.origColor buckets nd stack prefAcc curSpace
        let bs := sliceBuckets buckets id0 id1
        r.trace.map Prod.fst = bs.map Prod.fst ∧
          (∀ e ∈ bs, ∃ out, (e.1, out) ∈ r.trace ∧ CorrectReport P e.2.contains out) ∧
          r.peakSpace ≤ maxPeak ∧
          r.steps ≤ headCatSize stack + (2 * strips - 1) * C1d * M_lvl +
            (depth * (4 * s) + 1) * C1d * nd.points.length + 60 * nd.nodeCount +
            bs.length * Q0 + Q1 * (bs.map fun e ↦ outputComplexity P e.2.contains).sum) := by
  dsimp only
  set N := cp.points.length
  set G := max 1 (Nat.clog 2 (max 1 N))
  set C1d := 42 * G + 180
  set Q0 := Nat.clog 2 (8 * N + 1) + 7 * (maxDepth * (Nat.clog 2 s + 2) + 1) + 7
  set Q1 := 2 * (maxDepth + 1) + 3
  set maxPeak := baseSpace + 12 * N + 2 * (maxDepth * (Nat.clog 2 s + 2) + 1) + 4
  have hN_eq : rootSkel.points.length = N := hroot_perm.length_eq
  have hmd_le : maxDepth ≤ maxDepth * (Nat.clog 2 s + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  induction nd with
  | empty =>
    refine ⟨fun {depth id0 id1} _ _ hval stack stackPts ancPts rightPts activePref curSpace
        _ _ hperm _ _ hstLen hdsCnt hdsSz hcatTel hactP hcur ↦ ?_,
      fun _ _ _ hval ↦ False.elim hval⟩
    have hval := hval.empty_eq; subst hval
    have hancN : ancPts.length ≤ N := by
      have hl := hperm.length_eq
      simp only [SweepSkel.points_empty, List.length_append, List.length_nil] at hl
      omega
    have hlive := stackLiveSpace_eq stack
    refine ⟨by simp [sweep2D, sliceBuckets], fun _ h ↦ by simp [sliceBuckets] at h,
      by simp only [sweep2D, maxPeak]; omega,
      by simp only [sweep2D, SweepSkel.nodeCount_empty]; omega⟩
  | xLeaf lid x0 pts =>
    refine ⟨fun {depth id0 id1} hdepth hid1 hval stack stackPts ancPts rightPts activePref curSpace
        hstV hstP hperm hanc_lt hrt_in hstLen hdsCnt hdsSz hcatTel hactP hcur ↦ ?_,
      fun _ _ _ hval ↦ False.elim hval⟩
    obtain ⟨rfl, rfl, hpts_ne, hpts_key⟩ := hval
    have hpts_pos : 1 ≤ pts.length := List.length_pos_of_ne_nil hpts_ne
    have htotN : ancPts.length + pts.length ≤ N := by
      have hl := hperm.length_eq
      simp only [SweepSkel.points_xLeaf, List.length_append] at hl
      omega
    have hproj := pts.map ColoredPoint.dropHead
    obtain ⟨h1d_sz, h1d_cat, h1d_pw, h1d_st, _, _⟩ :=
      lemma_1d_dominance_fc_weighted hzero (pts.map ColoredPoint.dropHead)
    set rDs := OneDimDominanceDS.buildTimed (pts.map ColoredPoint.dropHead)
    set parentCat := (stack.head?.map PathFrame.cat).getD #[]
    obtain ⟨hcat_sz, hcat_st, _, _⟩ :=
      buildPathCatTimed_spec rDs.val.hive.topCatalog parentCat h1d_pw (pathStackValid_head_pw hstV)
    set rCat := buildPathCatTimed rDs.val.hive.topCatalog parentCat
    set frame : PathFrame cp.numColors α W := ⟨rCat.val, some rDs.val⟩
    set stack' := frame :: stack
    have hstV' : PathStackValid stack' (pts.map ColoredPoint.dropHead :: stackPts) :=
      push_pathStackValid_some hzero hstV (pts.map ColoredPoint.dropHead)
    have hpar_eq : parentCat.size = headCatSize stack := headCatSize_eq stack
    have hcat_sz' : frame.cat.size ≤ 2 * pts.length + headCatSize stack / 4 := by
      have hlen_m : (pts.map ColoredPoint.dropHead).length = pts.length := List.length_map _
      rw [hlen_m] at h1d_cat; rw [hpar_eq] at hcat_sz
      exact le_trans hcat_sz (Nat.add_le_add_right h1d_cat _)
    have htel' : 3 * stackCatSum stack' + headCatSize stack' ≤
        8 * (pts.length + ancPts.length) := by
      have h := push_cat_telescope frame stack (2 * pts.length) (2 * ancPts.length)
        hcat_sz' (by omega)
      dsimp only [stack']
      omega
    have hhead_le : headCatSize stack' ≤ 8 * N := by omega
    have hleaf_pk : curSpace + frame.size ≤ maxPeak := by
      have hlive1 := stackLiveSpace_eq stack'
      have hlive0 := stackLiveSpace_eq stack
      have hds_le : rDs.val.size ≤ 6 * pts.length + 1 := by
        simpa [List.length_map] using h1d_sz
      have hds' : stackDsSize stack' ≤ 6 * (ancPts.length + pts.length) +
          (activeDsCount stack + 1) := by
        simp only [stack', stackDsSize, frame]; omega
      have hlen' : stack'.length ≤ maxDepth * (Nat.clog 2 s + 2) + 1 := by
        simp only [stack', List.length_cons]; omega
      have hads' : activeDsCount stack' ≤ maxDepth + 1 := by
        simp only [stack', frame, activeDsCount_cons, Option.isSome_some, ↓reduceIte]; omega
      have hlive_eq : stackLiveSpace stack' = frame.size + stackLiveSpace stack := rfl
      dsimp only [maxPeak]
      omega
    have hid_lt : lid < buckets.size := by omega
    have hb_eq : buckets[lid]?.getD [] = sliceBuckets buckets lid (lid + 1) := by
      rw [Array.getElem?_eq_getElem hid_lt, Option.getD_some, sliceBuckets_succ buckets lid hid_lt]
    -- Solve every query `e ∈ sliceBuckets buckets lid (lid + 1)`!
    have hsolve : ∀ e ∈ sliceBuckets buckets lid (lid + 1),
        let r := queryActivePath2D stack' (e.2.corner 1) (ColorAcc.empty cp.numColors W)
        r.val.Valid ∧
        (∀ c : Fin cp.numColors, r.val.totals c = colorWeight cp.points e.2.contains c) ∧
        r.steps ≤ (Q0 - 4) + (Q1 - 3) * outputComplexity cp.points e.2.contains := by
      intro e he
      have hgetB : buckets[lid]? = some buckets[lid] := Array.getElem?_eq_getElem hid_lt
      have he_b : e ∈ buckets[lid] := by rwa [sliceBuckets_succ buckets lid hid_lt] at he
      have hrt_e : (routeSweepQuery rootSkel (e.2.corner 0)).val = some lid :=
        hB_rt ⟨lid, by omega⟩ buckets[lid] e hgetB he_b
      obtain ⟨hrt_leaf, hright_gt⟩ := hrt_in (e.2.corner 0) lid le_rfl (by omega) hrt_e
      obtain ⟨hx0_le, _⟩ := routeSweepQuery_xLeaf hrt_leaf
      obtain ⟨hv_q, htot_q, hst_q⟩ := queryActivePath2D_spec hzero stack'
        (pts.map ColoredPoint.dropHead :: stackPts) hstV' (e.2.corner 1)
        (ColorAcc.empty cp.numColors W) (ColorAcc.valid_empty _ _)
      have hcw_all : ∀ c : Fin cp.numColors,
          colorWeight (pts.map ColoredPoint.dropHead :: stackPts).flatten
            (fun x ↦ x 0 ≤ e.2.corner 1) c = colorWeight cp.points e.2.contains c := by
        intro c
        have hfp : (pts.map ColoredPoint.dropHead :: stackPts).flatten.Perm
            ((pts ++ ancPts).map ColoredPoint.dropHead) := by
          rw [List.flatten_cons, List.map_append]
          exact hstP.append_left _
        rw [colorWeight_perm hfp]
        have hle_pa : ∀ p ∈ pts ++ ancPts, p.coord 0 ≤ e.2.corner 0 := by
          intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · have hp_eq : p.coord 0 = x0 := hpts_key p hp1
            rw [hp_eq]; exact hx0_le
          · obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hpts_ne
            have hu_eq : u.coord 0 = x0 := hpts_key u hu
            exact le_trans (le_of_lt (hanc_lt p hp2 u hu)) (by rw [hu_eq]; exact hx0_le)
        rw [colorWeight_map_dropHead_2d (pts ++ ancPts) e.2 hle_pa c]
        have hright0 : colorWeight rightPts e.2.contains c = 0 := by
          apply colorWeight_eq_zero_of_forall_not
          intro p hp hqp
          exact not_lt_of_ge (hqp 0) (hright_gt p hp)
        have hperm_cp : (ancPts ++ pts ++ rightPts).Perm cp.points := hperm.trans hroot_perm
        rw [← colorWeight_perm hperm_cp, colorWeight_append, colorWeight_append, hright0, add_zero,
          colorWeight_append, add_comm]
      have hk_all : outputComplexity (pts.map ColoredPoint.dropHead :: stackPts).flatten
            (fun x ↦ x 0 ≤ e.2.corner 1) = outputComplexity cp.points e.2.contains :=
        outputComplexity_congr_colorWeight hcw_all
      refine ⟨hv_q, fun c ↦ by rw [htot_q c, hcw_all c]; simp, ?_⟩
      rw [hk_all] at hst_q
      have hhead_st : ((stack'.head?.map fun f ↦ f.cat.size).getD 0) = headCatSize stack' := rfl
      rw [hhead_st] at hst_q
      have hcl_le : Nat.clog 2 (headCatSize stack' + 1) ≤ Nat.clog 2 (8 * N + 1) :=
        Nat.clog_mono_right 2 (by omega)
      have hlen' : stack'.length ≤ maxDepth * (Nat.clog 2 s + 2) + 1 := by
        simp only [stack', List.length_cons]; omega
      have hads' : activeDsCount stack' ≤ maxDepth + 1 := by
        simp only [stack', frame, activeDsCount_cons, Option.isSome_some, ↓reduceIte]; omega
      have hmul_k := Nat.mul_le_mul_right (outputComplexity cp.points e.2.contains)
        (Nat.mul_le_mul_left 2 hads')
      have hQ1_sub : Q1 - 3 = 2 * (maxDepth + 1) := by dsimp only [Q1]; omega
      rw [hQ1_sub]
      dsimp only [Q0] at hst_q ⊢
      omega
    obtain ⟨hfst_a, hpk_a, hst_a, hcorr_a⟩ := answerBucket_spec P DominanceQuery.contains cp hcomp
      (curSpace + frame.size) (Q0 - 4) (Q1 - 3)
      (fun q acc ↦ queryActivePath2D stack' (q.corner 1) acc)
      (sliceBuckets buckets lid (lid + 1)) hsolve
    simp only [sweep2D, hb_eq]
    refine ⟨hfst_a, hcorr_a, by rw [hpk_a]; exact hleaf_pk, ?_⟩
    have hQ0_ge : 4 ≤ Q0 := by dsimp only [Q0]; omega
    have hQ1_ge : 3 ≤ Q1 := by dsimp only [Q1]; omega
    have hQ0_eq : Q0 - 4 + 4 = Q0 := Nat.sub_add_cancel hQ0_ge
    have hQ1_eq : Q1 - 3 + 3 = Q1 := Nat.sub_add_cancel hQ1_ge
    rw [hQ0_eq, hQ1_eq] at hst_a
    have hlen_m : (pts.map ColoredPoint.dropHead).length = pts.length := List.length_map _
    rw [hlen_m] at h1d_cat h1d_st
    rw [hpar_eq] at hcat_st
    have hcl_pts : Nat.clog 2 (max 1 pts.length) ≤ G :=
      le_trans (Nat.clog_mono_right 2 (by omega : max 1 pts.length ≤ max 1 N)) (le_max_right _ _)
    have h1d_st' : rDs.steps ≤ 42 * G * pts.length + 104 * pts.length + 52 := by
      have hm := Nat.mul_le_mul_left (42 * pts.length) hcl_pts
      have hE : 42 * pts.length * G = 42 * G * pts.length := by ring
      omega
    have hC1d_pts : (42 * G + 180) * pts.length ≤ (depth * (4 * s) + 1) * C1d * pts.length := by
      have h1 : C1d * pts.length ≤ (depth * (4 * s) + 1) * C1d * pts.length := by
        have := Nat.le_mul_of_pos_left (C1d * pts.length) (Nat.succ_pos (depth * (4 * s)))
        simpa [Nat.mul_assoc] using this
      exact h1
    have hdist : (42 * G + 180) * pts.length = 42 * G * pts.length + 180 * pts.length := by ring
    simp only [SweepSkel.points_xLeaf, SweepSkel.nodeCount_xLeaf]
    change pts.length + rDs.steps + rCat.steps +
      (answerBucket cp.origColor (curSpace + frame.size)
        (fun q acc ↦ queryActivePath2D stack' (q.corner 1) acc)
        (sliceBuckets buckets lid (lid + 1))).steps + 2 ≤ _
    omega
  | level root ih =>
    refine ⟨fun {depth id0 id1} hdepth hid1 hval stack stackPts ancPts rightPts activePref curSpace
        hstV hstP hperm hanc_lt hrt_in hstLen hdsCnt hdsSz hcatTel hactP hcur ↦ ?_,
      fun _ _ _ hval ↦ False.elim hval⟩
    cases depth with
    | zero => exact False.elim hval
    | succ d =>
      obtain ⟨rtH, strips, hst2, hst2s, hrtH, hrtVal⟩ := hval
      have hperm' : (ancPts ++ [] ++ root.points ++ rightPts).Perm rootSkel.points := by
        simpa using hperm
      have hrt_in' : ∀ qx lid, id0 ≤ lid → lid < id1 →
          (routeSweepQuery rootSkel qx).val = some lid →
          (routeSweepQuery root qx).val = some lid ∧ ∀ p ∈ rightPts, qx < p.coord 0 := by
        intro qx lid h1 h2 hr
        obtain ⟨hlev, hrg⟩ := hrt_in qx lid h1 h2 hr
        exact ⟨routeSweepQuery_level.symm.trans hlev, hrg⟩
      have hstLen' : stack.length + rtH + 1 + d * (Nat.clog 2 s + 2) ≤
          maxDepth * (Nat.clog 2 s + 2) := by
        have hmul : (d + 1) * (Nat.clog 2 s + 2) =
            d * (Nat.clog 2 s + 2) + (Nat.clog 2 s + 2) := by ring
        omega
      obtain ⟨hfst, hcorr, hpk, hst⟩ := ih.2 hdepth hrtH hid1 hrtVal stack stackPts ancPts []
        rightPts activePref curSpace root.points.length hstV hstP hperm'
        (by simpa using hanc_lt) (fun _ h ↦ by cases h) hrt_in'
        (by simp) hstLen' (by omega) hdsSz hcatTel hactP (by simpa using hcur)
      simp only [sweep2D, SweepSkel.points_level, SweepSkel.nodeCount_level]
      refine ⟨hfst, hcorr, hpk, ?_⟩
      have hcoeff : (2 * strips - 1) + (d * (4 * s) + 1) ≤ (d + 1) * (4 * s) + 1 := by
        have hmul : (d + 1) * (4 * s) = d * (4 * s) + 4 * s := by ring
        omega
      have hcomb : (2 * strips - 1) * C1d * root.points.length +
            (d * (4 * s) + 1) * C1d * root.points.length ≤
          ((d + 1) * (4 * s) + 1) * C1d * root.points.length := by
        have hdist : (2 * strips - 1) * C1d * root.points.length +
            (d * (4 * s) + 1) * C1d * root.points.length =
            ((2 * strips - 1) + (d * (4 * s) + 1)) * (C1d * root.points.length) := by ring
        have hmul := Nat.mul_le_mul_right (C1d * root.points.length) hcoeff
        have hassoc : ((d + 1) * (4 * s) + 1) * (C1d * root.points.length) =
            ((d + 1) * (4 * s) + 1) * C1d * root.points.length := by ring
        omega
      omega
  | strip minX child ih =>
    refine ⟨fun _ _ hval ↦ False.elim hval,
      fun {depth rtH strips id0 id1} hdepth hrtH hid1 hval stack stackPts ancPts prefAcc rightPts
        activePref curSpace M_lvl hstV hstP hperm hanc_lt hpref_lt hrt_in hMlvl hstLen hdsCnt
        hdsSz hcatTel hactP hcur ↦ ?_⟩
    obtain ⟨rfl, rfl, hchVal, _, _, _⟩ := hval
    have htotN : ancPts.length + prefAcc.length + child.points.length ≤ N := by
      have hl := hperm.length_eq
      simp only [SweepSkel.points_strip, List.length_append] at hl
      omega
    obtain ⟨h1d_sz, h1d_cat, h1d_pw, h1d_st, _, _⟩ :=
      lemma_1d_dominance_fc_weighted hzero (prefAcc.map ColoredPoint.dropHead)
    set rDs := OneDimDominanceDS.buildTimed (prefAcc.map ColoredPoint.dropHead)
    set parentCat := (stack.head?.map PathFrame.cat).getD #[]
    obtain ⟨hcat_sz, hcat_st, _, _⟩ :=
      buildPathCatTimed_spec rDs.val.hive.topCatalog parentCat h1d_pw (pathStackValid_head_pw hstV)
    set rCat := buildPathCatTimed rDs.val.hive.topCatalog parentCat
    set frame : PathFrame cp.numColors α W := ⟨rCat.val, some rDs.val⟩
    set stack' := frame :: stack
    have hstV' : PathStackValid stack' (prefAcc.map ColoredPoint.dropHead :: stackPts) :=
      push_pathStackValid_some hzero hstV (prefAcc.map ColoredPoint.dropHead)
    have hstP' : (prefAcc.map ColoredPoint.dropHead :: stackPts).flatten.Perm
        ((prefAcc ++ ancPts).map ColoredPoint.dropHead) := by
      rw [List.flatten_cons, List.map_append]; exact hstP.append_left _
    have hperm' : ((prefAcc ++ ancPts) ++ child.points ++ rightPts).Perm rootSkel.points := by
      have h1 : ((prefAcc ++ ancPts) ++ child.points ++ rightPts).Perm
          (ancPts ++ prefAcc ++ child.points ++ rightPts) := by
        exact ((List.perm_append_comm.append_right _).append_right _)
      exact h1.trans (by simpa using hperm)
    have hanc_lt' : ∀ p ∈ prefAcc ++ ancPts, ∀ u ∈ child.points, p.coord 0 < u.coord 0 := by
      intro p hp u hu
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact hpref_lt p hp1 u hu
      · exact hanc_lt p hp2 u (List.mem_append.mpr (Or.inr hu))
    have hrt_in' : ∀ qx lid, id0 ≤ lid → lid < id1 →
        (routeSweepQuery rootSkel qx).val = some lid →
        (routeSweepQuery child qx).val = some lid ∧ ∀ p ∈ rightPts, qx < p.coord 0 := by
      intro qx lid h1 h2 hr
      obtain ⟨hstr, hrg⟩ := hrt_in qx lid h1 h2 hr
      exact ⟨(routeSweepQuery_strip hstr).2, hrg⟩
    have hpar_eq : parentCat.size = headCatSize stack := headCatSize_eq stack
    have hlen_m : (prefAcc.map ColoredPoint.dropHead).length = prefAcc.length := List.length_map _
    rw [hlen_m] at h1d_sz h1d_cat h1d_st
    rw [hpar_eq] at hcat_sz hcat_st
    have hcat_sz' : frame.cat.size ≤ 2 * prefAcc.length + headCatSize stack / 4 :=
      le_trans hcat_sz (Nat.add_le_add_right h1d_cat _)
    have htel' : 3 * stackCatSum stack' + headCatSize stack' ≤
        8 * (prefAcc ++ ancPts).length := by
      have h := push_cat_telescope frame stack (2 * prefAcc.length) (2 * ancPts.length)
        hcat_sz' (by omega)
      dsimp only [stack']
      simp only [List.length_append] at h ⊢; omega
    have hdsSz' : stackDsSize stack' ≤ 6 * (prefAcc ++ ancPts).length + activeDsCount stack' := by
      simp only [stack', stackDsSize, activeDsCount_cons, frame, Option.isSome_some, ↓reduceIte,
        List.length_append]
      omega
    have hcur' : curSpace + frame.size ≤
        baseSpace + stackLiveSpace stack' + (activePref + prefAcc.length) := by
      have hlive : stackLiveSpace stack' = frame.size + stackLiveSpace stack := rfl
      omega
    obtain ⟨hfst, hcorr, hpk, hst⟩ := ih.1 (by omega) hid1 hchVal stack'
      (prefAcc.map ColoredPoint.dropHead :: stackPts) (prefAcc ++ ancPts) rightPts
      (activePref + prefAcc.length) (curSpace + frame.size)
      hstV' hstP' hperm' hanc_lt' hrt_in'
      (by simp only [stack', List.length_cons]; omega)
      (by simp only [stack', frame, activeDsCount_cons, Option.isSome_some, ↓reduceIte]; omega)
      hdsSz' htel' (by simp only [List.length_append]; omega) hcur'
    simp only [sweep2D, SweepSkel.points_strip, SweepSkel.nodeCount_strip]
    refine ⟨hfst, hcorr, hpk, ?_⟩
    have hcl_pr : Nat.clog 2 (max 1 prefAcc.length) ≤ G :=
      le_trans (Nat.clog_mono_right 2 (by omega : max 1 prefAcc.length ≤ max 1 N))
        (le_max_right _ _)
    have h1d_st' : rDs.steps ≤ 42 * G * prefAcc.length + 104 * prefAcc.length + 52 := by
      have hm := Nat.mul_le_mul_left (42 * prefAcc.length) hcl_pr
      have hE : 42 * prefAcc.length * G = 42 * G * prefAcc.length := by ring
      omega
    have hC1d_pref : (42 * G + 180) * prefAcc.length ≤ C1d * M_lvl :=
      Nat.mul_le_mul_left C1d (by omega)
    have hdist : (42 * G + 180) * prefAcc.length =
        42 * G * prefAcc.length + 180 * prefAcc.length := by ring
    have hhead_st' : headCatSize stack' = frame.cat.size := rfl
    rw [hhead_st'] at hst
    have hmul1 : (2 * 1 - 1) * C1d * M_lvl = C1d * M_lvl := by ring
    change prefAcc.length + rDs.steps + rCat.steps +
      (sweep2D cp.origColor buckets child stack' [] (curSpace + frame.size)).steps + 2 ≤ _
    rw [hmul1]
    omega
  | router sp l r ihl ihr =>
    refine ⟨fun _ _ hval ↦ False.elim hval,
      fun {depth rtH strips id0 id1} hdepth hrtH hid1 hval stack stackPts ancPts prefAcc rightPts
        activePref curSpace M_lvl hstV hstP hperm hanc_lt hpref_lt hrt_in hMlvl hstLen hdsCnt
        hdsSz hcatTel hactP hcur ↦ ?_⟩
    obtain ⟨hL, hR, sL, sR, idm, rfl, rfl, hvl, hvr, hL_lt, hR_ge, _⟩ := hval
    have hL_b := (sweepValid_bounds l).2 hvl
    have hR_b := (sweepValid_bounds r).2 hvr
    have htotN : ancPts.length + prefAcc.length + l.points.length + r.points.length ≤ N := by
      have hl := hperm.length_eq
      simp only [SweepSkel.points_router, List.length_append] at hl
      omega
    set parentCat := (stack.head?.map PathFrame.cat).getD #[]
    obtain ⟨hcat_sz, hcat_st, _, _⟩ :=
      buildPathCatTimed_spec ([] : List (α × Option ℕ)) parentCat
        List.Pairwise.nil (pathStackValid_head_pw hstV)
    set rCat := buildPathCatTimed ([] : List (α × Option ℕ)) parentCat
    set frame : PathFrame cp.numColors α W := ⟨rCat.val, none⟩
    set stack' := frame :: stack
    have hstV' : PathStackValid stack' ([] :: stackPts) := push_pathStackValid_none hstV
    have hstP' : ([] :: stackPts).flatten.Perm (ancPts.map ColoredPoint.dropHead) := by
      simpa using hstP
    have hpar_eq : parentCat.size = headCatSize stack := headCatSize_eq stack
    rw [hpar_eq] at hcat_sz hcat_st
    simp only [List.length_nil, zero_add] at hcat_sz hcat_st
    have htel' : 3 * stackCatSum stack' + headCatSize stack' ≤ 8 * ancPts.length := by
      have h := push_cat_telescope frame stack 0 (2 * ancPts.length) (by simpa using hcat_sz)
        (by omega)
      dsimp only [stack']
      omega
    have hdsSz' : stackDsSize stack' ≤ 6 * ancPts.length + activeDsCount stack' := by
      simpa [stack', frame] using hdsSz
    have hcurL : curSpace + frame.size ≤
        baseSpace + stackLiveSpace stack' + activePref + prefAcc.length := by
      have hlive : stackLiveSpace stack' = frame.size + stackLiveSpace stack := rfl
      omega
    have hcurR : curSpace + frame.size + l.points.length ≤
        baseSpace + stackLiveSpace stack' + activePref + (prefAcc ++ l.points).length := by
      have hlive : stackLiveSpace stack' = frame.size + stackLiveSpace stack := rfl
      simp only [List.length_append]; omega
    -- Transition peak space between `l` and `r`:
    have htrans_pk : curSpace + frame.size + prefAcc.length + l.points.length + 1 ≤ maxPeak := by
      have hlive' := stackLiveSpace_eq stack'
      have hlen' : stack'.length ≤ maxDepth * (Nat.clog 2 s + 2) := by
        simp only [stack', List.length_cons]; omega
      have hads' : activeDsCount stack' ≤ maxDepth := by
        simp only [stack', frame, activeDsCount_cons, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte, zero_add]; omega
      dsimp only [maxPeak]
      omega
    -- Left child recursion:
    have hpermL : (ancPts ++ prefAcc ++ l.points ++ (r.points ++ rightPts)).Perm rootSkel.points :=
      by simpa [List.append_assoc] using hperm
    have hrtL : ∀ qx lid, id0 ≤ lid → lid < idm →
        (routeSweepQuery rootSkel qx).val = some lid →
        (routeSweepQuery l qx).val = some lid ∧
          ∀ p ∈ r.points ++ rightPts, qx < p.coord 0 := by
      intro qx lid h1 h2 hr
      obtain ⟨hrt_nd, hrg⟩ := hrt_in qx lid h1 (lt_trans h2 hR_b.1) hr
      obtain ⟨hqx_lt, hrl⟩ := routeSweepQuery_router_left hvr h2 hrt_nd
      refine ⟨hrl, fun p hp ↦ ?_⟩
      rcases List.mem_append.mp hp with hpR | hpOut
      · exact lt_of_lt_of_le hqx_lt (hR_ge p hpR)
      · exact hrg p hpOut
    obtain ⟨hfstL, hcorrL, hpkL, hstL⟩ := ihl.2 hdepth (by omega) (by omega) hvl stack'
      ([] :: stackPts) ancPts prefAcc (r.points ++ rightPts) activePref (curSpace + frame.size)
      M_lvl hstV' hstP' hpermL
      (fun p hp u hu ↦ hanc_lt p hp u (by
        rcases List.mem_append.mp hu with h1 | h2
        · exact List.mem_append.mpr (Or.inl h1)
        · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl h2)))))
      (fun p hp u hu ↦ hpref_lt p hp u (List.mem_append.mpr (Or.inl hu)))
      hrtL (by simp only [SweepSkel.points_router, List.length_append] at hMlvl; omega)
      (by simp only [stack', List.length_cons]; omega)
      (by simp only [stack', frame, activeDsCount_cons, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, zero_add]; omega)
      hdsSz' htel' hactP hcurL
    -- Right child recursion:
    have hpermR : (ancPts ++ (prefAcc ++ l.points) ++ r.points ++ rightPts).Perm rootSkel.points :=
      by simpa [List.append_assoc] using hperm
    have hrtR : ∀ qx lid, idm ≤ lid → lid < id1 →
        (routeSweepQuery rootSkel qx).val = some lid →
        (routeSweepQuery r qx).val = some lid ∧ ∀ p ∈ rightPts, qx < p.coord 0 := by
      intro qx lid h1 h2 hr
      obtain ⟨hrt_nd, hrg⟩ := hrt_in qx lid (le_trans (le_of_lt hL_b.1) h1) h2 hr
      exact ⟨(routeSweepQuery_router_right hvl h1 hrt_nd).2, hrg⟩
    obtain ⟨hfstR, hcorrR, hpkR, hstR⟩ := ihr.2 hdepth (by omega) hid1 hvr stack'
      ([] :: stackPts) ancPts (prefAcc ++ l.points) rightPts activePref
      (curSpace + frame.size + l.points.length) M_lvl hstV' hstP' hpermR
      (fun p hp u hu ↦ hanc_lt p hp u (by simpa [List.append_assoc] using hu))
      (fun p hp u hu ↦ by
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hpref_lt p hp1 u (List.mem_append.mpr (Or.inr hu))
        · exact lt_of_lt_of_le (hL_lt p hp2) (hR_ge u hu))
      hrtR (by simp only [SweepSkel.points_router, List.length_append] at hMlvl ⊢; omega)
      (by simp only [stack', List.length_cons]; omega)
      (by simp only [stack', frame, activeDsCount_cons, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, zero_add]; omega)
      hdsSz' htel' hactP hcurR
    -- Combine left and right results!
    have hslice : sliceBuckets buckets id0 id1 =
        sliceBuckets buckets id0 idm ++ sliceBuckets buckets idm id1 :=
      sliceBuckets_append buckets (le_of_lt hL_b.1) (le_of_lt hR_b.1)
    simp only [sweep2D, hslice]
    refine ⟨?_, ?_, max_le (max_le hpkL htrans_pk) hpkR, ?_⟩
    · change ((sweep2D cp.origColor buckets l stack' prefAcc (curSpace + frame.size)).trace ++
          (sweep2D cp.origColor buckets r stack' (prefAcc ++ l.points)
            (curSpace + frame.size + l.points.length)).trace).map Prod.fst = _
      rw [List.map_append, hfstL, hfstR, List.map_append]
    · intro e he
      rcases List.mem_append.mp he with heL | heR
      · obtain ⟨out, hout, hcr⟩ := hcorrL e heL
        exact ⟨out, List.mem_append.mpr (Or.inl hout), hcr⟩
      · obtain ⟨out, hout, hcr⟩ := hcorrR e heR
        exact ⟨out, List.mem_append.mpr (Or.inr hout), hcr⟩
    · have hl_sz : l.size ≤ 6 * l.points.length := by
        have h1 := SweepSkel.size_eq_points_add_nodes l
        have h2 := hL_b.2.2.2.1
        have h3 := hL_b.2.2.2.2
        omega
      have hhead_st' : headCatSize stack' = frame.cat.size := rfl
      have hfq : frame.cat.size = rCat.val.size := rfl
      rw [hhead_st', hfq] at hstL hstR
      simp only [SweepSkel.points_router, SweepSkel.nodeCount_router]
      have hstri : (2 * sL - 1) + (2 * sR - 1) + 1 = 2 * (sL + sR) - 1 := by
        have := hL_b.2.1; have := hR_b.2.1; omega
      have hM_comb : (2 * sL - 1) * C1d * M_lvl + (2 * sR - 1) * C1d * M_lvl + C1d * M_lvl =
          (2 * (sL + sR) - 1) * C1d * M_lvl := by
        have h1 : (2 * sL - 1) * C1d * M_lvl + (2 * sR - 1) * C1d * M_lvl + C1d * M_lvl =
            ((2 * sL - 1) + (2 * sR - 1) + 1) * (C1d * M_lvl) := by ring
        rw [h1, hstri]; ring
      have hpref_l_le : prefAcc.length + l.size ≤ C1d * M_lvl := by
        have h1 : prefAcc.length + l.size ≤ 7 * M_lvl := by
          simp only [SweepSkel.points_router, List.length_append] at hMlvl; omega
        have h2 : 7 * M_lvl ≤ C1d * M_lvl := Nat.mul_le_mul_right M_lvl (by dsimp only [C1d]; omega)
        omega
      have hpts_comb : (depth * (4 * s) + 1) * C1d * l.points.length +
            (depth * (4 * s) + 1) * C1d * r.points.length =
          (depth * (4 * s) + 1) * C1d * (l.points ++ r.points).length := by
        simp only [List.length_append]; ring
      have hq_comb : (sliceBuckets buckets id0 idm ++ sliceBuckets buckets idm id1).length * Q0 =
          (sliceBuckets buckets id0 idm).length * Q0 +
          (sliceBuckets buckets idm id1).length * Q0 := by
        simp only [List.length_append]; ring
      have hk_comb :
          Q1 * ((sliceBuckets buckets id0 idm ++ sliceBuckets buckets idm id1).map
            fun e ↦ outputComplexity P e.2.contains).sum =
          Q1 * ((sliceBuckets buckets id0 idm).map fun e ↦ outputComplexity P e.2.contains).sum +
          Q1 * ((sliceBuckets buckets idm id1).map
            fun e ↦ outputComplexity P e.2.contains).sum := by
        simp only [List.map_append, List.sum_append]; ring
      change rCat.steps +
        (sweep2D cp.origColor buckets l stack' prefAcc (curSpace + frame.size)).steps +
        prefAcc.length + l.size +
        (sweep2D cp.origColor buckets r stack' (prefAcc ++ l.points)
          (curSpace + frame.size + l.points.length)).steps + 2 ≤ _
      omega

/-- Complete `O(n + m)`-space streaming algorithm for 2D offline dominance queries. -/
@[expose] public def dominanceOfflineSweep2D {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (s : ℕ) (P : PointSet 2 φ α W) (Qs : List (DominanceQuery 2 α)) :
    StreamRun (List (ℕ × List (Fin φ × W))) :=
  let rComp := compressColorsTimed P
  let cp := rComp.val
  let rSkel := buildSweepSkelTimed (fun p : ColoredPoint 2 cp.numColors α W ↦ p.coord 0) s cp.points
  let skel := rSkel.val.1
  let numLeaves := rSkel.val.2
  let rDist := distributeQueriesTimed skel numLeaves (fun q : DominanceQuery 2 α ↦ q.corner 0) Qs
  let buckets := rDist.val.1
  let emptyQs := rDist.val.2
  -- Working space of static structures + buckets + single reusable `ColorAcc` + 1-query buffer:
  let baseSpace :=
    (cp.points.length + cp.origColor.size + 1) + skel.size +
      (numLeaves + Qs.length + 1) + (3 * cp.numColors + 3)
  let rEmpty := streamEmptyQueries (φ := φ) (W := W) baseSpace emptyQs
  let rSweep := sweep2D cp.origColor buckets skel [] [] baseSpace
  ⟨rEmpty.trace ++ rSweep.trace,
    rComp.steps + rSkel.steps + rDist.steps + rEmpty.steps + rSweep.steps,
    max rEmpty.peakSpace rSweep.peakSpace⟩

/-- Componentwise expansion of `dominanceOfflineSweep2D`. -/
public theorem dominanceOfflineSweep2D_eq_mk {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (s : ℕ) (P : PointSet 2 φ α W) (Qs : List (DominanceQuery 2 α)) :
    dominanceOfflineSweep2D s P Qs =
      let rComp := compressColorsTimed P
      let cp := rComp.val
      let rSkel := buildSweepSkelTimed
        (fun p : ColoredPoint 2 cp.numColors α W ↦ p.coord 0) s cp.points
      let skel := rSkel.val.1
      let numLeaves := rSkel.val.2
      let rDist := distributeQueriesTimed skel numLeaves
        (fun q : DominanceQuery 2 α ↦ q.corner 0) Qs
      let buckets := rDist.val.1
      let emptyQs := rDist.val.2
      let baseSpace :=
        (cp.points.length + cp.origColor.size + 1) + skel.size +
          (numLeaves + Qs.length + 1) + (3 * cp.numColors + 3)
      let rEmpty := streamEmptyQueries (φ := φ) (W := W) baseSpace emptyQs
      let rSweep := sweep2D cp.origColor buckets skel [] [] baseSpace
      ⟨rEmpty.trace ++ rSweep.trace,
        rComp.steps + rSkel.steps + rDist.steps + rEmpty.steps + rSweep.steps,
        max rEmpty.peakSpace rSweep.peakSpace⟩ := rfl


/-- Elementary bound `logBase 2 n ≤ n` for all `1 ≤ n` (from `n < 2 ^ n`). -/
public theorem logBase_two_le_self {n : ℕ} (hn : 1 ≤ n) : logBase 2 n ≤ (n : ℝ) := by
  rw [logBase_eq_div]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
  have h1 : Real.log (n : ℝ) ≤ (n : ℝ) * Real.log 2 := by
    calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log (by positivity) hpow
      _ = (n : ℝ) * Real.log 2 := Real.log_pow 2 n
  exact (div_le_iff₀ hlog2).mpr h1

/-- If a compressed point set has zero `colorWeight` for every compressed color on predicate `inQ`,
then the uncompressed point set `P` also has zero `colorWeight` for every original color. -/
public theorem colorWeight_eq_zero_of_compress {d φ : ℕ} {α W : Type*} [AddCommMonoid W]
    [DecidableEq W] (P : PointSet d φ α W) (cp : CompressedPointSet d φ α W)
    (inQ : (Fin d → α) → Prop) [DecidablePred inQ]
    (hdec : ∀ out : List (Fin cp.numColors × W),
      CorrectReport cp.points inQ out →
      CorrectReport P inQ (decompressReport cp.origColor out).val)
    (hcp0 : ∀ c' : Fin cp.numColors, colorWeight cp.points inQ c' = 0) (c : Fin φ) :
    colorWeight P inQ c = 0 := by
  have hcp_empty : CorrectReport cp.points inQ [] :=
    ⟨List.nodup_nil, fun _ _ h ↦ (by cases h), fun c' hne ↦ absurd (hcp0 c') hne⟩
  have hP_empty := hdec [] hcp_empty
  by_contra hne
  have hm := hP_empty.complete c hne
  rw [decompressReport_nil] at hm
  cases hm

end Papers.arxiv_2603_11898

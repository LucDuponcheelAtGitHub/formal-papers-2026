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

public import Papers.arxiv_2603_11898.Defs

import Mathlib.Tactic.Linarith

/-!
# Balanced `s`-ary Strip Partitioning and Binary Routers

Provides the coordinate-grouped `s`-ary strip partitioning and balanced binary routing primitives
used across Section 3 (`lem:2d_dominance`, `thm:tradeoff_dominance_data_structure`,
`lem:data_structureIncreaseNumberOfSides`) and Section 6 (`lem:dominanceOfflineSweep`):

* `groupByKey`: collapses a key-sorted list into maximal equal-key runs (`Run α γ`) with strictly
  increasing keys.
* `partitionRuns`: greedily packs runs into at most `2 * s - 1` strips (`Strip α γ`) such that
  every multi-run strip has total point count `≤ ⌈N / s⌉` and every heavy single-run strip
  terminates immediately as a single-coordinate leaf.
* `prefixPoints`: computes the left-prefix sets `L_i = ⋃_{h < i} S_h` for all strips `S_i`.
* `RouterTree`: balanced binary search tree over a strictly increasing list of strips, routing any
  query coordinate `q` to the rightmost strip with `minKey ≤ q` in `≤ Nat.clog 2 r + 1` steps.

## Main definitions

* `KeyRun`, `groupByKey`, `Strip`, `partitionRuns`, `prefixStrips`, `RouterTree`.

## Main results

* `groupByKey_spec`, `partitionRuns_spec`, `prefixStrips_spec`, `RouterTree.ofList_spec`,
  `RouterTree.route_spec`.
-/

public section

namespace Papers.arxiv_2603_11898

/-- A nonempty run of items all sharing the exact same key `key : α`. -/
public structure KeyRun (α γ : Type*) where
  /-- Common key shared by all items in this run. -/
  key : α
  /-- Nonempty list of items with key `key`. -/
  items : List γ

/-- Group a `key`-sorted list into maximal runs of equal key, preserving total element count
and exact order of elements. -/
public def groupByKey {α γ : Type*} [DecidableEq α] (key : γ → α) :
    List γ → Timed (List (KeyRun α γ))
  | [] => ⟨[], 1⟩
  | x :: xs =>
    let r := groupByKey key xs
    match r.val with
    | [] => ⟨[⟨key x, [x]⟩], r.steps + 1⟩
    | run :: rest =>
      if key x = run.key then
        ⟨⟨run.key, x :: run.items⟩ :: rest, r.steps + 1⟩
      else
        ⟨⟨key x, [x]⟩ :: run :: rest, r.steps + 1⟩

/-- Flatten a list of `KeyRun`s back to a list of items. -/
@[expose] public def flattenRuns {α γ : Type*} (runs : List (KeyRun α γ)) : List γ :=
  (runs.map KeyRun.items).flatten

/-- Flattening an empty list of runs gives `[]`. -/
@[simp] public theorem flattenRuns_nil {α γ : Type*} :
    flattenRuns ([] : List (KeyRun α γ)) = [] := rfl

/-- Flattening `r :: rs` prepends `r.items` to `flattenRuns rs`. -/
@[simp] public theorem flattenRuns_cons {α γ : Type*} (r : KeyRun α γ) (rs : List (KeyRun α γ)) :
    flattenRuns (r :: rs) = r.items ++ flattenRuns rs := rfl

/-- Flattening distributes over list concatenation of runs. -/
@[simp] public theorem flattenRuns_append {α γ : Type*} (rs₁ rs₂ : List (KeyRun α γ)) :
    flattenRuns (rs₁ ++ rs₂) = flattenRuns rs₁ ++ flattenRuns rs₂ := by
  simp [flattenRuns]

/-- Explicit `List.flatten` formula for `flattenRuns`. -/
public theorem flattenRuns_eq_flatten {α γ : Type*} (runs : List (KeyRun α γ)) :
    flattenRuns runs = (runs.map KeyRun.items).flatten := rfl

/-- Exact specification of `groupByKey` on a key-sorted list. -/
public theorem groupByKey_spec {α γ : Type*} [LinearOrder α] (key : γ → α) (xs : List γ)
    (hpw : xs.Pairwise fun a b ↦ key a ≤ key b) :
    let r := groupByKey key xs
    flattenRuns r.val = xs ∧
      r.val.Pairwise (fun a b ↦ a.key < b.key) ∧
      (∀ run ∈ r.val, run.items ≠ [] ∧ ∀ x ∈ run.items, key x = run.key) ∧
      r.val.length ≤ xs.length ∧
      r.steps ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [groupByKey, flattenRuns]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    obtain ⟨hflat, hpw_r, hall, hlen, hst⟩ := ih hpw.2
    unfold groupByKey
    cases hres : (groupByKey key xs).val with
    | nil =>
      have hxs_nil : xs = [] := by
        rw [← hflat, hres]; rfl
      subst hxs_nil
      simp only [hres]
      simp [groupByKey, flattenRuns]
    | cons run rest =>
      rw [hres] at hflat hpw_r hall hlen
      have hrun_prop := hall run List.mem_cons_self
      have hx_le_run : key x ≤ run.key := by
        obtain ⟨y, ys, hitems⟩ := List.exists_cons_of_ne_nil hrun_prop.1
        have hy_xs : y ∈ xs := by
          rw [← hflat]
          simp [flattenRuns, hitems]
        rw [← hrun_prop.2 y (by simp [hitems])]
        exact hpw.1 y hy_xs
      simp only [hres]
      split_ifs with heq
      · refine ⟨?_, ?_, ?_, by simp at hlen ⊢; omega, by simp; omega⟩
        · simp only [flattenRuns, List.map_cons, List.flatten_cons, List.cons_append]
          simpa [flattenRuns] using congrArg (List.cons x) hflat
        · rw [List.pairwise_cons] at hpw_r ⊢
          exact hpw_r
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | htl
          · refine ⟨List.cons_ne_nil _ _, fun z hz ↦ ?_⟩
            rcases List.mem_cons.mp hz with rfl | hztl
            · exact heq
            · exact hrun_prop.2 z hztl
          · exact hall u (List.mem_cons_of_mem _ htl)
      · have hx_lt : key x < run.key := lt_of_le_of_ne hx_le_run heq
        refine ⟨?_, ?_, ?_, by simp at hlen ⊢; omega, by simp; omega⟩
        · simp only [flattenRuns, List.map_cons, List.flatten_cons, List.singleton_append]
          simpa [flattenRuns] using congrArg (List.cons x) hflat
        · rw [List.pairwise_cons]
          refine ⟨fun b hb ↦ ?_, hpw_r⟩
          rcases List.mem_cons.mp hb with rfl | hbtl
          · exact hx_lt
          · exact lt_trans hx_lt ((List.pairwise_cons.mp hpw_r).1 b hbtl)
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | htl
          · exact ⟨List.cons_ne_nil _ _, fun z hz ↦ by
              simp only [List.mem_singleton] at hz; subst hz; rfl⟩
          · exact hall u htl

/-- A contiguous strip of one or more `KeyRun`s. -/
public structure Strip (α γ : Type*) where
  /-- Minimum key (key of the first run in `runs`). -/
  minKey : α
  /-- Maximum key (key of the last run in `runs`). -/
  maxKey : α
  /-- Nonempty list of `KeyRun`s belonging to this strip. -/
  runs : List (KeyRun α γ)
  /-- Cached total number of items across all runs in `runs`. -/
  count : ℕ

/-- Flatten a list of `Strip`s back to a list of `KeyRun`s. -/
@[expose] public def flattenStripsRuns {α γ : Type*} (ss : List (Strip α γ)) :
    List (KeyRun α γ) :=
  (ss.map Strip.runs).flatten

/-- Flattening an empty list of strips gives no runs. -/
@[simp] public theorem flattenStripsRuns_nil {α γ : Type*} :
    flattenStripsRuns ([] : List (Strip α γ)) = [] := rfl

/-- Flattening `st :: ss` prepends `st.runs` to `flattenStripsRuns ss`. -/
@[simp] public theorem flattenStripsRuns_cons {α γ : Type*} (st : Strip α γ)
    (ss : List (Strip α γ)) :
    flattenStripsRuns (st :: ss) = st.runs ++ flattenStripsRuns ss := rfl

/-- `flattenStripsRuns` distributes over list concatenation. -/
@[simp] public theorem flattenStripsRuns_append {α γ : Type*} (ss₁ ss₂ : List (Strip α γ)) :
    flattenStripsRuns (ss₁ ++ ss₂) = flattenStripsRuns ss₁ ++ flattenStripsRuns ss₂ := by
  simp [flattenStripsRuns]

/-- Explicit `List.flatten` formula for `flattenStripsRuns`. -/
public theorem flattenStripsRuns_eq_flatten {α γ : Type*} (ss : List (Strip α γ)) :
    flattenStripsRuns ss = (ss.map Strip.runs).flatten := rfl

/-- Flatten a list of `Strip`s all the way to items. -/
@[expose] public def flattenStrips {α γ : Type*} (ss : List (Strip α γ)) : List γ :=
  flattenRuns (flattenStripsRuns ss)

/-- Flattening an empty list of strips gives no items. -/
@[simp] public theorem flattenStrips_nil {α γ : Type*} :
    flattenStrips ([] : List (Strip α γ)) = [] := rfl

/-- Flattening `st :: ss` prepends `flattenRuns st.runs` to `flattenStrips ss`. -/
@[simp] public theorem flattenStrips_cons {α γ : Type*} (st : Strip α γ) (ss : List (Strip α γ)) :
    flattenStrips (st :: ss) = flattenRuns st.runs ++ flattenStrips ss := by
  cases st
  simp [flattenStrips]

/-- `flattenStrips` distributes over list concatenation. -/
@[simp] public theorem flattenStrips_append {α γ : Type*} (ss₁ ss₂ : List (Strip α γ)) :
    flattenStrips (ss₁ ++ ss₂) = flattenStrips ss₁ ++ flattenStrips ss₂ := by
  simp [flattenStrips]

/-- Relationship between `flattenStrips` and `flattenRuns ∘ flattenStripsRuns`. -/
public theorem flattenStrips_eq_flattenRuns {α γ : Type*} (ss : List (Strip α γ)) :
    flattenStrips ss = flattenRuns (flattenStripsRuns ss) := rfl

/-- Greedy run-packing loop: given capacity `cap ≥ 1`, an optional currently open strip
`(minKey, maxKey, revRuns, curCount)`, and remaining runs `runs`, pack into contiguous strips
where every multi-run strip has `count ≤ cap` and any adjacent pair of emitted strips has
combined count `> cap`. -/
public def packRunsAux {α γ : Type*} (cap : ℕ) :
    Option (α × α × List (KeyRun α γ) × ℕ) → List (KeyRun α γ) → Timed (List (Strip α γ))
  | none, [] => ⟨[], 1⟩
  | some (lo, hi, acc, cnt), [] => ⟨[⟨lo, hi, acc.reverse, cnt⟩], 1⟩
  | none, r :: rest =>
    let len := r.items.length
    if cap < len then
      let recRes := packRunsAux cap none rest
      ⟨⟨r.key, r.key, [r], len⟩ :: recRes.val, recRes.steps + 1⟩
    else
      let recRes := packRunsAux cap (some (r.key, r.key, [r], len)) rest
      ⟨recRes.val, recRes.steps + 1⟩
  | some (lo, hi, acc, cnt), r :: rest =>
    let len := r.items.length
    if cnt + len ≤ cap then
      let recRes := packRunsAux cap (some (lo, r.key, r :: acc, cnt + len)) rest
      ⟨recRes.val, recRes.steps + 1⟩
    else if cap < len then
      let recRes := packRunsAux cap none rest
      ⟨⟨lo, hi, acc.reverse, cnt⟩ :: ⟨r.key, r.key, [r], len⟩ :: recRes.val, recRes.steps + 1⟩
    else
      let recRes := packRunsAux cap (some (r.key, r.key, [r], len)) rest
      ⟨⟨lo, hi, acc.reverse, cnt⟩ :: recRes.val, recRes.steps + 1⟩

/-- Partition a list of `KeyRun`s into balanced strips with capacity `cap`. -/
public def partitionRuns {α γ : Type*} (cap : ℕ) (runs : List (KeyRun α γ)) :
    Timed (List (Strip α γ)) :=
  packRunsAux cap none runs

/-- Sum of `count` fields over a list of strips. -/
@[expose] public def stripsTotalCount {α γ : Type*} (ss : List (Strip α γ)) : ℕ :=
  (ss.map Strip.count).sum

/-- Adjacent-pair density predicate: every pair of consecutive strips in `ss` has combined count
strictly exceeding `cap`. -/
public def PairHeavy {α γ : Type*} (cap : ℕ) : List (Strip α γ) → Prop
  | [] => True
  | [_] => True
  | s₁ :: s₂ :: rest => cap < s₁.count + s₂.count ∧ PairHeavy cap (s₂ :: rest)

/-- Any list of strips satisfying `PairHeavy cap` obeys `(ss.length / 2) * (cap + 1) ≤ total`. -/
public theorem PairHeavy.length_bound {α γ : Type*} {cap : ℕ} :
    ∀ {ss : List (Strip α γ)}, PairHeavy cap ss →
      (ss.length / 2) * (cap + 1) ≤ stripsTotalCount ss := by
  intro ss
  induction hn : ss.length using Nat.strong_induction_on generalizing ss with
  | _ n ih =>
    intro hh
    match ss with
    | [] => simp [stripsTotalCount, ← hn]
    | [_] => simp [stripsTotalCount, ← hn]
    | s₁ :: s₂ :: rest =>
      simp only [List.length_cons] at hn
      have hsub := ih rest.length (by omega) rfl (by
        cases rest with
        | nil => trivial
        | cons _ _ => exact hh.2.2)
      have h1 : cap + 1 ≤ s₁.count + s₂.count := hh.1
      have hdiv : n / 2 = rest.length / 2 + 1 := by omega
      rw [hdiv, Nat.add_mul, one_mul]
      simp only [stripsTotalCount, List.map_cons, List.sum_cons] at hsub ⊢
      omega

/-- Every strip in `ss` satisfies the strip invariants: nonempty runs, accurate cached `count`,
exact `minKey`/`maxKey` bounds on run keys, and `runs.length > 1 → count ≤ cap`. -/
@[expose] public def StripValid {α γ : Type*} [LinearOrder α] (cap : ℕ) (s : Strip α γ) : Prop :=
  s.runs ≠ [] ∧
  s.count = (flattenRuns s.runs).length ∧
  s.runs.Pairwise (fun a b ↦ a.key < b.key) ∧
  (∀ r ∈ s.runs, s.minKey ≤ r.key ∧ r.key ≤ s.maxKey) ∧
  (∃ r ∈ s.runs, r.key = s.minKey) ∧
  (∃ r ∈ s.runs, r.key = s.maxKey) ∧
  (1 < s.runs.length → s.count ≤ cap)

/-- Helper: flattening `acc.reverse ++ rest` and key-range invariants for `packRunsAux`. -/
private theorem packRunsAux_spec {α γ : Type*} [LinearOrder α] (cap : ℕ) :
    ∀ (runs : List (KeyRun α γ)) (cur : Option (α × α × List (KeyRun α γ) × ℕ)),
      runs.Pairwise (fun a b ↦ a.key < b.key) →
      (match cur with
       | none => True
       | some (lo, hi, acc, cnt) =>
         acc ≠ [] ∧ cnt = (flattenRuns acc.reverse).length ∧ cnt ≤ cap ∧
         acc.reverse.Pairwise (fun a b ↦ a.key < b.key) ∧
         (∀ r ∈ acc.reverse, lo ≤ r.key ∧ r.key ≤ hi) ∧
         (∃ r ∈ acc.reverse, r.key = lo) ∧
         (∃ r ∈ acc.reverse, r.key = hi) ∧
         (∀ r ∈ runs, hi < r.key)) →
      let out := packRunsAux cap cur runs
      let prefixRuns := match cur with | none => [] | some (_, _, acc, _) => acc.reverse
      flattenStripsRuns out.val = prefixRuns ++ runs ∧
        (∀ s ∈ out.val, StripValid cap s) ∧
        out.val.Pairwise (fun a b ↦ a.maxKey < b.minKey) ∧
        PairHeavy cap out.val ∧
        (match cur, out.val with
         | some (lo, _, _, cnt), s :: _ => s.minKey = lo ∧ cnt ≤ s.count
         | _, _ => True) ∧
        (match cur, runs, out.val with
         | none, r :: _, s :: _ => s.minKey = r.key ∧ r.items.length ≤ s.count
         | _, _, _ => True) ∧
        out.steps ≤ runs.length + 1 := by
  intro runs
  induction runs with
  | nil =>
    intro cur _ hcur
    cases cur with
    | none =>
      simp [packRunsAux, flattenStripsRuns, PairHeavy]
    | some c =>
      rcases c with ⟨lo, hi, acc, cnt⟩
      obtain ⟨hne, hcnt, hle, hpw, hbounds, hlo, hhi, _⟩ := hcur
      have hne_rev : acc.reverse ≠ [] := by simpa using hne
      simp only [packRunsAux, flattenStripsRuns, List.map_singleton, List.flatten_singleton,
        List.append_nil, List.mem_singleton, List.pairwise_singleton, PairHeavy]
      refine ⟨trivial, ?_, trivial, trivial, ⟨trivial, le_rfl⟩, trivial, by omega⟩
      intro s hs; subst hs
      exact ⟨hne_rev, hcnt, hpw, hbounds, hlo, hhi, fun _ ↦ hle⟩
  | cons r rest ih =>
    intro cur hpw_runs hcur
    rw [List.pairwise_cons] at hpw_runs
    cases cur with
    | none =>
      unfold packRunsAux
      dsimp only
      split_ifs with hheavy
      · obtain ⟨hflat, hval, hpw_s, hph, _, hhead, hst⟩ := ih none hpw_runs.2 trivial
        set res := packRunsAux cap none rest
        have hlt_rest : ∀ s ∈ res.val, r.key < s.minKey := by
          intro s hs
          obtain ⟨u, hu_s, hu_min⟩ := (hval s hs).2.2.2.2.1
          have hu_rest : u ∈ rest := by
            have : u ∈ flattenStripsRuns res.val := by
              simp only [flattenStripsRuns, List.mem_flatten, List.mem_map]
              exact ⟨s.runs, ⟨s, hs, rfl⟩, hu_s⟩
            rwa [hflat] at this
          rw [← hu_min]; exact hpw_runs.1 u hu_rest
        have hph_cons : PairHeavy cap (⟨r.key, r.key, [r], r.items.length⟩ :: res.val) := by
          cases hres : res.val with
          | nil => trivial
          | cons s₂ tl =>
            rw [hres] at hph
            exact ⟨by dsimp; omega, hph⟩
        refine ⟨?_, ?_, ?_, hph_cons, trivial, ⟨rfl, le_rfl⟩, by simp; omega⟩
        · simp only [flattenStripsRuns, List.map_cons, List.flatten_cons, List.singleton_append,
            List.nil_append]
          exact congrArg (List.cons r) hflat
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | htl
          · refine ⟨List.cons_ne_nil _ _, by simp [flattenRuns], List.pairwise_singleton _ _,
              by simp, ⟨r, by simp, rfl⟩, ⟨r, by simp, rfl⟩, by simp⟩
          · exact hval s htl
        · rw [List.pairwise_cons]
          exact ⟨hlt_rest, hpw_s⟩
      · have hle_cap : r.items.length ≤ cap := le_of_not_gt hheavy
        have hcur' : [r] ≠ [] ∧ r.items.length = (flattenRuns [r].reverse).length ∧
            r.items.length ≤ cap ∧ [r].reverse.Pairwise (fun a b ↦ a.key < b.key) ∧
            (∀ u ∈ [r].reverse, r.key ≤ u.key ∧ u.key ≤ r.key) ∧
            (∃ u ∈ [r].reverse, u.key = r.key) ∧
            (∃ u ∈ [r].reverse, u.key = r.key) ∧
            (∀ u ∈ rest, r.key < u.key) :=
          ⟨List.cons_ne_nil _ _, by simp [flattenRuns], hle_cap, by simp, by simp,
            ⟨r, by simp, rfl⟩, ⟨r, by simp, rfl⟩, hpw_runs.1⟩
        obtain ⟨hflat, hval, hpw_s, hph, hhead, _, hst⟩ :=
          ih (some (r.key, r.key, [r], r.items.length)) hpw_runs.2 hcur'
        refine ⟨by simpa using hflat, hval, hpw_s, hph, trivial, ?_, by simp; omega⟩
        cases hres : (packRunsAux cap (some (r.key, r.key, [r], r.items.length)) rest).val with
        | nil => trivial
        | cons s tl => rw [hres] at hhead; exact hhead
    | some c =>
      rcases c with ⟨lo, hi, acc, cnt⟩
      obtain ⟨hne, hcnt, hle, hpw_acc, hbounds, hlo, hhi, hhi_lt⟩ := hcur
      have hne_rev : acc.reverse ≠ [] := by simpa using hne
      have hhi_lt_r : hi < r.key := hhi_lt r List.mem_cons_self
      have hlo_le_hi : lo ≤ hi := by
        obtain ⟨u, hu, hu_eq⟩ := hlo; rw [← hu_eq]; exact (hbounds u hu).2
      unfold packRunsAux
      dsimp only
      split_ifs with hfit hheavy
      · -- Add `r` to current open strip!
        have hrev_eq : (r :: acc).reverse = acc.reverse ++ [r] := by simp
        have hcur' :
            (r :: acc) ≠ [] ∧ cnt + r.items.length = (flattenRuns (r :: acc).reverse).length ∧
            cnt + r.items.length ≤ cap ∧ (r :: acc).reverse.Pairwise (fun a b ↦ a.key < b.key) ∧
            (∀ u ∈ (r :: acc).reverse, lo ≤ u.key ∧ u.key ≤ r.key) ∧
            (∃ u ∈ (r :: acc).reverse, u.key = lo) ∧
            (∃ u ∈ (r :: acc).reverse, u.key = r.key) ∧
            (∀ u ∈ rest, r.key < u.key) := by
          rw [hrev_eq]
          refine ⟨List.cons_ne_nil _ _, ?_, hfit, ?_, ?_, ?_, ?_, hpw_runs.1⟩
          · simp only [flattenRuns, List.map_append, List.map_singleton, List.flatten_append,
              List.flatten_singleton, List.length_append] at hcnt ⊢
            omega
          · rw [List.pairwise_append]
            refine ⟨hpw_acc, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
            simp only [List.mem_singleton] at hb; subst hb
            exact lt_of_le_of_lt (hbounds a ha).2 hhi_lt_r
          · intro u hu
            rcases List.mem_append.mp hu with h1 | h2
            · exact ⟨(hbounds u h1).1, le_of_lt (lt_of_le_of_lt (hbounds u h1).2 hhi_lt_r)⟩
            · simp only [List.mem_singleton] at h2; subst h2
              exact ⟨le_of_lt (lt_of_le_of_lt hlo_le_hi hhi_lt_r), le_rfl⟩
          · obtain ⟨u, hu, hu_eq⟩ := hlo
            exact ⟨u, List.mem_append.mpr (Or.inl hu), hu_eq⟩
          · exact ⟨r, List.mem_append.mpr (Or.inr List.mem_cons_self), rfl⟩
        obtain ⟨hflat, hval, hpw_s, hph, hhead, _, hst⟩ :=
          ih (some (lo, r.key, r :: acc, cnt + r.items.length)) hpw_runs.2 hcur'
        refine ⟨?_, hval, hpw_s, hph, ?_, trivial, by simp; omega⟩
        · simpa [hrev_eq, List.append_assoc] using hflat
        · cases hres :
              (packRunsAux cap (some (lo, r.key, r :: acc, cnt + r.items.length)) rest).val with
          | nil => trivial
          | cons s tl => rw [hres] at hhead; exact ⟨hhead.1, by omega⟩
      · -- Close current strip AND emit heavy singleton strip `[r]`!
        obtain ⟨hflat, hval, hpw_s, hph, _, _, hst⟩ := ih none hpw_runs.2 trivial
        set res := packRunsAux cap none rest
        have hlt_rest : ∀ s ∈ res.val, r.key < s.minKey := by
          intro s hs
          obtain ⟨u, hu_s, hu_min⟩ := (hval s hs).2.2.2.2.1
          have hu_rest : u ∈ rest := by
            have : u ∈ flattenStripsRuns res.val := by
              simp only [flattenStripsRuns, List.mem_flatten, List.mem_map]
              exact ⟨s.runs, ⟨s, hs, rfl⟩, hu_s⟩
            rwa [hflat] at this
          rw [← hu_min]; exact hpw_runs.1 u hu_rest
        have hph2 : PairHeavy cap (⟨r.key, r.key, [r], r.items.length⟩ :: res.val) := by
          cases hres : res.val with
          | nil => trivial
          | cons s₂ tl =>
            rw [hres] at hph
            exact ⟨by dsimp; omega, hph⟩
        have hph1 : PairHeavy cap
            (⟨lo, hi, acc.reverse, cnt⟩ :: ⟨r.key, r.key, [r], r.items.length⟩ :: res.val) :=
          ⟨by dsimp; omega, hph2⟩
        refine ⟨?_, ?_, ?_, hph1, ⟨rfl, le_rfl⟩, trivial, by simp; omega⟩
        · change acc.reverse ++ r :: flattenStripsRuns res.val = acc.reverse ++ r :: rest
          rw [hflat]; simp
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | h1
          · exact ⟨hne_rev, hcnt, hpw_acc, hbounds, hlo, hhi, fun _ ↦ hle⟩
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact ⟨List.cons_ne_nil _ _, by simp [flattenRuns], List.pairwise_singleton _ _,
                by simp, ⟨r, by simp, rfl⟩, ⟨r, by simp, rfl⟩, by simp⟩
            · exact hval s h2
        · rw [List.pairwise_cons, List.pairwise_cons]
          refine ⟨fun s hs ↦ ?_, hlt_rest, hpw_s⟩
          rcases List.mem_cons.mp hs with rfl | htl
          · exact hhi_lt_r
          · exact lt_trans hhi_lt_r (hlt_rest s htl)
      · -- Close current strip and start a new open strip with `[r]`!
        have hle_cap : r.items.length ≤ cap := le_of_not_gt hheavy
        have hnot_fit : cap < cnt + r.items.length := lt_of_not_ge hfit
        have hcur' : [r] ≠ [] ∧ r.items.length = (flattenRuns [r].reverse).length ∧
            r.items.length ≤ cap ∧ [r].reverse.Pairwise (fun a b ↦ a.key < b.key) ∧
            (∀ u ∈ [r].reverse, r.key ≤ u.key ∧ u.key ≤ r.key) ∧
            (∃ u ∈ [r].reverse, u.key = r.key) ∧
            (∃ u ∈ [r].reverse, u.key = r.key) ∧
            (∀ u ∈ rest, r.key < u.key) :=
          ⟨List.cons_ne_nil _ _, by simp [flattenRuns], hle_cap, by simp, by simp,
            ⟨r, by simp, rfl⟩, ⟨r, by simp, rfl⟩, hpw_runs.1⟩
        obtain ⟨hflat, hval, hpw_s, hph, hhead, _, hst⟩ :=
          ih (some (r.key, r.key, [r], r.items.length)) hpw_runs.2 hcur'
        set res := packRunsAux cap (some (r.key, r.key, [r], r.items.length)) rest
        have hlt_res : ∀ s ∈ res.val, hi < s.minKey := by
          intro s hs
          obtain ⟨u, hu_s, hu_min⟩ := (hval s hs).2.2.2.2.1
          have hu_in : u ∈ [r] ++ rest := by
            have : u ∈ flattenStripsRuns res.val := by
              simp only [flattenStripsRuns, List.mem_flatten, List.mem_map]
              exact ⟨s.runs, ⟨s, hs, rfl⟩, hu_s⟩
            simpa [hflat] using this
          rw [← hu_min]
          rcases List.mem_cons.mp hu_in with rfl | htl
          · exact hhi_lt_r
          · exact lt_trans hhi_lt_r (hpw_runs.1 u htl)
        have hph1 : PairHeavy cap (⟨lo, hi, acc.reverse, cnt⟩ :: res.val) := by
          cases hres : res.val with
          | nil => trivial
          | cons s₂ tl =>
            rw [hres] at hph hhead
            exact ⟨by dsimp; omega, hph⟩
        refine ⟨?_, ?_, ?_, hph1, ⟨rfl, le_rfl⟩, trivial, by simp; omega⟩
        · change acc.reverse ++ flattenStripsRuns res.val = acc.reverse ++ r :: rest
          rw [hflat]; simp
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | htl
          · exact ⟨hne_rev, hcnt, hpw_acc, hbounds, hlo, hhi, fun _ ↦ hle⟩
          · exact hval s htl
        · rw [List.pairwise_cons]
          exact ⟨hlt_res, hpw_s⟩

/-- Full specification of `partitionRuns` with `cap = (N + s - 1) / s` (`s ≥ 2`, `N = total items`):
produces at most `min runs.length (2 * s - 1)` strictly separated strips whose union equals
`runs`, where every multi-run strip has `count ≤ cap`! -/
public theorem partitionRuns_spec {α γ : Type*} [LinearOrder α]
    (s : ℕ) (hs : 2 ≤ s) (runs : List (KeyRun α γ))
    (hpw : runs.Pairwise fun a b ↦ a.key < b.key)
    (hnonempty : ∀ r ∈ runs, r.items ≠ []) :
    let N := (flattenRuns runs).length
    let cap := (N + s - 1) / s
    let out := partitionRuns cap runs
    flattenStripsRuns out.val = runs ∧
      (∀ st ∈ out.val, StripValid cap st) ∧
      out.val.Pairwise (fun a b ↦ a.maxKey < b.minKey) ∧
      stripsTotalCount out.val = N ∧
      out.val.length ≤ 2 * s - 1 ∧
      out.val.length ≤ runs.length ∧
      out.steps ≤ runs.length + 1 := by
  dsimp only [partitionRuns]
  set N := (flattenRuns runs).length
  set cap := (N + s - 1) / s
  obtain ⟨hflat, hval, hpw_s, hph, _, _, hst⟩ := packRunsAux_spec cap runs none hpw trivial
  simp only [List.nil_append] at hflat
  have htot : stripsTotalCount (packRunsAux cap none runs).val = N := by
    have haux : ∀ (ss : List (Strip α γ)),
        (∀ st ∈ ss, st.count = (flattenRuns st.runs).length) →
        stripsTotalCount ss = (flattenRuns (flattenStripsRuns ss)).length := by
      intro ss
      induction ss with
      | nil => intro _; rfl
      | cons a tl iht =>
        intro hc
        simp only [stripsTotalCount, flattenStripsRuns, flattenRuns, List.map_cons, List.sum_cons,
          List.flatten_cons, List.map_append, List.flatten_append, List.length_append]
        have h1 := hc a List.mem_cons_self
        have h2 := iht fun u hu ↦ hc u (List.mem_cons_of_mem _ hu)
        simp only [stripsTotalCount, flattenStripsRuns, flattenRuns] at h1 h2
        omega
    rw [haux _ (fun st hst' ↦ (hval st hst').2.1), hflat]
  have hlen_runs : (packRunsAux cap none runs).val.length ≤ runs.length := by
    have haux : ∀ (ss : List (Strip α γ)),
        (∀ st ∈ ss, st.runs ≠ []) → ss.length ≤ (flattenStripsRuns ss).length := by
      intro ss
      induction ss with
      | nil => intro _; simp [flattenStripsRuns]
      | cons a tl iht =>
        intro hne
        have hpos : 1 ≤ a.runs.length := List.length_pos_of_ne_nil (hne a List.mem_cons_self)
        have htl := iht fun u hu ↦ hne u (List.mem_cons_of_mem _ hu)
        simp only [flattenStripsRuns, List.map_cons, List.flatten_cons, List.length_cons,
          List.length_append] at htl ⊢
        omega
    have h1 := haux (packRunsAux cap none runs).val fun st hst' ↦ (hval st hst').1
    rwa [hflat] at h1
  have hlen_2s : (packRunsAux cap none runs).val.length ≤ 2 * s - 1 := by
    cases runs with
    | nil =>
      have : (packRunsAux cap none ([] : List (KeyRun α γ))).val = [] := rfl
      rw [this]; simp
    | cons r₀ rrest =>
      have hN_pos : 1 ≤ N := by
        have hr0 : 1 ≤ r₀.items.length :=
          List.length_pos_of_ne_nil (hnonempty r₀ List.mem_cons_self)
        simp only [N, flattenRuns, List.map_cons, List.flatten_cons, List.length_append]
        omega
      have hN_le : N ≤ s * cap := by
        have hdiv := Nat.div_add_mod (N + s - 1) s
        have hmod := Nat.mod_lt (N + s - 1) (by omega : 0 < s)
        dsimp only [cap]; omega
      have hpair_le : ((packRunsAux cap none (r₀ :: rrest)).val.length / 2) * (cap + 1) ≤ N := by
        rw [← htot]; exact hph.length_bound
      have hdiv_lt : (packRunsAux cap none (r₀ :: rrest)).val.length / 2 < s := by
        by_contra hge
        have hge' : s ≤ (packRunsAux cap none (r₀ :: rrest)).val.length / 2 := le_of_not_gt hge
        have h1 : s * (cap + 1) ≤
            ((packRunsAux cap none (r₀ :: rrest)).val.length / 2) * (cap + 1) :=
          Nat.mul_le_mul_right _ hge'
        have h2 : s * (cap + 1) = s * cap + s := by rw [Nat.mul_add, mul_one]
        omega
      omega
  exact ⟨hflat, hval, hpw_s, htot, hlen_2s, hlen_runs, hst⟩

/-- Compute the left-prefix item lists `L_i = flatten (S_0 ++ ... ++ S_{i-1})` for each strip
`S_i` in a strip list, pairing each strip with its `L_i` (in reverse-accumulated linear time per
strip, total steps `≤ strips.length * totalItems + 1`). -/
public def prefixStripsAux {α γ : Type*} (pref : List γ) :
    List (Strip α γ) → Timed (List (Strip α γ × List γ))
  | [] => ⟨[], 1⟩
  | st :: rest =>
    let stItems := flattenRuns st.runs
    let r := prefixStripsAux (pref ++ stItems) rest
    ⟨(st, pref) :: r.val, r.steps + pref.length + stItems.length + 1⟩

/-- Pair every strip `S_i` with its exact left-prefix item list `L_i = ⋃_{h < i} S_h`. -/
@[expose] public def prefixStrips {α γ : Type*} (ss : List (Strip α γ)) :
    Timed (List (Strip α γ × List γ)) :=
  prefixStripsAux [] ss

/-- `prefixStrips` invokes `prefixStripsAux` with empty initial prefix. -/
public theorem prefixStrips_eq_aux {α γ : Type*} (ss : List (Strip α γ)) :
    prefixStrips ss = prefixStripsAux [] ss := rfl

/-- Specification of `prefixStripsAux`: exact prefix equality, exact partition of items at any
index `i`, and step bound. -/
public theorem prefixStripsAux_spec {α γ : Type*} :
    ∀ (ss : List (Strip α γ)) (pref : List γ),
      let r := prefixStripsAux pref ss
      r.val.length = ss.length ∧
        r.val.map Prod.fst = ss ∧
        (∀ i (st : Strip α γ) (L : List γ),
          r.val[i]? = some (st, L) →
          L = pref ++ flattenStrips (ss.take i) ∧
          L.length ≤ pref.length + (flattenStrips ss).length) ∧
        r.steps ≤ ss.length * (pref.length + (flattenStrips ss).length + 1) + 1 := by
  intro ss
  induction ss with
  | nil =>
    intro pref
    simp [prefixStripsAux]
  | cons st rest ih =>
    intro pref
    obtain ⟨hlen, hfst, hidx, hst⟩ := ih (pref ++ flattenRuns st.runs)
    have hflat_cons : flattenStrips (st :: rest) = flattenRuns st.runs ++ flattenStrips rest := by
      simp [flattenStrips, flattenStripsRuns, flattenRuns]
    have hlen_cons : (flattenStrips (st :: rest)).length =
        (flattenRuns st.runs).length + (flattenStrips rest).length := by
      rw [hflat_cons, List.length_append]
    refine ⟨by simp [prefixStripsAux, hlen], by simp [prefixStripsAux, hfst], ?_, ?_⟩
    · intro i st' L hget
      cases i with
      | zero =>
        simp only [prefixStripsAux, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq]
          at hget
        rcases hget with ⟨rfl, rfl⟩
        simp [flattenStrips, flattenStripsRuns, flattenRuns]
      | succ j =>
        simp only [prefixStripsAux, List.getElem?_cons_succ] at hget
        obtain ⟨hL, hL_len⟩ := hidx j st' L hget
        refine ⟨?_, ?_⟩
        · rw [hL, List.take_succ_cons, List.append_assoc]
          congr 1
          simp [flattenStrips, flattenStripsRuns, flattenRuns]
        · simp only [List.length_append] at hL_len
          omega
    · simp only [prefixStripsAux, List.length_cons]
      have h1 : rest.length *
            ((pref ++ flattenRuns st.runs).length + (flattenStrips rest).length + 1) =
          rest.length * (pref.length + (flattenStrips (st :: rest)).length + 1) := by
        simp only [List.length_append, hlen_cons]; congr 1; omega
      rw [h1] at hst
      have h2 : (rest.length + 1) * (pref.length + (flattenStrips (st :: rest)).length + 1) =
          rest.length * (pref.length + (flattenStrips (st :: rest)).length + 1) +
            (pref.length + (flattenStrips (st :: rest)).length + 1) := by
        rw [Nat.add_mul, one_mul]
      omega

/-- Balanced binary router tree over a list of strictly increasing keyed entries `(minKey, payload)`
for `O(log r)` strip routing and binary expansion of `s`-ary tree nodes. -/
public inductive RouterTree (α γ : Type*) where
  /-- Leaf holding one strip entry `(minKey, payload)`. -/
  | leaf (minKey : α) (payload : γ)
  /-- Internal split node: `splitKey` is the minimum key of the `right` subtree. -/
  | branch (splitKey : α) (left right : RouterTree α γ)

/-- Height (longest root-to-leaf edge count) of a `RouterTree`. -/
@[expose] public def RouterTree.height {α γ : Type*} : RouterTree α γ → ℕ
  | .leaf _ _ => 0
  | .branch _ l r => 1 + max l.height r.height

/-- Height of a leaf `RouterTree` is `0`. -/
@[simp] public theorem RouterTree.height_leaf {α γ : Type*} (k : α) (v : γ) :
    (RouterTree.leaf k v).height = 0 := rfl

/-- Height of a branch `RouterTree`. -/
@[simp] public theorem RouterTree.height_branch {α γ : Type*} (sp : α)
    (l r : RouterTree α γ) : (RouterTree.branch sp l r).height = 1 + max l.height r.height := rfl

/-- Number of nodes in a `RouterTree`. -/
@[expose] public def RouterTree.numNodes {α γ : Type*} : RouterTree α γ → ℕ
  | .leaf _ _ => 1
  | .branch _ l r => 1 + l.numNodes + r.numNodes

/-- Node count of a leaf `RouterTree` is `1`. -/
@[simp] public theorem RouterTree.numNodes_leaf {α γ : Type*} (k : α) (v : γ) :
    (RouterTree.leaf k v).numNodes = 1 := rfl

/-- Node count of a branch `RouterTree`. -/
@[simp] public theorem RouterTree.numNodes_branch {α γ : Type*} (sp : α)
    (l r : RouterTree α γ) : (RouterTree.branch sp l r).numNodes = 1 + l.numNodes + r.numNodes :=
  rfl

/-- In-order list of `(minKey, payload)` leaves of a `RouterTree`. -/
@[expose] public def RouterTree.leaves {α γ : Type*} : RouterTree α γ → List (α × γ)
  | .leaf k v => [(k, v)]
  | .branch _ l r => l.leaves ++ r.leaves

/-- Leaves of a leaf `RouterTree`. -/
@[simp] public theorem RouterTree.leaves_leaf {α γ : Type*} (k : α) (v : γ) :
    (RouterTree.leaf k v).leaves = [(k, v)] := rfl

/-- Leaves of a branch `RouterTree`. -/
@[simp] public theorem RouterTree.leaves_branch {α γ : Type*} (sp : α)
    (l r : RouterTree α γ) : (RouterTree.branch sp l r).leaves = l.leaves ++ r.leaves := rfl

/-- Build a balanced `RouterTree` from a nonempty list `xs` of length `n ≥ 1` (by splitting at
`n / 2`). Returns `(tree, minKey)` in `O(n)` steps. -/
public def RouterTree.ofNonempty {α γ : Type*} :
    (xs : List (α × γ)) → xs ≠ [] → Timed (RouterTree α γ × α)
  | [], h => absurd rfl h
  | [(k, v)], _ => ⟨(.leaf k v, k), 1⟩
  | a :: b :: rest, _ =>
    let n := (a :: b :: rest).length
    let mid := n / 2
    let leftList := (a :: b :: rest).take mid
    let rightList := (a :: b :: rest).drop mid
    have hl_ne : leftList ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp only [leftList, n, mid, List.length_take, List.length_cons, List.length_nil] at this
      omega
    have hr_ne : rightList ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp only [rightList, n, mid, List.length_drop, List.length_cons, List.length_nil] at this
      omega
    have _hl_lt : leftList.length < n := by
      simp only [leftList, n, mid, List.length_take, List.length_cons]; omega
    have _hr_lt : rightList.length < n := by
      simp only [rightList, n, mid, List.length_drop, List.length_cons]; omega
    let rL := RouterTree.ofNonempty leftList hl_ne
    let rR := RouterTree.ofNonempty rightList hr_ne
    ⟨(.branch rR.val.2 rL.val.1 rR.val.1, rL.val.2), rL.steps + rR.steps + n + 1⟩
termination_by xs => xs.length

/-- Route query key `q` down a `RouterTree` to the rightmost leaf with `minKey ≤ q` (assuming
`q ≥ leftmost.minKey`). -/
@[expose] public def RouterTree.route {α γ : Type*} [LinearOrder α] (q : α) :
    RouterTree α γ → Timed (α × γ)
  | .leaf k v => ⟨(k, v), 1⟩
  | .branch sp l r =>
    if sp ≤ q then
      let rr := r.route q
      ⟨rr.val, rr.steps + 1⟩
    else
      let rl := l.route q
      ⟨rl.val, rl.steps + 1⟩

/-- Routing at a leaf returns that leaf in `1` step. -/
@[simp] public theorem RouterTree.route_leaf {α γ : Type*} [LinearOrder α] (q k : α) (v : γ) :
    (RouterTree.leaf k v).route q = ⟨(k, v), 1⟩ := rfl

/-- Routing at a branch descends right when `sp ≤ q` and left otherwise. -/
@[simp] public theorem RouterTree.route_branch {α γ : Type*} [LinearOrder α] (q sp : α)
    (l r : RouterTree α γ) :
    (RouterTree.branch sp l r).route q =
      if sp ≤ q then ⟨(r.route q).val, (r.route q).steps + 1⟩
      else ⟨(l.route q).val, (l.route q).steps + 1⟩ := rfl

/-- Structural validity of a `RouterTree`: every `branch sp l r` has `sp = r.leaves[0].1` and
strictly increasing leaves. -/
@[expose] public def RouterTree.Valid {α γ : Type*} [LinearOrder α] : RouterTree α γ → Prop
  | .leaf _ _ => True
  | .branch sp l r =>
    l.Valid ∧ r.Valid ∧
    (∀ p ∈ l.leaves, p.1 < sp) ∧
    (∀ p ∈ r.leaves, sp ≤ p.1) ∧
    (∃ v, (sp, v) ∈ r.leaves)

/-- Exact specification of `RouterTree.ofNonempty`: preserves exact leaf list, achieves height
`≤ Nat.clog 2 xs.length`, node count `= 2 * xs.length - 1`, and satisfies `Valid`. -/
public theorem RouterTree.ofNonempty_spec {α γ : Type*} [LinearOrder α] :
    ∀ (xs : List (α × γ)) (hne : xs ≠ []),
      xs.Pairwise (fun a b ↦ a.1 < b.1) →
      let r := RouterTree.ofNonempty xs hne
      r.val.1.leaves = xs ∧
        (∃ v, (r.val.2, v) ∈ xs ∧ ∀ p ∈ xs, r.val.2 ≤ p.1) ∧
        r.val.1.Valid ∧
        r.val.1.height ≤ Nat.clog 2 xs.length ∧
        r.val.1.numNodes = 2 * xs.length - 1 ∧
        r.steps + 1 ≤ xs.length * (Nat.clog 2 xs.length + 3) := by
  intro xs
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    intro hne hpw
    match xs with
    | [] => exact absurd rfl hne
    | [(k, v)] =>
      simp only [List.length_singleton] at hn
      subst hn
      simp only [RouterTree.ofNonempty, RouterTree.leaves, RouterTree.Valid, RouterTree.height,
        RouterTree.numNodes, List.mem_singleton]
      exact ⟨trivial, ⟨v, rfl, fun p hp ↦ by subst hp; exact le_rfl⟩, trivial,
        Nat.zero_le _, by decide, by decide⟩
    | a :: b :: rest =>
      rcases a with ⟨ka, va⟩
      subst hn
      unfold RouterTree.ofNonempty
      dsimp only
      set full : List (α × γ) := (ka, va) :: b :: rest
      set mid := full.length / 2
      set leftList := full.take mid
      set rightList := full.drop mid
      have hl_len : leftList.length = mid := by
        simp only [leftList, mid, List.length_take]; omega
      have hr_len : rightList.length = full.length - mid := by
        simp only [rightList, mid, List.length_drop]
      have hl_ne : leftList ≠ [] := by
        intro h; have := congrArg List.length h; simp [hl_len, mid, full] at this
      have hr_ne : rightList ≠ [] := by
        intro h; have := congrArg List.length h; simp [hr_len, mid, full] at this; omega
      have hl_pos : 1 ≤ leftList.length := List.length_pos_of_ne_nil hl_ne
      have hr_pos : 1 ≤ rightList.length := List.length_pos_of_ne_nil hr_ne
      have hsplit : leftList ++ rightList = full := List.take_append_drop mid full
      have hpw_split : (leftList ++ rightList).Pairwise (fun x y ↦ x.1 < y.1) := by
        rwa [hsplit]
      rw [List.pairwise_append] at hpw_split
      obtain ⟨hpwL, hpwR, hLR⟩ := hpw_split
      obtain ⟨hL_lv, ⟨vL, hvL_m, hvL_min⟩, hL_val, hL_ht, hL_nd, hL_st⟩ :=
        ih leftList.length (by simp [hl_len, mid, full]; omega) leftList rfl hl_ne hpwL
      obtain ⟨hR_lv, ⟨vR, hvR_m, hvR_min⟩, hR_val, hR_ht, hR_nd, hR_st⟩ :=
        ih rightList.length (by simp [hr_len, mid, full]; omega) rightList rfl hr_ne hpwR
      have hclog_ge1 : 1 ≤ Nat.clog 2 full.length := by
        have h2 : 2 ≤ full.length := by simp [full]
        have := Nat.clog_mono_right 2 h2
        have h2eq : Nat.clog 2 2 = 1 := by decide
        omega
      have hclog_half : ∀ m, m ≤ full.length - mid → Nat.clog 2 m + 1 ≤ Nat.clog 2 full.length := by
        intro m hm
        have hpow : full.length ≤ 2 ^ Nat.clog 2 full.length := Nat.le_pow_clog (by decide) _
        have hpow' : 2 ^ Nat.clog 2 full.length = 2 * 2 ^ (Nat.clog 2 full.length - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hclog_ge1, pow_succ']
        have hm_pow : m ≤ 2 ^ (Nat.clog 2 full.length - 1) := by omega
        have hcm : Nat.clog 2 m ≤ Nat.clog 2 full.length - 1 :=
          (Nat.clog_le_iff_le_pow (by decide)).mpr hm_pow
        omega
      have hL_clog : Nat.clog 2 leftList.length + 1 ≤ Nat.clog 2 full.length :=
        hclog_half leftList.length (by omega)
      have hR_clog : Nat.clog 2 rightList.length + 1 ≤ Nat.clog 2 full.length :=
        hclog_half rightList.length (by omega)
      have hEqL (h : _) :
          ofNonempty (List.take (((ka, va) :: b :: rest).length / 2)
            ((ka, va) :: b :: rest)) h = ofNonempty leftList hl_ne := rfl
      have hEqR (h : _) :
          ofNonempty (List.drop (((ka, va) :: b :: rest).length / 2)
            ((ka, va) :: b :: rest)) h = ofNonempty rightList hr_ne := rfl
      have hFullLen : ((ka, va) :: b :: rest).length = full.length := rfl
      rw [hEqL, hEqR]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [RouterTree.leaves, hL_lv, hR_lv]; exact hsplit
      · refine ⟨vL, ?_, fun p hp ↦ ?_⟩
        · change (_, _) ∈ full; rw [← hsplit]; exact List.mem_append.mpr (Or.inl hvL_m)
        · change p ∈ full at hp
          rw [← hsplit, List.mem_append] at hp
          rcases hp with hpL | hpR
          · exact hvL_min p hpL
          · exact le_of_lt (hLR _ hvL_m p hpR)
      · refine ⟨hL_val, hR_val, ?_, ?_, ?_⟩
        · intro p hp; rw [hL_lv] at hp; exact hLR p hp _ hvR_m
        · intro p hp; rw [hR_lv] at hp; exact hvR_min p hp
        · rw [hR_lv]; exact ⟨vR, hvR_m⟩
      · simp only [RouterTree.height, hFullLen]; omega
      · simp only [RouterTree.numNodes, hL_nd, hR_nd, hFullLen]; omega
      · change (ofNonempty leftList hl_ne).steps + (ofNonempty rightList hr_ne).steps +
            full.length + 1 + 1 ≤ full.length * (Nat.clog 2 full.length + 3)
        have h1 : leftList.length * (Nat.clog 2 leftList.length + 3) +
            rightList.length * (Nat.clog 2 rightList.length + 3) ≤
            leftList.length * (Nat.clog 2 full.length + 2) +
            rightList.length * (Nat.clog 2 full.length + 2) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
        have h2 : leftList.length * (Nat.clog 2 full.length + 2) +
            rightList.length * (Nat.clog 2 full.length + 2) =
            full.length * (Nat.clog 2 full.length + 2) := by
          rw [← Nat.add_mul]; congr 1; omega
        have h3 : full.length * (Nat.clog 2 full.length + 3) =
            full.length * (Nat.clog 2 full.length + 2) + full.length := by
          rw [Nat.mul_add, Nat.mul_add]; omega
        omega

/-- Exact routing specification of `RouterTree.route`: for any `q` at least the leftmost key of
a valid `RouterTree`, `route q` returns the exact rightmost leaf `(k, v)` with `k ≤ q` in at most
`t.height + 1` steps! -/
public theorem RouterTree.route_spec {α γ : Type*} [LinearOrder α] (q : α) :
    ∀ (t : RouterTree α γ), t.Valid →
      (∃ p ∈ t.leaves, p.1 ≤ q) →
      let r := t.route q
      (t.leaves.filter fun p ↦ decide (p.1 ≤ q)).getLast? = some r.val ∧
        r.val ∈ t.leaves ∧
        r.val.1 ≤ q ∧
        r.steps ≤ t.height + 1 := by
  intro t
  induction t with
  | leaf k v =>
    intro _ hex
    rcases hex with ⟨p, hp, hle⟩
    simp only [RouterTree.leaves, List.mem_singleton] at hp
    subst hp
    simp [RouterTree.route, RouterTree.leaves, RouterTree.height, hle]
  | branch sp l r ihl ihr =>
    rintro ⟨hvL, hvR, hL_lt, hR_ge, ⟨vsp, hvsp⟩⟩ hex
    unfold RouterTree.route
    split_ifs with hsp
    · obtain ⟨hlast, hmem, hle, hst⟩ := ihr hvR ⟨(sp, vsp), hvsp, hsp⟩
      have hne : (r.leaves.filter fun p ↦ decide (p.1 ≤ q)) ≠ [] := by
        intro hnil; rw [hnil] at hlast; simp at hlast
      refine ⟨?_, by simp [RouterTree.leaves, hmem], hle, by simp [RouterTree.height]; omega⟩
      simp only [RouterTree.leaves, List.filter_append, List.getLast?_append_of_ne_nil _ hne]
      exact hlast
    · have hq_lt : q < sp := lt_of_not_ge hsp
      have hr_nil : (r.leaves.filter fun p ↦ decide (p.1 ≤ q)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp; simp [not_le.mpr (lt_of_lt_of_le hq_lt (hR_ge p hp))]
      have hexL : ∃ p ∈ l.leaves, p.1 ≤ q := by
        rcases hex with ⟨p, hp, hle⟩
        simp only [RouterTree.leaves, List.mem_append] at hp
        rcases hp with hpL | hpR
        · exact ⟨p, hpL, hle⟩
        · exact absurd (le_trans (hR_ge p hpR) hle) (not_le.mpr hq_lt)
      obtain ⟨hlast, hmem, hle, hst⟩ := ihl hvL hexL
      refine ⟨?_, by simp [RouterTree.leaves, hmem], hle, by simp [RouterTree.height]; omega⟩
      simp only [RouterTree.leaves, List.filter_append, hr_nil, List.append_nil]
      exact hlast

/-- Routing behavior when `q` is strictly less than every leaf key: `route q` descends to the
leftmost leaf (`t.leaves.head?`) in at most `t.height + 1` steps. -/
public theorem RouterTree.route_lt_all {α γ : Type*} [LinearOrder α] (q : α) :
    ∀ (t : RouterTree α γ), t.Valid →
      (∀ p ∈ t.leaves, q < p.1) →
      let r := t.route q
      t.leaves.head? = some r.val ∧
        r.val ∈ t.leaves ∧
        r.steps ≤ t.height + 1 := by
  intro t
  induction t with
  | leaf k v =>
    intro _ _
    simp [RouterTree.route, RouterTree.leaves, RouterTree.height]
  | branch sp l r ihl _ =>
    rintro ⟨hvL, _, _, _, ⟨vsp, hvsp⟩⟩ hlt
    have hq_lt : q < sp := hlt (sp, vsp) (by simp [RouterTree.leaves, hvsp])
    have hnot : ¬ sp ≤ q := not_le.mpr hq_lt
    unfold RouterTree.route
    simp only [hnot, ↓reduceIte]
    have hltL : ∀ p ∈ l.leaves, q < p.1 := fun p hp ↦ hlt p (by simp [RouterTree.leaves, hp])
    obtain ⟨hhead, hmem, hst⟩ := ihl hvL hltL
    have hneL : l.leaves ≠ [] := by
      intro hnil; rw [hnil] at hhead; simp at hhead
    refine ⟨?_, by simp [RouterTree.leaves, hmem], by simp [RouterTree.height]; omega⟩
    simp only [RouterTree.leaves, List.head?_append_of_ne_nil _ hneL]
    exact hhead

/-- Sum of `flattenRuns` lengths across a strip list equals `(flattenStrips ss).length`. -/
public theorem sum_strip_flatten_length {α γ : Type*} :
    ∀ (ss : List (Strip α γ)),
      (ss.map fun st ↦ (flattenRuns st.runs).length).sum = (flattenStrips ss).length
  | [] => by simp [flattenStrips, flattenStripsRuns, flattenRuns]
  | st :: rest => by
    simp only [List.map_cons, List.sum_cons, flattenStrips, flattenStripsRuns, flattenRuns,
      List.flatten_cons, List.map_append, List.flatten_append, List.length_append]
    have ih := sum_strip_flatten_length rest
    simp only [flattenStrips, flattenStripsRuns, flattenRuns] at ih
    omega

/-- Splitting `flattenStrips ss` at index `i` (`ss[i]? = some st`) decomposes it into
`flattenStrips (ss.take i) ++ flattenRuns st.runs ++ flattenStrips (ss.drop (i + 1))`. -/
public theorem flattenStrips_split_at {α γ : Type*} {ss : List (Strip α γ)} {i : ℕ}
    {st : Strip α γ} (hi : ss[i]? = some st) :
    flattenStrips ss =
      flattenStrips (ss.take i) ++ flattenRuns st.runs ++ flattenStrips (ss.drop (i + 1)) := by
  have hlt : i < ss.length := (List.getElem?_eq_some_iff.mp hi).1
  have hget : ss[i] = st := by simpa [List.getElem?_eq_getElem hlt] using hi
  have h1 : ss = ss.take i ++ st :: ss.drop (i + 1) := by
    have := List.take_append_drop i ss
    rw [List.drop_eq_getElem_cons hlt, hget] at this
    exact this.symm
  conv_lhs => rw [h1]
  simp [flattenStrips, flattenStripsRuns, flattenRuns, List.append_assoc]

/-- Nonempty runs obey `runs.length ≤ (flattenRuns runs).length`. -/
public theorem runs_length_le_flatten {α γ : Type*} :
    ∀ (l : List (KeyRun α γ)),
      (∀ r ∈ l, r.items ≠ []) → l.length ≤ (flattenRuns l).length
  | [], _ => by simp [flattenRuns]
  | a :: t, hne => by
    have ha := List.length_pos_of_ne_nil (hne a List.mem_cons_self)
    have ht := runs_length_le_flatten t fun u hu ↦ hne u (List.mem_cons_of_mem _ hu)
    simp only [flattenRuns, List.map_cons, List.flatten_cons, List.length_cons,
      List.length_append] at ht ⊢
    omega

/-- In a strictly key-increasing list `l` with `l.getLast? = some last`, every member `u ∈ l`
satisfies `u.1 ≤ last.1`. -/
public theorem pairwise_le_of_getLast {α γ : Type*} [LinearOrder α] :
    ∀ (l : List (α × γ)) (last : α × γ),
      l.Pairwise (fun a b ↦ a.1 < b.1) → l.getLast? = some last →
      ∀ u ∈ l, u.1 ≤ last.1
  | [], _, _, hl, _, _ => by simp at hl
  | [a], last, _, hl, u, hu => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl; simp only [List.mem_singleton] at hu; subst hu; exact le_rfl
  | a :: b :: t', last, hpwl, hl, u, hu => by
    rw [List.getLast?_cons_cons] at hl
    rw [List.pairwise_cons] at hpwl
    rcases List.mem_cons.mp hu with rfl | hut
    · exact le_of_lt (hpwl.1 last (List.mem_of_getLast? hl))
    · exact pairwise_le_of_getLast (b :: t') last hpwl.2 hl u hut

end Papers.arxiv_2603_11898

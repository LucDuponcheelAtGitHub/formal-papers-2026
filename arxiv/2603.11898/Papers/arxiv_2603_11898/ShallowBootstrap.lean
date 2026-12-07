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

public import Papers.arxiv_2603_11898.ShallowBootstrapTree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 2b): `lem:shallow_data_structure` and `col:shallow_datastruct_specific_case`

Formalizes Lemma `lem:shallow_data_structure` (`main.tex:883-892`), the 3D `DominanceDS 1` oracle
instantiation (`main.tex:894-899`), and Corollary `col:shallow_datastruct_specific_case`
(`main.tex:904-907`) unconditionally under standard Lean axioms.

## Main definitions

* `tradeoffOracleS`, `tradeoffOracleQ`, `tradeoffOracleCk`, `tradeoffDom3DOracle`.

## Main results

* `lemma_shallow_data_structure`.
* `lemma_shallow_tradeoff_eps`, `col_shallow_datastruct_specific_case`.
-/

public section

namespace Papers.arxiv_2603_11898

private theorem colorWeight_cons_eq {d φ : ℕ} {α W : Type*} [AddCommMonoid W]
    (x : ColoredPoint d φ α W) (xs : PointSet d φ α W)
    (inQ : (Fin d → α) → Prop) [DecidablePred inQ] (c : Fin φ) :
    colorWeight (x :: xs) inQ c =
      (if inQ x.coord ∧ x.color = c then x.weight else 0) + colorWeight xs inQ c := by
  have h : x :: xs = [x] ++ xs := rfl
  rw [h, colorWeight_append, colorWeight_singleton]

/-! ### Lemma `lem:shallow_data_structure` (`main.tex:883-892`) -/

/-- **Lemma `lem:shallow_data_structure`** (`main.tex:883-892`):
Given a set `P` of `n` colored (weighted) points in `ℝ²` (`φ ≥ 1`), parameter `2 ≤ s ≤ n`, and any
monotone 3D weighted dominance oracle `(S, Q, C_k)`, there exists a `ShallowDom2DDS` (setting
`r = 2 * s * φ`, so `4 * r = 8 * s * φ`) satisfying:
1. **Small-input exact space**: if `n ≤ 8 * s * φ`, `ds.size ≤ S n + 4`.
2. **General space**:
   `ds.size ≤ (Nat.clog s n) * (2 * 10^14 + 1) * (n / (2 * s * φ)) * (S (8 * s * φ) + 10) +`
   `(Nat.clog s n + 2) * 12 * n + (n / (4 * s * φ) + 1) * S (8 * s * φ) + 2`.
   In particular, when `8 * s * φ ≤ S (8 * s * φ)` and `8 * s * φ ≤ n`, this is
   `O(S(8sφ) * n * log_s n / (sφ))`.
3. **Correctness & query time**: for every 2D dominance query `q`, `ds.query q` returns a
   `CorrectReport` for `P` on `q.contains` in at most
   `O(log n + log_s n * (k + log(n / (sφ) + 2) + Q(min n (8sφ))))` steps. -/
public theorem lemma_shallow_data_structure {φ : ℕ} (hφ : 1 ≤ φ)
    (P : PointSet 2 φ ℝ ℕ) (s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ P.length)
    {S Q : ℕ → ℕ} {C_k : ℕ} (hS_mono : Monotone S) (hQ_mono : Monotone Q)
    (oracle : WeightedDom3DOracle LiftCoord φ S Q C_k) :
    let n := P.length
    let r := 2 * s * φ
    ∃ ds : ShallowDom2DDS φ S Q C_k oracle,
      (n ≤ 4 * r → ds.size ≤ S n + 4) ∧
      ds.size ≤
        Nat.clog s n * (2 * 10 ^ 14 + 1) * (n / r) * (S (4 * r) + 10) +
        (Nat.clog s n + 2) * 12 * n +
        (2 * (n / (4 * r)) + 1) * S (4 * r) + 4 ∧
      ∀ q : DominanceQuery 2 ℝ,
        let res := ds.query q
        let k := outputComplexity P q.contains
        CorrectReport P q.contains res.val ∧
        (res.steps : ℝ) ≤
          20 * logBase 2 n +
          2 * logBase s n *
            (3 * (Nat.clog 2 (n / r + 2) : ℝ) + 160 + (Q (min n (4 * r)) : ℝ) +
              ((C_k + 1 : ℕ) : ℝ) * (k : ℝ)) +
          ((Q (min n (4 * r)) : ℝ) + ((C_k + 3 : ℕ) : ℝ) * (k : ℝ) + 12) := by
  let n := P.length
  let r := 2 * s * φ
  have hr_pos : 1 ≤ r := by dsimp only [r]; nlinarith
  have hn2 : 2 ≤ n := le_trans hs hsn
  have hzeroNat : ∀ a b : ℕ, a + b = 0 → a = 0 ∧ b = 0 := fun _ _ h ↦ Nat.add_eq_zero_iff.mp h
  -- Sort `P` by `x`-coordinate and group into maximal `x`-runs.
  let sortedP := (mergeSortTimed (fun p : ColoredPoint 2 φ ℝ ℕ ↦ p.coord 0) P).val
  have hsort := mergeSortTimed_spec (fun p : ColoredPoint 2 φ ℝ ℕ ↦ p.coord 0) P
  let runs := (groupByKey (fun p : ColoredPoint 2 φ ℝ ℕ ↦ p.coord 0) sortedP).val
  obtain ⟨hflat_runs, hpw_runs, hruns_all, _, _⟩ :=
    groupByKey_spec (fun p : ColoredPoint 2 φ ℝ ℕ ↦ p.coord 0) sortedP hsort.2.1
  have hruns_len : (flattenRuns runs).length = n := by
    rw [hflat_runs]; exact hsort.1.length_eq
  have hruns_ne : runs ≠ [] := by
    intro hnil; rw [hnil] at hruns_len; simp at hruns_len; omega
  have hcw_runs : ∀ (q : DominanceQuery 2 ℝ) (c : Fin φ),
      colorWeight (flattenRuns runs) q.contains c = colorWeight P q.contains c := fun q c ↦ by
    rw [hflat_runs]; exact colorWeight_perm hsort.1 q.contains c
  have hk_runs : ∀ q : DominanceQuery 2 ℝ,
      outputComplexity (flattenRuns runs) q.contains = outputComplexity P q.contains := fun q ↦ by
    exact outputComplexity_congr_colorWeight (hcw_runs q)
  have hcorr_runs : ∀ (q : DominanceQuery 2 ℝ) (out : List (Fin φ × ℕ)),
      CorrectReport (flattenRuns runs) q.contains out → CorrectReport P q.contains out := by
    intro q out h
    exact ⟨h.nodup_colors,
      fun c w hm ↦ by rw [← hcw_runs q c]; exact h.sound c w hm,
      fun c hne ↦ by rw [← hcw_runs q c] at hne ⊢; exact h.complete c hne⟩
  -- Choose `depth := if n ≤ 4 * r then 0 else Nat.clog s n` (`n ≤ s ^ depth * (4 * r)`!).
  let depth := if n ≤ 4 * r then 0 else Nat.clog s n
  have hdepth_le : depth ≤ Nat.clog s n := by
    dsimp only [depth]; split_ifs <;> omega
  have hbound : runs.length = 1 ∨ (flattenRuns runs).length ≤ s ^ depth * (4 * r) := by
    right; rw [hruns_len]; dsimp only [depth]
    split_ifs with hle
    · simpa using hle
    · have hpow : n ≤ s ^ Nat.clog s n := Nat.le_pow_clog (by omega) n
      have h4r : 1 ≤ 4 * r := by omega
      exact le_trans hpow (Nat.le_mul_of_pos_right _ h4r)
  obtain ⟨nd, leaves, hnd_sz, hlf_prop, hlf_sum, hnd_q⟩ :=
    exists_shallowNode_spec hφ s hs hS_mono hQ_mono oracle depth runs 0
      hruns_ne hpw_runs hruns_all hbound
  rw [hruns_len] at hnd_sz hlf_sum
  -- Pack `leaves` (with sequential IDs `0..leaves.length - 1`) into buckets of size `≤ 4 * r`.
  let indexedLeaves : List (ℕ × PointSet 2 φ ℝ ℕ) :=
    (List.finRange leaves.length).map fun i ↦ (i.val, leaves[i])
  have hidx_len : indexedLeaves.length = leaves.length := by simp [indexedLeaves]
  have hidx_get : ∀ (k : ℕ) (hk : k < leaves.length),
      indexedLeaves[k]'(by rw [hidx_len]; exact hk) = (k, leaves[k]) := fun k hk ↦ by
    simp [indexedLeaves, List.getElem_finRange]
  have hidx_wt : ∀ x ∈ indexedLeaves, x.2.length ≤ 4 * r := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact (hlf_prop leaves[i] (List.getElem_mem i.isLt)).2.1
  have hidx_sum : (indexedLeaves.map fun x ↦ x.2.length).sum = (leaves.map List.length).sum := by
    have hmap : (indexedLeaves.map fun x ↦ x.2.length) = leaves.map List.length := by
      apply List.ext_getElem (by simp [indexedLeaves])
      intro k hk1 hk2
      simp [indexedLeaves, List.getElem_finRange]
    rw [hmap]
  let bs := packLeaves (4 * r) (fun x : ℕ × PointSet 2 φ ℝ ℕ ↦ x.2.length) indexedLeaves
  obtain ⟨hbs_flat, hbs_bd, hbs_len_bd⟩ :=
    packLeaves_spec (4 * r) (fun x : ℕ × PointSet 2 φ ℝ ℕ ↦ x.2.length) indexedLeaves hidx_wt
  rw [hidx_sum] at hbs_len_bd
  let bucketOfLeaf : Array ℕ := (bucketIndicesAux 0 bs).toArray
  let encodeBucket (b : List (ℕ × PointSet 2 φ ℝ ℕ)) : PointSet 3 φ LiftCoord ℕ :=
    b.flatMap fun e ↦ e.2.map (encodeLeafPoint e.1)
  let buckets : Array oracle.Carrier := (bs.map fun b ↦ oracle.build (encodeBucket b)).toArray
  have hbl_sz : bucketOfLeaf.size = leaves.length := by
    change (bucketIndicesAux 0 bs).length = leaves.length
    rw [bucketIndicesAux_length, hbs_flat, hidx_len]
  have hleaves_le_n : leaves.length ≤ n := by
    have haux : ∀ (ls : List (PointSet 2 φ ℝ ℕ)), (∀ L ∈ ls, 1 ≤ L.length) →
        ls.length ≤ (ls.map List.length).sum := by
      intro ls
      induction ls with
      | nil => intro _; simp
      | cons L tl iht =>
        intro h1
        have hL := h1 L List.mem_cons_self
        have ht := iht fun u hu ↦ h1 u (List.mem_cons_of_mem L hu)
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    exact le_trans (haux leaves fun L hL ↦ (hlf_prop L hL).1) hlf_sum
  have henc_len : ∀ b : List (ℕ × PointSet 2 φ ℝ ℕ),
      (encodeBucket b).length = (b.map fun e ↦ e.2.length).sum := fun b ↦ by
    dsimp only [encodeBucket]
    rw [List.length_flatMap]
    congr 1; apply List.map_congr_left; intro e _; exact List.length_map _
  have hbs_len_le : bs.length ≤ 2 * (n / (4 * r)) + 1 := by
    have h1 : (bs.length / 2) * (4 * r) ≤ n :=
      le_trans (Nat.mul_le_mul_left _ (by omega : 4 * r ≤ 4 * r + 1))
        (le_trans hbs_len_bd hlf_sum)
    have h2 : bs.length / 2 ≤ n / (4 * r) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 4 * r)).mpr h1
    omega
  -- Verify `ValidLeafStore oracle r leaves bucketOfLeaf buckets`!
  have hstore : ValidLeafStore oracle r leaves bucketOfLeaf buckets := by
    intro leafId hId q hright
    have hId_flat : leafId < bs.flatten.length := by rw [hbs_flat, hidx_len]; exact hId
    obtain ⟨j, hj_eq, hj_mem⟩ := bucketIndicesAux_getElem 0 bs leafId hId_flat
    rw [zero_add] at hj_eq
    have hget_flat : bs.flatten[leafId]'hId_flat = (leafId, leaves[leafId]) := by
      have : bs.flatten[leafId]'hId_flat =
          indexedLeaves[leafId]'(by rw [hidx_len]; exact hId) := by
        exact List.getElem_of_eq hbs_flat _
      exact this.trans (hidx_get leafId hId)
    rw [hget_flat] at hj_mem
    have hbOf : bucketOfLeaf[leafId]? = some j.val := by
      rw [Array.getElem?_eq_getElem (by rw [hbl_sz]; exact hId)]
      exact congrArg some hj_eq
    have hbuck : buckets[j.val]? = some (oracle.build (encodeBucket bs[j])) := by
      rw [Array.getElem?_eq_getElem (by simp [buckets, j.isLt])]
      simp [buckets]
    -- `encodeBucket bs[j]` has the same `colorWeight` at `encodeLeafQuery leafId q` as
    -- `leaves[leafId]`, since entries `(id', pts')` in `bs[j]` come from `indexedLeaves`.
    have hnd_ids : (bs[j].map Prod.fst).Nodup := by
      have hnd_all : (bs.flatten.map Prod.fst).Nodup := by
        rw [hbs_flat]
        have hmap : indexedLeaves.map Prod.fst = List.range leaves.length := by
          apply List.ext_getElem (by simp [indexedLeaves])
          intro k hk1 hk2; simp [indexedLeaves, List.getElem_finRange]
        rw [hmap]; exact List.nodup_range
      have hsub : bs[j].Sublist bs.flatten := by
        have hmem_bs : bs[j] ∈ bs := List.getElem_mem j.isLt
        have haux : ∀ (ll : List (List (ℕ × PointSet 2 φ ℝ ℕ))) (b : List (ℕ × PointSet 2 φ ℝ ℕ)),
            b ∈ ll → b.Sublist ll.flatten := by
          intro ll b hb
          induction ll with
          | nil => cases hb
          | cons a tl iht =>
            rcases List.mem_cons.mp hb with rfl | htl
            · exact List.sublist_append_left b tl.flatten
            · exact (iht htl).trans (List.sublist_append_right a tl.flatten)
        exact haux bs bs[j] hmem_bs
      exact hnd_all.sublist (hsub.map Prod.fst)
    have hcw_buck : ∀ c : Fin φ,
        colorWeight (encodeBucket bs[j]) (encodeLeafQuery leafId q).contains c =
          colorWeight leaves[leafId] q.contains c := by
      intro c
      -- Helper: `colorWeight (pts.map (encodeLeafPoint id'))` on `encodeLeafQuery leafId q` is
      -- `colorWeight pts q.contains c` if `id' = leafId` and `0` otherwise.
      have hper_e : ∀ e ∈ bs[j],
          colorWeight (e.2.map (encodeLeafPoint e.1)) (encodeLeafQuery leafId q).contains c =
            if e.1 = leafId then colorWeight leaves[leafId] q.contains c else 0 := by
        intro e he
        have he_flat : e ∈ indexedLeaves := by
          rw [← hbs_flat]; exact List.mem_flatten.mpr ⟨bs[j], List.getElem_mem j.isLt, he⟩
        obtain ⟨i, _, hi_eq⟩ := List.mem_map.mp he_flat
        subst hi_eq
        by_cases heq : i.val = leafId
        · simp only [heq, ↓reduceIte]
          have hpts_eq : leaves[i] = leaves[leafId] := by
            have hfi : i = ⟨leafId, hId⟩ := Fin.ext heq
            simp [hfi]
          rw [hpts_eq]
          clear he he_flat hpts_eq
          induction leaves[leafId] with
          | nil => simp [colorWeight_nil]
          | cons p ps ihp =>
            rw [List.map_cons, colorWeight_cons_eq, colorWeight_cons_eq, ihp]
            congr 1
            have hiff : (encodeLeafQuery leafId q).contains (encodeLeafPoint leafId p).coord ↔
                q.contains p.coord := by
              simpa using encodeLeafPoint_le_iff leafId leafId p q
            have hcol : (encodeLeafPoint leafId p).color = p.color := rfl
            have hwt : (encodeLeafPoint leafId p).weight = p.weight := rfl
            rw [hcol, hwt]
            by_cases hc : p.color = c
            · by_cases hqp : q.contains p.coord
              · have hqp' : (encodeLeafQuery leafId q).contains (encodeLeafPoint leafId p).coord :=
                  hiff.mpr hqp
                simp only [hc, hqp, hqp', and_self, ↓reduceIte]
              · have hqp' : ¬ (encodeLeafQuery leafId q).contains
                    (encodeLeafPoint leafId p).coord := fun h ↦ hqp (hiff.mp h)
                simp only [hc, hqp, hqp', false_and, ↓reduceIte]
            · simp only [hc, and_false, ↓reduceIte]
        · simp only [heq, ↓reduceIte]
          apply colorWeight_eq_zero_of_forall_not
          intro p hp hqp
          obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
          obtain ⟨hq0, hle_id⟩ := (encodeLeafPoint_le_iff leafId i.val p0 q).mp hqp
          have hlt_id : leafId < i.val := lt_of_le_of_ne hle_id (Ne.symm heq)
          have hgt := hright i.val i.isLt hlt_id p0 hp0
          exact not_lt_of_ge (hq0 0) hgt
      -- Sum `colorWeight` over `flatMap` in `encodeBucket bs[j]`:
      have hcw_flatMap : ∀ (l : List (ℕ × PointSet 2 φ ℝ ℕ)),
          (l.map Prod.fst).Nodup →
          (∀ e ∈ l,
            colorWeight (e.2.map (encodeLeafPoint e.1)) (encodeLeafQuery leafId q).contains c =
              if e.1 = leafId then colorWeight leaves[leafId] q.contains c else 0) →
          colorWeight (l.flatMap fun e ↦ e.2.map (encodeLeafPoint e.1))
              (encodeLeafQuery leafId q).contains c =
            if leafId ∈ l.map Prod.fst then colorWeight leaves[leafId] q.contains c else 0 := by
        intro l
        induction l with
        | nil => intro _ _; simp [colorWeight_nil]
        | cons a tl iht =>
          intro hnd hper
          rw [List.map_cons, List.nodup_cons] at hnd
          rw [List.flatMap_cons, colorWeight_append, hper a List.mem_cons_self,
            iht hnd.2 (fun e he ↦ hper e (List.mem_cons_of_mem a he))]
          simp only [List.map_cons, List.mem_cons]
          by_cases ha : a.1 = leafId
          · subst ha; simp [hnd.1]
          · have hne : leafId ≠ a.1 := Ne.symm ha
            simp only [ha, hne, ↓reduceIte, false_or, zero_add]
      rw [hcw_flatMap bs[j] hnd_ids hper_e]
      have hmem_id : leafId ∈ bs[j].map Prod.fst :=
        List.mem_map.mpr ⟨(leafId, leaves[leafId]), hj_mem, rfl⟩
      simp only [hmem_id, ↓reduceIte]
    obtain ⟨hcorr3, hst3⟩ := oracle.query_spec (encodeBucket bs[j]) (encodeLeafQuery leafId q)
    have hk_eq : outputComplexity (encodeBucket bs[j]) (encodeLeafQuery leafId q).contains =
        outputComplexity leaves[leafId] q.contains :=
      outputComplexity_congr_colorWeight hcw_buck
    have hlen_le : (encodeBucket bs[j]).length ≤ 4 * r := by
      rw [henc_len]; exact hbs_bd bs[j] (List.getElem_mem j.isLt)
    refine ⟨j.val, oracle.build (encodeBucket bs[j]), hbOf, hbuck, ?_, ?_⟩
    · exact ⟨hcorr3.nodup_colors,
        fun c w hm ↦ by rw [← hcw_buck c]; exact hcorr3.sound c w hm,
        fun c hne ↦ by rw [← hcw_buck c] at hne ⊢; exact hcorr3.complete c hne⟩
    · rw [hk_eq] at hst3
      exact le_trans hst3 (Nat.add_le_add_right (hQ_mono hlen_le) _)
  -- Compute bucket space bound:
  have hbuckets_sum : (buckets.toList.map oracle.size).sum ≤ bs.length * S (4 * r) := by
    have haux : ∀ (ll : List (List (ℕ × PointSet 2 φ ℝ ℕ))),
        (∀ b ∈ ll, (encodeBucket b).length ≤ 4 * r) →
        ((ll.map fun b ↦ oracle.build (encodeBucket b)).map oracle.size).sum ≤
          ll.length * S (4 * r) := by
      intro ll
      induction ll with
      | nil => intro _; simp
      | cons b tl iht =>
        intro hbd
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := le_trans (oracle.size_le (encodeBucket b)) (hS_mono (hbd b List.mem_cons_self))
        have h2 := iht fun u hu ↦ hbd u (List.mem_cons_of_mem b hu)
        have hmul : (tl.length + 1) * S (4 * r) = S (4 * r) + tl.length * S (4 * r) := by ring
        omega
    simpa [buckets] using haux bs (fun b hb ↦ by rw [henc_len]; exact hbs_bd b hb)
  -- For `n ≤ 4 * r`, package a single 3D oracle on `P.map (encodeLeafPoint 0)` (`size ≤ S n + 4`).
  by_cases hsmall_n : n ≤ 4 * r
  · let P3 := P.map (encodeLeafPoint 0)
    let dsSmall : ShallowDom2DDS φ S Q C_k oracle :=
      ⟨.smallLeaf 0, #[0], #[oracle.build P3]⟩
    have hP3_len : P3.length = n := List.length_map _
    have hsz_small : dsSmall.size ≤ S n + 4 := by
      simp only [dsSmall, ShallowDom2DDS.size_mk, ShallowNode.size_smallLeaf, List.map_singleton,
        List.sum_singleton]
      have hsz0 : (#[0] : Array ℕ).size = 1 := rfl
      rw [hsz0]
      have := oracle.size_le P3; rw [hP3_len] at this; omega
    have hsz_gen : dsSmall.size ≤
        Nat.clog s n * (2 * 10 ^ 14 + 1) * (n / r) * (S (4 * r) + 10) +
        (Nat.clog s n + 2) * 12 * n +
        (2 * (n / (4 * r)) + 1) * S (4 * r) + 4 := by
      have hS_le : S n ≤ S (4 * r) := hS_mono hsmall_n
      have h1 : S (4 * r) ≤ (2 * (n / (4 * r)) + 1) * S (4 * r) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    refine ⟨dsSmall, fun _ ↦ hsz_small, hsz_gen, ?_⟩
    intro q
    obtain ⟨hcorr3, hst3⟩ := oracle.query_spec P3 (encodeLeafQuery 0 q)
    have hcw_p3 : ∀ c : Fin φ,
        colorWeight P3 (encodeLeafQuery 0 q).contains c = colorWeight P q.contains c := fun c ↦ by
      have haux : ∀ L : PointSet 2 φ ℝ ℕ,
          colorWeight (L.map (encodeLeafPoint 0)) (encodeLeafQuery 0 q).contains c =
            colorWeight L q.contains c := by
        intro L
        induction L with
        | nil => simp [colorWeight_nil]
        | cons p ps ihp =>
          rw [List.map_cons, colorWeight_cons_eq, colorWeight_cons_eq, ihp]
          congr 1
          have hiff : (encodeLeafQuery 0 q).contains (encodeLeafPoint 0 p).coord ↔
              q.contains p.coord := by simpa using encodeLeafPoint_le_iff 0 0 p q
          have hcol : (encodeLeafPoint 0 p).color = p.color := rfl
          have hwt : (encodeLeafPoint 0 p).weight = p.weight := rfl
          rw [hcol, hwt]
          by_cases hc : p.color = c
          · by_cases hqp : q.contains p.coord
            · have hqp' : (encodeLeafQuery 0 q).contains (encodeLeafPoint 0 p).coord := hiff.mpr hqp
              simp only [hc, hqp, hqp', and_self, ↓reduceIte]
            · have hqp' : ¬ (encodeLeafQuery 0 q).contains (encodeLeafPoint 0 p).coord :=
                fun h ↦ hqp (hiff.mp h)
              simp only [hc, hqp, hqp', false_and, ↓reduceIte]
          · simp only [hc, and_false, ↓reduceIte]
      exact haux P
    have hk_p3 : outputComplexity P3 (encodeLeafQuery 0 q).contains =
        outputComplexity P q.contains := by
      exact outputComplexity_congr_colorWeight hcw_p3
    have hcorrP :
        CorrectReport P q.contains (oracle.query (oracle.build P3) (encodeLeafQuery 0 q)).val :=
      ⟨hcorr3.nodup_colors,
        fun c w hm ↦ by rw [← hcw_p3 c]; exact hcorr3.sound c w hm,
        fun c hne ↦ by rw [← hcw_p3 c] at hne ⊢; exact hcorr3.complete c hne⟩
    obtain ⟨hv', htot', hadd_st⟩ := ColorAcc.addList_spec hzeroNat (ColorAcc.valid_empty φ ℕ)
      (oracle.query (oracle.build P3) (encodeLeafQuery 0 q)).val
    have htot_eq : ∀ c, ((ColorAcc.empty φ ℕ).addList
        (oracle.query (oracle.build P3) (encodeLeafQuery 0 q)).val).val.totals c =
        colorWeight P q.contains c := fun c ↦ by
      rw [htot' c, hcorrP.sum_filter_eq c]; simp
    obtain ⟨hrep_corr, hrep_st⟩ := ColorAcc.report_correct hv' htot_eq
    have hmin_eq : min n (4 * r) = n := min_eq_left hsmall_n
    rw [hP3_len, hk_p3] at hst3
    have hdsQ := ShallowDom2DDS.query_singleton_smallLeaf (oracle.build P3) q
    refine ⟨by simpa [dsSmall, hdsQ] using hrep_corr, ?_⟩
    have hst_nat : (dsSmall.query q).steps ≤
        Q (min n (4 * r)) + (C_k + 3) * outputComplexity P q.contains + 12 := by
      rw [hmin_eq]
      dsimp only [dsSmall]
      rw [hdsQ]
      have hlen := hcorrP.length_eq
      change ((oracle.query (oracle.build P3) (encodeLeafQuery 0 q)).steps +
          ((ColorAcc.empty φ ℕ).addList
            (oracle.query (oracle.build P3) (encodeLeafQuery 0 q)).val).steps + 1) +
        (((ColorAcc.empty φ ℕ).addList
            (oracle.query (oracle.build P3) (encodeLeafQuery 0 q)).val).val.report).steps ≤ _
      rw [hadd_st, hlen, hrep_st]
      have hmul : C_k * outputComplexity P q.contains + outputComplexity P q.contains +
          outputComplexity P q.contains ≤ (C_k + 3) * outputComplexity P q.contains := by
        have : (C_k + 3) * outputComplexity P q.contains =
            C_k * outputComplexity P q.contains + 3 * outputComplexity P q.contains := by ring
        omega
      omega
    have hlog2_nn : 0 ≤ logBase 2 n :=
      le_trans (by norm_num) (nat_clog_le_two_mul_logBase (le_refl 2) hn2).1
    have hlogs_nn : 0 ≤ logBase s n :=
      le_trans (by norm_num) (nat_clog_le_two_mul_logBase hs hsn).1
    have hst_R : ((dsSmall.query q).steps : ℝ) ≤
        (Q (min n (4 * r)) : ℝ) +
          ((C_k + 3 : ℕ) : ℝ) * (outputComplexity P q.contains : ℝ) + 12 := by
      exact_mod_cast hst_nat
    have hpos_extra : 0 ≤ 20 * logBase 2 n +
        2 * logBase s n * (3 * (Nat.clog 2 (n / r + 2) : ℝ) + 160 + (Q (min n (4 * r)) : ℝ) +
          ((C_k + 1 : ℕ) : ℝ) * (outputComplexity P q.contains : ℝ)) := by positivity
    linarith
  · -- Large case `4 * r < n`: return `⟨nd, bucketOfLeaf, buckets⟩`!
    have hmin_eq : min n (4 * r) = 4 * r := min_eq_right (le_of_not_ge hsmall_n)
    let ds : ShallowDom2DDS φ S Q C_k oracle := ⟨nd, bucketOfLeaf, buckets⟩
    refine ⟨ds, fun h ↦ absurd h hsmall_n, ?_, ?_⟩
    · simp only [ds, ShallowDom2DDS.size_mk]
      have h1 : depth * (2 * 10 ^ 14 + 1) * (n / r) * (S (4 * r) + 10) ≤
          Nat.clog s n * (2 * 10 ^ 14 + 1) * (n / r) * (S (4 * r) + 10) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdepth_le))
      have h2 : (depth + 1) * 10 * n + n ≤ (Nat.clog s n + 2) * 12 * n := by
        have ha : (depth + 1) * 10 * n ≤ (Nat.clog s n + 1) * 10 * n :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        have hb : (Nat.clog s n + 2) * 12 * n =
            (Nat.clog s n + 1) * 10 * n + (Nat.clog s n + 1) * 2 * n + 12 * n := by ring
        omega
      have h3 : bs.length * S (4 * r) ≤ (2 * (n / (4 * r)) + 1) * S (4 * r) :=
        Nat.mul_le_mul_right _ hbs_len_le
      dsimp only [n, r] at h1 h2 h3 hnd_sz hbl_sz hleaves_le_n hbuckets_sum ⊢
      omega
    · intro q
      obtain ⟨hv_w, htot_w, hst_w⟩ := hnd_q leaves bucketOfLeaf buckets hstore (by omega)
        (fun i ↦ by simp) q (fun id' hId' hge ↦ by omega) (ColorAcc.empty φ ℕ)
        (ColorAcc.valid_empty φ ℕ)
      have htot_eq : ∀ c : Fin φ,
          (nd.queryNode bucketOfLeaf buckets q none (ColorAcc.empty φ ℕ)).val.totals c =
            colorWeight P q.contains c := fun c ↦ by
        rw [htot_w c, hcw_runs q c]; simp
      obtain ⟨hrep_corr, hrep_st⟩ := ColorAcc.report_correct hv_w htot_eq
      refine ⟨hrep_corr, ?_⟩
      rw [hk_runs q, hruns_len] at hst_w
      have hst_nat : (ds.query q).steps ≤
          Nat.clog s n * Nat.clog 2 (2 * s) +
          Nat.clog s n * (3 * Nat.clog 2 (n / r + 2) + 158 + Q (4 * r) +
            (C_k + 1) * outputComplexity P q.contains) +
          Nat.clog 2 (2 * n + 1) + Q (4 * r) + (C_k + 3) * outputComplexity P q.contains + 6 := by
        have hstep_def : (ds.query q).steps =
            (nd.queryNode bucketOfLeaf buckets q none (ColorAcc.empty φ ℕ)).steps +
            (nd.queryNode bucketOfLeaf buckets q none (ColorAcc.empty φ ℕ)).val.report.steps := rfl
        rw [hstep_def, hrep_st]
        have hd_mul : depth * (Nat.clog 2 (2 * s) + 3 * Nat.clog 2 (n / r + 2) + 158 +
              Q (4 * r) + (C_k + 1) * outputComplexity P q.contains) ≤
            Nat.clog s n * Nat.clog 2 (2 * s) +
            Nat.clog s n * (3 * Nat.clog 2 (n / r + 2) + 158 + Q (4 * r) +
              (C_k + 1) * outputComplexity P q.contains) := by
          have h1 := Nat.mul_le_mul_right (Nat.clog 2 (2 * s) + 3 * Nat.clog 2 (n / r + 2) + 158 +
            Q (4 * r) + (C_k + 1) * outputComplexity P q.contains) hdepth_le
          have h2 : Nat.clog s n * (Nat.clog 2 (2 * s) + 3 * Nat.clog 2 (n / r + 2) + 158 +
              Q (4 * r) + (C_k + 1) * outputComplexity P q.contains) =
            Nat.clog s n * Nat.clog 2 (2 * s) +
            Nat.clog s n * (3 * Nat.clog 2 (n / r + 2) + 158 + Q (4 * r) +
              (C_k + 1) * outputComplexity P q.contains) := by ring
          omega
        have hk_add : (C_k + 2) * outputComplexity P q.contains + outputComplexity P q.contains =
            (C_k + 3) * outputComplexity P q.contains := by ring
        dsimp only [r] at hd_mul ⊢
        omega
      -- Convert natural-number step bound to real bound using `clog_mul_clog_le_four_logBase_two`!
      obtain ⟨hlog_s_ge1, hclog_s_le⟩ := nat_clog_le_two_mul_logBase hs hsn
      obtain ⟨hlog_2_ge1, hclog_2_le⟩ := nat_clog_le_two_mul_logBase (le_refl 2) hn2
      have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
      rw [hcast2] at hlog_2_ge1 hclog_2_le
      have hprod := clog_mul_clog_le_four_logBase_two hs hsn
      have hclog_2s : Nat.clog 2 (2 * s) ≤ Nat.clog 2 s + 1 := by
        have hpow : 2 * s ≤ 2 ^ (Nat.clog 2 s + 1) := by
          rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (b := 2) (by decide) s)
        exact (Nat.clog_le_iff_le_pow (by decide)).mpr hpow
      have hclog_2n1 : Nat.clog 2 (2 * n + 1) ≤ Nat.clog 2 n + 2 := by
        have hpow : 2 * n + 1 ≤ 2 ^ (Nat.clog 2 n + 2) := by
          have hp := Nat.le_pow_clog (b := 2) (by decide) n
          rw [pow_add]; norm_num; omega
        exact (Nat.clog_le_iff_le_pow (by decide)).mpr hpow
      have hst_R : ((ds.query q).steps : ℝ) ≤
          (Nat.clog s n : ℝ) * ((Nat.clog 2 s : ℝ) + 1) +
          (Nat.clog s n : ℝ) * (3 * (Nat.clog 2 (n / r + 2) : ℝ) + 158 + (Q (4 * r) : ℝ) +
            ((C_k + 1 : ℕ) : ℝ) * (outputComplexity P q.contains : ℝ)) +
          ((Nat.clog 2 n : ℝ) + 2) + (Q (4 * r) : ℝ) +
            ((C_k + 3 : ℕ) : ℝ) * (outputComplexity P q.contains : ℝ) + 6 := by
        have hnat2 : (ds.query q).steps ≤
            Nat.clog s n * (Nat.clog 2 s + 1) +
            Nat.clog s n * (3 * Nat.clog 2 (n / r + 2) + 158 + Q (4 * r) +
              (C_k + 1) * outputComplexity P q.contains) +
            (Nat.clog 2 n + 2) + Q (4 * r) +
              (C_k + 3) * outputComplexity P q.contains + 6 := by
          have h1 := Nat.mul_le_mul_left (Nat.clog s n) hclog_2s
          omega
        exact_mod_cast hnat2
      have hterm1 : (Nat.clog s n : ℝ) * ((Nat.clog 2 s : ℝ) + 1) ≤
          4 * logBase 2 n + 2 * logBase s n := by
        have h1 : (Nat.clog s n : ℝ) * (Nat.clog 2 s : ℝ) ≤ 4 * logBase 2 n := by
          exact_mod_cast hprod
        nlinarith
      have hterm2 : (Nat.clog s n : ℝ) *
            (3 * (Nat.clog 2 (n / r + 2) : ℝ) + 158 + (Q (4 * r) : ℝ) +
              ((C_k + 1 : ℕ) : ℝ) * (outputComplexity P q.contains : ℝ)) ≤
          2 * logBase s n *
            (3 * (Nat.clog 2 (n / r + 2) : ℝ) + 158 + (Q (4 * r) : ℝ) +
              ((C_k + 1 : ℕ) : ℝ) * (outputComplexity P q.contains : ℝ)) :=
        mul_le_mul_of_nonneg_right hclog_s_le (by positivity)
      rw [hmin_eq]
      linarith

/-! ### 3D Tradeoff Oracle Instantiation and Corollary `col:shallow_datastruct_specific_case` -/

/-- Branching factor `s_3(m) = max 2 ⌈m^{min ε 1 / 4}⌉₊` used in the 3D tradeoff oracle for a
given `ε > 0`. -/
private noncomputable def oracleBranch (ε : ℝ) (m : ℕ) : ℕ :=
  max 2 ⌈(m : ℝ) ^ (min ε 1 / 4)⌉₊

/-- Constant depth cap `K_ε = ⌈4 / min ε 1⌉₊` bounding `Nat.clog (oracleBranch ε m) m` uniformly
for all `m : ℕ`. -/
private noncomputable def oracleDepthCap (ε : ℝ) : ℕ :=
  ⌈4 / min ε 1⌉₊

private lemma oracleBranch_mono {ε : ℝ} (hε0 : 0 < ε) : Monotone (oracleBranch ε) := by
  have hε'0 : 0 < min ε 1 := lt_min hε0 zero_lt_one
  intro a b hab
  dsimp only [oracleBranch]
  apply max_le_max_left
  apply Nat.ceil_mono
  exact Real.rpow_le_rpow (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) (by linarith)

private lemma oracleBranch_le_add_two {ε : ℝ} (hε0 : 0 < ε) (m : ℕ) :
    oracleBranch ε m ≤ m + 2 := by
  have hε'0 : 0 < min ε 1 := lt_min hε0 zero_lt_one
  have hε'1 : min ε 1 ≤ 1 := min_le_right ε 1
  dsimp only [oracleBranch]
  apply max_le (by omega)
  by_cases hm : m = 0
  · subst hm
    have h0 : ((0 : ℕ) : ℝ) ^ (min ε 1 / 4) = 0 := by
      simp [Real.zero_rpow (by linarith : min ε 1 / 4 ≠ 0)]
    rw [h0]; simp
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm)
    have hle : (m : ℝ) ^ (min ε 1 / 4) ≤ (m : ℝ) := by
      calc (m : ℝ) ^ (min ε 1 / 4) ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
        _ = (m : ℝ) := Real.rpow_one _
    have hceil : ⌈(m : ℝ) ^ (min ε 1 / 4)⌉₊ ≤ m := Nat.ceil_le.mpr hle
    omega

private lemma clog_oracleBranch_le {ε : ℝ} (hε0 : 0 < ε) (m : ℕ) :
    Nat.clog (oracleBranch ε m) m ≤ oracleDepthCap ε := by
  have hε'0 : 0 < min ε 1 := lt_min hε0 zero_lt_one
  have hs2 : 2 ≤ oracleBranch ε m := le_max_left _ _
  by_cases hm : m ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl <;> simp
  · push Not at hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hpowR : (m : ℝ) ≤ ((oracleBranch ε m : ℕ) : ℝ) ^ oracleDepthCap ε := by
      have hbase : (m : ℝ) ^ (min ε 1 / 4) ≤ (oracleBranch ε m : ℝ) := by
        have h1 : (m : ℝ) ^ (min ε 1 / 4) ≤ (⌈(m : ℝ) ^ (min ε 1 / 4)⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈(m : ℝ) ^ (min ε 1 / 4)⌉₊ : ℝ) ≤ (oracleBranch ε m : ℝ) :=
          Nat.cast_le.mpr (le_max_right _ _)
        exact le_trans h1 h2
      have hexp : (1 : ℝ) ≤ (min ε 1 / 4) * (oracleDepthCap ε : ℝ) := by
        have hK : 4 / min ε 1 ≤ (oracleDepthCap ε : ℝ) := Nat.le_ceil _
        have hmul := mul_le_mul_of_nonneg_left hK (show 0 ≤ min ε 1 / 4 by linarith)
        have hEq : (min ε 1 / 4) * (4 / min ε 1) = 1 := by field_simp
        linarith
      calc (m : ℝ)
          = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (m : ℝ) ^ ((min ε 1 / 4) * (oracleDepthCap ε : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hm1 hexp
        _ = ((m : ℝ) ^ (min ε 1 / 4)) ^ (oracleDepthCap ε : ℝ) :=
            Real.rpow_mul (by linarith) _ _
        _ = ((m : ℝ) ^ (min ε 1 / 4)) ^ oracleDepthCap ε := Real.rpow_natCast _ _
        _ ≤ (oracleBranch ε m : ℝ) ^ oracleDepthCap ε :=
            pow_le_pow_left₀ (by positivity) hbase _
    have hpowN : m ≤ (oracleBranch ε m) ^ oracleDepthCap ε := by
      exact_mod_cast hpowR
    exact (Nat.clog_le_iff_le_pow (by omega : 1 < oracleBranch ε m)).mpr hpowN

/-- Monotone space bound `S_ε(m)` for the 3D `DominanceDS 1` oracle at parameter `ε > 0`. -/
public noncomputable def tradeoffOracleS (ε : ℝ) (m : ℕ) : ℕ :=
  216 * (oracleDepthCap ε + 1) ^ 2 * (oracleBranch ε m) ^ 2 * max 1 m

/-- Monotone additive query bound `Q_ε(m)` for the 3D `DominanceDS 1` oracle. -/
public noncomputable def tradeoffOracleQ (ε : ℝ) (m : ℕ) : ℕ :=
  let K := oracleDepthCap ε
  (K + 1) * (Nat.clog 2 (4 * (K + 1) * (m + 2) * max 1 m + 1) + 5 * (K + 1) +
    K * (2 * (Nat.clog 2 (m + 2) + 1)) + 2 + Nat.clog 2 (m + 2) + 3) + 1

/-- Constant per-color query slope `C_k(ε)` for the 3D `DominanceDS 1` oracle. -/
public noncomputable def tradeoffOracleCk (ε : ℝ) : ℕ :=
  let K := oracleDepthCap ε
  (K + 1) * (2 * (K + 1) + 2) + 1

private lemma tradeoffOracleS_mono {ε : ℝ} (hε0 : 0 < ε) : Monotone (tradeoffOracleS ε) := by
  intro a b hab
  dsimp only [tradeoffOracleS]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (oracleBranch_mono hε0 hab) 2))
    (max_le_max_left 1 hab)

private lemma tradeoffOracleQ_mono (ε : ℝ) : Monotone (tradeoffOracleQ ε) := by
  intro a b hab
  dsimp only [tradeoffOracleQ]
  have h1 : Nat.clog 2 (4 * (oracleDepthCap ε + 1) * (a + 2) * max 1 a + 1) ≤
      Nat.clog 2 (4 * (oracleDepthCap ε + 1) * (b + 2) * max 1 b + 1) := by
    apply Nat.clog_mono_right
    have hm1 : (a + 2) * max 1 a ≤ (b + 2) * max 1 b :=
      Nat.mul_le_mul (by omega) (max_le_max_left 1 hab)
    have hm2 := Nat.mul_le_mul_left (4 * (oracleDepthCap ε + 1)) hm1
    have hEq1 : 4 * (oracleDepthCap ε + 1) * ((a + 2) * max 1 a) =
        4 * (oracleDepthCap ε + 1) * (a + 2) * max 1 a := by ring
    have hEq2 : 4 * (oracleDepthCap ε + 1) * ((b + 2) * max 1 b) =
        4 * (oracleDepthCap ε + 1) * (b + 2) * max 1 b := by ring
    omega
  have h2 : Nat.clog 2 (a + 2) ≤ Nat.clog 2 (b + 2) := Nat.clog_mono_right 2 (by omega)
  have h3 := Nat.mul_le_mul_left (oracleDepthCap ε) (show 2 * (Nat.clog 2 (a + 2) + 1) ≤
      2 * (Nat.clog 2 (b + 2) + 1) by omega)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1

/-- 3D weighted dominance oracle instantiated from `DominanceDS 1` (`TradeoffStructure.lean`) with
`s_3 = max 2 ⌈m^{min ε 1 / 4}⌉₊`, giving `O_ε(m^{1 + min ε 1 / 2})` space and `O_ε(log m + k)`
query time (`main.tex:894-897`). -/
public noncomputable def tradeoffDom3DOracle (φ : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    WeightedDom3DOracle LiftCoord φ (tradeoffOracleS ε) (tradeoffOracleQ ε) (tradeoffOracleCk ε)
    where
  Carrier := DominanceDS 1 φ LiftCoord ℕ
  build P := (DominanceDS.buildTimed 1 (oracleBranch ε P.length) P).val
  size ds := ds.size
  query ds q := ds.query q
  size_le P := by
    set s3 := oracleBranch ε P.length
    have hs3 : 2 ≤ s3 := le_max_left _ _
    obtain ⟨hsz, _, _⟩ :=
      DominanceDS.buildTimed_spec 1 (fun _ _ h ↦ Nat.add_eq_zero_iff.mp h) s3 hs3 P.length P le_rfl
    have hclog : Nat.clog s3 P.length ≤ oracleDepthCap ε := clog_oracleBranch_le hε0 P.length
    have hpow : (s3 * (Nat.clog s3 P.length + 1)) ^ 2 ≤
        (oracleDepthCap ε + 1) ^ 2 * s3 ^ 2 := by
      have h1 : s3 * (Nat.clog s3 P.length + 1) ≤ (oracleDepthCap ε + 1) * s3 := by
        rw [mul_comm (oracleDepthCap ε + 1) s3]
        exact Nat.mul_le_mul_left s3 (by omega)
      calc (s3 * (Nat.clog s3 P.length + 1)) ^ 2
          ≤ ((oracleDepthCap ε + 1) * s3) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = (oracleDepthCap ε + 1) ^ 2 * s3 ^ 2 := mul_pow _ _ 2
    have hmul := Nat.mul_le_mul_right (max 1 P.length) (Nat.mul_le_mul_left 216 hpow)
    have hE : 36 * 6 ^ 1 * (s3 * (Nat.clog s3 P.length + 1)) ^ 2 * max 1 P.length =
        216 * (s3 * (Nat.clog s3 P.length + 1)) ^ 2 * max 1 P.length := by ring
    have hE2 : 216 * ((oracleDepthCap ε + 1) ^ 2 * s3 ^ 2) * max 1 P.length =
        tradeoffOracleS ε P.length := by dsimp only [tradeoffOracleS, s3]; ring
    have hsz' : (DominanceDS.buildTimed 1 s3 P).val.size ≤
        36 * 6 ^ 1 * (s3 * (Nat.clog s3 P.length + 1)) ^ 2 * max 1 P.length := by
      by_cases h0 : P.length = 0
      · simpa [h0] using hsz
      · have hmax : max 1 P.length = P.length := max_eq_right (by omega)
        simpa [hmax] using hsz
    omega
  query_spec P q := by
    set s3 := oracleBranch ε P.length
    have hs3 : 2 ≤ s3 := le_max_left _ _
    obtain ⟨_, _, hq⟩ :=
      DominanceDS.buildTimed_spec 1 (fun _ _ h ↦ Nat.add_eq_zero_iff.mp h) s3 hs3 P.length P le_rfl
    obtain ⟨hcorr, hst⟩ := hq q
    have hclog : Nat.clog s3 P.length ≤ oracleDepthCap ε := clog_oracleBranch_le hε0 P.length
    have hclog_m : Nat.clog s3 (max 1 P.length) ≤ oracleDepthCap ε := by
      by_cases h0 : P.length = 0
      · rw [h0]; simp
      · rwa [max_eq_right (Nat.pos_of_ne_zero h0)]
    have hs3_le : s3 ≤ P.length + 2 := oracleBranch_le_add_two hε0 P.length
    have hq1_le : domQ1 s3 P.length 1 ≤ tradeoffOracleCk ε := by
      rw [domQ1_one]; simp only [tradeoffOracleCk]
      exact Nat.add_le_add_right
        (Nat.mul_le_mul (by omega) (by omega)) 1
    have hq0_le : domQ0 s3 P.length 1 ≤ tradeoffOracleQ ε P.length := by
      rw [domQ0_one]; simp only [tradeoffOracleQ]
      have hclog2s : Nat.clog 2 s3 ≤ Nat.clog 2 (P.length + 2) := Nat.clog_mono_right 2 hs3_le
      have hinner_clog :
          Nat.clog 2 (4 * (Nat.clog s3 (max 1 P.length) + 1) * s3 * P.length + 1) ≤
          Nat.clog 2 (4 * (oracleDepthCap ε + 1) * (P.length + 2) * max 1 P.length + 1) := by
        apply Nat.clog_mono_right
        have h1 : (Nat.clog s3 (max 1 P.length) + 1) * s3 ≤
            (oracleDepthCap ε + 1) * (P.length + 2) :=
          Nat.mul_le_mul (by omega) hs3_le
        have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) (le_max_right 1 P.length)
        have hE1 : 4 * ((Nat.clog s3 (max 1 P.length) + 1) * s3) * P.length =
            4 * (Nat.clog s3 (max 1 P.length) + 1) * s3 * P.length := by ring
        have hE2 : 4 * ((oracleDepthCap ε + 1) * (P.length + 2)) * max 1 P.length =
            4 * (oracleDepthCap ε + 1) * (P.length + 2) * max 1 P.length := by ring
        omega
      have hprod : Nat.clog s3 (max 1 P.length) * (2 * (Nat.clog 2 s3 + 1)) ≤
          oracleDepthCap ε * (2 * (Nat.clog 2 (P.length + 2) + 1)) :=
        Nat.mul_le_mul hclog_m (by omega)
      exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1
    refine ⟨hcorr, ?_⟩
    have hmul := Nat.mul_le_mul_right (outputComplexity P q.contains) hq1_le
    omega

private lemma tradeoffOracleS_real_le {ε : ℝ} (hε0 : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    (tradeoffOracleS ε m : ℝ) ≤
      (1944 * ((oracleDepthCap ε + 1 : ℕ) : ℝ) ^ 2) * (m : ℝ) ^ (1 + min ε 1) := by
  have hε'0 : 0 < min ε 1 := lt_min hε0 zero_lt_one
  have hmR : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hmax : max 1 m = m := max_eq_right hm
  have hbr : (oracleBranch ε m : ℝ) ≤ 3 * (m : ℝ) ^ (min ε 1 / 4) := by
    have hpow_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (min ε 1 / 4) := Real.one_le_rpow hmR (by linarith)
    dsimp only [oracleBranch]
    push_cast
    apply max_le (by linarith)
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ (m : ℝ) ^ (min ε 1 / 4) by positivity)
    linarith
  have hbr2 : ((oracleBranch ε m : ℝ)) ^ 2 ≤ 9 * (m : ℝ) ^ (min ε 1 / 2) := by
    calc (oracleBranch ε m : ℝ) ^ 2
        ≤ (3 * (m : ℝ) ^ (min ε 1 / 4)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbr 2
      _ = 9 * ((m : ℝ) ^ (min ε 1 / 4)) ^ (2 : ℕ) := by ring
      _ = 9 * (m : ℝ) ^ (min ε 1 / 4 * (2 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hm_pos)]; norm_num
      _ = 9 * (m : ℝ) ^ (min ε 1 / 2) := by congr 2; ring
  have hpow_le : (m : ℝ) ^ (min ε 1 / 2) * (m : ℝ) ≤ (m : ℝ) ^ (1 + min ε 1) := by
    calc (m : ℝ) ^ (min ε 1 / 2) * (m : ℝ)
        = (m : ℝ) ^ (min ε 1 / 2) * (m : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (m : ℝ) ^ (min ε 1 / 2 + 1) := (Real.rpow_add hm_pos _ _).symm
      _ ≤ (m : ℝ) ^ (1 + min ε 1) := Real.rpow_le_rpow_of_exponent_le hmR (by linarith)
  have hcast : (tradeoffOracleS ε m : ℝ) =
      216 * ((oracleDepthCap ε + 1 : ℕ) : ℝ) ^ 2 * (oracleBranch ε m : ℝ) ^ 2 * (m : ℝ) := by
    simp only [tradeoffOracleS, hmax]; push_cast; ring
  rw [hcast]
  calc 216 * ((oracleDepthCap ε + 1 : ℕ) : ℝ) ^ 2 * (oracleBranch ε m : ℝ) ^ 2 * (m : ℝ)
      ≤ 216 * ((oracleDepthCap ε + 1 : ℕ) : ℝ) ^ 2 * (9 * (m : ℝ) ^ (min ε 1 / 2)) * (m : ℝ) := by
        have hnn : 0 ≤ 216 * ((oracleDepthCap ε + 1 : ℕ) : ℝ) ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr2 hnn) (le_of_lt hm_pos)
    _ = 1944 * ((oracleDepthCap ε + 1 : ℕ) : ℝ) ^ 2 * ((m : ℝ) ^ (min ε 1 / 2) * (m : ℝ)) := by ring
    _ ≤ 1944 * ((oracleDepthCap ε + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ (1 + min ε 1) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)

private lemma tradeoffOracleQ_real_le {ε : ℝ} {m : ℕ} (hm : 2 ≤ m) :
    (tradeoffOracleQ ε m : ℝ) ≤
      (((oracleDepthCap ε + 1) * (13 * oracleDepthCap ε + 20) +
        (oracleDepthCap ε + 1) * Nat.clog 2 (4 * (oracleDepthCap ε + 1)) + 1 : ℕ) : ℝ) *
        logBase 2 m := by
  have hm_max : max 1 m = m := max_eq_right (by omega)
  obtain ⟨hlog2_ge1, hclog2_le⟩ := nat_clog_le_two_mul_logBase (le_refl 2) hm
  have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [hcast2] at hlog2_ge1 hclog2_le
  set K := oracleDepthCap ε
  have hclog_m2 : Nat.clog 2 (m + 2) ≤ Nat.clog 2 m + 1 := by
    have hpow : m + 2 ≤ 2 ^ (Nat.clog 2 m + 1) := by
      have hp := Nat.le_pow_clog (b := 2) (by decide) m
      rw [pow_succ']; omega
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr hpow
  have hclog_big : Nat.clog 2 (4 * (K + 1) * (m + 2) * m + 1) ≤
      Nat.clog 2 (4 * (K + 1)) + 2 * Nat.clog 2 m + 3 := by
    have hpow : 4 * (K + 1) * (m + 2) * m + 1 ≤
        2 ^ (Nat.clog 2 (4 * (K + 1)) + 2 * Nat.clog 2 m + 3) := by
      have hp1 := Nat.le_pow_clog (b := 2) (by decide) (4 * (K + 1))
      have hp2 := Nat.le_pow_clog (b := 2) (by decide) m
      have h1 : 4 * (K + 1) * (m + 2) * m + 1 ≤ 4 * (K + 1) * (4 * (m * m)) := by
        have ha : (m + 2) * m ≤ 2 * (m * m) := by nlinarith
        have hb := Nat.mul_le_mul_left (4 * (K + 1)) ha
        have hc : 1 ≤ 4 * (K + 1) * (2 * (m * m)) := by nlinarith
        have hd : 4 * (K + 1) * (2 * (m * m)) + 4 * (K + 1) * (2 * (m * m)) =
            4 * (K + 1) * (4 * (m * m)) := by ring
        have he : 4 * (K + 1) * (m + 2) * m = 4 * (K + 1) * ((m + 2) * m) := by ring
        omega
      have h2 : 4 * (K + 1) * (4 * (m * m)) ≤
          2 ^ Nat.clog 2 (4 * (K + 1)) * (4 * (2 ^ Nat.clog 2 m * 2 ^ Nat.clog 2 m)) :=
        Nat.mul_le_mul hp1 (Nat.mul_le_mul_left 4 (Nat.mul_le_mul hp2 hp2))
      have h3 : 2 ^ (Nat.clog 2 (4 * (K + 1)) + 2 * Nat.clog 2 m + 3) =
          2 ^ Nat.clog 2 (4 * (K + 1)) * (8 * (2 ^ Nat.clog 2 m * 2 ^ Nat.clog 2 m)) := by
        rw [pow_add, pow_add, two_mul, pow_add]; norm_num; ring
      have h4 : 2 ^ Nat.clog 2 (4 * (K + 1)) * (4 * (2 ^ Nat.clog 2 m * 2 ^ Nat.clog 2 m)) ≤
          2 ^ Nat.clog 2 (4 * (K + 1)) * (8 * (2 ^ Nat.clog 2 m * 2 ^ Nat.clog 2 m)) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr hpow
  have hQ_nat : tradeoffOracleQ ε m ≤
      ((K + 1) * (9 * K + 14) + (K + 1) * Nat.clog 2 (4 * (K + 1)) + 1) +
      ((K + 1) * (2 * K + 3)) * Nat.clog 2 m := by
    simp only [tradeoffOracleQ, hm_max]
    have hinner : Nat.clog 2 (4 * (K + 1) * (m + 2) * m + 1) + 5 * (K + 1) +
        K * (2 * (Nat.clog 2 (m + 2) + 1)) + 2 + Nat.clog 2 (m + 2) + 3 ≤
        (9 * K + 14 + Nat.clog 2 (4 * (K + 1))) + (2 * K + 3) * Nat.clog 2 m := by
      have hprod := Nat.mul_le_mul_left K (show 2 * (Nat.clog 2 (m + 2) + 1) ≤
          2 * Nat.clog 2 m + 4 by omega)
      have hE : K * (2 * Nat.clog 2 m + 4) = 2 * K * Nat.clog 2 m + 4 * K := by ring
      have hE2 : (2 * K + 3) * Nat.clog 2 m = 2 * K * Nat.clog 2 m + 3 * Nat.clog 2 m := by ring
      dsimp only [K] at hclog_big hprod hE hE2 ⊢
      omega
    have hmul := Nat.mul_le_mul_left (K + 1) hinner
    have hE3 : (K + 1) * ((9 * K + 14 + Nat.clog 2 (4 * (K + 1))) + (2 * K + 3) * Nat.clog 2 m) =
        (K + 1) * (9 * K + 14) + (K + 1) * Nat.clog 2 (4 * (K + 1)) +
        ((K + 1) * (2 * K + 3)) * Nat.clog 2 m := by ring
    dsimp only [K] at hmul hE3 ⊢
    omega
  have hQ_R : (tradeoffOracleQ ε m : ℝ) ≤
      (((K + 1) * (9 * K + 14) + (K + 1) * Nat.clog 2 (4 * (K + 1)) + 1 : ℕ) : ℝ) +
      (((K + 1) * (2 * K + 3) : ℕ) : ℝ) * (Nat.clog 2 m : ℝ) := by
    exact_mod_cast hQ_nat
  have h1 : (((K + 1) * (9 * K + 14) + (K + 1) * Nat.clog 2 (4 * (K + 1)) + 1 : ℕ) : ℝ) ≤
      (((K + 1) * (9 * K + 14) + (K + 1) * Nat.clog 2 (4 * (K + 1)) + 1 : ℕ) : ℝ) *
        logBase 2 m := le_mul_of_one_le_right (Nat.cast_nonneg _) hlog2_ge1
  have h2 : (((K + 1) * (2 * K + 3) : ℕ) : ℝ) * (Nat.clog 2 m : ℝ) ≤
      (((K + 1) * (2 * K + 3) : ℕ) : ℝ) * (2 * logBase 2 m) :=
    mul_le_mul_of_nonneg_left hclog2_le (Nat.cast_nonneg _)
  have hcoef :
      (((K + 1) * (9 * K + 14) + (K + 1) * Nat.clog 2 (4 * (K + 1)) + 1 : ℕ) : ℝ) +
      2 * (((K + 1) * (2 * K + 3) : ℕ) : ℝ) ≤
      (((K + 1) * (13 * K + 20) + (K + 1) * Nat.clog 2 (4 * (K + 1)) + 1 : ℕ) : ℝ) := by
    push_cast; nlinarith
  nlinarith

private lemma shallow_tradeoff_eps_size {ε : ℝ} (hε0 : 0 < ε)
    {φ n s sz : ℕ} (hφ : 1 ≤ φ) (hs : 2 ≤ s) (hsn : s ≤ n)
    (hds_small : n ≤ 4 * (2 * s * φ) → sz ≤ tradeoffOracleS ε n + 4)
    (hds_gen : sz ≤
      Nat.clog s n * (2 * 10 ^ 14 + 1) * (n / (2 * s * φ)) *
        (tradeoffOracleS ε (4 * (2 * s * φ)) + 10) +
      (Nat.clog s n + 2) * 12 * n +
      (2 * (n / (4 * (2 * s * φ))) + 1) * tradeoffOracleS ε (4 * (2 * s * φ)) + 4) :
    let A_S : ℝ := 1944 * ((oracleDepthCap ε + 1 : ℕ) : ℝ) ^ 2
    (sz : ℝ) ≤ ((10 ^ 17 : ℝ) * (A_S + 100)) *
      (n : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε) * logBase s n := by
  let ε' : ℝ := min ε 1
  have hε'0 : 0 < ε' := lt_min hε0 zero_lt_one
  have hε'1 : ε' ≤ 1 := min_le_right ε 1
  have hε'le : ε' ≤ ε := min_le_left ε 1
  let A_S : ℝ := 1944 * ((oracleDepthCap ε + 1 : ℕ) : ℝ) ^ 2
  let C_S : ℝ := (10 ^ 17 : ℝ) * (A_S + 100)
  have hAS_nn : 0 ≤ A_S := by positivity
  let r := 2 * s * φ
  have hn2 : 2 ≤ n := le_trans hs hsn
  have hsf_ge2 : 2 ≤ s * φ := by nlinarith
  have h4r_ge2 : 2 ≤ 4 * r := by dsimp only [r]; nlinarith
  obtain ⟨hlog_s_ge1, hclog_s_le⟩ := nat_clog_le_two_mul_logBase hs hsn
  have hsf_pow_mono : (((s * φ : ℕ) : ℝ) ^ ε') ≤ (((s * φ : ℕ) : ℝ) ^ ε) :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) hε'le
  have hlift :
      C_S * (n : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε') * logBase s n ≤
        C_S * (n : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε) * logBase s n := by
    have h1 : 0 ≤ C_S * (n : ℝ) := by positivity
    have h2 : 0 ≤ logBase s n := by linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsf_pow_mono h1) h2
  refine le_trans ?_ hlift
  have hS_4r' : (tradeoffOracleS ε (4 * r) : ℝ) ≤
      (32 * A_S) * ((r : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε')) := by
    have h1 := tradeoffOracleS_real_le hε0 (m := 4 * r) (by omega)
    have h8 : (4 * (r : ℝ)) = 8 * ((s * φ : ℕ) : ℝ) := by dsimp only [r]; push_cast; ring
    have h4r_cast : ((4 * r : ℕ) : ℝ) = 4 * (r : ℝ) := by push_cast; ring
    have hpow8 : (8 * ((s * φ : ℕ) : ℝ)) ^ ε' ≤ 8 * (((s * φ : ℕ) : ℝ) ^ ε') := by
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      have h8e : (8 : ℝ) ^ ε' ≤ 8 := by
        calc (8 : ℝ) ^ ε' ≤ (8 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hε'1
          _ = 8 := Real.rpow_one 8
      exact mul_le_mul_of_nonneg_right h8e (by positivity)
    have hpow4r : ((4 * r : ℕ) : ℝ) ^ (1 + ε') =
        (4 * (r : ℝ)) * ((8 * ((s * φ : ℕ) : ℝ)) ^ ε') := by
      rw [h4r_cast, Real.rpow_add (by positivity), Real.rpow_one]
      congr 1; rw [h8]
    rw [show min ε 1 = ε' from rfl, hpow4r] at h1
    calc (tradeoffOracleS ε (4 * r) : ℝ)
        ≤ A_S * (4 * (r : ℝ) * (8 * ((s * φ : ℕ) : ℝ)) ^ ε') := by
            simpa only [A_S] using h1
      _ ≤ A_S * (4 * (r : ℝ) * (8 * (((s * φ : ℕ) : ℝ) ^ ε'))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow8 (by positivity)) hAS_nn
      _ = 32 * A_S * ((r : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε')) := by ring
  have hsf_pow_ge1 : (1 : ℝ) ≤ ((s * φ : ℕ) : ℝ) ^ ε' :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (le_of_lt hε'0)
  by_cases hsm : n ≤ 4 * r
  · have h1 := hds_small hsm
    have hS_n := tradeoffOracleS_real_le hε0 (m := n) (by omega)
    rw [show min ε 1 = ε' from rfl] at hS_n
    have hn_pow : (n : ℝ) ^ (1 + ε') ≤ 8 * (n : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε') := by
      have hn_le_8sf : (n : ℝ) ≤ 8 * ((s * φ : ℕ) : ℝ) := by
        have : n ≤ 8 * (s * φ) := by dsimp only [r] at hsm; nlinarith
        exact_mod_cast this
      have hne : (n : ℝ) ^ ε' ≤ (8 * ((s * φ : ℕ) : ℝ)) ^ ε' :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_8sf (le_of_lt hε'0)
      have h8e : (8 * ((s * φ : ℕ) : ℝ)) ^ ε' ≤ 8 * (((s * φ : ℕ) : ℝ) ^ ε') := by
        rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
        have h81 : (8 : ℝ) ^ ε' ≤ 8 := by
          calc (8 : ℝ) ^ ε' ≤ (8 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hε'1
            _ = 8 := Real.rpow_one 8
        exact mul_le_mul_of_nonneg_right h81 (by positivity)
      have hadd : (n : ℝ) ^ (1 + ε') = (n : ℝ) * (n : ℝ) ^ ε' := by
        rw [Real.rpow_add (by positivity), Real.rpow_one]
      rw [hadd]
      have := mul_le_mul_of_nonneg_left (le_trans hne h8e) (Nat.cast_nonneg n)
      linarith
    have h1R : (sz : ℝ) ≤ (tradeoffOracleS ε n : ℝ) + 4 := by exact_mod_cast h1
    have h4_le : (4 : ℝ) ≤ 4 * (n : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε') := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
      nlinarith [one_le_mul_of_one_le_of_one_le hn1 hsf_pow_ge1]
    have hpre : (sz : ℝ) ≤ (8 * A_S + 4) * (n : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε') := by
      have := mul_le_mul_of_nonneg_left hn_pow hAS_nn
      have hS_n' : (tradeoffOracleS ε n : ℝ) ≤ A_S * (n : ℝ) ^ (1 + ε') := by
        simpa only [A_S] using hS_n
      linarith
    have hmul_log := le_mul_of_one_le_right
      (show 0 ≤ (8 * A_S + 4) * (n : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε') by positivity) hlog_s_ge1
    have hC : (8 * A_S + 4) ≤ C_S := by dsimp only [C_S]; linarith
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg n))
        (by positivity : 0 ≤ ((s * φ : ℕ) : ℝ) ^ ε'))
      (by linarith : 0 ≤ logBase s n)
    linarith
  · push Not at hsm
    have hdiv_r : ((n / r : ℕ) : ℝ) * (r : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n r
    have hdiv_4r : ((2 * (n / (4 * r)) + 1 : ℕ) : ℝ) * (r : ℝ) ≤ (n : ℝ) := by
      have h1 : 1 * (4 * r) ≤ n := by omega
      have h2 : 1 ≤ n / (4 * r) := (Nat.le_div_iff_mul_le (by omega : 0 < 4 * r)).mpr h1
      have h3 : 2 * (n / (4 * r)) + 1 ≤ 3 * (n / (4 * r)) := by omega
      have h4 : 3 * (n / (4 * r)) * r ≤ (n / (4 * r)) * (4 * r) := by
        have : 3 * (n / (4 * r)) * r = (n / (4 * r)) * (3 * r) := by ring
        rw [this]; exact Nat.mul_le_mul_left _ (by omega)
      have h5 := Nat.div_mul_le_self n (4 * r)
      exact_mod_cast le_trans (Nat.mul_le_mul_right r h3) (le_trans h4 h5)
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr (by dsimp only [r]; nlinarith)
    have hS10 : (tradeoffOracleS ε (4 * r) : ℝ) + 10 ≤
        (32 * A_S + 10) * ((r : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε')) := by
      have h10 : (10 : ℝ) ≤ 10 * ((r : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε')) := by
        nlinarith [one_le_mul_of_one_le_of_one_le hr_ge1 hsf_pow_ge1]
      linarith
    have hgenR : (sz : ℝ) ≤
        (Nat.clog s n : ℝ) * (2 * 10 ^ 14 + 1) * ((n / r : ℕ) : ℝ) *
          ((tradeoffOracleS ε (4 * r) : ℝ) + 10) +
        ((Nat.clog s n : ℝ) + 2) * 12 * (n : ℝ) +
        ((2 * (n / (4 * r)) + 1 : ℕ) : ℝ) * (tradeoffOracleS ε (4 * r) : ℝ) + 4 := by
      exact_mod_cast hds_gen
    have ht1 : (Nat.clog s n : ℝ) * (2 * 10 ^ 14 + 1) * ((n / r : ℕ) : ℝ) *
          ((tradeoffOracleS ε (4 * r) : ℝ) + 10) ≤
        (2 * (2 * 10 ^ 14 + 1) * (32 * A_S + 10)) *
          (n : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε') * logBase s n := by
      have ha : ((n / r : ℕ) : ℝ) * ((tradeoffOracleS ε (4 * r) : ℝ) + 10) ≤
          (32 * A_S + 10) * ((n : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε')) := by
        calc ((n / r : ℕ) : ℝ) * ((tradeoffOracleS ε (4 * r) : ℝ) + 10)
            ≤ ((n / r : ℕ) : ℝ) * ((32 * A_S + 10) * ((r : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε'))) :=
              mul_le_mul_of_nonneg_left hS10 (Nat.cast_nonneg _)
          _ = (32 * A_S + 10) * ((((n / r : ℕ) : ℝ) * (r : ℝ)) * (((s * φ : ℕ) : ℝ) ^ ε')) := by
              ring
          _ ≤ (32 * A_S + 10) * ((n : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε')) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hdiv_r (by positivity)) (by positivity)
      have hb := mul_le_mul hclog_s_le ha (by positivity) (by positivity)
      have hc := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 2 * 10 ^ 14 + 1 by norm_num)
      linarith
    have ht2 : ((Nat.clog s n : ℝ) + 2) * 12 * (n : ℝ) ≤
        48 * (n : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε') * logBase s n := by
      have h1 : (Nat.clog s n : ℝ) + 2 ≤ 4 * logBase s n := by linarith
      have h2 : (n : ℝ) ≤ (n : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε') :=
        le_mul_of_one_le_right (Nat.cast_nonneg n) hsf_pow_ge1
      have h3 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)
      nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ logBase s n by linarith)]
    have ht3 : ((2 * (n / (4 * r)) + 1 : ℕ) : ℝ) * (tradeoffOracleS ε (4 * r) : ℝ) ≤
        (32 * A_S) * (n : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε') * logBase s n := by
      have ha : ((2 * (n / (4 * r)) + 1 : ℕ) : ℝ) * (tradeoffOracleS ε (4 * r) : ℝ) ≤
          (32 * A_S) * ((n : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε')) := by
        calc ((2 * (n / (4 * r)) + 1 : ℕ) : ℝ) * (tradeoffOracleS ε (4 * r) : ℝ)
            ≤ ((2 * (n / (4 * r)) + 1 : ℕ) : ℝ) *
                ((32 * A_S) * ((r : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε'))) :=
              mul_le_mul_of_nonneg_left hS_4r' (Nat.cast_nonneg _)
          _ = (32 * A_S) *
                ((((2 * (n / (4 * r)) + 1 : ℕ) : ℝ) * (r : ℝ)) * (((s * φ : ℕ) : ℝ) ^ ε')) := by
              ring
          _ ≤ (32 * A_S) * ((n : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε')) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hdiv_4r (by positivity)) (by positivity)
      have hb := le_mul_of_one_le_right
        (show 0 ≤ (32 * A_S) * ((n : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε')) by positivity) hlog_s_ge1
      linarith
    have ht4 : (4 : ℝ) ≤ 4 * (n : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε') * logBase s n := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
      have h1 := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hn1 hsf_pow_ge1) hlog_s_ge1
      linarith
    have hC_ge : 2 * (2 * 10 ^ 14 + 1) * (32 * A_S + 10) + 48 + 32 * A_S + 4 ≤ C_S := by
      dsimp only [C_S]; linarith
    have htot := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (Nat.cast_nonneg n))
        (by positivity : 0 ≤ ((s * φ : ℕ) : ℝ) ^ ε'))
      (by linarith : 0 ≤ logBase s n)
    linarith

private lemma shallow_tradeoff_eps_query {ε : ℝ} {φ n s k steps : ℕ}
    (hφ : 1 ≤ φ) (hs : 2 ≤ s) (hsn : s ≤ n)
    (hq_st : (steps : ℝ) ≤
      20 * logBase 2 n +
      2 * logBase s n *
        (3 * (Nat.clog 2 (n / (2 * s * φ) + 2) : ℝ) + 160 +
          (tradeoffOracleQ ε (min n (4 * (2 * s * φ))) : ℝ) +
          ((tradeoffOracleCk ε + 1 : ℕ) : ℝ) * (k : ℝ)) +
      ((tradeoffOracleQ ε (min n (4 * (2 * s * φ))) : ℝ) +
        ((tradeoffOracleCk ε + 3 : ℕ) : ℝ) * (k : ℝ) + 12)) :
    let K := oracleDepthCap ε
    let A_Q : ℝ := (((K + 1) * (13 * K + 20) + (K + 1) * Nat.clog 2 (4 * (K + 1)) + 1 : ℕ) : ℝ)
    (steps : ℝ) ≤ (100 * (A_Q + (tradeoffOracleCk ε : ℝ) + 100)) *
      logBase s n * (logBase 2 n + (k : ℝ)) := by
  let K := oracleDepthCap ε
  let A_Q : ℝ := (((K + 1) * (13 * K + 20) + (K + 1) * Nat.clog 2 (4 * (K + 1)) + 1 : ℕ) : ℝ)
  let C_Q : ℝ := 100 * (A_Q + (tradeoffOracleCk ε : ℝ) + 100)
  have hAQ_nn : 0 ≤ A_Q := Nat.cast_nonneg _
  have hCk_nn : (0 : ℝ) ≤ (tradeoffOracleCk ε : ℝ) := Nat.cast_nonneg _
  let r := 2 * s * φ
  have hn2 : 2 ≤ n := le_trans hs hsn
  have h4r_ge2 : 2 ≤ 4 * r := by dsimp only [r]; nlinarith
  obtain ⟨hlog_s_ge1, _⟩ := nat_clog_le_two_mul_logBase hs hsn
  obtain ⟨hlog_2_ge1, hclog_2_le⟩ := nat_clog_le_two_mul_logBase (le_refl 2) hn2
  have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [hcast2] at hlog_2_ge1 hclog_2_le
  have hQ_bound : (tradeoffOracleQ ε (min n (4 * r)) : ℝ) ≤ A_Q * logBase 2 n := by
    have hmin_ge2 : 2 ≤ min n (4 * r) := le_min hn2 h4r_ge2
    have h1 : (tradeoffOracleQ ε (min n (4 * r)) : ℝ) ≤ A_Q * logBase 2 (min n (4 * r) : ℕ) := by
      simpa only [A_Q, K] using tradeoffOracleQ_real_le (ε := ε) hmin_ge2
    have hlog_mono : logBase 2 (min n (4 * r) : ℕ) ≤ logBase 2 n := by
      rw [logBase_eq_div]
      have hmin_pos : (0 : ℝ) < ((min n (4 * r) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < min n (4 * r))
      exact div_le_div_of_nonneg_right
        (Real.log_le_log hmin_pos (Nat.cast_le.mpr (min_le_left n (4 * r))))
        (le_of_lt (Real.log_pos (by norm_num)))
    exact le_trans h1 (mul_le_mul_of_nonneg_left hlog_mono hAQ_nn)
  have hclog_nr : (Nat.clog 2 (n / r + 2) : ℝ) ≤ 3 * logBase 2 n := by
    have hle_2n : n / r + 2 ≤ 2 * n := by
      have : n / r ≤ n := Nat.div_le_self n r
      omega
    have hc1 : Nat.clog 2 (n / r + 2) ≤ Nat.clog 2 n + 1 := by
      have hpow : 2 * n ≤ 2 ^ (Nat.clog 2 n + 1) := by
        rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (b := 2) (by decide) n)
      exact (Nat.clog_le_iff_le_pow (by decide)).mpr (le_trans hle_2n hpow)
    have hcR : (Nat.clog 2 (n / r + 2) : ℝ) ≤ (Nat.clog 2 n : ℝ) + 1 := by exact_mod_cast hc1
    linarith
  have hlog2_pos : 0 ≤ logBase 2 n := by linarith
  have hlogs_pos : 0 ≤ logBase s n := by linarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hinner :
      3 * (Nat.clog 2 (n / r + 2) : ℝ) + 160 + (tradeoffOracleQ ε (min n (4 * r)) : ℝ) +
        ((tradeoffOracleCk ε + 1 : ℕ) : ℝ) * (k : ℝ) ≤
      (A_Q + (tradeoffOracleCk ε : ℝ) + 170) * (logBase 2 n + (k : ℝ)) := by
    have hcast1 : ((tradeoffOracleCk ε + 1 : ℕ) : ℝ) = (tradeoffOracleCk ε : ℝ) + 1 := by
      push_cast; ring
    have ha : (A_Q + 169) * logBase 2 n ≤ (A_Q + (tradeoffOracleCk ε : ℝ) + 170) * logBase 2 n :=
      mul_le_mul_of_nonneg_right (by linarith) hlog2_pos
    have hb : ((tradeoffOracleCk ε : ℝ) + 1) * (k : ℝ) ≤
        (A_Q + (tradeoffOracleCk ε : ℝ) + 170) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hk_nn
    rw [hcast1]; linarith
  have hterm_mid :
      2 * logBase s n *
        (3 * (Nat.clog 2 (n / r + 2) : ℝ) + 160 + (tradeoffOracleQ ε (min n (4 * r)) : ℝ) +
          ((tradeoffOracleCk ε + 1 : ℕ) : ℝ) * (k : ℝ)) ≤
      (2 * (A_Q + (tradeoffOracleCk ε : ℝ) + 170)) * logBase s n * (logBase 2 n + (k : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hinner (show 0 ≤ 2 * logBase s n by linarith)
    linarith
  have hterm_tail :
      20 * logBase 2 n +
        ((tradeoffOracleQ ε (min n (4 * r)) : ℝ) +
          ((tradeoffOracleCk ε + 3 : ℕ) : ℝ) * (k : ℝ) + 12) ≤
      (A_Q + (tradeoffOracleCk ε : ℝ) + 35) * logBase s n * (logBase 2 n + (k : ℝ)) := by
    have h1 : 20 * logBase 2 n +
          ((tradeoffOracleQ ε (min n (4 * r)) : ℝ) +
            ((tradeoffOracleCk ε + 3 : ℕ) : ℝ) * (k : ℝ) + 12) ≤
        (A_Q + (tradeoffOracleCk ε : ℝ) + 35) * (logBase 2 n + (k : ℝ)) := by
      have hcast3 : ((tradeoffOracleCk ε + 3 : ℕ) : ℝ) = (tradeoffOracleCk ε : ℝ) + 3 := by
        push_cast; ring
      have ha : (A_Q + 32) * logBase 2 n ≤ (A_Q + (tradeoffOracleCk ε : ℝ) + 35) * logBase 2 n :=
        mul_le_mul_of_nonneg_right (by linarith) hlog2_pos
      have hb : ((tradeoffOracleCk ε : ℝ) + 3) * (k : ℝ) ≤
          (A_Q + (tradeoffOracleCk ε : ℝ) + 35) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hk_nn
      rw [hcast3]; linarith
    have h2 : (A_Q + (tradeoffOracleCk ε : ℝ) + 35) * (logBase 2 n + (k : ℝ)) ≤
        (A_Q + (tradeoffOracleCk ε : ℝ) + 35) * (logBase 2 n + (k : ℝ)) * logBase s n :=
      le_mul_of_one_le_right
        (mul_nonneg (by linarith) (by linarith)) hlog_s_ge1
    linarith
  have hCQ_ge : 2 * (A_Q + (tradeoffOracleCk ε : ℝ) + 170) +
      (A_Q + (tradeoffOracleCk ε : ℝ) + 35) ≤ C_Q := by
    dsimp only [C_Q]; linarith
  have hfinal := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCQ_ge hlogs_pos) (by linarith : 0 ≤ logBase 2 n + (k : ℝ))
  dsimp only [r] at hterm_mid hterm_tail
  linarith

/-- **Bootstrap Tradeoff with 3D `DominanceDS 1`** (`main.tex:894-899`):
For every `ε > 0`, there exist constants `C_S, C_Q > 0` depending only on `ε` such that for
every `φ ≥ 1`, point set `P` of size `n` in `ℝ²`, and branching parameter `2 ≤ s ≤ n`, there exists
a `ShallowDom2DDS` with:
- Space `≤ C_S * n * (s * φ)^ε * logBase s n`,
- Query time `≤ C_Q * logBase s n * (logBase 2 n + k)` for every dominance query `q`. -/
public theorem lemma_shallow_tradeoff_eps (ε : ℝ) (hε0 : 0 < ε) :
    ∃ (C_S C_Q : ℝ), 0 < C_S ∧ 0 < C_Q ∧
      ∀ {φ : ℕ} (_hφ : 1 ≤ φ) (P : PointSet 2 φ ℝ ℕ) (s : ℕ) (_hs : 2 ≤ s) (_hsn : s ≤ P.length),
        let n := P.length
        ∃ ds : ShallowDom2DDS φ (tradeoffOracleS ε) (tradeoffOracleQ ε) (tradeoffOracleCk ε)
            (tradeoffDom3DOracle φ hε0),
          (ds.size : ℝ) ≤ C_S * (n : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε) * logBase s n ∧
          ∀ q : DominanceQuery 2 ℝ,
            let res := ds.query q
            let k := outputComplexity P q.contains
            CorrectReport P q.contains res.val ∧
            (res.steps : ℝ) ≤ C_Q * logBase s n * (logBase 2 n + (k : ℝ)) := by
  let K := oracleDepthCap ε
  let A_S : ℝ := 1944 * ((K + 1 : ℕ) : ℝ) ^ 2
  let A_Q : ℝ := (((K + 1) * (13 * K + 20) + (K + 1) * Nat.clog 2 (4 * (K + 1)) + 1 : ℕ) : ℝ)
  let C_S : ℝ := (10 ^ 17 : ℝ) * (A_S + 100)
  let C_Q : ℝ := 100 * (A_Q + (tradeoffOracleCk ε : ℝ) + 100)
  have hAS_nn : 0 ≤ A_S := by positivity
  have hAQ_nn : 0 ≤ A_Q := Nat.cast_nonneg _
  have hCk_nn : 0 ≤ (tradeoffOracleCk ε : ℝ) := Nat.cast_nonneg _
  refine ⟨C_S, C_Q, by positivity, by linarith, ?_⟩
  intro φ hφ P s hs hsn
  obtain ⟨ds, hds_small, hds_gen, hds_q⟩ :=
    lemma_shallow_data_structure hφ P s hs hsn (tradeoffOracleS_mono hε0)
      (tradeoffOracleQ_mono ε) (tradeoffDom3DOracle φ hε0)
  refine ⟨ds,
    shallow_tradeoff_eps_size hε0 hφ hs hsn hds_small hds_gen,
    fun q ↦ ⟨(hds_q q).1, shallow_tradeoff_eps_query hφ hs hsn (hds_q q).2⟩⟩

/-- **Corollary `col:shallow_datastruct_specific_case`** (`main.tex:904-907`):
For every `ε > 0` and color-budget constant `C_φ > 0`, there exist constants `C_S, C_Q > 0`
such that for every point set `P` of `n ≥ 16` colored points in `ℝ²` with `φ ≥ 1` colors
satisfying `φ ≤ C_φ * log_2 n`, choosing `s = ⌊log_2 n⌋₊` yields a 2D dominance color frequency
data structure of space `≤ C_S * n * (log_2 n)^{2ε} * (log_2 n / log_2 (log_2 n))` answering
every dominance query in `≤ C_Q * ((log_2 n)^2 / log_2 (log_2 n))` time. -/
public theorem col_shallow_datastruct_specific_case (ε C_φ : ℝ)
    (hε0 : 0 < ε) (hCφ : 0 < C_φ) :
    ∃ (C_S C_Q : ℝ), 0 < C_S ∧ 0 < C_Q ∧
      ∀ {φ : ℕ} (_hφ : 1 ≤ φ) (P : PointSet 2 φ ℝ ℕ) (_hn : 16 ≤ P.length),
        (φ : ℝ) ≤ C_φ * logBase 2 P.length →
        let n := P.length
        ∃ ds : ShallowDom2DDS φ (tradeoffOracleS ε) (tradeoffOracleQ ε) (tradeoffOracleCk ε)
            (tradeoffDom3DOracle φ hε0),
          (ds.size : ℝ) ≤
            C_S * (n : ℝ) * (logBase 2 n) ^ (2 * ε) *
              (logBase 2 n / logBase 2 (logBase 2 n)) ∧
          ∀ q : DominanceQuery 2 ℝ,
            let res := ds.query q
            CorrectReport P q.contains res.val ∧
            (res.steps : ℝ) ≤
              C_Q * ((logBase 2 n) ^ 2 / logBase 2 (logBase 2 n)) := by
  obtain ⟨C_S0, C_Q0, hCS0, hCQ0, htrade⟩ := lemma_shallow_tradeoff_eps ε hε0
  let C_S : ℝ := 2 * C_S0 * C_φ ^ ε
  let C_Q : ℝ := 2 * C_Q0 * (1 + C_φ)
  refine ⟨C_S, C_Q, by positivity, by positivity, ?_⟩
  intro φ hφ P hn hφ_le
  let n := P.length
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2n_ge4 : (4 : ℝ) ≤ logBase 2 n := by
    have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog16 : Real.log 16 = 4 * Real.log 2 := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    rw [logBase_eq_div]
    rw [le_div_iff₀ hlog2_pos, ← hlog16]
    exact Real.log_le_log (by norm_num) h16
  have hlog2n_le_n : logBase 2 n ≤ (n : ℝ) := by
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    have hleR : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast le_of_lt hlt
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ)) hleR
    rw [Real.log_pow] at hlog
    rw [logBase_eq_div]
    exact (div_le_iff₀ hlog2_pos).mpr hlog
  let s : ℕ := ⌊logBase 2 n⌋₊
  have hs_ge4 : 4 ≤ s := Nat.le_floor hlog2n_ge4
  have hs2 : 2 ≤ s := by omega
  have hsn : s ≤ n := Nat.floor_le_of_le hlog2n_le_n
  have hs_le_log : (s : ℝ) ≤ logBase 2 n := Nat.floor_le (by linarith)
  have hs_ge_half : logBase 2 n / 2 ≤ (s : ℝ) := by
    have hlt := Nat.lt_floor_add_one (logBase 2 n)
    change logBase 2 n < (s : ℝ) + 1 at hlt
    linarith
  -- Compare `logBase 2 s` against `(1 / 2) * logBase 2 (logBase 2 n)`:
  have hlln_ge2 : (2 : ℝ) ≤ logBase 2 (logBase 2 n) := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    rw [logBase_eq_div]
    rw [le_div_iff₀ hlog2_pos, ← hlog4]
    exact Real.log_le_log (by norm_num) hlog2n_ge4
  have hlln_pos : 0 < logBase 2 (logBase 2 n) := by linarith
  have hlog2s_ge : logBase 2 (logBase 2 n) / 2 ≤ logBase 2 s := by
    have h1 : Real.log (logBase 2 n / 2) ≤ Real.log (s : ℝ) :=
      Real.log_le_log (by linarith) hs_ge_half
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    have h2 : logBase 2 (logBase 2 n) - 1 ≤ logBase 2 s := by
      rw [logBase_eq_div]
      have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hlog2_pos)
      rw [sub_div, div_self (ne_of_gt hlog2_pos)] at hdiv
      exact hdiv
    linarith
  have hlog2s_pos : 0 < logBase 2 s := by linarith
  have hlogs_le : logBase s n ≤ 2 * (logBase 2 n / logBase 2 (logBase 2 n)) := by
    have hlogs_eq : logBase s n = logBase 2 n / logBase 2 s := by
      simp only [logBase_eq_div]
      have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
      field_simp
    rw [hlogs_eq]
    have hdiv := div_le_div_of_nonneg_left (show 0 ≤ logBase 2 n by linarith)
      (show 0 < logBase 2 (logBase 2 n) / 2 by linarith) hlog2s_ge
    have hEq : logBase 2 n / (logBase 2 (logBase 2 n) / 2) =
        2 * (logBase 2 n / logBase 2 (logBase 2 n)) := by ring
    linarith
  obtain ⟨ds, hds_sz, hds_q⟩ := htrade hφ P s hs2 hsn
  refine ⟨ds, ?_, ?_⟩
  · -- Space bound:
    have hsf_le : ((s * φ : ℕ) : ℝ) ≤ C_φ * (logBase 2 n) ^ 2 := by
      push_cast
      have h1 := mul_le_mul hs_le_log hφ_le (Nat.cast_nonneg φ) (by linarith)
      linarith
    have hsf_pow : ((s * φ : ℕ) : ℝ) ^ ε ≤ C_φ ^ ε * (logBase 2 n) ^ (2 * ε) := by
      calc ((s * φ : ℕ) : ℝ) ^ ε
          ≤ (C_φ * (logBase 2 n) ^ 2) ^ ε :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hsf_le (le_of_lt hε0)
        _ = C_φ ^ ε * ((logBase 2 n) ^ (2 : ℕ)) ^ ε :=
            Real.mul_rpow (le_of_lt hCφ) (by positivity)
        _ = C_φ ^ ε * (logBase 2 n) ^ (2 * ε) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    calc (ds.size : ℝ)
        ≤ C_S0 * (n : ℝ) * (((s * φ : ℕ) : ℝ) ^ ε) * logBase s n := hds_sz
      _ ≤ C_S0 * (n : ℝ) * (C_φ ^ ε * (logBase 2 n) ^ (2 * ε)) *
            (2 * (logBase 2 n / logBase 2 (logBase 2 n))) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hsf_pow (by positivity)
          · exact hlogs_le
          · exact le_trans (by norm_num) (nat_clog_le_two_mul_logBase hs2 hsn).1
          · positivity
      _ = C_S * (n : ℝ) * (logBase 2 n) ^ (2 * ε) *
            (logBase 2 n / logBase 2 (logBase 2 n)) := by dsimp only [C_S]; ring
  · -- Query time bound: `k ≤ φ ≤ C_φ * log_2 n` for every query `q`!
    intro q
    obtain ⟨hcorr, hst⟩ := hds_q q
    refine ⟨hcorr, ?_⟩
    have hk_le_φ : outputComplexity P q.contains ≤ φ := outputComplexity_le_colors P q.contains
    have hk_le_log : (outputComplexity P q.contains : ℝ) ≤ C_φ * logBase 2 n :=
      le_trans (Nat.cast_le.mpr hk_le_φ) hφ_le
    calc ((ds.query q).steps : ℝ)
        ≤ C_Q0 * logBase s n * (logBase 2 n + (outputComplexity P q.contains : ℝ)) := hst
      _ ≤ C_Q0 * (2 * (logBase 2 n / logBase 2 (logBase 2 n))) *
            ((1 + C_φ) * logBase 2 n) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hlogs_le (le_of_lt hCQ0)
          · linarith
          · positivity
          · positivity
      _ = C_Q * ((logBase 2 n) ^ 2 / logBase 2 (logBase 2 n)) := by
          dsimp only [C_Q]; ring

end Papers.arxiv_2603_11898

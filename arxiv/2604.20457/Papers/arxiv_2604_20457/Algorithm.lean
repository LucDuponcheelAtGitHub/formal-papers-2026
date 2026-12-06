module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Cao, Peng Li, "Cluster Vertex
   Deletion on Chordal Graphs", arXiv:2604.20457, https://arxiv.org/abs/2604.20457. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2604_20457.ChordalPEO
public import Papers.arxiv_2604_20457.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2604_20457.ChordalDPAlg
import Papers.arxiv_2604_20457.ChordalDPPolyTime
import Papers.arxiv_2604_20457.CliqueTreeAlg

/-!
# Polynomial-Time Algorithm for Weighted Cluster Vertex Deletion on Chordal Graphs (Theorem 1.1)

This module assembles the full polynomial-time algorithm for weighted Cluster Vertex Deletion on
chordal graphs (Theorem 1.1 / `thm:alg` of Cao–Li, *Cluster Vertex Deletion on Chordal Graphs*):

1. Validate the input `WeightedGraphInstance` (`isWellFormedBool`) and compute a reversed perfect
   elimination ordering via `findRevPEO`.
2. Build a rooted clique tree via `buildCliqueTree`.
3. Clear rational denominators (`commonDen`, `scaledIntWeights`) to obtain exact scaled integer
   weights preserving the optimal cluster solution.
4. Run the bottom-up clique-tree dynamic program (`runCliqueTreeDP`) with Edmonds–Karp minimum
   `s`-`t` cuts (`edmondsKarpMinCut`) to solve every supermodular subproblem in Equation (2).
5. Return the complementary deleted vertex set (`chordalCVDSolve`) and exact rational deletion
   weight (`chordalCVDWeight`), certifying polynomial-time computability (`ComputableInPolyTime`)
   and membership of the decision language in `Cslib.Complexity.P`.

## Main definitions

* `WeightedGraphInstance`, `encWeightedGraphInstance`, `WeightedGraphInstance.IsWellFormed`,
  `WeightedGraphInstance.toSimpleGraph`, `WeightedGraphInstance.weightFun`.
* `isWellFormedBool`, `commonDen`, `scaledIntWeights`.
* `chordalMaxClusterBits`, `chordalCVDSolve`, `chordalCVDWeight`, `chordalCVDLanguage`.

## Main results

* `chordalCVDSolve_correct`, `chordalCVDWeight_eq`: exact optimality and feasibility of
  `chordalCVDSolve` and `chordalCVDWeight` on every well-formed chordal instance.
* `computableInPolyTime_chordalCVDSolve`, `computableInPolyTime_chordalCVDWeight`: polynomial-time
  computability of the optimization solver and optimal deletion weight under binary rational
  encoding (`encWeightedGraphInstance`).
* `chordalCVDLanguage_mem_P`: Theorem 1.1 (`thm:alg`) — the weighted Cluster Vertex Deletion
  decision language on chordal graphs belongs to `Cslib.Complexity.P`.
-/

public section

namespace Papers.arxiv_2604_20457

open SimpleGraph Turing.MultiTapeTM

section InputAndScaling

/-- Rational-weighted graph instance encoded by an `n × n` Boolean adjacency matrix and `n`
rational vertex weights. -/
@[ext]
structure WeightedGraphInstance where
  /-- Boolean `n × n` adjacency matrix of the graph. -/
  adj : List (List Bool)
  /-- List of `n` rational vertex weights. -/
  weights : List ℚ

/-- Polynomial-time encoding of `WeightedGraphInstance` with binary rational weights. -/
enc_structure encWeightedGraphInstance : WeightedGraphInstance where
  adj : (encList encBits),
  weights : (encList encRat)

/-- Well-formedness predicate for a `WeightedGraphInstance`: `adj` is a valid loopless symmetric
`n × n` adjacency matrix and `weights` has length `n`. -/
def WeightedGraphInstance.IsWellFormed (inst : WeightedGraphInstance) : Prop :=
  IsValidAdjMatrix inst.adj ∧ inst.weights.length = inst.adj.length

theorem WeightedGraphInstance.isWellFormed_iff (inst : WeightedGraphInstance) :
    inst.IsWellFormed ↔ IsValidAdjMatrix inst.adj ∧ inst.weights.length = inst.adj.length := by
  rfl

/-- Simple graph on `Fin inst.adj.length` represented by `inst.adj`. -/
def WeightedGraphInstance.toSimpleGraph (inst : WeightedGraphInstance) :
    SimpleGraph (Fin inst.adj.length) :=
  graphOfAdj inst.adj

theorem WeightedGraphInstance.toSimpleGraph_eq (inst : WeightedGraphInstance) :
    inst.toSimpleGraph = graphOfAdj inst.adj := by
  rfl

/-- Vertex weight function `Fin inst.adj.length → ℚ` represented by `inst.weights`. -/
def WeightedGraphInstance.weightFun (inst : WeightedGraphInstance) : Fin inst.adj.length → ℚ :=
  fun v ↦ inst.weights.getD v.1 0

theorem WeightedGraphInstance.weightFun_eq (inst : WeightedGraphInstance)
    (v : Fin inst.adj.length) : inst.weightFun v = inst.weights.getD v.1 0 := by
  rfl

/-- Executable Boolean validator for `WeightedGraphInstance.IsWellFormed`. -/
def isWellFormedBool (inst : WeightedGraphInstance) : Bool :=
  let n := inst.adj.length
  (inst.weights.length == n) &&
    (List.range n).all fun u ↦
      ((inst.adj.getD u []).length == n) &&
        !(adjEntry inst.adj u u) &&
        (List.range n).all fun v ↦ adjEntry inst.adj u v == adjEntry inst.adj v u

theorem isWellFormedBool_iff (inst : WeightedGraphInstance) :
    isWellFormedBool inst = true ↔ inst.IsWellFormed := by
  unfold isWellFormedBool WeightedGraphInstance.IsWellFormed
  rw [isValidAdjMatrix_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true']
  constructor
  · rintro ⟨hwlen, hrows⟩
    refine ⟨⟨fun row hrow ↦ ?_, fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩, hwlen⟩
    · obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hrow
      have hget : inst.adj.getD u [] = inst.adj[u] := by simp [List.getD_eq_getElem?_getD, hu]
      rw [← hget]
      exact (hrows u hu).1.1
    · exact (hrows u hu).1.2
    · exact (hrows u hu).2 v hv
  · rintro ⟨⟨hsq, hdiag, hsym⟩, hwlen⟩
    refine ⟨hwlen, fun u hu ↦ ⟨⟨?_, hdiag u hu⟩, fun v hv ↦ hsym u hu v hv⟩⟩
    have hget : inst.adj.getD u [] = inst.adj[u] := by simp [List.getD_eq_getElem?_getD, hu]
    rw [hget]
    exact hsq inst.adj[u] (List.getElem_mem hu)

/-- Positive common denominator `D = ∏_{q ∈ ws} q.den` clearing all rational weights. -/
def commonDen (ws : List ℚ) : ℕ :=
  ((ws.map fun q ↦ (q.den : ℤ)).prod).toNat

/-- Integer weights obtained by multiplying every rational weight in `ws` by `commonDen ws`. -/
def scaledIntWeights (ws : List ℚ) : List ℤ :=
  let D := commonDen ws
  ws.map fun q ↦ q.num * ((D / q.den : ℕ) : ℤ)

private lemma prod_den_pos (ws : List ℚ) : 0 < (ws.map fun q ↦ (q.den : ℤ)).prod := by
  induction ws with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_pos (Nat.cast_pos.mpr q.den_pos) ih

theorem commonDen_pos (ws : List ℚ) : 0 < commonDen ws := by
  unfold commonDen
  have h := prod_den_pos ws
  omega

private lemma commonDen_cast_eq (ws : List ℚ) :
    (commonDen ws : ℤ) = (ws.map fun q ↦ (q.den : ℤ)).prod := by
  unfold commonDen
  exact Int.toNat_of_nonneg (le_of_lt (prod_den_pos ws))

private lemma den_dvd_commonDen {ws : List ℚ} {q : ℚ} (hq : q ∈ ws) : q.den ∣ commonDen ws := by
  rw [← Int.natCast_dvd_natCast, commonDen_cast_eq]
  exact List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩)

theorem scaledIntWeights_length (ws : List ℚ) : (scaledIntWeights ws).length = ws.length := by
  simp [scaledIntWeights]

theorem scaledIntWeights_getD_cast (ws : List ℚ) {i : ℕ} (hi : i < ws.length) :
    ((scaledIntWeights ws).getD i 0 : ℚ) = (commonDen ws : ℚ) * ws.getD i 0 := by
  have hlen : i < (scaledIntWeights ws).length := by rw [scaledIntWeights_length]; exact hi
  have hget1 : (scaledIntWeights ws).getD i 0 =
      ws[i].num * ((commonDen ws / ws[i].den : ℕ) : ℤ) := by
    simp [scaledIntWeights, List.getD_eq_getElem?_getD, hi]
  have hget2 : ws.getD i 0 = ws[i] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hget1, hget2]
  set q := ws[i]
  have hdvd : q.den ∣ commonDen ws := den_dvd_commonDen (List.getElem_mem hi)
  have hmul : q.den * (commonDen ws / q.den) = commonDen ws := Nat.mul_div_cancel' hdvd
  have hmul_q : (q.den : ℚ) * ((commonDen ws / q.den : ℕ) : ℚ) = (commonDen ws : ℚ) := by
    exact_mod_cast hmul
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  calc ((q.num * ((commonDen ws / q.den : ℕ) : ℤ) : ℤ) : ℚ)
      = (q.num : ℚ) * ((commonDen ws / q.den : ℕ) : ℚ) := by rw [Int.cast_mul, Int.cast_natCast]
    _ = ((q.den : ℚ) * ((commonDen ws / q.den : ℕ) : ℚ)) * ((q.num : ℚ) / (q.den : ℚ)) := by
        field_simp
    _ = (commonDen ws : ℚ) * q := by rw [hmul_q, Rat.num_div_den]

end InputAndScaling

section MainAlgorithm

/-- Compute the kept maximum-weight cluster subgraph bit-vector (length `inst.adj.length`) for
a chordal `WeightedGraphInstance`. -/
def chordalMaxClusterBits (inst : WeightedGraphInstance) : List Bool :=
  let n := inst.adj.length
  if n == 0 then []
  else
    let rpeo := findRevPEO inst.adj
    if rpeo.length == n then
      let ct := buildCliqueTree inst.adj rpeo
      let wInt := scaledIntWeights inst.weights
      let dp := runCliqueTreeDP ct wInt
      (List.range n).map fun u ↦ (dp.2.getD 0 []).getD u false
    else List.replicate n false

/-- Compute a minimum-weight cluster vertex deletion set bit-vector (length `inst.adj.length`)
for a chordal `WeightedGraphInstance`. -/
def chordalCVDSolve (inst : WeightedGraphInstance) : List Bool :=
  (chordalMaxClusterBits inst).map (!·)

/-- Compute the exact minimum cluster vertex deletion weight `cvd(G, w) : ℚ`. -/
def chordalCVDWeight (inst : WeightedGraphInstance) : ℚ :=
  let n := inst.adj.length
  let delBits := chordalCVDSolve inst
  let wInt := scaledIntWeights inst.weights
  let numSum : ℤ :=
    ((List.range n).map fun v ↦ if delBits.getD v false then wInt.getD v 0 else 0).sum
  Rat.divInt numSum (commonDen inst.weights : ℤ)

/-- Decision language for weighted Cluster Vertex Deletion on chordal graphs: pairs `(inst, k)`
where `inst` is a well-formed chordal weighted graph with `cvd(G, w) ≤ k`. -/
def chordalCVDLanguage : Set (WeightedGraphInstance × ℚ) :=
  {p | p.1.IsWellFormed ∧ p.1.toSimpleGraph.IsChordal ∧
    minClusterDeletionWeight p.1.toSimpleGraph p.1.weightFun ≤ p.2}

theorem mem_chordalCVDLanguage_iff (p : WeightedGraphInstance × ℚ) :
    p ∈ chordalCVDLanguage ↔
      p.1.IsWellFormed ∧ p.1.toSimpleGraph.IsChordal ∧
        minClusterDeletionWeight p.1.toSimpleGraph p.1.weightFun ≤ p.2 := by
  rfl

private lemma list_sum_map_range' {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Fin.sum_univ_castSucc]
    rfl

/-- **Theorem 1.1 (`thm:alg`) — Exact correctness of `chordalCVDSolve`**: on every well-formed
chordal `WeightedGraphInstance`, `chordalCVDSolve inst` returns a bit-vector of length `n` whose
selected vertex set `D` leaves a cluster graph upon deletion and attains the exact minimum cluster
vertex deletion weight `minClusterDeletionWeight`. -/
theorem chordalCVDSolve_correct {inst : WeightedGraphInstance}
    (hwf : inst.IsWellFormed) (hch : inst.toSimpleGraph.IsChordal) :
    let delBits := chordalCVDSolve inst
    let D : Finset (Fin inst.adj.length) :=
      Finset.univ.filter fun v ↦ delBits.getD v.1 false = true
    delBits.length = inst.adj.length ∧
      IsClusterGraph (inst.toSimpleGraph.induce (D : Set (Fin inst.adj.length))ᶜ) ∧
      setWeight inst.weightFun D = minClusterDeletionWeight inst.toSimpleGraph inst.weightFun := by
  classical
  let G := inst.toSimpleGraph
  let w := inst.weightFun
  let n := inst.adj.length
  by_cases hn0 : n = 0
  · have hlen_bits : (chordalCVDSolve inst).length = n := by
      simp [chordalCVDSolve, chordalMaxClusterBits, n, hn0]
    have hD_empty : (Finset.univ.filter fun v : Fin n ↦
        (chordalCVDSolve inst).getD v.1 false = true) = ∅ := by
      ext v; exact (Nat.not_lt_zero v.1 (hn0 ▸ v.2)).elim
    refine ⟨hlen_bits, ?_, ?_⟩
    · rw [isClusterGraph_iff_adj_trans]
      intro a _ _ _ _; exact (Nat.not_lt_zero a.1.1 (hn0 ▸ a.1.2)).elim
    · have huniv_empty : (Finset.univ : Finset (Fin n)) = ∅ := by
        ext v; exact (Nat.not_lt_zero v.1 (hn0 ▸ v.2)).elim
      have hmax0 : maxClusterWeight G w = 0 := by
        obtain ⟨S, _, hwS⟩ := exists_optimal_clusterSolution G w
        have hS0 : S = ∅ := by ext v; exact (Nat.not_lt_zero v.1 (hn0 ▸ v.2)).elim
        rw [← hwS, hS0, setWeight_empty]
      have hdual := minClusterDeletionWeight_add_maxClusterWeight G w
      rw [huniv_empty, setWeight_empty, hmax0] at hdual
      rw [hD_empty, setWeight_empty]
      linarith
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    obtain ⟨hpeo_iff, hpeo_rev⟩ := findRevPEO_spec hwf.1
    have hpeo_len : (findRevPEO inst.adj).length = n := hpeo_iff.mp hch
    have hrpeo : IsRevPEO inst.adj (findRevPEO inst.adj) := hpeo_rev hch
    let ct := buildCliqueTree inst.adj (findRevPEO inst.adj)
    obtain ⟨_, _, _, hpar, hJT⟩ := buildCliqueTree_spec hwf.1 hnpos hrpeo
    let wInt := scaledIntWeights inst.weights
    have hwlen : wInt.length = n := (scaledIntWeights_length inst.weights).trans hwf.2
    obtain ⟨hS₀_sol, hS₀_wt, _⟩ := runCliqueTreeDP_spec (hpar := hpar) hJT hwlen
    set dp := runCliqueTreeDP ct wInt
    let S₀ : Finset (Fin n) := Finset.univ.filter fun u ↦ (dp.2.getD 0 []).getD u.1 false = true
    have hmaxBits : chordalMaxClusterBits inst =
        (List.range n).map fun u ↦ (dp.2.getD 0 []).getD u false := by
      unfold chordalMaxClusterBits
      simp [n, hn0, hpeo_len, ct, wInt, dp]
    have hdelLen : (chordalCVDSolve inst).length = n := by
      simp [chordalCVDSolve, hmaxBits]
    have hdel_getD : ∀ v : Fin n,
        (chordalCVDSolve inst).getD v.1 false = true ↔ v ∉ S₀ := by
      intro v
      simp only [chordalCVDSolve, hmaxBits, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range v.2, Option.map_some, Option.getD_some, Bool.not_eq_true',
        S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Bool.eq_false_iff
    let D : Finset (Fin n) :=
      Finset.univ.filter fun v ↦ (chordalCVDSolve inst).getD v.1 false = true
    have hD_compl : Dᶜ = S₀ := by
      ext v
      simp only [Finset.mem_compl, D, Finset.mem_filter, Finset.mem_univ, true_and, hdel_getD v,
        not_not]
    have hD_ind : IsClusterGraph (G.induce (D : Set (Fin n))ᶜ) := by
      have hset : (D : Set (Fin n))ᶜ = (S₀ : Set (Fin n)) := by
        rw [← Finset.coe_compl, hD_compl]
      rw [hset, isClusterGraph_iff_adj_trans]
      rw [isClusterSolution_iff] at hS₀_sol
      intro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc
      rcases hS₀_sol ha hb hc hab hbc with heq | hadj
      · exact .inl (Subtype.ext heq)
      · exact .inr hadj
    -- Relate scaled integer weights `wInt` to `(commonDen inst.weights : ℚ) * w`.
    let c : ℚ := (commonDen inst.weights : ℚ)
    have hc_pos : 0 < c := Nat.cast_pos.mpr (commonDen_pos inst.weights)
    have hw_scale : (fun u : Fin n ↦ (wInt.getD u.1 0 : ℚ)) = fun u : Fin n ↦ c * w u := by
      funext u
      have hu_w : u.1 < inst.weights.length := by rw [hwf.2]; exact u.2
      exact scaledIntWeights_getD_cast inst.weights hu_w
    have hS₀_w : setWeight w S₀ = maxClusterWeight G w := by
      rw [hw_scale, maxClusterWeight_smul hc_pos] at hS₀_wt
      have hmul : setWeight (fun u ↦ c * w u) S₀ = c * setWeight w S₀ := by
        simp [setWeight_eq, Finset.mul_sum]
      rw [hmul] at hS₀_wt
      exact mul_left_cancel₀ (ne_of_gt hc_pos) hS₀_wt
    have hD_wt : setWeight w D = minClusterDeletionWeight G w := by
      have h1 := setWeight_compl_add w D
      have h2 := minClusterDeletionWeight_add_maxClusterWeight G w
      rw [hD_compl, hS₀_w] at h1
      linarith
    exact ⟨hdelLen, hD_ind, hD_wt⟩

/-- **Theorem 1.1 (`thm:alg`) — Exact correctness of `chordalCVDWeight`**: on every well-formed
chordal `WeightedGraphInstance`, `chordalCVDWeight inst` equals `minClusterDeletionWeight`. -/
theorem chordalCVDWeight_eq {inst : WeightedGraphInstance}
    (hwf : inst.IsWellFormed) (hch : inst.toSimpleGraph.IsChordal) :
    chordalCVDWeight inst = minClusterDeletionWeight inst.toSimpleGraph inst.weightFun := by
  obtain ⟨_, _, hD_wt⟩ := chordalCVDSolve_correct hwf hch
  let n := inst.adj.length
  let delBits := chordalCVDSolve inst
  let wInt := scaledIntWeights inst.weights
  let D : Finset (Fin n) := Finset.univ.filter fun v ↦ delBits.getD v.1 false = true
  let c : ℚ := (commonDen inst.weights : ℚ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr (commonDen_pos inst.weights)
  have hnum_cast : ((((List.range n).map fun v ↦
      if delBits.getD v false then wInt.getD v 0 else 0).sum : ℤ) : ℚ) =
      c * setWeight inst.weightFun D := by
    rw [Int.cast_list_sum, List.map_map, list_sum_map_range', setWeight_eq, Finset.mul_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Function.comp_apply]
    by_cases hv : delBits.getD v.1 false = true
    · rw [ite_eq_left hv, ite_eq_left hv]
      have hv_w : v.1 < inst.weights.length := by rw [hwf.2]; exact v.2
      exact scaledIntWeights_getD_cast inst.weights hv_w
    · rw [ite_eq_right hv, ite_eq_right hv]
      exact Int.cast_zero
  unfold chordalCVDWeight
  dsimp only
  rw [Rat.divInt_eq_div, Int.cast_natCast]
  change ((((List.range n).map fun v ↦
      if delBits.getD v false then wInt.getD v 0 else 0).sum : ℤ) : ℚ) / c = _
  rw [hnum_cast, mul_div_cancel_left₀ _ (ne_of_gt hc_pos)]
  exact hD_wt

end MainAlgorithm

section PolyTimeCertification

private lemma decide_eq_true_pt {α : Type} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun x ↦ decide (f x = true)) enc encBool :=
  hf.of_enc_eq fun x ↦ congrArg encBool (Bool.decide_eq_true (b := f x)).symm

private lemma bool_beq_pt {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x ↦ f x == g x) enc encBool := by
  have h1 := ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_and' hf hg)
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_not.comp hf)
      (ComputableInPolyTime.bool_not.comp hg))
  exact h1.of_enc_eq fun x ↦ congrArg encBool
    (by dsimp only [Function.comp_apply]; cases f x <;> cases g x <;> rfl)

theorem computableInPolyTime_isWellFormedBool :
    ComputableInPolyTime isWellFormedBool encWeightedGraphInstance encBool := by
  unfold isWellFormedBool
  let EIn := encWeightedGraphInstance
  have hadj := encWeightedGraphInstance_adj_polyTime ComputableInPolyTime.id'
  have hwt := encWeightedGraphInstance_weights_polyTime ComputableInPolyTime.id'
  have hn := (ComputableInPolyTime.length_list encBits).comp hadj
  have hwlen := (ComputableInPolyTime.length_list encRat).comp hwt
  have hlen_eq := ComputableInPolyTime.unary_beq hwlen hn
  have hrn := ComputableInPolyTime.unary_range' hn
  have hrowTest : ComputableInPolyTime
      (fun q : WeightedGraphInstance × ℕ ↦
        ((q.1.adj.getD q.2 []).length == q.1.adj.length) &&
          !(adjEntry q.1.adj q.2 q.2) &&
          (List.range q.1.adj.length).all fun v ↦ adjEntry q.1.adj q.2 v == adjEntry q.1.adj v q.2)
      (encPair EIn encUnary) encBool := by
    let EQ := encPair EIn encUnary
    have hq_adj := encWeightedGraphInstance_adj_polyTime (ComputableInPolyTime.fst EIn encUnary)
    have hq_u := ComputableInPolyTime.snd EIn encUnary
    have hq_n := (ComputableInPolyTime.length_list encBits).comp hq_adj
    have h1 := ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.length_bits.comp
        (ComputableInPolyTime.listGetDWithInput hq_adj hq_u [])) hq_n
    have h2 := ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_adjEntry.comp ((hq_adj.prod hq_u).prod hq_u))
    have hsymTest : ComputableInPolyTime
        (fun r : (WeightedGraphInstance × ℕ) × ℕ ↦
          adjEntry r.1.1.adj r.1.2 r.2 == adjEntry r.1.1.adj r.2 r.1.2)
        (encPair EQ encUnary) encBool := by
      have hr1 := ComputableInPolyTime.fst EQ encUnary
      have hr_v := ComputableInPolyTime.snd EQ encUnary
      have hr_adj := hq_adj.comp hr1
      have hr_u := hq_u.comp hr1
      have ha1 := computableInPolyTime_adjEntry.comp ((hr_adj.prod hr_u).prod hr_v)
      have ha2 := computableInPolyTime_adjEntry.comp ((hr_adj.prod hr_v).prod hr_u)
      exact bool_beq_pt ha1 ha2
    have h3 := ComputableInPolyTime.allWithInput
      (test := fun (q : WeightedGraphInstance × ℕ) (v : ℕ) ↦
        adjEntry q.1.adj q.2 v == adjEntry q.1.adj v q.2)
      (ComputableInPolyTime.unary_range' hq_n) hsymTest
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3
  have hall := ComputableInPolyTime.allWithInput
    (test := fun (inst : WeightedGraphInstance) (u : ℕ) ↦
      ((inst.adj.getD u []).length == inst.adj.length) &&
        !(adjEntry inst.adj u u) &&
        (List.range inst.adj.length).all fun v ↦
          adjEntry inst.adj u v == adjEntry inst.adj v u)
    hrn hrowTest
  exact ComputableInPolyTime.bool_and' hlen_eq hall

theorem computableInPolyTime_commonDen :
    ComputableInPolyTime commonDen (encList encRat) encNat := by
  unfold commonDen
  have hitem : ComputableInPolyTime (fun p : Bool × ℚ ↦ (p.2.den : ℤ))
      (encPair encBool encRat) encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.rat_den.comp (ComputableInPolyTime.snd encBool encRat))
  have hmap := ComputableInPolyTime.mapWith hitem (ComputableInPolyTime.const false)
    ComputableInPolyTime.id'
  have hprod := ComputableInPolyTime.intBin_prod.comp hmap
  have hres := ComputableInPolyTime.intBin_toNat.comp hprod
  exact hres

theorem computableInPolyTime_scaledIntWeights :
    ComputableInPolyTime scaledIntWeights (encList encRat) (encList encIntBin) := by
  unfold scaledIntWeights
  have hitem : ComputableInPolyTime (fun p : ℕ × ℚ ↦ p.2.num * ((p.1 / p.2.den : ℕ) : ℤ))
      (encPair encNat encRat) encIntBin := by
    have hD := ComputableInPolyTime.fst encNat encRat
    have hq := ComputableInPolyTime.snd encNat encRat
    have hnum := ComputableInPolyTime.rat_num.comp hq
    have hden := ComputableInPolyTime.rat_den.comp hq
    have hdiv := ComputableInPolyTime.binary_div' hD hden
    exact ComputableInPolyTime.intBin_mul' hnum (ComputableInPolyTime.intBin_natCast.comp hdiv)
  have hres := ComputableInPolyTime.mapWith hitem computableInPolyTime_commonDen
    ComputableInPolyTime.id'
  exact hres

theorem computableInPolyTime_chordalMaxClusterBits :
    ComputableInPolyTime chordalMaxClusterBits encWeightedGraphInstance encBits := by
  unfold chordalMaxClusterBits
  let EIn := encWeightedGraphInstance
  have hadj := encWeightedGraphInstance_adj_polyTime ComputableInPolyTime.id'
  have hwt := encWeightedGraphInstance_weights_polyTime ComputableInPolyTime.id'
  have hn := (ComputableInPolyTime.length_list encBits).comp hadj
  have hcond0 := decide_eq_true_pt
    (ComputableInPolyTime.unary_beq hn (ComputableInPolyTime.const 0))
  have hrpeo := computableInPolyTime_findRevPEO.comp hadj
  have hcondP := decide_eq_true_pt
    (ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list encUnary).comp hrpeo) hn)
  have hct := computableInPolyTime_buildCliqueTree.comp (hadj.prod hrpeo)
  have hwInt := computableInPolyTime_scaledIntWeights.comp hwt
  have hdp := computableInPolyTime_runCliqueTreeDP.comp (hct.prod hwInt)
  have hrootSol := ComputableInPolyTime.listGetDWithInput
    ((ComputableInPolyTime.snd (encList encNat) (encList encBits)).comp hdp)
    (ComputableInPolyTime.const 0) []
  have hbrMain : ComputableInPolyTime
      (fun inst : WeightedGraphInstance ↦
        (List.range inst.adj.length).map fun u ↦
          ((runCliqueTreeDP (buildCliqueTree inst.adj (findRevPEO inst.adj))
            (scaledIntWeights inst.weights)).2.getD 0 []).getD u false)
      EIn encBits := by
    have hf : ComputableInPolyTime
        (fun p : WeightedGraphInstance × ℕ ↦
          ((runCliqueTreeDP (buildCliqueTree p.1.adj (findRevPEO p.1.adj))
            (scaledIntWeights p.1.weights)).2.getD 0 []).getD p.2 false)
        (encPair EIn encUnary) encBool :=
      ComputableInPolyTime.bitsGetDWithInput (hrootSol.comp (ComputableInPolyTime.fst EIn encUnary))
        (ComputableInPolyTime.snd EIn encUnary) false
    exact ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.unary_range' hn) hf
  have hbrFalse := (ComputableInPolyTime.bitsReplicate false).comp hn
  have hres := ComputableInPolyTime.ite_decide hcond0 (ComputableInPolyTime.const [])
    (ComputableInPolyTime.ite_decide hcondP hbrMain hbrFalse)
  exact hres

/-- **Theorem 1.1 (`thm:alg`) — Polynomial-time computability of `chordalCVDSolve`**: the solver
returning an optimal cluster vertex deletion set runs in polynomial time. -/
theorem computableInPolyTime_chordalCVDSolve :
    ComputableInPolyTime chordalCVDSolve encWeightedGraphInstance encBits := by
  unfold chordalCVDSolve
  have hf : ComputableInPolyTime (fun p : WeightedGraphInstance × Bool ↦ !p.2)
      (encPair encWeightedGraphInstance encBool) encBool :=
    ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd encWeightedGraphInstance encBool)
  exact ComputableInPolyTime.bitsMapWithInput computableInPolyTime_chordalMaxClusterBits hf

/-- **Theorem 1.1 (`thm:alg`) — Polynomial-time computability of `chordalCVDWeight`**: computing
the exact rational optimal deletion weight runs in polynomial time. -/
theorem computableInPolyTime_chordalCVDWeight :
    ComputableInPolyTime chordalCVDWeight encWeightedGraphInstance encRat := by
  unfold chordalCVDWeight
  have hadj := encWeightedGraphInstance_adj_polyTime ComputableInPolyTime.id'
  have hwt := encWeightedGraphInstance_weights_polyTime ComputableInPolyTime.id'
  have hn := (ComputableInPolyTime.length_list encBits).comp hadj
  have hdel := computableInPolyTime_chordalCVDSolve
  have hwInt := computableInPolyTime_scaledIntWeights.comp hwt
  have hitem : ComputableInPolyTime
      (fun q : (List Bool × List ℤ) × ℕ ↦ if q.1.1.getD q.2 false then q.1.2.getD q.2 0 else 0)
      (encPair (encPair encBits (encList encIntBin)) encUnary) encIntBin := by
    have hq1 := ComputableInPolyTime.fst (encPair encBits (encList encIntBin)) encUnary
    have hv := ComputableInPolyTime.snd (encPair encBits (encList encIntBin)) encUnary
    have hdb := (ComputableInPolyTime.fst encBits (encList encIntBin)).comp hq1
    have hwi := (ComputableInPolyTime.snd encBits (encList encIntBin)).comp hq1
    have hcond := decide_eq_true_pt (ComputableInPolyTime.bitsGetDWithInput hdb hv false)
    have hres := ComputableInPolyTime.ite_decide hcond
      (ComputableInPolyTime.listGetDWithInput hwi hv 0) (ComputableInPolyTime.const 0)
    exact hres
  have hnum := ComputableInPolyTime.intBin_sum.comp
    (ComputableInPolyTime.mapWith hitem (hdel.prod hwInt) (ComputableInPolyTime.unary_range' hn))
  have hden := ComputableInPolyTime.intBin_natCast.comp (computableInPolyTime_commonDen.comp hwt)
  have hres := ComputableInPolyTime.rat_divInt' hnum hden
  exact hres

/-- **Theorem 1.1 (`thm:alg`)**: weighted Cluster Vertex Deletion on chordal graphs is solvable in
polynomial time (`chordalCVDLanguage ∈ Cslib.Complexity.P`). -/
theorem chordalCVDLanguage_mem_P :
    chordalCVDLanguage ∈ Cslib.Complexity.P (encPair encWeightedGraphInstance encRat) := by
  rw [Cslib.Complexity.mem_P]
  let decider (p : WeightedGraphInstance × ℚ) : Bool :=
    isWellFormedBool p.1 &&
      ((findRevPEO p.1.adj).length == p.1.adj.length) &&
      decide (chordalCVDWeight p.1 ≤ p.2)
  refine ⟨decider, ?_, ?_⟩
  · have h1 := ComputableInPolyTime.fst encWeightedGraphInstance encRat
    have h2 := ComputableInPolyTime.snd encWeightedGraphInstance encRat
    have hwf := computableInPolyTime_isWellFormedBool.comp h1
    have hadj := encWeightedGraphInstance_adj_polyTime h1
    have hpeo_eq := ComputableInPolyTime.unary_beq
      ((ComputableInPolyTime.length_list encUnary).comp (computableInPolyTime_findRevPEO.comp hadj))
      ((ComputableInPolyTime.length_list encBits).comp hadj)
    have hle := ComputableInPolyTime.rat_le' (computableInPolyTime_chordalCVDWeight.comp h1) h2
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hwf hpeo_eq) hle
  · intro ⟨inst, k⟩
    simp only [chordalCVDLanguage, Set.mem_ofPred_eq, decider, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, isWellFormedBool_iff]
    constructor
    · rintro ⟨hwf, hch, hle⟩
      have hpeo := (findRevPEO_spec hwf.1).1.mp hch
      have hwt := chordalCVDWeight_eq hwf hch
      exact ⟨⟨hwf, hpeo⟩, hwt ▸ hle⟩
    · rintro ⟨⟨hwf, hpeo⟩, hle⟩
      have hch := (findRevPEO_spec hwf.1).1.mpr hpeo
      have hwt := chordalCVDWeight_eq hwf hch
      exact ⟨hwf, hch, hwt ▸ hle⟩

end PolyTimeCertification

end Papers.arxiv_2604_20457

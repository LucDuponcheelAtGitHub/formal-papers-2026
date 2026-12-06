module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prantar Ghosh, Sahil Kuchlous, Shravan
   Mehra, Sagnik Mukhopadhyay, "The Power of the Score Sequence of a Tournament",
   arXiv:2607.15260v1, https://arxiv.org/abs/2607.15260v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Algorithms.Lean.Query.Submodular.ValueQuery
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2607_15260.Defs
public import Papers.arxiv_2607_15260.GraphRecovery
public import Papers.arxiv_2607_15260.Reconstruction
import Papers.arxiv_2607_15260.Characterization
import Papers.arxiv_2607_15260.SparseRecovery
import Batteries.Tactic.Lint
import CslibFrontier.Computability.Streaming.Communication
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sublinear-Model Algorithms and Model Connections

This module formalizes the algorithmic meta-theorems in the graph streaming, directed cut-query,
and two-party communication models from Sections 1, 4, and 5 of Prantar Ghosh, Sahil Kuchlous,
Shravan Mehra, and Sagnik Mukhopadhyay, *The Power of the Score Sequence of a Tournament*
(`arXiv:2607.15260v1`).

## Main definitions

* `Papers.arxiv_2607_15260.IsEdgeStream`: an insert-only edge stream presenting every directed
  arc of a digraph `G` exactly once in arbitrary order.
* `Papers.arxiv_2607_15260.digraphOfArcs`, `arcsToStream`: canonical digraph of an edge subset
  `E : Finset (Fin n × Fin n)` and its canonical duplicate-free arc stream.
* `Papers.arxiv_2607_15260.OneWayProtocol`: deterministic single-round (one-way) two-party
  communication protocol where Alice sends a `b`-bit message and Bob computes the output.
* `Papers.arxiv_2607_15260.tournamentStreamAlg`, `tournamentCutQueryAlg`,
  `tournamentOneWayProtocol`: deterministic single-pass `O(n log n)`-bit streaming, `n`-query
  directed cut-query, and `O(n log n)`-bit one-way communication algorithms for any
  cycle-reversal-invariant tournament problem (**Theorem 1.3**).
* `Papers.arxiv_2607_15260.kCloseStreamAlg`, `kCloseCutQueryAlg`: deterministic
  `O((n + k) log n)`-bit streaming and `O(n + (k + 1) log n)`-query cut-query algorithms for any
  cycle-reversal-invariant problem on `k`-close-to-tournament digraphs (**Corollary 1.5**).
* `Papers.arxiv_2607_15260.generalDigraphCutQueryAlg`: deterministic `O(n²)`-query directed
  cut-query algorithm for any cycle-reversal-invariant digraph problem (foundation for
  **Corollary 1.6**).
* `Papers.arxiv_2607_15260.cutQueryToProtocol`, `randCutQueryToPublicCoin`: deterministic and
  randomized cut-query-to-communication simulations (`O(q log n)` bits for `q` cut queries).

## Main results

* `Papers.arxiv_2607_15260.thm_cycinv_streaming`, `thm_cycinv_cutQuery`,
  `thm_cycinv_communication`: **Theorem 1.3** (`thm:cycinv`).
* `Papers.arxiv_2607_15260.cor_kclose_streaming`, `cor_kclose_cutQuery`,
  `cor_kclose_communication`: **Corollary 1.5** (`cor:kclose`).
* `Papers.arxiv_2607_15260.generalDigraphCutQueryAlg_spec`: `O(n²)` directed cut-query
  correctness for every cycle-reversal-invariant digraph problem.
* `Papers.arxiv_2607_15260.lem_qry_implies_streaming_tournament`,
  `lem_qry_implies_streaming_kclose`: **Lemma 5.1** (`lem:qry-solve-semi-str`).
* `Papers.arxiv_2607_15260.cutQueryToProtocol_depth_le`, `cutQueryToProtocol_run`,
  `randCutQueryToPublicCoin_depth_le`, `randCutQueryToPublicCoin_errorProb_le`:
  cut-query-to-communication reduction used for **Corollary 1.4** lower bounds.
-/

public section

namespace Papers.arxiv_2607_15260

open Finset
open Cslib Cslib.Query Cslib.Streaming Cslib.Communication

section StreamAndPartition

/-- A list of directed arcs `s` is an insert-only edge stream for a digraph `G` on `Fin n` if it
contains no duplicate arcs and lists exactly the arcs of `G`. -/
def IsEdgeStream {n : ℕ} (G : Digraph (Fin n)) (s : List (Fin n × Fin n)) : Prop :=
  s.Nodup ∧ ∀ e : Fin n × Fin n, e ∈ s ↔ G.Adj e.1 e.2

theorem isEdgeStream_iff {n : ℕ} {G : Digraph (Fin n)} {s : List (Fin n × Fin n)} :
    IsEdgeStream G s ↔ s.Nodup ∧ ∀ e : Fin n × Fin n, e ∈ s ↔ G.Adj e.1 e.2 :=
  Iff.rfl

theorem IsEdgeStream.toFinset_eq {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s : List (Fin n × Fin n)} (hs : IsEdgeStream G s) :
    s.toFinset = arcFinset G := by
  ext e
  simp only [List.mem_toFinset, mem_arcFinset]
  exact hs.2 e

theorem IsEdgeStream.length_eq_edgeCount {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s : List (Fin n × Fin n)} (hs : IsEdgeStream G s) :
    s.length = edgeCount G := by
  rw [← List.toFinset_card_of_nodup hs.1, hs.toFinset_eq, card_arcFinset]

theorem IsEdgeStream.length_le_sq {n : ℕ} {G : Digraph (Fin n)}
    {s : List (Fin n × Fin n)} (hs : IsEdgeStream G s) :
    s.length ≤ n * n := by
  classical
  rw [hs.length_eq_edgeCount, ← card_arcFinset]
  calc (arcFinset G).card ≤ (univ : Finset (Fin n × Fin n)).card := card_le_univ _
    _ = n * n := by simp

/-- Digraph on `Fin n` determined by a finite set of directed arcs `E`. -/
@[expose] def digraphOfArcs {n : ℕ} (E : Finset (Fin n × Fin n)) : Digraph (Fin n) where
  Adj u v := (u, v) ∈ E

theorem digraphOfArcs_adj_iff {n : ℕ} (E : Finset (Fin n × Fin n)) (u v : Fin n) :
    (digraphOfArcs E).Adj u v ↔ (u, v) ∈ E :=
  Iff.rfl

instance instDecidableRelDigraphOfArcs {n : ℕ} (E : Finset (Fin n × Fin n)) :
    DecidableRel (digraphOfArcs E).Adj := by
  intro u v
  simp only [digraphOfArcs]
  infer_instance

theorem arcFinset_digraphOfArcs {n : ℕ} (E : Finset (Fin n × Fin n)) :
    arcFinset (digraphOfArcs E) = E := by
  ext e
  rw [mem_arcFinset]
  rfl

/-- Canonical duplicate-free list of all ordered vertex pairs in `Fin n × Fin n`. -/
def allArcPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u, v)

private theorem allArcPairs_nodup (n : ℕ) : (allArcPairs n).Nodup := by
  rw [allArcPairs, List.nodup_flatMap]
  refine ⟨fun u _ => (List.nodup_finRange n).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange n).pairwise_of_forall_ne fun u _ v _ huv x hx1 hx2 => ?_
  simp only [List.mem_map] at hx1 hx2
  rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h2⟩
  exact huv (Prod.mk.inj h2).1.symm

private theorem mem_allArcPairs {n : ℕ} (e : Fin n × Fin n) : e ∈ allArcPairs n := by
  simp [allArcPairs]

/-- Canonical duplicate-free edge stream for a finite arc set `E`. -/
def arcsToStream (n : ℕ) (E : Finset (Fin n × Fin n)) : List (Fin n × Fin n) :=
  (allArcPairs n).filter fun e => decide (e ∈ E)

theorem arcsToStream_isEdgeStream {n : ℕ} (E : Finset (Fin n × Fin n)) :
    IsEdgeStream (digraphOfArcs E) (arcsToStream n E) := by
  refine ⟨(allArcPairs_nodup n).filter _, fun e => ?_⟩
  simp [arcsToStream, mem_allArcPairs, digraphOfArcs]

theorem arcsToStream_length_le {n : ℕ} (E : Finset (Fin n × Fin n)) :
    (arcsToStream n E).length ≤ n * n :=
  (arcsToStream_isEdgeStream E).length_le_sq

theorem arcsToStream_append_isEdgeStream {n : ℕ} {E_A E_B : Finset (Fin n × Fin n)}
    (hdisj : Disjoint E_A E_B) :
    IsEdgeStream (digraphOfArcs (E_A ∪ E_B)) (arcsToStream n E_A ++ arcsToStream n E_B) := by
  have hA := arcsToStream_isEdgeStream E_A; have hB := arcsToStream_isEdgeStream E_B
  refine ⟨List.nodup_append.mpr ⟨hA.1, hB.1, fun e heA e' heB hEq => ?_⟩, fun e => ?_⟩
  · subst hEq; exact disjoint_left.mp hdisj ((hA.2 e).mp heA) ((hB.2 e).mp heB)
  · simp only [List.mem_append, hA.2, hB.2, digraphOfArcs, mem_union]

theorem inCut_digraphOfArcs_union {n : ℕ} {E_A E_B : Finset (Fin n × Fin n)}
    (hdisj : Disjoint E_A E_B) (U : Finset (Fin n)) :
    inCut (digraphOfArcs (E_A ∪ E_B)) U =
      inCut (digraphOfArcs E_A) U + inCut (digraphOfArcs E_B) U := by
  rw [inCut_eq_sum, inCut_eq_sum, inCut_eq_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_; rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_; simp only [digraphOfArcs, mem_union]
  by_cases hA : (u, v) ∈ E_A
  · simp [hA, disjoint_left.mp hdisj hA]
  · by_cases hB : (u, v) ∈ E_B <;> simp [hA, hB]

theorem inCut_le_sq {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (U : Finset (Fin n)) :
    inCut G U ≤ n * n := by
  rw [inCut_eq_sum]
  calc ∑ u ∈ Uᶜ, ∑ v ∈ U, (if G.Adj u v then (1 : ℕ) else 0)
      ≤ ∑ u ∈ Uᶜ, ∑ _v ∈ U, (1 : ℕ) :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => by split_ifs <;> omega
    _ = Uᶜ.card * U.card := by simp
    _ ≤ n * n := Nat.mul_le_mul (by simpa using card_le_univ Uᶜ) (by simpa using card_le_univ U)

end StreamAndPartition

section BitEncodingAndOneWay

/-- Encode a natural number `k < 2 ^ b` into a `b`-bit string via its binary digits. -/
def natToBitString (b k : ℕ) : BitString b :=
  fun i => k.testBit i.1

/-- Decode a `b`-bit string back to a natural number (little-endian). -/
def bitStringToNat : {b : ℕ} → BitString b → ℕ
  | 0, _ => 0
  | _ + 1, s => (if s 0 then 1 else 0) + 2 * bitStringToNat (Fin.tail s)

theorem bitStringToNat_natToBitString {b k : ℕ} (hk : k < 2 ^ b) :
    bitStringToNat (natToBitString b k) = k := by
  induction b generalizing k with
  | zero => simp only [pow_zero] at hk; obtain rfl : k = 0 := (by omega); rfl
  | succ b ih =>
    simp only [bitStringToNat]
    have htail : Fin.tail (natToBitString (b + 1) k) = natToBitString b (k / 2) := by
      funext i; simp [Fin.tail, natToBitString, Nat.testBit_succ]
    rw [htail, ih (by rw [pow_succ'] at hk; omega)]
    have h0 : natToBitString (b + 1) k 0 = decide (k % 2 = 1) := by
      simp [natToBitString, Nat.testBit_zero]
    rw [h0]; by_cases hmod : k % 2 = 1 <;> simp [hmod] <;> omega

/-- A deterministic single-round (one-way) two-party communication protocol of cost `b` bits:
Alice sends `aliceMsg x : BitString b` to Bob, who computes the output `bobOut msg y : β`. -/
structure OneWayProtocol (X Y β : Type*) (b : ℕ) where
  /-- Alice's `b`-bit message function. -/
  aliceMsg : X → BitString b
  /-- Bob's local output function given Alice's message and Bob's input. -/
  bobOut : BitString b → Y → β

/-- Output of a deterministic one-way protocol on inputs `(x, y)`. -/
def OneWayProtocol.run {X Y β : Type*} {b : ℕ} (P : OneWayProtocol X Y β b) (x : X) (y : Y) : β :=
  P.bobOut (P.aliceMsg x) y

/-- Convert a Boolean one-way protocol of cost `b` into a `Cslib.Communication.Protocol` of depth
at most `b + 1` (Alice sends `b` bits; Bob announces the Boolean answer). -/
def OneWayProtocol.toBoolProtocol {X Y : Type*} {b : ℕ} (P : OneWayProtocol X Y Bool b) :
    Protocol X Y Bool :=
  Protocol.aliceSend b P.aliceMsg fun msg =>
    Protocol.bob (P.bobOut msg) (Protocol.output false) (Protocol.output true)

theorem OneWayProtocol.run_toBoolProtocol {X Y : Type*} {b : ℕ} (P : OneWayProtocol X Y Bool b)
    (x : X) (y : Y) : P.toBoolProtocol.run x y = P.run x y := by
  simp only [toBoolProtocol, Protocol.run_aliceSend, Protocol.run_bob, Protocol.run_output, run]
  cases P.bobOut (P.aliceMsg x) y <;> rfl

theorem OneWayProtocol.depth_toBoolProtocol_le {X Y : Type*} {b : ℕ}
    (P : OneWayProtocol X Y Bool b) : P.toBoolProtocol.depth ≤ b + 1 := by
  change (Protocol.aliceSend b P.aliceMsg fun msg =>
    Protocol.bob (P.bobOut msg) (Protocol.output false) (Protocol.output true)).depth ≤ b + 1
  exact Protocol.depth_aliceSend_le fun _ => by simp [Protocol.depth]

/-- Convert any deterministic streaming algorithm `A` using at most `b` bits on streams of length
at most `m` into a deterministic single-round `OneWayProtocol` of cost `b` bits. -/
noncomputable def streamingToOneWay {σ α β X Y : Type*} (A : Streaming.Algorithm σ α β)
    {m b : ℕ} (hA : A.SpaceLE m b) (u : X → List α) (v : Y → List α) :
    OneWayProtocol X Y β b :=
  have : Nonempty σ := ⟨A.init⟩
  let enc := hA.choose
  { aliceMsg := fun x => enc (A.state (u x))
    bobOut := fun msg y =>
      A.output (A.stateFrom (Function.invFunOn enc (A.reachable m) msg) (v y)) }

theorem streamingToOneWay_run {σ α β X Y : Type*} (A : Streaming.Algorithm σ α β)
    {m b : ℕ} (hA : A.SpaceLE m b) (u : X → List α) (v : Y → List α)
    {x : X} (hx : (u x).length ≤ m) (y : Y) :
    (streamingToOneWay A hA u v).run x y = A.run (u x ++ v y) := by
  have : Nonempty σ := ⟨A.init⟩
  have hdec : Function.invFunOn hA.choose (A.reachable m) (hA.choose (A.state (u x))) =
      A.state (u x) :=
    hA.choose_spec.leftInvOn_invFunOn (A.state_mem_reachable hx)
  simp only [streamingToOneWay, OneWayProtocol.run, hdec, Algorithm.run, Algorithm.state_append]

end BitEncodingAndOneWay

section Theorem1_3

/-- Clamped indegree counter state for single-pass streaming on `Fin n`: stores `min n (count v)`
for each vertex `v : Fin n` in `n * (Nat.log 2 n + 1)` bits. -/
def inDegStreamUpdate {n : ℕ} (c : Fin n → Fin (n + 1)) (e : Fin n × Fin n) :
    Fin n → Fin (n + 1) :=
  Function.update c e.2 ⟨min n ((c e.2).1 + 1), by omega⟩

private theorem inDegStream_foldl_eq {n : ℕ} (s : List (Fin n × Fin n)) (v : Fin n) :
    ((s.foldl inDegStreamUpdate (fun _ => ⟨0, by omega⟩)) v).1 =
      min n (s.countP fun e => decide (e.2 = v)) := by
  have haux : ∀ (s : List (Fin n × Fin n)) (c : Fin n → Fin (n + 1)),
      ((s.foldl inDegStreamUpdate c) v).1 =
        min n ((c v).1 + s.countP fun e => decide (e.2 = v)) := by
    intro s
    induction s with
    | nil =>
      intro c
      simp only [List.foldl_nil, List.countP_nil, add_zero]
      exact (Nat.min_eq_right (Nat.le_of_lt_succ (c v).2)).symm
    | cons e rest ih =>
      intro c
      simp only [List.foldl_cons, List.countP_cons, ih]
      by_cases hv : e.2 = v
      · subst hv
        simp only [inDegStreamUpdate, Function.update_self, decide_true, ↓reduceIte]
        omega
      · have hne : v ≠ e.2 := Ne.symm hv
        simp [inDegStreamUpdate, Function.update_of_ne hne, hv]
  simpa using haux s (fun _ => ⟨0, by omega⟩)

private theorem countP_eq_inDeg_of_isEdgeStream {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s : List (Fin n × Fin n)} (hs : IsEdgeStream G s) (v : Fin n) :
    (s.countP fun e => decide (e.2 = v)) = inDeg G v := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hs.1.filter _),
    inDeg_eq_card_filter]
  refine card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
    have hadj : G.Adj e.1 e.2 := (hs.2 e).mp he.1
    rw [he.2] at hadj
    simpa using hadj
  · intro e₁ he₁ e₂ he₂ h1
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he₁ he₂
    exact Prod.ext h1 (he₁.2.trans he₂.2.symm)
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    refine ⟨(u, v), ?_, rfl⟩
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨(hs.2 (u, v)).mpr hu, trivial⟩

/-- Evaluate a digraph problem `P` on the digraph reconstructed from `(S, d)` via an arbitrary
max-flow solver `flowSolver` (returning `default` if the equivalence class is empty). -/
def solveOnSkelInDegWith {n : ℕ} {β : Type*}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (P : Digraph (Fin n) → β) (default : β)
    (S : Skeleton (Fin n)) (d : Fin n → ℕ) : β :=
  match reconstructDigraphWith flowSolver S d with
  | some G' => P G'
  | none => default

/-- Evaluate a digraph problem `P` on the digraph reconstructed from `(S, d)` (returning `default`
if the equivalence class is empty). -/
def solveOnSkelInDeg {n : ℕ} {β : Type*} (P : Digraph (Fin n) → β) (default : β)
    (S : Skeleton (Fin n)) (d : Fin n → ℕ) : β :=
  solveOnSkelInDegWith (fun N => (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense N).flow)
    P default S d

/-- Evaluate a tournament problem `P` on the tournament reconstructed from score sequence `d`
via an arbitrary max-flow solver `flowSolver` (returning `default` if `d` is not graphical). -/
def solveOnTournamentInDegWith {n : ℕ} {β : Type*}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (P : Digraph (Fin n) → β) (default : β) (d : Fin n → ℕ) : β :=
  solveOnSkelInDegWith flowSolver P default (completeSkeleton (Fin n)) d

/-- Evaluate a tournament problem `P` on the tournament reconstructed from score sequence `d`
(returning `default` if `d` is not graphical). -/
def solveOnTournamentInDeg {n : ℕ} {β : Type*} (P : Digraph (Fin n) → β) (default : β)
    (d : Fin n → ℕ) : β :=
  match reconstructTournament d with
  | some T' => P T'
  | none => default

theorem solveOnSkelInDegWith_correct {n : ℕ} {β : Type*}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (P : Digraph (Fin n) → β) (default : β) (hP : IsCycleReversalInvariant P)
    (G : Digraph (Fin n)) [DecidableRel G.Adj] (hG : IsLoopless G)
    (hmax : (flowSolver (demandNetwork (skeleton G) (inDeg G))).IsMaxFlow) :
    solveOnSkelInDegWith flowSolver P default (skeleton G) (inDeg G) = P G := by
  classical
  have hne : (EquivClass (skeleton G) (inDeg G)).Nonempty :=
    ⟨G, (mem_equivClass_iff _ _ G).mpr ⟨hG, rfl, rfl⟩⟩
  have hsome :=
    (reconstructDigraphWith_isSome_iff flowSolver (skeleton G) (inDeg G) hmax).mpr hne
  rcases Option.isSome_iff_exists.mp hsome with ⟨G', hG'⟩
  have hmem := (mem_equivClass_iff _ _ G').mp (reconstructDigraphWith_mem_equivClass hG')
  have hequiv : SkelIndegEquiv G' G := ⟨hmem.1, hG, hmem.2.1, hmem.2.2⟩
  have hcrev : CycleReversible G' G := (skelIndegEquiv_iff_cycleReversible hmem.1).mp hequiv
  have hclosed :
      ∀ ⦃H₁ H₂ : Digraph (Fin n)⦄, IsLoopless H₁ → ReversesCycle H₁ H₂ → IsLoopless H₂ :=
    fun _ _ h1 hr => (reversesCycle_skelIndegEquiv h1 hr).loopless₂
  simp [solveOnSkelInDegWith, hG', hP.of_cycleReversible hclosed hmem.1 hcrev]

private theorem solveOnSkelInDeg_correct {n : ℕ} {β : Type*} (P : Digraph (Fin n) → β)
    (default : β) (hP : IsCycleReversalInvariant P)
    (G : Digraph (Fin n)) [DecidableRel G.Adj] (hG : IsLoopless G) :
    solveOnSkelInDeg P default (skeleton G) (inDeg G) = P G :=
  solveOnSkelInDegWith_correct _ P default hP G hG
    (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense_correct
      (demandNetwork_s_ne_t (skeleton G) (inDeg G))).1

theorem solveOnTournamentInDegWith_correct {n : ℕ} {β : Type*}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (P : Digraph (Fin n) → β) (default : β)
    (hP : IsCycleReversalInvariantOn {T | IsTournament T} P)
    (T : Digraph (Fin n)) [DecidableRel T.Adj] (hT : IsTournament T)
    (hmax : (flowSolver (demandNetwork (completeSkeleton (Fin n)) (inDeg T))).IsMaxFlow) :
    solveOnTournamentInDegWith flowSolver P default (inDeg T) = P T := by
  classical
  have hskel := ((isTournament_iff_skeleton_eq_complete T).mp hT).2
  have hne : (EquivClass (completeSkeleton (Fin n)) (inDeg T)).Nonempty :=
    ⟨T, (mem_equivClass_iff _ _ T).mpr ⟨hT.loopless, hskel, rfl⟩⟩
  have hsome := (reconstructDigraphWith_isSome_iff flowSolver
    (completeSkeleton (Fin n)) (inDeg T) hmax).mpr hne
  rcases Option.isSome_iff_exists.mp hsome with ⟨T', hT'⟩
  have hmem := (mem_equivClass_iff _ _ T').mp (reconstructDigraphWith_mem_equivClass hT')
  have hT'tour : IsTournament T' :=
    (isTournament_iff_skeleton_eq_complete T').mpr ⟨hmem.1, hmem.2.1⟩
  have hcrev : CycleReversible T' T :=
    (tournament_inDeg_eq_iff_cycleReversible hT'tour hT).mp hmem.2.2
  have hclosed :
      ∀ ⦃H₁ H₂ : Digraph (Fin n)⦄, IsTournament H₁ → ReversesCycle H₁ H₂ → IsTournament H₂ := by
    intro H₁ H₂ h1 hr
    have heq := reversesCycle_skelIndegEquiv h1.loopless hr
    have hs1 := ((isTournament_iff_skeleton_eq_complete H₁).mp h1).2
    exact (isTournament_iff_skeleton_eq_complete H₂).mpr
      ⟨heq.loopless₂, heq.skeleton_eq.symm.trans hs1⟩
  simp [solveOnTournamentInDegWith, solveOnSkelInDegWith, hT',
    hP.of_cycleReversible hclosed hT'tour hcrev]

private theorem solveOnTournamentInDeg_correct {n : ℕ} {β : Type*} (P : Digraph (Fin n) → β)
    (default : β) (hP : IsCycleReversalInvariantOn {T | IsTournament T} P)
    (T : Digraph (Fin n)) [DecidableRel T.Adj] (hT : IsTournament T) :
    solveOnTournamentInDeg P default (inDeg T) = P T := by
  obtain ⟨T', hrec, hEq⟩ := solve_from_tournament_inDeg hP hT
  simp [solveOnTournamentInDeg, hrec, hEq]

/-- Single-pass deterministic streaming algorithm for **Theorem 1.3** (`thm:cycinv`, parametric
black-box max-flow form): maintains the clamped indegree vector of `Fin n` in
`n * (Nat.log 2 n + 1)` bits (`O(n log n)` bits), then invokes `flowSolver` once on
`demandNetwork (completeSkeleton (Fin n)) d`, orients the residual graph, and evaluates `P`. -/
def tournamentStreamAlgWith (n : ℕ) {β : Type*}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (P : Digraph (Fin n) → β) (default : β) :
    Streaming.Algorithm (Fin n → Fin (n + 1)) (Fin n × Fin n) β where
  init := fun _ => ⟨0, by omega⟩
  update := inDegStreamUpdate
  output c := solveOnTournamentInDegWith flowSolver P default (fun v => (c v).1)

/-- Single-pass deterministic streaming algorithm for **Theorem 1.3** (`thm:cycinv`): maintains the
clamped indegree vector of `Fin n` in `n * (Nat.log 2 n + 1)` bits (`O(n log n)` bits), then
reconstructs a tournament with the same score sequence and runs `P`. -/
def tournamentStreamAlg (n : ℕ) {β : Type*} (P : Digraph (Fin n) → β) (default : β) :
    Streaming.Algorithm (Fin n → Fin (n + 1)) (Fin n × Fin n) β :=
  tournamentStreamAlgWith n (fun N => (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense N).flow)
    P default

/-- Space bound for `tournamentStreamAlgWith`: at most `n * (Nat.log 2 n + 1)` bits (`O(n log n)`),
independent of stream length and of `flowSolver`. -/
theorem tournamentStreamAlgWith_spaceLE (n : ℕ) {β : Type*}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (P : Digraph (Fin n) → β) (default : β) (m : ℕ) :
    (tournamentStreamAlgWith n flowSolver P default).SpaceLE m (n * (Nat.log 2 n + 1)) := by
  refine Algorithm.spaceLE_of_card_le ?_
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h1 : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := by
    by_cases hn : n = 0
    · subst hn; decide
    · exact Nat.lt_pow_succ_log_self (by decide) n
  calc (n + 1) ^ n ≤ (2 ^ (Nat.log 2 n + 1)) ^ n := Nat.pow_le_pow_left h1 n
    _ = 2 ^ (n * (Nat.log 2 n + 1)) := by rw [← pow_mul, mul_comm]

/-- Space bound for `tournamentStreamAlg`: at most `n * (Nat.log 2 n + 1)` bits (`O(n log n)`),
independent of stream length. -/
theorem tournamentStreamAlg_spaceLE (n : ℕ) {β : Type*} (P : Digraph (Fin n) → β)
    (default : β) (m : ℕ) :
    (tournamentStreamAlg n P default).SpaceLE m (n * (Nat.log 2 n + 1)) :=
  tournamentStreamAlgWith_spaceLE n _ P default m

/-- **Theorem 1.3 (`thm:cycinv`, Streaming, parametric max-flow form)**: given any exact max-flow
solver `flowSolver` on `demandNetwork (completeSkeleton (Fin n)) (inDeg T)` (with `n + 2` vertices
and at most `n * (n - 1) + n` positive-capacity arcs), `tournamentStreamAlgWith` solves `P` in a
single pass using `n * (Nat.log 2 n + 1)` bits (`O(n log n)`). -/
theorem thm_cycinv_streaming_with (n : ℕ) {β : Type*}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (P : Digraph (Fin n) → β) (default : β)
    (hinv : IsCycleReversalInvariantOn {T | IsTournament T} P)
    (hmax : ∀ (T : Digraph (Fin n)) [DecidableRel T.Adj], IsTournament T →
      (flowSolver (demandNetwork (completeSkeleton (Fin n)) (inDeg T))).IsMaxFlow) :
    (∀ m : ℕ, (tournamentStreamAlgWith n flowSolver P default).SpaceLE m
      (n * (Nat.log 2 n + 1))) ∧
    ∀ (T : Digraph (Fin n)) [DecidableRel T.Adj] (s : List (Fin n × Fin n)),
      IsTournament T → IsEdgeStream T s →
      (tournamentStreamAlgWith n flowSolver P default).run s = P T := by
  refine ⟨tournamentStreamAlgWith_spaceLE n flowSolver P default, fun T _ s hT hs => ?_⟩
  have hdeg : (fun v : Fin n =>
      (((tournamentStreamAlgWith n flowSolver P default).state s) v).1) = inDeg T := by
    funext v
    change ((s.foldl inDegStreamUpdate (fun _ => ⟨0, by omega⟩)) v).1 = inDeg T v
    rw [inDegStream_foldl_eq, countP_eq_inDeg_of_isEdgeStream hs v]
    have hle : inDeg T v ≤ n := by
      rw [inDeg_eq_card_filter]
      simpa using card_le_univ (univ.filter fun u : Fin n => T.Adj u v)
    exact Nat.min_eq_right hle
  change solveOnTournamentInDegWith flowSolver P default
    (fun v : Fin n => (((tournamentStreamAlgWith n flowSolver P default).state s) v).1) = P T
  rw [hdeg]
  exact solveOnTournamentInDegWith_correct flowSolver P default hinv T hT (hmax T hT)

/-- **Theorem 1.3 (`thm:cycinv`, Streaming)**: any cycle-reversal-invariant tournament problem `P`
is solved deterministically in a single pass using `n * (Nat.log 2 n + 1)` bits (`O(n log n)`). -/
theorem thm_cycinv_streaming (n : ℕ) {β : Type*} (P : Digraph (Fin n) → β) (default : β)
    (hinv : IsCycleReversalInvariantOn {T | IsTournament T} P) :
    (∀ m : ℕ, (tournamentStreamAlg n P default).SpaceLE m (n * (Nat.log 2 n + 1))) ∧
    ∀ (T : Digraph (Fin n)) [DecidableRel T.Adj] (s : List (Fin n × Fin n)),
      IsTournament T → IsEdgeStream T s → (tournamentStreamAlg n P default).run s = P T :=
  thm_cycinv_streaming_with n
    (fun N => (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense N).flow) P default hinv fun T _ _ =>
      (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense_correct
        (demandNetwork_s_ne_t (completeSkeleton (Fin n)) (inDeg T))).1

/-- Query `inCut G {v}` for every vertex `v ∈ vs` to obtain `inDeg G`. -/
def queryInDegrees (n : ℕ) : List (Fin n) → FreeM (ValueQuery (Fin n) ℕ) (Fin n → ℕ)
  | [] => pure (fun _ => 0)
  | v :: vs => do
    let d ← queryInDegrees n vs
    let c ← ValueQuery.ask {v}
    pure (Function.update d v c)

private theorem queryInDegrees_spec {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hG : IsLoopless G) (vs : List (Fin n)) :
    (∀ v ∈ vs, (queryInDegrees n vs).eval (ValueQuery.oracleOf (inCut G)) v = inDeg G v) ∧
    (queryInDegrees n vs).countQueries (ValueQuery.oracleOf (inCut G)) = vs.length := by
  induction vs with
  | nil => simp [queryInDegrees, FreeM.eval_pure, FreeM.countQueries_pure]
  | cons v rest ih =>
    simp only [queryInDegrees, FreeM.eval_bind, FreeM.eval_pure, ValueQuery.eval_ask,
      ValueQuery.oracleOf_value, FreeM.countQueries_bind, FreeM.countQueries_pure,
      ValueQuery.countQueries_ask, List.length_cons]
    refine ⟨fun w hw => ?_, by omega⟩
    rcases List.mem_cons.mp hw with rfl | hmem
    · simp [inCut_singleton G hG]
    · by_cases hEq : w = v
      · subst hEq; simp [inCut_singleton G hG]
      · rw [Function.update_of_ne hEq]; exact ih.1 w hmem

/-- Parametric directed cut-query algorithm for **Theorem 1.3** (`thm:cycinv`): makes `n`
singleton cut queries to learn `inDeg T`, then invokes `solveOnTournamentInDegWith flowSolver`. -/
def tournamentCutQueryAlgWith (n : ℕ) {β : Type}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (P : Digraph (Fin n) → β) (default : β) :
    FreeM (ValueQuery (Fin n) ℕ) β := do
  let d ← queryInDegrees n (List.finRange n)
  pure (solveOnTournamentInDegWith flowSolver P default d)

/-- Deterministic directed cut-query algorithm for **Theorem 1.3** (`thm:cycinv`): makes exactly `n`
singleton cut queries to learn `inDeg T`, reconstructs a tournament with the same score sequence,
and evaluates `P`. -/
def tournamentCutQueryAlg (n : ℕ) {β : Type} (P : Digraph (Fin n) → β) (default : β) :
    FreeM (ValueQuery (Fin n) ℕ) β :=
  tournamentCutQueryAlgWith n
    (fun N => (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense N).flow) P default

/-- **Theorem 1.3 (`thm:cycinv`, Cut-Query, parametric max-flow form)**: any
cycle-reversal-invariant tournament problem `P` is solved in `n` directed cut queries plus one call
to `flowSolver`. -/
theorem thm_cycinv_cutQuery_with (n : ℕ) {β : Type}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (P : Digraph (Fin n) → β) (default : β)
    (hinv : IsCycleReversalInvariantOn {T | IsTournament T} P)
    (T : Digraph (Fin n)) [DecidableRel T.Adj] (hT : IsTournament T)
    (hmax : (flowSolver (demandNetwork (completeSkeleton (Fin n)) (inDeg T))).IsMaxFlow) :
    (tournamentCutQueryAlgWith n flowSolver P default).eval (ValueQuery.oracleOf (inCut T)) = P T ∧
    (tournamentCutQueryAlgWith n flowSolver P default).countQueries
      (ValueQuery.oracleOf (inCut T)) = n := by
  have hq := queryInDegrees_spec T hT.loopless (List.finRange n)
  have hd : (queryInDegrees n (List.finRange n)).eval (ValueQuery.oracleOf (inCut T)) =
      inDeg T := by
    funext v; exact hq.1 v (List.mem_finRange v)
  simp only [tournamentCutQueryAlgWith, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
    FreeM.countQueries_pure, hd, hq.2, List.length_finRange, add_zero]
  exact ⟨solveOnTournamentInDegWith_correct flowSolver P default hinv T hT hmax, trivial⟩

/-- **Theorem 1.3 (`thm:cycinv`, Cut-Query)**: any cycle-reversal-invariant tournament problem `P`
is solved deterministically using exactly `n` directed cut queries. -/
theorem thm_cycinv_cutQuery (n : ℕ) {β : Type} (P : Digraph (Fin n) → β) (default : β)
    (hinv : IsCycleReversalInvariantOn {T | IsTournament T} P)
    (T : Digraph (Fin n)) [DecidableRel T.Adj] (hT : IsTournament T) :
    (tournamentCutQueryAlg n P default).eval (ValueQuery.oracleOf (inCut T)) = P T ∧
    (tournamentCutQueryAlg n P default).countQueries (ValueQuery.oracleOf (inCut T)) = n :=
  thm_cycinv_cutQuery_with n
    (fun N => (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense N).flow) P default hinv T hT
    (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense_correct
      (demandNetwork_s_ne_t (completeSkeleton (Fin n)) (inDeg T))).1

/-- Parametric single-round `O(n log n)`-bit one-way communication protocol for **Theorem 1.3**
(`thm:cycinv`). -/
noncomputable def tournamentOneWayProtocolWith (n : ℕ) {β : Type*}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (P : Digraph (Fin n) → β) (default : β) :
    OneWayProtocol (Finset (Fin n × Fin n)) (Finset (Fin n × Fin n)) β
      (n * (Nat.log 2 n + 1)) :=
  streamingToOneWay (tournamentStreamAlgWith n flowSolver P default)
    (tournamentStreamAlgWith_spaceLE n flowSolver P default (n * n))
    (arcsToStream n) (arcsToStream n)

/-- Deterministic single-round `O(n log n)`-bit one-way communication protocol for
**Theorem 1.3** (`thm:cycinv`). -/
noncomputable def tournamentOneWayProtocol (n : ℕ) {β : Type*}
    (P : Digraph (Fin n) → β) (default : β) :
    OneWayProtocol (Finset (Fin n × Fin n)) (Finset (Fin n × Fin n)) β
      (n * (Nat.log 2 n + 1)) :=
  tournamentOneWayProtocolWith n
    (fun N => (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense N).flow) P default

/-- **Theorem 1.3 (`thm:cycinv`, Two-Party Communication, parametric max-flow form)**: any
cycle-reversal-invariant tournament problem `P` has a deterministic `n * (Nat.log 2 n + 1)`-bit
one-way communication protocol invoking `flowSolver` once. -/
theorem thm_cycinv_communication_with (n : ℕ) {β : Type*}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (P : Digraph (Fin n) → β) (default : β)
    (hinv : IsCycleReversalInvariantOn {T | IsTournament T} P)
    (hmax : ∀ (T : Digraph (Fin n)) [DecidableRel T.Adj], IsTournament T →
      (flowSolver (demandNetwork (completeSkeleton (Fin n)) (inDeg T))).IsMaxFlow)
    (E_A E_B : Finset (Fin n × Fin n)) (hdisj : Disjoint E_A E_B)
    (hT : IsTournament (digraphOfArcs (E_A ∪ E_B))) :
    (tournamentOneWayProtocolWith n flowSolver P default).run E_A E_B =
      P (digraphOfArcs (E_A ∪ E_B)) := by
  rw [tournamentOneWayProtocolWith, streamingToOneWay_run _ _ _ _ (arcsToStream_length_le E_A)]
  exact (thm_cycinv_streaming_with n flowSolver P default hinv hmax).2
    (digraphOfArcs (E_A ∪ E_B))
    (arcsToStream n E_A ++ arcsToStream n E_B) hT (arcsToStream_append_isEdgeStream hdisj)

/-- **Theorem 1.3 (`thm:cycinv`, Two-Party Communication)**: any cycle-reversal-invariant
tournament problem `P` has a deterministic single-round one-way communication protocol of cost
`n * (Nat.log 2 n + 1)` bits (`O(n log n)` bits). -/
theorem thm_cycinv_communication (n : ℕ) {β : Type*} (P : Digraph (Fin n) → β) (default : β)
    (hinv : IsCycleReversalInvariantOn {T | IsTournament T} P)
    (E_A E_B : Finset (Fin n × Fin n)) (hdisj : Disjoint E_A E_B)
    (hT : IsTournament (digraphOfArcs (E_A ∪ E_B))) :
    (tournamentOneWayProtocol n P default).run E_A E_B = P (digraphOfArcs (E_A ∪ E_B)) :=
  thm_cycinv_communication_with n
    (fun N => (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense N).flow) P default hinv
    (fun T _ _ => (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense_correct
      (demandNetwork_s_ne_t (completeSkeleton (Fin n)) (inDeg T))).1) E_A E_B hdisj hT

end Theorem1_3

section Corollary1_5

/-- Canonical flat index of an ordered vertex pair `(u, v)` inside `Fin (n * n)`. -/
def pairIdx {n : ℕ} (u v : Fin n) : Fin (n * n) :=
  ⟨u.1 * n + v.1, by nlinarith [u.2, v.2]⟩

private theorem pairIdx_inj {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n}
    (h : pairIdx u₁ v₁ = pairIdx u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hval : u₁.1 * n + v₁.1 = u₂.1 * n + v₂.1 := congrArg Fin.val h
  have hu1 : u₁.1 = (u₁.1 * n + v₁.1) / n := by
    have hn : 0 < n := by omega
    rw [Nat.add_div_of_dvd_right (dvd_mul_left n u₁.1), Nat.mul_div_cancel _ hn,
      Nat.div_eq_of_lt v₁.2, add_zero]
  have hu2 : u₂.1 = (u₂.1 * n + v₂.1) / n := by
    have hn : 0 < n := by omega
    rw [Nat.add_div_of_dvd_right (dvd_mul_left n u₂.1), Nat.mul_div_cancel _ hn,
      Nat.div_eq_of_lt v₂.2, add_zero]
  have hu : u₁.1 = u₂.1 := by rw [hu1, hval, ← hu2]
  have hv : v₁.1 = v₂.1 := by nlinarith
  exact ⟨Fin.ext hu, Fin.ext hv⟩

/-- Canonical unordered-pair coordinate `pairIdx (min u v) (max u v)`. -/
def unorderedPairIdx {n : ℕ} (u v : Fin n) : Fin (n * n) :=
  if u < v then pairIdx u v else pairIdx v u

/-- Indicator vector of all strictly ordered pairs `u < v` in `Fin (n * n)`. -/
def allPairsVec (n : ℕ) : Fin (n * n) → ℤ :=
  fun idx =>
    if ∃ u v : Fin n, u < v ∧ pairIdx u v = idx then 1 else 0

/-- Missing-pair indicator vector for a digraph `G`: `1` at `pairIdx u v` (`u < v`) when neither
`u → v` nor `v → u` is present in `G`, and `0` elsewhere. -/
def missingPairVec {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] : Fin (n * n) → ℤ :=
  fun idx =>
    if ∃ u v : Fin n, u < v ∧ pairIdx u v = idx ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u then 1 else 0

/-- Convert a recovered missing-pair vector `x : Fin (n * n) → ℤ` into a `Skeleton (Fin n)` where
missing pairs have multiplicity `0` and present unordered pairs have multiplicity `1`. -/
def skeletonOfMissingVec {n : ℕ} (x : Fin (n * n) → ℤ) : Skeleton (Fin n) where
  mult u v :=
    if u = v then 0 else if x (unorderedPairIdx u v) = 0 then 1 else 0
  symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · rcases lt_or_gt_of_ne huv with hlt | hgt
      · have hnot : ¬ v < u := not_lt_of_gt hlt
        simp [huv, Ne.symm huv, unorderedPairIdx, hlt, hnot]
      · have hnot : ¬ u < v := not_lt_of_gt hgt
        simp [huv, Ne.symm huv, unorderedPairIdx, hgt, hnot]
  loopless v := by simp
  le_two u v := by split_ifs <;> omega

private theorem skeletonOfMissingVec_eq {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hG : IsLoopless G) (hno2 : ∀ u v, ¬ (G.Adj u v ∧ G.Adj v u)) :
    skeletonOfMissingVec (missingPairVec G) = skeleton G := by
  ext u v
  simp only [skeletonOfMissingVec, skeleton_mult_of_isLoopless G hG]
  by_cases huv : u = v
  · subst huv; simp [hG.irrefl u]
  · simp only [huv, ↓reduceIte]
    have hmiss : missingPairVec G (unorderedPairIdx u v) = 0 ↔ G.Adj u v ∨ G.Adj v u := by
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · simp only [unorderedPairIdx, hlt, ↓reduceIte, missingPairVec]
        constructor
        · intro h0
          by_contra hnor
          push Not at hnor
          have hex : ∃ a b : Fin n, a < b ∧ pairIdx a b = pairIdx u v ∧ ¬ G.Adj a b ∧ ¬ G.Adj b a :=
            ⟨u, v, hlt, rfl, hnor.1, hnor.2⟩
          simp [hex] at h0
        · intro hor
          have hnex : ¬ ∃ a b : Fin n,
              a < b ∧ pairIdx a b = pairIdx u v ∧ ¬ G.Adj a b ∧ ¬ G.Adj b a := by
            rintro ⟨a, b, _, heq, h1, h2⟩
            rcases pairIdx_inj heq with ⟨rfl, rfl⟩
            rcases hor with h | h <;> contradiction
          simp [hnex]
      · have hnot : ¬ u < v := not_lt_of_gt hgt
        simp only [unorderedPairIdx, hnot, ↓reduceIte, missingPairVec]
        constructor
        · intro h0
          by_contra hnor
          push Not at hnor
          have hex : ∃ a b : Fin n, a < b ∧ pairIdx a b = pairIdx v u ∧ ¬ G.Adj a b ∧ ¬ G.Adj b a :=
            ⟨v, u, hgt, rfl, hnor.2, hnor.1⟩
          simp [hex] at h0
        · intro hor
          have hnex : ¬ ∃ a b : Fin n,
              a < b ∧ pairIdx a b = pairIdx v u ∧ ¬ G.Adj a b ∧ ¬ G.Adj b a := by
            rintro ⟨a, b, _, heq, h1, h2⟩
            rcases pairIdx_inj heq with ⟨rfl, rfl⟩
            rcases hor with h | h <;> contradiction
          simp [hnex]
    have h2 := hno2 u v
    by_cases h1 : G.Adj u v <;> by_cases h2' : G.Adj v u
    · exact absurd ⟨h1, h2'⟩ h2
    · have hm : missingPairVec G (unorderedPairIdx u v) = 0 := hmiss.mpr (.inl h1)
      simp [hm, h1, h2']
    · have hm : missingPairVec G (unorderedPairIdx u v) = 0 := hmiss.mpr (.inr h2')
      simp [hm, h1, h2']
    · have hm : missingPairVec G (unorderedPairIdx u v) ≠ 0 := by
        intro hc; rcases hmiss.mp hc with h | h <;> contradiction
      simp [hm, h1, h2']

private theorem missingPairVec_abs_le_one {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin (n * n)) : |missingPairVec G i| ≤ (1 : ℕ) := by
  simp only [missingPairVec]
  split_ifs <;> norm_num

private theorem vecSupport_missingPairVec_card {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    (vecSupport (missingPairVec G)).card = simpleEdgeCount (missingEdgesGraph G) := by
  have h2 := (skeletonOfSimpleGraph (missingEdgesGraph G)).two_mul_edgeCount
  have hsum : ∑ u : Fin n, (skeletonOfSimpleGraph (missingEdgesGraph G)).deg u =
      2 * (vecSupport (missingPairVec G)).card := by
    simp only [Skeleton.deg_eq_sum, skeletonOfSimpleGraph_mult]
    have hcard_lt : (vecSupport (missingPairVec G)).card =
        (univ.filter fun p : Fin n × Fin n =>
          p.1 < p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1).card := by
      refine card_bij (fun idx hidx => ?_) ?_ ?_ ?_
      · classical
        have hmem : missingPairVec G idx ≠ 0 := mem_vecSupport_iff.mp hidx
        have hex : ∃ u v : Fin n, u < v ∧ pairIdx u v = idx ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u := by
          by_contra h
          simp [missingPairVec, h] at hmem
        exact (hex.choose, hex.choose_spec.choose)
      · intro idx hidx
        classical
        have hmem : missingPairVec G idx ≠ 0 := mem_vecSupport_iff.mp hidx
        have hex : ∃ u v : Fin n, u < v ∧ pairIdx u v = idx ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u := by
          by_contra h
          simp [missingPairVec, h] at hmem
        have hs := hex.choose_spec.choose_spec
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨hs.1, hs.2.2.1, hs.2.2.2⟩
      · intro i₁ hi₁ i₂ hi₂ hEq
        classical
        have h1 : missingPairVec G i₁ ≠ 0 := mem_vecSupport_iff.mp hi₁
        have h2' : missingPairVec G i₂ ≠ 0 := mem_vecSupport_iff.mp hi₂
        have hex1 : ∃ u v : Fin n, u < v ∧ pairIdx u v = i₁ ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u := by
          by_contra h; simp [missingPairVec, h] at h1
        have hex2 : ∃ u v : Fin n, u < v ∧ pairIdx u v = i₂ ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u := by
          by_contra h; simp [missingPairVec, h] at h2'
        have heq1 := hex1.choose_spec.choose_spec.2.1
        have heq2 := hex2.choose_spec.choose_spec.2.1
        have hpair := congrArg (fun p : Fin n × Fin n => pairIdx p.1 p.2) hEq
        exact heq1.symm.trans (hpair.trans heq2)
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        have hmem : pairIdx p.1 p.2 ∈ vecSupport (missingPairVec G) := by
          rw [mem_vecSupport_iff]
          have hex : ∃ u v : Fin n, u < v ∧ pairIdx u v = pairIdx p.1 p.2 ∧
              ¬ G.Adj u v ∧ ¬ G.Adj v u := ⟨p.1, p.2, hp.1, rfl, hp.2.1, hp.2.2⟩
          simp [missingPairVec, hex]
        refine ⟨pairIdx p.1 p.2, hmem, ?_⟩
        classical
        have hex : ∃ u v : Fin n, u < v ∧ pairIdx u v = pairIdx p.1 p.2 ∧
            ¬ G.Adj u v ∧ ¬ G.Adj v u := ⟨p.1, p.2, hp.1, rfl, hp.2.1, hp.2.2⟩
        have hs := hex.choose_spec.choose_spec.2.1
        rcases pairIdx_inj hs with ⟨h1', h2'⟩
        exact Prod.ext h1' h2'
    rw [hcard_lt]
    have hprod : (∑ u : Fin n, ∑ v : Fin n,
        if (missingEdgesGraph G).Adj u v then (1 : ℕ) else 0) =
        (univ.filter fun p : Fin n × Fin n =>
          p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1).card := by
      rw [← Fintype.sum_prod_type', ← card_filter]
      rfl
    rw [hprod]
    have hsplit :
        (univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) =
        (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) ∪
        (univ.filter fun p : Fin n × Fin n => p.2 < p.1 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) := by
      ext ⟨u, v⟩
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨hne, h1, h2'⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact .inl ⟨hlt, h1, h2'⟩
        · exact .inr ⟨hgt, h1, h2'⟩
      · rintro (⟨hlt, h1, h2'⟩ | ⟨hgt, h1, h2'⟩)
        · exact ⟨ne_of_lt hlt, h1, h2'⟩
        · exact ⟨ne_of_gt hgt, h1, h2'⟩
    have hdisj : Disjoint
        (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)
        (univ.filter fun p : Fin n × Fin n => p.2 < p.1 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) := by
      rw [disjoint_left]
      intro p hp1 hp2
      simp only [mem_filter, mem_univ, true_and] at hp1 hp2
      exact lt_asymm hp1.1 hp2.1
    have hswap :
        (univ.filter fun p : Fin n × Fin n =>
          p.2 < p.1 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1).card =
        (univ.filter fun p : Fin n × Fin n =>
          p.1 < p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1).card := by
      refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact ⟨hp.1, hp.2.2, hp.2.1⟩
      · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact ⟨hp.1, hp.2.2, hp.2.1⟩
    rw [hsplit, card_union_of_disjoint hdisj, hswap, two_mul]
  rw [simpleEdgeCount_eq]
  omega

/-- Single-pass deterministic streaming algorithm for **Corollary 1.5** (`cor:kclose`, parametric
black-box max-flow form) using a prime `p > max (n * n) 3`: maintains clamped indegrees together
with `2 * k` Vandermonde power-sum syndromes, then invokes `flowSolver` once on `demandNetwork`
and evaluates `P`. -/
noncomputable def kCloseStreamAlgWith (n k p : ℕ) [Fact p.Prime] {β : Type*}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (P : Digraph (Fin n) → β) (default : β) :
    Streaming.Algorithm ((Fin n → Fin (n + 1)) × (Fin (2 * k) → ZMod p))
      (Fin n × Fin n) β where
  init := (fun _ => ⟨0, by omega⟩, syndrome p k (allPairsVec n))
  update st e :=
    (inDegStreamUpdate st.1 e,
      if e.1 = e.2 then st.2
      else fun j =>
        st.2 j - (((unorderedPairIdx e.1 e.2).1 + 1 : ℕ) : ZMod p) ^ j.1)
  output st :=
    let x := pronyDecode (n * n) 1 p k st.2
    let S := skeletonOfMissingVec x
    solveOnSkelInDegWith flowSolver P default S (fun v => (st.1 v).1)

/-- Single-pass deterministic streaming algorithm for **Corollary 1.5** (`cor:kclose`) using a
prime `p > max (n * n) 3`: maintains clamped indegrees together with `2 * k` Vandermonde
power-sum syndromes of the missing-edge indicator vector. -/
noncomputable def kCloseStreamAlg (n k p : ℕ) [Fact p.Prime] {β : Type*}
    (P : Digraph (Fin n) → β) (default : β) :
    Streaming.Algorithm ((Fin n → Fin (n + 1)) × (Fin (2 * k) → ZMod p))
      (Fin n × Fin n) β :=
  kCloseStreamAlgWith n k p
    (fun N => (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense N).flow) P default

private theorem kCloseStreamAlgWith_state_snd {n k p : ℕ} [Fact p.Prime] {β : Type*}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (P : Digraph (Fin n) → β) (default : β)
    (s : List (Fin n × Fin n)) :
    ((kCloseStreamAlgWith n k p flowSolver P default).state s).2 =
      syndrome p k
        (s.foldl
          (fun x e =>
            if e.1 = e.2 then x
            else Function.update x (unorderedPairIdx e.1 e.2)
              (x (unorderedPairIdx e.1 e.2) - 1))
          (allPairsVec n)) := by
  have haux : ∀ (s : List (Fin n × Fin n)) (c : Fin n → Fin (n + 1)) (x : Fin (n * n) → ℤ),
      ((kCloseStreamAlgWith n k p flowSolver P default).stateFrom (c, syndrome p k x) s).2 =
        syndrome p k
          (s.foldl
            (fun y e =>
              if e.1 = e.2 then y
              else Function.update y (unorderedPairIdx e.1 e.2)
                (y (unorderedPairIdx e.1 e.2) - 1))
            x) := by
    intro s
    induction s with
    | nil => intro _ _; rfl
    | cons e rest ih =>
      intro c x
      simp only [Algorithm.stateFrom_cons, List.foldl_cons, kCloseStreamAlgWith]
      by_cases he : e.1 = e.2
      · simp only [he, ↓reduceIte]
        exact ih _ x
      · simp only [he, ↓reduceIte]
        have hstep :
            (fun j : Fin (2 * k) =>
              syndrome p k x j - (((unorderedPairIdx e.1 e.2).1 + 1 : ℕ) : ZMod p) ^ j.1) =
            syndrome p k (Function.update x (unorderedPairIdx e.1 e.2)
              (x (unorderedPairIdx e.1 e.2) - 1)) := by
          funext j
          simp only [syndrome_apply]
          let idx := unorderedPairIdx e.1 e.2
          rw [← add_sum_erase _ _ (mem_univ idx), ← add_sum_erase _ _ (mem_univ idx)]
          have hrest :
              ∑ i ∈ univ.erase idx,
                ((Function.update x idx (x idx - 1) i : ℤ) : ZMod p) *
                  ((i.1 + 1 : ℕ) : ZMod p) ^ j.1 =
              ∑ i ∈ univ.erase idx, (x i : ZMod p) * ((i.1 + 1 : ℕ) : ZMod p) ^ j.1 := by
            refine sum_congr rfl fun i hi => ?_
            rw [Function.update_of_ne (mem_erase.mp hi).1]
          rw [hrest, Function.update_self]
          push_cast
          ring
        rw [hstep]
        exact ih _ _
  exact haux s (fun _ => ⟨0, by omega⟩) (allPairsVec n)

private theorem kCloseStreamAlgWith_state_fst {n k p : ℕ} [Fact p.Prime] {β : Type*}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (P : Digraph (Fin n) → β) (default : β)
    (s : List (Fin n × Fin n)) :
    ((kCloseStreamAlgWith n k p flowSolver P default).state s).1 =
      s.foldl inDegStreamUpdate (fun _ => ⟨0, by omega⟩) := by
  have haux : ∀ (s : List (Fin n × Fin n)) (c : Fin n → Fin (n + 1)) (q : Fin (2 * k) → ZMod p),
      ((kCloseStreamAlgWith n k p flowSolver P default).stateFrom (c, q) s).1 =
        s.foldl inDegStreamUpdate c := by
    intro s
    induction s with
    | nil => intro _ _; rfl
    | cons e rest ih =>
      intro c q
      simp only [Algorithm.stateFrom_cons, List.foldl_cons, kCloseStreamAlgWith]
      exact ih _ _
  exact haux s (fun _ => ⟨0, by omega⟩) (syndrome p k (allPairsVec n))

private theorem foldl_sub_eq_missingPairVec {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (hno2 : ∀ u v, ¬ (G.Adj u v ∧ G.Adj v u))
    {s : List (Fin n × Fin n)} (hs : IsEdgeStream G s) :
    s.foldl
      (fun x e =>
        if e.1 = e.2 then x
        else Function.update x (unorderedPairIdx e.1 e.2)
          (x (unorderedPairIdx e.1 e.2) - 1))
      (allPairsVec n) = missingPairVec G := by
  have hcount : ∀ (t : List (Fin n × Fin n)) (x : Fin (n * n) → ℤ) (idx : Fin (n * n)),
      (t.foldl
        (fun y e =>
          if e.1 = e.2 then y
          else Function.update y (unorderedPairIdx e.1 e.2)
            (y (unorderedPairIdx e.1 e.2) - 1)) x) idx =
      x idx - (t.countP fun e => decide (e.1 ≠ e.2 ∧ unorderedPairIdx e.1 e.2 = idx) : ℕ) := by
    intro t
    induction t with
    | nil => intro x idx; simp
    | cons e rest ih =>
      intro x idx
      simp only [List.foldl_cons, List.countP_cons]
      by_cases he : e.1 = e.2
      · simp [he, ih x idx]
      · simp only [he, ↓reduceIte, ih]
        by_cases hidx : unorderedPairIdx e.1 e.2 = idx
        · subst hidx
          simp only [Function.update_self, ne_eq, he, not_false_eq_true, and_self, decide_true,
            ↓reduceIte]
          push_cast
          ring
        · have hne : idx ≠ unorderedPairIdx e.1 e.2 := Ne.symm hidx
          simp [Function.update_of_ne hne, hidx]
  funext idx
  rw [hcount]
  by_cases hex : ∃ u v : Fin n, u < v ∧ pairIdx u v = idx
  · rcases hex with ⟨u, v, huv, rfl⟩
    have hall : allPairsVec n (pairIdx u v) = 1 := by
      have : ∃ a b : Fin n, a < b ∧ pairIdx a b = pairIdx u v := ⟨u, v, huv, rfl⟩
      simp [allPairsVec, this]
    rw [hall]
    have hcnt_eq : (s.countP fun e =>
        decide (e.1 ≠ e.2 ∧ unorderedPairIdx e.1 e.2 = pairIdx u v)) =
        (if G.Adj u v then 1 else 0) + (if G.Adj v u then 1 else 0) := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hs.1.filter _)]
      have hset : (s.filter fun e =>
          decide (e.1 ≠ e.2 ∧ unorderedPairIdx e.1 e.2 = pairIdx u v)).toFinset =
          ({(u, v), (v, u)} : Finset (Fin n × Fin n)).filter fun e => G.Adj e.1 e.2 := by
        ext ⟨a, b⟩
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hs.2, mem_filter,
          mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hadj, hne, hup⟩
          refine ⟨?_, hadj⟩
          rcases lt_or_gt_of_ne hne with h1 | h2
          · simp only [unorderedPairIdx, h1, ↓reduceIte] at hup
            exact .inl (pairIdx_inj hup)
          · have hnot : ¬ a < b := not_lt_of_gt h2
            simp only [unorderedPairIdx, hnot, ↓reduceIte] at hup
            rcases pairIdx_inj hup with ⟨h1', h2'⟩
            exact .inr ⟨h2', h1'⟩
        · rintro ⟨⟨ha, hb⟩ | ⟨ha, hb⟩, hadj⟩
          · rw [ha, hb]
            exact ⟨by rwa [ha, hb] at hadj, ne_of_lt huv, by simp [unorderedPairIdx, huv]⟩
          · rw [ha, hb]
            have hnot : ¬ v < u := not_lt_of_gt huv
            exact ⟨by rwa [ha, hb] at hadj, ne_of_gt huv, by simp [unorderedPairIdx, hnot]⟩
      rw [hset]
      have hpair_ne : (u, v) ≠ (v, u) := fun h => ne_of_lt huv (Prod.mk.inj h).1
      rw [filter_insert, filter_singleton]
      by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj v u <;> simp [h1, h2, hpair_ne]
    rw [hcnt_eq]
    have h2 := hno2 u v
    by_cases h1 : G.Adj u v <;> by_cases h2' : G.Adj v u
    · exact absurd ⟨h1, h2'⟩ h2
    · have hnex : ¬ ∃ a b : Fin n, a < b ∧ pairIdx a b = pairIdx u v ∧
          ¬ G.Adj a b ∧ ¬ G.Adj b a := by
        rintro ⟨a, b, _, heq, ha, _⟩; rcases pairIdx_inj heq with ⟨rfl, rfl⟩; exact ha h1
      simp [missingPairVec, h1, h2', hnex]
    · have hnex : ¬ ∃ a b : Fin n, a < b ∧ pairIdx a b = pairIdx u v ∧
          ¬ G.Adj a b ∧ ¬ G.Adj b a := by
        rintro ⟨a, b, _, heq, _, hb⟩; rcases pairIdx_inj heq with ⟨rfl, rfl⟩; exact hb h2'
      simp [missingPairVec, h1, h2', hnex]
    · have hexm : ∃ a b : Fin n, a < b ∧ pairIdx a b = pairIdx u v ∧
          ¬ G.Adj a b ∧ ¬ G.Adj b a := ⟨u, v, huv, rfl, h1, h2'⟩
      simp [missingPairVec, h1, h2', hexm]
  · have hall : allPairsVec n idx = 0 := by simp [allPairsVec, hex]
    have hmiss : missingPairVec G idx = 0 := by
      have hnex : ¬ ∃ u v : Fin n, u < v ∧ pairIdx u v = idx ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u := by
        rintro ⟨u, v, huv, heq, _, _⟩; exact hex ⟨u, v, huv, heq⟩
      simp [missingPairVec, hnex]
    have hcnt0 : (s.countP fun e =>
        decide (e.1 ≠ e.2 ∧ unorderedPairIdx e.1 e.2 = idx)) = 0 := by
      rw [List.countP_eq_zero]
      intro e _ hcond
      simp only [decide_eq_true_eq] at hcond
      rcases lt_or_gt_of_ne hcond.1 with h1 | h2
      · simp only [unorderedPairIdx, h1, ↓reduceIte] at hcond
        exact hex ⟨e.1, e.2, h1, hcond.2⟩
      · have hnot : ¬ e.1 < e.2 := not_lt_of_gt h2
        simp only [unorderedPairIdx, hnot, ↓reduceIte] at hcond
        exact hex ⟨e.2, e.1, h2, hcond.2⟩
    rw [hall, hmiss, hcnt0]
    simp

/-- Space bound for `kCloseStreamAlg`: `O((n + k) * log n)` bits. -/
def kCloseSpaceBits (n k : ℕ) : ℕ :=
  n * (Nat.log 2 n + 1) + 2 * k * (Nat.log 2 (2 * (max (n * n) 3 + 1)) + 1)

/-- **Corollary 1.5 (`cor:kclose`, Streaming, parametric max-flow form)**: given any exact
max-flow solver `flowSolver` on `demandNetwork (skeleton G) (inDeg G)` (with `n + 2` vertices
and at most `2 * edgeCount G + n` positive-capacity arcs), any cycle-reversal-invariant problem `P`
on `k`-close-to-tournament digraphs admits a deterministic single-pass streaming algorithm using
`kCloseSpaceBits n k` (`O((n + k) * log n)`) bits of space and calling `flowSolver` once. -/
theorem cor_kclose_streaming_with (n k : ℕ) {β : Type*}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (P : Digraph (Fin n) → β) (default : β)
    (hinv : IsCycleReversalInvariant P)
    (hmax : ∀ (G : Digraph (Fin n)) [DecidableRel G.Adj], IsKCloseToTournament k G →
      (flowSolver (demandNetwork (skeleton G) (inDeg G))).IsMaxFlow) :
    ∃ (σ : Type) (A : Streaming.Algorithm σ (Fin n × Fin n) β),
      (∀ m : ℕ, A.SpaceLE m (kCloseSpaceBits n k)) ∧
      ∀ (G : Digraph (Fin n)) [DecidableRel G.Adj] (s : List (Fin n × Fin n)),
        IsKCloseToTournament k G → IsEdgeStream G s → A.run s = P G := by
  let Q := max (n * n) 3 + 1
  have hQ0 : Q ≠ 0 := by omega
  obtain ⟨p, hp, hQp, hp2Q⟩ := Nat.exists_prime_lt_and_le_two_mul Q hQ0
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨(Fin n → Fin (n + 1)) × (Fin (2 * k) → ZMod p),
    kCloseStreamAlgWith n k p flowSolver P default, ?_, ?_⟩
  · intro m
    refine Algorithm.spaceLE_of_card_le ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin, ZMod.card p]
    have h1 : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := by
      by_cases hn : n = 0
      · subst hn; decide
      · exact Nat.lt_pow_succ_log_self (by decide) n
    have hp_le : p ≤ 2 ^ (Nat.log 2 (2 * Q) + 1) :=
      hp2Q.trans (le_of_lt (Nat.lt_pow_succ_log_self (by decide) (2 * Q)))
    calc (n + 1) ^ n * p ^ (2 * k)
        ≤ (2 ^ (Nat.log 2 n + 1)) ^ n * (2 ^ (Nat.log 2 (2 * Q) + 1)) ^ (2 * k) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h1 n) (Nat.pow_le_pow_left hp_le _)
      _ = 2 ^ (n * (Nat.log 2 n + 1)) * 2 ^ (2 * k * (Nat.log 2 (2 * Q) + 1)) := by
          rw [← pow_mul, ← pow_mul, mul_comm (Nat.log 2 n + 1) n,
            mul_comm (Nat.log 2 (2 * Q) + 1) (2 * k)]
      _ = 2 ^ kCloseSpaceBits n k := by rw [← pow_add]; rfl
  · intro G _ s hG hs
    have hL := isKCloseToTournament_isLoopless hG
    have hno2 := isKCloseToTournament_no_two_cycle hG
    have hfst : (fun v : Fin n =>
        (((kCloseStreamAlgWith n k p flowSolver P default).state s).1 v).1) = inDeg G := by
      funext v
      rw [kCloseStreamAlgWith_state_fst, inDegStream_foldl_eq,
        countP_eq_inDeg_of_isEdgeStream hs v]
      have hle : inDeg G v ≤ n := by
        rw [inDeg_eq_card_filter]
        simpa using card_le_univ (univ.filter fun u : Fin n => G.Adj u v)
      exact Nat.min_eq_right hle
    have hsnd : ((kCloseStreamAlgWith n k p flowSolver P default).state s).2 =
        syndrome p k (missingPairVec G) := by
      rw [kCloseStreamAlgWith_state_snd, foldl_sub_eq_missingPairVec hno2 hs]
    have hsparse : (vecSupport (missingPairVec G)).card ≤ k := by
      rw [vecSupport_missingPairVec_card]
      exact simpleEdgeCount_missingEdgesGraph_le hG
    have hdec : pronyDecode (n * n) 1 p k (syndrome p k (missingPairVec G)) = missingPairVec G :=
      pronyDecode_syndrome (by omega) (by omega) (missingPairVec_abs_le_one G) hsparse
    change solveOnSkelInDegWith flowSolver P default
      (skeletonOfMissingVec (pronyDecode (n * n) 1 p k
        ((kCloseStreamAlgWith n k p flowSolver P default).state s).2))
      (fun v => (((kCloseStreamAlgWith n k p flowSolver P default).state s).1 v).1) = P G
    rw [hsnd, hdec, hfst, skeletonOfMissingVec_eq G hL hno2]
    exact solveOnSkelInDegWith_correct flowSolver P default hinv G hL (hmax G hG)

/-- **Corollary 1.5 (`cor:kclose`, Streaming)**: any cycle-reversal-invariant problem `P` on
`k`-close-to-tournament digraphs admits a deterministic single-pass streaming algorithm using
`kCloseSpaceBits n k` (`O((n + k) * log n)`) bits of space. -/
theorem cor_kclose_streaming (n k : ℕ) {β : Type*}
    (P : Digraph (Fin n) → β) (default : β)
    (hinv : IsCycleReversalInvariant P) :
    ∃ (σ : Type) (A : Streaming.Algorithm σ (Fin n × Fin n) β),
      (∀ m : ℕ, A.SpaceLE m (kCloseSpaceBits n k)) ∧
      ∀ (G : Digraph (Fin n)) [DecidableRel G.Adj] (s : List (Fin n × Fin n)),
        IsKCloseToTournament k G → IsEdgeStream G s → A.run s = P G :=
  cor_kclose_streaming_with n k
    (fun N => (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense N).flow) P default hinv fun G _ _ =>
      (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense_correct
        (demandNetwork_s_ne_t (skeleton G) (inDeg G))).1

/-- **Corollary 1.5 (`cor:kclose`, Two-Party Communication, parametric max-flow form)**: any
cycle-reversal-invariant problem `P` on `k`-close-to-tournament digraphs admits a deterministic
single-round one-way communication protocol of cost `kCloseSpaceBits n k` bits invoking
`flowSolver` once. -/
theorem cor_kclose_communication_with (n k : ℕ) {β : Type*}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (P : Digraph (Fin n) → β) (default : β)
    (hinv : IsCycleReversalInvariant P)
    (hmax : ∀ (G : Digraph (Fin n)) [DecidableRel G.Adj], IsKCloseToTournament k G →
      (flowSolver (demandNetwork (skeleton G) (inDeg G))).IsMaxFlow) :
    ∃ prot : OneWayProtocol (Finset (Fin n × Fin n)) (Finset (Fin n × Fin n)) β
        (kCloseSpaceBits n k),
      ∀ (E_A E_B : Finset (Fin n × Fin n)),
        Disjoint E_A E_B → IsKCloseToTournament k (digraphOfArcs (E_A ∪ E_B)) →
        prot.run E_A E_B = P (digraphOfArcs (E_A ∪ E_B)) := by
  obtain ⟨σ, A, hsp, hrun⟩ := cor_kclose_streaming_with n k flowSolver P default hinv hmax
  refine ⟨streamingToOneWay A (hsp (n * n)) (arcsToStream n) (arcsToStream n),
    fun E_A E_B hdisj hG => ?_⟩
  rw [streamingToOneWay_run A (hsp (n * n)) _ _ (arcsToStream_length_le E_A)]
  exact hrun (digraphOfArcs (E_A ∪ E_B)) _ hG (arcsToStream_append_isEdgeStream hdisj)

/-- **Corollary 1.5 (`cor:kclose`, Two-Party Communication)**: any cycle-reversal-invariant
problem `P` on `k`-close-to-tournament digraphs admits a deterministic single-round one-way
communication protocol of cost `kCloseSpaceBits n k` (`O((n + k) * log n)`) bits. -/
theorem cor_kclose_communication (n k : ℕ) {β : Type*}
    (P : Digraph (Fin n) → β) (default : β)
    (hinv : IsCycleReversalInvariant P) :
    ∃ prot : OneWayProtocol (Finset (Fin n × Fin n)) (Finset (Fin n × Fin n)) β
        (kCloseSpaceBits n k),
      ∀ (E_A E_B : Finset (Fin n × Fin n)),
        Disjoint E_A E_B → IsKCloseToTournament k (digraphOfArcs (E_A ∪ E_B)) →
        prot.run E_A E_B = P (digraphOfArcs (E_A ∪ E_B)) :=
  cor_kclose_communication_with n k
    (fun N => (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense N).flow) P default hinv fun G _ _ =>
      (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense_correct
        (demandNetwork_s_ne_t (skeleton G) (inDeg G))).1

/-- Parametric directed cut-query algorithm for **Corollary 1.5** (`cor:kclose`): queries `n`
singleton cuts for `inDeg G`, recovers `missingEdgesGraph G` via `simComplementCut` +
`recoverSimpleGraph` (**Fact 2.2**), reconstructs an equivalent digraph via `flowSolver`, and
evaluates `P`. -/
noncomputable def kCloseCutQueryAlgWith (n : ℕ) {β : Type}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (P : Digraph (Fin n) → β) (default : β) :
    FreeM (ValueQuery (Fin n) ℕ) β := do
  let d ← queryInDegrees n (List.finRange n)
  let M ← simComplementCut (recoverSimpleGraph n)
  let S := @skeletonOfComplement n M (Classical.decRel M.Adj)
  pure (solveOnSkelInDegWith flowSolver P default S d)

/-- Deterministic directed cut-query algorithm for **Corollary 1.5** (`cor:kclose`): queries `n`
singleton cuts for `inDeg G`, recovers `missingEdgesGraph G` via `simComplementCut` +
`recoverSimpleGraph` (**Fact 2.2**), reconstructs an equivalent digraph, and evaluates `P`. -/
noncomputable def kCloseCutQueryAlg (n : ℕ) {β : Type} (P : Digraph (Fin n) → β) (default : β) :
    FreeM (ValueQuery (Fin n) ℕ) β :=
  kCloseCutQueryAlgWith n
    (fun N => (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense N).flow) P default

/-- **Corollary 1.5 (`cor:kclose`, Cut-Query, parametric max-flow form)**: any
cycle-reversal-invariant problem `P` on `k`-close-to-tournament digraphs is solved in
`O(n + (k + 1) * log n)` directed cut queries plus one call to `flowSolver`. -/
theorem cor_kclose_cutQuery_with (n k : ℕ) {β : Type}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (P : Digraph (Fin n) → β) (default : β)
    (hinv : IsCycleReversalInvariant P)
    (G : Digraph (Fin n)) [DecidableRel G.Adj] (hG : IsKCloseToTournament k G)
    (hmax : (flowSolver (demandNetwork (skeleton G) (inDeg G))).IsMaxFlow) :
    (kCloseCutQueryAlgWith n flowSolver P default).eval (ValueQuery.oracleOf (inCut G)) = P G ∧
    (kCloseCutQueryAlgWith n flowSolver P default).countQueries (ValueQuery.oracleOf (inCut G)) ≤
      min (3 * n + 2 * Nat.clog 2 n + 40 * k * (Nat.clog 2 n + 1))
        (4 * n * n + 3 * n + 14 * Nat.clog 2 n + 12) := by
  have hL := isKCloseToTournament_isLoopless hG
  have hno2 := isKCloseToTournament_no_two_cycle hG
  have hq := queryInDegrees_spec G hL (List.finRange n)
  have hd : (queryInDegrees n (List.finRange n)).eval (ValueQuery.oracleOf (inCut G)) =
      inDeg G := by
    funext v; exact hq.1 v (List.mem_finRange v)
  have hsim := simComplementCut_spec G hL hno2 (recoverSimpleGraph n)
  have hrec := undirected_graph_recovery_fact (missingEdgesGraph G)
  have hsp := undirected_graph_recovery_sparse_bound (missingEdgesGraph G)
  have hdn := undirected_graph_recovery_dense_bound (missingEdgesGraph G)
  have hmle : simpleEdgeCount (missingEdgesGraph G) ≤ k :=
    simpleEdgeCount_missingEdgesGraph_le hG
  have hMeq : (simComplementCut (recoverSimpleGraph n)).eval (ValueQuery.oracleOf (inCut G)) =
      missingEdgesGraph G := hsim.1.trans hrec.1
  simp only [kCloseCutQueryAlgWith, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
    FreeM.countQueries_pure, hd, hq.2, hMeq, hsim.2, List.length_finRange, add_zero]
  refine ⟨?_, le_min ?_ ?_⟩
  · rw [skeletonOfComplement_missingEdgesGraph G hL hno2]
    exact solveOnSkelInDegWith_correct flowSolver P default hinv G hL hmax
  · have hmul : 20 * simpleEdgeCount (missingEdgesGraph G) * (Nat.clog 2 n + 1) ≤
        20 * k * (Nat.clog 2 n + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmle)
    have h40 : 2 * (20 * k * (Nat.clog 2 n + 1)) = 40 * k * (Nat.clog 2 n + 1) := by ring
    omega
  · have h4 : 2 * (2 * n * n) = 4 * n * n := by ring
    omega

/-- **Corollary 1.5 (`cor:kclose`, Cut-Query)**: any cycle-reversal-invariant problem `P` on
`k`-close-to-tournament digraphs is solved deterministically in at most
`3 * n + 2 * Nat.clog 2 n + 40 * k * (Nat.clog 2 n + 1)` (`O(n + (k + 1) * log n)`) directed cut
queries (and also at most `4 * n² + 3 * n + 14 * Nat.clog 2 n + 12` queries). -/
theorem cor_kclose_cutQuery (n k : ℕ) {β : Type} (P : Digraph (Fin n) → β) (default : β)
    (hinv : IsCycleReversalInvariant P)
    (G : Digraph (Fin n)) [DecidableRel G.Adj] (hG : IsKCloseToTournament k G) :
    (kCloseCutQueryAlg n P default).eval (ValueQuery.oracleOf (inCut G)) = P G ∧
    (kCloseCutQueryAlg n P default).countQueries (ValueQuery.oracleOf (inCut G)) ≤
      min (3 * n + 2 * Nat.clog 2 n + 40 * k * (Nat.clog 2 n + 1))
        (4 * n * n + 3 * n + 14 * Nat.clog 2 n + 12) :=
  cor_kclose_cutQuery_with n k
    (fun N => (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense N).flow) P default hinv G hG
    (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense_correct
      (demandNetwork_s_ne_t (skeleton G) (inDeg G))).1

end Corollary1_5

section GeneralCutQueryAndLemma5_1

/-- Parametric `O(n²)` directed cut-query algorithm for any cycle-reversal-invariant problem `P`
on general loopless digraphs (template for **Corollary 1.6** `cor:quadcutq`). -/
def generalDigraphCutQueryAlgWith (n : ℕ) {β : Type}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (P : Digraph (Fin n) → β) (default : β) :
    FreeM (ValueQuery (Fin n) ℕ) β := do
  let (S, d) ← recoverSkeletonAndInDeg n
  pure (solveOnSkelInDegWith flowSolver P default S d)

/-- Deterministic `O(n²)` directed cut-query algorithm for any cycle-reversal-invariant problem `P`
on general loopless digraphs (template for **Corollary 1.6** `cor:quadcutq`). -/
def generalDigraphCutQueryAlg (n : ℕ) {β : Type} (P : Digraph (Fin n) → β) (default : β) :
    FreeM (ValueQuery (Fin n) ℕ) β :=
  generalDigraphCutQueryAlgWith n
    (fun N => (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense N).flow) P default

/-- Correctness and `≤ 2 * n + 2 * n²` query complexity of `generalDigraphCutQueryAlgWith`. -/
theorem generalDigraphCutQueryAlgWith_spec (n : ℕ) {β : Type}
    (flowSolver : (N : Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))) → N.Flow)
    (P : Digraph (Fin n) → β) (default : β)
    (hinv : IsCycleReversalInvariant P)
    (G : Digraph (Fin n)) [DecidableRel G.Adj] (hG : IsLoopless G)
    (hmax : (flowSolver (demandNetwork (skeleton G) (inDeg G))).IsMaxFlow) :
    (generalDigraphCutQueryAlgWith n flowSolver P default).eval
      (ValueQuery.oracleOf (inCut G)) = P G ∧
    (generalDigraphCutQueryAlgWith n flowSolver P default).countQueries
      (ValueQuery.oracleOf (inCut G)) ≤ 2 * n + 2 * n * n := by
  have hrec := recoverSkeletonAndInDeg_spec G hG
  simp only [generalDigraphCutQueryAlgWith, FreeM.eval_bind, FreeM.eval_pure,
    FreeM.countQueries_bind, FreeM.countQueries_pure, hrec.1, add_zero]
  exact ⟨solveOnSkelInDegWith_correct flowSolver P default hinv G hG hmax, hrec.2⟩

/-- Correctness and `≤ 2 * n + 2 * n²` query complexity of `generalDigraphCutQueryAlg`. -/
theorem generalDigraphCutQueryAlg_spec (n : ℕ) {β : Type} (P : Digraph (Fin n) → β) (default : β)
    (hinv : IsCycleReversalInvariant P)
    (G : Digraph (Fin n)) [DecidableRel G.Adj] (hG : IsLoopless G) :
    (generalDigraphCutQueryAlg n P default).eval (ValueQuery.oracleOf (inCut G)) = P G ∧
    (generalDigraphCutQueryAlg n P default).countQueries (ValueQuery.oracleOf (inCut G)) ≤
      2 * n + 2 * n * n :=
  generalDigraphCutQueryAlgWith_spec n
    (fun N => (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense N).flow) P default hinv G hG
    (Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense_correct
      (demandNetwork_s_ne_t (skeleton G) (inDeg G))).1

/-- **Lemma 5.1 (`lem:qry-solve-semi-str`, Tournaments)**: if a tournament problem `P` is solved by
*any* directed cut-query algorithm `alg` (regardless of the number of queries), then `P` has a
deterministic single-pass streaming algorithm using `n * (Nat.log 2 n + 1)` bits (`O(n log n)`). -/
theorem lem_qry_implies_streaming_tournament (n : ℕ) {β : Type}
    (P : Digraph (Fin n) → β) (default : β)
    (alg : FreeM (ValueQuery (Fin n) ℕ) β)
    (halg : ∀ (T : Digraph (Fin n)) [DecidableRel T.Adj],
      IsTournament T → alg.eval (ValueQuery.oracleOf (inCut T)) = P T) :
    ∃ (σ : Type) (A : Streaming.Algorithm σ (Fin n × Fin n) β),
      (∀ m : ℕ, A.SpaceLE m (n * (Nat.log 2 n + 1))) ∧
      ∀ (T : Digraph (Fin n)) [DecidableRel T.Adj] (s : List (Fin n × Fin n)),
        IsTournament T → IsEdgeStream T s → A.run s = P T := by
  have hinv : IsCycleReversalInvariantOn {T | IsTournament T} P := by
    rw [isCycleReversalInvariantOn_iff]
    intro T₁ T₂ hT₁ _ hrev
    classical
    have heq : SkelIndegEquiv T₁ T₂ := reversesCycle_skelIndegEquiv hT₁.loopless hrev
    have hT₂ : IsTournament T₂ := by
      have hs1 := ((isTournament_iff_skeleton_eq_complete T₁).mp hT₁).2
      exact (isTournament_iff_skeleton_eq_complete T₂).mpr
        ⟨heq.loopless₂, heq.skeleton_eq.symm.trans hs1⟩
    have hcut : inCut T₁ = inCut T₂ := by
      funext U
      simpa [cutProfile_apply] using congrFun (cutProfile_eq_of_skelIndegEquiv heq) U
    rw [← halg T₁ hT₁, ← halg T₂ hT₂, hcut]
  exact ⟨Fin n → Fin (n + 1), tournamentStreamAlg n P default,
    thm_cycinv_streaming n P default hinv⟩

/-- **Lemma 5.1 (`lem:qry-solve-semi-str`, `k`-Close to Tournaments)**: if a problem `P` on
`k`-close-to-tournament digraphs is solved by *any* directed cut-query algorithm `alg` (regardless
of query count), then `P` has a deterministic single-pass streaming algorithm using
`kCloseSpaceBits n k` (`O((n + k) * log n)`) bits of space. -/
theorem lem_qry_implies_streaming_kclose (n k : ℕ) {β : Type}
    (P : Digraph (Fin n) → β) (default : β)
    (alg : FreeM (ValueQuery (Fin n) ℕ) β)
    (halg : ∀ (G : Digraph (Fin n)) [DecidableRel G.Adj],
      IsKCloseToTournament k G → alg.eval (ValueQuery.oracleOf (inCut G)) = P G) :
    ∃ (σ : Type) (A : Streaming.Algorithm σ (Fin n × Fin n) β),
      (∀ m : ℕ, A.SpaceLE m (kCloseSpaceBits n k)) ∧
      ∀ (G : Digraph (Fin n)) [DecidableRel G.Adj] (s : List (Fin n × Fin n)),
        IsKCloseToTournament k G → IsEdgeStream G s → A.run s = P G := by
  let Q : Digraph (Fin n) → β :=
    fun G => alg.eval (ValueQuery.oracleOf (@inCut (Fin n) _ _ G (Classical.decRel G.Adj)))
  have hinvQ : IsCycleReversalInvariant Q := by
    rw [isCycleReversalInvariant_iff]
    intro G₁ G₂ hL₁ _ hrev
    classical
    have heq : SkelIndegEquiv G₁ G₂ := reversesCycle_skelIndegEquiv hL₁ hrev
    have hcut : @inCut (Fin n) _ _ G₁ (Classical.decRel G₁.Adj) =
        @inCut (Fin n) _ _ G₂ (Classical.decRel G₂.Adj) := by
      funext U; simpa [cutProfile_apply] using congrFun (cutProfile_eq_of_skelIndegEquiv heq) U
    simp only [Q, hcut]
  obtain ⟨σ, A, hsp, hrun⟩ := cor_kclose_streaming n k Q default hinvQ
  refine ⟨σ, A, hsp, fun G _ s hG hs => ?_⟩
  rw [hrun G s hG hs]
  have hQeq : Q G = alg.eval (ValueQuery.oracleOf (inCut G)) := by
    simp only [Q]; congr 2; funext U; convert rfl
  exact hQeq ▸ halg G hG

end GeneralCutQueryAndLemma5_1

section CutQueryToCommunication

/-- Bit-width needed to transmit any cut value `≤ n²`. -/
def cutMsgBits (n : ℕ) : ℕ :=
  Nat.log 2 (n * n) + 1

private theorem inCut_lt_two_pow_cutMsgBits {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) : inCut G U < 2 ^ cutMsgBits n := by
  have hle := inCut_le_sq G U
  have hlt : n * n < 2 ^ cutMsgBits n := by
    by_cases hn : n = 0
    · subst hn; decide
    · exact Nat.lt_pow_succ_log_self (by decide) (n * n)
  omega

/-- Simulate a directed cut-query algorithm `p` (capped at `q` queries) by a deterministic
two-party `Cslib.Communication.Protocol` on disjoint arc sets `(E_A, E_B)` using at most
`2 * cutMsgBits n * q` bits of communication (`O(q log n)` bits). -/
def cutQueryToProtocol (n : ℕ) {β : Type} (default : β) (q : ℕ) :
    FreeM (ValueQuery (Fin n) ℕ) β →
      Protocol (Finset (Fin n × Fin n)) (Finset (Fin n × Fin n)) β
  | .pure a => Protocol.output a
  | .liftBind (.value U) cont =>
    match q with
    | 0 => Protocol.output default
    | q' + 1 =>
      Protocol.aliceSend (cutMsgBits n)
        (fun E_A => natToBitString (cutMsgBits n) (inCut (digraphOfArcs E_A) U))
        fun msgA =>
          Protocol.bobSend (cutMsgBits n)
            (fun E_B => natToBitString (cutMsgBits n) (inCut (digraphOfArcs E_B) U))
            fun msgB =>
              cutQueryToProtocol n default q' (cont (bitStringToNat msgA + bitStringToNat msgB))

theorem cutQueryToProtocol_depth_le (n : ℕ) {β : Type} (default : β) :
    ∀ (q : ℕ) (p : FreeM (ValueQuery (Fin n) ℕ) β),
      (cutQueryToProtocol n default q p).depth ≤ 2 * cutMsgBits n * q
  | q, .pure _ => by cases q <;> simp [cutQueryToProtocol]
  | 0, .liftBind (.value _) _ => by simp [cutQueryToProtocol]
  | q + 1, .liftBind (.value U) cont => by
    simp only [cutQueryToProtocol]
    refine (Protocol.depth_aliceSend_le fun msgA =>
      Protocol.depth_bobSend_le fun msgB =>
        cutQueryToProtocol_depth_le n default q (cont _)).trans ?_
    have : cutMsgBits n + (cutMsgBits n + 2 * cutMsgBits n * q) =
        2 * cutMsgBits n * (q + 1) := by ring
    omega

theorem cutQueryToProtocol_run {n : ℕ} {β : Type} (default : β)
    {E_A E_B : Finset (Fin n × Fin n)} (hdisj : Disjoint E_A E_B) :
    ∀ (q : ℕ) (p : FreeM (ValueQuery (Fin n) ℕ) β),
      p.countQueries (ValueQuery.oracleOf (inCut (digraphOfArcs (E_A ∪ E_B)))) ≤ q →
      (cutQueryToProtocol n default q p).run E_A E_B =
        p.eval (ValueQuery.oracleOf (inCut (digraphOfArcs (E_A ∪ E_B))))
  | q, .pure _, _ => by cases q <;> rfl
  | 0, .liftBind (.value U) cont, hq => by
    have hpos : 1 ≤ (FreeM.liftBind (ValueQuery.value U) cont).countQueries
        (ValueQuery.oracleOf (inCut (digraphOfArcs (E_A ∪ E_B)))) := by
      change 1 ≤ (FreeM.lift (ValueQuery.value U) >>= cont).countQueries _
      rw [FreeM.countQueries_liftBind]; omega
    omega
  | q + 1, .liftBind (.value U) cont, hq => by
    simp only [cutQueryToProtocol, Protocol.run_aliceSend, Protocol.run_bobSend]
    rw [bitStringToNat_natToBitString (inCut_lt_two_pow_cutMsgBits _ U),
      bitStringToNat_natToBitString (inCut_lt_two_pow_cutMsgBits _ U),
      ← inCut_digraphOfArcs_union hdisj U]
    have hq_cont :
        (cont (inCut (digraphOfArcs (E_A ∪ E_B)) U)).countQueries
          (ValueQuery.oracleOf (inCut (digraphOfArcs (E_A ∪ E_B)))) ≤ q := by
      have h1 : (FreeM.liftBind (ValueQuery.value U) cont).countQueries
          (ValueQuery.oracleOf (inCut (digraphOfArcs (E_A ∪ E_B)))) =
          1 + (cont (inCut (digraphOfArcs (E_A ∪ E_B)) U)).countQueries
            (ValueQuery.oracleOf (inCut (digraphOfArcs (E_A ∪ E_B)))) := by
        change (FreeM.lift (ValueQuery.value U) >>= cont).countQueries _ = _
        rw [FreeM.countQueries_liftBind]; rfl
      omega
    exact cutQueryToProtocol_run default hdisj q _ hq_cont

/-- A randomized directed cut-query algorithm on `Fin n`: draws a random coin `ω` from a
distribution `dist : PMF Coin` and runs the deterministic query tree `runAlg ω`. -/
structure RandCutQueryAlg (n : ℕ) (β : Type) where
  /-- Type of random coin outcomes. -/
  Coin : Type
  /-- Distribution over random coins. -/
  dist : PMF Coin
  /-- Deterministic query tree selected by each coin outcome. -/
  runAlg : Coin → FreeM (ValueQuery (Fin n) ℕ) β

/-- Simulate a randomized `q`-query directed cut-query algorithm `A` by a public-coin two-party
communication protocol of depth at most `2 * cutMsgBits n * q` (`O(q log n)` bits) with at most
the same error probability on every disjoint arc partition `(E_A, E_B)`. -/
noncomputable def randCutQueryToPublicCoin (n q : ℕ) {β : Type} (default : β)
    (A : RandCutQueryAlg n β) :
    PublicCoin (Finset (Fin n × Fin n)) (Finset (Fin n × Fin n)) β :=
  A.dist.map fun ω => cutQueryToProtocol n default q (A.runAlg ω)

theorem randCutQueryToPublicCoin_depth_le (n q : ℕ) {β : Type} (default : β)
    (A : RandCutQueryAlg n β) :
    (randCutQueryToPublicCoin n q default A).depth ≤ (2 * cutMsgBits n * q : ℕ) := by
  refine Probability.PMF.maxCost_map_le_of_le Protocol.depth
    (fun ω => cutQueryToProtocol n default q (A.runAlg ω)) A.dist
    fun ω _ => cutQueryToProtocol_depth_le n default q (A.runAlg ω)

theorem randCutQueryToPublicCoin_errorProb_le (n q : ℕ) {β : Type} (default : β)
    (A : RandCutQueryAlg n β)
    {E_A E_B : Finset (Fin n × Fin n)} (hdisj : Disjoint E_A E_B)
    (hq : ∀ ω ∈ A.dist.support,
      (A.runAlg ω).countQueries (ValueQuery.oracleOf (inCut (digraphOfArcs (E_A ∪ E_B)))) ≤ q)
    (R : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) → β → Prop) :
    (randCutQueryToPublicCoin n q default A).errorProb R E_A E_B ≤
      (A.dist.toOuterMeasure
        {ω | ¬ R E_A E_B ((A.runAlg ω).eval
          (ValueQuery.oracleOf (inCut (digraphOfArcs (E_A ∪ E_B)))))}).toReal := by
  unfold randCutQueryToPublicCoin PublicCoin.errorProb Probability.PMF.errorProb
  rw [PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
    (PMF.toOuterMeasure_mono _ ?_)
  rintro ω ⟨hω_err, hω_supp⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω_err ⊢
  rwa [cutQueryToProtocol_run default hdisj q (A.runAlg ω) (hq ω hω_supp)] at hω_err

end CutQueryToCommunication

attribute [nolint defsWithUnderscore] IsEdgeStream OneWayProtocol.aliceMsg OneWayProtocol.bobOut
  OneWayProtocol.run OneWayProtocol.toBoolProtocol RandCutQueryAlg.Coin RandCutQueryAlg.dist
  RandCutQueryAlg.runAlg allArcPairs allPairsVec arcsToStream bitStringToNat cutMsgBits
  cutQueryToProtocol digraphOfArcs generalDigraphCutQueryAlg generalDigraphCutQueryAlgWith
  inDegStreamUpdate instDecidableRelDigraphOfArcs kCloseCutQueryAlg kCloseCutQueryAlgWith
  kCloseSpaceBits kCloseStreamAlg kCloseStreamAlgWith missingPairVec natToBitString pairIdx
  queryInDegrees randCutQueryToPublicCoin skeletonOfMissingVec solveOnSkelInDeg
  solveOnSkelInDegWith solveOnTournamentInDeg solveOnTournamentInDegWith streamingToOneWay
  tournamentCutQueryAlg tournamentCutQueryAlgWith tournamentOneWayProtocol
  tournamentOneWayProtocolWith tournamentStreamAlg tournamentStreamAlgWith unorderedPairIdx

end Papers.arxiv_2607_15260

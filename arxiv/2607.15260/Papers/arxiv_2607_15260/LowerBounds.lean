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
public import CslibFrontier.Algorithms.Lean.Query.Submodular.ValueQuery
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2607_15260.Defs
public import Papers.arxiv_2607_15260.Problems
public import Papers.arxiv_2607_15260.SublinearModels
import Batteries.Tactic.Lint
import CslibFrontier.Computability.Communication.Disjointness
import CslibFrontier.Computability.Streaming.Communication
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Randomized Sublinear Lower Bounds for Tournament Problems (Corollary 1.4)

This module proves the randomized lower bounds of **Corollary 1.4** (`cor:algs`) from Prantar
Ghosh, Sahil Kuchlous, Shravan Mehra, and Sagnik Mukhopadhyay,
*The Power of the Score Sequence of a Tournament* (`arXiv:2607.15260v1`), across all three
sublinear models — randomized public-coin two-party communication (`Ω(n)` bits), randomized
single-pass streaming (`Ω(n)` bits), and randomized directed cut queries (`Ω(n / log n)` queries) —
for all nine classical digraph problems on `n`-vertex tournaments:

1. **Gadget 1 (`k = n / 3`)**: reduction from `k`-bit Set Disjointness
   (`Cslib.Communication.PublicCoin.le_mul_ecomplexityFun_disjointness_add`) to Acyclicity
   Testing, Cutwidth Value, and OLA Value for every `n : ℕ`.
2. **Gadget 2 (`k = (n - 3) / 3`)**: reduction from `k`-bit Set Disjointness to Strong
   Connectivity, `s,t`-Reachability (`3 ≤ n`), SCC Decomposition, Global Minimum Cut, and
   `s,t`-Minimum Cut (`3 ≤ n`).
3. **Gadget 3 (`k = n / 2`)**: `2^k` acyclic tournaments with pairwise distinct unique topological
   / optimal-cutwidth / OLA orderings for every `n : ℕ`, yielding `Ω(n)` randomized communication,
   `Ω(n)` randomized streaming, and `Ω(n / log n)` randomized cut-query lower bounds via Yao's
   averaging principle (`Cslib.Communication.PublicCoin.Solves.exists_distributionalError_le`) for
   Topological Sorting, Cutwidth Ordering, and OLA Ordering.

## Main results

* `disjointness_reduction_bounds`: generic transfer from a disjoint tournament partition encoding
  of `disjointness` to randomized communication, streaming, and cut-query lower bounds.
* `injective_output_bounds`: generic transfer from a `2^k`-size injective tournament family to
  randomized communication, streaming, and cut-query lower bounds.
* `cor_algs_lower_acyclic`, `cor_algs_lower_cutwidth_val`, `cor_algs_lower_ola_val`,
  `cor_algs_lower_strongConn`, `cor_algs_lower_stReachable`, `cor_algs_lower_scc`,
  `cor_algs_lower_globalMinCut`, `cor_algs_lower_stMinCut`, `cor_algs_lower_topoSort`,
  `cor_algs_lower_cutwidth_ord`, `cor_algs_lower_ola_ord`: matching randomized lower bounds for
  all nine tournament problems (including both value and ordering variants of cutwidth and OLA).
-/

public section

namespace Papers.arxiv_2607_15260

open Finset
open Cslib Cslib.Query Cslib.Streaming Cslib.Communication Cslib.Probability

section GenericTransfer

/-- Totalized coordinate lookup into a `BitString k` (returns `false` out of bounds). -/
def bitAt {k : ℕ} (x : BitString k) (i : ℕ) : Bool :=
  if h : i < k then x ⟨i, h⟩ else false

private theorem bitAt_of_lt {k : ℕ} (x : BitString k) {i : ℕ} (hi : i < k) :
    bitAt x i = x ⟨i, hi⟩ :=
  dite_eq_left hi

/-- Post-compose the output of a deterministic communication protocol with `f : Z → W` without
increasing its depth. -/
private def postMapProtocol {X Y Z W : Type*} (f : Z → W) : Protocol X Y Z → Protocol X Y W
  | .output z => .output (f z)
  | .alice s p₀ p₁ => .alice s (postMapProtocol f p₀) (postMapProtocol f p₁)
  | .bob s p₀ p₁ => .bob s (postMapProtocol f p₀) (postMapProtocol f p₁)

private theorem postMapProtocol_run {X Y Z W : Type*} (f : Z → W) (p : Protocol X Y Z)
    (x : X) (y : Y) : (postMapProtocol f p).run x y = f (p.run x y) := by
  induction p with
  | output z => rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    simp only [postMapProtocol, Protocol.run_alice]
    cases s x <;> simp [ih₀, ih₁]
  | bob s p₀ p₁ ih₀ ih₁ =>
    simp only [postMapProtocol, Protocol.run_bob]
    cases s y <;> simp [ih₀, ih₁]

private theorem postMapProtocol_depth {X Y Z W : Type*} (f : Z → W) (p : Protocol X Y Z) :
    (postMapProtocol f p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ => simp [postMapProtocol, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ => simp [postMapProtocol, ih₀, ih₁]

/-- Finite set of output values appearing at leaves of a deterministic protocol. -/
private def protocolLeafValues {X Y Z : Type*} [DecidableEq Z] : Protocol X Y Z → Finset Z
  | .output z => {z}
  | .alice _ p₀ p₁ => protocolLeafValues p₀ ∪ protocolLeafValues p₁
  | .bob _ p₀ p₁ => protocolLeafValues p₀ ∪ protocolLeafValues p₁

private theorem run_mem_protocolLeafValues {X Y Z : Type*} [DecidableEq Z]
    (p : Protocol X Y Z) (x : X) (y : Y) : p.run x y ∈ protocolLeafValues p := by
  induction p with
  | output z => simp [protocolLeafValues]
  | alice s p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.run_alice, protocolLeafValues, mem_union]
    cases s x
    · exact Or.inl ih₀
    · exact Or.inr ih₁
  | bob s p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.run_bob, protocolLeafValues, mem_union]
    cases s y
    · exact Or.inl ih₀
    · exact Or.inr ih₁

private theorem card_protocolLeafValues_le {X Y Z : Type*} [DecidableEq Z]
    (p : Protocol X Y Z) : (protocolLeafValues p).card ≤ p.leafCount := by
  induction p with
  | output z => simp [protocolLeafValues]
  | alice _ p₀ p₁ ih₀ ih₁ =>
    simp only [protocolLeafValues, Protocol.leafCount_alice]
    exact (card_union_le _ _).trans (Nat.add_le_add ih₀ ih₁)
  | bob _ p₀ p₁ ih₀ ih₁ =>
    simp only [protocolLeafValues, Protocol.leafCount_bob]
    exact (card_union_le _ _).trans (Nat.add_le_add ih₀ ih₁)

/-- Convert a deterministic streaming algorithm with `b`-bit reachable state encoding on streams of
length `≤ m` into a `b`-bit Alice-only deterministic protocol computing `A.run (u x ++ v₀)`. -/
private noncomputable def streamAlgToProtocolVal {σ α β X : Type*}
    (A : Streaming.Algorithm σ α β) (m b : ℕ) (enc : σ → BitString b)
    (u : X → List α) (v₀ : List α) : Protocol X Unit β :=
  let _ : Nonempty σ := ⟨A.init⟩
  Protocol.aliceSend b (fun x => enc (A.state (u x))) fun msg =>
    Protocol.output (A.output (A.stateFrom (Function.invFunOn enc (A.reachable m) msg) v₀))

private theorem depth_streamAlgToProtocolVal_le {σ α β X : Type*}
    (A : Streaming.Algorithm σ α β) (m b : ℕ) (enc : σ → BitString b)
    (u : X → List α) (v₀ : List α) :
    (streamAlgToProtocolVal A m b enc u v₀).depth ≤ b := by
  unfold streamAlgToProtocolVal
  simpa using Protocol.depth_aliceSend_le (d := 0) fun _ => by simp [Protocol.depth_output]

private theorem run_streamAlgToProtocolVal {σ α β X : Type*}
    (A : Streaming.Algorithm σ α β) {m b : ℕ} {enc : σ → BitString b}
    (henc : Set.InjOn enc (A.reachable m)) (u : X → List α) (v₀ : List α)
    {x : X} (hx : (u x).length ≤ m) :
    (streamAlgToProtocolVal A m b enc u v₀).run x () = A.run (u x ++ v₀) := by
  have : Nonempty σ := ⟨A.init⟩
  have hdec : Function.invFunOn enc (A.reachable m) (enc (A.state (u x))) = A.state (u x) :=
    henc.leftInvOn_invFunOn (A.state_mem_reachable hx)
  simp only [streamAlgToProtocolVal, Protocol.run_aliceSend, Protocol.run_output, hdec,
    Streaming.Algorithm.run, Streaming.Algorithm.state_append]

/-- Combined randomized lower-bound statement (Set Disjointness scaling) for a tournament problem
relation `R : Digraph (Fin n) → β → Prop` with gadget parameter `k`:
1. every public-coin protocol solving `R` on disjoint tournament partitions with error `≤ 1/3`
   satisfies `k ≤ 2^16 * μ.depth + 2^12`;
2. every randomized single-pass streaming algorithm with `SpaceLE (n * n) b` solving `R` on
   tournament edge streams with error `≤ 1/3` satisfies `k ≤ 2^16 * (b + 1) + 2^12`;
3. every randomized `q`-query directed cut-query algorithm solving `R` on tournaments with error
   `≤ 1/3` satisfies `k ≤ 2^16 * (2 * cutMsgBits n * q) + 2^12`. -/
@[expose] def TournamentDisjLowerBounds (n k : ℕ) {β : Type}
    (R : Digraph (Fin n) → β → Prop) : Prop :=
  (∀ μ : PublicCoin (Finset (Fin n × Fin n)) (Finset (Fin n × Fin n)) β,
    (∀ E_A E_B, Disjoint E_A E_B → IsTournament (digraphOfArcs (E_A ∪ E_B)) →
      μ.errorProb (fun A B z => R (digraphOfArcs (A ∪ B)) z) E_A E_B ≤ 1 / 3) →
    (k : ℕ∞) ≤ 2 ^ 16 * μ.depth + 2 ^ 12) ∧
  (∀ (σ : Type) (μ : Streaming.Randomized σ (Fin n × Fin n) β) (b : ℕ),
    μ.SpaceLE (n * n) b →
    (∀ (T : Digraph (Fin n)) (s : List (Fin n × Fin n)),
      IsTournament T → IsEdgeStream T s →
      (μ.toOuterMeasure {A | ¬ R T (A.run s)}).toReal ≤ 1 / 3) →
    k ≤ 2 ^ 16 * (b + 1) + 2 ^ 12) ∧
  (∀ (A : RandCutQueryAlg n β) (q : ℕ),
    (∀ (T : Digraph (Fin n)) [DecidableRel T.Adj], IsTournament T →
      (∀ ω ∈ A.dist.support, (A.runAlg ω).countQueries (ValueQuery.oracleOf (inCut T)) ≤ q) ∧
      (A.dist.toOuterMeasure
        {ω | ¬ R T ((A.runAlg ω).eval (ValueQuery.oracleOf (inCut T)))}).toReal ≤ 1 / 3) →
    k ≤ 2 ^ 16 * (2 * cutMsgBits n * q) + 2 ^ 12)

/-- Combined randomized lower-bound statement (injective-output scaling) for a tournament problem
relation `R : Digraph (Fin n) → β → Prop` with parameter `k`:
1. every public-coin protocol solving `R` on disjoint tournament partitions with error `≤ 1/3`
   satisfies `k ≤ μ.depth`;
2. every randomized single-pass streaming algorithm with `SpaceLE (n * n) b` solving `R` on
   tournament edge streams with error `≤ 1/3` satisfies `k ≤ b`;
3. every randomized `q`-query directed cut-query algorithm solving `R` on tournaments with error
   `≤ 1/3` satisfies `k ≤ 2 * cutMsgBits n * q`. -/
@[expose] def TournamentInjectiveLowerBounds (n k : ℕ) {β : Type}
    (R : Digraph (Fin n) → β → Prop) : Prop :=
  (∀ μ : PublicCoin (Finset (Fin n × Fin n)) (Finset (Fin n × Fin n)) β,
    (∀ E_A E_B, Disjoint E_A E_B → IsTournament (digraphOfArcs (E_A ∪ E_B)) →
      μ.errorProb (fun A B z => R (digraphOfArcs (A ∪ B)) z) E_A E_B ≤ 1 / 3) →
    (k : ℕ∞) ≤ μ.depth) ∧
  (∀ (σ : Type) (μ : Streaming.Randomized σ (Fin n × Fin n) β) (b : ℕ),
    μ.SpaceLE (n * n) b →
    (∀ (T : Digraph (Fin n)) (s : List (Fin n × Fin n)),
      IsTournament T → IsEdgeStream T s →
      (μ.toOuterMeasure {A | ¬ R T (A.run s)}).toReal ≤ 1 / 3) →
    k ≤ b) ∧
  (∀ (A : RandCutQueryAlg n β) (q : ℕ),
    (∀ (T : Digraph (Fin n)) [DecidableRel T.Adj], IsTournament T →
      (∀ ω ∈ A.dist.support, (A.runAlg ω).countQueries (ValueQuery.oracleOf (inCut T)) ≤ q) ∧
      (A.dist.toOuterMeasure
        {ω | ¬ R T ((A.runAlg ω).eval (ValueQuery.oracleOf (inCut T)))}).toReal ≤ 1 / 3) →
    k ≤ 2 * cutMsgBits n * q)

/-- Generic lower-bound transfer from a disjoint tournament partition encoding of `k`-bit
`disjointness` to randomized communication, streaming, and directed cut-query lower bounds. -/
theorem disjointness_reduction_bounds {n k : ℕ} {β : Type} (default : β)
    (R : Digraph (Fin n) → β → Prop) (d : β → Bool)
    (aliceArcs bobArcs : BitString k → Finset (Fin n × Fin n))
    (hdisj : ∀ x y, Disjoint (aliceArcs x) (bobArcs y))
    (htour : ∀ x y, IsTournament (digraphOfArcs (aliceArcs x ∪ bobArcs y)))
    (hdec : ∀ x y z, R (digraphOfArcs (aliceArcs x ∪ bobArcs y)) z → d z = disjointness x y) :
    TournamentDisjLowerBounds n k R := by
  have hcomm :
      ∀ μ : PublicCoin (Finset (Fin n × Fin n)) (Finset (Fin n × Fin n)) β,
        (∀ E_A E_B, Disjoint E_A E_B → IsTournament (digraphOfArcs (E_A ∪ E_B)) →
          μ.errorProb (fun A B z => R (digraphOfArcs (A ∪ B)) z) E_A E_B ≤ 1 / 3) →
        (k : ℕ∞) ≤ 2 ^ 16 * μ.depth + 2 ^ 12 := by
    intro μ hμ
    let f : Protocol (Finset (Fin n × Fin n)) (Finset (Fin n × Fin n)) β →
        Protocol (BitString k) (BitString k) Bool :=
      fun p => postMapProtocol d (p.comap aliceArcs bobArcs)
    let μ' : PublicCoin (BitString k) (BitString k) Bool := μ.map f
    have hsolves : μ'.Solves (1 / 3) (fun x y z => disjointness x y = z) Set.univ Set.univ := by
      intro x _ y _
      have herr := hμ (aliceArcs x) (bobArcs y) (hdisj x y) (htour x y)
      refine le_trans ?_ herr
      unfold PublicCoin.errorProb Probability.PMF.errorProb
      rw [PMF.toOuterMeasure_map_apply]
      refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
        (PMF.toOuterMeasure_mono _ ?_)
      rintro p ⟨hp_err, _⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, f, postMapProtocol_run,
        Protocol.run_comap] at hp_err ⊢
      intro hR
      exact hp_err (hdec x y _ hR).symm
    have hdepth : μ'.depth ≤ μ.depth := by
      refine PublicCoin.depth_le_iff.mpr fun q hq => ?_
      rw [PMF.mem_support_map_iff] at hq
      rcases hq with ⟨p, hp, rfl⟩
      have hdp : (f p).depth = p.depth := by
        simp [f, postMapProtocol_depth, Protocol.depth_comap]
      rw [hdp]
      exact PublicCoin.depth_le_depth hp
    have hcomp : PublicCoin.ecomplexityFun (1 / 3)
        (disjointness : BitString k → BitString k → Bool) ≤ μ.depth :=
      (PublicCoin.ecomplexity_le_depth hsolves).trans hdepth
    exact (PublicCoin.le_mul_ecomplexityFun_disjointness_add k).trans (by gcongr)
  refine ⟨hcomm, ?_, ?_⟩
  · -- (2) Streaming
    intro σ μ b hsp hsol
    have hcomp : PublicCoin.ecomplexityFun (1 / 3)
        (disjointness : BitString k → BitString k → Bool) ≤ (b + 1 : ℕ) := by
      refine Streaming.Randomized.ecomplexityFun_le_of_spaceLE μ hsp
        (fun x => arcsToStream n (aliceArcs x))
        (fun y => arcsToStream n (bobArcs y))
        (fun x => arcsToStream_length_le (aliceArcs x))
        d disjointness fun x y => ?_
      have hst := arcsToStream_append_isEdgeStream (hdisj x y)
      refine le_trans ?_ (hsol _ _ (htour x y) hst)
      refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
        (PMF.toOuterMeasure_mono _ ?_)
      rintro A ⟨hA, _⟩
      simp only [Set.mem_ofPred_eq] at hA ⊢
      intro hR
      exact hA (hdec x y _ hR)
    have hle : (k : ℕ∞) ≤ 2 ^ 16 * ((b + 1 : ℕ) : ℕ∞) + 2 ^ 12 :=
      (PublicCoin.le_mul_ecomplexityFun_disjointness_add k).trans (by gcongr)
    exact_mod_cast hle
  · -- (3) Cut-query
    intro A q hA
    let μ := randCutQueryToPublicCoin n q default A
    have hμ : ∀ E_A E_B, Disjoint E_A E_B → IsTournament (digraphOfArcs (E_A ∪ E_B)) →
        μ.errorProb (fun A' B' z => R (digraphOfArcs (A' ∪ B')) z) E_A E_B ≤ 1 / 3 := by
      intro E_A E_B hd hT
      have hAq := hA (digraphOfArcs (E_A ∪ E_B)) hT
      exact (randCutQueryToPublicCoin_errorProb_le n q default A hd hAq.1 _).trans hAq.2
    have hd_le := randCutQueryToPublicCoin_depth_le n q default A
    have hle : (k : ℕ∞) ≤ 2 ^ 16 * ((2 * cutMsgBits n * q : ℕ) : ℕ∞) + 2 ^ 12 :=
      (hcomm μ hμ).trans (by gcongr)
    exact_mod_cast hle

/-- Core Yao averaging bound: if a public-coin protocol `μ : PublicCoin X Y β` of depth `≤ d`
uniquely identifies `2^k` distinct outputs `target x` on inputs `(a x, b₀)` with error `≤ 1/3`,
then `k ≤ d`. -/
private theorem le_depth_of_injective_outputs {X Y β : Type*} {k d : ℕ}
    (μ : PublicCoin X Y β) (hdepth : μ.depth ≤ (d : ℕ))
    (a : BitString k → X) (b₀ : Y) (target : BitString k → β)
    (hinj : Function.Injective target)
    (R : X → Y → β → Prop)
    (huniq : ∀ x z, R (a x) b₀ z → z = target x)
    (hsol : ∀ x : BitString k, μ.errorProb R (a x) b₀ ≤ 1 / 3) :
    k ≤ d := by
  classical
  let ν₀ : PMF (BitString k) := PMF.uniformOfFintype (BitString k)
  let ν : PMF (X × Y) := ν₀.map fun x => (a x, b₀)
  have hsolves : μ.Solves (1 / 3) R (Set.range a) {b₀} := by
    rintro _ ⟨x, rfl⟩ _ rfl
    exact hsol x
  have hν_supp : ∀ q ∈ ν.support, q.1 ∈ Set.range a ∧ q.2 ∈ ({b₀} : Set Y) := by
    intro q hq
    rw [PMF.mem_support_map_iff] at hq
    rcases hq with ⟨x, _, rfl⟩
    exact ⟨⟨x, rfl⟩, rfl⟩
  obtain ⟨p, hp_supp, hp_err⟩ := hsolves.exists_distributionalError_le ν hν_supp
  have hp_depth : p.depth ≤ d := by
    have h1 : (p.depth : ℕ∞) ≤ (d : ℕ) := (PublicCoin.depth_le_depth hp_supp).trans hdepth
    exact_mod_cast h1
  -- Count the `x : BitString k` on which `p` outputs `target x`.
  let good : Finset (BitString k) := univ.filter fun x => p.run (a x) b₀ = target x
  have hgood_card : good.card ≤ 2 ^ d := by
    have hsub : good.image target ⊆ protocolLeafValues p := by
      intro z hz
      rcases mem_image.mp hz with ⟨x, hx, rfl⟩
      rw [← (mem_filter.mp hx).2]
      exact run_mem_protocolLeafValues p (a x) b₀
    calc good.card = (good.image target).card := (card_image_of_injective _ hinj).symm
      _ ≤ (protocolLeafValues p).card := card_le_card hsub
      _ ≤ p.leafCount := card_protocolLeafValues_le p
      _ ≤ 2 ^ p.depth := p.leafCount_le_two_pow_depth
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hp_depth
  -- Relate `p.distributionalError ν R` to `goodᶜ.card / 2^k`.
  have herr_ge : (goodᶜ.card : ℝ) / (2 ^ k : ℝ) ≤ p.distributionalError ν R := by
    unfold Protocol.distributionalError Probability.PMF.errorProb
    rw [PMF.toOuterMeasure_map_apply]
    have hmono : ν₀.toOuterMeasure {x : BitString k | x ∈ goodᶜ} ≤
        ν₀.toOuterMeasure ((fun x => (a x, b₀)) ⁻¹' {q : X × Y | ¬ R q.1 q.2 (p.run q.1 q.2)}) := by
      refine PMF.toOuterMeasure_mono _ ?_
      rintro x ⟨hx, _⟩
      simp only [Set.mem_ofPred_eq, mem_compl, good, mem_filter, mem_univ, true_and] at hx
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      intro hR
      exact hx (huniq x _ hR)
    have hreal := ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _) hmono
    refine le_trans ?_ hreal
    rw [Probability.PMF.toOuterMeasure_apply_toReal]
    have hsum : (∑ x : BitString k,
        if x ∈ ({y : BitString k | y ∈ goodᶜ} : Set (BitString k))
        then (ν₀ x).toReal else 0) = (goodᶜ.card : ℝ) / (2 ^ k : ℝ) := by
      have hterm : ∀ x : BitString k,
          (if x ∈ ({y : BitString k | y ∈ goodᶜ} : Set (BitString k))
            then (ν₀ x).toReal else 0) =
            if x ∈ goodᶜ then (1 : ℝ) / (2 ^ k : ℝ) else 0 := by
        intro x
        simp only [Set.mem_ofPred_eq, ν₀, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, BitString.card, one_div]
        split_ifs <;> simp
      simp_rw [hterm, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      ring
    exact (le_of_eq hsum.symm).trans_eq (sum_congr rfl fun x _ => by split_ifs <;> rfl)
  have hcompl : good.card + goodᶜ.card = 2 ^ k := by
    have := card_add_card_compl good
    simp
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hbad_le : (goodᶜ.card : ℝ) ≤ (2 ^ k : ℝ) / 3 := by
    have h1 : (goodᶜ.card : ℝ) / (2 ^ k : ℝ) ≤ 1 / 3 := herr_ge.trans hp_err
    have h2 := (div_le_iff₀ h2k_pos).mp h1
    linarith
  have hgood_ge : 2 * (2 ^ k : ℝ) ≤ 3 * (good.card : ℝ) := by
    have hcast : (good.card : ℝ) + (goodᶜ.card : ℝ) = (2 ^ k : ℝ) := by exact_mod_cast hcompl
    linarith
  have hnat : 2 * 2 ^ k ≤ 3 * 2 ^ d := by
    have hreal : (2 * 2 ^ k : ℝ) ≤ (3 * 2 ^ d : ℝ) := by
      have hg : (good.card : ℝ) ≤ (2 ^ d : ℝ) := by exact_mod_cast hgood_card
      linarith
    exact_mod_cast hreal
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ (d + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hlt
  have : 4 * 2 ^ d ≤ 2 * 2 ^ k := by
    calc 4 * 2 ^ d = 2 * 2 ^ (d + 1) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 hpow
  have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
  omega

/-- Generic lower-bound transfer from an injective `2^k`-size tournament family `(aliceArcs x,
bobArcs₀)` with unique valid output `target x`. -/
theorem injective_output_bounds {n k : ℕ} {β : Type} (default : β)
    (R : Digraph (Fin n) → β → Prop)
    (aliceArcs : BitString k → Finset (Fin n × Fin n))
    (bobArcs₀ : Finset (Fin n × Fin n))
    (target : BitString k → β)
    (hdisj : ∀ x, Disjoint (aliceArcs x) bobArcs₀)
    (htour : ∀ x, IsTournament (digraphOfArcs (aliceArcs x ∪ bobArcs₀)))
    (hinj : Function.Injective target)
    (huniq : ∀ x z, R (digraphOfArcs (aliceArcs x ∪ bobArcs₀)) z → z = target x) :
    TournamentInjectiveLowerBounds n k R := by
  have hcomm :
      ∀ μ : PublicCoin (Finset (Fin n × Fin n)) (Finset (Fin n × Fin n)) β,
        (∀ E_A E_B, Disjoint E_A E_B → IsTournament (digraphOfArcs (E_A ∪ E_B)) →
          μ.errorProb (fun A B z => R (digraphOfArcs (A ∪ B)) z) E_A E_B ≤ 1 / 3) →
        (k : ℕ∞) ≤ μ.depth := by
    intro μ hμ
    cases hd : μ.depth using ENat.recTopCoe with
    | top => simp
    | coe d =>
      have hle := le_depth_of_injective_outputs μ hd.le aliceArcs bobArcs₀ target hinj
        (fun A B z => R (digraphOfArcs (A ∪ B)) z) huniq
        (fun x => hμ (aliceArcs x) bobArcs₀ (hdisj x) (htour x))
      exact_mod_cast hle
  refine ⟨hcomm, ?_, ?_⟩
  · -- (2) Streaming
    intro σ μ b hsp hsol
    classical
    let u : BitString k → List (Fin n × Fin n) := fun x => arcsToStream n (aliceArcs x)
    let v₀ : List (Fin n × Fin n) := arcsToStream n bobArcs₀
    let P : Streaming.Algorithm σ (Fin n × Fin n) β → Protocol (BitString k) Unit β := fun A =>
      if h : A.SpaceLE (n * n) b then
        streamAlgToProtocolVal A (n * n) b h.choose u v₀
      else Protocol.output default
    let μ' : PublicCoin (BitString k) Unit β := μ.map P
    have hdepth : μ'.depth ≤ (b : ℕ) := by
      refine Probability.PMF.maxCost_map_le_of_le Protocol.depth P μ fun A hA => ?_
      simp only [P, dite_eq_left (hsp A hA)]
      exact depth_streamAlgToProtocolVal_le A (n * n) b _ u v₀
    refine le_depth_of_injective_outputs μ' hdepth id () target hinj
      (fun x _ z => R (digraphOfArcs (aliceArcs x ∪ bobArcs₀)) z) huniq fun x => ?_
    have hst := arcsToStream_append_isEdgeStream (hdisj x)
    refine le_trans ?_ (hsol _ _ (htour x) hst)
    unfold PublicCoin.errorProb Probability.PMF.errorProb
    rw [PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
      (PMF.toOuterMeasure_mono _ ?_)
    rintro A ⟨hA_err, hA_supp⟩
    have hs : A.SpaceLE (n * n) b := hsp A hA_supp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, id_eq, P, dite_eq_left hs] at hA_err ⊢
    have hrun := run_streamAlgToProtocolVal A hs.choose_spec u v₀
      (arcsToStream_length_le (aliceArcs x))
    rwa [hrun] at hA_err
  · -- (3) Cut-query
    intro A q hA
    let μ := randCutQueryToPublicCoin n q default A
    have hμ : ∀ E_A E_B, Disjoint E_A E_B → IsTournament (digraphOfArcs (E_A ∪ E_B)) →
        μ.errorProb (fun A' B' z => R (digraphOfArcs (A' ∪ B')) z) E_A E_B ≤ 1 / 3 := by
      intro E_A E_B hd hT
      have hAq := hA (digraphOfArcs (E_A ∪ E_B)) hT
      exact (randCutQueryToPublicCoin_errorProb_le n q default A hd hAq.1 _).trans hAq.2
    have hle := (hcomm μ hμ).trans (randCutQueryToPublicCoin_depth_le n q default A)
    exact_mod_cast hle

end GenericTransfer

section Gadget1Acyclic

/-- Alice's arcs in Gadget 1 (`n : ℕ`, `k = n / 3`): within block `i < n / 3`, orients
`{3i+1, 3i+2}` as `(3i+1, 3i+2)` when `x i = true` and `(3i+2, 3i+1)` when `x i = false`. -/
def gadget1Alice {n : ℕ} (x : BitString (n / 3)) : Finset (Fin n × Fin n) :=
  univ.filter fun e =>
    e.1.1 / 3 = e.2.1 / 3 ∧ e.1.1 / 3 < n / 3 ∧
      ((e.1.1 % 3 = 1 ∧ e.2.1 % 3 = 2 ∧ bitAt x (e.1.1 / 3) = true) ∨
       (e.1.1 % 3 = 2 ∧ e.2.1 % 3 = 1 ∧ bitAt x (e.1.1 / 3) = false))

/-- Bob's arcs in Gadget 1 (`n : ℕ`, `k = n / 3`): all forward inter-block arcs (`u/3 < v/3`), all
fixed `(3i, 3i+1)` arcs, `{3i, 3i+2}` oriented as `(3i+2, 3i)` when `y i = true` and `(3i, 3i+2)`
when `y i = false` for `i < n / 3`, plus `u < v` on any trailing vertices `≥ 3 * (n / 3)`. -/
def gadget1Bob {n : ℕ} (y : BitString (n / 3)) : Finset (Fin n × Fin n) :=
  univ.filter fun e =>
    e.1.1 / 3 < e.2.1 / 3 ∨
      (e.1.1 / 3 = e.2.1 / 3 ∧ e.1.1 / 3 < n / 3 ∧
        ((e.1.1 % 3 = 0 ∧ e.2.1 % 3 = 1) ∨
         (e.1.1 % 3 = 2 ∧ e.2.1 % 3 = 0 ∧ bitAt y (e.1.1 / 3) = true) ∨
         (e.1.1 % 3 = 0 ∧ e.2.1 % 3 = 2 ∧ bitAt y (e.1.1 / 3) = false))) ∨
      (e.1.1 / 3 = e.2.1 / 3 ∧ n / 3 ≤ e.1.1 / 3 ∧ e.1.1 < e.2.1)

private theorem gadget1_disjoint {n : ℕ} (x y : BitString (n / 3)) :
    Disjoint (gadget1Alice (n := n) x) (gadget1Bob (n := n) y) := by
  rw [disjoint_left]
  intro e hA hB
  simp only [gadget1Alice, gadget1Bob, mem_filter, mem_univ, true_and] at hA hB
  omega

private theorem gadget1_tournament {n : ℕ} (x y : BitString (n / 3)) :
    IsTournament (digraphOfArcs (gadget1Alice (n := n) x ∪ gadget1Bob (n := n) y)) := by
  constructor
  · rw [isLoopless_iff]
    intro u h
    simp only [digraphOfArcs_adj_iff, mem_union, gadget1Alice, gadget1Bob, mem_filter, mem_univ,
      true_and] at h
    omega
  · intro u v huv
    have hval : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
    simp only [digraphOfArcs_adj_iff, mem_union, gadget1Alice, gadget1Bob, mem_filter, mem_univ,
      true_and]
    by_cases hblk : u.1 / 3 = v.1 / 3
    · rw [hblk]
      by_cases hlt : v.1 / 3 < n / 3
      · have hres : (u.1 % 3 = 0 ∧ v.1 % 3 = 1) ∨ (u.1 % 3 = 0 ∧ v.1 % 3 = 2) ∨
            (u.1 % 3 = 1 ∧ v.1 % 3 = 0) ∨ (u.1 % 3 = 1 ∧ v.1 % 3 = 2) ∨
            (u.1 % 3 = 2 ∧ v.1 % 3 = 0) ∨ (u.1 % 3 = 2 ∧ v.1 % 3 = 1) := by omega
        rcases hres with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          cases hx : bitAt x (v.1 / 3) <;> cases hy : bitAt y (v.1 / 3) <;>
          simp [hlt, hu, hv]
      · have hge : n / 3 ≤ v.1 / 3 := by omega
        have hnot : ¬ v.1 / 3 < n / 3 := hlt
        rcases lt_or_gt_of_ne hval with h1 | h2
        · have hnot2 : ¬ v.1 < u.1 := by omega
          simp [h1, hge, hnot, hnot2]
        · have hnot1 : ¬ u.1 < v.1 := by omega
          simp [h2, hge, hnot, hnot1]
    · rcases lt_or_gt_of_ne hblk with hlt | hgt
      · have hnot : ¬ v.1 / 3 < u.1 / 3 := by omega
        have hne1 : u.1 / 3 ≠ v.1 / 3 := by omega
        have hne2 : v.1 / 3 ≠ u.1 / 3 := by omega
        simp [hlt, hnot, hne1, hne2]
      · have hnot : ¬ u.1 / 3 < v.1 / 3 := by omega
        have hne1 : u.1 / 3 ≠ v.1 / 3 := by omega
        have hne2 : v.1 / 3 ≠ u.1 / 3 := by omega
        simp [hgt, hnot, hne1, hne2]

private theorem gadget1_isAcyclic_iff {n : ℕ} (x y : BitString (n / 3)) :
    IsAcyclic (digraphOfArcs (gadget1Alice (n := n) x ∪ gadget1Bob (n := n) y)) ↔
      disjointness x y = true := by
  let T := digraphOfArcs (gadget1Alice (n := n) x ∪ gadget1Bob (n := n) y)
  constructor
  · intro hacyc
    simp only [disjointness, decide_eq_true_eq]
    intro i
    by_contra hboth
    have hxi : x i = true := by cases hx : x i <;> simp [hx] at hboth ⊢
    have hyi : y i = true := by cases hy : y i <;> simp [hxi, hy] at hboth ⊢
    have hi_bound : 3 * i.1 + 2 < n := by omega
    let a : Fin n := ⟨3 * i.1, by omega⟩
    let b : Fin n := ⟨3 * i.1 + 1, by omega⟩
    let c : Fin n := ⟨3 * i.1 + 2, by omega⟩
    have hba : bitAt x (b.1 / 3) = true := by
      have hdiv : b.1 / 3 = i.1 := by dsimp [b]; omega
      rw [hdiv, bitAt_of_lt x i.2]; exact hxi
    have hca_bit : bitAt y (c.1 / 3) = true := by
      have hdiv : c.1 / 3 = i.1 := by dsimp [c]; omega
      rw [hdiv, bitAt_of_lt y i.2]; exact hyi
    have hab : T.Adj a b := by
      simp only [T, digraphOfArcs_adj_iff, mem_union, gadget1Bob, mem_filter, mem_univ, true_and]
      right; right; left
      refine ⟨by dsimp [a, b]; omega, by dsimp [a]; omega,
        Or.inl ⟨by dsimp [a]; omega, by dsimp [b]; omega⟩⟩
    have hbc : T.Adj b c := by
      simp only [T, digraphOfArcs_adj_iff, mem_union, gadget1Alice, mem_filter, mem_univ, true_and]
      left
      exact ⟨by dsimp [b, c]; omega, by dsimp [b]; omega,
        Or.inl ⟨by dsimp [b]; omega, by dsimp [c]; omega, hba⟩⟩
    have hca : T.Adj c a := by
      simp only [T, digraphOfArcs_adj_iff, mem_union, gadget1Bob, mem_filter, mem_univ, true_and]
      right; right; left
      exact ⟨by dsimp [c, a]; omega, by dsimp [c]; omega,
        Or.inr (Or.inl ⟨by dsimp [c]; omega, by dsimp [a]; omega, hca_bit⟩)⟩
    have hcyc : Relation.TransGen T.Adj a a :=
      ((Relation.TransGen.single hab).tail hbc).tail hca
    exact (isAcyclic_iff.mp hacyc) a hcyc
  · intro hdisj
    simp only [disjointness, decide_eq_true_eq] at hdisj
    let r : Fin n → ℕ := fun v =>
      if v.1 / 3 < n / 3 then
        3 * (v.1 / 3) +
          if bitAt y (v.1 / 3) = false then
            if v.1 % 3 = 0 then 0
            else if v.1 % 3 = 1 then (if bitAt x (v.1 / 3) = true then 1 else 2)
            else (if bitAt x (v.1 / 3) = true then 2 else 1)
          else
            if v.1 % 3 = 2 then 0 else if v.1 % 3 = 0 then 1 else 2
      else v.1
    have hmono : ∀ u v : Fin n, T.Adj u v → r u < r v := by
      intro u v huv
      simp only [T, digraphOfArcs_adj_iff, mem_union, gadget1Alice, gadget1Bob, mem_filter,
        mem_univ, true_and] at huv
      by_cases hblk : u.1 / 3 = v.1 / 3
      · by_cases hv_lt : v.1 / 3 < n / 3
        · have hu_lt : u.1 / 3 < n / 3 := by omega
          have hxy : (bitAt x (v.1 / 3) && bitAt y (v.1 / 3)) = false := by
            rw [bitAt_of_lt x hv_lt, bitAt_of_lt y hv_lt]
            exact hdisj ⟨v.1 / 3, hv_lt⟩
          dsimp only [r]
          simp only [hu_lt, hv_lt, ↓reduceIte]
          rw [hblk] at huv ⊢
          cases hx : bitAt x (v.1 / 3) <;> cases hy : bitAt y (v.1 / 3) <;>
            simp only [hx, hy, Bool.and_true, Bool.and_false, reduceCtorEq, ↓reduceIte,
              and_false, and_true, or_false, false_or] at hxy huv ⊢ <;>
            split_ifs <;> omega
        · dsimp only [r]
          have hu_not : ¬ u.1 / 3 < n / 3 := by omega
          simp only [hu_not, hv_lt, ↓reduceIte]
          omega
      · dsimp only [r]
        have hlt : u.1 / 3 < v.1 / 3 := by omega
        split_ifs <;> omega
    rw [isAcyclic_iff]
    intro v hcyc
    have htrans : ∀ a b, Relation.TransGen T.Adj a b → r a < r b := by
      intro a b hab
      induction hab with
      | single h => exact hmono _ _ h
      | tail _ hbc ih => exact ih.trans (hmono _ _ hbc)
    exact lt_irrefl _ (htrans v v hcyc)

/-- **Corollary 1.4 (`cor:algs`, Acyclicity Lower Bounds)**: on `n`-vertex tournaments (with
`k = n / 3`), deciding acyclicity with error `≤ 1/3` requires `Ω(n)` bits of randomized public-coin
communication, `Ω(n)` bits of randomized single-pass streaming space, and `Ω(n / log n)`
randomized directed cut queries. -/
theorem cor_algs_lower_acyclic (n : ℕ) :
    TournamentDisjLowerBounds n (n / 3) (fun T (z : Bool) => (z = true ↔ IsAcyclic T)) :=
  disjointness_reduction_bounds false
    (fun T z => (z = true ↔ IsAcyclic T)) id (gadget1Alice (n := n)) (gadget1Bob (n := n))
    gadget1_disjoint gadget1_tournament fun x y z hz => by
      have h := hz.trans (gadget1_isAcyclic_iff x y)
      cases z <;> cases hdj : disjointness x y <;> simp [hdj] at h ⊢

/-- **Corollary 1.4 (`cor:algs`, Cutwidth Value Lower Bounds)**: on `n`-vertex tournaments (with
`k = n / 3`), computing `cutwidth T` with error `≤ 1/3` requires `Ω(n)` bits of randomized
communication, `Ω(n)` bits of randomized single-pass streaming space, and `Ω(n / log n)` randomized
cut queries. -/
theorem cor_algs_lower_cutwidth_val (n : ℕ) :
    TournamentDisjLowerBounds n (n / 3) (fun T (z : ℕ) => z = cutwidth T) :=
  disjointness_reduction_bounds 0
    (fun T z => z = cutwidth T) (fun z => decide (z = 0))
    (gadget1Alice (n := n)) (gadget1Bob (n := n))
    gadget1_disjoint gadget1_tournament fun x y z hz => by
      subst hz
      have hiff := (cutwidth_eq_zero_iff _ (gadget1_tournament x y).loopless).trans
        (gadget1_isAcyclic_iff x y)
      exact Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using hiff)

/-- **Corollary 1.4 (`cor:algs`, OLA Value Lower Bounds)**: on `n`-vertex tournaments (with
`k = n / 3`), computing `olaValue T` with error `≤ 1/3` requires `Ω(n)` bits of randomized
communication, `Ω(n)` bits of randomized single-pass streaming space, and `Ω(n / log n)` randomized
cut queries. -/
theorem cor_algs_lower_ola_val (n : ℕ) :
    TournamentDisjLowerBounds n (n / 3) (fun T (z : ℕ) => z = olaValue T) :=
  disjointness_reduction_bounds 0
    (fun T z => z = olaValue T) (fun z => decide (z = 0))
    (gadget1Alice (n := n)) (gadget1Bob (n := n))
    gadget1_disjoint gadget1_tournament fun x y z hz => by
      subst hz
      have hiff := (olaValue_eq_zero_iff _ (gadget1_tournament x y).loopless).trans
        (gadget1_isAcyclic_iff x y)
      exact Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using hiff)

end Gadget1Acyclic

section Gadget2Connectivity

/-- Alice's arcs in Gadget 2 (`n : ℕ`, `k = (n - 3) / 3`): on the core `3 * (k + 1)` vertices,
between adjacent 3-cycle layers `i` and `i + 1`, orients `{3i, 3(i+1)}` forward when `x i = true`
and backward when `x i = false`. -/
def gadget2Alice {n : ℕ} (x : BitString ((n - 3) / 3)) : Finset (Fin n × Fin n) :=
  let m := 3 * ((n - 3) / 3 + 1)
  univ.filter fun e =>
    e.1.1 < m ∧ e.2.1 < m ∧ e.1.1 % 3 = 0 ∧ e.2.1 % 3 = 0 ∧
      ((e.1.1 / 3 + 1 = e.2.1 / 3 ∧ bitAt x (e.1.1 / 3) = true) ∨
       (e.2.1 / 3 + 1 = e.1.1 / 3 ∧ bitAt x (e.2.1 / 3) = false))

/-- Bob's arcs in Gadget 2 (`n : ℕ`, `k = (n - 3) / 3`): on the core `m = 3 * (k + 1)` vertices,
places intra-layer directed 3-cycles, forward non-adjacent inter-layer arcs, forward adjacent
inter-layer arcs except `{3i, 3(i+1)}` and `{3i+1, 3(i+1)+1}`, and `{3i+1, 3(i+1)+1}` oriented by
`y i`; any trailing vertices `p ≥ m` receive `0 → p`, send `p → u` for `1 ≤ u < m`, and are
oriented `p₁ → p₂` for `p₁ < p₂`. -/
def gadget2Bob (n : ℕ) (y : BitString ((n - 3) / 3)) : Finset (Fin n × Fin n) :=
  let m := 3 * ((n - 3) / 3 + 1)
  univ.filter fun e =>
    (e.1.1 < m ∧ e.2.1 < m ∧
      ((e.1.1 / 3 = e.2.1 / 3 ∧
        ((e.1.1 % 3 = 0 ∧ e.2.1 % 3 = 1) ∨
         (e.1.1 % 3 = 1 ∧ e.2.1 % 3 = 2) ∨
         (e.1.1 % 3 = 2 ∧ e.2.1 % 3 = 0))) ∨
       (e.1.1 / 3 + 2 ≤ e.2.1 / 3) ∨
       (e.1.1 / 3 + 1 = e.2.1 / 3 ∧
         ¬ (e.1.1 % 3 = 0 ∧ e.2.1 % 3 = 0) ∧ ¬ (e.1.1 % 3 = 1 ∧ e.2.1 % 3 = 1)) ∨
       (e.1.1 % 3 = 1 ∧ e.2.1 % 3 = 1 ∧
         ((e.1.1 / 3 + 1 = e.2.1 / 3 ∧ bitAt y (e.1.1 / 3) = true) ∨
          (e.2.1 / 3 + 1 = e.1.1 / 3 ∧ bitAt y (e.2.1 / 3) = false))))) ∨
    (e.1.1 = 0 ∧ m ≤ e.2.1) ∨
    (m ≤ e.1.1 ∧ 1 ≤ e.2.1 ∧ e.2.1 < m) ∨
    (m ≤ e.1.1 ∧ m ≤ e.2.1 ∧ e.1.1 < e.2.1)

private theorem gadget2_disjoint {n : ℕ} (x y : BitString ((n - 3) / 3)) :
    Disjoint (gadget2Alice (n := n) x) (gadget2Bob n y) := by
  rw [disjoint_left]
  intro e hA hB
  simp only [gadget2Alice, gadget2Bob, mem_filter, mem_univ, true_and] at hA hB
  omega

private theorem gadget2_tournament {n : ℕ} (hn : 3 ≤ n) (x y : BitString ((n - 3) / 3)) :
    IsTournament (digraphOfArcs (gadget2Alice (n := n) x ∪ gadget2Bob n y)) := by
  constructor
  · rw [isLoopless_iff]
    intro u h
    simp only [digraphOfArcs_adj_iff, mem_union, gadget2Alice, gadget2Bob, mem_filter, mem_univ,
      true_and] at h
    omega
  · intro u v huv
    have hval : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
    simp only [digraphOfArcs_adj_iff, mem_union, gadget2Alice, gadget2Bob, mem_filter, mem_univ,
      true_and]
    by_cases hu : u.1 < 3 * ((n - 3) / 3 + 1)
    · by_cases hv : v.1 < 3 * ((n - 3) / 3 + 1)
      · have hnotu : ¬ 3 * ((n - 3) / 3 + 1) ≤ u.1 := by omega
        have hnotv : ¬ 3 * ((n - 3) / 3 + 1) ≤ v.1 := by omega
        have hdiv_cases : u.1 / 3 = v.1 / 3 ∨ u.1 / 3 + 1 = v.1 / 3 ∨ v.1 / 3 + 1 = u.1 / 3 ∨
            u.1 / 3 + 2 ≤ v.1 / 3 ∨ v.1 / 3 + 2 ≤ u.1 / 3 := by omega
        rcases hdiv_cases with heq | h1 | h2 | hge | hle
        · have hres : (u.1 % 3 = 0 ∧ v.1 % 3 = 1) ∨ (u.1 % 3 = 0 ∧ v.1 % 3 = 2) ∨
              (u.1 % 3 = 1 ∧ v.1 % 3 = 0) ∨ (u.1 % 3 = 1 ∧ v.1 % 3 = 2) ∨
              (u.1 % 3 = 2 ∧ v.1 % 3 = 0) ∨ (u.1 % 3 = 2 ∧ v.1 % 3 = 1) := by omega
          rcases hres with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ |
              ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;>
            simp [hu, hv, hnotu, hnotv, heq, hu1, hv1]
        · have hru : u.1 % 3 = 0 ∨ u.1 % 3 = 1 ∨ u.1 % 3 = 2 := by omega
          have hrv : v.1 % 3 = 0 ∨ v.1 % 3 = 1 ∨ v.1 % 3 = 2 := by omega
          have hne0 : u.1 / 3 ≠ v.1 / 3 := by omega
          have hne0' : v.1 / 3 ≠ u.1 / 3 := by omega
          have hne2 : v.1 / 3 + 1 ≠ u.1 / 3 := by omega
          have hne3 : ¬ u.1 / 3 + 2 ≤ v.1 / 3 := by omega
          have hne4 : ¬ v.1 / 3 + 2 ≤ u.1 / 3 := by omega
          rcases hru with hu1 | hu1 | hu1 <;> rcases hrv with hv1 | hv1 | hv1 <;>
            cases hx : bitAt x (u.1 / 3) <;> cases hy : bitAt y (u.1 / 3) <;>
            simp [hu, hv, hnotu, hnotv, h1, hne0, hne0', hne2, hne3, hne4, hu1, hv1]
        · have hru : u.1 % 3 = 0 ∨ u.1 % 3 = 1 ∨ u.1 % 3 = 2 := by omega
          have hrv : v.1 % 3 = 0 ∨ v.1 % 3 = 1 ∨ v.1 % 3 = 2 := by omega
          have hne0 : u.1 / 3 ≠ v.1 / 3 := by omega
          have hne0' : v.1 / 3 ≠ u.1 / 3 := by omega
          have hne1 : u.1 / 3 + 1 ≠ v.1 / 3 := by omega
          have hne3 : ¬ u.1 / 3 + 2 ≤ v.1 / 3 := by omega
          have hne4 : ¬ v.1 / 3 + 2 ≤ u.1 / 3 := by omega
          rcases hru with hu1 | hu1 | hu1 <;> rcases hrv with hv1 | hv1 | hv1 <;>
            cases hx : bitAt x (v.1 / 3) <;> cases hy : bitAt y (v.1 / 3) <;>
            simp [hu, hv, hnotu, hnotv, h2, hne0, hne0', hne1, hne3, hne4, hu1, hv1]
        · have hne0 : v.1 / 3 ≠ u.1 / 3 := by omega
          have hne1 : u.1 / 3 + 1 ≠ v.1 / 3 := by omega
          have hne2 : v.1 / 3 + 1 ≠ u.1 / 3 := by omega
          have hne4 : ¬ v.1 / 3 + 2 ≤ u.1 / 3 := by omega
          simp [hu, hv, hnotu, hnotv, hge, hne0, hne1, hne2, hne4]
        · have hne0 : u.1 / 3 ≠ v.1 / 3 := by omega
          have hne1 : u.1 / 3 + 1 ≠ v.1 / 3 := by omega
          have hne2 : v.1 / 3 + 1 ≠ u.1 / 3 := by omega
          have hne3 : ¬ u.1 / 3 + 2 ≤ v.1 / 3 := by omega
          simp [hu, hv, hnotu, hnotv, hle, hne0, hne1, hne2, hne3]
      · have hge : 3 * ((n - 3) / 3 + 1) ≤ v.1 := by omega
        by_cases hu0 : u.1 = 0
        · simp [hv, hge, hu0]
        · have hu1 : 1 ≤ u.1 := by omega
          have hnotu : ¬ 3 * ((n - 3) / 3 + 1) ≤ u.1 := by omega
          simp [hu, hv, hge, hnotu, hu0, hu1]
    · have hge : 3 * ((n - 3) / 3 + 1) ≤ u.1 := by omega
      by_cases hv : v.1 < 3 * ((n - 3) / 3 + 1)
      · by_cases hv0 : v.1 = 0
        · simp [hu, hge, hv0]
        · have hv1 : 1 ≤ v.1 := by omega
          have hnotv : ¬ 3 * ((n - 3) / 3 + 1) ≤ v.1 := by omega
          simp [hu, hv, hge, hnotv, hv0, hv1]
      · have hgev : 3 * ((n - 3) / 3 + 1) ≤ v.1 := by omega
        have hu0 : u.1 ≠ 0 := by omega
        have hv0 : v.1 ≠ 0 := by omega
        rcases lt_or_gt_of_ne hval with h1 | h2
        · have h1' : u < v := h1
          have hnot' : ¬ v < u := by omega
          simp [hu, hv, hge, hgev, hu0, hv0, h1', hnot']
        · have h2' : v < u := h2
          have hnot' : ¬ u < v := by omega
          simp [hu, hv, hge, hgev, hu0, hv0, h2', hnot']

private theorem gadget2_layer_reach {n : ℕ} (hn : 3 ≤ n) (x y : BitString ((n - 3) / 3))
    {u v : Fin n} (hu_lt : u.1 < 3 * ((n - 3) / 3 + 1)) (_hv_lt : v.1 < 3 * ((n - 3) / 3 + 1))
    (hblk : u.1 / 3 = v.1 / 3) :
    stReachable (digraphOfArcs (gadget2Alice (n := n) x ∪ gadget2Bob n y)) u v := by
  let T := digraphOfArcs (gadget2Alice (n := n) x ∪ gadget2Bob n y)
  generalize hr_eq : u.1 / 3 = r
  have hv_r : v.1 / 3 = r := hblk.symm.trans hr_eq
  have hr : 3 * r + 2 < 3 * ((n - 3) / 3 + 1) := by omega
  have hrn : 3 * r + 2 < n := by omega
  let a : Fin n := ⟨3 * r, by omega⟩
  let b : Fin n := ⟨3 * r + 1, by omega⟩
  let c : Fin n := ⟨3 * r + 2, by omega⟩
  have hab : T.Adj a b := by
    simp only [T, digraphOfArcs_adj_iff, mem_union, gadget2Bob, mem_filter, mem_univ, true_and]
    right; left
    refine ⟨by dsimp [a]; omega, by dsimp [b]; omega, Or.inl ⟨by dsimp [a, b]; omega,
      Or.inl ⟨by dsimp [a]; omega, by dsimp [b]; omega⟩⟩⟩
  have hbc : T.Adj b c := by
    simp only [T, digraphOfArcs_adj_iff, mem_union, gadget2Bob, mem_filter, mem_univ, true_and]
    right; left
    refine ⟨by dsimp [b]; omega, by dsimp [c]; omega, Or.inl ⟨by dsimp [b, c]; omega,
      Or.inr (Or.inl ⟨by dsimp [b]; omega, by dsimp [c]; omega⟩)⟩⟩
  have hca : T.Adj c a := by
    simp only [T, digraphOfArcs_adj_iff, mem_union, gadget2Bob, mem_filter, mem_univ, true_and]
    right; left
    refine ⟨by dsimp [c]; omega, by dsimp [a]; omega, Or.inl ⟨by dsimp [c, a]; omega,
      Or.inr (Or.inr ⟨by dsimp [c]; omega, by dsimp [a]; omega⟩)⟩⟩
  have hu : u = a ∨ u = b ∨ u = c := by
    rcases (by omega : u.1 = 3 * r ∨ u.1 = 3 * r + 1 ∨ u.1 = 3 * r + 2) with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  have hv : v = a ∨ v = b ∨ v = c := by
    rcases (by omega : v.1 = 3 * r ∨ v.1 = 3 * r + 1 ∨ v.1 = 3 * r + 2) with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rw [stReachable_iff]
  have hreach : ∀ p q : Fin n,
      (p = a ∨ p = b ∨ p = c) → (q = a ∨ q = b ∨ q = c) → Relation.ReflTransGen T.Adj p q := by
    rintro p q (rfl | rfl | rfl) (rfl | rfl | rfl)
    · exact .refl
    · exact Relation.ReflTransGen.single hab
    · exact (Relation.ReflTransGen.single hab).tail hbc
    · exact (Relation.ReflTransGen.single hbc).tail hca
    · exact .refl
    · exact Relation.ReflTransGen.single hbc
    · exact Relation.ReflTransGen.single hca
    · exact (Relation.ReflTransGen.single hca).tail hab
    · exact .refl
  exact hreach u v hu hv

private theorem gadget2_forward_reach {n : ℕ} (hn : 3 ≤ n) (x y : BitString ((n - 3) / 3))
    {u v : Fin n} (hu_lt : u.1 < 3 * ((n - 3) / 3 + 1)) (hv_lt : v.1 < 3 * ((n - 3) / 3 + 1))
    (hle : u.1 / 3 ≤ v.1 / 3) :
    stReachable (digraphOfArcs (gadget2Alice (n := n) x ∪ gadget2Bob n y)) u v := by
  let T := digraphOfArcs (gadget2Alice (n := n) x ∪ gadget2Bob n y)
  suffices h : ∀ d : ℕ, ∀ u v : Fin n,
      u.1 < 3 * ((n - 3) / 3 + 1) → v.1 < 3 * ((n - 3) / 3 + 1) →
      u.1 / 3 + d = v.1 / 3 → stReachable T u v from
    h (v.1 / 3 - u.1 / 3) u v hu_lt hv_lt (by omega)
  intro d
  induction d with
  | zero =>
    intro u v hu hv heq
    exact gadget2_layer_reach hn x y hu hv (by omega)
  | succ d ih =>
    intro u v hu hv heq
    have hc0_lt : 3 * (u.1 / 3) + 2 < 3 * ((n - 3) / 3 + 1) := by omega
    have hc1_lt : 3 * (u.1 / 3 + 1) + 2 < 3 * ((n - 3) / 3 + 1) := by omega
    let c0 : Fin n := ⟨3 * (u.1 / 3) + 2, by omega⟩
    let c1 : Fin n := ⟨3 * (u.1 / 3 + 1) + 2, by omega⟩
    have h1 : stReachable T u c0 :=
      gadget2_layer_reach hn x y hu hc0_lt (by dsimp [c0]; omega)
    have hstep : T.Adj c0 c1 := by
      simp only [T, digraphOfArcs_adj_iff, mem_union, gadget2Bob, mem_filter, mem_univ, true_and]
      right; left
      refine ⟨hc0_lt, hc1_lt, Or.inr (Or.inr (Or.inl ?_))⟩
      refine ⟨by dsimp [c0, c1]; omega, by dsimp [c0, c1]; omega, by dsimp [c0, c1]; omega⟩
    have h2 : stReachable T c1 v := ih c1 v hc1_lt hv (by dsimp [c1]; omega)
    rw [stReachable_iff] at h1 h2 ⊢
    exact (h1.tail hstep).trans h2

private theorem gadget2_backward_reach_of_disj {n : ℕ} (hn : 3 ≤ n)
    {x y : BitString ((n - 3) / 3)} (hdisj : disjointness x y = true)
    {u v : Fin n} (hu_lt : u.1 < 3 * ((n - 3) / 3 + 1)) (hv_lt : v.1 < 3 * ((n - 3) / 3 + 1))
    (hle : v.1 / 3 ≤ u.1 / 3) :
    stReachable (digraphOfArcs (gadget2Alice (n := n) x ∪ gadget2Bob n y)) u v := by
  let T := digraphOfArcs (gadget2Alice (n := n) x ∪ gadget2Bob n y)
  simp only [disjointness, decide_eq_true_eq] at hdisj
  suffices h : ∀ d : ℕ, ∀ u v : Fin n,
      u.1 < 3 * ((n - 3) / 3 + 1) → v.1 < 3 * ((n - 3) / 3 + 1) →
      v.1 / 3 + d = u.1 / 3 → stReachable T u v from
    h (u.1 / 3 - v.1 / 3) u v hu_lt hv_lt (by omega)
  intro d
  induction d with
  | zero =>
    intro u v hu hv heq
    exact gadget2_layer_reach hn x y hu hv (by omega)
  | succ d ih =>
    intro u v hu hv heq
    have hi_lt : v.1 / 3 + d < (n - 3) / 3 := by omega
    let i : Fin ((n - 3) / 3) := ⟨v.1 / 3 + d, hi_lt⟩
    have hxy := hdisj i
    have hcases : x i = false ∨ y i = false := by
      cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hxy ⊢
    rcases hcases with hxf | hyf
    · have ha1_lt : 3 * (i.1 + 1) < 3 * ((n - 3) / 3 + 1) := by dsimp [i]; omega
      have ha0_lt : 3 * i.1 < 3 * ((n - 3) / 3 + 1) := by dsimp [i]; omega
      let a1 : Fin n := ⟨3 * (i.1 + 1), by omega⟩
      let a0 : Fin n := ⟨3 * i.1, by omega⟩
      have ha0_div : a0.1 / 3 = i.1 := by dsimp [a0]; omega
      have hbit : bitAt x (a0.1 / 3) = false := by
        rw [ha0_div, bitAt_of_lt x i.2]; exact hxf
      have h1 : stReachable T u a1 :=
        gadget2_layer_reach hn x y hu ha1_lt (by dsimp [a1, i]; omega)
      have hstep : T.Adj a1 a0 := by
        simp only [T, digraphOfArcs_adj_iff, mem_union, gadget2Alice, mem_filter, mem_univ,
          true_and]
        left
        exact ⟨ha1_lt, ha0_lt, by dsimp [a1]; omega, by dsimp [a0]; omega,
          Or.inr ⟨by dsimp [a0, a1]; omega, hbit⟩⟩
      have h2 : stReachable T a0 v := ih a0 v ha0_lt hv (by dsimp [a0, i]; omega)
      rw [stReachable_iff] at h1 h2 ⊢
      exact (h1.tail hstep).trans h2
    · have hb1_lt : 3 * (i.1 + 1) + 1 < 3 * ((n - 3) / 3 + 1) := by dsimp [i]; omega
      have hb0_lt : 3 * i.1 + 1 < 3 * ((n - 3) / 3 + 1) := by dsimp [i]; omega
      let b1 : Fin n := ⟨3 * (i.1 + 1) + 1, by omega⟩
      let b0 : Fin n := ⟨3 * i.1 + 1, by omega⟩
      have hb0_div : b0.1 / 3 = i.1 := by dsimp [b0]; omega
      have hbit : bitAt y (b0.1 / 3) = false := by
        rw [hb0_div, bitAt_of_lt y i.2]; exact hyf
      have h1 : stReachable T u b1 :=
        gadget2_layer_reach hn x y hu hb1_lt (by dsimp [b1, i]; omega)
      have hstep : T.Adj b1 b0 := by
        simp only [T, digraphOfArcs_adj_iff, mem_union, gadget2Bob, mem_filter, mem_univ, true_and]
        right; left
        refine ⟨hb1_lt, hb0_lt, Or.inr (Or.inr (Or.inr ?_))⟩
        exact ⟨by dsimp [b1]; omega, by dsimp [b0]; omega,
          Or.inr ⟨by dsimp [b0, b1]; omega, hbit⟩⟩
      have h2 : stReachable T b0 v := ih b0 v hb0_lt hv (by dsimp [b0, i]; omega)
      rw [stReachable_iff] at h1 h2 ⊢
      exact (h1.tail hstep).trans h2

private theorem gadget2_not_reach_of_not_disj {n : ℕ} (hn : 3 ≤ n)
    {x y : BitString ((n - 3) / 3)} (hnot : disjointness x y = false) :
    ¬ stReachable (digraphOfArcs (gadget2Alice (n := n) x ∪ gadget2Bob n y))
      ⟨3 * ((n - 3) / 3) + 2, by omega⟩ ⟨0, by omega⟩ := by
  let T := digraphOfArcs (gadget2Alice (n := n) x ∪ gadget2Bob n y)
  let m := 3 * ((n - 3) / 3 + 1)
  simp only [disjointness, decide_eq_false_iff_not, not_forall] at hnot
  rcases hnot with ⟨i, hi⟩
  have hxi : x i = true := by cases hx : x i <;> simp [hx] at hi ⊢
  have hyi : y i = true := by cases hy : y i <;> simp [hxi, hy] at hi ⊢
  have hno_cross : ∀ u v : Fin n, T.Adj u v →
      u.1 < m ∧ i.1 + 1 ≤ u.1 / 3 → v.1 < m ∧ i.1 + 1 ≤ v.1 / 3 := by
    intro u v huv ⟨hu_m, hu⟩
    simp only [T, digraphOfArcs_adj_iff, mem_union, gadget2Alice, gadget2Bob, mem_filter, mem_univ,
      true_and] at huv
    have hv_m : v.1 < m := by
      rcases huv with hA | hB
      · exact hA.2.1
      · rcases hB with hB1 | hB2 | hB3 | hB4 <;> omega
    refine ⟨hv_m, ?_⟩
    by_contra hv
    push Not at hv
    rcases huv with ⟨_, _, h1, h2, h3 | ⟨h4, h5⟩⟩ | hB
    · omega
    · have hveq : v.1 / 3 = i.1 := by omega
      rw [hveq, bitAt_of_lt x i.2, hxi] at h5
      simp at h5
    · rcases hB with ⟨_, _, hB1 | hB2 | hB3 | ⟨h1, h2, h3 | ⟨h4, h5⟩⟩⟩ | hB2 | hB3 | hB4
      · omega
      · omega
      · omega
      · omega
      · have hveq : v.1 / 3 = i.1 := by omega
        rw [hveq, bitAt_of_lt y i.2, hyi] at h5
        simp at h5
      · omega
      · omega
      · omega
  intro hreach
  rw [stReachable_iff] at hreach
  have hpres : ∀ a b : Fin n, Relation.ReflTransGen T.Adj a b →
      (a.1 < m ∧ i.1 + 1 ≤ a.1 / 3) → b.1 < m ∧ i.1 + 1 ≤ b.1 / 3 := by
    intro a b hab
    induction hab with
    | refl => intro ha; exact ha
    | tail _ hbc ih => intro ha; exact hno_cross _ _ hbc (ih ha)
  have hstart : (⟨3 * ((n - 3) / 3) + 2, by omega⟩ : Fin n).1 < m ∧
      i.1 + 1 ≤ (⟨3 * ((n - 3) / 3) + 2, by omega⟩ : Fin n).1 / 3 := by
    dsimp [m]
    omega
  have hbad := hpres _ _ hreach hstart
  change _ ∧ i.1 + 1 ≤ 0 / 3 at hbad
  omega

private theorem gadget2_equivalences {n : ℕ} (hn : 3 ≤ n) (x y : BitString ((n - 3) / 3)) :
    let T := digraphOfArcs (gadget2Alice (n := n) x ∪ gadget2Bob n y)
    let s : Fin n := ⟨0, by omega⟩
    let t : Fin n := ⟨3 * ((n - 3) / 3) + 2, by omega⟩
    (IsStronglyConnected T ↔ disjointness x y = true) ∧
    (stReachable T t s ↔ disjointness x y = true) ∧
    (sccPartition T = {univ} ↔ disjointness x y = true) ∧
    (0 < globalMinCut T ↔ disjointness x y = true) := by
  intro T s t
  have hs_lt : s.1 < 3 * ((n - 3) / 3 + 1) := by dsimp [s]; omega
  have ht_lt : t.1 < 3 * ((n - 3) / 3 + 1) := by dsimp [t]; omega
  have hsc : IsStronglyConnected T ↔ disjointness x y = true := by
    rw [isStronglyConnected_iff]
    constructor
    · intro h
      cases hdj : disjointness x y
      · exfalso
        exact gadget2_not_reach_of_not_disj hn hdj (h t s)
      · rfl
    · intro hdj u v
      let v1 : Fin n := ⟨1, by omega⟩
      have hv1_lt : v1.1 < 3 * ((n - 3) / 3 + 1) := by dsimp [v1]; omega
      have hcore : ∀ a b : Fin n,
          a.1 < 3 * ((n - 3) / 3 + 1) → b.1 < 3 * ((n - 3) / 3 + 1) → stReachable T a b := by
        intro a b ha hb
        by_cases hle : a.1 / 3 ≤ b.1 / 3
        · exact gadget2_forward_reach hn x y ha hb hle
        · exact gadget2_backward_reach_of_disj hn hdj ha hb (by omega)
      have hu_s : stReachable T u s := by
        by_cases hu : u.1 < 3 * ((n - 3) / 3 + 1)
        · exact hcore u s hu hs_lt
        · have hstep : T.Adj u v1 := by
            simp only [T, digraphOfArcs_adj_iff, mem_union, gadget2Bob, mem_filter, mem_univ,
              true_and]
            right; right; right; left
            exact ⟨by omega, by dsimp [v1]; omega, by dsimp [v1]; omega⟩
          have hrest := hcore v1 s hv1_lt hs_lt
          rw [stReachable_iff] at hrest ⊢
          exact Relation.ReflTransGen.head hstep hrest
      have hs_v : stReachable T s v := by
        by_cases hv : v.1 < 3 * ((n - 3) / 3 + 1)
        · exact hcore s v hs_lt hv
        · have hstep : T.Adj s v := by
            simp only [T, digraphOfArcs_adj_iff, mem_union, gadget2Bob, mem_filter, mem_univ,
              true_and]
            right; right; left
            exact ⟨rfl, by omega⟩
          rw [stReachable_iff]
          exact Relation.ReflTransGen.single hstep
      rw [stReachable_iff] at hu_s hs_v ⊢
      exact hu_s.trans hs_v
  have hreach : stReachable T t s ↔ disjointness x y = true := by
    constructor
    · intro h
      cases hdj : disjointness x y
      · exfalso; exact gadget2_not_reach_of_not_disj hn hdj h
      · rfl
    · intro hdj
      exact (isStronglyConnected_iff.mp (hsc.mpr hdj)) t s
  have hscc : sccPartition T = {univ} ↔ disjointness x y = true :=
    (sccPartition_eq_singleton_univ_iff T (by omega)).trans hsc
  have hmincut : 0 < globalMinCut T ↔ disjointness x y = true :=
    (globalMinCut_pos_iff T (by omega)).trans hsc
  exact ⟨hsc, hreach, hscc, hmincut⟩

/-- **Corollary 1.4 (`cor:algs`, Strong Connectivity Lower Bounds)**: on `n`-vertex tournaments
(with `k = (n - 3) / 3`), deciding strong connectivity with error `≤ 1/3` requires `Ω(n)` bits of
randomized communication, `Ω(n)` bits of randomized single-pass streaming space, and `Ω(n / log n)`
randomized directed cut queries. -/
theorem cor_algs_lower_strongConn (n : ℕ) :
    TournamentDisjLowerBounds n ((n - 3) / 3)
      (fun T (z : Bool) => (z = true ↔ IsStronglyConnected T)) := by
  by_cases hn : 3 ≤ n
  · exact disjointness_reduction_bounds false
      (fun T z => (z = true ↔ IsStronglyConnected T)) id
      (gadget2Alice (n := n)) (gadget2Bob n)
      gadget2_disjoint (gadget2_tournament hn) fun x y z hz => by
        have h := hz.trans (gadget2_equivalences hn x y).1
        cases z <;> cases hdj : disjointness x y <;> simp [hdj] at h ⊢
  · have hzero : (n - 3) / 3 = 0 := by omega
    rw [hzero]
    exact ⟨fun _ _ => by simp, fun _ _ _ _ _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩

/-- **Corollary 1.4 (`cor:algs`, `s,t`-Reachability Lower Bounds)**: on `n`-vertex tournaments
(`3 ≤ n`, `k = (n - 3) / 3`) with `s = ⟨3 * ((n - 3) / 3) + 2, _⟩`, `t = ⟨0, _⟩`, deciding
`stReachable T s t` with error `≤ 1/3` requires `Ω(n)` randomized communication, `Ω(n)` randomized
streaming space, and `Ω(n / log n)` randomized directed cut queries. -/
theorem cor_algs_lower_stReachable (n : ℕ) (hn : 3 ≤ n) :
    TournamentDisjLowerBounds n ((n - 3) / 3)
      (fun T (z : Bool) =>
        (z = true ↔ stReachable T ⟨3 * ((n - 3) / 3) + 2, by omega⟩ ⟨0, by omega⟩)) :=
  disjointness_reduction_bounds false
    (fun T z => (z = true ↔ stReachable T ⟨3 * ((n - 3) / 3) + 2, by omega⟩ ⟨0, by omega⟩)) id
    (gadget2Alice (n := n)) (gadget2Bob n)
    gadget2_disjoint (gadget2_tournament hn) fun x y z hz => by
      have h := hz.trans (gadget2_equivalences hn x y).2.1
      cases z <;> cases hdj : disjointness x y <;> simp [hdj] at h ⊢

/-- **Corollary 1.4 (`cor:algs`, SCC Decomposition Lower Bounds)**: on `n`-vertex tournaments (with
`k = (n - 3) / 3`), computing `sccPartition T` with error `≤ 1/3` requires `Ω(n)` randomized
communication, `Ω(n)` randomized streaming space, and `Ω(n / log n)` randomized cut queries. -/
theorem cor_algs_lower_scc (n : ℕ) :
    TournamentDisjLowerBounds n ((n - 3) / 3)
      (fun T (z : Finset (Finset (Fin n))) => z = sccPartition T) := by
  by_cases hn : 3 ≤ n
  · exact disjointness_reduction_bounds ∅
      (fun T z => z = sccPartition T) (fun z => decide (z = {univ}))
      (gadget2Alice (n := n)) (gadget2Bob n)
      gadget2_disjoint (gadget2_tournament hn) fun x y z hz => by
        subst hz
        have h := (gadget2_equivalences hn x y).2.2.1
        exact Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using h)
  · have hzero : (n - 3) / 3 = 0 := by omega
    rw [hzero]
    exact ⟨fun _ _ => by simp, fun _ _ _ _ _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩

/-- **Corollary 1.4 (`cor:algs`, SCC Condensation / SCC-Graph Lower Bounds)**: on `n`-vertex
tournaments (`k = (n - 3) / 3`), outputting an SCC condensation list `L` with condensation
SCC-graph order (`IsSCCCondensation (adjList T) L` and `(sccCondensationGraph T L).Adj i j ↔ i < j`)
with error `≤ 1/3` requires `Ω(n)` randomized communication, `Ω(n)` randomized streaming space, and
`Ω(n / log n)` randomized directed cut queries. -/
theorem cor_algs_lower_sccCondensation (n : ℕ) :
    TournamentDisjLowerBounds n ((n - 3) / 3)
      (fun T (L : List (List (Fin n))) =>
        @Cslib.Algorithms.Lean.DFS.IsSCCCondensation (Fin n)
          (@adjList n T (Classical.decRel T.Adj)) L ∧
        ∀ i j : Fin L.length, (sccCondensationGraph T L).Adj i j ↔ i.1 < j.1) := by
  by_cases hn : 3 ≤ n
  · refine disjointness_reduction_bounds []
      (fun T (L : List (List (Fin n))) =>
        @Cslib.Algorithms.Lean.DFS.IsSCCCondensation (Fin n)
          (@adjList n T (Classical.decRel T.Adj)) L ∧
        ∀ i j : Fin L.length, (sccCondensationGraph T L).Adj i j ↔ i.1 < j.1)
      (fun L => decide (L.length = 1))
      (gadget2Alice (n := n)) (gadget2Bob n)
      gadget2_disjoint (gadget2_tournament hn) ?_
    intro x y L ⟨hL, _⟩
    let T := digraphOfArcs (gadget2Alice (n := n) x ∪ gadget2Bob n y)
    have hsc : L.length = 1 ↔ IsStronglyConnected T := by
      constructor
      · intro hlen
        obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen
        subst hc
        rw [isStronglyConnected_iff]
        intro u v
        have hu : u ∈ c := by simpa using hL.mem_flatten u
        have hv : v ∈ c := by simpa using hL.mem_flatten v
        have hrel : Cslib.Algorithms.Lean.DFS.StronglyConnected
            (@adjList n T (Classical.decRel T.Adj)) u v :=
          (hL.same_comp_iff u v).mp ⟨c, List.mem_singleton_self c, hu, hv⟩
        exact stReachable_iff.mpr
          ((@reflTransGen_edge_adjList_iff n T (Classical.decRel T.Adj) u v).mp hrel.1)
      · intro hstrong
        have hlen_pos : 0 < L.length := by
          obtain ⟨c, hc_mem, _⟩ := List.mem_flatten.mp (hL.mem_flatten ⟨0, by omega⟩)
          exact List.length_pos_of_mem hc_mem
        rcases List.exists_cons_of_length_pos hlen_pos with ⟨c, rest, rfl⟩
        have hall : ∀ v : Fin n, v ∈ c := by
          obtain ⟨w, hw_mem⟩ := List.exists_mem_of_ne_nil c (hL.ne_nil c List.mem_cons_self)
          intro v
          have hrel : Cslib.Algorithms.Lean.DFS.StronglyConnected
              (@adjList n T (Classical.decRel T.Adj)) w v :=
            ⟨(@reflTransGen_edge_adjList_iff n T (Classical.decRel T.Adj) w v).mpr
              (stReachable_iff.mp (isStronglyConnected_iff.mp hstrong w v)),
             (@reflTransGen_edge_adjList_iff n T (Classical.decRel T.Adj) v w).mpr
              (stReachable_iff.mp (isStronglyConnected_iff.mp hstrong v w))⟩
          obtain ⟨d, hd_mem, hw_d, hv_d⟩ := (hL.same_comp_iff w v).mpr hrel
          rcases List.mem_cons.mp hd_mem with rfl | hd_rest
          · exact hv_d
          · exfalso
            have hnd := hL.nodup_flatten
            rw [List.flatten_cons, List.nodup_append] at hnd
            exact hnd.2.2 w hw_mem w (List.mem_flatten.mpr ⟨d, hd_rest, hw_d⟩) rfl
        have hrest : rest = [] := by
          by_contra hne
          obtain ⟨d, _, hd_tail⟩ := List.exists_cons_of_ne_nil hne
          obtain ⟨u, hu_d⟩ := List.exists_mem_of_ne_nil d
            (hL.ne_nil d (List.mem_cons_of_mem c (hd_tail ▸ List.mem_cons_self)))
          have hnd := hL.nodup_flatten
          rw [List.flatten_cons, List.nodup_append] at hnd
          exact hnd.2.2 u (hall u) u
            (List.mem_flatten.mpr ⟨d, hd_tail ▸ List.mem_cons_self, hu_d⟩) rfl
        simp [hrest]
    have h := hsc.trans (gadget2_equivalences hn x y).1
    exact Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using h)
  · have hzero : (n - 3) / 3 = 0 := by omega
    rw [hzero]
    exact ⟨fun _ _ => by simp, fun _ _ _ _ _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩

/-- **Corollary 1.4 (`cor:algs`, Global Minimum Cut Lower Bounds)**: on `n`-vertex tournaments (with
`k = (n - 3) / 3`), computing `globalMinCut T` with error `≤ 1/3` requires `Ω(n)` randomized
communication, `Ω(n)` randomized streaming space, and `Ω(n / log n)` randomized cut queries. -/
theorem cor_algs_lower_globalMinCut (n : ℕ) :
    TournamentDisjLowerBounds n ((n - 3) / 3) (fun T (z : ℕ) => z = globalMinCut T) := by
  by_cases hn : 3 ≤ n
  · exact disjointness_reduction_bounds 0
      (fun T z => z = globalMinCut T) (fun z => decide (0 < z))
      (gadget2Alice (n := n)) (gadget2Bob n)
      gadget2_disjoint (gadget2_tournament hn) fun x y z hz => by
        subst hz
        have h := (gadget2_equivalences hn x y).2.2.2
        exact Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using h)
  · have hzero : (n - 3) / 3 = 0 := by omega
    rw [hzero]
    exact ⟨fun _ _ => by simp, fun _ _ _ _ _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩

/-- **Corollary 1.4 (`cor:algs`, `s,t`-Minimum Cut Lower Bounds)**: on `n`-vertex tournaments
(`3 ≤ n`, `k = (n - 3) / 3`) with `s = ⟨0, _⟩`, `t = ⟨3 * ((n - 3) / 3) + 2, _⟩`, computing
`stMinCut T s t` with error `≤ 1/3` requires `Ω(n)` randomized communication, `Ω(n)` randomized
streaming space, and `Ω(n / log n)` randomized cut queries. -/
theorem cor_algs_lower_stMinCut (n : ℕ) (hn : 3 ≤ n) :
    TournamentDisjLowerBounds n ((n - 3) / 3)
      (fun T (z : ℕ) => z = stMinCut T ⟨0, by omega⟩ ⟨3 * ((n - 3) / 3) + 2, by omega⟩) :=
  disjointness_reduction_bounds 0
    (fun T z => z = stMinCut T ⟨0, by omega⟩ ⟨3 * ((n - 3) / 3) + 2, by omega⟩)
    (fun z => decide (0 < z))
    (gadget2Alice (n := n)) (gadget2Bob n)
    gadget2_disjoint (gadget2_tournament hn) fun x y z hz => by
      subst hz
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨3 * ((n - 3) / 3) + 2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      have h := (stMinCut_pos_iff _ hne).trans (gadget2_equivalences hn x y).2.1
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using h)

end Gadget2Connectivity

section Gadget3Orderings

/-- Any tournament admits at most one topological ordering: the rank `σ.symm u` of each vertex
equals its indegree `inDeg T u`. -/
theorem unique_topologicalOrdering_of_tournament {n : ℕ} {T : Digraph (Fin n)} (hT : IsTournament T)
    {σ τ : Equiv.Perm (Fin n)} (hσ : IsTopologicalOrdering T σ) (hτ : IsTopologicalOrdering T τ) :
    σ = τ := by
  classical
  have hrank : ∀ π : Equiv.Perm (Fin n), IsTopologicalOrdering T π →
      ∀ u : Fin n, (π.symm u).1 = inDeg T u := by
    intro π hπ u
    have hπ' := isTopologicalOrdering_iff.mp hπ
    have hset : (univ.filter fun w : Fin n => T.Adj w u) =
        univ.filter fun w : Fin n => (π.symm w).1 < (π.symm u).1 := by
      ext w
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hwu
        exact hπ' w u hwu
      · intro hlt
        have hne : w ≠ u := fun h => by subst h; omega
        by_contra hnot
        have huw : T.Adj u w := (hT.2 w u hne).not_left.mp hnot
        have hlt2 : (π.symm u).1 < (π.symm w).1 := hπ' u w huw
        omega
    rw [inDeg_eq_card_filter, hset]
    have hbij : (univ.filter fun w : Fin n => (π.symm w).1 < (π.symm u).1).card =
        (range (π.symm u).1).card := by
      refine card_bij (fun w _ => (π.symm w).1) ?_ ?_ ?_
      · intro w hw; simpa [mem_range] using hw
      · intro w₁ _ w₂ _ h; exact π.symm.injective (Fin.ext h)
      · intro j hj
        have hj' : j < (π.symm u).1 := mem_range.mp hj
        refine ⟨π ⟨j, by omega⟩, ?_, by simp⟩
        simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
        exact hj'
    rw [hbij, card_range]
  have hsymm : σ.symm = τ.symm := by
    ext u
    rw [hrank σ hσ u, hrank τ hτ u]
  exact Equiv.symm_bijective.injective hsymm

/-- Alice's arcs in Gadget 3 (`n : ℕ`, `k = n / 2`): within pair `i < n / 2`, orients `{2i, 2i+1}`
as `(2i, 2i+1)` when `x i = false` and `(2i+1, 2i)` when `x i = true`. -/
def gadget3Alice {n : ℕ} (x : BitString (n / 2)) : Finset (Fin n × Fin n) :=
  univ.filter fun e =>
    e.1.1 / 2 = e.2.1 / 2 ∧ e.1.1 / 2 < n / 2 ∧
      ((e.1.1 % 2 = 0 ∧ e.2.1 % 2 = 1 ∧ bitAt x (e.1.1 / 2) = false) ∨
       (e.1.1 % 2 = 1 ∧ e.2.1 % 2 = 0 ∧ bitAt x (e.1.1 / 2) = true))

/-- Bob's fixed arcs in Gadget 3 (`n : ℕ`): all forward inter-pair arcs (`u/2 < v/2`). -/
def gadget3Bob (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun e => e.1.1 / 2 < e.2.1 / 2

private def gadget3Swap {n : ℕ} (x : BitString (n / 2)) (v : Fin n) : Fin n :=
  if hv : v.1 / 2 < n / 2 then
    if bitAt x (v.1 / 2) = true then
      if hpar : v.1 % 2 = 0 then ⟨v.1 + 1, by omega⟩ else ⟨v.1 - 1, by omega⟩
    else v
  else v

private theorem gadget3Swap_invol {n : ℕ} (x : BitString (n / 2)) :
    Function.Involutive (gadget3Swap x) := by
  intro v
  unfold gadget3Swap
  by_cases hv : v.1 / 2 < n / 2
  · simp only [hv, ↓reduceDIte]
    by_cases hxi : bitAt x (v.1 / 2) = true
    · simp only [hxi, ↓reduceIte]
      by_cases hpar : v.1 % 2 = 0
      · simp only [hpar, ↓reduceDIte]
        have hv' : (v.1 + 1) / 2 < n / 2 := by omega
        have hdiv : (v.1 + 1) / 2 = v.1 / 2 := by omega
        have hpar' : ¬ (v.1 + 1) % 2 = 0 := by omega
        rw [dite_eq_left hv', ite_eq_left (by rw [hdiv]; exact hxi), dite_eq_right hpar']
        ext; simp
      · simp only [hpar, ↓reduceDIte]
        have hv' : (v.1 - 1) / 2 < n / 2 := by omega
        have hdiv : (v.1 - 1) / 2 = v.1 / 2 := by omega
        have hpar' : (v.1 - 1) % 2 = 0 := by omega
        rw [dite_eq_left hv', ite_eq_left (by rw [hdiv]; exact hxi), dite_eq_left hpar']
        ext; dsimp; omega
    · simp [hv, hxi]
  · simp [hv]

/-- Unique topological / optimal-cutwidth / OLA ordering of Gadget 3 for Alice's input `x`:
swaps pair `{2i, 2i+1}` (`i < n / 2`) iff `x i = true` (an involution). -/
def gadget3Target {n : ℕ} (x : BitString (n / 2)) : Equiv.Perm (Fin n) :=
  (gadget3Swap_invol x).toPerm (gadget3Swap x)

private theorem gadget3_disjoint {n : ℕ} (x : BitString (n / 2)) :
    Disjoint (gadget3Alice (n := n) x) (gadget3Bob n) := by
  rw [disjoint_left]
  intro e hA hB
  simp only [gadget3Alice, gadget3Bob, mem_filter, mem_univ, true_and] at hA hB
  omega

private theorem gadget3_tournament {n : ℕ} (x : BitString (n / 2)) :
    IsTournament (digraphOfArcs (gadget3Alice (n := n) x ∪ gadget3Bob n)) := by
  constructor
  · rw [isLoopless_iff]
    intro u h
    simp only [digraphOfArcs_adj_iff, mem_union, gadget3Alice, gadget3Bob, mem_filter, mem_univ,
      true_and] at h
    omega
  · intro u v huv
    have hval : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
    simp only [digraphOfArcs_adj_iff, mem_union, gadget3Alice, gadget3Bob, mem_filter, mem_univ,
      true_and]
    by_cases hblk : u.1 / 2 = v.1 / 2
    · have hlt : v.1 / 2 < n / 2 := by omega
      rw [hblk]
      have hres : (u.1 % 2 = 0 ∧ v.1 % 2 = 1) ∨ (u.1 % 2 = 1 ∧ v.1 % 2 = 0) := by omega
      rcases hres with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> cases hx : bitAt x (v.1 / 2) <;> simp [hlt, hu, hv]
    · rcases lt_or_gt_of_ne hblk with hlt | hgt
      · have hnot : ¬ v.1 / 2 < u.1 / 2 := by omega
        have hne1 : u.1 / 2 ≠ v.1 / 2 := by omega
        have hne2 : v.1 / 2 ≠ u.1 / 2 := by omega
        simp [hlt, hnot, hne1, hne2]
      · have hnot : ¬ u.1 / 2 < v.1 / 2 := by omega
        have hne1 : u.1 / 2 ≠ v.1 / 2 := by omega
        have hne2 : v.1 / 2 ≠ u.1 / 2 := by omega
        simp [hgt, hnot, hne1, hne2]

private theorem gadget3Target_injective (n : ℕ) :
    Function.Injective (gadget3Target (n := n)) := by
  intro x y hxy
  funext i
  have hv := congrArg (fun π : Equiv.Perm (Fin n) => (π ⟨2 * i.1, by omega⟩).1) hxy
  have hdiv : (2 * i.1) / 2 = i.1 := by omega
  have hmod : (2 * i.1) % 2 = 0 := by omega
  change (gadget3Swap x ⟨2 * i.1, by omega⟩).1 = (gadget3Swap y ⟨2 * i.1, by omega⟩).1 at hv
  simp only [gadget3Swap, hdiv, i.2, ↓reduceDIte, hmod, bitAt_of_lt x i.2,
    bitAt_of_lt y i.2] at hv
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hv ⊢

private theorem gadget3_isTopologicalOrdering {n : ℕ} (x : BitString (n / 2)) :
    IsTopologicalOrdering (digraphOfArcs (gadget3Alice (n := n) x ∪ gadget3Bob n))
      (gadget3Target x) := by
  rw [isTopologicalOrdering_iff]
  intro u v huv
  have hsymm : (gadget3Target x).symm = gadget3Target x := by
    simp [gadget3Target]
  rw [hsymm]
  simp only [digraphOfArcs_adj_iff, mem_union, gadget3Alice, gadget3Bob, mem_filter, mem_univ,
    true_and] at huv
  change (gadget3Swap x u).1 < (gadget3Swap x v).1
  unfold gadget3Swap
  rcases huv with ⟨hblk, hlt_n, h1 | h2⟩ | hlt
  · have hlt_v : v.1 / 2 < n / 2 := hblk ▸ hlt_n
    have hx_v : bitAt x (v.1 / 2) = false := hblk ▸ h1.2.2
    have hx_u : bitAt x (u.1 / 2) = false := h1.2.2
    simp only [hlt_n, hlt_v, ↓reduceDIte, hx_u, hx_v, reduceCtorEq, ↓reduceIte]
    omega
  · have hlt_v : v.1 / 2 < n / 2 := hblk ▸ hlt_n
    have hx_v : bitAt x (v.1 / 2) = true := hblk ▸ h2.2.2
    have hx_u : bitAt x (u.1 / 2) = true := h2.2.2
    simp only [hlt_n, hlt_v, ↓reduceDIte, hx_u, hx_v, ↓reduceIte, h2.1, h2.2.1,
      Nat.one_ne_zero]
    omega
  · split_ifs <;> (try dsimp only) <;> omega

private theorem gadget3_isAcyclic {n : ℕ} (x : BitString (n / 2)) :
    IsAcyclic (digraphOfArcs (gadget3Alice (n := n) x ∪ gadget3Bob n)) := by
  have htopo := isTopologicalOrdering_iff.mp (gadget3_isTopologicalOrdering x)
  rw [isAcyclic_iff]
  intro v hcyc
  have htrans : ∀ a b,
      Relation.TransGen (digraphOfArcs (gadget3Alice (n := n) x ∪ gadget3Bob n)).Adj a b →
        (gadget3Target x).symm a < (gadget3Target x).symm b := by
    intro a b hab
    induction hab with
    | single h => exact htopo _ _ h
    | tail _ hbc ih => exact ih.trans (htopo _ _ hbc)
  exact lt_irrefl _ (htrans v v hcyc)

/-- **Corollary 1.4 (`cor:algs`, Topological Sorting Lower Bounds)**: on `n`-vertex tournaments
(with `k = n / 2`), outputting a valid topological ordering (`some σ` when acyclic) with error
`≤ 1/3` requires at least `k = n / 2` bits of randomized communication, `k = n / 2` bits of
randomized single-pass streaming space, and `Ω(n / log n)` randomized directed cut queries. -/
theorem cor_algs_lower_topoSort (n : ℕ) :
    TournamentInjectiveLowerBounds n (n / 2)
      (fun T (z : Option (Equiv.Perm (Fin n))) =>
        (IsAcyclic T → ∃ σ, z = some σ ∧ IsTopologicalOrdering T σ)) :=
  injective_output_bounds none
    (fun T z => (IsAcyclic T → ∃ σ, z = some σ ∧ IsTopologicalOrdering T σ))
    (gadget3Alice (n := n)) (gadget3Bob n) (fun x => some (gadget3Target x))
    gadget3_disjoint gadget3_tournament
    (fun _ _ h => gadget3Target_injective n (Option.some.inj h))
    fun x z hz => by
      obtain ⟨σ, rfl, hσ⟩ := hz (gadget3_isAcyclic x)
      exact congrArg some (unique_topologicalOrdering_of_tournament (gadget3_tournament x)
        hσ (gadget3_isTopologicalOrdering x))

/-- **Corollary 1.4 (`cor:algs`, Cutwidth Ordering Lower Bounds)**: on `n`-vertex tournaments
(with `k = n / 2`), outputting an optimal cutwidth ordering with error `≤ 1/3` requires at least
`k = n / 2` bits of randomized communication, `k = n / 2` bits of randomized single-pass streaming
space, and `Ω(n / log n)` randomized directed cut queries. -/
theorem cor_algs_lower_cutwidth_ord (n : ℕ) :
    TournamentInjectiveLowerBounds n (n / 2)
      (fun T (σ : Equiv.Perm (Fin n)) =>
        @IsOptimalCutwidthOrdering n T (Classical.decRel T.Adj) σ) :=
  injective_output_bounds (Equiv.refl _)
    (fun T σ => @IsOptimalCutwidthOrdering n T (Classical.decRel T.Adj) σ)
    (gadget3Alice (n := n)) (gadget3Bob n) gadget3Target
    gadget3_disjoint gadget3_tournament (gadget3Target_injective n) fun x σ hσ => by
      have hcw0 : cutwidth (digraphOfArcs (gadget3Alice (n := n) x ∪ gadget3Bob n)) = 0 :=
        (cutwidth_eq_zero_iff _ (gadget3_tournament x).loopless).mpr (gadget3_isAcyclic x)
      have hw0 : @orderingWidth n (digraphOfArcs (gadget3Alice (n := n) x ∪ gadget3Bob n))
          (Classical.decRel _) σ = 0 :=
        ((@isOptimalCutwidthOrdering_iff n _ (Classical.decRel _) σ).mp hσ).trans hcw0
      have htopo :
          IsTopologicalOrdering (digraphOfArcs (gadget3Alice (n := n) x ∪ gadget3Bob n)) σ :=
        (@orderingWidth_eq_zero_iff n _ (Classical.decRel _)
          (gadget3_tournament x).loopless σ).mp hw0
      exact unique_topologicalOrdering_of_tournament (gadget3_tournament x)
        htopo (gadget3_isTopologicalOrdering x)

/-- **Corollary 1.4 (`cor:algs`, OLA Ordering Lower Bounds)**: on `n`-vertex tournaments (with
`k = n / 2`), outputting an Optimal Linear Arrangement ordering with error `≤ 1/3` requires at
least `k = n / 2` bits of randomized communication, `k = n / 2` bits of randomized single-pass
streaming space, and `Ω(n / log n)` randomized directed cut queries. -/
theorem cor_algs_lower_ola_ord (n : ℕ) :
    TournamentInjectiveLowerBounds n (n / 2)
      (fun T (σ : Equiv.Perm (Fin n)) =>
        @IsOLA n T (Classical.decRel T.Adj) σ) :=
  injective_output_bounds (Equiv.refl _)
    (fun T σ => @IsOLA n T (Classical.decRel T.Adj) σ)
    (gadget3Alice (n := n)) (gadget3Bob n) gadget3Target
    gadget3_disjoint gadget3_tournament (gadget3Target_injective n) fun x σ hσ => by
      have hola0 : olaValue (digraphOfArcs (gadget3Alice (n := n) x ∪ gadget3Bob n)) = 0 :=
        (olaValue_eq_zero_iff _ (gadget3_tournament x).loopless).mpr (gadget3_isAcyclic x)
      have hc0 : @linearArrangementCost n (digraphOfArcs (gadget3Alice (n := n) x ∪ gadget3Bob n))
          (Classical.decRel _) σ = 0 :=
        ((@isOLA_iff n _ (Classical.decRel _) σ).mp hσ).trans hola0
      have htopo :
          IsTopologicalOrdering (digraphOfArcs (gadget3Alice (n := n) x ∪ gadget3Bob n)) σ :=
        (@linearArrangementCost_eq_zero_iff n _ (Classical.decRel _)
          (gadget3_tournament x).loopless σ).mp hc0
      exact unique_topologicalOrdering_of_tournament (gadget3_tournament x)
        htopo (gadget3_isTopologicalOrdering x)

end Gadget3Orderings

attribute [nolint defsWithUnderscore] TournamentDisjLowerBounds TournamentInjectiveLowerBounds
  bitAt gadget1Alice gadget1Bob gadget2Alice gadget2Bob gadget3Alice gadget3Bob gadget3Target

end Papers.arxiv_2607_15260

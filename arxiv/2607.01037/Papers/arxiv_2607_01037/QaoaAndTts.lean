module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romina Yalovetzky, Martin J. A. Schuetz,
   Zichang He, Jiayu Shen, Yue Sun, Rudy Raymond, Shauna Sahay, Kishore Perla, Ruben S. Andrist,
   Grant Salton, Helmut G. Katzgraber, Roger Bongiovanni, Niraj Kumar, Rob Otter,
   "Quantum-Informed Portfolio Selection: An End-to-End Pipeline Validated on Trapped-Ion
   Hardware with Real Market Data", arXiv:2607.01037 (v2), https://arxiv.org/abs/2607.01037.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.NhdsWithin

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QUBO/QAOA Hamiltonians and Time-to-Solution Analysis

This module formalizes the QUBO and Pauli-$Z$ QAOA cost Hamiltonians for the Maximum Independent
Set (MIS) formulation of the Portfolio Selection Problem, together with the analytic properties of
Time-to-Solution (TTS), optimal TTS (`optTTS`), the Jeffreys cap floor, standalone QAOA invariance,
and empirical CDF jump-point minimization.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

### Part 1: QUBO and QAOA Hamiltonians
* `quboHamiltonian` and `quboHamiltonianVec`: set-indicator and binary-vector QUBO Hamiltonians,
  proved equal on indicator vectors in `quboHamiltonianVec_indicator_eq`.
* `quboHamiltonian_ge_neg_indepNum`: for penalty `U ≥ 1`, every subset has energy at least
  `-G.indepNum`.
* `quboHamiltonian_eq_neg_indepNum_iff`: for `U > 1`, the ground states of `quboHamiltonian G U`
  are precisely the maximum independent sets of `G`.
* `quboHamiltonian_one_of_isMaximumIndepSet`, `quboHamiltonian_one_degenerate_of_unique_neighbor`,
  and `quboHamiltonian_one_degenerate_completeGraph_two`: ground-state degeneracy at `U = 1`.
* `qaoaCostHamiltonian`, `quboHamiltonianVec_one_eq_qaoaCostHamiltonian`, and
  `qaoaCostHamiltonian_minimizer_iff`: exact Ising transformation `x_i = (1 - z_i) / 2` to the
  Pauli-$Z$ QAOA cost Hamiltonian.

### Part 2: Time-to-Solution (TTS) and `optTTS`
* `effectiveRuns`, `tts`: effective run count and time-to-solution, with positivity,
  antitonicity in success probability, upper bound `effectiveRuns_le_div`, and small-probability
  asymptotic limit `tendsto_mul_effectiveRuns_zero`.
* `jeffreysCapProb`, `jeffreys_tts_eq`, `jeffreys_tts_ge_floor`, `jeffreys_floor_500`: Jeffreys
  all-success cap and the `2 / 3` floor at `M = 500`, `p_d = 0.99`.
* `iidSuccessProb`, `tts_iid_eq_single_shot`, `sInf_tts_iid_eq`: independence of `tts` from the
  shot count for i.i.d. standalone QAOA runs.
* `tts_le_of_const_on_Ico` and `exists_jump_point_tts_le`: minimization of `tts` at the empirical
  CDF jump points.
-/

public section

namespace Papers.arxiv_2607_01037

open Finset SimpleGraph

/-! ### Part 1: QUBO and QAOA Cost Hamiltonians -/

section QuboQaoa

/-- The QUBO Hamiltonian for the Maximum Independent Set problem on a graph `G` with penalty
parameter `U`, evaluated on the subset `S` of selected vertices. -/
def quboHamiltonian {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    (U : ℝ) (S : Finset V) : ℝ :=
  -(S.card : ℝ) + U * ((G.edgeFinset.filter (fun e => e.toFinset ⊆ S)).card : ℝ)

/-- Definitional expansion of `quboHamiltonian`. -/
theorem quboHamiltonian_def {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    (U : ℝ) (S : Finset V) :
    quboHamiltonian G U S =
      -(S.card : ℝ) + U * ((G.edgeFinset.filter (fun e => e.toFinset ⊆ S)).card : ℝ) := by
  rfl

/-- The QUBO Hamiltonian in vector form for an assignment `x : V → ℝ` on a finite graph `G`. -/
def quboHamiltonianVec {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (U : ℝ) (x : V → ℝ) : ℝ :=
  -(∑ i : V, x i) +
    U * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => x u * x v, fun _ _ => mul_comm _ _⟩ e

/-- Definitional expansion of `quboHamiltonianVec`. -/
theorem quboHamiltonianVec_def {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (U : ℝ) (x : V → ℝ) :
    quboHamiltonianVec G U x =
      -(∑ i : V, x i) +
        U * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => x u * x v, fun _ _ => mul_comm _ _⟩ e := by
  rfl

/-- Evaluating `quboHamiltonianVec` on the `{0, 1}`-indicator vector of a subset `S` recovers
`quboHamiltonian G U S`. -/
theorem quboHamiltonianVec_indicator_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (U : ℝ) (S : Finset V) :
    quboHamiltonianVec G U (fun i => if i ∈ S then (1 : ℝ) else 0) = quboHamiltonian G U S := by
  rw [quboHamiltonianVec_def, quboHamiltonian_def]
  have h1 : (∑ i : V, if i ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
    simp
  have h2 :
      (∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v => (if u ∈ S then (1 : ℝ) else 0) * (if v ∈ S then (1 : ℝ) else 0),
            fun _ _ => mul_comm _ _⟩ e) =
        ((G.edgeFinset.filter (fun e => e.toFinset ⊆ S)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk, Finset.subset_iff, Sym2.mem_toFinset, Sym2.mem_iff]
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
  rw [h1, h2]

/-- On any independent set `S`, the edge-violation count vanishes and the QUBO energy equals
`-(S.card : ℝ)`. -/
theorem quboHamiltonian_of_isIndepSet {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableEq V] (U : ℝ) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    quboHamiltonian G U S = -(S.card : ℝ) := by
  rw [quboHamiltonian_def]
  have hfilt : G.edgeFinset.filter (fun e => e.toFinset ⊆ S) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro e he hsub
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      have hu : u ∈ S := hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
      have hv : v ∈ S := hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))
      exact hS hu hv hadj.ne hadj
  simp [hfilt]

private lemma quboHamiltonian_erase_le {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableEq V] {U : ℝ} (hU : 0 ≤ U) {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (hadj : G.Adj u v) :
    quboHamiltonian G U (S.erase u) ≤ quboHamiltonian G U S + (1 - U) := by
  rw [quboHamiltonian_def, quboHamiltonian_def]
  have hcardS : ((S.erase u).card : ℝ) = (S.card : ℝ) - 1 := by
    have h1 : (S.erase u).card + 1 = S.card := Finset.card_erase_add_one hu
    have h2 : ((S.erase u).card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast h1
    linarith
  have hsub :
      G.edgeFinset.filter (fun e => e.toFinset ⊆ S.erase u) ⊂
        G.edgeFinset.filter (fun e => e.toFinset ⊆ S) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨s(u, v), ?_, ?_⟩
      · rw [Finset.mem_filter, G.mem_edgeFinset]
        refine ⟨hadj, fun w hw => ?_⟩
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw) with rfl | rfl <;> assumption
      · rw [Finset.mem_filter]
        intro hmem
        exact (Finset.notMem_erase u S) (hmem.2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)))
    · intro e he
      rw [Finset.mem_filter] at he ⊢
      exact ⟨he.1, he.2.trans (Finset.erase_subset u S)⟩
  have hlt :
      (G.edgeFinset.filter (fun e => e.toFinset ⊆ S.erase u)).card + 1 ≤
        (G.edgeFinset.filter (fun e => e.toFinset ⊆ S)).card :=
    Finset.card_lt_card hsub
  have hltR :
      ((G.edgeFinset.filter (fun e => e.toFinset ⊆ S.erase u)).card : ℝ) + 1 ≤
        ((G.edgeFinset.filter (fun e => e.toFinset ⊆ S)).card : ℝ) := by
    exact_mod_cast hlt
  have hmul :
      U * ((G.edgeFinset.filter (fun e => e.toFinset ⊆ S.erase u)).card : ℝ) + U ≤
        U * ((G.edgeFinset.filter (fun e => e.toFinset ⊆ S)).card : ℝ) := by
    nlinarith
  linarith

/-- For penalty `U ≥ 1`, the QUBO Hamiltonian is bounded below by `-G.indepNum` on every subset of
vertices. -/
theorem quboHamiltonian_ge_neg_indepNum {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {U : ℝ} (hU : 1 ≤ U) (S : Finset V) :
    -(G.indepNum : ℝ) ≤ quboHamiltonian G U S := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hS : G.IsIndepSet (S : Set V)
    · rw [quboHamiltonian_of_isIndepSet G U hS]
      have hle : S.card ≤ G.indepNum := hS.card_le_indepNum
      have hleR : (S.card : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hle
      linarith
    · rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hS
      push Not at hS
      rcases hS with ⟨u, hu, v, hv, -, hadj⟩
      have hu' : u ∈ S := hu
      have hv' : v ∈ S := hv
      have hdrop := quboHamiltonian_erase_le G (by linarith) hu' hv' hadj
      have hlt : (S.erase u).card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hu'
      have hih := ih (S.erase u).card hlt (S.erase u) rfl
      linarith

/-- For strict penalty `U > 1`, a subset attains the ground-state energy `-G.indepNum` if and
only if it is a maximum independent set of `G`. -/
theorem quboHamiltonian_eq_neg_indepNum_iff {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {U : ℝ} (hU : 1 < U) (S : Finset V) :
    quboHamiltonian G U S = -(G.indepNum : ℝ) ↔ G.IsMaximumIndepSet S := by
  constructor
  · intro hEq
    have hS : G.IsIndepSet (S : Set V) := by
      by_contra hnot
      rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hnot
      push Not at hnot
      rcases hnot with ⟨u, hu, v, hv, -, hadj⟩
      have hdrop := quboHamiltonian_erase_le G (by linarith : 0 ≤ U) hu hv hadj
      have hlb := quboHamiltonian_ge_neg_indepNum G hU.le (S.erase u)
      linarith
    rw [quboHamiltonian_of_isIndepSet G U hS] at hEq
    have hcard : S.card = G.indepNum := by
      have hR : (S.card : ℝ) = (G.indepNum : ℝ) := by linarith
      exact_mod_cast hR
    refine ⟨hS, fun t ht => ?_⟩
    rw [hcard]
    exact ht.card_le_indepNum
  · intro hM
    rw [quboHamiltonian_of_isIndepSet G U hM.isIndepSet,
      G.maximumIndepSet_card_eq_indepNum S hM]

/-- At `U = 1`, every maximum independent set attains the ground-state energy `-G.indepNum`. -/
theorem quboHamiltonian_one_of_isMaximumIndepSet {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {M : Finset V} (hM : G.IsMaximumIndepSet M) :
    quboHamiltonian G 1 M = -(G.indepNum : ℝ) := by
  rw [quboHamiltonian_of_isIndepSet G 1 hM.isIndepSet,
    G.maximumIndepSet_card_eq_indepNum M hM]

/-- At `U = 1`, inserting a vertex outside a maximum independent set `M` that has a unique neighbor
in `M` yields a non-independent configuration with the same ground-state energy `-G.indepNum`. -/
theorem quboHamiltonian_one_degenerate_of_unique_neighbor {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj] {M : Finset V}
    (hM : G.IsMaximumIndepSet M) {v : V} (hv : v ∉ M)
    (huniq : (M.filter (G.Adj v)).card = 1) :
    ¬ G.IsIndepSet ((insert v M : Finset V) : Set V) ∧
      quboHamiltonian G 1 (insert v M) = -(G.indepNum : ℝ) := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp huniq
  have hw_mem : w ∈ M.filter (G.Adj v) := by rw [hw]; exact Finset.mem_singleton_self w
  rw [Finset.mem_filter] at hw_mem
  rcases hw_mem with ⟨hwM, hvw⟩
  constructor
  · intro hind
    have hv_in : v ∈ ((insert v M : Finset V) : Set V) := by simp
    have hw_in : w ∈ ((insert v M : Finset V) : Set V) := by simp [hwM]
    exact hind hv_in hw_in hvw.ne hvw
  · rw [quboHamiltonian_def]
    have hfilt : G.edgeFinset.filter (fun e => e.toFinset ⊆ insert v M) = {s(v, w)} := by
      ext e
      simp only [Finset.mem_filter, G.mem_edgeFinset, Finset.mem_singleton]
      induction e using Sym2.ind with
      | _ a b =>
        constructor
        · rintro ⟨hab, hsub⟩
          have ha : a = v ∨ a ∈ M :=
            Finset.mem_insert.mp (hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b)))
          have hb : b = v ∨ b ∈ M :=
            Finset.mem_insert.mp (hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right a b)))
          rcases ha with rfl | haM <;> rcases hb with rfl | hbM
          · exact False.elim (G.ne_of_adj hab rfl)
          · have hb_filt : b ∈ M.filter (G.Adj a) := Finset.mem_filter.mpr ⟨hbM, hab⟩
            rw [hw, Finset.mem_singleton] at hb_filt
            rw [hb_filt]
          · have ha_filt : a ∈ M.filter (G.Adj b) := Finset.mem_filter.mpr ⟨haM, hab.symm⟩
            rw [hw, Finset.mem_singleton] at ha_filt
            rw [ha_filt, Sym2.eq_swap]
          · exact False.elim (hM.isIndepSet haM hbM hab.ne hab)
        · intro heq
          rw [heq]
          refine ⟨hvw, fun x hx => ?_⟩
          rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hx) with rfl | rfl
          · exact Finset.mem_insert_self x M
          · exact Finset.mem_insert_of_mem hwM
    rw [hfilt, Finset.card_singleton, Finset.card_insert_of_notMem hv,
      G.maximumIndepSet_card_eq_indepNum M hM]
    push_cast
    ring

/-- Concrete degeneracy witness at `U = 1` on the complete graph on two vertices: `{0}` is a
maximum independent set with energy `-1`, and `{0, 1}` is non-independent with the same
ground-state energy `-1`. -/
theorem quboHamiltonian_one_degenerate_completeGraph_two :
    let G : SimpleGraph (Fin 2) := ⊤
    G.IsMaximumIndepSet ({0} : Finset (Fin 2)) ∧
      ¬ G.IsIndepSet (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) ∧
      quboHamiltonian G 1 ({0} : Finset (Fin 2)) = -1 ∧
      quboHamiltonian G 1 ({0, 1} : Finset (Fin 2)) = -1 := by
  intro G
  have hM : G.IsMaximumIndepSet ({0} : Finset (Fin 2)) := by
    refine ⟨?_, fun t ht => ?_⟩
    · simp [SimpleGraph.IsIndepSet]
    · by_contra hgt
      simp only [Finset.card_singleton, not_le] at hgt
      have hcard : 2 ≤ t.card := by omega
      have h01 : (0 : Fin 2) ∈ t ∧ (1 : Fin 2) ∈ t := by
        have hle : t.card ≤ 2 := by
          simpa using Finset.card_le_univ t
        have heq : t = Finset.univ :=
          Finset.eq_univ_of_card t (by simpa using le_antisymm hle hcard)
        simp [heq]
      exact ht h01.1 h01.2 (by decide) (by change (0 : Fin 2) ≠ 1; decide)
  have hindepNum : G.indepNum = 1 := by
    simpa using (G.maximumIndepSet_card_eq_indepNum {0} hM).symm
  have huniq : (({0} : Finset (Fin 2)).filter (G.Adj 1)).card = 1 := by
    have hfilt : ({0} : Finset (Fin 2)).filter (G.Adj 1) = {0} := by
      ext x
      simp only [Fin.isValue, Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      intro hx
      subst hx
      decide
    simp [hfilt]
  have hdeg := quboHamiltonian_one_degenerate_of_unique_neighbor G hM
    (v := (1 : Fin 2)) (by decide) huniq
  have hpair : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = ({0, 1} : Finset (Fin 2)) := by
    ext x
    simp [or_comm]
  rw [hpair, hindepNum] at hdeg
  have hE0 := quboHamiltonian_one_of_isMaximumIndepSet G hM
  rw [hindepNum] at hE0
  exact ⟨hM, hdeg.1, by simpa using hE0, by simpa using hdeg.2⟩

/-- The Pauli-$Z$ QAOA cost Hamiltonian obtained from the `U = 1` MIS QUBO Hamiltonian under the
spin transformation `x_i = (1 - z_i) / 2`. -/
noncomputable def qaoaCostHamiltonian {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (z : V → ℝ) : ℝ :=
  (∑ i : V, z i / 2) +
    (1 / 4 : ℝ) * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => -z u - z v + z u * z v,
      fun _ _ => by ring⟩ e

/-- Definitional expansion of `qaoaCostHamiltonian`. -/
theorem qaoaCostHamiltonian_def {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (z : V → ℝ) :
    qaoaCostHamiltonian G z =
      (∑ i : V, z i / 2) +
        (1 / 4 : ℝ) * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => -z u - z v + z u * z v,
          fun _ _ => by ring⟩ e := by
  rfl

/-- Exact algebraic equivalence between the `U = 1` QUBO Hamiltonian evaluated at
`x_i = (1 - z_i) / 2` and the QAOA Pauli-$Z$ cost Hamiltonian, up to a graph-dependent constant
shift. -/
theorem quboHamiltonianVec_one_eq_qaoaCostHamiltonian {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (z : V → ℝ) :
    quboHamiltonianVec G 1 (fun i => (1 - z i) / 2) =
      qaoaCostHamiltonian G z - (Fintype.card V : ℝ) / 2 + (G.edgeFinset.card : ℝ) / 4 := by
  rw [quboHamiltonianVec_def, qaoaCostHamiltonian_def]
  have h1 : -(∑ i : V, (1 - z i) / 2) = (∑ i : V, z i / 2) - (Fintype.card V : ℝ) / 2 := by
    have hsplit : (∑ i : V, (1 - z i) / 2) = (∑ _i : V, (1 / 2 : ℝ)) - ∑ i : V, z i / 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsplit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h2 :
      (∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v => (1 - z u) / 2 * ((1 - z v) / 2), fun _ _ => mul_comm _ _⟩ e) =
        (1 / 4 : ℝ) * (∑ e ∈ G.edgeFinset,
            Sym2.lift ⟨fun u v => -z u - z v + z u * z v, fun _ _ => by ring⟩ e) +
          (G.edgeFinset.card : ℝ) / 4 := by
    have hterm :
        (∑ e ∈ G.edgeFinset,
            Sym2.lift ⟨fun u v => (1 - z u) / 2 * ((1 - z v) / 2), fun _ _ => mul_comm _ _⟩ e) =
          ∑ e ∈ G.edgeFinset,
            ((1 / 4 : ℝ) * Sym2.lift ⟨fun u v => -z u - z v + z u * z v, fun _ _ => by ring⟩ e +
              (1 / 4 : ℝ)) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Sym2.lift_mk]
        ring
    rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [h1, one_mul, h2]
  ring

/-- A spin configuration `z` minimizes `qaoaCostHamiltonian G` over `{-1, 1}^V` if and only if
`x_i = (1 - z_i) / 2` minimizes `quboHamiltonianVec G 1` over `{0, 1}^V`. -/
theorem qaoaCostHamiltonian_minimizer_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (z : V → ℝ) :
    (∀ z' : V → ℝ, (∀ i, z' i = 1 ∨ z' i = -1) →
        qaoaCostHamiltonian G z ≤ qaoaCostHamiltonian G z') ↔
      (∀ x' : V → ℝ, (∀ i, x' i = 0 ∨ x' i = 1) →
        quboHamiltonianVec G 1 (fun i => (1 - z i) / 2) ≤ quboHamiltonianVec G 1 x') := by
  constructor
  · intro hz x' hx'
    let z' : V → ℝ := fun i => 1 - 2 * x' i
    have hz' : ∀ i, z' i = 1 ∨ z' i = -1 := by
      intro i
      rcases hx' i with h0 | h1
      · left; simp [z', h0]
      · right; simp [z', h1]; norm_num
    have hxeq : x' = fun i => (1 - z' i) / 2 := by
      funext i
      simp [z']
    rw [hxeq, quboHamiltonianVec_one_eq_qaoaCostHamiltonian G z,
      quboHamiltonianVec_one_eq_qaoaCostHamiltonian G z']
    linarith [hz z' hz']
  · intro hx z' hz'
    let x' : V → ℝ := fun i => (1 - z' i) / 2
    have hx' : ∀ i, x' i = 0 ∨ x' i = 1 := by
      intro i
      rcases hz' i with h1 | hm1
      · left; simp [x', h1]
      · right; simp [x', hm1]
    have hle := hx x' hx'
    rw [quboHamiltonianVec_one_eq_qaoaCostHamiltonian G z,
      quboHamiltonianVec_one_eq_qaoaCostHamiltonian G z'] at hle
    linarith

end QuboQaoa

/-! ### Part 2: Time-to-Solution (TTS), Jeffreys Floor, Standalone QAOA, and Empirical CDF -/

section TtsAnalysis

/-- Effective number of independent runs required to reach target success probability `p_d` given
single-run success probability `p_S`. -/
noncomputable def effectiveRuns (p_d p_S : ℝ) : ℝ :=
  Real.log (1 - p_d) / Real.log (1 - p_S)

/-- Definitional expansion of `effectiveRuns`. -/
theorem effectiveRuns_def (p_d p_S : ℝ) :
    effectiveRuns p_d p_S = Real.log (1 - p_d) / Real.log (1 - p_S) := by
  rfl

/-- Time-to-solution at per-run time `t_f`, target probability `p_d`, and single-run success
probability `p_S`. -/
noncomputable def tts (p_d t_f p_S : ℝ) : ℝ :=
  t_f * effectiveRuns p_d p_S

/-- Definitional expansion of `tts`. -/
theorem tts_def (p_d t_f p_S : ℝ) :
    tts p_d t_f p_S = t_f * effectiveRuns p_d p_S := by
  rfl

/-- The effective run count is strictly positive for `p_d, p_S ∈ (0, 1)`. -/
theorem effectiveRuns_pos {p_d p_S : ℝ} (hpd0 : 0 < p_d) (hpd1 : p_d < 1)
    (hpS0 : 0 < p_S) (hpS1 : p_S < 1) : 0 < effectiveRuns p_d p_S := by
  rw [effectiveRuns_def]
  have hnum : Real.log (1 - p_d) < 0 := Real.log_neg (by linarith) (by linarith)
  have hden : Real.log (1 - p_S) < 0 := Real.log_neg (by linarith) (by linarith)
  exact div_pos_of_neg_of_neg hnum hden

/-- Time-to-solution is strictly positive for positive `t_f` and `p_d, p_S ∈ (0, 1)`. -/
theorem tts_pos {p_d t_f p_S : ℝ} (hpd0 : 0 < p_d) (hpd1 : p_d < 1)
    (htf : 0 < t_f) (hpS0 : 0 < p_S) (hpS1 : p_S < 1) : 0 < tts p_d t_f p_S := by
  rw [tts_def]
  exact mul_pos htf (effectiveRuns_pos hpd0 hpd1 hpS0 hpS1)

/-- `effectiveRuns` is antitone in the single-run success probability on `(0, 1)`. -/
theorem effectiveRuns_anti {p_d p₁ p₂ : ℝ} (hpd0 : 0 < p_d) (hpd1 : p_d < 1)
    (hp₁ : 0 < p₁) (hle : p₁ ≤ p₂) (hp₂ : p₂ < 1) :
    effectiveRuns p_d p₂ ≤ effectiveRuns p_d p₁ := by
  rw [effectiveRuns_def, effectiveRuns_def]
  rw [← neg_div_neg_eq (Real.log (1 - p_d)) (Real.log (1 - p₂)),
    ← neg_div_neg_eq (Real.log (1 - p_d)) (Real.log (1 - p₁))]
  have hnum : 0 < -Real.log (1 - p_d) :=
    neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hden₁ : 0 < -Real.log (1 - p₁) :=
    neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hlog : Real.log (1 - p₂) ≤ Real.log (1 - p₁) :=
    Real.log_le_log (by linarith) (by linarith)
  exact div_le_div_of_nonneg_left hnum.le hden₁ (neg_le_neg hlog)

/-- `effectiveRuns` is strictly antitone in the single-run success probability on `(0, 1)`. -/
theorem effectiveRuns_strictAnti {p_d p₁ p₂ : ℝ} (hpd0 : 0 < p_d) (hpd1 : p_d < 1)
    (hp₁ : 0 < p₁) (hlt : p₁ < p₂) (hp₂ : p₂ < 1) :
    effectiveRuns p_d p₂ < effectiveRuns p_d p₁ := by
  rw [effectiveRuns_def, effectiveRuns_def]
  rw [← neg_div_neg_eq (Real.log (1 - p_d)) (Real.log (1 - p₂)),
    ← neg_div_neg_eq (Real.log (1 - p_d)) (Real.log (1 - p₁))]
  have hnum : 0 < -Real.log (1 - p_d) :=
    neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hden₁ : 0 < -Real.log (1 - p₁) :=
    neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hlog : Real.log (1 - p₂) < Real.log (1 - p₁) :=
    Real.log_lt_log (by linarith) (by linarith)
  exact div_lt_div_of_pos_left hnum hden₁ (neg_lt_neg hlog)

/-- `tts` is antitone in the single-run success probability on `(0, 1)` for nonnegative `t_f`. -/
theorem tts_anti_in_prob {p_d t_f p₁ p₂ : ℝ} (hpd0 : 0 < p_d) (hpd1 : p_d < 1)
    (htf : 0 ≤ t_f) (hp₁ : 0 < p₁) (hle : p₁ ≤ p₂) (hp₂ : p₂ < 1) :
    tts p_d t_f p₂ ≤ tts p_d t_f p₁ := by
  rw [tts_def, tts_def]
  exact mul_le_mul_of_nonneg_left (effectiveRuns_anti hpd0 hpd1 hp₁ hle hp₂) htf

/-- Upper bound `effectiveRuns p_d p_S ≤ Real.log (1 / (1 - p_d)) / p_S` for `p_d, p_S ∈ (0, 1)`. -/
theorem effectiveRuns_le_div {p_d p_S : ℝ} (hpd0 : 0 < p_d) (hpd1 : p_d < 1)
    (hpS0 : 0 < p_S) (hpS1 : p_S < 1) :
    effectiveRuns p_d p_S ≤ Real.log (1 / (1 - p_d)) / p_S := by
  rw [effectiveRuns_def, ← neg_div_neg_eq, one_div, Real.log_inv]
  have hnum : 0 < -Real.log (1 - p_d) :=
    neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hlog : Real.log (1 - p_S) ≤ -p_S := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - p_S by linarith)]
  exact div_le_div_of_nonneg_left hnum.le hpS0 (by linarith)

/-- Small-probability asymptotic scaling: `p * effectiveRuns p_d p → Real.log (1 / (1 - p_d))` as
`p → 0⁺`. -/
theorem tendsto_mul_effectiveRuns_zero (p_d : ℝ) :
    Filter.Tendsto (fun p => p * effectiveRuns p_d p) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.log (1 / (1 - p_d)))) := by
  have hderiv : HasDerivAt (fun p : ℝ => Real.log (1 - p)) (-1) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_sub 1).log (by norm_num)
    simpa using h
  have hslope :
      Filter.Tendsto (fun p : ℝ => Real.log (1 - p) / p)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
    have h := hderiv.tendsto_slope_zero_right
    simpa [div_eq_inv_mul] using h
  have hdiv :
      Filter.Tendsto (fun p : ℝ => Real.log (1 - p_d) / (Real.log (1 - p) / p))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (1 - p_d) / (-1))) :=
    Filter.Tendsto.div tendsto_const_nhds hslope (by norm_num)
  have hlim : Real.log (1 - p_d) / (-1) = Real.log (1 / (1 - p_d)) := by
    rw [div_neg, div_one, one_div, Real.log_inv]
  rw [hlim] at hdiv
  refine hdiv.congr fun p => ?_
  rw [effectiveRuns_def, div_div_eq_mul_div, mul_comm, mul_div_assoc]

/-- Jeffreys upper cap on the estimated success probability when all `M` runs succeed. -/
noncomputable def jeffreysCapProb (M : ℕ) : ℝ :=
  1 - 1 / (2 * (M : ℝ))

/-- Definitional expansion of `jeffreysCapProb`. -/
theorem jeffreysCapProb_def (M : ℕ) :
    jeffreysCapProb M = 1 - 1 / (2 * (M : ℝ)) := by
  rfl

/-- Exact evaluation of `tts` at `p_d = 0.99` and the Jeffreys all-success cap for `M ≥ 1` runs. -/
theorem jeffreys_tts_eq {M : ℕ} (hM : 1 ≤ M) (t_f : ℝ) :
    tts (99 / 100) t_f (jeffreysCapProb M) =
      (2 * Real.log 10 / Real.log (2 * (M : ℝ))) * t_f := by
  rw [tts_def, effectiveRuns_def, jeffreysCapProb_def]
  have hnum : Real.log (1 - (99 / 100 : ℝ)) = -(2 * Real.log 10) := by
    have h1 : (1 - (99 / 100 : ℝ)) = ((10 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
    rw [h1, Real.log_inv, Real.log_pow]
    push_cast
    rfl
  have h2M : (2 * (M : ℝ)) ≠ 0 := by
    have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
    positivity
  have hden : Real.log (1 - (1 - 1 / (2 * (M : ℝ)))) = -Real.log (2 * (M : ℝ)) := by
    have h1 : (1 - (1 - 1 / (2 * (M : ℝ)))) = 1 / (2 * (M : ℝ)) := by ring
    rw [h1, Real.log_div one_ne_zero h2M, Real.log_one, zero_sub]
  rw [hnum, hden, neg_div_neg_eq, mul_comm]

/-- Floor inequality for `tts` under the Jeffreys cap when `M ≥ 1` and `t_f ≥ 1`. -/
theorem jeffreys_tts_ge_floor {M : ℕ} (hM : 1 ≤ M) {t_f : ℝ} (htf : 1 ≤ t_f) :
    2 * Real.log 10 / Real.log (2 * (M : ℝ)) ≤ tts (99 / 100) t_f (jeffreysCapProb M) := by
  rw [jeffreys_tts_eq hM t_f]
  have hM' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlog2M : 0 < Real.log (2 * (M : ℝ)) := Real.log_pos (by linarith)
  have hnonneg : 0 ≤ 2 * Real.log 10 / Real.log (2 * (M : ℝ)) := by positivity
  exact le_mul_of_one_le_right hnonneg htf

/-- Numerical evaluation of the Jeffreys floor at `M = 500` runs: `2 * ln 10 / ln 1000 = 2 / 3`. -/
theorem jeffreys_floor_500 :
    2 * Real.log 10 / Real.log (2 * (500 : ℝ)) = 2 / 3 := by
  have h1000 : (2 * (500 : ℝ)) = (10 : ℝ) ^ (3 : ℕ) := by norm_num
  rw [h1000, Real.log_pow]
  have hlog10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  push_cast
  field_simp

/-- Cumulative success probability over `k` independent identically distributed shots with
single-shot success probability `p_S`. -/
def iidSuccessProb (p_S : ℝ) (k : ℕ) : ℝ :=
  1 - (1 - p_S) ^ k

/-- Definitional expansion of `iidSuccessProb`. -/
theorem iidSuccessProb_def (p_S : ℝ) (k : ℕ) :
    iidSuccessProb p_S k = 1 - (1 - p_S) ^ k := by
  rfl

/-- For i.i.d. standalone QAOA shots, the `k`-shot TTS is independent of `k ≥ 1` and equals the
single-shot effective run count. -/
theorem tts_iid_eq_single_shot (p_d p_S : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    tts p_d (k : ℝ) (iidSuccessProb p_S k) = effectiveRuns p_d p_S := by
  rw [tts_def, effectiveRuns_def, effectiveRuns_def, iidSuccessProb_def]
  have hsub : 1 - (1 - (1 - p_S) ^ k) = (1 - p_S) ^ k := by ring
  rw [hsub, Real.log_pow]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_div_assoc, mul_div_mul_left _ _ hk0]

/-- Consequently, the infimum of `tts` over positive integer shot counts for i.i.d. standalone
QAOA equals the single-shot effective run count. -/
theorem sInf_tts_iid_eq (p_d p_S : ℝ) :
    sInf {v : ℝ | ∃ k : ℕ, 1 ≤ k ∧ v = tts p_d (k : ℝ) (iidSuccessProb p_S k)} =
      effectiveRuns p_d p_S := by
  have hset :
      {v : ℝ | ∃ k : ℕ, 1 ≤ k ∧ v = tts p_d (k : ℝ) (iidSuccessProb p_S k)} =
        {effectiveRuns p_d p_S} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact tts_iid_eq_single_shot p_d p_S hk
    · rintro rfl
      exact ⟨1, le_rfl, (tts_iid_eq_single_shot p_d p_S le_rfl).symm⟩
  rw [hset, csInf_singleton]

/-- On any half-open interval `[t₁, t₂)` where `p_S` is constant in `(0, 1)`, `tts` attains its
minimum at the left endpoint `t₁`. -/
theorem tts_le_of_const_on_Ico {p_d t₁ t₂ : ℝ} {p_S : ℝ → ℝ}
    (hpd0 : 0 < p_d) (hpd1 : p_d < 1)
    (hpS0 : 0 < p_S t₁) (hpS1 : p_S t₁ < 1)
    (hconst : ∀ t ∈ Set.Ico t₁ t₂, p_S t = p_S t₁)
    {t : ℝ} (ht : t ∈ Set.Ico t₁ t₂) :
    tts p_d t₁ (p_S t₁) ≤ tts p_d t (p_S t) := by
  rw [hconst t ht, tts_def, tts_def]
  exact mul_le_mul_of_nonneg_right ht.1 (effectiveRuns_pos hpd0 hpd1 hpS0 hpS1).le

/-- If `p_S` is piecewise constant on each half-open interval `[t i, t (i + 1))` and on the tail
`[t (M - 1), ∞)` for a finite sample of runtimes `t : Fin M → ℝ`, then every `x ≥ t 0` is
dominated in `tts` by one of the jump points `t i`. -/
theorem exists_jump_point_tts_le {M : ℕ} [NeZero M] {p_d : ℝ} {t : Fin M → ℝ} {p_S : ℝ → ℝ}
    (hpd0 : 0 < p_d) (hpd1 : p_d < 1)
    (hpS_pos : ∀ i : Fin M, 0 < p_S (t i))
    (hpS_lt : ∀ i : Fin M, p_S (t i) < 1)
    (hconst_ico : ∀ (i : Fin M) (hi : i.val + 1 < M),
      ∀ x ∈ Set.Ico (t i) (t ⟨i.val + 1, hi⟩), p_S x = p_S (t i))
    (hconst_tail : ∀ x, t ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩ ≤ x →
      p_S x = p_S (t ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩))
    {x : ℝ} (hx : t ⟨0, NeZero.pos M⟩ ≤ x) :
    ∃ i : Fin M, tts p_d (t i) (p_S (t i)) ≤ tts p_d x (p_S x) := by
  let S : Finset (Fin M) := Finset.univ.filter (fun i => t i ≤ x)
  have hS : S.Nonempty := ⟨⟨0, NeZero.pos M⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  let i : Fin M := S.max' hS
  have hi_mem : i ∈ S := Finset.max'_mem S hS
  have hti_le : t i ≤ x := (Finset.mem_filter.mp hi_mem).2
  refine ⟨i, ?_⟩
  by_cases hlt : i.val + 1 < M
  · let j : Fin M := ⟨i.val + 1, hlt⟩
    have hj_not_mem : j ∉ S := by
      intro hj
      have hle : j ≤ i := Finset.le_max' S j hj
      have : i.val + 1 ≤ i.val := hle
      omega
    have hx_lt : x < t j := by
      by_contra hge
      push Not at hge
      exact hj_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
    exact tts_le_of_const_on_Ico hpd0 hpd1 (hpS_pos i) (hpS_lt i) (hconst_ico i hlt)
      ⟨hti_le, hx_lt⟩
  · have hi_last : i = ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩ := by
      ext
      simp only
      have hi_lt : i.val < M := i.isLt
      omega
    have htail : p_S x = p_S (t i) := by
      rw [hi_last]
      exact hconst_tail x (hi_last ▸ hti_le)
    rw [htail, tts_def, tts_def]
    exact mul_le_mul_of_nonneg_right hti_le (effectiveRuns_pos hpd0 hpd1 (hpS_pos i) (hpS_lt i)).le

/-- The midpoint empirical success probability `((i + 1) - 1/2) / M = (i + 1/2) / M` lies strictly
in `(0, 1)` for every index `i : Fin M`. -/
theorem empiricalMidpointProb_mem_Ioo {M : ℕ} [NeZero M] (i : Fin M) :
    0 < ((i.val : ℝ) + 1 / 2) / (M : ℝ) ∧ ((i.val : ℝ) + 1 / 2) / (M : ℝ) < 1 := by
  have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hi_le : (i.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast i.isLt
  constructor
  · positivity
  · rw [div_lt_one hM]
    linarith

end TtsAnalysis

end Papers.arxiv_2607_01037

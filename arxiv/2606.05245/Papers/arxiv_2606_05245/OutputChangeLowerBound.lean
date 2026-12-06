module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Frydrych, "The Extremum Stack as
   Optimal Memory for Rate-Independent Sequence Models: Information-Theoretic Foundations and
   Online Complexity", arXiv:2606.05245 (v2), https://arxiv.org/abs/2606.05245. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05245.StackRepresentations

/-!
# Output-Change Model, Compact Lower Bound, Word-RAM Truncation, and Amortized Tightness

This module formalizes Section 7.1 (`\label{sec:complexity}`, lines 1125–1207) of
`arXiv:2606.05245v2` (*The Extremum Stack as Optimal Memory for Rate-Independent Sequence Models:
Information-Theoretic Foundations and Online Complexity* by Piotr Frydrych) over
`DeterministicOnlineCompactRepr`, `OnlineCompactAlgo`, `Dynamics.ExtremumStack`, and
`Dynamics.NonemptyWord`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations and source correspondence (`preisach_unified_NN.tex`, lines 1125–1207)

- **Definition 7.3 (`\label{def:ocm}`, lines 1128–1139)**: `deactivatedPairs`, `activatedPairs`,
  `onlineOutputChangeCost`, `algoDeactivatedPairs`, `algoActivatedPairs`, `algoOutputChangeCost`,
  `stackDeactivatedPairs`, `stackActivatedPairs`, `stackOutputChangeCost`, and model independence
  `onlineOutputChangeCost_eq_canonical`, `algoOutputChangeCost_eq_canonical`,
  `onlineOutputChangeCost_of_forall_lt`, `algoOutputChangeCost_of_forall_lt`.
- **Theorem 7.4 (`\label{thm:lower}`, lines 1141–1175)**: `adversarialPair`, `adversarialPairs`,
  `adversarialExtremumStack`, `adversarialInputList`, `adversarialPrefixWord`,
  `outputChange_lower_bound`, `outputChange_lower_bound_all_horizons`,
  `outputChange_lower_bound_of_orderEmbedding`, `outputChange_lower_bound_fintype`,
  `outputChange_lower_bound_infinite` forcing `k` deactivated pairs and `k + 1` output changes on
  $\mathcal{G}_L$ and on any totally ordered domain $\alpha$ with $|\alpha| \ge n + 1$.
- **Remark 7.5 (`\label{rem:randomized}`, lines 1177–1189)**: `RandomizedOnlineCompactAlgo`,
  `RandomizedOnlineCompactAlgo.expectedOutputChangeCost`, `randomized_outputChange_lower_bound`,
  `randomized_outputChange_lower_bound_measure`, `randomized_outputChange_lower_bound_fintype`,
  `randomized_outputChange_lower_bound_infinite` (pathwise and expected $\Theta(k)$ lower bound).
- **Remarks 7.6–7.7 (`\label{rem:ram}`, lines 1191–1206)**:
  `ArrayTruncStack`, `ArrayTruncStack.truncateDom`, `ramTruncationPointerOps`,
  `ramTruncation_vs_outputChangeCost`, `total_deactivated_le_steps_general`,
  `total_deactivated_le_steps`, `total_stepOps_trajectory_le_two_mul`.

## Formalization notes

- **Theorem 7.4 proof indexing (`\label{thm:lower}`, `preisach_unified_NN.tex:1156–1167`)**:
  The printed proof defines $u_t = 1 - t\delta$ ($t$ even), $u_t = t\delta$ ($t$ odd) for
  $t = 0, \dots, n - 2$ with $\delta = 1/(2n)$ on $(0, 1)$ (and $\delta = \Delta$ on
  $\mathcal{G}_L$ for $n \le L + 1$), claiming all values lie in $(0, 1)$ and $M_i < 1$. At $t = 0$,
  $u_0 = 1 \notin (0, 1)$ and $u_0 = 1 \not< 1$ for both $\delta = 1/(2n)$
  (`printedAdversarialUnit`, `printedAdversarialUnit_zero`,
  `printedAdversarialUnit_zero_not_lt_one`, `printedAdversarialUnit_singleton_cost_zero`,
  `printedAdversarialUnit_three_wipedPairCount_zero`) and $\delta = \Delta$
  (`printedAdversarialVal`, `printedAdversarialVal_zero_not_lt_one`,
  `printedAdversarial_two_wipedPairCount_zero`, `printedAdversarial_singleton_cost_zero`); on
  $\mathcal{G}_4$ even with $n = 5 \le L + 1$, `[u₀, u₁, u₂, u₃]` yields non-strict
  `[(1, 1/4), (3/4, 3/4)]` (`printedAdversarial_four_fails_strict`); and for odd $t > L$ with
  $\delta = \Delta$, $u_t > 1$ (`printedAdversarialVal_odd_gt_one`).
-/

public section

namespace Papers.arxiv_2606_05245

open Dynamics Computability

section OutputChangeModel

/-- Pairs deactivated (moving from active to inactive) when `A` processes `u` after `w`. -/
def deactivatedPairs {L : ℕ} (A : DeterministicOnlineCompactRepr L)
    (w : NonemptyWord (PreisachGrid L)) (u : PreisachGrid L) :
    Finset (PreisachGrid L × PreisachGrid L) :=
  A.activeSet (A.run w) \ A.activeSet (A.run (w.snoc u))

/-- Definitional expansion of `deactivatedPairs`. -/
theorem deactivatedPairs_def {L : ℕ} (A : DeterministicOnlineCompactRepr L)
    (w : NonemptyWord (PreisachGrid L)) (u : PreisachGrid L) :
    deactivatedPairs A w u = A.activeSet (A.run w) \ A.activeSet (A.run (w.snoc u)) := by
  unfold deactivatedPairs
  rfl

/-- Pairs activated (moving from inactive to active) when algorithm `A` processes `u` after `w`. -/
def activatedPairs {L : ℕ} (A : DeterministicOnlineCompactRepr L)
    (w : NonemptyWord (PreisachGrid L)) (u : PreisachGrid L) :
    Finset (PreisachGrid L × PreisachGrid L) :=
  A.activeSet (A.run (w.snoc u)) \ A.activeSet (A.run w)

/-- Definitional expansion of `activatedPairs`. -/
theorem activatedPairs_def {L : ℕ} (A : DeterministicOnlineCompactRepr L)
    (w : NonemptyWord (PreisachGrid L)) (u : PreisachGrid L) :
    activatedPairs A w u = A.activeSet (A.run (w.snoc u)) \ A.activeSet (A.run w) := by
  unfold activatedPairs
  rfl

/-- Single-step output-change cost (Definition 7.3, lines 1128–1139) for an
online algorithm `A`: total number of pairs changing logical active/inactive status. -/
def onlineOutputChangeCost {L : ℕ} (A : DeterministicOnlineCompactRepr L)
    (w : NonemptyWord (PreisachGrid L)) (u : PreisachGrid L) : ℕ :=
  (symmDiff (A.activeSet (A.run w)) (A.activeSet (A.run (w.snoc u)))).card

/-- Definitional expansion of `onlineOutputChangeCost`. -/
theorem onlineOutputChangeCost_def {L : ℕ} (A : DeterministicOnlineCompactRepr L)
    (w : NonemptyWord (PreisachGrid L)) (u : PreisachGrid L) :
    onlineOutputChangeCost A w u =
      (symmDiff (A.activeSet (A.run w)) (A.activeSet (A.run (w.snoc u)))).card := by
  unfold onlineOutputChangeCost
  rfl

/-- `onlineOutputChangeCost` decomposes as deactivated pairs plus activated pairs. -/
theorem onlineOutputChangeCost_eq_add {L : ℕ} (A : DeterministicOnlineCompactRepr L)
    (w : NonemptyWord (PreisachGrid L)) (u : PreisachGrid L) :
    onlineOutputChangeCost A w u =
      (deactivatedPairs A w u).card + (activatedPairs A w u).card := by
  rw [onlineOutputChangeCost_def, deactivatedPairs_def, activatedPairs_def, Finset.symmDiff_def,
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff]

/-- Pairs deactivated (moving from active to inactive) when `A : OnlineCompactAlgo α` processes
`u` after `w` over an arbitrary totally ordered domain `α`. -/
def algoDeactivatedPairs {α : Type*} [LinearOrder α] (A : OnlineCompactAlgo α)
    (w : NonemptyWord α) (u : α) : Finset (α × α) :=
  A.activeSet (A.run w) \ A.activeSet (A.run (w.snoc u))

/-- Definitional expansion of `algoDeactivatedPairs`. -/
theorem algoDeactivatedPairs_def {α : Type*} [LinearOrder α] (A : OnlineCompactAlgo α)
    (w : NonemptyWord α) (u : α) :
    algoDeactivatedPairs A w u = A.activeSet (A.run w) \ A.activeSet (A.run (w.snoc u)) := by
  unfold algoDeactivatedPairs
  rfl

/-- Pairs activated (moving from inactive to active) when `A : OnlineCompactAlgo α` processes `u`
after `w`. -/
def algoActivatedPairs {α : Type*} [LinearOrder α] (A : OnlineCompactAlgo α)
    (w : NonemptyWord α) (u : α) : Finset (α × α) :=
  A.activeSet (A.run (w.snoc u)) \ A.activeSet (A.run w)

/-- Definitional expansion of `algoActivatedPairs`. -/
theorem algoActivatedPairs_def {α : Type*} [LinearOrder α] (A : OnlineCompactAlgo α)
    (w : NonemptyWord α) (u : α) :
    algoActivatedPairs A w u = A.activeSet (A.run (w.snoc u)) \ A.activeSet (A.run w) := by
  unfold algoActivatedPairs
  rfl

/-- Single-step output-change cost (Definition 7.3, lines 1128–1139) for a
general compact online algorithm `A : OnlineCompactAlgo α`. -/
def algoOutputChangeCost {α : Type*} [LinearOrder α] (A : OnlineCompactAlgo α)
    (w : NonemptyWord α) (u : α) : ℕ :=
  (symmDiff (A.activeSet (A.run w)) (A.activeSet (A.run (w.snoc u)))).card

/-- Definitional expansion of `algoOutputChangeCost`. -/
theorem algoOutputChangeCost_def {α : Type*} [LinearOrder α] (A : OnlineCompactAlgo α)
    (w : NonemptyWord α) (u : α) :
    algoOutputChangeCost A w u =
      (symmDiff (A.activeSet (A.run w)) (A.activeSet (A.run (w.snoc u)))).card := by
  unfold algoOutputChangeCost
  rfl

/-- `algoOutputChangeCost` decomposes as `algoDeactivatedPairs` plus `algoActivatedPairs`. -/
theorem algoOutputChangeCost_eq_add {α : Type*} [LinearOrder α] (A : OnlineCompactAlgo α)
    (w : NonemptyWord α) (u : α) :
    algoOutputChangeCost A w u =
      (algoDeactivatedPairs A w u).card + (algoActivatedPairs A w u).card := by
  rw [algoOutputChangeCost_def, algoDeactivatedPairs_def, algoActivatedPairs_def,
    Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]

/-- Canonical stack-level deactivated pairs on step `u`. -/
def stackDeactivatedPairs {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) (u : α) : Finset (α × α) :=
  s.pairs.toFinset \ (s.step u).pairs.toFinset

/-- Definitional expansion of `stackDeactivatedPairs`. -/
theorem stackDeactivatedPairs_def {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) (u : α) :
    stackDeactivatedPairs s u = s.pairs.toFinset \ (s.step u).pairs.toFinset := by
  unfold stackDeactivatedPairs
  rfl

/-- Canonical stack-level activated pairs on step `u`. -/
def stackActivatedPairs {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) (u : α) : Finset (α × α) :=
  (s.step u).pairs.toFinset \ s.pairs.toFinset

/-- Definitional expansion of `stackActivatedPairs`. -/
theorem stackActivatedPairs_def {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) (u : α) :
    stackActivatedPairs s u = (s.step u).pairs.toFinset \ s.pairs.toFinset := by
  unfold stackActivatedPairs
  rfl

/-- Canonical stack-level output-change cost on step `u`. -/
def stackOutputChangeCost {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) (u : α) : ℕ :=
  (symmDiff s.pairs.toFinset (s.step u).pairs.toFinset).card

/-- Definitional expansion of `stackOutputChangeCost`. -/
theorem stackOutputChangeCost_def {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) (u : α) :
    stackOutputChangeCost s u = (symmDiff s.pairs.toFinset (s.step u).pairs.toFinset).card := by
  unfold stackOutputChangeCost
  rfl

/-- `stackOutputChangeCost` decomposes as `stackDeactivatedPairs` plus `stackActivatedPairs`. -/
theorem stackOutputChangeCost_eq_add {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) (u : α) :
    stackOutputChangeCost s u =
      (stackDeactivatedPairs s u).card + (stackActivatedPairs s u).card := by
  rw [stackOutputChangeCost_def, stackDeactivatedPairs_def, stackActivatedPairs_def,
    Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]

/-- Model independence of the output-change metric (`\label{def:ocm}`, lines 1132–1138): every
`DeterministicOnlineCompactRepr L` has the exact same deactivated pairs, activated pairs, and total
output-change cost as the canonical `ExtremumStack`. -/
theorem onlineOutputChangeCost_eq_canonical {L : ℕ} (A : DeterministicOnlineCompactRepr L)
    (w : NonemptyWord (PreisachGrid L)) (u : PreisachGrid L) :
    deactivatedPairs A w u = stackDeactivatedPairs (extremumStack w) u ∧
      activatedPairs A w u = stackActivatedPairs (extremumStack w) u ∧
      onlineOutputChangeCost A w u = stackOutputChangeCost (extremumStack w) u := by
  refine ⟨?_, ?_, ?_⟩
  · rw [deactivatedPairs_def, stackDeactivatedPairs_def, A.activeSet_run_eq, A.activeSet_run_eq,
      extremumStack_snoc]
  · rw [activatedPairs_def, stackActivatedPairs_def, A.activeSet_run_eq, A.activeSet_run_eq,
      extremumStack_snoc]
  · rw [onlineOutputChangeCost_def, stackOutputChangeCost_def, A.activeSet_run_eq,
      A.activeSet_run_eq, extremumStack_snoc]

/-- Model independence of the output-change metric (`\label{def:ocm}`, lines 1132–1138): every
general `OnlineCompactAlgo α` has the exact same deactivated pairs, activated pairs, and total
output-change cost as the canonical `ExtremumStack α`. -/
theorem algoOutputChangeCost_eq_canonical {α : Type*} [LinearOrder α] (A : OnlineCompactAlgo α)
    (w : NonemptyWord α) (u : α) :
    algoDeactivatedPairs A w u = stackDeactivatedPairs (extremumStack w) u ∧
      algoActivatedPairs A w u = stackActivatedPairs (extremumStack w) u ∧
      algoOutputChangeCost A w u = stackOutputChangeCost (extremumStack w) u := by
  refine ⟨?_, ?_, ?_⟩
  · rw [algoDeactivatedPairs_def, stackDeactivatedPairs_def, A.activeSet_run_eq,
      A.activeSet_run_eq, extremumStack_snoc]
  · rw [algoActivatedPairs_def, stackActivatedPairs_def, A.activeSet_run_eq, A.activeSet_run_eq,
      extremumStack_snoc]
  · rw [algoOutputChangeCost_def, stackOutputChangeCost_def, A.activeSet_run_eq,
      A.activeSet_run_eq, extremumStack_snoc]

private instance instIsTransFstGtOcm {α : Type*} [LinearOrder α] :
    IsTrans (α × α) (fun p q ↦ q.1 < p.1) :=
  ⟨fun _ _ _ hab hbc ↦ lt_trans hbc hab⟩

/-- In an upward step `s.currentLevel < u`, `(stackDeactivatedPairs s u).card` equals the length of
the wiped suffix `s.pairs.dropWhile (fun p ↦ decide (u < p.1))` and
`(stackActivatedPairs s u).card = 1`. -/
theorem stackOutputChange_of_gt {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) {u : α} (hu : s.currentLevel < u) :
    (stackDeactivatedPairs s u).card =
        (s.pairs.dropWhile (fun p ↦ decide (u < p.1))).length ∧
      (stackActivatedPairs s u).card = 1 ∧
      stackOutputChangeCost s u =
        (s.pairs.dropWhile (fun p ↦ decide (u < p.1))).length + 1 := by
  obtain ⟨hpairs, _⟩ := ExtremumStack.stepWithOps_of_gt hu
  set kept := s.pairs.takeWhile (fun p ↦ decide (u < p.1))
  set wiped := s.pairs.dropWhile (fun p ↦ decide (u < p.1))
  have hsplit : s.pairs = kept ++ wiped := List.takeWhile_append_dropWhile.symm
  have hnodup : s.pairs.Nodup := s.chain_fst.pairwise.nodup
  have hnodup_split : (kept ++ wiped).Nodup := hsplit ▸ hnodup
  have hdisj_kw : Disjoint kept.toFinset wiped.toFinset := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [List.mem_toFinset] at hp1 hp2
    exact (List.nodup_append.mp hnodup_split).2.2 p hp1 p hp2 rfl
  have hu_not_mem : (u, u) ∉ s.pairs := fun hmem ↦
    not_lt_of_ge (s.snd_le_currentLevel hmem) hu
  have hu_not_kept : (u, u) ∉ kept := fun hmem ↦
    hu_not_mem ((List.takeWhile_prefix _).subset hmem)
  have hu_not_wiped : (u, u) ∉ wiped := fun hmem ↦
    hu_not_mem ((List.dropWhile_suffix _).subset hmem)
  have hs_fin : s.pairs.toFinset = kept.toFinset ∪ wiped.toFinset := by
    rw [hsplit, List.toFinset_append]
  have hstep_fin : (s.step u).pairs.toFinset = insert (u, u) kept.toFinset := by
    rw [hpairs, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.union_comm, Finset.insert_eq]
  have hdeact : stackDeactivatedPairs s u = wiped.toFinset := by
    rw [stackDeactivatedPairs_def, hs_fin, hstep_fin]
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, not_or]
    constructor
    · rintro ⟨hp1 | hp2, hne, hnk⟩
      · exact absurd hp1 hnk
      · exact hp2
    · intro hpw
      refine ⟨Or.inr hpw, fun hpeq ↦ hu_not_wiped (hpeq ▸ hpw), fun hpk ↦ ?_⟩
      exact Finset.disjoint_left.mp hdisj_kw (List.mem_toFinset.mpr hpk) (List.mem_toFinset.mpr hpw)
  have hact : stackActivatedPairs s u = {(u, u)} := by
    rw [stackActivatedPairs_def, hs_fin, hstep_fin]
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      List.mem_toFinset, not_or]
    constructor
    · rintro ⟨rfl | hpk, hnk, _⟩
      · rfl
      · exact absurd hpk hnk
    · rintro rfl
      exact ⟨Or.inl rfl, hu_not_kept, hu_not_wiped⟩
  have hcard_deact : (stackDeactivatedPairs s u).card = wiped.length := by
    rw [hdeact, List.toFinset_card_of_nodup (List.nodup_append.mp hnodup_split).2.1]
  have hcard_act : (stackActivatedPairs s u).card = 1 := by
    rw [hact, Finset.card_singleton]
  refine ⟨hcard_deact, hcard_act, ?_⟩
  rw [stackOutputChangeCost_eq_add, hcard_deact, hcard_act]

/-- Whenever every pair `(M_i, m_i)` in `s.pairs` has `M_i < u`, `u` wipes the entire stack:
`stackDeactivatedPairs` has cardinality `s.length`, `(stackActivatedPairs s u).card = 1`, and
`stackOutputChangeCost s u = s.length + 1`. -/
theorem stackOutputChange_of_forall_lt {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) {u : α} (hu : ∀ p ∈ s.pairs, p.1 < u) :
    (stackDeactivatedPairs s u).card = s.length ∧
      (stackActivatedPairs s u).card = 1 ∧
      stackOutputChangeCost s u = s.length + 1 := by
  have hcur : s.currentLevel < u :=
    s.currentLevel_le_topMax.trans_lt (hu s.topPair (List.getLast_mem s.nonempty))
  have hgt := stackOutputChange_of_gt s hcur
  have htake : s.pairs.takeWhile (fun p ↦ decide (u < p.1)) = [] := by
    cases h : s.pairs with
    | nil => exact absurd h s.nonempty
    | cons p ps =>
      have hp : p.1 < u := hu p (h ▸ List.mem_cons_self)
      simp [not_lt.mpr hp.le]
  have hdrop : s.pairs.dropWhile (fun p ↦ decide (u < p.1)) = s.pairs := by
    have hsp := List.takeWhile_append_dropWhile
      (p := fun p : α × α ↦ decide (u < p.1)) (l := s.pairs)
    rw [htake, List.nil_append] at hsp
    exact hsp
  rw [hdrop] at hgt
  rw [ExtremumStack.length_def]
  exact hgt

/-- Online corollary of `stackOutputChange_of_forall_lt`: for every `A :
DeterministicOnlineCompactRepr L`, whenever `∀ p ∈ (extremumStack w).pairs, p.1 < u`,
`(deactivatedPairs A w u).card = (extremumStack w).length` and
`onlineOutputChangeCost A w u = (extremumStack w).length + 1`. -/
theorem onlineOutputChangeCost_of_forall_lt {L : ℕ} (A : DeterministicOnlineCompactRepr L)
    (w : NonemptyWord (PreisachGrid L)) {u : PreisachGrid L}
    (hu : ∀ p ∈ (extremumStack w).pairs, p.1 < u) :
    (deactivatedPairs A w u).card = (extremumStack w).length ∧
      (activatedPairs A w u).card = 1 ∧
      onlineOutputChangeCost A w u = (extremumStack w).length + 1 := by
  rcases onlineOutputChangeCost_eq_canonical A w u with ⟨h1, h2, h3⟩
  rw [h1, h2, h3]
  exact stackOutputChange_of_forall_lt (extremumStack w) hu

/-- General online corollary of `stackOutputChange_of_forall_lt`: for every
`A : OnlineCompactAlgo α`, whenever `∀ p ∈ (extremumStack w).pairs, p.1 < u`,
`(algoDeactivatedPairs A w u).card = (extremumStack w).length`,
`(algoActivatedPairs A w u).card = 1`, and
`algoOutputChangeCost A w u = (extremumStack w).length + 1`. -/
theorem algoOutputChangeCost_of_forall_lt {α : Type*} [LinearOrder α]
    (A : OnlineCompactAlgo α) (w : NonemptyWord α) {u : α}
    (hu : ∀ p ∈ (extremumStack w).pairs, p.1 < u) :
    (algoDeactivatedPairs A w u).card = (extremumStack w).length ∧
      (algoActivatedPairs A w u).card = 1 ∧
      algoOutputChangeCost A w u = (extremumStack w).length + 1 := by
  rcases algoOutputChangeCost_eq_canonical A w u with ⟨h1, h2, h3⟩
  rw [h1, h2, h3]
  exact stackOutputChange_of_forall_lt (extremumStack w) hu

end OutputChangeModel

section PrintedProofIndexing

/-- Literal printed grid adversarial formula from the proof of Theorem 7.4 (`\label{thm:lower}`,
`preisach_unified_NN.tex:1156–1167`): $u_t = 1 - t\Delta$ for $t$ even, and $u_t = t\Delta$ for
$t$ odd. -/
noncomputable def printedAdversarialVal (L t : ℕ) : ℝ :=
  if t % 2 = 0 then 1 - (t : ℝ) * gridStep L else (t : ℝ) * gridStep L

/-- Definitional expansion of `printedAdversarialVal`. -/
theorem printedAdversarialVal_def (L t : ℕ) :
    printedAdversarialVal L t =
      if t % 2 = 0 then 1 - (t : ℝ) * gridStep L else (t : ℝ) * gridStep L := by
  unfold printedAdversarialVal
  rfl

/-- At $t = 0$ (even), the printed formula evaluates to `1`. -/
@[simp, grind =]
theorem printedAdversarialVal_zero (L : ℕ) : printedAdversarialVal L 0 = 1 := by
  simp [printedAdversarialVal_def]

/-- At $t = 1$ (odd), the printed formula evaluates to `gridStep L`. -/
@[simp, grind =]
theorem printedAdversarialVal_one (L : ℕ) : printedAdversarialVal L 1 = gridStep L := by
  simp [printedAdversarialVal_def]

/-- Proof-indexing note (`\label{thm:lower}`, `preisach_unified_NN.tex:1156–1171`): $u_0 = 1$
fails both $u_0 \in (0, 1)$ and the strict inequality $M_1 < 1$. -/
theorem printedAdversarialVal_zero_not_lt_one (L : ℕ) :
    ¬ (printedAdversarialVal L 0 < 1) := by
  simp

private lemma list_head_eq_of_eq_singleton {α : Type*} {l : List α} (h : l ≠ []) {a : α}
    (hl : l = [a]) : l.head h = a := by
  subst hl
  rfl

/-- Proof-indexing note (`\label{thm:lower}`, `preisach_unified_NN.tex:1156–1171`): for $L \ge 2$,
the 2-step literal printed prefix `[1, 1/L]` yields stack `[(1, 1/L)]`, on which `wipedPairCount`
at `u = 1` is `0` under the strict domination boundary $i^* = \min\{i : M_i < u\}$. -/
theorem printedAdversarial_two_wipedPairCount_zero {L : ℕ} (hL : 2 ≤ L) :
    let u0 : PreisachGrid L := PreisachGrid.one L
    let u1 : PreisachGrid L := ⟨1, by omega⟩
    let w2 : NonemptyWord (PreisachGrid L) := NonemptyWord.cons u0 (NonemptyWord.singleton u1)
    w2.toRealWord.toList = [printedAdversarialVal L 0, printedAdversarialVal L 1] ∧
      (extremumStack w2).toReal.pairs = [(1, gridStep L)] ∧
      wipedPairCount (extremumStack w2).pairs (PreisachGrid.one L) = 0 := by
  intro u0 u1 w2
  have hu1_lt : u1 < u0 := by
    change (1 : ℕ) < L
    omega
  have hw2 : w2 = (NonemptyWord.singleton u0).snoc u1 := rfl
  obtain ⟨hrest, hstep_pairs, _⟩ := ExtremumStack.stepWithOps_of_lt
    (s := ExtremumStack.singleton u0) (x := u1) (by simpa using hu1_lt)
  have hnot : ¬ (u0 < u1) := not_lt.mpr hu1_lt.le
  have htake : (ExtremumStack.singleton u0).pairs.takeWhile (fun p ↦ decide (p.2 < u1)) = [] := by
    rw [ExtremumStack.pairs_singleton, List.takeWhile_cons, decide_eq_false hnot]
    rfl
  have hdrop : (ExtremumStack.singleton u0).pairs.dropWhile (fun p ↦ decide (p.2 < u1)) =
      [(u0, u0)] := by
    rw [ExtremumStack.pairs_singleton, List.dropWhile_cons, decide_eq_false hnot]
    rfl
  have hh := list_head_eq_of_eq_singleton hrest hdrop
  have hpairs : (extremumStack w2).pairs = [(u0, u1)] := by
    rw [hw2, extremumStack_snoc, extremumStack_singleton, hstep_pairs, htake, hh]
    rfl
  have hLpos : 0 < L := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp [w2, u0, u1, PreisachGrid.toReal_one hLpos, toReal_eq_mul_gridStep]
  · rw [ExtremumStack.pairs_toReal, hpairs]
    simp [u0, u1, PreisachGrid.toReal_one hLpos, toReal_eq_mul_gridStep]
  · rw [wipedPairCount_def, hpairs, domBoundary_def]
    simp [u0]

/-- Proof-indexing `n = 2` boundary case (`preisach_unified_NN.tex:1156–1171`): for $n = 2$,
the $t = 0$ prefix of length $n - 1 = 1$ is `[u₀] = [1]`, so feeding `u₁ = 1` incurs `0` output
changes for every `A`. -/
theorem printedAdversarial_singleton_cost_zero {L : ℕ} (A : DeterministicOnlineCompactRepr L) :
    onlineOutputChangeCost A (NonemptyWord.singleton (PreisachGrid.one L)) (PreisachGrid.one L) =
      0 := by
  rw [(onlineOutputChangeCost_eq_canonical A _ _).2.2, stackOutputChangeCost_def,
    extremumStack_singleton,
    ExtremumStack.step_of_eq (ExtremumStack.currentLevel_singleton (PreisachGrid.one L)).symm]
  simp

/-- Proof-indexing alternation breakdown on $\mathcal{G}_4$ (`preisach_unified_NN.tex:1163–1165`,
even with $n = 5 \le L + 1$): the 4-term printed prefix `[1, 1/4, 2/4, 3/4]` collapses into
`[(1, 1/4), (3/4, 3/4)]`, violating `IsStrictExtremumStack`. -/
theorem printedAdversarial_four_fails_strict :
    let u0 : PreisachGrid 4 := ⟨4, by decide⟩
    let u1 : PreisachGrid 4 := ⟨1, by decide⟩
    let u2 : PreisachGrid 4 := ⟨2, by decide⟩
    let u3 : PreisachGrid 4 := ⟨3, by decide⟩
    let w4 : NonemptyWord (PreisachGrid 4) :=
      NonemptyWord.cons u0 (NonemptyWord.cons u1 (NonemptyWord.cons u2 (NonemptyWord.singleton u3)))
    w4.toRealWord.toList =
        [printedAdversarialVal 4 0, printedAdversarialVal 4 1,
         printedAdversarialVal 4 2, printedAdversarialVal 4 3] ∧
      (extremumStack w4).pairs = [(u0, u1), (u3, u3)] ∧
      ¬ IsStrictExtremumStack (extremumStack w4).pairs := by
  intro u0 u1 u2 u3 w4
  have hreal : w4.toRealWord.toList =
      [printedAdversarialVal 4 0, printedAdversarialVal 4 1,
       printedAdversarialVal 4 2, printedAdversarialVal 4 3] := by
    simp only [w4, NonemptyWord.toList_toRealWord, NonemptyWord.toList_cons,
      NonemptyWord.toList_singleton, List.map_cons, List.map_nil, printedAdversarialVal_def,
      PreisachGrid.toReal_def, gridStep_def, u0, u1, u2, u3]
    norm_num
  have hw4_snoc : w4 = (((NonemptyWord.singleton u0).snoc u1).snoc u2).snoc u3 := by
    ext1; rfl
  let s1 := ExtremumStack.singleton u0
  let s2 := s1.step u1
  let s3 := s2.step u2
  have hs2 : s2.pairs = [(u0, u1)] := by
    have hu1_lt : u1 < s1.currentLevel := by
      simp [s1, u0, u1, PreisachGrid.lt_iff_index_lt]
    obtain ⟨hrest, h2, _⟩ := ExtremumStack.stepWithOps_of_lt hu1_lt
    have hnot : ¬ (u0 < u1) := by simp [u0, u1, PreisachGrid.lt_iff_index_lt]
    have htake : s1.pairs.takeWhile (fun p ↦ decide (p.2 < u1)) = [] := by
      rw [ExtremumStack.pairs_singleton, List.takeWhile_cons, decide_eq_false hnot]
      rfl
    have hdrop : s1.pairs.dropWhile (fun p ↦ decide (p.2 < u1)) = [(u0, u0)] := by
      rw [ExtremumStack.pairs_singleton, List.dropWhile_cons, decide_eq_false hnot]
      rfl
    have hh := list_head_eq_of_eq_singleton hrest hdrop
    rw [h2, htake, hh]
    rfl
  have hs3 : s3.pairs = [(u0, u1), (u2, u2)] := by
    have hcur2 : s2.currentLevel = u1 := ExtremumStack.currentLevel_step s1 u1
    have hu2_gt : s2.currentLevel < u2 := by
      rw [hcur2]; simp [u1, u2, PreisachGrid.lt_iff_index_lt]
    obtain ⟨h3, _⟩ := ExtremumStack.stepWithOps_of_gt hu2_gt
    rw [h3, hs2]
    simp [u0, u2]
  have hpairs : (extremumStack w4).pairs = [(u0, u1), (u3, u3)] := by
    have hcur3 : s3.currentLevel = u2 := ExtremumStack.currentLevel_step s2 u2
    have hu3_gt : s3.currentLevel < u3 := by
      rw [hcur3]; simp [u2, u3, PreisachGrid.lt_iff_index_lt]
    obtain ⟨h4, _⟩ := ExtremumStack.stepWithOps_of_gt hu3_gt
    rw [hw4_snoc, extremumStack_snoc, extremumStack_snoc, extremumStack_snoc,
      extremumStack_singleton]
    change (s3.step u3).pairs = [(u0, u1), (u3, u3)]
    rw [h4, hs3]
    simp [u0, u2, u3]
  refine ⟨hreal, hpairs, ?_⟩
  rw [hpairs, isStrictExtremumStack_def]
  intro ⟨_, _, hstrict⟩
  have hlt := hstrict (u3, u3) (by simp)
  exact lt_irrefl u3 hlt

/-- Proof-indexing grid-range overflow (`preisach_unified_NN.tex:1163–1165`): for odd $t > L$
($0 < L$), `1 < printedAdversarialVal L t` leaves $\mathcal{G}_L \subset [0, 1]$. -/
theorem printedAdversarialVal_odd_gt_one {L t : ℕ} (hL : 0 < L) (ht_odd : t % 2 = 1)
    (ht_gt : L < t) :
    1 < printedAdversarialVal L t := by
  rw [printedAdversarialVal_def]
  have hne : t % 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte, gridStep_def]
  have hLt : (L : ℝ) < (t : ℝ) := Nat.cast_lt.mpr ht_gt
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [mul_one_div, lt_div_iff₀ hLpos, one_mul]
  exact hLt

/-- Literal printed unit-interval adversarial formula from Theorem 7.4 (`\label{thm:lower}`,
`preisach_unified_NN.tex:1156–1158`) with $\delta = 1/(2n)$: $u_t = 1 - t/(2n)$ for $t$ even, and
$u_t = t/(2n)$ for $t$ odd. -/
noncomputable def printedAdversarialUnit (n t : ℕ) : ℝ :=
  if t % 2 = 0 then 1 - (t : ℝ) * (1 / (2 * (n : ℝ))) else (t : ℝ) * (1 / (2 * (n : ℝ)))

/-- Definitional expansion of `printedAdversarialUnit`. -/
theorem printedAdversarialUnit_def (n t : ℕ) :
    printedAdversarialUnit n t =
      if t % 2 = 0 then 1 - (t : ℝ) * (1 / (2 * (n : ℝ)))
      else (t : ℝ) * (1 / (2 * (n : ℝ))) := by
  unfold printedAdversarialUnit
  rfl

/-- At $t = 0$ (even), the unit-interval formula evaluates to `1`. -/
@[simp, grind =]
theorem printedAdversarialUnit_zero (n : ℕ) : printedAdversarialUnit n 0 = 1 := by
  simp [printedAdversarialUnit_def]

/-- At $t = 1$ (odd), the unit-interval formula evaluates to `1 / (2 * n)`. -/
@[simp, grind =]
theorem printedAdversarialUnit_one (n : ℕ) :
    printedAdversarialUnit n 1 = 1 / (2 * (n : ℝ)) := by
  simp [printedAdversarialUnit_def]

/-- Proof-indexing note (`\label{thm:lower}`, `preisach_unified_NN.tex:1158–1171`): for the
$\delta = 1/(2n)$ formula, $u_0 = 1$ refutes both `"All values lie in (0, 1)"` and `"M₁ < 1"`. -/
theorem printedAdversarialUnit_zero_not_lt_one (n : ℕ) :
    ¬ (printedAdversarialUnit n 0 < 1) := by
  simp

/-- Proof-indexing `n = 2` boundary case for `δ = 1/(2n)`: for any `n`, the singleton prefix
`[printedAdversarialUnit n 0] = [1]` followed by `u = 1` incurs `0` output changes for every
`A : OnlineCompactAlgo ℝ`. -/
theorem printedAdversarialUnit_singleton_cost_zero (n : ℕ) (A : OnlineCompactAlgo ℝ) :
    algoOutputChangeCost A (NonemptyWord.singleton (printedAdversarialUnit n 0)) 1 = 0 := by
  rw [(algoOutputChangeCost_eq_canonical A _ _).2.2, stackOutputChangeCost_def,
    printedAdversarialUnit_zero, extremumStack_singleton,
    ExtremumStack.step_of_eq (ExtremumStack.currentLevel_singleton (1 : ℝ)).symm]
  simp

/-- Proof-indexing `n = 3` case for `δ = 1/(2n)`: the prefix `[u₀, u₁] = [1, 1/6]` yields stack
`[(1, 1/6)]`, on which `wipedPairCount` at `u = 1` is `0` under strict domination `Mᵢ < 1`. -/
theorem printedAdversarialUnit_three_wipedPairCount_zero :
    let u0 : ℝ := printedAdversarialUnit 3 0
    let u1 : ℝ := printedAdversarialUnit 3 1
    let w2 : NonemptyWord ℝ := NonemptyWord.cons u0 (NonemptyWord.singleton u1)
    w2.toList = [1, (1 / 6 : ℝ)] ∧
      (extremumStack w2).pairs = [(1, (1 / 6 : ℝ))] ∧
      wipedPairCount (extremumStack w2).pairs 1 = 0 := by
  intro u0 u1 w2
  have hu0 : u0 = 1 := printedAdversarialUnit_zero 3
  have hu1 : u1 = 1 / 6 := by simp [u1]; norm_num
  have hw2 : w2 = (NonemptyWord.singleton u0).snoc u1 := rfl
  have hu1_lt : u1 < u0 := by rw [hu0, hu1]; norm_num
  obtain ⟨hrest, hstep_pairs, _⟩ := ExtremumStack.stepWithOps_of_lt
    (s := ExtremumStack.singleton u0) (x := u1) (by simpa using hu1_lt)
  have hnot : ¬ (u0 < u1) := not_lt.mpr hu1_lt.le
  have htake : (ExtremumStack.singleton u0).pairs.takeWhile (fun p ↦ decide (p.2 < u1)) = [] := by
    rw [ExtremumStack.pairs_singleton, List.takeWhile_cons, decide_eq_false hnot]
    rfl
  have hdrop : (ExtremumStack.singleton u0).pairs.dropWhile (fun p ↦ decide (p.2 < u1)) =
      [(u0, u0)] := by
    rw [ExtremumStack.pairs_singleton, List.dropWhile_cons, decide_eq_false hnot]
    rfl
  have hh := list_head_eq_of_eq_singleton hrest hdrop
  have hpairs : (extremumStack w2).pairs = [(1, (1 / 6 : ℝ))] := by
    rw [hw2, extremumStack_snoc, extremumStack_singleton, hstep_pairs, htake, hh, hu0, hu1]
    rfl
  refine ⟨?_, hpairs, ?_⟩
  · simp [w2, hu0, hu1]
  · rw [wipedPairCount_def, hpairs, domBoundary_def]
    simp

end PrintedProofIndexing

section AdversarialLowerBound

/-- Shifted adversarial extremum pair at index `j` (0-indexed) on $\mathcal{G}_L$:
$(1 - (j + 1)\Delta, j\Delta)$. -/
def adversarialPair (L j : ℕ) : PreisachGrid L × PreisachGrid L :=
  (⟨L - (j + 1), Nat.sub_le L (j + 1)⟩, ⟨min j L, Nat.min_le_right j L⟩)

/-- Definitional expansion of `adversarialPair`. -/
theorem adversarialPair_def (L j : ℕ) :
    adversarialPair L j =
      (⟨L - (j + 1), Nat.sub_le L (j + 1)⟩, ⟨min j L, Nat.min_le_right j L⟩) := by
  unfold adversarialPair
  rfl

/-- List of `k` shifted adversarial pairs on $\mathcal{G}_L$. -/
def adversarialPairs (L k : ℕ) : List (PreisachGrid L × PreisachGrid L) :=
  (List.range k).map (adversarialPair L)

/-- Definitional expansion of `adversarialPairs`. -/
theorem adversarialPairs_def (L k : ℕ) :
    adversarialPairs L k = (List.range k).map (adversarialPair L) := by
  unfold adversarialPairs
  rfl

/-- Length of `adversarialPairs L k` is `k`. -/
@[simp, grind =]
theorem length_adversarialPairs (L k : ℕ) : (adversarialPairs L k).length = k := by
  simp [adversarialPairs_def]

/-- Whenever `0 < k` and `2 * k ≤ L`, `adversarialPairs L k` forms a canonical `ExtremumStack` on
$\mathcal{G}_L$ with every pair strict and every maximum strictly below `PreisachGrid.one L`. -/
def adversarialExtremumStack (L k : ℕ) (hk_pos : 0 < k) (hk : 2 * k ≤ L) :
    ExtremumStack (PreisachGrid L) where
  pairs := adversarialPairs L k
  nonempty := by
    rw [adversarialPairs_def]
    simp [hk_pos.ne']
  chain_fst := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [length_adversarialPairs] at hi
    simp only [adversarialPairs_def, List.getElem_map, List.getElem_range, adversarialPair_def,
      PreisachGrid.lt_iff_index_lt]
    omega
  chain_snd := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [length_adversarialPairs] at hi
    simp only [adversarialPairs_def, List.getElem_map, List.getElem_range, adversarialPair_def,
      PreisachGrid.lt_iff_index_lt]
    omega
  last_le := by
    intro p hp
    rw [adversarialPairs_def, List.mem_map] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    simp only [adversarialPair_def, PreisachGrid.le_iff_index_le]
    omega

/-- Underlying pair list of `adversarialExtremumStack`. -/
@[simp, grind =]
theorem pairs_adversarialExtremumStack (L k : ℕ) (hk_pos : 0 < k) (hk : 2 * k ≤ L) :
    (adversarialExtremumStack L k hk_pos hk).pairs = adversarialPairs L k := by
  unfold adversarialExtremumStack
  rfl

/-- Depth of `adversarialExtremumStack` equals `k`. -/
@[simp, grind =]
theorem length_adversarialExtremumStack (L k : ℕ) (hk_pos : 0 < k) (hk : 2 * k ≤ L) :
    (adversarialExtremumStack L k hk_pos hk).length = k := by
  rw [ExtremumStack.length_def, pairs_adversarialExtremumStack, length_adversarialPairs]

/-- Every pair in `adversarialPairs L k` satisfies `p.2 < p.1` and `p.1 < PreisachGrid.one L`
when `2 * k ≤ L`. -/
theorem adversarialPairs_strict_lt_one {L k : ℕ} (hk : 2 * k ≤ L) :
    ∀ p ∈ adversarialPairs L k, p.2 < p.1 ∧ p.1 < PreisachGrid.one L := by
  intro p hp
  rw [adversarialPairs_def, List.mem_map] at hp
  rcases hp with ⟨j, hj, rfl⟩
  rw [List.mem_range] at hj
  simp only [adversarialPair_def, PreisachGrid.lt_iff_index_lt, PreisachGrid.index_one]
  omega

/-- Shifted alternating adversarial input list of length `2 * k` on $\mathcal{G}_L$:
`[M₀, m₀, M₁, m₁, ..., M_{k-1}, m_{k-1}]` where `M_j = 1 - (j + 1)Δ` and `m_j = jΔ`. -/
def adversarialInputList (L k : ℕ) : List (PreisachGrid L) :=
  (List.range k).flatMap fun j ↦ [(adversarialPair L j).1, (adversarialPair L j).2]

/-- Definitional expansion of `adversarialInputList`. -/
theorem adversarialInputList_def (L k : ℕ) :
    adversarialInputList L k =
      (List.range k).flatMap fun j ↦ [(adversarialPair L j).1, (adversarialPair L j).2] := by
  unfold adversarialInputList
  rfl

/-- Length of `adversarialInputList L k` is `2 * k`. -/
@[simp, grind =]
theorem length_adversarialInputList (L k : ℕ) : (adversarialInputList L k).length = 2 * k := by
  induction k with
  | zero => simp [adversarialInputList_def]
  | succ k ih =>
    rw [adversarialInputList_def, List.range_succ, List.flatMap_append,
      ← adversarialInputList_def, List.length_append, ih]
    simp [Nat.mul_succ]

/-- Nonemptiness of `adversarialInputList L k` for `0 < k`. -/
theorem adversarialInputList_ne_nil {L k : ℕ} (hk_pos : 0 < k) :
    adversarialInputList L k ≠ [] := by
  intro hnil
  have hlen := congrArg List.length hnil
  rw [length_adversarialInputList, List.length_nil] at hlen
  omega

/-- Shifted alternating input word of length `2 * k` generating `adversarialExtremumStack`. -/
def adversarialPrefixWord (L k : ℕ) (hk_pos : 0 < k) (_hk : 2 * k ≤ L) :
    NonemptyWord (PreisachGrid L) :=
  ⟨adversarialInputList L k, adversarialInputList_ne_nil hk_pos⟩

/-- Definitional expansion of `adversarialPrefixWord`. -/
theorem adversarialPrefixWord_def (L k : ℕ) (hk_pos : 0 < k) (hk : 2 * k ≤ L) :
    adversarialPrefixWord L k hk_pos hk =
      ⟨adversarialInputList L k, adversarialInputList_ne_nil hk_pos⟩ := by
  unfold adversarialPrefixWord
  rfl

/-- Length of `adversarialPrefixWord L k hk_pos hk` is `2 * k`. -/
@[simp, grind =]
theorem length_adversarialPrefixWord (L k : ℕ) (hk_pos : 0 < k) (hk : 2 * k ≤ L) :
    (adversarialPrefixWord L k hk_pos hk).length = 2 * k := by
  rw [NonemptyWord.length_def, adversarialPrefixWord_def, length_adversarialInputList]

private lemma takeWhile_append_singleton_eq {α : Type*} (f : α → Bool) (y : α)
    (hf_y : f y = false) :
    ∀ l : List α, (∀ x ∈ l, f x = true) → (l ++ [y]).takeWhile f = l
  | [], _ => by simp [hf_y]
  | a :: as, hl => by
    have ha : f a = true := hl a List.mem_cons_self
    simp only [List.cons_append, List.takeWhile_cons, ha, ↓reduceIte,
      takeWhile_append_singleton_eq f y hf_y as (fun z hz ↦ hl z (List.mem_cons_of_mem a hz))]

private lemma dropWhile_append_singleton_eq {α : Type*} (f : α → Bool) (y : α)
    (hf_y : f y = false) :
    ∀ l : List α, (∀ x ∈ l, f x = true) → (l ++ [y]).dropWhile f = [y]
  | [], _ => by simp [hf_y]
  | a :: as, hl => by
    have ha : f a = true := hl a List.mem_cons_self
    simp only [List.cons_append, List.dropWhile_cons, ha, ↓reduceIte,
      dropWhile_append_singleton_eq f y hf_y as (fun z hz ↦ hl z (List.mem_cons_of_mem a hz))]

private lemma step_adversarialExtremumStack_pair (L k : ℕ) (hk_pos : 0 < k) (hk : 2 * (k + 1) ≤ L) :
    ((adversarialExtremumStack L k hk_pos (by omega)).step (adversarialPair L k).1).step
        (adversarialPair L k).2 =
      adversarialExtremumStack L (k + 1) (Nat.succ_pos k) hk := by
  set sk := adversarialExtremumStack L k hk_pos (by omega)
  set Mk := (adversarialPair L k).1
  set mk := (adversarialPair L k).2
  have hcur_eq : sk.currentLevel = (adversarialPair L (k - 1)).2 := by
    rcases Nat.exists_eq_succ_of_ne_zero hk_pos.ne' with ⟨k', hk_eq⟩
    have hpairs_eq : sk.pairs = adversarialPairs L k :=
      pairs_adversarialExtremumStack L k hk_pos (by omega)
    have hl : (adversarialPairs L k).getLast
        (by rw [adversarialPairs_def]; simp [hk_pos.ne']) = adversarialPair L (k - 1) := by
      subst hk_eq
      simp [adversarialPairs_def, List.range_succ]
    have hlast : sk.pairs.getLast sk.nonempty = adversarialPair L (k - 1) := by
      rw [← hl]
      exact List.getLast_congr sk.nonempty _ hpairs_eq
    rw [ExtremumStack.currentLevel_def, ExtremumStack.topPair_def, hlast]
  have hcur_lt : sk.currentLevel < Mk := by
    rw [hcur_eq]
    simp only [Mk, adversarialPair_def, PreisachGrid.lt_iff_index_lt]
    omega
  obtain ⟨hstep_M, _⟩ := ExtremumStack.stepWithOps_of_gt hcur_lt
  have htake_M : sk.pairs.takeWhile (fun p ↦ decide (Mk < p.1)) = sk.pairs := by
    rw [List.takeWhile_eq_self_iff]
    intro p hp
    rw [pairs_adversarialExtremumStack, adversarialPairs_def, List.mem_map] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    rw [decide_eq_true_iff]
    simp only [Mk, adversarialPair_def, PreisachGrid.lt_iff_index_lt]
    omega
  have hpairs_M : (sk.step Mk).pairs = adversarialPairs L k ++ [(Mk, Mk)] := by
    rw [hstep_M, htake_M, pairs_adversarialExtremumStack]
  have hmk_lt_Mk : mk < Mk := by
    simp only [Mk, mk, adversarialPair_def, PreisachGrid.lt_iff_index_lt]
    omega
  have hmk_lt_cur : mk < (sk.step Mk).currentLevel := by
    rwa [ExtremumStack.currentLevel_step]
  obtain ⟨hrest_m, hstep_m, _⟩ := ExtremumStack.stepWithOps_of_lt hmk_lt_cur
  have hfalse : decide ((Mk, Mk).2 < mk) = false := by
    simp [not_lt.mpr hmk_lt_Mk.le]
  have htrue : ∀ p ∈ adversarialPairs L k, decide (p.2 < mk) = true := by
    intro p hp
    rw [adversarialPairs_def, List.mem_map] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    rw [decide_eq_true_iff]
    simp only [mk, adversarialPair_def, PreisachGrid.lt_iff_index_lt]
    omega
  have htake_m : (sk.step Mk).pairs.takeWhile (fun p ↦ decide (p.2 < mk)) =
      adversarialPairs L k := by
    rw [hpairs_M]
    exact takeWhile_append_singleton_eq _ (Mk, Mk) hfalse _ htrue
  have hdrop_m : (sk.step Mk).pairs.dropWhile (fun p ↦ decide (p.2 < mk)) = [(Mk, Mk)] := by
    rw [hpairs_M]
    exact dropWhile_append_singleton_eq _ (Mk, Mk) hfalse _ htrue
  have hh_m : ((sk.step Mk).pairs.dropWhile (fun p ↦ decide (p.2 < mk))).head hrest_m =
      (Mk, Mk) :=
    list_head_eq_of_eq_singleton hrest_m hdrop_m
  ext1
  rw [hstep_m, htake_m, hh_m, pairs_adversarialExtremumStack, adversarialPairs_def L (k + 1),
    adversarialPairs_def L k, List.range_succ, List.map_append, List.map_singleton]

/-- `extremumStack` evaluated on `adversarialPrefixWord` recovers `adversarialExtremumStack`. -/
@[simp, grind =]
theorem extremumStack_adversarialPrefixWord (L k : ℕ) (hk_pos : 0 < k) (hk : 2 * k ≤ L) :
    extremumStack (adversarialPrefixWord L k hk_pos hk) =
      adversarialExtremumStack L k hk_pos hk := by
  induction k with
  | zero => exact absurd hk_pos (lt_irrefl 0)
  | succ k ih =>
    cases k with
    | zero =>
      have hw1 : adversarialPrefixWord L 1 hk_pos hk =
          (NonemptyWord.singleton (adversarialPair L 0).1).snoc (adversarialPair L 0).2 := by
        ext1
        simp [adversarialPrefixWord_def, adversarialInputList_def]
      have hlt : (adversarialPair L 0).2 < (adversarialPair L 0).1 := by
        simp only [adversarialPair_def, PreisachGrid.lt_iff_index_lt]
        omega
      have hcur : (adversarialPair L 0).2 <
          (ExtremumStack.singleton (adversarialPair L 0).1).currentLevel := by
        simpa using hlt
      obtain ⟨hrest, hpairs, _⟩ := ExtremumStack.stepWithOps_of_lt hcur
      have hnot : ¬ ((adversarialPair L 0).1 < (adversarialPair L 0).2) := not_lt.mpr hlt.le
      have htake : (ExtremumStack.singleton (adversarialPair L 0).1).pairs.takeWhile
          (fun p ↦ decide (p.2 < (adversarialPair L 0).2)) = [] := by
        rw [ExtremumStack.pairs_singleton, List.takeWhile_cons, decide_eq_false hnot]
        rfl
      have hdrop : (ExtremumStack.singleton (adversarialPair L 0).1).pairs.dropWhile
          (fun p ↦ decide (p.2 < (adversarialPair L 0).2)) =
          [((adversarialPair L 0).1, (adversarialPair L 0).1)] := by
        rw [ExtremumStack.pairs_singleton, List.dropWhile_cons, decide_eq_false hnot]
        rfl
      have hh := list_head_eq_of_eq_singleton hrest hdrop
      ext1
      rw [hw1, extremumStack_snoc, extremumStack_singleton, hpairs, htake, hh,
        pairs_adversarialExtremumStack, adversarialPairs_def]
      simp
    | succ k' =>
      have hsnoc : adversarialPrefixWord L (k' + 2) hk_pos hk =
          ((adversarialPrefixWord L (k' + 1) (Nat.succ_pos k') (by omega)).snoc
            (adversarialPair L (k' + 1)).1).snoc (adversarialPair L (k' + 1)).2 := by
        ext1
        simp [adversarialPrefixWord_def, adversarialInputList_def, List.range_succ,
          List.flatMap_append, List.append_assoc]
      rw [hsnoc, extremumStack_snoc, extremumStack_snoc, ih (Nat.succ_pos k') (by omega)]
      exact step_adversarialExtremumStack_pair L (k' + 1) (Nat.succ_pos k') hk

/-- Theorem 7.4 (`\label{thm:lower}`, lines 1141–1175): for every grid resolution `L`, every target
depth `k` with `0 < k` and `2 * k ≤ L`, and EVERY deterministic online compact $\mathcal{R}$-minimal
algorithm `A : DeterministicOnlineCompactRepr L`, the shifted adversarial sequence
`adversarialPrefixWord L k hk_pos hk` builds a compact strict stack of depth `k`, and the final
input `u = PreisachGrid.one L` forces `k` deactivated pairs and `k + 1` output changes. -/
theorem outputChange_lower_bound {L k : ℕ} (hk_pos : 0 < k) (hk : 2 * k ≤ L)
    (A : DeterministicOnlineCompactRepr L) :
    let w := adversarialPrefixWord L k hk_pos hk
    let u := PreisachGrid.one L
    (extremumStack w).length = k ∧
      IsStrictExtremumStack (extremumStack w).pairs ∧
      A.deadCount (A.run w) = 0 ∧
      (deactivatedPairs A w u).card = k ∧
      (activatedPairs A w u).card = 1 ∧
      onlineOutputChangeCost A w u = k + 1 := by
  intro w u
  have hstack : extremumStack w = adversarialExtremumStack L k hk_pos hk :=
    extremumStack_adversarialPrefixWord L k hk_pos hk
  have hstrict : IsStrictExtremumStack (extremumStack w).pairs := by
    rw [hstack, isStrictExtremumStack_def]
    refine ⟨(adversarialExtremumStack L k hk_pos hk).chain_fst,
      (adversarialExtremumStack L k hk_pos hk).chain_snd, fun p hp ↦ ?_⟩
    exact (adversarialPairs_strict_lt_one hk p hp).1
  have hlt : ∀ p ∈ (extremumStack w).pairs, p.1 < u := by
    rw [hstack]
    exact fun p hp ↦ (adversarialPairs_strict_lt_one hk p hp).2
  have hoc := onlineOutputChangeCost_of_forall_lt A w hlt
  have hlen : (extremumStack w).length = k := by
    rw [hstack, length_adversarialExtremumStack]
  rw [hlen] at hoc
  exact ⟨hlen, hstrict, A.deadCount_run_eq_zero w, hoc.1, hoc.2.1, hoc.2.2⟩

private lemma evalList_singleton_replicate {α : Type*} [LinearOrder α] (x : α) (m : ℕ)
    (xs : List α) :
    (ExtremumStack.singleton x).evalList (List.replicate m x ++ xs) =
      (ExtremumStack.singleton x).evalList xs := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, ExtremumStack.evalList_cons,
      ExtremumStack.step_of_eq (ExtremumStack.currentLevel_singleton x).symm]
    exact ih

private lemma replicate_cons_append {α : Type*} (x : α) (m : ℕ) (xs : List α) :
    List.replicate m x ++ x :: xs = x :: (List.replicate m x ++ xs) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

private lemma extremumStack_replicate_append {α : Type*} [LinearOrder α] (x : α) (m : ℕ)
    (xs : List α) :
    extremumStack ⟨List.replicate m x ++ x :: xs, by simp⟩ =
      extremumStack ⟨x :: xs, List.cons_ne_nil x xs⟩ := by
  have hhead :
      (⟨List.replicate m x ++ x :: xs, by simp⟩ : NonemptyWord α) =
        ⟨x :: (List.replicate m x ++ xs), List.cons_ne_nil x _⟩ :=
    NonemptyWord.ext (replicate_cons_append x m xs)
  have hrhs : ∀ l : List α,
      extremumStack ⟨x :: l, List.cons_ne_nil x l⟩ = (ExtremumStack.singleton x).evalList l := by
    intro l
    rw [extremumStack_def, extremumStackWithOps_def, ExtremumStack.evalList_def]
    rfl
  rw [hhead, hrhs, evalList_singleton_replicate, ← hrhs]

private lemma adversarialInputList_head (L k : ℕ) (hk_pos : 0 < k) :
    ∃ tl, adversarialInputList L k = (adversarialPair L 0).1 :: tl := by
  cases k with
  | zero => exact absurd hk_pos (lt_irrefl 0)
  | succ k' =>
    rw [adversarialInputList_def, List.range_succ_eq_map, List.flatMap_cons]
    exact ⟨_, rfl⟩

private theorem exists_grid_adversarial_word {L n : ℕ} (hL : 2 ≤ L) (hn : 2 ≤ n) :
    ∃ (w : NonemptyWord (PreisachGrid L)) (uLast : PreisachGrid L),
      w.length = n - 1 ∧
      (extremumStack w).length = (if n = 2 then 1 else min ((n - 1) / 2) (L / 2)) ∧
      ∀ p ∈ (extremumStack w).pairs, p.1 < uLast := by
  by_cases hn2 : n = 2
  · subst hn2
    refine ⟨NonemptyWord.singleton (PreisachGrid.zero L), PreisachGrid.one L, rfl, by simp, ?_⟩
    intro p hp
    rw [extremumStack_singleton, ExtremumStack.pairs_singleton, List.mem_singleton] at hp
    subst hp
    rw [PreisachGrid.lt_iff_index_lt, PreisachGrid.index_zero, PreisachGrid.index_one]
    omega
  · have hn3 : 3 ≤ n := by omega
    let k : ℕ := min ((n - 1) / 2) (L / 2)
    have hk_pos : 0 < k := Nat.lt_min.mpr ⟨by omega, by omega⟩
    have hk_leL : 2 * k ≤ L := by omega
    have hk_len : 2 * k ≤ n - 1 := by omega
    let w0 := adversarialPrefixWord L k hk_pos hk_leL
    have hw0_len : w0.toList.length = 2 * k := length_adversarialPrefixWord L k hk_pos hk_leL
    let M0 := (adversarialPair L 0).1
    obtain ⟨tlWords, hw0_list⟩ : ∃ tlWords, w0.toList = M0 :: tlWords := by
      rw [show w0.toList = adversarialInputList L k from
        congrArg NonemptyWord.toList (adversarialPrefixWord_def L k hk_pos hk_leL)]
      exact adversarialInputList_head L k hk_pos
    let pad := (n - 1) - 2 * k
    let w : NonemptyWord (PreisachGrid L) :=
      ⟨List.replicate pad M0 ++ M0 :: tlWords, by simp⟩
    have hw_len : w.length = n - 1 := by
      simp only [NonemptyWord.length_def, w, List.length_append, List.length_replicate]
      have hlen_tl : (M0 :: tlWords).length = 2 * k := by rw [← hw0_list, hw0_len]
      rw [hlen_tl]
      omega
    have hw_stack : extremumStack w = adversarialExtremumStack L k hk_pos hk_leL := by
      have hw_eq : extremumStack w = extremumStack ⟨M0 :: tlWords, List.cons_ne_nil M0 tlWords⟩ :=
        extremumStack_replicate_append M0 pad tlWords
      have hw0_eq : (⟨M0 :: tlWords, List.cons_ne_nil M0 tlWords⟩ :
          NonemptyWord (PreisachGrid L)) = w0 := by
        ext1
        exact hw0_list.symm
      rw [hw_eq, hw0_eq, extremumStack_adversarialPrefixWord]
    refine ⟨w, PreisachGrid.one L, hw_len, ?_, ?_⟩
    · have hlen_w : (extremumStack w).length = k := by
        rw [hw_stack, length_adversarialExtremumStack]
      simp [hn2, hlen_w, k]
    · rw [hw_stack]
      exact fun p hp ↦ (adversarialPairs_strict_lt_one hk_leL p hp).2

/-- Universal horizon form of Theorem 7.4 (`\label{thm:lower}`, lines 1147–1151, 1163–1167): for
EVERY grid resolution `L ≥ 2` and EVERY sequence length `n ≥ 2`, there exists a prefix `w` of
length `n - 1` and final input `uLast` such that for every `A : DeterministicOnlineCompactRepr L`,
at step `n - 1` `A` incurs `k_{n-1}` deactivated pairs and `k_{n-1} + 1` output changes, where
`k_{n-1} = (n - 1) / 2` whenever `3 ≤ n ≤ L + 1` and `k_{n-1} = 1` at `n = 2`. -/
theorem outputChange_lower_bound_all_horizons {L n : ℕ} (hL : 2 ≤ L) (hn : 2 ≤ n) :
    ∃ (w : NonemptyWord (PreisachGrid L)) (uLast : PreisachGrid L),
      w.length = n - 1 ∧
      ∀ A : DeterministicOnlineCompactRepr L,
        (extremumStack w).length = (if n = 2 then 1 else min ((n - 1) / 2) (L / 2)) ∧
        (deactivatedPairs A w uLast).card = (extremumStack w).length ∧
        (activatedPairs A w uLast).card = 1 ∧
        onlineOutputChangeCost A w uLast = (extremumStack w).length + 1 := by
  obtain ⟨w, uLast, hw_len, hstack_len, hlt⟩ := exists_grid_adversarial_word hL hn
  refine ⟨w, uLast, hw_len, fun A ↦ ?_⟩
  have hoc := onlineOutputChangeCost_of_forall_lt A w hlt
  exact ⟨hstack_len, hoc.1, hoc.2.1, hoc.2.2⟩

private def gridToFinOrderEmb (n : ℕ) : PreisachGrid n ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (PreisachGrid.equivFin n) fun a b hab ↦ by
    change (PreisachGrid.equivFin n a).val < (PreisachGrid.equivFin n b).val
    rw [PreisachGrid.equivFin_apply_val, PreisachGrid.equivFin_apply_val,
      ← PreisachGrid.lt_iff_index_lt]
    exact hab

private theorem exists_adversarial_word_of_orderEmbedding {α : Type*} [LinearOrder α] {n : ℕ}
    (hn : 2 ≤ n) (e : Fin (n + 1) ↪o α) :
    ∃ (w : NonemptyWord α) (uLast : α),
      w.length = n - 1 ∧
      (extremumStack w).length = (if n = 2 then 1 else (n - 1) / 2) ∧
      ∀ p ∈ (extremumStack w).pairs, p.1 < uLast := by
  obtain ⟨w0, u0Last, hw0_len, hstack0_len, hlt0⟩ := exists_grid_adversarial_word (L := n) hn hn
  let emb : PreisachGrid n ↪o α := (gridToFinOrderEmb n).trans e
  let w : NonemptyWord α := w0.map emb
  have hmin : min ((n - 1) / 2) (n / 2) = (n - 1) / 2 :=
    min_eq_left (Nat.div_le_div_right (by omega))
  refine ⟨w, emb u0Last, by rw [NonemptyWord.length_map, hw0_len], ?_, fun p hp ↦ ?_⟩
  · rw [← mapOrderEmbedding_extremumStack emb w0, ExtremumStack.length_mapOrderEmbedding,
      hstack0_len, hmin]
  · rw [← mapOrderEmbedding_extremumStack emb w0, ExtremumStack.pairs_mapOrderEmbedding,
      List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact emb.lt_iff_lt.mpr (hlt0 q hq)

/-- General Theorem 7.4 (`\label{thm:lower}`, lines 1141–1175) via an order embedding
`e : Fin (n + 1) ↪o α` witnessing $|\alpha| \ge n + 1$: for EVERY `α` with `e : Fin (n + 1) ↪o α`
and `n ≥ 2`, there exist `w : NonemptyWord α` (`w.length = n - 1`) and `uLast : α` forcing every
`A : OnlineCompactAlgo α` to incur `(extremumStack w).length` deactivations and
`(extremumStack w).length + 1` output changes on step `uLast`. -/
theorem outputChange_lower_bound_of_orderEmbedding {α : Type*} [LinearOrder α] {n : ℕ}
    (hn : 2 ≤ n) (e : Fin (n + 1) ↪o α) :
    ∃ (w : NonemptyWord α) (uLast : α),
      w.length = n - 1 ∧
      ∀ A : OnlineCompactAlgo α,
        (extremumStack w).length = (if n = 2 then 1 else (n - 1) / 2) ∧
        (algoDeactivatedPairs A w uLast).card = (extremumStack w).length ∧
        (algoActivatedPairs A w uLast).card = 1 ∧
        algoOutputChangeCost A w uLast = (extremumStack w).length + 1 := by
  obtain ⟨w, uLast, hw_len, hstack_len, hlt⟩ := exists_adversarial_word_of_orderEmbedding hn e
  refine ⟨w, uLast, hw_len, fun A ↦ ?_⟩
  have hoc := algoOutputChangeCost_of_forall_lt A w hlt
  exact ⟨hstack_len, hoc.1, hoc.2.1, hoc.2.2⟩

/-- Finite-domain specialization of Theorem 7.4 (`\label{thm:lower}`, lines 1144–1151) for
`n + 1 ≤ Fintype.card α`. -/
theorem outputChange_lower_bound_fintype {α : Type*} [LinearOrder α] [Fintype α] {n : ℕ}
    (hn : 2 ≤ n) (hcard : n + 1 ≤ Fintype.card α) :
    ∃ (w : NonemptyWord α) (uLast : α),
      w.length = n - 1 ∧
      ∀ A : OnlineCompactAlgo α,
        (extremumStack w).length = (if n = 2 then 1 else (n - 1) / 2) ∧
        (algoDeactivatedPairs A w uLast).card = (extremumStack w).length ∧
        (algoActivatedPairs A w uLast).card = 1 ∧
        algoOutputChangeCost A w uLast = (extremumStack w).length + 1 :=
  outputChange_lower_bound_of_orderEmbedding hn
    ((Fin.castLEOrderEmb hcard).trans (Fintype.orderIsoFinOfCardEq α rfl).toOrderEmbedding)

/-- Infinite-domain specialization of Theorem 7.4 (`\label{thm:lower}`, lines 1144–1151, e.g. `ℝ`
or `ℤ`) for every `n ≥ 2` and `[Infinite α]`. -/
theorem outputChange_lower_bound_infinite {α : Type*} [LinearOrder α] [Infinite α] {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ (w : NonemptyWord α) (uLast : α),
      w.length = n - 1 ∧
      ∀ A : OnlineCompactAlgo α,
        (extremumStack w).length = (if n = 2 then 1 else (n - 1) / 2) ∧
        (algoDeactivatedPairs A w uLast).card = (extremumStack w).length ∧
        (algoActivatedPairs A w uLast).card = 1 ∧
        algoOutputChangeCost A w uLast = (extremumStack w).length + 1 := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq α (n + 1)
  exact outputChange_lower_bound_of_orderEmbedding hn
    ((s.orderIsoOfFin hs).toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ s)))

end AdversarialLowerBound

section RandomizedLowerBound

/-- Randomized online compact algorithm (Remark 7.5, lines 1177–1189):
a probability measure `(Seed, prob)` over deterministic `OnlineCompactAlgo α` instances (capturing
both single-seed and coin-tape randomization via step-indexed states), where every seed yields an
exact compact active set `(extremumStack w).pairs.toFinset` with `0` dead pairs. -/
structure RandomizedOnlineCompactAlgo.{u, v} (α : Type u) [LinearOrder α] where
  /-- Sample space of random seeds / coin tapes. -/
  Seed : Type v
  /-- Measurable space structure on `Seed`. -/
  instMeasurable : MeasurableSpace Seed
  /-- Probability distribution on `Seed`. -/
  prob : MeasureTheory.Measure Seed
  /-- Normalization of `prob` to a probability measure. -/
  isProbability : MeasureTheory.IsProbabilityMeasure prob
  /-- Deterministic compact online algorithm induced by seed `ω`. -/
  algo : Seed → OnlineCompactAlgo.{u} α

/-- Expected single-step output-change cost of `R : RandomizedOnlineCompactAlgo α` on prefix `w`
and new input `u`. -/
noncomputable def RandomizedOnlineCompactAlgo.expectedOutputChangeCost.{u, v}
    {α : Type u} [LinearOrder α] (R : RandomizedOnlineCompactAlgo.{u, v} α)
    (w : NonemptyWord α) (u : α) : ℝ :=
  @MeasureTheory.integral R.Seed ℝ _ _ R.instMeasurable R.prob
    (fun ω ↦ (algoOutputChangeCost (R.algo ω) w u : ℝ))

/-- Definitional expansion of `RandomizedOnlineCompactAlgo.expectedOutputChangeCost`. -/
theorem RandomizedOnlineCompactAlgo.expectedOutputChangeCost_def.{u, v}
    {α : Type u} [LinearOrder α] (R : RandomizedOnlineCompactAlgo.{u, v} α)
    (w : NonemptyWord α) (u : α) :
    R.expectedOutputChangeCost w u =
      @MeasureTheory.integral R.Seed ℝ _ _ R.instMeasurable R.prob
        (fun ω ↦ (algoOutputChangeCost (R.algo ω) w u : ℝ)) := by
  unfold RandomizedOnlineCompactAlgo.expectedOutputChangeCost; rfl

/-- Embeds any deterministic `OnlineCompactAlgo α` as a Dirac-distributed
`RandomizedOnlineCompactAlgo α`. -/
noncomputable def RandomizedOnlineCompactAlgo.ofDeterministic.{u, v} {α : Type u} [LinearOrder α]
    (A : OnlineCompactAlgo.{u} α) : RandomizedOnlineCompactAlgo.{u, v} α where
  Seed := PUnit.{v + 1}
  instMeasurable := inferInstance
  prob := MeasureTheory.Measure.dirac PUnit.unit
  isProbability := MeasureTheory.Measure.dirac.isProbabilityMeasure
  algo _ := A

/-- Non-vacuity witness: `RandomizedOnlineCompactAlgo.{u, v} α` is nonempty for every linearly
ordered type `α` and every seed universe `v`. -/
theorem exists_randomizedOnlineCompactAlgo.{u, v} (α : Type u) [LinearOrder α] :
    Nonempty (RandomizedOnlineCompactAlgo.{u, v} α) :=
  ⟨RandomizedOnlineCompactAlgo.ofDeterministic (canonicalOnlineAlgoGeneral α)⟩

/-- Measure-space form of Remark 7.5 (`\label{rem:randomized}`, lines 1177–1189): on the oblivious
adversarial `(w, uLast)` for `e : Fin (n + 1) ↪o α`, every sample path `ω : Ω` of any probability
measure `P` over `A : Ω → OnlineCompactAlgo α` incurs `(extremumStack w).length` deactivated pairs
and `(extremumStack w).length + 1` output changes, and the expected cost equals
`((extremumStack w).length + 1 : ℝ)`. -/
theorem randomized_outputChange_lower_bound_measure.{u, v} {α : Type u} [LinearOrder α]
    {n : ℕ} (hn : 2 ≤ n) (e : Fin (n + 1) ↪o α) :
    ∃ (w : NonemptyWord α) (uLast : α),
      w.length = n - 1 ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure P] (A : Ω → OnlineCompactAlgo.{u} α),
        (extremumStack w).length = (if n = 2 then 1 else (n - 1) / 2) ∧
        (∀ ω : Ω,
          (algoDeactivatedPairs (A ω) w uLast).card = (extremumStack w).length ∧
          (algoActivatedPairs (A ω) w uLast).card = 1 ∧
          algoOutputChangeCost (A ω) w uLast = (extremumStack w).length + 1) ∧
        (∫ ω : Ω, (algoOutputChangeCost (A ω) w uLast : ℝ) ∂P) =
          ((extremumStack w).length + 1 : ℝ) := by
  obtain ⟨w, uLast, hw_len, hstack_len, hlt⟩ := exists_adversarial_word_of_orderEmbedding hn e
  refine ⟨w, uLast, hw_len, fun Ω _ P _ A ↦ ?_⟩
  have hpath : ∀ ω : Ω,
      (algoDeactivatedPairs (A ω) w uLast).card = (extremumStack w).length ∧
      (algoActivatedPairs (A ω) w uLast).card = 1 ∧
      algoOutputChangeCost (A ω) w uLast = (extremumStack w).length + 1 :=
    fun ω ↦ algoOutputChangeCost_of_forall_lt (A ω) w hlt
  refine ⟨hstack_len, hpath, ?_⟩
  have hconst : (fun ω : Ω ↦ (algoOutputChangeCost (A ω) w uLast : ℝ)) =ᵐ[P]
      fun _ ↦ ((extremumStack w).length + 1 : ℝ) :=
    Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [(hpath ω).2.2]; push_cast; rfl
  rw [MeasureTheory.integral_congr_ae hconst, MeasureTheory.integral_const,
    MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul]

/-- Remark 7.5 (`\label{rem:randomized}`, lines 1177–1189): bundled `RandomizedOnlineCompactAlgo`
lower bound for every `e : Fin (n + 1) ↪o α` and `n ≥ 2`. -/
theorem randomized_outputChange_lower_bound.{u, v} {α : Type u} [LinearOrder α]
    {n : ℕ} (hn : 2 ≤ n) (e : Fin (n + 1) ↪o α) :
    ∃ (w : NonemptyWord α) (uLast : α),
      w.length = n - 1 ∧
      ∀ R : RandomizedOnlineCompactAlgo.{u, v} α,
        (extremumStack w).length = (if n = 2 then 1 else (n - 1) / 2) ∧
        (∀ ω : R.Seed,
          (algoDeactivatedPairs (R.algo ω) w uLast).card = (extremumStack w).length ∧
          (algoActivatedPairs (R.algo ω) w uLast).card = 1 ∧
          algoOutputChangeCost (R.algo ω) w uLast = (extremumStack w).length + 1) ∧
        R.expectedOutputChangeCost w uLast = ((extremumStack w).length + 1 : ℝ) := by
  obtain ⟨w, uLast, hw_len, hmeas⟩ := randomized_outputChange_lower_bound_measure.{u, v} hn e
  refine ⟨w, uLast, hw_len, fun R ↦ ?_⟩
  rw [RandomizedOnlineCompactAlgo.expectedOutputChangeCost_def]
  exact @hmeas R.Seed R.instMeasurable R.prob R.isProbability R.algo

/-- Finite-domain specialization of Remark 7.5 for
`n + 1 ≤ Fintype.card α`. -/
theorem randomized_outputChange_lower_bound_fintype.{u, v} {α : Type u} [LinearOrder α]
    [Fintype α] {n : ℕ} (hn : 2 ≤ n) (hcard : n + 1 ≤ Fintype.card α) :
    ∃ (w : NonemptyWord α) (uLast : α),
      w.length = n - 1 ∧
      ∀ R : RandomizedOnlineCompactAlgo.{u, v} α,
        (extremumStack w).length = (if n = 2 then 1 else (n - 1) / 2) ∧
        (∀ ω : R.Seed,
          (algoDeactivatedPairs (R.algo ω) w uLast).card = (extremumStack w).length ∧
          (algoActivatedPairs (R.algo ω) w uLast).card = 1 ∧
          algoOutputChangeCost (R.algo ω) w uLast = (extremumStack w).length + 1) ∧
        R.expectedOutputChangeCost w uLast = ((extremumStack w).length + 1 : ℝ) :=
  randomized_outputChange_lower_bound.{u, v} hn
    ((Fin.castLEOrderEmb hcard).trans (Fintype.orderIsoFinOfCardEq α rfl).toOrderEmbedding)

/-- Infinite-domain specialization of Remark 7.5 for `[Infinite α]`. -/
theorem randomized_outputChange_lower_bound_infinite.{u, v} {α : Type u} [LinearOrder α]
    [Infinite α] {n : ℕ} (hn : 2 ≤ n) :
    ∃ (w : NonemptyWord α) (uLast : α),
      w.length = n - 1 ∧
      ∀ R : RandomizedOnlineCompactAlgo.{u, v} α,
        (extremumStack w).length = (if n = 2 then 1 else (n - 1) / 2) ∧
        (∀ ω : R.Seed,
          (algoDeactivatedPairs (R.algo ω) w uLast).card = (extremumStack w).length ∧
          (algoActivatedPairs (R.algo ω) w uLast).card = 1 ∧
          algoOutputChangeCost (R.algo ω) w uLast = (extremumStack w).length + 1) ∧
        R.expectedOutputChangeCost w uLast = ((extremumStack w).length + 1 : ℝ) := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq α (n + 1)
  exact randomized_outputChange_lower_bound.{u, v} hn
    ((s.orderIsoOfFin hs).toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ s)))

end RandomizedLowerBound

section RamTruncationAndAmortized

/-- Genuine word-RAM array-backed extremum stack (`\label{rem:ram}`, lines
1191–1206): stores pairs in a contiguous buffer `buf : Array (α × α)` with logical stack depth
`topLen ≤ buf.size`, allowing bulk truncation by overwriting `topLen` in $1 = O(1)$ pointer
operation. -/
structure ArrayTruncStack (α : Type*) where
  /-- Underlying random-access array buffer. -/
  buf : Array (α × α)
  /-- Logical active length pointer `topLen ≤ buf.size`. -/
  topLen : ℕ
  /-- In-bounds invariant for `topLen`. -/
  topLen_le : topLen ≤ buf.size

/-- Active pair slice represented by `S : ArrayTruncStack α`. -/
def ArrayTruncStack.activeSlice {α : Type*} (S : ArrayTruncStack α) : List (α × α) :=
  S.buf.toList.take S.topLen

/-- Definitional expansion of `ArrayTruncStack.activeSlice`. -/
theorem ArrayTruncStack.activeSlice_def {α : Type*} (S : ArrayTruncStack α) :
    S.activeSlice = S.buf.toList.take S.topLen := by
  unfold ArrayTruncStack.activeSlice
  rfl

/-- Length of `S.activeSlice` equals `S.topLen`. -/
@[simp, grind =]
theorem ArrayTruncStack.length_activeSlice {α : Type*} (S : ArrayTruncStack α) :
    S.activeSlice.length = S.topLen := by
  rw [activeSlice_def, List.length_take, Array.length_toList]
  exact min_eq_left S.topLen_le

/-- Constructs an `ArrayTruncStack α` from a pair list `π`. -/
def ArrayTruncStack.ofList {α : Type*} (π : List (α × α)) : ArrayTruncStack α where
  buf := π.toArray
  topLen := π.length
  topLen_le := by simp

/-- `ArrayTruncStack.ofList π` has active slice `π`. -/
@[simp, grind =]
theorem ArrayTruncStack.activeSlice_ofList {α : Type*} (π : List (α × α)) :
    (ArrayTruncStack.ofList π).activeSlice = π := by
  simp [activeSlice_def, ofList]

/-- Word-RAM array pointer-truncation cost (Remark 7.6, lines 1193–1194):
adjusting the length variable `topLen` requires `1` memory operation. -/
def ramTruncationPointerOps : ℕ := 1

/-- Definitional expansion of `ramTruncationPointerOps`. -/
theorem ramTruncationPointerOps_def : ramTruncationPointerOps = 1 := by
  unfold ramTruncationPointerOps
  rfl

/-- Truncates `S : ArrayTruncStack α` in-place to logical length `newLen ≤ S.topLen` in
`ramTruncationPointerOps = 1` memory operation without modifying `buf`. -/
def ArrayTruncStack.truncate {α : Type*} (S : ArrayTruncStack α) (newLen : ℕ)
    (hle : newLen ≤ S.topLen) : ArrayTruncStack α where
  buf := S.buf
  topLen := newLen
  topLen_le := hle.trans S.topLen_le

/-- `ArrayTruncStack.truncate` updates `activeSlice` to `S.activeSlice.take newLen`. -/
theorem ArrayTruncStack.activeSlice_truncate {α : Type*} (S : ArrayTruncStack α) (newLen : ℕ)
    (hle : newLen ≤ S.topLen) :
    (S.truncate newLen hle).activeSlice = S.activeSlice.take newLen := by
  rw [activeSlice_def, activeSlice_def, List.take_take, min_eq_left hle]
  rfl

/-- Truncates `S : ArrayTruncStack α` at `domBoundary S.activeSlice u` in $O(1)$ pointer operations
(`ramTruncationPointerOps`), yielding `survivingPrefix S.activeSlice u`. -/
def ArrayTruncStack.truncateDom {α : Type*} [LinearOrder α] (S : ArrayTruncStack α) (u : α) :
    ArrayTruncStack α :=
  S.truncate (domBoundary S.activeSlice u) (by
    rw [← S.length_activeSlice]
    exact domBoundary_le_length _ _)

/-- `ArrayTruncStack.truncateDom` produces `survivingPrefix S.activeSlice u`. -/
theorem ArrayTruncStack.activeSlice_truncateDom {α : Type*} [LinearOrder α]
    (S : ArrayTruncStack α) (u : α) :
    (S.truncateDom u).activeSlice = survivingPrefix S.activeSlice u := by
  rw [survivingPrefix_def]
  exact S.activeSlice_truncate (domBoundary S.activeSlice u) _

/-- Remark 7.6 (`\label{rem:ram}`, lines 1191–1198): while `ArrayTruncStack.truncateDom` truncates
the adversarial array in `ramTruncationPointerOps = 1` word-RAM operation, any compact algorithm `A`
still incurs `k` deactivated pairs and `k + 1` output changes on the adversarial step. -/
theorem ramTruncation_vs_outputChangeCost {L k : ℕ} (hk_pos : 0 < k) (hk : 2 * k ≤ L)
    (A : DeterministicOnlineCompactRepr L) :
    let w := adversarialPrefixWord L k hk_pos hk
    let S := ArrayTruncStack.ofList (extremumStack w).pairs
    (S.truncateDom (PreisachGrid.one L)).activeSlice =
        survivingPrefix (extremumStack w).pairs (PreisachGrid.one L) ∧
      (S.truncateDom (PreisachGrid.one L)).topLen = 0 ∧
      ramTruncationPointerOps = 1 ∧
      (deactivatedPairs A w (PreisachGrid.one L)).card = k ∧
      onlineOutputChangeCost A w (PreisachGrid.one L) = k + 1 := by
  intro w S
  have htrunc := S.activeSlice_truncateDom (PreisachGrid.one L)
  have hstack : extremumStack w = adversarialExtremumStack L k hk_pos hk :=
    extremumStack_adversarialPrefixWord L k hk_pos hk
  have hdom : domBoundary (extremumStack w).pairs (PreisachGrid.one L) = 0 := by
    rw [hstack]
    exact (domBoundary_eq_zero_of_forall_lt fun p hp ↦
      (adversarialPairs_strict_lt_one hk p hp).2).1
  have hoc := outputChange_lower_bound hk_pos hk A
  refine ⟨by simpa [S] using htrunc, ?_, rfl, hoc.2.2.2.1, hoc.2.2.2.2.2⟩
  change domBoundary S.activeSlice (PreisachGrid.one L) = 0
  simpa [S] using hdom

/-- Single-step potential bound for cumulative deactivations (`\label{rem:tight}`, lines 1200–1206):
`(s.step u).length + (stackDeactivatedPairs s u).card ≤ s.length + 1`. -/
theorem length_step_add_stackDeactivated_le {α : Type*} [LinearOrder α]
    (s : ExtremumStack α) (u : α) :
    (s.step u).length + (stackDeactivatedPairs s u).card ≤ s.length + 1 := by
  rcases lt_trichotomy u s.currentLevel with hlt | heq | hgt
  · obtain ⟨hrest, hpairs, _⟩ := ExtremumStack.stepWithOps_of_lt hlt
    set pref := s.pairs.takeWhile (fun p ↦ decide (p.2 < u))
    set rest := s.pairs.dropWhile (fun p ↦ decide (p.2 < u))
    have hsplit : s.pairs = pref ++ rest := List.takeWhile_append_dropWhile.symm
    have hsub : pref.toFinset ⊆ (s.step u).pairs.toFinset := by
      intro p hp
      rw [List.mem_toFinset] at hp ⊢
      rw [hpairs]
      exact List.mem_append_left _ hp
    have hsdiff : stackDeactivatedPairs s u ⊆ rest.toFinset := by
      rw [stackDeactivatedPairs_def, hsplit, List.toFinset_append]
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_union.mp hp1 with hp_pref | hp_rest
      · exact absurd (hsub hp_pref) hp2
      · exact hp_rest
    have hcard : (stackDeactivatedPairs s u).card ≤ rest.length :=
      (Finset.card_le_card hsdiff).trans (List.toFinset_card_le rest)
    have hlen_s : s.length = pref.length + rest.length := by
      rw [ExtremumStack.length_def, hsplit, List.length_append]
    have hlen_step : (s.step u).length = pref.length + 1 := by
      simp [ExtremumStack.length_def, hpairs]
    omega
  · rw [stackDeactivatedPairs_def, ExtremumStack.step_of_eq heq]
    simp
  · have hoc := stackOutputChange_of_gt s hgt
    obtain ⟨hpairs, _⟩ := ExtremumStack.stepWithOps_of_gt hgt
    have hsplit : s.pairs.length =
        (s.pairs.takeWhile (fun p ↦ decide (u < p.1))).length +
          (s.pairs.dropWhile (fun p ↦ decide (u < p.1))).length := by
      have hsp := List.takeWhile_append_dropWhile
        (p := fun p : α × α ↦ decide (u < p.1)) (l := s.pairs)
      rw [← List.length_append, hsp]
    have hlen_step : (s.step u).length =
        (s.pairs.takeWhile (fun p ↦ decide (u < p.1))).length + 1 := by
      simp [ExtremumStack.length_def, hpairs]
    rw [hoc.1, hlen_step, ExtremumStack.length_def s, hsplit]
    omega

private lemma prefix_ofFn_castSucc {α : Type*} {n : ℕ} (u : Fin (n + 2) → α)
    (t : Fin (n + 1)) :
    (NonemptyWord.ofFn (fun i : Fin (n + 1) ↦ u i.castSucc)).«prefix» t.val =
      (NonemptyWord.ofFn u).«prefix» t.castSucc.val := by
  ext1
  simp only [NonemptyWord.toList_prefix, NonemptyWord.toList_ofFn, Fin.val_castSucc]
  apply List.ext_getElem
  · simp; omega
  · intro i _ _
    simp only [List.getElem_take, List.getElem_ofFn]
    rfl

/-- Remark 7.7 (`\label{rem:tight}`, lines 1200–1206): over `n` online steps along any trajectory
`u : Fin (n + 1) → α` in any linearly ordered domain `α`, total deactivated pairs never exceed
`n`. -/
theorem total_deactivated_le_steps_general {α : Type*} [LinearOrder α] {n : ℕ}
    (u : Fin (n + 1) → α) :
    (∑ t : Fin n,
      (stackDeactivatedPairs (extremumStackTrajectory u t.castSucc) (u t.succ)).card) ≤ n := by
  have hsum :
      (∑ t : Fin n,
        (stackDeactivatedPairs (extremumStackTrajectory u t.castSucc) (u t.succ)).card) +
        (extremumStackTrajectory u (Fin.last n)).length ≤
        (extremumStackTrajectory u 0).length + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      let u' : Fin (n + 1) → α := fun i ↦ u i.castSucc
      have hih := ih u'
      have hprefix : ∀ t : Fin n,
          extremumStackTrajectory u' t.castSucc =
            extremumStackTrajectory u t.castSucc.castSucc := by
        intro t
        rw [← extremumStack_prefix_ofFn, ← extremumStack_prefix_ofFn,
          prefix_ofFn_castSucc u t.castSucc]
      have hlast_eq :
          extremumStackTrajectory u' (Fin.last n) =
            extremumStackTrajectory u (Fin.last n).castSucc := by
        rw [← extremumStack_prefix_ofFn, ← extremumStack_prefix_ofFn,
          prefix_ofFn_castSucc u (Fin.last n)]
      have hstep := length_step_add_stackDeactivated_le
        (extremumStackTrajectory u (Fin.last n).castSucc) (u (Fin.last n).succ)
      rw [← extremumStackTrajectory_succ] at hstep
      have hlast_succ : Fin.last (n + 1) = (Fin.last n).succ := by ext; simp
      rw [Fin.sum_univ_castSucc, hlast_succ]
      have hcongr :
          (∑ t : Fin n,
            (stackDeactivatedPairs (extremumStackTrajectory u t.castSucc.castSucc)
              (u t.succ.castSucc)).card) =
            ∑ t : Fin n,
              (stackDeactivatedPairs (extremumStackTrajectory u' t.castSucc)
                (u' t.succ)).card := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hprefix t]
      have h0 : extremumStackTrajectory u' 0 = extremumStackTrajectory u 0 := by
        simp [extremumStackTrajectory_zero, u']
      rw [hlast_eq, h0] at hih
      dsimp only [Fin.succ_castSucc]
      rw [hcongr]
      omega
  have h1 : (extremumStackTrajectory u 0).length = 1 := by simp
  have hpos : 0 < (extremumStackTrajectory u (Fin.last n)).length :=
    (extremumStackTrajectory u (Fin.last n)).length_pos
  omega

/-- Remark 7.7 (`\label{rem:tight}`, lines 1200–1206): over `n` online steps along any grid
trajectory `u : Fin (n + 1) → PreisachGrid L`, total deactivated pairs never exceed `n`. -/
theorem total_deactivated_le_steps {L n : ℕ} (u : Fin (n + 1) → PreisachGrid L) :
    (∑ t : Fin n,
      (stackDeactivatedPairs (extremumStackTrajectory u t.castSucc) (u t.succ)).card) ≤ n :=
  total_deactivated_le_steps_general u

/-- Remark 7.7 (`\label{rem:tight}`, lines 1200–1206): cumulative push/pop operation count over `n`
steps along any discrete trajectory `u : Fin (n + 1) → PreisachGrid L` is at most `2 * n` ($O(1)$
amortized operations per step) by `Dynamics.sum_stepOps_trajectory_le_two_mul`. -/
theorem total_stepOps_trajectory_le_two_mul {L n : ℕ} (u : Fin (n + 1) → PreisachGrid L) :
    (∑ t : Fin n, (extremumStackTrajectory u t.castSucc).stepOps (u t.succ)) ≤ 2 * n :=
  Dynamics.sum_stepOps_trajectory_le_two_mul u

end RamTruncationAndAmortized

end Papers.arxiv_2606_05245

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallory E. Gaspard, Naomi Ehrich Leonard,
   "A Framework for Exploring Social Interactions in Multiagent Decision-Making for Two-Queue
   Systems", arXiv:2603.27972, https://arxiv.org/abs/2603.27972. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.PotentialGame
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Queue Selection Congestion Game and Nash Configuration Band

This module formalizes the physical queue states, the two-queue selection congestion game, its
Rosenthal exact potential, the characterization of Nash equilibrium queue configurations for
identical resource costs, and the Nash configuration band $\mathcal{N}$ from Sections 2–4 of
Gaspard and Leonard (`arXiv:2603.27972`).

## Main declarations

- `Papers.arxiv_2603_27972.QueueLoc`, `Papers.arxiv_2603_27972.TwoQueueChoice`: physical agent
  locations (`W`, `A`, `B`, encoded as `0, +1, -1`) and two-queue congestion-game strategies.
- `Papers.arxiv_2603_27972.countW`, `countA`, `countB`, `queueImbalance`,
  `nashImbalanceBound`, `inNashBand`: queue counts, signed imbalance $\Delta Q = n_A - n_B$,
  parity threshold $\Delta Q_*$, and Nash configuration band $\mathcal{N}$.
- `Papers.arxiv_2603_27972.queuePlayerCost`, `IsQueueNashEquilibrium`, `rosenthalPotential`,
  `isExactPotential_rosenthalPotential`, `exists_isQueueNashEquilibrium`: two-queue congestion
  game linked to `GameTheory.IsNashEquilibrium` and `GameTheory.IsExactPotential`.
- `Papers.arxiv_2603_27972.isQueueNashEquilibrium_of_abs_choiceImbalance_le_one`,
  `isQueueNashEquilibrium_iff_abs_choiceImbalance_le_one`,
  `prop1_monotone_counterexample`: equilibrium characterization for identical nondecreasing and
  strictly increasing costs, together with the constant-cost counterexample when monotonicity is
  not strict.
- `Papers.arxiv_2603_27972.two_le_abs_queueImbalance_of_countW_eq_zero_not_inNashBand`,
  `inNashBand_iff_isQueueNashEquilibrium`: minimum imbalance $b_\# = 2$ outside $\mathcal{N}$
  when $W$ is empty, and equivalence between $\mathcal{N}$ and congestion-game Nash equilibria.

## Source correspondence

- Section 2 (`conference_101719.tex:91-125`): `QueueLoc`, `QueueLoc.toInt`, `countW`, `countA`,
  `countB`.
- Section 3, Definition 1 (`conference_101719.tex:146-152`): `TwoQueueChoice`, `queuePlayerCost`,
  `IsQueueNashEquilibrium`, `rosenthalPotential`, `isExactPotential_rosenthalPotential`,
  `exists_isQueueNashEquilibrium`.
- Section 3, Proposition 1 (`conference_101719.tex:154-161`):
  `isQueueNashEquilibrium_of_abs_choiceImbalance_le_one`,
  `isQueueNashEquilibrium_iff_abs_choiceImbalance_le_one`, `prop1_monotone_counterexample`.
- Section 4, Definition 2 (`conference_101719.tex:169-185`): `queueImbalance`,
  `nashImbalanceBound`, `inNashBand`, `two_le_abs_queueImbalance_of_countW_eq_zero_not_inNashBand`,
  `exists_abs_queueImbalance_eq_two`.

## Formalization Notes

In Section 3 (Proposition 1), Definition 1 assumes only that the resource costs are nondecreasing,
whereas the forward direction of the characterization requires the cost function $c$ to be strictly
increasing (as noted in the proof when a strict inequality is invoked). Counterexample
`prop1_monotone_counterexample` exhibits $N = 2$ agents in queue $A$ under the constant cost
$c \equiv 0$, which is a Nash equilibrium despite $|n_A - n_B| = 2 > 1$. Under `StrictMono c`,
`isQueueNashEquilibrium_iff_abs_choiceImbalance_le_one` establishes the exact equivalence. In
Definition 2, the minimum imbalance $b_\# = 2$ outside $\mathcal{N}$ requires $n_W = 0$;
`two_le_abs_queueImbalance_of_countW_eq_zero_not_inNashBand` formalizes this sharp condition.
-/

public section

open Finset

namespace Papers.arxiv_2603_27972

/-! ### Physical Queue Locations and Two-Queue Strategies -/

/-- Physical state $\ell_i \in \{W, A, B\}$ of an agent in the two-queue system with waiting pool.
-/
inductive QueueLoc : Type
  | W
  | A
  | B
  deriving DecidableEq, Repr

@[nolint defsWithUnderscore]
instance : Fintype QueueLoc :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun k ↦ match k with | ⟨0, _⟩ => .W | ⟨1, _⟩ => .A | ⟨2, _⟩ => .B
      invFun := fun q ↦ match q with | .W => 0 | .A => 1 | .B => 2
      left_inv := fun k ↦ match k with
        | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      right_inv := fun q ↦ by cases q <;> rfl }

@[nolint defsWithUnderscore]
instance : MeasurableSpace QueueLoc := ⊤

instance : MeasurableSingletonClass QueueLoc := ⟨fun _ ↦ trivial⟩

namespace QueueLoc

/-- Integer code $\ell_i \in \{0, +1, -1\}$ matching $W \mapsto 0$, $A \mapsto 1$, $B \mapsto -1$.
-/
@[expose, nolint defsWithUnderscore]
def toInt : QueueLoc → ℤ
  | W => 0
  | A => 1
  | B => -1

/-- Definitional equation for `QueueLoc.toInt`. -/
theorem toInt_def (q : QueueLoc) :
    q.toInt = match q with | W => 0 | A => 1 | B => -1 := rfl

@[simp, grind =]
theorem toInt_W : QueueLoc.W.toInt = 0 := rfl

@[simp, grind =]
theorem toInt_A : QueueLoc.A.toInt = 1 := rfl

@[simp, grind =]
theorem toInt_B : QueueLoc.B.toInt = -1 := rfl

/-- Injectivity of the `{0, 1, -1}` integer encoding of physical queue locations. -/
theorem toInt_injective : Function.Injective QueueLoc.toInt := by
  intro x y h
  cases x <;> cases y <;> simp_all

end QueueLoc

/-- Strategy space $\{-1, 1\}$ for the two-queue congestion game (`A` or `B`, without waiting pool).
-/
inductive TwoQueueChoice : Type
  | A
  | B
  deriving DecidableEq, Repr

@[nolint defsWithUnderscore]
instance : Fintype TwoQueueChoice :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .A else .B
      invFun := fun q ↦ match q with | .A => true | .B => false
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun q ↦ by cases q <;> rfl }

namespace TwoQueueChoice

/-- Embedding of two-queue strategies into physical queue locations. -/
@[expose, nolint defsWithUnderscore]
def toQueueLoc : TwoQueueChoice → QueueLoc
  | A => .A
  | B => .B

/-- Definitional equation for `TwoQueueChoice.toQueueLoc`. -/
theorem toQueueLoc_def (q : TwoQueueChoice) :
    q.toQueueLoc = match q with | A => .A | B => .B := rfl

@[simp, grind =]
theorem toQueueLoc_A : TwoQueueChoice.A.toQueueLoc = .A := rfl

@[simp, grind =]
theorem toQueueLoc_B : TwoQueueChoice.B.toQueueLoc = .B := rfl

/-- The opponent queue in $\{A, B\}$. -/
@[expose, nolint defsWithUnderscore]
def other : TwoQueueChoice → TwoQueueChoice
  | A => B
  | B => A

@[simp, grind =]
theorem other_A : TwoQueueChoice.A.other = .B := rfl

@[simp, grind =]
theorem other_B : TwoQueueChoice.B.other = .A := rfl

@[simp, grind =]
theorem other_other (q : TwoQueueChoice) : q.other.other = q := by
  cases q <;> rfl

/-- Integer sign $\ell_i \in \{1, -1\}$ of a two-queue choice. -/
@[expose, nolint defsWithUnderscore]
def toInt (q : TwoQueueChoice) : ℤ := q.toQueueLoc.toInt

@[simp, grind =]
theorem toInt_A : TwoQueueChoice.A.toInt = 1 := rfl

@[simp, grind =]
theorem toInt_B : TwoQueueChoice.B.toInt = -1 := rfl

end TwoQueueChoice

/-! ### Queue Membership Counts and Imbalance -/

section Counts

variable {N : ℕ}

/-- Number of agents in the waiting pool $W$. -/
@[expose, nolint defsWithUnderscore]
def countW (ℓ : Fin N → QueueLoc) : ℕ :=
  (Finset.univ.filter fun i ↦ ℓ i = .W).card

/-- Number of agents in queue $A$. -/
@[expose, nolint defsWithUnderscore]
def countA (ℓ : Fin N → QueueLoc) : ℕ :=
  (Finset.univ.filter fun i ↦ ℓ i = .A).card

/-- Number of agents in queue $B$. -/
@[expose, nolint defsWithUnderscore]
def countB (ℓ : Fin N → QueueLoc) : ℕ :=
  (Finset.univ.filter fun i ↦ ℓ i = .B).card

theorem countW_def (ℓ : Fin N → QueueLoc) :
    countW ℓ = (Finset.univ.filter fun i ↦ ℓ i = .W).card := rfl

theorem countA_def (ℓ : Fin N → QueueLoc) :
    countA ℓ = (Finset.univ.filter fun i ↦ ℓ i = .A).card := rfl

theorem countB_def (ℓ : Fin N → QueueLoc) :
    countB ℓ = (Finset.univ.filter fun i ↦ ℓ i = .B).card := rfl

/-- The waiting pool and queues $A, B$ partition all $N$ agents. -/
@[simp, grind =]
theorem countW_add_countA_add_countB (ℓ : Fin N → QueueLoc) :
    countW ℓ + countA ℓ + countB ℓ = N := by
  have h1 : (Finset.univ.filter fun i ↦ ℓ i = .W) ∪
      (Finset.univ.filter fun i ↦ ℓ i = .A) =
      Finset.univ.filter fun i ↦ ℓ i = .W ∨ ℓ i = .A := by
    ext i; simp only [mem_union, mem_filter, mem_univ, true_and]
  have hdisj1 : Disjoint (Finset.univ.filter fun i ↦ ℓ i = .W)
      (Finset.univ.filter fun i ↦ ℓ i = .A) :=
    Finset.disjoint_filter.mpr fun i _ hW hA ↦ by rw [hW] at hA; contradiction
  have h2 : (Finset.univ.filter fun i ↦ ℓ i = .W ∨ ℓ i = .A) ∪
      (Finset.univ.filter fun i ↦ ℓ i = .B) = Finset.univ := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    cases ℓ i <;> simp
  have hdisj2 : Disjoint (Finset.univ.filter fun i ↦ ℓ i = .W ∨ ℓ i = .A)
      (Finset.univ.filter fun i ↦ ℓ i = .B) :=
    Finset.disjoint_filter.mpr fun i _ hWA hB ↦ by
      rcases hWA with hW | hA <;> [rw [hW] at hB; rw [hA] at hB] <;> contradiction
  calc
    countW ℓ + countA ℓ + countB ℓ
      = (Finset.univ.filter fun i ↦ ℓ i = .W ∨ ℓ i = .A).card + countB ℓ := by
          rw [countW_def, countA_def, ← Finset.card_union_of_disjoint hdisj1, h1]
    _ = (Finset.univ : Finset (Fin N)).card := by
          rw [countB_def, ← Finset.card_union_of_disjoint hdisj2, h2]
    _ = N := Finset.card_fin N

theorem countW_le (ℓ : Fin N → QueueLoc) : countW ℓ ≤ N := by
  have h := countW_add_countA_add_countB ℓ
  omega

theorem countA_le (ℓ : Fin N → QueueLoc) : countA ℓ ≤ N := by
  have h := countW_add_countA_add_countB ℓ
  omega

theorem countB_le (ℓ : Fin N → QueueLoc) : countB ℓ ≤ N := by
  have h := countW_add_countA_add_countB ℓ
  omega

/-- Number of agents choosing queue $A$ in a two-queue profile. -/
@[expose, nolint defsWithUnderscore]
def countChoiceA (ℓ : Fin N → TwoQueueChoice) : ℕ :=
  (Finset.univ.filter fun i ↦ ℓ i = .A).card

/-- Number of agents choosing queue $B$ in a two-queue profile. -/
@[expose, nolint defsWithUnderscore]
def countChoiceB (ℓ : Fin N → TwoQueueChoice) : ℕ :=
  (Finset.univ.filter fun i ↦ ℓ i = .B).card

theorem countChoiceA_def (ℓ : Fin N → TwoQueueChoice) :
    countChoiceA ℓ = (Finset.univ.filter fun i ↦ ℓ i = .A).card := rfl

theorem countChoiceB_def (ℓ : Fin N → TwoQueueChoice) :
    countChoiceB ℓ = (Finset.univ.filter fun i ↦ ℓ i = .B).card := rfl

/-- Total count identity for two-queue strategy profiles: $n_A + n_B = N$. -/
@[simp, grind =]
theorem countChoiceA_add_countChoiceB (ℓ : Fin N → TwoQueueChoice) :
    countChoiceA ℓ + countChoiceB ℓ = N := by
  have hunion : (Finset.univ.filter fun i ↦ ℓ i = .A) ∪
      (Finset.univ.filter fun i ↦ ℓ i = .B) = Finset.univ := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    cases ℓ i <;> simp
  have hdisj : Disjoint (Finset.univ.filter fun i ↦ ℓ i = .A)
      (Finset.univ.filter fun i ↦ ℓ i = .B) :=
    Finset.disjoint_filter.mpr fun i _ hA hB ↦ by rw [hA] at hB; contradiction
  rw [countChoiceA_def, countChoiceB_def, ← Finset.card_union_of_disjoint hdisj, hunion,
    Finset.card_fin]

private lemma countChoiceA_of_toQueueLoc (ℓ : Fin N → TwoQueueChoice) :
    countA (fun i ↦ (ℓ i).toQueueLoc) = countChoiceA ℓ := by
  simp only [countA_def, countChoiceA_def]
  congr 1; ext i; cases h : ℓ i <;> simp [h]

private lemma countChoiceB_of_toQueueLoc (ℓ : Fin N → TwoQueueChoice) :
    countB (fun i ↦ (ℓ i).toQueueLoc) = countChoiceB ℓ := by
  simp only [countB_def, countChoiceB_def]
  congr 1; ext i; cases h : ℓ i <;> simp [h]

private lemma card_filter_update_eq_add_one {α : Type*} [DecidableEq α] {s : Finset (Fin N)}
    (f : Fin N → α) {i : Fin N} (hi : i ∈ s) {a : α} (hfi : f i ≠ a) :
    (s.filter fun j ↦ Function.update f i a j = a).card =
      (s.filter fun j ↦ f j = a).card + 1 := by
  have hsplit : s.filter (fun j ↦ Function.update f i a j = a) =
      insert i (s.filter fun j ↦ f j = a) := by
    ext j
    simp only [mem_filter, mem_insert]
    by_cases hji : j = i
    · subst hji; simp [hi, hfi]
    · simp [hji]
  have hnot : i ∉ s.filter fun j ↦ f j = a := by simp [hfi]
  rw [hsplit, Finset.card_insert_of_notMem hnot]

private lemma card_filter_update_eq_sub_one {α : Type*} [DecidableEq α] {s : Finset (Fin N)}
    (f : Fin N → α) {i : Fin N} (hi : i ∈ s) {a b : α} (hfi : f i = a) (hab : b ≠ a) :
    (s.filter fun j ↦ Function.update f i b j = a).card + 1 =
      (s.filter fun j ↦ f j = a).card := by
  have hsplit : s.filter (fun j ↦ f j = a) =
      insert i (s.filter fun j ↦ Function.update f i b j = a) := by
    ext j
    simp only [mem_filter, mem_insert]
    by_cases hji : j = i
    · subst hji; simp [hi, hfi, hab]
    · simp [hji]
  have hnot : i ∉ s.filter fun j ↦ Function.update f i b j = a := by simp [hab]
  rw [hsplit, Finset.card_insert_of_notMem hnot]

/-- Switching agent $i$ from $B$ to $A$ increases $n_A$ by $1$ and decreases $n_B$ by $1$. -/
theorem countChoiceA_update_A_of_B {ℓ : Fin N → TwoQueueChoice} {i : Fin N} (hi : ℓ i = .B) :
    countChoiceA (Function.update ℓ i .A) = countChoiceA ℓ + 1 ∧
      countChoiceB (Function.update ℓ i .A) + 1 = countChoiceB ℓ := by
  refine ⟨?_, ?_⟩
  · exact card_filter_update_eq_add_one ℓ (Finset.mem_univ i) (by simp [hi])
  · exact card_filter_update_eq_sub_one ℓ (Finset.mem_univ i) hi (by decide)

/-- Switching agent $i$ from $A$ to $B$ decreases $n_A$ by $1$ and increases $n_B$ by $1$. -/
theorem countChoiceB_update_B_of_A {ℓ : Fin N → TwoQueueChoice} {i : Fin N} (hi : ℓ i = .A) :
    countChoiceB (Function.update ℓ i .B) = countChoiceB ℓ + 1 ∧
      countChoiceA (Function.update ℓ i .B) + 1 = countChoiceA ℓ := by
  refine ⟨?_, ?_⟩
  · exact card_filter_update_eq_add_one ℓ (Finset.mem_univ i) (by simp [hi])
  · exact card_filter_update_eq_sub_one ℓ (Finset.mem_univ i) hi (by decide)

end Counts

/-! ### Queue Selection Congestion Game (Section 3) -/

section CongestionGame

variable {N : ℕ}

/-- Cost incurred by agent $i$ in the two-queue congestion game: $c_A(n_A)$ if $\ell_i = A$, or
$c_B(n_B)$ if
$\ell_i = B$. -/
@[expose, nolint defsWithUnderscore]
def queuePlayerCost (cA cB : ℕ → ℝ) (i : Fin N) (ℓ : Fin N → TwoQueueChoice) : ℝ :=
  match ℓ i with
  | .A => cA (countChoiceA ℓ)
  | .B => cB (countChoiceB ℓ)

theorem queuePlayerCost_def (cA cB : ℕ → ℝ) (i : Fin N) (ℓ : Fin N → TwoQueueChoice) :
    queuePlayerCost cA cB i ℓ =
      match ℓ i with | .A => cA (countChoiceA ℓ) | .B => cB (countChoiceB ℓ) := rfl

@[simp, grind =]
theorem queuePlayerCost_of_A {cA cB : ℕ → ℝ} {i : Fin N} {ℓ : Fin N → TwoQueueChoice}
    (h : ℓ i = .A) : queuePlayerCost cA cB i ℓ = cA (countChoiceA ℓ) := by
  simp [queuePlayerCost_def, h]

@[simp, grind =]
theorem queuePlayerCost_of_B {cA cB : ℕ → ℝ} {i : Fin N} {ℓ : Fin N → TwoQueueChoice}
    (h : ℓ i = .B) : queuePlayerCost cA cB i ℓ = cB (countChoiceB ℓ) := by
  simp [queuePlayerCost_def, h]

/-- A strategy profile $\boldsymbol{\ell} \in \{A, B\}^N$ is a pure-strategy Nash equilibrium of the
two-queue congestion game iff it is a Nash
equilibrium for the negated cost utility profile in `GameTheory.IsNashEquilibrium`. -/
@[expose, nolint defsWithUnderscore]
def IsQueueNashEquilibrium (cA cB : ℕ → ℝ) (ℓ : Fin N → TwoQueueChoice) : Prop :=
  GameTheory.IsNashEquilibrium (fun i x ↦ -queuePlayerCost cA cB i x) ℓ

theorem isQueueNashEquilibrium_def (cA cB : ℕ → ℝ) (ℓ : Fin N → TwoQueueChoice) :
    IsQueueNashEquilibrium cA cB ℓ =
      GameTheory.IsNashEquilibrium (fun i x ↦ -queuePlayerCost cA cB i x) ℓ := rfl

/-- Unilateral no-cost-decrease characterization of `IsQueueNashEquilibrium`: no agent $i$ can
strictly decrease its cost by switching to the opposite queue. -/
@[grind =]
theorem isQueueNashEquilibrium_iff (cA cB : ℕ → ℝ) (ℓ : Fin N → TwoQueueChoice) :
    IsQueueNashEquilibrium cA cB ℓ ↔
      ∀ i : Fin N, ∀ q : TwoQueueChoice,
        queuePlayerCost cA cB i ℓ ≤ queuePlayerCost cA cB i (Function.update ℓ i q) := by
  simp only [IsQueueNashEquilibrium, GameTheory.isNashEquilibrium_iff, neg_le_neg_iff]

/-- Rosenthal exact potential $\Phi(\boldsymbol{\ell}) = -\sum_{k=1}^{n_A} c_A(k) -
\sum_{k=1}^{n_B} c_B(k)$ for the two-queue congestion game. -/
@[expose, nolint defsWithUnderscore]
def rosenthalPotential (cA cB : ℕ → ℝ) (ℓ : Fin N → TwoQueueChoice) : ℝ :=
  -((∑ k ∈ Finset.range (countChoiceA ℓ), cA (k + 1)) +
    ∑ k ∈ Finset.range (countChoiceB ℓ), cB (k + 1))

theorem rosenthalPotential_def (cA cB : ℕ → ℝ) (ℓ : Fin N → TwoQueueChoice) :
    rosenthalPotential cA cB ℓ =
      -((∑ k ∈ Finset.range (countChoiceA ℓ), cA (k + 1)) +
        ∑ k ∈ Finset.range (countChoiceB ℓ), cB (k + 1)) := rfl

/-- Rosenthal's theorem: `rosenthalPotential` is an exact potential (`GameTheory.IsExactPotential`)
for the two-queue congestion game. -/
theorem isExactPotential_rosenthalPotential (N : ℕ) (cA cB : ℕ → ℝ) :
    GameTheory.IsExactPotential
      (fun (i : Fin N) (x : Fin N → TwoQueueChoice) ↦ -queuePlayerCost cA cB i x)
      (rosenthalPotential cA cB) := by
  intro ℓ i q
  cases hℓi : ℓ i <;> cases q
  · simp [← hℓi]
  · obtain ⟨hB, hA⟩ := countChoiceB_update_B_of_A hℓi
    dsimp only
    rw [queuePlayerCost_of_A hℓi,
      queuePlayerCost_of_B (Function.update_self i .B ℓ)]
    simp only [rosenthalPotential_def]
    rw [← hA, hB, Finset.sum_range_succ, Finset.sum_range_succ]
    ring
  · obtain ⟨hA, hB⟩ := countChoiceA_update_A_of_B hℓi
    dsimp only
    rw [queuePlayerCost_of_B hℓi,
      queuePlayerCost_of_A (Function.update_self i .A ℓ)]
    simp only [rosenthalPotential_def]
    rw [hA, ← hB, Finset.sum_range_succ, Finset.sum_range_succ]
    ring
  · simp [← hℓi]

/-- Every two-queue selection congestion game admits at least one pure-strategy Nash equilibrium. -/
theorem exists_isQueueNashEquilibrium (N : ℕ) (cA cB : ℕ → ℝ) :
    ∃ ℓ : Fin N → TwoQueueChoice, IsQueueNashEquilibrium cA cB ℓ := by
  have hpot : GameTheory.IsOrdinalPotentialOn (fun _ ↦ Set.univ)
      (fun (i : Fin N) (x : Fin N → TwoQueueChoice) ↦ -queuePlayerCost cA cB i x)
      (rosenthalPotential cA cB) :=
    ((isExactPotential_rosenthalPotential N cA cB).isExactPotentialOn _).isOrdinalPotentialOn
  have hfin : (Set.pi Set.univ (fun _ : Fin N ↦ (Set.univ : Set TwoQueueChoice))).Finite :=
    Set.toFinite _
  have hne : (Set.pi Set.univ (fun _ : Fin N ↦ (Set.univ : Set TwoQueueChoice))).Nonempty :=
    ⟨fun _ ↦ .A, fun _ _ ↦ trivial⟩
  obtain ⟨ℓ, hℓ⟩ := GameTheory.exists_isNashEquilibriumOn_of_isOrdinalPotentialOn_finite
    hfin hne hpot
  exact ⟨ℓ, (GameTheory.isNashEquilibriumOn_univ_iff).mp hℓ⟩

/-- Signed queue imbalance $\Delta Q = n_A - n_B$ for a two-queue strategy profile. -/
@[expose, nolint defsWithUnderscore]
def choiceImbalance (ℓ : Fin N → TwoQueueChoice) : ℤ :=
  (countChoiceA ℓ : ℤ) - (countChoiceB ℓ : ℤ)

theorem choiceImbalance_def (ℓ : Fin N → TwoQueueChoice) :
    choiceImbalance ℓ = (countChoiceA ℓ : ℤ) - (countChoiceB ℓ : ℤ) := rfl

/-- Backward direction of Proposition 1: under identical nondecreasing
resource costs $c$, any configuration satisfying $|n_A - n_B| \le 1$ is a Nash equilibrium. -/
theorem isQueueNashEquilibrium_of_abs_choiceImbalance_le_one {c : ℕ → ℝ} (hc : Monotone c)
    {ℓ : Fin N → TwoQueueChoice} (hbal : |choiceImbalance ℓ| ≤ 1) :
    IsQueueNashEquilibrium c c ℓ := by
  rw [isQueueNashEquilibrium_iff]
  rw [choiceImbalance_def, abs_le] at hbal
  intro i q
  cases hℓi : ℓ i <;> cases q
  · simp [← hℓi]
  · obtain ⟨hB, _⟩ := countChoiceB_update_B_of_A hℓi
    rw [queuePlayerCost_of_A hℓi, queuePlayerCost_of_B (Function.update_self i .B ℓ), hB]
    exact hc (by omega)
  · obtain ⟨hA, _⟩ := countChoiceA_update_A_of_B hℓi
    rw [queuePlayerCost_of_B hℓi, queuePlayerCost_of_A (Function.update_self i .A ℓ), hA]
    exact hc (by omega)
  · simp [← hℓi]

/-- Repaired full equivalence of Proposition 1: under identical
strictly increasing resource costs $c$, a configuration $\boldsymbol{\ell}$ is a Nash equilibrium
if and only if $|n_A - n_B| \le 1$. -/
theorem isQueueNashEquilibrium_iff_abs_choiceImbalance_le_one {c : ℕ → ℝ} (hc : StrictMono c)
    (ℓ : Fin N → TwoQueueChoice) :
    IsQueueNashEquilibrium c c ℓ ↔ |choiceImbalance ℓ| ≤ 1 := by
  refine ⟨fun hne ↦ ?_, isQueueNashEquilibrium_of_abs_choiceImbalance_le_one hc.monotone⟩
  rw [isQueueNashEquilibrium_iff] at hne
  by_contra hnot
  rw [choiceImbalance_def, not_le, lt_abs] at hnot
  rcases hnot with hgt | hlt
  · have hpos : 0 < countChoiceA ℓ := by omega
    rw [countChoiceA_def, Finset.card_pos] at hpos
    obtain ⟨i, hi⟩ := hpos
    have hℓi : ℓ i = .A := (Finset.mem_filter.mp hi).2
    have hcost := hne i .B
    obtain ⟨hB, _⟩ := countChoiceB_update_B_of_A hℓi
    rw [queuePlayerCost_of_A hℓi, queuePlayerCost_of_B (Function.update_self i .B ℓ), hB] at hcost
    have hlt_cost : c (countChoiceB ℓ + 1) < c (countChoiceA ℓ) := hc (by omega)
    linarith
  · have hpos : 0 < countChoiceB ℓ := by omega
    rw [countChoiceB_def, Finset.card_pos] at hpos
    obtain ⟨i, hi⟩ := hpos
    have hℓi : ℓ i = .B := (Finset.mem_filter.mp hi).2
    have hcost := hne i .A
    obtain ⟨hA, _⟩ := countChoiceA_update_A_of_B hℓi
    rw [queuePlayerCost_of_B hℓi, queuePlayerCost_of_A (Function.update_self i .A ℓ), hA] at hcost
    have hlt_cost : c (countChoiceA ℓ + 1) < c (countChoiceB ℓ) := hc (by omega)
    linarith

/-- Erratum counterexample for Proposition 1: when $c$ is only
nondecreasing (`Monotone`) rather than strictly increasing, the constant cost $c \equiv 0$ with
$N = 2$ agents both in queue $A$ satisfies $|n_A - n_B| = 2 > 1$ yet is still a Nash equilibrium.
-/
theorem prop1_monotone_counterexample :
    ∃ (c : ℕ → ℝ) (ℓ : Fin 2 → TwoQueueChoice),
      Monotone c ∧ 1 < |choiceImbalance ℓ| ∧ IsQueueNashEquilibrium c c ℓ := by
  refine ⟨fun _ ↦ 0, fun _ ↦ .A, monotone_const, ?_, ?_⟩
  · have hA : countChoiceA (fun _ : Fin 2 ↦ TwoQueueChoice.A) = 2 := by
      simp [countChoiceA_def]
    have hB : countChoiceB (fun _ : Fin 2 ↦ TwoQueueChoice.A) = 0 := by
      simp [countChoiceB_def]
    rw [choiceImbalance_def, hA, hB]
    norm_num
  · rw [isQueueNashEquilibrium_iff]
    intro i q
    cases q <;> simp [queuePlayerCost_of_A, queuePlayerCost_of_B]

end CongestionGame

/-! ### Nash Configuration Band $\mathcal{N}$ (Section 4, Definition 2) -/

section NashBand

variable {N : ℕ}

/-- Signed queue imbalance $\Delta Q(\boldsymbol{\ell}) := n_A - n_B$ on physical states
$\boldsymbol{\ell} : \mathrm{Fin}\,N \to \{W, A, B\}$. -/
@[expose, nolint defsWithUnderscore]
def queueImbalance (ℓ : Fin N → QueueLoc) : ℤ :=
  (countA ℓ : ℤ) - (countB ℓ : ℤ)

theorem queueImbalance_def (ℓ : Fin N → QueueLoc) :
    queueImbalance ℓ = (countA ℓ : ℤ) - (countB ℓ : ℤ) := rfl

theorem abs_queueImbalance_le_nat (ℓ : Fin N → QueueLoc) :
    |queueImbalance ℓ| ≤ (N : ℤ) := by
  have hsum := countW_add_countA_add_countB ℓ
  rw [queueImbalance_def, abs_le]
  omega

/-- Target Nash equilibrium imbalance magnitude $\Delta Q_* := 0$ for even $N$, $1$ for odd $N$. -/
@[expose, nolint defsWithUnderscore]
def nashImbalanceBound (N : ℕ) : ℤ :=
  if Even N then 0 else 1

theorem nashImbalanceBound_def (N : ℕ) :
    nashImbalanceBound N = if Even N then 0 else 1 := rfl

@[simp, grind =]
theorem nashImbalanceBound_of_even {N : ℕ} (h : Even N) : nashImbalanceBound N = 0 := by
  rw [nashImbalanceBound_def]
  split_ifs
  rfl

@[simp, grind =]
theorem nashImbalanceBound_of_odd {N : ℕ} (h : Odd N) : nashImbalanceBound N = 1 := by
  rw [nashImbalanceBound_def]
  split_ifs with he
  · exact absurd he (Nat.not_even_iff_odd.mpr h)
  · rfl

theorem nashImbalanceBound_nonneg (N : ℕ) : 0 ≤ nashImbalanceBound N := by
  rw [nashImbalanceBound_def]; split_ifs <;> omega

theorem nashImbalanceBound_le_one (N : ℕ) : nashImbalanceBound N ≤ 1 := by
  rw [nashImbalanceBound_def]; split_ifs <;> omega

/-- Membership in the Nash configuration band
$\mathcal{N} := \{\mathcal{X} \in \mathcal{S} : n_W = 0 \land |\Delta Q| \le \Delta Q_*\}$. -/
@[expose, nolint defsWithUnderscore]
def inNashBand (ℓ : Fin N → QueueLoc) : Prop :=
  countW ℓ = 0 ∧ |queueImbalance ℓ| ≤ nashImbalanceBound N

theorem inNashBand_def (ℓ : Fin N → QueueLoc) :
    inNashBand ℓ = (countW ℓ = 0 ∧ |queueImbalance ℓ| ≤ nashImbalanceBound N) := rfl

@[grind =]
theorem inNashBand_iff (ℓ : Fin N → QueueLoc) :
    inNashBand ℓ ↔ countW ℓ = 0 ∧ |queueImbalance ℓ| ≤ nashImbalanceBound N := Iff.rfl

/-- Decidability of `inNashBand`. -/
@[nolint defsWithUnderscore]
instance instDecidableInNashBand (ℓ : Fin N → QueueLoc) : Decidable (inNashBand ℓ) :=
  inferInstanceAs (Decidable (countW ℓ = 0 ∧ |queueImbalance ℓ| ≤ nashImbalanceBound N))

/-- When $W$ is empty, $|\Delta Q| \le \Delta Q_*$ is equivalent to $|\Delta Q| \le 1$. -/
theorem abs_queueImbalance_le_nashImbalanceBound_iff {ℓ : Fin N → QueueLoc}
    (hW : countW ℓ = 0) :
    |queueImbalance ℓ| ≤ nashImbalanceBound N ↔ |queueImbalance ℓ| ≤ 1 := by
  have hsum := countW_add_countA_add_countB ℓ
  rw [hW, zero_add] at hsum
  rw [queueImbalance_def]
  rcases Nat.even_or_odd N with heven | hodd
  · rw [nashImbalanceBound_of_even heven]
    obtain ⟨m, hm⟩ := heven
    have hsum' : countA ℓ + countB ℓ = m + m := hsum.trans hm
    simp only [abs_le]
    constructor <;> intro ⟨h1, h2⟩ <;> omega
  · rw [nashImbalanceBound_of_odd hodd]

/-- Minimum queue imbalance magnitude $b_\# = 2$ outside $\mathcal{N}$ when $W$ is empty:
if $n_W = 0$ and $\mathcal{X} \notin \mathcal{N}$, then $|\Delta Q| \ge 2$ (and in fact $\ge 3$ if
$N$ is odd). -/
theorem two_le_abs_queueImbalance_of_countW_eq_zero_not_inNashBand {ℓ : Fin N → QueueLoc}
    (hW : countW ℓ = 0) (hnot : ¬ inNashBand ℓ) :
    2 ≤ |queueImbalance ℓ| := by
  have hgt : 1 < |queueImbalance ℓ| := by
    by_contra hle
    exact hnot ⟨hW, (abs_queueImbalance_le_nashImbalanceBound_iff hW).mpr (not_lt.mp hle)⟩
  omega

/-- Exactness of $b_\# = 2$ for every even $N \ge 2$: there exists a state with $n_W = 0$ outside
$\mathcal{N}$ attaining $|\Delta Q| = 2$. -/
theorem exists_abs_queueImbalance_eq_two {N : ℕ} (hN : 2 ≤ N) (heven : Even N) :
    ∃ ℓ : Fin N → QueueLoc,
      countW ℓ = 0 ∧ ¬ inNashBand ℓ ∧ |queueImbalance ℓ| = 2 := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  let ℓ : Fin (m + m) → QueueLoc := fun i ↦ if i.1 ≤ m then .A else .B
  have hW0 : countW ℓ = 0 := by
    rw [countW_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    dsimp only [ℓ]
    split_ifs <;> decide
  have hA : countA ℓ = m + 1 := by
    rw [countA_def]
    have hbij : (Finset.univ.filter fun i : Fin (m + m) ↦ ℓ i = .A).card =
        (Finset.range (m + 1)).card := by
      refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun i _ j _ h ↦ Fin.ext h)
        (fun k hk ↦ ?_)
      · have hℓi : ℓ i = .A := (Finset.mem_filter.mp hi).2
        have hle : i.1 ≤ m := by
          dsimp only [ℓ] at hℓi
          split_ifs at hℓi with h
          exact h
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
      · have hk_lt : k < m + 1 := Finset.mem_range.mp hk
        refine ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        dsimp only [ℓ]
        split_ifs
        · rfl
        · omega
    rw [hbij, Finset.card_range]
  have hsum := countW_add_countA_add_countB ℓ
  have hB : countB ℓ = m - 1 := by omega
  have himb : queueImbalance ℓ = 2 := by
    rw [queueImbalance_def, hA, hB]
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [Nat.cast_add, Nat.cast_one, hm1]
    ring
  refine ⟨ℓ, hW0, ?_, by rw [himb]; norm_num⟩
  intro hband
  have hle := hband.2
  rw [himb, nashImbalanceBound_of_even ⟨m, rfl⟩] at hle
  norm_num at hle

/-- When $W$ is empty, any physical configuration $\boldsymbol{\ell}$ embeds from a unique
two-queue congestion game strategy profile and lies in $\mathcal{N}$ iff that profile is a Nash
equilibrium for any strictly increasing symmetric cost function $c$. -/
theorem inNashBand_iff_isQueueNashEquilibrium {c : ℕ → ℝ} (hc : StrictMono c)
    (ℓ : Fin N → TwoQueueChoice) :
    inNashBand (fun i ↦ (ℓ i).toQueueLoc) ↔ IsQueueNashEquilibrium c c ℓ := by
  have hW : countW (fun i ↦ (ℓ i).toQueueLoc) = 0 := by
    rw [countW_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    cases ℓ i <;> decide
  rw [inNashBand_iff, and_iff_right hW, abs_queueImbalance_le_nashImbalanceBound_iff hW,
    isQueueNashEquilibrium_iff_abs_choiceImbalance_le_one hc, queueImbalance_def,
    choiceImbalance_def, countChoiceA_of_toQueueLoc, countChoiceB_of_toQueueLoc]

end NashBand

end Papers.arxiv_2603_27972

attribute [nolint defsWithUnderscore]
  Papers.arxiv_2603_27972.instDecidableEqQueueLoc
  Papers.arxiv_2603_27972.instReprQueueLoc
  Papers.arxiv_2603_27972.instReprQueueLoc.repr
  Papers.arxiv_2603_27972.instDecidableEqTwoQueueChoice
  Papers.arxiv_2603_27972.instReprTwoQueueChoice
  Papers.arxiv_2603_27972.instReprTwoQueueChoice.repr

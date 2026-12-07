module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht Verbeken, Arne Vanhoyweghen, Vincent
   Ginis, "Rational Dyck Excursion Counts as Sums of Generalized Fuss-Catalan Products",
   arXiv:2610.26596, https://arxiv.org/abs/2610.26596v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.BalancedPath
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.GCD.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational Dyck Walks, Step Conservation, Symmetries, and Staircase Paths

Increment walks with jump steps `+p` and `-q`, cumulative heights, step conservation, greatest
common divisor normalization, reversal-negation symmetry, and east-north staircase lattice-path
correspondence, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_26596.JumpWalk`, `walkHeight`, `upSteps`, `downSteps`: `+p`/`-q` increment
  walks, cumulative height profile, and directed step counts.
- `Papers.arxiv_2610_26596.IsReturningWalk`, `IsWeakExcursion`, `IsStrictExcursion`,
  `IsWeakMeander`, `IsPosMeander`, `IsInitialMinWalk`: path boundary predicates and decidability.
- `Papers.arxiv_2610_26596.unrestrictedWalkCount`, `weakExcursionCount`, `strictExcursionCount`,
  `posMeanderCount`, `weakMeanderCount`, `initialMinWalkCount`, `firstEntryCount`: walk counts.
- `Papers.arxiv_2610_26596.div_gcd_left_pos`, `div_gcd_right_pos`, `coprime_div_gcd`,
  `normalizeWalkEquiv`, `reverseWalkEquiv`, `returningWalkEquivStaircase`: symmetries and
  bijection with east-north staircase lattice paths.

## Source correspondence

- Section 1 (`\label{secintroduction}`, Figure 1 `\label{figwalkexamples}`): `JumpWalk`,
  `IsWeakExcursion`, `IsStrictExcursion`, `normalizeWalkEquiv`, `fig1aWalk_spec`, `fig1bWalk_spec`,
  `fig1cWalk_spec`.
- Section 2 (`\label{secmain}`, Figure 2 `\label{figcongruencesteps}`): `upSteps_add_downSteps`,
  `walkHeight_end_eq`, `unrestrictedWalkCount_eq_choose`, `isReturningWalk_iff_stepCounts`,
  `reverseWalkEquiv`, `weakExcursionCount_comm`, `strictExcursionCount_comm`,
  `returningWalkEquivStaircase`, `fig2Walk_spec`.
- Section 6 (`\label{secverification}`, Table 1 `\label{taboeis}`): normalization corollaries for
  `(6, 2) → (3, 1)`, `(6, 3) → (2, 1)`, and `(6, 4) → (3, 2)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26596

/-! ### Jump Walks, Heights, Step Counts, Predicates, and Counts -/

/-- An increment walk of length `K` whose steps lie in `{(p : ℤ), -(q : ℤ)}`. -/
@[expose] def JumpWalk (p q K : ℕ) : Type :=
  { x : Fin K → ℤ // ∀ i : Fin K, x i = (p : ℤ) ∨ x i = -(q : ℤ) }
/-- Definitional characterization of `JumpWalk`. -/
theorem JumpWalk_def (p q K : ℕ) :
    JumpWalk p q K = { x : Fin K → ℤ // ∀ i : Fin K, x i = (p : ℤ) ∨ x i = -(q : ℤ) } := rfl
/-- Stepwise extensionality for `JumpWalk`. -/
@[ext] theorem JumpWalk.ext {p q K : ℕ} {w₁ w₂ : JumpWalk p q K} (h : ∀ i, w₁.1 i = w₂.1 i) :
    w₁ = w₂ := Subtype.ext (funext h)
/-- Decidable equality on `JumpWalk p q K`. -/
instance instDecidableEqJumpWalk (p q K : ℕ) : DecidableEq (JumpWalk p q K) :=
  Subtype.instDecidableEq
/-- Unconditional computable `Fintype` instance on `JumpWalk p q K`. -/
instance instFintypeJumpWalk (p q K : ℕ) : Fintype (JumpWalk p q K) :=
  Fintype.ofEquiv
    { x : Fin K → ℤ // x ∈ Fintype.piFinset fun _ : Fin K ↦ ({(p : ℤ), -(q : ℤ)} : Finset ℤ) }
    (Equiv.subtypeEquivRight fun x ↦ by simp [Fintype.mem_piFinset])
/-- Cumulative height `H_j = ∑_{i < j} x_i` of a jump walk `w` after `j` steps. -/
@[expose] def walkHeight {p q K : ℕ} (w : JumpWalk p q K) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.1 < j), w.1 i
/-- Definitional characterization of `walkHeight`. -/
theorem walkHeight_def {p q K : ℕ} (w : JumpWalk p q K) (j : ℕ) :
    walkHeight w j = ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.1 < j), w.1 i := rfl
/-- Initial height `walkHeight w 0` is `0`. -/
@[simp, grind =] theorem walkHeight_zero {p q K : ℕ} (w : JumpWalk p q K) : walkHeight w 0 = 0 := by
  simp [walkHeight_def]
/-- Single-step height recurrence `walkHeight w (j + 1) = walkHeight w j + w.1 ⟨j, hj⟩`. -/
theorem walkHeight_succ {p q K : ℕ} (w : JumpWalk p q K) {j : ℕ} (hj : j < K) :
    walkHeight w (j + 1) = walkHeight w j + w.1 ⟨j, hj⟩ := by
  have hset : Finset.univ.filter (fun i : Fin K ↦ i.1 < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter (fun i : Fin K ↦ i.1 < j)) := by
    ext ⟨i, _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.mk.injEq]; omega
  rw [walkHeight_def, walkHeight_def, hset, Finset.sum_insert (by simp), add_comm]
/-- Terminal height `walkHeight w K` equals the total sum of increments. -/
theorem walkHeight_end {p q K : ℕ} (w : JumpWalk p q K) : walkHeight w K = ∑ i : Fin K, w.1 i := by
  rw [walkHeight_def]; congr 1; ext i; simp
/-- Clamping property: for `K ≤ j`, `walkHeight w j = walkHeight w K`. -/
theorem walkHeight_of_ge {p q K : ℕ} (w : JumpWalk p q K) {j : ℕ} (hj : K ≤ j) :
    walkHeight w j = walkHeight w K := by
  rw [walkHeight_def, walkHeight_end]; congr 1; ext i; simp [lt_of_lt_of_le i.2 hj]
/-- Number of upward `+p` steps in `w`. -/
@[expose] def upSteps {p q K : ℕ} (w : JumpWalk p q K) : ℕ :=
  (Finset.univ.filter (fun i : Fin K ↦ w.1 i = (p : ℤ))).card
/-- Definitional characterization of `upSteps`. -/
theorem upSteps_def {p q K : ℕ} (w : JumpWalk p q K) :
    upSteps w = (Finset.univ.filter (fun i : Fin K ↦ w.1 i = (p : ℤ))).card := rfl
/-- Number of downward `-q` steps in `w`. -/
@[expose] def downSteps {p q K : ℕ} (w : JumpWalk p q K) : ℕ :=
  (Finset.univ.filter (fun i : Fin K ↦ w.1 i = -(q : ℤ))).card
/-- Definitional characterization of `downSteps`. -/
theorem downSteps_def {p q K : ℕ} (w : JumpWalk p q K) :
    downSteps w = (Finset.univ.filter (fun i : Fin K ↦ w.1 i = -(q : ℤ))).card := rfl
private theorem up_down_partition {p q K : ℕ} (hp : 0 < p) (hq : 0 < q) (w : JumpWalk p q K) :
    Disjoint (Finset.univ.filter (fun i : Fin K ↦ w.1 i = (p : ℤ)))
      (Finset.univ.filter (fun i : Fin K ↦ w.1 i = -(q : ℤ))) ∧
    Finset.univ.filter (fun i : Fin K ↦ w.1 i = (p : ℤ)) ∪
      Finset.univ.filter (fun i : Fin K ↦ w.1 i = -(q : ℤ)) = Finset.univ :=
  ⟨Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega, by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ w.2 i⟩⟩
/-- For positive jump magnitudes `p, q`, upward and downward step counts sum to `K`. -/
theorem upSteps_add_downSteps {p q K : ℕ} (hp : 0 < p) (hq : 0 < q) (w : JumpWalk p q K) :
    upSteps w + downSteps w = K := by
  obtain ⟨hdisj, hunion⟩ := up_down_partition hp hq w
  rw [upSteps_def, downSteps_def, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
    Fintype.card_fin]
/-- Terminal height in terms of upward and downward step counts: `p * upSteps - q * downSteps`. -/
theorem walkHeight_end_eq {p q K : ℕ} (hp : 0 < p) (hq : 0 < q) (w : JumpWalk p q K) :
    walkHeight w K = (p : ℤ) * (upSteps w : ℤ) - (q : ℤ) * (downSteps w : ℤ) := by
  obtain ⟨hdisj, hunion⟩ := up_down_partition hp hq w
  rw [walkHeight_end, ← hunion, Finset.sum_union hdisj]
  have hU : ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ w.1 i = (p : ℤ)), w.1 i =
      (p : ℤ) * (upSteps w : ℤ) := by
    rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const, upSteps_def]
    simp [mul_comm]
  have hD : ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ w.1 i = -(q : ℤ)), w.1 i =
      -((q : ℤ) * (downSteps w : ℤ)) := by
    rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
      downSteps_def]; simp [mul_comm]
  rw [hU, hD, sub_eq_add_neg]
/-- Predicate for a walk returning to height `0` at step `K`. -/
@[expose] def IsReturningWalk {p q K : ℕ} (w : JumpWalk p q K) : Prop := walkHeight w K = 0
/-- Definitional characterization of `IsReturningWalk`. -/
theorem IsReturningWalk_def {p q K : ℕ} (w : JumpWalk p q K) :
    IsReturningWalk w = (walkHeight w K = 0) := rfl
/-- Equivalence characterization of `IsReturningWalk`. -/
@[simp, grind =] theorem isReturningWalk_iff {p q K : ℕ} {w : JumpWalk p q K} :
    IsReturningWalk w ↔ walkHeight w K = 0 := Iff.rfl
/-- Computable decidability of `IsReturningWalk`. -/
instance instDecidablePredIsReturningWalk (p q K : ℕ) : DecidablePred (@IsReturningWalk p q K) :=
  fun w ↦ inferInstanceAs (Decidable (walkHeight w K = 0))
/-- Predicate for a weak excursion: returns to `0` at step `K` and stays nonnegative throughout. -/
@[expose] def IsWeakExcursion {p q K : ℕ} (w : JumpWalk p q K) : Prop :=
  walkHeight w K = 0 ∧ ∀ j ≤ K, 0 ≤ walkHeight w j
/-- Definitional characterization of `IsWeakExcursion`. -/
theorem IsWeakExcursion_def {p q K : ℕ} (w : JumpWalk p q K) :
    IsWeakExcursion w = (walkHeight w K = 0 ∧ ∀ j ≤ K, 0 ≤ walkHeight w j) := rfl
/-- Equivalence characterization of `IsWeakExcursion`. -/
@[simp, grind =] theorem isWeakExcursion_iff {p q K : ℕ} {w : JumpWalk p q K} :
    IsWeakExcursion w ↔ walkHeight w K = 0 ∧ ∀ j ≤ K, 0 ≤ walkHeight w j := Iff.rfl
/-- Computable decidability of `IsWeakExcursion`. -/
instance instDecidablePredIsWeakExcursion (p q K : ℕ) : DecidablePred (@IsWeakExcursion p q K) :=
  fun w ↦ decidable_of_iff (walkHeight w K = 0 ∧ ∀ j : Fin (K + 1), 0 ≤ walkHeight w j.1)
    (and_congr_right' ⟨fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩,
      fun h j ↦ h j.1 (Nat.lt_succ_iff.mp j.2)⟩)
/-- Predicate for a strict excursion: nonempty walk returning to `0` and positive on `1 ≤ j < K`. -/
@[expose] def IsStrictExcursion {p q K : ℕ} (w : JumpWalk p q K) : Prop :=
  0 < K ∧ walkHeight w K = 0 ∧ ∀ j, 1 ≤ j → j < K → 0 < walkHeight w j
/-- Definitional characterization of `IsStrictExcursion`. -/
theorem IsStrictExcursion_def {p q K : ℕ} (w : JumpWalk p q K) : IsStrictExcursion w =
    (0 < K ∧ walkHeight w K = 0 ∧ ∀ j, 1 ≤ j → j < K → 0 < walkHeight w j) := rfl
/-- Equivalence characterization of `IsStrictExcursion`. -/
@[simp, grind =] theorem isStrictExcursion_iff {p q K : ℕ} {w : JumpWalk p q K} :
    IsStrictExcursion w ↔ 0 < K ∧ walkHeight w K = 0 ∧ ∀ j, 1 ≤ j → j < K → 0 < walkHeight w j :=
  Iff.rfl
/-- Computable decidability of `IsStrictExcursion`. -/
instance instDecidablePredIsStrictExcursion (p q K : ℕ) :
    DecidablePred (@IsStrictExcursion p q K) := fun w ↦ decidable_of_iff
  (0 < K ∧ walkHeight w K = 0 ∧ ∀ j : Fin K, 1 ≤ j.1 → 0 < walkHeight w j.1)
  (and_congr_right' (and_congr_right'
    ⟨fun h j hj1 hj2 ↦ h ⟨j, hj2⟩ hj1, fun h j hj1 ↦ h j.1 hj1 j.2⟩))
/-- Predicate for a weak meander: stays nonnegative at all steps `0 ≤ j ≤ K`. -/
@[expose] def IsWeakMeander {p q K : ℕ} (w : JumpWalk p q K) : Prop := ∀ j ≤ K, 0 ≤ walkHeight w j
/-- Definitional characterization of `IsWeakMeander`. -/
theorem IsWeakMeander_def {p q K : ℕ} (w : JumpWalk p q K) :
    IsWeakMeander w = (∀ j ≤ K, 0 ≤ walkHeight w j) := rfl
/-- Equivalence characterization of `IsWeakMeander`. -/
@[simp, grind =] theorem isWeakMeander_iff {p q K : ℕ} {w : JumpWalk p q K} :
    IsWeakMeander w ↔ ∀ j ≤ K, 0 ≤ walkHeight w j := Iff.rfl
/-- Computable decidability of `IsWeakMeander`. -/
instance instDecidablePredIsWeakMeander (p q K : ℕ) : DecidablePred (@IsWeakMeander p q K) :=
  fun w ↦ decidable_of_iff (∀ j : Fin (K + 1), 0 ≤ walkHeight w j.1)
    ⟨fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩, fun h j ↦ h j.1 (Nat.lt_succ_iff.mp j.2)⟩
/-- Predicate for a positive meander: stays strictly positive at every step `1 ≤ j ≤ K`. -/
@[expose] def IsPosMeander {p q K : ℕ} (w : JumpWalk p q K) : Prop :=
  ∀ j, 1 ≤ j → j ≤ K → 0 < walkHeight w j
/-- Definitional characterization of `IsPosMeander`. -/
theorem IsPosMeander_def {p q K : ℕ} (w : JumpWalk p q K) :
    IsPosMeander w = (∀ j, 1 ≤ j → j ≤ K → 0 < walkHeight w j) := rfl
/-- Equivalence characterization of `IsPosMeander`. -/
@[simp, grind =] theorem isPosMeander_iff {p q K : ℕ} {w : JumpWalk p q K} :
    IsPosMeander w ↔ ∀ j, 1 ≤ j → j ≤ K → 0 < walkHeight w j := Iff.rfl
/-- Computable decidability of `IsPosMeander`. -/
instance instDecidablePredIsPosMeander (p q K : ℕ) : DecidablePred (@IsPosMeander p q K) :=
  fun w ↦ decidable_of_iff (∀ j : Fin (K + 1), 1 ≤ j.1 → 0 < walkHeight w j.1)
    ⟨fun h j hj1 hj2 ↦ h ⟨j, Nat.lt_succ_of_le hj2⟩ hj1,
      fun h j hj1 ↦ h j.1 hj1 (Nat.lt_succ_iff.mp j.2)⟩
/-- Predicate for an initial-minimum walk: reaches its strict global minimum first at step `K`. -/
@[expose] def IsInitialMinWalk {p q K : ℕ} (w : JumpWalk p q K) : Prop :=
  ∀ j < K, walkHeight w K < walkHeight w j
/-- Definitional characterization of `IsInitialMinWalk`. -/
theorem IsInitialMinWalk_def {p q K : ℕ} (w : JumpWalk p q K) :
    IsInitialMinWalk w = (∀ j < K, walkHeight w K < walkHeight w j) := rfl
/-- Equivalence characterization of `IsInitialMinWalk`. -/
@[simp, grind =] theorem isInitialMinWalk_iff {p q K : ℕ} {w : JumpWalk p q K} :
    IsInitialMinWalk w ↔ ∀ j < K, walkHeight w K < walkHeight w j := Iff.rfl
/-- Computable decidability of `IsInitialMinWalk`. -/
instance instDecidablePredIsInitialMinWalk (p q K : ℕ) : DecidablePred (@IsInitialMinWalk p q K) :=
  fun w ↦ decidable_of_iff (∀ j : Fin K, walkHeight w K < walkHeight w j.1)
    ⟨fun h j hj ↦ h ⟨j, hj⟩, fun h j ↦ h j.1 j.2⟩
/-- Number of unrestricted `+p`/`-q` walks of length `K` ending at height `r`. -/
@[expose] def unrestrictedWalkCount (p q K : ℕ) (r : ℤ) : ℕ :=
  Fintype.card { w : JumpWalk p q K // walkHeight w K = r }
/-- Definitional characterization of `unrestrictedWalkCount`. -/
theorem unrestrictedWalkCount_def (p q K : ℕ) (r : ℤ) :
    unrestrictedWalkCount p q K r = Fintype.card { w : JumpWalk p q K // walkHeight w K = r } := rfl
/-- Number of weak excursions `E_n^{(p, q)}` of size `n` (length `(p + q) * n`). -/
@[expose] def weakExcursionCount (p q n : ℕ) : ℕ :=
  Fintype.card { w : JumpWalk p q ((p + q) * n) // IsWeakExcursion w }
/-- Definitional characterization of `weakExcursionCount`. -/
theorem weakExcursionCount_def (p q n : ℕ) : weakExcursionCount p q n =
    Fintype.card { w : JumpWalk p q ((p + q) * n) // IsWeakExcursion w } := rfl
/-- Number of strict excursions `T_n^{(p, q)}` of size `n` (length `(p + q) * n`). -/
@[expose] def strictExcursionCount (p q n : ℕ) : ℕ :=
  Fintype.card { w : JumpWalk p q ((p + q) * n) // IsStrictExcursion w }
/-- Definitional characterization of `strictExcursionCount`. -/
theorem strictExcursionCount_def (p q n : ℕ) : strictExcursionCount p q n =
    Fintype.card { w : JumpWalk p q ((p + q) * n) // IsStrictExcursion w } := rfl
/-- Number of positive meanders of length `K` ending at height `r`. -/
@[expose] def posMeanderCount (p q K : ℕ) (r : ℤ) : ℕ :=
  Fintype.card { w : JumpWalk p q K // IsPosMeander w ∧ walkHeight w K = r }
/-- Definitional characterization of `posMeanderCount`. -/
theorem posMeanderCount_def (p q K : ℕ) (r : ℤ) : posMeanderCount p q K r =
    Fintype.card { w : JumpWalk p q K // IsPosMeander w ∧ walkHeight w K = r } := rfl
/-- Number of weak meanders of length `K` ending at height `r`. -/
@[expose] def weakMeanderCount (p q K : ℕ) (r : ℤ) : ℕ :=
  Fintype.card { w : JumpWalk p q K // IsWeakMeander w ∧ walkHeight w K = r }
/-- Definitional characterization of `weakMeanderCount`. -/
theorem weakMeanderCount_def (p q K : ℕ) (r : ℤ) : weakMeanderCount p q K r =
    Fintype.card { w : JumpWalk p q K // IsWeakMeander w ∧ walkHeight w K = r } := rfl
/-- Number of initial-minimum walks of length `K` ending at height `r`. -/
@[expose] def initialMinWalkCount (p q K : ℕ) (r : ℤ) : ℕ :=
  Fintype.card { w : JumpWalk p q K // IsInitialMinWalk w ∧ walkHeight w K = r }
/-- Definitional characterization of `initialMinWalkCount`. -/
theorem initialMinWalkCount_def (p q K : ℕ) (r : ℤ) : initialMinWalkCount p q K r =
    Fintype.card { w : JumpWalk p q K // IsInitialMinWalk w ∧ walkHeight w K = r } := rfl
/-- Number `N_{K, s}` of walks of length `K ≥ 1` from height `p` staying positive before `K` and
landing at `-s` at step `K`. -/
@[expose] def firstEntryCount (p q K s : ℕ) : ℕ := Fintype.card { w : JumpWalk p q K //
  0 < K ∧ (∀ j < K, 0 < (p : ℤ) + walkHeight w j) ∧ (p : ℤ) + walkHeight w K = -(s : ℤ) }
/-- Definitional characterization of `firstEntryCount`. -/
theorem firstEntryCount_def (p q K s : ℕ) :
    firstEntryCount p q K s = Fintype.card { w : JumpWalk p q K //
      0 < K ∧ (∀ j < K, 0 < (p : ℤ) + walkHeight w j) ∧ (p : ℤ) + walkHeight w K = -(s : ℤ) } :=
  rfl

private def emptyWalk (p q : ℕ) : JumpWalk p q 0 := ⟨Fin.elim0, fun i ↦ i.elim0⟩
private instance instUniqueJumpWalkZero (p q : ℕ) : Unique (JumpWalk p q 0) :=
  ⟨⟨emptyWalk p q⟩, fun _ ↦ JumpWalk.ext fun i ↦ i.elim0⟩
/-- The unique empty walk of size `0` is a weak excursion, so `weakExcursionCount p q 0 = 1`. -/
@[simp, grind =] theorem weakExcursionCount_zero (p q : ℕ) : weakExcursionCount p q 0 = 1 := by
  rw [weakExcursionCount_def, Nat.mul_zero]; exact Fintype.card_eq_one_iff.mpr
    ⟨⟨emptyWalk p q, by simp⟩, fun ⟨w, _⟩ ↦ Subtype.ext (Subsingleton.elim w _)⟩
/-- No walk of size `0` is a strict excursion, so `strictExcursionCount p q 0 = 0`. -/
@[simp, grind =] theorem strictExcursionCount_zero (p q : ℕ) : strictExcursionCount p q 0 = 0 := by
  rw [strictExcursionCount_def, Nat.mul_zero, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨_, hw⟩ ↦ by simp at hw⟩
/-- Empty initial-minimum walk count at height `0` equals `1`. -/
@[simp, grind =] theorem initialMinWalkCount_zero_zero (p q : ℕ) :
    initialMinWalkCount p q 0 0 = 1 := by
  rw [initialMinWalkCount_def]; exact Fintype.card_eq_one_iff.mpr
    ⟨⟨emptyWalk p q, by simp⟩, fun ⟨w, _⟩ ↦ Subtype.ext (Subsingleton.elim w _)⟩
/-- A nonempty initial-minimum walk must end strictly below `0`. -/
theorem initialMinWalkCount_eq_zero_of_pos_of_nonneg {p q K : ℕ} {r : ℤ} (hK : 0 < K)
    (hr : 0 ≤ r) : initialMinWalkCount p q K r = 0 := by
  rw [initialMinWalkCount_def, Fintype.card_eq_zero_iff]; exact ⟨fun ⟨w, hw, hwr⟩ ↦ by
    have h0 := isInitialMinWalk_iff.mp hw 0 hK; rw [walkHeight_zero, hwr] at h0; omega⟩
/-- Empty positive meander count at height `0` equals `1`. -/
@[simp, grind =] theorem posMeanderCount_zero_zero (p q : ℕ) : posMeanderCount p q 0 0 = 1 := by
  rw [posMeanderCount_def]; exact Fintype.card_eq_one_iff.mpr
    ⟨⟨emptyWalk p q, by simp; omega⟩, fun ⟨w, _⟩ ↦ Subtype.ext (Subsingleton.elim w _)⟩
/-- A nonempty positive meander must end strictly above `0`. -/
theorem posMeanderCount_eq_zero_of_pos_of_nonpos {p q K : ℕ} {r : ℤ} (hK : 0 < K)
    (hr : r ≤ 0) : posMeanderCount p q K r = 0 := by
  rw [posMeanderCount_def, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨w, hw, hwr⟩ ↦ by have hK' := isPosMeander_iff.mp hw K hK le_rfl; omega⟩

/-! ### Step Conservation, Normalization, Reversal Symmetry, and Staircase Paths -/

private def jumpWalkEquivUpSet {p q K : ℕ} (hp : 0 < p) (hq : 0 < q) :
    JumpWalk p q K ≃ Finset (Fin K) where
  toFun w := Finset.univ.filter (fun i : Fin K ↦ w.1 i = (p : ℤ))
  invFun S := ⟨fun i ↦ if i ∈ S then (p : ℤ) else -(q : ℤ),
    fun i ↦ by dsimp only; split_ifs <;> simp⟩
  left_inv w := JumpWalk.ext fun i ↦ by
    change (if i ∈ Finset.univ.filter (fun i : Fin K ↦ w.1 i = (p : ℤ)) then (p : ℤ)
      else -(q : ℤ)) = w.1 i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases w.2 i with h | h <;> [simp [h]; (rw [h]; split_ifs <;> omega)]
  right_inv S := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hi <;> [simp [hi]; exact ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h hi⟩]

@[simp] private theorem jumpWalkEquivUpSet_apply {p q K : ℕ} (hp : 0 < p) (hq : 0 < q)
    (w : JumpWalk p q K) :
    jumpWalkEquivUpSet hp hq w = Finset.univ.filter (fun i : Fin K ↦ w.1 i = (p : ℤ)) := rfl

private theorem card_jumpWalk_upSteps_eq_choose {p q K u : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Fintype.card { w : JumpWalk p q K // upSteps w = u } = K.choose u := by
  have heq : { w : JumpWalk p q K // upSteps w = u } ≃
      { S : Finset (Fin K) // S ∈ (Finset.univ : Finset (Fin K)).powersetCard u } :=
    (jumpWalkEquivUpSet hp hq).subtypeEquiv fun w ↦ by simp [upSteps_def, Finset.mem_powersetCard]
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Binomial enumeration of unrestricted walks: if `u + d = K` and `p * u - q * d = r`, then
`unrestrictedWalkCount p q K r = K.choose u`. -/
theorem unrestrictedWalkCount_eq_choose {p q K u d : ℕ} {r : ℤ} (hp : 0 < p) (hq : 0 < q)
    (hK : u + d = K) (hr : (p : ℤ) * (u : ℤ) - (q : ℤ) * (d : ℤ) = r) :
    unrestrictedWalkCount p q K r = K.choose u := by
  rw [unrestrictedWalkCount_def, ← card_jumpWalk_upSteps_eq_choose hp hq]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun w ↦ ?_)
  have hsumZ : (upSteps w : ℤ) + (downSteps w : ℤ) = (u : ℤ) + (d : ℤ) := by
    exact_mod_cast (upSteps_add_downSteps hp hq w).trans hK.symm
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  rw [walkHeight_end_eq hp hq w]
  refine ⟨fun h ↦ by exact_mod_cast (by nlinarith : (upSteps w : ℤ) = (u : ℤ)), fun h ↦ ?_⟩
  have huZ : (upSteps w : ℤ) = (u : ℤ) := by exact_mod_cast h
  nlinarith

/-- Downward-step binomial form `unrestrictedWalkCount p q K r = K.choose d`. -/
theorem unrestrictedWalkCount_eq_choose_down {p q K u d : ℕ} {r : ℤ} (hp : 0 < p) (hq : 0 < q)
    (hK : u + d = K) (hr : (p : ℤ) * (u : ℤ) - (q : ℤ) * (d : ℤ) = r) :
    unrestrictedWalkCount p q K r = K.choose d := by
  rw [unrestrictedWalkCount_eq_choose hp hq hK hr]
  have hd : d = K - u := by omega
  subst hd; exact (Nat.choose_symm (by omega)).symm

/-- If no nonnegative step counts `u, d` satisfy `u + d = K` and `p * u - q * d = r`, then
`unrestrictedWalkCount p q K r = 0`. -/
theorem unrestrictedWalkCount_eq_zero_of_not_exists {p q K : ℕ} {r : ℤ} (hp : 0 < p) (hq : 0 < q)
    (h : ¬ ∃ u d : ℕ, u + d = K ∧ (p : ℤ) * (u : ℤ) - (q : ℤ) * (d : ℤ) = r) :
    unrestrictedWalkCount p q K r = 0 := by
  rw [unrestrictedWalkCount_def, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨w, hw⟩ ↦ h ⟨upSteps w, downSteps w, upSteps_add_downSteps hp hq w,
    (walkHeight_end_eq hp hq w).symm.trans hw⟩⟩

/-- For coprime positive jumps `p, q`, any returning walk of length `K` satisfies `p + q ∣ K`. -/
theorem dvd_length_of_isReturningWalk {p q K : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) {w : JumpWalk p q K} (hw : IsReturningWalk w) : p + q ∣ K := by
  have hend := walkHeight_end_eq hp hq w; rw [isReturningWalk_iff.mp hw] at hend
  have hmul : p * upSteps w = q * downSteps w := by omega
  obtain ⟨n, hn⟩ := hpq.symm.dvd_of_dvd_mul_left ⟨downSteps w, hmul⟩
  have hdn : downSteps w = p * n := Nat.eq_of_mul_eq_mul_left hq (by rw [← hmul, hn]; ring)
  exact ⟨n, by have hsum := upSteps_add_downSteps hp hq w; rw [hn, hdn] at hsum; linarith⟩

/-- A walk of length `(p + q) * n` with `0 < p` and `0 < q` returns to `0` if and only if it has
`q * n` upward steps and `p * n` downward steps. -/
theorem isReturningWalk_iff_stepCounts {p q n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (w : JumpWalk p q ((p + q) * n)) :
    IsReturningWalk w ↔ upSteps w = q * n ∧ downSteps w = p * n := by
  have hsum := upSteps_add_downSteps hp hq w
  rw [isReturningWalk_iff, walkHeight_end_eq hp hq w]
  refine ⟨fun h ↦ ?_, fun ⟨hu, hd⟩ ↦ by rw [hu, hd]; push_cast; ring⟩
  have h1 : p * upSteps w = q * downSteps w := by omega
  have hu : (p + q) * upSteps w = (p + q) * (q * n) := by
    calc (p + q) * upSteps w = p * upSteps w + q * upSteps w := Nat.add_mul _ _ _
      _ = q * (downSteps w + upSteps w) := by rw [h1, Nat.mul_add]
      _ = (p + q) * (q * n) := by rw [add_comm, hsum]; ring
  have hu' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p + q) hu
  exact ⟨hu', by linarith⟩

/-- The number of returning walks of size `n` equals `((p + q) * n).choose (q * n)`. -/
theorem card_returningWalk_eq_choose {p q n : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Fintype.card { w : JumpWalk p q ((p + q) * n) // IsReturningWalk w } =
      ((p + q) * n).choose (q * n) :=
  unrestrictedWalkCount_eq_choose hp hq (d := p * n) (by ring) (by push_cast; ring)

/-- Normalized upward jump `p₀ / gcd p₀ q₀` is positive when `0 < p₀`. -/
theorem div_gcd_left_pos {p₀ q₀ : ℕ} (hp₀ : 0 < p₀) : 0 < p₀ / Nat.gcd p₀ q₀ :=
  Nat.div_pos (Nat.le_of_dvd hp₀ (Nat.gcd_dvd_left p₀ q₀)) (Nat.gcd_pos_of_pos_left q₀ hp₀)
/-- Normalized downward jump `q₀ / gcd p₀ q₀` is positive when `0 < q₀`. -/
theorem div_gcd_right_pos {p₀ q₀ : ℕ} (hq₀ : 0 < q₀) : 0 < q₀ / Nat.gcd p₀ q₀ :=
  Nat.div_pos (Nat.le_of_dvd hq₀ (Nat.gcd_dvd_right p₀ q₀)) (Nat.gcd_pos_of_pos_right p₀ hq₀)
/-- Normalized jumps `p₀ / gcd p₀ q₀` and `q₀ / gcd p₀ q₀` are coprime when `0 < p₀`. -/
theorem coprime_div_gcd {p₀ q₀ : ℕ} (hp₀ : 0 < p₀) :
    Nat.Coprime (p₀ / Nat.gcd p₀ q₀) (q₀ / Nat.gcd p₀ q₀) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left q₀ hp₀)

/-- Normalization equivalence scaling jump magnitudes `p₀, q₀` down by `gcd p₀ q₀`. -/
def normalizeWalkEquiv {p₀ q₀ : ℕ} (hp₀ : 0 < p₀) (hq₀ : 0 < q₀) (K : ℕ) :
    JumpWalk p₀ q₀ K ≃ JumpWalk (p₀ / Nat.gcd p₀ q₀) (q₀ / Nat.gcd p₀ q₀) K where
  toFun w := ⟨fun i ↦ if w.1 i = (p₀ : ℤ) then ((p₀ / Nat.gcd p₀ q₀ : ℕ) : ℤ)
      else -((q₀ / Nat.gcd p₀ q₀ : ℕ) : ℤ), fun _ ↦ by dsimp only; split_ifs <;> simp⟩
  invFun w := ⟨fun i ↦ if w.1 i = ((p₀ / Nat.gcd p₀ q₀ : ℕ) : ℤ) then (p₀ : ℤ) else -(q₀ : ℤ),
    fun _ ↦ by dsimp only; split_ifs <;> simp⟩
  left_inv w := JumpWalk.ext fun i ↦ by
    have hp := div_gcd_left_pos (q₀ := q₀) hp₀; have hq := div_gcd_right_pos (p₀ := p₀) hq₀
    change (if (if w.1 i = (p₀ : ℤ) then ((p₀ / Nat.gcd p₀ q₀ : ℕ) : ℤ)
      else -((q₀ / Nat.gcd p₀ q₀ : ℕ) : ℤ)) = ((p₀ / Nat.gcd p₀ q₀ : ℕ) : ℤ)
      then (p₀ : ℤ) else -(q₀ : ℤ)) = w.1 i
    rcases w.2 i with h | h <;> rw [h] <;> split_ifs <;> omega
  right_inv w := JumpWalk.ext fun i ↦ by
    have hp := div_gcd_left_pos (q₀ := q₀) hp₀; have hq := div_gcd_right_pos (p₀ := p₀) hq₀
    change (if (if w.1 i = ((p₀ / Nat.gcd p₀ q₀ : ℕ) : ℤ) then (p₀ : ℤ) else -(q₀ : ℤ)) = (p₀ : ℤ)
      then ((p₀ / Nat.gcd p₀ q₀ : ℕ) : ℤ) else -((q₀ / Nat.gcd p₀ q₀ : ℕ) : ℤ)) = w.1 i
    rcases w.2 i with h | h <;> rw [h] <;> split_ifs <;> omega

/-- Normalization scales every cumulative height by `g = Nat.gcd p₀ q₀`. -/
theorem walkHeight_eq_gcd_mul_normalizeWalkEquiv {p₀ q₀ K : ℕ} (hp₀ : 0 < p₀) (hq₀ : 0 < q₀)
    (w : JumpWalk p₀ q₀ K) (j : ℕ) :
    walkHeight w j = (Nat.gcd p₀ q₀ : ℤ) * walkHeight (normalizeWalkEquiv hp₀ hq₀ K w) j := by
  rw [walkHeight_def, walkHeight_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change w.1 i = (Nat.gcd p₀ q₀ : ℤ) * (if w.1 i = (p₀ : ℤ) then ((p₀ / Nat.gcd p₀ q₀ : ℕ) : ℤ)
    else -((q₀ / Nat.gcd p₀ q₀ : ℕ) : ℤ))
  split_ifs with h
  · rw [h]; exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left p₀ q₀)).symm
  · rcases w.2 i with hp | hq <;> [exact absurd hp h; rw [hq, mul_neg]]
    exact congrArg Neg.neg (by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right p₀ q₀)).symm)

/-- Normalization preserves `IsReturningWalk`. -/
theorem isReturningWalk_normalizeWalkEquiv {p₀ q₀ K : ℕ} (hp₀ : 0 < p₀) (hq₀ : 0 < q₀)
    (w : JumpWalk p₀ q₀ K) :
    IsReturningWalk (normalizeWalkEquiv hp₀ hq₀ K w) ↔ IsReturningWalk w := by
  have hg : (Nat.gcd p₀ q₀ : ℤ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left q₀ hp₀).ne'
  rw [isReturningWalk_iff, isReturningWalk_iff, walkHeight_eq_gcd_mul_normalizeWalkEquiv hp₀ hq₀,
    mul_eq_zero, or_iff_right hg]
/-- Normalization preserves `IsWeakExcursion`. -/
theorem isWeakExcursion_normalizeWalkEquiv {p₀ q₀ K : ℕ} (hp₀ : 0 < p₀) (hq₀ : 0 < q₀)
    (w : JumpWalk p₀ q₀ K) :
    IsWeakExcursion (normalizeWalkEquiv hp₀ hq₀ K w) ↔ IsWeakExcursion w := by
  have hg : (0 : ℤ) < (Nat.gcd p₀ q₀ : ℤ) := by exact_mod_cast Nat.gcd_pos_of_pos_left q₀ hp₀
  simp only [isWeakExcursion_iff, walkHeight_eq_gcd_mul_normalizeWalkEquiv hp₀ hq₀ w,
    mul_eq_zero, hg.ne', false_or, mul_nonneg_iff_of_pos_left hg]
/-- Normalization preserves `IsStrictExcursion`. -/
theorem isStrictExcursion_normalizeWalkEquiv {p₀ q₀ K : ℕ} (hp₀ : 0 < p₀) (hq₀ : 0 < q₀)
    (w : JumpWalk p₀ q₀ K) :
    IsStrictExcursion (normalizeWalkEquiv hp₀ hq₀ K w) ↔ IsStrictExcursion w := by
  have hg : (0 : ℤ) < (Nat.gcd p₀ q₀ : ℤ) := by exact_mod_cast Nat.gcd_pos_of_pos_left q₀ hp₀
  simp only [isStrictExcursion_iff, walkHeight_eq_gcd_mul_normalizeWalkEquiv hp₀ hq₀ w,
    mul_eq_zero, hg.ne', false_or, mul_pos_iff_of_pos_left hg]

/-- Weak excursion count for `(p₀, q₀)` at length `(p + q) * n` equals `weakExcursionCount p q n`.
-/
theorem card_weakExcursion_eq_normalized {p₀ q₀ : ℕ} (hp₀ : 0 < p₀) (hq₀ : 0 < q₀) (n : ℕ) :
    let g := Nat.gcd p₀ q₀; let p := p₀ / g; let q := q₀ / g
    Fintype.card { w : JumpWalk p₀ q₀ ((p + q) * n) // IsWeakExcursion w } =
      weakExcursionCount p q n := by
  intro g p q; rw [weakExcursionCount_def]
  exact Fintype.card_congr ((normalizeWalkEquiv hp₀ hq₀ ((p + q) * n)).subtypeEquiv fun w ↦
    (isWeakExcursion_normalizeWalkEquiv hp₀ hq₀ w).symm)
/-- Strict excursion count for `(p₀, q₀)` at length `(p + q) * n` equals
`strictExcursionCount p q n`. -/
theorem card_strictExcursion_eq_normalized {p₀ q₀ : ℕ} (hp₀ : 0 < p₀) (hq₀ : 0 < q₀) (n : ℕ) :
    let g := Nat.gcd p₀ q₀; let p := p₀ / g; let q := q₀ / g
    Fintype.card { w : JumpWalk p₀ q₀ ((p + q) * n) // IsStrictExcursion w } =
      strictExcursionCount p q n := by
  intro g p q; rw [strictExcursionCount_def]
  exact Fintype.card_congr ((normalizeWalkEquiv hp₀ hq₀ ((p + q) * n)).subtypeEquiv fun w ↦
    (isStrictExcursion_normalizeWalkEquiv hp₀ hq₀ w).symm)

/-- Normalization of weak excursions from jumps `(+6, -2)` to `(+3, -1)`. -/
theorem card_weakExcursion_6_2_eq (n : ℕ) :
    Fintype.card { w : JumpWalk 6 2 (4 * n) // IsWeakExcursion w } = weakExcursionCount 3 1 n :=
  card_weakExcursion_eq_normalized (by decide) (by decide) n
/-- Normalization of strict excursions from jumps `(+6, -2)` to `(+3, -1)`. -/
theorem card_strictExcursion_6_2_eq (n : ℕ) :
    Fintype.card { w : JumpWalk 6 2 (4 * n) // IsStrictExcursion w } = strictExcursionCount 3 1 n :=
  card_strictExcursion_eq_normalized (by decide) (by decide) n
/-- Normalization of weak excursions from jumps `(+6, -3)` to `(+2, -1)`. -/
theorem card_weakExcursion_6_3_eq (n : ℕ) :
    Fintype.card { w : JumpWalk 6 3 (3 * n) // IsWeakExcursion w } = weakExcursionCount 2 1 n :=
  card_weakExcursion_eq_normalized (by decide) (by decide) n
/-- Normalization of strict excursions from jumps `(+6, -3)` to `(+2, -1)`. -/
theorem card_strictExcursion_6_3_eq (n : ℕ) :
    Fintype.card { w : JumpWalk 6 3 (3 * n) // IsStrictExcursion w } = strictExcursionCount 2 1 n :=
  card_strictExcursion_eq_normalized (by decide) (by decide) n
/-- Normalization of weak excursions from jumps `(+6, -4)` to `(+3, -2)`. -/
theorem card_weakExcursion_6_4_eq (n : ℕ) :
    Fintype.card { w : JumpWalk 6 4 (5 * n) // IsWeakExcursion w } = weakExcursionCount 3 2 n :=
  card_weakExcursion_eq_normalized (by decide) (by decide) n
/-- Normalization of strict excursions from jumps `(+6, -4)` to `(+3, -2)`. -/
theorem card_strictExcursion_6_4_eq (n : ℕ) :
    Fintype.card { w : JumpWalk 6 4 (5 * n) // IsStrictExcursion w } = strictExcursionCount 3 2 n :=
  card_strictExcursion_eq_normalized (by decide) (by decide) n

private def castWalkLen {p q K₁ K₂ : ℕ} (h : K₁ = K₂) : JumpWalk p q K₁ ≃ JumpWalk p q K₂ where
  toFun w := ⟨fun i ↦ w.1 (i.cast h.symm), fun i ↦ w.2 (i.cast h.symm)⟩
  invFun w := ⟨fun i ↦ w.1 (i.cast h), fun i ↦ w.2 (i.cast h)⟩
  left_inv _ := JumpWalk.ext fun _ ↦ rfl
  right_inv _ := JumpWalk.ext fun _ ↦ rfl
private theorem walkHeight_castWalkLen {p q K₁ K₂ : ℕ} (h : K₁ = K₂) (w : JumpWalk p q K₁)
    (j : ℕ) : walkHeight (castWalkLen h w) j = walkHeight w j := by subst h; rfl

/-- Reversal-negation involution sending a `+p`/`-q` walk `w` to the `+q`/`-p` walk with steps
`-w.1 (Fin.rev i)`. -/
def reverseWalkEquiv (p q K : ℕ) : JumpWalk p q K ≃ JumpWalk q p K where
  toFun w := ⟨fun i ↦ -w.1 (Fin.rev i),
    fun i ↦ by rcases w.2 (Fin.rev i) with h | h <;> [right; left] <;> simp [h]⟩
  invFun w := ⟨fun i ↦ -w.1 (Fin.rev i),
    fun i ↦ by rcases w.2 (Fin.rev i) with h | h <;> [right; left] <;> simp [h]⟩
  left_inv w := JumpWalk.ext fun i ↦ by simp
  right_inv w := JumpWalk.ext fun i ↦ by simp

/-- Height formula for `reverseWalkEquiv`: for `j ≤ K`,
`walkHeight (reverseWalkEquiv p q K w) j = walkHeight w (K - j) - walkHeight w K`. -/
theorem walkHeight_reverseWalkEquiv (p q K : ℕ) (w : JumpWalk p q K) {j : ℕ} (hj : j ≤ K) :
    walkHeight (reverseWalkEquiv p q K w) j = walkHeight w (K - j) - walkHeight w K := by
  have hrev : ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.1 < j), (-w.1 (Fin.rev i)) =
      -∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ K - j ≤ k.1), w.1 k := by
    rw [Finset.sum_neg_distrib]; congr 1
    refine Finset.sum_bij (fun i _ ↦ Fin.rev i) ?_ (fun _ _ _ _ h ↦ Fin.rev_injective h) ?_
      fun _ _ ↦ rfl
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hi ⊢
      omega
    · intro k hk; refine ⟨Fin.rev k, ?_, Fin.rev_rev k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hk ⊢
      have := k.2; omega
  rw [walkHeight_def, show (reverseWalkEquiv p q K w).1 = fun i ↦ -w.1 (Fin.rev i) from rfl, hrev]
  have hpart : (Finset.univ : Finset (Fin K)) =
      Finset.univ.filter (fun k : Fin K ↦ k.1 < K - j) ∪
      Finset.univ.filter (fun k : Fin K ↦ K - j ≤ k.1) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
    exact ⟨fun _ ↦ lt_or_ge k.1 (K - j), fun _ ↦ trivial⟩
  have hdisj : Disjoint (Finset.univ.filter (fun k : Fin K ↦ k.1 < K - j))
      (Finset.univ.filter (fun k : Fin K ↦ K - j ≤ k.1)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h2 h1
  have htot := walkHeight_end w
  rw [hpart, Finset.sum_union hdisj, ← walkHeight_def] at htot; linarith

/-- For a returning walk `w`, `reverseWalkEquiv` reverses the height profile:
`walkHeight (reverseWalkEquiv p q K w) j = walkHeight w (K - j)` for `j ≤ K`. -/
theorem walkHeight_reverseWalkEquiv_of_isReturningWalk {p q K : ℕ} {w : JumpWalk p q K}
    (hw : IsReturningWalk w) {j : ℕ} (hj : j ≤ K) :
    walkHeight (reverseWalkEquiv p q K w) j = walkHeight w (K - j) := by
  rw [walkHeight_reverseWalkEquiv p q K w hj, isReturningWalk_iff.mp hw, sub_zero]

private theorem isWeakExcursion_reverseWalkEquiv {p q K : ℕ} (w : JumpWalk p q K) :
    IsWeakExcursion (reverseWalkEquiv p q K w) ↔ IsWeakExcursion w := by
  rw [isWeakExcursion_iff, isWeakExcursion_iff, walkHeight_reverseWalkEquiv p q K w le_rfl,
    Nat.sub_self, walkHeight_zero, zero_sub, neg_eq_zero]
  refine and_congr_right fun h0 ↦ ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · have h1 := h (K - j) (Nat.sub_le K j)
    rwa [walkHeight_reverseWalkEquiv_of_isReturningWalk h0 (Nat.sub_le K j),
      Nat.sub_sub_self hj] at h1
  · rw [walkHeight_reverseWalkEquiv_of_isReturningWalk h0 hj]; exact h (K - j) (Nat.sub_le K j)

private theorem isStrictExcursion_reverseWalkEquiv {p q K : ℕ} (w : JumpWalk p q K) :
    IsStrictExcursion (reverseWalkEquiv p q K w) ↔ IsStrictExcursion w := by
  rw [isStrictExcursion_iff, isStrictExcursion_iff, walkHeight_reverseWalkEquiv p q K w le_rfl,
    Nat.sub_self, walkHeight_zero, zero_sub, neg_eq_zero]
  refine and_congr_right fun _ ↦ and_congr_right fun h0 ↦
    ⟨fun h j hj1 hj2 ↦ ?_, fun h j hj1 hj2 ↦ ?_⟩
  · have h1 := h (K - j) (by omega) (by omega)
    rwa [walkHeight_reverseWalkEquiv_of_isReturningWalk h0 (Nat.sub_le K j),
      Nat.sub_sub_self (le_of_lt hj2)] at h1
  · rw [walkHeight_reverseWalkEquiv_of_isReturningWalk h0 (le_of_lt hj2)]
    exact h (K - j) (by omega) (by omega)

/-- Reversal-negation symmetry of weak excursion counts:
`weakExcursionCount p q n = weakExcursionCount q p n`. -/
theorem weakExcursionCount_comm (p q n : ℕ) :
    weakExcursionCount p q n = weakExcursionCount q p n := by
  rw [weakExcursionCount_def, weakExcursionCount_def]
  have hlen : (p + q) * n = (q + p) * n := by rw [add_comm]
  refine Fintype.card_congr (((reverseWalkEquiv p q ((p + q) * n)).trans
    (castWalkLen hlen)).subtypeEquiv fun w ↦ ?_)
  rw [Equiv.trans_apply, ← isWeakExcursion_reverseWalkEquiv w]
  simp [isWeakExcursion_iff, walkHeight_castWalkLen, ← hlen]

/-- Reversal-negation symmetry of strict excursion counts:
`strictExcursionCount p q n = strictExcursionCount q p n`. -/
theorem strictExcursionCount_comm (p q n : ℕ) :
    strictExcursionCount p q n = strictExcursionCount q p n := by
  rw [strictExcursionCount_def, strictExcursionCount_def]
  have hlen : (p + q) * n = (q + p) * n := by rw [add_comm]
  refine Fintype.card_congr (((reverseWalkEquiv p q ((p + q) * n)).trans
    (castWalkLen hlen)).subtypeEquiv fun w ↦ ?_)
  rw [Equiv.trans_apply, ← isStrictExcursion_reverseWalkEquiv w]
  simp [isStrictExcursion_iff, walkHeight_castWalkLen, ← hlen]

private def walkStaircaseVertex {p q K : ℕ} (w : JumpWalk p q K) (t : Fin (K + 1)) : Fin 2 → ℤ :=
  ![((Finset.univ.filter (fun i : Fin K ↦ i.1 < t.1 ∧ w.1 i = (p : ℤ))).card : ℤ),
    ((Finset.univ.filter (fun i : Fin K ↦ i.1 < t.1 ∧ w.1 i = -(q : ℤ))).card : ℤ)]

private theorem card_prefix_filter_succ {K : ℕ} (P : Fin K → Prop) [DecidablePred P] (i : Fin K) :
    (Finset.univ.filter (fun k : Fin K ↦ k.1 < i.1 + 1 ∧ P k)).card =
      (Finset.univ.filter (fun k : Fin K ↦ k.1 < i.1 ∧ P k)).card + if P i then 1 else 0 := by
  split_ifs with hPi
  · have hset : Finset.univ.filter (fun k : Fin K ↦ k.1 < i.1 + 1 ∧ P k) =
        insert i (Finset.univ.filter (fun k : Fin K ↦ k.1 < i.1 ∧ P k)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun ⟨hlt, hPk⟩ ↦ (eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt)).imp Fin.ext
        (fun h ↦ ⟨h, hPk⟩), fun h ↦ h.elim (fun hk ↦ ⟨hk ▸ Nat.lt_succ_self _, hk ▸ hPi⟩)
          fun ⟨hlt, hPk⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hPk⟩⟩
    rw [hset, Finset.card_insert_of_notMem (by simp)]
  · have hset : Finset.univ.filter (fun k : Fin K ↦ k.1 < i.1 + 1 ∧ P k) =
        Finset.univ.filter (fun k : Fin K ↦ k.1 < i.1 ∧ P k) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hlt, hPk⟩ ↦ ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt)
        (fun heq ↦ hPi (Fin.ext heq ▸ hPk)), hPk⟩,
        fun ⟨hlt, hPk⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hPk⟩⟩
    rw [hset, add_zero]

private theorem walkStaircaseVertex_step {p q K : ℕ} (hp : 0 < p) (hq : 0 < q)
    (w : JumpWalk p q K) (i : Fin K) :
    walkStaircaseVertex w i.succ - walkStaircaseVertex w i.castSucc =
      if w.1 i = (p : ℤ) then ![1, 0] else ![0, 1] := by
  ext a; fin_cases a
  · dsimp [walkStaircaseVertex]
    rw [card_prefix_filter_succ (fun k : Fin K ↦ w.1 k = (p : ℤ)) i]; split_ifs <;> simp
  · dsimp [walkStaircaseVertex]
    rw [card_prefix_filter_succ (fun k : Fin K ↦ w.1 k = -(q : ℤ)) i]
    rcases w.2 i with hwi | hwi <;> [simp [hwi, show (p : ℤ) ≠ -(q : ℤ) by omega];
      simp [hwi, show -(q : ℤ) ≠ (p : ℤ) by omega]]

private def walkToStaircasePath {p q K : ℕ} (hp : 0 < p) (hq : 0 < q) (w : JumpWalk p q K) :
    Combinatorics.LatticeStepPath Combinatorics.staircaseStepSet K where
  vertex := walkStaircaseVertex w
  step_mem i := by rw [walkStaircaseVertex_step hp hq w i]; split_ifs <;> simp

private theorem walkHeight_eq_walkToStaircasePath {p q K : ℕ} (hp : 0 < p) (hq : 0 < q)
    (w : JumpWalk p q K) (j : ℕ) (hj : j < K + 1) :
    walkHeight w j = (p : ℤ) * ((walkToStaircasePath hp hq w).vertex ⟨j, hj⟩ 0) -
      (q : ℤ) * ((walkToStaircasePath hp hq w).vertex ⟨j, hj⟩ 1) := by
  dsimp only [walkToStaircasePath]
  induction j with
  | zero => simp [walkStaircaseVertex]
  | succ j ih =>
    have hjlt : j < K := Nat.lt_of_succ_lt_succ hj; let i : Fin K := ⟨j, hjlt⟩
    rw [walkHeight_succ w hjlt, ih (Nat.lt_of_lt_of_le hjlt (Nat.le_succ K))]
    have hs := walkStaircaseVertex_step hp hq w i
    have hs0 := congrFun hs 0; have hs1 := congrFun hs 1
    simp only [Pi.sub_apply] at hs0 hs1
    change _ = (p : ℤ) * (walkStaircaseVertex w i.succ 0) -
      (q : ℤ) * (walkStaircaseVertex w i.succ 1)
    have hne : -(q : ℤ) ≠ (p : ℤ) := by omega
    rcases w.2 i with hwi | hwi <;> simp [i, hwi, hne] at hs0 hs1 ⊢ <;> nlinarith

private theorem staircase_vertex_formula {p q K : ℕ}
    (γ : Combinatorics.LatticeStepPath Combinatorics.staircaseStepSet K)
    (h0 : γ.vertex 0 = ![0, 0]) :
    let w : JumpWalk p q K :=
      ⟨fun i ↦ if γ.stepVec i 0 = 1 then (p : ℤ) else -(q : ℤ),
        fun _ ↦ by dsimp only; split_ifs <;> simp⟩
    ∀ j (hj : j < K + 1),
      walkHeight w j = (p : ℤ) * (γ.vertex ⟨j, hj⟩ 0) - (q : ℤ) * (γ.vertex ⟨j, hj⟩ 1) := by
  intro w j; induction j with
  | zero => intro _; simp [h0]
  | succ j ih =>
    intro hj; have hjlt : j < K := Nat.lt_of_succ_lt_succ hj; let i : Fin K := ⟨j, hjlt⟩
    rw [walkHeight_succ w hjlt, ih (Nat.lt_of_lt_of_le hjlt (Nat.le_succ K))]
    have hv0 := congrFun (γ.vertex_succ_eq_add_stepVec i) 0
    have hv1 := congrFun (γ.vertex_succ_eq_add_stepVec i) 1
    simp only [Pi.add_apply] at hv0 hv1
    change _ = (p : ℤ) * (γ.vertex i.succ 0) - (q : ℤ) * (γ.vertex i.succ 1); rw [hv0, hv1]
    rcases Combinatorics.mem_staircaseStepSet_iff.mp (γ.stepVec_mem i) with hs | hs <;>
      (simp [w, i, hs]; ring)

/-- Bijection between returning `+p`/`-q` walks of size `n` (for positive `p, q`) and
east-north staircase lattice paths from `(0, 0)` to `(q * n, p * n)`. -/
def returningWalkEquivStaircase {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    { w : JumpWalk p q ((p + q) * n) // IsReturningWalk w } ≃
      { γ : Combinatorics.LatticeStepPath Combinatorics.staircaseStepSet ((p + q) * n) //
        γ.vertex 0 = ![0, 0] ∧
          γ.vertex (Fin.last ((p + q) * n)) = ![(q * n : ℤ), (p * n : ℤ)] } where
  toFun w := ⟨walkToStaircasePath hp hq w.1, by
    refine ⟨by ext a; fin_cases a <;> simp [walkToStaircasePath, walkStaircaseVertex], ?_⟩
    obtain ⟨hu, hd⟩ := (isReturningWalk_iff_stepCounts hp hq w.1).mp w.2
    ext a; fin_cases a
    · change ((Finset.univ.filter (fun i : Fin ((p + q) * n) ↦
          i.1 < (p + q) * n ∧ w.1.1 i = (p : ℤ))).card : ℤ) = (q * n : ℤ)
      rw [show Finset.univ.filter (fun i : Fin ((p + q) * n) ↦
        i.1 < (p + q) * n ∧ w.1.1 i = (p : ℤ)) =
        Finset.univ.filter (fun i ↦ w.1.1 i = (p : ℤ)) by ext i; simp, ← upSteps_def, hu]
      push_cast; rfl
    · change ((Finset.univ.filter (fun i : Fin ((p + q) * n) ↦
          i.1 < (p + q) * n ∧ w.1.1 i = -(q : ℤ))).card : ℤ) = (p * n : ℤ)
      rw [show Finset.univ.filter (fun i : Fin ((p + q) * n) ↦
        i.1 < (p + q) * n ∧ w.1.1 i = -(q : ℤ)) =
        Finset.univ.filter (fun i ↦ w.1.1 i = -(q : ℤ)) by ext i; simp, ← downSteps_def, hd]
      push_cast; rfl⟩
  invFun γ :=
    let w' : JumpWalk p q ((p + q) * n) :=
      ⟨fun i ↦ if γ.1.stepVec i 0 = 1 then (p : ℤ) else -(q : ℤ),
        fun _ ↦ by dsimp only; split_ifs <;> simp⟩
    ⟨w', by
      rw [isReturningWalk_iff, staircase_vertex_formula γ.1 γ.2.1 ((p + q) * n)
        (Nat.lt_succ_self _)]
      change (p : ℤ) * (γ.1.vertex (Fin.last _) 0) - (q : ℤ) * (γ.1.vertex (Fin.last _) 1) = 0
      rw [γ.2.2]; simp; ring⟩
  left_inv w := Subtype.ext (JumpWalk.ext fun i ↦ by
    change (if (walkStaircaseVertex w.1 i.succ - walkStaircaseVertex w.1 i.castSucc) 0 = 1
      then (p : ℤ) else -(q : ℤ)) = w.1.1 i
    rw [walkStaircaseVertex_step hp hq w.1 i]
    rcases w.1.2 i with hwi | hwi <;> [simp [hwi];
      simp [hwi, show -(q : ℤ) ≠ (p : ℤ) by omega]])
  right_inv γ := Subtype.ext (Combinatorics.LatticeStepPath.ext_start_stepVec
    (by ext a; fin_cases a <;> simp [walkToStaircasePath, walkStaircaseVertex, γ.2.1]) fun i ↦ by
    change walkStaircaseVertex _ i.succ - walkStaircaseVertex _ i.castSucc = γ.1.stepVec i
    rw [walkStaircaseVertex_step hp hq _ i]
    rcases Combinatorics.mem_staircaseStepSet_iff.mp (γ.1.stepVec_mem i) with hs | hs <;>
      [simp [hs]; simp [hs, show -(q : ℤ) ≠ (p : ℤ) by omega]])

/-- Under `returningWalkEquivStaircase`, the height after `j` steps equals `p * x_j - q * y_j`. -/
theorem walkHeight_eq_staircase_vertex {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    (w : { w : JumpWalk p q ((p + q) * n) // IsReturningWalk w })
    (j : ℕ) (hj : j < (p + q) * n + 1) :
    walkHeight w.1 j =
      (p : ℤ) * ((returningWalkEquivStaircase hp hq n w).1.vertex ⟨j, hj⟩ 0) -
        (q : ℤ) * ((returningWalkEquivStaircase hp hq n w).1.vertex ⟨j, hj⟩ 1) :=
  walkHeight_eq_walkToStaircasePath hp hq w.1 j hj

/-- Slope characterization of weak excursions via staircase lattice paths (`q * y ≤ p * x`). -/
theorem isWeakExcursion_iff_staircase_slope {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    (w : { w : JumpWalk p q ((p + q) * n) // IsReturningWalk w }) :
    IsWeakExcursion w.1 ↔ ∀ t : Fin ((p + q) * n + 1),
      (q : ℤ) * ((returningWalkEquivStaircase hp hq n w).1.vertex t 1) ≤
        (p : ℤ) * ((returningWalkEquivStaircase hp hq n w).1.vertex t 0) := by
  rw [isWeakExcursion_iff, and_iff_right (isReturningWalk_iff.mp w.2)]
  refine ⟨fun hw ⟨j, hj⟩ ↦ ?_, fun h j hj ↦ ?_⟩
  · have h := hw j (Nat.lt_succ_iff.mp hj)
    rw [walkHeight_eq_staircase_vertex hp hq n w j hj] at h; linarith
  · have h' := h ⟨j, Nat.lt_succ_of_le hj⟩
    rw [walkHeight_eq_staircase_vertex hp hq n w j (Nat.lt_succ_of_le hj)]; linarith

/-- Slope characterization of strict excursions via interior staircase vertices (`q * y < p * x`).
-/
theorem isStrictExcursion_iff_staircase_slope {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    (w : { w : JumpWalk p q ((p + q) * n) // IsReturningWalk w }) :
    IsStrictExcursion w.1 ↔ 0 < n ∧ ∀ t : Fin ((p + q) * n + 1), 0 < t.1 → t.1 < (p + q) * n →
      (q : ℤ) * ((returningWalkEquivStaircase hp hq n w).1.vertex t 1) <
        (p : ℤ) * ((returningWalkEquivStaircase hp hq n w).1.vertex t 0) := by
  rw [isStrictExcursion_iff, Nat.mul_pos_iff_of_pos_left (by omega : 0 < p + q)]
  refine and_congr_right fun _ ↦ ?_; rw [and_iff_right (isReturningWalk_iff.mp w.2)]
  refine ⟨fun hw ⟨j, hj⟩ hj1 hj2 ↦ ?_, fun h j hj1 hj2 ↦ ?_⟩
  · have h := hw j hj1 hj2; rw [walkHeight_eq_staircase_vertex hp hq n w j hj] at h; linarith
  · have hj : j < (p + q) * n + 1 := by omega
    have h' := h ⟨j, hj⟩ hj1 hj2; rw [walkHeight_eq_staircase_vertex hp hq n w j hj]; linarith


/-! ### Concrete Walk Benchmarks (Figures 1 and 2) -/

/-- Strict excursion example with jumps `+4` and `-3` of length `14`. -/
def fig1aWalk : JumpWalk 4 3 14 :=
  ⟨fun i ↦ if i.1 ∈ ({0, 1, 4, 6, 8, 11} : Finset ℕ) then 4 else -3,
   fun _ ↦ by dsimp only; split_ifs <;> simp⟩
/-- Weak, non-strict excursion example with jumps `+4` and `-3` of length `14` and interior return
to `0` at step `7`. -/
def fig1bWalk : JumpWalk 4 3 14 :=
  ⟨fun i ↦ if i.1 ∈ ({0, 1, 4, 7, 8, 11} : Finset ℕ) then 4 else -3,
   fun _ ↦ by dsimp only; split_ifs <;> simp⟩
/-- Returning walk example with jumps `+4` and `-3` of length `14` dipping to `-2` at step `3`. -/
def fig1cWalk : JumpWalk 4 3 14 :=
  ⟨fun i ↦ if i.1 ∈ ({0, 3, 4, 7, 8, 11} : Finset ℕ) then 4 else -3,
   fun _ ↦ by dsimp only; split_ifs <;> simp⟩

/-- Verification of the strict excursion example `fig1aWalk`. -/
theorem fig1aWalk_spec :
    IsStrictExcursion fig1aWalk ∧ IsWeakExcursion fig1aWalk ∧
      upSteps fig1aWalk = 6 ∧ downSteps fig1aWalk = 8 := by decide
/-- Verification of the weak, non-strict excursion example `fig1bWalk`. -/
theorem fig1bWalk_spec :
    IsWeakExcursion fig1bWalk ∧ ¬ IsStrictExcursion fig1bWalk ∧ walkHeight fig1bWalk 7 = 0 := by
  decide
/-- Verification of the non-excursion returning walk example `fig1cWalk`. -/
theorem fig1cWalk_spec :
    IsReturningWalk fig1cWalk ∧ ¬ IsWeakExcursion fig1cWalk ∧ walkHeight fig1cWalk 3 = -2 := by
  decide

/-- Length-`5` walk `(+4, -3, +4, -3, -3)` with two upward and three downward steps ending at
height `-1`. -/
def fig2Walk : JumpWalk 4 3 5 :=
  ⟨fun i ↦ if i.1 ∈ ({0, 2} : Finset ℕ) then 4 else -3,
   fun _ ↦ by dsimp only; split_ifs <;> simp⟩
/-- Verification of `fig2Walk` and `unrestrictedWalkCount 4 3 5 (-1) = 10`. -/
theorem fig2Walk_spec :
    upSteps fig2Walk = 2 ∧ downSteps fig2Walk = 3 ∧ walkHeight fig2Walk 5 = -1 ∧
      unrestrictedWalkCount 4 3 5 (-1) = 10 :=
  ⟨by decide, by decide, by decide,
    (unrestrictedWalkCount_eq_choose (u := 2) (d := 3) (by decide) (by decide) rfl rfl).trans
      (by decide)⟩

end Papers.arxiv_2610_26596

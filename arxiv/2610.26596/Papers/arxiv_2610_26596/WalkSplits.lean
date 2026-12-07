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

public import Papers.arxiv_2610_26596.Walks
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Walk Decompositions, Endpoint Bijections, and Marked Positive Meanders

Three-piece global-minimum walk decomposition, meander and excursion decompositions, strict and
first-entry endpoint bijections, and cyclic rotation enumeration of marked positive meanders,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_26596.minWalkHeight`, `firstMinIdx`, `lastMinIdx`, `splitWalkMinEquiv`:
  global minimum height, first and last minimum indices, and three-piece minimum decomposition.
- `Papers.arxiv_2610_26596.unrestrictedWalkCount_eq_sum_minSplit`, `weakMeanderCount_eq_sum`,
  `weakExcursionCount_succ_eq_sum`, `strictExcursionCount_eq_posMeanderCount`,
  `firstEntryCount_eq_posMeanderCount`: canonical walk splittings and endpoint bijections.
- `Papers.arxiv_2610_26596.minPostHeight`, `MarkedPosMeander`, `mul_card_markedPosMeander_eq`:
  marked positive meanders and cyclic rotation identity `K * card = r * unrestrictedWalkCount`.

## Source correspondence

- Section 1: `weakExcursionCount_succ_eq_sum`.
- Section 3 (`\label{secproof}`, Figure 3 `\label{figminimumsplit}`):
  `minWalkHeight`, `firstMinIdx`, `lastMinIdx`, `splitWalkMinEquiv`,
  `unrestrictedWalkCount_eq_sum_minSplit`, `weakMeanderCount_eq_sum`,
  `strictExcursionCount_eq_posMeanderCount`, `fig3Walk_spec`.
- Section 4: `MarkedPosMeander`, `mul_card_markedPosMeander_eq`,
  `card_markedPosMeander_4_3_4_2`.
- Section 7: `firstEntryCount_eq_posMeanderCount`,
  `firstEntry_upSteps_eq`, `firstEntryCount_eq_zero_of_not_exists`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26596

/-! ### Walk Splitting and Endpoint Bijections -/

private def emptyWalk (p q : ℕ) : JumpWalk p q 0 := ⟨Fin.elim0, fun i ↦ i.elim0⟩
private instance instUniqueJumpWalkZero (p q : ℕ) : Unique (JumpWalk p q 0) :=
  ⟨⟨emptyWalk p q⟩, fun _ ↦ JumpWalk.ext fun i ↦ i.elim0⟩
private def castWalkLen {p q K₁ K₂ : ℕ} (h : K₁ = K₂) : JumpWalk p q K₁ ≃ JumpWalk p q K₂ where
  toFun w := ⟨fun i ↦ w.1 (i.cast h.symm), fun i ↦ w.2 (i.cast h.symm)⟩
  invFun w := ⟨fun i ↦ w.1 (i.cast h), fun i ↦ w.2 (i.cast h)⟩
  left_inv _ := JumpWalk.ext fun _ ↦ rfl
  right_inv _ := JumpWalk.ext fun _ ↦ rfl
private theorem walkHeight_castWalkLen {p q K₁ K₂ : ℕ} (h : K₁ = K₂) (w : JumpWalk p q K₁)
    (j : ℕ) : walkHeight (castWalkLen h w) j = walkHeight w j := by subst h; rfl

private def appendWalk {p q K₁ K₂ : ℕ} (w₁ : JumpWalk p q K₁) (w₂ : JumpWalk p q K₂) :
    JumpWalk p q (K₁ + K₂) :=
  ⟨fun i ↦ if h : i.1 < K₁ then w₁.1 ⟨i.1, h⟩ else w₂.1 ⟨i.1 - K₁, by omega⟩,
   fun _ ↦ by dsimp only; split_ifs with h <;> [exact w₁.2 _; exact w₂.2 _]⟩
private def takeWalk {p q K : ℕ} (m : ℕ) (hm : m ≤ K) (w : JumpWalk p q K) : JumpWalk p q m :=
  ⟨fun i ↦ w.1 ⟨i.1, lt_of_lt_of_le i.2 hm⟩, fun i ↦ w.2 ⟨i.1, lt_of_lt_of_le i.2 hm⟩⟩
private def dropWalk {p q K : ℕ} (m : ℕ) (hm : m ≤ K) (w : JumpWalk p q K) : JumpWalk p q (K - m) :=
  ⟨fun i ↦ w.1 ⟨m + i.1, by omega⟩, fun i ↦ w.2 ⟨m + i.1, by omega⟩⟩

private theorem walkHeight_appendWalk_left {p q K₁ K₂ : ℕ} (w₁ : JumpWalk p q K₁)
    (w₂ : JumpWalk p q K₂) {j : ℕ} (hj : j ≤ K₁) :
    walkHeight (appendWalk w₁ w₂) j = walkHeight w₁ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjlt1 : j < K₁ := Nat.lt_of_succ_le hj
    rw [walkHeight_succ _ (by omega : j < K₁ + K₂), walkHeight_succ _ hjlt1, ih (le_of_lt hjlt1)]
    simp [appendWalk, hjlt1]

private theorem walkHeight_appendWalk_right {p q K₁ K₂ : ℕ} (w₁ : JumpWalk p q K₁)
    (w₂ : JumpWalk p q K₂) {j : ℕ} (hj : j ≤ K₂) :
    walkHeight (appendWalk w₁ w₂) (K₁ + j) = walkHeight w₁ K₁ + walkHeight w₂ j := by
  induction j with
  | zero => simp [walkHeight_appendWalk_left w₁ w₂ le_rfl]
  | succ j ih =>
    have hjlt2 : j < K₂ := Nat.lt_of_succ_le hj
    rw [Nat.add_succ, walkHeight_succ _ (by omega : K₁ + j < K₁ + K₂), walkHeight_succ _ hjlt2,
      ih (le_of_lt hjlt2)]; simp [appendWalk, add_assoc]

private theorem walkHeight_takeWalk {p q K m : ℕ} (hm : m ≤ K) (w : JumpWalk p q K) {j : ℕ}
    (hj : j ≤ m) : walkHeight (takeWalk m hm w) j = walkHeight w j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjlt : j < m := Nat.lt_of_succ_le hj
    rw [walkHeight_succ _ hjlt, walkHeight_succ _ (lt_of_lt_of_le hjlt hm), ih (le_of_lt hjlt)]; rfl

private theorem walkHeight_dropWalk {p q K m : ℕ} (hm : m ≤ K) (w : JumpWalk p q K) {j : ℕ}
    (hj : j ≤ K - m) :
    walkHeight (dropWalk m hm w) j = walkHeight w (m + j) - walkHeight w m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjlt : j < K - m := Nat.lt_of_succ_le hj
    rw [walkHeight_succ _ hjlt, Nat.add_succ, walkHeight_succ _ (by omega), ih (le_of_lt hjlt)]
    simp [dropWalk]; ring

private theorem neg_mul_le_walkHeight {p q K : ℕ} (w : JumpWalk p q K) {j : ℕ} (hj : j ≤ K) :
    -(q : ℤ) * (K : ℤ) ≤ walkHeight w j := by
  have hj' : -(q : ℤ) * (j : ℤ) ≤ walkHeight w j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hjlt : j < K := Nat.lt_of_succ_le hj
      rw [walkHeight_succ w hjlt]; have hih := ih (le_of_lt hjlt)
      rcases w.2 ⟨j, hjlt⟩ with hwj | hwj <;> rw [hwj] <;> push_cast <;> linarith
  have hqK : (q : ℤ) * (j : ℤ) ≤ (q : ℤ) * (K : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (by positivity)
  linarith

/-- Global minimum height `η = min_{0 ≤ j ≤ K} H_j` of a walk `w`. -/
@[expose] def minWalkHeight {p q K : ℕ} (w : JumpWalk p q K) : ℤ :=
  ((Finset.range (K + 1)).image (walkHeight w)).min' (by simp)
/-- Definitional characterization of `minWalkHeight`. -/
theorem minWalkHeight_def {p q K : ℕ} (w : JumpWalk p q K) :
    minWalkHeight w = ((Finset.range (K + 1)).image (walkHeight w)).min' (by simp) := rfl
/-- `minWalkHeight w` bounds every height `walkHeight w j` (`j ≤ K`) from below. -/
theorem minWalkHeight_le {p q K : ℕ} (w : JumpWalk p q K) {j : ℕ} (hj : j ≤ K) :
    minWalkHeight w ≤ walkHeight w j :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩)
/-- Global minimum height is always nonpositive (`≤ 0`). -/
theorem minWalkHeight_nonpos {p q K : ℕ} (w : JumpWalk p q K) : minWalkHeight w ≤ 0 := by
  simpa using minWalkHeight_le w (Nat.zero_le K)

private def minIdxFinset {p q K : ℕ} (w : JumpWalk p q K) : Finset ℕ :=
  (Finset.range (K + 1)).filter (fun j ↦ walkHeight w j = minWalkHeight w)
private theorem minIdxFinset_nonempty {p q K : ℕ} (w : JumpWalk p q K) :
    (minIdxFinset w).Nonempty := by
  obtain ⟨j, hj, hjw⟩ := Finset.mem_image.mp
    (Finset.min'_mem ((Finset.range (K + 1)).image (walkHeight w)) (by simp))
  exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjw⟩⟩

/-- First index `0 ≤ i ≤ K` at which `w` attains its global minimum height `minWalkHeight w`. -/
def firstMinIdx {p q K : ℕ} (w : JumpWalk p q K) : ℕ :=
  (minIdxFinset w).min' (minIdxFinset_nonempty w)
/-- Last index `0 ≤ j ≤ K` at which `w` attains its global minimum height `minWalkHeight w`. -/
def lastMinIdx {p q K : ℕ} (w : JumpWalk p q K) : ℕ :=
  (minIdxFinset w).max' (minIdxFinset_nonempty w)
/-- `firstMinIdx w ≤ K`. -/
theorem firstMinIdx_le {p q K : ℕ} (w : JumpWalk p q K) : firstMinIdx w ≤ K :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp
    (Finset.mem_filter.mp (Finset.min'_mem (minIdxFinset w) (minIdxFinset_nonempty w))).1)
/-- `lastMinIdx w ≤ K`. -/
theorem lastMinIdx_le {p q K : ℕ} (w : JumpWalk p q K) : lastMinIdx w ≤ K :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp
    (Finset.mem_filter.mp (Finset.max'_mem (minIdxFinset w) (minIdxFinset_nonempty w))).1)
/-- `firstMinIdx w ≤ lastMinIdx w`. -/
theorem firstMinIdx_le_lastMinIdx {p q K : ℕ} (w : JumpWalk p q K) :
    firstMinIdx w ≤ lastMinIdx w := Finset.min'_le _ _ (Finset.max'_mem _ _)
/-- Height at `firstMinIdx w` equals `minWalkHeight w`. -/
@[simp, grind =] theorem walkHeight_firstMinIdx {p q K : ℕ} (w : JumpWalk p q K) :
    walkHeight w (firstMinIdx w) = minWalkHeight w :=
  (Finset.mem_filter.mp (Finset.min'_mem (minIdxFinset w) (minIdxFinset_nonempty w))).2
/-- Height at `lastMinIdx w` equals `minWalkHeight w`. -/
@[simp, grind =] theorem walkHeight_lastMinIdx {p q K : ℕ} (w : JumpWalk p q K) :
    walkHeight w (lastMinIdx w) = minWalkHeight w :=
  (Finset.mem_filter.mp (Finset.max'_mem (minIdxFinset w) (minIdxFinset_nonempty w))).2

private theorem minWalkHeight_lt_of_lt_firstMinIdx {p q K : ℕ} (w : JumpWalk p q K) {j : ℕ}
    (hj : j < firstMinIdx w) : minWalkHeight w < walkHeight w j :=
  lt_of_le_of_ne (minWalkHeight_le w (le_trans (le_of_lt hj) (firstMinIdx_le w))) fun h ↦
    not_le_of_gt hj (Finset.min'_le _ _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (le_of_lt hj) (firstMinIdx_le w))),
        h.symm⟩))

private theorem minWalkHeight_lt_of_lastMinIdx_lt {p q K : ℕ} (w : JumpWalk p q K) {j : ℕ}
    (hj1 : lastMinIdx w < j) (hj2 : j ≤ K) : minWalkHeight w < walkHeight w j :=
  lt_of_le_of_ne (minWalkHeight_le w hj2) fun h ↦
    not_le_of_gt hj1 (Finset.le_max' _ _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj2), h.symm⟩))

private def mkSplitTriple {p q K : ℕ} (i m : ℕ) (hle : i + m ≤ K) (w : JumpWalk p q K)
    (h1 : IsInitialMinWalk (takeWalk i (by omega) w))
    (h0 : IsWeakExcursion (takeWalk m (by omega) (dropWalk i (by omega) w)))
    (h2 : IsPosMeander (dropWalk (i + m) hle w)) :
    Σ ij : { ij : ℕ × ℕ // ij.1 + ij.2 ≤ K },
      { w₁ : JumpWalk p q ij.1.1 // IsInitialMinWalk w₁ } ×
      { w₀ : JumpWalk p q ij.1.2 // IsWeakExcursion w₀ } ×
      { w₂ : JumpWalk p q (K - (ij.1.1 + ij.1.2)) // IsPosMeander w₂ } :=
  ⟨⟨(i, m), hle⟩, ⟨takeWalk i (by omega) w, h1⟩,
    ⟨takeWalk m (by omega) (dropWalk i (by omega) w), h0⟩, ⟨dropWalk (i + m) hle w, h2⟩⟩

private instance instFintypeSplitPairs (K : ℕ) : Fintype { ij : ℕ × ℕ // ij.1 + ij.2 ≤ K } :=
  Fintype.ofEquiv
    { ij : ℕ × ℕ // ij ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter
      fun ij ↦ ij.1 + ij.2 ≤ K }
    (Equiv.subtypeEquivRight fun ⟨i, m⟩ ↦ by simp; omega)

/-- Three-piece global-minimum bijection splitting any walk `w : JumpWalk p q K` at its first
and last visits to `minWalkHeight w` into an initial-minimum walk, a weak excursion, and a
positive meander. -/
def splitWalkMinEquiv (p q K : ℕ) :
    JumpWalk p q K ≃
      Σ ij : { ij : ℕ × ℕ // ij.1 + ij.2 ≤ K },
        { w₁ : JumpWalk p q ij.1.1 // IsInitialMinWalk w₁ } ×
        { w₀ : JumpWalk p q ij.1.2 // IsWeakExcursion w₀ } ×
        { w₂ : JumpWalk p q (K - (ij.1.1 + ij.1.2)) // IsPosMeander w₂ } where
  toFun w :=
    mkSplitTriple (firstMinIdx w) (lastMinIdx w - firstMinIdx w)
      (le_trans (le_of_eq (Nat.add_sub_of_le (firstMinIdx_le_lastMinIdx w))) (lastMinIdx_le w)) w
      (isInitialMinWalk_iff.mpr fun t ht ↦ by
        rw [walkHeight_takeWalk _ w le_rfl, walkHeight_takeWalk _ w (le_of_lt ht),
          walkHeight_firstMinIdx]; exact minWalkHeight_lt_of_lt_firstMinIdx w ht)
      (by have him := Nat.add_sub_of_le (firstMinIdx_le_lastMinIdx w)
          have hm' : lastMinIdx w - firstMinIdx w ≤ K - firstMinIdx w := by
            have := lastMinIdx_le w; omega
          refine isWeakExcursion_iff.mpr ⟨?_, fun t ht ↦ ?_⟩
          · rw [walkHeight_takeWalk hm' _ le_rfl, walkHeight_dropWalk _ w hm', him,
              walkHeight_lastMinIdx, walkHeight_firstMinIdx, sub_self]
          · rw [walkHeight_takeWalk hm' _ ht, walkHeight_dropWalk _ w (le_trans ht hm'),
              walkHeight_firstMinIdx]
            have := minWalkHeight_le w (j := firstMinIdx w + t) (by have := lastMinIdx_le w; omega)
            linarith)
      (isPosMeander_iff.mpr fun t ht1 ht2 ↦ by
        have him := Nat.add_sub_of_le (firstMinIdx_le_lastMinIdx w)
        rw [walkHeight_dropWalk _ w ht2, him, walkHeight_lastMinIdx]
        have := minWalkHeight_lt_of_lastMinIdx_lt w (j := lastMinIdx w + t) (by omega)
          (by have := lastMinIdx_le w; omega)
        linarith)
  invFun S :=
    castWalkLen (Nat.add_sub_of_le S.1.2) (appendWalk (appendWalk S.2.1.1 S.2.2.1.1) S.2.2.2.1)
  left_inv w := JumpWalk.ext fun ⟨t, ht⟩ ↦ by
    change (if h1 : t < firstMinIdx w + (lastMinIdx w - firstMinIdx w) then
        if h2 : t < firstMinIdx w then w.1 ⟨t, _⟩ else w.1 ⟨firstMinIdx w + (t - firstMinIdx w), _⟩
      else w.1 ⟨firstMinIdx w + (lastMinIdx w - firstMinIdx w) +
        (t - (firstMinIdx w + (lastMinIdx w - firstMinIdx w))), _⟩) = w.1 ⟨t, ht⟩
    split_ifs with h1 h2
    · rfl
    · exact congrArg w.1 (Fin.ext (by dsimp; omega))
    · exact congrArg w.1 (Fin.ext (by dsimp; omega))
  right_inv := by
    rintro ⟨⟨⟨i, m⟩, him⟩, ⟨w₁, hw₁⟩, ⟨w₀, hw₀⟩, ⟨w₂, hw₂⟩⟩
    dsimp only at him w₁ hw₁ w₀ hw₀ w₂ hw₂ ⊢
    let w := castWalkLen (Nat.add_sub_of_le him) (appendWalk (appendWalk w₁ w₀) w₂)
    have hL : ∀ t ≤ i, walkHeight w t = walkHeight w₁ t := fun t ht ↦ by
      rw [walkHeight_castWalkLen, walkHeight_appendWalk_left _ _ (by omega),
        walkHeight_appendWalk_left _ _ ht]
    have hM : ∀ s ≤ m, walkHeight w (i + s) = walkHeight w₁ i + walkHeight w₀ s := fun s hs ↦ by
      rw [walkHeight_castWalkLen, walkHeight_appendWalk_left _ _ (by omega),
        walkHeight_appendWalk_right _ _ hs]
    have hR : ∀ s ≤ K - (i + m),
        walkHeight w (i + m + s) = walkHeight w₁ i + walkHeight w₀ m + walkHeight w₂ s :=
      fun s hs ↦ by rw [walkHeight_castWalkLen, walkHeight_appendWalk_right _ _ hs,
        walkHeight_appendWalk_right _ _ le_rfl]
    have hw₀_end : walkHeight w₀ m = 0 := (isWeakExcursion_iff.mp hw₀).1
    have hmin_ge : ∀ t ≤ K, walkHeight w₁ i ≤ walkHeight w t := fun t ht ↦ by
      rcases lt_or_ge t i with hti | hti
      · rw [hL t (le_of_lt hti)]; exact le_of_lt (isInitialMinWalk_iff.mp hw₁ t hti)
      · rcases le_or_gt t (i + m) with htm | htm
        · have := (isWeakExcursion_iff.mp hw₀).2 (t - i) (by omega)
          have hMt := hM (t - i) (by omega); rw [Nat.add_sub_of_le hti] at hMt; linarith
        · have := isPosMeander_iff.mp hw₂ (t - (i + m)) (by omega) (by omega)
          have hRt := hR (t - (i + m)) (by omega)
          rw [Nat.add_sub_of_le (by omega : i + m ≤ t), hw₀_end] at hRt; linarith
    have hmin_eq : minWalkHeight w = walkHeight w₁ i := le_antisymm
      (hL i le_rfl ▸ minWalkHeight_le w (by omega))
      (Finset.le_min' _ _ _ fun y hy ↦ by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
        exact hmin_ge t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)))
    have hfirst : firstMinIdx w = i := le_antisymm
      (Finset.min'_le _ _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), (hL i le_rfl).trans hmin_eq.symm⟩))
      (Finset.le_min' _ _ _ fun t ht ↦ by
        obtain ⟨_, htw⟩ := Finset.mem_filter.mp ht; by_contra hlt
        have hgt := isInitialMinWalk_iff.mp hw₁ t (not_le.mp hlt)
        rw [← hL t (by omega), htw, hmin_eq] at hgt; exact lt_irrefl _ hgt)
    have hlast : lastMinIdx w = i + m := le_antisymm
      (Finset.max'_le _ _ _ fun t ht ↦ by
        obtain ⟨htr, htw⟩ := Finset.mem_filter.mp ht
        have htK : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp htr); by_contra hgt
        have hpos := isPosMeander_iff.mp hw₂ (t - (i + m)) (by omega) (by omega)
        have hRt := hR (t - (i + m)) (by omega)
        rw [Nat.add_sub_of_le (by omega : i + m ≤ t), htw, hmin_eq, hw₀_end] at hRt; linarith)
      (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        (hM m le_rfl).trans (by rw [hw₀_end, add_zero, hmin_eq])⟩))
    have key : ∀ (i' m' : ℕ) (hle' : i' + m' ≤ K) h1' h0' h2', i' = i → m' = m →
        mkSplitTriple i' m' hle' w h1' h0' h2' =
          ⟨⟨(i, m), him⟩, ⟨w₁, hw₁⟩, ⟨w₀, hw₀⟩, ⟨w₂, hw₂⟩⟩ := by
      rintro i' m' hle' _ _ _ hi hm; subst i' m'
      have hhle : hle' = him := Subsingleton.elim _ _; subst hhle
      refine Sigma.ext rfl (heq_of_eq ?_)
      ext1
      · exact Subtype.ext (JumpWalk.ext fun ⟨t, ht⟩ ↦ by
          dsimp only [mkSplitTriple] at ht
          change (if h1 : t < i + m then if h2 : t < i then w₁.1 ⟨t, h2⟩ else _ else _) =
            w₁.1 ⟨t, ht⟩
          simp [ht, show t < i + m by omega])
      ext1
      · exact Subtype.ext (JumpWalk.ext fun ⟨t, ht⟩ ↦ by
          dsimp only [mkSplitTriple] at ht
          change (if h1 : i + t < i + m then if h2 : i + t < i then _ else w₀.1 ⟨i + t - i, _⟩
            else _) = w₀.1 ⟨t, ht⟩
          split_ifs with h1 h2
          · omega
          · exact congrArg w₀.1 (Fin.ext (by dsimp; omega))
          · omega)
      · exact Subtype.ext (JumpWalk.ext fun ⟨t, ht⟩ ↦ by
          dsimp only [mkSplitTriple] at ht
          change (if h1 : i + m + t < i + m then _ else w₂.1 ⟨i + m + t - (i + m), _⟩) =
            w₂.1 ⟨t, ht⟩
          split_ifs with h1
          · omega
          · exact congrArg w₂.1 (Fin.ext (by dsimp; omega)))
    exact key _ _ _ _ _ _ hfirst (by rw [hlast, hfirst, Nat.add_sub_cancel_left])

/-- First-component lengths `(firstMinIdx w, lastMinIdx w - firstMinIdx w)` of `splitWalkMinEquiv`.
-/
@[simp] theorem splitWalkMinEquiv_fst {p q K : ℕ} (w : JumpWalk p q K) :
    (splitWalkMinEquiv p q K w).1.1 = (firstMinIdx w, lastMinIdx w - firstMinIdx w) := by
  change (mkSplitTriple _ _ _ w _ _ _).1.1 = _; rfl

/-- Endpoint height additivity across `splitWalkMinEquiv`: the terminal height of `w` equals the
sum of the initial-minimum piece height and the positive-meander piece height. -/
theorem walkHeight_splitWalkMinEquiv_end {p q K : ℕ} (w : JumpWalk p q K) :
    let S := splitWalkMinEquiv p q K w
    walkHeight w K = walkHeight S.2.1.1 S.1.1.1 +
      walkHeight S.2.2.2.1 (K - (S.1.1.1 + S.1.1.2)) := by
  have him : firstMinIdx w + (lastMinIdx w - firstMinIdx w) = lastMinIdx w :=
    Nat.add_sub_of_le (firstMinIdx_le_lastMinIdx w)
  have hle : firstMinIdx w + (lastMinIdx w - firstMinIdx w) ≤ K :=
    le_trans (le_of_eq him) (lastMinIdx_le w)
  change walkHeight w K =
    walkHeight (takeWalk (firstMinIdx w) (by omega) w) (firstMinIdx w) +
      walkHeight (dropWalk (firstMinIdx w + (lastMinIdx w - firstMinIdx w)) hle w)
        (K - (firstMinIdx w + (lastMinIdx w - firstMinIdx w)))
  rw [walkHeight_takeWalk _ w le_rfl, walkHeight_dropWalk _ w le_rfl, him,
    Nat.add_sub_of_le (lastMinIdx_le w), walkHeight_firstMinIdx, walkHeight_lastMinIdx]; ring

private def sigmaFiberSubtypeEquiv {α : Type*} {β : α → Type*} {Q : (Σ a, β a) → Prop} :
    { s : Σ a, β a // Q s } ≃ Σ a, { b : β a // Q ⟨a, b⟩ } where
  toFun s := ⟨s.1.1, ⟨s.1.2, s.2⟩⟩
  invFun s := ⟨⟨s.1, s.2.1⟩, s.2.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl

private theorem card_splitPiece_eq_sum {p q K i m k : ℕ} (hiK : i ≤ K) (r : ℤ) :
    Fintype.card { x : { w₁ : JumpWalk p q i // IsInitialMinWalk w₁ } ×
        { w₀ : JumpWalk p q m // IsWeakExcursion w₀ } ×
        { w₂ : JumpWalk p q k // IsPosMeander w₂ } //
        walkHeight x.1.1 i + walkHeight x.2.2.1 k = r } =
      ∑ η ∈ Finset.Icc (-(q : ℤ) * (K : ℤ)) (min 0 r),
        initialMinWalkCount p q i η *
          Fintype.card { w₀ : JumpWalk p q m // IsWeakExcursion w₀ } *
          posMeanderCount p q k (r - η) := by
  have hmem_Icc : ∀ z ∈ (Finset.univ : Finset { x :
      { w₁ : JumpWalk p q i // IsInitialMinWalk w₁ } ×
      { w₀ : JumpWalk p q m // IsWeakExcursion w₀ } ×
      { w₂ : JumpWalk p q k // IsPosMeander w₂ } //
      walkHeight x.1.1 i + walkHeight x.2.2.1 k = r }),
      walkHeight z.1.1.1 i ∈ Finset.Icc (-(q : ℤ) * (K : ℤ)) (min 0 r) := by
    rintro ⟨⟨w₁, w₀, w₂⟩, hsum⟩ _
    have hlo : -(q : ℤ) * (K : ℤ) ≤ walkHeight w₁.1 i := by
      have h1 := neg_mul_le_walkHeight w₁.1 (le_rfl : i ≤ i)
      have h2 : (q : ℤ) * (i : ℤ) ≤ (q : ℤ) * (K : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hiK) (by positivity)
      linarith
    have h0 : walkHeight w₁.1 i ≤ 0 := by
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simp
      · exact le_of_lt (by simpa using isInitialMinWalk_iff.mp w₁.2 0 hipos)
    have hr : walkHeight w₁.1 i ≤ r := by
      have hk0 : 0 ≤ walkHeight w₂.1 k := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp
        · exact le_of_lt (isPosMeander_iff.mp w₂.2 k hkpos le_rfl)
      dsimp at hsum; linarith
    exact Finset.mem_Icc.mpr ⟨hlo, le_min h0 hr⟩
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmem_Icc]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [← Fintype.card_coe, initialMinWalkCount_def, posMeanderCount_def, mul_assoc,
    ← Fintype.card_prod, ← Fintype.card_prod]
  exact Fintype.card_congr
    { toFun := fun ⟨⟨⟨w₁, w₀, w₂⟩, hsum⟩, hη⟩ ↦
        ⟨⟨w₁.1, w₁.2, (Finset.mem_filter.mp hη).2⟩, w₀,
          ⟨w₂.1, w₂.2, by have := (Finset.mem_filter.mp hη).2; dsimp at hsum; linarith⟩⟩
      invFun := fun ⟨⟨w₁, hw₁, hw₁η⟩, w₀, ⟨w₂, hw₂, hw₂r⟩⟩ ↦
        ⟨⟨⟨⟨w₁, hw₁⟩, w₀, ⟨w₂, hw₂⟩⟩, by dsimp; linarith⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₁η⟩⟩
      left_inv := fun ⟨⟨⟨_, _, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _, ⟨_, _, _⟩⟩ ↦ rfl }

/-- Convolution identity for unrestricted walk counts obtained by splitting walks at their first
and last visits to their global minimum height `η ≤ 0`. -/
theorem unrestrictedWalkCount_eq_sum_minSplit (p q K : ℕ) (r : ℤ) :
    unrestrictedWalkCount p q K r =
      ∑ t ∈ Finset.Nat.antidiagonalTuple 3 K,
        ∑ η ∈ Finset.Icc (-(q : ℤ) * (K : ℤ)) (min 0 r),
          initialMinWalkCount p q (t 0) η *
            Fintype.card { w₀ : JumpWalk p q (t 1) // IsWeakExcursion w₀ } *
            posMeanderCount p q (t 2) (r - η) := by
  have heq := ((splitWalkMinEquiv p q K).subtypeEquiv (p := fun w ↦ walkHeight w K = r)
    (q := fun S ↦ walkHeight S.2.1.1 S.1.1.1 + walkHeight S.2.2.2.1 (K - (S.1.1.1 + S.1.1.2)) = r)
    fun w ↦ by rw [walkHeight_splitWalkMinEquiv_end w]).trans sigmaFiberSubtypeEquiv
  rw [unrestrictedWalkCount_def, Fintype.card_congr heq, Fintype.card_sigma]
  refine Finset.sum_bij (fun ij _ ↦ ![ij.1.1, ij.1.2, K - (ij.1.1 + ij.1.2)]) ?_ ?_ ?_ ?_
  · intro ij _; rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three]
    exact Nat.add_sub_of_le ij.2
  · intro ij₁ _ ij₂ _ h; exact Subtype.ext (Prod.ext (congrFun h 0) (congrFun h 1))
  · intro t ht; have hsum : t 0 + t 1 + t 2 = K := by
      simpa [Fin.sum_univ_three, add_assoc] using Finset.Nat.mem_antidiagonalTuple.mp ht
    refine ⟨⟨(t 0, t 1), by omega⟩, Finset.mem_univ _, ?_⟩
    ext a; fin_cases a <;> [rfl; rfl; (dsimp; omega)]
  · intro ij _; exact card_splitPiece_eq_sum (by have := ij.2; omega) r

/-- Last-zero decomposition of weak meanders into a weak excursion followed by a positive
meander. -/
theorem weakMeanderCount_eq_sum (p q K : ℕ) (r : ℤ) :
    weakMeanderCount p q K r =
      ∑ ij ∈ Finset.antidiagonal K,
        Fintype.card { w₀ : JumpWalk p q ij.1 // IsWeakExcursion w₀ } *
          posMeanderCount p q ij.2 r := by
  have hwm_iff : ∀ w : JumpWalk p q K, IsWeakMeander w ↔ (splitWalkMinEquiv p q K w).1.1.1 = 0 := by
    intro w; rw [splitWalkMinEquiv_fst]; dsimp; constructor
    · intro hw
      have hmin0 : minWalkHeight w = 0 := le_antisymm (minWalkHeight_nonpos w)
        (Finset.le_min' _ _ _ fun y hy ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
          exact isWeakMeander_iff.mp hw j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      exact Nat.eq_zero_of_le_zero (Finset.min'_le _ _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.zero_lt_succ K), (walkHeight_zero w).trans hmin0.symm⟩))
    · intro hf0; rw [isWeakMeander_iff]; intro j hj
      have hle := minWalkHeight_le w hj
      rwa [← walkHeight_firstMinIdx, hf0, walkHeight_zero] at hle
  have heq := ((splitWalkMinEquiv p q K).subtypeEquiv
    (p := fun w ↦ IsWeakMeander w ∧ walkHeight w K = r)
    (q := fun S ↦ S.1.1.1 = 0 ∧
      walkHeight S.2.1.1 S.1.1.1 + walkHeight S.2.2.2.1 (K - (S.1.1.1 + S.1.1.2)) = r)
    fun w ↦ by rw [hwm_iff w, walkHeight_splitWalkMinEquiv_end w]).trans sigmaFiberSubtypeEquiv
  rw [weakMeanderCount_def, Fintype.card_congr heq, Fintype.card_sigma,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ij : { ij : ℕ × ℕ // ij.1 + ij.2 ≤ K } ↦ ij.1.1 = 0),
    Finset.sum_eq_zero
      (s := Finset.univ.filter (fun ij : { ij : ℕ × ℕ // ij.1 + ij.2 ≤ K } ↦ ¬ ij.1.1 = 0))
      (fun ij hij ↦ Fintype.card_eq_zero_iff.mpr
        ⟨fun ⟨_, hx0, _⟩ ↦ (Finset.mem_filter.mp hij).2 hx0⟩), add_zero]
  refine Finset.sum_bij (fun ij _ ↦ (ij.1.2, K - ij.1.2))
    (fun ij _ ↦ Finset.mem_antidiagonal.mpr (by have := ij.2; omega))
    (fun ij₁ h₁ ij₂ h₂ h ↦ Subtype.ext (Prod.ext
      ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) (congrArg Prod.fst h)))
    (fun ⟨m, k⟩ hmk ↦ by
      have hmk' := Finset.mem_antidiagonal.mp hmk
      exact ⟨⟨(0, m), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        Prod.ext rfl (by dsimp; omega)⟩) ?_
  rintro ⟨⟨i, m⟩, him⟩ hij
  have hi0 : i = 0 := (Finset.mem_filter.mp hij).2; subst hi0
  dsimp only
  have h0m : K - m = K - (0 + m) := by simp
  rw [posMeanderCount_def, ← Fintype.card_prod]; symm
  exact Fintype.card_congr
    { toFun := fun ⟨w₀, w₂, hw₂, hw₂r⟩ ↦
        ⟨⟨⟨emptyWalk p q, by simp⟩, w₀, ⟨castWalkLen h0m w₂, by
          simpa [isPosMeander_iff, walkHeight_castWalkLen, ← h0m] using hw₂⟩⟩,
          rfl, by simpa [walkHeight_castWalkLen, ← h0m] using hw₂r⟩
      invFun := fun ⟨⟨_, w₀, w₂⟩, _, hr'⟩ ↦
        ⟨w₀, ⟨castWalkLen h0m.symm w₂.1, by
          simpa [isPosMeander_iff, walkHeight_castWalkLen, h0m] using w₂.2,
          by simpa [walkHeight_castWalkLen, ← h0m] using hr'⟩⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦
        Prod.ext rfl (Subtype.ext (JumpWalk.ext fun _ ↦ rfl))
      right_inv := fun ⟨⟨_, _, _⟩, _, _⟩ ↦
        Subtype.ext (Prod.ext (Subtype.ext (Subsingleton.elim _ _))
          (Prod.ext rfl (Subtype.ext (JumpWalk.ext fun _ ↦ rfl)))) }

/-- First-return decomposition of nonempty weak excursions into a strict excursion followed by a
weak excursion, for coprime positive jumps `p, q`. -/
theorem weakExcursionCount_succ_eq_sum {p q n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) (hn : 1 ≤ n) :
    weakExcursionCount p q n =
      ∑ ij ∈ (Finset.antidiagonal n).filter (fun ij ↦ 1 ≤ ij.1),
        strictExcursionCount p q ij.1 * weakExcursionCount p q ij.2 := by
  let K := (p + q) * n
  have hKpos : 1 ≤ K := by dsimp [K]; nlinarith
  have hret_ne : ∀ w : { w : JumpWalk p q K // IsWeakExcursion w },
      ((Finset.Icc 1 K).filter (fun j ↦ walkHeight w.1 j = 0)).Nonempty := fun w ↦
    ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hKpos, le_rfl⟩,
      (isWeakExcursion_iff.mp w.2).1⟩⟩
  let firstRet : { w : JumpWalk p q K // IsWeakExcursion w } → ℕ := fun w ↦
    ((Finset.Icc 1 K).filter (fun j ↦ walkHeight w.1 j = 0)).min' (hret_ne w)
  let fPair : { w : JumpWalk p q K // IsWeakExcursion w } → ℕ × ℕ := fun w ↦
    (firstRet w / (p + q), n - firstRet w / (p + q))
  have hfPair : ∀ w ∈ (Finset.univ : Finset { w : JumpWalk p q K // IsWeakExcursion w }),
      fPair w ∈ (Finset.antidiagonal n).filter (fun ij ↦ 1 ≤ ij.1) := by
    intro w _
    have hJmem := Finset.mem_filter.mp (Finset.min'_mem _ (hret_ne w))
    have hJ1 : 1 ≤ firstRet w := (Finset.mem_Icc.mp hJmem.1).1
    have hJK : firstRet w ≤ K := (Finset.mem_Icc.mp hJmem.1).2
    have hdvd : p + q ∣ firstRet w := dvd_length_of_isReturningWalk hp hq hpq
      (isReturningWalk_iff.mpr ((walkHeight_takeWalk hJK w.1 le_rfl).trans hJmem.2))
    have hJm : (p + q) * (firstRet w / (p + q)) = firstRet w := Nat.mul_div_cancel' hdvd
    have hm1_le : firstRet w / (p + q) ≤ n :=
      Nat.le_of_mul_le_mul_left (hJm.symm ▸ hJK) (by omega : 0 < p + q)
    have hm1_pos : 1 ≤ firstRet w / (p + q) := by
      by_contra h0; have hm0 : firstRet w / (p + q) = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, Nat.mul_zero] at hJm; omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hm1_le), hm1_pos⟩
  rw [weakExcursionCount_def, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hfPair]
  refine Finset.sum_congr rfl ?_; rintro ⟨m₁, m₂⟩ hm; dsimp only at hm ⊢
  obtain ⟨hm_anti, hm1_pos⟩ := Finset.mem_filter.mp hm
  have hmn : m₁ + m₂ = n := Finset.mem_antidiagonal.mp hm_anti
  have hlen1 : (p + q) * m₁ ≤ K := by dsimp [K]; rw [← hmn]; nlinarith
  have hsub : K - (p + q) * m₁ = (p + q) * m₂ := by
    dsimp [K]; rw [← hmn, Nat.mul_add, Nat.add_sub_cancel_left]
  have hlen : (p + q) * m₁ + (p + q) * m₂ = K := by dsimp [K]; rw [← Nat.mul_add, hmn]
  rw [← Fintype.card_coe, strictExcursionCount_def, weakExcursionCount_def, ← Fintype.card_prod]
  exact Fintype.card_congr
    { toFun := fun ⟨w, hw_fib⟩ ↦
        have hfp1 : firstRet w / (p + q) = m₁ := congrArg Prod.fst (Finset.mem_filter.mp hw_fib).2
        have hJmem := Finset.mem_filter.mp (Finset.min'_mem _ (hret_ne w))
        have hJK : firstRet w ≤ K := (Finset.mem_Icc.mp hJmem.1).2
        have hdvd : p + q ∣ firstRet w := dvd_length_of_isReturningWalk hp hq hpq
          (isReturningWalk_iff.mpr ((walkHeight_takeWalk hJK w.1 le_rfl).trans hJmem.2))
        have hJ_eq : firstRet w = (p + q) * m₁ := hfp1 ▸ (Nat.mul_div_cancel' hdvd).symm
        ⟨⟨takeWalk ((p + q) * m₁) hlen1 w.1, isStrictExcursion_iff.mpr ⟨by nlinarith,
            by rw [walkHeight_takeWalk hlen1 w.1 le_rfl, ← hJ_eq, hJmem.2], fun j hj1 hj2 ↦ by
              rw [walkHeight_takeWalk hlen1 w.1 (le_of_lt hj2)]
              refine lt_of_le_of_ne ((isWeakExcursion_iff.mp w.2).2 j (by omega)) fun heq0 ↦ ?_
              exact not_le_of_gt (hJ_eq ▸ hj2) (Finset.min'_le _ _
                (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, heq0.symm⟩))⟩⟩,
          ⟨castWalkLen hsub (dropWalk ((p + q) * m₁) hlen1 w.1), by
            have hwJ0 : walkHeight w.1 ((p + q) * m₁) = 0 := hJ_eq ▸ hJmem.2
            refine isWeakExcursion_iff.mpr ⟨?_, fun j hj ↦ ?_⟩
            · rw [walkHeight_castWalkLen, ← hsub, walkHeight_dropWalk hlen1 w.1 le_rfl,
                Nat.add_sub_of_le hlen1, hwJ0, (isWeakExcursion_iff.mp w.2).1, sub_self]
            · rw [walkHeight_castWalkLen, walkHeight_dropWalk hlen1 w.1 (hsub ▸ hj), hwJ0, sub_zero]
              exact (isWeakExcursion_iff.mp w.2).2 _ (by omega)⟩⟩
      invFun := fun ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ ↦
        let w : JumpWalk p q K := castWalkLen hlen (appendWalk w₁ w₂)
        have hweak : IsWeakExcursion w := by
          obtain ⟨_, hw₁0, hw₁pos⟩ := isStrictExcursion_iff.mp hw₁
          obtain ⟨hw₂0, hw₂ge⟩ := isWeakExcursion_iff.mp hw₂
          refine isWeakExcursion_iff.mpr ⟨?_, fun j hj ↦ ?_⟩
          · rw [walkHeight_castWalkLen, ← hlen, walkHeight_appendWalk_right _ _ le_rfl, hw₁0, hw₂0,
              add_zero]
          · rw [walkHeight_castWalkLen]
            rcases Nat.eq_zero_or_pos j with rfl | hjpos
            · simp
            · rcases lt_or_ge j ((p + q) * m₁) with hlt | hge
              · rw [walkHeight_appendWalk_left _ _ (le_of_lt hlt)]
                exact le_of_lt (hw₁pos j hjpos hlt)
              · have hs : j - (p + q) * m₁ ≤ (p + q) * m₂ := by omega
                have := walkHeight_appendWalk_right w₁ w₂ hs
                rw [Nat.add_sub_of_le hge, hw₁0, zero_add] at this; rw [this]; exact hw₂ge _ hs
        ⟨⟨w, hweak⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          obtain ⟨hK1, hw₁0, hw₁pos⟩ := isStrictExcursion_iff.mp hw₁
          have hJ_eq : firstRet ⟨w, hweak⟩ = (p + q) * m₁ := le_antisymm
            (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hK1, hlen1⟩, by
              rw [walkHeight_castWalkLen, walkHeight_appendWalk_left _ _ le_rfl, hw₁0]⟩))
            (Finset.le_min' _ _ _ fun j hj ↦ by
              obtain ⟨hjIcc, hj0⟩ := Finset.mem_filter.mp hj; by_contra hlt
              have hpos := hw₁pos j (Finset.mem_Icc.mp hjIcc).1 (not_le.mp hlt)
              rw [← walkHeight_appendWalk_left w₁ w₂ (by omega), ← walkHeight_castWalkLen hlen,
                hj0] at hpos; exact lt_irrefl 0 hpos)
          dsimp [fPair]; rw [hJ_eq, Nat.mul_div_cancel_left _ (by omega : 0 < p + q)]
          exact Prod.ext rfl (by omega)⟩⟩
      left_inv := fun ⟨⟨w, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (JumpWalk.ext fun ⟨t, ht⟩ ↦ by
        change (if h : t < (p + q) * m₁ then w.1 ⟨t, _⟩
          else w.1 ⟨(p + q) * m₁ + (t - (p + q) * m₁), _⟩) = w.1 ⟨t, ht⟩
        split_ifs with h <;> [rfl; exact congrArg w.1 (Fin.ext (by dsimp; omega))]))
      right_inv := fun ⟨⟨w₁, _⟩, ⟨w₂, _⟩⟩ ↦ Prod.ext
        (Subtype.ext (JumpWalk.ext fun ⟨t, ht⟩ ↦ by
          change (if h : t < (p + q) * m₁ then w₁.1 ⟨t, h⟩ else _) = w₁.1 ⟨t, ht⟩
          simp [ht]))
        (Subtype.ext (JumpWalk.ext fun ⟨t, ht⟩ ↦ by
          change (if h : (p + q) * m₁ + t < (p + q) * m₁ then _
            else w₂.1 ⟨(p + q) * m₁ + t - (p + q) * m₁, _⟩) = w₂.1 ⟨t, ht⟩
          split_ifs with h
          · omega
          · exact congrArg w₂.1 (Fin.ext (by dsimp; omega)))) }

private def singleUpWalk (p q : ℕ) : JumpWalk p q 1 := ⟨fun _ ↦ (p : ℤ), fun _ ↦ Or.inl rfl⟩
private def singleDownWalk (p q : ℕ) : JumpWalk p q 1 := ⟨fun _ ↦ -(q : ℤ), fun _ ↦ Or.inr rfl⟩

private theorem step_eq_neg_q_of_pos_le {p q K m : ℕ} (hp : 0 < p) {w : JumpWalk p q K}
    (hm : m < K) {c : ℤ} (hpos : 0 < c + walkHeight w m) (hend : c + walkHeight w (m + 1) ≤ 0) :
    w.1 ⟨m, hm⟩ = -(q : ℤ) := by
  rw [walkHeight_succ w hm] at hend
  rcases w.2 ⟨m, hm⟩ with h | h <;> [exfalso; exact h]; rw [h] at hend; omega

private theorem first_step_eq_p_of_isPosMeander {p q K : ℕ} (hq : 0 < q) (hK : 1 ≤ K)
    {w : JumpWalk p q K} (hw : IsPosMeander w) :
    w.1 ⟨0, hK⟩ = (p : ℤ) ∧ walkHeight w 1 = (p : ℤ) := by
  have h1 := isPosMeander_iff.mp hw 1 le_rfl hK
  rw [walkHeight_succ w hK, walkHeight_zero, zero_add] at h1 ⊢
  rcases w.2 ⟨0, hK⟩ with h | h <;> [exact ⟨h, h⟩; (rw [h] at h1; omega)]

/-- Deleting the final `-q` step of a nonempty strict excursion gives a bijection with positive
meanders of length `(p + q) * n - 1` ending at height `q`. -/
theorem strictExcursionCount_eq_posMeanderCount {p q n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hn : 1 ≤ n) :
    strictExcursionCount p q n = posMeanderCount p q ((p + q) * n - 1) (q : ℤ) := by
  let M := (p + q) * n - 1
  have h2le : 2 ≤ (p + q) * n := by nlinarith
  have hM1 : M + 1 = (p + q) * n := by dsimp [M]; omega
  have hMlt : M < (p + q) * n := by omega
  have heq : { w : JumpWalk p q ((p + q) * n) // IsStrictExcursion w } ≃
      { w' : JumpWalk p q M // IsPosMeander w' ∧ walkHeight w' M = (q : ℤ) } :=
    { toFun := fun ⟨w, hw⟩ ↦
        ⟨takeWalk M (le_of_lt hMlt) w, by
          obtain ⟨_, hw0, hwpos⟩ := isStrictExcursion_iff.mp hw
          have hlast := step_eq_neg_q_of_pos_le hp hMlt (c := 0)
            (by simpa using hwpos M (by omega) hMlt) (by rw [zero_add, hM1, hw0])
          have hsucc := walkHeight_succ w hMlt; rw [hM1, hw0, hlast] at hsucc
          exact ⟨isPosMeander_iff.mpr fun j hj1 hj2 ↦ by
            rw [walkHeight_takeWalk _ w hj2]; exact hwpos j hj1 (by omega),
            by rw [walkHeight_takeWalk _ w le_rfl]; omega⟩⟩
      invFun := fun ⟨w', hw', hw'q⟩ ↦
        ⟨castWalkLen hM1 (appendWalk w' (singleDownWalk p q)), by
          refine isStrictExcursion_iff.mpr ⟨by omega, ?_, fun j hj1 hj2 ↦ ?_⟩
          · rw [walkHeight_castWalkLen]; conv_lhs => rhs; rw [← hM1]
            rw [walkHeight_appendWalk_right _ _ le_rfl, hw'q,
              walkHeight_succ (singleDownWalk p q) Nat.zero_lt_one, walkHeight_zero]
            simp [singleDownWalk]
          · rw [walkHeight_castWalkLen, walkHeight_appendWalk_left _ _ (by omega)]
            exact isPosMeander_iff.mp hw' j hj1 (by omega)⟩
      left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (JumpWalk.ext fun ⟨t, ht⟩ ↦ by
        obtain ⟨_, hw0, hwpos⟩ := isStrictExcursion_iff.mp hw
        have hlast := step_eq_neg_q_of_pos_le hp hMlt (c := 0)
          (by simpa using hwpos M (by omega) hMlt) (by rw [zero_add, hM1, hw0])
        change (if h : t < M then w.1 ⟨t, _⟩ else -(q : ℤ)) = w.1 ⟨t, ht⟩
        split_ifs with h
        · rfl
        · exact hlast.symm.trans (congrArg w.1 (Fin.ext (by dsimp; omega))))
      right_inv := fun ⟨w', _, _⟩ ↦ Subtype.ext (JumpWalk.ext fun ⟨t, ht⟩ ↦ by
        change (if h : t < M then w'.1 ⟨t, h⟩ else _) = w'.1 ⟨t, ht⟩
        simp [ht]) }
  rw [strictExcursionCount_def, posMeanderCount_def, Fintype.card_congr heq]

/-- First-entry bijection: for `0 < p`, `0 < q`, `1 ≤ K`, and `s < q`, deleting the final `-q`
step of a first-entry walk from `p` to `-s` and prepending `+p` yields a bijection with positive
meanders of length `K` ending at `q - s`. -/
theorem firstEntryCount_eq_posMeanderCount {p q K s : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hK : 1 ≤ K) (hs : s < q) :
    firstEntryCount p q K s = posMeanderCount p q K ((q - s : ℕ) : ℤ) := by
  let M := K - 1
  have hM1 : 1 + M = K := by omega
  have hM1' : M + 1 = K := by omega
  have hMlt : M < K := by omega
  have hw_up : walkHeight (singleUpWalk p q) 1 = (p : ℤ) := by
    rw [walkHeight_succ _ Nat.zero_lt_one, walkHeight_zero]; simp [singleUpWalk]
  have hw_dn : walkHeight (singleDownWalk p q) 1 = -(q : ℤ) := by
    rw [walkHeight_succ _ Nat.zero_lt_one, walkHeight_zero]; simp [singleDownWalk]
  have heq : { w : JumpWalk p q K //
      0 < K ∧ (∀ j < K, 0 < (p : ℤ) + walkHeight w j) ∧ (p : ℤ) + walkHeight w K = -(s : ℤ) } ≃
      { w' : JumpWalk p q K // IsPosMeander w' ∧ walkHeight w' K = ((q - s : ℕ) : ℤ) } :=
    { toFun := fun ⟨w, _, hwpos, hwend⟩ ↦
        ⟨castWalkLen hM1 (appendWalk (singleUpWalk p q) (takeWalk M (le_of_lt hMlt) w)), by
          have hlast := step_eq_neg_q_of_pos_le hp hMlt (hwpos M hMlt) (by rw [hM1', hwend]; omega)
          have hsucc := walkHeight_succ w hMlt; rw [hM1', hlast] at hsucc
          refine ⟨isPosMeander_iff.mpr fun j hj1 hj2 ↦ ?_, ?_⟩
          · rw [walkHeight_castWalkLen, show j = 1 + (j - 1) by omega,
              walkHeight_appendWalk_right _ _ (by omega), hw_up, walkHeight_takeWalk _ w (by omega)]
            exact hwpos (j - 1) (by omega)
          · rw [walkHeight_castWalkLen]; conv_lhs => rhs; rw [← hM1]
            rw [walkHeight_appendWalk_right _ _ le_rfl, hw_up, walkHeight_takeWalk _ w le_rfl]
            omega⟩
      invFun := fun ⟨w', hw', hw'end⟩ ↦
        ⟨castWalkLen hM1' (appendWalk (dropWalk 1 hK w') (singleDownWalk p q)), by
          obtain ⟨hstep0, hw'1⟩ := first_step_eq_p_of_isPosMeander hq hK hw'
          refine ⟨by omega, fun j hj ↦ ?_, ?_⟩
          · rw [walkHeight_castWalkLen, walkHeight_appendWalk_left _ _ (by omega),
              walkHeight_dropWalk hK w' (by omega), hw'1]
            have := isPosMeander_iff.mp hw' (1 + j) (by omega) (by omega); linarith
          · rw [walkHeight_castWalkLen]; conv_lhs => rhs; rhs; rw [← hM1']
            rw [walkHeight_appendWalk_right _ _ le_rfl, walkHeight_dropWalk hK w' le_rfl, hw_dn,
              hw'1, show 1 + (K - 1) = K by omega, hw'end]; omega⟩
      left_inv := fun ⟨w, _, hwpos, hwend⟩ ↦ Subtype.ext (JumpWalk.ext fun ⟨t, ht⟩ ↦ by
        have hlast := step_eq_neg_q_of_pos_le hp hMlt (hwpos M hMlt) (by rw [hM1', hwend]; omega)
        change (if h1 : t < M then if h2 : 1 + t < 1 then _ else w.1 ⟨1 + t - 1, _⟩
          else -(q : ℤ)) = w.1 ⟨t, ht⟩
        split_ifs with h1 h2
        · exfalso; omega
        · exact congrArg w.1 (Fin.ext (by dsimp; omega))
        · exact hlast.symm.trans (congrArg w.1 (Fin.ext (by dsimp; omega))))
      right_inv := fun ⟨w', hw', _⟩ ↦ Subtype.ext (JumpWalk.ext fun ⟨t, ht⟩ ↦ by
        obtain ⟨hstep0, _⟩ := first_step_eq_p_of_isPosMeander hq hK hw'
        change (if h1 : t < 1 then (p : ℤ) else if h2 : t - 1 < K - 1 then w'.1 ⟨1 + (t - 1), _⟩
          else _) = w'.1 ⟨t, ht⟩
        split_ifs with h1 h2
        · exact hstep0.symm.trans (congrArg w'.1 (Fin.ext (by dsimp; omega)))
        · exact congrArg w'.1 (Fin.ext (by dsimp; omega))
        · exfalso; omega) }
  rw [firstEntryCount_def, posMeanderCount_def, Fintype.card_congr heq]

/-- Step-count equation `(p + q) * upSteps w = q * K - p - s` for any walk starting at `p` and
landing at `-s` after `K` steps. -/
theorem firstEntry_upSteps_eq {p q K s : ℕ} (hp : 0 < p) (hq : 0 < q) (w : JumpWalk p q K)
    (hw : (p : ℤ) + walkHeight w K = -(s : ℤ)) :
    ((p + q : ℕ) : ℤ) * (upSteps w : ℤ) = (q : ℤ) * (K : ℤ) - (p : ℤ) - (s : ℤ) := by
  have hsum : (upSteps w : ℤ) + (downSteps w : ℤ) = (K : ℤ) := by
    exact_mod_cast upSteps_add_downSteps hp hq w
  rw [walkHeight_end_eq hp hq w] at hw; push_cast; nlinarith

/-- If no `u ≤ K` satisfies `(p + q) * u = q * K - p - s`, then `firstEntryCount p q K s = 0`. -/
theorem firstEntryCount_eq_zero_of_not_exists {p q K s : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : ¬ ∃ u ≤ K, ((p + q : ℕ) : ℤ) * (u : ℤ) = (q : ℤ) * (K : ℤ) - (p : ℤ) - (s : ℤ)) :
    firstEntryCount p q K s = 0 := by
  rw [firstEntryCount_def, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨w, _, _, hwend⟩ ↦ h ⟨upSteps w, ?_, firstEntry_upSteps_eq hp hq w hwend⟩⟩
  have := upSteps_add_downSteps hp hq w; omega

/-! ### Marked Positive Meanders via Cyclic Rotation -/

/-- Smallest cumulative height `min_{1 ≤ j ≤ K} H_j` coerced to `ℕ` (`0` when `K = 0` or when
`w` is not a positive meander). -/
@[expose] def minPostHeight {p q K : ℕ} (w : JumpWalk p q K) : ℕ :=
  if hK : 1 ≤ K then
    (((Finset.Icc 1 K).image (walkHeight w)).min'
      (Finset.image_nonempty.mpr (Finset.nonempty_Icc.mpr hK))).toNat
  else 0
/-- Definitional characterization of `minPostHeight`. -/
theorem minPostHeight_def {p q K : ℕ} (w : JumpWalk p q K) :
    minPostHeight w = if hK : 1 ≤ K then
      (((Finset.Icc 1 K).image (walkHeight w)).min'
        (Finset.image_nonempty.mpr (Finset.nonempty_Icc.mpr hK))).toNat
    else 0 := rfl

private theorem minPostHeight_eq_zero_of_not_isPosMeander {p q K : ℕ} (w : JumpWalk p q K)
    (hw : ¬ IsPosMeander w) : minPostHeight w = 0 := by
  rw [minPostHeight_def]; split_ifs with hK
  · rw [isPosMeander_iff] at hw; push Not at hw; obtain ⟨j, hj1, hj2, hjle⟩ := hw
    exact Int.toNat_of_nonpos (le_trans
      (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj2⟩, rfl⟩)) hjle)
  · rfl

/-- Type of marked positive meanders of length `K` ending at height `r`: pairs `(w, j)` with
`j ∈ Fin (minPostHeight w)`. -/
@[expose] def MarkedPosMeander (p q K r : ℕ) : Type :=
  Σ w : { w : JumpWalk p q K // IsPosMeander w ∧ walkHeight w K = (r : ℤ) }, Fin (minPostHeight w.1)
/-- Computable `Fintype` instance on `MarkedPosMeander p q K r`. -/
instance instFintypeMarkedPosMeander (p q K r : ℕ) : Fintype (MarkedPosMeander p q K r) :=
  inferInstanceAs (Fintype (Σ w : { w : JumpWalk p q K //
    IsPosMeander w ∧ walkHeight w K = (r : ℤ) }, Fin (minPostHeight w.1)))

private def rotateFinEquiv {K : ℕ} (c : Fin K) : Fin K ≃ Fin K where
  toFun i := ⟨(c.1 + i.1) % K, Nat.mod_lt _ (by have := c.2; omega)⟩
  invFun i := ⟨(K - c.1 + i.1) % K, Nat.mod_lt _ (by have := c.2; omega)⟩
  left_inv i := Fin.ext (by
    have hc := c.2; have hi := i.2; dsimp
    rcases lt_or_ge (c.1 + i.1) K with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, show K - c.1 + (c.1 + i.1) = K + i.1 by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hi]
    · have hmod : (c.1 + i.1) % K = c.1 + i.1 - K := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show K - c.1 + (c.1 + i.1 - K) = i.1 by omega, Nat.mod_eq_of_lt hi])
  right_inv i := Fin.ext (by
    have hc := c.2; have hi := i.2; dsimp
    rcases lt_or_ge (K - c.1 + i.1) K with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, show c.1 + (K - c.1 + i.1) = K + i.1 by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hi]
    · have hmod : (K - c.1 + i.1) % K = K - c.1 + i.1 - K := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show c.1 + (K - c.1 + i.1 - K) = i.1 by omega, Nat.mod_eq_of_lt hi])

private def rotateWalk {p q K : ℕ} (c : Fin K) (w : JumpWalk p q K) : JumpWalk p q K :=
  ⟨fun i ↦ w.1 (rotateFinEquiv c i), fun i ↦ w.2 (rotateFinEquiv c i)⟩
private def rotateWalkEquiv {p q K : ℕ} (c : Fin K) : JumpWalk p q K ≃ JumpWalk p q K where
  toFun := rotateWalk c
  invFun w := ⟨fun k ↦ w.1 ((rotateFinEquiv c).symm k), fun k ↦ w.2 ((rotateFinEquiv c).symm k)⟩
  left_inv w := JumpWalk.ext fun i ↦ congrArg w.1 ((rotateFinEquiv c).apply_symm_apply i)
  right_inv w := JumpWalk.ext fun i ↦ congrArg w.1 ((rotateFinEquiv c).symm_apply_apply i)
@[simp] private theorem rotateWalkEquiv_apply {p q K : ℕ} (c : Fin K) (w : JumpWalk p q K) :
    rotateWalkEquiv c w = rotateWalk c w := rfl
private theorem walkHeight_rotateWalk_end {p q K : ℕ} (c : Fin K) (w : JumpWalk p q K) :
    walkHeight (rotateWalk c w) K = walkHeight w K := by
  rw [walkHeight_end, walkHeight_end]; exact Equiv.sum_comp (rotateFinEquiv c) w.1

private def extHeight {p q K : ℕ} (w : JumpWalk p q K) (m : ℕ) : ℤ :=
  ((m / K : ℕ) : ℤ) * walkHeight w K + walkHeight w (m % K)

private theorem extHeight_succ {p q K : ℕ} (hK : 1 ≤ K) (w : JumpWalk p q K) (m : ℕ) :
    extHeight w (m + 1) = extHeight w m + w.1 ⟨m % K, Nat.mod_lt m hK⟩ := by
  have hlt : m % K < K := Nat.mod_lt m hK
  have hdm : K * (m / K) + m % K = m := Nat.div_add_mod m K
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
  · have heq' : m % K + 1 = K := heq
    have hm1 : m + 1 = K * (m / K + 1) := by linarith
    have hdiv : (m + 1) / K = m / K + 1 := by rw [hm1, mul_comm, Nat.mul_div_cancel _ hK]
    have hmod : (m + 1) % K = 0 := by rw [hm1, Nat.mul_mod_right]
    have hwh := walkHeight_succ w hlt; rw [heq'] at hwh
    simp only [extHeight, hdiv, hmod, walkHeight_zero, add_zero]; push_cast; linarith
  · have hm1 : m + 1 = (m % K + 1) + K * (m / K) := by linarith
    have hdiv : (m + 1) / K = m / K := by
      rw [hm1, Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hlt', zero_add]
    have hmod : (m + 1) % K = m % K + 1 := by
      rw [hm1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
    simp only [extHeight, hdiv, hmod, walkHeight_succ w hlt]; ring

private theorem walkHeight_rotateWalk_eq {p q K : ℕ} (hK : 1 ≤ K) (c : Fin K) (w : JumpWalk p q K)
    {j : ℕ} (hj : j ≤ K) :
    walkHeight (rotateWalk c w) j = extHeight w (c.1 + j) - extHeight w c.1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjlt : j < K := Nat.lt_of_succ_le hj
    rw [walkHeight_succ _ hjlt, ih (le_of_lt hjlt), Nat.add_succ, extHeight_succ hK w (c.1 + j)]
    dsimp [rotateWalk, rotateFinEquiv]; ring

private theorem extHeight_add_len {p q K : ℕ} (hK : 1 ≤ K) (w : JumpWalk p q K) (m : ℕ) :
    extHeight w (m + K) = extHeight w m + walkHeight w K := by
  simp only [extHeight, Nat.add_div_right m hK, Nat.add_mod_right]; push_cast; ring

private theorem sum_minPostHeight_rotateWalk {p q K r : ℕ} (hK : 1 ≤ K) (w : JumpWalk p q K)
    (hwr : walkHeight w K = (r : ℤ)) :
    ∑ c : Fin K, minPostHeight (rotateWalk c w) = r := by
  let N : ℕ → ℤ := fun m ↦
    ((Finset.range K).image (fun j ↦ extHeight w (m + j))).min' (by simp; omega)
  have hN_le : ∀ m j, j < K → N m ≤ extHeight w (m + j) := fun m j hj ↦
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
  have hN_rec : ∀ m, N m = min (extHeight w m) (N (m + 1)) := fun m ↦ by
    refine le_antisymm (le_min (by simpa using hN_le m 0 hK) ?_) ?_
    · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hjK : j < K := Finset.mem_range.mp hj
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hjK) with hlt | heq
      · rw [show m + 1 + j = m + (j + 1) by omega]; exact hN_le m (j + 1) hlt
      · rw [show m + 1 + j = m + K by omega, extHeight_add_len hK w m, hwr]
        have h0 := hN_le m 0 hK; simp only [add_zero] at h0; linarith
    · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp
      · refine le_trans (min_le_right _ _) ?_
        have h1 := hN_le (m + 1) (j - 1) (by have := Finset.mem_range.mp hj; omega)
        rwa [show m + 1 + (j - 1) = m + j by omega] at h1
  have hstep_eq : ∀ c : Fin K,
      (minPostHeight (rotateWalk c w) : ℤ) = N (c.1 + 1) - N c.1 := fun c ↦ by
    have hmin_rot : ((Finset.Icc 1 K).image (walkHeight (rotateWalk c w))).min'
        (Finset.image_nonempty.mpr (Finset.nonempty_Icc.mpr hK)) =
        N (c.1 + 1) - extHeight w c.1 := by
      refine le_antisymm (le_sub_iff_add_le.mpr (Finset.le_min' _ _ _ fun y hy ↦ ?_))
        (Finset.le_min' _ _ _ fun y hy ↦ ?_)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        have hjK : j < K := Finset.mem_range.mp hj
        have hm := Finset.min'_le ((Finset.Icc 1 K).image (walkHeight (rotateWalk c w)))
          (walkHeight (rotateWalk c w) (j + 1))
          (Finset.mem_image.mpr ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
        have hrot_eq := walkHeight_rotateWalk_eq hK c w (by omega : j + 1 ≤ K)
        rw [show c.1 + 1 + j = c.1 + (j + 1) by omega]; linarith
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
        rw [walkHeight_rotateWalk_eq hK c w hj2]
        have h1 := hN_le (c.1 + 1) (j - 1) (by omega)
        rw [show c.1 + 1 + (j - 1) = c.1 + j by omega] at h1; linarith
    simp only [minPostHeight_def, hK, ↓reduceDIte]; rw [hmin_rot, hN_rec c.1]
    rcases le_or_gt (extHeight w c.1) (N (c.1 + 1)) with hle | hgt
    · rw [min_eq_left hle, Int.toNat_of_nonneg (by linarith)]
    · rw [min_eq_right (le_of_lt hgt), Int.toNat_of_nonpos (by linarith)]; omega
  have hNK : N K = N 0 + (r : ℤ) := by
    refine le_antisymm ?_ (Finset.le_min' _ _ _ fun y hy ↦ ?_)
    · have hsub : N K - (r : ℤ) ≤ N 0 := Finset.le_min' _ _ _ fun y hy ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        have h1 := hN_le K j (Finset.mem_range.mp hj)
        have h2 := extHeight_add_len hK w j; rw [zero_add]; rw [add_comm, hwr] at h2; linarith
      linarith
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have h1 := hN_le 0 j (Finset.mem_range.mp hj)
      have h2 := extHeight_add_len hK w j; rw [zero_add] at h1; rw [add_comm, hwr] at h2; linarith
  have hsumZ : (∑ c : Fin K, (minPostHeight (rotateWalk c w) : ℤ)) = (r : ℤ) := by
    rw [Finset.sum_congr rfl fun c _ ↦ hstep_eq c, Fin.sum_univ_eq_sum_range
      (fun m ↦ N (m + 1) - N m) K, Finset.sum_range_sub (fun m ↦ N m) K, hNK]; ring
  exact_mod_cast hsumZ

/-- Cyclic rotation enumeration of marked positive meanders:
`K * Fintype.card (MarkedPosMeander p q K r) = r * unrestrictedWalkCount p q K r`. -/
theorem mul_card_markedPosMeander_eq (p q K r : ℕ) :
    K * Fintype.card (MarkedPosMeander p q K r) = r * unrestrictedWalkCount p q K (r : ℤ) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [Nat.zero_mul]; rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · have hz : unrestrictedWalkCount p q 0 (r : ℤ) = 0 := by
        rw [unrestrictedWalkCount_def, Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨w, hw⟩ ↦ by rw [walkHeight_zero] at hw; omega⟩
      rw [hz, Nat.mul_zero]
  · have hcard : Fintype.card (MarkedPosMeander p q K r) =
        ∑ w : { w : JumpWalk p q K // walkHeight w K = (r : ℤ) }, minPostHeight w.1 := by
      have hsig : Fintype.card (MarkedPosMeander p q K r) =
          ∑ w : { w : JumpWalk p q K // IsPosMeander w ∧ walkHeight w K = (r : ℤ) },
            minPostHeight w.1 := by erw [Fintype.card_sigma]; simp [Fintype.card_fin]
      rw [hsig]; symm
      refine Finset.sum_bij_ne_zero (fun w _ hne ↦ ⟨w.1, ⟨?_, w.2⟩⟩)
        (fun _ _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun w _ hw ↦ ⟨⟨w.1, w.2.2⟩, Finset.mem_univ _, hw, rfl⟩) (fun _ _ _ ↦ rfl)
      by_contra hnot; exact hne (minPostHeight_eq_zero_of_not_isPosMeander _ hnot)
    rw [hcard]
    have hrot_sum : ∀ c : Fin K,
        (∑ w : { w : JumpWalk p q K // walkHeight w K = (r : ℤ) },
          minPostHeight (rotateWalk c w.1)) =
        ∑ w : { w : JumpWalk p q K // walkHeight w K = (r : ℤ) }, minPostHeight w.1 := fun c ↦ by
      let ec : { w : JumpWalk p q K // walkHeight w K = (r : ℤ) } ≃
          { w : JumpWalk p q K // walkHeight w K = (r : ℤ) } :=
        (rotateWalkEquiv c).subtypeEquiv fun w ↦ by
          rw [rotateWalkEquiv_apply, walkHeight_rotateWalk_end]
      exact Equiv.sum_comp ec (fun w ↦ minPostHeight w.1)
    calc K * ∑ w : { w : JumpWalk p q K // walkHeight w K = (r : ℤ) }, minPostHeight w.1
        = ∑ c : Fin K, ∑ w : { w : JumpWalk p q K // walkHeight w K = (r : ℤ) },
            minPostHeight (rotateWalk c w.1) := by simp [hrot_sum]
      _ = ∑ w : { w : JumpWalk p q K // walkHeight w K = (r : ℤ) },
            ∑ c : Fin K, minPostHeight (rotateWalk c w.1) := Finset.sum_comm
      _ = ∑ _ : { w : JumpWalk p q K // walkHeight w K = (r : ℤ) }, r :=
          Finset.sum_congr rfl fun w _ ↦ sum_minPostHeight_rotateWalk hK w.1 w.2
      _ = r * unrestrictedWalkCount p q K (r : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, ← unrestrictedWalkCount_def, smul_eq_mul,
            mul_comm]

/-! ### Concrete Benchmarks and Figure Verifications -/

/-- For jumps `+4, -3`, length `K = 4`, and endpoint `r = 2`, there are `3` marked positive
meanders (`(0, 4, 8, 5, 2)` with `2` markings and `(0, 4, 1, 5, 2)` with `1` marking). -/
theorem card_markedPosMeander_4_3_4_2 : Fintype.card (MarkedPosMeander 4 3 4 2) = 3 := by
  have h := mul_card_markedPosMeander_eq 4 3 4 2
  have hunr : unrestrictedWalkCount 4 3 4 ((2 : ℕ) : ℤ) = 6 :=
    (unrestrictedWalkCount_eq_choose (u := 2) (d := 2) (by decide) (by decide) rfl rfl).trans
      (by decide)
  rw [hunr] at h; omega


/-- Length-`25` walk with jumps `+4, -3` reaching global minimum `η = -4` first at step `6` and
last at step `20`, ending at height `2`. -/
def fig3Walk : JumpWalk 4 3 25 :=
  ⟨fun i ↦ if i.1 ∈ ({0, 2, 6, 8, 10, 13, 14, 17, 20, 22, 24} : Finset ℕ) then 4 else -3,
   fun _ ↦ by dsimp only; split_ifs <;> simp⟩
/-- Verification of the global-minimum split parameters `(η = -4, i = 6, j = 20, m = 14)` on
`fig3Walk`. -/
theorem fig3Walk_spec :
    minWalkHeight fig3Walk = -4 ∧ firstMinIdx fig3Walk = 6 ∧ lastMinIdx fig3Walk = 20 ∧
      walkHeight fig3Walk 25 = 2 ∧ (splitWalkMinEquiv 4 3 25 fig3Walk).1.1 = (6, 14) := by
  rw [splitWalkMinEquiv_fst]; decide

end Papers.arxiv_2610_26596

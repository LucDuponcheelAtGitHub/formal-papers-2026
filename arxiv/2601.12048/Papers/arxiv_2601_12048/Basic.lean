module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pooneh Afsharijoo, Pedro D. González
   Pérez, Hussein Mourtada, "Partition identities associated with $A_r$-Surface singularities",
   arXiv:2601.12048, https://arxiv.org/abs/2601.12048. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.WeightedPartition
public import PaperLib.RingTheory.HabiroRing.QAnalogue

import Mathlib.Data.List.Sort

/-!
# Partition Classes and Generating Series for $A_r$ Surface Singularities

Core combinatorial definitions, partition classes, equivalence lemmas, and formal $q$-series for
`arXiv:2601.12048` (*Partition identities associated with $A_r$ Surface singularities*, Pooneh
Afsharijoo, Pedro D. González Pérez, Hussein Mourtada).

## Main declarations

- Ordinary Gordon & Durfee partition classes (`Nat.Partition n`):
  - `descParts`, `ascParts`, `isGordonB`, `B_card`, `b_card`, `isGordonA`, `A_card`.
  - `peelDurfee`, `isDurfeeSteps`, `isDurfeeD`, `D_card`, `d_card`.
  - `peelAfsharijoo`, `isAfsharijooSteps`, `isAfsharijooC`, `C_card`, `c_card`,
    `isAfsharijooC_iff_isDurfeeD`, `C_card_eq_D_card`, `c_card_eq_d_card`.
  - `isG`, `G_card`.
- Three-colored partitions (`ThreeColoredPartition n`) and $\mathcal{F}_r$:
  - `ThreeColoredPartition`, `ThreeColoredPartition.lenBlack`, `ThreeColoredPartition.lenRed`,
    `ThreeColoredPartition.lenGreen`, `ThreeColoredPartition.smallestBlack`,
    `ThreeColoredPartition.kthSmallestRed`, `ThreeColoredPartition.greenOnes`.
  - `inF_intro`, `isType1`, `isType2`, `isType3a`, `isType3b`, `isType3`, `isType4a`, `isType4b`,
    `isType4`, `inF`, `inF_intro_iff_inF`, `F_card`, `F_card_eq_sum_types`.
  - `twoThreeColorWeight`, `twoThreeColorCount`.
- Formal $q$-series (`R⟦X⟧`):
  - `H_series`, `G_r_series`, `qPoch_series`, `qPoch_unit`, `P_le_series`, `S1_series`, `S2_series`,
    `S3a_series`, `S3b_series`, `S3_series`, `S4a_series`, `S4b_series`, `F_r_series`,
    `G_rl_series`, `X_m_series`.

## Source correspondence

- `Afsharijoo_Gonzalez_Mourtada_Pune_v3.tex` (`arXiv:2601.12048`):
  - Section 1: ordinary partitions, Gordon's sets
    $\mathcal{B}_{r,i}(n)$ and $\mathcal{A}_{r,i}(n)$, $3$-colored partitions, and the introduction
    definition of $\mathcal{F}_r(n)$.
  - Section 2: disjoint four-type reformulation of $\mathcal{F}_r(n)$
    and formal generating series $\mathbf{H}$, $\mathbf{G}_r$, $S_1$, $S_2$.
  - Section 3 (, , Figure `\ref{fig-1}`): $P_{\le k}$, successive
    horizontal Durfee rectangles and Durfee squares $\mathcal{D}_{r,i}(n)$, Afsharijoo's companion
    set $\mathcal{C}_{r,i}(n)$, fixed-length counts $b_{r,i}(m,n), c_{r,i}(m,n), d_{r,i}(m,n)$,
    green-restricted sets $\mathcal{G}_{r,\ell}(n)$, and $X_m$.
  - Section 4: formal
    series $S_{3,a}, S_{3,b}, S_3, S_{4,a}, S_{4,b}$ and generating series of $F_r(n)$.

## Formalization Notes

See `README.md#formalization-notes` for full formalization notes. None in the definitions of
this file.
-/

@[expose] public section

namespace Papers.arxiv_2601_12048

open scoped Finset PowerSeries

/-! ### 1. Sorted part lists and Gordon's partition classes -/

/-- Non-increasing sorted list $(\lambda_1 \ge \dots \ge \lambda_s)$ of parts of an integer
partition $\lambda \vdash n$. -/
def descParts {n : ℕ} (p : n.Partition) : List ℕ :=
  p.parts.sort (· ≥ ·)

theorem descParts_def {n : ℕ} (p : n.Partition) :
    descParts p = p.parts.sort (· ≥ ·) := rfl

/-- Non-decreasing sorted list $(\mu_1 \le \dots \le \mu_s)$ of parts of an integer partition
$\lambda \vdash n$. -/
def ascParts {n : ℕ} (p : n.Partition) : List ℕ :=
  p.parts.sort (· ≤ ·)

theorem ascParts_def {n : ℕ} (p : n.Partition) :
    ascParts p = p.parts.sort (· ≤ ·) := rfl

@[simp]
theorem length_descParts {n : ℕ} (p : n.Partition) :
    (descParts p).length = p.parts.card :=
  Multiset.length_sort _

@[simp]
theorem length_ascParts {n : ℕ} (p : n.Partition) :
    (ascParts p).length = p.parts.card :=
  Multiset.length_sort _

@[simp]
theorem sum_descParts {n : ℕ} (p : n.Partition) :
    (descParts p).sum = n := by
  simp [descParts_def]

@[simp]
theorem sum_ascParts {n : ℕ} (p : n.Partition) :
    (ascParts p).sum = n := by
  rw [ascParts_def, ← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]

theorem mem_descParts_iff {n : ℕ} {p : n.Partition} {x : ℕ} :
    x ∈ descParts p ↔ x ∈ p.parts :=
  Multiset.mem_sort _

theorem mem_ascParts_iff {n : ℕ} {p : n.Partition} {x : ℕ} :
    x ∈ ascParts p ↔ x ∈ p.parts :=
  Multiset.mem_sort _

theorem pos_of_mem_descParts {n : ℕ} {p : n.Partition} {x : ℕ} (hx : x ∈ descParts p) :
    0 < x :=
  p.parts_pos (mem_descParts_iff.mp hx)

theorem pos_of_mem_ascParts {n : ℕ} {p : n.Partition} {x : ℕ} (hx : x ∈ ascParts p) :
    0 < x :=
  p.parts_pos (mem_ascParts_iff.mp hx)

theorem pairwise_ge_descParts {n : ℕ} (p : n.Partition) :
    (descParts p).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort p.parts (· ≥ ·)

theorem pairwise_le_ascParts {n : ℕ} (p : n.Partition) :
    (ascParts p).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort p.parts (· ≤ ·)

@[simp]
theorem count_descParts {n : ℕ} (p : n.Partition) (x : ℕ) :
    (descParts p).count x = p.parts.count x := by
  rw [descParts_def, ← Multiset.coe_count, Multiset.sort_eq]

@[simp]
theorem count_ascParts {n : ℕ} (p : n.Partition) (x : ℕ) :
    (ascParts p).count x = p.parts.count x := by
  rw [ascParts_def, ← Multiset.coe_count, Multiset.sort_eq]

private theorem sorted_ge_reverse_eq_sorted_le (m : Multiset ℕ) :
    (m.sort (· ≥ ·)).reverse = m.sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·))
    (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h1 h2) ?_ ?_ ?_
  · rw [List.pairwise_reverse]
    exact (Multiset.pairwise_sort m (· ≥ ·)).imp fun h ↦ h
  · exact Multiset.pairwise_sort m (· ≤ ·)
  · rw [List.perm_iff_count]
    intro a
    rw [List.count_reverse, ← Multiset.coe_count, ← Multiset.coe_count,
      Multiset.sort_eq, Multiset.sort_eq]

theorem descParts_reverse {n : ℕ} (p : n.Partition) :
    (descParts p).reverse = ascParts p :=
  sorted_ge_reverse_eq_sorted_le p.parts

theorem ascParts_reverse {n : ℕ} (p : n.Partition) :
    (ascParts p).reverse = descParts p := by
  rw [← descParts_reverse, List.reverse_reverse]

/-- Gordon's difference-and-initial condition on a non-increasing list $l = (\lambda_1, \dots,
\lambda_s)$: $\lambda_j - \lambda_{j + r - 1} \ge 2$ whenever $j + r - 1 < s$, and the number of
parts equal to $1$ is at most $i - 1$ (so $0$ when $i = 0$). -/
def isGordonList (r i : ℕ) (l : List ℕ) : Prop :=
  l.count 1 < i ∧ ∀ j : ℕ, (hj : j + (r - 1) < l.length) →
    l[j + (r - 1)]'hj + 2 ≤ l[j]'(by omega)

theorem isGordonList_iff {r i : ℕ} {l : List ℕ} :
    isGordonList r i l ↔
      l.count 1 < i ∧ ∀ j : ℕ, (hj : j + (r - 1) < l.length) →
        l[j + (r - 1)]'hj + 2 ≤ l[j]'(by omega) := Iff.rfl

instance instDecidableIsGordonList (r i : ℕ) (l : List ℕ) : Decidable (isGordonList r i l) := by
  rw [isGordonList_iff]
  have hiff : (∀ j : ℕ, (hj : j + (r - 1) < l.length) →
      l[j + (r - 1)]'hj + 2 ≤ l[j]'(by omega)) ↔
      ∀ j : Fin (l.length - (r - 1)),
        l[j.1 + (r - 1)]'(by omega) + 2 ≤ l[j.1]'(by omega) :=
    ⟨fun h j ↦ h j.1 (by omega), fun h j hj ↦ h ⟨j, by omega⟩⟩
  exact decidable_of_iff' (_ ∧ _) (and_congr_right' hiff)

/-- Membership in Gordon's partition class $\mathcal{B}_{r,i}(n)$: $\lambda_{j} - \lambda_{j+r-1}
\ge 2$ for all valid indices and at most $i - 1$ parts equal to $1$. -/
def isGordonB (r i : ℕ) {n : ℕ} (p : n.Partition) : Prop :=
  isGordonList r i (descParts p)

theorem isGordonB_iff {r i n : ℕ} {p : n.Partition} :
    isGordonB r i p ↔ isGordonList r i (descParts p) := Iff.rfl

instance instDecidableIsGordonB (r i n : ℕ) (p : n.Partition) : Decidable (isGordonB r i p) :=
  inferInstanceAs (Decidable (isGordonList r i (descParts p)))

@[simp]
theorem not_isGordonB_zero (r : ℕ) {n : ℕ} (p : n.Partition) : ¬ isGordonB r 0 p := by
  simp [isGordonB_iff, isGordonList_iff]

/-- Cardinality $B_{r,i}(n) = |\mathcal{B}_{r,i}(n)|$ of Gordon's difference-condition partitions of
$n$. -/
def B_card (r i n : ℕ) : ℕ :=
  #{p : n.Partition | isGordonB r i p}

theorem B_card_def (r i n : ℕ) :
    B_card r i n = #{p : n.Partition | isGordonB r i p} := rfl

/-- Fixed-length Gordon count $b_{r,i}(m,n)$: number of partitions in $\mathcal{B}_{r,i}(n)$ with
exactly $m$ parts (satisfying $b_{r,0}(m,n) = 0$). -/
def b_card (r i m n : ℕ) : ℕ :=
  #{p : n.Partition | isGordonB r i p ∧ p.parts.card = m}

theorem b_card_def (r i m n : ℕ) :
    b_card r i m n = #{p : n.Partition | isGordonB r i p ∧ p.parts.card = m} := rfl

@[simp]
theorem b_card_zero_i (r m n : ℕ) : b_card r 0 m n = 0 := by
  simp [b_card_def]

/-- Congruence condition defining Gordon's modular partition class $\mathcal{A}_{r,i}(n)$: every
part $x$ satisfies $x \not\equiv 0, \pm i \pmod{2r + 1}$. -/
def isGordonAMod (r i x : ℕ) : Prop :=
  let M := 2 * r + 1
  x % M ≠ 0 ∧ x % M ≠ i % M ∧ x % M ≠ (M - i % M) % M

instance instDecidableIsGordonAMod (r i x : ℕ) : Decidable (isGordonAMod r i x) := by
  unfold isGordonAMod; infer_instance

/-- Membership in Gordon's congruence partition class $\mathcal{A}_{r,i}(n)$: partitions of $n$ into
parts $\not\equiv 0, \pm i \pmod{2r + 1}$. -/
def isGordonA (r i : ℕ) {n : ℕ} (p : n.Partition) : Prop :=
  ∀ x ∈ p.parts, isGordonAMod r i x

theorem isGordonA_iff {r i n : ℕ} {p : n.Partition} :
    isGordonA r i p ↔ ∀ x ∈ p.parts, isGordonAMod r i x := Iff.rfl

instance instDecidableIsGordonA (r i n : ℕ) (p : n.Partition) : Decidable (isGordonA r i p) := by
  unfold isGordonA; infer_instance

/-- Cardinality $A_{r,i}(n) = |\mathcal{A}_{r,i}(n)|$ of Gordon's congruence-condition partitions
of $n$. -/
def A_card (r i n : ℕ) : ℕ :=
  #{p : n.Partition | isGordonA r i p}

theorem A_card_def (r i n : ℕ) :
    A_card r i n = #{p : n.Partition | isGordonA r i p} := rfl

/-! ### 2. Successive Durfee rectangles/squares $\mathcal{D}_{r,i}$ and
Afsharijoo's $\mathcal{C}_{r,i}$ -/

/-- Peel one top-left Durfee block of shift `offset` (`offset = 1` for a $d \times d$ Durfee
square, `offset = 2` for a $(d - 1) \times d$ horizontal Durfee rectangle) from a non-increasing
part list `l`, returning the remaining parts below the block. -/
def peelDurfee (offset : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if offset ≤ x then peelDurfee (offset + 1) xs else x :: xs

@[simp]
theorem peelDurfee_nil (offset : ℕ) : peelDurfee offset [] = [] := rfl

theorem peelDurfee_cons (offset x : ℕ) (xs : List ℕ) :
    peelDurfee offset (x :: xs) =
      if offset ≤ x then peelDurfee (offset + 1) xs else x :: xs := rfl

/-- Number of top rows removed by `peelDurfee offset l`. -/
def peelDurfeeCount (offset : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => if offset ≤ x then 1 + peelDurfeeCount (offset + 1) xs else 0

@[simp]
theorem peelDurfeeCount_nil (offset : ℕ) : peelDurfeeCount offset [] = 0 := rfl

theorem peelDurfeeCount_cons (offset x : ℕ) (xs : List ℕ) :
    peelDurfeeCount offset (x :: xs) =
      if offset ≤ x then 1 + peelDurfeeCount (offset + 1) xs else 0 := rfl

theorem peelDurfee_eq_drop (offset : ℕ) (l : List ℕ) :
    peelDurfee offset l = l.drop (peelDurfeeCount offset l) := by
  induction l generalizing offset with
  | nil => simp
  | cons x xs ih =>
    rw [peelDurfee_cons, peelDurfeeCount_cons]
    split_ifs with hx
    · rw [ih, Nat.add_comm 1, List.drop_succ_cons]
    · simp

theorem peelDurfeeCount_le_length (offset : ℕ) (l : List ℕ) :
    peelDurfeeCount offset l ≤ l.length := by
  induction l generalizing offset with
  | nil => simp
  | cons x xs ih =>
    rw [peelDurfeeCount_cons]
    split_ifs
    · have := ih (offset + 1); simp only [List.length_cons]; omega
    · simp

theorem peelDurfeeCount_take_of_le {offset m : ℕ} {l : List ℕ}
    (hm : m ≤ peelDurfeeCount offset l) :
    peelDurfeeCount offset (l.take m) = m := by
  induction l generalizing offset m with
  | nil => simp at hm; simp [hm]
  | cons x xs ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [peelDurfeeCount_cons] at hm
      split_ifs at hm with hx
      · rw [List.take_succ_cons, peelDurfeeCount_cons]
        simp only [hx, ↓reduceIte]
        have := @ih (offset + 1) m (by omega)
        omega
      · omega

theorem peelDurfeeCount_take_of_gt {offset m : ℕ} {l : List ℕ}
    (hm : peelDurfeeCount offset l < m) :
    peelDurfeeCount offset (l.take m) = peelDurfeeCount offset l := by
  induction l generalizing offset m with
  | nil => simp
  | cons x xs ih =>
    cases m with
    | zero => simp at hm
    | succ m =>
      rw [peelDurfeeCount_cons] at hm
      rw [List.take_succ_cons, peelDurfeeCount_cons, peelDurfeeCount_cons]
      split_ifs at hm ⊢ with hx
      · rw [ih (by omega)]
      · rfl

theorem peelDurfeeCount_take (offset m : ℕ) (l : List ℕ) :
    peelDurfeeCount offset (l.take m) = min m (peelDurfeeCount offset l) := by
  rcases le_or_gt m (peelDurfeeCount offset l) with h | h
  · rw [peelDurfeeCount_take_of_le h, min_eq_left h]
  · rw [peelDurfeeCount_take_of_gt h, min_eq_right h.le]

theorem peelDurfee_take (offset m : ℕ) (l : List ℕ) :
    peelDurfee offset (l.take m) = (peelDurfee offset l).take (m - peelDurfeeCount offset l) := by
  rcases le_or_gt m (peelDurfeeCount offset l) with h | h
  · have hsub : m - peelDurfeeCount offset l = 0 := by omega
    rw [hsub, List.take_zero, peelDurfee_eq_drop, peelDurfeeCount_take_of_le h, List.drop_take]
    simp
  · rw [peelDurfee_eq_drop, peelDurfee_eq_drop, peelDurfeeCount_take_of_gt h, List.take_drop]
    have hadd : peelDurfeeCount offset l + (m - peelDurfeeCount offset l) = m := by omega
    rw [hadd]

/-- Iteratively peel `k` horizontal Durfee rectangles (`offset = 2`) followed by `s` Durfee
squares (`offset = 1`) from a non-increasing list `l`. -/
def peelDurfeeSteps : ℕ → ℕ → List ℕ → List ℕ
  | k + 1, s, l => peelDurfeeSteps k s (peelDurfee 2 l)
  | 0, s + 1, l => peelDurfeeSteps 0 s (peelDurfee 1 l)
  | 0, 0, l => l

@[simp]
theorem peelDurfeeSteps_zero_zero (l : List ℕ) : peelDurfeeSteps 0 0 l = l := by
  simp [peelDurfeeSteps]

@[simp]
theorem peelDurfeeSteps_zero_succ (s : ℕ) (l : List ℕ) :
    peelDurfeeSteps 0 (s + 1) l = peelDurfeeSteps 0 s (peelDurfee 1 l) := by
  simp [peelDurfeeSteps]

@[simp]
theorem peelDurfeeSteps_succ_left (k s : ℕ) (l : List ℕ) :
    peelDurfeeSteps (k + 1) s l = peelDurfeeSteps k s (peelDurfee 2 l) := by
  simp [peelDurfeeSteps]

private theorem peelDurfeeSteps_length_le (k s : ℕ) (l : List ℕ) :
    (peelDurfeeSteps k s l).length ≤ l.length := by
  induction k generalizing s l with
  | zero =>
    induction s generalizing l with
    | zero => simp
    | succ s ih =>
      simp only [peelDurfeeSteps_zero_succ, peelDurfee_eq_drop]
      exact (ih _).trans (by simp)
  | succ k ih =>
    simp only [peelDurfeeSteps_succ_left, peelDurfee_eq_drop]
    exact (ih s _).trans (by simp)

theorem peelDurfeeSteps_take (k s m : ℕ) (l : List ℕ) :
    ∃ m' : ℕ, peelDurfeeSteps k s (l.take m) = (peelDurfeeSteps k s l).take m' ∧
      (m ≤ l.length →
        (peelDurfeeSteps k s (l.take m) = [] ↔ m ≤ l.length - (peelDurfeeSteps k s l).length)) := by
  induction k generalizing s m l with
  | zero =>
    induction s generalizing m l with
    | zero =>
      refine ⟨m, ?_, fun hm ↦ ?_⟩
      · simp
      · simp only [peelDurfeeSteps_zero_zero, List.take_eq_nil_iff]
        constructor
        · rintro (rfl | hlen)
          · omega
          · subst hlen; simp at hm; omega
        · intro hm0; exact Or.inl (by omega)
    | succ s ih =>
      simp only [peelDurfeeSteps_zero_succ]
      rw [peelDurfee_take]
      obtain ⟨m', heq, hiff⟩ := ih (m - peelDurfeeCount 1 l) (peelDurfee 1 l)
      refine ⟨m', heq, fun hm ↦ ?_⟩
      have hcnt : peelDurfeeCount 1 l ≤ l.length := peelDurfeeCount_le_length 1 l
      have hlen : (peelDurfee 1 l).length = l.length - peelDurfeeCount 1 l := by
        rw [peelDurfee_eq_drop, List.length_drop]
      have hlen2 : (peelDurfeeSteps 0 s (peelDurfee 1 l)).length ≤ (peelDurfee 1 l).length :=
        peelDurfeeSteps_length_le 0 s (peelDurfee 1 l)
      rw [hiff (by omega), hlen]
      omega
  | succ k ih =>
    simp only [peelDurfeeSteps_succ_left]
    rw [peelDurfee_take]
    obtain ⟨m', heq, hiff⟩ := ih s (m - peelDurfeeCount 2 l) (peelDurfee 2 l)
    refine ⟨m', heq, fun hm ↦ ?_⟩
    have hcnt : peelDurfeeCount 2 l ≤ l.length := peelDurfeeCount_le_length 2 l
    have hlen : (peelDurfee 2 l).length = l.length - peelDurfeeCount 2 l := by
      rw [peelDurfee_eq_drop, List.length_drop]
    have hlen2 : (peelDurfeeSteps k s (peelDurfee 2 l)).length ≤ (peelDurfee 2 l).length :=
      peelDurfeeSteps_length_le k s (peelDurfee 2 l)
    rw [hiff (by omega), hlen]
    omega

/-- Membership in $\mathcal{D}_{r,i}(n)$: partitions of $n$ with at most $r - i$ successive
horizontal Durfee rectangles followed by $i - 1$ Durfee squares and no parts remaining after the
last rectangle/square (allowing $1 \times 0$ empty horizontal rectangles on parts equal to $1$). -/
def isDurfeeD (r i : ℕ) {n : ℕ} (p : n.Partition) : Prop :=
  peelDurfeeSteps (r - i) (i - 1) (descParts p) = []

theorem isDurfeeD_iff {r i n : ℕ} {p : n.Partition} :
    isDurfeeD r i p ↔ peelDurfeeSteps (r - i) (i - 1) (descParts p) = [] := Iff.rfl

instance instDecidableIsDurfeeD (r i n : ℕ) (p : n.Partition) : Decidable (isDurfeeD r i p) := by
  unfold isDurfeeD; infer_instance

/-- Cardinality $D_{r,i}(n) = |\mathcal{D}_{r,i}(n)|$. -/
def D_card (r i n : ℕ) : ℕ :=
  #{p : n.Partition | isDurfeeD r i p}

theorem D_card_def (r i n : ℕ) :
    D_card r i n = #{p : n.Partition | isDurfeeD r i p} := rfl

/-- Fixed-length count $d_{r,i}(m,n)$ of partitions in $\mathcal{D}_{r,i}(n)$ with $m$ parts. -/
def d_card (r i m n : ℕ) : ℕ :=
  #{p : n.Partition | isDurfeeD r i p ∧ p.parts.card = m}

theorem d_card_def (r i m n : ℕ) :
    d_card r i m n = #{p : n.Partition | isDurfeeD r i p ∧ p.parts.card = m} := rfl

/-- Afsharijoo's block-elimination step on a non-decreasing part list `asc`: drop the `x - shift`
smallest parts where `x` is the current smallest part (`shift = 0` for square steps, `shift = 1`
for horizontal rectangle steps). -/
def peelAfsharijoo (shift : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x :: xs).drop (x - shift)

@[simp]
theorem peelAfsharijoo_nil (shift : ℕ) : peelAfsharijoo shift [] = [] := rfl

@[simp]
theorem peelAfsharijoo_cons (shift x : ℕ) (xs : List ℕ) :
    peelAfsharijoo shift (x :: xs) = (x :: xs).drop (x - shift) := rfl

/-- Iteratively apply `s` square-type Afsharijoo steps (`shift = 0`) followed by `k`
rectangle-type steps (`shift = 1`) to a non-decreasing part list `asc`. -/
def peelAfsharijooSteps : ℕ → ℕ → List ℕ → List ℕ
  | s + 1, k, asc => peelAfsharijooSteps s k (peelAfsharijoo 0 asc)
  | 0, k + 1, asc => peelAfsharijooSteps 0 k (peelAfsharijoo 1 asc)
  | 0, 0, asc => asc

@[simp]
theorem peelAfsharijooSteps_zero_zero (l : List ℕ) :
    peelAfsharijooSteps 0 0 l = l := by
  simp [peelAfsharijooSteps]

@[simp]
theorem peelAfsharijooSteps_succ_left (s k : ℕ) (l : List ℕ) :
    peelAfsharijooSteps (s + 1) k l = peelAfsharijooSteps s k (peelAfsharijoo 0 l) := by
  simp [peelAfsharijooSteps]

@[simp]
theorem peelAfsharijooSteps_zero_succ (k : ℕ) (l : List ℕ) :
    peelAfsharijooSteps 0 (k + 1) l = peelAfsharijooSteps 0 k (peelAfsharijoo 1 l) := by
  simp [peelAfsharijooSteps]

/-- Membership in Afsharijoo's companion partition class $\mathcal{C}_{r,i}(n)$ (Afsharijoo 2021;
Afsharijoo–Dousse–Jouhet–Mourtada 2023, Theorem 2.3). -/
def isAfsharijooC (r i : ℕ) {n : ℕ} (p : n.Partition) : Prop :=
  peelAfsharijooSteps (i - 1) (r - i) (ascParts p) = []

theorem isAfsharijooC_iff {r i n : ℕ} {p : n.Partition} :
    isAfsharijooC r i p ↔ peelAfsharijooSteps (i - 1) (r - i) (ascParts p) = [] := Iff.rfl

instance instDecidableIsAfsharijooC (r i n : ℕ) (p : n.Partition) :
    Decidable (isAfsharijooC r i p) := by
  unfold isAfsharijooC; infer_instance

/-- Cardinality $C_{r,i}(n) = |\mathcal{C}_{r,i}(n)|$. -/
def C_card (r i n : ℕ) : ℕ :=
  #{p : n.Partition | isAfsharijooC r i p}

theorem C_card_def (r i n : ℕ) :
    C_card r i n = #{p : n.Partition | isAfsharijooC r i p} := rfl

/-- Fixed-length count $c_{r,i}(m,n)$ of partitions in $\mathcal{C}_{r,i}(n)$ with $m$ parts. -/
def c_card (r i m n : ℕ) : ℕ :=
  #{p : n.Partition | isAfsharijooC r i p ∧ p.parts.card = m}

theorem c_card_def (r i m n : ℕ) :
    c_card r i m n = #{p : n.Partition | isAfsharijooC r i p ∧ p.parts.card = m} := rfl

private def lastElem : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | _ :: y :: ys => lastElem (y :: ys)

private theorem reverse_headD_eq_lastElem (l : List ℕ) :
    l.reverse.headD 0 = lastElem l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have happ : (x :: y :: ys).reverse = (y :: ys).reverse ++ [x] := by simp
      rw [happ]
      cases hrev : (y :: ys).reverse with
      | nil => simp at hrev
      | cons b bs =>
        rw [List.cons_append, List.headD_cons]
        rw [hrev, List.headD_cons] at ih
        exact ih

private theorem lastElem_mem_of_ne_nil {l : List ℕ} (hl : l ≠ []) : lastElem l ∈ l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil => exact List.mem_cons_self
    | cons y ys => exact List.mem_cons_of_mem x (ih (by simp))

private theorem lastElem_eq_getElem_pred {l : List ℕ} (hl : l ≠ []) :
    lastElem l = l[l.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hl) Nat.one_pos) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simpa [lastElem] using ih (by simp)

private theorem lastElem_le_of_mem_of_pairwise_ge {l : List ℕ} (hsort : l.Pairwise (· ≥ ·))
    {y : ℕ} (hy : y ∈ l) : lastElem l ≤ y := by
  induction l with
  | nil => simp at hy
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at hy
      subst hy
      exact le_rfl
    | cons z zs =>
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact (List.pairwise_cons.mp hsort).1 _ (lastElem_mem_of_ne_nil (by simp))
      · exact ih (List.pairwise_cons.mp hsort).2 hy'

private theorem lastElem_drop_eq (l : List ℕ) (d : ℕ) (hd : l.drop d ≠ []) :
    lastElem (l.drop d) = lastElem l := by
  induction l generalizing d with
  | nil => simp at hd
  | cons x xs ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [List.drop_succ_cons] at hd ⊢
      cases xs with
      | nil => simp at hd
      | cons y ys => exact ih d hd

private theorem peelDurfee_eq_nil_iff_getElem (o : ℕ) (m : List ℕ) :
    peelDurfee o m = [] ↔ ∀ (i : ℕ) (hi : i < m.length), o + i ≤ m[i] := by
  induction m generalizing o with
  | nil => simp
  | cons a as ih =>
    rw [peelDurfee_cons]
    split_ifs with hoa
    · rw [ih (o + 1)]
      constructor
      · intro hall i hi
        cases i with
        | zero => simp; omega
        | succ i =>
          simp only [List.getElem_cons_succ]
          have h1 := hall i (Nat.succ_lt_succ_iff.mp hi)
          omega
      · intro hall i hi
        have h1 := hall (i + 1) (Nat.succ_lt_succ_iff.mpr hi)
        simp only [List.getElem_cons_succ] at h1
        omega
    · constructor
      · intro hne; simp at hne
      · intro hall
        have h1 := hall 0 (Nat.zero_lt_succ _)
        simp at h1
        omega

private theorem peelDurfee_one_isEmpty_iff_of_sorted_ge {l : List ℕ}
    (hsort : l.Pairwise (· ≥ ·)) :
    peelDurfee 1 l = [] ↔ l.length ≤ lastElem l := by
  cases l with
  | nil => simp [lastElem]
  | cons x xs =>
    rw [peelDurfee_eq_nil_iff_getElem]
    constructor
    · intro hall
      have hne : (x :: xs) ≠ [] := by simp
      have hlen : 0 < (x :: xs).length := Nat.zero_lt_succ _
      have h1 := hall ((x :: xs).length - 1) (Nat.sub_lt hlen Nat.one_pos)
      rw [← lastElem_eq_getElem_pred hne] at h1
      omega
    · intro hle i hi
      have h1 := lastElem_le_of_mem_of_pairwise_ge hsort (List.getElem_mem hi)
      omega

private theorem peelDurfee_two_isEmpty_iff_of_sorted_ge {l : List ℕ}
    (hsort : l.Pairwise (· ≥ ·)) :
    peelDurfee 2 l = [] ↔ l.length ≤ lastElem l - 1 := by
  cases l with
  | nil => simp [lastElem]
  | cons x xs =>
    rw [peelDurfee_eq_nil_iff_getElem]
    constructor
    · intro hall
      have hne : (x :: xs) ≠ [] := by simp
      have hlen : 0 < (x :: xs).length := Nat.zero_lt_succ _
      have h1 := hall ((x :: xs).length - 1) (Nat.sub_lt hlen Nat.one_pos)
      rw [← lastElem_eq_getElem_pred hne] at h1
      omega
    · intro hle i hi
      have h1 := lastElem_le_of_mem_of_pairwise_ge hsort (List.getElem_mem hi)
      omega

private theorem peelAfsharijoo_one_reverse {l : List ℕ} (hl : l ≠ []) :
    peelAfsharijoo 1 l.reverse = (l.take (l.length - (lastElem l - 1))).reverse := by
  have hrev_ne : l.reverse ≠ [] := by simp [hl]
  cases hrev : l.reverse with
  | nil => exact absurd hrev hrev_ne
  | cons a as =>
    have ha : a = lastElem l := by
      have := congrArg (·.headD 0) hrev
      rw [reverse_headD_eq_lastElem] at this
      simpa using this.symm
    change (a :: as).drop (a - 1) = _
    rw [ha]
    have hdrop : l.reverse.drop (lastElem l - 1) =
        (l.take (l.length - (lastElem l - 1))).reverse :=
      List.drop_reverse (i := lastElem l - 1) (xs := l)
    rw [hrev] at hdrop
    change (a :: as).drop (lastElem l - 1) = _ at hdrop
    rw [ha] at hdrop
    exact hdrop

private theorem peelAfsharijoo_zero_reverse {l : List ℕ} (hl : l ≠ []) :
    peelAfsharijoo 0 l.reverse = (l.take (l.length - lastElem l)).reverse := by
  have hrev_ne : l.reverse ≠ [] := by simp [hl]
  cases hrev : l.reverse with
  | nil => exact absurd hrev hrev_ne
  | cons a as =>
    have ha : a = lastElem l := by
      have := congrArg (·.headD 0) hrev
      rw [reverse_headD_eq_lastElem] at this
      simpa using this.symm
    change (a :: as).drop (a - 0) = _
    rw [ha, Nat.sub_zero]
    have hdrop : l.reverse.drop (lastElem l) =
        (l.take (l.length - lastElem l)).reverse :=
      List.drop_reverse (i := lastElem l) (xs := l)
    rw [hrev] at hdrop
    change (a :: as).drop (lastElem l) = _ at hdrop
    rw [ha] at hdrop
    exact hdrop

private theorem peelDurfeeSteps_eq_drop (k s : ℕ) (l : List ℕ) :
    ∃ d : ℕ, peelDurfeeSteps k s l = l.drop d := by
  induction k generalizing s l with
  | zero =>
    induction s generalizing l with
    | zero => exact ⟨0, by simp⟩
    | succ s ih =>
      simp only [peelDurfeeSteps_zero_succ, peelDurfee_eq_drop]
      obtain ⟨d, hd⟩ := ih (l.drop (peelDurfeeCount 1 l))
      exact ⟨peelDurfeeCount 1 l + d, by rw [hd, List.drop_drop]⟩
  | succ k ih =>
    simp only [peelDurfeeSteps_succ_left, peelDurfee_eq_drop]
    obtain ⟨d, hd⟩ := ih s (l.drop (peelDurfeeCount 2 l))
    exact ⟨peelDurfeeCount 2 l + d, by rw [hd, List.drop_drop]⟩

private theorem peelAfsharijooSteps_nil (s k : ℕ) :
    peelAfsharijooSteps s k [] = [] := by
  induction s generalizing k with
  | zero =>
    induction k with
    | zero => simp
    | succ k ih => simpa [peelAfsharijoo] using ih
  | succ s ih => simpa [peelAfsharijoo] using ih k

private theorem peelDurfeeSteps_nil (k s : ℕ) :
    peelDurfeeSteps k s [] = [] := by
  induction k generalizing s with
  | zero =>
    induction s with
    | zero => simp
    | succ s ih => simpa using ih
  | succ k ih => simpa using ih s

private theorem peelDurfeeSteps_succ_left_zero (k : ℕ) (l : List ℕ) :
    peelDurfeeSteps (k + 1) 0 l = peelDurfee 2 (peelDurfeeSteps k 0 l) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    calc
      peelDurfeeSteps (k + 2) 0 l = peelDurfeeSteps (k + 1) 0 (peelDurfee 2 l) := by
        rw [peelDurfeeSteps]
      _ = peelDurfee 2 (peelDurfeeSteps k 0 (peelDurfee 2 l)) := ih (peelDurfee 2 l)
      _ = peelDurfee 2 (peelDurfeeSteps (k + 1) 0 l) := by rw [peelDurfeeSteps]

private theorem peelDurfeeSteps_succ_right (k s : ℕ) (l : List ℕ) :
    peelDurfeeSteps k (s + 1) l = peelDurfee 1 (peelDurfeeSteps k s l) := by
  induction k generalizing s l with
  | zero =>
    induction s generalizing l with
    | zero => simp
    | succ s ih =>
      calc
        peelDurfeeSteps 0 (s + 2) l = peelDurfeeSteps 0 (s + 1) (peelDurfee 1 l) := by
          rw [peelDurfeeSteps]
        _ = peelDurfee 1 (peelDurfeeSteps 0 s (peelDurfee 1 l)) := ih (peelDurfee 1 l)
        _ = peelDurfee 1 (peelDurfeeSteps 0 (s + 1) l) := by rw [peelDurfeeSteps]
  | succ k ih =>
    calc
      peelDurfeeSteps (k + 1) (s + 1) l = peelDurfeeSteps k (s + 1) (peelDurfee 2 l) := by
        rw [peelDurfeeSteps]
      _ = peelDurfee 1 (peelDurfeeSteps k s (peelDurfee 2 l)) := ih s (peelDurfee 2 l)
      _ = peelDurfee 1 (peelDurfeeSteps (k + 1) s l) := by rw [peelDurfeeSteps]

private theorem nat_sub_le_sub_iff {L L' e : ℕ} (hL : L' ≤ L) :
    L - e ≤ L - L' ↔ L' ≤ e := by
  omega

private theorem peelAfsharijooSteps_iff_peelDurfeeSteps (s k : ℕ) {l : List ℕ}
    (hsort : l.Pairwise (· ≥ ·)) :
    peelAfsharijooSteps s k l.reverse = [] ↔ peelDurfeeSteps k s l = [] := by
  induction s generalizing k l with
  | zero =>
    induction k generalizing l with
    | zero => simp
    | succ k ih =>
      cases l with
      | nil => simp [peelAfsharijooSteps_nil, peelDurfeeSteps_nil]
      | cons x xs =>
        simp only [peelAfsharijooSteps]
        rw [peelAfsharijoo_one_reverse (by simp)]
        have htake_sort :
            ((x :: xs).take ((x :: xs).length - (lastElem (x :: xs) - 1))).Pairwise (· ≥ ·) :=
          hsort.sublist (List.take_sublist _ _)
        rw [ih htake_sort]
        obtain ⟨_, _, hiff⟩ :=
          peelDurfeeSteps_take k 0 ((x :: xs).length - (lastElem (x :: xs) - 1)) (x :: xs)
        rw [hiff (Nat.sub_le _ _), peelDurfeeSteps_succ_left_zero]
        obtain ⟨d, hd⟩ := peelDurfeeSteps_eq_drop k 0 (x :: xs)
        have hrem_sort : (peelDurfeeSteps k 0 (x :: xs)).Pairwise (· ≥ ·) := by
          rw [hd]; exact hsort.sublist (List.drop_sublist _ _)
        have hrem_len_le : (peelDurfeeSteps k 0 (x :: xs)).length ≤ (x :: xs).length := by
          rw [hd]; simp
        rw [peelDurfee_two_isEmpty_iff_of_sorted_ge hrem_sort]
        by_cases hempty : peelDurfeeSteps k 0 (x :: xs) = []
        · rw [hempty] at hrem_len_le ⊢
          simp only [List.length_nil, Nat.sub_zero, Nat.zero_le, iff_true]
          exact Nat.sub_le _ _
        · have hd_ne : (x :: xs).drop d ≠ [] := hd ▸ hempty
          have hrem_last : lastElem (peelDurfeeSteps k 0 (x :: xs)) = lastElem (x :: xs) := by
            rw [hd]; exact lastElem_drop_eq (x :: xs) d hd_ne
          rw [hrem_last]
          exact nat_sub_le_sub_iff hrem_len_le
  | succ s ih =>
    cases l with
    | nil => simp [peelAfsharijooSteps_nil, peelDurfeeSteps_nil]
    | cons x xs =>
      simp only [peelAfsharijooSteps]
      rw [peelAfsharijoo_zero_reverse (by simp)]
      have htake_sort :
          ((x :: xs).take ((x :: xs).length - lastElem (x :: xs))).Pairwise (· ≥ ·) :=
        hsort.sublist (List.take_sublist _ _)
      rw [ih k htake_sort]
      obtain ⟨_, _, hiff⟩ :=
        peelDurfeeSteps_take k s ((x :: xs).length - lastElem (x :: xs)) (x :: xs)
      rw [hiff (Nat.sub_le _ _), peelDurfeeSteps_succ_right]
      obtain ⟨d, hd⟩ := peelDurfeeSteps_eq_drop k s (x :: xs)
      have hrem_sort : (peelDurfeeSteps k s (x :: xs)).Pairwise (· ≥ ·) := by
        rw [hd]; exact hsort.sublist (List.drop_sublist _ _)
      have hrem_len_le : (peelDurfeeSteps k s (x :: xs)).length ≤ (x :: xs).length := by
        rw [hd]; simp
      rw [peelDurfee_one_isEmpty_iff_of_sorted_ge hrem_sort]
      by_cases hempty : peelDurfeeSteps k s (x :: xs) = []
      · rw [hempty] at hrem_len_le ⊢
        simp only [List.length_nil, Nat.sub_zero, Nat.zero_le, iff_true]
        exact Nat.sub_le _ _
      · have hd_ne : (x :: xs).drop d ≠ [] := hd ▸ hempty
        have hrem_last : lastElem (peelDurfeeSteps k s (x :: xs)) = lastElem (x :: xs) := by
          rw [hd]; exact lastElem_drop_eq (x :: xs) d hd_ne
        rw [hrem_last]
        exact nat_sub_le_sub_iff hrem_len_le

/-- Exact set equality $\mathcal{C}_{r,i}(n) = \mathcal{D}_{r,i}(n)$ (Theorem 2.3 of
Afsharijoo–Dousse–Jouhet–Mourtada 2023). -/
theorem isAfsharijooC_iff_isDurfeeD (r i : ℕ) {n : ℕ} (p : n.Partition) :
    isAfsharijooC r i p ↔ isDurfeeD r i p := by
  rw [isAfsharijooC_iff, isDurfeeD_iff, ← descParts_reverse]
  exact peelAfsharijooSteps_iff_peelDurfeeSteps (i - 1) (r - i) (pairwise_ge_descParts p)

/-- Equality $C_{r,i}(n) = D_{r,i}(n)$ of cardinalities. -/
theorem C_card_eq_D_card (r i n : ℕ) : C_card r i n = D_card r i n := by
  simp only [C_card_def, D_card_def, isAfsharijooC_iff_isDurfeeD]

/-- Equality $c_{r,i}(m,n) = d_{r,i}(m,n)$ of fixed-length counts. -/
theorem c_card_eq_d_card (r i m n : ℕ) : c_card r i m n = d_card r i m n := by
  simp only [c_card_def, d_card_def, isAfsharijooC_iff_isDurfeeD]

/-! ### 3. Green-restricted Gordon partitions $\mathcal{G}_{r,\ell}(n)$ -/

/-- Membership in $\mathcal{G}_{r,\ell}(n)$: partitions in $\mathcal{B}_{r,r}(n)$ whose number of
parts not equal to $1$ is at most $\ell$. -/
def isG (r l : ℕ) {n : ℕ} (p : n.Partition) : Prop :=
  isGordonB r r p ∧ p.parts.card - p.parts.count 1 ≤ l

theorem isG_iff {r l n : ℕ} {p : n.Partition} :
    isG r l p ↔ isGordonB r r p ∧ p.parts.card - p.parts.count 1 ≤ l := Iff.rfl

instance instDecidableIsG (r l n : ℕ) (p : n.Partition) : Decidable (isG r l p) := by
  unfold isG; infer_instance

/-- Cardinality $G_{r,\ell}(n) = |\mathcal{G}_{r,\ell}(n)|$. -/
def G_card (r l n : ℕ) : ℕ :=
  #{p : n.Partition | isG r l p}

theorem G_card_def (r l n : ℕ) :
    G_card r l n = #{p : n.Partition | isG r l p} := rfl

/-! ### 4. Three-colored partitions and the classes $\mathcal{F}_r(n)$ -/

/-- A $3$-colored integer partition $\lambda$ of $n$ with black, red, and green parts, represented
faithfully by its three monochromatic sub-partitions $(\lambda_b, \lambda_r, \lambda_g)$ of sizes
$(n_b, n_r, n_g)$ summing to $n$. -/
@[ext]
structure ThreeColoredPartition (n : ℕ) where
  /-- Size of the black sub-partition $\lambda_b$. -/
  nb : ℕ
  /-- Size of the red sub-partition $\lambda_r$. -/
  nr : ℕ
  /-- Size of the green sub-partition $\lambda_g$. -/
  ng : ℕ
  /-- Total weight constraint $n_b + n_r + n_g = n$. -/
  sum_eq : nb + nr + ng = n
  /-- Black sub-partition $\lambda_b \vdash n_b$. -/
  black : nb.Partition
  /-- Red sub-partition $\lambda_r \vdash n_r$. -/
  red : nr.Partition
  /-- Green sub-partition $\lambda_g \vdash n_g$. -/
  green : ng.Partition

namespace ThreeColoredPartition

/-- Number $\ell_b$ of black parts of $\lambda$. -/
def lenBlack {n : ℕ} (p : ThreeColoredPartition n) : ℕ :=
  p.black.parts.card

theorem lenBlack_def {n : ℕ} (p : ThreeColoredPartition n) :
    p.lenBlack = p.black.parts.card := rfl

/-- Number $\ell_r$ of red parts of $\lambda$. -/
def lenRed {n : ℕ} (p : ThreeColoredPartition n) : ℕ :=
  p.red.parts.card

theorem lenRed_def {n : ℕ} (p : ThreeColoredPartition n) :
    p.lenRed = p.red.parts.card := rfl

/-- Number $\ell_g$ of green parts of $\lambda$. -/
def lenGreen {n : ℕ} (p : ThreeColoredPartition n) : ℕ :=
  p.green.parts.card

theorem lenGreen_def {n : ℕ} (p : ThreeColoredPartition n) :
    p.lenGreen = p.green.parts.card := rfl

/-- Smallest black part $k$ of $\lambda$ (`0` when $\lambda_b = \emptyset$). -/
def smallestBlack {n : ℕ} (p : ThreeColoredPartition n) : ℕ :=
  (ascParts p.black).headD 0

theorem smallestBlack_def {n : ℕ} (p : ThreeColoredPartition n) :
    p.smallestBlack = (ascParts p.black).headD 0 := rfl

/-- The $k$-th smallest red part $i_k$ of $\lambda$ (`1`-indexed: `kthSmallestRed p k` is the
`(k - 1)`-th entry of `ascParts p.red`, defaulting to `0` when $k = 0$ or $\ell_r < k$). -/
def kthSmallestRed {n : ℕ} (p : ThreeColoredPartition n) (k : ℕ) : ℕ :=
  (ascParts p.red).getD (k - 1) 0

theorem kthSmallestRed_def {n : ℕ} (p : ThreeColoredPartition n) (k : ℕ) :
    p.kthSmallestRed k = (ascParts p.red).getD (k - 1) 0 := rfl

/-- Number $\#\{1_g\}$ of green parts equal to $1$. -/
def greenOnes {n : ℕ} (p : ThreeColoredPartition n) : ℕ :=
  p.green.parts.count 1

theorem greenOnes_def {n : ℕ} (p : ThreeColoredPartition n) :
    p.greenOnes = p.green.parts.count 1 := rfl

/-- Whether $\lambda$ has at least one black part. -/
def hasBlack {n : ℕ} (p : ThreeColoredPartition n) : Prop :=
  0 < p.lenBlack

theorem hasBlack_iff {n : ℕ} (p : ThreeColoredPartition n) :
    p.hasBlack ↔ 0 < p.lenBlack := Iff.rfl

/-- Whether $\lambda$ has at least one red part. -/
def hasRed {n : ℕ} (p : ThreeColoredPartition n) : Prop :=
  0 < p.lenRed

theorem hasRed_iff {n : ℕ} (p : ThreeColoredPartition n) :
    p.hasRed ↔ 0 < p.lenRed := Iff.rfl

/-- Whether $\lambda$ has at least one green part. -/
def hasGreen {n : ℕ} (p : ThreeColoredPartition n) : Prop :=
  0 < p.lenGreen

theorem hasGreen_iff {n : ℕ} (p : ThreeColoredPartition n) :
    p.hasGreen ↔ 0 < p.lenGreen := Iff.rfl

instance instDecidableHasBlack {n : ℕ} (p : ThreeColoredPartition n) : Decidable p.hasBlack :=
  Nat.decLt 0 p.lenBlack

instance instDecidableHasRed {n : ℕ} (p : ThreeColoredPartition n) : Decidable p.hasRed :=
  Nat.decLt 0 p.lenRed

instance instDecidableHasGreen {n : ℕ} (p : ThreeColoredPartition n) : Decidable p.hasGreen :=
  Nat.decLt 0 p.lenGreen

private theorem card_le_sum_of_pos {m : Multiset ℕ} (hpos : ∀ x ∈ m, 0 < x) :
    m.card ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.sum_cons]
    have ha : 1 ≤ a := hpos a (Multiset.mem_cons_self a s)
    have hs := ih fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx)
    omega

private theorem hasColor_iff_pos {m : ℕ} (q : m.Partition) :
    0 < q.parts.card ↔ 0 < m := by
  have hle : q.parts.card ≤ m :=
    (card_le_sum_of_pos fun _ hx ↦ q.parts_pos hx).trans_eq q.parts_sum
  refine ⟨fun h ↦ by omega, fun h ↦ ?_⟩
  by_contra h0
  have hlen : q.parts.card = 0 := by omega
  have hsum := q.parts_sum
  rw [Multiset.card_eq_zero.mp hlen, Multiset.sum_zero] at hsum
  omega

theorem hasBlack_iff_nb_pos {n : ℕ} (p : ThreeColoredPartition n) :
    p.hasBlack ↔ 0 < p.nb :=
  hasColor_iff_pos p.black

theorem hasRed_iff_nr_pos {n : ℕ} (p : ThreeColoredPartition n) :
    p.hasRed ↔ 0 < p.nr :=
  hasColor_iff_pos p.red

theorem hasGreen_iff_ng_pos {n : ℕ} (p : ThreeColoredPartition n) :
    p.hasGreen ↔ 0 < p.ng :=
  hasColor_iff_pos p.green

theorem smallestBlack_pos_of_hasBlack {n : ℕ} {p : ThreeColoredPartition n} (hb : p.hasBlack) :
    0 < p.smallestBlack := by
  unfold smallestBlack
  cases h : ascParts p.black with
  | nil =>
    have hlen : (ascParts p.black).length = 0 := by rw [h, List.length_nil]
    rw [length_ascParts] at hlen
    simp [hasBlack, lenBlack, hlen] at hb
  | cons a as =>
    simp only [List.headD_cons]
    exact pos_of_mem_ascParts (h ▸ List.mem_cons_self)

theorem kthSmallestRed_pos_of_le {n : ℕ} {p : ThreeColoredPartition n} {k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k ≤ p.lenRed) :
    0 < p.kthSmallestRed k := by
  unfold kthSmallestRed
  have hlt : k - 1 < (ascParts p.red).length := by
    rw [length_ascParts]; exact Nat.sub_lt_left_of_lt_add hk1 (by simp [lenRed] at hkr; omega)
  rw [List.getD_eq_getElem _ _ hlt]
  exact pos_of_mem_ascParts (List.getElem_mem hlt)

/-- Number of distinct colors present in $\lambda$ (0, 1, 2, or 3). -/
def colorCount {n : ℕ} (p : ThreeColoredPartition n) : ℕ :=
  (if p.hasBlack then 1 else 0) + (if p.hasRed then 1 else 0) + (if p.hasGreen then 1 else 0)

theorem colorCount_def {n : ℕ} (p : ThreeColoredPartition n) :
    p.colorCount =
      (if p.hasBlack then 1 else 0) + (if p.hasRed then 1 else 0) +
        (if p.hasGreen then 1 else 0) := rfl

end ThreeColoredPartition

/-- Equivalence decomposing a `ThreeColoredPartition n` into its size triple `(nb, nr, ng)` and
its three monochromatic sub-partitions `(black, red, green)`. -/
def threeColoredEquivSigma (n : ℕ) :
    ThreeColoredPartition n ≃
      Σ t : {t : (ℕ × ℕ) × ℕ // t.1.1 + t.1.2 + t.2 = n},
        t.1.1.1.Partition × t.1.1.2.Partition × t.1.2.Partition where
  toFun p := ⟨⟨((p.nb, p.nr), p.ng), p.sum_eq⟩, (p.black, p.red, p.green)⟩
  invFun s :=
    { nb := s.1.1.1.1, nr := s.1.1.1.2, ng := s.1.1.2, sum_eq := s.1.2,
      black := s.2.1, red := s.2.2.1, green := s.2.2.2 }
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeThreeColoredPartition (n : ℕ) : Fintype (ThreeColoredPartition n) := by
  have hsub : Fintype {t : (ℕ × ℕ) × ℕ // t.1.1 + t.1.2 + t.2 = n} := by
    refine Fintype.ofEquiv
      {t : (Fin (n + 1) × Fin (n + 1)) × Fin (n + 1) // t.1.1.1 + t.1.2.1 + t.2.1 = n}
      { toFun := fun x ↦ ⟨((x.1.1.1.1, x.1.1.2.1), x.1.2.1), x.2⟩
        invFun := fun x ↦
          ⟨((⟨x.1.1.1, by omega⟩, ⟨x.1.1.2, by omega⟩), ⟨x.1.2, by omega⟩), x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  exact Fintype.ofEquiv _ (threeColoredEquivSigma n).symm

instance instDecidableEqThreeColoredPartition (n : ℕ) : DecidableEq (ThreeColoredPartition n) :=
  Equiv.decidableEq (threeColoredEquivSigma n)

/-- Type 1 of $\mathcal{F}_r$ (Section 2): $\lambda = \emptyset$, or all parts of $\lambda$ share
a single color, with $\lambda_g \in \mathcal{B}_{r,r}(n_g)$. -/
def isType1 (r : ℕ) {n : ℕ} (p : ThreeColoredPartition n) : Prop :=
  isGordonB r r p.green ∧ p.colorCount ≤ 1

theorem isType1_iff {r n : ℕ} {p : ThreeColoredPartition n} :
    isType1 r p ↔ isGordonB r r p.green ∧ p.colorCount ≤ 1 := Iff.rfl

/-- Type 2 of $\mathcal{F}_r$ (Section 2): $\lambda$ has exactly two colors, one of which is green,
with $\lambda_g \in \mathcal{B}_{r,r}(n_g)$. -/
def isType2 (r : ℕ) {n : ℕ} (p : ThreeColoredPartition n) : Prop :=
  isGordonB r r p.green ∧ p.colorCount = 2 ∧ p.hasGreen

theorem isType2_iff {r n : ℕ} {p : ThreeColoredPartition n} :
    isType2 r p ↔ isGordonB r r p.green ∧ p.colorCount = 2 ∧ p.hasGreen := Iff.rfl

/-- Type 3a of $\mathcal{F}_r$ (Section 2): $\lambda$ has only black and red parts, with
$\ell_r \le k - 1$. -/
def isType3a {n : ℕ} (p : ThreeColoredPartition n) : Prop :=
  p.hasBlack ∧ p.hasRed ∧ ¬ p.hasGreen ∧ p.lenRed ≤ p.smallestBlack - 1

theorem isType3a_iff {n : ℕ} {p : ThreeColoredPartition n} :
    isType3a p ↔ p.hasBlack ∧ p.hasRed ∧ ¬ p.hasGreen ∧ p.lenRed ≤ p.smallestBlack - 1 :=
  Iff.rfl

/-- Type 3b of $\mathcal{F}_r$ (Section 2): $\lambda$ has only black and red parts, with
$\ell_r \ge k$ and $k + i_k \ge r$. -/
def isType3b (r : ℕ) {n : ℕ} (p : ThreeColoredPartition n) : Prop :=
  p.hasBlack ∧ p.hasRed ∧ ¬ p.hasGreen ∧ p.smallestBlack ≤ p.lenRed ∧
    r ≤ p.smallestBlack + p.kthSmallestRed p.smallestBlack

theorem isType3b_iff {r n : ℕ} {p : ThreeColoredPartition n} :
    isType3b r p ↔ p.hasBlack ∧ p.hasRed ∧ ¬ p.hasGreen ∧ p.smallestBlack ≤ p.lenRed ∧
      r ≤ p.smallestBlack + p.kthSmallestRed p.smallestBlack := Iff.rfl

/-- Type 3 of $\mathcal{F}_r$ (Section 2): two-colored black-and-red partitions
in $\mathcal{F}_r$. -/
def isType3 (r : ℕ) {n : ℕ} (p : ThreeColoredPartition n) : Prop :=
  isType3a p ∨ isType3b r p

theorem isType3_iff {r n : ℕ} {p : ThreeColoredPartition n} :
    isType3 r p ↔ isType3a p ∨ isType3b r p := Iff.rfl

/-- Type 4a of $\mathcal{F}_r$ (Section 2): $\lambda$ has all three colors, $\lambda_g \in
\mathcal{B}_{r,r}(n_g)$, and $\ell_r \le k - 1$. -/
def isType4a (r : ℕ) {n : ℕ} (p : ThreeColoredPartition n) : Prop :=
  isGordonB r r p.green ∧ p.hasBlack ∧ p.hasRed ∧ p.hasGreen ∧
    p.lenRed ≤ p.smallestBlack - 1

theorem isType4a_iff {r n : ℕ} {p : ThreeColoredPartition n} :
    isType4a r p ↔ isGordonB r r p.green ∧ p.hasBlack ∧ p.hasRed ∧ p.hasGreen ∧
      p.lenRed ≤ p.smallestBlack - 1 := Iff.rfl

/-- Type 4b of $\mathcal{F}_r$ (Section 2): $\lambda$ has all three colors, $\lambda_g \in
\mathcal{B}_{r,r}(n_g)$, $\ell_r \ge k$, $k + i_k \ge r$, and
$\ell_g - \#\{1_g\} < k + i_k - r + 1$. -/
def isType4b (r : ℕ) {n : ℕ} (p : ThreeColoredPartition n) : Prop :=
  isGordonB r r p.green ∧ p.hasBlack ∧ p.hasRed ∧ p.hasGreen ∧
    p.smallestBlack ≤ p.lenRed ∧
    r ≤ p.smallestBlack + p.kthSmallestRed p.smallestBlack ∧
    p.lenGreen - p.greenOnes < p.smallestBlack + p.kthSmallestRed p.smallestBlack - r + 1

theorem isType4b_iff {r n : ℕ} {p : ThreeColoredPartition n} :
    isType4b r p ↔ isGordonB r r p.green ∧ p.hasBlack ∧ p.hasRed ∧ p.hasGreen ∧
      p.smallestBlack ≤ p.lenRed ∧
      r ≤ p.smallestBlack + p.kthSmallestRed p.smallestBlack ∧
      p.lenGreen - p.greenOnes < p.smallestBlack + p.kthSmallestRed p.smallestBlack - r + 1 :=
  Iff.rfl

/-- Type 4 of $\mathcal{F}_r$ (Section 2): three-colored partitions in $\mathcal{F}_r$. -/
def isType4 (r : ℕ) {n : ℕ} (p : ThreeColoredPartition n) : Prop :=
  isType4a r p ∨ isType4b r p

theorem isType4_iff {r n : ℕ} {p : ThreeColoredPartition n} :
    isType4 r p ↔ isType4a r p ∨ isType4b r p := Iff.rfl

/-- Disjoint four-type membership predicate for $\mathcal{F}_r(n)$ (Section 2). -/
def inF (r : ℕ) {n : ℕ} (p : ThreeColoredPartition n) : Prop :=
  isType1 r p ∨ isType2 r p ∨ isType3 r p ∨ isType4 r p

theorem inF_iff {r n : ℕ} {p : ThreeColoredPartition n} :
    inF r p ↔ isType1 r p ∨ isType2 r p ∨ isType3 r p ∨ isType4 r p := Iff.rfl

/-- Introduction formulation of $\mathcal{F}_r(n)$ (Section 1, items 1–3). -/
def inF_intro (r : ℕ) {n : ℕ} (p : ThreeColoredPartition n) : Prop :=
  isGordonB r r p.green ∧
    (p.colorCount ≤ 1 ∨
     (p.colorCount = 2 ∧ p.hasGreen) ∨
     (p.colorCount = 2 ∧ ¬ p.hasGreen ∧
       (p.lenRed ≤ p.smallestBlack - 1 ∨
         (p.smallestBlack ≤ p.lenRed ∧
           r ≤ p.smallestBlack + p.kthSmallestRed p.smallestBlack))) ∨
     (p.colorCount = 3 ∧
       (p.lenRed ≤ p.smallestBlack - 1 ∨
         (p.smallestBlack ≤ p.lenRed ∧
           r ≤ p.smallestBlack + p.kthSmallestRed p.smallestBlack ∧
           p.lenGreen - p.greenOnes <
             p.smallestBlack + p.kthSmallestRed p.smallestBlack - r + 1))))

instance instDecidableIsType1 (r n : ℕ) (p : ThreeColoredPartition n) :
    Decidable (isType1 r p) := by unfold isType1; infer_instance

instance instDecidableIsType2 (r n : ℕ) (p : ThreeColoredPartition n) :
    Decidable (isType2 r p) := by unfold isType2; infer_instance

instance instDecidableIsType3a (n : ℕ) (p : ThreeColoredPartition n) :
    Decidable (isType3a p) := by unfold isType3a; infer_instance

instance instDecidableIsType3b (r n : ℕ) (p : ThreeColoredPartition n) :
    Decidable (isType3b r p) := by unfold isType3b; infer_instance

instance instDecidableIsType3 (r n : ℕ) (p : ThreeColoredPartition n) :
    Decidable (isType3 r p) := by unfold isType3; infer_instance

instance instDecidableIsType4a (r n : ℕ) (p : ThreeColoredPartition n) :
    Decidable (isType4a r p) := by unfold isType4a; infer_instance

instance instDecidableIsType4b (r n : ℕ) (p : ThreeColoredPartition n) :
    Decidable (isType4b r p) := by unfold isType4b; infer_instance

instance instDecidableIsType4 (r n : ℕ) (p : ThreeColoredPartition n) :
    Decidable (isType4 r p) := by unfold isType4; infer_instance

instance instDecidableInF (r n : ℕ) (p : ThreeColoredPartition n) : Decidable (inF r p) := by
  unfold inF; infer_instance

/-- Equivalence of the Section 1 and Section 2 formulations of $\mathcal{F}_r(n)$. -/
theorem inF_intro_iff_inF {r : ℕ} (hr : 2 ≤ r) {n : ℕ} (p : ThreeColoredPartition n) :
    inF_intro r p ↔ inF r p := by
  have hg0 : ¬ p.hasGreen → isGordonB r r p.green := by
    intro hng
    have hcard : p.green.parts.card = 0 := by
      change ¬ (0 < p.green.parts.card) at hng; omega
    have hnil : p.green.parts = 0 := Multiset.card_eq_zero.mp hcard
    have hr0 : 0 < r := by omega
    simp [isGordonB_iff, isGordonList_iff, descParts_def, hnil, hr0]
  unfold inF_intro inF isType1 isType2 isType3 isType3a isType3b isType4 isType4a isType4b
    ThreeColoredPartition.colorCount
  by_cases hb : p.hasBlack <;> by_cases hred : p.hasRed <;> by_cases hg : p.hasGreen <;>
    simp only [hb, hred, hg, ↓reduceIte]
  · constructor
    · rintro ⟨hgB, h1 | h2 | h3 | h4⟩
      · omega
      · omega
      · omega
      · rcases h4.2 with h4a | h4b
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hgB, trivial, trivial, trivial, h4a⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hgB, trivial, trivial, trivial, h4b⟩)))
    · rintro (h1 | h2 | (h3a | h3b) | (h4a | h4b))
      · omega
      · omega
      · exact False.elim (h3a.2.2.1 trivial)
      · exact False.elim (h3b.2.2.1 trivial)
      · exact ⟨h4a.1, Or.inr (Or.inr (Or.inr ⟨trivial, Or.inl h4a.2.2.2.2⟩))⟩
      · exact ⟨h4b.1, Or.inr (Or.inr (Or.inr ⟨trivial, Or.inr h4b.2.2.2.2⟩))⟩
  · have hgB := hg0 hg
    constructor
    · rintro ⟨_, h1 | h2 | h3 | h4⟩
      · omega
      · exact False.elim h2.2
      · rcases h3.2.2 with h3a | h3b
        · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨trivial, trivial, not_false, h3a⟩)))
        · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨trivial, trivial, not_false, h3b⟩)))
      · omega
    · rintro (h1 | h2 | (h3a | h3b) | (h4a | h4b))
      · omega
      · exact False.elim h2.2.2
      · exact ⟨hgB, Or.inr (Or.inr (Or.inl ⟨trivial, not_false, Or.inl h3a.2.2.2⟩))⟩
      · exact ⟨hgB, Or.inr (Or.inr (Or.inl ⟨trivial, not_false, Or.inr h3b.2.2.2⟩))⟩
      · exact False.elim h4a.2.2.2.1
      · exact False.elim h4b.2.2.2.1
  · exact ⟨fun ⟨hgB, h⟩ ↦ by
        rcases h with h | h | h | h <;> first
          | omega | exact Or.inr (Or.inl ⟨hgB, trivial, trivial⟩),
      fun h ↦ by
        rcases h with h | h | (h | h) | (h | h) <;> first
          | omega | exact ⟨h.1, Or.inr (Or.inl ⟨trivial, trivial⟩)⟩ | tauto⟩
  · exact ⟨fun ⟨hgB, _⟩ ↦ Or.inl ⟨hgB, by omega⟩, fun h ↦ by
        rcases h with h | h | (h | h) | (h | h) <;> first
          | exact ⟨h.1, Or.inl (by omega)⟩ | omega | tauto⟩
  · exact ⟨fun ⟨hgB, h⟩ ↦ by
        rcases h with h | h | h | h <;> first
          | omega | exact Or.inr (Or.inl ⟨hgB, trivial, trivial⟩),
      fun h ↦ by
        rcases h with h | h | (h | h) | (h | h) <;> first
          | omega | exact ⟨h.1, Or.inr (Or.inl ⟨trivial, trivial⟩)⟩ | tauto⟩
  · exact ⟨fun ⟨hgB, _⟩ ↦ Or.inl ⟨hgB, by omega⟩, fun h ↦ by
        rcases h with h | h | (h | h) | (h | h) <;> first
          | exact ⟨h.1, Or.inl (by omega)⟩ | omega | tauto⟩
  · exact ⟨fun ⟨hgB, _⟩ ↦ Or.inl ⟨hgB, by omega⟩, fun h ↦ by
        rcases h with h | h | (h | h) | (h | h) <;> first
          | exact ⟨h.1, Or.inl (by omega)⟩ | omega | tauto⟩
  · exact ⟨fun ⟨hgB, _⟩ ↦ Or.inl ⟨hgB, by omega⟩, fun h ↦ by
        rcases h with h | h | (h | h) | (h | h) <;> first
          | exact ⟨h.1, Or.inl (by omega)⟩ | omega | tauto⟩

/-- Cardinality $F_r(n) = |\mathcal{F}_r(n)|$. -/
def F_card (r n : ℕ) : ℕ :=
  #{p : ThreeColoredPartition n | inF r p}

theorem F_card_def (r n : ℕ) :
    F_card r n = #{p : ThreeColoredPartition n | inF r p} := rfl

private theorem card_filter_congr {α : Type*} [Fintype α]
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x ↔ Q x) :
    #{x : α | P x} = #{x : α | Q x} := by
  congr 1; ext x; simp [h]

private theorem card_filter_disjUnion {α : Type*} [Fintype α]
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hdisj : ∀ x, ¬ (P x ∧ Q x)) :
    #{x : α | P x ∨ Q x} = #{x : α | P x} + #{x : α | Q x} := by
  classical
  have heq : (Finset.univ.filter fun x ↦ P x ∨ Q x) =
      (Finset.univ.filter P) ∪ (Finset.univ.filter Q) := by
    ext x; simp [Finset.mem_filter]
  rw [heq, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]
  intro x _ hp hq
  exact hdisj x ⟨hp, hq⟩

/-- Disjoint decomposition of $F_r(n)$ into Types 1, 2, 3a, 3b, 4a, and 4b (Section 2). -/
theorem F_card_eq_sum_types (r n : ℕ) :
    F_card r n =
      #{p : ThreeColoredPartition n | isType1 r p} +
      #{p : ThreeColoredPartition n | isType2 r p} +
      #{p : ThreeColoredPartition n | isType3a p} +
      #{p : ThreeColoredPartition n | isType3b r p} +
      #{p : ThreeColoredPartition n | isType4a r p} +
      #{p : ThreeColoredPartition n | isType4b r p} := by
  have h12 : ∀ p : ThreeColoredPartition n, ¬ (isType1 r p ∧ isType2 r p) := fun p h ↦ by
    have := h.1.2; have := h.2.2.1; omega
  have h12_3 : ∀ p : ThreeColoredPartition n, ¬ ((isType1 r p ∨ isType2 r p) ∧ isType3 r p) := by
    intro p ⟨h12p, h3p⟩
    have hc : p.colorCount = 2 := by
      rcases h3p with ⟨hb, hr, hg, _⟩ | ⟨hb, hr, hg, _⟩ <;>
        simp [ThreeColoredPartition.colorCount, hb, hr, hg]
    have hg : ¬ p.hasGreen := by rcases h3p with h | h <;> exact h.2.2.1
    rcases h12p with h1 | h2
    · have := h1.2; omega
    · exact hg h2.2.2
  have h123_4 : ∀ p : ThreeColoredPartition n,
      ¬ ((isType1 r p ∨ isType2 r p ∨ isType3 r p) ∧ isType4 r p) := by
    intro p ⟨h123p, h4p⟩
    have hc : p.colorCount = 3 := by
      rcases h4p with ⟨_, hb, hr, hg, _⟩ | ⟨_, hb, hr, hg, _⟩ <;>
        simp [ThreeColoredPartition.colorCount, hb, hr, hg]
    rcases h123p with h1 | h2 | h3
    · have := h1.2; omega
    · have := h2.2.1; omega
    · have hg : ¬ p.hasGreen := by rcases h3 with h | h <;> exact h.2.2.1
      rcases h4p with h | h
      · exact hg h.2.2.2.1
      · exact hg h.2.2.2.1
  have h3ab : ∀ p : ThreeColoredPartition n, ¬ (isType3a p ∧ isType3b r p) := fun p ⟨ha, hb⟩ ↦ by
    have := ha.2.2.2; have := hb.2.2.2.1
    have hpos := ThreeColoredPartition.smallestBlack_pos_of_hasBlack ha.1
    omega
  have h4ab : ∀ p : ThreeColoredPartition n, ¬ (isType4a r p ∧ isType4b r p) := fun p ⟨ha, hb⟩ ↦ by
    have := ha.2.2.2.2; have := hb.2.2.2.2.1
    have hpos := ThreeColoredPartition.smallestBlack_pos_of_hasBlack ha.2.1
    omega
  rw [F_card_def,
    card_filter_congr (inF r) (fun p ↦ (isType1 r p ∨ isType2 r p ∨ isType3 r p) ∨ isType4 r p)
      (fun p ↦ by unfold inF; tauto),
    card_filter_disjUnion _ _ h123_4,
    card_filter_congr (fun p ↦ isType1 r p ∨ isType2 r p ∨ isType3 r p)
      (fun p ↦ (isType1 r p ∨ isType2 r p) ∨ isType3 r p) (fun p ↦ by tauto),
    card_filter_disjUnion _ _ h12_3,
    card_filter_disjUnion _ _ h12,
    card_filter_congr (isType3 r) (fun p ↦ isType3a p ∨ isType3b r p) (fun _ ↦ Iff.rfl),
    card_filter_disjUnion _ _ h3ab,
    card_filter_congr (isType4 r) (fun p ↦ isType4a r p ∨ isType4b r p) (fun _ ↦ Iff.rfl),
    card_filter_disjUnion _ _ h4ab]
  omega

/-- Weight function $\alpha(m) = 3$ for $m = 1$ and $\alpha(m) = 2$ for $m \ge 2$ counting integer
partitions of $n$ in which $1$ may appear in $3$ colors and all parts $\ge 2$ in $2$ colors. -/
def twoThreeColorWeight (m : ℕ) : ℕ :=
  if m = 1 then 3 else 2

theorem twoThreeColorWeight_def (m : ℕ) :
    twoThreeColorWeight m = if m = 1 then 3 else 2 := rfl

/-- Number of integer partitions of $n$ in which $1$ may appear in $3$ colors and all other positive
integers may appear in $2$ colors (`Theorem \ref{th-frn}`). -/
noncomputable def twoThreeColorCount (n : ℕ) : ℕ :=
  Combinatorics.weightedPartitionCount twoThreeColorWeight n

theorem twoThreeColorCount_def (n : ℕ) :
    twoThreeColorCount n = Combinatorics.weightedPartitionCount twoThreeColorWeight n := rfl

/-! ### 5. Formal $q$-series (`R⟦X⟧`) -/

/-- Generating series $\mathbf{H} = \sum_{n \ge 0} p(n) X^n$ of all ordinary partitions. -/
noncomputable def H_series (R : Type*) [Semiring R] : R⟦X⟧ :=
  Nat.Partition.partitionSeries R

theorem H_series_def (R : Type*) [Semiring R] :
    H_series R = Nat.Partition.partitionSeries R := rfl

@[simp]
theorem coeff_H_series (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (H_series R) = (Fintype.card n.Partition : R) :=
  Nat.Partition.coeff_partitionSeries R n

@[simp]
theorem constantCoeff_H_series (R : Type*) [Semiring R] :
    PowerSeries.constantCoeff (H_series R) = 1 :=
  Nat.Partition.constantCoeff_partitionSeries R

theorem isUnit_H_series (R : Type*) [CommRing R] : IsUnit (H_series R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_H_series]; exact isUnit_one)

/-- Generating series $\mathbf{G}_r = \sum_{n \ge 0} B_{r,r}(n) X^n$ of Gordon's partitions
$\mathcal{B}_{r,r}(n)$. -/
def G_r_series (R : Type*) [Semiring R] (r : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (B_card r r n : R)

@[simp]
theorem coeff_G_r_series (R : Type*) [Semiring R] (r n : ℕ) :
    PowerSeries.coeff n (G_r_series R r) = (B_card r r n : R) :=
  PowerSeries.coeff_mk n _

/-- Finite $q$-Pochhammer polynomial $(q)_k = \prod_{j=1}^k (1 - X^j)$
in $R\llbracket X \rrbracket$. -/
noncomputable def qPoch_series (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k

theorem qPoch_series_zero (R : Type*) [CommRing R] :
    qPoch_series R 0 = 1 :=
  QAnalogue.qPochhammer_zero _ _

theorem qPoch_series_succ (R : Type*) [CommRing R] (k : ℕ) :
    qPoch_series R (k + 1) = qPoch_series R k * (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1)) := by
  simpa [qPoch_series, pow_succ'] using
    QAnalogue.qPochhammer_succ_right (PowerSeries.X : R⟦X⟧) PowerSeries.X k

theorem constantCoeff_qPoch_series (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.constantCoeff (qPoch_series R k) = 1 := by
  induction k with
  | zero => simp [qPoch_series_zero]
  | succ k ih =>
    rw [qPoch_series_succ, map_mul, ih, one_mul, map_sub, map_one, map_pow,
      PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero k), sub_zero]

theorem isUnit_qPoch_series (R : Type*) [CommRing R] (k : ℕ) : IsUnit (qPoch_series R k) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_qPoch_series]; exact isUnit_one)

/-- Unit wrapper for $(q)_k$ in $R\llbracket X \rrbracket^\times$. -/
noncomputable def qPoch_unit (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ˣ :=
  (isUnit_qPoch_series R k).unit

@[simp]
theorem coe_qPoch_unit (R : Type*) [CommRing R] (k : ℕ) :
    ((qPoch_unit R k : R⟦X⟧ˣ) : R⟦X⟧) = qPoch_series R k :=
  (isUnit_qPoch_series R k).unit_spec

/-- Generating series $P_{\le k} = (q)_k^{-1} - 1$ of non-empty partitions of length at most $k$. -/
noncomputable def P_le_series (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  (((qPoch_unit R k)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) - 1

theorem P_le_series_def (R : Type*) [CommRing R] (k : ℕ) :
    P_le_series R k = (((qPoch_unit R k)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) - 1 := rfl

/-- Type-1 generating series $S_1 = 1 + 2(\mathbf{H} - 1) + (\mathbf{G}_r - 1)$
(`Eq. (\ref{S1})`). -/
noncomputable def S1_series (R : Type*) [Ring R] (r : ℕ) : R⟦X⟧ :=
  1 + 2 * (H_series R - 1) + (G_r_series R r - 1)

theorem S1_series_def (R : Type*) [Ring R] (r : ℕ) :
    S1_series R r = 1 + 2 * (H_series R - 1) + (G_r_series R r - 1) := rfl

/-- Type-2 generating series $S_2 = 2(\mathbf{H} - 1)(\mathbf{G}_r - 1)$ (`Eq. (\ref{S2})`). -/
noncomputable def S2_series (R : Type*) [Ring R] (r : ℕ) : R⟦X⟧ :=
  2 * (H_series R - 1) * (G_r_series R r - 1)

theorem S2_series_def (R : Type*) [Ring R] (r : ℕ) :
    S2_series R r = 2 * (H_series R - 1) * (G_r_series R r - 1) := rfl

/-- Type-3a generating series $S_{3,a} = \mathbf{H} \frac{2q - 1}{1 - q} + 1$ (`Eq. (\ref{3i})`). -/
noncomputable def S3a_series (R : Type*) [CommRing R] : R⟦X⟧ :=
  H_series R * ((2 * PowerSeries.X - 1) * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) + 1

theorem S3a_series_def (R : Type*) [CommRing R] :
    S3a_series R =
      H_series R * ((2 * PowerSeries.X - 1) * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) + 1 := rfl

/-- Type-3b generating series $S_{3,b} = \mathbf{H}^2 \frac{(q)_{r-1}}{1 - q} -
\frac{\mathbf{H}}{1 - q}$ (`Lemma \ref{S3}`). -/
noncomputable def S3b_series (R : Type*) [CommRing R] (r : ℕ) : R⟦X⟧ :=
  H_series R ^ 2 * (qPoch_series R (r - 1) * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) -
    H_series R * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)

theorem S3b_series_def (R : Type*) [CommRing R] (r : ℕ) :
    S3b_series R r =
      H_series R ^ 2 * (qPoch_series R (r - 1) * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) -
        H_series R * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := rfl

/-- Type-3 generating series $S_3 = 1 - 2\mathbf{H} + \mathbf{H}^2 \frac{(q)_{r-1}}{1 - q}$
(`Lemma \ref{S3}`). -/
noncomputable def S3_series (R : Type*) [CommRing R] (r : ℕ) : R⟦X⟧ :=
  1 - 2 * H_series R +
    H_series R ^ 2 * (qPoch_series R (r - 1) * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))

theorem S3_series_def (R : Type*) [CommRing R] (r : ℕ) :
    S3_series R r = 1 - 2 * H_series R +
      H_series R ^ 2 * (qPoch_series R (r - 1) * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := rfl

/-- Type-4a generating series $S_{4,a} = (\mathbf{G}_r - 1) S_{3,a}$ (`Lemma \ref{S4i}`). -/
noncomputable def S4a_series (R : Type*) [CommRing R] (r : ℕ) : R⟦X⟧ :=
  (G_r_series R r - 1) * S3a_series R

theorem S4a_series_def (R : Type*) [CommRing R] (r : ℕ) :
    S4a_series R r = (G_r_series R r - 1) * S3a_series R := rfl

/-- Type-4b generating series $S_{4,b} = \frac{\mathbf{H}^2 - \mathbf{H}\mathbf{G}_r}{1 - q} -
S_{3,b}$ (`Proposition \ref{S4ii}`). -/
noncomputable def S4b_series (R : Type*) [CommRing R] (r : ℕ) : R⟦X⟧ :=
  (H_series R ^ 2 - H_series R * G_r_series R r) * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) -
    S3b_series R r

theorem S4b_series_def (R : Type*) [CommRing R] (r : ℕ) :
    S4b_series R r =
      (H_series R ^ 2 - H_series R * G_r_series R r) * (((qPoch_unit R 1)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) -
        S3b_series R r := rfl

/-- Generating series $\sum_{n \ge 0} F_r(n) X^n$ of $\mathcal{F}_r$. -/
def F_r_series (R : Type*) [Semiring R] (r : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (F_card r n : R)

@[simp]
theorem coeff_F_r_series (R : Type*) [Semiring R] (r n : ℕ) :
    PowerSeries.coeff n (F_r_series R r) = (F_card r n : R) :=
  PowerSeries.coeff_mk n _

/-- Generating series $\sum_{n \ge 0} G_{r,\ell}(n) X^n$ of $\mathcal{G}_{r,\ell}$. -/
def G_rl_series (R : Type*) [Semiring R] (r l : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (G_card r l n : R)

@[simp]
theorem coeff_G_rl_series (R : Type*) [Semiring R] (r l n : ℕ) :
    PowerSeries.coeff n (G_rl_series R r l) = (G_card r l n : R) :=
  PowerSeries.coeff_mk n _

/-- Fixed-length generating series $X_m = \sum_{n \ge 0} d_{r,r}(m,n) X^n$ (`Section 3`). -/
def X_m_series (R : Type*) [Semiring R] (r m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (d_card r r m n : R)

@[simp]
theorem coeff_X_m_series (R : Type*) [Semiring R] (r m n : ℕ) :
    PowerSeries.coeff n (X_m_series R r m) = (d_card r r m n : R) :=
  PowerSeries.coeff_mk n _

end Papers.arxiv_2601_12048

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muskan Khaneja, Prasant Singh, "Minimum
   Schubert Codewords and Second-Minimum Grassmann Codewords", arXiv:2609.04916 (v2),
   https://arxiv.org/abs/2609.04916v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max

/-!
# Dimension Sequences, Bruhat Order, Block Endpoints, and Index Shifts

This module defines the combinatorial index set $I(\ell, m)$ of strictly increasing dimension
sequences used in Sections 2–4 of Muskan Khaneja and Prasant Singh, *Minimum Schubert Codewords and
Second-Minimum Grassmann Codewords* (`arXiv:2609.04916v2`):

1. `DimensionSeq ℓ m`: strictly increasing sequences $1 \le \alpha_1 < \dots < \alpha_\ell \le m$.
2. Bruhat order (`≤`), dimension invariant `DimensionSeq.delta` ($\delta(\alpha)$), and the top
   consecutive sequence `DimensionSeq.top`.
3. `DimensionSeq.IsConsecutive`, `DimensionSeq.IsBlockEndpoint`, maximal interior gap indices,
   truncation `DimensionSeq.truncate` ($\alpha'$), post-gap shifting `DimensionSeq.shiftAfterGap`
   ($\alpha''$), and entry decrement `DimensionSeq.predAll`.

## Main declarations

- `Papers.arxiv_2609_04916.DimensionSeq`, `Papers.arxiv_2609_04916.DimensionSeq.delta`,
  `Papers.arxiv_2609_04916.DimensionSeq.top`,
  `Papers.arxiv_2609_04916.DimensionSeq.IsConsecutive`,
  `Papers.arxiv_2609_04916.DimensionSeq.IsBlockEndpoint`,
  `Papers.arxiv_2609_04916.DimensionSeq.truncate`,
  `Papers.arxiv_2609_04916.DimensionSeq.shiftAfterGap`,
  `Papers.arxiv_2609_04916.DimensionSeq.predAll`.

## Source correspondence

- Section 2 (`main.tex`, lines 120–167): dimension sequences
  $I(\ell, m)$, Bruhat order, $\delta(\alpha)$, and maximal block endpoints.
- Section 3 (`main.tex`, lines 360–372): Remark `b` ($\alpha''$).

## Formalization Notes

- Section 2 (`main.tex`, lines 164–180): line 164 defines the terminal block endpoint $p_{u+1} =
  \ell$, whereas lines 166 and 178 write $i = 1, \dots, u$ (omitting $p_{u+1} = \ell$). Following
  line 164, Ghorpade–Singh [Def. 2.1], and the proof usage at `main.tex:449`, `IsBlockEndpoint`
  includes both interior jumps ($\alpha_{i+1} - \alpha_i \ge 2$) and the terminal endpoint
  $i + 1 = \ell$.
-/

public section

namespace Papers.arxiv_2609_04916

open scoped BigOperators

section DimensionSeq

/-- The set $I(\ell, m)$ of strictly increasing $\ell$-tuples of positive integers in
$\{1, \dots, m\}$, represented 0-indexed as a map `seq : Fin ℓ → ℕ`. -/
@[ext]
structure DimensionSeq (ℓ m : ℕ) where
  /-- The underlying 0-indexed sequence of positive integers in $\{1, \dots, m\}$. -/
  seq : Fin ℓ → ℕ
  /-- Each entry is at least $1$. -/
  pos : ∀ i : Fin ℓ, 1 ≤ seq i
  /-- Each entry is at most $m$. -/
  le_m : ∀ i : Fin ℓ, seq i ≤ m
  /-- The sequence is strictly increasing. -/
  strictMono : StrictMono seq

namespace DimensionSeq

variable {ℓ m : ℕ}

instance instCoeFun : CoeFun (DimensionSeq ℓ m) (fun _ ↦ Fin ℓ → ℕ) where
  coe := DimensionSeq.seq

@[simp]
theorem coe_mk (seq : Fin ℓ → ℕ) (pos le_m strictMono) :
    (⟨seq, pos, le_m, strictMono⟩ : DimensionSeq ℓ m) = seq := by
  rfl

/-- Decidable equality on `DimensionSeq ℓ m`. -/
instance instDecidableEq : DecidableEq (DimensionSeq ℓ m) :=
  fun α β ↦ decidable_of_iff (α.seq = β.seq) DimensionSeq.ext_iff.symm

/-- For $i \le j$ in $\mathrm{Fin}\,\ell$, $\alpha_i + j \le \alpha_j + i$. -/
theorem add_index_le_of_le (α : DimensionSeq ℓ m) {i j : Fin ℓ} (hij : i ≤ j) :
    α i + j.1 ≤ α j + i.1 := by
  rcases i with ⟨a, ha⟩; rcases j with ⟨b, hb⟩; change a ≤ b at hij
  induction b with
  | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hij; rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · rfl
    · have h1 := ih (Nat.lt_of_succ_lt hb) (Nat.le_of_lt_succ hlt)
      have h2 : α ⟨b, Nat.lt_of_succ_lt hb⟩ + 1 ≤ α ⟨b + 1, hb⟩ :=
        α.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self b))
      dsimp at h1 h2 ⊢; omega

/-- Every dimension sequence $\alpha \in I(\ell, m)$ satisfies $i + 1 \le \alpha_i$. -/
theorem index_add_one_le (α : DimensionSeq ℓ m) (i : Fin ℓ) : i.1 + 1 ≤ α i := by
  have h := α.add_index_le_of_le (Fin.mk_le_mk.mpr (Nat.zero_le i.1) :
    (⟨0, Nat.zero_lt_of_lt i.2⟩ : Fin ℓ) ≤ i)
  have hp := α.pos ⟨0, Nat.zero_lt_of_lt i.2⟩; dsimp at h; omega

/-- Every dimension sequence $\alpha \in I(\ell, m)$ satisfies $\alpha_i \le m - \ell + (i + 1)$. -/
theorem le_sub_add_index (α : DimensionSeq ℓ m) (i : Fin ℓ) : α i ≤ m - ℓ + (i.1 + 1) := by
  let last : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.2) Nat.one_pos⟩
  have h1 := α.add_index_le_of_le (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2) : i ≤ last)
  have h2 := α.le_m last; have h3 := α.index_add_one_le last; dsimp [last] at h1 h2 h3; omega

/-- If $I(\ell, m)$ is inhabited by some $\alpha$, then $\ell \le m$. -/
theorem le_of_dimensionSeq (α : DimensionSeq ℓ m) : ℓ ≤ m := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact Nat.zero_le m
  · let last : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
    have h1 := α.index_add_one_le last; have h2 := α.le_m last; dsimp [last] at h1 h2; omega

/-- The shifted sequence $i \mapsto \alpha_i - (i + 1)$ is monotone on $\mathrm{Fin}\,\ell$. -/
theorem sub_index_mono (α : DimensionSeq ℓ m) :
    Monotone (fun i : Fin ℓ ↦ α i - (i.1 + 1)) := fun i j hij ↦ by
  dsimp; have := α.add_index_le_of_le hij; have := α.index_add_one_le i
  have := α.index_add_one_le j; omega

/-- The Bruhat partial order on $I(\ell, m)$: $\alpha \le \beta \iff \forall i,\; \alpha_i \le
\beta_i$. -/
instance instLE : LE (DimensionSeq ℓ m) where
  le α β := ∀ i : Fin ℓ, α i ≤ β i

/-- Unfolding characterization of the Bruhat order on `DimensionSeq ℓ m`. -/
@[simp, grind =]
theorem le_iff (α β : DimensionSeq ℓ m) : α ≤ β ↔ ∀ i : Fin ℓ, α i ≤ β i := by
  rfl

instance instPartialOrder : PartialOrder (DimensionSeq ℓ m) where
  le := (· ≤ ·)
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ i := (h₁ i).trans (h₂ i)
  le_antisymm _ _ h₁ h₂ := DimensionSeq.ext (funext fun i ↦ le_antisymm (h₁ i) (h₂ i))

instance instDecidableLE : DecidableLE (DimensionSeq ℓ m) :=
  fun _ _ ↦ Fintype.decidableForallFintype

/-- Equivalence between `DimensionSeq ℓ m` and strictly increasing positive sequences in
`Fin ℓ → Fin (m + 1)`. -/
def equivSubtypeFin :
    DimensionSeq ℓ m ≃
      {f : Fin ℓ → Fin (m + 1) //
        (∀ i : Fin ℓ, 1 ≤ (f i).1) ∧ ∀ i j : Fin ℓ, i < j → f i < f j} where
  toFun α := ⟨fun i ↦ ⟨α i, Nat.lt_succ_of_le (α.le_m i)⟩, α.pos, fun _ _ h ↦ α.strictMono h⟩
  invFun f :=
    ⟨fun i ↦ (f.1 i).1, f.2.1, fun i ↦ Nat.le_of_lt_succ (f.1 i).2, fun _ _ h ↦ f.2.2 _ _ h⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype : Fintype (DimensionSeq ℓ m) :=
  Fintype.ofEquiv _ equivSubtypeFin.symm

/-- The dimension invariant $\delta(\alpha) = \sum_{i=1}^\ell (\alpha_i - i)$. -/
def delta (α : DimensionSeq ℓ m) : ℕ := ∑ i : Fin ℓ, (α i - (i.1 + 1))

/-- Definitional unfolding of `DimensionSeq.delta`. -/
theorem delta_def (α : DimensionSeq ℓ m) : α.delta = ∑ i : Fin ℓ, (α i - (i.1 + 1)) := by
  rfl

/-- The invariant $\delta(\alpha)$ is monotone with respect to the Bruhat order. -/
theorem delta_mono {α β : DimensionSeq ℓ m} (h : α ≤ β) : α.delta ≤ β.delta :=
  Finset.sum_le_sum fun i _ ↦ Nat.sub_le_sub_right (h i) (i.1 + 1)

/-- The top consecutive dimension sequence $(m - \ell + 1, \dots, m) \in I(\ell, m)$. -/
def top (ℓ m : ℕ) (h : ℓ ≤ m) : DimensionSeq ℓ m where
  seq i := m - ℓ + (i.1 + 1)
  pos _ := by omega
  le_m i := by have := i.2; omega
  strictMono _ _ hij := by dsimp; change _ < _ at hij; omega

/-- Definitional unfolding of `DimensionSeq.top`. -/
theorem top_def (ℓ m : ℕ) (h : ℓ ≤ m) :
    (top ℓ m h).seq = fun i : Fin ℓ ↦ m - ℓ + (i.1 + 1) := by
  rfl

/-- Entrywise evaluation of `DimensionSeq.top`. -/
@[simp, grind =]
theorem top_apply (ℓ m : ℕ) (h : ℓ ≤ m) (i : Fin ℓ) : top ℓ m h i = m - ℓ + (i.1 + 1) := by
  rfl

/-- The invariant $\delta$ of `DimensionSeq.top ℓ m h` equals $\ell(m - \ell)$. -/
@[simp, grind =]
theorem delta_top (ℓ m : ℕ) (h : ℓ ≤ m) : (top ℓ m h).delta = ℓ * (m - ℓ) := by
  simp [delta_def]

/-- Every dimension sequence $\alpha \in I(\ell, m)$ satisfies
$\alpha \le \mathrm{top}\,\ell\,m\,h$. -/
theorem le_top (α : DimensionSeq ℓ m) (h : ℓ ≤ m) : α ≤ top ℓ m h :=
  fun i ↦ α.le_sub_add_index i

/-- A dimension sequence $\alpha \in I(\ell, m)$ is consecutive if $\alpha_i + j = \alpha_j + i$
for all $i, j \in \mathrm{Fin}\,\ell$. -/
def IsConsecutive (α : DimensionSeq ℓ m) : Prop := ∀ i j : Fin ℓ, α i + j.1 = α j + i.1

/-- Definitional unfolding of `DimensionSeq.IsConsecutive`. -/
theorem isConsecutive_def (α : DimensionSeq ℓ m) :
    α.IsConsecutive = ∀ i j : Fin ℓ, α i + j.1 = α j + i.1 := by
  rfl

/-- Unfolding characterization of `DimensionSeq.IsConsecutive`. -/
@[simp, grind =]
theorem isConsecutive_iff (α : DimensionSeq ℓ m) :
    α.IsConsecutive ↔ ∀ i j : Fin ℓ, α i + j.1 = α j + i.1 := by
  rfl

instance instDecidablePredIsConsecutive : DecidablePred (IsConsecutive (ℓ := ℓ) (m := m)) :=
  fun α ↦ decidable_of_iff (∀ i j : Fin ℓ, α i + j.1 = α j + i.1) (isConsecutive_iff α).symm

/-- A dimension sequence $\alpha$ is consecutive iff $\alpha_i - (i + 1)$ is constant. -/
theorem isConsecutive_iff_sub_index_eq (α : DimensionSeq ℓ m) :
    α.IsConsecutive ↔ ∀ i j : Fin ℓ, α i - (i.1 + 1) = α j - (j.1 + 1) := by
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩ <;>
    (have := h i j; have := α.index_add_one_le i; have := α.index_add_one_le j; omega)

/-- The top dimension sequence `DimensionSeq.top ℓ m h` is consecutive. -/
theorem isConsecutive_top (ℓ m : ℕ) (h : ℓ ≤ m) : (top ℓ m h).IsConsecutive := by
  intro i j; simp only [top_apply]; omega

/-- An index $i \in \mathrm{Fin}\,\ell$ is a block endpoint of $\alpha \in I(\ell, m)$ if either
$i + 1 = \ell$ or $\alpha_{i+1} - \alpha_i \ge 2$. -/
def IsBlockEndpoint (α : DimensionSeq ℓ m) (i : Fin ℓ) : Prop :=
  ∀ (h : i.1 + 1 < ℓ), α i + 2 ≤ α ⟨i.1 + 1, h⟩

/-- Definitional unfolding of `DimensionSeq.IsBlockEndpoint`. -/
theorem isBlockEndpoint_def (α : DimensionSeq ℓ m) (i : Fin ℓ) :
    α.IsBlockEndpoint i = ∀ (h : i.1 + 1 < ℓ), α i + 2 ≤ α ⟨i.1 + 1, h⟩ := by
  rfl

/-- Unfolding characterization of `DimensionSeq.IsBlockEndpoint`. -/
@[simp, grind =]
theorem isBlockEndpoint_iff (α : DimensionSeq ℓ m) (i : Fin ℓ) :
    α.IsBlockEndpoint i ↔ ∀ (h : i.1 + 1 < ℓ), α i + 2 ≤ α ⟨i.1 + 1, h⟩ := by
  rfl

instance instDecidablePredIsBlockEndpoint (α : DimensionSeq ℓ m) :
    DecidablePred α.IsBlockEndpoint := fun i ↦
  decidable_of_iff (∀ h : i.1 + 1 < ℓ, α i + 2 ≤ α ⟨i.1 + 1, h⟩) (isBlockEndpoint_iff α i).symm

/-- For $1 \le \ell$, the last index $\langle \ell - 1, \dots \rangle \in \mathrm{Fin}\,\ell$ is
always a block endpoint of $\alpha$. -/
theorem isBlockEndpoint_last (α : DimensionSeq ℓ m) (hℓ : 1 ≤ ℓ) :
    α.IsBlockEndpoint ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ := by intro h; dsimp at h; omega

/-- If $i \in \mathrm{Fin}\,\ell$ is not a block endpoint of $\alpha$, then $i + 1 < \ell$ and
$\alpha_{i+1} = \alpha_i + 1$. -/
theorem not_isBlockEndpoint_iff (α : DimensionSeq ℓ m) (i : Fin ℓ) :
    ¬ α.IsBlockEndpoint i ↔ ∃ h : i.1 + 1 < ℓ, α ⟨i.1 + 1, h⟩ = α i + 1 := by
  rw [isBlockEndpoint_iff]; push Not
  refine ⟨fun ⟨h, hlt⟩ ↦ ⟨h, ?_⟩, fun ⟨h, heq⟩ ↦ ⟨h, by omega⟩⟩
  have hmono : α i + 1 ≤ α ⟨i.1 + 1, h⟩ :=
    α.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
  omega

/-- If no index $k$ with $j \le k < p$ is a block endpoint of $\alpha$, then the entries from $j$ to
$p$ are consecutive: $\alpha_p = \alpha_j + (p - j)$ and $\alpha_j - (j + 1) = \alpha_p - (p + 1)$.
-/
theorem eq_add_of_forall_not_isBlockEndpoint (α : DimensionSeq ℓ m) {j p : Fin ℓ} (hjp : j ≤ p)
    (hno : ∀ k : Fin ℓ, j ≤ k → k < p → ¬ α.IsBlockEndpoint k) :
    α p = α j + (p.1 - j.1) ∧ α j - (j.1 + 1) = α p - (p.1 + 1) := by
  suffices h : α p = α j + (p.1 - j.1) by
    refine ⟨h, ?_⟩
    have := α.index_add_one_le j; have := α.index_add_one_le p; have : j.1 ≤ p.1 := hjp; omega
  rcases j with ⟨a, ha⟩; rcases p with ⟨b, hb⟩; revert hjp hno
  induction b with
  | zero =>
    intro hjp _; change a ≤ 0 at hjp; obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hjp; simp
  | succ b ih =>
    intro hjp hno; change a ≤ b + 1 at hjp
    rcases Nat.eq_or_lt_of_le hjp with rfl | hlt
    · simp
    · have hle : a ≤ b := Nat.le_of_lt_succ hlt
      have hb_lt : b < ℓ := Nat.lt_of_succ_lt hb
      have hnot : ¬ α.IsBlockEndpoint ⟨b, hb_lt⟩ :=
        hno ⟨b, hb_lt⟩ (Fin.mk_le_mk.mpr hle) (Fin.mk_lt_mk.mpr (Nat.lt_succ_self b))
      obtain ⟨_, hstep⟩ := (α.not_isBlockEndpoint_iff ⟨b, hb_lt⟩).mp hnot
      have hprev := ih hb_lt (Fin.mk_le_mk.mpr hle) (fun k hjk hkb ↦
        hno k hjk (lt_trans hkb (Fin.mk_lt_mk.mpr (Nat.lt_succ_self b))))
      dsimp at hstep hprev ⊢; omega

/-- For every index $j \in \mathrm{Fin}\,\ell$, there exists a block endpoint $p \ge j$ of $\alpha$
in the same consecutive block. -/
theorem exists_isBlockEndpoint_ge (α : DimensionSeq ℓ m) (j : Fin ℓ) :
    ∃ p : Fin ℓ, j ≤ p ∧ α.IsBlockEndpoint p ∧
      α j - (j.1 + 1) = α p - (p.1 + 1) ∧ α p - α j = p.1 - j.1 := by
  suffices ∀ d : ℕ, ∀ j : Fin ℓ, ℓ - 1 - j.1 ≤ d →
      ∃ p : Fin ℓ, j ≤ p ∧ α.IsBlockEndpoint p ∧
        α j - (j.1 + 1) = α p - (p.1 + 1) ∧ α p - α j = p.1 - j.1 from
    this (ℓ - 1 - j.1) j le_rfl
  intro d
  induction d with
  | zero => exact fun j _ ↦ ⟨j, le_rfl, fun h ↦ by have := j.2; omega, rfl, by simp⟩
  | succ d ih =>
    intro j hd
    by_cases hbp : α.IsBlockEndpoint j
    · exact ⟨j, le_rfl, hbp, rfl, by simp⟩
    · obtain ⟨h, hstep⟩ := (α.not_isBlockEndpoint_iff j).mp hbp
      let j' : Fin ℓ := ⟨j.1 + 1, h⟩
      obtain ⟨p, hj'p, hp, hsub, hdiff⟩ := ih j' (by dsimp [j']; omega)
      have hjp : j ≤ p := le_trans (Fin.mk_le_mk.mpr (Nat.le_succ j.1)) hj'p
      have hj'_le_p : α j' ≤ α p := α.strictMono.monotone hj'p
      have hj1 := α.index_add_one_le j; have hp1 := α.index_add_one_le p
      dsimp [j'] at hsub hdiff hj'_le_p; exact ⟨p, hjp, hp, by omega, by omega⟩

/-- For a consecutive dimension sequence $\alpha \in I(\ell, m)$, an index
$i \in \mathrm{Fin}\,\ell$ is a block endpoint if and only if $i + 1 = \ell$. -/
theorem IsConsecutive.isBlockEndpoint_iff {α : DimensionSeq ℓ m} (hα : α.IsConsecutive)
    (i : Fin ℓ) : α.IsBlockEndpoint i ↔ i.1 + 1 = ℓ := by
  refine ⟨fun hi ↦ ?_, fun hi hlt ↦ by omega⟩
  by_contra hne
  have hlt : i.1 + 1 < ℓ := by have := i.2; omega
  have h1 := hi hlt; have h2 := hα i ⟨i.1 + 1, hlt⟩; dsimp at h2; omega

/-- If $\alpha \in I(\ell, m)$ is not consecutive, there exists a largest interior block endpoint
$k$ with $k + 1 < \ell$ and $\alpha_{k+1} - \alpha_k \ge 2$, after which all entries are
consecutive. -/
theorem exists_max_gap_of_not_isConsecutive {α : DimensionSeq ℓ m} (hnc : ¬ α.IsConsecutive) :
    ∃ k : Fin ℓ, k.1 + 1 < ℓ ∧ α.IsBlockEndpoint k ∧
      ∀ j : Fin ℓ, k < j → j.1 + 1 < ℓ → ¬ α.IsBlockEndpoint j := by
  let S : Finset (Fin ℓ) := Finset.univ.filter fun j : Fin ℓ ↦ j.1 + 1 < ℓ ∧ α.IsBlockEndpoint j
  have hS : S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    apply hnc; intro i j
    rcases le_total i j with hij | hji
    · have h1 := (α.eq_add_of_forall_not_isBlockEndpoint hij fun r _ hrj hbp ↦ by
        have hrl : r.1 + 1 < ℓ := lt_of_le_of_lt hrj j.2
        have : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrl, hbp⟩
        rw [h0] at this; exact Finset.notMem_empty r this).1
      have : i.1 ≤ j.1 := hij; omega
    · have h1 := (α.eq_add_of_forall_not_isBlockEndpoint hji fun r _ hri hbp ↦ by
        have hrl : r.1 + 1 < ℓ := lt_of_le_of_lt hri i.2
        have : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrl, hbp⟩
        rw [h0] at this; exact Finset.notMem_empty r this).1
      have : j.1 ≤ i.1 := hji; omega
  let k := S.max' hS
  have hk_mem := Finset.mem_filter.mp (S.max'_mem hS)
  refine ⟨k, hk_mem.2.1, hk_mem.2.2, fun j hkj hj hjbp ↦ ?_⟩
  exact not_le_of_gt hkj (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hjbp⟩))

/-- The truncated dimension sequence $\alpha' = (\alpha_1, \dots, \alpha_\ell) \in I(\ell, m)$
of $\alpha \in I(\ell + 1, m)$. -/
def truncate (α : DimensionSeq (ℓ + 1) m) : DimensionSeq ℓ m where
  seq i := α i.castSucc
  pos i := α.pos i.castSucc
  le_m i := α.le_m i.castSucc
  strictMono _ _ h := α.strictMono (Fin.castSucc_lt_castSucc_iff.mpr h)

@[simp, grind =]
theorem truncate_apply (α : DimensionSeq (ℓ + 1) m) (i : Fin ℓ) :
    α.truncate i = α i.castSucc := by
  rfl

/-- Splitting $\delta(\alpha)$ as $\delta(\alpha') + (\alpha_\ell - \ell)$ for
$\alpha \in I(\ell + 1, m)$. -/
theorem delta_eq_delta_truncate_add (α : DimensionSeq (ℓ + 1) m) :
    α.delta = α.truncate.delta + (α (Fin.last ℓ) - (ℓ + 1)) := by
  simp [delta_def, Fin.sum_univ_castSucc]

/-- After an interior gap index $k$ ($k + 1 < \ell$ and $\alpha_{k+1} \ge \alpha_k + 2$), shifting
entries $i > k$ down by $1$ defines $\alpha'' \in I(\ell, m - 1)$ (Remark `b`). -/
def shiftAfterGap (α : DimensionSeq ℓ m) (k : Fin ℓ) (hk : k.1 + 1 < ℓ)
    (hgap : α.IsBlockEndpoint k) : DimensionSeq ℓ (m - 1) where
  seq i := if i ≤ k then α i else α i - 1
  pos i := by
    by_cases hi : i ≤ k
    · simpa [hi] using α.pos i
    · have hki : k < i := lt_of_not_ge hi
      have h1 : α k + 2 ≤ α ⟨k.1 + 1, hk⟩ := hgap hk
      have h2 : α ⟨k.1 + 1, hk⟩ ≤ α i := α.strictMono.monotone (Fin.mk_le_mk.mpr hki)
      have := α.pos k
      simp only [hi, ↓reduceIte]; omega
  le_m i := by
    by_cases hi : i ≤ k
    · have h1 : α i ≤ α k := α.strictMono.monotone hi
      have h2 : α k + 2 ≤ α ⟨k.1 + 1, hk⟩ := hgap hk
      have h3 := α.le_m ⟨k.1 + 1, hk⟩
      simp only [hi, ↓reduceIte]; omega
    · have h3 := α.le_m i; simp only [hi, ↓reduceIte]; omega
  strictMono i j hij := by
    dsimp
    by_cases hi : i ≤ k <;> by_cases hj : j ≤ k
    · simp only [hi, hj, ↓reduceIte]; exact α.strictMono hij
    · have hk1j : (⟨k.1 + 1, hk⟩ : Fin ℓ) ≤ j := Fin.mk_le_mk.mpr (lt_of_not_ge hj)
      have h1 : α i ≤ α k := α.strictMono.monotone hi
      have h2 : α k + 2 ≤ α ⟨k.1 + 1, hk⟩ := hgap hk
      have h3 : α ⟨k.1 + 1, hk⟩ ≤ α j := α.strictMono.monotone hk1j
      simp only [hi, hj, ↓reduceIte]; omega
    · exact (hi (le_trans (le_of_lt hij) hj)).elim
    · have hki : k < i := lt_of_not_ge hi
      have h1 : α k + 2 ≤ α ⟨k.1 + 1, hk⟩ := hgap hk
      have h2 : α ⟨k.1 + 1, hk⟩ ≤ α i := α.strictMono.monotone (Fin.mk_le_mk.mpr hki)
      have h3 : α i < α j := α.strictMono hij
      have := α.pos k
      simp only [hi, hj, ↓reduceIte]; omega

@[simp, grind =]
theorem shiftAfterGap_apply (α : DimensionSeq ℓ m) (k : Fin ℓ) (hk : k.1 + 1 < ℓ)
    (hgap : α.IsBlockEndpoint k) (i : Fin ℓ) :
    α.shiftAfterGap k hk hgap i = if i ≤ k then α i else α i - 1 := by
  rfl

/-- Shifting down by $1$ after a gap index $k$ decreases $\delta(\alpha)$ by $\ell - (k + 1)$. -/
theorem delta_shiftAfterGap (α : DimensionSeq ℓ m) (k : Fin ℓ) (hk : k.1 + 1 < ℓ)
    (hgap : α.IsBlockEndpoint k) :
    (α.shiftAfterGap k hk hgap).delta = α.delta - (ℓ - (k.1 + 1)) := by
  have hterm : ∀ i : Fin ℓ,
      ((α.shiftAfterGap k hk hgap i - (i.1 + 1)) + if i ≤ k then 0 else 1) = α i - (i.1 + 1) := by
    intro i; simp only [shiftAfterGap_apply]
    by_cases hi : i ≤ k
    · simp [hi]
    · have hki : (⟨k.1 + 1, hk⟩ : Fin ℓ) ≤ i := Fin.mk_le_mk.mpr (lt_of_not_ge hi)
      have hadd := α.add_index_le_of_le hki
      have h2 : α k + 2 ≤ α ⟨k.1 + 1, hk⟩ := hgap hk
      have h4 := α.index_add_one_le k
      dsimp at hadd; simp only [hi, ↓reduceIte]; omega
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ ↦ hterm i)
  rw [Finset.sum_add_distrib] at hsum
  have hcnt : (∑ i : Fin ℓ, if i ≤ k then 0 else 1) = ℓ - (k.1 + 1) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one,
      ← Fintype.card_fin (ℓ - (k.1 + 1)), ← Finset.card_univ]
    refine Finset.card_bij'
      (fun i _ ↦ (⟨i.1 - (k.1 + 1), by have := i.2; omega⟩ : Fin (ℓ - (k.1 + 1))))
      (fun t _ ↦ ⟨k.1 + 1 + t.1, by have := t.2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun t _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Fin.not_le.mpr (Fin.mk_lt_mk.mpr (by omega))⟩)
      (fun i hi ↦ Fin.ext (by
        have hlt : k.1 < i.1 := Fin.not_le.mp (Finset.mem_filter.mp hi).2
        change k.1 + 1 + (i.1 - (k.1 + 1)) = i.1; omega))
      (fun t _ ↦ Fin.ext (by change (k.1 + 1 + t.1) - (k.1 + 1) = t.1; omega))
  rw [hcnt, ← delta_def, ← delta_def] at hsum; omega

/-- If $\alpha \in I(\ell, m)$ satisfies $1 < \alpha_0$ (e.g., $\alpha$ consecutive ending at
$m$ with $\ell < m$), decrementing every entry yields $\alpha - 1 \in I(\ell, m - 1)$. -/
def predAll (α : DimensionSeq ℓ m) (hpos : ∀ i : Fin ℓ, 2 ≤ α i) : DimensionSeq ℓ (m - 1) where
  seq i := α i - 1
  pos i := by have := hpos i; omega
  le_m i := by have := α.le_m i; omega
  strictMono i j hij := by dsimp; have := α.strictMono hij; have := hpos i; omega

@[simp, grind =]
theorem predAll_apply (α : DimensionSeq ℓ m) (hpos : ∀ i : Fin ℓ, 2 ≤ α i) (i : Fin ℓ) :
    α.predAll hpos i = α i - 1 := by
  rfl

/-- Decrementing all entries of $\alpha \in I(\ell, m)$ decreases $\delta(\alpha)$ by $\ell$. -/
theorem delta_predAll (α : DimensionSeq ℓ m) (hpos : ∀ i : Fin ℓ, 2 ≤ α i) :
    (α.predAll hpos).delta = α.delta - ℓ := by
  have hsum : (α.predAll hpos).delta + ℓ = α.delta := by
    calc (α.predAll hpos).delta + ℓ
        = (∑ i : Fin ℓ, (α.predAll hpos i - (i.1 + 1))) + ∑ _ : Fin ℓ, 1 := by
          simp [delta_def]
      _ = ∑ i : Fin ℓ, ((α.predAll hpos i - (i.1 + 1)) + 1) := by
          rw [← Finset.sum_add_distrib]
      _ = α.delta := by
          rw [delta_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h0 : (⟨0, Nat.zero_lt_of_lt i.2⟩ : Fin ℓ) ≤ i := Fin.mk_le_mk.mpr (Nat.zero_le _)
          have hadd := α.add_index_le_of_le h0
          have h2 := hpos ⟨0, Nat.zero_lt_of_lt i.2⟩
          dsimp at hadd
          simp only [predAll_apply]; omega
  omega

end DimensionSeq

end DimensionSeq

end Papers.arxiv_2609_04916

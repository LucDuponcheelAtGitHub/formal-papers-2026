module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Set.Card
import Papers.arxiv_2610_39637.Defs

/-!
# Rapidly Growing Rigid Sets and Additive Shift Rigidity in `Λ + Λ`

This module formalizes Subsection 12.3 ("Rigid sets", `sections/integers_B.tex`, lines 814–868) of
Shisheng Li and Yong Su, *Solutions to several problems on infinite sumset configurations*
(`arXiv:2610.39637v1`), establishing `ℓ¹ ≤ 8` integer linear independence, unique unordered-pair
representation in `Λ + Λ`, and additive rectangle rigidity (`lem_rigid`, `lem_R`, `cor_R`) for
dissociated sequences `Λ = {λ_0 < λ_1 < ⋯}` satisfying `λ_j > 8 ∑_{i < j} λ_i`, instantiated on
`λ_j = 9^{j + 1}` (`Λ = {9^j : j ≥ 1}`):

* **Dissociated scale sequences (`IsRigidSeq`, `nineRigidSeq`, `rigidSet`)**: rapidly growing
  positive integer sequences with ratio growth exceeding `8`, instantiated on powers of `9`.
* **Bounded-`ℓ¹` independence and unique pair representation (`lem_rigid`, `rigidPair`)**: any
  integer linear relation `∑ e_j λ_j = 0` with `∑ |e_j| ≤ 8` has `e_j = 0` everywhere; hence
  every `n ∈ Λ + Λ` admits a unique unordered-pair representation `P(n) = {λ, λ'}` as a multiset
  of two elements of `Λ`.
* **Rectangle shift rigidity (`lem_R`, `lem_R_mono`, `cor_R`)**: whenever `X, Γ ⊆ ℤ` satisfy
  `|X| ≥ 2`, `|Γ| ≥ 2`, and `X + Γ ⊆ Λ + Λ`, there exists a unique shift `t = t(X, Γ) ∈ ℤ` with
  `X - t ⊆ Λ`, `Γ + t ⊆ Λ`, and `P(x + c) = {x - t, c + t}` for all `x ∈ X`, `c ∈ Γ`, invariant
  under passing to subsets `X' ⊆ X`, `Γ' ⊆ Γ` of size `≥ 2`, and specializing to infinite
  sumsets `B + C ⊆ Λ + Λ`.

## Main declarations

* `Papers.arxiv_2610_39637.IsRigidSeq`, `Papers.arxiv_2610_39637.nineRigidSeq`,
  `Papers.arxiv_2610_39637.isRigidSeq_nineRigidSeq`, `Papers.arxiv_2610_39637.rigidSet`:
  dissociated scale condition, canonical `9^{j + 1}` instance, and integer image `Λ ⊆ ℤ`.
* `Papers.arxiv_2610_39637.lem_rigid`, `Papers.arxiv_2610_39637.lem_rigid_finsupp`,
  `Papers.arxiv_2610_39637.rigid_multiset_eq`, `Papers.arxiv_2610_39637.lem_rigid_pair`,
  `Papers.arxiv_2610_39637.existsUnique_rigid_pair`, `Papers.arxiv_2610_39637.rigidPair`:
  `ℓ¹ ≤ 8` independence and unique multiset pair representation `P(n)` on `Λ + Λ`.
* `Papers.arxiv_2610_39637.IsRigidShift`, `Papers.arxiv_2610_39637.lem_R`,
  `Papers.arxiv_2610_39637.rigidShiftVal`, `Papers.arxiv_2610_39637.lem_R_mono`,
  `Papers.arxiv_2610_39637.cor_R`, `Papers.arxiv_2610_39637.cor_R_nat`: unique shift theorem
  and infinite sumset corollary.

## Source correspondence

* `sections/integers_B.tex` (Section 12, lines 814–868):
  * Lines 816–817: `IsRigidSeq`, `nineRigidSeq`, `isRigidSeq_nineRigidSeq`, `rigidSet`.
  * Lemma 12.11 (lines 819–830): `lem_rigid`, `lem_rigid_finsupp`,
    `rigid_multiset_eq`, `lem_rigid_pair`, `existsUnique_rigid_pair`, `rigidPair`,
    `lem_rigid_sidon`.
  * Lemma 12.12 (lines 832–861): `IsRigidShift`, `lem_R`, `lem_R_encard`, `rigidShiftVal`,
    `lem_R_mono`.
  * Corollary 12.13 (lines 863–866): `cor_R`, `cor_R_nat`.

## Formalization Notes

None.
-/

public section

open Finset Set
open scoped Pointwise

namespace Papers.arxiv_2610_39637

/-! ### 1. Dissociated Scale Sequences and `ℓ¹ ≤ 8` Linear Independence (`lem_rigid`) -/

section RigidSequence

/-- Rapidly growing dissociated sequence `Λ = {λ_0 < λ_1 < ⋯} ⊆ ℕ_{≥ 1}` satisfying
`λ_j > 8 ∑_{i < j} λ_i` for every `j : ℕ` (corresponding to `λ_{j+1} > 8 (λ_1 + ⋯ + λ_j)` when
1-indexed). -/
def IsRigidSeq (lam : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, 8 * ∑ i ∈ Finset.range j, lam i < lam j

lemma isRigidSeq_def (lam : ℕ → ℕ) :
    IsRigidSeq lam = ∀ j : ℕ, 8 * ∑ i ∈ Finset.range j, lam i < lam j := by
  rfl

/-- Canonical geometric rigid sequence `λ_j = 9^{j + 1}` (`Λ = {9^1, 9^2, 9^3, ...}`). -/
def nineRigidSeq (j : ℕ) : ℕ :=
  9 ^ (j + 1)

lemma nineRigidSeq_def (j : ℕ) : nineRigidSeq j = 9 ^ (j + 1) := by
  rfl

/-- Concrete intended-domain witness: `nineRigidSeq` (`9^{j + 1}`) satisfies `IsRigidSeq`. -/
theorem isRigidSeq_nineRigidSeq : IsRigidSeq nineRigidSeq := by
  have hident : ∀ j : ℕ, 8 * ∑ i ∈ Finset.range j, 9 ^ (i + 1) + 9 = 9 ^ (j + 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, mul_add, pow_succ 9 (j + 1)]
      omega
  intro j
  have hj := hident j
  simp only [nineRigidSeq]
  omega

/-- The integer image `Λ = {(λ_j : ℤ) : j ∈ ℕ} ⊆ ℤ` of a scale sequence `lam : ℕ → ℕ`. -/
def rigidSet (lam : ℕ → ℕ) : Set ℤ :=
  Set.range fun j : ℕ ↦ (lam j : ℤ)

lemma rigidSet_def (lam : ℕ → ℕ) :
    rigidSet lam = Set.range fun j : ℕ ↦ (lam j : ℤ) := by
  rfl

@[simp, grind =]
lemma mem_rigidSet_iff {lam : ℕ → ℕ} {z : ℤ} :
    z ∈ rigidSet lam ↔ ∃ j : ℕ, (lam j : ℤ) = z :=
  Iff.rfl

@[simp]
lemma mem_rigidSet_add_rigidSet_iff {lam : ℕ → ℕ} {z : ℤ} :
    z ∈ rigidSet lam + rigidSet lam ↔ ∃ a b : ℕ, (lam a : ℤ) + (lam b : ℤ) = z := by
  simp only [Set.mem_add, mem_rigidSet_iff]
  exact ⟨fun ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, h⟩ ↦ ⟨a, b, h⟩,
    fun ⟨a, b, h⟩ ↦ ⟨lam a, ⟨a, rfl⟩, lam b, ⟨b, rfl⟩, h⟩⟩

/-- Every entry `lam j` of a rigid sequence lies in `posNatSet` (`1 ≤ lam j`). -/
theorem IsRigidSeq.one_le {lam : ℕ → ℕ} (h : IsRigidSeq lam) (j : ℕ) : 1 ≤ lam j := by
  have hj := h j
  omega

/-- Every rigid sequence `lam : ℕ → ℕ` is strictly increasing. -/
theorem IsRigidSeq.strictMono {lam : ℕ → ℕ} (h : IsRigidSeq lam) : StrictMono lam := by
  intro i j hij
  have hle : lam i ≤ ∑ k ∈ Finset.range j, lam k :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hij)
  have hj := h j
  have hi := h.one_le i
  omega

/-- Every rigid sequence `lam : ℕ → ℕ` is injective. -/
theorem IsRigidSeq.injective {lam : ℕ → ℕ} (h : IsRigidSeq lam) : Function.Injective lam :=
  h.strictMono.injective

/-- **Bounded-`ℓ¹` integer linear independence (`lem_rigid`)**: if `∑_{j ∈ s} e_j λ_j = 0` with
`e_j ∈ ℤ` and `∑_{j ∈ s} |e_j| ≤ 8`, then `e_j = 0` for all `j ∈ s`. -/
theorem lem_rigid {lam : ℕ → ℕ} (h : IsRigidSeq lam) (s : Finset ℕ) (e : ℕ → ℤ)
    (he : ∑ j ∈ s, |e j| ≤ 8) (hz : ∑ j ∈ s, e j * (lam j : ℤ) = 0) :
    ∀ j ∈ s, e j = 0 := by
  classical
  by_contra hne
  push Not at hne
  set T : Finset ℕ := s.filter fun j ↦ e j ≠ 0
  have hT : T.Nonempty := by
    obtain ⟨j, hj, hj0⟩ := hne
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hj0⟩⟩
  set J : ℕ := T.max' hT
  have hJ : J ∈ T := T.max'_mem hT
  have hsT : ∑ j ∈ T, e j * (lam j : ℤ) = ∑ j ∈ s, e j * (lam j : ℤ) :=
    Finset.sum_filter_of_ne fun j _ hj h0 ↦ hj (by rw [h0, zero_mul])
  rw [← hsT, ← Finset.add_sum_erase T _ hJ] at hz
  have hle8 : ∀ j ∈ s, |e j| ≤ 8 := fun j hj ↦
    (Finset.single_le_sum (fun i _ ↦ abs_nonneg (e i)) hj).trans he
  have hsub : T.erase J ⊆ Finset.range J := by
    intro j hj
    rw [Finset.mem_erase] at hj
    exact Finset.mem_range.mpr (lt_of_le_of_ne (T.le_max' j hj.2) hj.1)
  have hbound : |∑ j ∈ T.erase J, e j * (lam j : ℤ)| < (lam J : ℤ) := by
    calc |∑ j ∈ T.erase J, e j * (lam j : ℤ)|
        ≤ ∑ j ∈ T.erase J, |e j * (lam j : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ T.erase J, 8 * (lam j : ℤ) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [abs_mul, Nat.abs_cast]
          have hj8 := hle8 j (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
          exact mul_le_mul_of_nonneg_right hj8 (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range J, 8 * (lam j : ℤ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ((8 * ∑ j ∈ Finset.range J, lam j : ℕ) : ℤ) := by
          push_cast
          rw [Finset.mul_sum]
      _ < (lam J : ℤ) := by exact_mod_cast h J
  have heJ : 1 ≤ |e J| := Int.one_le_abs (Finset.mem_filter.mp hJ).2
  have h1 : |e J * (lam J : ℤ)| = |∑ j ∈ T.erase J, e j * (lam j : ℤ)| := by
    rw [eq_neg_of_add_eq_zero_left hz, abs_neg]
  rw [abs_mul, Nat.abs_cast] at h1
  have hge : (lam J : ℤ) ≤ |e J| * (lam J : ℤ) := le_mul_of_one_le_left (Nat.cast_nonneg _) heJ
  linarith

/-- `Finsupp` formulation of `lem_rigid`: any finitely supported `e : ℕ →₀ ℤ` with
`∑ |e_j| ≤ 8` and `∑ e_j λ_j = 0` vanishes identically. -/
theorem lem_rigid_finsupp {lam : ℕ → ℕ} (h : IsRigidSeq lam) (e : ℕ →₀ ℤ)
    (he : e.sum (fun _ c ↦ |c|) ≤ 8) (hz : e.sum (fun j c ↦ c * (lam j : ℤ)) = 0) :
    e = 0 := by
  ext j
  by_cases hj : j ∈ e.support
  · exact lem_rigid h e.support e he hz j hj
  · exact Finsupp.notMem_support_iff.mp hj

private lemma multiset_sum_map_eq_sum_count (M : Multiset ℕ) (f : ℕ → ℤ) {s : Finset ℕ}
    (hs : M.toFinset ⊆ s) :
    (M.map f).sum = ∑ j ∈ s, (M.count j : ℤ) * f j := by
  classical
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  exact Finset.sum_subset hs fun j _ hj ↦ by
    rw [Multiset.count_eq_zero.mpr (by simpa using hj)]
    simp

/-- Multiset equality consequence of `lem_rigid`: if `|M| + |N| ≤ 8` and
`∑_{i ∈ M} λ_i = ∑_{i ∈ N} λ_i`, then `M = N` as multisets of indices. -/
theorem rigid_multiset_eq {lam : ℕ → ℕ} (h : IsRigidSeq lam) {M N : Multiset ℕ}
    (hc : Multiset.card M + Multiset.card N ≤ 8) (hs : (M.map lam).sum = (N.map lam).sum) :
    M = N := by
  classical
  set s : Finset ℕ := (M + N).toFinset
  set e : ℕ → ℤ := fun j ↦ (M.count j : ℤ) - (N.count j : ℤ)
  have hMs : M.toFinset ⊆ s := fun j hj ↦ by
    simp only [s, Multiset.mem_toFinset, Multiset.mem_add] at hj ⊢
    exact Or.inl hj
  have hNs : N.toFinset ⊆ s := fun j hj ↦ by
    simp only [s, Multiset.mem_toFinset, Multiset.mem_add] at hj ⊢
    exact Or.inr hj
  have key := lem_rigid h s e ?_ ?_
  · ext j
    by_cases hj : j ∈ s
    · have hj0 := key j hj
      simp only [e] at hj0
      omega
    · simp only [s, Multiset.mem_toFinset, Multiset.mem_add, not_or] at hj
      rw [Multiset.count_eq_zero.mpr hj.1, Multiset.count_eq_zero.mpr hj.2]
  · calc ∑ j ∈ s, |e j| ≤ ∑ j ∈ s, (((M + N).count j : ℕ) : ℤ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simp only [e, Multiset.count_add]
          push_cast
          rw [abs_le]
          constructor <;> linarith [(Nat.cast_nonneg (M.count j) : (0 : ℤ) ≤ _),
            (Nat.cast_nonneg (N.count j) : (0 : ℤ) ≤ _)]
      _ = ((Multiset.card (M + N) : ℕ) : ℤ) := by
          rw [← Multiset.toFinset_sum_count_eq]
          push_cast
          rfl
      _ ≤ 8 := by
          rw [Multiset.card_add]
          exact_mod_cast hc
  · have h1 := multiset_sum_map_eq_sum_count M (fun j ↦ (lam j : ℤ)) hMs
    have h2 := multiset_sum_map_eq_sum_count N (fun j ↦ (lam j : ℤ)) hNs
    have h3 : (M.map fun j ↦ (lam j : ℤ)).sum = (N.map fun j ↦ (lam j : ℤ)).sum := by
      have hcast := congrArg (fun n : ℕ ↦ (n : ℤ)) hs
      simpa [Multiset.map_map] using hcast
    simp only [e, sub_mul, Finset.sum_sub_distrib, ← h1, ← h2, h3, sub_self]

private lemma multiset_pair_eq_pair_iff {α : Type*} {a b c d : α} :
    ({a, b} : Multiset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ ({c, d} : Multiset α) := h ▸ by simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Or.inl ⟨rfl, by simpa using h⟩
    · rw [Multiset.pair_comm c a] at h
      exact Or.inr ⟨rfl, by simpa using h⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Multiset.pair_comm _ _

/-- **Unique unordered-pair index representation (`lem_rigid`)**: if `λ_a + λ_b = λ_c + λ_d`, then
`{a, b} = {c, d}` as unordered pairs. -/
theorem lem_rigid_pair {lam : ℕ → ℕ} (h : IsRigidSeq lam) {a b c d : ℕ}
    (heq : lam a + lam b = lam c + lam d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [← multiset_pair_eq_pair_iff]
  exact rigid_multiset_eq h (by simp) (by simpa using heq)

/-- Integer-cast form of `lem_rigid_pair`. -/
theorem lem_rigid_pair_int {lam : ℕ → ℕ} (h : IsRigidSeq lam) {a b c d : ℕ}
    (heq : (lam a : ℤ) + (lam b : ℤ) = (lam c : ℤ) + (lam d : ℤ)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  lem_rigid_pair h (by exact_mod_cast heq)

/-- **Sidon difference property**: if `λ_a - λ_b = λ_c - λ_d ≠ 0`, then `a = c` and `b = d`. -/
theorem lem_rigid_sidon {lam : ℕ → ℕ} (h : IsRigidSeq lam) {a b c d : ℕ}
    (heq : (lam a : ℤ) - (lam b : ℤ) = (lam c : ℤ) - (lam d : ℤ))
    (hne : (lam a : ℤ) - (lam b : ℤ) ≠ 0) :
    a = c ∧ b = d := by
  rcases lem_rigid_pair_int h (a := a) (b := d) (c := c) (d := b) (by linarith) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd (sub_self _) hne

/-- **Unique multiset representation on `Λ + Λ` (`lem_rigid`)**: every `n ∈ Λ + Λ` has a unique
representation `P = {u, v}` (`u, v ∈ Λ`, `u + v = n`) as a two-element multiset in `ℤ`. -/
theorem existsUnique_rigid_pair {lam : ℕ → ℕ} (h : IsRigidSeq lam) {n : ℤ}
    (hn : n ∈ rigidSet lam + rigidSet lam) :
    ∃! P : Multiset ℤ, ∃ u ∈ rigidSet lam, ∃ v ∈ rigidSet lam, P = {u, v} ∧ u + v = n := by
  obtain ⟨a, b, rfl⟩ := mem_rigidSet_add_rigidSet_iff.mp hn
  refine ⟨{(lam a : ℤ), (lam b : ℤ)}, ⟨lam a, ⟨a, rfl⟩, lam b, ⟨b, rfl⟩, rfl, rfl⟩, ?_⟩
  rintro P ⟨_, ⟨c, rfl⟩, _, ⟨d, rfl⟩, rfl, heq⟩
  rcases lem_rigid_pair_int h heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Multiset.pair_comm _ _

/-- Canonical unordered pair `P(n) = {λ, λ'}` (`Multiset ℤ`) representing `n ∈ Λ + Λ` (and `0` off
`Λ + Λ`). -/
noncomputable def rigidPair (lam : ℕ → ℕ) (n : ℤ) : Multiset ℤ := by
  classical
  exact if hn : ∃ q : ℕ × ℕ, (lam q.1 : ℤ) + (lam q.2 : ℤ) = n then
    {(lam hn.choose.1 : ℤ), (lam hn.choose.2 : ℤ)} else 0

/-- On any sum `λ_a + λ_b`, `rigidPair lam` recovers the unordered pair `{λ_a, λ_b}`. -/
@[simp]
theorem rigidPair_add {lam : ℕ → ℕ} (h : IsRigidSeq lam) (a b : ℕ) :
    rigidPair lam ((lam a : ℤ) + (lam b : ℤ)) = {(lam a : ℤ), (lam b : ℤ)} := by
  classical
  have hex : ∃ q : ℕ × ℕ, (lam q.1 : ℤ) + (lam q.2 : ℤ) = (lam a : ℤ) + (lam b : ℤ) :=
    ⟨(a, b), rfl⟩
  change (if hn : ∃ q : ℕ × ℕ, (lam q.1 : ℤ) + (lam q.2 : ℤ) = (lam a : ℤ) + (lam b : ℤ) then
    {(lam hn.choose.1 : ℤ), (lam hn.choose.2 : ℤ)} else 0) = _
  simp only [hex, ↓reduceDIte]
  rcases lem_rigid_pair_int h hex.choose_spec with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Multiset.pair_comm]

/-- If `u, v ∈ Λ`, then `rigidPair lam (u + v) = {u, v}`. -/
theorem rigidPair_eq_of_mem_rigidSet {lam : ℕ → ℕ} (h : IsRigidSeq lam) {u v : ℤ}
    (hu : u ∈ rigidSet lam) (hv : v ∈ rigidSet lam) :
    rigidPair lam (u + v) = {u, v} := by
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := hv
  exact rigidPair_add h a b

end RigidSequence

/-! ### 2. Additive Rectangle Shift Rigidity (`lem_R` and `cor_R`) -/

section RectangleRigidity

/-- Shift relation `IsRigidShift lam X Γ t`: `x - t ∈ Λ` for all `x ∈ X`, `c + t ∈ Λ` for all
`c ∈ Γ`, and `P(x + c) = {x - t, c + t}` for all `x ∈ X`, `c ∈ Γ`. -/
def IsRigidShift (lam : ℕ → ℕ) (X Γ : Set ℤ) (t : ℤ) : Prop :=
  (∀ x ∈ X, x - t ∈ rigidSet lam) ∧
    (∀ c ∈ Γ, c + t ∈ rigidSet lam) ∧
    ∀ x ∈ X, ∀ c ∈ Γ, rigidPair lam (x + c) = {x - t, c + t}

lemma isRigidShift_def (lam : ℕ → ℕ) (X Γ : Set ℤ) (t : ℤ) :
    IsRigidShift lam X Γ t =
      ((∀ x ∈ X, x - t ∈ rigidSet lam) ∧
        (∀ c ∈ Γ, c + t ∈ rigidSet lam) ∧
        ∀ x ∈ X, ∀ c ∈ Γ, rigidPair lam (x + c) = {x - t, c + t}) := by
  rfl

private lemma isRigidShift_of_mem {lam : ℕ → ℕ} (h : IsRigidSeq lam) {X Γ : Set ℤ} {t : ℤ}
    (h1 : ∀ x ∈ X, x - t ∈ rigidSet lam) (h2 : ∀ c ∈ Γ, c + t ∈ rigidSet lam) :
    IsRigidShift lam X Γ t := by
  refine ⟨h1, h2, fun x hx c hc ↦ ?_⟩
  have hsum : x + c = (x - t) + (c + t) := by ring
  rw [hsum]
  exact rigidPair_eq_of_mem_rigidSet h (h1 x hx) (h2 c hc)

private lemma rigid_shift_unique_one_row {lam : ℕ → ℕ} (h : IsRigidSeq lam) {x c1 c2 t t' : ℤ}
    (hc : c1 ≠ c2) (hx : x - t ∈ rigidSet lam) (hx' : x - t' ∈ rigidSet lam)
    (h1 : c1 + t ∈ rigidSet lam) (h1' : c1 + t' ∈ rigidSet lam)
    (h2 : c2 + t ∈ rigidSet lam) (h2' : c2 + t' ∈ rigidSet lam) :
    t = t' := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨a', ha'⟩ := hx'
  have key : ∀ c : ℤ, c + t ∈ rigidSet lam → c + t' ∈ rigidSet lam →
      t = t' ∨ x - t = c + t' := by
    rintro c ⟨b, hb⟩ ⟨b', hb'⟩
    rcases lem_rigid_pair_int h (a := a) (b := b) (c := a') (d := b')
      (by linarith) with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases key c1 h1 h1' with heq | heq1
  · exact heq
  rcases key c2 h2 h2' with heq | heq2
  · exact heq
  exact absurd (by linarith) hc

private lemma multiset_cancel_disjoint {P Q P' R : Multiset ℕ} (h : P + Q = P' + R)
    (hd : ∀ z ∈ P, z ∉ R) (hc : Multiset.card P' ≤ Multiset.card P) :
    P = P' := by
  classical
  refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr fun z ↦ ?_) hc
  by_cases hz : z ∈ P
  · have hcnt := congrArg (Multiset.count z) h
    simp only [Multiset.count_add, Multiset.count_eq_zero.mpr (hd z hz)] at hcnt
    omega
  · rw [Multiset.count_eq_zero.mpr hz]
    exact Nat.zero_le _

private lemma two_rows_shift {lam : ℕ → ℕ} (h : IsRigidSeq lam) {x1 x2 : ℤ} (hx : x1 ≠ x2)
    {Γ : Set ℤ} {c1 c2 : ℤ} (hc1 : c1 ∈ Γ) (hc2 : c2 ∈ Γ) (hc : c1 ≠ c2)
    (hΓ : ∀ c ∈ Γ, x1 + c ∈ rigidSet lam + rigidSet lam ∧
      x2 + c ∈ rigidSet lam + rigidSet lam) :
    ∃ t : ℤ, x1 - t ∈ rigidSet lam ∧ x2 - t ∈ rigidSet lam ∧ ∀ c ∈ Γ, c + t ∈ rigidSet lam := by
  have good : ∃ u u' v : ℕ, ∃ c0 ∈ Γ,
      x1 + c0 = (lam u : ℤ) + (lam v : ℤ) ∧ x2 + c0 = (lam u' : ℤ) + (lam v : ℤ) := by
    by_contra hng
    push Not at hng
    have disj : ∀ c ∈ Γ, ∀ a1 b1 a2 b2 : ℕ,
        (lam a1 : ℤ) + (lam b1 : ℤ) = x1 + c →
        (lam a2 : ℤ) + (lam b2 : ℤ) = x2 + c →
        ∀ z ∈ ({a1, b1} : Multiset ℕ), z ∉ ({a2, b2} : Multiset ℕ) := by
      intro c hc' a1 b1 a2 b2 e1 e2 z hz hz'
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz hz'
      rcases hz with rfl | rfl <;> rcases hz' with hq | hq
      · exact hng b1 b2 z c hc' (by linarith) (by rw [← e2, hq]; ring)
      · exact hng b1 a2 z c hc' (by linarith) (by rw [← e2, hq])
      · exact hng a1 b2 z c hc' e1.symm (by rw [← e2, hq]; ring)
      · exact hng a1 a2 z c hc' e1.symm (by rw [← e2, hq])
    obtain ⟨h1c1, h2c1⟩ := hΓ c1 hc1
    obtain ⟨h1c2, h2c2⟩ := hΓ c2 hc2
    obtain ⟨a1, b1, e1⟩ := mem_rigidSet_add_rigidSet_iff.mp h1c1
    obtain ⟨a2, b2, e2⟩ := mem_rigidSet_add_rigidSet_iff.mp h2c1
    obtain ⟨a1', b1', e1'⟩ := mem_rigidSet_add_rigidSet_iff.mp h1c2
    obtain ⟨a2', b2', e2'⟩ := mem_rigidSet_add_rigidSet_iff.mp h2c2
    have hrel : (({a1, b1} + {a2', b2'} : Multiset ℕ).map lam).sum =
        (({a1', b1'} + {a2, b2} : Multiset ℕ).map lam).sum := by
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton]
      have hid : (x1 + c1) + (x2 + c2) = (x1 + c2) + (x2 + c1) := by ring
      rw [← e1, ← e2, ← e1', ← e2'] at hid
      have hcast : ((lam a1 + lam b1 + (lam a2' + lam b2') : ℕ) : ℤ) =
          ((lam a1' + lam b1' + (lam a2 + lam b2) : ℕ) : ℤ) := by
        push_cast
        linarith
      exact_mod_cast hcast
    have hms := rigid_multiset_eq h (by simp) hrel
    have hP := multiset_cancel_disjoint hms (disj c1 hc1 a1 b1 a2 b2 e1 e2) (by simp)
    have heq_sum : (lam a1 : ℤ) + (lam b1 : ℤ) = (lam a1' : ℤ) + (lam b1' : ℤ) := by
      have hmap := congrArg (fun M : Multiset ℕ ↦ (M.map lam).sum) hP
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.map_singleton, Multiset.sum_singleton] at hmap
      exact_mod_cast hmap
    exact hc (by linarith)
  obtain ⟨u, u', v, c0, _, f1, f2⟩ := good
  have huu : u ≠ u' := by
    rintro rfl
    exact hx (by linarith)
  refine ⟨x1 - (lam u : ℤ), ⟨u, by ring⟩, ⟨u', by linarith⟩, fun c hc' ↦ ?_⟩
  obtain ⟨h1c, h2c⟩ := hΓ c hc'
  obtain ⟨a1, b1, e1⟩ := mem_rigidSet_add_rigidSet_iff.mp h1c
  obtain ⟨a2, b2, e2⟩ := mem_rigidSet_add_rigidSet_iff.mp h2c
  have hrel :
      (({a1, b1, u'} : Multiset ℕ).map lam).sum = (({a2, b2, u} : Multiset ℕ).map lam).sum := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    have hid : (x1 + c) - (x2 + c) = (x1 + c0) - (x2 + c0) := by ring
    rw [← e1, ← e2, f1, f2] at hid
    have hcast : ((lam a1 + (lam b1 + lam u') : ℕ) : ℤ) =
        ((lam a2 + (lam b2 + lam u) : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast hcast
  have hms := rigid_multiset_eq h (by simp) hrel
  have hu_mem : u ∈ ({a1, b1, u'} : Multiset ℕ) := hms ▸ by simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu_mem
  rcases hu_mem with rfl | rfl | rfl
  · exact ⟨b1, by linarith⟩
  · exact ⟨a1, by linarith⟩
  · exact absurd rfl huu

/-- **Rectangle shift rigidity (`lem_R`)**: for any `X, Γ ⊆ ℤ` with `X.Nontrivial` (`|X| ≥ 2`),
`Γ.Nontrivial` (`|Γ| ≥ 2`), and `X + Γ ⊆ Λ + Λ`, there exists a unique `t ∈ ℤ` satisfying
`IsRigidShift lam X Γ t`. -/
theorem lem_R {lam : ℕ → ℕ} (h : IsRigidSeq lam) {X Γ : Set ℤ} (hX : X.Nontrivial)
    (hΓ : Γ.Nontrivial) (hXΓ : X + Γ ⊆ rigidSet lam + rigidSet lam) :
    ∃! t : ℤ, IsRigidShift lam X Γ t := by
  obtain ⟨x1, hx1, x2, hx2, hx⟩ := hX
  obtain ⟨c1, hc1, c2, hc2, hc⟩ := hΓ
  have hmem : ∀ x ∈ X, ∀ c ∈ Γ, x + c ∈ rigidSet lam + rigidSet lam :=
    fun x hx' c hc' ↦ hXΓ ⟨x, hx', c, hc', rfl⟩
  obtain ⟨t, ht1, -, htc⟩ :=
    two_rows_shift h hx hc1 hc2 hc fun c hc' ↦ ⟨hmem x1 hx1 c hc', hmem x2 hx2 c hc'⟩
  refine ⟨t, isRigidShift_of_mem h (fun x hx' ↦ ?_) htc, fun t' ht' ↦ ?_⟩
  · by_cases hxx : x = x1
    · rwa [hxx]
    obtain ⟨t', ht1', htx', htc'⟩ :=
      two_rows_shift h (Ne.symm hxx) hc1 hc2 hc fun c hc' ↦ ⟨hmem x1 hx1 c hc', hmem x hx' c hc'⟩
    have htt' := rigid_shift_unique_one_row h hc ht1 ht1'
      (htc c1 hc1) (htc' c1 hc1) (htc c2 hc2) (htc' c2 hc2)
    rwa [htt']
  · exact (rigid_shift_unique_one_row h hc ht1 (ht'.1 x1 hx1)
      (htc c1 hc1) (ht'.2.1 c1 hc1) (htc c2 hc2) (ht'.2.1 c2 hc2)).symm

/-- `encard` formulation of `lem_R` (`2 ≤ X.encard` and `2 ≤ Γ.encard`). -/
theorem lem_R_encard {lam : ℕ → ℕ} (h : IsRigidSeq lam) {X Γ : Set ℤ}
    (hX : 2 ≤ X.encard) (hΓ : 2 ≤ Γ.encard) (hXΓ : X + Γ ⊆ rigidSet lam + rigidSet lam) :
    ∃! t : ℤ, IsRigidShift lam X Γ t := by
  have h12 : (1 : ℕ∞) < 2 := by norm_num
  exact lem_R h (Set.one_lt_encard_iff_nontrivial.mp (lt_of_lt_of_le h12 hX))
    (Set.one_lt_encard_iff_nontrivial.mp (lt_of_lt_of_le h12 hΓ)) hXΓ

/-- Canonical shift `t(X, Γ) ∈ ℤ` attached to subsets `X, Γ ⊆ ℤ` (taking `0` off the domain of
`lem_R`). -/
noncomputable def rigidShiftVal (lam : ℕ → ℕ) (X Γ : Set ℤ) : ℤ := by
  classical
  exact if hex : ∃ t : ℤ, IsRigidShift lam X Γ t then hex.choose else 0

/-- Specification of `rigidShiftVal` under the hypotheses of `lem_R`. -/
theorem rigidShiftVal_spec {lam : ℕ → ℕ} (h : IsRigidSeq lam) {X Γ : Set ℤ}
    (hX : X.Nontrivial) (hΓ : Γ.Nontrivial) (hXΓ : X + Γ ⊆ rigidSet lam + rigidSet lam) :
    IsRigidShift lam X Γ (rigidShiftVal lam X Γ) := by
  classical
  have hex : ∃ t : ℤ, IsRigidShift lam X Γ t := (lem_R h hX hΓ hXΓ).exists
  change IsRigidShift lam X Γ (if h' : ∃ t : ℤ, IsRigidShift lam X Γ t then h'.choose else 0)
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

/-- **Monotonicity of the unique shift (`lem_R`, second assertion)**: if `X' ⊆ X` and `Γ' ⊆ Γ`
with `|X'| ≥ 2` and `|Γ'| ≥ 2`, then any valid shifts `t'` for `(X', Γ')` and `t` for `(X, Γ)`
coincide (`t(X', Γ') = t(X, Γ)`). -/
theorem lem_R_mono {lam : ℕ → ℕ} (h : IsRigidSeq lam) {X Γ X' Γ' : Set ℤ}
    (hX' : X'.Nontrivial) (hΓ' : Γ'.Nontrivial) (hXX : X' ⊆ X) (hΓΓ : Γ' ⊆ Γ)
    {t t' : ℤ} (ht : IsRigidShift lam X Γ t) (ht' : IsRigidShift lam X' Γ' t') :
    t' = t := by
  obtain ⟨x1, hx1, -, -, -⟩ := hX'
  obtain ⟨c1, hc1, c2, hc2, hc⟩ := hΓ'
  exact rigid_shift_unique_one_row h hc (ht'.1 x1 hx1) (ht.1 x1 (hXX hx1))
    (ht'.2.1 c1 hc1) (ht.2.1 c1 (hΓΓ hc1)) (ht'.2.1 c2 hc2) (ht.2.1 c2 (hΓΓ hc2))

/-- Value equality `rigidShiftVal lam X' Γ' = rigidShiftVal lam X Γ` for nontrivial subsets
`X' ⊆ X` and `Γ' ⊆ Γ` when `X + Γ ⊆ Λ + Λ`. -/
theorem rigidShiftVal_mono {lam : ℕ → ℕ} (h : IsRigidSeq lam) {X Γ X' Γ' : Set ℤ}
    (hX : X.Nontrivial) (hΓ : Γ.Nontrivial) (hX' : X'.Nontrivial) (hΓ' : Γ'.Nontrivial)
    (hXX : X' ⊆ X) (hΓΓ : Γ' ⊆ Γ) (hXΓ : X + Γ ⊆ rigidSet lam + rigidSet lam) :
    rigidShiftVal lam X' Γ' = rigidShiftVal lam X Γ := by
  have hX'Γ' : X' + Γ' ⊆ rigidSet lam + rigidSet lam :=
    (Set.add_subset_add hXX hΓΓ).trans hXΓ
  exact lem_R_mono h hX' hΓ' hXX hΓΓ
    (rigidShiftVal_spec h hX hΓ hXΓ) (rigidShiftVal_spec h hX' hΓ' hX'Γ')

/-- **Infinite sumset shift corollary (`cor_R`)**: if `B, C ⊆ ℤ` are infinite and
`B + C ⊆ Λ + Λ`, then there exists `t ∈ ℤ` with `B - t ⊆ Λ`, `C + t ⊆ Λ`, and
`P(b + c) = {b - t, c + t}` for all `b ∈ B`, `c ∈ C`. -/
theorem cor_R {lam : ℕ → ℕ} (h : IsRigidSeq lam) {B C : Set ℤ} (hB : B.Infinite)
    (hC : C.Infinite) (hBC : B + C ⊆ rigidSet lam + rigidSet lam) :
    ∃ t : ℤ, IsRigidShift lam B C t :=
  (lem_R h hB.nontrivial hC.nontrivial hBC).exists

/-- Explicit index-extraction corollary of `cor_R` for infinite subsets `B, C ⊆ ℕ`. -/
theorem cor_R_nat {lam : ℕ → ℕ} (h : IsRigidSeq lam) {B C : Set ℕ} (hB : B.Infinite)
    (hC : C.Infinite)
    (hBC : ∀ b ∈ B, ∀ c ∈ C, ∃ i j : ℕ, b + c = lam i + lam j) :
    ∃ (t : ℤ) (jb jc : ℕ → ℕ),
      (∀ b ∈ B, (b : ℤ) - t = (lam (jb b) : ℤ)) ∧
        (∀ c ∈ C, (c : ℤ) + t = (lam (jc c) : ℤ)) := by
  have hBC' : (((↑) : ℕ → ℤ) '' B) + (((↑) : ℕ → ℤ) '' C) ⊆ rigidSet lam + rigidSet lam := by
    rintro _ ⟨_, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
    obtain ⟨i, j, heq⟩ := hBC b hb c hc
    exact mem_rigidSet_add_rigidSet_iff.mpr ⟨i, j, by
      change (lam i : ℤ) + (lam j : ℤ) = (b : ℤ) + (c : ℤ); exact_mod_cast heq.symm⟩
  obtain ⟨t, ht1, ht2, -⟩ := cor_R h (hB.image Nat.cast_injective.injOn)
    (hC.image Nat.cast_injective.injOn) hBC'
  have h1 : ∀ b : ℕ, ∃ j : ℕ, b ∈ B → (b : ℤ) - t = (lam j : ℤ) := fun b ↦ by
    by_cases hb : b ∈ B
    · obtain ⟨j, hj⟩ := ht1 (b : ℤ) ⟨b, hb, rfl⟩
      exact ⟨j, fun _ ↦ hj.symm⟩
    · exact ⟨0, fun h' ↦ absurd h' hb⟩
  have h2 : ∀ c : ℕ, ∃ j : ℕ, c ∈ C → (c : ℤ) + t = (lam j : ℤ) := fun c ↦ by
    by_cases hc : c ∈ C
    · obtain ⟨j, hj⟩ := ht2 (c : ℤ) ⟨c, hc, rfl⟩
      exact ⟨j, fun _ ↦ hj.symm⟩
    · exact ⟨0, fun h' ↦ absurd h' hc⟩
  choose jb hjb using h1
  choose jc hjc using h2
  exact ⟨t, jb, jc, hjb, hjc⟩

/-- Unordered index matching for shifted representations `(b : ℤ) - t = λ_{j_b}` and
`(c : ℤ) + t = λ_{j_c}` when `b + c = λ_x + λ_y`. -/
theorem rigid_pair_shift_nat {lam : ℕ → ℕ} (h : IsRigidSeq lam) {b c j j' x y : ℕ} {t : ℤ}
    (hb : (b : ℤ) - t = (lam j : ℤ)) (hc : (c : ℤ) + t = (lam j' : ℤ))
    (heq : b + c = lam x + lam y) :
    (j = x ∧ j' = y) ∨ (j = y ∧ j' = x) := by
  have heq' : (b : ℤ) + (c : ℤ) = (lam x : ℤ) + (lam y : ℤ) := by exact_mod_cast heq
  exact lem_rigid_pair_int h (by linarith)

end RectangleRigidity

end Papers.arxiv_2610_39637

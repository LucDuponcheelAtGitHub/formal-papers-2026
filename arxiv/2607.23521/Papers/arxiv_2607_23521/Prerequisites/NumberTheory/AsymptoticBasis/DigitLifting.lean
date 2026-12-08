module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takayuki Kuriyama, "Additive Bases from Primitive Dyck Words: Regular Underapproximations,
Motzkin Coding, and Digit Lifting", arXiv:2607.23521 (v1), https://arxiv.org/abs/2607.23521.
Original paper copyright (c) 2026 Takayuki Kuriyama, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.NumberTheory.AsymptoticBasis.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-!
# Interval Digit Lifting and Constructive Logarithmic-Stage Tail Propagation

This module formalizes interval digit lifting for iterated sumsets, base-`b` and base-`4` tail
propagation from bounded seed intervals, a computable recursive tail-representation algorithm
`Nat.digitLiftingTailRep` with logarithmic stage complexity `Nat.digitLiftingStages`, and concrete
positive and sharpness witnesses in base `4`.

## Main declarations

- `Set.Icc_add_mul_subset_nsmul_int`, `Set.Icc_add_mul_subset_nsmul_nat`: interval digit lifting
  for `ℤ` and `ℕ`.
- `Set.digitClosureTwo_iff_forall`, `Set.Icc_four_mul_subset_nsmul_nat`,
  `Set.Icc_four_mul_subset_nsmul_int`: two-digit closure and base-`4` interval digit lifting.
- `Set.Ici_subset_nsmul_of_Icc_subset`, `Set.Ici_subset_nsmul_four_of_Icc_subset`,
  `Set.Ici_subset_nsmul_four_of_Icc_subset_int`: base-`b` and base-`4` tail propagation.
- `Nat.digitLiftingTailRep`: computable recursive tail-representation algorithm on `[M, ∞)`.
- `Nat.digitLiftingStages`, `Nat.digitLiftingStages_def`, `Nat.digitLiftingStages_zero`,
  `Nat.digitLiftingStages_of_le`, `Nat.digitLiftingStages_of_ge`,
  `Nat.pow_mul_le_of_digitLiftingStages`, `Nat.digitLiftingStages_le_log`,
  `Nat.one_add_digitLiftingStages_le_real`, `Nat.isBigO_one_add_digitLiftingStages`,
  `Nat.isBigO_mul_one_add_digitLiftingStages`: stage count, geometric lower bound, logarithmic
  upper bounds, and `O(log (n / M))` / `O(k * log (n / M))` complexity bounds.
- `Set.digitLiftingWitnessSet`, `Set.mem_digitLiftingWitnessSet_iff`,
  `Set.digitLiftingWitnessSet_closure`, `Set.four_notMem_three_nsmul_digitLiftingWitnessSet`,
  `Set.not_Ici_three_subset_three_nsmul_digitLiftingWitnessSet`,
  `Set.Ici_six_subset_three_nsmul_digitLiftingWitnessSet`,
  `Set.three_notMem_two_nsmul_digitLiftingWitnessSet`,
  `Set.eleven_mem_two_nsmul_digitLiftingWitnessSet`,
  `Set.fifteen_notMem_two_nsmul_digitLiftingWitnessSet`,
  `Set.eleven_mem_two_nsmul_of_closure_of_Icc`, `Set.digitLiftingSharpSet`,
  `Set.mem_digitLiftingSharpSet_iff`, `Set.digitLiftingSharpSet_closure`,
  `Set.Ici_three_subset_three_nsmul_digitLiftingSharpSet`,
  `Set.Icc_two_nine_subset_two_nsmul_digitLiftingSharpSet`,
  `Set.twentyOne_notMem_two_nsmul_digitLiftingSharpSet`,
  `Set.pow_add_five_notMem_two_nsmul_digitLiftingSharpSet`: concrete base-`4` positive and
  sharpness witnesses.
-/

@[expose] public section

open scoped Pointwise

namespace Set

/-! ### 1. Interval Digit Lifting -/

private lemma Icc_add_Icc_subset_int {u₁ v₁ u₂ v₂ : ℤ} (h₁ : u₁ ≤ v₁) (h₂ : u₂ ≤ v₂) :
    Set.Icc (u₁ + u₂) (v₁ + v₂) ⊆ Set.Icc u₁ v₁ + Set.Icc u₂ v₂ := by
  intro z hz
  rw [Set.mem_Icc] at hz
  rw [Set.mem_add]
  refine ⟨max u₁ (z - v₂), ⟨le_max_left _ _, max_le h₁ (by omega)⟩,
    z - max u₁ (z - v₂), ⟨by omega, by omega⟩, by omega⟩

private lemma Icc_add_Icc_subset_nat {u₁ v₁ u₂ v₂ : ℕ} (h₁ : u₁ ≤ v₁) (h₂ : u₂ ≤ v₂) :
    Set.Icc (u₁ + u₂) (v₁ + v₂) ⊆ Set.Icc u₁ v₁ + Set.Icc u₂ v₂ := by
  intro z hz
  rw [Set.mem_Icc] at hz
  rw [Set.mem_add]
  refine ⟨max u₁ (z - v₂), ⟨le_max_left _ _, max_le h₁ (by omega)⟩,
    z - max u₁ (z - v₂), ⟨by omega, by omega⟩, by omega⟩

/-- Interval digit lifting on `ℤ`: if `((b * ·) '' A) + Set.Icc α β ⊆ A` with `α ≤ β`, then for
every `k ≥ 1` and `m ∈ k • A`, the lifted interval `[b * m + k * α, b * m + k * β]` lies in
`k • A`. -/
theorem Icc_add_mul_subset_nsmul_int {b α β : ℤ} (hαβ : α ≤ β) {A : Set ℤ}
    (hA : ((b * ·) '' A) + Set.Icc α β ⊆ A) {k : ℕ} (hk : 1 ≤ k) {m : ℤ}
    (hm : m ∈ k • A) :
    Set.Icc (b * m + (k : ℤ) * α) (b * m + (k : ℤ) * β) ⊆ k • A := by
  induction k, hk using Nat.le_induction generalizing m with
  | base =>
    rw [one_nsmul] at hm ⊢
    intro z hz
    rw [Set.mem_Icc, Nat.cast_one, one_mul, one_mul] at hz
    apply hA
    rw [Set.mem_add]
    exact ⟨b * m, ⟨m, hm, rfl⟩, z - b * m, ⟨by omega, by omega⟩, by omega⟩
  | succ k hk ih =>
    rw [succ_nsmul, Set.mem_add] at hm
    obtain ⟨m₁, hm₁, a, ha, rfl⟩ := hm
    have hsub₁ : Set.Icc (b * m₁ + (k : ℤ) * α) (b * m₁ + (k : ℤ) * β) ⊆ k • A :=
      ih hm₁
    have hsub₂ : Set.Icc (b * a + α) (b * a + β) ⊆ A := by
      intro z hz
      rw [Set.mem_Icc] at hz
      apply hA
      rw [Set.mem_add]
      exact ⟨b * a, ⟨a, ha, rfl⟩, z - b * a, ⟨by omega, by omega⟩, by omega⟩
    have hle₁ : b * m₁ + (k : ℤ) * α ≤ b * m₁ + (k : ℤ) * β := by nlinarith
    have hle₂ : b * a + α ≤ b * a + β := by linarith
    have heq :
        Set.Icc (b * (m₁ + a) + ((k + 1 : ℕ) : ℤ) * α)
          (b * (m₁ + a) + ((k + 1 : ℕ) : ℤ) * β) =
          Set.Icc ((b * m₁ + (k : ℤ) * α) + (b * a + α))
            ((b * m₁ + (k : ℤ) * β) + (b * a + β)) := by
      push_cast
      ring_nf
    rw [succ_nsmul, heq]
    exact (Icc_add_Icc_subset_int hle₁ hle₂).trans (Set.add_subset_add hsub₁ hsub₂)

/-- Interval digit lifting on `ℕ`: if `((b * ·) '' A) + Set.Icc α β ⊆ A` with `α ≤ β`, then for
every `k ≥ 1` and `m ∈ k • A`, the lifted interval `[b * m + k * α, b * m + k * β]` lies in
`k • A`. -/
theorem Icc_add_mul_subset_nsmul_nat {b α β : ℕ} (hαβ : α ≤ β) {A : Set ℕ}
    (hA : ((b * ·) '' A) + Set.Icc α β ⊆ A) {k : ℕ} (hk : 1 ≤ k) {m : ℕ}
    (hm : m ∈ k • A) :
    Set.Icc (b * m + k * α) (b * m + k * β) ⊆ k • A := by
  induction k, hk using Nat.le_induction generalizing m with
  | base =>
    rw [one_nsmul] at hm ⊢
    intro z hz
    rw [Set.mem_Icc, one_mul, one_mul] at hz
    apply hA
    rw [Set.mem_add]
    exact ⟨b * m, ⟨m, hm, rfl⟩, z - b * m, ⟨by omega, by omega⟩, by omega⟩
  | succ k hk ih =>
    rw [succ_nsmul, Set.mem_add] at hm
    obtain ⟨m₁, hm₁, a, ha, rfl⟩ := hm
    have hsub₁ : Set.Icc (b * m₁ + k * α) (b * m₁ + k * β) ⊆ k • A := ih hm₁
    have hsub₂ : Set.Icc (b * a + α) (b * a + β) ⊆ A := by
      intro z hz
      rw [Set.mem_Icc] at hz
      apply hA
      rw [Set.mem_add]
      exact ⟨b * a, ⟨a, ha, rfl⟩, z - b * a, ⟨by omega, by omega⟩, by omega⟩
    have hle₁ : b * m₁ + k * α ≤ b * m₁ + k * β :=
      Nat.add_le_add_left (Nat.mul_le_mul_left k hαβ) (b * m₁)
    have hle₂ : b * a + α ≤ b * a + β := Nat.add_le_add_left hαβ (b * a)
    have heq :
        Set.Icc (b * (m₁ + a) + (k + 1) * α) (b * (m₁ + a) + (k + 1) * β) =
          Set.Icc ((b * m₁ + k * α) + (b * a + α)) ((b * m₁ + k * β) + (b * a + β)) := by
      ring_nf
    rw [succ_nsmul, heq]
    exact (Icc_add_Icc_subset_nat hle₁ hle₂).trans (Set.add_subset_add hsub₁ hsub₂)

/-- Pointwise characterization of closure under `a ↦ b * a + 1` and `a ↦ b * a + 2`. -/
theorem digitClosureTwo_iff_forall (b : ℕ) (A : Set ℕ) :
    ((b * ·) '' A) + ({1, 2} : Set ℕ) ⊆ A ↔ ∀ a ∈ A, b * a + 1 ∈ A ∧ b * a + 2 ∈ A := by
  constructor
  · intro hA a ha
    refine ⟨hA (Set.mem_add.mpr ⟨b * a, ⟨a, ha, rfl⟩, 1, by simp, rfl⟩),
      hA (Set.mem_add.mpr ⟨b * a, ⟨a, ha, rfl⟩, 2, by simp, rfl⟩)⟩
  · rintro hA x ⟨u, ⟨a, ha, rfl⟩, d, hd, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl
    · exact (hA a ha).1
    · exact (hA a ha).2

/-- Base-`4` interval digit lifting on `ℕ`: if `((4 * ·) '' A) + ({1, 2} : Set ℕ) ⊆ A`, then
for every `k ≥ 1` and `m ∈ k • A`, `Set.Icc (4 * m + k) (4 * m + 2 * k) ⊆ k • A`. -/
theorem Icc_four_mul_subset_nsmul_nat {A : Set ℕ}
    (hA : ((4 * ·) '' A) + ({1, 2} : Set ℕ) ⊆ A) {k : ℕ} (hk : 1 ≤ k) {m : ℕ}
    (hm : m ∈ k • A) :
    Set.Icc (4 * m + k) (4 * m + 2 * k) ⊆ k • A := by
  have hIcc : ({1, 2} : Set ℕ) = Set.Icc 1 2 := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
    omega
  rw [hIcc] at hA
  have h := Icc_add_mul_subset_nsmul_nat (by decide : 1 ≤ 2) hA hk hm
  simpa [mul_one, mul_comm k 2] using h

/-- Base-`4` interval digit lifting on `ℤ`: if `((4 * ·) '' A) + ({1, 2} : Set ℤ) ⊆ A`, then
for every `k ≥ 1` and `m ∈ k • A`, `Set.Icc (4 * m + k) (4 * m + 2 * k) ⊆ k • A`. -/
theorem Icc_four_mul_subset_nsmul_int {A : Set ℤ}
    (hA : ((4 * ·) '' A) + ({1, 2} : Set ℤ) ⊆ A) {k : ℕ} (hk : 1 ≤ k) {m : ℤ}
    (hm : m ∈ k • A) :
    Set.Icc (4 * m + (k : ℤ)) (4 * m + 2 * (k : ℤ)) ⊆ k • A := by
  have hIcc : ({1, 2} : Set ℤ) = Set.Icc (1 : ℤ) 2 := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
    omega
  rw [hIcc] at hA
  have h := Icc_add_mul_subset_nsmul_int (by decide : (1 : ℤ) ≤ 2) hA hk hm
  simpa [mul_one, mul_comm (k : ℤ) 2] using h

/-! ### 2. Base-b and Base-4 Tail Propagation -/

private lemma div_sub_lt_self {b k n : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n - k) / b < n := by
  have hn_pos : 0 < n := by omega
  calc
    (n - k) / b ≤ n / b := Nat.div_le_div_right (Nat.sub_le n k)
    _ < n := Nat.div_lt_self hn_pos (by omega)

/-- Base-`b` tail propagation on `ℕ`: for `b ≥ 2`, `k ≥ 1` with `b - 1 ≤ k`, and `M ≥ 1`, if
`((b * ·) '' A) + ({1, 2} : Set ℕ) ⊆ A` and `Set.Icc M (b * M + k - 1) ⊆ k • A`, then
`Set.Ici M ⊆ k • A`. -/
theorem Ici_subset_nsmul_of_Icc_subset {b k M : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hkb : b - 1 ≤ k) (hM : 1 ≤ M) {A : Set ℕ}
    (hA : ((b * ·) '' A) + ({1, 2} : Set ℕ) ⊆ A)
    (hseed : Set.Icc M (b * M + k - 1) ⊆ k • A) :
    Set.Ici M ⊆ k • A := by
  have hIcc : ({1, 2} : Set ℕ) = Set.Icc 1 2 := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
    omega
  have hA' : ((b * ·) '' A) + Set.Icc 1 2 ⊆ A := hIcc ▸ hA
  intro n hn
  rw [Set.mem_Ici] at hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hle : n ≤ b * M + k - 1
    · exact hseed ⟨hn, hle⟩
    · have h1 : 1 ≤ b * M := Nat.mul_pos (by omega) hM
      have hbm_le : b * M + k ≤ n := by omega
      let m : ℕ := (n - k) / b
      have hb_pos : 0 < b := by omega
      have hm_ge : M ≤ m := (Nat.le_div_iff_mul_le hb_pos).mpr (by rw [Nat.mul_comm]; omega)
      have hm_lt : m < n := div_sub_lt_self hb hk (by omega)
      have hm_mem : m ∈ k • A := ih m hm_lt hm_ge
      have hsub := Icc_add_mul_subset_nsmul_nat (by decide : 1 ≤ 2) hA' hk hm_mem
      have hdiv_mod : b * m + (n - k) % b = n - k := Nat.div_add_mod (n - k) b
      have hmod_lt : (n - k) % b < b := Nat.mod_lt (n - k) hb_pos
      have hn_mem : n ∈ Set.Icc (b * m + k * 1) (b * m + k * 2) := by
        rw [Set.mem_Icc]
        omega
      exact hsub hn_mem

/-- Base-`4` tail propagation on `ℕ`: for `k ≥ 3` and `M ≥ 1`, if
`((4 * ·) '' A) + ({1, 2} : Set ℕ) ⊆ A` and `Set.Icc M (4 * M + k - 1) ⊆ k • A`, then
`Set.Ici M ⊆ k • A`. -/
theorem Ici_subset_nsmul_four_of_Icc_subset {k M : ℕ} (hk : 3 ≤ k) (hM : 1 ≤ M) {A : Set ℕ}
    (hA : ((4 * ·) '' A) + ({1, 2} : Set ℕ) ⊆ A)
    (hseed : Set.Icc M (4 * M + k - 1) ⊆ k • A) :
    Set.Ici M ⊆ k • A :=
  Ici_subset_nsmul_of_Icc_subset (by decide : 2 ≤ 4) (by omega) (by omega) hM hA hseed

/-- Base-`4` tail propagation on `ℤ`: for `k ≥ 3` and `M ≥ 1`, if
`((4 * ·) '' A) + ({1, 2} : Set ℤ) ⊆ A` and `Set.Icc M (4 * M + k - 1) ⊆ k • A`, then
`Set.Ici M ⊆ k • A`. -/
theorem Ici_subset_nsmul_four_of_Icc_subset_int {k : ℕ} (hk : 3 ≤ k) {M : ℤ} (hM : 1 ≤ M)
    {A : Set ℤ} (hA : ((4 * ·) '' A) + ({1, 2} : Set ℤ) ⊆ A)
    (hseed : Set.Icc M (4 * M + (k : ℤ) - 1) ⊆ k • A) :
    Set.Ici M ⊆ k • A := by
  intro n hn
  rw [Set.mem_Ici] at hn
  obtain ⟨d, hd⟩ : ∃ d : ℕ, n = M + d := ⟨(n - M).toNat, by omega⟩
  subst hd
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hle : M + (d : ℤ) ≤ 4 * M + (k : ℤ) - 1
    · exact hseed ⟨hn, hle⟩
    · have h4M_le : 4 * M + (k : ℤ) ≤ M + (d : ℤ) := by omega
      let m : ℤ := (M + (d : ℤ) - (k : ℤ)) / 4
      have hm_ge : M ≤ m := Int.le_ediv_of_mul_le (by decide : (0 : ℤ) < 4) (by omega)
      have hdiv_mod : (M + (d : ℤ) - (k : ℤ)) % 4 + 4 * m = M + (d : ℤ) - (k : ℤ) :=
        Int.emod_add_mul_ediv _ 4
      have hmod_nonneg : 0 ≤ (M + (d : ℤ) - (k : ℤ)) % 4 :=
        Int.emod_nonneg _ (by decide)
      have hmod_lt : (M + (d : ℤ) - (k : ℤ)) % 4 < 4 :=
        Int.emod_lt_of_pos _ (by decide)
      have hm_lt : m < M + (d : ℤ) := by omega
      obtain ⟨d', hd'⟩ : ∃ d' : ℕ, m = M + (d' : ℤ) := ⟨(m - M).toNat, by omega⟩
      have hd'_lt : d' < d := by omega
      have hm_mem : m ∈ k • A := hd' ▸ ih d' hd'_lt (hd' ▸ hm_ge)
      have hsub := Icc_four_mul_subset_nsmul_int hA (by omega : 1 ≤ k) hm_mem
      have hn_mem : M + (d : ℤ) ∈ Set.Icc (4 * m + (k : ℤ)) (4 * m + 2 * (k : ℤ)) := by
        rw [Set.mem_Icc]
        omega
      exact hsub hn_mem

end Set

namespace Nat

/-! ### 3. Constructive Recursive Tail Algorithm and Logarithmic Stage Complexity -/

private lemma sum_ite_lt_eq {k r : ℕ} (hrk : r ≤ k) :
    (∑ i : Fin k, if i.1 < r then 1 else 0) = r := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < r then 1 else 0)]
  have hfilt : (Finset.range k).filter (· < r) = Finset.range r := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [Finset.sum_boole, hfilt, Finset.card_range, Nat.cast_id]

private lemma digitLifting_le_div {b k M n : ℕ} (hb : 2 ≤ b) (hM : 1 ≤ M)
    (hle : ¬ n ≤ b * M + k - 1) : M ≤ (n - k) / b := by
  have hb_pos : 0 < b := by omega
  have h1 : 1 ≤ b * M := Nat.mul_pos hb_pos hM
  exact (Nat.le_div_iff_mul_le hb_pos).mpr (by rw [Nat.mul_comm]; omega)

private lemma digitLifting_div_lt {b k M n : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hle : ¬ n ≤ b * M + k - 1) : (n - k) / b < n := by
  have h1 : 1 ≤ b * M := Nat.mul_pos (by omega) hM
  exact Set.div_sub_lt_self hb hk (by omega)

/-- Constructive recursive tail-representation algorithm: given `b ≥ 2`, `k ≥ b - 1` (`k ≥ 1`),
`M ≥ 1`, closure of `A : Set ℕ` under `a ↦ b * a + 1` and `a ↦ b * a + 2`, and a seed representation
table on `[M, b * M + k - 1]`, produces a `k`-tuple in `A` summing to `n` for every `n ≥ M`. -/
def digitLiftingTailRep (b k M : ℕ) (hb : 2 ≤ b) (hk : 1 ≤ k) (hkb : b - 1 ≤ k)
    (hM : 1 ≤ M) (A : Set ℕ) (hA1 : ∀ a ∈ A, b * a + 1 ∈ A)
    (hA2 : ∀ a ∈ A, b * a + 2 ∈ A)
    (seed : ∀ n, M ≤ n → n ≤ b * M + k - 1 →
      { f : Fin k → ℕ // (∀ i, f i ∈ A) ∧ ∑ i, f i = n })
    (n : ℕ) (hn : M ≤ n) :
    { f : Fin k → ℕ // (∀ i, f i ∈ A) ∧ ∑ i, f i = n } :=
  if hle : n ≤ b * M + k - 1 then
    seed n hn hle
  else
    let prev := digitLiftingTailRep b k M hb hk hkb hM A hA1 hA2 seed ((n - k) / b)
      (by exact digitLifting_le_div hb hM hle)
    let r := (n - k) % b
    ⟨fun i ↦ if i.1 < r then b * prev.1 i + 2 else b * prev.1 i + 1,
      fun i ↦ by
        dsimp only
        split_ifs
        · exact hA2 (prev.1 i) (prev.2.1 i)
        · exact hA1 (prev.1 i) (prev.2.1 i),
      by
        have hb_pos : 0 < b := by omega
        have h1 : 1 ≤ b * M := Nat.mul_pos hb_pos hM
        have hbm_le : b * M + k ≤ n := by omega
        have hrk : r ≤ k := by
          have hr_lt : r < b := Nat.mod_lt (n - k) hb_pos
          omega
        have hsplit :
            (∑ i : Fin k, if i.1 < r then b * prev.1 i + 2 else b * prev.1 i + 1) =
              ∑ i : Fin k, ((b * prev.1 i + 1) + if i.1 < r then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> omega
        rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          prev.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one, sum_ite_lt_eq hrk]
        have hdm : b * ((n - k) / b) + r = n - k := Nat.div_add_mod (n - k) b
        omega⟩
termination_by n
decreasing_by
  exact digitLifting_div_lt hb hk hM hle

/-- Number of recursive digit-lifting reductions performed by `Nat.digitLiftingTailRep` on `n`,
returning `0` on `n ≤ b * M + k - 1` and `1 + digitLiftingStages b k M ((n - k) / b)` for
`b * M + k ≤ n` (when `2 ≤ b` and `1 ≤ k`). -/
def digitLiftingStages (b k M n : ℕ) : ℕ :=
  if h : 2 ≤ b ∧ 1 ≤ k ∧ b * M + k ≤ n then
    1 + digitLiftingStages b k M ((n - k) / b)
  else
    0
termination_by n
decreasing_by
  exact Set.div_sub_lt_self h.1 h.2.1 (by omega)

/-- Definitional equation for `Nat.digitLiftingStages`. -/
theorem digitLiftingStages_def (b k M n : ℕ) :
    digitLiftingStages b k M n =
      if 2 ≤ b ∧ 1 ≤ k ∧ b * M + k ≤ n then
        1 + digitLiftingStages b k M ((n - k) / b)
      else
        0 := by
  rw [digitLiftingStages]
  simp only [dite_eq_ite]

/-- On `0`, `Nat.digitLiftingStages` vanishes. -/
@[grind =]
theorem digitLiftingStages_zero (b k M : ℕ) : digitLiftingStages b k M 0 = 0 := by
  rw [digitLiftingStages_def]
  split_ifs with h
  · omega
  · rfl

/-- On the seed interval `n ≤ b * M + k - 1`, `Nat.digitLiftingStages` is `0`. -/
@[simp]
theorem digitLiftingStages_of_le {b k M n : ℕ} (hn : n ≤ b * M + k - 1) :
    digitLiftingStages b k M n = 0 := by
  rw [digitLiftingStages_def]
  split_ifs with h
  · omega
  · rfl

/-- Above the seed interval (`b * M + k ≤ n` with `2 ≤ b` and `1 ≤ k`), `Nat.digitLiftingStages`
satisfies `digitLiftingStages b k M n = 1 + digitLiftingStages b k M ((n - k) / b)`. -/
theorem digitLiftingStages_of_ge {b k M n : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hn : b * M + k ≤ n) :
    digitLiftingStages b k M n = 1 + digitLiftingStages b k M ((n - k) / b) := by
  rw [digitLiftingStages_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hb, hk, hn⟩ h

/-- Exact geometric lower bound: `b ^ (digitLiftingStages b k M n) * M ≤ n` for `M ≤ n` (`2 ≤ b`,
`1 ≤ k`). -/
theorem pow_mul_le_of_digitLiftingStages {b k M n : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hMn : M ≤ n) :
    b ^ digitLiftingStages b k M n * M ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hle : n ≤ b * M + k - 1
    · rw [digitLiftingStages_of_le hle, pow_zero, one_mul]
      exact hMn
    · have hn_ge : b * M + k ≤ n := by omega
      rw [digitLiftingStages_of_ge hb hk hn_ge]
      let m := (n - k) / b
      have hb_pos : 0 < b := by omega
      have hm_ge : M ≤ m := (Nat.le_div_iff_mul_le hb_pos).mpr (by rw [Nat.mul_comm]; omega)
      have hm_lt : m < n := Set.div_sub_lt_self hb hk (by omega)
      have ihm := ih m hm_lt hm_ge
      calc
        b ^ (1 + digitLiftingStages b k M m) * M
            = b * (b ^ digitLiftingStages b k M m * M) := by ring
        _ ≤ b * m := Nat.mul_le_mul_left b ihm
        _ ≤ n - k := Nat.mul_div_le (n - k) b
        _ ≤ n := Nat.sub_le n k

/-- Discrete logarithmic upper bound `digitLiftingStages b k M n ≤ Nat.log b (n / M)` for `M ≤ n`
(`2 ≤ b`, `1 ≤ k`, `1 ≤ M`). -/
theorem digitLiftingStages_le_log {b k M n : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hMn : M ≤ n) :
    digitLiftingStages b k M n ≤ Nat.log b (n / M) := by
  have hpow : b ^ digitLiftingStages b k M n * M ≤ n :=
    pow_mul_le_of_digitLiftingStages hb hk hMn
  have hdiv : b ^ digitLiftingStages b k M n ≤ n / M :=
    (Nat.le_div_iff_mul_le hM).mpr hpow
  exact Nat.le_log_of_pow_le (by omega : 1 < b) hdiv

/-- Real logarithmic upper bound `((1 + digitLiftingStages b k M n : ℕ) : ℝ) ≤
1 + Real.log ((n : ℝ) / M) / Real.log b` for `M ≤ n` (`2 ≤ b`, `1 ≤ k`, `1 ≤ M`). -/
theorem one_add_digitLiftingStages_le_real {b k M n : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hM : 1 ≤ M) (hMn : M ≤ n) :
    ((1 + digitLiftingStages b k M n : ℕ) : ℝ) ≤
      1 + Real.log ((n : ℝ) / (M : ℝ)) / Real.log (b : ℝ) := by
  have hpow : b ^ digitLiftingStages b k M n * M ≤ n :=
    pow_mul_le_of_digitLiftingStages hb hk hMn
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hb_gt : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt
  have hpowR : (b : ℝ) ^ digitLiftingStages b k M n * (M : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hpow
  have hpow_div : (b : ℝ) ^ digitLiftingStages b k M n ≤ (n : ℝ) / (M : ℝ) :=
    (le_div_iff₀ hM_pos).mpr hpowR
  have hpow_pos : (0 : ℝ) < (b : ℝ) ^ digitLiftingStages b k M n := by positivity
  have hlog_le : Real.log ((b : ℝ) ^ digitLiftingStages b k M n) ≤ Real.log ((n : ℝ) / (M : ℝ)) :=
    Real.log_le_log hpow_pos hpow_div
  rw [Real.log_pow] at hlog_le
  have hdiv_le :
      (digitLiftingStages b k M n : ℝ) ≤ Real.log ((n : ℝ) / (M : ℝ)) / Real.log (b : ℝ) :=
    (le_div_iff₀ hlogb_pos).mpr hlog_le
  push_cast
  linarith

/-- Asymptotic `O(log (n / M))` complexity bound on `1 + digitLiftingStages b k M n` as `n → ∞`. -/
theorem isBigO_one_add_digitLiftingStages {b k M : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hM : 1 ≤ M) :
    (fun n : ℕ ↦ ((1 + digitLiftingStages b k M n : ℕ) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.log ((n : ℝ) / (M : ℝ))) := by
  have hb_gt : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 / Real.log (b : ℝ), Filter.eventually_atTop.mpr ⟨b * M, fun n hn ↦ ?_⟩⟩
  have hMn : M ≤ n := by
    calc
      M = 1 * M := (one_mul M).symm
      _ ≤ b * M := Nat.mul_le_mul_right M (by omega)
      _ ≤ n := hn
  have hreal := one_add_digitLiftingStages_le_real hb hk hM hMn
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hbnR : (b : ℝ) * (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb_div : (b : ℝ) ≤ (n : ℝ) / (M : ℝ) := (le_div_iff₀ hM_pos).mpr hbnR
  have hlog_ge : Real.log (b : ℝ) ≤ Real.log ((n : ℝ) / (M : ℝ)) :=
    Real.log_le_log hb_pos hb_div
  have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) / (M : ℝ)) := hlogb_pos.le.trans hlog_ge
  have hdiv_ge : 1 ≤ Real.log ((n : ℝ) / (M : ℝ)) / Real.log (b : ℝ) :=
    (one_le_div hlogb_pos).mpr hlog_ge
  have hbound :
      ((1 + digitLiftingStages b k M n : ℕ) : ℝ) ≤
        2 / Real.log (b : ℝ) * Real.log ((n : ℝ) / (M : ℝ)) := by
    calc
      ((1 + digitLiftingStages b k M n : ℕ) : ℝ)
          ≤ 1 + Real.log ((n : ℝ) / (M : ℝ)) / Real.log (b : ℝ) := hreal
      _ ≤ Real.log ((n : ℝ) / (M : ℝ)) / Real.log (b : ℝ) +
            Real.log ((n : ℝ) / (M : ℝ)) / Real.log (b : ℝ) :=
          add_le_add_left hdiv_ge _
      _ = 2 / Real.log (b : ℝ) * Real.log ((n : ℝ) / (M : ℝ)) := by ring
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_nonneg]
  exact hbound

/-- Asymptotic `O(k * log (n / M))` work bound on `k * (1 + digitLiftingStages b k M n)` as
`n → ∞`. -/
theorem isBigO_mul_one_add_digitLiftingStages {b k M : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hM : 1 ≤ M) :
    (fun n : ℕ ↦ ((k * (1 + digitLiftingStages b k M n) : ℕ) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (k : ℝ) * Real.log ((n : ℝ) / (M : ℝ))) := by
  have hO := (Asymptotics.isBigO_refl (fun _ : ℕ ↦ (k : ℝ)) Filter.atTop).mul
    (isBigO_one_add_digitLiftingStages hb hk hM)
  simpa only [Nat.cast_mul] using hO

end Nat

namespace Set

/-! ### 4. Concrete Base-4 Positive and Sharpness Witnesses -/

/-- Witness set `{n : ℕ | ∃ j : ℕ, 4 ^ j ≤ n ∧ n < 2 * 4 ^ j}` of positive integers whose leading
base-`4` digit is `1`. -/
def digitLiftingWitnessSet : Set ℕ :=
  {n : ℕ | ∃ j : ℕ, 4 ^ j ≤ n ∧ n < 2 * 4 ^ j}

/-- Membership characterization for `Set.digitLiftingWitnessSet`. -/
@[simp, grind =]
theorem mem_digitLiftingWitnessSet_iff (n : ℕ) :
    n ∈ digitLiftingWitnessSet ↔ ∃ j : ℕ, 4 ^ j ≤ n ∧ n < 2 * 4 ^ j :=
  Iff.rfl

/-- `Set.digitLiftingWitnessSet` is closed under `a ↦ 4 * a + 1` and `a ↦ 4 * a + 2`. -/
theorem digitLiftingWitnessSet_closure :
    ((4 * ·) '' digitLiftingWitnessSet) + ({1, 2} : Set ℕ) ⊆ digitLiftingWitnessSet := by
  rw [digitClosureTwo_iff_forall]
  rintro a ⟨j, hj₁, hj₂⟩
  refine ⟨⟨j + 1, ?_, ?_⟩, ⟨j + 1, ?_, ?_⟩⟩
  · rw [pow_succ']
    omega
  · rw [pow_succ']
    omega
  · rw [pow_succ']
    omega
  · rw [pow_succ']
    omega

private lemma eq_one_or_four_le_of_mem_witness {n : ℕ} (hn : n ∈ digitLiftingWitnessSet) :
    n = 1 ∨ 4 ≤ n := by
  rcases hn with ⟨j, hj₁, hj₂⟩
  rcases j with _ | j
  · simp only [pow_zero, mul_one] at hj₁ hj₂
    omega
  · have h4 : 4 ≤ 4 ^ (j + 1) := by
      calc
        4 = 4 ^ 1 := rfl
        _ ≤ 4 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- `4` does not belong to `3 • digitLiftingWitnessSet`, because every element of
`digitLiftingWitnessSet` is either `1` or at least `4`. -/
theorem four_notMem_three_nsmul_digitLiftingWitnessSet :
    4 ∉ 3 • digitLiftingWitnessSet := by
  rw [mem_nsmul_iff_exists_fin_sum]
  rintro ⟨x, hx, hxsum⟩
  have h0 := eq_one_or_four_le_of_mem_witness (hx 0)
  have h1 := eq_one_or_four_le_of_mem_witness (hx 1)
  have h2 := eq_one_or_four_le_of_mem_witness (hx 2)
  rw [Fin.sum_univ_three] at hxsum
  omega

/-- `Set.Ici 3` is not contained in `3 • digitLiftingWitnessSet` since
`4 ∉ 3 • digitLiftingWitnessSet`. -/
theorem not_Ici_three_subset_three_nsmul_digitLiftingWitnessSet :
    ¬ (Set.Ici 3 ⊆ 3 • digitLiftingWitnessSet) :=
  fun hsub ↦ four_notMem_three_nsmul_digitLiftingWitnessSet (hsub (by decide : 4 ∈ Set.Ici 3))

private lemma add_three_mem_three_nsmul {A : Set ℕ} {a b c : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) : a + b + c ∈ 3 • A := by
  rw [mem_nsmul_iff_exists_fin_sum]
  refine ⟨![a, b, c], fun i ↦ by fin_cases i <;> assumption, ?_⟩
  simp [Fin.sum_univ_three, add_assoc]

/-- Positive tail-propagation witness for `Set.digitLiftingWitnessSet` at `k = 3, M = 6`:
`Set.Ici 6 ⊆ 3 • digitLiftingWitnessSet`. -/
theorem Ici_six_subset_three_nsmul_digitLiftingWitnessSet :
    Set.Ici 6 ⊆ 3 • digitLiftingWitnessSet := by
  refine Ici_subset_nsmul_four_of_Icc_subset (by decide : 3 ≤ 3) (by decide : 1 ≤ 6)
    digitLiftingWitnessSet_closure fun n hn ↦ ?_
  rw [Set.mem_Icc] at hn
  have h1 : 1 ∈ digitLiftingWitnessSet := ⟨0, by decide⟩
  have h47 : ∀ x, 4 ≤ x → x ≤ 7 → x ∈ digitLiftingWitnessSet :=
    fun x hx₁ hx₂ ↦ ⟨1, by omega, by omega⟩
  have h1631 : ∀ x, 16 ≤ x → x ≤ 31 → x ∈ digitLiftingWitnessSet :=
    fun x hx₁ hx₂ ↦ ⟨2, by omega, by omega⟩
  by_cases h9 : n ≤ 9
  · simpa [show 1 + 1 + (n - 2) = n by omega] using
      add_three_mem_three_nsmul h1 h1 (h47 (n - 2) (by omega) (by omega))
  · by_cases h12 : n ≤ 12
    · simpa [show 1 + 4 + (n - 5) = n by omega] using
        add_three_mem_three_nsmul h1 (h47 4 le_rfl (by decide))
          (h47 (n - 5) (by omega) (by omega))
    · by_cases h15 : n ≤ 15
      · simpa [show 4 + 4 + (n - 8) = n by omega] using
          add_three_mem_three_nsmul (h47 4 le_rfl (by decide)) (h47 4 le_rfl (by decide))
            (h47 (n - 8) (by omega) (by omega))
      · by_cases h18 : n ≤ 18
        · simpa [show 7 + 4 + (n - 11) = n by omega] using
            add_three_mem_three_nsmul (h47 7 (by decide) le_rfl) (h47 4 le_rfl (by decide))
              (h47 (n - 11) (by omega) (by omega))
        · simpa [show 1 + 1 + (n - 2) = n by omega] using
            add_three_mem_three_nsmul h1 h1 (h1631 (n - 2) (by omega) (by omega))

/-- `3 ∉ 2 • digitLiftingWitnessSet`, so `Set.Icc 2 9` is not contained in
`2 • digitLiftingWitnessSet`. -/
theorem three_notMem_two_nsmul_digitLiftingWitnessSet :
    3 ∉ 2 • digitLiftingWitnessSet := by
  rw [two_nsmul, Set.mem_add]
  rintro ⟨a, ha, b, hb, hab⟩
  have ha' := eq_one_or_four_le_of_mem_witness ha
  have hb' := eq_one_or_four_le_of_mem_witness hb
  omega

/-- `11 ∈ 2 • digitLiftingWitnessSet` via `11 = 4 + 7`. -/
theorem eleven_mem_two_nsmul_digitLiftingWitnessSet :
    11 ∈ 2 • digitLiftingWitnessSet := by
  rw [two_nsmul, Set.mem_add]
  exact ⟨4, ⟨1, by decide⟩, 7, ⟨1, by decide⟩, rfl⟩

private lemma notMem_witness_of_eight_le_lt_sixteen {n : ℕ} (hn1 : 8 ≤ n) (hn2 : n < 16) :
    n ∉ digitLiftingWitnessSet := by
  rintro ⟨j, hj₁, hj₂⟩
  cases j with
  | zero =>
    norm_num at hj₂
    omega
  | succ j =>
    cases j with
    | zero =>
      norm_num at hj₂
      omega
    | succ j =>
      have h16 : 16 ≤ 4 ^ (j + 2) := by
        calc
          16 = 4 ^ 2 := rfl
          _ ≤ 4 ^ (j + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega

/-- `15 ∉ 2 • digitLiftingWitnessSet`, showing `digitLiftingWitnessSet` fails to be an order-`2`
asymptotic tail basis from `2`. -/
theorem fifteen_notMem_two_nsmul_digitLiftingWitnessSet :
    15 ∉ 2 • digitLiftingWitnessSet := by
  rw [two_nsmul, Set.mem_add]
  rintro ⟨a, ha, b, hb, hab⟩
  rcases eq_one_or_four_le_of_mem_witness ha with rfl | ha4 <;>
    rcases eq_one_or_four_le_of_mem_witness hb with rfl | hb4
  · omega
  · exact notMem_witness_of_eight_le_lt_sixteen (by omega) (by omega) hb
  · exact notMem_witness_of_eight_le_lt_sixteen (by omega) (by omega) ha
  · have ha7 : a ≤ 7 := by
      by_contra! ha8
      have ha16 : 16 ≤ a := by
        by_contra! ha16
        exact notMem_witness_of_eight_le_lt_sixteen ha8 ha16 ha
      omega
    have hb8 : 8 ≤ b := by omega
    have hb16 : b < 16 := by omega
    exact notMem_witness_of_eight_le_lt_sixteen hb8 hb16 hb

/-- General impossibility result: any set `A : Set ℕ` closed under `a ↦ 4 * a + 1` and
`a ↦ 4 * a + 2` whose `2`-fold sumset contains `Set.Icc 2 9` necessarily satisfies `11 ∈ 2 • A`. -/
theorem eleven_mem_two_nsmul_of_closure_of_Icc {A : Set ℕ}
    (hA : ((4 * ·) '' A) + ({1, 2} : Set ℕ) ⊆ A) (hIcc : Set.Icc 2 9 ⊆ 2 • A) :
    11 ∈ 2 • A := by
  rw [digitClosureTwo_iff_forall] at hA
  have h2 : 2 ∈ 2 • A := hIcc (by decide : 2 ∈ Set.Icc 2 9)
  have h3 : 3 ∈ 2 • A := hIcc (by decide : 3 ∈ Set.Icc 2 9)
  rw [two_nsmul, Set.mem_add] at h2 h3 ⊢
  by_cases h0 : 0 ∈ A
  · have h2A : 2 ∈ A := by simpa using (hA 0 h0).2
    have h9A : 9 ∈ A := (hA 2 h2A).1
    exact ⟨2, h2A, 9, h9A, rfl⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := h3
    have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
    have hy0 : y ≠ 0 := fun h ↦ h0 (h ▸ hy)
    have h2A : 2 ∈ A := by
      rcases (by omega : x = 2 ∨ y = 2) with rfl | rfl <;> assumption
    have h9A : 9 ∈ A := (hA 2 h2A).1
    exact ⟨2, h2A, 9, h9A, rfl⟩

/-- Base-`4` sharpness witness set of positive integers whose non-leading base-`4` digits lie in
`{1, 2}` (equivalently, the closure of `{1, 2, 3}` under `a ↦ 4 * a + 1` and `a ↦ 4 * a + 2`). -/
def digitLiftingSharpSet : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∀ r : ℕ, 4 ^ (r + 1) ≤ n → (n / 4 ^ r) % 4 = 1 ∨ (n / 4 ^ r) % 4 = 2}

/-- Membership characterization for `Set.digitLiftingSharpSet`. -/
@[simp, grind =]
theorem mem_digitLiftingSharpSet_iff (n : ℕ) :
    n ∈ digitLiftingSharpSet ↔
      0 < n ∧ ∀ r : ℕ, 4 ^ (r + 1) ≤ n → (n / 4 ^ r) % 4 = 1 ∨ (n / 4 ^ r) % 4 = 2 :=
  Iff.rfl

private lemma one_le_three_mem_sharpSet (x : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ 3) :
    x ∈ digitLiftingSharpSet := by
  refine ⟨hx1, fun r hr ↦ ?_⟩
  have h4 : 4 ≤ 4 ^ (r + 1) := by
    calc
      4 = 4 ^ 1 := rfl
      _ ≤ 4 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- `Set.digitLiftingSharpSet` is closed under `a ↦ 4 * a + 1` and `a ↦ 4 * a + 2`. -/
theorem digitLiftingSharpSet_closure :
    ((4 * ·) '' digitLiftingSharpSet) + ({1, 2} : Set ℕ) ⊆ digitLiftingSharpSet := by
  rw [digitClosureTwo_iff_forall]
  rintro a ⟨ha_pos, ha⟩
  refine ⟨⟨by omega, fun r hr ↦ ?_⟩, ⟨by omega, fun r hr ↦ ?_⟩⟩
  · rcases r with _ | r
    · left
      simp only [pow_zero, Nat.div_one]
      omega
    · have hpow : 4 ^ (r + 2) = 4 * 4 ^ (r + 1) := by rw [pow_succ']
      have ha_ge : 4 ^ (r + 1) ≤ a := by omega
      have hdiv : (4 * a + 1) / 4 ^ (r + 1) = a / 4 ^ r := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, show (4 * a + 1) / 4 = a by omega]
      rw [hdiv]
      exact ha r ha_ge
  · rcases r with _ | r
    · right
      simp only [pow_zero, Nat.div_one]
      omega
    · have hpow : 4 ^ (r + 2) = 4 * 4 ^ (r + 1) := by rw [pow_succ']
      have ha_ge : 4 ^ (r + 1) ≤ a := by omega
      have hdiv : (4 * a + 2) / 4 ^ (r + 1) = a / 4 ^ r := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, show (4 * a + 2) / 4 = a by omega]
      rw [hdiv]
      exact ha r ha_ge

/-- Positive tail-propagation witness for `Set.digitLiftingSharpSet` at `k = 3, M = 3`:
`Set.Ici 3 ⊆ 3 • digitLiftingSharpSet`. -/
theorem Ici_three_subset_three_nsmul_digitLiftingSharpSet :
    Set.Ici 3 ⊆ 3 • digitLiftingSharpSet := by
  refine Ici_subset_nsmul_four_of_Icc_subset (by decide : 3 ≤ 3) (by decide : 1 ≤ 3)
    digitLiftingSharpSet_closure fun n hn ↦ ?_
  rw [Set.mem_Icc] at hn
  have h1 : 1 ∈ digitLiftingSharpSet := one_le_three_mem_sharpSet 1 le_rfl (by decide)
  have h2 : 2 ∈ digitLiftingSharpSet := one_le_three_mem_sharpSet 2 (by decide) (by decide)
  have h3 : 3 ∈ digitLiftingSharpSet := one_le_three_mem_sharpSet 3 (by decide) le_rfl
  have hcl := (digitClosureTwo_iff_forall 4 digitLiftingSharpSet).mp digitLiftingSharpSet_closure
  have h5 : 5 ∈ digitLiftingSharpSet := (hcl 1 h1).1
  have h9 : 9 ∈ digitLiftingSharpSet := (hcl 2 h2).1
  by_cases h5n : n ≤ 5
  · simpa [show 1 + 1 + (n - 2) = n by omega] using
      add_three_mem_three_nsmul h1 h1 (one_le_three_mem_sharpSet (n - 2) (by omega) (by omega))
  · by_cases h8n : n ≤ 8
    · simpa [show 2 + 3 + (n - 5) = n by omega] using
        add_three_mem_three_nsmul h2 h3 (one_le_three_mem_sharpSet (n - 5) (by omega) (by omega))
    · by_cases h11n : n ≤ 11
      · simpa [show 3 + 5 + (n - 8) = n by omega] using
          add_three_mem_three_nsmul h3 h5 (one_le_three_mem_sharpSet (n - 8) (by omega) (by omega))
      · simpa [show 2 + 9 + (n - 11) = n by omega] using
          add_three_mem_three_nsmul h2 h9 (one_le_three_mem_sharpSet (n - 11) (by omega) (by omega))

/-- Seed interval for `k = 2, M = 2` holds on `Set.digitLiftingSharpSet`:
`Set.Icc 2 9 ⊆ 2 • digitLiftingSharpSet`. -/
theorem Icc_two_nine_subset_two_nsmul_digitLiftingSharpSet :
    Set.Icc 2 9 ⊆ 2 • digitLiftingSharpSet := by
  intro n hn
  rw [Set.mem_Icc] at hn
  rw [two_nsmul, Set.mem_add]
  have h1 : 1 ∈ digitLiftingSharpSet := one_le_three_mem_sharpSet 1 le_rfl (by decide)
  have h3 : 3 ∈ digitLiftingSharpSet := one_le_three_mem_sharpSet 3 (by decide) le_rfl
  have hcl := (digitClosureTwo_iff_forall 4 digitLiftingSharpSet).mp digitLiftingSharpSet_closure
  have h6 : 6 ∈ digitLiftingSharpSet := (hcl 1 h1).2
  by_cases h4n : n ≤ 4
  · exact ⟨1, h1, n - 1, one_le_three_mem_sharpSet (n - 1) (by omega) (by omega), by omega⟩
  · by_cases h6n : n ≤ 6
    · exact ⟨3, h3, n - 3, one_le_three_mem_sharpSet (n - 3) (by omega) (by omega), by omega⟩
    · exact ⟨6, h6, n - 6, one_le_three_mem_sharpSet (n - 6) (by omega) (by omega), by omega⟩

private lemma le_three_or_mod_four_of_mem_sharpSet {x : ℕ} (hx : x ∈ digitLiftingSharpSet) :
    x ≤ 3 ∨ x % 4 = 1 ∨ x % 4 = 2 := by
  by_cases hx3 : x ≤ 3
  · exact Or.inl hx3
  · right
    have h0 := hx.2 0 (by omega)
    simpa using h0

/-- Sharpness counterexample for base-`4` tail propagation: for every `j ≥ 2`,
`4 ^ j + 5 ∉ 2 • digitLiftingSharpSet`, even though `Set.Icc 2 9 ⊆ 2 • digitLiftingSharpSet`. -/
theorem pow_add_five_notMem_two_nsmul_digitLiftingSharpSet {j : ℕ} (hj : 2 ≤ j) :
    4 ^ j + 5 ∉ 2 • digitLiftingSharpSet := by
  rw [two_nsmul, Set.mem_add]
  rintro ⟨a, ha, b, hb, hab⟩
  have h16 : 16 ≤ 4 ^ j := by
    calc
      16 = 4 ^ 2 := rfl
      _ ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) hj
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 2 := ⟨j - 2, by omega⟩
  have hpow2 : 4 ^ (r + 2) = 16 * 4 ^ r := by rw [pow_succ', pow_succ']; ring
  have hmod_sum : (a + b) % 4 = 1 := by
    rw [hab, hpow2]
    omega
  have ha_mod := le_three_or_mod_four_of_mem_sharpSet ha
  have hb_mod := le_three_or_mod_four_of_mem_sharpSet hb
  have ha_pos : 1 ≤ a := ha.1
  have hb_pos : 1 ≤ b := hb.1
  have h_three : a = 3 ∨ b = 3 := by omega
  have h_pow_add_two : ∀ x, x = 4 ^ (r + 2) + 2 → x ∉ digitLiftingSharpSet := by
    rintro x rfl hx
    have h1 := hx.2 1 (by rw [hpow2]; omega)
    have hdiv : (16 * 4 ^ r + 2) / 4 ^ 1 = 4 * 4 ^ r := by
      simp only [pow_one]
      omega
    rw [hpow2, hdiv] at h1
    omega
  rcases h_three with rfl | rfl
  · exact h_pow_add_two b (by omega) hb
  · exact h_pow_add_two a (by omega) ha

/-- Concrete sharpness witness `21 ∉ 2 • digitLiftingSharpSet` (the `j = 2` instance of
`4 ^ j + 5 ∉ 2 • digitLiftingSharpSet`), demonstrating that `k ≥ 3` cannot be lowered to `k = 2`
in base `4`. -/
theorem twentyOne_notMem_two_nsmul_digitLiftingSharpSet :
    21 ∉ 2 • digitLiftingSharpSet :=
  pow_add_five_notMem_two_nsmul_digitLiftingSharpSet (by decide : 2 ≤ 2)

end Set

end

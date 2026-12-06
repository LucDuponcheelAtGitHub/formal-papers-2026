module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esther Notik, "Golomb rulers with real
   marks: the real and integer optima agree up to ten marks", arXiv:2611.22656,
   https://arxiv.org/abs/2611.22656v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Real

/-!
# Foundations of Real $1$-Separated Golomb Rulers (`sec:intro`, `sec:chambers`, `sec:related`)

This module formalizes the foundational definitions, polyhedral chamber decomposition, vertex
characterization, elementary lower bounds, and sumset reformulation from Sections 1, 2, and 9 of
Esther Notik, *Golomb rulers with real marks: the real and integer optima agree up to ten marks*
(`main.tex`, `arXiv:2611.22656v1`).

## Main declarations

- **Rulers and optima**: `RealSeparatedRuler`, `RealSeparatedRuler.length`, `IntGolombRuler`,
  `IntGolombRuler.length`, `IntGolombRuler.toRealRuler`, `powersOfTwoRuler`, `realGolombNum`,
  `intGolombNum`, `realGolombNum_le_length`, `RealSeparatedRuler.length_ge_realGolombNum`,
  `intGolombNum_le_length`, `realGolombNum_le_intGolombNum`, `realGolombNum_nonneg`,
  `realGolombNum_zero`, `realGolombNum_one`.
- **Gaps, relation set, and chambers**: `RealSeparatedRuler.gaps`, `RealSeparatedRuler.ofGaps`,
  `sum_gaps_eq_length`, `intervalIndicator`, `normalizeRel`, `relationSet`, `IsFeasibleGap`,
  `chamber`, `IsValidChamberSign`, `existsUnique_chamber_of_ruler`, `card_relationSet_three`,
  `card_relationSet_four`.
- **Chamber vertices and integrality**: `realGolombNum_attained`, `vertex_characterization`,
  `cramer_vertex_integral_mul`, `intGolombRuler_of_feasible_integral`.
- **Packing, sub-rulers, and symmetry**: `sum_distinct_diffs_ge`, `length_ge_tri`,
  `realGolombNum_eq_intGolombNum_of_le_four`, `RealSeparatedRuler.subruler`,
  `realGolombNum_subruler_le`, `RealSeparatedRuler.mirror`, `RealSeparatedRuler.length_mirror`,
  `RealSeparatedRuler.gaps_mirror`, `RealSeparatedRuler.abs_gap_zero_sub_last_ge_one`,
  `realGolombNum_ge_of_forall_gap_ge`.
- **Sumset reformulation**: `realSeparatedRuler_iff_oneSeparatedSumset`, `IsDeltaSeparatedSumset`,
  `deltaSeparatedSumsetNum`, `realGolombNum_eq_iInf_deltaSeparated`.

## Source correspondence

- Definition 1 (`\label{def:real_ruler}`, Section 1): `RealSeparatedRuler`, `IntGolombRuler`,
  `realGolombNum`, `intGolombNum`, `realGolombNum_le_intGolombNum`.
- Section 2: `RealSeparatedRuler.gaps`, `RealSeparatedRuler.ofGaps`,
  `intervalIndicator`, `relationSet`, `chamber`, `IsValidChamberSign`,
  `existsUnique_chamber_of_ruler`, `card_relationSet_three`, `card_relationSet_four`.
- Lemma 1: `realGolombNum_attained`, `vertex_characterization`,
  `cramer_vertex_integral_mul`.
- Lemma 2: `sum_distinct_diffs_ge`, `length_ge_tri`,
  `realGolombNum_eq_intGolombNum_of_le_four`.
- Lemma 3: `RealSeparatedRuler.subruler`, `realGolombNum_subruler_le`.
- Lemma 4: `RealSeparatedRuler.mirror`, `RealSeparatedRuler.length_mirror`,
  `RealSeparatedRuler.gaps_mirror`, `RealSeparatedRuler.abs_gap_zero_sub_last_ge_one`,
  `realGolombNum_ge_of_forall_gap_ge`.
- Section 9: `realSeparatedRuler_iff_oneSeparatedSumset`,
  `IsDeltaSeparatedSumset`, `deltaSeparatedSumsetNum`, `realGolombNum_eq_iInf_deltaSeparated`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Golomb

open scoped Matrix

/-! ### Real $1$-separated rulers and integer Golomb rulers -/

/-- A real $1$-separated ruler with `n` marks `0 = x_0 < x_1 < ... < x_{n-1}` where every
positive difference is at least `1` and any two distinct differences are at least `1` apart. -/
@[ext]
structure RealSeparatedRuler (n : ℕ) where
  /-- The sequence of `n` marks. -/
  marks : Fin n → ℝ
  /-- The first mark is `0` whenever `n > 0`. -/
  zero_mark : ∀ h : 0 < n, marks ⟨0, h⟩ = 0
  /-- The marks are strictly increasing. -/
  strictMono : StrictMono marks
  /-- Every positive difference is at least `1`. -/
  diff_ge_one : ∀ i j : Fin n, i < j → 1 ≤ marks j - marks i
  /-- Any two distinct positive differences are at least `1` apart. -/
  diff_sep : ∀ i j k l : Fin n, i < j → k < l → (i, j) ≠ (k, l) →
    1 ≤ |(marks j - marks i) - (marks l - marks k)|

namespace RealSeparatedRuler

/-- The length of a real $1$-separated ruler, defined as its largest mark (`0` when `n = 0`). -/
def length {n : ℕ} (r : RealSeparatedRuler n) : ℝ :=
  if h : 0 < n then r.marks ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0

theorem marks_nonneg {n : ℕ} (r : RealSeparatedRuler n) (i : Fin n) : 0 ≤ r.marks i := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simpa [r.zero_mark hn] using
    r.strictMono.monotone (show (⟨0, hn⟩ : Fin n) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))

@[simp]
theorem length_nonneg {n : ℕ} (r : RealSeparatedRuler n) : 0 ≤ r.length := by
  unfold length
  split_ifs with h
  · exact r.marks_nonneg _
  · rfl

@[simp]
theorem length_zero (r : RealSeparatedRuler 0) : r.length = 0 := by simp [length]

@[simp]
theorem length_one (r : RealSeparatedRuler 1) : r.length = 0 := by
  simpa [length] using r.zero_mark Nat.zero_lt_one

theorem marks_le_length {n : ℕ} (r : RealSeparatedRuler n) (i : Fin n) :
    r.marks i ≤ r.length := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simp only [length, hn, ↓reduceDIte]
  exact r.strictMono.monotone (Nat.le_sub_one_of_lt i.isLt)

end RealSeparatedRuler

/-- An integer Golomb ruler with `n` marks `0 = x_0 < x_1 < ... < x_{n-1}` whose pairwise
positive differences are distinct. -/
@[ext]
structure IntGolombRuler (n : ℕ) where
  /-- The sequence of `n` integer marks. -/
  marks : Fin n → ℕ
  /-- The first mark is `0` whenever `n > 0`. -/
  zero_mark : ∀ h : 0 < n, marks ⟨0, h⟩ = 0
  /-- The marks are strictly increasing. -/
  strictMono : StrictMono marks
  /-- Pairwise positive differences are distinct. -/
  diff_inj : ∀ i j k l : Fin n, i < j → k < l → (i, j) ≠ (k, l) →
    marks j - marks i ≠ marks l - marks k

namespace IntGolombRuler

/-- The length of an integer Golomb ruler, defined as its largest mark (`0` when `n = 0`). -/
def length {n : ℕ} (r : IntGolombRuler n) : ℕ :=
  if h : 0 < n then r.marks ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0

@[simp]
theorem length_zero (r : IntGolombRuler 0) : r.length = 0 := by simp [length]

@[simp]
theorem length_one (r : IntGolombRuler 1) : r.length = 0 := by
  simpa [length] using r.zero_mark Nat.zero_lt_one

/-- Every integer Golomb ruler is a real $1$-separated ruler. -/
def toRealRuler {n : ℕ} (r : IntGolombRuler n) : RealSeparatedRuler n where
  marks i := (r.marks i : ℝ)
  zero_mark h := by simp [r.zero_mark h]
  strictMono _ _ hij := Nat.cast_lt.mpr (r.strictMono hij)
  diff_ge_one i j hij := by
    have hcast : (r.marks i : ℝ) + 1 ≤ (r.marks j : ℝ) := by exact_mod_cast r.strictMono hij
    linarith
  diff_sep i j k l hij hkl hne := by
    have hneq := r.diff_inj i j k l hij hkl hne
    have hsub1 : ((r.marks j - r.marks i : ℕ) : ℝ) = (r.marks j : ℝ) - (r.marks i : ℝ) :=
      Nat.cast_sub (r.strictMono hij).le
    have hsub2 : ((r.marks l - r.marks k : ℕ) : ℝ) = (r.marks l : ℝ) - (r.marks k : ℝ) :=
      Nat.cast_sub (r.strictMono hkl).le
    rw [← hsub1, ← hsub2]
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have h2 : ((r.marks j - r.marks i : ℕ) : ℝ) + 1 ≤ ((r.marks l - r.marks k : ℕ) : ℝ) := by
        exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]; linarith
    · have h2 : ((r.marks l - r.marks k : ℕ) : ℝ) + 1 ≤ ((r.marks j - r.marks i : ℕ) : ℝ) := by
        exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]; linarith

@[simp]
theorem length_toRealRuler {n : ℕ} (r : IntGolombRuler n) :
    r.toRealRuler.length = (r.length : ℝ) := by
  unfold RealSeparatedRuler.length IntGolombRuler.length toRealRuler
  split_ifs <;> simp

end IntGolombRuler

/-- The integer Golomb ruler `i ↦ 2^i - 1`, witnessing existence for every `n : ℕ`. -/
def powersOfTwoRuler (n : ℕ) : IntGolombRuler n where
  marks i := 2 ^ (i : ℕ) - 1
  zero_mark _ := by simp
  strictMono i j hij := by
    dsimp only
    have h1 : 1 ≤ 2 ^ (i : ℕ) := Nat.one_le_pow _ _ (by decide)
    have hlt : 2 ^ (i : ℕ) < 2 ^ (j : ℕ) := Nat.pow_lt_pow_right (by decide) hij
    omega
  diff_inj i j k l hij hkl hne := by
    have hi : 1 ≤ 2 ^ (i : ℕ) := Nat.one_le_pow _ _ (by decide)
    have hj : 2 ^ (i : ℕ) ≤ 2 ^ (j : ℕ) := Nat.pow_le_pow_right (by decide) hij.le
    have hk : 1 ≤ 2 ^ (k : ℕ) := Nat.one_le_pow _ _ (by decide)
    have hl : 2 ^ (k : ℕ) ≤ 2 ^ (l : ℕ) := Nat.pow_le_pow_right (by decide) hkl.le
    intro heq
    have hsum : 2 ^ (j : ℕ) + 2 ^ (k : ℕ) = 2 ^ (l : ℕ) + 2 ^ (i : ℕ) := by omega
    have hpow_ne : ∀ a b c d : ℕ, a < b → c < d → a < c → 2 ^ b + 2 ^ c ≠ 2 ^ d + 2 ^ a := by
      intro a b c d hab _ hac he
      have hdvd : 2 ^ (a + 1) ∣ 2 ^ a := by
        have hlhs : 2 ^ (a + 1) ∣ 2 ^ b + 2 ^ c :=
          dvd_add (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 2 (by omega))
        rw [he] at hlhs
        exact (Nat.dvd_add_right (Nat.pow_dvd_pow 2 (by omega))).mp hlhs
      have hle := Nat.le_of_dvd (Nat.pow_pos (by decide)) hdvd
      have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self a)
      omega
    rcases lt_trichotomy i.1 k.1 with hik | hik | hik
    · exact hpow_ne i.1 j.1 k.1 l.1 hij hkl hik hsum
    · have hik' : i = k := Fin.ext hik
      subst hik'
      have hpow : 2 ^ (j : ℕ) = 2 ^ (l : ℕ) := by omega
      have hjl : j.1 = l.1 := Nat.pow_right_injective (by decide : 1 < 2) hpow
      exact hne (Prod.ext rfl (Fin.ext hjl))
    · exact hpow_ne k.1 l.1 i.1 j.1 hkl hij hik hsum.symm

/-- The real $1$-separated Golomb number $G_{\mathbb{R}}(n)$. -/
noncomputable def realGolombNum (n : ℕ) : ℝ :=
  sInf (Set.range (RealSeparatedRuler.length (n := n)))

/-- The integer Golomb number $G_{\mathbb{Z}}(n)$. -/
noncomputable def intGolombNum (n : ℕ) : ℕ :=
  sInf (Set.range (IntGolombRuler.length (n := n)))

theorem realGolombNum_le_length {n : ℕ} (r : RealSeparatedRuler n) :
    realGolombNum n ≤ r.length :=
  csInf_le ⟨0, by rintro _ ⟨r', rfl⟩; exact r'.length_nonneg⟩ ⟨r, rfl⟩

theorem RealSeparatedRuler.length_ge_realGolombNum {n : ℕ} (r : RealSeparatedRuler n) :
    realGolombNum n ≤ r.length :=
  realGolombNum_le_length r

theorem le_realGolombNum {n : ℕ} {T : ℝ} (h : ∀ r : RealSeparatedRuler n, T ≤ r.length) :
    T ≤ realGolombNum n :=
  le_csInf ⟨(powersOfTwoRuler n).toRealRuler.length, ⟨(powersOfTwoRuler n).toRealRuler, rfl⟩⟩
    fun _ ⟨r, hr⟩ ↦ hr ▸ h r

theorem intGolombNum_le_length {n : ℕ} (r : IntGolombRuler n) :
    intGolombNum n ≤ r.length :=
  Nat.sInf_le ⟨r, rfl⟩

theorem intGolombNum_attained (n : ℕ) : ∃ r : IntGolombRuler n, r.length = intGolombNum n :=
  Nat.sInf_mem (⟨_, ⟨powersOfTwoRuler n, rfl⟩⟩ :
    (Set.range (IntGolombRuler.length (n := n))).Nonempty)

theorem realGolombNum_le_intGolombNum (n : ℕ) :
    realGolombNum n ≤ (intGolombNum n : ℝ) := by
  obtain ⟨r, hr⟩ := intGolombNum_attained n
  rw [← hr, ← r.length_toRealRuler]
  exact realGolombNum_le_length r.toRealRuler

theorem realGolombNum_nonneg (n : ℕ) : 0 ≤ realGolombNum n :=
  le_realGolombNum fun r ↦ r.length_nonneg

@[simp]
theorem realGolombNum_zero : realGolombNum 0 = 0 :=
  le_antisymm (by simpa using realGolombNum_le_length (powersOfTwoRuler 0).toRealRuler)
    (realGolombNum_nonneg 0)

@[simp]
theorem realGolombNum_one : realGolombNum 1 = 0 :=
  le_antisymm (by simpa using realGolombNum_le_length (powersOfTwoRuler 1).toRealRuler)
    (realGolombNum_nonneg 1)

/-! ### Gaps, relation set $R_n$, and chambers (`sec:chambers`) -/

/-- The indicator vector $\mathbf{1}_{\{i, \dots, j-1\}}$ in `Fin k → ℤ`. -/
def intervalIndicator (k i j : ℕ) : Fin k → ℤ :=
  fun t ↦ if i ≤ t.1 ∧ t.1 < j then 1 else 0

/-- Normalize a relation vector `v : Fin k → ℤ` so that its first nonzero entry is positive. -/
def normalizeRel {k : ℕ} (v : Fin k → ℤ) : Fin k → ℤ :=
  let supp := Finset.univ.filter fun t : Fin k ↦ v t ≠ 0
  if h : supp.Nonempty then if v (supp.min' h) < 0 then -v else v else v

theorem normalizeRel_eq_self_or_neg {k : ℕ} (v : Fin k → ℤ) :
    normalizeRel v = v ∨ normalizeRel v = -v := by
  unfold normalizeRel; dsimp only; split_ifs <;> simp

theorem abs_sum_normalizeRel {k : ℕ} (v : Fin k → ℤ) (g : Fin k → ℝ) :
    |∑ t, (normalizeRel v t : ℝ) * g t| = |∑ t, (v t : ℝ) * g t| := by
  rcases normalizeRel_eq_self_or_neg v with h | h <;> rw [h]
  simp [neg_mul, Finset.sum_neg_distrib, abs_neg]

theorem normalizeRel_intervalIndicator {k i j : ℕ} :
    normalizeRel (intervalIndicator k i j) = intervalIndicator k i j := by
  unfold normalizeRel; dsimp only
  split_ifs with h1 h2
  · exfalso
    have hnonneg : ∀ t : Fin k, 0 ≤ intervalIndicator k i j t := fun t ↦ by
      unfold intervalIndicator; split_ifs <;> decide
    exact (not_lt_of_ge (hnonneg _)) h2
  · rfl
  · rfl

theorem intervalIndicator_inj {k i₁ j₁ i₂ j₂ : ℕ} (h1 : i₁ < j₁) (hj1 : j₁ ≤ k)
    (h2 : i₂ < j₂) (hj2 : j₂ ≤ k)
    (heq : intervalIndicator k i₁ j₁ = intervalIndicator k i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hmem : ∀ i j (t : Fin k), intervalIndicator k i j t = 1 ↔ i ≤ t.1 ∧ t.1 < j := by
    intro i j t; unfold intervalIndicator; split_ifs with h <;> simp [h]
  have hi1 : i₂ ≤ i₁ ∧ i₁ < j₂ := by
    have := congrFun heq ⟨i₁, by omega⟩
    rw [(hmem i₁ j₁ ⟨i₁, by omega⟩).mpr ⟨le_rfl, h1⟩] at this
    exact (hmem i₂ j₂ ⟨i₁, by omega⟩).mp this.symm
  have hi2 : i₁ ≤ i₂ ∧ i₂ < j₁ := by
    have := congrFun heq ⟨i₂, by omega⟩
    rw [(hmem i₂ j₂ ⟨i₂, by omega⟩).mpr ⟨le_rfl, h2⟩] at this
    exact (hmem i₁ j₁ ⟨i₂, by omega⟩).mp this
  have hj1' : j₁ - 1 < j₂ := by
    have := congrFun heq ⟨j₁ - 1, by omega⟩
    have hL : intervalIndicator k i₁ j₁ ⟨j₁ - 1, by omega⟩ = 1 :=
      (hmem i₁ j₁ ⟨j₁ - 1, by omega⟩).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
    rw [hL] at this
    exact ((hmem i₂ j₂ ⟨j₁ - 1, by omega⟩).mp this.symm).2
  have hj2' : j₂ - 1 < j₁ := by
    have := congrFun heq ⟨j₂ - 1, by omega⟩
    have hR : intervalIndicator k i₂ j₂ ⟨j₂ - 1, by omega⟩ = 1 :=
      (hmem i₂ j₂ ⟨j₂ - 1, by omega⟩).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
    rw [hR] at this
    exact ((hmem i₁ j₁ ⟨j₂ - 1, by omega⟩).mp this).2
  omega

private theorem single_eq_intervalIndicator {k : ℕ} (t : Fin k) :
    Pi.single t (1 : ℤ) = intervalIndicator k t.1 (t.1 + 1) := by
  ext s; unfold intervalIndicator
  by_cases hst : s = t
  · subst hst; simp
  · have hne : s.1 ≠ t.1 := Fin.val_ne_of_ne hst
    rw [Pi.single_eq_of_ne hst, ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hne]

/-- All interval indicator vectors `1_I` for nonempty subintervals `I ⊆ {0, ..., k - 1}`. -/
def intervalIndicators (k : ℕ) : Finset (Fin k → ℤ) :=
  ((Finset.Icc 0 k ×ˢ Finset.Icc 0 k).filter fun p ↦ p.1 < p.2).image
    fun p ↦ intervalIndicator k p.1 p.2

/-- The normalized relation set $R_n$ of interval indicators and differences of distinct
intervals, normalized so the first nonzero entry is `+1`. -/
def relationSet (n : ℕ) : Finset (Fin (n - 1) → ℤ) :=
  let ints := intervalIndicators (n - 1)
  ints ∪ (((ints ×ˢ ints).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ normalizeRel (p.1 - p.2))

theorem intervalIndicator_mem_intervalIndicators {k i j : ℕ} (hij : i < j) (hj : j ≤ k) :
    intervalIndicator k i j ∈ intervalIndicators k := by
  rw [intervalIndicators, Finset.mem_image]
  exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, hj⟩⟩, hij⟩, rfl⟩

theorem intervalIndicator_mem_relationSet {n : ℕ} (i j : Fin n) (hij : i < j) :
    intervalIndicator (n - 1) i.1 j.1 ∈ relationSet n :=
  Finset.mem_union_left _
    (intervalIndicator_mem_intervalIndicators hij (Nat.le_sub_one_of_lt j.isLt))

theorem unit_mem_relationSet {n : ℕ} (t : Fin (n - 1)) :
    Pi.single t (1 : ℤ) ∈ relationSet n := by
  rw [single_eq_intervalIndicator]
  exact Finset.mem_union_left _
    (intervalIndicator_mem_intervalIndicators (Nat.lt_succ_self _) t.isLt)

theorem diff_mem_relationSet {n : ℕ} (i j k l : Fin n) (hij : i < j) (hkl : k < l)
    (hne : (i, j) ≠ (k, l)) :
    normalizeRel (intervalIndicator (n - 1) i.1 j.1 - intervalIndicator (n - 1) k.1 l.1) ∈
      relationSet n := by
  refine Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(intervalIndicator (n - 1) i.1 j.1, intervalIndicator (n - 1) k.1 l.1), ?_, rfl⟩)
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨intervalIndicator_mem_intervalIndicators hij (Nat.le_sub_one_of_lt j.isLt),
      intervalIndicator_mem_intervalIndicators hkl (Nat.le_sub_one_of_lt l.isLt)⟩, fun heq ↦ ?_⟩
  have ⟨hi, hj⟩ := intervalIndicator_inj hij (Nat.le_sub_one_of_lt j.isLt)
    hkl (Nat.le_sub_one_of_lt l.isLt) heq
  exact hne (Prod.ext (Fin.ext hi) (Fin.ext hj))

theorem card_relationSet_three : (relationSet 3).card = 4 := by decide

theorem card_relationSet_four : (relationSet 4).card = 12 := by decide

namespace RealSeparatedRuler

/-- The gap vector `g_t = x_{t+1} - x_t` of a real $1$-separated ruler. -/
def gaps {n : ℕ} (r : RealSeparatedRuler n) : Fin (n - 1) → ℝ :=
  fun t ↦ r.marks ⟨t.1 + 1, by omega⟩ - r.marks ⟨t.1, by omega⟩

theorem one_le_gaps {n : ℕ} (r : RealSeparatedRuler n) (t : Fin (n - 1)) : 1 ≤ r.gaps t :=
  r.diff_ge_one ⟨t.1, by omega⟩ ⟨t.1 + 1, by omega⟩ (Nat.lt_succ_self _)

private theorem sum_gaps_prefix {n : ℕ} (r : RealSeparatedRuler n) (m : ℕ) (hm : m < n) :
    ∑ t : Fin (n - 1), (if t.1 < m then r.gaps t else 0) = r.marks ⟨m, hm⟩ := by
  induction m with
  | zero => simp [r.zero_mark hm]
  | succ m ih =>
    have hsplit : ∀ t : Fin (n - 1), (if t.1 < m + 1 then r.gaps t else 0) =
        (if t.1 < m then r.gaps t else 0) + (if t.1 = m then r.gaps t else 0) := fun t ↦ by
      rcases lt_trichotomy t.1 m with hlt | rfl | hgt
      · simp [hlt, hlt.ne, show t.1 < m + 1 by omega]
      · simp
      · simp [show ¬(t.1 < m + 1) by omega, show ¬(t.1 < m) by omega, hgt.ne']
    simp_rw [hsplit, Finset.sum_add_distrib, ih (Nat.lt_of_succ_lt hm)]
    have hm_sub : m < n - 1 := by omega
    have hsingle : (∑ t : Fin (n - 1), if t.1 = m then r.gaps t else 0) = r.gaps ⟨m, hm_sub⟩ := by
      rw [Finset.sum_eq_single ⟨m, hm_sub⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ m from fun h ↦ hb (Fin.ext h)]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hsingle, gaps]; ring

theorem sum_gaps_eq_length {n : ℕ} (r : RealSeparatedRuler n) :
    ∑ t : Fin (n - 1), r.gaps t = r.length := by
  unfold length
  split_ifs with hn
  · simpa [Fin.isLt] using sum_gaps_prefix r (n - 1) (Nat.sub_lt hn Nat.zero_lt_one)
  · have hn0 : n = 0 := by omega
    subst hn0; simp

theorem sum_indicator_gaps_eq_diff {n : ℕ} (r : RealSeparatedRuler n)
    {i j : Fin n} (hij : i ≤ j) :
    ∑ t : Fin (n - 1), (intervalIndicator (n - 1) i.1 j.1 t : ℝ) * r.gaps t =
      r.marks j - r.marks i := by
  have h1 := sum_gaps_prefix r j.1 j.isLt
  have h2 := sum_gaps_prefix r i.1 i.isLt
  have hsum : (∑ t : Fin (n - 1), (intervalIndicator (n - 1) i.1 j.1 t : ℝ) * r.gaps t) +
      (∑ t : Fin (n - 1), if t.1 < i.1 then r.gaps t else 0) =
      ∑ t : Fin (n - 1), if t.1 < j.1 then r.gaps t else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    unfold intervalIndicator
    have hij' : i.1 ≤ j.1 := hij
    split_ifs <;> simp <;> omega
  rw [h2, h1] at hsum; linarith

end RealSeparatedRuler

/-- Feasibility of a gap vector `g : Fin (n - 1) → ℝ`: every gap is at least `1` and every
relation in `relationSet n` has absolute dot product at least `1`. -/
def IsFeasibleGap (n : ℕ) (g : Fin (n - 1) → ℝ) : Prop :=
  (∀ t : Fin (n - 1), 1 ≤ g t) ∧
  (∀ e ∈ relationSet n, 1 ≤ |∑ t : Fin (n - 1), (e t : ℝ) * g t|)

theorem RealSeparatedRuler.isFeasibleGap_gaps {n : ℕ} (r : RealSeparatedRuler n) :
    IsFeasibleGap n r.gaps := by
  refine ⟨r.one_le_gaps, fun e he ↦ ?_⟩
  rcases Finset.mem_union.mp he with h1 | h2
  · rw [intervalIndicators, Finset.mem_image] at h1
    rcases h1 with ⟨⟨i, j⟩, hij_mem, rfl⟩
    have hij_f := Finset.mem_filter.mp hij_mem
    have hij : i < j := hij_f.2
    have hj_le : j ≤ n - 1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hij_f.1).2).2
    have hi_lt : i < n := by omega
    have hj_lt : j < n := by omega
    rw [r.sum_indicator_gaps_eq_diff (show (⟨i, hi_lt⟩ : Fin n) ≤ ⟨j, hj_lt⟩ from hij.le)]
    have hge := r.diff_ge_one ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ hij
    rw [abs_of_nonneg (by linarith)]; exact hge
  · rw [Finset.mem_image] at h2
    rcases h2 with ⟨⟨e₁, e₂⟩, hp, rfl⟩
    have hp_f := Finset.mem_filter.mp hp
    rcases Finset.mem_product.mp hp_f.1 with ⟨hp1, hp2⟩
    rw [abs_sum_normalizeRel]
    rw [intervalIndicators, Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨⟨i, j⟩, hij_mem, rfl⟩
    rcases hp2 with ⟨⟨k, l⟩, hkl_mem, rfl⟩
    have hij_f := Finset.mem_filter.mp hij_mem
    have hkl_f := Finset.mem_filter.mp hkl_mem
    have hij : i < j := hij_f.2
    have hkl : k < l := hkl_f.2
    have hj_le : j ≤ n - 1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hij_f.1).2).2
    have hl_le : l ≤ n - 1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hkl_f.1).2).2
    have hi_lt : i < n := by omega
    have hj_lt : j < n := by omega
    have hk_lt : k < n := by omega
    have hl_lt : l < n := by omega
    have hne_pair : ((⟨i, hi_lt⟩ : Fin n), (⟨j, hj_lt⟩ : Fin n)) ≠ (⟨k, hk_lt⟩, ⟨l, hl_lt⟩) := by
      intro h; apply hp_f.2
      have hmk := Prod.mk.inj h
      rw [show i = k by simpa using congrArg Fin.val hmk.1,
        show j = l by simpa using congrArg Fin.val hmk.2]
    have hdiff : ∑ t : Fin (n - 1),
        (((intervalIndicator (n - 1) i j - intervalIndicator (n - 1) k l) t : ℤ) : ℝ) * r.gaps t =
        (r.marks ⟨j, hj_lt⟩ - r.marks ⟨i, hi_lt⟩) -
          (r.marks ⟨l, hl_lt⟩ - r.marks ⟨k, hk_lt⟩) := by
      simp_rw [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
      rw [r.sum_indicator_gaps_eq_diff (show (⟨i, hi_lt⟩ : Fin n) ≤ ⟨j, hj_lt⟩ from hij.le),
        r.sum_indicator_gaps_eq_diff (show (⟨k, hk_lt⟩ : Fin n) ≤ ⟨l, hl_lt⟩ from hkl.le)]
    rw [hdiff]
    exact r.diff_sep ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ ⟨k, hk_lt⟩ ⟨l, hl_lt⟩ hij hkl hne_pair

namespace RealSeparatedRuler

private theorem sum_prefix_sub {k : ℕ} (g : Fin k → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ t : Fin k, if t.1 < b then g t else 0) - (∑ t : Fin k, if t.1 < a then g t else 0) =
      ∑ t : Fin k, (intervalIndicator k a b t : ℝ) * g t := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  unfold intervalIndicator
  split_ifs <;> simp <;> omega

/-- Construct a `RealSeparatedRuler n` from a feasible gap vector `g : Fin (n - 1) → ℝ`. -/
def ofGaps {n : ℕ} (g : Fin (n - 1) → ℝ) (hg : IsFeasibleGap n g) :
    RealSeparatedRuler n where
  marks i := ∑ t : Fin (n - 1), if t.1 < i.1 then g t else 0
  zero_mark _ := by simp
  strictMono i j hij := by
    refine Finset.sum_lt_sum (fun t _ ↦ ?_) ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_⟩
    · split_ifs <;> first | exact le_rfl | exact le_trans zero_le_one (hg.1 t) | omega
    · simp only [show ¬(i.1 < i.1) from lt_irrefl _, ↓reduceIte, show i.1 < j.1 from hij]
      exact lt_of_lt_of_le zero_lt_one (hg.1 ⟨i.1, by omega⟩)
  diff_ge_one i j hij := by
    rw [sum_prefix_sub g hij.le]
    have hle : (intervalIndicator (n - 1) i.1 j.1 ⟨i.1, by omega⟩ : ℝ) * g ⟨i.1, by omega⟩ ≤
        ∑ t : Fin (n - 1), (intervalIndicator (n - 1) i.1 j.1 t : ℝ) * g t := by
      refine Finset.single_le_sum
        (f := fun t : Fin (n - 1) ↦ (intervalIndicator (n - 1) i.1 j.1 t : ℝ) * g t)
        (fun t _ ↦ ?_) (Finset.mem_univ (⟨i.1, by omega⟩ : Fin (n - 1)))
      unfold intervalIndicator
      split_ifs
      · simpa using le_trans zero_le_one (hg.1 t)
      · simp
    have hind : intervalIndicator (n - 1) i.1 j.1 ⟨i.1, by omega⟩ = 1 := by
      unfold intervalIndicator; simp [show i.1 < j.1 from hij]
    rw [hind, Int.cast_one, one_mul] at hle
    exact le_trans (hg.1 ⟨i.1, by omega⟩) hle
  diff_sep i j k l hij hkl hne := by
    have hrel := hg.2 _ (diff_mem_relationSet i j k l hij hkl hne)
    rw [abs_sum_normalizeRel] at hrel
    rw [sum_prefix_sub g hij.le, sum_prefix_sub g hkl.le, ← Finset.sum_sub_distrib]
    simpa [Pi.sub_apply, Int.cast_sub, sub_mul] using hrel

@[simp]
theorem gaps_ofGaps {n : ℕ} (g : Fin (n - 1) → ℝ) (hg : IsFeasibleGap n g) :
    (ofGaps g hg).gaps = g := by
  ext t; unfold gaps ofGaps
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single t]
  · simp
  · intro s _ hst
    have hne : s.1 ≠ t.1 := fun h ↦ hst (Fin.ext h)
    dsimp only; split_ifs <;> simp <;> omega
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

@[simp]
theorem length_ofGaps {n : ℕ} (g : Fin (n - 1) → ℝ) (hg : IsFeasibleGap n g) :
    (ofGaps g hg).length = ∑ t : Fin (n - 1), g t := by
  rw [← sum_gaps_eq_length (ofGaps g hg), gaps_ofGaps]

theorem ofGaps_gaps {n : ℕ} (r : RealSeparatedRuler n) :
    ofGaps r.gaps r.isFeasibleGap_gaps = r := by
  ext i; exact sum_gaps_prefix r i.1 i.isLt

end RealSeparatedRuler

theorem isFeasibleGap_iff_exists_ruler {n : ℕ} (g : Fin (n - 1) → ℝ) :
    IsFeasibleGap n g ↔ ∃ r : RealSeparatedRuler n, r.gaps = g :=
  ⟨fun hg ↦ ⟨RealSeparatedRuler.ofGaps g hg, RealSeparatedRuler.gaps_ofGaps g hg⟩,
    fun ⟨r, hr⟩ ↦ hr ▸ r.isFeasibleGap_gaps⟩

theorem realGolombNum_le_sum_of_isFeasibleGap {n : ℕ} {g : Fin (n - 1) → ℝ}
    (hg : IsFeasibleGap n g) : realGolombNum n ≤ ∑ t : Fin (n - 1), g t := by
  simpa using realGolombNum_le_length (RealSeparatedRuler.ofGaps g hg)

/-- The polyhedral chamber $P_\sigma$ associated to a sign assignment `σ` on `relationSet n`. -/
def chamber (n : ℕ) (σ : (Fin (n - 1) → ℤ) → ℤ) : Set (Fin (n - 1) → ℝ) :=
  { g | ∀ e ∈ relationSet n, 1 ≤ (σ e : ℝ) * ∑ t : Fin (n - 1), (e t : ℝ) * g t }

/-- A valid chamber sign vector `σ : (Fin (n - 1) → ℤ) → ℤ` is supported on `relationSet n`,
takes values in `{-1, 1}` on `relationSet n`, and equals `+1` on every interval indicator. -/
def IsValidChamberSign (n : ℕ) (σ : (Fin (n - 1) → ℤ) → ℤ) : Prop :=
  (∀ e, e ∉ relationSet n → σ e = 0) ∧
  (∀ e ∈ relationSet n, σ e = 1 ∨ σ e = -1) ∧
  (∀ i j : Fin n, i < j → σ (intervalIndicator (n - 1) i.1 j.1) = 1)

theorem finite_isValidChamberSign (n : ℕ) : Finite { σ // IsValidChamberSign n σ } := by
  refine Finite.of_injective (fun σ (e : relationSet n) ↦ decide (σ.1 e.1 = 1)) ?_
  intro σ₁ σ₂ hfeq
  ext e
  by_cases he : e ∈ relationSet n
  · have hb := congrFun hfeq ⟨e, he⟩
    simp only [decide_eq_decide] at hb
    rcases σ₁.2.2.1 e he with h1 | h1 <;> rcases σ₂.2.2.1 e he with h2 | h2
    · rw [h1, h2]
    · exfalso; have := hb.mp h1; omega
    · exfalso; have := hb.mpr h2; omega
    · rw [h1, h2]
  · rw [σ₁.2.1 e he, σ₂.2.1 e he]

theorem isFeasibleGap_of_mem_chamber {n : ℕ} {σ : (Fin (n - 1) → ℤ) → ℤ}
    (hσ : IsValidChamberSign n σ) {g : Fin (n - 1) → ℝ} (hg : g ∈ chamber n σ) :
    IsFeasibleGap n g := by
  refine ⟨fun t ↦ ?_, fun e he ↦ ?_⟩
  · have hcomb := hg _ (unit_mem_relationSet t)
    have hsig : σ (Pi.single t (1 : ℤ)) = 1 := by
      rw [single_eq_intervalIndicator]
      have ht := t.isLt; have hn : 0 < n := by omega
      exact hσ.2.2 ⟨t.1, by omega⟩ ⟨t.1 + 1, by omega⟩ (Nat.lt_succ_self _)
    rw [hsig, Int.cast_one, one_mul] at hcomb
    simpa [Pi.single_apply] using hcomb
  · have hcomb := hg e he
    rcases hσ.2.1 e he with hpos | hneg
    · rw [hpos, Int.cast_one, one_mul] at hcomb
      rw [abs_of_nonneg (by linarith)]; exact hcomb
    · rw [hneg, Int.cast_neg, Int.cast_one, neg_one_mul] at hcomb
      rw [abs_of_nonpos (by linarith)]; exact hcomb

theorem existsUnique_chamber_of_ruler {n : ℕ} (r : RealSeparatedRuler n) :
    ∃! σ : (Fin (n - 1) → ℤ) → ℤ, IsValidChamberSign n σ ∧ r.gaps ∈ chamber n σ := by
  classical
  let σ₀ : (Fin (n - 1) → ℤ) → ℤ := fun e ↦
    if e ∈ relationSet n then if 0 ≤ ∑ t : Fin (n - 1), (e t : ℝ) * r.gaps t then 1 else -1 else 0
  refine ⟨σ₀, ⟨⟨fun e he ↦ by simp [σ₀, he],
    fun e he ↦ by simp only [σ₀, he, ↓reduceIte]; split_ifs <;> simp,
    fun i j hij ↦ ?_⟩, fun e he ↦ ?_⟩, ?_⟩
  · have hnonneg : 0 ≤ ∑ t : Fin (n - 1), (intervalIndicator (n - 1) i.1 j.1 t : ℝ) * r.gaps t := by
      rw [r.sum_indicator_gaps_eq_diff hij.le]; linarith [r.diff_ge_one i j hij]
    simp [σ₀, intervalIndicator_mem_relationSet i j hij, hnonneg]
  · have hrel := r.isFeasibleGap_gaps.2 e he
    simp only [σ₀, he, ↓reduceIte]
    split_ifs with hnonneg
    · rw [abs_of_nonneg hnonneg] at hrel; simpa using hrel
    · rw [abs_of_neg (lt_of_not_ge hnonneg)] at hrel; simpa using hrel
  · rintro σ ⟨hσ, hg⟩
    ext e
    by_cases he : e ∈ relationSet n
    · have hcomb := hg e he
      rcases hσ.2.1 e he with h1 | h1
      · rw [h1, Int.cast_one, one_mul] at hcomb
        simp [σ₀, he, h1, show 0 ≤ ∑ t : Fin (n - 1), (e t : ℝ) * r.gaps t by linarith]
      · rw [h1, Int.cast_neg, Int.cast_one, neg_one_mul] at hcomb
        simp [σ₀, he, h1, show ¬(0 ≤ ∑ t : Fin (n - 1), (e t : ℝ) * r.gaps t) by linarith]
    · rw [hσ.1 e he]; simp [σ₀, he]

/-! ### Vertices of chambers (`lem:vertices`) -/

private theorem continuous_finset_linear {k : ℕ} (c : Fin k → ℝ) :
    Continuous fun g : Fin k → ℝ ↦ ∑ t : Fin k, c t * g t := by
  classical
  suffices ∀ S : Finset (Fin k), Continuous fun g : Fin k → ℝ ↦ ∑ t ∈ S, c t * g t from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (continuous_const.mul (continuous_apply a)).add ih

private theorem isClosed_chamber (n : ℕ) (σ : (Fin (n - 1) → ℤ) → ℤ) :
    IsClosed (chamber n σ) := by
  have heq : chamber n σ = ⋂ e ∈ relationSet n,
      { g : Fin (n - 1) → ℝ | 1 ≤ (σ e : ℝ) * ∑ t : Fin (n - 1), (e t : ℝ) * g t } := by
    ext g; simp [chamber]
  rw [heq]
  exact isClosed_biInter fun e _ ↦
    isClosed_le continuous_const (continuous_const.mul (continuous_finset_linear fun t ↦ (e t : ℝ)))

theorem realGolombNum_attained (n : ℕ) :
    ∃ r : RealSeparatedRuler n, r.length = realGolombNum n := by
  let r₀ := (powersOfTwoRuler n).toRealRuler
  let B : ℝ := r₀.length
  let box : Set (Fin (n - 1) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 B
  let K : Set (Fin (n - 1) → ℝ) := ⋃ (σ : { σ // IsValidChamberSign n σ }), (box ∩ chamber n σ.1)
  have hfin : Finite { σ // IsValidChamberSign n σ } := finite_isValidChamberSign n
  have hK_compact : IsCompact K :=
    isCompact_iUnion fun σ ↦
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right (isClosed_chamber n σ.1)
  have r_mem_box : ∀ r : RealSeparatedRuler n, r.length ≤ B → r.gaps ∈ box := fun r hr t _ ↦
    ⟨le_trans zero_le_one (r.one_le_gaps t), le_trans (by
      simpa [r.sum_gaps_eq_length] using Finset.single_le_sum
        (fun s _ ↦ le_trans zero_le_one (r.one_le_gaps s)) (Finset.mem_univ t)) hr⟩
  obtain ⟨σ₀, ⟨hσ₀, hch₀⟩, -⟩ := existsUnique_chamber_of_ruler r₀
  have hK_ne : K.Nonempty := ⟨r₀.gaps, Set.mem_iUnion.mpr ⟨⟨σ₀, hσ₀⟩, r_mem_box r₀ le_rfl, hch₀⟩⟩
  have hL_cont : Continuous fun g : Fin (n - 1) → ℝ ↦ ∑ t : Fin (n - 1), g t := by
    simpa using continuous_finset_linear (k := n - 1) (fun _ ↦ 1)
  obtain ⟨g, hgK, hg_min⟩ := hK_compact.exists_isMinOn hK_ne hL_cont.continuousOn
  rcases Set.mem_iUnion.mp hgK with ⟨⟨σ, hσ⟩, _, hg_ch⟩
  let r_opt := RealSeparatedRuler.ofGaps g (isFeasibleGap_of_mem_chamber hσ hg_ch)
  refine ⟨r_opt, le_antisymm (le_realGolombNum fun r ↦ ?_) (realGolombNum_le_length r_opt)⟩
  rw [RealSeparatedRuler.length_ofGaps]
  by_cases hr : r.length ≤ B
  · obtain ⟨σr, ⟨hσr, hchr⟩, -⟩ := existsUnique_chamber_of_ruler r
    have hle : ∑ t, g t ≤ ∑ t, r.gaps t :=
      hg_min (Set.mem_iUnion.mpr ⟨⟨σr, hσr⟩, r_mem_box r hr, hchr⟩)
    simpa [r.sum_gaps_eq_length] using hle
  · have hle0 : ∑ t, g t ≤ ∑ t, r₀.gaps t :=
      hg_min (Set.mem_iUnion.mpr ⟨⟨σ₀, hσ₀⟩, r_mem_box r₀ le_rfl, hch₀⟩)
    rw [r₀.sum_gaps_eq_length] at hle0
    exact le_trans hle0 (lt_of_not_ge hr).le

private noncomputable def tightRows {n : ℕ} (σ : (Fin (n - 1) → ℤ) → ℤ)
    (g : Fin (n - 1) → ℝ) : Finset (Fin (n - 1) → ℤ) :=
  (relationSet n).filter fun e ↦ (σ e : ℝ) * ∑ t : Fin (n - 1), (e t : ℝ) * g t = 1

private noncomputable def tightSpan {n : ℕ} (σ : (Fin (n - 1) → ℤ) → ℤ)
    (g : Fin (n - 1) → ℝ) : Submodule ℝ (Fin (n - 1) → ℝ) :=
  Submodule.span ℝ ((fun e : Fin (n - 1) → ℤ ↦ fun t ↦ (e t : ℝ)) '' (tightRows σ g : Set _))

private theorem exists_full_rank_chamber_minimizer {n : ℕ}
    (σ : (Fin (n - 1) → ℤ) → ℤ) (hσ : IsValidChamberSign n σ) :
    ∀ (m : ℕ) (g : Fin (n - 1) → ℝ),
      g ∈ chamber n σ →
      (∀ g' ∈ chamber n σ, ∑ t, g t ≤ ∑ t, g' t) →
      (n - 1) - Module.finrank ℝ (tightSpan σ g) ≤ m →
      ∃ g' ∈ chamber n σ, ∑ t, g' t = ∑ t, g t ∧ Module.finrank ℝ (tightSpan σ g') = n - 1 := by
  intro m
  induction m with
  | zero =>
    intro g hg _ hm
    have hle : Module.finrank ℝ (tightSpan σ g) ≤ n - 1 := by
      simpa [Module.finrank_pi_fintype, Module.finrank_self] using
        Submodule.finrank_le (tightSpan σ g)
    exact ⟨g, hg, rfl, by omega⟩
  | succ m ih =>
    intro g hg hmin hm
    have hle_dim : Module.finrank ℝ (tightSpan σ g) ≤ n - 1 := by
      simpa [Module.finrank_pi_fintype, Module.finrank_self] using
        Submodule.finrank_le (tightSpan σ g)
    rcases eq_or_lt_of_le hle_dim with heq | hlt
    · exact ⟨g, hg, rfl, heq⟩
    · have hne_top : tightSpan σ g ≠ ⊤ := fun htop ↦ by
        rw [htop, finrank_top, Module.finrank_pi_fintype, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, Module.finrank_self, mul_one] at hlt
        exact lt_irrefl _ hlt
      obtain ⟨v, hv⟩ : ∃ v : Fin (n - 1) → ℝ, v ∉ tightSpan σ g := by
        by_contra hall; push Not at hall; exact hne_top (eq_top_iff.mpr fun x _ ↦ hall x)
      obtain ⟨φ, hφ_ann, hφ_ne⟩ : ∃ φ ∈ (tightSpan σ g).dualAnnihilator, φ v ≠ 0 := by
        by_contra hall; push Not at hall
        exact hv ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ v).mp hall)
      let d₀ : Fin (n - 1) → ℝ := fun t ↦ φ (Pi.single t 1)
      have hφ_eq : ∀ w : Fin (n - 1) → ℝ, φ w = ∑ t, w t * d₀ t := fun w ↦ by
        have hw : w = ∑ t : Fin (n - 1), w t • Pi.single t (1 : ℝ) := by
          ext s; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hw]
        simp [map_sum, map_smul, smul_eq_mul, d₀]
      have hd₀_ne : d₀ ≠ 0 := fun hz ↦ hφ_ne (by rw [hφ_eq v, hz]; simp)
      let d : Fin (n - 1) → ℝ := if 0 < ∑ t, d₀ t then -d₀ else d₀
      have hd_ne : d ≠ 0 := by dsimp only [d]; split_ifs <;> simp [hd₀_ne]
      have hd_sum_nonpos : ∑ t, d t ≤ 0 := by
        dsimp only [d]; split_ifs with hpos
        · simp [Finset.sum_neg_distrib]; linarith
        · exact le_of_not_gt hpos
      have hd_ann : ∀ w ∈ tightSpan σ g, ∑ t : Fin (n - 1), w t * d t = 0 := fun w hw ↦ by
        have h0 := (Submodule.mem_dualAnnihilator φ).mp hφ_ann w hw
        rw [hφ_eq] at h0
        dsimp only [d]; split_ifs
        · simp [mul_neg, Finset.sum_neg_distrib, h0]
        · exact h0
      let negRels : Finset (Fin (n - 1) → ℤ) :=
        (relationSet n).filter fun e ↦ (σ e : ℝ) * ∑ t, (e t : ℝ) * d t < 0
      have hneg_ne : negRels.Nonempty := by
        by_contra h_empty; rw [Finset.not_nonempty_iff_eq_empty] at h_empty
        have hd_nonneg : ∀ t : Fin (n - 1), 0 ≤ d t := fun t ↦ by
          have hu_not : Pi.single t (1 : ℤ) ∉ negRels := by
            rw [h_empty]; exact Finset.notMem_empty _
          simp only [negRels, Finset.mem_filter, unit_mem_relationSet t, true_and, not_lt] at hu_not
          have hsig : σ (Pi.single t (1 : ℤ)) = 1 := by
            rw [single_eq_intervalIndicator]
            have ht := t.isLt; have hn : 0 < n := by omega
            exact hσ.2.2 ⟨t.1, by omega⟩ ⟨t.1 + 1, by omega⟩ (Nat.lt_succ_self _)
          rw [hsig, Int.cast_one, one_mul] at hu_not
          simpa [Pi.single_apply] using hu_not
        have hsum_zero : ∑ t, d t = 0 :=
          le_antisymm hd_sum_nonpos (Finset.sum_nonneg fun t _ ↦ hd_nonneg t)
        exact hd_ne (funext fun t ↦
          (Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ hd_nonneg s)).mp
            hsum_zero t (Finset.mem_univ _))
      let ratio : (Fin (n - 1) → ℤ) → ℝ := fun e ↦
        ((σ e : ℝ) * (∑ t, (e t : ℝ) * g t) - 1) / (-(σ e : ℝ) * ∑ t, (e t : ℝ) * d t)
      obtain ⟨eStar, heStar_mem, heStar_min⟩ := Finset.exists_min_image negRels ratio hneg_ne
      have heStar_rel : eStar ∈ relationSet n := (Finset.mem_filter.mp heStar_mem).1
      have heStar_neg : (σ eStar : ℝ) * ∑ t, (eStar t : ℝ) * d t < 0 :=
        (Finset.mem_filter.mp heStar_mem).2
      have heStar_gt : 1 < (σ eStar : ℝ) * ∑ t, (eStar t : ℝ) * g t := by
        refine lt_of_le_of_ne (hg eStar heStar_rel) fun heq ↦ ?_
        have := hd_ann _
          (Submodule.subset_span ⟨eStar, Finset.mem_filter.mpr ⟨heStar_rel, heq.symm⟩, rfl⟩)
        rw [this, mul_zero] at heStar_neg; exact lt_irrefl 0 heStar_neg
      let lam : ℝ := ratio eStar
      have hlam_pos : 0 < lam := div_pos (by linarith) (by linarith)
      let g' : Fin (n - 1) → ℝ := fun t ↦ g t + lam * d t
      have hdot (e : Fin (n - 1) → ℤ) :
          (σ e : ℝ) * ∑ t, (e t : ℝ) * g' t =
            (σ e : ℝ) * ∑ t, (e t : ℝ) * g t + lam * ((σ e : ℝ) * ∑ t, (e t : ℝ) * d t) := by
        have hs : ∑ t, (e t : ℝ) * g' t = (∑ t, (e t : ℝ) * g t) + lam * ∑ t, (e t : ℝ) * d t := by
          simp only [g', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun t _ ↦ by ring
        rw [hs]; ring
      have hg'_ch : g' ∈ chamber n σ := fun e he ↦ by
        rw [hdot]
        by_cases hed : (σ e : ℝ) * ∑ t, (e t : ℝ) * d t < 0
        · have hrat := heStar_min e (Finset.mem_filter.mpr ⟨he, hed⟩)
          have hmul :=
            (le_div_iff₀ (show 0 < -(σ e : ℝ) * ∑ t, (e t : ℝ) * d t by linarith)).mp hrat
          linarith
        · linarith [hg e he, mul_nonneg hlam_pos.le (le_of_not_gt hed)]
      have hsum_g' : ∑ t, g' t = ∑ t, g t + lam * ∑ t, d t := by
        simp [g', Finset.sum_add_distrib, ← Finset.mul_sum]
      rcases lt_or_eq_of_le hd_sum_nonpos with hd_neg | hd_zero
      · exfalso
        have hle := hmin g' hg'_ch
        rw [hsum_g'] at hle
        linarith [mul_neg_of_pos_of_neg hlam_pos hd_neg]
      · have hL_eq : ∑ t, g' t = ∑ t, g t := by rw [hsum_g', hd_zero, mul_zero, add_zero]
        have hsub_tight : tightRows σ g ⊆ tightRows σ g' := fun e he ↦ by
          have he_f := Finset.mem_filter.mp he
          refine Finset.mem_filter.mpr ⟨he_f.1, ?_⟩
          have hd0 := hd_ann _ (Submodule.subset_span ⟨e, he, rfl⟩)
          rw [hdot, he_f.2, hd0, mul_zero, mul_zero, add_zero]
        have heStar_tight' : eStar ∈ tightRows σ g' := by
          refine Finset.mem_filter.mpr ⟨heStar_rel, ?_⟩
          rw [hdot]
          have hne0 : -(σ eStar : ℝ) * ∑ t, (eStar t : ℝ) * d t ≠ 0 := by linarith
          have hdiv : lam * ((σ eStar : ℝ) * ∑ t, (eStar t : ℝ) * d t) =
              -((σ eStar : ℝ) * ∑ t, (eStar t : ℝ) * g t - 1) := by
            have hmul_neg : lam * ((σ eStar : ℝ) * ∑ t, (eStar t : ℝ) * d t) =
                -(ratio eStar * (-(σ eStar : ℝ) * ∑ t, (eStar t : ℝ) * d t)) := by
              dsimp only [lam]; ring
            rw [hmul_neg]
            dsimp only [ratio]
            rw [div_mul_cancel₀ _ hne0]
          linarith
        have hspan_lt : tightSpan σ g < tightSpan σ g' := by
          refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono hsub_tight)) fun heq ↦ ?_
          have hmem : (fun t ↦ (eStar t : ℝ)) ∈ tightSpan σ g := by
            rw [heq]; exact Submodule.subset_span ⟨eStar, heStar_tight', rfl⟩
          rw [hd_ann _ hmem, mul_zero] at heStar_neg; exact lt_irrefl 0 heStar_neg
        have hrank_lt := Submodule.finrank_lt_finrank_of_lt hspan_lt
        obtain ⟨g'', hg'', hL'', hrank''⟩ :=
          ih g' hg'_ch (fun w hw ↦ by rw [hL_eq]; exact hmin w hw) (by omega)
        exact ⟨g'', hg'', hL''.trans hL_eq, hrank''⟩

theorem vertex_characterization (n : ℕ) :
    ∃ (g : Fin (n - 1) → ℝ) (M : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ)
      (s : Fin (n - 1) → ℤ),
      IsFeasibleGap n g ∧
      (∀ i, M i ∈ relationSet n) ∧
      M.det ≠ 0 ∧
      (∀ i, s i = 1 ∨ s i = -1) ∧
      M.map (Int.cast : ℤ → ℝ) *ᵥ g = (fun i ↦ (s i : ℝ)) ∧
      ∑ t, g t = realGolombNum n := by
  classical
  obtain ⟨r, hr⟩ := realGolombNum_attained n
  obtain ⟨σ, ⟨hσ, hr_ch⟩, -⟩ := existsUnique_chamber_of_ruler r
  have hmin : ∀ g' ∈ chamber n σ, ∑ t, r.gaps t ≤ ∑ t, g' t := fun g' hg' ↦ by
    rw [r.sum_gaps_eq_length, hr]
    exact realGolombNum_le_sum_of_isFeasibleGap (isFeasibleGap_of_mem_chamber hσ hg')
  obtain ⟨g, hg_ch, hg_sum, hrank⟩ :=
    exists_full_rank_chamber_minimizer σ hσ (n - 1) r.gaps hr_ch hmin (Nat.sub_le _ _)
  have hspan_top : tightSpan σ g = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      simpa [Module.finrank_pi_fintype, Module.finrank_self] using hrank)
  let rowVec : (Fin (n - 1) → ℤ) → (Fin (n - 1) → ℝ) := fun e t ↦ (e t : ℝ)
  obtain ⟨B, hB_sub, hB_span, hB_indep⟩ :=
    exists_linearIndependent ℝ (rowVec '' (tightRows σ g : Set _))
  have hB_fin : B.Finite := (Set.Finite.image rowVec (tightRows σ g).finite_toSet).subset hB_sub
  let fB : Fintype B := hB_fin.fintype
  have hcard : Fintype.card B = n - 1 := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ B) = Fintype.card B := by
      rw [finrank_span_set_eq_card (by simpa using hB_indep.linearIndepOn_id), Set.toFinset_card]
    have h2 : Submodule.span ℝ B = ⊤ := hB_span.trans hspan_top
    rw [h2, finrank_top, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Module.finrank_self, mul_one] at h1
    exact h1.symm
  let equiv : Fin (n - 1) ≃ B := (Fintype.equivFinOfCardEq hcard).symm
  have hex_row : ∀ i : Fin (n - 1), ∃ e ∈ tightRows σ g, rowVec e = (equiv i).1 :=
    fun i ↦ hB_sub (equiv i).2
  choose e he_tight he_vec using hex_row
  let M : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ := Matrix.of fun i t ↦ e i t
  refine ⟨g, M, fun i ↦ σ (e i), isFeasibleGap_of_mem_chamber hσ hg_ch,
    fun i ↦ (Finset.mem_filter.mp (he_tight i)).1, ?_,
    fun i ↦ hσ.2.1 _ (Finset.mem_filter.mp (he_tight i)).1, ?_, ?_⟩
  · let Mℝ : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := M.map Int.cast
    have hrows : Mℝ.row = fun i ↦ (equiv i).1 := by
      ext i t; exact congrFun (he_vec i) t
    have hunit : IsUnit Mℝ :=
      Matrix.linearIndependent_row_iff_isUnit.mp (hrows ▸ hB_indep.comp equiv equiv.injective)
    have hdet_ne : Mℝ.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det Mℝ).mp hunit |>.ne_zero
    intro hdet0
    apply hdet_ne
    have hmap : Mℝ.det = (M.det : ℝ) := by
      simpa [Mℝ] using (RingHom.map_det (Int.castRingHom ℝ) M).symm
    rw [hmap, hdet0, Int.cast_zero]
  · ext i
    have ht := (Finset.mem_filter.mp (he_tight i)).2
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M, Matrix.of_apply]
    rcases hσ.2.1 _ (Finset.mem_filter.mp (he_tight i)).1 with h1 | h1
    · rw [h1, Int.cast_one, one_mul] at ht; simpa [h1] using ht
    · rw [h1, Int.cast_neg, Int.cast_one, neg_one_mul] at ht; simpa [h1] using by linarith
  · rw [hg_sum, r.sum_gaps_eq_length, hr]

theorem cramer_vertex_integral_mul {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℤ)
    (g : Fin k → ℝ) (s : Fin k → ℤ)
    (hmul : M.map (Int.cast : ℤ → ℝ) *ᵥ g = (fun i ↦ (s i : ℝ))) :
    ∀ t : Fin k, ∃ z : ℤ, ((Int.natAbs M.det : ℤ) : ℝ) * g t = z := by
  intro t
  let Mℝ : Matrix (Fin k) (Fin k) ℝ := M.map Int.cast
  have hadjℝ : (M.adjugate.map (Int.cast : ℤ → ℝ)) * Mℝ =
      (M.det : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j
    have h1 := congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun (Matrix.adjugate_mul M) i) j)
    simpa [Mℝ, Matrix.mul_apply, Matrix.one_apply] using h1
  have hvec : (M.det : ℝ) • g = (M.adjugate.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (s i : ℝ)) := by
    rw [← hmul, Matrix.mulVec_mulVec, hadjℝ, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcoord := congrFun hvec t
  have hrhs : ((M.adjugate.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (s i : ℝ))) t =
      ((M.adjugate *ᵥ s) t : ℝ) := by
    simp [Matrix.mulVec, dotProduct]
  rw [Pi.smul_apply, smul_eq_mul, hrhs] at hcoord
  refine ⟨Int.sign M.det * (M.adjugate *ᵥ s) t, ?_⟩
  have hsign : (Int.natAbs M.det : ℤ) = Int.sign M.det * M.det := by
    rcases lt_trichotomy M.det 0 with hneg | hzero | hpos
    · rw [Int.sign_eq_neg_one_of_neg hneg]; omega
    · simp [hzero]
    · rw [Int.sign_eq_one_of_pos hpos]; omega
  rw [hsign, Int.cast_mul, mul_assoc, hcoord, Int.cast_mul]

theorem intGolombRuler_of_feasible_integral {n : ℕ}
    (g : Fin (n - 1) → ℝ) (hg : IsFeasibleGap n g) (hint : ∀ t, ∃ z : ℤ, g t = z) :
    ∃ r : IntGolombRuler n, r.toRealRuler.gaps = g ∧ (r.length : ℝ) = ∑ t, g t := by
  choose z hz using hint
  have hz_pos : ∀ t, 1 ≤ z t := fun t ↦ by exact_mod_cast (hz t ▸ hg.1 t)
  let gNat : Fin (n - 1) → ℕ := fun t ↦ (z t).toNat
  have hgNat : ∀ t, (gNat t : ℝ) = g t := fun t ↦ by
    rw [hz t]; exact_mod_cast Int.toNat_of_nonneg (by linarith [hz_pos t])
  let rReal := RealSeparatedRuler.ofGaps g hg
  have hcast : ∀ a : Fin n,
      ((∑ t : Fin (n - 1), if t.1 < a.1 then gNat t else 0 : ℕ) : ℝ) = rReal.marks a := fun a ↦ by
    simp [rReal, RealSeparatedRuler.ofGaps, hgNat]
  let rInt : IntGolombRuler n :=
    { marks := fun i ↦ ∑ t : Fin (n - 1), if t.1 < i.1 then gNat t else 0
      zero_mark := fun _ ↦ by simp
      strictMono := fun i j hij ↦ Finset.sum_lt_sum
        (fun t _ ↦ by split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | omega)
        ⟨⟨i.1, by omega⟩, Finset.mem_univ _, by
          simp only [show ¬(i.1 < i.1) from lt_irrefl _, ↓reduceIte, show i.1 < j.1 from hij]
          dsimp only [gNat]; have := hz_pos ⟨i.1, by omega⟩; omega⟩
      diff_inj := fun i j k l hij hkl hne heq ↦ by
        have hsep := rReal.diff_sep i j k l hij hkl hne
        have hij_le : (∑ t : Fin (n - 1), if t.1 < i.1 then gNat t else 0) ≤
            (∑ t : Fin (n - 1), if t.1 < j.1 then gNat t else 0) :=
          Finset.sum_le_sum fun t _ ↦ by split_ifs <;> omega
        have hkl_le : (∑ t : Fin (n - 1), if t.1 < k.1 then gNat t else 0) ≤
            (∑ t : Fin (n - 1), if t.1 < l.1 then gNat t else 0) :=
          Finset.sum_le_sum fun t _ ↦ by split_ifs <;> omega
        have hdiff_eq : (rReal.marks j - rReal.marks i) - (rReal.marks l - rReal.marks k) = 0 := by
          rw [← hcast i, ← hcast j, ← hcast k, ← hcast l, ← Nat.cast_sub hij_le,
            ← Nat.cast_sub hkl_le, heq, sub_self]
        rw [hdiff_eq, abs_zero] at hsep; linarith }
  have hgaps : rInt.toRealRuler.gaps = g := by
    ext t
    simp only [IntGolombRuler.toRealRuler, RealSeparatedRuler.gaps, rInt]
    rw [hcast ⟨t.1 + 1, by omega⟩, hcast ⟨t.1, by omega⟩]
    exact congrFun (RealSeparatedRuler.gaps_ofGaps g hg) t
  exact ⟨rInt, hgaps, by
    rw [← IntGolombRuler.length_toRealRuler, ← RealSeparatedRuler.sum_gaps_eq_length, hgaps]⟩

/-! ### Packing, sub-rulers, and symmetry (`lem:packing`, `lem:subrulers`, `lem:symmetry`) -/

private theorem sep_erase_min {α : Type*} [DecidableEq α] {S : Finset α} {f : α → ℝ}
    {x₀ : α} (hx₀ : x₀ ∈ S) (hmin : ∀ x ∈ S, f x₀ ≤ f x)
    (h1 : ∀ x ∈ S, 1 ≤ f x) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |f x - f y|) :
    (∀ x ∈ S.erase x₀, 1 ≤ f x - 1) ∧
      (∀ x ∈ S.erase x₀, ∀ y ∈ S.erase x₀, x ≠ y → 1 ≤ |(f x - 1) - (f y - 1)|) :=
  ⟨fun x hx ↦ by
    have hxS := Finset.mem_of_mem_erase hx
    have hdiff := hsep x hxS x₀ hx₀ (Finset.ne_of_mem_erase hx)
    rw [abs_of_nonneg (sub_nonneg.mpr (hmin x hxS))] at hdiff
    linarith [h1 x₀ hx₀],
   fun x hx y hy hxy ↦ by
    simpa using hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy⟩

private theorem sum_ge_tri_of_sep {α : Type*} (S : Finset α) (f : α → ℝ)
    (h1 : ∀ x ∈ S, 1 ≤ f x) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |f x - f y|) :
    ((S.card * (S.card + 1) : ℕ) : ℝ) / 2 ≤ ∑ x ∈ S, f x := by
  classical
  induction S using Finset.strongInduction generalizing f with
  | H S ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨x₀, hx₀, hx₀_min⟩ := Finset.exists_min_image S f hne
      obtain ⟨h1', hsep'⟩ := sep_erase_min hx₀ hx₀_min h1 hsep
      have hih := ih (S.erase x₀) (Finset.erase_ssubset hx₀) (fun x ↦ f x - 1) h1' hsep'
      have hsum' :
          ∑ x ∈ S.erase x₀, (f x - 1) = ∑ x ∈ S.erase x₀, f x - ((S.erase x₀).card : ℝ) := by
        simp [Finset.sum_sub_distrib]
      rw [hsum'] at hih
      rw [← Finset.card_erase_add_one hx₀, ← Finset.add_sum_erase S f hx₀]
      have hcast_eq :
          (↑((S.erase x₀).card * ((S.erase x₀).card + 1)) : ℝ) / 2 + ↑(S.erase x₀).card + 1 =
          (↑(((S.erase x₀).card + 1) * ((S.erase x₀).card + 1 + 1)) : ℝ) / 2 := by
        push_cast; ring
      linarith [h1 x₀ hx₀]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private theorem card_le_of_sep {α : Type*} (S : Finset α) (f : α → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (h1 : ∀ x ∈ S, 1 ≤ f x) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |f x - f y|)
    (hle : ∀ x ∈ S, f x ≤ M) : (S.card : ℝ) ≤ M := by
  classical
  induction S using Finset.strongInduction generalizing f M with
  | H S ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨x₀, hx₀, hx₀_min⟩ := Finset.exists_min_image S f hne
      obtain ⟨h1', hsep'⟩ := sep_erase_min hx₀ hx₀_min h1 hsep
      have hM' : 0 ≤ M - 1 := by linarith [h1 x₀ hx₀, hle x₀ hx₀]
      have hih := ih (S.erase x₀) (Finset.erase_ssubset hx₀) (fun x ↦ f x - 1) (M - 1) hM' h1' hsep'
        (fun x hx ↦ sub_le_sub_right (hle x (Finset.mem_of_mem_erase hx)) 1)
      rw [← Finset.card_erase_add_one hx₀]; push_cast; linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simpa using hM

theorem sum_distinct_diffs_ge {n : ℕ} (r : RealSeparatedRuler n)
    (S : Finset (Fin n × Fin n)) (hS : ∀ p ∈ S, p.1 < p.2) :
    ((S.card * (S.card + 1) : ℕ) : ℝ) / 2 ≤ ∑ p ∈ S, (r.marks p.2 - r.marks p.1) :=
  sum_ge_tri_of_sep S (fun p ↦ r.marks p.2 - r.marks p.1)
    (fun p hp ↦ r.diff_ge_one p.1 p.2 (hS p hp))
    (fun p hp q hq hpq ↦ r.diff_sep p.1 p.2 q.1 q.2 (hS p hp) (hS q hq) hpq)

private theorem card_lt_pairs_fin (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let S := Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2
    let e : { p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2 } ≃
        { p : Fin n × Fin n // p.1 < p.2 } ⊕ Fin n :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
          if hj : j.1 < n then Sum.inl ⟨(⟨i.1, Nat.lt_trans hij hj⟩, ⟨j.1, hj⟩), hij⟩
          else Sum.inr ⟨i.1, by have := j.isLt; have : i.1 < j.1 := hij; omega⟩
        invFun := Sum.elim (fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨(i.castSucc, j.castSucc), hij⟩)
          (fun i ↦ ⟨(i.castSucc, Fin.last n), by simp only [Fin.castSucc_lt_last]⟩)
        left_inv := by
          rintro ⟨⟨i, j⟩, hij⟩; dsimp only; split_ifs with hj
          · rfl
          · have hjn : j = Fin.last n := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
            subst hjn; rfl
        right_inv := by
          rintro (⟨⟨i, j⟩, hij⟩ | i)
          · simp [j.isLt]
          · simp }
    have hcard : S.card = Fintype.card { p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2 } := by
      simp [S, Fintype.card_subtype]
    have ih' : Fintype.card { p : Fin n × Fin n // p.1 < p.2 } = n * (n - 1) / 2 := by
      simpa [Fintype.card_subtype] using ih
    rw [hcard, Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, ih']
    rcases n with _ | m
    · simp
    · obtain ⟨k1, hk1⟩ := (Nat.even_mul_pred_self (m + 1)).two_dvd
      obtain ⟨k2, hk2⟩ := (Nat.even_mul_pred_self (m + 2)).two_dvd
      have hk1' : (m + 1) * m = 2 * k1 := by simpa using hk1
      have hk2' : (m + 2) * (m + 1) = 2 * k2 := by
        simpa [show m + 2 - 1 = m + 1 by omega] using hk2
      have hmul : 2 * (k1 + (m + 1)) = 2 * k2 := by
        calc 2 * (k1 + (m + 1)) = 2 * k1 + 2 * (m + 1) := by ring
          _ = (m + 1) * m + 2 * (m + 1) := by rw [hk1']
          _ = (m + 2) * (m + 1) := by ring
          _ = 2 * k2 := hk2'
      simp only [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 by omega]
      rw [hk1', hk2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
      omega

theorem length_ge_tri {n : ℕ} (r : RealSeparatedRuler n) :
    (n : ℝ) * ((n : ℝ) - 1) / 2 ≤ r.length := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let S := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
    have hle := card_le_of_sep S (fun p ↦ r.marks p.2 - r.marks p.1) r.length r.length_nonneg
      (fun p hp ↦ r.diff_ge_one p.1 p.2 (Finset.mem_filter.mp hp).2)
      (fun p hp q hq hpq ↦ r.diff_sep p.1 p.2 q.1 q.2
        (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hpq)
      (fun p _ ↦ by linarith [r.marks_nonneg p.1, r.marks_le_length p.2])
    rw [card_lt_pairs_fin] at hle
    obtain ⟨k, hk⟩ := (Nat.even_mul_pred_self n).two_dvd
    have hk' : ((n * (n - 1) : ℕ) : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk
    have hcast : ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [hk, Nat.mul_div_cancel_left _ (by decide), ← Nat.cast_one, ← Nat.cast_sub hn,
        ← Nat.cast_mul, hk']; ring
    rwa [hcast] at hle

theorem realGolombNum_eq_intGolombNum_of_le_four {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    realGolombNum n = (n : ℝ) * ((n : ℝ) - 1) / 2 ∧
      (intGolombNum n : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hlow : (n : ℝ) * ((n : ℝ) - 1) / 2 ≤ realGolombNum n :=
    le_realGolombNum fun r ↦ length_ge_tri r
  have hwit : ∃ r : IntGolombRuler n, (r.length : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    interval_cases n
    · exact ⟨powersOfTwoRuler 1, by norm_num [IntGolombRuler.length, powersOfTwoRuler]⟩
    · exact ⟨⟨![0, 1], fun _ ↦ rfl, by decide, by decide⟩, by norm_num [IntGolombRuler.length]⟩
    · exact ⟨⟨![0, 1, 3], fun _ ↦ rfl, by decide, by decide⟩, by norm_num [IntGolombRuler.length]⟩
    · exact ⟨⟨![0, 1, 4, 6], fun _ ↦ rfl, by decide, by decide⟩,
        by norm_num [IntGolombRuler.length]⟩
  obtain ⟨r, hr⟩ := hwit
  have hint_le : (intGolombNum n : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [← hr]; exact_mod_cast intGolombNum_le_length r
  have hchain := realGolombNum_le_intGolombNum n
  exact ⟨by linarith, by linarith⟩

namespace RealSeparatedRuler

/-- The sub-ruler formed by the marks `x_i, ..., x_j` translated by `-x_i`. -/
def subruler {n : ℕ} (r : RealSeparatedRuler n) {i j : Fin n} (hij : i ≤ j) :
    RealSeparatedRuler (j.1 - i.1 + 1) where
  marks t := r.marks ⟨i.1 + t.1, by omega⟩ - r.marks i
  zero_mark _ := by
    have heq : (⟨i.1 + (⟨0, Nat.zero_lt_succ _⟩ : Fin (j.1 - i.1 + 1)).1, by omega⟩ : Fin n) = i :=
      Fin.ext (by simp)
    rw [heq, sub_self]
  strictMono a b hab := by
    have hlt : (⟨i.1 + a.1, by omega⟩ : Fin n) < ⟨i.1 + b.1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    linarith [r.strictMono hlt]
  diff_ge_one a b hab := by
    have hlt : (⟨i.1 + a.1, by omega⟩ : Fin n) < ⟨i.1 + b.1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    linarith [r.diff_ge_one ⟨i.1 + a.1, by omega⟩ ⟨i.1 + b.1, by omega⟩ hlt]
  diff_sep a b c d hab hcd hne := by
    have hab' : (⟨i.1 + a.1, by omega⟩ : Fin n) < ⟨i.1 + b.1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    have hcd' : (⟨i.1 + c.1, by omega⟩ : Fin n) < ⟨i.1 + d.1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    have hne' : ((⟨i.1 + a.1, by omega⟩ : Fin n), (⟨i.1 + b.1, by omega⟩ : Fin n)) ≠
        (⟨i.1 + c.1, by omega⟩, ⟨i.1 + d.1, by omega⟩) := by
      intro h; apply hne
      have hmk := Prod.mk.inj h
      have h1 : i.1 + a.1 = i.1 + c.1 := Fin.mk.inj hmk.1
      have h2 : i.1 + b.1 = i.1 + d.1 := Fin.mk.inj hmk.2
      have ha : a = c := Fin.ext (by omega)
      have hb : b = d := Fin.ext (by omega)
      exact Prod.ext ha hb
    simpa [sub_sub_sub_cancel_right] using r.diff_sep _ _ _ _ hab' hcd' hne'

@[simp]
theorem length_subruler {n : ℕ} (r : RealSeparatedRuler n) {i j : Fin n} (hij : i ≤ j) :
    (r.subruler hij).length = r.marks j - r.marks i := by
  unfold length subruler
  simp only [Nat.zero_lt_succ, ↓reduceDIte]
  have heq : (⟨i.1 + (j.1 - i.1 + 1 - 1), by omega⟩ : Fin n) = j :=
    Fin.ext (by dsimp only; omega)
  rw [heq]

theorem realGolombNum_subruler_le {n : ℕ} (r : RealSeparatedRuler n) {i j : Fin n} (hij : i ≤ j) :
    realGolombNum (j.1 - i.1 + 1) ≤ r.marks j - r.marks i := by
  rw [← r.length_subruler hij]
  exact realGolombNum_le_length (r.subruler hij)

/-- The mirror image `x_i ↦ length - x_{n - 1 - i}` of a real $1$-separated ruler. -/
def mirror {n : ℕ} (r : RealSeparatedRuler n) : RealSeparatedRuler n where
  marks i := if h : 0 < n then r.length - r.marks ⟨n - 1 - i.1, by omega⟩ else 0
  zero_mark h := by
    simp only [h, ↓reduceDIte]
    have heq : (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ :=
      Fin.ext (by simp)
    rw [heq]; unfold length; simp [h]
  strictMono i j hij := by
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    simp only [hn, ↓reduceDIte]
    have hlt : (⟨n - 1 - j.1, by omega⟩ : Fin n) < ⟨n - 1 - i.1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    linarith [r.strictMono hlt]
  diff_ge_one i j hij := by
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    simp only [hn, ↓reduceDIte]
    have hlt : (⟨n - 1 - j.1, by omega⟩ : Fin n) < ⟨n - 1 - i.1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    linarith [r.diff_ge_one ⟨n - 1 - j.1, by omega⟩ ⟨n - 1 - i.1, by omega⟩ hlt]
  diff_sep i j k l hij hkl hne := by
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    simp only [hn, ↓reduceDIte]
    have hij' : (⟨n - 1 - j.1, by omega⟩ : Fin n) < ⟨n - 1 - i.1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    have hkl' : (⟨n - 1 - l.1, by omega⟩ : Fin n) < ⟨n - 1 - k.1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    have hne' : ((⟨n - 1 - j.1, by omega⟩ : Fin n), (⟨n - 1 - i.1, by omega⟩ : Fin n)) ≠
        (⟨n - 1 - l.1, by omega⟩, ⟨n - 1 - k.1, by omega⟩) := by
      intro h; apply hne
      have hmk := Prod.mk.inj h
      have h1 : n - 1 - j.1 = n - 1 - l.1 := by simpa using congrArg Fin.val hmk.1
      have h2 : n - 1 - i.1 = n - 1 - k.1 := by simpa using congrArg Fin.val hmk.2
      have hi : i.1 < n := i.isLt; have hj : j.1 < n := j.isLt
      have hk : k.1 < n := k.isLt; have hl : l.1 < n := l.isLt
      have hi_eq : i = k := Fin.ext (by omega)
      have hj_eq : j = l := Fin.ext (by omega)
      exact Prod.ext hi_eq hj_eq
    simpa [sub_sub_sub_cancel_left] using r.diff_sep _ _ _ _ hij' hkl' hne'

@[simp]
theorem length_mirror {n : ℕ} (r : RealSeparatedRuler n) : r.mirror.length = r.length := by
  unfold length
  split_ifs with hn
  · simp only [mirror, hn, ↓reduceDIte]
    have heq : (⟨n - 1 - (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n).1, by omega⟩ : Fin n) =
        ⟨0, hn⟩ := Fin.ext (by simp)
    rw [heq, r.zero_mark hn, sub_zero]; unfold length; simp [hn]
  · rfl

theorem gaps_mirror {n : ℕ} (r : RealSeparatedRuler n) (t : Fin (n - 1)) :
    r.mirror.gaps t = r.gaps ⟨n - 2 - t.1, by omega⟩ := by
  have ht := t.isLt; have hn : 0 < n := by omega
  simp only [gaps, mirror, hn, ↓reduceDIte]
  have h1 : (⟨n - 1 - (t.1 + 1), by omega⟩ : Fin n) = ⟨n - 2 - t.1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have h2 : (⟨n - 1 - t.1, by omega⟩ : Fin n) = ⟨(n - 2 - t.1) + 1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [h1, h2]; ring

theorem abs_gap_zero_sub_last_ge_one {n : ℕ} (r : RealSeparatedRuler n) (hn : 3 ≤ n) :
    1 ≤ |r.gaps ⟨0, by omega⟩ - r.gaps ⟨n - 2, by omega⟩| := by
  have hne : ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)) ≠
      (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) := fun h ↦ by
    have h1 := congrArg (fun p : Fin n × Fin n ↦ p.1.1) h
    dsimp only at h1; omega
  have hsep := r.diff_sep ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
    (by change 0 < 1; omega) (by change n - 2 < n - 1; omega) hne
  have heq : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  simpa [gaps, heq] using hsep

end RealSeparatedRuler

theorem realGolombNum_ge_of_forall_gap_ge {n : ℕ} (hn : 3 ≤ n) {T : ℝ}
    (h : ∀ r : RealSeparatedRuler n,
      1 ≤ r.gaps ⟨n - 2, by omega⟩ - r.gaps ⟨0, by omega⟩ → T ≤ r.length) :
    T ≤ realGolombNum n := by
  refine le_realGolombNum fun r ↦ ?_
  have habs := r.abs_gap_zero_sub_last_ge_one hn
  rcases le_or_gt 0 (r.gaps ⟨0, by omega⟩ - r.gaps ⟨n - 2, by omega⟩) with hnonneg | hneg
  · rw [abs_of_nonneg hnonneg] at habs
    have hmir : 1 ≤ r.mirror.gaps ⟨n - 2, by omega⟩ - r.mirror.gaps ⟨0, by omega⟩ := by
      rw [r.gaps_mirror ⟨n - 2, by omega⟩, r.gaps_mirror ⟨0, by omega⟩]
      have h0 : (⟨n - 2 - (n - 2), by omega⟩ : Fin (n - 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hl : (⟨n - 2 - 0, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [h0, hl]; exact habs
    simpa [r.length_mirror] using h r.mirror hmir
  · rw [abs_of_neg hneg] at habs; exact h r (by linarith)

/-! ### Sumset reformulation and $\Delta$-separated sumsets (`sec:related`) -/

theorem realSeparatedRuler_iff_oneSeparatedSumset {n : ℕ} (x : Fin n → ℝ)
    (hx0 : ∀ h : 0 < n, x ⟨0, h⟩ = 0) (hxmono : StrictMono x) :
    (∃ r : RealSeparatedRuler n, r.marks = x) ↔
      ∀ i j k l : Fin n, i ≤ j → k ≤ l → (i, j) ≠ (k, l) →
        1 ≤ |(x i + x j) - (x k + x l)| := by
  constructor
  · rintro ⟨r, rfl⟩ i j k l hij hkl hne
    wlog hic : i ≤ k generalizing i j k l
    · rw [abs_sub_comm]; exact this k l i j hkl hij hne.symm (le_of_not_ge hic)
    rcases eq_or_lt_of_le hic with rfl | hik
    · rcases lt_or_gt_of_ne (fun hjl ↦ hne (Prod.ext rfl hjl)) with hjl | hlj
      · have hge := r.diff_ge_one j l hjl
        rw [show (r.marks i + r.marks j) - (r.marks i + r.marks l) =
            -(r.marks l - r.marks j) by ring,
          abs_neg, abs_of_nonneg (by linarith)]; exact hge
      · have hge := r.diff_ge_one l j hlj
        rw [show (r.marks i + r.marks j) - (r.marks i + r.marks l) = r.marks j - r.marks l by ring,
          abs_of_nonneg (by linarith)]; exact hge
    · rcases le_or_gt j l with hjl | hlj
      · rcases eq_or_lt_of_le hjl with rfl | hjl'
        · have hge := r.diff_ge_one i k hik
          rw [show (r.marks i + r.marks j) - (r.marks k + r.marks j) =
              -(r.marks k - r.marks i) by ring,
            abs_neg, abs_of_nonneg (by linarith)]; exact hge
        · have h1 := r.diff_ge_one i k hik; have h2 := r.diff_ge_one j l hjl'
          rw [abs_of_nonpos (by linarith)]; linarith
      · rcases eq_or_lt_of_le hkl with rfl | hkl'
        · have hsep := r.diff_sep i k k j hik hlj (fun h ↦ hik.ne (congrArg Prod.fst h))
          rw [show (r.marks k - r.marks i) - (r.marks j - r.marks k) =
              -((r.marks i + r.marks j) - (r.marks k + r.marks k)) by ring, abs_neg] at hsep
          exact hsep
        · have hsep := r.diff_sep i l k j (lt_trans hik hkl') (lt_trans hkl' hlj)
            (fun h ↦ hik.ne (congrArg Prod.fst h))
          rw [show (r.marks l - r.marks i) - (r.marks j - r.marks k) =
              -((r.marks i + r.marks j) - (r.marks k + r.marks l)) by ring, abs_neg] at hsep
          exact hsep
  · intro hsum
    refine ⟨{
      marks := x, zero_mark := hx0, strictMono := hxmono
      diff_ge_one := fun i j hij ↦ by
        have h1 := hsum i j i i hij.le le_rfl (fun h ↦ hij.ne (congrArg Prod.snd h).symm)
        have hlt := hxmono hij
        rwa [show (x i + x j) - (x i + x i) = x j - x i by ring, abs_of_nonneg (by linarith)] at h1
      diff_sep := fun i j k l hij hkl hne ↦ by
        have hne_pair : (min j k, max j k) ≠ (min i l, max i l) := by
          intro h
          have ha := congrArg Prod.fst h; have hb := congrArg Prod.snd h
          dsimp only at ha hb
          rcases le_total j k with hjk | hkj <;> rcases le_total i l with hil | hli
          · simp only [min_eq_left hjk, max_eq_right hjk,
              min_eq_left hil, max_eq_right hil] at ha hb
            exact absurd hij (by rw [ha]; exact lt_irrefl _)
          · simp only [min_eq_left hjk, max_eq_right hjk,
              min_eq_right hli, max_eq_left hli] at ha hb
            exact absurd (lt_of_lt_of_le hij (ha ▸ hli)) (lt_irrefl _)
          · simp only [min_eq_right hkj, max_eq_left hkj,
              min_eq_left hil, max_eq_right hil] at ha hb
            exact hne (Prod.ext ha.symm hb)
          · simp only [min_eq_right hkj, max_eq_left hkj,
              min_eq_right hli, max_eq_left hli] at ha hb
            exact absurd hij (by rw [hb]; exact lt_irrefl _)
        have h1 := hsum (min j k) (max j k) (min i l) (max i l) min_le_max min_le_max hne_pair
        have hs1 : x (min j k) + x (max j k) = x j + x k := by
          rcases le_total j k with h | h <;> simp [h, add_comm]
        have hs2 : x (min i l) + x (max i l) = x i + x l := by
          rcases le_total i l with h | h <;> simp [h, add_comm]
        rw [hs1, hs2, show (x j + x k) - (x i + x l) = (x j - x i) - (x l - x k) by ring] at h1
        exact h1 }, rfl⟩

/-- A sequence of `n` natural numbers `0 = y_0 < y_1 < ... < y_{n-1}` whose sumset is
`Δ`-separated. -/
def IsDeltaSeparatedSumset (n : ℕ) (Δ : ℕ+) (y : Fin n → ℕ) : Prop :=
  (∀ h : 0 < n, y ⟨0, h⟩ = 0) ∧
  StrictMono y ∧
  ∀ i j k l : Fin n, i ≤ j → k ≤ l → (i, j) ≠ (k, l) →
    (Δ : ℤ) ≤ |(y i + y j : ℤ) - (y k + y l : ℤ)|

private theorem isDeltaSeparatedSumset_iff_realRuler {n : ℕ} (Δ : ℕ+) (y : Fin n → ℕ) :
    IsDeltaSeparatedSumset n Δ y ↔
      ∃ r : RealSeparatedRuler n, ∀ i, r.marks i = (y i : ℝ) / (Δ : ℝ) := by
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr Δ.pos
  let x : Fin n → ℝ := fun i ↦ (y i : ℝ) / (Δ : ℝ)
  have hscale : ∀ i j k l : Fin n,
      |(x i + x j) - (x k + x l)| = |((y i + y j : ℤ) - (y k + y l : ℤ) : ℝ)| / (Δ : ℝ) := by
    intro i j k l
    have heq : (x i + x j) - (x k + x l) =
        (((y i + y j : ℤ) - (y k + y l : ℤ) : ℝ)) / (Δ : ℝ) := by
      simp only [x, Int.cast_add, Int.cast_natCast]; ring
    rw [heq, abs_div, abs_of_pos hΔpos]
  constructor
  · rintro ⟨hy0, hymono, hsep⟩
    have hx0 : ∀ h : 0 < n, x ⟨0, h⟩ = 0 := fun h ↦ by simp [x, hy0 h]
    have hxmono : StrictMono x := fun i j hij ↦
      div_lt_div_of_pos_right (Nat.cast_lt.mpr (hymono hij)) hΔpos
    obtain ⟨r, hr⟩ := (realSeparatedRuler_iff_oneSeparatedSumset x hx0 hxmono).mpr
      fun i j k l hij hkl hne ↦ by
        rw [hscale, one_le_div hΔpos]
        exact_mod_cast hsep i j k l hij hkl hne
    exact ⟨r, fun i ↦ congrFun hr i⟩
  · rintro ⟨r, hr⟩
    have h0 : ∀ h : 0 < n, y ⟨0, h⟩ = 0 := fun h ↦ by
      have hr0 := r.zero_mark h; rw [hr, div_eq_zero_iff] at hr0
      rcases hr0 with hy | h0
      · exact_mod_cast hy
      · linarith
    have hmono : StrictMono y := fun i j hij ↦ by
      have hlt := r.strictMono hij
      rw [hr i, hr j, div_lt_div_iff_of_pos_right hΔpos] at hlt
      exact_mod_cast hlt
    have hx0 : ∀ h : 0 < n, x ⟨0, h⟩ = 0 := fun h ↦ by simp [x, h0 h]
    have hxmono : StrictMono x := fun i j hij ↦
      div_lt_div_of_pos_right (Nat.cast_lt.mpr (hmono hij)) hΔpos
    refine ⟨h0, hmono, fun i j k l hij hkl hne ↦ ?_⟩
    have h1 := (realSeparatedRuler_iff_oneSeparatedSumset x hx0 hxmono).mp
      ⟨r, funext hr⟩ i j k l hij hkl hne
    rw [hscale, one_le_div hΔpos] at h1
    exact_mod_cast h1

private theorem exists_deltaSeparatedSumset (n : ℕ) (Δ : ℕ+) :
    ∃ y : Fin n → ℕ, IsDeltaSeparatedSumset n Δ y := by
  let r := powersOfTwoRuler n
  refine ⟨fun i ↦ (Δ : ℕ) * r.marks i, (isDeltaSeparatedSumset_iff_realRuler Δ _).mpr
    ⟨r.toRealRuler, fun i ↦ ?_⟩⟩
  have hΔ : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Δ.ne_zero
  simp [IntGolombRuler.toRealRuler, mul_div_cancel_left₀ _ hΔ]

/-- The least largest element $D_\Delta(n)$ of a `Δ`-separated sumset of size `n` with minimum
element `0`. -/
noncomputable def deltaSeparatedSumsetNum (n : ℕ) (Δ : ℕ+) : ℕ :=
  sInf { L : ℕ | ∃ y : Fin n → ℕ, IsDeltaSeparatedSumset n Δ y ∧
    (if h : 0 < n then y ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0) = L }

theorem deltaSeparatedSumsetNum_attained (n : ℕ) (Δ : ℕ+) :
    ∃ y : Fin n → ℕ, IsDeltaSeparatedSumset n Δ y ∧
      (if h : 0 < n then y ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0) =
        deltaSeparatedSumsetNum n Δ := by
  obtain ⟨y₀, hy₀⟩ := exists_deltaSeparatedSumset n Δ
  exact Nat.sInf_mem (⟨_, ⟨y₀, hy₀, rfl⟩⟩ :
    { L : ℕ | ∃ y : Fin n → ℕ, IsDeltaSeparatedSumset n Δ y ∧
      (if h : 0 < n then y ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0) = L }.Nonempty)

theorem deltaSeparatedSumsetNum_le {n : ℕ} {Δ : ℕ+} {y : Fin n → ℕ}
    (hy : IsDeltaSeparatedSumset n Δ y) :
    deltaSeparatedSumsetNum n Δ ≤
      (if h : 0 < n then y ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0) :=
  Nat.sInf_le ⟨y, hy, rfl⟩

theorem realGolombNum_eq_iInf_deltaSeparated (n : ℕ) :
    realGolombNum n = sInf { x : ℝ | ∃ Δ : ℕ+, (deltaSeparatedSumsetNum n Δ : ℝ) / (Δ : ℝ) = x } ∧
      ∃ Δ : ℕ+, (deltaSeparatedSumsetNum n Δ : ℝ) / (Δ : ℝ) = realGolombNum n := by
  have hle : ∀ Δ : ℕ+, realGolombNum n ≤ (deltaSeparatedSumsetNum n Δ : ℝ) / (Δ : ℝ) := fun Δ ↦ by
    obtain ⟨y, hy, hyL⟩ := deltaSeparatedSumsetNum_attained n Δ
    obtain ⟨r, hr⟩ := (isDeltaSeparatedSumset_iff_realRuler Δ y).mp hy
    have hrlen : r.length = (deltaSeparatedSumsetNum n Δ : ℝ) / (Δ : ℝ) := by
      unfold RealSeparatedRuler.length
      split_ifs with hn
      · rw [hr, ← hyL]; simp [hn]
      · simp [← hyL, hn]
    exact hrlen ▸ realGolombNum_le_length r
  have hatt : ∃ Δ : ℕ+, (deltaSeparatedSumsetNum n Δ : ℝ) / (Δ : ℝ) = realGolombNum n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1, ?_⟩
      obtain ⟨y, _, hyL⟩ := deltaSeparatedSumsetNum_attained 0 1
      simp only [Nat.lt_irrefl, ↓reduceDIte] at hyL; simp [← hyL]
    · obtain ⟨g, M, s, hg, _, hdet, _, hmul, hsum⟩ := vertex_characterization n
      have hint := cramer_vertex_integral_mul M g s hmul
      let Δ : ℕ+ := ⟨Int.natAbs M.det, Int.natAbs_pos.mpr hdet⟩
      have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr Δ.pos
      have hg_nat : ∀ t : Fin (n - 1), ∃ m : ℕ, ((Δ : ℤ) : ℝ) * g t = m := fun t ↦ by
        obtain ⟨z, hz⟩ := hint t
        have hz0 : 0 ≤ z := by
          have : 0 ≤ ((Int.natAbs M.det : ℤ) : ℝ) * g t :=
            mul_nonneg (by positivity) (le_trans zero_le_one (hg.1 t))
          exact_mod_cast (hz ▸ this)
        refine ⟨z.toNat, ?_⟩
        rw [show ((Δ : ℤ) : ℝ) = ((Int.natAbs M.det : ℤ) : ℝ) from rfl, hz]
        exact_mod_cast (Int.toNat_of_nonneg hz0).symm
      choose m hm using hg_nat
      let r := RealSeparatedRuler.ofGaps g hg
      let y : Fin n → ℕ := fun i ↦ ∑ t : Fin (n - 1), if t.1 < i.1 then m t else 0
      have hy_eq : ∀ i : Fin n, r.marks i = (y i : ℝ) / (Δ : ℝ) := fun i ↦ by
        have hm' : ∀ t, g t = (m t : ℝ) * (Δ : ℝ)⁻¹ := fun t ↦ by
          rw [← hm t]; have hΔne : ((Δ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast Δ.ne_zero
          field_simp [hΔne]; rfl
        simp only [r, RealSeparatedRuler.ofGaps, y, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        split_ifs
        · exact hm' t
        · simp
      have hD_le :=
        deltaSeparatedSumsetNum_le ((isDeltaSeparatedSumset_iff_realRuler Δ y).mpr ⟨r, hy_eq⟩)
      have hD_le_real : (deltaSeparatedSumsetNum n Δ : ℝ) / (Δ : ℝ) ≤ realGolombNum n := by
        have h1 : (deltaSeparatedSumsetNum n Δ : ℝ) ≤
            ((if h : 0 < n then y ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0 : ℕ) : ℝ) := by
          exact_mod_cast hD_le
        have h2 := div_le_div_of_nonneg_right h1 hΔpos.le
        have hr_len : r.length =
            ((if h : 0 < n then y ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0 : ℕ) : ℝ) /
              (Δ : ℝ) := by
          simp only [RealSeparatedRuler.length, hn, ↓reduceDIte]; exact hy_eq _
        rwa [← hr_len, RealSeparatedRuler.length_ofGaps, hsum] at h2
      exact ⟨Δ, le_antisymm hD_le_real (hle Δ)⟩
  obtain ⟨Δ₀, hΔ₀⟩ := hatt
  exact ⟨le_antisymm (le_csInf ⟨_, ⟨Δ₀, hΔ₀⟩⟩ (by rintro x ⟨Δ, rfl⟩; exact hle Δ))
    (csInf_le ⟨0, by rintro x ⟨Δ, rfl⟩; positivity⟩ ⟨Δ₀, hΔ₀⟩), ⟨Δ₀, hΔ₀⟩⟩

theorem realGolombNum_eq_intGolombNum_iff_deltaSeparated (n : ℕ) :
    realGolombNum n = (intGolombNum n : ℝ) ↔
      ∀ Δ : ℕ+, deltaSeparatedSumsetNum n Δ = (Δ : ℕ) * intGolombNum n := by
  have hle_mul : ∀ Δ : ℕ+, deltaSeparatedSumsetNum n Δ ≤ (Δ : ℕ) * intGolombNum n := fun Δ ↦ by
    obtain ⟨r, hr⟩ := intGolombNum_attained n
    let y : Fin n → ℕ := fun i ↦ (Δ : ℕ) * r.marks i
    have hy : IsDeltaSeparatedSumset n Δ y :=
      (isDeltaSeparatedSumset_iff_realRuler Δ y).mpr ⟨r.toRealRuler, fun i ↦ by
        have hΔne : (Δ : ℝ) ≠ 0 := by exact_mod_cast Δ.ne_zero
        simp [y, IntGolombRuler.toRealRuler, mul_div_cancel_left₀ _ hΔne]⟩
    have hD := deltaSeparatedSumsetNum_le hy
    have hr_eq : (if h : 0 < n then y ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0) =
        (Δ : ℕ) * intGolombNum n := by
      rw [← hr]; unfold IntGolombRuler.length; split_ifs <;> simp [y]
    rwa [hr_eq] at hD
  constructor
  · intro heq Δ
    refine le_antisymm (hle_mul Δ) ?_
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr Δ.pos
    have hle_div : realGolombNum n ≤ (deltaSeparatedSumsetNum n Δ : ℝ) / (Δ : ℝ) := by
      rw [(realGolombNum_eq_iInf_deltaSeparated n).1]
      exact csInf_le ⟨0, by rintro x ⟨Δ', rfl⟩; positivity⟩ ⟨Δ, rfl⟩
    rw [heq, le_div_iff₀ hΔpos] at hle_div
    exact_mod_cast
      (by linarith : (Δ : ℝ) * (intGolombNum n : ℝ) ≤ (deltaSeparatedSumsetNum n Δ : ℝ))
  · intro hall
    obtain ⟨Δ, hΔ⟩ := (realGolombNum_eq_iInf_deltaSeparated n).2
    have hΔne : (Δ : ℝ) ≠ 0 := by exact_mod_cast Δ.ne_zero
    rw [← hΔ, hall Δ]; push_cast
    exact mul_div_cancel_left₀ _ hΔne

end Golomb

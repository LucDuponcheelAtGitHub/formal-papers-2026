module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean degree one functions
   on the Grassmann scheme", arXiv:2606.23465, https://arxiv.org/abs/2606.23465. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23465.Defs
public import Papers.arxiv_2606_23465.Lines

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classification of Boolean Degree One Functions over $\mathbb{F}_2$

This module formalizes Section 5 of `arXiv:2606.23465v2`, proving under standard
Lean axioms that the Grassmann scheme $J_2(4, 2)$ is degree-one trivial (`IsDegreeOneTrivial`).

## Main declarations

- **Coefficient sets**: `f2CPlus`, `f2CMinus`, `f2D`,
  with definitional and membership APIs, disjointness lemmas, and the complementation involution
  $c \mapsto \frac{1}{3} - c$.
- **Explicit degree-one representation on $J_2(3, 2)$**: `j232Coeff`, `j232Coeff_xPoint`,
  `j232Coeff_unique`, `j232_eq_sum`.
- **Classification on $J_2(3, 2)$**: `j232_classification` and
  `j232_plane_dichotomy`.
- **Main theorem for $q = 2$**: `isDegreeOneTrivial_zmod2_four_two`.

## Source correspondence

From `exposition.tex` (`arXiv:2606.23465v2`, Section 5):
- Lemma 5.2 (`exposition.tex:500-515`): `j232_classification` and `j232_plane_dichotomy`.
- Proposition 5.1 (`exposition.tex:494-496`): `isDegreeOneTrivial_zmod2_four_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23465

open scoped BigOperators

section CoefficientSets

/-- The coefficient set $C_+ = \{-1/2, 0, 1/2, 1\}$ arising from trivial functions on $J_2(n, 2)$
whose expansions omit the constant $1$. -/
@[nolint defsWithUnderscore]
noncomputable def f2CPlus : Set ℝ := {-1 / 2, 0, 1 / 2, 1}

/-- The coefficient set $C_- = \{-2/3, -1/6, 1/3, 5/6\}$ obtained from $C_+$ under the complement
map $c \mapsto 1/3 - c$. -/
@[nolint defsWithUnderscore]
noncomputable def f2CMinus : Set ℝ := {-2 / 3, -1 / 6, 1 / 3, 5 / 6}

/-- The coefficient set $D = \{-1/3, 1/6, 2/3\}$ arising from the non-trivial Boolean functions on
$J_2(3, 2)$. -/
@[nolint defsWithUnderscore]
noncomputable def f2D : Set ℝ := {-1 / 3, 1 / 6, 2 / 3}

/-- Definitional characterization of `f2CPlus`. -/
theorem f2CPlus_def (x : ℝ) : x ∈ f2CPlus ↔ x ∈ ({-1 / 2, 0, 1 / 2, 1} : Set ℝ) := Iff.rfl

/-- Definitional characterization of `f2CMinus`. -/
theorem f2CMinus_def (x : ℝ) :
    x ∈ f2CMinus ↔ x ∈ ({-2 / 3, -1 / 6, 1 / 3, 5 / 6} : Set ℝ) := Iff.rfl

/-- Definitional characterization of `f2D`. -/
theorem f2D_def (x : ℝ) : x ∈ f2D ↔ x ∈ ({-1 / 3, 1 / 6, 2 / 3} : Set ℝ) := Iff.rfl

/-- Explicit membership disjunction for `f2CPlus`. -/
@[simp, grind =]
theorem mem_f2CPlus_iff (x : ℝ) :
    x ∈ f2CPlus ↔ x = -1 / 2 ∨ x = 0 ∨ x = 1 / 2 ∨ x = 1 := by
  simp [f2CPlus]

/-- Explicit membership disjunction for `f2CMinus`. -/
@[simp, grind =]
theorem mem_f2CMinus_iff (x : ℝ) :
    x ∈ f2CMinus ↔ x = -2 / 3 ∨ x = -1 / 6 ∨ x = 1 / 3 ∨ x = 5 / 6 := by
  simp [f2CMinus]

/-- Explicit membership disjunction for `f2D`. -/
@[simp, grind =]
theorem mem_f2D_iff (x : ℝ) :
    x ∈ f2D ↔ x = -1 / 3 ∨ x = 1 / 6 ∨ x = 2 / 3 := by
  simp [f2D]

/-- On $\mathbb{F}_2$, `f2CPlus` coincides with `IsStep1Coeff (ZMod 2)`. -/
theorem mem_f2CPlus_iff_isStep1Coeff (x : ℝ) :
    x ∈ f2CPlus ↔ IsStep1Coeff (ZMod 2) x := by
  rw [mem_f2CPlus_iff, isStep1Coeff_iff]
  have hcard : (Fintype.card (ZMod 2) : ℝ) = 2 := by
    rw [ZMod.card 2]
    norm_num
  rw [hcard]
  norm_num

/-- Complementation $c \mapsto 1/3 - c$ maps `f2CMinus` bijectively onto `f2CPlus`. -/
theorem one_third_sub_mem_f2CPlus_iff (x : ℝ) :
    1 / 3 - x ∈ f2CPlus ↔ x ∈ f2CMinus := by
  rw [mem_f2CPlus_iff, mem_f2CMinus_iff]
  constructor
  · rintro (h | h | h | h)
    · right; right; right; linarith
    · right; right; left; linarith
    · right; left; linarith
    · left; linarith
  · rintro (h | h | h | h)
    · right; right; right; linarith
    · right; right; left; linarith
    · right; left; linarith
    · left; linarith

/-- Complementation $c \mapsto 1/3 - c$ maps `f2CPlus` bijectively onto `f2CMinus`. -/
theorem one_third_sub_mem_f2CMinus_iff (x : ℝ) :
    1 / 3 - x ∈ f2CMinus ↔ x ∈ f2CPlus := by
  rw [← one_third_sub_mem_f2CPlus_iff]
  ring_nf

/-- `f2CPlus ∪ f2CMinus` and `f2D` are disjoint. -/
theorem disjoint_f2CPlus_union_f2CMinus_f2D :
    Disjoint (f2CPlus ∪ f2CMinus) f2D := by
  rw [Set.disjoint_left]
  intro x hxC hxD
  rcases hxC with hxP | hxM
  · rw [mem_f2CPlus_iff] at hxP
    rw [mem_f2D_iff] at hxD
    rcases hxP with rfl | rfl | rfl | rfl <;>
      rcases hxD with h | h | h <;> norm_num at h
  · rw [mem_f2CMinus_iff] at hxM
    rw [mem_f2D_iff] at hxD
    rcases hxM with rfl | rfl | rfl | rfl <;>
      rcases hxD with h | h | h <;> norm_num at h

/-- `f2CPlus` and `f2CMinus` are disjoint. -/
theorem disjoint_f2CPlus_f2CMinus : Disjoint f2CPlus f2CMinus := by
  rw [Set.disjoint_left]
  intro x hxP hxM
  rw [mem_f2CPlus_iff] at hxP
  rw [mem_f2CMinus_iff] at hxM
  rcases hxP with rfl | rfl | rfl | rfl <;>
    rcases hxM with h | h | h | h <;> norm_num at h

private lemma f2C_int_coding {x : ℝ} (hx : x ∈ f2CPlus ∪ f2CMinus) :
    ∃ k : ℤ, 6 * x = (k : ℝ) ∧
      (x ∈ f2CPlus ↔ k ∈ ({-3, 0, 3, 6} : Set ℤ)) ∧
      (x ∈ f2CMinus ↔ k ∈ ({-4, -1, 2, 5} : Set ℤ)) := by
  rcases hx with hxP | hxM
  · rw [mem_f2CPlus_iff] at hxP
    rcases hxP with rfl | rfl | rfl | rfl
    · refine ⟨-3, by norm_num, by simp, by simp; norm_num⟩
    · refine ⟨0, by norm_num, by simp, by simp; norm_num⟩
    · refine ⟨3, by norm_num, by simp, by simp; norm_num⟩
    · refine ⟨6, by norm_num, by simp, by simp; norm_num⟩
  · rw [mem_f2CMinus_iff] at hxM
    rcases hxM with rfl | rfl | rfl | rfl
    · refine ⟨-4, by norm_num, by simp; norm_num, by simp⟩
    · refine ⟨-1, by norm_num, by simp; norm_num, by simp⟩
    · refine ⟨2, by norm_num, by simp; norm_num, by simp⟩
    · refine ⟨5, by norm_num, by simp; norm_num, by simp⟩

private lemma three_f2C_sum_zero_or_one {x y z : ℝ}
    (hx : x ∈ f2CPlus ∪ f2CMinus) (hy : y ∈ f2CPlus ∪ f2CMinus) (hz : z ∈ f2CPlus ∪ f2CMinus)
    (hsum : x + y + z = 0 ∨ x + y + z = 1) :
    (x ∈ f2CPlus ∧ y ∈ f2CPlus ∧ z ∈ f2CPlus) ∨
      (x ∈ f2CMinus ∧ y ∈ f2CMinus ∧ z ∈ f2CMinus) := by
  obtain ⟨kx, hkx, hxP, hxM⟩ := f2C_int_coding hx
  obtain ⟨ky, hky, hyP, hyM⟩ := f2C_int_coding hy
  obtain ⟨kz, hkz, hzP, hzM⟩ := f2C_int_coding hz
  have hksum : kx + ky + kz = 0 ∨ kx + ky + kz = 6 := by
    rcases hsum with h0 | h1
    · left; exact Int.cast_injective (α := ℝ) (by push_cast; linarith)
    · right; exact Int.cast_injective (α := ℝ) (by push_cast; linarith)
  have hkx_range : kx = -3 ∨ kx = 0 ∨ kx = 3 ∨ kx = 6 ∨ kx = -4 ∨ kx = -1 ∨ kx = 2 ∨ kx = 5 := by
    rcases hx with h | h <;> [have := hxP.mp h; have := hxM.mp h] <;> simp at this <;> omega
  have hky_range : ky = -3 ∨ ky = 0 ∨ ky = 3 ∨ ky = 6 ∨ ky = -4 ∨ ky = -1 ∨ ky = 2 ∨ ky = 5 := by
    rcases hy with h | h <;> [have := hyP.mp h; have := hyM.mp h] <;> simp at this <;> omega
  have hkz_range : kz = -3 ∨ kz = 0 ∨ kz = 3 ∨ kz = 6 ∨ kz = -4 ∨ kz = -1 ∨ kz = 2 ∨ kz = 5 := by
    rcases hz with h | h <;> [have := hzP.mp h; have := hzM.mp h] <;> simp at this <;> omega
  have hmod :
      ((kx = -3 ∨ kx = 0 ∨ kx = 3 ∨ kx = 6) ∧
       (ky = -3 ∨ ky = 0 ∨ ky = 3 ∨ ky = 6) ∧
       (kz = -3 ∨ kz = 0 ∨ kz = 3 ∨ kz = 6)) ∨
      ((kx = -4 ∨ kx = -1 ∨ kx = 2 ∨ kx = 5) ∧
       (ky = -4 ∨ ky = -1 ∨ ky = 2 ∨ ky = 5) ∧
       (kz = -4 ∨ kz = -1 ∨ kz = 2 ∨ kz = 5)) := by
    omega
  rcases hmod with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left
    exact ⟨hxP.mpr (by simpa using h1), hyP.mpr (by simpa using h2), hzP.mpr (by simpa using h3)⟩
  · right
    exact ⟨hxM.mpr (by simpa using h1), hyM.mpr (by simpa using h2), hzM.mpr (by simpa using h3)⟩

end CoefficientSets

section FanoComputableModel

private abbrev F2Point3 := {v : Fin 3 → ZMod 2 // v ≠ 0}

private noncomputable def f2Point3Equiv : F2Point3 ≃ GrassmannPoint (ZMod 2) 3 :=
  Equiv.ofBijective (fun v ↦ spanPoint (ZMod 2) v.1 v.2)
    ⟨fun u v huv ↦ by
      obtain ⟨c, hc0, hcu⟩ := (spanPoint_eq_iff u.2 v.2).mp huv
      fin_cases c
      · exact absurd rfl hc0
      · exact Subtype.ext
          (by change (1 : ZMod 2) • u.1 = v.1 at hcu; simpa only [one_smul] using hcu),
     fun p ↦ by
      obtain ⟨v, hv, rfl⟩ := exists_rep_point p
      exact ⟨⟨v, hv⟩, rfl⟩⟩

private noncomputable def f2Line3Equiv : F2Point3 ≃ GrassmannScheme (ZMod 2) 3 2 :=
  f2Point3Equiv.trans
    { toFun := dualSlice
      invFun := fun L ↦ ⟨orthSubmodule L.1, by rw [finrank_orthSubmodule, L.2]⟩
      left_inv := fun p ↦ Subtype.ext (orthSubmodule_orthSubmodule p.1)
      right_inv := fun L ↦ Subtype.ext (orthSubmodule_orthSubmodule L.1) }

private lemma f2Point3Equiv_le_f2Line3Equiv_iff (u w : F2Point3) :
    (f2Point3Equiv u).1 ≤ (f2Line3Equiv w).1 ↔ u.1 ⬝ᵥ w.1 = 0 := by
  change (spanPoint (ZMod 2) u.1 u.2).1 ≤ orthSubmodule (spanPoint (ZMod 2) w.1 w.2).1 ↔ _
  exact areOrthogonal_spanPoint_iff u.2 w.2

private def f2IncCount (u q : F2Point3) : ℕ :=
  (Finset.univ.filter (fun w : F2Point3 ↦ u.1 ⬝ᵥ w.1 = 0 ∧ q.1 ⬝ᵥ w.1 = 0)).card

private def f2NonIncCount (u q : F2Point3) : ℕ :=
  (Finset.univ.filter (fun w : F2Point3 ↦ ¬ (u.1 ⬝ᵥ w.1 = 0) ∧ q.1 ⬝ᵥ w.1 = 0)).card

private lemma f2IncCount_eq :
    ∀ u q : F2Point3, f2IncCount u q = if u = q then 3 else 1 := by
  decide

private lemma f2NonIncCount_eq :
    ∀ u q : F2Point3, f2NonIncCount u q = if u = q then 0 else 2 := by
  decide

private def f2Pts7 : Fin 7 → F2Point3 :=
  ![⟨![0, 0, 1], by decide⟩, ⟨![0, 1, 0], by decide⟩, ⟨![0, 1, 1], by decide⟩,
    ⟨![1, 0, 0], by decide⟩, ⟨![1, 0, 1], by decide⟩, ⟨![1, 1, 0], by decide⟩,
    ⟨![1, 1, 1], by decide⟩]

private noncomputable def f2Pts7Equiv : Fin 7 ≃ F2Point3 :=
  Equiv.ofBijective f2Pts7 ⟨by decide, by decide⟩

private def f2Orth7 (i j : Fin 7) : Bool :=
  decide ((f2Pts7 i).1 ⬝ᵥ (f2Pts7 j).1 = 0)

private def f2CoeffCode (m : ℕ) (i : Fin 7) : ℤ :=
  ∑ j : Fin 7, if m.testBit j.val then (if f2Orth7 i j then 2 else -1) else 0

private def codeOfBool7 (b : F2Point3 → Bool) : ℕ :=
  (if b (f2Pts7 0) then 1 else 0) +
  (if b (f2Pts7 1) then 2 else 0) +
  (if b (f2Pts7 2) then 4 else 0) +
  (if b (f2Pts7 3) then 8 else 0) +
  (if b (f2Pts7 4) then 16 else 0) +
  (if b (f2Pts7 5) then 32 else 0) +
  (if b (f2Pts7 6) then 64 else 0)

private lemma codeOfBool7_lt (b : F2Point3 → Bool) : codeOfBool7 b < 128 := by
  unfold codeOfBool7
  split_ifs <;> omega

private lemma codeOfBool7_testBit (b : F2Point3 → Bool) (j : Fin 7) :
    (codeOfBool7 b).testBit j.val = b (f2Pts7 j) := by
  unfold codeOfBool7
  fin_cases j <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    generalize b (f2Pts7 0) = b0, b (f2Pts7 1) = b1, b (f2Pts7 2) = b2,
      b (f2Pts7 3) = b3, b (f2Pts7 4) = b4, b (f2Pts7 5) = b5, b (f2Pts7 6) = b6 <;>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
    rfl

private def f2BoolCoeff6 (b : F2Point3 → Bool) (u : F2Point3) : ℤ :=
  2 * ((Finset.univ.filter (fun w : F2Point3 ↦ u.1 ⬝ᵥ w.1 = 0 ∧ b w = true)).card : ℤ) -
    ((Finset.univ.filter (fun w : F2Point3 ↦ ¬ (u.1 ⬝ᵥ w.1 = 0) ∧ b w = true)).card : ℤ)

private lemma f2BoolCoeff6_eq_f2CoeffCode (b : F2Point3 → Bool) (i : Fin 7) :
    f2BoolCoeff6 b (f2Pts7 i) = f2CoeffCode (codeOfBool7 b) i := by
  unfold f2BoolCoeff6 f2CoeffCode
  rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
    ← f2Pts7Equiv.sum_comp (fun w : F2Point3 ↦
      ((if (f2Pts7 i).1 ⬝ᵥ w.1 = 0 ∧ b w = true then 1 else 0 : ℕ) : ℤ)),
    ← f2Pts7Equiv.sum_comp (fun w : F2Point3 ↦
      ((if ¬ ((f2Pts7 i).1 ⬝ᵥ w.1 = 0) ∧ b w = true then 1 else 0 : ℕ) : ℤ)),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbit : (codeOfBool7 b).testBit j.val = b (f2Pts7 j) := codeOfBool7_testBit b j
  have heq_pt : f2Pts7Equiv j = f2Pts7 j := rfl
  rw [heq_pt, hbit]
  unfold f2Orth7
  by_cases horth : (f2Pts7 i).1 ⬝ᵥ (f2Pts7 j).1 = 0 <;> by_cases hb : b (f2Pts7 j) = true <;>
    simp [horth, hb]

private def f2CodePredicate (m : ℕ) : Bool :=
  (List.finRange 7).all (fun i ↦
    ([-4, -3, -1, 0, 2, 3, 5, 6] : List ℤ).contains (f2CoeffCode m i)) ||
  (List.finRange 7).any (fun w₀ ↦
    (List.finRange 7).any (fun u₀ ↦
      f2Orth7 u₀ w₀ &&
      ((List.finRange 7).all (fun i ↦
          f2CoeffCode m i == (if f2Orth7 i w₀ then (if i = u₀ then -2 else 4) else 1)) ||
       (List.finRange 7).all (fun i ↦
          f2CoeffCode m i == (if f2Orth7 i w₀ then (if i = u₀ then 4 else -2) else 1)))))

private def f2CodeRangeAll (start : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => f2CodePredicate (start + n) && f2CodeRangeAll start n

private lemma f2CodeRangeAll_eq_true {start n : ℕ} (h : f2CodeRangeAll start n = true)
    {k : ℕ} (hk : k < n) : f2CodePredicate (start + k) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [f2CodeRangeAll, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private lemma f2CodePredicate_all :
    ∀ m ∈ List.range 128, f2CodePredicate m = true := by
  have h0 : f2CodeRangeAll 0 32 = true := by decide
  have h1 : f2CodeRangeAll 32 32 = true := by decide
  have h2 : f2CodeRangeAll 64 32 = true := by decide
  have h3 : f2CodeRangeAll 96 32 = true := by decide
  intro m hm
  have hm_lt : m < 128 := List.mem_range.mp hm
  by_cases hm32 : m < 32
  · simpa using f2CodeRangeAll_eq_true h0 hm32
  · by_cases hm64 : m < 64
    · have hk : m - 32 < 32 := by omega
      have heq : 32 + (m - 32) = m := by omega
      simpa [heq] using f2CodeRangeAll_eq_true h1 hk
    · by_cases hm96 : m < 96
      · have hk : m - 64 < 32 := by omega
        have heq : 64 + (m - 64) = m := by omega
        simpa [heq] using f2CodeRangeAll_eq_true h2 hk
      · have hk : m - 96 < 32 := by omega
        have heq : 96 + (m - 96) = m := by omega
        simpa [heq] using f2CodeRangeAll_eq_true h3 hk

private lemma f2BoolCoeff6_classification (b : F2Point3 → Bool) :
    (∀ u : F2Point3, f2BoolCoeff6 b u ∈ ({-4, -3, -1, 0, 2, 3, 5, 6} : Finset ℤ)) ∨
    (∃ (w₀ : F2Point3) (u₀ : F2Point3), u₀.1 ⬝ᵥ w₀.1 = 0 ∧
      ((∀ u : F2Point3,
          f2BoolCoeff6 b u = if u.1 ⬝ᵥ w₀.1 = 0 then (if u = u₀ then -2 else 4) else 1) ∨
       (∀ u : F2Point3,
          f2BoolCoeff6 b u = if u.1 ⬝ᵥ w₀.1 = 0 then (if u = u₀ then 4 else -2) else 1))) := by
  have hpred := f2CodePredicate_all (codeOfBool7 b) (List.mem_range.mpr (codeOfBool7_lt b))
  unfold f2CodePredicate at hpred
  simp only [Bool.or_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at hpred
  rcases hpred with hC | ⟨w₀, _, u₀, _, huw, hD⟩
  · left
    intro u
    obtain ⟨i, rfl⟩ := f2Pts7Equiv.surjective u
    change f2BoolCoeff6 b (f2Pts7 i) ∈ _
    rw [f2BoolCoeff6_eq_f2CoeffCode]
    have hi := hC i
    simp [hi]
  · right
    refine ⟨f2Pts7 w₀, f2Pts7 u₀, decide_eq_true_iff.mp huw, ?_⟩
    rcases hD with hD1 | hD2
    · left
      intro u
      obtain ⟨i, rfl⟩ := f2Pts7Equiv.surjective u
      change f2BoolCoeff6 b (f2Pts7 i) =
        if (f2Pts7 i).1 ⬝ᵥ (f2Pts7 w₀).1 = 0 then (if f2Pts7 i = f2Pts7 u₀ then -2 else 4) else 1
      have heq : (f2Pts7 i = f2Pts7 u₀) ↔ i = u₀ := f2Pts7Equiv.injective.eq_iff
      rw [f2BoolCoeff6_eq_f2CoeffCode, hD1 i]
      simp only [heq]
      unfold f2Orth7
      by_cases h1 : (f2Pts7 i).1 ⬝ᵥ (f2Pts7 w₀).1 = 0 <;> by_cases h2 : i = u₀ <;> simp [h1, h2]
    · right
      intro u
      obtain ⟨i, rfl⟩ := f2Pts7Equiv.surjective u
      change f2BoolCoeff6 b (f2Pts7 i) =
        if (f2Pts7 i).1 ⬝ᵥ (f2Pts7 w₀).1 = 0 then (if f2Pts7 i = f2Pts7 u₀ then 4 else -2) else 1
      have heq : (f2Pts7 i = f2Pts7 u₀) ↔ i = u₀ := f2Pts7Equiv.injective.eq_iff
      rw [f2BoolCoeff6_eq_f2CoeffCode, hD2 i]
      simp only [heq]
      unfold f2Orth7
      by_cases h1 : (f2Pts7 i).1 ⬝ᵥ (f2Pts7 w₀).1 = 0 <;> by_cases h2 : i = u₀ <;> simp [h1, h2]

private lemma f2BoolCoeff6_non_trivial_one_count :
    ∀ (w₀ : F2Point3) (u₀ : F2Point3), u₀.1 ⬝ᵥ w₀.1 = 0 →
      (Finset.univ.filter (fun u : F2Point3 ↦
        (if u.1 ⬝ᵥ w₀.1 = 0 then (if u = u₀ then (-2 : ℤ) else 4) else 1) = 1)).card = 4 ∧
      (Finset.univ.filter (fun u : F2Point3 ↦
        (if u.1 ⬝ᵥ w₀.1 = 0 then (if u = u₀ then (4 : ℤ) else -2) else 1) = 1)).card = 4 := by
  decide

end FanoComputableModel

section J232Classification

/-- Explicit inversion formula recovering the degree-one point coefficient $c_p(f)$ for any
function $f : J_2(3, 2) \to \mathbb{R}$:
$c_p(f) = \frac{1}{6}\left(2 \sum_{L : p \le L} f(L) - \sum_{L : p \not\le L} f(L)\right)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def j232Coeff (f : GrassmannScheme (ZMod 2) 3 2 → ℝ)
    (p : GrassmannPoint (ZMod 2) 3) : ℝ :=
  (1 / 6 : ℝ) *
    (2 * (∑ L : GrassmannScheme (ZMod 2) 3 2,
        @ite ℝ (p.1 ≤ L.1) (Classical.propDecidable _) (f L) 0) -
      (∑ L : GrassmannScheme (ZMod 2) 3 2,
        @ite ℝ (p.1 ≤ L.1) (Classical.propDecidable _) 0 (f L)))

/-- Definitional characterization of `j232Coeff`. -/
theorem j232Coeff_def (f : GrassmannScheme (ZMod 2) 3 2 → ℝ)
    (p : GrassmannPoint (ZMod 2) 3) :
    j232Coeff f p =
      (1 / 6 : ℝ) *
        (2 * (∑ L : GrassmannScheme (ZMod 2) 3 2,
            @ite ℝ (p.1 ≤ L.1) (Classical.propDecidable _) (f L) 0) -
          (∑ L : GrassmannScheme (ZMod 2) 3 2,
            @ite ℝ (p.1 ≤ L.1) (Classical.propDecidable _) 0 (f L))) := rfl

private lemma j232_sum_inc_xPoint (p q : GrassmannPoint (ZMod 2) 3) :
    (∑ L : GrassmannScheme (ZMod 2) 3 2,
      @ite ℝ (p.1 ≤ L.1) (Classical.propDecidable _) (xPoint q L) 0) =
      if p = q then 3 else 1 := by
  classical
  let u : F2Point3 := f2Point3Equiv.symm p
  let v : F2Point3 := f2Point3Equiv.symm q
  have hp : f2Point3Equiv u = p := f2Point3Equiv.apply_symm_apply p
  have hq : f2Point3Equiv v = q := f2Point3Equiv.apply_symm_apply q
  have hsum :
      (∑ L : GrassmannScheme (ZMod 2) 3 2,
        @ite ℝ (p.1 ≤ L.1) (Classical.propDecidable _) (xPoint q L) 0) =
        ((f2IncCount u v : ℕ) : ℝ) := by
    rw [← f2Line3Equiv.sum_comp]
    unfold f2IncCount
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hpu : (p.1 ≤ (f2Line3Equiv w).1) ↔ u.1 ⬝ᵥ w.1 = 0 := by
      rw [← hp, f2Point3Equiv_le_f2Line3Equiv_iff]
    have hqv : (q.1 ≤ (f2Line3Equiv w).1) ↔ v.1 ⬝ᵥ w.1 = 0 := by
      rw [← hq, f2Point3Equiv_le_f2Line3Equiv_iff]
    by_cases h1 : u.1 ⬝ᵥ w.1 = 0 <;> by_cases h2 : v.1 ⬝ᵥ w.1 = 0 <;>
      simp [h1, h2, hpu, hqv]
  rw [hsum, f2IncCount_eq u v]
  have huv : (u = v) ↔ (p = q) := by
    rw [← hp, ← hq]
    exact f2Point3Equiv.injective.eq_iff.symm
  by_cases hpq : p = q <;> simp [hpq, huv.mpr, huv.not.mpr]

private lemma j232_sum_noninc_xPoint (p q : GrassmannPoint (ZMod 2) 3) :
    (∑ L : GrassmannScheme (ZMod 2) 3 2,
      @ite ℝ (p.1 ≤ L.1) (Classical.propDecidable _) 0 (xPoint q L)) =
      if p = q then 0 else 2 := by
  classical
  let u : F2Point3 := f2Point3Equiv.symm p
  let v : F2Point3 := f2Point3Equiv.symm q
  have hp : f2Point3Equiv u = p := f2Point3Equiv.apply_symm_apply p
  have hq : f2Point3Equiv v = q := f2Point3Equiv.apply_symm_apply q
  have hsum :
      (∑ L : GrassmannScheme (ZMod 2) 3 2,
        @ite ℝ (p.1 ≤ L.1) (Classical.propDecidable _) 0 (xPoint q L)) =
        ((f2NonIncCount u v : ℕ) : ℝ) := by
    rw [← f2Line3Equiv.sum_comp]
    unfold f2NonIncCount
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hpu : (p.1 ≤ (f2Line3Equiv w).1) ↔ u.1 ⬝ᵥ w.1 = 0 := by
      rw [← hp, f2Point3Equiv_le_f2Line3Equiv_iff]
    have hqv : (q.1 ≤ (f2Line3Equiv w).1) ↔ v.1 ⬝ᵥ w.1 = 0 := by
      rw [← hq, f2Point3Equiv_le_f2Line3Equiv_iff]
    by_cases h1 : u.1 ⬝ᵥ w.1 = 0 <;> by_cases h2 : v.1 ⬝ᵥ w.1 = 0 <;>
      simp [h1, h2, hpu, hqv]
  rw [hsum, f2NonIncCount_eq u v]
  have huv : (u = v) ↔ (p = q) := by
    rw [← hp, ← hq]
    exact f2Point3Equiv.injective.eq_iff.symm
  by_cases hpq : p = q <;> simp [hpq, huv.mpr, huv.not.mpr]

/-- `j232Coeff` recovers the Kronecker delta on point indicators `xPoint q`. -/
@[simp]
theorem j232Coeff_xPoint (p q : GrassmannPoint (ZMod 2) 3) :
    j232Coeff (xPoint q) p = if p = q then 1 else 0 := by
  rw [j232Coeff_def, j232_sum_inc_xPoint, j232_sum_noninc_xPoint]
  by_cases hpq : p = q
  · simp [hpq]; norm_num
  · simp [hpq]

/-- Uniqueness of the degree-one expansion on $J_2(3, 2)$: any coefficients $c_p$ satisfying
$f = \sum_p c_p x_p$ must equal `j232Coeff f p`. -/
theorem j232Coeff_unique {f : GrassmannScheme (ZMod 2) 3 2 → ℝ}
    {c : GrassmannPoint (ZMod 2) 3 → ℝ}
    (hc : ∀ L, f L = ∑ p : GrassmannPoint (ZMod 2) 3, c p * xPoint p L)
    (p : GrassmannPoint (ZMod 2) 3) :
    c p = j232Coeff f p := by
  classical
  rw [j232Coeff_def]
  have h1 :
      (∑ L : GrassmannScheme (ZMod 2) 3 2,
        @ite ℝ (p.1 ≤ L.1) (Classical.propDecidable _) (f L) 0) =
        ∑ q : GrassmannPoint (ZMod 2) 3,
          c q * (∑ L : GrassmannScheme (ZMod 2) 3 2,
            @ite ℝ (p.1 ≤ L.1) (Classical.propDecidable _) (xPoint q L) 0) := by
    have hstep :
        (∑ L : GrassmannScheme (ZMod 2) 3 2,
          @ite ℝ (p.1 ≤ L.1) (Classical.propDecidable _) (f L) 0) =
        ∑ L : GrassmannScheme (ZMod 2) 3 2,
          ∑ q : GrassmannPoint (ZMod 2) 3,
            @ite ℝ (p.1 ≤ L.1) (Classical.propDecidable _) (c q * xPoint q L) 0 := by
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      split_ifs with hp
      · exact hc L
      · simp
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    split_ifs with hp <;> ring
  have h2 :
      (∑ L : GrassmannScheme (ZMod 2) 3 2,
        @ite ℝ (p.1 ≤ L.1) (Classical.propDecidable _) 0 (f L)) =
        ∑ q : GrassmannPoint (ZMod 2) 3,
          c q * (∑ L : GrassmannScheme (ZMod 2) 3 2,
            @ite ℝ (p.1 ≤ L.1) (Classical.propDecidable _) 0 (xPoint q L)) := by
    have hstep :
        (∑ L : GrassmannScheme (ZMod 2) 3 2,
          @ite ℝ (p.1 ≤ L.1) (Classical.propDecidable _) 0 (f L)) =
        ∑ L : GrassmannScheme (ZMod 2) 3 2,
          ∑ q : GrassmannPoint (ZMod 2) 3,
            @ite ℝ (p.1 ≤ L.1) (Classical.propDecidable _) 0 (c q * xPoint q L) := by
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      split_ifs with hp
      · simp
      · exact hc L
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    split_ifs with hp <;> ring
  have hcomb :
      (1 / 6 : ℝ) * (2 * (∑ L : GrassmannScheme (ZMod 2) 3 2,
          @ite ℝ (p.1 ≤ L.1) (Classical.propDecidable _) (f L) 0) -
        (∑ L : GrassmannScheme (ZMod 2) 3 2,
          @ite ℝ (p.1 ≤ L.1) (Classical.propDecidable _) 0 (f L))) =
      ∑ q : GrassmannPoint (ZMod 2) 3, c q * j232Coeff (xPoint q) p := by
    rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) ↦ ?_
    rw [j232Coeff_def]
    ring
  rw [hcomb]
  simp

private lemma j232_dual_kernel_eval (L L' : GrassmannScheme (ZMod 2) 3 2) :
    (1 / 6 : ℝ) *
      ∑ p : GrassmannPoint (ZMod 2) 3,
        (@ite ℝ (p.1 ≤ L'.1) (Classical.propDecidable _) (2 : ℝ) (-1)) * xPoint p L =
      if L = L' then 1 else 0 := by
  let r : GrassmannPoint (ZMod 2) 3 :=
    ⟨orthSubmodule L.1, by rw [finrank_orthSubmodule, L.2]⟩
  let r' : GrassmannPoint (ZMod 2) 3 :=
    ⟨orthSubmodule L'.1, by rw [finrank_orthSubmodule, L'.2]⟩
  have hL : dualSlice r = L := Subtype.ext (orthSubmodule_orthSubmodule L.1)
  have hL' : dualSlice r' = L' := Subtype.ext (orthSubmodule_orthSubmodule L'.1)
  have hsum :
      (∑ p : GrassmannPoint (ZMod 2) 3,
        (@ite ℝ (p.1 ≤ L'.1) (Classical.propDecidable _) (2 : ℝ) (-1)) * xPoint p L) =
      2 * (∑ p : GrassmannPoint (ZMod 2) 3,
            @ite ℝ (r'.1 ≤ (dualSlice p).1) (Classical.propDecidable _)
              (xPoint r (dualSlice p)) 0) -
          (∑ p : GrassmannPoint (ZMod 2) 3,
            @ite ℝ (r'.1 ≤ (dualSlice p).1) (Classical.propDecidable _)
              0 (xPoint r (dualSlice p))) := by
    have hterm : ∀ p : GrassmannPoint (ZMod 2) 3,
        (@ite ℝ (p.1 ≤ L'.1) (Classical.propDecidable _) (2 : ℝ) (-1)) * xPoint p L =
        2 * (@ite ℝ (r'.1 ≤ (dualSlice p).1) (Classical.propDecidable _)
              (xPoint r (dualSlice p)) 0) -
          (@ite ℝ (r'.1 ≤ (dualSlice p).1) (Classical.propDecidable _)
              0 (xPoint r (dualSlice p))) := fun p ↦ by
      have hpL' : (r'.1 ≤ (dualSlice p).1) ↔ (p.1 ≤ L'.1) := by
        rw [← hL', dualSlice_submodule, dualSlice_submodule, le_orthSubmodule_comm]
      have hpL : (r.1 ≤ (dualSlice p).1) ↔ (p.1 ≤ L.1) := by
        rw [← hL, dualSlice_submodule, dualSlice_submodule, le_orthSubmodule_comm]
      by_cases h1 : p.1 ≤ L'.1
      · have h1' : r'.1 ≤ (dualSlice p).1 := hpL'.mpr h1
        simp only [h1, h1', ↓reduceIte]
        by_cases h2 : p.1 ≤ L.1
        · rw [xPoint_of_le h2, xPoint_of_le (hpL.mpr h2)]; ring
        · rw [xPoint_of_not_le h2, xPoint_of_not_le (mt hpL.mp h2)]; ring
      · have h1' : ¬ r'.1 ≤ (dualSlice p).1 := mt hpL'.mp h1
        simp only [h1, h1', ↓reduceIte]
        by_cases h2 : p.1 ≤ L.1
        · rw [xPoint_of_le h2, xPoint_of_le (hpL.mpr h2)]; ring
        · rw [xPoint_of_not_le h2, xPoint_of_not_le (mt hpL.mp h2)]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.mul_sum]
  let eDual : GrassmannPoint (ZMod 2) 3 ≃ GrassmannScheme (ZMod 2) 3 2 :=
    { toFun := dualSlice
      invFun := fun M ↦ ⟨orthSubmodule M.1, by rw [finrank_orthSubmodule, M.2]⟩
      left_inv := fun p ↦ Subtype.ext (orthSubmodule_orthSubmodule p.1)
      right_inv := fun M ↦ Subtype.ext (orthSubmodule_orthSubmodule M.1) }
  have h_inc :
      (∑ p : GrassmannPoint (ZMod 2) 3,
        @ite ℝ (r'.1 ≤ (dualSlice p).1) (Classical.propDecidable _)
          (xPoint r (dualSlice p)) 0) =
      if r' = r then 3 else 1 := by
    have hcomp :
        (∑ p : GrassmannPoint (ZMod 2) 3,
          @ite ℝ (r'.1 ≤ (eDual p).1) (Classical.propDecidable _) (xPoint r (eDual p)) 0) =
        ∑ M : GrassmannScheme (ZMod 2) 3 2,
          @ite ℝ (r'.1 ≤ M.1) (Classical.propDecidable _) (xPoint r M) 0 :=
      eDual.sum_comp (fun M : GrassmannScheme (ZMod 2) 3 2 ↦
        @ite ℝ (r'.1 ≤ M.1) (Classical.propDecidable _) (xPoint r M) 0)
    change (∑ p : GrassmannPoint (ZMod 2) 3,
      @ite ℝ (r'.1 ≤ (eDual p).1) (Classical.propDecidable _) (xPoint r (eDual p)) 0) = _
    rw [hcomp]
    exact j232_sum_inc_xPoint r' r
  have h_noninc :
      (∑ p : GrassmannPoint (ZMod 2) 3,
        @ite ℝ (r'.1 ≤ (dualSlice p).1) (Classical.propDecidable _)
          0 (xPoint r (dualSlice p))) =
      if r' = r then 0 else 2 := by
    have hcomp :
        (∑ p : GrassmannPoint (ZMod 2) 3,
          @ite ℝ (r'.1 ≤ (eDual p).1) (Classical.propDecidable _) 0 (xPoint r (eDual p))) =
        ∑ M : GrassmannScheme (ZMod 2) 3 2,
          @ite ℝ (r'.1 ≤ M.1) (Classical.propDecidable _) 0 (xPoint r M) :=
      eDual.sum_comp (fun M : GrassmannScheme (ZMod 2) 3 2 ↦
        @ite ℝ (r'.1 ≤ M.1) (Classical.propDecidable _) 0 (xPoint r M))
    change (∑ p : GrassmannPoint (ZMod 2) 3,
      @ite ℝ (r'.1 ≤ (eDual p).1) (Classical.propDecidable _) 0 (xPoint r (eDual p))) = _
    rw [hcomp]
    exact j232_sum_noninc_xPoint r' r
  rw [hsum, h_inc, h_noninc]
  have hrr : (r' = r) ↔ (L = L') := by
    constructor
    · intro h
      rw [← hL, ← hL', h]
    · intro h
      subst h
      rfl
  by_cases hLL : L = L'
  · simp [hLL, hrr.mpr]; norm_num
  · simp [hLL, hrr.not.mpr]

/-- Every function $f : J_2(3, 2) \to \mathbb{R}$ is uniquely represented as a degree-one
polynomial $f = \sum_p c_p(f) x_p$. -/
theorem j232_eq_sum (f : GrassmannScheme (ZMod 2) 3 2 → ℝ)
    (L : GrassmannScheme (ZMod 2) 3 2) :
    f L = ∑ p : GrassmannPoint (ZMod 2) 3, j232Coeff f p * xPoint p L := by
  classical
  have hexp :
      (∑ p : GrassmannPoint (ZMod 2) 3, j232Coeff f p * xPoint p L) =
      ∑ L' : GrassmannScheme (ZMod 2) 3 2,
        f L' * ((1 / 6 : ℝ) *
          ∑ p : GrassmannPoint (ZMod 2) 3,
            (@ite ℝ (p.1 ≤ L'.1) (Classical.propDecidable _) (2 : ℝ) (-1)) * xPoint p L) := by
    have hinner : ∀ p : GrassmannPoint (ZMod 2) 3,
        j232Coeff f p * xPoint p L =
        ∑ L' : GrassmannScheme (ZMod 2) 3 2,
          f L' * ((1 / 6 : ℝ) *
            ((@ite ℝ (p.1 ≤ L'.1) (Classical.propDecidable _) (2 : ℝ) (-1)) * xPoint p L)) :=
      fun p ↦ by
        rw [j232Coeff_def]
        have hdiff :
            2 * (∑ L' : GrassmannScheme (ZMod 2) 3 2,
                @ite ℝ (p.1 ≤ L'.1) (Classical.propDecidable _) (f L') 0) -
              (∑ L' : GrassmannScheme (ZMod 2) 3 2,
                @ite ℝ (p.1 ≤ L'.1) (Classical.propDecidable _) 0 (f L')) =
            ∑ L' : GrassmannScheme (ZMod 2) 3 2,
              f L' * (@ite ℝ (p.1 ≤ L'.1) (Classical.propDecidable _) (2 : ℝ) (-1)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun L' _ ↦ ?_
          split_ifs with hp <;> ring
        rw [hdiff, mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun L' _ ↦ by ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L' _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hexp]
  simp_rw [j232_dual_kernel_eval]
  simp

private lemma j232Coeff_trivial_mem {f : GrassmannScheme (ZMod 2) 3 2 → ℝ}
    (hf : IsTrivial f) (p : GrassmannPoint (ZMod 2) 3) :
    j232Coeff f p ∈ f2CPlus ∪ f2CMinus := by
  classical
  have hq3 : qBinom (2 : ℝ) 2 1 = 3 := by
    rw [qBinom_one_right]
    norm_num [Finset.sum_range_succ]
  have hsum3 : ∀ L : GrassmannScheme (ZMod 2) 3 2,
      ∑ q : GrassmannPoint (ZMod 2) 3, xPoint q L = 3 := fun L ↦ by
    have h := sum_xPoint_eq_qBinom L
    rw [ZMod.card 2, Nat.cast_ofNat, hq3] at h
    exact h
  have hcoeff_one : ∀ q : GrassmannPoint (ZMod 2) 3,
      j232Coeff (fun _ : GrassmannScheme (ZMod 2) 3 2 ↦ (1 : ℝ)) q = 1 / 3 := fun q ↦ by
    symm
    refine j232Coeff_unique (f := fun _ : GrassmannScheme (ZMod 2) 3 2 ↦ (1 : ℝ))
      (c := fun _ ↦ (1 / 3 : ℝ)) (fun L ↦ ?_) q
    rw [← Finset.mul_sum, hsum3 L]
    norm_num
  have hcoeff_one_sub : ∀ (g : GrassmannScheme (ZMod 2) 3 2 → ℝ)
      (q : GrassmannPoint (ZMod 2) 3),
      j232Coeff (fun L ↦ 1 - g L) q = 1 / 3 - j232Coeff g q := fun g q ↦ by
    symm
    refine j232Coeff_unique (f := fun L ↦ 1 - g L)
      (c := fun s ↦ 1 / 3 - j232Coeff g s) (fun L ↦ ?_) q
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, hsum3 L, ← j232_eq_sum g L]
    norm_num
  have hcoeff_one_sub_y_val : ∀ (r : GrassmannPoint (ZMod 2) 3)
      (q : GrassmannPoint (ZMod 2) 3),
      j232Coeff (fun L : GrassmannScheme (ZMod 2) 3 2 ↦ 1 - yPoint r L) q =
        @ite ℝ (AreOrthogonal q r) (Classical.propDecidable _) 0 (1 / 2) := fun r q ↦ by
    symm
    refine j232Coeff_unique
      (f := fun L : GrassmannScheme (ZMod 2) 3 2 ↦ 1 - yPoint r L)
      (c := fun s ↦ @ite ℝ (AreOrthogonal s r) (Classical.propDecidable _) 0 (1 / 2))
      (fun L ↦ ?_) q
    have hy := yPoint_eq_one_sub_inv_mul_sum_xPoint (by decide : 1 ≤ 2) r L
    rw [ZMod.card 2, Nat.cast_ofNat] at hy
    have hq1 : qBinom (2 : ℝ) (2 - 1) 1 = 1 := by
      rw [qBinom_one_right]
      norm_num
    rw [hq3, hq1] at hy
    have hlin : 1 - yPoint r L =
        (1 / 2 : ℝ) * ∑ s : GrassmannPoint (ZMod 2) 3,
          @ite ℝ (AreOrthogonal s r) (Classical.propDecidable _) 0 (xPoint s L) := by
      norm_num at hy
      linarith
    rw [hlin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : AreOrthogonal s r <;> simp [hs]
  have hcoeff_one_sub_y : ∀ (r : GrassmannPoint (ZMod 2) 3)
      (q : GrassmannPoint (ZMod 2) 3),
      j232Coeff (fun L : GrassmannScheme (ZMod 2) 3 2 ↦ 1 - yPoint r L) q ∈ f2CPlus := fun r q ↦ by
    rw [hcoeff_one_sub_y_val]
    by_cases hqr : AreOrthogonal q r <;> simp [hqr]
  have hcoeff_one_sub_x_sub_y : ∀ (p₀ r₀ : GrassmannPoint (ZMod 2) 3)
      (q : GrassmannPoint (ZMod 2) 3),
      j232Coeff (fun L : GrassmannScheme (ZMod 2) 3 2 ↦ 1 - xPoint p₀ L - yPoint r₀ L) q =
        j232Coeff (fun L : GrassmannScheme (ZMod 2) 3 2 ↦ 1 - yPoint r₀ L) q -
          j232Coeff (xPoint p₀) q := fun p₀ r₀ q ↦ by
    symm
    refine j232Coeff_unique
      (f := fun L : GrassmannScheme (ZMod 2) 3 2 ↦ 1 - xPoint p₀ L - yPoint r₀ L)
      (c := fun s ↦ j232Coeff (fun L : GrassmannScheme (ZMod 2) 3 2 ↦ 1 - yPoint r₀ L) s -
        j232Coeff (xPoint p₀) s) (fun L ↦ ?_) q
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← j232_eq_sum]
    ring
  rcases hf with rfl | rfl | ⟨p₀, rfl⟩ | ⟨p₀, rfl⟩ | ⟨r₀, rfl⟩ | ⟨r₀, rfl⟩ |
    ⟨p₀, r₀, hpr₀, rfl⟩ | ⟨p₀, r₀, hpr₀, rfl⟩
  · left
    have hc0 : j232Coeff (0 : GrassmannScheme (ZMod 2) 3 2 → ℝ) p = 0 := by
      symm
      exact j232Coeff_unique (f := (0 : GrassmannScheme (ZMod 2) 3 2 → ℝ))
        (c := fun _ ↦ 0) (fun _ ↦ by simp) p
    simp [hc0]
  · right
    rw [hcoeff_one]
    simp
  · left
    rw [j232Coeff_xPoint]
    by_cases hp : p = p₀ <;> simp [hp]
  · right
    rw [hcoeff_one_sub, j232Coeff_xPoint]
    by_cases hp : p = p₀
    · simp [hp]; norm_num
    · simp [hp]
  · right
    have hy_eq : (yPoint r₀ : GrassmannScheme (ZMod 2) 3 2 → ℝ) =
        fun L ↦ 1 - (1 - yPoint r₀ L) := by ext L; ring
    rw [hy_eq, hcoeff_one_sub, one_third_sub_mem_f2CMinus_iff]
    exact hcoeff_one_sub_y r₀ p
  · left
    exact hcoeff_one_sub_y r₀ p
  · right
    have hxy_eq : (fun L : GrassmannScheme (ZMod 2) 3 2 ↦ xPoint p₀ L + yPoint r₀ L) =
        fun L ↦ 1 - (1 - xPoint p₀ L - yPoint r₀ L) := by ext L; ring
    rw [hxy_eq, hcoeff_one_sub, one_third_sub_mem_f2CMinus_iff, hcoeff_one_sub_x_sub_y,
      j232Coeff_xPoint, hcoeff_one_sub_y_val]
    by_cases hp : p = p₀
    · subst hp
      simp [hpr₀]
      norm_num
    · simp only [hp, ↓reduceIte, sub_zero]
      by_cases hpr : AreOrthogonal p r₀ <;> simp [hpr]
  · left
    rw [hcoeff_one_sub_x_sub_y, j232Coeff_xPoint, hcoeff_one_sub_y_val]
    by_cases hp : p = p₀
    · subst hp
      simp [hpr₀]
      norm_num
    · simp only [hp, ↓reduceIte, sub_zero]
      by_cases hpr : AreOrthogonal p r₀ <;> simp [hpr]

private lemma j232Coeff_boolean_dichotomy {f : GrassmannScheme (ZMod 2) 3 2 → ℝ}
    (hf : IsBoolean f) :
    (∀ p : GrassmannPoint (ZMod 2) 3, j232Coeff f p ∈ f2CPlus ∪ f2CMinus) ∨
      (∃ (ℓ : GrassmannScheme (ZMod 2) 3 2) (r : GrassmannPoint (ZMod 2) 3),
        r.1 ≤ ℓ.1 ∧
        ((∀ p : GrassmannPoint (ZMod 2) 3,
            j232Coeff f p =
              @ite ℝ (p.1 ≤ ℓ.1) (Classical.propDecidable _)
                (if p = r then -1 / 3 else 2 / 3) (1 / 6)) ∨
         (∀ p : GrassmannPoint (ZMod 2) 3,
            j232Coeff f p =
              @ite ℝ (p.1 ≤ ℓ.1) (Classical.propDecidable _)
                (if p = r then 2 / 3 else -1 / 3) (1 / 6))) ∧
        (@Finset.filter _ (fun p : GrassmannPoint (ZMod 2) 3 ↦ j232Coeff f p = 1 / 6)
          (Classical.decPred _) Finset.univ).card = 4) := by
  classical
  let b : F2Point3 → Bool := fun w ↦ decide (f (f2Line3Equiv w) = 1)
  have hb_eval : ∀ w : F2Point3, f (f2Line3Equiv w) = if b w = true then 1 else 0 := fun w ↦ by
    rcases hf (f2Line3Equiv w) with h0 | h1
    · simp [b, h0]
    · simp [b, h1]
  have hcoeff_eq : ∀ u : F2Point3,
      j232Coeff f (f2Point3Equiv u) = (f2BoolCoeff6 b u : ℝ) / 6 := fun u ↦ by
    rw [j232Coeff_def]
    have h1 :
        (∑ L : GrassmannScheme (ZMod 2) 3 2,
          @ite ℝ ((f2Point3Equiv u).1 ≤ L.1) (Classical.propDecidable _) (f L) 0) =
          (((Finset.univ.filter
            (fun w : F2Point3 ↦ u.1 ⬝ᵥ w.1 = 0 ∧ b w = true)).card : ℕ) : ℝ) := by
      rw [← f2Line3Equiv.sum_comp, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hle : ((f2Point3Equiv u).1 ≤ (f2Line3Equiv w).1) ↔ u.1 ⬝ᵥ w.1 = 0 :=
        f2Point3Equiv_le_f2Line3Equiv_iff u w
      rw [hb_eval w]
      by_cases h1 : u.1 ⬝ᵥ w.1 = 0 <;> by_cases h2 : b w = true <;> simp [h1, h2, hle]
    have h2 :
        (∑ L : GrassmannScheme (ZMod 2) 3 2,
          @ite ℝ ((f2Point3Equiv u).1 ≤ L.1) (Classical.propDecidable _) 0 (f L)) =
          (((Finset.univ.filter
            (fun w : F2Point3 ↦ ¬ (u.1 ⬝ᵥ w.1 = 0) ∧ b w = true)).card : ℕ) : ℝ) := by
      rw [← f2Line3Equiv.sum_comp, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hle : ((f2Point3Equiv u).1 ≤ (f2Line3Equiv w).1) ↔ u.1 ⬝ᵥ w.1 = 0 :=
        f2Point3Equiv_le_f2Line3Equiv_iff u w
      rw [hb_eval w]
      by_cases h1 : u.1 ⬝ᵥ w.1 = 0 <;> by_cases h2 : b w = true <;> simp [h1, h2, hle]
    rw [h1, h2]
    unfold f2BoolCoeff6
    push_cast
    ring
  rcases f2BoolCoeff6_classification b with hC | ⟨w₀, u₀, huw, hD⟩
  · left
    intro p
    obtain ⟨u, rfl⟩ := f2Point3Equiv.surjective p
    rw [hcoeff_eq u]
    have hu := hC u
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h | h | h | h | h | h | h
    · rw [h]; right; simp; norm_num
    · rw [h]; left; simp; norm_num
    · rw [h]; right; simp
    · rw [h]; left; simp
    · rw [h]; right; simp; norm_num
    · rw [h]; left; simp; norm_num
    · rw [h]; right; simp
    · rw [h]; left; simp
  · right
    let ℓ : GrassmannScheme (ZMod 2) 3 2 := f2Line3Equiv w₀
    let r : GrassmannPoint (ZMod 2) 3 := f2Point3Equiv u₀
    have hrℓ : r.1 ≤ ℓ.1 := (f2Point3Equiv_le_f2Line3Equiv_iff u₀ w₀).mpr huw
    obtain ⟨hcnt1, hcnt2⟩ := f2BoolCoeff6_non_trivial_one_count w₀ u₀ huw
    refine ⟨ℓ, r, hrℓ, ?_, ?_⟩
    · rcases hD with hD1 | hD2
      · left
        intro p
        obtain ⟨u, rfl⟩ := f2Point3Equiv.surjective p
        rw [hcoeff_eq u, hD1 u]
        have hle : ((f2Point3Equiv u).1 ≤ ℓ.1) ↔ u.1 ⬝ᵥ w₀.1 = 0 :=
          f2Point3Equiv_le_f2Line3Equiv_iff u w₀
        have heq : (f2Point3Equiv u = r) ↔ u = u₀ := f2Point3Equiv.injective.eq_iff
        simp only [hle, heq]
        split_ifs with h1 h2 <;> norm_num
      · right
        intro p
        obtain ⟨u, rfl⟩ := f2Point3Equiv.surjective p
        rw [hcoeff_eq u, hD2 u]
        have hle : ((f2Point3Equiv u).1 ≤ ℓ.1) ↔ u.1 ⬝ᵥ w₀.1 = 0 :=
          f2Point3Equiv_le_f2Line3Equiv_iff u w₀
        have heq : (f2Point3Equiv u = r) ↔ u = u₀ := f2Point3Equiv.injective.eq_iff
        simp only [hle, heq]
        split_ifs with h1 h2 <;> norm_num
    · have hbij :
          (Finset.univ.filter (fun p : GrassmannPoint (ZMod 2) 3 ↦ j232Coeff f p = 1 / 6)).card =
          (Finset.univ.filter (fun u : F2Point3 ↦ f2BoolCoeff6 b u = 1)).card := by
        symm
        refine Finset.card_bij (fun u _ ↦ f2Point3Equiv u) ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          rw [hcoeff_eq u, hu]
          norm_num
        · intro u₁ _ u₂ _ h
          exact f2Point3Equiv.injective h
        · intro p hp
          obtain ⟨u, rfl⟩ := f2Point3Equiv.surjective p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          refine ⟨u, ?_, rfl⟩
          rw [hcoeff_eq u] at hp
          apply Int.cast_injective (α := ℝ)
          push_cast
          linarith
      rw [hbij]
      rcases hD with hD1 | hD2
      · have hfilt :
            Finset.univ.filter (fun u : F2Point3 ↦ f2BoolCoeff6 b u = 1) =
            Finset.univ.filter (fun u : F2Point3 ↦
              (if u.1 ⬝ᵥ w₀.1 = 0 then (if u = u₀ then (-2 : ℤ) else 4) else 1) = 1) := by
          ext u
          simp [hD1 u]
        rw [hfilt, hcnt1]
      · have hfilt :
            Finset.univ.filter (fun u : F2Point3 ↦ f2BoolCoeff6 b u = 1) =
            Finset.univ.filter (fun u : F2Point3 ↦
              (if u.1 ⬝ᵥ w₀.1 = 0 then (if u = u₀ then (4 : ℤ) else -2) else 1) = 1) := by
          ext u
          simp [hD2 u]
        rw [hfilt, hcnt2]

private lemma j232_isTrivial_of_coeff_mem_f2C {f : GrassmannScheme (ZMod 2) 3 2 → ℝ}
    (hf : IsBoolean f) {c : GrassmannPoint (ZMod 2) 3 → ℝ}
    (hc_eq : ∀ L, f L = ∑ p, c p * xPoint p L)
    (hc_mem : ∀ p, c p ∈ f2CPlus ∪ f2CMinus) :
    IsTrivial f := by
  classical
  have hline : ∀ L : GrassmannScheme (ZMod 2) 3 2,
      (∀ p ∈ linePoints L, c p ∈ f2CPlus) ∨ (∀ p ∈ linePoints L, c p ∈ f2CMinus) := by
    intro L
    have hcard : (linePoints L).card = 3 := by
      rw [card_linePoints L, ZMod.card 2]
    obtain ⟨p₁, p₂, p₃, h12, h13, h23, hset⟩ := Finset.card_eq_three.mp hcard
    have hsum : c p₁ + c p₂ + c p₃ = 0 ∨ c p₁ + c p₂ + c p₃ = 1 := by
      have hfL : f L = c p₁ + c p₂ + c p₃ := by
        rw [hc_eq L]
        have hfilt : (∑ p : GrassmannPoint (ZMod 2) 3, c p * xPoint p L) =
            ∑ p ∈ linePoints L, c p := by
          have h1 : (∑ p : GrassmannPoint (ZMod 2) 3, c p * xPoint p L) =
              ∑ p : GrassmannPoint (ZMod 2) 3, if p ∈ linePoints L then c p else 0 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases hp : p.1 ≤ L.1 <;> simp [hp]
          rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hfilt, hset, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · ring
        · simp [h23]
        · simp [h12, h13]
      rcases hf L with h0 | h1
      · left; linarith
      · right; linarith
    rcases three_f2C_sum_zero_or_one (hc_mem p₁) (hc_mem p₂) (hc_mem p₃) hsum with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left
      intro p hp
      rw [hset] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    · right
      intro p hp
      rw [hset] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
  have hpair : ∀ p q : GrassmannPoint (ZMod 2) 3,
      (c p ∈ f2CPlus ∧ c q ∈ f2CPlus) ∨ (c p ∈ f2CMinus ∧ c q ∈ f2CMinus) := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      rcases hc_mem p with hP | hM
      · exact Or.inl ⟨hP, hP⟩
      · exact Or.inr ⟨hM, hM⟩
    · have hinf : p.1 ⊓ q.1 = ⊥ := by
        by_contra hbot
        have hne0 : Module.finrank (ZMod 2) ↥(p.1 ⊓ q.1) ≠ 0 :=
          fun h0 ↦ hbot (Submodule.finrank_eq_zero.mp h0)
        have hle1 : Module.finrank (ZMod 2) ↥(p.1 ⊓ q.1) ≤ 1 :=
          (Submodule.finrank_mono inf_le_left).trans_eq p.2
        have heq1 : Module.finrank (ZMod 2) ↥(p.1 ⊓ q.1) = 1 := by omega
        have h1 : p.1 ⊓ q.1 = p.1 :=
          Submodule.eq_of_le_of_finrank_eq inf_le_left (heq1.trans p.2.symm)
        have h2 : p.1 ⊓ q.1 = q.1 :=
          Submodule.eq_of_le_of_finrank_eq inf_le_right (heq1.trans q.2.symm)
        exact hpq (Subtype.ext (h1.symm.trans h2))
      have hdim : Module.finrank (ZMod 2) ↥(p.1 ⊔ q.1) = 2 := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq p.1 q.1
        rw [p.2, q.2, hinf, finrank_bot] at h
        omega
      let L : GrassmannScheme (ZMod 2) 3 2 := ⟨p.1 ⊔ q.1, hdim⟩
      have hpL : p ∈ linePoints L := by rw [mem_linePoints_iff]; exact le_sup_left
      have hqL : q ∈ linePoints L := by rw [mem_linePoints_iff]; exact le_sup_right
      rcases hline L with hP | hM
      · exact Or.inl ⟨hP p hpL, hP q hqL⟩
      · exact Or.inr ⟨hM p hpL, hM q hqL⟩
  let p₀ : GrassmannPoint (ZMod 2) 3 :=
    spanPoint (ZMod 2) (fun _ : Fin 3 ↦ (1 : ZMod 2))
      (fun h ↦ by have := congrFun h 0; simp at this)
  have hall : (∀ p, c p ∈ f2CPlus) ∨ (∀ p, c p ∈ f2CMinus) := by
    rcases hc_mem p₀ with hP0 | hM0
    · left
      intro p
      rcases hpair p₀ p with ⟨_, hP⟩ | ⟨hM, _⟩
      · exact hP
      · exact absurd hM (Set.disjoint_left.mp disjoint_f2CPlus_f2CMinus hP0)
    · right
      intro p
      rcases hpair p₀ p with ⟨hP, _⟩ | ⟨_, hM⟩
      · exact absurd hP (Set.disjoint_left.mp disjoint_f2CPlus_f2CMinus.symm hM0)
      · exact hM
  rcases hall with hallP | hallM
  · exact isTrivial_of_coeff_mem_four_values' (by decide : 3 ≤ 3) hf hc_eq
      (fun p ↦ (mem_f2CPlus_iff_isStep1Coeff (c p)).mp (hallP p))
  · let g : GrassmannScheme (ZMod 2) 3 2 → ℝ := fun L ↦ 1 - f L
    have hg_deg : ∀ L : GrassmannScheme (ZMod 2) 3 2,
        g L = ∑ p : GrassmannPoint (ZMod 2) 3, ((1 / 3 : ℝ) - c p) * xPoint p L := fun L ↦ by
      have hsum3 := sum_xPoint_eq_qBinom L
      rw [ZMod.card 2, Nat.cast_ofNat] at hsum3
      have hq3 : qBinom (2 : ℝ) 2 1 = 3 := by
        rw [qBinom_one_right]
        norm_num [Finset.sum_range_succ]
      rw [hq3] at hsum3
      dsimp [g]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, hsum3, ← hc_eq L]
      ring
    have hg_triv : IsTrivial g :=
      isTrivial_of_coeff_mem_four_values' (by decide : 3 ≤ 3) hf.one_sub hg_deg
        (fun p ↦ (mem_f2CPlus_iff_isStep1Coeff _).mp
          ((one_third_sub_mem_f2CPlus_iff (c p)).mpr (hallM p)))
    have hf_eq : f = fun L ↦ 1 - g L := by
      ext L
      dsimp [g]
      ring
    rw [hf_eq]
    exact hg_triv.one_sub

/-- Complete classification of Boolean functions on $J_2(3, 2)$:
1. Every degree-one expansion $f = \sum_p c_p x_p$ has $c_p = c_p(f)$.
2. If $f$ is trivial, then $c_p \in C_+ \cup C_-$ for all $p$.
3. If $f$ is non-trivial, then there exist a line $\ell$ and a point $r \in \ell$ such that
   either $f = \frac{2}{3} \sum_{s \in \ell \setminus \{r\}} x_s - \frac{1}{3} x_r +
   \frac{1}{6} \sum_{t \notin \ell} x_t$ or $f = -\frac{1}{3} \sum_{s \in \ell \setminus \{r\}} x_s
   + \frac{2}{3} x_r + \frac{1}{6} \sum_{t \notin \ell} x_t$. -/
theorem j232_classification {f : GrassmannScheme (ZMod 2) 3 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint (ZMod 2) 3 → ℝ}
    (hc : ∀ L, f L = ∑ p : GrassmannPoint (ZMod 2) 3, c p * xPoint p L) :
    (∀ p, c p = j232Coeff f p) ∧
    (IsTrivial f → ∀ p, c p ∈ f2CPlus ∪ f2CMinus) ∧
    (¬ IsTrivial f →
      ∃ (ℓ : GrassmannScheme (ZMod 2) 3 2) (r : GrassmannPoint (ZMod 2) 3),
        r.1 ≤ ℓ.1 ∧
        ((∀ L, f L =
            (2 / 3 : ℝ) * (∑ s ∈ (linePoints ℓ).erase r, xPoint s L) -
            (1 / 3 : ℝ) * xPoint r L +
            (1 / 6 : ℝ) *
              (∑ t ∈ @Finset.filter _ (fun t : GrassmannPoint (ZMod 2) 3 ↦ ¬ t.1 ≤ ℓ.1)
                (Classical.decPred _) Finset.univ, xPoint t L)) ∨
         (∀ L, f L =
            -(1 / 3 : ℝ) * (∑ s ∈ (linePoints ℓ).erase r, xPoint s L) +
            (2 / 3 : ℝ) * xPoint r L +
            (1 / 6 : ℝ) *
              (∑ t ∈ @Finset.filter _ (fun t : GrassmannPoint (ZMod 2) 3 ↦ ¬ t.1 ≤ ℓ.1)
                (Classical.decPred _) Finset.univ, xPoint t L)))) := by
  classical
  have hc_uniq : ∀ p, c p = j232Coeff f p := fun p ↦ j232Coeff_unique hc p
  refine ⟨hc_uniq, ?_, ?_⟩
  · intro htriv p
    rw [hc_uniq p]
    exact j232Coeff_trivial_mem htriv p
  · intro hnot_triv
    rcases j232Coeff_boolean_dichotomy hf with hC | ⟨ℓ, r, hrℓ, hD, _⟩
    · exfalso
      apply hnot_triv
      exact j232_isTrivial_of_coeff_mem_f2C hf (fun L ↦ j232_eq_sum f L) hC
    · refine ⟨ℓ, r, hrℓ, ?_⟩
      have hr_mem : r ∈ linePoints ℓ := (mem_linePoints_iff).mpr hrℓ
      have hsplit_sum : ∀ (a b d : ℝ) (L : GrassmannScheme (ZMod 2) 3 2),
          (∑ p : GrassmannPoint (ZMod 2) 3,
            (if p.1 ≤ ℓ.1 then (if p = r then b else a) else d) * xPoint p L) =
          a * (∑ s ∈ (linePoints ℓ).erase r, xPoint s L) +
          b * xPoint r L +
          d * (∑ t ∈ @Finset.filter _ (fun t : GrassmannPoint (ZMod 2) 3 ↦ ¬ t.1 ≤ ℓ.1)
            (Classical.decPred _) Finset.univ, xPoint t L) := fun a b d L ↦ by
        rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset (GrassmannPoint (ZMod 2) 3))
          (fun p : GrassmannPoint (ZMod 2) 3 ↦ p.1 ≤ ℓ.1)]
        have h_in :
            (∑ p ∈ Finset.univ.filter (fun p : GrassmannPoint (ZMod 2) 3 ↦ p.1 ≤ ℓ.1),
              (if p.1 ≤ ℓ.1 then (if p = r then b else a) else d) * xPoint p L) =
            a * (∑ s ∈ (linePoints ℓ).erase r, xPoint s L) + b * xPoint r L := by
          have hfilt : Finset.univ.filter (fun p : GrassmannPoint (ZMod 2) 3 ↦ p.1 ≤ ℓ.1) =
              linePoints ℓ := by
            ext p
            simp
          rw [hfilt, ← Finset.add_sum_erase (linePoints ℓ) _ hr_mem, Finset.mul_sum]
          have herase :
              (∑ s ∈ (linePoints ℓ).erase r,
                (if s.1 ≤ ℓ.1 then (if s = r then b else a) else d) * xPoint s L) =
              ∑ s ∈ (linePoints ℓ).erase r, a * xPoint s L := by
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            obtain ⟨hsr, hsℓ⟩ := Finset.mem_erase.mp hs
            rw [mem_linePoints_iff] at hsℓ
            simp [hsℓ, hsr]
          rw [herase]
          simp [hrℓ]
          ring
        have h_out :
            (∑ p ∈ Finset.univ.filter (fun p : GrassmannPoint (ZMod 2) 3 ↦ ¬ p.1 ≤ ℓ.1),
              (if p.1 ≤ ℓ.1 then (if p = r then b else a) else d) * xPoint p L) =
            d * (∑ t ∈ @Finset.filter _ (fun t : GrassmannPoint (ZMod 2) 3 ↦ ¬ t.1 ≤ ℓ.1)
              (Classical.decPred _) Finset.univ, xPoint t L) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr (by ext p; simp) fun t ht ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          simp [ht]
        rw [h_in, h_out]
      rcases hD with hD1 | hD2
      · left
        intro L
        rw [j232_eq_sum f L]
        simp_rw [hD1]
        rw [hsplit_sum (2 / 3) (-1 / 3) (1 / 6) L]
        ring
      · right
        intro L
        rw [j232_eq_sum f L]
        simp_rw [hD2]
        rw [hsplit_sum (-1 / 3) (2 / 3) (1 / 6) L]
        ring

/-- Type C vs. Type D dichotomy on $J_2(3, 2)$: for every Boolean degree-one
function $f = \sum_p c_p x_p$ on $J_2(3, 2)$, either all coefficients lie in $C_+ \cup C_-$
(Type C), or all coefficients lie in $D = \{-1/3, 1/6, 2/3\}$ with exactly $4$ points having
coefficient $1/6$ (Type D). -/
theorem j232_plane_dichotomy {f : GrassmannScheme (ZMod 2) 3 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint (ZMod 2) 3 → ℝ}
    (hc : ∀ L, f L = ∑ p : GrassmannPoint (ZMod 2) 3, c p * xPoint p L) :
    (∀ p, c p ∈ f2CPlus ∪ f2CMinus) ∨
      ((∀ p, c p ∈ f2D) ∧
        (@Finset.filter _ (fun p : GrassmannPoint (ZMod 2) 3 ↦ c p = 1 / 6)
          (Classical.decPred _) Finset.univ).card = 4) := by
  classical
  have hc_uniq : ∀ p, c p = j232Coeff f p := fun p ↦ j232Coeff_unique hc p
  rcases j232Coeff_boolean_dichotomy hf with hC | ⟨ℓ, r, _, hD, hcard⟩
  · left
    intro p
    rw [hc_uniq p]
    exact hC p
  · right
    refine ⟨?_, ?_⟩
    · intro p
      rw [hc_uniq p]
      rcases hD with hD1 | hD2
      · rw [hD1 p]
        by_cases h1 : p.1 ≤ ℓ.1
        · simp only [h1, ↓reduceIte]
          by_cases h2 : p = r <;> simp [h2]
        · simp only [h1, ↓reduceIte, mem_f2D_iff, true_or, or_true]
      · rw [hD2 p]
        by_cases h1 : p.1 ≤ ℓ.1
        · simp only [h1, ↓reduceIte]
          by_cases h2 : p = r <;> simp [h2]
        · simp only [h1, ↓reduceIte, mem_f2D_iff, true_or, or_true]
    · have hfilt :
          @Finset.filter _ (fun p : GrassmannPoint (ZMod 2) 3 ↦ c p = 1 / 6)
            (Classical.decPred _) Finset.univ =
          @Finset.filter _ (fun p : GrassmannPoint (ZMod 2) 3 ↦ j232Coeff f p = 1 / 6)
            (Classical.decPred _) Finset.univ := by
        ext p
        simp [hc_uniq p]
      rw [hfilt, hcard]

end J232Classification

section MainF2Theorem

private lemma plane_restriction_dichotomy
    {f : GrassmannScheme (ZMod 2) 4 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint (ZMod 2) 4 → ℝ}
    (hc : ∀ L, f L = ∑ p : GrassmannPoint (ZMod 2) 4, c p * xPoint p L)
    (A : GrassmannScheme (ZMod 2) 4 3) :
    (∀ p : GrassmannPoint (ZMod 2) 4, p.1 ≤ A.1 → c p ∈ f2CPlus ∪ f2CMinus) ∨
      ((∀ p : GrassmannPoint (ZMod 2) 4, p.1 ≤ A.1 → c p ∈ f2D) ∧
        (@Finset.filter _ (fun p : GrassmannPoint (ZMod 2) 4 ↦ p.1 ≤ A.1 ∧ c p = 1 / 6)
          (Classical.decPred _) Finset.univ).card = 4) := by
  classical
  have hdimA : Module.finrank (ZMod 2) A.1 = Module.finrank (ZMod 2) (Fin 3 → ZMod 2) := by
    rw [A.2, Module.finrank_fin_fun]
  let e : A.1 ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) := LinearEquiv.ofFinrankEq A.1 (Fin 3 → ZMod 2) hdimA
  let fA : GrassmannScheme (ZMod 2) 3 2 → ℝ :=
    fun U ↦ restrictToSubspace A.1 f ((subspaceSliceEquiv e 2).symm U)
  let cA : GrassmannPoint (ZMod 2) 3 → ℝ :=
    fun q ↦ c (embedSlice ((subspaceSliceEquiv e 1).symm q))
  have hfA : IsBoolean fA := isBoolean_restrictToSubspace e hf
  have hcA : ∀ U, fA U = ∑ q : GrassmannPoint (ZMod 2) 3, cA q * xPoint q U :=
    fun U ↦ restrictToSubspace_eq_sum e hc U
  let φ : GrassmannPoint (ZMod 2) 3 → GrassmannPoint (ZMod 2) 4 :=
    fun q ↦ embedSlice ((subspaceSliceEquiv e 1).symm q)
  have hφ_inj : Function.Injective φ :=
    (embedSlice_injective A.1).comp (subspaceSliceEquiv e 1).symm.injective
  have hφ_mem : ∀ q : GrassmannPoint (ZMod 2) 3, (φ q).1 ≤ A.1 :=
    fun _ ↦ embedSlice_le_subspace _
  have hφ_surj : ∀ p : GrassmannPoint (ZMod 2) 4, p.1 ≤ A.1 →
      ∃ q : GrassmannPoint (ZMod 2) 3, φ q = p := by
    intro p hpA
    let pA : SubspaceGrassmann (ZMod 2) A.1 1 :=
      ⟨p.1.comap A.1.subtype, (Submodule.comapSubtypeEquivOfLe hpA).finrank_eq.trans p.2⟩
    refine ⟨subspaceSliceEquiv e 1 pA, ?_⟩
    change embedSlice ((subspaceSliceEquiv e 1).symm (subspaceSliceEquiv e 1 pA)) = p
    rw [(subspaceSliceEquiv e 1).symm_apply_apply pA]
    apply Subtype.ext
    rw [embedSlice_submodule]
    exact (Submodule.map_comap_subtype A.1 p.1).trans (inf_eq_right.mpr hpA)
  rcases j232_plane_dichotomy hfA hcA with hC | ⟨hD, hcard⟩
  · left
    intro p hpA
    obtain ⟨q, rfl⟩ := hφ_surj p hpA
    exact hC q
  · right
    refine ⟨?_, ?_⟩
    · intro p hpA
      obtain ⟨q, rfl⟩ := hφ_surj p hpA
      exact hD q
    · have hbij :
          (@Finset.filter _ (fun p : GrassmannPoint (ZMod 2) 4 ↦ p.1 ≤ A.1 ∧ c p = 1 / 6)
            (Classical.decPred _) Finset.univ).card =
          (@Finset.filter _ (fun q : GrassmannPoint (ZMod 2) 3 ↦ cA q = 1 / 6)
            (Classical.decPred _) Finset.univ).card := by
        rw [Finset.filter_congr_decidable, Finset.filter_congr_decidable]
        refine Finset.card_bij' (fun p hp ↦ Classical.choose (hφ_surj p (by
            exact (Finset.mem_filter.mp hp).2.1)))
          (fun q _ ↦ φ q) ?_ ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨_, hpA, hcp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp [cA]
          change c (φ (Classical.choose (hφ_surj p hpA))) = 1 / 6
          rw [Classical.choose_spec (hφ_surj p hpA)]
          exact hcp
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact ⟨hφ_mem q, hq⟩
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨_, hpA, _⟩
          exact Classical.choose_spec (hφ_surj p hpA)
        · intro q _
          apply hφ_inj
          exact Classical.choose_spec (hφ_surj (φ q) (hφ_mem q))
      rw [hbij, hcard]

private lemma planes_intersect_in_point (A₁ A₂ : GrassmannScheme (ZMod 2) 4 3) :
    ∃ p : GrassmannPoint (ZMod 2) 4, p.1 ≤ A₁.1 ∧ p.1 ≤ A₂.1 := by
  have hsup_le : Module.finrank (ZMod 2) ↥(A₁.1 ⊔ A₂.1) ≤ 4 :=
    (Submodule.finrank_mono (le_top : A₁.1 ⊔ A₂.1 ≤ ⊤)).trans_eq
      (by rw [finrank_top, Module.finrank_fin_fun])
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A₁.1 A₂.1
  rw [A₁.2, A₂.2] at hgrass
  have hinf_ge : 1 ≤ Module.finrank (ZMod 2) ↥(A₁.1 ⊓ A₂.1) := by omega
  obtain ⟨W, hW_le, hW_dim⟩ := Submodule.exists_le_and_finrank_eq (A₁.1 ⊓ A₂.1) hinf_ge
  exact ⟨⟨W, hW_dim⟩, hW_le.trans inf_le_left, hW_le.trans inf_le_right⟩

private lemma card_planes_containing_point (p : GrassmannPoint (ZMod 2) 4) :
    (@Finset.filter _ (fun A : GrassmannScheme (ZMod 2) 4 3 ↦ p.1 ≤ A.1)
      (Classical.decPred _) Finset.univ).card = 7 := by
  classical
  have hbij :
      (@Finset.filter _ (fun A : GrassmannScheme (ZMod 2) 4 3 ↦ p.1 ≤ A.1)
        (Classical.decPred _) Finset.univ).card =
      (Finset.univ.filter (fun B : Submodule (ZMod 2) (Fin 4 → ZMod 2) ↦
        p.1 ≤ B ∧ B ≤ ⊤ ∧ Module.finrank (ZMod 2) B = Module.finrank (ZMod 2) p.1 + 2)).card := by
    refine Finset.card_bij (fun A _ ↦ A.1) ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      exact ⟨hA, le_top, by rw [A.2, p.2]⟩
    · intro A₁ _ A₂ _ h
      exact Subtype.ext h
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      have hdimB : Module.finrank (ZMod 2) B = 3 := by rw [hB.2.2, p.2]
      refine ⟨⟨B, hdimB⟩, ?_, rfl⟩
      simp [hB.1]
  rw [hbij, Submodule.card_le_and_le_and_finrank_eq
    (u := p.1) (a := (⊤ : Submodule (ZMod 2) (Fin 4 → ZMod 2))) le_top 2]
  rw [finrank_top, Module.finrank_fin_fun, p.2, ZMod.card 2]
  decide

private lemma all_planes_typeC
    {f : GrassmannScheme (ZMod 2) 4 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint (ZMod 2) 4 → ℝ}
    (hc : ∀ L, f L = ∑ p : GrassmannPoint (ZMod 2) 4, c p * xPoint p L) :
    ∀ (A : GrassmannScheme (ZMod 2) 4 3) (p : GrassmannPoint (ZMod 2) 4),
      p.1 ≤ A.1 → c p ∈ f2CPlus ∪ f2CMinus := by
  classical
  have hsame :
      (∀ A : GrassmannScheme (ZMod 2) 4 3,
        ∀ p : GrassmannPoint (ZMod 2) 4, p.1 ≤ A.1 → c p ∈ f2CPlus ∪ f2CMinus) ∨
      (∀ A : GrassmannScheme (ZMod 2) 4 3,
        (∀ p : GrassmannPoint (ZMod 2) 4, p.1 ≤ A.1 → c p ∈ f2D) ∧
          (@Finset.filter _ (fun p : GrassmannPoint (ZMod 2) 4 ↦ p.1 ≤ A.1 ∧ c p = 1 / 6)
            (Classical.decPred _) Finset.univ).card = 4) := by
    by_cases hexD : ∃ A₀ : GrassmannScheme (ZMod 2) 4 3,
        ¬ (∀ p : GrassmannPoint (ZMod 2) 4, p.1 ≤ A₀.1 → c p ∈ f2CPlus ∪ f2CMinus)
    · obtain ⟨A₀, hA₀_notC⟩ := hexD
      have hA₀_D := (plane_restriction_dichotomy hf hc A₀).resolve_left hA₀_notC
      right
      intro A
      rcases plane_restriction_dichotomy hf hc A with hAC | hAD
      · exfalso
        obtain ⟨p, hpA, hpA₀⟩ := planes_intersect_in_point A A₀
        exact Set.disjoint_left.mp disjoint_f2CPlus_union_f2CMinus_f2D (hAC p hpA) (hA₀_D.1 p hpA₀)
      · exact hAD
    · push Not at hexD
      left
      exact hexD
  rcases hsame with hallC | hallD
  · exact hallC
  · exfalso
    let S : Finset (GrassmannPoint (ZMod 2) 4 × GrassmannScheme (ZMod 2) 4 3) :=
      (Finset.univ ×ˢ Finset.univ).filter (fun pair ↦ pair.1.1 ≤ pair.2.1 ∧ c pair.1 = 1 / 6)
    have hsum_planes : S.card = 60 := by
      have h1 : S.card =
          ∑ A : GrassmannScheme (ZMod 2) 4 3,
            (Finset.univ.filter
              (fun p : GrassmannPoint (ZMod 2) 4 ↦ p.1 ≤ A.1 ∧ c p = 1 / 6)).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        rw [Finset.card_filter]
      have h2 : ∀ A : GrassmannScheme (ZMod 2) 4 3,
          (Finset.univ.filter
            (fun p : GrassmannPoint (ZMod 2) 4 ↦ p.1 ≤ A.1 ∧ c p = 1 / 6)).card = 4 :=
        fun A ↦ by convert (hallD A).2
      simp_rw [h2] at h1
      rw [h1, Finset.sum_const, Finset.card_univ, Grassmann.card_slice,
        Module.finrank_fin_fun, Nat.card_eq_fintype_card, ZMod.card 2,
        show qBinom 2 4 3 = 15 by decide, nsmul_eq_mul, Nat.cast_id]
      decide
    have hsum_points : S.card =
        (Finset.univ.filter (fun p : GrassmannPoint (ZMod 2) 4 ↦ c p = 1 / 6)).card * 7 := by
      have h1 : S.card =
          ∑ p ∈ Finset.univ.filter (fun p : GrassmannPoint (ZMod 2) 4 ↦ c p = 1 / 6),
            (Finset.univ.filter (fun A : GrassmannScheme (ZMod 2) 4 3 ↦ p.1 ≤ A.1)).card := by
        rw [Finset.card_filter, Finset.sum_product, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hcp : c p = 1 / 6
        · simp only [hcp, and_true, ↓reduceIte, Finset.card_filter]
        · simp only [hcp, and_false, ↓reduceIte, Finset.sum_const_zero]
      have h2 : ∀ p : GrassmannPoint (ZMod 2) 4,
          (Finset.univ.filter (fun A : GrassmannScheme (ZMod 2) 4 3 ↦ p.1 ≤ A.1)).card = 7 :=
        fun p ↦ by
          rw [Finset.filter_congr_decidable]
          exact card_planes_containing_point p
      simp_rw [h2] at h1
      rw [h1, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    omega

/-- Proposition 5.1 (`exposition.tex:494-496`) of `arXiv:2606.23465v2`: the Grassmann scheme
$J_2(4, 2)$ is degree-one trivial (`IsDegreeOneTrivial`). -/
theorem isDegreeOneTrivial_zmod2_four_two : IsDegreeOneTrivial (ZMod 2) 4 2 := by
  classical
  intro f hf hf_deg
  obtain ⟨c, hc⟩ := hf_deg
  have hallC_planes := all_planes_typeC hf hc
  have hc_mem : ∀ p : GrassmannPoint (ZMod 2) 4, c p ∈ f2CPlus ∪ f2CMinus := by
    intro p
    have hdim_tot : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4 := Module.finrank_fin_fun (ZMod 2)
    obtain ⟨A, hdimA, hinfA⟩ := Submodule.exists_finrank_eq_add_and_inf_eq p.1 p.1 le_rfl (d := 2)
      (by rw [hdim_tot, p.2]; decide)
    have hpA : p.1 ≤ A := hinfA ▸ inf_le_left
    have hA_fin : Module.finrank (ZMod 2) A = 3 := by rw [hdimA, p.2]
    exact hallC_planes ⟨A, hA_fin⟩ p hpA
  have hline : ∀ L : GrassmannScheme (ZMod 2) 4 2,
      (∀ p ∈ linePoints L, c p ∈ f2CPlus) ∨ (∀ p ∈ linePoints L, c p ∈ f2CMinus) := by
    intro L
    have hcard : (linePoints L).card = 3 := by
      rw [card_linePoints L, ZMod.card 2]
    obtain ⟨p₁, p₂, p₃, h12, h13, h23, hset⟩ := Finset.card_eq_three.mp hcard
    have hsum : c p₁ + c p₂ + c p₃ = 0 ∨ c p₁ + c p₂ + c p₃ = 1 := by
      have hfL : f L = c p₁ + c p₂ + c p₃ := by
        rw [hc L]
        have hfilt : (∑ p : GrassmannPoint (ZMod 2) 4, c p * xPoint p L) =
            ∑ p ∈ linePoints L, c p := by
          have h1 : (∑ p : GrassmannPoint (ZMod 2) 4, c p * xPoint p L) =
              ∑ p : GrassmannPoint (ZMod 2) 4, if p ∈ linePoints L then c p else 0 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases hp : p.1 ≤ L.1 <;> simp [hp]
          rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hfilt, hset, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · ring
        · simp [h23]
        · simp [h12, h13]
      rcases hf L with h0 | h1
      · left; linarith
      · right; linarith
    rcases three_f2C_sum_zero_or_one (hc_mem p₁) (hc_mem p₂) (hc_mem p₃) hsum with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left
      intro p hp
      rw [hset] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    · right
      intro p hp
      rw [hset] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
  have hpair : ∀ p q : GrassmannPoint (ZMod 2) 4,
      (c p ∈ f2CPlus ∧ c q ∈ f2CPlus) ∨ (c p ∈ f2CMinus ∧ c q ∈ f2CMinus) := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      rcases hc_mem p with hP | hM
      · exact Or.inl ⟨hP, hP⟩
      · exact Or.inr ⟨hM, hM⟩
    · have hinf : p.1 ⊓ q.1 = ⊥ := by
        by_contra hbot
        have hne0 : Module.finrank (ZMod 2) ↥(p.1 ⊓ q.1) ≠ 0 :=
          fun h0 ↦ hbot (Submodule.finrank_eq_zero.mp h0)
        have hle1 : Module.finrank (ZMod 2) ↥(p.1 ⊓ q.1) ≤ 1 :=
          (Submodule.finrank_mono inf_le_left).trans_eq p.2
        have heq1 : Module.finrank (ZMod 2) ↥(p.1 ⊓ q.1) = 1 := by omega
        have h1 : p.1 ⊓ q.1 = p.1 :=
          Submodule.eq_of_le_of_finrank_eq inf_le_left (heq1.trans p.2.symm)
        have h2 : p.1 ⊓ q.1 = q.1 :=
          Submodule.eq_of_le_of_finrank_eq inf_le_right (heq1.trans q.2.symm)
        exact hpq (Subtype.ext (h1.symm.trans h2))
      have hdim : Module.finrank (ZMod 2) ↥(p.1 ⊔ q.1) = 2 := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq p.1 q.1
        rw [p.2, q.2, hinf, finrank_bot] at h
        omega
      let L : GrassmannScheme (ZMod 2) 4 2 := ⟨p.1 ⊔ q.1, hdim⟩
      have hpL : p ∈ linePoints L := by rw [mem_linePoints_iff]; exact le_sup_left
      have hqL : q ∈ linePoints L := by rw [mem_linePoints_iff]; exact le_sup_right
      rcases hline L with hP | hM
      · exact Or.inl ⟨hP p hpL, hP q hqL⟩
      · exact Or.inr ⟨hM p hpL, hM q hqL⟩
  let p₀ : GrassmannPoint (ZMod 2) 4 :=
    spanPoint (ZMod 2) (fun _ : Fin 4 ↦ (1 : ZMod 2))
      (fun h ↦ by have := congrFun h 0; simp at this)
  have hall : (∀ p, c p ∈ f2CPlus) ∨ (∀ p, c p ∈ f2CMinus) := by
    rcases hc_mem p₀ with hP0 | hM0
    · left
      intro p
      rcases hpair p₀ p with ⟨_, hP⟩ | ⟨hM, _⟩
      · exact hP
      · exact absurd hM (Set.disjoint_left.mp disjoint_f2CPlus_f2CMinus hP0)
    · right
      intro p
      rcases hpair p₀ p with ⟨hP, _⟩ | ⟨_, hM⟩
      · exact absurd hP (Set.disjoint_left.mp disjoint_f2CPlus_f2CMinus.symm hM0)
      · exact hM
  rcases hall with hallP | hallM
  · exact isTrivial_of_coeff_mem_four_values' (by decide : 3 ≤ 4) hf hc
      (fun p ↦ (mem_f2CPlus_iff_isStep1Coeff (c p)).mp (hallP p))
  · let g : GrassmannScheme (ZMod 2) 4 2 → ℝ := fun L ↦ 1 - f L
    have hg_deg : ∀ L : GrassmannScheme (ZMod 2) 4 2,
        g L = ∑ p : GrassmannPoint (ZMod 2) 4, ((1 / 3 : ℝ) - c p) * xPoint p L := fun L ↦ by
      have hsum3 := sum_xPoint_eq_qBinom L
      rw [ZMod.card 2, Nat.cast_ofNat] at hsum3
      have hq3 : qBinom (2 : ℝ) 2 1 = 3 := by
        rw [qBinom_one_right]
        norm_num [Finset.sum_range_succ]
      rw [hq3] at hsum3
      dsimp [g]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, hsum3, ← hc L]
      ring
    have hg_triv : IsTrivial g :=
      isTrivial_of_coeff_mem_four_values' (by decide : 3 ≤ 4) hf.one_sub hg_deg
        (fun p ↦ (mem_f2CPlus_iff_isStep1Coeff _).mp
          ((one_third_sub_mem_f2CPlus_iff (c p)).mpr (hallM p)))
    have hf_eq : f = fun L ↦ 1 - g L := by
      ext L
      dsimp [g]
      ring
    rw [hf_eq]
    exact hg_triv.one_sub

end MainF2Theorem

end Papers.arxiv_2606_23465

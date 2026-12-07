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

public import Papers.arxiv_2610_39637.AdmissibleTranslates
public import Papers.arxiv_2610_39637.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log

/-!
# Strictness of the Sandwich Bounds for Admissible Translates on $\mathbb{Z}$

This module formalizes the strictness constructions at the end of Section 3 (`sections/groups.tex`,
Proposition 3.7) of Shisheng Li and Yong Su, *Solutions to several problems on
infinite sumset configurations* (`arXiv:2610.39637v1`), proving under standard Lean axioms that both
inclusions in $R(A) \subseteq T(A) \subseteq A + 2G$ can be strict on $G = \mathbb{Z}$:

1. For $A_1 = 2\mathbb{Z} \cup \{3^n : n \ge 1\}$ (`strictExampleOne`), $T(A_1) = 2\mathbb{Z}$ while
   $A_1 + 2\mathbb{Z} = \mathbb{Z}$ (`prop_strict_i`).
2. Every subset $Y \subseteq \mathbb{Z}$ meeting every interval $\{y, \dots, y + L - 1\}$ of
   $L \ge 1$ consecutive integers in at most $c$ elements satisfies $d^*(Y) \le c / L$
   (`upperBanachDensity_int_le_of_interval_ncard_le`).
3. For $X = \{2^i + 2^j + 1 : 1 \le i < j\}$ (`strictExampleTwoX`) and
   $A_2 = 2\mathbb{Z} \cup X$ (`strictExampleTwo`), every interval of $L \ge 2$ consecutive integers
   contains at most $(\lfloor \log_2 L \rfloor + 3)^2$ elements of $X$
   (`strictExampleTwoX_interval_ncard_le`), whence $d^*(X) = 0$, $R(A_2) = 2\mathbb{Z}$, and
   $T(A_2) = \mathbb{Z}$ (`prop_strict_ii`).

## Main declarations

* `Papers.arxiv_2610_39637.strictExampleOne`, `Papers.arxiv_2610_39637.prop_strict_i`:
  $A_1 = 2\mathbb{Z} \cup \{3^n : n \ge 1\}$ satisfies $T(A_1) = 2\mathbb{Z}$ and
  $A_1 + 2\mathbb{Z} = \mathbb{Z}$.
* `Papers.arxiv_2610_39637.upperBanachDensity_int_le_of_interval_ncard_le`:
  bounded-interval Følner double-counting bound $d^*(Y) \le c / L$ on $\mathbb{Z}$.
* `Papers.arxiv_2610_39637.strictExampleTwoX`, `Papers.arxiv_2610_39637.strictExampleTwo`,
  `Papers.arxiv_2610_39637.strictExampleTwoX_interval_ncard_le`,
  `Papers.arxiv_2610_39637.upperBanachDensity_strictExampleTwoX`,
  `Papers.arxiv_2610_39637.prop_strict_ii`:
  $X = \{2^i + 2^j + 1 : 1 \le i < j\}$ satisfies $d^*(X) = 0$, and $A_2 = 2\mathbb{Z} \cup X$
  satisfies $R(A_2) = 2\mathbb{Z}$ and $T(A_2) = \mathbb{Z}$.
* `Papers.arxiv_2610_39637.prop_strict`: combined strictness of both inclusions
  $R(A) \subsetneq T(A)$ and $T(A) \subsetneq A + 2\mathbb{Z}$ on $\mathbb{Z}$.

## Source correspondence

* `sections/groups.tex`:
  * Proposition 3.7(i) (lines 204–222): `strictExampleOne`, `prop_strict_i`.
  * Bounded-interval upper Banach density claim (lines 226–233):
    `upperBanachDensity_int_le_of_interval_ncard_le`.
  * Proposition 3.7(ii) (lines 208–210, 224–243): `strictExampleTwoX`,
    `strictExampleTwo`, `strictExampleTwoX_interval_ncard_le`,
    `upperBanachDensity_strictExampleTwoX`, `prop_strict_ii`, and combined `prop_strict`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Pointwise Topology

namespace Papers.arxiv_2610_39637

/-! ### Direct inclusion of `2ℤ` in `admissibleTranslates A` under standard Lean axioms -/

private lemma infinite_twoSubgroup_int : (AddCommGroup.twoSubgroup ℤ : Set ℤ).Infinite := by
  have hrange : (AddCommGroup.twoSubgroup ℤ : Set ℤ) = Set.range fun n : ℤ ↦ n + n := by
    ext x
    simp [AddCommGroup.mem_twoSubgroup_iff]
  rw [hrange]
  exact Set.infinite_range_of_injective fun a b (h : a + a = b + b) ↦ by omega

private lemma twoSubgroup_int_subset_admissibleTranslates {A : Set ℤ}
    (hA : (AddCommGroup.twoSubgroup ℤ : Set ℤ) ⊆ A) :
    (AddCommGroup.twoSubgroup ℤ : Set ℤ) ⊆ admissibleTranslates A := by
  have h0 : (0 : ℤ) ∈ admissibleTranslates A := by
    refine ⟨(AddCommGroup.twoSubgroup ℤ : Set ℤ), infinite_twoSubgroup_int, ?_⟩
    rintro _ ⟨_, ⟨b, hb, b', hb', -, rfl⟩, rfl⟩
    dsimp only
    rw [add_zero]
    exact hA ((AddCommGroup.twoSubgroup ℤ).add_mem hb hb')
  intro x hx
  have hmem : (0 : ℤ) + x ∈ admissibleTranslates A + (AddCommGroup.twoSubgroup ℤ : Set ℤ) :=
    ⟨0, h0, x, hx, rfl⟩
  rw [zero_add, (lem_move_admissibleTranslates A).1] at hmem
  exact hmem

/-! ### Part (i): `A = 2ℤ ∪ {3^n : n ≥ 1}` -/

/-- The subset $A = 2\mathbb{Z} \cup \{3^n : n \ge 1\} \subseteq \mathbb{Z}$ showing that the upper
inclusion $T(A) \subseteq A + 2\mathbb{Z}$ can be strict. -/
@[expose]
def strictExampleOne : Set ℤ :=
  (AddCommGroup.twoSubgroup ℤ : Set ℤ) ∪ {x : ℤ | ∃ n ∈ posNatSet, x = (3 : ℤ) ^ n}

theorem strictExampleOne_def :
    strictExampleOne =
      (AddCommGroup.twoSubgroup ℤ : Set ℤ) ∪ {x : ℤ | ∃ n ∈ posNatSet, x = (3 : ℤ) ^ n} :=
  rfl

@[simp, grind =]
lemma mem_strictExampleOne_iff {x : ℤ} :
    x ∈ strictExampleOne ↔
      x ∈ AddCommGroup.twoSubgroup ℤ ∨ ∃ n ∈ posNatSet, x = (3 : ℤ) ^ n :=
  Iff.rfl

private lemma odd_not_mem_admissibleTranslates_strictExampleOne {t : ℤ} (ht : Odd t) :
    t ∉ admissibleTranslates strictExampleOne := by
  rintro ⟨B, hB, hBt⟩
  have hcov : B ⊆ (B ∩ {b : ℤ | b % 2 = 0}) ∪ (B ∩ {b : ℤ | b % 2 = 1}) := fun b hb ↦ by
    rcases Int.emod_two_eq_zero_or_one b with h | h
    · exact Or.inl ⟨hb, h⟩
    · exact Or.inr ⟨hb, h⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, (B ∩ {b : ℤ | b % 2 = c}).Infinite := by
    rcases Set.infinite_union.mp (hB.mono hcov) with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  set B' := B ∩ {b : ℤ | b % 2 = c}
  obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := hc.nontrivial
  wlog hlt : b₁ < b₂ generalizing b₁ b₂
  · exact this b₂ hb₂ b₁ hb₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have ht_mod : t % 2 = 1 := Int.odd_iff.mp ht
  have hpow : ∀ z ∈ strictExampleOne, z % 2 = 1 → ∃ n : ℕ, 1 ≤ n ∧ z = (3 : ℤ) ^ n := by
    rintro z (hz | ⟨n, hn, rfl⟩) hz2
    · exfalso
      have hev : Even z := mem_twoSubgroup_int_iff.mp hz
      have h0 : z % 2 = 0 := Int.even_iff.mp hev
      omega
    · exact ⟨n, hn, rfl⟩
  set D : ℤ := b₂ - b₁
  let finCand : Set ℤ :=
    (fun z : ℤ ↦ z - b₁ - t) ''
      (((Finset.range (D.toNat + 1)).image fun n : ℕ ↦ (3 : ℤ) ^ n : Finset ℤ) : Set ℤ)
  have hsub : B' \ {b₁, b₂} ⊆ finCand := by
    intro b hb
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb
    rcases hb with ⟨⟨hbB, hbc⟩, hb1, hb2⟩
    have hmem1 : b₁ + b + t ∈ strictExampleOne :=
      hBt ⟨b₁ + b, ⟨b₁, hb₁.1, b, hbB, Ne.symm hb1, rfl⟩, rfl⟩
    have hmem2 : b₂ + b + t ∈ strictExampleOne :=
      hBt ⟨b₂ + b, ⟨b₂, hb₂.1, b, hbB, Ne.symm hb2, rfl⟩, rfl⟩
    have hb₁c : b₁ % 2 = c := hb₁.2
    have hb₂c : b₂ % 2 = c := hb₂.2
    have hbc' : b % 2 = c := hbc
    obtain ⟨n, _, hn⟩ := hpow (b₁ + b + t) hmem1 (by omega)
    obtain ⟨m, _, hm⟩ := hpow (b₂ + b + t) hmem2 (by omega)
    have hD : (3 : ℤ) ^ m - (3 : ℤ) ^ n = D := by rw [← hm, ← hn]; ring
    have hnm : n < m := by
      have hDpos : 0 < D := sub_pos.mpr hlt
      have hpow_lt : (3 : ℤ) ^ n < (3 : ℤ) ^ m := by linarith
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 3)).mp hpow_lt
    have h3n_le : (3 : ℤ) ^ n ≤ D := by
      have hsucc : (3 : ℤ) ^ (n + 1) ≤ (3 : ℤ) ^ m :=
        pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hnm
      rw [pow_succ] at hsucc
      have hpos : (0 : ℤ) < (3 : ℤ) ^ n := by positivity
      linarith
    have hn_lt : (n : ℤ) < (3 : ℤ) ^ n := by
      exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 3)
    refine ⟨b₁ + b + t, ?_, by ring⟩
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨n, by omega, hn.symm⟩
  have hfin : (B' \ {b₁, b₂}).Finite :=
    ((Finset.finite_toSet _).image _).subset hsub
  exact (hc.sdiff (Set.toFinite {b₁, b₂})) hfin

/-- For $A = 2\mathbb{Z} \cup \{3^n : n \ge 1\}$, we have $T(A) = 2\mathbb{Z}$ while
$A + 2\mathbb{Z} = \mathbb{Z}$. -/
theorem prop_strict_i :
    admissibleTranslates strictExampleOne = (AddCommGroup.twoSubgroup ℤ : Set ℤ) ∧
      strictExampleOne + (AddCommGroup.twoSubgroup ℤ : Set ℤ) = Set.univ := by
  constructor
  · refine Set.Subset.antisymm (fun t ht ↦ ?_)
      (twoSubgroup_int_subset_admissibleTranslates Set.subset_union_left)
    rcases Int.even_or_odd t with hev | hodd
    · exact mem_twoSubgroup_int_iff.mpr hev
    · exact absurd ht (odd_not_mem_admissibleTranslates_strictExampleOne hodd)
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    rcases Int.even_or_odd x with hev | hodd
    · exact ⟨0, Or.inl (AddCommGroup.twoSubgroup ℤ).zero_mem, x,
        mem_twoSubgroup_int_iff.mpr hev, zero_add x⟩
    · refine ⟨3, Or.inr ⟨1, mem_posNatSet_iff.mpr le_rfl, by norm_num⟩, x - 3, ?_, by ring⟩
      exact mem_twoSubgroup_int_iff.mpr (hodd.sub_odd (by decide : Odd (3 : ℤ)))

/-! ### Bounded-interval density bound on `ℤ` -/

/-- If every discrete interval $\{y, \dots, y + L - 1\}$ of $L \ge 1$ consecutive integers contains
at most $c$ elements of $Y \subseteq \mathbb{Z}$, then $d^*(Y) \le c / L$. -/
theorem upperBanachDensity_int_le_of_interval_ncard_le {Y : Set ℤ} {L c : ℕ} (hL : 1 ≤ L)
    (hY : ∀ y : ℤ, (Y ∩ Set.Icc y (y + (L : ℤ) - 1)).ncard ≤ c) :
    AddCommGroup.upperBanachDensity Y ≤ (c : ℝ) / (L : ℝ) := by
  classical
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  refine AddCommGroup.upperBanachDensity_le_of_forall (by positivity) fun Φ hΦ ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ AddCommGroup.folnerUpperDensity_le_of_eventually ?_
  let Ψ : ℕ → ℕ → Finset ℤ := fun x N ↦ (Φ N).map (Equiv.addRight (x : ℤ)).toEmbedding
  have hsum_le : ∀ N : ℕ,
      ∑ x ∈ Finset.range L, AddCommGroup.folnerRelDensity (Ψ x N) Y ≤ (c : ℝ) := fun N ↦ by
    have hcard_pos : (0 : ℝ) < ((Φ N).card : ℝ) := by exact_mod_cast (hΦ.nonempty N).card_pos
    have hper_x : ∀ x : ℕ, AddCommGroup.folnerRelDensity (Ψ x N) Y =
        ((((Φ N).filter fun y : ℤ ↦ y + (x : ℤ) ∈ Y).card : ℕ) : ℝ) / ((Φ N).card : ℝ) := by
      intro x
      rw [AddCommGroup.folnerRelDensity_eq_card_filter_div, Finset.card_map]
      congr 2
      rw [Finset.filter_map, Finset.card_map]
      rfl
    simp_rw [hper_x, ← Finset.sum_div, div_le_iff₀ hcard_pos]
    have hswap : ∑ x ∈ Finset.range L, ((Φ N).filter fun y : ℤ ↦ y + (x : ℤ) ∈ Y).card =
        ∑ y ∈ Φ N, ((Finset.range L).filter fun x : ℕ ↦ y + (x : ℤ) ∈ Y).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hper_y : ∀ y ∈ Φ N,
        ((Finset.range L).filter fun x : ℕ ↦ y + (x : ℤ) ∈ Y).card ≤ c := by
      intro y _
      let f : ℕ → ℤ := fun x ↦ y + (x : ℤ)
      have hf_inj : Function.Injective f := fun a b (hab : y + (a : ℤ) = y + (b : ℤ)) ↦ by omega
      let S := ((Finset.range L).filter fun x : ℕ ↦ y + (x : ℤ) ∈ Y).image f
      have hScard : S.card = ((Finset.range L).filter fun x : ℕ ↦ y + (x : ℤ) ∈ Y).card :=
        Finset.card_image_of_injective _ hf_inj
      rw [← hScard, ← Set.ncard_coe_finset]
      refine (Set.ncard_le_ncard ?_
        ((Set.finite_Icc y (y + (L : ℤ) - 1)).subset Set.inter_subset_right)).trans (hY y)
      intro z hz
      simp only [S, f, Finset.coe_image, Finset.coe_filter, Set.mem_image, Finset.mem_range,
        Set.mem_ofPred_eq] at hz
      obtain ⟨x, ⟨hxL, hxy⟩, rfl⟩ := hz
      exact ⟨hxy, by omega, by omega⟩
    have hnat : ∑ x ∈ Finset.range L, ((Φ N).filter fun y : ℤ ↦ y + (x : ℤ) ∈ Y).card ≤
        c * (Φ N).card := by
      rw [hswap]
      exact (Finset.sum_le_sum hper_y).trans (by simp [Nat.mul_comm])
    exact_mod_cast hnat
  have hterm : ∀ x ∈ Finset.range L, Tendsto (fun N : ℕ ↦
      AddCommGroup.folnerRelDensity (Ψ x N) Y - AddCommGroup.folnerRelDensity (Φ N) Y)
      atTop (𝓝 0) := fun x _ ↦ by
    have heq : ∀ N : ℕ, AddCommGroup.folnerRelDensity (Ψ x N) Y =
        AddCommGroup.folnerRelDensity (Φ N) ((-(x : ℤ) + ·) '' Y) := fun N ↦ by
      rw [AddCommGroup.folnerRelDensity_map_addRight]
      congr 1
      ext z
      simp [sub_eq_neg_add]
    simp_rw [heq]
    exact hΦ.tendsto_folnerRelDensity_image_add_left_sub Y (-(x : ℤ))
  have hdiff_tendsto : Tendsto (fun N : ℕ ↦
      ∑ x ∈ Finset.range L,
        (AddCommGroup.folnerRelDensity (Ψ x N) Y - AddCommGroup.folnerRelDensity (Φ N) Y))
      atTop (𝓝 0) := by
    have hsum := tendsto_finsetSum (Finset.range L) hterm
    rwa [Finset.sum_const_zero] at hsum
  have hev := hdiff_tendsto.eventually
    (lt_mem_nhds (show -((L : ℝ) * ε) < 0 by nlinarith))
  filter_upwards [hev] with N hN
  have hsplit : ∑ x ∈ Finset.range L,
      (AddCommGroup.folnerRelDensity (Ψ x N) Y - AddCommGroup.folnerRelDensity (Φ N) Y) =
      (∑ x ∈ Finset.range L, AddCommGroup.folnerRelDensity (Ψ x N) Y) -
        (L : ℝ) * AddCommGroup.folnerRelDensity (Φ N) Y := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsplit] at hN
  have hcN := hsum_le N
  have hmul : (L : ℝ) * AddCommGroup.folnerRelDensity (Φ N) Y ≤ (c : ℝ) + (L : ℝ) * ε := by
    linarith
  rw [← le_div_iff₀' hLpos, add_div, mul_div_cancel_left₀ ε hLpos.ne'] at hmul
  exact hmul

/-! ### Part (ii): `X = {2^i + 2^j + 1 : 1 ≤ i < j}` and `A = 2ℤ ∪ X` -/

/-- The sparse odd set $X = \{2^i + 2^j + 1 : 1 \le i < j\} \subseteq \mathbb{Z}$. -/
@[expose]
def strictExampleTwoX : Set ℤ :=
  {x : ℤ | ∃ i j : ℕ, i ∈ posNatSet ∧ i < j ∧ x = (2 : ℤ) ^ i + (2 : ℤ) ^ j + 1}

theorem strictExampleTwoX_def :
    strictExampleTwoX =
      {x : ℤ | ∃ i j : ℕ, i ∈ posNatSet ∧ i < j ∧ x = (2 : ℤ) ^ i + (2 : ℤ) ^ j + 1} :=
  rfl

@[simp, grind =]
lemma mem_strictExampleTwoX_iff {x : ℤ} :
    x ∈ strictExampleTwoX ↔
      ∃ i j : ℕ, i ∈ posNatSet ∧ i < j ∧ x = (2 : ℤ) ^ i + (2 : ℤ) ^ j + 1 :=
  Iff.rfl

/-- The subset $A = 2\mathbb{Z} \cup X \subseteq \mathbb{Z}$ showing that the lower inclusion
$R(A) \subseteq T(A)$ can be strict. -/
@[expose]
def strictExampleTwo : Set ℤ :=
  (AddCommGroup.twoSubgroup ℤ : Set ℤ) ∪ strictExampleTwoX

theorem strictExampleTwo_def :
    strictExampleTwo = (AddCommGroup.twoSubgroup ℤ : Set ℤ) ∪ strictExampleTwoX :=
  rfl

@[simp, grind =]
lemma mem_strictExampleTwo_iff {x : ℤ} :
    x ∈ strictExampleTwo ↔ x ∈ AddCommGroup.twoSubgroup ℤ ∨ x ∈ strictExampleTwoX :=
  Iff.rfl

/-- Every interval $\{y, \dots, y + L - 1\}$ of $L \ge 2$ consecutive integers contains at most
$(\lfloor \log_2 L \rfloor + 3)^2$ elements of $X = \{2^i + 2^j + 1 : 1 \le i < j\}$. -/
theorem strictExampleTwoX_interval_ncard_le {L : ℕ} (hL : 2 ≤ L) (y : ℤ) :
    (strictExampleTwoX ∩ Set.Icc y (y + (L : ℤ) - 1)).ncard ≤ (Nat.log 2 L + 3) ^ 2 := by
  classical
  set K := Nat.log 2 L
  have hK_pos : 1 ≤ K := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hL
  have hL_lt : L < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
  set M : ℕ := (y + (L : ℤ) - 1).toNat
  set J : ℕ := Nat.log 2 M
  let jSet : Finset ℕ := Finset.Icc 2 K ∪ {J - 1, J}
  let M' : ℕ → ℕ := fun j ↦ (y - (2 : ℤ) ^ j - 1 + (L : ℤ) - 1).toNat
  let iSet : ℕ → Finset ℕ := fun j ↦ Finset.range (K + 1) ∪ {Nat.log 2 (M' j)}
  let cand : Finset ℤ :=
    (jSet.sigma iSet).image fun p ↦ (2 : ℤ) ^ p.2 + (2 : ℤ) ^ p.1 + 1
  have hsub : strictExampleTwoX ∩ Set.Icc y (y + (L : ℤ) - 1) ⊆ (cand : Set ℤ) := by
    rintro x ⟨⟨i, j, hi1, hij, rfl⟩, hy_lo, hy_hi⟩
    rw [mem_posNatSet_iff] at hi1
    have hj_ge2 : 2 ≤ j := by omega
    have hi_le : i ≤ j - 1 := by omega
    have h2i_ge : 2 ≤ 2 ^ i := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi1
    have h2i_le : 2 ^ i ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) hi_le
    have h2jm1_ge : 2 ≤ 2 ^ (j - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2j_eq : 2 ^ j = 2 * 2 ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
    have h2j1_eq : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
    have hx_nat_lo : 2 ^ j < 2 ^ i + 2 ^ j + 1 := by omega
    have hx_nat_hi : 2 ^ i + 2 ^ j + 1 < 2 ^ (j + 1) := by omega
    have hM_pos : 1 ≤ y + (L : ℤ) - 1 := by
      have h0 : (0 : ℤ) ≤ (2 : ℤ) ^ i + (2 : ℤ) ^ j := by positivity
      linarith
    have hM_cast : (M : ℤ) = y + (L : ℤ) - 1 := Int.toNat_of_nonneg (by linarith)
    have hx_le_M : 2 ^ i + 2 ^ j + 1 ≤ M := by
      have : ((2 ^ i + 2 ^ j + 1 : ℕ) : ℤ) ≤ (M : ℤ) := by push_cast; linarith
      exact Nat.cast_le.mp this
    have h2j_le_M : 2 ^ j ≤ M := by omega
    have hj_le_J : j ≤ J := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2j_le_M
    have hj_mem : j ∈ jSet := by
      simp only [jSet, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases hjK : j ≤ K
      · exact Or.inl ⟨hj_ge2, hjK⟩
      · right
        by_contra! hne
        rcases hne with ⟨hne1, hne2⟩
        have hj2 : j + 2 ≤ J := by omega
        have hKJ : K + 1 ≤ J - 1 := by omega
        have hL_lt_J : L < 2 ^ (J - 1) :=
          hL_lt.trans_le (Nat.pow_le_pow_right (by norm_num) hKJ)
        have hx_lt_J : 2 ^ i + 2 ^ j + 1 < 2 ^ (J - 1) :=
          hx_nat_hi.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h2J_le_M : 2 ^ J ≤ M := Nat.pow_log_le_self 2 (by omega : M ≠ 0)
        have h2J_eq : 2 ^ J = 2 * 2 ^ (J - 1) := by
          conv_lhs => rw [show J = (J - 1) + 1 by omega, pow_succ']
        have hnat_gap : L + (2 ^ i + 2 ^ j + 1) < M := by omega
        have hint_gap : (L : ℤ) + ((2 : ℤ) ^ i + (2 : ℤ) ^ j + 1) < (M : ℤ) := by
          exact_mod_cast hnat_gap
        linarith
    set y' : ℤ := y - (2 : ℤ) ^ j - 1
    have hM'j_pos : 1 ≤ y' + (L : ℤ) - 1 := by
      have h1 : (2 : ℤ) ≤ (2 : ℤ) ^ i := by exact_mod_cast h2i_ge
      dsimp only [y']
      linarith
    have hM'j_cast : (M' j : ℤ) = y' + (L : ℤ) - 1 := Int.toNat_of_nonneg (by linarith)
    have h2i_le_M' : 2 ^ i ≤ M' j := by
      have : ((2 ^ i : ℕ) : ℤ) ≤ (M' j : ℤ) := by push_cast; linarith
      exact Nat.cast_le.mp this
    set J' := Nat.log 2 (M' j)
    have hi_le_J' : i ≤ J' := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2i_le_M'
    have hi_mem : i ∈ iSet j := by
      simp only [iSet, Finset.mem_union, Finset.mem_range, Finset.mem_singleton]
      by_cases hiK : i < K + 1
      · exact Or.inl hiK
      · right
        by_contra hne
        have hi1_J' : i ≤ J' - 1 := by omega
        have hKJ' : K + 1 ≤ J' - 1 := by omega
        have hL_lt_J' : L < 2 ^ (J' - 1) :=
          hL_lt.trans_le (Nat.pow_le_pow_right (by norm_num) hKJ')
        have h2i_le_Jm : 2 ^ i ≤ 2 ^ (J' - 1) := Nat.pow_le_pow_right (by norm_num) hi1_J'
        have h2J'_le_M' : 2 ^ J' ≤ M' j :=
          Nat.pow_log_le_self 2 (by
            have : 1 ≤ M' j := by
              have : (1 : ℤ) ≤ (M' j : ℤ) := by linarith
              exact_mod_cast this
            omega)
        have h2J'_eq : 2 ^ J' = 2 * 2 ^ (J' - 1) := by
          conv_lhs => rw [show J' = (J' - 1) + 1 by omega, pow_succ']
        have hnat_gap : L + 2 ^ i < M' j := by omega
        have hint_gap : (L : ℤ) + (2 : ℤ) ^ i < (M' j : ℤ) := by exact_mod_cast hnat_gap
        linarith
    simp only [cand, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_sigma]
    exact ⟨⟨j, i⟩, ⟨hj_mem, hi_mem⟩, rfl⟩
  have hj_card : jSet.card ≤ K + 3 := by
    calc jSet.card
        ≤ (Finset.Icc 2 K).card + ({J - 1, J} : Finset ℕ).card := Finset.card_union_le _ _
      _ ≤ (K - 1) + 2 := by
          rw [Nat.card_Icc]
          exact Nat.add_le_add (by omega) ((Finset.card_insert_le _ _).trans (by simp))
      _ = K + 1 := by omega
      _ ≤ K + 3 := by omega
  have hi_card : ∀ j ∈ jSet, (iSet j).card ≤ K + 3 := fun j _ ↦ by
    calc (iSet j).card
        ≤ (Finset.range (K + 1)).card + ({Nat.log 2 (M' j)} : Finset ℕ).card :=
          Finset.card_union_le _ _
      _ = (K + 1) + 1 := by simp
      _ ≤ K + 3 := by omega
  have hcand_card : cand.card ≤ (K + 3) ^ 2 := by
    calc cand.card
        ≤ (jSet.sigma iSet).card := Finset.card_image_le
      _ = ∑ j ∈ jSet, (iSet j).card := Finset.card_sigma _ _
      _ ≤ ∑ _ ∈ jSet, (K + 3) := Finset.sum_le_sum hi_card
      _ = jSet.card * (K + 3) := by simp
      _ ≤ (K + 3) * (K + 3) := Nat.mul_le_mul_right (K + 3) hj_card
      _ = (K + 3) ^ 2 := by ring
  calc (strictExampleTwoX ∩ Set.Icc y (y + (L : ℤ) - 1)).ncard
      ≤ (cand : Set ℤ).ncard := Set.ncard_le_ncard hsub cand.finite_toSet
    _ = cand.card := Set.ncard_coe_finset cand
    _ ≤ (K + 3) ^ 2 := hcand_card

/-- The set $X = \{2^i + 2^j + 1 : 1 \le i < j\}$ has upper Banach density $0$ in $\mathbb{Z}$. -/
theorem upperBanachDensity_strictExampleTwoX :
    AddCommGroup.upperBanachDensity strictExampleTwoX = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (AddCommGroup.upperBanachDensity_nonneg _)
  have htend : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 4) ^ 2 / (2 : ℝ) ^ (m + 1))) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_const_div_const_pow_of_one_lt 2
      (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 4)
    have h1 := h0.const_mul (8 : ℝ)
    rw [mul_zero] at h1
    refine h1.congr fun m ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
    rw [show m + 4 = (m + 1) + 3 by omega, pow_add]
    norm_num
    ring
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  set L := 2 ^ (m + 1)
  have hL2 : 2 ≤ L := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlog : Nat.log 2 L = m + 1 := Nat.log_pow (by norm_num : 1 < 2) (m + 1)
  have hubd := upperBanachDensity_int_le_of_interval_ncard_le (by omega : 1 ≤ L)
    fun y ↦ strictExampleTwoX_interval_ncard_le hL2 y
  rw [hlog, show m + 1 + 3 = m + 4 by omega] at hubd
  have hcast : (((m + 4) ^ 2 : ℕ) : ℝ) / (L : ℝ) = ((m : ℝ) + 4) ^ 2 / (2 : ℝ) ^ (m + 1) := by
    dsimp [L]
    push_cast
    rfl
  rw [hcast] at hubd
  linarith

/-- For $A = 2\mathbb{Z} \cup X$ with $X = \{2^i + 2^j + 1 : 1 \le i < j\}$, we have
$R(A) = 2\mathbb{Z}$ while $T(A) = \mathbb{Z}$. -/
theorem prop_strict_ii :
    posDensityCosets strictExampleTwo = (AddCommGroup.twoSubgroup ℤ : Set ℤ) ∧
      admissibleTranslates strictExampleTwo = Set.univ := by
  constructor
  · ext r
    rw [mem_posDensityCosets_iff]
    constructor
    · intro hr
      by_contra hnot
      have hodd : Odd r := Int.not_even_iff_odd.mp (mt mem_twoSubgroup_int_iff.mpr hnot)
      have hsub : strictExampleTwo ∩ (r + ·) '' (AddCommGroup.twoSubgroup ℤ : Set ℤ) ⊆
          strictExampleTwoX := by
        rintro x ⟨hx2 | hxX, h, hh2, rfl⟩
        · exfalso
          have hev_rh : Even (r + h) := mem_twoSubgroup_int_iff.mp hx2
          have hev_h : Even h := mem_twoSubgroup_int_iff.mp hh2
          have hev_r : Even r := by
            have := hev_rh.sub hev_h
            simpa using this
          exact Int.not_even_iff_odd.mpr hodd hev_r
        · exact hxX
      have hle := (AddCommGroup.upperBanachDensity_mono hsub).trans_eq
        upperBanachDensity_strictExampleTwoX
      linarith
    · intro hr
      have hinter : strictExampleTwo ∩ (r + ·) '' (AddCommGroup.twoSubgroup ℤ : Set ℤ) =
          (r + ·) '' (AddCommGroup.twoSubgroup ℤ : Set ℤ) := by
        refine Set.inter_eq_right.mpr ?_
        rintro _ ⟨h, hh, rfl⟩
        exact Or.inl ((AddCommGroup.twoSubgroup ℤ).add_mem hr hh)
      rw [hinter]
      exact (lem_density_ubd_coset (AddCommGroup.twoSubgroup ℤ) r).2
  · have hev := twoSubgroup_int_subset_admissibleTranslates (A := strictExampleTwo)
      Set.subset_union_left
    have h1 : (1 : ℤ) ∈ admissibleTranslates strictExampleTwo := by
      refine ⟨(fun i : ℕ ↦ (2 : ℤ) ^ i) '' posNatSet, ?_, ?_⟩
      · refine (Set.Ici_infinite 1).image fun a _ b _ hab ↦ ?_
        have hnat : (2 : ℕ) ^ a = (2 : ℕ) ^ b := by exact_mod_cast hab
        exact Nat.pow_right_injective le_rfl hnat
      · rintro _ ⟨_, ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, hne, rfl⟩, rfl⟩
        have hij : i ≠ j := fun h ↦ hne (by rw [h])
        right
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact mem_strictExampleTwoX_iff.mpr ⟨i, j, hi, hlt, rfl⟩
        · exact mem_strictExampleTwoX_iff.mpr ⟨j, i, hj, hgt, by ring⟩
    refine Set.eq_univ_of_forall fun x ↦ ?_
    rcases Int.even_or_odd x with hx | hx
    · exact hev (mem_twoSubgroup_int_iff.mpr hx)
    · have hmem : (1 : ℤ) + (x - 1) ∈
          admissibleTranslates strictExampleTwo + (AddCommGroup.twoSubgroup ℤ : Set ℤ) :=
        ⟨1, h1, x - 1, mem_twoSubgroup_int_iff.mpr (hx.sub_odd odd_one), rfl⟩
      rw [add_sub_cancel, (lem_move_admissibleTranslates strictExampleTwo).1] at hmem
      exact hmem

/-- Both inclusions in $R(A) \subseteq T(A) \subseteq A + 2\mathbb{Z}$ can be strict on
$G = \mathbb{Z}$. -/
theorem prop_strict :
    (posDensityCosets strictExampleTwo ⊂ admissibleTranslates strictExampleTwo) ∧
      (admissibleTranslates strictExampleOne ⊂
        strictExampleOne + (AddCommGroup.twoSubgroup ℤ : Set ℤ)) := by
  have hne : (AddCommGroup.twoSubgroup ℤ : Set ℤ) ≠ Set.univ := by
    intro heq
    have h1 : (1 : ℤ) ∈ AddCommGroup.twoSubgroup ℤ := by
      change (1 : ℤ) ∈ (AddCommGroup.twoSubgroup ℤ : Set ℤ)
      rw [heq]
      trivial
    have hev : Even (1 : ℤ) := mem_twoSubgroup_int_iff.mp h1
    exact Int.not_even_one hev
  constructor
  · rw [prop_strict_ii.1, prop_strict_ii.2]
    exact ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, hne⟩
  · rw [prop_strict_i.1, prop_strict_i.2]
    exact ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, hne⟩

end Papers.arxiv_2610_39637

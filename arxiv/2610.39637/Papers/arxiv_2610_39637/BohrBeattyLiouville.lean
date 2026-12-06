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

public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2610_39637.Defs

import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.Hindman
import Mathlib.Data.Nat.Nth
import Mathlib.Data.PNat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Sums and Products in Bohr Sets, Beatty Sequences, and Multiplicative Level Sets

This module formalizes Subsection 14.1 (`sections/sumsproducts.tex`, lines 32–201) of Shisheng Li
and Yong Su, *Solutions to several problems on infinite sumset configurations*
(`arXiv:2610.39637v1`), answering Question §5.1(a) of Kra, Moreira, Richter, and Robertson
affirmatively under standard Lean axioms:

* **Inhomogeneous irrational Bohr sets (`thm_bohr`)**: if `ϑ` is irrational, `δ ∈ ℝ`,
  `J ⊆ UnitAddCircle` is nonempty and open, and `A ⊆ ℕ` contains all `m ∈ posNatSet` with `M₀ ≤ m`
  and `((m : ℝ) * ϑ + δ : UnitAddCircle) ∈ J`, then there exists an infinite `Z ⊆ posNatSet` whose
  restricted sums and restricted products lie in `A`, and hence disjoint infinite
  `B, C ⊆ posNatSet` with `B + C ⊆ A` and `B * C ⊆ A`.
* **Beatty sequences (`beattySeq`, `beattyPosNatSet`, `cor_beatty`)**: for irrational `α > 0` and
  `γ ∈ ℝ`, the Beatty sequence `{⌊n α + γ⌋ : n ≥ 1}` contains `B + C` and `B * C` for infinite
  `B, C ⊆ posNatSet` (both when `0 < α < 1` via integer-coverage and when `α > 1` via reduction to
  `thm_bohr` with frequency `-α⁻¹`).
* **Prime-factor parity sets (`liouvilleEvenOmegaSet`, `liouvilleEvenDistinctSet`,
  `thm_liouville`)**: both `L_+ = {n ∈ posNatSet | Even (Ω n)} = {n ∈ posNatSet | λ n = 1}` (on
  canonical `ArithmeticFunction.cardFactors` and `ArithmeticFunction.liouville`) and
  `L'_+ = {n ∈ posNatSet | Even (ω n)}` (on `ArithmeticFunction.cardDistinctFactors`) contain
  `B + C` and `B * C` for infinite `B, C ⊆ posNatSet`, resolving Question §5.1(a) (`question_5_1a`)
  under both readings of prime-factor multiplicity.
* **Finite abelian group generalization (`prop_finitegroup`, `cor_cardFactors_mod`)**: for every
  finite commutative group `G` and completely multiplicative `f : ℕ → G` on `posNatSet`, Hindman's
  finite-products theorem on `Multiplicative ℕ+` yields infinite `B, C ⊆ posNatSet` with
  `f (b + c) = 1` and `f (b * c) = 1` for all `b ∈ B` and `c ∈ C`; specialized to
  `G = Multiplicative (ZMod k)` (`k ≥ 2`), `{n ∈ posNatSet | Ω n % k = 0}` contains `B + C` and
  `B * C` for infinite `B, C ⊆ posNatSet`.

## Main declarations

* `Papers.arxiv_2610_39637.thm_bohr`: simultaneous sumset and product set inside any cofinite
  inhomogeneous irrational Bohr neighbourhood.
* `Papers.arxiv_2610_39637.beattySeq`, `Papers.arxiv_2610_39637.beattyPosNatSet`,
  `Papers.arxiv_2610_39637.cor_beatty`: Beatty sequences contain infinite `B + C` and `B * C`.
* `Papers.arxiv_2610_39637.liouvilleEvenOmegaSet`,
  `Papers.arxiv_2610_39637.liouvilleEvenOmegaSet_eq_liouville_one`,
  `Papers.arxiv_2610_39637.liouvilleEvenDistinctSet`,
  `Papers.arxiv_2610_39637.thm_liouville_evenOmega`,
  `Papers.arxiv_2610_39637.thm_liouville_evenDistinct`,
  `Papers.arxiv_2610_39637.thm_liouville`: simultaneous `B + C` and `B * C` in `L_+` and `L'_+`.
* `Papers.arxiv_2610_39637.question_5_1a`: affirmative resolution of Question §5.1(a).
* `Papers.arxiv_2610_39637.prop_finitegroup`,
  `Papers.arxiv_2610_39637.cor_cardFactors_mod`: Hindman generalization to completely
  multiplicative maps into finite commutative groups and `Ω(n) ≡ 0 (mod k)` consequence.

## Source correspondence

* `sections/sumsproducts.tex` (`\label{SP:sec:u51a}`, lines 32–201):
  * `\label{SP:q:u51a}` (lines 42–50, 196–200): `question_5_1a`.
  * `\label{SP:thm:bohr}` (lines 53–94): `thm_bohr`.
  * `\label{SP:cor:beatty}` (lines 96–119): `beattySeq`, `beattyPosNatSet`, `cor_beatty`.
  * `\label{SP:thm:liouville}` (lines 130–164): `liouvilleEvenOmegaSet`,
    `liouvilleEvenOmegaSet_eq_liouville_one`, `liouvilleEvenDistinctSet`,
    `thm_liouville_evenOmega`, `thm_liouville_evenDistinct`, `thm_liouville`.
  * `\label{SP:prop:finitegroup}` (lines 169–190): `prop_finitegroup`, `cor_cardFactors_mod`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2610_39637

/-! ### 1. Bohr Sets and Beatty Sequences -/

private lemma exists_nat_gt_abs_mul_sub_lt {α : ℝ} (hα : Irrational α) (t : ℝ) {ε : ℝ}
    (hε : 0 < ε) (K : ℕ) : ∃ k : ℕ, K < k ∧ ∃ j : ℤ, |(k : ℝ) * α - (j : ℝ) - t| < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn0 : 0 < n := by
    have hpos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hn
    exact_mod_cast hpos
  obtain ⟨j0, k0, hk0, -, hj0⟩ := Real.exists_int_int_abs_mul_sub_le α hn0
  set η : ℝ := (k0 : ℝ) * α - (j0 : ℝ) with hη
  have hηε : |η| < ε := by
    refine lt_of_le_of_lt hj0 ?_
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hn
    nlinarith
  have hη0 : η ≠ 0 := by
    intro h
    have hrat : α = (j0 : ℝ) / (k0 : ℝ) := by
      have hk : (k0 : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
      field_simp
      linarith
    exact hα ⟨(j0 : ℚ) / (k0 : ℚ), by push_cast; exact hrat.symm⟩
  set c : ℝ := ((K + 1 : ℕ) : ℝ) * α - t with hc
  obtain ⟨i, m, him⟩ : ∃ (i : ℕ) (m : ℤ), |c + (i : ℝ) * η - (m : ℝ)| < ε := by
    rcases lt_or_gt_of_ne hη0 with hneg | hpos
    · refine ⟨⌈(c - (⌊c⌋ : ℝ)) / (-η)⌉₊, ⌊c⌋, ?_⟩
      have h1 := Nat.le_ceil ((c - (⌊c⌋ : ℝ)) / (-η))
      have h2 := Nat.ceil_lt_add_one
        (div_nonneg (sub_nonneg.2 (Int.floor_le c)) (neg_pos.2 hneg).le)
      rw [div_le_iff₀ (neg_pos.2 hneg)] at h1
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ (neg_pos.2 hneg)] at h2
      rw [abs_of_neg hneg] at hηε
      rw [abs_lt]
      constructor <;> nlinarith
    · refine ⟨⌈((⌈c⌉ : ℝ) - c) / η⌉₊, ⌈c⌉, ?_⟩
      have h1 := Nat.le_ceil (((⌈c⌉ : ℝ) - c) / η)
      have h2 := Nat.ceil_lt_add_one
        (div_nonneg (sub_nonneg.2 (Int.le_ceil c)) hpos.le)
      rw [div_le_iff₀ hpos] at h1
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ hpos] at h2
      rw [abs_of_pos hpos] at hηε
      rw [abs_lt]
      constructor <;> nlinarith
  refine ⟨K + 1 + i * k0.toNat, by omega, m + (i : ℤ) * j0, ?_⟩
  have hk0' : ((k0.toNat : ℕ) : ℝ) = (k0 : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hk0.le]
  have heq : ((K + 1 + i * k0.toNat : ℕ) : ℝ) * α - ((m + (i : ℤ) * j0 : ℤ) : ℝ) - t =
      c + (i : ℝ) * η - (m : ℝ) := by
    rw [hc, hη]
    push_cast
    rw [hk0']
    ring
  rw [heq]
  exact him

private lemma coe_add_int_unitAddCircle (y : ℝ) (n : ℤ) :
    (((y + (n : ℝ) : ℝ)) : UnitAddCircle) = (y : UnitAddCircle) := by
  rw [AddCircle.coe_add, ← zsmul_one, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
    add_zero]

/-- If `ϑ` is irrational, `δ ∈ ℝ`, `J ⊆ UnitAddCircle` is nonempty and open, `M₀ ∈ ℕ`, and `A`
contains `{m ∈ posNatSet | M₀ ≤ m ∧ ((m : ℝ) * ϑ + δ : UnitAddCircle) ∈ J}`, then there exists an
infinite set `Z ⊆ posNatSet` with `z + z' ∈ A` and `z * z' ∈ A` for all distinct `z, z' ∈ Z`, and
hence disjoint infinite sets `B, C ⊆ posNatSet` with `B + C ⊆ A` and `B * C ⊆ A`. -/
theorem thm_bohr {ϑ : ℝ} (hϑ : Irrational ϑ) (δ : ℝ) {J : Set UnitAddCircle}
    (hJ : IsOpen J) (hJne : J.Nonempty) (M₀ : ℕ) {A : Set ℕ}
    (hA : {m ∈ posNatSet | M₀ ≤ m ∧ (((m : ℝ) * ϑ + δ : ℝ) : UnitAddCircle) ∈ J} ⊆ A) :
    (∃ Z : Set ℕ, Z ⊆ posNatSet ∧ Z.Infinite ∧
      ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → z + z' ∈ A ∧ z * z' ∈ A) ∧
    (∃ B C : Set ℕ, B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
      Disjoint B C ∧ B + C ⊆ A ∧ B * C ⊆ A) := by
  obtain ⟨ξ₀, ℓ, hℓ, hball⟩ : ∃ ξ₀ ℓ : ℝ, 0 < ℓ ∧
      ∀ y : ℝ, |y - ξ₀| < ℓ / 2 → (y : UnitAddCircle) ∈ J := by
    obtain ⟨w, hw⟩ := hJne
    obtain ⟨ξ₀, rfl⟩ := QuotientAddGroup.mk_surjective w
    have hU : IsOpen ((fun y : ℝ ↦ (y : UnitAddCircle)) ⁻¹' J) :=
      hJ.preimage (AddCircle.continuous_mk' 1)
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU ξ₀ hw
    refine ⟨ξ₀, 2 * ε, by positivity, fun y hy ↦ hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    linarith
  set q : ℕ := ⌈8 / ℓ⌉₊ + 1 with hqdef
  have hq : 8 / ℓ < (q : ℝ) := by
    rw [hqdef]
    push_cast
    linarith [Nat.le_ceil (8 / ℓ)]
  have hqpos : 0 < q := by omega
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hq2 : 2 / (q : ℝ) < ℓ / 4 := by
    rw [div_lt_iff₀ hℓ] at hq
    rw [div_lt_iff₀ hq0]
    linarith
  set r : ℤ := ⌊(q : ℝ) * (ξ₀ - δ) / 2⌋
  have hr1 : (r : ℝ) ≤ (q : ℝ) * (ξ₀ - δ) / 2 := Int.floor_le _
  have hr2 : (q : ℝ) * (ξ₀ - δ) / 2 < (r : ℝ) + 1 := Int.lt_floor_add_one _
  have hξ : |2 * (r : ℝ) / (q : ℝ) + δ - ξ₀| < ℓ / 4 := by
    have e1 : 2 * (r : ℝ) / (q : ℝ) ≤ ξ₀ - δ := by
      rw [div_le_iff₀ hq0]
      linarith
    have e2 : ξ₀ - δ < 2 * (r : ℝ) / (q : ℝ) + 2 / (q : ℝ) := by
      rw [← add_div, lt_div_iff₀ hq0]
      linarith
    rw [abs_lt]
    constructor <;> linarith
  have hJ' : ∀ (y : ℝ) (n : ℤ), |y - (n : ℝ) - (2 * (r : ℝ) / (q : ℝ) + δ)| < ℓ / 4 →
      (y : UnitAddCircle) ∈ J := by
    intro y n hy
    have h := hball (y - (n : ℝ)) (by
      calc |y - (n : ℝ) - ξ₀|
          = |(y - (n : ℝ) - (2 * (r : ℝ) / (q : ℝ) + δ)) +
              (2 * (r : ℝ) / (q : ℝ) + δ - ξ₀)| := by ring_nf
        _ ≤ |y - (n : ℝ) - (2 * (r : ℝ) / (q : ℝ) + δ)| +
              |2 * (r : ℝ) / (q : ℝ) + δ - ξ₀| := abs_add_le _ _
        _ < ℓ / 4 + ℓ / 4 := add_lt_add hy hξ
        _ = ℓ / 2 := by ring)
    rwa [← coe_add_int_unitAddCircle (y - (n : ℝ)) n, sub_add_cancel] at h
  have hstep : ∀ P : ℕ, ∃ z k : ℕ, z = q * k + 2 ∧ max P M₀ < z ∧
      ∃ K : ℤ, |(z : ℝ) * ϑ - (K : ℝ) - (r : ℝ) / (q : ℝ)| < ℓ / (8 * ((P : ℝ) + 1)) := by
    intro P
    obtain ⟨k, hk, j, hj⟩ := exists_nat_gt_abs_mul_sub_lt (hϑ.natCast_mul hqpos.ne')
      ((r : ℝ) / (q : ℝ) - 2 * ϑ) (ε := ℓ / (8 * ((P : ℝ) + 1))) (by positivity) (P + M₀)
    refine ⟨q * k + 2, k, rfl, ?_, j, ?_⟩
    · have hk_le : k ≤ q * k := Nat.le_mul_of_pos_left k hqpos
      omega
    · convert hj using 2
      push_cast
      ring
  choose step kk hkk hmax KK hKK using hstep
  have hpair : ∀ P P' : ℕ, step P' ≤ P → step P' + step P ∈ A ∧ step P' * step P ∈ A := by
    intro P P' hle
    set a := step P' with ha
    set b := step P with hb
    have hMb : M₀ < b := lt_of_le_of_lt (le_max_right _ _) (hmax P)
    have ha2 : 2 ≤ a := by rw [ha, hkk P']; omega
    have hb2 : 2 ≤ b := by rw [hb, hkk P]; omega
    set ea : ℝ := (a : ℝ) * ϑ - (KK P' : ℝ) - (r : ℝ) / (q : ℝ) with hea
    set eb : ℝ := (b : ℝ) * ϑ - (KK P : ℝ) - (r : ℝ) / (q : ℝ) with heb
    have hea' : |ea| < ℓ / 8 := by
      refine lt_of_lt_of_le (hKK P') ?_
      rw [div_le_div_iff_of_pos_left hℓ (by positivity) (by positivity)]
      have hP'0 : (0 : ℝ) ≤ (P' : ℝ) := by positivity
      linarith
    have heb' : |eb| < ℓ / (8 * ((P : ℝ) + 1)) := hKK P
    constructor
    · refine hA ⟨by rw [mem_posNatSet_iff]; omega, by omega, ?_⟩
      apply hJ' _ (KK P' + KK P)
      have heq : ((a + b : ℕ) : ℝ) * ϑ + δ - ((KK P' + KK P : ℤ) : ℝ) -
          (2 * (r : ℝ) / (q : ℝ) + δ) = ea + eb := by
        rw [hea, heb]
        push_cast
        ring
      rw [heq]
      have heb'' : |eb| ≤ ℓ / 8 := by
        refine le_trans heb'.le ?_
        rw [div_le_div_iff_of_pos_left hℓ (by positivity) (by positivity)]
        have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
        linarith
      calc |ea + eb| ≤ |ea| + |eb| := abs_add_le _ _
        _ < ℓ / 8 + ℓ / 8 := add_lt_add_of_lt_of_le hea' heb''
        _ = ℓ / 4 := by ring
    · refine hA ⟨by rw [mem_posNatSet_iff]; nlinarith, by nlinarith, ?_⟩
      apply hJ' _ ((a : ℤ) * KK P + (kk P' : ℤ) * r)
      have hka : (a : ℝ) = (q : ℝ) * (kk P' : ℝ) + 2 := by rw [ha, hkk P']; push_cast; ring
      have heq : ((a * b : ℕ) : ℝ) * ϑ + δ -
          (((a : ℤ) * KK P + (kk P' : ℤ) * r : ℤ) : ℝ) -
          (2 * (r : ℝ) / (q : ℝ) + δ) = (a : ℝ) * eb := by
        rw [heb]
        push_cast
        rw [hka]
        field_simp
        ring
      rw [heq, abs_mul, Nat.abs_cast]
      have hP : (a : ℝ) ≤ (P : ℝ) := by exact_mod_cast hle
      calc (a : ℝ) * |eb| ≤ (P : ℝ) * |eb| := by gcongr
        _ ≤ (P : ℝ) * (ℓ / (8 * ((P : ℝ) + 1))) := by gcongr
        _ < ℓ / 4 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  set w : ℕ → ℕ := fun n ↦ step^[n] 0
  have hw : ∀ n, w (n + 1) = step (w n) := fun n ↦ Function.iterate_succ_apply' step n 0
  have hwmono : StrictMono w := strictMono_nat_of_lt_succ fun n ↦ by
    rw [hw]
    exact lt_of_le_of_lt (le_max_left _ _) (hmax (w n))
  set z : ℕ → ℕ := fun n ↦ w (n + 1) with hzdef
  have hzmono : StrictMono z := fun i j hij ↦ hwmono (by omega)
  have hzpos : ∀ n, z n ∈ posNatSet := fun n ↦ by
    rw [mem_posNatSet_iff]
    simp only [hzdef, hw, hkk]
    omega
  have hZ : ∀ i j, i < j → z i + z j ∈ A ∧ z i * z j ∈ A := by
    intro i j hij
    have h1 : z i = step (w i) := hw i
    have h2 : z j = step (w j) := hw j
    rw [h1, h2]
    refine hpair (w j) (w i) ?_
    rw [← h1]
    exact hwmono.monotone (by omega)
  have hZ' : ∀ i j, i ≠ j → z i + z j ∈ A ∧ z i * z j ∈ A := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hZ i j h
    · rw [add_comm, mul_comm]
      exact hZ j i h
  refine ⟨⟨Set.range z, ?_, Set.infinite_range_of_injective hzmono.injective, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hzpos n
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hZ' i j fun h ↦ hne (by rw [h])
  refine ⟨Set.range fun n ↦ z (2 * n), Set.range fun n ↦ z (2 * n + 1),
    ?_, ?_,
    Set.infinite_range_of_injective (fun a b h ↦ by have := hzmono.injective h; omega),
    Set.infinite_range_of_injective (fun a b h ↦ by have := hzmono.injective h; omega),
    ?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hzpos _
  · rintro _ ⟨n, rfl⟩
    exact hzpos _
  · rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    have := hzmono.injective hj
    omega
  · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact (hZ' _ _ (by omega)).1
  · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact (hZ' _ _ (by omega)).2

/-- The inhomogeneous Beatty sequence `{⌊n α + γ⌋ : n ∈ ℕ_{≥ 1}}` in `ℤ`. -/
def beattySeq (α γ : ℝ) : Set ℤ :=
  {m : ℤ | ∃ n ∈ posNatSet, ⌊(n : ℝ) * α + γ⌋ = m}

lemma beattySeq_def (α γ : ℝ) :
    beattySeq α γ = {m : ℤ | ∃ n ∈ posNatSet, ⌊(n : ℝ) * α + γ⌋ = m} := by
  unfold beattySeq
  rfl

@[simp, grind =]
lemma mem_beattySeq_iff {α γ : ℝ} {m : ℤ} :
    m ∈ beattySeq α γ ↔ ∃ n ∈ posNatSet, ⌊(n : ℝ) * α + γ⌋ = m := by
  unfold beattySeq
  rfl

/-- Positive-integer trace `{m ∈ posNatSet | (m : ℤ) ∈ beattySeq α γ}` of a Beatty sequence. -/
def beattyPosNatSet (α γ : ℝ) : Set ℕ :=
  {m ∈ posNatSet | (m : ℤ) ∈ beattySeq α γ}

lemma beattyPosNatSet_def (α γ : ℝ) :
    beattyPosNatSet α γ = {m ∈ posNatSet | (m : ℤ) ∈ beattySeq α γ} := by
  unfold beattyPosNatSet
  rfl

@[simp, grind =]
lemma mem_beattyPosNatSet_iff {α γ : ℝ} {m : ℕ} :
    m ∈ beattyPosNatSet α γ ↔ m ∈ posNatSet ∧ (m : ℤ) ∈ beattySeq α γ := by
  unfold beattyPosNatSet
  rfl

private lemma mem_beattySeq_of_lt_one {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m : ℤ}
    (hm : ⌊α + γ⌋ ≤ m) : m ∈ beattySeq α γ := by
  have hex : ∃ n : ℕ, m ≤ ⌊((n : ℝ) + 1) * α + γ⌋ := by
    obtain ⟨n, hn⟩ := exists_nat_gt (((m : ℝ) - γ) / α)
    refine ⟨n, Int.le_floor.2 ?_⟩
    rw [div_lt_iff₀ hα0] at hn
    nlinarith
  classical
  have hn0 := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · refine ⟨1, by simp, le_antisymm ?_ ?_⟩
    · simpa using hm
    · rw [h] at hn0
      simpa using hn0
  · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hlt : ¬ m ≤ ⌊((j : ℝ) + 1) * α + γ⌋ := Nat.find_min hex (by omega)
    rw [hj] at hn0
    push_cast at hn0
    have hstep : ⌊((j : ℝ) + 1 + 1) * α + γ⌋ ≤ ⌊((j : ℝ) + 1) * α + γ⌋ + 1 := by
      rw [← Int.floor_add_one]
      apply Int.floor_mono
      nlinarith
    refine ⟨j + 2, by rw [mem_posNatSet_iff]; omega, ?_⟩
    push_cast
    rw [show ((j : ℝ) + 2) = (j : ℝ) + 1 + 1 by ring]
    omega

/-- For irrational `α > 0` and any `γ ∈ ℝ`, the Beatty sequence `{⌊n α + γ⌋ : n ≥ 1}` contains
`B + C` and `B * C` for disjoint infinite sets `B, C ⊆ posNatSet`. -/
theorem cor_beatty {α : ℝ} (hα : Irrational α) (hα0 : 0 < α) (γ : ℝ) :
    ∃ B C : Set ℕ, B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧ Disjoint B C ∧
      B + C ⊆ beattyPosNatSet α γ ∧ B * C ⊆ beattyPosNatSet α γ ∧
      ((↑) : ℕ → ℤ) '' B + ((↑) : ℕ → ℤ) '' C ⊆ beattySeq α γ ∧
      ((↑) : ℕ → ℤ) '' B * ((↑) : ℕ → ℤ) '' C ⊆ beattySeq α γ := by
  suffices hpos : ∃ B C : Set ℕ, B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
      Disjoint B C ∧ B + C ⊆ beattyPosNatSet α γ ∧ B * C ⊆ beattyPosNatSet α γ by
    obtain ⟨B, C, hBpos, hCpos, hBinf, hCinf, hdisj, hs, hp⟩ := hpos
    refine ⟨B, C, hBpos, hCpos, hBinf, hCinf, hdisj, hs, hp, ?_, ?_⟩
    · rintro _ ⟨_, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
      exact (hs ⟨b, hb, c, hc, rfl⟩).2
    · rintro _ ⟨_, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
      exact (hp ⟨b, hb, c, hc, rfl⟩).2
  rcases lt_or_gt_of_ne hα.ne_one with hα1 | hα1
  · set M : ℕ := ⌊α + γ⌋.toNat + 1 with hM
    have hMpos : 1 ≤ M := by omega
    have hM' : ⌊α + γ⌋ < (M : ℤ) := by
      have hle := Int.self_le_toNat ⌊α + γ⌋
      rw [hM]
      push_cast
      omega
    let B : Set ℕ := Set.range fun k : ℕ ↦ 2 * (k + M)
    let C : Set ℕ := Set.range fun k : ℕ ↦ 2 * (k + M) + 1
    refine ⟨B, C, ?_, ?_,
      Set.infinite_range_of_injective (fun a b (h : 2 * (a + M) = 2 * (b + M)) ↦ by omega),
      Set.infinite_range_of_injective
        (fun a b (h : 2 * (a + M) + 1 = 2 * (b + M) + 1) ↦ by omega),
      ?_, ?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      change 1 ≤ 2 * (k + M)
      omega
    · rintro _ ⟨k, rfl⟩
      change 1 ≤ 2 * (k + M) + 1
      omega
    · rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj : 2 * (j + M) + 1 = 2 * (i + M)⟩
      omega
    · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      change (2 * (i + M)) + (2 * (j + M) + 1) ∈ beattyPosNatSet α γ
      refine ⟨by rw [mem_posNatSet_iff]; omega, mem_beattySeq_of_lt_one hα0 hα1 ?_⟩
      push_cast
      omega
    · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      change (2 * (i + M)) * (2 * (j + M) + 1) ∈ beattyPosNatSet α γ
      have hMle : M ≤ (2 * (i + M)) * (2 * (j + M) + 1) := by nlinarith
      have hMleZ : (M : ℤ) ≤ (((2 * (i + M)) * (2 * (j + M) + 1) : ℕ) : ℤ) := by
        exact_mod_cast hMle
      refine ⟨by rw [mem_posNatSet_iff]; nlinarith, mem_beattySeq_of_lt_one hα0 hα1 ?_⟩
      omega
  · set β := α⁻¹
    have hβ0 : 0 < β := inv_pos.2 hα0
    have hαβ : α * β = 1 := mul_inv_cancel₀ hα0.ne'
    set J : Set UnitAddCircle := (fun y : ℝ ↦ (y : UnitAddCircle)) '' Set.Ioo 0 β
    have hJo : IsOpen J := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
    have hJne : J.Nonempty := ⟨_, ⟨β / 2, ⟨by positivity, by linarith⟩, rfl⟩⟩
    have hA : {m ∈ posNatSet | ⌊γ⌋₊ + 1 ≤ m ∧
        ((((m : ℝ) * (-β) + γ * β : ℝ)) : UnitAddCircle) ∈ J} ⊆ beattyPosNatSet α γ := by
      rintro m ⟨hmpos, hm, hmem⟩
      refine ⟨hmpos, ?_⟩
      obtain ⟨t, ⟨ht0, htβ⟩, ht⟩ := hmem
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 ht)
      rw [zsmul_one] at hk
      have hmγ : γ < (m : ℝ) := by
        have hfl := Nat.lt_floor_add_one γ
        have hmR : ((⌊γ⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        push_cast at hmR
        linarith
      have hn : ((-k : ℤ) : ℝ) = t + ((m : ℝ) - γ) * β := by
        push_cast
        linarith
      have hnpos : 0 < -k := by
        have hposR : (0 : ℝ) < ((-k : ℤ) : ℝ) := by
          rw [hn]
          have hprod : 0 < ((m : ℝ) - γ) * β := mul_pos (by linarith) hβ0
          linarith
        exact_mod_cast hposR
      refine ⟨(-k).toNat, by rw [mem_posNatSet_iff]; omega, ?_⟩
      have hcast : (((-k).toNat : ℕ) : ℝ) = ((-k : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnpos.le]
      rw [hcast, hn, Int.floor_eq_iff]
      have heq : (t + ((m : ℝ) - γ) * β) * α + γ = (m : ℝ) + t * α := by
        linear_combination ((m : ℝ) - γ) * hαβ
      have htα : t * α < 1 := by
        have hlt := mul_lt_mul_of_pos_right htβ hα0
        rw [mul_comm β α, hαβ] at hlt
        exact hlt
      have htα0 : 0 < t * α := mul_pos ht0 hα0
      rw [heq]
      push_cast
      constructor <;> linarith
    obtain ⟨-, B, C, hBpos, hCpos, hB, hC, hdisj, hs, hp⟩ :=
      thm_bohr hα.inv.neg (γ * β) hJo hJne (⌊γ⌋₊ + 1) hA
    exact ⟨B, C, hBpos, hCpos, hB, hC, hdisj, hs, hp⟩

/-! ### 2. The Liouville Function and Prime-Factor Parity -/

section Liouville

open ArithmeticFunction
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

/-- The positive integers `L_+ = {n ∈ posNatSet | Even (Ω n)}` with an even number of prime factors
counted with multiplicity. -/
def liouvilleEvenOmegaSet : Set ℕ :=
  {n ∈ posNatSet | Even (Ω n)}

lemma liouvilleEvenOmegaSet_def :
    liouvilleEvenOmegaSet = {n ∈ posNatSet | Even (Ω n)} := by
  unfold liouvilleEvenOmegaSet
  rfl

@[simp, grind =]
lemma mem_liouvilleEvenOmegaSet_iff {n : ℕ} :
    n ∈ liouvilleEvenOmegaSet ↔ 1 ≤ n ∧ Even (Ω n) := by
  unfold liouvilleEvenOmegaSet
  simp

/-- `L_+` coincides with `{n ∈ posNatSet | liouville n = 1}` (and with `{n : ℕ | liouville n = 1}`,
since `liouville 0 = 0`). -/
theorem liouvilleEvenOmegaSet_eq_liouville_one :
    liouvilleEvenOmegaSet = {n ∈ posNatSet | liouville n = 1} ∧
      liouvilleEvenOmegaSet = {n : ℕ | liouville n = 1} := by
  have hmain : ∀ n : ℕ, (1 ≤ n ∧ Even (Ω n)) ↔ liouville n = 1 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [liouville_apply hn0]
      have hpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      rcases Nat.even_or_odd (Ω n) with hev | hodd
      · simp [hpos, hev, hev.neg_one_pow]
      · have hnot : ¬ Even (Ω n) := Nat.not_even_iff_odd.mpr hodd
        simp [hpos, hnot, hodd.neg_one_pow]
  constructor
  · ext n
    simp only [mem_liouvilleEvenOmegaSet_iff, Set.mem_ofPred_eq, mem_posNatSet_iff]
    exact ⟨fun h ↦ ⟨h.1, (hmain n).mp h⟩, fun h ↦ (hmain n).mpr h.2⟩
  · ext n
    simp only [mem_liouvilleEvenOmegaSet_iff, Set.mem_ofPred_eq]
    exact hmain n

/-- The positive integers `L'_+ = {n ∈ posNatSet | Even (ω n)}` with an even number of distinct
prime factors. -/
def liouvilleEvenDistinctSet : Set ℕ :=
  {n ∈ posNatSet | Even (ω n)}

lemma liouvilleEvenDistinctSet_def :
    liouvilleEvenDistinctSet = {n ∈ posNatSet | Even (ω n)} := by
  unfold liouvilleEvenDistinctSet
  rfl

@[simp, grind =]
lemma mem_liouvilleEvenDistinctSet_iff {n : ℕ} :
    n ∈ liouvilleEvenDistinctSet ↔ 1 ≤ n ∧ Even (ω n) := by
  unfold liouvilleEvenDistinctSet
  simp

private lemma ramsey_pairs_nat {S : Set ℕ} (hS : S.Infinite) (c : ℕ → ℕ → Prop)
    (hc : ∀ a b, c a b → c b a) :
    ∃ x : ℕ → ℕ, Function.Injective x ∧ (∀ n, x n ∈ S) ∧
      ((∀ n m, n ≠ m → c (x n) (x m)) ∨ (∀ n m, n ≠ m → ¬ c (x n) (x m))) := by
  classical
  have key : ∀ T : Set ℕ, T.Infinite → ∃ (b : Bool) (T' : Set ℕ), T'.Infinite ∧
      T' ⊆ T \ {sInf T} ∧ ∀ y ∈ T', (c (sInf T) y ↔ b = true) := by
    intro T hT
    have h := hT.sdiff (Set.finite_singleton (sInf T))
    have hu : T \ {sInf T} = {y | y ∈ T \ {sInf T} ∧ c (sInf T) y} ∪
        {y | y ∈ T \ {sInf T} ∧ ¬ c (sInf T) y} := by
      ext y
      by_cases hy : c (sInf T) y <;> simp [hy]
    rw [hu] at h
    rcases Set.infinite_union.1 h with h1 | h1
    · exact ⟨true, _, h1, fun y hy ↦ hy.1, fun y hy ↦ by simpa using hy.2⟩
    · exact ⟨false, _, h1, fun y hy ↦ hy.1, fun y hy ↦ by simpa using hy.2⟩
  choose b T' hT' hsub hcol using key
  let seq : ℕ → {T : Set ℕ // T.Infinite} := fun n ↦
    Nat.rec (motive := fun _ ↦ {T : Set ℕ // T.Infinite}) ⟨S, hS⟩
      (fun _ T ↦ ⟨T' T.1 T.2, hT' T.1 T.2⟩) n
  set x : ℕ → ℕ := fun n ↦ sInf (seq n).1
  set col : ℕ → Bool := fun n ↦ b (seq n).1 (seq n).2
  have hxmem : ∀ n, x n ∈ (seq n).1 := fun n ↦ Nat.sInf_mem (seq n).2.nonempty
  have hanti : ∀ n k, (seq (n + k)).1 ⊆ (seq n).1 := by
    intro n k
    induction k with
    | zero => exact subset_rfl
    | succ k ih =>
      intro y hy
      exact ih (hsub (seq (n + k)).1 (seq (n + k)).2 hy).1
  have hpair : ∀ n m, n < m → x m ≠ x n ∧ (c (x n) (x m) ↔ col n = true) := by
    intro n m h
    obtain ⟨k, rfl⟩ : ∃ k, m = n + 1 + k := ⟨m - n - 1, by omega⟩
    have hm : x (n + 1 + k) ∈ T' (seq n).1 (seq n).2 := hanti (n + 1) k (hxmem _)
    have h2 := hsub _ _ hm
    exact ⟨fun e ↦ h2.2 (by rw [e]; rfl), hcol _ _ _ hm⟩
  have hinj : Function.Injective x := by
    intro n m h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact (hpair n m h').1 h.symm
    · exact (hpair m n h').1 h
  have hS' : ∀ n, x n ∈ S := fun n ↦ hanti 0 n (by rw [zero_add]; exact hxmem n)
  have hI : {n | col n = true}.Infinite ∨ {n | col n = false}.Infinite := by
    apply Set.infinite_union.1
    have huniv : {n | col n = true} ∪ {n | col n = false} = Set.univ := by
      ext n
      cases col n <;> simp
    rw [huniv]
    exact Set.infinite_univ
  rcases hI with hI | hI
  · refine ⟨x ∘ Nat.nth (fun n ↦ col n = true), hinj.comp (Nat.nth_injective hI),
      fun n ↦ hS' _, Or.inl fun n m hnm ↦ ?_⟩
    have hne : Nat.nth (fun n ↦ col n = true) n ≠ Nat.nth (fun n ↦ col n = true) m :=
      fun h ↦ hnm (Nat.nth_injective hI h)
    simp only [Function.comp]
    rcases lt_or_gt_of_ne hne with h | h
    · exact ((hpair _ _ h).2).2 (Nat.nth_mem_of_infinite hI n)
    · exact hc _ _ (((hpair _ _ h).2).2 (Nat.nth_mem_of_infinite hI m))
  · refine ⟨x ∘ Nat.nth (fun n ↦ col n = false), hinj.comp (Nat.nth_injective hI),
      fun n ↦ hS' _, Or.inr fun n m hnm ↦ ?_⟩
    have hne : Nat.nth (fun n ↦ col n = false) n ≠ Nat.nth (fun n ↦ col n = false) m :=
      fun h ↦ hnm (Nat.nth_injective hI h)
    simp only [Function.comp]
    have hn := Nat.nth_mem_of_infinite hI n
    have hm := Nat.nth_mem_of_infinite hI m
    rcases lt_or_gt_of_ne hne with h | h
    · intro hcxy
      have ht := ((hpair _ _ h).2).1 hcxy
      rw [hn] at ht
      exact Bool.false_ne_true ht
    · intro hcxy
      have ht := ((hpair _ _ h).2).1 (hc _ _ hcxy)
      rw [hm] at ht
      exact Bool.false_ne_true ht

/-- Primes congruent to `5` modulo `6`, used in the Euclid-style + Ramsey proof of
`thm_liouville`. -/
def primesModSixFive : Set ℕ :=
  {p : ℕ | Nat.Prime p ∧ p % 6 = 5}

lemma primesModSixFive_def :
    primesModSixFive = {p : ℕ | Nat.Prime p ∧ p % 6 = 5} := by
  unfold primesModSixFive
  rfl

@[simp, grind =]
lemma mem_primesModSixFive_iff {p : ℕ} :
    p ∈ primesModSixFive ↔ Nat.Prime p ∧ p % 6 = 5 := by
  unfold primesModSixFive
  rfl

private lemma list_prod_mod_six_eq_one : ∀ L : List ℕ, (∀ p ∈ L, p % 6 = 1) → L.prod % 6 = 1
  | [], _ => by simp
  | a :: L, h => by
    have ha : a % 6 = 1 := h a List.mem_cons_self
    have hL : L.prod % 6 = 1 :=
      list_prod_mod_six_eq_one L fun p hp ↦ h p (List.mem_cons_of_mem a hp)
    rw [List.prod_cons, Nat.mul_mod, ha, hL]

/-- Euclid-style proof that infinitely many primes satisfy `p ≡ 5 (mod 6)`. -/
theorem infinite_primesModSixFive : primesModSixFive.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  set M : ℕ := 6 * (N + 1).factorial - 1 with hMdef
  have hfac_pos : 1 ≤ (N + 1).factorial := Nat.factorial_pos (N + 1)
  have hM_mod : M % 6 = 5 := by omega
  have hM_ne : M ≠ 0 := by omega
  have hex : ∃ p ∈ M.primeFactorsList, p % 6 = 5 := by
    by_contra hnone
    push Not at hnone
    have hall1 : ∀ p ∈ M.primeFactorsList, p % 6 = 1 := by
      intro p hp
      have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hp
      have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactorsList hp
      have hnot5 : p % 6 ≠ 5 := hnone p hp
      have hp2 : p ≠ 2 := by
        rintro rfl
        omega
      have hp3 : p ≠ 3 := by
        rintro rfl
        omega
      have hnot2 : ¬ 2 ∣ p :=
        fun h2 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).1 h2).symm
      have hnot3 : ¬ 3 ∣ p :=
        fun h3 ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).1 h3).symm
      omega
    have hprod : M.primeFactorsList.prod = M := Nat.prod_primeFactorsList hM_ne
    have hmod1 : M % 6 = 1 := hprod ▸ list_prod_mod_six_eq_one M.primeFactorsList hall1
    omega
  obtain ⟨p, hp_mem, hp5⟩ := hex
  have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hp_mem
  have hdvdM : p ∣ M := Nat.dvd_of_mem_primeFactorsList hp_mem
  refine ⟨p, ⟨hprime, hp5⟩, ?_⟩
  by_contra hle
  have hdvd_fac : p ∣ (N + 1).factorial := Nat.dvd_factorial hprime.pos (by omega)
  have hdvd6 : p ∣ 6 * (N + 1).factorial := dvd_mul_of_dvd_right hdvd_fac 6
  have h1 : 6 * (N + 1).factorial = M + 1 := by omega
  rw [h1] at hdvd6
  have hdvd1 : p ∣ 1 := (Nat.dvd_add_right hdvdM).1 hdvd6
  exact hprime.not_dvd_one hdvd1

private lemma exists_sum_prod_of_ramsey_primesModSixFive (E : Set ℕ) {d : ℕ} (hd : 1 ≤ d)
    (hprod : ∀ b ∈ primesModSixFive, ∀ c ∈ primesModSixFive, b ≠ c →
      b * c ∈ E ∧ (d * b) * (d * c) ∈ E)
    (hsum : ∀ b ∈ primesModSixFive, ∀ c ∈ primesModSixFive, b ≠ c →
      b + c ∉ E → d * b + d * c ∈ E) :
    ∃ B C : Set ℕ, B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
      B + C ⊆ E ∧ B * C ⊆ E := by
  obtain ⟨x, hxinj, hxS, hx⟩ := ramsey_pairs_nat infinite_primesModSixFive (fun a b ↦ a + b ∈ E)
    (fun a b h ↦ by rwa [add_comm])
  have hpos : ∀ n, 1 ≤ x n := fun n ↦ (hxS n).1.pos
  have hev : Function.Injective fun n : ℕ ↦ 2 * n := fun a b (h : 2 * a = 2 * b) ↦ by omega
  have hod : Function.Injective fun n : ℕ ↦ 2 * n + 1 :=
    fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
  have hB0 : (Set.range fun n ↦ x (2 * n)).Infinite :=
    Set.infinite_range_of_injective (hxinj.comp hev)
  have hC0 : (Set.range fun n ↦ x (2 * n + 1)).Infinite :=
    Set.infinite_range_of_injective (hxinj.comp hod)
  have hne : ∀ i j, x (2 * i) ≠ x (2 * j + 1) := fun i j h ↦ by
    have := hxinj h
    omega
  rcases hx with hx | hx
  · refine ⟨_, _, ?_, ?_, hB0, hC0, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact hpos _
    · rintro _ ⟨n, rfl⟩
      exact hpos _
    · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact hx _ _ (by omega)
    · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact (hprod _ (hxS _) _ (hxS _) (hne i j)).1
  · have hdinj : Function.Injective fun n : ℕ ↦ d * n := fun a b (h : d * a = d * b) ↦
      Nat.eq_of_mul_eq_mul_left (by omega) h
    refine ⟨(fun n ↦ d * n) '' Set.range fun n ↦ x (2 * n),
      (fun n ↦ d * n) '' Set.range fun n ↦ x (2 * n + 1),
      ?_, ?_, hB0.image hdinj.injOn, hC0.image hdinj.injOn, ?_, ?_⟩
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact Nat.mul_pos hd (hpos _)
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact Nat.mul_pos hd (hpos _)
    · rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, _, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
      exact hsum _ (hxS _) _ (hxS _) (hne i j) (hx _ _ (by omega))
    · rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, _, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
      exact (hprod _ (hxS _) _ (hxS _) (hne i j)).2

private lemma omega_two_mul_of_even {s : ℕ} (hs0 : s ≠ 0) (hs : 2 ∣ s) : ω (2 * s) = ω s := by
  rw [cardDistinctFactors_eq_card_primeFactors, cardDistinctFactors_eq_card_primeFactors,
    Nat.primeFactors_mul two_ne_zero hs0, Nat.prime_two.primeFactors]
  congr 1
  refine Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 ?_)
  exact Nat.mem_primeFactors.2 ⟨Nat.prime_two, hs, hs0⟩

private lemma coprime_thirty_six_of_mem_primesModSixFive {p : ℕ} (hp : p ∈ primesModSixFive) :
    Nat.Coprime 36 p := by
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.1).2 fun h ↦ ?_)
  have hle := Nat.le_of_dvd (by norm_num) h
  have h5 := hp.2
  interval_cases p <;> omega

/-- `L_+ = {n ∈ posNatSet | Even (Ω n)}` contains `B + C` and `B * C` for infinite sets
`B, C ⊆ posNatSet`. -/
theorem thm_liouville_evenOmega :
    ∃ B C : Set ℕ, B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
      B + C ⊆ liouvilleEvenOmegaSet ∧ B * C ⊆ liouvilleEvenOmegaSet := by
  refine exists_sum_prod_of_ramsey_primesModSixFive liouvilleEvenOmegaSet (d := 2) (by norm_num)
    ?_ ?_
  · intro b hb c hc _
    have hb0 := hb.1.pos
    have hc0 := hc.1.pos
    refine ⟨⟨Nat.mul_pos hb0 hc0, ?_⟩, ⟨by rw [mem_posNatSet_iff]; nlinarith, ?_⟩⟩
    · rw [cardFactors_mul hb0.ne' hc0.ne', cardFactors_apply_prime hb.1,
        cardFactors_apply_prime hc.1]
      decide
    · rw [cardFactors_mul (by positivity) (by positivity), cardFactors_mul (by norm_num) hb0.ne',
        cardFactors_mul (by norm_num) hc0.ne', cardFactors_apply_prime hb.1,
        cardFactors_apply_prime hc.1, cardFactors_apply_prime Nat.prime_two]
      decide
  · intro b hb c hc _ hbc
    have hs0 : b + c ≠ 0 := by have := hb.1.pos; omega
    refine ⟨by rw [mem_posNatSet_iff]; omega, ?_⟩
    have hodd : ¬ Even (Ω (b + c)) := fun h ↦ hbc ⟨Nat.pos_of_ne_zero hs0, h⟩
    rw [← mul_add, cardFactors_mul two_ne_zero hs0, cardFactors_apply_prime Nat.prime_two]
    rw [Nat.not_even_iff_odd] at hodd
    rw [add_comm]
    exact hodd.add_one

/-- `L'_+ = {n ∈ posNatSet | Even (ω n)}` contains `B + C` and `B * C` for infinite sets
`B, C ⊆ posNatSet`. -/
theorem thm_liouville_evenDistinct :
    ∃ B C : Set ℕ, B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
      B + C ⊆ liouvilleEvenDistinctSet ∧ B * C ⊆ liouvilleEvenDistinctSet := by
  refine exists_sum_prod_of_ramsey_primesModSixFive liouvilleEvenDistinctSet (d := 6)
    (by norm_num) ?_ ?_
  · intro b hb c hc hbc
    have hb0 := hb.1.pos
    have hc0 := hc.1.pos
    have hcop : Nat.Coprime b c := (Nat.coprime_primes hb.1 hc.1).2 hbc
    refine ⟨⟨Nat.mul_pos hb0 hc0, ?_⟩, ⟨by rw [mem_posNatSet_iff]; nlinarith, ?_⟩⟩
    · rw [cardDistinctFactors_mul hcop, cardDistinctFactors_apply_prime hb.1,
        cardDistinctFactors_apply_prime hc.1]
      decide
    · have heq : 6 * b * (6 * c) = 36 * (b * c) := by ring
      have h36 : ω 36 = 2 := by
        rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num, cardDistinctFactors_mul (by decide),
          cardDistinctFactors_apply_prime_pow Nat.prime_two (by norm_num),
          cardDistinctFactors_apply_prime_pow Nat.prime_three (by norm_num)]
      rw [heq, cardDistinctFactors_mul
        (Nat.Coprime.mul_right (coprime_thirty_six_of_mem_primesModSixFive hb)
          (coprime_thirty_six_of_mem_primesModSixFive hc)),
        cardDistinctFactors_mul hcop, cardDistinctFactors_apply_prime hb.1,
        cardDistinctFactors_apply_prime hc.1, h36]
      decide
  · intro b hb c hc _ hbc
    have hb5 := hb.2
    have hc5 := hc.2
    have hs0 : b + c ≠ 0 := by omega
    refine ⟨by rw [mem_posNatSet_iff]; omega, ?_⟩
    have hodd : ¬ Even (ω (b + c)) := fun h ↦ hbc ⟨Nat.pos_of_ne_zero hs0, h⟩
    have h3 : Nat.Coprime 3 (2 * (b + c)) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
    rw [← mul_add, show (6 : ℕ) * (b + c) = 3 * (2 * (b + c)) by ring,
      cardDistinctFactors_mul h3, cardDistinctFactors_apply_prime Nat.prime_three,
      omega_two_mul_of_even hs0 (by omega)]
    rw [Nat.not_even_iff_odd] at hodd
    rw [add_comm]
    exact hodd.add_one

/-- For each `E ∈ {L_+, L'_+}`, there exist infinite sets `B, C ⊆ posNatSet` such that
`B + C ⊆ E` and `B * C ⊆ E`. -/
theorem thm_liouville {E : Set ℕ}
    (hE : E ∈ ({liouvilleEvenOmegaSet, liouvilleEvenDistinctSet} : Set (Set ℕ))) :
    ∃ B C : Set ℕ, B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
      B + C ⊆ E ∧ B * C ⊆ E := by
  rcases hE with rfl | rfl
  · exact thm_liouville_evenOmega
  · exact thm_liouville_evenDistinct

/-- Affirmative resolution of Question §5.1(a): both inhomogeneous irrational Beatty sequences
`{⌊n α + γ⌋ : n ≥ 1}` (`α > 0` irrational, `γ ∈ ℝ`) and positive integers with an even number of
prime factors (counted with or without multiplicity) contain `B + C` and `B * C` for infinite sets
`B, C ⊆ posNatSet`. -/
theorem question_5_1a :
    (∀ (α : ℝ), Irrational α → 0 < α → ∀ γ : ℝ,
      ∃ B C : Set ℕ, B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
        ((↑) : ℕ → ℤ) '' B + ((↑) : ℕ → ℤ) '' C ⊆ beattySeq α γ ∧
        ((↑) : ℕ → ℤ) '' B * ((↑) : ℕ → ℤ) '' C ⊆ beattySeq α γ) ∧
    (∀ E ∈ ({liouvilleEvenOmegaSet, liouvilleEvenDistinctSet} : Set (Set ℕ)),
      ∃ B C : Set ℕ, B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
        B + C ⊆ E ∧ B * C ⊆ E) :=
  ⟨fun _ hα hα0 γ ↦
    let ⟨B, C, hBp, hCp, hBi, hCi, _, _, _, hs, hp⟩ := cor_beatty hα hα0 γ
    ⟨B, C, hBp, hCp, hBi, hCi, hs, hp⟩,
    fun _ hE ↦ thm_liouville hE⟩

end Liouville

/-! ### 3. Finite Abelian Group Generalization via Hindman's Theorem -/

section FiniteGroup

private lemma map_one_of_pos_mul {G : Type*} [Group G] {f : ℕ → G}
    (hf : ∀ m ∈ posNatSet, ∀ n ∈ posNatSet, f (m * n) = f m * f n) :
    f 1 = 1 := by
  have h1 : f (1 * 1) = f 1 * f 1 := hf 1 (by simp) 1 (by simp)
  rw [mul_one] at h1
  exact mul_left_cancel (h1.symm.trans (mul_one (f 1)).symm)

private lemma map_pow_of_pos_mul {G : Type*} [Group G] {f : ℕ → G}
    (hf : ∀ m ∈ posNatSet, ∀ n ∈ posNatSet, f (m * n) = f m * f n) {a : ℕ} (ha : a ∈ posNatSet) :
    ∀ k : ℕ, a ^ k ∈ posNatSet ∧ f (a ^ k) = (f a) ^ k
  | 0 => ⟨by simp, by simp [map_one_of_pos_mul hf]⟩
  | k + 1 => by
    obtain ⟨hpk, hfk⟩ := map_pow_of_pos_mul hf ha k
    refine ⟨by rw [mem_posNatSet_iff] at ha hpk ⊢; exact Nat.mul_pos hpk ha, ?_⟩
    rw [pow_succ, hf (a ^ k) hpk a ha, hfk, pow_succ]

private lemma exists_pos_map_eq_inv {G : Type*} [Group G] [Finite G] {f : ℕ → G}
    (hf : ∀ m ∈ posNatSet, ∀ n ∈ posNatSet, f (m * n) = f m * f n) {a : ℕ} (ha : a ∈ posNatSet) :
    ∃ d ∈ posNatSet, f d = (f a)⁻¹ := by
  have hfin : IsOfFinOrder (f a) := isOfFinOrder_of_finite (f a)
  have hord_pos : 0 < orderOf (f a) := hfin.orderOf_pos
  obtain ⟨hd_pos, hdf⟩ := map_pow_of_pos_mul hf ha (orderOf (f a) - 1)
  refine ⟨a ^ (orderOf (f a) - 1), hd_pos, ?_⟩
  apply mul_right_cancel (b := f a)
  rw [hdf, inv_mul_cancel, ← pow_succ, Nat.sub_add_cancel hord_pos, pow_orderOf_eq_one]

private lemma exists_strictMono_fp_stream (a : Stream' (Multiplicative ℕ+)) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ (∀ i, z i ∈ posNatSet) ∧
      (∀ i, ∃ m : Multiplicative ℕ+, (Multiplicative.toAdd m).val = z i ∧ Hindman.FP a m) ∧
      (∀ i j, i ≠ j →
        ∃ m : Multiplicative ℕ+, (Multiplicative.toAdd m).val = z i + z j ∧ Hindman.FP a m) := by
  let v : ℕ → ℕ := fun i ↦ (Multiplicative.toAdd (a.get i)).val
  have hv_pos : ∀ i, 1 ≤ v i := fun i ↦ (Multiplicative.toAdd (a.get i)).pos
  by_cases hinf : (Set.range v).Infinite
  · have hstep : ∀ P : ℕ × ℕ, ∃ j : ℕ, P.1 < j ∧ P.2 < v j := by
      intro ⟨idx, bnd⟩
      have hfin : (Set.Iic bnd ∪ v '' Set.Iic idx).Finite :=
        (Set.finite_Iic bnd).union ((Set.finite_Iic idx).image v)
      obtain ⟨y, ⟨j, rfl⟩, hy_not⟩ := (hinf.sdiff hfin).nonempty
      refine ⟨j, ?_, ?_⟩
      · by_contra hle
        exact hy_not (Or.inr ⟨j, by simpa using not_lt.1 hle, rfl⟩)
      · by_contra hle
        exact hy_not (Or.inl (by simpa using not_lt.1 hle))
    choose nextIdx hnext_idx hnext_val using hstep
    let pairSeq : ℕ → ℕ × ℕ := fun n ↦
      Nat.rec (nextIdx (0, 0), v (nextIdx (0, 0)))
        (fun _ P ↦ (nextIdx P, v (nextIdx P))) n
    have hval_eq : ∀ n, (pairSeq n).2 = v (pairSeq n).1 := by
      intro n
      cases n <;> rfl
    have hidx_lt : ∀ n, (pairSeq n).1 < (pairSeq (n + 1)).1 := fun n ↦ hnext_idx (pairSeq n)
    have hval_lt : ∀ n, (pairSeq n).2 < (pairSeq (n + 1)).2 := fun n ↦ hnext_val (pairSeq n)
    have hidx_mono : StrictMono (fun n ↦ (pairSeq n).1) := strictMono_nat_of_lt_succ hidx_lt
    have hval_mono : StrictMono (fun n ↦ (pairSeq n).2) := strictMono_nat_of_lt_succ hval_lt
    refine ⟨fun n ↦ (pairSeq n).2, hval_mono, fun n ↦ ?_, fun n ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [mem_posNatSet_iff]
      dsimp only
      rw [hval_eq]
      exact hv_pos _
    · exact ⟨a.get (pairSeq n).1, (hval_eq n).symm, Hindman.FP.singleton a (pairSeq n).1⟩
    · have hmul : ∀ p q, p < q →
          ∃ m : Multiplicative ℕ+,
            (Multiplicative.toAdd m).val = (pairSeq p).2 + (pairSeq q).2 ∧ Hindman.FP a m := by
        intro p q hpq
        refine ⟨a.get (pairSeq p).1 * a.get (pairSeq q).1, ?_,
          Hindman.FP.mul_two a (pairSeq p).1 (pairSeq q).1 (hidx_mono hpq)⟩
        rw [hval_eq p, hval_eq q, toAdd_mul]
        rfl
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hmul i j hlt
      · obtain ⟨m, hm_eq, hm_fp⟩ := hmul j i hgt
        exact ⟨m, by dsimp only; omega, hm_fp⟩
  · have hfin : (Set.range v).Finite := Set.not_infinite.1 hinf
    have huniv : (⋃ y ∈ Set.range v, {i : ℕ | v i = y}) = Set.univ := by
      ext i
      simp
    have hex_inf : ∃ y ∈ Set.range v, {i : ℕ | v i = y}.Infinite := by
      by_contra hall_fin
      push Not at hall_fin
      have hfin_u : (⋃ y ∈ Set.range v, {i : ℕ | v i = y}).Finite := hfin.biUnion hall_fin
      rw [huniv] at hfin_u
      exact Set.infinite_univ hfin_u
    obtain ⟨x₀, ⟨i₀, rfl⟩, hI_inf⟩ := hex_inf
    set p₀ : ℕ+ := Multiplicative.toAdd (a.get i₀)
    have hI_p : {i : ℕ | a.get i = Multiplicative.ofAdd p₀}.Infinite := by
      refine Set.Infinite.mono (fun i hi ↦ ?_) hI_inf
      change a.get i = Multiplicative.ofAdd p₀
      apply Multiplicative.toAdd.injective
      exact Subtype.ext hi
    have hmult : ∀ k : ℕ, ∃ m : Multiplicative ℕ+,
        (Multiplicative.toAdd m).val = (k + 1) * p₀.val ∧ Hindman.FP a m := by
      intro k
      induction k with
      | zero =>
        exact ⟨a.get i₀, by simp [p₀], Hindman.FP.singleton a i₀⟩
      | succ k ih =>
        obtain ⟨m, hm_val, hm_fp⟩ := ih
        obtain ⟨N, hN⟩ := Hindman.FP.mul hm_fp
        obtain ⟨j, hj_mem, hj_gt⟩ := hI_p.exists_gt N
        have hdrop : (a.drop N).get (j - N) = Multiplicative.ofAdd p₀ := by
          rw [Stream'.get_drop, show N + (j - N) = j by omega]
          exact hj_mem
        have hfp_drop : Hindman.FP (a.drop N) (Multiplicative.ofAdd p₀) := by
          rw [← hdrop]
          exact Hindman.FP.singleton (a.drop N) (j - N)
        refine ⟨m * Multiplicative.ofAdd p₀, ?_, hN _ hfp_drop⟩
        change (Multiplicative.toAdd m + p₀).val = (k + 1 + 1) * p₀.val
        rw [PNat.add_coe, hm_val]
        ring
    let z : ℕ → ℕ := fun i ↦ 2 ^ (i + 1) * p₀.val
    have hz_mono : StrictMono z := by
      intro i j hij
      dsimp only [z]
      exact Nat.mul_lt_mul_of_pos_right
        (Nat.pow_lt_pow_right (by norm_num) (by omega)) p₀.pos
    refine ⟨z, hz_mono, fun i ↦ ?_, fun i ↦ ?_, fun i j _ ↦ ?_⟩
    · rw [mem_posNatSet_iff]
      dsimp only [z]
      exact Nat.mul_pos (by positivity) p₀.pos
    · obtain ⟨m, hm_val, hm_fp⟩ := hmult (2 ^ (i + 1) - 1)
      have hpow_pos : 1 ≤ 2 ^ (i + 1) := Nat.one_le_two_pow
      rw [Nat.sub_add_cancel hpow_pos] at hm_val
      exact ⟨m, hm_val, hm_fp⟩
    · obtain ⟨m, hm_val, hm_fp⟩ := hmult (2 ^ (i + 1) + 2 ^ (j + 1) - 1)
      have hpow_pos : 1 ≤ 2 ^ (i + 1) + 2 ^ (j + 1) :=
        Nat.le_add_right_of_le Nat.one_le_two_pow
      rw [Nat.sub_add_cancel hpow_pos] at hm_val
      exact ⟨m, by dsimp only [z]; rw [hm_val]; ring, hm_fp⟩

/-- For every finite commutative group `G` and completely multiplicative map `f : ℕ → G` on
`posNatSet` (`f (m * n) = f m * f n` for all `m, n ≥ 1`), there exist disjoint infinite sets
`B, C ⊆ posNatSet` such that `f (b + c) = 1` and `f (b * c) = 1` for all `b ∈ B` and `c ∈ C`. -/
theorem prop_finitegroup {G : Type*} [CommGroup G] [Finite G] (f : ℕ → G)
    (hf : ∀ m ∈ posNatSet, ∀ n ∈ posNatSet, f (m * n) = f m * f n) :
    ∃ B C : Set ℕ, B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧ Disjoint B C ∧
      ∀ b ∈ B, ∀ c ∈ C, f (b + c) = 1 ∧ f (b * c) = 1 := by
  let cover : Set (Set (Multiplicative ℕ+)) :=
    Set.range fun g : G ↦ {m : Multiplicative ℕ+ | f (Multiplicative.toAdd m).val = g}
  have hcov_fin : cover.Finite := Set.finite_range _
  have hcov_top : (⊤ : Set (Multiplicative ℕ+)) ⊆ ⋃₀ cover := by
    intro m _
    exact ⟨{x | f (Multiplicative.toAdd x).val = f (Multiplicative.toAdd m).val},
      ⟨f (Multiplicative.toAdd m).val, rfl⟩, rfl⟩
  have : Nonempty (Multiplicative ℕ+) := ⟨Multiplicative.ofAdd 1⟩
  obtain ⟨cSet, ⟨h, rfl⟩, a, ha_fp⟩ := Hindman.exists_FP_of_finite_cover cover hcov_fin hcov_top
  obtain ⟨z, hz_mono, hz_pos, hz_single, hz_pair⟩ := exists_strictMono_fp_stream a
  have hfz_single : ∀ i, f (z i) = h := by
    intro i
    obtain ⟨m, hm_eq, hm_fp⟩ := hz_single i
    rw [← hm_eq]
    exact ha_fp m hm_fp
  have hfz_pair : ∀ i j, i ≠ j → f (z i + z j) = h := by
    intro i j hij
    obtain ⟨m, hm_eq, hm_fp⟩ := hz_pair i j hij
    rw [← hm_eq]
    exact ha_fp m hm_fp
  obtain ⟨d, hd_pos, hfd⟩ := exists_pos_map_eq_inv hf (hz_pos 0)
  rw [hfz_single 0] at hfd
  have hdinj : Function.Injective fun n : ℕ ↦ d * n := fun x y (hxy : d * x = d * y) ↦
    Nat.eq_of_mul_eq_mul_left (by rw [mem_posNatSet_iff] at hd_pos; omega) hxy
  let B₀ : Set ℕ := Set.range fun k : ℕ ↦ z (2 * k)
  let C₀ : Set ℕ := Set.range fun k : ℕ ↦ z (2 * k + 1)
  have hB₀_inf : B₀.Infinite :=
    Set.infinite_range_of_injective (fun x y hxy ↦ by have := hz_mono.injective hxy; omega)
  have hC₀_inf : C₀.Infinite :=
    Set.infinite_range_of_injective (fun x y hxy ↦ by have := hz_mono.injective hxy; omega)
  refine ⟨(fun n ↦ d * n) '' B₀, (fun n ↦ d * n) '' C₀,
    ?_, ?_, hB₀_inf.image hdinj.injOn, hC₀_inf.image hdinj.injOn, ?_, ?_⟩
  · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact Nat.mul_pos hd_pos (hz_pos (2 * k))
  · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact Nat.mul_pos hd_pos (hz_pos (2 * k + 1))
  · rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ ⟨_, ⟨j, rfl⟩, hmul_eq⟩
    have := hz_mono.injective (hdinj hmul_eq)
    omega
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ _ ⟨_, ⟨j, rfl⟩, rfl⟩
    have hzi : z (2 * i) ∈ posNatSet := hz_pos (2 * i)
    have hzj : z (2 * j + 1) ∈ posNatSet := hz_pos (2 * j + 1)
    have hsum_pos : z (2 * i) + z (2 * j + 1) ∈ posNatSet :=
      Nat.le_add_right_of_le hzi
    constructor
    · rw [← mul_add, hf d hd_pos _ hsum_pos, hfd, hfz_pair (2 * i) (2 * j + 1) (by omega),
        inv_mul_cancel]
    · have hdb : d * z (2 * i) ∈ posNatSet := Nat.mul_pos hd_pos hzi
      have hdc : d * z (2 * j + 1) ∈ posNatSet := Nat.mul_pos hd_pos hzj
      rw [hf _ hdb _ hdc, hf d hd_pos _ hzi, hf d hd_pos _ hzj, hfd, hfz_single (2 * i),
        hfz_single (2 * j + 1), inv_mul_cancel, one_mul]

/-- Application of `prop_finitegroup` to `G = Multiplicative (ZMod k)`: for every `k ≥ 1` (in
particular every `k ≥ 2`), `{n ∈ posNatSet | Ω n % k = 0}` contains `B + C` and `B * C` for
disjoint infinite sets `B, C ⊆ posNatSet`. -/
theorem cor_cardFactors_mod {k : ℕ} (hk : 1 ≤ k) :
    ∃ B C : Set ℕ, B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧ Disjoint B C ∧
      B + C ⊆ {n ∈ posNatSet | ArithmeticFunction.cardFactors n % k = 0} ∧
      B * C ⊆ {n ∈ posNatSet | ArithmeticFunction.cardFactors n % k = 0} := by
  have : NeZero k := ⟨by omega⟩
  let f : ℕ → Multiplicative (ZMod k) :=
    fun n ↦ Multiplicative.ofAdd ((ArithmeticFunction.cardFactors n : ℕ) : ZMod k)
  have hf : ∀ m ∈ posNatSet, ∀ n ∈ posNatSet, f (m * n) = f m * f n := by
    intro m hm n hn
    have hm0 : m ≠ 0 := Nat.ne_of_gt hm
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    simp only [f, ArithmeticFunction.cardFactors_mul hm0 hn0, Nat.cast_add, ofAdd_add]
  obtain ⟨B, C, hBp, hCp, hBi, hCi, hdisj, hBC⟩ := prop_finitegroup f hf
  have hmod : ∀ n : ℕ, f n = 1 ↔ ArithmeticFunction.cardFactors n % k = 0 := by
    intro n
    simp only [f, ofAdd_eq_one, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_iff_mod_eq_zero
  refine ⟨B, C, hBp, hCp, hBi, hCi, hdisj, ?_, ?_⟩
  · rintro _ ⟨b, hb, c, hc, rfl⟩
    exact ⟨Nat.le_add_right_of_le (hBp hb), (hmod (b + c)).1 (hBC b hb c hc).1⟩
  · rintro _ ⟨b, hb, c, hc, rfl⟩
    exact ⟨Nat.mul_pos (hBp hb) (hCp hc), (hmod (b * c)).1 (hBC b hb c hc).2⟩

end FiniteGroup

end Papers.arxiv_2610_39637

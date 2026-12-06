module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanghoon Kwon, "Exact renewal laws for
   minimal common-denominator profiles in simultaneous Laurent-series approximation",
   arXiv:2608.06299 (v1), https://arxiv.org/abs/2608.06299. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.LaurentSeries.ContinuedFractionAlg
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2608_06299.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# Exact Profile–Complexity Dualities, Coordinate Shear, and Marked-Profile Examples

This module establishes the deterministic dualities between minimal common-denominator profiles
and multisequence joint linear complexity, the coordinate shear and asymptotic slope transfer,
exact record-slack duality, and the explicit marked-profile computation over $\mathbb{F}_2$,
adapted from Sanghoon Kwon, *Exact Renewal Laws for Minimal Common-Denominator Profiles in
Simultaneous Laurent-Series Approximation* (`arXiv:2608.06299v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Zero-prefix convention and exact-degree kernel indexing**: `jointLinComplexity_eq_zero_iff`,
  `jointLinComplexity_mono`, `nonempty_hankelKernel_exactDeg`,
  `sInf_hankelKernel_exactDeg_eq_add_one`, `jointLinComplexity_eq_sInf_hankelKernel_exactDeg`,
  `counterexampleSeriesZModTwo`, and `inline_kernel_min_counterexample`.
- **Profile correspondence, coordinate shear, and slope transfer**: `profile_correspondence`,
  `jointLinComplexity_stopHorizon`, `profileShear`, `profileShear_minDenomLen`,
  `tendsto_minDenomLen_div_of_tendsto_jointLinComplexity`, and
  `tendsto_bestDepth_div_of_tendsto_minDenomLen`.
- **Exact record-slack duality**: `nonempty_jointLinComplexity_eligible`,
  `finite_jointLinComplexity_eligible`, `nonempty_recordDualityImage`,
  `bddAbove_recordDualityImage`, `record_duality`, and `profile_complexity_dualities`.
- **Explicit marked-profile calculation over $\mathbb{F}_2$**: `example_marked_profile_zmodTwo`,
  `markedProfileWitnessZModTwo`, and `markedProfileWitnessZModTwo_profile`.

## Source correspondence (`arXiv:2608.06299v1`)

- Proposition 1.4 (`\label{prop:intro-dualities}`): `profile_complexity_dualities`.
- Example 4.7 (`\label{ex:marked-profile}`): `example_marked_profile_zmodTwo`,
  `markedProfileWitnessZModTwo`, and `markedProfileWitnessZModTwo_profile`.
- Section 6 (`\label{sec:joint}`): zero-prefix convention (`jointLinComplexity_eq_zero_iff`),
  exact-degree kernel indexing (`jointLinComplexity_eq_sInf_hankelKernel_exactDeg`), irrational
  counterexample to unguarded kernel-minimum indexing (`inline_kernel_min_counterexample`),
  Proposition 6.1 (`profile_correspondence`, `jointLinComplexity_stopHorizon`), Figure 3
  coordinate shear (`profileShear`, `profileShear_minDenomLen`), deterministic slope transfer
  (`tendsto_minDenomLen_div_of_tendsto_jointLinComplexity`,
  `tendsto_bestDepth_div_of_tendsto_minDenomLen`), and Proposition 6.2 (`record_duality`).
-/

public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2608_06299

section ZeroPrefixAndKernelIndexing

variable {F : Type*} [Field F] {r : ℕ}

/-- Zero-prefix convention: $\mathcal{L}_r(N) = 0$ if and only if the first $N$ negative-power
coefficient vectors vanish. -/
theorem jointLinComplexity_eq_zero_iff (α : Fin r → LaurentSeries F) (N : ℕ) :
    jointLinComplexity α N = 0 ↔
      ∀ i : Fin r, ∀ j : ℕ, 1 ≤ j → j ≤ N → (α i).coeff (j : ℤ) = 0 := by
  rw [← Nat.le_zero, jointLinComplexity_le_iff]
  constructor
  · rintro ⟨k, hk, Q, hQ0, hdeg, hcc⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (le_trans hk (min_le_left _ _))
    subst hk0
    have hc0 : Q.coeff 0 ≠ 0 := by
      intro h0
      apply hQ0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_zero]
    have hQ_eq : Q = Q.coeff 0 • (1 : Polynomial F) := by
      rw [Polynomial.smul_eq_C_mul, mul_one, ← Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    rw [Nat.sub_zero, hQ_eq, commonCancelDepth_smul α hc0, coe_le_commonCancelDepth_iff] at hcc
    intro i j hj1 hjN
    have hi := hcc i
    rw [map_one, one_mul, coe_le_cancelLen_iff] at hi
    exact hi j hj1 hjN
  · intro hzero
    refine ⟨0, Nat.zero_le _, 1, one_ne_zero, Polynomial.natDegree_one, ?_⟩
    rw [Nat.sub_zero, coe_le_commonCancelDepth_iff]
    intro i
    rw [map_one, one_mul, coe_le_cancelLen_iff]
    exact hzero i
/-- Monotonicity of the joint linear complexity profile $N \mapsto \mathcal{L}_r(N)$. -/
theorem jointLinComplexity_mono (α : Fin r → LaurentSeries F) :
    Monotone (jointLinComplexity α) := by
  intro N₁ N₂ hle
  by_cases hℓ : N₁ ≤ jointLinComplexity α N₂
  · exact le_trans (jointLinComplexity_le α N₁) hℓ
  · obtain ⟨Q, hQ0, hdeg, hcc⟩ := exists_mem_jointLinComplexity α N₂
    refine jointLinComplexity_le_of_exists (by omega) hQ0 hdeg (le_trans ?_ hcc)
    exact Nat.cast_le.mpr (by omega)
/-- For every horizon $N$, there is a length $1 \le d \le N + 1$ whose stacked Hankel kernel
$\mathcal{K}_d^{(r)}(N + 1 - d)$ contains a nonzero polynomial of exact degree $d - 1$. -/
theorem nonempty_hankelKernel_exactDeg (α : Fin r → LaurentSeries F) (N : ℕ) :
    {d : ℕ | 1 ≤ d ∧ d ≤ N + 1 ∧
      ∃ Q ∈ hankelKernel α (N + 1 - d) d, Q ≠ 0 ∧ Q.natDegree = d - 1}.Nonempty := by
  obtain ⟨Q, hQ0, hdeg, hcc⟩ := exists_mem_jointLinComplexity α N
  have hle : jointLinComplexity α N ≤ N := jointLinComplexity_le α N
  refine ⟨jointLinComplexity α N + 1, by omega, by omega, Q, ?_, hQ0, by omega⟩
  rw [mem_hankelKernel_iff_commonCancelDepth_of_ne_zero hQ0 (by rw [denomLen_apply, hdeg])]
  simpa [show N + 1 - (jointLinComplexity α N + 1) = N - jointLinComplexity α N by omega]
    using hcc
/-- The least length $d$ at which $\mathcal{K}_d^{(r)}(N + 1 - d)$ contains a polynomial of exact
degree $d - 1$ equals $\mathcal{L}_r(N) + 1$. -/
theorem sInf_hankelKernel_exactDeg_eq_add_one (α : Fin r → LaurentSeries F) (N : ℕ) :
    sInf {d : ℕ | 1 ≤ d ∧ d ≤ N + 1 ∧
      ∃ Q ∈ hankelKernel α (N + 1 - d) d, Q ≠ 0 ∧ Q.natDegree = d - 1} =
        jointLinComplexity α N + 1 := by
  set S := {d : ℕ | 1 ≤ d ∧ d ≤ N + 1 ∧
    ∃ Q ∈ hankelKernel α (N + 1 - d) d, Q ≠ 0 ∧ Q.natDegree = d - 1}
  have hmem : jointLinComplexity α N + 1 ∈ S := by
    obtain ⟨Q, hQ0, hdeg, hcc⟩ := exists_mem_jointLinComplexity α N
    have hle := jointLinComplexity_le α N
    refine ⟨by omega, by omega, Q, ?_, hQ0, by omega⟩
    rw [mem_hankelKernel_iff_commonCancelDepth_of_ne_zero hQ0 (by rw [denomLen_apply, hdeg])]
    simpa [show N + 1 - (jointLinComplexity α N + 1) = N - jointLinComplexity α N by omega]
      using hcc
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro d ⟨hd1, hdN, Q, hQker, hQ0, hdeg⟩
  have hcc := (mem_hankelKernel_iff_degreeLT_and_commonCancelDepth.mp hQker).2
  have hle_jlc : jointLinComplexity α N ≤ d - 1 := by
    refine jointLinComplexity_le_of_exists (by omega) hQ0 hdeg ?_
    simpa [show N - (d - 1) = N + 1 - d by omega] using hcc
  omega
/-- Repaired exact-degree kernel indexing formula for $\mathcal{L}_r(N)$. -/
theorem jointLinComplexity_eq_sInf_hankelKernel_exactDeg (α : Fin r → LaurentSeries F) (N : ℕ) :
    jointLinComplexity α N =
      sInf {d : ℕ | 1 ≤ d ∧ d ≤ N + 1 ∧
        ∃ Q ∈ hankelKernel α (N + 1 - d) d, Q ≠ 0 ∧ Q.natDegree = d - 1} - 1 := by
  rw [sInf_hankelKernel_exactDeg_eq_add_one]; omega
/-- Image-infimum form of the exact-degree kernel indexing formula for $\mathcal{L}_r(N)$. -/
theorem jointLinComplexity_eq_sInf_image_hankelKernel_exactDeg (α : Fin r → LaurentSeries F)
    (N : ℕ) :
    jointLinComplexity α N =
      sInf ((fun d : ℕ ↦ d - 1) '' {d : ℕ | 1 ≤ d ∧ d ≤ N + 1 ∧
        ∃ Q ∈ hankelKernel α (N + 1 - d) d, Q ≠ 0 ∧ Q.natDegree = d - 1}) := by
  set S := {d : ℕ | 1 ≤ d ∧ d ≤ N + 1 ∧
    ∃ Q ∈ hankelKernel α (N + 1 - d) d, Q ≠ 0 ∧ Q.natDegree = d - 1}
  have hmem : jointLinComplexity α N + 1 ∈ S := by
    rw [← sInf_hankelKernel_exactDeg_eq_add_one α N]
    exact Nat.sInf_mem (nonempty_hankelKernel_exactDeg α N)
  symm
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le ⟨jointLinComplexity α N + 1, hmem, Nat.add_sub_cancel _ _⟩
  · refine le_csInf
        ⟨jointLinComplexity α N, jointLinComplexity α N + 1, hmem, Nat.add_sub_cancel _ _⟩ ?_
    rintro _ ⟨d, hd, rfl⟩
    have hle : jointLinComplexity α N + 1 ≤ d := by
      rw [← sInf_hankelKernel_exactDeg_eq_add_one α N]
      exact Nat.sInf_le hd
    dsimp; omega
/-- If at least one coordinate of $\alpha$ is irrational over $F(t)$, then no nonzero polynomial
has infinite common cancellation depth. -/
theorem commonCancelDepth_ne_top_of_irrational {α : Fin r → LaurentSeries F} (i : Fin r)
    (hirr : α i ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) {Q : Polynomial F}
    (hQ0 : Q ≠ 0) : commonCancelDepth α Q ≠ ⊤ := by
  intro htop
  have hci : cancelLen (LaurentSeries.polyAtInf Q * α i) = ⊤ := by
    apply top_unique
    rw [← htop, commonCancelDepth_def]
    exact Finset.inf_le (Finset.mem_univ i)
  rw [cancelLen_eq_top_iff] at hci
  have hsub : LaurentSeries.polyAtInf Q * α i -
      LaurentSeries.polyAtInf (LaurentSeries.polyPartAtInf (LaurentSeries.polyAtInf Q * α i)) =
      0 := by
    rw [← LaurentSeries.cfRem_eq_sub_polyAtInf, LaurentSeries.cfRem_zero, hci]
  set P := LaurentSeries.polyPartAtInf (LaurentSeries.polyAtInf Q * α i)
  have hmul : LaurentSeries.polyAtInf Q * α i = LaurentSeries.polyAtInf P :=
    sub_eq_zero.mp hsub
  have hQ_ne : LaurentSeries.polyAtInf Q ≠ 0 :=
    mt LaurentSeries.polyAtInf_eq_zero_iff.mp hQ0
  apply hirr
  refine ⟨algebraMap (Polynomial F) (RatFunc F) P / algebraMap (Polynomial F) (RatFunc F) Q, ?_⟩
  rw [LaurentSeries.ratFuncAtInf_div, ← hmul, mul_div_cancel_left₀ _ hQ_ne]
/-- Partial-quotient sequence $a_0 = 0$, $a_1 = t^2$, $a_{m+2} = t$ over $\mathbb{F}_2$. -/
noncomputable def counterexampleCFSeqZModTwo : ℕ → Polynomial (ZMod 2)
  | 0 => 0
  | 1 => Polynomial.X ^ 2
  | _ + 2 => Polynomial.X
/-- Initial partial quotient $a_0 = 0$ of `counterexampleCFSeqZModTwo`. -/
@[simp, grind =] theorem counterexampleCFSeqZModTwo_zero :
    counterexampleCFSeqZModTwo 0 = 0 := by rfl
/-- First partial quotient $a_1 = t^2$ of `counterexampleCFSeqZModTwo`. -/
@[simp, grind =] theorem counterexampleCFSeqZModTwo_one :
    counterexampleCFSeqZModTwo 1 = Polynomial.X ^ 2 := by rfl
/-- Tail partial quotients $a_{m+2} = t$ of `counterexampleCFSeqZModTwo`. -/
@[simp, grind =] theorem counterexampleCFSeqZModTwo_add_two (m : ℕ) :
    counterexampleCFSeqZModTwo (m + 2) = Polynomial.X := by rfl
/-- Explicit irrational fractional Laurent series $[0; t^2, t, t, \dots] \in
\mathbb{F}_2(\!(t^{-1})\!)$ separating exact-degree recurrence complexity from unguarded
kernel-nonvanishing indexing. -/
noncomputable def counterexampleSeriesZModTwo : LaurentSeries (ZMod 2) :=
  LaurentSeries.cfLimit counterexampleCFSeqZModTwo
/-- Definitional formula for `counterexampleSeriesZModTwo`. -/
theorem counterexampleSeriesZModTwo_def :
    counterexampleSeriesZModTwo = LaurentSeries.cfLimit counterexampleCFSeqZModTwo := by rfl
private theorem counterexampleCFSeqZModTwo_deg :
    ∀ n ≥ 1, 1 ≤ (counterexampleCFSeqZModTwo n).natDegree := by
  intro n hn
  match n with
  | 0 => omega
  | 1 => simp
  | m + 2 => simp
private theorem coeff_counterexampleSeriesZModTwo_lt_five {k : ℤ} (hk : k < 5) :
    counterexampleSeriesZModTwo.coeff k =
      (HahnSeries.single (2 : ℤ) (1 : ZMod 2)).coeff k := by
  have ha := counterexampleCFSeqZModTwo_deg
  have hdeg1 : (LaurentSeries.cfDen counterexampleCFSeqZModTwo 1).natDegree = 2 := by simp
  have hdeg2 : (LaurentSeries.cfDen counterexampleCFSeqZModTwo (1 + 1)).natDegree = 3 := by
    rw [LaurentSeries.natDegree_cfDen_succ ha 1, hdeg1, counterexampleCFSeqZModTwo_add_two,
      Polynomial.natDegree_X]
  rw [counterexampleSeriesZModTwo_def,
    LaurentSeries.coeff_cfLimit_eq_coeff_cfConv ha 1 (by omega)]
  have hconv : LaurentSeries.cfConv counterexampleCFSeqZModTwo 1 =
      HahnSeries.single (2 : ℤ) (1 : ZMod 2) := by
    rw [LaurentSeries.cfConv_def, LaurentSeries.cfNum_one, LaurentSeries.cfDen_one,
      counterexampleCFSeqZModTwo_zero, counterexampleCFSeqZModTwo_one, zero_mul, zero_add,
      map_one, map_pow, LaurentSeries.polyAtInf_X]
    have hmul : HahnSeries.single (2 : ℤ) (1 : ZMod 2) *
        (HahnSeries.single (-1 : ℤ) (1 : ZMod 2)) ^ 2 = 1 := by
      rw [sq, ← mul_assoc, HahnSeries.single_mul_single, one_mul,
        show (2 : ℤ) + -1 = 1 by omega, HahnSeries.single_mul_single, one_mul,
        show (1 : ℤ) + -1 = 0 by omega, HahnSeries.single_zero_one]
    exact div_eq_of_eq_mul (fun h0 ↦ one_ne_zero (by rw [← hmul, h0, mul_zero])) hmul.symm
  rw [hconv]
/-- Concrete irrational series in $\mathfrak{p} \subset \mathbb{F}_2(\!(t^{-1})\!)$ for which
$\mathcal{L}_1(2) = 2$ while $\min \{d - 1 : 1 \le d \le 3 \wedge \mathcal{K}_d^{(1)}(3 - d)
\neq 0\} = 1$, because the degree-$0$ polynomial $1$ enters $\mathcal{K}_2^{(1)}(1)$. -/
theorem inline_kernel_min_counterexample :
    LaurentSeries.tailCutoffProj (ZMod 2) 1 counterexampleSeriesZModTwo =
        counterexampleSeriesZModTwo ∧
      (∀ Q : Polynomial (ZMod 2), Q ≠ 0 →
        commonCancelDepth (fun _ : Fin 1 ↦ counterexampleSeriesZModTwo) Q ≠ ⊤) ∧
      (counterexampleSeriesZModTwo.coeff 1 = 0 ∧ counterexampleSeriesZModTwo.coeff 2 = 1) ∧
      jointLinComplexity (fun _ : Fin 1 ↦ counterexampleSeriesZModTwo) 2 = 2 ∧
      ((1 : Polynomial (ZMod 2)) ∈
          hankelKernel (fun _ : Fin 1 ↦ counterexampleSeriesZModTwo) (2 + 1 - 2) 2 ∧
        sInf ((fun d : ℕ ↦ d - 1) '' {d : ℕ | 1 ≤ d ∧ d ≤ 2 + 1 ∧
          hankelKernel (fun _ : Fin 1 ↦ counterexampleSeriesZModTwo) (2 + 1 - d) d ≠ ⊥}) = 1 ∧
        sInf ((fun d : ℕ ↦ d - 1) '' {d : ℕ | 1 ≤ d ∧ d ≤ 2 + 1 ∧
          hankelKernel (fun _ : Fin 1 ↦ counterexampleSeriesZModTwo) (2 + 1 - d) d ≠ ⊥}) ≠
            jointLinComplexity (fun _ : Fin 1 ↦ counterexampleSeriesZModTwo) 2) := by
  let α₀ : Fin 1 → LaurentSeries (ZMod 2) := fun _ ↦ counterexampleSeriesZModTwo
  have hc1 : counterexampleSeriesZModTwo.coeff 1 = 0 := by
    rw [coeff_counterexampleSeriesZModTwo_lt_five (by omega)]; simp
  have hc2 : counterexampleSeriesZModTwo.coeff 2 = 1 := by
    rw [coeff_counterexampleSeriesZModTwo_lt_five (by omega)]; simp
  have htail : LaurentSeries.tailCutoffProj (ZMod 2) 1 counterexampleSeriesZModTwo =
      counterexampleSeriesZModTwo := by
    ext k
    rw [LaurentSeries.coeff_tailCutoffProj]
    split_ifs with hk
    · rfl
    · symm
      rw [coeff_counterexampleSeriesZModTwo_lt_five (by omega),
        HahnSeries.coeff_single_of_ne (by omega)]
  have hirr : ∀ Q : Polynomial (ZMod 2), Q ≠ 0 → commonCancelDepth α₀ Q ≠ ⊤ :=
    fun _ hQ0 ↦ commonCancelDepth_ne_top_of_irrational (0 : Fin 1)
      (LaurentSeries.cfLimit_not_mem_range_ratFuncAtInf counterexampleCFSeqZModTwo_deg) hQ0
  have hjlc : jointLinComplexity α₀ 2 = 2 := by
    refine le_antisymm (jointLinComplexity_le α₀ 2) ?_
    by_contra hlt
    have hle1 : jointLinComplexity α₀ 2 ≤ 1 := by omega
    obtain ⟨k, hk, Q, hQ0, hdeg, hcc⟩ := jointLinComplexity_le_iff.mp hle1
    have hk_le : k ≤ 1 := le_trans hk (min_le_left _ _)
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hjlc0 : jointLinComplexity α₀ 2 = 0 :=
        Nat.eq_zero_of_le_zero (jointLinComplexity_le_of_exists (by omega) hQ0 hdeg hcc)
      have h0 := (jointLinComplexity_eq_zero_iff α₀ 2).mp hjlc0 0 2 (by omega) le_rfl
      change counterexampleSeriesZModTwo.coeff 2 = 0 at h0
      rw [hc2] at h0
      exact one_ne_zero h0
    · obtain rfl : k = 1 := by omega
      have hQ_deg2 : Q ∈ Polynomial.degreeLT (ZMod 2) 2 :=
        (mem_degreeLT_iff_denomLen_le hQ0).mpr (by rw [denomLen_apply, hdeg])
      have hcc1 := coe_le_cancelLen_iff.mp (coe_le_commonCancelDepth_iff.mp hcc 0) 1 le_rfl le_rfl
      rw [negCoeff_polyAtInf_mul hQ_deg2 (α₀ 0) 1, Fin.sum_univ_two] at hcc1
      change Q.coeff 0 * counterexampleSeriesZModTwo.coeff 1 +
        Q.coeff 1 * counterexampleSeriesZModTwo.coeff 2 = 0 at hcc1
      rw [hc1, hc2, mul_zero, zero_add, mul_one] at hcc1
      apply Polynomial.leadingCoeff_ne_zero.mpr hQ0
      rw [Polynomial.leadingCoeff, hdeg, hcc1]
  have h1_mem : (1 : Polynomial (ZMod 2)) ∈ hankelKernel α₀ (2 + 1 - 2) 2 := by
    rw [mem_hankelKernel_iff_commonCancelDepth_of_ne_zero one_ne_zero
      (by rw [denomLen_apply, Polynomial.natDegree_one]; omega)]
    rw [coe_le_commonCancelDepth_iff]
    intro i
    rw [map_one, one_mul, coe_le_cancelLen_iff]
    intro j hj1 hj_le
    obtain rfl : j = 1 := by omega
    exact hc1
  have h1_not_ker : hankelKernel α₀ 2 1 = ⊥ := by
    rw [eq_bot_iff]
    intro P hP
    rw [Submodule.mem_bot]
    by_contra hP0
    have hP_deg := (mem_degreeLT_iff_denomLen_le hP0).mp (hankelKernel_le_degreeLT α₀ 2 1 hP)
    rw [denomLen_apply] at hP_deg
    have hcc := (mem_hankelKernel_iff_degreeLT_and_commonCancelDepth.mp hP).2
    have hjlc0 : jointLinComplexity α₀ 2 = 0 :=
      Nat.eq_zero_of_le_zero (jointLinComplexity_le_of_exists (by omega) hP0 (by omega)
        (by simpa using hcc))
    have h0 := (jointLinComplexity_eq_zero_iff α₀ 2).mp hjlc0 0 2 (by omega) le_rfl
    change counterexampleSeriesZModTwo.coeff 2 = 0 at h0
    rw [hc2] at h0
    exact one_ne_zero h0
  have hsInf : sInf ((fun d : ℕ ↦ d - 1) '' {d : ℕ | 1 ≤ d ∧ d ≤ 2 + 1 ∧
      hankelKernel α₀ (2 + 1 - d) d ≠ ⊥}) = 1 := by
    have h2_mem : (2 : ℕ) ∈ {d : ℕ | 1 ≤ d ∧ d ≤ 2 + 1 ∧
        hankelKernel α₀ (2 + 1 - d) d ≠ ⊥} := by
      refine ⟨by omega, by omega, fun hbot ↦ ?_⟩
      rw [hbot, Submodule.mem_bot] at h1_mem
      exact one_ne_zero h1_mem
    refine le_antisymm (Nat.sInf_le ⟨2, h2_mem, rfl⟩) ?_
    refine le_csInf ⟨1, 2, h2_mem, rfl⟩ ?_
    rintro _ ⟨d, ⟨hd1, _, hne⟩, rfl⟩
    have hd_ne1 : d ≠ 1 := fun hd ↦ by subst hd; exact hne h1_not_ker
    dsimp; omega
  exact ⟨htail, hirr, ⟨hc1, hc2⟩, hjlc, h1_mem, hsInf, by rw [hsInf, hjlc]; decide⟩

end ZeroPrefixAndKernelIndexing

section ProfileCorrespondenceAndShear

variable {F : Type*} [Field F] {r : ℕ}

/-- Exact profile correspondence: at every cancellation depth $n \ge 0$, setting $d = L_r(n)$ and
$N = n + d - 1$ gives $\mathcal{L}_r(N) = d - 1$. -/
theorem profile_correspondence (α : Fin r → LaurentSeries F) (n : ℕ) :
    jointLinComplexity α (n + minDenomLen α n - 1) = minDenomLen α n - 1 := by
  set d := minDenomLen α n
  have hd1 : 1 ≤ d := one_le_minDenomLen α n
  set N := n + d - 1
  have hle : jointLinComplexity α N ≤ d - 1 := by
    refine jointLinComplexity_le_of_exists (by omega) (minDenomPoly_ne_zero α n)
      (natDegree_minDenomPoly α n) ?_
    rw [show N - (d - 1) = n by omega]
    exact coe_le_commonCancelDepth_minDenomPoly α n
  refine le_antisymm hle ?_
  by_contra hlt
  obtain ⟨Q, hQ0, hdeg, hcc⟩ := exists_mem_jointLinComplexity α N
  have hQ_len : denomLen Q ≤ d - 1 := by rw [denomLen_apply, hdeg]; omega
  have hcc_n : ((n : ℕ) : ℕ∞) ≤ commonCancelDepth α Q :=
    le_trans (Nat.cast_le.mpr (by omega)) hcc
  have hQ_ker : Q ∈ hankelKernel α n (d - 1) :=
    (mem_hankelKernel_iff_commonCancelDepth_of_ne_zero hQ0 hQ_len).mpr hcc_n
  rw [hankelKernel_eq_bot_of_lt_minDenomLen α (d := d - 1) (by omega), Submodule.mem_bot]
    at hQ_ker
  exact hQ0 hQ_ker
/-- Stopping-horizon evaluation of joint linear complexity:
$\mathcal{L}_r(T_n) = L_r(n) - 1$. -/
@[simp, grind =] theorem jointLinComplexity_stopHorizon (α : Fin r → LaurentSeries F) (n : ℕ) :
    jointLinComplexity α (stopHorizon α n) = minDenomLen α n - 1 := by
  rw [stopHorizon_eq]
  exact profile_correspondence α n
/-- Exact coordinate shear $\Phi(n, d) = (n + d - 1, d - 1)$ relating depth-length pairs
$(n, d) \in \mathbb{N} \times \mathbb{N}_{\ge 1}$ to horizon-degree pairs $(N, \ell)$ with
$0 \le \ell \le N$. -/
def profileShear : ℕ × {d : ℕ // 1 ≤ d} ≃ {p : ℕ × ℕ // p.2 ≤ p.1} where
  toFun x := ⟨(x.1 + x.2.1 - 1, x.2.1 - 1), by have := x.2.2; omega⟩
  invFun y := (y.1.1 - y.1.2, ⟨y.1.2 + 1, by omega⟩)
  left_inv := fun ⟨n, ⟨d, hd⟩⟩ ↦ by
    ext <;> dsimp <;> omega
  right_inv := fun ⟨⟨N, ℓ⟩, h⟩ ↦ by
    ext <;> dsimp; omega
/-- Unapplied definitional formula for the forward map of `profileShear`. -/
theorem profileShear_def :
    (profileShear : ℕ × {d : ℕ // 1 ≤ d} → {p : ℕ × ℕ // p.2 ≤ p.1}) =
      fun x ↦ ⟨(x.1 + x.2.1 - 1, x.2.1 - 1), by have := x.2.2; omega⟩ := by rfl
/-- Forward evaluation of `profileShear`. -/
@[simp, grind =] theorem profileShear_apply (x : ℕ × {d : ℕ // 1 ≤ d}) :
    profileShear x = ⟨(x.1 + x.2.1 - 1, x.2.1 - 1), by have := x.2.2; omega⟩ := by rfl
/-- Inverse evaluation of `profileShear`. -/
@[simp, grind =] theorem profileShear_symm_apply (y : {p : ℕ × ℕ // p.2 ≤ p.1}) :
    profileShear.symm y = (y.1.1 - y.1.2, ⟨y.1.2 + 1, by omega⟩) := by rfl
/-- The coordinate shear sends every minimal-profile point $(n, L_r(n))$ to the stopping-horizon
complexity point $(T_n, \mathcal{L}_r(T_n))$. -/
theorem profileShear_minDenomLen (α : Fin r → LaurentSeries F) (n : ℕ) :
    (profileShear (n, ⟨minDenomLen α n, one_le_minDenomLen α n⟩)).1 =
      (stopHorizon α n, jointLinComplexity α (stopHorizon α n)) := by
  rw [profileShear_apply, jointLinComplexity_stopHorizon, stopHorizon_eq]
/-- Deterministic slope transfer from stopping-horizon joint linear complexity to the minimal
denominator profile: if $\mathcal{L}_r(T_n) / T_n \to r / (r + 1)$ with $r \ge 1$, then
$L_r(n) / n \to r$. -/
theorem tendsto_minDenomLen_div_of_tendsto_jointLinComplexity (hr : 1 ≤ r)
    (α : Fin r → LaurentSeries F)
    (hlim : Filter.Tendsto
      (fun n : ℕ ↦ (jointLinComplexity α (stopHorizon α n) : ℝ) / (stopHorizon α n : ℝ))
      Filter.atTop (nhds ((r : ℝ) / ((r : ℝ) + 1)))) :
    Filter.Tendsto (fun n : ℕ ↦ (minDenomLen α n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (r : ℝ)) := by
  set y : ℕ → ℝ := fun n ↦ (jointLinComplexity α (stopHorizon α n) : ℝ) / (stopHorizon α n : ℝ)
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  have h1_sub_ne : (1 : ℝ) - (r : ℝ) / ((r : ℝ) + 1) ≠ 0 := by
    have : (1 : ℝ) - (r : ℝ) / ((r : ℝ) + 1) = 1 / ((r : ℝ) + 1) := by field_simp; ring
    rw [this]; positivity
  have hy_inv : Filter.Tendsto (fun n : ℕ ↦ y n / (1 - y n)) Filter.atTop (nhds (r : ℝ)) := by
    have hdiv := hlim.div (tendsto_const_nhds.sub hlim) h1_sub_ne
    have hval : ((r : ℝ) / ((r : ℝ) + 1)) / (1 - (r : ℝ) / ((r : ℝ) + 1)) = (r : ℝ) := by
      field_simp [hr1_ne]; ring
    rwa [hval] at hdiv
  have hx_lim : Filter.Tendsto (fun n : ℕ ↦ ((minDenomLen α n : ℝ) - 1) / (n : ℝ))
      Filter.atTop (nhds (r : ℝ)) := by
    refine hy_inv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hd1 : 1 ≤ minDenomLen α n := one_le_minDenomLen α n
    have hyn : y n = ((minDenomLen α n : ℝ) - 1) / ((n : ℝ) + ((minDenomLen α n : ℝ) - 1)) := by
      dsimp [y]
      rw [jointLinComplexity_stopHorizon, stopHorizon_eq, Nat.cast_sub hd1, Nat.cast_one]
      have hN : ((n + minDenomLen α n - 1 : ℕ) : ℝ) =
          (n : ℝ) + ((minDenomLen α n : ℝ) - 1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
      rw [hN]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden_pos : 0 < (n : ℝ) + ((minDenomLen α n : ℝ) - 1) := by
      have : (1 : ℝ) ≤ (minDenomLen α n : ℝ) := mod_cast hd1
      have : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
      linarith
    rw [hyn]
    field_simp [hden_pos.ne', hn_ne]
    ring
  have h1_div : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hsum := hx_lim.add h1_div
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]
  ring
/-- Deterministic generalized-inverse slope transfer: if $L_r(n) / n \to r$ with $r \ge 1$, then
$M_D^{(r)} < \infty$ for every $D \ge 1$ and $M_D^{(r)} / D \to 1 / r$. -/
theorem tendsto_bestDepth_div_of_tendsto_minDenomLen (hr : 1 ≤ r) (α : Fin r → LaurentSeries F)
    (hlim : Filter.Tendsto (fun n : ℕ ↦ (minDenomLen α n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (r : ℝ))) :
    (∀ D : ℕ, 1 ≤ D → bestDepth α D ≠ ⊤) ∧
      Filter.Tendsto (fun D : ℕ ↦ ((bestDepth α D).toNat : ℝ) / (D : ℝ))
        Filter.atTop (nhds (1 / (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := mod_cast (Nat.pos_of_ne_zero (by omega))
  have hfin : ∀ D : ℕ, 1 ≤ D → bestDepth α D ≠ ⊤ := by
    have hev : ∀ᶠ n : ℕ in Filter.atTop, (1 / 2 : ℝ) < (minDenomLen α n : ℝ) / (n : ℝ) :=
      hlim.eventually (lt_mem_nhds (by have : (1 : ℝ) ≤ (r : ℝ) := mod_cast hr; linarith))
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
    intro D hD htop
    set n := max N₀ (2 * D + 2)
    have hlt := hN₀ n (le_max_left _ _)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 2 * D + 2 ≤ n := le_max_right _ _
      exact_mod_cast (by omega : 0 < n)
    rw [lt_div_iff₀ hn_pos] at hlt
    have hD_lt_L : D < minDenomLen α n := by
      have hn_ge : (2 * (D : ℝ) + 2) ≤ (n : ℝ) := by
        have : 2 * D + 2 ≤ n := le_max_right _ _
        exact_mod_cast this
      have hreal : (D : ℝ) < (minDenomLen α n : ℝ) := by linarith
      exact_mod_cast hreal
    have hle_bd : ((n : ℕ) : ℕ∞) ≤ bestDepth α D := by rw [htop]; exact le_top
    have hle_L : minDenomLen α n ≤ D := (coe_le_bestDepth_iff hD).mp hle_bd
    omega
  refine ⟨hfin, ?_⟩
  set m : ℕ → ℕ := fun D ↦ (bestDepth α D).toNat
  have hm_atTop : Filter.Tendsto m Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨r * B + 1, fun D hD ↦ ?_⟩
    have hD1 : 1 ≤ D := by omega
    have hge := bestDepth_ge_div α hr hD1
    rw [← ENat.natCast_toNat (hfin D hD1), Nat.cast_le] at hge
    have hdiv : B ≤ (D - 1) / r := by
      rw [Nat.le_div_iff_mul_le hr]
      have : r * B = B * r := mul_comm r B
      omega
    exact le_trans hdiv hge
  have hm1_atTop : Filter.Tendsto (fun D : ℕ ↦ m D + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun D ↦ Nat.le_succ (m D)) hm_atTop
  have hup_lim : Filter.Tendsto
      (fun D : ℕ ↦ (1 : ℝ) / ((minDenomLen α (m D) : ℝ) / (m D : ℝ)))
      Filter.atTop (nhds (1 / (r : ℝ))) :=
    tendsto_const_nhds.div (hlim.comp hm_atTop) hr_pos.ne'
  have hratio_m : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      exact tendsto_one_div_atTop_nhds_zero_nat.comp
        (Filter.tendsto_add_atTop_nat 1)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards with k
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [Nat.cast_add, Nat.cast_one] at hk_ne ⊢
    field_simp [hk_ne]
    ring
  have hlo_lim : Filter.Tendsto
      (fun D : ℕ ↦ ((m D : ℝ) / ((m D + 1 : ℕ) : ℝ)) /
        ((minDenomLen α (m D + 1) : ℝ) / ((m D + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (1 / (r : ℝ))) :=
    (hratio_m.comp hm_atTop).div (hlim.comp hm1_atTop) hr_pos.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hup_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (r + 1)] with D hD
    have hD1 : 1 ≤ D := by omega
    have hnot_le : ¬ (((m D + 1 : ℕ) : ℕ∞) ≤ bestDepth α D) := by
      rw [← ENat.natCast_toNat (hfin D hD1), Nat.cast_le]; dsimp [m]; omega
    have hD_lt : D < minDenomLen α (m D + 1) :=
      not_le.mp (mt (coe_le_bestDepth_iff hD1).mpr hnot_le)
    have hm1_ne : ((m D + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [div_div_div_cancel_right₀ hm1_ne]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg (m D))
      (by exact_mod_cast hD1) (by exact_mod_cast hD_lt.le)
  · filter_upwards [Filter.eventually_ge_atTop (r + 1)] with D hD
    have hD1 : 1 ≤ D := by omega
    have hm_ge1 : 1 ≤ m D := by
      have hge := bestDepth_ge_div α hr hD1
      rw [← ENat.natCast_toNat (hfin D hD1), Nat.cast_le] at hge
      have hdiv : 1 ≤ (D - 1) / r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
      exact le_trans hdiv hge
    have hL_le : minDenomLen α (m D) ≤ D := by
      rw [← coe_le_bestDepth_iff hD1, ENat.natCast_toNat (hfin D hD1)]
    rw [one_div_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg (m D))
      (by exact_mod_cast one_le_minDenomLen α (m D)) (by exact_mod_cast hL_le)

end ProfileCorrespondenceAndShear

section RecordDuality

variable {F : Type*} [Field F] {r : ℕ}

/-- For $D \ge 1$, the set $\{N \in \mathbb{N} : \mathcal{L}_r(N) + 1 \le D\}$ is nonempty
(containing $N = 0$). -/
theorem nonempty_jointLinComplexity_eligible (α : Fin r → LaurentSeries F) {D : ℕ}
    (hD : 1 ≤ D) : {N : ℕ | jointLinComplexity α N + 1 ≤ D}.Nonempty :=
  ⟨0, by change jointLinComplexity α 0 + 1 ≤ D; rw [jointLinComplexity_zero]; omega⟩
/-- Over a finite field, if no nonzero polynomial has infinite common cancellation depth, then for
every $D \ge 1$ the eligible horizon set $\{N \in \mathbb{N} : \mathcal{L}_r(N) + 1 \le D\}$ is
finite. -/
theorem finite_jointLinComplexity_eligible [Finite F] {α : Fin r → LaurentSeries F}
    (hfin : ∀ Q : Polynomial F, Q ≠ 0 → commonCancelDepth α Q ≠ ⊤) {D : ℕ} (hD : 1 ≤ D) :
    {N : ℕ | jointLinComplexity α N + 1 ≤ D}.Finite := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let f : (Fin D → F) → ℕ := fun v ↦
    let Q : Polynomial F := ((Polynomial.degreeLTEquiv F D).symm v : Polynomial F)
    if Q = 0 then 0 else (commonCancelDepth α Q).toNat
  set M : ℕ := Finset.univ.sup f
  refine (Set.finite_Iic (M + (D - 1))).subset fun N hN ↦ ?_
  change jointLinComplexity α N + 1 ≤ D at hN
  rw [Set.mem_Iic]
  obtain ⟨Q, hQ0, hdeg, hcc⟩ := exists_mem_jointLinComplexity α N
  have hQ_deg : Q ∈ Polynomial.degreeLT F D :=
    (mem_degreeLT_iff_denomLen_le hQ0).mpr (by rw [denomLen_apply, hdeg]; exact hN)
  let v : Fin D → F := Polynomial.degreeLTEquiv F D ⟨Q, hQ_deg⟩
  have hv_eq : ((Polynomial.degreeLTEquiv F D).symm v : Polynomial F) = Q :=
    congrArg Subtype.val ((Polynomial.degreeLTEquiv F D).symm_apply_apply ⟨Q, hQ_deg⟩)
  have hcc_fin : commonCancelDepth α Q ≠ ⊤ := hfin Q hQ0
  have hsub_le : N - jointLinComplexity α N ≤ (commonCancelDepth α Q).toNat := by
    rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hcc_fin]
    exact hcc
  have htoNat_le : (commonCancelDepth α Q).toNat ≤ M := by
    have hfv : f v = (commonCancelDepth α Q).toNat := by
      dsimp [f]; rw [hv_eq, ite_eq_right_iff.mpr (fun h0 ↦ (hQ0 h0).elim)]
    rw [← hfv]
    exact Finset.le_sup (Finset.mem_univ v)
  omega
/-- For $D \ge 1$, the record-duality objective image over
$\{N \in \mathbb{N} : \mathcal{L}_r(N) + 1 \le D\}$ is nonempty in $\mathbb{Z}$. -/
theorem nonempty_recordDualityImage (α : Fin r → LaurentSeries F) {D : ℕ} (hD : 1 ≤ D) :
    ((fun N : ℕ ↦ (r : ℤ) * (N : ℤ) - ((r : ℤ) + 1) * (jointLinComplexity α N : ℤ) - 1) ''
      {N : ℕ | jointLinComplexity α N + 1 ≤ D}).Nonempty :=
  (nonempty_jointLinComplexity_eligible α hD).image _
/-- Over a finite field, under finite common cancellation depths for nonzero polynomials, the
record-duality objective image is bounded above in $\mathbb{Z}$. -/
theorem bddAbove_recordDualityImage [Finite F] {α : Fin r → LaurentSeries F}
    (hfin : ∀ Q : Polynomial F, Q ≠ 0 → commonCancelDepth α Q ≠ ⊤) {D : ℕ} (hD : 1 ≤ D) :
    BddAbove ((fun N : ℕ ↦
        (r : ℤ) * (N : ℤ) - ((r : ℤ) + 1) * (jointLinComplexity α N : ℤ) - 1) ''
      {N : ℕ | jointLinComplexity α N + 1 ≤ D}) :=
  ((finite_jointLinComplexity_eligible hfin hD).image _).bddAbove
/-- Exact record-slack duality: over a finite field, if no nonzero polynomial has infinite common
cancellation depth, then for every $D \ge 1$,
$R_D^{(r)} = \sup \{r N - (r + 1) \mathcal{L}_r(N) - 1 : \mathcal{L}_r(N) + 1 \le D\}$. -/
theorem record_duality [Fintype F] {α : Fin r → LaurentSeries F}
    (hfin : ∀ Q : Polynomial F, Q ≠ 0 → commonCancelDepth α Q ≠ ⊤) {D : ℕ} (hD : 1 ≤ D) :
    recordSlack α D =
      sSup ((fun N : ℕ ↦
          (r : ℤ) * (N : ℤ) - ((r : ℤ) + 1) * (jointLinComplexity α N : ℤ) - 1) ''
        {N : ℕ | jointLinComplexity α N + 1 ≤ D}) := by
  set g : ℕ → ℤ := fun N ↦ (r : ℤ) * (N : ℤ) - ((r : ℤ) + 1) * (jointLinComplexity α N : ℤ) - 1
  set E := {N : ℕ | jointLinComplexity α N + 1 ≤ D}
  have hne : (g '' E).Nonempty := nonempty_recordDualityImage α hD
  have hbdd : BddAbove (g '' E) := bddAbove_recordDualityImage hfin hD
  refine le_antisymm ?_ ?_
  · rw [recordSlack_le_iff hD]
    intro Q hQ_deg hQ0
    set d := denomLen Q
    have hd1 : 1 ≤ d := one_le_denomLen Q
    have hdD : d ≤ D := (mem_degreeLT_iff_denomLen_le hQ0).mp hQ_deg
    set n := (commonCancelDepth α Q).toNat
    have hn_eq : ((n : ℕ) : ℕ∞) = commonCancelDepth α Q := ENat.natCast_toNat (hfin Q hQ0)
    set N := n + d - 1
    have hjlc_le : jointLinComplexity α N ≤ d - 1 := by
      refine jointLinComplexity_le_of_exists (by omega) hQ0
        (by dsimp [d]; rw [denomLen_apply]; omega) ?_
      rw [show N - (d - 1) = n by omega, hn_eq]
    have hN_mem : N ∈ E := by change jointLinComplexity α N + 1 ≤ D; omega
    have hle_g : denomSlack α Q ≤ g N := by
      rw [denomSlack_def]
      dsimp [g]
      have hN_int : (N : ℤ) = (n : ℤ) + (d : ℤ) - 1 := by omega
      have hjlc_int : (jointLinComplexity α N : ℤ) ≤ (d : ℤ) - 1 := by omega
      have hr1_nonneg : (0 : ℤ) ≤ (r : ℤ) + 1 := by positivity
      nlinarith
    exact le_trans hle_g (le_csSup hbdd ⟨N, hN_mem, rfl⟩)
  · refine csSup_le hne ?_
    rintro _ ⟨N, hN_mem, rfl⟩
    change jointLinComplexity α N + 1 ≤ D at hN_mem
    obtain ⟨Q, hQ0, hdeg, hcc⟩ := exists_mem_jointLinComplexity α N
    have hQ_deg : Q ∈ Polynomial.degreeLT F D :=
      (mem_degreeLT_iff_denomLen_le hQ0).mpr (by rw [denomLen_apply, hdeg]; exact hN_mem)
    have hcc_le : N - jointLinComplexity α N ≤ (commonCancelDepth α Q).toNat := by
      rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat (hfin Q hQ0)]
      exact hcc
    have hjlc_N : jointLinComplexity α N ≤ N := jointLinComplexity_le α N
    have hg_le : g N ≤ denomSlack α Q := by
      rw [denomSlack_def, denomLen_apply, hdeg]
      dsimp [g]
      have h1 : (N : ℤ) - (jointLinComplexity α N : ℤ) ≤ ((commonCancelDepth α Q).toNat : ℤ) := by
        omega
      have hr0 : (0 : ℤ) ≤ (r : ℤ) := by positivity
      nlinarith
    exact le_trans hg_le (le_recordSlack α hQ_deg hQ0)
/-- Attainment of the record-slack maximum at an eligible horizon $N$ with
$\mathcal{L}_r(N) + 1 \le D$. -/
theorem exists_jointLinComplexity_eq_recordSlack [Fintype F] {α : Fin r → LaurentSeries F}
    (hfin : ∀ Q : Polynomial F, Q ≠ 0 → commonCancelDepth α Q ≠ ⊤) {D : ℕ} (hD : 1 ≤ D) :
    ∃ N : ℕ, jointLinComplexity α N + 1 ≤ D ∧
      recordSlack α D =
        (r : ℤ) * (N : ℤ) - ((r : ℤ) + 1) * (jointLinComplexity α N : ℤ) - 1 := by
  have hmem := Set.Nonempty.csSup_mem (nonempty_recordDualityImage α hD)
    ((finite_jointLinComplexity_eligible hfin hD).image
      (fun N : ℕ ↦ (r : ℤ) * (N : ℤ) - ((r : ℤ) + 1) * (jointLinComplexity α N : ℤ) - 1))
  rcases hmem with ⟨N, hN, heq⟩
  exact ⟨N, hN, (record_duality hfin hD).trans heq.symm⟩
/-- Combined exact profile–complexity dualities: stopping-horizon profile correspondence for all
$n \ge 0$, together with record-slack duality for all $D \ge 1$ whenever no nonzero polynomial has
infinite common cancellation depth. -/
theorem profile_complexity_dualities [Fintype F] (α : Fin r → LaurentSeries F) :
    (∀ n : ℕ, jointLinComplexity α (n + minDenomLen α n - 1) = minDenomLen α n - 1) ∧
      ((∀ Q : Polynomial F, Q ≠ 0 → commonCancelDepth α Q ≠ ⊤) →
        ∀ D : ℕ, 1 ≤ D →
          recordSlack α D =
            sSup ((fun N : ℕ ↦
                (r : ℤ) * (N : ℤ) - ((r : ℤ) + 1) * (jointLinComplexity α N : ℤ) - 1) ''
              {N : ℕ | jointLinComplexity α N + 1 ≤ D})) :=
  ⟨profile_correspondence α, fun hfin _ hD ↦ record_duality hfin hD⟩

end RecordDuality

section MarkedProfileExample

private theorem zmodTwo_quad_monic_and_deg :
    let Q₂ : Polynomial (ZMod 2) := 1 + Polynomial.X + Polynomial.X ^ 2
    Q₂.Monic ∧ Q₂ ∈ Polynomial.degreeLT (ZMod 2) 3 := by
  intro Q₂
  have hdegLT : Q₂ ∈ Polynomial.degreeLT (ZMod 2) 3 := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    have hm3 : 3 ≤ m := by exact_mod_cast hm
    have h0 : m ≠ 0 := by omega
    have h1 : 1 ≠ m := by omega
    have h2 : m ≠ 2 := by omega
    dsimp [Q₂]
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow, h0, h1, h2]
  have hc2 : Q₂.coeff 2 = 1 := by
    dsimp [Q₂]
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hQ₂_ne : Q₂ ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.coeff_zero] at hc2; exact one_ne_zero hc2.symm
  have hle : Q₂.natDegree ≤ 2 := by
    have := (mem_degreeLT_iff_denomLen_le hQ₂_ne).mp hdegLT
    rw [denomLen_apply] at this; omega
  have hge : 2 ≤ Q₂.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hc2]; exact one_ne_zero)
  have hnat : Q₂.natDegree = 2 := le_antisymm hle hge
  have hmon : Q₂.Monic := by rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hnat, hc2]
  exact ⟨hmon, hdegLT⟩
/-- Complete four-step marked-profile table over $\mathbb{F}_2$ for any pair
$\alpha : \mathrm{Fin}\,2 \to \mathbb{F}_2(\!(t^{-1})\!)$ whose first six negative-power
coefficient vectors equal $(0, 0), (1, 0), (1, 0), (0, 0), (1, 0), (1, 1)$. -/
theorem example_marked_profile_zmodTwo (α : Fin 2 → LaurentSeries (ZMod 2))
    (hu1 : (fun i : Fin 2 ↦ (α i).coeff 1) = ![0, 0])
    (hu2 : (fun i : Fin 2 ↦ (α i).coeff 2) = ![1, 0])
    (hu3 : (fun i : Fin 2 ↦ (α i).coeff 3) = ![1, 0])
    (hu4 : (fun i : Fin 2 ↦ (α i).coeff 4) = ![0, 0])
    (hu5 : (fun i : Fin 2 ↦ (α i).coeff 5) = ![1, 0])
    (hu6 : (fun i : Fin 2 ↦ (α i).coeff 6) = ![1, 1]) :
    (minDenomLen α 0 = 1 ∧ minDenomPoly α 0 = 1 ∧
        residualVec α 0 = ![0, 0] ∧ jumpInd α 0 = 0) ∧
      (minDenomLen α 1 = 1 ∧ minDenomPoly α 1 = 1 ∧
        residualVec α 1 = ![1, 0] ∧ jumpInd α 1 = 1) ∧
      (minDenomLen α 2 = 3 ∧ minDenomPoly α 2 = 1 + Polynomial.X + Polynomial.X ^ 2 ∧
        residualVec α 2 = ![0, 0] ∧ jumpInd α 2 = 0) ∧
      (minDenomLen α 3 = 3 ∧ minDenomPoly α 3 = 1 + Polynomial.X + Polynomial.X ^ 2 ∧
        residualVec α 3 = ![0, 1] ∧ jumpInd α 3 = 1) := by
  have hc10 : (α 0).coeff 1 = 0 := congrFun hu1 0; have hc11 : (α 1).coeff 1 = 0 := congrFun hu1 1
  have hc20 : (α 0).coeff 2 = 1 := congrFun hu2 0; have hc21 : (α 1).coeff 2 = 0 := congrFun hu2 1
  have hc30 : (α 0).coeff 3 = 1 := congrFun hu3 0; have hc31 : (α 1).coeff 3 = 0 := congrFun hu3 1
  have hc40 : (α 0).coeff 4 = 0 := congrFun hu4 0; have hc41 : (α 1).coeff 4 = 0 := congrFun hu4 1
  have hc50 : (α 0).coeff 5 = 1 := congrFun hu5 0; have hc51 : (α 1).coeff 5 = 0 := congrFun hu5 1
  have hc60 : (α 0).coeff 6 = 1 := congrFun hu6 0; have hc61 : (α 1).coeff 6 = 1 := congrFun hu6 1
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have hvec0 : ![(0 : ZMod 2), 0] = 0 := by ext i; fin_cases i <;> rfl
  have hL0 : minDenomLen α 0 = 1 := minDenomLen_zero α
  have hQ0 : minDenomPoly α 0 = 1 := minDenomPoly_zero α
  have hρ0 : residualVec α 0 = ![0, 0] := by
    ext i; rw [residualVec_apply_eq_add_sum α 0 hL0 i]; fin_cases i <;> simp [hc10, hc11]
  have hρ0_zero : residualVec α 0 = 0 := hρ0.trans hvec0
  have hJ0 : jumpInd α 0 = 0 := jumpInd_eq_zero_iff.mpr hρ0_zero
  have hL1 : minDenomLen α 1 = 1 := (minDenomLen_succ_eq_iff.mpr hρ0_zero).trans hL0
  have hQ1 : minDenomPoly α 1 = 1 :=
    (minDenomPoly_succ_of_residualVec_eq_zero hρ0_zero).trans hQ0
  have hρ1 : residualVec α 1 = ![1, 0] := by
    ext i; rw [residualVec_apply_eq_add_sum α 1 hL1 i]; fin_cases i <;> simp [hc20, hc21]
  have hρ1_ne : residualVec α 1 ≠ 0 := fun h0 ↦ one_ne_zero (congrFun (hρ1.symm.trans h0) 0)
  have hJ1 : jumpInd α 1 = 1 := jumpInd_eq_one_iff.mpr hρ1_ne
  set Q₂ : Polynomial (ZMod 2) := 1 + Polynomial.X + Polynomial.X ^ 2
  obtain ⟨hQ₂_mon, hQ₂_deg3⟩ := zmodTwo_quad_monic_and_deg
  have hQ₂_c0 : Q₂.coeff 0 = 1 := by
    dsimp [Q₂]; simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hQ₂_c1 : Q₂.coeff 1 = 1 := by
    dsimp [Q₂]; simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hQ₂_c2 : Q₂.coeff 2 = 1 := by
    dsimp [Q₂]; simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hQ₂_ker : Q₂ ∈ hankelKernel α 2 3 := by
    rw [mem_hankelKernel_iff_commonCancelDepth hQ₂_deg3, coe_le_commonCancelDepth_iff]
    intro i; rw [coe_le_cancelLen_iff]; intro a ha1 ha2
    rw [negCoeff_polyAtInf_mul hQ₂_deg3 (α i) a, Fin.sum_univ_three]
    change Q₂.coeff 0 * (α i).coeff (a : ℤ) + Q₂.coeff 1 * (α i).coeff (((a + 1 : ℕ) : ℤ)) +
      Q₂.coeff 2 * (α i).coeff (((a + 2 : ℕ) : ℤ)) = 0
    rw [hQ₂_c0, hQ₂_c1, hQ₂_c2, one_mul, one_mul, one_mul]
    have ha_cases : a = 1 ∨ a = 2 := by omega
    rcases ha_cases with rfl | rfl <;> fin_cases i <;>
      simp [hc10, hc11, hc20, hc21, hc30, hc31, hc40, hc41, h11]
  have hker22_bot : hankelKernel α 2 2 = ⊥ := by
    rw [eq_bot_iff]; intro P hP; rw [Submodule.mem_bot]
    obtain ⟨hP_deg2, hP_cc⟩ := mem_hankelKernel_iff_degreeLT_and_commonCancelDepth.mp hP
    have hP0 := coe_le_cancelLen_iff.mp (coe_le_commonCancelDepth_iff.mp hP_cc 0)
    have ha1 := hP0 1 le_rfl (by omega); have ha2 := hP0 2 (by omega) le_rfl
    rw [negCoeff_polyAtInf_mul hP_deg2 (α 0) 1, Fin.sum_univ_two] at ha1
    rw [negCoeff_polyAtInf_mul hP_deg2 (α 0) 2, Fin.sum_univ_two] at ha2
    change P.coeff 0 * (α 0).coeff 1 + P.coeff 1 * (α 0).coeff 2 = 0 at ha1
    change P.coeff 0 * (α 0).coeff 2 + P.coeff 1 * (α 0).coeff 3 = 0 at ha2
    rw [hc10, hc20, mul_zero, zero_add, mul_one] at ha1
    rw [hc20, hc30, ha1, mul_one, zero_mul, add_zero] at ha2
    ext m; rw [Polynomial.coeff_zero]
    rcases m with _ | _ | m
    · exact ha2
    · exact ha1
    · refine Polynomial.coeff_eq_zero_of_degree_lt ?_
      exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hP_deg2)
        (by exact_mod_cast (by omega : 2 ≤ m + 2))
  have hL2 : minDenomLen α 2 = 3 := by
    have hle3 : minDenomLen α 2 ≤ 3 :=
      minDenomLen_le_iff.mpr fun hbot ↦
        hQ₂_mon.ne_zero (by rwa [hbot, Submodule.mem_bot] at hQ₂_ker)
    have hnot_le2 : ¬ (minDenomLen α 2 ≤ 2) := by rw [minDenomLen_le_iff, hker22_bot]; simp
    omega
  have hQ2 : minDenomPoly α 2 = Q₂ :=
    (minDenomPoly_unique α 2 hQ₂_mon (hL2.symm ▸ hQ₂_ker)).symm
  have hρ2 : residualVec α 2 = ![0, 0] := by
    ext i
    rw [residualVec_apply_eq_add_sum α 2 hL2 i, hQ2, Finset.sum_range_succ, Finset.sum_range_one,
      hQ₂_c0, hQ₂_c1, one_mul, one_mul]
    fin_cases i <;> simp [hc30, hc31, hc40, hc41, hc50, hc51, h11]
  have hρ2_zero : residualVec α 2 = 0 := hρ2.trans hvec0
  have hJ2 : jumpInd α 2 = 0 := jumpInd_eq_zero_iff.mpr hρ2_zero
  have hL3 : minDenomLen α 3 = 3 := (minDenomLen_succ_eq_iff.mpr hρ2_zero).trans hL2
  have hQ3 : minDenomPoly α 3 = Q₂ :=
    (minDenomPoly_succ_of_residualVec_eq_zero hρ2_zero).trans hQ2
  have hρ3 : residualVec α 3 = ![0, 1] := by
    ext i
    rw [residualVec_apply_eq_add_sum α 3 hL3 i, hQ3, Finset.sum_range_succ, Finset.sum_range_one,
      hQ₂_c0, hQ₂_c1, one_mul, one_mul]
    fin_cases i <;> simp [hc40, hc41, hc50, hc51, hc60, hc61, h11]
  have hρ3_ne : residualVec α 3 ≠ 0 := fun h0 ↦ one_ne_zero (congrFun (hρ3.symm.trans h0) 1)
  have hJ3 : jumpInd α 3 = 1 := jumpInd_eq_one_iff.mpr hρ3_ne
  exact ⟨⟨hL0, hQ0, hρ0, hJ0⟩, ⟨hL1, hQ1, hρ1, hJ1⟩, ⟨hL2, hQ2, hρ2, hJ2⟩, ⟨hL3, hQ3, hρ3, hJ3⟩⟩
/-- Concrete witness pair in $\mathfrak{p}^2 \subset \mathbb{F}_2(\!(t^{-1})\!)^2$ realizing the
six initial coefficient vectors $(0, 0), (1, 0), (1, 0), (0, 0), (1, 0), (1, 1)$. -/
noncomputable def markedProfileWitnessZModTwo : Fin 2 → LaurentSeries (ZMod 2) :=
  ![HahnSeries.single (2 : ℤ) 1 + HahnSeries.single (3 : ℤ) 1 +
      HahnSeries.single (5 : ℤ) 1 + HahnSeries.single (6 : ℤ) 1,
    HahnSeries.single (6 : ℤ) 1]
/-- Definitional formula for `markedProfileWitnessZModTwo`. -/
theorem markedProfileWitnessZModTwo_def :
    markedProfileWitnessZModTwo =
      ![HahnSeries.single (2 : ℤ) 1 + HahnSeries.single (3 : ℤ) 1 +
          HahnSeries.single (5 : ℤ) 1 + HahnSeries.single (6 : ℤ) 1,
        HahnSeries.single (6 : ℤ) 1] := by rfl
/-- First coordinate of `markedProfileWitnessZModTwo`. -/
@[simp, grind =] theorem markedProfileWitnessZModTwo_apply_zero :
    markedProfileWitnessZModTwo 0 =
      HahnSeries.single (2 : ℤ) 1 + HahnSeries.single (3 : ℤ) 1 +
        HahnSeries.single (5 : ℤ) 1 + HahnSeries.single (6 : ℤ) 1 := by rfl
/-- Second coordinate of `markedProfileWitnessZModTwo`. -/
@[simp, grind =] theorem markedProfileWitnessZModTwo_apply_one :
    markedProfileWitnessZModTwo 1 = HahnSeries.single (6 : ℤ) 1 := by rfl
/-- Both coordinates of `markedProfileWitnessZModTwo` lie strictly in the maximal ideal
$\mathfrak{p} = t^{-1}\mathbb{F}_2[\![t^{-1}]\!]$. -/
theorem markedProfileWitnessZModTwo_tailCutoffProj (i : Fin 2) :
    LaurentSeries.tailCutoffProj (ZMod 2) 1 (markedProfileWitnessZModTwo i) =
      markedProfileWitnessZModTwo i := by
  ext k
  rw [LaurentSeries.coeff_tailCutoffProj]
  split_ifs with hk
  · rfl
  · symm
    fin_cases i
    · simp only [Fin.zero_eta, markedProfileWitnessZModTwo_apply_zero, HahnSeries.coeff_add]
      rw [HahnSeries.coeff_single_of_ne (by omega), HahnSeries.coeff_single_of_ne (by omega),
        HahnSeries.coeff_single_of_ne (by omega), HahnSeries.coeff_single_of_ne (by omega)]
      simp
    · simp only [Fin.mk_one, markedProfileWitnessZModTwo_apply_one]
      exact HahnSeries.coeff_single_of_ne (by omega)
/-- Verification of the six prefix coefficient vectors of `markedProfileWitnessZModTwo`. -/
theorem markedProfileWitnessZModTwo_coeffs :
    (fun i : Fin 2 ↦ (markedProfileWitnessZModTwo i).coeff 1) = ![0, 0] ∧
      (fun i : Fin 2 ↦ (markedProfileWitnessZModTwo i).coeff 2) = ![1, 0] ∧
      (fun i : Fin 2 ↦ (markedProfileWitnessZModTwo i).coeff 3) = ![1, 0] ∧
      (fun i : Fin 2 ↦ (markedProfileWitnessZModTwo i).coeff 4) = ![0, 0] ∧
      (fun i : Fin 2 ↦ (markedProfileWitnessZModTwo i).coeff 5) = ![1, 0] ∧
      (fun i : Fin 2 ↦ (markedProfileWitnessZModTwo i).coeff 6) = ![1, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp)
/-- Non-vacuity specialization of `example_marked_profile_zmodTwo` to
`markedProfileWitnessZModTwo`. -/
theorem markedProfileWitnessZModTwo_profile :
    (minDenomLen markedProfileWitnessZModTwo 0 = 1 ∧
        minDenomPoly markedProfileWitnessZModTwo 0 = 1 ∧
        residualVec markedProfileWitnessZModTwo 0 = ![0, 0] ∧
        jumpInd markedProfileWitnessZModTwo 0 = 0) ∧
      (minDenomLen markedProfileWitnessZModTwo 1 = 1 ∧
        minDenomPoly markedProfileWitnessZModTwo 1 = 1 ∧
        residualVec markedProfileWitnessZModTwo 1 = ![1, 0] ∧
        jumpInd markedProfileWitnessZModTwo 1 = 1) ∧
      (minDenomLen markedProfileWitnessZModTwo 2 = 3 ∧
        minDenomPoly markedProfileWitnessZModTwo 2 = 1 + Polynomial.X + Polynomial.X ^ 2 ∧
        residualVec markedProfileWitnessZModTwo 2 = ![0, 0] ∧
        jumpInd markedProfileWitnessZModTwo 2 = 0) ∧
      (minDenomLen markedProfileWitnessZModTwo 3 = 3 ∧
        minDenomPoly markedProfileWitnessZModTwo 3 = 1 + Polynomial.X + Polynomial.X ^ 2 ∧
        residualVec markedProfileWitnessZModTwo 3 = ![0, 1] ∧
        jumpInd markedProfileWitnessZModTwo 3 = 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := markedProfileWitnessZModTwo_coeffs
  exact example_marked_profile_zmodTwo markedProfileWitnessZModTwo h1 h2 h3 h4 h5 h6

end MarkedProfileExample

end Papers.arxiv_2608_06299

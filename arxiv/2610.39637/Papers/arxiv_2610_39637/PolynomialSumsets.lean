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

public import PaperLib.Combinatorics.Additive.AsymmetricSumset
public import PaperLib.Combinatorics.Additive.UnrestrictedSumsetDensity
public import Papers.arxiv_2610_39637.PolynomialResidueLemmas

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Classification of Unavoidable Ordered Polynomial Sumsets

This module completes Subsection 8.1 (`sections/integers_A2.tex`, lines 25–96 and 151–198) of
Shisheng Li and Yong Su, *Solutions to several problems on infinite sumset configurations*
(`arXiv:2610.39637v1`), determining which ordered polynomial sumsets
`f(B) ⊕_< g(B) = {f(b₁) + g(b₂) : b₁, b₂ ∈ B, b₁ < b₂}` (`f, g ∈ \mathcal{P}`)
appear up to a nonnegative shift in every subset `A ⊆ ℕ_{≥ 1}` of positive density:

* **Asymptotic density inequalities (`lowerNaturalDensity_posNatSet_diff`,
  `lowerNaturalDensity_le_lowerHarmonicLogDensity`,
  `lowerHarmonicLogDensity_le_upperHarmonicLogDensity`,
  `upperHarmonicLogDensity_le_upperNaturalDensity`,
  `lowerNaturalDensity_le_upperBanachDensityNat`)**: exact complement identity
  `d̲(ℕ_{≥ 1} \ S) = 1 - d̄(S)` and full inequality chain
  `d̲(A) ≤ d̲_log(A) ≤ d̄_log(A) ≤ d̄(A) ≤ d*(A)` on `ℕ_{≥ 1}`.
* **Simultaneous avoidance for `max(deg f, deg g) ≥ 2` (`thm_u33a_neg`)**: proved completely under
  standard Lean axioms (with zero external megatheorem axioms), constructing for every `ε > 0` a
  single set `A ⊆ posNatSet` with `1 - ε < Dynamics.lowerNaturalDensity A` that avoids
  `orderedPolySumset f g B + {t}` for all `f, g ∈ \mathcal{P}` with `2 ≤ max f.degree g.degree`,
  all infinite `B ⊆ ℕ`, and all `t ∈ ℤ`.
* **Scope remarks (`rem_u33a_scope_i`, `rem_u33a_scope_ii`)**: under standard Lean axioms, the same
  dense set `A` simultaneously avoids reverse-ordered (`b₁ > b₂`) and restricted (`b₁ ≠ b₂`)
  polynomial sumsets, while outside `\mathcal{P}` the linear pair `f(x) = -x, g(x) = x` can be
  avoided at lower natural density `> 1 - ε`.
* **Positive linear case and full classification (`thm_u33a_pos`, `thm_u33a`,
  `question_3_3a_iff`, `question_3_3a_all_densities_iff`)**: combining Kousek's asymmetric ordered
  sumset theorem (`Nat.kousek_asymmetric_ordered_sumset_translate`) for `m, ℓ ≥ 1` with modular
  arithmetic progressions for degenerate slopes resolves Question §3.3(a) across upper Banach,
  upper/lower natural, and upper/lower logarithmic densities.

## Main declarations

* `Papers.arxiv_2610_39637.lowerNaturalDensity_posNatSet_diff`,
  `Papers.arxiv_2610_39637.lowerNaturalDensity_le_lowerHarmonicLogDensity`,
  `Papers.arxiv_2610_39637.lowerHarmonicLogDensity_le_upperHarmonicLogDensity`,
  `Papers.arxiv_2610_39637.upperHarmonicLogDensity_le_upperNaturalDensity`,
  `Papers.arxiv_2610_39637.lowerNaturalDensity_le_upperBanachDensityNat`: asymptotic density
  identities and inequalities.
* `Papers.arxiv_2610_39637.thm_u33a_neg`: simultaneous high-density avoidance for
  `2 ≤ max f.degree g.degree` under standard Lean axioms.
* `Papers.arxiv_2610_39637.rem_u33a_scope_i`,
  `Papers.arxiv_2610_39637.rem_u33a_scope_ii`: scope results for `b₁ > b₂`, `b₁ ≠ b₂`, and
  `f(x) = -x, g(x) = x` under standard Lean axioms.
* `Papers.arxiv_2610_39637.thm_u33a_pos`,
  `Papers.arxiv_2610_39637.thm_u33a_pos_natEval`: positive linear case via
  `Nat.kousek_asymmetric_ordered_sumset_translate`.
* `Papers.arxiv_2610_39637.IsUnavoidableOrderedPolySum`,
  `Papers.arxiv_2610_39637.thm_u33a`,
  `Papers.arxiv_2610_39637.question_3_3a_iff`,
  `Papers.arxiv_2610_39637.question_3_3a_all_densities_iff`: combined theorem and equivalence
  across all five asymptotic densities.

## Source correspondence

* `sections/integers_A2.tex`:
  * Question `\label{IA:q:u33a}` (lines 25–29) and density invariance (lines 53–56):
    `IsUnavoidableOrderedPolySum`, `question_3_3a_iff`, `question_3_3a_all_densities_iff`.
  * Theorem `\label{IA:thm:u33a}` (`\label{IA:it:u33a-pos}`,
    lines 41–51, 151–192): `thm_u33a_pos`, `thm_u33a_neg`, `thm_u33a`.
  * Remark `\label{IA:rem:u33a-scope}`(i),(ii) (lines 68–76): `rem_u33a_scope_i`,
    `rem_u33a_scope_ii`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Filter Polynomial Set
open scoped Pointwise Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Asymptotic Density Complement and Logarithmic-Natural-Banach Sandwich -/

section DensityInequalities

private lemma prefixCardIcc_posNatSet_diff_add (S : Set ℕ) (N : ℕ) :
    Dynamics.prefixCardIcc (posNatSet \ S) N + Dynamics.prefixCardIcc S N = N := by
  classical
  simp only [Dynamics.prefixCardIcc_eq_card_filter]
  rw [← Finset.card_union_of_disjoint]
  · have hunion :
        (Finset.Icc 1 N).filter (· ∈ posNatSet \ S) ∪ (Finset.Icc 1 N).filter (· ∈ S) =
          Finset.Icc 1 N := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Set.mem_sdiff,
        mem_posNatSet_iff]
      by_cases hxS : x ∈ S <;> tauto
    rw [hunion, Nat.card_Icc]
    omega
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Set.mem_sdiff] at hx1 hx2
    exact hx1.2.2 hx2.2

/-- Exact complement formula `d̲(ℕ_{≥ 1} \ S) = 1 - d̄(S)` on `posNatSet`. -/
theorem lowerNaturalDensity_posNatSet_diff (S : Set ℕ) :
    Dynamics.lowerNaturalDensity (posNatSet \ S) = 1 - Dynamics.upperNaturalDensity S := by
  have heq : ∀ {N : ℕ}, 1 ≤ N →
      (Dynamics.prefixCardIcc (posNatSet \ S) N : ℝ) / (N : ℝ) =
        1 - (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ) := by
    intro N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
    have hsum : (Dynamics.prefixCardIcc (posNatSet \ S) N : ℝ) +
        (Dynamics.prefixCardIcc S N : ℝ) = (N : ℝ) := by
      exact_mod_cast prefixCardIcc_posNatSet_diff_add S N
    field_simp
    linarith
  refine le_antisymm ?_ ?_
  · obtain ⟨seq, hmono, hpos, hlim⟩ :=
      Dynamics.exists_strictMono_pos_tendsto_upperNaturalDensity_Icc S
    have hlim' : Tendsto
        (fun k : ℕ ↦ (Dynamics.prefixCardIcc (posNatSet \ S) (seq k) : ℝ) / (seq k : ℝ))
        atTop (𝓝 (1 - Dynamics.upperNaturalDensity S)) := by
      have hcongr :
          (fun k : ℕ ↦ (Dynamics.prefixCardIcc (posNatSet \ S) (seq k) : ℝ) / (seq k : ℝ)) =
            fun k : ℕ ↦ 1 - (Dynamics.prefixCardIcc S (seq k) : ℝ) / (seq k : ℝ) := by
        ext k
        exact heq (hpos k)
      rw [hcongr]
      exact tendsto_const_nhds.sub hlim
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    rw [Dynamics.lowerNaturalDensity_def]
    have hfreq : ∃ᶠ N : ℕ in atTop,
        (Dynamics.prefixCardIcc (posNatSet \ S) N : ℝ) / (N : ℝ) ≤
          1 - Dynamics.upperNaturalDensity S + η := by
      rw [Filter.frequently_atTop]
      intro M
      have hev := hlim'.eventually (gt_mem_nhds (by linarith :
        1 - Dynamics.upperNaturalDensity S < 1 - Dynamics.upperNaturalDensity S + η))
      obtain ⟨k, hk⟩ := (hev.and (hmono.tendsto_atTop.eventually (eventually_ge_atTop M))).exists
      exact ⟨seq k, hk.2, hk.1.le⟩
    exact Filter.liminf_le_of_frequently_le hfreq
      (Dynamics.isBoundedUnder_ge_prefixCardIcc_div _)
  · refine le_of_forall_pos_le_add fun η hη ↦ ?_
    rw [Dynamics.lowerNaturalDensity_def]
    have hlt : Filter.limsup (fun N : ℕ ↦ (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ)) atTop <
        Dynamics.upperNaturalDensity S + η := by
      rw [← Dynamics.upperNaturalDensity_def]
      linarith
    have hev := Filter.eventually_lt_of_limsup_lt hlt (Dynamics.isBoundedUnder_prefixCardIcc_div S)
    have hle : 1 - Dynamics.upperNaturalDensity S - η ≤
        Filter.liminf
          (fun N : ℕ ↦ (Dynamics.prefixCardIcc (posNatSet \ S) N : ℝ) / (N : ℝ)) atTop := by
      refine Filter.le_liminf_of_le (Dynamics.isCoboundedUnder_ge_prefixCardIcc_div _) ?_
      filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
      rw [heq hN1]
      linarith
    linarith

private lemma prefixCardIcc_succ_sub (A : Set ℕ) (n : ℕ) :
    (Dynamics.prefixCardIcc A (n + 1) : ℝ) - (Dynamics.prefixCardIcc A n : ℝ) =
      A.indicator (fun _ : ℕ ↦ (1 : ℝ)) (n + 1) := by
  classical
  simp only [Dynamics.prefixCardIcc_eq_card_filter, Set.indicator_apply]
  by_cases hn : n + 1 ∈ A
  · have hins : (Finset.Icc 1 (n + 1)).filter (· ∈ A) =
        insert (n + 1) ((Finset.Icc 1 n).filter (· ∈ A)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hxA⟩
        rcases eq_or_lt_of_le hx2 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hx1, by omega⟩, hxA⟩
      · rintro (rfl | ⟨⟨hx1, hx2⟩, hxA⟩)
        · exact ⟨⟨by omega, le_rfl⟩, hn⟩
        · exact ⟨⟨hx1, by omega⟩, hxA⟩
    have hnot : n + 1 ∉ (Finset.Icc 1 n).filter (· ∈ A) := by
      simp [Finset.mem_filter, Finset.mem_Icc]
    rw [hins, Finset.card_insert_of_notMem hnot, ite_eq_left_iff.mpr fun h ↦ False.elim (h hn)]
    push_cast
    ring
  · have heq : (Finset.Icc 1 (n + 1)).filter (· ∈ A) = (Finset.Icc 1 n).filter (· ∈ A) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hxA⟩
        rcases eq_or_lt_of_le hx2 with rfl | hlt
        · exact False.elim (hn hxA)
        · exact ⟨⟨hx1, by omega⟩, hxA⟩
      · rintro ⟨⟨hx1, hx2⟩, hxA⟩
        exact ⟨⟨hx1, by omega⟩, hxA⟩
    rw [heq, ite_eq_right_iff.mpr fun h ↦ False.elim (hn h), sub_self]

/-- Summation by parts (Abel summation) relating `harmonicPrefixSum A N` to `prefixCardIcc A n / n`
for `N ≥ 1`. -/
private lemma harmonicPrefixSum_eq_abel (A : Set ℕ) {N : ℕ} (hN : 1 ≤ N) :
    harmonicPrefixSum A N =
      (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ) +
        ∑ n ∈ Finset.Ico 1 N,
          ((Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ)) * (1 / ((n : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction m with
  | zero =>
    rw [harmonicPrefixSum_def]
    have h1 := prefixCardIcc_succ_sub A 0
    rw [Dynamics.prefixCardIcc_zero, Nat.cast_zero, sub_zero] at h1
    simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self,
      Finset.sum_empty, add_zero, Nat.cast_one, div_one]
    rw [h1]
    by_cases hA1 : 1 ∈ A <;> simp [hA1]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hstep : harmonicPrefixSum A (m + 2) =
        harmonicPrefixSum A (m + 1) +
          A.indicator (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) (m + 2) := by
      rw [harmonicPrefixSum_def, harmonicPrefixSum_def]
      have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp [Finset.mem_Icc]
      rw [hIcc, Finset.sum_insert hnot, add_comm]
    have hind : A.indicator (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) (m + 2) =
        ((Dynamics.prefixCardIcc A (m + 2) : ℝ) - (Dynamics.prefixCardIcc A (m + 1) : ℝ)) /
          ((m + 2 : ℕ) : ℝ) := by
      have hsub := prefixCardIcc_succ_sub A (m + 1)
      change _ = ((Dynamics.prefixCardIcc A ((m + 1) + 1) : ℝ) - _) / _
      rw [hsub]
      change A.indicator (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) (m + 2) =
        A.indicator (fun _ : ℕ ↦ (1 : ℝ)) (m + 2) / ((m + 2 : ℕ) : ℝ)
      by_cases hmA : m + 2 ∈ A <;> simp [hmA, div_eq_mul_inv]
    have hIco : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotIco : m + 1 ∉ Finset.Ico 1 (m + 1) := by simp [Finset.mem_Ico]
    rw [hstep, ih hm1, hind, hIco, Finset.sum_insert hnotIco]
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm_cast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hm_cast] at hm2_ne ⊢
    field_simp
    ring

private lemma log_succ_sub_log_le (k : ℕ) :
    Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [← Real.log_div hk2.ne' hk1.ne']
  have hdiv : ((k : ℝ) + 2) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 := by
    field_simp
    ring
  rw [hdiv]
  have hexp := Real.add_one_le_exp (1 / ((k : ℝ) + 1))
  calc
    Real.log (1 / ((k : ℝ) + 1) + 1) ≤ Real.log (Real.exp (1 / ((k : ℝ) + 1))) :=
      Real.log_le_log (by positivity) hexp
    _ = 1 / ((k : ℝ) + 1) := Real.log_exp _

private lemma one_div_succ_le_log_sub_log {k : ℕ} (hk : 1 ≤ k) :
    1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hexp := Real.add_one_le_exp (-(1 / ((k : ℝ) + 1)))
  have hpos : 0 < -(1 / ((k : ℝ) + 1)) + 1 := by
    have hlt : 1 / ((k : ℝ) + 1) < 1 := (div_lt_one hk1).mpr (by linarith)
    linarith
  have hlog := Real.log_le_log hpos hexp
  rw [Real.log_exp] at hlog
  have hdiv : -(1 / ((k : ℝ) + 1)) + 1 = (k : ℝ) / ((k : ℝ) + 1) := by
    field_simp
    ring
  rw [hdiv, Real.log_div hk0.ne' hk1.ne'] at hlog
  linarith

private lemma sum_Ico_one_div_succ_ge {N₀ N : ℕ} (hle : N₀ ≤ N) :
    Real.log ((N : ℝ) + 1) - Real.log ((N₀ : ℝ) + 1) ≤
      ∑ n ∈ Finset.Ico N₀ N, 1 / ((n : ℝ) + 1) := by
  have hsum : ∑ n ∈ Finset.Ico N₀ N, (Real.log (((n + 1 : ℕ) : ℝ) + 1) - Real.log ((n : ℝ) + 1)) =
      Real.log ((N : ℝ) + 1) - Real.log ((N₀ : ℝ) + 1) :=
    Finset.sum_Ico_sub (fun m : ℕ ↦ Real.log ((m : ℝ) + 1)) hle
  rw [← hsum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hc : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
  rw [hc]
  exact log_succ_sub_log_le n

private lemma sum_Ico_one_div_succ_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ico 1 N, 1 / ((n : ℝ) + 1) ≤ Real.log (N : ℝ) := by
  have hsum : ∑ n ∈ Finset.Ico 1 N, (Real.log (((n + 1 : ℕ) : ℝ)) - Real.log (n : ℝ)) =
      Real.log (N : ℝ) - Real.log ((1 : ℕ) : ℝ) :=
    Finset.sum_Ico_sub (fun m : ℕ ↦ Real.log (m : ℝ)) hN
  rw [Nat.cast_one, Real.log_one, sub_zero] at hsum
  rw [← hsum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact one_div_succ_le_log_sub_log (Finset.mem_Ico.mp hn).1

private lemma harmonicPrefixSum_le_one_add_log (A : Set ℕ) {N : ℕ} (hN : 1 ≤ N) :
    harmonicPrefixSum A N ≤ 1 + Real.log (N : ℝ) := by
  rw [harmonicPrefixSum_eq_abel A hN]
  refine add_le_add (Dynamics.prefixCardIcc_div_le_one A N) ?_
  refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (sum_Ico_one_div_succ_le hN)
  calc
    ((Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ)) * (1 / ((n : ℝ) + 1))
        ≤ 1 * (1 / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (Dynamics.prefixCardIcc_div_le_one A n) (by positivity)
    _ = 1 / ((n : ℝ) + 1) := one_mul _

private lemma isBoundedUnder_harmonicPrefixSum_div_log (A : Set ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun N : ℕ ↦ harmonicPrefixSum A N / Real.log (N : ℝ)) := by
  refine ⟨1 / Real.log 2 + 1, eventually_map.mpr ?_⟩
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlogN_pos : 0 < Real.log (N : ℝ) := hlog2.trans_le hlogN
  calc
    harmonicPrefixSum A N / Real.log (N : ℝ)
        ≤ (1 + Real.log (N : ℝ)) / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_right (harmonicPrefixSum_le_one_add_log A (by omega)) hlogN_pos.le
    _ = 1 / Real.log (N : ℝ) + 1 := by
      rw [add_div, div_self hlogN_pos.ne']
    _ ≤ 1 / Real.log 2 + 1 := by
      linarith [one_div_le_one_div_of_le hlog2 hlogN]

private lemma isCoboundedUnder_ge_harmonicPrefixSum_div_log (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun N : ℕ ↦ harmonicPrefixSum A N / Real.log (N : ℝ)) :=
  (isBoundedUnder_harmonicPrefixSum_div_log A).isCobounded_ge

private lemma isBoundedUnder_ge_harmonicPrefixSum_div_log (A : Set ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun N : ℕ ↦ harmonicPrefixSum A N / Real.log (N : ℝ)) := by
  refine ⟨0, eventually_map.mpr ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact div_nonneg (harmonicPrefixSum_nonneg A N)
    (Real.log_nonneg (by exact_mod_cast hN))

private lemma isCoboundedUnder_harmonicPrefixSum_div_log (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun N : ℕ ↦ harmonicPrefixSum A N / Real.log (N : ℝ)) :=
  (isBoundedUnder_ge_harmonicPrefixSum_div_log A).isCobounded_le

/-- Lower harmonic logarithmic density is bounded above by upper harmonic logarithmic density. -/
theorem lowerHarmonicLogDensity_le_upperHarmonicLogDensity (A : Set ℕ) :
    lowerHarmonicLogDensity A ≤ upperHarmonicLogDensity A := by
  rw [lowerHarmonicLogDensity_def, upperHarmonicLogDensity_def]
  exact Filter.liminf_le_limsup
    (isBoundedUnder_harmonicPrefixSum_div_log A)
    (isBoundedUnder_ge_harmonicPrefixSum_div_log A)

/-- Lower natural density bounds lower harmonic logarithmic density from below:
`d̲(A) ≤ d̲_log(A)` for every `A : Set ℕ`. -/
theorem lowerNaturalDensity_le_lowerHarmonicLogDensity (A : Set ℕ) :
    Dynamics.lowerNaturalDensity A ≤ lowerHarmonicLogDensity A := by
  have hnn : 0 ≤ lowerHarmonicLogDensity A := by
    rw [lowerHarmonicLogDensity_def]
    refine Filter.le_liminf_of_le (isCoboundedUnder_ge_harmonicPrefixSum_div_log A) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact div_nonneg (harmonicPrefixSum_nonneg A N) (Real.log_nonneg (by exact_mod_cast hN))
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  by_cases hα : Dynamics.lowerNaturalDensity A - η / 2 ≤ 0
  · linarith
  push Not at hα
  set α := Dynamics.lowerNaturalDensity A - η / 2
  have hlt : α < Dynamics.lowerNaturalDensity A := by dsimp only [α]; linarith
  rw [Dynamics.lowerNaturalDensity_def] at hlt
  have hev := Filter.eventually_lt_of_lt_liminf hlt (Dynamics.isBoundedUnder_ge_prefixCardIcc_div A)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  have hN₀1 : 1 ≤ N₀ := (hN₀ N₀ le_rfl).2
  have hlim_log : Tendsto
      (fun N : ℕ ↦ α * Real.log ((N₀ : ℝ) + 1) / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev_log := hlim_log.eventually (gt_mem_nhds (half_pos hη))
  rw [lowerHarmonicLogDensity_def]
  have hmain : Dynamics.lowerNaturalDensity A - η ≤
      Filter.liminf (fun N : ℕ ↦ harmonicPrefixSum A N / Real.log (N : ℝ)) atTop := by
    refine Filter.le_liminf_of_le (isCoboundedUnder_ge_harmonicPrefixSum_div_log A) ?_
    filter_upwards [eventually_ge_atTop (max N₀ 2), hev_log] with N hN hlog_err
    have hNN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
    have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
    rw [harmonicPrefixSum_eq_abel A (by omega)]
    have hsub : Finset.Ico N₀ N ⊆ Finset.Ico 1 N :=
      Finset.Ico_subset_Ico hN₀1 le_rfl
    have hsum_ge :
        α * (Real.log (N : ℝ) - Real.log ((N₀ : ℝ) + 1)) ≤
          ∑ n ∈ Finset.Ico 1 N,
            ((Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ)) * (1 / ((n : ℝ) + 1)) := by
      calc
        α * (Real.log (N : ℝ) - Real.log ((N₀ : ℝ) + 1))
            ≤ α * (Real.log ((N : ℝ) + 1) - Real.log ((N₀ : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hα.le
          linarith [Real.log_le_log (by positivity : (0 : ℝ) < N) (by linarith : (N : ℝ) ≤ N + 1)]
        _ ≤ α * ∑ n ∈ Finset.Ico N₀ N, 1 / ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (sum_Ico_one_div_succ_ge hNN₀) hα.le
        _ = ∑ n ∈ Finset.Ico N₀ N, α * (1 / ((n : ℝ) + 1)) := Finset.mul_sum _ _ _
        _ ≤ ∑ n ∈ Finset.Ico N₀ N,
              ((Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ)) * (1 / ((n : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          exact mul_le_mul_of_nonneg_right (hN₀ n (Finset.mem_Ico.mp hn).1).1.le (by positivity)
        _ ≤ ∑ n ∈ Finset.Ico 1 N,
              ((Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ)) * (1 / ((n : ℝ) + 1)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ ?_
          exact mul_nonneg (Dynamics.prefixCardIcc_div_nonneg A n) (by positivity)
    have hdiv : α - α * Real.log ((N₀ : ℝ) + 1) / Real.log (N : ℝ) ≤
        ((Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ) +
          ∑ n ∈ Finset.Ico 1 N,
            ((Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ)) * (1 / ((n : ℝ) + 1))) /
          Real.log (N : ℝ) := by
      rw [le_div_iff₀ hlogN]
      have h0 := Dynamics.prefixCardIcc_div_nonneg A N
      have hsimp : (α - α * Real.log ((N₀ : ℝ) + 1) / Real.log (N : ℝ)) * Real.log (N : ℝ) =
          α * (Real.log (N : ℝ) - Real.log ((N₀ : ℝ) + 1)) := by
        field_simp
      linarith
    have hα_eq : α = Dynamics.lowerNaturalDensity A - η / 2 := rfl
    linarith
  linarith

/-- Upper harmonic logarithmic density is bounded above by upper natural density:
`d̄_log(A) ≤ d̄(A)` for every `A : Set ℕ`. -/
theorem upperHarmonicLogDensity_le_upperNaturalDensity (A : Set ℕ) :
    upperHarmonicLogDensity A ≤ Dynamics.upperNaturalDensity A := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set β := Dynamics.upperNaturalDensity A + η / 2
  have hβpos : 0 < β := by
    dsimp only [β]
    linarith [Dynamics.upperNaturalDensity_nonneg A]
  have hlt : Dynamics.upperNaturalDensity A < β := by dsimp only [β]; linarith
  rw [Dynamics.upperNaturalDensity_def] at hlt
  have hev := Filter.eventually_lt_of_limsup_lt hlt (Dynamics.isBoundedUnder_prefixCardIcc_div A)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  have hN₀1 : 1 ≤ N₀ := (hN₀ N₀ le_rfl).2
  have hlim_log : Tendsto
      (fun N : ℕ ↦ ((1 : ℝ) + (N₀ : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev_log := hlim_log.eventually (gt_mem_nhds (half_pos hη))
  rw [upperHarmonicLogDensity_def]
  refine Filter.limsup_le_of_le (isCoboundedUnder_harmonicPrefixSum_div_log A) ?_
  filter_upwards [eventually_ge_atTop (max N₀ 2), hev_log] with N hN hlog_err
  have hNN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
  rw [harmonicPrefixSum_eq_abel A (by omega)]
  have hsplit : Finset.Ico 1 N = Finset.Ico 1 N₀ ∪ Finset.Ico N₀ N :=
    (Finset.Ico_union_Ico_eq_Ico hN₀1 hNN₀).symm
  have hdisj : Disjoint (Finset.Ico 1 N₀) (Finset.Ico N₀ N) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have h1 := (Finset.mem_Ico.mp hn1).2
    have h2 := (Finset.mem_Ico.mp hn2).1
    omega
  have hhead : ∑ n ∈ Finset.Ico 1 N₀,
      ((Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ)) * (1 / ((n : ℝ) + 1)) ≤ (N₀ : ℝ) := by
    calc
      ∑ n ∈ Finset.Ico 1 N₀,
          ((Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ)) * (1 / ((n : ℝ) + 1))
          ≤ ∑ _n ∈ Finset.Ico 1 N₀, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have h1 := Dynamics.prefixCardIcc_div_le_one A n
        have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        nlinarith [Dynamics.prefixCardIcc_div_nonneg A n]
      _ = ((Finset.Ico 1 N₀).card : ℝ) := by simp
      _ ≤ (N₀ : ℝ) := by
        rw [Nat.card_Ico]
        exact_mod_cast Nat.sub_le N₀ 1
  have htail : ∑ n ∈ Finset.Ico N₀ N,
      ((Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ)) * (1 / ((n : ℝ) + 1)) ≤
        β * Real.log (N : ℝ) := by
    calc
      ∑ n ∈ Finset.Ico N₀ N,
          ((Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ)) * (1 / ((n : ℝ) + 1))
          ≤ ∑ n ∈ Finset.Ico N₀ N, β * (1 / ((n : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        exact mul_le_mul_of_nonneg_right (hN₀ n (Finset.mem_Ico.mp hn).1).1.le (by positivity)
      _ ≤ ∑ n ∈ Finset.Ico 1 N, β * (1 / ((n : ℝ) + 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hN₀1 le_rfl)
          fun n _ _ ↦ by positivity
      _ = β * ∑ n ∈ Finset.Ico 1 N, 1 / ((n : ℝ) + 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ β * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_Ico_one_div_succ_le (by omega)) hβpos.le
  rw [hsplit, Finset.sum_union hdisj, div_le_iff₀ hlogN]
  have h0 := Dynamics.prefixCardIcc_div_le_one A N
  have herr : (1 : ℝ) + (N₀ : ℝ) < (η / 2) * Real.log (N : ℝ) :=
    (div_lt_iff₀ hlogN).mp hlog_err
  have hβ_eq : β = Dynamics.upperNaturalDensity A + η / 2 := rfl
  nlinarith

/-- Lower natural density is bounded above by upper Banach density: `d̲(A) ≤ d*(A)`. -/
theorem lowerNaturalDensity_le_upperBanachDensityNat (A : Set ℕ) :
    Dynamics.lowerNaturalDensity A ≤ Dynamics.upperBanachDensityNat A :=
  (Dynamics.lowerNaturalDensity_le_upperNaturalDensity A).trans
    (Dynamics.upperNaturalDensity_le_upperBanachDensityNat A)

end DensityInequalities

/-! ### 2. High-Density Avoidance for `max(deg f, deg g) ≥ 2` and Scope Remarks -/

section Avoidance

private lemma coeffList_getD_eq (p : Polynomial ℚ) (i : ℕ) :
    ((List.range (p.natDegree + 1)).map p.coeff).getD i 0 = p.coeff i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : i < p.natDegree + 1
  · rw [List.getElem?_range h]
    simp
  · rw [List.getElem?_eq_none (by simpa using h)]
    simp only [Option.map_none, Option.getD_none]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma countable_ratPolynomial : Countable (Polynomial ℚ) := by
  refine Function.Injective.countable
    (f := fun p : Polynomial ℚ ↦ (List.range (p.natDegree + 1)).map p.coeff) ?_
  intro p q hpq
  ext i
  rw [← coeffList_getD_eq p i, ← coeffList_getD_eq q i]
  exact congrArg (fun L ↦ L.getD i 0) hpq

private lemma exists_infinite_inter_zmod_eq {B : Set ℕ} (hB : B.Infinite) {L : ℕ} (hL : 1 ≤ L) :
    ∃ r : ZMod L, (B ∩ {b : ℕ | (b : ZMod L) = r}).Infinite := by
  have : NeZero L := ⟨Nat.pos_iff_ne_zero.mp hL⟩
  by_contra hcon
  push Not at hcon
  apply hB
  have hunion : B = ⋃ r : ZMod L, (B ∩ {b : ℕ | (b : ZMod L) = r}) := by
    ext b
    simp
  rw [hunion]
  exact Set.finite_iUnion hcon

private lemma IsNatValuedRatPoly.tendsto_eval_atTop {f : Polynomial ℚ} (hf : IsNatValuedRatPoly f)
    (hdeg : 1 ≤ f.natDegree) :
    Tendsto (fun b : ℕ ↦ f.eval (b : ℚ)) atTop atTop :=
  (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg
    (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg)
    (hf.leadingCoeff_pos_of_natDegree_pos hdeg).le).comp tendsto_natCast_atTop_atTop

/-- Whenever `f, g ∈ \mathcal{P}` satisfy `2 ≤ max f.degree g.degree` and `B ⊆ ℕ` is infinite,
`orderedPolySumset f g B` is infinite. -/
theorem IsNatValuedRatPoly.infinite_orderedPolySumset {f g : Polynomial ℚ}
    (hf : IsNatValuedRatPoly f) (hg : IsNatValuedRatPoly g)
    (hdeg : (2 : WithBot ℕ) ≤ max f.degree g.degree) {B : Set ℕ} (hB : B.Infinite) :
    (orderedPolySumset f g B).Infinite := by
  intro hfin
  obtain ⟨C, hC⟩ := hfin.bddAbove
  rcases Nat.eq_zero_or_pos g.natDegree with hg0 | hgpos
  · have hgd : g.degree ≤ 0 := Polynomial.natDegree_le_iff_degree_le.mp hg0.le
    have hfd : (2 : WithBot ℕ) ≤ f.degree := by
      rcases le_max_iff.mp hdeg with h1 | h2
      · exact h1
      · exact False.elim ((by decide : ¬ ((2 : WithBot ℕ) ≤ 0)) (h2.trans hgd))
    have hf0 : f ≠ 0 := by rintro rfl; simp at hfd
    have hfdeg : 1 ≤ f.natDegree := by
      rw [Polynomial.degree_eq_natDegree hf0] at hfd
      have h2 : ((2 : ℕ) : WithBot ℕ) ≤ (f.natDegree : WithBot ℕ) := hfd
      have h2' : 2 ≤ f.natDegree := WithBot.coe_le_coe.mp h2
      omega
    have hgc : ∀ b : ℚ, g.eval b = g.coeff 0 := fun b ↦ by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hg0]
      simp
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((hf.tendsto_eval_atTop hfdeg).eventually (eventually_gt_atTop (C - g.coeff 0)))
    obtain ⟨b₁, hb₁, hb₁N⟩ := hB.exists_gt N₀
    obtain ⟨b₂, hb₂, hb₂N⟩ := hB.exists_gt b₁
    have hmem : f.eval (b₁ : ℚ) + g.eval (b₂ : ℚ) ∈ orderedPolySumset f g B :=
      ⟨b₁, hb₁, b₂, hb₂, hb₂N, rfl⟩
    have hle := hC hmem
    have hgt := hN₀ b₁ hb₁N.le
    rw [hgc] at hle
    linarith
  · obtain ⟨b₁, hb₁⟩ := hB.nonempty
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((hg.tendsto_eval_atTop hgpos).eventually (eventually_gt_atTop (C - f.eval (b₁ : ℚ))))
    obtain ⟨b₂, hb₂, hb₂N⟩ := hB.exists_gt (max b₁ N₀)
    have hmem : f.eval (b₁ : ℚ) + g.eval (b₂ : ℚ) ∈ orderedPolySumset f g B :=
      ⟨b₁, hb₁, b₂, hb₂, (le_max_left b₁ N₀).trans_lt hb₂N, rfl⟩
    have hle := hC hmem
    have hgt := hN₀ b₂ ((le_max_right b₁ N₀).trans_lt hb₂N).le
    linarith

/-- For `f(x) = -x`, `g(x) = x` and any infinite `B ⊆ ℕ`, `orderedPolySumset (-X) X B`
(`{b₂ - b₁ : b₁, b₂ ∈ B, b₁ < b₂}`) is infinite. -/
theorem infinite_orderedPolySumset_neg_X_X {B : Set ℕ} (hB : B.Infinite) :
    (orderedPolySumset (-X) X B).Infinite := by
  intro hfin
  obtain ⟨C, hC⟩ := hfin.bddAbove
  obtain ⟨b₁, hb₁⟩ := hB.nonempty
  obtain ⟨b₂, hb₂, hb₂_gt⟩ := hB.exists_gt (max b₁ (⌈C + (b₁ : ℚ)⌉₊ + 1))
  have hb₁₂ : b₁ < b₂ := (le_max_left _ _).trans_lt hb₂_gt
  have hmem : (-X : Polynomial ℚ).eval (b₁ : ℚ) + (X : Polynomial ℚ).eval (b₂ : ℚ) ∈
      orderedPolySumset (-X) X B :=
    ⟨b₁, hb₁, b₂, hb₂, hb₁₂, rfl⟩
  have hle := hC hmem
  simp only [eval_neg, eval_X] at hle
  have hceil : C + (b₁ : ℚ) ≤ ⌈C + (b₁ : ℚ)⌉₊ := Nat.le_ceil _
  have hb₂_ceil : (⌈C + (b₁ : ℚ)⌉₊ : ℚ) + 1 < (b₂ : ℚ) := by
    have hnat : ⌈C + (b₁ : ℚ)⌉₊ + 1 < b₂ := (le_max_right _ _).trans_lt hb₂_gt
    exact_mod_cast hnat
  linarith

/-- General periodic-residue avoidance principle: for any nonempty predicate `P` on pairs of
integer-valued polynomials `(f, g)` satisfying `\inf_{k \ge 1} |R_k(f + g)| / k = 0` and producing
infinite ordered sumsets on infinite subsets of `ℕ`, every `ε > 0` admits `A ⊆ posNatSet` with
`1 - ε < Dynamics.lowerNaturalDensity A` simultaneously avoiding `orderedPolySumset f g B + {t}`
for all `(f, g)` satisfying `P`, all infinite `B ⊆ ℕ`, and all `t ∈ ℤ`. -/
private theorem exists_dense_set_avoiding_orderedPolySumset
    (P : Polynomial ℚ → Polynomial ℚ → Prop)
    (hP_ne : ∃ f g : Polynomial ℚ, P f g)
    (hP_int : ∀ {f g : Polynomial ℚ}, P f g → IsIntValuedRatPoly f ∧ IsIntValuedRatPoly g)
    (hP_rk : ∀ {f g : Polynomial ℚ}, P f g → ∀ {η : ℝ}, 0 < η →
      ∃ k : ℕ, 1 ≤ k ∧ ((polyResidueImage (f + g) k).ncard : ℝ) / (k : ℝ) < η)
    (hP_inf : ∀ {f g : Polynomial ℚ}, P f g → ∀ {B' : Set ℕ}, B'.Infinite →
      (orderedPolySumset f g B').Infinite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set ℕ, A ⊆ posNatSet ∧ 1 - ε < Dynamics.lowerNaturalDensity A ∧
      ∀ f g : Polynomial ℚ, P f g →
        ∀ B : Set ℕ, B.Infinite → ∀ t : ℤ,
          ¬ (orderedPolySumset f g B + {(t : ℚ)} ⊆ (Nat.cast : ℕ → ℚ) '' A) := by
  have : Countable (Polynomial ℚ) := countable_ratPolynomial
  let T := {q : Polynomial ℚ × Polynomial ℚ × ℤ // P q.1 q.2.1}
  obtain ⟨f₀, g₀, hf₀g₀⟩ := hP_ne
  have : Nonempty T := ⟨⟨(f₀, g₀, 0), hf₀g₀⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat T
  have hk : ∀ j : ℕ, ∃ k : ℕ, 1 ≤ k ∧
      ((polyResidueImage ((e j).1.1 + (e j).1.2.1) k).ncard : ℝ) / (k : ℝ) <
        (ε / 2) / 2 ^ j :=
    fun j ↦ hP_rk (e j).2 (by positivity)
  choose k hk1 hk_lt using hk
  let δ : ℕ → ℝ := fun j ↦
    ((polyResidueImage ((e j).1.1 + (e j).1.2.1) (k j)).ncard : ℝ) / (k j : ℝ)
  let E : ℕ → Set ℕ := fun j ↦
    {x : ℕ | 1 ≤ x ∧
      (((x : ℤ) - (e j).1.2.2 : ℤ) : ZMod (k j)) ∈
        polyResidueImage ((e j).1.1 + (e j).1.2.1) (k j)}
  have hEdens : ∀ j : ℕ, HasNaturalDensity (E j) (δ j) :=
    fun j ↦ hasNaturalDensity_periodic (hk1 j) _ _
  have hδ0 : ∀ j : ℕ, 0 ≤ δ j := fun j ↦ (hEdens j).nonneg
  have hδs : Summable δ :=
    Summable.of_nonneg_of_le hδ0 (fun j ↦ (hk_lt j).le) (summable_geometric_two' ε)
  have hδsum : ∑' j : ℕ, δ j < ε := by
    have hlt := Summable.tsum_lt_tsum_of_nonneg (i := 0) hδ0 (fun j ↦ (hk_lt j).le)
      (hk_lt 0) (summable_geometric_two' ε)
    rwa [tsum_geometric_two'] at hlt
  obtain ⟨S, _, hSfin, _, hSdens⟩ := lem_subadd E δ hEdens hδs
  refine ⟨posNatSet \ S, Set.sdiff_subset, ?_, ?_⟩
  · rw [lowerNaturalDensity_posNatSet_diff]
    linarith
  · intro f g hfg B hB t hsub
    obtain ⟨j, hj⟩ := he ⟨(f, g, t), hfg⟩
    have hej : (e j).1 = (f, g, t) := congrArg Subtype.val hj
    obtain ⟨hf_int, hg_int⟩ := hP_int hfg
    obtain ⟨Df, hDf, Ff, hFf⟩ := exists_pos_nat_smul_intPoly f
    obtain ⟨Dg, hDg, Fg, hFg⟩ := exists_pos_nat_smul_intPoly g
    let L : ℕ := Df * Dg * k j
    have hL1 : 1 ≤ L := Nat.mul_pos (Nat.mul_pos hDf hDg) (hk1 j)
    obtain ⟨r, hr⟩ := exists_infinite_inter_zmod_eq hB hL1
    let B' : Set ℕ := B ∩ {b : ℕ | (b : ZMod L) = r}
    obtain ⟨n, hn⟩ := hr.nonempty
    have hcong : ∀ b ∈ B', (b : ℤ) ≡ (n : ℤ) [ZMOD (L : ℤ)] := by
      intro b hb
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_natCast]
      exact hb.2.trans hn.2.symm
    have himg_sub : orderedPolySumset f g B' + {(t : ℚ)} ⊆ (Nat.cast : ℕ → ℚ) '' (E j \ S) := by
      rintro z ⟨x, ⟨b₁, hb₁, b₂, hb₂, hlt, rfl⟩, y, hy, rfl⟩
      rw [Set.mem_singleton_iff.mp hy]
      have hz_mem : f.eval (b₁ : ℚ) + g.eval (b₂ : ℚ) + (t : ℚ) ∈
          orderedPolySumset f g B + {(t : ℚ)} :=
        Set.add_mem_add ⟨b₁, hb₁.1, b₂, hb₂.1, hlt, rfl⟩ (Set.mem_singleton (t : ℚ))
      obtain ⟨a, ha, ha_eq⟩ := hsub hz_mem
      refine ⟨a, ⟨⟨ha.1, ?_⟩, ha.2⟩, ha_eq⟩
      have hd1 : intEval f b₁ ≡ intEval f n [ZMOD (k j : ℤ)] := by
        refine intEval_modEq_of_smul_intPoly hf_int hDf hFf ?_
        exact (hcong b₁ hb₁).of_dvd ⟨(Dg : ℤ), by dsimp only [L]; push_cast; ring⟩
      have hd2 : intEval g b₂ ≡ intEval g n [ZMOD (k j : ℤ)] := by
        refine intEval_modEq_of_smul_intPoly hg_int hDg hFg ?_
        exact (hcong b₂ hb₂).of_dvd ⟨(Df : ℤ), by dsimp only [L]; push_cast; ring⟩
      have haz : (a : ℤ) = intEval f b₁ + intEval g b₂ + t := by
        have hq : ((a : ℤ) : ℚ) = ((intEval f b₁ + intEval g b₂ + t : ℤ) : ℚ) := by
          push_cast
          rw [intEval_coe_eq_eval hf_int, intEval_coe_eq_eval hg_int]
          push_cast
          exact ha_eq
        exact_mod_cast hq
      have hmod : (a : ℤ) - t ≡ intEval f n + intEval g n [ZMOD (k j : ℤ)] := by
        have heq_sub : (a : ℤ) - t = intEval f b₁ + intEval g b₂ := by omega
        rw [heq_sub]
        exact hd1.add hd2
      have hej1 : (e j).1.1 = f := congrArg Prod.fst hej
      have hej2 : (e j).1.2.1 = g := congrArg (fun p ↦ p.2.1) hej
      have hej3 : (e j).1.2.2 = t := congrArg (fun p ↦ p.2.2) hej
      rw [hej1, hej2, hej3]
      refine ⟨n, intEval f n + intEval g n, ?_, ?_⟩
      · rw [eval_add, ← intEval_coe_eq_eval hf_int, ← intEval_coe_eq_eval hg_int, Int.cast_add]
      · exact ((ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod).symm
    have hshift_inf : (orderedPolySumset f g B' + {(t : ℚ)}).Infinite := by
      rw [Set.add_singleton]
      exact (hP_inf hfg hr).image fun u _ v _ huv ↦ add_right_cancel huv
    exact hshift_inf (((hSfin j).image (Nat.cast : ℕ → ℚ)).subset himg_sub)

/-- Simultaneous high-density avoidance when `max(deg f, deg g) ≥ 2`: for every `ε > 0`, there
exists `A ⊆ posNatSet` with `1 - ε < Dynamics.lowerNaturalDensity A` such that for all
`f, g ∈ \mathcal{P}` with `2 ≤ max f.degree g.degree`, all infinite `B ⊆ ℕ`, and all `t ∈ ℤ`,
`orderedPolySumset f g B + {t}` is not contained in `(Nat.cast : ℕ → ℚ) '' A`. Proved completely
under standard Lean axioms. -/
theorem thm_u33a_neg {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set ℕ, A ⊆ posNatSet ∧ 1 - ε < Dynamics.lowerNaturalDensity A ∧
      ∀ f g : Polynomial ℚ, IsNatValuedRatPoly f → IsNatValuedRatPoly g →
        (2 : WithBot ℕ) ≤ max f.degree g.degree →
          ∀ B : Set ℕ, B.Infinite → ∀ t : ℤ,
            ¬ (orderedPolySumset f g B + {(t : ℚ)} ⊆ (Nat.cast : ℕ → ℚ) '' A) := by
  let P : Polynomial ℚ → Polynomial ℚ → Prop := fun f g ↦
    IsNatValuedRatPoly f ∧ IsNatValuedRatPoly g ∧ (2 : WithBot ℕ) ≤ max f.degree g.degree
  obtain ⟨A, hApos, hAdens, hAavoid⟩ := exists_dense_set_avoiding_orderedPolySumset P
    ⟨X ^ 2, 0, isNatValuedRatPoly_X.pow 2, isNatValuedRatPoly_zero, by simp⟩
    (fun ⟨hf, hg, _⟩ ↦ ⟨hf.isIntValuedRatPoly, hg.isIntValuedRatPoly⟩)
    (fun ⟨hf, hg, hdeg⟩ _ hη ↦ lem_Rk (hf.isIntValuedRatPoly.add hg.isIntValuedRatPoly)
      (by rwa [hf.degree_add hg]) hη)
    (fun ⟨hf, hg, hdeg⟩ _ hB' ↦ hf.infinite_orderedPolySumset hg hdeg hB')
    hε
  exact ⟨A, hApos, hAdens, fun f g hf hg hdeg B hB t ↦ hAavoid f g ⟨hf, hg, hdeg⟩ B hB t⟩

/-- Order-independence of avoidance: the dense set `A ⊆ posNatSet` from `thm_u33a_neg`
simultaneously avoids `<` (`orderedPolySumset`), `>` (`revOrderedPolySumset`), and `≠`
(`restrictedPolySumset`) for all `f, g ∈ \mathcal{P}` with `2 ≤ max f.degree g.degree`, all
infinite `B ⊆ ℕ`, and all `t ∈ ℤ`. -/
theorem rem_u33a_scope_i {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set ℕ, A ⊆ posNatSet ∧ 1 - ε < Dynamics.lowerNaturalDensity A ∧
      ∀ f g : Polynomial ℚ, IsNatValuedRatPoly f → IsNatValuedRatPoly g →
        (2 : WithBot ℕ) ≤ max f.degree g.degree →
          ∀ B : Set ℕ, B.Infinite → ∀ t : ℤ,
            ¬ (orderedPolySumset f g B + {(t : ℚ)} ⊆ (Nat.cast : ℕ → ℚ) '' A) ∧
            ¬ (revOrderedPolySumset f g B + {(t : ℚ)} ⊆ (Nat.cast : ℕ → ℚ) '' A) ∧
            ¬ (restrictedPolySumset f g B + {(t : ℚ)} ⊆ (Nat.cast : ℕ → ℚ) '' A) := by
  obtain ⟨A, hApos, hAdens, hAavoid⟩ := thm_u33a_neg hε
  refine ⟨A, hApos, hAdens, fun f g hf hg hdeg B hB t ↦ ⟨hAavoid f g hf hg hdeg B hB t, ?_, ?_⟩⟩
  · rw [revOrderedPolySumset_eq_swap]
    exact hAavoid g f hg hf (by rwa [max_comm]) B hB t
  · intro hsub
    refine hAavoid f g hf hg hdeg B hB t (Set.Subset.trans ?_ hsub)
    rw [restrictedPolySumset_eq_union]
    exact Set.add_subset_add_right Set.subset_union_left

/-- Failure of the degree `≤ 1` classification outside `\mathcal{P}`: the linear polynomials
`f(x) = -x` and `g(x) = x` satisfy `deg f ≤ 1`, `deg g ≤ 1`, `f ∉ \mathcal{P}`, and
`|R_k(f + g)| = 1` (`k ≥ 1`), and for every `ε > 0` there exists `A ⊆ posNatSet` with
`1 - ε < Dynamics.lowerNaturalDensity A` avoiding `orderedPolySumset (-X) X B + {t}` for all
infinite `B ⊆ ℕ` and all `t ∈ ℤ`. -/
theorem rem_u33a_scope_ii {ε : ℝ} (hε : 0 < ε) :
    (-X : Polynomial ℚ).degree ≤ 1 ∧ (X : Polynomial ℚ).degree ≤ 1 ∧
      ¬ IsNatValuedRatPoly (-X) ∧
      (∀ k : ℕ, 1 ≤ k → (polyResidueImage ((-X : Polynomial ℚ) + X) k).ncard = 1) ∧
      ∃ A : Set ℕ, A ⊆ posNatSet ∧ 1 - ε < Dynamics.lowerNaturalDensity A ∧
        ∀ B : Set ℕ, B.Infinite → ∀ t : ℤ,
          ¬ (orderedPolySumset (-X) X B + {(t : ℚ)} ⊆ (Nat.cast : ℕ → ℚ) '' A) := by
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩
  · intro hnat
    obtain ⟨m, hm⟩ := hnat 1 le_rfl
    simp only [eval_neg, eval_X, Nat.cast_one] at hm
    have hnn : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    linarith
  · intro k hk
    rw [neg_add_cancel]
    exact polyResidueImage_zero_ncard hk
  · let P : Polynomial ℚ → Polynomial ℚ → Prop := fun f g ↦ f = -X ∧ g = X
    obtain ⟨A, hApos, hAdens, hAavoid⟩ := exists_dense_set_avoiding_orderedPolySumset P
      ⟨-X, X, rfl, rfl⟩
      (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨isIntValuedRatPoly_X.neg, isIntValuedRatPoly_X⟩)
      (by
        rintro _ _ ⟨rfl, rfl⟩ η hη
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
        refine ⟨k + 1, Nat.succ_pos k, ?_⟩
        rw [neg_add_cancel, polyResidueImage_zero_ncard (Nat.succ_pos k), Nat.cast_one]
        simpa [Nat.cast_add, Nat.cast_one] using hk)
      (by rintro _ _ ⟨rfl, rfl⟩ B' hB'; exact infinite_orderedPolySumset_neg_X_X hB')
      hε
    exact ⟨A, hApos, hAdens, fun B hB t ↦ hAavoid (-X) X ⟨rfl, rfl⟩ B hB t⟩

end Avoidance

/-! ### 3. Positive Linear Case and Exact Classification of Question §3.3(a) -/

section PositiveAndClassification

/-- Every infinite subset `A ⊆ ℕ` contains a shifted arithmetic progression `n * B + c₀ + t` for an
infinite `B ⊆ posNatSet` and a natural shift `t : ℕ` (`n ≥ 1`, `c₀ ∈ ℤ`). -/
private lemma exists_infinite_progression_in_infinite_set {A : Set ℕ} (hA : A.Infinite) {n : ℕ}
    (hn : 1 ≤ n) (c₀ : ℤ) :
    ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
      ∃ t : ℕ, ∀ b ∈ B, ∃ a ∈ A, (a : ℤ) = (n : ℤ) * (b : ℤ) + c₀ + (t : ℤ) := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  obtain ⟨r, hr⟩ := exists_infinite_inter_zmod_eq hA hn
  let q₀ : ℕ := c₀.toNat
  let A' : Set ℕ := {x : ℕ | x ∈ A ∩ {b : ℕ | (b : ZMod n) = r} ∧ q₀ < x / n}
  have hmod : ∀ x ∈ A ∩ {b : ℕ | (b : ZMod n) = r}, x % n = r.val := by
    intro x hx
    rw [← hx.2, ZMod.val_natCast]
  have hA' : A'.Infinite := by
    have hsub : A ∩ {b : ℕ | (b : ZMod n) = r} ⊆ A' ∪ Set.Iio (n * (q₀ + 1)) := by
      intro x hx
      by_cases hq : q₀ < x / n
      · exact Or.inl ⟨hx, hq⟩
      · right
        simp only [Set.mem_Iio]
        have hlt := Nat.lt_mul_div_succ x hn
        have hle : x / n + 1 ≤ q₀ + 1 := by omega
        exact hlt.trans_le (Nat.mul_le_mul_left n hle)
    intro hfin
    exact hr ((hfin.union (Set.finite_Iio _)).subset hsub)
  refine ⟨(fun x : ℕ ↦ x / n - q₀) '' A', ?_, ?_,
    ((n : ℤ) * (q₀ : ℤ) + (r.val : ℤ) - c₀).toNat, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact Nat.sub_pos_of_lt hx.2
  · refine hA'.image fun x hx y hy hxy ↦ ?_
    have h1 : x / n = y / n := by
      calc
        x / n = x / n - q₀ + q₀ := (Nat.sub_add_cancel hx.2.le).symm
        _ = y / n - q₀ + q₀ := by rw [hxy]
        _ = y / n := Nat.sub_add_cancel hy.2.le
    have h2 : x % n = y % n := by rw [hmod x hx.1, hmod y hy.1]
    calc
      x = n * (x / n) + x % n := (Nat.div_add_mod x n).symm
      _ = n * (y / n) + y % n := by rw [h1, h2]
      _ = y := Nat.div_add_mod y n
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨x, hx.1.1, ?_⟩
    have hq : c₀ ≤ (q₀ : ℤ) := Int.self_le_toNat c₀
    have hnq : (q₀ : ℤ) ≤ (n : ℤ) * (q₀ : ℤ) := by
      have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
      nlinarith [Int.natCast_nonneg q₀]
    have ht : ((((n : ℤ) * (q₀ : ℤ) + (r.val : ℤ) - c₀)).toNat : ℤ) =
        (n : ℤ) * (q₀ : ℤ) + (r.val : ℤ) - c₀ :=
      Int.toNat_of_nonneg (by have := Int.natCast_nonneg r.val; omega)
    have hsub : (((x / n - q₀ : ℕ)) : ℤ) = ((x / n : ℕ) : ℤ) - (q₀ : ℤ) := by
      have hgt := hx.2
      push_cast [Nat.cast_sub hgt.le]
      ring
    rw [ht, hsub]
    have hdiv := Nat.div_add_mod x n
    rw [hmod x hx.1] at hdiv
    have hdiv_z : (n : ℤ) * ((x / n : ℕ) : ℤ) + (r.val : ℤ) = (x : ℤ) := by
      exact_mod_cast hdiv
    linarith

/-- Positive linear case: if `f, g ∈ \mathcal{P}` satisfy `f.degree ≤ 1` and `g.degree ≤ 1`, then
every set `A : Set ℕ` with `0 < Dynamics.upperBanachDensityNat A` contains
`orderedPolySumset f g B + {t}` for some infinite `B ⊆ posNatSet` and `t : ℕ`. -/
theorem thm_u33a_pos {f g : Polynomial ℚ} (hf : IsNatValuedRatPoly f) (hg : IsNatValuedRatPoly g)
    (hdf : f.degree ≤ 1) (hdg : g.degree ≤ 1) {A : Set ℕ}
    (hA : 0 < Dynamics.upperBanachDensityNat A) :
    ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
      ∃ t : ℕ, orderedPolySumset f g B + {(t : ℚ)} ⊆ (Nat.cast : ℕ → ℚ) '' A := by
  obtain ⟨m, c, rfl⟩ := hf.eq_linear hdf
  obtain ⟨ℓ, c', rfl⟩ := hg.eq_linear hdg
  have hAinf : A.Infinite := Dynamics.infinite_of_upperBanachDensityNat_pos hA
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · obtain ⟨a, ha, hac⟩ := hAinf.exists_gt (c + c').toNat
      refine ⟨posNatSet, Subset.rfl, Set.Ici_infinite 1, ((a : ℤ) - (c + c')).toNat, ?_⟩
      rw [add_singleton_subset_natCast_image_iff]
      rintro x ⟨b₁, _, b₂, _, _, rfl⟩
      refine ⟨a, ha, ?_⟩
      have ht : ((((a : ℤ) - (c + c'))).toNat : ℤ) = (a : ℤ) - (c + c') :=
        Int.toNat_of_nonneg (by have := Int.self_le_toNat (c + c'); omega)
      have ht_q : (((((a : ℤ) - (c + c'))).toNat : ℕ) : ℚ) = (a : ℚ) - ((c : ℚ) + (c' : ℚ)) := by
        have h1 : (((((a : ℤ) - (c + c'))).toNat : ℤ) : ℚ) =
            (a : ℚ) - ((c : ℚ) + (c' : ℚ)) := by
          rw [ht]
          push_cast
          ring
        rwa [Int.cast_natCast] at h1
      simp only [Nat.cast_zero, map_zero, zero_mul, add_zero, eval_C]
      rw [ht_q]
      ring
    · obtain ⟨B, hBpos, hBinf, t, hBt⟩ :=
        exists_infinite_progression_in_infinite_set hAinf hℓ (c + c')
      refine ⟨B, hBpos, hBinf, t, ?_⟩
      rw [add_singleton_subset_natCast_image_iff]
      rintro x ⟨b₁, _, b₂, hb₂, _, rfl⟩
      obtain ⟨a, ha, hae⟩ := hBt b₂ hb₂
      refine ⟨a, ha, ?_⟩
      have ha_q : (a : ℚ) = (((ℓ : ℤ) * (b₂ : ℤ) + (c + c') + (t : ℤ) : ℤ) : ℚ) := by
        exact_mod_cast hae
      rw [ha_q]
      simp only [Nat.cast_zero, map_zero, zero_mul, add_zero, eval_add, eval_mul, eval_C, eval_X]
      push_cast
      ring
  · rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · obtain ⟨B, hBpos, hBinf, t, hBt⟩ :=
        exists_infinite_progression_in_infinite_set hAinf hm (c + c')
      refine ⟨B, hBpos, hBinf, t, ?_⟩
      rw [add_singleton_subset_natCast_image_iff]
      rintro x ⟨b₁, hb₁, b₂, _, _, rfl⟩
      obtain ⟨a, ha, hae⟩ := hBt b₁ hb₁
      refine ⟨a, ha, ?_⟩
      have ha_q : (a : ℚ) = (((m : ℤ) * (b₁ : ℤ) + (c + c') + (t : ℤ) : ℤ) : ℚ) := by
        exact_mod_cast hae
      rw [ha_q]
      simp only [Nat.cast_zero, map_zero, zero_mul, add_zero, eval_add, eval_mul, eval_C, eval_X]
      push_cast
      ring
    · obtain ⟨B, hBinf, _, t, _, hBt⟩ :=
        Nat.kousek_asymmetric_ordered_sumset_translate hm hℓ hA
      let j : ℕ := (c + c').toNat
      let B' : Set ℕ := {b : ℕ | b ∈ B ∧ j < b}
      have hB' : B'.Infinite := by
        have hsub : B ⊆ B' ∪ Set.Iic j := fun b hb ↦ by
          by_cases hgt : j < b
          · exact Or.inl ⟨hb, hgt⟩
          · exact Or.inr (not_lt.mp hgt)
        intro hfin
        exact hBinf ((hfin.union (Set.finite_Iic j)).subset hsub)
      have hinj : Set.InjOn (fun b : ℕ ↦ b - j) B' := fun x hx y hy hxy ↦ by
        change x - j = y - j at hxy
        calc
          x = x - j + j := (Nat.sub_add_cancel hx.2.le).symm
          _ = y - j + j := by rw [hxy]
          _ = y := Nat.sub_add_cancel hy.2.le
      refine ⟨(fun b : ℕ ↦ b - j) '' B', ?_, hB'.image hinj,
        ((t : ℤ) + ((m : ℤ) + (ℓ : ℤ)) * (j : ℤ) - (c + c')).toNat, ?_⟩
      · rintro _ ⟨b, hb, rfl⟩
        exact Nat.sub_pos_of_lt hb.2
      · rw [add_singleton_subset_natCast_image_iff]
        rintro x ⟨_, ⟨b₁, hb₁, rfl⟩, _, ⟨b₂, hb₂, rfl⟩, hlt, rfl⟩
        have hb₁₂ : b₁ < b₂ := by
          have hlt' : b₁ - j + j < b₂ - j + j := Nat.add_lt_add_right hlt j
          rwa [Nat.sub_add_cancel hb₁.2.le, Nat.sub_add_cancel hb₂.2.le] at hlt'
        refine ⟨m * b₁ + ℓ * b₂ + t, hBt b₁ hb₁.1 b₂ hb₂.1 hb₁₂, ?_⟩
        have hj_ge : c + c' ≤ (j : ℤ) := Int.self_le_toNat (c + c')
        have ht_z : ((((t : ℤ) + ((m : ℤ) + (ℓ : ℤ)) * (j : ℤ) - (c + c'))).toNat : ℤ) =
            (t : ℤ) + ((m : ℤ) + (ℓ : ℤ)) * (j : ℤ) - (c + c') := by
          refine Int.toNat_of_nonneg ?_
          have hmℓ : (1 : ℤ) ≤ (m : ℤ) + (ℓ : ℤ) := by omega
          have hj_le : (j : ℤ) ≤ ((m : ℤ) + (ℓ : ℤ)) * (j : ℤ) := by
            nlinarith [Int.natCast_nonneg j]
          have ht0 : (0 : ℤ) ≤ t := Int.natCast_nonneg t
          linarith
        have ht_q : (((((t : ℤ) + ((m : ℤ) + (ℓ : ℤ)) * (j : ℤ) - (c + c'))).toNat : ℕ) : ℚ) =
            (t : ℚ) + ((m : ℚ) + (ℓ : ℚ)) * (j : ℚ) - ((c : ℚ) + (c' : ℚ)) := by
          have h1 : (((((t : ℤ) + ((m : ℤ) + (ℓ : ℤ)) * (j : ℤ) - (c + c'))).toNat : ℤ) : ℚ) =
              (t : ℚ) + ((m : ℚ) + (ℓ : ℚ)) * (j : ℚ) - ((c : ℚ) + (c' : ℚ)) := by
            rw [ht_z]
            push_cast
            ring
          rwa [Int.cast_natCast] at h1
        have he1 : ((b₁ - j : ℕ) : ℚ) = (b₁ : ℚ) - (j : ℚ) := by
          push_cast [Nat.cast_sub hb₁.2.le]
          ring
        have he2 : ((b₂ - j : ℕ) : ℚ) = (b₂ : ℚ) - (j : ℚ) := by
          push_cast [Nat.cast_sub hb₂.2.le]
          ring
        simp only [eval_add, eval_mul, eval_C, eval_X]
        rw [ht_q, he1, he2]
        push_cast
        ring

/-- `natEval` formulation of the positive linear case: for `f, g ∈ \mathcal{P}` with
`f.degree ≤ 1`, `g.degree ≤ 1` and `0 < Dynamics.upperBanachDensityNat A`, there exist an infinite
`B ⊆ posNatSet` and `t : ℕ` such that `natEval f b₁ + natEval g b₂ + t ∈ A` whenever
`b₁, b₂ ∈ B` and `b₁ < b₂`. -/
theorem thm_u33a_pos_natEval {f g : Polynomial ℚ} (hf : IsNatValuedRatPoly f)
    (hg : IsNatValuedRatPoly g) (hdf : f.degree ≤ 1) (hdg : g.degree ≤ 1) {A : Set ℕ}
    (hA : 0 < Dynamics.upperBanachDensityNat A) :
    ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
      ∃ t : ℕ, ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ < b₂ → natEval f b₁ + natEval g b₂ + t ∈ A := by
  obtain ⟨B, hBpos, hBinf, t, hBt⟩ := thm_u33a_pos hf hg hdf hdg hA
  refine ⟨B, hBpos, hBinf, t, fun b₁ hb₁ b₂ hb₂ hlt ↦ ?_⟩
  rw [add_singleton_subset_natCast_image_iff] at hBt
  obtain ⟨a, ha, ha_eq⟩ := hBt _ ⟨b₁, hb₁, b₂, hb₂, hlt, rfl⟩
  have hcast : (a : ℚ) = ((natEval f b₁ + natEval g b₂ + t : ℕ) : ℚ) := by
    rw [ha_eq]
    push_cast
    rw [natEval_coe_eq_eval hf (hBpos hb₁), natEval_coe_eq_eval hg (hBpos hb₂)]
  have ha_nat : a = natEval f b₁ + natEval g b₂ + t := Nat.cast_injective hcast
  rwa [← ha_nat]

/-- Predicate expressing that `f(B) ⊕_< g(B)` occurs up to a nonnegative integer shift `t : ℕ` in
every subset `A ⊆ posNatSet` of positive upper Banach density. -/
def IsUnavoidableOrderedPolySum (f g : Polynomial ℚ) : Prop :=
  ∀ A : Set ℕ, A ⊆ posNatSet → 0 < Dynamics.upperBanachDensityNat A →
    ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
      ∃ t : ℕ, orderedPolySumset f g B + {(t : ℚ)} ⊆ (Nat.cast : ℕ → ℚ) '' A

theorem isUnavoidableOrderedPolySum_def (f g : Polynomial ℚ) :
    IsUnavoidableOrderedPolySum f g =
      (∀ A : Set ℕ, A ⊆ posNatSet → 0 < Dynamics.upperBanachDensityNat A →
        ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
          ∃ t : ℕ, orderedPolySumset f g B + {(t : ℚ)} ⊆ (Nat.cast : ℕ → ℚ) '' A) :=
  rfl

@[grind =]
lemma isUnavoidableOrderedPolySum_iff {f g : Polynomial ℚ} :
    IsUnavoidableOrderedPolySum f g ↔
      ∀ A : Set ℕ, A ⊆ posNatSet → 0 < Dynamics.upperBanachDensityNat A →
        ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
          ∃ t : ℕ, orderedPolySumset f g B + {(t : ℚ)} ⊆ (Nat.cast : ℕ → ℚ) '' A :=
  Iff.rfl

/-- Combined positive and negative parts of the ordered polynomial sumset classification for
`f, g ∈ \mathcal{P}`. -/
theorem thm_u33a {f g : Polynomial ℚ} (hf : IsNatValuedRatPoly f) (hg : IsNatValuedRatPoly g) :
    (f.degree ≤ 1 ∧ g.degree ≤ 1 → IsUnavoidableOrderedPolySum f g) ∧
      ((2 : WithBot ℕ) ≤ max f.degree g.degree →
        ∀ ε : ℝ, 0 < ε → ∃ A : Set ℕ, A ⊆ posNatSet ∧ 1 - ε < Dynamics.lowerNaturalDensity A ∧
          ∀ B : Set ℕ, B.Infinite → ∀ t : ℤ,
            ¬ (orderedPolySumset f g B + {(t : ℚ)} ⊆ (Nat.cast : ℕ → ℚ) '' A)) := by
  refine ⟨fun ⟨hdf, hdg⟩ A _ hA ↦ thm_u33a_pos hf hg hdf hdg hA, fun hdeg ε hε ↦ ?_⟩
  obtain ⟨A, hApos, hAdens, hAavoid⟩ := thm_u33a_neg hε
  exact ⟨A, hApos, hAdens, fun B hB t ↦ hAavoid f g hf hg hdeg B hB t⟩

/-- Exact characterization resolving Question §3.3(a): for `f, g ∈ \mathcal{P}`, shifts of
`f(B) ⊕_< g(B)` appear in every `A ⊆ posNatSet` of positive upper Banach density if and only if
`f.degree ≤ 1` and `g.degree ≤ 1`. -/
theorem question_3_3a_iff {f g : Polynomial ℚ} (hf : IsNatValuedRatPoly f)
    (hg : IsNatValuedRatPoly g) :
    IsUnavoidableOrderedPolySum f g ↔ f.degree ≤ 1 ∧ g.degree ≤ 1 := by
  constructor
  · intro hunav
    by_contra hnot
    have hdeg : (2 : WithBot ℕ) ≤ max f.degree g.degree := by
      rw [not_and_or] at hnot
      rcases hnot with h1 | h2
      · have hf0 : f ≠ 0 := by rintro rfl; simp at h1
        rw [Polynomial.degree_eq_natDegree hf0] at h1 ⊢
        have hgt : 1 < f.natDegree := not_le.mp (WithBot.coe_le_coe.not.mp h1)
        exact le_max_of_le_left (by exact_mod_cast (by omega : 2 ≤ f.natDegree))
      · have hg0 : g ≠ 0 := by rintro rfl; simp at h2
        rw [Polynomial.degree_eq_natDegree hg0] at h2 ⊢
        have hgt : 1 < g.natDegree := not_le.mp (WithBot.coe_le_coe.not.mp h2)
        exact le_max_of_le_right (by exact_mod_cast (by omega : 2 ≤ g.natDegree))
    obtain ⟨A, hApos, hAdens, hAavoid⟩ := thm_u33a_neg (ε := 1 / 2) (by norm_num)
    have hAubd : 0 < Dynamics.upperBanachDensityNat A := by
      linarith [lowerNaturalDensity_le_upperBanachDensityNat A]
    obtain ⟨B, _, hBinf, t, hBt⟩ := hunav A hApos hAubd
    exact hAavoid f g hf hg hdeg B hBinf (t : ℤ) (by simpa using hBt)
  · rintro ⟨hdf, hdg⟩ A _ hA
    exact thm_u33a_pos hf hg hdf hdg hA

/-- Equivalence of unavoidable ordered polynomial sumsets across all five notions of positive
density (upper Banach, upper natural, lower natural, upper harmonic logarithmic, and lower harmonic
logarithmic density): for `f, g ∈ \mathcal{P}` and any density functional `dens : Set ℕ → ℝ`
sandwiched between `Dynamics.lowerNaturalDensity` and `Dynamics.upperBanachDensityNat`, shifts of
`f(B) ⊕_< g(B)` appear in every `A ⊆ posNatSet` with `0 < dens A` if and only if
`f.degree ≤ 1 ∧ g.degree ≤ 1`. -/
theorem question_3_3a_all_densities_iff {f g : Polynomial ℚ} (hf : IsNatValuedRatPoly f)
    (hg : IsNatValuedRatPoly g) (dens : Set ℕ → ℝ)
    (hlo : ∀ A : Set ℕ, Dynamics.lowerNaturalDensity A ≤ dens A)
    (hhi : ∀ A : Set ℕ, dens A ≤ Dynamics.upperBanachDensityNat A) :
    (∀ A : Set ℕ, A ⊆ posNatSet → 0 < dens A →
      ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
        ∃ t : ℕ, orderedPolySumset f g B + {(t : ℚ)} ⊆ (Nat.cast : ℕ → ℚ) '' A) ↔
      f.degree ≤ 1 ∧ g.degree ≤ 1 := by
  constructor
  · intro hunav
    by_contra hnot
    obtain ⟨A, hApos, hAdens, hAavoid⟩ := thm_u33a_neg (ε := 1 / 2) (by norm_num)
    have hmax : (2 : WithBot ℕ) ≤ max f.degree g.degree := by
      rw [not_and_or] at hnot
      rcases hnot with h1 | h2
      · have hf0 : f ≠ 0 := by rintro rfl; simp at h1
        rw [Polynomial.degree_eq_natDegree hf0] at h1 ⊢
        have hgt : 1 < f.natDegree := not_le.mp (WithBot.coe_le_coe.not.mp h1)
        exact le_max_of_le_left (by exact_mod_cast (by omega : 2 ≤ f.natDegree))
      · have hg0 : g ≠ 0 := by rintro rfl; simp at h2
        rw [Polynomial.degree_eq_natDegree hg0] at h2 ⊢
        have hgt : 1 < g.natDegree := not_le.mp (WithBot.coe_le_coe.not.mp h2)
        exact le_max_of_le_right (by exact_mod_cast (by omega : 2 ≤ g.natDegree))
    have hpos : 0 < dens A := by linarith [hlo A]
    obtain ⟨B, _, hBinf, t, hBt⟩ := hunav A hApos hpos
    exact hAavoid f g hf hg hmax B hBinf (t : ℤ) (by simpa using hBt)
  · rintro ⟨hdf, hdg⟩ A _ hA
    exact thm_u33a_pos hf hg hdf hdg (hA.trans_le (hhi A))

/-- Explicit equivalence of Question §3.3(a) for upper harmonic logarithmic density
`upperHarmonicLogDensity`. -/
theorem question_3_3a_upperHarmonicLogDensity_iff {f g : Polynomial ℚ}
    (hf : IsNatValuedRatPoly f) (hg : IsNatValuedRatPoly g) :
    (∀ A : Set ℕ, A ⊆ posNatSet → 0 < upperHarmonicLogDensity A →
      ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
        ∃ t : ℕ, orderedPolySumset f g B + {(t : ℚ)} ⊆ (Nat.cast : ℕ → ℚ) '' A) ↔
      f.degree ≤ 1 ∧ g.degree ≤ 1 :=
  question_3_3a_all_densities_iff hf hg upperHarmonicLogDensity
    (fun A ↦ (lowerNaturalDensity_le_lowerHarmonicLogDensity A).trans
      (lowerHarmonicLogDensity_le_upperHarmonicLogDensity A))
    (fun A ↦ (upperHarmonicLogDensity_le_upperNaturalDensity A).trans
      (Dynamics.upperNaturalDensity_le_upperBanachDensityNat A))

/-- Explicit equivalence of Question §3.3(a) for lower harmonic logarithmic density
`lowerHarmonicLogDensity`. -/
theorem question_3_3a_lowerHarmonicLogDensity_iff {f g : Polynomial ℚ}
    (hf : IsNatValuedRatPoly f) (hg : IsNatValuedRatPoly g) :
    (∀ A : Set ℕ, A ⊆ posNatSet → 0 < lowerHarmonicLogDensity A →
      ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
        ∃ t : ℕ, orderedPolySumset f g B + {(t : ℚ)} ⊆ (Nat.cast : ℕ → ℚ) '' A) ↔
      f.degree ≤ 1 ∧ g.degree ≤ 1 :=
  question_3_3a_all_densities_iff hf hg lowerHarmonicLogDensity
    lowerNaturalDensity_le_lowerHarmonicLogDensity
    (fun A ↦ (lowerHarmonicLogDensity_le_upperHarmonicLogDensity A).trans
      ((upperHarmonicLogDensity_le_upperNaturalDensity A).trans
        (Dynamics.upperNaturalDensity_le_upperBanachDensityNat A)))

end PositiveAndClassification

end Papers.arxiv_2610_39637

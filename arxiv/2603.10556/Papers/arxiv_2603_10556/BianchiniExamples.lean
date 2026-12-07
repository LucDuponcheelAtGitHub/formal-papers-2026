module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irom Shashikanta Singh, Yumnam Mahendra
   Singh, "$F$-Contraction with an Auxiliary Function and Its Application to Terrain-Following
   Airplane Navigation", arXiv:2603.10556v1, https://arxiv.org/abs/2603.10556v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10556.Defs
public import Papers.arxiv_2603_10556.SFContraction

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Examples for Kannan $S^F$- and Bianchini $S^F$-Contractions

Formalizes Examples 4–6 of Section 3 in `arXiv:2603.10556v1`, separating $S^K$-, Kannan $S^F$-,
and Bianchini $S^F$-contractions, together with a counterexample and repair for Example 6.

## Main declarations

- `ex4Seq`, `Ex4Carrier`, `ex4S`, `ex4T`, `not_isSKContraction_ex4T`,
  `isKannanSFContractionWith_ex4T`: Example 4 (`sn-article.tex:917-1078`).
- `Ex5Carrier`, `ex5S`, `ex5T`, `not_isKannanSFContraction_ex5T`,
  `isBianchiniSFContractionWith_ex5T`: Example 5 (`sn-article.tex:1082-1153`).
- `Ex6Carrier`, `ex6Dist`, `ex6T`, `ex6S`, `isUniformSuperMetric_ex6Dist`, `ex6_pair_4_3_bound`,
  `not_isBianchiniSFContraction_ex6T`, `ex6TRepaired`,
  `isBianchiniSFContractionWith_ex6T_repaired`, `isPicardOperator_ex6T`: Example 6
  (`sn-article.tex:1276-1376`).

## Source correspondence

- `sn-article.tex`:
  - Section 3 (`L917-1078`): Example 4.
  - Section 3 (`L1082-1153`): Example 5.
  - Section 3 (`L1276-1376`): Example 6.

## Implementation notes

- Example 6 (`sn-article.tex:1371`) claims $\Upsilon$ is a Bianchini $S^F$-contraction, which
  fails at $(\xi, \zeta) = (1, 3)$ where $\max\{C(1, 3), D(1, 3)\} = 49 < 725 = L(1, 3)$
  (`not_isBianchiniSFContraction_ex6T`); setting $\Upsilon(1) = 3$ repairs the example
  (`isBianchiniSFContractionWith_ex6T_repaired`).
-/

public section

open Filter Function Set PaperLib
open scoped Topology

namespace Papers.arxiv_2603_10556

/-! ### Example 4 (`sn-article.tex:917-1078`) -/

section Example4

/-- Sequence $\xi_1 = 1$, $\xi_n = 3^n$ ($n \ge 2$) in Example 4 (`sn-article.tex:920`). -/
@[expose]
def ex4Seq (n : ℕ) : ℝ :=
  if n = 0 then 1 else (3 : ℝ) ^ (n + 1)

/-- Unfolding identity for `ex4Seq`. -/
lemma ex4Seq_def (n : ℕ) : ex4Seq n = if n = 0 then 1 else (3 : ℝ) ^ (n + 1) := rfl

/-- Evaluation formula for `ex4Seq`. -/
@[simp, grind =]
lemma ex4Seq_apply (n : ℕ) : ex4Seq n = if n = 0 then 1 else (3 : ℝ) ^ (n + 1) := rfl

private lemma ex4Seq_strictMono : StrictMono ex4Seq := by
  intro m n hmn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [ex4Seq_apply, ↓reduceIte, hmn.ne']
    have hpow : (3 : ℝ) ^ (1 + 1) ≤ (3 : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (3 : ℝ) ^ (1 + 1) = 9 by norm_num]
  · simp only [ex4Seq_apply, hm.ne', (hm.trans hmn).ne', ↓reduceIte]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)

private lemma one_le_ex4Seq (n : ℕ) : 1 ≤ ex4Seq n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ex4Seq_apply]
  · exact (show ex4Seq 0 = 1 by simp [ex4Seq_apply]) ▸ (ex4Seq_strictMono hn).le

/-- Subspace $W = \{\xi_n : n \ge 1\} \subset \mathbb{R}$ in Example 4. -/
abbrev Ex4Carrier := Set.range ex4Seq

/-- The $n$-th sequence element as a point of `Ex4Carrier`. -/
@[expose]
def ex4Elem (n : ℕ) : Ex4Carrier := ⟨ex4Seq n, ⟨n, rfl⟩⟩

private lemma ex4Elem_injective : Injective ex4Elem := fun _ _ h ↦
  ex4Seq_strictMono.injective (congrArg Subtype.val h)

private lemma ex4Elem_choose (x : Ex4Carrier) : ex4Elem x.2.choose = x :=
  Subtype.ext x.2.choose_spec

private lemma choose_ex4Elem (n : ℕ) : (ex4Elem n).2.choose = n :=
  ex4Elem_injective (ex4Elem_choose (ex4Elem n))

/-- Maximum auxiliary function $S(\xi, \zeta) = \max\{\xi, \zeta\}$ in Example 4
(`sn-article.tex:922`). -/
@[expose]
def ex4S (x y : Ex4Carrier) : Ex4Carrier :=
  ⟨max x.1 y.1, by
    rcases le_total x.1 y.1 with h | h
    · rw [max_eq_right h]; exact y.2
    · rw [max_eq_left h]; exact x.2⟩

/-- Backward shift $\Upsilon(\xi_1) = \xi_1$, $\Upsilon(\xi_{n+1}) = \xi_n$ in Example 4
(`sn-article.tex:924-928`). -/
@[expose]
noncomputable def ex4T (x : Ex4Carrier) : Ex4Carrier :=
  ex4Elem (x.2.choose - 1)

private lemma ex4T_ex4Elem (n : ℕ) : ex4T (ex4Elem n) = ex4Elem (n - 1) := by
  simp only [ex4T, choose_ex4Elem]

private lemma auxSum_ex4S (m n : ℕ) :
    auxSum (dist : Ex4Carrier → Ex4Carrier → ℝ) ex4S (ex4Elem m) (ex4Elem n) =
      |ex4Seq m - ex4Seq n| := by
  simp only [auxSum_apply, ex4S, Subtype.dist_eq, Real.dist_eq, ex4Elem]
  rcases le_total (ex4Seq m) (ex4Seq n) with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), sub_self, abs_zero, add_zero]
  · rw [max_eq_left h, sub_self, abs_zero, zero_add, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]

/-- Step 1 of Example 4 (`sn-article.tex:1050-1057`): `ex4T` is not an $S^K$-contraction. -/
theorem not_isSKContraction_ex4T :
    ¬ IsSKContraction (dist : Ex4Carrier → Ex4Carrier → ℝ) ex4S ex4T := by
  rintro ⟨β, hβ0, hβ1, hle⟩
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  let N : ℕ := Nat.ceil (1 / (1 - β)) + 1
  have hineq := hle (ex4Elem 0) (ex4Elem (N + 2))
  rw [ex4T_ex4Elem, ex4T_ex4Elem] at hineq
  simp only [Nat.zero_sub, auxSum_ex4S, sub_self, abs_zero, zero_add] at hineq
  rw [show N + 2 - 1 = N + 1 by omega] at hineq
  have h01 : ex4Seq 0 ≤ ex4Seq (N + 1) := ex4Seq_strictMono.monotone (Nat.zero_le _)
  have h12 : ex4Seq (N + 1) ≤ ex4Seq (N + 2) := ex4Seq_strictMono.monotone (Nat.le_succ _)
  rw [abs_of_nonpos (sub_nonpos.mpr h01), neg_sub,
    abs_of_nonneg (sub_nonneg.mpr h12)] at hineq
  have hN1 : N + 1 ≠ 0 := by omega
  have hN2 : N + 2 ≠ 0 := by omega
  simp only [ex4Seq_apply, hN1, hN2, ↓reduceIte] at hineq
  have hpow_eq : (3 : ℝ) ^ (N + 2 + 1) - (3 : ℝ) ^ (N + 1 + 1) = 2 * (3 : ℝ) ^ (N + 1 + 1) := by
    rw [show N + 2 + 1 = (N + 1 + 1) + 1 by omega, pow_succ]
    ring
  rw [hpow_eq] at hineq
  have hbound : (1 - β) * (3 : ℝ) ^ (N + 1 + 1) ≤ 1 := by linarith
  have hN_lt : 1 / (1 - β) < (N : ℝ) := by
    have hceil : 1 / (1 - β) ≤ (Nat.ceil (1 / (1 - β)) : ℝ) := Nat.le_ceil _
    dsimp [N]; push_cast; linarith
  have hpow_gt : (N : ℝ) ≤ (3 : ℝ) ^ (N + 1 + 1) := by
    have h1 : (N : ℝ) ≤ (N + 1 + 1 : ℕ) := by push_cast; linarith
    exact h1.trans (by exact_mod_cast (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_left (by omega : 2 ≤ 3) (N + 1 + 1))))
  have hcontra : 1 < (1 - β) * (3 : ℝ) ^ (N + 1 + 1) := by
    have h1 : 1 < (1 - β) * (N : ℝ) := (div_lt_iff₀' h1β).mp hN_lt
    exact h1.trans_le (mul_le_mul_of_nonneg_left hpow_gt h1β.le)
  linarith

/-- Step 2 of Example 4 (`sn-article.tex:931-1077`): `ex4T` is a Kannan $(S^F, 1/2)$-contraction
with $F(t) = \ln t + t$. -/
theorem isKannanSFContractionWith_ex4T :
    IsKannanSFContractionWith (dist : Ex4Carrier → Ex4Carrier → ℝ)
      ex4S wardowskiF2 (1 / 2) ex4T := by
  refine ⟨isWardowskiFunction_wardowskiF2, by norm_num, ?_, ?_⟩
  · intro x y hne
    rw [← ex4Elem_choose x, ← ex4Elem_choose y] at hne ⊢
    generalize x.2.choose = m at hne ⊢
    generalize y.2.choose = n at hne ⊢
    rw [ex4T_ex4Elem, ex4T_ex4Elem, auxSum_ex4S] at hne ⊢
    have hmn_ne : m - 1 ≠ n - 1 := fun h ↦ by simp [h] at hne
    have hmax2 : 2 ≤ m ∨ 2 ≤ n := by omega
    rcases hmax2 with hm2 | hn2
    · left
      intro h0
      have heq : ex4Seq m = ex4Seq (m - 1) := sub_eq_zero.mp (abs_eq_zero.mp h0)
      have := ex4Seq_strictMono.injective heq
      omega
    · right
      intro h0
      rw [auxSum_ex4S] at h0
      have heq : ex4Seq n = ex4Seq (n - 1) := sub_eq_zero.mp (abs_eq_zero.mp h0)
      have := ex4Seq_strictMono.injective heq
      omega
  · intro x y hne
    rw [← ex4Elem_choose x, ← ex4Elem_choose y] at hne ⊢
    generalize x.2.choose = m at hne ⊢
    generalize y.2.choose = n at hne ⊢
    wlog hnm : n ≤ m generalizing m n
    · have hne' : auxSum (dist : Ex4Carrier → Ex4Carrier → ℝ) ex4S
          (ex4T (ex4Elem n)) (ex4T (ex4Elem m)) ≠ 0 := by
        rw [ex4T_ex4Elem, ex4T_ex4Elem, auxSum_ex4S] at hne ⊢
        rwa [abs_sub_comm] at hne
      have hres := this n m hne' (le_of_not_ge hnm)
      rw [ex4T_ex4Elem, ex4T_ex4Elem, auxSum_ex4S] at hres ⊢
      rw [abs_sub_comm] at hres
      conv at hres => rhs; arg 1; arg 1; rw [add_comm]
      exact hres
    rw [ex4T_ex4Elem, ex4T_ex4Elem, auxSum_ex4S] at hne ⊢
    rw [auxSum_ex4S, auxSum_ex4S]
    have hmn_ne : m - 1 ≠ n - 1 := fun h ↦ by simp [h] at hne
    have hm2 : 2 ≤ m := by omega
    have hnm_lt : n < m := by omega
    have hL_eq : |ex4Seq (m - 1) - ex4Seq (n - 1)| = ex4Seq (m - 1) - ex4Seq (n - 1) :=
      abs_of_nonneg (sub_nonneg.mpr (ex4Seq_strictMono.monotone (by omega)))
    have hLm_eq : |ex4Seq m - ex4Seq (m - 1)| = ex4Seq m - ex4Seq (m - 1) :=
      abs_of_nonneg (sub_nonneg.mpr (ex4Seq_strictMono.monotone (Nat.sub_le m 1)))
    have hLn_eq : |ex4Seq n - ex4Seq (n - 1)| = ex4Seq n - ex4Seq (n - 1) :=
      abs_of_nonneg (sub_nonneg.mpr (ex4Seq_strictMono.monotone (Nat.sub_le n 1)))
    rw [hL_eq, hLm_eq, hLn_eq]
    have hL_pos : 0 < ex4Seq (m - 1) - ex4Seq (n - 1) :=
      sub_pos.mpr (ex4Seq_strictMono (by omega))
    have hm_seq : ex4Seq m = 3 * ex4Seq (m - 1) := by
      have hm0 : m ≠ 0 := by omega
      have hm1 : m - 1 ≠ 0 := by omega
      simp only [ex4Seq_apply, hm0, hm1, ↓reduceIte, show m - 1 + 1 = m by omega, pow_succ']
    have hgap : (1 / 2 : ℝ) + (ex4Seq (m - 1) - ex4Seq (n - 1)) ≤
        ((ex4Seq m - ex4Seq (m - 1)) + (ex4Seq n - ex4Seq (n - 1))) / 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · have h0 : ex4Seq 0 = 1 := by simp [ex4Seq_apply]
        simp only [Nat.zero_sub, sub_self, add_zero, hm_seq, h0]
        linarith
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn1) with rfl | hn2
        · have h1 : ex4Seq 1 - ex4Seq (1 - 1) = 8 := by norm_num [ex4Seq_apply]
          have h0 : ex4Seq (Nat.succ 0 - 1) = 1 := by simp [ex4Seq_apply]
          rw [h1, hm_seq, h0]
          linarith
        · have hn_seq : ex4Seq n = 3 * ex4Seq (n - 1) := by
            have hn0 : n ≠ 0 := by omega
            have hn1' : n - 1 ≠ 0 := by omega
            simp only [ex4Seq_apply, hn0, hn1', ↓reduceIte, show n - 1 + 1 = n by omega, pow_succ']
          rw [hm_seq, hn_seq]
          linarith [one_le_ex4Seq (n - 1)]
    have hR_pos : 0 < ((ex4Seq m - ex4Seq (m - 1)) + (ex4Seq n - ex4Seq (n - 1))) / 2 := by
      linarith
    simp only [wardowskiF2_apply]
    have hlog : Real.log (ex4Seq (m - 1) - ex4Seq (n - 1)) ≤
        Real.log (((ex4Seq m - ex4Seq (m - 1)) + (ex4Seq n - ex4Seq (n - 1))) / 2) :=
      Real.log_le_log hL_pos (by linarith)
    linarith

end Example4

/-! ### Example 5 (`sn-article.tex:1082-1153`) -/

section Example5

/-- Ambient interval $W = [0, 1]$ in Example 5 (`sn-article.tex:1083`). -/
abbrev Ex5Carrier := Set.Icc (0 : ℝ) 1

/-- Minimum auxiliary function $S(\xi, \zeta) = \min\{\xi, \zeta\}$ in Example 5
(`sn-article.tex:1083`). -/
@[expose]
def ex5S (x y : Ex5Carrier) : Ex5Carrier :=
  ⟨min x.1 y.1, le_min x.2.1 y.2.1, min_le_of_left_le x.2.2⟩

/-- Piecewise constant self-map $\Upsilon(\xi) = 0.95$ on $[0, 1)$, $\Upsilon(1) = 0.7$ in
Example 5 (`sn-article.tex:1085-1089`). -/
@[expose]
noncomputable def ex5T (x : Ex5Carrier) : Ex5Carrier :=
  if x.1 < 1 then ⟨0.95, by norm_num, by norm_num⟩ else ⟨0.7, by norm_num, by norm_num⟩

private lemma auxSum_ex5S (x y : Ex5Carrier) :
    auxSum (dist : Ex5Carrier → Ex5Carrier → ℝ) ex5S x y = |x.1 - y.1| := by
  simp only [auxSum_apply, ex5S, Subtype.dist_eq, Real.dist_eq]
  rcases le_total x.1 y.1 with h | h
  · rw [min_eq_left h, sub_self, abs_zero, zero_add, abs_sub_comm]
  · rw [min_eq_right h, sub_self, abs_zero, add_zero]

/-- First part of Example 5 (`sn-article.tex:1095-1118`): `ex5T` is not a Kannan
$S^F$-contraction for any $F$, witnessed at $\xi = 0.8$ and $\zeta = 1$. -/
theorem not_isKannanSFContraction_ex5T :
    ∀ F : ℝ → ℝ, ¬ IsKannanSFContraction (dist : Ex5Carrier → Ex5Carrier → ℝ) ex5S F ex5T := by
  rintro F ⟨ω, hF, hω, _, hcontr⟩
  let x : Ex5Carrier := ⟨0.8, by norm_num, by norm_num⟩
  let y : Ex5Carrier := ⟨1, zero_le_one, le_rfl⟩
  have hTx : ex5T x = ⟨0.95, by norm_num, by norm_num⟩ := by norm_num [ex5T, x]
  have hTy : ex5T y = ⟨0.7, by norm_num, by norm_num⟩ := by norm_num [ex5T, y]
  have hne : auxSum (dist : Ex5Carrier → Ex5Carrier → ℝ) ex5S (ex5T x) (ex5T y) ≠ 0 := by
    rw [auxSum_ex5S, hTx, hTy]
    norm_num
  have hineq := hcontr x y hne
  rw [auxSum_ex5S, auxSum_ex5S, auxSum_ex5S, hTx, hTy] at hineq
  have hnum : (|x.1 - 0.95| + |y.1 - 0.7|) / 2 = 0.225 := by norm_num [x, y]
  have hnum2 : |(0.95 : ℝ) - 0.7| = 0.25 := by norm_num
  rw [hnum, hnum2] at hineq
  have hlt : F 0.225 < F 0.25 := hF.strictMonoOn (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Second part of Example 5 (`sn-article.tex:1120-1153`): for every $F \in \mathcal{F}$,
`ex5T` is a Bianchini $(S^F, F(0.3) - F(0.25))$-contraction. -/
theorem isBianchiniSFContractionWith_ex5T {F : ℝ → ℝ} (hF : IsWardowskiFunction F) :
    IsBianchiniSFContractionWith (dist : Ex5Carrier → Ex5Carrier → ℝ) ex5S F
      (F 0.3 - F 0.25) ex5T := by
  have hω : 0 < F 0.3 - F 0.25 :=
    sub_pos.mpr (hF.strictMonoOn (by norm_num) (by norm_num) (by norm_num))
  refine ⟨hF, hω, ?_, ?_⟩
  · intro x y hne
    rw [auxSum_ex5S] at hne
    by_cases hx : x.1 < 1
    · by_cases hy : y.1 < 1
      · simp [ex5T, hx, hy] at hne
      · right
        have hy1 : y.1 = 1 := le_antisymm y.2.2 (not_lt.mp hy)
        rw [auxSum_ex5S]
        norm_num [ex5T, hy1]
    · left
      have hx1 : x.1 = 1 := le_antisymm x.2.2 (not_lt.mp hx)
      rw [auxSum_ex5S]
      norm_num [ex5T, hx1]
  · intro x y hne
    rw [auxSum_ex5S] at hne ⊢
    rw [auxSum_ex5S, auxSum_ex5S]
    by_cases hx : x.1 < 1
    · by_cases hy : y.1 < 1
      · simp [ex5T, hx, hy] at hne
      · have hy1 : y.1 = 1 := le_antisymm y.2.2 (not_lt.mp hy)
        have hLHS : |(ex5T x).1 - (ex5T y).1| = 0.25 := by
          simp only [ex5T, hx, hy1, lt_self_iff_false, ↓reduceIte]
          norm_num
        have hRHS_ge : (0.3 : ℝ) ≤ max |x.1 - (ex5T x).1| |y.1 - (ex5T y).1| := by
          have hy_val : |y.1 - (ex5T y).1| = 0.3 := by
            simp only [ex5T, hy1, lt_self_iff_false, ↓reduceIte]
            norm_num
          exact hy_val ▸ le_max_right _ _
        rw [hLHS]
        have hFle : F 0.3 ≤ F (max |x.1 - (ex5T x).1| |y.1 - (ex5T y).1|) :=
          (hF.le_iff_le (by norm_num) (by linarith)).mpr hRHS_ge
        linarith
    · have hx1 : x.1 = 1 := le_antisymm x.2.2 (not_lt.mp hx)
      by_cases hy : y.1 < 1
      · have hLHS : |(ex5T x).1 - (ex5T y).1| = 0.25 := by
          simp only [ex5T, hx1, hy, lt_self_iff_false, ↓reduceIte]
          norm_num
        have hRHS_ge : (0.3 : ℝ) ≤ max |x.1 - (ex5T x).1| |y.1 - (ex5T y).1| := by
          have hx_val : |x.1 - (ex5T x).1| = 0.3 := by
            simp only [ex5T, hx1, lt_self_iff_false, ↓reduceIte]
            norm_num
          exact hx_val ▸ le_max_left _ _
        rw [hLHS]
        have hFle : F 0.3 ≤ F (max |x.1 - (ex5T x).1| |y.1 - (ex5T y).1|) :=
          (hF.le_iff_le (by norm_num) (by linarith)).mpr hRHS_ge
        linarith
      · have hy1 : y.1 = 1 := le_antisymm y.2.2 (not_lt.mp hy)
        simp [ex5T, hx1, hy1] at hne

end Example5

/-! ### Example 6 (`sn-article.tex:1276-1376`) -/

section Example6

/-- Four-point carrier $\{1, 2, 3, 4\}$ indexed by `Fin 4` in Example 6
(`sn-article.tex:1277`). -/
abbrev Ex6Carrier := Fin 4

/-- Numeric labels `![1, 2, 3, 4]` for `Ex6Carrier`. -/
@[expose]
def ex6Val : Ex6Carrier → ℝ := ![1, 2, 3, 4]

/-- Super-metric distance $\eth$ on $\{1, 2, 3, 4\}$ in Example 6 (`sn-article.tex:1279-1284`). -/
@[expose]
def ex6Dist (x y : Ex6Carrier) : ℝ :=
  if x = 0 then (1 - ex6Val y ^ 3) ^ 2
  else if y = 0 then (1 - ex6Val x ^ 3) ^ 2
  else (ex6Val x - ex6Val y) ^ 2

/-- Self-map $\Upsilon(1) = \Upsilon(4) = 2$, $\Upsilon(2) = \Upsilon(3) = 3$ in Example 6
(`sn-article.tex:1289`). -/
@[expose]
def ex6T : Ex6Carrier → Ex6Carrier := ![1, 2, 2, 1]

/-- Auxiliary function $S(\xi, \zeta) = 1$ for $\xi \ne \zeta$ and $S(\xi, \xi) = \xi$ in
Example 6 (`sn-article.tex:1293-1297`). -/
@[expose]
def ex6S (x y : Ex6Carrier) : Ex6Carrier :=
  if x = y then x else 0

/-- `ex6Dist` is a uniform super-metric with scaling constant $s = 2$
(`sn-article.tex:1285`). -/
theorem isUniformSuperMetric_ex6Dist : SuperMetric.IsUniformSuperMetric 2 ex6Dist := by
  have hnonneg : ∀ a b : Ex6Carrier, 0 ≤ ex6Dist a b := by
    intro a b; fin_cases a <;> fin_cases b <;> norm_num [ex6Dist, ex6Val]
  have heq0 : ∀ a b : Ex6Carrier, ex6Dist a b = 0 ↔ a = b := by
    intro a b; fin_cases a <;> fin_cases b <;> norm_num [ex6Dist, ex6Val]
  have hsymm : ∀ a b : Ex6Carrier, ex6Dist a b = ex6Dist b a := by
    intro a b; fin_cases a <;> fin_cases b <;> norm_num [ex6Dist, ex6Val]
  have hdisc : ∀ a b : Ex6Carrier, ex6Dist a b < 1 → a = b := by
    intro a b; fin_cases a <;> fin_cases b <;> norm_num [ex6Dist, ex6Val]
  have htri : ∀ x y z : ℕ → Ex6Carrier,
      Tendsto (fun n ↦ ex6Dist (x n) (y n)) atTop (nhds 0) →
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ex6Dist (x n) (z n)) →
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ex6Dist (y n) (z n)) ∧
        limsup (fun n ↦ ex6Dist (y n) (z n)) atTop ≤
          2 * limsup (fun n ↦ ex6Dist (x n) (z n)) atTop := by
    intro x y z hxy hbdd
    have hev : ∀ᶠ n in atTop, ex6Dist (y n) (z n) = ex6Dist (x n) (z n) := by
      filter_upwards [hxy.eventually (gt_mem_nhds zero_lt_one)] with n hn
      rw [hdisc (x n) (y n) hn]
    have hbdd_y : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ex6Dist (y n) (z n)) := by
      obtain ⟨B, hB⟩ := hbdd
      rw [Filter.eventually_map, eventually_atTop] at hB
      obtain ⟨N₁, hN₁⟩ := hB
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev
      refine ⟨B, eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩⟩
      dsimp only [Set.mem_ofPred_eq]
      rw [hN₂ n ((le_max_right _ _).trans hn)]
      exact hN₁ n ((le_max_left _ _).trans hn)
    have hlim_eq : limsup (fun n ↦ ex6Dist (y n) (z n)) atTop =
        limsup (fun n ↦ ex6Dist (x n) (z n)) atTop :=
      limsup_congr hev
    have hlim_nonneg : 0 ≤ limsup (fun n ↦ ex6Dist (x n) (z n)) atTop := by
      refine le_liminf_of_le (hf := hbdd.isCoboundedUnder_ge)
        (h := eventually_atTop.mpr ⟨0, fun n _ ↦ hnonneg _ _⟩) |>.trans
        (liminf_le_limsup hbdd ⟨0, eventually_atTop.mpr ⟨0, fun n _ ↦ hnonneg _ _⟩⟩)
    refine ⟨hbdd_y, ?_⟩
    rw [hlim_eq]
    linarith
  exact ⟨⟨by norm_num, hnonneg, heq0, hsymm, fun ζ x y hxy hbdd ↦ htri x y (fun _ ↦ ζ) hxy hbdd⟩,
    htri⟩

/-- Explicit contraction verification at the pair $(\xi, \zeta) = (4, 3)$ (indices `3` and `2`)
in Example 6 (`sn-article.tex:1314-1354`). -/
theorem ex6_pair_4_3_bound (F : ℝ → ℝ) :
    (F 4018 - F 725) + F (auxSum ex6Dist ex6S (ex6T 3) (ex6T 2)) ≤
      F (max (auxSum ex6Dist ex6S 3 (ex6T 3)) (auxSum ex6Dist ex6S 2 (ex6T 2))) := by
  have h1 : auxSum ex6Dist ex6S (ex6T 3) (ex6T 2) = 725 := by
    norm_num [auxSum_apply, ex6Dist, ex6S, ex6T, ex6Val]
  have h2 : auxSum ex6Dist ex6S 3 (ex6T 3) = 4018 := by
    norm_num [auxSum_apply, ex6Dist, ex6S, ex6T, ex6Val]
  have h3 : auxSum ex6Dist ex6S 2 (ex6T 2) = 0 := by
    norm_num [auxSum_apply, ex6Dist, ex6S, ex6T, ex6Val]
  rw [h1, h2, h3, max_eq_left (by norm_num)]
  linarith

/-- Erratum disproof for Example 6 (`sn-article.tex:1371`): `ex6T` is not a Bianchini
$S^F$-contraction for any $F$, because at $(\xi, \zeta) = (1, 3)$ (indices `0` and `2`) one has
$\max\{C(1, 3), D(1, 3)\} = 49 < 725 = L(1, 3)$. -/
theorem not_isBianchiniSFContraction_ex6T :
    ∀ F : ℝ → ℝ, ¬ IsBianchiniSFContraction ex6Dist ex6S F ex6T := by
  rintro F ⟨ω, hF, hω, _, hcontr⟩
  have h1 : auxSum ex6Dist ex6S (ex6T 0) (ex6T 2) = 725 := by
    norm_num [auxSum_apply, ex6Dist, ex6S, ex6T, ex6Val]
  have h2 : auxSum ex6Dist ex6S 0 (ex6T 0) = 49 := by
    norm_num [auxSum_apply, ex6Dist, ex6S, ex6T, ex6Val]
  have h3 : auxSum ex6Dist ex6S 2 (ex6T 2) = 0 := by
    norm_num [auxSum_apply, ex6Dist, ex6S, ex6T, ex6Val]
  have hineq := hcontr 0 2 (by rw [h1]; norm_num)
  rw [h1, h2, h3, max_eq_left (by norm_num)] at hineq
  have hlt : F 49 < F 725 := hF.strictMonoOn (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Repaired self-map on $\{1, 2, 3, 4\}$ sending $1, 2, 3 \mapsto 3$ and $4 \mapsto 2$. -/
@[expose]
def ex6TRepaired : Ex6Carrier → Ex6Carrier := ![2, 2, 2, 1]

/-- Repair for Example 6: `ex6TRepaired` is a Bianchini $(S^F, F(4018) - F(725))$-contraction
for every $F \in \mathcal{F}$. -/
theorem isBianchiniSFContractionWith_ex6T_repaired {F : ℝ → ℝ} (hF : IsWardowskiFunction F) :
    IsBianchiniSFContractionWith ex6Dist ex6S F (F 4018 - F 725) ex6TRepaired := by
  have hω : 0 < F 4018 - F 725 :=
    sub_pos.mpr (hF.strictMonoOn (by norm_num) (by norm_num) (by norm_num))
  refine ⟨hF, hω, ?_, ?_⟩
  · intro x y hne
    fin_cases x <;> fin_cases y <;>
      simp [auxSum_apply, ex6Dist, ex6S, ex6TRepaired, ex6Val] at hne ⊢ <;>
      norm_num
  · intro x y hne
    have h2 : ((1 : ℝ) - 2 ^ 3) ^ 2 = 49 := by norm_num
    have h3 : ((1 : ℝ) - 3 ^ 3) ^ 2 = 676 := by norm_num
    have h4 : ((1 : ℝ) - 4 ^ 3) ^ 2 = 3969 := by norm_num
    fin_cases x <;> fin_cases y <;>
      simp [auxSum_apply, ex6Dist, ex6S, ex6TRepaired, ex6Val, h2, h3, h4] at hne ⊢ <;>
      norm_num

/-- `ex6T` is a Picard operator with unique fixed point `2` (element $3 \in \{1, 2, 3, 4\}$)
(`sn-article.tex:1373-1375`). -/
theorem isPicardOperator_ex6T : SuperMetric.IsPicardOperator ex6Dist ex6T := by
  have hiter2 : ∀ (u : Ex6Carrier) (n : ℕ), ex6T^[n + 2] u = 2 := by
    intro u n
    induction n with
    | zero =>
      fin_cases u <;> decide
    | succ k ih =>
      rw [iterate_succ_apply' ex6T (k + 2) u, ih]
      decide
  refine ⟨2, ⟨by decide, fun u ↦ ?_⟩, fun v ⟨hv, _⟩ ↦ ?_⟩
  · rw [SuperMetric.convergesTo_iff]
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    dsimp only
    rw [add_comm, hiter2]
    norm_num [ex6Dist, ex6Val]
  · fin_cases v <;> simp_all [IsFixedPt, ex6T]

end Example6

end Papers.arxiv_2603_10556

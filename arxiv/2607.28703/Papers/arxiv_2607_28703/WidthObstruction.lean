module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Awnon Bhowmik, Mahmudul Hasan, "Costs of
   Arbitrary Real Matrix Factorizations for Pure-DP Continual Counting", arXiv:2607.28703 (v2),
   https://arxiv.org/abs/2607.28703. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28703.Prelims

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat

/-!
# Finite-Dimensional Width Obstruction for $p$-Nuclear Power

This module establishes the rank-one tail approximation bound, the reverse discrete Hardy
inequality for $0 < p < 1$, and the finite-dimensional aggregate-width obstruction lower
bounding $\nucpow_p(A)$ in terms of weighted $p$-powers of aggregate column widths $D_k(A)$.

## Main declarations

- `rank_sum_vecMulVec_le`: a sum of $r$ rank-one outer products has matrix rank at most $r$.
- `aggregateColumnWidth_le_sum_tail`: rank-one tail bound
  $D_k(A) \le \sum_{q \ge k} \|u_q\|_2 \|v_q\|_1$ for $0 \le k < r$.
- `hardyConstant`, `hardyConstant_def`, `hardyConstant_pos`: the explicit constant
  $C_p = 3 / (1 - 2^{-(1-p)})$ for $0 < p < 1$.
- `sum_Ico_rpow_neg_mul_sum_tail_le`, `sum_rpow_neg_mul_sum_tail_le_of_le`,
  `sum_rpow_neg_mul_sum_tail_le`: reverse discrete Hardy inequality for finite nonincreasing
  nonnegative sequences at exponent $0 < p < 1$.
- `sum_rpow_neg_mul_aggregateColumnWidth_le_nuclearPower`,
  `sum_rpow_neg_mul_aggregateColumnWidth_le`: finite-dimensional width obstruction
  $C_p^{-1} \sum_{k=1}^{\mathrm{rank}(A)-1} k^{-p} D_k(A)^p \le \nucpow_p(A)$.
- Non-vacuity witnesses instantiating the Hardy inequality on $\mathbb{R}^2$ and the width
  obstruction on $T_2$ (`prefixMatrix 2`).

## Source correspondence

- `Paper.tex`:
  - Lemma `B.2` (`\label{lem:tail}`, Eq. `\eqref{eq:tail-width}`):
    `aggregateColumnWidth_le_sum_tail`.
  - Lemma `B.3` (`\label{lem:hardy}`, Eq. `\eqref{eq:hardy}`):
    `hardyConstant`, `sum_Ico_rpow_neg_mul_sum_tail_le`, `sum_rpow_neg_mul_sum_tail_le`.
  - Theorem `B.4` (`\label{thm:width-profile}`, Eq. `\eqref{eq:width-profile}`):
    `sum_rpow_neg_mul_aggregateColumnWidth_le_nuclearPower`.
-/

@[expose] public section

namespace Papers.arxiv_2607_28703

open Finset
open scoped Matrix NNReal ENNReal

noncomputable section

private lemma ofLp_sum_smul {ι : Type*} {p : ℝ≥0∞} {m : ℕ} (s : Finset ι) (c : ι → ℝ)
    (u : ι → PiLp p (fun _ : Fin m ↦ ℝ)) (i : Fin m) :
    (∑ q ∈ s, c q • u q).ofLp i = ∑ q ∈ s, c q * (u q).ofLp i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, ih]

private lemma rpow_sum_le_sum_rpow_of_pos {ι : Type*} (s : Finset ι)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Real.zero_rpow hp0.ne']
  | insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow ha0 (Finset.sum_nonneg hs0) hp0.le hp1).trans
      (add_le_add_right (ih hs0) (f a ^ p))

private lemma geom_sum_le_one_div {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (t : ℕ) :
    ∑ j ∈ Finset.range (t + 1), x ^ j ≤ 1 / (1 - x) := by
  have hxpos : 0 < 1 - x := sub_pos.mpr hx1
  induction t with
  | zero =>
    rw [Finset.sum_range_one, pow_zero, le_div_iff₀ hxpos, one_mul]
    linarith
  | succ t ih =>
    rw [Finset.sum_range_succ', pow_zero]
    calc (∑ j ∈ Finset.range (t + 1), x ^ (j + 1)) + 1
        = x * (∑ j ∈ Finset.range (t + 1), x ^ j) + 1 := by
          simp_rw [pow_succ', ← Finset.mul_sum]
      _ ≤ x * (1 / (1 - x)) + 1 := by gcongr
      _ = 1 / (1 - x) := by field_simp [hxpos.ne']; ring

/-! ### 1. Rank-One Tail Approximation Bound -/

section RankOneTail

/-- A sum of `r` rank-one outer products `Matrix.vecMulVec (u q) (v q)` has matrix rank at
most `r`. -/
theorem rank_sum_vecMulVec_le {m n r : ℕ} (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ) :
    (∑ q : Fin r, Matrix.vecMulVec (u q) (v q)).rank ≤ r := by
  let M : Matrix (Fin m) (Fin n) ℝ := ∑ q : Fin r, Matrix.vecMulVec (u q) (v q)
  have hrange : LinearMap.range M.mulVecLin ≤ Submodule.span ℝ (Set.range u) := by
    rintro y ⟨x, rfl⟩
    have hmul : M.mulVecLin x = ∑ q : Fin r, (∑ j : Fin n, v q j * x j) • u q := by
      ext i
      simp only [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
        Matrix.vecMulVec_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul]
    exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  calc M.rank
      = Module.finrank ℝ (LinearMap.range M.mulVecLin) := rfl
    _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range u)) := Submodule.finrank_mono hrange
    _ ≤ Fintype.card (Fin r) := finrank_range_le_card u
    _ = r := Fintype.card_fin r

/-- **Rank-one tail bound**: for any decomposition `A = ∑ q : Fin r, vecMulVec (u q) (v q)`
whose atom costs `‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q)` are antitone, and any
`k < r`, the aggregate column width `aggregateColumnWidth A k` is bounded above by the tail sum
of atom costs from index `k` onward. -/
theorem aggregateColumnWidth_le_sum_tail {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {u : Fin r → Fin m → ℝ} {v : Fin r → Fin n → ℝ}
    (hA : A = ∑ q : Fin r, Matrix.vecMulVec (u q) (v q))
    (_hAntitone : Antitone fun q : Fin r ↦ ‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q))
    {k : ℕ} (hk : k < r) :
    aggregateColumnWidth A k ≤
      ∑ q : Fin r with k ≤ q.val, ‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q) := by
  let uLp : Fin r → EuclideanSpace ℝ (Fin m) := fun q ↦ WithLp.toLp 2 (u q)
  let E : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    Submodule.span ℝ (Set.range fun q : Fin k ↦ uLp ⟨q.val, lt_trans q.isLt hk⟩)
  have hE : Module.finrank ℝ E ≤ k :=
    (finrank_range_le_card fun q : Fin k ↦ uLp ⟨q.val, lt_trans q.isLt hk⟩).trans_eq
      (Fintype.card_fin k)
  refine (aggregateColumnWidth_le_of_subspace A E hE).trans ?_
  have hcol : ∀ j : Fin n,
      Metric.infDist (WithLp.toLp 2 (fun i : Fin m ↦ A i j)) (E : Set _) ≤
        ∑ q : Fin r with k ≤ q.val, |v q j| * ‖uLp q‖ := by
    intro j
    let col : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i : Fin m ↦ A i j)
    let head : EuclideanSpace ℝ (Fin m) := ∑ q : Fin r with q.val < k, v q j • uLp q
    let tail : EuclideanSpace ℝ (Fin m) := ∑ q : Fin r with k ≤ q.val, v q j • uLp q
    have hhead_mem : head ∈ E := by
      refine Submodule.sum_mem E fun q hq ↦ E.smul_mem (v q j) ?_
      have hqlt : q.val < k := (Finset.mem_filter.mp hq).2
      exact Submodule.subset_span ⟨⟨q.val, hqlt⟩, rfl⟩
    have hsplit : col = head + tail := by
      ext i
      have hsplit_sum : (∑ q : Fin r, v q j * u q i) =
          (∑ q : Fin r with q.val < k, v q j * u q i) +
            (∑ q : Fin r with k ≤ q.val, v q j * u q i) := by
        simpa [not_lt] using
          (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r))
            (fun q : Fin r ↦ q.val < k) (fun q : Fin r ↦ v q j * u q i)).symm
      rw [PiLp.add_apply, ofLp_sum_smul, ofLp_sum_smul]
      simp only [col, uLp, hA, Matrix.sum_apply, Matrix.vecMulVec_apply]
      rw [← hsplit_sum]
      exact Finset.sum_congr rfl fun q _ ↦ mul_comm (u q i) (v q j)
    have hsub : col - head = tail := sub_eq_of_eq_add' hsplit
    calc Metric.infDist col (E : Set _)
        ≤ dist col head := Metric.infDist_le_dist_of_mem hhead_mem
      _ = ‖tail‖ := by rw [dist_eq_norm, hsub]
      _ ≤ ∑ q : Fin r with k ≤ q.val, ‖v q j • uLp q‖ := norm_sum_le _ _
      _ = ∑ q : Fin r with k ≤ q.val, |v q j| * ‖uLp q‖ :=
          Finset.sum_congr rfl fun q _ ↦ by rw [norm_smul, Real.norm_eq_abs]
  calc ∑ j : Fin n, Metric.infDist (WithLp.toLp 2 (fun i : Fin m ↦ A i j)) (E : Set _)
      ≤ ∑ j : Fin n, ∑ q : Fin r with k ≤ q.val, |v q j| * ‖uLp q‖ :=
        Finset.sum_le_sum fun j _ ↦ hcol j
    _ = ∑ q : Fin r with k ≤ q.val, ∑ j : Fin n, |v q j| * ‖uLp q‖ := Finset.sum_comm
    _ = ∑ q : Fin r with k ≤ q.val, ‖uLp q‖ * vecL1Norm (v q) :=
        Finset.sum_congr rfl fun q _ ↦ by
          rw [← Finset.sum_mul, vecL1Norm_def, mul_comm]

end RankOneTail

/-! ### 2. Reverse Discrete Hardy Inequality Below One -/

section ReverseHardy

/-- The explicit constant $C_p = 3 / (1 - 2^{-(1-p)})$ appearing in the reverse discrete Hardy
inequality for $0 < p < 1$. -/
def hardyConstant (p : ℝ) : ℝ :=
  3 / (1 - (2 : ℝ) ^ (-(1 - p)))

/-- Definitional expansion of `hardyConstant`. -/
theorem hardyConstant_def (p : ℝ) :
    hardyConstant p = 3 / (1 - (2 : ℝ) ^ (-(1 - p))) := rfl

/-- Positivity of `hardyConstant p` for `0 < p` and `p < 1`. -/
theorem hardyConstant_pos {p : ℝ} (_hp0 : 0 < p) (hp1 : p < 1) :
    0 < hardyConstant p := by
  rw [hardyConstant_def]
  have hlt : (2 : ℝ) ^ (-(1 - p)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  exact div_pos (by norm_num) (sub_pos.mpr hlt)

private lemma sum_Ico_dyadic_rpow_neg_le {p : ℝ} (hp0 : 0 < p) (s : ℕ) :
    ∑ k ∈ Finset.Ico (2 ^ s : ℕ) (2 ^ (s + 1)), (k : ℝ) ^ (-p) ≤
      (2 : ℝ) ^ ((s : ℝ) * (1 - p)) := by
  have hterm : ∀ k ∈ Finset.Ico (2 ^ s : ℕ) (2 ^ (s + 1)),
      (k : ℝ) ^ (-p) ≤ ((2 ^ s : ℕ) : ℝ) ^ (-p) := by
    intro k hk
    have hk_ge : ((2 ^ s : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hk).1
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hk_ge (neg_nonpos.mpr hp0.le)
  have hcard : (Finset.Ico (2 ^ s : ℕ) (2 ^ (s + 1))).card = 2 ^ s := by
    rw [Nat.card_Ico]
    have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
    omega
  calc ∑ k ∈ Finset.Ico (2 ^ s : ℕ) (2 ^ (s + 1)), (k : ℝ) ^ (-p)
      ≤ ∑ _k ∈ Finset.Ico (2 ^ s : ℕ) (2 ^ (s + 1)), ((2 ^ s : ℕ) : ℝ) ^ (-p) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Ico (2 ^ s : ℕ) (2 ^ (s + 1))).card : ℝ) * ((2 ^ s : ℕ) : ℝ) ^ (-p) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 : ℝ) ^ (s : ℝ) * ((2 : ℝ) ^ (s : ℝ)) ^ (-p) := by
        rw [hcard]; push_cast; rw [Real.rpow_natCast]
    _ = (2 : ℝ) ^ ((s : ℝ) * (1 - p)) := by
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; ring

private lemma sum_Ico_one_two_pow_eq (r : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico 1 (2 ^ r), g k =
      ∑ s ∈ Finset.range r, ∑ k ∈ Finset.Ico (2 ^ s) (2 ^ (s + 1)), g k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (Finset.sum_Ico_consecutive g Nat.one_le_two_pow
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ r))).symm

private lemma sum_Ico_dyadic_pred_eq {s r : ℕ} (hsr : s ≤ r) (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Ico s r, ∑ q ∈ Finset.Ico (2 ^ t - 1) (2 ^ (t + 1) - 1), f q =
      ∑ q ∈ Finset.Ico (2 ^ s - 1) (2 ^ r - 1), f q := by
  induction r, hsr using Nat.le_induction with
  | base => simp
  | succ r hsr ih =>
    rw [Finset.sum_Ico_succ_top hsr, ih]
    have h1 : 2 ^ s - 1 ≤ 2 ^ r - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hsr) 1
    have h2 : 2 ^ r - 1 ≤ 2 ^ (r + 1) - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (Nat.le_succ r)) 1
    exact Finset.sum_Ico_consecutive f h1 h2

private lemma sum_Ico_one_dyadic_pred_eq {r : ℕ} (hr : 1 ≤ r) (h : ℕ → ℝ) :
    ∑ t ∈ Finset.Ico 1 r, ∑ q ∈ Finset.Ico (2 ^ (t - 1) - 1) (2 ^ t - 1), h q =
      ∑ q ∈ Finset.range (2 ^ (r - 1) - 1), h q := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    rw [Finset.sum_Ico_succ_top hr, ih, Nat.add_sub_cancel,
      Finset.range_eq_Ico, Finset.range_eq_Ico]
    have h1 : 0 ≤ 2 ^ (r - 1) - 1 := Nat.zero_le _
    have h2 : 2 ^ (r - 1) - 1 ≤ 2 ^ r - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (Nat.sub_le r 1)) 1
    exact Finset.sum_Ico_consecutive h h1 h2

private lemma sum_range_le_of_eq_zero_of_le (N r : ℕ) (f : ℕ → ℝ)
    (hf0 : ∀ q, 0 ≤ f q) (hfr : ∀ q, r ≤ q → f q = 0) :
    ∑ q ∈ Finset.range N, f q ≤ ∑ q ∈ Finset.range r, f q := by
  rcases le_or_gt N r with hNr | hrN
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNr) fun q _ _ ↦ hf0 q
  · have hsplit : ∑ q ∈ Finset.range N, f q =
        (∑ q ∈ Finset.range r, f q) + ∑ q ∈ Finset.Ico r N, f q := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
      exact (Finset.sum_Ico_consecutive f (Nat.zero_le r) hrN.le).symm
    have hzero : ∑ q ∈ Finset.Ico r N, f q = 0 :=
      Finset.sum_eq_zero fun q hq ↦ hfr q (Finset.mem_Ico.mp hq).1
    rw [hsplit, hzero, add_zero]

private lemma sum_dyadic_block_rpow_le {p : ℝ} (hp0 : 0 < p)
    {r : ℕ} (hr : 1 ≤ r) (lamExt : ℕ → ℝ)
    (hExt_nonneg : ∀ q, 0 ≤ lamExt q) (hExt_anti : Antitone lamExt)
    (hExt_zero : ∀ q, r ≤ q → lamExt q = 0) :
    ∑ t ∈ Finset.range r,
        (2 : ℝ) ^ ((t : ℝ) * (1 - p)) *
          (∑ q ∈ Finset.Ico (2 ^ t - 1) (2 ^ (t + 1) - 1), lamExt q) ^ p ≤
      3 * ∑ q ∈ Finset.range r, (lamExt q) ^ p := by
  let b : ℕ → ℝ := fun t ↦ ∑ q ∈ Finset.Ico (2 ^ t - 1) (2 ^ (t + 1) - 1), lamExt q
  have hb_nonneg : ∀ t, 0 ≤ b t := fun t ↦ Finset.sum_nonneg fun q _ ↦ hExt_nonneg q
  have hbt_le : ∀ t : ℕ, b t ≤ (2 : ℝ) ^ t * lamExt (2 ^ t - 1) := by
    intro t
    have hcard : (Finset.Ico (2 ^ t - 1) (2 ^ (t + 1) - 1)).card = 2 ^ t := by
      rw [Nat.card_Ico]
      have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
      omega
    calc b t
        ≤ ∑ _q ∈ Finset.Ico (2 ^ t - 1) (2 ^ (t + 1) - 1), lamExt (2 ^ t - 1) :=
          Finset.sum_le_sum fun q hq ↦ hExt_anti (Finset.mem_Ico.mp hq).1
      _ = ((Finset.Ico (2 ^ t - 1) (2 ^ (t + 1) - 1)).card : ℝ) * lamExt (2 ^ t - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 : ℝ) ^ t * lamExt (2 ^ t - 1) := by rw [hcard]; push_cast; rfl
  have hterm_le : ∀ t : ℕ,
      (2 : ℝ) ^ ((t : ℝ) * (1 - p)) * (b t) ^ p ≤
        (2 : ℝ) ^ t * (lamExt (2 ^ t - 1)) ^ p := by
    intro t
    have hrpow : (b t) ^ p ≤ (2 : ℝ) ^ ((t : ℝ) * p) * (lamExt (2 ^ t - 1)) ^ p := by
      calc (b t) ^ p
          ≤ ((2 : ℝ) ^ t * lamExt (2 ^ t - 1)) ^ p :=
            Real.rpow_le_rpow (hb_nonneg t) (hbt_le t) hp0.le
        _ = ((2 : ℝ) ^ t) ^ p * (lamExt (2 ^ t - 1)) ^ p :=
            Real.mul_rpow (by positivity) (hExt_nonneg _)
        _ = (2 : ℝ) ^ ((t : ℝ) * p) * (lamExt (2 ^ t - 1)) ^ p := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    calc (2 : ℝ) ^ ((t : ℝ) * (1 - p)) * (b t) ^ p
        ≤ (2 : ℝ) ^ ((t : ℝ) * (1 - p)) *
            ((2 : ℝ) ^ ((t : ℝ) * p) * (lamExt (2 ^ t - 1)) ^ p) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = ((2 : ℝ) ^ ((t : ℝ) * (1 - p)) * (2 : ℝ) ^ ((t : ℝ) * p)) *
            (lamExt (2 ^ t - 1)) ^ p := by ring
      _ = (2 : ℝ) ^ t * (lamExt (2 ^ t - 1)) ^ p := by
          rw [← Real.rpow_add (by norm_num)]
          have hexp : (t : ℝ) * (1 - p) + (t : ℝ) * p = (t : ℝ) := by ring
          rw [hexp, Real.rpow_natCast]
  have ht0 : (2 : ℝ) ^ ((0 : ℝ) * (1 - p)) * (b 0) ^ p ≤
      ∑ q ∈ Finset.range r, (lamExt q) ^ p := by
    have h0 := hterm_le 0
    simp only [Nat.cast_zero, zero_mul, Real.rpow_zero, pow_zero, Nat.sub_self, one_mul] at h0 ⊢
    exact h0.trans (Finset.single_le_sum (fun q _ ↦ Real.rpow_nonneg (hExt_nonneg q) p)
      (Finset.mem_range.mpr hr))
  have ht_pos : ∀ t ∈ Finset.Ico 1 r,
      (2 : ℝ) ^ ((t : ℝ) * (1 - p)) * (b t) ^ p ≤
        2 * ∑ q ∈ Finset.Ico (2 ^ (t - 1) - 1) (2 ^ t - 1), (lamExt q) ^ p := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
    have h2t : (2 : ℝ) ^ t = 2 * (2 : ℝ) ^ (t - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel ht1, pow_succ']
    have hcard : (Finset.Ico (2 ^ (t - 1) - 1) (2 ^ t - 1)).card = 2 ^ (t - 1) := by
      rw [Nat.card_Ico]
      have h1 : 1 ≤ 2 ^ (t - 1) := Nat.one_le_two_pow
      have h2 : 2 ^ t = 2 * 2 ^ (t - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel ht1, pow_succ']
      omega
    have hprev : (2 : ℝ) ^ (t - 1) * (lamExt (2 ^ t - 1)) ^ p ≤
        ∑ q ∈ Finset.Ico (2 ^ (t - 1) - 1) (2 ^ t - 1), (lamExt q) ^ p := by
      calc (2 : ℝ) ^ (t - 1) * (lamExt (2 ^ t - 1)) ^ p
          = ((Finset.Ico (2 ^ (t - 1) - 1) (2 ^ t - 1)).card : ℝ) *
              (lamExt (2 ^ t - 1)) ^ p := by rw [hcard]; push_cast; rfl
        _ = ∑ _q ∈ Finset.Ico (2 ^ (t - 1) - 1) (2 ^ t - 1), (lamExt (2 ^ t - 1)) ^ p := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ Finset.Ico (2 ^ (t - 1) - 1) (2 ^ t - 1), (lamExt q) ^ p :=
            Finset.sum_le_sum fun q hq ↦ Real.rpow_le_rpow (hExt_nonneg _)
              (hExt_anti (Finset.mem_Ico.mp hq).2.le) hp0.le
    calc (2 : ℝ) ^ ((t : ℝ) * (1 - p)) * (b t) ^ p
        ≤ (2 : ℝ) ^ t * (lamExt (2 ^ t - 1)) ^ p := hterm_le t
      _ = 2 * ((2 : ℝ) ^ (t - 1) * (lamExt (2 ^ t - 1)) ^ p) := by rw [h2t, mul_assoc]
      _ ≤ 2 * ∑ q ∈ Finset.Ico (2 ^ (t - 1) - 1) (2 ^ t - 1), (lamExt q) ^ p :=
          mul_le_mul_of_nonneg_left hprev (by norm_num)
  have htail_sum :
      ∑ t ∈ Finset.Ico 1 r, (2 : ℝ) ^ ((t : ℝ) * (1 - p)) * (b t) ^ p ≤
        2 * ∑ q ∈ Finset.range r, (lamExt q) ^ p := by
    calc ∑ t ∈ Finset.Ico 1 r, (2 : ℝ) ^ ((t : ℝ) * (1 - p)) * (b t) ^ p
        ≤ ∑ t ∈ Finset.Ico 1 r,
            2 * ∑ q ∈ Finset.Ico (2 ^ (t - 1) - 1) (2 ^ t - 1), (lamExt q) ^ p :=
          Finset.sum_le_sum ht_pos
      _ = 2 * ∑ t ∈ Finset.Ico 1 r,
            ∑ q ∈ Finset.Ico (2 ^ (t - 1) - 1) (2 ^ t - 1), (lamExt q) ^ p :=
          (Finset.mul_sum _ _ _).symm
      _ = 2 * ∑ q ∈ Finset.range (2 ^ (r - 1) - 1), (lamExt q) ^ p := by
          rw [sum_Ico_one_dyadic_pred_eq hr fun q ↦ (lamExt q) ^ p]
      _ ≤ 2 * ∑ q ∈ Finset.range r, (lamExt q) ^ p := by
          refine mul_le_mul_of_nonneg_left (sum_range_le_of_eq_zero_of_le _ r _
            (fun q ↦ Real.rpow_nonneg (hExt_nonneg q) p) fun q hqr ↦ ?_) (by norm_num)
          rw [hExt_zero q hqr, Real.zero_rpow hp0.ne']
  change ∑ t ∈ Finset.range r, (2 : ℝ) ^ ((t : ℝ) * (1 - p)) * (b t) ^ p ≤ _
  conv_lhs => rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hr]
  simp only [Nat.cast_zero, zero_add]
  linarith

/-- **Reverse discrete Hardy inequality (interval-indexed tail form)**: for `0 < p < 1` and any
nonnegative antitone sequence `lam : Fin r → ℝ`,
`∑ k ∈ Finset.Ico 1 r, (k : ℝ) ^ (-p) * (∑ q : Fin r with k ≤ q.val, lam q) ^ p` is bounded
above by `hardyConstant p * ∑ q : Fin r, (lam q) ^ p`. -/
theorem sum_Ico_rpow_neg_mul_sum_tail_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {r : ℕ} (lam : Fin r → ℝ) (hnonneg : ∀ q, 0 ≤ lam q) (hanti : Antitone lam) :
    ∑ k ∈ Finset.Ico 1 r, (k : ℝ) ^ (-p) * (∑ q : Fin r with k ≤ q.val, lam q) ^ p ≤
      hardyConstant p * ∑ q : Fin r, (lam q) ^ p := by
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · have hIco : Finset.Ico 1 r = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [hIco, Finset.sum_empty]
    exact mul_nonneg (hardyConstant_pos hp0 hp1).le
      (Finset.sum_nonneg fun q _ ↦ Real.rpow_nonneg (hnonneg q) p)
  · have hr1 : 1 ≤ r := by omega
    let lamExt : ℕ → ℝ := fun q ↦ if hq : q < r then lam ⟨q, hq⟩ else 0
    have hExt_nonneg : ∀ q, 0 ≤ lamExt q := fun q ↦ by
      dsimp only [lamExt]; split_ifs with hq
      · exact hnonneg ⟨q, hq⟩
      · exact le_rfl
    have hExt_anti : Antitone lamExt := by
      intro a b hab
      by_cases ha : a < r <;> by_cases hb : b < r <;>
        simp only [lamExt, ha, hb, ↓reduceDIte]
      · exact hanti (Fin.mk_le_mk.mpr hab)
      · exact hnonneg ⟨a, ha⟩
      · exact absurd (lt_of_le_of_lt hab hb) ha
      · exact le_rfl
    have hExt_zero : ∀ q, r ≤ q → lamExt q = 0 := fun q hqr ↦ by
      simp [lamExt, not_lt.mpr hqr]
    let b : ℕ → ℝ := fun t ↦ ∑ q ∈ Finset.Ico (2 ^ t - 1) (2 ^ (t + 1) - 1), lamExt q
    let B : ℕ → ℝ := fun s ↦ ∑ q ∈ Finset.Ico (2 ^ s - 1) (2 ^ r - 1), lamExt q
    have hb_nonneg : ∀ t, 0 ≤ b t := fun t ↦ Finset.sum_nonneg fun q _ ↦ hExt_nonneg q
    have hB_nonneg : ∀ s, 0 ≤ B s := fun s ↦ Finset.sum_nonneg fun q _ ↦ hExt_nonneg q
    have htail_eq : ∀ k : ℕ, (∑ q : Fin r with k ≤ q.val, lam q) =
        ∑ q ∈ Finset.Ico k r, lamExt q := by
      intro k
      have hIco : Finset.Ico k r = (Finset.range r).filter (fun q ↦ k ≤ q) := by
        ext q; simp [Finset.mem_Ico, Finset.mem_range, and_comm]
      symm
      rw [hIco, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs
      · simp [lamExt, q.isLt]
      · rfl
    let g : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-p) * (∑ q : Fin r with k ≤ q.val, lam q) ^ p
    have hg_nonneg : ∀ k, 0 ≤ g k := fun k ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) (-p))
        (Real.rpow_nonneg (Finset.sum_nonneg fun q _ ↦ hnonneg q) p)
    have hstep1 : ∑ k ∈ Finset.Ico 1 r, g k ≤
        ∑ s ∈ Finset.range r, ∑ k ∈ Finset.Ico (2 ^ s) (2 ^ (s + 1)), g k := by
      rw [← sum_Ico_one_two_pow_eq r g]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico_right (Nat.lt_two_pow_self.le)) fun k _ _ ↦ hg_nonneg k
    have hblock : ∀ s ∈ Finset.range r,
        ∑ k ∈ Finset.Ico (2 ^ s) (2 ^ (s + 1)), g k ≤
          (2 : ℝ) ^ ((s : ℝ) * (1 - p)) * (B s) ^ p := by
      intro s hs
      have hsr : s < r := Finset.mem_range.mp hs
      have hsub : ∀ k ∈ Finset.Ico (2 ^ s) (2 ^ (s + 1)),
          (∑ q : Fin r with k ≤ q.val, lam q) ^ p ≤ (B s) ^ p := by
        intro k hk
        rw [htail_eq k]
        have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        have h2 : 2 ^ s ≤ k := (Finset.mem_Ico.mp hk).1
        have h3 : r < 2 ^ r := Nat.lt_two_pow_self
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun q _ ↦ hExt_nonneg q)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) (by omega))
            fun q _ _ ↦ hExt_nonneg q) hp0.le
      calc ∑ k ∈ Finset.Ico (2 ^ s : ℕ) (2 ^ (s + 1)), g k
          ≤ ∑ k ∈ Finset.Ico (2 ^ s : ℕ) (2 ^ (s + 1)), (k : ℝ) ^ (-p) * (B s) ^ p :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hsub k hk)
              (Real.rpow_nonneg (Nat.cast_nonneg k) (-p))
        _ = (∑ k ∈ Finset.Ico (2 ^ s : ℕ) (2 ^ (s + 1)), (k : ℝ) ^ (-p)) * (B s) ^ p :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (2 : ℝ) ^ ((s : ℝ) * (1 - p)) * (B s) ^ p :=
            mul_le_mul_of_nonneg_right (sum_Ico_dyadic_rpow_neg_le hp0 s)
              (Real.rpow_nonneg (hB_nonneg s) p)
    have hBs_rpow : ∀ s ∈ Finset.range r, (B s) ^ p ≤ ∑ t ∈ Finset.Ico s r, (b t) ^ p := by
      intro s hs
      have hsr : s ≤ r := (Finset.mem_range.mp hs).le
      have hBeq : B s = ∑ t ∈ Finset.Ico s r, b t := (sum_Ico_dyadic_pred_eq hsr lamExt).symm
      rw [hBeq]
      exact rpow_sum_le_sum_rpow_of_pos (Finset.Ico s r) (fun t _ ↦ hb_nonneg t) hp0 hp1.le
    have hswap :
        ∑ s ∈ Finset.range r, (2 : ℝ) ^ ((s : ℝ) * (1 - p)) * (B s) ^ p ≤
          ∑ t ∈ Finset.range r,
            (b t) ^ p * ∑ s ∈ Finset.range (t + 1), (2 : ℝ) ^ ((s : ℝ) * (1 - p)) := by
      calc ∑ s ∈ Finset.range r, (2 : ℝ) ^ ((s : ℝ) * (1 - p)) * (B s) ^ p
          ≤ ∑ s ∈ Finset.range r,
              (2 : ℝ) ^ ((s : ℝ) * (1 - p)) * ∑ t ∈ Finset.Ico s r, (b t) ^ p :=
            Finset.sum_le_sum fun s hs ↦
              mul_le_mul_of_nonneg_left (hBs_rpow s hs) (by positivity)
        _ = ∑ s ∈ Finset.range r,
              ∑ t ∈ Finset.Ico s r, (2 : ℝ) ^ ((s : ℝ) * (1 - p)) * (b t) ^ p :=
            Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
        _ = ∑ t ∈ Finset.range r,
              ∑ s ∈ Finset.range (t + 1), (2 : ℝ) ^ ((s : ℝ) * (1 - p)) * (b t) ^ p := by
            have hfilter1 : ∀ s ∈ Finset.range r,
                (∑ t ∈ Finset.Ico s r, (2 : ℝ) ^ ((s : ℝ) * (1 - p)) * (b t) ^ p) =
                  ∑ t ∈ Finset.range r,
                    if s ≤ t then (2 : ℝ) ^ ((s : ℝ) * (1 - p)) * (b t) ^ p else 0 := by
              intro s _
              have hIco : Finset.Ico s r = (Finset.range r).filter (fun t ↦ s ≤ t) := by
                ext t; simp [Finset.mem_Ico, Finset.mem_range, and_comm]
              rw [hIco, Finset.sum_filter]
            have hfilter2 : ∀ t ∈ Finset.range r,
                (∑ s ∈ Finset.range (t + 1), (2 : ℝ) ^ ((s : ℝ) * (1 - p)) * (b t) ^ p) =
                  ∑ s ∈ Finset.range r,
                    if s ≤ t then (2 : ℝ) ^ ((s : ℝ) * (1 - p)) * (b t) ^ p else 0 := by
              intro t ht
              have htr : t + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
              have hrng : Finset.range (t + 1) = (Finset.range r).filter (fun s ↦ s ≤ t) := by
                ext s; simp only [Finset.mem_range, Finset.mem_filter]; omega
              rw [hrng, Finset.sum_filter]
            rw [Finset.sum_congr rfl hfilter1, Finset.sum_comm]
            exact Finset.sum_congr rfl fun t ht ↦ (hfilter2 t ht).symm
        _ = ∑ t ∈ Finset.range r,
              (b t) ^ p * ∑ s ∈ Finset.range (t + 1), (2 : ℝ) ^ ((s : ℝ) * (1 - p)) :=
            Finset.sum_congr rfl fun t _ ↦ by
              rw [← Finset.sum_mul, mul_comm]
    let rho : ℝ := (2 : ℝ) ^ (-(1 - p))
    have hrho0 : 0 ≤ rho := by positivity
    have hrho1 : rho < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hgeom : ∀ t : ℕ,
        ∑ s ∈ Finset.range (t + 1), (2 : ℝ) ^ ((s : ℝ) * (1 - p)) ≤
          (2 : ℝ) ^ ((t : ℝ) * (1 - p)) / (1 - rho) := by
      intro t
      have hterm_eq : ∀ s ∈ Finset.range (t + 1),
          (2 : ℝ) ^ ((s : ℝ) * (1 - p)) =
            (2 : ℝ) ^ ((t : ℝ) * (1 - p)) * rho ^ (t - s) := by
        intro s hs
        have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hcast : ((t - s : ℕ) : ℝ) = (t : ℝ) - (s : ℝ) := Nat.cast_sub hst
        rw [← Real.rpow_natCast rho (t - s), hcast]
        dsimp only [rho]
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; ring
      have hrev : ∑ s ∈ Finset.range (t + 1), rho ^ (t - s) =
          ∑ j ∈ Finset.range (t + 1), rho ^ j := by
        simpa using Finset.sum_range_reflect (fun j ↦ rho ^ j) (t + 1)
      calc ∑ s ∈ Finset.range (t + 1), (2 : ℝ) ^ ((s : ℝ) * (1 - p))
          = ∑ s ∈ Finset.range (t + 1), (2 : ℝ) ^ ((t : ℝ) * (1 - p)) * rho ^ (t - s) :=
            Finset.sum_congr rfl hterm_eq
        _ = (2 : ℝ) ^ ((t : ℝ) * (1 - p)) * ∑ s ∈ Finset.range (t + 1), rho ^ (t - s) :=
            (Finset.mul_sum _ _ _).symm
        _ = (2 : ℝ) ^ ((t : ℝ) * (1 - p)) * ∑ j ∈ Finset.range (t + 1), rho ^ j := by rw [hrev]
        _ ≤ (2 : ℝ) ^ ((t : ℝ) * (1 - p)) * (1 / (1 - rho)) :=
            mul_le_mul_of_nonneg_left (geom_sum_le_one_div hrho0 hrho1 t) (by positivity)
        _ = (2 : ℝ) ^ ((t : ℝ) * (1 - p)) / (1 - rho) := mul_one_div _ _
    have hsum_lam : ∑ q ∈ Finset.range r, (lamExt q) ^ p = ∑ q : Fin r, (lam q) ^ p := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun q _ ↦ by simp [lamExt, q.isLt]
    calc ∑ k ∈ Finset.Ico 1 r, g k
        ≤ ∑ s ∈ Finset.range r, ∑ k ∈ Finset.Ico (2 ^ s) (2 ^ (s + 1)), g k := hstep1
      _ ≤ ∑ s ∈ Finset.range r, (2 : ℝ) ^ ((s : ℝ) * (1 - p)) * (B s) ^ p :=
          Finset.sum_le_sum hblock
      _ ≤ ∑ t ∈ Finset.range r,
            (b t) ^ p * ∑ s ∈ Finset.range (t + 1), (2 : ℝ) ^ ((s : ℝ) * (1 - p)) := hswap
      _ ≤ ∑ t ∈ Finset.range r,
            (b t) ^ p * ((2 : ℝ) ^ ((t : ℝ) * (1 - p)) / (1 - rho)) :=
          Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hgeom t)
            (Real.rpow_nonneg (hb_nonneg t) p)
      _ = (1 / (1 - rho)) * ∑ t ∈ Finset.range r, (2 : ℝ) ^ ((t : ℝ) * (1 - p)) * (b t) ^ p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          ring
      _ ≤ (1 / (1 - rho)) * (3 * ∑ q ∈ Finset.range r, (lamExt q) ^ p) :=
          mul_le_mul_of_nonneg_left
            (sum_dyadic_block_rpow_le hp0 hr1 lamExt hExt_nonneg hExt_anti hExt_zero)
            (one_div_nonneg.mpr (sub_pos.mpr hrho1).le)
      _ = hardyConstant p * ∑ q : Fin r, (lam q) ^ p := by
          rw [hsum_lam, hardyConstant_def]
          dsimp only [rho]
          ring

/-- **Reverse discrete Hardy inequality (weak tail form)**: for `0 < p < 1` and any nonnegative
antitone sequence `lam : Fin r → ℝ`,
`∑ k : Fin r with 1 ≤ k.val, (k.val : ℝ) ^ (-p) * (∑ q : Fin r with k.val ≤ q.val, lam q) ^ p`
is bounded above by `hardyConstant p * ∑ q : Fin r, (lam q) ^ p`. -/
theorem sum_rpow_neg_mul_sum_tail_le_of_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {r : ℕ} (lam : Fin r → ℝ) (hnonneg : ∀ q, 0 ≤ lam q) (hanti : Antitone lam) :
    ∑ k : Fin r with 1 ≤ k.val,
        (k.val : ℝ) ^ (-p) * (∑ q : Fin r with k.val ≤ q.val, lam q) ^ p ≤
      hardyConstant p * ∑ q : Fin r, (lam q) ^ p := by
  have heq :
      (∑ k ∈ Finset.Ico 1 r, (k : ℝ) ^ (-p) * (∑ q : Fin r with k ≤ q.val, lam q) ^ p) =
        ∑ k : Fin r with 1 ≤ k.val,
          (k.val : ℝ) ^ (-p) * (∑ q : Fin r with k.val ≤ q.val, lam q) ^ p := by
    have hIco : Finset.Ico 1 r = (Finset.range r).filter (fun k ↦ 1 ≤ k) := by
      ext k; simp [Finset.mem_Ico, Finset.mem_range, and_comm]
    rw [hIco, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range, Finset.sum_filter]
  exact heq ▸ sum_Ico_rpow_neg_mul_sum_tail_le hp0 hp1 lam hnonneg hanti

/-- **Reverse discrete Hardy inequality (strict tail form)**: for `0 < p < 1` and any
nonnegative antitone sequence `lam : Fin r → ℝ`,
`∑ k : Fin r with 1 ≤ k.val, (k.val : ℝ) ^ (-p) * (∑ q : Fin r with k.val < q.val, lam q) ^ p`
is bounded above by `hardyConstant p * ∑ q : Fin r, (lam q) ^ p`. -/
theorem sum_rpow_neg_mul_sum_tail_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {r : ℕ} (lam : Fin r → ℝ) (hnonneg : ∀ q, 0 ≤ lam q) (hanti : Antitone lam) :
    ∑ k : Fin r with 1 ≤ k.val,
        (k.val : ℝ) ^ (-p) * (∑ q : Fin r with k.val < q.val, lam q) ^ p ≤
      hardyConstant p * ∑ q : Fin r, (lam q) ^ p := by
  refine (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (Finset.sum_nonneg fun q _ ↦ hnonneg q)
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ q, (Finset.mem_filter.mp hq).2.le⟩)
      fun q _ _ ↦ hnonneg q) hp0.le)
    (Real.rpow_nonneg (Nat.cast_nonneg k.val) (-p))).trans ?_
  exact sum_rpow_neg_mul_sum_tail_le_of_le hp0 hp1 lam hnonneg hanti

end ReverseHardy

/-! ### 3. Finite-Dimensional Width Obstruction -/

section WidthObstruction

private lemma vecMulVec_eq_zero_of_mul_vecL1Norm_eq_zero {m n : ℕ}
    (u : Fin m → ℝ) (v : Fin n → ℝ)
    (h : ‖WithLp.toLp 2 u‖ * vecL1Norm v = 0) :
    Matrix.vecMulVec u v = 0 := by
  rcases mul_eq_zero.mp h with hu | hv
  · have hu0 : WithLp.toLp 2 u = 0 := norm_eq_zero.mp hu
    ext i j
    have hui : u i = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x.ofLp i) hu0
    simp [Matrix.vecMulVec_apply, hui]
  · rw [vecL1Norm_def] at hv
    have hv0 : ∀ j ∈ (Finset.univ : Finset (Fin n)), |v j| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (v j)).mp hv
    ext i j
    have hvj : v j = 0 := abs_eq_zero.mp (hv0 j (Finset.mem_univ j))
    simp [Matrix.vecMulVec_apply, hvj]

private lemma exists_antitone_atoms_of_eq {m n r₀ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {p : ℝ} (hp0 : 0 < p) (u₀ : Fin r₀ → Fin m → ℝ) (v₀ : Fin r₀ → Fin n → ℝ)
    (hA : A = ∑ q : Fin r₀, Matrix.vecMulVec (u₀ q) (v₀ q)) :
    ∃ (r : ℕ) (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ),
      A = ∑ q : Fin r, Matrix.vecMulVec (u q) (v q) ∧
      Antitone (fun q : Fin r ↦ ‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q)) ∧
      (∑ q : Fin r, (‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q)) ^ p) =
        ∑ q : Fin r₀, (‖WithLp.toLp 2 (u₀ q)‖ * vecL1Norm (v₀ q)) ^ p := by
  let lam₀ : Fin r₀ → ℝ := fun q ↦ ‖WithLp.toLp 2 (u₀ q)‖ * vecL1Norm (v₀ q)
  let S : Finset (Fin r₀) := Finset.univ.filter (fun q : Fin r₀ ↦ lam₀ q ≠ 0)
  let e : Fin S.card ≃ S := (Finset.orderIsoOfFin S rfl).toEquiv
  let u₁ : Fin S.card → Fin m → ℝ := fun q ↦ u₀ (e q).1
  let v₁ : Fin S.card → Fin n → ℝ := fun q ↦ v₀ (e q).1
  let lam₁ : Fin S.card → ℝ := fun q ↦ ‖WithLp.toLp 2 (u₁ q)‖ * vecL1Norm (v₁ q)
  let σ : Equiv.Perm (Fin S.card) := Tuple.sortDesc lam₁
  let u : Fin S.card → Fin m → ℝ := fun q ↦ u₁ (σ q)
  let v : Fin S.card → Fin n → ℝ := fun q ↦ v₁ (σ q)
  refine ⟨S.card, u, v, ?_, Tuple.antitone_sortDesc lam₁, ?_⟩
  · have hfilt : ∑ q ∈ S, Matrix.vecMulVec (u₀ q) (v₀ q) =
        ∑ q : Fin r₀, Matrix.vecMulVec (u₀ q) (v₀ q) := by
      refine Finset.sum_filter_of_ne fun q _ hne hzero ↦ ?_
      exact hne (vecMulVec_eq_zero_of_mul_vecL1Norm_eq_zero (u₀ q) (v₀ q) hzero)
    calc A
        = ∑ q : Fin r₀, Matrix.vecMulVec (u₀ q) (v₀ q) := hA
      _ = ∑ q ∈ S, Matrix.vecMulVec (u₀ q) (v₀ q) := hfilt.symm
      _ = ∑ q : S, Matrix.vecMulVec (u₀ q.1) (v₀ q.1) := (Finset.sum_coe_sort S _).symm
      _ = ∑ q : Fin S.card, Matrix.vecMulVec (u₁ q) (v₁ q) :=
          (Equiv.sum_comp e fun q : S ↦ Matrix.vecMulVec (u₀ q.1) (v₀ q.1)).symm
      _ = ∑ q : Fin S.card, Matrix.vecMulVec (u q) (v q) :=
          (Equiv.sum_comp σ fun q : Fin S.card ↦ Matrix.vecMulVec (u₁ q) (v₁ q)).symm
  · have hfilt : ∑ q ∈ S, (lam₀ q) ^ p = ∑ q : Fin r₀, (lam₀ q) ^ p := by
      refine Finset.sum_filter_of_ne fun q _ hne hzero ↦ ?_
      apply hne
      rw [hzero, Real.zero_rpow hp0.ne']
    calc ∑ q : Fin S.card, (‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q)) ^ p
        = ∑ q : Fin S.card, (lam₁ (σ q)) ^ p := rfl
      _ = ∑ q : Fin S.card, (lam₁ q) ^ p :=
          Equiv.sum_comp σ fun q : Fin S.card ↦ (lam₁ q) ^ p
      _ = ∑ q : S, (lam₀ q.1) ^ p :=
          Equiv.sum_comp e fun q : S ↦ (lam₀ q.1) ^ p
      _ = ∑ q ∈ S, (lam₀ q) ^ p := Finset.sum_coe_sort S (fun q ↦ (lam₀ q) ^ p)
      _ = ∑ q : Fin r₀, (lam₀ q) ^ p := hfilt

/-- **Finite-dimensional width obstruction**: for every finite real matrix `A` and every
`0 < p < 1`, `(1 / hardyConstant p)` times
`∑ k ∈ Finset.Ico 1 A.rank, (k : ℝ) ^ (-p) * (aggregateColumnWidth A k) ^ p`
is bounded above by `finiteNuclearPower A p`. -/
theorem sum_rpow_neg_mul_aggregateColumnWidth_le_nuclearPower {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 / hardyConstant p) *
      ∑ k ∈ Finset.Ico 1 A.rank, (k : ℝ) ^ (-p) * (aggregateColumnWidth A k) ^ p ≤
      finiteNuclearPower A p := by
  have hCpos : 0 < hardyConstant p := hardyConstant_pos hp0 hp1
  rcases le_or_gt A.rank 1 with hrank | hrank
  · have hIco : Finset.Ico 1 A.rank = ∅ := Finset.Ico_eq_empty_of_le hrank
    rw [hIco, Finset.sum_empty, mul_zero]
    exact finiteNuclearPower_nonneg A p
  · rw [le_finiteNuclearPower_iff]
    intro r₀ u₀ v₀ hA₀
    obtain ⟨r, u, v, hA, hAnti, hsum_eq⟩ := exists_antitone_atoms_of_eq A hp0 u₀ v₀ hA₀
    let lam : Fin r → ℝ := fun q ↦ ‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q)
    have hlam_nonneg : ∀ q, 0 ≤ lam q := fun q ↦
      mul_nonneg (norm_nonneg _) (vecL1Norm_nonneg _)
    have hrank_le : A.rank ≤ r := hA ▸ rank_sum_vecMulVec_le u v
    have htail_bound :
        ∑ k ∈ Finset.Ico 1 A.rank, (k : ℝ) ^ (-p) * (aggregateColumnWidth A k) ^ p ≤
          ∑ k ∈ Finset.Ico 1 r, (k : ℝ) ^ (-p) * (∑ q : Fin r with k ≤ q.val, lam q) ^ p := by
      have hterm : ∀ k ∈ Finset.Ico 1 A.rank,
          (k : ℝ) ^ (-p) * (aggregateColumnWidth A k) ^ p ≤
            (k : ℝ) ^ (-p) * (∑ q : Fin r with k ≤ q.val, lam q) ^ p := by
        intro k hk
        have hkr : k < r := lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hrank_le
        have hD : aggregateColumnWidth A k ≤ ∑ q : Fin r with k ≤ q.val, lam q :=
          aggregateColumnWidth_le_sum_tail A hA hAnti hkr
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (aggregateColumnWidth_nonneg A k) hD hp0.le)
          (Real.rpow_nonneg (Nat.cast_nonneg k) (-p))
      calc ∑ k ∈ Finset.Ico 1 A.rank, (k : ℝ) ^ (-p) * (aggregateColumnWidth A k) ^ p
          ≤ ∑ k ∈ Finset.Ico 1 A.rank,
              (k : ℝ) ^ (-p) * (∑ q : Fin r with k ≤ q.val, lam q) ^ p :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ k ∈ Finset.Ico 1 r,
              (k : ℝ) ^ (-p) * (∑ q : Fin r with k ≤ q.val, lam q) ^ p :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hrank_le)
              fun k _ _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) (-p))
                (Real.rpow_nonneg (Finset.sum_nonneg fun q _ ↦ hlam_nonneg q) p)
    have hhardy :
        ∑ k ∈ Finset.Ico 1 r, (k : ℝ) ^ (-p) * (∑ q : Fin r with k ≤ q.val, lam q) ^ p ≤
          hardyConstant p * ∑ q : Fin r, (lam q) ^ p :=
      sum_Ico_rpow_neg_mul_sum_tail_le hp0 hp1 lam hlam_nonneg hAnti
    calc (1 / hardyConstant p) *
          ∑ k ∈ Finset.Ico 1 A.rank, (k : ℝ) ^ (-p) * (aggregateColumnWidth A k) ^ p
        ≤ (1 / hardyConstant p) * (hardyConstant p * ∑ q : Fin r, (lam q) ^ p) :=
          mul_le_mul_of_nonneg_left (htail_bound.trans hhardy) (one_div_nonneg.mpr hCpos.le)
      _ = ∑ q : Fin r, (lam q) ^ p := by field_simp [hCpos.ne']
      _ = ∑ q : Fin r₀, (‖WithLp.toLp 2 (u₀ q)‖ * vecL1Norm (v₀ q)) ^ p := hsum_eq

/-- **Finite-dimensional width obstruction (cleared-denominator form)**: for every finite real
matrix `A` and every `0 < p < 1`,
`∑ k ∈ Finset.Ico 1 A.rank, (k : ℝ) ^ (-p) * (aggregateColumnWidth A k) ^ p`
is bounded above by `hardyConstant p * finiteNuclearPower A p`. -/
theorem sum_rpow_neg_mul_aggregateColumnWidth_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∑ k ∈ Finset.Ico 1 A.rank, (k : ℝ) ^ (-p) * (aggregateColumnWidth A k) ^ p ≤
      hardyConstant p * finiteNuclearPower A p := by
  have hCpos : 0 < hardyConstant p := hardyConstant_pos hp0 hp1
  have h := sum_rpow_neg_mul_aggregateColumnWidth_le_nuclearPower A hp0 hp1
  rwa [one_div, inv_mul_le_iff₀ hCpos] at h

end WidthObstruction

/-! ### 4. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness for the reverse discrete Hardy inequality on `Fin 2` with
`lam = ![2, 1]`, yielding `1 ≤ hardyConstant p * (2 ^ p + 1)` for `0 < p < 1`. -/
theorem reverseHardy_two_witness {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 ≤ hardyConstant p * ((2 : ℝ) ^ p + 1) := by
  let lam : Fin 2 → ℝ := ![(2 : ℝ), 1]
  have hnonneg : ∀ q : Fin 2, 0 ≤ lam q := fun q ↦ by fin_cases q <;> norm_num [lam]
  have hanti : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have h := sum_Ico_rpow_neg_mul_sum_tail_le hp0 hp1 lam hnonneg hanti
  have hIco : Finset.Ico 1 2 = {1} := by decide
  have htail : (∑ q : Fin 2 with 1 ≤ q.val, lam q) = 1 := by
    rw [Finset.sum_filter, Fin.sum_univ_two]
    norm_num [lam]
  rw [hIco, Finset.sum_singleton, Nat.cast_one, Real.one_rpow, one_mul, htail, Real.one_rpow,
    Fin.sum_univ_two] at h
  simpa [lam] using h

/-- Width obstruction lower bound instantiated on the $2 \times 2$ prefix matrix $T_2$ for any
$0 < p < 1$. -/
theorem widthObstruction_prefixMatrix_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 / hardyConstant p) * (aggregateColumnWidth (prefixMatrix 2) 1) ^ p ≤
      finiteNuclearPower (prefixMatrix 2) p := by
  have h := sum_rpow_neg_mul_aggregateColumnWidth_le_nuclearPower (prefixMatrix 2) hp0 hp1
  have hIco : Finset.Ico 1 (prefixMatrix 2).rank = {1} := by
    rw [rank_prefixMatrix_two]; decide
  simpa [hIco] using h

/-- Strict positivity of the width obstruction lower bound on $T_2$ for every $0 < p < 1$. -/
theorem widthObstruction_prefixMatrix_two_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < (1 / hardyConstant p) * (aggregateColumnWidth (prefixMatrix 2) 1) ^ p :=
  mul_pos (one_div_pos.mpr (hardyConstant_pos hp0 hp1))
    (Real.rpow_pos_of_pos aggregateColumnWidth_prefixMatrix_two_one_pos p)

end NonVacuityWitnesses

end

end Papers.arxiv_2607_28703

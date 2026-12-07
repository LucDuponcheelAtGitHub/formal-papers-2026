module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, S. Lu, X. Dong, "A sharp upper bound
   on the number of spanning forests of regular graphs", arXiv:2610.05722v1,
   https://arxiv.org/abs/2610.05722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.RegularGirth
public import Papers.arxiv_2610_05722.CycleLoss
public import Papers.arxiv_2610_05722.MatchingExcess

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Sharp Upper Bound on the Number of Spanning Forests of Regular Graphs

Formalization of the main results of Tingzeng Wu, Shuxin Lu, and Xiangshuai Dong,
*A sharp upper bound on the number of spanning forests of regular graphs* (`arXiv:2610.05722`),
Sections 1 and 3:
- Resolution of the Bencs–Csikvári conjecture (`\label{thm2}`): every $r$-regular simple graph $G$
  on $n$ vertices with $r \ge 3$ satisfies
  $F(G)^{1/n} \le (r - 1)^{r - 1} / (r^2 - 2r - 1)^{r/2 - 1}$, with strict inequality whenever
  $n \ge 1$.
- Quantitative cycle-correction upper bound (`\label{cor:cycle-correction}`): for $r \ge 4$ and
  $n \ge 1$,
  $F(G) \le \mathcal{A}_r(r + 1)^n \exp(-\eta_r \sum_{C \in \mathcal{C}(G)} \rho_r^{-|C|})$.
- Degree-power upper bound (`\cite{Bencs2023}`): every $r$-regular graph on $n$ vertices with
  $r \ge 2$ satisfies $F(G) \le r^n$, proved via $r = 2$, $2\sqrt{2} < 3$, and
  $(r - 1)^{r - 1} / (r^2 - 2r - 1)^{r/2 - 1} < r$ for $r \ge 4$.
- Existence of sequences of nonempty finite $r$-regular simple graphs whose girth tends to infinity
  (`Erdős–Sachs`) and strictness of the upper bound on every nonempty finite $r$-regular graph
  (`\label{rem:sharpness}`; the accompanying large-girth limit and supremum optimality identities
  of `\label{rem:sharpness}` are proved in `Papers.«arxiv-2610.05722».GirthOptimality`).

## Main declarations

- **Bencs–Csikvári constant and quantitative parameters**:
  `Papers.«arxiv-2610.05722».bencsCsikvariConst`,
  `Papers.«arxiv-2610.05722».bencsCsikvariConst_def`,
  `Papers.«arxiv-2610.05722».bencsCsikvariConst_three`,
  `Papers.«arxiv-2610.05722».bencsCsikvariConst_pos`,
  `Papers.«arxiv-2610.05722».one_lt_bencsCsikvariConst`,
  `Papers.«arxiv-2610.05722».bencsCsikvariConst_lt_self`,
  `Papers.«arxiv-2610.05722».qReg`,
  `Papers.«arxiv-2610.05722».etaReg`.
- **Main theorems and corollaries**:
  `Papers.«arxiv-2610.05722».spanningForestCount_le_cycle_correction`,
  `Papers.«arxiv-2610.05722».spanningForestCount_rpow_inv_card_le`,
  `Papers.«arxiv-2610.05722».spanningForestCount_rpow_inv_card_lt`,
  `Papers.«arxiv-2610.05722».spanningForestCount_le_bencsCsikvariConst_pow`,
  `Papers.«arxiv-2610.05722».spanningForestCount_le_deg_pow`,
  `Papers.«arxiv-2610.05722».exists_regular_girth_tendsto_atTop`.
- **Concrete non-vacuity witnesses**:
  `Papers.«arxiv-2610.05722».witness_mainTheorem_top_fin_four` ($K_4$, $r = 3$),
  `Papers.«arxiv-2610.05722».witness_mainTheorem_top_fin_five` ($K_5$, $r = 4$),
  `Papers.«arxiv-2610.05722».witness_mainTheorem_bipartite_three_three` ($K_{3,3}$, $r = 3$),
  `Papers.«arxiv-2610.05722».witness_mainTheorem_octahedron` ($K_{2,2,2}$, $r = 4$),
  `Papers.«arxiv-2610.05722».witness_cycleGraph_four` ($C_4$, $r = 2$).

## Source correspondence

`arXiv:2610.05722`
(`A_sharp_upper_bound_on_the_number_of_spanning_forests_of_regular_graphs.tex`,
`arXiv:2610.05722`):
- lines 136–141 (`\cite{Bencs2023}` degree-power bound):
  `Papers.«arxiv-2610.05722».spanningForestCount_le_deg_pow`;
- lines 143–155 (`\label{thm2}`, Bencs–Csikvári conjecture and main upper bound):
  `Papers.«arxiv-2610.05722».spanningForestCount_rpow_inv_card_le`,
  `Papers.«arxiv-2610.05722».spanningForestCount_le_bencsCsikvariConst_pow`;
- lines 156–172 (`\label{rem:sharpness}`, large-girth existence and strictness):
  `Papers.«arxiv-2610.05722».exists_regular_girth_tendsto_atTop`,
  `Papers.«arxiv-2610.05722».spanningForestCount_rpow_inv_card_lt`;
- lines 1147–1201 (main bound proof) and lines 1204–1220 (`\label{cor:cycle-correction}`):
  `Papers.«arxiv-2610.05722».spanningForestCount_le_cycle_correction`.

-/

public section

namespace Papers.arxiv_2610_05722

open SimpleGraph
open scoped Finset

section Constants

/-- The Bencs–Csikvári exponential constant
`(r - 1)^(r - 1) / (r^2 - 2*r - 1)^(r / 2 - 1)` for `r ≥ 3`. -/
noncomputable def bencsCsikvariConst (r : ℕ) : ℝ :=
  ((r : ℝ) - 1) ^ (r - 1) / ((r : ℝ) ^ 2 - 2 * (r : ℝ) - 1) ^ ((r : ℝ) / 2 - 1)

/-- Definitional unfolding of `Papers.«arxiv-2610.05722».bencsCsikvariConst`. -/
theorem bencsCsikvariConst_def (r : ℕ) :
    bencsCsikvariConst r =
      ((r : ℝ) - 1) ^ (r - 1) / ((r : ℝ) ^ 2 - 2 * (r : ℝ) - 1) ^ ((r : ℝ) / 2 - 1) := by rfl

/-- Evaluation at `r = 3`: `bencsCsikvariConst 3 = 2 * √2`. -/
theorem bencsCsikvariConst_three : bencsCsikvariConst 3 = 2 * Real.sqrt 2 := by
  rw [bencsCsikvariConst_def]
  have hbase : ((3 : ℕ) : ℝ) ^ 2 - 2 * ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  have hexp : ((3 : ℕ) : ℝ) / 2 - 1 = 1 / 2 := by norm_num
  have hnum : (((3 : ℕ) : ℝ) - 1) ^ (3 - 1) = 4 := by norm_num
  rw [hbase, hexp, hnum, ← Real.sqrt_eq_rpow]
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hs0]
  linarith [hs2]

private lemma r_sq_sub_two_r_sub_one_pos {r : ℕ} (hr : 3 ≤ r) :
    0 < (r : ℝ) ^ 2 - 2 * (r : ℝ) - 1 := by
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith

/-- Positivity of `bencsCsikvariConst r` for `r ≥ 3`. -/
theorem bencsCsikvariConst_pos {r : ℕ} (hr : 3 ≤ r) : 0 < bencsCsikvariConst r := by
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  rw [bencsCsikvariConst_def]
  exact div_pos (pow_pos (by linarith) _) (Real.rpow_pos_of_pos (r_sq_sub_two_r_sub_one_pos hr) _)

/-- Coincidence with `treeLimitA r (r + 1)` for `r ≥ 4`. -/
theorem treeLimitA_rplus_eq_bencsCsikvariConst {r : ℕ} (hr : 4 ≤ r) :
    treeLimitA r ((r : ℝ) + 1) = bencsCsikvariConst r := by
  rw [bencsCsikvariConst_def, treeLimitA_rplus hr]

/-- `1 < bencsCsikvariConst r` for all `r ≥ 3`. -/
theorem one_lt_bencsCsikvariConst {r : ℕ} (hr : 3 ≤ r) : 1 < bencsCsikvariConst r := by
  rcases eq_or_lt_of_le hr with rfl | hr4
  · rw [bencsCsikvariConst_three]
    have h1 : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  · have h4 : 4 ≤ r := hr4
    have hr4' : (4 : ℝ) ≤ r := by exact_mod_cast h4
    have hbase := r_sq_sub_two_r_sub_one_pos hr
    have hden_lt : ((r : ℝ) ^ 2 - 2 * (r : ℝ) - 1) ^ ((r : ℝ) / 2 - 1) <
        ((r : ℝ) - 1) ^ (r - 2) := by
      have hsq_lt : (r : ℝ) ^ 2 - 2 * (r : ℝ) - 1 < ((r : ℝ) - 1) ^ 2 := by ring_nf; linarith
      have hrpow_lt : ((r : ℝ) ^ 2 - 2 * (r : ℝ) - 1) ^ ((r : ℝ) / 2 - 1) <
          (((r : ℝ) - 1) ^ 2) ^ ((r : ℝ) / 2 - 1) :=
        Real.rpow_lt_rpow hbase.le hsq_lt (by linarith)
      have heq : (((r : ℝ) - 1) ^ 2) ^ ((r : ℝ) / 2 - 1) = ((r : ℝ) - 1) ^ (r - 2) := by
        rw [← Real.rpow_natCast ((r : ℝ) - 1) 2, ← Real.rpow_mul (by linarith),
          ← Real.rpow_natCast ((r : ℝ) - 1) (r - 2), Nat.cast_sub (by omega : 2 ≤ r),
          Nat.cast_ofNat]
        congr 1; ring
      exact heq ▸ hrpow_lt
    have hnum_gt : ((r : ℝ) - 1) ^ (r - 2) < ((r : ℝ) - 1) ^ (r - 1) := by
      rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
      exact lt_mul_of_one_lt_right (pow_pos (by linarith) _) (by linarith)
    rw [bencsCsikvariConst_def, one_lt_div (Real.rpow_pos_of_pos hbase _)]
    exact hden_lt.trans hnum_gt

private lemma one_sub_mul_exp_le_one {t : ℝ} (ht0 : 0 ≤ t) :
    (1 - t) * Real.exp (t + t ^ 2 / 2) ≤ 1 := by
  let g : ℝ → ℝ := fun s ↦ (1 - s) * Real.exp (s + s ^ 2 / 2)
  have hanti : AntitoneOn g (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) ?_ ?_ ?_
    · exact (continuous_const.sub continuous_id).continuousOn.mul
        ((continuous_id.add ((continuous_pow 2).div_const 2)).rexp.continuousOn)
    · intro s _
      have hd_inner : HasDerivAt (fun x : ℝ ↦ x + x ^ 2 / 2) (1 + (2 * s ^ 1) / 2) s :=
        (hasDerivAt_id' s).add ((hasDerivAt_pow 2 s).div_const 2)
      exact (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).mul hd_inner.exp)
        |>.differentiableAt.differentiableWithinAt
    · intro s _
      have hd : HasDerivAt g ((-(s ^ 2)) * Real.exp (s + s ^ 2 / 2)) s := by
        have hd_inner : HasDerivAt (fun x : ℝ ↦ x + x ^ 2 / 2) (1 + (2 * s ^ 1) / 2) s :=
          (hasDerivAt_id' s).add ((hasDerivAt_pow 2 s).div_const 2)
        have hd0 := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).mul hd_inner.exp
        convert hd0 using 1; dsimp; ring
      rw [hd.deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg s)) (Real.exp_pos _).le
  have hle := hanti (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  simpa [g] using hle

/-- Strict bound `bencsCsikvariConst r < r` for every `r ≥ 3`. -/
theorem bencsCsikvariConst_lt_self {r : ℕ} (hr : 3 ≤ r) :
    bencsCsikvariConst r < (r : ℝ) := by
  rcases eq_or_lt_of_le hr with rfl | hr4
  · rw [bencsCsikvariConst_three, Nat.cast_ofNat]
    have hsq : (2 * Real.sqrt 2) ^ 2 < (3 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  · have h4 : 4 ≤ r := hr4
    rcases eq_or_lt_of_le h4 with rfl | hr5
    · rw [bencsCsikvariConst_def]
      norm_num
    · have hr5' : (5 : ℝ) ≤ r := by exact_mod_cast hr5
      have hr0 : (0 : ℝ) < r := by linarith
      have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
      have hbase := r_sq_sub_two_r_sub_one_pos hr
      have hsq_eq : (bencsCsikvariConst r) ^ 2 =
          ((r : ℝ) - 1) ^ 2 *
            (1 + 2 / ((r : ℝ) ^ 2 - 2 * (r : ℝ) - 1)) ^ (r - 2) := by
        have hden_rpow : (((r : ℝ) ^ 2 - 2 * (r : ℝ) - 1) ^ ((r : ℝ) / 2 - 1)) ^ 2 =
            ((r : ℝ) ^ 2 - 2 * (r : ℝ) - 1) ^ (r - 2) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hbase.le,
            ← Real.rpow_natCast _ (r - 2), Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_ofNat]
          congr 1; ring
        have hnum_pow : (((r : ℝ) - 1) ^ (r - 1)) ^ 2 =
            ((r : ℝ) - 1) ^ 2 * (((r : ℝ) - 1) ^ 2) ^ (r - 2) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
        have hdiv : ((r : ℝ) - 1) ^ 2 / ((r : ℝ) ^ 2 - 2 * (r : ℝ) - 1) =
            1 + 2 / ((r : ℝ) ^ 2 - 2 * (r : ℝ) - 1) := by
          rw [one_add_div hbase.ne']; congr 1; ring
        rw [bencsCsikvariConst_def, div_pow, hden_rpow, hnum_pow, mul_div_assoc, ← div_pow, hdiv]
      have h1 : (1 + 2 / ((r : ℝ) ^ 2 - 2 * (r : ℝ) - 1)) ^ (r - 2) ≤
          Real.exp ((2 * ((r : ℝ) - 2)) / ((r : ℝ) ^ 2 - 2 * (r : ℝ) - 1)) := by
        have hadd : 1 + 2 / ((r : ℝ) ^ 2 - 2 * (r : ℝ) - 1) ≤
            Real.exp (2 / ((r : ℝ) ^ 2 - 2 * (r : ℝ) - 1)) := by
          linarith [Real.add_one_le_exp (2 / ((r : ℝ) ^ 2 - 2 * (r : ℝ) - 1))]
        have hpow := pow_le_pow_left₀ (by positivity) hadd (r - 2)
        rw [← Real.exp_nat_mul, Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_ofNat] at hpow
        convert hpow using 2; ring
      have h2 : (2 * ((r : ℝ) - 2)) / ((r : ℝ) ^ 2 - 2 * (r : ℝ) - 1) <
          (2 * (r : ℝ) + 1) / (r : ℝ) ^ 2 := by
        rw [div_lt_div_iff₀ hbase (pow_pos hr0 2)]
        have hpoly : (2 * (r : ℝ) + 1) * ((r : ℝ) ^ 2 - 2 * (r : ℝ) - 1) -
            2 * ((r : ℝ) - 2) * (r : ℝ) ^ 2 = ((r : ℝ) - 2) ^ 2 - 5 := by ring
        nlinarith [hpoly]
      have h3 : Real.exp ((2 * (r : ℝ) + 1) / (r : ℝ) ^ 2) ≤
          ((r : ℝ) / ((r : ℝ) - 1)) ^ 2 := by
        have hexp_bound := one_sub_mul_exp_le_one (t := 1 / (r : ℝ)) (by positivity)
        have h1sub : (1 - 1 / (r : ℝ)) = ((r : ℝ) - 1) / (r : ℝ) := by
          field_simp [hr0.ne']
        rw [h1sub] at hexp_bound
        have hle1 : Real.exp (1 / (r : ℝ) + (1 / (r : ℝ)) ^ 2 / 2) ≤
            (r : ℝ) / ((r : ℝ) - 1) := by
          rw [le_div_iff₀ hr1_pos]
          calc Real.exp (1 / (r : ℝ) + (1 / (r : ℝ)) ^ 2 / 2) * ((r : ℝ) - 1)
              = (((r : ℝ) - 1) / (r : ℝ) * Real.exp (1 / (r : ℝ) + (1 / (r : ℝ)) ^ 2 / 2)) *
                  (r : ℝ) := by field_simp [hr0.ne']
            _ ≤ 1 * (r : ℝ) := mul_le_mul_of_nonneg_right hexp_bound hr0.le
            _ = (r : ℝ) := one_mul _
        have hsq := pow_le_pow_left₀ (Real.exp_pos _).le hle1 2
        rw [← Real.exp_nat_mul] at hsq
        convert hsq using 2; field_simp [hr0.ne']; ring
      have hsq_lt : (bencsCsikvariConst r) ^ 2 < (r : ℝ) ^ 2 := by
        calc (bencsCsikvariConst r) ^ 2
            = ((r : ℝ) - 1) ^ 2 *
                (1 + 2 / ((r : ℝ) ^ 2 - 2 * (r : ℝ) - 1)) ^ (r - 2) := hsq_eq
          _ ≤ ((r : ℝ) - 1) ^ 2 *
                Real.exp ((2 * ((r : ℝ) - 2)) / ((r : ℝ) ^ 2 - 2 * (r : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ < ((r : ℝ) - 1) ^ 2 * Real.exp ((2 * (r : ℝ) + 1) / (r : ℝ) ^ 2) :=
              mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h2) (pow_pos hr1_pos 2)
          _ ≤ ((r : ℝ) - 1) ^ 2 * ((r : ℝ) / ((r : ℝ) - 1)) ^ 2 :=
              mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
          _ = (r : ℝ) ^ 2 := by field_simp [hr1_pos.ne']
      nlinarith [bencsCsikvariConst_pos hr, hr0]

/-- Quantitative parameter `q_r = 2 / (r - 1)^2` for `r ≥ 4`. -/
noncomputable def qReg (r : ℕ) : ℝ := 2 / ((r : ℝ) - 1) ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2610.05722».qReg`. -/
theorem qReg_def (r : ℕ) : qReg r = 2 / ((r : ℝ) - 1) ^ 2 := by rfl

/-- Quantitative cycle-correction coefficient `η_r = (1 - 2 q_r) / (1 - q_r)` for `r ≥ 4`. -/
noncomputable def etaReg (r : ℕ) : ℝ := (1 - 2 * qReg r) / (1 - qReg r)

/-- Definitional unfolding of `Papers.«arxiv-2610.05722».etaReg`. -/
theorem etaReg_def (r : ℕ) : etaReg r = (1 - 2 * qReg r) / (1 - qReg r) := by rfl

/-- Positivity `0 < q_r` for `4 ≤ r`. -/
theorem qReg_pos {r : ℕ} (hr : 4 ≤ r) : 0 < qReg r := by
  have hr4 : (4 : ℝ) ≤ r := by exact_mod_cast hr
  rw [qReg_def]
  exact div_pos two_pos (pow_pos (by linarith) 2)

/-- Upper bound `q_r ≤ 2 / 9` for `4 ≤ r`. -/
theorem qReg_le_two_ninths {r : ℕ} (hr : 4 ≤ r) : qReg r ≤ 2 / 9 := by
  have hr4 : (4 : ℝ) ≤ r := by exact_mod_cast hr
  rw [qReg_def, div_le_div_iff₀ (pow_pos (by linarith) 2) (by norm_num)]
  nlinarith

/-- Strict bound `q_r < 1 / 2` for `4 ≤ r`. -/
theorem qReg_lt_half {r : ℕ} (hr : 4 ≤ r) : qReg r < 1 / 2 :=
  lt_of_le_of_lt (qReg_le_two_ninths hr) (by norm_num)

/-- Positivity `0 < η_r` for `4 ≤ r`. -/
theorem etaReg_pos {r : ℕ} (hr : 4 ≤ r) : 0 < etaReg r := by
  have hq := qReg_lt_half hr
  rw [etaReg_def]
  exact div_pos (by linarith) (by linarith)

/-- Strict product bound `q_r * ρ_r < 1` for `4 ≤ r`. -/
theorem qReg_mul_rhoReg_lt_one {r : ℕ} (hr : 4 ≤ r) : qReg r * rhoReg r < 1 := by
  have hr4 : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hcubic : (r : ℝ) ^ 3 - 3 * (r : ℝ) ^ 2 - 3 * (r : ℝ) - 1 =
      ((r : ℝ) - 4) ^ 3 + 9 * ((r : ℝ) - 4) ^ 2 + 21 * ((r : ℝ) - 4) + 3 := by ring
  have hpos_diff : 0 < (r : ℝ) ^ 3 - 3 * (r : ℝ) ^ 2 - 3 * (r : ℝ) - 1 := by
    rw [hcubic]; positivity
  have hden_pos : 0 < ((r : ℝ) - 1) ^ 2 * ((r : ℝ) + 1) :=
    mul_pos (pow_pos (by linarith) 2) (by linarith)
  rw [qReg_def, rhoReg_eq, div_mul_div_comm, div_lt_one hden_pos]
  linarith

private lemma termwise_comparison {r : ℕ} (hr : 4 ≤ r) (b : ℕ) :
    (qReg r) ^ b / (1 - qReg r) - 2 * ((rhoReg r) ^ b)⁻¹ ≤
      -etaReg r * ((rhoReg r) ^ b)⁻¹ := by
  have hq_pos := qReg_pos hr
  have hq_lt1 : qReg r < 1 := lt_trans (qReg_lt_half hr) (by norm_num)
  have hrho_pos := rhoReg_pos (r := r)
  have hprod : qReg r ≤ (rhoReg r)⁻¹ := by
    rw [← one_div, le_div_iff₀ hrho_pos]
    exact (qReg_mul_rhoReg_lt_one hr).le
  have hpow : (qReg r) ^ b ≤ ((rhoReg r) ^ b)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ hq_pos.le hprod b
  have hdiv : (qReg r) ^ b / (1 - qReg r) ≤ (1 / (1 - qReg r)) * ((rhoReg r) ^ b)⁻¹ := by
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hpow (sub_pos.mpr hq_lt1).le
  have heta : (1 / (1 - qReg r)) * ((rhoReg r) ^ b)⁻¹ - 2 * ((rhoReg r) ^ b)⁻¹ =
      -etaReg r * ((rhoReg r) ^ b)⁻¹ := by
    rw [etaReg_def]; field_simp [(sub_pos.mpr hq_lt1).ne']; ring
  linarith

end Constants

section MainTheorems

/-- Quantitative cycle-correction upper bound: for every finite `r`-regular graph `G` (`4 ≤ r`) on
`n` vertices,
`F(G) ≤ bencsCsikvariConst r ^ n * exp (-etaReg r * ∑ C ∈ G.allSimpleCycles, (rhoReg r ^ |C|)⁻¹)`.
-/
theorem spanningForestCount_le_cycle_correction {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 4 ≤ r)
    (hreg : G.IsRegularOfDegree r) :
    (spanningForestCount G : ℝ) ≤
      bencsCsikvariConst r ^ Fintype.card V *
        Real.exp (-etaReg r * ∑ C ∈ G.allSimpleCycles, ((rhoReg r) ^ C.length)⁻¹) := by
  have hx0 : spectralDomainConst r < (r : ℝ) + 1 := spectralDomainConst_lt_add_one hr
  have hloss := log_spanningForestCount_le_log_modMatchingPoly_sub_sum_cycles G (by omega) hreg
  obtain ⟨_, h2, h3⟩ :=
    log_modMatchingPoly_sub_card_mul_log_treeLimitA_bounds G (by omega) hreg hx0
  have hexcess := h2.trans h3
  rw [cavityQ_rplus hr, treeLimitA_rplus_eq_bencsCsikvariConst hr, ← qReg_def r, one_div,
    inv_mul_eq_div] at hexcess
  have hcomb : Real.log (spanningForestCount G : ℝ) -
        (Fintype.card V : ℝ) * Real.log (bencsCsikvariConst r) ≤
      ∑ C ∈ G.allSimpleCycles, ((qReg r) ^ C.length / (1 - qReg r) -
        2 * ((rhoReg r) ^ C.length)⁻¹) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    linarith
  have hterm : ∑ C ∈ G.allSimpleCycles,
        ((qReg r) ^ C.length / (1 - qReg r) - 2 * ((rhoReg r) ^ C.length)⁻¹) ≤
      -etaReg r * ∑ C ∈ G.allSimpleCycles, ((rhoReg r) ^ C.length)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun C _ ↦ termwise_comparison hr C.length
  have hlog : Real.log (spanningForestCount G : ℝ) ≤
      (Fintype.card V : ℝ) * Real.log (bencsCsikvariConst r) +
        (-etaReg r * ∑ C ∈ G.allSimpleCycles, ((rhoReg r) ^ C.length)⁻¹) := by
    linarith
  have hF_pos : (0 : ℝ) < spanningForestCount G := by exact_mod_cast spanningForestCount_pos G
  have hB_pos := bencsCsikvariConst_pos (by omega : 3 ≤ r)
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hF_pos, Real.exp_add, Real.exp_nat_mul, Real.exp_log hB_pos] at hexp
  exact hexp

private lemma exists_simpleCycle_of_not_isAcyclic {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : ¬G.IsAcyclic) : G.allSimpleCycles.Nonempty := by
  classical
  rw [isAcyclic_iff_forall_not_isCycle] at h; push Not at h
  obtain ⟨u, c, hc⟩ := h
  exact ⟨SimpleCycle.ofWalk c hc, mem_allSimpleCycles G _⟩

/-- Strict upper bound on the spanning-forest growth rate: every nonempty finite `r`-regular
graph `G` with `r ≥ 3` satisfies
`F(G) ^ (1 / n) < (r - 1)^(r - 1) / (r^2 - 2r - 1)^(r/2 - 1)`. -/
theorem spanningForestCount_rpow_inv_card_lt {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 3 ≤ r)
    (hreg : G.IsRegularOfDegree r) :
    (spanningForestCount G : ℝ) ^ (1 / (Fintype.card V : ℝ)) < bencsCsikvariConst r := by
  have hn_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hlt_pow : (spanningForestCount G : ℝ) < bencsCsikvariConst r ^ Fintype.card V := by
    rcases eq_or_lt_of_le hr with rfl | hr4
    · have hF_lt : (spanningForestCount G : ℝ) < (2 : ℝ) ^ G.edgeFinset.card := by
        exact_mod_cast
          spanningForestCount_lt_two_pow_card_edges_of_isRegularOfDegree G (by omega) hreg
      have hhand : 2 * G.edgeFinset.card = 3 * Fintype.card V := by
        have hs := G.sum_degrees_eq_twice_card_edges
        simp_rw [hreg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
        omega
      have hpow_eq : (2 : ℝ) ^ G.edgeFinset.card =
          bencsCsikvariConst 3 ^ Fintype.card V := by
        rw [bencsCsikvariConst_three, mul_pow,
          show Real.sqrt 2 ^ Fintype.card V = (2 : ℝ) ^ ((Fintype.card V : ℝ) / 2) by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ (Fintype.card V),
              ← Real.rpow_mul (by norm_num)]; congr 1; ring,
          ← Real.rpow_natCast (2 : ℝ) (Fintype.card V),
          ← Real.rpow_natCast (2 : ℝ) G.edgeFinset.card, ← Real.rpow_add (by norm_num)]
        congr 1; have hhand' : 2 * (G.edgeFinset.card : ℝ) = 3 * (Fintype.card V : ℝ) := by
          exact_mod_cast hhand
        linarith
      exact hpow_eq ▸ hF_lt
    · have hcor := spanningForestCount_le_cycle_correction G hr4 hreg
      have hnot_acyc : ¬G.IsAcyclic := fun ha ↦ by
        have hle := ha.degree_le_one_of_isRegularOfDegree hreg; omega
      obtain ⟨C₀, hC₀⟩ := exists_simpleCycle_of_not_isAcyclic G hnot_acyc
      have hsum_pos : 0 < ∑ C ∈ G.allSimpleCycles, ((rhoReg r) ^ C.length)⁻¹ :=
        Finset.sum_pos (fun C _ ↦ inv_pos.mpr (pow_pos (rhoReg_pos (r := r)) _)) ⟨C₀, hC₀⟩
      have hexp_lt :
          Real.exp (-etaReg r * ∑ C ∈ G.allSimpleCycles, ((rhoReg r) ^ C.length)⁻¹) < 1 :=
        Real.exp_lt_one_iff.mpr
          (mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr (etaReg_pos hr4)) hsum_pos)
      have hB_pow_pos : 0 < bencsCsikvariConst r ^ Fintype.card V :=
        pow_pos (bencsCsikvariConst_pos hr) _
      calc (spanningForestCount G : ℝ)
          ≤ bencsCsikvariConst r ^ Fintype.card V *
              Real.exp (-etaReg r * ∑ C ∈ G.allSimpleCycles, ((rhoReg r) ^ C.length)⁻¹) := hcor
        _ < bencsCsikvariConst r ^ Fintype.card V * 1 := mul_lt_mul_of_pos_left hexp_lt hB_pow_pos
        _ = bencsCsikvariConst r ^ Fintype.card V := mul_one _
  have hrpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) hlt_pow (one_div_pos.mpr hn_pos)
  rwa [← Real.rpow_natCast (bencsCsikvariConst r) (Fintype.card V),
    ← Real.rpow_mul (bencsCsikvariConst_pos hr).le,
    mul_one_div_cancel hn_pos.ne', Real.rpow_one] at hrpow

/-- Sharp upper bound on the spanning-forest growth rate of regular graphs: for every
`r`-regular graph `G` on `n` vertices with `r ≥ 3`,
`F(G) ^ (1 / n) ≤ (r - 1)^(r - 1) / (r^2 - 2r - 1)^(r/2 - 1)`. -/
theorem spanningForestCount_rpow_inv_card_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 3 ≤ r) (hreg : G.IsRegularOfDegree r) :
    (spanningForestCount G : ℝ) ^ (1 / (Fintype.card V : ℝ)) ≤ bencsCsikvariConst r := by
  by_cases hV : Nonempty V
  · exact (spanningForestCount_rpow_inv_card_lt G hr hreg).le
  · have hE : IsEmpty V := not_nonempty_iff.mp hV
    have hcard0 : Fintype.card V = 0 := @Fintype.card_eq_zero V _ hE
    rw [hcard0, Nat.cast_zero, div_zero, Real.rpow_zero]
    exact (one_lt_bencsCsikvariConst hr).le

/-- Division-free power form of the sharp spanning-forest bound: every `r`-regular simple graph `G`
on `n` vertices with `r ≥ 3` satisfies `F(G) ≤ bencsCsikvariConst r ^ n`. -/
theorem spanningForestCount_le_bencsCsikvariConst_pow {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 3 ≤ r) (hreg : G.IsRegularOfDegree r) :
    (spanningForestCount G : ℝ) ≤ bencsCsikvariConst r ^ Fintype.card V := by
  by_cases hV : Nonempty V
  · have hlt := spanningForestCount_rpow_inv_card_lt G hr hreg
    have hn_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlt hn_pos
    rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hn_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at hpow
    exact hpow.le
  · have hE : IsEmpty V := not_nonempty_iff.mp hV
    have hcard0 : Fintype.card V = 0 := @Fintype.card_eq_zero V _ hE
    have h1 : spanningForestCount G ≤ 2 ^ G.edgeFinset.card :=
      spanningForestCount_le_two_pow_card_edges G
    have h0 : G.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem fun e _ ↦ by
      induction e using Sym2.ind with | _ a _ => exact hE.false a
    rw [h0, Finset.card_empty, pow_zero] at h1
    rw [hcard0, pow_zero]
    exact_mod_cast h1

/-- Degree-power upper bound on spanning forests: every `r`-regular simple graph `G` on `n`
vertices with `r ≥ 2` satisfies `F(G) ≤ r ^ n`. -/
theorem spanningForestCount_le_deg_pow {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) (hreg : G.IsRegularOfDegree r) :
    spanningForestCount G ≤ r ^ Fintype.card V := by
  rcases eq_or_lt_of_le hr with rfl | hr3
  · have hhand := G.sum_degrees_eq_twice_card_edges
    simp_rw [hreg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hhand
    have hedge : G.edgeFinset.card = Fintype.card V := by omega
    exact hedge ▸ spanningForestCount_le_two_pow_card_edges G
  · have hle := spanningForestCount_le_bencsCsikvariConst_pow G hr3 hreg
    have hB_le : bencsCsikvariConst r ^ Fintype.card V ≤ (r : ℝ) ^ Fintype.card V :=
      pow_le_pow_left₀ (bencsCsikvariConst_pos hr3).le (bencsCsikvariConst_lt_self hr3).le _
    exact_mod_cast hle.trans hB_le

/-- Diverging-girth regular graph sequence: for every `r ≥ 3`, there exists a sequence of nonempty
finite `r`-regular simple graphs `(G_k)_{k ≥ 1}` whose girth and extended girth tend to
infinity. -/
theorem exists_regular_girth_tendsto_atTop {r : ℕ} (hr : 3 ≤ r) :
    ∃ (n : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (n k))) (_ : ∀ k, DecidableRel (G k).Adj),
      (∀ k, 0 < n k) ∧
      (∀ k, (G k).IsRegularOfDegree r) ∧
      (∀ k, k + 3 ≤ (G k).girth) ∧
      (∀ k, ((k + 3 : ℕ) : ℕ∞) ≤ (G k).egirth) ∧
      Filter.Tendsto (fun k ↦ (G k).girth) Filter.atTop Filter.atTop := by
  have hex : ∀ k : ℕ, ∃ m : ℕ, 0 < m ∧
      ∃ (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
        H.IsRegularOfDegree r ∧ ((k + 3 : ℕ) : ℕ∞) ≤ H.egirth := fun k ↦ by
    obtain ⟨m, hm_pos, _, H, hdec, hreg, hgirth⟩ :=
      exists_erdos_sachs (by omega : 2 ≤ r) (by omega : 3 ≤ k + 3)
    exact ⟨m, hm_pos, H, hdec, hreg, hgirth⟩
  have hgirth_ge : ∀ k : ℕ, k + 3 ≤ (hex k).choose_spec.2.choose.girth := fun k ↦ by
    have hm_pos := (hex k).choose_spec.1
    let H := (hex k).choose_spec.2.choose
    let _ : DecidableRel H.Adj := (hex k).choose_spec.2.choose_spec.choose
    have hreg : H.IsRegularOfDegree r := (hex k).choose_spec.2.choose_spec.choose_spec.1
    have hg : ((k + 3 : ℕ) : ℕ∞) ≤ H.egirth := (hex k).choose_spec.2.choose_spec.choose_spec.2
    have _ : Nonempty (Fin (hex k).choose) := ⟨⟨0, hm_pos⟩⟩
    have hnot_acyc : ¬H.IsAcyclic := fun ha ↦ by
      have hle := ha.degree_le_one_of_isRegularOfDegree hreg; omega
    have hfin : H.egirth ≠ ⊤ := egirth_eq_top.not.mpr hnot_acyc
    exact ENat.natCast_le_natCast.mp ((ENat.natCast_toNat hfin).symm ▸ hg)
  refine ⟨fun k ↦ (hex k).choose, fun k ↦ (hex k).choose_spec.2.choose,
    fun k ↦ (hex k).choose_spec.2.choose_spec.choose,
    fun k ↦ (hex k).choose_spec.1,
    fun k ↦ (hex k).choose_spec.2.choose_spec.choose_spec.1,
    hgirth_ge,
    fun k ↦ (hex k).choose_spec.2.choose_spec.choose_spec.2, ?_⟩
  rw [Filter.tendsto_atTop_atTop]
  intro b
  exact ⟨b, fun k hk ↦ le_trans (by omega : b ≤ k + 3) (hgirth_ge k)⟩

end MainTheorems

/-! ### Non-Vacuity and Intended-Domain Concrete Witnesses -/

section Witnesses

private def bipartiteThreeThree : SimpleGraph (Fin 6) where
  Adj i j := (i.1 < 3 ∧ 3 ≤ j.1) ∨ (j.1 < 3 ∧ 3 ≤ i.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

private instance instDecidableRelBipartiteThreeThree : DecidableRel bipartiteThreeThree.Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i.1 < 3 ∧ 3 ≤ j.1) ∨ (j.1 < 3 ∧ 3 ≤ i.1)))

private def octahedronGraph : SimpleGraph (Fin 6) where
  Adj i j := i.1 / 2 ≠ j.1 / 2
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private instance instDecidableRelOctahedronGraph : DecidableRel octahedronGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i.1 / 2 ≠ j.1 / 2))

/-- Concrete `r = 3` witness on `K_4 = (⊤ : SimpleGraph (Fin 4))`: checks both the strict growth
bound and the degree-power bound. -/
theorem witness_mainTheorem_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 ∧
      (spanningForestCount (⊤ : SimpleGraph (Fin 4)) : ℝ) ^ (1 / (Fintype.card (Fin 4) : ℝ)) <
        bencsCsikvariConst 3 ∧
      spanningForestCount (⊤ : SimpleGraph (Fin 4)) ≤ 3 ^ Fintype.card (Fin 4) := by
  have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]; fin_cases v <;> decide
  exact ⟨hreg, spanningForestCount_rpow_inv_card_lt _ (le_refl 3) hreg,
    spanningForestCount_le_deg_pow _ (by omega) hreg⟩

/-- Concrete `r = 4` witness on `K_5 = (⊤ : SimpleGraph (Fin 5))`: verifies joint satisfiability
of the cycle-correction bound, the sharp growth bound, and the degree-power bound on a
`4`-regular graph. -/
theorem witness_mainTheorem_top_fin_five :
    (⊤ : SimpleGraph (Fin 5)).IsRegularOfDegree 4 ∧
      (spanningForestCount (⊤ : SimpleGraph (Fin 5)) : ℝ) ≤
        bencsCsikvariConst 4 ^ Fintype.card (Fin 5) *
          Real.exp (-etaReg 4 * ∑ C ∈ (⊤ : SimpleGraph (Fin 5)).allSimpleCycles,
            ((rhoReg 4) ^ C.length)⁻¹) ∧
      (spanningForestCount (⊤ : SimpleGraph (Fin 5)) : ℝ) ^ (1 / (Fintype.card (Fin 5) : ℝ)) <
        bencsCsikvariConst 4 ∧
      spanningForestCount (⊤ : SimpleGraph (Fin 5)) ≤ 4 ^ Fintype.card (Fin 5) := by
  have hreg : (⊤ : SimpleGraph (Fin 5)).IsRegularOfDegree 4 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]; fin_cases v <;> decide
  exact ⟨hreg, spanningForestCount_le_cycle_correction _ (le_refl 4) hreg,
    spanningForestCount_rpow_inv_card_lt _ (by omega) hreg,
    spanningForestCount_le_deg_pow _ (by omega) hreg⟩

/-- Concrete non-complete `r = 3` witness on the bipartite graph `K_{3,3}` (`Fin 6`, girth `4`):
verifies `K_{3,3} ≠ ⊤`, `K_{3,3} ≠ ⊥`, `3`-regularity, the strict sharp growth bound, and the
degree-power bound. -/
theorem witness_mainTheorem_bipartite_three_three :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj),
      G ≠ ⊤ ∧ G ≠ ⊥ ∧ G.IsRegularOfDegree 3 ∧
      (spanningForestCount G : ℝ) ^ (1 / (Fintype.card (Fin 6) : ℝ)) < bencsCsikvariConst 3 ∧
      spanningForestCount G ≤ 3 ^ Fintype.card (Fin 6) := by
  have hreg : bipartiteThreeThree.IsRegularOfDegree 3 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]; fin_cases v <;> decide
  have hntop : bipartiteThreeThree ≠ ⊤ := fun h ↦ by
    have hadj : bipartiteThreeThree.Adj 0 1 := by rw [h]; decide
    exact absurd hadj (by decide)
  have hnbot : bipartiteThreeThree ≠ ⊥ := fun h ↦ by
    have hadj : (⊥ : SimpleGraph (Fin 6)).Adj 0 3 := by rw [← h]; decide
    exact absurd hadj (by decide)
  exact ⟨bipartiteThreeThree, instDecidableRelBipartiteThreeThree, hntop, hnbot, hreg,
    spanningForestCount_rpow_inv_card_lt _ (le_refl 3) hreg,
    spanningForestCount_le_deg_pow _ (by omega) hreg⟩

/-- Concrete non-complete `r = 4` witness on the octahedron graph `K_{2,2,2}` (`Fin 6`): verifies
`G ≠ ⊤`, `G ≠ ⊥`, `4`-regularity, the quantitative cycle-correction bound, the strict sharp growth
bound, and the degree-power bound simultaneously. -/
theorem witness_mainTheorem_octahedron :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj),
      G ≠ ⊤ ∧ G ≠ ⊥ ∧ G.IsRegularOfDegree 4 ∧
      (spanningForestCount G : ℝ) ≤
        bencsCsikvariConst 4 ^ Fintype.card (Fin 6) *
          Real.exp (-etaReg 4 * ∑ C ∈ G.allSimpleCycles, ((rhoReg 4) ^ C.length)⁻¹) ∧
      (spanningForestCount G : ℝ) ^ (1 / (Fintype.card (Fin 6) : ℝ)) < bencsCsikvariConst 4 ∧
      spanningForestCount G ≤ 4 ^ Fintype.card (Fin 6) := by
  have hreg : octahedronGraph.IsRegularOfDegree 4 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]; fin_cases v <;> decide
  have hntop : octahedronGraph ≠ ⊤ := fun h ↦ by
    have hadj : octahedronGraph.Adj 0 1 := by rw [h]; decide
    exact absurd hadj (by decide)
  have hnbot : octahedronGraph ≠ ⊥ := fun h ↦ by
    have hadj : (⊥ : SimpleGraph (Fin 6)).Adj 0 2 := by rw [← h]; decide
    exact absurd hadj (by decide)
  exact ⟨octahedronGraph, instDecidableRelOctahedronGraph, hntop, hnbot, hreg,
    spanningForestCount_le_cycle_correction _ (le_refl 4) hreg,
    spanningForestCount_rpow_inv_card_lt _ (by omega) hreg,
    spanningForestCount_le_deg_pow _ (by omega) hreg⟩

/-- Concrete `r = 2` witness on `C_4 = cycleGraph 4`: verifies `F(C_4) ≤ 2^4`. -/
theorem witness_cycleGraph_four :
    (cycleGraph 4).IsRegularOfDegree 2 ∧
      spanningForestCount (cycleGraph 4) ≤ 2 ^ Fintype.card (Fin 4) := by
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]; fin_cases v <;> decide
  exact ⟨hreg, spanningForestCount_le_deg_pow _ (le_refl 2) hreg⟩

end Witnesses

end Papers.arxiv_2610_05722

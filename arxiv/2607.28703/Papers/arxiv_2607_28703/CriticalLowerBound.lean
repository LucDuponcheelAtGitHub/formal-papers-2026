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
public import Papers.arxiv_2607_28703.PrefixWidth
public import Papers.arxiv_2607_28703.WidthObstruction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat

/-!
# Critical Exponent and Factorization Lower Bounds

This module specializes the finite-dimensional width obstruction to the critical exponent $p = 2/3$
for the prefix-sum matrix $T_n$ and transfers the resulting $\Omega(n \log(n + 1))$ lower bound
to both pure-DP factorization costs $\cfrob(T_n)$ and $\ctwo(T_n)$, as well as to factorizations
with countably infinite inner dimension, all under standard Lean axioms.

## Main declarations

- `one_le_finiteNuclearPower_prefixMatrix`: unit-entry lower bound $1 \le \nucpow_p(T_n)$ for
  all $n \ge 1$ and $0 < p \le 1$.
- `criticalNuclearConstant`, `criticalNuclearConstant_def`, `criticalNuclearConstant_pos`,
  `criticalNuclearConstant_lt_one_div_144`: the explicit critical constant
  $c_{\mathrm{N}} = (1 - 2^{-1/3}) / 144$.
- `nuclearPower_two_thirds_prefixMatrix_ge`: critical nuclear lower bound
  $c_{\mathrm{N}} n \log(n + 1) \le \nucpow_{2/3}(T_n)$ for all $n \ge 1$.
- `frobCost_mul_normOneToOne_ge_of_mul_eq`, `cfrob_prefixMatrix_ge`, `ctwo_prefixMatrix_ge`:
  arbitrary-real factorization lower bounds
  $c_{\mathrm{N}}^{3/2} (\log(n + 1))^{3/2} \le \cfrob(T_n) \le \ctwo(T_n)$ for all $n \ge 1$.
- `countable_factorization_lower_bound`: extension of the factorization lower bound to countably
  infinite inner dimension via Grothendieck $p$-nuclear equivalence.
- Non-vacuity witnesses instantiating the lower bounds on $T_2$.

## Source correspondence

- `Paper.tex`:
  - Appendix `C`, Eqs. `(C.5)`--`(C.6)` (`\label{eq:unit-entry}`, `\label{eq:unit-subadditivity}`):
    `one_le_finiteNuclearPower_prefixMatrix`.
  - Appendix `C`, Theorem `C.1` (`\label{thm:critical}`, Eqs. `\label{eq:c-nuclear}`,
    `\label{eq:critical-lower}`): `criticalNuclearConstant`,
    `nuclearPower_two_thirds_prefixMatrix_ge`.
  - Appendix `C`, Theorem `C.2` (`\label{thm:factor-lower}`, Eqs. `\label{eq:factor-lower}`,
    `\label{eq:both-lower}`): `frobCost_mul_normOneToOne_ge_of_mul_eq`, `cfrob_prefixMatrix_ge`,
    `ctwo_prefixMatrix_ge`.
  - Appendix `C`, Remark `C.4` (`\label{rem:countable-inner}`):
    `countable_factorization_lower_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2607_28703

open Finset Filter Topology
open scoped Matrix NNReal ENNReal

noncomputable section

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

private def dualFromVec {n : ℕ} (v : Fin n → ℝ) :
    StrongDual ℝ (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ∑ j : Fin n, v j * x.ofLp j
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Finset.mul_sum, RingHom.id_apply, smul_eq_mul, PiLp.smul_apply]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }

private lemma opNorm_dualFromVec_le {n : ℕ} (v : Fin n → ℝ) :
    ‖dualFromVec v‖ ≤ vecL1Norm v := by
  refine ContinuousLinearMap.opNorm_le_bound _ (vecL1Norm_nonneg v) fun x ↦ ?_
  change |∑ j : Fin n, v j * x.ofLp j| ≤ vecL1Norm v * ‖x‖
  calc |∑ j : Fin n, v j * x.ofLp j|
      ≤ ∑ j : Fin n, |v j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |v j| * |x.ofLp j| :=
        Finset.sum_congr rfl fun j _ ↦ abs_mul (v j) (x.ofLp j)
    _ ≤ ∑ j : Fin n, |v j| * ‖x‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j) (abs_nonneg (v j))
    _ = vecL1Norm v * ‖x‖ := by rw [← Finset.sum_mul, vecL1Norm_def]

/-! ### 1. Unit-Entry Lower Bound and Critical Constant -/

section CriticalNuclear

/-- Unit-entry lower bound on `finiteNuclearPower (prefixMatrix n) p`: for every `n ≥ 1` and
`0 < p ≤ 1`, `1 ≤ finiteNuclearPower (prefixMatrix n) p`. -/
theorem one_le_finiteNuclearPower_prefixMatrix {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) : 1 ≤ finiteNuclearPower (prefixMatrix n) p := by
  rw [le_finiteNuclearPower_iff]
  intro r u v hA
  let i₀ : Fin n := ⟨0, hn⟩
  let lam : Fin r → ℝ := fun q ↦ ‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q)
  have hlam_nonneg : ∀ q, 0 ≤ lam q := fun q ↦
    mul_nonneg (norm_nonneg _) (vecL1Norm_nonneg (v q))
  have h1 : (1 : ℝ) ≤ ∑ q : Fin r, lam q := by
    have h00 : prefixMatrix n i₀ i₀ = 1 := prefixMatrix_apply_of_le (le_refl i₀)
    have hsum_eq : ∑ q : Fin r, u q i₀ * v q i₀ = 1 := by
      have h := congrFun (congrFun hA.symm i₀) i₀
      simpa [h00, Matrix.sum_apply, Matrix.vecMulVec_apply] using h
    calc (1 : ℝ)
        = |∑ q : Fin r, u q i₀ * v q i₀| := by rw [hsum_eq, abs_one]
      _ ≤ ∑ q : Fin r, |u q i₀ * v q i₀| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ q : Fin r, |u q i₀| * |v q i₀| :=
          Finset.sum_congr rfl fun q _ ↦ abs_mul (u q i₀) (v q i₀)
      _ ≤ ∑ q : Fin r, lam q := by
          refine Finset.sum_le_sum fun q _ ↦ mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
          · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (u q)) i₀
          · rw [vecL1Norm_def]
            exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (v q j)) (Finset.mem_univ i₀)
  calc (1 : ℝ)
      = (1 : ℝ) ^ p := (Real.one_rpow p).symm
    _ ≤ (∑ q : Fin r, lam q) ^ p := Real.rpow_le_rpow zero_le_one h1 hp0.le
    _ ≤ ∑ q : Fin r, (lam q) ^ p :=
        rpow_sum_le_sum_rpow_of_pos Finset.univ (fun q _ ↦ hlam_nonneg q) hp0 hp1

/-- The explicit critical nuclear constant
$c_{\mathrm{N}} = (1 - 2^{-1/3}) / 144$. -/
def criticalNuclearConstant : ℝ := (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))) / 144

/-- Definitional expansion of `criticalNuclearConstant`. -/
theorem criticalNuclearConstant_def :
    criticalNuclearConstant = (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))) / 144 := rfl

/-- Positivity of `criticalNuclearConstant`. -/
theorem criticalNuclearConstant_pos : 0 < criticalNuclearConstant := by
  rw [criticalNuclearConstant_def]
  have hlt : (2 : ℝ) ^ (-(1 / 3 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  linarith

/-- Strict upper bound `criticalNuclearConstant < 1 / 144`. -/
theorem criticalNuclearConstant_lt_one_div_144 : criticalNuclearConstant < 1 / 144 := by
  rw [criticalNuclearConstant_def]
  have hpos : 0 < (2 : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

private lemma criticalNuclearConstant_eq_inv_hardy :
    (1 / hardyConstant ((2 : ℝ) / 3)) * (1 / 48) = criticalNuclearConstant := by
  rw [hardyConstant_def, criticalNuclearConstant_def, one_div_div]
  have hexp : -(1 - (2 : ℝ) / 3) = -(1 / 3 : ℝ) := by norm_num
  rw [hexp]
  ring

private lemma sixteen_sqrt_two_rpow_two_thirds :
    (16 * Real.sqrt 2 : ℝ) ^ ((2 : ℝ) / 3) = 8 := by
  have hbase : 0 ≤ (16 * Real.sqrt 2 : ℝ) := by positivity
  have hsq : (16 * Real.sqrt 2 : ℝ) ^ (2 : ℝ) = (8 : ℝ) ^ (3 : ℝ) := by
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [show (2 : ℝ) / 3 = 2 * ((1 : ℝ) / 3) by norm_num, Real.rpow_mul hbase, hsq,
    ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma log_natCast_add_one_le_sum_Ico (m : ℕ) :
    Real.log ((m : ℝ) + 1) ≤ ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
    have hdiv_pos : 0 < (((m + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1) := div_pos hm2 hm1
    have hlog_step : Real.log (((m + 1 : ℕ) : ℝ) + 1) - Real.log ((m : ℝ) + 1) ≤
        (((m + 1 : ℕ) : ℝ))⁻¹ := by
      rw [← Real.log_div hm2.ne' hm1.ne']
      refine (Real.log_le_sub_one_of_pos hdiv_pos).trans_eq ?_
      push_cast
      field_simp [hm1.ne']
      ring
    linarith

private lemma one_sixth_log_add_one_le_log_div {n : ℕ} (hn : 32 ≤ n) :
    (1 / 6 : ℝ) * Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) / 16) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpow : (n : ℝ) + 1 ≤ ((n : ℝ) / 16) ^ 6 := by
    set y : ℝ := (n : ℝ) - 32
    have hy : 0 ≤ y := sub_nonneg.mpr (by exact_mod_cast hn)
    have hid : ((n : ℝ) / 16) ^ 6 - ((n : ℝ) + 1) =
        31 + 11 * y + 240 * (y / 16) ^ 2 + 160 * (y / 16) ^ 3 +
          60 * (y / 16) ^ 4 + 12 * (y / 16) ^ 5 + (y / 16) ^ 6 := by
      dsimp [y]; ring
    have hnonneg : 0 ≤ 31 + 11 * y + 240 * (y / 16) ^ 2 + 160 * (y / 16) ^ 3 +
        60 * (y / 16) ^ 4 + 12 * (y / 16) ^ 5 + (y / 16) ^ 6 := by positivity
    linarith
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

/-- **Critical nuclear lower bound**: for every `n ≥ 1`,
`criticalNuclearConstant * n * Real.log (n + 1) ≤ finiteNuclearPower (prefixMatrix n) (2 / 3)`. -/
theorem nuclearPower_two_thirds_prefixMatrix_ge {n : ℕ} (hn : 1 ≤ n) :
    criticalNuclearConstant * (n : ℝ) * Real.log ((n : ℝ) + 1) ≤
      finiteNuclearPower (prefixMatrix n) ((2 : ℝ) / 3) := by
  rcases le_or_gt 32 n with hn32 | hn32
  · have hp0 : (0 : ℝ) < (2 : ℝ) / 3 := by norm_num
    have hp1 : (2 : ℝ) / 3 < 1 := by norm_num
    have hwidth := sum_rpow_neg_mul_aggregateColumnWidth_le_nuclearPower (prefixMatrix n) hp0 hp1
    rw [rank_prefixMatrix n] at hwidth
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hCpos : 0 < hardyConstant ((2 : ℝ) / 3) := hardyConstant_pos hp0 hp1
    have hsub : Finset.Ico 1 (n / 16 + 1) ⊆ Finset.Ico 1 n :=
      Finset.Ico_subset_Ico_right (by omega)
    have hsum_sub :
        ∑ k ∈ Finset.Ico 1 (n / 16 + 1),
            (k : ℝ) ^ (-((2 : ℝ) / 3)) * (aggregateColumnWidth (prefixMatrix n) k) ^ ((2 : ℝ) / 3) ≤
          ∑ k ∈ Finset.Ico 1 n,
            (k : ℝ) ^ (-((2 : ℝ) / 3)) *
              (aggregateColumnWidth (prefixMatrix n) k) ^ ((2 : ℝ) / 3) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)
          (Real.rpow_nonneg (aggregateColumnWidth_nonneg _ _) _)
    have hterm_ge : ∀ k ∈ Finset.Ico 1 (n / 16 + 1),
        (1 / 8 : ℝ) * (n : ℝ) * (k : ℝ)⁻¹ ≤
          (k : ℝ) ^ (-((2 : ℝ) / 3)) *
            (aggregateColumnWidth (prefixMatrix n) k) ^ ((2 : ℝ) / 3) := by
      intro k hk
      obtain ⟨hk1, hkn⟩ := Finset.mem_Ico.mp hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hw := aggregateColumnWidth_prefixMatrix_ge (by omega : 16 ≤ n) hk1
        (by omega : 16 * k ≤ n)
      have hrpow := Real.rpow_le_rpow (by positivity) hw hp0.le
      have hcalc :
          (k : ℝ) ^ (-((2 : ℝ) / 3)) *
            ((1 / (16 * Real.sqrt 2)) *
              ((n : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt k)) ^ ((2 : ℝ) / 3) =
          (1 / 8 : ℝ) * (n : ℝ) * (k : ℝ)⁻¹ := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.div_rpow (by positivity) (by positivity),
          Real.div_rpow (by positivity) (by positivity),
          Real.one_rpow, sixteen_sqrt_two_rpow_two_thirds,
          ← Real.rpow_mul hn_pos.le, show ((3 : ℝ) / 2) * ((2 : ℝ) / 3) = 1 by norm_num,
          Real.rpow_one, Real.sqrt_eq_rpow, ← Real.rpow_mul hk_pos.le,
          show ((1 : ℝ) / 2) * ((2 : ℝ) / 3) = (1 : ℝ) / 3 by norm_num]
        rw [show (1 / 8 : ℝ) * ((n : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 3)) =
            (1 / 8 : ℝ) * (n : ℝ) * ((k : ℝ) ^ ((1 : ℝ) / 3))⁻¹ by ring,
          ← Real.rpow_neg hk_pos.le]
        calc (k : ℝ) ^ (-((2 : ℝ) / 3)) *
              ((1 / 8 : ℝ) * (n : ℝ) * (k : ℝ) ^ (-((1 : ℝ) / 3)))
            = (1 / 8 : ℝ) * (n : ℝ) *
                ((k : ℝ) ^ (-((2 : ℝ) / 3)) * (k : ℝ) ^ (-((1 : ℝ) / 3))) := by ring
          _ = (1 / 8 : ℝ) * (n : ℝ) * (k : ℝ) ^ (-((2 : ℝ) / 3) + -((1 : ℝ) / 3)) := by
              rw [← Real.rpow_add hk_pos]
          _ = (1 / 8 : ℝ) * (n : ℝ) * (k : ℝ)⁻¹ := by
              rw [show -((2 : ℝ) / 3) + -((1 : ℝ) / 3) = -1 by norm_num, Real.rpow_neg_one]
      rw [← hcalc]
      exact mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    have hharm : (1 / 6 : ℝ) * Real.log ((n : ℝ) + 1) ≤
        ∑ k ∈ Finset.Ico 1 (n / 16 + 1), (k : ℝ)⁻¹ := by
      have hdiv_lt : n < (n / 16 + 1) * 16 := by omega
      have hdiv_le : (n : ℝ) / 16 ≤ ((n / 16 : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
        exact_mod_cast hdiv_lt.le
      exact (one_sixth_log_add_one_le_log_div hn32).trans
        ((Real.log_le_log (by positivity) hdiv_le).trans (log_natCast_add_one_le_sum_Ico (n / 16)))
    have hsum_ge : (1 / 48 : ℝ) * (n : ℝ) * Real.log ((n : ℝ) + 1) ≤
        ∑ k ∈ Finset.Ico 1 (n / 16 + 1),
          (k : ℝ) ^ (-((2 : ℝ) / 3)) *
            (aggregateColumnWidth (prefixMatrix n) k) ^ ((2 : ℝ) / 3) := by
      calc (1 / 48 : ℝ) * (n : ℝ) * Real.log ((n : ℝ) + 1)
          = (1 / 8 : ℝ) * (n : ℝ) * ((1 / 6 : ℝ) * Real.log ((n : ℝ) + 1)) := by ring
        _ ≤ (1 / 8 : ℝ) * (n : ℝ) * ∑ k ∈ Finset.Ico 1 (n / 16 + 1), (k : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left hharm (by positivity)
        _ = ∑ k ∈ Finset.Ico 1 (n / 16 + 1), (1 / 8 : ℝ) * (n : ℝ) * (k : ℝ)⁻¹ := by
            rw [Finset.mul_sum]
        _ ≤ ∑ k ∈ Finset.Ico 1 (n / 16 + 1),
              (k : ℝ) ^ (-((2 : ℝ) / 3)) *
                (aggregateColumnWidth (prefixMatrix n) k) ^ ((2 : ℝ) / 3) :=
            Finset.sum_le_sum hterm_ge
    calc criticalNuclearConstant * (n : ℝ) * Real.log ((n : ℝ) + 1)
        = (1 / hardyConstant ((2 : ℝ) / 3)) *
            ((1 / 48 : ℝ) * (n : ℝ) * Real.log ((n : ℝ) + 1)) := by
          rw [← criticalNuclearConstant_eq_inv_hardy]; ring
      _ ≤ (1 / hardyConstant ((2 : ℝ) / 3)) *
            ∑ k ∈ Finset.Ico 1 n,
              (k : ℝ) ^ (-((2 : ℝ) / 3)) *
                (aggregateColumnWidth (prefixMatrix n) k) ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left (hsum_ge.trans hsum_sub) (one_div_nonneg.mpr hCpos.le)
      _ ≤ finiteNuclearPower (prefixMatrix n) ((2 : ℝ) / 3) := hwidth
  · have h1 : 1 ≤ finiteNuclearPower (prefixMatrix n) ((2 : ℝ) / 3) :=
      one_le_finiteNuclearPower_prefixMatrix hn (by norm_num) (by norm_num)
    have hlog_le : Real.log ((n : ℝ) + 1) ≤ 3.5 := by
      have hle32 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ 5 := by exact_mod_cast (by omega : n + 1 ≤ 2 ^ 5)
      have hlog1 : Real.log ((n : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ 5) :=
        Real.log_le_log (by positivity) hle32
      rw [Real.log_pow, Nat.cast_ofNat] at hlog1
      linarith [Real.log_two_lt_d9]
    have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ n + 1))
    have hn_le : (n : ℝ) ≤ 31 := by exact_mod_cast (by omega : n ≤ 31)
    have hprod : (n : ℝ) * Real.log ((n : ℝ) + 1) ≤ 144 := by nlinarith
    have hbound : criticalNuclearConstant * (n : ℝ) * Real.log ((n : ℝ) + 1) ≤ 1 := by
      calc criticalNuclearConstant * (n : ℝ) * Real.log ((n : ℝ) + 1)
          = criticalNuclearConstant * ((n : ℝ) * Real.log ((n : ℝ) + 1)) := mul_assoc _ _ _
        _ ≤ (1 / 144 : ℝ) * 144 :=
            mul_le_mul criticalNuclearConstant_lt_one_div_144.le hprod
              (mul_nonneg (Nat.cast_nonneg n) hlog_nonneg) (by norm_num)
        _ = 1 := by norm_num
    exact hbound.trans h1

end CriticalNuclear

/-! ### 2. Factorization Lower Bounds and Countable Inner Dimension -/

section FactorizationLowerBound

private lemma sum_rpow_two_thirds_le_of_sum_sq_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (u : ι → EuclideanSpace ℝ (Fin n)) (v : ι → Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∑ q ∈ s, ‖u q‖ ^ 2 ≤ M ^ 2)
    (hv : ∑ q ∈ s, vecL1Norm (v q) ≤ (n : ℝ)) :
    ∑ q ∈ s, (‖u q‖ * vecL1Norm (v q)) ^ ((2 : ℝ) / 3) ≤
      M ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  have hpq : (3 : ℝ).HolderConjugate ((3 : ℝ) / 2) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hholder := Real.inner_le_Lp_mul_Lq s
    (fun q ↦ ‖u q‖ ^ ((2 : ℝ) / 3)) (fun q ↦ (vecL1Norm (v q)) ^ ((2 : ℝ) / 3)) hpq
  have hlhs :
      ∑ q ∈ s, (‖u q‖ * vecL1Norm (v q)) ^ ((2 : ℝ) / 3) =
        ∑ q ∈ s, ‖u q‖ ^ ((2 : ℝ) / 3) * (vecL1Norm (v q)) ^ ((2 : ℝ) / 3) :=
    Finset.sum_congr rfl fun q _ ↦ Real.mul_rpow (norm_nonneg _) (vecL1Norm_nonneg _)
  have ha_sum : (∑ q ∈ s, |‖u q‖ ^ ((2 : ℝ) / 3)| ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) ≤
      M ^ ((2 : ℝ) / 3) := by
    have hterm : ∀ q, |‖u q‖ ^ ((2 : ℝ) / 3)| ^ (3 : ℝ) = ‖u q‖ ^ 2 := fun q ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), show ((2 : ℝ) / 3) * 3 = 2 by norm_num, Real.rpow_two]
    simp_rw [hterm]
    calc (∑ q ∈ s, ‖u q‖ ^ 2) ^ (1 / (3 : ℝ))
        ≤ (M ^ 2) ^ (1 / (3 : ℝ)) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun q _ ↦ sq_nonneg (‖u q‖)) hu (by norm_num)
      _ = M ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hM]
          norm_num
  have hb_sum :
      (∑ q ∈ s, |(vecL1Norm (v q)) ^ ((2 : ℝ) / 3)| ^ ((3 : ℝ) / 2)) ^ (1 / ((3 : ℝ) / 2)) ≤
        (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hterm : ∀ q, |(vecL1Norm (v q)) ^ ((2 : ℝ) / 3)| ^ ((3 : ℝ) / 2) =
        vecL1Norm (v q) := fun q ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (vecL1Norm_nonneg _) _),
        ← Real.rpow_mul (vecL1Norm_nonneg _),
        show ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
    simp_rw [hterm]
    rw [show (1 : ℝ) / ((3 : ℝ) / 2) = (2 : ℝ) / 3 by norm_num]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun q _ ↦ vecL1Norm_nonneg _) hv
      (by norm_num)
  rw [hlhs]
  exact hholder.trans (mul_le_mul ha_sum hb_sum
    (Real.rpow_nonneg (Finset.sum_nonneg fun q _ ↦ by positivity) _)
    (Real.rpow_nonneg hM _))

private lemma lower_bound_of_nuclearPower_le {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : 0 ≤ M)
    (hpow : finiteNuclearPower (prefixMatrix n) ((2 : ℝ) / 3) ≤
      M ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)) :
    criticalNuclearConstant ^ ((3 : ℝ) / 2) * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) ≤
      M / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hcrit := (nuclearPower_two_thirds_prefixMatrix_ge hn).trans hpow
  have hn_split : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hn_pos, show (1 : ℝ) / 3 + (2 : ℝ) / 3 = 1 by norm_num, Real.rpow_one]
  have hcancel : criticalNuclearConstant * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log ((n : ℝ) + 1) ≤
      M ^ ((2 : ℝ) / 3) := by
    have hn23_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
    refine le_of_mul_le_mul_right ?_ hn23_pos
    calc criticalNuclearConstant * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log ((n : ℝ) + 1) *
          (n : ℝ) ^ ((2 : ℝ) / 3)
        = criticalNuclearConstant * ((n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)) *
            Real.log ((n : ℝ) + 1) := by ring
      _ = criticalNuclearConstant * (n : ℝ) * Real.log ((n : ℝ) + 1) := by rw [← hn_split]
      _ ≤ M ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := hcrit
  have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ n + 1))
  have hlhs_nonneg :
      0 ≤ criticalNuclearConstant * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log ((n : ℝ) + 1) :=
    mul_nonneg (mul_nonneg criticalNuclearConstant_pos.le (Real.rpow_nonneg hn_pos.le _))
      hlog_nonneg
  have hrpow32 := Real.rpow_le_rpow hlhs_nonneg hcancel (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)
  have hrhs_eq : (M ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = M := by
    rw [← Real.rpow_mul hM, show ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
  have hlhs_eq :
      (criticalNuclearConstant * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log ((n : ℝ) + 1)) ^
        ((3 : ℝ) / 2) =
      criticalNuclearConstant ^ ((3 : ℝ) / 2) * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) *
        Real.sqrt n := by
    rw [Real.mul_rpow (mul_nonneg criticalNuclearConstant_pos.le (Real.rpow_nonneg hn_pos.le _))
        hlog_nonneg,
      Real.mul_rpow criticalNuclearConstant_pos.le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le, show ((1 : ℝ) / 3) * ((3 : ℝ) / 2) = (1 : ℝ) / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
    ring
  rw [hlhs_eq, hrhs_eq] at hrpow32
  exact (le_div_iff₀ hsqrt_pos).mpr hrpow32

private lemma normOneToOne_smul_of_nonneg {m n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (R : Matrix (Fin m) (Fin n) ℝ) :
    normOneToOne (c • R) = c * normOneToOne R := by
  refine le_antisymm ?_ ?_
  · rw [normOneToOne_le_iff _ (mul_nonneg hc (normOneToOne_nonneg R))]
    intro j
    calc ∑ i : Fin m, |(c • R) i j|
        = ∑ i : Fin m, c * |R i j| :=
          Finset.sum_congr rfl fun i _ ↦ by simp [abs_mul, abs_of_nonneg hc]
      _ = c * ∑ i : Fin m, |R i j| := (Finset.mul_sum _ _ _).symm
      _ ≤ c * normOneToOne R := mul_le_mul_of_nonneg_left (sum_abs_col_le_normOneToOne R j) hc
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : normOneToOne R ≤ 0 := (normOneToOne_le_iff R le_rfl).mpr fun j ↦ j.elim0
      have h0' : normOneToOne R = 0 := le_antisymm h0 (normOneToOne_nonneg R)
      rw [h0', mul_zero]
      exact normOneToOne_nonneg _
    · have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨j₀, hj₀⟩ := exists_col_sum_abs_eq_normOneToOne R
      calc c * normOneToOne R
          = c * ∑ i : Fin m, |R i j₀| := by rw [hj₀]
        _ = ∑ i : Fin m, |(c • R) i j₀| := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [abs_mul, abs_of_nonneg hc]
        _ ≤ normOneToOne (c • R) := sum_abs_col_le_normOneToOne (c • R) j₀

/-- **Arbitrary-real factorization lower bound**: for every `n ≥ 1` and every finite real
factorization `L * R = prefixMatrix n`,
`criticalNuclearConstant ^ (3 / 2) * (Real.log (n + 1)) ^ (3 / 2) ≤
  (frobeniusNorm L / Real.sqrt n) * normOneToOne R`. -/
theorem frobCost_mul_normOneToOne_ge_of_mul_eq {n r : ℕ} (hn : 1 ≤ n)
    {L : Matrix (Fin n) (Fin r) ℝ} {R : Matrix (Fin r) (Fin n) ℝ}
    (hLR : L * R = prefixMatrix n) :
    criticalNuclearConstant ^ ((3 : ℝ) / 2) * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) ≤
      (frobeniusNorm L / Real.sqrt n) * normOneToOne R := by
  let β : ℝ := normOneToOne R
  have hβ_pos : 0 < β := by
    refine (normOneToOne_nonneg R).lt_of_ne' fun h0 ↦ prefixMatrix_ne_zero hn ?_
    have hR0 : R = 0 := by
      ext q j
      exact abs_eq_zero.mp (le_antisymm ((abs_apply_le_normOneToOne R q j).trans_eq h0)
        (abs_nonneg _))
    rw [← hLR, hR0, Matrix.mul_zero]
  let L' : Matrix (Fin n) (Fin r) ℝ := β • L
  let R' : Matrix (Fin r) (Fin n) ℝ := β⁻¹ • R
  have hL'R' : L' * R' = prefixMatrix n := by
    dsimp [L', R']
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hβ_pos.ne', one_smul, hLR]
  have hR'_norm : normOneToOne R' = 1 := by
    dsimp [R']
    rw [normOneToOne_smul_of_nonneg (inv_nonneg.mpr hβ_pos.le) R, inv_mul_cancel₀ hβ_pos.ne']
  have hL'_norm : frobeniusNorm L' = β * frobeniusNorm L := by
    dsimp [L']
    rw [frobeniusNorm_smul, abs_of_pos hβ_pos]
  let u : Fin r → Fin n → ℝ := fun q i ↦ L' i q
  let v : Fin r → Fin n → ℝ := fun q j ↦ R' q j
  have hdecomp : prefixMatrix n = ∑ q : Fin r, Matrix.vecMulVec (u q) (v q) := by
    ext i j
    rw [← hL'R', Matrix.mul_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hu_sq : ∑ q : Fin r, ‖WithLp.toLp 2 (u q)‖ ^ 2 ≤ frobeniusNorm L' ^ 2 :=
    (frobeniusNorm_sq_eq_sum_col_norm_sq L').ge
  have hv_sum : ∑ q : Fin r, vecL1Norm (v q) ≤ (n : ℝ) := by
    calc ∑ q : Fin r, vecL1Norm (v q)
        = ∑ q : Fin r, ∑ j : Fin n, |R' q j| :=
          Finset.sum_congr rfl fun q _ ↦ vecL1Norm_def (v q)
      _ = ∑ j : Fin n, ∑ q : Fin r, |R' q j| := Finset.sum_comm
      _ ≤ ∑ _j : Fin n, normOneToOne R' :=
          Finset.sum_le_sum fun j _ ↦ sum_abs_col_le_normOneToOne R' j
      _ = (n : ℝ) := by simp [hR'_norm]
  have hholder := sum_rpow_two_thirds_le_of_sum_sq_le Finset.univ
    (fun q ↦ WithLp.toLp 2 (u q)) v (frobeniusNorm_nonneg L') hu_sq hv_sum
  have hpow : finiteNuclearPower (prefixMatrix n) ((2 : ℝ) / 3) ≤
      (frobeniusNorm L') ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) :=
    (finiteNuclearPower_le_of_eq (prefixMatrix n) ((2 : ℝ) / 3) hdecomp).trans hholder
  have hlb := lower_bound_of_nuclearPower_le hn (frobeniusNorm_nonneg L') hpow
  refine hlb.trans_eq ?_
  rw [hL'_norm]
  change (β * frobeniusNorm L) / Real.sqrt n = (frobeniusNorm L / Real.sqrt n) * β
  ring

/-- Lower bound on the normalized Frobenius pure-DP factorization cost $\cfrob(T_n)$ for all
`n ≥ 1`. -/
theorem cfrob_prefixMatrix_ge {n : ℕ} (hn : 1 ≤ n) :
    criticalNuclearConstant ^ ((3 : ℝ) / 2) * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) ≤
      cfrob (prefixMatrix n) := by
  rw [le_cfrob_iff]
  exact fun _ _ _ hLR ↦ frobCost_mul_normOneToOne_ge_of_mul_eq hn hLR

/-- Lower bound on the maximum-row pure-DP factorization cost $\ctwo(T_n)$ for all `n ≥ 1`. -/
theorem ctwo_prefixMatrix_ge {n : ℕ} (hn : 1 ≤ n) :
    criticalNuclearConstant ^ ((3 : ℝ) / 2) * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) ≤
      ctwo (prefixMatrix n) :=
  (cfrob_prefixMatrix_ge hn).trans (cfrob_le_ctwo (prefixMatrix n))

/-- Extension of the arbitrary-real factorization lower bound to factorizations
`T_n = L * R` with countably infinite inner dimension `ℕ`. -/
theorem countable_factorization_lower_bound {n : ℕ} (hn : 1 ≤ n)
    (L : Fin n → ℕ → ℝ) (R : ℕ → Fin n → ℝ)
    (hL : Summable (fun q ↦ ∑ i : Fin n, (L i q) ^ 2))
    (hR : ∀ j : Fin n, Summable (fun q ↦ |R q j|))
    (hLR : ∀ i j : Fin n, HasSum (fun q ↦ L i q * R q j) (prefixMatrix n i j)) :
    criticalNuclearConstant ^ ((3 : ℝ) / 2) * (Real.log ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) ≤
      (Real.sqrt (∑' q, ∑ i : Fin n, (L i q) ^ 2) / Real.sqrt n) *
        ↑(Finset.univ.sup fun j : Fin n ↦ Real.toNNReal (∑' q, |R q j|)) := by
  let α : ℝ := Real.sqrt (∑' q, ∑ i : Fin n, (L i q) ^ 2)
  let βNN : ℝ≥0 := Finset.univ.sup fun j : Fin n ↦ Real.toNNReal (∑' q, |R q j|)
  let β : ℝ := (βNN : ℝ)
  have hα_nonneg : 0 ≤ α := Real.sqrt_nonneg _
  have hcol_le : ∀ j : Fin n, (∑' q, |R q j|) ≤ β := by
    intro j
    have hnonneg : 0 ≤ ∑' q, |R q j| := tsum_nonneg fun q ↦ abs_nonneg (R q j)
    have hsup : Real.toNNReal (∑' q, |R q j|) ≤ βNN :=
      Finset.le_sup (f := fun c : Fin n ↦ Real.toNNReal (∑' q, |R q c|)) (Finset.mem_univ j)
    calc ∑' q, |R q j|
        = ↑(Real.toNNReal (∑' q, |R q j|)) := (Real.coe_toNNReal _ hnonneg).symm
      _ ≤ β := NNReal.coe_le_coe.mpr hsup
  have hβ_pos : 0 < β := by
    refine (NNReal.coe_nonneg βNN).lt_of_ne' fun h0 ↦ ?_
    have hR0 : ∀ j : Fin n, ∀ q : ℕ, R q j = 0 := by
      intro j q
      have hj0 : (∑' q', |R q' j|) = 0 :=
        le_antisymm ((hcol_le j).trans_eq h0) (tsum_nonneg fun q' ↦ abs_nonneg (R q' j))
      have hle0 : |R q j| ≤ 0 :=
        ((hR j).le_tsum q fun _ _ ↦ abs_nonneg _).trans_eq hj0
      exact abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))
    let i₀ : Fin n := ⟨0, hn⟩
    have hhas0 : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 1 := by
      have h := hLR i₀ i₀
      have h00 : prefixMatrix n i₀ i₀ = 1 := prefixMatrix_apply_of_le (le_refl i₀)
      simpa [hR0, h00] using h
    exact zero_ne_one (hasSum_zero.unique hhas0)
  let L' : Fin n → ℕ → ℝ := fun i q ↦ β * L i q
  let R' : ℕ → Fin n → ℝ := fun q j ↦ β⁻¹ * R q j
  have hL'_eq : ∀ q, (∑ i : Fin n, (L' i q) ^ 2) = β ^ 2 * ∑ i : Fin n, (L i q) ^ 2 := by
    intro q
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [L']; ring
  have hL' : Summable (fun q ↦ ∑ i : Fin n, (L' i q) ^ 2) := by
    simpa only [hL'_eq] using hL.mul_left (β ^ 2)
  have htsum_L' : (∑' q, ∑ i : Fin n, (L' i q) ^ 2) = (β * α) ^ 2 := by
    simp_rw [hL'_eq]
    rw [tsum_mul_left, mul_pow,
      Real.sq_sqrt (tsum_nonneg fun q ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (L i q))]
  have hR'_eq : ∀ j q, |R' q j| = β⁻¹ * |R q j| := fun j q ↦ by
    dsimp [R']
    rw [abs_mul, abs_of_pos (inv_pos.mpr hβ_pos)]
  have hR' : ∀ j : Fin n, Summable (fun q ↦ |R' q j|) := fun j ↦ by
    simpa only [hR'_eq j] using (hR j).mul_left β⁻¹
  have htsum_R'_le : ∀ j : Fin n, (∑' q, |R' q j|) ≤ 1 := by
    intro j
    simp_rw [hR'_eq j]
    rw [tsum_mul_left]
    calc β⁻¹ * ∑' q, |R q j|
        ≤ β⁻¹ * β := mul_le_mul_of_nonneg_left (hcol_le j) (inv_nonneg.mpr hβ_pos.le)
      _ = 1 := inv_mul_cancel₀ hβ_pos.ne'
  have hLR' : ∀ i j : Fin n, HasSum (fun q ↦ L' i q * R' q j) (prefixMatrix n i j) := by
    intro i j
    have heq : (fun q ↦ L' i q * R' q j) = (fun q ↦ L i q * R q j) := by
      ext q; dsimp [L', R']; field_simp [hβ_pos.ne']
    rw [heq]
    exact hLR i j
  let uVec : ℕ → PiLp 2 (fun _ : Fin n ↦ ℝ) := fun q ↦ WithLp.toLp 2 (fun i ↦ L' i q)
  let vVec : ℕ → Fin n → ℝ := fun q j ↦ R' q j
  let τ : ℕ → ℝ := fun q ↦ ‖uVec q‖ * vecL1Norm (vVec q)
  have hτ_nonneg : ∀ q, 0 ≤ τ q := fun q ↦
    mul_nonneg (norm_nonneg _) (vecL1Norm_nonneg _)
  have ha_sq : ∀ q, ‖uVec q‖ ^ 2 = ∑ i : Fin n, (L' i q) ^ 2 := fun q ↦ by
    dsimp [uVec]
    rw [EuclideanSpace.norm_sq_eq]
    simp
  have hb_eq : ∀ q, vecL1Norm (vVec q) = ∑ j : Fin n, |R' q j| := fun q ↦
    vecL1Norm_def (vVec q)
  have hb_sum : Summable (fun q ↦ vecL1Norm (vVec q)) := by
    simp_rw [hb_eq]
    exact summable_sum fun j _ ↦ hR' j
  have hb_tsum_le : (∑' q, vecL1Norm (vVec q)) ≤ (n : ℝ) := by
    calc ∑' q, vecL1Norm (vVec q)
        = ∑' q, ∑ j : Fin n, |R' q j| := by simp_rw [hb_eq]
      _ = ∑ j : Fin n, ∑' q, |R' q j| := Summable.tsum_finsetSum (fun j _ ↦ hR' j)
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ htsum_R'_le j
      _ = (n : ℝ) := by simp
  have hpartial : ∀ s : Finset ℕ,
      ∑ q ∈ s, (τ q) ^ ((2 : ℝ) / 3) ≤ (β * α) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    intro s
    have hu_s : ∑ q ∈ s, ‖uVec q‖ ^ 2 ≤ (β * α) ^ 2 := by
      rw [← htsum_L']
      simp_rw [ha_sq]
      exact hL'.sum_le_tsum s fun q _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (L' i q)
    have hv_s : ∑ q ∈ s, vecL1Norm (vVec q) ≤ (n : ℝ) :=
      (hb_sum.sum_le_tsum s fun q _ ↦ vecL1Norm_nonneg (vVec q)).trans hb_tsum_le
    exact sum_rpow_two_thirds_le_of_sum_sq_le s uVec vVec (mul_nonneg hβ_pos.le hα_nonneg)
      hu_s hv_s
  have hτ_summable : Summable (fun q ↦ (τ q) ^ ((2 : ℝ) / 3)) :=
    summable_of_sum_le (fun q ↦ Real.rpow_nonneg (hτ_nonneg q) _) hpartial
  have hτ_tsum :
      (∑' q, (τ q) ^ ((2 : ℝ) / 3)) ≤ (β * α) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) :=
    hτ_summable.tsum_le_of_sum_le hpartial
  let y : ℕ → PiLp 2 (fun _ : Fin n ↦ ℝ) := fun q ↦
    if ‖uVec q‖ = 0 then 0 else (‖uVec q‖)⁻¹ • uVec q
  let xStar : ℕ → StrongDual ℝ (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) := fun q ↦
    if vecL1Norm (vVec q) = 0 then 0
    else (vecL1Norm (vVec q))⁻¹ • dualFromVec (vVec q)
  have hy_norm : ∀ q, ‖y q‖ ≤ 1 := fun q ↦ by
    dsimp only [y]; split_ifs with hu
    · simp
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hu]
  have hx_norm : ∀ q, ‖xStar q‖ ≤ 1 := fun q ↦ by
    dsimp only [xStar]; split_ifs with hv
    · simp
    · have hv_pos : 0 < vecL1Norm (vVec q) :=
        lt_of_le_of_ne (vecL1Norm_nonneg _) (Ne.symm hv)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos)]
      exact (mul_le_mul_of_nonneg_left (opNorm_dualFromVec_le _)
        (inv_pos.mpr hv_pos).le).trans_eq (inv_mul_cancel₀ hv)
  have hhas : ∀ x, HasSum (fun q ↦ (τ q * xStar q x) • y q)
      (toLinftyToL2CLM (prefixMatrix n) x) := by
    intro x
    let e : PiLp 2 (fun _ : Fin n ↦ ℝ) ≃L[ℝ] (Fin n → ℝ) :=
      PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
    refine (e.hasSum (y := e (toLinftyToL2CLM (prefixMatrix n) x))).mp ?_
    rw [Pi.hasSum]
    intro i
    have hterm_i : ∀ q : ℕ,
        e ((τ q * xStar q x) • y q) i = ∑ j : Fin n, (L' i q * R' q j) * x.ofLp j := by
      intro q
      change ((τ q * xStar q x) • y q).ofLp i = _
      by_cases hu : ‖uVec q‖ = 0
      · have hui : L' i q = 0 := by
          have hu0 : uVec q = 0 := norm_eq_zero.mp hu
          exact congrArg (fun z : PiLp 2 (fun _ : Fin n ↦ ℝ) ↦ z.ofLp i) hu0
        simp [τ, y, hu, hui]
      · by_cases hv : vecL1Norm (vVec q) = 0
        · have hv0 : ∀ j : Fin n, R' q j = 0 := fun j ↦ abs_eq_zero.mp (le_antisymm
            ((Finset.single_le_sum (fun c _ ↦ abs_nonneg (vVec q c))
              (Finset.mem_univ j)).trans hv.le) (abs_nonneg _))
          rw [PiLp.smul_apply, smul_eq_mul]
          dsimp only [τ]
          rw [hv, mul_zero, zero_mul, zero_mul]
          exact (Finset.sum_eq_zero fun j _ ↦ by rw [hv0 j, mul_zero, zero_mul]).symm
        · simp only [τ, xStar, y, hu, ↓reduceIte, hv, smul_apply,
            PiLp.smul_apply, smul_eq_mul]
          change ((‖uVec q‖ * vecL1Norm (vVec q)) *
            ((vecL1Norm (vVec q))⁻¹ * ∑ j : Fin n, R' q j * x.ofLp j)) *
            ((‖uVec q‖)⁻¹ * L' i q) = _
          have hscalar : (‖uVec q‖ * vecL1Norm (vVec q)) *
              ((vecL1Norm (vVec q))⁻¹ * ∑ j : Fin n, R' q j * x.ofLp j) *
              ((‖uVec q‖)⁻¹ * L' i q) =
              L' i q * ∑ j : Fin n, R' q j * x.ofLp j := by
            field_simp [hu, hv]
          rw [hscalar, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm_i]
    have hsum_i : HasSum (fun q ↦ ∑ j : Fin n, (L' i q * R' q j) * x.ofLp j)
        (∑ j : Fin n, prefixMatrix n i j * x.ofLp j) :=
      hasSum_sum fun j _ ↦ (hLR' i j).mul_right (x.ofLp j)
    simpa [e, toLinftyToL2CLM_apply] using hsum_i
  have hgrot : finiteNuclearPower (prefixMatrix n) ((2 : ℝ) / 3) ≤
      (β * α) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [finiteNuclearPower_eq_grothendieckNuclearPower_of_pos (prefixMatrix n) (by norm_num)]
    exact (grothendieckNuclearPower_le_of_hasSum (prefixMatrix n) ((2 : ℝ) / 3) τ xStar y
      hτ_nonneg hτ_summable hx_norm hy_norm hhas).trans hτ_tsum
  have hlb := lower_bound_of_nuclearPower_le hn (mul_nonneg hβ_pos.le hα_nonneg) hgrot
  refine hlb.trans_eq ?_
  change (β * α) / Real.sqrt n = (α / Real.sqrt n) * β
  ring

end FactorizationLowerBound

/-! ### 3. Non-Vacuity Witnesses on $n = 2$ -/

section NonVacuityWitnesses

/-- Strict positivity of the critical factorization lower bound on $T_2$. -/
theorem criticalFactorLowerBound_prefixMatrix_two_pos :
    0 < criticalNuclearConstant ^ ((3 : ℝ) / 2) * (Real.log ((2 : ℝ) + 1)) ^ ((3 : ℝ) / 2) := by
  have hlog : 0 < Real.log ((2 : ℝ) + 1) := Real.log_pos (by norm_num)
  exact mul_pos (Real.rpow_pos_of_pos criticalNuclearConstant_pos _)
    (Real.rpow_pos_of_pos hlog _)

/-- Non-vacuity witness instantiating `cfrob_prefixMatrix_ge` and `ctwo_prefixMatrix_ge` on
$T_2$ (`prefixMatrix 2`). -/
theorem criticalFactorLowerBound_prefixMatrix_two :
    criticalNuclearConstant ^ ((3 : ℝ) / 2) * (Real.log ((2 : ℝ) + 1)) ^ ((3 : ℝ) / 2) ≤
        cfrob (prefixMatrix 2) ∧
      criticalNuclearConstant ^ ((3 : ℝ) / 2) * (Real.log ((2 : ℝ) + 1)) ^ ((3 : ℝ) / 2) ≤
        ctwo (prefixMatrix 2) :=
  ⟨cfrob_prefixMatrix_ge (by norm_num), ctwo_prefixMatrix_ge (by norm_num)⟩

/-- Non-vacuity witness instantiating `countable_factorization_lower_bound` on $T_2$ via the
trivial extension of $T_2 = T_2 I_2$ to countable inner dimension `ℕ`. -/
theorem countable_factorization_lower_bound_prefixMatrix_two_witness :
    criticalNuclearConstant ^ ((3 : ℝ) / 2) * (Real.log ((2 : ℝ) + 1)) ^ ((3 : ℝ) / 2) ≤
      Real.sqrt (3 / 2) := by
  let L : Fin 2 → ℕ → ℝ := fun i q ↦ if q < 2 then prefixMatrix 2 i (Fin.ofNat 2 q) else 0
  let R : ℕ → Fin 2 → ℝ :=
    fun q j ↦ if q < 2 then (1 : Matrix (Fin 2) (Fin 2) ℝ) (Fin.ofNat 2 q) j else 0
  have hL_zero : ∀ q ∉ Finset.range 2, (∑ i : Fin 2, (L i q) ^ 2) = 0 := fun q hq ↦ by
    have hge : ¬ (q < 2) := by simpa [Finset.mem_range] using hq
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    dsimp only [L]
    split_ifs; simp_all
  have hL_sum : Summable (fun q ↦ ∑ i : Fin 2, (L i q) ^ 2) :=
    summable_of_ne_finset_zero hL_zero
  have hR_zero : ∀ j : Fin 2, ∀ q ∉ Finset.range 2, |R q j| = 0 := fun j q hq ↦ by
    have hge : ¬ (q < 2) := by simpa [Finset.mem_range] using hq
    dsimp only [R]
    split_ifs; simp_all
  have hR_sum : ∀ j : Fin 2, Summable (fun q ↦ |R q j|) := fun j ↦
    summable_of_ne_finset_zero (hR_zero j)
  have hLR : ∀ i j : Fin 2, HasSum (fun q ↦ L i q * R q j) (prefixMatrix 2 i j) := by
    intro i j
    have hzero : ∀ q ∉ Finset.range 2, L i q * R q j = 0 := fun q hq ↦ by
      have hge : ¬ (q < 2) := by simpa [Finset.mem_range] using hq
      dsimp only [L]
      split_ifs; simp_all
    have hsum : ∑ q ∈ Finset.range 2, L i q * R q j = prefixMatrix 2 i j := by
      rw [← Fin.sum_univ_eq_sum_range]
      have h1 : (∑ q : Fin 2, L i q * R q j) =
          (prefixMatrix 2 * (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        dsimp only [L, R]
        split_ifs
        · fin_cases q <;> rfl
        · omega
      simpa using h1
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero hzero
  have hlb := countable_factorization_lower_bound (by norm_num : 1 ≤ 2) L R hL_sum hR_sum hLR
  have htsum_L : (∑' q, ∑ i : Fin 2, (L i q) ^ 2) = 3 := by
    rw [tsum_eq_sum hL_zero, ← Fin.sum_univ_eq_sum_range]
    have hsq : (∑ q : Fin 2, ∑ i : Fin 2, (L i q) ^ 2) = frobeniusNorm (prefixMatrix 2) ^ 2 := by
      rw [Finset.sum_comm, frobeniusNorm_sq_eq_sum_sq]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [L]
      split_ifs
      · fin_cases q <;> rfl
      · omega
    rw [hsq, frobeniusNorm_prefixMatrix_two, Real.sq_sqrt (by norm_num)]
  have hsup_R : (↑(Finset.univ.sup fun j : Fin 2 ↦ Real.toNNReal (∑' q, |R q j|)) : ℝ) = 1 := by
    have hcol : ∀ j : Fin 2, (∑' q, |R q j|) = 1 := fun j ↦ by
      rw [tsum_eq_sum (hR_zero j), ← Fin.sum_univ_eq_sum_range]
      have h1 : (∑ q : Fin 2, |R q j|) = ∑ q : Fin 2, |(1 : Matrix (Fin 2) (Fin 2) ℝ) q j| := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        dsimp only [R]
        split_ifs
        · fin_cases q <;> rfl
        · omega
      rw [h1]
      fin_cases j <;> simp [Fin.sum_univ_two, Matrix.one_apply]
    simp only [hcol, Real.toNNReal_one]
    have hsup1 : (Finset.univ.sup fun _ : Fin 2 ↦ (1 : ℝ≥0)) = 1 := by
      rw [Finset.sup_const Finset.univ_nonempty]
    rw [hsup1, NNReal.coe_one]
  rw [htsum_L, hsup_R, mul_one, ← Real.sqrt_div (by norm_num)] at hlb
  simpa using hlb

end NonVacuityWitnesses

end

end Papers.arxiv_2607_28703

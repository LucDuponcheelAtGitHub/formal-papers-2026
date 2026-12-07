module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht Verbeken, Arne Vanhoyweghen, Vincent
   Ginis, "Rational Dyck Excursion Counts as Sums of Generalized Fuss-Catalan Products",
   arXiv:2610.26596, https://arxiv.org/abs/2610.26596v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Multiset.Sort
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Log

/-!
# Generalized Fuss–Catalan Series, Exponential Partition Expansion, and Congruence Offsets

This module develops under standard Lean axioms the analytic and arithmetic foundations for
rational Dyck excursion product formulas:

1. **Two-parameter Fuss–Catalan series and Lagrange inversion**: the formal power series
   $F_\alpha(X) \in \mathbb{Q}\llbracket X \rrbracket$ with $F_\alpha = 1 + X F_\alpha^\alpha$,
   its formal powers $F_\alpha(X)^\beta$, and $[X^m] F_\alpha(X)^\beta = C_{\alpha,\beta}(m)$.
2. **Formal exponential-logarithm identities and integer-partition expansion**: addition, negation,
   and logarithm-inversion identities for substituted formal exponentials over commutative
   $\mathbb{Q}$-algebras, ordered part lists and centralizers $z_\lambda$ on `Nat.Partition q`,
   computable nonincreasing partition enumeration, shifted integer-sum tuple finsets, and the
   partition expansion of $[X^q] \exp\bigl(\varepsilon \sum_{r=1}^q B_r X^r\bigr)$.
3. **Congruence residues, step-length offsets, and integer scalings**: the unique remainders
   $k_r^\sigma$, step-length constants $a_r^\sigma$, downward-step offsets $b_r$, partition-total
   shifts $\delta_\lambda^\sigma$, and positive-integer scalings of Fuss–Catalan endpoint factors.

## Main declarations

- `Papers.arxiv_2610_26596.fussCatalanSeries`, `Papers.arxiv_2610_26596.fussCatalanSeriesPow`,
  `Papers.arxiv_2610_26596.fussCatalanCoeff`,
  `Papers.arxiv_2610_26596.coeff_fussCatalanSeriesPow`,
  `Papers.arxiv_2610_26596.eq_fussCatalanSeries_iff`
- `Papers.arxiv_2610_26596.exp_subst_add`, `Papers.arxiv_2610_26596.exp_subst_logOf`,
  `Papers.arxiv_2610_26596.coeff_exp_sum_eq_sum_partitions`
- `Papers.arxiv_2610_26596.partList`, `Papers.arxiv_2610_26596.centralizerZ`,
  `Papers.arxiv_2610_26596.sortedPartitions`,
  `Papers.arxiv_2610_26596.sum_partition_eq_sum_sortedPartitions`,
  `Papers.arxiv_2610_26596.tupleSumInt`
- `Papers.arxiv_2610_26596.kResidue`, `Papers.arxiv_2610_26596.aOffset`,
  `Papers.arxiv_2610_26596.deltaShift`, `Papers.arxiv_2610_26596.bMinus`,
  `Papers.arxiv_2610_26596.sum_aOffset_eq`, `Papers.arxiv_2610_26596.sum_bMinus_eq`
- `Papers.arxiv_2610_26596.exists_pos_nat_of_abs_step_diff`,
  `Papers.arxiv_2610_26596.mul_fussCatalanCoeff_of_step_diff_neg`,
  `Papers.arxiv_2610_26596.mul_fussCatalanCoeff_of_step_diff_pos`

## Source correspondence

- `\label{eqfcintro}` (Section 1 & Subsection 3.2): `fussCatalanSeries`, `fussCatalanSeries_def`,
  `fussCatalanSeriesPow`, `fussCatalanSeriesPow_def`, `fussCatalanCoeff`, `fussCatalanCoeff_def`,
  `constantCoeff_fussCatalanSeries`, `constantCoeff_fussCatalanSeriesPow`,
  `fussCatalanSeries_eq_one_add_X_mul_pow`, `eq_fussCatalanSeries_iff`,
  `coeff_succ_fussCatalanSeriesPow`, `fussCatalanCoeff_zero`,
  `coeff_fussCatalanSeriesPow_of_ne_zero`, `coeff_fussCatalanSeriesPow`,
  `fussCatalanCoeff_eq_nat_choose`, `fussCatalanCoeff_nat_one`.
- `\label{eqzlambda}` (Section 2): `partList`, `partList_def`, `partLen`, `partLen_def`,
  `partGet`, `partGet_def`, `partMult`, `partMult_def`, `partMultFactProd`, `partMultFactProd_def`,
  `centralizerZ`, `centralizerZ_def`, `partLen_eq_card_parts`, `partLen_pos`, `one_le_partGet`,
  `partGet_le`, `sum_partGet_eq`, `prod_partGet_eq`, `partMult_eq_card_filter`,
  `partMultFactProd_pos`, `centralizerZ_pos`, `centralizerZ_eq_prod_partGet_mul_partMultFactProd`,
  `centralizerZ_three_single`, `centralizerZ_three_two_one`, `centralizerZ_three_ones`,
  `sortedPartitionsFuel`, `sortedPartitionsAux`, `sortedPartitions`, `sortedPartitions_def`,
  `nodup_sortedPartitions`, `mem_sortedPartitions_iff`, `sortedPartitions_three`,
  `sum_partition_eq_sum_sortedPartitions`, `tupleSumInt`, `tupleSumInt_def`, `mem_tupleSumInt`.
- `\label{eqexponentialpartitions}` (Subsection 3.2): `exp_subst_mul_neg`, `exp_subst_add`,
  `exp_subst_logOf`, `coeff_exp_sum_eq_sum_partitions`, `coeff_three_exp_sum`.
- `\label{eqresidues}`, `\label{eqsumoffsets}` (Subsection 3.3): `kResidue`,
  `kResidue_def`, `aOffset`, `aOffset_def`, `deltaShift`, `deltaShift_def`, `bMinus`, `bMinus_def`,
  `kResidue_lt`, `dvd_mul_kResidue_add`, `eq_kResidue_of_dvd`, `dvd_add_iff_mod_eq_kResidue`,
  `dvd_add_iff_eq_mul_add_kResidue`, `mul_aOffset_eq`, `mul_bMinus_eq`, `bMinus_eq_sub`,
  `kResidue_pos_neg_one_of_lt`, `bMinus_nonneg_of_lt`, `kResidue_self_neg_one`, `bMinus_self`,
  `aOffset_self_neg_one`, `aOffset_pos_one`, `aOffset_pos_neg_one_of_lt`, `dvd_sum_kResidue`,
  `mul_deltaShift_eq`, `sum_aOffset_eq`, `sum_bMinus_eq`, `dvd_mul_add_iff_exists_bMinus`.
- `\label{propinteger}`, `\label{eqintegerfactors}` (Subsection 4.1):
  `mul_fussCatalanCoeff_of_step_diff_neg`, `step_diff_neg_eq_nat_sub`,
  `mul_fussCatalanCoeff_of_step_diff_pos`, `step_diff_pos_eq_nat_sub`,
  `exists_pos_nat_of_abs_step_diff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped PowerSeries

namespace Papers.arxiv_2610_26596

/-! ### Two-parameter Fuss–Catalan series and Lagrange inversion -/

/-- The formal power series $F_\alpha(X) \in \mathbb{Q}\llbracket X \rrbracket$ with constant term
$1$ satisfying $F_\alpha(X) = 1 + X F_\alpha(X)^\alpha$. -/
noncomputable def fussCatalanSeries (α : ℚ) : PowerSeries ℚ :=
  1 + PowerSeries.lagrangeSeries (PowerSeries.binomialSeries ℚ α) (by simp)

/-- Explicit unfolding formula for `fussCatalanSeries`. -/
theorem fussCatalanSeries_def (α : ℚ) :
    fussCatalanSeries α =
      1 + PowerSeries.lagrangeSeries (PowerSeries.binomialSeries ℚ α) (by simp) := rfl

/-- The formal $\beta$-th power $F_\alpha(X)^\beta := (1 + (F_\alpha(X) - 1))^\beta \in
\mathbb{Q}\llbracket X \rrbracket$. -/
noncomputable def fussCatalanSeriesPow (α β : ℚ) : PowerSeries ℚ :=
  (PowerSeries.binomialSeries ℚ β).subst (fussCatalanSeries α - 1)

/-- Explicit unfolding formula for `fussCatalanSeriesPow`. -/
theorem fussCatalanSeriesPow_def (α β : ℚ) :
    fussCatalanSeriesPow α β =
      (PowerSeries.binomialSeries ℚ β).subst (fussCatalanSeries α - 1) := rfl

/-- The two-parameter Fuss–Catalan coefficient
$C_{\alpha,\beta}(m) := \frac{\beta}{\alpha m + \beta} \binom{\alpha m + \beta}{m} \in
\mathbb{Q}$. -/
noncomputable def fussCatalanCoeff (α β : ℚ) (m : ℕ) : ℚ :=
  β / (α * (m : ℚ) + β) * Ring.choose (α * (m : ℚ) + β) m

/-- Explicit unfolding formula for `fussCatalanCoeff`. -/
theorem fussCatalanCoeff_def (α β : ℚ) (m : ℕ) :
    fussCatalanCoeff α β m = β / (α * (m : ℚ) + β) * Ring.choose (α * (m : ℚ) + β) m := rfl

private theorem fussCatalanSeries_sub_one (α : ℚ) :
    fussCatalanSeries α - 1 =
      PowerSeries.lagrangeSeries (PowerSeries.binomialSeries ℚ α) (by simp) := by
  rw [fussCatalanSeries_def, add_sub_cancel_left]

/-- The constant coefficient of $F_\alpha(X)$ is $1$. -/
@[simp, grind =]
theorem constantCoeff_fussCatalanSeries (α : ℚ) :
    PowerSeries.constantCoeff (fussCatalanSeries α) = 1 := by
  rw [fussCatalanSeries_def, map_add, map_one, PowerSeries.constantCoeff_lagrangeSeries, add_zero]

/-- The constant coefficient of $F_\alpha(X)^\beta$ is $1$. -/
@[simp, grind =]
theorem constantCoeff_fussCatalanSeriesPow (α β : ℚ) :
    PowerSeries.constantCoeff (fussCatalanSeriesPow α β) = 1 := by
  have h0 : MvPowerSeries.constantCoeff (fussCatalanSeries α - 1) = 0 := by
    change PowerSeries.constantCoeff (fussCatalanSeries α - 1) = 0
    rw [fussCatalanSeries_sub_one, PowerSeries.constantCoeff_lagrangeSeries]
  change MvPowerSeries.constantCoeff (fussCatalanSeriesPow α β) = 1
  rw [fussCatalanSeriesPow_def, PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0,
    PowerSeries.binomialSeries_constantCoeff, map_one]

/-- The Fuss–Catalan power series $F_\alpha(X)$ satisfies $F_\alpha = 1 + X F_\alpha^\alpha$. -/
theorem fussCatalanSeries_eq_one_add_X_mul_pow (α : ℚ) :
    fussCatalanSeries α = 1 + PowerSeries.X * fussCatalanSeriesPow α α := by
  rw [fussCatalanSeriesPow_def, fussCatalanSeries_sub_one,
    ← PowerSeries.lagrangeSeries_eq_X_mul_subst, fussCatalanSeries_def]

/-- A formal power series $F \in \mathbb{Q}\llbracket X \rrbracket$ equals $F_\alpha(X)$ if and
only if $F(0) = 1$ and $F = 1 + X \cdot (1 + (F - 1))^\alpha$. -/
theorem eq_fussCatalanSeries_iff (α : ℚ) {F : PowerSeries ℚ} :
    F = fussCatalanSeries α ↔
      PowerSeries.constantCoeff F = 1 ∧
        F = 1 + PowerSeries.X * (PowerSeries.binomialSeries ℚ α).subst (F - 1) := by
  refine ⟨fun h ↦ h ▸ ⟨constantCoeff_fussCatalanSeries α,
    fussCatalanSeries_eq_one_add_X_mul_pow α⟩, fun ⟨hF0, hFeq⟩ ↦ ?_⟩
  have hT0 : PowerSeries.constantCoeff (F - 1) = 0 := by rw [map_sub, hF0, map_one, sub_self]
  have hTeq : F - 1 = PowerSeries.X * (PowerSeries.binomialSeries ℚ α).subst (F - 1) := by
    conv_lhs => rw [hFeq]
    exact add_sub_cancel_left _ _
  have hlag := (PowerSeries.eq_lagrangeSeries_iff (PowerSeries.binomialSeries ℚ α) (by simp)).mpr
    ⟨hT0, hTeq⟩
  rw [fussCatalanSeries_def, ← hlag, add_sub_cancel]

private theorem mul_succ_choose_eq (r : ℚ) (k : ℕ) :
    ((k + 1 : ℕ) : ℚ) * Ring.choose r (k + 1) = r * Ring.choose (r - 1) k := by
  have h := Ring.choose_smul_choose r (by omega : 1 ≤ k + 1)
  rwa [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_one,
    Nat.add_sub_cancel] at h

private theorem derivative_binomialSeries (β : ℚ) :
    d⁄dX (PowerSeries.binomialSeries ℚ β) =
      PowerSeries.C β * PowerSeries.binomialSeries ℚ (β - 1) := by
  ext k
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.binomialSeries_coeff,
    PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, smul_eq_mul, mul_one, mul_comm,
    ← Nat.cast_succ, mul_succ_choose_eq]

private theorem binomialSeries_pow (α : ℚ) (m : ℕ) :
    (PowerSeries.binomialSeries ℚ α) ^ m = PowerSeries.binomialSeries ℚ (α * (m : ℚ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, ← PowerSeries.binomialSeries_add, Nat.cast_add, Nat.cast_one, mul_add,
      mul_one]

/-- Lagrange inversion formula $[X^{n+1}] F_\alpha(X)^\beta = \frac{\beta}{n + 1}
\binom{\alpha(n + 1) + \beta - 1}{n}$. -/
theorem coeff_succ_fussCatalanSeriesPow (α β : ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (fussCatalanSeriesPow α β) =
      β / ((n + 1 : ℕ) : ℚ) * Ring.choose (α * ((n + 1 : ℕ) : ℚ) + β - 1) n := by
  rw [fussCatalanSeriesPow_def, fussCatalanSeries_sub_one,
    PowerSeries.coeff_succ_subst_lagrangeSeries, derivative_binomialSeries, binomialSeries_pow,
    mul_assoc, ← PowerSeries.binomialSeries_add, PowerSeries.coeff_C_mul,
    PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, Algebra.algebraMap_self,
    RingHom.id_apply]
  have harg : β - 1 + α * ((n + 1 : ℕ) : ℚ) = α * ((n + 1 : ℕ) : ℚ) + β - 1 := by ring
  rw [harg, Nat.cast_add, Nat.cast_one]; ring

/-- At $m = 0$, $C_{\alpha,\beta}(0) = 1$ whenever $\beta \ne 0$. -/
theorem fussCatalanCoeff_zero {α β : ℚ} (hβ : β ≠ 0) : fussCatalanCoeff α β 0 = 1 := by
  rw [fussCatalanCoeff_def, Nat.cast_zero, mul_zero, zero_add, div_self hβ,
    Ring.choose_zero_right, mul_one]

/-- Whenever $\beta \ne 0$ and $\alpha m + \beta \ne 0$, $[X^m] F_\alpha(X)^\beta =
C_{\alpha,\beta}(m)$. -/
theorem coeff_fussCatalanSeriesPow_of_ne_zero {α β : ℚ} {m : ℕ} (hβ : β ≠ 0)
    (hden : α * (m : ℚ) + β ≠ 0) :
    PowerSeries.coeff m (fussCatalanSeriesPow α β) = fussCatalanCoeff α β m := by
  cases m with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_fussCatalanSeriesPow,
      fussCatalanCoeff_zero hβ]
  | succ n =>
    rw [coeff_succ_fussCatalanSeriesPow, fussCatalanCoeff_def]
    have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hch := mul_succ_choose_eq (α * ((n + 1 : ℕ) : ℚ) + β) n
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hn hden]
    linear_combination β * hch.symm

/-- For $\alpha \ge 0$ and $\beta > 0$, $[X^m] F_\alpha(X)^\beta = C_{\alpha,\beta}(m)$. -/
theorem coeff_fussCatalanSeriesPow {α β : ℚ} (hα : 0 ≤ α) (hβ : 0 < β) (m : ℕ) :
    PowerSeries.coeff m (fussCatalanSeriesPow α β) = fussCatalanCoeff α β m :=
  coeff_fussCatalanSeriesPow_of_ne_zero hβ.ne' (by positivity)

/-- When $\alpha m + \beta = K > 0$ with $K \in \mathbb{N}$, $C_{\alpha,\beta}(m) =
\frac{\beta}{K} \binom{K}{m}$. -/
theorem fussCatalanCoeff_eq_nat_choose {α β : ℚ} {m K : ℕ} (hK : 0 < K)
    (harg : α * (m : ℚ) + β = (K : ℚ)) :
    fussCatalanCoeff α β m = β / (K : ℚ) * (K.choose m : ℚ) := by
  have hKne : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  apply mul_left_cancel₀ hKne
  rw [fussCatalanCoeff_def, harg, Ring.choose_natCast, ← mul_assoc, mul_div_cancel₀ _ hKne]

/-- For $a, m \in \mathbb{N}$ and $\beta = 1$, $C_{a, 1}(m)$ recovers `Nat.raneyCatalan a m`. -/
theorem fussCatalanCoeff_nat_one (a m : ℕ) :
    fussCatalanCoeff (a : ℚ) 1 m = (Nat.raneyCatalan a m : ℚ) := by
  have harg : (a : ℚ) * (m : ℚ) + 1 = ((a * m + 1 : ℕ) : ℚ) := by push_cast; rfl
  rw [fussCatalanCoeff_eq_nat_choose (Nat.succ_pos (a * m)) harg]
  have hKne : ((a * m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hmul : ((a * m + 1 : ℕ) : ℚ) * (Nat.raneyCatalan a m : ℚ) =
      ((a * m + 1).choose m : ℚ) := by exact_mod_cast Nat.mul_raneyCatalan_eq_choose a m
  apply mul_left_cancel₀ hKne
  rw [← mul_assoc, mul_div_cancel₀ _ hKne, one_mul, hmul]

/-! ### Formal exponential and logarithm substitution identities -/

/-- Over any commutative $\mathbb{Q}$-algebra $R$, if $f(0) = 0$, then $\exp(f) \exp(-f) = 1$. -/
theorem exp_subst_mul_neg {R : Type*} [CommRing R] [Algebra ℚ R] {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) :
    (PowerSeries.exp R).subst f * (PowerSeries.exp R).subst (-f) = 1 := by
  have : HasUniqueDiv R := .of_module_rat R
  have hnf_c : PowerSeries.constantCoeff (-f) = 0 := by simp [hf]
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [Derivation.leibniz, PowerSeries.derivative_one,
      PowerSeries.derivative_subst (.of_constantCoeff_zero' hf),
      PowerSeries.derivative_subst (.of_constantCoeff_zero' hnf_c),
      PowerSeries.derivative_exp, map_neg, smul_eq_mul, smul_eq_mul]; ring
  · rw [map_mul, map_one]
    change MvPowerSeries.constantCoeff ((PowerSeries.exp R).subst f) *
      MvPowerSeries.constantCoeff ((PowerSeries.exp R).subst (-f)) = 1
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero (a := f) hf,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero (a := -f) hnf_c,
      PowerSeries.constantCoeff_exp, map_one, mul_one]

/-- Over any commutative $\mathbb{Q}$-algebra $R$, if $f(0) = g(0) = 0$, then
$\exp(f + g) = \exp(f) \exp(g)$. -/
theorem exp_subst_add {R : Type*} [CommRing R] [Algebra ℚ R] {f g : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    (PowerSeries.exp R).subst (f + g) =
      (PowerSeries.exp R).subst f * (PowerSeries.exp R).subst g := by
  have : HasUniqueDiv R := .of_module_rat R
  have hfg_c : PowerSeries.constantCoeff (f + g) = 0 := by rw [map_add, hf, hg, add_zero]
  have hnf_c : PowerSeries.constantCoeff (-f) = 0 := by simp [hf]
  have hng_c : PowerSeries.constantCoeff (-g) = 0 := by simp [hg]
  have hunit :
      (PowerSeries.exp R).subst (f + g) *
        ((PowerSeries.exp R).subst (-f) * (PowerSeries.exp R).subst (-g)) = 1 := by
    refine PowerSeries.derivative.ext ?_ ?_
    · rw [Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_one,
        PowerSeries.derivative_subst (.of_constantCoeff_zero' hfg_c),
        PowerSeries.derivative_subst (.of_constantCoeff_zero' hnf_c),
        PowerSeries.derivative_subst (.of_constantCoeff_zero' hng_c),
        PowerSeries.derivative_exp, map_add, map_neg, map_neg, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]; ring
    · rw [map_mul, map_mul, map_one]
      change MvPowerSeries.constantCoeff ((PowerSeries.exp R).subst (f + g)) *
        (MvPowerSeries.constantCoeff ((PowerSeries.exp R).subst (-f)) *
          MvPowerSeries.constantCoeff ((PowerSeries.exp R).subst (-g))) = 1
      rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero (a := f + g) hfg_c,
        PowerSeries.constantCoeff_subst_of_constantCoeff_zero (a := -f) hnf_c,
        PowerSeries.constantCoeff_subst_of_constantCoeff_zero (a := -g) hng_c,
        PowerSeries.constantCoeff_exp, map_one, mul_one, mul_one]
  calc
    (PowerSeries.exp R).subst (f + g)
      = ((PowerSeries.exp R).subst (f + g) *
          ((PowerSeries.exp R).subst (-f) * (PowerSeries.exp R).subst (-g))) *
          ((PowerSeries.exp R).subst f * (PowerSeries.exp R).subst g) := by
        conv_lhs => rw [← mul_one ((PowerSeries.exp R).subst (f + g)), ← exp_subst_mul_neg hf,
          ← mul_one (_ * _), ← exp_subst_mul_neg hg]
        ring
    _ = (PowerSeries.exp R).subst f * (PowerSeries.exp R).subst g := by rw [hunit, one_mul]

/-- Over any commutative $\mathbb{Q}$-algebra $R$, if $W(0) = 1$, then $\exp(\log(W)) = W$. -/
theorem exp_subst_logOf {R : Type*} [CommRing R] [Algebra ℚ R] {W : PowerSeries R}
    (hW : PowerSeries.constantCoeff W = 1) :
    (PowerSeries.exp R).subst (PowerSeries.logOf W) = W := by
  have hws : PowerSeries.HasSubst (W - 1) :=
    .of_constantCoeff_zero' (by rw [map_sub, hW, map_one, sub_self])
  rw [PowerSeries.logOf_eq, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hws,
    PowerSeries.subst_exp_log R, ← PowerSeries.coe_substAlgHom hws, map_add, map_one,
    PowerSeries.substAlgHom_X, add_sub_cancel]

private theorem exp_subst_sum {R ι : Type*} [CommRing R] [Algebra ℚ R] (s : Finset ι)
    (g : ι → PowerSeries R) (hg : ∀ i ∈ s, PowerSeries.constantCoeff (g i) = 0) :
    (PowerSeries.exp R).subst (∑ i ∈ s, g i) = ∏ i ∈ s, (PowerSeries.exp R).subst (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, PowerSeries.subst_zero_eq_C_constantCoeff,
      PowerSeries.constantCoeff_exp, map_one]; rfl
  | insert a s ha ih =>
    have hsum0 : PowerSeries.constantCoeff (∑ i ∈ s, g i) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, exp_subst_add (hg a (Finset.mem_insert_self a s)) hsum0,
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)), Finset.prod_insert ha]

/-! ### Partition part indexing, centralizers, and computable enumeration -/

/-- The parts of an integer partition $\mu \vdash q$ sorted in nonincreasing order. -/
def partList {q : ℕ} (μ : Nat.Partition q) : List ℕ := μ.parts.sort (· ≥ ·)

/-- Explicit unfolding formula for `partList`. -/
theorem partList_def {q : ℕ} (μ : Nat.Partition q) : partList μ = μ.parts.sort (· ≥ ·) := rfl

/-- The number of parts $\ell(\mu)$ of an integer partition $\mu \vdash q$. -/
def partLen {q : ℕ} (μ : Nat.Partition q) : ℕ := (partList μ).length

/-- Explicit unfolding formula for `partLen`. -/
theorem partLen_def {q : ℕ} (μ : Nat.Partition q) : partLen μ = (partList μ).length := rfl

/-- The $j$-th nonincreasing part $\lambda_j$ of $\mu \vdash q$, for $j \in \mathrm{Fin}(\ell)$. -/
def partGet {q : ℕ} (μ : Nat.Partition q) (j : Fin (partLen μ)) : ℕ := (partList μ).get j

/-- Explicit unfolding formula for `partGet`. -/
theorem partGet_def {q : ℕ} (μ : Nat.Partition q) (j : Fin (partLen μ)) :
    partGet μ j = (partList μ).get j := rfl

/-- The multiplicity $m_r(\mu)$ of a part size $r \in \mathbb{N}$ in $\mu \vdash q$. -/
def partMult {q : ℕ} (μ : Nat.Partition q) (r : ℕ) : ℕ := μ.parts.count r

/-- Explicit unfolding formula for `partMult`. -/
theorem partMult_def {q : ℕ} (μ : Nat.Partition q) (r : ℕ) : partMult μ r = μ.parts.count r := rfl

/-- The product $\prod_{r=1}^q m_r(\mu)!$ of part-multiplicity factorials of $\mu \vdash q$. -/
def partMultFactProd {q : ℕ} (μ : Nat.Partition q) : ℕ :=
  ∏ r ∈ Finset.Icc 1 q, (partMult μ r).factorial

/-- Explicit unfolding formula for `partMultFactProd`. -/
theorem partMultFactProd_def {q : ℕ} (μ : Nat.Partition q) :
    partMultFactProd μ = ∏ r ∈ Finset.Icc 1 q, (partMult μ r).factorial := rfl

/-- The centralizer size $z_\mu := \prod_{r=1}^q r^{m_r(\mu)} m_r(\mu)!$ of $\mu \vdash q$. -/
def centralizerZ {q : ℕ} (μ : Nat.Partition q) : ℕ :=
  ∏ r ∈ Finset.Icc 1 q, r ^ (partMult μ r) * (partMult μ r).factorial

/-- Explicit unfolding formula for `centralizerZ`. -/
theorem centralizerZ_def {q : ℕ} (μ : Nat.Partition q) :
    centralizerZ μ = ∏ r ∈ Finset.Icc 1 q, r ^ (partMult μ r) * (partMult μ r).factorial := rfl

/-- The length `partLen μ` equals the multiset cardinality `μ.parts.card`. -/
theorem partLen_eq_card_parts {q : ℕ} (μ : Nat.Partition q) : partLen μ = μ.parts.card :=
  Multiset.length_sort (· ≥ ·)

/-- Any partition of a positive integer $q > 0$ has at least one part. -/
theorem partLen_pos {q : ℕ} (hq : 0 < q) (μ : Nat.Partition q) : 0 < partLen μ := by
  rw [partLen_eq_card_parts, Multiset.card_pos]
  intro h0; have hsum := μ.parts_sum; rw [h0, Multiset.sum_zero] at hsum; omega

/-- Every part $\lambda_j$ of $\mu \vdash q$ satisfies $1 \le \lambda_j$. -/
theorem one_le_partGet {q : ℕ} (μ : Nat.Partition q) (j : Fin (partLen μ)) :
    1 ≤ partGet μ j :=
  μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.get_mem (partList μ) j))

/-- Every part $\lambda_j$ of $\mu \vdash q$ satisfies $\lambda_j \le q$. -/
theorem partGet_le {q : ℕ} (μ : Nat.Partition q) (j : Fin (partLen μ)) :
    partGet μ j ≤ q :=
  Nat.Partition.le_of_mem_parts ((Multiset.mem_sort (· ≥ ·)).mp (List.get_mem (partList μ) j))

private theorem fin_prod_list_get {M : Type*} [CommMonoid M] (l : List ℕ) (f : ℕ → M) :
    (∏ j : Fin l.length, f (l.get j)) = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    change (∏ j : Fin (tl.length + 1), f ((a :: tl).get j)) = (List.map f (a :: tl)).prod
    rw [Fin.prod_univ_succ, List.map_cons, List.prod_cons, ← ih]; rfl

private theorem fin_sum_list_get {M : Type*} [AddCommMonoid M] (l : List ℕ) (f : ℕ → M) :
    (∑ j : Fin l.length, f (l.get j)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    change (∑ j : Fin (tl.length + 1), f ((a :: tl).get j)) = (List.map f (a :: tl)).sum
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]; rfl

/-- The indexed parts of $\mu \vdash q$ sum to $q$. -/
theorem sum_partGet_eq {q : ℕ} (μ : Nat.Partition q) :
    ∑ j : Fin (partLen μ), partGet μ j = q := by
  have hlist : ∑ j : Fin (partLen μ), partGet μ j = ((partList μ).map id).sum :=
    fin_sum_list_get (partList μ) id
  rw [hlist, List.map_id, ← Multiset.sum_coe, partList_def, Multiset.sort_eq, μ.parts_sum]

/-- Grouping a product over the indexed parts of $\mu \vdash q$ by part size yields
$\prod_{r=1}^q f(r)^{m_r(\mu)}$. -/
theorem prod_partGet_eq {M : Type*} [CommMonoid M] {q : ℕ} (μ : Nat.Partition q) (f : ℕ → M) :
    ∏ j : Fin (partLen μ), f (partGet μ j) = ∏ r ∈ Finset.Icc 1 q, f r ^ partMult μ r := by
  have hlist : ∏ j : Fin (partLen μ), f (partGet μ j) = ((partList μ).map f).prod :=
    fin_prod_list_get (partList μ) f
  rw [hlist, ← Multiset.prod_coe, ← Multiset.map_coe, partList_def, Multiset.sort_eq,
    Finset.prod_multiset_map_count]
  refine Finset.prod_subset (fun r hr ↦ ?_) (fun r _ hr ↦ ?_)
  · rw [Multiset.mem_toFinset] at hr
    exact Finset.mem_Icc.mpr ⟨μ.parts_pos hr, Nat.Partition.le_of_mem_parts hr⟩
  · rw [Multiset.mem_toFinset] at hr; rw [Multiset.count_eq_zero_of_notMem hr, pow_zero]

private theorem list_count_eq_sum_ite (l : List ℕ) (r : ℕ) :
    l.count r = (l.map (fun x ↦ if x = r then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.count_cons, List.map_cons, List.sum_cons, ih]
    by_cases h : a = r <;> simp [h, add_comm]

/-- The multiplicity $m_r(\mu)$ equals the number of indices $j \in \mathrm{Fin}(\ell(\mu))$ with
$\lambda_j = r$. -/
theorem partMult_eq_card_filter {q : ℕ} (μ : Nat.Partition q) (r : ℕ) :
    partMult μ r = (Finset.univ.filter (fun j : Fin (partLen μ) ↦ partGet μ j = r)).card := by
  rw [partMult_def, ← Multiset.sort_eq μ.parts (· ≥ ·), Multiset.coe_count, ← partList_def,
    list_count_eq_sum_ite, Finset.card_filter]
  exact (fin_sum_list_get (partList μ) (fun x ↦ if x = r then 1 else 0)).symm

/-- The product of multiplicity factorials `partMultFactProd μ` is strictly positive. -/
theorem partMultFactProd_pos {q : ℕ} (μ : Nat.Partition q) : 0 < partMultFactProd μ :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- The centralizer size $z_\mu$ is strictly positive for every partition $\mu \vdash q$. -/
theorem centralizerZ_pos {q : ℕ} (μ : Nat.Partition q) : 0 < centralizerZ μ :=
  Finset.prod_pos fun _ hr ↦ mul_pos (Nat.pow_pos (Finset.mem_Icc.mp hr).1) (Nat.factorial_pos _)

/-- Factorization
$z_\mu = \bigl(\prod_{j=1}^{\ell(\mu)} \lambda_j\bigr) \prod_{r=1}^q m_r(\mu)!$. -/
theorem centralizerZ_eq_prod_partGet_mul_partMultFactProd {q : ℕ} (μ : Nat.Partition q) :
    centralizerZ μ = (∏ j : Fin (partLen μ), partGet μ j) * partMultFactProd μ := by
  rw [centralizerZ_def, Finset.prod_mul_distrib, ← prod_partGet_eq μ (fun r ↦ r),
    partMultFactProd_def]

/-- For $(3) \vdash 3$, the centralizer size $z_{(3)}$ equals $3$. -/
theorem centralizerZ_three_single : centralizerZ (Nat.Partition.ofSums 3 {3} rfl) = 3 := by decide

/-- For $(2, 1) \vdash 3$, the centralizer size $z_{(2,1)}$ equals $2$. -/
theorem centralizerZ_three_two_one :
    centralizerZ (Nat.Partition.ofSums 3 {2, 1} rfl) = 2 := by decide

/-- For $(1, 1, 1) \vdash 3$, the centralizer size $z_{(1,1,1)}$ equals $6$. -/
theorem centralizerZ_three_ones :
    centralizerZ (Nat.Partition.ofSums 3 {1, 1, 1} rfl) = 6 := by decide

/-- Structural-recursion helper enumerating nonincreasing lists of parts in $\{1, \dots, b\}$
whose sum equals `rem` whenever `rem + b ≤ fuel`. -/
def sortedPartitionsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, _ => [[]]
  | _, _ + 1, 0 => []
  | 0, _ + 1, _ + 1 => []
  | fuel + 1, rem + 1, b + 1 =>
    (if b + 1 ≤ rem + 1 then
      (sortedPartitionsFuel fuel (rem + 1 - (b + 1)) (b + 1)).map ((b + 1) :: ·)
    else []) ++ sortedPartitionsFuel fuel (rem + 1) b

/-- Recursive helper enumerating all nonincreasing lists of positive integers in
$\{1, \dots, \mathrm{bound}\}$ whose sum equals `rem`. -/
def sortedPartitionsAux (rem bound : ℕ) : List (List ℕ) :=
  sortedPartitionsFuel (rem + bound) rem bound

/-- Computable list of all partitions of $q$ represented as nonincreasing lists of positive parts,
ordered from largest leading part down to all ones. -/
def sortedPartitions (q : ℕ) : List (List ℕ) := sortedPartitionsAux q q

/-- Explicit unfolding formula for `sortedPartitions`. -/
theorem sortedPartitions_def (q : ℕ) : sortedPartitions q = sortedPartitionsAux q q := rfl

private theorem mem_sortedPartitionsFuel_iff (fuel rem b : ℕ) (hfuel : rem + b ≤ fuel)
    (l : List ℕ) :
    l ∈ sortedPartitionsFuel fuel rem b ↔
      l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 1 ≤ x ∧ x ≤ b) ∧ l.sum = rem := by
  induction fuel generalizing rem b l with
  | zero =>
    obtain rfl : rem = 0 := by omega
    simp only [sortedPartitionsFuel, List.mem_singleton]
    refine ⟨fun h ↦ h ▸ ⟨List.Pairwise.nil, by simp, rfl⟩, fun ⟨_, hpos, hsum⟩ ↦ ?_⟩
    cases l with
    | nil => rfl
    | cons a tl => have := (hpos a List.mem_cons_self).1; rw [List.sum_cons] at hsum; omega
  | succ fuel ih =>
    cases rem with
    | zero =>
      simp only [sortedPartitionsFuel, List.mem_singleton]
      refine ⟨fun h ↦ h ▸ ⟨List.Pairwise.nil, by simp, rfl⟩, fun ⟨_, hpos, hsum⟩ ↦ ?_⟩
      cases l with
      | nil => rfl
      | cons a tl => have := (hpos a List.mem_cons_self).1; rw [List.sum_cons] at hsum; omega
    | succ rem =>
      cases b with
      | zero =>
        simp only [sortedPartitionsFuel, List.not_mem_nil, false_iff, not_and]
        intro _ hpos hsum
        cases l with
        | nil => simp at hsum
        | cons a tl => have := hpos a List.mem_cons_self; omega
      | succ b =>
        simp only [sortedPartitionsFuel, List.mem_append]
        constructor
        · rintro (hleft | hright)
          · split_ifs at hleft with hle
            · rcases List.mem_map.mp hleft with ⟨tl, htl, rfl⟩
              rcases (ih (rem + 1 - (b + 1)) (b + 1) (by omega) tl).mp htl with
                ⟨hpw, hbounds, hsum⟩
              refine ⟨List.pairwise_cons.mpr ⟨fun y hy ↦ (hbounds y hy).2, hpw⟩, ?_,
                by rw [List.sum_cons, hsum]; omega⟩
              intro x hx; rcases List.mem_cons.mp hx with rfl | hxtl; · omega
              exact hbounds x hxtl
            · simp at hleft
          · rcases (ih (rem + 1) b (by omega) l).mp hright with ⟨hpw, hbounds, hsum⟩
            exact ⟨hpw, fun x hx ↦ ⟨(hbounds x hx).1, by have := (hbounds x hx).2; omega⟩, hsum⟩
        · rintro ⟨hpw, hbounds, hsum⟩
          cases l with
          | nil => simp at hsum
          | cons a tl =>
            rcases List.pairwise_cons.mp hpw with ⟨ha_ge, hpw_tl⟩
            have ha_b := hbounds a List.mem_cons_self
            rcases eq_or_lt_of_le ha_b.2 with ha_eq | ha_lt
            · left; subst ha_eq
              have hle : b + 1 ≤ rem + 1 := by rw [List.sum_cons] at hsum; omega
              rw [ite_eq_left hle, List.mem_map]
              refine ⟨tl, (ih (rem + 1 - (b + 1)) (b + 1) (by omega) tl).mpr
                ⟨hpw_tl, fun x hx ↦ hbounds x (List.mem_cons_of_mem (b + 1) hx),
                  by rw [List.sum_cons] at hsum; omega⟩, rfl⟩
            · right
              refine (ih (rem + 1) b (by omega) (a :: tl)).mpr
                ⟨List.pairwise_cons.mpr ⟨ha_ge, hpw_tl⟩, fun x hx ↦ ?_, hsum⟩
              rcases List.mem_cons.mp hx with rfl | hxtl
              · exact ⟨ha_b.1, by omega⟩
              · have := ha_ge x hxtl; exact ⟨(hbounds x hx).1, by omega⟩

private theorem nodup_sortedPartitionsFuel (fuel rem b : ℕ) (hfuel : rem + b ≤ fuel) :
    (sortedPartitionsFuel fuel rem b).Nodup := by
  induction fuel generalizing rem b with
  | zero =>
    obtain rfl : rem = 0 := by omega
    exact List.nodup_singleton []
  | succ fuel ih =>
    cases rem with
    | zero => exact List.nodup_singleton []
    | succ rem =>
      cases b with
      | zero => exact List.Pairwise.nil
      | succ b =>
        simp only [sortedPartitionsFuel, List.nodup_append]
        refine ⟨?_, ih (rem + 1) b (by omega), fun l₁ hl₁ l₂ hl₂ h_eq ↦ ?_⟩
        · split_ifs with hle
          · exact (ih (rem + 1 - (b + 1)) (b + 1) (by omega)).map (List.cons_injective (a := b + 1))
          · exact List.Pairwise.nil
        · subst h_eq; split_ifs at hl₁ with hle
          · rcases List.mem_map.mp hl₁ with ⟨tl, _, rfl⟩
            have h₂ := ((mem_sortedPartitionsFuel_iff fuel (rem + 1) b (by omega)
              ((b + 1) :: tl)).mp hl₂).2.1 (b + 1) List.mem_cons_self
            omega
          · simp at hl₁

/-- The computable enumeration `sortedPartitions q` contains no duplicate part lists. -/
theorem nodup_sortedPartitions (q : ℕ) : (sortedPartitions q).Nodup :=
  nodup_sortedPartitionsFuel (q + q) q q (le_refl _)

/-- A list $l$ belongs to `sortedPartitions q` if and only if $l$ is nonincreasing, consists of
positive parts, and sums to $q$. -/
theorem mem_sortedPartitions_iff (q : ℕ) (l : List ℕ) :
    l ∈ sortedPartitions q ↔ l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum = q := by
  rw [sortedPartitions_def, sortedPartitionsAux,
    mem_sortedPartitionsFuel_iff (q + q) q q (le_refl _) l]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hb, hs⟩ ↦ ⟨fun x hx ↦ (hb x hx).1, hs⟩,
    fun ⟨hp, hs⟩ ↦ ⟨fun x hx ↦ ⟨hp x hx, hs ▸ List.le_sum_of_mem hx⟩, hs⟩⟩

/-- Explicit check of `sortedPartitions 3 = [[3], [2, 1], [1, 1, 1]]`. -/
theorem sortedPartitions_three : sortedPartitions 3 = [[3], [2, 1], [1, 1, 1]] := rfl

private theorem partList_injective (q : ℕ) : Function.Injective (partList (q := q)) := by
  intro μ₁ μ₂ h; ext1
  rw [← Multiset.sort_eq μ₁.parts (· ≥ ·), ← Multiset.sort_eq μ₂.parts (· ≥ ·)]
  exact congrArg Multiset.ofList h

/-- Reindexing any sum over `μ : Nat.Partition q` that factors through `partList μ` into an
executable list sum over `sortedPartitions q`. -/
theorem sum_partition_eq_sum_sortedPartitions {M : Type*} [AddCommMonoid M] (q : ℕ)
    (f : List ℕ → M) :
    (∑ μ : Nat.Partition q, f (partList μ)) = ((sortedPartitions q).map f).sum := by
  have himg :
      (Finset.univ : Finset (Nat.Partition q)).map ⟨partList, partList_injective q⟩ =
        (sortedPartitions q).toFinset := by
    ext l
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
      List.mem_toFinset, mem_sortedPartitions_iff]
    refine ⟨?_, fun ⟨hpw, hpos, hsum⟩ ↦ ?_⟩
    · rintro ⟨μ, rfl⟩
      refine ⟨Multiset.pairwise_sort _ _, fun x hx ↦ ?_, ?_⟩
      · rw [partList_def, Multiset.mem_sort] at hx; exact μ.parts_pos hx
      · rw [← Multiset.sum_coe, partList_def, Multiset.sort_eq, μ.parts_sum]
    · let μ : Nat.Partition q :=
        ⟨↑l, fun hx ↦ hpos _ (Multiset.mem_coe.mp hx), by rw [Multiset.sum_coe, hsum]⟩
      have hperm : (partList μ).Perm l := by
        rw [← Multiset.coe_eq_coe, partList_def, Multiset.sort_eq]
      exact ⟨μ, hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hpw⟩
  have hmap := Finset.sum_map (Finset.univ : Finset (Nat.Partition q))
    ⟨partList, partList_injective q⟩ f
  rw [himg, List.sum_toFinset f (nodup_sortedPartitions q)] at hmap
  exact hmap.symm

/-! ### Shifted integer-sum tuple finset -/

/-- The finset of $\ell$-tuples $v : \mathrm{Fin}(\ell) \to \mathbb{N}$ summing to $m \in
\mathbb{Z}$ (empty when $m < 0$). -/
def tupleSumInt (ℓ : ℕ) (m : ℤ) : Finset (Fin ℓ → ℕ) :=
  if m < 0 then ∅ else Finset.Nat.antidiagonalTuple ℓ m.toNat

/-- Explicit unfolding formula for `tupleSumInt`. -/
theorem tupleSumInt_def (ℓ : ℕ) (m : ℤ) :
    tupleSumInt ℓ m = if m < 0 then ∅ else Finset.Nat.antidiagonalTuple ℓ m.toNat := rfl

/-- Membership characterization: $v \in \mathrm{tupleSumInt}(\ell, m)$ iff $\sum_j v_j = m$. -/
@[simp, grind =]
theorem mem_tupleSumInt {ℓ : ℕ} {m : ℤ} {v : Fin ℓ → ℕ} :
    v ∈ tupleSumInt ℓ m ↔ ∑ j : Fin ℓ, (v j : ℤ) = m := by
  rw [tupleSumInt_def]; split_ifs with hm
  · simp only [Finset.notMem_empty, false_iff]
    have hnonneg : 0 ≤ ∑ j : Fin ℓ, (v j : ℤ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    omega
  · rw [Finset.Nat.mem_antidiagonalTuple, ← Nat.cast_inj (R := ℤ), Nat.cast_sum,
      Int.toNat_of_nonneg (not_lt.mp hm)]

/-! ### Exponential partition expansion -/

private theorem coeff_exp_subst_C_mul_X_pow {R : Type*} [CommRing R] [Algebra ℚ R] (c : R)
    {r : ℕ} (hr : r ≠ 0) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp R).subst (PowerSeries.C c * PowerSeries.X ^ r)) =
      if r ∣ n then c ^ (n / r) * algebraMap ℚ R (1 / ((n / r).factorial : ℚ)) else 0 := by
  have heq : (PowerSeries.exp R).subst (PowerSeries.C c * PowerSeries.X ^ r) =
      (PowerSeries.rescale c (PowerSeries.exp R)).subst (PowerSeries.X ^ r) := by
    rw [PowerSeries.rescale_eq_subst,
      PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' c) (.X_pow hr),
      PowerSeries.subst_smul (.X_pow hr), PowerSeries.subst_X (.X_pow hr),
      PowerSeries.smul_eq_C_mul]
  rw [heq, PowerSeries.coeff_subst_X_pow hr, Algebra.algebraMap_self, RingHom.id_apply,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]

private theorem exists_partition_of_dvd_finsuppAntidiag {q : ℕ} {l : ℕ →₀ ℕ}
    (hl : l ∈ (Finset.Icc 1 q).finsuppAntidiag q) (hdvd : ∀ r ∈ Finset.Icc 1 q, r ∣ l r) :
    ∃ μ : Nat.Partition q, μ.toFinsuppAntidiag = l := by
  rcases Finset.mem_finsuppAntidiag.mp hl with ⟨hl_sum, hl_supp⟩
  let s : Multiset ℕ := ∑ r ∈ Finset.Icc 1 q, Multiset.replicate (l r / r) r
  have hcount : ∀ m : ℕ, s.count m = if m ∈ Finset.Icc 1 q then l m / m else 0 := fun m ↦ by
    let cntHom : Multiset ℕ →+ ℕ :=
      ⟨⟨Multiset.count m, Multiset.count_zero m⟩, Multiset.count_add m⟩
    have hhom : s.count m = ∑ r ∈ Finset.Icc 1 q, (Multiset.replicate (l r / r) r).count m :=
      map_sum cntHom _ _
    rw [hhom]; simp_rw [Multiset.count_replicate]
    exact Finset.sum_ite_eq' (Finset.Icc 1 q) m (fun r ↦ l r / r)
  have hs_pos : ∀ {x}, x ∈ s → 0 < x := by
    intro x hx; by_contra hx0; obtain rfl : x = 0 := by omega
    have hc := Multiset.count_pos.mpr hx; rw [hcount 0] at hc; simp at hc
  have hs_sum : s.sum = q := by
    change Multiset.sumAddMonoidHom s = q; rw [map_sum]
    refine (Finset.sum_congr rfl fun r hr ↦ ?_).trans hl_sum
    change (Multiset.replicate (l r / r) r).sum = l r
    rw [Multiset.sum_replicate, smul_eq_mul, Nat.div_mul_cancel (hdvd r hr)]
  refine ⟨⟨s, hs_pos, hs_sum⟩, ?_⟩
  ext m; change s.count m * m = l m; rw [hcount m]; split_ifs with hm
  · exact Nat.div_mul_cancel (hdvd m hm)
  · rw [zero_mul]; by_contra hne
    exact hm (hl_supp (Finsupp.mem_support_iff.mpr (Ne.symm hne)))

/-- **Exponential partition expansion.** Over any commutative $\mathbb{Q}$-algebra $R$,
$[X^q] \exp\bigl(\varepsilon \sum_{r=1}^q B_r X^r\bigr) =
\sum_{\mu \vdash q} \frac{\varepsilon^{\ell(\mu)}}{\prod_{r=1}^q m_r(\mu)!}
\prod_{j=1}^{\ell(\mu)} B_{\lambda_j}$. -/
theorem coeff_exp_sum_eq_sum_partitions {R : Type*} [CommRing R] [Algebra ℚ R] (q : ℕ) (ε : R)
    (B : ℕ → R) :
    PowerSeries.coeff q
        ((PowerSeries.exp R).subst
          (ε • ∑ r ∈ Finset.Icc 1 q, PowerSeries.C (B r) * PowerSeries.X ^ r)) =
      ∑ μ : Nat.Partition q,
        algebraMap ℚ R (1 / (partMultFactProd μ : ℚ)) * ε ^ (partLen μ) *
          ∏ j : Fin (partLen μ), B (partGet μ j) := by
  have hsmul : (ε • ∑ r ∈ Finset.Icc 1 q, PowerSeries.C (B r) * PowerSeries.X ^ r) =
      ∑ r ∈ Finset.Icc 1 q, PowerSeries.C (ε * B r) * PowerSeries.X ^ r := by
    rw [PowerSeries.smul_eq_C_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_assoc, ← map_mul]
  have hc0 : ∀ r ∈ Finset.Icc 1 q,
      PowerSeries.constantCoeff (PowerSeries.C (ε * B r) * PowerSeries.X ^ r) = 0 :=
    fun _ hr ↦ by simp [Nat.ne_of_gt (Finset.mem_Icc.mp hr).1]
  rw [hsmul, exp_subst_sum (Finset.Icc 1 q) _ hc0, PowerSeries.coeff_prod]
  let emb : Nat.Partition q ↪ (ℕ →₀ ℕ) :=
    ⟨Nat.Partition.toFinsuppAntidiag, Nat.Partition.toFinsuppAntidiag_injective q⟩
  have hsub : (Finset.univ : Finset (Nat.Partition q)).map emb ⊆
      (Finset.Icc 1 q).finsuppAntidiag q := by
    intro l hl; rcases Finset.mem_map.mp hl with ⟨μ, _, rfl⟩
    exact μ.toFinsuppAntidiag_mem_finsuppAntidiag
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hfactors :
        (∏ r ∈ Finset.Icc 1 q,
          PowerSeries.coeff (emb μ r)
            ((PowerSeries.exp R).subst (PowerSeries.C (ε * B r) * PowerSeries.X ^ r))) =
          ∏ r ∈ Finset.Icc 1 q,
            ((ε * B r) ^ partMult μ r * algebraMap ℚ R (1 / ((partMult μ r).factorial : ℚ))) := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hr_pos : 0 < r := (Finset.mem_Icc.mp hr).1
      change PowerSeries.coeff (partMult μ r * r) _ = _
      rw [coeff_exp_subst_C_mul_X_pow (ε * B r) hr_pos.ne',
        ite_eq_left (dvd_mul_left r (partMult μ r)), Nat.mul_div_cancel _ hr_pos]
    have hpow : ∏ r ∈ Finset.Icc 1 q, (ε * B r) ^ partMult μ r =
        ε ^ partLen μ * ∏ j : Fin (partLen μ), B (partGet μ j) := by
      rw [← prod_partGet_eq μ (fun r ↦ ε * B r), Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have hfac : (∏ r ∈ Finset.Icc 1 q, algebraMap ℚ R (1 / ((partMult μ r).factorial : ℚ))) =
        algebraMap ℚ R (1 / (partMultFactProd μ : ℚ)) := by
      rw [← map_prod, Finset.prod_div_distrib, Finset.prod_const_one, partMultFactProd_def,
        Nat.cast_prod]
    rw [hfactors, Finset.prod_mul_distrib, hpow, hfac]; ring
  · intro l hl hnotmem
    by_cases hdvd : ∀ r ∈ Finset.Icc 1 q, r ∣ l r
    · obtain ⟨μ, rfl⟩ := exists_partition_of_dvd_finsuppAntidiag hl hdvd
      exact False.elim (hnotmem (Finset.mem_map.mpr ⟨μ, Finset.mem_univ μ, rfl⟩))
    · push Not at hdvd; rcases hdvd with ⟨r₀, hr₀, hndvd⟩
      refine Finset.prod_eq_zero hr₀ ?_
      rw [coeff_exp_subst_C_mul_X_pow (ε * B r₀) (Nat.ne_of_gt (Finset.mem_Icc.mp hr₀).1),
        ite_eq_right hndvd]

/-- Explicit $q = 3$ specialization of the exponential partition expansion:
$[X^3] \exp\bigl(\varepsilon \sum_{r=1}^3 B_r X^r\bigr) =
\varepsilon B_3 + \varepsilon^2 B_2 B_1 + \frac{\varepsilon^3}{6} B_1^3$. -/
theorem coeff_three_exp_sum {R : Type*} [CommRing R] [Algebra ℚ R] (ε : R) (B : ℕ → R) :
    PowerSeries.coeff 3
        ((PowerSeries.exp R).subst
          (ε • ∑ r ∈ Finset.Icc 1 3, PowerSeries.C (B r) * PowerSeries.X ^ r)) =
      ε * B 3 + ε ^ 2 * (B 2 * B 1) + algebraMap ℚ R (1 / 6) * ε ^ 3 * B 1 ^ 3 := by
  rw [coeff_exp_sum_eq_sum_partitions 3 ε B]
  let term : List ℕ → R := fun l ↦
    algebraMap ℚ R (1 / ((∏ r ∈ Finset.Icc 1 3, (l.count r).factorial : ℕ) : ℚ)) *
      ε ^ l.length * (l.map B).prod
  have hcongr : ∀ μ : Nat.Partition 3,
      algebraMap ℚ R (1 / (partMultFactProd μ : ℚ)) * ε ^ (partLen μ) *
        (∏ j : Fin (partLen μ), B (partGet μ j)) = term (partList μ) := fun μ ↦ by
    have hcnt : ∀ r, partMult μ r = (partList μ).count r := fun r ↦ by
      rw [partMult_def, ← Multiset.sort_eq μ.parts (· ≥ ·), Multiset.coe_count, partList_def]
    have hfp : partMultFactProd μ = ∏ r ∈ Finset.Icc 1 3, ((partList μ).count r).factorial := by
      simp only [partMultFactProd_def, hcnt]
    have hpr : (∏ j : Fin (partLen μ), B (partGet μ j)) = ((partList μ).map B).prod :=
      fin_prod_list_get (partList μ) B
    rw [hfp, hpr, partLen_def]
  simp_rw [hcongr]
  rw [sum_partition_eq_sum_sortedPartitions 3 term, sortedPartitions_three]
  have h1 : (∏ r ∈ Finset.Icc 1 3, (([3] : List ℕ).count r).factorial) = 1 := by decide
  have h2 : (∏ r ∈ Finset.Icc 1 3, (([2, 1] : List ℕ).count r).factorial) = 1 := by decide
  have h3 : (∏ r ∈ Finset.Icc 1 3, (([1, 1, 1] : List ℕ).count r).factorial) = 6 := by decide
  simp only [List.map, List.sum_cons, List.sum_nil, add_zero, term, h1, h2, h3, List.length_cons,
    List.length_nil, List.prod_cons, List.prod_nil, Nat.cast_one, div_one, map_one, Nat.cast_ofNat]
  ring

/-! ### Congruence residues, step-length offsets, and partition shifts -/

/-- The unique nonnegative remainder $k_r^\sigma < q$ satisfying
$p k_r^\sigma + \sigma r \equiv 0 \pmod q$ when $\gcd(p, q) = 1$ and $q > 0$. -/
def kResidue (p q r : ℕ) (σ : ℤ) : ℕ :=
  ((-(σ * (r : ℤ)) * p.gcdA q) % (q : ℤ)).toNat

/-- Explicit unfolding formula for `kResidue`. -/
theorem kResidue_def (p q r : ℕ) (σ : ℤ) :
    kResidue p q r σ = ((-(σ * (r : ℤ)) * p.gcdA q) % (q : ℤ)).toNat := rfl

/-- The step-length offset $a_r^\sigma := \frac{(p + q) k_r^\sigma + \sigma r}{q} \in
\mathbb{Z}$. -/
def aOffset (p q r : ℕ) (σ : ℤ) : ℤ :=
  (((p + q : ℕ) : ℤ) * (kResidue p q r σ : ℤ) + σ * (r : ℤ)) / (q : ℤ)

/-- Explicit unfolding formula for `aOffset`. -/
theorem aOffset_def (p q r : ℕ) (σ : ℤ) :
    aOffset p q r σ = (((p + q : ℕ) : ℤ) * (kResidue p q r σ : ℤ) + σ * (r : ℤ)) / (q : ℤ) := rfl

/-- The partition index-sum shift $\delta_\mu^\sigma := \frac{1}{q} \sum_{j=1}^{\ell(\mu)}
k_{\lambda_j}^\sigma \in \mathbb{N}$ for $\mu \vdash q$. -/
def deltaShift (p q : ℕ) (μ : Nat.Partition q) (σ : ℤ) : ℕ :=
  (∑ j : Fin (partLen μ), kResidue p q (partGet μ j) σ) / q

/-- Explicit unfolding formula for `deltaShift`. -/
theorem deltaShift_def (p q : ℕ) (μ : Nat.Partition q) (σ : ℤ) :
    deltaShift p q μ σ = (∑ j : Fin (partLen μ), kResidue p q (partGet μ j) σ) / q := rfl

/-- The downward-step offset $b_r := \frac{p k_r^- - r}{q} \in \mathbb{Z}$ for endpoint $+r$. -/
def bMinus (p q r : ℕ) : ℤ :=
  ((p : ℤ) * (kResidue p q r (-1) : ℤ) - (r : ℤ)) / (q : ℤ)

/-- Explicit unfolding formula for `bMinus`. -/
theorem bMinus_def (p q r : ℕ) :
    bMinus p q r = ((p : ℤ) * (kResidue p q r (-1) : ℤ) - (r : ℤ)) / (q : ℤ) := rfl

private theorem cast_kResidue_eq (p : ℕ) {q : ℕ} (hq : 0 < q) (r : ℕ) (σ : ℤ) :
    (kResidue p q r σ : ℤ) = (-(σ * (r : ℤ)) * p.gcdA q) % (q : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_pos.mpr hq).ne')

/-- For $q > 0$, the remainder `kResidue p q r σ` lies strictly below $q$. -/
theorem kResidue_lt {p q : ℕ} (hq : 0 < q) (r : ℕ) (σ : ℤ) : kResidue p q r σ < q := by
  have hlt := Int.emod_lt_of_pos (-(σ * (r : ℤ)) * p.gcdA q) (Nat.cast_pos.mpr hq)
  have hcast := cast_kResidue_eq p hq r σ
  omega

/-- For $q > 0$ and $\gcd(p, q) = 1$, $q$ divides $p k_r^\sigma + \sigma r$ in $\mathbb{Z}$. -/
theorem dvd_mul_kResidue_add {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q) (r : ℕ) (σ : ℤ) :
    (q : ℤ) ∣ (p : ℤ) * (kResidue p q r σ : ℤ) + σ * (r : ℤ) := by
  have hbez : (1 : ℤ) = (p : ℤ) * p.gcdA q + (q : ℤ) * p.gcdB q := by
    simpa [hpq.gcd_eq_one] using Nat.gcd_eq_gcd_ab p q
  let z : ℤ := -(σ * (r : ℤ)) * p.gcdA q
  have hmod : (kResidue p q r σ : ℤ) = z - (q : ℤ) * (z / (q : ℤ)) := by
    rw [cast_kResidue_eq p hq r σ, Int.emod_def]
  refine ⟨σ * (r : ℤ) * p.gcdB q - (p : ℤ) * (z / (q : ℤ)), ?_⟩
  rw [hmod]; dsimp only [z]; linear_combination (σ * (r : ℤ)) * hbez

/-- Uniqueness of $k_r^\sigma$: if $\gcd(p, q) = 1$, $k < q$, and $q \mid p k + \sigma r$, then
$k = k_r^\sigma$. -/
theorem eq_kResidue_of_dvd {p q : ℕ} (hpq : Nat.Coprime p q) {r : ℕ} {σ : ℤ} {k : ℕ}
    (hk : k < q) (hdvd : (q : ℤ) ∣ (p : ℤ) * (k : ℤ) + σ * (r : ℤ)) :
    k = kResidue p q r σ := by
  have hq : 0 < q := Nat.zero_lt_of_lt hk
  have hsub : (q : ℤ) ∣ (p : ℤ) * ((k : ℤ) - (kResidue p q r σ : ℤ)) := by
    convert dvd_sub hdvd (dvd_mul_kResidue_add hq hpq r σ) using 1; ring
  have hcop : IsCoprime (q : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hpq.symm
  obtain ⟨c, hc⟩ := hcop.dvd_of_dvd_mul_left hsub
  have hk_lt : kResidue p q r σ < q := kResidue_lt hq r σ
  have hc0 : c = 0 := by nlinarith
  rw [hc0, mul_zero] at hc; omega

/-- Congruence characterization modulo $q$: for $q > 0$ and $\gcd(p, q) = 1$, $q \mid p u + r$ if
and only if $u \bmod q = k_r^+$. -/
theorem dvd_add_iff_mod_eq_kResidue {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q) (r : ℕ)
    {u : ℕ} :
    q ∣ p * u + r ↔ u % q = kResidue p q r 1 := by
  constructor
  · intro hdvd
    have hdvdZ : (q : ℤ) ∣ (p : ℤ) * (u : ℤ) + 1 * (r : ℤ) := by
      simpa [one_mul] using Int.ofNat_dvd.mpr hdvd
    have hdiv : (u : ℤ) = (q : ℤ) * ((u / q : ℕ) : ℤ) + ((u % q : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod u q).symm
    have hrem : (q : ℤ) ∣ (p : ℤ) * ((u % q : ℕ) : ℤ) + 1 * (r : ℤ) := by
      have h1 : (p : ℤ) * (u : ℤ) + 1 * (r : ℤ) = (q : ℤ) * ((p : ℤ) * ((u / q : ℕ) : ℤ)) +
          ((p : ℤ) * ((u % q : ℕ) : ℤ) + 1 * (r : ℤ)) := by rw [hdiv]; ring
      rw [h1] at hdvdZ
      exact (dvd_add_right (dvd_mul_right (q : ℤ) _)).mp hdvdZ
    exact eq_kResidue_of_dvd hpq (Nat.mod_lt u hq) hrem
  · intro hmod; rw [← Int.ofNat_dvd]
    have hdiv : (u : ℤ) = (q : ℤ) * ((u / q : ℕ) : ℤ) + (kResidue p q r 1 : ℤ) := by
      rw [← hmod]; exact_mod_cast (Nat.div_add_mod u q).symm
    have h1 : ((p * u + r : ℕ) : ℤ) = (q : ℤ) * ((p : ℤ) * ((u / q : ℕ) : ℤ)) +
        ((p : ℤ) * (kResidue p q r 1 : ℤ) + 1 * (r : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_mul, hdiv]; ring
    rw [h1]
    exact dvd_add (dvd_mul_right (q : ℤ) _) (dvd_mul_kResidue_add hq hpq r 1)

/-- Quotient-remainder form of the weak congruence: for $q > 0$ and $\gcd(p, q) = 1$,
$q \mid p u + r$ if and only if $u = q (u / q) + k_r^+$. -/
theorem dvd_add_iff_eq_mul_add_kResidue {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q) (r : ℕ)
    {u : ℕ} :
    q ∣ p * u + r ↔ u = q * (u / q) + kResidue p q r 1 := by
  rw [dvd_add_iff_mod_eq_kResidue hq hpq r]; have := Nat.div_add_mod u q; omega

/-- Exact division identity $q \cdot a_r^\sigma = (p + q) k_r^\sigma + \sigma r$. -/
theorem mul_aOffset_eq {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q) (r : ℕ) (σ : ℤ) :
    (q : ℤ) * aOffset p q r σ = ((p + q : ℕ) : ℤ) * (kResidue p q r σ : ℤ) + σ * (r : ℤ) := by
  rw [aOffset_def]; apply Int.mul_ediv_cancel'
  have hsplit : ((p + q : ℕ) : ℤ) * (kResidue p q r σ : ℤ) + σ * (r : ℤ) =
      (q : ℤ) * (kResidue p q r σ : ℤ) + ((p : ℤ) * (kResidue p q r σ : ℤ) + σ * (r : ℤ)) := by
    push_cast; ring
  rw [hsplit]
  exact dvd_add (dvd_mul_right (q : ℤ) _) (dvd_mul_kResidue_add hq hpq r σ)

/-- Exact division identity $q \cdot b_r = p k_r^- - r$ for $q > 0$ and $\gcd(p, q) = 1$. -/
theorem mul_bMinus_eq {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q) (r : ℕ) :
    (q : ℤ) * bMinus p q r = (p : ℤ) * (kResidue p q r (-1) : ℤ) - (r : ℤ) := by
  rw [bMinus_def]; apply Int.mul_ediv_cancel'
  simpa [sub_eq_add_neg] using dvd_mul_kResidue_add hq hpq r (-1)

/-- Relation $b_r = a_r^- - k_r^-$ between the downward-step offset and step-length offset. -/
theorem bMinus_eq_sub {p q : ℕ} (hq : 0 < q) (r : ℕ) :
    bMinus p q r = aOffset p q r (-1) - (kResidue p q r (-1) : ℤ) := by
  have hqne : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [aOffset_def, bMinus_def]
  have hnum : (((p + q : ℕ) : ℤ) * (kResidue p q r (-1) : ℤ) + (-1) * (r : ℤ)) =
      ((p : ℤ) * (kResidue p q r (-1) : ℤ) - (r : ℤ)) +
        (kResidue p q r (-1) : ℤ) * (q : ℤ) := by push_cast; ring
  rw [hnum, Int.add_mul_ediv_right _ _ hqne, add_sub_cancel_right]

/-- For $\gcd(p, q) = 1$ and $1 \le r < q$, the remainder $k_r^-$ is strictly positive. -/
theorem kResidue_pos_neg_one_of_lt {p q r : ℕ} (hpq : Nat.Coprime p q) (hr : 1 ≤ r)
    (hrq : r < q) :
    0 < kResidue p q r (-1) := by
  have hq : 0 < q := by omega
  by_contra hk0; have h0 : kResidue p q r (-1) = 0 := by omega
  have hdvd := dvd_mul_kResidue_add hq hpq r (-1); rw [h0] at hdvd
  have hle := Nat.le_of_dvd hr (Int.ofNat_dvd.mp (by simpa using hdvd.neg_right))
  omega

/-- For $\gcd(p, q) = 1$ and $1 \le r < q$, the downward-step offset $b_r$ is nonnegative. -/
theorem bMinus_nonneg_of_lt {p q r : ℕ} (hpq : Nat.Coprime p q) (hr : 1 ≤ r) (hrq : r < q) :
    0 ≤ bMinus p q r := by
  have hq : 0 < q := by omega
  have hk_pos : 0 < kResidue p q r (-1) := kResidue_pos_neg_one_of_lt hpq hr hrq
  have hp_pos : 0 < p := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [Nat.coprime_zero_left] at hpq; omega
    · exact hp
  have hmul := mul_bMinus_eq hq hpq r
  have hpk : 1 ≤ (p : ℤ) * (kResidue p q r (-1) : ℤ) := by nlinarith
  have hgt : -(q : ℤ) < (q : ℤ) * bMinus p q r := by omega
  nlinarith

/-- At $r = q$, the remainder $k_q^-$ vanishes. -/
@[simp, grind =]
theorem kResidue_self_neg_one (p q : ℕ) : kResidue p q q (-1) = 0 := by simp [kResidue_def]

/-- At $r = q > 0$, the downward-step offset $b_q$ equals $-1$. -/
@[simp]
theorem bMinus_self (p : ℕ) {q : ℕ} (hq : 0 < q) : bMinus p q q = -1 := by
  rw [bMinus_def, kResidue_self_neg_one, Nat.cast_zero, mul_zero, zero_sub,
    Int.neg_ediv_of_dvd (dvd_refl (q : ℤ)), Int.ediv_self (Nat.cast_ne_zero.mpr hq.ne')]

/-- At $r = q > 0$, the step-length offset $a_q^-$ equals $-1$. -/
@[simp]
theorem aOffset_self_neg_one (p : ℕ) {q : ℕ} (hq : 0 < q) : aOffset p q q (-1) = -1 := by
  have h := bMinus_eq_sub (p := p) hq q
  rw [bMinus_self p hq, kResidue_self_neg_one, Nat.cast_zero, sub_zero] at h
  exact h.symm

/-- For $q > 0$, $\gcd(p, q) = 1$, and $r \ge 1$, $a_r^+ > 0$. -/
theorem aOffset_pos_one {p q r : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q) (hr : 1 ≤ r) :
    0 < aOffset p q r 1 := by
  have hmul := mul_aOffset_eq hq hpq r 1
  have h1 : 0 ≤ ((p + q : ℕ) : ℤ) * (kResidue p q r 1 : ℤ) := by positivity
  have hpos : 0 < (q : ℤ) * aOffset p q r 1 := by omega
  nlinarith

/-- For $\gcd(p, q) = 1$ and $1 \le r < q$, $a_r^- > 0$. -/
theorem aOffset_pos_neg_one_of_lt {p q r : ℕ} (hpq : Nat.Coprime p q) (hr : 1 ≤ r)
    (hrq : r < q) :
    0 < aOffset p q r (-1) := by
  have hq : 0 < q := by omega
  have hb := bMinus_nonneg_of_lt hpq hr hrq
  have hk := kResidue_pos_neg_one_of_lt hpq hr hrq
  have hrel := bMinus_eq_sub (p := p) hq r
  omega

/-- For $q > 0$, $\gcd(p, q) = 1$, and $\mu \vdash q$, $q$ divides
$\sum_{j=1}^{\ell(\mu)} k_{\lambda_j}^\sigma$. -/
theorem dvd_sum_kResidue {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q) (μ : Nat.Partition q)
    (σ : ℤ) :
    q ∣ ∑ j : Fin (partLen μ), kResidue p q (partGet μ j) σ := by
  have hdvdZ : (q : ℤ) ∣ ∑ j : Fin (partLen μ),
      ((p : ℤ) * (kResidue p q (partGet μ j) σ : ℤ) + σ * (partGet μ j : ℤ)) :=
    Finset.dvd_sum fun j _ ↦ dvd_mul_kResidue_add hq hpq (partGet μ j) σ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum,
    sum_partGet_eq μ, mul_comm σ] at hdvdZ
  have hdvd_mul : q ∣ p * ∑ j : Fin (partLen μ), kResidue p q (partGet μ j) σ := by
    rw [← Int.ofNat_dvd]; exact_mod_cast (dvd_add_left (dvd_mul_right (q : ℤ) σ)).mp hdvdZ
  exact hpq.symm.dvd_of_dvd_mul_left hdvd_mul

/-- Exact division identity $q \cdot \delta_\mu^\sigma =
\sum_{j=1}^{\ell(\mu)} k_{\lambda_j}^\sigma$. -/
theorem mul_deltaShift_eq {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q) (μ : Nat.Partition q)
    (σ : ℤ) :
    q * deltaShift p q μ σ = ∑ j : Fin (partLen μ), kResidue p q (partGet μ j) σ :=
  Nat.mul_div_cancel' (dvd_sum_kResidue hq hpq μ σ)

/-- Partition step-length sum identity
$\sum_{j=1}^{\ell(\mu)} a_{\lambda_j}^\sigma = (p + q) \delta_\mu^\sigma + \sigma$. -/
theorem sum_aOffset_eq {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q) (μ : Nat.Partition q)
    (σ : ℤ) :
    ∑ j : Fin (partLen μ), aOffset p q (partGet μ j) σ =
      ((p + q : ℕ) : ℤ) * (deltaShift p q μ σ : ℤ) + σ := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.ne' : (q : ℤ) ≠ 0)
  rw [Finset.mul_sum]
  calc
    ∑ j : Fin (partLen μ), (q : ℤ) * aOffset p q (partGet μ j) σ
      = ∑ j : Fin (partLen μ),
          (((p + q : ℕ) : ℤ) * (kResidue p q (partGet μ j) σ : ℤ) + σ * (partGet μ j : ℤ)) :=
        Finset.sum_congr rfl fun j _ ↦ mul_aOffset_eq hq hpq (partGet μ j) σ
    _ = ((p + q : ℕ) : ℤ) * ((∑ j : Fin (partLen μ), kResidue p q (partGet μ j) σ : ℕ) : ℤ) +
          σ * (q : ℤ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum,
          ← Nat.cast_sum, sum_partGet_eq μ]
    _ = (q : ℤ) * (((p + q : ℕ) : ℤ) * (deltaShift p q μ σ : ℤ) + σ) := by
        rw [← mul_deltaShift_eq hq hpq μ σ, Nat.cast_mul]; ring

/-- Partition downward-step offset sum identity
$\sum_{j=1}^{\ell(\mu)} b_{\lambda_j} = p \delta_\mu^- - 1$. -/
theorem sum_bMinus_eq {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q) (μ : Nat.Partition q) :
    ∑ j : Fin (partLen μ), bMinus p q (partGet μ j) =
      (p : ℤ) * (deltaShift p q μ (-1) : ℤ) - 1 := by
  simp_rw [bMinus_eq_sub hq, Finset.sum_sub_distrib]
  rw [sum_aOffset_eq hq hpq μ (-1), ← Nat.cast_sum, ← mul_deltaShift_eq hq hpq μ (-1)]
  push_cast; ring

/-- Downward-step congruence parametrization: for $q > 0$ and $\gcd(p, q) = 1$, $p \mid q d + r$
if and only if there exists $v \in \mathbb{N}$ such that $d = p v + b_r$ in $\mathbb{Z}$. -/
theorem dvd_mul_add_iff_exists_bMinus {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q)
    (r : ℕ) {d : ℕ} :
    p ∣ q * d + r ↔ ∃ v : ℕ, (d : ℤ) = (p : ℤ) * (v : ℤ) + bMinus p q r := by
  constructor
  · rintro ⟨u, hu⟩
    have huZ : ((q * d + r : ℕ) : ℤ) = ((p * u : ℕ) : ℤ) := congrArg Nat.cast hu
    push_cast at huZ
    have hpu : (q : ℤ) ∣ (p : ℤ) * (u : ℤ) + (-1) * (r : ℤ) := ⟨d, by linarith⟩
    have hdiv : (u : ℤ) = (q : ℤ) * ((u / q : ℕ) : ℤ) + ((u % q : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod u q).symm
    have hrem : (q : ℤ) ∣ (p : ℤ) * ((u % q : ℕ) : ℤ) + (-1) * (r : ℤ) := by
      have h1 : (p : ℤ) * (u : ℤ) + (-1) * (r : ℤ) = (q : ℤ) * ((p : ℤ) * ((u / q : ℕ) : ℤ)) +
          ((p : ℤ) * ((u % q : ℕ) : ℤ) + (-1) * (r : ℤ)) := by rw [hdiv]; ring
      rw [h1] at hpu; exact (dvd_add_right (dvd_mul_right (q : ℤ) _)).mp hpu
    have hk := eq_kResidue_of_dvd hpq (Nat.mod_lt u hq) hrem
    refine ⟨u / q, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.ne' : (q : ℤ) ≠ 0) ?_⟩
    have hqd : (q : ℤ) * (d : ℤ) = (p : ℤ) * (u : ℤ) - (r : ℤ) := by linarith
    have hqb := mul_bMinus_eq hq hpq r
    rw [hqd, hdiv, hk]; linear_combination -hqb
  · rintro ⟨v, hv⟩; rw [← Int.ofNat_dvd]
    refine ⟨(q : ℤ) * (v : ℤ) + (kResidue p q r (-1) : ℤ), ?_⟩
    have hqb := mul_bMinus_eq hq hpq r; push_cast; rw [hv]; linear_combination hqb

/-! ### Integer multiples of Fuss–Catalan endpoint factors -/

private theorem step_mul_choose_pred_left (u d : ℕ) :
    ((u + d : ℕ) : ℤ) * (if u = 0 then 0 else ((u + d - 1).choose (u - 1) : ℤ)) =
      (u : ℤ) * ((u + d).choose u : ℤ) := by
  cases u with
  | zero => simp
  | succ u' =>
    have hnat : (u' + 1 + d) * (u' + d).choose u' = (u' + 1) * (u' + 1 + d).choose (u' + 1) := by
      have h := Nat.add_one_mul_choose_eq (u' + d) u'
      rw [(by omega : u' + 1 + d = u' + d + 1), mul_comm (u' + 1), ← h]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      (by omega : u' + 1 + d - 1 = u' + d)]
    exact_mod_cast hnat

private theorem step_mul_choose_pred_right (u d : ℕ) :
    ((u + d : ℕ) : ℤ) * ((u + d - 1).choose u : ℤ) = (d : ℤ) * ((u + d).choose u : ℤ) := by
  cases u with
  | zero => simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one]
  | succ u' =>
    have hleft := step_mul_choose_pred_left (u' + 1) d
    have hsub1 : u' + 1 + d - 1 = u' + d := by omega
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hsub1] at hleft
    have hpascal : ((u' + 1 + d).choose (u' + 1) : ℤ) =
        ((u' + d).choose u' : ℤ) + ((u' + d).choose (u' + 1) : ℤ) := by
      rw [(by omega : u' + 1 + d = u' + d + 1)]
      exact_mod_cast Nat.choose_succ_succ (u' + d) u'
    rw [hsub1]
    have htot : ((u' + 1 + d : ℕ) : ℤ) * ((u' + 1 + d).choose (u' + 1) : ℤ) =
        ((u' + 1 : ℕ) : ℤ) * ((u' + 1 + d).choose (u' + 1) : ℤ) +
          ((u' + 1 + d : ℕ) : ℤ) * ((u' + d).choose (u' + 1) : ℤ) := by
      rw [← hleft, ← mul_add, ← hpascal]
    push_cast at htot ⊢; linarith

/-- For negative endpoint $-r$ ($p u - q d = -r$ with $q > 0$ and $r \ge 1$),
$q C_{(p+q)/q, r/q}(u) = \frac{r}{u + d} \binom{u + d}{u}$. -/
theorem mul_fussCatalanCoeff_of_step_diff_neg {p q r u d : ℕ} (hq : 0 < q) (hr : 1 ≤ r)
    (hdiff : (p : ℤ) * (u : ℤ) - (q : ℤ) * (d : ℤ) = -(r : ℤ)) :
    (q : ℚ) * fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ)) ((r : ℚ) / (q : ℚ)) u =
      ((r : ℚ) / ((u + d : ℕ) : ℚ)) * ((u + d).choose u : ℚ) := by
  have hK : 0 < u + d := by
    have hqd : (q : ℤ) * (d : ℤ) = (p : ℤ) * (u : ℤ) + (r : ℤ) := by linarith
    have hp0 : 0 ≤ (p : ℤ) * (u : ℤ) := by positivity
    have hd_pos : 0 < (d : ℤ) := by nlinarith
    omega
  have hqne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdiffQ : (p : ℚ) * (u : ℚ) - (q : ℚ) * (d : ℚ) = -(r : ℚ) := by exact_mod_cast hdiff
  have harg : (((p + q : ℕ) : ℚ) / (q : ℚ)) * (u : ℚ) + (r : ℚ) / (q : ℚ) =
      ((u + d : ℕ) : ℚ) := by
    apply mul_left_cancel₀ hqne; push_cast
    calc
      (q : ℚ) * ((((p : ℚ) + (q : ℚ)) / (q : ℚ)) * (u : ℚ) + (r : ℚ) / (q : ℚ))
        = ((p : ℚ) + (q : ℚ)) * (u : ℚ) + (r : ℚ) := by field_simp [hqne]
      _ = (q : ℚ) * ((u : ℚ) + (d : ℚ)) +
            ((p : ℚ) * (u : ℚ) - (q : ℚ) * (d : ℚ) + (r : ℚ)) := by ring
      _ = (q : ℚ) * ((u : ℚ) + (d : ℚ)) := by rw [hdiffQ]; ring
  rw [fussCatalanCoeff_eq_nat_choose hK harg, ← mul_assoc, ← mul_div_assoc,
    mul_div_cancel₀ _ hqne]

/-- For negative endpoint $-r$ ($p u - q d = -r$ with $r \ge 1$), $\frac{r}{u + d} \binom{u + d}{u}$
equals the positive natural number $q \binom{u + d - 1}{u} - p \binom{u + d - 1}{u - 1}$. -/
theorem step_diff_neg_eq_nat_sub {p q r u d : ℕ} (hr : 1 ≤ r)
    (hdiff : (p : ℤ) * (u : ℤ) - (q : ℤ) * (d : ℤ) = -(r : ℤ)) :
    0 < q * (u + d - 1).choose u - (if u = 0 then 0 else p * (u + d - 1).choose (u - 1)) ∧
      ((r : ℚ) / ((u + d : ℕ) : ℚ)) * ((u + d).choose u : ℚ) =
        ((q * (u + d - 1).choose u -
          (if u = 0 then 0 else p * (u + d - 1).choose (u - 1)) : ℕ) : ℚ) := by
  have hK : 1 ≤ u + d := by
    by_contra h0; obtain ⟨rfl, rfl⟩ : u = 0 ∧ d = 0 := by omega
    simp at hdiff; omega
  let A : ℕ := q * (u + d - 1).choose u
  let B : ℕ := if u = 0 then 0 else p * (u + d - 1).choose (u - 1)
  have hBcast : (B : ℤ) = (p : ℤ) * (if u = 0 then 0 else ((u + d - 1).choose (u - 1) : ℤ)) := by
    dsimp [B]; split_ifs <;> simp
  have hId : ((u + d : ℕ) : ℤ) * ((A : ℤ) - (B : ℤ)) = (r : ℤ) * ((u + d).choose u : ℤ) := by
    have hL := step_mul_choose_pred_left u d
    have hR := step_mul_choose_pred_right u d
    have hqd : (q : ℤ) * (d : ℤ) - (p : ℤ) * (u : ℤ) = (r : ℤ) := by linarith
    calc
      ((u + d : ℕ) : ℤ) * ((A : ℤ) - (B : ℤ))
        = (q : ℤ) * (((u + d : ℕ) : ℤ) * ((u + d - 1).choose u : ℤ)) -
            (p : ℤ) * (((u + d : ℕ) : ℤ) *
              (if u = 0 then 0 else ((u + d - 1).choose (u - 1) : ℤ))) := by
          rw [hBcast]; dsimp [A]; ring
      _ = ((q : ℤ) * (d : ℤ) - (p : ℤ) * (u : ℤ)) * ((u + d).choose u : ℤ) := by
          rw [hL, hR]; ring
      _ = (r : ℤ) * ((u + d).choose u : ℤ) := by rw [hqd]
  have hch_pos : 0 < (u + d).choose u := Nat.choose_pos (Nat.le_add_right u d)
  have hRHS_pos : 0 < (r : ℤ) * ((u + d).choose u : ℤ) := by positivity
  have hAB_pos : 0 < (A : ℤ) - (B : ℤ) := by rw [← hId] at hRHS_pos; nlinarith
  have hBA : B < A := by omega
  refine ⟨Nat.sub_pos_of_lt hBA, ?_⟩
  have hKne : ((u + d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_mul_eq_mul_div, div_eq_iff hKne, mul_comm _ ((u + d : ℕ) : ℚ)]
  have hId_nat : (u + d) * (A - B) = r * (u + d).choose u := by
    have hsubZ : ((A - B : ℕ) : ℤ) = (A : ℤ) - (B : ℤ) := Int.ofNat_sub hBA.le
    exact_mod_cast (by rw [Nat.cast_mul, hsubZ, hId, Nat.cast_mul] :
      (((u + d) * (A - B) : ℕ) : ℤ) = ((r * (u + d).choose u : ℕ) : ℤ))
  exact_mod_cast hId_nat.symm

private theorem mul_fussCatalanCoeff_neg_eq_nat_sub {p q r u d : ℕ} (hq : 0 < q) (hr : 1 ≤ r)
    (hdiff : (p : ℤ) * (u : ℤ) - (q : ℤ) * (d : ℤ) = -(r : ℤ)) :
    (q : ℚ) * fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ)) ((r : ℚ) / (q : ℚ)) u =
      ((q * (u + d - 1).choose u -
        (if u = 0 then 0 else p * (u + d - 1).choose (u - 1)) : ℕ) : ℚ) :=
  (mul_fussCatalanCoeff_of_step_diff_neg hq hr hdiff).trans (step_diff_neg_eq_nat_sub hr hdiff).2

/-- For positive endpoint $+r$ ($p u - q d = r$ with $p > 0$ and $r \ge 1$),
$p C_{(p+q)/p, r/p}(d) = \frac{r}{u + d} \binom{u + d}{u}$. -/
theorem mul_fussCatalanCoeff_of_step_diff_pos {p q r u d : ℕ} (hp : 0 < p) (hr : 1 ≤ r)
    (hdiff : (p : ℤ) * (u : ℤ) - (q : ℤ) * (d : ℤ) = (r : ℤ)) :
    (p : ℚ) * fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((r : ℚ) / (p : ℚ)) d =
      ((r : ℚ) / ((u + d : ℕ) : ℚ)) * ((u + d).choose u : ℚ) := by
  have hK : 0 < u + d := by
    have hpu : (p : ℤ) * (u : ℤ) = (q : ℤ) * (d : ℤ) + (r : ℤ) := by linarith
    have hqd0 : 0 ≤ (q : ℤ) * (d : ℤ) := by positivity
    have hu_pos : 0 < (u : ℤ) := by nlinarith
    omega
  have hpne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hdiffQ : (p : ℚ) * (u : ℚ) - (q : ℚ) * (d : ℚ) = (r : ℚ) := by exact_mod_cast hdiff
  have harg : (((p + q : ℕ) : ℚ) / (p : ℚ)) * (d : ℚ) + (r : ℚ) / (p : ℚ) =
      ((u + d : ℕ) : ℚ) := by
    apply mul_left_cancel₀ hpne; push_cast
    calc
      (p : ℚ) * ((((p : ℚ) + (q : ℚ)) / (p : ℚ)) * (d : ℚ) + (r : ℚ) / (p : ℚ))
        = ((p : ℚ) + (q : ℚ)) * (d : ℚ) + (r : ℚ) := by field_simp [hpne]
      _ = ((p : ℚ) + (q : ℚ)) * (d : ℚ) + ((p : ℚ) * (u : ℚ) - (q : ℚ) * (d : ℚ)) := by
          rw [hdiffQ]
      _ = (p : ℚ) * ((u : ℚ) + (d : ℚ)) := by ring
  have hsymm : (u + d).choose d = (u + d).choose u := by
    simpa [add_comm] using Nat.choose_symm_add (a := d) (b := u)
  rw [fussCatalanCoeff_eq_nat_choose hK harg, hsymm, ← mul_assoc, ← mul_div_assoc,
    mul_div_cancel₀ _ hpne]

/-- For positive endpoint $+r$ ($p u - q d = r$ with $r \ge 1$), $\frac{r}{u + d} \binom{u + d}{u}$
equals the positive natural number $p \binom{u + d - 1}{u - 1} - q \binom{u + d - 1}{u}$. -/
theorem step_diff_pos_eq_nat_sub {p q r u d : ℕ} (hr : 1 ≤ r)
    (hdiff : (p : ℤ) * (u : ℤ) - (q : ℤ) * (d : ℤ) = (r : ℤ)) :
    0 < (if u = 0 then 0 else p * (u + d - 1).choose (u - 1)) - q * (u + d - 1).choose u ∧
      ((r : ℚ) / ((u + d : ℕ) : ℚ)) * ((u + d).choose u : ℚ) =
        (((if u = 0 then 0 else p * (u + d - 1).choose (u - 1)) -
          q * (u + d - 1).choose u : ℕ) : ℚ) := by
  have hneg := step_diff_neg_eq_nat_sub hr (by linarith : (q : ℤ) * (d : ℤ) - (p : ℤ) * (u : ℤ) =
    -(r : ℤ))
  have hK : 1 ≤ u + d := by
    by_contra h0; obtain ⟨rfl, rfl⟩ : u = 0 ∧ d = 0 := by omega
    simp at hdiff; omega
  have hsymm_main : (u + d).choose d = (u + d).choose u := by
    simpa [add_comm] using Nat.choose_symm_add (a := d) (b := u)
  have hsymm1 : (d + u - 1).choose d = if u = 0 then 0 else (u + d - 1).choose (u - 1) := by
    cases u with
    | zero => simp [Nat.choose_eq_zero_of_lt (Nat.sub_lt (by omega : 1 ≤ d) Nat.zero_lt_one)]
    | succ u' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        (by omega : d + (u' + 1) - 1 = d + u'), (by omega : u' + 1 + d - 1 = d + u')]
      exact Nat.choose_symm_add
  have hsymm2 : (if d = 0 then 0 else q * (d + u - 1).choose (d - 1)) =
      q * (u + d - 1).choose u := by
    cases d with
    | zero => simp [Nat.choose_eq_zero_of_lt (Nat.sub_lt (by omega : 1 ≤ u) Nat.zero_lt_one)]
    | succ d' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        (by omega : d' + 1 + u - 1 = u + d'), (by omega : u + (d' + 1) - 1 = u + d')]
      rw [add_comm u d', Nat.choose_symm_add, add_comm d' u]
  have hA : p * (d + u - 1).choose d = if u = 0 then 0 else p * (u + d - 1).choose (u - 1) := by
    rw [hsymm1]; split_ifs <;> simp
  rwa [hA, hsymm2, add_comm d u, hsymm_main] at hneg

/-- **Positivity and integrality of scaled Fuss–Catalan endpoint factors.** For $1 \le r \le q$ and
nonnegative step counts $u, d \in \mathbb{N}$ with $|p u - q d| = r$, the rational quantity
$\frac{r}{u + d} \binom{u + d}{u}$ is a strictly positive integer. -/
theorem exists_pos_nat_of_abs_step_diff {p q r u d : ℕ} (hr : 1 ≤ r) (hrq : r ≤ q)
    (hdiff : |(p : ℤ) * (u : ℤ) - (q : ℤ) * (d : ℤ)| = (r : ℤ)) :
    ∃ m : ℕ, 0 < m ∧ ((r : ℚ) / ((u + d : ℕ) : ℚ)) * ((u + d).choose u : ℚ) = (m : ℚ) := by
  rcases (abs_eq (Nat.cast_nonneg r)).mp hdiff with hpos | hneg
  · obtain ⟨hm_pos, hm_eq⟩ := step_diff_pos_eq_nat_sub hr hpos
    exact ⟨_, hm_pos, hm_eq⟩
  · have hq : 0 < q := lt_of_lt_of_le Nat.zero_lt_one (hr.trans hrq)
    refine ⟨_, (step_diff_neg_eq_nat_sub hr hneg).1, ?_⟩
    rw [← mul_fussCatalanCoeff_of_step_diff_neg hq hr hneg,
      mul_fussCatalanCoeff_neg_eq_nat_sub hq hr hneg]

end Papers.arxiv_2610_26596

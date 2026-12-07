module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yotam Svoray, "The Algebraicity Problem for
   Hard-Core Entropy Constants on the Discrete Hypertori", arXiv:2608.28332v2,
   https://arxiv.org/abs/2608.28332. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TraceCongruence
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Algebraic.Integral
public import Papers.arxiv_2608_28332.PrimePowerCongruence

import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Valuation.Integral
import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.IntegerRing.Basic
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.Padics.ExpLog
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# $p$-adic Hard-Core Companions, Unit Root Criteria, and Transfer-Matrix Trace Limits

This module formalizes the $p$-adic companions, prime-power root existence criteria in
$\mathbb{Z}_p$, and Arnold–Zarelua Teichmüller trace limits for hard-core independent-set counts on
discrete hypertori and grids (`arXiv:2608.28332v2`), verified under standard Lean axioms.

## Main declarations

- **$p$-adic hard-core companion $\kappa_d^{(p)}$**: `padicHardCoreConst`, `padicHardCoreConst_def`,
  `toZModPow_padicHardCoreConst`, `padicHardCoreConst_sub_indepCountTorus_dvd`,
  `tendsto_indepCountTorus_padicHardCoreConst`, `dvd_padicHardCoreConst_sub_one`,
  `isUnit_padicHardCoreConst`, `padicHardCoreConst_ne_one_of_isTamePrime`,
  `valuation_padicHardCoreConst_sub_one_of_isTamePrime`,
  `valuation_padicHardCoreConst_sub_one_eq_padicValInt_of_isTamePrime`.
- **One-dimensional Teichmüller algebraicity and $11$-adic non-embedding**:
  `padicHardCoreConst_one_eq_padicTraceLimit`,
  `algebraMap_padicHardCoreConst_one_eq_add_teichmullerLift`,
  `exists_roots_padicHardCoreConst_one_eq_add_teichmullerLift`,
  `isAlgebraic_padicHardCoreConst_one`, `toZMod_padicHardCoreConst_one_eleven`,
  `toZMod_eq_four_or_eight_of_sq_sub_self_sub_one_eq_zero`,
  `padicHardCoreConst_one_eleven_sq_sub_self_sub_one_ne_zero`,
  `ringHom_ne_padicHardCoreConst_one_eleven_of_sq_sub_self_sub_one_eq_zero`,
  `ringHom_goldenRatio_adjoin_sqrt_five_ne_padicHardCoreConst_one_eleven`.
- **$p$-adic unit root criteria and torus root obstructions**:
  `valuation_log_eq_of_odd`, `dvd_sub_one_of_pow_prime_pow_eq`,
  `exists_pow_prime_pow_eq_iff_dvd`, `existsUnique_pow_prime_pow_eq_of_dvd`,
  `exists_pow_eq_indepCountTorus_iff`, `existsUnique_pow_eq_indepCountTorus`,
  `not_exists_pow_eq_indepCountTorus_of_padicValInt_eq_one`,
  `toZModPow_two_eq_three_of_valuation_sub_one_eq_one`,
  `not_exists_pow_two_pow_eq_of_valuation_sub_one_eq_one`,
  `not_exists_pow_two_eq_indepCountTorus_of_padicValInt_eq_one`.
- **Transfer-matrix and strip $p$-adic trace limits**:
  `padicTransferTraceLimit`, `padicGridTraceLimit`,
  `tendsto_trace_transferMatrix_pow_padicTransferTraceLimit`,
  `padicTransferTraceLimit_sub_trace_dvd`, `padicHardCoreConst_sub_padicTransferTraceLimit_dvd`,
  `algebraMap_padicTransferTraceLimit_eq_sum_teichmullerLift`,
  `exists_localField_padicTransferTraceLimit_eq_sum_teichmullerLift`,
  `isAlgebraic_padicTransferTraceLimit`,
  `tendsto_trace_gridTransferMatrix_pow_padicGridTraceLimit`,
  `padicGridTraceLimit_sub_trace_dvd`,
  `algebraMap_padicGridTraceLimit_eq_sum_teichmullerLift`,
  `exists_localField_padicGridTraceLimit_eq_sum_teichmullerLift`,
  `isAlgebraic_padicGridTraceLimit`.

## Source correspondence

Corresponds to `v6.tex` (lines 1018–1095):
- `\label{prop:kappa_p_exists}`: `padicHardCoreConst` through
  `valuation_padicHardCoreConst_sub_one_eq_padicValInt_of_isTamePrime`.
- `\label{ex:A1alg}` and unlabelled remark (`v6.tex:1035–1037`):
  `padicHardCoreConst_one_eq_padicTraceLimit` through
  `ringHom_goldenRatio_adjoin_sqrt_five_ne_padicHardCoreConst_one_eleven`.
- `\label{prop:rootexist}`: `valuation_log_eq_of_odd` through
  `not_exists_pow_two_eq_indepCountTorus_of_padicValInt_eq_one`.
- `\label{prop:beta}` and `\label{rem:beta_teich}`: `padicTransferTraceLimit` through
  `isAlgebraic_padicTransferTraceLimit`.
- `\label{prop:betaM}`: `padicGridTraceLimit` through `isAlgebraic_padicGridTraceLimit`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_28332

open Filter IsLocalRing Matrix Polynomial Topology ValuativeRel
open scoped IntermediateField

/-! ### 1. The $p$-adic Hard-Core Companion $\kappa_d^{(p)}$ -/

private theorem pow_dvd_indepCountTorus_prime_pow_succ_sub (d p : ℕ) [Fact p.Prime] (i : ℕ) :
    ((p : ℤ) ^ i) ∣
      ((indepCountTorus d (p ^ (i + 1)) : ℤ) - (indepCountTorus d (p ^ i) : ℤ)) := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · rcases eq_or_ne d 0 with rfl | hd0
    · have hp : 1 ≤ p := (Fact.out : p.Prime).pos
      rw [indepCountTorus_zero_left (Nat.one_le_pow _ _ hp),
        indepCountTorus_zero_left (Nat.one_le_pow _ _ hp), sub_self]
      exact dvd_zero _
    · have hmod := indepCountTorus_prime_pow_modEq (Nat.one_le_iff_ne_zero.mpr hd0)
        (Fact.out : p.Prime) (by omega : 2 ≤ i + 1)
      rw [Nat.add_sub_cancel] at hmod
      exact (pow_dvd_pow (p : ℤ) i.le_succ).trans hmod.symm.dvd

private noncomputable def padicHardCoreConstAux (d p : ℕ) [Fact p.Prime] : ℤ_[p] :=
  PadicInt.ofIntSeq (fun k ↦ (indepCountTorus d (p ^ k) : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ p
      (pow_dvd_indepCountTorus_prime_pow_succ_sub d p))

private theorem toZModPow_padicHardCoreConstAux (d p k : ℕ) [Fact p.Prime] :
    PadicInt.toZModPow k (padicHardCoreConstAux d p) =
      (indepCountTorus d (p ^ k) : ZMod (p ^ k)) := by
  dsimp only [padicHardCoreConstAux]
  simpa using PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub
    (fun i ↦ (indepCountTorus d (p ^ i) : ℤ)) p
    (pow_dvd_indepCountTorus_prime_pow_succ_sub d p) k

private theorem padicHardCoreConstAux_sub_dvd (d p k : ℕ) [Fact p.Prime] :
    ((p : ℤ_[p]) ^ k) ∣
      (padicHardCoreConstAux d p - (indepCountTorus d (p ^ k) : ℤ_[p])) := by
  rw [← PadicInt.toZModPow_eq_iff_dvd_sub, map_natCast, toZModPow_padicHardCoreConstAux]

private theorem tendsto_padicHardCoreConstAux (d p : ℕ) [Fact p.Prime] :
    Tendsto (fun k : ℕ ↦ (indepCountTorus d (p ^ k) : ℤ_[p])) atTop
      (𝓝 (padicHardCoreConstAux d p)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨m, fun k hk ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hdvd : (p : ℤ_[p]) ^ m ∣
      padicHardCoreConstAux d p - (indepCountTorus d (p ^ k) : ℤ_[p]) :=
    (pow_dvd_pow (p : ℤ_[p]) hk).trans (padicHardCoreConstAux_sub_dvd d p k)
  exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ m).mpr
    (Ideal.mem_span_singleton.mpr hdvd)).trans_lt hm

/-- The $p$-adic hard-core companion $\kappa_d^{(p)} \in \mathbb{Z}_p$, defined as the $p$-adic
limit of $k \mapsto a_d(p^k)$ in $\mathbb{Z}_p$. -/
noncomputable def padicHardCoreConst (d p : ℕ) [Fact p.Prime] : ℤ_[p] :=
  limUnder atTop (fun k : ℕ ↦ (indepCountTorus d (p ^ k) : ℤ_[p]))

/-- Definitional characterization of `padicHardCoreConst` as a topological limit in `ℤ_[p]`. -/
theorem padicHardCoreConst_def (d p : ℕ) [Fact p.Prime] :
    padicHardCoreConst d p =
      limUnder atTop (fun k : ℕ ↦ (indepCountTorus d (p ^ k) : ℤ_[p])) := by
  rfl

private theorem padicHardCoreConst_eq_aux (d p : ℕ) [Fact p.Prime] :
    padicHardCoreConst d p = padicHardCoreConstAux d p :=
  (tendsto_padicHardCoreConstAux d p).limUnder_eq

/-- For every dimension `d` and prime `p`, the prime-power torus independent-set counts `a_d(p^k)`
converge in `ℤ_[p]` to `padicHardCoreConst d p`. -/
theorem tendsto_indepCountTorus_padicHardCoreConst (d p : ℕ) [Fact p.Prime] :
    Tendsto (fun k : ℕ ↦ (indepCountTorus d (p ^ k) : ℤ_[p])) atTop
      (𝓝 (padicHardCoreConst d p)) := by
  rw [padicHardCoreConst_eq_aux]
  exact tendsto_padicHardCoreConstAux d p

/-- Uniqueness of the $p$-adic limit `padicHardCoreConst d p`. -/
theorem eq_padicHardCoreConst_of_tendsto (d p : ℕ) [Fact p.Prime] {z : ℤ_[p]}
    (hz : Tendsto (fun k : ℕ ↦ (indepCountTorus d (p ^ k) : ℤ_[p])) atTop (𝓝 z)) :
    z = padicHardCoreConst d p :=
  tendsto_nhds_unique hz (tendsto_indepCountTorus_padicHardCoreConst d p)

/-- Truncating `padicHardCoreConst d p` modulo $p^k$ recovers $a_d(p^k) \bmod p^k$. -/
@[simp, grind =]
theorem toZModPow_padicHardCoreConst (d p k : ℕ) [Fact p.Prime] :
    PadicInt.toZModPow k (padicHardCoreConst d p) =
      (indepCountTorus d (p ^ k) : ZMod (p ^ k)) := by
  rw [padicHardCoreConst_eq_aux]
  exact toZModPow_padicHardCoreConstAux d p k

/-- At dimension `d = 0`, `padicHardCoreConst 0 p = 2` since `a_0(p^k) = 2` for every `k`. -/
@[simp, grind =]
theorem padicHardCoreConst_zero_left (p : ℕ) [Fact p.Prime] :
    padicHardCoreConst 0 p = 2 := by
  symm
  refine eq_padicHardCoreConst_of_tendsto 0 p ?_
  have hconst : (fun k : ℕ ↦ (indepCountTorus 0 (p ^ k) : ℤ_[p])) = fun _ ↦ 2 := by
    funext k
    rw [indepCountTorus_zero_left (Nat.one_le_pow k p (Fact.out : p.Prime).pos)]
    norm_num
  rw [hconst]
  exact tendsto_const_nhds

/-- For every `d`, prime `p`, and `k`, $p^k$ divides $\kappa_d^{(p)} - a_d(p^k)$ in $\mathbb{Z}_p$.
-/
theorem padicHardCoreConst_sub_indepCountTorus_dvd (d p k : ℕ) [Fact p.Prime] :
    ((p : ℤ_[p]) ^ k) ∣ (padicHardCoreConst d p - (indepCountTorus d (p ^ k) : ℤ_[p])) := by
  rw [padicHardCoreConst_eq_aux]
  exact padicHardCoreConstAux_sub_dvd d p k

/-- Sharp $p^{k+1}$ congruence for $d \ge 1$ and $k \ge 1$: since $a_d(p^{k+1}) \equiv a_d(p^k)
\pmod{p^{k+1}}$, $p^{k+1}$ already divides $\kappa_d^{(p)} - a_d(p^k)$ in $\mathbb{Z}_p$. -/
theorem padicHardCoreConst_sub_indepCountTorus_succ_dvd {d p k : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    (hk : 1 ≤ k) :
    ((p : ℤ_[p]) ^ (k + 1)) ∣ (padicHardCoreConst d p - (indepCountTorus d (p ^ k) : ℤ_[p])) := by
  have hmod := indepCountTorus_prime_pow_modEq hd (Fact.out : p.Prime) (by omega : 2 ≤ k + 1)
  rw [Nat.add_sub_cancel] at hmod
  have hdvd_int : ((p : ℤ_[p]) ^ (k + 1)) ∣
      ((indepCountTorus d (p ^ (k + 1)) : ℤ_[p]) - (indepCountTorus d (p ^ k) : ℤ_[p])) := by
    simpa only [map_pow, map_natCast, map_sub] using
      map_dvd (Int.castRingHom ℤ_[p]) hmod.symm.dvd
  have hsum := dvd_add (padicHardCoreConst_sub_indepCountTorus_dvd d p (k + 1)) hdvd_int
  simpa only [sub_add_sub_cancel] using hsum

/-- For every dimension `d ≥ 1` and prime `p`, $\kappa_d^{(p)} \in 1 + p\mathbb{Z}_p$, i.e.,
`p` divides `padicHardCoreConst d p - 1`. -/
theorem dvd_padicHardCoreConst_sub_one {d p : ℕ} [Fact p.Prime] (hd : 1 ≤ d) :
    (p : ℤ_[p]) ∣ (padicHardCoreConst d p - 1) := by
  have hdvd1 : (p : ℤ_[p]) ∣ (padicHardCoreConst d p - (indepCountTorus d p : ℤ_[p])) := by
    simpa using padicHardCoreConst_sub_indepCountTorus_dvd d p 1
  have hmod := indepCountTorus_prime_intCast_modEq_one hd (Fact.out : p.Prime)
  have hdvd2 : (p : ℤ_[p]) ∣ ((indepCountTorus d p : ℤ_[p]) - 1) := by
    simpa only [map_natCast, map_sub, map_one] using
      map_dvd (Int.castRingHom ℤ_[p]) hmod.symm.dvd
  simpa only [sub_add_sub_cancel] using dvd_add hdvd1 hdvd2

/-- For every `d ≥ 1` and prime `p`, `padicHardCoreConst d p` reduces to `1` modulo `p`. -/
@[simp, grind =]
theorem toZMod_padicHardCoreConst {d p : ℕ} [Fact p.Prime] (hd : 1 ≤ d) :
    PadicInt.toZMod (padicHardCoreConst d p) = 1 := by
  have h0 : PadicInt.toZMod (padicHardCoreConst d p - 1) = 0 :=
    (PadicInt.toZMod_eq_zero_iff_dvd _).mpr (dvd_padicHardCoreConst_sub_one hd)
  rwa [map_sub, map_one, sub_eq_zero] at h0

/-- For every `d ≥ 1` and prime `p`, `padicHardCoreConst d p` is a unit of `ℤ_[p]`. -/
theorem isUnit_padicHardCoreConst {d p : ℕ} [Fact p.Prime] (hd : 1 ≤ d) :
    IsUnit (padicHardCoreConst d p) := by
  have heq : padicHardCoreConst d p = 1 + (padicHardCoreConst d p - 1) := by ring
  rw [heq]
  exact PadicInt.isUnit_one_add_of_dvd (dvd_padicHardCoreConst_sub_one hd)

/-- If `p` is tame for dimension `d`, then $\kappa_d^{(p)} \neq 1$. -/
theorem padicHardCoreConst_ne_one_of_isTamePrime {d p : ℕ} [Fact p.Prime]
    (htame : IsTamePrime d p) : padicHardCoreConst d p ≠ 1 := by
  intro h1
  set r := padicValNat p (indepCountTorus d p - 1)
  have hp : p.Prime := Fact.out
  have hpk_pos : 1 ≤ p ^ (r + 1) := Nat.one_le_pow (r + 1) p hp.pos
  have h2 : 2 ≤ indepCountTorus d (p ^ (r + 1)) := two_le_indepCountTorus hpk_pos
  set N : ℕ := indepCountTorus d (p ^ (r + 1)) - 1
  have hN_pos : 1 ≤ N := by omega
  have hN_val : padicValNat p N = r := (isTamePrime_iff_padicValNat.mp htame).2 (r + 1) (by omega)
  have hdvd : ((p : ℤ_[p]) ^ (r + 1)) ∣
      (padicHardCoreConst d p - (indepCountTorus d (p ^ (r + 1)) : ℤ_[p])) :=
    padicHardCoreConst_sub_indepCountTorus_dvd d p (r + 1)
  have hcast : (1 : ℤ_[p]) - (indepCountTorus d (p ^ (r + 1)) : ℤ_[p]) = -(N : ℤ_[p]) := by
    have hN_eq : indepCountTorus d (p ^ (r + 1)) = N + 1 := by omega
    rw [hN_eq]; push_cast; ring
  rw [h1, hcast, dvd_neg, PadicInt.pow_p_dvd_natCast_iff] at hdvd
  have hle : r + 1 ≤ padicValNat p N := by
    rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega : N ≠ 0)]
    exact hdvd
  omega

/-- Tame $p$-adic valuation identity: if $p \in \mathrm{Tame}_d$, then
$\nu_p(\kappa_d^{(p)} - 1) = \nu_p(a_d(p) - 1)$. -/
theorem valuation_padicHardCoreConst_sub_one_of_isTamePrime {d p : ℕ} [Fact p.Prime]
    (htame : IsTamePrime d p) :
    (padicHardCoreConst d p - 1).valuation = padicValNat p (indepCountTorus d p - 1) := by
  set r := padicValNat p (indepCountTorus d p - 1)
  have hp : p.Prime := Fact.out
  have hpk_pos : 1 ≤ p ^ (r + 1) := Nat.one_le_pow (r + 1) p hp.pos
  have h2 : 2 ≤ indepCountTorus d (p ^ (r + 1)) := two_le_indepCountTorus hpk_pos
  set N : ℕ := indepCountTorus d (p ^ (r + 1)) - 1
  have hN_ne : N ≠ 0 := by omega
  have hN_val : padicValNat p N = r := (isTamePrime_iff_padicValNat.mp htame).2 (r + 1) (by omega)
  set x : ℤ_[p] := padicHardCoreConst d p - 1
  have hx_ne : x ≠ 0 := sub_ne_zero.mpr (padicHardCoreConst_ne_one_of_isTamePrime htame)
  have hy_ne : (N : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hN_ne
  have hy_val : (N : ℤ_[p]).valuation = r := by rw [PadicInt.valuation_natCast, hN_val]
  have hdiff_eq : x - (N : ℤ_[p]) =
      padicHardCoreConst d p - (indepCountTorus d (p ^ (r + 1)) : ℤ_[p]) := by
    have hN_eq : indepCountTorus d (p ^ (r + 1)) = N + 1 := by omega
    dsimp only [x]; rw [hN_eq]; push_cast; ring
  have hdvd : ((p : ℤ_[p]) ^ (r + 1)) ∣ (x - (N : ℤ_[p])) := by
    rw [hdiff_eq]; exact padicHardCoreConst_sub_indepCountTorus_dvd d p (r + 1)
  have hnorm_diff : ‖x - (N : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(r + 1 : ℕ) : ℤ) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ (r + 1)).mpr (Ideal.mem_span_singleton.mpr hdvd)
  have hnorm_y : ‖(N : ℤ_[p])‖ = (p : ℝ) ^ (-(r : ℤ)) := by
    rw [PadicInt.norm_eq_zpow_neg_valuation hy_ne, hy_val]
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlt : ‖x - (N : ℤ_[p])‖ < ‖(N : ℤ_[p])‖ := by
    rw [hnorm_y]
    exact hnorm_diff.trans_lt (zpow_lt_zpow_right₀ hp_gt_one (by omega))
  have hnorm_eq : ‖x‖ = ‖(N : ℤ_[p])‖ := by
    have hadd : x = (x - (N : ℤ_[p])) + (N : ℤ_[p]) := by ring
    rw [hadd, PadicInt.norm_add_eq_max_of_ne hlt.ne, max_eq_right hlt.le]
  rw [PadicInt.norm_eq_zpow_neg_valuation hx_ne, hnorm_y] at hnorm_eq
  have hinj := zpow_right_injective₀ (by positivity : (0 : ℝ) < p) hp_gt_one.ne' hnorm_eq
  omega

/-- Integer-valuation (`padicValInt`) formulation of
`valuation_padicHardCoreConst_sub_one_of_isTamePrime`. -/
theorem valuation_padicHardCoreConst_sub_one_eq_padicValInt_of_isTamePrime {d p : ℕ}
    [Fact p.Prime] (htame : IsTamePrime d p) :
    (padicHardCoreConst d p - 1).valuation =
      padicValInt p ((indepCountTorus d p : ℤ) - 1) := by
  rw [valuation_padicHardCoreConst_sub_one_of_isTamePrime htame,
    padicValInt_indepCountTorus_sub_one_eq_padicValNat p (Fact.out : p.Prime).pos]

/-- Coerced `ℚ_[p]`-valuation formulation of `valuation_padicHardCoreConst_sub_one_of_isTamePrime`.
-/
theorem padic_valuation_padicHardCoreConst_sub_one_of_isTamePrime {d p : ℕ} [Fact p.Prime]
    (htame : IsTamePrime d p) :
    ((padicHardCoreConst d p : ℚ_[p]) - 1).valuation =
      (padicValInt p ((indepCountTorus d p : ℤ) - 1) : ℤ) := by
  have hcoe : ((padicHardCoreConst d p : ℚ_[p]) - 1) =
      ((padicHardCoreConst d p - 1 : ℤ_[p]) : ℚ_[p]) := by push_cast; rfl
  rw [hcoe, PadicInt.valuation_coe,
    valuation_padicHardCoreConst_sub_one_eq_padicValInt_of_isTamePrime htame]

/-! ### 2. General Integrality and Algebraicity of $p$-adic Matrix Trace Limits -/

private theorem isIntegral_int_padicTraceLimit (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℤ) :
    IsIntegral ℤ (A.padicTraceLimit p : ℚ_[p]) := by
  obtain ⟨K, instField, instVal, instTop, hLocal, instAlg, hValExt, _, _, hmem, heq⟩ :=
    A.exists_localField_padicTraceLimit_eq_sum_teichmullerLift p
  let _ : Field K := instField
  let _ : ValuativeRel K := instVal
  let _ : TopologicalSpace K := instTop
  have _ : IsNonarchimedeanLocalField K := hLocal
  let _ : Algebra ℚ_[p] K := instAlg
  have _ : ValuativeExtension ℚ_[p] K := hValExt
  set q := Nat.card 𝓀[K]
  have hq : 1 < q := Finite.one_lt_card
  have hdeg : (X : ℤ[X]).degree < (X ^ q : ℤ[X]).degree := by
    rw [degree_X, degree_X_pow]
    exact_mod_cast hq
  have hP_monic : (X ^ q - X : ℤ[X]).Monic := (monic_X_pow q).sub_of_left hdeg
  have hteich_int : ∀ a : 𝓀[K], IsIntegral ℤ ((TauCeti.teichmullerLift K a : 𝒪[K]) : K) := by
    intro a
    refine ⟨X ^ q - X, hP_monic, ?_⟩
    have hpow : ((TauCeti.teichmullerLift K a : 𝒪[K]) : K) ^ q =
        ((TauCeti.teichmullerLift K a : 𝒪[K]) : K) := by
      exact_mod_cast TauCeti.teichmullerLift_pow_natCard K a
    simp [hpow]
  have hsum_int : ∀ s : Multiset 𝓀[K],
      IsIntegral ℤ (((s.map (TauCeti.teichmullerLift K)).sum : 𝒪[K]) : K) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using isIntegral_zero
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Subring.coe_add]
      exact (hteich_int a).add ih
  set y : ℚ_[p] := (A.padicTraceLimit p : ℚ_[p])
  have hK_int : IsIntegral ℤ (algebraMap ℚ_[p] K y) := by
    have hval : algebraMap ℚ_[p] K y =
        (((((A.charpoly.map (Int.castRingHom 𝓀[K])).roots).map
          (TauCeti.teichmullerLift K)).sum : 𝒪[K]) : K) :=
      congrArg Subtype.val heq
    rw [hval]
    exact hsum_int _
  rcases hK_int with ⟨P, hPm, hPeval⟩
  refine ⟨P, hPm, ?_⟩
  apply (algebraMap ℚ_[p] K).injective
  have hmap_eval := Polynomial.hom_eval₂ P (algebraMap ℤ ℚ_[p]) (algebraMap ℚ_[p] K) y
  rw [show (algebraMap ℚ_[p] K).comp (algebraMap ℤ ℚ_[p]) = algebraMap ℤ K from
    RingHom.ext_int _ _] at hmap_eval
  rw [map_zero, hmap_eval]
  exact hPeval

private theorem isAlgebraic_rat_of_isIntegral_int {A : Type*} [CommRing A] [Algebra ℚ A]
    {x : A} (hx : IsIntegral ℤ x) : IsAlgebraic ℚ x := by
  rcases hx with ⟨P, hPm, hPeval⟩
  refine IsIntegral.isAlgebraic ⟨P.map (algebraMap ℤ ℚ), hPm.map (algebraMap ℤ ℚ), ?_⟩
  rwa [Polynomial.eval₂_map,
    show (algebraMap ℚ A).comp (algebraMap ℤ ℚ) = algebraMap ℤ A from RingHom.ext_int _ _]

/-! ### 3. One-Dimensional Teichmüller Formula (`d = 1`) and the $11$-adic Counterexample -/

private abbrev fibMatrix : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![(1 : ℤ), 1], ![1, 0]]

private theorem fibMatrix_charpoly : fibMatrix.charpoly = X ^ 2 - X - 1 := by
  rw [Matrix.charpoly_fin_two]
  simp [fibMatrix]
  ring

private theorem fibMatrix_trace_pow (n : ℕ) : (fibMatrix ^ n).trace = (Nat.lucas n : ℤ) := by
  have hsq : fibMatrix ^ 2 = fibMatrix + 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  induction n using Nat.twoStepInduction with
  | zero => rw [Nat.lucas_zero]; decide
  | one => rw [Nat.lucas_one]; decide
  | more k ih0 ih1 =>
    have hpow : fibMatrix ^ (k + 2) = fibMatrix ^ k + fibMatrix ^ (k + 1) := by
      calc fibMatrix ^ (k + 2) = fibMatrix ^ k * fibMatrix ^ 2 := pow_add fibMatrix k 2
        _ = fibMatrix ^ k * (fibMatrix + 1) := by rw [hsq]
        _ = fibMatrix ^ k + fibMatrix ^ (k + 1) := by rw [mul_add, mul_one, ← pow_succ, add_comm]
    rw [hpow, Matrix.trace_add, ih0, ih1, Nat.lucas_add_two, Nat.cast_add]

/-- In dimension $d = 1$, $\kappa_1^{(p)}$ coincides with the $p$-adic trace limit of the
Fibonacci matrix $\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$. -/
theorem padicHardCoreConst_one_eq_padicTraceLimit (p : ℕ) [Fact p.Prime] :
    padicHardCoreConst 1 p = (Matrix.of ![![(1 : ℤ), 1], ![1, 0]]).padicTraceLimit p := by
  symm
  refine (fibMatrix.eq_padicTraceLimit_of_tendsto p ?_).symm
  refine (tendsto_indepCountTorus_padicHardCoreConst 1 p).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hpk2 : 2 ≤ p ^ k :=
    le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  rw [indepCountTorus_one_eq_lucas hpk2, ← Int.cast_natCast (Nat.lucas (p ^ k)),
    ← fibMatrix_trace_pow (p ^ k)]

/-- In any compatible nonarchimedean local field extension $L / \mathbb{Q}_p$ containing two
distinct roots $\alpha, \beta \in \mathcal{O}_L^\times$ of $X^2 - X - 1 = 0$, the image of
$\kappa_1^{(p)}$ in $L$ equals $\omega_L(\bar\alpha) + \omega_L(\bar\beta)$. -/
theorem algebraMap_padicHardCoreConst_one_eq_add_teichmullerLift (p : ℕ) [Fact p.Prime]
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    {α β : 𝒪[L]ˣ}
    (hα : (((α : 𝒪[L]) : L)) ^ 2 - ((α : 𝒪[L]) : L) - 1 = 0)
    (hβ : (((β : 𝒪[L]) : L)) ^ 2 - ((β : 𝒪[L]) : L) - 1 = 0)
    (hαβ : α ≠ β) :
    algebraMap ℚ_[p] L (padicHardCoreConst 1 p : ℚ_[p]) =
      (TauCeti.teichmullerLift L (residue 𝒪[L] (α : 𝒪[L])) : L) +
        (TauCeti.teichmullerLift L (residue 𝒪[L] (β : 𝒪[L])) : L) := by
  set a : 𝒪[L] := (α : 𝒪[L])
  set b : 𝒪[L] := (β : 𝒪[L])
  have hab_ne : (a : L) ≠ (b : L) := fun heq ↦ hαβ (Units.ext (Subtype.ext heq))
  have hsum_L : (a : L) + (b : L) = 1 := by
    have hmul : ((a : L) - (b : L)) * ((a : L) + (b : L) - 1) = 0 := by
      linear_combination hα - hβ
    exact eq_of_sub_eq_zero ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hab_ne))
  have hprod_L : (a : L) * (b : L) = -1 := by
    have hb_eq : (b : L) = 1 - (a : L) := by linear_combination hsum_L
    rw [hb_eq]
    linear_combination -hα
  have hsum_O : a + b = 1 := Subtype.ext (by exact_mod_cast hsum_L)
  have hprod_O : a * b = -1 := Subtype.ext (by exact_mod_cast hprod_L)
  have hfac_L : fibMatrix.charpoly.map (Int.castRingHom L) =
      (X - C (a : L)) * (X - C (b : L)) := by
    rw [fibMatrix_charpoly]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    calc (X : L[X]) ^ 2 - X - 1
      _ = X ^ 2 - C (1 : L) * X + C (-1 : L) := by simp; ring
      _ = X ^ 2 - C ((a : L) + (b : L)) * X + C ((a : L) * (b : L)) := by rw [hsum_L, hprod_L]
      _ = (X - C (a : L)) * (X - C (b : L)) := by simp only [map_add, map_mul]; ring
  have hsplit : (fibMatrix.charpoly.map (Int.castRingHom L)).Splits := by
    rw [hfac_L]
    exact (Splits.X_sub_C (a : L)).mul (Splits.X_sub_C (b : L))
  have hfac_k : fibMatrix.charpoly.map (Int.castRingHom 𝓀[L]) =
      (X - C (residue 𝒪[L] a)) * (X - C (residue 𝒪[L] b)) := by
    have hsum_k : residue 𝒪[L] a + residue 𝒪[L] b = 1 := by
      rw [← map_add, hsum_O, map_one]
    have hprod_k : residue 𝒪[L] a * residue 𝒪[L] b = -1 := by
      rw [← map_mul, hprod_O, map_neg, map_one]
    rw [fibMatrix_charpoly]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    calc (X : 𝓀[L][X]) ^ 2 - X - 1
      _ = X ^ 2 - C (1 : 𝓀[L]) * X + C (-1 : 𝓀[L]) := by simp; ring
      _ = X ^ 2 - C (residue 𝒪[L] a + residue 𝒪[L] b) * X +
            C (residue 𝒪[L] a * residue 𝒪[L] b) := by rw [hsum_k, hprod_k]
      _ = (X - C (residue 𝒪[L] a)) * (X - C (residue 𝒪[L] b)) := by
            simp only [map_add, map_mul]; ring
  have hroots_k : (fibMatrix.charpoly.map (Int.castRingHom 𝓀[L])).roots =
      {residue 𝒪[L] a, residue 𝒪[L] b} := by
    rw [hfac_k, Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  rw [padicHardCoreConst_one_eq_padicTraceLimit p,
    Matrix.algebraMap_padicTraceLimit_eq_sum_teichmullerLift p fibMatrix hsplit, hroots_k]
  simp [Multiset.insert_eq_cons]

/-- For every prime $p \neq 5$, $X^2 - X - 1$ splits into distinct unit roots
$\alpha, \beta \in \mathcal{O}_L^\times$ with distinct residue images in a finite local field
extension $L / \mathbb{Q}_p$, and $\kappa_1^{(p)} = \omega_L(\bar\alpha) + \omega_L(\bar\beta)$.
-/
theorem exists_roots_padicHardCoreConst_one_eq_add_teichmullerLift {p : ℕ} [Fact p.Prime]
    (hp5 : p ≠ 5) :
    ∃ (L : Type) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra ℚ_[p] L) (_ : ValuativeExtension ℚ_[p] L)
      (α β : 𝒪[L]ˣ),
      Module.Finite ℚ_[p] L ∧
      (((α : 𝒪[L]) : L)) ^ 2 - ((α : 𝒪[L]) : L) - 1 = 0 ∧
      (((β : 𝒪[L]) : L)) ^ 2 - ((β : 𝒪[L]) : L) - 1 = 0 ∧
      residue 𝒪[L] (α : 𝒪[L]) ≠ residue 𝒪[L] (β : 𝒪[L]) ∧
      algebraMap ℚ_[p] L (padicHardCoreConst 1 p : ℚ_[p]) =
        (TauCeti.teichmullerLift L (residue 𝒪[L] (α : 𝒪[L])) : L) +
          (TauCeti.teichmullerLift L (residue 𝒪[L] (β : 𝒪[L])) : L) := by
  let fQp : ℚ_[p][X] := fibMatrix.charpoly.map (Int.castRingHom ℚ_[p])
  let L : Type := fQp.SplittingField
  have hFin : Module.Finite ℚ_[p] L := inferInstance
  let vRel : ValuativeRel L := TauCeti.algebraicExtensionValuativeRel ℚ_[p] L
  let topL : TopologicalSpace L := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] L
  have hLocal : @IsNonarchimedeanLocalField L _ vRel topL :=
    TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] L
  have hValExt : @ValuativeExtension ℚ_[p] L _ _ _ vRel _ :=
    TauCeti.algebraicExtension_valuativeExtension ℚ_[p] L
  let _ : ValuativeRel L := vRel
  let _ : TopologicalSpace L := topL
  have _ : IsNonarchimedeanLocalField L := hLocal
  have _ : ValuativeExtension ℚ_[p] L := hValExt
  have : CharP 𝓀[L] p := TauCeti.charP_residueField L p
  set fL : L[X] := fibMatrix.charpoly.map (Int.castRingHom L)
  have hfL_map : fQp.map (algebraMap ℚ_[p] L) = fL := by
    dsimp [fQp, fL]
    rw [Polynomial.map_map]
    exact congrArg fibMatrix.charpoly.map (RingHom.ext_int _ _)
  have hsplit : fL.Splits := by rw [← hfL_map]; exact Polynomial.SplittingField.splits fQp
  have hfL_monic : fL.Monic := fibMatrix.charpoly_monic.map (Int.castRingHom L)
  have hcard : fL.roots.card = 2 := by
    rw [← hsplit.natDegree_eq_card_roots]
    dsimp [fL]
    rw [← Matrix.charpoly_map, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨r₁, r₂, hroots⟩ := Multiset.card_eq_two.mp hcard
  have hfL_eq : fL = (X - C r₁) * (X - C r₂) := by
    rw [hsplit.eq_prod_roots_of_monic hfL_monic, hroots]
    simp [Multiset.insert_eq_cons]
  have hfL_explicit : fL = X ^ 2 - X - 1 := by
    dsimp [fL]; rw [fibMatrix_charpoly]; simp
  have hmul_expand : (X - C r₁) * (X - C r₂) = X ^ 2 - C (r₁ + r₂) * X + C (r₁ * r₂) := by
    simp only [map_add, map_mul]; ring
  have hsum : r₁ + r₂ = 1 := by
    have hc1 := congrArg (fun P : L[X] ↦ P.coeff 1) (hfL_explicit.symm.trans hfL_eq)
    rw [hmul_expand] at hc1
    simp only [coeff_sub, coeff_add, coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte, coeff_X_one,
      coeff_one, one_ne_zero, coeff_C_mul, coeff_C_succ] at hc1
    linear_combination hc1
  have hprod : r₁ * r₂ = -1 := by
    have hc0 := congrArg (fun P : L[X] ↦ P.coeff 0) (hfL_explicit.symm.trans hfL_eq)
    rw [hmul_expand] at hc0
    simp only [coeff_sub, coeff_add, coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte, coeff_X_zero,
      coeff_one, coeff_C_mul, coeff_C_zero] at hc0
    linear_combination -hc0
  have hr₁_eq : r₁ ^ 2 - r₁ - 1 = 0 := by
    have h := congrArg (Polynomial.eval r₁) (hfL_explicit.symm.trans hfL_eq)
    simpa using h
  have hr₂_eq : r₂ ^ 2 - r₂ - 1 = 0 := by
    have h := congrArg (Polynomial.eval r₂) (hfL_explicit.symm.trans hfL_eq)
    simpa using h
  set fO : 𝒪[L][X] := fibMatrix.charpoly.map (Int.castRingHom 𝒪[L])
  have hfO_monic : fO.Monic := fibMatrix.charpoly_monic.map (Int.castRingHom 𝒪[L])
  have hfO_map : fO.map (algebraMap 𝒪[L] L) = fL := by
    dsimp [fO, fL]
    rw [Polynomial.map_map]
    exact congrArg fibMatrix.charpoly.map (RingHom.ext_int _ _)
  have hr₁_mem : r₁ ∈ 𝒪[L] := by
    have hroot : IsRoot (fO.map (algebraMap 𝒪[L] L)) r₁ := by
      rw [hfO_map, hfL_eq]; simp
    exact (Valuation.mem_integer_iff _ _).mpr
      ((Valuation.integer.integers (valuation L)).isIntegral_iff_v_le_one.mp
        ⟨fO, hfO_monic, by rwa [eval₂_eq_eval_map]⟩)
  have hr₂_mem : r₂ ∈ 𝒪[L] := by
    have hroot : IsRoot (fO.map (algebraMap 𝒪[L] L)) r₂ := by
      rw [hfO_map, hfL_eq]; simp
    exact (Valuation.mem_integer_iff _ _).mpr
      ((Valuation.integer.integers (valuation L)).isIntegral_iff_v_le_one.mp
        ⟨fO, hfO_monic, by rwa [eval₂_eq_eval_map]⟩)
  let a₁ : 𝒪[L] := ⟨r₁, hr₁_mem⟩
  let a₂ : 𝒪[L] := ⟨r₂, hr₂_mem⟩
  have ha_mul₁ : a₁ * (-a₂) = 1 := Subtype.ext (by simp [a₁, a₂, hprod])
  have ha_mul₂ : a₂ * (-a₁) = 1 := Subtype.ext (by simp [a₁, a₂, mul_comm r₂ r₁, hprod])
  let α : 𝒪[L]ˣ := Units.mkOfMulEqOne a₁ (-a₂) ha_mul₁
  let β : 𝒪[L]ˣ := Units.mkOfMulEqOne a₂ (-a₁) ha_mul₂
  have hres_ne : residue 𝒪[L] (α : 𝒪[L]) ≠ residue 𝒪[L] (β : 𝒪[L]) := by
    intro hres_eq
    have hdisc_O : (a₁ - a₂) ^ 2 = (5 : 𝒪[L]) := Subtype.ext <| by
      change (r₁ - r₂) ^ 2 = (5 : L)
      linear_combination (r₁ + r₂ + 1) * hsum - 4 * hprod
    have h5_zero : (5 : 𝓀[L]) = 0 := by
      have h := congrArg (residue 𝒪[L]) hdisc_O
      rw [map_pow, map_sub, map_ofNat] at h
      change (residue 𝒪[L] (α : 𝒪[L]) - residue 𝒪[L] (β : 𝒪[L])) ^ 2 = 5 at h
      rw [hres_eq, sub_self, zero_pow (by decide)] at h
      exact h.symm
    have hp_dvd : p ∣ 5 :=
      (CharP.cast_eq_zero_iff 𝓀[L] p 5).mp (by simpa using h5_zero)
    exact hp5 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_five).mp hp_dvd)
  have hαβ : α ≠ β := fun heq ↦ hres_ne (by rw [heq])
  refine ⟨L, inferInstance, vRel, topL, hLocal, inferInstance, hValExt, α, β, hFin, hr₁_eq,
    hr₂_eq, hres_ne,
    algebraMap_padicHardCoreConst_one_eq_add_teichmullerLift p hr₁_eq hr₂_eq hαβ⟩

/-- For every prime $p$, the one-dimensional $p$-adic companion $\kappa_1^{(p)}$ is an algebraic
integer (in particular, algebraic over $\mathbb{Q}$). -/
theorem isIntegral_padicHardCoreConst_one (p : ℕ) [Fact p.Prime] :
    IsIntegral ℤ (padicHardCoreConst 1 p : ℚ_[p]) := by
  rw [padicHardCoreConst_one_eq_padicTraceLimit p]
  exact isIntegral_int_padicTraceLimit p fibMatrix

/-- For every prime $p$ (and in particular every $p \neq 5$), $\kappa_1^{(p)} \in \mathbb{Q}_p$ is
algebraic over $\mathbb{Q}$. -/
theorem isAlgebraic_padicHardCoreConst_one (p : ℕ) [Fact p.Prime] :
    IsAlgebraic ℚ (padicHardCoreConst 1 p : ℚ_[p]) :=
  isAlgebraic_rat_of_isIntegral_int (isIntegral_padicHardCoreConst_one p)

local instance instPadicCompanionFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- At the split prime $p = 11$, $\kappa_1^{(11)} \equiv 1 \pmod{11}$. -/
theorem toZMod_padicHardCoreConst_one_eleven :
    PadicInt.toZMod (padicHardCoreConst 1 11) = 1 :=
  toZMod_padicHardCoreConst (le_refl 1)

/-- Every $11$-adic integer root $x \in \mathbb{Z}_{11}$ of $x^2 - x - 1 = 0$ reduces to $4$ or $8$
modulo $11$. -/
theorem toZMod_eq_four_or_eight_of_sq_sub_self_sub_one_eq_zero {x : ℤ_[11]}
    (hx : x ^ 2 - x - 1 = 0) :
    PadicInt.toZMod x = 4 ∨ PadicInt.toZMod x = 8 := by
  have hmod : (PadicInt.toZMod x) ^ 2 - PadicInt.toZMod x - 1 = 0 := by
    simpa using congrArg PadicInt.toZMod hx
  generalize PadicInt.toZMod x = a at hmod ⊢
  revert a
  decide

/-- The $11$-adic companion $\kappa_1^{(11)}$ does not satisfy $x^2 - x - 1 = 0$ in
$\mathbb{Z}_{11}$. -/
theorem padicHardCoreConst_one_eleven_sq_sub_self_sub_one_ne_zero :
    (padicHardCoreConst 1 11) ^ 2 - padicHardCoreConst 1 11 - 1 ≠ 0 := by
  intro hroot
  rcases toZMod_eq_four_or_eight_of_sq_sub_self_sub_one_eq_zero hroot with h4 | h8 <;>
    rw [toZMod_padicHardCoreConst_one_eleven] at *
  · revert h4; decide
  · revert h8; decide

/-- No ring homomorphism $\varphi : R \to \mathbb{Q}_{11}$ can map a root $\gamma \in R$ of
$\gamma^2 - \gamma - 1 = 0$ (such as $\kappa_1 = \frac{1 + \sqrt{5}}{2} \in \mathbb{Q}(\sqrt{5})$)
to $\kappa_1^{(11)}$. -/
theorem ringHom_ne_padicHardCoreConst_one_eleven_of_sq_sub_self_sub_one_eq_zero
    {R : Type*} [CommRing R] (φ : R →+* ℚ_[11]) {γ : R} (hγ : γ ^ 2 - γ - 1 = 0) :
    φ γ ≠ (padicHardCoreConst 1 11 : ℚ_[11]) := by
  intro heq
  have h0 : ((padicHardCoreConst 1 11 : ℚ_[11]) ^ 2 -
      (padicHardCoreConst 1 11 : ℚ_[11]) - 1) = 0 := by
    rw [← heq, ← map_one φ, ← map_pow, ← map_sub, ← map_sub, hγ, map_zero]
  have hint : (padicHardCoreConst 1 11) ^ 2 - padicHardCoreConst 1 11 - 1 = 0 :=
    Subtype.val_injective (by simpa using h0)
  exact padicHardCoreConst_one_eleven_sq_sub_self_sub_one_ne_zero hint

/-- For any ring embedding $\varphi : \mathbb{Q}(\sqrt{5}) \hookrightarrow \mathbb{Q}_{11}$, the
image of $\kappa_1 = \frac{1 + \sqrt{5}}{2} \in \mathbb{Q}(\sqrt{5})$ differs from
$\kappa_1^{(11)}$. -/
theorem ringHom_goldenRatio_adjoin_sqrt_five_ne_padicHardCoreConst_one_eleven
    (φ : ℚ⟮Real.sqrt 5⟯ →+* ℚ_[11]) :
    φ ((1 + IntermediateField.AdjoinSimple.gen ℚ (Real.sqrt 5)) / 2) ≠
      (padicHardCoreConst 1 11 : ℚ_[11]) := by
  refine ringHom_ne_padicHardCoreConst_one_eleven_of_sq_sub_self_sub_one_eq_zero φ ?_
  apply Subtype.ext
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  push_cast
  change ((1 + Real.sqrt 5) / 2) ^ 2 - (1 + Real.sqrt 5) / 2 - 1 = 0
  linear_combination (1 / 4 : ℝ) * hsq5

/-! ### 4. $p$-adic Unit Root Criteria and Torus Root Obstructions -/

/-- For an odd prime $p$ and $u \in 1 + p\mathbb{Z}_p$ with $u \neq 1$, the $p$-adic logarithm
preserves valuation: $\nu_p(\log_p u) = \nu_p(u - 1)$. -/
theorem valuation_log_eq_of_odd {p : ℕ} [Fact p.Prime] (hp_odd : Odd p) {u : ℤ_[p]}
    (hu : (p : ℤ_[p]) ∣ (u - 1)) (hu1 : u ≠ 1) :
    (NormedSpace.log (u : ℚ_[p])).valuation = ((u - 1).valuation : ℤ) := by
  have hp : p.Prime := Fact.out
  have hp_two_le := hp.two_le
  have hp2 : p ≠ 2 := fun h2 ↦ by subst h2; exact Nat.not_odd_iff.mpr rfl hp_odd
  have hi : 1 < (p - 1) * 1 := by omega
  have hnorm_le : ‖(u : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
    have hcoe : (u : ℚ_[p]) - 1 = ((u - 1 : ℤ_[p]) : ℚ_[p]) := by push_cast; rfl
    rw [hcoe, PadicInt.norm_coe]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow _ 1).mpr
      (by rw [pow_one, Ideal.mem_span_singleton]; exact hu)
  have hnorm_log : ‖NormedSpace.log (u : ℚ_[p])‖ = ‖(u : ℚ_[p]) - 1‖ :=
    Padic.norm_log hi hnorm_le
  have hsub_ne : (u : ℚ_[p]) - 1 ≠ 0 := by
    intro h0
    apply hu1
    exact Subtype.val_injective (sub_eq_zero.mp h0)
  have hlog_ne : NormedSpace.log (u : ℚ_[p]) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_log
    exact hsub_ne (norm_eq_zero.mp hnorm_log.symm)
  have hcoe_sub : (u : ℚ_[p]) - 1 = ((u - 1 : ℤ_[p]) : ℚ_[p]) := by push_cast; rfl
  rw [Padic.norm_eq_zpow_neg_valuation hlog_ne,
    Padic.norm_eq_zpow_neg_valuation hsub_ne, hcoe_sub, PadicInt.valuation_coe] at hnorm_log
  have hp_gt_one : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hinj := zpow_right_injective₀ (by positivity : (0 : ℝ) < p) hp_gt_one.ne' hnorm_log
  linarith

/-- Any $p^r$-th root $v \in \mathbb{Z}_p$ of an element $u \in 1 + p\mathbb{Z}_p$ automatically
lies in $1 + p\mathbb{Z}_p$. -/
theorem dvd_sub_one_of_pow_prime_pow_eq {p : ℕ} [Fact p.Prime] {u v : ℤ_[p]}
    (hu : (p : ℤ_[p]) ∣ (u - 1)) {r : ℕ} (hv : v ^ (p ^ r) = u) :
    (p : ℤ_[p]) ∣ (v - 1) := by
  have hfermat : ∀ (a : ZMod p) (m : ℕ), a ^ (p ^ m) = a := by
    intro a m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_mul, ZMod.pow_card, ih]
  have hu_mod : PadicInt.toZMod u = 1 := by
    have h0 := (PadicInt.toZMod_eq_zero_iff_dvd _).mpr hu
    rwa [map_sub, map_one, sub_eq_zero] at h0
  have hv_mod : PadicInt.toZMod v = 1 := by
    calc PadicInt.toZMod v = (PadicInt.toZMod v) ^ (p ^ r) := (hfermat _ r).symm
      _ = PadicInt.toZMod (v ^ (p ^ r)) := (map_pow _ _ _).symm
      _ = PadicInt.toZMod u := by rw [hv]
      _ = 1 := hu_mod
  exact (PadicInt.toZMod_eq_zero_iff_dvd _).mp (by rw [map_sub, map_one, hv_mod, sub_self])

private theorem map_powMonoidHom_prime_pow_unitsPrincipal {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (r : ℕ) :
    (TauCeti.unitsPrincipal p 1).map (powMonoidHom (p ^ r)) =
      TauCeti.unitsPrincipal p (r + 1) := by
  induction r with
  | zero =>
    ext x
    simp [powMonoidHom]
  | succ r ih =>
    have hcomp : powMonoidHom (α := ℤ_[p]ˣ) (p ^ (r + 1)) =
        (powMonoidHom p).comp (powMonoidHom (p ^ r)) := by
      ext x
      simp [powMonoidHom, pow_succ, pow_mul]
    rw [hcomp, ← Subgroup.map_map, ih]
    exact TauCeti.map_powMonoidHom_unitsPrincipal (Nat.succ_pos r) (fun h2 ↦ absurd h2 hp2)

/-- General odd-prime $p$-adic unit root criterion: for an odd prime $p$, $u \in 1 + p\mathbb{Z}_p$,
and $r \in \mathbb{N}$, $u$ has a $p^r$-th root in $\mathbb{Z}_p$ if and only if
$p^{r+1} \mid (u - 1)$. -/
theorem exists_pow_prime_pow_eq_iff_dvd {p : ℕ} [Fact p.Prime] (hp_odd : Odd p) {u : ℤ_[p]}
    (hu : (p : ℤ_[p]) ∣ (u - 1)) (r : ℕ) :
    (∃ v : ℤ_[p], v ^ (p ^ r) = u) ↔ ((p : ℤ_[p]) ^ (r + 1)) ∣ (u - 1) := by
  have hp2 : p ≠ 2 := fun h2 ↦ by subst h2; exact Nat.not_odd_iff.mpr rfl hp_odd
  let u₀ : ℤ_[p]ˣ := (TauCeti.unitsPrincipalMk one_ne_zero (by simpa using hu)).1
  have hu₀_val : (u₀ : ℤ_[p]) = u :=
    TauCeti.coe_unitsPrincipalMk one_ne_zero (by simpa using hu)
  constructor
  · rintro ⟨v, hv⟩
    have hv_dvd : (p : ℤ_[p]) ∣ (v - 1) := dvd_sub_one_of_pow_prime_pow_eq hu hv
    let v₀ : ℤ_[p]ˣ := (TauCeti.unitsPrincipalMk one_ne_zero (by simpa using hv_dvd)).1
    have hv₀_val : (v₀ : ℤ_[p]) = v :=
      TauCeti.coe_unitsPrincipalMk one_ne_zero (by simpa using hv_dvd)
    have hv₀_mem : v₀ ∈ TauCeti.unitsPrincipal p 1 :=
      (TauCeti.unitsPrincipalMk one_ne_zero (by simpa using hv_dvd)).2
    have hpow_eq : v₀ ^ (p ^ r) = u₀ :=
      Units.ext (by rw [Units.val_pow_eq_pow_val, hv₀_val, hu₀_val, hv])
    have hu₀_mem : u₀ ∈ TauCeti.unitsPrincipal p (r + 1) := by
      rw [← map_powMonoidHom_prime_pow_unitsPrincipal hp2 r]
      exact ⟨v₀, hv₀_mem, hpow_eq⟩
    rwa [TauCeti.mem_unitsPrincipal_iff, hu₀_val] at hu₀_mem
  · intro hdvd
    have hu₀_mem : u₀ ∈ TauCeti.unitsPrincipal p (r + 1) := by
      rwa [TauCeti.mem_unitsPrincipal_iff, hu₀_val]
    rw [← map_powMonoidHom_prime_pow_unitsPrincipal hp2 r] at hu₀_mem
    rcases hu₀_mem with ⟨v₀, _, hv₀_pow⟩
    refine ⟨(v₀ : ℤ_[p]), ?_⟩
    rw [← Units.val_pow_eq_pow_val, ← hu₀_val]
    exact congrArg Units.val hv₀_pow

/-- Valuation formulation of `exists_pow_prime_pow_eq_iff_dvd` for $u \neq 1$. -/
theorem exists_pow_prime_pow_eq_iff_le_valuation {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {u : ℤ_[p]} (hu : (p : ℤ_[p]) ∣ (u - 1)) (hu1 : u ≠ 1) (r : ℕ) :
    (∃ v : ℤ_[p], v ^ (p ^ r) = u) ↔ r + 1 ≤ (u - 1).valuation := by
  rw [exists_pow_prime_pow_eq_iff_dvd hp_odd hu r, ← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation _ (sub_ne_zero.mpr hu1)]

/-- Uniqueness of $p^r$-th roots in $\mathbb{Z}_p$ for odd primes $p$ when
$u \in 1 + p\mathbb{Z}_p$. -/
theorem pow_prime_pow_inj_of_dvd {p : ℕ} [Fact p.Prime] (hp_odd : Odd p) {u v₁ v₂ : ℤ_[p]}
    (hu : (p : ℤ_[p]) ∣ (u - 1)) {r : ℕ} (hv₁ : v₁ ^ (p ^ r) = u) (hv₂ : v₂ ^ (p ^ r) = u) :
    v₁ = v₂ := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := fun h2 ↦ by subst h2; exact Nat.not_odd_iff.mpr rfl hp_odd
  have hd₁ : (p : ℤ_[p]) ∣ (v₁ - 1) := dvd_sub_one_of_pow_prime_pow_eq hu hv₁
  have hd₂ : (p : ℤ_[p]) ∣ (v₂ - 1) := dvd_sub_one_of_pow_prime_pow_eq hu hv₂
  let w₁ : ℤ_[p]ˣ := (TauCeti.unitsPrincipalMk one_ne_zero (by simpa using hd₁)).1
  let w₂ : ℤ_[p]ˣ := (TauCeti.unitsPrincipalMk one_ne_zero (by simpa using hd₂)).1
  have hw₁_val : (w₁ : ℤ_[p]) = v₁ :=
    TauCeti.coe_unitsPrincipalMk one_ne_zero (by simpa using hd₁)
  have hw₂_val : (w₂ : ℤ_[p]) = v₂ :=
    TauCeti.coe_unitsPrincipalMk one_ne_zero (by simpa using hd₂)
  have hw₁_mem : w₁ ∈ TauCeti.unitsPrincipal p 1 :=
    (TauCeti.unitsPrincipalMk one_ne_zero (by simpa using hd₁)).2
  have hw₂_mem : w₂ ∈ TauCeti.unitsPrincipal p 1 :=
    (TauCeti.unitsPrincipalMk one_ne_zero (by simpa using hd₂)).2
  have hz_mem : w₁ * w₂⁻¹ ∈ TauCeti.unitsPrincipal p 1 :=
    Subgroup.mul_mem _ hw₁_mem (Subgroup.inv_mem _ hw₂_mem)
  have hz_pow : (w₁ * w₂⁻¹) ^ (p ^ r) = 1 := by
    rw [mul_pow, inv_pow, mul_inv_eq_one]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      hw₁_val, hw₂_val, hv₁, hv₂])
  have hz_eq_one : w₁ * w₂⁻¹ = 1 := by
    by_contra hne
    exact TauCeti.not_isOfFinOrder_of_mem_unitsPrincipal Nat.one_pos
      (fun h2 ↦ absurd h2 hp2) hz_mem hne
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ r, pow_pos hp.pos r, hz_pow⟩)
  have hw_eq : w₁ = w₂ := mul_inv_eq_one.mp hz_eq_one
  rw [← hw₁_val, ← hw₂_val, hw_eq]

/-- When $p$ is odd and $p^{r+1} \mid (u - 1)$, $u$ has a unique $p^r$-th root in $\mathbb{Z}_p$,
and that root lies in $1 + p\mathbb{Z}_p$. -/
theorem existsUnique_pow_prime_pow_eq_of_dvd {p : ℕ} [Fact p.Prime] (hp_odd : Odd p) {u : ℤ_[p]}
    {r : ℕ} (hdvd : ((p : ℤ_[p]) ^ (r + 1)) ∣ (u - 1)) :
    ∃! v : ℤ_[p], v ^ (p ^ r) = u ∧ (p : ℤ_[p]) ∣ (v - 1) := by
  have hu : (p : ℤ_[p]) ∣ (u - 1) :=
    (dvd_pow_self (p : ℤ_[p]) (Nat.succ_ne_zero r)).trans hdvd
  obtain ⟨v, hv⟩ := (exists_pow_prime_pow_eq_iff_dvd hp_odd hu r).mpr hdvd
  refine ⟨v, ⟨hv, dvd_sub_one_of_pow_prime_pow_eq hu hv⟩, fun w hw ↦ ?_⟩
  exact pow_prime_pow_inj_of_dvd hp_odd hu hw.1 hv

/-- For an odd prime $p$, $d \ge 1$, and $k \ge 1$, the torus independent-set count $a_d(p^k)$ has
a $p^{kd}$-th root in $\mathbb{Z}_p$ if and only if $\nu_p(a_d(p^k) - 1) \ge kd + 1$. -/
theorem exists_pow_eq_indepCountTorus_iff {d p k : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (∃ v : ℤ_[p], v ^ (p ^ (k * d)) = (indepCountTorus d (p ^ k) : ℤ_[p])) ↔
      k * d + 1 ≤ padicValInt p ((indepCountTorus d (p ^ k) : ℤ) - 1) := by
  have hp : p.Prime := Fact.out
  have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have h2 : 2 ≤ indepCountTorus d (p ^ k) := two_le_indepCountTorus hpk_pos
  set N : ℕ := indepCountTorus d (p ^ k) - 1
  have hN_ne : N ≠ 0 := by omega
  have hmod1 := indepCountTorus_prime_pow_modEq_one hd hp hk
  have hu_dvd : (p : ℤ_[p]) ∣ ((indepCountTorus d (p ^ k) : ℤ_[p]) - 1) := by
    have hdvd_int : (p : ℤ) ∣ ((indepCountTorus d (p ^ k) : ℤ) - 1) :=
      ((Int.modEq_iff_dvd).mp (by exact_mod_cast hmod1.symm))
    simpa only [map_natCast, map_sub, map_one] using
      map_dvd (Int.castRingHom ℤ_[p]) hdvd_int
  have hcast : ((indepCountTorus d (p ^ k) : ℤ_[p]) - 1) = (N : ℤ_[p]) := by
    have hN_eq : indepCountTorus d (p ^ k) = N + 1 := by omega
    rw [hN_eq]; push_cast; ring
  rw [exists_pow_prime_pow_eq_iff_dvd hp_odd hu_dvd (k * d), hcast,
    PadicInt.pow_p_dvd_natCast_iff, padicValInt_indepCountTorus_sub_one_eq_padicValNat p hpk_pos]
  change p ^ (k * d + 1) ∣ N ↔ k * d + 1 ≤ padicValNat p N
  rw [Nat.padicValNat_def, Nat.pow_dvd_iff_le_multiplicity hp.ne_one hN_ne]

/-- When $\nu_p(a_d(p^k) - 1) \ge kd + 1$ for an odd prime $p$ ($d, k \ge 1$), the $p^{kd}$-th
root of $a_d(p^k)$ in $\mathbb{Z}_p$ is unique over all $\mathbb{Z}_p$ and lies in
$1 + p\mathbb{Z}_p$. -/
theorem existsUnique_pow_eq_indepCountTorus {d p k : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hval : k * d + 1 ≤ padicValInt p ((indepCountTorus d (p ^ k) : ℤ) - 1)) :
    (∃! v : ℤ_[p], v ^ (p ^ (k * d)) = (indepCountTorus d (p ^ k) : ℤ_[p])) ∧
      ∀ v : ℤ_[p], v ^ (p ^ (k * d)) = (indepCountTorus d (p ^ k) : ℤ_[p]) →
        (p : ℤ_[p]) ∣ (v - 1) := by
  have hp : p.Prime := Fact.out
  have hmod1 := indepCountTorus_prime_pow_modEq_one hd hp hk
  have hu_dvd : (p : ℤ_[p]) ∣ ((indepCountTorus d (p ^ k) : ℤ_[p]) - 1) := by
    have hdvd_int : (p : ℤ) ∣ ((indepCountTorus d (p ^ k) : ℤ) - 1) :=
      ((Int.modEq_iff_dvd).mp (by exact_mod_cast hmod1.symm))
    simpa only [map_natCast, map_sub, map_one] using
      map_dvd (Int.castRingHom ℤ_[p]) hdvd_int
  obtain ⟨v, hv⟩ := (exists_pow_eq_indepCountTorus_iff hp_odd hd hk).mpr hval
  refine ⟨⟨v, hv, fun w hw ↦ pow_prime_pow_inj_of_dvd hp_odd hu_dvd hw hv⟩,
    fun w hw ↦ dvd_sub_one_of_pow_prime_pow_eq hu_dvd hw⟩

/-- If $p$ is odd and $\nu_p(a_d(p) - 1) = 1$ ($d \ge 1$), then for every $k \ge 1$ the count
$a_d(p^k)$ has no $p^{kd}$-th root in $\mathbb{Z}_p$. -/
theorem not_exists_pow_eq_indepCountTorus_of_padicValInt_eq_one {d p k : ℕ} [Fact p.Prime]
    (hp_odd : Odd p) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hv : padicValInt p ((indepCountTorus d p : ℤ) - 1) = 1) :
    ¬ ∃ v : ℤ_[p], v ^ (p ^ (k * d)) = (indepCountTorus d (p ^ k) : ℤ_[p]) := by
  rw [exists_pow_eq_indepCountTorus_iff hp_odd hd hk]
  have htame : IsTamePrime d p :=
    mem_tamePrimes_iff.mp (isTamePrime_of_padicValInt_eq_one hd Fact.out hv)
  rw [htame.2 k hk, hv]
  have hpos : 1 ≤ k * d := Nat.mul_pos hk hd
  omega

/-- Every $2$-adic integer $u \in \mathbb{Z}_2$ satisfying $\nu_2(u - 1) = 1$ (automatically a
$2$-adic unit) is congruent to $3$ modulo $4$. -/
theorem toZModPow_two_eq_three_of_valuation_sub_one_eq_one {u : ℤ_[2]}
    (hval : (u - 1).valuation = 1) :
    PadicInt.toZModPow 2 u = 3 ∧ ((4 : ℤ_[2]) ∣ (u - 3)) := by
  have hne : u - 1 ≠ 0 := by
    intro h0
    rw [h0, PadicInt.valuation_zero] at hval
    omega
  let w := PadicInt.unitCoeff hne
  have hspec := PadicInt.unitCoeff_spec hne
  rw [hval, pow_one] at hspec
  have hw_mod : PadicInt.toZMod (w : ℤ_[2]) = 1 := by
    have hnot0 : PadicInt.toZMod (w : ℤ_[2]) ≠ 0 := by
      rw [ne_eq, PadicInt.toZMod_eq_zero_iff_dvd]
      exact PadicInt.not_isUnit_iff_dvd.mpr.mt (not_not.mpr w.isUnit)
    generalize PadicInt.toZMod (w : ℤ_[2]) = a at hnot0 ⊢
    revert a
    decide
  have hw_dvd : (2 : ℤ_[2]) ∣ ((w : ℤ_[2]) - 1) :=
    (PadicInt.toZMod_eq_zero_iff_dvd _).mp (by rw [map_sub, map_one, hw_mod, sub_self])
  obtain ⟨z, hz⟩ := hw_dvd
  have hdvd4 : (4 : ℤ_[2]) ∣ (u - 3) := by
    refine ⟨z, ?_⟩
    linear_combination hspec + 2 * hz
  have hmod4 : PadicInt.toZModPow 2 u = 3 := by
    have hdvd_pow : ((2 : ℤ_[2]) ^ 2) ∣ (u - (3 : ℤ_[2])) := by norm_num; exact hdvd4
    exact ((PadicInt.toZModPow_eq_iff_dvd_sub 2).mpr hdvd_pow).symm.trans (map_ofNat _ 3)
  exact ⟨hmod4, hdvd4⟩

/-- If $u \in \mathbb{Z}_2^\times$ satisfies $\nu_2(u - 1) = 1$, then $u$ has no $2^r$-th root in
$\mathbb{Z}_2$ for any $r \ge 1$. -/
theorem not_exists_pow_two_pow_eq_of_valuation_sub_one_eq_one {u : ℤ_[2]} (hu : IsUnit u)
    (hval : (u - 1).valuation = 1) {r : ℕ} (hr : 1 ≤ r) :
    ¬ ∃ v : ℤ_[2], v ^ (2 ^ r) = u := by
  rintro ⟨v, hv⟩
  have hv_unit : IsUnit v := by
    by_contra hnot
    obtain ⟨w, rfl⟩ := PadicInt.not_isUnit_iff_dvd.mp hnot
    have hdvd_u : (2 : ℤ_[2]) ∣ u := by
      rw [← hv, mul_pow]
      exact dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ_[2]) (pow_ne_zero r two_ne_zero)) _
    exact PadicInt.not_isUnit_iff_dvd.mpr hdvd_u hu
  have h8 : (8 : ℤ_[2]) ∣ (v ^ 2 - 1) := PadicInt.eight_dvd_sq_sub_one_of_isUnit hv_unit
  have h4 : ((2 : ℤ_[2]) ^ 2) ∣ (v ^ 2 - 1) := by
    obtain ⟨c, hc⟩ := h8
    exact ⟨2 * c, by linear_combination hc⟩
  have hv2_mod : PadicInt.toZModPow 2 (v ^ 2) = 1 :=
    ((PadicInt.toZModPow_eq_iff_dvd_sub 2).mpr h4).symm.trans (map_one _)
  have hexp : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  have hu_mod1 : PadicInt.toZModPow 2 u = 1 := by
    rw [← hv, hexp, pow_mul, map_pow, hv2_mod, one_pow]
  have hu_mod3 := (toZModPow_two_eq_three_of_valuation_sub_one_eq_one hval).1
  have hcontra : (3 : ZMod (2 ^ 2)) = 1 := hu_mod3.symm.trans hu_mod1
  revert hcontra
  decide

/-- Dyadic torus root obstruction: if $\nu_2(a_d(2) - 1) = 1$ ($d, k \ge 1$), then $a_d(2^k)$ has
no $2^{kd}$-th root in $\mathbb{Z}_2$. -/
theorem not_exists_pow_two_eq_indepCountTorus_of_padicValInt_eq_one {d k : ℕ} (hd : 1 ≤ d)
    (hk : 1 ≤ k) (hv : padicValInt 2 ((indepCountTorus d 2 : ℤ) - 1) = 1) :
    ¬ ∃ v : ℤ_[2], v ^ (2 ^ (k * d)) = (indepCountTorus d (2 ^ k) : ℤ_[2]) := by
  have htame : IsTamePrime d 2 :=
    mem_tamePrimes_iff.mp (isTamePrime_of_padicValInt_eq_one hd Nat.prime_two hv)
  have hpk_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have h2 : 2 ≤ indepCountTorus d (2 ^ k) := two_le_indepCountTorus hpk_pos
  set u : ℤ_[2] := (indepCountTorus d (2 ^ k) : ℤ_[2])
  have hmod1 := indepCountTorus_prime_pow_modEq_one hd Nat.prime_two hk
  have hu_dvd : (2 : ℤ_[2]) ∣ (u - 1) := by
    have hdvd_int : (2 : ℤ) ∣ ((indepCountTorus d (2 ^ k) : ℤ) - 1) :=
      (Int.modEq_iff_dvd).mp (by exact_mod_cast hmod1.symm)
    simpa only [u, map_natCast, map_sub, map_one, map_ofNat] using
      map_dvd (Int.castRingHom ℤ_[2]) hdvd_int
  have hu_unit : IsUnit u := by
    have heq : u = 1 + (u - 1) := by ring
    rw [heq]
    exact PadicInt.isUnit_one_add_of_dvd hu_dvd
  have hu_val : (u - 1).valuation = 1 := by
    set N : ℕ := indepCountTorus d (2 ^ k) - 1
    have hcast : u - 1 = (N : ℤ_[2]) := by
      have hN_eq : indepCountTorus d (2 ^ k) = N + 1 := by omega
      dsimp only [u]; rw [hN_eq]; push_cast; ring
    rw [hcast, PadicInt.valuation_natCast,
      ← padicValInt_indepCountTorus_sub_one_eq_padicValNat 2 hpk_pos, htame.2 k hk, hv]
  exact not_exists_pow_two_pow_eq_of_valuation_sub_one_eq_one hu_unit hu_val (Nat.mul_pos hk hd)

/-! ### 5. Transfer-Matrix and Strip $p$-adic Trace Limits $\beta_d^{(p)}(k)$ and
$\beta(\widehat M_d(n))$ -/

/-- The $p$-adic transfer-matrix trace limit
$\beta_d^{(p)}(k) = \lim_{j \to \infty} \mathrm{tr}(M_d(p^k)^{p^j}) \in \mathbb{Z}_p$. -/
noncomputable def padicTransferTraceLimit (d p k : ℕ) [Fact p.Prime] : ℤ_[p] :=
  (transferMatrix d (p ^ k)).padicTraceLimit p

/-- Definitional equality for `padicTransferTraceLimit`. -/
theorem padicTransferTraceLimit_def (d p k : ℕ) [Fact p.Prime] :
    padicTransferTraceLimit d p k = (transferMatrix d (p ^ k)).padicTraceLimit p := by
  rfl

/-- Truncating `padicTransferTraceLimit d p k` modulo $p^j$ recovers
$\mathrm{tr}(M_d(p^k)^{p^j}) \bmod p^j$. -/
@[simp, grind =]
theorem toZModPow_padicTransferTraceLimit (d p k j : ℕ) [Fact p.Prime] :
    PadicInt.toZModPow j (padicTransferTraceLimit d p k) =
      (((transferMatrix d (p ^ k)) ^ (p ^ j)).trace : ZMod (p ^ j)) :=
  Matrix.toZModPow_padicTraceLimit p (transferMatrix d (p ^ k)) j

/-- For every `d`, prime `p`, and `k`, $j \mapsto \mathrm{tr}(M_d(p^k)^{p^j})$ converges in
$\mathbb{Z}_p$ to `padicTransferTraceLimit d p k`. -/
theorem tendsto_trace_transferMatrix_pow_padicTransferTraceLimit (d p k : ℕ) [Fact p.Prime] :
    Tendsto (fun j : ℕ ↦ (((transferMatrix d (p ^ k)) ^ (p ^ j)).trace : ℤ_[p])) atTop
      (𝓝 (padicTransferTraceLimit d p k)) :=
  Matrix.tendsto_trace_pow_prime_pow_padicTraceLimit p (transferMatrix d (p ^ k))

/-- Sharp $p^{j+1}$ divisibility for `padicTransferTraceLimit d p k`. -/
theorem padicTransferTraceLimit_sub_trace_succ_dvd (d p k j : ℕ) [Fact p.Prime] :
    ((p : ℤ_[p]) ^ (j + 1)) ∣
      (padicTransferTraceLimit d p k - (((transferMatrix d (p ^ k)) ^ (p ^ j)).trace : ℤ_[p])) :=
  Matrix.padicTraceLimit_sub_trace_pow_dvd p (transferMatrix d (p ^ k)) j

/-- For every $j \in \mathbb{N}$, $p^j$ divides
$\beta_d^{(p)}(k) - \mathrm{tr}(M_d(p^k)^{p^j})$ in $\mathbb{Z}_p$. -/
theorem padicTransferTraceLimit_sub_trace_dvd (d p k j : ℕ) [Fact p.Prime] :
    ((p : ℤ_[p]) ^ j) ∣
      (padicTransferTraceLimit d p k - (((transferMatrix d (p ^ k)) ^ (p ^ j)).trace : ℤ_[p])) :=
  Matrix.padicTraceLimit_sub_trace_pow_dvd_pow p (transferMatrix d (p ^ k)) j

/-- For every $d \ge 1$, prime $p$, and $k \in \mathbb{N}$,
$\kappa_d^{(p)} \equiv \beta_d^{(p)}(k) \pmod{p^k}$ in $\mathbb{Z}_p$. -/
theorem padicHardCoreConst_sub_padicTransferTraceLimit_dvd {d p : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    (k : ℕ) :
    ((p : ℤ_[p]) ^ k) ∣ (padicHardCoreConst d p - padicTransferTraceLimit d p k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hpk2 : 2 ≤ p ^ k :=
      le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow hk0 p)
    have htr : (((transferMatrix d (p ^ k)) ^ (p ^ k)).trace : ℤ_[p]) =
        (indepCountTorus d (p ^ k) : ℤ_[p]) := by
      exact_mod_cast (indepCountTorus_eq_trace_transferMatrix_pow hd hpk2).symm
    have hdvd1 := padicHardCoreConst_sub_indepCountTorus_dvd d p k
    have hdvd2 := padicTransferTraceLimit_sub_trace_dvd d p k k
    rw [htr] at hdvd2
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hdvd1 hdvd2

/-- Sharp $p^{k+1}$ congruence $\kappa_d^{(p)} \equiv \beta_d^{(p)}(k) \pmod{p^{k+1}}$ for
$d \ge 1$ and $k \ge 1$. -/
theorem padicHardCoreConst_sub_padicTransferTraceLimit_succ_dvd {d p k : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ((p : ℤ_[p]) ^ (k + 1)) ∣ (padicHardCoreConst d p - padicTransferTraceLimit d p k) := by
  have hpk2 : 2 ≤ p ^ k :=
    le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have htr : (((transferMatrix d (p ^ k)) ^ (p ^ k)).trace : ℤ_[p]) =
      (indepCountTorus d (p ^ k) : ℤ_[p]) := by
    exact_mod_cast (indepCountTorus_eq_trace_transferMatrix_pow hd hpk2).symm
  have hdvd1 := padicHardCoreConst_sub_indepCountTorus_succ_dvd (p := p) hd hk
  have hdvd2 := padicTransferTraceLimit_sub_trace_succ_dvd d p k k
  rw [htr] at hdvd2
  simpa only [sub_sub_sub_cancel_right] using dvd_sub hdvd1 hdvd2

/-- Zarelua's Teichmüller-lift representation of $\beta_d^{(p)}(k)$ in any compatible local field
extension $K / \mathbb{Q}_p$ over which the characteristic polynomial of $M_d(p^k)$ splits. -/
theorem algebraMap_padicTransferTraceLimit_eq_sum_teichmullerLift (d p k : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    (hsplit : ((transferMatrix d (p ^ k)).charpoly.map (Int.castRingHom K)).Splits) :
    algebraMap ℚ_[p] K (padicTransferTraceLimit d p k : ℚ_[p]) =
      (((((transferMatrix d (p ^ k)).charpoly.map (Int.castRingHom 𝓀[K])).roots).map
        (TauCeti.teichmullerLift K)).sum : K) :=
  Matrix.algebraMap_padicTraceLimit_eq_sum_teichmullerLift p (transferMatrix d (p ^ k)) hsplit

/-- Existential splitting-field Teichmüller representation of $\beta_d^{(p)}(k)$. -/
theorem exists_localField_padicTransferTraceLimit_eq_sum_teichmullerLift (d p k : ℕ)
    [Fact p.Prime] :
    ∃ (K : Type) (_ : Field K) (_ : ValuativeRel K) (_ : TopologicalSpace K)
      (_ : IsNonarchimedeanLocalField K) (_ : Algebra ℚ_[p] K) (_ : ValuativeExtension ℚ_[p] K),
      Module.Finite ℚ_[p] K ∧
      ((transferMatrix d (p ^ k)).charpoly.map (Int.castRingHom K)).Splits ∧
      ∃ hmem : algebraMap ℚ_[p] K (padicTransferTraceLimit d p k : ℚ_[p]) ∈ 𝒪[K],
        (⟨algebraMap ℚ_[p] K (padicTransferTraceLimit d p k : ℚ_[p]), hmem⟩ : 𝒪[K]) =
          ((((transferMatrix d (p ^ k)).charpoly.map (Int.castRingHom 𝓀[K])).roots).map
            (TauCeti.teichmullerLift K)).sum :=
  Matrix.exists_localField_padicTraceLimit_eq_sum_teichmullerLift p (transferMatrix d (p ^ k))

/-- Every transfer-matrix $p$-adic trace limit $\beta_d^{(p)}(k)$ is integral over $\mathbb{Z}$. -/
theorem isIntegral_padicTransferTraceLimit (d p k : ℕ) [Fact p.Prime] :
    IsIntegral ℤ (padicTransferTraceLimit d p k : ℚ_[p]) :=
  isIntegral_int_padicTraceLimit p (transferMatrix d (p ^ k))

/-- Every transfer-matrix $p$-adic trace limit $\beta_d^{(p)}(k)$ is algebraic over $\mathbb{Q}$.
-/
theorem isAlgebraic_padicTransferTraceLimit (d p k : ℕ) [Fact p.Prime] :
    IsAlgebraic ℚ (padicTransferTraceLimit d p k : ℚ_[p]) :=
  isAlgebraic_rat_of_isIntegral_int (isIntegral_padicTransferTraceLimit d p k)

/-- The strip/grid transfer-matrix $p$-adic trace limit
$\beta(\widehat M_d(n)) = \lim_{j \to \infty} \mathrm{tr}(\widehat M_d(n)^{p^j}) \in \mathbb{Z}_p$.
-/
noncomputable def padicGridTraceLimit (d p n : ℕ) [Fact p.Prime] : ℤ_[p] :=
  (gridTransferMatrix d n).padicTraceLimit p

/-- Definitional equality for `padicGridTraceLimit`. -/
theorem padicGridTraceLimit_def (d p n : ℕ) [Fact p.Prime] :
    padicGridTraceLimit d p n = (gridTransferMatrix d n).padicTraceLimit p := by
  rfl

/-- Truncating `padicGridTraceLimit d p n` modulo $p^j$ recovers
$\mathrm{tr}(\widehat M_d(n)^{p^j}) \bmod p^j$. -/
@[simp, grind =]
theorem toZModPow_padicGridTraceLimit (d p n j : ℕ) [Fact p.Prime] :
    PadicInt.toZModPow j (padicGridTraceLimit d p n) =
      (((gridTransferMatrix d n) ^ (p ^ j)).trace : ZMod (p ^ j)) :=
  Matrix.toZModPow_padicTraceLimit p (gridTransferMatrix d n) j

/-- For every $d$, prime $p$, and $n$ (in particular for $d \ge 2$ and $n \ge 2$), the sequence
$j \mapsto \mathrm{tr}(\widehat M_d(n)^{p^j})$ converges in $\mathbb{Z}_p$ to
`padicGridTraceLimit d p n`. -/
theorem tendsto_trace_gridTransferMatrix_pow_padicGridTraceLimit (d p n : ℕ) [Fact p.Prime] :
    Tendsto (fun j : ℕ ↦ (((gridTransferMatrix d n) ^ (p ^ j)).trace : ℤ_[p])) atTop
      (𝓝 (padicGridTraceLimit d p n)) :=
  Matrix.tendsto_trace_pow_prime_pow_padicTraceLimit p (gridTransferMatrix d n)

/-- Sharp $p^{j+1}$ divisibility for `padicGridTraceLimit d p n`. -/
theorem padicGridTraceLimit_sub_trace_succ_dvd (d p n j : ℕ) [Fact p.Prime] :
    ((p : ℤ_[p]) ^ (j + 1)) ∣
      (padicGridTraceLimit d p n - (((gridTransferMatrix d n) ^ (p ^ j)).trace : ℤ_[p])) :=
  Matrix.padicTraceLimit_sub_trace_pow_dvd p (gridTransferMatrix d n) j

/-- For every $j \in \mathbb{N}$, $p^j$ divides
$\beta(\widehat M_d(n)) - \mathrm{tr}(\widehat M_d(n)^{p^j})$ in $\mathbb{Z}_p$. -/
theorem padicGridTraceLimit_sub_trace_dvd (d p n j : ℕ) [Fact p.Prime] :
    ((p : ℤ_[p]) ^ j) ∣
      (padicGridTraceLimit d p n - (((gridTransferMatrix d n) ^ (p ^ j)).trace : ℤ_[p])) :=
  Matrix.padicTraceLimit_sub_trace_pow_dvd_pow p (gridTransferMatrix d n) j

/-- Zarelua's Teichmüller-lift representation of $\beta(\widehat M_d(n))$ in any compatible local
field extension $K / \mathbb{Q}_p$ over which the characteristic polynomial of $\widehat M_d(n)$
splits. -/
theorem algebraMap_padicGridTraceLimit_eq_sum_teichmullerLift (d p n : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    (hsplit : ((gridTransferMatrix d n).charpoly.map (Int.castRingHom K)).Splits) :
    algebraMap ℚ_[p] K (padicGridTraceLimit d p n : ℚ_[p]) =
      (((((gridTransferMatrix d n).charpoly.map (Int.castRingHom 𝓀[K])).roots).map
        (TauCeti.teichmullerLift K)).sum : K) :=
  Matrix.algebraMap_padicTraceLimit_eq_sum_teichmullerLift p (gridTransferMatrix d n) hsplit

/-- Existential splitting-field Teichmüller representation of $\beta(\widehat M_d(n))$. -/
theorem exists_localField_padicGridTraceLimit_eq_sum_teichmullerLift (d p n : ℕ) [Fact p.Prime] :
    ∃ (K : Type) (_ : Field K) (_ : ValuativeRel K) (_ : TopologicalSpace K)
      (_ : IsNonarchimedeanLocalField K) (_ : Algebra ℚ_[p] K) (_ : ValuativeExtension ℚ_[p] K),
      Module.Finite ℚ_[p] K ∧
      ((gridTransferMatrix d n).charpoly.map (Int.castRingHom K)).Splits ∧
      ∃ hmem : algebraMap ℚ_[p] K (padicGridTraceLimit d p n : ℚ_[p]) ∈ 𝒪[K],
        (⟨algebraMap ℚ_[p] K (padicGridTraceLimit d p n : ℚ_[p]), hmem⟩ : 𝒪[K]) =
          ((((gridTransferMatrix d n).charpoly.map (Int.castRingHom 𝓀[K])).roots).map
            (TauCeti.teichmullerLift K)).sum :=
  Matrix.exists_localField_padicTraceLimit_eq_sum_teichmullerLift p (gridTransferMatrix d n)

/-- Every grid transfer-matrix $p$-adic trace limit $\beta(\widehat M_d(n))$ is integral over
$\mathbb{Z}$. -/
theorem isIntegral_padicGridTraceLimit (d p n : ℕ) [Fact p.Prime] :
    IsIntegral ℤ (padicGridTraceLimit d p n : ℚ_[p]) :=
  isIntegral_int_padicTraceLimit p (gridTransferMatrix d n)

/-- Every grid transfer-matrix $p$-adic trace limit $\beta(\widehat M_d(n))$ is algebraic over
$\mathbb{Q}$. -/
theorem isAlgebraic_padicGridTraceLimit (d p n : ℕ) [Fact p.Prime] :
    IsAlgebraic ℚ (padicGridTraceLimit d p n : ℚ_[p]) :=
  isAlgebraic_rat_of_isIntegral_int (isIntegral_padicGridTraceLimit d p n)

end Papers.arxiv_2608_28332

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingen Pan, "Strict Optimality of Frequency
   and Distribution Estimation Under Local Differential Privacy", arXiv:2603.11523 (v2),
   https://arxiv.org/abs/2603.11523v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11523.Configurations

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Symmetric Configurations and Real-Variable $L_2$ Optimization (`arXiv:2603.11523v2`)

This module formalizes Optimal Symmetric Configurations (OSC) from Section 3.3 and
Appendix B.5–B.7 of Mingen Pan, *"Strict Optimality of Frequency and Distribution Estimation
Under Local Differential Privacy"* (`arXiv:2603.11523v2`):

## Main declarations
- `oscSelfProb`, `oscCrossProb`, `OSCMechanism`, `oscCrossProb_lt_oscSelfProb`: OSC definition
  (`def:osc`) and strict separation $q^* < p^*$ for $0 < k < d$, $\varepsilon > 0$.
- `OSCMechanism.sum_support_and_baseProb` (`lem:sp_and_p`), `OSCMechanism.pairwise_support_sum`
  (Eq. `eq:lb_c`), and `OSCMechanism.pStar_eq_and_qStar_eq` (`lem:p_q_star_k`).
- `oscVarConst`, `oscVarSlope`, `oscFreqL2Loss`, `OSCMechanism.var_freq_eq` (`lem:var_lb`),
  `OSCMechanism.expectation_and_var_dist`, `OSCMechanism.worstFreqL2Loss_eq`, and
  `OSCMechanism.worstDistL2Loss_eq`.
- `optimalFreqL2Star`, `optimalFreqL2KOne`, `oscFreqL2Loss_sub_optimalFreqL2Star`,
  `optimalFreqL2Star_le_oscFreqL2Loss`, `oscFreqL2Loss_one_eq`, and
  `optimalFreqL2KOne_le_oscFreqL2Loss` (`thm:optimized_l1_l2`, `cor:l1_l2_k=1`).
- `oscDeviationAlphaMinus`, `oscDeviationAlphaPlus`,
  `oscFreqL2Loss_le_optimal_mul_one_add_alphaMinus`, and `oscFreqL2Loss_midpoint_min_eq`
  (`cor:l1_l2_deviation`).

## Source correspondence
- `usenix.tex` lines 580–649 and 1113–1231 (`arXiv:2603.11523v2`).

## Formalization Notes
- In `lem:var_lb` (Eq. `eq:var_fx_as_k`, `usenix.tex:607`) and Eq. `eq:l2_k` (`usenix.tex:1200`),
  the source writes `+` instead of `-` before the $f(x)$-linear term; the exact formula has
  `- empiricalFreq X x * oscVarSlope d n ε k` and `- oscVarSlope d n ε k`.
- In `cor:l1_l2_deviation` (`usenix.tex:628-633`, `1222-1226`), the general bound for any real or
  integer $k$ with $|k - k^*| \le 1/2$ uses `oscDeviationAlphaMinus` (at $\Delta k = -1/2$),
  whereas `oscDeviationAlphaPlus` is attained at the exact midpoint $k^* = m + 1/2$.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Convexity

namespace Papers.arxiv_2603_11523

section OptimalSymmetricConfig

variable {d m n : ℕ}

/-- Self-support probability $p^*(d, \varepsilon, k) = \frac{e^\varepsilon k}{k(e^\varepsilon - 1)
+ d}$ of an Optimal Symmetric Configuration (`lem:p_q_star_k`). -/
noncomputable def oscSelfProb (d : ℕ) (ε k : ℝ) : ℝ :=
  (Real.exp ε * k) / (k * (Real.exp ε - 1) + (d : ℝ))

/-- Unfolding formula for `oscSelfProb`. -/
lemma oscSelfProb_def (d : ℕ) (ε k : ℝ) :
    oscSelfProb d ε k = (Real.exp ε * k) / (k * (Real.exp ε - 1) + (d : ℝ)) := by rfl

/-- Cross-support probability $q^*(d, \varepsilon, k)$ of an Optimal Symmetric Configuration
(`lem:p_q_star_k`). -/
noncomputable def oscCrossProb (d : ℕ) (ε k : ℝ) : ℝ :=
  ((Real.exp ε - 1) * k * (k - 1)) / (((d : ℝ) - 1) * (k * (Real.exp ε - 1) + (d : ℝ))) +
    k / (k * (Real.exp ε - 1) + (d : ℝ))

/-- Unfolding formula for `oscCrossProb`. -/
lemma oscCrossProb_def (d : ℕ) (ε k : ℝ) :
    oscCrossProb d ε k =
      ((Real.exp ε - 1) * k * (k - 1)) / (((d : ℝ) - 1) * (k * (Real.exp ε - 1) + (d : ℝ))) +
        k / (k * (Real.exp ε - 1) + (d : ℝ)) := by rfl

/-- Exact gap $p^* - q^* = \frac{k(d - k)(e^\varepsilon - 1)}{(d - 1)(k(e^\varepsilon - 1) + d)}$
for OSC parameters with $d \ge 2$, $\varepsilon > 0$, and $k \ge 0$. -/
lemma oscSelfProb_sub_oscCrossProb {ε k : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (hk0 : 0 ≤ k) :
    oscSelfProb d ε k - oscCrossProb d ε k =
      (k * ((d : ℝ) - k) * (Real.exp ε - 1)) /
        (((d : ℝ) - 1) * (k * (Real.exp ε - 1) + (d : ℝ))) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hden_ne : k * (Real.exp ε - 1) + (d : ℝ) ≠ 0 := by nlinarith
  rw [oscSelfProb_def, oscCrossProb_def]
  field_simp [show (d : ℝ) - 1 ≠ 0 by linarith, hden_ne]; ring

/-- Strict separation $q^* < p^*$ for OSC parameters with $d \ge 2$, $\varepsilon > 0$, and
$0 < k < d$. -/
lemma oscCrossProb_lt_oscSelfProb {ε k : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (hk0 : 0 < k)
    (hkd : k < (d : ℝ)) : oscCrossProb d ε k < oscSelfProb d ε k := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hpos : 0 < (k * ((d : ℝ) - k) * (Real.exp ε - 1)) /
      (((d : ℝ) - 1) * (k * (Real.exp ε - 1) + (d : ℝ))) :=
    div_pos (mul_pos (mul_pos hk0 (sub_pos.mpr hkd)) hexp_pos)
      (mul_pos (by linarith) (by nlinarith))
  linarith [oscSelfProb_sub_oscCrossProb hd hε hk0.le]

/-- Non-equality $p^* \ne q^*$ for OSC parameters with $d \ge 2$, $\varepsilon > 0$, and
$0 < k < d$. -/
lemma oscSelfProb_ne_oscCrossProb {ε k : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (hk0 : 0 < k)
    (hkd : k < (d : ℝ)) : oscSelfProb d ε k ≠ oscCrossProb d ε k :=
  (oscCrossProb_lt_oscSelfProb hd hε hk0 hkd).ne'

/-- An Optimal Symmetric Configuration (OSC) (`def:osc`, `usenix.tex:580-583`): a perturbation
matrix $P$ admitting both an extremal configuration and a symmetric configuration sharing the same
binary support matrix $S$ with constant row support size $k$. -/
structure OSCMechanism (P : Matrix (Fin m) (Fin d) ℝ) (ε : ℝ) (k : ℕ) (pStar qStar : ℝ) where
  /-- Underlying extremal configuration. -/
  toExtremal : ExtremalMechanism P ε
  /-- Underlying symmetric configuration. -/
  toSymmetric : SymmetricMechanism P pStar qStar
  /-- Both configurations share the same binary support matrix $S$. -/
  supportMat_eq : toSymmetric.supportMat = toExtremal.supportMat
  /-- Every output $o \in \mathrm{Fin}\,m$ has constant support size $k$. -/
  const_support : ∀ o : Fin m, toExtremal.supportSize o = (k : ℝ)

/-- Lemma (`lem:sp_and_p`, `usenix.tex:1125-1131`): in any OSC mechanism with $d \ge 1$ and
$\varepsilon > 0$, $\sum_o S_{o, x} p_o = \frac{k}{k(e^\varepsilon - 1) + d}$ for every $x$ and
$\sum_o p_o = \frac{d}{k(e^\varepsilon - 1) + d}$. -/
theorem OSCMechanism.sum_support_and_baseProb {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ} {k : ℕ}
    {pStar qStar : ℝ} (osc : OSCMechanism P ε k pStar qStar) (hd : 1 ≤ d) (hε : 0 < ε)
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) :
    (∀ x : Fin d, ∑ o : Fin m, osc.toExtremal.supportMat o x * osc.toExtremal.baseProb o =
        (k : ℝ) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ))) ∧
      ∑ o : Fin m, osc.toExtremal.baseProb o =
        (d : ℝ) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)) := by
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hden_pos : 0 < (k : ℝ) * (Real.exp ε - 1) + (d : ℝ) := by positivity
  have hconst : ∀ x : Fin d,
      ∑ o : Fin m, osc.toExtremal.supportMat o x * osc.toExtremal.baseProb o =
        (1 - ∑ o : Fin m, osc.toExtremal.baseProb o) / (Real.exp ε - 1) :=
    fun x ↦ osc.toExtremal.sum_support_mul_baseProb hP hε.ne' x
  have hdouble : (d : ℝ) * ((1 - ∑ o : Fin m, osc.toExtremal.baseProb o) / (Real.exp ε - 1)) =
      (k : ℝ) * ∑ o : Fin m, osc.toExtremal.baseProb o := by
    calc
      (d : ℝ) * ((1 - ∑ o : Fin m, osc.toExtremal.baseProb o) / (Real.exp ε - 1))
          = ∑ x : Fin d, ∑ o : Fin m,
              osc.toExtremal.supportMat o x * osc.toExtremal.baseProb o := by
        simp_rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = ∑ o : Fin m, (∑ x : Fin d, osc.toExtremal.supportMat o x) *
            osc.toExtremal.baseProb o := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun o _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ o : Fin m, (k : ℝ) * osc.toExtremal.baseProb o :=
        Finset.sum_congr rfl fun o _ ↦ by
          rw [← osc.toExtremal.supportSize_def o, osc.const_support o]
      _ = (k : ℝ) * ∑ o : Fin m, osc.toExtremal.baseProb o := (Finset.mul_sum _ _ _).symm
  have hp_sum : ∑ o : Fin m, osc.toExtremal.baseProb o =
      (d : ℝ) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)) := by
    have hmul := congrArg ((Real.exp ε - 1) * ·) hdouble
    field_simp [hexp_pos.ne'] at hmul
    exact eq_div_of_mul_eq hden_pos.ne' (by linarith)
  refine ⟨fun x ↦ ?_, hp_sum⟩
  rw [hconst x, hp_sum]; field_simp [hexp_pos.ne', hden_pos.ne']; ring

/-- Pairwise support base-probability sum (Eq. `eq:lb_c`, `usenix.tex:1190`): for distinct inputs
$x_1 \ne x_2$ in an OSC mechanism with $d \ge 2$ and $\varepsilon > 0$,
$\sum_o S_{o, x_1} S_{o, x_2} p_o = \frac{k(k-1)}{(d-1)(k(e^\varepsilon - 1) + d)}$. -/
theorem OSCMechanism.pairwise_support_sum {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ} {k : ℕ}
    {pStar qStar : ℝ} (osc : OSCMechanism P ε k pStar qStar) (hd : 2 ≤ d) (hε : 0 < ε)
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {x₁ x₂ : Fin d} (hxx : x₁ ≠ x₂) :
    ∑ o : Fin m, osc.toExtremal.supportMat o x₁ * osc.toExtremal.supportMat o x₂ *
        osc.toExtremal.baseProb o =
      ((k : ℝ) * ((k : ℝ) - 1)) /
        (((d : ℝ) - 1) * ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ))) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hden_pos : 0 < (k : ℝ) * (Real.exp ε - 1) + (d : ℝ) := by positivity
  obtain ⟨hsp, _⟩ := osc.sum_support_and_baseProb (by omega) hε hP
  have hpair_const : ∀ y₁ y₂ : Fin d, y₁ ≠ y₂ →
      (Real.exp ε - 1) * ∑ o : Fin m, osc.toExtremal.supportMat o y₁ *
          osc.toExtremal.supportMat o y₂ * osc.toExtremal.baseProb o =
        qStar - (k : ℝ) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)) := fun y₁ y₂ hy ↦ by
    have hq : ∑ o : Fin m, osc.toExtremal.supportMat o y₁ * P o y₂ = qStar := by
      simpa [osc.supportMat_eq] using osc.toSymmetric.support_col_inner_ne hy
    have hexp_q : ∑ o : Fin m, osc.toExtremal.supportMat o y₁ * P o y₂ =
        (Real.exp ε - 1) * ∑ o : Fin m, osc.toExtremal.supportMat o y₁ *
            osc.toExtremal.supportMat o y₂ * osc.toExtremal.baseProb o +
          ∑ o : Fin m, osc.toExtremal.supportMat o y₁ * osc.toExtremal.baseProb o := by
      calc
        ∑ o : Fin m, osc.toExtremal.supportMat o y₁ * P o y₂
            = ∑ o : Fin m, ((Real.exp ε - 1) * (osc.toExtremal.supportMat o y₁ *
                osc.toExtremal.supportMat o y₂ * osc.toExtremal.baseProb o) +
                osc.toExtremal.supportMat o y₁ * osc.toExtremal.baseProb o) :=
          Finset.sum_congr rfl fun o _ ↦ by rw [osc.toExtremal.entry_eq o y₂]; ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hq, hsp y₁] at hexp_q; linarith
  have hpair_eq : ∀ y₂ ∈ (Finset.univ.erase x₁ : Finset (Fin d)),
      ∑ o : Fin m, osc.toExtremal.supportMat o x₁ * osc.toExtremal.supportMat o y₂ *
          osc.toExtremal.baseProb o =
        ∑ o : Fin m, osc.toExtremal.supportMat o x₁ * osc.toExtremal.supportMat o x₂ *
          osc.toExtremal.baseProb o := fun y₂ hy₂ ↦
    mul_left_cancel₀ hexp_pos.ne'
      ((hpair_const x₁ y₂ (Finset.mem_erase.mp hy₂).1.symm).trans (hpair_const x₁ x₂ hxx).symm)
  have hsum_all :
      ((d : ℝ) - 1) * ∑ o : Fin m, osc.toExtremal.supportMat o x₁ *
          osc.toExtremal.supportMat o x₂ * osc.toExtremal.baseProb o =
        ((k : ℝ) - 1) * ((k : ℝ) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ))) := by
    calc
      ((d : ℝ) - 1) * ∑ o : Fin m, osc.toExtremal.supportMat o x₁ *
            osc.toExtremal.supportMat o x₂ * osc.toExtremal.baseProb o
          = ((Finset.univ.erase x₁ : Finset (Fin d)).card : ℝ) * ∑ o : Fin m,
              osc.toExtremal.supportMat o x₁ * osc.toExtremal.supportMat o x₂ *
                osc.toExtremal.baseProb o := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_fin,
          Nat.cast_sub (by omega), Nat.cast_one]
      _ = ∑ y₂ ∈ (Finset.univ.erase x₁ : Finset (Fin d)), ∑ o : Fin m,
            osc.toExtremal.supportMat o x₁ * osc.toExtremal.supportMat o y₂ *
              osc.toExtremal.baseProb o := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]; exact (Finset.sum_congr rfl hpair_eq).symm
      _ = ∑ o : Fin m, osc.toExtremal.supportMat o x₁ *
            (∑ y₂ ∈ (Finset.univ.erase x₁ : Finset (Fin d)), osc.toExtremal.supportMat o y₂) *
            osc.toExtremal.baseProb o := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun o _ ↦ by simp_rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ o : Fin m, ((k : ℝ) - 1) *
            (osc.toExtremal.supportMat o x₁ * osc.toExtremal.baseProb o) := by
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
          (fun y₂ ↦ osc.toExtremal.supportMat o y₂) (Finset.mem_univ x₁)
        have htot : ∑ y₂ : Fin d, osc.toExtremal.supportMat o y₂ = (k : ℝ) := by
          rw [← osc.toExtremal.supportSize_def o, osc.const_support o]
        rw [show ∑ y₂ ∈ (Finset.univ.erase x₁ : Finset (Fin d)),
            osc.toExtremal.supportMat o y₂ = (k : ℝ) - osc.toExtremal.supportMat o x₁ by linarith]
        linear_combination -osc.toExtremal.baseProb o * osc.toExtremal.supportMat_sq o x₁
      _ = ((k : ℝ) - 1) * ((k : ℝ) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ))) := by
        rw [← Finset.mul_sum, hsp x₁]
  refine eq_div_of_mul_eq (mul_ne_zero hd1_pos.ne' hden_pos.ne') ?_
  have hmul : ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)) * (((d : ℝ) - 1) * ∑ o : Fin m,
      osc.toExtremal.supportMat o x₁ * osc.toExtremal.supportMat o x₂ *
        osc.toExtremal.baseProb o) = (k : ℝ) * ((k : ℝ) - 1) := by
    rw [hsum_all]; field_simp [hden_pos.ne']
  linarith

/-- Lemma (`lem:p_q_star_k`, `usenix.tex:593-600`): in any OSC mechanism with $d \ge 2$ and
$\varepsilon > 0$, $(p^*, q^*) = (\mathrm{oscSelfProb}\, d\,\varepsilon\,k,\,
\mathrm{oscCrossProb}\, d\,\varepsilon\,k)$. -/
theorem OSCMechanism.pStar_eq_and_qStar_eq {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ} {k : ℕ}
    {pStar qStar : ℝ} (osc : OSCMechanism P ε k pStar qStar) (hd : 2 ≤ d) (hε : 0 < ε)
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) :
    pStar = oscSelfProb d ε k ∧ qStar = oscCrossProb d ε k := by
  obtain ⟨hsp, _⟩ := osc.sum_support_and_baseProb (by omega) hε hP
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hden_ne : (k : ℝ) * (Real.exp ε - 1) + (d : ℝ) ≠ 0 := by positivity
  let x₁ : Fin d := ⟨0, by omega⟩
  let x₂ : Fin d := ⟨1, by omega⟩
  have hxx : x₁ ≠ x₂ := by simp [x₁, x₂, Fin.ext_iff]
  refine ⟨?_, ?_⟩
  · have hself : ∑ o : Fin m, osc.toExtremal.supportMat o x₁ * P o x₁ = pStar := by
      simpa [osc.supportMat_eq] using osc.toSymmetric.support_col_inner_self x₁
    calc
      pStar = ∑ o : Fin m, osc.toExtremal.supportMat o x₁ * P o x₁ := hself.symm
      _ = ∑ o : Fin m, Real.exp ε *
            (osc.toExtremal.supportMat o x₁ * osc.toExtremal.baseProb o) :=
          Finset.sum_congr rfl fun o _ ↦ by
            rw [osc.toExtremal.entry_eq o x₁]
            linear_combination (Real.exp ε - 1) * osc.toExtremal.baseProb o *
              osc.toExtremal.supportMat_sq o x₁
      _ = oscSelfProb d ε k := by rw [← Finset.mul_sum, hsp x₁, oscSelfProb_def]; ring
  · have hcross : ∑ o : Fin m, osc.toExtremal.supportMat o x₁ * P o x₂ = qStar := by
      simpa [osc.supportMat_eq] using osc.toSymmetric.support_col_inner_ne hxx
    calc
      qStar = ∑ o : Fin m, osc.toExtremal.supportMat o x₁ * P o x₂ := hcross.symm
      _ = ∑ o : Fin m, ((Real.exp ε - 1) * (osc.toExtremal.supportMat o x₁ *
              osc.toExtremal.supportMat o x₂ * osc.toExtremal.baseProb o) +
            osc.toExtremal.supportMat o x₁ * osc.toExtremal.baseProb o) :=
          Finset.sum_congr rfl fun o _ ↦ by rw [osc.toExtremal.entry_eq o x₂]; ring
      _ = (Real.exp ε - 1) * ∑ o : Fin m, osc.toExtremal.supportMat o x₁ *
              osc.toExtremal.supportMat o x₂ * osc.toExtremal.baseProb o +
            ∑ o : Fin m, osc.toExtremal.supportMat o x₁ * osc.toExtremal.baseProb o := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = oscCrossProb d ε k := by
        rw [osc.pairwise_support_sum hd hε hP hxx, hsp x₁, oscCrossProb_def]
        field_simp [show (d : ℝ) - 1 ≠ 0 by linarith, hden_ne]

end OptimalSymmetricConfig

section OSCVarianceAndL2Loss

variable {d m n : ℕ}

/-- Constant term in the coordinate variance of an OSC estimator (`lem:var_lb`). -/
noncomputable def oscVarConst (d n : ℕ) (ε k : ℝ) : ℝ :=
  ((k * (Real.exp ε - 1) + (d : ℝ) - 1) * (k * (Real.exp ε - 1) + (d : ℝ) - Real.exp ε)) /
    ((n : ℝ) * k * ((d : ℝ) - k) * (Real.exp ε - 1) ^ 2)

/-- Unfolding formula for `oscVarConst`. -/
lemma oscVarConst_def (d n : ℕ) (ε k : ℝ) :
    oscVarConst d n ε k =
      ((k * (Real.exp ε - 1) + (d : ℝ) - 1) * (k * (Real.exp ε - 1) + (d : ℝ) - Real.exp ε)) /
        ((n : ℝ) * k * ((d : ℝ) - k) * (Real.exp ε - 1) ^ 2) := by rfl

/-- Linear slope coefficient (subtracted in `- f(x) * oscVarSlope`) in the coordinate variance
of an OSC estimator (`lem:var_lb`, repaired from the `+` sign typo at `usenix.tex:607`). -/
noncomputable def oscVarSlope (d n : ℕ) (ε k : ℝ) : ℝ :=
  (k ^ 2 * (Real.exp ε - 1) + k * (2 * (d : ℝ) - Real.exp ε - 1) + (d : ℝ) - (d : ℝ) ^ 2) /
    ((n : ℝ) * k * ((d : ℝ) - k) * (Real.exp ε - 1))

/-- Unfolding formula for `oscVarSlope`. -/
lemma oscVarSlope_def (d n : ℕ) (ε k : ℝ) :
    oscVarSlope d n ε k =
      (k ^ 2 * (Real.exp ε - 1) + k * (2 * (d : ℝ) - Real.exp ε - 1) + (d : ℝ) - (d : ℝ) ^ 2) /
        ((n : ℝ) * k * ((d : ℝ) - k) * (Real.exp ε - 1)) := by rfl

/-- Total frequency $L_2$ loss $\mathcal{L}_2^{\mathrm{OSC}}(d, n, \varepsilon, k) =
d \cdot \mathrm{oscVarConst} - \mathrm{oscVarSlope}$ of an OSC estimator. -/
noncomputable def oscFreqL2Loss (d n : ℕ) (ε k : ℝ) : ℝ :=
  (d : ℝ) * oscVarConst d n ε k - oscVarSlope d n ε k

/-- Unfolding formula for `oscFreqL2Loss`. -/
lemma oscFreqL2Loss_def (d n : ℕ) (ε k : ℝ) :
    oscFreqL2Loss d n ε k = (d : ℝ) * oscVarConst d n ε k - oscVarSlope d n ε k := by rfl

private lemma osc_var_identities {ε k : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n) (hε : 0 < ε)
    (hk0 : 0 < k) (hkd : k < (d : ℝ)) :
    (oscCrossProb d ε k * (1 - oscCrossProb d ε k)) /
        ((n : ℝ) * (oscSelfProb d ε k - oscCrossProb d ε k) ^ 2) = oscVarConst d n ε k ∧
      (1 - oscSelfProb d ε k - oscCrossProb d ε k) /
        ((n : ℝ) * (oscSelfProb d ε k - oscCrossProb d ε k)) = -oscVarSlope d n ε k := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hden_ne : k * (Real.exp ε - 1) + (d : ℝ) ≠ 0 := by nlinarith
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hdk_ne : (d : ℝ) - k ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · rw [oscSelfProb_sub_oscCrossProb hd hε hk0.le, oscCrossProb_def, oscVarConst_def]
    field_simp [hd1_ne, hn_ne, hexp_pos.ne', hden_ne, hdk_ne, hk0.ne']; ring
  · rw [oscSelfProb_sub_oscCrossProb hd hε hk0.le, oscSelfProb_def, oscCrossProb_def,
      oscVarSlope_def]
    field_simp [hd1_ne, hn_ne, hexp_pos.ne', hden_ne, hdk_ne, hk0.ne']; ring

/-- Lemma (`lem:var_lb`, `usenix.tex:603-609`, repaired `-` sign on $f(x)$): for any OSC
mechanism with $d \ge 2$, $n \ge 1$, $\varepsilon > 0$, $1 \le k < d$, the symmetric estimator
$\mathrm{LN}(P, Q)$ is unbiased and has coordinate frequency variance
$\mathrm{oscVarConst}\, d\,n\,\varepsilon\,k - f(x) \cdot \mathrm{oscVarSlope}\,
d\,n\,\varepsilon\,k$. -/
theorem OSCMechanism.var_freq_eq {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ} {k : ℕ}
    {pStar qStar : ℝ} (osc : OSCMechanism P ε k pStar qStar) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hε : 0 < ε) (hk1 : 1 ≤ k) (hkd : k < d)
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (X : Fin n → Fin d) (x : Fin d) :
    let Q := symReconMatrix osc.toSymmetric.supportMat pStar qStar
    (∫ O, linearEstimator Q O x ∂clientResponseMeasure hP X = empiricalFreq X x) ∧
      Var[fun O ↦ linearEstimator Q O x; clientResponseMeasure hP X] =
        oscVarConst d n ε k - empiricalFreq X x * oscVarSlope d n ε k := by
  intro Q
  obtain ⟨hp, hq⟩ := osc.pStar_eq_and_qStar_eq hd hε hP
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_lt : (k : ℝ) < (d : ℝ) := by exact_mod_cast hkd
  have hpq : pStar ≠ qStar := by
    rw [hp, hq]; exact oscSelfProb_ne_oscCrossProb hd hε hk_pos hk_lt
  obtain ⟨hunb, hvar⟩ := (symEstimator_expectation_and_var osc.toSymmetric hP hpq hn).1 X x
  obtain ⟨hc, hs⟩ := osc_var_identities hd hn hε hk_pos hk_lt
  exact ⟨hunb, by rw [hvar, hp, hq, hc, hs]; ring⟩

/-- Distribution counterpart of `lem:var_lb`: for any OSC mechanism with $d \ge 2$, $n \ge 1$,
$\varepsilon > 0$, $1 \le k < d$, the symmetric estimator $\mathrm{LN}(P, Q)$ is unbiased for
$\theta$ and satisfies $\mathrm{Var}(\hat{\theta}(x)) = \mathrm{oscVarConst} -
\theta_x\,\mathrm{oscVarSlope} + \frac{\theta_x - \theta_x^2}{n}$. -/
theorem OSCMechanism.expectation_and_var_dist {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ} {k : ℕ}
    {pStar qStar : ℝ} (osc : OSCMechanism P ε k pStar qStar) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hε : 0 < ε) (hk1 : 1 ≤ k) (hkd : k < d)
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (θ : StdSimplex NNReal (Fin d))
    (x : Fin d) :
    let Q := symReconMatrix osc.toSymmetric.supportMat pStar qStar
    (∫ O, linearEstimator Q O x ∂distResponseMeasure hP θ n = (θ.weights x : ℝ)) ∧
      Var[fun O ↦ linearEstimator Q O x; distResponseMeasure hP θ n] =
        oscVarConst d n ε k - (θ.weights x : ℝ) * oscVarSlope d n ε k +
          ((θ.weights x : ℝ) - ((θ.weights x : ℝ)) ^ 2) / (n : ℝ) := by
  intro Q
  obtain ⟨hp, hq⟩ := osc.pStar_eq_and_qStar_eq hd hε hP
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_lt : (k : ℝ) < (d : ℝ) := by exact_mod_cast hkd
  have hpq : pStar ≠ qStar := by
    rw [hp, hq]; exact oscSelfProb_ne_oscCrossProb hd hε hk_pos hk_lt
  obtain ⟨hunb, hvar⟩ := (symEstimator_expectation_and_var osc.toSymmetric hP hpq hn).2 θ x
  obtain ⟨hc, hs⟩ := osc_var_identities hd hn hε hk_pos hk_lt
  exact ⟨hunb, by rw [hvar, hp, hq, hc, hs]; ring⟩

/-- Pointwise and worst-case frequency $L_2$ losses of any OSC symmetric estimator equal
`oscFreqL2Loss d n ε k` identically for every dataset $X$. -/
theorem OSCMechanism.worstFreqL2Loss_eq {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ} {k : ℕ}
    {pStar qStar : ℝ} (osc : OSCMechanism P ε k pStar qStar) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hε : 0 < ε) (hk1 : 1 ≤ k) (hkd : k < d)
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) :
    let Q := symReconMatrix osc.toSymmetric.supportMat pStar qStar
    (∀ X : Fin n → Fin d, freqL2Loss hP (linearEstimator Q) X = oscFreqL2Loss d n ε k) ∧
      worstFreqL2Loss (n := n) hP (linearEstimator Q) = oscFreqL2Loss d n ε k := by
  intro Q
  have hfreq : ∀ X : Fin n → Fin d,
      freqL2Loss hP (linearEstimator Q) X = oscFreqL2Loss d n ε k := fun X ↦ by
    rw [freqL2Loss_eq_sum_var hP
        (fun X' x ↦ (osc.var_freq_eq hd hn hε hk1 hkd hP X' x).1) X,
      Finset.sum_congr rfl fun x _ ↦ (osc.var_freq_eq hd hn hε hk1 hkd hP X x).2,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, sum_empiricalFreq X hn, one_mul, oscFreqL2Loss_def]
  let X₀ : Fin n → Fin d := fun _ ↦ ⟨0, by omega⟩
  refine ⟨hfreq, ?_⟩
  rw [worstFreqL2Loss_def]
  exact csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, ⟨X₀, rfl⟩⟩
    (by rintro _ ⟨X, rfl⟩; exact (hfreq X).le)
    (fun w hw ↦ ⟨_, ⟨X₀, rfl⟩, hw.trans_eq (hfreq X₀).symm⟩)

private noncomputable def uniformSimplexOSC (hd : 1 ≤ d) : StdSimplex NNReal (Fin d) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ Real.toNNReal (1 / (d : ℝ))
  nonneg := fun _ ↦ bot_le
  total := by
    have hd_pos : (0 : ℝ) < d := by positivity
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, NNReal.coe_one, Finsupp.coe_equivFunOnFinite_symm]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Real.coe_toNNReal _ (by positivity)]
    field_simp [hd_pos.ne']

private lemma uniformSimplexOSC_weights (hd : 1 ≤ d) (x : Fin d) :
    ((uniformSimplexOSC hd).weights x : ℝ) = 1 / (d : ℝ) := by
  change (Real.toNNReal (1 / (d : ℝ)) : ℝ) = 1 / (d : ℝ)
  exact Real.coe_toNNReal _ (by positivity)

/-- Pointwise and worst-case distribution $L_2$ losses of any OSC symmetric estimator satisfy
$L_2(\hat{\theta}, \theta, n) = \mathcal{L}_2^{\mathrm{OSC}} + \frac{1 - \|\theta\|_2^2}{n}$
and $\mathcal{L}_2(\hat{\theta}, n) = \mathcal{L}_2^{\mathrm{OSC}} + \frac{1 - 1/d}{n}$. -/
theorem OSCMechanism.worstDistL2Loss_eq {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ} {k : ℕ}
    {pStar qStar : ℝ} (osc : OSCMechanism P ε k pStar qStar) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hε : 0 < ε) (hk1 : 1 ≤ k) (hkd : k < d)
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) :
    let Q := symReconMatrix osc.toSymmetric.supportMat pStar qStar
    (∀ θ : StdSimplex NNReal (Fin d),
        distL2Loss (n := n) hP (linearEstimator Q) θ =
          oscFreqL2Loss d n ε k + (1 - ∑ x : Fin d, ((θ.weights x : ℝ)) ^ 2) / (n : ℝ)) ∧
      worstDistL2Loss (n := n) hP (linearEstimator Q) =
        oscFreqL2Loss d n ε k + (1 - 1 / (d : ℝ)) / (n : ℝ) := by
  intro Q
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdist : ∀ θ : StdSimplex NNReal (Fin d),
      distL2Loss (n := n) hP (linearEstimator Q) θ =
        oscFreqL2Loss d n ε k + (1 - ∑ x : Fin d, ((θ.weights x : ℝ)) ^ 2) / (n : ℝ) := fun θ ↦ by
    have hθ_sum : ∑ x : Fin d, (θ.weights x : ℝ) = 1 := by exact_mod_cast θ.total_of_fintype
    rw [distL2Loss_eq_sum_var hP
        (fun θ' x ↦ (osc.expectation_and_var_dist hd hn hε hk1 hkd hP θ' x).1) θ,
      Finset.sum_congr rfl fun x _ ↦ (osc.expectation_and_var_dist hd hn hε hk1 hkd hP θ x).2,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, hθ_sum, one_mul, ← Finset.sum_div,
      Finset.sum_sub_distrib, hθ_sum, oscFreqL2Loss_def]
  have hunif : distL2Loss (n := n) hP (linearEstimator Q) (uniformSimplexOSC hd1) =
      oscFreqL2Loss d n ε k + (1 - 1 / (d : ℝ)) / (n : ℝ) := by
    rw [hdist (uniformSimplexOSC hd1)]
    simp only [uniformSimplexOSC_weights, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    congr 2; field_simp [hd_pos.ne']
  have hle : ∀ θ : StdSimplex NNReal (Fin d),
      distL2Loss (n := n) hP (linearEstimator Q) θ ≤
        oscFreqL2Loss d n ε k + (1 - 1 / (d : ℝ)) / (n : ℝ) := fun θ ↦ by
    rw [hdist θ]
    have hθ_sum : ∑ x : Fin d, (θ.weights x : ℝ) = 1 := by exact_mod_cast θ.total_of_fintype
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun x : Fin d ↦ (θ.weights x : ℝ))
    rw [hθ_sum, Finset.card_fin, one_pow] at hsq
    have hcs : 1 / (d : ℝ) ≤ ∑ x : Fin d, ((θ.weights x : ℝ)) ^ 2 := (div_le_iff₀' hd_pos).mpr hsq
    linarith [div_le_div_of_nonneg_right
      (show 1 - ∑ x : Fin d, ((θ.weights x : ℝ)) ^ 2 ≤ 1 - 1 / (d : ℝ) by linarith) hn_pos.le]
  refine ⟨hdist, ?_⟩
  rw [worstDistL2Loss_def]
  exact csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, ⟨uniformSimplexOSC hd1, rfl⟩⟩
    (by rintro _ ⟨θ, rfl⟩; exact hle θ)
    (fun w hw ↦ ⟨_, ⟨uniformSimplexOSC hd1, rfl⟩, hw.trans_eq hunif.symm⟩)

end OSCVarianceAndL2Loss

section RealVariableOptimization

/-- Optimal unconstrained $L_2$ risk
$\mathcal{L}_2^*(n) = \frac{(d - 1)[4 d e^\varepsilon - (e^\varepsilon + 1)^2]}
{n d (e^\varepsilon - 1)^2}$ (`thm:optimized_l1_l2`, `usenix.tex:616`). -/
noncomputable def optimalFreqL2Star (d n : ℕ) (ε : ℝ) : ℝ :=
  (((d : ℝ) - 1) * (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2)) /
    ((n : ℝ) * (d : ℝ) * (Real.exp ε - 1) ^ 2)

/-- Unfolding formula for `optimalFreqL2Star`. -/
lemma optimalFreqL2Star_def (d n : ℕ) (ε : ℝ) :
    optimalFreqL2Star d n ε =
      (((d : ℝ) - 1) * (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2)) /
        ((n : ℝ) * (d : ℝ) * (Real.exp ε - 1) ^ 2) := by rfl

/-- Optimal $L_2$ risk at $k = 1$ in the high-privacy regime $e^\varepsilon + 1 \ge d$:
$\frac{(d - 1)(d + 2 e^\varepsilon - 2)}{n (e^\varepsilon - 1)^2}$ (`cor:l1_l2_k=1`). -/
noncomputable def optimalFreqL2KOne (d n : ℕ) (ε : ℝ) : ℝ :=
  (((d : ℝ) - 1) * ((d : ℝ) + 2 * Real.exp ε - 2)) / ((n : ℝ) * (Real.exp ε - 1) ^ 2)

/-- Unfolding formula for `optimalFreqL2KOne`. -/
lemma optimalFreqL2KOne_def (d n : ℕ) (ε : ℝ) :
    optimalFreqL2KOne d n ε =
      (((d : ℝ) - 1) * ((d : ℝ) + 2 * Real.exp ε - 2)) /
        ((n : ℝ) * (Real.exp ε - 1) ^ 2) := by rfl

/-- Deviation ratio $\alpha_-$ at $\Delta k = -1/2$ (`usenix.tex:1223`). -/
noncomputable def oscDeviationAlphaMinus (d : ℕ) (ε : ℝ) : ℝ :=
  (((d : ℝ) - 1) * (Real.exp ε + 1) ^ 4) /
    ((2 * (d : ℝ) - Real.exp ε - 1) * (2 * (d : ℝ) * Real.exp ε + Real.exp ε + 1) *
      (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2))

/-- Unfolding formula for `oscDeviationAlphaMinus`. -/
lemma oscDeviationAlphaMinus_def (d : ℕ) (ε : ℝ) :
    oscDeviationAlphaMinus d ε =
      (((d : ℝ) - 1) * (Real.exp ε + 1) ^ 4) /
        ((2 * (d : ℝ) - Real.exp ε - 1) * (2 * (d : ℝ) * Real.exp ε + Real.exp ε + 1) *
          (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2)) := by rfl

/-- Deviation ratio $\alpha_+$ at $\Delta k = +1/2$ (`cor:l1_l2_deviation`, `usenix.tex:633`). -/
noncomputable def oscDeviationAlphaPlus (d : ℕ) (ε : ℝ) : ℝ :=
  (((d : ℝ) - 1) * (Real.exp ε + 1) ^ 4) /
    ((2 * (d : ℝ) + Real.exp ε + 1) * (2 * (d : ℝ) * Real.exp ε - Real.exp ε - 1) *
      (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2))

/-- Unfolding formula for `oscDeviationAlphaPlus`. -/
lemma oscDeviationAlphaPlus_def (d : ℕ) (ε : ℝ) :
    oscDeviationAlphaPlus d ε =
      (((d : ℝ) - 1) * (Real.exp ε + 1) ^ 4) /
        ((2 * (d : ℝ) + Real.exp ε + 1) * (2 * (d : ℝ) * Real.exp ε - Real.exp ε - 1) *
          (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2)) := by rfl

private lemma osc_pos_facts {d n : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n) (hε : 0 < ε) :
    (2 : ℝ) ≤ d ∧ (0 : ℝ) < (d : ℝ) ∧ (0 : ℝ) < (n : ℝ) ∧ 1 < Real.exp ε ∧
      0 < Real.exp ε - 1 ∧ 0 < Real.exp ε + 1 :=
  ⟨by exact_mod_cast hd, by positivity, by positivity, Real.one_lt_exp_iff.mpr hε,
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hε), by positivity⟩

/-- Exact square-completion identity for `oscFreqL2Loss d n ε k - optimalFreqL2Star d n ε`
(`thm:optimized_l1_l2`, `usenix.tex:1197-1209`). -/
theorem oscFreqL2Loss_sub_optimalFreqL2Star {d n : ℕ} {ε k : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hε : 0 < ε) (hk0 : 0 < k) (hkd : k < (d : ℝ)) :
    oscFreqL2Loss d n ε k - optimalFreqL2Star d n ε =
      (((d : ℝ) - 1) ^ 2 * (k * (Real.exp ε + 1) - (d : ℝ)) ^ 2) /
        ((n : ℝ) * (d : ℝ) * k * ((d : ℝ) - k) * (Real.exp ε - 1) ^ 2) := by
  obtain ⟨_, hd_pos, hn_pos, _, hexp_pos, _⟩ := osc_pos_facts hd hn hε
  have hdk_pos : 0 < (d : ℝ) - k := sub_pos.mpr hkd
  rw [oscFreqL2Loss_def, oscVarConst_def, oscVarSlope_def, optimalFreqL2Star_def]
  field_simp [hn_pos.ne', hd_pos.ne', hk0.ne', hdk_pos.ne', hexp_pos.ne']; ring

/-- Global optimality of `optimalFreqL2Star` over all real $k \in (0, d)$
(`thm:optimized_l1_l2`). -/
theorem optimalFreqL2Star_le_oscFreqL2Loss {d n : ℕ} {ε k : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hε : 0 < ε) (hk0 : 0 < k) (hkd : k < (d : ℝ)) :
    optimalFreqL2Star d n ε ≤ oscFreqL2Loss d n ε k := by
  obtain ⟨_, hd_pos, hn_pos, _, hexp_pos, _⟩ := osc_pos_facts hd hn hε
  have hdk_pos : 0 < (d : ℝ) - k := sub_pos.mpr hkd
  linarith [oscFreqL2Loss_sub_optimalFreqL2Star hd hn hε hk0 hkd,
    show 0 ≤ (((d : ℝ) - 1) ^ 2 * (k * (Real.exp ε + 1) - (d : ℝ)) ^ 2) /
      ((n : ℝ) * (d : ℝ) * k * ((d : ℝ) - k) * (Real.exp ε - 1) ^ 2) by positivity]

/-- `oscFreqL2Loss d n ε k` equals `optimalFreqL2Star d n ε` if and only if
$k = \frac{d}{e^\varepsilon + 1}$. -/
theorem oscFreqL2Loss_eq_optimalFreqL2Star_iff {d n : ℕ} {ε k : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hε : 0 < ε) (hk0 : 0 < k) (hkd : k < (d : ℝ)) :
    oscFreqL2Loss d n ε k = optimalFreqL2Star d n ε ↔ k = (d : ℝ) / (Real.exp ε + 1) := by
  obtain ⟨hd_cast, hd_pos, hn_pos, _, hexp_pos, hexp1_pos⟩ := osc_pos_facts hd hn hε
  have hdk_pos : 0 < (d : ℝ) - k := sub_pos.mpr hkd
  have hden_ne : (n : ℝ) * (d : ℝ) * k * ((d : ℝ) - k) * (Real.exp ε - 1) ^ 2 ≠ 0 := by
    positivity
  rw [← sub_eq_zero, oscFreqL2Loss_sub_optimalFreqL2Star hd hn hε hk0 hkd,
    div_eq_zero_iff, mul_eq_zero]
  simp [hden_ne, show (d : ℝ) - 1 ≠ 0 by linarith, sub_eq_zero, eq_div_iff hexp1_pos.ne']

/-- Exact evaluation at $k^* = \frac{d}{e^\varepsilon + 1}$:
`oscFreqL2Loss d n ε (d / (e^ε + 1)) = optimalFreqL2Star d n ε`. -/
theorem oscFreqL2Loss_at_kStar {d n : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n) (hε : 0 < ε) :
    oscFreqL2Loss d n ε ((d : ℝ) / (Real.exp ε + 1)) = optimalFreqL2Star d n ε := by
  obtain ⟨_, hd_pos, _, hexp_gt, _, hexp1_pos⟩ := osc_pos_facts hd hn hε
  exact (oscFreqL2Loss_eq_optimalFreqL2Star_iff hd hn hε (by positivity)
    ((div_lt_iff₀ hexp1_pos).mpr (by nlinarith))).mpr rfl

/-- Exact evaluation at $k = 1$: `oscFreqL2Loss d n ε 1 = optimalFreqL2KOne d n ε`
(`cor:l1_l2_k=1`). -/
theorem oscFreqL2Loss_one_eq {d n : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n) (hε : 0 < ε) :
    oscFreqL2Loss d n ε 1 = optimalFreqL2KOne d n ε := by
  obtain ⟨hd_cast, _, hn_pos, _, hexp_pos, _⟩ := osc_pos_facts hd hn hε
  rw [oscFreqL2Loss_def, oscVarConst_def, oscVarSlope_def, optimalFreqL2KOne_def]
  field_simp [show (d : ℝ) - 1 ≠ 0 by linarith, hn_pos.ne', hexp_pos.ne']; ring

/-- When $d \le e^\varepsilon + 1$ (`cor:l1_l2_k=1`), $k = 1$ minimizes `oscFreqL2Loss` over all
real $k \in [1, d)$. -/
theorem optimalFreqL2KOne_le_oscFreqL2Loss {d n : ℕ} {ε k : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hε : 0 < ε) (hd_le : (d : ℝ) ≤ Real.exp ε + 1) (hk1 : 1 ≤ k) (hkd : k < (d : ℝ)) :
    optimalFreqL2KOne d n ε ≤ oscFreqL2Loss d n ε k := by
  obtain ⟨hd_cast, _, hn_pos, hexp_gt, hexp_pos, _⟩ := osc_pos_facts hd hn hε
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  have hk0 : 0 < k := by linarith
  have hdk_pos : 0 < (d : ℝ) - k := sub_pos.mpr hkd
  have hidentity : oscFreqL2Loss d n ε k - optimalFreqL2KOne d n ε =
      (((d : ℝ) - 1) * (k - 1) *
        (((d : ℝ) + Real.exp ε ^ 2 - 1) * k - (d : ℝ) * ((d : ℝ) - 1))) /
        ((n : ℝ) * k * ((d : ℝ) - k) * (Real.exp ε - 1) ^ 2) := by
    rw [oscFreqL2Loss_def, oscVarConst_def, oscVarSlope_def, optimalFreqL2KOne_def]
    field_simp [hd1_pos.ne', hn_pos.ne', hk0.ne', hdk_pos.ne', hexp_pos.ne']; ring
  have hcoef_ge : (d : ℝ) * ((d : ℝ) - 1) ≤ (d : ℝ) + Real.exp ε ^ 2 - 1 := by
    have hdiff : (d : ℝ) + Real.exp ε ^ 2 - 1 - (d : ℝ) * ((d : ℝ) - 1) =
        (Real.exp ε + (d : ℝ) - 1) * (Real.exp ε + 1 - (d : ℝ)) := by ring
    nlinarith
  have hlin_nonneg : 0 ≤ ((d : ℝ) + Real.exp ε ^ 2 - 1) * k - (d : ℝ) * ((d : ℝ) - 1) := by
    nlinarith
  linarith [hidentity, div_nonneg (mul_nonneg (mul_nonneg hd1_pos.le (show 0 ≤ k - 1 by linarith))
    hlin_nonneg) (show 0 ≤ (n : ℝ) * k * ((d : ℝ) - k) * (Real.exp ε - 1) ^ 2 by positivity)]

private lemma four_mul_d_exp_sub_sq_pos {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hdom : (Real.exp ε + 1) / 2 < (d : ℝ)) :
    0 < 4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2 := by
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hfact : 4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2 =
      2 * Real.exp ε * (2 * (d : ℝ) - (Real.exp ε + 1)) +
        (Real.exp ε + 1) * (Real.exp ε - 1) := by
    ring
  nlinarith

private lemma oscFreqL2Loss_kStar_shift {d n : ℕ} {ε δ : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hε : 0 < ε) (hdom : (Real.exp ε + 1) / 2 < (d : ℝ))
    (hk0 : 0 < (d : ℝ) / (Real.exp ε + 1) + δ)
    (hkd : (d : ℝ) / (Real.exp ε + 1) + δ < (d : ℝ)) :
    oscFreqL2Loss d n ε ((d : ℝ) / (Real.exp ε + 1) + δ) =
      optimalFreqL2Star d n ε *
        (1 + (((d : ℝ) - 1) * (Real.exp ε + 1) ^ 4 * δ ^ 2) /
          (((d : ℝ) + (Real.exp ε + 1) * δ) * ((d : ℝ) * Real.exp ε - (Real.exp ε + 1) * δ) *
            (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2))) := by
  let k : ℝ := (d : ℝ) / (Real.exp ε + 1) + δ
  obtain ⟨_, hd_pos, hn_pos, _, hexp_pos, hexp1_pos⟩ := osc_pos_facts hd hn hε
  have hdk_pos : 0 < (d : ℝ) - k := sub_pos.mpr hkd
  have hdisc_pos := four_mul_d_exp_sub_sq_pos hε hdom
  have ha_eq : k * (Real.exp ε + 1) = (d : ℝ) + (Real.exp ε + 1) * δ := by
    dsimp only [k]; field_simp [hexp1_pos.ne']
  have hb_eq :
      ((d : ℝ) - k) * (Real.exp ε + 1) = (d : ℝ) * Real.exp ε - (Real.exp ε + 1) * δ := by
    dsimp only [k]; field_simp [hexp1_pos.ne']; ring
  have ha_pos : 0 < (d : ℝ) + (Real.exp ε + 1) * δ := by rw [← ha_eq]; positivity
  have hb_pos : 0 < (d : ℝ) * Real.exp ε - (Real.exp ε + 1) * δ := by rw [← hb_eq]; positivity
  have hprod_eq : k * ((d : ℝ) - k) =
      (((d : ℝ) + (Real.exp ε + 1) * δ) * ((d : ℝ) * Real.exp ε - (Real.exp ε + 1) * δ)) /
        (Real.exp ε + 1) ^ 2 := by rw [← ha_eq, ← hb_eq]; field_simp [hexp1_pos.ne']
  have hlhs' : oscFreqL2Loss d n ε k - optimalFreqL2Star d n ε =
      (((d : ℝ) - 1) ^ 2 * (Real.exp ε + 1) ^ 4 * δ ^ 2) /
        ((n : ℝ) * (d : ℝ) * ((d : ℝ) + (Real.exp ε + 1) * δ) *
          ((d : ℝ) * Real.exp ε - (Real.exp ε + 1) * δ) * (Real.exp ε - 1) ^ 2) := by
    rw [oscFreqL2Loss_sub_optimalFreqL2Star (k := k) hd hn hε hk0 hkd,
      show (n : ℝ) * (d : ℝ) * k * ((d : ℝ) - k) * (Real.exp ε - 1) ^ 2 =
        (n : ℝ) * (d : ℝ) * (k * ((d : ℝ) - k)) * (Real.exp ε - 1) ^ 2 by ring,
      hprod_eq, show k * (Real.exp ε + 1) - (d : ℝ) = (Real.exp ε + 1) * δ by rw [ha_eq]; ring]
    field_simp [hd_pos.ne', hn_pos.ne', hexp_pos.ne', hexp1_pos.ne', ha_pos.ne', hb_pos.ne']
  have hratio : oscFreqL2Loss d n ε k - optimalFreqL2Star d n ε = optimalFreqL2Star d n ε *
      ((((d : ℝ) - 1) * (Real.exp ε + 1) ^ 4 * δ ^ 2) /
        (((d : ℝ) + (Real.exp ε + 1) * δ) * ((d : ℝ) * Real.exp ε - (Real.exp ε + 1) * δ) *
          (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2))) := by
    rw [hlhs', optimalFreqL2Star_def, div_mul_div_comm,
      div_eq_div_iff (by positivity) (by positivity)]; ring
  rw [mul_add, mul_one]; linarith

/-- Near-optimality deviation bound (`cor:l1_l2_deviation`, `usenix.tex:1223-1226`): whenever
$\frac{e^\varepsilon + 1}{2} < d$, any $k \in (0, d)$ within $1/2$ of
$k^* = \frac{d}{e^\varepsilon + 1}$ satisfies
$\mathcal{L}_2^{\mathrm{OSC}}(k) \le \mathcal{L}_2^*(n)(1 + \alpha_-)$. -/
theorem oscFreqL2Loss_le_optimal_mul_one_add_alphaMinus {d n : ℕ} {ε k : ℝ} (hd : 2 ≤ d)
    (hn : 1 ≤ n) (hε : 0 < ε) (hdom : (Real.exp ε + 1) / 2 < (d : ℝ))
    (hk0 : 0 < k) (hkd : k < (d : ℝ))
    (hnear : |k - (d : ℝ) / (Real.exp ε + 1)| ≤ 1 / 2) :
    oscFreqL2Loss d n ε k ≤ optimalFreqL2Star d n ε * (1 + oscDeviationAlphaMinus d ε) := by
  obtain ⟨hd_cast, hd_pos, hn_pos, hexp_gt, hexp_pos, hexp1_pos⟩ := osc_pos_facts hd hn hε
  have hdk_pos : 0 < (d : ℝ) - k := sub_pos.mpr hkd
  have hdisc_pos := four_mul_d_exp_sub_sq_pos hε hdom
  have h2d_sub_pos : 0 < 2 * (d : ℝ) - Real.exp ε - 1 := by linarith
  have h2de_add_pos : 0 < 2 * (d : ℝ) * Real.exp ε + Real.exp ε + 1 := by positivity
  let kMinus : ℝ := (d : ℝ) / (Real.exp ε + 1) - 1 / 2
  have hk_bounds : (d : ℝ) / (Real.exp ε + 1) - 1 / 2 ≤ k ∧
      k ≤ (d : ℝ) / (Real.exp ε + 1) + 1 / 2 := by
    have h := abs_sub_le_iff.mp hnear; constructor <;> linarith
  have hnum_le : (k * (Real.exp ε + 1) - (d : ℝ)) ^ 2 ≤ ((Real.exp ε + 1) / 2) ^ 2 := by
    have heq : k * (Real.exp ε + 1) - (d : ℝ) =
        (k - (d : ℝ) / (Real.exp ε + 1)) * (Real.exp ε + 1) := by field_simp [hexp1_pos.ne']
    exact sq_le_sq.mpr (by
      rw [heq, abs_mul, abs_of_pos hexp1_pos, abs_of_pos (div_pos hexp1_pos (by norm_num))]
      nlinarith)
  have hkMinus_prod_eq : kMinus * ((d : ℝ) - kMinus) =
      ((2 * (d : ℝ) - Real.exp ε - 1) * (2 * (d : ℝ) * Real.exp ε + Real.exp ε + 1)) /
        (4 * (Real.exp ε + 1) ^ 2) := by
    dsimp only [kMinus]; field_simp [hexp1_pos.ne']; ring
  have hkMinus_prod_pos : 0 < kMinus * ((d : ℝ) - kMinus) := by rw [hkMinus_prod_eq]; positivity
  have hprod_le : kMinus * ((d : ℝ) - kMinus) ≤ k * ((d : ℝ) - k) := by
    have hfact : k * ((d : ℝ) - k) - kMinus * ((d : ℝ) - kMinus) =
        (k - kMinus) * ((d : ℝ) - k - kMinus) := by ring
    have h2k : 2 * ((d : ℝ) / (Real.exp ε + 1)) < (d : ℝ) := by
      rw [← mul_div_assoc, div_lt_iff₀ hexp1_pos]; nlinarith
    have hkM : kMinus = (d : ℝ) / (Real.exp ε + 1) - 1 / 2 := rfl
    linarith [mul_nonneg (show 0 ≤ k - kMinus by linarith [hk_bounds.1])
      (show 0 ≤ (d : ℝ) - k - kMinus by linarith [hk_bounds.2])]
  have hfrac_le := div_le_div₀ (by positivity) hnum_le hkMinus_prod_pos hprod_le
  have hrhs_eq :
      (((d : ℝ) - 1) ^ 2 / ((n : ℝ) * (d : ℝ) * (Real.exp ε - 1) ^ 2)) *
          (((Real.exp ε + 1) / 2) ^ 2 / (kMinus * ((d : ℝ) - kMinus))) =
        optimalFreqL2Star d n ε * oscDeviationAlphaMinus d ε := by
    rw [hkMinus_prod_eq, optimalFreqL2Star_def, oscDeviationAlphaMinus_def,
      div_div_eq_mul_div, div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (by positivity) (by positivity)]; ring
  have hlhs_eq : oscFreqL2Loss d n ε k - optimalFreqL2Star d n ε =
      (((d : ℝ) - 1) ^ 2 / ((n : ℝ) * (d : ℝ) * (Real.exp ε - 1) ^ 2)) *
        ((k * (Real.exp ε + 1) - (d : ℝ)) ^ 2 / (k * ((d : ℝ) - k))) := by
    rw [oscFreqL2Loss_sub_optimalFreqL2Star hd hn hε hk0 hkd, div_mul_div_comm,
      div_eq_div_iff (by positivity) (by positivity)]; ring
  linarith [mul_le_mul_of_nonneg_left hfrac_le
    (show 0 ≤ ((d : ℝ) - 1) ^ 2 / ((n : ℝ) * (d : ℝ) * (Real.exp ε - 1) ^ 2) by positivity)]

/-- Exact half-integer midpoint formula (`cor:l1_l2_deviation`, `usenix.tex:628-633`,
`1220-1226`): when $k^* = \frac{d}{e^\varepsilon + 1} = m + \frac{1}{2}$ for an integer
$1 \le m$ with $m + 1 < d$, the better of the two nearest integers $\{m, m + 1\}$ is $m + 1 =
k^* + \frac{1}{2}$ and attains $\mathcal{L}_2^*(n)(1 + \alpha_+)$. -/
theorem oscFreqL2Loss_midpoint_min_eq {d n m : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hε : 0 < ε) (hm1 : 1 ≤ m) (hmd : m + 1 < d)
    (hkStar : (d : ℝ) / (Real.exp ε + 1) = (m : ℝ) + 1 / 2) :
    min (oscFreqL2Loss d n ε (m : ℝ)) (oscFreqL2Loss d n ε ((m + 1 : ℕ) : ℝ)) =
        oscFreqL2Loss d n ε ((d : ℝ) / (Real.exp ε + 1) + 1 / 2) ∧
      oscFreqL2Loss d n ε ((d : ℝ) / (Real.exp ε + 1) + 1 / 2) =
        optimalFreqL2Star d n ε * (1 + oscDeviationAlphaPlus d ε) := by
  obtain ⟨hd_cast, hd_pos, hn_pos, hexp_gt, hexp_pos, hexp1_pos⟩ := osc_pos_facts hd hn hε
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm_lt : (m : ℝ) + 1 < (d : ℝ) := by exact_mod_cast hmd
  have hdom : (Real.exp ε + 1) / 2 < (d : ℝ) := by
    have hhalf : (1 / 2 : ℝ) < (d : ℝ) / (Real.exp ε + 1) := by linarith
    rw [lt_div_iff₀ hexp1_pos] at hhalf; linarith
  have hdisc_pos := four_mul_d_exp_sub_sq_pos hε hdom
  have hstar_pos : 0 < optimalFreqL2Star d n ε := by rw [optimalFreqL2Star_def]; positivity
  have h2d_sub_pos : 0 < 2 * (d : ℝ) - Real.exp ε - 1 := by linarith
  have h2de_add_pos : 0 < 2 * (d : ℝ) * Real.exp ε + Real.exp ε + 1 := by positivity
  have h2d_add_pos : 0 < 2 * (d : ℝ) + Real.exp ε + 1 := by positivity
  have h2de_sub_pos : 0 < 2 * (d : ℝ) * Real.exp ε - Real.exp ε - 1 := by nlinarith
  have ha1 : 0 < (d : ℝ) + (Real.exp ε + 1) * (1 / 2) := by linarith
  have hb1 : 0 < (d : ℝ) * Real.exp ε - (Real.exp ε + 1) * (1 / 2) := by linarith
  have ha2 : 0 < (d : ℝ) + (Real.exp ε + 1) * (-1 / 2) := by linarith
  have hb2 : 0 < (d : ℝ) * Real.exp ε - (Real.exp ε + 1) * (-1 / 2) := by linarith
  have hm_eq : (m : ℝ) = (d : ℝ) / (Real.exp ε + 1) - 1 / 2 := by linarith
  have hm1_eq : ((m + 1 : ℕ) : ℝ) = (d : ℝ) / (Real.exp ε + 1) + 1 / 2 := by push_cast; linarith
  have hplus_eq : oscFreqL2Loss d n ε ((d : ℝ) / (Real.exp ε + 1) + 1 / 2) =
      optimalFreqL2Star d n ε * (1 + oscDeviationAlphaPlus d ε) := by
    rw [oscFreqL2Loss_kStar_shift (δ := 1 / 2) hd hn hε hdom (by linarith) (by linarith),
      oscDeviationAlphaPlus_def]
    congr 2; rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  have hminus_eq : oscFreqL2Loss d n ε ((d : ℝ) / (Real.exp ε + 1) - 1 / 2) =
      optimalFreqL2Star d n ε * (1 + oscDeviationAlphaMinus d ε) := by
    have hsub := oscFreqL2Loss_kStar_shift (δ := -1 / 2) hd hn hε hdom (by linarith) (by linarith)
    rw [show (d : ℝ) / (Real.exp ε + 1) + -1 / 2 = (d : ℝ) / (Real.exp ε + 1) - 1 / 2 by ring]
      at hsub
    rw [hsub, oscDeviationAlphaMinus_def]
    congr 2; rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  have halpha_lt : oscDeviationAlphaPlus d ε < oscDeviationAlphaMinus d ε := by
    rw [oscDeviationAlphaPlus_def, oscDeviationAlphaMinus_def]
    refine div_lt_div_of_pos_left (by positivity) (by positivity) ?_
    have he2 : 0 < Real.exp ε ^ 2 - 1 := by nlinarith
    have hdiff :
        (2 * (d : ℝ) + Real.exp ε + 1) * (2 * (d : ℝ) * Real.exp ε - Real.exp ε - 1) *
            (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2) -
          (2 * (d : ℝ) - Real.exp ε - 1) * (2 * (d : ℝ) * Real.exp ε + Real.exp ε + 1) *
            (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2) =
          4 * (d : ℝ) * (Real.exp ε ^ 2 - 1) *
            (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2) := by ring
    linarith [show 0 < 4 * (d : ℝ) * (Real.exp ε ^ 2 - 1) *
      (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2) by positivity]
  have hle : oscFreqL2Loss d n ε ((m + 1 : ℕ) : ℝ) ≤ oscFreqL2Loss d n ε (m : ℝ) := by
    rw [hm1_eq, hm_eq, hplus_eq, hminus_eq]
    exact mul_le_mul_of_nonneg_left (by linarith) hstar_pos.le
  exact ⟨by rw [min_eq_right hle, hm1_eq], hplus_eq⟩

end RealVariableOptimization

end Papers.arxiv_2603_11523

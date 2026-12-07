module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert L. Frank, Paata Ivanisvili, "A
   counterexample to the Kato conjecture for positive commutators", arXiv:2608.07805 (v1),
   https://arxiv.org/abs/2608.07805. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07805.ArctanStrip
public import Papers.arxiv_2608_07805.FockFactorization
public import Papers.arxiv_2608_07805.NormBound
public import Papers.arxiv_2608_07805.SchurBound

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Main Counterexample Theorem and Refutation of the Kato Conjecture

This module proves the two headline results from Section 1 of Rupert L. Frank and Paata
Ivanisvili, *A counterexample to the Kato conjecture for positive commutators*
(`arXiv:2608.07805v1`):

1. **Theorem 1 (`\label{thm:main}`, `mainCommutator_pos_and_trace`)**: the operator
   $C := i[\arctan(P), \arctan(Q)]$ on $L^2(\mathbb{R})$ is nonnegative, trace class, and satisfies
   $\mathrm{Tr}\, C = \pi / 2$. Both the derivation via Propositions `prop:poscommgen` and
   `prop:normbound` (`mainCommutator_pos_and_trace`) and the elementary derivation via Schur's test
   `lem:k-bound` (`mainCommutator_pos_and_trace_of_schur`) are formalized.
2. **Corollary 3 (line 140, `not_katoConjecture`)**: Conjecture `conj:Kato` fails, since
   $C \ge 0$ and $C \ne 0$, while $\arctan \in K_1 \setminus \bigcup_{a > 1} K_a$ and
   $-\arctan \notin \bigcup_{a > 0} K_a$ (Proposition `prop:arctan-strip`), leaving no pair of
   strips $S_a, S_b$ with $a b = \pi / 2 > 1$.

## Main declarations

* `Papers.«arxiv-2608.07805».two_mul_inv_norm_katoTeven_gt_one`: $1 < 2 \|T_{\mathrm{even}}\|^{-1}$.
* `Papers.«arxiv-2608.07805».mainCommutator_pos_and_trace`,
  `Papers.«arxiv-2608.07805».mainCommutator_pos_and_trace_of_schur`: positivity, trace-class
  property, and trace $\mathrm{Tr}\, C = \pi / 2$ of $C = i[\arctan(P), \arctan(Q)]$ (`thm:main`).
* `Papers.«arxiv-2608.07805».mainCommutator_ne_zero`: $C \ne 0$.
* `Papers.«arxiv-2608.07805».not_katoConjecture`: refutation of the Kato conjecture (Corollary 3).

## Source correspondence

Corresponds to `main_v4.tex` (`arXiv:2608.07805v1`), Section 1:
* Theorem 1 (`\label{thm:main}`, `\label{eq:main-positive}`, `\label{eq:trace-main}`):
  `mainCommutator_pos_and_trace`, `mainCommutator_ne_zero`.
* Line 211 (simpler proof via `lem:k-bound`): `mainCommutator_pos_and_trace_of_schur`.
* Corollary 3 (line 140, refuting `\label{conj:Kato}`): `not_katoConjecture`.

-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2608_07805

/-- Since $0 < \|T_{\mathrm{even}}\| \le 0.64 < 2$, we have $1 < 2 \|T_{\mathrm{even}}\|^{-1}$. -/
theorem two_mul_inv_norm_katoTeven_gt_one : (1 : ℝ) < 2 * ‖katoTeven‖⁻¹ := by
  have hpos : 0 < ‖katoTeven‖ := norm_katoTeven_pos
  have hlt : ‖katoTeven‖ < 2 := by linarith [norm_katoTeven_le]
  rw [← div_eq_mul_inv]
  exact (one_lt_div hpos).2 hlt

/-- **Theorem 1 (`thm:main`, equations `eq:main-positive` and `eq:trace-main`)**:
the commutator $C := i[\arctan(P), \arctan(Q)]$ on $L^2(\mathbb{R})$ is nonnegative, trace class,
and has operator trace $\mathrm{Tr}\, C = \pi / 2$. -/
theorem mainCommutator_pos_and_trace :
    0 ≤ mainCommutator ∧ IsTraceClass mainCommutator ∧
      mainCommutator.operatorTrace = (Real.pi / 2 : ℂ) := by
  rw [mainCommutator_def]
  refine commutatorArctanScaled_pos_and_trace (α := 1) (β := 1) (by positivity) ?_
  simpa using two_mul_inv_norm_katoTeven_gt_one.le

/-- Alternative derivation of Theorem 1 (`thm:main`) using only the elementary Schur norm bound
$\|T_{\mathrm{even}}\| \le \|T\| \le 3\pi/5 < 2$ (`lem:k-bound`) and the $s = 1$ Fock-space
factorization of $C_1 = C$ (Section 1, line 211). -/
theorem mainCommutator_pos_and_trace_of_schur :
    0 ≤ mainCommutator ∧ IsTraceClass mainCommutator ∧
      mainCommutator.operatorTrace = (Real.pi / 2 : ℂ) := by
  have hpos : 0 < ‖katoTeven‖ := norm_katoTeven_pos
  have hlt : ‖katoTeven‖ < 2 := norm_katoTeven_lt_two
  have hle : (1 : ℝ)⁻¹ ^ 2 ≤ 2 * ‖katoTeven‖⁻¹ := by
    rw [inv_one, one_pow, ← div_eq_mul_inv]
    exact ((one_lt_div hpos).2 hlt).le
  rw [mainCommutator_eq_commutatorCs_one]
  exact commutatorCs_pos_and_trace zero_lt_one hle

/-- The main counterexample commutator $C = i[\arctan(P), \arctan(Q)]$ is nonzero (since its
operator trace is $\pi / 2 \ne 0$). -/
theorem mainCommutator_ne_zero : mainCommutator ≠ 0 := by
  intro h0
  have htr := mainCommutator_pos_and_trace.2.2
  rw [h0, ContinuousLinearMap.operatorTrace_zero] at htr
  have hpi : (Real.pi / 2 : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos Real.pi_pos two_pos).ne'
  exact hpi htr.symm

/-- **Corollary 3 (line 140)**: Conjecture `conj:Kato` fails. -/
theorem not_katoConjecture : ¬ KatoConjecture := by
  intro hKato
  have hbdd : ∃ C : ℝ, ∀ x : ℝ, |Real.arctan x| ≤ C :=
    ⟨Real.pi / 2, fun x ↦ by simpa using abs_arctanScaled_le 1 x⟩
  have hcomm_eq :
      katoCommutator Real.arctan Real.arctan Real.continuous_arctan.measurable hbdd
        Real.continuous_arctan.measurable hbdd = mainCommutator := by
    rw [mainCommutator_def, commutatorArctanScaled_def]
    exact katoCommutator_congr_ae
      (Filter.Eventually.of_forall fun x ↦ (arctanScaled_one x).symm)
      (Filter.Eventually.of_forall fun x ↦ (arctanScaled_one x).symm)
  obtain ⟨hpos, _, _⟩ := mainCommutator_pos_and_trace
  obtain ⟨a, b, ha, hb, hab, f', g', hf_ae, hg_ae, hcases⟩ :=
    hKato Real.arctan Real.arctan Real.continuous_arctan.measurable hbdd
      Real.continuous_arctan.measurable hbdd
      (hcomm_eq.symm ▸ hpos)
      (hcomm_eq.symm ▸ mainCommutator_ne_zero)
  have hpi_gt : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  rcases hcases with ⟨hfKa, hgKb⟩ | ⟨hnfKa, _⟩
  · have hf_eq : f' = Real.arctan :=
      ((continuous_of_mem_katoClass ha hfKa).ae_eq_iff_eq volume
        Real.continuous_arctan).1 hf_ae
    have hg_eq : g' = Real.arctan :=
      ((continuous_of_mem_katoClass hb hgKb).ae_eq_iff_eq volume
        Real.continuous_arctan).1 hg_ae
    rw [hf_eq] at hfKa
    rw [hg_eq] at hgKb
    have ha_le : a ≤ 1 := by
      by_contra hlt
      exact arctan_notMem_katoClass_of_lt (not_le.1 hlt) hfKa
    have hb_le : b ≤ 1 := by
      by_contra hlt
      exact arctan_notMem_katoClass_of_lt (not_le.1 hlt) hgKb
    have hab_le : a * b ≤ 1 := by nlinarith
    linarith
  · have hnf_ae : (fun x : ℝ ↦ -f' x) =ᵐ[volume] fun x : ℝ ↦ -Real.arctan x :=
      hf_ae.mono fun x hx ↦ by simp [hx]
    have hnf_eq : (fun x : ℝ ↦ -f' x) = fun x : ℝ ↦ -Real.arctan x :=
      ((continuous_of_mem_katoClass ha hnfKa).ae_eq_iff_eq volume
        Real.continuous_arctan.neg).1 hnf_ae
    rw [hnf_eq] at hnfKa
    exact neg_arctan_notMem_katoClass ha hnfKa

end Papers.arxiv_2608_07805

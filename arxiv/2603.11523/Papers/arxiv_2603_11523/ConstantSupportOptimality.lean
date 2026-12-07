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

public import Papers.arxiv_2603_11523.OptimalSymmetric
public import Papers.arxiv_2603_11523.UnbiasedInjectivityAndSpectral

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Support Optimality and OSC Reconstruction Equivalence (`arXiv:2603.11523v2`)

Formalizes extremal Fisher trace concavity (`thm:constant_support_optimality`), universal
extremal Fisher trace upper bounds, and symmetric OSC reconstruction equivalence
(`thm:optimized_urp_reconstruction`) from Section 3.3 and Appendices B.3–B.4 of Mingen Pan,
*"Strict Optimality of Frequency and Distribution Estimation Under Local Differential Privacy"*
(`arXiv:2603.11523v2`):

- `trace_fisherUnconstrained_extremal_eq`, `trace_fisherUnconstrained_extremal_le_constSupport`,
  `constant_support_optimality`, `trace_fisherUnconstrained_extremal_le`,
  `trace_fisherUnconstrained_extremal_le_kOne`: extremal Fisher trace expansion, concavity bound
  (`thm:constant_support_optimality`), and universal trace upper bounds.
- `osc_optReconMatrix_eq_symReconMatrix` and `osc_worstFreqL2Loss_eq_urp_optRecon`
  (`thm:optimized_urp_reconstruction`).

## Source correspondence
- `usenix.tex` lines 558–591 and 1037–1112 (`arXiv:2603.11523v2`).

## Formalization Notes
- `thm:constant_support_optimality` and `thm:optimized_urp_reconstruction` (`usenix.tex:560-578`,
  `1057`, `1074`) rely on $S^T P = (p^* - q^*) I + q^* J$ (symmetry); without symmetry or URP
  symmetrization, constant support alone does not minimize $\mathcal{L}_2$ or equalize $Q^*$.
- In `usenix.tex:1061`, $\overline{P}^{-1} = \frac{1}{(e^\varepsilon - 1)k + d} P_O^{-1}$ misses
  a factor of $d$ and implicitly requires $p_o > 0$ for all outputs $o$.
-/

public section

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory InformationTheory Convexity

namespace Papers.arxiv_2603_11523

section ExtremalAndOSCOptimality

variable {d m n : ℕ}

private lemma sum_avgRowVec_eq_one {P : Matrix (Fin m) (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (hd : 1 ≤ d) :
    ∑ o : Fin m, avgRowVec P o = 1 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  simp_rw [avgRowVec_apply, ← Finset.sum_div]
  rw [show (∑ o : Fin m, ∑ x : Fin d, P o x) = ∑ x : Fin d, ∑ o : Fin m, P o x from
    Finset.sum_comm]
  have hcol : ∀ x : Fin d, ∑ o : Fin m, P o x = 1 := fun x ↦ by simpa using hP.sum_eq_one x
  simp_rw [hcol, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    div_self hd_pos.ne']

/-- Exact trace expansion of $\mathscr{I}_U(P, \frac{1}{d}\mathbf{1}) = P^T \overline{P}^{-1} P$
for any extremal mechanism (`usenix.tex:1050`). -/
theorem trace_fisherUnconstrained_extremal_eq {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ}
    (E : ExtremalMechanism P ε) (hd : 1 ≤ d) (hε : 0 < ε) :
    Matrix.trace (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))) =
      (d : ℝ) * ∑ o : Fin m, E.baseProb o *
        (((Real.exp ε ^ 2 - 1) * E.supportSize o + (d : ℝ)) /
          ((Real.exp ε - 1) * E.supportSize o + (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  rw [fisherUnconstrained_uniform_eq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, invDiag_apply]
  have hswap :
      (∑ x : Fin d, ∑ k : Fin m,
          (∑ o : Fin m, P o x * (if o = k then (avgRowVec P o)⁻¹ else 0)) * P k x) =
        ∑ o : Fin m, (avgRowVec P o)⁻¹ * ∑ x : Fin d, (P o x) ^ 2 := by
    calc (∑ x : Fin d, ∑ k : Fin m,
            (∑ o : Fin m, P o x * (if o = k then (avgRowVec P o)⁻¹ else 0)) * P k x)
        = ∑ x : Fin d, ∑ o : Fin m, (avgRowVec P o)⁻¹ * (P o x) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun o _ ↦ ?_
          rw [Finset.sum_eq_single o (fun _ _ hne ↦ by simp [hne])
            (fun h ↦ absurd (Finset.mem_univ o) h)]
          simp only [↓reduceIte]; ring
      _ = ∑ o : Fin m, (avgRowVec P o)⁻¹ * ∑ x : Fin d, (P o x) ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun o _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  have havg : avgRowVec P o =
      E.baseProb o * ((Real.exp ε - 1) * E.supportSize o + (d : ℝ)) / (d : ℝ) := by
    rw [avgRowVec_apply, E.supportSize_def]
    simp_rw [E.entry_eq o, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have hsq : ∑ x : Fin d, (P o x) ^ 2 =
      E.baseProb o ^ 2 * ((Real.exp ε ^ 2 - 1) * E.supportSize o + (d : ℝ)) := by
    have hpt : ∀ x : Fin d, (P o x) ^ 2 =
        E.baseProb o ^ 2 * ((Real.exp ε ^ 2 - 1) * E.supportMat o x + 1) := fun x ↦ by
      rw [E.entry_eq o x]
      linear_combination E.baseProb o ^ 2 * (Real.exp ε - 1) ^ 2 * E.supportMat_sq o x
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_one, E.supportSize_def]
  have hden_pos : 0 < (Real.exp ε - 1) * E.supportSize o + (d : ℝ) := by
    have hk_nn := E.supportSize_nonneg o; positivity
  by_cases hp0 : E.baseProb o = 0
  · simp [hp0, hsq]
  · rw [havg, hsq]; field_simp [hp0, hden_pos.ne', hd_pos.ne']

/-- Concavity inequality (`thm:constant_support_optimality`, `usenix.tex:1052`): for any
extremal Markov matrix $P$ with $d \ge 1$ and $\varepsilon > 0$, letting $S_p = \sum_o p_o > 0$
and $k_{\mathrm{avg}} = (\sum_o p_o k_o) / S_p$, the Fisher trace is maximized at constant
support size $k_{\mathrm{avg}}$. -/
theorem trace_fisherUnconstrained_extremal_le_constSupport {P : Matrix (Fin m) (Fin d) ℝ}
    {ε : ℝ} (E : ExtremalMechanism P ε) (hd : 1 ≤ d) (hε : 0 < ε)
    (hSp_pos : 0 < ∑ o : Fin m, E.baseProb o) :
    let Sp := ∑ o : Fin m, E.baseProb o
    let k := (∑ o : Fin m, E.baseProb o * E.supportSize o) / Sp
    Matrix.trace (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))) ≤
      (d : ℝ) * Sp *
        (((Real.exp ε ^ 2 - 1) * k + (d : ℝ)) / ((Real.exp ε - 1) * k + (d : ℝ))) := by
  intro Sp k
  have hd_pos : (0 : ℝ) < d := by positivity
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hk_nn : 0 ≤ k := div_nonneg (Finset.sum_nonneg fun o _ ↦
    mul_nonneg (E.baseProb_nonneg o) (E.supportSize_nonneg o)) hSp_pos.le
  let e := Real.exp ε
  let u : ℝ → ℝ := fun t ↦ (e - 1) * t + (d : ℝ)
  have hu_pos : ∀ {t : ℝ}, 0 ≤ t → 0 < u t := fun {t} ht ↦ by dsimp only [u, e]; positivity
  have hphi_tan : ∀ {t : ℝ}, 0 ≤ t →
      ((e ^ 2 - 1) * t + (d : ℝ)) / u t ≤
        ((e ^ 2 - 1) * k + (d : ℝ)) / u k +
          (e * (e - 1) * (d : ℝ) / u k ^ 2) * (t - k) := fun {t} ht ↦ by
    have hden1 : 0 < (e - 1) * k + (d : ℝ) := by dsimp only [e]; positivity
    have hden2 : 0 < (e - 1) * t + (d : ℝ) := by dsimp only [e]; positivity
    have huk := hu_pos hk_nn; have hut := hu_pos ht
    have hid : ((e ^ 2 - 1) * k + (d : ℝ)) / u k +
          (e * (e - 1) * (d : ℝ) / u k ^ 2) * (t - k) - ((e ^ 2 - 1) * t + (d : ℝ)) / u t =
        (e * (e - 1) ^ 2 * (d : ℝ) * (t - k) ^ 2) / (u k ^ 2 * u t) := by
      dsimp only [u]
      rw [div_mul_eq_mul_div, div_add_div _ _ hden1.ne' (sq_pos_of_pos hden1).ne',
        div_sub_div _ _ (mul_pos hden1 (sq_pos_of_pos hden1)).ne' hden2.ne',
        div_eq_div_iff (mul_pos (mul_pos hden1 (sq_pos_of_pos hden1)) hden2).ne'
          (mul_pos (sq_pos_of_pos hden1) hden2).ne']
      ring
    have hnn : 0 ≤ (e * (e - 1) ^ 2 * (d : ℝ) * (t - k) ^ 2) / (u k ^ 2 * u t) := by
      dsimp only [e, u]; positivity
    linarith
  have hsum_diff : ∑ o : Fin m, E.baseProb o * (E.supportSize o - k) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    dsimp only [k, Sp]; field_simp [hSp_pos.ne']; ring
  rw [trace_fisherUnconstrained_extremal_eq E hd hε]
  have hle_sum : ∑ o : Fin m, E.baseProb o *
        (((e ^ 2 - 1) * E.supportSize o + (d : ℝ)) / u (E.supportSize o)) ≤
      ∑ o : Fin m, E.baseProb o *
        (((e ^ 2 - 1) * k + (d : ℝ)) / u k +
          (e * (e - 1) * (d : ℝ) / u k ^ 2) * (E.supportSize o - k)) :=
    Finset.sum_le_sum fun o _ ↦
      mul_le_mul_of_nonneg_left (hphi_tan (E.supportSize_nonneg o)) (E.baseProb_nonneg o)
  have hrhs_sum : ∑ o : Fin m, E.baseProb o *
        (((e ^ 2 - 1) * k + (d : ℝ)) / u k +
          (e * (e - 1) * (d : ℝ) / u k ^ 2) * (E.supportSize o - k)) =
      Sp * (((e ^ 2 - 1) * k + (d : ℝ)) / u k) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [show ∑ o : Fin m, E.baseProb o * ((e * (e - 1) * (d : ℝ) / u k ^ 2) *
          (E.supportSize o - k)) =
        (e * (e - 1) * (d : ℝ) / u k ^ 2) *
          ∑ o : Fin m, E.baseProb o * (E.supportSize o - k) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ ↦ by ring]
    rw [hsum_diff, mul_zero, add_zero]
  have hmul := mul_le_mul_of_nonneg_left (hle_sum.trans_eq hrhs_sum) hd_pos.le
  simpa only [e, u, mul_assoc] using hmul

/-- Constant-support optimality (`thm:constant_support_optimality`, `usenix.tex:560-571`):
among all extremal mechanisms with injective `P.mulVec` and fixed base probability sum $S_p \in
(0, 1)$ (equivalently fixed self-support probability $p^* = \frac{e^\varepsilon}{e^\varepsilon -
1}(1 - S_p)$ and average support size $k = \frac{d(1 - S_p)}{(e^\varepsilon - 1) S_p} \in
(0, d)$), `worstFreqL2Loss (URP(P, Q*)) ≥ oscFreqL2Loss d n ε k`. -/
theorem constant_support_optimality {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ} (hd : 2 ≤ d)
    (hn : 1 ≤ n) (hε : 0 < ε) (E : ExtremalMechanism P ε)
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (hInj : Function.Injective P.mulVec)
    (hSp_pos : 0 < ∑ o : Fin m, E.baseProb o) (hSp_lt : ∑ o : Fin m, E.baseProb o < 1) :
    let Sp := ∑ o : Fin m, E.baseProb o
    let k := ((d : ℝ) * (1 - Sp)) / ((Real.exp ε - 1) * Sp)
    let hMU := urpPerturb_isDiscreteMarkovKernel (P := P) hP
    oscFreqL2Loss d n ε k ≤
      worstFreqL2Loss (n := n) hMU (linearEstimator (urpRecon (optReconMatrix P))) := by
  intro Sp k hMU
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hk_avg : (∑ o : Fin m, E.baseProb o * E.supportSize o) / Sp = k := by
    have hsum_col : ∀ x : Fin d, ∑ o : Fin m, E.supportMat o x * E.baseProb o =
        (1 - Sp) / (Real.exp ε - 1) := fun x ↦ E.sum_support_mul_baseProb hP hε.ne' x
    have hdouble : ∑ o : Fin m, E.baseProb o * E.supportSize o =
        (d : ℝ) * ((1 - Sp) / (Real.exp ε - 1)) := by
      calc ∑ o : Fin m, E.baseProb o * E.supportSize o
          = ∑ o : Fin m, ∑ x : Fin d, E.supportMat o x * E.baseProb o := by
            refine Finset.sum_congr rfl fun o _ ↦ ?_
            rw [E.supportSize_def, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
        _ = ∑ x : Fin d, ∑ o : Fin m, E.supportMat o x * E.baseProb o := Finset.sum_comm
        _ = (d : ℝ) * ((1 - Sp) / (Real.exp ε - 1)) := by
            simp_rw [hsum_col, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hdouble]; dsimp only [k]; field_simp [hSp_pos.ne', hexp_pos.ne']
  have hk_pos : 0 < k := div_pos (mul_pos hd_pos (sub_pos.mpr hSp_lt)) (mul_pos hexp_pos hSp_pos)
  have hSp_eq : Sp = (d : ℝ) / (k * (Real.exp ε - 1) + (d : ℝ)) := by
    have hk_eq : k * ((Real.exp ε - 1) * Sp) = (d : ℝ) * (1 - Sp) := by
      dsimp only [k]; exact div_mul_cancel₀ _ (mul_pos hexp_pos hSp_pos).ne'
    have hk_den : k * (Real.exp ε - 1) + (d : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hk_den]
    apply mul_right_cancel₀ hSp_pos.ne'
    calc (Sp * (k * (Real.exp ε - 1) + (d : ℝ))) * Sp
        = Sp * (k * ((Real.exp ε - 1) * Sp) + (d : ℝ) * Sp) := by ring
      _ = Sp * ((d : ℝ) * (1 - Sp) + (d : ℝ) * Sp) := by rw [hk_eq]
      _ = (d : ℝ) * Sp := by ring
  have hk_lt : k < (d : ℝ) := by
    have hsum_k : ∑ o : Fin m, E.baseProb o * E.supportSize o ≤ Sp * (d : ℝ) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun o _ ↦
        mul_le_mul_of_nonneg_left (E.supportSize_le_card o) (E.baseProb_nonneg o)
    have hk_le : k ≤ (d : ℝ) := by
      rw [← hk_avg]; exact (div_le_iff₀ hSp_pos).mpr (by linarith)
    rcases hk_le.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hsum_strict : ∑ o : Fin m, E.baseProb o * E.supportSize o = Sp * (d : ℝ) := by
        have hthis := (div_eq_iff hSp_pos.ne').mp hk_avg
        rw [heq] at hthis
        linarith
      have h_all : ∀ o : Fin m, E.baseProb o = 0 ∨ E.supportSize o = (d : ℝ) := fun o ↦ by
        have hle : E.baseProb o * E.supportSize o ≤ E.baseProb o * (d : ℝ) :=
          mul_le_mul_of_nonneg_left (E.supportSize_le_card o) (E.baseProb_nonneg o)
        have heq_o : E.baseProb o * E.supportSize o = E.baseProb o * (d : ℝ) := by
          by_contra hne
          have hlt_o : E.baseProb o * E.supportSize o < E.baseProb o * (d : ℝ) :=
            lt_of_le_of_ne hle hne
          have hsum_lt := Finset.sum_lt_sum (fun o' _ ↦ mul_le_mul_of_nonneg_left
            (E.supportSize_le_card o') (E.baseProb_nonneg o')) ⟨o, Finset.mem_univ o, hlt_o⟩
          rw [← Finset.sum_mul] at hsum_lt
          exact hsum_lt.ne hsum_strict
        by_cases hp0 : E.baseProb o = 0
        · exact Or.inl hp0
        · exact Or.inr (mul_left_cancel₀ hp0 heq_o)
      have hS_row : ∀ o x, E.baseProb o ≠ 0 → E.supportMat o x = 1 := fun o x hp0 ↦ by
        have hsd := (h_all o).resolve_left hp0
        by_contra hne
        have h0 : E.supportMat o x = 0 := (E.supportMat_binary o x).resolve_right hne
        have hle_row : ∑ y : Fin d, E.supportMat o y ≤ (d : ℝ) - 1 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), h0, zero_add]
          have hle1 : ∑ y ∈ Finset.univ.erase x, E.supportMat o y ≤
              ∑ _y ∈ Finset.univ.erase x, (1 : ℝ) := Finset.sum_le_sum fun y _ ↦ by
            rcases E.supportMat_binary o y with h0' | h1' <;> linarith
          simpa [Finset.card_erase_of_mem (Finset.mem_univ x), Nat.cast_sub
            (show 1 ≤ d by omega)] using hle1
        rw [E.supportSize_def] at hsd; linarith
      let x₀ : Fin d := ⟨0, by omega⟩; let x₁ : Fin d := ⟨1, by omega⟩
      have hx01 : x₀ ≠ x₁ := by simp [x₀, x₁, Fin.ext_iff]
      let v : Fin d → ℝ := fun x ↦ if x = x₀ then 1 else if x = x₁ then -1 else 0
      have hv_ne : v ≠ 0 := fun h0 ↦ by simpa [v] using congr_fun h0 x₀
      have hv_sum : ∑ x : Fin d, v x = 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀),
          ← Finset.add_sum_erase (Finset.univ.erase x₀) _
            (Finset.mem_erase.mpr ⟨hx01.symm, Finset.mem_univ x₁⟩)]
        have h0 : v x₀ = 1 := by simp [v]
        have h1 : v x₁ = -1 := by simp [v, hx01.symm]
        have hr : ∑ x ∈ (Finset.univ.erase x₀).erase x₁, v x = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
            simp [v, hx.1, hx.2]
        rw [h0, h1, hr]; ring
      have hv0 : P *ᵥ v = 0 := by
        ext o; rw [Matrix.mulVec_apply_eq_sum]; simp only [Pi.zero_apply]
        by_cases hp0 : E.baseProb o = 0
        · simp [E.entry_eq o, hp0]
        · have hconst : ∀ x, P o x = Real.exp ε * E.baseProb o := fun x ↦ by
            rw [E.entry_eq o x, hS_row o x hp0]; ring
          simp_rw [hconst, ← Finset.mul_sum, hv_sum, mul_zero]
      exact absurd (hInj (hv0.trans (Matrix.mulVec_zero P).symm)) hv_ne
  let A := fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))
  have hP_inj' : Function.Injective (perturbMatrix (kernelOfMatrix P)).mulVec := by
    simpa [perturbMatrix_kernelOfMatrix] using hInj
  have hA_pd : A.PosDef := by
    have hm := fisherUnconstrained_posDef hP hP_inj'
      (θ := fun _ : Fin d ↦ 1 / (d : ℝ)) fun _ ↦ by positivity
    rwa [perturbMatrix_kernelOfMatrix] at hm
  have hA1 : A *ᵥ allOnesVec d = (d : ℝ) • allOnesVec d := by
    have hmul := fisherUnconstrained_mulVec_theta hP (θ := fun _ : Fin d ↦ 1 / (d : ℝ))
      fun _ ↦ by positivity
    rw [perturbMatrix_kernelOfMatrix] at hmul
    have hmul1 : A *ᵥ ((1 / (d : ℝ)) • allOnesVec d) = allOnesVec d := by
      have hvec : ((1 / (d : ℝ)) • allOnesVec d) = (fun _ : Fin d ↦ 1 / (d : ℝ)) :=
        funext fun _ ↦ by rw [Pi.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one]
      rw [hvec]; exact hmul
    rw [Matrix.mulVec_smul] at hmul1
    have hmul' := congrArg ((d : ℝ) • ·) hmul1
    rwa [smul_smul, mul_one_div_cancel hd_pos.ne', one_smul] at hmul'
  obtain ⟨htr_pos, htr_inv⟩ := trace_inv_ge_of_posDef_mulVec_allOnes hd hA_pd hA1
  have htr_le := trace_fisherUnconstrained_extremal_le_constSupport E (by omega) hε hSp_pos
  dsimp only at htr_le
  rw [hk_avg] at htr_le
  have hV_ub : Matrix.trace A - (d : ℝ) ≤
      (d : ℝ) * Sp * (((Real.exp ε ^ 2 - 1) * k + (d : ℝ)) / ((Real.exp ε - 1) * k + (d : ℝ))) -
        (d : ℝ) := sub_le_sub_right htr_le (d : ℝ)
  have hden_pos : 0 < (Real.exp ε - 1) * k + (d : ℝ) := by positivity
  have hV_rhs_eq : (d : ℝ) * Sp * (((Real.exp ε ^ 2 - 1) * k + (d : ℝ)) /
        ((Real.exp ε - 1) * k + (d : ℝ))) - (d : ℝ) =
      ((d : ℝ) * k * ((d : ℝ) - k) * (Real.exp ε - 1) ^ 2) /
        ((k * (Real.exp ε - 1) + (d : ℝ)) ^ 2) := by
    rw [hSp_eq]; field_simp [hden_pos.ne']; ring
  have hV_rhs_pos : 0 < ((d : ℝ) * k * ((d : ℝ) - k) * (Real.exp ε - 1) ^ 2) /
      ((k * (Real.exp ε - 1) + (d : ℝ)) ^ 2) := div_pos
    (mul_pos (mul_pos (mul_pos hd_pos hk_pos) (sub_pos.mpr hk_lt)) (sq_pos_of_pos hexp_pos))
    (sq_pos_of_pos (by positivity))
  have hdiv_ge : ((d : ℝ) - 1) ^ 2 / (((d : ℝ) * k * ((d : ℝ) - k) * (Real.exp ε - 1) ^ 2) /
        ((k * (Real.exp ε - 1) + (d : ℝ)) ^ 2)) ≤
      ((d : ℝ) - 1) ^ 2 / (Matrix.trace A - (d : ℝ)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) htr_pos (hV_ub.trans_eq hV_rhs_eq)
  have hosc_eq : (1 / (d : ℝ) + ((d : ℝ) - 1) ^ 2 /
        (((d : ℝ) * k * ((d : ℝ) - k) * (Real.exp ε - 1) ^ 2) /
          ((k * (Real.exp ε - 1) + (d : ℝ)) ^ 2)) - 1) / (n : ℝ) = oscFreqL2Loss d n ε k := by
    rw [oscFreqL2Loss_def, oscVarConst_def, oscVarSlope_def]
    field_simp [hd_pos.ne', hn_pos.ne', hk_pos.ne', (sub_pos.mpr hk_lt).ne', hexp_pos.ne',
      hden_pos.ne']; ring
  have hloss := urp_optRecon_worstFreqL2Loss hd hn hP hP_inj'
  simp only [perturbMatrix_kernelOfMatrix] at hloss
  rw [hloss, ← hosc_eq]
  exact div_le_div_of_nonneg_right (by linarith) hn_pos.le

/-- Universal upper bound on the extremal Fisher trace: for any extremal Markov matrix $P$
with $d \ge 1$ and $\varepsilon > 0$,
$\mathrm{Tr}(P^T \overline{P}^{-1} P) \le \frac{d (e^\varepsilon + 1)^2}{4 e^\varepsilon}$. -/
theorem trace_fisherUnconstrained_extremal_le {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ}
    (E : ExtremalMechanism P ε) (hP : IsDiscreteMarkovKernel (kernelOfMatrix P))
    (hd : 1 ≤ d) (hε : 0 < ε) :
    Matrix.trace (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))) ≤
      (d : ℝ) * (Real.exp ε + 1) ^ 2 / (4 * Real.exp ε) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  let e := Real.exp ε
  have he_pos : 0 < e := Real.exp_pos ε
  have hrew : Matrix.trace (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))) =
      (d : ℝ) ^ 2 * ∑ o : Fin m, avgRowVec P o *
        (((e ^ 2 - 1) * E.supportSize o + (d : ℝ)) /
          ((e - 1) * E.supportSize o + (d : ℝ)) ^ 2) := by
    rw [trace_fisherUnconstrained_extremal_eq E hd hε, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    have havg : avgRowVec P o =
        E.baseProb o * ((e - 1) * E.supportSize o + (d : ℝ)) / (d : ℝ) := by
      dsimp only [e]
      rw [avgRowVec_apply, E.supportSize_def]
      simp_rw [E.entry_eq o, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    have hden_pos : 0 < (e - 1) * E.supportSize o + (d : ℝ) := by
      have := E.supportSize_nonneg o; dsimp only [e]; positivity
    rw [havg]; dsimp only [e]; field_simp [hd_pos.ne', hden_pos.ne']
  have hpt : ∀ o : Fin m,
      ((e ^ 2 - 1) * E.supportSize o + (d : ℝ)) / ((e - 1) * E.supportSize o + (d : ℝ)) ^ 2 ≤
        (e + 1) ^ 2 / (4 * e * (d : ℝ)) := fun o ↦ by
    let u := (e - 1) * E.supportSize o + (d : ℝ)
    have hu_pos : 0 < u := by have := E.supportSize_nonneg o; dsimp only [u, e]; positivity
    have hden1 : 0 < 4 * e * (d : ℝ) := by dsimp only [e]; positivity
    have hden2 : 0 < 4 * e * (d : ℝ) * u ^ 2 := by dsimp only [e]; positivity
    have hid : (e + 1) ^ 2 / (4 * e * (d : ℝ)) - ((e ^ 2 - 1) * E.supportSize o + (d : ℝ)) / u ^ 2 =
        ((e + 1) * u - 2 * e * (d : ℝ)) ^ 2 / (4 * e * (d : ℝ) * u ^ 2) := by
      rw [div_sub_div _ _ hden1.ne' (sq_pos_of_pos hu_pos).ne',
        div_eq_div_iff (mul_pos hden1 (sq_pos_of_pos hu_pos)).ne' hden2.ne']
      dsimp only [u]; ring
    have hnn : 0 ≤ ((e + 1) * u - 2 * e * (d : ℝ)) ^ 2 / (4 * e * (d : ℝ) * u ^ 2) := by
      dsimp only [e]; positivity
    linarith
  have havg_nn : ∀ o : Fin m, 0 ≤ avgRowVec P o := fun o ↦ by
    rw [avgRowVec_apply]
    exact div_nonneg (Finset.sum_nonneg fun x _ ↦ by simpa using hP.nonneg x o) hd_pos.le
  have havg_sum := sum_avgRowVec_eq_one hP hd
  calc Matrix.trace (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)))
      = (d : ℝ) ^ 2 * ∑ o : Fin m, avgRowVec P o *
          (((e ^ 2 - 1) * E.supportSize o + (d : ℝ)) /
            ((e - 1) * E.supportSize o + (d : ℝ)) ^ 2) := hrew
    _ ≤ (d : ℝ) ^ 2 * ∑ o : Fin m, avgRowVec P o * ((e + 1) ^ 2 / (4 * e * (d : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ ↦
          mul_le_mul_of_nonneg_left (hpt o) (havg_nn o)) (sq_nonneg _)
    _ = (d : ℝ) * (e + 1) ^ 2 / (4 * e) := by
        rw [← Finset.sum_mul, havg_sum, one_mul]; field_simp [he_pos.ne', hd_pos.ne']

/-- High-privacy upper bound on the extremal Fisher trace (`cor:l1_l2_k=1`): when $d \ge 2$,
$\varepsilon > 0$, and $d \le e^\varepsilon + 1$, every extremal Markov matrix satisfies
$\mathrm{Tr}(P^T \overline{P}^{-1} P) \le
\frac{d^2 (e^{2\varepsilon} + d - 1)}{(e^\varepsilon + d - 1)^2}$. -/
theorem trace_fisherUnconstrained_extremal_le_kOne {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ}
    (E : ExtremalMechanism P ε) (hP : IsDiscreteMarkovKernel (kernelOfMatrix P))
    (hd : 2 ≤ d) (hε : 0 < ε) (hd_le : (d : ℝ) ≤ Real.exp ε + 1) :
    Matrix.trace (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))) ≤
      (d : ℝ) ^ 2 * (Real.exp ε ^ 2 + (d : ℝ) - 1) / (Real.exp ε + (d : ℝ) - 1) ^ 2 := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by positivity
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  let e := Real.exp ε
  have he1_pos : 0 < e - 1 := sub_pos.mpr hexp_gt
  have hu1_pos : 0 < e + (d : ℝ) - 1 := by dsimp only [e]; linarith
  have hrew : Matrix.trace (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))) =
      (d : ℝ) ^ 2 * ∑ o : Fin m, avgRowVec P o *
        (((e ^ 2 - 1) * E.supportSize o + (d : ℝ)) /
          ((e - 1) * E.supportSize o + (d : ℝ)) ^ 2) := by
    rw [trace_fisherUnconstrained_extremal_eq E (by omega) hε, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    have havg : avgRowVec P o =
        E.baseProb o * ((e - 1) * E.supportSize o + (d : ℝ)) / (d : ℝ) := by
      dsimp only [e]
      rw [avgRowVec_apply, E.supportSize_def]
      simp_rw [E.entry_eq o, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    have hden_pos : 0 < (e - 1) * E.supportSize o + (d : ℝ) := by
      have := E.supportSize_nonneg o; dsimp only [e]; positivity
    rw [havg]; dsimp only [e]; field_simp [hd_pos.ne', hden_pos.ne']
  have hpt : ∀ o : Fin m,
      ((e ^ 2 - 1) * E.supportSize o + (d : ℝ)) / ((e - 1) * E.supportSize o + (d : ℝ)) ^ 2 ≤
        (e ^ 2 + (d : ℝ) - 1) / (e + (d : ℝ) - 1) ^ 2 := fun o ↦ by
    obtain ⟨k, _, hk⟩ := E.supportSize_eq_natCast o
    rw [hk]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [Nat.cast_zero, mul_zero, zero_add]
      rw [div_le_div_iff₀ (sq_pos_of_pos hd_pos) (sq_pos_of_pos hu1_pos)]
      have hid : (d : ℝ) ^ 2 * (e ^ 2 + (d : ℝ) - 1) - (d : ℝ) * (e + (d : ℝ) - 1) ^ 2 =
          (d : ℝ) * ((d : ℝ) - 1) * (e - 1) ^ 2 := by ring
      have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
      have hnn : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) * (e - 1) ^ 2 := by
        dsimp only [e]; positivity
      linarith
    · have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      let u1 := e + (d : ℝ) - 1
      let u := (e - 1) * (k : ℝ) + (d : ℝ)
      have hu_ge : u1 ≤ u := by dsimp only [u1, u]; nlinarith
      have hu_pos : 0 < u := lt_of_lt_of_le hu1_pos hu_ge
      have hid : (e ^ 2 + (d : ℝ) - 1) / u1 ^ 2 - ((e ^ 2 - 1) * (k : ℝ) + (d : ℝ)) / u ^ 2 =
          ((u - u1) * ((e + 1) * u1 * u - e * (d : ℝ) * (u1 + u))) / (u1 ^ 2 * u ^ 2) := by
        dsimp only [u1, u]; field_simp [hu1_pos.ne', hu_pos.ne']; ring
      have hmid1 : 2 * e * (d : ℝ) ≤ (e + 1) * u1 := by
        have h : (e + 1) * u1 - 2 * e * (d : ℝ) = (e - 1) * (e + 1 - (d : ℝ)) := by
          dsimp only [u1]; ring
        nlinarith
      have hmid2 : 2 * e * (d : ℝ) ≤ (e + 1) * u :=
        hmid1.trans (mul_le_mul_of_nonneg_left hu_ge (by dsimp only [e]; positivity))
      have hnum : 0 ≤ (e + 1) * u1 * u - e * (d : ℝ) * (u1 + u) := by
        have h2 : 2 * ((e + 1) * u1 * u - e * (d : ℝ) * (u1 + u)) =
            u * ((e + 1) * u1 - 2 * e * (d : ℝ)) + u1 * ((e + 1) * u - 2 * e * (d : ℝ)) := by
          ring
        nlinarith [mul_nonneg hu_pos.le (sub_nonneg.mpr hmid1),
          mul_nonneg hu1_pos.le (sub_nonneg.mpr hmid2)]
      have hdiv_nn : 0 ≤ ((u - u1) * ((e + 1) * u1 * u - e * (d : ℝ) * (u1 + u))) /
          (u1 ^ 2 * u ^ 2) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hu_ge) hnum)
          (mul_nonneg (sq_nonneg u1) (sq_nonneg u))
      linarith
  have havg_nn : ∀ o : Fin m, 0 ≤ avgRowVec P o := fun o ↦ by
    rw [avgRowVec_apply]
    exact div_nonneg (Finset.sum_nonneg fun x _ ↦ by simpa using hP.nonneg x o) hd_pos.le
  have havg_sum := sum_avgRowVec_eq_one hP (by omega)
  calc Matrix.trace (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)))
      = (d : ℝ) ^ 2 * ∑ o : Fin m, avgRowVec P o *
          (((e ^ 2 - 1) * E.supportSize o + (d : ℝ)) /
            ((e - 1) * E.supportSize o + (d : ℝ)) ^ 2) := hrew
    _ ≤ (d : ℝ) ^ 2 * ∑ o : Fin m, avgRowVec P o *
          ((e ^ 2 + (d : ℝ) - 1) / (e + (d : ℝ) - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ ↦
          mul_le_mul_of_nonneg_left (hpt o) (havg_nn o)) (sq_nonneg _)
    _ = (d : ℝ) ^ 2 * (e ^ 2 + (d : ℝ) - 1) / (e + (d : ℝ) - 1) ^ 2 := by
        rw [← Finset.sum_mul, havg_sum, one_mul]; ring

/-- Exact reconstruction equivalence (`thm:optimized_urp_reconstruction`, `usenix.tex:573-578`,
`1059-1112`): for any `OSCMechanism P ε k pStar qStar` with $d \ge 2$, $\varepsilon > 0$,
$1 \le k < d$, and positive base probabilities `∀ o, 0 < baseProb o`, `optReconMatrix P` equals
`symReconMatrix S pStar qStar` and `urpRecon (optReconMatrix P)` equals `symReconMatrix S_U pStar
qStar`. -/
theorem osc_optReconMatrix_eq_symReconMatrix {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ} {k : ℕ}
    {pStar qStar : ℝ} (osc : OSCMechanism P ε k pStar qStar) (hd : 2 ≤ d) (hε : 0 < ε)
    (_ : 1 ≤ k) (hkd : k < d) (hP : IsDiscreteMarkovKernel (kernelOfMatrix P))
    (hp_pos : ∀ o : Fin m, 0 < osc.toExtremal.baseProb o) :
    Function.Injective P.mulVec ∧
      optReconMatrix P = symReconMatrix osc.toSymmetric.supportMat pStar qStar ∧
      urpRecon (optReconMatrix P) =
        symReconMatrix (urpSupportMat osc.toSymmetric.supportMat) pStar qStar := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_lt : (k : ℝ) < (d : ℝ) := by exact_mod_cast hkd
  obtain ⟨hp_eq, hq_eq⟩ := osc.pStar_eq_and_qStar_eq hd hε hP
  have hpq : pStar ≠ qStar := by
    rw [hp_eq, hq_eq]; exact oscSelfProb_ne_oscCrossProb hd hε hk_pos hk_lt
  have hQ_sym := osc.toSymmetric.isUnbiasedRecon_symReconMatrix hP hpq
  have hInj : Function.Injective P.mulVec := by
    intro v₁ v₂ hv
    have hmul := congrArg (symReconMatrix osc.toSymmetric.supportMat pStar qStar *ᵥ ·) hv
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, isUnbiasedRecon_iff.mp hQ_sym,
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul
  let C : ℝ := (Real.exp ε - 1) * (k : ℝ) + (d : ℝ)
  have hC_pos : 0 < C := by
    have := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε); dsimp only [C]; positivity
  have havg_o : ∀ o : Fin m, avgRowVec P o = osc.toExtremal.baseProb o * C / (d : ℝ) := fun o ↦ by
    rw [avgRowVec_apply]
    simp_rw [osc.toExtremal.entry_eq o, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      ← osc.toExtremal.supportSize_def o, osc.const_support o]
    dsimp only [C]
  have hPT_inv : ∀ x o, (Pᵀ * invDiag (avgRowVec P)) x o =
      ((d : ℝ) / C) * ((Real.exp ε - 1) * osc.toSymmetric.supportMat o x + 1) := fun x o ↦ by
    rw [Matrix.mul_apply]
    simp only [invDiag_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.transpose_apply]
    rw [osc.toExtremal.entry_eq o x, havg_o o, osc.supportMat_eq]
    field_simp [(hp_pos o).ne', hC_pos.ne', hd_pos.ne']
  have hk_dq : (k : ℝ) - (d : ℝ) * qStar = pStar - qStar := by
    have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
    have hden_pos : 0 < (k : ℝ) * (Real.exp ε - 1) + (d : ℝ) := by positivity
    rw [hp_eq, hq_eq, oscSelfProb_def, oscCrossProb_def]
    field_simp [show (d : ℝ) - 1 ≠ 0 by linarith, hden_pos.ne']; ring
  let V := fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))
  let Q_sym := symReconMatrix osc.toSymmetric.supportMat pStar qStar
  have hVQ : V * Q_sym = Pᵀ * invDiag (avgRowVec P) := by
    have hV_eq : V = ((d : ℝ) / C) • ((Real.exp ε - 1) • (osc.toSymmetric.supportMatᵀ * P) +
        allOnesMat d m * P) := by
      ext x y
      rw [show V = Pᵀ * invDiag (avgRowVec P) * P from fisherUnconstrained_uniform_eq P,
        Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.mul_apply, smul_eq_mul, smul_eq_mul]
      calc ∑ o : Fin m, (Pᵀ * invDiag (avgRowVec P)) x o * P o y
          = ∑ o : Fin m, (d : ℝ) / C * ((Real.exp ε - 1) *
              (osc.toSymmetric.supportMatᵀ x o * P o y) + allOnesMat d m x o * P o y) := by
            refine Finset.sum_congr rfl fun o _ ↦ ?_
            rw [hPT_inv x o, Matrix.transpose_apply, allOnesMat_apply, one_mul]; ring
        _ = (d : ℝ) / C * ((Real.exp ε - 1) *
              ∑ o : Fin m, osc.toSymmetric.supportMatᵀ x o * P o y +
              ∑ o : Fin m, allOnesMat d m x o * P o y) := by
            rw [Finset.mul_sum]
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hJP : allOnesMat d m * P = allOnesMat d d := by
      ext x y; rw [Matrix.mul_apply]
      simpa [allOnesMat_apply] using sum_perturbMatrix_col hP y
    rw [hV_eq, osc.toSymmetric.support_prod_eq, hJP]
    ext x o
    rw [Matrix.mul_apply]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, allOnesMat_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Q_sym, symReconMatrix_apply]
    have hsum_row : ∑ y : Fin d, (osc.toSymmetric.supportMat o y - qStar) / (pStar - qStar) =
        ((k : ℝ) - (d : ℝ) * qStar) / (pStar - qStar) := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, osc.supportMat_eq, ← osc.toExtremal.supportSize_def o, osc.const_support o]
    have hsum_1 : ∑ y : Fin d, (((Real.exp ε - 1) * (if x = y then pStar - qStar else 0) +
          ((Real.exp ε - 1) * qStar + 1)) *
        ((osc.toSymmetric.supportMat o y - qStar) / (pStar - qStar))) =
        (Real.exp ε - 1) * (osc.toSymmetric.supportMat o x - qStar) +
          ((Real.exp ε - 1) * qStar + 1) * (((k : ℝ) - (d : ℝ) * qStar) / (pStar - qStar)) := by
      simp only [add_mul, Finset.sum_add_distrib, mul_ite, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp_rw [← Finset.mul_sum, hsum_row]
      have hcancel : (Real.exp ε - 1) * (pStar - qStar) *
          ((osc.toSymmetric.supportMat o x - qStar) / (pStar - qStar)) =
          (Real.exp ε - 1) * (osc.toSymmetric.supportMat o x - qStar) := by
        field_simp [sub_ne_zero.mpr hpq]
      rw [hcancel]
    have hcalc : ∑ y : Fin d,
        ((d : ℝ) / C * ((Real.exp ε - 1) * ((if x = y then pStar - qStar else 0) + qStar) + 1)) *
          ((osc.toSymmetric.supportMat o y - qStar) / (pStar - qStar)) =
        ((d : ℝ) / C) * ((Real.exp ε - 1) * osc.toSymmetric.supportMat o x + 1) := by
      have hfac : ∀ y : Fin d, ((d : ℝ) / C *
            ((Real.exp ε - 1) * ((if x = y then pStar - qStar else 0) + qStar) + 1)) *
              ((osc.toSymmetric.supportMat o y - qStar) / (pStar - qStar)) =
          ((d : ℝ) / C) * (((Real.exp ε - 1) * (if x = y then pStar - qStar else 0) +
            ((Real.exp ε - 1) * qStar + 1)) *
              ((osc.toSymmetric.supportMat o y - qStar) / (pStar - qStar))) := fun y ↦ by ring
      simp_rw [hfac, ← Finset.mul_sum, hsum_1, hk_dq, div_self (sub_ne_zero.mpr hpq)]
      congr 1; ring
    rw [hcalc, hPT_inv x o]
  have hInj' : Function.Injective (perturbMatrix (kernelOfMatrix P)).mulVec := by
    simpa [perturbMatrix_kernelOfMatrix] using hInj
  have hV_unit : IsUnit V := by
    simpa [V, perturbMatrix_kernelOfMatrix] using
      fisherUnconstrained_isUnit hP hInj' (fun _ : Fin d ↦ by positivity : ∀ _, (0 : ℝ) < 1 / d)
  let _ := hV_unit.invertible
  have hQ_eq : optReconMatrix P = Q_sym := by
    rw [optReconMatrix_def, Matrix.mul_assoc, ← hVQ, ← Matrix.mul_assoc,
      Matrix.inv_mul_of_invertible, Matrix.one_mul]
  refine ⟨hInj, hQ_eq, ?_⟩
  rw [hQ_eq]; ext x k'
  simp [Q_sym, urpRecon_apply, symReconMatrix_apply, urpSupportMat_apply]

/-- Equality of worst-case frequency and distribution $\mathcal{L}_2$ risks for any `OSCMechanism`
with $\mathrm{URP}(P, Q^*)$ and `oscFreqL2Loss` (`thm:constant_support_optimality` attainability).
-/
theorem osc_worstFreqL2Loss_eq_urp_optRecon {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ} {k : ℕ}
    {pStar qStar : ℝ} (osc : OSCMechanism P ε k pStar qStar) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hε : 0 < ε) (hk1 : 1 ≤ k) (hkd : k < d) (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) :
    let Q := symReconMatrix osc.toSymmetric.supportMat pStar qStar
    let hMU := urpPerturb_isDiscreteMarkovKernel (P := P) hP
    Function.Injective P.mulVec ∧
      worstFreqL2Loss (n := n) hMU (linearEstimator (urpRecon (optReconMatrix P))) =
        oscFreqL2Loss d n ε k ∧
      worstFreqL2Loss (n := n) hP (linearEstimator Q) = oscFreqL2Loss d n ε k ∧
      worstDistL2Loss (n := n) hMU (linearEstimator (urpRecon (optReconMatrix P))) =
        oscFreqL2Loss d n ε k + (1 - 1 / (d : ℝ)) / (n : ℝ) ∧
      worstDistL2Loss (n := n) hP (linearEstimator Q) =
        oscFreqL2Loss d n ε k + (1 - 1 / (d : ℝ)) / (n : ℝ) := by
  intro Q hMU
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_lt : (k : ℝ) < (d : ℝ) := by exact_mod_cast hkd
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  obtain ⟨hp_eq, hq_eq⟩ := osc.pStar_eq_and_qStar_eq hd hε hP
  have hpq : pStar ≠ qStar := by
    rw [hp_eq, hq_eq]; exact oscSelfProb_ne_oscCrossProb hd hε hk_pos hk_lt
  have hQ_unb := osc.toSymmetric.isUnbiasedRecon_symReconMatrix hP hpq
  have hInj : Function.Injective P.mulVec := by
    intro v₁ v₂ hv
    have hmul := congrArg (Q *ᵥ ·) hv
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, isUnbiasedRecon_iff.mp hQ_unb,
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul
  have hInj' : Function.Injective (perturbMatrix (kernelOfMatrix P)).mulVec := by
    simpa [perturbMatrix_kernelOfMatrix] using hInj
  have hQ_unb' : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix P)) Q := by
    simpa [perturbMatrix_kernelOfMatrix] using hQ_unb
  have hQ_opt_unb : IsUnbiasedRecon P (optReconMatrix P) := by
    simpa [perturbMatrix_kernelOfMatrix] using optReconMatrix_isUnbiasedRecon (by omega) hP hInj'
  have htr_Q : Matrix.trace (Q * avgDiag P * Qᵀ) = (n : ℝ) * oscFreqL2Loss d n ε k + 1 := by
    have h1 := urp_worstFreqL2Loss hd hn hP hQ_unb'
    simp only [perturbMatrix_kernelOfMatrix] at h1
    let hurp_sym : SymmetricMechanism (urpPerturb P) pStar qStar :=
      { supportMat := urpSupportMat osc.toSymmetric.supportMat
        supportMat_binary := fun k' x ↦ by
          simp only [urpSupportMat_apply]
          exact osc.toSymmetric.supportMat_binary _ _
        support_prod_eq := by
          have havg := perm_conj_avg hd (osc.toSymmetric.supportMatᵀ * P)
          have hmat : (urpSupportMat osc.toSymmetric.supportMat)ᵀ * urpPerturb P =
              (1 / (Nat.factorial d : ℝ)) • ∑ σ : Equiv.Perm (Fin d),
                (permColMatrix σ)ᵀ * (osc.toSymmetric.supportMatᵀ * P) * permColMatrix σ := by
            ext x y
            rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
            simp_rw [Matrix.transpose_apply, urpSupportMat_apply, urpPerturb_apply,
              transpose_permColMatrix_mul_apply]
            rw [sum_urpCard (fun σ o ↦
                osc.toSymmetric.supportMat o (σ x) *
                  ((1 / (Nat.factorial d : ℝ)) * P o (σ y))),
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [Matrix.mul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun o _ ↦ ?_
            rw [Matrix.transpose_apply]; ring
          rw [hmat, havg, osc.toSymmetric.support_prod_eq]
          have hsum_id : (∑ i : Fin d, ((pStar - qStar) • (1 : Matrix (Fin d) (Fin d) ℝ) +
              qStar • allOnesMat d d) i i) / d = pStar := by
            simp [allOnesMat_apply, Finset.sum_const]
            field_simp [hd_pos.ne']
          have hsum_off : (∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else
              ((pStar - qStar) • (1 : Matrix (Fin d) (Fin d) ℝ) +
                qStar • allOnesMat d d) i j) / (d * (d - 1 : ℕ)) = qStar := by
            have hrow : ∀ i : Fin d, ∑ j : Fin d, (if i = j then (0 : ℝ) else
                ((pStar - qStar) • (1 : Matrix (Fin d) (Fin d) ℝ) +
                  qStar • allOnesMat d d) i j) = ((d : ℝ) - 1) * qStar := fun i ↦ by
              have h1' : ∀ j : Fin d, (if i = j then (0 : ℝ) else
                  ((pStar - qStar) • (1 : Matrix (Fin d) (Fin d) ℝ) +
                    qStar • allOnesMat d d) i j) = if j = i then 0 else qStar := fun j ↦ by
                by_cases hij : i = j <;> simp [hij, eq_comm]
              simp_rw [h1', Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
              rw [show (Finset.univ.filter fun j : Fin d ↦ ¬j = i) = Finset.univ.erase i by
                ext j; simp, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
                nsmul_eq_mul, Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
            simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
            field_simp [hd_pos.ne', (show (d : ℝ) - 1 ≠ 0 by linarith)]
          rw [hsum_id, hsum_off] }
    let hosc_u : OSCMechanism (urpPerturb P) ε k pStar qStar :=
      { toExtremal :=
          { baseProb := fun k' ↦
              (1 / (Nat.factorial d : ℝ)) * osc.toExtremal.baseProb (urpAlphabetEquiv d m k').2
            supportMat := urpSupportMat osc.toSymmetric.supportMat
            baseProb_nonneg := fun k' ↦
              mul_nonneg (by positivity) (osc.toExtremal.baseProb_nonneg _)
            supportMat_binary := fun k' x ↦ by
              simp only [urpSupportMat_apply]
              exact osc.toSymmetric.supportMat_binary _ _
            matrix_eq := by
              ext k' x
              rw [Matrix.diagonal_mul]
              simp only [urpPerturb_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
                urpSupportMat_apply, allOnesMat_apply, osc.supportMat_eq,
                osc.toExtremal.entry_eq (urpAlphabetEquiv d m k').2
                  ((urpAlphabetEquiv d m k').1 x)]
              ring }
        toSymmetric := hurp_sym
        supportMat_eq := rfl
        const_support := fun k' ↦ by
          rw [ExtremalMechanism.supportSize_def]
          simp only [urpSupportMat_apply]
          rw [Fintype.sum_equiv (urpAlphabetEquiv d m k').1 _ _ fun _ ↦ rfl,
            osc.supportMat_eq, ← osc.toExtremal.supportSize_def, osc.const_support] }
    have hL_urp := (hosc_u.worstFreqL2Loss_eq hd hn hε hk1 hkd hMU).2
    have hQ_urp_eq : symReconMatrix hosc_u.toSymmetric.supportMat pStar qStar = urpRecon Q := by
      ext x k'; simp [hosc_u, hurp_sym, symReconMatrix_apply, urpRecon_apply, Q]
    rw [hQ_urp_eq, h1] at hL_urp
    have hmul_n := congrArg (fun z ↦ (n : ℝ) * z + 1) hL_urp
    field_simp [hn_pos.ne'] at hmul_n; linarith
  have hurp_Q : worstFreqL2Loss (n := n) hMU (linearEstimator (urpRecon Q)) =
      oscFreqL2Loss d n ε k := by
    have h1 := urp_worstFreqL2Loss hd hn hP hQ_unb'
    simp only [perturbMatrix_kernelOfMatrix] at h1
    rw [h1, htr_Q]; field_simp [hn_pos.ne']; ring
  have htr_le := optReconMatrix_minimizes_trace (by omega) hP hInj' hQ_unb'
  simp only [perturbMatrix_kernelOfMatrix] at htr_le
  have htr_ge : Matrix.trace (Q * avgDiag P * Qᵀ) ≤
      Matrix.trace (optReconMatrix P * avgDiag P * (optReconMatrix P)ᵀ) := by
    have hV_id : Matrix.trace (optReconMatrix P * avgDiag P * (optReconMatrix P)ᵀ) =
        Matrix.trace (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)))⁻¹ := by
      have hm := optReconMatrix_mul_avgDiag_mul_transpose (by omega) hP hInj'
      simp only [perturbMatrix_kernelOfMatrix] at hm
      rw [hm]
    obtain ⟨hsp, hp_sum⟩ := osc.sum_support_and_baseProb (by omega) hε hP
    have hA_pd : (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))).PosDef := by
      have hm := fisherUnconstrained_posDef hP hInj'
        (θ := fun _ : Fin d ↦ 1 / (d : ℝ)) fun _ ↦ by positivity
      rwa [perturbMatrix_kernelOfMatrix] at hm
    have hA1 : fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) *ᵥ allOnesVec d =
        (d : ℝ) • allOnesVec d := by
      have hmul := fisherUnconstrained_mulVec_theta hP (θ := fun _ : Fin d ↦ 1 / (d : ℝ))
        fun _ ↦ by positivity
      rw [perturbMatrix_kernelOfMatrix] at hmul
      have hmul1 : fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) *ᵥ
          ((1 / (d : ℝ)) • allOnesVec d) = allOnesVec d := by
        have hvec : ((1 / (d : ℝ)) • allOnesVec d) = (fun _ : Fin d ↦ 1 / (d : ℝ)) :=
          funext fun _ ↦ by rw [Pi.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one]
        rw [hvec]; exact hmul
      rw [Matrix.mulVec_smul] at hmul1
      have hmul' := congrArg ((d : ℝ) • ·) hmul1
      rwa [smul_smul, mul_one_div_cancel hd_pos.ne', one_smul] at hmul'
    obtain ⟨htr_pos, htr_inv⟩ := trace_inv_ge_of_posDef_mulVec_allOnes hd hA_pd hA1
    have hV_tr : Matrix.trace (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))) ≤
        (d : ℝ) * ((d : ℝ) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ))) *
          (((Real.exp ε ^ 2 - 1) * (k : ℝ) + (d : ℝ)) /
            ((Real.exp ε - 1) * (k : ℝ) + (d : ℝ))) := by
      rw [trace_fisherUnconstrained_extremal_eq osc.toExtremal (by omega) hε]
      simp_rw [osc.const_support]
      rw [← Finset.sum_mul, hp_sum]; ring_nf; rfl
    have hden_pos : 0 < (k : ℝ) * (Real.exp ε - 1) + (d : ℝ) := by positivity
    have hV_ub : Matrix.trace (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))) - (d : ℝ) ≤
        ((d : ℝ) * (k : ℝ) * ((d : ℝ) - (k : ℝ)) * (Real.exp ε - 1) ^ 2) /
          ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)) ^ 2 := by
      have hid : (d : ℝ) * ((d : ℝ) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ))) *
            (((Real.exp ε ^ 2 - 1) * (k : ℝ) + (d : ℝ)) /
              ((Real.exp ε - 1) * (k : ℝ) + (d : ℝ))) - (d : ℝ) =
          ((d : ℝ) * (k : ℝ) * ((d : ℝ) - (k : ℝ)) * (Real.exp ε - 1) ^ 2) /
            ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)) ^ 2 := by
        field_simp [hden_pos.ne']; ring
      linarith
    have hdiv_ge := div_le_div_of_nonneg_left (sq_nonneg ((d : ℝ) - 1)) htr_pos hV_ub
    have hQ_tr_val : Matrix.trace (Q * avgDiag P * Qᵀ) =
        1 / (d : ℝ) + ((d : ℝ) - 1) ^ 2 /
          (((d : ℝ) * (k : ℝ) * ((d : ℝ) - (k : ℝ)) * (Real.exp ε - 1) ^ 2) /
            ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)) ^ 2) := by
      rw [htr_Q, oscFreqL2Loss_def, oscVarConst_def, oscVarSlope_def]
      field_simp [hd_pos.ne', hn_pos.ne', hk_pos.ne', (sub_pos.mpr hk_lt).ne', hexp_pos.ne',
        hden_pos.ne']
      ring
    rw [hV_id, hQ_tr_val]; exact htr_inv.trans' (by linarith)
  have htr_eq : Matrix.trace (optReconMatrix P * avgDiag P * (optReconMatrix P)ᵀ) =
      Matrix.trace (Q * avgDiag P * Qᵀ) := le_antisymm htr_le htr_ge
  have hfreq_opt : worstFreqL2Loss (n := n) hMU (linearEstimator (urpRecon (optReconMatrix P))) =
      oscFreqL2Loss d n ε k := by
    have h1 := urp_worstFreqL2Loss hd hn hP
      (by simpa [perturbMatrix_kernelOfMatrix] using hQ_opt_unb)
    simp only [perturbMatrix_kernelOfMatrix] at h1
    rw [h1, htr_eq, htr_Q]; field_simp [hn_pos.ne']; ring
  have hdist_opt : worstDistL2Loss (n := n) hMU (linearEstimator (urpRecon (optReconMatrix P))) =
      oscFreqL2Loss d n ε k + (1 - 1 / (d : ℝ)) / (n : ℝ) := by
    have h1 := urp_worstDistL2Loss hd hn hP
      (by simpa [perturbMatrix_kernelOfMatrix] using hQ_opt_unb)
    simp only [perturbMatrix_kernelOfMatrix] at h1
    rw [h1, htr_eq, htr_Q]; field_simp [hd_pos.ne', hn_pos.ne']; ring
  exact ⟨hInj, hfreq_opt, (osc.worstFreqL2Loss_eq hd hn hε hk1 hkd hP).2, hdist_opt,
    (osc.worstDistL2Loss_eq hd hn hε hk1 hkd hP).2⟩

end ExtremalAndOSCOptimality

end Papers.arxiv_2603_11523

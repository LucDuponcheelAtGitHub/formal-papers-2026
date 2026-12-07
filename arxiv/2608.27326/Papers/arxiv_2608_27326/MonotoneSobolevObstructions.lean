module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaétan Leclerc, Mostafa Sabri, Tuomas
   Sahlsten, "Arbitrarily Fast Quantum Dispersion in Long-Range Crystals", arXiv:2608.27326,
   https://arxiv.org/abs/2608.27326v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2608_27326.CrystalFloquet
public import Papers.arxiv_2608_27326.DispersionObstructions
public import TauCeti.Analysis.Sobolev.Circle.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Circle.Derivative
import TauCeti.Analysis.Sobolev.Circle.Exp
import TauCeti.Analysis.Sobolev.Circle.Lp
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Monotone-Weight and Sobolev (`W^{1,2}`) Obstructions to Fast Dispersion

Formalization of Proposition 1.5, Theorem 3.4, Corollary 3.5, and Lemma 3.6 (Kahane's `W^{1,2}`
obstruction) of Leclerc–Sabri–Sahlsten, *Arbitrarily Fast Quantum Dispersion in Long-Range
Crystals*, under standard Lean axioms.
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace Papers.arxiv_2608_27326

/-! ### 4. Eventually decreasing weights: `C¹` Floquet regularity and obstructions -/

private def abelDirSin (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, Real.sin (2 * Real.pi * (j : ℝ) * θ)

private lemma abelDirSin_eq (n : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    abelDirSin n θ = Real.sin (Real.pi * (n : ℝ) * θ) *
      Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * θ) / Real.sin (Real.pi * θ) := by
  have hsin_pos : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ0) (by nlinarith [Real.pi_pos])
  rw [eq_div_iff hsin_pos.ne']
  have h2 : 2 * Real.sin (Real.pi * θ) * abelDirSin n θ =
      2 * Real.sin (Real.pi * (n : ℝ) * θ) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * θ) := by
    rw [abelDirSin, Finset.mul_sum]
    have hterm (j : ℕ) : 2 * Real.sin (Real.pi * θ) * Real.sin (2 * Real.pi * (j : ℝ) * θ) =
        Real.cos (Real.pi * (2 * (j : ℝ) - 1) * θ) -
          Real.cos (Real.pi * (2 * (j : ℝ) + 1) * θ) := by
      have h := Real.two_mul_sin_mul_sin (Real.pi * θ) (2 * Real.pi * (j : ℝ) * θ)
      rw [show Real.pi * θ - 2 * Real.pi * (j : ℝ) * θ = -(Real.pi * (2 * (j : ℝ) - 1) * θ) by ring,
        show Real.pi * θ + 2 * Real.pi * (j : ℝ) * θ = Real.pi * (2 * (j : ℝ) + 1) * θ by ring,
        Real.cos_neg] at h
      exact h
    simp_rw [hterm]
    have htel : ∑ j ∈ Finset.Icc 1 n, (Real.cos (Real.pi * (2 * (j : ℝ) - 1) * θ) -
        Real.cos (Real.pi * (2 * (j : ℝ) + 1) * θ)) =
        Real.cos (Real.pi * θ) - Real.cos (Real.pi * (2 * (n : ℝ) + 1) * θ) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring_nf
    rw [htel]
    have hprod := Real.two_mul_sin_mul_sin (Real.pi * (n : ℝ) * θ)
      (Real.pi * ((n + 1 : ℕ) : ℝ) * θ)
    rw [show Real.pi * (n : ℝ) * θ - Real.pi * ((n + 1 : ℕ) : ℝ) * θ = -(Real.pi * θ) by
        push_cast; ring,
      show Real.pi * (n : ℝ) * θ + Real.pi * ((n + 1 : ℕ) : ℝ) * θ =
        Real.pi * (2 * (n : ℝ) + 1) * θ by push_cast; ring, Real.cos_neg] at hprod
    linarith
  linarith

private lemma abs_abelDirSin_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (n : ℕ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc δ (1 - δ)) :
    |abelDirSin n θ| ≤ (Real.sin (Real.pi * δ))⁻¹ := by
  have hθ0 : 0 < θ := lt_of_lt_of_le hδ0 hθ.1
  have hθ1 : θ < 1 := lt_of_le_of_lt hθ.2 (by linarith)
  rw [abelDirSin_eq n hθ0 hθ1, abs_div]
  have hsin_pos : 0 < Real.sin (Real.pi * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hδ0) (by nlinarith [Real.pi_pos, hδ1])
  have hsin_ge : Real.sin (Real.pi * δ) ≤ Real.sin (Real.pi * θ) := by
    rcases le_or_gt θ (1 / 2) with hle | hgt
    · exact Real.strictMonoOn_sin.monotoneOn
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos, hδ1]⟩
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos, hle]⟩
        (by nlinarith [Real.pi_pos, hθ.1])
    · rw [← Real.sin_pi_sub (Real.pi * θ)]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos, hδ1]⟩
        ⟨by nlinarith [Real.pi_pos, hθ1], by nlinarith [Real.pi_pos, hgt]⟩
        (by nlinarith [Real.pi_pos, hθ.2])
  rw [abs_of_pos (lt_of_lt_of_le hsin_pos hsin_ge), div_eq_mul_inv]
  calc
    |Real.sin (Real.pi * (n : ℝ) * θ) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * θ)| *
        (Real.sin (Real.pi * θ))⁻¹
        ≤ 1 * (Real.sin (Real.pi * θ))⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_
            (inv_nonneg.mpr (lt_of_lt_of_le hsin_pos hsin_ge).le)
          rw [abs_mul]
          exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul 1)
    _ = (Real.sin (Real.pi * θ))⁻¹ := one_mul _
    _ ≤ (Real.sin (Real.pi * δ))⁻¹ := inv_anti₀ hsin_pos hsin_ge

private def abelS (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, (Real.cos (2 * Real.pi * (j : ℝ) * θ) - (-1 : ℝ) ^ j) / (j : ℝ)

private lemma abelS_hasDerivAt (n : ℕ) (θ : ℝ) :
    HasDerivAt (abelS n) (-2 * Real.pi * abelDirSin n θ) θ := by
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 n) :
      HasDerivAt (fun t : ℝ ↦ (Real.cos (2 * Real.pi * (j : ℝ) * t) - (-1 : ℝ) ^ j) / (j : ℝ))
        (-2 * Real.pi * Real.sin (2 * Real.pi * (j : ℝ) * θ)) θ := by
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hj).1])
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * (j : ℝ) * t) (2 * Real.pi * (j : ℝ)) θ := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id θ).const_mul (2 * Real.pi * (j : ℝ))
    have hdc := (Real.hasDerivAt_cos (2 * Real.pi * (j : ℝ) * θ)).comp θ hlin
    have hdiv := (hdc.sub_const ((-1 : ℝ) ^ j)).div_const (j : ℝ)
    have hval : (-Real.sin (2 * Real.pi * (j : ℝ) * θ) * (2 * Real.pi * (j : ℝ))) / (j : ℝ) =
        -2 * Real.pi * Real.sin (2 * Real.pi * (j : ℝ) * θ) := by field_simp [hj0]
    exact hval ▸ hdiv
  have hsum := HasDerivAt.fun_sum (u := Finset.Icc 1 n) hterm
  have hval : ∑ i ∈ Finset.Icc 1 n, -2 * Real.pi * Real.sin (2 * Real.pi * (i : ℝ) * θ) =
      -2 * Real.pi * abelDirSin n θ := by rw [abelDirSin, Finset.mul_sum]
  exact hval ▸ hsum

private lemma abelS_half (n : ℕ) : abelS n (1 / 2) = 0 := by
  rw [abelS]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [show 2 * Real.pi * (j : ℝ) * (1 / 2) = (j : ℝ) * Real.pi by ring, Real.cos_nat_mul_pi,
    sub_self, zero_div]

private lemma abelS_eq_integral (n : ℕ) (θ : ℝ) :
    abelS n θ = ∫ ν in (1 / 2 : ℝ)..θ, (-2 * Real.pi * abelDirSin n ν) := by
  have hc : Continuous (fun ν ↦ -2 * Real.pi * abelDirSin n ν) := by unfold abelDirSin; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ abelS_hasDerivAt n x)
    (hc.intervalIntegrable _ _), abelS_half n, sub_zero]

private lemma abs_abelS_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (n : ℕ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc δ (1 - δ)) :
    |abelS n θ| ≤ 2 * Real.pi / Real.sin (Real.pi * δ) := by
  rw [abelS_eq_integral n θ]
  have hsin_pos : 0 < Real.sin (Real.pi * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hδ0) (by nlinarith [Real.pi_pos, hδ1])
  have hbd : ∀ ν ∈ Set.uIoc (1 / 2 : ℝ) θ,
      ‖-2 * Real.pi * abelDirSin n ν‖ ≤ 2 * Real.pi / Real.sin (Real.pi * δ) := fun ν hν ↦ by
    have hν_mem := Set.uIcc_subset_Icc ⟨hδ1, by linarith⟩ hθ (Set.uIoc_subset_uIcc hν)
    rw [Real.norm_eq_abs, abs_mul, show |-2 * Real.pi| = 2 * Real.pi by
      rw [abs_of_neg (by linarith [Real.pi_pos])]; ring]
    calc
      2 * Real.pi * |abelDirSin n ν| ≤ 2 * Real.pi * (Real.sin (Real.pi * δ))⁻¹ :=
        mul_le_mul_of_nonneg_left (abs_abelDirSin_le hδ0 hδ1 n hν_mem) (by positivity)
      _ = 2 * Real.pi / Real.sin (Real.pi * δ) := by rw [div_eq_mul_inv]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs] at hint
  have hlen : |θ - 1 / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
  calc
    |∫ ν in (1 / 2 : ℝ)..θ, (-2 * Real.pi * abelDirSin n ν)|
        ≤ 2 * Real.pi / Real.sin (Real.pi * δ) * |θ - 1 / 2| := hint
    _ ≤ 2 * Real.pi / Real.sin (Real.pi * δ) * 1 := mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = 2 * Real.pi / Real.sin (Real.pi * δ) := mul_one _

private lemma abel_summation_cos (W : CrystalWeights) (θ : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, W.w (n : ℤ) * (Real.cos (2 * Real.pi * (n : ℝ) * θ) - (-1 : ℝ) ^ n) =
      (((N + 1 : ℕ) : ℝ) * W.w ((N + 1 : ℕ) : ℤ)) * abelS N θ +
      ∑ n ∈ Finset.Icc 1 N, (((n : ℝ) * W.w (n : ℤ)) -
        ((n + 1 : ℕ) : ℝ) * W.w ((n + 1 : ℕ) : ℤ)) * abelS n θ := by
  induction N with
  | zero => simp [abelS]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega)]
    have hdiff : abelS (N + 1) θ - abelS N θ =
        (Real.cos (2 * Real.pi * ((N + 1 : ℕ) : ℝ) * θ) - (-1 : ℝ) ^ (N + 1)) /
          ((N + 1 : ℕ) : ℝ) := by
      rw [abelS, abelS, Finset.sum_Icc_succ_top (by omega)]; ring
    have hN0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have hmul : W.w ((N + 1 : ℕ) : ℤ) *
        (Real.cos (2 * Real.pi * ((N + 1 : ℕ) : ℝ) * θ) - (-1 : ℝ) ^ (N + 1)) =
        (((N + 1 : ℕ) : ℝ) * W.w ((N + 1 : ℕ) : ℤ)) * (abelS (N + 1) θ - abelS N θ) := by
      rw [hdiff]; field_simp [hN0]
    rw [hmul]; ring

private lemma abel_int_repr (W : CrystalWeights)
    (hdec : ∃ N₀ : ℕ, ∀ n ≥ N₀, W.w (n + 1 : ℕ) ≤ W.w (n : ℕ))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    (ContinuousOn (fun ν ↦ ∑' n : ℕ, (((n : ℝ) * W.w (n : ℤ) -
        ((n + 1 : ℕ) : ℝ) * W.w ((n + 1 : ℕ) : ℤ)) * (-2 * Real.pi * abelDirSin n ν)))
        (Set.Icc δ (1 - δ))) ∧
      (∀ θ ∈ Set.Icc δ (1 - δ), floquetFun W θ = floquetFun W (1 / 2) +
        2 * ∫ ν in (1 / 2 : ℝ)..θ, ∑' n : ℕ, (((n : ℝ) * W.w (n : ℤ) -
          ((n + 1 : ℕ) : ℝ) * W.w ((n + 1 : ℕ) : ℤ)) * (-2 * Real.pi * abelDirSin n ν))) := by
  let u : ℕ → ℝ := fun n ↦ W.w (n : ℤ)
  have hu_sum : Summable u := W.summable.comp_injective fun _ _ h ↦ Int.ofNat.inj h
  obtain ⟨hε_lim, hΔ_sum⟩ := eventually_antitone_summable_props (fun n ↦ W.nonneg n) hdec hu_sum
  let ε : ℕ → ℝ := fun n ↦ (n : ℝ) * u n
  have hδ12 : δ ≤ 1 / 2 := by linarith
  have hsin_pos : 0 < Real.sin (Real.pi * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hδ0) (by nlinarith [Real.pi_pos, hδ1])
  let K : ℝ := 2 * Real.pi / Real.sin (Real.pi * δ)
  have hg_cont : ContinuousOn
      (fun ν ↦ ∑' n : ℕ, (ε n - ε (n + 1)) * (-2 * Real.pi * abelDirSin n ν))
      (Set.Icc δ (1 - δ)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_tsum (fun n ↦ ?_) (hΔ_sum.mul_right K) fun n ν ↦ ?_
    · have hc : Continuous (fun x : ℝ ↦ (ε n - ε (n + 1)) * (-2 * Real.pi * abelDirSin n x)) := by
        unfold abelDirSin; fun_prop
      exact hc.comp continuous_subtype_val
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, show |-2 * Real.pi| = 2 * Real.pi by
        rw [abs_of_neg (by linarith [Real.pi_pos])]; ring]
      calc
        |ε n - ε (n + 1)| * (2 * Real.pi * |abelDirSin n ν|)
            ≤ |ε n - ε (n + 1)| * (2 * Real.pi * (Real.sin (Real.pi * δ))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (abs_abelDirSin_le hδ0 hδ12 n ν.2) (by positivity)) (abs_nonneg _)
        _ = |ε n - ε (n + 1)| * K := by dsimp [K]; rw [div_eq_mul_inv]
  refine ⟨hg_cont, fun θ hθ ↦ ?_⟩
  have hcos_sum : Summable (fun k : ℤ ↦ W.w k * Real.cos (2 * Real.pi * (k : ℝ) * θ)) :=
    Summable.of_norm_bounded W.summable fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.nonneg k)]
      exact mul_le_of_le_one_right (W.nonneg k) (Real.abs_cos_le_one _)
  have hhalf_sum : Summable (fun k : ℤ ↦ W.w k * Real.cos (2 * Real.pi * (k : ℝ) * (1 / 2))) :=
    Summable.of_norm_bounded W.summable fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.nonneg k)]
      exact mul_le_of_le_one_right (W.nonneg k) (Real.abs_cos_le_one _)
  have hdiff_sum : Summable (fun k : ℤ ↦ W.w k * (Real.cos (2 * Real.pi * (k : ℝ) * θ) -
      Real.cos (2 * Real.pi * (k : ℝ) * (1 / 2)))) := (hcos_sum.sub hhalf_sum).congr fun k ↦ by ring
  have heven_diff : Function.Even (fun k : ℤ ↦ W.w k * (Real.cos (2 * Real.pi * (k : ℝ) * θ) -
      Real.cos (2 * Real.pi * (k : ℝ) * (1 / 2)))) := fun k ↦ by simp [W.even k]
  have hdiff_eq : floquetFun W θ - floquetFun W (1 / 2) = 2 * ∑' n : ℕ, W.w (n + 1 : ℕ) *
      (Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * θ) - (-1 : ℝ) ^ (n + 1)) := by
    rw [floquetFun_apply, floquetFun_apply, ← hcos_sum.tsum_sub hhalf_sum]
    have hcongr : (∑' k : ℤ, (W.w k * Real.cos (2 * Real.pi * (k : ℝ) * θ) -
          W.w k * Real.cos (2 * Real.pi * (k : ℝ) * (1 / 2)))) =
        ∑' k : ℤ, W.w k * (Real.cos (2 * Real.pi * (k : ℝ) * θ) -
          Real.cos (2 * Real.pi * (k : ℝ) * (1 / 2))) := tsum_congr fun k ↦ by ring
    rw [hcongr, tsum_int_eq_zero_add_two_mul_tsum_pnat heven_diff hdiff_sum]
    have h0 : W.w 0 * (Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) * θ) -
        Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) * (1 / 2))) = 0 := by simp
    rw [h0, zero_add, two_nsmul, ← two_mul]
    congr 1
    let e : ℕ ≃ ℕ+ := ⟨Nat.succPNat, fun k ↦ k.1 - 1,
      fun n ↦ Nat.add_sub_cancel n 1, fun k ↦ Subtype.ext (Nat.sub_add_cancel k.2)⟩
    rw [← e.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    change W.w (k + 1 : ℕ) * (Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * θ) -
      Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (1 / 2))) = _
    rw [show 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (1 / 2) = ((k + 1 : ℕ) : ℝ) * Real.pi by
        push_cast; ring, Real.cos_nat_mul_pi]
  have hpos_sum : Summable (fun n : ℕ ↦ W.w (n + 1 : ℕ) *
      (Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * θ) - (-1 : ℝ) ^ (n + 1))) :=
    Summable.of_norm_bounded ((hu_sum.comp_injective Nat.succ_injective).mul_left 2) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.nonneg _)]
      have hbd : |Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * θ) - (-1 : ℝ) ^ (n + 1)| ≤ 2 := by
        calc
          _ ≤ |Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * θ)| + |(-1 : ℝ) ^ (n + 1)| :=
            abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _)
            (by rw [abs_pow, abs_neg, abs_one, one_pow])
          _ = 2 := by norm_num
      exact (mul_le_mul_of_nonneg_left hbd (W.nonneg _)).trans_eq (by dsimp [u]; ring)
  have hS_term_sum : Summable (fun n : ℕ ↦ (ε n - ε (n + 1)) * abelS n θ) :=
    Summable.of_norm_bounded (hΔ_sum.mul_right K) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_abelS_le hδ0 hδ12 n hθ) (abs_nonneg _)
  have habel_eq (N : ℕ) : ∑ n ∈ Finset.range N, W.w (n + 1 : ℕ) *
      (Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * θ) - (-1 : ℝ) ^ (n + 1)) =
      ε (N + 1) * abelS N θ + ∑ n ∈ Finset.range (N + 1), (ε n - ε (n + 1)) * abelS n θ := by
    have hid1 : ∑ n ∈ Finset.range N, W.w (n + 1 : ℕ) *
        (Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * θ) - (-1 : ℝ) ^ (n + 1)) =
        ∑ n ∈ Finset.Icc 1 N, W.w (n : ℤ) * (Real.cos (2 * Real.pi * (n : ℝ) * θ) -
          (-1 : ℝ) ^ n) := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]
    have hid2 : ∑ n ∈ Finset.range (N + 1), (ε n - ε (n + 1)) * abelS n θ =
        ∑ n ∈ Finset.Icc 1 N, (ε n - ε (n + 1)) * abelS n θ := by
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N)]
      have : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := rfl
      simp [ε, abelS, this]
    rw [hid1, hid2]; exact abel_summation_cos W θ N
  have hbd_rem : Tendsto (fun N : ℕ ↦ ε (N + 1) * abelS N θ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_)
      (by simpa only [zero_mul] using (hε_lim.comp (tendsto_add_atTop_nat 1)).mul_const K)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (W.nonneg _))]
    exact mul_le_mul_of_nonneg_left (abs_abelS_le hδ0 hδ12 N hθ) (mul_nonneg (Nat.cast_nonneg _)
      (W.nonneg _))
  have htsum_eq : ∑' n : ℕ, W.w (n + 1 : ℕ) *
      (Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * θ) - (-1 : ℝ) ^ (n + 1)) =
      ∑' n : ℕ, (ε n - ε (n + 1)) * abelS n θ := by
    have hrhs_lim := hbd_rem.add (hS_term_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    rw [zero_add] at hrhs_lim
    exact tendsto_nhds_unique hpos_sum.hasSum.tendsto_sum_nat
      (hrhs_lim.congr fun N ↦ (habel_eq N).symm)
  have hswap : ∑' n : ℕ, (ε n - ε (n + 1)) * abelS n θ =
      ∫ ν in (1 / 2 : ℝ)..θ, ∑' n : ℕ, (ε n - ε (n + 1)) * (-2 * Real.pi * abelDirSin n ν) := by
    let G : ℕ → ℝ → ℝ := fun n ν ↦ (ε n - ε (n + 1)) * (-2 * Real.pi * abelDirSin n ν)
    have hG_int (n : ℕ) : Integrable (G n) (volume.restrict (Set.uIoc (1 / 2 : ℝ) θ)) :=
      (by dsimp [G, abelDirSin]; fun_prop : Continuous (G n)).integrableOn_uIcc.mono_set
        Set.uIoc_subset_uIcc
    have hG_sum : Summable (fun n : ℕ ↦ ∫ ν in Set.uIoc (1 / 2 : ℝ) θ, ‖G n ν‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (hΔ_sum.mul_right K)
      have hbd_ae : ∀ ν ∈ Set.uIoc (1 / 2 : ℝ) θ, ‖G n ν‖ ≤ |ε n - ε (n + 1)| * K := fun ν hν ↦ by
        have hν_mem := Set.uIcc_subset_Icc ⟨hδ12, by linarith⟩ hθ (Set.uIoc_subset_uIcc hν)
        rw [Real.norm_eq_abs]; dsimp [G]
        rw [abs_mul, abs_mul, show |-2 * Real.pi| = 2 * Real.pi by
          rw [abs_of_neg (by linarith [Real.pi_pos])]; ring]
        calc
          |ε n - ε (n + 1)| * (2 * Real.pi * |abelDirSin n ν|)
              ≤ |ε n - ε (n + 1)| * (2 * Real.pi * (Real.sin (Real.pi * δ))⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (abs_abelDirSin_le hδ0 hδ12 n hν_mem) (by positivity)) (abs_nonneg _)
          _ = |ε n - ε (n + 1)| * K := by dsimp [K]; rw [div_eq_mul_inv]
      have hlen : (volume (Set.uIoc (1 / 2 : ℝ) θ)).toReal ≤ 1 := by
        rw [Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _), abs_le]
        constructor <;> linarith [hθ.1, hθ.2]
      calc
        ∫ ν in Set.uIoc (1 / 2 : ℝ) θ, ‖G n ν‖
            ≤ ∫ _ in Set.uIoc (1 / 2 : ℝ) θ, |ε n - ε (n + 1)| * K :=
          setIntegral_mono_on (hG_int n).norm (integrableOn_const
            (hs := (Real.volume_uIoc ▸ ENNReal.ofReal_lt_top).ne)) measurableSet_uIoc hbd_ae
        _ = (volume (Set.uIoc (1 / 2 : ℝ) θ)).toReal * (|ε n - ε (n + 1)| * K) := by
          rw [setIntegral_const, smul_eq_mul]; rfl
        _ ≤ 1 * (|ε n - ε (n + 1)| * K) := mul_le_mul_of_nonneg_right hlen (by positivity)
        _ = |ε n - ε (n + 1)| * K := one_mul _
    have heq_G (n : ℕ) : (ε n - ε (n + 1)) * abelS n θ = ∫ ν in (1 / 2 : ℝ)..θ, G n ν := by
      rw [abelS_eq_integral n θ, ← intervalIntegral.integral_const_mul]
    simp_rw [heq_G]
    rcases le_or_gt (1 / 2 : ℝ) θ with hle | hlt
    · simp_rw [intervalIntegral.integral_of_le hle,
        show Set.Ioc (1 / 2 : ℝ) θ = Set.uIoc (1 / 2 : ℝ) θ from (Set.uIoc_of_le hle).symm]
      exact integral_tsum_of_summable_integral_norm hG_int hG_sum
    · simp_rw [intervalIntegral.integral_symm θ (1 / 2), intervalIntegral.integral_of_le hlt.le,
        show Set.Ioc θ (1 / 2 : ℝ) = Set.uIoc (1 / 2 : ℝ) θ from (Set.uIoc_of_ge hlt.le).symm,
        tsum_neg]
      rw [integral_tsum_of_summable_integral_norm hG_int hG_sum]
  linarith [hdiff_eq, htsum_eq, hswap]

/-- **Theorem 3.4 (`CCrystals.tex:837-854`)**: if crystal weights `(w_n)_{n ≥ 0}` are eventually
decreasing, then the Floquet function `floquetFun W` is continuous on `ℝ`, `C^1` on `(0, 1)`, and
has vanishing derivative at `θ = 1 / 2`. -/
theorem floquetFun_contDiffOn_Ioo_of_eventually_decreasing (W : CrystalWeights)
    (hdec : ∃ N₀ : ℕ, ∀ n ≥ N₀, W.w (n + 1 : ℕ) ≤ W.w (n : ℕ)) :
    Continuous (floquetFun W) ∧ ContDiffOn ℝ 1 (floquetFun W) (Set.Ioo (0 : ℝ) 1) ∧
      deriv (floquetFun W) (1 / 2) = 0 := by
  let g : ℝ → ℝ := fun ν ↦ ∑' n : ℕ, (((n : ℝ) * W.w (n : ℤ) -
      ((n + 1 : ℕ) : ℝ) * W.w ((n + 1 : ℕ) : ℤ)) * (-2 * Real.pi * abelDirSin n ν))
  have hpt : ∀ θ₀ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (floquetFun W) (2 * g θ₀) θ₀ ∧
      ContinuousAt (fun θ ↦ 2 * g θ) θ₀ := by
    intro θ₀ hθ₀
    let δ : ℝ := min (min (θ₀ / 2) ((1 - θ₀) / 2)) (1 / 4 : ℝ)
    have hδ0 : 0 < δ :=
      lt_min (lt_min (half_pos hθ₀.1) (half_pos (sub_pos.mpr hθ₀.2))) (by norm_num)
    have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
    have hδL : δ ≤ θ₀ / 2 := (min_le_left (min (θ₀ / 2) ((1 - θ₀) / 2)) (1 / 4 : ℝ)).trans
      (min_le_left _ _)
    have hδR : δ ≤ (1 - θ₀) / 2 := (min_le_left (min (θ₀ / 2) ((1 - θ₀) / 2)) (1 / 4 : ℝ)).trans
      (min_le_right _ _)
    have hθ₀_Ioo : θ₀ ∈ Set.Ioo δ (1 - δ) := ⟨by linarith [hθ₀.1], by linarith [hθ₀.2]⟩
    obtain ⟨hg_cont, h_repr⟩ := abel_int_repr W hdec hδ0 hδ1
    have hhalf_Icc : (1 / 2 : ℝ) ∈ Set.Icc δ (1 - δ) := ⟨by linarith, by linarith⟩
    have hg_at : ContinuousAt g θ₀ := hg_cont.continuousAt (mem_nhds_iff.mpr
      ⟨Set.Ioo δ (1 - δ), Set.Ioo_subset_Icc_self, isOpen_Ioo, hθ₀_Ioo⟩)
    have hsm : StronglyMeasurableAtFilter g (𝓝 θ₀) :=
      ⟨Set.Ioo δ (1 - δ), isOpen_Ioo.mem_nhds hθ₀_Ioo,
        (hg_cont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    have hd := intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono (Set.uIcc_subset_Icc hhalf_Icc (Set.Ioo_subset_Icc_self
        hθ₀_Ioo))).intervalIntegrable) hsm hg_at
    exact ⟨((hd.const_mul 2).const_add (floquetFun W (1 / 2))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hθ₀_Ioo) fun θ hθ ↦
        h_repr θ (Set.Ioo_subset_Icc_self hθ)), continuousAt_const.mul hg_at⟩
  have hC1 : ContDiffOn ℝ 1 (floquetFun W) (Set.Ioo (0 : ℝ) 1) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun θ hθ ↦ (hpt θ hθ).1.differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), ?_⟩
    rw [contDiffOn_zero, continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro ⟨θ, hθ⟩
    have hcongr : ((fun y : ℝ ↦ 2 * g y) ∘ Subtype.val) =ᶠ[𝓝 ⟨θ, hθ⟩]
        (Set.Ioo (0 : ℝ) 1).domRestrict (deriv (floquetFun W)) :=
      Filter.Eventually.of_forall fun ⟨x, hx⟩ ↦ (hpt x hx).1.deriv.symm
    exact ((hpt θ hθ).2.comp continuousAt_subtype_val).congr hcongr
  refine ⟨floquetFun_continuous W, hC1, ?_⟩
  have hd : HasDerivAt (floquetFun W) (deriv (floquetFun W) (1 / 2)) (1 / 2) :=
    (hpt (1 / 2) (by norm_num)).1.deriv ▸ (hpt (1 / 2) (by norm_num)).1
  have hd' : HasDerivAt (floquetFun W) (deriv (floquetFun W) (1 / 2)) (1 - 1 / 2) := by
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hd_sym : HasDerivAt (fun θ ↦ floquetFun W (1 - θ))
      (deriv (floquetFun W) (1 / 2) * (-1)) (1 / 2) :=
    hd'.comp (1 / 2 : ℝ) ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1)
  have heq : (fun θ ↦ floquetFun W (1 - θ)) = floquetFun W := funext (floquetFun_symm_one W)
  rw [heq] at hd_sym
  linarith [hd.unique hd_sym]

/-- **Proposition 1.5(i) / Corollary 3.5(i) (`CCrystals.tex:177-179, 856-863`)**: if weights are
eventually decreasing, dispersion cannot be faster than `1 / t`. -/
theorem dispersive_lower_bound_of_eventually_decreasing (W : CrystalWeights)
    (hdec : ∃ N₀ : ℕ, ∀ n ≥ N₀, W.w (n + 1 : ℕ) ≤ W.w (n : ℕ)) :
    ∃ c₀ > 0, ∃ t₀ ≥ (1 : ℝ), ∀ t : ℝ, t₀ ≤ |t| →
      c₀ * |t| ^ (-(1 : ℝ)) ≤ ‖expOpL1ToLinfty W t‖ := by
  have ⟨_, hC1, _⟩ := floquetFun_contDiffOn_Ioo_of_eventually_decreasing W hdec
  have hd_cont : ContinuousOn (deriv (floquetFun W)) (Set.Icc (1 / 4 : ℝ) (3 / 4)) :=
    (hC1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)).exists_bound_of_continuousOn
    hd_cont
  let C : ℝ := max M (8 * W.l1Norm)
  have hC : 0 ≤ C := le_trans (mul_nonneg (by norm_num) W.l1Norm_nonneg) (le_max_right _ _)
  have hloc : ∀ θ : ℝ, |floquetFun W (1 / 2 + θ) - floquetFun W (1 / 2)| ≤ C * |θ| ^ (1 : ℝ) := by
    intro θ; rw [Real.rpow_one]
    by_cases hθ : |θ| ≤ 1 / 4
    · have hdiff : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), DifferentiableAt ℝ (floquetFun W) x :=
        fun x hx ↦ ((hC1.differentiableOn (by simp)) x
          ⟨by linarith [hx.1], by linarith [hx.2]⟩).differentiableAt
          (isOpen_Ioo.mem_nhds ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      have hmv := (convex_Icc (1 / 4 : ℝ) (3 / 4)).norm_image_sub_le_of_norm_deriv_le
        hdiff hM (x := 1 / 2) (y := 1 / 2 + θ) ⟨by norm_num, by norm_num⟩
        ⟨by linarith [(abs_le.mp hθ).1], by linarith [(abs_le.mp hθ).2]⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_right (le_max_left M _) (abs_nonneg θ))
    · have hlt : 1 / 4 < |θ| := lt_of_not_ge hθ
      calc
        |floquetFun W (1 / 2 + θ) - floquetFun W (1 / 2)|
            ≤ |floquetFun W (1 / 2 + θ)| + |floquetFun W (1 / 2)| := abs_sub _ _
        _ ≤ W.l1Norm + W.l1Norm := add_le_add (abs_floquetFun_le W _) (abs_floquetFun_le W _)
        _ = (8 * W.l1Norm) * (1 / 4) := by ring
        _ ≤ C * |θ| := mul_le_mul (le_max_right _ _) hlt.le (by norm_num) hC
  simpa only [div_one] using dispersive_lower_bound_of_local_holder W hC ⟨zero_lt_one, le_rfl⟩ hloc

/-- Counterexample showing that off-diagonal non-constancy (`W.IsNonConstant`) cannot be omitted
from Corollary 3.5(ii): the purely on-site crystal `w = δ₀` (`H_w = I`) has eventually decreasing
weights, is locally finite and exponentially decaying, yet has pure point spectrum `{1}` and no
interval of purely absolutely continuous spectrum (`README.md`, `## Formalization Notes`,
  item 3). -/
theorem counterexample_monotone_purelyAC_without_nonconst :
    (∃ N₀ : ℕ, ∀ n ≥ N₀, CrystalWeights.onSiteOne.w (n + 1 : ℕ) ≤
        CrystalWeights.onSiteOne.w (n : ℕ)) ∧
      CrystalWeights.onSiteOne.IsLocallyFinite ∧ CrystalWeights.onSiteOne.HasExpDecay ∧
      (∀ t : ℝ, ‖expOpL1ToLinfty CrystalWeights.onSiteOne t‖ = 1) ∧
      ¬ ∃ u v : ℝ, u < v ∧ 0 < spectralMeasure CrystalWeights.onSiteOne (Set.Ioo u v) ∧
        ((crystalOp CrystalWeights.onSiteOne).realSpectralPVM
          (isSelfAdjoint_crystalOp CrystalWeights.onSiteOne)).IsPurelyAbsolutelyContinuousOn
            (Set.Ioo u v) := by
  let W₀ := CrystalWeights.onSiteOne
  have hw0 (θ : ℝ) : floquetFun W₀ θ = 1 := by
    rw [floquetFun_apply, tsum_eq_single (0 : ℤ)]
    · simp [W₀]
    · intro k hk; simp [W₀, Pi.single_eq_of_ne hk]
  have hspec : spectralMeasure W₀ = Measure.dirac 1 := by
    rw [spectralMeasure_eq_map, show floquetFun W₀ = fun _ ↦ (1 : ℝ) from funext hw0,
      Measure.map_const, show (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 1 by
        simp [Measure.restrict_apply, Real.volume_Icc], one_smul]
  rw [CrystalWeights.isLocallyFinite_iff, CrystalWeights.hasExpDecay_iff]
  refine ⟨⟨1, fun n hn ↦ ?_⟩, ?_, ⟨1, 1, zero_lt_one, zero_lt_one, fun k ↦ ?_⟩, fun t ↦ ?_, ?_⟩
  · have h1 : (n + 1 : ℤ) ≠ 0 := by omega
    have h2 : (n : ℤ) ≠ 0 := by omega
    simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
  · exact (Set.finite_singleton (0 : ℤ)).subset fun k hk ↦ by
      by_contra hne; exact hk (by simp [Pi.single_eq_of_ne hne])
  · by_cases hk : k = 0
    · subst hk; simp
    · simp only [CrystalWeights.onSiteOne_w, Pi.single_eq_of_ne hk, one_mul]
      exact (Real.exp_pos _).le
  · rw [opNorm_expOpL1ToLinfty_eq_iSup]
    simp_rw [show ∀ θ, floquetFun CrystalWeights.onSiteOne θ = 1 from hw0, Complex.ofReal_one,
      mul_one]
    have h0 : ‖∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * ((0 : ℤ) : ℂ) * (θ : ℂ)) *
        Complex.exp (-(Complex.I * (t : ℂ)))‖ = 1 := by
      simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
        intervalIntegral.integral_const, sub_zero, one_smul]
      rw [show -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hne (n : ℤ) (hn : n ≠ 0) :
        ‖∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ)) *
          Complex.exp (-(Complex.I * (t : ℂ)))‖ = 0 := by
      rw [intervalIntegral.integral_mul_const, integral_exp_mul_complex (by
        simp [hn, Real.pi_ne_zero, Complex.I_ne_zero]), Complex.ofReal_one, Complex.ofReal_zero,
        mul_one, mul_zero, Complex.exp_zero,
        show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div, zero_mul, norm_zero]
    have hnorm_le (n : ℤ) :
        ‖∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ)) *
          Complex.exp (-(Complex.I * (t : ℂ)))‖ ≤ 1 := by
      by_cases hn : n = 0
      · subst hn; exact h0.le
      · rw [hne n hn]; norm_num
    refine le_antisymm (ciSup_le hnorm_le) ?_
    refine h0.symm.le.trans (le_ciSup (f := fun n : ℤ ↦ ‖∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ)) *
        Complex.exp (-(Complex.I * (t : ℂ)))‖) ⟨1, by rintro _ ⟨n, rfl⟩; exact hnorm_le n⟩ (0 : ℤ))
  · rintro ⟨u, v, _, hpos, hac⟩
    rw [TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_iff] at hac
    have hdiag := hac (lp.single 2 (0 : ℤ) (1 : ℂ))
    rw [← spectralMeasure_def] at hdiag
    rw [hspec] at hpos hdiag
    have h1 : (1 : ℝ) ∈ Set.Ioo u v := by
      by_contra hnot; simp [Measure.dirac_apply' _ measurableSet_Ioo, hnot] at hpos
    have hzero := hdiag (Real.volume_singleton (a := (1 : ℝ)))
    rw [Measure.restrict_apply (measurableSet_singleton 1), Set.singleton_inter_of_mem h1,
      Measure.dirac_apply' _ (measurableSet_singleton 1)] at hzero
    simp at hzero

/-- **Proposition 1.5(ii) / Corollary 3.5(ii) (`CCrystals.tex:177-179, 856-863`)**: if crystal
weights are eventually decreasing and `W.IsNonConstant`, then `H_w` has an interval of purely
absolutely continuous spectrum. -/
theorem exists_purelyAC_interval_of_eventually_decreasing (W : CrystalWeights)
    (hdec : ∃ N₀ : ℕ, ∀ n ≥ N₀, W.w (n + 1 : ℕ) ≤ W.w (n : ℕ)) (hnc : W.IsNonConstant) :
    ∃ u v : ℝ, u < v ∧ 0 < spectralMeasure W (Set.Ioo u v) ∧
      ((crystalOp W).realSpectralPVM (isSelfAdjoint_crystalOp W)).IsPurelyAbsolutelyContinuousOn
        (Set.Ioo u v) := by
  let h := floquetFun W
  obtain ⟨hcont, hC1, _⟩ := floquetFun_contDiffOn_Ioo_of_eventually_decreasing W hdec
  have ⟨θ₁, θ₂, hne⟩ := (floquetFun_nonconstant_iff W).mpr hnc
  have hex : ∃ θ₀ ∈ Set.Icc (0 : ℝ) 1, h θ₀ < h 0 := by
    by_contra hnot; push Not at hnot
    have hconst (θ : ℝ) : h θ = h 0 := by
      obtain ⟨y, hy, hyθ⟩ := (floquetFun_periodic W).exists_mem_Ico₀ zero_lt_one θ
      dsimp only [h]; rw [hyθ]; exact le_antisymm (floquetFun_le_zero W y) (hnot y ⟨hy.1, hy.2.le⟩)
    exact hne ((hconst θ₁).trans (hconst θ₂).symm)
  obtain ⟨θ₀, hθ₀Icc, hθ₀_lt⟩ := hex
  let y₀ : ℝ := (h θ₀ + h 0) / 2
  have hy₀_gt : h θ₀ < y₀ := by dsimp [y₀]; linarith
  have hy₀_lt : y₀ < h 0 := by dsimp [y₀]; linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (h 0 - y₀)
    (by linarith)
  let δ : ℝ := min (δ₁ / 2) (1 / 4)
  have hδ0 : 0 < δ := lt_min (half_pos hδ₁_pos) (by norm_num)
  have hδ_lt : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
  have hδ14 : δ ≤ 1 / 4 := min_le_right _ _
  have hbd_end : ∀ θ ∈ Set.Icc (0 : ℝ) δ ∪ Set.Icc (1 - δ) 1, y₀ < h θ := by
    rintro θ (hL | hR)
    · have hdist := hδ₁ (x := θ)
        (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hL.1]; linarith [hL.2])
      rw [Real.dist_eq, abs_sub_lt_iff] at hdist; linarith [hdist.2]
    · have hsym : h θ = h (1 - θ) := (floquetFun_symm_one W θ).symm
      have hdist := hδ₁ (x := 1 - θ) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hR.2])]; linarith [hR.1])
      rw [Real.dist_eq, abs_sub_lt_iff] at hdist; linarith [hdist.2, hsym]
  let J : Set ℝ := Set.Icc δ (1 - δ); let K : Set ℝ := J ∩ deriv h ⁻¹' {0}
  have hJ_sub : J ⊆ Set.Ioo 0 1 := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd_cont : ContinuousOn (deriv h) (Set.Ioo 0 1) :=
    hC1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hK_comp : IsCompact K := isCompact_Icc.of_isClosed_subset
    ((hd_cont.mono hJ_sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    Set.inter_subset_left
  have hK_vol : volume (h '' K) = 0 := by
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ ↦ (0 : ℝ →L[ℝ] ℝ)) (fun x hx ↦ ?_) (fun _ _ ↦ by simp)
    have hx_diff : DifferentiableAt ℝ h x :=
      ((hC1.differentiableOn (by simp)) x (hJ_sub hx.1)).differentiableAt
        (isOpen_Ioo.mem_nhds (hJ_sub hx.1))
    have hx_deriv : HasDerivAt h 0 x := (show deriv h x = 0 from hx.2) ▸ hx_diff.hasDerivAt
    convert hx_deriv.hasFDerivAt.hasFDerivWithinAt; ext; simp
  let V : Set ℝ := Set.Ioo (h θ₀) y₀ \ (h '' K)
  have hV_open : IsOpen V :=
    isOpen_Ioo.sdiff (hK_comp.image_of_continuousOn hcont.continuousOn).isClosed
  have hV_ne : V.Nonempty := by
    by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_empty
    have hle : volume (Set.Ioo (h θ₀) y₀) ≤ 0 := hK_vol ▸ measure_mono h_empty
    rw [Real.volume_Ioo] at hle
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hy₀_gt)).not_ge hle
  obtain ⟨u, v, huv, hsubV⟩ := hV_open.exists_Ioo_subset hV_ne
  refine ⟨u, v, huv, ?_, ?_⟩
  · have hm_mem : (u + v) / 2 ∈ Set.Icc (h θ₀) (h 0) := by
      have hmV : (u + v) / 2 ∈ V := hsubV ⟨by linarith, by linarith⟩
      exact ⟨hmV.1.1.le, hmV.1.2.le.trans hy₀_lt.le⟩
    obtain ⟨θ₁, hθ₁_mem, hθ₁_eq⟩ := isPreconnected_Icc.intermediate_value
      (a := θ₀) (b := 0) hθ₀Icc ⟨le_rfl, zero_le_one⟩ hcont.continuousOn hm_mem
    exact spectralMeasure_pos_of_mem_range_open W huv
      ⟨θ₁, hθ₁_mem, hθ₁_eq ▸ ⟨by linarith, by linarith⟩⟩
  · refine isPurelyAbsolutelyContinuousOn_of_spectralMeasure_ac W measurableSet_Ioo ?_
    refine Measure.AbsolutelyContinuous.mk fun E _ hE ↦ ?_
    let E₁ : Set ℝ := toMeasurable volume E ∩ Set.Ioo u v
    have hE₁_meas : MeasurableSet E₁ :=
      (measurableSet_toMeasurable volume E).inter measurableSet_Ioo
    have hE₁_vol : volume E₁ = 0 := bot_unique ((measure_mono Set.inter_subset_left).trans_eq
      ((measure_toMeasurable E).trans hE))
    have hle_spec : (spectralMeasure W).restrict (Set.Ioo u v) E ≤ spectralMeasure W E₁ := by
      rw [Measure.restrict_apply' measurableSet_Ioo]
      exact measure_mono (Set.inter_subset_inter_left _ (subset_toMeasurable volume E))
    refine bot_unique (hle_spec.trans_eq ?_)
    rw [spectralMeasure_eq_map, Measure.map_apply hcont.measurable hE₁_meas,
      Measure.restrict_apply (hcont.measurable hE₁_meas)]
    have hpre_sub : h ⁻¹' E₁ ∩ Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo δ (1 - δ) \ K := by
      rintro θ ⟨hθE, hθ01⟩
      have hθV : h θ ∈ V := hsubV hθE.2
      have hnot_end : θ ∉ Set.Icc (0 : ℝ) δ ∪ Set.Icc (1 - δ) 1 := fun hend ↦
        (hbd_end θ hend).not_ge hθV.1.2.le
      have hθIoo : θ ∈ Set.Ioo δ (1 - δ) := by
        simp only [Set.mem_union, Set.mem_Icc, not_or, not_and, not_le] at hnot_end
        exact ⟨hnot_end.1 hθ01.1, by
          by_contra hc; push Not at hc; exact (hnot_end.2 hc).not_ge hθ01.2⟩
      exact ⟨hθIoo, fun hθK ↦ hθV.2 ⟨θ, hθK, rfl⟩⟩
    let Q : Set (ℚ × ℚ) := {pq | (pq.1 : ℝ) < pq.2 ∧
      Set.Icc (pq.1 : ℝ) pq.2 ⊆ Set.Ioo δ (1 - δ) ∧
      ((∀ x ∈ Set.Icc (pq.1 : ℝ) pq.2, 0 < deriv h x) ∨
        (∀ x ∈ Set.Icc (pq.1 : ℝ) pq.2, deriv h x < 0))}
    have hcov : h ⁻¹' E₁ ∩ Set.Icc (0 : ℝ) 1 ⊆
        ⋃ pq ∈ Q, Set.Icc (pq.1 : ℝ) pq.2 ∩ h ⁻¹' E₁ := by
      intro θ hθ; obtain ⟨hθ_Ioo, hθ_notK⟩ := hpre_sub hθ
      have hd_ne : deriv h θ ≠ 0 := fun h0 ↦ hθ_notK ⟨Set.Ioo_subset_Icc_self hθ_Ioo, h0⟩
      have hd_nhds : ContinuousAt (deriv h) θ := (hd_cont θ ⟨by linarith [hθ_Ioo.1],
        by linarith [hθ_Ioo.2]⟩).continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith [hθ_Ioo.1],
          by linarith [hθ_Ioo.2]⟩)
      have hsign_pos : ∀ᶠ x in 𝓝 θ, 0 < deriv h θ → 0 < deriv h x := by
        by_cases hp : 0 < deriv h θ
        · exact Filter.eventually_of_mem (hd_nhds.preimage_mem_nhds (Ioi_mem_nhds hp))
            fun _ hx _ ↦ hx
        · exact Eventually.of_forall fun _ h ↦ absurd h hp
      have hsign_neg : ∀ᶠ x in 𝓝 θ, deriv h θ < 0 → deriv h x < 0 := by
        by_cases hn : deriv h θ < 0
        · exact Filter.eventually_of_mem (hd_nhds.preimage_mem_nhds (Iio_mem_nhds hn))
            fun _ hx _ ↦ hx
        · exact Eventually.of_forall fun _ h ↦ absurd h hn
      have hsign : ∀ᶠ x in 𝓝 θ, x ∈ Set.Ioo δ (1 - δ) ∧
          ((0 < deriv h θ → 0 < deriv h x) ∧ (deriv h θ < 0 → deriv h x < 0)) :=
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hθ_Ioo) fun _ h ↦ h).and
          (hsign_pos.and hsign_neg)
      obtain ⟨a, b, hab, hsub_ab⟩ := hsign.exists_Ioo_subset
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hab.1
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab.2
      have hIcc_ab : Set.Icc (p : ℝ) q ⊆ Set.Ioo a b := fun x hx ↦
        ⟨hp1.trans_le hx.1, hx.2.trans_lt hq2⟩
      have hpq_Q : (p, q) ∈ Q := by
        refine ⟨hp2.trans hq1, fun x hx ↦ (hsub_ab (hIcc_ab hx)).1, ?_⟩
        rcases lt_or_gt_of_ne hd_ne with hn | hp
        · exact Or.inr fun x hx ↦ (hsub_ab (hIcc_ab hx)).2.2 hn
        · exact Or.inl fun x hx ↦ (hsub_ab (hIcc_ab hx)).2.1 hp
      exact Set.mem_biUnion hpq_Q ⟨⟨hp2.le, hq1.le⟩, hθ.1⟩
    have hnull_pq : ∀ pq ∈ Q, volume (Set.Icc (pq.1 : ℝ) pq.2 ∩ h ⁻¹' E₁) = 0 := by
      rintro ⟨p, q⟩ ⟨_, hsub_pq, hsign⟩
      let s := Set.Icc (p : ℝ) q ∩ h ⁻¹' E₁
      have hs_meas : MeasurableSet s := measurableSet_Icc.inter (hcont.measurable hE₁_meas)
      have hs_im : volume (h '' s) = 0 := bot_unique <| (measure_mono
        (Set.image_subset_iff.mpr fun _ (hx : _ ∈ s) ↦ hx.2)).trans_eq hE₁_vol
      have hdiff_s : ∀ x ∈ s, HasDerivWithinAt h (deriv h x) s x := fun x hx ↦
        (((hC1.differentiableOn (by simp)) x ⟨by linarith [(hsub_pq hx.1).1],
          by linarith [(hsub_pq hx.1).2]⟩).differentiableAt (isOpen_Ioo.mem_nhds
            ⟨by linarith [(hsub_pq hx.1).1],
              by linarith [(hsub_pq hx.1).2]⟩)).hasDerivAt.hasDerivWithinAt
      have hdiff_Icc : DifferentiableOn ℝ h (interior (Set.Icc (p : ℝ) q)) :=
        (hC1.differentiableOn (by simp)).mono fun x hx ↦
          ⟨by linarith [(hsub_pq (interior_subset hx)).1],
            by linarith [(hsub_pq (interior_subset hx)).2]⟩
      rcases hsign with hpos | hneg
      · have hmono : MonotoneOn h s := (monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          hcont.continuousOn hdiff_Icc fun x hx ↦ (hpos x (interior_subset hx)).le).mono
            Set.inter_subset_left
        have hlint := MeasureTheory.lintegral_deriv_eq_volume_image_of_monotoneOn hs_meas hdiff_s
          hmono
        rw [hs_im, lintegral_eq_zero_iff' (by fun_prop :
          Measurable fun x ↦ ENNReal.ofReal (deriv h x)).aemeasurable] at hlint
        rw [← Measure.restrict_apply_self volume s]
        exact bot_unique <| (measure_mono fun x (hx : x ∈ s) ↦ (ENNReal.ofReal_pos.mpr (hpos x
          hx.1)).ne').trans_eq (ae_iff.mp hlint)
      · have hanti : AntitoneOn h s := (antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          hcont.continuousOn hdiff_Icc fun x hx ↦ (hneg x (interior_subset hx)).le).mono
            Set.inter_subset_left
        have hlint := MeasureTheory.lintegral_deriv_eq_volume_image_of_antitoneOn hs_meas hdiff_s
          hanti
        rw [hs_im, lintegral_eq_zero_iff' (by fun_prop :
          Measurable fun x ↦ ENNReal.ofReal (-deriv h x)).aemeasurable] at hlint
        rw [← Measure.restrict_apply_self volume s]
        exact bot_unique <| (measure_mono fun x (hx : x ∈ s) ↦ (ENNReal.ofReal_pos.mpr
          (neg_pos.mpr (hneg x hx.1))).ne').trans_eq (ae_iff.mp hlint)
    exact bot_unique <| (measure_mono hcov).trans_eq
      ((measure_biUnion_null_iff (Set.to_countable Q)).mpr hnull_pq)

/-! ### 5. Kahane's `W^{1,2}` obstruction and locally finite crystals (Lemma 3.6) -/

namespace CrystalWeights

/-- A crystal has `W^{1,2}(𝕋)` Floquet symbol if `(w_k)_{k ∈ ℤ}` belongs to `CircleSobolev 1 ℂ`. -/
@[nolint defsWithUnderscore]
def InW12 (W : CrystalWeights) : Prop :=
  ∃ F : TauCeti.CircleSobolev 1 ℂ, ∀ k : ℤ, F.coeff k = (W.w k : ℂ)

/-- Unfolding identity for `CrystalWeights.InW12`. -/
theorem inW12_def (W : CrystalWeights) :
    W.InW12 = (∃ F : TauCeti.CircleSobolev 1 ℂ, ∀ k : ℤ, F.coeff k = (W.w k : ℂ)) := by
  rw [InW12]

/-- Characterization `W.InW12 ↔ ∑ k : ℤ, (k w_k)² < ∞`. -/
@[simp] theorem inW12_iff (W : CrystalWeights) :
    W.InW12 ↔ Summable (fun k : ℤ ↦ ((k : ℝ) * W.w k) ^ 2) := by
  rw [InW12, show (∃ F : TauCeti.CircleSobolev 1 ℂ, ∀ k : ℤ, F.coeff k = (W.w k : ℂ)) ↔
      ∃ F : TauCeti.CircleSobolev 1 ℂ, F.coeff = fun k ↦ (W.w k : ℂ) from
      ⟨fun ⟨F, h⟩ ↦ ⟨F, funext h⟩, fun ⟨F, h⟩ ↦ ⟨F, congrFun h⟩⟩,
    TauCeti.CircleSobolev.exists_coeff_eq_iff, TauCeti.CircleSobolev.memℓp_weight_smul_iff]
  have hw2 : Summable (fun k : ℤ ↦ (W.w k) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ by rw [sq]; exact mul_le_mul_of_nonneg_right (W.w_le_l1Norm k) (W.nonneg k))
      (W.summable.mul_left W.l1Norm)
  constructor
  · intro h; refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) h
    rw [TauCeti.CircleSobolev.weight_def, Real.rpow_one, Complex.norm_real,
      Real.norm_of_nonneg (W.nonneg k), mul_pow, mul_pow, ← sq_abs (k : ℝ)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) 2) (sq_nonneg _)
  · intro h; refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((hw2.mul_left 2).add (h.mul_left 2))
    rw [TauCeti.CircleSobolev.weight_def, Real.rpow_one, Complex.norm_real,
      Real.norm_of_nonneg (W.nonneg k), show ((1 + |(k : ℝ)|) * W.w k) ^ 2 =
        (W.w k + |(k : ℝ)| * W.w k) ^ 2 by ring]
    nlinarith [sq_nonneg (W.w k - |(k : ℝ)| * W.w k),
      show (|(k : ℝ)| * W.w k) ^ 2 = ((k : ℝ) * W.w k) ^ 2 by rw [mul_pow, mul_pow, sq_abs]]

end CrystalWeights

private lemma toLp_deriv_nemytskii_exp (h12 : Fact ((1 : ℝ) / 2 < 1))
    (u : TauCeti.CircleSobolev 1 ℂ) :
    TauCeti.CircleSobolev.toLpₗᵢ 1 (TauCeti.CircleSobolev.derivative 1
        (by norm_num : (0 : ℝ) + 1 ≤ 1) (TauCeti.CircleSobolev.nemytskii Complex.exp u)) =
      MeasureTheory.Lp.multiplicationOperator
        (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℂ
          (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num)
            (TauCeti.CircleSobolev.nemytskii Complex.exp u)))
        (TauCeti.CircleSobolev.toLpₗᵢ 1
          (TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) u)) := by
  have : Fact ((1 : ℝ) / 2 < 2) := ⟨by norm_num⟩
  let L : TauCeti.CircleSobolev 1 ℂ → MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
    fun v ↦ TauCeti.CircleSobolev.toLpₗᵢ 1 (TauCeti.CircleSobolev.derivative 1
      (by norm_num : (0 : ℝ) + 1 ≤ 1) (TauCeti.CircleSobolev.nemytskii Complex.exp v))
  let R : TauCeti.CircleSobolev 1 ℂ → MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
    fun v ↦ MeasureTheory.Lp.multiplicationOperator
      (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℂ
        (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num)
          (TauCeti.CircleSobolev.nemytskii Complex.exp v)))
      (TauCeti.CircleSobolev.toLpₗᵢ 1
        (TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) v))
  have hnem_cont : Continuous (TauCeti.CircleSobolev.nemytskii (s := 1) Complex.exp) :=
    continuous_iff_continuousAt.mpr fun v ↦
      (TauCeti.CircleSobolev.analyticAt_nemytskii Complex.differentiable_exp v).continuousAt
  have hL_cont : Continuous L := (TauCeti.CircleSobolev.toLpₗᵢ 1).continuous.comp
    ((TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1)).continuous.comp hnem_cont)
  have hR_cont : Continuous R := by
    let f1 : TauCeti.CircleSobolev 1 ℂ →
        MeasureTheory.Lp ℂ ⊤ (AddCircle.haarAddCircle (T := 1)) :=
      fun v ↦ ContinuousMap.toLp ⊤ (AddCircle.haarAddCircle (T := 1)) ℂ
        (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num)
          (TauCeti.CircleSobolev.nemytskii Complex.exp v))
    let f2 : TauCeti.CircleSobolev 1 ℂ →
        MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
      fun v ↦ TauCeti.CircleSobolev.toLpₗᵢ 1
        (TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) v)
    have h1 : Continuous f1 :=
      (ContinuousMap.toLp ⊤ (AddCircle.haarAddCircle (T := 1)) ℂ).continuous.comp
        ((TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num)).continuous.comp hnem_cont)
    have h2 : Continuous f2 :=
      (TauCeti.CircleSobolev.toLpₗᵢ 1).continuous.comp
        (TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1)).continuous
    rw [continuous_iff_continuousAt]
    intro v₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let M₁ : ℝ := ‖f1 v₀‖ + 1
    let M₂ : ℝ := ‖f2 v₀‖ + 1
    obtain ⟨δ₁, hδ₁, h1'⟩ := Metric.continuousAt_iff.mp h1.continuousAt
      (min 1 (ε / (2 * M₂))) (lt_min one_pos (by positivity))
    obtain ⟨δ₂, hδ₂, h2'⟩ := Metric.continuousAt_iff.mp h2.continuousAt
      (ε / (2 * M₁)) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv ↦ ?_⟩
    have hv1 : ‖f1 v - f1 v₀‖ < min 1 (ε / (2 * M₂)) := by
      simpa [dist_eq_norm] using h1' (lt_of_lt_of_le hv (min_le_left _ _))
    have hv2 : ‖f2 v - f2 v₀‖ < ε / (2 * M₁) := by
      simpa [dist_eq_norm] using h2' (lt_of_lt_of_le hv (min_le_right _ _))
    have hsplit : R v - R v₀ =
        MeasureTheory.Lp.multiplicationOperator (f1 v - f1 v₀) (f2 v₀) +
        MeasureTheory.Lp.multiplicationOperator (f1 v) (f2 v - f2 v₀) := by
      change MeasureTheory.Lp.multiplicationOperator (f1 v) (f2 v) -
          MeasureTheory.Lp.multiplicationOperator (f1 v₀) (f2 v₀) = _
      rw [show f1 v - f1 v₀ = f1 v + (-1 : ℂ) • f1 v₀ by simp [sub_eq_add_neg],
        MeasureTheory.Lp.multiplicationOperator_add, MeasureTheory.Lp.multiplicationOperator_smul,
        add_apply, smul_apply, neg_one_smul, map_sub]
      abel
    have hf1_le : ‖f1 v‖ ≤ M₁ := by
      have htri := norm_sub_norm_le (f1 v) (f1 v₀)
      have hv1_lt : ‖f1 v - f1 v₀‖ < 1 := lt_of_lt_of_le hv1 (min_le_left _ _)
      dsimp only [M₁]; linarith
    have hnorm_op (a : MeasureTheory.Lp ℂ ⊤ (AddCircle.haarAddCircle (T := 1)))
        (g : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
        ‖MeasureTheory.Lp.multiplicationOperator a g‖ ≤ ‖a‖ * ‖g‖ := by
      calc ‖MeasureTheory.Lp.multiplicationOperator a g‖
          ≤ ‖MeasureTheory.Lp.multiplicationOperator (E := ℂ) a‖ * ‖g‖ :=
            (MeasureTheory.Lp.multiplicationOperator a).le_opNorm g
        _ = ‖a‖ * ‖g‖ := by rw [MeasureTheory.Lp.norm_multiplicationOperator]
    rw [dist_eq_norm, hsplit]
    calc ‖MeasureTheory.Lp.multiplicationOperator (f1 v - f1 v₀) (f2 v₀) +
            MeasureTheory.Lp.multiplicationOperator (f1 v) (f2 v - f2 v₀)‖
        ≤ ‖MeasureTheory.Lp.multiplicationOperator (f1 v - f1 v₀) (f2 v₀)‖ +
            ‖MeasureTheory.Lp.multiplicationOperator (f1 v) (f2 v - f2 v₀)‖ := norm_add_le _ _
      _ ≤ ‖f1 v - f1 v₀‖ * ‖f2 v₀‖ + ‖f1 v‖ * ‖f2 v - f2 v₀‖ :=
          add_le_add (hnorm_op _ _) (hnorm_op _ _)
      _ < (ε / (2 * M₂)) * M₂ + M₁ * (ε / (2 * M₁)) := by
          have hA : ‖f1 v - f1 v₀‖ * ‖f2 v₀‖ < (ε / (2 * M₂)) * M₂ := by
            calc ‖f1 v - f1 v₀‖ * ‖f2 v₀‖ ≤ ‖f1 v - f1 v₀‖ * M₂ :=
                  mul_le_mul_of_nonneg_left (by dsimp [M₂]; linarith) (norm_nonneg _)
              _ < (ε / (2 * M₂)) * M₂ :=
                  mul_lt_mul_of_pos_right (lt_of_lt_of_le hv1 (min_le_right _ _)) (by positivity)
          have hB : ‖f1 v‖ * ‖f2 v - f2 v₀‖ < M₁ * (ε / (2 * M₁)) := by
            calc ‖f1 v‖ * ‖f2 v - f2 v₀‖ ≤ M₁ * ‖f2 v - f2 v₀‖ :=
                  mul_le_mul_of_nonneg_right hf1_le (norm_nonneg _)
              _ < M₁ * (ε / (2 * M₁)) := mul_lt_mul_of_pos_left hv2 (by positivity)
          exact add_lt_add hA hB
      _ = ε := by
          have hM1 : M₁ ≠ 0 := by positivity
          have hM2 : M₂ ≠ 0 := by positivity
          field_simp [hM1, hM2]; ring
  have hsub : {a : TauCeti.CircleSobolev 1 ℂ | (Function.support a.coeff).Finite} ⊆
      {a : TauCeti.CircleSobolev 1 ℂ | L a = R a} := by
    intro a ha
    have hsupp : (Function.support a.coeff).Finite := ha
    let a₂ : TauCeti.CircleSobolev 2 ℂ :=
      ∑ m ∈ hsupp.toFinset, TauCeti.CircleSobolev.single m (a.coeff m)
    have ha₂ : TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) a₂ = a := by
      ext n; simp only [TauCeti.CircleSobolev.coeff_inclusion, a₂, TauCeti.CircleSobolev.coeff_sum,
        Finset.sum_apply, TauCeti.CircleSobolev.coeff_single, Pi.single_apply]
      by_cases hn : n ∈ hsupp.toFinset
      · rw [Finset.sum_eq_single n (fun _ _ h ↦ by simp [h.symm]) (fun h ↦ absurd hn h)]
        simp
      · have h0 : a.coeff n = 0 := by simpa [Function.mem_support] using hn
        rw [Finset.sum_eq_zero fun m hm ↦ by simp [show n ≠ m from fun h ↦ hn (h ▸ hm)], h0]
    let g₂ := TauCeti.CircleSobolev.nemytskii Complex.exp a₂
    have hg₂ : TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) g₂ =
        TauCeti.CircleSobolev.nemytskii Complex.exp a := by
      symm; refine TauCeti.CircleSobolev.nemytskii_eq_of_forall_toContinuousMap_apply 1 fun x ↦ ?_
      have h1 := congrArg (fun f : C(AddCircle (1 : ℝ), ℂ) ↦ f x)
        (TauCeti.CircleSobolev.toContinuousMap_inclusion (T := 1)
          (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) ≤ 2) g₂)
      have h2 := congrArg (fun f : C(AddCircle (1 : ℝ), ℂ) ↦ f x)
        (TauCeti.CircleSobolev.toContinuousMap_inclusion (T := 1)
          (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) ≤ 2) a₂)
      rw [h1, TauCeti.CircleSobolev.toContinuousMap_nemytskii_exp, ← ha₂, h2]
    have hpt : ∀ x : AddCircle (1 : ℝ),
        TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num)
          (TauCeti.CircleSobolev.derivative 1 (by norm_num : (1 : ℝ) + 1 ≤ 2) g₂) x =
        TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num)
          (TauCeti.CircleSobolev.nemytskii Complex.exp a) x *
        TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num)
          (TauCeti.CircleSobolev.derivative 1 (by norm_num : (1 : ℝ) + 1 ≤ 2) a₂) x := by
      intro x; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
      have hd_a := TauCeti.CircleSobolev.hasDerivAt_toContinuousMap 1
        (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) + 1 ≤ 2) a₂ y
      have hd_g := TauCeti.CircleSobolev.hasDerivAt_toContinuousMap 1
        (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) + 1 ≤ 2) g₂ y
      have hd_comp : HasDerivAt (fun z : ℝ ↦ Complex.exp
          (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) a₂ (z : AddCircle (1 : ℝ))))
          (Complex.exp (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) a₂
            (y : AddCircle (1 : ℝ))) * TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num)
              (TauCeti.CircleSobolev.derivative 1 (by norm_num : (1 : ℝ) + 1 ≤ 2) a₂)
              (y : AddCircle (1 : ℝ))) y := (Complex.hasDerivAt_exp _).comp y hd_a
      have heq_fn : (fun z : ℝ ↦ TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) g₂
          (z : AddCircle (1 : ℝ))) = (fun z : ℝ ↦ Complex.exp
          (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) a₂ (z : AddCircle (1 : ℝ)))) :=
        funext fun z ↦ by dsimp [g₂]; rw [TauCeti.CircleSobolev.toContinuousMap_nemytskii_exp]
      rw [heq_fn] at hd_g
      have h1 := congrArg (fun f : C(AddCircle (1 : ℝ), ℂ) ↦ f (y : AddCircle (1 : ℝ)))
        (TauCeti.CircleSobolev.toContinuousMap_inclusion (T := 1)
          (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) ≤ 2) g₂)
      rw [hd_g.unique hd_comp, ← TauCeti.CircleSobolev.toContinuousMap_nemytskii_exp, ← hg₂, h1]
    dsimp [L, R]; rw [← hg₂, ← ha₂]
    have hdg : TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) g₂) =
        TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (TauCeti.CircleSobolev.derivative 1 (by norm_num : (1 : ℝ) + 1 ≤ 2) g₂) := by
      ext m; simp [TauCeti.CircleSobolev.coeff_derivative]
    have hda : TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) a₂) =
        TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (TauCeti.CircleSobolev.derivative 1 (by norm_num : (1 : ℝ) + 1 ≤ 2) a₂) := by
      ext m; simp [TauCeti.CircleSobolev.coeff_derivative]
    rw [hdg, hda,
      TauCeti.CircleSobolev.toLpₗᵢ_inclusion_eq_toLp_toContinuousMap 1 (by norm_num),
      TauCeti.CircleSobolev.toLpₗᵢ_inclusion_eq_toLp_toContinuousMap 1 (by norm_num)]
    refine MeasureTheory.Lp.ext ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle
        (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num)
          (TauCeti.CircleSobolev.derivative 1 (by norm_num : (1 : ℝ) + 1 ≤ 2) g₂)),
      MeasureTheory.Lp.multiplicationOperator_ae (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℂ
        (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) (TauCeti.CircleSobolev.inclusion
          (by norm_num : (1 : ℝ) ≤ 2) g₂)))
        (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
          (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num)
            (TauCeti.CircleSobolev.derivative 1 (by norm_num : (1 : ℝ) + 1 ≤ 2) a₂))),
      ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) AddCircle.haarAddCircle
        (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) (TauCeti.CircleSobolev.inclusion
          (by norm_num : (1 : ℝ) ≤ 2) g₂)),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle
        (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num)
          (TauCeti.CircleSobolev.derivative 1 (by norm_num : (1 : ℝ) + 1 ≤ 2) a₂))]
      with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, smul_eq_mul, hg₂, hpt x]
  have hcl : (Set.univ : Set (TauCeti.CircleSobolev 1 ℂ)) ⊆
      {a : TauCeti.CircleSobolev 1 ℂ | L a = R a} := by
    rw [← TauCeti.CircleSobolev.dense_finite_support_coeff.closure_eq,
      ← (isClosed_eq hL_cont hR_cont).closure_eq]
    exact closure_mono hsub
  exact hcl (Set.mem_univ u)

private lemma inv_sq_tail_tsum_le {N : ℕ} (hN1 : 1 ≤ N) :
    let SN := Finset.Icc (-(N : ℤ)) N
    (∑' m : ↑(SN : Set ℤ)ᶜ, ((2 * Real.pi * |(m : ℝ)|)⁻¹) ^ 2) ≤
      (2 * Real.pi)⁻¹ ^ 2 * (2 / (N : ℝ)) := by
  intro SN
  have hnat_sq : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).congr fun m ↦ one_div _
  have hpos_tele : Summable (fun k : ℕ ↦ ((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹) := by
    refine ((summable_nat_add_iff N).mpr hnat_sq).of_nonneg_of_le (fun k ↦ sub_nonneg.mpr
      (inv_anti₀ (by positivity) (by push_cast; linarith))) fun k ↦ ?_
    have hp1 : (0 : ℝ) < (k + N : ℕ) := by exact_mod_cast (by omega : 0 < k + N)
    have hp2 : (0 : ℝ) < (k + N + 1 : ℕ) := by positivity
    have hle : ((k + N : ℕ) : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [inv_sub_inv hp1.ne' hp2.ne', show ((k + N + 1 : ℕ) : ℝ) - ((k + N : ℕ) : ℝ) = 1 by
      push_cast; ring, one_div, inv_le_inv₀ (mul_pos hp1 hp2) (sq_pos_of_pos hp1)]
    nlinarith
  have htele_le : (∑' k : ℕ, (((k + N + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤ (N : ℝ)⁻¹ := by
    have hpt (k : ℕ) : (((k + N + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
        ((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹ := by
      have hp1 : (0 : ℝ) < (k + N : ℕ) := by exact_mod_cast (by omega : 0 < k + N)
      have hp2 : (0 : ℝ) < (k + N + 1 : ℕ) := by positivity
      have hle : ((k + N : ℕ) : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [inv_sub_inv hp1.ne' hp2.ne',
        show ((k + N + 1 : ℕ) : ℝ) - ((k + N : ℕ) : ℝ) = 1 by push_cast; ring,
        one_div, inv_le_inv₀ (sq_pos_of_pos hp2) (mul_pos hp1 hp2)]
      nlinarith
    calc
      _ ≤ ∑' k : ℕ, (((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹) :=
        ((summable_nat_add_iff (N + 1)).mpr hnat_sq).tsum_le_tsum hpt hpos_tele
      _ ≤ (N : ℝ)⁻¹ := by
        refine hpos_tele.tsum_le_of_sum_range_le fun K ↦ ?_
        have htel : ∑ k ∈ Finset.range K, (((k + N : ℕ) : ℝ)⁻¹ -
            ((k + N + 1 : ℕ) : ℝ)⁻¹) = (N : ℝ)⁻¹ - ((K + N : ℕ) : ℝ)⁻¹ := by
          induction K with
          | zero => simp
          | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        rw [htel]; linarith [inv_nonneg.mpr (Nat.cast_nonneg (K + N) : (0 : ℝ) ≤ _)]
  let f : ℤ → ℝ := fun m ↦ if m ∈ SN then 0 else ((m : ℝ) ^ 2)⁻¹
  have hf_sum : Summable f :=
    ((Real.summable_one_div_int_pow.mpr one_lt_two).congr fun m ↦ one_div _).of_nonneg_of_le
      (fun m ↦ by dsimp only [f]; split_ifs <;> positivity)
      (fun m ↦ by dsimp only [f]; split_ifs <;> [positivity; exact le_rfl])
  have hsub_eq : (∑' m : ↑(SN : Set ℤ)ᶜ, ((m : ℝ) ^ 2)⁻¹) = ∑' m : ℤ, f m := by
    rw [tsum_subtype (s := (SN : Set ℤ)ᶜ) (f := fun m : ℤ ↦ ((m : ℝ) ^ 2)⁻¹)]
    refine tsum_congr fun m ↦ ?_
    dsimp only [f]; by_cases hm : m ∈ SN <;> simp [hm]
  have hfeven : Function.Even f := fun m ↦ by
    dsimp only [f, SN]
    have hiff : (-(N : ℤ) ≤ -m ∧ -m ≤ N) ↔ (-(N : ℤ) ≤ m ∧ m ≤ N) := by omega
    simp only [Finset.mem_Icc, hiff, Int.cast_neg, neg_sq]
  have hf0 : f 0 = 0 := by dsimp [f, SN]; simp
  have hpos_sum : Summable (fun k : ℕ ↦ f (k + 1 : ℕ)) :=
    (hf_sum.comp_injective Nat.cast_injective).comp_injective Nat.succ_injective
  have hf_int : ∑' m : ℤ, f m = 2 * ∑' k : ℕ, f (k + N + 1 : ℕ) := by
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hfeven hf_sum, hf0, zero_add, two_nsmul, ← two_mul]
    congr 1
    let e : ℕ ≃ ℕ+ := ⟨Nat.succPNat, fun k ↦ k.1 - 1,
      fun n ↦ Nat.add_sub_cancel n 1, fun k ↦ Subtype.ext (Nat.sub_add_cancel k.2)⟩
    rw [← e.tsum_eq]
    have heq1 : (∑' k : ℕ, f (e k : ℤ)) = ∑' k : ℕ, f (k + 1 : ℕ) :=
      tsum_congr fun k ↦ by dsimp only [e]; rfl
    rw [heq1, ← hpos_sum.sum_add_tsum_nat_add N]
    have hz : ∑ k ∈ Finset.range N, f (k + 1 : ℕ) = 0 := Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk
      have hmem : (k : ℤ) + 1 ∈ SN := Finset.mem_Icc.mpr (by omega)
      dsimp only [f]; rw [Nat.cast_add, Nat.cast_one]; simp [hmem]
    rw [hz, zero_add]
  have hf_tail_le : ∑' k : ℕ, f (k + N + 1 : ℕ) ≤ (N : ℝ)⁻¹ := by
    calc
      _ = ∑' k : ℕ, (((k + N + 1 : ℕ) : ℝ) ^ 2)⁻¹ := tsum_congr fun k ↦ by
        dsimp only [f, SN]; simp
      _ ≤ (N : ℝ)⁻¹ := htele_le
  calc
    _ = (2 * Real.pi)⁻¹ ^ 2 * ∑' m : ↑(SN : Set ℤ)ᶜ, ((m : ℝ) ^ 2)⁻¹ := by
      rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
      rw [inv_pow, mul_pow, mul_pow, sq_abs, mul_inv]; ring
    _ = (2 * Real.pi)⁻¹ ^ 2 * ∑' m : ℤ, f m := by rw [hsub_eq]
    _ = (2 * Real.pi)⁻¹ ^ 2 * (2 * ∑' k : ℕ, f (k + N + 1 : ℕ)) := by rw [hf_int]
    _ ≤ (2 * Real.pi)⁻¹ ^ 2 * (2 * (N : ℝ)⁻¹) := by gcongr
    _ = (2 * Real.pi)⁻¹ ^ 2 * (2 / (N : ℝ)) := by rw [div_eq_mul_inv]

private lemma coeff_tail_tsum_le {G : TauCeti.CircleSobolev 1 ℂ} {t M : ℝ}
    (ht : 1 ≤ |t|) (hM : 0 ≤ M)
    (hH1_sq : ∑' m : ℤ, (2 * Real.pi * (m : ℝ)) ^ 2 * ‖G.coeff m‖ ^ 2 = (|t| * M) ^ 2) :
    let N : ℕ := Nat.floor |t|
    let SN := Finset.Icc (-(N : ℤ)) N
    ∑' m : ↑(SN : Set ℤ)ᶜ, ‖G.coeff m‖ ≤ (M / Real.pi) * Real.sqrt |t| := by
  intro N SN
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast ht)
  have hN2 : |t| ≤ 2 * (N : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    linarith [Nat.lt_floor_add_one |t|]
  have hinv_sum : Summable (fun m : ↑(SN : Set ℤ)ᶜ ↦ ((2 * Real.pi * |(m : ℝ)|)⁻¹) ^ 2) := by
    have hs : Summable (fun m : ℤ ↦ ((2 * Real.pi) ^ 2)⁻¹ * ((m : ℝ) ^ 2)⁻¹) :=
      (Real.summable_one_div_int_pow.mpr one_lt_two |>.congr fun m ↦ one_div _).mul_left _
    exact (hs.subtype _).congr fun m ↦ by
      dsimp only [Function.comp_def]; rw [inv_pow, mul_pow, mul_pow, sq_abs, mul_inv]; ring
  have hder_sum_all : Summable (fun m : ℤ ↦ (2 * Real.pi * (m : ℝ)) ^ 2 * ‖G.coeff m‖ ^ 2) := by
    have hs := (TauCeti.CircleSobolev.hasSum_norm_sq
      (TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) G)).summable
    refine hs.congr fun m ↦ ?_
    rw [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul,
      TauCeti.CircleSobolev.coeff_derivative]
    simp only [Complex.ofReal_one, div_one, smul_eq_mul, norm_mul, mul_pow, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_intCast, sq_abs]
  have hder_sum : Summable (fun m : ↑(SN : Set ℤ)ᶜ ↦
      (2 * Real.pi * |(m : ℝ)| * ‖G.coeff m‖) ^ 2) :=
    (hder_sum_all.subtype _).congr fun m ↦ by
      dsimp only [Function.comp_def]; simp only [mul_pow, sq_abs]
  have hcs := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (fun m : ↑(SN : Set ℤ)ᶜ ↦ inv_nonneg.mpr (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le)
      (abs_nonneg _)))
    (fun m : ↑(SN : Set ℤ)ᶜ ↦ mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le)
      (abs_nonneg _)) (norm_nonneg _))
    (hinv_sum.congr fun m ↦ (Real.rpow_two _).symm)
    (hder_sum.congr fun m ↦ (Real.rpow_two _).symm)
  simp only [Real.rpow_two] at hcs
  have hlhs_eq : (∑' m : ↑(SN : Set ℤ)ᶜ, (2 * Real.pi * |(m : ℝ)|)⁻¹ *
      (2 * Real.pi * |(m : ℝ)| * ‖G.coeff m‖)) = ∑' m : ↑(SN : Set ℤ)ᶜ, ‖G.coeff m‖ := by
    refine tsum_congr fun ⟨m, hm⟩ ↦ ?_
    have hm0 : (m : ℝ) ≠ 0 := by
      have : m ∉ SN := hm
      simp only [SN, Finset.mem_Icc, not_and, not_le] at this
      exact Int.cast_ne_zero.mpr (by omega)
    field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hm0]
  rw [hlhs_eq] at hcs
  have htail_inv := inv_sq_tail_tsum_le hN1
  have hder_bd : (∑' m : ↑(SN : Set ℤ)ᶜ, (2 * Real.pi * |(m : ℝ)| * ‖G.coeff m‖) ^ 2) ≤
      (|t| * M) ^ 2 := by
    rw [← hH1_sq]
    have hcongr : (∑' m : ↑(SN : Set ℤ)ᶜ, (2 * Real.pi * |(m : ℝ)| * ‖G.coeff m‖) ^ 2) =
        ∑' m : ℤ, ((SN : Set ℤ)ᶜ).indicator
          (fun m : ℤ ↦ (2 * Real.pi * (m : ℝ)) ^ 2 * ‖G.coeff m‖ ^ 2) m := by
      rw [← tsum_subtype ((SN : Set ℤ)ᶜ)]
      exact tsum_congr fun m ↦ by simp only [mul_pow, sq_abs]
    rw [hcongr]
    exact (hder_sum_all.indicator _).tsum_le_tsum
      (fun m ↦ Set.indicator_le_self' (fun _ _ ↦ by positivity) m) hder_sum_all
  have hinv_sqrt : (∑' m : ↑(SN : Set ℤ)ᶜ, ((2 * Real.pi * |(m : ℝ)|)⁻¹) ^ 2) ^ (1 / 2 : ℝ) ≤
      (2 * Real.pi)⁻¹ * (2 / Real.sqrt |t|) := by
    have hN_real : (0 : ℝ) < N := by exact_mod_cast hN1
    have h2N : 2 / (N : ℝ) ≤ 4 / |t| := by rw [div_le_div_iff₀ hN_real (by positivity)]; linarith
    have hbd1 : (∑' m : ↑(SN : Set ℤ)ᶜ, ((2 * Real.pi * |(m : ℝ)|)⁻¹) ^ 2) ≤
        ((2 * Real.pi)⁻¹ * (2 / Real.sqrt |t|)) ^ 2 := by
      calc
        _ ≤ (2 * Real.pi)⁻¹ ^ 2 * (2 / (N : ℝ)) := htail_inv
        _ ≤ (2 * Real.pi)⁻¹ ^ 2 * (4 / |t|) := by gcongr
        _ = ((2 * Real.pi)⁻¹ * (2 / Real.sqrt |t|)) ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt (abs_nonneg t)]; norm_num
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨by positivity, hbd1⟩
  have hder_sqrt : (∑' m : ↑(SN : Set ℤ)ᶜ,
      (2 * Real.pi * |(m : ℝ)| * ‖G.coeff m‖) ^ 2) ^ (1 / 2 : ℝ) ≤ |t| * M := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨by positivity, hder_bd⟩
  have hcs' : ∑' m : ↑(SN : Set ℤ)ᶜ, ‖G.coeff m‖ ≤
      ((2 * Real.pi)⁻¹ * (2 / Real.sqrt |t|)) * (|t| * M) := by
    have hder_nn : 0 ≤ (∑' m : ↑(SN : Set ℤ)ᶜ,
        (2 * Real.pi * |(m : ℝ)| * ‖G.coeff m‖) ^ 2) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) _
    exact hcs.trans (mul_le_mul hinv_sqrt hder_sqrt hder_nn (by positivity))
  refine hcs'.trans_eq ?_
  have hsq : |t| = Real.sqrt |t| * Real.sqrt |t| := (Real.mul_self_sqrt (abs_nonneg t)).symm
  have hsr : Real.sqrt |t| ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc ((2 * Real.pi)⁻¹ * (2 / Real.sqrt |t|)) * (|t| * M)
      = ((2 * Real.pi)⁻¹ * (2 / Real.sqrt |t|)) * (Real.sqrt |t| * Real.sqrt |t| * M) := by
        rw [← hsq]
    _ = (M / Real.pi) * Real.sqrt |t| := by field_simp [Real.pi_ne_zero, hsr]

/-- **Lemma 3.6 (`CCrystals.tex:865-875`, Kahane's `W^{1,2}` obstruction)**: if `floquetFun W`
lies in `W^{1,2}(𝕋)`, then dispersion cannot be faster than `t^{-1/2}`. -/
theorem dispersive_lower_bound_of_inW12 (W : CrystalWeights) (hW : W.InW12) :
    ∃ c₀ > 0, ∃ t₀ ≥ (1 : ℝ), ∀ t : ℝ, t₀ ≤ |t| →
      c₀ * |t| ^ (-(1 / 2 : ℝ)) ≤ ‖expOpL1ToLinfty W t‖ := by
  have h12 : Fact ((1 : ℝ) / 2 < 1) := ⟨by norm_num⟩
  obtain ⟨F, hF⟩ := hW
  let M : ℝ := ‖TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) F‖
  let C : ℝ := Real.sqrt 3 + M / Real.pi
  have hC_pos : 0 < C := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by norm_num)) (by positivity)
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, 1, le_rfl, fun t ht ↦ ?_⟩
  let u : TauCeti.CircleSobolev 1 ℂ := (Complex.I * (t : ℂ)) • F
  let G : TauCeti.CircleSobolev 1 ℂ := TauCeti.CircleSobolev.nemytskii Complex.exp u
  have hF_eval (θ : ℝ) :
      TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) F (θ : AddCircle (1 : ℝ)) =
        (floquetFun W θ : ℂ) := by
    rw [TauCeti.CircleSobolev.toContinuousMap_apply, ofReal_floquetFun_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [hF k, fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one, smul_eq_mul, mul_comm]
  have hG_eval (θ : ℝ) :
      TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) G (θ : AddCircle (1 : ℝ)) =
        Complex.exp (Complex.I * (t : ℂ) * (floquetFun W θ : ℂ)) := by
    dsimp [G]; rw [TauCeti.CircleSobolev.toContinuousMap_nemytskii_exp, map_smul,
      ContinuousMap.smul_apply, hF_eval]; ring_nf
  have hG_norm1 (x : AddCircle (1 : ℝ)) :
      ‖TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) G x‖ = 1 := by
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [hG_eval, show Complex.I * (t : ℂ) * (floquetFun W θ : ℂ) =
      ((t * floquetFun W θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hL2_sq : ∑' m : ℤ, ‖G.coeff m‖ ^ 2 = 1 := by
    have hnorm1 : ‖TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) G‖ ^ 2 = 1 := by
      rw [← (TauCeti.CircleSobolev.toLpₗᵢ 1).norm_map,
        TauCeti.CircleSobolev.toLpₗᵢ_inclusion_eq_toLp_toContinuousMap 1 (by norm_num)]
      have hre := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)
        (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 1)) ℂ
          (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) G))
      rw [MeasureTheory.L2.inner_def] at hre
      have hint : ∫ x, ⟪(ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 1)) ℂ
          (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) G)) x,
          (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 1)) ℂ
          (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) G)) x⟫_ℂ
          ∂AddCircle.haarAddCircle = 1 := by
        refine (integral_congr_ae (g := fun _ ↦ (1 : ℂ)) ?_).trans (by simp)
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
          (AddCircle.haarAddCircle (T := 1))
          (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) G)] with x hx
        rw [hx, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hG_norm1 x]; simp
      rw [hre, hint, RCLike.one_re]
    simpa only [TauCeti.CircleSobolev.norm_sq_eq_tsum, mul_zero,
      TauCeti.CircleSobolev.weight_zero_left, one_mul,
      TauCeti.CircleSobolev.coeff_inclusion] using hnorm1
  have hH1_sq : ∑' m : ℤ, (2 * Real.pi * (m : ℝ)) ^ 2 * ‖G.coeff m‖ ^ 2 = (|t| * M) ^ 2 := by
    have hder_norm : ‖TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) G‖ =
        |t| * M := by
      rw [← (TauCeti.CircleSobolev.toLpₗᵢ 1).norm_map]
      dsimp [G]; rw [toLp_deriv_nemytskii_exp h12 u]
      have hae : ∀ᵐ x ∂AddCircle.haarAddCircle, ‖(ContinuousMap.toLp ⊤
          (AddCircle.haarAddCircle (T := 1)) ℂ (TauCeti.CircleSobolev.toContinuousMap 1
            (by norm_num) (TauCeti.CircleSobolev.nemytskii Complex.exp u))) x‖ = 1 := by
        filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ)
          (AddCircle.haarAddCircle (T := 1)) (TauCeti.CircleSobolev.toContinuousMap 1
            (by norm_num) (TauCeti.CircleSobolev.nemytskii Complex.exp u))] with x hx
        rw [hx]; exact hG_norm1 x
      rw [MeasureTheory.Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hae,
        (TauCeti.CircleSobolev.toLpₗᵢ 1).norm_map]
      dsimp [u]; rw [map_smul, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    have hparse := TauCeti.CircleSobolev.norm_sq_eq_tsum
      (TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) G)
    rw [hder_norm] at hparse; rw [hparse]
    refine tsum_congr fun m ↦ ?_
    rw [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul,
      TauCeti.CircleSobolev.coeff_derivative]
    simp only [Complex.ofReal_one, div_one, smul_eq_mul, norm_mul, mul_pow, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_intCast, sq_abs]
  have hcoeff_le (m : ℤ) : ‖G.coeff m‖ ≤ ‖expOpL1ToLinfty W t‖ := by
    have hfc := TauCeti.CircleSobolev.fourierCoeff_toContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 1)
      G m
    rw [← hfc, fourierCoeff_eq_intervalIntegral _ m 0, one_div_one, one_smul, zero_add]
    have hint : (∫ θ in (0 : ℝ)..1, fourier (T := 1) (-m) (θ : AddCircle (1 : ℝ)) •
        TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) G (θ : AddCircle (1 : ℝ))) =
        ∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * (t : ℂ) * (floquetFun W θ : ℂ)) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [smul_eq_mul, fourier_coe_apply, hG_eval]
      simp only [Complex.ofReal_one, div_one]
    rw [hint, opNorm_expOpL1ToLinfty_eq_iSup_pos]
    refine le_ciSup (f := fun k : ℤ ↦ ‖∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * (floquetFun W θ : ℂ))‖) ⟨1, ?_⟩ (-m)
    rintro _ ⟨k, rfl⟩
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) fun θ _ ↦ ?_).trans_eq
      (by simp)
    rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (θ : ℂ) =
      ((2 * Real.pi * (k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul,
      show Complex.I * (t : ℂ) * (floquetFun W θ : ℂ) =
        ((t * floquetFun W θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  let N : ℕ := Nat.floor |t|
  let SN := Finset.Icc (-(N : ℤ)) N
  have hG_sum : Summable (fun m : ℤ ↦ ‖G.coeff m‖) :=
    TauCeti.CircleSobolev.summable_norm_coeff (by norm_num) G
  have hl1_bd : ∑' m : ℤ, ‖G.coeff m‖ ≤ C * Real.sqrt |t| := by
    rw [← hG_sum.sum_add_tsum_compl (s := SN)]
    have hlow : ∑ m ∈ SN, ‖G.coeff m‖ ≤ Real.sqrt 3 * Real.sqrt |t| := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq SN (fun _ ↦ (1 : ℝ)) (fun m ↦ ‖G.coeff m‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hcard_nat : SN.card = 2 * N + 1 := by
        dsimp [SN]; rw [Int.card_Icc]; omega
      have hcard : (SN.card : ℝ) ≤ 3 * |t| := by
        rw [hcard_nat]; push_cast
        linarith [Nat.floor_le (abs_nonneg t), ht]
      have hsq_sum : ∑ m ∈ SN, ‖G.coeff m‖ ^ 2 ≤ 1 := by
        refine le_trans ?_ hL2_sq.le
        exact (TauCeti.CircleSobolev.hasSum_norm_sq (TauCeti.CircleSobolev.inclusion
          (by norm_num : (0 : ℝ) ≤ 1) G)).summable.congr (fun m ↦ by
            simp [TauCeti.CircleSobolev.weight_zero_left]) |>.sum_le_tsum SN fun _ _ ↦ sq_nonneg _
      have hsq : (∑ m ∈ SN, ‖G.coeff m‖) ^ 2 ≤ (Real.sqrt 3 * Real.sqrt |t|) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (abs_nonneg t)]
        exact hcs.trans ((mul_le_mul hcard hsq_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by positivity)).trans_eq (mul_one _))
      exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
        two_ne_zero).mp hsq
    have hhigh : ∑' m : ↑(SN : Set ℤ)ᶜ, ‖G.coeff m‖ ≤ (M / Real.pi) * Real.sqrt |t| :=
      coeff_tail_tsum_le ht (norm_nonneg _) hH1_sq
    calc
      ∑ m ∈ SN, ‖G.coeff m‖ + ∑' m : ↑(SN : Set ℤ)ᶜ, ‖G.coeff m‖
          ≤ Real.sqrt 3 * Real.sqrt |t| + (M / Real.pi) * Real.sqrt |t| := add_le_add hlow hhigh
      _ = C * Real.sqrt |t| := by ring
  have h1_le : 1 ≤ ‖expOpL1ToLinfty W t‖ * (C * Real.sqrt |t|) := by
    have hpt_le : ∀ m : ℤ, ‖G.coeff m‖ ^ 2 ≤ ‖expOpL1ToLinfty W t‖ * ‖G.coeff m‖ := fun m ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hcoeff_le m) (norm_nonneg _)
    have hsq_sum : Summable (fun m : ℤ ↦ ‖G.coeff m‖ ^ 2) :=
      (hG_sum.mul_left ‖expOpL1ToLinfty W t‖).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt_le
    calc
      1 = ∑' m : ℤ, ‖G.coeff m‖ ^ 2 := hL2_sq.symm
      _ ≤ ∑' m : ℤ, ‖expOpL1ToLinfty W t‖ * ‖G.coeff m‖ :=
        hsq_sum.tsum_le_tsum hpt_le (hG_sum.mul_left _)
      _ = ‖expOpL1ToLinfty W t‖ * ∑' m : ℤ, ‖G.coeff m‖ := tsum_mul_left
      _ ≤ ‖expOpL1ToLinfty W t‖ * (C * Real.sqrt |t|) :=
        mul_le_mul_of_nonneg_left hl1_bd (norm_nonneg _)
  rw [show (-(1 / 2 : ℝ)) = -(1 / 2) by rfl, Real.rpow_neg (abs_nonneg t), ← Real.sqrt_eq_rpow]
  calc
    C⁻¹ * (Real.sqrt |t|)⁻¹ = 1 / (C * Real.sqrt |t|) := by field_simp [hC_pos.ne']
    _ ≤ ‖expOpL1ToLinfty W t‖ := by rw [div_le_iff₀ (by positivity)]; exact h1_le

/-- Locally finite crystals have `W^{1,2}(𝕋)` Floquet symbol. -/
theorem isLocallyFinite_inW12 (W : CrystalWeights) (hfin : W.IsLocallyFinite) : W.InW12 := by
  rw [CrystalWeights.inW12_iff]
  rw [CrystalWeights.isLocallyFinite_iff] at hfin
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun k hk ↦ ?_
  have hw0 : W.w k = 0 := by simpa using hk
  simp [hw0]

/-- **Lemma 3.6 (`CCrystals.tex:865-875`)**: locally finite crystals cannot disperse faster than
`t^{-1/2}`. -/
theorem dispersive_lower_bound_of_locallyFinite (W : CrystalWeights) (hfin : W.IsLocallyFinite) :
    ∃ c₀ > 0, ∃ t₀ ≥ (1 : ℝ), ∀ t : ℝ, t₀ ≤ |t| →
      c₀ * |t| ^ (-(1 / 2 : ℝ)) ≤ ‖expOpL1ToLinfty W t‖ :=
  dispersive_lower_bound_of_inW12 W (isLocallyFinite_inW12 W hfin)

/-- Non-degenerate joint witness: `CrystalWeights.discreteLaplacian` simultaneously satisfies
`IsNonConstant`, `IsLocallyFinite`, `HasExpDecay`, `InW12`, eventual monotonicity, purely
absolutely continuous spectrum, and the `|t|^{-1/2}` dispersive lower bound. -/
theorem witness_discreteLaplacian_monotone_and_inW12 :
    let W := CrystalWeights.discreteLaplacian
    W.IsNonConstant ∧ W.IsLocallyFinite ∧ W.HasExpDecay ∧ W.InW12 ∧
      (∃ N₀ : ℕ, ∀ n ≥ N₀, W.w (n + 1 : ℕ) ≤ W.w (n : ℕ)) ∧
      (∃ u v : ℝ, u < v ∧ 0 < spectralMeasure W (Set.Ioo u v) ∧
        ((crystalOp W).realSpectralPVM (isSelfAdjoint_crystalOp W)).IsPurelyAbsolutelyContinuousOn
          (Set.Ioo u v)) ∧
      (∃ c₀ > 0, ∃ t₀ ≥ (1 : ℝ), ∀ t : ℝ, t₀ ≤ |t| →
        c₀ * |t| ^ (-(1 / 2 : ℝ)) ≤ ‖expOpL1ToLinfty W t‖) := by
  obtain ⟨hnc, hlf, hexp, hmono⟩ := CrystalWeights.discreteLaplacian_witness
  have hin : CrystalWeights.discreteLaplacian.InW12 :=
    isLocallyFinite_inW12 CrystalWeights.discreteLaplacian hlf
  refine ⟨hnc, hlf, hexp, hin, hmono, ?_, dispersive_lower_bound_of_locallyFinite _ hlf⟩
  exact exists_purelyAC_interval_of_eventually_decreasing
    CrystalWeights.discreteLaplacian hmono hnc

end Papers.arxiv_2608_27326

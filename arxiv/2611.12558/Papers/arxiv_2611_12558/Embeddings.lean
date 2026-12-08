module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Moeller, "Gelfand and sampling
   numbers of weighted Wiener spaces", arXiv:2611.12558 (v1), https://arxiv.org/abs/2611.12558.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12558.Prerequisites.Analysis.Approximation.L2SamplingWidth.SparseFourierSampling
public import Papers.arxiv_2611_12558.Prerequisites.Analysis.FunctionalSpaces.MixedBesov.HyperbolicBlockLq
public import PaperLib.Analysis.FunctionalSpaces.MixedBesov.HyperbolicGelfand
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Papers.arxiv_2611_12558.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Embeddings, Continuous Evaluation, Hyperbolic Crosses, and Widths

This file formalizes weight summability (`summable_omegaWeight_rpow_neg`), the embedding
condition `HasWeightedEmbedding`, the diagonal scaling operator `diagOp`, continuous and `L^q`
embeddings `toCont` / `toLp`, uniform hyperbolic layers and crosses (`hypLayer`, `hypCross`,
`layerCard`, `invLayerIndex`), Gelfand widths `eGelfandWidth`, $s$-function axioms
`IsSFunction`, and trigonometric approximation widths `eBestMTermApprox` / `eBestTrigApprox`
from arXiv:2611.12558v1.
-/

public section

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2611_12558

/-! ### 1. Weight Summability, Embeddings, Diagonal Operator, and Continuous Evaluation -/

private theorem summable_one_add_abs_int_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℤ ↦ (|(k : ℝ)| + 1) ^ (-p)) := by
  have hnat : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p)) := by
    have hs := (Real.summable_nat_rpow_inv.mpr hp).comp_injective Nat.succ_injective
    refine hs.congr fun n ↦ ?_
    simp [Function.comp_apply, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat.congr (fun n ↦ by simp), hnat.congr (fun n ↦ by simp [abs_neg])⟩

/-- Summability of `ω_k ^ (-p)` over `k ∈ ℤ^d` for every `p > 1`. -/
theorem summable_omegaWeight_rpow_neg {d : ℕ} {p : ℝ} (hp : 1 < p) :
    Summable (fun k : Fin d → ℤ ↦ omegaWeight k ^ (-p)) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    let e : (Fin (d + 1) → ℤ) ≃ ℤ × (Fin d → ℤ) :=
      { toFun := fun k ↦ (k 0, fun i ↦ k i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun k ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl rfl }
    have hprod : ((fun k : Fin (d + 1) → ℤ ↦ omegaWeight k ^ (-p)) ∘ e.symm) =
        fun x : ℤ × (Fin d → ℤ) ↦ (|(x.1 : ℝ)| + 1) ^ (-p) * omegaWeight x.2 ^ (-p) := by
      ext ⟨a, b⟩
      simp only [Function.comp_apply, e, omegaWeight_def, Fin.prod_univ_succ]
      exact Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
    rw [← e.symm.summable_iff, hprod]
    exact Summable.mul_of_nonneg (summable_one_add_abs_int_rpow_neg hp) ih
      (fun _ ↦ Real.rpow_nonneg (by positivity) _)
      (fun _ ↦ Real.rpow_nonneg (omegaWeight_nonneg _) _)

/-- Canonical embedding condition between weighted Wiener / sequence spaces:
`(θ ≤ η ∧ 0 ≤ t) ∨ (η < θ ∧ 1/η - 1/θ < t)`. -/
def HasWeightedEmbedding (θ η : ℝ≥0∞) (t : ℝ) : Prop :=
  (θ ≤ η ∧ 0 ≤ t) ∨ (η < θ ∧
    PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ < t)

theorem hasWeightedEmbedding_def (θ η : ℝ≥0∞) (t : ℝ) :
    HasWeightedEmbedding θ η t =
      ((θ ≤ η ∧ 0 ≤ t) ∨ (η < θ ∧
        PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ < t)) :=
  (rfl)

@[simp, grind =] theorem hasWeightedEmbedding_iff (θ η : ℝ≥0∞) (t : ℝ) :
    HasWeightedEmbedding θ η t ↔
      (θ ≤ η ∧ 0 ≤ t) ∨ (η < θ ∧
        PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ < t) :=
  Iff.rfl

private theorem eLpNorm_norm_eq_ofReal_lp {d : ℕ} {p : ℝ≥0∞} (hp0 : 0 < p)
    (y : lp (fun _ : Fin d → ℤ ↦ ℂ) p) :
    eLpNorm (fun k ↦ ‖y k‖) p Measure.count = ENNReal.ofReal ‖y‖ := by
  rcases eq_or_ne p ⊤ with rfl | hptop
  · rw [eLpNorm_exponent_top, eLpNormEssSup_count, lp.norm_eq_ciSup]
    · have hb : BddAbove (Set.range fun k : Fin d → ℤ ↦ ‖y k‖) := (lp.memℓp y).bddAbove
      refine le_antisymm (iSup_le fun k ↦ ?_) ?_
      · rw [Real.eNorm_eq_ofReal (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (le_ciSup hb k)
      · have hle : ENNReal.ofReal (⨆ k, ‖y k‖) ≤ ⨆ k, ENNReal.ofReal ‖y k‖ := by
          rcases eq_or_lt_of_le (Real.iSup_nonneg fun k : Fin d → ℤ ↦ norm_nonneg (y k)) with
              h0 | hpos
          · rw [← h0, ENNReal.ofReal_zero]
            exact bot_le
          · by_contra! hlt
            have hne : (⨆ k, ENNReal.ofReal ‖y k‖) ≠ ⊤ :=
              ne_top_of_lt (hlt.trans_le ENNReal.ofReal_lt_top.le)
            have hlt_real : (⨆ k, ENNReal.ofReal ‖y k‖).toReal < ⨆ k, ‖y k‖ :=
              (ENNReal.ofReal_lt_ofReal_iff hpos).mp (by rwa [ENNReal.ofReal_toReal hne])
            have hleM : (⨆ k, ‖y k‖) ≤ (⨆ k, ENNReal.ofReal ‖y k‖).toReal := ciSup_le fun k ↦
              (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
                ((le_iSup (fun m ↦ ENNReal.ofReal ‖y m‖) k).trans (ENNReal.ofReal_toReal hne).ge)
            linarith
        refine hle.trans (iSup_le fun k ↦ ?_)
        rw [← Real.eNorm_eq_ofReal (norm_nonneg (y k))]
        exact le_iSup (fun m ↦ ‖‖y m‖‖ₑ) k
    · exact (measurable_of_countable _).aestronglyMeasurable
  · have hpt : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hptop
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0.ne' hptop
      (measurable_of_countable _).aestronglyMeasurable, lintegral_count]
    simp_rw [Real.eNorm_eq_ofReal (norm_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpt.le]
    have hsum : Summable (fun k : Fin d → ℤ ↦ ‖y k‖ ^ p.toReal) :=
      ((lp.memℓp y).summable hpt).congr fun _ ↦ rfl
    have hsum_eq : (∑' k : Fin d → ℤ, ENNReal.ofReal (‖y k‖ ^ p.toReal)) =
        ENNReal.ofReal (∑' k : Fin d → ℤ, ‖y k‖ ^ p.toReal) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum).symm
    rw [hsum_eq,
      ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun k ↦ by positivity) (by positivity)]
    congr 1
    exact (lp.norm_eq_tsum_rpow hpt y).symm

private theorem diag_lp_bound {d : ℕ} {t : ℝ} {θ η : ℝ≥0∞} (hθ : 0 < θ) (hη : 0 < η)
    (hEmb : HasWeightedEmbedding θ η t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : (Fin d → ℤ) → ℂ, Memℓp x θ →
      Memℓp (fun k ↦ ((omegaWeight k ^ (-t) : ℝ) : ℂ) * x k) η ∧
        eLpNorm (fun k ↦ omegaWeight k ^ (-t) * ‖x k‖) η Measure.count ≤
          ENNReal.ofReal C * eLpNorm (fun k ↦ ‖x k‖) θ Measure.count := by
  have hnorm_y (x : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
      ‖((omegaWeight k ^ (-t) : ℝ) : ℂ) * x k‖ = omegaWeight k ^ (-t) * ‖x k‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Real.rpow_nonneg (omegaWeight_nonneg k) _)]
  rcases hEmb with ⟨hθη, ht0⟩ | ⟨hηθ, ht⟩
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    have hle_pt (k : Fin d → ℤ) : omegaWeight k ^ (-t) * ‖x k‖ ≤ ‖x k‖ := by
      have hw1 : omegaWeight k ^ (-t) ≤ 1 := by
        rw [Real.rpow_neg (omegaWeight_nonneg k)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (one_le_omegaWeight k) ht0)
      exact mul_le_of_le_one_left (norm_nonneg _) hw1
    have hmem_η : Memℓp (fun k ↦ ((omegaWeight k ^ (-t) : ℝ) : ℂ) * x k) η := by
      refine (hx.of_exponent_ge hθη).norm.mono fun k ↦ ?_
      rw [hnorm_y]
      exact hle_pt k
    refine ⟨hmem_η, ?_⟩
    rw [ENNReal.ofReal_one, one_mul]
    have hx_le : eLpNorm (fun k ↦ omegaWeight k ^ (-t) * ‖x k‖) η Measure.count ≤
        eLpNorm (fun k ↦ ‖x k‖) η Measure.count := by
      refine eLpNorm_mono (measurable_of_countable _).aestronglyMeasurable fun k ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _)
        (norm_nonneg _)), Real.norm_of_nonneg (norm_nonneg _)]
      exact hle_pt k
    refine hx_le.trans ?_
    let xℓ : lp (fun _ : Fin d → ℤ ↦ ℂ) θ := ⟨x, hx⟩
    have hlp_le : ‖(lp.linearMapOfLE ℂ (fun _ : Fin d → ℤ ↦ ℂ) hθη xℓ)‖ ≤ ‖xℓ‖ := by
      rcases eq_or_ne θ ⊤ with rfl | hθtop
      · have : η = ⊤ := top_le_iff.mp hθη
        subst this
        rfl
      · rcases eq_or_ne η ⊤ with rfl | hηtop
        · rw [lp.norm_eq_ciSup]
          exact lp.norm_le_of_forall_le (lp.norm_nonneg' xℓ) fun k ↦ by
            simpa using lp.norm_apply_le_norm hθ.ne' xℓ k
        · have hθpt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
          have hηpt : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
          have hle_real : θ.toReal ≤ η.toReal := ENNReal.toReal_mono hηtop hθη
          exact lp.norm_le_of_tsum_le hηpt (lp.norm_nonneg' xℓ) <| by
            rcases eq_or_lt_of_le (lp.norm_nonneg' xℓ) with hx0 | hxp
            · have hx0' : xℓ = 0 := lp.norm_eq_zero_iff.mp hx0.symm
              simp [hx0', Real.zero_rpow hηpt.ne']
            · have hsum_div : ∑' k : Fin d → ℤ, (‖x k‖ / ‖xℓ‖) ^ η.toReal ≤
                  ∑' k : Fin d → ℤ, (‖x k‖ / ‖xℓ‖) ^ θ.toReal := by
                have hs_th : Summable (fun k : Fin d → ℤ ↦ (‖x k‖ / ‖xℓ‖) ^ θ.toReal) :=
                  (hx.summable hθpt).div_const (‖xℓ‖ ^ θ.toReal) |>.congr fun k ↦ by
                    rw [Real.div_rpow (norm_nonneg _) hxp.le]
                have hpt_le (k : Fin d → ℤ) :
                    (‖x k‖ / ‖xℓ‖) ^ η.toReal ≤ (‖x k‖ / ‖xℓ‖) ^ θ.toReal := by
                  have h1 : ‖x k‖ / ‖xℓ‖ ≤ 1 :=
                    (div_le_one hxp).mpr (lp.norm_apply_le_norm hθ.ne' xℓ k)
                  exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (norm_nonneg _) hxp.le)
                    h1 hθpt.le hle_real
                exact Summable.tsum_le_tsum hpt_le
                  (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt_le hs_th) hs_th
              have heq1 : ∑' k : Fin d → ℤ, (‖x k‖ / ‖xℓ‖) ^ θ.toReal = 1 := by
                simp_rw [Real.div_rpow (norm_nonneg _) hxp.le, div_eq_mul_inv, tsum_mul_right]
                rw [← div_eq_mul_inv, ← lp.norm_rpow_eq_tsum hθpt xℓ,
                  div_self (Real.rpow_pos_of_pos hxp _).ne']
              rw [heq1] at hsum_div
              have hdiv_le : (∑' k : Fin d → ℤ, ‖x k‖ ^ η.toReal) / ‖xℓ‖ ^ η.toReal ≤ 1 := by
                have hmul : (∑' k : Fin d → ℤ, (‖x k‖ / ‖xℓ‖) ^ η.toReal) =
                    (∑' k : Fin d → ℤ, ‖x k‖ ^ η.toReal) / ‖xℓ‖ ^ η.toReal := by
                  simp_rw [Real.div_rpow (norm_nonneg _) hxp.le, div_eq_mul_inv, tsum_mul_right]
                exact hmul ▸ hsum_div
              exact (div_le_one (Real.rpow_pos_of_pos hxp _)).mp hdiv_le
    rw [eLpNorm_norm_eq_ofReal_lp hη ⟨x, hx.of_exponent_ge hθη⟩,
      eLpNorm_norm_eq_ofReal_lp hθ xℓ]
    exact ENNReal.ofReal_le_ofReal hlp_le
  · have hη_ne_top : η ≠ ⊤ := (hηθ.trans_le le_top).ne
    have hηpt : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_ne_top
    rw [PaperLib.NormedSpace.invExponent_of_ne_top hη_ne_top] at ht
    have hdenom_pos : 0 < 1 / η.toReal - PaperLib.NormedSpace.invExponent θ := by
      rcases eq_or_ne θ ⊤ with rfl | hθtop
      · simp [hηpt]
      · rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop]
        have hlt : η.toReal < θ.toReal := (ENNReal.toReal_lt_toReal hη_ne_top hθtop).mpr hηθ
        exact sub_pos.mpr (one_div_lt_one_div_of_lt hηpt hlt)
    have ht_pos : 0 < t := hdenom_pos.trans ht
    set p_exp : ℝ := t / (1 / η.toReal - PaperLib.NormedSpace.invExponent θ)
    have hp_gt_one : 1 < p_exp := (one_lt_div hdenom_pos).mpr ht
    have hsum_w : Summable (fun k : Fin d → ℤ ↦ omegaWeight k ^ (-p_exp)) :=
      summable_omegaWeight_rpow_neg hp_gt_one
    set W : ℝ := ∑' k : Fin d → ℤ, omegaWeight k ^ (-p_exp)
    have hW_pos : 0 < W := hsum_w.tsum_pos (fun k ↦ Real.rpow_nonneg (omegaWeight_nonneg k) _)
      0 (Real.rpow_pos_of_pos (omegaWeight_pos 0) _)
    set C : ℝ := W ^ (1 / η.toReal - PaperLib.NormedSpace.invExponent θ)
    have hC_pos : 0 < C := Real.rpow_pos_of_pos hW_pos _
    refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
    rcases eq_or_ne θ ⊤ with rfl | hθtop
    · rw [PaperLib.NormedSpace.invExponent_top, sub_zero] at ht hdenom_pos
      have hp_eq : p_exp = η.toReal * t := by
        simp only [p_exp, PaperLib.NormedSpace.invExponent_top, sub_zero]
        field_simp
      set M : ℝ := ‖(⟨x, hx⟩ : lp _ ⊤)‖
      have hM_nn : 0 ≤ M := lp.norm_nonneg' _
      have hle_M (k : Fin d → ℤ) : ‖x k‖ ≤ M :=
        lp.norm_apply_le_norm ENNReal.top_ne_zero (⟨x, hx⟩ : lp _ ⊤) k
      have hsum_y : Summable (fun k : Fin d → ℤ ↦
          ‖((omegaWeight k ^ (-t) : ℝ) : ℂ) * x k‖ ^ η.toReal) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
          (hsum_w.mul_left (M ^ η.toReal))
        rw [hnorm_y, Real.mul_rpow (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _),
          ← Real.rpow_mul (omegaWeight_nonneg k), mul_comm (M ^ η.toReal),
          show -t * η.toReal = -p_exp by rw [hp_eq]; ring]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hle_M k) hηpt.le)
          (Real.rpow_nonneg (omegaWeight_nonneg k) _)
      have hmem : Memℓp (fun k ↦ ((omegaWeight k ^ (-t) : ℝ) : ℂ) * x k) η :=
        (memℓp_gen_iff hηpt).mpr hsum_y
      refine ⟨hmem, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hη.ne' hη_ne_top
        (measurable_of_countable _).aestronglyMeasurable, lintegral_count]
      simp_rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg _) _)
        (norm_nonneg _)), ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg _) _) (norm_nonneg _)) hηpt.le]
      have htsum_bound :
          ∑' k : Fin d → ℤ, ENNReal.ofReal ((omegaWeight k ^ (-t) * ‖x k‖) ^ η.toReal) ≤
            ENNReal.ofReal (M ^ η.toReal * W) := by
        have hsum_real : Summable (fun k : Fin d → ℤ ↦ (omegaWeight k ^ (-t) * ‖x k‖) ^ η.toReal) :=
          hsum_y.congr fun k ↦ by rw [hnorm_y]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ Real.rpow_nonneg
          (mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _)) _) hsum_real]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show M ^ η.toReal * W = ∑' k : Fin d → ℤ, M ^ η.toReal * omegaWeight k ^ (-p_exp) by
          rw [tsum_mul_left]]
        refine hsum_real.tsum_le_tsum (fun k ↦ ?_) (hsum_w.mul_left _)
        rw [Real.mul_rpow (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _),
          ← Real.rpow_mul (omegaWeight_nonneg k), show -t * η.toReal = -p_exp by rw [hp_eq]; ring,
          mul_comm (M ^ η.toReal)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hle_M k) hηpt.le)
          (Real.rpow_nonneg (omegaWeight_nonneg k) _)
      have hpow_le := ENNReal.rpow_le_rpow htsum_bound (by positivity : (0 : ℝ) ≤ 1 / η.toReal)
      refine hpow_le.trans ?_
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hM_nn _),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hM_nn _) (by positivity),
        ← Real.rpow_mul hM_nn, mul_one_div_cancel hηpt.ne', Real.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg hW_pos.le (by positivity),
        mul_comm (ENNReal.ofReal M)]
      have heLp_M : ENNReal.ofReal M ≤ eLpNorm (fun k ↦ ‖x k‖) ⊤ Measure.count := by
        rw [eLpNorm_norm_eq_ofReal_lp (by simp) (⟨x, hx⟩ : lp _ ⊤)]
      refine mul_le_mul_of_nonneg_left heLp_M (by positivity) |>.trans_eq ?_
      simp [C, PaperLib.NormedSpace.invExponent_top]
    · have hθpt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
      have hlt_real : η.toReal < θ.toReal := (ENNReal.toReal_lt_toReal hη_ne_top hθtop).mpr hηθ
      rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop] at ht hdenom_pos
      set p₁ : ℝ := θ.toReal / η.toReal
      set q₁ : ℝ := θ.toReal / (θ.toReal - η.toReal)
      have hpq : p₁.HolderConjugate q₁ := by
        refine ⟨?_, div_pos hθpt hηpt, div_pos hθpt (sub_pos.mpr hlt_real)⟩
        simp only [p₁, q₁, inv_div]
        field_simp
        ring
      have hp_eq : p_exp = q₁ * (t * η.toReal) := by
        simp only [p_exp, PaperLib.NormedSpace.invExponent_of_ne_top hθtop, q₁]
        field_simp
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count hpq
        (measurable_of_countable fun k : Fin d → ℤ ↦ ENNReal.ofReal (‖x k‖ ^ η.toReal)).aemeasurable
        (measurable_of_countable fun k : Fin d → ℤ ↦
          ENNReal.ofReal (omegaWeight k ^ (-t * η.toReal))).aemeasurable
      simp_rw [lintegral_count, Pi.mul_apply] at hhold
      have hterm1 (k : Fin d → ℤ) :
          ENNReal.ofReal (‖x k‖ ^ η.toReal) ^ p₁ = ENNReal.ofReal (‖x k‖ ^ θ.toReal) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hpq.pos.le,
          ← Real.rpow_mul (norm_nonneg _), show η.toReal * p₁ = θ.toReal by
            simp only [p₁]; field_simp]
      have hterm2 (k : Fin d → ℤ) :
          ENNReal.ofReal (omegaWeight k ^ (-t * η.toReal)) ^ q₁ =
            ENNReal.ofReal (omegaWeight k ^ (-p_exp)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _)
          hpq.symm.pos.le, ← Real.rpow_mul (omegaWeight_nonneg k),
          show (-t * η.toReal) * q₁ = -p_exp by rw [hp_eq]; ring]
      have hLHS_eq :
          ∑' k : Fin d → ℤ, ENNReal.ofReal (‖x k‖ ^ η.toReal) *
              ENNReal.ofReal (omegaWeight k ^ (-t * η.toReal)) =
            ∑' k : Fin d → ℤ, ENNReal.ofReal ((omegaWeight k ^ (-t) * ‖x k‖) ^ η.toReal) := by
        refine tsum_congr fun k ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), mul_comm,
          Real.mul_rpow (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _),
          ← Real.rpow_mul (omegaWeight_nonneg k), neg_mul]
      rw [hLHS_eq] at hhold
      simp_rw [hterm1, hterm2] at hhold
      have hsum_x : Summable (fun k : Fin d → ℤ ↦ ‖x k‖ ^ θ.toReal) := hx.summable hθpt
      have hsum1_eq : ∑' k : Fin d → ℤ, ENNReal.ofReal (‖x k‖ ^ θ.toReal) =
          ENNReal.ofReal (∑' k : Fin d → ℤ, ‖x k‖ ^ θ.toReal) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_x).symm
      have hsum2_eq : ∑' k : Fin d → ℤ, ENNReal.ofReal (omegaWeight k ^ (-p_exp)) =
          ENNReal.ofReal W :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ Real.rpow_nonneg (omegaWeight_nonneg k) _)
          hsum_w).symm
      rw [hsum1_eq, hsum2_eq] at hhold
      have hfin_tsum :
          ∑' k : Fin d → ℤ, ENNReal.ofReal ((omegaWeight k ^ (-t) * ‖x k‖) ^ η.toReal) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)) hhold
      have hsum_y : Summable (fun k : Fin d → ℤ ↦
          ‖((omegaWeight k ^ (-t) : ℝ) : ℂ) * x k‖ ^ η.toReal) :=
        (ENNReal.summable_toReal hfin_tsum).congr fun k ↦ by
          rw [hnorm_y, ENNReal.toReal_ofReal (Real.rpow_nonneg
            (mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _)) _)]
      refine ⟨(memℓp_gen_iff hηpt).mpr hsum_y, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hη.ne' hη_ne_top
        (measurable_of_countable _).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hθ.ne' hθtop
          (measurable_of_countable _).aestronglyMeasurable,
        lintegral_count, lintegral_count]
      simp_rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg _) _)
        (norm_nonneg _)), Real.eNorm_eq_ofReal (norm_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg
          (mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg _) _) (norm_nonneg _)) hηpt.le,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hθpt.le, hsum1_eq]
      have hpow := ENNReal.rpow_le_rpow hhold (by positivity : (0 : ℝ) ≤ 1 / η.toReal)
      refine hpow.trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 / p₁) * (1 / η.toReal) = 1 / θ.toReal by simp only [p₁]; field_simp,
        show (1 / q₁) * (1 / η.toReal) = 1 / η.toReal - 1 / θ.toReal by
          simp only [q₁]; field_simp,
        ENNReal.ofReal_rpow_of_nonneg hW_pos.le (by positivity), mul_comm]
      simp [C, PaperLib.NormedSpace.invExponent_of_ne_top hθtop]

/-- Diagonal scaling operator `D_t : ℓ_θ(ℤ^d) → ℓ_η(ℤ^d)`, `(D_t x)_k = ω_k^{-t} x_k`. -/
def diagOp (d : ℕ) (t : ℝ) {θ η : ℝ≥0∞} (hθ : 0 < θ) (hη : 0 < η)
    (hEmb : HasWeightedEmbedding θ η t) :
    lp (fun _ : Fin d → ℤ ↦ ℂ) θ →ₗ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) η where
  toFun x := ⟨fun k ↦ ((omegaWeight k ^ (-t) : ℝ) : ℂ) * x k,
    ((diag_lp_bound hθ hη hEmb).choose_spec.2 x (lp.memℓp x)).1⟩
  map_add' x y := by
    ext k
    change ((omegaWeight k ^ (-t) : ℝ) : ℂ) * (x k + y k) =
      ((omegaWeight k ^ (-t) : ℝ) : ℂ) * x k + ((omegaWeight k ^ (-t) : ℝ) : ℂ) * y k
    ring
  map_smul' c x := by ext k; simp [mul_left_comm]

@[simp, grind =] theorem diagOp_apply (d : ℕ) (t : ℝ) {θ η : ℝ≥0∞} (hθ : 0 < θ) (hη : 0 < η)
    (hEmb : HasWeightedEmbedding θ η t) (x : lp (fun _ : Fin d → ℤ ↦ ℂ) θ) (k : Fin d → ℤ) :
    diagOp d t hθ hη hEmb x k = ((omegaWeight k ^ (-t) : ℝ) : ℂ) * x k := by
  dsimp [diagOp]

theorem exists_diagOp_bound (d : ℕ) (t : ℝ) {θ η : ℝ≥0∞} (hθ : 0 < θ) (hη : 0 < η)
    (hEmb : HasWeightedEmbedding θ η t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : lp (fun _ : Fin d → ℤ ↦ ℂ) θ,
      ‖diagOp d t hθ hη hEmb x‖ ≤ C * ‖x‖ := by
  obtain ⟨C, hC, hbound⟩ := diag_lp_bound (d := d) hθ hη hEmb
  refine ⟨C, hC, fun x ↦ ?_⟩
  have hb := (hbound x (lp.memℓp x)).2
  have hdy : (fun k : Fin d → ℤ ↦ omegaWeight k ^ (-t) * ‖x k‖) =
      fun k ↦ ‖diagOp d t hθ hη hEmb x k‖ := by
    ext k
    rw [diagOp_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _)]
  rw [hdy, eLpNorm_norm_eq_ofReal_lp hη _, eLpNorm_norm_eq_ofReal_lp hθ x,
    ← ENNReal.ofReal_mul hC.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (lp.norm_nonneg' x))] at hb
  exact hb

theorem wienerWeightedENorm_le_of_embedding {d : ℕ} {r s : ℝ} {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (hEmb : HasWeightedEmbedding θ η (r - s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : UnitAddTorus (Fin d) → ℂ,
      wienerWeightedENorm s η f ≤ ENNReal.ofReal C * wienerWeightedENorm r θ f := by
  obtain ⟨C, hC, hbound⟩ := diag_lp_bound (d := d) (t := r - s) hθ hη hEmb
  refine ⟨C, hC, fun f ↦ ?_⟩
  by_cases hmem : Memℓp (fun k : Fin d → ℤ ↦
      ((omegaWeight k ^ r : ℝ) : ℂ) * UnitAddTorus.mFourierCoeff f k) θ
  · have hstep := (hbound _ hmem).2
    have heq1 : (fun k : Fin d → ℤ ↦ omegaWeight k ^ (-(r - s)) *
        ‖((omegaWeight k ^ r : ℝ) : ℂ) * UnitAddTorus.mFourierCoeff f k‖) =
        fun k ↦ omegaWeight k ^ s * ‖UnitAddTorus.mFourierCoeff f k‖ := by
      ext k
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _),
        ← mul_assoc, ← Real.rpow_add (omegaWeight_pos k), show -(r - s) + r = s by ring]
    have heq2 : (fun k : Fin d → ℤ ↦
        ‖((omegaWeight k ^ r : ℝ) : ℂ) * UnitAddTorus.mFourierCoeff f k‖) =
        fun k ↦ omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f k‖ := by
      ext k
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _)]
    rwa [heq1, heq2, ← wienerWeightedENorm_def, ← wienerWeightedENorm_def] at hstep
  · have htop : wienerWeightedENorm r θ f = ⊤ := by
      by_contra hfin
      apply hmem
      have hnorm (k : Fin d → ℤ) :
          ‖((omegaWeight k ^ r : ℝ) : ℂ) * UnitAddTorus.mFourierCoeff f k‖ =
            omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f k‖ := by
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _)]
      rcases eq_or_ne θ ⊤ with rfl | hθtop
      · rw [memℓp_infty_iff]
        refine ⟨(wienerWeightedENorm r ⊤ f).toReal, ?_⟩
        rintro _ ⟨k, rfl⟩
        dsimp only
        rw [hnorm k]
        have hle : ENNReal.ofReal (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f k‖) ≤
            wienerWeightedENorm r ⊤ f := by
          rw [wienerWeightedENorm_top]
          exact le_iSup (fun m ↦ ENNReal.ofReal (omegaWeight m ^ r *
            ‖UnitAddTorus.mFourierCoeff f m‖)) k
        rw [← ENNReal.ofReal_toReal hfin] at hle
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
      · have hpt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
        rw [memℓp_gen_iff hpt]
        rw [wienerWeightedENorm_of_pos_ne_top r hθ.ne' hθtop] at hfin
        have hsum_ne_top :
            ∑' k : Fin d → ℤ, ENNReal.ofReal
              ((omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f k‖) ^ θ.toReal) ≠ ⊤ := by
          intro ht
          apply hfin
          rw [ht, ENNReal.top_rpow_of_pos (div_pos one_pos hpt)]
        refine (ENNReal.summable_toReal hsum_ne_top).congr fun k ↦ ?_
        rw [hnorm k, ENNReal.toReal_ofReal (Real.rpow_nonneg
          (mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _)) _)]
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top

/-- Canonical inclusion `WeightedWienerSpace d r θ →ₗ[ℂ] WeightedWienerSpace d s η`. -/
def embedSpace (d : ℕ) {r s : ℝ} {θ η : ℝ≥0∞} (hθ : 0 < θ) (hη : 0 < η)
    (hEmb : HasWeightedEmbedding θ η (r - s)) :
    WeightedWienerSpace d r θ →ₗ[ℂ] WeightedWienerSpace d s η where
  toFun f := ⟨f.toLpOne, by
    obtain ⟨C, _, hbound⟩ := wienerWeightedENorm_le_of_embedding (d := d) hθ hη hEmb
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.finite)
      (hbound f.toLpOne)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem embedSpace_apply (d : ℕ) {r s : ℝ} {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (hEmb : HasWeightedEmbedding θ η (r - s))
    (f : WeightedWienerSpace d r θ) :
    (embedSpace d hθ hη hEmb f).toLpOne = f.toLpOne := by
  dsimp [embedSpace]

theorem exists_embedSpace_bound (d : ℕ) {r s : ℝ} {θ η : ℝ≥0∞} (hθ : 0 < θ) (hη : 0 < η)
    (hEmb : HasWeightedEmbedding θ η (r - s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : WeightedWienerSpace d r θ,
      ‖embedSpace d hθ hη hEmb f‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hbound⟩ := wienerWeightedENorm_le_of_embedding (d := d) hθ hη hEmb
  refine ⟨C, hC, fun f ↦ ?_⟩
  rw [WeightedWienerSpace.norm_def, WeightedWienerSpace.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC.le ENNReal.toReal_nonneg) ?_
  rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal f.finite]
  exact hbound f.toLpOne

theorem hasWeightedEmbedding_one_of_posPart_lt {θ : ℝ≥0∞} {r : ℝ}
    (hr : posPart (1 - PaperLib.NormedSpace.invExponent θ) < r) :
    HasWeightedEmbedding θ 1 r := by
  by_cases hθ1 : θ ≤ 1
  · left
    exact ⟨hθ1, (posPart_nonneg _).trans hr.le⟩
  · right
    have hlt : 1 < θ := lt_of_not_ge hθ1
    refine ⟨hlt, ?_⟩
    have hinv1 : PaperLib.NormedSpace.invExponent (1 : ℝ≥0∞) = 1 := by
      rw [PaperLib.NormedSpace.invExponent_of_ne_top ENNReal.one_ne_top, ENNReal.toReal_one,
        div_one]
    rw [hinv1]
    exact (le_posPart _).trans_lt hr

theorem summable_mFourierCoeff_of_mem {d : ℕ} {r : ℝ} {θ : ℝ≥0∞} (hθ : 0 < θ)
    (hEmb : HasWeightedEmbedding θ 1 r) (f : WeightedWienerSpace d r θ) :
    Summable (fun k : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) := by
  have hEmb' : HasWeightedEmbedding θ 1 (r - 0) := by simpa using hEmb
  let g := embedSpace d hθ zero_lt_one hEmb' f
  have hmem := (lp.memℓp (WeightedWienerSpace.coeffMap d 0 zero_lt_one g)).summable
    (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  refine hmem.congr fun k ↦ ?_
  simp [g, embedSpace_apply]

/-- Canonical continuous representative `WeightedWienerSpace d r θ →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ)`
when `HasWeightedEmbedding θ 1 r` (in particular whenever `(1 - 1/θ)_+ < r`). -/
def toCont (d : ℕ) (r : ℝ) {θ : ℝ≥0∞} (hθ : 0 < θ) (hEmb : HasWeightedEmbedding θ 1 r) :
    WeightedWienerSpace d r θ →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ) where
  toFun f :=
    ∑' k : Fin d → ℤ, UnitAddTorus.mFourierCoeff f.toLpOne k • UnitAddTorus.mFourier k
  map_add' f g := by
    have hf := summable_mFourierCoeff_of_mem hθ hEmb f
    have hg := summable_mFourierCoeff_of_mem hθ hEmb g
    have hf' : Summable (fun k : Fin d → ℤ ↦
        UnitAddTorus.mFourierCoeff f.toLpOne k • UnitAddTorus.mFourier k) :=
      Summable.of_norm (hf.congr fun k ↦ by
        rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one])
    have hg' : Summable (fun k : Fin d → ℤ ↦
        UnitAddTorus.mFourierCoeff g.toLpOne k • UnitAddTorus.mFourier k) :=
      Summable.of_norm (hg.congr fun k ↦ by
        rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one])
    rw [← hf'.tsum_add hg']
    refine tsum_congr fun k ↦ ?_
    rw [WeightedWienerSpace.toLpOne_add,
      WeightedWienerSpace.mFourierCoeff_ae_eq (Lp.coeFn_add f.toLpOne g.toLpOne) k,
      UnitAddTorus.mFourierCoeff_add ((Lp.memLp f.toLpOne).integrable le_rfl)
        ((Lp.memLp g.toLpOne).integrable le_rfl),
      add_smul]
  map_smul' c f := by
    have hf := summable_mFourierCoeff_of_mem hθ hEmb f
    have hf' : Summable (fun k : Fin d → ℤ ↦
        UnitAddTorus.mFourierCoeff f.toLpOne k • UnitAddTorus.mFourier k) :=
      Summable.of_norm (hf.congr fun k ↦ by
        rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one])
    simp only [RingHom.id_apply]
    rw [← hf'.tsum_const_smul c]
    refine tsum_congr fun k ↦ ?_
    rw [WeightedWienerSpace.toLpOne_smul,
      WeightedWienerSpace.mFourierCoeff_ae_eq (Lp.coeFn_smul c f.toLpOne) k,
      UnitAddTorus.mFourierCoeff_smul, smul_assoc]

theorem toCont_apply_eq_tsum (d : ℕ) (r : ℝ) {θ : ℝ≥0∞} (hθ : 0 < θ)
    (hEmb : HasWeightedEmbedding θ 1 r) (f : WeightedWienerSpace d r θ)
    (z : UnitAddTorus (Fin d)) :
    toCont d r hθ hEmb f z =
      ∑' k : Fin d → ℤ, UnitAddTorus.mFourierCoeff f.toLpOne k * UnitAddTorus.mFourier k z := by
  have hf := summable_mFourierCoeff_of_mem hθ hEmb f
  have hf' : Summable (fun k : Fin d → ℤ ↦
      UnitAddTorus.mFourierCoeff f.toLpOne k • UnitAddTorus.mFourier k) :=
    Summable.of_norm (hf.congr fun k ↦ by
      rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one])
  change (∑' k : Fin d → ℤ,
    UnitAddTorus.mFourierCoeff f.toLpOne k • UnitAddTorus.mFourier k) z = _
  rw [← ContinuousMap.tsum_apply hf' z]
  simp [smul_eq_mul]

theorem toLp_one_toCont (d : ℕ) (r : ℝ) {θ : ℝ≥0∞} (hθ : 0 < θ)
    (hEmb : HasWeightedEmbedding θ 1 r) (f : WeightedWienerSpace d r θ) :
    ContinuousMap.toLp 1 (volume : Measure (UnitAddTorus (Fin d))) ℂ (toCont d r hθ hEmb f) =
      f.toLpOne := by
  rw [← sub_eq_zero, ← mFourierCoeff_eq_zero_iff]
  intro k
  have hsub : ((ContinuousMap.toLp 1 (volume : Measure (UnitAddTorus (Fin d))) ℂ
      (toCont d r hθ hEmb f) - f.toLpOne : Lp ℂ 1 volume) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
      fun x ↦ toCont d r hθ hEmb f x - (f.toLpOne : _ → ℂ) x := by
    filter_upwards [Lp.coeFn_sub
      (ContinuousMap.toLp 1 (volume : Measure (UnitAddTorus (Fin d))) ℂ (toCont d r hθ hEmb f))
      f.toLpOne, ContinuousMap.coeFn_toLp (p := 1) (μ := volume) (𝕜 := ℂ)
      (toCont d r hθ hEmb f)] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  rw [WeightedWienerSpace.mFourierCoeff_ae_eq hsub k,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hf := summable_mFourierCoeff_of_mem hθ hEmb f
  have hfun : (toCont d r hθ hEmb f : UnitAddTorus (Fin d) → ℂ) =
      fun z ↦ ∑' n : Fin d → ℤ,
        UnitAddTorus.mFourierCoeff f.toLpOne n • UnitAddTorus.mFourier n z := by
    ext z
    rw [toCont_apply_eq_tsum]
    simp [smul_eq_mul]
  have hcoeff_eq : UnitAddTorus.mFourierCoeff (toCont d r hθ hEmb f : UnitAddTorus (Fin d) → ℂ) k =
      UnitAddTorus.mFourierCoeff f.toLpOne k := by
    rw [hfun]
    exact TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hf k
  have hint1 : Integrable (fun x ↦ UnitAddTorus.mFourier (-k) x •
      (toCont d r hθ hEmb f : UnitAddTorus (Fin d) → ℂ) x) volume :=
    ((UnitAddTorus.mFourier (-k)).continuous.mul
      (toCont d r hθ hEmb f).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint2 : Integrable (fun x ↦ UnitAddTorus.mFourier (-k) x • (f.toLpOne : _ → ℂ) x) volume :=
    ((Lp.memLp f.toLpOne).integrable le_rfl).bdd_mul
      (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦
        (ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier (-k)) z).trans_eq
          UnitAddTorus.mFourier_norm)
  have hlin : ∫ x : UnitAddTorus (Fin d),
      UnitAddTorus.mFourier (-k) x • ((toCont d r hθ hEmb f x) - (f.toLpOne : _ → ℂ) x) =
      UnitAddTorus.mFourierCoeff (toCont d r hθ hEmb f : UnitAddTorus (Fin d) → ℂ) k -
        UnitAddTorus.mFourierCoeff f.toLpOne k := by
    simp_rw [smul_sub]
    rw [integral_sub hint1 hint2, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  rw [hlin, hcoeff_eq, sub_self]

theorem exists_toCont_bound (d : ℕ) (r : ℝ) {θ : ℝ≥0∞} (hθ : 0 < θ)
    (hEmb : HasWeightedEmbedding θ 1 r) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : WeightedWienerSpace d r θ, ‖toCont d r hθ hEmb f‖ ≤ C * ‖f‖ := by
  have hEmb' : HasWeightedEmbedding θ 1 (r - 0) := by simpa using hEmb
  obtain ⟨C, hC, hbound⟩ := exists_embedSpace_bound d (r := r) (s := 0) hθ zero_lt_one hEmb'
  refine ⟨C, hC, fun f ↦ ?_⟩
  refine ContinuousMap.norm_le _ (mul_nonneg hC.le ENNReal.toReal_nonneg) |>.2 fun z ↦ ?_
  have hf := summable_mFourierCoeff_of_mem hθ hEmb f
  rw [toCont_apply_eq_tsum]
  have hsum_z : Summable (fun k : Fin d → ℤ ↦
      ‖UnitAddTorus.mFourierCoeff f.toLpOne k * UnitAddTorus.mFourier k z‖) :=
    hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        ((ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier k) z).trans_eq
          UnitAddTorus.mFourier_norm)
  calc ‖∑' k : Fin d → ℤ, UnitAddTorus.mFourierCoeff f.toLpOne k * UnitAddTorus.mFourier k z‖
      ≤ ∑' k : Fin d → ℤ,
          ‖UnitAddTorus.mFourierCoeff f.toLpOne k * UnitAddTorus.mFourier k z‖ :=
        norm_tsum_le_tsum_norm hsum_z
    _ ≤ ∑' k : Fin d → ℤ, ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ :=
        hsum_z.tsum_le_tsum (fun k ↦ by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            ((ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier k) z).trans_eq
              UnitAddTorus.mFourier_norm))
          hf
    _ = ‖embedSpace d hθ zero_lt_one hEmb' f‖ := by
        rw [← WeightedWienerSpace.norm_coeffMap zero_lt_one, lp.norm_eq_tsum_rpow (by simp)]
        simp [embedSpace_apply]
    _ ≤ C * ‖f‖ := hbound f

/-- Canonical embedding `WeightedWienerSpace d r θ →ₗ[ℂ] Lp ℂ q volume` when `1 ≤ q` and
`HasWeightedEmbedding θ 1 r`. -/
def toLp (d : ℕ) (r : ℝ) {θ q : ℝ≥0∞} (hθ : 0 < θ) [Fact (1 ≤ q)]
    (hEmb : HasWeightedEmbedding θ 1 r) :
    WeightedWienerSpace d r θ →ₗ[ℂ] Lp ℂ q (volume : Measure (UnitAddTorus (Fin d))) :=
  (ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ).toLinearMap.comp
    (toCont d r hθ hEmb)

@[simp, grind =] theorem toLp_apply (d : ℕ) (r : ℝ) {θ q : ℝ≥0∞} (hθ : 0 < θ) [Fact (1 ≤ q)]
    (hEmb : HasWeightedEmbedding θ 1 r) (f : WeightedWienerSpace d r θ) :
    toLp d r hθ hEmb f = ContinuousMap.toLp q volume ℂ (toCont d r hθ hEmb f) := by
  dsimp [toLp]

/-! ### 2. Uniform Hyperbolic Layers, Crosses, and Width Definitions -/

/-- Uniform hyperbolic layer `hyp_j ⊂ ℤ^d`: union of dyadic boxes `I_m` with `‖m‖₁ = j`. -/
def hypLayer (d j : ℕ) : Finset (Fin d → ℤ) :=
  ((PaperLib.UnitAddTorus.cubeFinset d j).filter fun m ↦ UnitAddTorus.dyadicIndexNorm m = j).biUnion
    UnitAddTorus.dyadicIntBox

theorem hypLayer_def (d j : ℕ) :
    hypLayer d j =
      ((PaperLib.UnitAddTorus.cubeFinset d j).filter fun m ↦ UnitAddTorus.dyadicIndexNorm m =
        j).biUnion
        UnitAddTorus.dyadicIntBox := (rfl)

@[simp, grind =] theorem mem_hypLayer {d j : ℕ} {k : Fin d → ℤ} :
    k ∈ hypLayer d j ↔
      ∃ m : Fin d → ℤ, UnitAddTorus.dyadicIndexNorm m = j ∧ k ∈ UnitAddTorus.dyadicIntBox m := by
  rw [hypLayer_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨m, hm, hk⟩
    rw [Finset.mem_filter] at hm
    exact ⟨m, hm.2, hk⟩
  · rintro ⟨m, hm, hk⟩
    refine ⟨m, Finset.mem_filter.mpr ⟨PaperLib.UnitAddTorus.mem_cubeFinset.mpr fun i ↦ ?_, hm⟩, hk⟩
    have hle : (m i).natAbs ≤ UnitAddTorus.dyadicIndexNorm m := by
      rw [UnitAddTorus.dyadicIndexNorm_def]
      exact Finset.single_le_sum (f := fun j ↦ (m j).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    rw [hm] at hle
    omega

/-- Full hyperbolic cross `hyp^M = ⋃_{j = 0}^M hyp_j ⊂ ℤ^d`. -/
def hypCross (d M : ℕ) : Finset (Fin d → ℤ) :=
  (Finset.range (M + 1)).biUnion (hypLayer d)

theorem hypCross_def (d M : ℕ) :
    hypCross d M = (Finset.range (M + 1)).biUnion (hypLayer d) := (rfl)

@[simp, grind =] theorem mem_hypCross {d M : ℕ} {k : Fin d → ℤ} :
    k ∈ hypCross d M ↔ ∃ j ≤ M, k ∈ hypLayer d j := by
  rw [hypCross_def, Finset.mem_biUnion]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- Exact cardinality formula `C(j) = 2^j * binom(j + d - 1, j)` for `hyp_j`. -/
def layerCard (d j : ℕ) : ℕ :=
  2 ^ j * Nat.choose (j + d - 1) j

theorem layerCard_def (d j : ℕ) :
    layerCard d j = 2 ^ j * Nat.choose (j + d - 1) j := (rfl)

@[simp, grind =] theorem layerCard_apply (d j : ℕ) :
    layerCard d j = 2 ^ j * Nat.choose (j + d - 1) j := (rfl)

/-- Inverse hyperbolic-layer index `L(n) = ⌊n - (d - 1) log_2 n⌋`. -/
def invLayerIndex (d n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n)

theorem invLayerIndex_def (d n : ℕ) :
    invLayerIndex d n = Nat.floor ((n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n) := (rfl)

@[simp, grind =] theorem invLayerIndex_apply (d n : ℕ) :
    invLayerIndex d n = Nat.floor ((n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n) := (rfl)

/-- Extended-valued `m`-th Gelfand width `c_m(X)_Y` of a linear map `ι : X →ₗ[ℂ] Y` using
continuous linear functionals `λ_1, ..., λ_m ∈ X'` and arbitrary recovery `R : ℂ^m → Y`. -/
def eGelfandWidth {X Y : Type*} [AddCommGroup X] [Module ℂ X] [Norm X]
    [AddCommGroup Y] [Module ℂ Y] [Norm Y] (ι : X →ₗ[ℂ] Y) (m : ℕ) : ℝ≥0∞ :=
  ⨅ (L : Fin m → {φ : X →ₗ[ℂ] ℂ // PaperLib.NormedSpace.quasiOpENorm φ < ⊤}) (R : (Fin m → ℂ) → Y),
    ⨆ x : {x : X // ‖x‖ ≤ 1}, ENNReal.ofReal ‖ι x.1 - R (fun j ↦ (L j).1 x.1)‖

theorem eGelfandWidth_def {X Y : Type*} [AddCommGroup X] [Module ℂ X] [Norm X]
    [AddCommGroup Y] [Module ℂ Y] [Norm Y] (ι : X →ₗ[ℂ] Y) (m : ℕ) :
    eGelfandWidth ι m =
      ⨅ (L : Fin m → {φ : X →ₗ[ℂ] ℂ // PaperLib.NormedSpace.quasiOpENorm φ < ⊤}) (R : (Fin m → ℂ) →
        Y),
        ⨆ x : {x : X // ‖x‖ ≤ 1}, ENNReal.ofReal ‖ι x.1 - R (fun j ↦ (L j).1 x.1)‖ := (rfl)

/-- Pietsch `p`-Banach `s`-function axioms (S1)-(S4) on continuous linear operators between
quasi-normed spaces (`p ∈ (0, 1]`). -/
def IsSFunction (p : ℝ)
    (s : ∀ {E F : Type} [AddCommGroup E] [Module ℂ E] [Norm E]
      [AddCommGroup F] [Module ℂ F] [Norm F], (E →ₗ[ℂ] F) → ℕ → ℝ≥0∞) : Prop :=
  (0 < p ∧ p ≤ 1) ∧
  (∀ {E F : Type} [AddCommGroup E] [Module ℂ E] [Norm E]
    [AddCommGroup F] [Module ℂ F] [Norm F] {K_E K_F : ℝ},
    NormedSpace.IsQuasiNorm ℂ E K_E → NormedSpace.IsQuasiNorm ℂ F K_F →
    ∀ (T : E →ₗ[ℂ] F), s T 0 = PaperLib.NormedSpace.quasiOpENorm T ∧ Antitone (s T)) ∧
  (∀ {E F G : Type} [AddCommGroup E] [Module ℂ E] [Norm E]
    [AddCommGroup F] [Module ℂ F] [Norm F] [AddCommGroup G] [Module ℂ G] [Norm G]
    {K_E K_F K_G : ℝ},
    NormedSpace.IsQuasiNorm ℂ E K_E → NormedSpace.IsQuasiNorm ℂ F K_F →
    NormedSpace.IsQuasiNorm ℂ G K_G →
    ∀ (R : F →ₗ[ℂ] G) (S : E →ₗ[ℂ] F) (m₁ m₂ : ℕ),
    PaperLib.NormedSpace.quasiOpENorm R < ⊤ → PaperLib.NormedSpace.quasiOpENorm S < ⊤ →
    s (R.comp S) (m₁ + m₂) ≤ s R m₁ * s S m₂) ∧
  (∀ {E F : Type} [AddCommGroup E] [Module ℂ E] [Norm E]
    [AddCommGroup F] [Module ℂ F] [Norm F] {K_E K_F : ℝ},
    NormedSpace.IsQuasiNorm ℂ E K_E → NormedSpace.IsQuasiNorm ℂ F K_F →
    ∀ (S T : E →ₗ[ℂ] F) (m₁ m₂ : ℕ),
    (∀ x y : F, ‖x + y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p) →
    s (S + T) (m₁ + m₂) ^ p ≤ s S m₁ ^ p + s T m₂ ^ p) ∧
  (∀ {E F : Type} [AddCommGroup E] [Module ℂ E] [Norm E]
    [AddCommGroup F] [Module ℂ F] [Norm F] {K_E K_F : ℝ},
    NormedSpace.IsQuasiNorm ℂ E K_E → NormedSpace.IsQuasiNorm ℂ F K_F →
    ∀ (T : E →ₗ[ℂ] F) (m : ℕ),
    Module.rank ℂ (LinearMap.range T) ≤ m → s T m = 0) ∧
  (∀ m : ℕ, s (LinearMap.id : lp (fun _ : Fin (m + 1) ↦ ℂ) 2 →ₗ[ℂ]
    lp (fun _ : Fin (m + 1) ↦ ℂ) 2) m = 1)

theorem isSFunction_def (p : ℝ)
    (s : ∀ {E F : Type} [AddCommGroup E] [Module ℂ E] [Norm E]
      [AddCommGroup F] [Module ℂ F] [Norm F], (E →ₗ[ℂ] F) → ℕ → ℝ≥0∞) :
    IsSFunction p s =
      ((0 < p ∧ p ≤ 1) ∧
      (∀ {E F : Type} [AddCommGroup E] [Module ℂ E] [Norm E]
        [AddCommGroup F] [Module ℂ F] [Norm F] {K_E K_F : ℝ},
        NormedSpace.IsQuasiNorm ℂ E K_E → NormedSpace.IsQuasiNorm ℂ F K_F →
        ∀ (T : E →ₗ[ℂ] F), s T 0 = PaperLib.NormedSpace.quasiOpENorm T ∧ Antitone (s T)) ∧
      (∀ {E F G : Type} [AddCommGroup E] [Module ℂ E] [Norm E]
        [AddCommGroup F] [Module ℂ F] [Norm F] [AddCommGroup G] [Module ℂ G] [Norm G]
        {K_E K_F K_G : ℝ},
        NormedSpace.IsQuasiNorm ℂ E K_E → NormedSpace.IsQuasiNorm ℂ F K_F →
        NormedSpace.IsQuasiNorm ℂ G K_G →
        ∀ (R : F →ₗ[ℂ] G) (S : E →ₗ[ℂ] F) (m₁ m₂ : ℕ),
        PaperLib.NormedSpace.quasiOpENorm R < ⊤ → PaperLib.NormedSpace.quasiOpENorm S < ⊤ →
        s (R.comp S) (m₁ + m₂) ≤ s R m₁ * s S m₂) ∧
      (∀ {E F : Type} [AddCommGroup E] [Module ℂ E] [Norm E]
        [AddCommGroup F] [Module ℂ F] [Norm F] {K_E K_F : ℝ},
        NormedSpace.IsQuasiNorm ℂ E K_E → NormedSpace.IsQuasiNorm ℂ F K_F →
        ∀ (S T : E →ₗ[ℂ] F) (m₁ m₂ : ℕ),
        (∀ x y : F, ‖x + y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p) →
        s (S + T) (m₁ + m₂) ^ p ≤ s S m₁ ^ p + s T m₂ ^ p) ∧
      (∀ {E F : Type} [AddCommGroup E] [Module ℂ E] [Norm E]
        [AddCommGroup F] [Module ℂ F] [Norm F] {K_E K_F : ℝ},
        NormedSpace.IsQuasiNorm ℂ E K_E → NormedSpace.IsQuasiNorm ℂ F K_F →
        ∀ (T : E →ₗ[ℂ] F) (m : ℕ),
        Module.rank ℂ (LinearMap.range T) ≤ m → s T m = 0) ∧
      (∀ m : ℕ, s (LinearMap.id : lp (fun _ : Fin (m + 1) ↦ ℂ) 2 →ₗ[ℂ]
        lp (fun _ : Fin (m + 1) ↦ ℂ) 2) m = 1)) := (rfl)

/-- Canonical linear map sending a finitely supported coefficient sequence `c : ℤ^d →₀ ℂ` to the
continuous trigonometric polynomial `∑ k ∈ c.support, c k • mFourier k`. -/
def trigToCont (d : ℕ) : ((Fin d → ℤ) →₀ ℂ) →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ) where
  toFun c := c.sum fun k a ↦ a • UnitAddTorus.mFourier (d := Fin d) k
  map_add' c₁ c₂ := Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)
  map_smul' a c := by
    simp only [RingHom.id_apply]
    rw [Finsupp.sum_smul_index' (fun i ↦ zero_smul ℂ (UnitAddTorus.mFourier (d := Fin d) i))]
    simp_rw [smul_assoc]
    exact (Finsupp.smul_sum).symm

@[simp, grind =] theorem trigToCont_apply (d : ℕ) (c : (Fin d → ℤ) →₀ ℂ)
    (x : UnitAddTorus (Fin d)) :
    trigToCont d c x = ∑ k ∈ c.support, c k * UnitAddTorus.mFourier k x := by
  change (c.sum fun k a ↦ a • UnitAddTorus.mFourier (d := Fin d) k) x = _
  simp only [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
    Pi.smul_apply, smul_eq_mul]

theorem mFourierCoeff_trigToCont {d : ℕ} (c : (Fin d → ℤ) →₀ ℂ) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (trigToCont d c : UnitAddTorus (Fin d) → ℂ) k = c k := by
  have hfun : (trigToCont d c : UnitAddTorus (Fin d) → ℂ) =
      fun x ↦ ∑' n : Fin d → ℤ, c n • UnitAddTorus.mFourier n x := by
    ext x
    rw [trigToCont_apply, tsum_eq_sum (s := c.support)]
    · refine Finset.sum_congr rfl fun n _ ↦ by simp [smul_eq_mul]
    · intro n hn
      simp [Finsupp.notMem_support_iff.mp hn]
  rw [hfun]
  have hsum : Summable (fun n : Fin d → ℤ ↦ ‖c n‖) :=
    summable_of_ne_finset_zero (s := c.support) fun n hn ↦ by
      simp [Finsupp.notMem_support_iff.mp hn]
  exact TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hsum k

/-- Canonical linear map sending `c : ℤ^d →₀ ℂ` to `Lp ℂ q volume`. -/
def trigToLp (d : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ((Fin d → ℤ) →₀ ℂ) →ₗ[ℂ] Lp ℂ q (volume : Measure (UnitAddTorus (Fin d))) :=
  (ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ).toLinearMap.comp
    (trigToCont d)

@[simp, grind =] theorem trigToLp_apply (d : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (c : (Fin d → ℤ) →₀ ℂ) :
    trigToLp d q c = ContinuousMap.toLp q volume ℂ (trigToCont d c) := by
  dsimp [trigToLp]

/-- Canonical linear map sending `c : ℤ^d →₀ ℂ` to `WeightedWienerSpace d s η` (`0 < η ≤ ∞`). -/
def trigToWiener (d : ℕ) (s : ℝ) {η : ℝ≥0∞} (hη : 0 < η) :
    ((Fin d → ℤ) →₀ ℂ) →ₗ[ℂ] WeightedWienerSpace d s η where
  toFun c := ⟨ContinuousMap.toLp 1 (volume : Measure (UnitAddTorus (Fin d))) ℂ (trigToCont d c), by
    have hcoeff (k : Fin d → ℤ) :
        UnitAddTorus.mFourierCoeff
          ((ContinuousMap.toLp 1 (volume : Measure (UnitAddTorus (Fin d))) ℂ
            (trigToCont d c) : Lp ℂ 1 volume) : UnitAddTorus (Fin d) → ℂ) k = c k := by
      rw [WeightedWienerSpace.mFourierCoeff_ae_eq
          (ContinuousMap.coeFn_toLp (p := 1) (μ := volume) (𝕜 := ℂ) (trigToCont d c)),
        mFourierCoeff_trigToCont]
    have hmem : Memℓp (fun k ↦ ((omegaWeight k ^ s : ℝ) : ℂ) * c k) η := by
      have hsupp : (Function.support fun k : Fin d → ℤ ↦
          ((omegaWeight k ^ s : ℝ) : ℂ) * c k).Finite :=
        c.support.finite_toSet.subset fun k hk ↦ by
          simpa [Finsupp.mem_support_iff] using fun hc ↦ hk (by simp [hc])
      exact (memℓp_zero_iff.mpr hsupp).of_exponent_ge (bot_le : 0 ≤ η)
    rcases eq_or_ne η ⊤ with rfl | hηtop
    · rw [wienerWeightedENorm_top]
      obtain ⟨M, hM⟩ := hmem.bddAbove
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M)) (iSup_le fun k ↦ ?_)
      rw [hcoeff k]
      refine ENNReal.ofReal_le_ofReal ?_
      have hnorm : ‖((omegaWeight k ^ s : ℝ) : ℂ) * c k‖ = omegaWeight k ^ s * ‖c k‖ := by
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _)]
      rw [← hnorm]
      exact hM ⟨k, rfl⟩
    · have hpt : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
      rw [wienerWeightedENorm_of_pos_ne_top s hη.ne' hηtop]
      have hsum : Summable (fun k : Fin d → ℤ ↦
          (omegaWeight k ^ s * ‖UnitAddTorus.mFourierCoeff
            ((ContinuousMap.toLp 1 (volume : Measure (UnitAddTorus (Fin d))) ℂ
              (trigToCont d c) : Lp ℂ 1 volume) : UnitAddTorus (Fin d) → ℂ) k‖) ^ η.toReal) := by
        refine (hmem.summable hpt).congr fun k ↦ ?_
        rw [hcoeff k, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _)]
      have hnn (k : Fin d → ℤ) : 0 ≤ (omegaWeight k ^ s * ‖UnitAddTorus.mFourierCoeff
          ((ContinuousMap.toLp 1 (volume : Measure (UnitAddTorus (Fin d))) ℂ
            (trigToCont d c) : Lp ℂ 1 volume) : UnitAddTorus (Fin d) → ℂ) k‖) ^ η.toReal :=
        Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _)
          (norm_nonneg _)) _
      have htsum :
          ∑' k : Fin d → ℤ, ENNReal.ofReal
            ((omegaWeight k ^ s * ‖UnitAddTorus.mFourierCoeff
              ((ContinuousMap.toLp 1 (volume : Measure (UnitAddTorus (Fin d))) ℂ
                (trigToCont d c) : Lp ℂ 1 volume) : UnitAddTorus (Fin d) → ℂ) k‖) ^ η.toReal) =
            ENNReal.ofReal (∑' k : Fin d → ℤ,
              (omegaWeight k ^ s * ‖UnitAddTorus.mFourierCoeff
                ((ContinuousMap.toLp 1 (volume : Measure (UnitAddTorus (Fin d))) ℂ
                  (trigToCont d c) : Lp ℂ 1 volume) : UnitAddTorus (Fin d) → ℂ) k‖) ^ η.toReal) :=
        (ENNReal.ofReal_tsum_of_nonneg hnn hsum).symm
      rw [htsum]
      exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top⟩
  map_add' c₁ c₂ := by ext1; simp [map_add]
  map_smul' a c := by ext1; simp [map_smul]

@[simp, grind =] theorem trigToWiener_toLpOne (d : ℕ) (s : ℝ) {η : ℝ≥0∞} (hη : 0 < η)
    (c : (Fin d → ℤ) →₀ ℂ) :
    (trigToWiener d s hη c).toLpOne =
      ContinuousMap.toLp 1 (volume : Measure (UnitAddTorus (Fin d))) ℂ (trigToCont d c) := by
  dsimp [trigToWiener]

/-- Extended-valued best `m`-term trigonometric approximation width `σ_m(ι : X → Y)`. -/
def eBestMTermApprox {d : ℕ} {X Y : Type*} [AddCommGroup X] [Module ℂ X] [Norm X]
    [AddCommGroup Y] [Module ℂ Y] [Norm Y]
    (ι : X →ₗ[ℂ] Y) (trigToY : ((Fin d → ℤ) →₀ ℂ) →ₗ[ℂ] Y) (m : ℕ) : ℝ≥0∞ :=
  ⨆ f : {f : X // ‖f‖ ≤ 1},
    ⨅ c : {c : (Fin d → ℤ) →₀ ℂ // c.support.card ≤ m},
      ENNReal.ofReal ‖ι f.1 - trigToY c.1‖

theorem eBestMTermApprox_def {d : ℕ} {X Y : Type*} [AddCommGroup X] [Module ℂ X] [Norm X]
    [AddCommGroup Y] [Module ℂ Y] [Norm Y]
    (ι : X →ₗ[ℂ] Y) (trigToY : ((Fin d → ℤ) →₀ ℂ) →ₗ[ℂ] Y) (m : ℕ) :
    eBestMTermApprox ι trigToY m =
      ⨆ f : {f : X // ‖f‖ ≤ 1},
        ⨅ c : {c : (Fin d → ℤ) →₀ ℂ // c.support.card ≤ m},
          ENNReal.ofReal ‖ι f.1 - trigToY c.1‖ := (rfl)

/-- Extended-valued error of best trigonometric approximation `E_Q(ι : X → Y)` with frequencies
supported in `Q ⊂ ℤ^d`. -/
def eBestTrigApprox {d : ℕ} {X Y : Type*} [AddCommGroup X] [Module ℂ X] [Norm X]
    [AddCommGroup Y] [Module ℂ Y] [Norm Y]
    (ι : X →ₗ[ℂ] Y) (trigToY : ((Fin d → ℤ) →₀ ℂ) →ₗ[ℂ] Y)
    (Q : Set (Fin d → ℤ)) : ℝ≥0∞ :=
  ⨆ f : {f : X // ‖f‖ ≤ 1},
    ⨅ c : {c : (Fin d → ℤ) →₀ ℂ // (c.support : Set (Fin d → ℤ)) ⊆ Q},
      ENNReal.ofReal ‖ι f.1 - trigToY c.1‖

theorem eBestTrigApprox_def {d : ℕ} {X Y : Type*} [AddCommGroup X] [Module ℂ X] [Norm X]
    [AddCommGroup Y] [Module ℂ Y] [Norm Y]
    (ι : X →ₗ[ℂ] Y) (trigToY : ((Fin d → ℤ) →₀ ℂ) →ₗ[ℂ] Y)
    (Q : Set (Fin d → ℤ)) :
    eBestTrigApprox ι trigToY Q =
      ⨆ f : {f : X // ‖f‖ ≤ 1},
        ⨅ c : {c : (Fin d → ℤ) →₀ ℂ // (c.support : Set (Fin d → ℤ)) ⊆ Q},
          ENNReal.ofReal ‖ι f.1 - trigToY c.1‖ := (rfl)

end Papers.arxiv_2611_12558

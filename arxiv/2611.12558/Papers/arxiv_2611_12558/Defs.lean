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

public import Papers.arxiv_2611_12558.Prerequisites.Analysis.OperatorIdeal.GelfandBernstein.FiniteSequenceWidths
public import PaperLib.Analysis.NormedSpace.QuasiBanach
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous

/-!
# Core Definitions for Weighted Wiener Spaces and Quasi-Norm Asymptotics

This file defines positive parts, asymptotic order notations (`AsympLe`, `AsympEq`), the sharp
quasi-triangle modulus `quasiNormModulus` on `ℓ_p` (`0 < p ≤ ∞`), the mixed product weight
`omegaWeight`, the weighted Wiener spaces `WeightedWienerSpace d r θ`, and the canonical
isometric embedding `coeffMap` ($A_r : \mathcal{A}^r_\theta \to \ell_\theta(\mathbb{Z}^d)$) from
arXiv:2611.12558v1.
-/

public section

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2611_12558

/-! ### 1. Positive Part, Asymptotics, and Quasi-Norm Modulus for `ℓ_p` -/

/-- Positive part `a₊ = max a 0`. -/
def posPart (a : ℝ) : ℝ := max a 0

theorem posPart_def (a : ℝ) : posPart a = max a 0 := (rfl)
@[simp, grind =] theorem posPart_apply (a : ℝ) : posPart a = max a 0 := (rfl)
theorem posPart_nonneg (a : ℝ) : 0 ≤ posPart a := le_max_right a 0
theorem le_posPart (a : ℝ) : a ≤ posPart a := le_max_left a 0
theorem posPart_of_nonpos {a : ℝ} (ha : a ≤ 0) : posPart a = 0 := max_eq_right ha
theorem posPart_of_nonneg {a : ℝ} (ha : 0 ≤ a) : posPart a = a := max_eq_left ha

/-- Asymptotic domination `a_n ≲ b_n`: there exist `C > 0` and `n₀` with `a n ≤ C * b n`
for all `n ≥ n₀`. -/
def AsympLe (a b : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → a n ≤ C * b n

theorem asympLe_def (a b : ℕ → ℝ) :
    AsympLe a b = (∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → a n ≤ C * b n) := (rfl)

@[simp, grind =] theorem asympLe_iff (a b : ℕ → ℝ) :
    AsympLe a b ↔ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → a n ≤ C * b n := Iff.rfl

theorem AsympLe.refl (a : ℕ → ℝ) : AsympLe a a :=
  ⟨1, zero_lt_one, 0, fun n _ ↦ by rw [one_mul]⟩

theorem AsympLe.trans {a b c : ℕ → ℝ} (hab : AsympLe a b) (hbc : AsympLe b c) : AsympLe a c := by
  obtain ⟨C₁, hC₁, n₁, h₁⟩ := hab
  obtain ⟨C₂, hC₂, n₂, h₂⟩ := hbc
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, max n₁ n₂, fun n hn ↦ ?_⟩
  calc a n ≤ C₁ * b n := h₁ n ((le_max_left n₁ n₂).trans hn)
    _ ≤ C₁ * (C₂ * c n) := mul_le_mul_of_nonneg_left (h₂ n ((le_max_right n₁ n₂).trans hn)) hC₁.le
    _ = (C₁ * C₂) * c n := (mul_assoc _ _ _).symm

theorem AsympLe.of_forall_le {a b : ℕ → ℝ} (h : ∀ n, a n ≤ b n) : AsympLe a b :=
  ⟨1, zero_lt_one, 0, fun n _ ↦ by simpa using h n⟩

theorem AsympLe.const_mul_left {a b : ℕ → ℝ} {C : ℝ} (hC : 0 < C) (h : AsympLe a b) :
    AsympLe (fun n ↦ C * a n) b := by
  obtain ⟨C', hC', n₀, h'⟩ := h
  refine ⟨C * C', mul_pos hC hC', n₀, fun n hn ↦ ?_⟩
  calc C * a n ≤ C * (C' * b n) := mul_le_mul_of_nonneg_left (h' n hn) hC.le
    _ = (C * C') * b n := (mul_assoc _ _ _).symm

theorem AsympLe.add {a₁ a₂ b : ℕ → ℝ} (h₁ : AsympLe a₁ b) (h₂ : AsympLe a₂ b) :
    AsympLe (fun n ↦ a₁ n + a₂ n) b := by
  obtain ⟨C₁, hC₁, n₁, h₁'⟩ := h₁
  obtain ⟨C₂, hC₂, n₂, h₂'⟩ := h₂
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, max n₁ n₂, fun n hn ↦ ?_⟩
  have ha := add_le_add (h₁' n ((le_max_left n₁ n₂).trans hn))
    (h₂' n ((le_max_right n₁ n₂).trans hn))
  linarith

/-- Two-sided asymptotic equivalence `a_n ≍ b_n`. -/
def AsympEq (a b : ℕ → ℝ) : Prop := AsympLe a b ∧ AsympLe b a

theorem asympEq_def (a b : ℕ → ℝ) : AsympEq a b = (AsympLe a b ∧ AsympLe b a) := (rfl)
@[simp, grind =] theorem asympEq_iff (a b : ℕ → ℝ) :
    AsympEq a b ↔ AsympLe a b ∧ AsympLe b a := Iff.rfl

theorem AsympEq.refl (a : ℕ → ℝ) : AsympEq a a := ⟨.refl a, .refl a⟩
theorem AsympEq.symm {a b : ℕ → ℝ} (h : AsympEq a b) : AsympEq b a := ⟨h.2, h.1⟩
theorem AsympEq.trans {a b c : ℕ → ℝ} (hab : AsympEq a b) (hbc : AsympEq b c) : AsympEq a c :=
  ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

/-- Sharp quasi-triangle modulus `K(p)` of `ℓ_p`: `1` for `p ≥ 1`, and `2^(1/p - 1)` for `p < 1`. -/
def quasiNormModulus (p : ℝ≥0∞) : ℝ :=
  if 1 ≤ p then 1 else 2 ^ (1 / p.toReal - 1)

theorem quasiNormModulus_def (p : ℝ≥0∞) :
    quasiNormModulus p = if 1 ≤ p then 1 else 2 ^ (1 / p.toReal - 1) := (rfl)

theorem quasiNormModulus_of_one_le {p : ℝ≥0∞} (hp : 1 ≤ p) : quasiNormModulus p = 1 := by
  simp only [quasiNormModulus_def, hp, ↓reduceIte]

theorem quasiNormModulus_of_lt_one {p : ℝ≥0∞} (hp : p < 1) :
    quasiNormModulus p = 2 ^ (1 / p.toReal - 1) := by
  simp only [quasiNormModulus_def, hp.not_ge, ↓reduceIte]

theorem one_le_quasiNormModulus {p : ℝ≥0∞} (hp : 0 < p) : 1 ≤ quasiNormModulus p := by
  by_cases hp1 : 1 ≤ p
  · rw [quasiNormModulus_of_one_le hp1]
  · have hlt : p < 1 := lt_of_not_ge hp1
    rw [quasiNormModulus_of_lt_one hlt]
    have hpt_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' (hlt.trans ENNReal.one_lt_top).ne
    have hpt_lt : p.toReal < 1 := (ENNReal.toReal_lt_toReal (hlt.trans ENNReal.one_lt_top).ne
      ENNReal.one_ne_top).mpr hlt |>.trans_eq ENNReal.toReal_one
    have hsub : 0 ≤ 1 / p.toReal - 1 := sub_nonneg.mpr (one_le_one_div hpt_pos hpt_lt.le)
    exact Real.one_le_rpow one_le_two hsub

private theorem rpow_add_le_of_nonneg_of_le_one {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (a + b) ^ t ≤ a ^ t + b ^ t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow ht_pos.ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [Real.zero_rpow ht_pos.ne']
  have hab : 0 < a + b := add_pos ha_pos hb_pos
  have ha1 : a / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  have hb1 : b / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  have ha_pow : a / (a + b) ≤ (a / (a + b)) ^ t :=
    Real.self_le_rpow_of_le_one (div_nonneg ha hab.le) ha1 ht1
  have hb_pow : b / (a + b) ≤ (b / (a + b)) ^ t :=
    Real.self_le_rpow_of_le_one (div_nonneg hb hab.le) hb1 ht1
  have hsum : 1 ≤ (a / (a + b)) ^ t + (b / (a + b)) ^ t := by
    calc (1 : ℝ) = a / (a + b) + b / (a + b) := by
          rw [← add_div, div_self hab.ne']
      _ ≤ (a / (a + b)) ^ t + (b / (a + b)) ^ t := add_le_add ha_pow hb_pow
  rw [Real.div_rpow ha hab.le, Real.div_rpow hb hab.le, ← add_div,
    le_div_iff₀ (Real.rpow_pos_of_pos hab t), one_mul] at hsum
  exact hsum

private theorem add_rpow_le_mul_of_one_le {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 1 ≤ q) : (a + b) ^ q ≤ 2 ^ (q - 1) * (a ^ q + b ^ q) := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ q) := convexOn_rpow hq
  have hj := hconv.2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hj
  have hlhs : ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ q = (a + b) ^ q / 2 ^ q := by
    rw [show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring,
      Real.div_rpow (add_nonneg ha hb) zero_le_two]
  have hrhs : (1 / 2 : ℝ) * a ^ q + (1 / 2 : ℝ) * b ^ q = (a ^ q + b ^ q) / 2 := by ring
  rw [hlhs, hrhs] at hj
  have h2q : (0 : ℝ) < 2 ^ q := Real.rpow_pos_of_pos two_pos q
  calc (a + b) ^ q = 2 ^ q * ((a + b) ^ q / 2 ^ q) := by
        rw [mul_div_cancel₀ _ h2q.ne']
    _ ≤ 2 ^ q * ((a ^ q + b ^ q) / 2) := mul_le_mul_of_nonneg_left hj h2q.le
    _ = (2 ^ q * (2 : ℝ) ^ (-1 : ℝ)) * (a ^ q + b ^ q) := by norm_num; ring
    _ = 2 ^ (q - 1) * (a ^ q + b ^ q) := by
        rw [← Real.rpow_add two_pos, ← sub_eq_add_neg]

/-- Every `lp (fun _ : α ↦ ℂ) p` (`0 < p ≤ ∞`) is a `quasiNormModulus p`-quasi-normed space over
`ℂ`. -/
theorem lp_isQuasiNorm (α : Type*) {p : ℝ≥0∞} (hp : 0 < p) :
    NormedSpace.IsQuasiNorm ℂ (lp (fun _ : α ↦ ℂ) p) (quasiNormModulus p) := by
  by_cases hp1 : 1 ≤ p
  · have : Fact (1 ≤ p) := ⟨hp1⟩
    rw [quasiNormModulus_of_one_le hp1]
    exact NormedSpace.IsQuasiNorm.ofNormedSpace ℂ (lp (fun _ : α ↦ ℂ) p)
  · have hlt : p < 1 := lt_of_not_ge hp1
    have hpt_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' (hlt.trans ENNReal.one_lt_top).ne
    have hpt_lt : p.toReal < 1 := (ENNReal.toReal_lt_toReal (hlt.trans ENNReal.one_lt_top).ne
      ENNReal.one_ne_top).mpr hlt |>.trans_eq ENNReal.toReal_one
    refine ⟨one_le_quasiNormModulus hp, lp.norm_nonneg', fun x ↦ lp.norm_eq_zero_iff,
      fun c x ↦ lp.norm_const_smul hp.ne' x, fun x y ↦ ?_⟩
    have hsum_x : Summable (fun i : α ↦ ‖x i‖ ^ p.toReal) := (lp.memℓp x).summable hpt_pos
    have hsum_y : Summable (fun i : α ↦ ‖y i‖ ^ p.toReal) := (lp.memℓp y).summable hpt_pos
    have hsum_xy : Summable (fun i : α ↦ ‖(x + y) i‖ ^ p.toReal) :=
      (lp.memℓp (x + y)).summable hpt_pos
    have hpt_le : ∀ i : α, ‖(x + y) i‖ ^ p.toReal ≤ ‖x i‖ ^ p.toReal + ‖y i‖ ^ p.toReal := by
      intro i
      calc ‖(x + y) i‖ ^ p.toReal ≤ (‖x i‖ + ‖y i‖) ^ p.toReal :=
            Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (x i) (y i)) hpt_pos.le
        _ ≤ ‖x i‖ ^ p.toReal + ‖y i‖ ^ p.toReal :=
            rpow_add_le_of_nonneg_of_le_one (norm_nonneg _) (norm_nonneg _) hpt_pos.le hpt_lt.le
    have htsum_le : ‖x + y‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal := by
      rw [lp.norm_rpow_eq_tsum hpt_pos x, lp.norm_rpow_eq_tsum hpt_pos y,
        lp.norm_rpow_eq_tsum hpt_pos (x + y), ← hsum_x.tsum_add hsum_y]
      exact hsum_xy.tsum_le_tsum hpt_le (hsum_x.add hsum_y)
    have hq : 1 ≤ 1 / p.toReal := one_le_one_div hpt_pos hpt_lt.le
    calc ‖x + y‖ = (‖x + y‖ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul (lp.norm_nonneg' _), mul_one_div_cancel hpt_pos.ne', Real.rpow_one]
      _ ≤ (‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (lp.norm_nonneg' _) _) htsum_le (by positivity)
      _ ≤ 2 ^ (1 / p.toReal - 1) *
            ((‖x‖ ^ p.toReal) ^ (1 / p.toReal) + (‖y‖ ^ p.toReal) ^ (1 / p.toReal)) :=
          add_rpow_le_mul_of_one_le (Real.rpow_nonneg (lp.norm_nonneg' _) _)
            (Real.rpow_nonneg (lp.norm_nonneg' _) _) hq
      _ = quasiNormModulus p * (‖x‖ + ‖y‖) := by
          rw [quasiNormModulus_of_lt_one hlt, ← Real.rpow_mul (lp.norm_nonneg' _),
            ← Real.rpow_mul (lp.norm_nonneg' _), mul_one_div_cancel hpt_pos.ne', Real.rpow_one,
            Real.rpow_one]

/-! ### 2. `L^1` Fourier Uniqueness and Weighted Wiener Spaces `WeightedWienerSpace` -/

/-- The mixed product weight `ω_k = ∏ j, (|k_j| + 1)` on `ℤ^d`. -/
def omegaWeight {d : ℕ} (k : Fin d → ℤ) : ℝ :=
  ∏ j : Fin d, (|(k j : ℝ)| + 1)

theorem omegaWeight_def {d : ℕ} (k : Fin d → ℤ) :
    omegaWeight k = ∏ j : Fin d, (|(k j : ℝ)| + 1) := (rfl)

theorem one_le_omegaWeight {d : ℕ} (k : Fin d → ℤ) : 1 ≤ omegaWeight k := by
  rw [omegaWeight_def]
  refine Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
    (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun j _ ↦ ?_
  linarith [abs_nonneg (k j : ℝ)]

theorem omegaWeight_pos {d : ℕ} (k : Fin d → ℤ) : 0 < omegaWeight k :=
  lt_of_lt_of_le zero_lt_one (one_le_omegaWeight k)

theorem omegaWeight_nonneg {d : ℕ} (k : Fin d → ℤ) : 0 ≤ omegaWeight k :=
  (omegaWeight_pos k).le

@[simp, grind =] theorem omegaWeight_zero (d : ℕ) : omegaWeight (0 : Fin d → ℤ) = 1 := by
  simp [omegaWeight_def]

/-- Extended-valued weighted Wiener norm
`‖f‖_{\mathcal{A}^r_\theta} = ‖k ↦ ω_k^r * ‖f̂(k)‖‖_{ℓ_θ(ℤ^d)} ∈ [0, ∞]`. -/
def wienerWeightedENorm {d : ℕ} (r : ℝ) (θ : ℝ≥0∞)
    (f : UnitAddTorus (Fin d) → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun k : Fin d → ℤ ↦ omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f k‖)
    θ Measure.count

theorem wienerWeightedENorm_def {d : ℕ} (r : ℝ) (θ : ℝ≥0∞)
    (f : UnitAddTorus (Fin d) → ℂ) :
    wienerWeightedENorm r θ f =
      eLpNorm (fun k : Fin d → ℤ ↦ omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f k‖)
        θ Measure.count := (rfl)

@[simp] theorem wienerWeightedENorm_zero {d : ℕ} (r : ℝ) (θ : ℝ≥0∞) :
    wienerWeightedENorm r θ (0 : UnitAddTorus (Fin d) → ℂ) = 0 := by
  rw [wienerWeightedENorm_def]
  have hfn : (fun k : Fin d → ℤ ↦
      omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff (0 : UnitAddTorus (Fin d) → ℂ) k‖) = 0 := by
    ext k
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    simp
  simp [hfn]

theorem wienerWeightedENorm_top {d : ℕ} (r : ℝ) (f : UnitAddTorus (Fin d) → ℂ) :
    wienerWeightedENorm r ⊤ f =
      ⨆ k : Fin d → ℤ,
        ENNReal.ofReal (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f k‖) := by
  rw [wienerWeightedENorm_def, eLpNorm_exponent_top, eLpNormEssSup_count]
  · refine iSup_congr fun k ↦ Real.eNorm_eq_ofReal ?_
    exact mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _)
  · exact (measurable_of_countable _).aestronglyMeasurable

theorem wienerWeightedENorm_of_pos_ne_top {d : ℕ} (r : ℝ) {θ : ℝ≥0∞}
    (hθ0 : θ ≠ 0) (hθtop : θ ≠ ⊤) (f : UnitAddTorus (Fin d) → ℂ) :
    wienerWeightedENorm r θ f =
      (∑' k : Fin d → ℤ, ENNReal.ofReal
        ((omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f k‖) ^ θ.toReal)) ^
        (1 / θ.toReal) := by
  rw [wienerWeightedENorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hθ0 hθtop
    (measurable_of_countable _).aestronglyMeasurable, lintegral_count]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hnn : 0 ≤ omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f k‖ :=
    mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _)
  rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn ENNReal.toReal_nonneg]

theorem wienerWeightedENorm_smul {d : ℕ} (r : ℝ) {θ : ℝ≥0∞} (_hθ : 0 < θ)
    (c : ℂ) (f : UnitAddTorus (Fin d) → ℂ) :
    wienerWeightedENorm r θ (c • f) = ENNReal.ofReal ‖c‖ * wienerWeightedENorm r θ f := by
  have hfn : (fun k : Fin d → ℤ ↦
      omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff (c • f) k‖) =
      ‖c‖ • (fun k : Fin d → ℤ ↦
        omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f k‖) := by
    ext k
    rw [UnitAddTorus.mFourierCoeff_smul, smul_eq_mul, norm_mul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [wienerWeightedENorm_def, hfn, eLpNorm_const_smul]
  simp [wienerWeightedENorm_def]

theorem wienerWeightedENorm_add_le {d : ℕ} (r : ℝ) {θ : ℝ≥0∞} (hθ : 1 ≤ θ)
    {f g : UnitAddTorus (Fin d) → ℂ} (hf : Integrable f volume) (hg : Integrable g volume) :
    wienerWeightedENorm r θ (f + g) ≤
      wienerWeightedENorm r θ f + wienerWeightedENorm r θ g := by
  rw [wienerWeightedENorm_def, wienerWeightedENorm_def, wienerWeightedENorm_def]
  refine (eLpNorm_mono (measurable_of_countable _).aestronglyMeasurable fun k ↦ ?_).trans
    (eLpNorm_add_le hθ)
  have htri : ‖UnitAddTorus.mFourierCoeff (f + g) k‖ ≤
      ‖UnitAddTorus.mFourierCoeff f k‖ + ‖UnitAddTorus.mFourierCoeff g k‖ := by
    rw [UnitAddTorus.mFourierCoeff_add hf hg]
    exact norm_add_le _ _
  have hnn (h : UnitAddTorus (Fin d) → ℂ) :
      0 ≤ omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff h k‖ :=
    mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _)
  rw [Real.norm_of_nonneg (hnn (f + g)), Pi.add_apply,
    Real.norm_of_nonneg (add_nonneg (hnn f) (hnn g))]
  exact (mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (omegaWeight_nonneg k) _)).trans_eq
    (mul_add _ _ _)

theorem wienerWeightedENorm_add_quasi_le {d : ℕ} (r : ℝ) {θ : ℝ≥0∞} (hθ : 0 < θ)
    {f g : UnitAddTorus (Fin d) → ℂ} (hf : Integrable f volume) (hg : Integrable g volume) :
    wienerWeightedENorm r θ (f + g) ≤
      ENNReal.ofReal (quasiNormModulus θ) *
        (wienerWeightedENorm r θ f + wienerWeightedENorm r θ g) := by
  by_cases hθ1 : 1 ≤ θ
  · rw [quasiNormModulus_of_one_le hθ1, ENNReal.ofReal_one, one_mul]
    exact wienerWeightedENorm_add_le r hθ1 hf hg
  · have hlt : θ < 1 := lt_of_not_ge hθ1
    have hpt_pos : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' (hlt.trans ENNReal.one_lt_top).ne
    have hpt_lt : θ.toReal < 1 := (ENNReal.toReal_lt_toReal (hlt.trans ENNReal.one_lt_top).ne
      ENNReal.one_ne_top).mpr hlt |>.trans_eq ENNReal.toReal_one
    rcases eq_or_ne (wienerWeightedENorm r θ f) ⊤ with hf_top | hf_fin
    · have hpos : ENNReal.ofReal (quasiNormModulus θ) ≠ 0 :=
        ENNReal.ofReal_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_quasiNormModulus hθ)) |>.ne'
      simp [hf_top, ENNReal.mul_top hpos]
    rcases eq_or_ne (wienerWeightedENorm r θ g) ⊤ with hg_top | hg_fin
    · have hpos : ENNReal.ofReal (quasiNormModulus θ) ≠ 0 :=
        ENNReal.ofReal_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_quasiNormModulus hθ)) |>.ne'
      simp [hg_top, ENNReal.mul_top hpos]
    have hθtop : θ ≠ ⊤ := (hlt.trans ENNReal.one_lt_top).ne
    rw [wienerWeightedENorm_of_pos_ne_top r hθ.ne' hθtop (f + g),
      wienerWeightedENorm_of_pos_ne_top r hθ.ne' hθtop f,
      wienerWeightedENorm_of_pos_ne_top r hθ.ne' hθtop g]
    have hsum_le :
        ∑' k : Fin d → ℤ, ENNReal.ofReal
          ((omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff (f + g) k‖) ^ θ.toReal) ≤
          (∑' k : Fin d → ℤ, ENNReal.ofReal
            ((omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f k‖) ^ θ.toReal)) +
          (∑' k : Fin d → ℤ, ENNReal.ofReal
            ((omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff g k‖) ^ θ.toReal)) := by
      rw [← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) CompleteLattice.summable
        CompleteLattice.summable
      have htri : ‖UnitAddTorus.mFourierCoeff (f + g) k‖ ≤
          ‖UnitAddTorus.mFourierCoeff f k‖ + ‖UnitAddTorus.mFourierCoeff g k‖ := by
        rw [UnitAddTorus.mFourierCoeff_add hf hg]
        exact norm_add_le _ _
      have hw : 0 ≤ omegaWeight k ^ r := Real.rpow_nonneg (omegaWeight_nonneg k) _
      have h1 : 0 ≤ omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f k‖ :=
        mul_nonneg hw (norm_nonneg _)
      have h2 : 0 ≤ omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff g k‖ :=
        mul_nonneg hw (norm_nonneg _)
      have hrp := (Real.rpow_le_rpow (mul_nonneg hw (norm_nonneg _))
        ((mul_le_mul_of_nonneg_left htri hw).trans_eq (mul_add _ _ _)) hpt_pos.le).trans
        (rpow_add_le_of_nonneg_of_le_one h1 h2 hpt_pos.le hpt_lt.le)
      rw [← ENNReal.ofReal_add (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _)]
      exact ENNReal.ofReal_le_ofReal hrp
    set Sf := ∑' k : Fin d → ℤ, ENNReal.ofReal
      ((omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f k‖) ^ θ.toReal)
    set Sg := ∑' k : Fin d → ℤ, ENNReal.ofReal
      ((omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff g k‖) ^ θ.toReal)
    have hSf_top : Sf ≠ ⊤ := by
      intro htop
      rw [wienerWeightedENorm_of_pos_ne_top r hθ.ne' hθtop f] at hf_fin
      apply hf_fin
      change Sf ^ (1 / θ.toReal) = ⊤
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)]
    have hSg_top : Sg ≠ ⊤ := by
      intro htop
      rw [wienerWeightedENorm_of_pos_ne_top r hθ.ne' hθtop g] at hg_fin
      apply hg_fin
      change Sg ^ (1 / θ.toReal) = ⊤
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)]
    have hSf_pow_top : Sf ^ (1 / θ.toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hSf_top
    have hSg_pow_top : Sg ^ (1 / θ.toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hSg_top
    set af : ℝ := (Sf ^ (1 / θ.toReal)).toReal
    set bg : ℝ := (Sg ^ (1 / θ.toReal)).toReal
    have haf : 0 ≤ af := ENNReal.toReal_nonneg
    have hbg : 0 ≤ bg := ENNReal.toReal_nonneg
    have hA_eq : ENNReal.ofReal af ^ θ.toReal = Sf := by
      rw [ENNReal.ofReal_toReal hSf_pow_top, ← ENNReal.rpow_mul,
        one_div_mul_cancel hpt_pos.ne', ENNReal.rpow_one]
    have hB_eq : ENNReal.ofReal bg ^ θ.toReal = Sg := by
      rw [ENNReal.ofReal_toReal hSg_pow_top, ← ENNReal.rpow_mul,
        one_div_mul_cancel hpt_pos.ne', ENNReal.rpow_one]
    have hsum_real :
        (Sf + Sg) ^ (1 / θ.toReal) ≤
          ENNReal.ofReal (quasiNormModulus θ) * (Sf ^ (1 / θ.toReal) + Sg ^ (1 / θ.toReal)) := by
      have hSfg : Sf + Sg = ENNReal.ofReal (af ^ θ.toReal + bg ^ θ.toReal) := by
        rw [ENNReal.ofReal_add (Real.rpow_nonneg haf _) (Real.rpow_nonneg hbg _),
          ← ENNReal.ofReal_rpow_of_nonneg haf hpt_pos.le,
          ← ENNReal.ofReal_rpow_of_nonneg hbg hpt_pos.le, hA_eq, hB_eq]
      rw [hSfg, ENNReal.ofReal_rpow_of_nonneg
        (add_nonneg (Real.rpow_nonneg haf _) (Real.rpow_nonneg hbg _)) (by positivity)]
      rw [← ENNReal.ofReal_toReal hSf_pow_top, ← ENNReal.ofReal_toReal hSg_pow_top,
        ← ENNReal.ofReal_add haf hbg,
        ← ENNReal.ofReal_mul (le_trans zero_le_one (one_le_quasiNormModulus hθ)),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg
          (le_trans zero_le_one (one_le_quasiNormModulus hθ)) (add_nonneg haf hbg))]
      rw [quasiNormModulus_of_lt_one hlt]
      have hq : 1 ≤ 1 / θ.toReal := one_le_one_div hpt_pos hpt_lt.le
      calc (af ^ θ.toReal + bg ^ θ.toReal) ^ (1 / θ.toReal)
          ≤ 2 ^ (1 / θ.toReal - 1) *
              ((af ^ θ.toReal) ^ (1 / θ.toReal) + (bg ^ θ.toReal) ^ (1 / θ.toReal)) :=
            add_rpow_le_mul_of_one_le (Real.rpow_nonneg haf _) (Real.rpow_nonneg hbg _) hq
        _ = 2 ^ (1 / θ.toReal - 1) * (af + bg) := by
            rw [← Real.rpow_mul haf, ← Real.rpow_mul hbg, mul_one_div_cancel hpt_pos.ne',
              Real.rpow_one, Real.rpow_one]
    exact (ENNReal.rpow_le_rpow hsum_le (by positivity)).trans hsum_real

/-- In `Lp ℂ 1 volume` on `UnitAddTorus (Fin d)`, vanishing of all Fourier coefficients implies
`f = 0`. -/
theorem mFourierCoeff_eq_zero_iff {d : ℕ}
    (f : Lp ℂ 1 (volume : Measure (UnitAddTorus (Fin d)))) :
    (∀ k : Fin d → ℤ, UnitAddTorus.mFourierCoeff f k = 0) ↔ f = 0 := by
  constructor
  · intro hk
    have hf_int : Integrable (f : UnitAddTorus (Fin d) → ℂ) volume :=
      (Lp.memLp f).integrable le_rfl
    have hint_mFourier (k : Fin d → ℤ) :
        ∫ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier k x * f x = 0 := by
      have hcoeff := hk (-k)
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] at hcoeff
      simpa [neg_neg, smul_eq_mul] using hcoeff
    let L : C(UnitAddTorus (Fin d), ℂ) →L[ℂ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun p ↦ ∫ x : UnitAddTorus (Fin d), p x * f x
          map_add' := fun p q ↦ by
            have hp : Integrable (fun x ↦ p x * f x) volume :=
              hf_int.bdd_mul p.continuous.aestronglyMeasurable
                (Filter.Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm p x)
            have hq : Integrable (fun x ↦ q x * f x) volume :=
              hf_int.bdd_mul q.continuous.aestronglyMeasurable
                (Filter.Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm q x)
            simpa [ContinuousMap.add_apply, add_mul] using integral_add hp hq
          map_smul' := fun c p ↦ by
            simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
              RingHom.id_apply]
            exact integral_const_mul c (fun x ↦ p x * f x) }
        (∫ x : UnitAddTorus (Fin d), ‖f x‖)
        (fun p ↦ by
          calc ‖∫ x : UnitAddTorus (Fin d), p x * f x‖
              ≤ ∫ x : UnitAddTorus (Fin d), ‖p x * f x‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ x : UnitAddTorus (Fin d), ‖p‖ * ‖f x‖ := by
                refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                  (hf_int.norm.const_mul ‖p‖) (Filter.Eventually.of_forall fun x ↦ ?_)
                dsimp only
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm p x)
                  (norm_nonneg _)
            _ = (∫ x : UnitAddTorus (Fin d), ‖f x‖) * ‖p‖ := by
                rw [integral_const_mul, mul_comm])
    have hsub :
        Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d))) ≤
          LinearMap.ker (L : C(UnitAddTorus (Fin d), ℂ) →ₗ[ℂ] ℂ) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hint_mFourier k
    have hker :
        (Submodule.span ℂ
          (Set.range (UnitAddTorus.mFourier (d := Fin d)))).topologicalClosure ≤
          LinearMap.ker (L : C(UnitAddTorus (Fin d), ℂ) →ₗ[ℂ] ℂ) :=
      Submodule.topologicalClosure_minimal (h := hsub)
        (ht := isClosed_singleton.preimage L.continuous)
    have hL_top : ∀ p : C(UnitAddTorus (Fin d), ℂ), L p = 0 := by
      intro p
      have hmem : p ∈ (Submodule.span ℂ
          (Set.range (UnitAddTorus.mFourier (d := Fin d)))).topologicalClosure := by
        rw [UnitAddTorus.span_mFourier_closure_eq_top]
        trivial
      exact hker hmem
    have hae : (f : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] 0 := by
      refine hf_int.ae_eq_zero_of_forall_integral_smul_eq_zero fun φ ↦ ?_
      let φC : C(UnitAddTorus (Fin d), ℂ) :=
        ⟨fun x ↦ (φ x : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
      have hzero := hL_top φC
      simpa [L, φC, Complex.real_smul] using hzero
    exact Lp.ext (hae.trans (Lp.coeFn_zero ℂ 1 volume).symm)
  · rintro rfl k
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ 1 (volume : Measure (UnitAddTorus (Fin d)))] with x _
    simp

/-- Weighted Wiener space `A^r_θ(𝕋^d) = {f ∈ L_1(𝕋^d) | ‖f‖_{A^r_θ} < ∞}`. -/
@[ext]
structure WeightedWienerSpace (d : ℕ) (r : ℝ) (θ : ℝ≥0∞) where
  /-- Underlying `L^1(𝕋^d)` equivalence class. -/
  toLpOne : Lp ℂ 1 (volume : Measure (UnitAddTorus (Fin d)))
  /-- Finiteness of the weighted Wiener extended norm. -/
  finite : wienerWeightedENorm r θ toLpOne ≠ ⊤

namespace WeightedWienerSpace

variable {d : ℕ} {r : ℝ} {θ : ℝ≥0∞}

theorem mFourierCoeff_ae_eq {f g : UnitAddTorus (Fin d) → ℂ} (h : f =ᵐ[volume] g)
    (k : Fin d → ℤ) : UnitAddTorus.mFourierCoeff f k = UnitAddTorus.mFourierCoeff g k := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  simp [hx]

theorem wienerWeightedENorm_congr_ae {f g : UnitAddTorus (Fin d) → ℂ} (h : f =ᵐ[volume] g) :
    wienerWeightedENorm r θ f = wienerWeightedENorm r θ g := by
  simp only [wienerWeightedENorm_def]
  congr 1
  ext k
  rw [mFourierCoeff_ae_eq h k]

instance : Zero (WeightedWienerSpace d r θ) :=
  ⟨⟨0, by
    rw [wienerWeightedENorm_congr_ae (Lp.coeFn_zero ℂ 1 volume), wienerWeightedENorm_zero]
    exact ENNReal.zero_ne_top⟩⟩

instance : Neg (WeightedWienerSpace d r θ) :=
  ⟨fun f ↦ ⟨-f.toLpOne, by
    have hneg : ((-f.toLpOne : Lp ℂ 1 volume) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
        (-1 : ℂ) • (f.toLpOne : _ → ℂ) := by
      filter_upwards [Lp.coeFn_neg f.toLpOne] with x hx
      rw [hx]
      simp [Pi.neg_apply]
    rw [wienerWeightedENorm_congr_ae hneg]
    rcases eq_or_ne θ 0 with rfl | hθ0
    · rw [wienerWeightedENorm_def,
        eLpNorm_exponent_zero (measurable_of_countable _).aestronglyMeasurable]
      exact ENNReal.zero_ne_top
    · rw [wienerWeightedENorm_smul r (pos_iff_ne_zero.mpr hθ0)]
      simpa using f.finite⟩⟩

instance : Add (WeightedWienerSpace d r θ) :=
  ⟨fun f g ↦ ⟨f.toLpOne + g.toLpOne, by
    have hadd : ((f.toLpOne + g.toLpOne : Lp ℂ 1 volume) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
        (f.toLpOne : _ → ℂ) + (g.toLpOne : _ → ℂ) := Lp.coeFn_add f.toLpOne g.toLpOne
    rw [wienerWeightedENorm_congr_ae hadd]
    rcases eq_or_ne θ 0 with rfl | hθ0
    · rw [wienerWeightedENorm_def,
        eLpNorm_exponent_zero (measurable_of_countable _).aestronglyMeasurable]
      exact ENNReal.zero_ne_top
    · have hle := wienerWeightedENorm_add_quasi_le r (pos_iff_ne_zero.mpr hθ0)
        ((Lp.memLp f.toLpOne).integrable le_rfl) ((Lp.memLp g.toLpOne).integrable le_rfl)
      exact ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨f.finite, g.finite⟩))
        hle⟩⟩

instance : Sub (WeightedWienerSpace d r θ) :=
  ⟨fun f g ↦ ⟨f.toLpOne - g.toLpOne, by
    have hsub : f.toLpOne - g.toLpOne = f.toLpOne + (-g.toLpOne) := sub_eq_add_neg _ _
    rw [hsub]
    exact (f + (-g)).finite⟩⟩

instance : SMul ℂ (WeightedWienerSpace d r θ) :=
  ⟨fun c f ↦ ⟨c • f.toLpOne, by
    have hsm : ((c • f.toLpOne : Lp ℂ 1 volume) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
        c • (f.toLpOne : _ → ℂ) := Lp.coeFn_smul c f.toLpOne
    rw [wienerWeightedENorm_congr_ae hsm]
    rcases eq_or_ne θ 0 with rfl | hθ0
    · rw [wienerWeightedENorm_def,
        eLpNorm_exponent_zero (measurable_of_countable _).aestronglyMeasurable]
      exact ENNReal.zero_ne_top
    · rw [wienerWeightedENorm_smul r (pos_iff_ne_zero.mpr hθ0)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.finite⟩⟩

@[simp] theorem toLpOne_zero : (0 : WeightedWienerSpace d r θ).toLpOne = 0 := rfl
@[simp] theorem toLpOne_add (f g : WeightedWienerSpace d r θ) :
    (f + g).toLpOne = f.toLpOne + g.toLpOne := rfl
@[simp] theorem toLpOne_neg (f : WeightedWienerSpace d r θ) : (-f).toLpOne = -f.toLpOne := rfl
@[simp] theorem toLpOne_sub (f g : WeightedWienerSpace d r θ) :
    (f - g).toLpOne = f.toLpOne - g.toLpOne := rfl
@[simp] theorem toLpOne_smul (c : ℂ) (f : WeightedWienerSpace d r θ) :
    (c • f).toLpOne = c • f.toLpOne := rfl

instance : AddCommGroup (WeightedWienerSpace d r θ) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := WeightedWienerSpace.ext (add_assoc a.toLpOne b.toLpOne c.toLpOne)
  zero_add a := WeightedWienerSpace.ext (zero_add a.toLpOne)
  add_zero a := WeightedWienerSpace.ext (add_zero a.toLpOne)
  add_comm a b := WeightedWienerSpace.ext (add_comm a.toLpOne b.toLpOne)
  neg_add_cancel a := WeightedWienerSpace.ext (neg_add_cancel a.toLpOne)
  sub_eq_add_neg a b := WeightedWienerSpace.ext (sub_eq_add_neg a.toLpOne b.toLpOne)

instance : Module ℂ (WeightedWienerSpace d r θ) where
  one_smul a := WeightedWienerSpace.ext (one_smul ℂ a.toLpOne)
  mul_smul c₁ c₂ a := WeightedWienerSpace.ext (mul_smul c₁ c₂ a.toLpOne)
  smul_zero c := WeightedWienerSpace.ext (smul_zero c)
  smul_add c a b := WeightedWienerSpace.ext (smul_add c a.toLpOne b.toLpOne)
  add_smul c₁ c₂ a := WeightedWienerSpace.ext (add_smul c₁ c₂ a.toLpOne)
  zero_smul a := WeightedWienerSpace.ext (zero_smul ℂ a.toLpOne)

instance : Norm (WeightedWienerSpace d r θ) where
  norm f := (wienerWeightedENorm r θ f.toLpOne).toReal

theorem norm_def (f : WeightedWienerSpace d r θ) :
    ‖f‖ = (wienerWeightedENorm r θ f.toLpOne).toReal := rfl

theorem ofReal_norm_eq (f : WeightedWienerSpace d r θ) :
    ENNReal.ofReal ‖f‖ = wienerWeightedENorm r θ f.toLpOne :=
  ENNReal.ofReal_toReal f.finite

/-- For `0 < θ ≤ ∞`, `WeightedWienerSpace d r θ` is a `quasiNormModulus θ`-quasi-normed space over
`ℂ`. -/
theorem isQuasiNorm (hθ : 0 < θ) :
    NormedSpace.IsQuasiNorm ℂ (WeightedWienerSpace d r θ) (quasiNormModulus θ) := by
  refine ⟨one_le_quasiNormModulus hθ, fun _ ↦ ENNReal.toReal_nonneg, fun f ↦ ?_, ?_, ?_⟩
  · constructor
    · intro h0
      rw [norm_def, ENNReal.toReal_eq_zero_iff, or_iff_left f.finite, wienerWeightedENorm_def,
        eLpNorm_eq_zero_iff hθ.ne'] at h0
      have hcoeff : ∀ k : Fin d → ℤ, UnitAddTorus.mFourierCoeff f.toLpOne k = 0 := by
        intro k
        have hk : omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ = 0 :=
          Measure.ae_count_iff.mp h0 k
        have hw : omegaWeight k ^ r ≠ 0 := (Real.rpow_pos_of_pos (omegaWeight_pos k) _).ne'
        exact norm_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left hw)
      exact WeightedWienerSpace.ext ((mFourierCoeff_eq_zero_iff f.toLpOne).mp hcoeff)
    · rintro rfl
      rw [norm_def, toLpOne_zero, wienerWeightedENorm_congr_ae (Lp.coeFn_zero ℂ 1 volume),
        wienerWeightedENorm_zero, ENNReal.toReal_zero]
  · intro c f
    rw [norm_def, norm_def, toLpOne_smul,
      wienerWeightedENorm_congr_ae (Lp.coeFn_smul c f.toLpOne),
      wienerWeightedENorm_smul r hθ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg c)]
  · intro f g
    rw [norm_def, norm_def, norm_def, toLpOne_add,
      wienerWeightedENorm_congr_ae (Lp.coeFn_add f.toLpOne g.toLpOne)]
    have hnn : 0 ≤ quasiNormModulus θ * ((wienerWeightedENorm r θ f.toLpOne).toReal +
        (wienerWeightedENorm r θ g.toLpOne).toReal) :=
      mul_nonneg (le_trans zero_le_one (one_le_quasiNormModulus hθ))
        (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    refine ENNReal.toReal_le_of_le_ofReal hnn ?_
    rw [ENNReal.ofReal_mul (le_trans zero_le_one (one_le_quasiNormModulus hθ)),
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal f.finite, ENNReal.ofReal_toReal g.finite]
    exact wienerWeightedENorm_add_quasi_le r hθ ((Lp.memLp f.toLpOne).integrable le_rfl)
      ((Lp.memLp g.toLpOne).integrable le_rfl)

/-- Canonical `ℂ`-linear isometric embedding `A_r : A^r_θ → ℓ_θ(ℤ^d)` (`0 < θ ≤ ∞`). -/
def coeffMap (d : ℕ) (r : ℝ) {θ : ℝ≥0∞} (hθ : 0 < θ) :
    WeightedWienerSpace d r θ →ₗ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) θ where
  toFun f :=
    ⟨fun k ↦ ((omegaWeight k ^ r : ℝ) : ℂ) * UnitAddTorus.mFourierCoeff f.toLpOne k, by
    have hnorm (k : Fin d → ℤ) :
        ‖((omegaWeight k ^ r : ℝ) : ℂ) * UnitAddTorus.mFourierCoeff f.toLpOne k‖ =
          omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (Real.rpow_nonneg (omegaWeight_nonneg k) _)]
    change Memℓp (fun k ↦ ((omegaWeight k ^ r : ℝ) : ℂ) *
      UnitAddTorus.mFourierCoeff f.toLpOne k) θ
    rcases eq_or_ne θ ⊤ with rfl | hθtop
    · rw [memℓp_infty_iff]
      refine ⟨‖f‖, ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [hnorm k]
      have hle : ENNReal.ofReal (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) ≤
          ENNReal.ofReal ‖f‖ := by
        rw [ofReal_norm_eq, wienerWeightedENorm_top]
        exact le_iSup (fun m ↦ ENNReal.ofReal (omegaWeight m ^ r *
          ‖UnitAddTorus.mFourierCoeff f.toLpOne m‖)) k
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
    · have hpt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
      rw [memℓp_gen_iff hpt]
      have hfin := f.finite
      rw [wienerWeightedENorm_of_pos_ne_top r hθ.ne' hθtop] at hfin
      have hsum_ne_top :
          ∑' k : Fin d → ℤ, ENNReal.ofReal
            ((omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) ^ θ.toReal) ≠ ⊤ := by
        intro htop
        apply hfin
        rw [htop, ENNReal.top_rpow_of_pos (by positivity)]
      refine (ENNReal.summable_toReal hsum_ne_top).congr fun k ↦ ?_
      rw [hnorm k, ENNReal.toReal_ofReal (Real.rpow_nonneg
        (mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _)) _)]⟩
  map_add' f g := by
    ext k
    simp only [toLpOne_add, lp.coeFn_add, Pi.add_apply]
    have hcoeff : UnitAddTorus.mFourierCoeff
        ((f.toLpOne + g.toLpOne : Lp ℂ 1 volume) : UnitAddTorus (Fin d) → ℂ) k =
        UnitAddTorus.mFourierCoeff f.toLpOne k + UnitAddTorus.mFourierCoeff g.toLpOne k := by
      rw [mFourierCoeff_ae_eq (Lp.coeFn_add f.toLpOne g.toLpOne) k,
        UnitAddTorus.mFourierCoeff_add ((Lp.memLp f.toLpOne).integrable le_rfl)
          ((Lp.memLp g.toLpOne).integrable le_rfl)]
    rw [hcoeff, mul_add]
  map_smul' c f := by
    ext k
    simp only [toLpOne_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hcoeff : UnitAddTorus.mFourierCoeff
        ((c • f.toLpOne : Lp ℂ 1 volume) : UnitAddTorus (Fin d) → ℂ) k =
        c * UnitAddTorus.mFourierCoeff f.toLpOne k := by
      rw [mFourierCoeff_ae_eq (Lp.coeFn_smul c f.toLpOne) k, UnitAddTorus.mFourierCoeff_smul,
        smul_eq_mul]
    rw [hcoeff]
    ring

@[simp, grind =] theorem coeffMap_apply {θ : ℝ≥0∞} (hθ : 0 < θ) (f : WeightedWienerSpace d r θ)
    (k : Fin d → ℤ) :
    coeffMap d r hθ f k =
      ((omegaWeight k ^ r : ℝ) : ℂ) * UnitAddTorus.mFourierCoeff f.toLpOne k := by
  dsimp [coeffMap]

theorem norm_coeffMap {θ : ℝ≥0∞} (hθ : 0 < θ) (f : WeightedWienerSpace d r θ) :
    ‖coeffMap d r hθ f‖ = ‖f‖ := by
  have hnorm (k : Fin d → ℤ) :
      ‖coeffMap d r hθ f k‖ = omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ := by
    rw [coeffMap_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _)]
  rcases eq_or_ne θ ⊤ with rfl | hθtop
  · rw [lp.norm_eq_ciSup]
    simp_rw [hnorm]
    have hb : BddAbove (Set.range fun k : Fin d → ℤ ↦
        omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) := by
      refine ⟨‖f‖, ?_⟩
      rintro _ ⟨k, rfl⟩
      have hle : ENNReal.ofReal
          (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) ≤ ENNReal.ofReal ‖f‖ := by
        rw [ofReal_norm_eq, wienerWeightedENorm_top]
        exact le_iSup (fun m ↦ ENNReal.ofReal (omegaWeight m ^ r *
          ‖UnitAddTorus.mFourierCoeff f.toLpOne m‖)) k
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun k ↦ ?_
      have hle : ENNReal.ofReal
          (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) ≤ ENNReal.ofReal ‖f‖ := by
        rw [ofReal_norm_eq, wienerWeightedENorm_top]
        exact le_iSup (fun m ↦ ENNReal.ofReal (omegaWeight m ^ r *
          ‖UnitAddTorus.mFourierCoeff f.toLpOne m‖)) k
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
    · have hle : wienerWeightedENorm r ⊤ f.toLpOne ≤ ENNReal.ofReal (⨆ k : Fin d → ℤ,
          omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) := by
        rw [wienerWeightedENorm_top]
        exact iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (le_ciSup hb k)
      rw [← ofReal_norm_eq] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (Real.iSup_nonneg fun k ↦
        mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _))).mp hle
  · have hpt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
    have hsum : Summable (fun k : Fin d → ℤ ↦
        (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) ^ θ.toReal) := by
      have hm := (lp.memℓp (coeffMap d r hθ f)).summable hpt
      exact hm.congr fun k ↦ by rw [hnorm k]
    rw [lp.norm_eq_tsum_rpow hpt, norm_def, wienerWeightedENorm_of_pos_ne_top r hθ.ne' hθtop]
    have htsum : ∑' k : Fin d → ℤ, ENNReal.ofReal
        ((omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) ^ θ.toReal) =
        ENNReal.ofReal (∑' k : Fin d → ℤ,
          (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) ^ θ.toReal) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ Real.rpow_nonneg
        (mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _)) _) hsum).symm
    have htsum_nn : 0 ≤ ∑' k : Fin d → ℤ,
        (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) ^ θ.toReal :=
      tsum_nonneg fun k ↦ Real.rpow_nonneg
        (mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _)) _
    rw [htsum, ENNReal.ofReal_rpow_of_nonneg htsum_nn (by positivity),
      ENNReal.toReal_ofReal (Real.rpow_nonneg htsum_nn _)]
    congr 1
    · refine tsum_congr fun k ↦ ?_
      rw [hnorm k]

theorem coeffMap_injective {θ : ℝ≥0∞} (hθ : 0 < θ) :
    Function.Injective (coeffMap d r hθ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hzero : ‖coeffMap d r hθ f‖ = 0 := by rw [hf, lp.norm_zero]
  rw [norm_coeffMap hθ] at hzero
  exact ((isQuasiNorm hθ).norm_eq_zero f).mp hzero

end WeightedWienerSpace

end Papers.arxiv_2611_12558

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Alexandrov, "Duck hunting with
   quantum mechanics", arXiv:2608.00579 (v3), https://arxiv.org/abs/2608.00579v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Riccati
public import PaperLib.Analysis.SpecialFunctions.Airy
public import PaperLib.Analysis.SpecialFunctions.AiryAsymptotics
public import PaperLib.Analysis.SpecialFunctions.AiryOscillatory
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2608_00579.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Fold-Point Airy Normal Form, Stokes Phenomenon, and Maslov Phase Lag

Formalization of Section 2.2 ("Fold points under scrutiny") and Appendix C ("Maslov index
derivation") of `main.tex` (`arXiv:2608.00579v3`) inside
`namespace Papers.arxiv_2608_00579`. Covers fold slopes `rsjFoldSlope` / `rsjFoldPlusSlope`,
rescaled normal form $\eta' = \eta^2 + a\xi$, mirror symmetry, Airy reduction
`foldRecessiveEta`, Stokes connection `foldStokesMatrix`, slow-side and Maslov $-\pi/4$
oscillatory asymptotics (`foldMaslovPhase`), and the second-type fold swap $\Phi \mapsto 1/\Phi$.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00579

open Filter Set
open scoped Matrix Pointwise Real Topology

/-! ### 1. Fold slopes, local expansions, and rescaled Riccati normal form (`§2.2`, `App. C`) -/

/-- Fold slope `a = -f₋'(-τ₋) = (1 / 2) * A * sin τ₋` at the real fold point `τ₀ = -τ₋`. -/
def rsjFoldSlope (A B : ℝ) : ℝ := (1 / 2 : ℝ) * A * Real.sin (rsjFoldMinus A B)

theorem rsjFoldSlope_def :
    rsjFoldSlope = fun A B ↦ (1 / 2 : ℝ) * A * Real.sin (rsjFoldMinus A B) := by rfl

@[simp] theorem rsjFoldSlope_apply (A B : ℝ) :
    rsjFoldSlope A B = (1 / 2 : ℝ) * A * Real.sin (rsjFoldMinus A B) := by rfl

/-- Fold slope `a₊ = -f₊'(τ₊) = (1 / 2) * A * sin τ₊` at the second-type fold `+τ₊`. -/
def rsjFoldPlusSlope (A B : ℝ) : ℝ := (1 / 2 : ℝ) * A * Real.sin (rsjFoldPlus A B)

theorem rsjFoldPlusSlope_def :
    rsjFoldPlusSlope = fun A B ↦ (1 / 2 : ℝ) * A * Real.sin (rsjFoldPlus A B) := by rfl

@[simp] theorem rsjFoldPlusSlope_apply (A B : ℝ) :
    rsjFoldPlusSlope A B = (1 / 2 : ℝ) * A * Real.sin (rsjFoldPlus A B) := by rfl

private lemma sin_arccos_pos_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    0 < Real.sin (Real.arccos x) :=
  Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr (abs_lt.mp hx).2)
    (Real.arccos_lt_pi.mpr (abs_lt.mp hx).1)

/-- Strict positivity `0 < rsjFoldSlope A B` whenever `|1 - B| < A`. -/
theorem rsjFoldSlope_pos {A B : ℝ} (hA : |1 - B| < A) : 0 < rsjFoldSlope A B := by
  have hAp : 0 < A := (abs_nonneg _).trans_lt hA
  rw [rsjFoldSlope_apply, rsjFoldMinus_def]
  exact mul_pos (mul_pos (by norm_num) hAp)
    (sin_arccos_pos_of_abs_lt_one (by rwa [abs_div, abs_of_pos hAp, div_lt_one hAp]))

theorem rsjFoldSlope_pos_twoFold {A B : ℝ} (h2 : IsTwoFoldRegime A B) (hA : 0 < A) :
    0 < rsjFoldSlope A B := by
  rw [isTwoFoldRegime_iff, abs_of_pos hA] at h2
  have h1 : |1 - B| ≤ 1 + |B| := by simpa [abs_one] using abs_sub_le (1 : ℝ) 0 B
  exact rsjFoldSlope_pos (h1.trans_lt (by linarith))

theorem rsjFoldSlope_pos_singleFold {A B : ℝ} (h1 : IsSingleFoldRegime A B) (hA : 0 < A)
    (hB : 0 < B) : 0 < rsjFoldSlope A B := by
  rw [isSingleFoldRegime_iff] at h1
  rcases h1 with ⟨_, hm, _⟩ | ⟨_, _, _⟩
  · rw [abs_of_pos hA] at hm; exact rsjFoldSlope_pos hm
  · linarith

theorem rsjFoldPlusSlope_pos {A B : ℝ} (hA : |-1 - B| < A) : 0 < rsjFoldPlusSlope A B := by
  have hAp : 0 < A := (abs_nonneg _).trans_lt hA
  rw [rsjFoldPlusSlope_apply, rsjFoldPlus_def]
  exact mul_pos (mul_pos (by norm_num) hAp)
    (sin_arccos_pos_of_abs_lt_one (by rwa [abs_div, abs_of_pos hAp, div_lt_one hAp]))

theorem rsjFMinus_neg_foldMinus {A B : ℝ} (hA : A ≠ 0) (h1 : |(1 - B) / A| ≤ 1) :
    rsjFMinus A B (-rsjFoldMinus A B) = 0 := by rw [rsjFMinus_neg, rsjFMinus_rsjFoldMinus hA h1]

theorem rsjFPlus_neg_foldMinus {A B : ℝ} (hA : A ≠ 0) (h1 : |(1 - B) / A| ≤ 1) :
    rsjFPlus A B (-rsjFoldMinus A B) = 1 := by rw [rsjFPlus_neg, rsjFPlus_rsjFoldMinus hA h1]

theorem deriv_rsjFMinus_neg_foldMinus (A B : ℝ) :
    deriv (rsjFMinus A B) (-rsjFoldMinus A B) = -rsjFoldSlope A B := by
  rw [deriv_rsjFMinus, Real.sin_neg, rsjFoldSlope_apply]; ring

theorem deriv_rsjFPlus_neg_foldMinus (A B : ℝ) :
    deriv (rsjFPlus A B) (-rsjFoldMinus A B) = rsjFoldSlope A B := by
  rw [deriv_rsjFPlus, Real.sin_neg, rsjFoldSlope_apply]; ring

theorem deriv_rsjFPlus_foldPlus (A B : ℝ) :
    deriv (rsjFPlus A B) (rsjFoldPlus A B) = -rsjFoldPlusSlope A B := by
  rw [deriv_rsjFPlus, rsjFoldPlusSlope_apply]; ring

private lemma nonneg_of_second_deriv_nonneg {F F' F'' : ℝ → ℝ} {τ₀ : ℝ}
    (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : ∀ t, HasDerivAt F' (F'' t) t)
    (hF0 : F τ₀ = 0) (hF'0 : F' τ₀ = 0) (hF'' : ∀ t, 0 ≤ F'' t) (τ : ℝ) : 0 ≤ F τ := by
  have hmono' : Monotone F' := monotone_of_deriv_nonneg
    (fun t ↦ (hF' t).differentiableAt) fun t ↦ (hF' t).deriv ▸ hF'' t
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hF t).continuousAt
  have hFd : Differentiable ℝ F := fun t ↦ (hF t).differentiableAt
  rcases le_total τ₀ τ with hle | hle
  · exact hF0 ▸ monotoneOn_of_deriv_nonneg (convex_Ici τ₀) hFc.continuousOn hFd.differentiableOn
      (fun t ht ↦ by rw [(hF t).deriv, ← hF'0]; exact hmono' (interior_subset ht))
      (Set.mem_Ici.mpr le_rfl) hle hle
  · exact hF0 ▸ antitoneOn_of_deriv_nonpos (convex_Iic τ₀) hFc.continuousOn hFd.differentiableOn
      (fun t ht ↦ by rw [(hF t).deriv, ← hF'0]; exact hmono' (interior_subset ht))
      hle (Set.mem_Iic.mpr le_rfl) hle

private lemma fold_quadratic_taylor_bound {f f' f'' : ℝ → ℝ} {τ₀ a M : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hf0 : f τ₀ = 0) (hf'0 : f' τ₀ = -a)
    (hf'_bd : ∀ t, |f' t| ≤ M) (hf''_bd : ∀ t, |f'' t| ≤ M) (τ : ℝ) :
    |f τ - a * (τ₀ - τ)| ≤ (M / 2) * (τ - τ₀) ^ 2 ∧ |f τ| ≤ M * |τ - τ₀| := by
  set g : ℝ → ℝ := fun t ↦ f t - a * (τ₀ - t)
  set g' : ℝ → ℝ := fun t ↦ f' t + a
  have hg : ∀ t, HasDerivAt g (g' t) t := fun t ↦
    ((hf t).sub (((hasDerivAt_const t τ₀).sub (hasDerivAt_id t)).const_mul a)).congr_deriv
      (by dsimp only [g']; ring)
  have hg0 : g τ₀ = 0 := by dsimp only [g]; rw [hf0, sub_self, mul_zero, sub_zero]
  have hg'0 : g' τ₀ = 0 := by dsimp only [g']; linarith [hf'0]
  have hid (t : ℝ) : HasDerivAt (fun x : ℝ ↦ x - τ₀) 1 t := (hasDerivAt_id t).sub_const τ₀
  have hz : M / 2 * (τ₀ - τ₀) ^ 2 = 0 := by rw [sub_self, zero_pow two_ne_zero, mul_zero]
  have hpos_diff := nonneg_of_second_deriv_nonneg (F := fun t ↦ (M / 2) * (t - τ₀) ^ 2 - g t)
    (F' := fun t ↦ M * (t - τ₀) - g' t) (F'' := fun t ↦ M - f'' t)
    (fun t ↦ ((((hid t).pow 2).const_mul (M / 2)).sub (hg t)).congr_deriv (by ring))
    (fun t ↦ (((hid t).const_mul M).sub ((hf' t).add_const a)).congr_deriv (by ring))
    (by rw [hz, hg0, sub_zero]) (by rw [sub_self, mul_zero, hg'0, sub_zero])
    (fun t ↦ sub_nonneg.mpr ((le_abs_self _).trans (hf''_bd t))) τ
  have hpos_add := nonneg_of_second_deriv_nonneg (F := fun t ↦ (M / 2) * (t - τ₀) ^ 2 + g t)
    (F' := fun t ↦ M * (t - τ₀) + g' t) (F'' := fun t ↦ M + f'' t)
    (fun t ↦ ((((hid t).pow 2).const_mul (M / 2)).add (hg t)).congr_deriv (by ring))
    (fun t ↦ (((hid t).const_mul M).add ((hf' t).add_const a)).congr_deriv (by ring))
    (by rw [hz, hg0, add_zero]) (by rw [sub_self, mul_zero, hg'0, add_zero])
    (fun t ↦ by linarith [(abs_le.mp (hf''_bd t)).1]) τ
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hf t).hasDerivWithinAt) (fun t _ ↦ by simpa [Real.norm_eq_abs] using hf'_bd t)
    convex_univ (Set.mem_univ τ₀) (Set.mem_univ τ)
  rw [hf0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hmvt⟩

private lemma abs_half_mul_le (A u : ℝ) (hu : |u| ≤ 1) : |A / 2 * u| ≤ |A| / 2 := by
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_of_le_one_right (by positivity) hu

/-- Quadratic Taylor bound near `τ₀ = -rsjFoldMinus A B` (`main.tex:210, 821`). -/
theorem rsjFMinus_fold_taylor_bound {A B : ℝ} (hA : A ≠ 0) (h1 : |(1 - B) / A| ≤ 1) (τ : ℝ) :
    let τ₀ := -rsjFoldMinus A B; let a := rsjFoldSlope A B
    |rsjFMinus A B τ - a * (τ₀ - τ)| ≤ (|A| / 4) * (τ - τ₀) ^ 2 ∧
      |rsjFPlus A B τ - 1| ≤ (|A| / 2) * |τ - τ₀| := by
  intro τ₀ a
  have hbd := fold_quadratic_taylor_bound (f := rsjFMinus A B)
    (f' := fun t ↦ (A / 2) * Real.sin t) (f'' := fun t ↦ (A / 2) * Real.cos t)
    (τ₀ := τ₀) (a := a) (M := |A| / 2) (hasDerivAt_rsjFMinus A B)
    (fun t ↦ by simpa using (Real.hasDerivAt_sin t).const_mul (A / 2))
    (rsjFMinus_neg_foldMinus hA h1)
    (by rw [← deriv_rsjFMinus A B τ₀, deriv_rsjFMinus_neg_foldMinus A B])
    (fun t ↦ abs_half_mul_le A _ (Real.abs_sin_le_one t))
    (fun t ↦ abs_half_mul_le A _ (Real.abs_cos_le_one t)) τ
  have hfp : rsjFPlus A B τ - 1 = -rsjFMinus A B τ := by linarith [rsjFPlus_add_rsjFMinus A B τ]
  refine ⟨by linarith [hbd.1], ?_⟩; rw [hfp, abs_neg]; exact hbd.2

private lemma rpow_rescaling_exponents {ω : ℝ} (hω : 0 < ω) :
    ω ^ (-1 / 3 : ℝ) * (ω ^ (1 / 3 : ℝ)) ^ 2 / ω * ω ^ (2 / 3 : ℝ) = 1 ∧
    ω ^ (-1 / 3 : ℝ) / ω * ω ^ (2 / 3 : ℝ) = ω ^ (-2 / 3 : ℝ) ∧
    ω ^ (2 / 3 : ℝ) * ω ^ (-2 / 3 : ℝ) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_mul_inv, ← Real.rpow_neg_one ω, ← Real.rpow_two, ← Real.rpow_mul hω.le,
      ← Real.rpow_add hω, ← Real.rpow_add hω, ← Real.rpow_add hω]; norm_num
  · rw [div_eq_mul_inv, ← Real.rpow_neg_one ω, ← Real.rpow_add hω, ← Real.rpow_add hω]
    congr 1; norm_num
  · rw [← Real.rpow_add hω]; norm_num

private lemma rsjRiccati_rescaled_hasDerivWithinAt_gen {c₀ c₁ : ℝ → ℝ} {ω τ₀ a : ℝ} (hω : 0 < ω)
    {S : Set ℝ} {ψ : ℝ → ℝ}
    (hψ : ODE.IsRiccatiSolOn (fun τ ↦ -c₀ τ / ω) 0 (fun τ ↦ c₁ τ / ω)
      ψ ((fun ξ ↦ τ₀ + ω ^ (2 / 3 : ℝ) * ξ) '' S)) :
    let η : ℝ → ℝ := fun ξ ↦ ω ^ (-1 / 3 : ℝ) * ψ (τ₀ + ω ^ (2 / 3 : ℝ) * ξ)
    ∀ ξ ∈ S, HasDerivWithinAt η
      ((η ξ ^ 2 + a * ξ) + ((c₁ (τ₀ + ω ^ (2 / 3 : ℝ) * ξ) - 1) * η ξ ^ 2 -
        (c₀ (τ₀ + ω ^ (2 / 3 : ℝ) * ξ) - a * (τ₀ - (τ₀ + ω ^ (2 / 3 : ℝ) * ξ))) *
          ω ^ (-2 / 3 : ℝ))) S ξ := by
  intro η ξ hξ
  rw [ODE.isRiccatiSolOn_iff] at hψ
  set τmap : ℝ → ℝ := fun x ↦ τ₀ + ω ^ (2 / 3 : ℝ) * x
  have hτ : HasDerivWithinAt τmap (ω ^ (2 / 3 : ℝ)) S ξ :=
    ((((hasDerivAt_id ξ).const_mul (ω ^ (2 / 3 : ℝ))).const_add τ₀).congr_deriv
      (mul_one _)).hasDerivWithinAt
  have hη : HasDerivWithinAt η
      (ω ^ (-1 / 3 : ℝ) * (((0 + -c₀ (τmap ξ) / ω) +
        0 * ψ (τmap ξ) + c₁ (τmap ξ) / ω * ψ (τmap ξ) ^ 2) * ω ^ (2 / 3 : ℝ))) S ξ := by
    simpa [η, τmap, Function.comp_def] using
      ((hψ (τmap ξ) ⟨ξ, hξ, rfl⟩).comp ξ hτ (Set.mapsTo_image τmap S)).const_mul
        (ω ^ (-1 / 3 : ℝ))
  refine hη.congr_deriv ?_
  have hψ_eq : ψ (τmap ξ) = ω ^ (1 / 3 : ℝ) * η ξ := by
    dsimp only [η, τmap]
    rw [← mul_assoc, ← Real.rpow_add hω, show (1 / 3 : ℝ) + -1 / 3 = 0 by norm_num,
      Real.rpow_zero, one_mul]
  obtain ⟨hp1, hp2, hinv⟩ := rpow_rescaling_exponents hω
  have hp3 : a * (τ₀ - τmap ξ) * ω ^ (-2 / 3 : ℝ) = -a * ξ := by
    dsimp only [τmap]
    rw [show τ₀ - (τ₀ + ω ^ (2 / 3 : ℝ) * ξ) = -(ω ^ (2 / 3 : ℝ) * ξ) by ring]
    linear_combination -a * ξ * hinv
  rw [hψ_eq]; simp only [zero_add, zero_mul, add_zero]
  linear_combination c₁ (τmap ξ) * η ξ ^ 2 * hp1 - c₀ (τmap ξ) * hp2 - hp3

/-- Exact rescaled Riccati differential equation near a fold point `τ₀` (`eq:fold-scaling`,
`eq:fold-normal-form`, `main.tex:212–218, 824–830`). -/
theorem rsjRiccati_fold_rescaled_hasDerivWithinAt {A B ω τ₀ a : ℝ} (hω : 0 < ω)
    {S : Set ℝ} {Φ : ℝ → ℝ}
    (hΦ : ODE.IsRiccatiSolOn (fun τ ↦ -rsjFMinus A B τ / ω) 0 (fun τ ↦ rsjFPlus A B τ / ω)
      Φ ((fun ξ ↦ τ₀ + ω ^ (2 / 3 : ℝ) * ξ) '' S)) :
    let η : ℝ → ℝ := fun ξ ↦ ω ^ (-1 / 3 : ℝ) * Φ (τ₀ + ω ^ (2 / 3 : ℝ) * ξ)
    ∀ ξ ∈ S, HasDerivWithinAt η
      ((η ξ ^ 2 + a * ξ) + ((rsjFPlus A B (τ₀ + ω ^ (2 / 3 : ℝ) * ξ) - 1) * η ξ ^ 2 -
        (rsjFMinus A B (τ₀ + ω ^ (2 / 3 : ℝ) * ξ) - a * (τ₀ - (τ₀ + ω ^ (2 / 3 : ℝ) * ξ))) *
          ω ^ (-2 / 3 : ℝ))) S ξ :=
  rsjRiccati_rescaled_hasDerivWithinAt_gen hω hΦ

/-- Exact derivative identity `η'(ξ) - (η(ξ)² + a ξ)` for a fold-rescaled solution
`Φ(τ) = ω^(1/3) η(ξ)` (`main.tex:214–218`). -/
theorem rsjRiccati_fold_rescaled_ODE {A B ω τ₀ a : ℝ} (hω : 0 < ω) {Φ η : ℝ → ℝ} {ξ : ℝ}
    (hΦ : HasDerivAt Φ (rsjRiccatiRHS A B (Φ (τ₀ + ω ^ (2 / 3 : ℝ) * ξ))
      (τ₀ + ω ^ (2 / 3 : ℝ) * ξ) / ω) (τ₀ + ω ^ (2 / 3 : ℝ) * ξ))
    (hη_eq : ∀ x, Φ (τ₀ + ω ^ (2 / 3 : ℝ) * x) = ω ^ (1 / 3 : ℝ) * η x) :
    let τ := τ₀ + ω ^ (2 / 3 : ℝ) * ξ
    deriv η ξ - (η ξ ^ 2 + a * ξ) =
      (rsjFPlus A B τ - 1) * η ξ ^ 2 -
        (rsjFMinus A B τ - a * (τ₀ - τ)) * ω ^ (-2 / 3 : ℝ) := by
  intro τ
  have h1 : η = fun x ↦ ω ^ (-1 / 3 : ℝ) * Φ (τ₀ + ω ^ (2 / 3 : ℝ) * x) := by
    ext x; rw [hη_eq x, ← mul_assoc, ← Real.rpow_add hω,
      show (-1 / 3 : ℝ) + 1 / 3 = 0 by norm_num, Real.rpow_zero, one_mul]
  have hτ : HasDerivAt (fun x ↦ τ₀ + ω ^ (2 / 3 : ℝ) * x) (ω ^ (2 / 3 : ℝ)) ξ :=
    (((hasDerivAt_id ξ).const_mul (ω ^ (2 / 3 : ℝ))).const_add τ₀).congr_deriv (mul_one _)
  have hd : HasDerivAt η
      (ω ^ (-1 / 3 : ℝ) * (rsjRiccatiRHS A B (Φ τ) τ / ω * ω ^ (2 / 3 : ℝ))) ξ := by
    rw [h1]; exact (hΦ.comp ξ hτ).const_mul (ω ^ (-1 / 3 : ℝ))
  rw [hd.deriv, rsjRiccatiRHS_def, hη_eq ξ]
  obtain ⟨hp1, hp2, hinv⟩ := rpow_rescaling_exponents hω
  have hp3 : a * (τ₀ - (τ₀ + ω ^ (2 / 3 : ℝ) * ξ)) * ω ^ (-2 / 3 : ℝ) = -a * ξ := by
    rw [show τ₀ - (τ₀ + ω ^ (2 / 3 : ℝ) * ξ) = -(ω ^ (2 / 3 : ℝ) * ξ) by ring]
    linear_combination -a * ξ * hinv
  dsimp only [τ]
  linear_combination rsjFPlus A B (τ₀ + ω ^ (2 / 3 : ℝ) * ξ) * η ξ ^ 2 * hp1 -
    rsjFMinus A B (τ₀ + ω ^ (2 / 3 : ℝ) * ξ) * hp2 - hp3

/-- Rescaled Taylor error bound `O(ω^(2/3))` for the residual in `eq:fold-normal-form`. -/
theorem rsjRiccati_fold_rescaled_error_bound {A B ω : ℝ} (hω : 0 < ω) (hA : A ≠ 0)
    (h1 : |(1 - B) / A| ≤ 1) (ξ ηval : ℝ) :
    let τ₀ := -rsjFoldMinus A B; let a := rsjFoldSlope A B; let τ := τ₀ + ω ^ (2 / 3 : ℝ) * ξ
    |(rsjFPlus A B τ - 1) * ηval ^ 2 - (rsjFMinus A B τ - a * (τ₀ - τ)) * ω ^ (-2 / 3 : ℝ)| ≤
      (|A| / 2) * ω ^ (2 / 3 : ℝ) * |ξ| * ηval ^ 2 + (|A| / 4) * ω ^ (2 / 3 : ℝ) * ξ ^ 2 := by
  intro τ₀ a τ
  obtain ⟨hm_bd, hp_bd⟩ := rsjFMinus_fold_taylor_bound hA h1 τ
  have hτ_sub : τ - τ₀ = ω ^ (2 / 3 : ℝ) * ξ := by dsimp [τ]; ring
  have hωp : 0 < ω ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hω _
  have hωn : 0 < ω ^ (-2 / 3 : ℝ) := Real.rpow_pos_of_pos hω _
  have hpow2 : (ω ^ (2 / 3 : ℝ)) ^ 2 * ω ^ (-2 / 3 : ℝ) = ω ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hω.le, ← Real.rpow_add hω]; congr 1; norm_num
  have ht1 : |(rsjFPlus A B τ - 1) * ηval ^ 2| ≤ (|A| / 2) * ω ^ (2 / 3 : ℝ) * |ξ| * ηval ^ 2 := by
    rw [abs_mul, abs_sq]
    refine (mul_le_mul_of_nonneg_right hp_bd (sq_nonneg ηval)).trans_eq ?_
    rw [hτ_sub, abs_mul, abs_of_pos hωp]; ring
  have ht2 : |(rsjFMinus A B τ - a * (τ₀ - τ)) * ω ^ (-2 / 3 : ℝ)| ≤
      (|A| / 4) * ω ^ (2 / 3 : ℝ) * ξ ^ 2 := by
    rw [abs_mul, abs_of_pos hωn]
    refine (mul_le_mul_of_nonneg_right hm_bd hωn.le).trans_eq ?_
    rw [hτ_sub, mul_pow]; linear_combination (|A| / 4) * ξ ^ 2 * hpow2
  exact (abs_sub _ _).trans (add_le_add ht1 ht2)

/-- Mirror symmetry `(ξ, η) ↦ (-ξ, -η)` maps solutions of `η' = η² + a ξ` on `S` to solutions
of `ηtilde' = ηtilde² - a ξtilde` on `-S` (`main.tex:239, 832`). -/
theorem foldNormalForm_mirror_symm {a : ℝ} {S : Set ℝ} {η : ℝ → ℝ}
    (hη : ODE.IsRiccatiSolOn (fun ξ ↦ a * ξ) 0 1 η S) :
    ODE.IsRiccatiSolOn (fun ξ ↦ -a * ξ) 0 1 (fun ξ ↦ -η (-ξ)) (-S) := by
  rw [ODE.isRiccatiSolOn_iff] at hη ⊢
  intro ξ hξ
  refine (((hη (-ξ) (Set.mem_neg.mp hξ)).comp ξ (hasDerivAt_neg ξ).hasDerivWithinAt
    fun _ ht ↦ Set.mem_neg.mp ht).neg).congr_deriv ?_
  simp only [Pi.zero_apply, Pi.one_apply, zero_mul, add_zero, one_mul]; ring

/-- Slow-curve reduction for `η² + a ξ = 0`:
for `a ≥ 0` and `ξ ≤ 0`, `η² + a ξ = 0 ↔ η = √(a |ξ|) ∨ η = -√(a |ξ|)`. -/
theorem foldSlowCurve_eq_iff {a ξ η : ℝ} (ha : 0 ≤ a) (hξ : ξ ≤ 0) :
    η ^ 2 + a * ξ = 0 ↔ η = Real.sqrt (a * |ξ|) ∨ η = -Real.sqrt (a * |ξ|) := by
  rw [abs_of_nonpos hξ, show a * -ξ = -(a * ξ) by ring]
  have hsq : (Real.sqrt (-(a * ξ))) ^ 2 = -(a * ξ) := Real.sq_sqrt (by nlinarith)
  constructor
  · intro h
    have hdiff : (η - Real.sqrt (-(a * ξ))) * (η + Real.sqrt (-(a * ξ))) = 0 := by
      rw [mul_comm, ← sq_sub_sq, hsq]; linarith
    rcases mul_eq_zero.mp hdiff with h1 | h2 <;> [left; right] <;> linarith
  · rintro (rfl | rfl) <;> [linarith [hsq]; linarith [neg_sq (Real.sqrt (-(a * ξ))), hsq]]

private lemma foldSlowCurve_empty_of_pos {a ξ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (η : ℝ) :
    0 < η ^ 2 + a * ξ := by positivity

/-! ### 2. Airy gauge reduction and global recessive trajectory `η₀` (`eq:eta0`, `App. C`) -/

/-- Rescaled Airy wavefunction `ψ(ξ) = Ai(-a^(1/3) * ξ)` solving `ψ'' = -a ξ ψ`. -/
def foldAirySolution (a ξ : ℝ) : ℝ := Real.airyAi (-a ^ (1 / 3 : ℝ) * ξ)

theorem foldAirySolution_def :
    foldAirySolution = fun a ξ ↦ Real.airyAi (-a ^ (1 / 3 : ℝ) * ξ) := by rfl

@[simp] theorem foldAirySolution_apply (a ξ : ℝ) :
    foldAirySolution a ξ = Real.airyAi (-a ^ (1 / 3 : ℝ) * ξ) := by rfl

/-- Recessive fold trajectory `η₀(ξ) = a^(1/3) * Ai'(-a^(1/3) * ξ) / Ai(-a^(1/3) * ξ)`. -/
def foldRecessiveEta (a ξ : ℝ) : ℝ :=
  a ^ (1 / 3 : ℝ) * deriv Real.airyAi (-a ^ (1 / 3 : ℝ) * ξ) / Real.airyAi (-a ^ (1 / 3 : ℝ) * ξ)

theorem foldRecessiveEta_def :
    foldRecessiveEta = fun a ξ ↦
      a ^ (1 / 3 : ℝ) * deriv Real.airyAi (-a ^ (1 / 3 : ℝ) * ξ) /
        Real.airyAi (-a ^ (1 / 3 : ℝ) * ξ) := by rfl

@[simp] theorem foldRecessiveEta_apply (a ξ : ℝ) :
    foldRecessiveEta a ξ =
      a ^ (1 / 3 : ℝ) * deriv Real.airyAi (-a ^ (1 / 3 : ℝ) * ξ) /
        Real.airyAi (-a ^ (1 / 3 : ℝ) * ξ) := by rfl

private lemma hasDerivAt_deriv_airyAi (z : ℝ) :
    HasDerivAt (deriv Real.airyAi) (z * Real.airyAi z) z := by
  have hd : Differentiable ℝ (deriv Real.airyAi) := by
    simpa only [iteratedDeriv_one] using
      Real.contDiff_airyAi.differentiable_iteratedDeriv 1 (by simp)
  exact (hd z).hasDerivAt.congr_deriv (Real.deriv_deriv_airyAi z)

theorem hasDerivAt_foldAirySolution (a ξ : ℝ) :
    HasDerivAt (foldAirySolution a)
      (-a ^ (1 / 3 : ℝ) * deriv Real.airyAi (-a ^ (1 / 3 : ℝ) * ξ)) ξ := by
  have hfn : foldAirySolution a = fun x ↦ Real.airyAi (-a ^ (1 / 3 : ℝ) * x) := rfl
  rw [hfn]
  have harg : HasDerivAt (fun x : ℝ ↦ -a ^ (1 / 3 : ℝ) * x) (-a ^ (1 / 3 : ℝ)) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (-a ^ (1 / 3 : ℝ))
  exact ((Real.differentiable_airyAi _).hasDerivAt.comp ξ harg).congr_deriv (by ring)

theorem deriv_foldAirySolution (a ξ : ℝ) :
    deriv (foldAirySolution a) ξ = -a ^ (1 / 3 : ℝ) * deriv Real.airyAi (-a ^ (1 / 3 : ℝ) * ξ) :=
  (hasDerivAt_foldAirySolution a ξ).deriv

/-- Non-standard Airy equation `ψ''(ξ) = -a ξ ψ(ξ)` (`eq:non-std-Airy`, `main.tex:836`). -/
theorem hasDerivAt_deriv_foldAirySolution {a : ℝ} (ha : 0 ≤ a) (ξ : ℝ) :
    HasDerivAt (deriv (foldAirySolution a)) (-a * ξ * foldAirySolution a ξ) ξ := by
  have hfn : deriv (foldAirySolution a) =
      fun x ↦ -a ^ (1 / 3 : ℝ) * deriv Real.airyAi (-a ^ (1 / 3 : ℝ) * x) :=
    funext (deriv_foldAirySolution a)
  rw [hfn]
  have harg : HasDerivAt (fun x : ℝ ↦ -a ^ (1 / 3 : ℝ) * x) (-a ^ (1 / 3 : ℝ)) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (-a ^ (1 / 3 : ℝ))
  refine (((hasDerivAt_deriv_airyAi (-a ^ (1 / 3 : ℝ) * ξ)).comp ξ harg).const_mul
    (-a ^ (1 / 3 : ℝ))).congr_deriv ?_
  have hc : (a ^ (1 / 3 : ℝ)) ^ 3 = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  rw [foldAirySolution_apply]
  linear_combination -ξ * Real.airyAi (-a ^ (1 / 3 : ℝ) * ξ) * hc

theorem deriv_deriv_foldAirySolution {a : ℝ} (ha : 0 ≤ a) (ξ : ℝ) :
    deriv (deriv (foldAirySolution a)) ξ = -a * ξ * foldAirySolution a ξ :=
  (hasDerivAt_deriv_foldAirySolution ha ξ).deriv

/-- Logarithmic-derivative gauge equivalence `η₀(ξ) = -ψ'(ξ) / ψ(ξ)` (`eq:eta-chain`). -/
theorem foldRecessiveEta_eq_neg_div (a ξ : ℝ) :
    foldRecessiveEta a ξ = -deriv (foldAirySolution a) ξ / foldAirySolution a ξ := by
  rw [foldRecessiveEta_apply, deriv_foldAirySolution, foldAirySolution_apply]; ring

/-- General Riccati reduction of `ψ'' = -a ξ ψ` (`main.tex:834–836`) via Cole–Hopf on `p = 1`. -/
theorem isRiccatiSolOn_neg_div_of_airyODE {a : ℝ} {S : Set ℝ} {ψ : ℝ → ℝ}
    (hψ0 : ∀ ξ ∈ S, ψ ξ ≠ 0) (hψ1 : ∀ ξ ∈ S, HasDerivWithinAt ψ (deriv ψ ξ) S ξ)
    (hψ2 : ∀ ξ ∈ S, HasDerivWithinAt (deriv ψ) (-a * ξ * ψ ξ) S ξ) :
    ODE.IsRiccatiSolOn (fun ξ ↦ a * ξ) 0 1 (fun ξ ↦ -deriv ψ ξ / ψ ξ) S := by
  have hric := ODE.isRiccatiSolOn_neg_div_of_quasiDeriv (p := 1) (q := fun ξ ↦ a * ξ)
    (u := ψ) (u₁ := deriv ψ) (fun _ _ ↦ one_ne_zero) hψ0
    (fun ξ hξ ↦ by simpa using hψ1 ξ hξ) (fun ξ hξ ↦ (hψ2 ξ hξ).congr_deriv (by ring))
  exact hric.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)

/-- On `(-∞, 0]`, `Ai(-a^(1/3) ξ) > 0` and `η₀` is global, smooth, and negative. -/
theorem foldRecessiveEta_well_defined_on_Iic {a : ℝ} (ha : 0 ≤ a) :
    (∀ ξ ∈ Set.Iic (0 : ℝ), 0 < foldAirySolution a ξ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (foldRecessiveEta a) (Set.Iic (0 : ℝ)) ∧
      (0 < a → ∀ ξ ∈ Set.Iic (0 : ℝ), foldRecessiveEta a ξ < 0) := by
  have hpos : ∀ ξ ∈ Set.Iic (0 : ℝ), 0 < foldAirySolution a ξ := fun ξ hξ ↦
    Real.airyAi_pos_of_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (Real.rpow_nonneg ha _)) hξ)
  have harg_cd : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : ℝ ↦ -a ^ (1 / 3 : ℝ) * ξ) :=
    contDiff_const.mul contDiff_id
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (foldRecessiveEta a) (Set.Iic (0 : ℝ)) := by
    have hfn : foldRecessiveEta a = fun ξ ↦
        (a ^ (1 / 3 : ℝ) * deriv Real.airyAi (-a ^ (1 / 3 : ℝ) * ξ)) /
          foldAirySolution a ξ := rfl
    rw [hfn]
    exact (contDiff_const.mul ((contDiff_infty_iff_deriv.mp Real.contDiff_airyAi).2.comp
      harg_cd)).contDiffOn.div (Real.contDiff_airyAi.comp harg_cd).contDiffOn
        fun ξ hξ ↦ (hpos ξ hξ).ne'
  refine ⟨hpos, hcd, fun hap ξ hξ ↦ ?_⟩
  rw [foldRecessiveEta_apply]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hap _)
    (Real.deriv_airyAi_neg_of_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (Real.rpow_nonneg ha _)) hξ))) (hpos ξ hξ)

theorem foldRecessiveEta_zero {a : ℝ} (ha : 0 < a) :
    foldRecessiveEta a 0 =
      -a ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (2 / 3) / Real.Gamma (1 / 3) := by
  rw [foldRecessiveEta_apply, mul_zero, Real.deriv_airyAi_zero, Real.airyAi_zero]
  have hG1 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG2 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h3 : (3 : ℝ) ^ (-1 / 3 : ℝ) / (3 : ℝ) ^ (-2 / 3 : ℝ) = (3 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; norm_num
  calc a ^ (1 / 3 : ℝ) * (-(3 : ℝ) ^ (-1 / 3 : ℝ) / Real.Gamma (1 / 3)) /
        ((3 : ℝ) ^ (-2 / 3 : ℝ) / Real.Gamma (2 / 3))
      = -a ^ (1 / 3 : ℝ) * ((3 : ℝ) ^ (-1 / 3 : ℝ) / (3 : ℝ) ^ (-2 / 3 : ℝ)) *
          Real.Gamma (2 / 3) / Real.Gamma (1 / 3) := by field_simp [hG1, hG2]
    _ = _ := by rw [h3]

/-- Wherever `Ai(-a^(1/3) ξ) ≠ 0`, `η₀` solves `η₀'(ξ) = η₀(ξ)² + a ξ` (`eq:fold-normal-form`).
-/
theorem foldRecessiveEta_hasDerivAt {a : ℝ} (ha : 0 ≤ a) {ξ : ℝ}
    (hne : Real.airyAi (-a ^ (1 / 3 : ℝ) * ξ) ≠ 0) :
    HasDerivAt (foldRecessiveEta a) (foldRecessiveEta a ξ ^ 2 + a * ξ) ξ := by
  have hfn : foldRecessiveEta a = fun x ↦ -deriv (foldAirySolution a) x / foldAirySolution a x :=
    funext (foldRecessiveEta_eq_neg_div a)
  rw [hfn]
  have hψ' : HasDerivAt (foldAirySolution a) (deriv (foldAirySolution a) ξ) ξ :=
    (hasDerivAt_foldAirySolution a ξ).congr_deriv (deriv_foldAirySolution a ξ).symm
  refine (((hasDerivAt_deriv_foldAirySolution ha ξ).neg).div hψ' hne).congr_deriv ?_
  have hne' : foldAirySolution a ξ ≠ 0 := hne
  dsimp only; rw [Pi.neg_apply]; field_simp [hne']; ring

theorem foldRecessiveEta_isRiccatiSolOn {a : ℝ} (ha : 0 ≤ a) {S : Set ℝ}
    (hne : ∀ ξ ∈ S, Real.airyAi (-a ^ (1 / 3 : ℝ) * ξ) ≠ 0) :
    ODE.IsRiccatiSolOn (fun ξ ↦ a * ξ) 0 1 (foldRecessiveEta a) S := by
  rw [ODE.isRiccatiSolOn_iff]
  intro ξ hξ
  refine (foldRecessiveEta_hasDerivAt ha (hne ξ hξ)).hasDerivWithinAt.congr_deriv ?_
  simp only [Pi.zero_apply, Pi.one_apply, zero_mul, add_zero, one_mul]; ring

theorem foldRecessiveEta_isRiccatiSolOn_Iic {a : ℝ} (ha : 0 ≤ a) :
    ODE.IsRiccatiSolOn (fun ξ ↦ a * ξ) 0 1 (foldRecessiveEta a) (Set.Iic 0) :=
  foldRecessiveEta_isRiccatiSolOn ha fun ξ hξ ↦
    ((foldRecessiveEta_well_defined_on_Iic ha).1 ξ hξ).ne'

/-! ### 3. Stokes connection algebra, slow-side limit, and Maslov `-π/4` phase (`App. C`) -/

/-- Upper-triangular Stokes connection matrix `[[1, i], [0, 1]]` crossing `arg z = 2π/3`. -/
def foldStokesMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 0, 1]

theorem foldStokesMatrix_def : foldStokesMatrix = !![(1 : ℂ), Complex.I; 0, 1] := by rfl

theorem foldStokesMatrix_det : foldStokesMatrix.det = 1 := by
  rw [foldStokesMatrix_def, Matrix.det_fin_two]; simp

theorem foldStokesMatrix_mulVec_recessive :
    foldStokesMatrix *ᵥ ![0, 1] = ![Complex.I, 1] := by
  ext i; fin_cases i <;> simp [foldStokesMatrix_def]

/-- WKB branch `ψ⁺(r, φ)` at `z = r exp(i φ)` (`main.tex:844, 887`). -/
def foldWkbPsiPlus (r φ : ℝ) : ℂ :=
  ((r ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp ((-(φ / 4) : ℝ) * Complex.I) *
    Complex.exp ((2 / 3 : ℂ) * ((r ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
      Complex.exp (((3 / 2 * φ) : ℝ) * Complex.I))

theorem foldWkbPsiPlus_def :
    foldWkbPsiPlus = fun r φ ↦
      ((r ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp ((-(φ / 4) : ℝ) * Complex.I) *
        Complex.exp ((2 / 3 : ℂ) * ((r ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (((3 / 2 * φ) : ℝ) * Complex.I)) := by rfl

/-- WKB branch `ψ⁻(r, φ)` at `z = r exp(i φ)` (`main.tex:844, 887`). -/
def foldWkbPsiMinus (r φ : ℝ) : ℂ :=
  ((r ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp ((-(φ / 4) : ℝ) * Complex.I) *
    Complex.exp (-(2 / 3 : ℂ) * ((r ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
      Complex.exp (((3 / 2 * φ) : ℝ) * Complex.I))

theorem foldWkbPsiMinus_def :
    foldWkbPsiMinus = fun r φ ↦
      ((r ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp ((-(φ / 4) : ℝ) * Complex.I) *
        Complex.exp (-(2 / 3 : ℂ) * ((r ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (((3 / 2 * φ) : ℝ) * Complex.I)) := by rfl

private lemma exp_real_mul_I (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- On `φ = π`, `ψ±` reduce to `|z|^(-1/4) e^(-iπ/4) e^(∓ i θ)` with `θ = 2 |z|^(3/2)/3`. -/
theorem foldWkbPsi_ray_pi (r : ℝ) :
    let θ := 2 / 3 * r ^ (3 / 2 : ℝ)
    foldWkbPsiPlus r Real.pi =
      ((r ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) *
        Complex.exp (-(θ : ℂ) * Complex.I) ∧
    foldWkbPsiMinus r Real.pi =
      ((r ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) *
        Complex.exp ((θ : ℂ) * Complex.I) := by
  intro θ
  have hexp32 : Complex.exp (((3 / 2 * Real.pi) : ℝ) * Complex.I) = -Complex.I := by
    rw [exp_real_mul_I, show 3 / 2 * Real.pi = Real.pi + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_pi, Real.cos_pi]; simp
  rw [foldWkbPsiPlus_def, foldWkbPsiMinus_def]; dsimp only; rw [hexp32]
  constructor <;> congr 1 <;> congr 1 <;> push_cast [θ] <;> ring

/-- Exact Stokes connection identity (`main.tex:875, 885–894`):
both UHP and LHP continuations from `(0, 1)` yield `2 r^(-1/4) cos(2/3 r^(3/2) - π/4)`. -/
theorem foldStokes_connection_oscillatory (r : ℝ) :
    let c := foldStokesMatrix *ᵥ ![0, 1]
    c 0 * foldWkbPsiPlus r Real.pi + c 1 * foldWkbPsiMinus r Real.pi =
      ((2 * r ^ (-1 / 4 : ℝ) * Real.cos (2 / 3 * r ^ (3 / 2 : ℝ) - Real.pi / 4) : ℝ) : ℂ) ∧
    (-Complex.I) * foldWkbPsiPlus r (-Real.pi) + foldWkbPsiMinus r (-Real.pi) =
      ((2 * r ^ (-1 / 4 : ℝ) * Real.cos (2 / 3 * r ^ (3 / 2 : ℝ) - Real.pi / 4) : ℝ) : ℂ) := by
  intro c
  set θ : ℝ := 2 / 3 * r ^ (3 / 2 : ℝ)
  have hc : c = ![Complex.I, 1] := foldStokesMatrix_mulVec_recessive
  obtain ⟨hplus, hminus⟩ := foldWkbPsi_ray_pi r
  have hi_eq : Complex.I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [exp_real_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hi_pos : Complex.I * Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) =
      Complex.exp (((Real.pi / 4) : ℝ) * Complex.I) := by
    conv_lhs => arg 1; rw [hi_eq]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hi_neg : (-Complex.I) * Complex.exp (((Real.pi / 4) : ℝ) * Complex.I) =
      Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) := by
    have hni : -Complex.I = Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
      rw [exp_real_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    conv_lhs => arg 1; rw [hni]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hcos_eq : Complex.exp (((θ - Real.pi / 4 : ℝ) : ℂ) * Complex.I) +
      Complex.exp (((-(θ - Real.pi / 4) : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.cos (θ - Real.pi / 4) : ℝ) : ℂ) := by
    rw [exp_real_mul_I, exp_real_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hexp_neg32 : Complex.exp (((3 / 2 * (-Real.pi)) : ℝ) * Complex.I) = Complex.I := by
    rw [exp_real_mul_I, show 3 / 2 * (-Real.pi) = -(Real.pi + Real.pi / 2) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.sin_pi, Real.cos_pi]; simp
  have hcomb (u v : ℂ) (hu : u = Complex.exp (((Real.pi / 4) : ℝ) * Complex.I))
      (hv : v = Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I)) :
      ((r ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * (u * Complex.exp (-(θ : ℂ) * Complex.I) +
        v * Complex.exp ((θ : ℂ) * Complex.I)) =
      ((2 * r ^ (-1 / 4 : ℝ) * Real.cos (θ - Real.pi / 4) : ℝ) : ℂ) := by
    rw [hu, hv, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : ((Real.pi / 4 : ℝ) : ℂ) * Complex.I + -(θ : ℂ) * Complex.I =
        ((-(θ - Real.pi / 4) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I =
        ((θ - Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, h2, add_comm (Complex.exp (((-(θ - Real.pi / 4) : ℝ) : ℂ) * Complex.I)), hcos_eq]
    push_cast; ring
  constructor
  · rw [hc]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hplus, hminus, one_mul]
    calc _ = ((r ^ (-1 / 4 : ℝ) : ℝ) : ℂ) *
          ((Complex.I * Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I)) *
            Complex.exp (-(θ : ℂ) * Complex.I) +
            Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) :=
          by ring
      _ = _ := hcomb _ _ hi_pos rfl
  · rw [foldWkbPsiPlus_def, foldWkbPsiMinus_def]; dsimp only
    rw [hexp_neg32, show -(-Real.pi / 4 : ℝ) = Real.pi / 4 by ring]
    have hθp : (2 / 3 : ℂ) * ((r ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I := by
      push_cast [θ]; ring
    have hθm : -(2 / 3 : ℂ) * ((r ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = -(θ : ℂ) * Complex.I := by
      push_cast [θ]; ring
    rw [hθp, hθm]
    calc _ = ((r ^ (-1 / 4 : ℝ) : ℝ) : ℂ) *
          (Complex.exp (((Real.pi / 4) : ℝ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) +
            ((-Complex.I) * Complex.exp (((Real.pi / 4) : ℝ) * Complex.I)) *
              Complex.exp ((θ : ℂ) * Complex.I)) := by ring
      _ = _ := hcomb _ _ rfl hi_neg

/-- **Asymptotic identification of the Stokes connection oscillatory branch with `2 √π Ai(-r)`**
(`main.tex:892–894`): on the ray `z = -r` (`arg z = π`),
`c 0 * foldWkbPsiPlus r π + c 1 * foldWkbPsiMinus r π = 2 √π * Real.airyAiNegLeading r`, and there
exists `C ≥ 0` such that for all `1 ≤ r`,
`‖c 0 * foldWkbPsiPlus r π + c 1 * foldWkbPsiMinus r π - (2 √π * Real.airyAi (-r) : ℂ)‖ ≤`
`  C * r ^ (-7 / 4 : ℝ)`. -/
theorem foldStokes_connection_airy_asymptotic :
    let c := foldStokesMatrix *ᵥ ![0, 1]
    (∀ r : ℝ,
      c 0 * foldWkbPsiPlus r Real.pi + c 1 * foldWkbPsiMinus r Real.pi =
        ((2 * Real.sqrt Real.pi * Real.airyAiNegLeading r : ℝ) : ℂ)) ∧
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r →
      ‖(c 0 * foldWkbPsiPlus r Real.pi + c 1 * foldWkbPsiMinus r Real.pi) -
        ((2 * Real.sqrt Real.pi * Real.airyAi (-r) : ℝ) : ℂ)‖ ≤ C * r ^ (-7 / 4 : ℝ) := by
  intro c
  have hid : ∀ r : ℝ,
      c 0 * foldWkbPsiPlus r Real.pi + c 1 * foldWkbPsiMinus r Real.pi =
        ((2 * Real.sqrt Real.pi * Real.airyAiNegLeading r : ℝ) : ℂ) := by
    intro r
    rw [(foldStokes_connection_oscillatory r).1, Real.airyAiNegLeading_def]
    congr 1
    have hpi : Real.sqrt Real.pi * (Real.sqrt Real.pi)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    calc 2 * r ^ (-1 / 4 : ℝ) * Real.cos (2 / 3 * r ^ (3 / 2 : ℝ) - Real.pi / 4)
        = 2 * (Real.sqrt Real.pi * (Real.sqrt Real.pi)⁻¹) * r ^ (-1 / 4 : ℝ) *
            Real.cos (2 / 3 * r ^ (3 / 2 : ℝ) - Real.pi / 4) := by rw [hpi, mul_one]
      _ = 2 * Real.sqrt Real.pi *
            ((Real.sqrt Real.pi)⁻¹ * r ^ (-1 / 4 : ℝ) *
              Real.cos (2 / 3 * r ^ (3 / 2 : ℝ) - Real.pi / 4)) := by ring
  refine ⟨hid, ?_⟩
  obtain ⟨C₀, hC₀, hbd⟩ := Real.exists_abs_airyAi_neg_sub_leading_le
  refine ⟨2 * Real.sqrt Real.pi * C₀, by positivity, fun r hr ↦ ?_⟩
  rw [hid r, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show 2 * Real.sqrt Real.pi * Real.airyAiNegLeading r -
        2 * Real.sqrt Real.pi * Real.airyAi (-r) =
      -(2 * Real.sqrt Real.pi) * (Real.airyAi (-r) - Real.airyAiNegLeading r) by ring,
    abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  calc 2 * Real.sqrt Real.pi * |Real.airyAi (-r) - Real.airyAiNegLeading r|
      ≤ 2 * Real.sqrt Real.pi * (C₀ * r ^ (-7 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbd r hr) (by positivity)
    _ = (2 * Real.sqrt Real.pi * C₀) * r ^ (-7 / 4 : ℝ) := by ring

private lemma sqrt_mul_abs_eq_rpow_mul_sqrt {a ξ : ℝ} (ha : 0 ≤ a) (hξ : ξ ≤ 0) :
    Real.sqrt (a * |ξ|) = a ^ (1 / 3 : ℝ) * Real.sqrt (-a ^ (1 / 3 : ℝ) * ξ) := by
  have h1 : a * |ξ| = (a ^ (1 / 3 : ℝ)) ^ 2 * (-a ^ (1 / 3 : ℝ) * ξ) := by
    rw [abs_of_nonpos hξ, show (a ^ (1 / 3 : ℝ)) ^ 2 * (-a ^ (1 / 3 : ℝ) * ξ) =
      (a ^ (1 / 3 : ℝ)) ^ 3 * (-ξ) by ring, ← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg ha _)]

private lemma sqrt_mul_pos_eq_rpow_mul_sqrt {a ξ : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (a * ξ) = a ^ (1 / 3 : ℝ) * Real.sqrt (a ^ (1 / 3 : ℝ) * ξ) := by
  have h1 : a * ξ = (a ^ (1 / 3 : ℝ)) ^ 2 * (a ^ (1 / 3 : ℝ) * ξ) := by
    rw [show (a ^ (1 / 3 : ℝ)) ^ 2 * (a ^ (1 / 3 : ℝ) * ξ) = (a ^ (1 / 3 : ℝ)) ^ 3 * ξ by ring,
      ← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg ha _)]

/-- **Slow-side asymptotic (`ξ → -∞`, `main.tex:219, 865`)**:
for `a > 0`, `η₀(ξ) / (-√(a|ξ|)) → 1` as `ξ → -∞`. -/
theorem foldRecessiveEta_tendsto_atBot {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ξ ↦ foldRecessiveEta a ξ / (-Real.sqrt (a * |ξ|))) atBot (𝓝 1) := by
  have ha13 : 0 < a ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ha _
  have harg : Tendsto (fun ξ : ℝ ↦ -a ^ (1 / 3 : ℝ) * ξ) atBot atTop := by
    simpa [neg_mul] using (tendsto_neg_atBot_atTop.const_mul_atTop ha13)
  refine (Real.tendsto_deriv_airyAi_div_mul_sqrt_atTop.comp harg).congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with ξ hξ
  rw [Function.comp_apply, foldRecessiveEta_apply, sqrt_mul_abs_eq_rpow_mul_sqrt ha.le hξ.le]
  field_simp [ha13.ne']

theorem foldRecessiveEta_le_neg_sqrt {a ξ : ℝ} (ha : 0 < a) (hξ : ξ < 0) :
    foldRecessiveEta a ξ ≤ -Real.sqrt (a * |ξ|) := by
  have ha13 : 0 < a ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ha _
  have h1 := Real.one_le_deriv_airyAi_div_neg_sqrt_mul_airyAi
    (mul_pos_of_neg_of_neg (neg_lt_zero.mpr ha13) hξ)
  have heq : foldRecessiveEta a ξ / (-Real.sqrt (a * |ξ|)) =
      deriv Real.airyAi (-a ^ (1 / 3 : ℝ) * ξ) /
        (-(Real.sqrt (-a ^ (1 / 3 : ℝ) * ξ)) * Real.airyAi (-a ^ (1 / 3 : ℝ) * ξ)) := by
    rw [foldRecessiveEta_apply, sqrt_mul_abs_eq_rpow_mul_sqrt ha.le hξ.le]
    field_simp [ha13.ne']
  rw [← heq] at h1
  have habs : 0 < |ξ| := abs_pos.mpr hξ.ne
  exact (le_div_iff_of_neg (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by positivity)))).mp
    h1 |>.trans_eq (one_mul _)

/-- Accumulated Maslov oscillatory phase `θ(ξ) = (2 √a / 3) * ξ^(3/2)` (`main.tex:226, 898`). -/
def foldMaslovPhase (a ξ : ℝ) : ℝ := 2 * Real.sqrt a / 3 * ξ ^ (3 / 2 : ℝ)

theorem foldMaslovPhase_def :
    foldMaslovPhase = fun a ξ ↦ 2 * Real.sqrt a / 3 * ξ ^ (3 / 2 : ℝ) := by rfl

@[simp] theorem foldMaslovPhase_apply (a ξ : ℝ) :
    foldMaslovPhase a ξ = 2 * Real.sqrt a / 3 * ξ ^ (3 / 2 : ℝ) := by rfl

theorem foldMaslovPhase_zero (a : ℝ) : foldMaslovPhase a 0 = 0 := by
  simp [foldMaslovPhase_apply, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]

/-- WKB phase matching `2/3 * (a^(1/3) ξ)^(3/2) = 2 √a / 3 * ξ^(3/2)` (`eq:app-osc`). -/
theorem foldMaslovPhase_eq_rescaled {a ξ : ℝ} (ha : 0 ≤ a) (hξ : 0 ≤ ξ) :
    2 / 3 * (a ^ (1 / 3 : ℝ) * ξ) ^ (3 / 2 : ℝ) = foldMaslovPhase a ξ := by
  rw [foldMaslovPhase_apply, Real.mul_rpow (Real.rpow_nonneg ha _) hξ,
    ← Real.rpow_mul ha, show (1 / 3 : ℝ) * (3 / 2) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  ring

/-- **Oscillatory-side Maslov `-π/4` asymptotic (`ξ → +∞`, `eq:eta-asym`, `main.tex:226, 902`)**.
-/
theorem foldRecessiveEta_tendsto_tan_atTop {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    Tendsto
      (fun ξ ↦ foldRecessiveEta a ξ / Real.sqrt (a * ξ) -
        Real.tan (foldMaslovPhase a ξ - Real.pi / 4))
      (atTop ⊓ 𝓟 {ξ : ℝ | δ ≤ |Real.cos (foldMaslovPhase a ξ - Real.pi / 4)|})
      (𝓝 0) := by
  set F : Filter ℝ := atTop ⊓ 𝓟 {ξ : ℝ | δ ≤ |Real.cos (foldMaslovPhase a ξ - Real.pi / 4)|}
  have ha13 : 0 < a ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ha _
  have harg : Tendsto (fun ξ : ℝ ↦ a ^ (1 / 3 : ℝ) * ξ) F atTop :=
    (tendsto_id.const_mul_atTop ha13).mono_left inf_le_left
  have hcos : ∀ᶠ ξ in F,
      δ ≤ |Real.cos (2 / 3 * (a ^ (1 / 3 : ℝ) * ξ) ^ (3 / 2 : ℝ) - Real.pi / 4)| := by
    filter_upwards [mem_inf_of_left (eventually_ge_atTop (0 : ℝ)),
      mem_inf_of_right (mem_principal_self _)] with ξ hξ0 hξc
    rwa [foldMaslovPhase_eq_rescaled ha.le hξ0]
  refine (Real.tendsto_deriv_airyAi_neg_div_airyAi_sub_tan_comp hδ harg hcos).congr' ?_
  filter_upwards [mem_inf_of_left (eventually_gt_atTop (0 : ℝ))] with ξ hξ
  rw [foldRecessiveEta_apply, sqrt_mul_pos_eq_rpow_mul_sqrt ha.le,
    foldMaslovPhase_eq_rescaled ha.le hξ.le]
  field_simp [ha13.ne']

theorem neBot_atTop_inf_foldMaslovPhase_cos_ge {a δ : ℝ} (ha : 0 < a) (hδ : δ ≤ 1) :
    NeBot (atTop ⊓ 𝓟 {ξ : ℝ | δ ≤ |Real.cos (foldMaslovPhase a ξ - Real.pi / 4)|}) := by
  set F_air : Filter ℝ :=
    atTop ⊓ 𝓟 {x : ℝ | δ ≤ |Real.cos (2 / 3 * x ^ (3 / 2 : ℝ) - Real.pi / 4)|}
  set F_fold : Filter ℝ :=
    atTop ⊓ 𝓟 {ξ : ℝ | δ ≤ |Real.cos (foldMaslovPhase a ξ - Real.pi / 4)|}
  have hnb : NeBot F_air := Real.neBot_atTop_inf_cos_ge hδ
  have ha_neg : 0 < a ^ (-1 / 3 : ℝ) := Real.rpow_pos_of_pos ha _
  set f : ℝ → ℝ := fun x ↦ a ^ (-1 / 3 : ℝ) * x
  have hf_cos : ∀ᶠ x in F_air,
      f x ∈ {ξ : ℝ | δ ≤ |Real.cos (foldMaslovPhase a ξ - Real.pi / 4)|} := by
    filter_upwards [mem_inf_of_left (eventually_ge_atTop (0 : ℝ)),
      mem_inf_of_right (mem_principal_self _)] with x hx0 hxc
    have hmul : a ^ (1 / 3 : ℝ) * f x = x := by
      dsimp only [f]; rw [← mul_assoc, ← Real.rpow_add ha,
        show (1 / 3 : ℝ) + -1 / 3 = 0 by norm_num, Real.rpow_zero, one_mul]
    change δ ≤ |Real.cos (foldMaslovPhase a (f x) - Real.pi / 4)|
    rw [← foldMaslovPhase_eq_rescaled ha.le (mul_nonneg ha_neg.le hx0), hmul]; exact hxc
  exact @Filter.Tendsto.neBot _ _ f F_air F_fold
    (tendsto_inf.mpr ⟨(tendsto_id.const_mul_atTop ha_neg).mono_left inf_le_left,
      tendsto_principal.mpr hf_cos⟩) hnb

theorem fold_unit_slope_witness :
    (∀ ξ, foldAirySolution 1 ξ = Real.airyAi (-ξ)) ∧
    (∀ ξ, foldRecessiveEta 1 ξ = deriv Real.airyAi (-ξ) / Real.airyAi (-ξ)) ∧
    (∀ ξ, foldMaslovPhase 1 ξ = 2 / 3 * ξ ^ (3 / 2 : ℝ)) ∧
    foldRecessiveEta 1 0 < 0 :=
  ⟨fun _ ↦ by simp [foldAirySolution_apply], fun _ ↦ by simp [foldRecessiveEta_apply],
    fun _ ↦ by simp [foldMaslovPhase_apply],
    (foldRecessiveEta_well_defined_on_Iic zero_le_one).2.2 zero_lt_one 0 (Set.mem_Iic.mpr le_rfl)⟩

/-- Maslov `π/4` delay of tangent nodes (guarding `cos ≠ 0` against Lean's totalized
`tan(π/2) = 0`). -/
theorem tan_sub_pi_div_four_eq_zero_iff {θ : ℝ} (hcos : Real.cos (θ - Real.pi / 4) ≠ 0) :
    Real.tan (θ - Real.pi / 4) = 0 ↔ ∃ k : ℤ, θ = Real.pi * k + Real.pi / 4 := by
  rw [Real.tan_eq_sin_div_cos, div_eq_zero_iff, or_iff_left hcos, Real.sin_eq_zero_iff]
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, by linarith⟩

theorem pi_div_four_le_of_tan_sub_pi_div_four_eq_zero {θ : ℝ} (hθ : 0 ≤ θ)
    (hcos : Real.cos (θ - Real.pi / 4) ≠ 0) (htan : Real.tan (θ - Real.pi / 4) = 0) :
    Real.pi / 4 ≤ θ := by
  obtain ⟨k, rfl⟩ := (tan_sub_pi_div_four_eq_zero_iff hcos).mp htan
  have hk : (0 : ℤ) ≤ k := by
    by_contra! hkn
    have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkn
    nlinarith [Real.pi_pos]
  have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith [Real.pi_pos]

theorem foldRecessiveEta_first_zero_lt_first_pole {a : ℝ} (ha : 0 < a) :
    let ξ_zero := a ^ (-1 / 3 : ℝ) * Real.derivAiryAiNegZero 1
    let ξ_pole := a ^ (-1 / 3 : ℝ) * Real.airyAiNegZero 1
    0 < ξ_zero ∧ ξ_zero < ξ_pole ∧
      foldRecessiveEta a ξ_zero = 0 ∧ foldAirySolution a ξ_pole = 0 := by
  intro ξ_zero ξ_pole
  have ha_neg : 0 < a ^ (-1 / 3 : ℝ) := Real.rpow_pos_of_pos ha _
  have hmul : ∀ c, a ^ (1 / 3 : ℝ) * (a ^ (-1 / 3 : ℝ) * c) = c := fun c ↦ by
    rw [← mul_assoc, ← Real.rpow_add ha, show (1 / 3 : ℝ) + -1 / 3 = 0 by norm_num,
      Real.rpow_zero, one_mul]
  refine ⟨mul_pos ha_neg (Real.derivAiryAiNegZero_pos le_rfl),
    mul_lt_mul_of_pos_left (Real.derivAiryAiNegZero_lt_airyAiNegZero le_rfl) ha_neg, ?_, ?_⟩
  · rw [foldRecessiveEta_apply, neg_mul, hmul, Real.deriv_airyAi_neg_derivAiryAiNegZero le_rfl,
      mul_zero, zero_div]
  · rw [foldAirySolution_apply, neg_mul, hmul, Real.airyAi_neg_airyAiNegZero le_rfl]

private lemma rsjFold_afterFold_fMinus_fPlus_tendsto {A B : ℝ} (hA : |1 - B| < A) :
    let τ₀ := -rsjFoldMinus A B; let a := rsjFoldSlope A B
    Tendsto (fun τ ↦ -rsjFMinus A B τ / (τ - τ₀)) (𝓝[>] τ₀) (𝓝 a) ∧
      Tendsto (rsjFPlus A B) (𝓝[>] τ₀) (𝓝 1) := by
  intro τ₀ a
  have hAp : A ≠ 0 := ((abs_nonneg _).trans_lt hA).ne'
  have h1 : |(1 - B) / A| ≤ 1 := by
    rw [abs_div, abs_of_pos ((abs_nonneg _).trans_lt hA), div_le_one ((abs_nonneg _).trans_lt hA)]
    exact hA.le
  have hder : HasDerivAt (rsjFMinus A B) (-a) τ₀ := (hasDerivAt_rsjFMinus A B τ₀).congr_deriv
    (by rw [← deriv_rsjFMinus, deriv_rsjFMinus_neg_foldMinus A B])
  have hsl : Tendsto (fun τ ↦ (rsjFMinus A B τ - rsjFMinus A B τ₀) / (τ - τ₀))
      (𝓝[>] τ₀) (𝓝 (-a)) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hder).mono_left
      (nhdsWithin_mono τ₀ fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ _; simp [slope_def_field]
  have hfm : Tendsto (fun τ ↦ -rsjFMinus A B τ / (τ - τ₀)) (𝓝[>] τ₀) (𝓝 a) := by
    have hneg := hsl.neg; rw [neg_neg] at hneg
    refine hneg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ _
    rw [rsjFMinus_neg_foldMinus hAp h1, sub_zero, neg_div]
  have hfp : Tendsto (rsjFPlus A B) (𝓝[>] τ₀) (𝓝 1) := by
    rw [← rsjFPlus_neg_foldMinus hAp h1]
    exact (contDiff_rsjFPlus A B).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨hfm, hfp⟩

/-- Local WKB amplitude and phase matching near `τ₀ = -τ₋` (`eq:after-fold`, `main.tex:231–239`).
-/
theorem rsjFold_afterFold_amplitude_tendsto {A B : ℝ} (hA : |1 - B| < A) :
    let τ₀ := -rsjFoldMinus A B; let a := rsjFoldSlope A B
    Tendsto (fun τ ↦ Real.sqrt (-rsjFMinus A B τ / rsjFPlus A B τ) /
      Real.sqrt (a * (τ - τ₀))) (𝓝[>] τ₀) (𝓝 1) := by
  intro τ₀ a
  obtain ⟨hfm, hfp⟩ := rsjFold_afterFold_fMinus_fPlus_tendsto hA
  have hap : 0 < a := rsjFoldSlope_pos hA
  have hrat : Tendsto (fun τ ↦ (-rsjFMinus A B τ / (τ - τ₀)) / (rsjFPlus A B τ * a))
      (𝓝[>] τ₀) (𝓝 (a / (1 * a))) := hfm.div (hfp.mul_const a) (by simp [hap.ne'])
  rw [one_mul, div_self hap.ne'] at hrat
  refine (hrat.sqrt.congr' ?_).trans (by simp)
  filter_upwards [self_mem_nhdsWithin,
    hfp.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with
    τ (hτ : τ₀ < τ) hfp_pos
  have hsub : 0 < τ - τ₀ := sub_pos.mpr hτ
  rw [← Real.sqrt_div' _ (mul_pos hap hsub).le]
  congr 1; field_simp [hfp_pos.ne', hap.ne', hsub.ne']

theorem rsjFold_afterFold_phase_tendsto {A B : ℝ} (hA : |1 - B| < A) :
    let τ₀ := -rsjFoldMinus A B; let a := rsjFoldSlope A B
    Tendsto (fun τ ↦ (∫ t in τ₀..τ, Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t)) /
      (2 * Real.sqrt a / 3 * (τ - τ₀) ^ (3 / 2 : ℝ))) (𝓝[>] τ₀) (𝓝 1) := by
  intro τ₀ a
  have hAp : A ≠ 0 := ((abs_nonneg _).trans_lt hA).ne'
  have h1 : |(1 - B) / A| ≤ 1 := by
    rw [abs_div, abs_of_pos ((abs_nonneg _).trans_lt hA), div_le_one ((abs_nonneg _).trans_lt hA)]
    exact hA.le
  obtain ⟨hfm, hfp⟩ := rsjFold_afterFold_fMinus_fPlus_tendsto hA
  have hap : 0 < a := rsjFoldSlope_pos hA
  have hq : Tendsto (fun t ↦ Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t) /
      Real.sqrt (a * (t - τ₀))) (𝓝[>] τ₀) (𝓝 1) := by
    have hrat := (hfp.mul hfm).div_const a
    rw [one_mul, div_self hap.ne'] at hrat
    refine (hrat.sqrt.congr' ?_).trans (by simp)
    filter_upwards [self_mem_nhdsWithin] with t (ht : τ₀ < t)
    rw [← Real.sqrt_div' _ (mul_pos hap (sub_pos.mpr ht)).le]
    congr 1; dsimp only [τ₀]; field_simp [hap.ne', (sub_pos.mpr ht).ne']
  have hint_model (τ : ℝ) :
      ∫ t in τ₀..τ, Real.sqrt (a * (t - τ₀)) = 2 * Real.sqrt a / 3 * (τ - τ₀) ^ (3 / 2 : ℝ) := by
    have hsub_eq : ∫ t in τ₀..τ, Real.sqrt (a * (t - τ₀)) =
        ∫ u in (0 : ℝ)..(τ - τ₀), Real.sqrt (a * u) := by
      simpa [sub_self] using (intervalIntegral.integral_comp_sub_right
        (fun u ↦ Real.sqrt (a * u)) τ₀ (a := τ₀) (b := τ))
    have hcongr : ∫ u in (0 : ℝ)..(τ - τ₀), Real.sqrt (a * u) =
        ∫ u in (0 : ℝ)..(τ - τ₀), Real.sqrt a * u ^ (1 / 2 : ℝ) :=
      intervalIntegral.integral_congr fun u _ ↦ by rw [Real.sqrt_mul hap.le, Real.sqrt_eq_rpow u]
    rw [hsub_eq, hcongr, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
      Real.zero_rpow (by norm_num), sub_zero, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
    ring
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_bd⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hq (min (ε / 2) 1) (lt_min (half_pos hε) one_pos)
  refine ⟨δ, hδ_pos, fun τ (hτ : τ₀ < τ) hτ_dist ↦ ?_⟩
  have hsub_pos : 0 < τ - τ₀ := sub_pos.mpr hτ
  have hden_pos : 0 < 2 * Real.sqrt a / 3 * (τ - τ₀) ^ (3 / 2 : ℝ) := by positivity
  have hpt : ∀ t ∈ Set.Icc τ₀ τ,
      (1 - ε / 2) * Real.sqrt (a * (t - τ₀)) ≤ Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t) ∧
      Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t) ≤ (1 + ε / 2) * Real.sqrt (a * (t - τ₀)) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_gt
    · rw [sub_self, mul_zero, Real.sqrt_zero, mul_zero, mul_zero,
        rsjFMinus_neg_foldMinus hAp h1, mul_zero, Real.sqrt_zero]
      exact ⟨le_rfl, le_rfl⟩
    · have htd : dist t τ₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)]
        rw [Real.dist_eq, abs_of_pos hsub_pos] at hτ_dist; linarith [ht.2]
      have hqt := hδ_bd ht_gt htd
      rw [Real.dist_eq, abs_lt] at hqt
      have hspos : 0 < Real.sqrt (a * (t - τ₀)) :=
        Real.sqrt_pos.mpr (mul_pos hap (sub_pos.mpr ht_gt))
      exact ⟨((lt_div_iff₀ hspos).mp (by linarith [min_le_left (ε / 2) 1, hqt.1])).le,
        ((div_lt_iff₀ hspos).mp (by linarith [min_le_left (ε / 2) 1, hqt.2])).le⟩
  have hI_f : IntervalIntegrable (fun t ↦ Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t))
      MeasureTheory.volume τ₀ τ :=
    ((Continuous.sqrt ((contDiff_rsjFPlus A B).continuous.neg.mul
      (contDiff_rsjFMinus A B).continuous)).continuousOn).intervalIntegrable
  have hI_m : IntervalIntegrable (fun t ↦ Real.sqrt (a * (t - τ₀)))
      MeasureTheory.volume τ₀ τ :=
    (show Continuous (fun t ↦ Real.sqrt (a * (t - τ₀))) by fun_prop).continuousOn.intervalIntegrable
  have hlo : 1 - ε / 2 ≤ (∫ t in τ₀..τ, Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t)) /
      (2 * Real.sqrt a / 3 * (τ - τ₀) ^ (3 / 2 : ℝ)) :=
    (le_div_iff₀ hden_pos).mpr <| by
      rw [← hint_model τ, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hτ.le (hI_m.const_mul _) hI_f fun t ht ↦ (hpt t ht).1
  have hhi : (∫ t in τ₀..τ, Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t)) /
      (2 * Real.sqrt a / 3 * (τ - τ₀) ^ (3 / 2 : ℝ)) ≤ 1 + ε / 2 :=
    (div_le_iff₀ hden_pos).mpr <| by
      rw [← hint_model τ, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hτ.le hI_f (hI_m.const_mul _) fun t ht ↦ (hpt t ht).2
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma rsjFold_afterFold_phase_remainder_bound {A B : ℝ} (hA : |1 - B| < A) :
    let τ₀ := -rsjFoldMinus A B; let a := rsjFoldSlope A B
    ∃ C > 0, ∃ δ > 0, ∀ τ : ℝ, τ₀ ≤ τ → τ - τ₀ < δ →
      |(∫ t in τ₀..τ, Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t)) -
        2 * Real.sqrt a / 3 * (τ - τ₀) ^ (3 / 2 : ℝ)| ≤
        C * (τ - τ₀) ^ (5 / 2 : ℝ) := by
  intro τ₀ a
  have hAp : A ≠ 0 := ((abs_nonneg _).trans_lt hA).ne'
  have h1 : |(1 - B) / A| ≤ 1 := by
    rw [abs_div, abs_of_pos ((abs_nonneg _).trans_lt hA), div_le_one ((abs_nonneg _).trans_lt hA)]
    exact hA.le
  have ha : 0 < a := rsjFoldSlope_pos hA
  have hf_taylor := rsjFMinus_fold_taylor_bound hAp h1
  set M : ℝ := 1 / 2 + |A| / 2 + |A| / (4 * a) + |A| ^ 2 / (8 * a) + 1
  have hM_pos : 0 < M := by positivity
  set δ : ℝ := min 1 (1 / (2 * M))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos one_pos (by positivity))
  refine ⟨M * Real.sqrt a, mul_pos hM_pos (Real.sqrt_pos.mpr ha), δ, hδ_pos, fun τ hτ hlt ↦ ?_⟩
  have hpt : ∀ t ∈ Set.Icc τ₀ τ,
      |Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t) - Real.sqrt (a * (t - τ₀))| ≤
        M * Real.sqrt a * (t - τ₀) ^ (3 / 2 : ℝ) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_gt
    · rw [sub_self, mul_zero, Real.sqrt_zero, rsjFMinus_neg_foldMinus hAp h1, mul_zero,
        Real.sqrt_zero, sub_zero, abs_zero]
      exact mul_nonneg (mul_nonneg hM_pos.le (Real.sqrt_nonneg a)) (Real.rpow_nonneg le_rfl _)
    · have ht_sub : 0 < t - τ₀ := sub_pos.mpr ht_gt
      have ht_δ : t - τ₀ < δ := lt_of_le_of_lt (sub_le_sub_right ht.2 τ₀) hlt
      have ht_1 : t - τ₀ < 1 := ht_δ.trans_le (min_le_left _ _)
      have hfm_b := (hf_taylor t).1
      have hfp_b := (hf_taylor t).2
      have hfm_b' : |-rsjFMinus A B t - a * (t - τ₀)| ≤ (|A| / 4) * (t - τ₀) ^ 2 := by
        rw [show -rsjFMinus A B t - a * (t - τ₀) = -(rsjFMinus A B t - a * (τ₀ - t)) by ring,
          abs_neg]
        exact hfm_b
      have hfp_b' : |rsjFPlus A B t - 1| ≤ (|A| / 2) * (t - τ₀) := by
        rw [abs_of_pos ht_sub] at *
        simpa [τ₀] using hfp_b
      have hdiff_id : (-rsjFPlus A B t * rsjFMinus A B t) - a * (t - τ₀) =
          (rsjFPlus A B t - 1) * (-rsjFMinus A B t - a * (t - τ₀)) +
            a * (t - τ₀) * (rsjFPlus A B t - 1) + (-rsjFMinus A B t - a * (t - τ₀)) := by
        ring
      have hnum_bd : |(-rsjFPlus A B t * rsjFMinus A B t) - a * (t - τ₀)| ≤
          (|A| ^ 2 / 8 + a * |A| / 2 + |A| / 4) * (t - τ₀) ^ 2 := by
        have htri : |(-rsjFPlus A B t * rsjFMinus A B t) - a * (t - τ₀)| ≤
            (|A| / 2 * (t - τ₀)) * (|A| / 4 * (t - τ₀) ^ 2) +
              (a * (t - τ₀)) * (|A| / 2 * (t - τ₀)) + (|A| / 4) * (t - τ₀) ^ 2 := by
          rw [hdiff_id]
          refine (abs_add_le _ _).trans
            (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hfm_b')
          · rw [abs_mul]; exact mul_le_mul hfp_b' hfm_b' (abs_nonneg _) (by positivity)
          · rw [abs_mul, abs_of_pos (mul_pos ha ht_sub)]
            exact mul_le_mul_of_nonneg_left hfp_b' (mul_pos ha ht_sub).le
        have hsq : (t - τ₀) ^ 3 ≤ (t - τ₀) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (|A|)]
      have hpos_m : 0 < Real.sqrt (a * (t - τ₀)) := Real.sqrt_pos.mpr (mul_pos ha ht_sub)
      have hden_bd : |(-rsjFPlus A B t * rsjFMinus A B t) - a * (t - τ₀)| ≤
          M * a * (t - τ₀) ^ 2 := by
        refine hnum_bd.trans ?_
        have hc : |A| ^ 2 / 8 + a * |A| / 2 + |A| / 4 ≤ M * a := by
          have hMa : M * a = a / 2 + a * |A| / 2 + |A| / 4 + |A| ^ 2 / 8 + a := by
            dsimp only [M]; field_simp [ha.ne']
          linarith [ha]
        exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      have hpos_f : 0 ≤ -rsjFPlus A B t * rsjFMinus A B t := by
        have hlt1 : M * a * (t - τ₀) ^ 2 ≤ a * (t - τ₀) := by
          have hmt : M * (t - τ₀) ≤ 1 / 2 := by
            have hlt_inv : t - τ₀ < 1 / (2 * M) := ht_δ.trans_le (min_le_right _ _)
            have := (lt_div_iff₀ (by positivity : 0 < 2 * M)).mp hlt_inv
            linarith
          nlinarith [mul_pos ha ht_sub]
        linarith [(abs_le.mp (hden_bd.trans hlt1)).1]
      have hsum_pos :
          0 < Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t) + Real.sqrt (a * (t - τ₀)) :=
        add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hpos_m
      have hmul_id : |Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t) - Real.sqrt (a * (t - τ₀))| *
          (Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t) + Real.sqrt (a * (t - τ₀))) =
          |(-rsjFPlus A B t * rsjFMinus A B t) - a * (t - τ₀)| := by
        rw [← abs_of_pos hsum_pos, ← abs_mul,
          show (Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t) - Real.sqrt (a * (t - τ₀))) *
              (Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t) + Real.sqrt (a * (t - τ₀))) =
            Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t) ^ 2 -
              Real.sqrt (a * (t - τ₀)) ^ 2 by ring,
          Real.sq_sqrt hpos_f, Real.sq_sqrt (mul_pos ha ht_sub).le]
      have hden_ge : Real.sqrt (a * (t - τ₀)) ≤
          Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t) + Real.sqrt (a * (t - τ₀)) :=
        le_add_of_nonneg_left (Real.sqrt_nonneg _)
      have hquot : |Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t) - Real.sqrt (a * (t - τ₀))| ≤
          |(-rsjFPlus A B t * rsjFMinus A B t) - a * (t - τ₀)| / Real.sqrt (a * (t - τ₀)) := by
        rw [le_div_iff₀ hpos_m]
        exact (mul_le_mul_of_nonneg_left hden_ge (abs_nonneg _)).trans_eq hmul_id
      refine hquot.trans ((div_le_div_of_nonneg_right hden_bd hpos_m.le).trans_eq ?_)
      rw [Real.sqrt_mul ha.le, Real.sqrt_eq_rpow (t - τ₀)]
      have hrp : (t - τ₀) ^ 2 / (t - τ₀) ^ (1 / 2 : ℝ) = (t - τ₀) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (t - τ₀) 2, ← Real.rpow_sub ht_sub]
        norm_num
      have hasr : a / Real.sqrt a = Real.sqrt a := by
        rw [div_eq_iff (Real.sqrt_pos.mpr ha).ne', Real.mul_self_sqrt ha.le]
      calc M * a * (t - τ₀) ^ 2 / (Real.sqrt a * (t - τ₀) ^ (1 / 2 : ℝ))
          = M * (a / Real.sqrt a) * ((t - τ₀) ^ 2 / (t - τ₀) ^ (1 / 2 : ℝ)) := by ring
        _ = M * Real.sqrt a * (t - τ₀) ^ (3 / 2 : ℝ) := by rw [hasr, hrp]
  have hint_model :
      ∫ t in τ₀..τ, Real.sqrt (a * (t - τ₀)) = 2 * Real.sqrt a / 3 * (τ - τ₀) ^ (3 / 2 : ℝ) := by
    have hsub_eq : ∫ t in τ₀..τ, Real.sqrt (a * (t - τ₀)) =
        ∫ u in (0 : ℝ)..(τ - τ₀), Real.sqrt (a * u) := by
      simpa [sub_self] using (intervalIntegral.integral_comp_sub_right
        (fun u ↦ Real.sqrt (a * u)) τ₀ (a := τ₀) (b := τ))
    have hcongr : ∫ u in (0 : ℝ)..(τ - τ₀), Real.sqrt (a * u) =
        ∫ u in (0 : ℝ)..(τ - τ₀), Real.sqrt a * u ^ (1 / 2 : ℝ) :=
      intervalIntegral.integral_congr fun u _ ↦ by rw [Real.sqrt_mul ha.le, Real.sqrt_eq_rpow u]
    rw [hsub_eq, hcongr, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
      Real.zero_rpow (by norm_num), sub_zero, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
    ring
  have hint_rhs :
      ∫ t in τ₀..τ, M * Real.sqrt a * (t - τ₀) ^ (3 / 2 : ℝ) =
        (2 / 5 * M * Real.sqrt a) * (τ - τ₀) ^ (5 / 2 : ℝ) := by
    have hsub_eq : ∫ t in τ₀..τ, M * Real.sqrt a * (t - τ₀) ^ (3 / 2 : ℝ) =
        ∫ u in (0 : ℝ)..(τ - τ₀), M * Real.sqrt a * u ^ (3 / 2 : ℝ) := by
      simpa [sub_self] using (intervalIntegral.integral_comp_sub_right
        (fun u ↦ M * Real.sqrt a * u ^ (3 / 2 : ℝ)) τ₀ (a := τ₀) (b := τ))
    rw [hsub_eq, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
      Real.zero_rpow (by norm_num), sub_zero, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num]
    ring
  have hI_f : IntervalIntegrable (fun t ↦ Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t))
      MeasureTheory.volume τ₀ τ :=
    ((Continuous.sqrt ((contDiff_rsjFPlus A B).continuous.neg.mul
      (contDiff_rsjFMinus A B).continuous)).continuousOn).intervalIntegrable
  have hI_m : IntervalIntegrable (fun t ↦ Real.sqrt (a * (t - τ₀)))
      MeasureTheory.volume τ₀ τ :=
    (show Continuous (fun t ↦ Real.sqrt (a * (t - τ₀))) by fun_prop).continuousOn.intervalIntegrable
  have hI_r : IntervalIntegrable (fun t ↦ M * Real.sqrt a * (t - τ₀) ^ (3 / 2 : ℝ))
      MeasureTheory.volume τ₀ τ := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.mul (ContinuousOn.rpow_const
      (continuous_id.sub continuous_const).continuousOn (fun _ _ ↦ Or.inr (by norm_num)))
  have hsub_int :
      (∫ t in τ₀..τ, Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t)) -
        2 * Real.sqrt a / 3 * (τ - τ₀) ^ (3 / 2 : ℝ) =
      ∫ t in τ₀..τ, (Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t) - Real.sqrt (a * (t - τ₀))) := by
    rw [← hint_model, intervalIntegral.integral_sub hI_f hI_m]
  rw [hsub_int]
  have habs_int :
      |∫ t in τ₀..τ, (Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t) - Real.sqrt (a * (t - τ₀)))| ≤
        ∫ t in τ₀..τ, M * Real.sqrt a * (t - τ₀) ^ (3 / 2 : ℝ) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hτ).trans ?_
    exact intervalIntegral.integral_mono_on hτ (hI_f.sub hI_m).abs hI_r fun t ht ↦ hpt t ht
  rw [hint_rhs] at habs_int
  have hle_M : 2 / 5 * M * Real.sqrt a ≤ M * Real.sqrt a := by nlinarith [Real.sqrt_nonneg a]
  exact habs_int.trans (mul_le_mul_of_nonneg_right hle_M (Real.rpow_nonneg (sub_nonneg.mpr hτ) _))

/-- **Exact `eq:after-fold` rescaling and joint-parameter overlap-regime matched WKB asymptotic
(`main.tex:231–238`)**:
for `|1 - B| < A`, `τ₀ = -rsjFoldMinus A B`, `a = rsjFoldSlope A B > 0`:
1. Exact fold phase identity (`0 < ω`, `τ₀ ≤ τ`):
   `foldMaslovPhase a (ω ^ (-2 / 3 : ℝ) * (τ - τ₀)) = (2 √a / 3 * (τ - τ₀) ^ (3/2)) / ω`;
2. **Joint overlap-regime matching (`ω → 0⁺`, `τ → τ₀⁺`, `ω^{-2/3}(τ - τ₀) → +∞`,
   `(τ - τ₀)^{5/2} / ω → 0`)**: for any family `(τ i, ω i)` along any filter `l` (over
   `{ι : Type*}`) in the Airy–WKB overlap wedge `ω^{2/3} ≪ τ - τ₀ ≪ ω^{2/5}` staying away
   from the exact outer phase poles `δ ≤ |cos(ω⁻¹ ∫_{τ₀}^τ √(-f₊ f₋) - π/4)|`:
   `(ω i)^(1/3) * foldRecessiveEta a ((ω i)^(-2/3) * (τ i - τ₀)) / √(-f₋(τ i)/f₊(τ i)) -`
   `  tan((ω i)⁻¹ * ∫ t in τ₀..τ i, √(-f₊(t) f₋(t)) - π/4) → 0`;
3. **Explicit overlap witness (`ω n = (n : ℝ)⁻¹`, `τ n = τ₀ + (n : ℝ)^(-1/2)`)**: confirms the
   joint overlap hypotheses (`ω n → 0⁺`, `τ n → τ₀⁺`, `(ω n)^(-2/3)(τ n - τ₀) = n^(1/6) → +∞`,
   `(τ n - τ₀)^(5/2) / ω n = n^(-1/4) → 0`) are consistent and realizable (`NeBot atTop`). -/
theorem rsjFold_afterFold_matched_asymptotic {A B : ℝ} (hA : |1 - B| < A) :
    let τ₀ := -rsjFoldMinus A B; let a := rsjFoldSlope A B
    (∀ ω τ : ℝ, 0 < ω → τ₀ ≤ τ →
      foldMaslovPhase a (ω ^ (-2 / 3 : ℝ) * (τ - τ₀)) =
        (2 * Real.sqrt a / 3 * (τ - τ₀) ^ (3 / 2 : ℝ)) / ω) ∧
    (∀ {ι : Type*} {l : Filter ι} (τ ω : ι → ℝ) (δ : ℝ), 0 < δ →
      Tendsto τ l (𝓝[>] τ₀) →
      Tendsto ω l (𝓝[>] 0) →
      Tendsto (fun i ↦ ω i ^ (-2 / 3 : ℝ) * (τ i - τ₀)) l atTop →
      Tendsto (fun i ↦ (τ i - τ₀) ^ (5 / 2 : ℝ) / ω i) l (𝓝 0) →
      (∀ᶠ i in l,
        δ ≤ |Real.cos ((ω i)⁻¹ *
          (∫ t in τ₀..τ i, Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t)) - Real.pi / 4)|) →
      Tendsto (fun i ↦
        ((ω i) ^ (1 / 3 : ℝ) * foldRecessiveEta a ((ω i) ^ (-2 / 3 : ℝ) * (τ i - τ₀))) /
          Real.sqrt (-rsjFMinus A B (τ i) / rsjFPlus A B (τ i)) -
          Real.tan ((ω i)⁻¹ *
            (∫ t in τ₀..τ i, Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t)) -
              Real.pi / 4)) l (𝓝 0)) ∧
    (let τw : ℕ → ℝ := fun n ↦ τ₀ + (n : ℝ) ^ (-1 / 2 : ℝ)
     let ωw : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹
     Tendsto τw atTop (𝓝[>] τ₀) ∧
       Tendsto ωw atTop (𝓝[>] 0) ∧
       Tendsto (fun n ↦ ωw n ^ (-2 / 3 : ℝ) * (τw n - τ₀)) atTop atTop ∧
       Tendsto (fun n ↦ (τw n - τ₀) ^ (5 / 2 : ℝ) / ωw n) atTop (𝓝 0)) := by
  intro τ₀ a
  have ha_pos : 0 < a := rsjFoldSlope_pos hA
  have hphase : ∀ ω τ : ℝ, 0 < ω → τ₀ ≤ τ →
      foldMaslovPhase a (ω ^ (-2 / 3 : ℝ) * (τ - τ₀)) =
        (2 * Real.sqrt a / 3 * (τ - τ₀) ^ (3 / 2 : ℝ)) / ω := by
    intro ω τ hω hτ
    rw [foldMaslovPhase_apply, Real.mul_rpow (Real.rpow_nonneg hω.le _) (sub_nonneg.mpr hτ),
      ← Real.rpow_mul hω.le, show (-2 / 3 : ℝ) * (3 / 2) = -1 by norm_num, Real.rpow_neg_one]
    ring
  refine ⟨hphase, ?_, ?_⟩
  · intro ι l τ ω δ hδ hτ hω hξ_top hrem_zero hcos_outer
    let ξ : ι → ℝ := fun i ↦ ω i ^ (-2 / 3 : ℝ) * (τ i - τ₀)
    let θ_fold : ι → ℝ := fun i ↦ foldMaslovPhase a (ξ i)
    let θ_exact : ι → ℝ := fun i ↦
      (ω i)⁻¹ * (∫ t in τ₀..τ i, Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t))
    obtain ⟨C, _, δ₀, hδ₀_pos, hrem_bd⟩ := rsjFold_afterFold_phase_remainder_bound hA
    have hθ_diff_zero : Tendsto (fun i ↦ θ_exact i - θ_fold i) l (𝓝 0) := by
      have htau_mem : ∀ᶠ i in l, τ i ∈ Set.Ioo τ₀ (τ₀ + δ₀) :=
        hτ (Ioo_mem_nhdsGT (by linarith [hδ₀_pos]))
      have hω_pos : ∀ᶠ i in l, 0 < ω i := hω self_mem_nhdsWithin
      have hbnd : ∀ᶠ i in l, ‖θ_exact i - θ_fold i‖ ≤ C * ((τ i - τ₀) ^ (5 / 2 : ℝ) / ω i) := by
        filter_upwards [htau_mem, hω_pos] with i hti hωi
        have hp_eq := hphase (ω i) (τ i) hωi hti.1.le
        have hrem := hrem_bd (τ i) hti.1.le (by linarith [hti.2])
        have hdiff_eq : θ_exact i - θ_fold i =
            ((∫ t in τ₀..τ i, Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t)) -
              2 * Real.sqrt a / 3 * (τ i - τ₀) ^ (3 / 2 : ℝ)) / ω i := by
          dsimp only [θ_exact, θ_fold, ξ]
          rw [hp_eq]
          field_simp [hωi.ne']
        rw [Real.norm_eq_abs, hdiff_eq, abs_div, abs_of_pos hωi]
        calc |(∫ t in τ₀..τ i, Real.sqrt (-rsjFPlus A B t * rsjFMinus A B t)) -
              2 * Real.sqrt a / 3 * (τ i - τ₀) ^ (3 / 2 : ℝ)| / ω i
            ≤ (C * (τ i - τ₀) ^ (5 / 2 : ℝ)) / ω i :=
              div_le_div_of_nonneg_right hrem hωi.le
          _ = C * ((τ i - τ₀) ^ (5 / 2 : ℝ) / ω i) := by ring
      have hC_lim : Tendsto (fun i ↦ C * ((τ i - τ₀) ^ (5 / 2 : ℝ) / ω i)) l (𝓝 0) := by
        simpa using hrem_zero.const_mul C
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_lim
          (Eventually.of_forall fun i ↦ norm_nonneg _) hbnd)
    have hcos_fold : ∀ᶠ i in l, δ / 2 ≤ |Real.cos (θ_fold i - Real.pi / 4)| := by
      have hev_diff : ∀ᶠ i in l, |θ_exact i - θ_fold i| < δ / 2 := by
        have ht_norm := tendsto_zero_iff_norm_tendsto_zero.mp hθ_diff_zero
        exact ht_norm.eventually (eventually_lt_nhds (half_pos hδ))
      filter_upwards [hcos_outer, hev_diff] with i hci hdi
      have hci' : δ ≤ |Real.cos (θ_exact i - Real.pi / 4)| := by simpa only [θ_exact] using hci
      have hlip : |Real.cos (θ_exact i - Real.pi / 4) - Real.cos (θ_fold i - Real.pi / 4)| ≤
          |θ_exact i - θ_fold i| := by
        simpa [Real.dist_eq, sub_sub_sub_cancel_right] using
          Real.abs_cos_sub_cos_le (θ_exact i - Real.pi / 4) (θ_fold i - Real.pi / 4)
      have htri : |Real.cos (θ_exact i - Real.pi / 4)| ≤
          |Real.cos (θ_fold i - Real.pi / 4)| +
            |Real.cos (θ_exact i - Real.pi / 4) - Real.cos (θ_fold i - Real.pi / 4)| := by
        simpa [sub_add_cancel] using abs_add_le (Real.cos (θ_exact i - Real.pi / 4) -
          Real.cos (θ_fold i - Real.pi / 4)) (Real.cos (θ_fold i - Real.pi / 4)) |>.trans_eq
          (add_comm _ _)
      linarith
    have hF_map : Tendsto ξ l
        (atTop ⊓ 𝓟 {x : ℝ | δ / 2 ≤ |Real.cos (foldMaslovPhase a x - Real.pi / 4)|}) :=
      tendsto_inf.mpr ⟨hξ_top, tendsto_principal.mpr hcos_fold⟩
    have h_airy_tan : Tendsto (fun i ↦
        foldRecessiveEta a (ξ i) / Real.sqrt (a * ξ i) - Real.tan (θ_fold i - Real.pi / 4))
        l (𝓝 0) :=
      (foldRecessiveEta_tendsto_tan_atTop ha_pos (half_pos hδ)).comp hF_map
    have htan_bd : ∀ᶠ i in l, |Real.tan (θ_fold i - Real.pi / 4)| ≤ 2 / δ := by
      filter_upwards [hcos_fold] with i hci
      have hcos_pos : 0 < |Real.cos (θ_fold i - Real.pi / 4)| := (half_pos hδ).trans_le hci
      rw [Real.tan_eq_sin_div_cos, abs_div]
      calc |Real.sin (θ_fold i - Real.pi / 4)| / |Real.cos (θ_fold i - Real.pi / 4)|
          ≤ 1 / |Real.cos (θ_fold i - Real.pi / 4)| :=
            div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hcos_pos.le
        _ ≤ 1 / (δ / 2) := one_div_le_one_div_of_le (half_pos hδ) hci
        _ = 2 / δ := by ring
    have h_eta_bd : ∀ᶠ i in l, |foldRecessiveEta a (ξ i) / Real.sqrt (a * ξ i)| ≤ 2 / δ + 1 := by
      have hdiff_one : ∀ᶠ i in l,
          |foldRecessiveEta a (ξ i) / Real.sqrt (a * ξ i) -
            Real.tan (θ_fold i - Real.pi / 4)| < 1 :=
        (tendsto_zero_iff_norm_tendsto_zero.mp h_airy_tan).eventually (eventually_lt_nhds one_pos)
      filter_upwards [htan_bd, hdiff_one] with i hti hdi
      have htri : |foldRecessiveEta a (ξ i) / Real.sqrt (a * ξ i)| ≤
          |foldRecessiveEta a (ξ i) / Real.sqrt (a * ξ i) - Real.tan (θ_fold i - Real.pi / 4)| +
            |Real.tan (θ_fold i - Real.pi / 4)| := by
        simpa [sub_add_cancel] using abs_add_le
          (foldRecessiveEta a (ξ i) / Real.sqrt (a * ξ i) - Real.tan (θ_fold i - Real.pi / 4))
          (Real.tan (θ_fold i - Real.pi / 4))
      linarith
    have hamp_inv : Tendsto (fun i ↦
        Real.sqrt (a * (τ i - τ₀)) / Real.sqrt (-rsjFMinus A B (τ i) / rsjFPlus A B (τ i)))
        l (𝓝 1) := by
      have h1 := ((rsjFold_afterFold_amplitude_tendsto hA).comp hτ).inv₀ one_ne_zero
      simpa only [Function.comp_apply, inv_div, inv_one, τ₀, a] using h1
    have hamp_ratio_zero : Tendsto (fun i ↦
        Real.sqrt (a * (τ i - τ₀)) / Real.sqrt (-rsjFMinus A B (τ i) / rsjFPlus A B (τ i)) - 1)
        l (𝓝 0) := by
      simpa [sub_self] using hamp_inv.sub_const (1 : ℝ)
    have h_amp_sub : Tendsto (fun i ↦
        ((ω i) ^ (1 / 3 : ℝ) * foldRecessiveEta a (ξ i)) /
          Real.sqrt (-rsjFMinus A B (τ i) / rsjFPlus A B (τ i)) -
          foldRecessiveEta a (ξ i) / Real.sqrt (a * ξ i)) l (𝓝 0) := by
      have hprod_zero : Tendsto (fun i ↦
          (foldRecessiveEta a (ξ i) / Real.sqrt (a * ξ i)) *
            (Real.sqrt (a * (τ i - τ₀)) /
              Real.sqrt (-rsjFMinus A B (τ i) / rsjFPlus A B (τ i)) - 1)) l (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hnorm_lim : Tendsto (fun i ↦
            (2 / δ + 1) * ‖Real.sqrt (a * (τ i - τ₀)) /
              Real.sqrt (-rsjFMinus A B (τ i) / rsjFPlus A B (τ i)) - 1‖) l (𝓝 0) := by
          simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hamp_ratio_zero).const_mul (2 / δ + 1)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm_lim
          (Eventually.of_forall fun i ↦ norm_nonneg _) ?_
        filter_upwards [h_eta_bd] with i hei
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hei (norm_nonneg _)
      have hev_rat_pos : ∀ᶠ i in l,
          (0 : ℝ) < Real.sqrt (-rsjFMinus A B (τ i) / rsjFPlus A B (τ i)) /
            Real.sqrt (a * (τ i - τ₀)) :=
        ((rsjFold_afterFold_amplitude_tendsto hA).comp hτ).eventually
          (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))
      refine hprod_zero.congr' ?_
      filter_upwards [hω self_mem_nhdsWithin, hτ self_mem_nhdsWithin, hev_rat_pos] with i
        (hωi : 0 < ω i) (hτi : τ₀ < τ i) hrat_pos
      have hτ_sub : 0 < τ i - τ₀ := sub_pos.mpr hτi
      have hω13_pos : 0 < (ω i) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hωi _
      have hsq_rel : Real.sqrt (a * ξ i) * (ω i) ^ (1 / 3 : ℝ) = Real.sqrt (a * (τ i - τ₀)) := by
        have hpow : (ω i ^ (1 / 3 : ℝ)) ^ 2 * (ω i ^ (-2 / 3 : ℝ)) = 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hωi.le, ← Real.rpow_add hωi]
          norm_num
        have hmul : a * (τ i - τ₀) = (ω i ^ (1 / 3 : ℝ)) ^ 2 * (a * ξ i) := by
          dsimp only [ξ]
          calc a * (τ i - τ₀) = 1 * (a * (τ i - τ₀)) := by ring
            _ = ((ω i ^ (1 / 3 : ℝ)) ^ 2 * ω i ^ (-2 / 3 : ℝ)) * (a * (τ i - τ₀)) := by rw [hpow]
            _ = (ω i ^ (1 / 3 : ℝ)) ^ 2 * (a * (ω i ^ (-2 / 3 : ℝ) * (τ i - τ₀))) := by ring
        rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hω13_pos.le, mul_comm]
      have hden2 : Real.sqrt (-rsjFMinus A B (τ i) / rsjFPlus A B (τ i)) ≠ 0 := by
        intro h0; rw [h0, zero_div] at hrat_pos; exact lt_irrefl 0 hrat_pos
      have hsq_pos : 0 < Real.sqrt (a * ξ i) :=
        Real.sqrt_pos.mpr (mul_pos ha_pos (mul_pos (Real.rpow_pos_of_pos hωi _) hτ_sub))
      rw [← hsq_rel]
      field_simp [hsq_pos.ne', hω13_pos.ne', hden2]
    have h_tan_sub : Tendsto (fun i ↦
        Real.tan (θ_fold i - Real.pi / 4) - Real.tan (θ_exact i - Real.pi / 4)) l (𝓝 0) := by
      have htan_eq : ∀ᶠ i in l,
          Real.tan (θ_fold i - Real.pi / 4) - Real.tan (θ_exact i - Real.pi / 4) =
            Real.sin (θ_fold i - θ_exact i) /
              (Real.cos (θ_fold i - Real.pi / 4) * Real.cos (θ_exact i - Real.pi / 4)) := by
        filter_upwards [hcos_fold, hcos_outer] with i hcf hco
        have hco' : δ ≤ |Real.cos (θ_exact i - Real.pi / 4)| := by simpa only [θ_exact] using hco
        have hc1 : Real.cos (θ_fold i - Real.pi / 4) ≠ 0 :=
          abs_ne_zero.mp ((half_pos hδ).trans_le hcf).ne'
        have hc2 : Real.cos (θ_exact i - Real.pi / 4) ≠ 0 :=
          abs_ne_zero.mp (hδ.trans_le hco').ne'
        have hsin : Real.sin (θ_fold i - θ_exact i) =
            Real.sin (θ_fold i - Real.pi / 4) * Real.cos (θ_exact i - Real.pi / 4) -
              Real.cos (θ_fold i - Real.pi / 4) * Real.sin (θ_exact i - Real.pi / 4) := by
          rw [show θ_fold i - θ_exact i = (θ_fold i - Real.pi / 4) - (θ_exact i - Real.pi / 4)
            by ring, Real.sin_sub]
        rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_sub_div _ _ hc1 hc2, hsin]
      have hbnd_tan : ∀ᶠ i in l,
          ‖Real.tan (θ_fold i - Real.pi / 4) - Real.tan (θ_exact i - Real.pi / 4)‖ ≤
            (2 / δ ^ 2) * ‖θ_exact i - θ_fold i‖ := by
        filter_upwards [htan_eq, hcos_fold, hcos_outer] with i hte hcf hco
        have hco' : δ ≤ |Real.cos (θ_exact i - Real.pi / 4)| := by simpa only [θ_exact] using hco
        rw [hte, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul]
        have hsin_le : |Real.sin (θ_fold i - θ_exact i)| ≤ |θ_exact i - θ_fold i| := by
          rw [← neg_sub (θ_exact i) (θ_fold i), Real.sin_neg, abs_neg]
          exact Real.abs_sin_le_abs
        have hden_ge : δ ^ 2 / 2 ≤
            |Real.cos (θ_fold i - Real.pi / 4)| * |Real.cos (θ_exact i - Real.pi / 4)| := by
          calc δ ^ 2 / 2 = (δ / 2) * δ := by ring
            _ ≤ |Real.cos (θ_fold i - Real.pi / 4)| * |Real.cos (θ_exact i - Real.pi / 4)| :=
              mul_le_mul hcf hco' hδ.le (abs_nonneg _)
        have hden_pos : 0 < δ ^ 2 / 2 := by positivity
        calc |Real.sin (θ_fold i - θ_exact i)| /
              (|Real.cos (θ_fold i - Real.pi / 4)| * |Real.cos (θ_exact i - Real.pi / 4)|)
            ≤ |θ_exact i - θ_fold i| / (|Real.cos (θ_fold i - Real.pi / 4)| *
                |Real.cos (θ_exact i - Real.pi / 4)|) :=
              div_le_div_of_nonneg_right hsin_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ ≤ |θ_exact i - θ_fold i| / (δ ^ 2 / 2) :=
              div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden_ge
          _ = (2 / δ ^ 2) * |θ_exact i - θ_fold i| := by ring
      have hlim_zero : Tendsto (fun i ↦ (2 / δ ^ 2) * ‖θ_exact i - θ_fold i‖) l (𝓝 0) := by
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hθ_diff_zero).const_mul (2 / δ ^ 2)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero
          (Eventually.of_forall fun i ↦ norm_nonneg _) hbnd_tan)
    have hsum_zero : Tendsto (fun i ↦
        (((ω i) ^ (1 / 3 : ℝ) * foldRecessiveEta a (ξ i)) /
          Real.sqrt (-rsjFMinus A B (τ i) / rsjFPlus A B (τ i)) -
          foldRecessiveEta a (ξ i) / Real.sqrt (a * ξ i)) +
        ((foldRecessiveEta a (ξ i) / Real.sqrt (a * ξ i) - Real.tan (θ_fold i - Real.pi / 4)) +
          (Real.tan (θ_fold i - Real.pi / 4) - Real.tan (θ_exact i - Real.pi / 4)))) l (𝓝 0) := by
      simpa using h_amp_sub.add (h_airy_tan.add h_tan_sub)
    refine hsum_zero.congr fun i ↦ ?_
    dsimp only [ξ, θ_fold, θ_exact]
    ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
            tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
          exact (h0.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by
            simp only [Function.comp_apply, neg_div]
        simpa using tendsto_const_nhds.add hr
      · filter_upwards [eventually_gt_atTop 0] with n hn
        exact lt_add_of_pos_right τ₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
    · refine tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact inv_pos.mpr (Nat.cast_pos.mpr hn)
    · have hev : ∀ᶠ n : ℕ in atTop,
          ((n : ℝ)⁻¹) ^ (-2 / 3 : ℝ) * ((τ₀ + (n : ℝ) ^ (-1 / 2 : ℝ)) - τ₀) =
            (n : ℝ) ^ (1 / 6 : ℝ) := by
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [add_sub_cancel_left, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le,
          ← Real.rpow_add hn_pos]
        norm_num
      exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
        tendsto_natCast_atTop_atTop).congr' (hev.mono fun _ h ↦ h.symm)
    · have hev : ∀ᶠ n : ℕ in atTop,
          ((τ₀ + (n : ℝ) ^ (-1 / 2 : ℝ)) - τ₀) ^ (5 / 2 : ℝ) / ((n : ℝ)⁻¹) =
            (n : ℝ) ^ (-1 / 4 : ℝ) := by
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [add_sub_cancel_left, ← Real.rpow_mul hn_pos.le, div_inv_eq_mul,
          ← Real.rpow_add_one hn_pos.ne']
        norm_num
      have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)
        exact (h0.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by
          simp only [Function.comp_apply, neg_div]
      exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-! ### 4. Second-type fold swap (`Φ ↦ 1 / Φ` at `+τ₊`, `main.tex:249–250`) -/

/-- At `+τ₊` (`f₊(τ₊) = 0`, `f₋(τ₊) = 1`), inverting `Ψ = Φ⁻¹` via `rsjRiccati_inv_symm` swaps
`f₊ ↔ f₋` and reduces `ω Ψ' = f₋ Ψ² - f₊` to `η' = η² + a₊ ξ` (`main.tex:249–250`). -/
theorem rsjRiccati_inv_foldPlus_rescaled_hasDerivWithinAt {A B ω : ℝ} (hω : 0 < ω)
    {S : Set ℝ} {Φ : ℝ → ℝ}
    (hΦ : ODE.IsRiccatiSolOn (fun τ ↦ -rsjFMinus A B τ / ω) 0 (fun τ ↦ rsjFPlus A B τ / ω)
      Φ ((fun ξ ↦ rsjFoldPlus A B + ω ^ (2 / 3 : ℝ) * ξ) '' S))
    (hne : ∀ τ ∈ (fun ξ ↦ rsjFoldPlus A B + ω ^ (2 / 3 : ℝ) * ξ) '' S, Φ τ ≠ 0) :
    let τ₀ := rsjFoldPlus A B; let ap := rsjFoldPlusSlope A B
    let η : ℝ → ℝ := fun ξ ↦ ω ^ (-1 / 3 : ℝ) * (Φ (τ₀ + ω ^ (2 / 3 : ℝ) * ξ))⁻¹
    ∀ ξ ∈ S, HasDerivWithinAt η
      ((η ξ ^ 2 + ap * ξ) + ((rsjFMinus A B (τ₀ + ω ^ (2 / 3 : ℝ) * ξ) - 1) * η ξ ^ 2 -
        (rsjFPlus A B (τ₀ + ω ^ (2 / 3 : ℝ) * ξ) - ap * (τ₀ - (τ₀ + ω ^ (2 / 3 : ℝ) * ξ))) *
          ω ^ (-2 / 3 : ℝ))) S ξ :=
  rsjRiccati_rescaled_hasDerivWithinAt_gen hω (rsjRiccati_inv_symm hΦ hne)

/-- Quadratic Taylor bound near `τ₀ = +rsjFoldPlus A B`. -/
theorem rsjFPlus_fold_taylor_bound {A B : ℝ} (hA : A ≠ 0) (h1 : |(-1 - B) / A| ≤ 1) (τ : ℝ) :
    let τ₀ := rsjFoldPlus A B; let ap := rsjFoldPlusSlope A B
    |rsjFPlus A B τ - ap * (τ₀ - τ)| ≤ (|A| / 4) * (τ - τ₀) ^ 2 ∧
      |rsjFMinus A B τ - 1| ≤ (|A| / 2) * |τ - τ₀| := by
  intro τ₀ ap
  have hbd := fold_quadratic_taylor_bound (f := rsjFPlus A B)
    (f' := fun t ↦ -(A / 2) * Real.sin t) (f'' := fun t ↦ -(A / 2) * Real.cos t)
    (τ₀ := τ₀) (a := ap) (M := |A| / 2) (hasDerivAt_rsjFPlus A B)
    (fun t ↦ by simpa using (Real.hasDerivAt_sin t).const_mul (-(A / 2)))
    (rsjFPlus_rsjFoldPlus hA h1)
    (by rw [← deriv_rsjFPlus A B τ₀, deriv_rsjFPlus_foldPlus A B])
    (fun t ↦ by rw [neg_mul, abs_neg]; exact abs_half_mul_le A _ (Real.abs_sin_le_one t))
    (fun t ↦ by rw [neg_mul, abs_neg]; exact abs_half_mul_le A _ (Real.abs_cos_le_one t)) τ
  have hfm : rsjFMinus A B τ - 1 = -rsjFPlus A B τ := by linarith [rsjFPlus_add_rsjFMinus A B τ]
  refine ⟨by linarith [hbd.1], ?_⟩; rw [hfm, abs_neg]; exact hbd.2

end Papers.arxiv_2608_00579

end

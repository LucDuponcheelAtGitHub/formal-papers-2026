module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangyuan Lin, Noah Krever, Jakub Černý,
   Lily Xu, "Not All Mislabels Are Equal: Efficient Task-Aware Auditing with Confidence
   Sequences", arXiv:2610.33262 (v1), https://arxiv.org/abs/2610.33262. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33262.DatasetAndScores

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Linear Tangent Envelopes, Gibbs' Inequality, and Smoothed Label Compositions

This module formalizes the convex-analytic foundations for distribution-free entropy auditing
from `arXiv:2610.33262v2`:

- **Concave score tangent envelope (`ent:eq:tangent`)**: `concaveTangentCoeff`,
  `concave_le_tangent_linearScore`, `sum_mul_concaveTangentCoeff_self`,
  `isGLB_tangent_linearScore`, and `iInf_tangent_linearScore_eq`.
- **Gibbs' inequality and cross-entropy (`ent:app:obs`)**: `entropyCrossCoeff`, `crossEntropyVec`,
  `crossEntropyVec_eq_shannon_add_kl`, `shannonVec_le_crossEntropyVec`,
  `shannonVec_eq_crossEntropyVec_iff`, `concaveTangentCoeff_shannonVec`, `concaveOn_shannonVec`,
  and `hasDerivWithinAt_shannonVec`.
- **Smoothed reference and candidate compositions (`ent:eq:ref`, `ent:eq:smooth-mean`)**:
  `smoothedRef`, `refCrossCoeff`, `refCrossCoeff_mem_Icc`, `smoothedCandProp`,
  `smoothedCandProp_bounds`, `sum_smoothedCandProp`, and `crossEntropyVec_smoothedCandProp_le`.

## Main declarations

- `Papers.arxiv_2610_33262.concaveTangentCoeff`,
  `Papers.arxiv_2610_33262.concave_le_tangent_linearScore`,
  `Papers.arxiv_2610_33262.isGLB_tangent_linearScore`
- `Papers.arxiv_2610_33262.entropyCrossCoeff`, `Papers.arxiv_2610_33262.crossEntropyVec`,
  `Papers.arxiv_2610_33262.crossEntropyVec_eq_shannon_add_kl`,
  `Papers.arxiv_2610_33262.shannonVec_le_crossEntropyVec`,
  `Papers.arxiv_2610_33262.shannonVec_eq_crossEntropyVec_iff`,
  `Papers.arxiv_2610_33262.concaveOn_shannonVec`
- `Papers.arxiv_2610_33262.smoothedRef`, `Papers.arxiv_2610_33262.refCrossCoeff`,
  `Papers.arxiv_2610_33262.refCrossCoeff_mem_Icc`, `Papers.arxiv_2610_33262.smoothedCandProp`,
  `Papers.arxiv_2610_33262.crossEntropyVec_smoothedCandProp_le`

## Source correspondence

- `sections/entropy.tex`,
  `appendices/confidence_sequences_appendices.tex`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set Topology

namespace Papers.arxiv_2610_33262

/-! ### Concave score tangent envelope (`ent:eq:tangent`) -/

section ConcaveEnvelope

variable {L : Type*} [Fintype L]

/-- Linear tangent coefficient `ψ_s(p) = H(p) + ∂_s H(p) - ∑_j p_j ∂_j H(p)` associated with a
score `H` and gradient map `grad` at composition `p`. -/
def concaveTangentCoeff (H : (L → ℝ) → ℝ) (grad : (L → ℝ) → L → ℝ) (p : L → ℝ) (s : L) : ℝ :=
  H p + grad p s - ∑ j : L, p j * grad p j

lemma concaveTangentCoeff_def (H : (L → ℝ) → ℝ) (grad : (L → ℝ) → L → ℝ) (p : L → ℝ)
    (s : L) : concaveTangentCoeff H grad p s = H p + grad p s - ∑ j : L, p j * grad p j := by
  rfl

private lemma concaveOn_Icc_le_add_deriv {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) φ)
    {d : ℝ} (hderiv : HasDerivWithinAt φ d (Set.Icc 0 1) 0) : φ 1 ≤ φ 0 + d := by
  have hslope : ∀ t ∈ Set.Icc (0 : ℝ) 1 \ {0}, φ 1 - φ 0 ≤ slope φ 0 t := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_le_of_ne ht.1.1 (Ne.symm ht.2)
    have hc := hφ.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) ⟨zero_le_one, le_rfl⟩
      (sub_nonneg.mpr ht.1.2) ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hc
    rw [slope_def_field, sub_zero, le_div_iff₀ ht0]; linarith
  have hne : (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] (0 : ℝ)).NeBot := by
    rw [show Set.Icc (0 : ℝ) 1 \ {0} = Set.Iic 1 ∩ Set.Ioi 0 by
        ext x; simp [Set.mem_Ioi, lt_iff_le_and_ne, ne_comm]; tauto,
      nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one))]
    exact nhdsWithin_Ioi_neBot le_rfl
  linarith [ge_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp hderiv)
    (eventually_mem_nhdsWithin.mono hslope)]

/-- **Tangent upper bound for concave scores (`ent:eq:tangent`)**: if `H` is concave on the
standard simplex `S` and has directional derivative `∑ s, grad r s * (q s - r s)` at `r ∈ S`
along `q - r`, then `H q ≤ ∑ s, q s * concaveTangentCoeff H grad r s`. -/
theorem concave_le_tangent_linearScore {H : (L → ℝ) → ℝ} {grad : (L → ℝ) → L → ℝ}
    (hH : ConcaveOn ℝ (Set.range fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights) H)
    {r q : L → ℝ} (hr : r ∈ Set.range fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights)
    (hq : q ∈ Set.range fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights)
    (hderiv : HasDerivWithinAt (fun t : ℝ ↦ H (fun s ↦ r s + t * (q s - r s)))
      (∑ s : L, grad r s * (q s - r s)) (Set.Icc 0 1) 0) :
    H q ≤ ∑ s : L, q s * concaveTangentCoeff H grad r s := by
  have hq₁ := ((Convexity.StdSimplex.mem_range_toFun_comp_weights_iff).mp hq).2
  have hφ : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ H (fun s ↦ r s + t * (q s - r s))) := by
    refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have hmem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (fun s ↦ r s + t * (q s - r s)) ∈
        Set.range fun u : Convexity.StdSimplex ℝ L ↦ ⇑u.weights := by
      rw [show (fun s ↦ r s + t * (q s - r s)) = (1 - t) • r + t • q by
        ext s; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
      exact hH.1 hr hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hpt : (fun s ↦ r s + (a • t₁ + b • t₂) * (q s - r s)) =
        a • (fun s ↦ r s + t₁ * (q s - r s)) + b • (fun s ↦ r s + t₂ * (q s - r s)) := by
      ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc r s + (a * t₁ + b * t₂) * (q s - r s)
          = (a + b) * r s + (a * t₁ + b * t₂) * (q s - r s) := by rw [hab, one_mul]
        _ = a * (r s + t₁ * (q s - r s)) + b * (r s + t₂ * (q s - r s)) := by ring
    simpa only [hpt] using hH.2 (hmem t₁ ht₁) (hmem t₂ ht₂) ha hb hab
  have hbound := concaveOn_Icc_le_add_deriv hφ hderiv
  have hrhs : ∑ s : L, q s * concaveTangentCoeff H grad r s =
      H r + ∑ s : L, grad r s * (q s - r s) := by
    simp only [concaveTangentCoeff_def, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, hq₁, one_mul]
    simp_rw [mul_comm (q _) (grad r _), mul_comm (r _) (grad r _)]; ring
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at hbound; linarith

/-- Tangent linear score recovers `H q` whenever `∑ s, q s = 1`. -/
theorem sum_mul_concaveTangentCoeff_self (H : (L → ℝ) → ℝ) (grad : (L → ℝ) → L → ℝ)
    {q : L → ℝ} (hq₁ : ∑ s : L, q s = 1) :
    ∑ s : L, q s * concaveTangentCoeff H grad q s = H q := by
  simp only [concaveTangentCoeff_def, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, hq₁, one_mul]; ring

/-- Infimum representation of a concave score on the standard simplex as the envelope of its
tangent linear scores. -/
theorem isGLB_tangent_linearScore {H : (L → ℝ) → ℝ} {grad : (L → ℝ) → L → ℝ}
    (hH : ConcaveOn ℝ (Set.range fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights) H)
    {q : L → ℝ} (hq : q ∈ Set.range fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights)
    (hderiv : ∀ r ∈ Set.range (fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights),
      HasDerivWithinAt (fun t : ℝ ↦ H (fun s ↦ r s + t * (q s - r s)))
        (∑ s : L, grad r s * (q s - r s)) (Set.Icc 0 1) 0) :
    IsGLB ((fun r ↦ ∑ s : L, q s * concaveTangentCoeff H grad r s) ''
      Set.range (fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights)) (H q) :=
  ⟨by rintro _ ⟨r, hr, rfl⟩; exact concave_le_tangent_linearScore hH hr hq (hderiv r hr),
    fun _ hx ↦ hx ⟨q, hq, sum_mul_concaveTangentCoeff_self H grad
      ((Convexity.StdSimplex.mem_range_toFun_comp_weights_iff).mp hq).2⟩⟩

theorem iInf_tangent_linearScore_eq {H : (L → ℝ) → ℝ} {grad : (L → ℝ) → L → ℝ}
    (hH : ConcaveOn ℝ (Set.range fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights) H)
    {q : L → ℝ} (hq : q ∈ Set.range fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights)
    (hderiv : ∀ r ∈ Set.range (fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights),
      HasDerivWithinAt (fun t : ℝ ↦ H (fun s ↦ r s + t * (q s - r s)))
        (∑ s : L, grad r s * (q s - r s)) (Set.Icc 0 1) 0) :
    ⨅ r : Set.range (fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights),
      ∑ s : L, q s * concaveTangentCoeff H grad r.1 s = H q := by
  have hglb : IsGLB (Set.range fun r : Set.range (fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights) ↦
      ∑ s : L, q s * concaveTangentCoeff H grad r.1 s) (H q) := by
    simpa only [Set.image_eq_range] using isGLB_tangent_linearScore hH hq hderiv
  let _ : Nonempty (Set.range fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights) := ⟨⟨q, hq⟩⟩
  exact hglb.ciInf_eq

end ConcaveEnvelope

/-! ### Gibbs' inequality and cross-entropy specialization (`ent:app:obs`) -/

section CrossEntropyAndGibbs

/-- Cross-entropy coefficient `log (1 / r s)` of label `s` under reference `r`. -/
noncomputable def entropyCrossCoeff {L : Type*} (r : L → ℝ) (s : L) : ℝ := Real.log (1 / r s)

lemma entropyCrossCoeff_def {L : Type*} (r : L → ℝ) (s : L) :
    entropyCrossCoeff r s = Real.log (1 / r s) := by rfl

variable {L : Type*} [Fintype L]

/-- Discrete cross-entropy `CE(p, r) = ∑_s p_s log (1 / r_s)` on finite label set `L`. -/
noncomputable def crossEntropyVec (p r : L → ℝ) : ℝ := ∑ s : L, p s * Real.log (1 / r s)

lemma crossEntropyVec_def (p r : L → ℝ) :
    crossEntropyVec p r = ∑ s : L, p s * Real.log (1 / r s) := by rfl

lemma crossEntropyVec_eq_sum_entropyCrossCoeff (p r : L → ℝ) :
    crossEntropyVec p r = ∑ s : L, p s * entropyCrossCoeff r s := by rfl

lemma crossEntropyVec_nonneg {p r : L → ℝ} (hp : ∀ s, 0 ≤ p s) (hr₀ : ∀ s, 0 < r s)
    (hr₁ : ∀ s, r s ≤ 1) : 0 ≤ crossEntropyVec p r := Finset.sum_nonneg fun s _ ↦
  mul_nonneg (hp s) (Real.log_nonneg ((one_le_div (hr₀ s)).mpr (hr₁ s)))

/-- Cross-entropy decomposition `CE(p, r) = H(p) + KL(p ‖ r)` for any `p : L → ℝ` and `r > 0`. -/
theorem crossEntropyVec_eq_shannon_add_kl {p r : L → ℝ} (hr₀ : ∀ s, 0 < r s) :
    crossEntropyVec p r = shannonVec p + InformationTheory.discreteKLDiv p r := by
  rw [crossEntropyVec_def, shannonVec_eq_neg_sum_mul_log, InformationTheory.discreteKLDiv_eq_sum,
    neg_add_eq_sub, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hps : p s = 0
  · simp [hps]
  · rw [Real.log_div hps (hr₀ s).ne', one_div, Real.log_inv]; ring

/-- **Gibbs' inequality**: `H(p) ≤ CE(p, r)` whenever `p` is a probability distribution and
`r > 0` has total mass at most `1`. -/
theorem shannonVec_le_crossEntropyVec {p r : L → ℝ} (hp₀ : ∀ s, 0 ≤ p s) (hp₁ : ∑ s : L, p s = 1)
    (hr₀ : ∀ s, 0 < r s) (hr₁ : ∑ s : L, r s ≤ 1) : shannonVec p ≤ crossEntropyVec p r := by
  rw [crossEntropyVec_eq_shannon_add_kl hr₀]
  linarith [InformationTheory.discreteKLDiv_nonneg_of_sum_le hp₀ (fun s ↦ (hr₀ s).le)
    (hr₁.trans_eq hp₁.symm) (fun s hrs ↦ ((hr₀ s).ne' hrs).elim)]

/-- **Equality in Gibbs' inequality**: on positive simplex references `r`, `H(p) = CE(p, r)` iff
`p = r`. -/
theorem shannonVec_eq_crossEntropyVec_iff {p r : L → ℝ} (hp₀ : ∀ s, 0 ≤ p s)
    (hp₁ : ∑ s : L, p s = 1) (hr₀ : ∀ s, 0 < r s) (hr₁ : ∑ s : L, r s = 1) :
    shannonVec p = crossEntropyVec p r ↔ p = r := by
  refine ⟨fun heq ↦ funext fun s ↦ ?_, fun h ↦ by
    subst h; rw [crossEntropyVec_eq_shannon_add_kl hr₀,
      InformationTheory.discreteKLDiv_self, add_zero]⟩
  rw [crossEntropyVec_eq_shannon_add_kl hr₀] at heq
  have hterm_nn : ∀ x : L, 0 ≤ p x * Real.log (p x / r x) - (p x - r x) := fun x ↦ by
    by_cases hpx : p x = 0
    · simp [hpx, (hr₀ x).le]
    · have hpx_pos : 0 < p x := lt_of_le_of_ne (hp₀ x) (Ne.symm hpx)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hr₀ x) hpx_pos)
      rw [← inv_div, Real.log_inv, inv_div] at hlog
      have hid : p x * (r x / p x - 1) = r x - p x := by field_simp [hpx_pos.ne']
      linarith [mul_le_mul_of_nonneg_left hlog hpx_pos.le]
  have hsum0 : ∑ x : L, (p x * Real.log (p x / r x) - (p x - r x)) = 0 := by
    simp only [Finset.sum_sub_distrib, ← InformationTheory.discreteKLDiv_eq_sum, hp₁, hr₁]
    linarith
  have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hterm_nn x).mp hsum0 s (mem_univ s)
  by_cases hps : p s = 0
  · simp only [hps, zero_div, Real.log_zero, mul_zero, zero_sub, neg_neg] at hs0
    exact False.elim ((hr₀ s).ne' hs0)
  · have hps_pos : 0 < p s := lt_of_le_of_ne (hp₀ s) (Ne.symm hps)
    have h1 : p s * (r s / p s - 1) = r s - p s := by field_simp [hps_pos.ne']
    rw [show Real.log (p s / r s) = -Real.log (r s / p s) by rw [← inv_div, Real.log_inv]] at hs0
    by_contra hne
    have hlt := Real.log_lt_sub_one_of_pos (div_pos (hr₀ s) hps_pos)
      (fun hd ↦ hne ((div_eq_one_iff_eq hps_pos.ne').mp hd).symm)
    linarith [mul_lt_mul_of_pos_left hlt hps_pos]

/-- Tangent coefficient of `shannonVec` at any normalized composition `r` equals
`log (1 / r s)`. -/
theorem concaveTangentCoeff_shannonVec {r : L → ℝ} (hr₁ : ∑ j : L, r j = 1) (s : L) :
    concaveTangentCoeff shannonVec (fun p j ↦ -Real.log (p j) - 1) r s = Real.log (1 / r s) := by
  simp only [concaveTangentCoeff_def, shannonVec_eq_neg_sum_mul_log, one_div, Real.log_inv,
    mul_sub, mul_one, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hr₁]; ring

/-- `shannonVec` is concave on the standard probability simplex. -/
theorem concaveOn_shannonVec :
    ConcaveOn ℝ (Set.range fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights) shannonVec := by
  refine ⟨Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ L,
    fun p hp q hq a b ha hb hab ↦ ?_⟩
  simp only [shannonVec_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ ↦ by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using Real.concaveOn_negMulLog.2
      (((Convexity.StdSimplex.mem_range_toFun_comp_weights_iff).mp hp).1 s)
      (((Convexity.StdSimplex.mem_range_toFun_comp_weights_iff).mp hq).1 s) ha hb hab

/-- Directional derivative of `shannonVec` at an interior point `r` (`∀ s, 0 < r s`) along
`q - r`. -/
theorem hasDerivWithinAt_shannonVec {r q : L → ℝ} (hr₀ : ∀ s, 0 < r s) :
    HasDerivWithinAt (fun t : ℝ ↦ shannonVec (fun s ↦ r s + t * (q s - r s)))
      (∑ s : L, (-Real.log (r s) - 1) * (q s - r s)) (Set.Icc 0 1) 0 := by
  rw [show (fun t : ℝ ↦ shannonVec (fun s ↦ r s + t * (q s - r s))) = fun t : ℝ ↦
      ∑ s : L, Real.negMulLog (r s + t * (q s - r s)) from funext fun _ ↦ shannonVec_def _]
  refine (HasDerivAt.fun_sum fun s _ ↦ ?_).hasDerivWithinAt
  have hlin : HasDerivAt (fun t : ℝ ↦ r s + t * (q s - r s)) (q s - r s) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (r s)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (q s - r s))
  exact (by simpa using Real.hasDerivAt_negMulLog (hr₀ s).ne' :
    HasDerivAt Real.negMulLog (-Real.log (r s) - 1) (r s + (0 : ℝ) * (q s - r s))).comp
    (0 : ℝ) hlin

end CrossEntropyAndGibbs

/-! ### Smoothed reference and candidate compositions (`ent:eq:ref`, `ent:eq:smooth-mean`) -/

section SmoothedVectors

variable {L : Type*} [Fintype L]

/-- Uniform-mixed smoothed reference `r_t = (1 - η) p + η / |L|`. -/
noncomputable def smoothedRef (η : ℝ) (p : L → ℝ) (s : L) : ℝ :=
  (1 - η) * p s + η / (Fintype.card L : ℝ)

lemma smoothedRef_def (η : ℝ) (p : L → ℝ) (s : L) :
    smoothedRef η p s = (1 - η) * p s + η / (Fintype.card L : ℝ) := by rfl

lemma sum_smoothedRef [Nonempty L] (η : ℝ) {p : L → ℝ} (hp₁ : ∑ s : L, p s = 1) :
    ∑ s : L, smoothedRef η p s = 1 := by
  have hL : (Fintype.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [smoothedRef_def, Finset.sum_add_distrib, ← Finset.mul_sum, hp₁, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]; field_simp [hL]; ring

/-- Mixing with the uniform distribution bounds every entry of `smoothedRef` in `[η / |L|, 1]`. -/
theorem smoothedRef_bounds [Nonempty L] {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    {p : L → ℝ} (hp₀ : ∀ s, 0 ≤ p s) (hp₁ : ∑ s : L, p s = 1) (s : L) :
    η / (Fintype.card L : ℝ) ≤ smoothedRef η p s ∧ smoothedRef η p s ≤ 1 := by
  have hL1 : (1 : ℝ) ≤ Fintype.card L := Nat.one_le_cast.mpr Fintype.card_pos
  have hp_le1 : p s ≤ 1 := hp₁ ▸ Finset.single_le_sum (fun x _ ↦ hp₀ x) (Finset.mem_univ s)
  rw [smoothedRef_def]
  exact ⟨by linarith [mul_nonneg (sub_nonneg.mpr hη₁) (hp₀ s)],
    by nlinarith [sub_nonneg.mpr hη₁, div_le_self hη₀ hL1]⟩

/-- Smoothed reference cross-entropy coefficient `ψ_{t, s} = log (1 / r_{t, s})`. -/
noncomputable def refCrossCoeff (η : ℝ) (p : L → ℝ) (s : L) : ℝ :=
  Real.log (1 / smoothedRef η p s)

lemma refCrossCoeff_def (η : ℝ) (p : L → ℝ) (s : L) :
    refCrossCoeff η p s = Real.log (1 / smoothedRef η p s) := by rfl

lemma refCrossCoeff_eq_entropyCrossCoeff (η : ℝ) (p : L → ℝ) (s : L) :
    refCrossCoeff η p s = entropyCrossCoeff (smoothedRef η p) s := by rfl

/-- Every smoothed reference cross-entropy coefficient `ψ_{t, s}` lies in `[0, log (|L| / η)]`. -/
theorem refCrossCoeff_mem_Icc [Nonempty L] {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    {p : L → ℝ} (hp₀ : ∀ s, 0 ≤ p s) (hp₁ : ∑ s : L, p s = 1) (s : L) :
    refCrossCoeff η p s ∈ Set.Icc (0 : ℝ) (Real.log ((Fintype.card L : ℝ) / η)) := by
  have hL_pos : (0 : ℝ) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hr_lo, hr_hi⟩ := smoothedRef_bounds hη₀.le hη₁ hp₀ hp₁ s
  have hr_pos : 0 < smoothedRef η p s := lt_of_lt_of_le (div_pos hη₀ hL_pos) hr_lo
  rw [refCrossCoeff_def]
  exact ⟨Real.log_nonneg ((one_le_div hr_pos).mpr hr_hi), Real.log_le_log (one_div_pos.mpr hr_pos)
    ((one_div_le hr_pos (div_pos hL_pos hη₀)).mpr (by rwa [one_div_div]))⟩

/-- Laplace-smoothed candidate composition `p̃_s = (N p_s + 1) / (N + |L|)` for lower-end
testing (`ent:app:lower`). -/
noncomputable def smoothedCandProp (N : ℝ) (p : L → ℝ) (s : L) : ℝ :=
  (N * p s + 1) / (N + (Fintype.card L : ℝ))

lemma smoothedCandProp_def (N : ℝ) (p : L → ℝ) (s : L) :
    smoothedCandProp N p s = (N * p s + 1) / (N + (Fintype.card L : ℝ)) := by rfl

theorem smoothedCandProp_bounds [Nonempty L] {N : ℝ} (hN : 0 < N) {p : L → ℝ}
    (hp₀ : ∀ s, 0 ≤ p s) (hp₁ : ∑ s : L, p s = 1) (s : L) :
    1 / (N + (Fintype.card L : ℝ)) ≤ smoothedCandProp N p s ∧ smoothedCandProp N p s ≤ 1 := by
  have hL1 : (1 : ℝ) ≤ Fintype.card L := Nat.one_le_cast.mpr Fintype.card_pos
  have hden : 0 < N + (Fintype.card L : ℝ) := by linarith
  have hp_le1 : p s ≤ 1 := hp₁ ▸ Finset.single_le_sum (fun x _ ↦ hp₀ x) (Finset.mem_univ s)
  rw [smoothedCandProp_def]
  exact ⟨div_le_div_of_nonneg_right (by nlinarith [hp₀ s]) hden.le,
    (div_le_one hden).mpr (by nlinarith)⟩

theorem sum_smoothedCandProp [Nonempty L] {N : ℝ} (hN : 0 < N) {p : L → ℝ}
    (hp₁ : ∑ s : L, p s = 1) : ∑ s : L, smoothedCandProp N p s = 1 := by
  have hL_pos : (0 : ℝ) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
  simp only [smoothedCandProp_def, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self (by linarith)

/-- **Smoothing bias bound (`ent:eq:smooth-mean`)**: for any simplex composition `p`,
`CE(p, p̃) ≤ H(p) + log (1 + |L| / N)`. -/
theorem crossEntropyVec_smoothedCandProp_le {N : ℝ} (hN : 0 < N) {p : L → ℝ}
    (hp₀ : ∀ s, 0 ≤ p s) (hp₁ : ∑ s : L, p s = 1) :
    crossEntropyVec p (smoothedCandProp N p) ≤
      shannonVec p + Real.log (1 + (Fintype.card L : ℝ) / N) := by
  have hL_ne : Nonempty L := by
    by_contra hemp; have : IsEmpty L := not_nonempty_iff.mp hemp; simp at hp₁
  have hden : 0 < N + (Fintype.card L : ℝ) := add_pos hN (Nat.cast_pos.mpr Fintype.card_pos)
  have h1p : 0 < 1 + (Fintype.card L : ℝ) / N := by positivity
  rw [crossEntropyVec_def, shannonVec_eq_neg_sum_mul_log,
    show -∑ s : L, p s * Real.log (p s) + Real.log (1 + (Fintype.card L : ℝ) / N) =
      ∑ s : L, (-p s * Real.log (p s) + p s * Real.log (1 + (Fintype.card L : ℝ) / N)) by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp₁, one_mul, ← Finset.sum_neg_distrib]
        simp_rw [neg_mul]]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  by_cases hps : p s = 0
  · simp [hps]
  · have hps_pos : 0 < p s := lt_of_le_of_ne (hp₀ s) (Ne.symm hps)
    have hsm_pos : 0 < smoothedCandProp N p s := by
      rw [smoothedCandProp_def]; exact div_pos (by positivity) hden
    have hlow : p s / (1 + (Fintype.card L : ℝ) / N) ≤ smoothedCandProp N p s := by
      rw [smoothedCandProp_def, div_le_div_iff₀ h1p hden]
      have hid : p s * (N + (Fintype.card L : ℝ)) =
          (N * p s) * (1 + (Fintype.card L : ℝ) / N) := by field_simp [hN.ne']
      exact hid.le.trans (mul_le_mul_of_nonneg_right (by linarith) h1p.le)
    have hlog := (Real.log_le_log (one_div_pos.mpr hsm_pos)
      ((one_div_le hsm_pos (div_pos h1p hps_pos)).mpr (by rwa [one_div_div]))).trans_eq
      (Real.log_div h1p.ne' hps_pos.ne')
    linarith [mul_le_mul_of_nonneg_left hlog hps_pos.le]

end SmoothedVectors

end Papers.arxiv_2610_33262

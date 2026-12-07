module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Romano, Ole Morten Aamo, "The role of
   distributed friction dynamics on heave-induced motion of offshore drilling systems:
   modelling, analysis, and simulations", arXiv:2610.22189 (v3),
   https://arxiv.org/abs/2610.22189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_22189.Riemann

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characteristic Coordinates, Compatibility, and Generalised Solutions

This module formalizes the characteristic-line geometry, boundary hitting times, zeroth-order
boundary compatibility, and Duhamel generalised-solution framework of Section 3.2.1 and Appendix
A.1 of `arXiv:2610.22189v3`.

## Main declarations

* `Papers.arxiv_2610_22189.charPos`, `hitPos`, `charNeg`, `hitNeg`,
  `charPos_mem_Icc_of_hitPos_nonpos`, `charPos_mem_Icc_of_hitPos_nonneg`,
  `charNeg_mem_Icc_of_hitNeg_nonpos`, `charNeg_mem_Icc_of_hitNeg_nonneg`: backward positive and
  negative characteristic curves, boundary hitting times, and `[0, 1]` domain-invariance lemmas.
* `Papers.arxiv_2610_22189.ZerothOrderCompatible`: zeroth-order boundary compatibility condition
  (Eq. (38), manuscript.tex:588).
* `Papers.arxiv_2610_22189.IsGeneralisedSolutionOn`, `IsGeneralisedSolutionBefore`,
  `IsGlobalGeneralisedSolution`: generalised solutions on `[0, T]`, `[0, t_{max})`, and `[0, ∞)`.
* `Papers.arxiv_2610_22189.IsGeneralisedSolutionOn.init_eq`,
  `IsGeneralisedSolutionOn.boundary_eq`, `IsGeneralisedSolutionOn.of_classical`: initial-value
  recovery, propagation of boundary compatibility, and Fundamental-Theorem-of-Calculus bridge from
  smooth classical solutions to generalised solutions.

## Source correspondence

* `manuscript.tex` (`arXiv:2610.22189v3`), Section 3.2.1
  (, lines 570–597) and Appendix A.1 (, lines 1371–1397).

## Formalization Notes

See `Papers/arxiv_2610_22189/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22189

open Set Real MeasureTheory
open scoped ENNReal

/-- Backward positive characteristic `z_i^+(z, t, s) = z - λ_i (t - s)`. -/
@[expose] def charPos (lam : Fin 4 → ℝ) (i : Fin 4) (z t s : ℝ) : ℝ := z - lam i * (t - s)

/-- Boundary hitting time `τ_i^+(z, t) = t - z / λ_i` at `z = 0`. -/
@[expose] def hitPos (lam : Fin 4 → ℝ) (i : Fin 4) (z t : ℝ) : ℝ := t - z / lam i

/-- Backward negative characteristic `z_i^-(z, t, s) = z + λ_i (t - s)` (Appendix A.1). -/
@[expose] def charNeg (lam : Fin 4 → ℝ) (i : Fin 4) (z t s : ℝ) : ℝ := z + lam i * (t - s)

/-- Boundary hitting time `τ_i^-(z, t) = t - (1 - z) / λ_i` at `z = 1` (Appendix A.1). -/
@[expose] def hitNeg (lam : Fin 4 → ℝ) (i : Fin 4) (z t : ℝ) : ℝ := t - (1 - z) / lam i

/-- Endpoint identity `charPos lam i z t t = z`. -/
@[simp]
theorem charPos_self (lam : Fin 4 → ℝ) (i : Fin 4) (z t : ℝ) :
    charPos lam i z t t = z := by
  simp [charPos]

/-- Endpoint identity `charNeg lam i z t t = z`. -/
@[simp]
theorem charNeg_self (lam : Fin 4 → ℝ) (i : Fin 4) (z t : ℝ) :
    charNeg lam i z t t = z := by
  simp [charNeg]

/-- At the boundary hitting time `τ_i^+(z, t)`, `charPos` lands at `z = 0` when `λ_i ≠ 0`. -/
theorem charPos_hitPos {lam : Fin 4 → ℝ} {i : Fin 4} (hlam : lam i ≠ 0) (z t : ℝ) :
    charPos lam i z t (hitPos lam i z t) = 0 := by
  unfold charPos hitPos
  field_simp [hlam]
  ring

/-- At the boundary hitting time `τ_i^-(z, t)`, `charNeg` lands at `z = 1` when `λ_i ≠ 0`. -/
theorem charNeg_hitNeg {lam : Fin 4 → ℝ} {i : Fin 4} (hlam : lam i ≠ 0) (z t : ℝ) :
    charNeg lam i z t (hitNeg lam i z t) = 1 := by
  unfold charNeg hitNeg
  field_simp [hlam]
  ring

/-- When `τ_i^+(z, t) ≤ 0`, `z_i^+(z, t, s) ∈ [0, 1]` for all `s ∈ [0, t]`. -/
theorem charPos_mem_Icc_of_hitPos_nonpos {lam : Fin 4 → ℝ} {i : Fin 4} (hlam : 0 < lam i)
    {z t s : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) t)
    (hτ : hitPos lam i z t ≤ 0) :
    charPos lam i z t s ∈ Icc (0 : ℝ) 1 := by
  unfold hitPos at hτ
  unfold charPos
  have hzt : lam i * t ≤ z := by
    have : t ≤ z / lam i := sub_nonpos.mp hτ
    rwa [le_div_iff₀ hlam, mul_comm] at this
  have h1 : 0 ≤ lam i * (t - s) := mul_nonneg hlam.le (sub_nonneg.mpr hs.2)
  have h2 : lam i * (t - s) ≤ lam i * t := mul_le_mul_of_nonneg_left (by linarith [hs.1]) hlam.le
  exact ⟨by linarith, by linarith [hz.2]⟩

/-- When `0 ≤ τ_i^+(z, t)`, `z_i^+(z, t, s) ∈ [0, 1]` for all `s ∈ [τ_i^+(z, t), t]`. -/
theorem charPos_mem_Icc_of_hitPos_nonneg {lam : Fin 4 → ℝ} {i : Fin 4} (hlam : 0 < lam i)
    {z t s : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (hitPos lam i z t) t) :
    charPos lam i z t s ∈ Icc (0 : ℝ) 1 := by
  unfold charPos
  have hsub : t - s ≤ z / lam i := by
    have := hs.1; unfold hitPos at this; linarith
  have hprod : lam i * (t - s) ≤ z := by
    have := mul_le_mul_of_nonneg_left hsub hlam.le
    rwa [mul_div_cancel₀ _ hlam.ne'] at this
  have hnonneg : 0 ≤ lam i * (t - s) := mul_nonneg hlam.le (sub_nonneg.mpr hs.2)
  exact ⟨by linarith, by linarith [hz.2]⟩

/-- When `τ_i^-(z, t) ≤ 0`, `z_i^-(z, t, s) ∈ [0, 1]` for all `s ∈ [0, t]`. -/
theorem charNeg_mem_Icc_of_hitNeg_nonpos {lam : Fin 4 → ℝ} {i : Fin 4} (hlam : 0 < lam i)
    {z t s : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) t)
    (hτ : hitNeg lam i z t ≤ 0) :
    charNeg lam i z t s ∈ Icc (0 : ℝ) 1 := by
  unfold hitNeg at hτ
  unfold charNeg
  have hzt : lam i * t ≤ 1 - z := by
    have : t ≤ (1 - z) / lam i := sub_nonpos.mp hτ
    rwa [le_div_iff₀ hlam, mul_comm] at this
  have h1 : 0 ≤ lam i * (t - s) := mul_nonneg hlam.le (sub_nonneg.mpr hs.2)
  have h2 : lam i * (t - s) ≤ lam i * t := mul_le_mul_of_nonneg_left (by linarith [hs.1]) hlam.le
  exact ⟨by linarith [hz.1], by linarith⟩

/-- When `0 ≤ τ_i^-(z, t)`, `z_i^-(z, t, s) ∈ [0, 1]` for all `s ∈ [τ_i^-(z, t), t]`. -/
theorem charNeg_mem_Icc_of_hitNeg_nonneg {lam : Fin 4 → ℝ} {i : Fin 4} (hlam : 0 < lam i)
    {z t s : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (hitNeg lam i z t) t) :
    charNeg lam i z t s ∈ Icc (0 : ℝ) 1 := by
  unfold charNeg
  have hsub : t - s ≤ (1 - z) / lam i := by
    have := hs.1; unfold hitNeg at this; linarith
  have hprod : lam i * (t - s) ≤ 1 - z := by
    have := mul_le_mul_of_nonneg_left hsub hlam.le
    rwa [mul_div_cancel₀ _ hlam.ne'] at this
  have hnonneg : 0 ≤ lam i * (t - s) := mul_nonneg hlam.le (sub_nonneg.mpr hs.2)
  exact ⟨by linarith [hz.1], by linarith⟩

/-- Zeroth-order boundary compatibility condition
`[w_0^+(0); w_0^-(1)] = H(w_0^+(1), w_0^-(0), U(0))` (Eq. (38), manuscript.tex:588). -/
@[expose] def ZerothOrderCompatible {nU : ℕ}
    (H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ))
    (w₀ : ℝ → Fin 8 → ℝ) (U₀ : Fin nU → ℝ) : Prop :=
  (∀ i : Fin 4, wPos (w₀ 0) i = wPos (H (wPos (w₀ 1)) (wNeg (w₀ 0)) U₀) i) ∧
  (∀ i : Fin 4, wNeg (w₀ 1) i = wNeg (H (wPos (w₀ 1)) (wNeg (w₀ 0)) U₀) i)

/-- Generalised solution `(X, w) ∈ C^0([0, 1] × [0, T]; ℝ^{n_X + 8})` of the semilinear hyperbolic
ODE-PDE interconnection on `[0, T]` (`T ≥ 0`), defined via integration
along the ODE fibres and PDE characteristic lines. -/
structure IsGeneralisedSolutionOn {n₁ n₂ nU : ℕ}
    (lam : Fin 4 → ℝ)
    (F : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (FrBDIdx n₁ n₂ → ℝ))
    (Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ))
    (H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ))
    (U : ℝ → Fin nU → ℝ)
    (X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ) (w₀ : ℝ → Fin 8 → ℝ)
    (X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ)
    (T : ℝ) : Prop where
  /-- Joint continuity of `X` on `[0, 1] × [0, T]`. -/
  cont_X : ∀ k, ContinuousOn (fun p : ℝ × ℝ ↦ X p.1 p.2 k) (Icc 0 1 ×ˢ Icc 0 T)
  /-- Joint continuity of `w` on `[0, 1] × [0, T]`. -/
  cont_w : ∀ m, ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2 m) (Icc 0 1 ×ˢ Icc 0 T)
  /-- Integral ODE satisfaction along vertical fibres. -/
  ode_eq : ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, ∀ k : FrBDIdx n₁ n₂,
    X z t k = X₀ z k + ∫ s in (0 : ℝ)..t, F (X z s) (w z s) z k
  /-- Positive-characteristic Duhamel formula. -/
  pde_pos_eq : ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin 4,
    wPos (w z t) i =
      if hitPos lam i z t ≤ 0 then
        wPos (w₀ (charPos lam i z t 0)) i +
          ∫ s in (0 : ℝ)..t,
            wPos (Gsrc (X (charPos lam i z t s) s) (w (charPos lam i z t s) s)
              (charPos lam i z t s)) i
      else
        wPos (H (wPos (w 1 (hitPos lam i z t))) (wNeg (w 0 (hitPos lam i z t)))
            (U (hitPos lam i z t))) i +
          ∫ s in hitPos lam i z t..t,
            wPos (Gsrc (X (charPos lam i z t s) s) (w (charPos lam i z t s) s)
              (charPos lam i z t s)) i
  /-- Negative-characteristic Duhamel formula. -/
  pde_neg_eq : ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin 4,
    wNeg (w z t) i =
      if hitNeg lam i z t ≤ 0 then
        wNeg (w₀ (charNeg lam i z t 0)) i +
          ∫ s in (0 : ℝ)..t,
            wNeg (Gsrc (X (charNeg lam i z t s) s) (w (charNeg lam i z t s) s)
              (charNeg lam i z t s)) i
      else
        wNeg (H (wPos (w 1 (hitNeg lam i z t))) (wNeg (w 0 (hitNeg lam i z t)))
            (U (hitNeg lam i z t))) i +
          ∫ s in hitNeg lam i z t..t,
            wNeg (Gsrc (X (charNeg lam i z t s) s) (w (charNeg lam i z t s) s)
              (charNeg lam i z t s)) i

/-- Generalised solution on the half-open maximal interval `[0, t_{max})` (`t_{max} : ℝ≥0∞`),
meaning restriction to `[0, T]` is a generalised solution for every finite `0 ≤ T < t_{max}`. -/
@[expose] def IsGeneralisedSolutionBefore {n₁ n₂ nU : ℕ}
    (lam : Fin 4 → ℝ)
    (F : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (FrBDIdx n₁ n₂ → ℝ))
    (Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ))
    (H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ))
    (U : ℝ → Fin nU → ℝ)
    (X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ) (w₀ : ℝ → Fin 8 → ℝ)
    (X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ)
    (tMax : ℝ≥0∞) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < tMax →
    IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X w T

/-- Global-in-time generalised solution on `[0, 1] × [0, ∞)` (`t_{max} = ∞`). -/
@[expose] def IsGlobalGeneralisedSolution {n₁ n₂ nU : ℕ}
    (lam : Fin 4 → ℝ)
    (F : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (FrBDIdx n₁ n₂ → ℝ))
    (Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ))
    (H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ))
    (U : ℝ → Fin nU → ℝ)
    (X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ) (w₀ : ℝ → Fin 8 → ℝ)
    (X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ) : Prop :=
  IsGeneralisedSolutionBefore lam F Gsrc H U X₀ w₀ X w ⊤

/-- Restriction of a generalised solution on `[0, T₂]` to `[0, T₁]` (`0 ≤ T₁ ≤ T₂`). -/
theorem IsGeneralisedSolutionOn.mono {n₁ n₂ nU : ℕ}
    {lam : Fin 4 → ℝ}
    {F : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (FrBDIdx n₁ n₂ → ℝ)}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {T₁ T₂ : ℝ}
    (h12 : T₁ ≤ T₂) (hsol : IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X w T₂) :
    IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X w T₁ where
  cont_X k := (hsol.cont_X k).mono (prod_mono Subset.rfl (Icc_subset_Icc_right h12))
  cont_w m := (hsol.cont_w m).mono (prod_mono Subset.rfl (Icc_subset_Icc_right h12))
  ode_eq z hz t ht k := hsol.ode_eq z hz t ⟨ht.1, ht.2.trans h12⟩ k
  pde_pos_eq z hz t ht i := hsol.pde_pos_eq z hz t ⟨ht.1, ht.2.trans h12⟩ i
  pde_neg_eq z hz t ht i := hsol.pde_neg_eq z hz t ⟨ht.1, ht.2.trans h12⟩ i

/-- Every generalised solution satisfies the initial conditions `X(z, 0) = X₀(z)` and
`w(z, 0) = w₀(z)` for all `z ∈ [0, 1]`. -/
theorem IsGeneralisedSolutionOn.init_eq {n₁ n₂ nU : ℕ}
    {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {F : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (FrBDIdx n₁ n₂ → ℝ)}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hsol : IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X w T)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    X z 0 = X₀ z ∧ w z 0 = w₀ z := by
  have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  refine ⟨funext fun k ↦ ?_, funext fun m ↦ ?_⟩
  · simpa using hsol.ode_eq z hz 0 ht0 k
  · by_cases hm : m.1 < 4
    · let i : Fin 4 := ⟨m.1, hm⟩
      have hhit : hitPos lam i z 0 ≤ 0 := by
        unfold hitPos; linarith [div_nonneg hz.1 (hlam i).le]
      have hp := hsol.pde_pos_eq z hz 0 ht0 i
      simp only [hhit, ↓reduceIte, charPos, sub_zero, mul_zero, intervalIntegral.integral_same,
        add_zero] at hp
      exact hp
    · let i : Fin 4 := ⟨m.1 - 4, by omega⟩
      have hhit : hitNeg lam i z 0 ≤ 0 := by
        unfold hitNeg; linarith [div_nonneg (sub_nonneg.mpr hz.2) (hlam i).le]
      have hn := hsol.pde_neg_eq z hz 0 ht0 i
      simp only [hhit, ↓reduceIte, charNeg, sub_zero, mul_zero, add_zero,
        intervalIntegral.integral_same] at hn
      have hm_eq : m = ⟨i.1 + 4, by omega⟩ := by ext; simp [i]; omega
      rw [hm_eq]
      exact hn

/-- Every generalised solution with zeroth-order compatible initial data satisfies the boundary
condition `[w^+(0, t); w^-(1, t)] = H(w^+(1, t), w^-(0, t), U(t))` for every `t ∈ [0, T]`. -/
theorem IsGeneralisedSolutionOn.boundary_eq {n₁ n₂ nU : ℕ}
    {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {F : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (FrBDIdx n₁ n₂ → ℝ)}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {T : ℝ}
    (hcompat : ZerothOrderCompatible H w₀ (U 0))
    (hsol : IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X w T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ZerothOrderCompatible H (fun z ↦ w z t) (U t) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  by_cases ht0 : t = 0
  · subst ht0
    have h00 := (hsol.init_eq hlam hT ⟨le_rfl, zero_le_one⟩).2
    have h10 := (hsol.init_eq hlam hT ⟨zero_le_one, le_rfl⟩).2
    unfold ZerothOrderCompatible at hcompat ⊢
    simpa only [h00, h10] using hcompat
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hnle : ¬(t ≤ 0) := not_le.mpr ht_pos
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hp := hsol.pde_pos_eq 0 ⟨le_rfl, zero_le_one⟩ t ht i
      have hhit : hitPos lam i 0 t = t := by simp [hitPos]
      simp only [hhit, hnle, ↓reduceIte, intervalIntegral.integral_same, add_zero] at hp
      exact hp
    · have hn := hsol.pde_neg_eq 1 ⟨zero_le_one, le_rfl⟩ t ht i
      have hhit : hitNeg lam i 1 t = t := by simp [hitNeg]
      simp only [hhit, hnle, ↓reduceIte, intervalIntegral.integral_same, add_zero] at hn
      exact hn

/-- Every smooth classical trajectory `(X, w)` satisfying the initial data, boundary condition, and
directional derivatives along vertical ODE fibres and characteristic curves on `[0, 1] × [0, T]`
is a generalised solution on `[0, T]` by the Fundamental Theorem of Calculus. -/
theorem IsGeneralisedSolutionOn.of_classical {n₁ n₂ nU : ℕ}
    {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {F : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (FrBDIdx n₁ n₂ → ℝ)}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {T : ℝ}
    (hcont_X : ∀ k, ContinuousOn (fun p : ℝ × ℝ ↦ X p.1 p.2 k) (Icc 0 1 ×ˢ Icc 0 T))
    (hcont_w : ∀ m, ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2 m) (Icc 0 1 ×ˢ Icc 0 T))
    (hcont_F : ∀ z ∈ Icc (0 : ℝ) 1, ∀ k,
      ContinuousOn (fun s ↦ F (X z s) (w z s) z k) (Icc 0 T))
    (hcont_Gpos : ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin 4,
      ContinuousOn (fun s ↦ wPos (Gsrc (X (charPos lam i z t s) s)
        (w (charPos lam i z t s) s) (charPos lam i z t s)) i)
        (Icc (max 0 (hitPos lam i z t)) t))
    (hcont_Gneg : ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin 4,
      ContinuousOn (fun s ↦ wNeg (Gsrc (X (charNeg lam i z t s) s)
        (w (charNeg lam i z t s) s) (charNeg lam i z t s)) i)
        (Icc (max 0 (hitNeg lam i z t)) t))
    (hinit_X : ∀ z ∈ Icc (0 : ℝ) 1, X z 0 = X₀ z)
    (hinit_w : ∀ z ∈ Icc (0 : ℝ) 1, w z 0 = w₀ z)
    (hbc : ∀ t ∈ Icc (0 : ℝ) T, ZerothOrderCompatible H (fun z ↦ w z t) (U t))
    (hode : ∀ z ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T, ∀ k,
      HasDerivAt (fun τ ↦ X z τ k) (F (X z s) (w z s) z k) s)
    (hpde_pos : ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin 4,
      ∀ s ∈ Icc (max 0 (hitPos lam i z t)) t,
        HasDerivAt (fun τ ↦ wPos (w (charPos lam i z t τ) τ) i)
          (wPos (Gsrc (X (charPos lam i z t s) s) (w (charPos lam i z t s) s)
            (charPos lam i z t s)) i) s)
    (hpde_neg : ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin 4,
      ∀ s ∈ Icc (max 0 (hitNeg lam i z t)) t,
        HasDerivAt (fun τ ↦ wNeg (w (charNeg lam i z t τ) τ) i)
          (wNeg (Gsrc (X (charNeg lam i z t s) s) (w (charNeg lam i z t s) s)
            (charNeg lam i z t s)) i) s) :
    IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X w T where
  cont_X := hcont_X
  cont_w := hcont_w
  ode_eq z hz t ht k := by
    have hsub : uIcc 0 t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have hint : IntervalIntegrable (fun s ↦ F (X z s) (w z s) z k) volume 0 t :=
      ((hcont_F z hz k).mono hsub).intervalIntegrable (μ := volume)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hode z hz s (hsub hs) k) hint,
      hinit_X z hz]
    ring
  pde_pos_eq z hz t ht i := by
    split_ifs with hτ
    · have hmax : max 0 (hitPos lam i z t) = 0 := max_eq_left hτ
      have hu : uIcc 0 t = Icc (max 0 (hitPos lam i z t)) t := by
        rw [uIcc_of_le ht.1, hmax]
      have hint := (hu ▸ hcont_Gpos z hz t ht i).intervalIntegrable (μ := volume)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hpde_pos z hz t ht i s (hu ▸ hs)) hint]
      have hz0 : charPos lam i z t 0 ∈ Icc (0 : ℝ) 1 :=
        charPos_mem_Icc_of_hitPos_nonpos (hlam i) hz ⟨le_rfl, ht.1⟩ hτ
      rw [charPos_self, hinit_w _ hz0]
      ring
    · push Not at hτ
      have hτ_le_t : hitPos lam i z t ≤ t := by
        unfold hitPos; linarith [div_nonneg hz.1 (hlam i).le]
      have hmax : max 0 (hitPos lam i z t) = hitPos lam i z t := max_eq_right hτ.le
      have hu : uIcc (hitPos lam i z t) t = Icc (max 0 (hitPos lam i z t)) t := by
        rw [uIcc_of_le hτ_le_t, hmax]
      have hint := (hu ▸ hcont_Gpos z hz t ht i).intervalIntegrable (μ := volume)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hpde_pos z hz t ht i s (hu ▸ hs)) hint]
      have hhit_mem : hitPos lam i z t ∈ Icc (0 : ℝ) T := ⟨hτ.le, hτ_le_t.trans ht.2⟩
      have hbc_hit := (hbc _ hhit_mem).1 i
      rw [charPos_self, charPos_hitPos (hlam i).ne', ← hbc_hit]
      ring
  pde_neg_eq z hz t ht i := by
    split_ifs with hτ
    · have hmax : max 0 (hitNeg lam i z t) = 0 := max_eq_left hτ
      have hu : uIcc 0 t = Icc (max 0 (hitNeg lam i z t)) t := by
        rw [uIcc_of_le ht.1, hmax]
      have hint := (hu ▸ hcont_Gneg z hz t ht i).intervalIntegrable (μ := volume)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hpde_neg z hz t ht i s (hu ▸ hs)) hint]
      have hz0 : charNeg lam i z t 0 ∈ Icc (0 : ℝ) 1 :=
        charNeg_mem_Icc_of_hitNeg_nonpos (hlam i) hz ⟨le_rfl, ht.1⟩ hτ
      rw [charNeg_self, hinit_w _ hz0]
      ring
    · push Not at hτ
      have hτ_le_t : hitNeg lam i z t ≤ t := by
        unfold hitNeg; linarith [div_nonneg (sub_nonneg.mpr hz.2) (hlam i).le]
      have hmax : max 0 (hitNeg lam i z t) = hitNeg lam i z t := max_eq_right hτ.le
      have hu : uIcc (hitNeg lam i z t) t = Icc (max 0 (hitNeg lam i z t)) t := by
        rw [uIcc_of_le hτ_le_t, hmax]
      have hint := (hu ▸ hcont_Gneg z hz t ht i).intervalIntegrable (μ := volume)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hpde_neg z hz t ht i s (hu ▸ hs)) hint]
      have hhit_mem : hitNeg lam i z t ∈ Icc (0 : ℝ) T := ⟨hτ.le, hτ_le_t.trans ht.2⟩
      have hbc_hit := (hbc _ hhit_mem).2 i
      rw [charNeg_self, charNeg_hitNeg (hlam i).ne', ← hbc_hit]
      ring

end Papers.arxiv_2610_22189

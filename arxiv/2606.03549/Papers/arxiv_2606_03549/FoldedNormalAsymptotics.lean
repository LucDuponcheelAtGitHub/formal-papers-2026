module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim A. Porvatov, Andrey A. Dukhovny, and Andrey M. Lange, "How Many Trees in a Random Forest?
A Revisited Approach With Plateau Search and Optuna Integration", arXiv:2606.03549 (v2),
https://arxiv.org/abs/2606.03549 (IEEE Access 14, 2026, pp. 93670-93693, DOI:
10.1109/ACCESS.2026.3705574). Original paper copyright (c) 2026 the authors, licensed under CC BY
4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2606_03549.DeltaMethod
public import Papers.arxiv_2606_03549.PowerLawLimit
public import Papers.arxiv_2606_03549.VarianceAsymptotics
public import TauCeti.Probability.Distributions.FoldedNormal.Moments
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Folded-Normal Variance Factor and Absolute Relative Plateau Variance

This module formalizes the folded-normal variance reduction factor and the conditional variance
asymptotics for the absolute relative difference `|(S_R - S_B) / S_B|` from Section 3.3 and the
Appendix of Porvatov, Dukhovny, and Lange, *How Many Trees in a Random Forest? A Revisited
Approach With Plateau Search and Optuna Integration* (`arXiv:2606.03549v2`).

## Main declarations

- `Papers.«arxiv-2606.03549».foldedNormalVarFactor`,
  `Papers.«arxiv-2606.03549».foldedNormalVarFactor_zero`,
  `Papers.«arxiv-2606.03549».foldedNormalVarFactor_zero_pos`,
  `Papers.«arxiv-2606.03549».continuous_foldedNormalVarFactor`,
  `Papers.«arxiv-2606.03549».tendsto_foldedNormalVarFactor_zero`: folded-normal variance reduction
  factor `1 + ρ² - (√(2 / π) * exp(-ρ² / 2) + ρ * (1 - 2 * Φ(-ρ)))²`, its value `1 - 2 / π > 0`
  at `ρ = 0`, continuity on `ℝ`, and convergence to `1 - 2 / π` as `ρ → 0`.
- `Papers.«arxiv-2606.03549».variance_abs_gaussianReal`,
  `Papers.«arxiv-2606.03549».variance_abs_gaussian_seq_isEquivalent`: exact folded-normal
  variance identity `Var[|Z|] = Var[Z] * foldedNormalVarFactor (𝔼[Z] / √Var[Z])` and asymptotic
  equivalence `Var[|G_B|] ~ (1 - 2 / π) * C / B` when `Var[G_B] ~ C / B` and
  `𝔼[G_B] / √Var[G_B] → 0`.
- `Papers.«arxiv-2606.03549».variance_abs_relDiff_isEquivalent`,
  `Papers.«arxiv-2606.03549».variance_abs_relDiff_isEquivalent_of_powerLaw`: asymptotic conditional
  variance `Var[|(S_R - S_B) / S_B| | P_B] ~ (1 - 2 / π) * (v / S_∞²) * ((1 - sf⁻¹) / B)` as
  `B → ∞` for power-law conditional mean trajectories with exponent `γ > 1/2`.

## Source correspondence

- `main.tex`:
  - Section 3.3 (`\label{prop:absolute_variance}`, `\eqref{eq:prop3_main}`, lines 1117–1147) and
    Appendix (lines 1842–1930).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real
open scoped NNReal Topology

namespace Papers.arxiv_2606_03549

/-- Folded-normal variance reduction factor for a Gaussian random variable `Z ~ 𝒩(μ, σ²)` with
mean-to-standard-deviation ratio `ρ = μ / σ`:
`Var[|Z|] / Var[Z] = 1 + ρ² - (√(2 / π) * exp(-ρ² / 2) + ρ * (1 - 2 * Φ(-ρ)))²`. -/
def foldedNormalVarFactor (ρ : ℝ) : ℝ :=
  1 + ρ ^ 2 -
    (√(2 / π) * Real.exp (-ρ ^ 2 / 2) +
      ρ * (1 - 2 * (cdf (gaussianReal 0 1) (-ρ) : ℝ))) ^ 2

/-- Unfolding formula for `foldedNormalVarFactor`. -/
theorem foldedNormalVarFactor_def (ρ : ℝ) :
    foldedNormalVarFactor ρ =
      1 + ρ ^ 2 -
        (√(2 / π) * Real.exp (-ρ ^ 2 / 2) +
          ρ * (1 - 2 * (cdf (gaussianReal 0 1) (-ρ) : ℝ))) ^ 2 :=
  rfl

/-- At `ρ = 0` (centered Gaussian), the folded-normal variance reduction factor equals
`1 - 2 / π`. -/
@[simp, grind =]
theorem foldedNormalVarFactor_zero : foldedNormalVarFactor 0 = 1 - 2 / π := by
  rw [foldedNormalVarFactor_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, neg_zero,
    zero_div, Real.exp_zero, mul_one, zero_mul]
  rw [Real.sq_sqrt (by positivity)]

/-- At `ρ = 0`, the folded-normal variance reduction factor `1 - 2 / π` is strictly positive. -/
theorem foldedNormalVarFactor_zero_pos : 0 < foldedNormalVarFactor 0 := by
  rw [foldedNormalVarFactor_zero]
  have hsin : (1 / 2 : ℝ) < π / 6 := by
    simpa only [Real.sin_pi_div_six] using Real.sin_lt (by positivity : 0 < π / 6)
  have hpi : (2 : ℝ) < π := by linarith
  have hdiv : 2 / π < 1 := (div_lt_one (lt_trans zero_lt_two hpi)).mpr hpi
  linarith

/-- Continuity of `foldedNormalVarFactor` everywhere on `ℝ`. -/
theorem continuous_foldedNormalVarFactor : Continuous foldedNormalVarFactor := by
  have heq : foldedNormalVarFactor = fun ρ : ℝ ↦
      1 + ρ ^ 2 -
        (√(2 / π) * Real.exp (-ρ ^ 2 / 2) +
          ρ * (1 - 2 * ((1 + TauCeti.Real.erf ((-ρ) / √2)) / 2))) ^ 2 := by
    ext ρ
    rw [foldedNormalVarFactor_def, TauCeti.Probability.cdf_gaussianReal_zero_one (-ρ)]
  rw [heq]
  have herf : Continuous (fun ρ : ℝ ↦ TauCeti.Real.erf ((-ρ) / √2)) :=
    TauCeti.Real.continuous_erf.comp (by fun_prop)
  fun_prop

/-- As the mean-to-standard-deviation ratio `ρ → 0`, `foldedNormalVarFactor ρ → 1 - 2 / π`. -/
theorem tendsto_foldedNormalVarFactor_zero :
    Tendsto foldedNormalVarFactor (nhds 0) (nhds (1 - 2 / π)) := by
  simpa only [foldedNormalVarFactor_zero] using continuous_foldedNormalVarFactor.tendsto 0

/-- Exact folded-normal variance identity: for any Gaussian random variable `Z ~ 𝒩(m, v)` with
`v ≠ 0`, `Var[|Z|] = Var[Z] * foldedNormalVarFactor (𝔼[Z] / √Var[Z])`. -/
theorem variance_abs_gaussianReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hZ : HasLaw Z (gaussianReal m v) P) :
    Var[fun ω ↦ |Z ω|; P] =
      Var[Z; P] * foldedNormalVarFactor (P[Z] / √Var[Z; P]) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set σ : ℝ := √(v : ℝ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
  have hσ_sq : σ ^ 2 = (v : ℝ) := Real.sq_sqrt hv_pos.le
  have hmean : P[Z] = m := hZ.integral_eq.trans integral_id_gaussianReal
  have hvar : Var[Z; P] = (v : ℝ) := hZ.variance_eq.trans variance_id_gaussianReal
  have hfold := (hZ.abs_gaussianReal_foldedNormalMeasure hv).variance_foldedNormalMeasure hσ_pos
  change Var[fun ω ↦ |Z ω|; P] = _ at hfold
  rw [hfold, hmean, hvar, foldedNormalVarFactor_def]
  have hcdf : (cdf (gaussianReal 0 1) (-(m / σ)) : ℝ) =
      1 - (cdf (gaussianReal 0 1) (m / σ) : ℝ) :=
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg (m / σ)
  have hσ_def : √(v : ℝ) = σ := rfl
  rw [hcdf, hσ_def, ← hσ_sq]
  have hexp : -(m / σ) ^ 2 / 2 = -m ^ 2 / (2 * σ ^ 2) := by
    field_simp [hσ_pos.ne']
  rw [hexp]
  field_simp [hσ_pos.ne']
  ring

/-- Asymptotic variance of `|G_B|` for a sequence of exact Gaussian random variables
`G_B ~ 𝒩(μ_G(B), v_G(B))` with `v_G(B) ~ C / B` (`C > 0`) and vanishing mean-to-standard-deviation
ratio `μ_G(B) / √v_G(B) → 0`:
`Var[|G_B|] ~ (1 - 2 / π) * C / B` as `B → ∞`. -/
theorem variance_abs_gaussian_seq_isEquivalent
    {Ω : ℕ → Type*} [∀ B, MeasurableSpace (Ω B)] (P : (B : ℕ) → Measure (Ω B))
    (G : (B : ℕ) → Ω B → ℝ) (μG : ℕ → ℝ) (vG : ℕ → ℝ≥0) {C : ℝ} (hC : 0 < C)
    (hG : ∀ B, HasLaw (G B) (gaussianReal (μG B) (vG B)) (P B))
    (hvG : (fun B : ℕ ↦ (vG B : ℝ)) ~[atTop] (fun B : ℕ ↦ C / (B : ℝ)))
    (hρ : Tendsto (fun B : ℕ ↦ μG B / √(vG B : ℝ)) atTop (nhds 0)) :
    (fun B : ℕ ↦ Var[fun ω ↦ |G B ω|; P B]) ~[atTop]
      (fun B : ℕ ↦ (1 - 2 / π) * C / (B : ℝ)) := by
  have hv_pos : ∀ᶠ B : ℕ in atTop, 0 < (vG B : ℝ) := by
    obtain ⟨φ, hφ, heq⟩ := isEquivalent_iff_exists_eq_mul.mp hvG
    filter_upwards [heq, hφ.eventually (lt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with
      B hB hφB hB_pos
    simp only [Pi.mul_apply] at hB
    rw [hB]
    exact mul_pos hφB (div_pos hC (Nat.cast_pos.mpr hB_pos))
  have hfactor : Tendsto (fun B : ℕ ↦ foldedNormalVarFactor (μG B / √(vG B : ℝ)))
      atTop (nhds (1 - 2 / π)) :=
    tendsto_foldedNormalVarFactor_zero.comp hρ
  have hvarG : (fun B : ℕ ↦ Var[G B; P B]) ~[atTop] (fun B : ℕ ↦ C / (B : ℝ)) := by
    refine hvG.congr_left ?_
    filter_upwards with B
    exact ((hG B).variance_eq.trans variance_id_gaussianReal).symm
  have heq_prod : (fun B : ℕ ↦ Var[fun ω ↦ |G B ω|; P B]) =ᶠ[atTop]
      fun B : ℕ ↦ foldedNormalVarFactor (μG B / √(vG B : ℝ)) * Var[G B; P B] := by
    filter_upwards [hv_pos] with B hBv
    have hv_ne : vG B ≠ 0 := NNReal.coe_ne_zero.mp hBv.ne'
    have hmean : (P B)[G B] = μG B := (hG B).integral_eq.trans integral_id_gaussianReal
    have hvar : Var[G B; P B] = (vG B : ℝ) := (hG B).variance_eq.trans variance_id_gaussianReal
    rw [variance_abs_gaussianReal (P B) hv_ne (hG B), hmean, hvar, mul_comm]
  have h1m2pi_pos : 0 < 1 - 2 / π := by
    simpa only [foldedNormalVarFactor_zero] using foldedNormalVarFactor_zero_pos
  have hfactor_equiv : (fun B : ℕ ↦ foldedNormalVarFactor (μG B / √(vG B : ℝ))) ~[atTop]
      fun _ : ℕ ↦ 1 - 2 / π :=
    (isEquivalent_const_iff_tendsto h1m2pi_pos.ne').mpr hfactor
  have hmul := hfactor_equiv.mul hvarG
  refine (hmul.congr_left heq_prod.symm).congr_right ?_
  filter_upwards with B
  simp only [Pi.mul_apply]
  ring

/-- Helper: for any Gaussian measure `gaussianReal m v`, the second moment of the identity equals
`v + m²`. -/
private theorem integral_sq_gaussianReal_local (m : ℝ) (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal m v = (v : ℝ) + m ^ 2 := by
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal m v) := memLp_id_gaussianReal 2
  have hvar := variance_eq_sub hmem
  simp only [Pi.pow_apply, id_eq] at hvar
  rw [variance_id_gaussianReal, integral_id_gaussianReal] at hvar
  linarith

/-- Helper: for any `L²(P)` random variable `X`, `Var[|X|; P] = Var[X; P] + P[X]² - P[|X|]²`. -/
private theorem variance_abs_eq_variance_add_sq_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    Var[fun ω ↦ |X ω|; P] = Var[X; P] + P[X] ^ 2 - (P[fun ω ↦ |X ω|]) ^ 2 := by
  have hAbs : MemLp (fun ω ↦ |X ω|) 2 P := by
    simpa only [← Real.norm_eq_abs] using hX.norm
  have hvarX := variance_eq_sub hX
  have hvarAbs := variance_eq_sub hAbs
  simp only [Pi.pow_apply, sq_abs] at hvarX hvarAbs
  linarith

/-- Helper: under `Var[G_B] = O(B⁻¹)` and `P[G_B] = O(B^(-min γ 1))` with `γ > 1/2`, the sum
`P[|G_B|] + ∫ |x| d𝒩(P[G_B], Var[G_B])` is `O(B^(-1/2))` as `B → ∞`. -/
private theorem isBigO_abs_integral_add_gaussian
    {Ω : ℕ → Type*} [∀ B, MeasurableSpace (Ω B)] (P : (B : ℕ) → Measure (Ω B))
    [∀ B, IsProbabilityMeasure (P B)] (G : (B : ℕ) → Ω B → ℝ) {γ : ℝ} (hγ : 1 / 2 < γ)
    (hG2 : ∀ B, MemLp (G B) 2 (P B))
    (hMean : (fun B : ℕ ↦ (P B)[G B]) =O[atTop] (fun B : ℕ ↦ (B : ℝ) ^ (-min γ 1)))
    (hVar : (fun B ↦ Var[G B; P B]) =O[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹)) :
    (fun B : ℕ ↦ (P B)[fun ω ↦ |G B ω|] +
        ∫ x : ℝ, |x| ∂gaussianReal ((P B)[G B]) (Var[G B; P B].toNNReal)) =O[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hMean_half : (fun B : ℕ ↦ (P B)[G B]) =O[atTop] (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))) := by
    refine hMean.trans (isBigO_iff.mpr ⟨1, ?_⟩)
    filter_upwards [eventually_ge_atTop 1] with B hB1
    have hB_ge : (1 : ℝ) ≤ (B : ℝ) := Nat.one_le_cast.mpr hB1
    have hB_pos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le zero_lt_one hB_ge
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hB_pos _).le,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hB_pos _).le]
    exact Real.rpow_le_rpow_of_exponent_le hB_ge
      (neg_le_neg (le_trans (by norm_num) (le_min hγ.le (by norm_num))))
  have hMeanSq_O : (fun B : ℕ ↦ (P B)[G B] ^ 2) =O[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
    have hsq := hMean_half.pow 2
    refine hsq.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop 1] with B _
    have hB_nonneg : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    change ((B : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (B : ℝ)⁻¹
    rw [← Real.rpow_natCast ((B : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hB_nonneg]
    norm_num [Real.rpow_neg_one]
  have hSecond_O : (fun B : ℕ ↦ Var[G B; P B] + (P B)[G B] ^ 2) =O[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹) :=
    hVar.add hMeanSq_O
  obtain ⟨C2, hC2, hC2_ev⟩ := hSecond_O.exists_pos
  rw [isBigOWith_iff] at hC2_ev
  refine isBigO_iff.mpr ⟨2 * √C2, ?_⟩
  filter_upwards [hC2_ev, eventually_ge_atTop 1] with B hB_sec hB1
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
  have hsec_nonneg : 0 ≤ Var[G B; P B] + (P B)[G B] ^ 2 :=
    add_nonneg (variance_nonneg _ _) (sq_nonneg _)
  rw [Real.norm_of_nonneg hsec_nonneg,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B))] at hB_sec
  have hAbs_mem : MemLp (fun ω ↦ |G B ω|) 2 (P B) := by
    simpa only [← Real.norm_eq_abs] using (hG2 B).norm
  have hG_abs_le : (P B)[fun ω ↦ |G B ω|] ≤ √(Var[G B; P B] + (P B)[G B] ^ 2) := by
    have hvar_abs := variance_eq_sub hAbs_mem
    have hvar_G := variance_eq_sub (hG2 B)
    simp only [Pi.pow_apply, sq_abs] at hvar_abs hvar_G
    have hsq_le : (P B)[fun ω ↦ |G B ω|] ^ 2 ≤ Var[G B; P B] + (P B)[G B] ^ 2 := by
      linarith [variance_nonneg (fun ω ↦ |G B ω|) (P B)]
    exact Real.le_sqrt_of_sq_le hsq_le
  have hZ_abs_le : (∫ x : ℝ, |x| ∂gaussianReal ((P B)[G B]) (Var[G B; P B].toNNReal)) ≤
      √(Var[G B; P B] + (P B)[G B] ^ 2) := by
    let Q := gaussianReal ((P B)[G B]) (Var[G B; P B].toNNReal)
    have hAbs_memQ : MemLp (fun x : ℝ ↦ |x|) 2 Q := by
      simp only [← Real.norm_eq_abs]
      exact (memLp_id_gaussianReal 2).norm
    have hvar_abs := variance_eq_sub hAbs_memQ
    simp only [Pi.pow_apply, sq_abs] at hvar_abs
    have h2eq : ∫ x : ℝ, x ^ 2 ∂Q = Var[G B; P B] + (P B)[G B] ^ 2 := by
      simpa only [Q, Real.coe_toNNReal _ (variance_nonneg _ _)] using
        integral_sq_gaussianReal_local ((P B)[G B]) (Var[G B; P B].toNNReal)
    have hsq_le : (∫ x : ℝ, |x| ∂Q) ^ 2 ≤ Var[G B; P B] + (P B)[G B] ^ 2 := by
      linarith [variance_nonneg (fun x : ℝ ↦ |x|) Q]
    exact Real.le_sqrt_of_sq_le hsq_le
  have h_nonneg : 0 ≤ (P B)[fun ω ↦ |G B ω|] +
      ∫ x : ℝ, |x| ∂gaussianReal ((P B)[G B]) (Var[G B; P B].toNNReal) :=
    add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)
  rw [Real.norm_of_nonneg h_nonneg, Real.norm_of_nonneg (Real.rpow_pos_of_pos hB_pos _).le]
  calc
    (P B)[fun ω ↦ |G B ω|] +
        ∫ x : ℝ, |x| ∂gaussianReal ((P B)[G B]) (Var[G B; P B].toNNReal)
      ≤ √(Var[G B; P B] + (P B)[G B] ^ 2) + √(Var[G B; P B] + (P B)[G B] ^ 2) :=
        add_le_add hG_abs_le hZ_abs_le
    _ = 2 * √(Var[G B; P B] + (P B)[G B] ^ 2) := by ring
    _ ≤ 2 * √(C2 * (B : ℝ)⁻¹) := by gcongr
    _ = (2 * √C2) * (B : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_mul hC2.le, Real.sqrt_inv, Real.sqrt_eq_rpow (B : ℝ),
          ← Real.rpow_neg hB_pos.le]
        ring

/-- Helper: for any sequence of Gaussian measures `𝒩(μ_G(B), Var[G_B])` with `Var[G_B] ~ C / B`
(`C > 0`) and `μ_G(B) / √Var[G_B] → 0`, the folded-normal variance satisfies
`Var[|id|; 𝒩(μ_G(B), Var[G_B])] ~ (1 - 2 / π) * C / B`. -/
private theorem variance_abs_gaussian_of_var_equiv (μG vG : ℕ → ℝ) {C : ℝ} (hC : 0 < C)
    (hvG_nonneg : ∀ B, 0 ≤ vG B) (hvG : vG ~[atTop] (fun B : ℕ ↦ C / (B : ℝ)))
    (hρ : Tendsto (fun B : ℕ ↦ μG B / √(vG B)) atTop (nhds 0)) :
    (fun B : ℕ ↦ Var[fun x : ℝ ↦ |x|; gaussianReal (μG B) (vG B).toNNReal]) ~[atTop]
      (fun B : ℕ ↦ (1 - 2 / π) * C / (B : ℝ)) := by
  have hlaw_fn : ∀ B, HasLaw (fun x : ℝ ↦ μG B + √(vG B) * x)
      (gaussianReal (μG B) (vG B).toNNReal) (gaussianReal (0 : ℝ) 1) := fun B ↦ by
    have hlaw := gaussianReal_const_add
      (gaussianReal_const_mul (HasLaw.id (μ := gaussianReal (0 : ℝ) 1)) √(vG B)) (μG B)
    convert hlaw using 1
    · rfl
    · rw [mul_zero, zero_add]
      congr 1
      rw [mul_one]
      ext
      simp [Real.sq_sqrt (hvG_nonneg B), Real.coe_toNNReal _ (hvG_nonneg B)]
  have hZ := variance_abs_gaussian_seq_isEquivalent
    (P := fun _ : ℕ ↦ gaussianReal (0 : ℝ) 1)
    (G := fun B (x : ℝ) ↦ μG B + √(vG B) * x)
    (μG := μG) (vG := fun B ↦ (vG B).toNNReal) hC
    hlaw_fn
    (hvG.congr_left (Eventually.of_forall fun B ↦ (Real.coe_toNNReal _ (hvG_nonneg B)).symm))
    (hρ.congr' (Eventually.of_forall fun B ↦ by simp only [Real.coe_toNNReal _ (hvG_nonneg B)]))
  refine hZ.congr_left ?_
  filter_upwards with B
  rw [← (hlaw_fn B).map_eq, variance_map (by fun_prop) (by fun_prop)]
  rfl

/-- Asymptotic conditional variance of the absolute relative plateau statistic
`|(S_R - S_B) / S_B|`: under a power-law conditional mean trajectory with exponent `γ > 1/2`,
`S_∞ ≠ 0`, `sf > 1`, `v > 0`, first-order variance–covariance scaling, delta-method moment bounds,
and asymptotic Gaussian expectation matching
`(P_B)[|G_B|] - ∫ |x| d𝒩(𝔼[G_B], Var[G_B]) = o(B^(-1/2))`,
`Var[|(S_R - S_B) / S_B| | P_B] ~ (1 - 2 / π) * (v / S_∞²) * ((1 - sf⁻¹) / B)` as `B → ∞`. -/
theorem variance_abs_relDiff_isEquivalent
    {Ω : ℕ → Type*} [∀ B, MeasurableSpace (Ω B)] (P : (B : ℕ) → Measure (Ω B))
    [∀ B, IsProbabilityMeasure (P B)] (S_B S_R : (B : ℕ) → Ω B → ℝ) (R : ℕ → ℕ)
    {S_inf c γ v sf δ : ℝ} (hS : S_inf ≠ 0) (hγ : 1 / 2 < γ) (hv : 0 < v) (hsf : 1 < sf)
    (hδ : 0 < δ)
    (hLB : ∀ B, ∀ᵐ ω ∂(P B), δ ≤ |S_B B ω|)
    (hB4 : ∀ B, MemLp (S_B B) 4 (P B)) (hR4 : ∀ B, MemLp (S_R B) 4 (P B))
    (hμB : (fun B : ℕ ↦ (P B)[S_B B] - (S_inf + c * (B : ℝ) ^ (-γ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ)))
    (hμR : (fun B : ℕ ↦ (P B)[S_R B] - (S_inf + c * sf ^ (-γ) * (B : ℝ) ^ (-γ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ)))
    (hR : Tendsto (fun B : ℕ ↦ (R B : ℝ) / (sf * (B : ℝ))) atTop (nhds 1))
    (hScale : HasFirstOrderVarScalingNat
      (fun B ↦ Var[S_B B; P B]) (fun B ↦ Var[S_R B; P B])
      (fun B ↦ cov[S_B B, S_R B; P B]) R v)
    (hm4B : (fun B ↦ (P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hm4R : (fun B ↦ (P B)[fun ω ↦ (S_R B ω - (P B)[S_R B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hGauss : (fun B : ℕ ↦
        (P B)[fun ω ↦ |relDiff (S_B B ω) (S_R B ω)|] -
          ∫ x : ℝ, |x| ∂gaussianReal ((P B)[fun ω ↦ relDiff (S_B B ω) (S_R B ω)])
            (Var[fun ω ↦ relDiff (S_B B ω) (S_R B ω); P B].toNNReal)) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ)))) :
    (fun B : ℕ ↦ Var[fun ω ↦ |relDiff (S_B B ω) (S_R B ω)|; P B]) ~[atTop]
      (fun B : ℕ ↦ (1 - 2 / π) * (v / S_inf ^ 2) * ((1 - sf⁻¹) / (B : ℝ))) := by
  have hγ_pos : 0 < γ := lt_trans (by norm_num) hγ
  have hsf_pos : 0 < sf := lt_trans zero_lt_one hsf
  have hB2 : ∀ B, MemLp (S_B B) 2 (P B) := fun B ↦ (hB4 B).mono_exponent (by norm_num)
  have hR2 : ∀ B, MemLp (S_R B) 2 (P B) := fun B ↦ (hR4 B).mono_exponent (by norm_num)
  have hB_lim : Tendsto (fun B ↦ (P B)[S_B B]) atTop (nhds S_inf) :=
    tendsto_of_powerLawNat hγ_pos hμB
  have hR_lim : Tendsto (fun B ↦ (P B)[S_R B]) atTop (nhds S_inf) :=
    tendsto_of_powerLawNat hγ_pos hμR
  let G : (B : ℕ) → Ω B → ℝ := fun B ω ↦ relDiff (S_B B ω) (S_R B ω)
  have hG2 : ∀ B, MemLp (G B) 2 (P B) := fun B ↦
    memLp_relDiff_of_lb (P B) hδ (hLB B) (hB2 B) (hR2 B)
  have hvarG_equiv : (fun B : ℕ ↦ Var[G B; P B]) ~[atTop]
      (fun B : ℕ ↦ (v / S_inf ^ 2) * ((1 - sf⁻¹) / (B : ℝ))) :=
    variance_relDiff_isEquivalent P S_B S_R R hS hv hsf hδ hLB hB4 hR4
      hB_lim hR_lim hR hScale hm4B hm4R
  have hratio_lim : Tendsto (fun B : ℕ ↦ (P B)[G B] / √Var[G B; P B]) atTop (nhds 0) :=
    (tendsto_meanToStdRatio_relDiff_zero P S_B S_R R hS hγ hv hsf hδ hLB hB4 hR4
      hμB hμR hR hScale hm4B hm4R).2
  set C := (v / S_inf ^ 2) * (1 - sf⁻¹)
  have h_one_sub : 0 < 1 - sf⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hsf)
  have hC_pos : 0 < C := by positivity
  have hvarG_C : (fun B : ℕ ↦ Var[G B; P B]) ~[atTop] (fun B : ℕ ↦ C / (B : ℝ)) := by
    refine hvarG_equiv.congr_right ?_
    filter_upwards with B
    simp only [C]
    ring
  have hZ_equiv := variance_abs_gaussian_of_var_equiv
    (fun B ↦ (P B)[G B]) (fun B ↦ Var[G B; P B]) hC_pos
    (fun B ↦ variance_nonneg _ _) hvarG_C hratio_lim
  obtain ⟨hVarB, hVarR⟩ := isBigO_var_of_scalingNat hsf_pos hR hScale
  have hMean_O := isBigO_integral_relDiff_of_powerLaw P S_B S_R hS hγ_pos hδ hLB hB4 hR4
    hμB hμR hVarB hVarR hm4B
  have hVarG_O : (fun B : ℕ ↦ Var[G B; P B]) =O[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
    refine hvarG_C.isBigO.trans ?_
    have heq : (fun B : ℕ ↦ C / (B : ℝ)) = fun B : ℕ ↦ C * (B : ℝ)⁻¹ := by
      ext B
      rw [div_eq_mul_inv]
    rw [heq]
    exact isBigO_const_mul_self C (fun B : ℕ ↦ (B : ℝ)⁻¹) atTop
  have hSum_O := isBigO_abs_integral_add_gaussian P G hγ hG2 hMean_O hVarG_O
  have hDiff_o : (fun B : ℕ ↦
      Var[fun ω ↦ |G B ω|; P B] -
        Var[fun x : ℝ ↦ |x|; gaussianReal ((P B)[G B]) (Var[G B; P B].toNNReal)]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
    have hsplit : (fun B : ℕ ↦
        Var[fun ω ↦ |G B ω|; P B] -
          Var[fun x : ℝ ↦ |x|; gaussianReal ((P B)[G B]) (Var[G B; P B].toNNReal)]) =
        fun B : ℕ ↦
          -((P B)[fun ω ↦ |G B ω|] -
              ∫ x : ℝ, |x| ∂gaussianReal ((P B)[G B]) (Var[G B; P B].toNNReal)) *
            ((P B)[fun ω ↦ |G B ω|] +
              ∫ x : ℝ, |x| ∂gaussianReal ((P B)[G B]) (Var[G B; P B].toNNReal)) := by
      ext B
      have h1 := variance_abs_eq_variance_add_sq_sub_sq (P B) (hG2 B)
      have h2 := variance_abs_eq_variance_add_sq_sub_sq
        (gaussianReal ((P B)[G B]) (Var[G B; P B].toNNReal))
        (memLp_id_gaussianReal 2)
      have hid_int : (∫ x : ℝ, id x
          ∂gaussianReal ((P B)[G B]) (Var[G B; P B].toNNReal)) = (P B)[G B] :=
        integral_id_gaussianReal
      have hid_var : Var[id;
          gaussianReal ((P B)[G B]) (Var[G B; P B].toNNReal)] = Var[G B; P B] := by
        simpa only [Real.coe_toNNReal _ (variance_nonneg _ _)] using
          (variance_id_gaussianReal (μ := (P B)[G B]) (v := Var[G B; P B].toNNReal))
      rw [hid_int, hid_var] at h2
      change Var[fun ω ↦ |G B ω|; P B] = _ at h1
      change Var[fun x : ℝ ↦ |x|; gaussianReal ((P B)[G B]) (Var[G B; P B].toNNReal)] = _ at h2
      rw [h1, h2]
      simp only [id_eq]
      ring
    have hmul_o := hGauss.neg_left.mul_isBigO hSum_O
    refine hmul_o.congr' (EventuallyEq.of_eq hsplit.symm) ?_
    filter_upwards [eventually_ge_atTop 1] with B hB1
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
    rw [← Real.rpow_add hB_pos]
    norm_num [Real.rpow_neg_one]
  have h1m2pi_pos : 0 < 1 - 2 / π := by
    simpa only [foldedNormalVarFactor_zero] using foldedNormalVarFactor_zero_pos
  have hc_ne : (1 - 2 / π) * C ≠ 0 := by positivity
  have hTarget_O : (fun B : ℕ ↦ (B : ℝ)⁻¹) =O[atTop]
      (fun B : ℕ ↦ (1 - 2 / π) * C / (B : ℝ)) := by
    have heq : (fun B : ℕ ↦ (1 - 2 / π) * C / (B : ℝ)) =
        fun B : ℕ ↦ ((1 - 2 / π) * C) * (B : ℝ)⁻¹ := by
      ext B
      ring
    rw [heq]
    exact isBigO_self_const_mul hc_ne (fun B : ℕ ↦ (B : ℝ)⁻¹) atTop
  have hSub_Z : (fun B : ℕ ↦
      Var[fun ω ↦ |G B ω|; P B] -
        Var[fun x : ℝ ↦ |x|; gaussianReal ((P B)[G B]) (Var[G B; P B].toNNReal)]) =o[atTop]
      (fun B : ℕ ↦ Var[fun x : ℝ ↦ |x|; gaussianReal ((P B)[G B]) (Var[G B; P B].toNNReal)]) := by
    convert (hDiff_o.trans_isBigO hTarget_O).trans_isBigO hZ_equiv.isBigO_symm using 1
  refine (IsEquivalent.trans hSub_Z hZ_equiv).congr_right ?_
  filter_upwards with B
  simp only [C]
  ring

/-- Specialization of the absolute relative difference variance asymptotics to a continuous
power-law trajectory `HasPowerLawTail μ S_inf c γ` (`γ > 1/2`) sampled at `B` and `R(B)`. -/
theorem variance_abs_relDiff_isEquivalent_of_powerLaw
    {Ω : ℕ → Type*} [∀ B, MeasurableSpace (Ω B)] (P : (B : ℕ) → Measure (Ω B))
    [∀ B, IsProbabilityMeasure (P B)] (S_B S_R : (B : ℕ) → Ω B → ℝ) (R : ℕ → ℕ)
    (μ : ℝ → ℝ) {S_inf c γ v sf δ : ℝ}
    (hTail : HasPowerLawTail μ S_inf c γ)
    (hS : S_inf ≠ 0) (hγ : 1 / 2 < γ) (hv : 0 < v) (hsf : 1 < sf) (hδ : 0 < δ)
    (hLB : ∀ B, ∀ᵐ ω ∂(P B), δ ≤ |S_B B ω|)
    (hB4 : ∀ B, MemLp (S_B B) 4 (P B)) (hR4 : ∀ B, MemLp (S_R B) 4 (P B))
    (hμB_eq : ∀ B : ℕ, (P B)[S_B B] = μ (B : ℝ))
    (hμR_eq : ∀ B : ℕ, (P B)[S_R B] = μ (R B : ℝ))
    (hR : Tendsto (fun B : ℕ ↦ (R B : ℝ) / (sf * (B : ℝ))) atTop (nhds 1))
    (hScale : HasFirstOrderVarScalingNat
      (fun B ↦ Var[S_B B; P B]) (fun B ↦ Var[S_R B; P B])
      (fun B ↦ cov[S_B B, S_R B; P B]) R v)
    (hm4B : (fun B ↦ (P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hm4R : (fun B ↦ (P B)[fun ω ↦ (S_R B ω - (P B)[S_R B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hGauss : (fun B : ℕ ↦
        (P B)[fun ω ↦ |relDiff (S_B B ω) (S_R B ω)|] -
          ∫ x : ℝ, |x| ∂gaussianReal ((P B)[fun ω ↦ relDiff (S_B B ω) (S_R B ω)])
            (Var[fun ω ↦ relDiff (S_B B ω) (S_R B ω); P B].toNNReal)) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ)))) :
    (fun B : ℕ ↦ Var[fun ω ↦ |relDiff (S_B B ω) (S_R B ω)|; P B]) ~[atTop]
      (fun B : ℕ ↦ (1 - 2 / π) * (v / S_inf ^ 2) * ((1 - sf⁻¹) / (B : ℝ))) := by
  have hγ_pos : 0 < γ := lt_trans (by norm_num) hγ
  have hsf_pos : 0 < sf := lt_trans zero_lt_one hsf
  have hμB : (fun B : ℕ ↦ (P B)[S_B B] - (S_inf + c * (B : ℝ) ^ (-γ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ)) := by
    simp_rw [hμB_eq]
    exact ((hasPowerLawTail_def μ S_inf c γ).mp hTail).comp_tendsto tendsto_natCast_atTop_atTop
  have hμR : (fun B : ℕ ↦ (P B)[S_R B] - (S_inf + c * sf ^ (-γ) * (B : ℝ) ^ (-γ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ)) := by
    simp_rw [hμR_eq]
    exact hasPowerLawTailNat_comp hTail hsf_pos hR
  exact variance_abs_relDiff_isEquivalent P S_B S_R R hS hγ hv hsf hδ hLB hB4 hR4
    hμB hμR hR hScale hm4B hm4R hGauss

end Papers.arxiv_2606_03549

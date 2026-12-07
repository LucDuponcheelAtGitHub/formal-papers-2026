module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyoti, Ruchi, Lalit Kumar Vashisht, "Nagy
   and Pollard-Hilding-Type Stability of Hilbert-Schmidt Frames", arXiv:2609.22528v1,
   https://arxiv.org/abs/2609.22528v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22528.NagyExamples
public import Papers.arxiv_2609_22528.PollardHildingStability

/-!
# Concrete $\ell^2(\mathbb{N})$ Pollard–Hilding and Mixed-Power HS-Frame Examples

Formalizes all concrete $\ell^2(\mathbb{N})$ examples in Section 4 of
Jyoti, Ruchi, and Lalit Kumar Vashisht, *Nagy and Pollard-Hilding-Type Stability of
Hilbert-Schmidt Frames* (`arXiv:2609.22528v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- Pollard–Hilding frame-operator perturbation examples:
  `isHSFrameWithBounds_exPerturbed_pollardHilding_ge_one`,
  `isHSFrameWithBounds_exPerturbed_pollardHilding_lt_one`.
- Pollard–Hilding pre-frame perturbation under operator composition:
  `isHSFrameWithBounds_exBasis_comp_pollardHilding_ge_one`,
  `isHSFrameWithBounds_exBasis_comp_pollardHilding_lt_one`.
- Mixed-power frame-operator perturbation example:
  `isHSFrameWithBounds_exPerturbed_mixedPower`.

## Source correspondence

From `LalitKV.tex` (`arXiv:2609.22528v1`), Section 4:

- Example 4.3 (lines 501–525): `isHSFrameWithBounds_exPerturbed_pollardHilding_ge_one`,
  `isHSFrameWithBounds_exPerturbed_pollardHilding_lt_one`.
- Example 4.5 (lines 555–577): `isHSFrameWithBounds_exBasis_comp_pollardHilding_ge_one`,
  `isHSFrameWithBounds_exBasis_comp_pollardHilding_lt_one`.
- Example 4.8 (lines 627–645): `isHSFrameWithBounds_exPerturbed_mixedPower`.
-/

public section

open Filter Set Topology ContinuousLinearMap InnerProductSpace TauCeti
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2609_22528

/-! ### Pollard–Hilding frame-operator perturbation on $\ell^2(\mathbb{N})$ -/

section PollardHildingFrameExample

variable {𝕜 : Type*} [RCLike 𝕜]

/-- When `1 ≤ k` and `(2 ^ k) / (1 + 3 ^ k) < α < 1`, `exPerturbedHSFamily` is an HS-frame
with bounds `(1 - α^(1/k)) / (1 + α^(1/k))` and `(1 + α^(1/k)) / (1 - α^(1/k))` via
Pollard–Hilding frame-operator perturbation with `λ₁ = λ₂ = α`. -/
theorem isHSFrameWithBounds_exPerturbed_pollardHilding_ge_one
    {k alpha : ℝ} (hk : 1 ≤ k)
    (halpha1 : (2 : ℝ) ^ k / (1 + (3 : ℝ) ^ k) < alpha) (halpha2 : alpha < 1) :
    IsHSFrameWithBounds (exPerturbedHSFamily (𝕜 := 𝕜))
      ((1 - alpha ^ (1 / k)) / (1 + alpha ^ (1 / k)))
      ((1 + alpha ^ (1 / k)) / (1 - alpha ^ (1 / k))) := by
  have hden_pos : 0 < 1 + (3 : ℝ) ^ k := by positivity
  have halpha_pos : 0 < alpha := (div_pos (by positivity) hden_pos).trans halpha1
  have hmax : max alpha alpha < 1 := by rwa [max_self]
  have hpert : ∀ (J : Finset ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2),
      ‖∑ i ∈ J, ((exBasisHSFrame (𝕜 := 𝕜) i).adjoint (exBasisHSFrame (𝕜 := 𝕜) i x) -
        (exPerturbedHSFamily (𝕜 := 𝕜) i).adjoint (exPerturbedHSFamily (𝕜 := 𝕜) i x))‖ ^ k ≤
        alpha * ‖∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (exBasisHSFrame (𝕜 := 𝕜) i x)‖ ^ k +
          alpha *
            ‖∑ i ∈ J, (exPerturbedHSFamily (𝕜 := 𝕜) i).adjoint
              (exPerturbedHSFamily (𝕜 := 𝕜) i x)‖ ^ k := by
    intro J x
    rw [norm_sum_exBasis_sub_exPerturbed_rpow, norm_sum_exBasisHSFrame_self,
      norm_sum_exPerturbedHSFamily_rpow]
    set s : ℝ := Real.sqrt (∑ i ∈ J, ‖x i‖ ^ 2)
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hcoeff : (2 : ℝ) ^ k ≤ alpha + alpha * (3 : ℝ) ^ k := by
      have hmul : (2 : ℝ) ^ k < alpha * (1 + (3 : ℝ) ^ k) := (div_lt_iff₀ hden_pos).mp halpha1
      linarith
    have hsk : 0 ≤ s ^ k := Real.rpow_nonneg hs k
    nlinarith
  have hres :=
    isHSFrameWithBounds_exBasisHSFrame (𝕜 := 𝕜).of_pollardHilding_frame_perturbation_of_one_le
      hk halpha_pos.le halpha_pos.le hmax hpert
  simpa only [one_mul] using hres

/-- When `0 < k < 1` and `2 / (1 + 3 ^ k) < β < 1`, `exPerturbedHSFamily` is an HS-frame with
bounds `(1 - β^(1/k)) / (1 + β^(1/k))` and `(1 + β^(1/k)) / (1 - β^(1/k))` via Pollard–Hilding
frame-operator perturbation with `λ₁ = λ₂ = β * 2 ^ (k - 1)`. -/
theorem isHSFrameWithBounds_exPerturbed_pollardHilding_lt_one
    {k beta : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hbeta1 : (2 : ℝ) / (1 + (3 : ℝ) ^ k) < beta) (hbeta2 : beta < 1) :
    IsHSFrameWithBounds (exPerturbedHSFamily (𝕜 := 𝕜))
      ((1 - beta ^ (1 / k)) / (1 + beta ^ (1 / k)))
      ((1 + beta ^ (1 / k)) / (1 - beta ^ (1 / k))) := by
  have hden_pos : 0 < 1 + (3 : ℝ) ^ k := by positivity
  have hbeta_pos : 0 < beta := (div_pos two_pos hden_pos).trans hbeta1
  have hpow2_pos : 0 < (2 : ℝ) ^ (k - 1) := Real.rpow_pos_of_pos two_pos _
  set lam : ℝ := beta * (2 : ℝ) ^ (k - 1)
  have hlam_pos : 0 < lam := mul_pos hbeta_pos hpow2_pos
  have hmax : max lam lam < (2 : ℝ) ^ (k - 1) := by
    rw [max_self]
    exact mul_lt_of_lt_one_left hpow2_pos hbeta2
  have hpert : ∀ (J : Finset ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2),
      ‖∑ i ∈ J, ((exBasisHSFrame (𝕜 := 𝕜) i).adjoint (exBasisHSFrame (𝕜 := 𝕜) i x) -
        (exPerturbedHSFamily (𝕜 := 𝕜) i).adjoint (exPerturbedHSFamily (𝕜 := 𝕜) i x))‖ ^ k ≤
        lam * ‖∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (exBasisHSFrame (𝕜 := 𝕜) i x)‖ ^ k +
          lam *
            ‖∑ i ∈ J, (exPerturbedHSFamily (𝕜 := 𝕜) i).adjoint
              (exPerturbedHSFamily (𝕜 := 𝕜) i x)‖ ^ k := by
    intro J x
    rw [norm_sum_exBasis_sub_exPerturbed_rpow, norm_sum_exBasisHSFrame_self,
      norm_sum_exPerturbedHSFamily_rpow]
    set s : ℝ := Real.sqrt (∑ i ∈ J, ‖x i‖ ^ 2)
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have h2lt : (2 : ℝ) < beta * (1 + (3 : ℝ) ^ k) := (div_lt_iff₀ hden_pos).mp hbeta1
    have h2k : (2 : ℝ) ^ k = (2 : ℝ) * (2 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = 1 + (k - 1) by ring]
      rw [Real.rpow_add two_pos, Real.rpow_one]
    have hcoeff : (2 : ℝ) ^ k ≤ lam + lam * (3 : ℝ) ^ k := by
      have hmul : (2 : ℝ) * (2 : ℝ) ^ (k - 1) ≤
          (beta * (1 + (3 : ℝ) ^ k)) * (2 : ℝ) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right h2lt.le hpow2_pos.le
      calc (2 : ℝ) ^ k = (2 : ℝ) * (2 : ℝ) ^ (k - 1) := h2k
        _ ≤ (beta * (1 + (3 : ℝ) ^ k)) * (2 : ℝ) ^ (k - 1) := hmul
        _ = lam + lam * (3 : ℝ) ^ k := by simp only [lam]; ring
    have hsk : 0 ≤ s ^ k := Real.rpow_nonneg hs k
    nlinarith
  have hres :=
    isHSFrameWithBounds_exBasisHSFrame (𝕜 := 𝕜).of_pollardHilding_frame_perturbation_of_le_one
      hk0 hk1.le hlam_pos.le hlam_pos.le hmax hpert
  have hsimp : (2 : ℝ) ^ (1 / k - 1) * lam ^ (1 / k) = beta ^ (1 / k) := by
    have hexp : (1 / k - 1) + (k - 1) * (1 / k) = 0 := by
      have hk_ne : k ≠ 0 := hk0.ne'
      field_simp
      ring
    calc (2 : ℝ) ^ (1 / k - 1) * lam ^ (1 / k)
        = (2 : ℝ) ^ (1 / k - 1) * (beta ^ (1 / k) * ((2 : ℝ) ^ (k - 1)) ^ (1 / k)) := by
          rw [show lam = beta * (2 : ℝ) ^ (k - 1) from rfl,
            Real.mul_rpow hbeta_pos.le hpow2_pos.le]
      _ = beta ^ (1 / k) * ((2 : ℝ) ^ (1 / k - 1) * (2 : ℝ) ^ ((k - 1) * (1 / k))) := by
          rw [← Real.rpow_mul two_pos.le]; ring
      _ = beta ^ (1 / k) * (2 : ℝ) ^ ((1 / k - 1) + (k - 1) * (1 / k)) := by
          rw [← Real.rpow_add two_pos]
      _ = beta ^ (1 / k) := by rw [hexp, Real.rpow_zero, mul_one]
  simpa only [hsimp, one_mul] using hres

end PollardHildingFrameExample

/-! ### Pollard–Hilding pre-frame perturbation under operator composition -/

section PollardHildingPreFrameExample

private theorem exBasis_comp_pollardHilding_perturbation {𝕜 : Type*} [RCLike 𝕜]
    (Φ : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) (hΦ : ‖1 - Φ‖ ≤ 1 / 4)
    {k : ℝ} (hk : 0 < k) (J : Finset ℕ)
    (C : ℕ → TauCeti.HilbertSchmidtOp 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) (lp (fun _ : ℕ ↦ 𝕜) 2)) :
    ‖∑ i ∈ J, ((exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i) -
      ((exBasisHSFrame (𝕜 := 𝕜) i).comp Φ).adjoint (C i))‖ ^ k ≤
      (1 / 2 : ℝ) * ‖∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i)‖ ^ k +
        (1 / 2 : ℝ) * ‖∑ i ∈ J, ((exBasisHSFrame (𝕜 := 𝕜) i).comp Φ).adjoint (C i)‖ ^ k := by
  have hnorm_adj : ‖1 - Φ.adjoint‖ = ‖1 - Φ‖ := by
    have hadj : 1 - Φ.adjoint = (1 - Φ).adjoint := by
      rw [map_sub, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
    rw [hadj, LinearIsometryEquiv.norm_map]
  set u : ℝ := ‖∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i)‖
  set v : ℝ := ‖∑ i ∈ J, ((exBasisHSFrame (𝕜 := 𝕜) i).comp Φ).adjoint (C i)‖
  set d : ℝ := ‖∑ i ∈ J, ((exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i) -
    ((exBasisHSFrame (𝕜 := 𝕜) i).comp Φ).adjoint (C i))‖
  have hu : 0 ≤ u := norm_nonneg _
  have hv : 0 ≤ v := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have hfactor :
      ∑ i ∈ J, ((exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i) -
        ((exBasisHSFrame (𝕜 := 𝕜) i).comp Φ).adjoint (C i)) =
      (1 - Φ.adjoint) (∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
      sub_apply, one_apply_eq_self]
  have hd_le : d ≤ (1 / 4 : ℝ) * u := by
    calc d = ‖(1 - Φ.adjoint) (∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i))‖ := by
          simp only [d, hfactor]
      _ ≤ ‖1 - Φ.adjoint‖ * u := (1 - Φ.adjoint).le_opNorm _
      _ = ‖1 - Φ‖ * u := by rw [hnorm_adj]
      _ ≤ (1 / 4 : ℝ) * u := mul_le_mul_of_nonneg_right hΦ hu
  have htri : u ≤ d + v := by
    have heq : ∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i) =
        (∑ i ∈ J, ((exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i) -
          ((exBasisHSFrame (𝕜 := 𝕜) i).comp Φ).adjoint (C i))) +
        (∑ i ∈ J, ((exBasisHSFrame (𝕜 := 𝕜) i).comp Φ).adjoint (C i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      abel
    calc u = ‖(∑ i ∈ J, ((exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i) -
            ((exBasisHSFrame (𝕜 := 𝕜) i).comp Φ).adjoint (C i))) +
          (∑ i ∈ J, ((exBasisHSFrame (𝕜 := 𝕜) i).comp Φ).adjoint (C i))‖ := by
          simp only [u, heq]
      _ ≤ d + v := norm_add_le _ _
  have hv_ge : (3 / 4 : ℝ) * u ≤ v := by linarith
  have hdk : d ^ k ≤ (1 / 4 : ℝ) ^ k * u ^ k := by
    calc d ^ k ≤ ((1 / 4 : ℝ) * u) ^ k := Real.rpow_le_rpow hd hd_le hk.le
      _ = (1 / 4 : ℝ) ^ k * u ^ k := Real.mul_rpow (by norm_num) hu
  have hvk : (3 / 4 : ℝ) ^ k * u ^ k ≤ v ^ k := by
    calc (3 / 4 : ℝ) ^ k * u ^ k = ((3 / 4 : ℝ) * u) ^ k :=
          (Real.mul_rpow (by norm_num) hu).symm
      _ ≤ v ^ k := Real.rpow_le_rpow (by positivity) hv_ge hk.le
  have hpow14_le_one : (1 / 4 : ℝ) ^ k ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) hk.le
  have hpow14_le_34 : (1 / 4 : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ k :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) hk.le
  have huk : 0 ≤ u ^ k := Real.rpow_nonneg hu k
  have h1 : (1 / 4 : ℝ) ^ k * u ^ k ≤ u ^ k := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow14_le_one huk
  have h2 : (1 / 4 : ℝ) ^ k * u ^ k ≤ v ^ k :=
    (mul_le_mul_of_nonneg_right hpow14_le_34 huk).trans hvk
  calc d ^ k ≤ (1 / 4 : ℝ) ^ k * u ^ k := hdk
    _ = (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ k * u ^ k) + (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ k * u ^ k) := by
        ring
    _ ≤ (1 / 2 : ℝ) * u ^ k + (1 / 2 : ℝ) * v ^ k :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
          (mul_le_mul_of_nonneg_left h2 (by norm_num))

variable {𝕜 : Type*} [RCLike 𝕜]

/-- For `1 ≤ k`, if `Φ : ℓ²(ℕ) →L[𝕜] ℓ²(ℕ)` satisfies `‖1 - Φ‖ ≤ 1 / 4`, then
`i ↦ (exBasisHSFrame i).comp Φ` is an HS-frame with bounds
`((1 - 2 ^ (-(1 / k))) / (1 + 2 ^ (-(1 / k)))) ^ 2` and
`((1 + 2 ^ (-(1 / k))) / (1 - 2 ^ (-(1 / k)))) ^ 2` via Pollard–Hilding pre-frame perturbation
with `λ₁ = λ₂ = 1 / 2`. -/
theorem isHSFrameWithBounds_exBasis_comp_pollardHilding_ge_one
    (Φ : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) (hΦ : ‖1 - Φ‖ ≤ 1 / 4)
    {k : ℝ} (hk : 1 ≤ k) :
    IsHSFrameWithBounds (fun i ↦ (exBasisHSFrame (𝕜 := 𝕜) i).comp Φ)
      (((1 - (2 : ℝ) ^ (-(1 / k))) / (1 + (2 : ℝ) ^ (-(1 / k)))) ^ 2)
      (((1 + (2 : ℝ) ^ (-(1 / k))) / (1 - (2 : ℝ) ^ (-(1 / k)))) ^ 2) := by
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  have hmax : max (1 / 2 : ℝ) (1 / 2 : ℝ) < 1 := by norm_num
  have hres :=
    isHSFrameWithBounds_exBasisHSFrame (𝕜 := 𝕜).of_pollardHilding_preframe_perturbation_of_one_le
      hk (by norm_num) (by norm_num) hmax (exBasis_comp_pollardHilding_perturbation Φ hΦ hk_pos)
  have hhalf : (1 / 2 : ℝ) ^ (1 / k) = (2 : ℝ) ^ (-(1 / k)) := by
    rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, one_div]
  simpa only [hhalf, one_mul] using hres

/-- For `0 < k < 1`, if `Φ : ℓ²(ℕ) →L[𝕜] ℓ²(ℕ)` satisfies `‖1 - Φ‖ ≤ 1 / 4`, then
`i ↦ (exBasisHSFrame i).comp Φ` is an HS-frame with bounds `1 / 9` and `9` via Pollard–Hilding
pre-frame perturbation with `λ₁ = λ₂ = 1 / 2`. -/
theorem isHSFrameWithBounds_exBasis_comp_pollardHilding_lt_one
    (Φ : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) (hΦ : ‖1 - Φ‖ ≤ 1 / 4)
    {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    IsHSFrameWithBounds (fun i ↦ (exBasisHSFrame (𝕜 := 𝕜) i).comp Φ) (1 / 9) 9 := by
  have hpow2 : (1 / 2 : ℝ) < (2 : ℝ) ^ (k - 1) := by
    have hlt := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : (-1 : ℝ) < k - 1)
    rw [Real.rpow_neg_one] at hlt
    linarith
  have hmax : max (1 / 2 : ℝ) (1 / 2 : ℝ) < (2 : ℝ) ^ (k - 1) := by rwa [max_self]
  have hres :=
    isHSFrameWithBounds_exBasisHSFrame (𝕜 := 𝕜).of_pollardHilding_preframe_perturbation_of_le_one
      hk0 hk1.le (by norm_num) (by norm_num) hmax
      (exBasis_comp_pollardHilding_perturbation Φ hΦ hk0)
  have hprod : (2 : ℝ) ^ (1 / k - 1) * (1 / 2 : ℝ) ^ (1 / k) = 1 / 2 := by
    rw [one_div (2 : ℝ), Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le,
      ← Real.rpow_add two_pos]
    have hexp : (1 / k - 1) + -(1 / k) = -1 := by ring
    rw [hexp, Real.rpow_neg_one]
  rw [hprod] at hres
  convert hres using 2 <;> norm_num

end PollardHildingPreFrameExample

/-! ### Mixed-power frame-operator perturbation on $\ell^2(\mathbb{N})$ -/

section MixedPowerExample

variable {𝕜 : Type*} [RCLike 𝕜]

/-- `exPerturbedHSFamily` satisfies the mixed-power frame-operator perturbation criterion with
`α = 1 / 3`, `β = 2 / 3`, `λ₁ = 4 / 5`, and `λ₂ = 1 / 3`, yielding an HS-frame with bounds
`23 / 74` and `67 / 16`. -/
theorem isHSFrameWithBounds_exPerturbed_mixedPower :
    IsHSFrameWithBounds (exPerturbedHSFamily (𝕜 := 𝕜)) (23 / 74) (67 / 16) := by
  have h3_13 : (14 / 10 : ℝ) ≤ (3 : ℝ) ^ ((1 / 3 : ℝ)) := by
    have h1 : ((14 / 10 : ℝ) ^ (3 : ℝ)) ^ ((1 / 3 : ℝ)) ≤ (3 : ℝ) ^ ((1 / 3 : ℝ)) :=
      Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
    rw [← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1
    linarith
  have h3_23 : (196 / 100 : ℝ) ≤ (3 : ℝ) ^ ((2 / 3 : ℝ)) := by
    have hsq : ((14 / 10 : ℝ)) ^ (2 : ℝ) ≤ ((3 : ℝ) ^ ((1 / 3 : ℝ))) ^ (2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) h3_13 (by norm_num)
    rw [← Real.rpow_mul (by norm_num)] at hsq
    norm_num at hsq
    linarith
  have hnum : (2 : ℝ) ≤ (4 / 5 : ℝ) * (3 : ℝ) ^ ((2 / 3 : ℝ)) +
      (1 / 3 : ℝ) * (3 : ℝ) ^ ((1 / 3 : ℝ)) := by
    linarith
  have hpert : ∀ (J : Finset ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2),
      ‖∑ i ∈ J, ((exBasisHSFrame (𝕜 := 𝕜) i).adjoint (exBasisHSFrame (𝕜 := 𝕜) i x) -
        (exPerturbedHSFamily (𝕜 := 𝕜) i).adjoint (exPerturbedHSFamily (𝕜 := 𝕜) i x))‖ ≤
        (4 / 5 : ℝ) *
          ‖∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (exBasisHSFrame (𝕜 := 𝕜) i x)‖ ^
            (1 / 3 : ℝ) *
          ‖∑ i ∈ J,
            (exPerturbedHSFamily (𝕜 := 𝕜) i).adjoint (exPerturbedHSFamily (𝕜 := 𝕜) i x)‖ ^
            (2 / 3 : ℝ) +
        (1 / 3 : ℝ) *
          ‖∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (exBasisHSFrame (𝕜 := 𝕜) i x)‖ ^
            (2 / 3 : ℝ) *
          ‖∑ i ∈ J,
            (exPerturbedHSFamily (𝕜 := 𝕜) i).adjoint (exPerturbedHSFamily (𝕜 := 𝕜) i x)‖ ^
            (1 / 3 : ℝ) := by
    intro J x
    rw [norm_sum_exBasis_sub_exPerturbed_self, norm_sum_exBasisHSFrame_self,
      norm_sum_exPerturbedHSFamily_rpow, norm_sum_exPerturbedHSFamily_rpow]
    set s : ℝ := Real.sqrt (∑ i ∈ J, ‖x i‖ ^ 2)
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hexp1 : s ^ (1 / 3 : ℝ) * s ^ (2 / 3 : ℝ) = s := by
      rw [← Real.rpow_add_of_nonneg hs (by norm_num) (by norm_num)]
      norm_num
    have hexp2 : s ^ (2 / 3 : ℝ) * s ^ (1 / 3 : ℝ) = s := by
      rw [mul_comm, hexp1]
    have hrhs :
        (4 / 5 : ℝ) * s ^ (1 / 3 : ℝ) * ((3 : ℝ) ^ (2 / 3 : ℝ) * s ^ (2 / 3 : ℝ)) +
          (1 / 3 : ℝ) * s ^ (2 / 3 : ℝ) * ((3 : ℝ) ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) =
        ((4 / 5 : ℝ) * (3 : ℝ) ^ (2 / 3 : ℝ) + (1 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ)) * s := by
      calc (4 / 5 : ℝ) * s ^ (1 / 3 : ℝ) * ((3 : ℝ) ^ (2 / 3 : ℝ) * s ^ (2 / 3 : ℝ)) +
            (1 / 3 : ℝ) * s ^ (2 / 3 : ℝ) * ((3 : ℝ) ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ))
        _ = (4 / 5 : ℝ) * (3 : ℝ) ^ (2 / 3 : ℝ) * (s ^ (1 / 3 : ℝ) * s ^ (2 / 3 : ℝ)) +
              (1 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) * (s ^ (2 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) := by ring
        _ = ((4 / 5 : ℝ) * (3 : ℝ) ^ (2 / 3 : ℝ) + (1 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ)) * s := by
              rw [hexp1, hexp2]; ring
    rw [hrhs]
    exact mul_le_mul_of_nonneg_right hnum hs
  have hres := isHSFrameWithBounds_exBasisHSFrame (𝕜 := 𝕜).of_mixedPower_frame_perturbation
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num) hpert
  convert hres using 2 <;> norm_num

end MixedPowerExample

end Papers.arxiv_2609_22528

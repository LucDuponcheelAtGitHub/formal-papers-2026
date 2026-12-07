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

public import Papers.arxiv_2609_22528.Preliminaries
public import PaperLib.Analysis.GeneralizedFrame.Perturbation

/-!
# Pollard–Hilding-Type and Mixed-Power Stability of Hilbert–Schmidt Frames

Formalizes Section 4 of Jyoti, Ruchi, and Lalit Kumar Vashisht,
*Nagy and Pollard-Hilding-Type Stability of Hilbert-Schmidt Frames* (`arXiv:2609.22528v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Pollard–Hilding nonlinear $k$-power perturbation of HS-frame operators (Theorem 4.1,
  Eq. (4.1)):
  `IsHSFrameWithBounds.of_pollardHilding_frame_perturbation`,
  `hsFrame_of_pollardHilding_frame_perturbation`,
  `IsHSFrameWithBounds.of_pollardHilding_frame_perturbation_of_one_le`,
  `IsHSFrameWithBounds.of_pollardHilding_frame_perturbation_of_le_one`.
- Pollard–Hilding nonlinear $k$-power perturbation of HS-pre-frame operators (Theorem 4.4,
  Eq. (4.2)):
  `IsHSFrameWithBounds.of_pollardHilding_preframe_perturbation`,
  `hsFrame_of_pollardHilding_preframe_perturbation`,
  `IsHSFrameWithBounds.of_pollardHilding_preframe_perturbation_of_one_le`,
  `IsHSFrameWithBounds.of_pollardHilding_preframe_perturbation_of_le_one`.
- Mixed-power perturbation of HS-frame operators (Theorem 4.6, Eq. (4.3)):
  `IsHSFrameWithBounds.of_mixedPower_frame_perturbation`,
  `hsFrame_of_mixedPower_frame_perturbation`.
- Mixed-power perturbation of HS-pre-frame operators (Theorem 4.7):
  `IsHSFrameWithBounds.of_mixedPower_preframe_perturbation`,
  `hsFrame_of_mixedPower_preframe_perturbation`.

## Source correspondence

From `LalitKV.tex` (`arXiv:2609.22528v1`), Section 4:

- Theorem 4.1 (Eq. (4.1), lines 463–493):
  `IsHSFrameWithBounds.of_pollardHilding_frame_perturbation` and
  `hsFrame_of_pollardHilding_frame_perturbation`.
- Theorem 4.4 (Eq. (4.2), lines 529–552):
  `IsHSFrameWithBounds.of_pollardHilding_preframe_perturbation` and
  `hsFrame_of_pollardHilding_preframe_perturbation`.
- Theorem 4.6 (Eq. (4.3), lines 581–611):
  `IsHSFrameWithBounds.of_mixedPower_frame_perturbation` and
  `hsFrame_of_mixedPower_frame_perturbation`.
- Theorem 4.7 (lines 613–623, proof omitted in source and supplied in full):
  `IsHSFrameWithBounds.of_mixedPower_preframe_perturbation` and
  `hsFrame_of_mixedPower_preframe_perturbation`.
-/

public section

open Filter Set Topology ContinuousLinearMap InnerProductSpace TauCeti
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2609_22528

/-! ### Private scalar reduction inequalities -/

private theorem le_hilding_linear_of_rpow_le {d a b k lam1 lam2 : ℝ}
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : 0 < k) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hpow : d ^ k ≤ lam1 * a ^ k + lam2 * b ^ k) :
    d ≤ ((Real.hildingPowerConst k) ^ (1 / k) * lam1 ^ (1 / k)) * a +
      ((Real.hildingPowerConst k) ^ (1 / k) * lam2 ^ (1 / k)) * b := by
  have hk_ne : k ≠ 0 := hk.ne'
  have hinv_nonneg : 0 ≤ 1 / k := (one_div_pos.mpr hk).le
  have hlam1_rpow : 0 ≤ lam1 ^ (1 / k) := Real.rpow_nonneg hlam1 _
  have hlam2_rpow : 0 ≤ lam2 ^ (1 / k) := Real.rpow_nonneg hlam2 _
  have hlam1_eq : lam1 * a ^ k = (lam1 ^ (1 / k) * a) ^ k := by
    rw [Real.mul_rpow hlam1_rpow ha, ← Real.rpow_mul hlam1, one_div_mul_cancel hk_ne,
      Real.rpow_one]
  have hlam2_eq : lam2 * b ^ k = (lam2 ^ (1 / k) * b) ^ k := by
    rw [Real.mul_rpow hlam2_rpow hb, ← Real.rpow_mul hlam2, one_div_mul_cancel hk_ne,
      Real.rpow_one]
  have h1 : d ^ k ≤
      Real.hildingPowerConst k * (lam1 ^ (1 / k) * a + lam2 ^ (1 / k) * b) ^ k := by
    calc d ^ k ≤ lam1 * a ^ k + lam2 * b ^ k := hpow
      _ = (lam1 ^ (1 / k) * a) ^ k + (lam2 ^ (1 / k) * b) ^ k := by rw [hlam1_eq, hlam2_eq]
      _ ≤ Real.hildingPowerConst k * (lam1 ^ (1 / k) * a + lam2 ^ (1 / k) * b) ^ k :=
          Real.rpow_add_rpow_le_hildingPowerConst
            (mul_nonneg hlam1_rpow ha) (mul_nonneg hlam2_rpow hb) hk.le
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hd k) h1 hinv_nonneg
  have hsum_nonneg : 0 ≤ lam1 ^ (1 / k) * a + lam2 ^ (1 / k) * b :=
    add_nonneg (mul_nonneg hlam1_rpow ha) (mul_nonneg hlam2_rpow hb)
  rw [← Real.rpow_mul hd, mul_one_div_cancel hk_ne, Real.rpow_one,
    Real.mul_rpow (Real.hildingPowerConst_nonneg k) (Real.rpow_nonneg hsum_nonneg k),
    ← Real.rpow_mul hsum_nonneg, mul_one_div_cancel hk_ne, Real.rpow_one] at h2
  calc d ≤ (Real.hildingPowerConst k) ^ (1 / k) *
        (lam1 ^ (1 / k) * a + lam2 ^ (1 / k) * b) := h2
    _ = ((Real.hildingPowerConst k) ^ (1 / k) * lam1 ^ (1 / k)) * a +
        ((Real.hildingPowerConst k) ^ (1 / k) * lam2 ^ (1 / k)) * b := by ring

private theorem le_mixedPower_linear {a b α β lam1 lam2 : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1)
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) :
    lam1 * a ^ α * b ^ β + lam2 * a ^ β * b ^ α ≤
      (α * lam1 + β * lam2) * a + (β * lam1 + α * lam2) * b := by
  have h1 : a ^ α * b ^ β ≤ α * a + β * b :=
    rpow_mul_rpow_le_weighted hα hβ hαβ ha hb
  have h2 : a ^ β * b ^ α ≤ β * a + α * b :=
    rpow_mul_rpow_le_weighted hβ hα (by linarith) ha hb
  have hm1 : lam1 * a ^ α * b ^ β ≤ lam1 * (α * a + β * b) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hlam1
  have hm2 : lam2 * a ^ β * b ^ α ≤ lam2 * (β * a + α * b) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hlam2
  linarith

private theorem hildingPowerConst_rpow_inv_of_le_one {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) :
    (Real.hildingPowerConst k) ^ (1 / k) = (2 : ℝ) ^ (1 / k - 1) := by
  rw [Real.hildingPowerConst_of_le_one hk1, ← Real.rpow_mul zero_le_two]
  congr 1
  have hk_ne : k ≠ 0 := hk.ne'
  field_simp

/-! ### Pollard–Hilding nonlinear $k$-power stability of HS-frames -/

section PollardHildingStability

variable {𝕜 H K ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  {G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K} {A B : ℝ}

/-- **Pollard–Hilding HS-frame perturbation stability with explicit bounds**: if `G` is an
`(A, B)`-HS-frame and `Hfam` satisfies the nonlinear $k$-power finite-sum perturbation bound
`‖∑ i ∈ J, ((G i).adjoint (G i x) - (Hfam i).adjoint (Hfam i x))‖ ^ k ≤`
`lam1 * ‖∑ i ∈ J, (G i).adjoint (G i x)‖ ^ k + lam2 * ‖∑ i ∈ J, (Hfam i).adjoint (Hfam i x)‖ ^ k`
with `0 < k`, `0 ≤ lam1, lam2`, and `max lam1 lam2 < min 1 (2 ^ (k - 1))`, then `Hfam` is an
HS-frame with lower bound
`A * ((1 - c ^ (1 / k) * lam1 ^ (1 / k)) / (1 + c ^ (1 / k) * lam2 ^ (1 / k)))` and upper bound
`B * ((1 + c ^ (1 / k) * lam1 ^ (1 / k)) / (1 - c ^ (1 / k) * lam2 ^ (1 / k)))`, where
`c = Real.hildingPowerConst k`. -/
theorem IsHSFrameWithBounds.of_pollardHilding_frame_perturbation
    (hG : IsHSFrameWithBounds G A B)
    {Hfam : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
    {k lam1 lam2 : ℝ} (hk : 0 < k) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hmax : max lam1 lam2 < min 1 ((2 : ℝ) ^ (k - 1)))
    (hpert : ∀ (J : Finset ι) (x : H),
      ‖∑ i ∈ J, ((G i).adjoint (G i x) - (Hfam i).adjoint (Hfam i x))‖ ^ k ≤
        lam1 * ‖∑ i ∈ J, (G i).adjoint (G i x)‖ ^ k +
          lam2 * ‖∑ i ∈ J, (Hfam i).adjoint (Hfam i x)‖ ^ k) :
    IsHSFrameWithBounds Hfam
      (A * ((1 - (Real.hildingPowerConst k) ^ (1 / k) * lam1 ^ (1 / k)) /
        (1 + (Real.hildingPowerConst k) ^ (1 / k) * lam2 ^ (1 / k))))
      (B * ((1 + (Real.hildingPowerConst k) ^ (1 / k) * lam1 ^ (1 / k)) /
        (1 - (Real.hildingPowerConst k) ^ (1 / k) * lam2 ^ (1 / k)))) := by
  have hα₀ : 0 ≤ (Real.hildingPowerConst k) ^ (1 / k) * lam1 ^ (1 / k) :=
    mul_nonneg (Real.rpow_nonneg (Real.hildingPowerConst_nonneg k) _) (Real.rpow_nonneg hlam1 _)
  have hβ₀ : 0 ≤ (Real.hildingPowerConst k) ^ (1 / k) * lam2 ^ (1 / k) :=
    mul_nonneg (Real.rpow_nonneg (Real.hildingPowerConst_nonneg k) _) (Real.rpow_nonneg hlam2 _)
  have hα₁ : (Real.hildingPowerConst k) ^ (1 / k) * lam1 ^ (1 / k) < 1 :=
    Real.rpow_inv_hildingPowerConst_mul_lt_one hk hlam1 ((le_max_left lam1 lam2).trans_lt hmax)
  have hβ₁ : (Real.hildingPowerConst k) ^ (1 / k) * lam2 ^ (1 / k) < 1 :=
    Real.rpow_inv_hildingPowerConst_mul_lt_one hk hlam2 ((le_max_right lam1 lam2).trans_lt hmax)
  exact hG.of_finset_frame_sub_le hα₀ hα₁ hβ₀ hβ₁ fun J x ↦
    le_hilding_linear_of_rpow_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      hk hlam1 hlam2 (hpert J x)

/-- Existential `IsHSFrame` version of Pollard–Hilding HS-frame perturbation stability. -/
theorem hsFrame_of_pollardHilding_frame_perturbation
    (hG : IsHSFrame G)
    {Hfam : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
    {k lam1 lam2 : ℝ} (hk : 0 < k) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hmax : max lam1 lam2 < min 1 ((2 : ℝ) ^ (k - 1)))
    (hpert : ∀ (J : Finset ι) (x : H),
      ‖∑ i ∈ J, ((G i).adjoint (G i x) - (Hfam i).adjoint (Hfam i x))‖ ^ k ≤
        lam1 * ‖∑ i ∈ J, (G i).adjoint (G i x)‖ ^ k +
          lam2 * ‖∑ i ∈ J, (Hfam i).adjoint (Hfam i x)‖ ^ k) :
    IsHSFrame Hfam :=
  let ⟨_, _, hAB⟩ := isHSFrame_iff.mp hG
  (hAB.of_pollardHilding_frame_perturbation hk hlam1 hlam2 hmax hpert).isHSFrame

/-- Specialization of `IsHSFrameWithBounds.of_pollardHilding_frame_perturbation` for `1 ≤ k`,
where `Real.hildingPowerConst k = 1`. -/
theorem IsHSFrameWithBounds.of_pollardHilding_frame_perturbation_of_one_le
    (hG : IsHSFrameWithBounds G A B)
    {Hfam : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
    {k lam1 lam2 : ℝ} (hk : 1 ≤ k) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hmax : max lam1 lam2 < 1)
    (hpert : ∀ (J : Finset ι) (x : H),
      ‖∑ i ∈ J, ((G i).adjoint (G i x) - (Hfam i).adjoint (Hfam i x))‖ ^ k ≤
        lam1 * ‖∑ i ∈ J, (G i).adjoint (G i x)‖ ^ k +
          lam2 * ‖∑ i ∈ J, (Hfam i).adjoint (Hfam i x)‖ ^ k) :
    IsHSFrameWithBounds Hfam
      (A * ((1 - lam1 ^ (1 / k)) / (1 + lam2 ^ (1 / k))))
      (B * ((1 + lam1 ^ (1 / k)) / (1 - lam2 ^ (1 / k)))) := by
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  have hmin : min 1 ((2 : ℝ) ^ (k - 1)) = 1 :=
    min_eq_left (Real.one_le_rpow one_le_two (sub_nonneg.mpr hk))
  have hres := hG.of_pollardHilding_frame_perturbation hk_pos hlam1 hlam2
    (hmin.symm ▸ hmax) hpert
  simpa only [Real.hildingPowerConst_of_one_le hk, Real.one_rpow, one_mul] using hres

/-- Specialization of `IsHSFrameWithBounds.of_pollardHilding_frame_perturbation` for `0 < k ≤ 1`,
where `Real.hildingPowerConst k = 2 ^ (1 - k)`. -/
theorem IsHSFrameWithBounds.of_pollardHilding_frame_perturbation_of_le_one
    (hG : IsHSFrameWithBounds G A B)
    {Hfam : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
    {k lam1 lam2 : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hmax : max lam1 lam2 < (2 : ℝ) ^ (k - 1))
    (hpert : ∀ (J : Finset ι) (x : H),
      ‖∑ i ∈ J, ((G i).adjoint (G i x) - (Hfam i).adjoint (Hfam i x))‖ ^ k ≤
        lam1 * ‖∑ i ∈ J, (G i).adjoint (G i x)‖ ^ k +
          lam2 * ‖∑ i ∈ J, (Hfam i).adjoint (Hfam i x)‖ ^ k) :
    IsHSFrameWithBounds Hfam
      (A * ((1 - (2 : ℝ) ^ (1 / k - 1) * lam1 ^ (1 / k)) /
        (1 + (2 : ℝ) ^ (1 / k - 1) * lam2 ^ (1 / k))))
      (B * ((1 + (2 : ℝ) ^ (1 / k - 1) * lam1 ^ (1 / k)) /
        (1 - (2 : ℝ) ^ (1 / k - 1) * lam2 ^ (1 / k)))) := by
  have hmin : min 1 ((2 : ℝ) ^ (k - 1)) = (2 : ℝ) ^ (k - 1) :=
    min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (sub_nonpos.mpr hk1))
  have hres := hG.of_pollardHilding_frame_perturbation hk hlam1 hlam2 (hmin.symm ▸ hmax) hpert
  simpa only [hildingPowerConst_rpow_inv_of_le_one hk hk1] using hres

/-- **Pollard–Hilding HS-pre-frame perturbation stability with explicit bounds**: if `G` is an
`(A, B)`-HS-frame and `Hfam` satisfies the nonlinear $k$-power finite-synthesis perturbation bound
`‖∑ i ∈ J, ((G i).adjoint (C i) - (Hfam i).adjoint (C i))‖ ^ k ≤`
`lam1 * ‖∑ i ∈ J, (G i).adjoint (C i)‖ ^ k + lam2 * ‖∑ i ∈ J, (Hfam i).adjoint (C i)‖ ^ k`
for every finite `J : Finset ι` and `C : ι → TauCeti.HilbertSchmidtOp 𝕜 K K` with `0 < k`,
`0 ≤ lam1, lam2`, and `max lam1 lam2 < min 1 (2 ^ (k - 1))`, then `Hfam` is an HS-frame with lower
bound `A * ((1 - c ^ (1 / k) * lam1 ^ (1 / k)) / (1 + c ^ (1 / k) * lam2 ^ (1 / k))) ^ 2` and
upper bound `B * ((1 + c ^ (1 / k) * lam1 ^ (1 / k)) / (1 - c ^ (1 / k) * lam2 ^ (1 / k))) ^ 2`,
where `c = Real.hildingPowerConst k`. -/
theorem IsHSFrameWithBounds.of_pollardHilding_preframe_perturbation
    (hG : IsHSFrameWithBounds G A B)
    {Hfam : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
    {k lam1 lam2 : ℝ} (hk : 0 < k) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hmax : max lam1 lam2 < min 1 ((2 : ℝ) ^ (k - 1)))
    (hpert : ∀ (J : Finset ι) (C : ι → TauCeti.HilbertSchmidtOp 𝕜 K K),
      ‖∑ i ∈ J, ((G i).adjoint (C i) - (Hfam i).adjoint (C i))‖ ^ k ≤
        lam1 * ‖∑ i ∈ J, (G i).adjoint (C i)‖ ^ k +
          lam2 * ‖∑ i ∈ J, (Hfam i).adjoint (C i)‖ ^ k) :
    IsHSFrameWithBounds Hfam
      (A * ((1 - (Real.hildingPowerConst k) ^ (1 / k) * lam1 ^ (1 / k)) /
        (1 + (Real.hildingPowerConst k) ^ (1 / k) * lam2 ^ (1 / k))) ^ 2)
      (B * ((1 + (Real.hildingPowerConst k) ^ (1 / k) * lam1 ^ (1 / k)) /
        (1 - (Real.hildingPowerConst k) ^ (1 / k) * lam2 ^ (1 / k))) ^ 2) := by
  have hα₀ : 0 ≤ (Real.hildingPowerConst k) ^ (1 / k) * lam1 ^ (1 / k) :=
    mul_nonneg (Real.rpow_nonneg (Real.hildingPowerConst_nonneg k) _) (Real.rpow_nonneg hlam1 _)
  have hβ₀ : 0 ≤ (Real.hildingPowerConst k) ^ (1 / k) * lam2 ^ (1 / k) :=
    mul_nonneg (Real.rpow_nonneg (Real.hildingPowerConst_nonneg k) _) (Real.rpow_nonneg hlam2 _)
  have hα₁ : (Real.hildingPowerConst k) ^ (1 / k) * lam1 ^ (1 / k) < 1 :=
    Real.rpow_inv_hildingPowerConst_mul_lt_one hk hlam1 ((le_max_left lam1 lam2).trans_lt hmax)
  have hβ₁ : (Real.hildingPowerConst k) ^ (1 / k) * lam2 ^ (1 / k) < 1 :=
    Real.rpow_inv_hildingPowerConst_mul_lt_one hk hlam2 ((le_max_right lam1 lam2).trans_lt hmax)
  exact hG.of_finset_synthesis_sub_le hα₀ hα₁ hβ₀ hβ₁ fun J C ↦
    le_hilding_linear_of_rpow_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      hk hlam1 hlam2 (hpert J C)

/-- Existential `IsHSFrame` version of Pollard–Hilding HS-pre-frame perturbation stability. -/
theorem hsFrame_of_pollardHilding_preframe_perturbation
    (hG : IsHSFrame G)
    {Hfam : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
    {k lam1 lam2 : ℝ} (hk : 0 < k) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hmax : max lam1 lam2 < min 1 ((2 : ℝ) ^ (k - 1)))
    (hpert : ∀ (J : Finset ι) (C : ι → TauCeti.HilbertSchmidtOp 𝕜 K K),
      ‖∑ i ∈ J, ((G i).adjoint (C i) - (Hfam i).adjoint (C i))‖ ^ k ≤
        lam1 * ‖∑ i ∈ J, (G i).adjoint (C i)‖ ^ k +
          lam2 * ‖∑ i ∈ J, (Hfam i).adjoint (C i)‖ ^ k) :
    IsHSFrame Hfam :=
  let ⟨_, _, hAB⟩ := isHSFrame_iff.mp hG
  (hAB.of_pollardHilding_preframe_perturbation hk hlam1 hlam2 hmax hpert).isHSFrame

/-- Specialization of `IsHSFrameWithBounds.of_pollardHilding_preframe_perturbation` for `1 ≤ k`,
where `Real.hildingPowerConst k = 1`. -/
theorem IsHSFrameWithBounds.of_pollardHilding_preframe_perturbation_of_one_le
    (hG : IsHSFrameWithBounds G A B)
    {Hfam : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
    {k lam1 lam2 : ℝ} (hk : 1 ≤ k) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hmax : max lam1 lam2 < 1)
    (hpert : ∀ (J : Finset ι) (C : ι → TauCeti.HilbertSchmidtOp 𝕜 K K),
      ‖∑ i ∈ J, ((G i).adjoint (C i) - (Hfam i).adjoint (C i))‖ ^ k ≤
        lam1 * ‖∑ i ∈ J, (G i).adjoint (C i)‖ ^ k +
          lam2 * ‖∑ i ∈ J, (Hfam i).adjoint (C i)‖ ^ k) :
    IsHSFrameWithBounds Hfam
      (A * ((1 - lam1 ^ (1 / k)) / (1 + lam2 ^ (1 / k))) ^ 2)
      (B * ((1 + lam1 ^ (1 / k)) / (1 - lam2 ^ (1 / k))) ^ 2) := by
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  have hmin : min 1 ((2 : ℝ) ^ (k - 1)) = 1 :=
    min_eq_left (Real.one_le_rpow one_le_two (sub_nonneg.mpr hk))
  have hres := hG.of_pollardHilding_preframe_perturbation hk_pos hlam1 hlam2
    (hmin.symm ▸ hmax) hpert
  simpa only [Real.hildingPowerConst_of_one_le hk, Real.one_rpow, one_mul] using hres

/-- Specialization of `IsHSFrameWithBounds.of_pollardHilding_preframe_perturbation` for
`0 < k ≤ 1`, where `Real.hildingPowerConst k = 2 ^ (1 - k)`. -/
theorem IsHSFrameWithBounds.of_pollardHilding_preframe_perturbation_of_le_one
    (hG : IsHSFrameWithBounds G A B)
    {Hfam : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
    {k lam1 lam2 : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hmax : max lam1 lam2 < (2 : ℝ) ^ (k - 1))
    (hpert : ∀ (J : Finset ι) (C : ι → TauCeti.HilbertSchmidtOp 𝕜 K K),
      ‖∑ i ∈ J, ((G i).adjoint (C i) - (Hfam i).adjoint (C i))‖ ^ k ≤
        lam1 * ‖∑ i ∈ J, (G i).adjoint (C i)‖ ^ k +
          lam2 * ‖∑ i ∈ J, (Hfam i).adjoint (C i)‖ ^ k) :
    IsHSFrameWithBounds Hfam
      (A * ((1 - (2 : ℝ) ^ (1 / k - 1) * lam1 ^ (1 / k)) /
        (1 + (2 : ℝ) ^ (1 / k - 1) * lam2 ^ (1 / k))) ^ 2)
      (B * ((1 + (2 : ℝ) ^ (1 / k - 1) * lam1 ^ (1 / k)) /
        (1 - (2 : ℝ) ^ (1 / k - 1) * lam2 ^ (1 / k))) ^ 2) := by
  have hmin : min 1 ((2 : ℝ) ^ (k - 1)) = (2 : ℝ) ^ (k - 1) :=
    min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (sub_nonpos.mpr hk1))
  have hres := hG.of_pollardHilding_preframe_perturbation hk hlam1 hlam2 (hmin.symm ▸ hmax) hpert
  simpa only [hildingPowerConst_rpow_inv_of_le_one hk hk1] using hres

end PollardHildingStability

/-! ### Mixed-power perturbation stability of HS-frames -/

section MixedPowerStability

variable {𝕜 H K ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  {G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K} {A B : ℝ}

/-- **Mixed-power HS-frame perturbation stability with explicit bounds**: if `G` is an
`(A, B)`-HS-frame and `Hfam` satisfies
`‖∑ i ∈ J, ((G i).adjoint (G i x) - (Hfam i).adjoint (Hfam i x))‖ ≤`
`lam1 * ‖∑ i ∈ J, (G i).adjoint (G i x)‖ ^ α * ‖∑ i ∈ J, (Hfam i).adjoint (Hfam i x)‖ ^ β +`
`lam2 * ‖∑ i ∈ J, (G i).adjoint (G i x)‖ ^ β * ‖∑ i ∈ J, (Hfam i).adjoint (Hfam i x)‖ ^ α`
for all finite `J : Finset ι` and `x : H`, where `0 < α, β`, `α + β = 1`, `0 ≤ lam1, lam2`, and
`max lam1 lam2 < 1`, then `Hfam` is an HS-frame with lower bound
`A * ((1 - (α * lam1 + β * lam2)) / (1 + (β * lam1 + α * lam2)))` and upper bound
`B * ((1 + (α * lam1 + β * lam2)) / (1 - (β * lam1 + α * lam2)))`. -/
theorem IsHSFrameWithBounds.of_mixedPower_frame_perturbation
    (hG : IsHSFrameWithBounds G A B)
    {Hfam : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
    {α β lam1 lam2 : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1)
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hmax : max lam1 lam2 < 1)
    (hpert : ∀ (J : Finset ι) (x : H),
      ‖∑ i ∈ J, ((G i).adjoint (G i x) - (Hfam i).adjoint (Hfam i x))‖ ≤
        lam1 * ‖∑ i ∈ J, (G i).adjoint (G i x)‖ ^ α *
          ‖∑ i ∈ J, (Hfam i).adjoint (Hfam i x)‖ ^ β +
        lam2 * ‖∑ i ∈ J, (G i).adjoint (G i x)‖ ^ β *
          ‖∑ i ∈ J, (Hfam i).adjoint (Hfam i x)‖ ^ α) :
    IsHSFrameWithBounds Hfam
      (A * ((1 - (α * lam1 + β * lam2)) / (1 + (β * lam1 + α * lam2))))
      (B * ((1 + (α * lam1 + β * lam2)) / (1 - (β * lam1 + α * lam2)))) := by
  have hc1_nonneg : 0 ≤ α * lam1 + β * lam2 := by positivity
  have hc2_nonneg : 0 ≤ β * lam1 + α * lam2 := by positivity
  have hc1_lt : α * lam1 + β * lam2 < 1 := by
    have hle : α * lam1 + β * lam2 ≤ max lam1 lam2 := by
      nlinarith [le_max_left lam1 lam2, le_max_right lam1 lam2]
    exact hle.trans_lt hmax
  have hc2_lt : β * lam1 + α * lam2 < 1 := by
    have hle : β * lam1 + α * lam2 ≤ max lam1 lam2 := by
      nlinarith [le_max_left lam1 lam2, le_max_right lam1 lam2]
    exact hle.trans_lt hmax
  exact hG.of_finset_frame_sub_le hc1_nonneg hc1_lt hc2_nonneg hc2_lt fun J x ↦
    (hpert J x).trans (le_mixedPower_linear (norm_nonneg _) (norm_nonneg _)
      hα hβ hαβ hlam1 hlam2)

/-- Existential `IsHSFrame` version of mixed-power HS-frame perturbation stability. -/
theorem hsFrame_of_mixedPower_frame_perturbation
    (hG : IsHSFrame G)
    {Hfam : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
    {α β lam1 lam2 : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1)
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hmax : max lam1 lam2 < 1)
    (hpert : ∀ (J : Finset ι) (x : H),
      ‖∑ i ∈ J, ((G i).adjoint (G i x) - (Hfam i).adjoint (Hfam i x))‖ ≤
        lam1 * ‖∑ i ∈ J, (G i).adjoint (G i x)‖ ^ α *
          ‖∑ i ∈ J, (Hfam i).adjoint (Hfam i x)‖ ^ β +
        lam2 * ‖∑ i ∈ J, (G i).adjoint (G i x)‖ ^ β *
          ‖∑ i ∈ J, (Hfam i).adjoint (Hfam i x)‖ ^ α) :
    IsHSFrame Hfam :=
  let ⟨_, _, hAB⟩ := isHSFrame_iff.mp hG
  (hAB.of_mixedPower_frame_perturbation hα hβ hαβ hlam1 hlam2 hmax hpert).isHSFrame

/-- **Mixed-power HS-pre-frame perturbation stability with explicit bounds**: if `G` is an
`(A, B)`-HS-frame and `Hfam` satisfies
`‖∑ i ∈ J, ((G i).adjoint (C i) - (Hfam i).adjoint (C i))‖ ≤`
`lam1 * ‖∑ i ∈ J, (G i).adjoint (C i)‖ ^ α * ‖∑ i ∈ J, (Hfam i).adjoint (C i)‖ ^ β +`
`lam2 * ‖∑ i ∈ J, (G i).adjoint (C i)‖ ^ β * ‖∑ i ∈ J, (Hfam i).adjoint (C i)‖ ^ α`
for all finite `J : Finset ι` and `C : ι → TauCeti.HilbertSchmidtOp 𝕜 K K`, where `0 < α, β`,
`α + β = 1`, `0 ≤ lam1, lam2`, and `max lam1 lam2 < 1`, then `Hfam` is an HS-frame with lower
bound `A * ((1 - (α * lam1 + β * lam2)) / (1 + (β * lam1 + α * lam2))) ^ 2` and upper bound
`B * ((1 + (α * lam1 + β * lam2)) / (1 - (β * lam1 + α * lam2))) ^ 2`. -/
theorem IsHSFrameWithBounds.of_mixedPower_preframe_perturbation
    (hG : IsHSFrameWithBounds G A B)
    {Hfam : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
    {α β lam1 lam2 : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1)
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hmax : max lam1 lam2 < 1)
    (hpert : ∀ (J : Finset ι) (C : ι → TauCeti.HilbertSchmidtOp 𝕜 K K),
      ‖∑ i ∈ J, ((G i).adjoint (C i) - (Hfam i).adjoint (C i))‖ ≤
        lam1 * ‖∑ i ∈ J, (G i).adjoint (C i)‖ ^ α *
          ‖∑ i ∈ J, (Hfam i).adjoint (C i)‖ ^ β +
        lam2 * ‖∑ i ∈ J, (G i).adjoint (C i)‖ ^ β *
          ‖∑ i ∈ J, (Hfam i).adjoint (C i)‖ ^ α) :
    IsHSFrameWithBounds Hfam
      (A * ((1 - (α * lam1 + β * lam2)) / (1 + (β * lam1 + α * lam2))) ^ 2)
      (B * ((1 + (α * lam1 + β * lam2)) / (1 - (β * lam1 + α * lam2))) ^ 2) := by
  have hc1_nonneg : 0 ≤ α * lam1 + β * lam2 := by positivity
  have hc2_nonneg : 0 ≤ β * lam1 + α * lam2 := by positivity
  have hc1_lt : α * lam1 + β * lam2 < 1 := by
    have hle : α * lam1 + β * lam2 ≤ max lam1 lam2 := by
      nlinarith [le_max_left lam1 lam2, le_max_right lam1 lam2]
    exact hle.trans_lt hmax
  have hc2_lt : β * lam1 + α * lam2 < 1 := by
    have hle : β * lam1 + α * lam2 ≤ max lam1 lam2 := by
      nlinarith [le_max_left lam1 lam2, le_max_right lam1 lam2]
    exact hle.trans_lt hmax
  exact hG.of_finset_synthesis_sub_le hc1_nonneg hc1_lt hc2_nonneg hc2_lt fun J C ↦
    (hpert J C).trans (le_mixedPower_linear (norm_nonneg _) (norm_nonneg _)
      hα hβ hαβ hlam1 hlam2)

/-- Existential `IsHSFrame` version of mixed-power HS-pre-frame perturbation stability. -/
theorem hsFrame_of_mixedPower_preframe_perturbation
    (hG : IsHSFrame G)
    {Hfam : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
    {α β lam1 lam2 : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1)
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hmax : max lam1 lam2 < 1)
    (hpert : ∀ (J : Finset ι) (C : ι → TauCeti.HilbertSchmidtOp 𝕜 K K),
      ‖∑ i ∈ J, ((G i).adjoint (C i) - (Hfam i).adjoint (C i))‖ ≤
        lam1 * ‖∑ i ∈ J, (G i).adjoint (C i)‖ ^ α *
          ‖∑ i ∈ J, (Hfam i).adjoint (C i)‖ ^ β +
        lam2 * ‖∑ i ∈ J, (G i).adjoint (C i)‖ ^ β *
          ‖∑ i ∈ J, (Hfam i).adjoint (C i)‖ ^ α) :
    IsHSFrame Hfam :=
  let ⟨_, _, hAB⟩ := isHSFrame_iff.mp hG
  (hAB.of_mixedPower_preframe_perturbation hα hβ hαβ hlam1 hlam2 hmax hpert).isHSFrame

end MixedPowerStability

end Papers.arxiv_2609_22528

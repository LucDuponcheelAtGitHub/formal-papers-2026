module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Tselishchev, "A new example of
   crystalline-type measure with unit masses and an application to tiling of the real line by
   translates of a function", arXiv:2608.09354v1, https://arxiv.org/abs/2608.09354. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Papers.arxiv_2608_09354.ContourAndResidues
public import Papers.arxiv_2608_09354.Defs
public import Papers.arxiv_2608_09354.Distribution
public import Papers.arxiv_2608_09354.PaleyWiener
public import Papers.arxiv_2608_09354.RemovableSingularities

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Residue Theorem on Rectangular Contours and Theorem 1.1

Residue evaluation on `[-M_n, M_n] × [-1, 1]`, dominated convergence of the truncated spectral
residue series, and the proof of Theorem 1.1 (`fourier_deltaLambda_eq_rhsDistribution` and
`dsupport_fourier_deltaLambda_eq_spectrumS`) for `arXiv:2608.09354v1`.

## Main declarations

* `Papers.«arxiv-2608.09354».fourier_deltaLambda_eq_rhsDistribution`: Theorem 1.1
  (`\label{thm:cryst}`),
  `𝓕 δ_Λ = -(1/(8π²P)) δ_0'' - (Q/(24P)) δ_0 + ∑_{k ≠ 0} (b_k δ_k + c_k δ_{k/√2} + d_k δ_{k/√3})`
  in `𝓢'(ℝ, ℂ)`.
* `Papers.«arxiv-2608.09354».dsupport_fourier_deltaLambda_eq_spectrumS`: support equality
  `\label{eq:Sdef}`, `supp(𝓕 δ_Λ) = S = ℤ ∪ (1/√2)ℤ ∪ (1/√3)ℤ`.

## Source correspondence

From `cryst_and_tiling_v5.tex` (`arXiv:2608.09354v1`):
* Section 1.1 (lines 220–237) and Section 2.2.2 (lines 453–496):
  `fourier_deltaLambda_eq_rhsDistribution` and `dsupport_fourier_deltaLambda_eq_spectrumS`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped FourierTransform Interval SchwartzMap Topology

namespace Papers.arxiv_2608_09354

/-! ### 1. Simple-Pole Residues of `F(z) / Φ(z)` at `k`, `k / √2`, `k / √3` -/

private lemma deriv_phiTrig_eq (z : ℂ) :
    deriv phiTrig z =
      (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z) *
        Complex.sin ((Real.pi : ℂ) * (omega2 : ℂ) * z) *
        Complex.sin ((Real.pi : ℂ) * (omega3 : ℂ) * z) +
      Complex.sin ((Real.pi : ℂ) * z) *
        ((Real.pi : ℂ) * (omega2 : ℂ) * Complex.cos ((Real.pi : ℂ) * (omega2 : ℂ) * z)) *
        Complex.sin ((Real.pi : ℂ) * (omega3 : ℂ) * z) +
      Complex.sin ((Real.pi : ℂ) * z) *
        Complex.sin ((Real.pi : ℂ) * (omega2 : ℂ) * z) *
        ((Real.pi : ℂ) * (omega3 : ℂ) * Complex.cos ((Real.pi : ℂ) * (omega3 : ℂ) * z)) := by
  have hs (c : ℂ) :
      HasDerivAt (fun w : ℂ ↦ Complex.sin (c * w)) (c * Complex.cos (c * z)) z :=
    ((Complex.hasDerivAt_sin (c * z)).comp z ((hasDerivAt_id z).const_mul c)).congr_deriv (by ring)
  have h1 := hs (Real.pi : ℂ)
  have h2 := hs ((Real.pi : ℂ) * (omega2 : ℂ))
  have h3 := hs ((Real.pi : ℂ) * (omega3 : ℂ))
  have h123 := ((h1.mul h2).mul h3).deriv
  have hphi_eq : deriv phiTrig z = deriv (fun w : ℂ ↦
      Complex.sin ((Real.pi : ℂ) * w) *
        Complex.sin ((Real.pi : ℂ) * (omega2 : ℂ) * w) *
        Complex.sin ((Real.pi : ℂ) * (omega3 : ℂ) * w)) z := by
    congr 1
    ext w
    simp [phiTrig_def, omega1_def]
  exact hphi_eq.trans (h123.trans (by dsimp only [Pi.mul_apply]; ring))

private lemma cos_int_mul_pi_complex (k : ℤ) :
    Complex.cos ((k : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ k := by
  have hreal : Real.cos ((k : ℝ) * Real.pi) = (-1 : ℝ) ^ k := Real.cos_int_mul_pi k
  calc Complex.cos ((k : ℂ) * (Real.pi : ℂ))
      = ((Real.cos ((k : ℝ) * Real.pi) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_cos]
    _ = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by rw [hreal]
    _ = (-1 : ℂ) ^ k := by rw [Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one]

private lemma neg_one_zpow_sq (k : ℤ) : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
  norm_num

private lemma simplePole_data_B (F : ℂ → ℂ) {k : ℤ} (hk : k ≠ 0) :
    phiTrig (k : ℝ) = 0 ∧ deriv phiTrig (k : ℝ) ≠ 0 ∧
      (-(4 / (Real.pi : ℂ)) * (coeffB k : ℂ) * F (k : ℝ)) =
        F (k : ℝ) / deriv phiTrig (k : ℝ) := by
  have hsin0 : Complex.sin ((Real.pi : ℂ) * ((k : ℝ) : ℂ)) = 0 := by
    rw [mul_comm, Complex.ofReal_intCast, Complex.sin_int_mul_pi]
  have hcos : Complex.cos ((Real.pi : ℂ) * ((k : ℝ) : ℂ)) = (-1 : ℂ) ^ k := by
    rw [mul_comm, Complex.ofReal_intCast, cos_int_mul_pi_complex]
  have hd : deriv phiTrig (k : ℝ) =
      (Real.pi : ℂ) * (-1 : ℂ) ^ k *
        ((Real.sin (Real.pi * (k : ℝ) * (omega2 / omega1)) : ℝ) : ℂ) *
        ((Real.sin (Real.pi * (k : ℝ) * (omega3 / omega1)) : ℝ) : ℂ) := by
    rw [deriv_phiTrig_eq, hsin0, hcos, omega1_def]
    push_cast
    simp only [div_one]
    ring
  have hb_ne := coeffB_ne_zero hk
  rw [coeffB_def] at hb_ne
  have hden_ne : (4 * omega1 * Real.sin (Real.pi * (k : ℝ) * (omega2 / omega1)) *
      Real.sin (Real.pi * (k : ℝ) * (omega3 / omega1))) ≠ 0 := (div_ne_zero_iff.mp hb_ne).2
  have hs2_ne : ((Real.sin (Real.pi * (k : ℝ) * (omega2 / omega1)) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr; intro h0; apply hden_ne; simp [h0]
  have hs3_ne : ((Real.sin (Real.pi * (k : ℝ) * (omega3 / omega1)) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr; intro h0; apply hden_ne; simp [h0]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm1 : (-1 : ℂ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
  refine ⟨(phiTrig_eq_zero_iff _).mpr
      ⟨(k : ℝ), mem_spectrumS_iff.mpr (Or.inl ⟨k, by rw [omega1_def, div_one]⟩), rfl⟩,
    ?_, ?_⟩
  · rw [hd]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hpi hm1) hs2_ne) hs3_ne
  · rw [coeffB_def, hd, omega1_def]
    push_cast
    field_simp [hpi, hm1, hs2_ne, hs3_ne]
    rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    linear_combination
      (F (k : ℂ) / (Complex.sin ((Real.pi : ℂ) * (k : ℂ) * (omega2 : ℂ)) *
        Complex.sin ((Real.pi : ℂ) * (k : ℂ) * (omega3 : ℂ)))) * neg_one_zpow_sq k

private lemma simplePole_data_C (F : ℂ → ℂ) {k : ℤ} (hk : k ≠ 0) :
    phiTrig (((k : ℝ) / omega2 : ℝ) : ℂ) = 0 ∧
      deriv phiTrig (((k : ℝ) / omega2 : ℝ) : ℂ) ≠ 0 ∧
      (-(4 / (Real.pi : ℂ)) * (coeffC k : ℂ) * F ((k : ℝ) / omega2)) =
        F ((k : ℝ) / omega2) / deriv phiTrig (((k : ℝ) / omega2 : ℝ) : ℂ) := by
  have hw2 : (omega2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr omega_pos.2.1.ne'
  have harg : (Real.pi : ℂ) * (omega2 : ℂ) * (((k : ℝ) / omega2 : ℝ) : ℂ) = (k : ℂ) * Real.pi := by
    push_cast
    field_simp [hw2]
  have hsin0 : Complex.sin ((Real.pi : ℂ) * (omega2 : ℂ) * (((k : ℝ) / omega2 : ℝ) : ℂ)) = 0 := by
    rw [harg, Complex.sin_int_mul_pi]
  have hcos : Complex.cos ((Real.pi : ℂ) * (omega2 : ℂ) * (((k : ℝ) / omega2 : ℝ) : ℂ)) =
      (-1 : ℂ) ^ k := by
    rw [harg, cos_int_mul_pi_complex]
  have hd : deriv phiTrig (((k : ℝ) / omega2 : ℝ) : ℂ) =
      (Real.pi : ℂ) * (omega2 : ℂ) * (-1 : ℂ) ^ k *
        ((Real.sin (Real.pi * (k : ℝ) * (omega1 / omega2)) : ℝ) : ℂ) *
        ((Real.sin (Real.pi * (k : ℝ) * (omega3 / omega2)) : ℝ) : ℂ) := by
    rw [deriv_phiTrig_eq, hsin0, hcos, omega1_def]
    push_cast
    ring_nf
  have hc_ne := coeffC_ne_zero hk
  rw [coeffC_def] at hc_ne
  have hden_ne : (4 * omega2 * Real.sin (Real.pi * (k : ℝ) * (omega1 / omega2)) *
      Real.sin (Real.pi * (k : ℝ) * (omega3 / omega2))) ≠ 0 := (div_ne_zero_iff.mp hc_ne).2
  have hs1_ne : ((Real.sin (Real.pi * (k : ℝ) * (omega1 / omega2)) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr; intro h0; apply hden_ne; simp [h0]
  have hs3_ne : ((Real.sin (Real.pi * (k : ℝ) * (omega3 / omega2)) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr; intro h0; apply hden_ne; simp [h0]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm1 : (-1 : ℂ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
  refine ⟨(phiTrig_eq_zero_iff _).mpr
      ⟨((k : ℝ) / omega2), mem_spectrumS_iff.mpr (Or.inr (Or.inl ⟨k, rfl⟩)), rfl⟩,
    ?_, ?_⟩
  · rw [hd]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hpi hw2) hm1) hs1_ne) hs3_ne
  · rw [coeffC_def, hd]
    push_cast
    field_simp [hpi, hw2, hm1, hs1_ne, hs3_ne]
    rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    linear_combination
      (F ((k : ℂ) / (omega2 : ℂ)) /
        (Complex.sin ((Real.pi : ℂ) * (k : ℂ) * (omega1 : ℂ) / (omega2 : ℂ)) *
          Complex.sin ((Real.pi : ℂ) * (k : ℂ) * (omega3 : ℂ) / (omega2 : ℂ)))) *
        neg_one_zpow_sq k

private lemma simplePole_data_D (F : ℂ → ℂ) {k : ℤ} (hk : k ≠ 0) :
    phiTrig (((k : ℝ) / omega3 : ℝ) : ℂ) = 0 ∧
      deriv phiTrig (((k : ℝ) / omega3 : ℝ) : ℂ) ≠ 0 ∧
      (-(4 / (Real.pi : ℂ)) * (coeffD k : ℂ) * F ((k : ℝ) / omega3)) =
        F ((k : ℝ) / omega3) / deriv phiTrig (((k : ℝ) / omega3 : ℝ) : ℂ) := by
  have hw3 : (omega3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr omega_pos.2.2.1.ne'
  have harg : (Real.pi : ℂ) * (omega3 : ℂ) * (((k : ℝ) / omega3 : ℝ) : ℂ) = (k : ℂ) * Real.pi := by
    push_cast
    field_simp [hw3]
  have hsin0 : Complex.sin ((Real.pi : ℂ) * (omega3 : ℂ) * (((k : ℝ) / omega3 : ℝ) : ℂ)) = 0 := by
    rw [harg, Complex.sin_int_mul_pi]
  have hcos : Complex.cos ((Real.pi : ℂ) * (omega3 : ℂ) * (((k : ℝ) / omega3 : ℝ) : ℂ)) =
      (-1 : ℂ) ^ k := by
    rw [harg, cos_int_mul_pi_complex]
  have hd : deriv phiTrig (((k : ℝ) / omega3 : ℝ) : ℂ) =
      (Real.pi : ℂ) * (omega3 : ℂ) * (-1 : ℂ) ^ k *
        ((Real.sin (Real.pi * (k : ℝ) * (omega1 / omega3)) : ℝ) : ℂ) *
        ((Real.sin (Real.pi * (k : ℝ) * (omega2 / omega3)) : ℝ) : ℂ) := by
    rw [deriv_phiTrig_eq, hsin0, hcos, omega1_def]
    push_cast
    ring_nf
  have hd_ne := coeffD_ne_zero hk
  rw [coeffD_def] at hd_ne
  have hden_ne : (4 * omega3 * Real.sin (Real.pi * (k : ℝ) * (omega1 / omega3)) *
      Real.sin (Real.pi * (k : ℝ) * (omega2 / omega3))) ≠ 0 := (div_ne_zero_iff.mp hd_ne).2
  have hs1_ne : ((Real.sin (Real.pi * (k : ℝ) * (omega1 / omega3)) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr; intro h0; apply hden_ne; simp [h0]
  have hs2_ne : ((Real.sin (Real.pi * (k : ℝ) * (omega2 / omega3)) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr; intro h0; apply hden_ne; simp [h0]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm1 : (-1 : ℂ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
  refine ⟨(phiTrig_eq_zero_iff _).mpr
      ⟨((k : ℝ) / omega3), mem_spectrumS_iff.mpr (Or.inr (Or.inr ⟨k, rfl⟩)), rfl⟩,
    ?_, ?_⟩
  · rw [hd]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hpi hw3) hm1) hs1_ne) hs2_ne
  · rw [coeffD_def, hd]
    push_cast
    field_simp [hpi, hw3, hm1, hs1_ne, hs2_ne]
    rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    linear_combination
      (F ((k : ℂ) / (omega3 : ℂ)) /
        (Complex.sin ((Real.pi : ℂ) * (k : ℂ) * (omega1 : ℂ) / (omega3 : ℂ)) *
          Complex.sin ((Real.pi : ℂ) * (k : ℂ) * (omega2 : ℂ) / (omega3 : ℂ)))) *
        neg_one_zpow_sq k

/-! ### 2. Residue Theorem on `[-M, M] × [-1, 1]` -/

private lemma residue_theorem_on_rect {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {M : ℝ} (hM : 0 < M)
    (hM_good : ∀ k : ℤ, |(k : ℝ)| ≠ M ∧ |(k : ℝ) / omega2| ≠ M ∧ |(k : ℝ) / omega3| ≠ M)
    (N : ℕ) (hN : M * omega3 + 4 < (N : ℝ)) :
    let K : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0
    rectBoundaryIntegral (fun z : ℂ ↦ F z / phiTrig z) M 1 =
      rectBoundaryIntegral (principalPartZero F) M 1 +
        ∑ k ∈ K, rectBoundaryIntegral (principalPartNonzero F k) M 1 := by
  classical
  intro K
  let poleB : ℤ → ℂ := fun k ↦ (k : ℝ)
  let poleC : ℤ → ℂ := fun k ↦ (((k : ℝ) / omega2 : ℝ) : ℂ)
  let poleD : ℤ → ℂ := fun k ↦ (((k : ℝ) / omega3 : ℝ) : ℂ)
  let P : Finset ℂ := {0} ∪ K.image poleB ∪ K.image poleC ∪ K.image poleD
  let U : Set ℂ := Metric.ball 0 (M + 2)
  let R : ℂ → ℂ := fun z ↦ F z / phiTrig z - principalPartZero F z -
    ∑ k ∈ K, principalPartNonzero F k z
  have hpp0_at {w : ℂ} (hw : w ≠ 0) : DifferentiableAt ℂ (principalPartZero F) w := by
    rw [show principalPartZero F = fun z : ℂ ↦
      (F 0 / ((Real.pi : ℂ) ^ 3 * (paramP : ℂ))) * z⁻¹ ^ 3 +
      (deriv F 0 / ((Real.pi : ℂ) ^ 3 * (paramP : ℂ))) * z⁻¹ ^ 2 +
      ((deriv (deriv F) 0 / (2 * (Real.pi : ℂ) ^ 3 * (paramP : ℂ))) +
        ((paramQ : ℂ) * F 0 / (6 * (Real.pi : ℂ) * (paramP : ℂ)))) * z⁻¹ from rfl]
    exact (((differentiableAt_id.inv hw).pow 3).const_mul _ |>.add
      (((differentiableAt_id.inv hw).pow 2).const_mul _)).add
      ((differentiableAt_id.inv hw).const_mul _)
  have hppk_at {w : ℂ} (k : ℤ) (hwb : w ≠ poleB k) (hwc : w ≠ poleC k) (hwd : w ≠ poleD k) :
      DifferentiableAt ℂ (principalPartNonzero F k) w := by
    have hterm (a b : ℂ) (hw : w ≠ b) :
        DifferentiableAt ℂ (fun z : ℂ ↦ a * (z - b)⁻¹) w :=
      ((differentiableAt_id.sub (differentiableAt_const b)).inv (sub_ne_zero.mpr hw)).const_mul a
    rw [show principalPartNonzero F k = fun z : ℂ ↦
      (-(4 / (Real.pi : ℂ)) * (coeffB k : ℂ) * F (k : ℝ)) * (z - poleB k)⁻¹ +
      (-(4 / (Real.pi : ℂ)) * (coeffC k : ℂ) * F ((k : ℝ) / omega2)) * (z - poleC k)⁻¹ +
      (-(4 / (Real.pi : ℂ)) * (coeffD k : ℂ) * F ((k : ℝ) / omega3)) * (z - poleD k)⁻¹ from rfl]
    exact ((hterm _ _ hwb).add (hterm _ _ hwc)).add (hterm _ _ hwd)
  have hU_zeros_in_P : ∀ z ∈ U, phiTrig z = 0 → z ∈ P := by
    intro z hzU hzphi
    have hz_ball : ‖z‖ < M + 2 := by simpa [U, Metric.mem_ball, dist_zero_right] using hzU
    have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have hω2_le_ω3 : omega2 ≤ omega3 := by
      rw [omega2_def, omega3_def]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hk_in_Icc {k : ℤ} {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ omega3)
        (hz_eq : z = (((k : ℝ) / r : ℝ) : ℂ)) : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      have hre_eq : z.re = (k : ℝ) / r := by rw [hz_eq]; simp
      have habs_k : |(k : ℝ)| < (N : ℝ) := by
        have h1 : |(k : ℝ)| / r < M + 2 := by
          rw [← abs_of_pos hr_pos, ← abs_div, ← hre_eq]
          exact lt_of_le_of_lt hre_le hz_ball
        have h2 : |(k : ℝ)| < (M + 2) * r := (div_lt_iff₀ hr_pos).mp h1
        have h3 : (M + 2) * r ≤ (M + 2) * omega3 := mul_le_mul_of_nonneg_left hr_le (by linarith)
        have h4 : (M + 2) * omega3 = M * omega3 + 2 * omega3 := by ring
        have h5 : omega3 ≤ 2 := by
          rw [omega3_def]
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
        linarith
      obtain ⟨hlo, hhi⟩ := abs_lt.mp habs_k
      rw [Finset.mem_Icc]
      exact ⟨by exact_mod_cast hlo.le, by exact_mod_cast hhi.le⟩
    obtain ⟨x, hxS, rfl⟩ := (phiTrig_eq_zero_iff z).mp hzphi
    rcases mem_spectrumS_iff.mp hxS with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · by_cases hk0 : k = 0
      · subst hk0; simp [P]
      · have hkK : k ∈ K := Finset.mem_erase.mpr ⟨hk0,
          hk_in_Icc zero_lt_one one_le_omega.2.2.1 (by simp [omega1_def])⟩
        simp only [P, Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inl (Or.inr ⟨k, hkK, by simp [poleB, omega1_def]⟩))
    · by_cases hk0 : k = 0
      · subst hk0; simp [P]
      · have hkK : k ∈ K := Finset.mem_erase.mpr ⟨hk0,
          hk_in_Icc omega_pos.2.1 hω2_le_ω3 rfl⟩
        simp only [P, Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inr ⟨k, hkK, rfl⟩)
    · by_cases hk0 : k = 0
      · subst hk0; simp [P]
      · have hkK : k ∈ K := Finset.mem_erase.mpr ⟨hk0,
          hk_in_Icc omega_pos.2.2.1 le_rfl rfl⟩
        simp only [P, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨k, hkK, rfl⟩
  have hP_ne_zero {k : ℤ} (hk : k ≠ 0) :
      poleB k ≠ 0 ∧ poleC k ≠ 0 ∧ poleD k ≠ 0 := by
    refine ⟨?_, ?_, ?_⟩
    · simp [poleB, Int.cast_ne_zero.mpr hk]
    · simp only [poleC, ne_eq, Complex.ofReal_eq_zero, div_eq_zero_iff, Int.cast_eq_zero, not_or]
      exact ⟨hk, omega_pos.2.1.ne'⟩
    · simp only [poleD, ne_eq, Complex.ofReal_eq_zero, div_eq_zero_iff, Int.cast_eq_zero, not_or]
      exact ⟨hk, omega_pos.2.2.1.ne'⟩
  have hP_disj {k m : ℤ} (hk : k ≠ 0) (hm : m ≠ 0) :
      poleB k ≠ poleC m ∧ poleB k ≠ poleD m ∧ poleC k ≠ poleD m := by
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      have hre := congrArg Complex.re heq
      simp only [poleB, poleC, Complex.ofReal_re] at hre
      have hlin := rat_linear_indep_one_sqrt2_sqrt3 (q1 := 2 * k) (q2 := -m) (q3 := 0) (by
        rw [omega2_def, eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num))] at hre
        have hmul : (k : ℝ) * Real.sqrt 2 * Real.sqrt 2 = (m : ℝ) * Real.sqrt 2 :=
          congrArg (· * Real.sqrt 2) hre
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        rw [show (k : ℝ) * Real.sqrt 2 * Real.sqrt 2 = (k : ℝ) * Real.sqrt 2 ^ 2 by ring,
          hsq] at hmul
        push_cast
        linarith)
      have hk2 : 2 * k = 0 := by exact_mod_cast hlin.1
      exact hk (by omega)
    · intro heq
      have hre := congrArg Complex.re heq
      simp only [poleB, poleD, Complex.ofReal_re] at hre
      have hlin := rat_linear_indep_one_sqrt2_sqrt3 (q1 := 3 * k) (q2 := 0) (q3 := -m) (by
        rw [omega3_def, eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num))] at hre
        have hmul : (k : ℝ) * Real.sqrt 3 * Real.sqrt 3 = (m : ℝ) * Real.sqrt 3 :=
          congrArg (· * Real.sqrt 3) hre
        have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        rw [show (k : ℝ) * Real.sqrt 3 * Real.sqrt 3 = (k : ℝ) * Real.sqrt 3 ^ 2 by ring,
          hsq] at hmul
        push_cast
        linarith)
      have hk3 : 3 * k = 0 := by exact_mod_cast hlin.1
      exact hk (by omega)
    · intro heq
      have hre := congrArg Complex.re heq
      simp only [poleC, poleD, Complex.ofReal_re] at hre
      have hlin := rat_linear_indep_one_sqrt2_sqrt3 (q1 := 0) (q2 := -m) (q3 := k) (by
        rw [omega2_def, omega3_def,
          div_eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num))
            (Real.sqrt_ne_zero'.mpr (by norm_num))] at hre
        push_cast
        linarith)
      exact hk (by exact_mod_cast hlin.2.2)
  have h_local_rem : ∀ p ∈ P, ∃ Hp : ℂ → ℂ, DifferentiableAt ℂ Hp p ∧
      ∀ z : ℂ, z ≠ p → phiTrig z ≠ 0 → R z = Hp z := by
    intro p hp
    simp only [P, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hp
    rcases hp with ((rfl | ⟨k, hkK, rfl⟩) | ⟨k, hkK, rfl⟩) | ⟨k, hkK, rfl⟩
    · obtain ⟨H0, hH0_diff, hH0_eq⟩ := exists_holomorphic_sub_principalPartZero hF
      refine ⟨fun z ↦ H0 z - ∑ m ∈ K, principalPartNonzero F m z, ?_, ?_⟩
      · refine hH0_diff.sub (DifferentiableAt.fun_sum fun m hm ↦ ?_)
        have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
        obtain ⟨hb0, hc0, hd0⟩ := hP_ne_zero hm0
        exact hppk_at m hb0.symm hc0.symm hd0.symm
      · intro z hz0 hzphi
        dsimp only [R]
        rw [hH0_eq z hz0 hzphi]
    · have hk0 : k ≠ 0 := (Finset.mem_erase.mp hkK).1
      obtain ⟨hpz, hpd, hpc⟩ := simplePole_data_B F hk0
      obtain ⟨Hp, hHp_diff, hHp_eq⟩ := exists_holomorphic_sub_simplePole hF hpz hpd hpc
      let rest (m : ℤ) (z : ℂ) : ℂ :=
        (if m = k then 0 else
          (-(4 / (Real.pi : ℂ)) * (coeffB m : ℂ) * F (m : ℝ)) * (z - poleB m)⁻¹) +
        (-(4 / (Real.pi : ℂ)) * (coeffC m : ℂ) * F ((m : ℝ) / omega2)) * (z - poleC m)⁻¹ +
        (-(4 / (Real.pi : ℂ)) * (coeffD m : ℂ) * F ((m : ℝ) / omega3)) * (z - poleD m)⁻¹
      refine ⟨fun z ↦ Hp z - principalPartZero F z - ∑ m ∈ K, rest m z, ?_, ?_⟩
      · refine (hHp_diff.sub (hpp0_at (hP_ne_zero hk0).1)).sub
          (DifferentiableAt.fun_sum fun m hm ↦ ?_)
        have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
        obtain ⟨hbc, hbd, _⟩ := hP_disj hk0 hm0
        dsimp only [rest]
        have hterm (a b : ℂ) (hw : poleB k ≠ b) :
            DifferentiableAt ℂ (fun z : ℂ ↦ a * (z - b)⁻¹) (poleB k) :=
          ((differentiableAt_id.sub (differentiableAt_const b)).inv
            (sub_ne_zero.mpr hw)).const_mul a
        have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ if m = k then 0 else
            (-(4 / (Real.pi : ℂ)) * (coeffB m : ℂ) * F (m : ℝ)) * (z - poleB m)⁻¹) (poleB k) := by
          split_ifs with hmk
          · exact differentiableAt_const 0
          · have hne : poleB k ≠ poleB m := by
              intro heq
              have hre := congrArg Complex.re heq
              simp only [poleB, Complex.ofReal_re] at hre
              exact hmk (Int.cast_injective hre).symm
            exact hterm _ _ hne
        exact (h1.add (hterm _ _ hbc)).add (hterm _ _ hbd)
      · intro z hzp hzphi
        have hsum_split : (∑ m ∈ K, principalPartNonzero F m z) =
            (-(4 / (Real.pi : ℂ)) * (coeffB k : ℂ) * F (k : ℝ)) * (z - poleB k)⁻¹ +
              ∑ m ∈ K, rest m z := by
          rw [← Finset.sum_erase_add K _ hkK, ← Finset.sum_erase_add K _ hkK]
          have herase :
              ∑ m ∈ K.erase k, principalPartNonzero F m z = ∑ m ∈ K.erase k, rest m z := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
            simp [rest, principalPartNonzero_apply, poleB, poleC, poleD, hmk]
          rw [herase]
          simp [rest, principalPartNonzero_apply, poleB, poleC, poleD]
          ring
        dsimp only [R]
        rw [hsum_split, ← hHp_eq z hzp hzphi]
        simp only [poleB]
        ring
    · have hk0 : k ≠ 0 := (Finset.mem_erase.mp hkK).1
      obtain ⟨hpz, hpd, hpc⟩ := simplePole_data_C F hk0
      have hpc' : -(4 / (Real.pi : ℂ)) * (coeffC k : ℂ) * F (((k : ℝ) / omega2 : ℝ) : ℂ) =
          F (((k : ℝ) / omega2 : ℝ) : ℂ) / deriv phiTrig (((k : ℝ) / omega2 : ℝ) : ℂ) := by
        simpa [Complex.ofReal_div] using hpc
      obtain ⟨Hp, hHp_diff, hHp_eq⟩ := exists_holomorphic_sub_simplePole hF hpz hpd hpc'
      let rest (m : ℤ) (z : ℂ) : ℂ :=
        (-(4 / (Real.pi : ℂ)) * (coeffB m : ℂ) * F (m : ℝ)) * (z - poleB m)⁻¹ +
        (if m = k then 0 else
          (-(4 / (Real.pi : ℂ)) * (coeffC m : ℂ) * F ((m : ℝ) / omega2)) * (z - poleC m)⁻¹) +
        (-(4 / (Real.pi : ℂ)) * (coeffD m : ℂ) * F ((m : ℝ) / omega3)) * (z - poleD m)⁻¹
      refine ⟨fun z ↦ Hp z - principalPartZero F z - ∑ m ∈ K, rest m z, ?_, ?_⟩
      · refine (hHp_diff.sub (hpp0_at (hP_ne_zero hk0).2.1)).sub
          (DifferentiableAt.fun_sum fun m hm ↦ ?_)
        have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
        obtain ⟨hbc, _, _⟩ := hP_disj hm0 hk0
        obtain ⟨_, _, hcd'⟩ := hP_disj hk0 hm0
        dsimp only [rest]
        have hterm (a b : ℂ) (hw : poleC k ≠ b) :
            DifferentiableAt ℂ (fun z : ℂ ↦ a * (z - b)⁻¹) (poleC k) :=
          ((differentiableAt_id.sub (differentiableAt_const b)).inv
            (sub_ne_zero.mpr hw)).const_mul a
        have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ if m = k then 0 else
            (-(4 / (Real.pi : ℂ)) * (coeffC m : ℂ) * F ((m : ℝ) / omega2)) * (z - poleC m)⁻¹)
            (poleC k) := by
          split_ifs with hmk
          · exact differentiableAt_const 0
          · have hne : poleC k ≠ poleC m := by
              intro heq
              have hre := congrArg Complex.re heq
              simp only [poleC, Complex.ofReal_re] at hre
              exact hmk (Int.cast_injective (mul_right_cancel₀ omega_pos.2.1.ne'
                ((div_eq_div_iff omega_pos.2.1.ne' omega_pos.2.1.ne').mp hre))).symm
            exact hterm _ _ hne
        exact ((hterm _ _ hbc.symm).add h2).add (hterm _ _ hcd')
      · intro z hzp hzphi
        have hsum_split : (∑ m ∈ K, principalPartNonzero F m z) =
            (-(4 / (Real.pi : ℂ)) * (coeffC k : ℂ) * F ((k : ℝ) / omega2)) * (z - poleC k)⁻¹ +
              ∑ m ∈ K, rest m z := by
          rw [← Finset.sum_erase_add K _ hkK, ← Finset.sum_erase_add K _ hkK]
          have herase :
              ∑ m ∈ K.erase k, principalPartNonzero F m z = ∑ m ∈ K.erase k, rest m z := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
            simp [rest, principalPartNonzero_apply, poleB, poleC, poleD, hmk]
          rw [herase]
          simp [rest, principalPartNonzero_apply, poleB, poleC, poleD]
          ring
        dsimp only [R]
        have hHp_eq' := hHp_eq z hzp hzphi
        simp only [Complex.ofReal_div] at hHp_eq'
        rw [hsum_split, ← hHp_eq']
        simp only [poleC, Complex.ofReal_div]
        ring
    · have hk0 : k ≠ 0 := (Finset.mem_erase.mp hkK).1
      obtain ⟨hpz, hpd, hpc⟩ := simplePole_data_D F hk0
      have hpc' : -(4 / (Real.pi : ℂ)) * (coeffD k : ℂ) * F (((k : ℝ) / omega3 : ℝ) : ℂ) =
          F (((k : ℝ) / omega3 : ℝ) : ℂ) / deriv phiTrig (((k : ℝ) / omega3 : ℝ) : ℂ) := by
        simpa [Complex.ofReal_div] using hpc
      obtain ⟨Hp, hHp_diff, hHp_eq⟩ := exists_holomorphic_sub_simplePole hF hpz hpd hpc'
      let rest (m : ℤ) (z : ℂ) : ℂ :=
        (-(4 / (Real.pi : ℂ)) * (coeffB m : ℂ) * F (m : ℝ)) * (z - poleB m)⁻¹ +
        (-(4 / (Real.pi : ℂ)) * (coeffC m : ℂ) * F ((m : ℝ) / omega2)) * (z - poleC m)⁻¹ +
        (if m = k then 0 else
          (-(4 / (Real.pi : ℂ)) * (coeffD m : ℂ) * F ((m : ℝ) / omega3)) * (z - poleD m)⁻¹)
      refine ⟨fun z ↦ Hp z - principalPartZero F z - ∑ m ∈ K, rest m z, ?_, ?_⟩
      · refine (hHp_diff.sub (hpp0_at (hP_ne_zero hk0).2.2)).sub
          (DifferentiableAt.fun_sum fun m hm ↦ ?_)
        have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
        obtain ⟨_, hbd, hcd⟩ := hP_disj hm0 hk0
        dsimp only [rest]
        have hterm (a b : ℂ) (hw : poleD k ≠ b) :
            DifferentiableAt ℂ (fun z : ℂ ↦ a * (z - b)⁻¹) (poleD k) :=
          ((differentiableAt_id.sub (differentiableAt_const b)).inv
            (sub_ne_zero.mpr hw)).const_mul a
        have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ if m = k then 0 else
            (-(4 / (Real.pi : ℂ)) * (coeffD m : ℂ) * F ((m : ℝ) / omega3)) * (z - poleD m)⁻¹)
            (poleD k) := by
          split_ifs with hmk
          · exact differentiableAt_const 0
          · have hne : poleD k ≠ poleD m := by
              intro heq
              have hre := congrArg Complex.re heq
              simp only [poleD, Complex.ofReal_re] at hre
              exact hmk (Int.cast_injective (mul_right_cancel₀ omega_pos.2.2.1.ne'
                ((div_eq_div_iff omega_pos.2.2.1.ne' omega_pos.2.2.1.ne').mp hre))).symm
            exact hterm _ _ hne
        exact ((hterm _ _ hbd.symm).add (hterm _ _ hcd.symm)).add h3
      · intro z hzp hzphi
        have hsum_split : (∑ m ∈ K, principalPartNonzero F m z) =
            (-(4 / (Real.pi : ℂ)) * (coeffD k : ℂ) * F ((k : ℝ) / omega3)) * (z - poleD k)⁻¹ +
              ∑ m ∈ K, rest m z := by
          rw [← Finset.sum_erase_add K _ hkK, ← Finset.sum_erase_add K _ hkK]
          have herase :
              ∑ m ∈ K.erase k, principalPartNonzero F m z = ∑ m ∈ K.erase k, rest m z := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
            simp [rest, principalPartNonzero_apply, poleB, poleC, poleD, hmk]
          rw [herase]
          simp [rest, principalPartNonzero_apply, poleB, poleC, poleD]
          ring
        dsimp only [R]
        have hHp_eq' := hHp_eq z hzp hzphi
        simp only [Complex.ofReal_div] at hHp_eq'
        rw [hsum_split, ← hHp_eq']
        simp only [poleD, Complex.ofReal_div]
        ring
  choose H_at hH_at_diff hH_at_eq using h_local_rem
  let H : ℂ → ℂ := fun z ↦ if hp : z ∈ P then H_at z hp z else R z
  have hH_diff : DifferentiableOn ℂ H (Set.uIcc (-M) M ×ℂ Set.uIcc (-1 : ℝ) 1) := by
    intro z hz
    have hzU : z ∈ U := by
      have hre : |z.re| ≤ M := by
        have := hz.1; rw [Set.uIcc_of_le (by linarith)] at this; exact abs_le.mpr this
      have him : |z.im| ≤ 1 := by
        have := hz.2; rw [Set.uIcc_of_le (by norm_num)] at this; exact abs_le.mpr this
      simp only [U, Metric.mem_ball, dist_zero_right]
      have hnorm : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      linarith
    by_cases hp : z ∈ P
    · let V : Set ℂ := U ∩ ((P.erase z : Set ℂ))ᶜ
      have hV_open : IsOpen V :=
        Metric.isOpen_ball.inter (Finset.finite_toSet _).isClosed.isOpen_compl
      have hzV : z ∈ V := ⟨hzU, by simp⟩
      have hV_eq' : Set.EqOn H (H_at z hp) V := by
        intro w hw
        by_cases hwz : w = z
        · subst hwz; simp [H, hp]
        · have hwP : w ∉ P :=
            fun hwP ↦ hw.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwz, hwP⟩))
          have hw_phi : phiTrig w ≠ 0 := fun h0 ↦ hwP (hU_zeros_in_P w hw.1 h0)
          dsimp only [H]
          rw [dite_eq_right fun hP' ↦ absurd hP' hwP]
          exact hH_at_eq z hp w hwz hw_phi
      exact ((hH_at_diff z hp).congr_of_eventuallyEq
        (hV_eq'.eventuallyEq_of_mem (hV_open.mem_nhds hzV))).differentiableWithinAt
    · let V : Set ℂ := U ∩ (P : Set ℂ)ᶜ
      have hV_open : IsOpen V :=
        Metric.isOpen_ball.inter (Finset.finite_toSet _).isClosed.isOpen_compl
      have hzV : z ∈ V := ⟨hzU, hp⟩
      have hR_diff_z : DifferentiableAt ℂ R z := by
        have hz_phi : phiTrig z ≠ 0 := fun h0 ↦ hp (hU_zeros_in_P z hzU h0)
        have hz0 : z ≠ 0 := fun h0 ↦ hp (by simp [P, h0])
        have hppk : DifferentiableAt ℂ (fun w : ℂ ↦ ∑ k ∈ K, principalPartNonzero F k w) z := by
          refine DifferentiableAt.fun_sum fun k hkK ↦ ?_
          have hzb : z ≠ poleB k := fun h ↦ hp (by
            simp only [P, Finset.mem_union, Finset.mem_image]
            exact Or.inl (Or.inl (Or.inr ⟨k, hkK, h.symm⟩)))
          have hzc : z ≠ poleC k := fun h ↦ hp (by
            simp only [P, Finset.mem_union, Finset.mem_image]
            exact Or.inl (Or.inr ⟨k, hkK, h.symm⟩))
          have hzd : z ≠ poleD k := fun h ↦ hp (by
            simp only [P, Finset.mem_union, Finset.mem_image]
            exact Or.inr ⟨k, hkK, h.symm⟩)
          exact hppk_at k hzb hzc hzd
        exact (((hF z).div (differentiable_phiTrig z) hz_phi).sub (hpp0_at hz0)).sub hppk
      have hV_eq : Set.EqOn H R V := fun w hw ↦ by
        dsimp only [H]
        exact dite_eq_right fun hP' ↦ absurd hP' hw.2
      exact (hR_diff_z.congr_of_eventuallyEq
        (hV_eq.eventuallyEq_of_mem (hV_open.mem_nhds hzV))).differentiableWithinAt
  have hP_im_zero : ∀ p ∈ P, p.im = 0 := by
    intro p hp
    simp only [P, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hp
    rcases hp with ((rfl | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩ <;> simp [poleB, poleC, poleD]
  have hP_re_ne_M : ∀ p ∈ P, |p.re| ≠ M := by
    intro p hp
    simp only [P, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hp
    rcases hp with ((rfl | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩
    · simp only [Complex.zero_re, abs_zero]
      exact hM.ne'.symm
    · exact (hM_good k).1
    · exact (hM_good k).2.1
    · exact (hM_good k).2.2
  have hRH_bdry : rectBoundaryIntegral R M 1 = rectBoundaryIntegral H M 1 := by
    rw [rectBoundaryIntegral_def, rectBoundaryIntegral_def]
    have hbot : (∫ x : ℝ in (-M)..M, R ((x : ℂ) - (1 : ℝ) * Complex.I)) =
        ∫ x : ℝ in (-M)..M, H ((x : ℂ) - (1 : ℝ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [H]
      rw [dite_eq_right fun hp ↦ absurd (hP_im_zero _ hp) (by simp)]
    have htop : (∫ x : ℝ in (-M)..M, R ((x : ℂ) + (1 : ℝ) * Complex.I)) =
        ∫ x : ℝ in (-M)..M, H ((x : ℂ) + (1 : ℝ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [H]
      rw [dite_eq_right fun hp ↦ absurd (hP_im_zero _ hp) (by simp)]
    have hright : (∫ y : ℝ in (-1 : ℝ)..1, R ((M : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y : ℝ in (-1 : ℝ)..1, H ((M : ℂ) + (y : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [H]
      rw [dite_eq_right fun hp ↦ absurd (hP_re_ne_M _ hp) (by simp [abs_of_pos hM])]
    have hleft : (∫ y : ℝ in (-1 : ℝ)..1, R ((-M : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y : ℝ in (-1 : ℝ)..1, H ((-M : ℂ) + (y : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [H]
      rw [dite_eq_right fun hp ↦ absurd (hP_re_ne_M _ hp) (by simp [abs_of_pos hM])]
    rw [hbot, htop, hright, hleft]
  have hR_zero : rectBoundaryIntegral R M 1 = 0 := by
    rw [hRH_bdry, rectBoundaryIntegral_eq_zero_of_differentiableOn hH_diff]
  have h_no_pole_bdry {z : ℂ} (hzP : z ∉ P) (hzU : z ∈ U) :
      phiTrig z ≠ 0 ∧ z ≠ 0 ∧ ∀ k ∈ K, z ≠ poleB k ∧ z ≠ poleC k ∧ z ≠ poleD k := by
    refine ⟨fun h0 ↦ hzP (hU_zeros_in_P z hzU h0), fun h0 ↦ hzP (by simp [P, h0]), fun k hkK ↦ ?_⟩
    refine ⟨fun h ↦ hzP (by
        simp only [P, Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inl (Or.inr ⟨k, hkK, h.symm⟩))),
      fun h ↦ hzP (by
        simp only [P, Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inr ⟨k, hkK, h.symm⟩)),
      fun h ↦ hzP (by
        simp only [P, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨k, hkK, h.symm⟩)⟩
  have h_lin_split :
      rectBoundaryIntegral R M 1 =
        rectBoundaryIntegral (fun z : ℂ ↦ F z / phiTrig z) M 1 -
          rectBoundaryIntegral (principalPartZero F) M 1 -
          ∑ k ∈ K, rectBoundaryIntegral (principalPartNonzero F k) M 1 := by
    have hcont_seg {a b : ℝ} {γ : ℝ → ℂ} (hγ_cont : Continuous γ)
        (hγ_P : ∀ t ∈ Set.uIcc a b, γ t ∉ P) (hγ_U : ∀ t ∈ Set.uIcc a b, γ t ∈ U) :
        IntervalIntegrable (fun t : ℝ ↦ F (γ t) / phiTrig (γ t)) volume a b ∧
        IntervalIntegrable (fun t : ℝ ↦ principalPartZero F (γ t)) volume a b ∧
        ∀ k ∈ K, IntervalIntegrable (fun t : ℝ ↦ principalPartNonzero F k (γ t)) volume a b := by
      refine ⟨?_, ?_, fun k hkK ↦ ?_⟩
      · exact ContinuousOn.intervalIntegrable
          ((hF.continuous.comp hγ_cont).continuousOn.div
            (differentiable_phiTrig.continuous.comp hγ_cont).continuousOn fun s hs ↦
              (h_no_pole_bdry (hγ_P s hs) (hγ_U s hs)).1)
      · rw [show principalPartZero F = fun z : ℂ ↦
          (F 0 / ((Real.pi : ℂ) ^ 3 * (paramP : ℂ))) * z⁻¹ ^ 3 +
          (deriv F 0 / ((Real.pi : ℂ) ^ 3 * (paramP : ℂ))) * z⁻¹ ^ 2 +
          ((deriv (deriv F) 0 / (2 * (Real.pi : ℂ) ^ 3 * (paramP : ℂ))) +
            ((paramQ : ℂ) * F 0 / (6 * (Real.pi : ℂ) * (paramP : ℂ)))) * z⁻¹ from rfl]
        exact ContinuousOn.intervalIntegrable
          ((((ContinuousOn.inv₀ hγ_cont.continuousOn fun s hs ↦
            (h_no_pole_bdry (hγ_P s hs) (hγ_U s hs)).2.1).pow 3).const_mul _ |>.add
            (((ContinuousOn.inv₀ hγ_cont.continuousOn fun s hs ↦
              (h_no_pole_bdry (hγ_P s hs) (hγ_U s hs)).2.1).pow 2).const_mul _)).add
            ((ContinuousOn.inv₀ hγ_cont.continuousOn fun s hs ↦
              (h_no_pole_bdry (hγ_P s hs) (hγ_U s hs)).2.1).const_mul _))
      · rw [show principalPartNonzero F k = fun z : ℂ ↦
          (-(4 / (Real.pi : ℂ)) * (coeffB k : ℂ) * F (k : ℝ)) * (z - poleB k)⁻¹ +
          (-(4 / (Real.pi : ℂ)) * (coeffC k : ℂ) * F ((k : ℝ) / omega2)) * (z - poleC k)⁻¹ +
          (-(4 / (Real.pi : ℂ)) * (coeffD k : ℂ) * F ((k : ℝ) / omega3)) * (z - poleD k)⁻¹ from rfl]
        exact ContinuousOn.intervalIntegrable
          ((((ContinuousOn.inv₀ (hγ_cont.sub continuous_const).continuousOn fun s hs ↦
            sub_ne_zero.mpr ((h_no_pole_bdry (hγ_P s hs) (hγ_U s hs)).2.2 k hkK).1).const_mul _).add
            ((ContinuousOn.inv₀ (hγ_cont.sub continuous_const).continuousOn fun s hs ↦
              sub_ne_zero.mpr ((h_no_pole_bdry (hγ_P s hs) (hγ_U s hs)).2.2 k hkK).2.1).const_mul
              _)).add
            ((ContinuousOn.inv₀ (hγ_cont.sub continuous_const).continuousOn fun s hs ↦
              sub_ne_zero.mpr ((h_no_pole_bdry (hγ_P s hs) (hγ_U s hs)).2.2 k hkK).2.2).const_mul
              _))
    have hU_bot : ∀ x ∈ Set.uIcc (-M) M, ((x : ℂ) - (1 : ℝ) * Complex.I) ∈ U := fun x hx ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hx
      simp only [U, Metric.mem_ball, dist_zero_right, Complex.ofReal_one, one_mul]
      have h1 := Complex.norm_le_abs_re_add_abs_im ((x : ℂ) - Complex.I)
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, sub_zero, Complex.sub_im, zero_sub, abs_neg,
        abs_one] at h1
      have := abs_le.mpr hx; linarith
    have hU_top : ∀ x ∈ Set.uIcc (-M) M, ((x : ℂ) + (1 : ℝ) * Complex.I) ∈ U := fun x hx ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hx
      simp only [U, Metric.mem_ball, dist_zero_right, Complex.ofReal_one, one_mul]
      have h1 := Complex.norm_le_abs_re_add_abs_im ((x : ℂ) + Complex.I)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, add_zero, Complex.add_im, zero_add, abs_one] at h1
      have := abs_le.mpr hx; linarith
    have hU_right : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, ((M : ℂ) + (y : ℂ) * Complex.I) ∈ U := fun y hy ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hy
      simp only [U, Metric.mem_ball, dist_zero_right]
      have h1 := Complex.norm_le_abs_re_add_abs_im ((M : ℂ) + (y : ℂ) * Complex.I)
      have hre_M : ((M : ℂ) + (y : ℂ) * Complex.I).re = M := by simp
      have him_y : ((M : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      rw [hre_M, him_y, abs_of_pos hM] at h1
      have := abs_le.mpr hy; linarith
    have hU_left : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, ((-M : ℂ) + (y : ℂ) * Complex.I) ∈ U := fun y hy ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hy
      simp only [U, Metric.mem_ball, dist_zero_right]
      have h1 := Complex.norm_le_abs_re_add_abs_im ((-M : ℂ) + (y : ℂ) * Complex.I)
      have hre_M : ((-M : ℂ) + (y : ℂ) * Complex.I).re = -M := by simp
      have him_y : ((-M : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      rw [hre_M, him_y, abs_neg, abs_of_pos hM] at h1
      have := abs_le.mpr hy; linarith
    obtain ⟨ib1, ib2, ib3⟩ := hcont_seg (Complex.continuous_ofReal.sub continuous_const)
      (fun x _ hp ↦ absurd (hP_im_zero _ hp) (by simp)) hU_bot
    obtain ⟨it1, it2, it3⟩ := hcont_seg (Complex.continuous_ofReal.add continuous_const)
      (fun x _ hp ↦ absurd (hP_im_zero _ hp) (by simp)) hU_top
    obtain ⟨ir1, ir2, ir3⟩ := hcont_seg
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun y _ hp ↦ absurd (hP_re_ne_M _ hp) (by simp [abs_of_pos hM])) hU_right
    obtain ⟨il1, il2, il3⟩ := hcont_seg
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun y _ hp ↦ absurd (hP_re_ne_M _ hp) (by simp [abs_of_pos hM])) hU_left
    dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at ib1 ib2 ib3 it1 it2 it3
    dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at ir1 ir2 ir3 il1 il2 il3
    have hsum_int {a b : ℝ} {γ : ℝ → ℂ} :
        ∀ S : Finset ℤ,
          (∀ k ∈ S, IntervalIntegrable (fun t ↦ principalPartNonzero F k (γ t)) volume a b) →
          (∫ t in a..b, ∑ k ∈ S, principalPartNonzero F k (γ t)) =
            ∑ k ∈ S, ∫ t in a..b, principalPartNonzero F k (γ t) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert k S hk ih =>
        intro hS
        have hsum_eq : (fun t ↦ ∑ m ∈ insert k S, principalPartNonzero F m (γ t)) =
            fun t ↦ principalPartNonzero F k (γ t) +
              (∑ m ∈ S, fun s ↦ principalPartNonzero F m (γ s)) t := by
          ext t; simp [Finset.sum_insert hk]
        rw [hsum_eq, intervalIntegral.integral_add (hS k (Finset.mem_insert_self k S))
          (IntervalIntegrable.sum S fun m hm ↦ hS m (Finset.mem_insert_of_mem hm)),
          Finset.sum_insert hk]
        simp only [Finset.sum_apply]
        rw [ih fun m hm ↦ hS m (Finset.mem_insert_of_mem hm)]
    have h_seg_split {a b : ℝ} {γ : ℝ → ℂ}
        (h1 : IntervalIntegrable (fun t ↦ F (γ t) / phiTrig (γ t)) volume a b)
        (h2 : IntervalIntegrable (fun t ↦ principalPartZero F (γ t)) volume a b)
        (h3 : ∀ k ∈ K, IntervalIntegrable (fun t ↦ principalPartNonzero F k (γ t)) volume a b) :
        (∫ t in a..b, F (γ t) / phiTrig (γ t) - principalPartZero F (γ t) -
            ∑ k ∈ K, principalPartNonzero F k (γ t)) =
          (∫ t in a..b, F (γ t) / phiTrig (γ t)) -
            (∫ t in a..b, principalPartZero F (γ t)) -
            ∑ k ∈ K, ∫ t in a..b, principalPartNonzero F k (γ t) := by
      have h3' :
          IntervalIntegrable (fun t ↦ ∑ k ∈ K, principalPartNonzero F k (γ t)) volume a b := by
        convert IntervalIntegrable.sum K h3 using 1
        ext t
        rw [Finset.sum_apply]
      rw [intervalIntegral.integral_sub (h1.sub h2) h3',
        intervalIntegral.integral_sub h1 h2, hsum_int K h3]
    simp_rw [rectBoundaryIntegral_def]
    dsimp only [R]
    rw [h_seg_split ib1 ib2 ib3, h_seg_split it1 it2 it3,
      h_seg_split ir1 ir2 ir3, h_seg_split il1 il2 il3]
    simp only [smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring_nf
    simp_rw [Finset.mul_sum,
      show ∀ t : ℝ, (t : ℂ) - (1 : ℝ) * Complex.I = -((1 : ℝ) * Complex.I) + (t : ℂ) from
        fun t ↦ by ring]
    ring
  rw [h_lin_split, sub_sub, sub_eq_zero] at hR_zero
  exact hR_zero

/-! ### 3. Dominated Convergence of Truncated Residue Sums and Theorem 1.1 -/

private lemma norm_schwartz_eval_div_le (ψ : 𝓢(ℝ, ℂ)) {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 2)
    {k : ℤ} (hk : k ≠ 0) :
    ‖ψ ((k : ℝ) / r)‖ ≤ 16 * SchwartzMap.seminorm ℂ 4 0 ψ / (k : ℝ) ^ 4 := by
  have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hk4_pos : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
  have hsem := SchwartzMap.le_seminorm ℂ 4 0 ψ ((k : ℝ) / r)
  simp only [norm_iteratedFDeriv_zero] at hsem
  have hnorm_ge : |(k : ℝ)| / 2 ≤ ‖(k : ℝ) / r‖ := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hr_pos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hr_pos hr_le
  have hpow : (k : ℝ) ^ 4 / 16 ≤ ‖(k : ℝ) / r‖ ^ 4 := by
    have h1 : (|(k : ℝ)| / 2) ^ 4 ≤ ‖(k : ℝ) / r‖ ^ 4 :=
      pow_le_pow_left₀ (by positivity) hnorm_ge 4
    have h2 : (|(k : ℝ)| / 2) ^ 4 = (k : ℝ) ^ 4 / 16 := by
      have hsq : |(k : ℝ)| ^ 2 = (k : ℝ) ^ 2 := sq_abs (k : ℝ)
      calc (|(k : ℝ)| / 2) ^ 4 = (|(k : ℝ)| ^ 2) ^ 2 / 16 := by ring
        _ = ((k : ℝ) ^ 2) ^ 2 / 16 := by rw [hsq]
        _ = (k : ℝ) ^ 4 / 16 := by ring
    linarith
  have hmul : ((k : ℝ) ^ 4 / 16) * ‖ψ ((k : ℝ) / r)‖ ≤ ‖(k : ℝ) / r‖ ^ 4 * ‖ψ ((k : ℝ) / r)‖ :=
    mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
  rw [le_div_iff₀ hk4_pos]
  linarith

private lemma summable_one_div_sq_nonzero :
    Summable (fun k : {k : ℤ // k ≠ 0} ↦ (1 : ℝ) / (k.1 : ℝ) ^ 2) := by
  let emb : {k : ℤ // k ≠ 0} → ℕ := fun k ↦
    2 * k.1.natAbs + if 0 < k.1 then 0 else 1
  have hemb_inj : Function.Injective emb := by
    rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ h
    apply Subtype.ext
    cases k₁ with
    | ofNat n₁ =>
      cases k₂ with
      | ofNat n₂ =>
        simp only [emb, Int.natAbs_natCast, Int.ofNat_eq_natCast] at h
        change (n₁ : ℤ) = (n₂ : ℤ)
        split_ifs at h <;> omega
      | negSucc n₂ =>
        simp only [emb, Int.natAbs_natCast, Int.natAbs_negSucc, Int.ofNat_eq_natCast] at h
        split_ifs at h <;> omega
    | negSucc n₁ =>
      cases k₂ with
      | ofNat n₂ =>
        simp only [emb, Int.natAbs_natCast, Int.natAbs_negSucc, Int.ofNat_eq_natCast] at h
        split_ifs at h <;> omega
      | negSucc n₂ =>
        simp only [emb, Int.natAbs_negSucc] at h
        have hn : n₁ = n₂ := by split_ifs at h <;> omega
        exact congrArg Int.negSucc hn
  have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((hnat.comp_injective hemb_inj).mul_left 9)
  have hk_ne : (k.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr k.2
  have hk2_pos : (0 : ℝ) < (k.1 : ℝ) ^ 2 := sq_pos_of_ne_zero hk_ne
  have hemb_pos : (0 : ℝ) < (emb k : ℝ) := by
    have : 0 < emb k := by
      have : 0 < k.1.natAbs := Int.natAbs_pos.mpr k.2
      dsimp only [emb]; omega
    exact_mod_cast this
  have hemb_le : (emb k : ℝ) ^ 2 ≤ 9 * (k.1 : ℝ) ^ 2 := by
    have habs_le : (emb k : ℝ) ≤ 3 * |(k.1 : ℝ)| := by
      have h1 : (emb k : ℝ) ≤ 3 * (k.1.natAbs : ℝ) := by
        have : 1 ≤ k.1.natAbs := Int.natAbs_pos.mpr k.2
        have : emb k ≤ 3 * k.1.natAbs := by dsimp only [emb]; split_ifs <;> omega
        exact_mod_cast this
      have hnatabs : (k.1.natAbs : ℝ) = |(k.1 : ℝ)| := by
        cases k.1 with
        | ofNat n => simp
        | negSucc n =>
          simp only [Int.natAbs_negSucc, Int.cast_negSucc, Nat.cast_succ]
          rw [abs_of_neg (by linarith)]
          ring
      rwa [hnatabs] at h1
    calc (emb k : ℝ) ^ 2 ≤ (3 * |(k.1 : ℝ)|) ^ 2 := pow_le_pow_left₀ hemb_pos.le habs_le 2
      _ = 9 * |(k.1 : ℝ)| ^ 2 := by ring
      _ = 9 * (k.1 : ℝ) ^ 2 := by rw [sq_abs]
  dsimp only [Function.comp_apply]
  rw [mul_one_div, div_le_div_iff₀ hk2_pos (pow_pos hemb_pos 2)]
  linarith

private lemma tendsto_truncated_branch (ψ : 𝓢(ℝ, ℂ)) {M : ℕ → ℝ}
    (hM_gt : ∀ n : ℕ, (n : ℝ) < M n)
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ omega3)
    {c : ℤ → ℝ} (hc_bound : ∀ {k : ℤ}, k ≠ 0 → |c k| ≤ 130 * (k : ℝ) ^ 2) :
    let N : ℕ → ℕ := fun n ↦ ⌈M n * omega3 + 5⌉₊
    let K : ℕ → Finset ℤ := fun n ↦ (Finset.Icc (-(N n : ℤ)) (N n : ℤ)).erase 0
    Summable (fun k : {k : ℤ // k ≠ 0} ↦ (c k.1 : ℂ) * ψ ((k.1 : ℝ) / r)) ∧
      Tendsto
        (fun n : ℕ ↦ ∑ k ∈ K n,
          if |(k : ℝ) / r| < M n then (c k : ℂ) * ψ ((k : ℝ) / r) else 0)
        atTop
        (𝓝 (∑' k : {k : ℤ // k ≠ 0}, (c k.1 : ℂ) * ψ ((k.1 : ℝ) / r))) := by
  intro N K
  have hω3_le : omega3 ≤ 2 := by
    rw [omega3_def]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  let term : {k : ℤ // k ≠ 0} → ℂ := fun k ↦ (c k.1 : ℂ) * ψ ((k.1 : ℝ) / r)
  let bound : {k : ℤ // k ≠ 0} → ℝ := fun k ↦
    (2080 * SchwartzMap.seminorm ℂ 4 0 ψ) * ((1 : ℝ) / (k.1 : ℝ) ^ 2)
  have hbound_ge (k : {k : ℤ // k ≠ 0}) : ‖term k‖ ≤ bound k := by
    have hk_ne : (k.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr k.2
    have hk2_pos : (0 : ℝ) < (k.1 : ℝ) ^ 2 := sq_pos_of_ne_zero hk_ne
    have hk4_eq : (k.1 : ℝ) ^ 4 = (k.1 : ℝ) ^ 2 * (k.1 : ℝ) ^ 2 := by ring
    dsimp only [term, bound]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |c k.1| * ‖ψ ((k.1 : ℝ) / r)‖
        ≤ (130 * (k.1 : ℝ) ^ 2) * (16 * SchwartzMap.seminorm ℂ 4 0 ψ / (k.1 : ℝ) ^ 4) :=
            mul_le_mul (hc_bound k.2) (norm_schwartz_eval_div_le ψ hr_pos (hr_le.trans hω3_le) k.2)
              (norm_nonneg _) (by positivity)
      _ = (2080 * SchwartzMap.seminorm ℂ 4 0 ψ) * ((1 : ℝ) / (k.1 : ℝ) ^ 2) := by
            rw [hk4_eq]
            field_simp [hk2_pos.ne']
            ring
  have hbound_sum : Summable bound :=
    summable_one_div_sq_nonzero.mul_left (2080 * SchwartzMap.seminorm ℂ 4 0 ψ)
  have hterm_sum : Summable term :=
    Summable.of_norm_bounded hbound_sum hbound_ge
  refine ⟨hterm_sum, ?_⟩
  let fn : ℕ → {k : ℤ // k ≠ 0} → ℂ := fun n k ↦
    if |(k.1 : ℝ) / r| < M n then term k else 0
  have hsum_eq (n : ℕ) :
      (∑ k ∈ K n, if |(k : ℝ) / r| < M n then (c k : ℂ) * ψ ((k : ℝ) / r) else 0) =
        ∑' k : {k : ℤ // k ≠ 0}, fn n k := by
    let embK : {k : ℤ // k ∈ K n} ↪ {k : ℤ // k ≠ 0} :=
      ⟨fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩, fun a b h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    let S_fin : Finset {k : ℤ // k ≠ 0} := (K n).attach.map embK
    have h_tsum : (∑' k : {k : ℤ // k ≠ 0}, fn n k) = ∑ k ∈ S_fin, fn n k := by
      refine tsum_eq_sum fun k hkS ↦ ?_
      dsimp only [fn]
      rw [ite_eq_right]
      intro hlt
      exfalso
      apply hkS
      simp only [S_fin, embK, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
      refine ⟨k.1, ?_, Subtype.ext rfl⟩
      simp only [K, Finset.mem_erase, Finset.mem_Icc]
      refine ⟨k.2, ?_⟩
      have hM_pos : 0 < M n := lt_of_le_of_lt (Nat.cast_nonneg n) (hM_gt n)
      have habs_k : |(k.1 : ℝ)| < (N n : ℝ) := by
        have h1 : |(k.1 : ℝ)| / r < M n := by rwa [abs_div, abs_of_pos hr_pos] at hlt
        have h2 : |(k.1 : ℝ)| < M n * r := (div_lt_iff₀ hr_pos).mp h1
        have h3 : M n * r ≤ M n * omega3 := mul_le_mul_of_nonneg_left hr_le hM_pos.le
        have h4 : M n * omega3 + 5 ≤ (N n : ℝ) := Nat.le_ceil _
        linarith
      obtain ⟨hlo, hhi⟩ := abs_lt.mp habs_k
      exact ⟨by exact_mod_cast hlo.le, by exact_mod_cast hhi.le⟩
    rw [h_tsum, Finset.sum_map, ← Finset.sum_attach (K n)]
    rfl
  simp_rw [hsum_eq]
  have hM_atTop : Tendsto M atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hM_gt n).le) tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.mp hbound_sum.hasSum (ε / 2) (half_pos hε)
  have hall : ∀ᶠ n : ℕ in atTop, ∀ k ∈ F₀, |(k.1 : ℝ) / r| < M n :=
    (Finset.eventually_all F₀).mpr fun k _ ↦ hM_atTop.eventually_gt_atTop _
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N₀, hN₀⟩ := hall
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hfn_bound (k : {k : ℤ // k ≠ 0}) : ‖fn n k‖ ≤ bound k := by
    dsimp only [fn]
    split_ifs
    · exact hbound_ge k
    · simp only [norm_zero]; exact (norm_nonneg _).trans (hbound_ge k)
  have hfn_sum : Summable (fn n) := Summable.of_norm_bounded hbound_sum hfn_bound
  have hsplit_fn := (hfn_sum.sum_add_tsum_subtype_compl F₀).symm
  have hsplit_term := (hterm_sum.sum_add_tsum_subtype_compl F₀).symm
  have hfin_eq : ∑ k ∈ F₀, fn n k = ∑ k ∈ F₀, term k :=
    Finset.sum_congr rfl fun k hk ↦ ite_eq_left (hN₀ n hn k hk)
  have hnonneg : 0 ≤ ∑' k : {k : {k : ℤ // k ≠ 0} // k ∉ F₀}, bound k.1 :=
    tsum_nonneg fun k ↦ (norm_nonneg _).trans (hbound_ge k.1)
  have htail_bound :
      (∑' k : {k : {k : ℤ // k ≠ 0} // k ∉ F₀}, bound k.1) < ε / 2 := by
    have hsplit_b := hbound_sum.sum_add_tsum_subtype_compl F₀
    have hd := hF₀ F₀ le_rfl
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hd.1, hsplit_b]
  have htail_fn :
      ‖∑' k : {k : {k : ℤ // k ≠ 0} // k ∉ F₀}, fn n k.1‖ ≤
        ∑' k : {k : {k : ℤ // k ≠ 0} // k ∉ F₀}, bound k.1 := by
    refine (norm_tsum_le_tsum_norm (hfn_sum.subtype _).norm).trans ?_
    exact (hfn_sum.subtype _).norm.tsum_le_tsum (fun k ↦ hfn_bound k.1) (hbound_sum.subtype _)
  have htail_term :
      ‖∑' k : {k : {k : ℤ // k ≠ 0} // k ∉ F₀}, term k.1‖ ≤
        ∑' k : {k : {k : ℤ // k ≠ 0} // k ∉ F₀}, bound k.1 := by
    refine (norm_tsum_le_tsum_norm (hterm_sum.subtype _).norm).trans ?_
    exact (hterm_sum.subtype _).norm.tsum_le_tsum (fun k ↦ hbound_ge k.1) (hbound_sum.subtype _)
  rw [dist_eq_norm, hsplit_fn, hsplit_term, hfin_eq, add_sub_add_left_eq_sub]
  calc ‖(∑' k : {k : {k : ℤ // k ≠ 0} // k ∉ F₀}, fn n k.1) -
        ∑' k : {k : {k : ℤ // k ≠ 0} // k ∉ F₀}, term k.1‖
      ≤ ‖∑' k : {k : {k : ℤ // k ≠ 0} // k ∉ F₀}, fn n k.1‖ +
          ‖∑' k : {k : {k : ℤ // k ≠ 0} // k ∉ F₀}, term k.1‖ :=
        norm_sub_le _ _
    _ ≤ (∑' k : {k : {k : ℤ // k ≠ 0} // k ∉ F₀}, bound k.1) +
          ∑' k : {k : {k : ℤ // k ≠ 0} // k ∉ F₀}, bound k.1 :=
        add_le_add htail_fn htail_term
    _ < ε / 2 + ε / 2 := add_lt_add htail_bound htail_bound
    _ = ε := add_halves ε

private lemma tendsto_sum_principalPartNonzero (F : ℂ → ℂ) (G : 𝓢(ℝ, ℂ))
    (hFG_real : ∀ t : ℝ, F (t : ℂ) = G t) {M : ℕ → ℝ}
    (hM_gt : ∀ n : ℕ, (n : ℝ) < M n)
    (hM_good : ∀ (n : ℕ) (k : ℤ),
      |(k : ℝ)| ≠ M n ∧ |(k : ℝ) / omega2| ≠ M n ∧ |(k : ℝ) / omega3| ≠ M n) :
    let N : ℕ → ℕ := fun n ↦ ⌈M n * omega3 + 5⌉₊
    let K : ℕ → Finset ℤ := fun n ↦ (Finset.Icc (-(N n : ℤ)) (N n : ℤ)).erase 0
    Tendsto
      (fun n : ℕ ↦ ∑ k ∈ K n, rectBoundaryIntegral (principalPartNonzero F k) (M n) 1)
      atTop
      (𝓝 (-8 * Complex.I * ∑' k : {k : ℤ // k ≠ 0}, rhsTerm G k)) := by
  intro N K
  have hω2_le_ω3 : omega2 ≤ omega3 := by
    rw [omega2_def, omega3_def]
    exact Real.sqrt_le_sqrt (by norm_num)
  obtain ⟨hsumB, htB⟩ := tendsto_truncated_branch G hM_gt zero_lt_one one_le_omega.2.2.1
    (fun hk ↦ abs_coeffB_le hk)
  obtain ⟨hsumC, htC⟩ := tendsto_truncated_branch G hM_gt omega_pos.2.1 hω2_le_ω3
    (fun hk ↦ abs_coeffC_le hk)
  obtain ⟨hsumD, htD⟩ := tendsto_truncated_branch G hM_gt omega_pos.2.2.1 le_rfl
    (fun hk ↦ abs_coeffD_le hk)
  have hsum_eq :
      (fun n : ℕ ↦ ∑ k ∈ K n, rectBoundaryIntegral (principalPartNonzero F k) (M n) 1) =
      fun n : ℕ ↦ -8 * Complex.I *
        ((∑ k ∈ K n, if |(k : ℝ) / omega1| < M n then
            (coeffB k : ℂ) * G ((k : ℝ) / omega1) else 0) +
         (∑ k ∈ K n, if |(k : ℝ) / omega2| < M n then
            (coeffC k : ℂ) * G ((k : ℝ) / omega2) else 0) +
         (∑ k ∈ K n, if |(k : ℝ) / omega3| < M n then
            (coeffD k : ℂ) * G ((k : ℝ) / omega3) else 0)) := by
    funext n
    have hM_pos : 0 < M n := lt_of_le_of_lt (Nat.cast_nonneg n) (hM_gt n)
    have hterm (k : ℤ) :
        rectBoundaryIntegral (principalPartNonzero F k) (M n) 1 =
        -8 * Complex.I *
          ((if |(k : ℝ) / omega1| < M n then
              (coeffB k : ℂ) * G ((k : ℝ) / omega1) else 0) +
           (if |(k : ℝ) / omega2| < M n then
              (coeffC k : ℂ) * G ((k : ℝ) / omega2) else 0) +
           (if |(k : ℝ) / omega3| < M n then
              (coeffD k : ℂ) * G ((k : ℝ) / omega3) else 0)) := by
      rw [rectBoundaryIntegral_principalPartNonzero F k hM_pos zero_lt_one
        (hM_good n k).1 (hM_good n k).2.1 (hM_good n k).2.2]
      simp_rw [← Complex.ofReal_div]
      rw [hFG_real (k : ℝ), hFG_real ((k : ℝ) / omega2), hFG_real ((k : ℝ) / omega3)]
      simp [omega1_def]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have htsum_rhs :
      (∑' k : {k : ℤ // k ≠ 0}, (coeffB k.1 : ℂ) * G ((k.1 : ℝ) / omega1)) +
      (∑' k : {k : ℤ // k ≠ 0}, (coeffC k.1 : ℂ) * G ((k.1 : ℝ) / omega2)) +
      (∑' k : {k : ℤ // k ≠ 0}, (coeffD k.1 : ℂ) * G ((k.1 : ℝ) / omega3)) =
      ∑' k : {k : ℤ // k ≠ 0}, rhsTerm G k := by
    simp only [omega1_def, div_one] at hsumB ⊢
    rw [← hsumB.tsum_add hsumC, ← (hsumB.add hsumC).tsum_add hsumD]
    congr 1
  rw [hsum_eq, ← htsum_rhs]
  exact ((htB.add htC).add htD).const_mul (-8 * Complex.I)

/-- **Theorem 1.1** (`\label{thm:cryst}`): the distributional Fourier transform of `δ_Λ` is
`𝓕 δ_Λ = -(1/(8π²P)) δ_0'' - (Q/(24P)) δ_0 + ∑_{k ≠ 0} (b_k δ_k + c_k δ_{k/√2} + d_k δ_{k/√3})`
in `𝓢'(ℝ, ℂ)`. -/
theorem fourier_deltaLambda_eq_rhsDistribution :
    𝓕 deltaLambda = rhsDistribution := by
  refine fourier_deltaLambda_eq_rhs_of_eq_on_compactSupport_fourier fun G hG ↦ ?_
  let f : 𝓢(ℝ, ℂ) := 𝓕 G
  have hf : HasCompactSupport (f : ℝ → ℂ) := hG
  have hFG : 𝓕⁻ f = G := FourierTransform.fourierInv_fourier_eq G
  have h_on_real (t : ℝ) : paleyWienerExt f (t : ℂ) = G t := by
    rw [paleyWienerExt_ofReal, hFG]
  have h0 : paleyWienerExt f 0 = G 0 := by simpa using h_on_real 0
  have hd_on_real (t : ℝ) : deriv (paleyWienerExt f) (t : ℂ) = deriv (G : ℝ → ℂ) t := by
    have h_ofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
      have h := Complex.ofRealCLM.hasDerivAt (x := t)
      rw [Complex.ofRealCLM_apply, Complex.ofReal_one] at h
      exact h
    have h1 := ((differentiable_paleyWienerExt hf (t : ℂ)).hasDerivAt.scomp t h_ofReal)
    have heq : (paleyWienerExt f ∘ fun s : ℝ ↦ (s : ℂ)) = (G : ℝ → ℂ) := funext h_on_real
    rw [heq] at h1
    simpa using h1.deriv.symm
  have hd2 : deriv (deriv (paleyWienerExt f)) 0 = deriv (deriv (G : ℝ → ℂ)) 0 := by
    have h_ofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 := by
      have h := Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
      rw [Complex.ofRealCLM_apply, Complex.ofReal_one] at h
      exact h
    have hd0 : HasDerivAt (deriv (paleyWienerExt f))
        (deriv (deriv (paleyWienerExt f)) (0 : ℂ)) (((0 : ℝ) : ℂ)) :=
      (differentiable_deriv_complex (differentiable_paleyWienerExt hf) (0 : ℂ)).hasDerivAt
    have h1 := hd0.scomp (0 : ℝ) h_ofReal
    have heq : (deriv (paleyWienerExt f) ∘ fun s : ℝ ↦ (s : ℂ)) = deriv (G : ℝ → ℂ) :=
      funext hd_on_real
    rw [heq] at h1
    simpa using h1.deriv.symm
  choose M hM_props using fun n : ℕ ↦ exists_good_contour_radius n
  have hM_gt : ∀ n : ℕ, (n : ℝ) < M n := fun n ↦ (hM_props n).1
  have hM_ne_spec (n : ℕ) {s : ℝ} (hs : s ∈ spectrumS) : |s| ≠ M n := by
    intro habs
    obtain ⟨hpos, hneg⟩ := (hM_props n).2.2.1 s hs
    rcases (abs_eq (lt_of_le_of_lt (Nat.cast_nonneg n) (hM_gt n)).le).mp habs with rfl | rfl
    · simp at hpos; linarith
    · simp at hneg; linarith
  have hM_good : ∀ (n : ℕ) (k : ℤ),
      |(k : ℝ)| ≠ M n ∧ |(k : ℝ) / omega2| ≠ M n ∧ |(k : ℝ) / omega3| ≠ M n := fun n k ↦
    ⟨hM_ne_spec n (mem_spectrumS_iff.mpr (Or.inl ⟨k, by simp [omega1_def]⟩)),
     hM_ne_spec n (mem_spectrumS_iff.mpr (Or.inr (Or.inl ⟨k, rfl⟩))),
     hM_ne_spec n (mem_spectrumS_iff.mpr (Or.inr (Or.inr ⟨k, rfl⟩)))⟩
  have hM_vert : ∀ (n : ℕ) (y : ℝ),
      (1 : ℝ) / 729 ≤ ‖phiTrig ((M n : ℂ) + (y : ℂ) * Complex.I)‖ ∧
      (1 : ℝ) / 729 ≤ ‖phiTrig ((-M n : ℂ) + (y : ℂ) * Complex.I)‖ := fun n y ↦
    ⟨((hM_props n).2.2.2 y).1, ((hM_props n).2.2.2 y).2⟩
  have ht_lhs := rectBoundaryIntegral_paleyWiener_div_phiTrig_tendsto_direct hf zero_lt_one
    hM_gt hM_vert
  let N : ℕ → ℕ := fun n ↦ ⌈M n * omega3 + 5⌉₊
  let K : ℕ → Finset ℤ := fun n ↦ (Finset.Icc (-(N n : ℤ)) (N n : ℤ)).erase 0
  have h_res_eq :
      (fun n : ℕ ↦ rectBoundaryIntegral (fun z ↦ paleyWienerExt f z / phiTrig z) (M n) 1) =
      fun n : ℕ ↦
        rectBoundaryIntegral (principalPartZero (paleyWienerExt f)) (M n) 1 +
          ∑ k ∈ K n, rectBoundaryIntegral (principalPartNonzero (paleyWienerExt f) k) (M n) 1 := by
    funext n
    have hM_pos : 0 < M n := lt_of_le_of_lt (Nat.cast_nonneg n) (hM_gt n)
    have hN_gt : M n * omega3 + 4 < (N n : ℝ) := by
      have : M n * omega3 + 5 ≤ (N n : ℝ) := Nat.le_ceil _
      linarith
    exact residue_theorem_on_rect (differentiable_paleyWienerExt hf) hM_pos (hM_good n) (N n) hN_gt
  have h_pp0_const (n : ℕ) :
      rectBoundaryIntegral (principalPartZero (paleyWienerExt f)) (M n) 1 =
        Complex.I *
          (deriv (deriv (G : ℝ → ℂ)) 0 / ((Real.pi : ℂ) ^ 2 * (paramP : ℂ)) +
            (paramQ : ℂ) * G 0 / (3 * (paramP : ℂ))) := by
    have hM_pos : 0 < M n := lt_of_le_of_lt (Nat.cast_nonneg n) (hM_gt n)
    rw [rectBoundaryIntegral_principalPartZero _ hM_pos zero_lt_one, h0, hd2]
  have ht_rhs :
      Tendsto
        (fun n : ℕ ↦ rectBoundaryIntegral (fun z ↦ paleyWienerExt f z / phiTrig z) (M n) 1)
        atTop
        (𝓝 (Complex.I *
          (deriv (deriv (G : ℝ → ℂ)) 0 / ((Real.pi : ℂ) ^ 2 * (paramP : ℂ)) +
            (paramQ : ℂ) * G 0 / (3 * (paramP : ℂ))) +
          -8 * Complex.I * ∑' k : {k : ℤ // k ≠ 0}, rhsTerm G k)) := by
    rw [h_res_eq]
    simp_rw [h_pp0_const]
    exact tendsto_const_nhds.add
      (tendsto_sum_principalPartNonzero (paleyWienerExt f) G h_on_real hM_gt hM_good)
  have heq_lim := tendsto_nhds_unique ht_lhs ht_rhs
  have h_lhs_val :
      (-8 * Complex.I * ∑' y : ↥lambdaSet, 𝓕 (𝓕⁻ f) y.1) = -8 * Complex.I * (𝓕 deltaLambda) G := by
    rw [hFG, fourier_deltaLambda_apply G]
  have h_rhs_val :
      (Complex.I *
        (deriv (deriv (G : ℝ → ℂ)) 0 / ((Real.pi : ℂ) ^ 2 * (paramP : ℂ)) +
          (paramQ : ℂ) * G 0 / (3 * (paramP : ℂ))) +
        -8 * Complex.I * ∑' k : {k : ℤ // k ≠ 0}, rhsTerm G k) =
      -8 * Complex.I * rhsDistribution G := by
    rw [rhsDistribution_apply G]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hP : (paramP : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr paramP_pos.ne'
    field_simp [hpi, hP]
    ring
  rw [h_lhs_val, h_rhs_val] at heq_lim
  have h8I : (-8 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact mul_left_cancel₀ h8I heq_lim

/-- Support of `𝓕 δ_Λ` equals `S = ℤ ∪ (1/√2)ℤ ∪ (1/√3)ℤ` (`\label{eq:Sdef}`). -/
theorem dsupport_fourier_deltaLambda_eq_spectrumS :
    Distribution.dsupport (𝓕 deltaLambda : 𝓢'(ℝ, ℂ)) = spectrumS := by
  rw [fourier_deltaLambda_eq_rhsDistribution]
  exact dsupport_rhsDistribution_eq_spectrumS

end Papers.arxiv_2608_09354

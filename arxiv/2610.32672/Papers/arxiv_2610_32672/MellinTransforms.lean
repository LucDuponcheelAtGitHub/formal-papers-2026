module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SeungJu Lee, "The Hardy-Littlewood
   asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture",
   arXiv:2610.32672, https://arxiv.org/abs/2610.32672. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32672.RatiosLogDeriv
public import Papers.arxiv_2610_32672.FourierWeights

import Mathlib.Analysis.MellinInversion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Shifted Mellin Integrals and Smooth Compact Mellin Transforms (`(4.2)`--`(4.4)`, `(4.9)`)

Formalization of definitions `(4.2)`--`(4.4)`, `(4.9)` and the analyticity, rapid vertical decay,
and vertical Mellin inversion of smooth compactly supported weights `W ∈ C_c^∞((1, κ_h))` from
Section 4.1 (`\label{sec:mean-square}`) of SeungJu Lee, *The Hardy--Littlewood asymptotic for
prime pairs of fixed even difference from a uniform zeta-ratios conjecture* (`arXiv:2610.32672`).

## Main definitions and theorems

- `Papers.«arxiv-2610.32672».contourRemainderQ`: `Q_x(t)` in `(4.2)`.
- `Papers.«arxiv-2610.32672».poleResidueR`: `R_x(t)` in `(4.3)`.
- `Papers.«arxiv-2610.32672».zeroResidueZ`: `Z_x(t)` in `(4.4)`.
- `Papers.«arxiv-2610.32672».weightMellinG`: `G(s)` in `(4.9)`.
- `Papers.«arxiv-2610.32672».mellinTransform_smoothCompact_differentiable`: entire analyticity of
  `\widetilde{W}(s)` for `W ∈ C_c^∞((1, κ_h))`.
- `Papers.«arxiv-2610.32672».mellinTransform_smoothCompact_rpow_decay`: rapid vertical decay of
  `\widetilde{W}(s)` on closed vertical strips.
- `Papers.«arxiv-2610.32672».mellinTransform_smoothCompact_inversion`: Mellin inversion of
  `\widetilde{W}(s)` on arbitrary vertical lines `Re s = σ`.

## Formalization notes

None.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators Interval

namespace Papers.arxiv_2610_32672

/-! ### Definitions `(4.2)`--`(4.4)` and `(4.9)` -/

/-- The shifted vertical Mellin contour integral `Q_x(t)` on `Re s = η` in `(4.2)`. -/
noncomputable def contourRemainderQ (W : ℝ → ℝ) (x t : ℝ) : ℂ :=
  -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    ∫ y : ℝ, logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
      ((eta : ℂ) + (y : ℂ) * Complex.I)) *
      (x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I) *
      mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I) * Complex.I

/-- Definitional unfolding of `contourRemainderQ`. -/
theorem contourRemainderQ_def (W : ℝ → ℝ) (x t : ℝ) :
    contourRemainderQ W x t =
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ y : ℝ, logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
          ((eta : ℂ) + (y : ℂ) * Complex.I)) *
          (x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I) *
          mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I) * Complex.I :=
  rfl

/-- The pole residue `R_x(t) = x^{1/2 - i t} \widetilde{W}(1/2 - i t)` in `(4.3)`. -/
noncomputable def poleResidueR (W : ℝ → ℝ) (x t : ℝ) : ℂ :=
  (x : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
    mellinTransform (fun u ↦ (W u : ℂ)) ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)

/-- Definitional unfolding of `poleResidueR`. -/
theorem poleResidueR_def (W : ℝ → ℝ) (x t : ℝ) :
    poleResidueR W x t =
      (x : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) := rfl

/-- The sum over crossed nontrivial zeros `Z_x(t)` in `(4.4)`, counting multiplicities and
including both positive and negative ordinates. -/
noncomputable def zeroResidueZ (W : ℝ → ℝ) (x t : ℝ) : ℂ :=
  ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1},
    (RiemannZeta.zetaZeroOrder ρ.1 : ℂ) * (x : ℂ) ^ (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I) *
      mellinTransform (fun u ↦ (W u : ℂ)) (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I)

/-- Definitional unfolding of `zeroResidueZ`. -/
theorem zeroResidueZ_def (W : ℝ → ℝ) (x t : ℝ) :
    zeroResidueZ W x t =
      ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1},
        (RiemannZeta.zetaZeroOrder ρ.1 : ℂ) * (x : ℂ) ^ (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I) *
          mellinTransform (fun u ↦ (W u : ℂ)) (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I) := rfl

/-- The Mellin transform `G(s) = \int_0^\infty g(v) v^{s - 1} dv` of the test weight `g` in
`(4.9)`. -/
noncomputable def weightMellinG (g : ℝ → ℝ) (s : ℂ) : ℂ :=
  mellinTransform (fun v ↦ (g v : ℂ)) s

/-- Definitional unfolding of `weightMellinG`. -/
theorem weightMellinG_def (g : ℝ → ℝ) (s : ℂ) :
    weightMellinG g s = mellinTransform (fun v ↦ (g v : ℂ)) s := rfl

/-! ### Smooth Compact Mellin Transform: Analyticity, Decay, and Inversion -/

private lemma mellinTransform_eq_mellin (f : ℝ → ℂ) (s : ℂ) :
    mellinTransform f s = mellin f s := by
  rw [mellinTransform_def, mellin]; congr 1 with u; rw [smul_eq_mul, mul_comm]

private lemma kappa_lt_two {h : ℕ} (hh : 1 ≤ h) : kappa h < 2 := by
  rw [kappa_def]
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh
  have : 1 / (25 * (h : ℝ)) ≤ 1 / 25 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

private lemma smoothCompact_eq_zero_outside_Ioo {h : ℕ} {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) {u : ℝ} (hu : u ≤ 1 ∨ kappa h ≤ u) : W u = 0 := by
  obtain ⟨_, _, hsupp⟩ := hW
  by_contra hne
  have hmem : u ∈ tsupport W := subset_tsupport W (Function.mem_support.mpr hne)
  have hioo := hsupp hmem
  rcases hu with h1 | h2 <;> linarith [hioo.1, hioo.2]

private lemma iteratedDeriv_eq_zero_of_eventuallyEq_zero {W : ℝ → ℝ} {v : ℝ}
    (hW0 : W =ᶠ[𝓝 v] 0) (k : ℕ) : iteratedDeriv k W =ᶠ[𝓝 v] 0 := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hW0
  | succ k ih =>
    rw [iteratedDeriv_succ]
    filter_upwards [ih.deriv] with x hx; simpa using hx

private lemma iteratedDeriv_smoothCompact_eq_zero_outside {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) (k : ℕ) {u : ℝ} (hu : u ≤ 1 ∨ 2 ≤ u) :
    iteratedDeriv k W u = 0 := by
  have hnot : u ∉ tsupport W := by
    intro hm
    have hioo := hW.2.2 hm
    rcases hu with h1 | h2
    · linarith [hioo.1]
    · linarith [hioo.2, kappa_lt_two hh]
  exact (iteratedDeriv_eq_zero_of_eventuallyEq_zero
    (notMem_tsupport_iff_eventuallyEq.mp hnot) k).eq_of_nhds

private lemma mellinTransform_smoothCompact_eq_intervalIntegral {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) (s : ℂ) :
    mellinTransform (fun u ↦ (W u : ℂ)) s =
      ∫ u in (1 : ℝ)..2, (W u : ℂ) * (u : ℂ) ^ (s - 1) := by
  rw [mellinTransform_def, intervalIntegral.integral_of_le (by norm_num),
    ← MeasureTheory.integral_indicator (measurableSet_Ioi (α := ℝ)),
    ← MeasureTheory.integral_indicator (measurableSet_Ioc (α := ℝ))]
  congr 1; ext u
  by_cases hu : u ∈ Set.Ioc (1 : ℝ) 2
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith [(Set.mem_Ioc.mp hu).1])),
      Set.indicator_of_mem hu]
  · rw [Set.indicator_of_notMem hu]
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
    have hWu : W u = 0 := smoothCompact_eq_zero_outside_Ioo hW (hu.imp_right fun h2 ↦
      (kappa_lt_two hh).le.trans h2.le)
    simp [hWu]

/-- The Mellin transform of `W ∈ C_c^∞((1, κ_h))` is entire on `ℂ`. -/
theorem mellinTransform_smoothCompact_differentiable {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) :
    Differentiable ℂ (mellinTransform (fun u ↦ (W u : ℂ))) := by
  intro s₀
  have heq : mellinTransform (fun u ↦ (W u : ℂ)) =
      fun s ↦ ∫ u in (1 : ℝ)..2, (W u : ℂ) * (u : ℂ) ^ (s - 1) := by
    ext s; exact mellinTransform_smoothCompact_eq_intervalIntegral hh hW s
  rw [heq]
  have hF_cont : ContinuousOn
      (Function.uncurry fun z : ℂ ↦ fun u : ℝ ↦ (W u : ℂ) * (u : ℂ) ^ (z - 1))
      (Set.univ ×ˢ uIcc (1 : ℝ) 2) := by
    refine (Complex.continuous_ofReal.comp
      (hW.1.continuous.comp continuous_snd)).continuousOn.mul ?_
    refine ContinuousOn.cpow (continuous_ofReal.comp continuous_snd).continuousOn
      (continuous_fst.sub continuous_const).continuousOn ?_
    intro p hp; rw [Set.uIcc_of_le (by norm_num)] at hp
    exact Or.inl (by simp; linarith [hp.2.1])
  have hF_deriv : ∀ z ∈ (Set.univ : Set ℂ), ∀ u ∈ uIcc (1 : ℝ) 2,
      HasDerivAt (fun w : ℂ ↦ (W u : ℂ) * (u : ℂ) ^ (w - 1))
        ((W u : ℂ) * ((u : ℂ) ^ (z - 1) * Complex.log (u : ℂ))) z := by
    intro z _ u hu
    rw [Set.uIcc_of_le (by norm_num)] at hu
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hu.1])
    have hd := (((hasDerivAt_id z).sub_const (1 : ℂ)).const_cpow (Or.inl hu0)).const_mul (W u : ℂ)
    simpa only [id_eq, mul_one] using hd
  have hF'_base : ContinuousOn
      (fun p : ℂ × ℝ ↦ (W p.2 : ℂ) * ((p.2 : ℂ) ^ (p.1 - 1) * Complex.log (p.2 : ℂ)))
      (Set.univ ×ˢ uIcc (1 : ℝ) 2) := by
    refine (Complex.continuous_ofReal.comp
      (hW.1.continuous.comp continuous_snd)).continuousOn.mul (ContinuousOn.mul ?_ ?_)
    · refine ContinuousOn.cpow (continuous_ofReal.comp continuous_snd).continuousOn
        (continuous_fst.sub continuous_const).continuousOn ?_
      intro p hp; rw [Set.uIcc_of_le (by norm_num)] at hp
      exact Or.inl (by simp; linarith [hp.2.1])
    · refine ContinuousOn.clog (continuous_ofReal.comp continuous_snd).continuousOn ?_
      intro p hp; rw [Set.uIcc_of_le (by norm_num)] at hp
      exact Or.inl (by simp; linarith [hp.2.1])
  have hfderiv : ContinuousOn
      (fun p : ℂ × ℝ ↦ fderiv ℂ (fun w ↦ (W p.2 : ℂ) * (p.2 : ℂ) ^ (w - 1)) p.1)
      (Set.univ ×ˢ uIcc (1 : ℝ) 2) :=
    (hF'_base.smul (continuousOn_const (c := ContinuousLinearMap.id ℂ ℂ))).congr fun p hp ↦ by
      rw [(hF_deriv p.1 (Set.mem_univ _) p.2 hp.2).hasFDerivAt.fderiv]; ext; simp
  have hd := (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (isOpen_univ.mem_nhds (Set.mem_univ s₀)) hF_cont
    (fun u hu z _ ↦ (hF_deriv z (Set.mem_univ _) u hu).differentiableAt.differentiableWithinAt)
    hfderiv).hasDerivAt
  exact hd.differentiableAt

private lemma smoothCompact_ibp_step {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) (k : ℕ) (s : ℂ) :
    (s + (k : ℂ)) *
        ∫ u in (1 : ℝ)..2, ((iteratedDeriv k W u : ℝ) : ℂ) * (u : ℂ) ^ (s + (k : ℂ) - 1) =
      -∫ u in (1 : ℝ)..2, ((iteratedDeriv (k + 1) W u : ℝ) : ℂ) * (u : ℂ) ^ (s + (k : ℂ)) := by
  have h1 : iteratedDeriv k W 1 = 0 :=
    iteratedDeriv_smoothCompact_eq_zero_outside hh hW k (Or.inl le_rfl)
  have h2 : iteratedDeriv k W 2 = 0 :=
    iteratedDeriv_smoothCompact_eq_zero_outside hh hW k (Or.inr le_rfl)
  have hu_deriv : ∀ u ∈ uIcc (1 : ℝ) 2,
      HasDerivAt (fun x : ℝ ↦ ((iteratedDeriv k W x : ℝ) : ℂ))
        ((iteratedDeriv (k + 1) W u : ℝ) : ℂ) u := by
    intro u _
    rw [iteratedDeriv_succ]
    have hd_real : HasDerivAt (iteratedDeriv k W) (deriv (iteratedDeriv k W) u) u :=
      ((hW.1.of_le (by simp)).differentiable_iteratedDeriv k
        (Nat.cast_lt.mpr (Nat.lt_succ_self k)) u).hasDerivAt
    exact hd_real.ofReal_comp
  have hv_deriv : ∀ u ∈ uIcc (1 : ℝ) 2,
      HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (s + (k : ℂ)))
        ((s + (k : ℂ)) * (u : ℂ) ^ (s + (k : ℂ) - 1)) u := by
    intro u hu; rw [Set.uIcc_of_le (by norm_num)] at hu
    have hof : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) u := by
      simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id u).ofReal_comp
    have hcp : HasDerivAt (fun z : ℂ ↦ z ^ (s + (k : ℂ)))
        ((s + (k : ℂ)) * (u : ℂ) ^ (s + (k : ℂ) - 1)) (u : ℂ) := by
      simpa using (hasDerivAt_id (u : ℂ)).cpow_const (Or.inl (by simp; linarith [hu.1]))
    convert hcp.comp u hof using 1 <;> [rfl; ring]
  have hu_int :
      IntervalIntegrable (fun u : ℝ ↦ ((iteratedDeriv (k + 1) W u : ℝ) : ℂ)) volume 1 2 :=
    (Complex.continuous_ofReal.comp
      (hW.1.continuous_iteratedDeriv (k + 1) (by simp))).intervalIntegrable 1 2
  have hv_int :
      IntervalIntegrable (fun u : ℝ ↦ (s + (k : ℂ)) * (u : ℂ) ^ (s + (k : ℂ) - 1)) volume 1 2 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      (ContinuousOn.mul continuousOn_const ?_)
    refine ContinuousOn.cpow_const continuous_ofReal.continuousOn ?_
    intro u hu; exact Or.inl (by simp; linarith [hu.1])
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu_int hv_int
  simp only [h1, h2, Complex.ofReal_zero, zero_mul, sub_zero] at hibp
  rw [← intervalIntegral.integral_const_mul]
  have hl : (fun u : ℝ ↦ (s + (k : ℂ)) *
      (((iteratedDeriv k W u : ℝ) : ℂ) * (u : ℂ) ^ (s + (k : ℂ) - 1))) =
      fun u : ℝ ↦
        ((iteratedDeriv k W u : ℝ) : ℂ) * ((s + (k : ℂ)) * (u : ℂ) ^ (s + (k : ℂ) - 1)) := by
    ext u; ring
  rw [hl, hibp, zero_sub, ← intervalIntegral.integral_neg]

private lemma smoothCompact_ibp_iter {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) (N : ℕ) (s : ℂ) :
    (∏ k ∈ Finset.range N, (s + (k : ℂ))) *
        mellinTransform (fun u ↦ (W u : ℂ)) s =
      (-1 : ℂ) ^ N *
        ∫ u in (1 : ℝ)..2, ((iteratedDeriv N W u : ℝ) : ℂ) * (u : ℂ) ^ (s + (N : ℂ) - 1) := by
  induction N with
  | zero =>
    simp [mellinTransform_smoothCompact_eq_intervalIntegral hh hW]
  | succ N ih =>
    rw [Finset.prod_range_succ, mul_assoc, mul_left_comm, ih]
    have hstep := smoothCompact_ibp_step hh hW N s
    rw [show s + ((N + 1 : ℕ) : ℂ) - 1 = s + (N : ℂ) by push_cast; ring]
    calc (s + (N : ℂ)) * ((-1 : ℂ) ^ N *
          ∫ u in (1 : ℝ)..2, ((iteratedDeriv N W u : ℝ) : ℂ) * (u : ℂ) ^ (s + (N : ℂ) - 1))
        = (-1 : ℂ) ^ N * ((s + (N : ℂ)) *
            ∫ u in (1 : ℝ)..2,
              ((iteratedDeriv N W u : ℝ) : ℂ) * (u : ℂ) ^ (s + (N : ℂ) - 1)) := by ring
      _ = (-1 : ℂ) ^ N * (-∫ u in (1 : ℝ)..2,
            ((iteratedDeriv (N + 1) W u : ℝ) : ℂ) * (u : ℂ) ^ (s + (N : ℂ))) := by rw [hstep]
      _ = (-1 : ℂ) ^ (N + 1) * ∫ u in (1 : ℝ)..2,
            ((iteratedDeriv (N + 1) W u : ℝ) : ℂ) * (u : ℂ) ^ (s + (N : ℂ)) := by
            rw [pow_succ]; ring

/-- Rapid vertical decay of the Mellin transform of `W ∈ C_c^∞((1, κ_h))` on every strip
`a ≤ Re s ≤ b`. -/
theorem mellinTransform_smoothCompact_rapid_decay {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) (a b : ℝ) (N : ℕ) :
    ∃ C > 0, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      |s.im| ^ N * ‖mellinTransform (fun u ↦ (W u : ℂ)) s‖ ≤ C := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (hW.1.continuous_iteratedDeriv N (by simp)).norm.continuousOn
  let M : ℝ := max 1 M₀
  let B : ℝ := max (2 ^ (b + (N : ℝ) - 1)) 1
  refine ⟨M * B + 1, by positivity, fun s hsa hsb ↦ ?_⟩
  have hprod_ge : |s.im| ^ N ≤ ‖∏ k ∈ Finset.range N, (s + (k : ℂ))‖ := by
    rw [norm_prod]
    calc |s.im| ^ N = ∏ _k ∈ Finset.range N, |s.im| := by simp
      _ ≤ ∏ k ∈ Finset.range N, ‖s + (k : ℂ)‖ := by
          gcongr with k _
          simpa using Complex.abs_im_le_norm (s + (k : ℂ))
  have hibp := congrArg norm (smoothCompact_ibp_iter hh hW N s)
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hibp
  have hint_le :
      ‖∫ u in (1 : ℝ)..2, ((iteratedDeriv N W u : ℝ) : ℂ) * (u : ℂ) ^ (s + (N : ℂ) - 1)‖ ≤
        M * B := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * B) fun u hu ↦ ?_).trans
      (by rw [abs_of_nonneg (by norm_num)]; linarith)
    rw [Set.uIoc_of_le (by norm_num)] at hu
    have hu1 : 1 ≤ u := hu.1.le
    have hu2 : u ≤ 2 := hu.2
    rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    have hW_bd : ‖iteratedDeriv N W u‖ ≤ M :=
      (by simpa using hM₀ u ⟨hu1, hu2⟩ : ‖iteratedDeriv N W u‖ ≤ M₀).trans (le_max_right 1 M₀)
    have hre_le : (s + (N : ℂ) - 1).re ≤ b + (N : ℝ) - 1 := by simp; linarith
    have hu_pow : u ^ (s + (N : ℂ) - 1).re ≤ B := by
      rcases le_or_gt 0 (b + (N : ℝ) - 1) with hexp | hexp
      · exact ((Real.rpow_le_rpow_of_exponent_le hu1 hre_le).trans
          (Real.rpow_le_rpow (by linarith) hu2 hexp)).trans (le_max_left _ _)
      · exact ((Real.rpow_le_rpow_of_exponent_le hu1 hre_le).trans
          (Real.rpow_le_one_of_one_le_of_nonpos hu1 hexp.le)).trans (le_max_right _ _)
    exact mul_le_mul hW_bd hu_pow (Real.rpow_nonneg (by linarith) _) (by positivity)
  calc |s.im| ^ N * ‖mellinTransform (fun u ↦ (W u : ℂ)) s‖
      ≤ ‖∏ k ∈ Finset.range N, (s + (k : ℂ))‖ * ‖mellinTransform (fun u ↦ (W u : ℂ)) s‖ :=
        mul_le_mul_of_nonneg_right hprod_ge (norm_nonneg _)
    _ ≤ M * B := by linarith
    _ ≤ M * B + 1 := by linarith

/-- Rapid vertical decay in the `(1 + |s.im|)^(-M)` form on every closed vertical strip
`a ≤ Re s ≤ b`. -/
theorem mellinTransform_smoothCompact_rpow_decay {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) (a b M : ℝ) :
    ∃ C > 0, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖mellinTransform (fun u ↦ (W u : ℂ)) s‖ ≤ C * (1 + |s.im|) ^ (-M) := by
  let N : ℕ := Nat.ceil (max M 0)
  obtain ⟨C₀, hC₀, hdec₀⟩ := mellinTransform_smoothCompact_rapid_decay hh hW a b 0
  obtain ⟨CN, hCN, hdecN⟩ := mellinTransform_smoothCompact_rapid_decay hh hW a b N
  let C : ℝ := (2 : ℝ) ^ N * (C₀ + CN)
  refine ⟨C, by positivity, fun s hsa hsb ↦ ?_⟩
  have h1 : (1 + |s.im|) ^ M ≤ (1 + |s.im|) ^ (N : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im])
      ((le_max_left M 0).trans (Nat.le_ceil _))
  have h2 : (1 + |s.im|) ^ (N : ℝ) ≤ (2 : ℝ) ^ N * (1 + |s.im| ^ N) := by
    rw [Real.rpow_natCast]
    rcases le_or_gt |s.im| 1 with him | him
    · have := pow_le_pow_left₀ (by linarith [abs_nonneg s.im]) (by linarith : 1 + |s.im| ≤ 2) N
      nlinarith [pow_nonneg (abs_nonneg s.im) N, pow_pos (by norm_num : (0 : ℝ) < 2) N]
    · have := pow_le_pow_left₀ (by linarith [abs_nonneg s.im])
        (by linarith : 1 + |s.im| ≤ 2 * |s.im|) N
      rw [mul_pow] at this; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
  have h0 := hdec₀ s hsa hsb; simp only [pow_zero, one_mul] at h0
  have hN := hdecN s hsa hsb
  have hprod_le : (1 + |s.im|) ^ M * ‖mellinTransform (fun u ↦ (W u : ℂ)) s‖ ≤ C := by
    calc (1 + |s.im|) ^ M * ‖mellinTransform (fun u ↦ (W u : ℂ)) s‖
        ≤ ((2 : ℝ) ^ N * (1 + |s.im| ^ N)) * ‖mellinTransform (fun u ↦ (W u : ℂ)) s‖ :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)
      _ = (2 : ℝ) ^ N * (‖mellinTransform (fun u ↦ (W u : ℂ)) s‖ +
            |s.im| ^ N * ‖mellinTransform (fun u ↦ (W u : ℂ)) s‖) := by ring
      _ ≤ (2 : ℝ) ^ N * (C₀ + CN) := by gcongr
  rw [Real.rpow_neg (by linarith [abs_nonneg s.im]), ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (by linarith [abs_nonneg s.im]) M), mul_comm]
  exact hprod_le

/-- Mellin inversion on any vertical line `Re s = σ` for `W ∈ C_c^∞((1, κ_h))`. -/
theorem mellinTransform_smoothCompact_inversion {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) (σ y : ℝ) (hy : 0 < y) :
    (1 / (2 * (Real.pi : ℂ))) *
        ∫ u : ℝ, (y : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * Complex.I)) *
          mellinTransform (fun v ↦ (W v : ℂ)) ((σ : ℂ) + (u : ℂ) * Complex.I) =
      (W y : ℂ) := by
  have hconv : MellinConvergent (fun v : ℝ ↦ (W v : ℂ)) σ := by
    rw [MellinConvergent]
    have hcont_on :
        ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ ((σ : ℂ) - 1) * (W u : ℂ)) (Set.Icc 1 2) := by
      refine ContinuousOn.mul ?_
        (Complex.continuous_ofReal.comp hW.1.continuous).continuousOn
      refine ContinuousOn.cpow_const continuous_ofReal.continuousOn ?_
      intro u hu; exact Or.inl (by simp; linarith [hu.1])
    have hint_ioc :
        IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ ((σ : ℂ) - 1) * (W u : ℂ)) (Set.Ioc 1 2) :=
      hcont_on.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hint_ind :
        IntegrableOn ((Set.Ioc (1 : ℝ) 2).indicator
          (fun u : ℝ ↦ (u : ℂ) ^ ((σ : ℂ) - 1) * (W u : ℂ))) (Set.Ioi 0) :=
      (hint_ioc.integrable_indicator (measurableSet_Ioc (α := ℝ))).integrableOn
    refine hint_ind.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul]
    by_cases hu : u ∈ Set.Ioc (1 : ℝ) 2
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
      have hWu : W u = 0 := smoothCompact_eq_zero_outside_Ioo hW (hu.imp_right fun h2 ↦
        (kappa_lt_two hh).le.trans h2.le)
      simp [hWu]
  have hvert : VerticalIntegrable (mellin (fun v : ℝ ↦ (W v : ℂ))) σ := by
    rw [VerticalIntegrable]
    obtain ⟨C, hC, hdec⟩ := mellinTransform_smoothCompact_rpow_decay hh hW σ σ 2
    refine (integrable_inv_one_add_sq.const_mul (2 * C)).mono
      ((mellinTransform_smoothCompact_differentiable hh hW).continuous.comp
        (by fun_prop : Continuous fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * Complex.I)
        |>.congr fun u ↦ mellinTransform_eq_mellin _ _).aestronglyMeasurable ?_
    filter_upwards with u
    rw [← mellinTransform_eq_mellin, Real.norm_of_nonneg (by positivity)]
    have h1 := hdec ((σ : ℂ) + (u : ℂ) * Complex.I) (by simp) (by simp)
    simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one, add_zero, zero_add] at h1
    have hsq : (1 + u ^ 2) * (1 + |u|) ^ (-2 : ℝ) ≤ 2 := by
      rw [Real.rpow_neg (by linarith [abs_nonneg u]), Real.rpow_two, ← div_eq_mul_inv,
        div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg u, sq_abs u]
    calc ‖mellinTransform (fun v ↦ (W v : ℂ)) ((σ : ℂ) + (u : ℂ) * Complex.I)‖
        ≤ C * (1 + |u|) ^ (-2 : ℝ) := h1
      _ ≤ (2 * C) * (1 + u ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          nlinarith
  have hinv := mellinInv_mellin_eq σ (fun v : ℝ ↦ (W v : ℂ)) hy hconv hvert
    (Complex.continuous_ofReal.comp hW.1.continuous).continuousAt
  rw [mellinInv, Complex.real_smul] at hinv
  push_cast at hinv
  simpa only [smul_eq_mul, mellinTransform_eq_mellin] using hinv

end Papers.arxiv_2610_32672

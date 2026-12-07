module

/- Source paper attribution (adapted work):
   Adapted from: A. I. Komech, E. A. Kopylova, "On single-frequency asymptotics
   for the Maxwell-Bloch equations: pure states", arXiv:2603.17888 (2026-03-30),
   https://arxiv.org/abs/2603.17888v5. Copyright (c) 2026 A. I. Komech and
   E. A. Kopylova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2603_17888.AttractorStability
public import Papers.arxiv_2603_17888.SphereAveraging
public import Papers.arxiv_2603_17888.Stability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2603_17888.InteractionCorrectors

/-!
# Single-Frequency Asymptotics for the Maxwell--Bloch Equations

Formalization of Section 7, Theorem `\label{t1}`, the population-inversion
remark following Theorem `\label{t1}`, and Corollary `\label{cin}` of A. I. Komech and
E. A. Kopylova, *On single-frequency asymptotics for the Maxwell--Bloch equations: pure states*
(`arXiv:2603.17888v5`, 2026-03-30):

1. **Theorem `\label{t1}`(i) (`singleFreq_harmonic_asymptotics`,
   `singleFreq_harmonic_isBigO_mbeSol`)**:
   for resonant frequencies `Ω = ω`, quasiperiodic pumping, and fixed dipole-to-dissipation ratio
   `r = p / γ > 0`, trajectories starting at any harmonic state `X₀` satisfy
   `‖M(t) - e^{-i Ω t} M_r‖ + ‖Q(t) - e^{-i Ω t} Q_r‖ = O(√p)` and
   `|I(t) - I(Q_r)| = O(√p)` uniformly on `[0, p⁻¹]` as `p → 0⁺`.
2. **Theorem `\label{t1}`(ii) (`singleFreq_attractorDomain_asymptotics`,
   `singleFreq_attractorDomain_uniform_asymptotics`)**:
   without requiring positive invariance of a domain of attraction `D ⊆ ℂ × ℂ`, for every initial
   state `X₀` (`X₀.C₁ ≠ 0`) with `(M(0), Q(0)) ∈ D` (and uniformly over any bounded `D` whose
   closure lies in the basin of attraction of a Lyapunov asymptotically stable equilibrium
   `(M_r, Q_r)`), the reduced trajectory and population inversion track the rescaled averaged
   orbit `(M̄(t), Q̄(t))` and `I(Q̄(t))` to `O(√p)` on `[0, p⁻¹]`, with
   `(M̄(t), Q̄(t)) → (M_r, Q_r)` as `t → ∞` and `sup_{t ≥ 0} (‖M̄'(t)‖ + ‖Q̄'(t)‖) = O(p)`.
3. **Theorem `\label{t1}`(iii) (`singleFreq_linearlyStable_asymptotics`,
   `singleFreq_linearlyStable_at_harmonic_asymptotics`)**:
   when the linearization at `(M_r, Q_r)` is Hurwitz stable, trajectories starting sufficiently
   close to a harmonic lift `X_r` avoid the North Pole for all `t ≥ 0` and satisfy the global
   exponentially attracting bound `C * (p + dist X₀ X_r * exp (-p * μ * t))` on `[0, ∞)`,
   specializing at `X₀ = X_r` (`dist X_r X_r = 0`) to uniform-in-time `O(p)` asymptotics.
4. **Corollary `\label{cin}` (`corollary_cin_part1_zeroInv`, `corollary_cin_part1_nonzeroInv`,
   `corollary_cin_part2_zeroInv_attractor`, `corollary_cin_part3_nonzeroPlus`)**:
   explicit instantiation to the zero-inversion states (`\label{sol}`, `c r ≤ ‖A^e‖`, deriving a
   bounded attracting ball `ball (M_±, Q_±) δ₀` and global averaged trajectories from nonlinear
   Lyapunov asymptotic stability) and nonzero-inversion branches `(M_±, Q_±)` (`\label{nz22}`,
   `‖A^e‖ < c r`).

## Main declarations

- `singleFreq_harmonic_asymptotics`, `singleFreq_harmonic_isBigO_mbeSol`.
- `singleFreq_attractorDomain_asymptotics`, `singleFreq_attractorDomain_uniform_asymptotics`.
- `singleFreq_linearlyStable_asymptotics`, `singleFreq_linearlyStable_at_harmonic_asymptotics`.
- `isAsymptoticallyStable_avgResField_nonzeroPlus`, `corollary_cin_part1_zeroInv`,
  `corollary_cin_part1_nonzeroInv`, `corollary_cin_part2_zeroInv_attractor`,
  `corollary_cin_part3_nonzeroPlus`.

## Source correspondence

- Theorem `\label{t1}`(i), `\label{Bt521}`:
  `singleFreq_harmonic_asymptotics`, `singleFreq_harmonic_isBigO_mbeSol`.
- Theorem `\label{t1}`(ii), `\label{bMM}`:
  `singleFreq_attractorDomain_asymptotics`, `singleFreq_attractorDomain_uniform_asymptotics`.
- Theorem `\label{t1}`(iii), `\label{intriateq}`:
  `singleFreq_linearlyStable_asymptotics`, `singleFreq_linearlyStable_at_harmonic_asymptotics`.
- Corollary `\label{cin}`(i)--(iii): `corollary_cin_part1_zeroInv`,
  `corollary_cin_part1_nonzeroInv`, `corollary_cin_part2_zeroInv_attractor`,
  `corollary_cin_part3_nonzeroPlus`.

## Formalization Notes

None (uses the corrected `\label{lam1}` eigenvalue scaling from `Stability` in part (iii)).
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate NNReal

namespace Papers.arxiv_2603_17888

open TauCeti.ComplexProjectiveSpace

/-! ### 1. Population Inversion Bridge and Theorem `\label{t1}`(i) -/

section HarmonicAsymptotics

private lemma popInversion_sub_stereo_le {C₁ C₂ Q_r : ℂ} {t Ω : ℝ}
    (hC : ‖C₁‖ ^ 2 + ‖C₂‖ ^ 2 = 1) (hC₁ : C₁ ≠ 0) :
    |populationInversion C₁ C₂ - popInversionStereo Q_r| ≤
      2 * ‖C₂ / C₁ - rotComplex Ω (-t) Q_r‖ := by
  have heq1 : populationInversion C₁ C₂ = popInversionStereo (C₂ / C₁) := by
    rw [populationInversion_def, popInversionStereo_def]
    have hC₁_sq : 0 < ‖C₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hC₁)
    have hdiv : ‖C₂ / C₁‖ ^ 2 = ‖C₂‖ ^ 2 / ‖C₁‖ ^ 2 := by rw [norm_div, div_pow]
    rw [hdiv]
    have hden : ‖C₂‖ ^ 2 / ‖C₁‖ ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hC₁_sq.ne', hden]
    linear_combination (‖C₂‖ ^ 2 - ‖C₁‖ ^ 2) * hC
  have heq2 : popInversionStereo (rotComplex Ω (-t) Q_r) = popInversionStereo Q_r := by
    rw [popInversionStereo_def, popInversionStereo_def, norm_rotComplex]
  rw [heq1, ← heq2]
  exact abs_popInversionStereo_sub_le (C₂ / C₁) (rotComplex Ω (-t) Q_r)

/-- **Theorem `\label{t1}`(i)**: for resonant `P₀.Ω = P₀.ω`, quasiperiodic
pumping, and fixed `r = p / γ > 0`, any harmonic state `(M_r, Q_r)` satisfies
`‖M(t) - e^{-i Ω t} M_r‖ + ‖Q(t) - e^{-i Ω t} Q_r‖ ≤ C * √p` and
`|I(t) - I(Q_r)| ≤ 2 * C * √p` uniformly on `[0, p⁻¹]` for `0 < p ≤ p₀`. -/
theorem singleFreq_harmonic_asymptotics {P₀ : MBEParams} (hres : P₀.Ω = P₀.ω)
    (pumping : QuasiperiodicPumping P₀.Ω) {r : ℝ} (hr : 0 < r) {M_r Q_r : ℂ}
    (hharm : avgResField (P₀.withRatio 1 r one_pos hr) pumping.resAmp (M_r, Q_r) = 0) :
    ∃ C > (0 : ℝ), ∃ p₀ > (0 : ℝ), ∀ (p : ℝ) (hp : p ∈ Ioc (0 : ℝ) p₀)
      (X₀ : PhasePoint), X₀.C₁ ≠ 0 →
      maxwellComplex P₀ X₀.A X₀.B = M_r → northStereo X₀.2.2 = Q_r →
      ∀ (X : ℝ → AmbientState), IsMBESolution (P₀.withRatio p r hp.1 hr) pumping.eval X →
      X 0 = X₀.toAmbient →
      ∀ t ∈ Icc (0 : ℝ) p⁻¹,
        (X t).2.2.1 ≠ 0 ∧
        ‖maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) M_r‖ +
          ‖(X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) Q_r‖ ≤
          C * Real.sqrt p ∧
        |populationInversion (X t).2.2.1 (X t).2.2.2 - popInversionStereo Q_r| ≤
          2 * C * Real.sqrt p := by
  let B : ℝ := ‖(M_r, Q_r)‖
  obtain ⟨C, hC, p₀, hp₀, htrack⟩ :=
    sphere_avg_track_on_Icc hres pumping hr (norm_nonneg (M_r, Q_r))
  refine ⟨C, hC, p₀, hp₀, fun p hp X₀ hC₁ hM0 hQ0 X hX hX0 t ht ↦ ?_⟩
  have hX₀_mem : (maxwellComplex P₀ X₀.A X₀.B, northStereo X₀.2.2) ∈
      closedBall (0 : ℂ × ℂ) B := by
    rw [hM0, hQ0, mem_closedBall_zero_iff]
  have hderiv : ∀ τ ≥ (0 : ℝ), HasDerivWithinAt (fun _ : ℝ ↦ (M_r, Q_r))
      (p • avgResField (P₀.withRatio 1 r one_pos hr) pumping.resAmp (M_r, Q_r)) (Ici 0) τ :=
    fun τ _ ↦ by rw [hharm, smul_zero]; exact hasDerivWithinAt_const τ (Ici 0) (M_r, Q_r)
  obtain ⟨hC₁_t, hsum⟩ := htrack p hp X₀ hC₁ hX₀_mem X hX hX0 (fun _ ↦ M_r) (fun _ ↦ Q_r)
    (Prod.ext hM0.symm hQ0.symm) (fun _ _ ↦ by rw [mem_closedBall_zero_iff]) hderiv t ht
  refine ⟨hC₁_t, hsum, ?_⟩
  have hI := popInversion_sub_stereo_le (Q_r := Q_r) (t := t) (Ω := P₀.Ω)
    (normSq_C_eq_one_of_isMBESolution hX hX0 ht.1) hC₁_t
  have hQ_le : ‖(X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) Q_r‖ ≤ C * Real.sqrt p := by
    linarith [norm_nonneg (maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) M_r)]
  linarith

/-- `Asymptotics.IsBigO` formulation of Theorem `\label{t1}`(i) as `p → 0⁺` (`𝓝[>] 0`) for the
canonical global Maxwell--Bloch solution starting at `liftNorthPhasePoint P₀ M_r Q_r`. -/
theorem singleFreq_harmonic_isBigO_mbeSol {P₀ : MBEParams} (hres : P₀.Ω = P₀.ω)
    (pumping : QuasiperiodicPumping P₀.Ω) {r : ℝ} (hr : 0 < r) {M_r Q_r : ℂ}
    (hharm : avgResField (P₀.withRatio 1 r one_pos hr) pumping.resAmp (M_r, Q_r) = 0) :
    let X₀ := liftNorthPhasePoint P₀ M_r Q_r
    (fun p : ℝ ↦ if hp : 0 < p then
      sSup ((fun t ↦
        ‖maxwellComplex P₀ (mbeSol (P₀.withRatio p r hp hr) pumping.eval X₀ t).1
            (mbeSol (P₀.withRatio p r hp hr) pumping.eval X₀ t).2.1 -
          rotComplex P₀.Ω (-t) M_r‖ +
        ‖(mbeSol (P₀.withRatio p r hp hr) pumping.eval X₀ t).2.2.2 /
            (mbeSol (P₀.withRatio p r hp hr) pumping.eval X₀ t).2.2.1 -
          rotComplex P₀.Ω (-t) Q_r‖) '' Icc 0 p⁻¹)
      else 0) =O[𝓝[>] (0 : ℝ)] fun p ↦ Real.sqrt p := by
  intro X₀
  obtain ⟨C, _, p₀, hp₀, hasymp⟩ := singleFreq_harmonic_asymptotics hres pumping hr hharm
  have hM0 : maxwellComplex P₀ X₀.A X₀.B = M_r := by
    rw [maxwellComplex_def, liftNorthPhasePoint_A, liftNorthPhasePoint_B,
      mul_div_cancel_left₀ _ P₀.hΩ.ne', mul_comm Complex.I]
    exact Complex.re_add_im M_r
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hp₀] with p hp
  have hp_mem : p ∈ Ioc 0 p₀ := ⟨hp.1, hp.2.le⟩
  rw [dite_eq_left hp.1]
  let P := P₀.withRatio p r hp.1 hr
  let X := mbeSol P pumping.eval X₀
  have hX : IsMBESolution P pumping.eval X :=
    isMBESolution_mbeSol pumping.continuous_eval.continuousOn X₀
  have hX0 : X 0 = X₀.toAmbient := mbeSol_zero P pumping.eval X₀
  have hpt := hasymp p hp_mem X₀ (liftNorthPhasePoint_C₁_ne_zero P₀ M_r Q_r) hM0
    (northStereo_liftNorthPhasePoint P₀ M_r Q_r) X hX hX0
  have h0 : (0 : ℝ) ∈ Icc 0 p⁻¹ := ⟨le_rfl, inv_nonneg.2 hp.1.le⟩
  have hsup_nn : 0 ≤ sSup ((fun t ↦
      ‖maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) M_r‖ +
      ‖(X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) Q_r‖) '' Icc 0 p⁻¹) :=
    le_trans (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (le_csSup ⟨C * Real.sqrt p, by rintro _ ⟨t, ht, rfl⟩; exact (hpt t ht).2.1⟩ ⟨0, h0, rfl⟩)
  rw [Real.norm_of_nonneg hsup_nn, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact csSup_le ⟨_, 0, h0, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact (hpt t ht).2.1)

end HarmonicAsymptotics

/-! ### 2. Theorem `\label{t1}`(ii): Bounded Domain -/

section AttractorDomainAsymptotics

private lemma singleFreq_track_of_bounded_orbits {P₀ : MBEParams} (hres : P₀.Ω = P₀.ω)
    (pumping : QuasiperiodicPumping P₀.Ω) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) {M_r Q_r : ℂ}
    {S : Set (ℂ × ℂ)}
    (horb : ∀ Y₀ ∈ S, ∃ Y₁ : ℝ → ℂ × ℂ, Y₁ 0 = Y₀ ∧
      (∀ τ ≥ (0 : ℝ), Y₁ τ ∈ closedBall (0 : ℂ × ℂ) B) ∧
      (∀ τ ≥ (0 : ℝ), HasDerivWithinAt Y₁
        (avgResField (P₀.withRatio 1 r one_pos hr) pumping.resAmp (Y₁ τ)) (Ici 0) τ) ∧
      Tendsto Y₁ atTop (𝓝 (M_r, Q_r))) :
    ∃ C > (0 : ℝ), ∃ C_vel ≥ (0 : ℝ), ∃ p₀ > (0 : ℝ), ∀ (p : ℝ) (hp : p ∈ Ioc (0 : ℝ) p₀)
      (X₀ : PhasePoint), X₀.C₁ ≠ 0 →
      (maxwellComplex P₀ X₀.A X₀.B, northStereo X₀.2.2) ∈ S →
      ∀ (X : ℝ → AmbientState), IsMBESolution (P₀.withRatio p r hp.1 hr) pumping.eval X →
      X 0 = X₀.toAmbient →
      ∃ Mbar Qbar : ℝ → ℂ,
        (Mbar 0, Qbar 0) = (maxwellComplex P₀ X₀.A X₀.B, northStereo X₀.2.2) ∧
        Tendsto (fun t ↦ (Mbar t, Qbar t)) atTop (𝓝 (M_r, Q_r)) ∧
        (∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun τ ↦ (Mbar τ, Qbar τ))
          (p • avgResField (P₀.withRatio 1 r one_pos hr) pumping.resAmp (Mbar t, Qbar t))
            (Ici 0) t ∧
          ‖(p • avgResField (P₀.withRatio 1 r one_pos hr) pumping.resAmp (Mbar t, Qbar t)).1‖ +
            ‖(p • avgResField (P₀.withRatio 1 r one_pos hr) pumping.resAmp (Mbar t, Qbar t)).2‖ ≤
              C_vel * p) ∧
        ∀ t ∈ Icc (0 : ℝ) p⁻¹,
          (X t).2.2.1 ≠ 0 ∧
          ‖maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) (Mbar t)‖ +
            ‖(X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) (Qbar t)‖ ≤
            C * Real.sqrt p ∧
          |populationInversion (X t).2.2.1 (X t).2.2.2 - popInversionStereo (Qbar t)| ≤
            2 * C * Real.sqrt p := by
  let P₁ := P₀.withRatio 1 r one_pos hr
  obtain ⟨K_lip, hK_lip⟩ := lipschitzOnWith_avgResField P₁ pumping.resAmp hB
  let C_vel : ℝ := 2 * (‖avgResField P₁ pumping.resAmp 0‖ + (K_lip : ℝ) * B)
  have hC_vel : 0 ≤ C_vel := by positivity
  obtain ⟨C, hC, p₀, hp₀, htrack⟩ := sphere_avg_track_on_Icc hres pumping hr hB
  refine ⟨C, hC, C_vel, hC_vel, p₀, hp₀, fun p hp X₀ hC₁ hX₀S X hX hX0 ↦ ?_⟩
  obtain ⟨Y₁, hY₁0, hY₁B, hY₁_deriv, hY₁_lim⟩ :=
    horb (maxwellComplex P₀ X₀.A X₀.B, northStereo X₀.2.2) hX₀S
  let Mbar : ℝ → ℂ := fun t ↦ (Y₁ (p * t)).1
  let Qbar : ℝ → ℂ := fun t ↦ (Y₁ (p * t)).2
  have hbar_eq : (fun t ↦ (Mbar t, Qbar t)) = fun t ↦ Y₁ (p * t) := rfl
  have hX₀_mem : (maxwellComplex P₀ X₀.A X₀.B, northStereo X₀.2.2) ∈ closedBall (0 : ℂ × ℂ) B := by
    rw [← hY₁0]; exact hY₁B 0 le_rfl
  have hbar_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun τ ↦ (Mbar τ, Qbar τ))
      (p • avgResField P₁ pumping.resAmp (Mbar t, Qbar t)) (Ici 0) t := fun t ht ↦ by
    have hpt : 0 ≤ p * t := mul_nonneg hp.1.le ht
    have hlin : HasDerivWithinAt (fun τ : ℝ ↦ p * τ) p (Ici 0) t := by
      simpa using ((hasDerivWithinAt_id t (Ici 0)).const_mul p)
    have hcomp := (hY₁_deriv (p * t) hpt).scomp t hlin (fun _ hτ ↦ mul_nonneg hp.1.le hτ)
    exact hcomp.congr_deriv (by simp [P₁, Mbar, Qbar])
  have hvel_bd : ∀ t ≥ (0 : ℝ),
      ‖(p • avgResField P₁ pumping.resAmp (Mbar t, Qbar t)).1‖ +
        ‖(p • avgResField P₁ pumping.resAmp (Mbar t, Qbar t)).2‖ ≤ C_vel * p := fun t ht ↦ by
    have hmem : Y₁ (p * t) ∈ closedBall (0 : ℂ × ℂ) B := hY₁B (p * t) (mul_nonneg hp.1.le ht)
    have h0_mem : (0 : ℂ × ℂ) ∈ closedBall (0 : ℂ × ℂ) B := mem_closedBall_self hB
    have hlip := hK_lip.dist_le_mul (Y₁ (p * t)) hmem 0 h0_mem
    rw [dist_zero_right, dist_eq_norm] at hlip
    have hnorm_v : ‖avgResField P₁ pumping.resAmp (Y₁ (p * t))‖ ≤
        ‖avgResField P₁ pumping.resAmp 0‖ + (K_lip : ℝ) * B := by
      calc ‖avgResField P₁ pumping.resAmp (Y₁ (p * t))‖
          ≤ ‖avgResField P₁ pumping.resAmp (Y₁ (p * t)) - avgResField P₁ pumping.resAmp 0‖ +
              ‖avgResField P₁ pumping.resAmp 0‖ := by
            simpa using norm_add_le
              (avgResField P₁ pumping.resAmp (Y₁ (p * t)) - avgResField P₁ pumping.resAmp 0)
              (avgResField P₁ pumping.resAmp 0)
        _ ≤ (K_lip : ℝ) * ‖Y₁ (p * t)‖ + ‖avgResField P₁ pumping.resAmp 0‖ := add_le_add_left hlip _
        _ ≤ (K_lip : ℝ) * B + ‖avgResField P₁ pumping.resAmp 0‖ := by
            gcongr; exact mem_closedBall_zero_iff.1 hmem
        _ = ‖avgResField P₁ pumping.resAmp 0‖ + (K_lip : ℝ) * B := by ring
    have h1 : ‖(p • avgResField P₁ pumping.resAmp (Mbar t, Qbar t)).1‖ ≤
        p * (‖avgResField P₁ pumping.resAmp 0‖ + (K_lip : ℝ) * B) := by
      rw [Prod.smul_fst, norm_smul, Real.norm_of_nonneg hp.1.le]
      exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hnorm_v) hp.1.le
    have h2 : ‖(p • avgResField P₁ pumping.resAmp (Mbar t, Qbar t)).2‖ ≤
        p * (‖avgResField P₁ pumping.resAmp 0‖ + (K_lip : ℝ) * B) := by
      rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg hp.1.le]
      exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hnorm_v) hp.1.le
    exact (add_le_add h1 h2).trans_eq (by dsimp [C_vel]; ring)
  refine ⟨Mbar, Qbar, by simp [Mbar, Qbar, hY₁0], ?_,
    fun t ht ↦ ⟨hbar_deriv t ht, hvel_bd t ht⟩, fun t ht ↦ ?_⟩
  · rw [hbar_eq]
    exact hY₁_lim.comp (tendsto_id.const_mul_atTop hp.1)
  · obtain ⟨hC₁_t, hsum⟩ := htrack p hp X₀ hC₁ hX₀_mem X hX hX0 Mbar Qbar
      (by simp [Mbar, Qbar, hY₁0])
      (fun τ hτ ↦ hY₁B (p * τ) (mul_nonneg hp.1.le hτ.1)) hbar_deriv t ht
    refine ⟨hC₁_t, hsum, ?_⟩
    have hI := popInversion_sub_stereo_le (Q_r := Qbar t) (t := t) (Ω := P₀.Ω)
      (normSq_C_eq_one_of_isMBESolution hX hX0 ht.1) hC₁_t
    have hQ_le : ‖(X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) (Qbar t)‖ ≤
        C * Real.sqrt p := by
      linarith [norm_nonneg (maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) (Mbar t))]
    linarith

/-- **Theorem `\label{t1}`(ii)**: if `D ⊆ ℂ × ℂ` lies in the
domain of attraction of `(M_r, Q_r)` for the unscaled averaged equation (without requiring positive
invariance of `D`), then for every initial state `X₀` (`X₀.C₁ ≠ 0`) with `(M(0), Q(0)) ∈ D`,
there exist `C > 0`, `C_vel ≥ 0`, and `p₀ > 0` such that for `0 < p ≤ p₀` the rescaled averaged
orbit `(M̄(t), Q̄(t))` converges to `(M_r, Q_r)` as `t → ∞` with `‖M̄'(t)‖ + ‖Q̄'(t)‖ ≤ C_vel * p`,
and the reduced Maxwell--Bloch trajectory and population inversion track
`(e^{-i Ω t} M̄(t), e^{-i Ω t} Q̄(t))` and `popInversionStereo (Q̄(t))` to `O(√p)` on `[0, p⁻¹]`. -/
theorem singleFreq_attractorDomain_asymptotics {P₀ : MBEParams} (hres : P₀.Ω = P₀.ω)
    (pumping : QuasiperiodicPumping P₀.Ω) {r : ℝ} (hr : 0 < r) {M_r Q_r : ℂ}
    {D : Set (ℂ × ℂ)}
    (hattr : ∀ Y₀ ∈ D, ∃ Y₁ : ℝ → ℂ × ℂ, Y₁ 0 = Y₀ ∧
      (∀ τ ≥ (0 : ℝ), HasDerivWithinAt Y₁
        (avgResField (P₀.withRatio 1 r one_pos hr) pumping.resAmp (Y₁ τ)) (Ici 0) τ) ∧
      Tendsto Y₁ atTop (𝓝 (M_r, Q_r)))
    {X₀ : PhasePoint} (hC₁ : X₀.C₁ ≠ 0)
    (hX₀D : (maxwellComplex P₀ X₀.A X₀.B, northStereo X₀.2.2) ∈ D) :
    ∃ C > (0 : ℝ), ∃ C_vel ≥ (0 : ℝ), ∃ p₀ > (0 : ℝ), ∀ (p : ℝ) (hp : p ∈ Ioc (0 : ℝ) p₀)
      (X : ℝ → AmbientState), IsMBESolution (P₀.withRatio p r hp.1 hr) pumping.eval X →
      X 0 = X₀.toAmbient →
      ∃ Mbar Qbar : ℝ → ℂ,
        (Mbar 0, Qbar 0) = (maxwellComplex P₀ X₀.A X₀.B, northStereo X₀.2.2) ∧
        Tendsto (fun t ↦ (Mbar t, Qbar t)) atTop (𝓝 (M_r, Q_r)) ∧
        (∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun τ ↦ (Mbar τ, Qbar τ))
          (p • avgResField (P₀.withRatio 1 r one_pos hr) pumping.resAmp (Mbar t, Qbar t))
            (Ici 0) t ∧
          ‖(p • avgResField (P₀.withRatio 1 r one_pos hr) pumping.resAmp (Mbar t, Qbar t)).1‖ +
            ‖(p • avgResField (P₀.withRatio 1 r one_pos hr) pumping.resAmp (Mbar t, Qbar t)).2‖ ≤
              C_vel * p) ∧
        ∀ t ∈ Icc (0 : ℝ) p⁻¹,
          (X t).2.2.1 ≠ 0 ∧
          ‖maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) (Mbar t)‖ +
            ‖(X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) (Qbar t)‖ ≤
            C * Real.sqrt p ∧
          |populationInversion (X t).2.2.1 (X t).2.2.2 - popInversionStereo (Qbar t)| ≤
            2 * C * Real.sqrt p := by
  let Y₀ : ℂ × ℂ := (maxwellComplex P₀ X₀.A X₀.B, northStereo X₀.2.2)
  obtain ⟨Y₁, hY₁0, hY₁_deriv, hY₁_lim⟩ := hattr Y₀ hX₀D
  obtain ⟨B, hB, hY₁B⟩ :=
    bounded_of_continuousOn_tendsto (fun τ hτ ↦ (hY₁_deriv τ hτ).continuousWithinAt) hY₁_lim
  obtain ⟨C, hC, C_vel, hC_vel, p₀, hp₀, htrack⟩ :=
    singleFreq_track_of_bounded_orbits hres pumping hr hB (S := {Y₀})
      (fun Z hZ ↦ by
        rw [mem_singleton_iff.1 hZ]
        exact ⟨Y₁, hY₁0, hY₁B, hY₁_deriv, hY₁_lim⟩)
  exact ⟨C, hC, C_vel, hC_vel, p₀, hp₀, fun p hp X hX hX0 ↦
    htrack p hp X₀ hC₁ (mem_singleton Y₀) X hX hX0⟩

/-- **Uniform Theorem `\label{t1}`(ii) on bounded subsets of the basin of attraction**: if
`(M_r, Q_r)` is Lyapunov asymptotically stable for `avgResField` and `D ⊆ ℂ × ℂ` is a bounded set
whose closure lies in the domain of attraction of `(M_r, Q_r)` (without requiring positive
invariance of `D`), then uniform constants `C > 0`, `C_vel ≥ 0`, and `p₀ > 0` hold across all
initial states `X₀` (`X₀.C₁ ≠ 0`) with `(M(0), Q(0)) ∈ D`. -/
theorem singleFreq_attractorDomain_uniform_asymptotics {P₀ : MBEParams} (hres : P₀.Ω = P₀.ω)
    (pumping : QuasiperiodicPumping P₀.Ω) {r : ℝ} (hr : 0 < r) {M_r Q_r : ℂ}
    (hasymp : IsAsymptoticallyStable
      (avgResField (P₀.withRatio 1 r one_pos hr) pumping.resAmp) (M_r, Q_r))
    {D : Set (ℂ × ℂ)} (hD : Bornology.IsBounded D)
    (hattr : ∀ Y₀ ∈ closure D, ∃ Y₁ : ℝ → ℂ × ℂ, Y₁ 0 = Y₀ ∧
      (∀ τ ≥ (0 : ℝ), HasDerivWithinAt Y₁
        (avgResField (P₀.withRatio 1 r one_pos hr) pumping.resAmp (Y₁ τ)) (Ici 0) τ) ∧
      Tendsto Y₁ atTop (𝓝 (M_r, Q_r))) :
    ∃ C > (0 : ℝ), ∃ C_vel ≥ (0 : ℝ), ∃ p₀ > (0 : ℝ), ∀ (p : ℝ) (hp : p ∈ Ioc (0 : ℝ) p₀)
      (X₀ : PhasePoint), X₀.C₁ ≠ 0 →
      (maxwellComplex P₀ X₀.A X₀.B, northStereo X₀.2.2) ∈ D →
      ∀ (X : ℝ → AmbientState), IsMBESolution (P₀.withRatio p r hp.1 hr) pumping.eval X →
      X 0 = X₀.toAmbient →
      ∃ Mbar Qbar : ℝ → ℂ,
        (Mbar 0, Qbar 0) = (maxwellComplex P₀ X₀.A X₀.B, northStereo X₀.2.2) ∧
        Tendsto (fun t ↦ (Mbar t, Qbar t)) atTop (𝓝 (M_r, Q_r)) ∧
        (∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun τ ↦ (Mbar τ, Qbar τ))
          (p • avgResField (P₀.withRatio 1 r one_pos hr) pumping.resAmp (Mbar t, Qbar t))
            (Ici 0) t ∧
          ‖(p • avgResField (P₀.withRatio 1 r one_pos hr) pumping.resAmp (Mbar t, Qbar t)).1‖ +
            ‖(p • avgResField (P₀.withRatio 1 r one_pos hr) pumping.resAmp (Mbar t, Qbar t)).2‖ ≤
              C_vel * p) ∧
        ∀ t ∈ Icc (0 : ℝ) p⁻¹,
          (X t).2.2.1 ≠ 0 ∧
          ‖maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) (Mbar t)‖ +
            ‖(X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) (Qbar t)‖ ≤
            C * Real.sqrt p ∧
          |populationInversion (X t).2.2.1 (X t).2.2.2 - popInversionStereo (Qbar t)| ≤
            2 * C * Real.sqrt p := by
  obtain ⟨B, hB, horb_cl⟩ :=
    uniform_bound_on_compact_of_isAsymptoticallyStable hasymp hD.isCompact_closure hattr
  exact singleFreq_track_of_bounded_orbits hres pumping hr hB (S := D)
    (fun Y₀ hY₀ ↦ horb_cl Y₀ (subset_closure hY₀))

end AttractorDomainAsymptotics

/-! ### 3. Theorem `\label{t1}`(iii): Linearly Stable States -/

section LinearlyStableAsymptotics

private lemma eckhaus_northInt_exp_attracting {P₀ : MBEParams} (hres : P₀.Ω = P₀.ω)
    (pumping : QuasiperiodicPumping P₀.Ω) {r : ℝ} (hr : 0 < r) {M_r Q_r : ℂ}
    (hharm : avgResField (P₀.withRatio 1 r one_pos hr) pumping.resAmp (M_r, Q_r) = 0)
    (hstab : (avgResFDeriv (P₀.withRatio 1 r one_pos hr) pumping.resAmp M_r Q_r).IsHurwitzStable) :
    let P₁ := P₀.withRatio 1 r one_pos hr
    ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ ε₀ > (0 : ℝ), ∃ μ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ p ∈ Ioc (0 : ℝ) ε₀, ∀ y : ℝ → ℂ × ℂ, ContinuousOn y (Ici 0) →
        (∀ t ≥ (0 : ℝ), y t ∈ closedBall (M_r, Q_r) 1 →
          HasDerivWithinAt y (p • northIntField P₁ pumping.eval t (y t)) (Ici 0) t) →
        ‖y 0 - (M_r, Q_r)‖ < δ₀ →
        ∀ t ≥ (0 : ℝ), y t ∈ ball (M_r, Q_r) 1 ∧
          ‖y t - (M_r, Q_r)‖ ≤ C * (p + ‖y 0 - (M_r, Q_r)‖ * Real.exp (-p * μ * t)) := by
  intro P₁
  let R : ℝ := ‖(M_r, Q_r)‖ + 1
  have hR : 0 ≤ R := by positivity
  have hsub : closedBall (M_r, Q_r) 1 ⊆ closedBall (0 : ℂ × ℂ) R := fun Y hY ↦ by
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hY
    calc ‖Y‖ = ‖(M_r, Q_r) + (Y - (M_r, Q_r))‖ := by congr 1; abel
      _ ≤ ‖(M_r, Q_r)‖ + ‖Y - (M_r, Q_r)‖ := norm_add_le _ _
      _ ≤ ‖(M_r, Q_r)‖ + 1 := add_le_add le_rfl hY
  obtain ⟨L_vbar, hL_vbar⟩ := lipschitzOnWith_avgResField P₁ pumping.resAmp hR
  obtain ⟨⟨M₀, hM₀, hU_bdd⟩, ⟨M₁, hM₁, hDU_bdd⟩⟩ :=
    exists_bounds_intNorthCorrector (P := P₁) pumping R
  obtain ⟨M_A, hM_A, hA_bd⟩ := pumping.bounded_eval
  obtain ⟨K_v, hK_v⟩ := lipschitzOnWith_northIntField P₁ hA_bd hM_A hR
  let M_v : ℝ := ‖avgResField P₁ pumping.resAmp 0‖ +
    ∑ i, (‖intNorthTrigA P₁ pumping i 0‖ + ‖intNorthTrigB P₁ pumping i 0‖) + (K_v : ℝ) * R
  have hv_bdd : ∀ t ≥ (0 : ℝ), ∀ Y ∈ closedBall (M_r, Q_r) 1,
      ‖northIntField P₁ pumping.eval t Y‖ ≤ M_v := fun t _ Y hY ↦ by
    have hY0 := hsub hY
    have h0 : (0 : ℂ × ℂ) ∈ closedBall (0 : ℂ × ℂ) R := mem_closedBall_self hR
    have hlip := (hK_v t).dist_le_mul Y hY0 0 h0
    rw [dist_zero_right, dist_eq_norm] at hlip
    have hv0 : ‖northIntField P₁ pumping.eval t 0‖ ≤
        ‖avgResField P₁ pumping.resAmp 0‖ +
          ∑ i, (‖intNorthTrigA P₁ pumping i 0‖ + ‖intNorthTrigB P₁ pumping i 0‖) := by
      have hdec := northIntField_sub_avgResField_eq_trigSum (P := P₁) hres pumping t 0
      rw [show northIntField P₁ pumping.eval t 0 = avgResField P₁ pumping.resAmp 0 +
          ∑ i, (Real.cos (intTrigFreq P₁.Ω pumping.freqs i * t) • intNorthTrigA P₁ pumping i 0 +
            Real.sin (intTrigFreq P₁.Ω pumping.freqs i * t) • intNorthTrigB P₁ pumping i 0) by
          rw [← hdec]; abel]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
      refine Finset.sum_le_sum fun i _ ↦ (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
    have htri : ‖northIntField P₁ pumping.eval t Y‖ ≤
        ‖northIntField P₁ pumping.eval t Y - northIntField P₁ pumping.eval t 0‖ +
          ‖northIntField P₁ pumping.eval t 0‖ := by
      simpa using norm_add_le
        (northIntField P₁ pumping.eval t Y - northIntField P₁ pumping.eval t 0)
        (northIntField P₁ pumping.eval t 0)
    have hYR : ‖Y‖ ≤ R := mem_closedBall_zero_iff.1 hY0
    dsimp [M_v]; nlinarith [show (0 : ℝ) ≤ K_v from K_v.2]
  have hMv_nn : 0 ≤ M_v := by dsimp [M_v]; positivity
  exact ODE.exists_exp_attracting_averaging_of_isHurwitzStable (E := ℂ × ℂ)
    zero_lt_one hM₀ hM₁ hMv_nn (show 0 ≤ (L_vbar : ℝ) from L_vbar.2) hharm
    (hasFDerivAt_avgResField P₁ pumping.resAmp M_r Q_r) hstab
    (fun x hx z hz ↦ by
      have hlip := hL_vbar.dist_le_mul x (hsub hx) z (hsub hz)
      simpa only [dist_eq_norm, P₁] using hlip)
    (fun t _ Y hY ↦ hU_bdd t Y (hsub hY)) hv_bdd
    (fun t _ Y hY ↦ hDU_bdd t Y (hsub hY))
    (fun t _ Y _ ↦ hasFDerivAt_uncurry_intNorthCorrector (P := P₁) hres pumping t Y)

private lemma global_northInt_of_no_pole {P₀ : MBEParams} (_hres : P₀.Ω = P₀.ω)
    (pumping : QuasiperiodicPumping P₀.Ω) {r p : ℝ} (hp : 0 < p) (hr : 0 < r)
    {X₀ : PhasePoint} {X : ℝ → AmbientState}
    (hX : IsMBESolution (P₀.withRatio p r hp hr) pumping.eval X) (hX0 : X 0 = X₀.toAmbient)
    (hno_pole : ∀ t ≥ (0 : ℝ), (X t).2.2.1 ≠ 0) :
    let P₁ := P₀.withRatio 1 r one_pos hr
    let y : ℝ → ℂ × ℂ := fun t ↦
      (rotComplex P₀.Ω t (maxwellComplex P₀ (X t).1 (X t).2.1),
       rotComplex P₀.ω t ((X t).2.2.2 / (X t).2.2.1))
    ContinuousOn y (Ici 0) ∧
      ∀ t ≥ (0 : ℝ), HasDerivWithinAt y (p • northIntField P₁ pumping.eval t (y t)) (Ici 0) t := by
  intro P₁ y
  let P := P₀.withRatio p r hp hr
  have hderiv : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt y (p • northIntField P₁ pumping.eval t (y t)) (Ici 0) t := fun t ht ↦ by
    have hred := hasDerivWithinAt_northReduced_of_isMBESolutionOn hX ht (hno_pole t ht)
      (normSq_C_eq_one_of_isMBESolution hX hX0 ht)
    have hM_eq : (fun τ ↦ maxwellComplex P (X τ).1 (X τ).2.1) =
        fun τ ↦ maxwellComplex P₀ (X τ).1 (X τ).2.1 := funext fun τ ↦ by
      simp [maxwellComplex_def, P]
    rw [hM_eq] at hred
    have hint := hasDerivWithinAt_northInt_of_northReduced (P := P) hp.ne' hred
    have hY_eq : rotPair P = fun τ M Q ↦ (rotComplex P₀.Ω τ M, rotComplex P₀.ω τ Q) := rfl
    have hPp : P.p = p := rfl
    rw [hY_eq, hPp] at hint
    refine hint.congr_deriv ?_
    have hwr := withRatio_northIntField P₀ hp hr pumping.eval t (y t)
    dsimp [P₁]; rw [← hwr]
  exact ⟨fun t ht ↦ (hderiv t ht).continuousWithinAt, hderiv⟩

private lemma no_pole_of_eckhaus_trap {P₀ : MBEParams} (_hres : P₀.Ω = P₀.ω)
    (pumping : QuasiperiodicPumping P₀.Ω) {r δ₀ ε₀ μ C : ℝ}
    (hr : 0 < r) (_hδ₀ : 0 < δ₀) (_hε₀ : 0 < ε₀) (_hμ : 0 < μ) (_hC : 0 < C)
    {M_r' Q_r' : ℂ}
    (heck : ∀ p ∈ Ioc (0 : ℝ) ε₀, ∀ y : ℝ → ℂ × ℂ, ContinuousOn y (Ici 0) →
      (∀ t ≥ (0 : ℝ), y t ∈ closedBall (M_r', Q_r') 1 →
        HasDerivWithinAt y
          (p • northIntField (P₀.withRatio 1 r one_pos hr) pumping.eval t (y t)) (Ici 0) t) →
      ‖y 0 - (M_r', Q_r')‖ < δ₀ →
      ∀ t ≥ (0 : ℝ), y t ∈ ball (M_r', Q_r') 1 ∧
        ‖y t - (M_r', Q_r')‖ ≤ C * (p + ‖y 0 - (M_r', Q_r')‖ * Real.exp (-p * μ * t)))
    {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) ε₀) {X₀ : PhasePoint} (hC₁ : X₀.C₁ ≠ 0)
    (hinit : ‖(maxwellComplex P₀ X₀.A X₀.B, northStereo X₀.2.2) - (M_r', Q_r')‖ < δ₀)
    {X : ℝ → AmbientState}
    (hX : IsMBESolution (P₀.withRatio p r hp.1 hr) pumping.eval X) (hX0 : X 0 = X₀.toAmbient) :
    ∀ t ≥ (0 : ℝ), (X t).2.2.1 ≠ 0 := by
  let P₁ := P₀.withRatio 1 r one_pos hr
  let P := P₀.withRatio p r hp.1 hr
  let y : ℝ → ℂ × ℂ := fun t ↦
    (rotComplex P₀.Ω t (maxwellComplex P₀ (X t).1 (X t).2.1),
     rotComplex P₀.ω t ((X t).2.2.2 / (X t).2.2.1))
  have hy0_eq : y 0 = (maxwellComplex P₀ X₀.A X₀.B, northStereo X₀.2.2) := by
    dsimp [y]; rw [hX0, northStereo_eq_div]
    simp [rotComplex_def]; rfl
  by_contra hnot; push Not at hnot
  let T_pole : Set ℝ := {t ∈ Ici (0 : ℝ) | (X t).2.2.1 = 0}
  have hX_cont : ContinuousOn X (Ici 0) := hX.continuousOn
  have hC1_cont : ContinuousOn (fun t ↦ (X t).2.2.1) (Ici 0) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hX_cont
  have hT_closed : IsClosed T_pole :=
    hC1_cont.preimage_isClosed_of_isClosed isClosed_Ici (isClosed_singleton (x := (0 : ℂ)))
  obtain ⟨t0, ht0_ge, ht0_zero⟩ := hnot
  let t_star := sInf T_pole
  have hts_mem : t_star ∈ T_pole := hT_closed.csInf_mem ⟨t0, ht0_ge, ht0_zero⟩ ⟨0, fun _ h ↦ h.1⟩
  have hts_pos : 0 < t_star := lt_of_le_of_ne hts_mem.1 fun h0 ↦ by
    have hz : (X 0).2.2.1 = 0 := by rw [h0]; exact hts_mem.2
    rw [hX0] at hz; exact hC₁ hz
  have hno_pole_Ico : ∀ t ∈ Ico 0 t_star, (X t).2.2.1 ≠ 0 := fun t ht hz ↦
    (not_le_of_gt ht.2) (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨ht.1, hz⟩)
  have hy_deriv_Ico : ∀ t ∈ Ico 0 t_star,
      HasDerivWithinAt y (p • northIntField P₁ pumping.eval t (y t)) (Ici 0) t := fun t ht ↦ by
    have hred := hasDerivWithinAt_northReduced_of_isMBESolutionOn hX ht.1 (hno_pole_Ico t ht)
      (normSq_C_eq_one_of_isMBESolution hX hX0 ht.1)
    have hM_eq : (fun τ ↦ maxwellComplex P (X τ).1 (X τ).2.1) =
        fun τ ↦ maxwellComplex P₀ (X τ).1 (X τ).2.1 := funext fun τ ↦ by
      simp [maxwellComplex_def, P]
    rw [hM_eq] at hred
    have hint := hasDerivWithinAt_northInt_of_northReduced (P := P) hp.1.ne' hred
    have hY_eq : rotPair P = fun τ M Q ↦ (rotComplex P₀.Ω τ M, rotComplex P₀.ω τ Q) := rfl
    have hPp : P.p = p := rfl
    rw [hY_eq, hPp] at hint
    refine hint.congr_deriv ?_
    have hwr := withRatio_northIntField P₀ hp.1 hr pumping.eval t (y t)
    dsimp [P₁]; rw [← hwr]
  have hy_ball_Ico : ∀ t ∈ Ico 0 t_star, y t ∈ ball (M_r', Q_r') 1 := fun t ht ↦ by
    let R_cut := ‖(M_r', Q_r')‖ + 3
    have hR_cut : 0 < R_cut := by positivity
    let f_cut : ℝ → (ℂ × ℂ) → (ℂ × ℂ) := fun τ Z ↦
      p • northIntField P₁ pumping.eval τ (TauCeti.radialRetraction R_cut Z)
    obtain ⟨M_A, hM_A, hA_bd⟩ := pumping.bounded_eval
    obtain ⟨K_int, hK_int⟩ := lipschitzOnWith_northIntField P₁ hA_bd hM_A hR_cut.le
    have hf_cont : Continuous (Function.uncurry f_cut) := by
      have hp_cont := pumping.continuous_eval
      have hret : Continuous (TauCeti.radialRetraction R_cut : ℂ × ℂ → ℂ × ℂ) :=
        (TauCeti.lipschitzWith_radialRetraction hR_cut.le).continuous
      have heq : (fun q : ℝ × (ℂ × ℂ) ↦ northIntField P₁ pumping.eval q.1
          (TauCeti.radialRetraction R_cut q.2)) = fun q : ℝ × (ℂ × ℂ) ↦
          (northIntF P₁ q.1 (TauCeti.radialRetraction R_cut q.2).1
              (TauCeti.radialRetraction R_cut q.2).2,
           northIntG P₁ pumping.eval q.1 (TauCeti.radialRetraction R_cut q.2).1
              (TauCeti.radialRetraction R_cut q.2).2) := rfl
      have hfield : Continuous (fun q : ℝ × (ℂ × ℂ) ↦
          northIntField P₁ pumping.eval q.1 (TauCeti.radialRetraction R_cut q.2)) := by
        rw [heq]; refine Continuous.prodMk ?_ ?_
        · rw [show (fun q : ℝ × (ℂ × ℂ) ↦ northIntF P₁ q.1 (TauCeti.radialRetraction R_cut q.2).1
              (TauCeti.radialRetraction R_cut q.2).2) = fun q : ℝ × (ℂ × ℂ) ↦
              -Complex.I * Complex.exp (Complex.I * (P₁.Ω : ℂ) * (q.1 : ℂ)) *
                ((P₁.γ₁ : ℂ) * ((Complex.exp (Complex.I * (P₁.Ω : ℂ) * ((-q.1 : ℝ) : ℂ)) *
                  (TauCeti.radialRetraction R_cut q.2).1).im : ℂ) -
                (P₁.vka₁ : ℂ) * (((Complex.exp (Complex.I * (P₁.ω : ℂ) * ((-q.1 : ℝ) : ℂ)) *
                  (TauCeti.radialRetraction R_cut q.2).2).im /
                  (‖(TauCeti.radialRetraction R_cut q.2).2‖ ^ 2 + 1 : ℝ) : ℝ) : ℂ)) by
              funext q; simp only [northIntF_def, rotComplex_def]]
          fun_prop (disch := intro q; positivity)
        · rw [show (fun q : ℝ × (ℂ × ℂ) ↦ northIntG P₁ pumping.eval q.1
              (TauCeti.radialRetraction R_cut q.2).1 (TauCeti.radialRetraction R_cut q.2).2) =
              fun q : ℝ × (ℂ × ℂ) ↦ -(P₁.b₁ : ℂ) *
                Complex.exp (Complex.I * (P₁.ω : ℂ) * (q.1 : ℂ)) *
                (((Complex.exp (Complex.I * (P₁.Ω : ℂ) * ((-q.1 : ℝ) : ℂ)) *
                  (TauCeti.radialRetraction R_cut q.2).1).re + pumping.eval q.1 : ℝ) : ℂ) *
                (Complex.exp (-2 * Complex.I * (P₁.ω : ℂ) * (q.1 : ℂ)) *
                  (TauCeti.radialRetraction R_cut q.2).2 ^ 2 + 1) by
              funext q; simp only [northIntG_def, rotComplex_def]]
          fun_prop
      exact (continuous_const : Continuous fun _ : ℝ × (ℂ × ℂ) ↦ p).smul hfield
    have hf_lip : ∀ τ : ℝ, ∀ U V, ‖f_cut τ U - f_cut τ V‖ ≤ (2 * p * (K_int : ℝ)) * ‖U - V‖ :=
      fun τ U V ↦ by
        have hU := mem_closedBall_zero_iff.2
          ((TauCeti.norm_radialRetraction hR_cut.le U).trans_le (min_le_right _ _))
        have hV := mem_closedBall_zero_iff.2
          ((TauCeti.norm_radialRetraction hR_cut.le V).trans_le (min_le_right _ _))
        have h1 := (hK_int τ).dist_le_mul _ hU _ hV
        have h2 := (TauCeti.lipschitzWith_radialRetraction hR_cut.le).dist_le_mul U V
        rw [dist_eq_norm, dist_eq_norm] at h1 h2
        dsimp [f_cut]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg hp.1.le]
        calc p * ‖northIntField P₁ pumping.eval τ (TauCeti.radialRetraction R_cut U) -
              northIntField P₁ pumping.eval τ (TauCeti.radialRetraction R_cut V)‖
            ≤ p * ((K_int : ℝ) * ‖TauCeti.radialRetraction R_cut U -
                TauCeti.radialRetraction R_cut V‖) := mul_le_mul_of_nonneg_left h1 hp.1.le
          _ ≤ p * ((K_int : ℝ) * (2 * ‖U - V‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by norm_cast at h2) K_int.2)
                hp.1.le
          _ = (2 * p * (K_int : ℝ)) * ‖U - V‖ := by ring
    let fl := ODE.nonautFlowGlobal f_cut t (y t)
    let y_ext : ℝ → ℂ × ℂ := fun s ↦ if s ≤ t then y s else fl s
    have hy_cont_Icc : ContinuousOn y (Icc 0 t) :=
      fun s hs ↦ ((hy_deriv_Ico s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt).mono
        fun _ hτ ↦ hτ.1
    have hfl_deriv : ∀ s : ℝ, HasDerivAt fl (f_cut s (fl s)) s :=
      fun s ↦ ODE.hasDerivAt_nonautFlowGlobal hf_cont hf_lip t (y t) s
    have hfl_cont : Continuous fl :=
      continuous_iff_continuousAt.2 fun s ↦ (hfl_deriv s).continuousAt
    have hfl_t : fl t = y t := ODE.nonautFlowGlobal_init f_cut t (y t)
    have hy_ext_le : ∀ {τ : ℝ}, τ ≤ t → y_ext τ = y τ := fun hτ ↦ by
      dsimp [y_ext]; rw [ite_eq_left_iff]; intro hnot; exact False.elim (hnot hτ)
    have hy_ext_gt : ∀ {τ : ℝ}, ¬ τ ≤ t → y_ext τ = fl τ := fun hτ ↦ by
      dsimp [y_ext]; rw [ite_eq_right_iff]; intro hle; exact False.elim (hτ hle)
    have hy_ext_cont : ContinuousOn y_ext (Ici 0) := by
      intro s hs
      by_cases hst : s < t
      · have hev : y_ext =ᶠ[𝓝[Ici 0] s] y :=
          eventually_nhdsWithin_of_eventually_nhds
            (Filter.Eventually.mono (Iio_mem_nhds hst) fun τ hτ ↦ hy_ext_le hτ.le)
        have hmem_nhds : Icc (0 : ℝ) t ∈ 𝓝[Ici 0] s :=
          mem_nhdsWithin.2 ⟨Iio t, isOpen_Iio, hst, fun τ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩
        have hc_s : ContinuousWithinAt y (Ici 0) s :=
          (hy_cont_Icc s ⟨hs, hst.le⟩).mono_of_mem_nhdsWithin hmem_nhds
        exact hc_s.congr_of_eventuallyEq hev (hy_ext_le hst.le)
      · push Not at hst
        rcases hst.eq_or_lt with hst_eq | hgt
        · have hev_le : y_ext =ᶠ[𝓝[Icc 0 t] t] y :=
            eventually_nhdsWithin_of_forall fun τ hτ ↦ hy_ext_le hτ.2
          have hev_ge : y_ext =ᶠ[𝓝[Ici t] t] fl :=
            eventually_nhdsWithin_of_forall fun τ hτ ↦ by
              by_cases hτt : τ ≤ t
              · rw [le_antisymm hτt hτ, hy_ext_le le_rfl, hfl_t]
              · exact hy_ext_gt hτt
          have hc1 : ContinuousWithinAt y_ext (Icc 0 t) t :=
            (hy_cont_Icc t ⟨ht.1, le_rfl⟩).congr_of_eventuallyEq hev_le (hy_ext_le le_rfl)
          have hc2 : ContinuousWithinAt y_ext (Ici t) t :=
            hfl_cont.continuousWithinAt.congr_of_eventuallyEq hev_ge
              ((hy_ext_le le_rfl).trans hfl_t.symm)
          have hunion : Ici (0 : ℝ) = Icc 0 t ∪ Ici t := (Icc_union_Ici_eq_Ici ht.1).symm
          rw [hst_eq] at hc1 hc2 hunion
          rw [hunion]; exact hc1.union hc2
        · have hev : y_ext =ᶠ[𝓝[Ici 0] s] fl :=
            eventually_nhdsWithin_of_eventually_nhds
              (Filter.Eventually.mono (Ioi_mem_nhds hgt) fun τ hτ ↦ hy_ext_gt (not_le_of_gt hτ))
          exact hfl_cont.continuousWithinAt.congr_of_eventuallyEq hev
            (hy_ext_gt (not_le_of_gt hgt))
    have hy_ext_deriv : ∀ s ≥ (0 : ℝ), y_ext s ∈ closedBall (M_r', Q_r') 1 →
        HasDerivWithinAt y_ext (p • northIntField P₁ pumping.eval s (y_ext s)) (Ici 0) s := by
      intro s hs hmem
      have hnorm_cut : ‖y_ext s‖ ≤ R_cut := by
        rw [mem_closedBall, dist_eq_norm] at hmem
        calc ‖y_ext s‖ = ‖(M_r', Q_r') + (y_ext s - (M_r', Q_r'))‖ := by congr 1; abel
          _ ≤ ‖(M_r', Q_r')‖ + ‖y_ext s - (M_r', Q_r')‖ := norm_add_le _ _
          _ ≤ R_cut := by dsimp [R_cut]; linarith
      by_cases hst : s < t
      · have hev : y_ext =ᶠ[𝓝[Ici 0] s] y :=
          eventually_nhdsWithin_of_eventually_nhds
            (Filter.Eventually.mono (Iio_mem_nhds hst) fun τ hτ ↦ hy_ext_le hτ.le)
        have hy_s : y_ext s = y s := hy_ext_le hst.le
        rw [hy_s]
        exact (hy_deriv_Ico s ⟨hs, hst.trans ht.2⟩).congr_of_eventuallyEq hev hy_s
      · push Not at hst
        rcases hst.eq_or_lt with hst_eq | hgt
        · have hy_t : y_ext t = y t := hy_ext_le le_rfl
          have hnorm_cut_t : ‖y t‖ ≤ R_cut := by
            rw [← hy_t, hst_eq]; exact hnorm_cut
          have hd_right : HasDerivWithinAt y_ext
              (p • northIntField P₁ pumping.eval t (y t)) (Ici t) t := by
            have hfl_d := (hfl_deriv t).hasDerivWithinAt (s := Ici t)
            rw [hfl_t] at hfl_d
            have hf_eq : f_cut t (y t) = p • northIntField P₁ pumping.eval t (y t) := by
              dsimp [f_cut]
              rw [TauCeti.radialRetraction_of_norm_le hnorm_cut_t]
            rw [hf_eq] at hfl_d
            have hev : y_ext =ᶠ[𝓝[Ici t] t] fl :=
              eventually_nhdsWithin_of_forall fun τ hτ ↦ by
                by_cases hτt : τ ≤ t
                · rw [le_antisymm hτt hτ, hy_ext_le le_rfl, hfl_t]
                · exact hy_ext_gt hτt
            exact hfl_d.congr_of_eventuallyEq hev (hy_t.trans hfl_t.symm)
          rcases ht.1.eq_or_lt with h0 | ht_pos
          · have hIci : Ici t = Ici (0 : ℝ) := by rw [← h0]
            rw [hIci] at hd_right
            rw [hst_eq] at hd_right hy_t
            rwa [hy_t]
          · have hd_left : HasDerivWithinAt y_ext
                (p • northIntField P₁ pumping.eval t (y t)) (Iic t) t := by
              have h1 := (hy_deriv_Ico t ht).mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)
              have hev : y_ext =ᶠ[𝓝[Icc 0 t] t] y :=
                eventually_nhdsWithin_of_forall fun τ hτ ↦ hy_ext_le hτ.2
              exact (h1.congr_of_eventuallyEq hev hy_t).mono_of_mem_nhdsWithin
                (Icc_mem_nhdsLE ht_pos)
            have hunion := ((hd_left.union hd_right).hasDerivAt
              (by rw [Iic_union_Ici]; exact Filter.univ_mem)).hasDerivWithinAt (s := Ici 0)
            rw [hst_eq] at hy_t hunion
            rwa [hy_t]
        · have hy_s : y_ext s = fl s := hy_ext_gt (not_le_of_gt hgt)
          have hfl_d := (hfl_deriv s).hasDerivWithinAt (s := Ici 0)
          have hf_eq : f_cut s (fl s) = p • northIntField P₁ pumping.eval s (fl s) := by
            dsimp [f_cut]
            rw [TauCeti.radialRetraction_of_norm_le (by rwa [hy_s] at hnorm_cut)]
          rw [hf_eq] at hfl_d
          have hev : y_ext =ᶠ[𝓝[Ici 0] s] fl :=
            eventually_nhdsWithin_of_eventually_nhds
              (Filter.Eventually.mono (Ioi_mem_nhds hgt) fun τ hτ ↦ hy_ext_gt (not_le_of_gt hτ))
          rw [hy_s]
          exact hfl_d.congr_of_eventuallyEq hev hy_s
    have hy_ext0 : ‖y_ext 0 - (M_r', Q_r')‖ < δ₀ := by
      rw [hy_ext_le ht.1, hy0_eq]; exact hinit
    have hball := (heck p hp y_ext hy_ext_cont hy_ext_deriv hy_ext0 t ht.1).1
    rwa [hy_ext_le le_rfl] at hball
  have hQ_bd_Ico : ∀ t ∈ Ico 0 t_star, ‖(X t).2.2.2 / (X t).2.2.1‖ ≤ ‖Q_r'‖ + 1 := fun t ht ↦ by
    have hb := hy_ball_Ico t ht
    rw [mem_ball, dist_eq_norm] at hb
    have hQ_sub : ‖(y t).2 - Q_r'‖ < 1 := (le_max_right _ _).trans_lt hb
    have hQ_norm : ‖(y t).2‖ ≤ ‖Q_r'‖ + 1 := by
      calc ‖(y t).2‖ = ‖Q_r' + ((y t).2 - Q_r')‖ := by congr 1; abel
        _ ≤ ‖Q_r'‖ + ‖(y t).2 - Q_r'‖ := norm_add_le _ _
        _ ≤ ‖Q_r'‖ + 1 := by linarith
    simpa [y, norm_rotComplex] using hQ_norm
  have hlow_Ico : ∀ t ∈ Ico 0 t_star,
      1 ≤ ‖(X t).2.2.1‖ ^ 2 * (1 + (‖Q_r'‖ + 1) ^ 2) := fun t ht ↦ by
    have hC_eq := normSq_C_eq_one_of_isMBESolution hX hX0 ht.1
    have hC1_ne := hno_pole_Ico t ht
    have hC2_eq : ‖(X t).2.2.2‖ ^ 2 = ‖(X t).2.2.1‖ ^ 2 * ‖(X t).2.2.2 / (X t).2.2.1‖ ^ 2 := by
      rw [norm_div, div_pow, mul_div_cancel₀ _ (sq_pos_of_pos (norm_pos_iff.2 hC1_ne)).ne']
    have hq_sq : ‖(X t).2.2.2 / (X t).2.2.1‖ ^ 2 ≤ (‖Q_r'‖ + 1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hQ_bd_Ico t ht) 2
    nlinarith [sq_nonneg ‖(X t).2.2.1‖]
  have hne : (𝓝[Ico 0 t_star] t_star).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT hts_pos]; infer_instance
  have hlim_tendsto : Tendsto (fun t ↦ ‖(X t).2.2.1‖ ^ 2 * (1 + (‖Q_r'‖ + 1) ^ 2))
      (𝓝[Ico 0 t_star] t_star) (𝓝 (‖(X t_star).2.2.1‖ ^ 2 * (1 + (‖Q_r'‖ + 1) ^ 2))) := by
    have hc1 := ((hC1_cont t_star hts_mem.1).mono (Ico_subset_Ici_self : Ico 0 t_star ⊆ Ici 0))
    exact ((hc1.norm.pow 2).mul continuousWithinAt_const)
  have hlim_ge := ge_of_tendsto hlim_tendsto (eventually_nhdsWithin_of_forall hlow_Ico)
  rw [hts_mem.2] at hlim_ge
  norm_num at hlim_ge

private lemma chart_lipschitz_near_phasePoint (P₀ : MBEParams) {X_r : PhasePoint}
    (hCr : X_r.C₁ ≠ 0) :
    ∃ δ_X > (0 : ℝ), ∃ L_pi > (0 : ℝ), ∀ X₀ : PhasePoint, X₀.dist X_r < δ_X →
      X₀.C₁ ≠ 0 ∧
      ‖(maxwellComplex P₀ X₀.A X₀.B, northStereo X₀.2.2) -
        (maxwellComplex P₀ X_r.A X_r.B, northStereo X_r.2.2)‖ ≤ L_pi * X₀.dist X_r := by
  have hP₀Ω : 0 < P₀.Ω := P₀.hΩ
  have hCr_pos : 0 < ‖X_r.C₁‖ := norm_pos_iff.2 hCr
  let δ_X : ℝ := ‖X_r.C₁‖ / 2
  have hδ_X : 0 < δ_X := half_pos hCr_pos
  let L_M : ℝ := 1 + 1 / P₀.Ω
  let L_Q : ℝ := (2 + 2 * ‖X_r.C₂‖ / ‖X_r.C₁‖) / ‖X_r.C₁‖
  let L_pi : ℝ := max L_M L_Q + 1
  have hL_pi : 0 < L_pi := by positivity
  refine ⟨δ_X, hδ_X, L_pi, hL_pi, fun X₀ hdist ↦ ?_⟩
  have hA : |X₀.A - X_r.A| ≤ X₀.dist X_r := by
    have h1 : Dist.dist X₀.toAmbient.1 X_r.toAmbient.1 ≤ Dist.dist X₀.toAmbient X_r.toAmbient := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    rw [Real.dist_eq, PhasePoint.toAmbient_fst, PhasePoint.toAmbient_fst] at h1
    exact h1.trans (PhasePoint.dist_toAmbient_le_dist X₀ X_r)
  have hB : |X₀.B - X_r.B| ≤ X₀.dist X_r := by
    have h1 : Dist.dist X₀.toAmbient.2.1 X_r.toAmbient.2.1 ≤
        Dist.dist X₀.toAmbient X_r.toAmbient := by
      rw [Prod.dist_eq, Prod.dist_eq]
      exact (le_max_left _ _).trans (le_max_right _ _)
    rw [Real.dist_eq, PhasePoint.toAmbient_snd_fst, PhasePoint.toAmbient_snd_fst] at h1
    exact h1.trans (PhasePoint.dist_toAmbient_le_dist X₀ X_r)
  have hC1 : ‖X₀.C₁ - X_r.C₁‖ ≤ X₀.dist X_r := by
    have h1 : Dist.dist X₀.toAmbient.2.2.1 X_r.toAmbient.2.2.1 ≤
        Dist.dist X₀.toAmbient X_r.toAmbient := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [dist_eq_norm, PhasePoint.toAmbient_snd_snd_fst, PhasePoint.toAmbient_snd_snd_fst] at h1
    exact h1.trans (PhasePoint.dist_toAmbient_le_dist X₀ X_r)
  have hC2 : ‖X₀.C₂ - X_r.C₂‖ ≤ X₀.dist X_r := by
    have h1 : Dist.dist X₀.toAmbient.2.2.2 X_r.toAmbient.2.2.2 ≤
        Dist.dist X₀.toAmbient X_r.toAmbient := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [dist_eq_norm, PhasePoint.toAmbient_snd_snd_snd, PhasePoint.toAmbient_snd_snd_snd] at h1
    exact h1.trans (PhasePoint.dist_toAmbient_le_dist X₀ X_r)
  have hC1_low : ‖X_r.C₁‖ / 2 ≤ ‖X₀.C₁‖ := by
    have hrev : ‖X_r.C₁‖ - ‖X₀.C₁‖ ≤ ‖X₀.C₁ - X_r.C₁‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le X_r.C₁ X₀.C₁
    dsimp [δ_X] at hdist; linarith
  have hC1_pos : 0 < ‖X₀.C₁‖ := lt_of_lt_of_le hδ_X hC1_low
  have hC1_ne : X₀.C₁ ≠ 0 := norm_ne_zero_iff.1 hC1_pos.ne'
  have hM_diff : ‖maxwellComplex P₀ X₀.A X₀.B - maxwellComplex P₀ X_r.A X_r.B‖ ≤
      L_M * X₀.dist X_r := by
    have hsub : maxwellComplex P₀ X₀.A X₀.B - maxwellComplex P₀ X_r.A X_r.B =
        ((X₀.A - X_r.A : ℝ) : ℂ) + Complex.I * (((X₀.B - X_r.B) / P₀.Ω : ℝ) : ℂ) := by
      rw [maxwellComplex_def, maxwellComplex_def]; push_cast; ring
    rw [hsub]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos P₀.hΩ]
    calc |X₀.A - X_r.A| + |X₀.B - X_r.B| / P₀.Ω
        ≤ X₀.dist X_r + X₀.dist X_r / P₀.Ω := by gcongr
      _ = L_M * X₀.dist X_r := by dsimp [L_M]; ring
  have hQ_diff : ‖northStereo X₀.2.2 - northStereo X_r.2.2‖ ≤ L_Q * X₀.dist X_r := by
    rw [northStereo_eq_div, northStereo_eq_div]
    change ‖X₀.C₂ / X₀.C₁ - X_r.C₂ / X_r.C₁‖ ≤ L_Q * X₀.dist X_r
    have hsub : X₀.C₂ / X₀.C₁ - X_r.C₂ / X_r.C₁ =
        ((X₀.C₂ - X_r.C₂) * X_r.C₁ - X_r.C₂ * (X₀.C₁ - X_r.C₁)) / (X₀.C₁ * X_r.C₁) := by
      field_simp [hC1_ne, hCr]; ring
    rw [hsub, norm_div, norm_mul]
    have hnum : ‖(X₀.C₂ - X_r.C₂) * X_r.C₁ - X_r.C₂ * (X₀.C₁ - X_r.C₁)‖ ≤
        (‖X_r.C₁‖ + ‖X_r.C₂‖) * X₀.dist X_r := by
      calc ‖(X₀.C₂ - X_r.C₂) * X_r.C₁ - X_r.C₂ * (X₀.C₁ - X_r.C₁)‖
          ≤ ‖(X₀.C₂ - X_r.C₂) * X_r.C₁‖ + ‖X_r.C₂ * (X₀.C₁ - X_r.C₁)‖ := norm_sub_le _ _
        _ = ‖X₀.C₂ - X_r.C₂‖ * ‖X_r.C₁‖ + ‖X_r.C₂‖ * ‖X₀.C₁ - X_r.C₁‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ X₀.dist X_r * ‖X_r.C₁‖ + ‖X_r.C₂‖ * X₀.dist X_r := by gcongr
        _ = (‖X_r.C₁‖ + ‖X_r.C₂‖) * X₀.dist X_r := by ring
    have hden_pos : 0 < (‖X_r.C₁‖ / 2) * ‖X_r.C₁‖ := mul_pos hδ_X hCr_pos
    have hden_le : (‖X_r.C₁‖ / 2) * ‖X_r.C₁‖ ≤ ‖X₀.C₁‖ * ‖X_r.C₁‖ :=
      mul_le_mul_of_nonneg_right hC1_low (norm_nonneg _)
    calc ‖(X₀.C₂ - X_r.C₂) * X_r.C₁ - X_r.C₂ * (X₀.C₁ - X_r.C₁)‖ / (‖X₀.C₁‖ * ‖X_r.C₁‖)
        ≤ ((‖X_r.C₁‖ + ‖X_r.C₂‖) * X₀.dist X_r) / (‖X₀.C₁‖ * ‖X_r.C₁‖) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ ((‖X_r.C₁‖ + ‖X_r.C₂‖) * X₀.dist X_r) / ((‖X_r.C₁‖ / 2) * ‖X_r.C₁‖) :=
          div_le_div_of_nonneg_left (mul_nonneg (by positivity) dist_nonneg) hden_pos hden_le
      _ = L_Q * X₀.dist X_r := by
          dsimp [L_Q]; field_simp [hCr_pos.ne']
  refine ⟨hC1_ne, ?_⟩
  rw [Prod.norm_def, max_le_iff]
  have hd_nn : 0 ≤ X₀.dist X_r := dist_nonneg
  refine ⟨hM_diff.trans (mul_le_mul_of_nonneg_right ?_ hd_nn),
    hQ_diff.trans (mul_le_mul_of_nonneg_right ?_ hd_nn)⟩
  · dsimp [L_pi]; linarith [le_max_left L_M L_Q]
  · dsimp [L_pi]; linarith [le_max_right L_M L_Q]

/-- **Theorem `\label{t1}`(iii)**: when the linearization
of the averaged system at `(M_r, Q_r) = Π X_r` is Hurwitz stable, trajectories starting
sufficiently close to `X_r` in `PhasePoint` avoid the North Pole for all `t ≥ 0` and satisfy
the global exponentially attracting bound
`‖M(t) - e^{-i Ω t} M_r‖ + ‖Q(t) - e^{-i Ω t} Q_r‖ ≤ C * (p + dist X₀ X_r * exp (-p * μ * t))`
and `|I(t) - I(Q_r)| ≤ 2 * C * (...)` for all `t ≥ 0` and `0 < p ≤ p₀`. -/
theorem singleFreq_linearlyStable_asymptotics {P₀ : MBEParams} (hres : P₀.Ω = P₀.ω)
    (pumping : QuasiperiodicPumping P₀.Ω) {r : ℝ} (hr : 0 < r)
    {X_r : PhasePoint} (hCr : X_r.C₁ ≠ 0)
    (hharm : avgResField (P₀.withRatio 1 r one_pos hr) pumping.resAmp
      (maxwellComplex P₀ X_r.A X_r.B, northStereo X_r.2.2) = 0)
    (hstab : (avgResFDeriv (P₀.withRatio 1 r one_pos hr) pumping.resAmp
      (maxwellComplex P₀ X_r.A X_r.B) (northStereo X_r.2.2)).IsHurwitzStable) :
    let M_r := maxwellComplex P₀ X_r.A X_r.B
    let Q_r := northStereo X_r.2.2
    ∃ δ_X > (0 : ℝ), ∃ p₀ > (0 : ℝ), ∃ μ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (p : ℝ) (hp : p ∈ Ioc (0 : ℝ) p₀) (X₀ : PhasePoint), X₀.dist X_r < δ_X →
        ∀ (X : ℝ → AmbientState), IsMBESolution (P₀.withRatio p r hp.1 hr) pumping.eval X →
        X 0 = X₀.toAmbient →
        ∀ t ≥ (0 : ℝ),
          (X t).2.2.1 ≠ 0 ∧
          ‖maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) M_r‖ +
            ‖(X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) Q_r‖ ≤
            C * (p + X₀.dist X_r * Real.exp (-p * μ * t)) ∧
          |populationInversion (X t).2.2.1 (X t).2.2.2 - popInversionStereo Q_r| ≤
            2 * C * (p + X₀.dist X_r * Real.exp (-p * μ * t)) := by
  intro M_r Q_r
  obtain ⟨δ₀, hδ₀, ε₀, hε₀, μ, hμ, C₀, hC₀, heck⟩ :=
    eckhaus_northInt_exp_attracting hres pumping hr hharm hstab
  obtain ⟨δ_X₁, hδ_X₁, L_pi, hL_pi, hchart⟩ := chart_lipschitz_near_phasePoint P₀ hCr
  let δ_X : ℝ := min δ_X₁ (δ₀ / (2 * L_pi))
  have hδ_X : 0 < δ_X := lt_min hδ_X₁ (div_pos hδ₀.1 (by positivity))
  let C : ℝ := 2 * C₀ * max 1 L_pi
  have hC : 0 < C := by positivity
  refine ⟨δ_X, hδ_X, ε₀, hε₀, μ, hμ, C, hC, fun p hp X₀ hdist X hX hX0 t ht ↦ ?_⟩
  obtain ⟨hC₁, hlip_init⟩ := hchart X₀ (hdist.trans_le (min_le_left _ _))
  have hinit_lt : ‖(maxwellComplex P₀ X₀.A X₀.B, northStereo X₀.2.2) - (M_r, Q_r)‖ < δ₀ := by
    calc ‖(maxwellComplex P₀ X₀.A X₀.B, northStereo X₀.2.2) - (M_r, Q_r)‖
        ≤ L_pi * X₀.dist X_r := hlip_init
      _ < L_pi * (δ₀ / (2 * L_pi)) :=
          mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hL_pi
      _ = δ₀ / 2 := by field_simp [hL_pi.ne']
      _ < δ₀ := half_lt_self hδ₀.1
  have hno_pole : ∀ s ≥ (0 : ℝ), (X s).2.2.1 ≠ 0 :=
    no_pole_of_eckhaus_trap hres pumping hr hδ₀.1 hε₀ hμ hC₀ heck hp hC₁ hinit_lt hX hX0
  obtain ⟨hy_cont, hy_deriv⟩ := global_northInt_of_no_pole hres pumping hp.1 hr hX hX0 hno_pole
  let y : ℝ → ℂ × ℂ := fun s ↦
    (rotComplex P₀.Ω s (maxwellComplex P₀ (X s).1 (X s).2.1),
     rotComplex P₀.ω s ((X s).2.2.2 / (X s).2.2.1))
  have hy0 : y 0 = (maxwellComplex P₀ X₀.A X₀.B, northStereo X₀.2.2) := by
    dsimp [y]; rw [hX0, northStereo_eq_div]
    simp [rotComplex_def]; rfl
  have hy0_lt : ‖y 0 - (M_r, Q_r)‖ < δ₀ := by rwa [hy0]
  have hy_bd := (heck p hp y hy_cont (fun s hs _ ↦ hy_deriv s hs) hy0_lt t ht).2
  have hy0_le : ‖y 0 - (M_r, Q_r)‖ ≤ L_pi * X₀.dist X_r := by rwa [hy0]
  have hM_eq : ‖maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) M_r‖ =
      ‖(y t).1 - M_r‖ := by
    rw [← norm_rotComplex P₀.Ω t (maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) M_r)]
    congr 1; simp only [y, rotComplex_def, mul_sub, ← mul_assoc, ← Complex.exp_add]
    have h0 : Complex.I * (P₀.Ω : ℂ) * (t : ℂ) + Complex.I * (P₀.Ω : ℂ) * ((-t : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  have hQ_eq : ‖(X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) Q_r‖ =
      ‖(y t).2 - Q_r‖ := by
    rw [← norm_rotComplex P₀.Ω t ((X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) Q_r)]
    congr 1; simp only [y, hres, rotComplex_def, mul_sub, ← mul_assoc, ← Complex.exp_add]
    have h0 : Complex.I * (P₀.ω : ℂ) * (t : ℂ) + Complex.I * (P₀.ω : ℂ) * ((-t : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  have hsum_y : ‖(y t).1 - M_r‖ + ‖(y t).2 - Q_r‖ ≤ 2 * ‖y t - (M_r, Q_r)‖ := by
    have h1 : ‖(y t).1 - M_r‖ ≤ ‖y t - (M_r, Q_r)‖ := le_max_left _ _
    have h2 : ‖(y t).2 - Q_r‖ ≤ ‖y t - (M_r, Q_r)‖ := le_max_right _ _
    linarith
  have hmain : ‖maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) M_r‖ +
      ‖(X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) Q_r‖ ≤
      C * (p + X₀.dist X_r * Real.exp (-p * μ * t)) := by
    rw [hM_eq, hQ_eq]
    have hexp_nn : 0 ≤ Real.exp (-p * μ * t) := Real.exp_nonneg _
    have hL_le : L_pi ≤ max 1 L_pi := le_max_right _ _
    have h1_le : 1 ≤ max 1 L_pi := le_max_left _ _
    have hC₀_nn : 0 ≤ C₀ := hC₀.le
    have hinner : p + (L_pi * X₀.dist X_r) * Real.exp (-p * μ * t) ≤
        (max 1 L_pi) * p + (max 1 L_pi) * (X₀.dist X_r * Real.exp (-p * μ * t)) := by
      have hp_nn : 0 ≤ p := hp.1.le
      have hd_nn : 0 ≤ X₀.dist X_r * Real.exp (-p * μ * t) := mul_nonneg dist_nonneg hexp_nn
      nlinarith
    calc ‖(y t).1 - M_r‖ + ‖(y t).2 - Q_r‖
        ≤ 2 * ‖y t - (M_r, Q_r)‖ := hsum_y
      _ ≤ 2 * (C₀ * (p + ‖y 0 - (M_r, Q_r)‖ * Real.exp (-p * μ * t))) := by gcongr
      _ ≤ 2 * (C₀ * (p + (L_pi * X₀.dist X_r) * Real.exp (-p * μ * t))) := by gcongr
      _ ≤ 2 * (C₀ * ((max 1 L_pi) * p +
          (max 1 L_pi) * (X₀.dist X_r * Real.exp (-p * μ * t)))) := by gcongr
      _ = C * (p + X₀.dist X_r * Real.exp (-p * μ * t)) := by dsimp [C]; ring
  refine ⟨hno_pole t ht, hmain, ?_⟩
  have hI := popInversion_sub_stereo_le (Q_r := Q_r) (t := t) (Ω := P₀.Ω)
    (normSq_C_eq_one_of_isMBESolution hX hX0 ht) (hno_pole t ht)
  have hQ_le : ‖(X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) Q_r‖ ≤
      C * (p + X₀.dist X_r * Real.exp (-p * μ * t)) := by
    linarith [norm_nonneg (maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) M_r)]
  linarith

/-- Specialization of Theorem `\label{t1}`(iii) at `X₀ = X_r`
(`dist X_r X_r = 0`): uniform-in-time `O(p)` single-frequency asymptotics on `[0, ∞)` when
`(M_r, Q_r)` is linearly stable. -/
theorem singleFreq_linearlyStable_at_harmonic_asymptotics {P₀ : MBEParams} (hres : P₀.Ω = P₀.ω)
    (pumping : QuasiperiodicPumping P₀.Ω) {r : ℝ} (hr : 0 < r)
    {X_r : PhasePoint} (hCr : X_r.C₁ ≠ 0)
    (hharm : avgResField (P₀.withRatio 1 r one_pos hr) pumping.resAmp
      (maxwellComplex P₀ X_r.A X_r.B, northStereo X_r.2.2) = 0)
    (hstab : (avgResFDeriv (P₀.withRatio 1 r one_pos hr) pumping.resAmp
      (maxwellComplex P₀ X_r.A X_r.B) (northStereo X_r.2.2)).IsHurwitzStable) :
    let M_r := maxwellComplex P₀ X_r.A X_r.B
    let Q_r := northStereo X_r.2.2
    ∃ p₀ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (p : ℝ) (hp : p ∈ Ioc (0 : ℝ) p₀)
        (X : ℝ → AmbientState), IsMBESolution (P₀.withRatio p r hp.1 hr) pumping.eval X →
        X 0 = X_r.toAmbient →
        ∀ t ≥ (0 : ℝ),
          (X t).2.2.1 ≠ 0 ∧
          ‖maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) M_r‖ +
            ‖(X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) Q_r‖ ≤ C * p ∧
          |populationInversion (X t).2.2.1 (X t).2.2.2 - popInversionStereo Q_r| ≤ 2 * C * p := by
  intro M_r Q_r
  obtain ⟨δ_X, hδ_X, p₀, hp₀, _, _, C, hC, hasymp⟩ :=
    singleFreq_linearlyStable_asymptotics hres pumping hr hCr hharm hstab
  refine ⟨p₀, hp₀, C, hC, fun p hp X hX hX0 t ht ↦ ?_⟩
  have hself : X_r.dist X_r < δ_X := by rw [PhasePoint.dist_def, dist_self]; exact hδ_X
  obtain ⟨hC₁, hmain, hI⟩ := hasymp p hp X_r hself X hX hX0 t ht
  rw [PhasePoint.dist_def, dist_self, zero_mul, add_zero] at hmain hI
  exact ⟨hC₁, hmain, hI⟩

end LinearlyStableAsymptotics

/-! ### 4. Instantiation to Zero- and Nonzero-Inversion Branches (`Corollary \ref{cin}`) -/

section CorollaryCin

/-- **Corollary `\label{cin}`(i) (zero-inversion branches `\label{sol}`)**: when
`P₀.c * r ≤ ‖pumping.resAmp‖` and `pumping.resAmp ≠ 0`, trajectories starting at any `PhasePoint`
projecting onto either zero-inversion harmonic state `(M_±, Q_±)` satisfy the `O(√p)`
single-frequency asymptotics uniformly on `[0, p⁻¹]`. -/
theorem corollary_cin_part1_zeroInv {P₀ : MBEParams} (hres : P₀.Ω = P₀.ω)
    (pumping : QuasiperiodicPumping P₀.Ω) {r : ℝ} (hr : 0 < r)
    (hAe : pumping.resAmp ≠ 0) (hle : P₀.c * r ≤ ‖pumping.resAmp‖) (plusBranch : Bool) :
    let P₁ := P₀.withRatio 1 r one_pos hr
    let M_r := if plusBranch then harmonicZeroMPlus P₁ pumping.resAmp
      else harmonicZeroMMinus P₁ pumping.resAmp
    let Q_r := if plusBranch then harmonicZeroQPlus P₁ pumping.resAmp
      else harmonicZeroQMinus P₁ pumping.resAmp
    ∃ C > (0 : ℝ), ∃ p₀ > (0 : ℝ), ∀ (p : ℝ) (hp : p ∈ Ioc (0 : ℝ) p₀)
      (X₀ : PhasePoint), X₀.C₁ ≠ 0 →
      maxwellComplex P₀ X₀.A X₀.B = M_r → northStereo X₀.2.2 = Q_r →
      ∀ (X : ℝ → AmbientState), IsMBESolution (P₀.withRatio p r hp.1 hr) pumping.eval X →
      X 0 = X₀.toAmbient →
      ∀ t ∈ Icc (0 : ℝ) p⁻¹,
        (X t).2.2.1 ≠ 0 ∧
        ‖maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) M_r‖ +
          ‖(X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) Q_r‖ ≤ C * Real.sqrt p ∧
        |populationInversion (X t).2.2.1 (X t).2.2.2 - popInversionStereo Q_r| ≤
          2 * C * Real.sqrt p := by
  intro P₁ M_r Q_r
  have hP₁_res : P₁.Ω = P₁.ω := hres
  have hP₁_p : 0 < P₁.p := one_pos
  have hle' : P₁.c * P₁.r ≤ ‖pumping.resAmp‖ := by
    have hr₁ : P₁.r = r := P₀.withRatio_r one_pos hr
    simpa only [P₁, MBEParams.withRatio_c, hr₁] using hle
  have hharm : avgResField P₁ pumping.resAmp (M_r, Q_r) = 0 := by
    cases plusBranch
    · exact (harmonicZero_iff hP₁_res hP₁_p hAe (norm_harmonicZeroQMinus P₁ hAe)).2
        ⟨hle', Or.inr ⟨rfl, rfl⟩⟩
    · exact (harmonicZero_iff hP₁_res hP₁_p hAe (norm_harmonicZeroQPlus P₁ hAe)).2
        ⟨hle', Or.inl ⟨rfl, rfl⟩⟩
  exact singleFreq_harmonic_asymptotics hres pumping hr hharm

/-- **Corollary `\label{cin}`(i) (nonzero-inversion branches `\label{nz22}`)**: when
`‖pumping.resAmp‖ < P₀.c * r` and `pumping.resAmp ≠ 0`, trajectories starting at any `PhasePoint`
projecting onto either nonzero-inversion harmonic state `(M_±, Q_±)` satisfy the `O(√p)`
single-frequency asymptotics uniformly on `[0, p⁻¹]`. -/
theorem corollary_cin_part1_nonzeroInv {P₀ : MBEParams} (hres : P₀.Ω = P₀.ω)
    (pumping : QuasiperiodicPumping P₀.Ω) {r : ℝ} (hr : 0 < r)
    (hAe : pumping.resAmp ≠ 0) (hlt : ‖pumping.resAmp‖ < P₀.c * r) (plusBranch : Bool) :
    let P₁ := P₀.withRatio 1 r one_pos hr
    let M_r := if plusBranch then harmonicNonzeroMPlus P₁ pumping.resAmp
      else harmonicNonzeroMMinus P₁ pumping.resAmp
    let Q_r := if plusBranch then harmonicNonzeroQPlus P₁ pumping.resAmp
      else harmonicNonzeroQMinus P₁ pumping.resAmp
    ∃ C > (0 : ℝ), ∃ p₀ > (0 : ℝ), ∀ (p : ℝ) (hp : p ∈ Ioc (0 : ℝ) p₀)
      (X₀ : PhasePoint), X₀.C₁ ≠ 0 →
      maxwellComplex P₀ X₀.A X₀.B = M_r → northStereo X₀.2.2 = Q_r →
      ∀ (X : ℝ → AmbientState), IsMBESolution (P₀.withRatio p r hp.1 hr) pumping.eval X →
      X 0 = X₀.toAmbient →
      ∀ t ∈ Icc (0 : ℝ) p⁻¹,
        (X t).2.2.1 ≠ 0 ∧
        ‖maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) M_r‖ +
          ‖(X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) Q_r‖ ≤ C * Real.sqrt p ∧
        |populationInversion (X t).2.2.1 (X t).2.2.2 - popInversionStereo Q_r| ≤
          2 * C * Real.sqrt p := by
  intro P₁ M_r Q_r
  have hP₁_res : P₁.Ω = P₁.ω := hres
  have hP₁_p : 0 < P₁.p := one_pos
  have hlt' : ‖pumping.resAmp‖ < P₁.c * P₁.r := by
    have hr₁ : P₁.r = r := P₀.withRatio_r one_pos hr
    simpa only [P₁, MBEParams.withRatio_c, hr₁] using hlt
  have hbounds := norm_harmonicNonzeroQ_bounds (P := P₁) hAe hlt'
  have hharm : avgResField P₁ pumping.resAmp (M_r, Q_r) = 0 := by
    cases plusBranch
    · exact (harmonicNonzero_iff hP₁_res hP₁_p hAe hbounds.2.1.ne').2
        ⟨hlt', Or.inr ⟨rfl, rfl⟩⟩
    · exact (harmonicNonzero_iff hP₁_res hP₁_p hAe hbounds.1.ne).2
        ⟨hlt', Or.inl ⟨rfl, rfl⟩⟩
  exact singleFreq_harmonic_asymptotics hres pumping hr hharm

/-- The nonzero-inversion harmonic state `(M_+, Q_+)` is nonlinearly Lyapunov
asymptotically stable (`IsAsymptoticallyStable`) whenever `pumping.resAmp ≠ 0` and
`‖pumping.resAmp‖ < P₀.c * r`. -/
theorem isAsymptoticallyStable_avgResField_nonzeroPlus {P₀ : MBEParams} (hres : P₀.Ω = P₀.ω)
    (pumping : QuasiperiodicPumping P₀.Ω) {r : ℝ} (hr : 0 < r)
    (hAe : pumping.resAmp ≠ 0) (hlt : ‖pumping.resAmp‖ < P₀.c * r) :
    let P₁ := P₀.withRatio 1 r one_pos hr
    IsAsymptoticallyStable (avgResField P₁ pumping.resAmp)
      (harmonicNonzeroMPlus P₁ pumping.resAmp, harmonicNonzeroQPlus P₁ pumping.resAmp) := by
  intro P₁
  have hP₁_res : P₁.Ω = P₁.ω := hres
  have hlt' : ‖pumping.resAmp‖ < P₁.c * P₁.r := by
    have hr₁ : P₁.r = r := P₀.withRatio_r one_pos hr
    simpa only [P₁, MBEParams.withRatio_c, hr₁] using hlt
  have hbounds := norm_harmonicNonzeroQ_bounds (P := P₁) hAe hlt'
  have hharm : avgResField P₁ pumping.resAmp
      (harmonicNonzeroMPlus P₁ pumping.resAmp, harmonicNonzeroQPlus P₁ pumping.resAmp) = 0 :=
    (harmonicNonzero_iff hP₁_res one_pos hAe hbounds.1.ne).2 ⟨hlt', Or.inl ⟨rfl, rfl⟩⟩
  exact isAsymptoticallyStable_avgResField_of_isHurwitzStable hharm
    (isHurwitzStable_avgResFDeriv_nonzeroPlus hP₁_res one_pos hAe hlt')

/-- **Corollary `\label{cin}`(ii)**: when `pumping.resAmp ≠ 0` and `P₀.c * r ≤ ‖pumping.resAmp‖`,
if a zero-inversion harmonic state `(M_±, Q_±)` is nonlinearly Lyapunov
asymptotically stable (`IsAsymptoticallyStable`) for `avgResField`, then `(M_±, Q_±)` is a genuine
zero-inversion equilibrium and admits a bounded open attracting neighborhood `ball (M_±, Q_±) δ₀`
on which the `O(√p)` tracking asymptotics and population
inversion tracking bound hold uniformly on `[0, p⁻¹]`. -/
theorem corollary_cin_part2_zeroInv_attractor {P₀ : MBEParams} (hres : P₀.Ω = P₀.ω)
    (pumping : QuasiperiodicPumping P₀.Ω) {r : ℝ} (hr : 0 < r)
    (hAe : pumping.resAmp ≠ 0) (hle : P₀.c * r ≤ ‖pumping.resAmp‖) (plusBranch : Bool)
    (hasymp : IsAsymptoticallyStable
      (avgResField (P₀.withRatio 1 r one_pos hr) pumping.resAmp)
      (if plusBranch then harmonicZeroMPlus (P₀.withRatio 1 r one_pos hr) pumping.resAmp
        else harmonicZeroMMinus (P₀.withRatio 1 r one_pos hr) pumping.resAmp,
       if plusBranch then harmonicZeroQPlus (P₀.withRatio 1 r one_pos hr) pumping.resAmp
        else harmonicZeroQMinus (P₀.withRatio 1 r one_pos hr) pumping.resAmp)) :
    let P₁ := P₀.withRatio 1 r one_pos hr
    let M_r := if plusBranch then harmonicZeroMPlus P₁ pumping.resAmp
      else harmonicZeroMMinus P₁ pumping.resAmp
    let Q_r := if plusBranch then harmonicZeroQPlus P₁ pumping.resAmp
      else harmonicZeroQMinus P₁ pumping.resAmp
    avgResField P₁ pumping.resAmp (M_r, Q_r) = 0 ∧
    popInversionStereo Q_r = 0 ∧
    ∃ δ₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ C_vel ≥ (0 : ℝ), ∃ p₀ > (0 : ℝ),
      ∀ (p : ℝ) (hp : p ∈ Ioc (0 : ℝ) p₀) (X₀ : PhasePoint), X₀.C₁ ≠ 0 →
        (maxwellComplex P₀ X₀.A X₀.B, northStereo X₀.2.2) ∈ ball (M_r, Q_r) δ₀ →
        ∀ (X : ℝ → AmbientState), IsMBESolution (P₀.withRatio p r hp.1 hr) pumping.eval X →
        X 0 = X₀.toAmbient →
        ∃ Mbar Qbar : ℝ → ℂ,
          (Mbar 0, Qbar 0) = (maxwellComplex P₀ X₀.A X₀.B, northStereo X₀.2.2) ∧
          Tendsto (fun t ↦ (Mbar t, Qbar t)) atTop (𝓝 (M_r, Q_r)) ∧
          (∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun τ ↦ (Mbar τ, Qbar τ))
            (p • avgResField P₁ pumping.resAmp (Mbar t, Qbar t)) (Ici 0) t ∧
            ‖(p • avgResField P₁ pumping.resAmp (Mbar t, Qbar t)).1‖ +
              ‖(p • avgResField P₁ pumping.resAmp (Mbar t, Qbar t)).2‖ ≤ C_vel * p) ∧
          ∀ t ∈ Icc (0 : ℝ) p⁻¹,
            (X t).2.2.1 ≠ 0 ∧
            ‖maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) (Mbar t)‖ +
              ‖(X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) (Qbar t)‖ ≤
              C * Real.sqrt p ∧
            |populationInversion (X t).2.2.1 (X t).2.2.2 - popInversionStereo (Qbar t)| ≤
              2 * C * Real.sqrt p := by
  intro P₁ M_r Q_r
  have hP₁_res : P₁.Ω = P₁.ω := hres
  have hle' : P₁.c * P₁.r ≤ ‖pumping.resAmp‖ := by
    have hr₁ : P₁.r = r := P₀.withRatio_r one_pos hr
    simpa only [P₁, MBEParams.withRatio_c, hr₁] using hle
  have hQ_norm : ‖Q_r‖ = 1 := by
    cases plusBranch
    · exact norm_harmonicZeroQMinus P₁ hAe
    · exact norm_harmonicZeroQPlus P₁ hAe
  have hharm : avgResField P₁ pumping.resAmp (M_r, Q_r) = 0 := by
    cases plusBranch
    · exact (harmonicZero_iff hP₁_res one_pos hAe (norm_harmonicZeroQMinus P₁ hAe)).2
        ⟨hle', Or.inr ⟨rfl, rfl⟩⟩
    · exact (harmonicZero_iff hP₁_res one_pos hAe (norm_harmonicZeroQPlus P₁ hAe)).2
        ⟨hle', Or.inl ⟨rfl, rfl⟩⟩
  have hpop : popInversionStereo Q_r = 0 := by
    rw [popInversionStereo_def, hQ_norm, one_pow, sub_self, zero_div]
  obtain ⟨δ₀, hδ₀, hball_attr⟩ := exists_attracting_ball_of_isAsymptoticallyStable hasymp
  let B : ℝ := ‖(M_r, Q_r)‖ + 1
  have hB : 0 ≤ B := by positivity
  have horb : ∀ Y₀ ∈ ball (M_r, Q_r) δ₀, ∃ Y₁ : ℝ → ℂ × ℂ, Y₁ 0 = Y₀ ∧
      (∀ τ ≥ (0 : ℝ), Y₁ τ ∈ closedBall (0 : ℂ × ℂ) B) ∧
      (∀ τ ≥ (0 : ℝ), HasDerivWithinAt Y₁ (avgResField P₁ pumping.resAmp (Y₁ τ)) (Ici 0) τ) ∧
      Tendsto Y₁ atTop (𝓝 (M_r, Q_r)) := fun Y₀ hY₀ ↦ by
    obtain ⟨Y₁, hY₁0, hY₁_ball, hY₁_deriv, hY₁_lim⟩ := hball_attr Y₀ hY₀
    refine ⟨Y₁, hY₁0, fun τ hτ ↦ ?_, hY₁_deriv, hY₁_lim⟩
    have hb := hY₁_ball τ hτ
    rw [mem_ball, dist_eq_norm] at hb
    rw [mem_closedBall_zero_iff]
    calc ‖Y₁ τ‖ = ‖(M_r, Q_r) + (Y₁ τ - (M_r, Q_r))‖ := by congr 1; abel
      _ ≤ ‖(M_r, Q_r)‖ + ‖Y₁ τ - (M_r, Q_r)‖ := norm_add_le _ _
      _ ≤ B := by dsimp [B]; linarith
  obtain ⟨C, hC, C_vel, hC_vel, p₀, hp₀, htrack⟩ :=
    singleFreq_track_of_bounded_orbits hres pumping hr hB horb
  exact ⟨hharm, hpop, δ₀, hδ₀.1, C, hC, C_vel, hC_vel, p₀, hp₀, htrack⟩

/-- **Corollary `\label{cin}`(iii)**: when `‖pumping.resAmp‖ < P₀.c * r` and
`pumping.resAmp ≠ 0`, the nonzero-inversion harmonic state `(M_+, Q_+)` is
linearly stable, so both the global exponentially attracting bound near its
`PhasePoint` lift `X_r` and the uniform-in-time `O(p)` bound at `X₀ = X_r`
hold on `[0, ∞)`. -/
theorem corollary_cin_part3_nonzeroPlus {P₀ : MBEParams} (hres : P₀.Ω = P₀.ω)
    (pumping : QuasiperiodicPumping P₀.Ω) {r : ℝ} (hr : 0 < r)
    (hAe : pumping.resAmp ≠ 0) (hlt : ‖pumping.resAmp‖ < P₀.c * r) :
    let P₁ := P₀.withRatio 1 r one_pos hr
    let M_plus := harmonicNonzeroMPlus P₁ pumping.resAmp
    let Q_plus := harmonicNonzeroQPlus P₁ pumping.resAmp
    let X_r := liftNorthPhasePoint P₀ M_plus Q_plus
    ∃ δ_X > (0 : ℝ), ∃ p₀ > (0 : ℝ), ∃ μ > (0 : ℝ), ∃ C > (0 : ℝ),
      (∀ (p : ℝ) (hp : p ∈ Ioc (0 : ℝ) p₀) (X₀ : PhasePoint), X₀.dist X_r < δ_X →
        ∀ (X : ℝ → AmbientState), IsMBESolution (P₀.withRatio p r hp.1 hr) pumping.eval X →
        X 0 = X₀.toAmbient →
        ∀ t ≥ (0 : ℝ),
          (X t).2.2.1 ≠ 0 ∧
          ‖maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) M_plus‖ +
            ‖(X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) Q_plus‖ ≤
            C * (p + X₀.dist X_r * Real.exp (-p * μ * t)) ∧
          |populationInversion (X t).2.2.1 (X t).2.2.2 - popInversionStereo Q_plus| ≤
            2 * C * (p + X₀.dist X_r * Real.exp (-p * μ * t))) ∧
      (∀ (p : ℝ) (hp : p ∈ Ioc (0 : ℝ) p₀)
        (X : ℝ → AmbientState), IsMBESolution (P₀.withRatio p r hp.1 hr) pumping.eval X →
        X 0 = X_r.toAmbient →
        ∀ t ≥ (0 : ℝ),
          (X t).2.2.1 ≠ 0 ∧
          ‖maxwellComplex P₀ (X t).1 (X t).2.1 - rotComplex P₀.Ω (-t) M_plus‖ +
            ‖(X t).2.2.2 / (X t).2.2.1 - rotComplex P₀.Ω (-t) Q_plus‖ ≤ C * p ∧
          |populationInversion (X t).2.2.1 (X t).2.2.2 - popInversionStereo Q_plus| ≤
            2 * C * p) := by
  intro P₁ M_plus Q_plus X_r
  have hP₁_res : P₁.Ω = P₁.ω := hres
  have hP₁_p : 0 < P₁.p := one_pos
  have hlt' : ‖pumping.resAmp‖ < P₁.c * P₁.r := by
    have hr₁ : P₁.r = r := P₀.withRatio_r one_pos hr
    simpa only [P₁, MBEParams.withRatio_c, hr₁] using hlt
  have hM_eq : maxwellComplex P₀ X_r.A X_r.B = M_plus := by
    rw [maxwellComplex_def, liftNorthPhasePoint_A, liftNorthPhasePoint_B,
      mul_div_cancel_left₀ _ P₀.hΩ.ne', mul_comm Complex.I]
    exact Complex.re_add_im M_plus
  have hQ_eq : northStereo X_r.2.2 = Q_plus := northStereo_liftNorthPhasePoint P₀ M_plus Q_plus
  have hbounds := norm_harmonicNonzeroQ_bounds (P := P₁) hAe hlt'
  have hharm0 : avgResField P₁ pumping.resAmp (M_plus, Q_plus) = 0 :=
    (harmonicNonzero_iff hP₁_res hP₁_p hAe hbounds.1.ne).2 ⟨hlt', Or.inl ⟨rfl, rfl⟩⟩
  have hharm : avgResField P₁ pumping.resAmp
      (maxwellComplex P₀ X_r.A X_r.B, northStereo X_r.2.2) = 0 := by
    rw [hM_eq, hQ_eq]; exact hharm0
  have hstab0 : (avgResFDeriv P₁ pumping.resAmp M_plus Q_plus).IsHurwitzStable :=
    isHurwitzStable_avgResFDeriv_nonzeroPlus hP₁_res hP₁_p hAe hlt'
  have hstab : (avgResFDeriv P₁ pumping.resAmp
      (maxwellComplex P₀ X_r.A X_r.B) (northStereo X_r.2.2)).IsHurwitzStable := by
    rw [hM_eq, hQ_eq]; exact hstab0
  obtain ⟨δ_X, hδ_X, p₀, hp₀, μ, hμ, C, hC, hasymp⟩ :=
    singleFreq_linearlyStable_asymptotics hres pumping hr
      (liftNorthPhasePoint_C₁_ne_zero P₀ M_plus Q_plus) hharm hstab
  refine ⟨δ_X, hδ_X, p₀, hp₀, μ, hμ, C, hC, ?_, ?_⟩
  · intro p hp X₀ hdist X hX hX0 t ht
    obtain ⟨hC₁, hmain, hI⟩ := hasymp p hp X₀ hdist X hX hX0 t ht
    rw [hM_eq, hQ_eq] at hmain
    rw [hQ_eq] at hI
    exact ⟨hC₁, hmain, hI⟩
  · intro p hp X hX hX0 t ht
    have hself : X_r.dist X_r < δ_X := by rw [PhasePoint.dist_def, dist_self]; exact hδ_X
    obtain ⟨hC₁, hmain, hI⟩ := hasymp p hp X_r hself X hX hX0 t ht
    rw [hM_eq, hQ_eq, PhasePoint.dist_def, dist_self, zero_mul, add_zero] at hmain
    rw [hQ_eq, PhasePoint.dist_def, dist_self, zero_mul, add_zero] at hI
    exact ⟨hC₁, hmain, hI⟩

end CorollaryCin

end Papers.arxiv_2603_17888

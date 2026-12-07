module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Komech, E. A. Kopylova, "On
   single-frequency asymptotics for the Maxwell-Bloch equations: mixed states",
   arXiv:2603.18772v5, https://arxiv.org/abs/2603.18772v5. Original paper copyright (c) 2026
   A. I. Komech, E. A. Kopylova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2603_18772.Attraction

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases

/-!
# Main Single-Frequency Asymptotics Theorem (Theorem `\ref{t1}`)

Formalization of Section 8.2, Theorem `\ref{t1}`(i) & (ii) (`\eqref{intriad}`, `\eqref{intrias}`,
`\eqref{slo}`), and the Remark on lines 669–678 (necessity of the constraint $p / \gamma = r$)
of Komech and Kopylova, *On single-frequency asymptotics for the Maxwell--Bloch equations: mixed
states* (`arXiv:2603.18772v5`).

## Main declarations

- `avgField_congr_ratio`, `harmonicSet_congr_ratio`, `harmonicBranchPlus_congr_ratio`,
  `tubularNeighborhood_congr_ratio`, `attractionConst_congr_ratio`,
  `attractionRadiusThreshold_congr_ratio`: independence of the averaged vector field, harmonic
  manifolds $Z^r$, $Z^r_+$, tubular neighborhoods $D^r_d$, and attraction constants from
  $(p, \gamma)$ for fixed ratio $r = p / \gamma$.
- `mbeUniformRadius`, `norm_interaction_mem_closedBall`, `norm_avg_mem_closedBall`: uniform
  phase-space radius on `[0, \infty)` independent of $p \in (0, p_0]$ for fixed $r = p / \gamma$.
- `main_theorem_part1_bloch`, `main_theorem_part1_density`: Theorem `\ref{t1}`(i)
  (`\eqref{intriad}`) establishing $O(p^{1/2})$ adiabatic single-frequency asymptotics on
  $[0, L / p]$ (including $[0, p^{-1}]$) for initial states on $Z^r$.
- `main_theorem_part2_bloch`, `main_theorem_part2_density`: Theorem `\ref{t1}`(ii)
  (`\eqref{intrias}` and `\eqref{slo}`) establishing $O(p^{1/2} + d)$ single-frequency asymptotics
  on $[0, L / p]$ uniformly over $D^r_d = \mathcal{U}^r_d(2 s, \beta_r - 2 s)$ with
  $\mathbf{M}_* = -\mathbf{A}^e$ independent of $r$ and initial data, and
  $|D^r_d| = (\beta_r - 4 s) \pi^2 d^4 \sim d^4$.
- `counterexample_apriori_blowup_without_ratio`, `counterexample_asymptotics_fail_without_ratio`,
  `steady_state_depends_on_ratio`: formalization of the Remark on lines 669–678 showing failure
  of uniform a priori bounds and single-frequency asymptotics without $p / \gamma = r$.

## Source correspondence

- §1 / §8.2 (Theorem `\ref{t1}`(i), `\eqref{intriad}`): `main_theorem_part1_bloch`,
  `main_theorem_part1_density`.
- §1 / §8.2 (Theorem `\ref{t1}`(ii), `\eqref{intrias}`, `\eqref{slo}`): `main_theorem_part2_bloch`,
  `main_theorem_part2_density`.
- §1 (Remark, lines 669–678): `counterexample_apriori_blowup_without_ratio`,
  `counterexample_asymptotics_fail_without_ratio`, `steady_state_depends_on_ratio`.

## Formalization Notes

None (all constants and exponents in Theorem `\ref{t1}` hold as stated when $r = p / \gamma > 0$).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ComplexOrder ENNReal Matrix.Norms.Elementwise NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2603_18772

/-! ### 1. Ratio Invariance and Uniform Phase-Space Radius for Fixed $r = p / \gamma$ -/

section RatioInvariance

/-- For fixed `(Omega, omega, c, hbar, ratio)`, the averaged vector field
`avgField P A0` is completely independent of `(p, gamma)`. -/
theorem avgField_congr_ratio {P₁ P₂ : MBEParams} (hp₁ : P₁.p ≠ 0) (hp₂ : P₂.p ≠ 0)
    (hO : P₁.Omega = P₂.Omega) (hom : P₁.omega = P₂.omega) (hc : P₁.c = P₂.c)
    (hh : P₁.hbar = P₂.hbar) (hr : P₁.ratio = P₂.ratio) (A0 : ℂ) :
    avgField P₁ A0 = avgField P₂ A0 := by
  have hg1 : P₁.gamma1 = P₂.gamma1 := by
    rw [P₁.gamma1_eq_inv_ratio hp₁, P₂.gamma1_eq_inv_ratio hp₂, hr]
  have hk1 : P₁.kappa1 = P₂.kappa1 := by
    simp only [MBEParams.kappa1_def, hO, hom, hc]
  have hb : P₁.bParam = P₂.bParam := by
    simp only [MBEParams.bParam_def, hom, hc, hh]
  funext X
  exact avgField_congr_params hg1 hk1 hb A0 X

/-- `harmonicSet P A0` depends only on `(Omega, omega, c, hbar, ratio)` for `0 < P.p`. -/
theorem harmonicSet_congr_ratio {P₁ P₂ : MBEParams} (hp₁ : 0 < P₁.p) (hp₂ : 0 < P₂.p)
    (hO : P₁.Omega = P₂.Omega) (hom : P₁.omega = P₂.omega) (hc : P₁.c = P₂.c)
    (hh : P₁.hbar = P₂.hbar) (hr : P₁.ratio = P₂.ratio) (A0 : ℂ) :
    harmonicSet P₁ A0 = harmonicSet P₂ A0 := by
  have havg := avgField_congr_ratio hp₁.ne' hp₂.ne' hO hom hc hh hr A0
  ext ⟨M, S⟩
  rw [← isHarmonicState_iff_mem_union hp₁.ne', ← isHarmonicState_iff_mem_union hp₂.ne',
    isHarmonicState_iff, isHarmonicState_iff]
  have hf : avgMaxwellField P₁ M S = avgMaxwellField P₂ M S :=
    congrArg Prod.fst (congrFun havg (M, S))
  have hg : avgBlochField P₁ A0 M S = avgBlochField P₂ A0 M S :=
    congrArg Prod.snd (congrFun havg (M, S))
  rw [hf, hg]

/-- `harmonicBranchPlus P A0` depends only on `(Omega, omega, c, hbar, ratio)` for
`P₁.p ≠ 0, P₂.p ≠ 0`. -/
theorem harmonicBranchPlus_congr_ratio {P₁ P₂ : MBEParams} (hp₁ : P₁.p ≠ 0) (hp₂ : P₂.p ≠ 0)
    (hO : P₁.Omega = P₂.Omega) (hom : P₁.omega = P₂.omega) (hc : P₁.c = P₂.c)
    (hr : P₁.ratio = P₂.ratio) (A0 : ℂ) :
    harmonicBranchPlus P₁ A0 = harmonicBranchPlus P₂ A0 := by
  have hal : P₁.alphaR = P₂.alphaR := by
    simp only [MBEParams.alphaR_def, P₁.gamma1_eq_inv_ratio hp₁, P₂.gamma1_eq_inv_ratio hp₂,
      MBEParams.kappa1_def, hO, hom, hc, hr]
  ext ⟨M, S⟩
  simp only [mem_harmonicBranchPlus_iff, mem_harmonicBranchTwo_iff, hal]

/-- `betaR P A0` and `tubularNeighborhood P A0 a b d` depend only on
`(Omega, omega, c, hbar, ratio)` for `P₁.p ≠ 0, P₂.p ≠ 0`. -/
theorem tubularNeighborhood_congr_ratio {P₁ P₂ : MBEParams} (hp₁ : P₁.p ≠ 0) (hp₂ : P₂.p ≠ 0)
    (hO : P₁.Omega = P₂.Omega) (hom : P₁.omega = P₂.omega) (hc : P₁.c = P₂.c)
    (hr : P₁.ratio = P₂.ratio) (A0 : ℂ) (a b d : ℝ) :
    betaR P₁ A0 = betaR P₂ A0 ∧
      tubularNeighborhood P₁ A0 a b d = tubularNeighborhood P₂ A0 a b d := by
  have hal : P₁.alphaR = P₂.alphaR := by
    simp only [MBEParams.alphaR_def, P₁.gamma1_eq_inv_ratio hp₁, P₂.gamma1_eq_inv_ratio hp₂,
      MBEParams.kappa1_def, hO, hom, hc, hr]
  refine ⟨by simp [betaR_def, hal], ?_⟩
  ext X
  simp [mem_tubularNeighborhood_iff, hal]

/-- `attractionConst P s` depends only on `(Omega, omega, c, hbar)` (and in particular is
independent of `(p, gamma)`). -/
theorem attractionConst_congr_ratio {P₁ P₂ : MBEParams}
    (hO : P₁.Omega = P₂.Omega) (hom : P₁.omega = P₂.omega) (hc : P₁.c = P₂.c)
    (hh : P₁.hbar = P₂.hbar) (s : ℝ) :
    attractionConst P₁ s = attractionConst P₂ s := by
  have hk1 : P₁.kappa1 = P₂.kappa1 := by simp only [MBEParams.kappa1_def, hO, hom, hc]
  have hb : P₁.bParam = P₂.bParam := by simp only [MBEParams.bParam_def, hom, hc, hh]
  simp only [attractionConst_def, anchoredLyapMaxCoeff_def, anchoredLyapMinCoeff_def, hk1, hb]

/-- `attractionRadiusThreshold P A0 s` depends only on `(Omega, omega, c, hbar, ratio)` for
`P₁.p ≠ 0, P₂.p ≠ 0`. -/
theorem attractionRadiusThreshold_congr_ratio {P₁ P₂ : MBEParams} (hp₁ : P₁.p ≠ 0)
    (hp₂ : P₂.p ≠ 0) (hO : P₁.Omega = P₂.Omega) (hom : P₁.omega = P₂.omega)
    (hc : P₁.c = P₂.c) (hh : P₁.hbar = P₂.hbar) (hr : P₁.ratio = P₂.ratio)
    (A0 : ℂ) (s : ℝ) :
    attractionRadiusThreshold P₁ A0 s = attractionRadiusThreshold P₂ A0 s := by
  have hg1 : P₁.gamma1 = P₂.gamma1 := by
    rw [P₁.gamma1_eq_inv_ratio hp₁, P₂.gamma1_eq_inv_ratio hp₂, hr]
  have hk1 : P₁.kappa1 = P₂.kappa1 := by simp only [MBEParams.kappa1_def, hO, hom, hc]
  have hb : P₁.bParam = P₂.bParam := by simp only [MBEParams.bParam_def, hom, hc, hh]
  have hal : P₁.alphaR = P₂.alphaR := by simp only [MBEParams.alphaR_def, hg1, hk1]
  have hbeta : betaR P₁ A0 = betaR P₂ A0 := by simp only [betaR_def, hal]
  have htub : tubularRadiusThreshold P₁ A0 s (betaR P₁ A0 - s) =
      tubularRadiusThreshold P₂ A0 s (betaR P₂ A0 - s) := by
    simp only [tubularRadiusThreshold_def, hbeta, hal]
  have heps : lyapCrossCoeff P₁ = lyapCrossCoeff P₂ := by
    simp only [lyapCrossCoeff_def, hg1, hb, hk1]
  have hrate : attractionExpRate P₁ s = attractionExpRate P₂ s := by
    simp only [attractionExpRate_def, anchoredLyapMaxCoeff_def, hg1, heps, hk1, hb]
  have hcattr : attractionConst P₁ s = attractionConst P₂ s :=
    attractionConst_congr_ratio hO hom hc hh s
  simp only [attractionRadiusThreshold_def, hal, htub, heps, hcattr, hb, hrate]

/-- Uniform phase-space radius bounding both the physical/interaction trajectory `(Mint, Sint)`
and the averaged trajectory `(Mbar, Sbar)` on `[0, ∞)` across all `0 < P.p ≤ p₀` with
`P.ratio = r` and `‖M 0‖ ≤ R₀`, `S 0 ∈ blochBall`. -/
noncomputable def mbeUniformRadius (Omega c omega r p₀ R₀ : ℝ) : ℝ :=
  let a1 : ℝ := (1 / 4 : ℝ) * min 1 (Omega ^ 2)
  let a2 : ℝ := (3 / 4 : ℝ) * max 1 (Omega ^ 2)
  let gamma0 : ℝ := p₀ / r
  let db0 : ℝ := (2 * (c * omega) ^ 2 + 1) * 6 *
    (Omega ^ 2 + gamma0 ^ 2 + Omega * gamma0) / Omega ^ 2
  let k1 : ℝ := c * omega / Omega
  let g1 : ℝ := 1 / r
  let maxM2 : ℝ := max
    (max 1 (1 / Omega ^ 2) * ((a2 * (max 1 (Omega ^ 2) * R₀ ^ 2) + db0 * r ^ 2) / a1))
    (R₀ ^ 2 + (k1 / g1) ^ 2)
  max 1 (Real.sqrt maxM2)

/-- Uniform a priori ball containment `(Mint t, Sint t) ∈ closedBall 0 R` for all `t ≥ 0`. -/
theorem norm_interaction_mem_closedBall {P : MBEParams} (hp : 0 < P.p) {p₀ R₀ : ℝ}
    (hp_le : P.p ≤ p₀) (hR₀ : 0 ≤ R₀) {Ae : ℝ → ℝ} {M : ℝ → ℂ}
    {S : ℝ → EuclideanSpace ℝ (Fin 3)} (hSol : IsBlochMBESol P Ae M S)
    (hM0 : ‖M 0‖ ≤ R₀) (hS0 : S 0 ∈ blochBall) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    (toInteraction P t (M t, S t)) ∈
      Metric.closedBall 0 (mbeUniformRadius P.Omega P.c P.omega P.ratio p₀ R₀) := by
  have hr_pos : 0 < P.ratio := div_pos hp P.gamma_pos
  have hg_le : P.gamma ≤ p₀ / P.ratio := by
    rw [le_div_iff₀ hr_pos, MBEParams.ratio_def, mul_div_cancel₀ _ P.gamma_pos.ne']
    exact hp_le
  have hab0 : MBEParams.maxwellA (M 0) ^ 2 + P.maxwellB (M 0) ^ 2 ≤
      max 1 (P.Omega ^ 2) * R₀ ^ 2 := by
    have hnorm0 : MBEParams.maxwellA (M 0) ^ 2 + P.maxwellB (M 0) ^ 2 ≤
        max 1 (P.Omega ^ 2) * ‖M 0‖ ^ 2 := by
      have hsq : ‖M 0‖ ^ 2 = MBEParams.maxwellA (M 0) ^ 2 + (P.maxwellB (M 0) / P.Omega) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, MBEParams.maxwellA_apply,
          MBEParams.maxwellB_apply, mul_div_cancel_left₀ _ P.Omega_pos.ne', sq, sq]
      rw [hsq]
      nlinarith [le_max_left 1 (P.Omega ^ 2), le_max_right 1 (P.Omega ^ 2),
        sq_nonneg (MBEParams.maxwellA (M 0)), sq_nonneg (P.maxwellB (M 0) / P.Omega),
        show P.Omega ^ 2 * (P.maxwellB (M 0) / P.Omega) ^ 2 = P.maxwellB (M 0) ^ 2 by
          field_simp [P.Omega_pos.ne']]
    have hRsq : ‖M 0‖ ^ 2 ≤ R₀ ^ 2 := (sq_le_sq₀ (norm_nonneg _) hR₀).mpr hM0
    nlinarith [le_max_left (1 : ℝ) (P.Omega ^ 2)]
  have hS0_sq : ‖S 0‖ ^ 2 ≤ 1 := by
    simpa [one_pow] using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hS0
  have hdb := P.lyap_ratio_bound_uniform hg_le
  have ha1 : P.lyapA1 = (1 / 4 : ℝ) * min 1 (P.Omega ^ 2) := rfl
  have ha2 : P.lyapA2 = (3 / 4 : ℝ) * max 1 (P.Omega ^ 2) := rfl
  have ha1_pos : 0 < P.lyapA1 := P.lyapA1_pos
  have ha2_pos : 0 < P.lyapA2 := P.lyapA2_pos
  have hMsq : ‖M t‖ ^ 2 ≤ max 1 (1 / P.Omega ^ 2) *
      ((P.lyapA2 * (max 1 (P.Omega ^ 2) * R₀ ^ 2) +
        ((2 * (P.c * P.omega) ^ 2 + 1) * 6 *
          (P.Omega ^ 2 + (p₀ / P.ratio) ^ 2 + P.Omega * (p₀ / P.ratio)) / P.Omega ^ 2) *
          P.ratio ^ 2) / P.lyapA1) := by
    refine (hSol.maxwell_norm_sq_le ht).trans ?_
    gcongr
    nlinarith [div_nonneg P.lyapD_pos.le P.lyapB_pos.le]
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  have hM_int_norm : ‖(toInteraction P t (M t, S t)).1‖ = ‖M t‖ := by
    simp only [toInteraction_fst, norm_mul]
    rw [show Complex.I * (P.Omega : ℂ) * (t : ℂ) = ((P.Omega * t : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hS_int_norm : ‖(toInteraction P t (M t, S t)).2‖ = ‖S t‖ := by
    simp only [toInteraction_snd, norm_expVVec]
  rw [hM_int_norm, hS_int_norm]
  refine ⟨?_, ?_⟩
  · rw [mbeUniformRadius]
    refine (Real.le_sqrt_of_sq_le ?_).trans (le_max_right _ _)
    exact hMsq.trans (le_max_left _ _)
  · rw [hSol.norm_S_const ht, mbeUniformRadius]
    exact hS0.trans (le_max_left _ _)

/-- Uniform a priori ball containment `(Mbar t, Sbar t) ∈ closedBall 0 R` for all `t ≥ 0`. -/
theorem norm_avg_mem_closedBall {P : MBEParams} (hp : 0 < P.p) (p₀ : ℝ) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {A0 : ℂ} {Mbar : ℝ → ℂ} {Sbar : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hAvg : IsAveragedODESol P A0 Mbar Sbar) (hM0 : ‖Mbar 0‖ ≤ R₀) (hS0 : Sbar 0 ∈ blochBall)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    (Mbar t, Sbar t) ∈
      Metric.closedBall 0 (mbeUniformRadius P.Omega P.c P.omega P.ratio p₀ R₀) := by
  have hg1 : P.gamma1 = 1 / P.ratio := P.gamma1_eq_inv_ratio hp.ne'
  have hk1 : P.kappa1 = P.c * P.omega / P.Omega := rfl
  have hMsq : ‖Mbar t‖ ^ 2 ≤ R₀ ^ 2 + (P.kappa1 / P.gamma1) ^ 2 := by
    have hRsq : ‖Mbar 0‖ ^ 2 ≤ R₀ ^ 2 := (sq_le_sq₀ (norm_nonneg _) hR₀).mpr hM0
    linarith [hAvg.maxwell_norm_sq_le hp hS0 ht]
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_⟩
  · rw [mbeUniformRadius]
    refine (Real.le_sqrt_of_sq_le ?_).trans (le_max_right _ _)
    rw [hg1, hk1] at hMsq
    exact hMsq.trans (le_max_right _ _)
  · rw [hAvg.norm_S_const ht, mbeUniformRadius]
    exact hS0.trans (le_max_left _ _)

private lemma norm_densityMatrixOfBloch_sub_le (S₁ S₂ : EuclideanSpace ℝ (Fin 3)) :
    ‖densityMatrixOfBloch S₁ - densityMatrixOfBloch S₂‖ ≤ 2 * ‖S₁ - S₂‖ := by
  have hcoord : ∀ k : Fin 3, |S₁ k - S₂ k| ≤ ‖S₁ - S₂‖ := fun k ↦
    PiLp.norm_apply_le (S₁ - S₂) k
  rw [Matrix.norm_le_iff (by positivity), Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.sub_apply, densityMatrixOfBloch_apply_zero_zero,
    densityMatrixOfBloch_apply_zero_one, densityMatrixOfBloch_apply_one_zero,
    densityMatrixOfBloch_apply_one_one]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← sub_div, Complex.norm_div, Complex.norm_two,
      show (((1 + S₁ 2 : ℝ) : ℂ) - ((1 + S₂ 2 : ℝ) : ℂ)) = ((S₁ 2 - S₂ 2 : ℝ) : ℂ)
        by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ two_pos]
    linarith [hcoord 2, norm_nonneg (S₁ - S₂)]
  · rw [← sub_div, Complex.norm_div, Complex.norm_two]
    have hre : |((S₁ 0 : ℂ) - Complex.I * (S₁ 1 : ℂ) -
        ((S₂ 0 : ℂ) - Complex.I * (S₂ 1 : ℂ))).re| ≤ ‖S₁ - S₂‖ := by
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]; simpa using hcoord 0
    have him : |((S₁ 0 : ℂ) - Complex.I * (S₁ 1 : ℂ) -
        ((S₂ 0 : ℂ) - Complex.I * (S₂ 1 : ℂ))).im| ≤ ‖S₁ - S₂‖ := by
      rw [show ((S₁ 0 : ℂ) - Complex.I * (S₁ 1 : ℂ) - ((S₂ 0 : ℂ) - Complex.I * (S₂ 1 : ℂ))).im =
          -(S₁ 1 - S₂ 1) by simp; ring, abs_neg]
      exact hcoord 1
    have hnorm := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hre him)
    rw [div_le_iff₀ two_pos]; linarith [norm_nonneg (S₁ - S₂)]
  · rw [← sub_div, Complex.norm_div, Complex.norm_two]
    have hre : |((S₁ 0 : ℂ) + Complex.I * (S₁ 1 : ℂ) -
        ((S₂ 0 : ℂ) + Complex.I * (S₂ 1 : ℂ))).re| ≤ ‖S₁ - S₂‖ := by
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]; simpa using hcoord 0
    have him : |((S₁ 0 : ℂ) + Complex.I * (S₁ 1 : ℂ) -
        ((S₂ 0 : ℂ) + Complex.I * (S₂ 1 : ℂ))).im| ≤ ‖S₁ - S₂‖ := by
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re]; simpa using hcoord 1
    have hnorm := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hre him)
    rw [div_le_iff₀ two_pos]; linarith [norm_nonneg (S₁ - S₂)]
  · rw [← sub_div, Complex.norm_div, Complex.norm_two,
      show (((1 - S₁ 2 : ℝ) : ℂ) - ((1 - S₂ 2 : ℝ) : ℂ)) = ((-(S₁ 2 - S₂ 2) : ℝ) : ℂ)
        by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_neg, div_le_iff₀ two_pos]
    linarith [hcoord 2, norm_nonneg (S₁ - S₂)]

end RatioInvariance

/-! ### 2. Theorem `\ref{t1}`(i): Adiabatic Single-Frequency Asymptotics on $Z^r$ -/

section MainTheoremPart1

/-- **Theorem `\ref{t1}`(i) (`\eqref{intriad}`) — Complex–Bloch formulation**:
Assume $\Omega = \omega$ and quasiperiodic non-resonant pumping `Ae`. Fix $r = p / \gamma > 0$,
$p_0 > 0$, $R_0 \ge 0$, and $L \ge 0$. For any $0 < p \le p_0$ with $p / \gamma = r$ and any
harmonic state $(\overline{\mathbf{M}}, \overline{\mathbf{S}}) \in Z^r$ with
$\|\overline{\mathbf{M}}\| \le R_0$, the solution $(M(t), S(t))$ to the MBE starting at
$(M(0), S(0)) = (\overline{\mathbf{M}}, \overline{\mathbf{S}})$ satisfies for all
$t \in [0, L / p]$ (in particular $t \in [0, p^{-1}]$ for $L = 1$):
$$\|(M(t), S(t)) - (e^{-i\Omega t}\overline{\mathbf{M}}, e^{V_\Omega t}\overline{\mathbf{S}})\|
  \le C_1 \, p^{1/2},$$
where $C_1 = \mathrm{interactionOrderSqrtConst}(\Omega, c, \omega, \hbar, r, A^e, R, p_0, L)$
is independent of $p$ and $(\overline{\mathbf{M}}, \overline{\mathbf{S}})$. -/
theorem main_theorem_part1_bloch {P : MBEParams} (hp : 0 < P.p) {p₀ L R₀ : ℝ}
    (hp_le : P.p ≤ p₀) (hL : 0 ≤ L) (hR₀ : 0 ≤ R₀) (hres : P.Omega = P.omega)
    (Ae : QuasiperiodicPumping) (hAe : Ae.IsNonResonant P.Omega)
    {Mbar : ℂ} {Sbar : EuclideanSpace ℝ (Fin 3)}
    (hZ : (Mbar, Sbar) ∈ harmonicSet P Ae.A0) (hMbar_bd : ‖Mbar‖ ≤ R₀)
    {M : ℝ → ℂ} {S : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hSol : IsBlochMBESol P (Ae.eval P.Omega) M S)
    (hM0 : M 0 = Mbar) (hS0 : S 0 = Sbar)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (L / P.p)) :
    ‖(M t, S t) -
        (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * Mbar,
          expVVec P.Omega t Sbar)‖ ≤
      interactionOrderSqrtConst P.Omega P.c P.omega P.hbar P.ratio Ae
        (mbeUniformRadius P.Omega P.c P.omega P.ratio p₀ R₀) p₀ L * Real.sqrt P.p ∧
    ‖M t - Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * Mbar‖ +
        ‖S t - expVVec P.Omega t Sbar‖ ≤
      2 * interactionOrderSqrtConst P.Omega P.c P.omega P.hbar P.ratio Ae
        (mbeUniformRadius P.Omega P.c P.omega P.ratio p₀ R₀) p₀ L * Real.sqrt P.p := by
  have hSbar_ball : Sbar ∈ blochBall := by
    rcases hZ with h1 | h2
    · exact h1.1
    · exact h2.1
  have hAvg : IsAveragedODESol P Ae.A0 (fun _ ↦ Mbar) (fun _ ↦ Sbar) := by
    rw [isAveragedODESol_iff]
    refine ⟨continuousOn_const, continuousOn_const, fun u _ ↦ ?_⟩
    have hstat := (isHarmonicState_iff_mem_union hp.ne' Ae.A0 Mbar Sbar).mpr hZ
    rw [hstat.avgField_eq_zero, smul_zero]
    exact (hasDerivAt_const u (Mbar, Sbar)).hasDerivWithinAt
  let Mint : ℝ → ℂ := fun u ↦ (toInteraction P u (M u, S u)).1
  let Sint : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦ (toInteraction P u (M u, S u)).2
  have hInt : IsInteractionODESol P (Ae.eval P.Omega) Mint Sint :=
    (isBlochMBESol_iff_isInteractionODESol hp.ne' (Ae.eval P.Omega) M S).mp hSol
  have h0 : (Mint 0, Sint 0) = (Mbar, Sbar) := by
    ext <;> simp [Mint, Sint, toInteraction_def, hM0, hS0]
  have hsqrt := norm_interaction_sub_avg_le_order_sqrt hp hp_le hL hres Ae hAe hInt hAvg h0
    (fun u hu ↦ norm_interaction_mem_closedBall hp hp_le hR₀ hSol (hM0 ▸ hMbar_bd)
      (hS0 ▸ hSbar_ball) hu.1)
    (fun u hu ↦ norm_avg_mem_closedBall hp p₀ hR₀ hAvg hMbar_bd hSbar_ball hu.1)
    ht
  have hrec : (M t, S t) = fromInteraction P t (Mint t, Sint t) :=
    (fromInteraction_toInteraction P t (M t, S t)).symm
  have htarget : (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * Mbar,
      expVVec P.Omega t Sbar) = fromInteraction P t (Mbar, Sbar) := by
    simp [fromInteraction_def, hres]
  have htotal : ‖(M t, S t) -
      (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * Mbar,
        expVVec P.Omega t Sbar)‖ ≤
      interactionOrderSqrtConst P.Omega P.c P.omega P.hbar P.ratio Ae
        (mbeUniformRadius P.Omega P.c P.omega P.ratio p₀ R₀) p₀ L * Real.sqrt P.p := by
    rw [hrec, htarget, norm_fromInteraction_sub]
    exact hsqrt
  have h1 : ‖M t - Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * Mbar‖ ≤
      ‖(M t, S t) - (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * Mbar,
        expVVec P.Omega t Sbar)‖ :=
    norm_fst_le ((M t, S t) - (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * Mbar,
      expVVec P.Omega t Sbar))
  have h2 : ‖S t - expVVec P.Omega t Sbar‖ ≤
      ‖(M t, S t) - (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * Mbar,
        expVVec P.Omega t Sbar)‖ :=
    norm_snd_le ((M t, S t) - (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * Mbar,
      expVVec P.Omega t Sbar))
  exact ⟨htotal, by linarith⟩

/-- **Theorem `\ref{t1}`(i) (`\eqref{intriad}`) — Density-matrix formulation**:
For any `IsMBEDensitySol P omega1 (Ae.eval P.Omega) A B ρ` starting at a harmonic state
$(M(0), S(0)) = (\overline{\mathbf{M}}, \overline{\mathbf{S}}) \in Z^r$, both the Maxwell--Bloch
asymptotics `\eqref{intriad}` and the density-matrix precession bound
$\|\rho(t) - \frac{1}{2}(E + (e^{V_\Omega t}\overline{\mathbf{S}})\cdot \sigma)\| \le 2 C_1 p^{1/2}$
hold for all $t \in [0, L / p]$. -/
theorem main_theorem_part1_density {P : MBEParams} (hp : 0 < P.p) (omega1 : ℝ) {p₀ L R₀ : ℝ}
    (hp_le : P.p ≤ p₀) (hL : 0 ≤ L) (hR₀ : 0 ≤ R₀) (hres : P.Omega = P.omega)
    (Ae : QuasiperiodicPumping) (hAe : Ae.IsNonResonant P.Omega)
    {Mbar : ℂ} {Sbar : EuclideanSpace ℝ (Fin 3)}
    (hZ : (Mbar, Sbar) ∈ harmonicSet P Ae.A0) (hMbar_bd : ‖Mbar‖ ≤ R₀)
    {A B : ℝ → ℝ} {ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hSol : IsMBEDensitySol P omega1 (Ae.eval P.Omega) A B ρ)
    (hM0 : P.maxwellAmp (A 0) (B 0) = Mbar) (hS0 : blochOfDensityMatrix (ρ 0) = Sbar)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (L / P.p)) :
    let M : ℝ → ℂ := fun u ↦ P.maxwellAmp (A u) (B u)
    let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦ blochOfDensityMatrix (ρ u)
    ‖(M t, S t) -
        (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * Mbar,
          expVVec P.Omega t Sbar)‖ ≤
      interactionOrderSqrtConst P.Omega P.c P.omega P.hbar P.ratio Ae
        (mbeUniformRadius P.Omega P.c P.omega P.ratio p₀ R₀) p₀ L * Real.sqrt P.p ∧
    ‖ρ t - densityMatrixOfBloch (expVVec P.Omega t Sbar)‖ ≤
      2 * interactionOrderSqrtConst P.Omega P.c P.omega P.hbar P.ratio Ae
        (mbeUniformRadius P.Omega P.c P.omega P.ratio p₀ R₀) p₀ L * Real.sqrt P.p := by
  obtain ⟨hBloch, _, hρ_eq⟩ := hSol.to_isBlochMBESol
  obtain ⟨h1, _⟩ := main_theorem_part1_bloch hp hp_le hL hR₀ hres Ae hAe hZ hMbar_bd
    hBloch hM0 hS0 ht
  refine ⟨h1, ?_⟩
  rw [hρ_eq t ht.1]
  have hS_norm : ‖blochOfDensityMatrix (ρ t) - expVVec P.Omega t Sbar‖ ≤
      ‖(P.maxwellAmp (A t) (B t), blochOfDensityMatrix (ρ t)) -
        (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * Mbar,
          expVVec P.Omega t Sbar)‖ :=
    norm_snd_le ((P.maxwellAmp (A t) (B t), blochOfDensityMatrix (ρ t)) -
      (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * Mbar,
        expVVec P.Omega t Sbar))
  calc ‖densityMatrixOfBloch (blochOfDensityMatrix (ρ t)) -
          densityMatrixOfBloch (expVVec P.Omega t Sbar)‖
      ≤ 2 * ‖blochOfDensityMatrix (ρ t) - expVVec P.Omega t Sbar‖ :=
        norm_densityMatrixOfBloch_sub_le _ _
    _ ≤ 2 * (interactionOrderSqrtConst P.Omega P.c P.omega P.hbar P.ratio Ae
          (mbeUniformRadius P.Omega P.c P.omega P.ratio p₀ R₀) p₀ L * Real.sqrt P.p) :=
        mul_le_mul_of_nonneg_left (hS_norm.trans h1) (by norm_num)
    _ = 2 * interactionOrderSqrtConst P.Omega P.c P.omega P.hbar P.ratio Ae
          (mbeUniformRadius P.Omega P.c P.omega P.ratio p₀ R₀) p₀ L * Real.sqrt P.p := by
        ring

end MainTheoremPart1

/-! ### 3. Theorem `\ref{t1}`(ii): Single-Frequency Asymptotics in $D^r_d$ -/

section MainTheoremPart2

/-- **Theorem `\ref{t1}`(ii) (`\eqref{intrias}` and `\eqref{slo}`) — Complex–Bloch formulation**:
Assume $\Omega = \omega$, quasiperiodic non-resonant pumping `Ae`, and $c r > \|\mathbf{A}^e\|$.
Fix $s \in (0, \beta_r / 4)$, $0 \le d \le \mathrm{attractionRadiusThreshold}$, $0 < p \le p_0$
with $p / \gamma = r$, and $L \ge 0$. For any solution $(M(t), S(t))$ to the MBE starting in
$D^r_d = \mathcal{U}^r_d(2 s, \beta_r - 2 s)$, there exists a curve
$(\mathbf{M}_*, \mathbf{S}_*(t)) \in Z^r_+$ with $\mathbf{M}_* = -\mathbf{A}^e$ independent of
$r, p, \gamma, t$, and initial data such that for all $t \in [0, L / p]$:
$$\|(M(t), S(t)) - (e^{-i\Omega t}(-\mathbf{A}^e), e^{V_\Omega t}\mathbf{S}_*(t))\|
  \le C_1 \, p^{1/2} + C_{\mathrm{attr}}(s) \, d,$$
and the 5D Lebesgue measure of $D^r_d$ satisfies
$|D^r_d| = (\beta_r - 4 s) \pi^2 d^4 \sim d^4$ as $d \to 0$. -/
theorem main_theorem_part2_bloch {P : MBEParams} (hp : 0 < P.p) {p₀ L : ℝ}
    (hp_le : P.p ≤ p₀) (hL : 0 ≤ L) (hres : P.Omega = P.omega)
    (Ae : QuasiperiodicPumping) (hAe : Ae.IsNonResonant P.Omega)
    (hcr : ‖Ae.A0‖ < P.c * P.ratio) {s : ℝ} (hs : s ∈ Ioo 0 (betaR P Ae.A0 / 4))
    {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ attractionRadiusThreshold P Ae.A0 s)
    {M : ℝ → ℂ} {S : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hSol : IsBlochMBESol P (Ae.eval P.Omega) M S)
    (hinit : (M 0, S 0) ∈ tubularNeighborhood P Ae.A0 (2 * s) (betaR P Ae.A0 - 2 * s) d) :
    ∃ S_star : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t ∈ Icc (0 : ℝ) (L / P.p),
        (-Ae.A0, S_star t) ∈ harmonicBranchPlus P Ae.A0 ∧
        ‖(M t, S t) -
            (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * (-Ae.A0),
              expVVec P.Omega t (S_star t))‖ ≤
          interactionOrderSqrtConst P.Omega P.c P.omega P.hbar P.ratio Ae
            (mbeUniformRadius P.Omega P.c P.omega P.ratio p₀ (‖Ae.A0‖ + 1)) p₀ L *
            Real.sqrt P.p + attractionConst P s * d ∧
        ‖M t - Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * (-Ae.A0)‖ +
            ‖S t - expVVec P.Omega t (S_star t)‖ ≤
          2 * (interactionOrderSqrtConst P.Omega P.c P.omega P.hbar P.ratio Ae
            (mbeUniformRadius P.Omega P.c P.omega P.ratio p₀ (‖Ae.A0‖ + 1)) p₀ L *
            Real.sqrt P.p + attractionConst P s * d)) ∧
      volume (tubularNeighborhood P Ae.A0 (2 * s) (betaR P Ae.A0 - 2 * s) d) =
        ENNReal.ofReal ((betaR P Ae.A0 - 4 * s) * Real.pi ^ 2 * d ^ 4) := by
  have hlt : |P.alphaR| * ‖Ae.A0‖ < 1 :=
    abs_alphaR_mul_norm_lt_one_of_res hp hres hcr
  have hsub_tub : tubularNeighborhood P Ae.A0 (2 * s) (betaR P Ae.A0 - 2 * s) d ⊆
      tubularNeighborhood P Ae.A0 s (betaR P Ae.A0 - s) d := by
    intro X hX; rw [mem_tubularNeighborhood_iff] at hX ⊢
    exact ⟨⟨by linarith [hs.1, hX.1.1], by linarith [hs.1, hX.1.2]⟩, hX.2⟩
  have htub_th : d ≤ tubularRadiusThreshold P Ae.A0 s (betaR P Ae.A0 - s) :=
    hd.trans (min_le_left _ _)
  have hs_lt : s < betaR P Ae.A0 - s := by linarith [hs.1, hs.2]
  have hS0_ball : S 0 ∈ blochBall :=
    (tubularNeighborhood_subset_blochBall hlt.le hs.1 hs_lt.le hd0 htub_th
      (M 0, S 0) (hsub_tub hinit)).1
  have hM0_bd : ‖M 0‖ ≤ ‖Ae.A0‖ + 1 := by
    have h2 := (mem_tubularNeighborhood_iff.mp hinit).2
    rw [Prod.norm_def, max_le_iff] at h2
    have hd_le_one : d ≤ 1 := by
      have h1 : d ≤ tubularRadiusThreshold P Ae.A0 s (betaR P Ae.A0 - s) := htub_th
      have h2' : tubularRadiusThreshold P Ae.A0 s (betaR P Ae.A0 - s) ≤ s := min_le_left _ _
      have hbeta_le : betaR P Ae.A0 ≤ 1 := by
        rw [betaR_def, Real.sqrt_le_iff]
        exact ⟨zero_le_one, by nlinarith [sq_nonneg (P.alphaR * ‖Ae.A0‖)]⟩
      linarith [hs.1, hs.2]
    have htri : ‖M 0‖ ≤ ‖M 0 + Ae.A0‖ + ‖Ae.A0‖ := by
      simpa [sub_add_cancel] using norm_sub_le (M 0 + Ae.A0) Ae.A0
    linarith [h2.1]
  obtain ⟨Mbar, Sbar, hAvg, hMbar0, hSbar0, _⟩ :=
    existsUnique_isAveragedODESol hp Ae.A0 (M 0) hS0_ball
  have hAvg_init : (Mbar 0, Sbar 0) ∈
      tubularNeighborhood P Ae.A0 (2 * s) (betaR P Ae.A0 - 2 * s) d := by
    rw [hMbar0, hSbar0]; exact hinit
  have hattr := branchPlus_exponential_attraction hp hlt hs hd0 hd hAvg hAvg_init
  let Mint : ℝ → ℂ := fun u ↦ (toInteraction P u (M u, S u)).1
  let Sint : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦ (toInteraction P u (M u, S u)).2
  have hInt : IsInteractionODESol P (Ae.eval P.Omega) Mint Sint :=
    (isBlochMBESol_iff_isInteractionODESol hp.ne' (Ae.eval P.Omega) M S).mp hSol
  have h0 : (Mint 0, Sint 0) = (Mbar 0, Sbar 0) := by
    ext <;> simp [Mint, Sint, toInteraction_def, hMbar0, hSbar0]
  have hR₀ : 0 ≤ ‖Ae.A0‖ + 1 := by positivity
  refine ⟨fun t ↦ (branchTwoPoint P Ae.A0 (Sbar t 2)).2, fun t ht ↦ ?_, ?_⟩
  · obtain ⟨_, hmem, hdist, _⟩ := hattr t ht.1
    have hsqrt := norm_interaction_sub_avg_le_order_sqrt hp hp_le hL hres Ae hAe hInt hAvg h0
      (fun u hu ↦ norm_interaction_mem_closedBall hp hp_le hR₀ hSol hM0_bd hS0_ball hu.1)
      (fun u hu ↦ norm_avg_mem_closedBall hp p₀ hR₀ hAvg (hMbar0 ▸ hM0_bd)
        (hSbar0 ▸ hS0_ball) hu.1)
      ht
    have hexp_le : Real.exp (-(P.p * attractionExpRate P s) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have := mul_pos hp (attractionExpRate_pos hp hs.1)
        nlinarith [ht.1])
    have hdist_d : ‖(Mbar t, Sbar t) - branchTwoPoint P Ae.A0 (Sbar t 2)‖ ≤
        attractionConst P s * d :=
      hdist.trans (by nlinarith [mul_nonneg (attractionConst_pos P hs.1).le hd0])
    have hrec : (M t, S t) = fromInteraction P t (Mint t, Sint t) :=
      (fromInteraction_toInteraction P t (M t, S t)).symm
    have htarget : (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * (-Ae.A0),
        expVVec P.Omega t (branchTwoPoint P Ae.A0 (Sbar t 2)).2) =
        fromInteraction P t (branchTwoPoint P Ae.A0 (Sbar t 2)) := by
      simp [fromInteraction_def, branchTwoPoint_fst, hres]
    have htotal : ‖(M t, S t) -
        (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * (-Ae.A0),
          expVVec P.Omega t (branchTwoPoint P Ae.A0 (Sbar t 2)).2)‖ ≤
        interactionOrderSqrtConst P.Omega P.c P.omega P.hbar P.ratio Ae
          (mbeUniformRadius P.Omega P.c P.omega P.ratio p₀ (‖Ae.A0‖ + 1)) p₀ L *
          Real.sqrt P.p + attractionConst P s * d := by
      rw [hrec, htarget, norm_fromInteraction_sub]
      calc ‖(Mint t, Sint t) - branchTwoPoint P Ae.A0 (Sbar t 2)‖
          ≤ ‖(Mint t, Sint t) - (Mbar t, Sbar t)‖ +
              ‖(Mbar t, Sbar t) - branchTwoPoint P Ae.A0 (Sbar t 2)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := add_le_add hsqrt hdist_d
    refine ⟨by simpa [branchTwoPoint_fst] using hmem, htotal, ?_⟩
    have h1 : ‖M t - Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * (-Ae.A0)‖ ≤
        ‖(M t, S t) - (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * (-Ae.A0),
          expVVec P.Omega t (branchTwoPoint P Ae.A0 (Sbar t 2)).2)‖ :=
      norm_fst_le ((M t, S t) - (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * (-Ae.A0),
        expVVec P.Omega t (branchTwoPoint P Ae.A0 (Sbar t 2)).2))
    have h2 : ‖S t - expVVec P.Omega t (branchTwoPoint P Ae.A0 (Sbar t 2)).2‖ ≤
        ‖(M t, S t) - (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * (-Ae.A0),
          expVVec P.Omega t (branchTwoPoint P Ae.A0 (Sbar t 2)).2)‖ :=
      norm_snd_le ((M t, S t) - (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * (-Ae.A0),
        expVVec P.Omega t (branchTwoPoint P Ae.A0 (Sbar t 2)).2))
    linarith
  · rw [volume_tubularNeighborhood P Ae.A0 (by linarith [hs.1, hs.2]) hd0]
    congr 1; ring

/-- **Theorem `\ref{t1}`(ii) (`\eqref{intrias}` and `\eqref{slo}`) — Density-matrix formulation**:
For any `IsMBEDensitySol P omega1 (Ae.eval P.Omega) A B ρ` starting in $D^r_d$, both the
Maxwell--Bloch asymptotics `\eqref{intrias}` and the density-matrix asymptotics hold on
$[0, L / p]$. -/
theorem main_theorem_part2_density {P : MBEParams} (hp : 0 < P.p) (omega1 : ℝ) {p₀ L : ℝ}
    (hp_le : P.p ≤ p₀) (hL : 0 ≤ L) (hres : P.Omega = P.omega)
    (Ae : QuasiperiodicPumping) (hAe : Ae.IsNonResonant P.Omega)
    (hcr : ‖Ae.A0‖ < P.c * P.ratio) {s : ℝ} (hs : s ∈ Ioo 0 (betaR P Ae.A0 / 4))
    {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ attractionRadiusThreshold P Ae.A0 s)
    {A B : ℝ → ℝ} {ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hSol : IsMBEDensitySol P omega1 (Ae.eval P.Omega) A B ρ)
    (hinit : (P.maxwellAmp (A 0) (B 0), blochOfDensityMatrix (ρ 0)) ∈
      tubularNeighborhood P Ae.A0 (2 * s) (betaR P Ae.A0 - 2 * s) d) :
    ∃ S_star : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t ∈ Icc (0 : ℝ) (L / P.p),
        (-Ae.A0, S_star t) ∈ harmonicBranchPlus P Ae.A0 ∧
        ‖(P.maxwellAmp (A t) (B t), blochOfDensityMatrix (ρ t)) -
            (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * (-Ae.A0),
              expVVec P.Omega t (S_star t))‖ ≤
          interactionOrderSqrtConst P.Omega P.c P.omega P.hbar P.ratio Ae
            (mbeUniformRadius P.Omega P.c P.omega P.ratio p₀ (‖Ae.A0‖ + 1)) p₀ L *
            Real.sqrt P.p + attractionConst P s * d ∧
        ‖ρ t - densityMatrixOfBloch (expVVec P.Omega t (S_star t))‖ ≤
          2 * (interactionOrderSqrtConst P.Omega P.c P.omega P.hbar P.ratio Ae
            (mbeUniformRadius P.Omega P.c P.omega P.ratio p₀ (‖Ae.A0‖ + 1)) p₀ L *
            Real.sqrt P.p + attractionConst P s * d)) ∧
      volume (tubularNeighborhood P Ae.A0 (2 * s) (betaR P Ae.A0 - 2 * s) d) =
        ENNReal.ofReal ((betaR P Ae.A0 - 4 * s) * Real.pi ^ 2 * d ^ 4) := by
  obtain ⟨hBloch, _, hρ_eq⟩ := hSol.to_isBlochMBESol
  obtain ⟨S_star, hpts, hvol⟩ := main_theorem_part2_bloch hp hp_le hL hres Ae hAe hcr hs hd0 hd
    hBloch hinit
  refine ⟨S_star, fun t ht ↦ ?_, hvol⟩
  obtain ⟨hmem, h1, _⟩ := hpts t ht
  refine ⟨hmem, h1, ?_⟩
  rw [hρ_eq t ht.1]
  have hS_norm : ‖blochOfDensityMatrix (ρ t) - expVVec P.Omega t (S_star t)‖ ≤
      ‖(P.maxwellAmp (A t) (B t), blochOfDensityMatrix (ρ t)) -
        (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * (-Ae.A0),
          expVVec P.Omega t (S_star t))‖ :=
    norm_snd_le ((P.maxwellAmp (A t) (B t), blochOfDensityMatrix (ρ t)) -
      (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * (-Ae.A0),
        expVVec P.Omega t (S_star t)))
  exact (norm_densityMatrixOfBloch_sub_le _ _).trans
    (mul_le_mul_of_nonneg_left (hS_norm.trans h1) (by norm_num))

end MainTheoremPart2

/-! ### 4. Remark (Lines 669–678): Necessity of the Constraint $p / \gamma = r$ -/

section NecessityOfRatioConstraint

/-- Unit-normalized `MBEParams` ($\Omega = \omega = c = \hbar = 1$) for arbitrary $p$ and
$\gamma > 0$. -/
noncomputable def unitMBEParams (p gamma : ℝ) (hg : 0 < gamma) : MBEParams where
  Omega := 1
  omega := 1
  c := 1
  hbar := 1
  p := p
  gamma := gamma
  Omega_pos := one_pos
  omega_pos := one_pos
  c_pos := one_pos
  hbar_pos := one_pos
  gamma_pos := hg

/-- **Remark (lines 669–678), Part 1**: Without the constraint $p / \gamma = r$, no uniform
a priori bound on $\|M(t)\|$ holds across $p > 0$ for fixed $\gamma = 1 > 0$. Specifically, for
zero pumping $A^e \equiv 0$, fixed $\gamma = 1$, and initial state $(M(0), S(0)) = (0, e_2)$, as
$p = q^3 \to \infty$ ($q \in \mathbb{N}$), the unique MBE solution satisfies
$\max_{t \in [0, 1]} \|M(t)\| \ge q / 20 \to \infty$. -/
theorem counterexample_apriori_blowup_without_ratio :
    ∀ R_bound : ℝ, ∃ (p : ℝ), 0 < p ∧ ∃ (M : ℝ → ℂ) (S : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsBlochMBESol (unitMBEParams p 1 one_pos) (fun _ ↦ 0) M S ∧
      M 0 = 0 ∧ S 0 = WithLp.toLp 2 ![0, 1, 0] ∧
      ∃ t ∈ Icc (0 : ℝ) 1, R_bound < ‖M t‖ := by
  intro R_bound
  obtain ⟨q, hq_gt⟩ := exists_nat_gt (max 10 (20 * R_bound))
  have hq_ge : (10 : ℝ) ≤ (q : ℝ) := (le_max_left _ _).trans hq_gt.le
  have hq_R : 20 * R_bound < (q : ℝ) := (max_lt_iff.mp hq_gt).2
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  let p : ℝ := (q : ℝ) ^ 3
  have hq2 : (100 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith [hq_ge]
  have hp_eq : p = (q : ℝ) * (q : ℝ) ^ 2 := by dsimp only [p]; ring
  have hp : 0 < p := by positivity
  let P := unitMBEParams p 1 one_pos
  obtain ⟨M, S, hSol, hM0, hS0, _⟩ :=
    existsUnique_isBlochMBESol P continuousOn_const 0 (WithLp.toLp 2 ![0, 1, 0])
  refine ⟨p, hp, M, S, hSol, hM0, hS0, ?_⟩
  let T : ℝ := 1 / (10 * (q : ℝ) ^ 2)
  have hT_pos : 0 < T := by positivity
  have hT_le_one : T ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  let A : ℝ → ℝ := fun t ↦ MBEParams.maxwellA (M t)
  let B : ℝ → ℝ := fun t ↦ P.maxwellB (M t)
  have hM_eq : (fun t ↦ P.maxwellAmp (A t) (B t)) = M :=
    funext fun t ↦ P.maxwellAmp_maxwellA_maxwellB (M t)
  have hab := (isBlochMBESol_iff_ab P (fun _ ↦ 0) A B S).mp (hM_eq ▸ hSol)
  have hA0 : A 0 = 0 := by simp [A, hM0]
  have hB0 : B 0 = 0 := by simp [B, hM0]
  have hS_norm : ∀ t ∈ Ici (0 : ℝ), ‖S t‖ = 1 := fun t ht ↦ by
    rw [hSol.norm_S_const ht, hS0, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp
  -- On `[0, T]`, `|B t| ≤ (q : ℝ) / 5` holds throughout.
  let Bmax : ℝ := (q : ℝ) / 5
  have hBmax_pos : 0 < Bmax := by positivity
  have hB_bound : ∀ t ∈ Icc (0 : ℝ) T, |B t| ≤ Bmax := by
    intro t ht
    by_contra hnot
    let G : Set ℝ := {u ∈ Icc 0 t | Bmax ≤ |B u|}
    have hG_closed : IsClosed G :=
      (hab.2.1.mono Icc_subset_Ici_self).norm.preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Ici
    have hG_bdd : BddBelow G := ⟨(0 : ℝ), fun _ (h : _ ∈ G) ↦ h.1.1⟩
    let tstar := sInf G
    have hmem : tstar ∈ G :=
      hG_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, (not_le.mp hnot).le⟩ hG_bdd
    have hts_pos : 0 < tstar := lt_of_le_of_ne hmem.1.1 (fun h ↦ by
      have : |B 0| = 0 := by simp [hB0]
      linarith [h ▸ hmem.2])
    have hB_le_ts : ∀ u ∈ Icc (0 : ℝ) tstar, |B u| ≤ Bmax := by
      intro u hu
      rcases eq_or_lt_of_le hu.2 with rfl | hx_lt
      · have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT hts_pos]; infer_instance
        have hlt_Ico : ∀ x ∈ Ico (0 : ℝ) tstar, |B x| < Bmax := fun x hx ↦ by
          by_contra hn
          exact (not_le_of_gt hx.2) (csInf_le hG_bdd
            ⟨⟨hx.1, hx.2.le.trans hmem.1.2⟩, not_lt.mp hn⟩)
        have hcont : ContinuousWithinAt (fun x ↦ |B x|) (Ico 0 tstar) tstar :=
          ((hab.2.1 tstar hu.1).norm).mono (fun _ (hx : _ ∈ Ico (0 : ℝ) tstar) ↦ hx.1)
        exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun x hx ↦ (hlt_Ico x hx).le)
      · by_contra hn
        exact (not_lt_of_ge (csInf_le hG_bdd
          ⟨⟨hu.1, hu.2.trans hmem.1.2⟩, (not_le.mp hn).le⟩)) hx_lt
    have hA_le_ts : ∀ u ∈ Icc (0 : ℝ) tstar, |A u| ≤ Bmax * T := fun u hu ↦ by
      have h1 := (convex_Icc (0 : ℝ) tstar).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := A) (f' := B) (C := Bmax)
        (fun x (hx : x ∈ Icc (0 : ℝ) tstar) ↦ ((hab.2.2.2 x hx.1).1).mono Icc_subset_Ici_self)
        hB_le_ts ⟨le_rfl, hts_pos.le⟩ hu
      rw [sub_zero, hA0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
      have hu_le_T : u ≤ T := hu.2.trans (hmem.1.2.trans ht.2)
      calc |A u| ≤ Bmax * |u| := h1
        _ = Bmax * u := by rw [abs_of_nonneg hu.1]
        _ ≤ Bmax * T := mul_le_mul_of_nonneg_left hu_le_T hBmax_pos.le
    have hB_deriv_le : ∀ u ∈ Icc (0 : ℝ) tstar, |(-P.Omega ^ 2 * A u - P.gamma * B u +
        P.c * (P.kappa * S u 1))| ≤ (3 / 2 : ℝ) * p := fun u hu ↦ by
      have hS1 : |S u 1| ≤ 1 := by
        simpa [hS_norm u hu.1] using PiLp.norm_apply_le (S u) 1
      have hP : P.Omega = 1 ∧ P.gamma = 1 ∧ P.c = 1 ∧ P.kappa = p := by
        simp [P, unitMBEParams, MBEParams.kappa_def]
      rw [hP.1, hP.2.1, hP.2.2.1, hP.2.2.2]
      have hA1 : |A u| ≤ 1 / 2 := by
        have hBT : Bmax * T = 1 / (50 * (q : ℝ)) := by
          dsimp only [Bmax, T]; field_simp [hq_pos.ne']; ring
        have h1 : 1 / (50 * (q : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
        linarith [hA_le_ts u hu]
      have hB1 : |B u| ≤ Bmax := hB_le_ts u hu
      have hAB_le : (1 / 2 : ℝ) + Bmax ≤ p / 2 := by
        dsimp only [Bmax]; nlinarith [hq_ge, hq2, hp_eq]
      calc |-(1 : ℝ) ^ 2 * A u - 1 * B u + 1 * (p * S u 1)|
          = |-A u - B u + p * S u 1| := by ring_nf
        _ ≤ |A u| + |B u| + p * |S u 1| := by
            have := abs_add_le (-A u - B u) (p * S u 1)
            have := abs_sub (-A u) (B u)
            rw [abs_neg, abs_mul, abs_of_pos hp] at *
            linarith
        _ ≤ (1 / 2 + Bmax) + p * 1 := by linarith [mul_le_mul_of_nonneg_left hS1 hp.le]
        _ ≤ (3 / 2 : ℝ) * p := by linarith
    have hB_ts_lt : |B tstar| < Bmax := by
      have h1 := (convex_Icc (0 : ℝ) tstar).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := B) (f' := fun x ↦ -P.Omega ^ 2 * A x - P.gamma * B x + P.c * (P.kappa * S x 1))
        (C := (3 / 2 : ℝ) * p)
        (fun x (hx : x ∈ Icc (0 : ℝ) tstar) ↦ ((hab.2.2.2 x hx.1).2.1).mono Icc_subset_Ici_self)
        hB_deriv_le ⟨le_rfl, hts_pos.le⟩ ⟨hts_pos.le, le_rfl⟩
      rw [sub_zero, hB0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hts_pos] at h1
      have hts_le_T : tstar ≤ T := hmem.1.2.trans ht.2
      have hprod : ((3 / 2 : ℝ) * p) * T < Bmax := by
        have hval : ((3 / 2 : ℝ) * p) * T = 3 * (q : ℝ) / 20 := by
          dsimp only [p, T]; field_simp [hq_pos.ne']; ring
        rw [hval]
        dsimp only [Bmax]
        linarith
      nlinarith
    linarith [hmem.2]
  -- Consequently `|A t| ≤ 1 / (50 * q)` on `[0, T]`, so `S t 1 ≥ 3 / 4` and `B T ≥ q / 20`.
  have hA_small : ∀ t ∈ Icc (0 : ℝ) T, |A t| ≤ 1 / (50 * (q : ℝ)) := fun t ht ↦ by
    have h1 := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := A) (f' := B) (C := Bmax)
      (fun x (hx : x ∈ Icc (0 : ℝ) T) ↦ ((hab.2.2.2 x hx.1).1).mono Icc_subset_Ici_self)
      hB_bound ⟨le_rfl, hT_pos.le⟩ ht
    rw [sub_zero, hA0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at h1
    have hBT : Bmax * T = 1 / (50 * (q : ℝ)) := by
      dsimp only [Bmax, T]; field_simp [hq_pos.ne']; ring
    have h2 : Bmax * t ≤ Bmax * T := mul_le_mul_of_nonneg_left ht.2 hBmax_pos.le
    linarith
  have hS1_ge : ∀ t ∈ Icc (0 : ℝ) T, (3 / 4 : ℝ) ≤ S t 1 := fun t ht ↦ by
    have hS1_d : ∀ u ∈ Icc (0 : ℝ) T,
        ‖euclidCross (thetaVec P (P.couplingAmp (A u) 0)) (S u)‖ ≤
          (q : ℝ) ^ 2 / 25 + 1 := fun u hu ↦ by
      have hth_norm : ‖thetaVec P (P.couplingAmp (A u) 0)‖ ≤ (q : ℝ) ^ 2 / 25 + 1 := by
        have hP : P.kappa = p ∧ P.c = 1 ∧ P.hbar = 1 ∧ P.omega = 1 := by
          simp [P, unitMBEParams, MBEParams.kappa_def]
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp only [thetaVec_apply_zero, thetaVec_apply_one, thetaVec_apply_two,
          MBEParams.couplingAmp_def, add_zero, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, div_one,
          Real.norm_eq_abs, sq_abs]
        have ha : |2 * (p * A u)| ≤ (q : ℝ) ^ 2 / 25 := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hp]
          have := hA_small u hu
          have hid : 2 * (p * (1 / (50 * (q : ℝ)))) = (q : ℝ) ^ 2 / 25 := by
            dsimp only [p]; field_simp [hq_pos.ne']; ring
          nlinarith
        have hsq1 : (-(2 * (p * A u))) ^ 2 ≤ ((q : ℝ) ^ 2 / 25) ^ 2 := by
          have h := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr ha
          rw [sq_abs] at h
          linarith [show (-(2 * (p * A u))) ^ 2 = (2 * (p * A u)) ^ 2 by ring]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have h00 : (0 : ℝ) ^ 2 = 0 := by norm_num
        have h11 : (-1 : ℝ) ^ 2 = 1 := by norm_num
        rw [h00, h11]
        nlinarith [sq_nonneg ((q : ℝ) ^ 2 / 25)]
      calc ‖euclidCross (thetaVec P (P.couplingAmp (A u) 0)) (S u)‖
          ≤ ‖thetaVec P (P.couplingAmp (A u) 0)‖ * ‖S u‖ := norm_euclidCross_le _ _
        _ ≤ ((q : ℝ) ^ 2 / 25 + 1) * 1 := by
            rw [hS_norm u hu.1]; exact mul_le_mul_of_nonneg_right hth_norm zero_le_one
        _ = (q : ℝ) ^ 2 / 25 + 1 := mul_one _
    have hS_diff := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := S) (f' := fun u ↦ euclidCross (thetaVec P (P.couplingAmp (A u) 0)) (S u))
      (C := (q : ℝ) ^ 2 / 25 + 1)
      (fun u (hu : u ∈ Icc (0 : ℝ) T) ↦ ((hab.2.2.2 u hu.1).2.2).mono Icc_subset_Ici_self)
      hS1_d ⟨le_rfl, hT_pos.le⟩ ht
    rw [sub_zero, hS0, Real.norm_of_nonneg ht.1] at hS_diff
    have hc1 : |S t 1 - 1| ≤ ‖S t - WithLp.toLp 2 ![0, 1, 0]‖ := by
      have h := PiLp.norm_apply_le (S t - WithLp.toLp 2 ![0, 1, 0]) 1
      simpa only [PiLp.sub_apply, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero,
        Real.norm_eq_abs] using h
    have hprod : ((q : ℝ) ^ 2 / 25 + 1) * T ≤ 1 / 4 := by
      dsimp only [T]
      rw [div_add_one (by norm_num), div_mul_div_comm,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hq_ge]
    have htT : ((q : ℝ) ^ 2 / 25 + 1) * t ≤ ((q : ℝ) ^ 2 / 25 + 1) * T :=
      mul_le_mul_of_nonneg_left ht.2 (by positivity)
    have h1 : |S t 1 - 1| ≤ 1 / 4 := hc1.trans (hS_diff.trans (htT.trans hprod))
    linarith [(abs_le.mp h1).1]
  have hB_low : ∀ u ∈ Icc (0 : ℝ) T,
      p / 2 ≤ -P.Omega ^ 2 * A u - P.gamma * B u + P.c * (P.kappa * S u 1) := fun u hu ↦ by
    have hP : P.Omega = 1 ∧ P.gamma = 1 ∧ P.c = 1 ∧ P.kappa = p := by
      simp [P, unitMBEParams, MBEParams.kappa_def]
    rw [hP.1, hP.2.1, hP.2.2.1, hP.2.2.2]
    have hA1 : A u ≤ 1 / 2 := (abs_le.mp ((hA_small u hu).trans (by
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith [hq_ge]))).2
    have hB1 : B u ≤ Bmax := (abs_le.mp (hB_bound u hu)).2
    have hBmax_le : Bmax ≤ p / 20 := by dsimp only [Bmax]; nlinarith [hq_ge, hq2, hp_eq]
    have hp_ge : (1000 : ℝ) ≤ p := by nlinarith [hq_ge, hq2, hp_eq]
    have hpS : (3 / 4 : ℝ) * p ≤ p * S u 1 := by nlinarith [hS1_ge u hu, hp]
    linarith
  -- Apply `ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc` (lam = 0) to `(p / 2) * u - B u`.
  let W : ℝ → ℝ := fun u ↦ (p / 2) * u - B u
  have hW_cont : ContinuousOn W (Icc 0 T) :=
    (continuousOn_const.mul continuousOn_id).sub (hab.2.1.mono Icc_subset_Ici_self)
  have hWd : ∀ u ∈ Ico (0 : ℝ) T, HasDerivWithinAt W
      ((p / 2) - (-P.Omega ^ 2 * A u - P.gamma * B u + P.c * (P.kappa * S u 1))) (Ici u) u :=
    fun u hu ↦ ((((((hasDerivAt_id u).const_mul (p / 2)).congr_deriv
      (mul_one _)).hasDerivWithinAt).sub
      ((hab.2.2.2 u hu.1).2.1.mono (Ici_subset_Ici.mpr hu.1))))
  have hW_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hW_cont hWd
    (fun u hu ↦ by simp only [neg_zero, zero_mul]; linarith [hB_low u (Ico_subset_Icc_self hu)])
    ⟨hT_pos.le, le_rfl⟩
  dsimp only [W] at hW_le
  simp only [mul_zero, sub_zero, neg_zero, zero_mul, hB0, Real.exp_zero, mul_one] at hW_le
  have hBT_val : (p / 2) * T = (q : ℝ) / 20 := by
    dsimp only [p, T]; field_simp [hq_pos.ne']; ring
  refine ⟨T, ⟨hT_pos.le, hT_le_one⟩, ?_⟩
  have hMT : B T ≤ ‖M T‖ := by
    have hO : P.Omega = 1 := rfl
    have hBT_eq : B T = (M T).im := by simp [B, MBEParams.maxwellB_apply, hO]
    rw [hBT_eq]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm (M T))
  linarith

/-- **Remark (lines 669–678), Part 2**: Without $p / \gamma = r$, the adiabatic asymptotics
`\eqref{intriad}` fail as $p \to 0^+$ when $\gamma = 2 > 0$ stays fixed: with zero pumping
$A^e \equiv 0$, $\Omega = \omega = c = \hbar = 1$, and $\gamma = 2$, for every $p > 0$ the
harmonic set is $Z^r = \{(0, (0, 0, s_3)) : |s_3| \le 1\}$, while the solution starting at
$(M(0), S(0)) = (i, 0)$ satisfies $M(t) = (t + i(1 - t)) e^{-t}$ and $S(t) \equiv 0$, so
$\|M(1) - e^{-i} M(0)\| \ge 1 - e^{-1}$. -/
theorem counterexample_asymptotics_fail_without_ratio :
    ∀ p : ℝ, 0 < p →
      let P := unitMBEParams p 2 two_pos
      ∃ (M : ℝ → ℂ) (S : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsBlochMBESol P (fun _ ↦ 0) M S ∧
        M 0 = Complex.I ∧ S 0 = 0 ∧
        (harmonicSet P 0 = {X | X.1 = 0 ∧ X.2 0 = 0 ∧ X.2 1 = 0 ∧ |X.2 2| ≤ 1}) ∧
        1 - Real.exp (-1) ≤ ‖M 1 - Complex.exp (-Complex.I * 1) * M 0‖ := by
  intro p _
  let P := unitMBEParams p 2 two_pos
  let A : ℝ → ℝ := fun t ↦ t * Real.exp (-t)
  let B : ℝ → ℝ := fun t ↦ (1 - t) * Real.exp (-t)
  let M : ℝ → ℂ := fun t ↦ P.maxwellAmp (A t) (B t)
  let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
  have hA_deriv : ∀ t : ℝ, HasDerivAt A (B t) t := fun t ↦ by
    have hexp : HasDerivAt (fun u ↦ Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have hd := (hasDerivAt_id t).mul hexp
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ rfl)).congr_deriv ?_
    dsimp only [B, id]; ring
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (-P.Omega ^ 2 * A t - P.gamma * B t +
      P.c * (P.kappa * S t 1)) t := fun t ↦ by
    have hexp : HasDerivAt (fun u ↦ Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have hd := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul hexp
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ rfl)).congr_deriv ?_
    have hP : P.Omega = 1 ∧ P.gamma = 2 ∧ P.c = 1 := by simp [P, unitMBEParams]
    dsimp only [A, B, S, id]; rw [hP.1, hP.2.1, hP.2.2]; simp; ring
  have hSol : IsBlochMBESol P (fun _ ↦ 0) M S := by
    rw [isBlochMBESol_iff_ab]
    refine ⟨by dsimp only [A]; fun_prop, by dsimp only [B]; fun_prop, continuousOn_const,
      fun t _ ↦ ⟨(hA_deriv t).hasDerivWithinAt, (hB_deriv t).hasDerivWithinAt, ?_⟩⟩
    have hz : euclidCross (thetaVec P (P.couplingAmp (A t) 0)) (S t) = 0 := by
      ext i; fin_cases i <;> simp [S]
    rw [hz]
    exact (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 3))).hasDerivWithinAt
  have hM0 : M 0 = Complex.I := by
    simp [M, A, B, P, unitMBEParams, MBEParams.maxwellAmp_def]
  have hM1_norm : ‖M 1‖ = Real.exp (-1) := by
    have h1 : M 1 = ((Real.exp (-1) : ℝ) : ℂ) := by
      simp [M, A, B, P, unitMBEParams, MBEParams.maxwellAmp_def]
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hdiff : 1 - Real.exp (-1) ≤ ‖M 1 - Complex.exp (-Complex.I * 1) * M 0‖ := by
    have h0_norm : ‖Complex.exp (-Complex.I * 1) * M 0‖ = 1 := by
      rw [norm_mul, hM0, Complex.norm_I, mul_one,
        show -Complex.I * 1 = ((-1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have htri := norm_sub_norm_le (Complex.exp (-Complex.I * 1) * M 0) (M 1)
    rw [norm_sub_rev, h0_norm, hM1_norm] at htri
    exact htri
  refine ⟨M, S, hSol, hM0, rfl, ?_, hdiff⟩
  ext ⟨X1, X2⟩
  rw [harmonicSet_def, mem_union, mem_harmonicBranchOne_iff, mem_harmonicBranchTwo_iff]
  simp only [mem_circleHarmonic_iff, zero_div, add_zero, Complex.normSq_zero,
    Complex.normSq_eq_zero, neg_zero, mem_ofPred_eq, mem_blochBall_iff_sum_sq]
  constructor
  · rintro (⟨hsum, rfl, h0, h1, _⟩ | ⟨hsum, rfl, h0, h1⟩)
    · simp only [Complex.zero_re, Complex.zero_im, mul_zero] at h0 h1
      rw [h0, h1, zero_pow two_ne_zero, add_zero, zero_add] at hsum
      exact ⟨rfl, h0, h1, abs_le_one_iff_mul_self_le_one.mpr (by linarith)⟩
    · simp only [Complex.zero_re, Complex.zero_im, mul_zero] at h0 h1
      rw [h0, h1, zero_pow two_ne_zero, add_zero, zero_add] at hsum
      exact ⟨rfl, h0, h1, abs_le_one_iff_mul_self_le_one.mpr (by linarith)⟩
  · rintro ⟨rfl, h0, h1, h2⟩
    refine Or.inr ⟨?_, rfl, by simp [h0], by simp [h1]⟩
    have hsq : X2 2 ^ 2 ≤ 1 := by
      have := abs_le_one_iff_mul_self_le_one.mp h2
      linarith
    rw [h0, h1]; linarith

/-- **Remark (lines 669–678), Part 3**: For $\mathbf{A}^e \ne 0$, the equilibrium Bloch vector
on $Z^r_2$ depends explicitly on $r = p / \gamma$, so asymptotics with a fixed $r$-independent
limit cannot hold without fixing $p / \gamma = r$. -/
theorem steady_state_depends_on_ratio {P₁ P₂ : MBEParams} (hp₁ : P₁.p ≠ 0) (hp₂ : P₂.p ≠ 0)
    (hO : P₁.Omega = P₂.Omega) (hom : P₁.omega = P₂.omega) (hc : P₁.c = P₂.c)
    (hr : P₁.ratio ≠ P₂.ratio) {A0 : ℂ} (hA0 : A0 ≠ 0) (s₁ s₂ : ℝ) :
    (branchTwoPoint P₁ A0 s₁).2 ≠ (branchTwoPoint P₂ A0 s₂).2 := by
  have hal_ne : P₁.alphaR ≠ P₂.alphaR := by
    have hk : P₁.kappa1 = P₂.kappa1 := by simp [MBEParams.kappa1_def, hO, hom, hc]
    rw [MBEParams.alphaR_def, MBEParams.alphaR_def, P₁.gamma1_eq_inv_ratio hp₁,
      P₂.gamma1_eq_inv_ratio hp₂, hk, one_div, one_div]
    intro heq
    have hk_ne : P₂.kappa1 ≠ 0 := P₂.kappa1_pos.ne'
    have hinv : P₁.ratio⁻¹ = P₂.ratio⁻¹ := by
      have := congrArg (· * P₂.kappa1) heq
      simpa [div_mul_cancel₀ _ hk_ne] using this
    exact hr (inv_injective hinv)
  intro heq
  have hc0 := congrArg (fun S : EuclideanSpace ℝ (Fin 3) ↦ S 0) heq
  have hc1 := congrArg (fun S : EuclideanSpace ℝ (Fin 3) ↦ S 1) heq
  simp only [branchTwoPoint_snd_zero, branchTwoPoint_snd_one, neg_inj] at hc0 hc1
  by_cases hre : A0.re ≠ 0
  · exact hal_ne (mul_right_cancel₀ hre hc0)
  · have hre0 : A0.re = 0 := not_not.mp hre
    have him : A0.im ≠ 0 := fun him ↦ hA0 (Complex.ext hre0 him)
    exact hal_ne (mul_right_cancel₀ him hc1)

end NecessityOfRatioConstraint

section NonVacuity

/-- Joint non-vacuity witness for `main_theorem_part2_bloch` (Theorem `\ref{t1}`(ii)):
for every $0 < p \le 1$, taking $\Omega = \omega = c = \hbar = 1$, $\gamma = p$
($r = p / \gamma = 1$), non-resonant quasiperiodic pumping with $\mathbf{A}^e = 1/2 \neq 0$,
$N = 1$, $\Omega_0 = 2$, $\mathbf{A}^e_0 = 1/3$, $s = \beta_r / 8$, and
$d = \mathrm{attractionRadiusThreshold} > 0$, all hypotheses of Theorem `\ref{t1}`(ii) hold
jointly on a concrete global MBE trajectory starting in $D^r_d$ with strictly positive 5D
Lebesgue measure $|D^r_d| > 0$. -/
theorem main_theorem_part2_nonvacuity {p : ℝ} (hp : 0 < p) (hp_le : p ≤ 1) :
    let P := unitMBEParams p p hp
    let Ae : QuasiperiodicPumping :=
      { N := 1, A0 := (1 / 2 : ℂ), Ak := fun _ ↦ (1 / 3 : ℂ), Omegak := fun _ ↦ 2 }
    let s : ℝ := betaR P Ae.A0 / 8
    let d : ℝ := attractionRadiusThreshold P Ae.A0 s
    Ae.A0 ≠ 0 ∧ 1 ≤ Ae.N ∧ Ae.IsNonResonant P.Omega ∧ ‖Ae.A0‖ < P.c * P.ratio ∧
      s ∈ Ioo 0 (betaR P Ae.A0 / 4) ∧ 0 < d ∧
      ∃ (M : ℝ → ℂ) (S : ℝ → EuclideanSpace ℝ (Fin 3))
        (S_star : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsBlochMBESol P (Ae.eval P.Omega) M S ∧
        (M 0, S 0) ∈ tubularNeighborhood P Ae.A0 (2 * s) (betaR P Ae.A0 - 2 * s) d ∧
        (∀ t ∈ Icc (0 : ℝ) (1 / P.p),
          (-Ae.A0, S_star t) ∈ harmonicBranchPlus P Ae.A0 ∧
          ‖(M t, S t) -
              (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * (-Ae.A0),
                expVVec P.Omega t (S_star t))‖ ≤
            interactionOrderSqrtConst P.Omega P.c P.omega P.hbar P.ratio Ae
              (mbeUniformRadius P.Omega P.c P.omega P.ratio 1 (‖Ae.A0‖ + 1)) 1 1 *
              Real.sqrt P.p + attractionConst P s * d) ∧
        0 < volume (tubularNeighborhood P Ae.A0 (2 * s) (betaR P Ae.A0 - 2 * s) d) := by
  intro P Ae s d
  have hA0_ne : Ae.A0 ≠ 0 := by dsimp [Ae]; norm_num
  have hN : 1 ≤ Ae.N := le_rfl
  have hAe : Ae.IsNonResonant P.Omega := fun _ ↦ by
    dsimp [Ae, P, unitMBEParams]; norm_num
  have hratio : P.ratio = 1 := by
    simp only [P, unitMBEParams, MBEParams.ratio_def]; exact div_self hp.ne'
  have hcr : ‖Ae.A0‖ < P.c * P.ratio := by
    have hnorm : ‖Ae.A0‖ = 1 / 2 := by
      dsimp [Ae]; rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hc : P.c = 1 := rfl
    rw [hnorm, hc, hratio, mul_one]; norm_num
  have hlt : |P.alphaR| * ‖Ae.A0‖ < 1 := abs_alphaR_mul_norm_lt_one_of_res hp rfl hcr
  have hbeta : 0 < betaR P Ae.A0 := betaR_pos_of_lt hlt
  have hs : s ∈ Ioo 0 (betaR P Ae.A0 / 4) := ⟨by dsimp [s]; positivity, by dsimp [s]; linarith⟩
  have hd : 0 < d := attractionRadiusThreshold_pos hp Ae.A0 hs
  let X₀ := branchTwoPoint P Ae.A0 (betaR P Ae.A0 / 2)
  have hX₀_seg : X₀ ∈ harmonicBranchPlusSegment P Ae.A0 (2 * s) (betaR P Ae.A0 - 2 * s) := by
    rw [mem_harmonicBranchPlusSegment_iff]
    refine ⟨branchTwoPoint_fst _ _ _, branchTwoPoint_snd_zero _ _ _,
      branchTwoPoint_snd_one _ _ _, ?_⟩
    rw [branchTwoPoint_snd_two]
    dsimp [s]; constructor <;> linarith
  have hX₀_tub : X₀ ∈ tubularNeighborhood P Ae.A0 (2 * s) (betaR P Ae.A0 - 2 * s) d :=
    harmonicBranchPlusSegment_subset_tubularNeighborhood hd.le hX₀_seg
  obtain ⟨M, S, hSol, hM0, hS0, _⟩ :=
    existsUnique_isBlochMBESol P (Ae.continuousOn_eval P.Omega) X₀.1 X₀.2
  have hinit : (M 0, S 0) ∈ tubularNeighborhood P Ae.A0 (2 * s) (betaR P Ae.A0 - 2 * s) d := by
    rw [hM0, hS0]; exact hX₀_tub
  obtain ⟨S_star, hpts, hvol⟩ :=
    main_theorem_part2_bloch hp hp_le zero_le_one rfl Ae hAe hcr hs hd.le le_rfl hSol hinit
  refine ⟨hA0_ne, hN, hAe, hcr, hs, hd, M, S, S_star, hSol, hinit, fun t ht ↦ ?_, ?_⟩
  · exact ⟨(hpts t ht).1, (hpts t ht).2.1⟩
  · rw [hvol, ENNReal.ofReal_pos]
    have hpos : 0 < betaR P Ae.A0 - 4 * s := by dsimp [s]; linarith
    positivity

end NonVacuity

end Papers.arxiv_2603_18772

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

public import Papers.arxiv_2603_18772.AveragedWellPosedness

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases

/-!
# Spectral Gap and Exponential Attraction to $Z^r_+$

Formalization of Section 7 (`\eqref{max}`, Lemma `\ref{lat}`, `\eqref{Drd2}`, and the exponential
decay remark on lines 1558–1565) of Komech and Kopylova, *On single-frequency asymptotics for the
Maxwell--Bloch equations: mixed states* (`arXiv:2603.18772`).

## Main declarations

- `spectralGapNu`, `spectralGapNu_pos`, `spectral_gap_branchPlus`: uniform spectral gap
  $\max_{1 \le k \le 4, \mathbf{S}_3 \in [s, \beta_r]} \mathrm{Re}\,\lambda_k(\mathbf{S}_3) <
  -\nu(s) < 0$ (`\eqref{max}`) on $Z^r_+$.
- `normalDistSq`, `lyapCrossCoeff`, `anchoredLyap`, `anchoredLyap_bounds`: state-dependent
  quadratic Lyapunov functional on the normal coordinates $(M + \mathbf{A}^e, S_1 +
  \alpha_r\mathbf{A}^e_1, S_2 + \alpha_r\mathbf{A}^e_2)$ over $S_3 \in [s, 1]$.
- `attractionExpRate`, `attractionConst`, `attractionRadiusThreshold`,
  `branchPlus_exponential_attraction`, `infDist_harmonicBranchPlus_le`: exponential transverse
  contraction towards $Z^r_+$ (Remark lines 1558–1565) and uniform $O(d)$ distance bound on
  $[0, \infty)$ (hence on $[0, p^{-1}]$, proving Lemma `\ref{lat}` `\eqref{Drd2}`).

## Source correspondence

- §7 (`\eqref{max}`): `spectralGapNu`, `spectral_gap_branchPlus`.
- §7 (Lemma `\ref{lat}`, `\eqref{Drd2}` & lines 1558–1565): `branchPlus_exponential_attraction`,
  `infDist_harmonicBranchPlus_le`.

## Formalization Notes

- §7 (line 1472): the proof of Lemma `\ref{lat}` claims a piecewise-continuous eigenbasis on
  $(0, \beta_r]$ with constant eigenvalue multiplicity, whereas at $S_3 = \gamma_1^2 / (4 b
  \varkappa_1)$ the nonzero eigenvalues coalesce with a nontrivial Jordan block
  (`eigenvalue_coalescence_witness`). Here Lemma `\ref{lat}` is proved directly without an
  eigenbasis via the state-dependent quadratic Lyapunov functional `anchoredLyap`.
- §7 (line 1553): the choice $s = 2 C \delta^2$ is incompatible with a fixed $s \in (0, \beta_r/4)$
  for all small $\delta > 0$; here $s \in (0, \beta_r / 4)$ is held fixed and $d \le
  \mathrm{attractionRadiusThreshold}$ enforces the exit-time / barrier bound.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ComplexOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2603_18772

/-! ### 1. Uniform Spectral Gap on $[s, \beta_r]$ (`\eqref{max}`) -/

section SpectralGap

/-- Explicit positive spectral gap $\nu(s) = -\frac{1}{2}\mathrm{Re}\,\lambda_1(s) > 0$
on $[s, \beta_r]$ (`\eqref{max}`). -/
noncomputable def spectralGapNu (P : MBEParams) (s : ℝ) : ℝ :=
  -(lam2JPlus P s).re / 2

lemma spectralGapNu_def (P : MBEParams) (s : ℝ) :
    spectralGapNu P s = -(lam2JPlus P s).re / 2 := rfl

/-- For `0 < P.p` and `0 < s`, `spectralGapNu P s` is strictly positive. -/
theorem spectralGapNu_pos {P : MBEParams} (hp : 0 < P.p) {s : ℝ} (hs : 0 < s) :
    0 < spectralGapNu P s := by
  have hneg := (re_lam2J_neg_iff hp s).mpr hs
  rw [spectralGapNu_def]
  linarith [hneg.1]

/-- Uniform spectral gap `\eqref{max}` on $Z^r_+(s, \beta_r)$: for `0 < P.p`, `0 < s`, and every
`s3 ∈ [s, betaR P A0]`, all four nonzero eigenvalues satisfy
`Re λ_k(s3) < -spectralGapNu P s < 0` (and `Re (p λ_k(s3) / 2) < -(p / 2) spectralGapNu P s`). -/
theorem spectral_gap_branchPlus {P : MBEParams} (hp : 0 < P.p) (A0 : ℂ) {s : ℝ} (hs : 0 < s)
    {s3 : ℝ} (hs3 : s3 ∈ Icc s (betaR P A0)) :
    (lam2JPlus P s3).re < -spectralGapNu P s ∧ -spectralGapNu P s < 0 ∧
      (lam2JMinus P s3).re < -spectralGapNu P s ∧
      ((P.p : ℂ) * lamJPlus P s3).re < -(P.p / 2) * spectralGapNu P s ∧
      ((P.p : ℂ) * lamJMinus P s3).re < -(P.p / 2) * spectralGapNu P s := by
  have hnu : 0 < spectralGapNu P s := spectralGapNu_pos hp hs
  have hbk : 0 < 4 * P.bParam * P.kappa1 := by
    have hb := P.bParam_pos; have hk := P.kappa1_pos; positivity
  let ds : ℝ := P.gamma1 ^ 2 - 4 * P.bParam * P.kappa1 * s
  let ds3 : ℝ := P.gamma1 ^ 2 - 4 * P.bParam * P.kappa1 * s3
  have hds_le : ds3 ≤ ds := by
    dsimp only [ds, ds3]; nlinarith [hs3.1]
  have hsqrt_le : Real.sqrt ds3 ≤ Real.sqrt ds := Real.sqrt_le_sqrt hds_le
  have hre_p_s : (lam2JPlus P s).re = (-P.gamma1 + Real.sqrt ds) / 2 := by
    rw [lam2JPlus_def]
    change ((-(P.gamma1 : ℂ) + Complex.sqrt (ds : ℂ)) / 2).re = (-P.gamma1 + Real.sqrt ds) / 2
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
      Complex.re_sqrt_ofReal]
  have hre_p_s3 : (lam2JPlus P s3).re = (-P.gamma1 + Real.sqrt ds3) / 2 := by
    rw [lam2JPlus_def]
    change ((-(P.gamma1 : ℂ) + Complex.sqrt (ds3 : ℂ)) / 2).re = (-P.gamma1 + Real.sqrt ds3) / 2
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
      Complex.re_sqrt_ofReal]
  have hre_m_s3 : (lam2JMinus P s3).re = (-P.gamma1 - Real.sqrt ds3) / 2 := by
    rw [lam2JMinus_def]
    change ((-(P.gamma1 : ℂ) - Complex.sqrt (ds3 : ℂ)) / 2).re = (-P.gamma1 - Real.sqrt ds3) / 2
    simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
      Complex.re_sqrt_ofReal]
  have hp_le_s : (lam2JPlus P s3).re ≤ (lam2JPlus P s).re := by linarith
  have hm_le_p : (lam2JMinus P s3).re ≤ (lam2JPlus P s3).re := by
    linarith [Real.sqrt_nonneg ds3]
  have hp_lt_nu : (lam2JPlus P s3).re < -spectralGapNu P s := by
    rw [spectralGapNu_def]; linarith [((re_lam2J_neg_iff hp s).mpr hs).1]
  have hm_lt_nu : (lam2JMinus P s3).re < -spectralGapNu P s := hm_le_p.trans_lt hp_lt_nu
  have hp_scaled : ((P.p : ℂ) * lamJPlus P s3).re = (P.p / 2) * (lam2JPlus P s3).re := by
    rw [lamJPlus_def]; simp; ring
  have hm_scaled : ((P.p : ℂ) * lamJMinus P s3).re = (P.p / 2) * (lam2JMinus P s3).re := by
    rw [lamJMinus_def]; simp; ring
  have hp2 : 0 < P.p / 2 := half_pos hp
  refine ⟨hp_lt_nu, neg_lt_zero.mpr hnu, hm_lt_nu, ?_, ?_⟩
  · rw [hp_scaled]; nlinarith
  · rw [hm_scaled]; nlinarith

end SpectralGap

/-! ### 2. State-Dependent Quadratic Lyapunov Functional on Normal Coordinates -/

section QuadraticLyapunov

/-- Squared Euclidean distance in the 4 normal coordinates
`(M.re + A0.re, M.im + A0.im, S 0 + α_r A0.re, S 1 + α_r A0.im)` to `branchTwoPoint P A0 (S 2)`. -/
noncomputable def normalDistSq (P : MBEParams) (A0 : ℂ) (X : ℂ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (X.1.re + A0.re) ^ 2 + (X.1.im + A0.im) ^ 2 +
    (X.2 0 + P.alphaR * A0.re) ^ 2 + (X.2 1 + P.alphaR * A0.im) ^ 2

lemma normalDistSq_def (P : MBEParams) (A0 : ℂ) (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    normalDistSq P A0 X = (X.1.re + A0.re) ^ 2 + (X.1.im + A0.im) ^ 2 +
      (X.2 0 + P.alphaR * A0.re) ^ 2 + (X.2 1 + P.alphaR * A0.im) ^ 2 := rfl

lemma normalDistSq_nonneg (P : MBEParams) (A0 : ℂ) (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    0 ≤ normalDistSq P A0 X := by
  rw [normalDistSq_def]; positivity

/-- `normalDistSq P A0 X` equals `‖X.1 - Z.1‖^2 + ‖X.2 - Z.2‖^2` where
`Z = branchTwoPoint P A0 (X.2 2)`. -/
lemma norm_sub_branchTwoPoint_sq (P : MBEParams) (A0 : ℂ) (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    ‖X.1 - (branchTwoPoint P A0 (X.2 2)).1‖ ^ 2 +
      ‖X.2 - (branchTwoPoint P A0 (X.2 2)).2‖ ^ 2 = normalDistSq P A0 X := by
  rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    normalDistSq_def]
  simp only [branchTwoPoint_fst, sub_neg_eq_add, Complex.add_re, Complex.add_im, PiLp.sub_apply,
    branchTwoPoint_snd_zero, branchTwoPoint_snd_one, branchTwoPoint_snd_two, sub_self,
    zero_pow two_ne_zero, add_zero]
  ring

/-- Product-norm distance from `X` to `branchTwoPoint P A0 (X.2 2)` is bounded by
`Real.sqrt (normalDistSq P A0 X)`. -/
lemma norm_sub_branchTwoPoint_le_sqrt_normalDistSq (P : MBEParams) (A0 : ℂ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    ‖X - branchTwoPoint P A0 (X.2 2)‖ ≤ Real.sqrt (normalDistSq P A0 X) := by
  rw [Prod.norm_def, max_le_iff]
  have hsq := norm_sub_branchTwoPoint_sq P A0 X
  refine ⟨le_of_sq_le_sq ?_ (Real.sqrt_nonneg _), le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)⟩
  · rw [Real.sq_sqrt (normalDistSq_nonneg P A0 X), Prod.fst_sub]
    nlinarith [sq_nonneg ‖X.2 - (branchTwoPoint P A0 (X.2 2)).2‖]
  · rw [Real.sq_sqrt (normalDistSq_nonneg P A0 X), Prod.snd_sub]
    nlinarith [sq_nonneg ‖X.1 - (branchTwoPoint P A0 (X.2 2)).1‖]

/-- For `0 ≤ d` and `X ∈ tubularNeighborhood P A0 a b d`, `normalDistSq P A0 X ≤ 2 * d ^ 2`. -/
lemma normalDistSq_le_two_mul_sq_of_mem_tubularNeighborhood {P : MBEParams} {A0 : ℂ} {a b d : ℝ}
    (hd : 0 ≤ d) {X : ℂ × EuclideanSpace ℝ (Fin 3)}
    (hX : X ∈ tubularNeighborhood P A0 a b d) :
    normalDistSq P A0 X ≤ 2 * d ^ 2 := by
  rw [mem_tubularNeighborhood_iff, Prod.norm_def, max_le_iff] at hX
  have h1 : (X.1.re + A0.re) ^ 2 + (X.1.im + A0.im) ^ 2 ≤ d ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg (X.1 + A0)) hd).mpr hX.2.1
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im] at h
    linarith
  have h2 : (X.2 0 + P.alphaR * A0.re) ^ 2 + (X.2 1 + P.alphaR * A0.im) ^ 2 ≤ d ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) hd).mpr hX.2.2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using h
  rw [normalDistSq_def]
  linarith

/-- Cross-term coupling coefficient $\varepsilon > 0$ in the quadratic Lyapunov functional. -/
noncomputable def lyapCrossCoeff (P : MBEParams) : ℝ :=
  min (P.gamma1 / (2 * P.bParam))
    (min (P.kappa1 / (2 * P.gamma1)) (Real.sqrt (P.kappa1 / P.bParam) / 4))

lemma lyapCrossCoeff_def (P : MBEParams) :
    lyapCrossCoeff P =
      min (P.gamma1 / (2 * P.bParam))
        (min (P.kappa1 / (2 * P.gamma1)) (Real.sqrt (P.kappa1 / P.bParam) / 4)) := rfl

lemma lyapCrossCoeff_pos {P : MBEParams} (hp : 0 < P.p) : 0 < lyapCrossCoeff P := by
  have hg1 : 0 < P.gamma1 := P.gamma1_pos hp
  have hb : 0 < P.bParam := P.bParam_pos
  have hk1 : 0 < P.kappa1 := P.kappa1_pos
  rw [lyapCrossCoeff]
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

/-- State-dependent quadratic Lyapunov functional
$W(M, S) = \frac{1}{2}|M + \mathbf{A}^e|^2 - \varepsilon \langle M + \mathbf{A}^e, S_\perp +
\alpha_r\mathbf{A}^e\rangle + \frac{\varkappa_1}{2 b S_3}|S_\perp + \alpha_r\mathbf{A}^e|^2$. -/
noncomputable def anchoredLyap (P : MBEParams) (A0 : ℂ) (X : ℂ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((X.1.re + A0.re) ^ 2 + (X.1.im + A0.im) ^ 2) / 2 -
    lyapCrossCoeff P * ((X.1.re + A0.re) * (X.2 0 + P.alphaR * A0.re) +
      (X.1.im + A0.im) * (X.2 1 + P.alphaR * A0.im)) +
    (P.kappa1 / (2 * P.bParam * X.2 2)) *
      ((X.2 0 + P.alphaR * A0.re) ^ 2 + (X.2 1 + P.alphaR * A0.im) ^ 2)

/-- Lower coercivity constant of `anchoredLyap` in terms of `normalDistSq` when `S 2 ≤ 1`. -/
noncomputable def anchoredLyapMinCoeff (P : MBEParams) : ℝ :=
  min (1 / 4) (P.kappa1 / (4 * P.bParam))

lemma anchoredLyapMinCoeff_def (P : MBEParams) :
    anchoredLyapMinCoeff P = min (1 / 4) (P.kappa1 / (4 * P.bParam)) := rfl

/-- Upper coercivity constant of `anchoredLyap` in terms of `normalDistSq` when `s ≤ S 2`. -/
noncomputable def anchoredLyapMaxCoeff (P : MBEParams) (s : ℝ) : ℝ :=
  max (3 / 4) (3 * P.kappa1 / (4 * P.bParam * s))

lemma anchoredLyapMaxCoeff_def (P : MBEParams) (s : ℝ) :
    anchoredLyapMaxCoeff P s = max (3 / 4) (3 * P.kappa1 / (4 * P.bParam * s)) := rfl

lemma anchoredLyapMinCoeff_pos (P : MBEParams) : 0 < anchoredLyapMinCoeff P := by
  have hb := P.bParam_pos; have hk1 := P.kappa1_pos
  rw [anchoredLyapMinCoeff]; positivity

lemma anchoredLyapMaxCoeff_pos (P : MBEParams) {s : ℝ} (_hs : 0 < s) :
    0 < anchoredLyapMaxCoeff P s := by
  rw [anchoredLyapMaxCoeff]; exact lt_max_of_lt_left (by norm_num)

private lemma scalar_quad_bounds {u1 u2 v1 v2 eps c cmin cmax : ℝ}
    (heps_sq : 4 * eps ^ 2 ≤ c)
    (hcmin1 : cmin ≤ 1 / 4) (hcmin2 : cmin ≤ c / 2)
    (hcmax1 : 3 / 4 ≤ cmax) (hcmax2 : 3 * c / 2 ≤ cmax) :
    cmin * (u1 ^ 2 + u2 ^ 2 + v1 ^ 2 + v2 ^ 2) ≤
      (u1 ^ 2 + u2 ^ 2) / 2 - eps * (u1 * v1 + u2 * v2) + c * (v1 ^ 2 + v2 ^ 2) ∧
    (u1 ^ 2 + u2 ^ 2) / 2 - eps * (u1 * v1 + u2 * v2) + c * (v1 ^ 2 + v2 ^ 2) ≤
      cmax * (u1 ^ 2 + u2 ^ 2 + v1 ^ 2 + v2 ^ 2) := by
  have hsq1 : 0 ≤ (u1 / 2 + eps * v1) ^ 2 + (u2 / 2 + eps * v2) ^ 2 := by positivity
  have hsq2 : 0 ≤ (u1 / 2 - eps * v1) ^ 2 + (u2 / 2 - eps * v2) ^ 2 := by positivity
  have hcross1 : eps * (u1 * v1 + u2 * v2) ≤
      (u1 ^ 2 + u2 ^ 2) / 4 + eps ^ 2 * (v1 ^ 2 + v2 ^ 2) := by linarith
  have hcross2 : -(eps * (u1 * v1 + u2 * v2)) ≤
      (u1 ^ 2 + u2 ^ 2) / 4 + eps ^ 2 * (v1 ^ 2 + v2 ^ 2) := by linarith
  have h4 : eps ^ 2 ≤ c / 4 := by linarith
  have hv_nn : 0 ≤ v1 ^ 2 + v2 ^ 2 := by positivity
  have hu_nn : 0 ≤ u1 ^ 2 + u2 ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Quadratic coercivity of `anchoredLyap P A0 X` whenever `X.2 2 ∈ [s, 1]` with `0 < s`. -/
lemma anchoredLyap_bounds {P : MBEParams} (hp : 0 < P.p) (A0 : ℂ) {s : ℝ} (hs : 0 < s)
    {X : ℂ × EuclideanSpace ℝ (Fin 3)} (hX2 : X.2 2 ∈ Icc s 1) :
    anchoredLyapMinCoeff P * normalDistSq P A0 X ≤ anchoredLyap P A0 X ∧
      anchoredLyap P A0 X ≤ anchoredLyapMaxCoeff P s * normalDistSq P A0 X := by
  have hb : 0 < P.bParam := P.bParam_pos
  have hk1 : 0 < P.kappa1 := P.kappa1_pos
  have hw_pos : 0 < X.2 2 := hs.trans_le hX2.1
  have hw_le1 : X.2 2 ≤ 1 := hX2.2
  have hw_ge_s : s ≤ X.2 2 := hX2.1
  have heps0 : 0 ≤ lyapCrossCoeff P := (lyapCrossCoeff_pos hp).le
  have heps_le : lyapCrossCoeff P ≤ Real.sqrt (P.kappa1 / P.bParam) / 4 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have heps_sq1 : 16 * lyapCrossCoeff P ^ 2 ≤ P.kappa1 / P.bParam := by
    have hsq := (sq_le_sq₀ heps0 (by positivity)).mpr heps_le
    rw [div_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hc_ge : P.kappa1 / (2 * P.bParam) ≤ P.kappa1 / (2 * P.bParam * X.2 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : P.kappa1 * (2 * P.bParam * X.2 2) ≤ P.kappa1 * (2 * P.bParam * 1) := by gcongr
    linarith
  have hc_le : P.kappa1 / (2 * P.bParam * X.2 2) ≤ P.kappa1 / (2 * P.bParam * s) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    gcongr
  have hcmin2 : anchoredLyapMinCoeff P ≤ (P.kappa1 / (2 * P.bParam * X.2 2)) / 2 := by
    have hm : anchoredLyapMinCoeff P ≤ P.kappa1 / (4 * P.bParam) := min_le_right _ _
    ring_nf at hm hc_ge ⊢
    linarith only [hm, hc_ge]
  have hcmax2 : 3 * (P.kappa1 / (2 * P.bParam * X.2 2)) / 2 ≤ anchoredLyapMaxCoeff P s := by
    have hm : 3 * P.kappa1 / (4 * P.bParam * s) ≤ anchoredLyapMaxCoeff P s := le_max_right _ _
    ring_nf at hm hc_le ⊢
    linarith only [hm, hc_le]
  have h8 : 8 * lyapCrossCoeff P ^ 2 ≤ P.kappa1 / (2 * P.bParam) := by
    ring_nf at heps_sq1 ⊢
    linarith only [heps_sq1]
  exact scalar_quad_bounds (by linarith [sq_nonneg (lyapCrossCoeff P)]) (min_le_left _ _) hcmin2
    (le_max_left _ _) hcmax2

end QuadraticLyapunov

/-! ### 3. Right-Derivative Dissipation & Attraction to $Z^r_+$ (Lemma `\ref{lat}`) -/

section AttractionToBranchPlus

private lemma anchoredLyap_linear_dissip {g1 k1 b eps w u1 u2 v1 v2 : ℝ}
    (hg1 : 0 < g1) (hb : 0 < b) (heps : 0 < eps)
    (heps_b : eps ≤ g1 / (2 * b)) (heps_g : eps ≤ k1 / (2 * g1))
    (hw1 : w ≤ 1) :
    (-g1 + eps * b * w) * (u1 ^ 2 + u2 ^ 2) + eps * g1 * (u1 * v1 + u2 * v2) -
      eps * k1 * (v1 ^ 2 + v2 ^ 2) ≤
      -(g1 / 4) * (u1 ^ 2 + u2 ^ 2) - (eps * k1 / 2) * (v1 ^ 2 + v2 ^ 2) := by
  have hu_nn : 0 ≤ u1 ^ 2 + u2 ^ 2 := by positivity
  have hv_nn : 0 ≤ v1 ^ 2 + v2 ^ 2 := by positivity
  have h1 : eps * b * w ≤ g1 / 2 := by
    have hbw : b * w ≤ b := by nlinarith
    have heb : eps * b ≤ g1 / 2 := by
      have htmp := (le_div_iff₀ (mul_pos two_pos hb)).mp heps_b
      linarith
    nlinarith
  have h2 : eps * g1 ≤ k1 / 2 := by
    have htmp := (le_div_iff₀ (mul_pos two_pos hg1)).mp heps_g
    linarith
  have hsq : 0 ≤ (u1 - 2 * eps * v1) ^ 2 + (u2 - 2 * eps * v2) ^ 2 := by positivity
  have hcross : eps * g1 * (u1 * v1 + u2 * v2) ≤
      (g1 / 4) * (u1 ^ 2 + u2 ^ 2) + eps ^ 2 * g1 * (v1 ^ 2 + v2 ^ 2) := by nlinarith
  have h3 : eps ^ 2 * g1 ≤ eps * k1 / 2 := by nlinarith
  nlinarith

private lemma anchoredLyap_total_dissip {p g1 k1 b eps s w wdot u1 u2 v1 v2 : ℝ}
    (hp : 0 < p) (hg1 : 0 < g1) (hk1 : 0 < k1) (hb : 0 < b) (heps : 0 < eps) (hs : 0 < s)
    (heps_b : eps ≤ g1 / (2 * b)) (heps_g : eps ≤ k1 / (2 * g1))
    (hws : s ≤ w) (hw1 : w ≤ 1) (hwdot : |wdot| ≤ p * b * eps * s ^ 2 / 4) :
    (p / 2) * ((-g1 + eps * b * w) * (u1 ^ 2 + u2 ^ 2) + eps * g1 * (u1 * v1 + u2 * v2) -
        eps * k1 * (v1 ^ 2 + v2 ^ 2)) -
      (k1 * wdot / (2 * b * w ^ 2)) * (v1 ^ 2 + v2 ^ 2) ≤
      -p * ((g1 / 8) * (u1 ^ 2 + u2 ^ 2) + (eps * k1 / 8) * (v1 ^ 2 + v2 ^ 2)) := by
  have hlin := anchoredLyap_linear_dissip (u1 := u1) (u2 := u2) (v1 := v1) (v2 := v2)
    hg1 hb heps heps_b heps_g hw1
  have hv_nn : 0 ≤ v1 ^ 2 + v2 ^ 2 := by positivity
  have hw_pos : 0 < w := hs.trans_le hws
  have hdiv : |k1 * wdot / (2 * b * w ^ 2)| ≤ p * eps * k1 / 8 := by
    rw [abs_div, abs_mul, abs_of_pos hk1, abs_of_pos (by positivity : 0 < 2 * b * w ^ 2),
      div_le_iff₀ (by positivity)]
    have hs2 : s ^ 2 ≤ w ^ 2 := by nlinarith
    calc k1 * |wdot| ≤ k1 * (p * b * eps * s ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left hwdot hk1.le
      _ ≤ k1 * (p * b * eps * w ^ 2 / 4) := by gcongr
      _ = p * eps * k1 / 8 * (2 * b * w ^ 2) := by ring
  have hpert : -(k1 * wdot / (2 * b * w ^ 2)) ≤ p * eps * k1 / 8 :=
    (neg_le_abs _).trans (by simpa [abs_neg] using hdiv)
  nlinarith

/-- Exponential contraction rate $\mu_0(s) > 0$ (in scaled time $p t$) towards $Z^r_+$. -/
noncomputable def attractionExpRate (P : MBEParams) (s : ℝ) : ℝ :=
  min (P.gamma1 / 16) (lyapCrossCoeff P * P.kappa1 / 16) / anchoredLyapMaxCoeff P s

lemma attractionExpRate_def (P : MBEParams) (s : ℝ) :
    attractionExpRate P s =
      min (P.gamma1 / 16) (lyapCrossCoeff P * P.kappa1 / 16) / anchoredLyapMaxCoeff P s := rfl

/-- Transverse amplitude amplification factor $C_{\mathrm{attr}}(s) \ge 1$ for the quadratic
Lyapunov norm equivalence. -/
noncomputable def attractionConst (P : MBEParams) (s : ℝ) : ℝ :=
  Real.sqrt (2 * anchoredLyapMaxCoeff P s / anchoredLyapMinCoeff P)

lemma attractionConst_def (P : MBEParams) (s : ℝ) :
    attractionConst P s = Real.sqrt (2 * anchoredLyapMaxCoeff P s / anchoredLyapMinCoeff P) :=
  rfl

lemma attractionExpRate_pos {P : MBEParams} (hp : 0 < P.p) {s : ℝ} (hs : 0 < s) :
    0 < attractionExpRate P s := by
  have hg1 : 0 < P.gamma1 := P.gamma1_pos hp
  have hk1 : 0 < P.kappa1 := P.kappa1_pos
  have heps : 0 < lyapCrossCoeff P := lyapCrossCoeff_pos hp
  have hmax : 0 < anchoredLyapMaxCoeff P s := anchoredLyapMaxCoeff_pos P hs
  rw [attractionExpRate]; positivity

lemma attractionConst_pos (P : MBEParams) {s : ℝ} (hs : 0 < s) :
    0 < attractionConst P s := by
  have hmin : 0 < anchoredLyapMinCoeff P := anchoredLyapMinCoeff_pos P
  have hmax : 0 < anchoredLyapMaxCoeff P s := anchoredLyapMaxCoeff_pos P hs
  rw [attractionConst]; positivity

/-- Explicit small-radius threshold $d_0(s) > 0$ for Lemma `\ref{lat}` (`\eqref{Drd2}`). -/
noncomputable def attractionRadiusThreshold (P : MBEParams) (A0 : ℂ) (s : ℝ) : ℝ :=
  let cA : ℝ := Real.sqrt 2 + |P.alphaR| * ‖A0‖ + 1
  min (tubularRadiusThreshold P A0 s (betaR P A0 - s))
    (min ((lyapCrossCoeff P * s ^ 2 / (2 * cA)) / attractionConst P s)
      (s / (2 * ((P.bParam / 2) * cA * attractionConst P s /
        attractionExpRate P s + 1))))

lemma attractionRadiusThreshold_def (P : MBEParams) (A0 : ℂ) (s : ℝ) :
    attractionRadiusThreshold P A0 s =
      let cA : ℝ := Real.sqrt 2 + |P.alphaR| * ‖A0‖ + 1
      min (tubularRadiusThreshold P A0 s (betaR P A0 - s))
        (min ((lyapCrossCoeff P * s ^ 2 / (2 * cA)) / attractionConst P s)
          (s / (2 * ((P.bParam / 2) * cA * attractionConst P s /
            attractionExpRate P s + 1)))) := rfl

lemma attractionRadiusThreshold_pos {P : MBEParams} (hp : 0 < P.p) (A0 : ℂ)
    {s : ℝ} (hs : s ∈ Ioo 0 (betaR P A0 / 4)) :
    0 < attractionRadiusThreshold P A0 s := by
  have hs1 : 0 < s := hs.1
  have hs2 : s < betaR P A0 / 4 := hs.2
  have htub : 0 < tubularRadiusThreshold P A0 s (betaR P A0 - s) :=
    tubularRadiusThreshold_pos hs1 (by linarith) (by linarith)
  have heps : 0 < lyapCrossCoeff P := lyapCrossCoeff_pos hp
  have hcattr : 0 < attractionConst P s := attractionConst_pos P hs1
  have hrate : 0 < attractionExpRate P s := attractionExpRate_pos hp hs1
  have hb : 0 < P.bParam := P.bParam_pos
  rw [attractionRadiusThreshold]
  refine lt_min htub (lt_min ?_ ?_) <;> positivity

private lemma abs_s3_deriv_le {P : MBEParams} {A0 : ℂ} {M : ℝ → ℂ}
    {S : ℝ → EuclideanSpace ℝ (Fin 3)} {τ : ℝ} (hS_ball : S τ ∈ blochBall) :
    |((P.p • avgBlochField P A0 (M τ) (S τ)) 2)| ≤
      |P.p| * (P.bParam / 2) * (Real.sqrt 2 + |P.alphaR| * ‖A0‖ + 1) *
        Real.sqrt (normalDistSq P A0 (M τ, S τ)) := by
  have hb : 0 < P.bParam := P.bParam_pos
  have hsum := mem_blochBall_iff_sum_sq.mp hS_ball
  have hS01 : S τ 0 ^ 2 + S τ 1 ^ 2 ≤ 2 := by linarith [sq_nonneg (S τ 2)]
  have hS0 : |S τ 0| ≤ Real.sqrt 2 := by
    refine (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [sq_abs, Real.sq_sqrt (by norm_num)]; linarith [sq_nonneg (S τ 1)]
  have hS1 : |S τ 1| ≤ Real.sqrt 2 := by
    refine (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [sq_abs, Real.sq_sqrt (by norm_num)]; linarith [sq_nonneg (S τ 0)]
  have hnd := normalDistSq_nonneg P A0 (M τ, S τ)
  have hu0 : |(M τ).re + A0.re| ≤ Real.sqrt (normalDistSq P A0 (M τ, S τ)) := by
    refine (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [sq_abs, Real.sq_sqrt hnd, normalDistSq_def]
    nlinarith [sq_nonneg ((M τ).im + A0.im), sq_nonneg (S τ 0 + P.alphaR * A0.re),
      sq_nonneg (S τ 1 + P.alphaR * A0.im)]
  have hu1 : |(M τ).im + A0.im| ≤ Real.sqrt (normalDistSq P A0 (M τ, S τ)) := by
    refine (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [sq_abs, Real.sq_sqrt hnd, normalDistSq_def]
    nlinarith [sq_nonneg ((M τ).re + A0.re), sq_nonneg (S τ 0 + P.alphaR * A0.re),
      sq_nonneg (S τ 1 + P.alphaR * A0.im)]
  have hid : ((P.p • avgBlochField P A0 (M τ) (S τ)) 2) =
      P.p * (P.bParam / 2) * (S τ 0 * ((M τ).re + A0.re) + S τ 1 * ((M τ).im + A0.im)) := by
    simp [avgBlochField_apply_two]; ring
  rw [hid, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < P.bParam / 2)]
  have htri : |S τ 0 * ((M τ).re + A0.re) + S τ 1 * ((M τ).im + A0.im)| ≤
      1 * Real.sqrt (normalDistSq P A0 (M τ, S τ)) := by
    rw [one_mul]
    refine (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [sq_abs, Real.sq_sqrt hnd, normalDistSq_def]
    have hcs : (S τ 0 * ((M τ).re + A0.re) + S τ 1 * ((M τ).im + A0.im)) ^ 2 ≤
        (S τ 0 ^ 2 + S τ 1 ^ 2) * (((M τ).re + A0.re) ^ 2 + ((M τ).im + A0.im) ^ 2) := by
      nlinarith [sq_nonneg (S τ 0 * ((M τ).im + A0.im) - S τ 1 * ((M τ).re + A0.re))]
    have hu_nn : 0 ≤ ((M τ).re + A0.re) ^ 2 + ((M τ).im + A0.im) ^ 2 := by positivity
    have hv_nn : 0 ≤ (S τ 0 + P.alphaR * A0.re) ^ 2 + (S τ 1 + P.alphaR * A0.im) ^ 2 := by
      positivity
    have hs12 : S τ 0 ^ 2 + S τ 1 ^ 2 ≤ 1 := by linarith [sq_nonneg (S τ 2)]
    nlinarith
  have hc_le : 1 ≤ Real.sqrt 2 + |P.alphaR| * ‖A0‖ + 1 := by
    have ha0 : 0 ≤ |P.alphaR| * ‖A0‖ := by positivity
    linarith [Real.sqrt_nonneg 2]
  calc |P.p| * (P.bParam / 2) * |S τ 0 * ((M τ).re + A0.re) + S τ 1 * ((M τ).im + A0.im)|
      ≤ |P.p| * (P.bParam / 2) * (1 * Real.sqrt (normalDistSq P A0 (M τ, S τ))) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ ≤ |P.p| * (P.bParam / 2) *
          ((Real.sqrt 2 + |P.alphaR| * ‖A0‖ + 1) * Real.sqrt (normalDistSq P A0 (M τ, S τ))) := by
        gcongr
    _ = |P.p| * (P.bParam / 2) * (Real.sqrt 2 + |P.alphaR| * ‖A0‖ + 1) *
          Real.sqrt (normalDistSq P A0 (M τ, S τ)) := by ring

private lemma hasDerivWithinAt_anchoredLyap {P : MBEParams} (A0 : ℂ) {M : ℝ → ℂ}
    {S : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsAveragedODESol P A0 M S) {τ : ℝ}
    (hτ : τ ∈ Ici (0 : ℝ)) (hw : S τ 2 ≠ 0) :
    HasDerivWithinAt (fun t ↦ anchoredLyap P A0 (M t, S t))
      ((P.p / 2) * ((-P.gamma1 + lyapCrossCoeff P * P.bParam * S τ 2) *
          (((M τ).re + A0.re) ^ 2 + ((M τ).im + A0.im) ^ 2) +
        lyapCrossCoeff P * P.gamma1 *
          (((M τ).re + A0.re) * (S τ 0 + P.alphaR * A0.re) +
            ((M τ).im + A0.im) * (S τ 1 + P.alphaR * A0.im)) -
        lyapCrossCoeff P * P.kappa1 *
          ((S τ 0 + P.alphaR * A0.re) ^ 2 + (S τ 1 + P.alphaR * A0.im) ^ 2)) -
        (P.kappa1 * ((P.p • avgBlochField P A0 (M τ) (S τ)) 2) /
          (2 * P.bParam * (S τ 2) ^ 2)) *
          ((S τ 0 + P.alphaR * A0.re) ^ 2 + (S τ 1 + P.alphaR * A0.im) ^ 2))
      (Ici τ) τ := by
  have hdM : HasDerivWithinAt M (P.p • avgMaxwellField P (M τ) (S τ)) (Ici τ) τ :=
    (h.hasDerivWithinAt_M hτ).mono (Ici_subset_Ici.mpr hτ)
  have hdS : HasDerivWithinAt S (P.p • avgBlochField P A0 (M τ) (S τ)) (Ici τ) τ :=
    (h.hasDerivWithinAt_S hτ).mono (Ici_subset_Ici.mpr hτ)
  have hdu1 : HasDerivWithinAt (fun t ↦ (M t).re + A0.re)
      ((P.p / 2) * (-P.gamma1 * ((M τ).re + A0.re) + P.kappa1 * (S τ 0 + P.alphaR * A0.re)))
      (Ici τ) τ := by
    refine (HasDerivWithinAt.add_const A0.re
      (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt τ hdM)).congr_deriv ?_
    simp only [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, avgMaxwellField_re, P.alphaR_def]
    field_simp [P.kappa1_pos.ne']; ring
  have hdu2 : HasDerivWithinAt (fun t ↦ (M t).im + A0.im)
      ((P.p / 2) * (-P.gamma1 * ((M τ).im + A0.im) + P.kappa1 * (S τ 1 + P.alphaR * A0.im)))
      (Ici τ) τ := by
    refine (HasDerivWithinAt.add_const A0.im
      (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt τ hdM)).congr_deriv ?_
    simp only [Complex.imCLM_apply, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, avgMaxwellField_im, P.alphaR_def]
    field_simp [P.kappa1_pos.ne']; ring
  have hdv1 : HasDerivWithinAt (fun t ↦ S t 0 + P.alphaR * A0.re)
      (-(P.p * P.bParam / 2) * S τ 2 * ((M τ).re + A0.re)) (Ici τ) τ := by
    refine (HasDerivWithinAt.add_const (P.alphaR * A0.re)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt
        τ hdS)).congr_deriv ?_
    simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul, avgBlochField_apply_zero]
    ring
  have hdv2 : HasDerivWithinAt (fun t ↦ S t 1 + P.alphaR * A0.im)
      (-(P.p * P.bParam / 2) * S τ 2 * ((M τ).im + A0.im)) (Ici τ) τ := by
    refine (HasDerivWithinAt.add_const (P.alphaR * A0.im)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt
        τ hdS)).congr_deriv ?_
    simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul, avgBlochField_apply_one]
    ring
  have hdw : HasDerivWithinAt (fun t ↦ S t 2)
      ((P.p • avgBlochField P A0 (M τ) (S τ)) 2) (Ici τ) τ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt τ hdS
  have hd_u : HasDerivWithinAt (fun t ↦ ((M t).re + A0.re) ^ 2 + ((M t).im + A0.im) ^ 2)
      (2 * ((M τ).re + A0.re) *
          ((P.p / 2) * (-P.gamma1 * ((M τ).re + A0.re) + P.kappa1 * (S τ 0 + P.alphaR * A0.re))) +
        2 * ((M τ).im + A0.im) *
          ((P.p / 2) * (-P.gamma1 * ((M τ).im + A0.im) + P.kappa1 * (S τ 1 + P.alphaR * A0.im))))
      (Ici τ) τ := by
    refine (((hdu1.mul hdu1).add (hdu2.mul hdu2)).congr
      (fun t _ ↦ by simp only [Pi.add_apply, Pi.mul_apply]; ring)
      (by simp only [Pi.add_apply, Pi.mul_apply]; ring)).congr_deriv ?_
    ring
  have hd_uv : HasDerivWithinAt
      (fun t ↦ ((M t).re + A0.re) * (S t 0 + P.alphaR * A0.re) +
        ((M t).im + A0.im) * (S t 1 + P.alphaR * A0.im))
      (((P.p / 2) * (-P.gamma1 * ((M τ).re + A0.re) + P.kappa1 * (S τ 0 + P.alphaR * A0.re))) *
          (S τ 0 + P.alphaR * A0.re) +
        ((M τ).re + A0.re) * (-(P.p * P.bParam / 2) * S τ 2 * ((M τ).re + A0.re)) +
        (((P.p / 2) * (-P.gamma1 * ((M τ).im + A0.im) + P.kappa1 * (S τ 1 + P.alphaR * A0.im))) *
            (S τ 1 + P.alphaR * A0.im) +
          ((M τ).im + A0.im) * (-(P.p * P.bParam / 2) * S τ 2 * ((M τ).im + A0.im))))
      (Ici τ) τ := (hdu1.mul hdv1).add (hdu2.mul hdv2)
  have hd_v : HasDerivWithinAt
      (fun t ↦ (S t 0 + P.alphaR * A0.re) ^ 2 + (S t 1 + P.alphaR * A0.im) ^ 2)
      (2 * (S τ 0 + P.alphaR * A0.re) * (-(P.p * P.bParam / 2) * S τ 2 * ((M τ).re + A0.re)) +
        2 * (S τ 1 + P.alphaR * A0.im) * (-(P.p * P.bParam / 2) * S τ 2 * ((M τ).im + A0.im)))
      (Ici τ) τ := by
    refine (((hdv1.mul hdv1).add (hdv2.mul hdv2)).congr
      (fun t _ ↦ by simp only [Pi.add_apply, Pi.mul_apply]; ring)
      (by simp only [Pi.add_apply, Pi.mul_apply]; ring)).congr_deriv ?_
    ring
  have hd_coeff : HasDerivWithinAt (fun t ↦ P.kappa1 / (2 * P.bParam * S t 2))
      (-(P.kappa1 / (2 * P.bParam)) * (((P.p • avgBlochField P A0 (M τ) (S τ)) 2) / (S τ 2) ^ 2))
      (Ici τ) τ := by
    have hinv := (hdw.inv hw).const_mul (P.kappa1 / (2 * P.bParam))
    refine (hinv.congr
      (fun t _ ↦ by simp only [Pi.inv_apply]; ring)
      (by simp only [Pi.inv_apply]; ring)).congr_deriv ?_
    ring
  have hcomb := ((hd_u.div_const 2).sub (hd_uv.const_mul (lyapCrossCoeff P))).add
    (hd_coeff.mul hd_v)
  refine hcomb.congr_deriv ?_
  have hb : P.bParam ≠ 0 := P.bParam_pos.ne'
  field_simp [hb, hw]
  ring

private lemma exists_first_ge_Icc {g : ℝ → ℝ} {t B : ℝ} (ht : 0 ≤ t)
    (hg : ContinuousOn g (Icc 0 t)) (hg0 : g 0 < B) (hgt : B ≤ g t) :
    ∃ tstar ∈ Ioc 0 t, g tstar = B ∧ ∀ s ∈ Ico 0 tstar, g s < B := by
  let S : Set ℝ := {s ∈ Icc 0 t | B ≤ g s}
  have hS_closed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hgt⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hlt : 0 < tstar := lt_of_le_of_ne hmem.1.1 (fun h ↦ by linarith [h ▸ hmem.2])
  have hneg : ∀ s ∈ Ico 0 tstar, g s < B := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hnot⟩)
  have hle : g tstar ≤ B := by
    have hcont : ContinuousWithinAt g (Ico 0 tstar) tstar :=
      (hg tstar hmem.1).mono (fun s hs ↦ ⟨hs.1, hs.2.le.trans hmem.1.2⟩)
    have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hlt]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hneg s hs).le)
  exact ⟨tstar, ⟨hlt, hmem.1.2⟩, le_antisymm hle hmem.2, hneg⟩

private lemma branchPlus_exponential_attraction_Icc {P : MBEParams} (hp : 0 < P.p) (A0 : ℂ)
    {s d : ℝ} (hs_pos : 0 < s) (hd0 : 0 ≤ d)
    (hd_nd : attractionConst P s * d ≤
      lyapCrossCoeff P * s ^ 2 / (2 * (Real.sqrt 2 + |P.alphaR| * ‖A0‖ + 1)))
    {M : ℝ → ℂ} {S : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsAveragedODESol P A0 M S)
    (hS_ball : ∀ t ∈ Ici (0 : ℝ), S t ∈ blochBall)
    (hS0_2 : S 0 2 ∈ Icc s 1)
    (hnd0 : normalDistSq P A0 (M 0, S 0) ≤ 2 * d ^ 2)
    {T : ℝ} (hT : 0 < T)
    (hS_Ico : ∀ τ ∈ Ico 0 T, S τ 2 ∈ Icc s 1)
    (hnd_Ico : ∀ τ ∈ Ico 0 T, normalDistSq P A0 (M τ, S τ) ≤ (attractionConst P s * d) ^ 2) :
    ∀ τ ∈ Icc 0 T,
      normalDistSq P A0 (M τ, S τ) ≤
        (attractionConst P s * d) ^ 2 * Real.exp (-2 * (P.p * attractionExpRate P s) * τ) ∧
      |S τ 2 - S 0 2| ≤
        ((P.bParam / 2) * (Real.sqrt 2 + |P.alphaR| * ‖A0‖ + 1) *
          attractionConst P s * d / attractionExpRate P s) *
          (1 - Real.exp (-(P.p * attractionExpRate P s) * τ)) := by
  have hmin_pos : 0 < anchoredLyapMinCoeff P := anchoredLyapMinCoeff_pos P
  have hmax_pos : 0 < anchoredLyapMaxCoeff P s := anchoredLyapMaxCoeff_pos P hs_pos
  have hrate_pos : 0 < attractionExpRate P s := attractionExpRate_pos hp hs_pos
  have hcattr_pos : 0 < attractionConst P s := attractionConst_pos P hs_pos
  have hb_pos : 0 < P.bParam := P.bParam_pos
  let μ : ℝ := P.p * attractionExpRate P s
  have hμ_pos : 0 < μ := mul_pos hp hrate_pos
  let cA : ℝ := Real.sqrt 2 + |P.alphaR| * ‖A0‖ + 1
  have hcA_pos : 0 < cA := by positivity
  let B : ℝ := (P.bParam / 2) * cA * attractionConst P s * d / attractionExpRate P s
  have hS2_cont : ContinuousOn (fun τ ↦ S τ 2) (Ici 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn h.continuousOn_S
  have hS_Icc : ∀ τ ∈ Icc 0 T, S τ 2 ∈ Icc s 1 := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.2 with heq | hltT
    · have hne : (𝓝[Ico 0 T] T).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hT]; infer_instance
      have hcont_at : ContinuousWithinAt (fun x ↦ S x 2) (Ico 0 T) T :=
        (hS2_cont T (by simp [hT.le])).mono (fun x hx ↦ hx.1)
      rw [heq]
      refine ⟨ge_of_tendsto hcont_at (eventually_nhdsWithin_of_forall fun x hx ↦ (hS_Ico x hx).1),
        le_of_tendsto hcont_at (eventually_nhdsWithin_of_forall fun x hx ↦ (hS_Ico x hx).2)⟩
    · exact hS_Ico τ ⟨hτ.1, hltT⟩
  let W : ℝ → ℝ := fun τ ↦ anchoredLyap P A0 (M τ, S τ)
  have hW_cont : ContinuousOn W (Icc 0 T) := by
    have h0 : ContinuousOn (fun τ ↦ (M τ).re + A0.re) (Icc 0 T) :=
      ((Complex.continuous_re.comp_continuousOn h.continuousOn_M).mono Icc_subset_Ici_self).add
        continuousOn_const
    have h1 : ContinuousOn (fun τ ↦ (M τ).im + A0.im) (Icc 0 T) :=
      ((Complex.continuous_im.comp_continuousOn h.continuousOn_M).mono Icc_subset_Ici_self).add
        continuousOn_const
    have hs0 : ContinuousOn (fun τ ↦ S τ 0 + P.alphaR * A0.re) (Icc 0 T) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
        h.continuousOn_S).mono Icc_subset_Ici_self).add continuousOn_const
    have hs1 : ContinuousOn (fun τ ↦ S τ 1 + P.alphaR * A0.im) (Icc 0 T) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp_continuousOn
        h.continuousOn_S).mono Icc_subset_Ici_self).add continuousOn_const
    have hs2 : ContinuousOn (fun τ ↦ S τ 2) (Icc 0 T) := hS2_cont.mono Icc_subset_Ici_self
    dsimp only [W, anchoredLyap]
    exact (((h0.pow 2).add (h1.pow 2)).div_const 2).sub
      (continuousOn_const.mul ((h0.mul hs0).add (h1.mul hs1))) |>.add
      ((continuousOn_const.div (continuousOn_const.mul hs2)
        (fun τ hτ ↦ mul_ne_zero (by positivity)
          (hs_pos.trans_le (hS_Icc τ hτ).1).ne')).mul ((hs0.pow 2).add (hs1.pow 2)))
  have hW_dissip : ∀ τ ∈ Ico 0 T,
      ∃ W' : ℝ, HasDerivWithinAt W W' (Ici τ) τ ∧ W' ≤ -(2 * μ) * W τ := by
    intro τ hτ
    have hw_pos : 0 < S τ 2 := hs_pos.trans_le (hS_Ico τ hτ).1
    refine ⟨_, hasDerivWithinAt_anchoredLyap A0 h hτ.1 hw_pos.ne', ?_⟩
    have hsqrt_nd : Real.sqrt (normalDistSq P A0 (M τ, S τ)) ≤ attractionConst P s * d :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hnd_Ico τ hτ⟩
    have hwdot : |((P.p • avgBlochField P A0 (M τ) (S τ)) 2)| ≤
        P.p * P.bParam * lyapCrossCoeff P * s ^ 2 / 4 := by
      have h1 := abs_s3_deriv_le (P := P) (A0 := A0) (M := M) (hS_ball τ hτ.1)
      rw [abs_of_pos hp] at h1
      have h2 : P.p * (P.bParam / 2) * cA * Real.sqrt (normalDistSq P A0 (M τ, S τ)) ≤
          P.p * (P.bParam / 2) * cA * (lyapCrossCoeff P * s ^ 2 / (2 * cA)) := by
        gcongr; exact hsqrt_nd.trans hd_nd
      have h3 : P.p * (P.bParam / 2) * cA * (lyapCrossCoeff P * s ^ 2 / (2 * cA)) =
          P.p * P.bParam * lyapCrossCoeff P * s ^ 2 / 4 := by
        field_simp [hcA_pos.ne']; ring
      linarith only [h1, h2, h3]
    have htot := anchoredLyap_total_dissip
      (u1 := (M τ).re + A0.re) (u2 := (M τ).im + A0.im)
      (v1 := S τ 0 + P.alphaR * A0.re) (v2 := S τ 1 + P.alphaR * A0.im)
      hp (P.gamma1_pos hp) P.kappa1_pos P.bParam_pos
      (lyapCrossCoeff_pos hp) hs_pos (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _))
      (hS_Ico τ hτ).1 (hS_Ico τ hτ).2 hwdot
    have hmin_part : min (P.gamma1 / 8) (lyapCrossCoeff P * P.kappa1 / 8) *
        normalDistSq P A0 (M τ, S τ) ≤
        (P.gamma1 / 8) * (((M τ).re + A0.re) ^ 2 + ((M τ).im + A0.im) ^ 2) +
        (lyapCrossCoeff P * P.kappa1 / 8) *
          ((S τ 0 + P.alphaR * A0.re) ^ 2 + (S τ 1 + P.alphaR * A0.im) ^ 2) := by
      rw [normalDistSq_def]
      have hu_nn : 0 ≤ ((M τ).re + A0.re) ^ 2 + ((M τ).im + A0.im) ^ 2 := by positivity
      have hv_nn : 0 ≤ (S τ 0 + P.alphaR * A0.re) ^ 2 + (S τ 1 + P.alphaR * A0.im) ^ 2 := by
        positivity
      nlinarith [min_le_left (P.gamma1 / 8) (lyapCrossCoeff P * P.kappa1 / 8),
        min_le_right (P.gamma1 / 8) (lyapCrossCoeff P * P.kappa1 / 8)]
    have hW_up := (anchoredLyap_bounds hp A0 hs_pos (X := (M τ, S τ)) (hS_Ico τ hτ)).2
    have hmin2 : 2 * min (P.gamma1 / 16) (lyapCrossCoeff P * P.kappa1 / 16) =
        min (P.gamma1 / 8) (lyapCrossCoeff P * P.kappa1 / 8) := by
      rw [mul_min_of_nonneg _ _ two_pos.le]; congr 1 <;> ring
    have hrate_eq : 2 * μ = P.p * min (P.gamma1 / 8) (lyapCrossCoeff P * P.kappa1 / 8) /
        anchoredLyapMaxCoeff P s := by
      dsimp only [μ, attractionExpRate]
      rw [← hmin2]; ring
    have hg1 : 0 < P.gamma1 := P.gamma1_pos hp
    have hk1 : 0 < P.kappa1 := P.kappa1_pos
    have heps : 0 < lyapCrossCoeff P := lyapCrossCoeff_pos hp
    have hmin_pos' : 0 < min (P.gamma1 / 8) (lyapCrossCoeff P * P.kappa1 / 8) :=
      lt_min (by positivity) (by positivity)
    calc _ ≤ -P.p * ((P.gamma1 / 8) * (((M τ).re + A0.re) ^ 2 + ((M τ).im + A0.im) ^ 2) +
          (lyapCrossCoeff P * P.kappa1 / 8) *
            ((S τ 0 + P.alphaR * A0.re) ^ 2 + (S τ 1 + P.alphaR * A0.im) ^ 2)) := htot
      _ ≤ -P.p * (min (P.gamma1 / 8) (lyapCrossCoeff P * P.kappa1 / 8) *
          normalDistSq P A0 (M τ, S τ)) := by nlinarith only [hp, hmin_part]
      _ ≤ -(2 * μ) * W τ := by
          rw [hrate_eq, ← neg_div, div_mul_eq_mul_div, le_div_iff₀ hmax_pos]
          have hmul := mul_le_mul_of_nonneg_left hW_up (mul_pos hp hmin_pos').le
          dsimp only [W]
          linarith only [hmul]
  choose W' hWd hWle using hW_dissip
  classical
  let W0' : ℝ → ℝ := fun τ ↦ if hτ : τ ∈ Ico 0 T then W' τ hτ else 0
  have hW_exp : ∀ τ ∈ Icc 0 T, W τ ≤ W 0 * Real.exp (-(2 * μ * (τ - 0))) := fun τ hτ ↦
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V' := W0') (lam := 2 * μ)
      hW_cont
      (fun x hx ↦ by
        change HasDerivWithinAt W (if h : x ∈ Ico 0 T then W' x h else 0) (Ici x) x
        split_ifs
        exact hWd x hx)
      (fun x hx ↦ by
        change (if h : x ∈ Ico 0 T then W' x h else 0) ≤ -(2 * μ) * W x
        split_ifs
        exact hWle x hx) hτ
  have hnd_Icc : ∀ τ ∈ Icc 0 T,
      normalDistSq P A0 (M τ, S τ) ≤ (attractionConst P s * d) ^ 2 * Real.exp (-2 * μ * τ) := by
    intro τ hτ
    have h1 := (anchoredLyap_bounds hp A0 hs_pos (X := (M τ, S τ)) (hS_Icc τ hτ)).1
    have h2 := hW_exp τ hτ
    have h3 := (anchoredLyap_bounds hp A0 hs_pos (X := (M 0, S 0)) hS0_2).2
    have hcattr_sq : (attractionConst P s) ^ 2 =
        2 * anchoredLyapMaxCoeff P s / anchoredLyapMinCoeff P := by
      rw [attractionConst, Real.sq_sqrt (by positivity)]
    rw [mul_pow, hcattr_sq, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hmin_pos]
    have hexp_nn : 0 ≤ Real.exp (-2 * μ * τ) := Real.exp_nonneg _
    have hW0_le : W 0 ≤ anchoredLyapMaxCoeff P s * (2 * d ^ 2) := by
      dsimp only [W]; nlinarith only [h3, hnd0, hmax_pos]
    have hneg_eq : -(2 * μ * (τ - 0)) = -2 * μ * τ := by ring
    rw [hneg_eq] at h2
    nlinarith only [h1, h2, hW0_le, hmin_pos, hexp_nn]
  have hS3_bound : ∀ τ ∈ Icc 0 T, |S τ 2 - S 0 2| ≤ B * (1 - Real.exp (-μ * τ)) := by
    have hexp_sq : ∀ τ : ℝ, Real.exp (-2 * μ * τ) = (Real.exp (-μ * τ)) ^ 2 := fun τ ↦ by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hderiv_le : ∀ τ ∈ Ico 0 T,
        |((P.p • avgBlochField P A0 (M τ) (S τ)) 2)| ≤ μ * B * Real.exp (-μ * τ) := by
      intro τ hτ
      have h1 := abs_s3_deriv_le (P := P) (A0 := A0) (M := M) (hS_ball τ hτ.1)
      rw [abs_of_pos hp] at h1
      have hsqrt_le : Real.sqrt (normalDistSq P A0 (M τ, S τ)) ≤
          attractionConst P s * d * Real.exp (-μ * τ) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, ← hexp_sq]
        exact hnd_Icc τ (Ico_subset_Icc_self hτ)
      have hμB : P.p * (P.bParam / 2) * cA * (attractionConst P s * d) = μ * B := by
        dsimp only [μ, B]
        field_simp [hrate_pos.ne']
      calc |((P.p • avgBlochField P A0 (M τ) (S τ)) 2)|
          ≤ P.p * (P.bParam / 2) * cA * Real.sqrt (normalDistSq P A0 (M τ, S τ)) := h1
        _ ≤ P.p * (P.bParam / 2) * cA * (attractionConst P s * d * Real.exp (-μ * τ)) := by
            gcongr
        _ = μ * B * Real.exp (-μ * τ) := by rw [← hμB]; ring
    let Uplus : ℝ → ℝ := fun τ ↦ (S τ 2 - S 0 2) + B * Real.exp (-μ * τ)
    let Uminus : ℝ → ℝ := fun τ ↦ -(S τ 2 - S 0 2) + B * Real.exp (-μ * τ)
    have hU_cont : ContinuousOn Uplus (Icc 0 T) ∧ ContinuousOn Uminus (Icc 0 T) := by
      have hbase : ContinuousOn (fun τ ↦ S τ 2 - S 0 2) (Icc 0 T) :=
        (hS2_cont.mono Icc_subset_Ici_self).sub continuousOn_const
      have hexp : ContinuousOn (fun τ ↦ B * Real.exp (-μ * τ)) (Icc 0 T) :=
        continuousOn_const.mul (by fun_prop)
      exact ⟨hbase.add hexp, hbase.neg.add hexp⟩
    have hd_exp : ∀ τ : ℝ, HasDerivWithinAt (fun t ↦ B * Real.exp (-μ * t))
        (-μ * B * Real.exp (-μ * τ)) (Ici τ) τ := fun τ ↦ by
      have h1 : HasDerivAt (fun t ↦ -μ * t) (-μ) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-μ)
      refine (((Real.hasDerivAt_exp (-μ * τ)).comp τ h1).const_mul B).hasDerivWithinAt.congr_deriv
        ?_
      ring
    have hUp_d : ∀ τ ∈ Ico 0 T, HasDerivWithinAt Uplus
        (((P.p • avgBlochField P A0 (M τ) (S τ)) 2) + (-μ * B * Real.exp (-μ * τ))) (Ici τ) τ :=
      fun τ hτ ↦ (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt
        τ ((h.hasDerivWithinAt_S hτ.1).mono (Ici_subset_Ici.mpr hτ.1))).sub_const
        (S 0 2)).add (hd_exp τ)
    have hUm_d : ∀ τ ∈ Ico 0 T, HasDerivWithinAt Uminus
        (-((P.p • avgBlochField P A0 (M τ) (S τ)) 2) + (-μ * B * Real.exp (-μ * τ))) (Ici τ) τ :=
      fun τ hτ ↦ (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt
        τ ((h.hasDerivWithinAt_S hτ.1).mono (Ici_subset_Ici.mpr hτ.1))).sub_const
        (S 0 2)).neg.add (hd_exp τ)
    intro τ hτ
    have h1 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hU_cont.1
      hUp_d (fun x hx ↦ by
        have hle := (le_abs_self _).trans (hderiv_le x hx)
        simp only [neg_zero, zero_mul]; linarith only [hle]) hτ
    have h2 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hU_cont.2
      hUm_d (fun x hx ↦ by
        have hle := (neg_le_abs _).trans (hderiv_le x hx)
        simp only [neg_zero, zero_mul]; linarith only [hle]) hτ
    dsimp only [Uplus, Uminus] at h1 h2
    simp only [sub_self, zero_add, neg_zero, zero_mul, mul_zero, Real.exp_zero, mul_one] at h1 h2
    rw [abs_le]; constructor <;> linarith
  exact fun τ hτ ↦ ⟨hnd_Icc τ hτ, hS3_bound τ hτ⟩

/-- **Exponential Attraction & Barrier Theorem (Section 7, Lemma `\ref{lat}` & lines
1558–1565)**: for `0 < P.p`, `|P.alphaR| * ‖A0‖ < 1`, `s ∈ (0, β_r / 4)`, and `0 ≤ d ≤
attractionRadiusThreshold P A0 s`, every solution `(M(t), S(t))` of the averaged system
`\eqref{aveq}` starting in `D^r_d = tubularNeighborhood P A0 (2 * s) (betaR P A0 - 2 * s) d`
satisfies for ALL `t ≥ 0`:
1. `S t 2 ∈ [s, betaR P A0 - s]` (it never exits the tubular height band),
2. `branchTwoPoint P A0 (S t 2) ∈ harmonicBranchPlus P A0`,
3. `‖(M t, S t) - branchTwoPoint P A0 (S t 2)‖ ≤ attractionConst P s * d *
   exp(-(p * attractionExpRate P s) * t)` (exponential transverse convergence), and
4. `(M t, S t) ∈ tubularNeighborhood P A0 s (betaR P A0 - s) (attractionConst P s * d)`. -/
theorem branchPlus_exponential_attraction {P : MBEParams} (hp : 0 < P.p) {A0 : ℂ}
    (hlt : |P.alphaR| * ‖A0‖ < 1) {s : ℝ} (hs : s ∈ Ioo 0 (betaR P A0 / 4)) {d : ℝ}
    (hd0 : 0 ≤ d) (hd : d ≤ attractionRadiusThreshold P A0 s)
    {M : ℝ → ℂ} {S : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsAveragedODESol P A0 M S)
    (hinit : (M 0, S 0) ∈ tubularNeighborhood P A0 (2 * s) (betaR P A0 - 2 * s) d) :
    ∀ t ∈ Ici (0 : ℝ),
      S t 2 ∈ Icc s (betaR P A0 - s) ∧
      branchTwoPoint P A0 (S t 2) ∈ harmonicBranchPlus P A0 ∧
      ‖(M t, S t) - branchTwoPoint P A0 (S t 2)‖ ≤
        attractionConst P s * d * Real.exp (-(P.p * attractionExpRate P s) * t) ∧
      (M t, S t) ∈ tubularNeighborhood P A0 s (betaR P A0 - s) (attractionConst P s * d) := by
  have hbeta_le : betaR P A0 ≤ 1 := by
    rw [betaR_def, Real.sqrt_le_iff]
    refine ⟨zero_le_one, ?_⟩
    nlinarith [sq_nonneg (P.alphaR * ‖A0‖)]
  have hsub_tub : tubularNeighborhood P A0 (2 * s) (betaR P A0 - 2 * s) d ⊆
      tubularNeighborhood P A0 s (betaR P A0 - s) d := by
    intro X hX; rw [mem_tubularNeighborhood_iff] at hX ⊢
    exact ⟨⟨by linarith [hs.1, hX.1.1], by linarith [hs.1, hX.1.2]⟩, hX.2⟩
  have htub_th : d ≤ tubularRadiusThreshold P A0 s (betaR P A0 - s) :=
    hd.trans (min_le_left _ _)
  have hs_lt : s < betaR P A0 - s := by
    have h1 : 0 < s := hs.1
    have h2 : s < betaR P A0 / 4 := hs.2
    linarith
  have hS0_ball : S 0 ∈ blochBall :=
    (tubularNeighborhood_subset_blochBall hlt.le hs.1 hs_lt.le hd0 htub_th
      (M 0, S 0) (hsub_tub hinit)).1
  have hS_ball : ∀ t ∈ Ici (0 : ℝ), S t ∈ blochBall := fun t ht ↦
    h.mem_blochBall_of_initial hS0_ball ht
  have hS0_2 : S 0 2 ∈ Icc (2 * s) (betaR P A0 - 2 * s) :=
    (mem_tubularNeighborhood_iff.mp hinit).1
  have hS0_2_s1 : S 0 2 ∈ Icc s 1 :=
    ⟨by linarith [hs.1, hS0_2.1], by linarith [hs.1, hS0_2.2, hbeta_le]⟩
  have hnd0 : normalDistSq P A0 (M 0, S 0) ≤ 2 * d ^ 2 :=
    normalDistSq_le_two_mul_sq_of_mem_tubularNeighborhood hd0 hinit
  have hmin_pos : 0 < anchoredLyapMinCoeff P := anchoredLyapMinCoeff_pos P
  have hrate_pos : 0 < attractionExpRate P s := attractionExpRate_pos hp hs.1
  have hcattr_pos : 0 < attractionConst P s := attractionConst_pos P hs.1
  have hb_pos : 0 < P.bParam := P.bParam_pos
  let μ : ℝ := P.p * attractionExpRate P s
  have hμ_pos : 0 < μ := mul_pos hp hrate_pos
  let cA : ℝ := Real.sqrt 2 + |P.alphaR| * ‖A0‖ + 1
  have hcA_pos : 0 < cA := by positivity
  have hd_nd : attractionConst P s * d ≤ lyapCrossCoeff P * s ^ 2 / (2 * cA) := by
    have h1 := (le_div_iff₀ hcattr_pos).mp (hd.trans ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [mul_comm] at h1
  have hd_s3 : ((P.bParam / 2) * cA * attractionConst P s /
      attractionExpRate P s + 1) * d ≤ s / 2 := by
    have h1 := hd.trans ((min_le_right _ _).trans (min_le_right _ _))
    dsimp only [cA] at h1 ⊢
    rw [le_div_iff₀ (by positivity), mul_comm] at h1
    linarith
  let B : ℝ := (P.bParam / 2) * cA * attractionConst P s * d / attractionExpRate P s
  have hB_nn : 0 ≤ B := by positivity
  have hB_le : B ≤ s / 2 := by
    have h1 : B ≤ ((P.bParam / 2) * cA * attractionConst P s /
        attractionExpRate P s + 1) * d := by
      dsimp only [B]
      rw [add_mul, one_mul]
      have hassoc : P.bParam / 2 * cA * attractionConst P s / attractionExpRate P s * d =
          P.bParam / 2 * cA * attractionConst P s * d / attractionExpRate P s := by ring
      linarith
    linarith
  have hstep : ∀ (T : ℝ), 0 < T →
      (∀ τ ∈ Ico 0 T, S τ 2 ∈ Icc s 1) →
      (∀ τ ∈ Ico 0 T, normalDistSq P A0 (M τ, S τ) ≤ (attractionConst P s * d) ^ 2) →
      ∀ τ ∈ Icc 0 T,
        normalDistSq P A0 (M τ, S τ) ≤ (attractionConst P s * d) ^ 2 * Real.exp (-2 * μ * τ) ∧
        |S τ 2 - S 0 2| ≤ B * (1 - Real.exp (-μ * τ)) :=
    fun _ hT hS_Ico hnd_Ico ↦ branchPlus_exponential_attraction_Icc hp A0 hs.1 hd0 hd_nd
      h hS_ball hS0_2_s1 hnd0 hT hS_Ico hnd_Ico
  -- Step 2: Case split on `d = 0` vs `0 < d` to establish global invariance and decay on `[0, ∞)`.
  rcases eq_or_lt_of_le hd0 with rfl | hd_pos
  · have hM0 : M 0 = -A0 := by
      have h2 := (mem_tubularNeighborhood_iff.mp hinit).2
      rw [Prod.norm_def, max_le_iff, norm_le_zero_iff, add_eq_zero_iff_eq_neg] at h2
      exact h2.1
    have hS0_0 : S 0 0 = -(P.alphaR * A0.re) := by
      have h2 := (mem_tubularNeighborhood_iff.mp hinit).2
      rw [Prod.norm_def, max_le_iff, norm_le_zero_iff, norm_le_zero_iff] at h2
      have h0 := congrFun (congrArg WithLp.ofLp h2.2) 0
      simp only [Matrix.cons_val_zero, PiLp.zero_apply, add_eq_zero_iff_eq_neg] at h0
      exact h0
    have hS0_1 : S 0 1 = -(P.alphaR * A0.im) := by
      have h2 := (mem_tubularNeighborhood_iff.mp hinit).2
      rw [Prod.norm_def, max_le_iff, norm_le_zero_iff, norm_le_zero_iff] at h2
      have h1 := congrFun (congrArg WithLp.ofLp h2.2) 1
      simp only [Matrix.cons_val_one, PiLp.zero_apply] at h1
      exact add_eq_zero_iff_eq_neg.mp h1
    have hZ0 : (M 0, S 0) = branchTwoPoint P A0 (S 0 2) := by
      refine Prod.ext hM0 (PiLp.ext fun i ↦ ?_)
      fin_cases i <;> simp [hS0_0, hS0_1]
    have hZ_stat : IsAveragedODESol P A0 (fun _ ↦ (branchTwoPoint P A0 (S 0 2)).1)
        (fun _ ↦ (branchTwoPoint P A0 (S 0 2)).2) := by
      rw [isAveragedODESol_iff]
      refine ⟨continuousOn_const, continuousOn_const, fun t _ ↦ ?_⟩
      have hmem : branchTwoPoint P A0 (S 0 2) ∈ harmonicBranchPlus P A0 :=
        (branchTwoPoint_mem_harmonicBranchPlus_iff hp.ne' hlt.le _).mpr
          ⟨by linarith [hs.1, hS0_2.1], by linarith [hs.1, hS0_2.2]⟩
      have hstat := (isHarmonicState_iff_mem_union hp.ne' A0
        (branchTwoPoint P A0 (S 0 2)).1 (branchTwoPoint P A0 (S 0 2)).2).mpr (Or.inr hmem.1)
      rw [hstat.avgField_eq_zero, smul_zero]
      exact (hasDerivAt_const t (branchTwoPoint P A0 (S 0 2))).hasDerivWithinAt
    obtain ⟨heqM, heqS⟩ := eqOn_of_isAveragedODESol h hZ_stat (congrArg Prod.fst hZ0)
      (congrArg Prod.snd hZ0)
    intro t ht
    have hMt : M t = -A0 := heqM ht
    have hSt : S t = (branchTwoPoint P A0 (S 0 2)).2 := heqS ht
    have hSt2 : S t 2 = S 0 2 := by rw [hSt]; rfl
    have hS_band : S t 2 ∈ Icc s (betaR P A0 - s) := by
      rw [hSt2]; exact ⟨by linarith [hs.1, hS0_2.1], by linarith [hs.1, hS0_2.2]⟩
    refine ⟨hS_band, (branchTwoPoint_mem_harmonicBranchPlus_iff hp.ne' hlt.le _).mpr
      ⟨hs.1.trans_le hS_band.1, by linarith [hs.1, hS_band.2]⟩, ?_, ?_⟩
    · have hXt : (M t, S t) = branchTwoPoint P A0 (S t 2) := by
        rw [hSt2]
        exact Prod.ext hMt hSt
      rw [hXt, sub_self, norm_zero]
      simp only [mul_zero, zero_mul, le_rfl]
    · simp only [mul_zero]
      have hXt0 : (M t, S t) = (M 0, S 0) :=
        Prod.ext (hMt.trans hM0.symm) (hSt.trans (congrArg Prod.snd hZ0).symm)
      exact hsub_tub (hXt0.symm ▸ hinit)
  · have hR_pos : 0 < attractionConst P s * d := mul_pos hcattr_pos hd_pos
    have hs_pos : 0 < s := hs.1
    let Φ : ℝ → ℝ := fun τ ↦
      max (max ((2 * s - S τ 2) / s) ((S τ 2 - (betaR P A0 - 2 * s)) / s))
        (normalDistSq P A0 (M τ, S τ) / ((attractionConst P s * d) ^ 2))
    have hΦ_cont : ContinuousOn Φ (Ici 0) := by
      have hs2 : ContinuousOn (fun τ ↦ S τ 2) (Ici 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn h.continuousOn_S
      have h0 : ContinuousOn (fun τ ↦ (M τ).re + A0.re) (Ici 0) :=
        (Complex.continuous_re.comp_continuousOn h.continuousOn_M).add continuousOn_const
      have h1 : ContinuousOn (fun τ ↦ (M τ).im + A0.im) (Ici 0) :=
        (Complex.continuous_im.comp_continuousOn h.continuousOn_M).add continuousOn_const
      have hs0 : ContinuousOn (fun τ ↦ S τ 0 + P.alphaR * A0.re) (Ici 0) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
          h.continuousOn_S).add continuousOn_const
      have hs1 : ContinuousOn (fun τ ↦ S τ 1 + P.alphaR * A0.im) (Ici 0) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp_continuousOn
          h.continuousOn_S).add continuousOn_const
      dsimp only [Φ, normalDistSq]
      refine ContinuousOn.sup
        (ContinuousOn.sup ((continuousOn_const.sub hs2).div_const s)
          ((hs2.sub continuousOn_const).div_const s)) ?_
      have hnum : ContinuousOn (fun τ ↦
          ((M τ).re + A0.re) ^ 2 + ((M τ).im + A0.im) ^ 2 +
            (S τ 0 + P.alphaR * A0.re) ^ 2 + (S τ 1 + P.alphaR * A0.im) ^ 2) (Ici 0) :=
        (((h0.pow 2).add (h1.pow 2)).add ((hs0.pow 2).add (hs1.pow 2))).congr
          (fun τ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply]; ring)
      exact hnum.div_const ((attractionConst P s * d) ^ 2)
    have hΦ0 : Φ 0 < 1 := by
      have hlo0 : 2 * s ≤ (S 0).ofLp 2 := hS0_2.1
      have hhi0 : (S 0).ofLp 2 ≤ betaR P A0 - 2 * s := hS0_2.2
      dsimp only [Φ]
      refine max_lt (max_lt ?_ ?_) ?_
      · rw [div_lt_one hs_pos]; linarith only [hs_pos, hlo0]
      · rw [div_lt_one hs_pos]; linarith only [hs_pos, hhi0]
      · rw [div_lt_one (sq_pos_of_pos hR_pos)]
        have hmax_pos : 0 < anchoredLyapMaxCoeff P s := anchoredLyapMaxCoeff_pos P hs_pos
        have hcattr_sq : (attractionConst P s) ^ 2 =
            2 * anchoredLyapMaxCoeff P s / anchoredLyapMinCoeff P := by
          rw [attractionConst, Real.sq_sqrt (by positivity)]
        have hcm1 : anchoredLyapMinCoeff P ≤ 1 / 4 := min_le_left _ _
        have hcm2 : 3 / 4 ≤ anchoredLyapMaxCoeff P s := le_max_left _ _
        have hcm : anchoredLyapMinCoeff P < anchoredLyapMaxCoeff P s := by
          linarith only [hcm1, hcm2]
        have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd_pos
        calc normalDistSq P A0 (M 0, S 0) ≤ 2 * d ^ 2 := hnd0
          _ < (2 * anchoredLyapMaxCoeff P s / anchoredLyapMinCoeff P) * d ^ 2 := by
              rw [div_mul_eq_mul_div, lt_div_iff₀ hmin_pos]
              nlinarith only [hcm, hd2_pos]
          _ = (attractionConst P s * d) ^ 2 := by rw [mul_pow, hcattr_sq]
    have hΦ_lt_one : ∀ t ∈ Ici (0 : ℝ), Φ t < 1 := by
      intro t ht
      by_contra hnot
      obtain ⟨tstar, htstar, hΦtstar, hlt_Ico⟩ := exists_first_ge_Icc ht
        (hΦ_cont.mono Icc_subset_Ici_self) hΦ0 (not_lt.mp hnot)
      have hS_Ico : ∀ τ ∈ Ico 0 tstar, S τ 2 ∈ Icc s 1 := fun τ hτ ↦ by
        have h1 := max_lt_iff.mp (max_lt_iff.mp (hlt_Ico τ hτ)).1
        rw [div_lt_one hs_pos, div_lt_one hs_pos] at h1
        exact ⟨by linarith only [h1.1], by linarith only [h1.2, hs_pos, hbeta_le]⟩
      have hnd_Ico : ∀ τ ∈ Ico 0 tstar,
          normalDistSq P A0 (M τ, S τ) ≤ (attractionConst P s * d) ^ 2 := fun τ hτ ↦ by
        have h1 := (max_lt_iff.mp (hlt_Ico τ hτ)).2
        rw [div_lt_one (sq_pos_of_pos hR_pos)] at h1
        exact h1.le
      obtain ⟨hnd_ts, hS3_ts⟩ := hstep tstar htstar.1 hS_Ico hnd_Ico tstar ⟨htstar.1.le, le_rfl⟩
      have hexp_lt : Real.exp (-2 * μ * tstar) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith only [hμ_pos, htstar.1])
      have hexp_nn : 0 ≤ Real.exp (-μ * tstar) := Real.exp_nonneg _
      have hS3_abs : |S tstar 2 - S 0 2| ≤ s / 2 := by
        calc |S tstar 2 - S 0 2| ≤ B * (1 - Real.exp (-μ * tstar)) := hS3_ts
          _ ≤ B := by nlinarith only [hB_nn, hexp_nn]
          _ ≤ s / 2 := hB_le
      rw [abs_le] at hS3_abs
      have hlo0 : 2 * s ≤ (S 0).ofLp 2 := hS0_2.1
      have hhi0 : (S 0).ofLp 2 ≤ betaR P A0 - 2 * s := hS0_2.2
      have hlo_ts : -(s / 2) ≤ (S tstar).ofLp 2 - (S 0).ofLp 2 := hS3_abs.1
      have hhi_ts : (S tstar).ofLp 2 - (S 0).ofLp 2 ≤ s / 2 := hS3_abs.2
      have hR2_pos : 0 < (attractionConst P s * d) ^ 2 := sq_pos_of_pos hR_pos
      have hlt_new : Φ tstar < 1 := by
        dsimp only [Φ]
        refine max_lt (max_lt ?_ ?_) ?_
        · rw [div_lt_one hs_pos]; linarith only [hs_pos, hlo0, hlo_ts]
        · rw [div_lt_one hs_pos]; linarith only [hs_pos, hhi0, hhi_ts]
        · rw [div_lt_one hR2_pos]
          nlinarith only [hnd_ts, hexp_lt, hR2_pos]
      linarith only [hΦtstar, hlt_new]
    intro t ht
    have hΦt := hΦ_lt_one t ht
    have hS_Ico : ∀ τ ∈ Ico 0 (t + 1), S τ 2 ∈ Icc s 1 := fun τ hτ ↦ by
      have h1 := max_lt_iff.mp (max_lt_iff.mp (hΦ_lt_one τ hτ.1)).1
      rw [div_lt_one hs.1, div_lt_one hs.1] at h1
      exact ⟨by linarith only [h1.1], by linarith only [h1.2, hs.1, hbeta_le]⟩
    have hnd_Ico : ∀ τ ∈ Ico 0 (t + 1),
        normalDistSq P A0 (M τ, S τ) ≤ (attractionConst P s * d) ^ 2 := fun τ hτ ↦ by
      have h1 := (max_lt_iff.mp (hΦ_lt_one τ hτ.1)).2
      rw [div_lt_one (sq_pos_of_pos hR_pos)] at h1
      exact h1.le
    obtain ⟨hnd_t, _⟩ := hstep (t + 1) (by linarith only [show 0 ≤ t from ht]) hS_Ico hnd_Ico t
      ⟨ht, by linarith only⟩
    have h1 := max_lt_iff.mp (max_lt_iff.mp hΦt).1
    rw [div_lt_one hs.1, div_lt_one hs.1] at h1
    have hS_band : S t 2 ∈ Icc s (betaR P A0 - s) :=
      ⟨by linarith only [h1.1], by linarith only [h1.2]⟩
    have hexp_sq : Real.exp (-2 * μ * t) = (Real.exp (-μ * t)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hsqrt_le : Real.sqrt (normalDistSq P A0 (M t, S t)) ≤
        attractionConst P s * d * Real.exp (-μ * t) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, ← hexp_sq]
      exact hnd_t
    have hdist_le := (norm_sub_branchTwoPoint_le_sqrt_normalDistSq P A0 (M t, S t)).trans hsqrt_le
    refine ⟨hS_band, (branchTwoPoint_mem_harmonicBranchPlus_iff hp.ne' hlt.le _).mpr
      ⟨hs.1.trans_le hS_band.1, by linarith [hs.1, hS_band.2]⟩, hdist_le, ?_⟩
    rw [mem_tubularNeighborhood_iff]
    refine ⟨hS_band, ?_⟩
    have hexp_one : Real.exp (-μ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [show 0 ≤ t from ht])
    have hsub_eq : (M t, S t) - branchTwoPoint P A0 (S t 2) =
        (M t + A0, WithLp.toLp 2 ![S t 0 + P.alphaR * A0.re, S t 1 + P.alphaR * A0.im, 0]) := by
      refine Prod.ext (by simp [sub_neg_eq_add]) (PiLp.ext fun i ↦ ?_)
      fin_cases i <;> simp [sub_neg_eq_add]
    have hnorm_eq :
        ‖(M t + A0, WithLp.toLp 2 ![S t 0 + P.alphaR * A0.re, S t 1 + P.alphaR * A0.im])‖ =
        ‖(M t, S t) - branchTwoPoint P A0 (S t 2)‖ := by
      rw [hsub_eq, Prod.norm_def, Prod.norm_def]
      congr 1
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_three]
      simp
    rw [hnorm_eq]
    exact hdist_le.trans (mul_le_of_le_one_right hR_pos.le hexp_one)

/-- **Lemma `\ref{lat}` (`\eqref{Drd2}`)**: under the hypotheses of
`branchPlus_exponential_attraction`, the Euclidean distance `Metric.infDist (M t, S t)
(harmonicBranchPlus P A0)` decays exponentially for all `t ≥ 0` and in particular is
uniformly `O(d)` on `[0, L / p]` (including `[0, p⁻¹]`). -/
theorem infDist_harmonicBranchPlus_le {P : MBEParams} (hp : 0 < P.p) {A0 : ℂ}
    (hlt : |P.alphaR| * ‖A0‖ < 1) {s : ℝ} (hs : s ∈ Ioo 0 (betaR P A0 / 4)) {d : ℝ}
    (hd0 : 0 ≤ d) (hd : d ≤ attractionRadiusThreshold P A0 s)
    {M : ℝ → ℂ} {S : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsAveragedODESol P A0 M S)
    (hinit : (M 0, S 0) ∈ tubularNeighborhood P A0 (2 * s) (betaR P A0 - 2 * s) d)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    Metric.infDist (M t, S t) (harmonicBranchPlus P A0) ≤
      attractionConst P s * d * Real.exp (-(P.p * attractionExpRate P s) * t) ∧
    Metric.infDist (M t, S t) (harmonicBranchPlus P A0) ≤ attractionConst P s * d := by
  obtain ⟨_, hmem, hdist, _⟩ := branchPlus_exponential_attraction hp hlt hs hd0 hd h hinit t ht
  have hinf : Metric.infDist (M t, S t) (harmonicBranchPlus P A0) ≤
      dist (M t, S t) (branchTwoPoint P A0 (S t 2)) :=
    Metric.infDist_le_dist_of_mem hmem
  rw [dist_eq_norm] at hinf
  have hexp_one : Real.exp (-(P.p * attractionExpRate P s) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have := mul_pos hp (attractionExpRate_pos hp hs.1)
      nlinarith [show 0 ≤ t from ht])
  have h1 := hinf.trans hdist
  exact ⟨h1, h1.trans (by nlinarith [mul_nonneg (attractionConst_pos P hs.1).le hd0])⟩

end AttractionToBranchPlus

end Papers.arxiv_2603_18772

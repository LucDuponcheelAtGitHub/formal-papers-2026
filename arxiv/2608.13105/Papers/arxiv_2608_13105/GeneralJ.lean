module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matvei Fedin, Kirill Gubarev, Andrey
   Morozov, "Limits of the inverse scattering problem", arXiv:2608.13105 (v1),
   https://arxiv.org/abs/2608.13105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13105.HarmonicPotential
public import Papers.arxiv_2608_13105.ConstantForce

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hypothetical General Relation for $\mathbf{J}_\infty$ (§6)

Formalizes Section 6 of `arXiv:2608.13105v1` (`Tomography.tex:900–937`),
testing `hypotheticalJInf` on the harmonic oscillator (`910–931`),
constant force (`934`), and general conservative potentials (`936`). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2608_13105

open Filter InnerProductSpace MeasureTheory Real Set Topology

section HarmonicGeneralJ

/-- For the harmonic oscillator, $\mathbf{J}_v$ is purely normal (`Tomography.tex:910`). -/
theorem harmonicExactJv_inner_tangent (θ ρ v : ℝ) :
    ⟪harmonicExactJv θ ρ v, unitTangent θ⟫_ℝ = 0 := by
  rw [harmonicExactJv_apply, inner_smul_left, RCLike.conj_to_real,
    inner_unitNormal_unitTangent, mul_zero]

/-- Step-by-step derivation of $\mathbf{J}_\infty = \sqrt{1 - \|\mathbf{J}_v\|^2 / (4 v^4)} \,
\mathbf{J}_v$ for the harmonic oscillator (`Tomography.tex:920–930`). -/
theorem harmonic_hypotheticalJInf_deriv (θ ρ : ℝ) {v : ℝ} (hv : 0 < v)
    (hdisc : 2 * |harmonicChordS ρ| ≤ v ^ 2) :
    let ε := 1 / v ^ 2; let s := harmonicChordS ρ; let y := Real.arcsin (2 * ε * s) / 2
    let jv := (2 / ε) * Real.sin y
    Real.sin y = ε * jv / 2 ∧ 2 * ε * s = Real.sin (2 * y) ∧
      Real.sin (2 * y) = 2 * Real.sin y * Real.cos y ∧
      2 * Real.sin y * Real.cos y = 2 * Real.sin y * Real.sqrt (1 - Real.sin y ^ 2) ∧
      2 * Real.sin y * Real.sqrt (1 - Real.sin y ^ 2) =
        ε * jv * Real.sqrt (1 - ε ^ 2 * jv ^ 2 / 4) ∧
      s = (1 / 2 : ℝ) * jv * Real.sqrt (1 - jv ^ 2 / (4 * v ^ 4)) ∧
      harmonicExactJv θ ρ v = (-jv) • unitNormal θ ∧ ‖harmonicExactJv θ ρ v‖ ^ 2 = jv ^ 2 ∧
      infVectorRayIntegral harmonicForce (chordEntry θ ρ) (unitTangent θ) (chordLength ρ) =
        (-jv * Real.sqrt (1 - jv ^ 2 / (4 * v ^ 4))) • unitNormal θ ∧
      (-jv * Real.sqrt (1 - jv ^ 2 / (4 * v ^ 4))) • unitNormal θ =
        Real.sqrt (1 - ‖harmonicExactJv θ ρ v‖ ^ 2 / (4 * v ^ 4)) •
          harmonicExactJv θ ρ v := by
  intro ε s y jv
  have hv2 : (0 : ℝ) < v ^ 2 := sq_pos_of_pos hv; have hε : 0 < ε := div_pos one_pos hv2
  have hsin_eq : Real.sin y = ε * jv / 2 := by dsimp only [jv]; field_simp [hε.ne']
  have habs : |2 * ε * s| ≤ 1 := by
    rw [show 2 * ε * s = 2 * s / v ^ 2 by dsimp only [ε]; ring, abs_div, abs_mul,
      abs_of_pos two_pos, abs_of_pos hv2]
    exact div_le_one_of_le₀ hdisc hv2.le
  have h_asin : 2 * ε * s = Real.sin (2 * y) := by
    rw [show 2 * y = Real.arcsin (2 * ε * s) by dsimp only [y]; ring, Real.sin_arcsin
      (abs_le.mp habs).1 (abs_le.mp habs).2]
  have hy := Real.arcsin_mem_Icc (2 * ε * s)
  have hcos_eq : Real.cos y = Real.sqrt (1 - Real.sin y ^ 2) := Real.cos_eq_sqrt_one_sub_sin_sq
    (by dsimp only [y]; linarith [hy.1, Real.pi_pos])
    (by dsimp only [y]; linarith [hy.2, Real.pi_pos])
  have h_step5 : 2 * Real.sin y * Real.sqrt (1 - Real.sin y ^ 2) =
      ε * jv * Real.sqrt (1 - ε ^ 2 * jv ^ 2 / 4) := by
    rw [hsin_eq, show 2 * (ε * jv / 2) = ε * jv by ring,
      show (ε * jv / 2) ^ 2 = ε ^ 2 * jv ^ 2 / 4 by ring]
  have hs_eq : s = (1 / 2 : ℝ) * jv * Real.sqrt (1 - jv ^ 2 / (4 * v ^ 4)) :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero hε.ne') (by
      rw [show 2 * ε * ((1 / 2 : ℝ) * jv * Real.sqrt (1 - jv ^ 2 / (4 * v ^ 4))) =
        ε * jv * Real.sqrt (1 - jv ^ 2 / (4 * v ^ 4)) by ring, h_asin, Real.sin_two_mul y, hcos_eq,
        h_step5, show ε ^ 2 * jv ^ 2 / 4 = jv ^ 2 / (4 * v ^ 4) by dsimp only [ε]; field_simp])
  have hJv_eq : harmonicExactJv θ ρ v = (-jv) • unitNormal θ := by
    rw [harmonicExactJv_apply]; congr 1; dsimp only [jv, y, ε, s]; field_simp
  have hJv_norm : ‖harmonicExactJv θ ρ v‖ ^ 2 = jv ^ 2 := by
    rw [hJv_eq, norm_smul, norm_unitNormal, mul_one, Real.norm_eq_abs, sq_abs, neg_sq]
  refine ⟨hsin_eq, h_asin, Real.sin_two_mul y, by rw [hcos_eq], h_step5, hs_eq, hJv_eq, hJv_norm,
    by rw [harmonic_infVectorRayIntegral]; congr 1; change -2 * s = _; linarith [hs_eq],
    by rw [hJv_norm, hJv_eq, smul_smul]; congr 1; ring⟩

/-- Exact verification of Eq. (6.1) (`hypotheticalJInf`) for the harmonic oscillator on
$2|s(\rho)| \le v^2$ (`Tomography.tex:910–931`). -/
theorem harmonic_hypotheticalJInf (θ ρ : ℝ) {v : ℝ} (hv : 0 < v)
    (hdisc : 2 * |harmonicChordS ρ| ≤ v ^ 2) :
    let Jv := harmonicExactJv θ ρ v
    ⟪Jv, unitNormal θ⟫_ℝ ^ 2 / v ^ 4 < 4 ∧
      0 < Real.sqrt (4 - ⟪Jv, unitNormal θ⟫_ℝ ^ 2 / v ^ 4) - ⟪Jv, unitTangent θ⟫_ℝ / v ^ 2 ∧
      hypotheticalJInf v (unitNormal θ) (unitTangent θ) Jv =
        Real.sqrt (1 - ‖Jv‖ ^ 2 / (4 * v ^ 4)) • Jv ∧
      hypotheticalJInf v (unitNormal θ) (unitTangent θ) Jv =
        infVectorRayIntegral harmonicForce (chordEntry θ ρ) (unitTangent θ) (chordLength ρ) := by
  intro Jv; have hd := harmonic_hypotheticalJInf_deriv θ ρ hv hdisc
  set ε := 1 / v ^ 2; set s := harmonicChordS ρ
  set y := Real.arcsin (2 * ε * s) / 2; set jv := (2 / ε) * Real.sin y
  have h_bound : ⟪Jv, unitNormal θ⟫_ℝ ^ 2 / v ^ 4 < 4 := by
    have hy := Real.arcsin_mem_Icc (2 * ε * s)
    have hcos : 0 ≤ Real.cos (2 * y) := Real.cos_nonneg_of_mem_Icc
      ⟨by dsimp only [y]; linarith [hy.1], by dsimp only [y]; linarith [hy.2]⟩
    rw [Real.cos_two_mul', Real.cos_sq' y] at hcos; dsimp only [Jv]
    rw [hd.2.2.2.2.2.2.1, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      norm_unitNormal, one_pow, mul_one, neg_sq, show jv ^ 2 / v ^ 4 = 4 * Real.sin y ^ 2 by
        dsimp only [jv, ε]; field_simp [hv.ne']; ring]
    linarith
  have hden_pos :
      0 < Real.sqrt (4 - ⟪Jv, unitNormal θ⟫_ℝ ^ 2 / v ^ 4) - ⟪Jv, unitTangent θ⟫_ℝ / v ^ 2 := by
    rw [harmonicExactJv_inner_tangent, zero_div, sub_zero]
    exact Real.sqrt_pos.mpr (sub_pos.mpr h_bound)
  have h_eq_sqrt : hypotheticalJInf v (unitNormal θ) (unitTangent θ) Jv =
      Real.sqrt (1 - ‖Jv‖ ^ 2 / (4 * v ^ 4)) • Jv := by
    rw [hypotheticalJInf_eq_hypotheticalJInfUnrationalized (norm_unitNormal θ) (norm_unitTangent θ)
      (inner_unitNormal_unitTangent θ) h_bound.le hden_pos.ne',
      hypotheticalJInfUnrationalized_of_ortho_tangent (norm_unitNormal θ) (norm_unitTangent θ)
        (inner_unitNormal_unitTangent θ) (harmonicExactJv_inner_tangent θ ρ v)]
  exact ⟨h_bound, hden_pos, h_eq_sqrt,
    by rw [h_eq_sqrt, ← hd.2.2.2.2.2.2.2.2.2, ← hd.2.2.2.2.2.2.2.2.1]⟩

/-- Exact verification of Eq. (6.1) along `harmonicChordOrbit` at
$T = \mathrm{harmonicChordTime}\,\rho\,v$ (`Tomography.tex:910–931`). -/
theorem harmonicOrbit_hypotheticalJInf {θ ρ v : ℝ} (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0) (hv : 0 < v)
    (hdisc : 2 * |harmonicChordS ρ| ≤ v ^ 2) :
    let T := harmonicChordTime ρ v
    let x := harmonicChordOrbit (chordEntry θ ρ) (harmonicChordB θ ρ T)
    let Jv := vectorRayIntegral 1 v (deriv x 0) (deriv x T)
    hypotheticalJInf v (unitNormal θ) (unitTangent θ) Jv =
      infVectorRayIntegral harmonicForce (chordEntry θ ρ) (unitTangent θ) (chordLength ρ) := by
  intro T x Jv
  rw [show Jv = harmonicExactJv θ ρ v from
    (harmonicExactJv_eq_vectorRayIntegral hρ hρ0 hv hdisc).2.2.2]
  exact (harmonic_hypotheticalJInf θ ρ hv hdisc).2.2.2

end HarmonicGeneralJ

section ConstantForceGeneralJ

private noncomputable def e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun | 0 => (1 : ℝ) | 1 => 0
private noncomputable def e2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun | 0 => (0 : ℝ) | 1 => 1
private lemma lp2_pair_eq (a b : ℝ) :
    (WithLp.toLp 2 fun | 0 => a | 1 => b : EuclideanSpace ℝ (Fin 2)) = a • e1 + b • e2 := by
  ext i; fin_cases i <;> simp [e1, e2]
private lemma lp2_norm_sq' (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [sq_abs]
private lemma lp2_norm_eq_one' {v : EuclideanSpace ℝ (Fin 2)}
    (h : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1) : ‖v‖ = 1 :=
  (sq_eq_one_iff.mp ((lp2_norm_sq' v).trans h)).resolve_right (by linarith [norm_nonneg v])
private lemma lp2_inner_eq' (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring
private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

private lemma norm_sq_eq_inner_sq_add_inner_sq' {n τ x : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) :
    ‖x‖ ^ 2 = ⟪x, n⟫_ℝ ^ 2 + ⟪x, τ⟫_ℝ ^ 2 := by
  have hnsq : n.ofLp 0 ^ 2 + n.ofLp 1 ^ 2 = 1 := by rw [← lp2_norm_sq', hn, one_pow]
  have hτsq : τ.ofLp 0 ^ 2 + τ.ofLp 1 ^ 2 = 1 := by rw [← lp2_norm_sq', hτ, one_pow]
  have hnt' : n.ofLp 0 * τ.ofLp 0 + n.ofLp 1 * τ.ofLp 1 = 0 := by rwa [lp2_inner_eq'] at hnt
  rw [lp2_norm_sq', lp2_inner_eq', lp2_inner_eq']
  have hdet : (n.ofLp 0 * τ.ofLp 1 - n.ofLp 1 * τ.ofLp 0) ^ 2 = 1 := by
    linear_combination (τ.ofLp 0 ^ 2 + τ.ofLp 1 ^ 2) * hnsq + hτsq - (n.ofLp 0 * τ.ofLp 0 +
      n.ofLp 1 * τ.ofLp 1) * hnt'
  linear_combination -(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * hdet + (x.ofLp 0 * n.ofLp 0 + x.ofLp 1 *
    n.ofLp 1) ^ 2 * hτsq + (x.ofLp 0 * τ.ofLp 0 + x.ofLp 1 * τ.ofLp 1) ^ 2 * hnsq - 2 * (x.ofLp 0 *
    n.ofLp 0 + x.ofLp 1 * n.ofLp 1) * (x.ofLp 0 * τ.ofLp 0 + x.ofLp 1 * τ.ofLp 1) * hnt'

private lemma constForce_time_sq_rationalized_eq {g τ : EuclideanSpace ℝ (Fin 2)} {L v : ℝ}
    (hg : g ≠ 0) (hL : 0 ≤ L) (hcond : L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2) :
    let A := v ^ 2 + L * ⟪g, τ⟫_ℝ; let D := Real.sqrt (A ^ 2 - ‖g‖ ^ 2 * L ^ 2)
    0 < D ∧ 0 < A + D ∧ (v * constForceTime g τ L v) ^ 2 * (A + D) = 2 * L ^ 2 * v ^ 2 := by
  intro A D; have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hdisc := constForce_discriminant_pos hL hcond; have hD : 0 < D := Real.sqrt_pos.mpr hdisc
  have hAD : 0 < A + D := add_pos (by have := mul_nonneg hL hgn.le; linarith) hD
  have hprod : (A - D) * (A + D) = ‖g‖ ^ 2 * L ^ 2 := by linear_combination -Real.sq_sqrt hdisc.le
  refine ⟨hD, hAD, ?_⟩
  rw [mul_pow, constForceTime_of_ne_zero hg, Real.sq_sqrt (mul_nonneg (by positivity)
    (nonneg_of_mul_nonneg_left (by rw [hprod]; positivity) hAD)), show v ^ 2 * ((2 / ‖g‖ ^ 2) *
    (A - D)) * (A + D) = 2 * v ^ 2 * ((A - D) * (A + D)) / ‖g‖ ^ 2 by ring, hprod]
  field_simp [pow_ne_zero 2 hgn.ne']

private lemma constForce_lin_num_pos {g τ : EuclideanSpace ℝ (Fin 2)} {L v c : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hcond : L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2) (hc : 0 < c)
    (hpos : 0 < c * v ^ 2 + (c - 2) * L * ⟪g, τ⟫_ℝ) :
    0 < c * L * v ^ 2 - (v * constForceTime g τ L v) ^ 2 * ⟪g, τ⟫_ℝ := by
  by_cases hg : g = 0
  · subst hg; rw [inner_zero_left, mul_zero, sub_zero]; positivity
  · obtain ⟨_, hAD, hu2⟩ := constForce_time_sq_rationalized_eq hg hL.le hcond
    set A := v ^ 2 + L * ⟪g, τ⟫_ℝ; set D := Real.sqrt (A ^ 2 - ‖g‖ ^ 2 * L ^ 2)
    have hmul : (c * L * v ^ 2 - (v * constForceTime g τ L v) ^ 2 * ⟪g, τ⟫_ℝ) * (A + D) =
        L * v ^ 2 * (c * v ^ 2 + (c - 2) * L * ⟪g, τ⟫_ℝ + c * D) := by
      rw [sub_mul, mul_assoc _ ⟪g, τ⟫_ℝ (A + D), mul_comm ⟪g, τ⟫_ℝ, ← mul_assoc _ (A + D), hu2]
      dsimp only [A]; ring
    exact pos_of_mul_pos_left (hmul ▸ by positivity) hAD.le

/-- Algebraic radicand identity for Eq. (6.1) in a constant force field (`Tomography.tex:934`):
$u^2 (4 v^4 - u^2 \langle \mathbf{g}, \mathbf{n} \rangle^2) =
(2 L v^2 - u^2 \langle \mathbf{g}, \boldsymbol{\tau} \rangle)^2$ for $u = v T$. -/
theorem constForce_hypothetical_radicand_eq {g n τ : EuclideanSpace ℝ (Fin 2)} {L v : ℝ}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) (hL : 0 ≤ L) (hv : 0 < v)
    (hcond : L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2) :
    let u := v * constForceTime g τ L v
    u ^ 2 * (4 * v ^ 4 - u ^ 2 * ⟪g, n⟫_ℝ ^ 2) = (2 * L * v ^ 2 - u ^ 2 * ⟪g, τ⟫_ℝ) ^ 2 := by
  intro u; dsimp only [u]
  linear_combination (-4 * v ^ 4) * constForceTime_sq_quartic hL hv hcond +
    (v * constForceTime g τ L v) ^ 4 * norm_sq_eq_inner_sq_add_inner_sq' (x := g) hn hτ hnt

/-- Strict positivity of $2 L v^2 - (v T)^2 \langle \mathbf{g}, \boldsymbol{\tau} \rangle$ for
$T = \mathrm{constForceTime}\,\mathbf{g}\,\boldsymbol{\tau}\,L\,v$. -/
theorem constForce_hypothetical_num_pos {g τ : EuclideanSpace ℝ (Fin 2)} {L v : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hcond : L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2) :
    let u := v * constForceTime g τ L v
    0 < 2 * L * v ^ 2 - u ^ 2 * ⟪g, τ⟫_ℝ :=
  constForce_lin_num_pos hL hv hcond two_pos (by norm_num; positivity)

private lemma constForce_Jv_eq (g τ : EuclideanSpace ℝ (Fin 2)) (L v : ℝ) :
    let T := constForceTime g τ L v; let v_in := (L / T) • τ - (1 / 2 : ℝ) • (T • g)
    vectorRayIntegral 1 v v_in (v_in + T • g) = (v * T) • g := by
  simp only [vectorRayIntegral_apply, one_mul, add_sub_cancel_left, smul_smul]

private lemma constForce_sqrt_factor_eq {g n τ : EuclideanSpace ℝ (Fin 2)} {L v : ℝ}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0)
    (hL : 0 < L) (hv : 0 < v) (hcond : L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2) :
    let u := v * constForceTime g τ L v
    ⟪u • g, n⟫_ℝ ^ 2 / v ^ 4 ≤ 4 ∧ u * Real.sqrt (4 - ⟪u • g, n⟫_ℝ ^ 2 / v ^ 4) =
      (2 * L * v ^ 2 - u ^ 2 * ⟪g, τ⟫_ℝ) / v ^ 2 := by
  intro u; have hu_pos : 0 < u := mul_pos hv (constForceTime_pos hL hv hcond)
  have hrad := constForce_hypothetical_radicand_eq (g := g) hn hτ hnt hL.le hv hcond
  have hnum := constForce_hypothetical_num_pos (g := g) hL hv hcond
  have h_in_n : ⟪u • g, n⟫_ℝ ^ 2 / v ^ 4 = u ^ 2 * ⟪g, n⟫_ℝ ^ 2 / v ^ 4 := by
    rw [inner_smul_left, RCLike.conj_to_real]; ring
  have h4_nn : 0 ≤ 4 * v ^ 4 - u ^ 2 * ⟪g, n⟫_ℝ ^ 2 :=
    nonneg_of_mul_nonneg_right (by rw [hrad]; positivity) (sq_pos_of_pos hu_pos)
  have hv4_sq : Real.sqrt (v ^ 4) = v ^ 2 := by
    rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  refine ⟨by rw [h_in_n, div_le_iff₀ (pow_pos hv 4)]; linarith, ?_⟩
  rw [show 4 - ⟪u • g, n⟫_ℝ ^ 2 / v ^ 4 = (4 * v ^ 4 - u ^ 2 * ⟪g, n⟫_ℝ ^ 2) / v ^ 4 by
      rw [h_in_n]; field_simp [hv.ne'], Real.sqrt_div h4_nn, hv4_sq, mul_div_assoc',
    show u * Real.sqrt (4 * v ^ 4 - u ^ 2 * ⟪g, n⟫_ℝ ^ 2) = Real.sqrt (u ^ 2) *
      Real.sqrt (4 * v ^ 4 - u ^ 2 * ⟪g, n⟫_ℝ ^ 2) by rw [Real.sqrt_sq hu_pos.le],
    ← Real.sqrt_mul (sq_nonneg u), hrad, Real.sqrt_sq hnum.le]

/-- Exact verification of `hypotheticalJInfUnrationalized` for a constant force field
$\mathbf{F}(\mathbf{x}) = \mathbf{g}$ (`Tomography.tex:934`). -/
theorem constForce_hypotheticalJInfUnrationalized {g n τ : EuclideanSpace ℝ (Fin 2)}
    (x_in : EuclideanSpace ℝ (Fin 2)) {L v : ℝ}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0)
    (hL : 0 < L) (hv : 0 < v) (hcond : L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2) :
    let T := constForceTime g τ L v; let v_in := (L / T) • τ - (1 / 2 : ℝ) • (T • g)
    let v_out := v_in + T • g; let Jv := vectorRayIntegral 1 v v_in v_out
    hypotheticalJInfUnrationalized v n τ Jv = infVectorRayIntegral (fun _ ↦ g) x_in τ L := by
  intro T v_in v_out Jv; set u := v * T
  rw [hypotheticalJInfUnrationalized_apply, constForce_infVectorRayIntegral,
    show Jv = u • g from constForce_Jv_eq g τ L v, smul_smul]; congr 1
  rw [show ((Real.sqrt (4 - ⟪u • g, n⟫_ℝ ^ 2 / v ^ 4) + ⟪u • g, τ⟫_ℝ / v ^ 2) / 2) * u =
      (u * Real.sqrt (4 - ⟪u • g, n⟫_ℝ ^ 2 / v ^ 4) + u ^ 2 * ⟪g, τ⟫_ℝ / v ^ 2) / 2 by
      simp only [inner_smul_left, RCLike.conj_to_real]; ring,
    (constForce_sqrt_factor_eq hn hτ hnt hL hv hcond).2]; field_simp [hv.ne']; ring

/-- Exact verification of Eq. (6.1) (`hypotheticalJInf`) for a constant force field
$\mathbf{F}(\mathbf{x}) = \mathbf{g}$ under $v^2 > L(\|\mathbf{g}\| - g_\parallel)$ and
$v^2 > L g_\parallel$ (`Tomography.tex:934`). -/
theorem constForce_hypotheticalJInf {g n τ : EuclideanSpace ℝ (Fin 2)}
    (x_in : EuclideanSpace ℝ (Fin 2)) {L v : ℝ}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) (hL : 0 < L) (hv : 0 < v)
    (hcond : L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2) (hpar : L * ⟪g, τ⟫_ℝ < v ^ 2) :
    let T := constForceTime g τ L v; let v_in := (L / T) • τ - (1 / 2 : ℝ) • (T • g)
    let v_out := v_in + T • g; let Jv := vectorRayIntegral 1 v v_in v_out
    ⟪Jv, n⟫_ℝ ^ 2 / v ^ 4 ≤ 4 ∧
      0 < Real.sqrt (4 - ⟪Jv, n⟫_ℝ ^ 2 / v ^ 4) - ⟪Jv, τ⟫_ℝ / v ^ 2 ∧
      hypotheticalJInf v n τ Jv = infVectorRayIntegral (fun _ ↦ g) x_in τ L := by
  intro T v_in v_out Jv; set u := v * T; have hJv_eq : Jv = u • g := constForce_Jv_eq g τ L v
  obtain ⟨hdisc, hsqrt_eq⟩ := constForce_sqrt_factor_eq hn hτ hnt hL hv hcond
  have hden_pos : 0 < Real.sqrt (4 - ⟪Jv, n⟫_ℝ ^ 2 / v ^ 4) - ⟪Jv, τ⟫_ℝ / v ^ 2 := by
    have hpar_num : 0 < L * v ^ 2 - u ^ 2 * ⟪g, τ⟫_ℝ := by
      have h := constForce_lin_num_pos hL hv hcond one_pos (by linarith); rwa [one_mul] at h
    have hsc : u * v ^ 2 * (Real.sqrt (4 - ⟪u • g, n⟫_ℝ ^ 2 / v ^ 4) - ⟪u • g, τ⟫_ℝ / v ^ 2) =
        2 * (L * v ^ 2 - u ^ 2 * ⟪g, τ⟫_ℝ) := by
      rw [mul_sub, mul_comm u (v ^ 2), mul_assoc (v ^ 2) u, hsqrt_eq, inner_smul_left,
        RCLike.conj_to_real]; field_simp [hv.ne']; ring
    rw [hJv_eq]; exact pos_of_mul_pos_right (hsc ▸ mul_pos two_pos hpar_num)
      (mul_pos (mul_pos hv (constForceTime_pos hL hv hcond)) (sq_pos_of_pos hv)).le
  rw [← hJv_eq] at hdisc; refine ⟨hdisc, hden_pos, ?_⟩
  rw [hypotheticalJInf_eq_hypotheticalJInfUnrationalized hn hτ hnt hdisc hden_pos.ne']
  exact constForce_hypotheticalJInfUnrationalized x_in hn hτ hnt hL hv hcond

/-- Corollary of `constForce_hypotheticalJInf` replacing $v^2 > L g_\parallel$ with
$v^2 > L \|\mathbf{g}\|$. -/
theorem constForce_hypotheticalJInf_of_norm_lt {g n τ : EuclideanSpace ℝ (Fin 2)}
    (x_in : EuclideanSpace ℝ (Fin 2)) {L v : ℝ}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) (hL : 0 < L) (hv : 0 < v)
    (hcond : L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2) (hnorm : L * ‖g‖ < v ^ 2) :
    let T := constForceTime g τ L v; let v_in := (L / T) • τ - (1 / 2 : ℝ) • (T • g)
    let v_out := v_in + T • g; let Jv := vectorRayIntegral 1 v v_in v_out
    0 < Real.sqrt (4 - ⟪Jv, n⟫_ℝ ^ 2 / v ^ 4) - ⟪Jv, τ⟫_ℝ / v ^ 2 ∧
      hypotheticalJInf v n τ Jv = infVectorRayIntegral (fun _ ↦ g) x_in τ L := by
  have h := constForce_hypotheticalJInf x_in hn hτ hnt hL hv hcond (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (by simpa [hτ] using (abs_le.mp (abs_real_inner_le_norm g τ)).2)
      hL.le) hnorm)
  exact ⟨h.2.1, h.2.2⟩

/-- Corollary of `constForce_hypotheticalJInf` above $v^2 > 2 L \|\mathbf{g}\|$. -/
theorem constForce_hypotheticalJInf_of_two_mul_norm_lt {g n τ : EuclideanSpace ℝ (Fin 2)}
    (x_in : EuclideanSpace ℝ (Fin 2)) {L v : ℝ}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0)
    (hL : 0 < L) (hv : 0 < v) (hvel : 2 * L * ‖g‖ < v ^ 2) :
    let T := constForceTime g τ L v; let v_in := (L / T) • τ - (1 / 2 : ℝ) • (T • g)
    let v_out := v_in + T • g; let Jv := vectorRayIntegral 1 v v_in v_out
    0 < Real.sqrt (4 - ⟪Jv, n⟫_ℝ ^ 2 / v ^ 4) - ⟪Jv, τ⟫_ℝ / v ^ 2 ∧
      hypotheticalJInf v n τ Jv = infVectorRayIntegral (fun _ ↦ g) x_in τ L := by
  have hcs : |⟪g, τ⟫_ℝ| ≤ ‖g‖ := by simpa [hτ] using abs_real_inner_le_norm g τ
  have hcond : L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2 := lt_of_le_of_lt ((mul_le_mul_of_nonneg_left
    (show ‖g‖ - ⟪g, τ⟫_ℝ ≤ 2 * ‖g‖ by linarith [(abs_le.mp hcs).1]) hL.le).trans_eq (by ring))
    hvel
  exact constForce_hypotheticalJInf_of_norm_lt x_in hn hτ hnt hL hv hcond
    (by linarith [mul_nonneg hL.le (norm_nonneg g)])

private lemma e1_e2_facts :
    e1 ≠ 0 ∧ e2 ≠ 0 ∧ ‖e1‖ = 1 ∧ ‖e2‖ = 1 ∧ ⟪e1, e1⟫_ℝ = 1 ∧ ⟪e1, e2⟫_ℝ = 0 ∧ ⟪e2, e1⟫_ℝ = 0 :=
  ⟨fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [e1] using congrArg (·.ofLp 0) h),
    fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [e2] using congrArg (·.ofLp 1) h),
    lp2_norm_eq_one' (by norm_num [e1]), lp2_norm_eq_one' (by norm_num [e2]),
    by rw [lp2_inner_eq']; norm_num [e1], by rw [lp2_inner_eq']; norm_num [e1, e2],
    by rw [lp2_inner_eq']; norm_num [e1, e2]⟩

/-- Singularity witness for `hypotheticalJInf` at $L = 4$, $\mathbf{g} = \boldsymbol{\tau} =
\mathbf{e}_1$, $\mathbf{n} = \mathbf{e}_2$, $v = 1$: `hypotheticalJInfUnrationalized` recovers
$L\mathbf{g}$ while `hypotheticalJInf` has vanishing denominator and returns $0$. -/
theorem constForce_hypotheticalJInf_singularity_witness :
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun | 0 => (1 : ℝ) | 1 => 0
    let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun | 0 => (0 : ℝ) | 1 => 1
    let L : ℝ := 4; let g := e₁; let τ := e₁; let n := e₂; let v : ℝ := 1
    let T := constForceTime g τ L v; let v_in := (L / T) • τ - (1 / 2 : ℝ) • (T • g)
    let v_out := v_in + T • g; let Jv := vectorRayIntegral 1 v v_in v_out
    0 < T ∧ constForceTrajectory 0 v_in g T = 0 + L • τ ∧ ‖v_in‖ = v ∧
      L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2 ∧
      hypotheticalJInfUnrationalized v n τ Jv = infVectorRayIntegral (fun _ ↦ g) 0 τ L ∧
      Real.sqrt (4 - ⟪Jv, n⟫_ℝ ^ 2 / v ^ 4) - ⟪Jv, τ⟫_ℝ / v ^ 2 = 0 ∧
      hypotheticalJInf v n τ Jv = 0 ∧
      hypotheticalJInf v n τ Jv ≠ infVectorRayIntegral (fun _ ↦ g) 0 τ L := by
  intro e₁ e₂ L g τ n v T v_in v_out Jv
  obtain ⟨he₁_ne, _, hτ1, hn1, hgg, hgn, hnt⟩ := e1_e2_facts
  have hge : g = e1 := rfl; have hτe : τ = e1 := rfl; have hne : n = e2 := rfl
  have hcond : L * (‖g‖ - ⟪g, τ⟫_ℝ) < v ^ 2 := by rw [hge, hτe, hτ1, hgg]; norm_num [L, v]
  have hT_pos : 0 < T := constForceTime_pos (by norm_num) (by norm_num) hcond
  have hT_eq : T = 2 := (sq_eq_sq₀ hT_pos.le (by norm_num)).mp (by
    have hsq9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp only [T]; rw [hge, hτe, constForceTime_of_ne_zero he₁_ne, Real.sq_sqrt] <;>
      · rw [hτ1, hgg]; norm_num [L, v, hsq9])
  have hJv_eq : Jv = (2 : ℝ) • e1 := by
    rw [show Jv = (v * T) • g from constForce_Jv_eq g τ L v, hT_eq, hge]; norm_num [v]
  have hden_zero : Real.sqrt (4 - ⟪Jv, n⟫_ℝ ^ 2 / v ^ 4) - ⟪Jv, τ⟫_ℝ / v ^ 2 = 0 := by
    rw [hJv_eq, hne, hτe, inner_smul_left, inner_smul_left, RCLike.conj_to_real, hgn, hgg]
    norm_num [v, sqrt_four_eq_two]
  have hJhyp_zero : hypotheticalJInf v n τ Jv = 0 := by
    rw [hypotheticalJInf_apply, hden_zero, div_zero, zero_smul]
  refine ⟨hT_pos, (constForceTrajectory_eq_exit_iff hT_pos.ne').mpr rfl,
    constForceTime_initial_speed (by rw [hτe, hτ1]) (by norm_num) (by norm_num) hcond, hcond,
    constForce_hypotheticalJInfUnrationalized 0 (by rw [hne, hn1]) (by rw [hτe, hτ1])
      (by rw [hne, hτe, hnt]) (by norm_num) (by norm_num) hcond,
    hden_zero, hJhyp_zero, fun h ↦ smul_ne_zero (by norm_num : (L : ℝ) ≠ 0) (hge ▸ he₁_ne)
      (by rwa [hJhyp_zero, constForce_infVectorRayIntegral, eq_comm] at h)⟩

end ConstantForceGeneralJ

section GeneralPotentialFailure

private lemma hasFDerivAt_coord0 (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) (InnerProductSpace.toDual ℝ _ e1) p :=
  by convert (InnerProductSpace.toDual ℝ _ e1).hasFDerivAt (x := p) using 1
     ext1 y; simp [InnerProductSpace.toDual_apply_apply, lp2_inner_eq', e1]
private lemma hasFDerivAt_coord1 (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) (InnerProductSpace.toDual ℝ _ e2) p :=
  by convert (InnerProductSpace.toDual ℝ _ e2).hasFDerivAt (x := p) using 1
     ext1 y; simp [InnerProductSpace.toDual_apply_apply, lp2_inner_eq', e2]

private lemma neg_gradient_eq_of_toDual {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} {c₀ c₁ : ℝ}
    (h : HasFDerivAt U (c₀ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e1 +
      c₁ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e2) p) :
    -gradient U p = (WithLp.toLp 2 fun | 0 => -c₀ | 1 => -c₁ : EuclideanSpace ℝ (Fin 2)) := by
  have hd : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 fun | 0 => c₀ | 1 => c₁) =
      c₀ • InnerProductSpace.toDual ℝ _ e1 + c₁ • InnerProductSpace.toDual ℝ _ e2 := by
    rw [lp2_pair_eq, map_add, map_smul, map_smul]
  rw [← hd] at h; rw [h.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]
  ext i; fin_cases i <;> simp

private lemma hasDerivAt_lp2_pair {x₀ x₁ : ℝ → ℝ} {x₀' x₁' t : ℝ}
    (h0 : HasDerivAt x₀ x₀' t) (h1 : HasDerivAt x₁ x₁' t) :
    HasDerivAt (fun s : ℝ ↦ (WithLp.toLp 2 fun | 0 => x₀ s | 1 => x₁ s : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 fun | 0 => x₀' | 1 => x₁' : EuclideanSpace ℝ (Fin 2)) t := by
  rw [show (fun s : ℝ ↦ (WithLp.toLp 2 fun | 0 => x₀ s | 1 => x₁ s : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ x₀ s • e1 + x₁ s • e2 from funext fun s ↦ lp2_pair_eq _ _, lp2_pair_eq]
  exact (h0.smul_const e1).add (h1.smul_const e2)

private lemma intervalIntegral_lp2_pair {f₀ f₁ : ℝ → ℝ} {a b : ℝ}
    (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) :
    (∫ s in a..b, (WithLp.toLp 2 fun | 0 => f₀ s | 1 => f₁ s : EuclideanSpace ℝ (Fin 2))) =
      (WithLp.toLp 2 fun | 0 => (∫ s in a..b, f₀ s) | 1 => (∫ s in a..b, f₁ s) :
        EuclideanSpace ℝ (Fin 2)) := by
  have hi : (∫ s in a..b, f₀ s • e1 + f₁ s • e2) =
      (∫ s in a..b, f₀ s • e1) + (∫ s in a..b, f₁ s • e2) := intervalIntegral.integral_add
    ((hf₀.smul continuous_const).intervalIntegrable a b)
    ((hf₁.smul continuous_const).intervalIntegrable a b)
  rw [show (fun s : ℝ ↦ (WithLp.toLp 2 fun | 0 => f₀ s | 1 => f₁ s : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ f₀ s • e1 + f₁ s • e2 from funext fun s ↦ lp2_pair_eq _ _, lp2_pair_eq, hi,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]

private lemma hasDerivAt_mul_sqrt2 (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt 2 * s) (Real.sqrt 2) t := by
  simpa using (hasDerivAt_id' t).const_mul (Real.sqrt 2)

/-- Exact scattering counterexample to Eq. (6.1) (`Tomography.tex:936`): for
$U(x, y) = -g_0 x + y^2$ ($g_0 = 4\sqrt{2}/\pi$) along $\theta = 0, \rho = 0$ at $v = \sqrt{3}$,
$\mathbf{x}(t)$ solves $\ddot{\mathbf{x}} = -\nabla U(\mathbf{x})$ with
$\mathrm{hypotheticalJInf}(\sqrt{3}, \mathbf{n}, \boldsymbol{\tau}, \mathbf{J}_v) =
2\sqrt{2}\,\mathbf{n} \ne \frac{8\sqrt{2}}{\pi}\,\mathbf{n} = \mathbf{J}_\infty$. -/
theorem generalPotential_hypotheticalJInf_counterexample :
    let g₀ : ℝ := 4 * Real.sqrt 2 / Real.pi
    let U : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ -g₀ * p.ofLp 0 + p.ofLp 1 ^ 2
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦ -gradient U p
    let T : ℝ := Real.pi / (2 * Real.sqrt 2)
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 fun
      | 0 => (g₀ / 2) * t * (t - T)
      | 1 => -Real.cos (Real.sqrt 2 * t) + Real.sin (Real.sqrt 2 * t)
    let n := unitNormal 0; let τ := unitTangent 0
    let Jv := vectorRayIntegral 1 (Real.sqrt 3) (deriv x 0) (deriv x T)
    let J_inf := infVectorRayIntegral F (chordEntry 0 0) τ (chordLength 0)
    0 < T ∧ x 0 = chordEntry 0 0 ∧ x T = chordExit 0 0 ∧
      (∀ t : ℝ, HasDerivAt (deriv x) (F (x t)) t) ∧ ‖deriv x 0‖ = Real.sqrt 3 ∧
      Jv = (2 * Real.sqrt 3) • n ∧ J_inf = (8 * Real.sqrt 2 / Real.pi) • n ∧
      hypotheticalJInf (Real.sqrt 3) n τ Jv = (2 * Real.sqrt 2) • n ∧
      hypotheticalJInf (Real.sqrt 3) n τ Jv ≠ J_inf := by
  intro g₀ U F T x n τ Jv J_inf
  have hpi := Real.pi_pos; have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hg₀T : g₀ * T = 2 := by dsimp only [g₀, T]; field_simp [hpi.ne', hsq2.ne']; ring
  have hsq2T : Real.sqrt 2 * T = Real.pi / 2 := by dsimp only [T]; field_simp [hsq2.ne']
  have hF_eq : ∀ p : EuclideanSpace ℝ (Fin 2),
      F p = WithLp.toLp 2 fun | 0 => g₀ | 1 => -2 * p.ofLp 1 := fun p ↦ by
    have hU : HasFDerivAt U ((-g₀) • InnerProductSpace.toDual ℝ _ e1 +
        (2 * p.ofLp 1) • InnerProductSpace.toDual ℝ _ e2) p := by
      convert ((hasFDerivAt_coord0 p).const_mul (-g₀)).add ((hasFDerivAt_coord1 p).pow 2) using 1
      ext1 q; simp [nsmul_eq_mul, mul_assoc]
    rw [show F p = -gradient U p from rfl, neg_gradient_eq_of_toDual hU]
    ext i; fin_cases i <;> simp [neg_mul]
  have hx_d1 : ∀ t : ℝ, HasDerivAt x (WithLp.toLp 2 fun
      | 0 => g₀ * t - g₀ * T / 2
      | 1 => Real.sqrt 2 * Real.sin (Real.sqrt 2 * t) +
          Real.sqrt 2 * Real.cos (Real.sqrt 2 * t)) t := fun t ↦ hasDerivAt_lp2_pair
    ((((hasDerivAt_id' t).const_mul (g₀ / 2)).mul ((hasDerivAt_id' t).sub_const T)).congr_deriv
      (by ring))
    ((((Real.hasDerivAt_cos (Real.sqrt 2 * t)).comp t (hasDerivAt_mul_sqrt2 t)).neg.add
      ((Real.hasDerivAt_sin (Real.sqrt 2 * t)).comp t (hasDerivAt_mul_sqrt2 t))).congr_deriv
        (by ring))
  have hx_ode : ∀ t : ℝ, HasDerivAt (deriv x) (F (x t)) t := fun t ↦ by
    rw [show deriv x = fun s : ℝ ↦ (WithLp.toLp 2 fun
        | 0 => g₀ * s - g₀ * T / 2
        | 1 => Real.sqrt 2 * Real.sin (Real.sqrt 2 * s) +
          Real.sqrt 2 * Real.cos (Real.sqrt 2 * s) : EuclideanSpace ℝ (Fin 2)) from
      funext fun s ↦ (hx_d1 s).deriv, hF_eq]
    refine hasDerivAt_lp2_pair
      (by simpa using ((hasDerivAt_id' t).const_mul g₀).sub_const (g₀ * T / 2))
      (((((Real.hasDerivAt_sin (Real.sqrt 2 * t)).comp t (hasDerivAt_mul_sqrt2 t)).const_mul
        (Real.sqrt 2)).add (((Real.hasDerivAt_cos (Real.sqrt 2 * t)).comp t
          (hasDerivAt_mul_sqrt2 t)).const_mul (Real.sqrt 2))).congr_deriv ?_)
    dsimp only [x]
    linear_combination (Real.cos (Real.sqrt 2 * t) - Real.sin (Real.sqrt 2 * t)) * hsq2_sq
  have hdx0 : deriv x 0 = WithLp.toLp 2 fun | 0 => (-1 : ℝ) | 1 => Real.sqrt 2 := by
    rw [(hx_d1 0).deriv]; ext i; fin_cases i <;> simp; linarith [hg₀T]
  have hdxT : deriv x T = WithLp.toLp 2 fun | 0 => (1 : ℝ) | 1 => Real.sqrt 2 := by
    rw [(hx_d1 T).deriv]; ext i; fin_cases i <;> simp [hsq2T]; linarith [hg₀T]
  have hn_e1 : n = e1 := by ext i; fin_cases i <;> simp [n, e1]
  have hJv_eq : Jv = (2 * Real.sqrt 3) • n := by
    rw [show Jv = vectorRayIntegral 1 (Real.sqrt 3) (deriv x 0) (deriv x T) from rfl,
      vectorRayIntegral_apply, one_mul, hdxT, hdx0, hn_e1]; ext i; fin_cases i <;> simp [e1]; ring
  have hJinf_eq : J_inf = (8 * Real.sqrt 2 / Real.pi) • n := by
    have hfn : (fun s : ℝ ↦ F (chordEntry 0 0 + s • τ)) = fun s ↦ (WithLp.toLp 2 fun
        | 0 => g₀ | 1 => -2 * (s - 1) : EuclideanSpace ℝ (Fin 2)) := by
      ext1 s; rw [hF_eq]; ext i; fin_cases i <;> simp [chordEntry_apply, chordLength_apply, τ]; ring
    have hc : Continuous (fun s : ℝ ↦ -2 * (s - 1)) :=
      continuous_const.mul (continuous_id'.sub continuous_const)
    have hs1 : ∫ s in (0 : ℝ)..2, (-2 * (s - 1)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (((hasDerivAt_id' s).sub_const
          1).pow 2).neg.congr_deriv (by simp)) (hc.intervalIntegrable _ _)]; norm_num
    rw [show J_inf = infVectorRayIntegral F (chordEntry 0 0) τ (chordLength 0) from rfl,
      infVectorRayIntegral_apply, show chordLength 0 = 2 by simp [chordLength_apply], hfn,
      intervalIntegral_lp2_pair continuous_const hc, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, hs1, hn_e1]; ext i; fin_cases i <;> simp [e1, g₀]; ring
  have h_hyp : hypotheticalJInf (Real.sqrt 3) n τ Jv = (2 * Real.sqrt 2) • n := by
    rw [hypotheticalJInf_apply, hJv_eq, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, inner_unitNormal_unitTangent, norm_smul, norm_unitNormal 0]
    simp only [one_pow, mul_one, mul_zero, zero_div, sub_zero, Real.norm_eq_abs, sq_abs]
    rw [show (Real.sqrt 3) ^ 4 = 9 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq3_sq]; norm_num,
      mul_pow, hsq3_sq, show (4 : ℝ) - 2 ^ 2 * 3 / 9 = (2 * Real.sqrt 2 / Real.sqrt 3) ^ 2 by
        rw [div_pow, mul_pow, hsq2_sq, hsq3_sq]; norm_num, Real.sqrt_sq (by positivity), smul_smul]
    congr 1; field_simp [hsq2.ne', hsq3.ne']; ring_nf; rw [hsq2_sq, hsq3_sq]; ring
  refine ⟨div_pos hpi (by positivity), by ext i; fin_cases i <;> simp [x, chordEntry_apply],
    by ext i; fin_cases i <;> simp [x, chordExit_apply, hsq2T], hx_ode,
    (sq_eq_sq₀ (norm_nonneg _) hsq3.le).mp (by
      rw [hdx0, lp2_norm_sq']; norm_num [hsq2_sq, hsq3_sq]),
    hJv_eq, hJinf_eq, h_hyp, fun heq ↦ ?_⟩
  rw [h_hyp, hJinf_eq] at heq; have h0 := congrArg (⟪·, n⟫_ℝ) heq
  simp only [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    show ‖n‖ = 1 from norm_unitNormal 0, one_pow, mul_one] at h0
  have h1 := congrArg (· * Real.pi) h0; rw [div_mul_cancel₀ _ hpi.ne'] at h1
  linarith [mul_left_cancel₀ (mul_ne_zero two_ne_zero hsq2.ne')
    (h1.trans (show 8 * Real.sqrt 2 = (2 * Real.sqrt 2) * 4 by ring)), Real.pi_lt_four]

private lemma tendsto_base_of_vsq_tendsto {J_v : ℝ → EuclideanSpace ℝ (Fin 2)}
    {J_inf Q : EuclideanSpace ℝ (Fin 2)}
    (htend : Tendsto (fun v : ℝ ↦ v ^ 2 • (J_v v - J_inf)) atTop (𝓝 Q)) :
    Tendsto J_v atTop (𝓝 J_inf) := by
  have h := (tendsto_const_nhds (x := J_inf)).add
    (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_pow_atTop two_ne_zero)).smul htend)
  rw [zero_smul, add_zero] at h; refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
  rw [smul_smul, one_div_mul_cancel (pow_ne_zero 2 hv.ne'), one_smul]; module

private lemma tendsto_of_order_two_bound
    {J_v : ℝ → EuclideanSpace ℝ (Fin 2)} {J_inf Q : EuclideanSpace ℝ (Fin 2)} {C : ℝ}
    (hbound : ∀ᶠ v : ℝ in atTop, ‖J_v v - (J_inf + (1 / v ^ 2) • Q)‖ ≤ C / v ^ 4) :
    Tendsto (fun v : ℝ ↦ v ^ 2 • (J_v v - J_inf)) atTop (𝓝 Q) ∧ Tendsto J_v atTop (𝓝 J_inf) := by
  have htend : Tendsto (fun v : ℝ ↦ v ^ 2 • (J_v v - J_inf)) atTop (𝓝 Q) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := C)).div_atTop (tendsto_pow_atTop two_ne_zero))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hbound] with v hv hb
    rw [show v ^ 2 • (J_v v - J_inf) - Q = v ^ 2 • (J_v v - (J_inf + (1 / v ^ 2) • Q)) by
      simp only [smul_sub, smul_add, smul_smul, mul_one_div_cancel (pow_ne_zero 2 hv.ne'), one_smul]
      module, norm_smul, Real.norm_of_nonneg (sq_nonneg v)]
    exact (mul_le_mul_of_nonneg_left hb (sq_nonneg v)).trans_eq (by field_simp [hv.ne'])
  exact ⟨htend, tendsto_base_of_vsq_tendsto htend⟩

private lemma pert_radial_tendsto {J_v : ℝ → EuclideanSpace ℝ (Fin 2)}
    {n τ J_inf : EuclideanSpace ℝ (Fin 2)} (hJ : Tendsto J_v atTop (𝓝 J_inf)) :
    Tendsto (fun v : ℝ ↦ ⟪J_v v, n⟫_ℝ ^ 2 / v ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun v : ℝ ↦ ⟪J_v v, n⟫_ℝ ^ 2 / v ^ 4) atTop (𝓝 0) ∧
      Tendsto (fun v : ℝ ↦ ⟪J_v v, τ⟫_ℝ / v ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun v : ℝ ↦ 4 - ⟪J_v v, n⟫_ℝ ^ 2 / v ^ 4) atTop (𝓝 4) := by
  have hJn := Filter.Tendsto.inner (𝕜 := ℝ) hJ (tendsto_const_nhds (x := n))
  have hv4 := (hJn.pow 2).div_atTop (tendsto_pow_atTop (by norm_num : 4 ≠ 0))
  exact ⟨(hJn.pow 2).div_atTop (tendsto_pow_atTop two_ne_zero), hv4,
    (Filter.Tendsto.inner (𝕜 := ℝ) hJ tendsto_const_nhds).div_atTop
      (tendsto_pow_atTop two_ne_zero), by simpa using (tendsto_const_nhds (x := (4 : ℝ))).sub hv4⟩

/-- Perturbative $O(v^{-2})$ compatibility criterion for `hypotheticalJInfUnrationalized` from the
$v^2 (\mathbf{J}_v - \mathbf{J}_\infty) \to \mathbf{Q}$ limit (`Tomography.tex:936`). -/
theorem hypotheticalJInfUnrationalized_pert_order_two_of_tendsto
    {J_v : ℝ → EuclideanSpace ℝ (Fin 2)} {n τ J_inf Q : EuclideanSpace ℝ (Fin 2)}
    (htend : Tendsto (fun v : ℝ ↦ v ^ 2 • (J_v v - J_inf)) atTop (𝓝 Q)) :
    Tendsto (fun v : ℝ ↦ v ^ 2 • (hypotheticalJInfUnrationalized v n τ (J_v v) - J_inf))
      atTop (𝓝 (Q + (1 / 2 : ℝ) • (⟪J_inf, τ⟫_ℝ • J_inf))) := by
  have hJ_lim := tendsto_base_of_vsq_tendsto htend
  obtain ⟨hv2, _, _, hrad_lim⟩ := pert_radial_tendsto (n := n) (τ := τ) hJ_lim
  have hden_lim : Tendsto (fun v : ℝ ↦ Real.sqrt (4 - ⟪J_v v, n⟫_ℝ ^ 2 / v ^ 4) + 2) atTop (𝓝 4) :=
    by simpa [sqrt_four_eq_two, show (2 : ℝ) + 2 = 4 by norm_num] using
      ((Real.continuous_sqrt.tendsto 4).comp hrad_lim).add_const 2
  have hα_lim : Tendsto (fun v : ℝ ↦
      (Real.sqrt (4 - ⟪J_v v, n⟫_ℝ ^ 2 / v ^ 4) - 2) * v ^ 2) atTop (𝓝 0) := by
    have hq : Tendsto (fun v : ℝ ↦ -(⟪J_v v, n⟫_ℝ ^ 2 / v ^ 2) /
        (Real.sqrt (4 - ⟪J_v v, n⟫_ℝ ^ 2 / v ^ 4) + 2)) atTop (𝓝 (-0 / 4)) :=
      hv2.neg.div hden_lim (by norm_num)
    rw [neg_zero, zero_div] at hq; refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hrad_lim.eventually (Ici_mem_nhds (by norm_num : (0 : ℝ) < 4))] with v hv hrad
    set s := Real.sqrt (4 - ⟪J_v v, n⟫_ℝ ^ 2 / v ^ 4)
    have hdiff : (s - 2) * (s + 2) = -(⟪J_v v, n⟫_ℝ ^ 2 / v ^ 4) := by
      linear_combination Real.sq_sqrt hrad
    rw [div_eq_iff (by positivity : s + 2 ≠ 0), mul_right_comm, hdiff]; field_simp [hv.ne']
  have hlim : Tendsto (fun v : ℝ ↦ v ^ 2 • (J_v v - J_inf) +
      (((Real.sqrt (4 - ⟪J_v v, n⟫_ℝ ^ 2 / v ^ 4) - 2) * v ^ 2 + ⟪J_v v, τ⟫_ℝ) / 2) • J_v v)
      atTop (𝓝 (Q + (1 / 2 : ℝ) • (⟪J_inf, τ⟫_ℝ • J_inf))) := by
    simpa [one_div, zero_add, div_eq_inv_mul, mul_smul] using htend.add (((hα_lim.add
      (Filter.Tendsto.inner (𝕜 := ℝ) hJ_lim (tendsto_const_nhds (x := τ)))).div_const 2).smul
      hJ_lim)
  refine hlim.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
  rw [hypotheticalJInfUnrationalized_apply, smul_sub, smul_sub, smul_smul,
    show v ^ 2 * ((Real.sqrt (4 - ⟪J_v v, n⟫_ℝ ^ 2 / v ^ 4) + ⟪J_v v, τ⟫_ℝ / v ^ 2) / 2) =
      v ^ 2 + ((Real.sqrt (4 - ⟪J_v v, n⟫_ℝ ^ 2 / v ^ 4) - 2) * v ^ 2 + ⟪J_v v, τ⟫_ℝ) / 2 by
      field_simp [hv.ne']; ring, add_smul]; module

/-- Perturbative $O(v^{-2})$ compatibility criterion for `hypotheticalJInfUnrationalized`
(`Tomography.tex:936`). -/
theorem hypotheticalJInfUnrationalized_pert_order_two
    {J_v : ℝ → EuclideanSpace ℝ (Fin 2)} {n τ J_inf Q : EuclideanSpace ℝ (Fin 2)} {C : ℝ}
    (hbound : ∀ᶠ v : ℝ in atTop, ‖J_v v - (J_inf + (1 / v ^ 2) • Q)‖ ≤ C / v ^ 4) :
    Tendsto (fun v : ℝ ↦ v ^ 2 • (hypotheticalJInfUnrationalized v n τ (J_v v) - J_inf))
      atTop (𝓝 (Q + (1 / 2 : ℝ) • (⟪J_inf, τ⟫_ℝ • J_inf))) :=
  hypotheticalJInfUnrationalized_pert_order_two_of_tendsto (tendsto_of_order_two_bound hbound).1

/-- Perturbative $O(v^{-2})$ compatibility criterion for `hypotheticalJInf` in an orthonormal frame
$(\mathbf{n}, \boldsymbol{\tau})$ (`Tomography.tex:936`). -/
theorem hypotheticalJInf_pert_order_two
    {J_v : ℝ → EuclideanSpace ℝ (Fin 2)} {n τ J_inf Q : EuclideanSpace ℝ (Fin 2)} {C : ℝ}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0)
    (hbound : ∀ᶠ v : ℝ in atTop, ‖J_v v - (J_inf + (1 / v ^ 2) • Q)‖ ≤ C / v ^ 4) :
    Tendsto (fun v : ℝ ↦ v ^ 2 • (hypotheticalJInf v n τ (J_v v) - J_inf))
      atTop (𝓝 (Q + (1 / 2 : ℝ) • (⟪J_inf, τ⟫_ℝ • J_inf))) := by
  obtain ⟨_, hv4, hv2, hrad_lim⟩ :=
    pert_radial_tendsto (n := n) (τ := τ) (tendsto_of_order_two_bound hbound).2
  have hden_lim : Tendsto (fun v : ℝ ↦ Real.sqrt (4 - ⟪J_v v, n⟫_ℝ ^ 2 / v ^ 4) -
      ⟪J_v v, τ⟫_ℝ / v ^ 2) atTop (𝓝 2) := by
    simpa [sqrt_four_eq_two] using ((Real.continuous_sqrt.tendsto 4).comp hrad_lim).sub hv2
  refine (hypotheticalJInfUnrationalized_pert_order_two (n := n) hbound).congr' ?_
  filter_upwards [hv4.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 4)),
    hden_lim.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2))] with v hdisc hden
  rw [hypotheticalJInf_eq_hypotheticalJInfUnrationalized hn hτ hnt hdisc hden.ne']

/-- Necessary $O(v^{-2})$ compatibility condition: `hypotheticalJInf v n τ (J_v v) = J_inf`
eventually implies $\mathbf{Q} + \frac{1}{2} \langle \mathbf{J}_\infty, \boldsymbol{\tau}
\rangle \mathbf{J}_\infty = \mathbf{0}$ (`Tomography.tex:936`). -/
theorem hypotheticalJInf_pert_compat_eq_zero
    {J_v : ℝ → EuclideanSpace ℝ (Fin 2)} {n τ J_inf Q : EuclideanSpace ℝ (Fin 2)} {C : ℝ}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0)
    (hbound : ∀ᶠ v : ℝ in atTop, ‖J_v v - (J_inf + (1 / v ^ 2) • Q)‖ ≤ C / v ^ 4)
    (hexact : ∀ᶠ v : ℝ in atTop, hypotheticalJInf v n τ (J_v v) = J_inf) :
    Q + (1 / 2 : ℝ) • (⟪J_inf, τ⟫_ℝ • J_inf) = 0 :=
  tendsto_nhds_unique (hypotheticalJInf_pert_order_two hn hτ hnt hbound)
    (tendsto_const_nhds.congr' (by filter_upwards [hexact] with v hv; rw [hv, sub_self, smul_zero]))

/-- Concrete quadratic potential witness failing compatibility (`Tomography.tex:936`): for
$U(x, y) = -x y - x$ along $\theta = 0, \rho = 0$, $\mathbf{J}_\infty = (2, 0)$,
$\langle \mathbf{J}_\infty, \boldsymbol{\tau} \rangle = 0$, $\mathbf{Q}[\mathbf{F}] = (0, -2/3)$,
and $\mathbf{Q}[\mathbf{F}] + \frac{1}{2} \langle \mathbf{J}_\infty, \boldsymbol{\tau} \rangle
\mathbf{J}_\infty \ne \mathbf{0}$. -/
theorem quadraticPotential_pert_incompatibility :
    let U : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ -(p.ofLp 0 * p.ofLp 1) - p.ofLp 0
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦ -gradient U p
    let x_in := chordEntry 0 0; let τ := unitTangent 0; let L := chordLength 0
    let J_inf := infVectorRayIntegral F x_in τ L
    F = (fun p ↦ WithLp.toLp 2 fun | 0 => p.ofLp 1 + 1 | 1 => p.ofLp 0) ∧
      J_inf = (2 : ℝ) • unitNormal 0 ∧ ⟪J_inf, τ⟫_ℝ = 0 ∧
      pertQ F x_in τ L 1 1 = (-2 / 3 : ℝ) • τ ∧
      pertQ F x_in τ L 1 1 + (1 / 2 : ℝ) • (⟪J_inf, τ⟫_ℝ • J_inf) ≠ 0 := by
  intro U F x_in τ L J_inf
  have hn_e1 : unitNormal 0 = e1 := by ext i; fin_cases i <;> simp [e1]
  have hτ_e2 : τ = e2 := by ext i; fin_cases i <;> simp [τ, e2]
  have hL2 : L = 2 := by simp [L, chordLength_apply]
  have hxin : x_in = -e2 := by
    ext i; fin_cases i <;> simp [x_in, chordEntry_apply, chordLength_apply, e2]
  have hF_eq : F = fun p ↦ WithLp.toLp 2 fun | 0 => p.ofLp 1 + 1 | 1 => p.ofLp 0 := by
    ext1 p; have h0 := hasFDerivAt_coord0 p; have h1 := hasFDerivAt_coord1 p
    have hU : HasFDerivAt U ((-(p.ofLp 1 + 1)) • InnerProductSpace.toDual ℝ _ e1 +
        (-p.ofLp 0) • InnerProductSpace.toDual ℝ _ e2) p := by
      convert (h0.mul h1).neg.sub h0 using 1
      ext1 q; simp [InnerProductSpace.toDual_apply_apply, lp2_inner_eq', e1, e2]; ring
    rw [show F p = -gradient U p from rfl, neg_gradient_eq_of_toDual hU]
    ext i; fin_cases i <;> simp
  have hDF : ∀ p v : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ F p v = WithLp.toLp 2 fun | 0 => v.ofLp 1 | 1 => v.ofLp 0 := fun p v ↦ by
    have hF' : HasFDerivAt F ((InnerProductSpace.toDual ℝ _ e2).smulRight e1 +
        (InnerProductSpace.toDual ℝ _ e1).smulRight e2) p := by
      rw [hF_eq, show (fun q : EuclideanSpace ℝ (Fin 2) ↦ (WithLp.toLp 2 fun
          | 0 => q.ofLp 1 + 1 | 1 => q.ofLp 0 : EuclideanSpace ℝ (Fin 2))) =
        fun q ↦ (q.ofLp 1 + 1) • e1 + q.ofLp 0 • e2 from funext fun q ↦ lp2_pair_eq _ _]
      exact (((hasFDerivAt_coord1 p).add_const 1).smul_const e1).add
        ((hasFDerivAt_coord0 p).smul_const e2)
    rw [hF'.fderiv]; ext i; fin_cases i <;>
      simp [InnerProductSpace.toDual_apply_apply, lp2_inner_eq', e1, e2]
  have hJinf_eq : J_inf = (2 : ℝ) • unitNormal 0 := by
    rw [show J_inf = infVectorRayIntegral F x_in τ L from rfl, infVectorRayIntegral_apply, hL2,
      show (fun s : ℝ ↦ F (x_in + s • τ)) = fun s ↦ (WithLp.toLp 2 fun | 0 => s | 1 => 0 :
        EuclideanSpace ℝ (Fin 2)) by rw [hF_eq]; ext1 s; ext i; fin_cases i <;> simp [hxin, hτ_e2,
        e2], intervalIntegral_lp2_pair continuous_id' continuous_const, integral_id,
      intervalIntegral.integral_zero, hn_e1]; ext i; fin_cases i <;> simp [e1]; norm_num
  have hJinf_τ : ⟪J_inf, τ⟫_ℝ = 0 := by
    rw [hJinf_eq, inner_smul_left, RCLike.conj_to_real, inner_unitNormal_unitTangent, mul_zero]
  have hY1S : pertY1Source F x_in τ L 1 =
      fun η : ℝ ↦ (WithLp.toLp 2 fun | 0 => 8 * η | 1 => 0 : EuclideanSpace ℝ (Fin 2)) := by
    ext1 η; ext i; rw [pertY1Source_apply, unperturbedChord_apply, hL2, hF_eq]
    fin_cases i <;> simp [hxin, hτ_e2, e2]; ring
  have hquad_int : ∀ c b : ℝ, Continuous (fun η : ℝ ↦ 8 * c * η - 8 * η ^ 2) ∧
      ∫ η in (0 : ℝ)..b, (8 * c * η - 8 * η ^ 2) = 4 * c * b ^ 2 - (8 / 3 : ℝ) * b ^ 3 :=
    fun c b ↦ by
      have hc : Continuous (fun η : ℝ ↦ 8 * c * η - 8 * η ^ 2) :=
        (continuous_const.mul continuous_id').sub (continuous_const.mul (continuous_id'.pow 2))
      exact ⟨hc, by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun η _ ↦ (((hasDerivAt_pow 2
          η).const_mul (4 * c)).sub ((hasDerivAt_pow 3 η).const_mul (8 / 3 : ℝ))).congr_deriv
          (by simp; ring)) (hc.intervalIntegrable _ _)]; simp⟩
  have hmul_pair : ∀ c : ℝ, (fun η : ℝ ↦ (c - η) • (WithLp.toLp 2 fun | 0 => 8 * η | 1 => 0 :
      EuclideanSpace ℝ (Fin 2))) = fun η ↦ (WithLp.toLp 2 fun
        | 0 => 8 * c * η - 8 * η ^ 2 | 1 => 0 : EuclideanSpace ℝ (Fin 2)) :=
    fun c ↦ by ext1 η; ext i; fin_cases i <;> simp; ring
  have hY1 : ∀ χ : ℝ, pertY1 F x_in τ L 1 χ = (WithLp.toLp 2 fun
      | 0 => (4 / 3 : ℝ) * (χ ^ 3 - χ) | 1 => 0 : EuclideanSpace ℝ (Fin 2)) := fun χ ↦ by
    rw [pertY1_apply, pinnedGreenOp_apply, hY1S, hmul_pair χ, hmul_pair 1,
      intervalIntegral_lp2_pair (hquad_int χ χ).1 continuous_const, intervalIntegral_lp2_pair
        (hquad_int 1 1).1 continuous_const, (hquad_int χ χ).2, (hquad_int 1 1).2,
      intervalIntegral.integral_zero]; ext i; fin_cases i <;> simp; ring
  have hT1 : pertT1 F x_in τ L 1 1 = 0 := by
    rw [pertT1_apply, pinnedGreenOpDerivZero_apply, hY1S, hmul_pair 1, intervalIntegral_lp2_pair
      (hquad_int 1 1).1 continuous_const, intervalIntegral.integral_zero, inner_neg_right,
      lp2_inner_eq']; simp [hτ_e2, e2]
  have hQ_eq : pertQ F x_in τ L 1 1 = (-2 / 3 : ℝ) • τ := by
    rw [pertQ_apply, hT1, mul_zero, zero_div, zero_smul, add_zero, hL2]; rw [hL2] at hY1
    have hfn : (fun s : ℝ ↦ fderiv ℝ F (x_in + s • τ) (pertY1 F x_in τ 2 1 (s / 2))) =
        fun s ↦ (WithLp.toLp 2 fun | 0 => 0 | 1 => s ^ 3 / 6 - 2 * s / 3 :
          EuclideanSpace ℝ (Fin 2)) := by
      ext1 s; rw [hDF, hY1 (s / 2)]; ext i; fin_cases i <;> simp; ring
    have hi : Continuous (fun s : ℝ ↦ s ^ 3 / 6 - 2 * s / 3) := by continuity
    have hval : ∫ s in (0 : ℝ)..2, (s ^ 3 / 6 - 2 * s / 3) = (-2 / 3 : ℝ) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (((hasDerivAt_pow 4 s).div_const
          24).sub ((hasDerivAt_pow 2 s).div_const 3)).congr_deriv (by simp; ring))
        (hi.intervalIntegrable _ _)]; simp; norm_num
    rw [hfn, intervalIntegral_lp2_pair continuous_const hi, intervalIntegral.integral_zero,
      hval, hτ_e2]; ext i; fin_cases i <;> simp [e2]
  exact ⟨hF_eq, hJinf_eq, hJinf_τ, hQ_eq, by
    rw [hQ_eq, hJinf_τ, zero_smul, smul_zero, add_zero]
    exact smul_ne_zero (by norm_num) (by rw [hτ_e2]; exact e1_e2_facts.2.1)⟩

/-- For $U(x, y) = -x y - x$ at $\theta = 0, \rho = 0$, no family
$\mathbf{J}_v = \mathbf{J}_\infty + v^{-2} \mathbf{Q}[\mathbf{F}] + O(v^{-4})$ satisfies
Eq. (6.1) eventually (`Tomography.tex:936`). -/
theorem quadraticPotential_no_asymptotic_hypotheticalJInf
    {J_v : ℝ → EuclideanSpace ℝ (Fin 2)} {C : ℝ} :
    let U : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ -(p.ofLp 0 * p.ofLp 1) - p.ofLp 0
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦ -gradient U p
    let x_in := chordEntry 0 0; let τ := unitTangent 0; let n := unitNormal 0
    let L := chordLength 0; let J_inf := infVectorRayIntegral F x_in τ L
    let Q := pertQ F x_in τ L 1 1
    (∀ᶠ v : ℝ in atTop, ‖J_v v - (J_inf + (1 / v ^ 2) • Q)‖ ≤ C / v ^ 4) →
      ¬ (∀ᶠ v : ℝ in atTop, hypotheticalJInf v n τ (J_v v) = J_inf) := fun hbound hexact ↦
  quadraticPotential_pert_incompatibility.2.2.2.2
    (hypotheticalJInf_pert_compat_eq_zero (norm_unitNormal 0) (norm_unitTangent 0)
      (inner_unitNormal_unitTangent 0) hbound hexact)

end GeneralPotentialFailure

end Papers.arxiv_2608_13105

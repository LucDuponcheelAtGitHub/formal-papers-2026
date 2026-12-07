module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Luo, Pedro Henrique Silva Coutinho,
   Victor Hugo Pereira Rodrigues, Tiago Roux Oliveira, Miroslav Krstic, "Towards Co-Designed
   Event-Triggered Extremum Seeking", arXiv:2608.10246v1, https://arxiv.org/abs/2608.10246v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2608_10246.ProblemFormulation

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Minimum Inter-Event Time and Zeno-Freeness Analysis

Formalizes Proposition 1 (`\label{propzeno}`, `\label{eq:miet}`–`\label{eq:phi_av_upper}`) of
Section III-B of Luo, Coutinho, Rodrigues, Oliveira, and Krstic,
*"Towards Co-Designed Event-Triggered Extremum Seeking"* (`arXiv:2608.10246`):

1. **Triggering norm-ratio gain & quotient** (`\label{eq:beta}`, `\label{eq:phi_av_upper}`):
   `triggerRatioGain`, `triggerRatioGain_pos`, `triggerQuotient`, and
   `one_le_triggerQuotient_of_triggerFunction_nonpos` showing `φ(Ĝ, e) ≥ 1` whenever
   `Γ(Ĝ, e) ≤ 0`.
2. **Minimum inter-event time formula & Riccati threshold** (`\label{eq:miet}`):
   `minInterEventTime`, `minInterEventTime_pos`, `minInterEventTime_le_riccatiThresholdTau`,
   and `triggerQuotient_av_lt_of_lt_riccatiThresholdTau`.
3. **Average-system Zeno-freeness (`zeno_free_average_min_inter_event_time`)**:
   unconditional positive minimum inter-event time lower bound
   `minInterEventTime b β 0 ≤ t_{k+1} - t_k` along average closed-loop trajectories
   (`IsAverageClosedLoopTrajectory`).
4. **Formal refutation of Proposition 1 (`Eq. (56)`)**:
   even on shifted intervals `[t_k, t_{k+1})` with `Ĝ(t_k) ≠ 0`, periodic zeros of `Ĝ` at
   multiples of `commonPerturbationPeriod ω' ω` force
   `t_{k+1} - t_k ≤ commonPerturbationPeriod ω' ω = O(1/ω)`
   (`actual_interEventTime_le_commonPerturbationPeriod`,
   `exactGradient_interEventTime_le_commonPerturbationPeriod`), shrinking strictly below
   `τ*` for sufficiently large `ω` (`refute_propzeno_actual_miet`) and breaking
   `|φ(s) - φ_av(s)| ≤ cφ / ω` (`refute_triggerQuotient_averaging_proximity`).

## Main declarations

- `triggerRatioGain`, `triggerRatioGain_pos`, `triggerQuotient`
- `one_le_triggerQuotient_of_triggerFunction_nonpos`
- `minInterEventTime`, `minInterEventTime_pos`, `minInterEventTime_le_riccatiThresholdTau`
- `triggerQuotient_av_lt_of_lt_riccatiThresholdTau`
- `zeno_free_average_min_inter_event_time`
- `actual_interEventTime_le_commonPerturbationPeriod`,
  `exactGradient_interEventTime_le_commonPerturbationPeriod`,
  `refute_propzeno_actual_miet`, `refute_triggerQuotient_averaging_proximity`

## Source correspondence

Corresponds to `L_CSS2026.tex`, Section III-B, Proposition 1
(`\label{propzeno}`, `\label{eq:miet}`–`\label{eq:phi_av_upper}`, `lines 606–696`).

## Formalization notes

See `README.md#formalization-notes`: Proposition 1 is irreparably
false for the actual event-triggered system (`t_1 = 0` under the co-design LMI, and
`t_{k+1} - t_k ≤ O(1/ω)` even from nonzero `Ĝ(t_k)`), and `L_CSS2026.tex:615,657,674,681`
contain additional factor-of-`β` and `1/ω` discrepancies.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2608_10246

noncomputable section

section ZenoAnalysis

variable {n : ℕ}

/-- Triggering norm-ratio gain `β = √(λ_max(Q_e) / λ_min(Q_G))` (`\label{eq:beta}`). -/
def triggerRatioGain [NeZero n] {QG Qe : Matrix (Fin n) (Fin n) ℝ}
    (hQG : QG.PosDef) (hQe : Qe.PosDef) : ℝ :=
  Real.sqrt (hQe.isHermitian.maxEigenvalue / hQG.isHermitian.minEigenvalue)

/-- Positivity of `triggerRatioGain` on nonempty state dimensions. -/
theorem triggerRatioGain_pos [NeZero n] {QG Qe : Matrix (Fin n) (Fin n) ℝ}
    (hQG : QG.PosDef) (hQe : Qe.PosDef) :
    0 < triggerRatioGain hQG hQe := by
  have hmin : 0 < hQG.isHermitian.minEigenvalue :=
    (hQG.isHermitian.posDef_iff_minEigenvalue_pos).mp hQG
  have hmax : 0 < hQe.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le ((hQe.isHermitian.posDef_iff_minEigenvalue_pos).mp hQe)
      hQe.isHermitian.minEigenvalue_le_maxEigenvalue
  exact Real.sqrt_pos.mpr (div_pos hmax hmin)

/-- Normalized triggering quotient `φ(Ĝ, e) = β * (‖e‖ / ‖Ĝ‖)` (`\label{eq:phi_av_upper}`). -/
def triggerQuotient (β : ℝ) (GHat e : EuclideanSpace ℝ (Fin n)) : ℝ :=
  β * (‖e‖ / ‖GHat‖)

/-- Whenever the trigger condition `Γ(Ĝ, e) ≤ 0` is reached at `Ĝ ≠ 0`, `triggerQuotient ≥ 1`
(`line 630`–`645`). -/
theorem one_le_triggerQuotient_of_triggerFunction_nonpos [NeZero n]
    {QG Qe : Matrix (Fin n) (Fin n) ℝ} (hQG : QG.PosDef) (hQe : Qe.PosDef)
    {GHat e : EuclideanSpace ℝ (Fin n)} (hGHat : GHat ≠ 0)
    (htrig : triggerFunction QG Qe GHat e ≤ 0) :
    1 ≤ triggerQuotient (triggerRatioGain hQG hQe) GHat e := by
  have hmin : 0 < hQG.isHermitian.minEigenvalue :=
    (hQG.isHermitian.posDef_iff_minEigenvalue_pos).mp hQG
  have hmax : 0 < hQe.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le ((hQe.isHermitian.posDef_iff_minEigenvalue_pos).mp hQe)
      hQe.isHermitian.minEigenvalue_le_maxEigenvalue
  have hG_pos : 0 < ‖GHat‖ := norm_pos_iff.mpr hGHat
  have hrayG : hQG.isHermitian.minEigenvalue * ‖GHat‖ ^ 2 ≤ ⟪GHat, QG.toEuclideanLin GHat⟫_ℝ := by
    rw [hQG.isHermitian.minEigenvalue_eq_eigenvalues₀_last]
    exact hQG.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin GHat
  have hrayE : ⟪e, Qe.toEuclideanLin e⟫_ℝ ≤ hQe.isHermitian.maxEigenvalue * ‖e‖ ^ 2 := by
    rw [hQe.isHermitian.maxEigenvalue_def]
    exact hQe.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e
  rw [triggerFunction_def] at htrig
  have hsq : (1 : ℝ) ^ 2 ≤ (triggerQuotient (triggerRatioGain hQG hQe) GHat e) ^ 2 := by
    rw [one_pow, triggerQuotient, triggerRatioGain, mul_pow,
      Real.sq_sqrt (div_nonneg hmax.le hmin.le), div_pow, div_mul_div_comm,
      one_le_div (mul_pos hmin (sq_pos_of_pos hG_pos))]
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (triggerRatioGain_pos hQG hQe).le (div_nonneg (norm_nonneg _) hG_pos.le)) hsq

/-- Explicit positive minimum inter-event time lower bound (`\label{eq:miet}`):
`τ* = (1 - δ) / (b * β * (1 + β⁻¹ - δ * β⁻¹)) = ((1 - δ) / β) / (b * (1 + (1 - δ) / β))`
for `0 ≤ δ < 1`, `0 < b`, `0 < β`. -/
def minInterEventTime (b β δ : ℝ) : ℝ :=
  (1 - δ) / (b * β * (1 + β⁻¹ - δ * β⁻¹))

/-- Positivity of `minInterEventTime b β δ` whenever `0 < b`, `0 < β`, and `0 ≤ δ < 1`. -/
theorem minInterEventTime_pos {b β δ : ℝ} (hb : 0 < b) (hβ : 0 < β) (hδ1 : δ < 1) :
    0 < minInterEventTime b β δ := by
  have hnum : 0 < 1 - δ := sub_pos.mpr hδ1
  have hζ : 0 < (1 - δ) * β⁻¹ := mul_pos hnum (inv_pos.mpr hβ)
  have hden : 0 < b * β * (1 + β⁻¹ - δ * β⁻¹) := by
    have h1 : 1 + β⁻¹ - δ * β⁻¹ = 1 + (1 - δ) * β⁻¹ := by ring
    rw [h1]; positivity
  exact div_pos hnum hden

/-- Rational lower bound `minInterEventTime (a + b) β δ ≤ ODE.riccatiThresholdTau a b ((1 - δ) / β)`
for every `a > 0` (`\label{eq:miet}`, converging to `minInterEventTime b β δ` as `a → 0⁺`). -/
theorem minInterEventTime_le_riccatiThresholdTau {a b β δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (hδ1 : δ < 1) :
    minInterEventTime (a + b) β δ ≤ ODE.riccatiThresholdTau a b ((1 - δ) / β) := by
  let ζ := (1 - δ) / β
  have hζ : 0 < ζ := div_pos (sub_pos.mpr hδ1) hβ
  let x := (a * ζ) / (a + b * (1 + ζ))
  have hx : 0 < x := by dsimp [x]; positivity
  have hlog : x / (1 + x) ≤ Real.log (1 + x) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h1 : 1 - x / (1 + x) ≤ Real.exp (-(x / (1 + x))) := by
      linarith [Real.add_one_le_exp (-(x / (1 + x)))]
    have h2 : 1 - x / (1 + x) = (1 + x)⁻¹ := by field_simp [(by positivity : 1 + x ≠ 0)]; ring
    rw [h2, Real.exp_neg] at h1
    exact (inv_le_inv₀ (by positivity) (Real.exp_pos _)).mp h1
  have htau_ge : ζ / ((a + b) * (1 + ζ)) ≤ ODE.riccatiThresholdTau a b ζ := by
    rw [ODE.riccatiThresholdTau_def]
    have hx_simp : x / (1 + x) = (a * ζ) / ((a + b) * (1 + ζ)) := by
      dsimp [x]; field_simp [(by positivity : a + b * (1 + ζ) ≠ 0)]; ring
    calc ζ / ((a + b) * (1 + ζ))
        = a⁻¹ * ((a * ζ) / ((a + b) * (1 + ζ))) := by field_simp [ha.ne']
      _ = a⁻¹ * (x / (1 + x)) := by rw [hx_simp]
      _ ≤ a⁻¹ * Real.log (1 + x) := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr ha.le)
  have h1 : 1 + β⁻¹ - δ * β⁻¹ = (1 + β - δ) / β := by
    rw [div_eq_mul_inv, sub_mul, add_mul, one_mul, mul_inv_cancel₀ hβ.ne']
    ring
  have h2 : 1 + (1 - δ) / β = (1 + β - δ) / β := by
    rw [div_eq_mul_inv, sub_mul, one_mul, ← add_sub_assoc, ← h1]
  have hrewrite : minInterEventTime (a + b) β δ = ζ / ((a + b) * (1 + ζ)) := by
    dsimp [minInterEventTime, ζ]
    rw [h1, h2,
      show (a + b) * β * ((1 + β - δ) / β) = (a + b) * (1 + β - δ) by field_simp [hβ.ne'],
      show (a + b) * ((1 + β - δ) / β) = ((a + b) * (1 + β - δ)) / β by ring,
      div_div_div_cancel_right₀ hβ.ne']
  rwa [hrewrite]

/-- Riccati comparison bound on `[t_k, t_k + Δ]` for the average closed-loop trajectory
(`\label{eq:phi_av_upper}`, lines 653–676): whenever `0 ≤ Δ < ODE.riccatiThresholdTau a b ζ`
and `Ĝ_av(t_k) ≠ 0`, `‖Ĝ_av(s)‖ > 0` and `‖e_av(s)‖ < ζ * ‖Ĝ_av(s)‖` on `[t_k, t_k + Δ]`. -/
theorem triggerQuotient_av_lt_of_lt_riccatiThresholdTau
    {HStar K QG Qe : Matrix (Fin n) (Fin n) ℝ}
    {t : ℕ → ℝ} {GHatAv θTildeAv eAv : ℝ → EuclideanSpace ℝ (Fin n)}
    (hTraj : IsAverageClosedLoopTrajectory HStar K QG Qe t GHatAv θTildeAv eAv)
    {k : ℕ} (hk0 : GHatAv (t k) ≠ 0)
    {a b ζ Δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hHb : ‖HStar * K‖ ≤ b)
    (hζ : 0 < ζ) (hΔ0 : 0 ≤ Δ) (hΔ_end : t k + Δ < t (k + 1))
    (hΔ : Δ < ODE.riccatiThresholdTau a b ζ)
    {s : ℝ} (hs : s ∈ Icc (t k) (t k + Δ)) :
    0 < ‖GHatAv s‖ ∧ ‖eAv s‖ < ζ * ‖GHatAv s‖ := by
  have hsub : Icc (t k) (t k + Δ) ⊆ Ico (t k) (t (k + 1)) :=
    fun u hu ↦ ⟨hu.1, hu.2.trans_lt hΔ_end⟩
  have hsub0 : Icc (t k) (t k + Δ) ⊆ Ici (0 : ℝ) :=
    fun u hu ↦ (hTraj.1.nonneg k).trans hu.1
  have hp_cont : ContinuousOn GHatAv (Icc (t k) (t k + Δ)) := hTraj.2.1.mono hsub0
  have he_eq : ∀ u ∈ Icc (t k) (t k + Δ), eAv u = GHatAv (t k) - GHatAv u :=
    fun u hu ↦ hTraj.2.2.2.1 k u (hsub hu)
  have he_cont : ContinuousOn eAv (Icc (t k) (t k + Δ)) :=
    (continuousOn_const.sub hp_cont).congr (fun u hu ↦ he_eq u hu)
  let p' : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦
    (HStar * K).toEuclideanLin (GHatAv u) + (HStar * K).toEuclideanLin (eAv u)
  have hp_deriv : ∀ u ∈ Ico (t k) (t k + Δ), HasDerivWithinAt GHatAv (p' u) (Ici u) u :=
    fun u hu ↦ hTraj.2.2.1 k u (hsub (Ico_subset_Icc_self hu))
  have he_deriv : ∀ u ∈ Ico (t k) (t k + Δ), HasDerivWithinAt eAv (-p' u) (Ici u) u := by
    intro u hu
    have hd : HasDerivWithinAt (fun r ↦ GHatAv (t k) - GHatAv r) (-p' u) (Ici u) u :=
      (hp_deriv u hu).const_sub (GHatAv (t k))
    have h_eq : ∀ᶠ r in 𝓝[Ici u] u, eAv r = GHatAv (t k) - GHatAv r := by
      have hlt : u < t (k + 1) := hu.2.trans hΔ_end
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with r hr1 hr2
      exact hTraj.2.2.2.1 k r ⟨hu.1.trans hr2, hr1⟩
    exact hd.congr_of_eventuallyEq h_eq (he_eq u (Ico_subset_Icc_self hu))
  have he0 : eAv (t k) = 0 := by rw [he_eq (t k) ⟨le_rfl, by linarith⟩, sub_self]
  have he_le : ∀ u ∈ Ico (t k) (t k + Δ),
      NormedSpace.normTangentPos (eAv u) (-p' u) ≤ ‖p' u‖ := fun u _ ↦
    (NormedSpace.normTangentPos_le_norm (eAv u) (-p' u)).trans_eq (norm_neg _)
  have hp_le : ∀ u ∈ Ico (t k) (t k + Δ),
      ‖p' u‖ ≤ a * ‖GHatAv u‖ + b * (‖GHatAv u‖ + ‖eAv u‖) := by
    intro u _
    have h1 : ‖p' u‖ ≤ b * (‖GHatAv u‖ + ‖eAv u‖) := by
      calc ‖(HStar * K).toEuclideanLin (GHatAv u) + (HStar * K).toEuclideanLin (eAv u)‖
          ≤ ‖(HStar * K).toEuclideanLin (GHatAv u)‖ + ‖(HStar * K).toEuclideanLin (eAv u)‖ :=
            norm_add_le _ _
        _ ≤ ‖HStar * K‖ * ‖GHatAv u‖ + ‖HStar * K‖ * ‖eAv u‖ :=
            add_le_add ((HStar * K).l2_opNorm_mulVec _) ((HStar * K).l2_opNorm_mulVec _)
        _ ≤ b * ‖GHatAv u‖ + b * ‖eAv u‖ := by gcongr
        _ = b * (‖GHatAv u‖ + ‖eAv u‖) := by ring
    linarith [mul_nonneg ha.le (norm_nonneg (GHatAv u))]
  exact ODE.norm_lt_mul_of_lt_riccatiThresholdTau ha hb.le hζ hΔ0 hΔ hp_cont he_cont
    hp_deriv he_deriv he0 hk0 he_le hp_le hs

/-- Helper: for any `a > 0` and `b > 0` with `‖H* K‖ ≤ b`, if an average closed-loop trajectory
has `Ĝ_av(t_k) ≠ 0` and triggers at `t_{k+1}` (`Γ ≤ 0`), then the Riccati threshold
`ODE.riccatiThresholdTau a b (1 / β)` lower-bounds `t_{k+1} - t_k`. -/
theorem riccatiThresholdTau_le_average_interEventTime [NeZero n]
    {HStar K QG Qe : Matrix (Fin n) (Fin n) ℝ}
    (hQG : QG.PosDef) (hQe : Qe.PosDef)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hHb : ‖HStar * K‖ ≤ b)
    {tAv : ℕ → ℝ} {GHatAv θTildeAv eAv : ℝ → EuclideanSpace ℝ (Fin n)}
    (hAvTraj : IsAverageClosedLoopTrajectory HStar K QG Qe tAv GHatAv θTildeAv eAv)
    {k : ℕ} (hk0 : GHatAv (tAv k) ≠ 0)
    (hTrigNext : triggerFunction QG Qe (GHatAv (tAv (k + 1)))
      (GHatAv (tAv k) - GHatAv (tAv (k + 1))) ≤ 0) :
    ODE.riccatiThresholdTau a b (1 / triggerRatioGain hQG hQe) ≤ tAv (k + 1) - tAv k := by
  let β := triggerRatioGain hQG hQe
  have hβ : 0 < β := triggerRatioGain_pos hQG hQe
  by_contra hlt
  push Not at hlt
  let Δ := tAv (k + 1) - tAv k
  have hΔ0 : 0 ≤ Δ := (sub_pos.mpr (hAvTraj.1.lt_succ k)).le
  have hsub0 : Icc (tAv k) (tAv k + Δ) ⊆ Ici (0 : ℝ) :=
    fun u hu ↦ (hAvTraj.1.nonneg k).trans hu.1
  have hp_cont : ContinuousOn GHatAv (Icc (tAv k) (tAv k + Δ)) := hAvTraj.2.1.mono hsub0
  set eCont : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦ GHatAv (tAv k) - GHatAv u
  have he_cont : ContinuousOn eCont (Icc (tAv k) (tAv k + Δ)) :=
    continuousOn_const.sub hp_cont
  let p' : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦
    (HStar * K).toEuclideanLin (GHatAv u) + (HStar * K).toEuclideanLin (eCont u)
  have he_eq_ico : ∀ u ∈ Ico (tAv k) (tAv (k + 1)), eAv u = eCont u :=
    fun u hu ↦ hAvTraj.2.2.2.1 k u hu
  have hp_deriv : ∀ u ∈ Ico (tAv k) (tAv (k + 1)) ∩ Ico (tAv k) (tAv k + Δ),
      HasDerivWithinAt GHatAv (p' u) (Ici u) u := by
    intro u ⟨hu', _⟩
    have hd := hAvTraj.2.2.1 k u hu'
    rwa [he_eq_ico u hu'] at hd
  have hp_deriv' : ∀ u ∈ Ico (tAv k) (tAv k + Δ), HasDerivWithinAt GHatAv (p' u) (Ici u) u := by
    intro u hu
    have hu' : u ∈ Ico (tAv k) (tAv (k + 1)) := ⟨hu.1, by linarith [hu.2]⟩
    exact hp_deriv u ⟨hu', hu⟩
  have he_deriv : ∀ u ∈ Ico (tAv k) (tAv k + Δ), HasDerivWithinAt eCont (-p' u) (Ici u) u :=
    fun u hu ↦ (hp_deriv' u hu).const_sub (GHatAv (tAv k))
  have he0 : eCont (tAv k) = 0 := sub_self _
  have he_le : ∀ u ∈ Ico (tAv k) (tAv k + Δ),
      NormedSpace.normTangentPos (eCont u) (-p' u) ≤ ‖p' u‖ := fun u _ ↦
    (NormedSpace.normTangentPos_le_norm (eCont u) (-p' u)).trans_eq (norm_neg _)
  have hp_le : ∀ u ∈ Ico (tAv k) (tAv k + Δ),
      ‖p' u‖ ≤ a * ‖GHatAv u‖ + b * (‖GHatAv u‖ + ‖eCont u‖) := by
    intro u _
    have hG_bd : ‖(HStar * K).toEuclideanLin (GHatAv u)‖ ≤ b * ‖GHatAv u‖ :=
      ((HStar * K).l2_opNorm_mulVec (GHatAv u)).trans
        (mul_le_mul_of_nonneg_right hHb (norm_nonneg (GHatAv u)))
    have he_bd : ‖(HStar * K).toEuclideanLin (eCont u)‖ ≤ b * ‖eCont u‖ :=
      ((HStar * K).l2_opNorm_mulVec (eCont u)).trans
        (mul_le_mul_of_nonneg_right hHb (norm_nonneg (eCont u)))
    have h1 : ‖p' u‖ ≤ b * (‖GHatAv u‖ + ‖eCont u‖) := by
      have htri := norm_add_le
        ((HStar * K).toEuclideanLin (GHatAv u)) ((HStar * K).toEuclideanLin (eCont u))
      change ‖(HStar * K).toEuclideanLin (GHatAv u) +
        (HStar * K).toEuclideanLin (eCont u)‖ ≤ b * (‖GHatAv u‖ + ‖eCont u‖)
      linarith
    linarith [mul_nonneg ha.le (norm_nonneg (GHatAv u))]
  have hric := ODE.norm_lt_mul_of_lt_riccatiThresholdTau ha hb.le (div_pos one_pos hβ)
    hΔ0 hlt hp_cont he_cont hp_deriv' he_deriv he0 hk0 he_le hp_le
    ⟨by linarith, le_rfl⟩
  have hadd : tAv k + Δ = tAv (k + 1) := by dsimp [Δ]; ring
  rw [hadd] at hric
  have hk1_ne : GHatAv (tAv (k + 1)) ≠ 0 := norm_pos_iff.mp hric.1
  have hge := one_le_triggerQuotient_of_triggerFunction_nonpos hQG hQe hk1_ne hTrigNext
  have hlt_q : triggerQuotient β (GHatAv (tAv (k + 1)))
      (GHatAv (tAv k) - GHatAv (tAv (k + 1))) < 1 := by
    rw [triggerQuotient, ← mul_div_assoc, div_lt_one hric.1]
    have hm := mul_lt_mul_of_pos_left hric.2 hβ
    have hcancel : β * (1 / β * ‖GHatAv (tAv (k + 1))‖) = ‖GHatAv (tAv (k + 1))‖ := by
      field_simp [hβ.ne']
    dsimp [eCont] at hm
    linarith
  linarith

/-- **Unconditional Zeno-freeness of the average event-triggered system**:
for any average closed-loop trajectory (`IsAverageClosedLoopTrajectory`) with `QG.PosDef`
and `Qe.PosDef`, if `Ĝ_av(t_k) ≠ 0` and the average ETM triggers at `t_{k+1}`
(`Γ(Ĝ_av(t_{k+1}), Ĝ_av(t_k) - Ĝ_av(t_{k+1})) ≤ 0`), then for any `b > 0` with
`‖H* K‖ ≤ b`,
`0 < minInterEventTime b β 0 ≤ t_{k+1} - t_k`. -/
theorem zeno_free_average_min_inter_event_time [NeZero n]
    {HStar K QG Qe : Matrix (Fin n) (Fin n) ℝ}
    (hQG : QG.PosDef) (hQe : Qe.PosDef)
    {b : ℝ} (hb : 0 < b) (hHb : ‖HStar * K‖ ≤ b)
    {tAv : ℕ → ℝ} {GHatAv θTildeAv eAv : ℝ → EuclideanSpace ℝ (Fin n)}
    (hAvTraj : IsAverageClosedLoopTrajectory HStar K QG Qe tAv GHatAv θTildeAv eAv)
    {k : ℕ} (hk0 : GHatAv (tAv k) ≠ 0)
    (hTrigNext : triggerFunction QG Qe (GHatAv (tAv (k + 1)))
      (GHatAv (tAv k) - GHatAv (tAv (k + 1))) ≤ 0) :
    0 < minInterEventTime b (triggerRatioGain hQG hQe) 0 ∧
      minInterEventTime b (triggerRatioGain hQG hQe) 0 ≤ tAv (k + 1) - tAv k := by
  let β := triggerRatioGain hQG hQe
  have hβ : 0 < β := triggerRatioGain_pos hQG hQe
  refine ⟨minInterEventTime_pos hb hβ zero_lt_one, ?_⟩
  have h_all : ∀ a : ℝ, 0 < a → minInterEventTime (a + b) β 0 ≤ tAv (k + 1) - tAv k := by
    intro a ha
    have h1 := minInterEventTime_le_riccatiThresholdTau ha hb hβ zero_lt_one
    rw [sub_zero] at h1
    exact h1.trans (riccatiThresholdTau_le_average_interEventTime hQG hQe ha hb hHb
      hAvTraj hk0 hTrigNext)
  have hden_ne : b * β * (1 + β⁻¹ - 0 * β⁻¹) ≠ 0 := by
    have : 1 + β⁻¹ - 0 * β⁻¹ = 1 + β⁻¹ := by ring
    rw [this]
    positivity
  have hcont : ContinuousAt (fun a : ℝ ↦ minInterEventTime (a + b) β 0) 0 := by
    unfold minInterEventTime
    refine ContinuousAt.div continuousAt_const ?_ (by simpa using hden_ne)
    exact ((continuousAt_id.add continuousAt_const).mul continuousAt_const).mul continuousAt_const
  have htend : Tendsto (fun a : ℝ ↦ minInterEventTime (a + b) β 0) (𝓝[>] 0)
      (𝓝 (minInterEventTime b β 0)) := by
    simpa [zero_add] using hcont.continuousWithinAt.tendsto
  exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun a ha ↦ h_all a ha)

/-- **Formal refutation of Proposition 1 on shifted intervals (linearized gradient model)**:
even on any isolated inter-event interval `[t_k, t_{k+1})` starting at a nonzero sample
`Ĝ(t_k) ≠ 0` (without assuming `t_0 = 0` or the co-design LMI), positive definiteness of `Q_e`
and the linearized harmonic representation `\label{eq:hatG_20240302_3}` force
`t_{k+1} - t_k ≤ commonPerturbationPeriod ω' ω` because `Ĝ(m T) = 0` at the next integer
multiple `m T ∈ (t_k, t_k + T]`. -/
theorem actual_interEventTime_le_commonPerturbationPeriod
    {QStar : ℝ} {HStar QG Qe : Matrix (Fin n) (Fin n) ℝ} (hQe : Qe.PosDef)
    {a : EuclideanSpace ℝ (Fin n)} {ω' : Fin n → ℚ} {ω : ℝ} (hω : 0 < ω)
    {tAct : ℕ → ℝ} {k : ℕ}
    {GHat θTilde eAct : ℝ → EuclideanSpace ℝ (Fin n)}
    (hGHat_eq : ∀ s ∈ Ico (tAct k) (tAct (k + 1)),
      GHat s = WithLp.toLp 2 ((HStar + deltaScriptH HStar a ω' ω s) *ᵥ (θTilde s).ofLp) +
        deltaOsc QStar HStar a ω' ω s)
    (he_eq : ∀ s ∈ Ico (tAct k) (tAct (k + 1)), eAct s = GHat (tAct k) - GHat s)
    (hTrig : ∀ s ∈ Ico (tAct k) (tAct (k + 1)), 0 ≤ triggerFunction QG Qe (GHat s) (eAct s))
    (hk0 : GHat (tAct k) ≠ 0) :
    tAct (k + 1) - tAct k ≤ commonPerturbationPeriod ω' ω := by
  let T := commonPerturbationPeriod ω' ω
  have hT : 0 < T := commonPerturbationPeriod_pos ω' hω
  let m : ℤ := Int.floor (tAct k / T) + 1
  let tStar : ℝ := (m : ℝ) * T
  have hm_gt : tAct k / T < (m : ℝ) := by
    dsimp [m]; push_cast; exact Int.lt_floor_add_one _
  have hm_le : (m : ℝ) ≤ tAct k / T + 1 := by
    dsimp [m]; push_cast; linarith [Int.floor_le (tAct k / T)]
  have htStar_gt : tAct k < tStar := by
    have := mul_lt_mul_of_pos_right hm_gt hT
    rwa [div_mul_cancel₀ _ hT.ne'] at this
  have htStar_le : tStar ≤ tAct k + T := by
    have := mul_le_mul_of_nonneg_right hm_le hT.le
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hT.ne'] at this
  by_contra hgt
  push Not at hgt
  have htStar_mem : tStar ∈ Ico (tAct k) (tAct (k + 1)) := ⟨htStar_gt.le, by linarith⟩
  have hGHat_star : GHat tStar = 0 := by
    rw [hGHat_eq tStar htStar_mem]
    dsimp [tStar, T]
    rw [deltaScriptH_mul_commonPerturbationPeriod HStar a ω' hω.ne' m,
      deltaOsc_mul_commonPerturbationPeriod QStar HStar a ω' hω.ne' m]
    ext i; simp
  have he_star : eAct tStar = GHat (tAct k) := by
    rw [he_eq tStar htStar_mem, hGHat_star, sub_zero]
  have hnonneg := hTrig tStar htStar_mem
  rw [hGHat_star, he_star, triggerFunction_def, map_zero, inner_zero_right, zero_sub,
    neg_nonneg] at hnonneg
  have hdot : 0 < ⟪GHat (tAct k), Qe.toEuclideanLin (GHat (tAct k))⟫_ℝ := by
    have hpos := hQe.dotProduct_mulVec_pos (fun h0 ↦ hk0 (by
      ext i; exact congr_fun h0 i))
    simpa [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
      Matrix.toLpLin_apply, dotProduct, mul_comm] using hpos
  linarith

/-- **Formal refutation of Proposition 1 on shifted intervals (exact nonlinear gradient model)**:
the exact same `O(1/ω)` inter-event ceiling `t_{k+1} - t_k ≤ commonPerturbationPeriod ω' ω`
holds when `Ĝ(t) = M(t) y(t)` is computed without neglecting the quadratic `θ̃ᵀ H* θ̃` term
(`\label{eq:grad_est}`). -/
theorem exactGradient_interEventTime_le_commonPerturbationPeriod
    {QStar : ℝ} {θStar : EuclideanSpace ℝ (Fin n)} {HStar QG Qe : Matrix (Fin n) (Fin n) ℝ}
    (hQe : Qe.PosDef) {a : EuclideanSpace ℝ (Fin n)} {ω' : Fin n → ℚ} {ω : ℝ} (hω : 0 < ω)
    {tAct : ℕ → ℝ} {k : ℕ}
    {GHat θHat eAct : ℝ → EuclideanSpace ℝ (Fin n)}
    (hGHat_eq : ∀ s ∈ Ico (tAct k) (tAct (k + 1)),
      GHat s = gradientEstimate QStar θStar (θHat s) a HStar ω' ω s)
    (he_eq : ∀ s ∈ Ico (tAct k) (tAct (k + 1)), eAct s = GHat (tAct k) - GHat s)
    (hTrig : ∀ s ∈ Ico (tAct k) (tAct (k + 1)), 0 ≤ triggerFunction QG Qe (GHat s) (eAct s))
    (hk0 : GHat (tAct k) ≠ 0) :
    tAct (k + 1) - tAct k ≤ commonPerturbationPeriod ω' ω := by
  let T := commonPerturbationPeriod ω' ω
  have hT : 0 < T := commonPerturbationPeriod_pos ω' hω
  let m : ℤ := Int.floor (tAct k / T) + 1
  let tStar : ℝ := (m : ℝ) * T
  have hm_gt : tAct k / T < (m : ℝ) := by
    dsimp [m]; push_cast; exact Int.lt_floor_add_one _
  have hm_le : (m : ℝ) ≤ tAct k / T + 1 := by
    dsimp [m]; push_cast; linarith [Int.floor_le (tAct k / T)]
  have htStar_gt : tAct k < tStar := by
    have := mul_lt_mul_of_pos_right hm_gt hT
    rwa [div_mul_cancel₀ _ hT.ne'] at this
  have htStar_le : tStar ≤ tAct k + T := by
    have := mul_le_mul_of_nonneg_right hm_le hT.le
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hT.ne'] at this
  by_contra hgt
  push Not at hgt
  have htStar_mem : tStar ∈ Ico (tAct k) (tAct (k + 1)) := ⟨htStar_gt.le, by linarith⟩
  have hGHat_star : GHat tStar = 0 := by
    rw [hGHat_eq tStar htStar_mem]
    exact gradientEstimate_mul_commonPerturbationPeriod QStar θStar (θHat tStar) a HStar ω'
      hω.ne' m
  have he_star : eAct tStar = GHat (tAct k) := by
    rw [he_eq tStar htStar_mem, hGHat_star, sub_zero]
  have hnonneg := hTrig tStar htStar_mem
  rw [hGHat_star, he_star, triggerFunction_def, map_zero, inner_zero_right, zero_sub,
    neg_nonneg] at hnonneg
  have hdot : 0 < ⟪GHat (tAct k), Qe.toEuclideanLin (GHat (tAct k))⟫_ℝ := by
    have hpos := hQe.dotProduct_mulVec_pos (fun h0 ↦ hk0 (by
      ext i; exact congr_fun h0 i))
    simpa [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
      Matrix.toLpLin_apply, dotProduct, mul_comm] using hpos
  linarith

/-- **Direct refutation of Proposition 1 (`\label{propzeno}`, `\label{eq:miet}`)**:
for every choice of `b > 0`, `β > 0`, `cφ ≥ 0`, and frequency ratios `ω'`, there exists `ω₀ > cφ`
such that for all `ω ≥ ω₀`, `commonPerturbationPeriod ω' ω` falls strictly below both
`minInterEventTime b β (cφ / ω)` and the literal printed `\label{eq:miet}` formula
`(1 - cφ / ω) / (b * β ^ 2 * (1 + β⁻¹ - (cφ / ω) * β⁻¹))`. Consequently, any actual interval
`[t_k, t_{k+1})` starting at `Ĝ(t_k) ≠ 0` violates `τ* ≤ t_{k+1} - t_k`. -/
theorem refute_propzeno_actual_miet
    (ω' : Fin n → ℚ) {b β cφ : ℝ} (hb : 0 < b) (hβ : 0 < β) (hcφ : 0 ≤ cφ) :
    ∃ ω₀ : ℝ, cφ < ω₀ ∧ ∀ ω : ℝ, ω₀ ≤ ω →
      commonPerturbationPeriod ω' ω < minInterEventTime b β (cφ / ω) ∧
      commonPerturbationPeriod ω' ω <
        (1 - cφ / ω) / (b * β ^ 2 * (1 + β⁻¹ - (cφ / ω) * β⁻¹)) ∧
      ∀ {QStar : ℝ} {HStar QG Qe : Matrix (Fin n) (Fin n) ℝ} (_hQe : Qe.PosDef)
        {a : EuclideanSpace ℝ (Fin n)} {tAct : ℕ → ℝ} {k : ℕ}
        {GHat θTilde eAct : ℝ → EuclideanSpace ℝ (Fin n)},
        (∀ s ∈ Ico (tAct k) (tAct (k + 1)),
          GHat s = WithLp.toLp 2 ((HStar + deltaScriptH HStar a ω' ω s) *ᵥ (θTilde s).ofLp) +
            deltaOsc QStar HStar a ω' ω s) →
        (∀ s ∈ Ico (tAct k) (tAct (k + 1)), eAct s = GHat (tAct k) - GHat s) →
        (∀ s ∈ Ico (tAct k) (tAct (k + 1)), 0 ≤ triggerFunction QG Qe (GHat s) (eAct s)) →
        GHat (tAct k) ≠ 0 →
        tAct (k + 1) - tAct k < minInterEventTime b β (cφ / ω) ∧
        tAct (k + 1) - tAct k <
          (1 - cφ / ω) / (b * β ^ 2 * (1 + β⁻¹ - (cφ / ω) * β⁻¹)) := by
  let τ₁ := minInterEventTime b β (1 / 2)
  let τ₂ := (1 - 1 / 2 : ℝ) / (b * β ^ 2 * (1 + β⁻¹ - (1 / 2 : ℝ) * β⁻¹))
  have hτ₁ : 0 < τ₁ := minInterEventTime_pos hb hβ (by norm_num)
  have hτ₂ : 0 < τ₂ := by
    have h1 : (0 : ℝ) < 1 - 1 / 2 := by norm_num
    have h2 : 0 < 1 + β⁻¹ - (1 / 2 : ℝ) * β⁻¹ := by
      rw [show (1 : ℝ) + β⁻¹ - 1 / 2 * β⁻¹ = 1 + (1 / 2) * β⁻¹ by ring]; positivity
    exact div_pos h1 (by positivity)
  let τ₀ := min τ₁ τ₂
  have hτ₀ : 0 < τ₀ := lt_min hτ₁ hτ₂
  let ω₁ := max (2 * max cφ 1) (4 * Real.pi * (commonPeriodMultiplier ω' : ℝ) / τ₀)
  refine ⟨ω₁, ?_, fun ω hω ↦ ?_⟩
  · have hmax : 2 * max cφ 1 ≤ ω₁ := le_max_left _ _
    have hc1 : cφ < 2 * max cφ 1 := by linarith [le_max_left cφ 1, le_max_right cφ 1]
    exact hc1.trans_le hmax
  · have hω_c1 : 2 * max cφ 1 ≤ ω := (le_max_left _ _).trans hω
    have hω_pos : 0 < ω := by linarith [le_max_right cφ 1]
    have hδ_le : cφ / ω ≤ 1 / 2 := by
      rw [div_le_iff₀ hω_pos]
      linarith [le_max_left cφ 1]
    have hδ_nn : 0 ≤ cφ / ω := div_nonneg hcφ hω_pos.le
    have hτ₁_le : τ₁ ≤ minInterEventTime b β (cφ / ω) := by
      let ζ := (1 - cφ / ω) / β
      let ζ₀ := (1 - 1 / 2 : ℝ) / β
      have hζ₀ : 0 < ζ₀ := div_pos (by norm_num) hβ
      have hζ₀_le : ζ₀ ≤ ζ := div_le_div_of_nonneg_right (by linarith) hβ.le
      have hζ_pos : 0 < ζ := hζ₀.trans_le hζ₀_le
      have hrew : ∀ d : ℝ, d < 1 →
          minInterEventTime b β d = ((1 - d) / β) / (b * (1 + (1 - d) / β)) := by
        intro d _
        have h1 : 1 + β⁻¹ - d * β⁻¹ = (1 + β - d) / β := by
          rw [div_eq_mul_inv, sub_mul, add_mul, one_mul, mul_inv_cancel₀ hβ.ne']; ring
        have h2 : 1 + (1 - d) / β = (1 + β - d) / β := by
          rw [div_eq_mul_inv, sub_mul, one_mul, ← add_sub_assoc, ← h1]
        dsimp [minInterEventTime]
        rw [h1, h2,
          show b * β * ((1 + β - d) / β) = b * (1 + β - d) by field_simp [hβ.ne'],
          show b * ((1 + β - d) / β) = (b * (1 + β - d)) / β by ring,
          div_div_div_cancel_right₀ hβ.ne']
      dsimp only [τ₁]
      rw [hrew (1 / 2) (by norm_num), hrew (cφ / ω) (by linarith)]
      change ζ₀ / (b * (1 + ζ₀)) ≤ ζ / (b * (1 + ζ))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hτ₂_le : τ₂ ≤ (1 - cφ / ω) / (b * β ^ 2 * (1 + β⁻¹ - (cφ / ω) * β⁻¹)) := by
      have hsq1 : τ₂ = β⁻¹ * τ₁ := by
        dsimp [τ₂, τ₁, minInterEventTime]
        field_simp [hb.ne', hβ.ne']
      have hsq2 : (1 - cφ / ω) / (b * β ^ 2 * (1 + β⁻¹ - (cφ / ω) * β⁻¹)) =
          β⁻¹ * minInterEventTime b β (cφ / ω) := by
        dsimp [minInterEventTime]
        field_simp [hb.ne', hβ.ne']
      rw [hsq1, hsq2]
      exact mul_le_mul_of_nonneg_left hτ₁_le (inv_nonneg.mpr hβ.le)
    have hT_lt : commonPerturbationPeriod ω' ω < τ₀ := by
      have hω_bd : 4 * Real.pi * (commonPeriodMultiplier ω' : ℝ) / τ₀ ≤ ω :=
        (le_max_right _ _).trans hω
      have hmul : 4 * Real.pi * (commonPeriodMultiplier ω' : ℝ) ≤ ω * τ₀ :=
        (div_le_iff₀ hτ₀).mp hω_bd
      have hhalf : commonPerturbationPeriod ω' ω ≤ τ₀ / 2 := by
        rw [commonPerturbationPeriod_def, div_mul_eq_mul_div, div_le_div_iff₀ hω_pos zero_lt_two]
        linarith
      linarith
    have hlt1 : commonPerturbationPeriod ω' ω < minInterEventTime b β (cφ / ω) :=
      hT_lt.trans_le ((min_le_left _ _).trans hτ₁_le)
    have hlt2 : commonPerturbationPeriod ω' ω <
        (1 - cφ / ω) / (b * β ^ 2 * (1 + β⁻¹ - (cφ / ω) * β⁻¹)) :=
      hT_lt.trans_le ((min_le_right _ _).trans hτ₂_le)
    refine ⟨hlt1, hlt2, ?_⟩
    intro QStar HStar QG Qe hQe a tAct k GHat θTilde eAct hGHat he_eq hTrig hk0
    have hle := actual_interEventTime_le_commonPerturbationPeriod hQe hω_pos
      hGHat he_eq hTrig hk0
    exact ⟨hle.trans_lt hlt1, hle.trans_lt hlt2⟩

/-- **Formal refutation of `|φ(s) - φ_av(s)| ≤ cφ / ω` (`L_CSS2026.tex:681`)**:
for any `cφ ≥ 0` and large `ω`, if an actual trigger interval `[t_k, t_{k+1})` starting at
`t_k = t_k^{av}` with `Ĝ(t_k) ≠ 0`, `Ĝ_av(t_k) ≠ 0` terminates at a trigger (`Γ(Ĝ(t_{k+1}),
Ĝ(t_k) - Ĝ(t_{k+1})) ≤ 0`), while the average trajectory persists past
`t_k + commonPerturbationPeriod ω' ω`, then there exists `s ∈ [t_k, t_{k+1})` where
`cφ / ω < |φ(s) - φ_av(s)|` (in fact `1 / 2 < |φ(s) - φ_av(s)|`). -/
theorem refute_triggerQuotient_averaging_proximity [NeZero n]
    {QStar : ℝ} {HStar K QG Qe : Matrix (Fin n) (Fin n) ℝ}
    (hQG : QG.PosDef) (hQe : Qe.PosDef)
    {aAmp : EuclideanSpace ℝ (Fin n)} {ω' : Fin n → ℚ}
    {b cφ : ℝ} (hb : 0 < b) (hHb : ‖HStar * K‖ ≤ b) (hcφ : 0 ≤ cφ) :
    ∃ ω₀ : ℝ, cφ < ω₀ ∧ ∀ ω : ℝ, ω₀ ≤ ω →
      ∀ {tAct tAv : ℕ → ℝ} {GHat θTilde eAct GHatAv θTildeAv eAv : ℝ → EuclideanSpace ℝ (Fin n)}
        {k : ℕ},
        IsAverageClosedLoopTrajectory HStar K QG Qe tAv GHatAv θTildeAv eAv →
        tAct k = tAv k →
        tAct k < tAct (k + 1) →
        ContinuousOn GHat (Icc (tAct k) (tAct (k + 1))) →
        (∀ s ∈ Ico (tAct k) (tAct (k + 1)),
          GHat s = WithLp.toLp 2 ((HStar + deltaScriptH HStar aAmp ω' ω s) *ᵥ (θTilde s).ofLp) +
            deltaOsc QStar HStar aAmp ω' ω s) →
        (∀ s ∈ Ico (tAct k) (tAct (k + 1)), eAct s = GHat (tAct k) - GHat s) →
        (∀ s ∈ Ico (tAct k) (tAct (k + 1)), 0 ≤ triggerFunction QG Qe (GHat s) (eAct s)) →
        GHat (tAct k) ≠ 0 →
        GHatAv (tAv k) ≠ 0 →
        triggerFunction QG Qe (GHat (tAct (k + 1))) (GHat (tAct k) - GHat (tAct (k + 1))) ≤ 0 →
        triggerFunction QG Qe (GHatAv (tAv (k + 1))) (GHatAv (tAv k) - GHatAv (tAv (k + 1))) ≤ 0 →
        ∃ s ∈ Ico (tAct k) (tAct (k + 1)),
          cφ / ω < |triggerQuotient (triggerRatioGain hQG hQe) (GHat s) (eAct s) -
            triggerQuotient (triggerRatioGain hQG hQe) (GHatAv s) (eAv s)| := by
  let β := triggerRatioGain hQG hQe
  have hβ : 0 < β := triggerRatioGain_pos hQG hQe
  let τ₁ := minInterEventTime b β 0
  have hτ₁ : 0 < τ₁ := minInterEventTime_pos hb hβ zero_lt_one
  let τ₂ := ODE.riccatiThresholdTau 1 b (1 / (4 * β))
  have hτ₂ : 0 < τ₂ := ODE.riccatiThresholdTau_pos one_pos hb.le (by positivity)
  let τ₀ := min τ₁ τ₂
  have hτ₀ : 0 < τ₀ := lt_min hτ₁ hτ₂
  let ω₁ := max (2 * max cφ 1 + 1) (4 * Real.pi * (commonPeriodMultiplier ω' : ℝ) / τ₀)
  refine ⟨ω₁, ?_, fun ω hω tAct tAv GHat θTilde eAct GHatAv θTildeAv eAv k hAv ht_eq
      ht_lt hG_cont hGHat he_eq hTrig hk0 hkAv0 hActTrig hAvTrig ↦ ?_⟩
  · have hmax : 2 * max cφ 1 + 1 ≤ ω₁ := le_max_left _ _
    linarith [le_max_left cφ 1, le_max_right cφ 1]
  · have hω_big : 2 * max cφ 1 + 1 ≤ ω := (le_max_left _ _).trans hω
    have hω_pos : 0 < ω := by linarith [le_max_right cφ 1]
    have hcφ_lt : cφ / ω < 1 / 2 := by
      rw [div_lt_iff₀ hω_pos]
      linarith [le_max_left cφ 1, le_max_right cφ 1]
    have hT_lt : commonPerturbationPeriod ω' ω < τ₀ := by
      have hω_bd : 4 * Real.pi * (commonPeriodMultiplier ω' : ℝ) / τ₀ ≤ ω :=
        (le_max_right _ _).trans hω
      have hmul : 4 * Real.pi * (commonPeriodMultiplier ω' : ℝ) ≤ ω * τ₀ :=
        (div_le_iff₀ hτ₀).mp hω_bd
      have hhalf : commonPerturbationPeriod ω' ω ≤ τ₀ / 2 := by
        rw [commonPerturbationPeriod_def, div_mul_eq_mul_div, div_le_div_iff₀ hω_pos zero_lt_two]
        linarith
      linarith
    have hact_le_T : tAct (k + 1) - tAct k ≤ commonPerturbationPeriod ω' ω :=
      actual_interEventTime_le_commonPerturbationPeriod hQe hω_pos hGHat he_eq hTrig hk0
    have hav_ge : τ₁ ≤ tAv (k + 1) - tAv k :=
      (zeno_free_average_min_inter_event_time hQG hQe hb hHb hAv hkAv0 hAvTrig).2
    have hact_lt_av : tAct (k + 1) < tAv (k + 1) := by
      have := hact_le_T.trans_lt (hT_lt.trans_le (min_le_left τ₁ τ₂))
      linarith
    have hact_lt_τ₂ : tAct (k + 1) - tAct k < τ₂ :=
      hact_le_T.trans_lt (hT_lt.trans_le (min_le_right τ₁ τ₂))
    have hφ_av_bd : ∀ s ∈ Ico (tAct k) (tAct (k + 1)),
        triggerQuotient β (GHatAv s) (eAv s) < 1 / 4 := by
      intro s hs
      have hΔ0 : 0 ≤ s - tAv k := by linarith [hs.1, ht_eq]
      have hΔ_end : tAv k + (s - tAv k) < tAv (k + 1) := by linarith [hs.2, hact_lt_av]
      have hΔ_τ : s - tAv k < τ₂ := by linarith [hs.2, ht_eq, hact_lt_τ₂]
      have hric := triggerQuotient_av_lt_of_lt_riccatiThresholdTau hAv hkAv0 one_pos hb hHb
        (by positivity : 0 < 1 / (4 * β)) hΔ0 hΔ_end hΔ_τ ⟨by linarith, le_rfl⟩
      simp only [add_sub_cancel] at hric
      rw [triggerQuotient, ← mul_div_assoc, div_lt_iff₀ hric.1]
      have hm := mul_lt_mul_of_pos_left hric.2 hβ
      have hcancel : β * (1 / (4 * β) * ‖GHatAv s‖) = (1 / 4 : ℝ) * ‖GHatAv s‖ := by
        field_simp [hβ.ne']
      linarith
    have hne_nhds : (𝓝[Ico (tAct k) (tAct (k + 1))] (tAct (k + 1))).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT ht_lt]; infer_instance
    have hG_cwa : ContinuousWithinAt GHat (Ico (tAct k) (tAct (k + 1))) (tAct (k + 1)) :=
      (hG_cont (tAct (k + 1)) ⟨ht_lt.le, le_rfl⟩).mono Ico_subset_Icc_self
    have hE_cwa : ContinuousWithinAt (fun s ↦ GHat (tAct k) - GHat s)
        (Ico (tAct k) (tAct (k + 1))) (tAct (k + 1)) := continuousWithinAt_const.sub hG_cwa
    have hact_gt : ∃ s ∈ Ico (tAct k) (tAct (k + 1)),
        (3 / 4 : ℝ) < triggerQuotient β (GHat s) (eAct s) := by
      by_cases hk1 : GHat (tAct (k + 1)) = 0
      · have hnum_lim : Tendsto (fun s ↦ β * ‖GHat (tAct k) - GHat s‖)
            (𝓝[Ico (tAct k) (tAct (k + 1))] (tAct (k + 1))) (𝓝 (β * ‖GHat (tAct k)‖)) := by
          have := hE_cwa.norm.const_mul β
          simpa [hk1] using this.tendsto
        have hpos_lim : 0 < β * ‖GHat (tAct k)‖ := mul_pos hβ (norm_pos_iff.mpr hk0)
        have hden_lim : Tendsto (fun s ↦ ‖GHat s‖)
            (𝓝[Ico (tAct k) (tAct (k + 1))] (tAct (k + 1))) (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by simpa [hk1] using hG_cwa.norm.tendsto, ?_⟩
          refine eventually_nhdsWithin_of_forall fun s hs ↦ norm_pos_iff.mpr fun h0 ↦ ?_
          have hnn := hTrig s hs
          rw [he_eq s hs, h0, sub_zero, triggerFunction_def, map_zero, inner_zero_right,
            zero_sub, neg_nonneg] at hnn
          have hdot : 0 < ⟪GHat (tAct k), Qe.toEuclideanLin (GHat (tAct k))⟫_ℝ := by
            have hpos := hQe.dotProduct_mulVec_pos (fun h ↦ hk0 (by ext i; exact congr_fun h i))
            simpa [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
              Matrix.toLpLin_apply, dotProduct, mul_comm] using hpos
          linarith
        have htend_top : Tendsto (fun s ↦ triggerQuotient β (GHat s) (GHat (tAct k) - GHat s))
            (𝓝[Ico (tAct k) (tAct (k + 1))] (tAct (k + 1))) atTop := by
          have hinv : Tendsto (fun s ↦ (‖GHat s‖)⁻¹)
              (𝓝[Ico (tAct k) (tAct (k + 1))] (tAct (k + 1))) atTop :=
            tendsto_inv_nhdsGT_zero.comp hden_lim
          have hmul := Filter.Tendsto.pos_mul_atTop hpos_lim hnum_lim hinv
          refine hmul.congr fun s ↦ ?_
          simp [triggerQuotient, div_eq_mul_inv, mul_assoc]
        obtain ⟨s, hs_gt, hs_mem⟩ :=
          ((Filter.tendsto_atTop.mp htend_top 1).and self_mem_nhdsWithin).exists
        refine ⟨s, hs_mem, ?_⟩
        rw [he_eq s hs_mem]
        linarith
      · have hcont_phi : ContinuousWithinAt
            (fun s ↦ triggerQuotient β (GHat s) (GHat (tAct k) - GHat s))
            (Ico (tAct k) (tAct (k + 1))) (tAct (k + 1)) :=
          continuousWithinAt_const.mul
            (hE_cwa.norm.div hG_cwa.norm (norm_ne_zero_iff.mpr hk1))
        have h_ge_one := one_le_triggerQuotient_of_triggerFunction_nonpos hQG hQe hk1 hActTrig
        have hev : ∀ᶠ s in 𝓝[Ico (tAct k) (tAct (k + 1))] (tAct (k + 1)),
            (3 / 4 : ℝ) < triggerQuotient β (GHat s) (GHat (tAct k) - GHat s) :=
          hcont_phi.tendsto.eventually (Ioi_mem_nhds (by linarith))
        obtain ⟨s, hs_gt, hs_mem⟩ := (hev.and self_mem_nhdsWithin).exists
        refine ⟨s, hs_mem, ?_⟩
        rwa [he_eq s hs_mem]
    obtain ⟨s, hs_mem, hs_gt⟩ := hact_gt
    have hs_lt := hφ_av_bd s hs_mem
    have hdiff : (1 / 2 : ℝ) < |triggerQuotient β (GHat s) (eAct s) -
        triggerQuotient β (GHatAv s) (eAv s)| := by
      have : (1 / 2 : ℝ) < triggerQuotient β (GHat s) (eAct s) -
          triggerQuotient β (GHatAv s) (eAv s) := by linarith
      exact this.trans_le (le_abs_self _)
    exact ⟨s, hs_mem, hcφ_lt.trans hdiff⟩

end ZenoAnalysis

end

end Papers.arxiv_2608_10246

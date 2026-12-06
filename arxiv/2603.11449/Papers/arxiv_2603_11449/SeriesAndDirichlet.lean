module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Gang Wang, Brindha Valson E, R.
   Vijayakumar, "Integral mean estimates for $(\alpha,\beta)$-harmonic functions", arXiv:2603.11449,
   https://arxiv.org/abs/2603.11449. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2603_11449.KernelBounds
public import Papers.arxiv_2603_11449.Operators
public import Papers.arxiv_2603_11449.PoissonKernelCalculus
public import Papers.arxiv_2603_11449.SeriesConvergence
public import Papers.arxiv_2603_11449.SeriesODE

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2603_11449.Preliminaries
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Series Characterization, Euler Operator Invariance, and Dirichlet Uniqueness

Completes the bilateral series characterization (Theorem A), Euler angular operator invariance
(Proposition 1), Poisson-type Dirichlet representation and uniqueness (Lemma 1), series
coefficient identification for $K_{\alpha,\beta}[f]$, and the classical `poissonKernel` bridge
at $(\alpha, \beta) = (0, 0)$, all under standard Lean axioms.

## Main declarations

* `eqOn_sphere_of_angFourierCoeff_eq`, `eqOn_ball_of_angFourierCoeff_eq`: Fourier uniqueness on
  circles and $\mathbb{D}$ via Parseval's identity.
* `angFourierCoeff_abSeries_nat`, `angFourierCoeff_abSeries_neg`, `eq_of_abSeries_eqOn_ball`,
  `isAlphaBetaHarmonic_iff_exists_abSeries`, `existsUnique_abSeries_of_isAlphaBetaHarmonic`:
  bilateral hypergeometric series coefficients, uniqueness, and complete characterization.
* `eulerDiffOp_isAlphaBetaHarmonic`: $(\alpha,\beta)$-harmonic invariance under $\mathcal{D}$.
* `poissonIntegralABCoeff`, `poissonIntegralAB_eqOn_abSeries`,
  `hasUnitConvergenceRadius_poissonIntegralABCoeff`, `abSeries_coeff_eq_poissonIntegralABCoeff`:
  series coefficients of $K_{\alpha,\beta}[f]$ for $f \in L^1(\mathbb{T})$.
* `tendsto_radialModePos_one_left`, `tendsto_radialModeNeg_one_left`,
  `solvesAlphaBetaDirichlet_iff_poissonIntegralAB`,
  `poissonIntegralAB_zero_zero_eq_circleAverage_poissonKernel`: boundary limits, full Dirichlet
  equivalence, and identification with Mathlib's `poissonKernel` at $(0, 0)$.

## Source correspondence

`Integral_means_2026__3.12_.tex` (`arXiv:2603.11449`): Lemma 1 (`\label{Poisson_integral_Rep}`,
lines 230–244), Theorem A (`\label{thmB}`, lines 547–566), and Proposition 1 (lines 613–640).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_11449

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Nat Real

/-! ### 1. Circle and Disk Fourier Uniqueness -/

section FourierUniqueness

private lemma continuous_mul_exp (r : ℝ) :
    Continuous (fun θ : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
  continuous_const.mul (continuous_exp.comp (continuous_ofReal.mul continuous_const))

private lemma continuous_fourierChar (m : ℤ) :
    Continuous (fun θ : ℝ ↦ Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)) :=
  continuous_exp.comp ((continuous_const.mul continuous_ofReal).mul continuous_const)

private lemma norm_mul_exp_ofReal_mul_I {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma mem_sphere_mul_exp {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.sphere (0 : ℂ) r :=
  mem_sphere_zero_iff_norm.mpr (norm_mul_exp_ofReal_mul_I hr θ)

private lemma mem_ball_mul_exp {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.mpr ((norm_mul_exp_ofReal_mul_I hr0 θ).trans_lt hr1)

private lemma norm_exp_neg_int_mul_I (m : ℤ) (θ : ℝ) :
    ‖Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
  rw [show -(m : ℂ) * (θ : ℂ) * Complex.I = (((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I) by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma exists_angle_Icc_of_mem_sphere {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) r) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = z := by
  let ζ : ℂ := (r : ℂ)⁻¹ * z
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le,
      mem_sphere_zero_iff_norm.mp hz, inv_mul_cancel₀ hr.ne']
  have hζ_exp : Complex.exp ((ζ.arg : ℂ) * Complex.I) = ζ := by
    simpa [hζ_norm] using Complex.norm_mul_exp_arg_mul_I ζ
  by_cases harg : 0 ≤ ζ.arg
  · exact ⟨ζ.arg, ⟨harg, (Complex.arg_le_pi ζ).trans (by linarith [Real.pi_pos])⟩, by
      rw [hζ_exp, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr.ne')]⟩
  · push Not at harg
    refine ⟨ζ.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg ζ], by linarith⟩, ?_⟩
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.exp_two_pi_mul_I, mul_one, hζ_exp,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr.ne')]

/-- If two continuous functions on the circle `|z| = r` (`0 < r < 1`) have identical angular
Fourier coefficients of every integer order, then they agree everywhere on that circle. -/
theorem eqOn_sphere_of_angFourierCoeff_eq {u v : ℂ → ℂ} {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hu : ContinuousOn u (Metric.sphere 0 r)) (hv : ContinuousOn v (Metric.sphere 0 r))
    (h : ∀ m : ℤ, angFourierCoeff u m r = angFourierCoeff v m r) :
    Set.EqOn u v (Metric.sphere 0 r) := by
  let g : ℝ → ℂ := fun θ ↦
    u ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
      v ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hu_cont : Continuous (fun θ : ℝ ↦ u ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
    hu.comp_continuous (continuous_mul_exp r) (mem_sphere_mul_exp hr.1.le)
  have hv_cont : Continuous (fun θ : ℝ ↦ v ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
    hv.comp_continuous (continuous_mul_exp r) (mem_sphere_mul_exp hr.1.le)
  have hg_cont : Continuous g := hu_cont.sub hv_cont
  have hg_L2 : MemLp g 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
    exact MemLp.of_bound hg_cont.aestronglyMeasurable M
      (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ hM θ (Set.Ioc_subset_Icc_self hθ))
  have hcoeff_zero : ∀ m : ℤ, fourierCoeffOn Real.two_pi_pos g m = 0 := fun m ↦ by
    rw [fourierCoeffOn_eq_integral g m Real.two_pi_pos]
    have hchar : ∀ θ : ℝ, fourier (-m) (θ : AddCircle (2 * Real.pi - 0)) • g θ =
        Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) *
          u ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
        Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) *
          v ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := fun θ ↦ by
      rw [smul_eq_mul, fourier_coe_apply,
        show 2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ) /
            ((2 * Real.pi - 0 : ℝ) : ℂ) = -(m : ℂ) * (θ : ℂ) * Complex.I from by
          rw [sub_zero, Complex.ofReal_mul, Complex.ofReal_ofNat, Int.cast_neg]
          have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
            mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
          field_simp [h2pi]]
      dsimp only [g]; ring
    have hint : ∀ {w : ℂ → ℂ},
        Continuous (fun θ : ℝ ↦ w ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) →
        IntervalIntegrable (fun θ : ℝ ↦ Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) *
          w ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) volume 0 (2 * Real.pi) :=
      fun hw ↦ ((continuous_fourierChar m).mul hw).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr (fun θ _ ↦ hchar θ),
      intervalIntegral.integral_sub (hint hu_cont) (hint hv_cont),
      sub_zero, one_div, smul_sub, ← angFourierCoeff_def, ← angFourierCoeff_def, h m, sub_self]
  have hparseval := tsum_sq_fourierCoeffOn Real.two_pi_pos hg_L2
  simp only [hcoeff_zero, norm_zero, zero_pow two_ne_zero, tsum_zero, sub_zero,
    smul_eq_mul] at hparseval
  have hint_zero : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g θ‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hparseval.symm).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
  intro z hz
  obtain ⟨θ, hθ, rfl⟩ := exists_angle_Icc_of_mem_sphere hr.1 hz
  refine sub_eq_zero.mp (by_contra fun hne ↦ ?_)
  have hg2 : ContinuousOn (fun x : ℝ ↦ ‖g x‖ ^ 2) (Set.Icc 0 (2 * Real.pi)) :=
    (hg_cont.norm.pow 2).continuousOn
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.two_pi_pos (continuousOn_const (c := (0 : ℝ))) hg2
    (fun _ _ ↦ sq_nonneg _) ⟨θ, hθ, sq_pos_of_pos (norm_pos_iff.mpr hne)⟩
  rw [intervalIntegral.integral_zero, hint_zero] at hlt; exact lt_irrefl 0 hlt

/-- If two continuous functions on the open unit disk `Metric.ball 0 1` have identical angular
Fourier coefficients on every concentric circle `0 < r < 1`, then they agree on the open unit
disk. -/
theorem eqOn_ball_of_angFourierCoeff_eq {u v : ℂ → ℂ} (hu : ContinuousOn u (Metric.ball 0 1))
    (hv : ContinuousOn v (Metric.ball 0 1))
    (h : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ m : ℤ, angFourierCoeff u m r = angFourierCoeff v m r) :
    Set.EqOn u v (Metric.ball 0 1) := by
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → u z = v z := fun z hz hz0 ↦ by
    have hr : ‖z‖ ∈ Set.Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.mpr hz0, mem_ball_zero_iff.mp hz⟩
    have hsub : Metric.sphere (0 : ℂ) ‖z‖ ⊆ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hw]; exact hr.2
    exact eqOn_sphere_of_angFourierCoeff_eq hr (hu.mono hsub) (hv.mono hsub) (h ‖z‖ hr)
      (by rw [mem_sphere_zero_iff_norm])
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    let seq : ℕ → ℂ := fun n ↦ (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ)
    have hseq : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
      have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq, Function.comp_def] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    have hseq_eq : ∀ n : ℕ, u (seq n) = v (seq n) := fun n ↦ by
      have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
      refine hne (seq n) ?_ (Complex.ofReal_ne_zero.mpr hpos.ne')
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hpos.le, inv_lt_one_iff₀]
      exact Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact tendsto_nhds_unique
      ((hu.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).tendsto.comp hseq)
      (((hv.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).tendsto.comp
        hseq).congr fun n ↦ (hseq_eq n).symm)
  · exact hne z hz hz0

end FourierUniqueness

/-! ### 2. Angular Fourier Coefficients and Uniqueness of `abSeries` -/

section SeriesFourierCoefficients

private lemma avg_exp_int_mul_I (k : ℤ) :
    (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
      if k = 0 then (1 : ℂ) else 0 := by
  have h1 := circleFourierCoeff_one (-k); rw [circleFourierCoeff_def] at h1
  rw [show (fun t : ℝ ↦ Complex.exp (-((-k : ℤ) : ℂ) * (t : ℂ) * Complex.I) * (1 : ℂ)) =
      fun t : ℝ ↦ Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) from
    funext fun _ ↦ by simp only [Int.cast_neg, neg_neg, mul_one]] at h1
  simpa only [neg_eq_zero] using h1

private lemma angFourierCoeff_abModePos (α β : ℂ) (n : ℕ) (k : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    angFourierCoeff (abModePos α β n) k r =
      if k = (n : ℤ) then radialModePos α β n r else 0 := by
  rw [angFourierCoeff_def,
    show (fun θ : ℝ ↦ Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
          abModePos α β n ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
        fun θ : ℝ ↦ radialModePos α β n r *
          Complex.exp ((((n : ℤ) - k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) from funext fun θ ↦ by
      rw [abModePos_def, radialModePos_def, norm_mul_exp_ofReal_mul_I hr θ, mul_pow,
        ← Complex.exp_nat_mul]
      have hexp : Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) =
          Complex.exp ((((n : ℤ) - k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination
        (r : ℂ) ^ n * ordinaryHypergeometric (-α) ((n : ℂ) - β) ((n : ℂ) + 1) ((r ^ 2 : ℝ) : ℂ) *
          hexp,
    intervalIntegral.integral_const_mul, ← mul_smul_comm, avg_exp_int_mul_I ((n : ℤ) - k)]
  by_cases hkn : k = (n : ℤ)
  · simp [hkn]
  · simp [hkn, sub_ne_zero.mpr (Ne.symm hkn)]

private lemma angFourierCoeff_abModeNeg (α β : ℂ) (n : ℕ) (k : ℤ) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    angFourierCoeff (abModeNeg α β n) k r =
      if k = -(n : ℤ) then radialModeNeg α β n r else 0 := by
  have h1 := angFourierCoeff_conj (abModePos (star β) (star α) n) (-k) r
  simp only [neg_neg] at h1
  rw [show (fun z ↦ star (abModePos (star β) (star α) n z)) = abModeNeg α β n from
    funext fun z ↦ (abModeNeg_eq_star_abModePos α β n z).symm] at h1
  rw [h1, angFourierCoeff_abModePos (star β) (star α) n (-k) hr.1.le]
  by_cases hkn : k = -(n : ℤ)
  · have hnk : -k = (n : ℤ) := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnk h), ite_eq_left_iff.mpr (fun h ↦ absurd hkn h)]
    exact star_radialModePos α β n ⟨by linarith [hr.1], hr.2⟩
  · have hnk : -k ≠ (n : ℤ) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnk), ite_eq_right_iff.mpr (fun h ↦ absurd h hkn),
      star_zero]

private lemma angFourierCoeff_sector_tsum {F : ℕ → ℂ → ℂ} {b : ℕ → ℝ} (k : ℤ) {r : ℝ}
    (hF_cont : ∀ n : ℕ, Continuous (fun θ : ℝ ↦
      Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
        F n ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
    (hb_sum : Summable b)
    (hb : ∀ n : ℕ, ∀ θ : ℝ, ‖F n ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ b n) :
    Continuous (fun θ : ℝ ↦ Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
        ∑' n : ℕ, F n ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ∧
      (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi,
          (Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
            ∑' n : ℕ, F n ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
        ∑' n : ℕ, angFourierCoeff (F n) k r := by
  let G : ℕ → ℝ → ℂ := fun n θ ↦
    Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
      F n ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hG_bd : ∀ n θ, ‖G n θ‖ ≤ b n := fun n θ ↦ by
    dsimp only [G]; rw [norm_mul, norm_exp_neg_int_mul_I, one_mul]; exact hb n θ
  have hrew : (fun θ : ℝ ↦ Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
      ∑' n : ℕ, F n ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      fun θ : ℝ ↦ ∑' n : ℕ, G n θ := funext fun θ ↦ tsum_mul_left.symm
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := (0 : ℝ)) (b := 2 * Real.pi) (fun n _ ↦ b n) (fun n ↦ (hF_cont n).aestronglyMeasurable)
    (fun n ↦ ae_of_all _ fun θ _ ↦ hG_bd n θ) (ae_of_all _ fun _ _ ↦ hb_sum)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ ↦ (Summable.of_norm_bounded hb_sum fun n ↦ hG_bd n θ).hasSum)
  refine ⟨hrew ▸ continuous_tsum hF_cont hb_sum hG_bd, ?_⟩
  rw [hrew, ← (hsum.const_smul ((2 * Real.pi)⁻¹ : ℝ)).tsum_eq]
  exact tsum_congr fun n ↦ (angFourierCoeff_def (F n) k r).symm

private lemma angFourierCoeff_const_mul (a : ℂ) (f : ℂ → ℂ) (k : ℤ) (r : ℝ) :
    angFourierCoeff (fun z ↦ a * f z) k r = a * angFourierCoeff f k r := by
  rw [angFourierCoeff_def, angFourierCoeff_def,
    show (fun θ : ℝ ↦ Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
        (a * f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
      fun θ : ℝ ↦ a * (Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
        f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) from funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul, ← mul_smul_comm]

private lemma angFourierCoeff_abSeries_split (α β : ℂ) {c : ℤ → ℂ}
    (hc : HasUnitConvergenceRadius c) (k : ℤ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    angFourierCoeff (abSeries α β c) k r =
      (∑' n : ℕ, c (n : ℤ) * angFourierCoeff (abModePos α β n) k r) +
        (∑' n : ℕ, c (-(n + 1 : ℤ)) * angFourierCoeff (abModeNeg α β (n + 1)) k r) := by
  obtain ⟨Cp, _, ρp, hρp, hbp⟩ := exists_bound_iteratedFDeriv_abModePos α β 0 hr.1.le hr.2
  obtain ⟨Cn, _, ρn, hρn, hbn⟩ := exists_bound_iteratedFDeriv_abModeNeg α β 0 hr.1.le hr.2
  obtain ⟨hsum_p, _⟩ :=
    hasUnitConvergenceRadius_iff_forall_lt_one.mp hc ρp (hr.1.trans hρp.1) hρp.2
  obtain ⟨_, hsum_n⟩ :=
    hasUnitConvergenceRadius_iff_forall_lt_one.mp hc ρn (hr.1.trans hρn.1) hρn.2
  have hbn_sum : Summable (fun n : ℕ ↦ Cn * (‖c (-(n + 1 : ℤ))‖ * ρn ^ (n + 1))) :=
    ((hsum_n.comp_injective Nat.succ_injective).congr fun n ↦ by
      simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add,
        Nat.cast_one]).mul_left Cn
  have hcb : ∀ θ : ℝ, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) r :=
    fun θ ↦ by rw [mem_closedBall_zero_iff, norm_mul_exp_ofReal_mul_I hr.1.le θ]
  obtain ⟨hp_cont, hp_eq⟩ := angFourierCoeff_sector_tsum
    (F := fun n z ↦ c (n : ℤ) * abModePos α β n z)
    (b := fun n ↦ Cp * (‖c (n : ℤ)‖ * ρp ^ n)) k (r := r)
    (fun n ↦ (continuous_fourierChar k).mul (continuous_const.mul
      ((contDiffOn_abModePos α β n).continuousOn.comp_continuous (continuous_mul_exp r)
        (mem_ball_mul_exp hr.1.le hr.2))))
    (hsum_p.mul_left Cp) (fun n θ ↦ by
      have hm := hbp n _ (hcb θ); rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at hm
      rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans_eq (by ring))
  obtain ⟨hn_cont, hn_eq⟩ := angFourierCoeff_sector_tsum
    (F := fun n z ↦ c (-(n + 1 : ℤ)) * abModeNeg α β (n + 1) z)
    (b := fun n ↦ Cn * (‖c (-(n + 1 : ℤ))‖ * ρn ^ (n + 1))) k (r := r)
    (fun n ↦ (continuous_fourierChar k).mul (continuous_const.mul
      ((contDiffOn_abModeNeg α β (n + 1)).continuousOn.comp_continuous (continuous_mul_exp r)
        (mem_ball_mul_exp hr.1.le hr.2))))
    hbn_sum (fun n θ ↦ by
      have hm := hbn (n + 1) _ (hcb θ); rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at hm
      rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans_eq (by ring))
  rw [angFourierCoeff_def]
  simp_rw [abSeries_def, mul_add]
  rw [intervalIntegral.integral_add (hp_cont.intervalIntegrable _ _)
    (hn_cont.intervalIntegrable _ _), smul_add, hp_eq, hn_eq]
  simp_rw [angFourierCoeff_const_mul]

/-- The `m`-th (`m : ℕ`) angular Fourier coefficient of `abSeries α β c` on `|z| = r`
(`0 < r < 1`) equals `c m * radialModePos α β m r`. -/
theorem angFourierCoeff_abSeries_nat (α β : ℂ) {c : ℤ → ℂ} (hc : HasUnitConvergenceRadius c)
    (m : ℕ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    angFourierCoeff (abSeries α β c) (m : ℤ) r = c (m : ℤ) * radialModePos α β m r := by
  have h0 : ∀ n : ℕ, c (-(n + 1 : ℤ)) * angFourierCoeff (abModeNeg α β (n + 1)) (m : ℤ) r = 0 :=
    fun n ↦ by rw [angFourierCoeff_abModeNeg α β (n + 1) (m : ℤ) hr,
      ite_eq_right_iff.mpr (by omega), mul_zero]
  rw [angFourierCoeff_abSeries_split α β hc (m : ℤ) hr,
    tsum_eq_single m (fun n hn ↦ by
      rw [angFourierCoeff_abModePos α β n (m : ℤ) hr.1.le,
        ite_eq_right_iff.mpr fun h ↦ absurd (Nat.cast_inj.mp h).symm hn, mul_zero])]
  simp_rw [h0, tsum_zero, add_zero]
  simp [angFourierCoeff_abModePos α β m (m : ℤ) hr.1.le]

/-- The `-(m : ℤ)`-th (`1 ≤ m`) angular Fourier coefficient of `abSeries α β c` on `|z| = r`
(`0 < r < 1`) equals `c (-m) * radialModeNeg α β m r`. -/
theorem angFourierCoeff_abSeries_neg (α β : ℂ) {c : ℤ → ℂ} (hc : HasUnitConvergenceRadius c)
    {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    angFourierCoeff (abSeries α β c) (-(m : ℤ)) r = c (-(m : ℤ)) * radialModeNeg α β m r := by
  have h0 : ∀ n : ℕ, c (n : ℤ) * angFourierCoeff (abModePos α β n) (-(m : ℤ)) r = 0 :=
    fun n ↦ by rw [angFourierCoeff_abModePos α β n (-(m : ℤ)) hr.1.le,
      ite_eq_right_iff.mpr (by omega), mul_zero]
  rw [angFourierCoeff_abSeries_split α β hc (-(m : ℤ)) hr]
  simp_rw [h0, tsum_zero, zero_add]
  rw [tsum_eq_single (m - 1) (fun n hn ↦ by
    rw [angFourierCoeff_abModeNeg α β (n + 1) (-(m : ℤ)) hr,
      ite_eq_right_iff.mpr (by omega), mul_zero]),
    Nat.sub_add_cancel hm, show (-((m - 1 : ℕ) + 1 : ℤ)) = -(m : ℤ) by omega]
  simp [angFourierCoeff_abModeNeg α β m (-(m : ℤ)) hr]

private lemma exists_mem_Ioo_radialModePos_ne_zero (α β : ℂ) (m : ℕ) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, radialModePos α β m r ≠ 0 := by
  have hF : ContinuousAt (ordinaryHypergeometric (-α) ((m : ℂ) - β) ((m : ℂ) + 1))
      ((((0 : ℝ) ^ 2 : ℝ) : ℂ)) := by
    rw [zero_pow two_ne_zero, Complex.ofReal_zero]
    exact (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (-α) ((m : ℂ) - β) ((m : ℂ) + 1)
      (0 : ℂ) (mem_ball_self zero_lt_one)).continuousAt
  have hf_cont : ContinuousAt (fun r : ℝ ↦
      ordinaryHypergeometric (-α) ((m : ℂ) - β) ((m : ℂ) + 1) ((r ^ 2 : ℝ) : ℂ)) (0 : ℝ) :=
    ContinuousAt.comp (g := ordinaryHypergeometric (-α) ((m : ℂ) - β) ((m : ℂ) + 1)) hF
      (Complex.continuous_ofReal.comp (continuous_pow 2)).continuousAt
  have hf0 : ordinaryHypergeometric (-α) ((m : ℂ) - β) ((m : ℂ) + 1)
      ((((0 : ℝ) ^ 2 : ℝ) : ℂ)) ≠ 0 := by
    rw [zero_pow two_ne_zero, Complex.ofReal_zero, ordinaryHypergeometric_zero]; exact one_ne_zero
  obtain ⟨δ, hδ, hne⟩ := Metric.eventually_nhds_iff.mp (hf_cont.eventually_ne hf0)
  let r : ℝ := min (δ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ) (by norm_num)
  refine ⟨r, ⟨hr_pos, (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
  rw [radialModePos_def]
  exact mul_ne_zero (pow_ne_zero m (Complex.ofReal_ne_zero.mpr hr_pos.ne')) <| hne <| by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)

private lemma angFourierCoeff_congr_ball {u v : ℂ → ℂ}
    (heq : Set.EqOn u v (Metric.ball (0 : ℂ) 1)) (k : ℤ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    angFourierCoeff u k r = angFourierCoeff v k r := by
  rw [angFourierCoeff_def, angFourierCoeff_def]
  exact congrArg ((2 * Real.pi)⁻¹ • ·) (intervalIntegral.integral_congr fun θ _ ↦ by
    rw [heq (mem_ball_mul_exp hr.1.le hr.2 θ)])

/-- Two convergent $(\alpha,\beta)$-harmonic series that agree on the open unit disk have
identical coefficient sequences. -/
theorem eq_of_abSeries_eqOn_ball {α β : ℂ} {c₁ c₂ : ℤ → ℂ} (hc₁ : HasUnitConvergenceRadius c₁)
    (hc₂ : HasUnitConvergenceRadius c₂)
    (heq : Set.EqOn (abSeries α β c₁) (abSeries α β c₂) (Metric.ball (0 : ℂ) 1)) :
    c₁ = c₂ := by
  funext k
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    obtain ⟨r, hr, hmode⟩ := exists_mem_Ioo_radialModePos_ne_zero α β m
    have hcoeff := angFourierCoeff_congr_ball heq (m : ℤ) hr
    rw [angFourierCoeff_abSeries_nat α β hc₁ m hr,
      angFourierCoeff_abSeries_nat α β hc₂ m hr] at hcoeff
    exact mul_right_cancel₀ hmode hcoeff
  · have hm : 1 ≤ k.natAbs := by omega
    rw [show k = -(k.natAbs : ℤ) by omega]
    obtain ⟨r, hr, hmode⟩ := exists_mem_Ioo_radialModePos_ne_zero β α k.natAbs
    have hcoeff := angFourierCoeff_congr_ball heq (-(k.natAbs : ℤ)) hr
    rw [angFourierCoeff_abSeries_neg α β hc₁ hm hr,
      angFourierCoeff_abSeries_neg α β hc₂ hm hr] at hcoeff
    exact mul_right_cancel₀ (by rwa [radialModeNeg_eq_radialModePos]) hcoeff

end SeriesFourierCoefficients

/-! ### 3. Full Bilateral Series Characterization and Euler Operator Invariance -/

section SeriesCharacterizationAndEuler

private lemma isAlphaBetaHarmonic_congr_ball {α β : ℂ} {w₁ w₂ : ℂ → ℂ}
    (heq : Set.EqOn w₁ w₂ (Metric.ball (0 : ℂ) 1)) (hw₁ : IsAlphaBetaHarmonic α β w₁) :
    IsAlphaBetaHarmonic α β w₂ := by
  rw [isAlphaBetaHarmonic_iff] at hw₁ ⊢
  refine ⟨hw₁.1.congr heq.symm, fun z hz ↦ ?_⟩
  have hnhds : w₂ =ᶠ[𝓝 z] w₁ :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy ↦ (heq hy).symm
  have hdbar : wirtingerDbar w₂ =ᶠ[𝓝 z] wirtingerDbar w₁ :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy ↦
      wirtingerDbar_congr_nhds
        (eventually_of_mem (isOpen_ball.mem_nhds hy) fun u hu ↦ (heq hu).symm)
  rw [deltaAlphaBeta_def, wirtingerDz_congr_nhds hdbar, wirtingerDz_congr_nhds hnhds,
    wirtingerDbar_congr_nhds hnhds, ← heq hz, ← deltaAlphaBeta_def]
  exact hw₁.2 z hz

/-- Complete bilateral hypergeometric series characterization of $(\alpha,\beta)$-harmonic
functions on the open unit disk: `u` is $(\alpha,\beta)$-harmonic on `Metric.ball 0 1` if and
only if it agrees on `Metric.ball 0 1` with `abSeries α β c` for some sequence `c : ℤ → ℂ`
satisfying `HasUnitConvergenceRadius c`. -/
theorem isAlphaBetaHarmonic_iff_exists_abSeries (α β : ℂ) (u : ℂ → ℂ) :
    IsAlphaBetaHarmonic α β u ↔
      ∃ c : ℤ → ℂ, HasUnitConvergenceRadius c ∧
        Set.EqOn u (abSeries α β c) (Metric.ball (0 : ℂ) 1) := by
  constructor
  · intro hu
    obtain ⟨c, hgrowth, hpos, hneg⟩ := exists_angFourierCoeff_eq_radialMode hu
    have hc : HasUnitConvergenceRadius c := HasUnitConvergenceRadius.of_mul_geom_le fun R hR ↦ by
      obtain ⟨C, hC, hbd⟩ := hgrowth R hR
      exact ⟨C, hC, fun m ↦ ⟨by simpa only [Int.natAbs_natCast] using hbd (m : ℤ),
        by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hbd (-(m : ℤ))⟩⟩
    refine ⟨c, hc, eqOn_ball_of_angFourierCoeff_eq hu.continuousOn
      (contDiffOn_abSeries hc).continuousOn fun r hr k ↦ ?_⟩
    rcases le_or_gt 0 k with hk | hk
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      rw [hpos m hr, angFourierCoeff_abSeries_nat α β hc m hr]
    · have hm : 1 ≤ k.natAbs := by omega
      rw [show k = -(k.natAbs : ℤ) by omega, hneg k.natAbs hm hr,
        angFourierCoeff_abSeries_neg α β hc hm hr]
  · rintro ⟨c, hc, heq⟩
    exact isAlphaBetaHarmonic_congr_ball heq.symm (abSeries_isAlphaBetaHarmonic α β hc)

/-- Every $(\alpha,\beta)$-harmonic function on the open unit disk has a unique bilateral
hypergeometric series coefficient sequence `c : ℤ → ℂ` with `HasUnitConvergenceRadius c`. -/
theorem existsUnique_abSeries_of_isAlphaBetaHarmonic {α β : ℂ} {u : ℂ → ℂ}
    (hu : IsAlphaBetaHarmonic α β u) :
    ∃! c : ℤ → ℂ, HasUnitConvergenceRadius c ∧
      Set.EqOn u (abSeries α β c) (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨c, hc, heq⟩ := (isAlphaBetaHarmonic_iff_exists_abSeries α β u).mp hu
  exact ⟨c, ⟨hc, heq⟩, fun c' ⟨hc', heq'⟩ ↦ eq_of_abSeries_eqOn_ball hc' hc (heq'.symm.trans heq)⟩

/-- The Euler angular operator $\mathcal{D} = z \partial_z - \bar{z} \partial_{\bar{z}}$
preserves $(\alpha,\beta)$-harmonicity on the open unit disk. -/
theorem eulerDiffOp_isAlphaBetaHarmonic {α β : ℂ} {u : ℂ → ℂ}
    (hu : IsAlphaBetaHarmonic α β u) : IsAlphaBetaHarmonic α β (eulerDiffOp u) := by
  obtain ⟨c, hc, heq⟩ := (isAlphaBetaHarmonic_iff_exists_abSeries α β u).mp hu
  refine isAlphaBetaHarmonic_congr_ball (fun z hz ↦ ?_)
    (eulerDiffOp_abSeries_isAlphaBetaHarmonic α β hc)
  have hnhds : abSeries α β c =ᶠ[𝓝 z] u :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy ↦ (heq hy).symm
  rw [eulerDiffOp_def, eulerDiffOp_def, wirtingerDz_congr_nhds hnhds,
    wirtingerDbar_congr_nhds hnhds]

end SeriesCharacterizationAndEuler

/-! ### 4. Poisson Integral Series Coefficients -/

section PoissonSeriesCoefficients

/-- The `m`-th bilateral series coefficient of the $(\alpha,\beta)$-harmonic Poisson-type integral
$K_{\alpha,\beta}[f]$ for $f \in L^1(\mathbb{T})$. -/
noncomputable def poissonIntegralABCoeff (α β : ℂ) (f : ℂ → ℂ) (m : ℤ) : ℂ :=
  if 0 ≤ m then
    poissonNormConst α β * ((ascPochhammer ℂ m.natAbs).eval (α + 1) / (m.natAbs ! : ℂ)) *
      circleFourierCoeff f m
  else
    poissonNormConst α β * ((ascPochhammer ℂ m.natAbs).eval (β + 1) / (m.natAbs ! : ℂ)) *
      circleFourierCoeff f m

/-- Defining formula for `poissonIntegralABCoeff`. -/
lemma poissonIntegralABCoeff_def (α β : ℂ) (f : ℂ → ℂ) (m : ℤ) :
    poissonIntegralABCoeff α β f m =
      if 0 ≤ m then
        poissonNormConst α β * ((ascPochhammer ℂ m.natAbs).eval (α + 1) / (m.natAbs ! : ℂ)) *
          circleFourierCoeff f m
      else
        poissonNormConst α β * ((ascPochhammer ℂ m.natAbs).eval (β + 1) / (m.natAbs ! : ℂ)) *
          circleFourierCoeff f m := by rfl

/-- Evaluation of `poissonIntegralABCoeff` at nonnegative integer indices. -/
@[simp]
lemma poissonIntegralABCoeff_nat (α β : ℂ) (f : ℂ → ℂ) (m : ℕ) :
    poissonIntegralABCoeff α β f (m : ℤ) =
      poissonNormConst α β * ((ascPochhammer ℂ m).eval (α + 1) / (m ! : ℂ)) *
        circleFourierCoeff f (m : ℤ) := by
  rw [poissonIntegralABCoeff_def,
    ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg m) h, Int.natAbs_natCast]

/-- Evaluation of `poissonIntegralABCoeff` at strictly negative integer indices. -/
@[simp]
lemma poissonIntegralABCoeff_neg (α β : ℂ) (f : ℂ → ℂ) {m : ℕ} (hm : 1 ≤ m) :
    poissonIntegralABCoeff α β f (-(m : ℤ)) =
      poissonNormConst α β * ((ascPochhammer ℂ m).eval (β + 1) / (m ! : ℂ)) *
        circleFourierCoeff f (-(m : ℤ)) := by
  rw [poissonIntegralABCoeff_def, ite_eq_right_iff.mpr (by omega), Int.natAbs_neg,
    Int.natAbs_natCast]

/-- For $f \in L^1(\mathbb{T})$, the Poisson-type integral $K_{\alpha,\beta}[f]$ agrees on the
open unit disk with the bilateral series `abSeries α β (poissonIntegralABCoeff α β f)`. -/
theorem poissonIntegralAB_eqOn_abSeries (α β : ℂ) {f : ℂ → ℂ} (hf : MemCircleLp f 1) :
    Set.EqOn (poissonIntegralAB α β f) (abSeries α β (poissonIntegralABCoeff α β f))
      (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  rw [poissonIntegralAB_eq_tsum_add_tsum α β hf (mem_ball_zero_iff.mp hz), abSeries_def]
  congr 1
  · exact tsum_congr fun m ↦ by rw [poissonIntegralABCoeff_nat, abModePos_def]; ring
  · refine tsum_congr fun m ↦ ?_
    rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by push_cast; rfl,
      poissonIntegralABCoeff_neg α β f (Nat.succ_le_succ (Nat.zero_le m)), abModeNeg_def]
    push_cast; ring

private lemma summable_norm_ascPochhammer_div_factorial_mul_pow (a : ℂ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Summable (fun m : ℕ ↦ ‖(ascPochhammer ℂ m).eval a / (m ! : ℂ)‖ * r ^ m) := by
  have hmem : (r : ℂ) ∈ Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ a 1 1).radius :=
    Metric.eball_subset_eball (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a 1 1) <| by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg hr0]
      exact ENNReal.ofReal_lt_one.mpr hr1
  refine ((ordinaryHypergeometricSeries ℂ a 1 1).summable_norm_apply hmem).congr fun m ↦ ?_
  simp only [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, ascPochhammer_eval_one]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
  congr 1; congr 1; field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero]

/-- For $f \in L^1(\mathbb{T})$, the Poisson-type integral series coefficients
`poissonIntegralABCoeff α β f` satisfy `HasUnitConvergenceRadius`. -/
theorem hasUnitConvergenceRadius_poissonIntegralABCoeff (α β : ℂ) {f : ℂ → ℂ}
    (hf : MemCircleLp f 1) : HasUnitConvergenceRadius (poissonIntegralABCoeff α β f) := by
  rw [hasUnitConvergenceRadius_iff_forall_lt_one]
  intro r hr0 hr1
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((summable_norm_ascPochhammer_div_factorial_mul_pow (α + 1) hr0.le hr1).mul_left
        (‖poissonNormConst α β‖ * circleLpNorm f 1)),
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((summable_norm_ascPochhammer_div_factorial_mul_pow (β + 1) hr0.le hr1).mul_left
        (‖poissonNormConst α β‖ * circleLpNorm f 1))⟩
  · rw [poissonIntegralABCoeff_nat, norm_mul, norm_mul]
    calc _ ≤ ‖poissonNormConst α β‖ * ‖(ascPochhammer ℂ m).eval (α + 1) / (m ! : ℂ)‖ *
          circleLpNorm f 1 * r ^ m := by gcongr; exact norm_circleFourierCoeff_le hf (m : ℤ)
      _ = _ := by ring
  · cases m with
    | zero =>
      have h0 := poissonIntegralABCoeff_nat α β f 0
      simp only [Nat.cast_zero, neg_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
        div_one, ascPochhammer_zero, Polynomial.eval_one, norm_one] at h0 ⊢
      rw [h0, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_circleFourierCoeff_le hf 0) (norm_nonneg _)
    | succ m =>
      rw [poissonIntegralABCoeff_neg α β f (Nat.succ_le_succ (Nat.zero_le m)), norm_mul, norm_mul]
      calc _ ≤ ‖poissonNormConst α β‖ *
            ‖(ascPochhammer ℂ (m + 1)).eval (β + 1) / ((m + 1)! : ℂ)‖ *
            circleLpNorm f 1 * r ^ (m + 1) := by
              gcongr; exact norm_circleFourierCoeff_le hf (-((m + 1 : ℕ) : ℤ))
        _ = _ := by ring

/-- Any convergent bilateral series agreeing with $K_{\alpha,\beta}[f]$ ($f \in L^1(\mathbb{T})$)
on the open unit disk must have coefficient sequence equal to `poissonIntegralABCoeff α β f`. -/
theorem abSeries_coeff_eq_poissonIntegralABCoeff {α β : ℂ} {f : ℂ → ℂ} (hf : MemCircleLp f 1)
    {c : ℤ → ℂ} (hc : HasUnitConvergenceRadius c)
    (heq : Set.EqOn (poissonIntegralAB α β f) (abSeries α β c) (Metric.ball (0 : ℂ) 1)) :
    c = poissonIntegralABCoeff α β f :=
  eq_of_abSeries_eqOn_ball hc (hasUnitConvergenceRadius_poissonIntegralABCoeff α β hf)
    (heq.symm.trans (poissonIntegralAB_eqOn_abSeries α β hf))

end PoissonSeriesCoefficients

/-! ### 5. Radial Mode Boundary Limits and Full Dirichlet Uniqueness -/

section DirichletUniqueness

/-- Radial boundary limit at `1⁻` of the positive-frequency hypergeometric radial mode
`radialModePos α β m` when `Re(α + β) > -1`. -/
theorem tendsto_radialModePos_one_left {α β : ℂ} (hre : -1 < (α + β).re) (m : ℕ) :
    Filter.Tendsto (radialModePos α β m) (nhdsWithin 1 (Set.Iio 1))
      (𝓝 (Complex.Gamma (m + 1) * Complex.Gamma (α + β + 1) /
        (Complex.Gamma (m + 1 + α) * Complex.Gamma (β + 1)))) := by
  have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin 1 (Set.Iio 1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using ((continuous_pow 2 : Continuous fun r : ℝ ↦ r ^ 2).tendsto 1).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      change r ^ 2 < 1; nlinarith [hr.1, hr.2]
  have hc : ∀ n : ℕ, ((m : ℂ) + 1) + (n : ℂ) ≠ 0 := fun n ↦ by
    rw [show ((m : ℂ) + 1) + (n : ℂ) = ((m + 1 + n : ℕ) : ℂ) by push_cast; ring, Nat.cast_ne_zero]
    omega
  have hcab : 0 < (((m : ℂ) + 1) - (-α) - ((m : ℂ) - β)).re := by
    rw [show ((m : ℂ) + 1) - (-α) - ((m : ℂ) - β) = α + β + 1 by ring,
      Complex.add_re, Complex.one_re]; linarith
  have hF := (tendsto_ordinaryHypergeometric_ofReal_one_left (a := -α) (b := (m : ℂ) - β)
    (c := (m : ℂ) + 1) hc hcab).comp hsq
  rw [show ((m : ℂ) + 1) - (-α) - ((m : ℂ) - β) = α + β + 1 by ring,
    show ((m : ℂ) + 1) - (-α) = (m : ℂ) + 1 + α by ring,
    show ((m : ℂ) + 1) - ((m : ℂ) - β) = β + 1 by ring] at hF
  have hpow : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ m) (nhdsWithin 1 (Set.Iio 1)) (𝓝 (1 : ℂ)) := by
    simpa using ((Complex.continuous_ofReal.tendsto (1 : ℝ)).pow m).mono_left nhdsWithin_le_nhds
  simpa only [one_mul] using (hpow.mul hF).congr fun r ↦ (radialModePos_def α β m r).symm

/-- Radial boundary limit at `1⁻` of the negative-frequency hypergeometric radial mode
`radialModeNeg α β m` when `Re(α + β) > -1`. -/
theorem tendsto_radialModeNeg_one_left {α β : ℂ} (hre : -1 < (α + β).re) (m : ℕ) :
    Filter.Tendsto (radialModeNeg α β m) (nhdsWithin 1 (Set.Iio 1))
      (𝓝 (Complex.Gamma (m + 1) * Complex.Gamma (α + β + 1) /
        (Complex.Gamma (m + 1 + β) * Complex.Gamma (α + 1)))) := by
  have h := tendsto_radialModePos_one_left (α := β) (β := α) (by simpa [add_comm] using hre) m
  simpa only [add_comm β α] using h.congr fun r ↦ (radialModeNeg_eq_radialModePos α β m r).symm

private lemma tendsto_angFourierCoeff_of_tendstoUniformlyOnCircle {w f : ℂ → ℂ}
    (hw : ContinuousOn w (Metric.ball (0 : ℂ) 1)) (hf : ContinuousOn f (Metric.sphere (0 : ℂ) 1))
    (hunif : TendstoUniformlyOnCircle w f) (k : ℤ) :
    Filter.Tendsto (angFourierCoeff w k) (nhdsWithin 1 (Set.Iio 1))
      (𝓝 (circleFourierCoeff f k)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := (tendstoUniformlyOnCircle_iff_forall_lt w f).mp hunif (ε / 2)
    (half_pos hε)
  have hf_int : IntervalIntegrable (fun θ : ℝ ↦
      Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) * f (Complex.exp ((θ : ℂ) * Complex.I)))
      volume 0 (2 * Real.pi) :=
    ((continuous_fourierChar k).mul (hf.comp_continuous
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
      fun _ ↦ by simp)).intervalIntegrable _ _
  filter_upwards [Ico_mem_nhdsLT (max_lt hδ zero_lt_one)] with r hr
  have hw_int : IntervalIntegrable (fun θ : ℝ ↦
      Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
        w ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) volume 0 (2 * Real.pi) :=
    ((continuous_fourierChar k).mul (hw.comp_continuous (continuous_mul_exp r)
      (mem_ball_mul_exp (le_trans (le_max_right δ 0) hr.1) hr.2))).intervalIntegrable _ _
  rw [dist_eq_norm, angFourierCoeff_def, circleFourierCoeff_def, ← smul_sub,
    ← intervalIntegral.integral_sub hw_int hf_int,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := 2 * Real.pi) (C := ε / 2) (f := fun θ : ℝ ↦
      Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
        w ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
      Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) * f (Complex.exp ((θ : ℂ) * Complex.I)))
    fun θ _ ↦ by
      rw [← mul_sub, norm_mul, norm_exp_neg_int_mul_I k θ, one_mul]
      exact (hbound r ⟨le_trans (le_max_left δ 0) hr.1, hr.2⟩ θ).le
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * Real.pi, _‖
      ≤ (2 * Real.pi)⁻¹ * ((ε / 2) * |2 * Real.pi - 0|) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = ε / 2 := by rw [sub_zero, abs_of_pos Real.two_pi_pos]; field_simp [Real.two_pi_pos.ne']
    _ < ε := half_lt_self hε

private lemma ascPochhammer_eval_mul_Gamma (z : ℂ) (m : ℕ) (hz : ∀ k : ℕ, z ≠ -(k : ℂ)) :
    (ascPochhammer ℂ m).eval z * Complex.Gamma z = Complex.Gamma (z + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, mul_right_comm, ih, mul_comm (Complex.Gamma _),
      ← Complex.Gamma_add_one _ (fun h ↦ hz m (eq_neg_of_add_eq_zero_left h))]
    congr 1; push_cast; ring

private lemma gamma_mode_cancel {α β : ℂ} (hα : ∀ n : ℕ, α ≠ -(n + 1 : ℂ))
    (hβ : ∀ n : ℕ, β ≠ -(n + 1 : ℂ)) (hre : -1 < (α + β).re) (m : ℕ) :
    poissonNormConst α β * ((ascPochhammer ℂ m).eval (α + 1) / (m ! : ℂ)) *
      (Complex.Gamma (m + 1) * Complex.Gamma (α + β + 1) /
        (Complex.Gamma (m + 1 + α) * Complex.Gamma (β + 1))) = 1 := by
  have hα_ne : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := fun k hk ↦
    hα k (by rw [show α = (α + 1) - 1 by ring, hk]; ring)
  have hΓα : Complex.Gamma (α + 1) ≠ 0 := Complex.Gamma_ne_zero fun k hk ↦ hα_ne k hk
  have hΓβ : Complex.Gamma (β + 1) ≠ 0 := Complex.Gamma_ne_zero fun k hk ↦
    hβ k (by rw [show β = (β + 1) - 1 by ring, hk]; ring)
  have hΓαβ : Complex.Gamma (α + β + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re] at hre ⊢; linarith)
  have hΓmα : Complex.Gamma (m + 1 + α) ≠ 0 := Complex.Gamma_ne_zero fun k hk ↦ hα (m + k) (by
    rw [show α = ((m : ℂ) + 1 + α) - (m : ℂ) - 1 by ring, hk]; push_cast; ring)
  have hpoch : Complex.Gamma (m + 1 + α) =
      (ascPochhammer ℂ m).eval (α + 1) * Complex.Gamma (α + 1) := by
    rw [show (m : ℂ) + 1 + α = (α + 1) + (m : ℂ) by ring]
    exact (ascPochhammer_eval_mul_Gamma (α + 1) m hα_ne).symm
  rw [poissonNormConst_def, Complex.Gamma_nat_eq_factorial m, hpoch]
  field_simp [hΓα, hΓβ, hΓαβ, left_ne_zero_of_mul (hpoch ▸ hΓmα),
    Nat.cast_ne_zero.mpr m.factorial_ne_zero]

/-- Complete uniqueness and Poisson-type integral representation for the $(\alpha,\beta)$-harmonic
Dirichlet problem on the unit disk: when $\alpha, \beta \in \mathbb{C} \setminus \mathbb{Z}^-$,
$\mathrm{Re}(\alpha + \beta) > -1$, and $f \in C(\mathbb{T})$, a function $w$ solves the
$(\alpha,\beta)$-harmonic Dirichlet problem with boundary data $f$ if and only if $w$ agrees on
the open unit disk with $K_{\alpha,\beta}[f]$. -/
theorem solvesAlphaBetaDirichlet_iff_poissonIntegralAB {α β : ℂ}
    (hα : ∀ n : ℕ, α ≠ -(n + 1 : ℂ)) (hβ : ∀ n : ℕ, β ≠ -(n + 1 : ℂ))
    (hre : -1 < (α + β).re) {w f : ℂ → ℂ} (hf : ContinuousOn f (Metric.sphere (0 : ℂ) 1)) :
    SolvesAlphaBetaDirichlet α β w f ↔
      Set.EqOn w (poissonIntegralAB α β f) (Metric.ball (0 : ℂ) 1) := by
  constructor
  · intro hw
    obtain ⟨c, hc, heq_c⟩ :=
      (isAlphaBetaHarmonic_iff_exists_abSeries α β w).mp hw.isAlphaBetaHarmonic
    have hc_eq : c = poissonIntegralABCoeff α β f := funext fun k ↦ by
      have hlim_w := tendsto_angFourierCoeff_of_tendstoUniformlyOnCircle
        hw.isAlphaBetaHarmonic.continuousOn hf hw.tendstoUniformlyOnCircle k
      rcases le_or_gt 0 k with hk | hk
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
        have hEq := tendsto_nhds_unique
          (((tendsto_radialModePos_one_left hre m).const_mul (c (m : ℤ))).congr' <| by
            filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
            rw [angFourierCoeff_congr_ball heq_c (m : ℤ) hr,
              angFourierCoeff_abSeries_nat α β hc m hr]) hlim_w
        rw [poissonIntegralABCoeff_nat, ← hEq]
        linear_combination -c (m : ℤ) * gamma_mode_cancel hα hβ hre m
      · have hm : 1 ≤ k.natAbs := by omega
        rw [show k = -(k.natAbs : ℤ) by omega] at hlim_w ⊢
        have hEq := tendsto_nhds_unique
          (((tendsto_radialModeNeg_one_left hre k.natAbs).const_mul
            (c (-(k.natAbs : ℤ)))).congr' <| by
            filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
            rw [angFourierCoeff_congr_ball heq_c (-(k.natAbs : ℤ)) hr,
              angFourierCoeff_abSeries_neg α β hc hm hr]) hlim_w
        have hcancel := gamma_mode_cancel hβ hα (by simpa [add_comm] using hre) k.natAbs
        rw [show poissonNormConst β α = poissonNormConst α β by
          rw [poissonNormConst_def, poissonNormConst_def, mul_comm (Complex.Gamma (β + 1)),
            add_comm β α], add_comm β α] at hcancel
        rw [poissonIntegralABCoeff_neg α β f hm, ← hEq]
        linear_combination -c (-(k.natAbs : ℤ)) * hcancel
    rw [hc_eq] at heq_c
    exact heq_c.trans
      (poissonIntegralAB_eqOn_abSeries α β (MemCircleLp.continuousOn_sphere hf 1)).symm
  · intro heq
    have hP := poissonIntegralAB_solvesAlphaBetaDirichlet hα hβ hre hf
    rw [solvesAlphaBetaDirichlet_iff]
    refine ⟨isAlphaBetaHarmonic_congr_ball heq.symm hP.isAlphaBetaHarmonic, hf, ?_⟩
    rw [tendstoUniformlyOnCircle_iff_forall_lt]; intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := (tendstoUniformlyOnCircle_iff_forall_lt _ f).mp
      hP.tendstoUniformlyOnCircle ε hε
    exact ⟨max δ 0, max_lt hδ zero_lt_one, fun r hr θ ↦ by
      rw [heq (mem_ball_mul_exp (le_trans (le_max_right δ 0) hr.1) hr.2 θ)]
      exact hbound r ⟨le_trans (le_max_left δ 0) hr.1, hr.2⟩ θ⟩

end DirichletUniqueness

/-! ### 6. Bridge to Mathlib's Classical `poissonKernel` -/

section ClassicalPoissonBridge

/-- At $(\alpha, \beta) = (0, 0)$, the $(\alpha,\beta)$-harmonic Poisson-type integral coincides
with the circular average against Mathlib's classical `poissonKernel`. -/
theorem poissonIntegralAB_zero_zero_eq_circleAverage_poissonKernel {f : ℂ → ℂ} {z : ℂ}
    (hz : ‖z‖ < 1) :
    poissonIntegralAB 0 0 f z =
      Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ • f ζ) 0 1 := by
  rw [poissonIntegralAB_def, Real.circleAverage_def]
  refine congrArg ((2 * Real.pi)⁻¹ • ·) (intervalIntegral.integral_congr fun t _ ↦ ?_)
  rw [show circleMap 0 1 t = exp ((t : ℂ) * I) by simp [circleMap], real_smul]; congr 1
  have hnorm_prod : ‖z * exp (-(t : ℂ) * I)‖ = ‖z‖ := by
    rw [norm_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
  have hnorm_eq : ‖1 - z * exp (-(t : ℂ) * I)‖ = ‖exp ((t : ℂ) * I) - z‖ := by
    have h := congrArg norm (show exp ((t : ℂ) * I) * (1 - z * exp (-(t : ℂ) * I)) =
        exp ((t : ℂ) * I) - z by rw [mul_sub, mul_one, mul_left_comm, ← exp_add]; simp)
    rwa [norm_mul, norm_exp_ofReal_mul_I, one_mul] at h
  rw [poissonKernelAB_def, show poissonNormConst 0 0 = 1 by simp [poissonNormConst_def], one_mul,
    uKernel_eq_of_eq_of_im_zero rfl zero_im (hnorm_prod.trans_lt hz),
    hnorm_prod, hnorm_eq, poissonKernel_def]
  simp only [add_zero, zero_re, zero_add, Real.rpow_one, Real.rpow_two,
    sub_zero, norm_exp_ofReal_mul_I, one_pow]

end ClassicalPoissonBridge

end Papers.arxiv_2603_11449

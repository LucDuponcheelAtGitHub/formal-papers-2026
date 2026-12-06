module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyush Kumar Jha, R. Thangadurai, "On
   Lehmer's Problem", arXiv:2610.33631, https://arxiv.org/abs/2610.33631. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.TorusBilu
public import PaperLib.NumberTheory.Equidistribution.TorusQuantitative
public import PaperLib.NumberTheory.Height.CongruenceMahler
public import PaperLib.NumberTheory.Height.Voutier
public import Papers.arxiv_2610_33631.BlaschkeCyclotomic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.NumberTheory.Height.ScalarSum
import TauCeti.NumberTheory.NumberField.AdjoinPair
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Preliminaries on Resultants, Equidistribution Pillars, and Small-Mahler Sequences

This module formalizes the polynomial-norm, resultant–Mahler, weighted-logarithm, height, and
Galois-orbit equidistribution preliminaries from Section 2 of Piyush Kumar Jha and R. Thangadurai,
"On Lehmer's Problem" (`arXiv:2610.33631v1`), culminating in Theorem 2.6 on degree divergence and
one- and two-dimensional equidistribution for infinite subsets $\mathscr{S} \subseteq \mathscr{P}$
with $\inf_{P \in \mathscr{S}} M(P) = 1$.

## Main declarations

* `Papers.arxiv_2610_33631.length_pow_rpow_tendsto_circleSupNorm`:
  Lemma 2.1, $\lim_{k \to \infty} L(F^k)^{1 / k} = \|F\|_\infty$ for nonzero $F \in \mathbb{C}[X]$.
* `Papers.arxiv_2610_33631.norm_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow_int`,
  `Papers.arxiv_2610_33631.abs_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow_int`:
  Lemma 2.2, $|\mathrm{Res}(Q, H)| \le \|H\|_\infty^{\deg Q} M(Q)^{\deg H}$ for monic
  $Q \in \mathbb{Z}[X]$ and $H \in \mathbb{C}[X]$ (or $H \in \mathbb{Z}[X]$).
* `Papers.arxiv_2610_33631.weighted_prod_one_sub_pow_le`,
  `Papers.arxiv_2610_33631.weighted_log_one_sub_pow_le`:
  Lemma 2.5, Silverman's Fejér-weighted trigonometric product and logarithmic bounds on the closed
  unit disk $|z| \le 1$.
* `Papers.arxiv_2610_33631.bilu_torus_equidistribution`,
  `Papers.arxiv_2610_33631.bilu_one_dim_equidistribution`,
  `Papers.arxiv_2610_33631.dandrea_narvaez_sombra_equidistribution`,
  `Papers.arxiv_2610_33631.voutier_mahler_lower_bound`,
  `Papers.arxiv_2610_33631.borwein_congruence_bound`,
  `Papers.arxiv_2610_33631.silverman_congruence_bound`:
  Section 2 equidistribution and Mahler-measure pillars (Theorem 2.1, Equation (2.4), Theorem 2.2,
  Theorem 2.3, Theorem 2.4, and Theorem 2.5).
* `Papers.arxiv_2610_33631.exp_neg_log_mahlerMeasure_le_norm_of_mem_classP`,
  `Papers.arxiv_2610_33631.absLogHeight₁_eq_log_mahlerMeasure_div_of_mem_classP`,
  `Papers.arxiv_2610_33631.torusLogHeight_pair_pow_eq_of_mem_classP`,
  `Papers.arxiv_2610_33631.torusLogHeight_pair_pow_le_of_mem_classP`,
  `Papers.arxiv_2610_33631.tendsto_natDegree_atTop_of_mem_classP`,
  `Papers.arxiv_2610_33631.exists_small_mahler_seq_with_tendsto`,
  `Papers.arxiv_2610_33631.small_mahler_equidistribution`:
  annular conjugate bounds, scalar and two-dimensional Weil height identities, Northcott degree
  divergence, and Theorem 2.6.

## Source correspondence

* `Piyush-Thanga-corrected.tex`, Lemma 2.1 (lines 263–266):
  `length_pow_rpow_tendsto_circleSupNorm`.
* `Piyush-Thanga-corrected.tex`, Lemma 2.2 (lines 288–302):
  `norm_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow_int`,
  `abs_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow_int`.
* `Piyush-Thanga-corrected.tex`, Lemma 2.5 (lines 439–444):
  `weighted_prod_one_sub_pow_le`, `weighted_log_one_sub_pow_le`.
* `Piyush-Thanga-corrected.tex`, Theorems 2.1–2.5 and Equation (2.4) (lines 448–507):
  `bilu_torus_equidistribution`, `bilu_one_dim_equidistribution`,
  `dandrea_narvaez_sombra_equidistribution`, `voutier_mahler_lower_bound`,
  `borwein_congruence_bound`, `silverman_congruence_bound`.
* `Piyush-Thanga-corrected.tex`, Theorem 2.6 (lines 525–586):
  `exp_neg_log_mahlerMeasure_le_norm_of_mem_classP`,
  `absLogHeight₁_eq_log_mahlerMeasure_div_of_mem_classP`,
  `torusLogHeight_pair_pow_eq_of_mem_classP`, `torusLogHeight_pair_pow_le_of_mem_classP`,
  `tendsto_natDegree_atTop_of_mem_classP`, `exists_small_mahler_seq_with_tendsto`,
  `small_mahler_equidistribution`.

## Formalization notes

In `weighted_log_one_sub_pow_le` (Lemma 2.5), the explicit hypothesis
`∀ j ∈ Finset.Icc 1 J, z ^ j ≠ 1` excludes $\log 0$ points (where Lean totalizes `Real.log 0 = 0`
instead of $-\infty$); the unguarded multiplicative form `weighted_prod_one_sub_pow_le` holds
unconditionally for all $|z| \le 1$.
-/

public section

namespace Papers.arxiv_2610_33631

open Filter MeasureTheory NumberField Polynomial

/-! ### Part 1: Length limit, resultant–Mahler inequality, and Silverman's disk bound -/

/-- **Lemma 2.1**: for every nonzero polynomial
$F \in \mathbb{C}[X]$, $\lim_{k \to \infty} L(F^k)^{1 / k} = \|F\|_\infty$. -/
theorem length_pow_rpow_tendsto_circleSupNorm {F : ℂ[X]} (hF : F ≠ 0) :
    Tendsto (fun k : ℕ ↦ (F ^ k).l1Norm ^ ((k : ℝ)⁻¹)) atTop (nhds F.circleSupNorm) :=
  Polynomial.tendsto_l1Norm_pow_rpow_inv hF

/-- **Lemma 2.2**: for a monic polynomial $Q \in \mathbb{Z}[X]$
of degree $n$ and any $H \in \mathbb{C}[X]$ of degree $h$,
$|\mathrm{Res}(Q, H)| \le \|H\|_\infty^n M(Q)^h$. -/
theorem norm_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow_int {Q : ℤ[X]} (hQ : Q.Monic)
    (H : ℂ[X]) :
    ‖(Q.map (Int.castRingHom ℂ)).resultant H‖ ≤
      H.circleSupNorm ^ Q.natDegree *
        ((Q.map (Int.castRingHom ℂ)).mahlerMeasure) ^ H.natDegree :=
  Polynomial.norm_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow hQ H

/-- Integer-polynomial specialization of Lemma 2.2: for monic
$Q \in \mathbb{Z}[X]$ and any $H \in \mathbb{Z}[X]$,
$|\mathrm{Res}(Q, H)| \le \|H\|_\infty^{\deg Q} M(Q)^{\deg H}$. -/
theorem abs_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow_int {Q H : ℤ[X]} (hQ : Q.Monic) :
    |(Q.resultant H : ℝ)| ≤
      (H.map (Int.castRingHom ℂ)).circleSupNorm ^ Q.natDegree *
        ((Q.map (Int.castRingHom ℂ)).mahlerMeasure) ^ H.natDegree := by
  let φ : ℤ →+* ℂ := Int.castRingHom ℂ
  have hdegQ : (Q.map φ).natDegree = Q.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int φ) Q
  have hdegH : (H.map φ).natDegree = H.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int φ) H
  have hres := norm_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow_int hQ (H.map φ)
  rw [resultant_map_of_natDegree_eq φ hdegQ hdegH, Int.coe_castRingHom, Complex.norm_intCast,
    hdegH] at hres
  exact hres

/-- Unguarded multiplicative form of Lemma 2.5 valid for every
$z \in \mathbb{C}$ with $|z| \le 1$ (including roots of unity):
$\prod_{j = 1}^J |1 - z^j|^{J + 1 - j} \le (J + 1)^{(J + 1) / 2}$. -/
theorem weighted_prod_one_sub_pow_le {J : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∏ j ∈ Finset.Icc 1 J, ‖1 - z ^ j‖ ^ (J + 1 - j) ≤ ((J : ℝ) + 1) ^ (((J : ℝ) + 1) / 2) :=
  Polynomial.prod_norm_one_sub_pow_le hz

/-- **Lemma 2.5**: for every integer $J \ge 1$ and $z \in \mathbb{C}$ with
$|z| \le 1$ and $z^j \neq 1$ ($1 \le j \le J$),
$$\sum_{j = 1}^J \left(1 - \frac{j}{J + 1}\right) \log |1 - z^j| \le
  \frac{1}{2} \log\left(\frac{J}{2} + 1\right) + \frac{1}{2}.$$ -/
theorem weighted_log_one_sub_pow_le {J : ℕ} (hJ : 1 ≤ J) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hz1 : ∀ j ∈ Finset.Icc 1 J, z ^ j ≠ 1) :
    ∑ j ∈ Finset.Icc 1 J, (1 - (j : ℝ) / ((J : ℝ) + 1)) * Real.log ‖1 - z ^ j‖ ≤
      (1 / 2 : ℝ) * Real.log ((J : ℝ) / 2 + 1) + 1 / 2 := by
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hJ1_pos : (0 : ℝ) < (J : ℝ) + 1 := by linarith
  have hprod_pos : 0 < ∏ j ∈ Finset.Icc 1 J, ‖1 - z ^ j‖ ^ (J + 1 - j) :=
    Finset.prod_pos fun j hj ↦ pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz1 j hj).symm)) _
  have hlog_le := Real.log_le_log hprod_pos (weighted_prod_one_sub_pow_le hz)
  have hlhs : Real.log (∏ j ∈ Finset.Icc 1 J, ‖1 - z ^ j‖ ^ (J + 1 - j)) =
      ∑ j ∈ Finset.Icc 1 J, ((J + 1 - j : ℕ) : ℝ) * Real.log ‖1 - z ^ j‖ := by
    rw [Real.log_prod fun j hj ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (hz1 j hj).symm))]
    exact Finset.sum_congr rfl fun j _ ↦ Real.log_pow _ _
  rw [hlhs, Real.log_rpow hJ1_pos] at hlog_le
  have hdiv : ∑ j ∈ Finset.Icc 1 J, (1 - (j : ℝ) / ((J : ℝ) + 1)) * Real.log ‖1 - z ^ j‖ ≤
      (1 / 2 : ℝ) * Real.log ((J : ℝ) + 1) := by
    have heq_sum :
        ∑ j ∈ Finset.Icc 1 J, (1 - (j : ℝ) / ((J : ℝ) + 1)) * Real.log ‖1 - z ^ j‖ =
          (∑ j ∈ Finset.Icc 1 J, ((J + 1 - j : ℕ) : ℝ) * Real.log ‖1 - z ^ j‖) /
            ((J : ℝ) + 1) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      field_simp [hJ1_pos.ne']
    rw [heq_sum, div_le_iff₀ hJ1_pos]
    linarith
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp_bound : (J : ℝ) + 1 ≤ ((J : ℝ) / 2 + 1) * Real.exp 1 := by nlinarith
  have hlog_bound : Real.log ((J : ℝ) + 1) ≤ Real.log ((J : ℝ) / 2 + 1) + 1 :=
    (Real.log_le_log hJ1_pos hexp_bound).trans_eq
      (by rw [Real.log_mul (by linarith) (Real.exp_pos 1).ne', Real.log_exp])
  linarith

/-! ### Part 2: Section 2 equidistribution and Mahler-measure pillars -/

/-- Change of variables identifying the Haar integral on `UnitAddCircle` with the normalized
angular integral $\frac{1}{2 \pi} \int_0^{2 \pi} \varphi(e^{i t}) \, dt$. -/
theorem integral_unitAddCircle_eq_circle_intervalIntegral (φ : ℂ → ℝ) :
    (∫ θ : UnitAddCircle, φ (fourier 1 θ)) =
      (2 * Real.pi)⁻¹ * ∫ t in (0)..(2 * Real.pi), φ (Complex.exp (Complex.I * t)) := by
  have hpre := AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0
    (fun θ : UnitAddCircle ↦ φ (fourier 1 θ))
  rw [zero_add] at hpre
  rw [← hpre]
  have hint_eq : (∫ s in (0 : ℝ)..1, φ (fourier 1 (s : UnitAddCircle))) =
      ∫ s in (0 : ℝ)..1, φ (Complex.exp (Complex.I * ((2 * Real.pi * s : ℝ) : ℂ))) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    congr 1
    simp only [fourier_coe_apply, Complex.ofReal_one, div_one]
    congr 1
    push_cast
    ring
  rw [hint_eq]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ φ (Complex.exp (Complex.I * (t : ℂ))))
    (a := (0 : ℝ)) (b := 1) (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  exact hcomp

/-- **Theorem 2.1** (Y. Bilu, 1997): for a strict sequence $(\xi_n)$ in
$(\overline{\mathbb{Q}}^\times)^\iota$ with $h(\xi_n) \to 0$, the uniform probability measures on
the Galois orbits of $\xi_n$ converge weakly to normalized Haar measure on $(S^1)^\iota$. -/
theorem bilu_torus_equidistribution {ι : Type*} [Fintype ι] {ξ : ℕ → ι → ℂ}
    (hstrict : TorusEquidistribution.IsStrictTorusSeq ξ)
    (hheight : Tendsto (fun n ↦ TorusEquidistribution.torusLogHeight (ξ n)) atTop (nhds 0))
    {φ : (ι → ℂ) → ℝ} (hcont : Continuous φ) (hsupp : HasCompactSupport φ) :
    Tendsto
      (fun n ↦ ∫ z, φ z ∂(TorusEquidistribution.galoisOrbitMeasure (ξ n)))
      atTop
      (nhds (∫ z, φ z ∂(TorusEquidistribution.torusHaarMeasure ι))) :=
  TorusEquidistribution.bilu_equidistribution_measure hstrict hheight hcont hsupp

/-- One-dimensional Equation (2.4) following Theorem 2.1 (Y. Bilu, 1997): for a
strict sequence $(\xi_n)$ in $\overline{\mathbb{Q}}^\times$ with $h(\xi_n) \to 0$ and any
compactly supported continuous $\varphi : \mathbb{C} \to \mathbb{R}$,
$\frac{1}{d_n} \sum_{P_n(\alpha) = 0} \varphi(\alpha) \to
\frac{1}{2 \pi} \int_0^{2 \pi} \varphi(e^{i t}) \, dt$. -/
theorem bilu_one_dim_equidistribution {ξ : ℕ → ℂ}
    (hstrict : TorusEquidistribution.IsStrictTorusSeq (fun n (_ : Fin 1) ↦ ξ n))
    (hheight : Tendsto (fun n ↦ absLogHeight₁ (ξ n)) atTop (nhds 0))
    {φ : ℂ → ℝ} (hcont : Continuous φ) (hsupp : HasCompactSupport φ) :
    Tendsto
      (fun n ↦ ((minpoly ℚ (ξ n)).natDegree : ℝ)⁻¹ *
        ∑ α ∈ ((minpoly ℚ (ξ n)).aroots ℂ).toFinset, φ α)
      atTop
      (nhds ((2 * Real.pi)⁻¹ * ∫ t in (0)..(2 * Real.pi), φ (Complex.exp (Complex.I * t)))) := by
  let Φ : (Fin 1 → ℂ) → ℝ := φ ∘ Homeomorph.funUnique (Fin 1) ℂ
  have hheight' :
      Tendsto (fun n ↦ TorusEquidistribution.torusLogHeight (fun _ : Fin 1 ↦ ξ n))
        atTop (nhds 0) := by
    simpa only [TorusEquidistribution.torusLogHeight_fin_one] using hheight
  have hΦ_cont : Continuous Φ := hcont.comp (Homeomorph.funUnique (Fin 1) ℂ).continuous
  have hΦ_supp : HasCompactSupport Φ := hsupp.comp_homeomorph (Homeomorph.funUnique (Fin 1) ℂ)
  have hbilu := TorusEquidistribution.bilu_equidistribution hstrict hheight' hΦ_cont hΦ_supp
  rw [TorusEquidistribution.torusAverage_fin_one,
    show (fun θ : UnitAddCircle ↦ Φ (fun _ ↦ (fourier 1 θ : ℂ))) =
      fun θ : UnitAddCircle ↦ φ (fourier 1 θ) from rfl,
    integral_unitAddCircle_eq_circle_intervalIntegral] at hbilu
  refine hbilu.congr' (Eventually.of_forall fun n ↦ ?_)
  have halg : IsAlgebraic ℚ (ξ n) :=
    ((TorusEquidistribution.isAlgebraicTorusPoint_iff _).mp (hstrict.isAlgebraicTorusPoint n) 0).1
  rw [TorusEquidistribution.galoisOrbitAverage_fin_one halg Φ]
  rfl

/-- **Theorem 2.2** (C. D'Andrea, M. Narváez-Clauss, and M. Sombra, 2017):
quantitative one-dimensional Galois-orbit equidistribution on $\mathbb{C}^\times$ for observables
Lipschitz in logarithmic-polar coordinates with $C^2$ unit-circle profile. -/
theorem dandrea_narvaez_sombra_equidistribution {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) (hne : ξ ≠ 0)
    (hh : absLogHeight₁ ξ ≤ 1) {F : ℂ → ℝ} {L : ℝ}
    (hLip : TorusEquidistribution.IsLogPolarLipschitzWith L F)
    (hC2 : ContDiff ℝ 2 (TorusEquidistribution.circleAngularProfile F)) :
    |(((minpoly ℚ ξ).natDegree : ℝ)⁻¹ *
        ∑ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset, F β) -
      ∫ θ : UnitAddCircle, F (fourier 1 θ)| ≤
      (2 * L + 16 * TorusEquidistribution.angularDerivFourierL1 F) *
        Real.sqrt (4 * absLogHeight₁ ξ +
          64 * Real.log (((minpoly ℚ ξ).natDegree : ℝ) + 1) /
            ((minpoly ℚ ξ).natDegree : ℝ)) :=
  TorusEquidistribution.dandrea_narvaez_sombra_one_dim hξ hne hh hLip hC2

/-- **Theorem 2.3** (P. Voutier, 1996): if $\alpha \in \mathbb{C}$ is a nonzero
algebraic integer of degree $d \ge 2$ over $\mathbb{Q}$ that is not a root of unity, then
$$\frac{1}{4}\left(\frac{\log \log d}{\log d}\right)^3 < \log M(\alpha).$$ -/
theorem voutier_mahler_lower_bound {α : ℂ} (hα : IsIntegral ℤ α) (hα0 : α ≠ 0)
    (hd : 2 ≤ (minpoly ℚ α).natDegree) (hnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1) :
    (1 / 4 : ℝ) *
        (Real.log (Real.log ((minpoly ℚ α).natDegree : ℝ)) /
          Real.log ((minpoly ℚ α).natDegree : ℝ)) ^ 3 <
      Real.log (TauCeti.mahlerMeasure α) := by
  have hx : IsAlgebraic ℚ α := (hα.tower_top (R := ℤ) (A := ℚ)).isAlgebraic
  rw [← NumberField.voutierBound_def]
  rcases eq_or_lt_of_le hd with hd2 | hd3
  · rw [← hd2]
    have hm_ne_one : TauCeti.mahlerMeasure α ≠ 1 := by
      intro hm
      rcases (TauCeti.mahlerMeasure_eq_one_iff hx).mp hm with rfl | ⟨n, hn, hxn⟩
      · exact hα0 rfl
      · exact hnot n hn hxn
    have hm_gt_one : 1 < TauCeti.mahlerMeasure α :=
      lt_of_le_of_ne (TauCeti.one_le_mahlerMeasure α) hm_ne_one.symm
    exact NumberField.voutierBound_two_neg.trans (Real.log_pos hm_gt_one)
  · exact NumberField.voutier_log_mahlerMeasure_gt hx hd3 hnot

/-- Specialization of Theorem 2.3 (P. Voutier, 1996) to any polynomial $P \in \mathscr{P}$:
$\frac{1}{4} (\log \log d / \log d)^3 < \log M(P)$ where $d = \deg P$. -/
theorem voutier_mahler_lower_bound_of_mem_classP {P : ℤ[X]} (hP : P ∈ classP) :
    (1 / 4 : ℝ) *
        (Real.log (Real.log (P.natDegree : ℝ)) / Real.log (P.natDegree : ℝ)) ^ 3 <
      Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) := by
  have hnc := hasNoCyclotomicFactors_of_mem_classP hP
  rcases mem_classP_iff.mp hP with ⟨hm, hirr, -, -, hd⟩
  simpa only [NumberField.voutierBound_def] using
    NumberField.voutier_int_poly_log_mahlerMeasure_gt hm hirr hd
      (hasNoCyclotomicFactors_iff.mp hnc)

/-- **Theorem 2.4** (P. Borwein, E. Dobrowolski, and M. J. Mossinghoff, 2007):
if $m \ge 2$ and $P \in \mathbb{Z}[X]$ is monic of degree $d$ with no cyclotomic factors and
$P_j \equiv 1 \pmod m$ for all $0 \le j \le d$, then $\frac{d}{d + 1} c_m \le \log M(P)$. -/
theorem borwein_congruence_bound {m : ℕ} (hm : 2 ≤ m) {P : ℤ[X]} (hP : P.Monic)
    (hnocyc : HasNoCyclotomicFactors P)
    (hcong : ∀ j ≤ P.natDegree, P.coeff j ≡ 1 [ZMOD (m : ℤ)]) :
    ((P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1)) * Polynomial.borweinConst m ≤
      Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) :=
  Polynomial.borwein_dobrowolski_mossinghoff hm hP (hasNoCyclotomicFactors_iff.mp hnocyc) hcong

/-- **Theorem 2.5** (J. H. Silverman, 2012): for every $\varepsilon > 0$, there
exists $c_\varepsilon > 0$ such that whenever $m, n \ge 2$, $\varepsilon d \le n$, and
$P \in \mathbb{Z}[X]$ is monic of degree $d$ with no root-of-unity roots and divisible by
$1 + X + \dots + X^{n - 1}$ in $(\mathbb{Z} / m \mathbb{Z})[X]$, one has
$c_\varepsilon \log m \le \log M(P)$. -/
theorem silverman_congruence_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ {m d n : ℕ} {P : ℤ[X]},
      2 ≤ m → 2 ≤ n → ε * (d : ℝ) ≤ (n : ℝ) →
      P.Monic → P.natDegree = d →
      (∀ z ∈ P.aroots ℂ, ∀ k : ℕ, 0 < k → z ^ k ≠ 1) →
      (Polynomial.geomSeriesPoly n).map (Int.castRingHom (ZMod m)) ∣
        P.map (Int.castRingHom (ZMod m)) →
      c * Real.log (m : ℝ) ≤ Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) :=
  Polynomial.silverman_congruence_log_mahlerMeasure hε

/-! ### Part 3: Conjugate bounds, Weil heights, Northcott divergence, and Theorem 2.6 -/

/-- Every polynomial $P \in \mathscr{P}$ admits at least one complex root $\alpha \in
P.\mathrm{aroots}\,\mathbb{C}$. -/
theorem exists_mem_aroots_of_mem_classP {P : ℤ[X]} (hP : P ∈ classP) :
    ∃ α : ℂ, α ∈ P.aroots ℂ := by
  rcases mem_classP_iff.mp hP with ⟨hm, -, -, -, hd⟩
  have hdeg_ne : P.degree ≠ 0 := by
    rw [degree_eq_natDegree hm.ne_zero]
    exact_mod_cast (by omega : P.natDegree ≠ 0)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ P hdeg_ne
  exact ⟨α, mem_aroots.mpr ⟨hm.ne_zero, hα⟩⟩

/-- Every complex root $\beta$ of $P \in \mathscr{P}$ is a nonzero algebraic integer that is not a
root of unity, with primitive minimal polynomial $P$. -/
theorem root_properties_of_mem_classP {P : ℤ[X]} (hP : P ∈ classP) {β : ℂ}
    (hβ : β ∈ P.aroots ℂ) :
    IsIntegral ℤ β ∧ IsAlgebraic ℚ β ∧ β ≠ 0 ∧ (∀ k : ℕ, 0 < k → β ^ k ≠ 1) ∧
      TauCeti.primitiveMinpoly β = P ∧ (minpoly ℚ β).natDegree = P.natDegree ∧
      ((minpoly ℚ β).aroots ℂ).toFinset = (P.aroots ℂ).toFinset := by
  have hnc := hasNoCyclotomicFactors_of_mem_classP hP
  have hc0 := coeff_zero_eq_one_of_mem_classP hP
  rcases mem_classP_iff.mp hP with ⟨hm, hirr, -, -, -⟩
  have haeval : aeval β P = 0 := (mem_aroots.mp hβ).2
  have hint : IsIntegral ℤ β := ⟨P, hm, haeval⟩
  have halg : IsAlgebraic ℚ β := (hint.tower_top (R := ℤ) (A := ℚ)).isAlgebraic
  have hne : β ≠ 0 := by
    rintro rfl
    rw [aeval_def, eval₂_at_zero, map_eq_zero_iff _ (RingHom.injective_int _)] at haeval
    omega
  have hnoroot : ∀ k : ℕ, 0 < k → β ^ k ≠ 1 :=
    (hasNoCyclotomicFactors_iff_no_rootOfUnity hm).mp hnc β hβ
  have hprim : TauCeti.primitiveMinpoly β = P :=
    TauCeti.primitiveMinpoly_eq_of_irreducible hirr (by rw [hm.leadingCoeff]; exact one_pos)
      haeval
  have hdeg : (minpoly ℚ β).natDegree = P.natDegree := by
    rw [← TauCeti.natDegree_primitiveMinpoly β, hprim]
  have haroots : ((minpoly ℚ β).aroots ℂ).toFinset = (P.aroots ℂ).toFinset := by
    apply Finset.coe_inj.mp
    rw [← Polynomial.rootSet_def, ← Polynomial.rootSet_def, ← hprim,
      TauCeti.rootSet_primitiveMinpoly β ℂ]
  exact ⟨hint, halg, hne, hnoroot, hprim, hdeg, haroots⟩

private lemma norm_le_mahlerMeasure_of_mem_aroots {P : ℤ[X]} (hm : P.Monic) {β : ℂ}
    (hβ : β ∈ P.aroots ℂ) :
    ‖β‖ ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPc_mon : Pc.Monic := hm.map (Int.castRingHom ℂ)
  have hβ_roots : β ∈ Pc.roots := by simpa [aroots_def, Pc] using hβ
  have hm_eq : Pc.mahlerMeasure = (Pc.roots.map fun a ↦ max 1 ‖a‖).prod := by
    simp [Pc.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hPc_mon.leadingCoeff]
  rw [hm_eq]
  exact (le_max_right 1 ‖β‖).trans
    (Multiset.mem_le_prod_of_one_le (fun a ↦ le_max_left 1 ‖a‖) hβ_roots)

/-- Multiplicative annular root bound (`Piyush-Thanga-corrected.tex`, line 559): for every
$P \in \mathscr{P}$ and every complex root $\beta$ of $P$,
$M(P)^{-1} \le |\beta| \le M(P)$. -/
theorem inv_mahlerMeasure_le_norm_and_norm_le_mahlerMeasure_of_mem_classP {P : ℤ[X]}
    (hP : P ∈ classP) {β : ℂ} (hβ : β ∈ P.aroots ℂ) :
    ((P.map (Int.castRingHom ℂ)).mahlerMeasure)⁻¹ ≤ ‖β‖ ∧
      ‖β‖ ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  obtain ⟨-, -, hne, -, -, -, -⟩ := root_properties_of_mem_classP hP hβ
  rcases mem_classP_iff.mp hP with ⟨hm, -, hr, -, hd⟩
  have hupper : ‖β‖ ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure :=
    norm_le_mahlerMeasure_of_mem_aroots hm hβ
  have hroot_inv : (P.map (Int.castRingHom ℂ)).IsRoot β⁻¹ := by
    rw [hr.isRoot_inv_iff hne, IsRoot.def, eval_map, ← algebraMap_int_eq, ← aeval_def]
    exact (mem_aroots.mp hβ).2
  have hβ_inv : β⁻¹ ∈ P.aroots ℂ := by
    rw [mem_aroots]
    refine ⟨hm.ne_zero, ?_⟩
    rwa [aeval_def, algebraMap_int_eq, ← eval_map]
  have hinv_le : ‖β‖⁻¹ ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
    simpa only [norm_inv] using norm_le_mahlerMeasure_of_mem_aroots hm hβ_inv
  have hM_pos : 0 < (P.map (Int.castRingHom ℂ)).mahlerMeasure :=
    zero_lt_one.trans (one_lt_mahlerMeasure_of_monic_reciprocal_hasNoCyclotomicFactors hm hr
      (by omega) (hasNoCyclotomicFactors_of_mem_classP hP))
  refine ⟨?_, hupper⟩
  exact (inv_le_comm₀ hM_pos (norm_pos_iff.mpr hne)).mpr hinv_le

/-- Logarithmic annular root bound (`Piyush-Thanga-corrected.tex`, line 559): writing
$H = \log M(P)$, every complex root $\beta$ of $P \in \mathscr{P}$ satisfies
$e^{-H} \le |\beta| \le e^H$. -/
theorem exp_neg_log_mahlerMeasure_le_norm_of_mem_classP {P : ℤ[X]} (hP : P ∈ classP) {β : ℂ}
    (hβ : β ∈ P.aroots ℂ) :
    Real.exp (-Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure)) ≤ ‖β‖ ∧
      ‖β‖ ≤ Real.exp (Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure)) := by
  rcases mem_classP_iff.mp hP with ⟨hm, -, hr, -, hd⟩
  have hM_pos : 0 < (P.map (Int.castRingHom ℂ)).mahlerMeasure :=
    zero_lt_one.trans (one_lt_mahlerMeasure_of_monic_reciprocal_hasNoCyclotomicFactors hm hr
      (by omega) (hasNoCyclotomicFactors_of_mem_classP hP))
  rw [Real.exp_neg, Real.exp_log hM_pos]
  exact inv_mahlerMeasure_le_norm_and_norm_le_mahlerMeasure_of_mem_classP hP hβ

/-- Scalar absolute logarithmic Weil height identity (`Piyush-Thanga-corrected.tex`, line 569):
for $P \in \mathscr{P}$ of degree $d$ and any root $\beta$ of $P$,
$h(\beta) = \frac{\log M(P)}{d}$. -/
theorem absLogHeight₁_eq_log_mahlerMeasure_div_of_mem_classP {P : ℤ[X]} (hP : P ∈ classP) {β : ℂ}
    (hβ : β ∈ P.aroots ℂ) :
    absLogHeight₁ β =
      Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) / (P.natDegree : ℝ) := by
  obtain ⟨-, -, -, -, hprim, hdeg, -⟩ := root_properties_of_mem_classP hP hβ
  rcases mem_classP_iff.mp hP with ⟨-, -, -, -, hd⟩
  have hd_pos : (0 : ℝ) < P.natDegree := Nat.cast_pos.mpr (by omega)
  have hmah : Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) =
      (P.natDegree : ℝ) * absLogHeight₁ β := by
    conv_lhs => rw [← hprim, ← TauCeti.mahlerMeasure_def]
    rw [TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ β, hdeg]
  rw [eq_div_iff hd_pos.ne']
  linarith

private lemma max_iSup_pair_pow_eq {K : Type*} [Field K] {F : Type*} [FunLike F K ℝ]
    [MonoidWithZeroHomClass F K ℝ] (v : F) (y : K) {d : ℕ} (hd : 1 ≤ d) :
    max (⨆ i : Fin 2, v (![y, y ^ d] i)) 1 = max (⨆ i : Fin 1, v (![y ^ d] i)) 1 := by
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    refine ciSup_le fun i ↦ ?_
    have h0_le : v (y ^ d) ≤ ⨆ j : Fin 1, v (![y ^ d] j) :=
      Finite.le_ciSup_of_le (0 : Fin 1) le_rfl
    fin_cases i
    · change v y ≤ max (⨆ j : Fin 1, v (![y ^ d] j)) 1
      rcases le_total (v y) 1 with hvy | hvy
      · exact hvy.trans (le_max_right _ _)
      · have hpow : v y ≤ v (y ^ d) := by
          rw [map_pow]
          simpa only [pow_one] using pow_le_pow_right₀ hvy hd
        exact (hpow.trans h0_le).trans (le_max_left _ _)
    · exact h0_le.trans (le_max_left _ _)
  · refine max_le ?_ (le_max_right _ _)
    refine ciSup_le fun i ↦ ?_
    fin_cases i
    have h1_le : v (y ^ d) ≤ ⨆ j : Fin 2, v (![y, y ^ d] j) :=
      Finite.le_ciSup_of_le (1 : Fin 2) le_rfl
    exact h1_le.trans (le_max_left _ _)

/-- Exact affine height identity for $(\beta, \beta^d)$ when $d \ge 1$ and $\beta$ is algebraic:
$h(1 : \beta : \beta^d) = d \, h(\beta)$. -/
theorem torusLogHeight_pair_pow_eq_mul {β : ℂ} (hβ : IsAlgebraic ℚ β) {d : ℕ} (hd : 1 ≤ d) :
    TorusEquidistribution.torusLogHeight ![β, β ^ d] = (d : ℝ) * absLogHeight₁ β := by
  have hx : ∀ i : Fin 1, IsAlgebraic ℚ (![β] i) := fun i ↦ by fin_cases i; exact hβ
  obtain ⟨K, _, y, hy⟩ := TauCeti.exists_numberField_comp hx
  let f : K →+* ℂ := algebraMap K ℂ
  have hβ_eq : β = f (y 0) := by simpa [f] using (congrFun hy 0).symm
  have hpair : (![β, β ^ d] : Fin 2 → ℂ) = f ∘ ![y 0, (y 0) ^ d] := by
    ext i
    fin_cases i <;> simp [hβ_eq]
  have hsingle : (![β ^ d] : Fin 1 → ℂ) = f ∘ ![(y 0) ^ d] := by
    ext i
    fin_cases i
    simp [hβ_eq]
  have hmulAff : Height.mulHeightAff ![y 0, (y 0) ^ d] = Height.mulHeightAff ![(y 0) ^ d] := by
    rw [Height.mulHeightAff_eq, Height.mulHeightAff_eq]
    congr 1
    · congr 1
      exact Multiset.map_congr rfl fun v _ ↦ max_iSup_pair_pow_eq v (y 0) hd
    · exact finprod_congr fun v ↦ max_iSup_pair_pow_eq v.val (y 0) hd
  have hlogAff : Height.logHeightAff ![y 0, (y 0) ^ d] = Height.logHeightAff ![(y 0) ^ d] := by
    rw [Height.logHeightAff_eq_log_mulHeightAff, Height.logHeightAff_eq_log_mulHeightAff, hmulAff]
  rw [TorusEquidistribution.torusLogHeight_fin_eq_absoluteLogHeightAff, hpair,
    TauCeti.absoluteLogHeightAff_comp, TauCeti.absoluteLogHeightAff_eq_logHeightAff_div, hlogAff,
    ← TauCeti.absoluteLogHeightAff_eq_logHeightAff_div,
    ← TauCeti.absoluteLogHeightAff_comp f ![(y 0) ^ d], ← hsingle,
    TauCeti.absoluteLogHeightAff_fin_one, absLogHeight₁_pow]

/-- Exact two-dimensional height identity (`Piyush-Thanga-corrected.tex`, lines 577–584):
for $P \in \mathscr{P}$ of degree $d$ and any complex root $\beta$ of $P$,
$h(1 : \beta : \beta^d) = \log M(P)$. -/
theorem torusLogHeight_pair_pow_eq_of_mem_classP {P : ℤ[X]} (hP : P ∈ classP) {β : ℂ}
    (hβ : β ∈ P.aroots ℂ) :
    TorusEquidistribution.torusLogHeight ![β, β ^ P.natDegree] =
      Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) := by
  obtain ⟨-, halg, -, -, -, -, -⟩ := root_properties_of_mem_classP hP hβ
  rcases mem_classP_iff.mp hP with ⟨-, -, -, -, hd⟩
  have hd_pos : (0 : ℝ) < P.natDegree := Nat.cast_pos.mpr (by omega)
  rw [torusLogHeight_pair_pow_eq_mul halg (by omega),
    absLogHeight₁_eq_log_mahlerMeasure_div_of_mem_classP hP hβ, mul_div_cancel₀ _ hd_pos.ne']

/-- Scalar-sum upper bound $h(1 : \beta : \beta^d) \le (1 + 1 / d) \log M(P)$ for any root $\beta$
of $P \in \mathscr{P}$ of degree $d$. -/
theorem torusLogHeight_pair_pow_le_of_mem_classP {P : ℤ[X]} (hP : P ∈ classP) {β : ℂ}
    (hβ : β ∈ P.aroots ℂ) :
    TorusEquidistribution.torusLogHeight ![β, β ^ P.natDegree] ≤
      (1 + 1 / (P.natDegree : ℝ)) * Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) := by
  rw [torusLogHeight_pair_pow_eq_of_mem_classP hP hβ]
  rcases mem_classP_iff.mp hP with ⟨hm, -, -, -, -⟩
  have hlog_nonneg : 0 ≤ Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) :=
    Real.log_nonneg (one_le_mahlerMeasure_of_ne_zero hm.ne_zero)
  have hextra : 0 ≤ (1 / (P.natDegree : ℝ)) *
      Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) :=
    mul_nonneg (by positivity) hlog_nonneg
  linarith

/-- **Northcott degree divergence for injective sequences** (`Piyush-Thanga-corrected.tex`,
lines 547–553): if $(P_\nu)_{\nu \in \mathbb{N}}$ is an injective sequence in $\mathbb{Z}[X]$ with
$M(P_\nu) \to 1$, then $\deg P_\nu \to \infty$. -/
theorem tendsto_natDegree_atTop_of_injective_tendsto_mahlerMeasure {P : ℕ → ℤ[X]}
    (hinj : Function.Injective P)
    (hM : Tendsto (fun ν ↦ ((P ν).map (Int.castRingHom ℂ)).mahlerMeasure) atTop (nhds 1)) :
    Tendsto (fun ν ↦ (P ν).natDegree) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro D
  have hev2 : ∀ᶠ ν in atTop, ((P ν).map (Int.castRingHom ℂ)).mahlerMeasure < 2 :=
    hM.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev2
  have hfin : (P ⁻¹' {q : ℤ[X] |
      q.natDegree ≤ D ∧ (q.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (2 : NNReal)}).Finite :=
    (Polynomial.finite_mahlerMeasure_le D 2).preimage hinj.injOn
  obtain ⟨N₂, hN₂⟩ := hfin.bddAbove
  refine ⟨max N₁ (N₂ + 1), fun ν hν ↦ ?_⟩
  by_contra! hlt
  have hle2 : ((P ν).map (Int.castRingHom ℂ)).mahlerMeasure ≤ ((2 : NNReal) : ℝ) :=
    (hN₁ ν ((le_max_left _ _).trans hν)).le
  have hmem : ν ∈ P ⁻¹' {q : ℤ[X] |
      q.natDegree ≤ D ∧ (q.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (2 : NNReal)} :=
    ⟨hlt.le, hle2⟩
  have hle_N₂ : ν ≤ N₂ := hN₂ hmem
  have hgt_N₂ : N₂ + 1 ≤ ν := (le_max_right _ _).trans hν
  omega

/-- **Northcott–Kronecker degree divergence in $\mathscr{P}$** (`Piyush-Thanga-corrected.tex`,
lines 547–553): for any sequence $(P_\nu)_{\nu \in \mathbb{N}}$ in $\mathscr{P}$ (not necessarily
injective) with $M(P_\nu) \to 1$, we have $\deg P_\nu \to \infty$. -/
theorem tendsto_natDegree_atTop_of_mem_classP {P : ℕ → ℤ[X]} (hP : ∀ ν, P ν ∈ classP)
    (hM : Tendsto (fun ν ↦ ((P ν).map (Int.castRingHom ℂ)).mahlerMeasure) atTop (nhds 1)) :
    Tendsto (fun ν ↦ (P ν).natDegree) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro D
  let T : Set ℤ[X] :=
    {q : ℤ[X] | q.natDegree ≤ D ∧ (q.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (2 : NNReal)} ∩
      classP
  have hT_fin : T.Finite := (Polynomial.finite_mahlerMeasure_le D 2).subset Set.inter_subset_left
  have hexists_gap : ∃ b : ℝ, 1 < b ∧
      ∀ q ∈ T, b ≤ (q.map (Int.castRingHom ℂ)).mahlerMeasure := by
    classical
    rcases hT_fin.toFinset.eq_empty_or_nonempty with hemp | hne
    · refine ⟨2, by norm_num, fun q hq ↦ ?_⟩
      exfalso
      have : q ∈ hT_fin.toFinset := hT_fin.mem_toFinset.mpr hq
      rw [hemp] at this
      exact Finset.notMem_empty q this
    · refine ⟨hT_fin.toFinset.inf' hne (fun q ↦ (q.map (Int.castRingHom ℂ)).mahlerMeasure),
        ?_, fun q hq ↦ Finset.inf'_le _ (hT_fin.mem_toFinset.mpr hq)⟩
      rw [Finset.lt_inf'_iff]
      intro q hq
      have hqP : q ∈ classP := (hT_fin.mem_toFinset.mp hq).2
      rcases mem_classP_iff.mp hqP with ⟨hm, -, hr, -, hd⟩
      exact one_lt_mahlerMeasure_of_monic_reciprocal_hasNoCyclotomicFactors hm hr (by omega)
        (hasNoCyclotomicFactors_of_mem_classP hqP)
  obtain ⟨b, hb1, hb_min⟩ := hexists_gap
  have hev : ∀ᶠ ν in atTop,
      ((P ν).map (Int.castRingHom ℂ)).mahlerMeasure < min b 2 :=
    hM.eventually (gt_mem_nhds (lt_min hb1 (by norm_num)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun ν hν ↦ ?_⟩
  by_contra! hlt
  have hlt_min := hN ν hν
  have hmem : P ν ∈ T :=
    ⟨⟨hlt.le, (hlt_min.trans_le (min_le_right _ _)).le⟩, hP ν⟩
  linarith [hb_min (P ν) hmem, hlt_min.trans_le (min_le_left b 2)]

/-- Conjugate logarithmic $L^1$ identity (`Piyush-Thanga-corrected.tex`, line 1935): for every
$P \in \mathscr{P}$, $\sum_{\beta \in R(P)} |\log |\beta|| = 2 \log M(P)$. -/
theorem sum_aroots_abs_log_norm_eq_two_mul_log_mahlerMeasure {P : ℤ[X]} (hP : P ∈ classP) :
    ∑ β ∈ (P.aroots ℂ).toFinset, |Real.log ‖β‖| =
      2 * Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) := by
  have hc0 := coeff_zero_eq_one_of_mem_classP hP
  rcases mem_classP_iff.mp hP with ⟨hm, -, -, -, -⟩
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPc_mon : Pc.Monic := hm.map (Int.castRingHom ℂ)
  have hnodup : Pc.roots.Nodup := by
    have hirr_rat : Irreducible (P.map (Int.castRingHom ℚ)) :=
      (monic_irreducible_int_iff_irreducible_rat hm).mp (mem_classP_iff.mp hP).2.1
    have hmap_eq : Pc = (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]
      congr 1
    rw [hmap_eq]
    exact nodup_roots (hirr_rat.separable.map)
  have htoFinset_sum : ∀ f : ℂ → ℝ,
      ∑ β ∈ (P.aroots ℂ).toFinset, f β = (Pc.roots.map f).sum := by
    intro f
    have hset : (P.aroots ℂ).toFinset = Pc.roots.toFinset := by
      simp [aroots_def, Pc]
    rw [hset]
    change (Pc.roots.toFinset.val.map f).sum = (Pc.roots.map f).sum
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  have hbeta_ne : ∀ β ∈ Pc.roots, β ≠ 0 := by
    intro β hβ
    exact (root_properties_of_mem_classP hP (by simpa [aroots_def, Pc] using hβ)).2.2.1
  have hsum_pos :
      (Pc.roots.map fun β ↦ max 0 (Real.log ‖β‖)).sum = Real.log Pc.mahlerMeasure := by
    have hm_eq : Pc.mahlerMeasure = (Pc.roots.map fun β ↦ max 1 ‖β‖).prod := by
      simp [Pc.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hPc_mon.leadingCoeff]
    rw [hm_eq, Real.log_multiset_prod (fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨β, _, rfl⟩
      exact (zero_lt_one.trans_le (le_max_left 1 ‖β‖)).ne')]
    rw [Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun β _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rcases le_or_gt ‖β‖ 1 with hle | hgt
    · rw [max_eq_left hle, Real.log_one,
        max_eq_left (Real.log_nonpos (norm_nonneg _) hle)]
    · rw [max_eq_right hgt.le, max_eq_right (Real.log_pos hgt).le]
  have hsum_log : (Pc.roots.map fun β ↦ Real.log ‖β‖).sum = 0 := by
    have hsplit : Pc = (Pc.roots.map fun β ↦ X - C β).prod :=
      (IsAlgClosed.splits Pc).eq_prod_roots_of_monic hPc_mon
    have heval0 : Pc.eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero, coeff_map, hc0, map_one]
    have hprod_eval : Pc.eval 0 = (Pc.roots.map fun β ↦ -β).prod := by
      conv_lhs => rw [hsplit]
      rw [eval_multiset_prod, Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun β _ ↦ by simp)
    have hnorm_prod : (Pc.roots.map fun β ↦ ‖β‖).prod = 1 := by
      have h1 := congrArg norm (heval0.symm.trans hprod_eval)
      rw [norm_one, Multiset.norm_prod_map, Multiset.map_congr rfl fun β _ ↦ norm_neg β] at h1
      exact h1.symm
    have hlog := congrArg Real.log hnorm_prod
    rw [Real.log_one, Real.log_multiset_prod (fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨β, hβ, rfl⟩
      exact (norm_pos_iff.mpr (hbeta_ne β hβ)).ne'), Multiset.map_map] at hlog
    exact hlog
  have habs_id : ∀ x : ℝ, |x| = 2 * max 0 x - x := fun x ↦ by
    rcases le_or_gt x 0 with hx | hx
    · rw [abs_of_nonpos hx, max_eq_left hx]
      ring
    · rw [abs_of_pos hx, max_eq_right hx.le]
      ring
  have hrew : ∑ β ∈ (P.aroots ℂ).toFinset, |Real.log ‖β‖| =
      2 * (∑ β ∈ (P.aroots ℂ).toFinset, max 0 (Real.log ‖β‖)) -
        ∑ β ∈ (P.aroots ℂ).toFinset, Real.log ‖β‖ := by
    simp_rw [habs_id, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hrew, htoFinset_sum, htoFinset_sum, hsum_pos, hsum_log, sub_zero]

private lemma exists_injective_seq_tendsto_mahlerMeasure_one {S : Set ℤ[X]} (hS : S ⊆ classP)
    (hS_inf : S.Infinite)
    (hinf : sInf ((fun P : ℤ[X] ↦ (P.map (Int.castRingHom ℂ)).mahlerMeasure) '' S) = 1) :
    ∃ P : ℕ → ℤ[X],
      Function.Injective P ∧
      (∀ ν, P ν ∈ S) ∧
      Tendsto (fun ν ↦ ((P ν).map (Int.castRingHom ℂ)).mahlerMeasure) atTop (nhds 1) := by
  classical
  let mVal : ℤ[X] → ℝ := fun Q ↦ (Q.map (Int.castRingHom ℂ)).mahlerMeasure
  have hm_gt_one : ∀ {Q : ℤ[X]}, Q ∈ S → 1 < mVal Q := by
    intro Q hQ
    have hQP : Q ∈ classP := hS hQ
    rcases mem_classP_iff.mp hQP with ⟨hm, -, hr, -, hd⟩
    exact one_lt_mahlerMeasure_of_monic_reciprocal_hasNoCyclotomicFactors hm hr (by omega)
      (hasNoCyclotomicFactors_of_mem_classP hQP)
  have hne_img : (mVal '' S).Nonempty := hS_inf.nonempty.image mVal
  let step : ∀ (ν : ℕ), ((k : ℕ) → k < ν → {Q : ℤ[X] // Q ∈ S}) → {Q : ℤ[X] // Q ∈ S} :=
    fun ν prev ↦
      let U : Finset {Q : ℤ[X] // Q ∈ S} :=
        (Finset.range ν).attach.image (fun ⟨k, hk⟩ ↦ prev k (Finset.mem_range.mp hk))
      let B : ℝ :=
        if hU : U.Nonempty then
          min (1 + 1 / ((ν : ℝ) + 1)) (U.inf' hU (fun x ↦ mVal x.1))
        else
          1 + 1 / ((ν : ℝ) + 1)
      have hB : 1 < B := by
        dsimp only [B]
        have h1 : 1 < 1 + 1 / ((ν : ℝ) + 1) := by
          have : 0 < 1 / ((ν : ℝ) + 1) := by positivity
          linarith
        split_ifs with hU
        · refine lt_min h1 ?_
          rw [Finset.lt_inf'_iff]
          exact fun x _ ↦ hm_gt_one x.2
        · exact h1
      have hex : ∃ Q : ℤ[X], Q ∈ S ∧ mVal Q < B := by
        obtain ⟨y, ⟨Q, hQ, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hne_img (hinf.symm ▸ hB)
        exact ⟨Q, hQ, hy⟩
      ⟨hex.choose, hex.choose_spec.1⟩
  let seq : ℕ → {Q : ℤ[X] // Q ∈ S} := Nat.lt_wfRel.wf.fix step
  have hseq_eq : ∀ ν : ℕ, seq ν = step ν (fun k _ ↦ seq k) :=
    fun ν ↦ Nat.lt_wfRel.wf.fix_eq step ν
  let P : ℕ → ℤ[X] := fun ν ↦ (seq ν).1
  have hP_mem : ∀ ν, P ν ∈ S := fun ν ↦ (seq ν).2
  have hP_step_lt : ∀ ν : ℕ,
      mVal (P ν) < 1 + 1 / ((ν : ℝ) + 1) ∧
        ∀ k < ν, mVal (P ν) < mVal (P k) := by
    intro ν
    have heq : P ν = (step ν (fun k _ ↦ seq k)).1 := congrArg Subtype.val (hseq_eq ν)
    dsimp only [step] at heq
    let U : Finset {Q : ℤ[X] // Q ∈ S} :=
      (Finset.range ν).attach.image (fun x ↦ seq x.1)
    let B : ℝ :=
      if hU : U.Nonempty then
        min (1 + 1 / ((ν : ℝ) + 1)) (U.inf' hU (fun x ↦ mVal x.1))
      else
        1 + 1 / ((ν : ℝ) + 1)
    have hB : 1 < B := by
      dsimp only [B]
      have h1 : 1 < 1 + 1 / ((ν : ℝ) + 1) := by
        have : 0 < 1 / ((ν : ℝ) + 1) := by positivity
        linarith
      split_ifs with hU
      · refine lt_min h1 ?_
        rw [Finset.lt_inf'_iff]
        exact fun x _ ↦ hm_gt_one x.2
      · exact h1
    have hex : ∃ Q : ℤ[X], Q ∈ S ∧ mVal Q < B := by
      obtain ⟨y, ⟨Q, hQ, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hne_img (hinf.symm ▸ hB)
      exact ⟨Q, hQ, hy⟩
    have hchoose : mVal hex.choose < B := hex.choose_spec.2
    have hPν_lt_B : mVal (P ν) < B := by rwa [heq]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · dsimp only [B] at hPν_lt_B
      split_ifs at hPν_lt_B with hU
      · exact hPν_lt_B.trans_le (min_le_left _ _)
      · exact hPν_lt_B
    · have hk_mem : seq k ∈ U :=
        Finset.mem_image.mpr ⟨⟨k, Finset.mem_range.mpr hk⟩, Finset.mem_attach _ _, rfl⟩
      have hU : U.Nonempty := ⟨seq k, hk_mem⟩
      have hB_le : B ≤ mVal (P k) := by
        dsimp only [B]
        simp only [hU, ↓reduceDIte]
        exact (min_le_right _ _).trans (Finset.inf'_le (fun x ↦ mVal x.1) hk_mem)
      exact hPν_lt_B.trans_le hB_le
  have hinj : Function.Injective P := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim ((ne_of_lt ((hP_step_lt j).2 i hlt)) (congrArg mVal hij.symm))
    · rfl
    · exact False.elim ((ne_of_lt ((hP_step_lt i).2 j hgt)) (congrArg mVal hij))
  have htend : Tendsto (fun ν ↦ mVal (P ν)) atTop (nhds 1) := by
    have hupper : Tendsto (fun ν : ℕ ↦ (1 : ℝ) + 1 / ((ν : ℝ) + 1)) atTop (nhds 1) := by
      have h0 := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [add_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun ν ↦ (hm_gt_one (hP_mem ν)).le) (fun ν ↦ (hP_step_lt ν).1.le)
  exact ⟨P, hinj, hP_mem, htend⟩

/-- One-dimensional equidistribution for any sequence $(P_\nu)$ in $\mathscr{P}$ with
$M(P_\nu) \to 1$, valid for **every** continuous observable $\varphi : \mathbb{C} \to \mathbb{R}$
(without compact support) via the annular cutoff of Proposition 2.2
(`Piyush-Thanga-corrected.tex`, lines 561–562). -/
theorem tendsto_one_dim_of_mem_classP_tendsto_mahlerMeasure {P : ℕ → ℤ[X]}
    (hP : ∀ ν, P ν ∈ classP)
    (hM : Tendsto (fun ν ↦ ((P ν).map (Int.castRingHom ℂ)).mahlerMeasure) atTop (nhds 1))
    {φ : ℂ → ℝ} (hcont : Continuous φ) :
    Tendsto
      (fun ν ↦ (((P ν).natDegree : ℝ)⁻¹ * ∑ α ∈ ((P ν).aroots ℂ).toFinset, φ α))
      atTop
      (nhds ((2 * Real.pi)⁻¹ *
        ∫ t in (0)..(2 * Real.pi), φ (Complex.exp (Complex.I * t)))) := by
  have hdeg : Tendsto (fun ν ↦ (P ν).natDegree) atTop atTop :=
    tendsto_natDegree_atTop_of_mem_classP hP hM
  let α : ℕ → ℂ := fun ν ↦ (exists_mem_aroots_of_mem_classP (hP ν)).choose
  have hα_mem : ∀ ν, α ν ∈ (P ν).aroots ℂ :=
    fun ν ↦ (exists_mem_aroots_of_mem_classP (hP ν)).choose_spec
  have hα_alg : ∀ ν, IsAlgebraic ℚ (α ν) ∧ α ν ≠ 0 := fun ν ↦ by
    obtain ⟨-, halg, hne, -, -, -, -⟩ := root_properties_of_mem_classP (hP ν) (hα_mem ν)
    exact ⟨halg, hne⟩
  have hα_deg : Tendsto (fun ν ↦ (minpoly ℚ (α ν)).natDegree) atTop atTop := by
    refine hdeg.congr' (Eventually.of_forall fun ν ↦ ?_)
    exact (root_properties_of_mem_classP (hP ν) (hα_mem ν)).2.2.2.2.2.1.symm
  have hlogM_zero :
      Tendsto (fun ν ↦ Real.log (((P ν).map (Int.castRingHom ℂ)).mahlerMeasure))
        atTop (nhds 0) := by
    have h1 := (Real.continuousAt_log one_ne_zero).tendsto.comp hM
    rwa [Real.log_one] at h1
  have hα_height : Tendsto (fun ν ↦ absLogHeight₁ (α ν)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlogM_zero
      (fun ν ↦ zero_le_absLogHeight₁ (α ν)) fun ν ↦ ?_
    rw [absLogHeight₁_eq_log_mahlerMeasure_div_of_mem_classP (hP ν) (hα_mem ν)]
    rcases mem_classP_iff.mp (hP ν) with ⟨hm, -, -, -, hd⟩
    have hlog_nn : 0 ≤ Real.log (((P ν).map (Int.castRingHom ℂ)).mahlerMeasure) :=
      Real.log_nonneg (one_le_mahlerMeasure_of_ne_zero hm.ne_zero)
    exact div_le_self hlog_nn (by exact_mod_cast (by omega : 1 ≤ (P ν).natDegree))
  obtain ⟨hf_cont, hf_supp, -, -, hf_one, -, -⟩ :=
    proposition_annularCutoff (ρ₀ := 1 / 4) (ρ₁ := 1 / 2) (ρ₂ := 2) (ρ₃ := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set f : ℂ → ℝ := annularCutoff (1 / 4) (1 / 2) 2 3
  let ψ : ℂ → ℝ := fun z ↦ φ z * f z
  have hψ_cont : Continuous ψ := hcont.mul hf_cont
  have hψ_supp : HasCompactSupport ψ := hf_supp.mul_left
  have hbilu := TorusEquidistribution.bilu_equidistribution_one_dim hα_alg hα_deg hα_height
    hψ_cont hψ_supp
  rw [integral_unitAddCircle_eq_circle_intervalIntegral] at hbilu
  have hint_eq : (∫ t in (0)..(2 * Real.pi), ψ (Complex.exp (Complex.I * t))) =
      ∫ t in (0)..(2 * Real.pi), φ (Complex.exp (Complex.I * t)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hnorm : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I t
    dsimp only [ψ]
    rw [hf_one (Complex.exp (Complex.I * (t : ℂ))) (by linarith) (by linarith), mul_one]
  rw [hint_eq] at hbilu
  refine hbilu.congr' ?_
  filter_upwards [hM.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with ν hν
  obtain ⟨-, -, -, -, -, hdeg_eq, haroots_eq⟩ := root_properties_of_mem_classP (hP ν) (hα_mem ν)
  rw [hdeg_eq, haroots_eq]
  congr 1
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hβ_aroots : β ∈ (P ν).aroots ℂ := Multiset.mem_toFinset.mp hβ
  obtain ⟨hlo, hhi⟩ :=
    inv_mahlerMeasure_le_norm_and_norm_le_mahlerMeasure_of_mem_classP (hP ν) hβ_aroots
  have hM_pos : 0 < ((P ν).map (Int.castRingHom ℂ)).mahlerMeasure :=
    zero_lt_one.trans_le (one_le_mahlerMeasure_of_ne_zero (mem_classP_iff.mp (hP ν)).1.ne_zero)
  have hge_half : (1 / 2 : ℝ) ≤ ‖β‖ :=
    (one_div ((P ν).map (Int.castRingHom ℂ)).mahlerMeasure ▸
      one_div_le_one_div_of_le hM_pos hν.le).trans hlo
  dsimp only [ψ]
  rw [hf_one β hge_half (hhi.trans hν.le), mul_one]

/-- Two-dimensional power-pair equidistribution for any sequence $(P_\nu)$ in $\mathscr{P}$ with
$M(P_\nu) \to 1$ and any choice of roots $\alpha_\nu \in P_\nu.\mathrm{aroots}\,\mathbb{C}$, on
compactly supported continuous observables on $\mathbb{C}^2$. -/
theorem tendsto_pair_pow_of_mem_classP_tendsto_mahlerMeasure {P : ℕ → ℤ[X]}
    (hP : ∀ ν, P ν ∈ classP)
    (hM : Tendsto (fun ν ↦ ((P ν).map (Int.castRingHom ℂ)).mahlerMeasure) atTop (nhds 1))
    {α : ℕ → ℂ} (hα : ∀ ν, α ν ∈ (P ν).aroots ℂ)
    {φ : (Fin 2 → ℂ) → ℝ} (hcont : Continuous φ) (hsupp : HasCompactSupport φ) :
    Tendsto
      (fun ν ↦ ∫ z, φ z ∂(TorusEquidistribution.galoisOrbitMeasure
        ![α ν, (α ν) ^ (P ν).natDegree]))
      atTop
      (nhds (∫ z, φ z ∂(TorusEquidistribution.torusHaarMeasure (Fin 2)))) ∧
    Tendsto
      (fun ν ↦ (((P ν).natDegree : ℝ)⁻¹ *
        ∑ β ∈ ((P ν).aroots ℂ).toFinset, φ ![β, β ^ (P ν).natDegree]))
      atTop
      (nhds (TorusEquidistribution.torusAverage φ)) := by
  have hdeg : Tendsto (fun ν ↦ (P ν).natDegree) atTop atTop :=
    tendsto_natDegree_atTop_of_mem_classP hP hM
  have hα_prop : ∀ ν, IsAlgebraic ℚ (α ν) ∧ α ν ≠ 0 ∧ ∀ k : ℕ, 0 < k → (α ν) ^ k ≠ 1 :=
    fun ν ↦ by
      obtain ⟨-, halg, hne, hnoroot, -, -, -⟩ := root_properties_of_mem_classP (hP ν) (hα ν)
      exact ⟨halg, hne, hnoroot⟩
  have hstrict : TorusEquidistribution.IsStrictTorusSeq
      (fun ν ↦ ![α ν, (α ν) ^ (P ν).natDegree]) :=
    TorusEquidistribution.isStrictTorusSeq_pair_pow hα_prop hdeg
  have hheight : Tendsto
      (fun ν ↦ TorusEquidistribution.torusLogHeight ![α ν, (α ν) ^ (P ν).natDegree])
      atTop (nhds 0) := by
    have hlogM :
        Tendsto (fun ν ↦ Real.log (((P ν).map (Int.castRingHom ℂ)).mahlerMeasure))
          atTop (nhds 0) := by
      have h1 := (Real.continuousAt_log one_ne_zero).tendsto.comp hM
      rwa [Real.log_one] at h1
    exact hlogM.congr' (Eventually.of_forall fun ν ↦
      (torusLogHeight_pair_pow_eq_of_mem_classP (hP ν) (hα ν)).symm)
  have hmeas := TorusEquidistribution.bilu_equidistribution_measure hstrict hheight hcont hsupp
  have hsum := TorusEquidistribution.bilu_equidistribution_pair_pow hα_prop hdeg hheight
    hcont hsupp
  refine ⟨hmeas, hsum.congr' (Eventually.of_forall fun ν ↦ ?_)⟩
  obtain ⟨-, -, -, -, -, hdeg_eq, haroots_eq⟩ := root_properties_of_mem_classP (hP ν) (hα ν)
  rw [hdeg_eq, haroots_eq]

/-- Extension of two-dimensional power-pair equidistribution (`Piyush-Thanga-corrected.tex`,
lines 1933–1946) to **bounded continuous** observables $\Psi : (\mathrm{Fin}\, 2 \to \mathbb{C})
\to \mathbb{R}$ via annular concentration and
`sum_aroots_abs_log_norm_eq_two_mul_log_mahlerMeasure`. -/
theorem tendsto_pair_pow_of_bounded_continuous {P : ℕ → ℤ[X]} (hP : ∀ ν, P ν ∈ classP)
    (hM : Tendsto (fun ν ↦ ((P ν).map (Int.castRingHom ℂ)).mahlerMeasure) atTop (nhds 1))
    {Ψ : (Fin 2 → ℂ) → ℝ} (hcont : Continuous Ψ) {B : ℝ} (hB : ∀ z, |Ψ z| ≤ B) :
    Tendsto
      (fun ν ↦ (((P ν).natDegree : ℝ)⁻¹ *
        ∑ β ∈ ((P ν).aroots ℂ).toFinset, Ψ ![β, β ^ (P ν).natDegree]))
      atTop
      (nhds (TorusEquidistribution.torusAverage Ψ)) := by
  obtain ⟨hχ_cont, -, -, hχ_Icc, hχ_one, -, hχ_zero_ge⟩ :=
    proposition_annularCutoff (ρ₀ := 1 / 4) (ρ₁ := 1 / 2) (ρ₂ := 2) (ρ₃ := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set χ : ℂ → ℝ := annularCutoff (1 / 4) (1 / 2) 2 3
  let Φ : (Fin 2 → ℂ) → ℝ := fun z ↦ χ (z 0) * χ (z 1) * Ψ z
  have hΦ_cont : Continuous Φ :=
    ((hχ_cont.comp (continuous_apply 0)).mul (hχ_cont.comp (continuous_apply 1))).mul hcont
  have hΦ_supp : HasCompactSupport Φ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Fin 2 → ℂ) 3) fun z hz ↦ ?_
    rw [Function.mem_support] at hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i
    · by_contra! hgt
      exact hz (by dsimp only [Φ]; rw [hχ_zero_ge (z 0) hgt.le]; ring)
    · by_contra! hgt
      exact hz (by dsimp only [Φ]; rw [hχ_zero_ge (z 1) hgt.le]; ring)
  let α : ℕ → ℂ := fun ν ↦ (exists_mem_aroots_of_mem_classP (hP ν)).choose
  have hα : ∀ ν, α ν ∈ (P ν).aroots ℂ :=
    fun ν ↦ (exists_mem_aroots_of_mem_classP (hP ν)).choose_spec
  have hΦ_lim := (tendsto_pair_pow_of_mem_classP_tendsto_mahlerMeasure hP hM hα
    hΦ_cont hΦ_supp).2
  have htorus_eq :
      TorusEquidistribution.torusAverage Φ = TorusEquidistribution.torusAverage Ψ := by
    rw [TorusEquidistribution.torusAverage_def, TorusEquidistribution.torusAverage_def]
    congr 1
    ext θ
    have hn0 : ‖TorusEquidistribution.torusEmbed (Fin 2) θ 0‖ = 1 :=
      TorusEquidistribution.norm_torusEmbed_apply θ 0
    have hn1 : ‖TorusEquidistribution.torusEmbed (Fin 2) θ 1‖ = 1 :=
      TorusEquidistribution.norm_torusEmbed_apply θ 1
    dsimp only [Φ]
    rw [hχ_one (TorusEquidistribution.torusEmbed (Fin 2) θ 0) (by linarith) (by linarith),
      hχ_one (TorusEquidistribution.torusEmbed (Fin 2) θ 1) (by linarith) (by linarith)]
    ring
  rw [htorus_eq] at hΦ_lim
  have hB_nn : 0 ≤ B := (abs_nonneg (Ψ 0)).trans (hB 0)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hχ_sub_le : ∀ {w : ℂ}, w ≠ 0 → 1 - χ w ≤ |Real.log ‖w‖| / Real.log 2 := by
    intro w hw
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    by_cases hmem : (1 / 2 : ℝ) ≤ ‖w‖ ∧ ‖w‖ ≤ 2
    · rw [hχ_one w hmem.1 hmem.2, sub_self]
      positivity
    · have h1_le : 1 ≤ |Real.log ‖w‖| / Real.log 2 := by
        rw [one_le_div hlog2_pos]
        rcases lt_or_ge ‖w‖ (1 / 2) with hlt | hge
        · have hlog_lt : Real.log ‖w‖ < -Real.log 2 := by
            have h := Real.log_lt_log hw_pos hlt
            rwa [one_div, Real.log_inv] at h
          rw [abs_of_neg (by linarith : Real.log ‖w‖ < 0)]
          linarith
        · have hgt : 2 < ‖w‖ := lt_of_not_ge fun hle ↦ hmem ⟨hge, hle⟩
          have hlog_gt : Real.log 2 < Real.log ‖w‖ := Real.log_lt_log (by norm_num) hgt
          rw [abs_of_pos (hlog2_pos.trans hlog_gt)]
          exact hlog_gt.le
      exact (sub_le_self 1 (hχ_Icc w).1).trans h1_le
  have hdiff_zero : Tendsto
      (fun ν ↦ (((P ν).natDegree : ℝ)⁻¹ *
          ∑ β ∈ ((P ν).aroots ℂ).toFinset, Ψ ![β, β ^ (P ν).natDegree]) -
        (((P ν).natDegree : ℝ)⁻¹ *
          ∑ β ∈ ((P ν).aroots ℂ).toFinset, Φ ![β, β ^ (P ν).natDegree]))
      atTop (nhds 0) := by
    have hlogM :
        Tendsto (fun ν ↦ (2 * B / Real.log 2) *
          Real.log (((P ν).map (Int.castRingHom ℂ)).mahlerMeasure))
          atTop (nhds 0) := by
      have h0 : Tendsto (fun ν ↦ Real.log (((P ν).map (Int.castRingHom ℂ)).mahlerMeasure))
          atTop (nhds 0) := by
        have h1 := (Real.continuousAt_log one_ne_zero).tendsto.comp hM
        rwa [Real.log_one] at h1
      have hmul := h0.const_mul (2 * B / Real.log 2)
      rwa [mul_zero] at hmul
    refine squeeze_zero_norm' ?_ hlogM
    filter_upwards [hM.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with ν hν
    rw [Real.norm_eq_abs, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (by positivity)]
    rcases mem_classP_iff.mp (hP ν) with ⟨hm, -, -, -, hd⟩
    have hd_pos : (0 : ℝ) < (P ν).natDegree := Nat.cast_pos.mpr (by omega)
    have hM_pos : 0 < ((P ν).map (Int.castRingHom ℂ)).mahlerMeasure :=
      zero_lt_one.trans_le (one_le_mahlerMeasure_of_ne_zero hm.ne_zero)
    have hterm : ∀ β ∈ ((P ν).aroots ℂ).toFinset,
        |Ψ ![β, β ^ (P ν).natDegree] - Φ ![β, β ^ (P ν).natDegree]| ≤
          (B / Real.log 2) * ((P ν).natDegree : ℝ) * |Real.log ‖β‖| := by
      intro β hβ
      have hβ_aroots : β ∈ (P ν).aroots ℂ := Multiset.mem_toFinset.mp hβ
      have hβ_ne : β ≠ 0 := (root_properties_of_mem_classP (hP ν) hβ_aroots).2.2.1
      obtain ⟨hlo, hhi⟩ :=
        inv_mahlerMeasure_le_norm_and_norm_le_mahlerMeasure_of_mem_classP (hP ν) hβ_aroots
      have hge_half : (1 / 2 : ℝ) ≤ ‖β‖ :=
        (one_div ((P ν).map (Int.castRingHom ℂ)).mahlerMeasure ▸
          one_div_le_one_div_of_le hM_pos hν.le).trans hlo
      have hχβ : χ β = 1 := hχ_one β hge_half (hhi.trans hν.le)
      have hsub_eq : Ψ ![β, β ^ (P ν).natDegree] - Φ ![β, β ^ (P ν).natDegree] =
          (1 - χ (β ^ (P ν).natDegree)) * Ψ ![β, β ^ (P ν).natDegree] := by
        dsimp only [Φ]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hχβ, one_mul]
        ring
      have h1mχ_nn : 0 ≤ 1 - χ (β ^ (P ν).natDegree) :=
        sub_nonneg.mpr (hχ_Icc _).2
      rw [hsub_eq, abs_mul, abs_of_nonneg h1mχ_nn]
      calc (1 - χ (β ^ (P ν).natDegree)) * |Ψ ![β, β ^ (P ν).natDegree]|
          ≤ (|Real.log ‖β ^ (P ν).natDegree‖| / Real.log 2) * B :=
            mul_le_mul (hχ_sub_le (pow_ne_zero _ hβ_ne)) (hB _) (abs_nonneg _) (by positivity)
        _ = (B / Real.log 2) * ((P ν).natDegree : ℝ) * |Real.log ‖β‖| := by
            rw [norm_pow, Real.log_pow, abs_mul, abs_of_pos hd_pos]
            ring
    calc ((P ν).natDegree : ℝ)⁻¹ *
          |∑ β ∈ ((P ν).aroots ℂ).toFinset,
            (Ψ ![β, β ^ (P ν).natDegree] - Φ ![β, β ^ (P ν).natDegree])|
        ≤ ((P ν).natDegree : ℝ)⁻¹ *
            ∑ β ∈ ((P ν).aroots ℂ).toFinset,
              |Ψ ![β, β ^ (P ν).natDegree] - Φ ![β, β ^ (P ν).natDegree]| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ((P ν).natDegree : ℝ)⁻¹ *
            ∑ β ∈ ((P ν).aroots ℂ).toFinset,
              (B / Real.log 2) * ((P ν).natDegree : ℝ) * |Real.log ‖β‖| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = (B / Real.log 2) * ∑ β ∈ ((P ν).aroots ℂ).toFinset, |Real.log ‖β‖| := by
          rw [← Finset.mul_sum]
          field_simp [hd_pos.ne']
      _ = (2 * B / Real.log 2) * Real.log (((P ν).map (Int.castRingHom ℂ)).mahlerMeasure) := by
          rw [sum_aroots_abs_log_norm_eq_two_mul_log_mahlerMeasure (hP ν)]
          ring
  have hsum_lim := hΦ_lim.add hdiff_zero
  rw [add_zero] at hsum_lim
  exact hsum_lim.congr (fun ν ↦ by ring)

/-- Complete small-Mahler sequence extraction combining `M(P ν) → 1`, degree divergence `(1)`,
annular-cutoff 1D equidistribution `(2)` for arbitrary continuous observables on $\mathbb{C}$, and
2D power-pair equidistribution `(3)` in both measure and conjugate-sum forms. -/
theorem exists_small_mahler_seq_with_tendsto {S : Set ℤ[X]} (hS : S ⊆ classP)
    (hS_inf : S.Infinite)
    (hinf : sInf ((fun P : ℤ[X] ↦ (P.map (Int.castRingHom ℂ)).mahlerMeasure) '' S) = 1) :
    ∃ P : ℕ → ℤ[X],
      Function.Injective P ∧
      (∀ ν, P ν ∈ S) ∧
      Tendsto (fun ν ↦ ((P ν).map (Int.castRingHom ℂ)).mahlerMeasure) atTop (nhds 1) ∧
      Tendsto (fun ν ↦ (P ν).natDegree) atTop atTop ∧
      (∀ φ : ℂ → ℝ, Continuous φ →
        Tendsto
          (fun ν ↦ (((P ν).natDegree : ℝ)⁻¹ * ∑ α ∈ ((P ν).aroots ℂ).toFinset, φ α))
          atTop
          (nhds ((2 * Real.pi)⁻¹ *
            ∫ t in (0)..(2 * Real.pi), φ (Complex.exp (Complex.I * t))))) ∧
      (∀ α : ℕ → ℂ, (∀ ν, α ν ∈ (P ν).aroots ℂ) →
        ∀ φ : (Fin 2 → ℂ) → ℝ, Continuous φ → HasCompactSupport φ →
          Tendsto
            (fun ν ↦ ∫ z, φ z ∂(TorusEquidistribution.galoisOrbitMeasure
              ![α ν, (α ν) ^ (P ν).natDegree]))
            atTop
            (nhds (∫ z, φ z ∂(TorusEquidistribution.torusHaarMeasure (Fin 2)))) ∧
          Tendsto
            (fun ν ↦ (((P ν).natDegree : ℝ)⁻¹ *
              ∑ β ∈ ((P ν).aroots ℂ).toFinset, φ ![β, β ^ (P ν).natDegree]))
            atTop
            (nhds (TorusEquidistribution.torusAverage φ))) := by
  obtain ⟨P, hinj, hP_S, hM⟩ := exists_injective_seq_tendsto_mahlerMeasure_one hS hS_inf hinf
  have hP_class : ∀ ν, P ν ∈ classP := fun ν ↦ hS (hP_S ν)
  refine ⟨P, hinj, hP_S, hM, tendsto_natDegree_atTop_of_injective_tendsto_mahlerMeasure hinj hM,
    fun φ hφ ↦ tendsto_one_dim_of_mem_classP_tendsto_mahlerMeasure hP_class hM hφ,
    fun α hα φ hcont hsupp ↦
      tendsto_pair_pow_of_mem_classP_tendsto_mahlerMeasure hP_class hM hα hcont hsupp⟩

/-- **Theorem 2.6**: let $\mathscr{S} \subseteq \mathscr{P}$ be an infinite
subset with $\inf_{P \in \mathscr{S}} M(P) = 1$. Then there exists a sequence of pairwise distinct
polynomials $(P_\nu)_{\nu \in \mathbb{N}}$ in $\mathscr{S}$ of degrees $d_\nu = \deg P_\nu$ such
that:
1. $d_\nu \to \infty$ as $\nu \to \infty$;
2. for every compactly supported continuous $\varphi : \mathbb{C} \to \mathbb{R}$,
   $\lim_{\nu \to \infty} \frac{1}{d_\nu} \sum_{P_\nu(\alpha) = 0} \varphi(\alpha) =
   \frac{1}{2 \pi} \int_0^{2 \pi} \varphi(e^{i t}) \, dt$;
3. for every choice of roots $\alpha_\nu$ of $P_\nu$ and every compactly supported continuous
   $\varphi : \mathbb{C}^2 \to \mathbb{R}$, the uniform Galois-orbit probability measures
   $\mu_\nu$ of $(\alpha_\nu, \alpha_\nu^{d_\nu})$ satisfy
   $\lim_{\nu \to \infty} \int_{\mathbb{C}^2} \varphi \, d\mu_\nu =
   \int_{\mathbb{S}^1 \times \mathbb{S}^1} \varphi \, d\lambda$. -/
theorem small_mahler_equidistribution {S : Set ℤ[X]} (hS : S ⊆ classP) (hS_inf : S.Infinite)
    (hinf : sInf ((fun P : ℤ[X] ↦ (P.map (Int.castRingHom ℂ)).mahlerMeasure) '' S) = 1) :
    ∃ P : ℕ → ℤ[X],
      Function.Injective P ∧
      (∀ ν, P ν ∈ S) ∧
      Tendsto (fun ν ↦ (P ν).natDegree) atTop atTop ∧
      (∀ φ : ℂ → ℝ, Continuous φ → HasCompactSupport φ →
        Tendsto
          (fun ν ↦ (((P ν).natDegree : ℝ)⁻¹ * ∑ α ∈ ((P ν).aroots ℂ).toFinset, φ α))
          atTop
          (nhds ((2 * Real.pi)⁻¹ *
            ∫ t in (0)..(2 * Real.pi), φ (Complex.exp (Complex.I * t))))) ∧
      (∀ α : ℕ → ℂ, (∀ ν, α ν ∈ (P ν).aroots ℂ) →
        ∀ φ : (Fin 2 → ℂ) → ℝ, Continuous φ → HasCompactSupport φ →
          Tendsto
            (fun ν ↦ ∫ z, φ z ∂(TorusEquidistribution.galoisOrbitMeasure
              ![α ν, (α ν) ^ (P ν).natDegree]))
            atTop
            (nhds (∫ z, φ z ∂(TorusEquidistribution.torusHaarMeasure (Fin 2))))) := by
  obtain ⟨P, hinj, hP_S, hM⟩ := exists_injective_seq_tendsto_mahlerMeasure_one hS hS_inf hinf
  have hP_class : ∀ ν, P ν ∈ classP := fun ν ↦ hS (hP_S ν)
  have hdeg : Tendsto (fun ν ↦ (P ν).natDegree) atTop atTop :=
    tendsto_natDegree_atTop_of_injective_tendsto_mahlerMeasure hinj hM
  refine ⟨P, hinj, hP_S, hdeg, fun φ hcont hsupp ↦ ?_, fun α hα φ hcont hsupp ↦
    (tendsto_pair_pow_of_mem_classP_tendsto_mahlerMeasure hP_class hM hα hcont hsupp).1⟩
  let α : ℕ → ℂ := fun ν ↦ (exists_mem_aroots_of_mem_classP (hP_class ν)).choose
  have hα_mem : ∀ ν, α ν ∈ (P ν).aroots ℂ :=
    fun ν ↦ (exists_mem_aroots_of_mem_classP (hP_class ν)).choose_spec
  have hα_alg : ∀ ν, IsAlgebraic ℚ (α ν) ∧ α ν ≠ 0 := fun ν ↦ by
    obtain ⟨-, halg, hne, -, -, -, -⟩ := root_properties_of_mem_classP (hP_class ν) (hα_mem ν)
    exact ⟨halg, hne⟩
  have hα_deg : Tendsto (fun ν ↦ (minpoly ℚ (α ν)).natDegree) atTop atTop :=
    hdeg.congr' (Eventually.of_forall fun ν ↦
      (root_properties_of_mem_classP (hP_class ν) (hα_mem ν)).2.2.2.2.2.1.symm)
  have hlogM_zero :
      Tendsto (fun ν ↦ Real.log (((P ν).map (Int.castRingHom ℂ)).mahlerMeasure))
        atTop (nhds 0) := by
    have h1 := (Real.continuousAt_log one_ne_zero).tendsto.comp hM
    rwa [Real.log_one] at h1
  have hα_height : Tendsto (fun ν ↦ absLogHeight₁ (α ν)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlogM_zero
      (fun ν ↦ zero_le_absLogHeight₁ (α ν)) fun ν ↦ ?_
    rw [absLogHeight₁_eq_log_mahlerMeasure_div_of_mem_classP (hP_class ν) (hα_mem ν)]
    rcases mem_classP_iff.mp (hP_class ν) with ⟨hm, -, -, -, hd⟩
    have hlog_nn : 0 ≤ Real.log (((P ν).map (Int.castRingHom ℂ)).mahlerMeasure) :=
      Real.log_nonneg (one_le_mahlerMeasure_of_ne_zero hm.ne_zero)
    exact div_le_self hlog_nn (by exact_mod_cast (by omega : 1 ≤ (P ν).natDegree))
  have hbilu := TorusEquidistribution.bilu_equidistribution_one_dim hα_alg hα_deg hα_height
    hcont hsupp
  rw [integral_unitAddCircle_eq_circle_intervalIntegral] at hbilu
  refine hbilu.congr' (Eventually.of_forall fun ν ↦ ?_)
  obtain ⟨-, -, -, -, -, hdeg_eq, haroots_eq⟩ :=
    root_properties_of_mem_classP (hP_class ν) (hα_mem ν)
  rw [hdeg_eq, haroots_eq]

end Papers.arxiv_2610_33631

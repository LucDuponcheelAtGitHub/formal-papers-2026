module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irshadullah Khan, Bilal Khan, "A
   Quadratic-Form Representation of the Scalar Casimir Trace from Codimension-Three Riesz
   Reduction", arXiv:2605.06693 (v1), https://arxiv.org/abs/2605.06693. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Euler–Maclaurin Heat-Kernel Remainder for Parallel Plates

Auxiliary fourth-order Euler–Maclaurin limit used in `Papers.arxiv_2605_06693.ParallelPlates`
to extract the $\tau \to 0^+$ finite part of the heat-regulated large-area parallel-plate
Casimir trace.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2605_06693

/-- Heat-kernel integrand $g_0(\varepsilon, x) = x^2 e^{-\varepsilon x^2}$. -/
noncomputable def plateG0 (ε x : ℝ) : ℝ := x ^ 2 * Real.exp (-ε * x ^ 2)

theorem plateG0_def (ε x : ℝ) : plateG0 ε x = x ^ 2 * Real.exp (-ε * x ^ 2) := by
  unfold plateG0; rfl

private noncomputable def bernP1 (u : ℝ) : ℝ := u - 1 / 2
private noncomputable def bernP2 (u : ℝ) : ℝ := u ^ 2 / 2 - u / 2 + 1 / 12
private noncomputable def bernP3 (u : ℝ) : ℝ := u ^ 3 / 6 - u ^ 2 / 4 + u / 12
private noncomputable def bernP4 (u : ℝ) : ℝ := u ^ 4 / 24 - u ^ 3 / 12 + u ^ 2 / 24 - 1 / 720
private noncomputable def bernP5 (u : ℝ) : ℝ := u ^ 5 / 120 - u ^ 4 / 48 + u ^ 3 / 72 - u / 720

private noncomputable def plateG1 (ε x : ℝ) : ℝ := (2 * x - 2 * ε * x ^ 3) * Real.exp (-ε * x ^ 2)
private noncomputable def plateG2 (ε x : ℝ) : ℝ :=
  (2 - 10 * ε * x ^ 2 + 4 * ε ^ 2 * x ^ 4) * Real.exp (-ε * x ^ 2)
private noncomputable def plateG3 (ε x : ℝ) : ℝ :=
  (-24 * ε * x + 36 * ε ^ 2 * x ^ 3 - 8 * ε ^ 3 * x ^ 5) * Real.exp (-ε * x ^ 2)
private noncomputable def plateG4 (ε x : ℝ) : ℝ :=
  (-24 * ε + 156 * ε ^ 2 * x ^ 2 - 112 * ε ^ 3 * x ^ 4 + 16 * ε ^ 4 * x ^ 6) *
    Real.exp (-ε * x ^ 2)

private lemma measurable_natFloor_aux : Measurable (fun x : ℝ ↦ (Nat.floor x : ℝ)) :=
  Monotone.measurable fun _ _ h ↦ Nat.cast_le.mpr (Nat.floor_mono h)

private lemma hasDerivAt_poly_exp {P P' : ℝ → ℝ} (hP : ∀ x, HasDerivAt P (P' x) x) (ε x : ℝ) :
    HasDerivAt (fun t ↦ P t * Real.exp (-ε * t ^ 2))
      ((P' x - 2 * ε * x * P x) * Real.exp (-ε * x ^ 2)) x := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (-ε * t ^ 2))
      (Real.exp (-ε * x ^ 2) * (-2 * ε * x)) x := by
    convert ((hasDerivAt_pow 2 x).const_mul (-ε)).exp using 1; ring
  convert (hP x).mul hexp using 1; ring

private lemma hasDerivAt_plateG0 (ε x : ℝ) : HasDerivAt (plateG0 ε) (plateG1 ε x) x := by
  change HasDerivAt (fun t ↦ t ^ 2 * Real.exp (-ε * t ^ 2)) _ x
  convert hasDerivAt_poly_exp (fun t ↦ hasDerivAt_pow 2 t) ε x using 1
  simp only [plateG1]; ring

private lemma hasDerivAt_plateG1 (ε x : ℝ) : HasDerivAt (plateG1 ε) (plateG2 ε x) x := by
  change HasDerivAt (fun t ↦ (2 * t - 2 * ε * t ^ 3) * Real.exp (-ε * t ^ 2)) _ x
  have hP : ∀ t, HasDerivAt (fun s ↦ 2 * s - 2 * ε * s ^ 3) (2 - 6 * ε * t ^ 2) t := fun t ↦ by
    convert ((hasDerivAt_id' t).const_mul 2).fun_sub ((hasDerivAt_pow 3 t).const_mul (2 * ε))
      using 1
    ring
  convert hasDerivAt_poly_exp hP ε x using 1; simp only [plateG2]; ring

private lemma hasDerivAt_plateG2 (ε x : ℝ) : HasDerivAt (plateG2 ε) (plateG3 ε x) x := by
  change HasDerivAt (fun t ↦
      (2 - 10 * ε * t ^ 2 + 4 * ε ^ 2 * t ^ 4) * Real.exp (-ε * t ^ 2)) _ x
  have hP : ∀ t, HasDerivAt (fun s ↦ 2 - 10 * ε * s ^ 2 + 4 * ε ^ 2 * s ^ 4)
      (-20 * ε * t + 16 * ε ^ 2 * t ^ 3) t := fun t ↦ by
    convert ((hasDerivAt_const t 2).fun_sub ((hasDerivAt_pow 2 t).const_mul (10 * ε))).fun_add
      ((hasDerivAt_pow 4 t).const_mul (4 * ε ^ 2)) using 1
    ring
  convert hasDerivAt_poly_exp hP ε x using 1; simp only [plateG3]; ring

private lemma hasDerivAt_plateG3 (ε x : ℝ) : HasDerivAt (plateG3 ε) (plateG4 ε x) x := by
  change HasDerivAt (fun t ↦
      (-24 * ε * t + 36 * ε ^ 2 * t ^ 3 - 8 * ε ^ 3 * t ^ 5) * Real.exp (-ε * t ^ 2)) _ x
  have hP : ∀ t, HasDerivAt (fun s ↦ -24 * ε * s + 36 * ε ^ 2 * s ^ 3 - 8 * ε ^ 3 * s ^ 5)
      (-24 * ε + 108 * ε ^ 2 * t ^ 2 - 40 * ε ^ 3 * t ^ 4) t := fun t ↦ by
    convert (((hasDerivAt_id' t).const_mul (-24 * ε)).fun_add
      ((hasDerivAt_pow 3 t).const_mul (36 * ε ^ 2))).fun_sub
      ((hasDerivAt_pow 5 t).const_mul (8 * ε ^ 3)) using 1
    ring
  convert hasDerivAt_poly_exp hP ε x using 1; simp only [plateG4]; ring

private lemma hasDerivAt_bernCombo (ε : ℝ) (k : ℕ) (u : ℝ) :
    HasDerivAt (fun t ↦ bernP2 t * plateG0 ε (k + t) - bernP3 t * plateG1 ε (k + t) +
        bernP4 t * plateG2 ε (k + t) - bernP5 t * plateG3 ε (k + t))
      (bernP1 u * plateG0 ε (k + u) - bernP5 u * plateG4 ε (k + u)) u := by
  have hb2 : HasDerivAt bernP2 (bernP1 u) u := by
    change HasDerivAt (fun t ↦ t ^ 2 / 2 - t / 2 + 1 / 12) _ u
    convert (((hasDerivAt_pow 2 u).div_const 2).fun_sub ((hasDerivAt_id' u).div_const 2)).add_const
      (1 / 12 : ℝ) using 1
    simp only [bernP1]; ring
  have hb3 : HasDerivAt bernP3 (bernP2 u) u := by
    change HasDerivAt (fun t ↦ t ^ 3 / 6 - t ^ 2 / 4 + t / 12) _ u
    convert (((hasDerivAt_pow 3 u).div_const 6).fun_sub ((hasDerivAt_pow 2 u).div_const 4)).fun_add
      ((hasDerivAt_id' u).div_const 12) using 1
    simp only [bernP2]; ring
  have hb4 : HasDerivAt bernP4 (bernP3 u) u := by
    change HasDerivAt (fun t ↦ t ^ 4 / 24 - t ^ 3 / 12 + t ^ 2 / 24 - 1 / 720) _ u
    convert ((((hasDerivAt_pow 4 u).div_const 24).fun_sub
      ((hasDerivAt_pow 3 u).div_const 12)).fun_add
      ((hasDerivAt_pow 2 u).div_const 24)).sub_const (1 / 720 : ℝ) using 1
    simp only [bernP3]; ring
  have hb5 : HasDerivAt bernP5 (bernP4 u) u := by
    change HasDerivAt (fun t ↦ t ^ 5 / 120 - t ^ 4 / 48 + t ^ 3 / 72 - t / 720) _ u
    convert ((((hasDerivAt_pow 5 u).div_const 120).fun_sub
      ((hasDerivAt_pow 4 u).div_const 48)).fun_add
      ((hasDerivAt_pow 3 u).div_const 72)).fun_sub ((hasDerivAt_id' u).div_const 720) using 1
    simp only [bernP4]; ring
  have hs : HasDerivAt (fun t : ℝ ↦ (k : ℝ) + t) 1 u := by
    simpa using (hasDerivAt_id' u).const_add (k : ℝ)
  have hg0 : HasDerivAt (fun t ↦ plateG0 ε ((k : ℝ) + t)) (plateG1 ε (k + u)) u := by
    simpa [Function.comp_def] using (hasDerivAt_plateG0 ε (k + u)).comp u hs
  have hg1 : HasDerivAt (fun t ↦ plateG1 ε ((k : ℝ) + t)) (plateG2 ε (k + u)) u := by
    simpa [Function.comp_def] using (hasDerivAt_plateG1 ε (k + u)).comp u hs
  have hg2 : HasDerivAt (fun t ↦ plateG2 ε ((k : ℝ) + t)) (plateG3 ε (k + u)) u := by
    simpa [Function.comp_def] using (hasDerivAt_plateG2 ε (k + u)).comp u hs
  have hg3 : HasDerivAt (fun t ↦ plateG3 ε ((k : ℝ) + t)) (plateG4 ε (k + u)) u := by
    simpa [Function.comp_def] using (hasDerivAt_plateG3 ε (k + u)).comp u hs
  convert (((hb2.fun_mul hg0).fun_sub (hb3.fun_mul hg1)).fun_add (hb4.fun_mul hg2)).fun_sub
    (hb5.fun_mul hg3) using 1
  ring

private lemma bernP5_abs_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : |bernP5 u| ≤ 1 := by
  have hu5 : 0 ≤ u ^ 5 ∧ u ^ 5 ≤ 1 := ⟨pow_nonneg hu0 5, pow_le_one₀ hu0 hu1⟩
  have hu4 : 0 ≤ u ^ 4 ∧ u ^ 4 ≤ 1 := ⟨pow_nonneg hu0 4, pow_le_one₀ hu0 hu1⟩
  have hu3 : 0 ≤ u ^ 3 ∧ u ^ 3 ≤ 1 := ⟨pow_nonneg hu0 3, pow_le_one₀ hu0 hu1⟩
  rw [bernP5, abs_le]; constructor <;> linarith

private lemma poly_exp_half_bound {M : ℝ} (m : ℕ) (hM : 0 ≤ M) :
    M ^ m * Real.exp (-(M / 2)) ≤ (2 * (m : ℝ)) ^ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Real.exp_le_one_iff]; linarith
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hexp : M / (2 * m) ≤ Real.exp (M / (2 * m)) := by
    linarith [Real.add_one_le_exp (M / (2 * m))]
  have hpow : (M / (2 * m)) ^ m ≤ Real.exp (M / 2) := by
    have h1 := pow_le_pow_left₀ (by positivity) hexp m
    rwa [← Real.exp_nat_mul, show (m : ℝ) * (M / (2 * m)) = M / 2 by field_simp] at h1
  have hexp_mul : Real.exp (-(M / 2)) * Real.exp (M / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc M ^ m * Real.exp (-(M / 2))
      = (2 * (m : ℝ)) ^ m * (M / (2 * m)) ^ m * Real.exp (-(M / 2)) := by
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero m (by positivity))]
    _ ≤ (2 * (m : ℝ)) ^ m * Real.exp (M / 2) * Real.exp (-(M / 2)) := by gcongr
    _ = (2 * (m : ℝ)) ^ m := by rw [mul_assoc, mul_comm (Real.exp (M / 2)), hexp_mul, mul_one]

/-- Fourth-order Euler–Maclaurin remainder limit:
$\lim_{\varepsilon \to 0^+} \int_0^\infty (x - \lfloor x \rfloor - 1/2) x^2 e^{-\varepsilon x^2}\,dx
= 1/360$. -/
theorem euler_maclaurin_remainder_tendsto :
    Tendsto (fun ε : ℝ ↦
      ∫ x in Ioi (0 : ℝ), (x - (Nat.floor x : ℝ) - 1 / 2) * plateG0 ε x)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 360 : ℝ)) := by
  have hIoi_hasSum : ∀ {f : ℝ → ℝ}, IntegrableOn f (Ioi (0 : ℝ)) →
      HasSum (fun k : ℕ ↦ ∫ u in (0 : ℝ)..1, f (k + u)) (∫ x in Ioi (0 : ℝ), f x) := by
    intro f hf
    let A : ℕ → Set ℝ := fun k ↦ Ico (k : ℝ) ((k + 1 : ℕ) : ℝ)
    have hA_meas : ∀ k, MeasurableSet (A k) := fun _ ↦ measurableSet_Ico
    have hA_disj : Pairwise fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂) := fun k₁ k₂ hne ↦
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        rcases Nat.lt_or_lt_of_ne hne with hlt | hlt
        · have : ((k₁ + 1 : ℕ) : ℝ) ≤ k₂ := by exact_mod_cast hlt
          linarith [hx₁.2, hx₂.1]
        · have : ((k₂ + 1 : ℕ) : ℝ) ≤ k₁ := by exact_mod_cast hlt
          linarith [hx₁.1, hx₂.2]
    have hA_univ : (⋃ k : ℕ, A k) = Ici (0 : ℝ) := by
      ext x
      refine ⟨fun hx ↦ let ⟨k, hk⟩ := mem_iUnion.mp hx; le_trans (Nat.cast_nonneg k) hk.1,
        fun (hx : 0 ≤ x) ↦ mem_iUnion.mpr ⟨Nat.floor x,
          ⟨Nat.floor_le hx, by simpa using Nat.lt_floor_add_one x⟩⟩⟩
    have hs := hasSum_integral_iUnion hA_meas hA_disj
      (by rw [hA_univ]; exact hf.congr_set_ae Ioi_ae_eq_Ici.symm)
    rw [hA_univ, integral_Ici_eq_integral_Ioi] at hs
    refine hs.congr_fun fun k ↦ ?_
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hk_le,
      intervalIntegral.integral_comp_add_left f (k : ℝ), add_zero,
      show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring]
  have hid_bound : ∀ ε : ℝ, 0 < ε →
      |(∫ x in Ioi (0 : ℝ), (x - (Nat.floor x : ℝ) - 1 / 2) * plateG0 ε x) - 1 / 360| ≤
        5584 * ε * (Real.sqrt (Real.pi / (ε / 2)) / 2) := by
    intro ε hε
    have hf0_int : IntegrableOn (fun x ↦ (x - (Nat.floor x : ℝ) - 1 / 2) * plateG0 ε x)
        (Ioi (0 : ℝ)) := by
      have hg0 : IntegrableOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-ε * x ^ 2)) (Ioi (0 : ℝ)) :=
        (integrableOn_rpow_mul_exp_neg_mul_sq hε (by norm_num : (-1 : ℝ) < 2)).congr_fun
          (fun x _ ↦ by norm_cast) measurableSet_Ioi
      have hm : Measurable fun x : ℝ ↦ (x - (Nat.floor x : ℝ) - 1 / 2) * plateG0 ε x :=
        ((measurable_id.sub measurable_natFloor_aux).sub_const _).mul
          (by unfold plateG0; fun_prop : Continuous (plateG0 ε)).measurable
      refine hg0.mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have hfr : |x - (Nat.floor x : ℝ) - 1 / 2| ≤ 1 := abs_le.mpr
        ⟨by linarith [Nat.floor_le hx.le], by linarith [Nat.lt_floor_add_one x]⟩
      rw [Real.norm_eq_abs, abs_mul, plateG0,
        abs_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_nonneg _))]
      exact (mul_le_mul_of_nonneg_right hfr (by positivity)).trans_eq (one_mul _)
    have hsum0 : HasSum (fun k : ℕ ↦ ∫ u in (0 : ℝ)..1, bernP1 u * plateG0 ε (k + u))
        (∫ x in Ioi (0 : ℝ), (x - (Nat.floor x : ℝ) - 1 / 2) * plateG0 ε x) := by
      refine (hIoi_hasSum hf0_int).congr_fun fun k ↦ intervalIntegral.integral_congr_ae ?_
      have hne1 : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [hne1] with u hu1 hu
      rw [uIoc_of_le zero_le_one] at hu
      have hfl : Nat.floor ((k : ℝ) + u) = k := (Nat.floor_eq_iff (by linarith [hu.1])).mpr
        ⟨by linarith [hu.1], by linarith [lt_of_le_of_ne hu.2 hu1]⟩
      simp only [bernP1, hfl]; ring
    have hibp : ∀ k : ℕ, ∫ u in (0 : ℝ)..1, bernP1 u * plateG0 ε (k + u) =
        (1 / 12) * (plateG0 ε (k + 1 : ℕ) - plateG0 ε k) -
          (1 / 720) * (plateG2 ε (k + 1 : ℕ) - plateG2 ε k) +
          ∫ u in (0 : ℝ)..1, bernP5 u * plateG4 ε (k + u) := fun k ↦ by
      have hint1 : IntervalIntegrable (fun u ↦ bernP1 u * plateG0 ε (k + u)) volume 0 1 :=
        (by unfold bernP1 plateG0; fun_prop : Continuous _).continuousOn.intervalIntegrable
      have hint2 : IntervalIntegrable (fun u ↦ bernP5 u * plateG4 ε (k + u)) volume 0 1 :=
        (by unfold bernP5 plateG4; fun_prop : Continuous _).continuousOn.intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ hasDerivAt_bernCombo ε k u) (hint1.sub hint2)
      rw [intervalIntegral.integral_sub hint1 hint2] at hftc
      have hval : (bernP2 1 * plateG0 ε (k + 1) - bernP3 1 * plateG1 ε (k + 1) +
            bernP4 1 * plateG2 ε (k + 1) - bernP5 1 * plateG3 ε (k + 1)) -
          (bernP2 0 * plateG0 ε (k + 0) - bernP3 0 * plateG1 ε (k + 0) +
            bernP4 0 * plateG2 ε (k + 0) - bernP5 0 * plateG3 ε (k + 0)) =
          (1 / 12) * (plateG0 ε (k + 1 : ℕ) - plateG0 ε k) -
            (1 / 720) * (plateG2 ε (k + 1 : ℕ) - plateG2 ε k) := by
        simp only [bernP2, bernP3, bernP4, bernP5, Nat.cast_add, Nat.cast_one]; norm_num; ring
      linarith
    have hsumm_exp : Summable fun k : ℕ ↦ Real.exp (-(ε / 2) * (k : ℝ) ^ 2) := by
      have hgeo : Summable fun k : ℕ ↦ (Real.exp (-(ε / 2))) ^ k :=
        summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
      refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hgeo
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        rcases k with _ | k
        · norm_num
        · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith [half_pos hε]
    let g0 : ℕ → ℝ := fun k ↦ plateG0 ε k
    let g2 : ℕ → ℝ := fun k ↦ plateG2 ε k
    have hsumm_g0 : Summable g0 := by
      refine Summable.of_norm_bounded (hsumm_exp.mul_left (4 / ε)) fun k ↦ ?_
      rw [Real.norm_of_nonneg (by dsimp only [g0, plateG0]; positivity)]
      dsimp only [g0, plateG0]
      have h1 := poly_exp_half_bound 1 (by positivity : 0 ≤ ε * (k : ℝ) ^ 2)
      have hexp : Real.exp (-ε * (k : ℝ) ^ 2) =
          Real.exp (-(ε * (k : ℝ) ^ 2 / 2)) * Real.exp (-(ε / 2) * (k : ℝ) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp, ← mul_assoc]
      have hbd1 : (k : ℝ) ^ 2 * Real.exp (-(ε * (k : ℝ) ^ 2 / 2)) ≤ 4 / ε := by
        calc (k : ℝ) ^ 2 * Real.exp (-(ε * (k : ℝ) ^ 2 / 2))
            = ε⁻¹ * ((ε * (k : ℝ) ^ 2) ^ 1 * Real.exp (-(ε * (k : ℝ) ^ 2 / 2))) := by field_simp
          _ ≤ ε⁻¹ * (2 * ((1 : ℕ) : ℝ)) ^ 1 := by gcongr
          _ ≤ 4 / ε := by norm_num; rw [div_eq_mul_inv]; linarith [inv_nonneg.mpr hε.le]
      exact mul_le_mul_of_nonneg_right hbd1 (Real.exp_nonneg _)
    have hsumm_g2 : Summable g2 := by
      refine Summable.of_norm_bounded (hsumm_exp.mul_left 88) fun k ↦ ?_
      rw [Real.norm_eq_abs]; dsimp only [g2, plateG2]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      set M := ε * (k : ℝ) ^ 2
      have hM : 0 ≤ M := by positivity
      have hexp : Real.exp (-ε * (k : ℝ) ^ 2) =
          Real.exp (-(M / 2)) * Real.exp (-(ε / 2) * (k : ℝ) ^ 2) := by
        rw [← Real.exp_add]; congr 1; simp only [M]; ring
      have h0 : Real.exp (-(M / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h1 : M * Real.exp (-(M / 2)) ≤ 2 := by simpa using poly_exp_half_bound 1 hM
      have h2 : M ^ 2 * Real.exp (-(M / 2)) ≤ 16 := by
        have := poly_exp_half_bound 2 hM; norm_num at this; exact this
      have ha : |2 - 10 * M + 4 * M ^ 2| ≤ 2 + 10 * M + 4 * M ^ 2 :=
        (abs_add_le _ _).trans (add_le_add ((abs_sub 2 _).trans (by
          rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)]))
          (by rw [abs_of_nonneg (by positivity)]))
      have hbd : |2 - 10 * M + 4 * M ^ 2| * Real.exp (-(M / 2)) ≤ 88 := by
        have := mul_le_mul_of_nonneg_right ha (Real.exp_nonneg (-(M / 2))); linarith
      rw [hexp, ← mul_assoc]
      calc |2 - 10 * ε * (k : ℝ) ^ 2 + 4 * ε ^ 2 * (k : ℝ) ^ 4| * Real.exp (-(M / 2)) *
              Real.exp (-(ε / 2) * (k : ℝ) ^ 2)
          = (|2 - 10 * M + 4 * M ^ 2| * Real.exp (-(M / 2))) *
              Real.exp (-(ε / 2) * (k : ℝ) ^ 2) := by simp only [M]; ring_nf
        _ ≤ 88 * Real.exp (-(ε / 2) * (k : ℝ) ^ 2) := by gcongr
    have hg4_exp : ∀ x ≥ 0, |plateG4 ε x| ≤ 5584 * ε * Real.exp (-(ε / 2) * x ^ 2) := fun x hx ↦ by
      set M := ε * x ^ 2
      have hM : 0 ≤ M := by positivity
      have hexp : Real.exp (-ε * x ^ 2) =
          Real.exp (-(M / 2)) * Real.exp (-(ε / 2) * x ^ 2) := by
        rw [← Real.exp_add]; congr 1; simp only [M]; ring
      have h0 : Real.exp (-(M / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h1 : M * Real.exp (-(M / 2)) ≤ 2 := by simpa using poly_exp_half_bound 1 hM
      have h2 : M ^ 2 * Real.exp (-(M / 2)) ≤ 16 := by
        have := poly_exp_half_bound 2 hM; norm_num at this; exact this
      have h3 : M ^ 3 * Real.exp (-(M / 2)) ≤ 216 := by
        have := poly_exp_half_bound 3 hM; norm_num at this; exact this
      have ha : |-24 + 156 * M - 112 * M ^ 2 + 16 * M ^ 3| ≤
          24 + 156 * M + 112 * M ^ 2 + 16 * M ^ 3 :=
        (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
          ((abs_add_le _ _).trans (by rw [abs_neg, abs_of_nonneg (by norm_num),
            abs_of_nonneg (by positivity)]))
          (by rw [abs_of_nonneg (by positivity)]))) (by rw [abs_of_nonneg (by positivity)]))
      have hpoly : |-24 + 156 * M - 112 * M ^ 2 + 16 * M ^ 3| * Real.exp (-(M / 2)) ≤ 5584 := by
        have := mul_le_mul_of_nonneg_right ha (Real.exp_nonneg (-(M / 2))); linarith
      rw [plateG4, abs_mul, abs_of_pos (Real.exp_pos _), hexp]
      calc |-24 * ε + 156 * ε ^ 2 * x ^ 2 - 112 * ε ^ 3 * x ^ 4 + 16 * ε ^ 4 * x ^ 6| *
              (Real.exp (-(M / 2)) * Real.exp (-(ε / 2) * x ^ 2))
          = ε * (|-24 + 156 * M - 112 * M ^ 2 + 16 * M ^ 3| * Real.exp (-(M / 2))) *
              Real.exp (-(ε / 2) * x ^ 2) := by
            rw [show -24 * ε + 156 * ε ^ 2 * x ^ 2 - 112 * ε ^ 3 * x ^ 4 + 16 * ε ^ 4 * x ^ 6 =
              ε * (-24 + 156 * M - 112 * M ^ 2 + 16 * M ^ 3) by simp only [M]; ring,
              abs_mul, abs_of_pos hε]; ring
        _ ≤ ε * 5584 * Real.exp (-(ε / 2) * x ^ 2) := by gcongr
        _ = 5584 * ε * Real.exp (-(ε / 2) * x ^ 2) := by ring
    have hexp_half_sum := hIoi_hasSum (integrable_exp_neg_mul_sq (half_pos hε)).integrableOn
    have hrem_le : ∀ k : ℕ, ‖∫ u in (0 : ℝ)..1, bernP5 u * plateG4 ε (k + u)‖ ≤
        5584 * ε * ∫ u in (0 : ℝ)..1, Real.exp (-(ε / 2) * (k + u) ^ 2) := fun k ↦
      (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
        ((intervalIntegral.integral_mono_on zero_le_one
          (by unfold bernP5 plateG4; fun_prop : Continuous _).continuousOn.norm.intervalIntegrable
          (by fun_prop : Continuous _).continuousOn.intervalIntegrable fun u hu ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (bernP5_abs_le_one hu.1 hu.2)
              (hg4_exp (k + u) (by linarith [hu.1, Nat.cast_nonneg (α := ℝ) k]))
              (abs_nonneg _) zero_le_one).trans_eq (one_mul _)).trans_eq
          (intervalIntegral.integral_const_mul _ _))
    have hsumm_rem : Summable fun k : ℕ ↦ ∫ u in (0 : ℝ)..1, bernP5 u * plateG4 ε (k + u) :=
      Summable.of_norm_bounded (hexp_half_sum.summable.mul_left (5584 * ε)) hrem_le
    have ht0 : ∑' k : ℕ, (g0 (k + 1) - g0 k) = -g0 0 := by
      change ∑' k : ℕ, ((g0 ∘ Nat.succ) k - g0 k) = -g0 0
      rw [(hsumm_g0.comp_injective Nat.succ_injective).tsum_sub hsumm_g0,
        hsumm_g0.tsum_eq_zero_add]
      simp only [Function.comp_apply]; ring
    have ht2 : ∑' k : ℕ, (g2 (k + 1) - g2 k) = -g2 0 := by
      change ∑' k : ℕ, ((g2 ∘ Nat.succ) k - g2 k) = -g2 0
      rw [(hsumm_g2.comp_injective Nat.succ_injective).tsum_sub hsumm_g2,
        hsumm_g2.tsum_eq_zero_add]
      simp only [Function.comp_apply]; ring
    have hcomb_eq : (∫ x in Ioi (0 : ℝ), (x - (Nat.floor x : ℝ) - 1 / 2) * plateG0 ε x) - 1 / 360 =
        ∑' k : ℕ, ∫ u in (0 : ℝ)..1, bernP5 u * plateG4 ε (k + u) := by
      have hs0 := ((hsumm_g0.comp_injective Nat.succ_injective).sub hsumm_g0).mul_left (1 / 12)
      have hs2 := ((hsumm_g2.comp_injective Nat.succ_injective).sub hsumm_g2).mul_left (1 / 720)
      have hts : ∫ x in Ioi (0 : ℝ), (x - (Nat.floor x : ℝ) - 1 / 2) * plateG0 ε x =
          ∑' k : ℕ, (1 / 12 * ((g0 ∘ Nat.succ) k - g0 k) -
            1 / 720 * ((g2 ∘ Nat.succ) k - g2 k) +
            ∫ u in (0 : ℝ)..1, bernP5 u * plateG4 ε (k + u)) := by
        rw [← hsum0.tsum_eq, tsum_congr hibp]; rfl
      rw [hts, (hs0.sub hs2).tsum_add hsumm_rem, hs0.tsum_sub hs2, tsum_mul_left, tsum_mul_left]
      have h00 : g0 0 = 0 := by simp [g0, plateG0]
      have h20 : g2 0 = 2 := by simp [g2, plateG2]
      have ht0' : ∑' k : ℕ, ((g0 ∘ Nat.succ) k - g0 k) = -g0 0 := ht0
      have ht2' : ∑' k : ℕ, ((g2 ∘ Nat.succ) k - g2 k) = -g2 0 := ht2
      rw [ht0', ht2', h00, h20]; ring
    rw [hcomb_eq]
    calc |∑' k : ℕ, ∫ u in (0 : ℝ)..1, bernP5 u * plateG4 ε (k + u)|
        ≤ ∑' k : ℕ, ‖∫ u in (0 : ℝ)..1, bernP5 u * plateG4 ε (k + u)‖ :=
          norm_tsum_le_tsum_norm hsumm_rem.norm
      _ ≤ ∑' k : ℕ, (5584 * ε * ∫ u in (0 : ℝ)..1, Real.exp (-(ε / 2) * (k + u) ^ 2)) :=
          Summable.tsum_le_tsum hrem_le hsumm_rem.norm (hexp_half_sum.summable.mul_left _)
      _ = 5584 * ε * (Real.sqrt (Real.pi / (ε / 2)) / 2) := by
          rw [tsum_mul_left, hexp_half_sum.tsum_eq, integral_gaussian_Ioi (ε / 2)]
  have hbd_tend : Tendsto (fun ε : ℝ ↦ 5584 * ε * (Real.sqrt (Real.pi / (ε / 2)) / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have heq : (fun ε : ℝ ↦ 5584 * ε * (Real.sqrt (Real.pi / (ε / 2)) / 2)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε : ℝ ↦ 2792 * Real.sqrt (2 * Real.pi) * Real.sqrt ε := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hεs : ε / Real.sqrt ε = Real.sqrt ε := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hε).ne', Real.mul_self_sqrt hε.le]
      rw [div_div_eq_mul_div, mul_comm Real.pi 2, Real.sqrt_div (by positivity)]
      calc 5584 * ε * (Real.sqrt (2 * Real.pi) / Real.sqrt ε / 2)
          = 2792 * Real.sqrt (2 * Real.pi) * (ε / Real.sqrt ε) := by ring
        _ = 2792 * Real.sqrt (2 * Real.pi) * Real.sqrt ε := by rw [hεs]
    refine Tendsto.congr' heq.symm ?_
    have ht0 : Tendsto (fun ε : ℝ ↦ 2792 * Real.sqrt (2 * Real.pi) * Real.sqrt ε) (𝓝 (0 : ℝ))
        (𝓝 (2792 * Real.sqrt (2 * Real.pi) * Real.sqrt 0)) :=
      (continuous_const.mul Real.continuous_sqrt).tendsto 0
    rw [Real.sqrt_zero, mul_zero] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd_tend
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Real.norm_eq_abs]; exact hid_bound ε hε

end Papers.arxiv_2605_06693

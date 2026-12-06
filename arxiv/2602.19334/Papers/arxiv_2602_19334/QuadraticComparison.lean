module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Victoria Grushkovskaya,
   Sebastian Eisner, "Implementation of Time-Varying Controllers for a Nonholonomic Mobile
   Robot: Experimental Studies", arXiv:2602.19334, https://arxiv.org/abs/2602.19334, DOI:
   https://doi.org/10.1007/978-3-032-32210-4_16. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19334.QuadraticCandidates

import Papers.arxiv_2602_19334.QuadratureBounds
import TauCeti.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Strict Monotonicity of $V_\alpha$ and Certified Table Enclosures

Completes Section 3, lines 217–252 of `arXiv:2602.19334` (Table `\ref{tab:V}` and Eq.
`\eqref{V_alpha}`): analytic strict monotonicity of $J_{[-1,1]^3}[V_\alpha]$ in $\alpha > 0$,
the decreasing sequence $J_{[-1,1]^3}[V_{10}] < J_{[-1,1]^3}[V_4] < J_{[-1,1]^3}[V_2] <
J_{[-1,1]^3}[V_1] = 1/3$, complete comparison of all six non-isotropic Table 1 rows with $1/3$,
and certified 4-decimal numerical enclosures for all Table 1 rows and $V_2, V_4, V_{10}$ under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_19334

open MeasureTheory

section AnisotropicMonotonicity

/-- $J_{[-1,1]^3}[V_\alpha]$ is strictly decreasing in $\alpha > 0$. -/
theorem strictAnti_admissibilityMeasure_quadraticPotential {α β : ℝ}
    (hα : 0 < α) (hαβ : α < β) :
    admissibilityMeasure unitCube Set.univ 2 (quadraticPotential β) <
      admissibilityMeasure unitCube Set.univ 2 (quadraticPotential α) := by
  have hβ : 0 < β := lt_trans hα hαβ
  have hscale : ∀ {γ : ℝ}, 0 < γ →
      quadraticPotential γ = fun x ↦ γ * diagQuadraticPotential 1 (1 / γ ^ 2) 1 x := by
    intro γ hγ; ext x; simp only [quadraticPotential_apply, diagQuadraticPotential_apply]
    field_simp [hγ.ne']
  rw [hscale hβ, hscale hα,
    admissibilityMeasure_univ_smul measurableSet_unitCube 2 β hβ.ne',
    admissibilityMeasure_univ_smul measurableSet_unitCube 2 α hα.ne']
  exact strictMono_admissibilityMeasure_diagQuadratic_c₂ zero_lt_one (by positivity)
    (one_div_lt_one_div_of_lt (sq_pos_of_pos hα) (sq_lt_sq' (by linarith) hαβ)) zero_lt_one

/-- Strict ordering of the experimental potentials $V_{10}, V_4, V_2, V_1$ on $[-1, 1]^3$. -/
theorem admissibilityMeasure_unitCube_experimental_decreasing :
    admissibilityMeasure unitCube Set.univ 2 (quadraticPotential 10) <
      admissibilityMeasure unitCube Set.univ 2 (quadraticPotential 4) ∧
    admissibilityMeasure unitCube Set.univ 2 (quadraticPotential 4) <
      admissibilityMeasure unitCube Set.univ 2 (quadraticPotential 2) ∧
    admissibilityMeasure unitCube Set.univ 2 (quadraticPotential 2) <
      admissibilityMeasure unitCube Set.univ 2 isotropicQuadraticPotential ∧
    admissibilityMeasure unitCube Set.univ 2 isotropicQuadraticPotential = 1 / 3 := by
  refine ⟨strictAnti_admissibilityMeasure_quadraticPotential (by norm_num) (by norm_num),
    strictAnti_admissibilityMeasure_quadraticPotential (by norm_num) (by norm_num), ?_,
    admissibilityMeasure_unitCube_isotropic⟩
  change admissibilityMeasure unitCube Set.univ 2 (quadraticPotential 2) <
    admissibilityMeasure unitCube Set.univ 2 (quadraticPotential 1)
  exact strictAnti_admissibilityMeasure_quadraticPotential (by norm_num) (by norm_num)

end AnisotropicMonotonicity

section TaylorAndPyramidReduction

private noncomputable def sinSqPoly5 (z : ℝ) : ℝ :=
  z ^ 2 - z ^ 4 / 3 + 2 * z ^ 6 / 45 - z ^ 8 / 315 + 2 * z ^ 10 / 14175

private noncomputable def trigTail : ℕ → ℝ → ℝ
  | 0, x => 1 - Real.cos x
  | 1, x => x - Real.sin x
  | n + 2, x => x ^ (n + 2) / ((n + 2).factorial : ℝ) - trigTail n x

private lemma trigTail_zero (n : ℕ) : trigTail n 0 = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [trigTail]
    | 1 => simp [trigTail]
    | k + 2 => simp [trigTail, ih k (by omega)]

private lemma hasDerivAt_trigTail (n : ℕ) (x : ℝ) :
    HasDerivAt (trigTail (n + 1)) (trigTail n x) x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simpa [trigTail] using (hasDerivAt_id x).fun_sub (Real.hasDerivAt_sin x)
    | 1 =>
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / ((2 : ℕ).factorial : ℝ)) x x := by
        simpa [Nat.factorial] using (hasDerivAt_pow 2 x).div_const 2
      simpa [trigTail] using h1.fun_sub (by
        simpa [trigTail] using (hasDerivAt_const x (1 : ℝ)).fun_sub (Real.hasDerivAt_cos x))
    | k + 2 =>
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (k + 3) / ((k + 3).factorial : ℝ))
          (x ^ (k + 2) / ((k + 2).factorial : ℝ)) x := by
        have hk : (k + 3 : ℝ) ≠ 0 := by positivity
        have hfac : ((k + 3).factorial : ℝ) = (k + 3 : ℝ) * ((k + 2).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        refine ((hasDerivAt_pow (k + 3) x).div_const ((k + 3).factorial : ℝ)).congr_deriv ?_
        rw [hfac]; push_cast; field_simp [hk]
      simpa [trigTail] using hpow.fun_sub (ih k (by omega))

private lemma trigTail_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ trigTail n x := by
  induction n generalizing x with
  | zero => simp only [trigTail]; linarith [Real.cos_le_one x]
  | succ k ih =>
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t _ ↦ (hasDerivAt_trigTail k t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_trigTail k t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have h' : t ∈ Set.Ioo 0 x := by simpa [interior_Icc] using ht
        rw [(hasDerivAt_trigTail k t).deriv]; exact ih h'.1.le)
    rw [← trigTail_zero (k + 1)]
    exact hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx

private lemma sinSqPoly5_sub_sin_sq_bounds (z : ℝ) :
    0 ≤ sinSqPoly5 z - Real.sin z ^ 2 ∧
      sinSqPoly5 z - Real.sin z ^ 2 ≤ (2 / 467775 : ℝ) * z ^ 12 := by
  have h10 := trigTail_nonneg 10 (x := 2 * |z|) (by positivity)
  have h12 := trigTail_nonneg 12 (x := 2 * |z|) (by positivity)
  have hcos : Real.cos (2 * |z|) = 1 - 2 * Real.sin z ^ 2 := by
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz, Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq z]
    · rw [abs_of_neg hz, mul_neg, Real.cos_neg, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq z]
  have hpow : ∀ k : ℕ, |z| ^ (2 * k) = z ^ (2 * k) := fun k ↦ by
    rw [pow_mul, pow_mul, sq_abs]
  have h10' : trigTail 10 (2 * |z|) = 2 * (sinSqPoly5 z - Real.sin z ^ 2) := by
    simp only [trigTail, sinSqPoly5, Nat.factorial]; rw [hcos]; push_cast
    rw [show (2 * |z|) ^ 10 = 1024 * |z| ^ 10 by ring,
      show (2 * |z|) ^ 8 = 256 * |z| ^ 8 by ring, show (2 * |z|) ^ 6 = 64 * |z| ^ 6 by ring,
      show (2 * |z|) ^ 4 = 16 * |z| ^ 4 by ring, show (2 * |z|) ^ 2 = 4 * |z| ^ 2 by ring,
      hpow 1, hpow 2, hpow 3, hpow 4, hpow 5]; ring
  have h12' : trigTail 12 (2 * |z|) =
      (4 / 467775 : ℝ) * z ^ 12 - 2 * (sinSqPoly5 z - Real.sin z ^ 2) := by
    simp only [trigTail, sinSqPoly5, Nat.factorial]; rw [hcos]; push_cast
    rw [show (2 * |z|) ^ 12 = 4096 * |z| ^ 12 by ring,
      show (2 * |z|) ^ 10 = 1024 * |z| ^ 10 by ring, show (2 * |z|) ^ 8 = 256 * |z| ^ 8 by ring,
      show (2 * |z|) ^ 6 = 64 * |z| ^ 6 by ring, show (2 * |z|) ^ 4 = 16 * |z| ^ 4 by ring,
      show (2 * |z|) ^ 2 = 4 * |z| ^ 2 by ring,
      hpow 1, hpow 2, hpow 3, hpow 4, hpow 5, hpow 6]; ring
  exact ⟨by linarith, by linarith⟩

private lemma integral_even_neg_one_one {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-1) 1) (heven : ∀ x : ℝ, g (-x) = g x) :
    (∫ x in (-1 : ℝ)..1, g x) = 2 * ∫ x in (0 : ℝ)..1, g x := by
  have hg1 : IntervalIntegrable g volume (-1) 0 :=
    hg.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hg2 : IntervalIntegrable g volume 0 1 :=
    hg.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hg1 hg2
  have hneg : (∫ x in (-1 : ℝ)..0, g x) = ∫ x in (0 : ℝ)..1, g x := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (f := g)
    simp only [neg_zero] at h
    have hc : (∫ x in (0 : ℝ)..1, g (-x)) = ∫ x in (0 : ℝ)..1, g x :=
      intervalIntegral.integral_congr fun x _ ↦ heven x
    linarith
  linarith

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b ∧
      (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert i s hi ih =>
    have ⟨hsi, hseq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hi' := hf i (Finset.mem_insert_self i s)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hi'.add hsi, (intervalIntegral.integral_add hi' hsi).trans (by rw [hseq])⟩

private lemma setIntegral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) S μ ∧
      (∫ x in S, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x in S, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert i s hi ih =>
    have ⟨hsi, hseq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hi' := hf i (Finset.mem_insert_self i s)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hi'.add hsi, (integral_add hi' hsi).trans (by rw [hseq])⟩

private lemma finThreeArrow_mp :
    MeasurePreserving (TauCeti.finThreeArrow (β := ℝ)).symm
      (volume.prod (volume.prod volume)) volume := by
  simpa [MeasureTheory.volume_pi] using
    (TauCeti.measurePreserving_finThreeArrow (volume : Measure ℝ)).symm

private lemma vol_Icc_prod2_ne_top (a b : ℝ) :
    ((volume : Measure ℝ).prod (volume : Measure ℝ)) (Set.Icc a b ×ˢ Set.Icc a b) ≠ ⊤ := by
  rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (by simp) (by simp)

private lemma vol_Icc_prod3_ne_top (a b : ℝ) :
    ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ)))
      (Set.Icc a b ×ˢ (Set.Icc a b ×ˢ Set.Icc a b)) ≠ ⊤ := by
  rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) (by simp))

private lemma integral_cubePi_to_01 {f : ℝ → ℝ → ℝ → ℝ}
    (hmeas : Measurable (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    {M : ℝ} (hbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      ∀ z ∈ Set.Icc (-1 : ℝ) 1, ‖f x y z‖ ≤ M)
    (he0 : ∀ x y z : ℝ, f (-x) y z = f x y z)
    (he1 : ∀ x y z : ℝ, f x (-y) z = f x y z)
    (he2 : ∀ x y z : ℝ, f x y (-z) = f x y z) :
    (1 / 8 : ℝ) * (∫ y in cubePi, f (y 0) (y 1) (y 2)) =
      ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1),
        f p.1 p.2.1 p.2.2 := by
  let I := Set.Icc (-1 : ℝ) 1
  have hpre : (TauCeti.finThreeArrow (β := ℝ)).symm ⁻¹' cubePi = I ×ˢ (I ×ˢ I) := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_preimage, mem_cubePi_iff, TauCeti.finThreeArrow_symm_apply,
      Set.mem_prod, I]
    exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  have h3 : (∫ y in cubePi, f (y 0) (y 1) (y 2)) =
      ∫ p in I ×ˢ (I ×ˢ I), f p.1 p.2.1 p.2.2 := by
    have h1 := (finThreeArrow_mp.setIntegral_preimage_emb
      (TauCeti.finThreeArrow (β := ℝ)).symm.measurableEmbedding
      (fun y : Fin 3 → ℝ ↦ f (y 0) (y 1) (y 2)) cubePi).symm
    rw [hpre] at h1
    rw [MeasureTheory.Measure.volume_eq_prod ℝ (ℝ × ℝ), MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
    exact h1.trans (setIntegral_congr_fun
      (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
      fun p _ ↦ by simp [TauCeti.finThreeArrow_symm_apply])
  have hiter : ∀ (a b : ℝ) (hab : a ≤ b), -1 ≤ a → b ≤ 1 →
      (∫ p in Set.Icc a b ×ˢ (Set.Icc a b ×ˢ Set.Icc a b), f p.1 p.2.1 p.2.2) =
        ∫ x in a..b, ∫ y in a..b, ∫ z in a..b, f x y z := fun a b hab ha hb ↦ by
    have hsub : Set.Icc a b ⊆ I := Set.Icc_subset_Icc ha hb
    have hint : IntegrableOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)
        (Set.Icc a b ×ˢ (Set.Icc a b ×ˢ Set.Icc a b))
        ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) :=
      IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (vol_Icc_prod3_ne_top a b))
        hmeas.aestronglyMeasurable M (by
          filter_upwards [ae_restrict_mem
            (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))] with p hp
          exact hbnd p.1 (hsub hp.1) p.2.1 (hsub hp.2.1) p.2.2 (hsub hp.2.2))
    rw [MeasureTheory.Measure.volume_eq_prod ℝ (ℝ × ℝ), MeasureTheory.setIntegral_prod _ hint,
      intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hint2 : IntegrableOn (fun q : ℝ × ℝ ↦ f x q.1 q.2) (Set.Icc a b ×ˢ Set.Icc a b)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (vol_Icc_prod2_ne_top a b))
        (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M (by
          filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
          exact hbnd x (hsub ⟨hx.1.le, hx.2⟩) q.1 (hsub hq.1) q.2 (hsub hq.2))
    rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ, MeasureTheory.setIntegral_prod _ hint2,
      intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [h3, hiter (-1) 1 (by norm_num) le_rfl le_rfl, hiter 0 1 zero_le_one (by norm_num) le_rfl]
  have hI_z : ∀ x ∈ I, ∀ y ∈ I, IntervalIntegrable (fun z ↦ f x y z) volume (-1) 1 :=
    fun x hx y hy ↦ by
      have hm : Measurable (fun z : ℝ ↦ f x y z) :=
        hmeas.comp ((measurable_const (a := x)).prodMk ((measurable_const (a := y)).prodMk
          measurable_id))
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable M (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
        exact hbnd x hx y hy z ⟨hz.1.le, hz.2⟩)
  have hI_y : ∀ x ∈ I,
      IntervalIntegrable (fun y ↦ ∫ z in (0 : ℝ)..1, f x y z) volume (-1) 1 := fun x hx ↦ by
    have hsm : StronglyMeasurable (fun y : ℝ ↦ ∫ z in (0 : ℝ)..1, f x y z) := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      exact StronglyMeasurable.integral_prod_right
        (hmeas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
      (IntegrableOn.of_bound (by simp) hsm.aestronglyMeasurable (max M 0) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun z ↦ f x y z) (C := max M 0) fun z hz ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hz
        exact le_trans (hbnd x hx y ⟨hy.1.le, hy.2⟩ z ⟨by linarith [hz.1], hz.2⟩) (le_max_left M 0)
  have hI_x : IntervalIntegrable
      (fun x ↦ ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f x y z) volume (-1) 1 := by
    have hsm1 : StronglyMeasurable (fun q : ℝ × ℝ ↦ ∫ z in Set.Ioc (0 : ℝ) 1, f q.1 q.2 z) := by
      have hmeas' : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ f p.1.1 p.1.2 p.2) :=
        hmeas.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact StronglyMeasurable.integral_prod_right hmeas'.stronglyMeasurable
    have hsm : StronglyMeasurable
        (fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f x y z) := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      exact StronglyMeasurable.integral_prod_right hsm1
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
      (IntegrableOn.of_bound (by simp) hsm.aestronglyMeasurable (max M 0) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun y ↦ ∫ z in (0 : ℝ)..1, f x y z) (C := max M 0) fun y hy ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hy
        simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (f := fun z ↦ f x y z) (C := max M 0) fun z hz ↦ by
            rw [Set.uIoc_of_le zero_le_one] at hz
            exact le_trans (hbnd x ⟨hx.1.le, hx.2⟩ y ⟨by linarith [hy.1], hy.2⟩ z
              ⟨by linarith [hz.1], hz.2⟩) (le_max_left M 0)
  have hc2 : (∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, ∫ z in (-1 : ℝ)..1, f x y z) =
      ∫ x in (-1 : ℝ)..1, (4 * ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f x y z) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have hc1 : (∫ y in (-1 : ℝ)..1, ∫ z in (-1 : ℝ)..1, f x y z) =
          ∫ y in (-1 : ℝ)..1, (2 * ∫ z in (0 : ℝ)..1, f x y z) :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
          exact integral_even_neg_one_one (hI_z x hx y hy) (he2 x y)
      rw [hc1, intervalIntegral.integral_const_mul,
        integral_even_neg_one_one (hI_y x hx) fun y ↦
          intervalIntegral.integral_congr fun z _ ↦ he1 x y z]; ring
  rw [hc2, intervalIntegral.integral_const_mul,
    integral_even_neg_one_one hI_x fun x ↦
      intervalIntegral.integral_congr fun y _ ↦ intervalIntegral.integral_congr fun z _ ↦ he0 x y z]
  ring

private lemma integral_pyramid_x {f : ℝ → ℝ → ℝ → ℝ} {k : ℕ}
    (hmeas : Measurable (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    {M : ℝ} (hbnd : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ∀ z ∈ Set.Icc (0 : ℝ) 1, ‖f x y z‖ ≤ M)
    (hhom : ∀ r x y z : ℝ, 0 < r → f (r * x) (r * y) (r * z) = r ^ (2 * k) * f x y z) :
    (∫ p in {p : ℝ × ℝ × ℝ |
        p ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
        p.2.1 < p.1 ∧ p.2.2 < p.1}, f p.1 p.2.1 p.2.2) =
      (1 / (2 * (k : ℝ) + 3)) * ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f 1 y z := by
  let I0 := Set.Icc (0 : ℝ) 1
  let Q := I0 ×ˢ (I0 ×ˢ I0)
  let S : Set (ℝ × ℝ × ℝ) := {p | p ∈ Q ∧ p.2.1 < p.1 ∧ p.2.2 < p.1}
  have hQ_m : MeasurableSet Q :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hS_m : MeasurableSet S := hQ_m.inter
    ((measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_fst))
  have hind_int : IntegrableOn (S.indicator (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) Q
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
    refine IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (vol_Icc_prod3_ne_top 0 1))
      (hmeas.indicator hS_m).aestronglyMeasurable (max M 0) ?_
    filter_upwards [ae_restrict_mem hQ_m] with p hp
    by_cases hS : p ∈ S
    · rw [Set.indicator_of_mem hS]; exact le_trans (hbnd p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2)
        (le_max_left M 0)
    · rw [Set.indicator_of_notMem hS, norm_zero]; exact le_max_right M 0
  have h1 : (∫ p in S, f p.1 p.2.1 p.2.2) =
      ∫ p in Q, S.indicator (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) p := by
    have hsubSQ : S ⊆ Q := fun p hp ↦ hp.1
    rw [MeasureTheory.setIntegral_indicator hS_m, Set.inter_eq_right.mpr hsubSQ]
  rw [show {p : ℝ × ℝ × ℝ |
      p ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
      p.2.1 < p.1 ∧ p.2.2 < p.1} = S from rfl, h1, MeasureTheory.Measure.volume_eq_prod ℝ (ℝ × ℝ),
    MeasureTheory.setIntegral_prod _ hind_int, MeasureTheory.integral_Icc_eq_integral_Ioo]
  have hinner : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (∫ q in I0 ×ˢ I0, S.indicator (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (x, q)) =
        x ^ (2 * k + 2) * ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f 1 y z := fun x hx ↦ by
    have hx_pos : 0 < x := hx.1; have hx_le : x ≤ 1 := hx.2.le
    have hq_int : IntegrableOn (fun q : ℝ × ℝ ↦
          S.indicator (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (x, q)) (I0 ×ˢ I0)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      have hm : Measurable (fun q : ℝ × ℝ ↦
          S.indicator (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (x, q)) :=
        (hmeas.indicator hS_m).comp ((measurable_const (a := x)).prodMk measurable_id)
      refine IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (vol_Icc_prod2_ne_top 0 1))
        hm.aestronglyMeasurable (max M 0) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
      by_cases hS : (x, q) ∈ S
      · rw [Set.indicator_of_mem hS]
        exact le_trans (hbnd x ⟨hx_pos.le, hx_le⟩ q.1 hq.1 q.2 hq.2) (le_max_left M 0)
      · rw [Set.indicator_of_notMem hS, norm_zero]; exact le_max_right M 0
    rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ, MeasureTheory.setIntegral_prod _ hq_int,
      MeasureTheory.integral_Icc_eq_integral_Ioo]
    have hstep_y : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        (∫ z in I0, S.indicator (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (x, y, z)) =
          (Set.Ioo (0 : ℝ) x).indicator (fun y ↦ x * ∫ v in (0 : ℝ)..1, f x y (x * v)) y :=
      fun y hy ↦ by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioo]
        by_cases hyx : y < x
        · rw [Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) x) ⟨hy.1, hyx⟩]
          have hcongr : (∫ z in Set.Ioo (0 : ℝ) 1,
              S.indicator (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (x, y, z)) =
              ∫ z in Set.Ioo (0 : ℝ) 1, (Set.Ioo (0 : ℝ) x).indicator (fun z ↦ f x y z) z := by
            refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
            by_cases hzx : z < x
            · have hmemS : (x, y, z) ∈ S := ⟨⟨⟨hx_pos.le, hx_le⟩, ⟨hy.1.le, hy.2.le⟩,
                ⟨hz.1.le, hz.2.le⟩⟩, hyx, hzx⟩
              rw [Set.indicator_of_mem hmemS,
                Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) x) ⟨hz.1, hzx⟩]
            · rw [Set.indicator_of_notMem (s := S) (fun h ↦ hzx h.2.2),
                Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) x) (fun h ↦ hzx h.2)]
          rw [hcongr, MeasureTheory.setIntegral_indicator measurableSet_Ioo,
            Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right hx_le),
            ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hx_pos.le]
          have hcomp := intervalIntegral.integral_comp_mul_left
            (fun z ↦ f x y z) (a := (0 : ℝ)) (b := 1) hx_pos.ne'
          simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
          rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
        · rw [Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) x) (fun h ↦ hyx h.2)]
          have hzero : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
              S.indicator (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (x, y, z) = 0 := fun z _ ↦
            Set.indicator_of_notMem (s := S) (a := (x, y, z)) (fun h ↦ hyx h.2.1) _
          rw [setIntegral_congr_fun measurableSet_Ioo hzero, integral_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo hstep_y,
      MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right hx_le),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx_pos.le, intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun y ↦ ∫ v in (0 : ℝ)..1, f x y (x * v)) (a := (0 : ℝ)) (b := 1) hx_pos.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hhom_in : ∀ u : ℝ, (∫ v in (0 : ℝ)..1, f x (x * u) (x * v)) =
        x ^ (2 * k) * ∫ v in (0 : ℝ)..1, f 1 u v := fun u ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun v _ ↦ by simpa [mul_one] using hhom x 1 u v hx_pos
    simp_rw [hhom_in, intervalIntegral.integral_const_mul] at hcomp
    have hval : (∫ y in (0 : ℝ)..x, ∫ v in (0 : ℝ)..1, f x y (x * v)) =
        x * (x ^ (2 * k) * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f 1 u v) := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
    rw [hval]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const]
  have hpow_int : (∫ x in (0 : ℝ)..1, x ^ (2 * k + 2)) = 1 / (2 * (k : ℝ) + 3) := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ (2 * k + 3) / (2 * (k : ℝ) + 3)) (x ^ (2 * k + 2)) x :=
      fun x _ ↦ by
        have hk : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
        refine ((hasDerivAt_pow (2 * k + 3) x).div_const (2 * (k : ℝ) + 3)).congr_deriv ?_
        push_cast; field_simp [hk]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_pow (2 * k + 2)).intervalIntegrable _ _)]; simp
  rw [hpow_int]

private lemma integral_swap_01_of_int {h : ℝ → ℝ → ℝ}
    (hint : IntegrableOn (fun q : ℝ × ℝ ↦ h q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, h u v) =
      ∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, h u v := by
  have hint' : Integrable (fun q : ℝ × ℝ ↦ h q.1 q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    rwa [Measure.prod_restrict]
  have h1 := MeasureTheory.integral_prod (fun q : ℝ × ℝ ↦ h q.1 q.2) hint'
  have h2 := MeasureTheory.integral_prod_symm (fun q : ℝ × ℝ ↦ h q.1 q.2) hint'
  simp_rw [intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact h1.symm.trans h2

private lemma integral_01_homog_3pyramid {f : ℝ → ℝ → ℝ → ℝ} {k : ℕ}
    (hmeas : Measurable (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    {M : ℝ} (hbnd : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ∀ z ∈ Set.Icc (0 : ℝ) 1, ‖f x y z‖ ≤ M)
    (hhom : ∀ r x y z : ℝ, 0 < r → f (r * x) (r * y) (r * z) = r ^ (2 * k) * f x y z) :
    (∫ p in Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1), f p.1 p.2.1 p.2.2) =
      (1 / (2 * (k : ℝ) + 3)) *
        ((∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f 1 y z) +
         (∫ x in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f x 1 z) +
         (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f x y 1)) := by
  let I0 := Set.Icc (0 : ℝ) 1
  let Q := I0 ×ˢ (I0 ×ˢ I0)
  let Px : Set (ℝ × ℝ × ℝ) := {p | p ∈ Q ∧ p.2.1 < p.1 ∧ p.2.2 < p.1}
  let Py : Set (ℝ × ℝ × ℝ) := {p | p ∈ Q ∧ p.1 ≤ p.2.1 ∧ p.2.2 < p.2.1}
  let Pz : Set (ℝ × ℝ × ℝ) := {p | p ∈ Q ∧ p.1 ≤ p.2.2 ∧ p.2.1 ≤ p.2.2}
  have hQ_m : MeasurableSet Q :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hPy_m : MeasurableSet Py := hQ_m.inter
    ((measurableSet_le measurable_fst (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd)))
  have hPz_m : MeasurableSet Pz := hQ_m.inter
    ((measurableSet_le measurable_fst (measurable_snd.comp measurable_snd)).inter
      (measurableSet_le (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)))
  have hQ_eq : Q = Px ∪ Py ∪ Pz := by
    ext ⟨x, y, z⟩; constructor
    · intro hp
      rcases lt_or_ge y x with hyx | hxy
      · rcases lt_or_ge z x with hzx | hxz
        · exact Or.inl (Or.inl ⟨hp, hyx, hzx⟩)
        · exact Or.inr ⟨hp, hxz, le_trans hyx.le hxz⟩
      · rcases lt_or_ge z y with hzy | hyz
        · exact Or.inl (Or.inr ⟨hp, hxy, hzy⟩)
        · exact Or.inr ⟨hp, le_trans hxy hyz, hyz⟩
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd_xy : Disjoint Px Py := Set.disjoint_left.mpr fun p h1 h2 ↦ by linarith [h1.2.1, h2.2.1]
  have hd_xy_z : Disjoint (Px ∪ Py) Pz := Set.disjoint_left.mpr fun p h1 h2 ↦ by
    rcases h1 with h1 | h1 <;> linarith [h1.2.2, h2.2.1, h2.2.2]
  have hint_Q : IntegrableOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) Q := by
    rw [MeasureTheory.Measure.volume_eq_prod ℝ (ℝ × ℝ)]
    refine IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (vol_Icc_prod3_ne_top 0 1))
      hmeas.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hQ_m] with p hp; exact hbnd p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2
  have hsplit : (∫ p in Q, f p.1 p.2.1 p.2.2) =
      (∫ p in Px, f p.1 p.2.1 p.2.2) + (∫ p in Py, f p.1 p.2.1 p.2.2) +
        (∫ p in Pz, f p.1 p.2.1 p.2.2) := by
    rw [hQ_eq, setIntegral_union hd_xy_z hPz_m
        (hint_Q.mono_set (fun p hp ↦ by rw [hQ_eq]; exact Or.inl hp))
        (hint_Q.mono_set (fun p hp ↦ by rw [hQ_eq]; exact Or.inr hp)),
      setIntegral_union hd_xy hPy_m
        (hint_Q.mono_set (fun p hp ↦ by rw [hQ_eq]; exact Or.inl (Or.inl hp)))
        (hint_Q.mono_set (fun p hp ↦ by rw [hQ_eq]; exact Or.inl (Or.inr hp)))]
  have hdiag1 : volume {p : ℝ × ℝ × ℝ | p.1 = p.2.1} = 0 := by
    have hm : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 = p.2.1} :=
      measurableSet_eq_fun measurable_fst (measurable_fst.comp measurable_snd)
    rw [MeasureTheory.Measure.volume_eq_prod ℝ (ℝ × ℝ), MeasureTheory.Measure.volume_eq_prod ℝ ℝ,
      Measure.prod_apply hm]
    have h0 : ∀ a : ℝ, (volume.prod volume) {q : ℝ × ℝ | a = q.1} = 0 := fun a ↦ by
      have heq : {q : ℝ × ℝ | a = q.1} = {a} ×ˢ Set.univ := by ext ⟨b, c⟩; simp [eq_comm]
      rw [heq, Measure.prod_prod]; simp
    have hpre : ∀ a : ℝ, Prod.mk a ⁻¹' {p : ℝ × ℝ × ℝ | p.1 = p.2.1} = {q : ℝ × ℝ | a = q.1} :=
      fun _ ↦ rfl
    simp_rw [hpre, h0]; simp
  have hdiag2 : volume {p : ℝ × ℝ × ℝ | p.1 = p.2.2} = 0 := by
    have hm : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 = p.2.2} :=
      measurableSet_eq_fun measurable_fst (measurable_snd.comp measurable_snd)
    rw [MeasureTheory.Measure.volume_eq_prod ℝ (ℝ × ℝ), MeasureTheory.Measure.volume_eq_prod ℝ ℝ,
      Measure.prod_apply hm]
    have h0 : ∀ a : ℝ, (volume.prod volume) {q : ℝ × ℝ | a = q.2} = 0 := fun a ↦ by
      have heq : {q : ℝ × ℝ | a = q.2} = Set.univ ×ˢ {a} := by ext ⟨b, c⟩; simp [eq_comm]
      rw [heq, Measure.prod_prod]; simp
    have hpre : ∀ a : ℝ, Prod.mk a ⁻¹' {p : ℝ × ℝ × ℝ | p.1 = p.2.2} = {q : ℝ × ℝ | a = q.2} :=
      fun _ ↦ rfl
    simp_rw [hpre, h0]; simp
  have hae_sub : ∀ {A B : Set (ℝ × ℝ × ℝ)}, B ⊆ A → volume (A \ B) = 0 →
      A =ᵐ[volume] B := fun {A B} hsub hnull ↦
    Filter.eventuallyEqSet_iff.mpr (by
      rw [Filter.eventually_iff, mem_ae_iff]
      have heq : {x | x ∈ A ↔ x ∈ B}ᶜ = A \ B := by
        ext p; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_sdiff]
        exact ⟨fun h ↦ ⟨by_contra fun hn ↦ h ⟨fun h1 ↦ absurd h1 hn, fun h2 ↦ absurd (hsub h2) hn⟩,
          fun h2 ↦ h ⟨fun _ ↦ h2, fun _ ↦ hsub h2⟩⟩, fun ⟨h1, h2⟩ heq ↦ h2 (heq.mp h1)⟩
      rw [heq]; exact hnull)
  have hmp_swap : ∀ (e : Fin 3 ≃ Fin 3) (sw : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ),
      (∀ a b c : ℝ, sw (a, b, c) = (![a, b, c] (e 0), ![a, b, c] (e 1), ![a, b, c] (e 2))) →
      MeasurePreserving sw volume volume := fun e sw hsw ↦ by
    have hcomp := (TauCeti.measurePreserving_finThreeArrow (volume : Measure ℝ)).comp
      (((MeasureTheory.measurePreserving_piCongrLeft
          (fun _ : Fin 3 ↦ (volume : Measure ℝ)) e).symm _).comp
        (TauCeti.measurePreserving_finThreeArrow (volume : Measure ℝ)).symm)
    have hfun : (⇑(TauCeti.finThreeArrow (β := ℝ)) ∘
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) e).symm ∘
        ⇑(TauCeti.finThreeArrow (β := ℝ)).symm) = ⇑sw := by
      funext ⟨a, b, c⟩
      have hpi : ∀ i : Fin 3,
          (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) e).symm ![a, b, c] i =
            ![a, b, c] (e i) :=
        fun i ↦ Equiv.piCongrLeft_symm_apply (fun _ : Fin 3 ↦ ℝ) e ![a, b, c] i
      simp only [Function.comp_apply, TauCeti.finThreeArrow_apply, TauCeti.finThreeArrow_symm_apply,
        hpi, hsw]
    rw [MeasureTheory.Measure.volume_eq_prod ℝ (ℝ × ℝ), MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
    rw [← hfun]
    simpa only [MeasureTheory.volume_pi] using hcomp
  have hy_val : (∫ p in Py, f p.1 p.2.1 p.2.2) =
      (1 / (2 * (k : ℝ) + 3)) * ∫ x in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f x 1 z := by
    let sw : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ :=
      { toFun := fun p ↦ (p.2.1, p.1, p.2.2), invFun := fun p ↦ (p.2.1, p.1, p.2.2),
        left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl,
        measurable_toFun := (measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd)),
        measurable_invFun := (measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) }
    have hsw : MeasurePreserving sw volume volume :=
      hmp_swap (Equiv.swap 0 1) sw fun a b c ↦ by
        have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
        simp [sw, h2]
    rw [← hsw.setIntegral_preimage_emb sw.measurableEmbedding
      (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) Py]
    have hdiff : volume ((sw ⁻¹' Py) \ Px) = 0 :=
      measure_mono_null (by
        rintro ⟨a, b, c⟩ ⟨h1, h2⟩
        simp only [Set.mem_preimage, sw, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Py, Q, I0,
          Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc] at h1
        exact le_antisymm (not_lt.mp fun hlt ↦ h2 ⟨⟨h1.1.2.1, h1.1.1, h1.1.2.2⟩, hlt, h1.2.2⟩)
          h1.2.1) hdiag1
    have hsub' : Px ⊆ sw ⁻¹' Py := fun ⟨a, b, c⟩ h ↦
      ⟨⟨h.1.2.1, h.1.1, h.1.2.2⟩, h.2.1.le, h.2.2⟩
    change (∫ p in sw ⁻¹' Py, f p.2.1 p.1 p.2.2) = _
    rw [setIntegral_congr_set (hae_sub hsub' hdiff)]
    exact integral_pyramid_x (f := fun a b c ↦ f b a c)
      (hmeas.comp sw.measurable)
      (fun a ha b hb c hc ↦ hbnd b hb a ha c hc) (fun r a b c hr ↦ hhom r b a c hr)
  have hz_val : (∫ p in Pz, f p.1 p.2.1 p.2.2) =
      (1 / (2 * (k : ℝ) + 3)) * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f x y 1 := by
    let sw : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ :=
      { toFun := fun p ↦ (p.2.2, p.2.1, p.1), invFun := fun p ↦ (p.2.2, p.2.1, p.1),
        left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl,
        measurable_toFun := (measurable_snd.comp measurable_snd).prodMk
          ((measurable_fst.comp measurable_snd).prodMk measurable_fst),
        measurable_invFun := (measurable_snd.comp measurable_snd).prodMk
          ((measurable_fst.comp measurable_snd).prodMk measurable_fst) }
    have hsw : MeasurePreserving sw volume volume :=
      hmp_swap (Equiv.swap 0 2) sw fun a b c ↦ by
        have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
        simp [sw, h1]
    rw [← hsw.setIntegral_preimage_emb sw.measurableEmbedding
      (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) Pz]
    have hdiff : volume ((sw ⁻¹' Pz) \ Px) = 0 :=
      measure_mono_null (by
        rintro ⟨a, b, c⟩ ⟨h1, h2⟩
        simp only [Set.mem_preimage, sw, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Pz, Q, I0,
          Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc] at h1
        by_cases hba : b < a
        · right; exact le_antisymm
            (not_lt.mp fun hlt ↦ h2 ⟨⟨h1.1.2.2, h1.1.2.1, h1.1.1⟩, hba, hlt⟩) h1.2.1
        · left; exact le_antisymm (not_lt.mp hba) h1.2.2) (measure_union_null hdiag1 hdiag2)
    have hsub' : Px ⊆ sw ⁻¹' Pz := fun ⟨a, b, c⟩ h ↦
      ⟨⟨h.1.2.2, h.1.2.1, h.1.1⟩, h.2.2.le, h.2.1.le⟩
    change (∫ p in sw ⁻¹' Pz, f p.2.2 p.2.1 p.1) = _
    rw [setIntegral_congr_set (hae_sub hsub' hdiff), integral_pyramid_x (f := fun a b c ↦ f c b a)
      (hmeas.comp sw.measurable)
      (fun a ha b hb c hc ↦ hbnd c hc b hb a ha) (fun r a b c hr ↦ hhom r c b a hr)]
    have hm2 : Measurable (fun q : ℝ × ℝ ↦ f q.2 q.1 1) :=
      hmeas.comp (measurable_snd.prodMk (measurable_fst.prodMk (measurable_const (a := (1 : ℝ)))))
    have hint2 : IntegrableOn (fun q : ℝ × ℝ ↦ f q.2 q.1 1) (I0 ×ˢ I0)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (vol_Icc_prod2_ne_top 0 1))
        hm2.aestronglyMeasurable M (by
          filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
          exact hbnd q.2 hq.2 q.1 hq.1 1 ⟨zero_le_one, le_rfl⟩)
    rw [integral_swap_01_of_int hint2]
  rw [hsplit, integral_pyramid_x hmeas hbnd hhom, hy_val, hz_val]; ring

private lemma diagApprox1D_scale {s : ℝ} (hs : 0 < s) (A B C : ℝ) :
    diagApprox1D (s * A) (s * B) (s * C) = diagApprox1D A B C := by
  have hat_sc : ∀ β d : ℝ, atanInt (s * β) (s * d) = (1 / s) * atanInt β d := fun β d ↦ by
    rw [atanInt_eq, atanInt_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show s * β * t ^ 2 + s * d = s * (β * t ^ 2 + d) by ring]; field_simp [hs.ne']
  simp only [diagApprox1D_eq]
  have hx : ∀ z : ℝ, facePolyX (s * A) (s * C) z * atanInt (s * B) (s * A + s * C * z ^ 2) =
      facePolyX A C z * atanInt B (A + C * z ^ 2) := fun z ↦ by
    rw [show s * A + s * C * z ^ 2 = s * (A + C * z ^ 2) by ring, hat_sc,
      facePolyX_eq, facePolyX_eq]; field_simp [hs.ne']
  have hy : ∀ z : ℝ, facePolyY (s * B) (s * C) z * atanInt (s * A) (s * B + s * C * z ^ 2) =
      facePolyY B C z * atanInt A (B + C * z ^ 2) := fun z ↦ by
    rw [show s * B + s * C * z ^ 2 = s * (B + C * z ^ 2) by ring, hat_sc,
      facePolyY_eq, facePolyY_eq]; field_simp [hs.ne']
  have hz : ∀ z : ℝ, facePolyZ (s * B) (s * C) z * atanInt (s * A) (s * C + s * B * z ^ 2) =
      facePolyZ B C z * atanInt A (C + B * z ^ 2) := fun z ↦ by
    rw [show s * C + s * B * z ^ 2 = s * (C + B * z ^ 2) by ring, hat_sc,
      facePolyZ_eq, facePolyZ_eq]; field_simp [hs.ne']
  simp_rw [hx, hy, hz]

private lemma face_combine_6 {w : Fin 6 → ℝ} {F : Fin 6 → ℝ → ℝ → ℝ}
    (hF : ∀ i, Continuous (fun q : ℝ × ℝ ↦ F i q.1 q.2))
    {c P : ℝ → ℝ} {β α γ : ℝ} (hβ : 0 < β) (hα : 0 < α) (hγ : 0 < γ)
    (hc : Continuous c) (hP : Continuous P)
    (hpt : ∀ u v : ℝ, ∑ i : Fin 6, w i * F i u v =
      c v + P v * (1 / (β * u ^ 2 + (α + γ * v ^ 2)))) :
    (∑ i : Fin 6, w i * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, F i u v)) =
      (∫ v in (0 : ℝ)..1, c v) + ∫ v in (0 : ℝ)..1, P v * atanInt β (α + γ * v ^ 2) := by
  have hswap : ∀ i : Fin 6, (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, F i u v) =
      ∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, F i u v := fun i ↦
    integral_swap_01_of_int ((hF i).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc))
  have hci : ∀ i : Fin 6, Continuous (fun v : ℝ ↦ ∫ u in (0 : ℝ)..1, F i u v) := fun i ↦ by
    have hFu : Continuous (Function.uncurry (fun v u : ℝ ↦ F i u v)) :=
      (hF i).comp (continuous_snd.prodMk continuous_fst)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFu 0 1
  have hmul : ∀ i : Fin 6, w i * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, F i u v) =
      ∫ v in (0 : ℝ)..1, w i * ∫ u in (0 : ℝ)..1, F i u v := fun i ↦ by
    rw [hswap i, ← intervalIntegral.integral_const_mul]
  simp_rw [hmul]
  rw [← (intervalIntegral_finset_sum_aux Finset.univ fun i _ ↦
    ((hci i).const_mul (w i)).intervalIntegrable 0 1).2]
  have hinner : ∀ v : ℝ, (∑ i : Fin 6, w i * ∫ u in (0 : ℝ)..1, F i u v) =
      c v + P v * atanInt β (α + γ * v ^ 2) := fun v ↦ by
    simp_rw [← intervalIntegral.integral_const_mul]
    have hFi : ∀ i : Fin 6, IntervalIntegrable (fun u : ℝ ↦ w i * F i u v) volume 0 1 := fun i ↦
      (continuous_const.mul ((hF i).comp
        (continuous_id.prodMk (continuous_const (y := v))))).intervalIntegrable 0 1
    rw [← (intervalIntegral_finset_sum_aux Finset.univ fun i _ ↦ hFi i).2]
    simp_rw [hpt]
    have hi : IntervalIntegrable (fun u : ℝ ↦ P v * (1 / (β * u ^ 2 + (α +
      γ * v ^ 2)))) volume 0 1 :=
      (continuous_const.mul (continuous_const.div (by fun_prop)
        fun u ↦ (by positivity : 0 < β * u ^ 2 + (α + γ * v ^ 2)).ne')).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, atanInt_eq]; simp
  simp_rw [hinner]
  have hat : Continuous (fun v : ℝ ↦ atanInt β (α + γ * v ^ 2)) := by
    simp_rw [atanInt_eq]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_const.div (by fun_prop) fun q : ℝ × ℝ ↦
        (by positivity : 0 < β * q.2 ^ 2 + (α + γ * q.1 ^ 2)).ne') 0 1
  exact intervalIntegral.integral_add (hc.intervalIntegrable 0 1)
    ((hP.mul hat).intervalIntegrable 0 1)

private lemma admissibilityMeasure_unitCube_diagQuadratic_approx_1D
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    |admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential c₁ c₂ c₃) -
        diagApprox1D (c₁ ^ 2) (c₂ ^ 2) (c₃ ^ 2)| ≤ 2 / 6081075 := by
  let A := c₁ ^ 2; let B := c₂ ^ 2; let C := c₃ ^ 2
  have hA : 0 < A := sq_pos_of_pos hc₁; have hB : 0 < B := sq_pos_of_pos hc₂
  have hC : 0 < C := sq_pos_of_pos hc₃
  rw [admissibilityMeasure_unitCube_diagQuadratic]
  let D : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ A * x ^ 2 + B * y ^ 2 + C * z ^ 2
  let fE : (Fin 3 → ℝ) → ℝ := fun y ↦
    (A * y 0 ^ 2 * Real.sin (y 2) ^ 2 + B * y 1 ^ 2 * Real.cos (y 2) ^ 2) / D (y 0) (y 1) (y 2)
  let G : Fin 6 → ℝ → ℝ → ℝ → ℝ := fun i x y z ↦
    if i.val = 0 then B * y ^ 2 / D x y z
    else (A * x ^ 2 - B * y ^ 2) * z ^ (2 * i.val) / D x y z
  let coef : Fin 6 → ℝ := ![1, 1, -(1 / 3), 2 / 45, -(1 / 315), 2 / 14175]
  let w : Fin 6 → ℝ := ![1 / 3, 1 / 5, -(1 / 21), 2 / 405, -(1 / 3465), 2 / 184275]
  let fP : (Fin 3 → ℝ) → ℝ := fun y ↦ ∑ i : Fin 6, coef i * G i (y 0) (y 1) (y 2)
  have hG_bnd : ∀ (i : Fin 6), ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      ∀ z ∈ Set.Icc (-1 : ℝ) 1, ‖G i x y z‖ ≤ 1 := fun i x _ y _ z hz ↦ by
    dsimp only [G]; split_ifs
    · by_cases h0 : D x y z = 0
      · simp [h0]
      · have hp : 0 < D x y z := lt_of_le_of_ne (by dsimp only [D]; positivity) (Ne.symm h0)
        rw [Real.norm_of_nonneg (div_nonneg (by positivity) hp.le), div_le_one hp]
        dsimp only [D]; nlinarith [sq_nonneg x, sq_nonneg z]
    · by_cases h0 : D x y z = 0
      · simp [h0]
      · have hp : 0 < D x y z := lt_of_le_of_ne (by dsimp only [D]; positivity) (Ne.symm h0)
        rw [Real.norm_eq_abs, mul_div_right_comm, abs_mul]
        have hr : |(A * x ^ 2 - B * y ^ 2) / D x y z| ≤ 1 := by
          rw [abs_div, abs_of_pos hp, div_le_one hp, abs_le]
          dsimp only [D]; constructor <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
        have hzp : |z ^ (2 * i.val)| ≤ 1 := by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg z) (abs_le.mpr hz)
        exact (mul_le_mul hr hzp (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hG_meas : ∀ i : Fin 6, Measurable (fun p : ℝ × ℝ × ℝ ↦ G i p.1 p.2.1 p.2.2) := fun i ↦ by
    dsimp only [G]; split_ifs <;> fun_prop
  have hG_int : ∀ i : Fin 6, IntegrableOn (fun y : Fin 3 → ℝ ↦ G i (y 0) (y 1) (y 2)) cubePi :=
    fun i ↦ integrableOn_cubePi_of_bound (by dsimp only [G]; split_ifs <;> fun_prop) 1 fun y hy ↦
      hG_bnd i (y 0) ((mem_cubePi_iff y).mp hy 0) (y 1) ((mem_cubePi_iff y).mp hy 1)
        (y 2) ((mem_cubePi_iff y).mp hy 2)
  have hfP_int : IntegrableOn fP cubePi :=
    (setIntegral_finset_sum_aux Finset.univ fun i _ ↦ (hG_int i).const_mul (coef i)).1
  have hdiff_pt : ∀ y : Fin 3 → ℝ, |fE y - fP y| ≤ (2 / 467775 : ℝ) * y 2 ^ 12 := fun y ↦ by
    have hcos : Real.cos (y 2) ^ 2 = 1 - Real.sin (y 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (y 2)]
    have heq : fE y - fP y =
        ((A * y 0 ^ 2 - B * y 1 ^ 2) / D (y 0) (y 1) (y 2)) *
          (Real.sin (y 2) ^ 2 - sinSqPoly5 (y 2)) := by
      dsimp only [fE, fP]
      rw [hcos, Fin.sum_univ_six]; simp [coef, G, sinSqPoly5]; ring
    rw [heq, abs_mul]
    have hrat : |(A * y 0 ^ 2 - B * y 1 ^ 2) / D (y 0) (y 1) (y 2)| ≤ 1 := by
      by_cases h0 : D (y 0) (y 1) (y 2) = 0
      · simp [h0]
      · have hp : 0 < D (y 0) (y 1) (y 2) :=
          lt_of_le_of_ne (by dsimp only [D]; positivity) (Ne.symm h0)
        rw [abs_div, abs_of_pos hp, div_le_one hp, abs_le]
        dsimp only [D]; constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1),
          sq_nonneg (y 2)]
    have ht := sinSqPoly5_sub_sin_sq_bounds (y 2)
    have hta : |Real.sin (y 2) ^ 2 - sinSqPoly5 (y 2)| ≤ (2 / 467775 : ℝ) * y 2 ^ 12 := by
      rw [abs_le]; constructor <;> linarith
    exact (mul_le_mul hrat hta (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hbound : |(1 / 8 : ℝ) * (∫ y in cubePi, fE y) - (1 / 8 : ℝ) * (∫ y in cubePi, fP y)| ≤
      2 / 6081075 := by
    rw [← mul_sub, ← integral_sub (diagQuadratic_main_integrableOn c₁ c₂ c₃) hfP_int,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have h1 := norm_integral_le_integral_norm (f := fun y ↦ fE y - fP y) (μ :=
      volume.restrict cubePi)
    simp only [Real.norm_eq_abs] at h1
    have hnorm : |∫ y in cubePi, (fE y - fP y)| ≤ ∫ y in cubePi, ((2 / 467775 : ℝ) * y 2 ^ 12) :=
      le_trans h1 (setIntegral_mono_on ((diagQuadratic_main_integrableOn c₁ c₂ c₃).sub hfP_int).abs
        (integrableOn_cubePi_of_bound (by fun_prop) 1 fun y hy ↦ by
          have h2 : |y 2| ≤ 1 := abs_le.mpr ((mem_cubePi_iff y).mp hy 2)
          have h2p : y 2 ^ 12 ≤ 1 := by
            rw [show y 2 ^ 12 = |y 2| ^ 12 by
              rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, pow_mul, sq_abs]]
            exact pow_le_one₀ (abs_nonneg _) h2
          rw [Real.norm_of_nonneg (by positivity)]; linarith)
        measurableSet_cubePi fun y _ ↦ hdiff_pt y)
    have hrhs : (∫ y in cubePi, ((2 / 467775 : ℝ) * y 2 ^ 12)) = 16 / 6081075 := by
      have hrew : (fun y : Fin 3 → ℝ ↦ (2 / 467775 : ℝ) * y 2 ^ 12) =
          fun y ↦ (1 : ℝ) * (1 : ℝ) * ((2 / 467775 : ℝ) * y 2 ^ 12) := by ext y; ring
      rw [hrew, integral_cubePi_prod (fun _ ↦ 1) (fun _ ↦ 1) (fun z ↦ (2 / 467775 : ℝ) * z ^ 12),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      have h12 : (∫ z in (-1 : ℝ)..1, z ^ 12) = 2 / 13 := by
        have hd : ∀ z ∈ Set.uIcc (-1 : ℝ) 1,
            HasDerivAt (fun t : ℝ ↦ t ^ 13 / 13) (z ^ 12) z := fun z _ ↦ by
          simpa [mul_comm] using (hasDerivAt_pow 13 z).div_const 13
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_pow 12).intervalIntegrable _ _)]; norm_num
      rw [h12]; norm_num
    linarith
  have hsub01 : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 := Set.Icc_subset_Icc (by norm_num) le_rfl
  have hG_3p : ∀ i : Fin 6, (1 / 8 : ℝ) * (∫ y in cubePi, G i (y 0) (y 1) (y 2)) =
      (1 / (2 * (i.val : ℝ) + 3)) *
        ((∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, G i 1 y z) +
         (∫ x in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, G i x 1 z) +
         (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, G i x y 1)) := fun i ↦ by
    rw [integral_cubePi_to_01 (hG_meas i) (hG_bnd i)
      (fun x y z ↦ by dsimp only [G, D]; split_ifs <;> ring)
      (fun x y z ↦ by dsimp only [G, D]; split_ifs <;> ring)
      (fun x y z ↦ by
        dsimp only [G, D]; split_ifs
        · ring
        · rw [pow_mul, neg_sq, ← pow_mul])]
    exact integral_01_homog_3pyramid (k := i.val) (hG_meas i)
      (fun x hx y hy z hz ↦ hG_bnd i x (hsub01 hx) y (hsub01 hy) z (hsub01 hz))
      fun r x y z hr ↦ by
        dsimp only [G, D]; split_ifs with hi
        · rw [hi, mul_zero, pow_zero, one_mul,
            show A * (r * x) ^ 2 + B * (r * y) ^ 2 + C * (r * z) ^ 2 =
              r ^ 2 * (A * x ^ 2 + B * y ^ 2 + C * z ^ 2) by ring,
            show B * (r * y) ^ 2 = r ^ 2 * (B * y ^ 2) by ring,
            mul_div_mul_left _ _ (sq_pos_of_pos hr).ne']
        · rw [show A * (r * x) ^ 2 + B * (r * y) ^ 2 + C * (r * z) ^ 2 =
              r ^ 2 * (A * x ^ 2 + B * y ^ 2 + C * z ^ 2) by ring,
            show (A * (r * x) ^ 2 - B * (r * y) ^ 2) * (r * z) ^ (2 * i.val) =
              r ^ 2 * (r ^ (2 * i.val) * ((A * x ^ 2 - B * y ^ 2) * z ^ (2 * i.val))) by
                rw [mul_pow]; ring,
            mul_div_mul_left _ _ (sq_pos_of_pos hr).ne', mul_div_assoc]
  have hw_eq : ∀ i : Fin 6, coef i * (1 / (2 * (i.val : ℝ) + 3)) = w i := fun i ↦ by
    fin_cases i <;> norm_num [coef, w]
  have hfP_3 : (1 / 8 : ℝ) * (∫ y in cubePi, fP y) =
      (∑ i : Fin 6, w i * ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, G i 1 y z) +
      (∑ i : Fin 6, w i * ∫ x in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, G i x 1 z) +
      (∑ i : Fin 6, w i * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, G i x y 1) := by
    have hs : (∫ y in cubePi, fP y) =
        ∑ i : Fin 6, coef i * ∫ y in cubePi, G i (y 0) (y 1) (y 2) := by
      dsimp only [fP]
      rw [(setIntegral_finset_sum_aux Finset.univ fun i _ ↦ (hG_int i).const_mul (coef i)).2]
      simp_rw [integral_const_mul]
    rw [hs, Finset.mul_sum]
    have hterm : ∀ i : Fin 6,
        (1 / 8 : ℝ) * (coef i * ∫ y in cubePi, G i (y 0) (y 1) (y 2)) =
          w i * (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, G i 1 y z) +
          w i * (∫ x in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, G i x 1 z) +
          w i * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, G i x y 1) := fun i ↦ by
      rw [mul_left_comm, hG_3p i, ← mul_assoc, hw_eq i]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
  have hcDx : ∀ q : ℝ × ℝ, D 1 q.1 q.2 ≠ 0 := fun q ↦ (by positivity : 0 < D 1 q.1 q.2).ne'
  have hcDy : ∀ q : ℝ × ℝ, D q.1 1 q.2 ≠ 0 := fun q ↦ (by positivity : 0 < D q.1 1 q.2).ne'
  have hcDz : ∀ q : ℝ × ℝ, D q.1 q.2 1 ≠ 0 := fun q ↦ (by positivity : 0 < D q.1 q.2 1).ne'
  have hcQ : Continuous QPoly := by
    have hq : QPoly = fun z : ℝ ↦
        z ^ 2 / 5 - z ^ 4 / 21 + 2 * z ^ 6 / 405 - z ^ 8 / 3465 + 2 * z ^ 10 / 184275 :=
      funext QPoly_eq
    rw [hq]; fun_prop
  have hcsub : Continuous (fun z : ℝ ↦ 1 / 3 - QPoly z) := continuous_const.sub hcQ
  have hcfX : Continuous (facePolyX A C) := by
    have hfx : facePolyX A C = fun z ↦ 2 * A * QPoly z - A / 3 - C * z ^ 2 * (1 / 3 - QPoly z) :=
      funext (facePolyX_eq A C)
    rw [hfx]; exact ((continuous_const.mul hcQ).sub continuous_const).sub
      ((continuous_const.mul (continuous_pow 2)).mul hcsub)
  have hcfY : Continuous (facePolyY B C) := by
    have hfy : facePolyY B C = fun z ↦ B / 3 - 2 * B * QPoly z - C * z ^ 2 * QPoly z :=
      funext (facePolyY_eq B C)
    rw [hfy]; exact (continuous_const.sub (continuous_const.mul hcQ)).sub
      ((continuous_const.mul (continuous_pow 2)).mul hcQ)
  have hcfZ : Continuous (facePolyZ B C) := by
    have hfz : facePolyZ B C = fun z ↦ B * z ^ 2 * (1 / 3 - 2 * QPoly 1) - C * QPoly 1 :=
      funext (facePolyZ_eq B C)
    rw [hfz]; fun_prop
  have hfaceX := face_combine_6 (w := w) (F := fun i u v ↦ G i 1 u v)
    (fun i ↦ by dsimp only [G]; split_ifs <;> exact Continuous.div (by fun_prop) (by fun_prop) hcDx)
    (c := fun z ↦ 1 / 3 - QPoly z) (P := facePolyX A C) hB hA hC hcsub hcfX
    (fun u v ↦ by
      have hden : D 1 u v ≠ 0 := hcDx (u, v)
      rw [show B * u ^ 2 + (A + C * v ^ 2) = D 1 u v by dsimp only [D]; ring]
      rw [Fin.sum_univ_six, facePolyX_eq]; simp [w, G, QPoly_eq]
      field_simp [hden]; dsimp only [D]; ring)
  have hfaceY := face_combine_6 (w := w) (F := fun i u v ↦ G i u 1 v)
    (fun i ↦ by dsimp only [G]; split_ifs <;> exact Continuous.div (by fun_prop) (by fun_prop) hcDy)
    (c := QPoly) (P := facePolyY B C) hA hB hC hcQ hcfY
    (fun u v ↦ by
      have hden : D u 1 v ≠ 0 := hcDy (u, v)
      rw [show A * u ^ 2 + (B + C * v ^ 2) = D u 1 v by dsimp only [D]; ring]
      rw [Fin.sum_univ_six, facePolyY_eq]; simp [w, G, QPoly_eq]
      field_simp [hden]; dsimp only [D]; ring)
  have hfaceZ := face_combine_6 (w := w) (F := fun i u v ↦ G i u v 1)
    (fun i ↦ by dsimp only [G]; split_ifs <;> exact Continuous.div (by fun_prop) (by fun_prop) hcDz)
    (c := fun _ ↦ QPoly 1) (P := facePolyZ B C) hA hC hB continuous_const hcfZ
    (fun u v ↦ by
      have hden : D u v 1 ≠ 0 := hcDz (u, v)
      rw [show A * u ^ 2 + (C + B * v ^ 2) = D u v 1 by dsimp only [D]; ring]
      rw [Fin.sum_univ_six, facePolyZ_eq]; simp [w, G, QPoly_eq]
      field_simp [hden]; dsimp only [D]; ring)
  have hQcancel : (∫ z in (0 : ℝ)..1, (1 / 3 - QPoly z)) + (∫ z in (0 : ℝ)..1, QPoly z) =
      1 / 3 := by
    rw [← intervalIntegral.integral_add (hcsub.intervalIntegrable 0 1)
      (hcQ.intervalIntegrable 0 1)]
    simp [intervalIntegral.integral_const]
  have hfP_eq : (1 / 8 : ℝ) * (∫ y in cubePi, fP y) = diagApprox1D A B C := by
    rw [hfP_3, hfaceX, hfaceY, hfaceZ, intervalIntegral.integral_const, diagApprox1D_eq]
    simp only [sub_zero, one_smul]; linarith
  rw [← hfP_eq]; exact hbound

end TaylorAndPyramidReduction

section RadicalMomentsAndLogs

private noncomputable def MInt (k : ℕ) (a : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, z ^ (2 * k) / Real.sqrt (a ^ 2 + z ^ 2)

private noncomputable def MRec (a2 S L : ℝ) : ℕ → ℝ
  | 0 => L
  | k + 1 => (S - (2 * (k : ℝ) + 1) * a2 * MRec a2 S L k) / (2 * (k : ℝ) + 2)

private lemma MInt_zero {a : ℝ} (ha : 0 < a) :
    MInt 0 a = Real.log ((1 + Real.sqrt (a ^ 2 + 1)) / a) := by
  dsimp only [MInt]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Real.log (x + Real.sqrt (a ^ 2 + x ^ 2)))
        (1 / Real.sqrt (a ^ 2 + t ^ 2)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpos : 0 < a ^ 2 + t ^ 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (a ^ 2 + t ^ 2) := Real.sqrt_pos.mpr hpos
    have harg_pos : 0 < t + Real.sqrt (a ^ 2 + t ^ 2) := add_pos_of_nonneg_of_pos ht.1 hsq_pos
    have h1 : HasDerivAt (fun x : ℝ ↦ a ^ 2 + x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_const t (a ^ 2)).fun_add (hasDerivAt_pow 2 t)
    have h3 : HasDerivAt (fun x : ℝ ↦ x + Real.sqrt (a ^ 2 + x ^ 2))
        (1 + 1 / (2 * Real.sqrt (a ^ 2 + t ^ 2)) * (2 * t)) t :=
      (hasDerivAt_id t).fun_add ((Real.hasDerivAt_sqrt hpos.ne').comp t h1)
    refine ((Real.hasDerivAt_log harg_pos.ne').comp t h3).congr_deriv ?_
    field_simp [hsq_pos.ne', harg_pos.ne']; ring
  have hc : Continuous (fun z : ℝ ↦ (1 : ℝ) / Real.sqrt (a ^ 2 + z ^ 2)) :=
    continuous_const.div (Real.continuous_sqrt.comp (by fun_prop))
      fun z ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [mul_zero, pow_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1),
    one_pow, zero_pow two_ne_zero, add_zero, zero_add, Real.sqrt_sq ha.le,
    Real.log_div (by positivity) ha.ne']

private lemma MInt_succ (k : ℕ) {a : ℝ} (ha : 0 < a) :
    MInt (k + 1) a =
      (Real.sqrt (a ^ 2 + 1) - (2 * (k : ℝ) + 1) * a ^ 2 * MInt k a) / (2 * (k : ℝ) + 2) := by
  have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x ^ (2 * k + 1) * Real.sqrt (a ^ 2 + x ^ 2))
        ((2 * (k : ℝ) + 1) * a ^ 2 * (t ^ (2 * k) / Real.sqrt (a ^ 2 + t ^ 2)) +
          (2 * (k : ℝ) + 2) * (t ^ (2 * (k + 1)) / Real.sqrt (a ^ 2 + t ^ 2))) t := fun t _ ↦ by
    have hpos : 0 < a ^ 2 + t ^ 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (a ^ 2 + t ^ 2) := Real.sqrt_pos.mpr hpos
    have h1 : HasDerivAt (fun x : ℝ ↦ a ^ 2 + x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_const t (a ^ 2)).fun_add (hasDerivAt_pow 2 t)
    refine ((hasDerivAt_pow (2 * k + 1) t).mul
      ((Real.hasDerivAt_sqrt hpos.ne').comp t h1)).congr_deriv ?_
    have hsq2 : Real.sqrt (a ^ 2 + t ^ 2) ^ 2 = a ^ 2 + t ^ 2 := Real.sq_sqrt hpos.le
    simp only [Function.comp_apply]; push_cast; field_simp [hsq_pos.ne']
    rw [hsq2, show t ^ (2 * (k + 1)) = t ^ (2 * k) * t ^ 2 by ring,
      show t ^ (2 * k + 1) = t ^ (2 * k) * t by ring]; ring
  have hci : ∀ m : ℕ, Continuous (fun z : ℝ ↦ z ^ (2 * m) / Real.sqrt (a ^ 2 + z ^ 2)) :=
    fun m ↦ (continuous_pow (2 * m)).div (Real.continuous_sqrt.comp (by fun_prop))
      fun z ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((((hci k).const_mul _).add ((hci (k + 1)).const_mul _)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add (((hci k).const_mul _).intervalIntegrable 0 1)
      (((hci (k + 1)).const_mul _).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  simp only [one_pow, one_mul, zero_pow (Nat.succ_ne_zero _), zero_mul, sub_zero] at hint
  change (2 * (k : ℝ) + 1) * a ^ 2 * MInt k a + (2 * (k : ℝ) + 2) * MInt (k + 1) a =
    Real.sqrt (a ^ 2 + 1) at hint
  have hden : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hden]; linarith

private lemma MInt_eq_MRec (k : ℕ) {a : ℝ} (ha : 0 < a) :
    MInt k a = MRec (a ^ 2) (Real.sqrt (a ^ 2 + 1))
      (Real.log ((1 + Real.sqrt (a ^ 2 + 1)) / a)) k := by
  induction k with
  | zero => exact MInt_zero ha
  | succ k ih => rw [MInt_succ k ha, MRec, ih]

private lemma abs_MRec_sub {a2 S S0 L L0 e : ℝ} (ha0 : 0 ≤ a2) (ha1 : a2 ≤ 1)
    (hS : |S - S0| ≤ e) (hL : |L - L0| ≤ e) (k : ℕ) :
    |MRec a2 S L k - MRec a2 S0 L0 k| ≤ e := by
  induction k with
  | zero => exact hL
  | succ k ih =>
    simp only [MRec]
    have hden : 0 < (2 * (k : ℝ) + 2) := by positivity
    rw [show (S - (2 * (k : ℝ) + 1) * a2 * MRec a2 S L k) / (2 * (k : ℝ) + 2) -
        (S0 - (2 * (k : ℝ) + 1) * a2 * MRec a2 S0 L0 k) / (2 * (k : ℝ) + 2) =
        ((S - S0) - (2 * (k : ℝ) + 1) * a2 * (MRec a2 S L k - MRec a2 S0 L0 k)) /
          (2 * (k : ℝ) + 2) by ring, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    have htri := abs_sub (S - S0) ((2 * (k : ℝ) + 1) * a2 * (MRec a2 S L k - MRec a2 S0 L0 k))
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * (k : ℝ) + 1) * a2)] at htri
    have hae : a2 * |MRec a2 S L k - MRec a2 S0 L0 k| ≤ 1 * e :=
      mul_le_mul ha1 ih (abs_nonneg _) zero_le_one
    nlinarith

private lemma abs_evenPoly_div_sqrt {a S0 L0 : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hS : |Real.sqrt (a ^ 2 + 1) - S0| ≤ 1 / 1000000000)
    (hL : |Real.log ((1 + Real.sqrt (a ^ 2 + 1)) / a) - L0| ≤ 1 / 100000000)
    (c : Fin 7 → ℝ) :
    |(∫ z in (0 : ℝ)..1, (∑ k : Fin 7, c k * z ^ (2 * k.val)) / Real.sqrt (a ^ 2 + z ^ 2)) -
        (∑ k : Fin 7, c k * MRec (a ^ 2) S0 L0 k.val)| ≤
      (∑ k : Fin 7, |c k|) * (1 / 100000000) := by
  have hint : (∫ z in (0 : ℝ)..1,
      (∑ k : Fin 7, c k * z ^ (2 * k.val)) / Real.sqrt (a ^ 2 + z ^ 2)) =
      ∑ k : Fin 7, c k * MInt k.val a := by
    have hrew : ∀ z : ℝ, (∑ k : Fin 7, c k * z ^ (2 * k.val)) / Real.sqrt (a ^ 2 + z ^ 2) =
        ∑ k : Fin 7, c k * (z ^ (2 * k.val) / Real.sqrt (a ^ 2 + z ^ 2)) := fun z ↦ by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hrew]
    rw [(intervalIntegral_finset_sum_aux Finset.univ fun k _ ↦
      (continuous_const.mul ((continuous_pow (2 * k.val)).div
        (Real.continuous_sqrt.comp (by fun_prop))
        fun z ↦ (Real.sqrt_pos.mpr (by positivity)).ne')).intervalIntegrable 0 1).2]
    simp_rw [intervalIntegral.integral_const_mul, MInt]
  rw [hint, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← mul_sub, abs_mul, MInt_eq_MRec k.val ha]
  exact mul_le_mul_of_nonneg_left
    (abs_MRec_sub (sq_nonneg a) (by nlinarith) (by linarith) hL k.val) (abs_nonneg _)

private lemma log_ratio_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 5) :
    0 ≤ Real.log ((1 + t) / (1 - t)) -
        2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9) ∧
      Real.log ((1 + t) / (1 - t)) -
        2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9) ≤
        2 * t ^ 11 / (11 * (1 - t ^ 2)) := by
  let F : ℝ → ℝ := fun x ↦
    Real.log ((1 + x) / (1 - x)) - 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9)
  have hFder : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F (2 * x ^ 10 / (1 - x ^ 2)) x := fun x hx ↦ by
    rw [Set.uIcc_of_le ht0] at hx
    have h1mx : 0 < 1 - x := by linarith [hx.2, ht1]
    have h1px : 0 < 1 + x := by linarith [hx.1]
    have hq : HasDerivAt (fun u : ℝ ↦ (1 + u) / (1 - u)) (2 / (1 - x) ^ 2) x := by
      refine (((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)).div
        ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)) h1mx.ne').congr_deriv ?_
      dsimp only [id]; ring
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log ((1 + u) / (1 - u))) (2 / (1 - x ^ 2)) x := by
      refine ((Real.hasDerivAt_log (div_pos h1px h1mx).ne').comp x hq).congr_deriv ?_
      rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]; field_simp [h1px.ne', h1mx.ne']
    have hpoly : HasDerivAt (fun u : ℝ ↦ 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9))
        (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6 + x ^ 8)) x := by
      have d3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (x ^ 2) x := by
        simpa [mul_comm] using (hasDerivAt_pow 3 x).div_const 3
      have d5 : HasDerivAt (fun u : ℝ ↦ u ^ 5 / 5) (x ^ 4) x := by
        simpa [mul_comm] using (hasDerivAt_pow 5 x).div_const 5
      have d7 : HasDerivAt (fun u : ℝ ↦ u ^ 7 / 7) (x ^ 6) x := by
        simpa [mul_comm] using (hasDerivAt_pow 7 x).div_const 7
      have d9 : HasDerivAt (fun u : ℝ ↦ u ^ 9 / 9) (x ^ 8) x := by
        simpa [mul_comm] using (hasDerivAt_pow 9 x).div_const 9
      exact (((((hasDerivAt_id x).fun_add d3).fun_add d5).fun_add d7).fun_add d9).const_mul 2
    refine (hlog.fun_sub hpoly).congr_deriv ?_
    have hden : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2, ht1]
    field_simp [hden]; ring
  have hcont : IntervalIntegrable (fun x : ℝ ↦ 2 * x ^ 10 / (1 - x ^ 2)) volume 0 t :=
    ((continuous_const.mul (continuous_pow 10)).continuousOn.div
      (continuous_const.sub (continuous_pow 2)).continuousOn fun x hx ↦ by
        rw [Set.uIcc_of_le ht0] at hx; change 1 - x ^ 2 ≠ 0; nlinarith [hx.1, hx.2, ht1])
      |>.intervalIntegrable
  have hF_eq : F t = ∫ x in (0 : ℝ)..t, (2 * x ^ 10 / (1 - x ^ 2)) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hFder hcont
    have h0 : F 0 = 0 := by simp [F]
    rw [h0, sub_zero] at h; exact h.symm
  rw [show Real.log ((1 + t) / (1 - t)) -
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9) = F t from rfl, hF_eq]
  refine ⟨intervalIntegral.integral_nonneg ht0 fun x hx ↦
    div_nonneg (by positivity) (by nlinarith [hx.1, hx.2, ht1]), ?_⟩
  have hmono := intervalIntegral.integral_mono_on ht0 hcont
    (((continuous_pow 10).const_mul (2 / (1 - t ^ 2))).intervalIntegrable 0 t) fun x hx ↦ by
    rw [show 2 / (1 - t ^ 2) * x ^ 10 = 2 * x ^ 10 / (1 - t ^ 2) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by nlinarith) (by nlinarith [hx.1, hx.2])
  have hint_ub : (∫ x in (0 : ℝ)..t, (2 / (1 - t ^ 2)) * x ^ 10) =
      2 * t ^ 11 / (11 * (1 - t ^ 2)) := by
    rw [intervalIntegral.integral_const_mul]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun u : ℝ ↦ u ^ 11 / 11) (x ^ 10) x :=
      fun x _ ↦ by simpa [mul_comm] using (hasDerivAt_pow 11 x).div_const 11
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_pow 10).intervalIntegrable 0 t)]
    have hden : 1 - t ^ 2 ≠ 0 := by nlinarith
    simp only [zero_pow (by norm_num : 11 ≠ 0), zero_div, sub_zero]; field_simp [hden]
  linarith

private lemma log_rat_bounds {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 3 / 2) :
    let t := (r - 1) / (r + 1)
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9) ≤ Real.log r ∧
      Real.log r ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9) +
        2 * t ^ 11 / (11 * (1 - t ^ 2)) := by
  intro t
  have hrp : 0 < r + 1 := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hrp.le
  have ht1 : t ≤ 1 / 5 := by dsimp only [t]; rw [div_le_div_iff₀ hrp (by norm_num)]; linarith
  have hratio : (1 + t) / (1 - t) = r := by dsimp only [t]; field_simp [hrp.ne']; ring
  have hb := log_ratio_bounds ht0 ht1
  rw [hratio] at hb; exact ⟨by linarith, by linarith⟩

private lemma log_two_bounds :
    693147180 / 1000000000 ≤ Real.log 2 ∧ Real.log 2 ≤ 693147181 / 1000000000 := by
  have hlog2 : Real.log 2 = 2 * Real.log (4 / 3) + Real.log (9 / 8) := by
    rw [show (2 : ℝ) = (4 / 3) ^ 2 * (9 / 8) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; ring
  have h43 := log_rat_bounds (r := 4 / 3) (by norm_num) (by norm_num)
  have h98 := log_rat_bounds (r := 9 / 8) (by norm_num) (by norm_num)
  norm_num at h43 h98; rw [hlog2]; constructor <;> linarith

private lemma sqrt_abs_bound {x S0 e : ℝ} (he : 0 ≤ e) (heS : e ≤ S0)
    (hlo : (S0 - e) ^ 2 ≤ x) (hhi : x ≤ (S0 + e) ^ 2) : |Real.sqrt x - S0| ≤ e := by
  rw [abs_le]
  have h1 : S0 - e ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ S0 - e)]; exact Real.sqrt_le_sqrt hlo
  have h2 : Real.sqrt x ≤ S0 + e := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ S0 + e)]; exact Real.sqrt_le_sqrt hhi
  constructor <;> linarith

private lemma log_scaled_bound {a S0 L0 : ℝ} {m : ℕ} (ha : 0 < a)
    (hS : |Real.sqrt (a ^ 2 + 1) - S0| ≤ 1 / 1000000000)
    (rLo rHi : ℝ) (hrLo1 : 1 ≤ rLo) (hrHi2 : rHi ≤ 3 / 2)
    (hlo_eq : rLo ≤ (1 + (S0 - 1 / 1000000000)) / (a * 2 ^ m))
    (hhi_eq : (1 + (S0 + 1 / 1000000000)) / (a * 2 ^ m) ≤ rHi)
    (hL_lo : L0 - 1 / 100000000 ≤ (m : ℝ) * (693147180 / 1000000000) +
      2 * (((rLo - 1) / (rLo + 1)) + ((rLo - 1) / (rLo + 1)) ^ 3 / 3 +
        ((rLo - 1) / (rLo + 1)) ^ 5 / 5 + ((rLo - 1) / (rLo + 1)) ^ 7 / 7 +
        ((rLo - 1) / (rLo + 1)) ^ 9 / 9))
    (hL_hi : (m : ℝ) * (693147181 / 1000000000) +
      2 * (((rHi - 1) / (rHi + 1)) + ((rHi - 1) / (rHi + 1)) ^ 3 / 3 +
        ((rHi - 1) / (rHi + 1)) ^ 5 / 5 + ((rHi - 1) / (rHi + 1)) ^ 7 / 7 +
        ((rHi - 1) / (rHi + 1)) ^ 9 / 9) +
      2 * ((rHi - 1) / (rHi + 1)) ^ 11 / (11 * (1 - ((rHi - 1) / (rHi + 1)) ^ 2)) ≤
      L0 + 1 / 100000000) :
    |Real.log ((1 + Real.sqrt (a ^ 2 + 1)) / a) - L0| ≤ 1 / 100000000 := by
  have hS' := abs_le.mp hS
  have hr_pos : 0 < (1 + Real.sqrt (a ^ 2 + 1)) / (a * 2 ^ m) := by positivity
  have hsplit : Real.log ((1 + Real.sqrt (a ^ 2 + 1)) / a) =
      (m : ℝ) * Real.log 2 + Real.log ((1 + Real.sqrt (a ^ 2 + 1)) / (a * 2 ^ m)) := by
    rw [show (1 + Real.sqrt (a ^ 2 + 1)) / a =
        2 ^ m * ((1 + Real.sqrt (a ^ 2 + 1)) / (a * 2 ^ m)) by field_simp [ha.ne'],
      Real.log_mul (by positivity) hr_pos.ne', Real.log_pow]
  have hle1 : rLo ≤ (1 + Real.sqrt (a ^ 2 + 1)) / (a * 2 ^ m) :=
    le_trans hlo_eq (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hle2 : (1 + Real.sqrt (a ^ 2 + 1)) / (a * 2 ^ m) ≤ rHi :=
    le_trans (div_le_div_of_nonneg_right (by linarith) (by positivity)) hhi_eq
  have hl1 := Real.log_le_log (by linarith) hle1
  have hl2 := Real.log_le_log hr_pos hle2
  have hbLo := (log_rat_bounds hrLo1 (le_trans (le_trans hle1 hle2) hrHi2)).1
  have hbHi := (log_rat_bounds (le_trans hrLo1 (le_trans hle1 hle2)) hrHi2).2
  have hl2b := log_two_bounds; have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [hsplit, abs_le]; constructor <;> nlinarith

private lemma SL_bound_1 :
    |Real.sqrt ((1 : ℝ) ^ 2 + 1) - 707106781 / 500000000| ≤ 1 / 1000000000 ∧
      |Real.log ((1 + Real.sqrt ((1 : ℝ) ^ 2 + 1)) / 1) - 88137359 / 100000000| ≤
        1 / 100000000 := by
  have hS : |Real.sqrt ((1 : ℝ) ^ 2 + 1) - 707106781 / 500000000| ≤ 1 / 1000000000 :=
    sqrt_abs_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hS, log_scaled_bound (m := 1) (by norm_num) hS
    ((1 + (707106781 / 500000000 - 1 / 1000000000)) / 2)
    ((1 + (707106781 / 500000000 + 1 / 1000000000)) / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private lemma SL_bound_half :
    |Real.sqrt ((1 / 2 : ℝ) ^ 2 + 1) - 1118033989 / 1000000000| ≤ 1 / 1000000000 ∧
      |Real.log ((1 + Real.sqrt ((1 / 2 : ℝ) ^ 2 + 1)) / (1 / 2)) - 36090887 / 25000000| ≤
        1 / 100000000 := by
  have hS : |Real.sqrt ((1 / 2 : ℝ) ^ 2 + 1) - 1118033989 / 1000000000| ≤ 1 / 1000000000 :=
    sqrt_abs_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hS, log_scaled_bound (m := 2) (by norm_num) hS
    ((1 + (1118033989 / 1000000000 - 1 / 1000000000)) / 2)
    ((1 + (1118033989 / 1000000000 + 1 / 1000000000)) / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private lemma SL_bound_quarter :
    |Real.sqrt ((1 / 4 : ℝ) ^ 2 + 1) - 515388203 / 500000000| ≤ 1 / 1000000000 ∧
      |Real.log ((1 + Real.sqrt ((1 / 4 : ℝ) ^ 2 + 1)) / (1 / 4)) - 41894251 / 20000000| ≤
        1 / 100000000 := by
  have hS : |Real.sqrt ((1 / 4 : ℝ) ^ 2 + 1) - 515388203 / 500000000| ≤ 1 / 1000000000 :=
    sqrt_abs_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hS, log_scaled_bound (m := 3) (by norm_num) hS
    ((1 + (515388203 / 500000000 - 1 / 1000000000)) / 2)
    ((1 + (515388203 / 500000000 + 1 / 1000000000)) / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private lemma SL_bound_sixteenth :
    |Real.sqrt ((1 / 16 : ℝ) ^ 2 + 1) - 1001951221 / 1000000000| ≤ 1 / 1000000000 ∧
      |Real.log ((1 + Real.sqrt ((1 / 16 : ℝ) ^ 2 + 1)) / (1 / 16)) - 1354184 / 390625| ≤
        1 / 100000000 := by
  have hS : |Real.sqrt ((1 / 16 : ℝ) ^ 2 + 1) - 1001951221 / 1000000000| ≤ 1 / 1000000000 :=
    sqrt_abs_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hS, log_scaled_bound (m := 5) (by norm_num) hS
    ((1 + (1001951221 / 1000000000 - 1 / 1000000000)) / 2)
    ((1 + (1001951221 / 1000000000 + 1 / 1000000000)) / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private lemma SL_bound_hundredth :
    |Real.sqrt ((1 / 100 : ℝ) ^ 2 + 1) - 1000049999 / 1000000000| ≤ 1 / 1000000000 ∧
      |Real.log ((1 + Real.sqrt ((1 / 100 : ℝ) ^ 2 + 1)) / (1 / 100)) -
          529834237 / 100000000| ≤ 1 / 100000000 := by
  have hS : |Real.sqrt ((1 / 100 : ℝ) ^ 2 + 1) - 1000049999 / 1000000000| ≤ 1 / 1000000000 :=
    sqrt_abs_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hS, ?_⟩
  have hS' := abs_le.mp hS
  let u : ℝ := (1 + Real.sqrt ((1 / 100 : ℝ) ^ 2 + 1)) / (1 / 100)
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hsplit : Real.log u = 8 * Real.log 2 - Real.log ((256 : ℝ) / u) := by
    rw [Real.log_div (by norm_num) hu_pos.ne', show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    ring
  have h256 : (256 : ℝ) / u = 256 / (100 * (1 + Real.sqrt ((1 / 100 : ℝ) ^ 2 + 1))) := by
    dsimp only [u]; ring
  let rLo : ℝ := 256 / (100 * (1 + (1000049999 / 1000000000 + 1 / 1000000000)))
  let rHi : ℝ := 256 / (100 * (1 + (1000049999 / 1000000000 - 1 / 1000000000)))
  have hle1 : rLo ≤ 256 / u := by
    rw [h256]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hle2 : 256 / u ≤ rHi := by
    rw [h256]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hl1 := Real.log_le_log (by dsimp only [rLo]; norm_num) hle1
  have hl2 := Real.log_le_log (by positivity) hle2
  have hbLo := (log_rat_bounds (r := rLo) (by dsimp only [rLo]; norm_num)
    (by dsimp only [rLo]; norm_num)).1
  have hbHi := (log_rat_bounds (r := rHi) (by dsimp only [rHi]; norm_num)
    (by dsimp only [rHi]; norm_num)).2
  have hl2b := log_two_bounds; dsimp only [rLo, rHi] at hbLo hbHi; norm_num at hbLo hbHi
  change |Real.log u - 529834237 / 100000000| ≤ 1 / 100000000
  rw [hsplit, abs_le]; constructor <;> linarith

end RadicalMomentsAndLogs

section CertifiedEnclosures

private noncomputable def cFaceX (A C : ℝ) : Fin 7 → ℝ :=
  ![-A / 3, 2 * A / 5 - C / 3, -2 * A / 21 + C / 5, 4 * A / 405 - C / 21,
    -2 * A / 3465 + 2 * C / 405, 4 * A / 184275 - C / 3465, 2 * C / 184275]

private noncomputable def cFaceY (B C : ℝ) : Fin 7 → ℝ :=
  ![B / 3, -2 * B / 5, 2 * B / 21 - C / 5, -4 * B / 405 + C / 21,
    2 * B / 3465 - 2 * C / 405, -4 * B / 184275 + C / 3465, -2 * C / 184275]

private noncomputable def cFaceZ (B C : ℝ) : Fin 7 → ℝ :=
  ![-C * (106109 / 675675), B * (13007 / 675675), 0, 0, 0, 0, 0]

private lemma faceX_approx {A C a S0 L0 : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hS : |Real.sqrt (a ^ 2 + 1) - S0| ≤ 1 / 1000000000)
    (hL : |Real.log ((1 + Real.sqrt (a ^ 2 + 1)) / a) - L0| ≤ 1 / 100000000) :
    |(∫ z in (0 : ℝ)..1, facePolyX A C z / Real.sqrt (a ^ 2 + z ^ 2)) -
        (∑ k : Fin 7, cFaceX A C k * MRec (a ^ 2) S0 L0 k.val)| ≤
      (∑ k : Fin 7, |cFaceX A C k|) * (1 / 100000000) := by
  have heq : (∫ z in (0 : ℝ)..1, facePolyX A C z / Real.sqrt (a ^ 2 + z ^ 2)) =
      ∫ z in (0 : ℝ)..1,
        (∑ k : Fin 7, cFaceX A C k * z ^ (2 * k.val)) / Real.sqrt (a ^ 2 + z ^ 2) :=
    intervalIntegral.integral_congr fun z _ ↦ by
      simp only [Fin.sum_univ_seven, cFaceX, facePolyX_eq, QPoly_eq]; simp; ring
  rw [heq]; exact abs_evenPoly_div_sqrt ha ha1 hS hL (cFaceX A C)

private lemma faceY_approx {B C a S0 L0 : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hS : |Real.sqrt (a ^ 2 + 1) - S0| ≤ 1 / 1000000000)
    (hL : |Real.log ((1 + Real.sqrt (a ^ 2 + 1)) / a) - L0| ≤ 1 / 100000000) :
    |(∫ z in (0 : ℝ)..1, facePolyY B C z / Real.sqrt (a ^ 2 + z ^ 2)) -
        (∑ k : Fin 7, cFaceY B C k * MRec (a ^ 2) S0 L0 k.val)| ≤
      (∑ k : Fin 7, |cFaceY B C k|) * (1 / 100000000) := by
  have heq : (∫ z in (0 : ℝ)..1, facePolyY B C z / Real.sqrt (a ^ 2 + z ^ 2)) =
      ∫ z in (0 : ℝ)..1,
        (∑ k : Fin 7, cFaceY B C k * z ^ (2 * k.val)) / Real.sqrt (a ^ 2 + z ^ 2) :=
    intervalIntegral.integral_congr fun z _ ↦ by
      simp only [Fin.sum_univ_seven, cFaceY, facePolyY_eq, QPoly_eq]; simp; ring
  rw [heq]; exact abs_evenPoly_div_sqrt ha ha1 hS hL (cFaceY B C)

private lemma faceZ_approx {B C a S0 L0 : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hS : |Real.sqrt (a ^ 2 + 1) - S0| ≤ 1 / 1000000000)
    (hL : |Real.log ((1 + Real.sqrt (a ^ 2 + 1)) / a) - L0| ≤ 1 / 100000000) :
    |(∫ z in (0 : ℝ)..1, facePolyZ B C z / Real.sqrt (a ^ 2 + z ^ 2)) -
        (∑ k : Fin 7, cFaceZ B C k * MRec (a ^ 2) S0 L0 k.val)| ≤
      (∑ k : Fin 7, |cFaceZ B C k|) * (1 / 100000000) := by
  have heq : (∫ z in (0 : ℝ)..1, facePolyZ B C z / Real.sqrt (a ^ 2 + z ^ 2)) =
      ∫ z in (0 : ℝ)..1,
        (∑ k : Fin 7, cFaceZ B C k * z ^ (2 * k.val)) / Real.sqrt (a ^ 2 + z ^ 2) :=
    intervalIntegral.integral_congr fun z _ ↦ by
      simp only [Fin.sum_univ_seven, cFaceZ, facePolyZ_eq, QPoly_eq]; simp; ring
  rw [heq]; exact abs_evenPoly_div_sqrt ha ha1 hS hL (cFaceZ B C)

private lemma combine_enclosure_one_pi {J D v0 m I I0 eI eub t : ℝ} (hm : 0 < m)
    (hJD : |J - D| ≤ 2 / 6081075) (hD : |D - (v0 + (Real.pi / m) * I)| ≤ eub)
    (hI : |I - I0| ≤ eI)
    (hnum : 2 / 6081075 + eub + (4 / m) * eI +
      (|I0| / m) * (1 / 100000000000000000000) +
      |v0 + (314159265358979323846 / 100000000000000000000 / m) * I0 - t| < 5 / 100000) :
    |J - t| < 5 / 100000 := by
  let pi0 : ℝ := 314159265358979323846 / 100000000000000000000
  have hpi : |Real.pi - pi0| ≤ 1 / 100000000000000000000 := by
    rw [abs_le]; constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
  have hpi4 : |Real.pi| ≤ 4 := by rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_lt_four]
  have hprod : |(Real.pi / m) * I - (pi0 / m) * I0| ≤
      (4 / m) * eI + (|I0| / m) * (1 / 100000000000000000000) := by
    rw [show (Real.pi / m) * I - (pi0 / m) * I0 =
        (Real.pi / m) * (I - I0) + ((Real.pi - pi0) / m) * I0 by ring]
    have htri := abs_add_le ((Real.pi / m) * (I - I0)) (((Real.pi - pi0) / m) * I0)
    rw [abs_mul, abs_div, abs_of_pos hm, abs_mul, abs_div, abs_of_pos hm] at htri
    have hb1 := mul_le_mul (div_le_div_of_nonneg_right hpi4 hm.le) hI (abs_nonneg _) (by positivity)
    have hb2 : |Real.pi - pi0| / m * |I0| ≤ (|I0| / m) * (1 / 100000000000000000000) := by
      rw [show |Real.pi - pi0| / m * |I0| = (|I0| / m) * |Real.pi - pi0| by ring]
      exact mul_le_mul_of_nonneg_left hpi (by positivity)
    linarith
  have h1 := abs_sub_le J D t; have h2 := abs_sub_le D (v0 + (Real.pi / m) * I) t
  have h3 := abs_sub_le (v0 + (Real.pi / m) * I) (v0 + (pi0 / m) * I0) t
  rw [show (v0 + (Real.pi / m) * I) - (v0 + (pi0 / m) * I0) =
      (Real.pi / m) * I - (pi0 / m) * I0 by ring] at h3
  linarith

private lemma enclosure_2_1_1 :
    |admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 2 1 1) -
        3056 / 10000| < 5 / 100000 := by
  have hJD := admissibilityMeasure_unitCube_diagQuadratic_approx_1D (c₁ := 2) (c₂ := 1) (c₃ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hJD
  have hIY := faceY_approx (B := 1) (C := 1) (a := 1) (by norm_num) le_rfl SL_bound_1.1 SL_bound_1.2
  have hIZ := faceZ_approx (B := 1) (C := 1) (a := 1) (by norm_num) le_rfl SL_bound_1.1 SL_bound_1.2
  simp only [one_pow] at hIY hIZ
  let IY := ∫ z in (0 : ℝ)..1, facePolyY 1 1 z / Real.sqrt (1 + z ^ 2)
  let IZ := ∫ z in (0 : ℝ)..1, facePolyZ 1 1 z / Real.sqrt (1 + z ^ 2)
  let IY0 := ∑ k : Fin 7, cFaceY 1 1 k * MRec 1 (707106781 / 500000000) (88137359 / 100000000) k.val
  let IZ0 := ∑ k : Fin 7, cFaceZ 1 1 k * MRec 1 (707106781 / 500000000) (88137359 / 100000000) k.val
  have hsum : |(IY + IZ) - (IY0 + IZ0)| ≤
      (∑ k : Fin 7, |cFaceY 1 1 k|) * (1 / 100000000) +
        (∑ k : Fin 7, |cFaceZ 1 1 k|) * (1 / 100000000) := by
    rw [show (IY + IZ) - (IY0 + IZ0) = (IY - IY0) + (IZ - IZ0) by ring]
    exact (abs_add_le _ _).trans (add_le_add hIY hIZ)
  have hD' : |diagApprox1D 4 1 1 - (682497 / 2500000 + (Real.pi / 4) * (IY + IZ))| ≤
      11 / 5000000 := by
    simpa only [mul_add, ← add_assoc, IY, IZ] using diagApprox1D_rat_2_1_1
  refine combine_enclosure_one_pi (m := 4) (by norm_num) hJD hD' hsum ?_
  dsimp only [IY0, IZ0]; simp only [Fin.sum_univ_seven, cFaceY, cFaceZ, MRec]; norm_num

private lemma enclosure_half_1_1 :
    |admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential (1 / 2) 1 1) -
        3658 / 10000| < 5 / 100000 := by
  have hJD := admissibilityMeasure_unitCube_diagQuadratic_approx_1D (c₁ := 1 / 2) (c₂ := 1) (c₃ :=
    1)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show diagApprox1D ((1 / 2 : ℝ) ^ 2) (1 ^ 2) (1 ^ 2) = diagApprox1D 1 4 4 by
    rw [← diagApprox1D_scale (s := 4) (by norm_num)]; norm_num] at hJD
  have hI := faceX_approx (A := 1) (C := 4) (a := 1 / 2) (by norm_num) (by norm_num)
    SL_bound_half.1 SL_bound_half.2
  rw [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num] at hI
  refine combine_enclosure_one_pi (m := 8) (by norm_num) hJD diagApprox1D_rat_half_1_1 hI ?_
  simp only [Fin.sum_univ_seven, cFaceX, MRec]; norm_num

private lemma enclosure_1_2_1 :
    |admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 1 2 1) -
        4716 / 10000| < 5 / 100000 := by
  have hJD := admissibilityMeasure_unitCube_diagQuadratic_approx_1D (c₁ := 1) (c₂ := 2) (c₃ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hJD
  have hI := faceX_approx (A := 1) (C := 1) (a := 1) (by norm_num) le_rfl SL_bound_1.1 SL_bound_1.2
  simp only [one_pow] at hI
  refine combine_enclosure_one_pi (m := 4) (by norm_num) hJD diagApprox1D_rat_1_2_1 hI ?_
  simp only [Fin.sum_univ_seven, cFaceX, MRec]; norm_num

private lemma enclosure_1_half_1 :
    |admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 1 (1 / 2) 1) -
        2123 / 10000| < 5 / 100000 := by
  have hJD := admissibilityMeasure_unitCube_diagQuadratic_approx_1D (c₁ := 1) (c₂ := 1 / 2) (c₃ :=
    1)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show diagApprox1D (1 ^ 2) ((1 / 2 : ℝ) ^ 2) (1 ^ 2) = diagApprox1D 4 1 4 by
    rw [← diagApprox1D_scale (s := 4) (by norm_num)]; norm_num] at hJD
  have hI := faceY_approx (B := 1) (C := 4) (a := 1 / 2) (by norm_num) (by norm_num)
    SL_bound_half.1 SL_bound_half.2
  rw [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num] at hI
  refine combine_enclosure_one_pi (m := 8) (by norm_num) hJD diagApprox1D_rat_1_half_1 hI ?_
  simp only [Fin.sum_univ_seven, cFaceY, MRec]; norm_num

private lemma enclosure_1_1_2 :
    |admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 1 1 2) -
        2228 / 10000| < 5 / 100000 := by
  have hJD := admissibilityMeasure_unitCube_diagQuadratic_approx_1D (c₁ := 1) (c₂ := 1) (c₃ := 2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hJD
  have h1 := abs_sub_le (admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 1 1 2))
    (diagApprox1D 1 1 4) (2228 / 10000)
  have h2 := abs_sub_le (diagApprox1D 1 1 4) (4455123 / 20000000) (2228 / 10000)
  have h3 : |(4455123 / 20000000 : ℝ) - 2228 / 10000| = 877 / 20000000 := by norm_num
  linarith [diagApprox1D_rat_1_1_2]

private lemma enclosure_1_1_half :
    |admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 1 1 (1 / 2)) -
        4219 / 10000| < 5 / 100000 := by
  have hJD := admissibilityMeasure_unitCube_diagQuadratic_approx_1D (c₁ := 1) (c₂ := 1) (c₃ :=
    1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show diagApprox1D (1 ^ 2) (1 ^ 2) ((1 / 2 : ℝ) ^ 2) = diagApprox1D 4 4 1 by
    rw [← diagApprox1D_scale (s := 4) (by norm_num)]; norm_num] at hJD
  have hI := faceZ_approx (B := 4) (C := 1) (a := 1 / 2) (by norm_num) (by norm_num)
    SL_bound_half.1 SL_bound_half.2
  rw [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num] at hI
  refine combine_enclosure_one_pi (m := 8) (by norm_num) hJD diagApprox1D_rat_1_1_half hI ?_
  simp only [Fin.sum_univ_seven, cFaceZ, MRec]; norm_num

private lemma enclosure_V2 :
    |admissibilityMeasure unitCube Set.univ 2 (quadraticPotential 2) -
        1403 / 10000| < 5 / 100000 := by
  change |admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 2 (1 / 2) 2) -
    1403 / 10000| < 5 / 100000
  have hJD := admissibilityMeasure_unitCube_diagQuadratic_approx_1D (c₁ := 2) (c₂ := 1 / 2) (c₃ :=
    2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show diagApprox1D (2 ^ 2) ((1 / 2 : ℝ) ^ 2) (2 ^ 2) = diagApprox1D 16 1 16 by
    rw [← diagApprox1D_scale (s := 4) (by norm_num)]; norm_num] at hJD
  have hI := faceY_approx (B := 1) (C := 16) (a := 1 / 4) (by norm_num) (by norm_num)
    SL_bound_quarter.1 SL_bound_quarter.2
  rw [show ((1 / 4 : ℝ) ^ 2) = 1 / 16 by norm_num] at hI
  refine combine_enclosure_one_pi (m := 32) (by norm_num) hJD diagApprox1D_rat_V2 hI ?_
  simp only [Fin.sum_univ_seven, cFaceY, MRec]; norm_num

private lemma enclosure_V4 :
    |admissibilityMeasure unitCube Set.univ 2 (quadraticPotential 4) -
        962 / 10000| < 5 / 100000 := by
  change |admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 4 (1 / 4) 4) -
    962 / 10000| < 5 / 100000
  have hJD := admissibilityMeasure_unitCube_diagQuadratic_approx_1D (c₁ := 4) (c₂ := 1 / 4) (c₃ :=
    4)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show diagApprox1D (4 ^ 2) ((1 / 4 : ℝ) ^ 2) (4 ^ 2) = diagApprox1D 256 1 256 by
    rw [← diagApprox1D_scale (s := 16) (by norm_num)]; norm_num] at hJD
  have hI := faceY_approx (B := 1) (C := 256) (a := 1 / 16) (by norm_num) (by norm_num)
    SL_bound_sixteenth.1 SL_bound_sixteenth.2
  rw [show ((1 / 16 : ℝ) ^ 2) = 1 / 256 by norm_num] at hI
  refine combine_enclosure_one_pi (m := 512) (by norm_num) hJD diagApprox1D_rat_V4 hI ?_
  simp only [Fin.sum_univ_seven, cFaceY, MRec]; norm_num

private lemma enclosure_V10 :
    |admissibilityMeasure unitCube Set.univ 2 (quadraticPotential 10) -
        906 / 10000| < 5 / 100000 := by
  change |admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 10 (1 / 10) 10) -
    906 / 10000| < 5 / 100000
  have hJD := admissibilityMeasure_unitCube_diagQuadratic_approx_1D
    (c₁ := 10) (c₂ := 1 / 10) (c₃ := 10) (by norm_num) (by norm_num) (by norm_num)
  rw [show diagApprox1D (10 ^ 2) ((1 / 10 : ℝ) ^ 2) (10 ^ 2) = diagApprox1D 10000 1 10000 by
    rw [← diagApprox1D_scale (s := 100) (by norm_num)]; norm_num] at hJD
  have hI := faceY_approx (B := 1) (C := 10000) (a := 1 / 100) (by norm_num) (by norm_num)
    SL_bound_hundredth.1 SL_bound_hundredth.2
  rw [show ((1 / 100 : ℝ) ^ 2) = 1 / 10000 by norm_num] at hI
  refine combine_enclosure_one_pi (m := 20000) (by norm_num) hJD diagApprox1D_rat_V10 hI ?_
  simp only [Fin.sum_univ_seven, cFaceY, MRec]; norm_num

/-- Complete comparison of all six non-isotropic Table 1 quadratic candidates with $1/3$. -/
theorem admissibilityMeasure_diagQuadratic_table_complete :
    (admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 2 1 1) < 1 / 3) ∧
      (1 / 3 < admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential (1 / 2) 1 1)) ∧
      (admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 1 1 2) < 1 / 3) ∧
      (1 / 3 < admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 1 1 (1 / 2))) ∧
      (admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 1 (1 / 2) 1) < 1 / 3) ∧
      (1 / 3 < admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 1 2 1)) := by
  obtain ⟨h3, h4, h5, h6⟩ := admissibilityMeasure_diagQuadratic_table
  exact ⟨by linarith [(abs_lt.mp enclosure_2_1_1).2],
    by linarith [(abs_lt.mp enclosure_half_1_1).1], h3, h4, h5, h6⟩

/-- Certified 4-decimal numerical enclosures for all six non-isotropic rows of Table 1. -/
theorem admissibilityMeasure_table1_enclosures :
    |admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 2 1 1) -
        3056 / 10000| < 5 / 100000 ∧
      |admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential (1 / 2) 1 1) -
        3658 / 10000| < 5 / 100000 ∧
      |admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 1 2 1) -
        4716 / 10000| < 5 / 100000 ∧
      |admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 1 (1 / 2) 1) -
        2123 / 10000| < 5 / 100000 ∧
      |admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 1 1 2) -
        2228 / 10000| < 5 / 100000 ∧
      |admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 1 1 (1 / 2)) -
        4219 / 10000| < 5 / 100000 :=
  ⟨enclosure_2_1_1, enclosure_half_1_1, enclosure_1_2_1, enclosure_1_half_1,
    enclosure_1_1_2, enclosure_1_1_half⟩

/-- Certified 4-decimal numerical enclosures for the experimental candidates $V_2, V_4, V_{10}$. -/
theorem admissibilityMeasure_experimental_alphas_enclosures :
    |admissibilityMeasure unitCube Set.univ 2 (quadraticPotential 2) -
        1403 / 10000| < 5 / 100000 ∧
      |admissibilityMeasure unitCube Set.univ 2 (quadraticPotential 4) -
        962 / 10000| < 5 / 100000 ∧
      |admissibilityMeasure unitCube Set.univ 2 (quadraticPotential 10) -
        906 / 10000| < 5 / 100000 :=
  ⟨enclosure_V2, enclosure_V4, enclosure_V10⟩

end CertifiedEnclosures

end Papers.arxiv_2602_19334

end

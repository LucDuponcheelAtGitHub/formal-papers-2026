module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Wiggins, "From Transition-State
   Geometry to Gap Times: What Lagrangian Betweenness Measures in Chemical Reaction Dynamics",
   arXiv:2609.14378 (v2), https://arxiv.org/abs/2609.14378. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HurwitzISS
public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Dynamics.Flow.Variational

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Nonlinear Local Theory and Duhamel-Grönwall Estimates

Formalizes Sections 3.4-3.5 (Eqs. 280-314) and Appendix A (Eqs. 817-846) of Stephen Wiggins,
*From Transition-State Geometry to Gap Times: What Lagrangian Betweenness Measures in Chemical
Reaction Dynamics* (`arXiv:2609.14378v2`), under standard Lean axioms. Source discrepancies: None.
-/

public section
open Filter MeasureTheory Set Topology
open scoped Asymptotics NNReal
namespace Papers.arxiv_2609_14378

/-! ### 1. Time-Varying Integral Grönwall Inequality -/
section TimeVaryingGronwall

private lemma continuousOn_intervalIntegral_right {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun t ↦ ∫ s in a..t, f s) (Icc a b) := by
  rcases le_or_gt a b with hab | hab
  · have h : IntegrableOn f (uIcc a b) volume := by rw [uIcc_of_le hab]; exact hf.integrableOn_Icc
    simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval (μ := volume) h
  · exact fun _ ht ↦ (hab.not_ge (ht.1.trans ht.2)).elim

private lemma hasDerivAt_intervalIntegral_of_mem_Ioo {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : ℝ → F} {a b x : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun t ↦ ∫ s in a..t, f s) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.integrableOn_Icc.mono_set
      (uIcc_of_le hx.1.le ▸ Icc_subset_Icc_right hx.2.le)).intervalIntegrable)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
      (fun _ hy ↦ hf.continuousAt (Icc_mem_nhds hy.1 hy.2)) x hx)
    (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- **Time-varying integral Grönwall inequality.** Continuous `u, k` on `[a, b]` with `0 ≤ k`
and `u t ≤ c + ∫ s in a..t, k s * u s` satisfy `u t ≤ c * exp (∫ s in a..t, k s)`. -/
theorem le_mul_exp_integral_of_le_add_integral {u k : ℝ → ℝ} {a b c : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hk : ContinuousOn k (Icc a b))
    (hk_nn : ∀ s ∈ Icc a b, 0 ≤ k s) (h : ∀ t ∈ Icc a b, u t ≤ c + ∫ s in a..t, k s * u s) :
    ∀ t ∈ Icc a b, u t ≤ c * Real.exp (∫ s in a..t, k s) := by
  intro t ht; let v s := c + ∫ r in a..s, k r * u r; let K s := ∫ r in a..s, k r
  let w s := v s * Real.exp (-K s); have hku := hk.mul hu
  have hwt : w t ≤ w a := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (f' := fun x ↦ (k x * u x - k x * v x) * Real.exp (-K x))
    ((continuousOn_const.add (continuousOn_intervalIntegral_right hku)).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_intervalIntegral_right hk).neg))
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      exact (((by simpa [v] using (hasDerivAt_intervalIntegral_of_mem_Ioo hku hx).const_add c :
          HasDerivAt v (k x * u x) x).mul (by simpa [mul_comm] using
          (hasDerivAt_intervalIntegral_of_mem_Ioo hk hx).neg.exp :
          HasDerivAt (fun s ↦ Real.exp (-K s)) (-k x * Real.exp (-K x)) x)).hasDerivWithinAt
        ).congr_deriv (by ring))
    (fun x hx ↦ by
      rw [interior_Icc] at hx; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        (mul_le_mul_of_nonneg_left (h x (Ioo_subset_Icc_self hx))
          (hk_nn x (Ioo_subset_Icc_self hx)))) (Real.exp_pos _).le)
    ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  rw [show w a = c by simp [w, v, K]] at hwt
  have hvt : v t = w t * Real.exp (K t) := by simp [w, mul_assoc, ← Real.exp_add]
  refine (h t ht).trans ?_; change v t ≤ _; rw [hvt]
  exact mul_le_mul_of_nonneg_right hwt (Real.exp_pos _).le

end TimeVaryingGronwall

/-! ### 2. Variational ODE and Duhamel Identity -/
section Duhamel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Left multiplication by `A` in `E →L[ℝ] E` exponentiates to left composition with
`exp (t • A)`. -/
theorem exp_smul_compL_apply (A N : E →L[ℝ] E) (t : ℝ) :
    NormedSpace.exp (t • ContinuousLinearMap.compL ℝ E E E A) N =
      (NormedSpace.exp (t • A)).comp N := by
  let L := ContinuousLinearMap.compL ℝ E E E A
  have hpow (n : ℕ) : ((t • L) ^ n) N = ((t • A) ^ n).comp N := by
    induction n with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ n ih => rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ih]; simp [L, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_assoc]
  have hop := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • L)).mapL
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) N)
  have hrhs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mapL
    ((ContinuousLinearMap.compL ℝ E E E).flip N)
  simp only [ContinuousLinearMap.apply_apply, smul_apply, hpow] at hop
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, map_smul] at hrhs
  exact hop.unique hrhs

/-- Duhamel variation-of-constants identity for Carathéodory operator ODE solutions on `[0, ∞)`,
reusing `ODE.IsLinearCaratheodorySolFrom.eq_variationOfConstants`. -/
theorem duhamel_operator_sol_of_isLinearCaratheodorySolFrom {A : E →L[ℝ] E}
    {B M : ℝ → E →L[ℝ] E} (hM0 : M 0 = ContinuousLinearMap.id ℝ E)
    (hsol : ODE.IsLinearCaratheodorySolFrom (ContinuousLinearMap.compL ℝ E E E A)
      (fun s ↦ (B s).comp (M s)) 0 M) {t : ℝ} (ht : 0 ≤ t) :
    M t = NormedSpace.exp (t • A) +
      ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • A)).comp ((B s).comp (M s)) := by
  have hvoc := hsol.eq_variationOfConstants ht
  rw [sub_zero, hM0, exp_smul_compL_apply, ContinuousLinearMap.comp_id] at hvoc
  rw [hvoc]; congr 1
  exact intervalIntegral.integral_congr fun s _ ↦
    exp_smul_compL_apply A ((B s).comp (M s)) (t - s)

/-- **Duhamel variation-of-constants identity (Eq. 822)** for `M'(t) = (A + B t) ∘ M(t)`. -/
theorem duhamel_operator_sol {A : E →L[ℝ] E} {B M : ℝ → E →L[ℝ] E} {τ : ℝ}
    (hM0 : M 0 = ContinuousLinearMap.id ℝ E)
    (hM_deriv : ∀ t ∈ Icc 0 τ, HasDerivWithinAt M ((A + B t).comp (M t)) (Icc 0 τ) t)
    (hB_cont : ContinuousOn B (Icc 0 τ)) : ∀ t ∈ Icc 0 τ, M t = NormedSpace.exp (t • A) +
      ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • A)).comp ((B s).comp (M s)) := by
  intro t ht; rcases ht.1.eq_or_lt with rfl | ht_pos; · simp [hM0, ContinuousLinearMap.one_def]
  have hM_cont : ContinuousOn M (Icc 0 τ) := fun s hs ↦ (hM_deriv s hs).continuousWithinAt
  let F s := (NormedSpace.exp ((-s) • A)).comp (M s)
  let G s := (NormedSpace.exp ((-s) • A)).comp ((B s).comp (M s))
  have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • A) :=
    (differentiable_exp_smul_const ℝ A).continuous.comp continuous_neg
  have hsub : Icc 0 t ⊆ Icc 0 τ := Icc_subset_Icc_right ht.2
  have hG_int : IntervalIntegrable G volume 0 t := (hexp.continuousOn.clm_comp
    ((hB_cont.mono hsub).clm_comp (hM_cont.mono hsub))).intervalIntegrable_of_Icc ht_pos.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le
    (hexp.continuousOn.clm_comp (hM_cont.mono hsub)) (fun s hs ↦ by
      have hm := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
      have hexp_s : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A))
          (-(NormedSpace.exp ((-s) • A) * A)) s := by simpa [Function.comp_def, neg_one_smul]
            using (hasDerivAt_exp_smul_const A (-s)).scomp s (hasDerivAt_neg s)
      exact (hexp_s.clm_comp ((hM_deriv s (mem_of_mem_nhds hm)).hasDerivAt hm)).congr_deriv
        (by ext v; simp [G, ContinuousLinearMap.mul_def])) hG_int
  change ∫ s in (0 : ℝ)..t, G s = F t - F 0 at hftc
  rw [show F 0 = ContinuousLinearMap.id ℝ E by simp [F, hM0, ContinuousLinearMap.one_def]]
    at hftc
  have hcomp := congrArg (fun N : E →L[ℝ] E ↦ (NormedSpace.exp (t • A)).comp N) hftc
  have hL : (NormedSpace.exp (t • A)).comp (F t - ContinuousLinearMap.id ℝ E) =
      M t - NormedSpace.exp (t • A) := ContinuousLinearMap.ext fun v ↦ by
    simp only [F, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, sub_apply,
      ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  have hR : (NormedSpace.exp (t • A)).comp (∫ s in (0 : ℝ)..t, G s) =
      ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • A)).comp ((B s).comp (M s)) :=
    ((ContinuousLinearMap.compL ℝ E E E (NormedSpace.exp (t • A))).intervalIntegral_comp_comm
      hG_int).symm.trans (intervalIntegral.integral_congr fun s _ ↦ ContinuousLinearMap.ext
        fun v ↦ by
          simp only [G, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
          rw [← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg])
  rw [hR, hL] at hcomp; exact sub_eq_iff_eq_add'.mp hcomp.symm

omit [CompleteSpace E] in
private lemma hasFDerivAt_uncurry_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → E → F} {S : Set ℝ} {U : Set E} (hS : IsOpen S) (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 1 (Function.uncurry φ) (S ×ˢ U)) {t : ℝ} {y : E} (ht : t ∈ S)
    (hy : y ∈ U) : HasFDerivAt (φ t)
      ((fderiv ℝ (Function.uncurry φ) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
  (((hφ.differentiableOn one_ne_zero (t, y) ⟨ht, hy⟩).differentiableAt
    ((hS.prod hU).mem_nhds ⟨ht, hy⟩)).hasFDerivAt.comp y
    ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))).congr_fderiv (by ext; rfl)

omit [CompleteSpace E] in
/-- Joint continuity of the spatial Fréchet derivative `(t, y) ↦ fderiv ℝ (φ t) y` on `S ×ˢ U`
for a `C¹` map `φ`. -/
theorem continuousOn_fderiv_uncurry_snd {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : ℝ → E → F} {S : Set ℝ} {U : Set E} (hS : IsOpen S) (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 1 (Function.uncurry φ) (S ×ˢ U)) :
    ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (φ p.1) p.2) (S ×ˢ U) :=
  ((hφ.continuousOn_fderiv_of_isOpen (hS.prod hU) le_rfl).clm_comp continuousOn_const).congr
    fun _ hp ↦ (hasFDerivAt_uncurry_snd hS hU hφ hp.1 hp.2).fderiv

section LocalVariational
variable {A : E →L[ℝ] E} {R : E → E} {φ : ℝ → E → E} {S : Set ℝ} {U Ω : Set E}

omit [CompleteSpace E] in
private lemma exists_ball_bound_on_Icc {z₀ : E} {τ : ℝ} (hτ : 0 ≤ τ) (hS : IsOpen S)
    (hτS : Icc 0 τ ⊆ S) (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hΩ : IsOpen Ω)
    (hφΩ : ∀ t ∈ Icc 0 τ, φ t z₀ ∈ Ω) (hφ_cd : ContDiffOn ℝ 1 (Function.uncurry φ) (S ×ˢ U))
    (hR_cd : ContDiffOn ℝ 1 R Ω) : ∃ r > 0, ∃ C : ℝ, Metric.ball z₀ r ⊆ U ∧
      (∀ s ∈ Icc 0 τ, ∀ y ∈ Metric.ball z₀ r, φ s y ∈ Ω) ∧ ∀ s ∈ Icc 0 τ,
        ∀ y ∈ Metric.ball z₀ r, ‖(A + fderiv ℝ R (φ s y)).comp (fderiv ℝ (φ s) y)‖ ≤ C := by
  let W := (S ×ˢ U) ∩ Function.uncurry φ ⁻¹' Ω
  have hW : IsOpen W := hφ_cd.continuousOn.isOpen_inter_preimage (hS.prod hU) hΩ
  let G' (p : ℝ × E) := (A + fderiv ℝ R (φ p.1 p.2)).comp (fderiv ℝ (φ p.1) p.2)
  have hG' : ContinuousOn G' W := (continuousOn_const.add ((hR_cd.continuousOn_fderiv_of_isOpen hΩ
    le_rfl).comp (hφ_cd.continuousOn.mono inter_subset_left) fun _ hp ↦ hp.2)).clm_comp
    ((continuousOn_fderiv_uncurry_snd hS hU hφ_cd).mono inter_subset_left)
  have hcov : ∀ t ∈ Icc 0 τ, ∃ r₁ > 0, ∃ r₂ > 0, Metric.ball t r₁ ×ˢ Metric.ball z₀ r₂ ⊆ W ∧
      ∀ p ∈ Metric.ball t r₁ ×ˢ Metric.ball z₀ r₂, ‖G' p‖ ≤ ‖G' (t, z₀)‖ + 1 := fun t ht ↦ by
    have htW : (t, z₀) ∈ W := ⟨⟨hτS ht, hz₀⟩, hφΩ t ht⟩
    have hprod : W ∩ {p : ℝ × E | ‖G' p‖ ≤ ‖G' (t, z₀)‖ + 1} ∈ 𝓝 t ×ˢ 𝓝 z₀ := by
      rw [← nhds_prod_eq]
      exact inter_mem (hW.mem_nhds htW)
        ((hG'.continuousAt (hW.mem_nhds htW)).norm.eventually_le_const
          (lt_add_one ‖G' (t, z₀)‖))
    obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := Filter.mem_prod_iff.mp hprod
    obtain ⟨r₁, hr₁, hB₁⟩ := Metric.mem_nhds_iff.mp hU₁
    obtain ⟨r₂, hr₂, hB₂⟩ := Metric.mem_nhds_iff.mp hU₂
    exact ⟨r₁, hr₁, r₂, hr₂, (Set.prod_mono hB₁ hB₂).trans (hsub.trans inter_subset_left),
      fun _ hp ↦ (hsub (Set.prod_mono hB₁ hB₂ hp)).2⟩
  choose! r₁ hr₁ r₂ hr₂ hsubW hbound using hcov
  obtain ⟨b, hb_sub, hb_fin, hb_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun t _ ↦ Metric.isOpen_ball (x := t) (ε := r₁ t))
    (fun t ht ↦ mem_biUnion ht (Metric.mem_ball_self (hr₁ t ht)))
  let fs := hb_fin.toFinset
  have hfs : fs.Nonempty := by
    obtain ⟨t, ht, _⟩ := mem_iUnion₂.mp (hb_cov ⟨le_rfl, hτ⟩)
    exact ⟨t, hb_fin.mem_toFinset.mpr ht⟩
  have hmem {s} (hs : s ∈ Icc 0 τ) {y} (hy : y ∈ Metric.ball z₀ (fs.inf' hfs r₂)) :
      ∃ t ∈ b, t ∈ fs ∧ (s, y) ∈ Metric.ball t (r₁ t) ×ˢ Metric.ball z₀ (r₂ t) := by
    obtain ⟨t, htf, hst⟩ := mem_iUnion₂.mp (hb_cov hs); have htfs := hb_fin.mem_toFinset.mpr htf
    exact ⟨t, htf, htfs, Set.mk_mem_prod hst
      (Metric.ball_subset_ball (Finset.inf'_le r₂ htfs) hy)⟩
  refine ⟨fs.inf' hfs r₂, ?_, fs.sup' hfs fun t ↦ ‖G' (t, z₀)‖ + 1, ?_, ?_, ?_⟩
  · exact (Finset.lt_inf'_iff hfs).mpr fun t ht ↦ hr₂ t (hb_sub (hb_fin.mem_toFinset.mp ht))
  · intro y hy
    obtain ⟨t, htf, _, hp⟩ := hmem ⟨le_rfl, hτ⟩ hy
    exact (hsubW t (hb_sub htf) hp).1.2
  · intro s hs y hy
    obtain ⟨t, htf, _, hp⟩ := hmem hs hy
    exact (hsubW t (hb_sub htf) hp).2
  · intro s hs y hy
    obtain ⟨t, htf, htfs, hp⟩ := hmem hs hy
    exact (hbound t (hb_sub htf) (s, y) hp).trans
      (Finset.le_sup' (fun t ↦ ‖G' (t, z₀)‖ + 1) htfs)

/-- Variational ODE `M'(t) = (A + DR(φ(t, z₀))) ∘ M(t)` for a `C¹` ODE family `z' = A z + R z`. -/
theorem hasDerivWithinAt_fderiv_perturbation {z₀ : E} {τ : ℝ} (hτ : 0 ≤ τ) (hS : IsOpen S)
    (hτS : Icc 0 τ ⊆ S) (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hΩ : IsOpen Ω)
    (hφΩ : ∀ t ∈ Icc 0 τ, φ t z₀ ∈ Ω) (hφ_cd : ContDiffOn ℝ 1 (Function.uncurry φ) (S ×ˢ U))
    (hR_cd : ContDiffOn ℝ 1 R Ω) (hφ0 : ∀ y ∈ U, φ 0 y = y) (hode : ∀ y ∈ U, ∀ t ∈ Icc 0 τ,
      φ t y ∈ Ω → HasDerivWithinAt (fun s ↦ φ s y) (A (φ t y) + R (φ t y)) (Icc 0 τ) t) :
    ∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun s ↦ fderiv ℝ (φ s) z₀)
      ((A + fderiv ℝ R (φ t z₀)).comp (fderiv ℝ (φ t) z₀)) (Icc 0 τ) t := by
  obtain ⟨r, hr_pos, C, hBU, hBΩ, hB_bound⟩ :=
    exists_ball_bound_on_Icc hτ hS hτS hU hz₀ hΩ hφΩ hφ_cd hR_cd
  let G y s := A (φ s y) + R (φ s y)
  let G' y s := (A + fderiv ℝ R (φ s y)).comp (fderiv ℝ (φ s) y)
  have hφy {y} (hy : y ∈ U) : ContinuousOn (fun s ↦ φ s y) (Icc 0 τ) :=
    hφ_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ hs ↦ ⟨hτS hs, hy⟩
  have hG_cont y (hy : y ∈ Metric.ball z₀ r) : ContinuousOn (G y) (Icc 0 τ) :=
    (A.continuous.comp_continuousOn (hφy (hBU hy))).add
      (hR_cd.continuousOn.comp (hφy (hBU hy)) fun s hs ↦ hBΩ s hs y hy)
  have hφ_int y (hy : y ∈ Metric.ball z₀ r) t (ht : t ∈ Icc 0 τ) :
      φ t y = y + ∫ s in (0 : ℝ)..t, G y s := by
    rcases ht.1.eq_or_lt with rfl | ht_pos; · simp [hφ0 y (hBU hy)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le
      ((hφy (hBU hy)).mono (Icc_subset_Icc_right ht.2)) (fun s hs ↦
        have hm := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
        (hode y (hBU hy) s (mem_of_mem_nhds hm) (hBΩ s (mem_of_mem_nhds hm) y hy)).hasDerivAt hm)
      (((hG_cont y hy).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht_pos.le)
    change ∫ s in (0 : ℝ)..t, G y s = φ t y - φ 0 y at hftc
    rw [hφ0 y (hBU hy)] at hftc; exact eq_add_of_sub_eq' hftc.symm
  have hG'_cont : ContinuousOn (G' z₀) (Icc 0 τ) := (continuousOn_const.add
    ((hR_cd.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp (hφy hz₀) hφΩ)).clm_comp
    ((continuousOn_fderiv_uncurry_snd hS hU hφ_cd).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ hs ↦ ⟨hτS hs, hz₀⟩)
  have hfderiv_eq t (ht : t ∈ Icc 0 τ) :
      fderiv ℝ (φ t) z₀ = ContinuousLinearMap.id ℝ E + ∫ s in (0 : ℝ)..t, G' z₀ s := by
    have hsub_t : uIcc 0 t ⊆ Icc 0 τ := uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2
    have hI : HasFDerivAt (fun y ↦ ∫ s in (0 : ℝ)..t, G y s) (∫ s in (0 : ℝ)..t, G' z₀ s) z₀ :=
      hasFDerivAt_integral_of_dominated_of_fderiv_le'' (F := G) (F' := G') (bound := fun _ ↦ C)
        (Metric.ball_mem_nhds z₀ hr_pos) (Filter.mem_of_superset (Metric.ball_mem_nhds z₀ hr_pos)
          fun y hy ↦ ((hG_cont y hy).mono (uIoc_subset_uIcc.trans hsub_t)).aestronglyMeasurable
            measurableSet_uIoc)
        ((hG_cont z₀ (Metric.mem_ball_self hr_pos)).mono hsub_t).intervalIntegrable
        ((hG'_cont.mono (uIoc_subset_uIcc.trans hsub_t)).aestronglyMeasurable measurableSet_uIoc)
        (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs y hy ↦
          hB_bound s (hsub_t (uIoc_subset_uIcc hs)) y hy) intervalIntegrable_const
        (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs y hy ↦ by
          have hm := hsub_t (uIoc_subset_uIcc hs)
          have hφ_fd : HasFDerivAt (φ s) (fderiv ℝ (φ s) y) y := by
            have hc := hasFDerivAt_uncurry_snd hS hU hφ_cd (hτS hm) (hBU hy); rwa [hc.fderiv]
          have hR_fd : HasFDerivAt R (fderiv ℝ R (φ s y)) (φ s y) :=
            ((hR_cd.differentiableOn one_ne_zero (φ s y) (hBΩ s hm y hy)).differentiableAt
              (hΩ.mem_nhds (hBΩ s hm y hy))).hasFDerivAt
          exact ((A.hasFDerivAt.comp y hφ_fd).add (hR_fd.comp y hφ_fd)).congr_fderiv
            (by ext v; simp [G']))
    exact ((hasFDerivAt_id z₀).add hI).congr_of_eventuallyEq
      (Filter.mem_of_superset (Metric.ball_mem_nhds z₀ hr_pos)
        fun y hy ↦ hφ_int y hy t ht) |>.fderiv
  let g s := G' z₀ (max 0 (min τ s))
  have hg_eq s (hs : s ∈ Icc 0 τ) : g s = G' z₀ s := by simp [g, min_eq_right hs.2,
    max_eq_right hs.1]
  have hg_cont : Continuous g := hG'_cont.comp_continuous (continuous_const.max
    (continuous_const.min continuous_id)) fun _ ↦ ⟨le_max_left _ _, max_le hτ (min_le_left _ _)⟩
  intro t ht; change HasDerivWithinAt (fun s ↦ fderiv ℝ (φ s) z₀) (G' z₀ t) (Icc 0 τ) t
  rw [← hg_eq t ht]; exact ((hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add
    (ContinuousLinearMap.id ℝ E)).hasDerivWithinAt.congr_of_mem (fun r hr ↦ by
      rw [hfderiv_eq r hr]; congr 1; exact intervalIntegral.integral_congr fun s hs ↦
        (hg_eq s (Icc_subset_Icc_right hr.2 (uIcc_of_le hr.1 ▸ hs))).symm) ht

/-- Forward Duhamel variational formula (Eq. 822) for `M₊(t) = fderiv ℝ (φ t) z₀`. -/
theorem fderiv_perturbation_duhamel {z₀ : E} {τ : ℝ} (hτ : 0 ≤ τ) (hS : IsOpen S)
    (hτS : Icc 0 τ ⊆ S) (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hΩ : IsOpen Ω)
    (hφΩ : ∀ t ∈ Icc 0 τ, φ t z₀ ∈ Ω) (hφ_cd : ContDiffOn ℝ 1 (Function.uncurry φ) (S ×ˢ U))
    (hR_cd : ContDiffOn ℝ 1 R Ω) (hφ0 : ∀ y ∈ U, φ 0 y = y) (hode : ∀ y ∈ U, ∀ t ∈ Icc 0 τ,
      φ t y ∈ Ω → HasDerivWithinAt (fun s ↦ φ s y) (A (φ t y) + R (φ t y)) (Icc 0 τ) t) :
    ∀ t ∈ Icc 0 τ, fderiv ℝ (φ t) z₀ = NormedSpace.exp (t • A) +
      ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • A)).comp
        ((fderiv ℝ R (φ s z₀)).comp (fderiv ℝ (φ s) z₀)) :=
  duhamel_operator_sol ((hasFDerivAt_id z₀).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hz₀) fun y hy ↦ hφ0 y hy)).fderiv
    (hasDerivWithinAt_fderiv_perturbation hτ hS hτS hU hz₀ hΩ hφΩ hφ_cd hR_cd hφ0 hode)
    ((hR_cd.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp (hφ_cd.continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) fun _ hs ↦ ⟨hτS hs, hz₀⟩) hφΩ)

/-- Backward Duhamel variational formula (App. A, l. 843) for `M₋(t) = fderiv ℝ (φ (-t)) z₀`. -/
theorem fderiv_neg_perturbation_duhamel {z₀ : E} {τ : ℝ} (hτ : 0 ≤ τ) (hS : IsOpen S)
    (hτS : Icc (-τ) τ ⊆ S) (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hΩ : IsOpen Ω)
    (hφΩ : ∀ t ∈ Icc (-τ) τ, φ t z₀ ∈ Ω) (hφ_cd : ContDiffOn ℝ 1 (Function.uncurry φ) (S ×ˢ U))
    (hR_cd : ContDiffOn ℝ 1 R Ω) (hφ0 : ∀ y ∈ U, φ 0 y = y) (hode : ∀ y ∈ U, ∀ t ∈ Icc (-τ) τ,
      φ t y ∈ Ω → HasDerivWithinAt (fun s ↦ φ s y) (A (φ t y) + R (φ t y)) (Icc (-τ) τ) t) :
    ∀ t ∈ Icc 0 τ, fderiv ℝ (φ (-t)) z₀ = NormedSpace.exp (t • (-A)) +
      ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • (-A))).comp
        ((-fderiv ℝ R (φ (-s) z₀)).comp (fderiv ℝ (φ (-s)) z₀)) := by
  let φ' t y := φ (-t) y
  have hneg {s : ℝ} (hs : s ∈ Icc 0 τ) : -s ∈ Icc (-τ) τ :=
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hres := fderiv_perturbation_duhamel (A := -A) (R := -R) (φ := φ') hτ hS.neg
    (fun _ ht ↦ hτS (hneg ht)) hU hz₀ hΩ (fun _ ht ↦ hφΩ _ (hneg ht))
    (hφ_cd.comp (contDiff_fst.neg.prodMk contDiff_snd).contDiffOn fun _ hp ↦ ⟨hp.1, hp.2⟩)
    hR_cd.neg (fun y hy ↦ by simp [φ', hφ0 y hy]) (fun y hy t ht hm ↦ ((hode y hy (-t) (hneg ht)
      hm).scomp t (hasDerivAt_neg t).hasDerivWithinAt fun _ hs ↦ hneg hs).congr_deriv
        (by simp [φ', Pi.neg_apply]))
  have hnr (s : ℝ) : fderiv ℝ (-R) (φ' s z₀) = -fderiv ℝ R (φ (-s) z₀) := fderiv_fun_neg (f := R)
  intro t ht; simpa [φ', hnr] using hres t ht

end LocalVariational

/-- Global Lipschitz `C¹` flow specialization of the Duhamel identity, reusing
`TauCeti.hasDerivAt_fderiv_flowOfLipschitz`. -/
theorem fderiv_flowOfLipschitz_perturbation_duhamel {A : E →L[ℝ] E} {R : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K (fun z ↦ A z + R z)) (hR_cd : ContDiff ℝ 1 R) (z₀ : E) {t : ℝ}
    (ht : 0 ≤ t) : fderiv ℝ (TauCeti.flowOfLipschitz (fun z ↦ A z + R z) hv t) z₀ =
      NormedSpace.exp (t • A) + ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • A)).comp
        ((fderiv ℝ R (TauCeti.flowOfLipschitz (fun z ↦ A z + R z) hv s z₀)).comp
          (fderiv ℝ (TauCeti.flowOfLipschitz (fun z ↦ A z + R z) hv s) z₀)) := by
  let v z := A z + R z; let M s := fderiv ℝ (TauCeti.flowOfLipschitz v hv s) z₀
  have hM0 : M 0 = ContinuousLinearMap.id ℝ E := ((hasFDerivAt_id z₀).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (TauCeti.flowOfLipschitz v hv).map_zero' y)).fderiv
  have hM_deriv : ∀ s ∈ Icc 0 t, HasDerivWithinAt M
      ((A + fderiv ℝ R (TauCeti.flowOfLipschitz v hv s z₀)).comp (M s)) (Icc 0 t) s :=
    fun s _ ↦ by
      have hd := TauCeti.hasDerivAt_fderiv_flowOfLipschitz hv (A.contDiff.add hR_cd) z₀ s
      have hfv : fderiv ℝ v (TauCeti.flowOfLipschitz v hv s z₀) =
          A + fderiv ℝ R (TauCeti.flowOfLipschitz v hv s z₀) :=
        ((A.hasFDerivAt (x := TauCeti.flowOfLipschitz v hv s z₀)).add
          ((hR_cd.differentiable one_ne_zero).differentiableAt.hasFDerivAt)).fderiv
      rw [hfv] at hd; exact hd.hasDerivWithinAt
  exact duhamel_operator_sol hM0 hM_deriv ((hR_cd.continuous_fderiv one_ne_zero).comp
    ((TauCeti.flowOfLipschitz v hv).continuous continuous_id continuous_const)).continuousOn
    t ⟨ht, le_rfl⟩

end Duhamel

/-! ### 3. Escape-Time Scale and Integrated Perturbation Bound -/
section IntegratedPerturbation

/-- Local hyperbolic escape-time scale `τ_ρ(δ) = λ⁻¹ ln(ρ / (C₀ δ))` (Eq. 312). -/
noncomputable def escapeTimeScale (ρ C₀ lam δ : ℝ) : ℝ := lam⁻¹ * Real.log (ρ / (C₀ * δ))
/-- Definitional unfolding of `escapeTimeScale`. -/
theorem escapeTimeScale_def (ρ C₀ lam δ : ℝ) :
    escapeTimeScale ρ C₀ lam δ = lam⁻¹ * Real.log (ρ / (C₀ * δ)) := by rw [escapeTimeScale]

theorem escapeTimeScale_pos {ρ C₀ lam δ : ℝ} (hC₀ : 0 < C₀) (hlam : 0 < lam)
    (hδ : 0 < δ) (hsub : C₀ * δ < ρ) : 0 < escapeTimeScale ρ C₀ lam δ :=
  escapeTimeScale_def _ _ _ _ ▸
    mul_pos (inv_pos.mpr hlam) (Real.log_pos ((one_lt_div (mul_pos hC₀ hδ)).mpr hsub))

theorem exp_lam_mul_escapeTimeScale {ρ C₀ lam δ : ℝ} (hρ : 0 < ρ) (hC₀ : 0 < C₀)
    (hlam : lam ≠ 0) (hδ : 0 < δ) :
    Real.exp (lam * escapeTimeScale ρ C₀ lam δ) = ρ / (C₀ * δ) := by
  rw [escapeTimeScale_def, ← mul_assoc, mul_inv_cancel₀ hlam, one_mul,
    Real.exp_log (div_pos hρ (mul_pos hC₀ hδ))]

/-- Asymptotic expansion `τ_ρ(δ) = λ⁻¹ ln(1/δ) + O(1)` as `δ → 0⁺` (Eq. 314). -/
theorem escapeTimeScale_isBigO {ρ C₀ lam : ℝ} (hρ : 0 < ρ) (hC₀ : 0 < C₀) :
    (fun δ ↦ escapeTimeScale ρ C₀ lam δ - lam⁻¹ * Real.log δ⁻¹) =O[𝓝[>] 0]
      (fun _ : ℝ ↦ (1 : ℝ)) :=
  Asymptotics.IsBigO.of_bound |lam⁻¹ * Real.log (ρ / C₀)| <|
    eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ by
      rw [escapeTimeScale_def, show ρ / (C₀ * δ) = (ρ / C₀) * δ⁻¹ by ring, Real.log_mul
        (div_pos hρ hC₀).ne' (inv_pos.mpr hδ).ne', mul_add, add_sub_cancel_right,
        Real.norm_eq_abs, norm_one, mul_one]

theorem integral_exp_mul_sub_one {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (a * s) = (Real.exp (a * t) - 1) / a := by
  have hd : ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun r ↦ a⁻¹ * Real.exp (a * r)) (Real.exp (a * s)) s := fun s _ ↦
    (((hasDerivAt_id' s).const_mul a).exp.const_mul a⁻¹).congr_deriv (by field_simp [ha])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
  simp only [mul_zero, Real.exp_zero]; ring

/-- Pointwise operator-norm bound on `DR(φ(s, z₀))` along an orbit (Eqs. 286, 294, 827). -/
theorem norm_fderiv_along_orbit_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : E → E} {φ : ℝ → E → E} {Ω : Set E} {z₀ : E} {K ν C₀ δ lam s : ℝ}
    (hK : 0 ≤ K) (hν : 0 ≤ ν) (hC₀ : 0 ≤ C₀) (hδ : 0 ≤ δ) (hmem : φ s z₀ ∈ Ω)
    (hDR : ∀ z ∈ Ω, ‖fderiv ℝ R z‖ ≤ K * ‖z‖ ^ ν)
    (horbit : ‖φ s z₀‖ ≤ C₀ * δ * Real.exp (lam * s)) :
    ‖fderiv ℝ R (φ s z₀)‖ ≤ K * C₀ ^ ν * δ ^ ν * Real.exp (ν * lam * s) :=
  (hDR _ hmem).trans <| (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) horbit hν) hK).trans_eq <| by
      rw [Real.mul_rpow (mul_nonneg hC₀ hδ) (Real.exp_pos _).le,
        Real.mul_rpow hC₀ hδ, ← Real.exp_mul]; ring_nf

/-- Integrated nonlinear perturbation bound (Eq. 835, first inequality). -/
theorem integral_norm_perturbation_le {F : Type*} [NormedAddCommGroup F]
    {B : ℝ → F} {K C₀ δ ν lam t : ℝ} (ht : 0 ≤ t) (hν : 0 < ν) (hlam : 0 < lam)
    (hB_cont : ContinuousOn B (Icc 0 t))
    (hB_bound : ∀ s ∈ Icc 0 t, ‖B s‖ ≤ K * C₀ ^ ν * δ ^ ν * Real.exp (ν * lam * s)) :
    ∫ s in (0 : ℝ)..t, ‖B s‖ ≤
      K * C₀ ^ ν * δ ^ ν * ((Real.exp (ν * lam * t) - 1) / (ν * lam)) :=
  (intervalIntegral.integral_mono_on ht (hB_cont.norm.intervalIntegrable_of_Icc ht)
    (Continuous.intervalIntegrable (by fun_prop) 0 t) hB_bound).trans_eq <| by
      rw [intervalIntegral.integral_const_mul, integral_exp_mul_sub_one (mul_pos hν hlam).ne']

/-- Uniform escape-time upper bound `(K C₀^ν δ^ν)/(ν λ)(e^{ν λ t} - 1) ≤ K ρ^ν / (ν λ)`. -/
theorem perturbation_integral_le_escape_bound {ρ K C₀ δ ν lam t : ℝ} (hρ : 0 < ρ)
    (hK : 0 ≤ K) (hC₀ : 0 < C₀) (hδ : 0 < δ) (hν : 0 < ν) (hlam : 0 < lam)
    (ht : t ≤ escapeTimeScale ρ C₀ lam δ) :
    K * C₀ ^ ν * δ ^ ν * ((Real.exp (ν * lam * t) - 1) / (ν * lam)) ≤ K * ρ ^ ν / (ν * lam) := by
  have hlt : lam * t ≤ Real.log (ρ / (C₀ * δ)) := (mul_le_mul_of_nonneg_left ht hlam.le).trans_eq
    (by rw [escapeTimeScale_def, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul])
  have hexp : Real.exp (ν * lam * t) ≤ (ρ / (C₀ * δ)) ^ ν :=
    ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt hν.le)).trans_eq' (by ring_nf)).trans_eq
      (by rw [mul_comm ν, Real.exp_mul, Real.exp_log (div_pos hρ (mul_pos hC₀ hδ))])
  exact ((mul_le_mul_of_nonneg_left (by linarith : Real.exp (ν * lam * t) - 1 ≤
      (ρ / (C₀ * δ)) ^ ν) (by positivity : 0 ≤ K * C₀ ^ ν * δ ^ ν / (ν * lam))).trans_eq'
    (by ring)).trans_eq (by
      rw [Real.div_rpow hρ.le (mul_pos hC₀ hδ).le, Real.mul_rpow hC₀.le hδ.le]
      field_simp [(Real.rpow_pos_of_pos hC₀ ν).ne', (Real.rpow_pos_of_pos hδ ν).ne'])

end IntegratedPerturbation

/-! ### 4. Uniform Grönwall Bound and Duhamel Relative Error -/
section UniformBound
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma duhamel_integral_norm_le {A : E →L[ℝ] E} {B M : ℝ → E →L[ℝ] E} {m : ℝ → ℝ}
    {τ C_A lam t : ℝ} (ht : t ∈ Icc 0 τ) (hC_A : 0 ≤ C_A) (hM_cont : ContinuousOn M (Icc 0 τ))
    (hB_cont : ContinuousOn B (Icc 0 τ)) (hm_cont : ContinuousOn m (Icc 0 τ))
    (hA_bound : ∀ r ∈ Icc 0 τ, ‖NormedSpace.exp (r • A)‖ ≤ C_A * Real.exp (lam * r))
    (hM_bound : ∀ s ∈ Icc 0 τ, ‖M s‖ ≤ m s) :
    ‖∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • A)).comp ((B s).comp (M s))‖ ≤
      ∫ s in (0 : ℝ)..t, (C_A * Real.exp (lam * (t - s))) * ‖B s‖ * m s := by
  have hsub : Icc 0 t ⊆ Icc 0 τ := Icc_subset_Icc_right ht.2
  refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
    (intervalIntegral.integral_mono_on ht.1
      (((((differentiable_exp_smul_const ℝ A).continuous.comp (continuous_const.sub
        continuous_id)).continuousOn.mono hsub).clm_comp ((hB_cont.mono hsub).clm_comp
        (hM_cont.mono hsub))).norm.intervalIntegrable_of_Icc ht.1)
      ((((continuousOn_const.mul (Continuous.continuousOn (by fun_prop))).mul
        (hB_cont.mono hsub).norm).mul (hm_cont.mono hsub)).intervalIntegrable_of_Icc ht.1)
      fun s hs ↦ ?_)
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans <|
    (mul_le_mul (hA_bound (t - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht.2]⟩)
      (mul_le_mul_of_nonneg_left (hM_bound s (hsub hs)) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hC_A (Real.exp_pos _).le)).trans_eq
      (by ring)

/-- Operator norm bound: `‖M t‖ ≤ C_A * exp (C_A * ∫₀ᵗ ‖B s‖ ds) * exp (λ t)`. -/
theorem duhamel_norm_le_exp_integral {A : E →L[ℝ] E} {B M : ℝ → E →L[ℝ] E} {τ C_A lam : ℝ}
    (hC_A : 0 ≤ C_A) (hM_cont : ContinuousOn M (Icc 0 τ)) (hB_cont : ContinuousOn B (Icc 0 τ))
    (hA_bound : ∀ r ∈ Icc 0 τ, ‖NormedSpace.exp (r • A)‖ ≤ C_A * Real.exp (lam * r))
    (hduh : ∀ t ∈ Icc 0 τ, M t = NormedSpace.exp (t • A) +
      ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • A)).comp ((B s).comp (M s))) :
    ∀ t ∈ Icc 0 τ, ‖M t‖ ≤
      C_A * Real.exp (C_A * ∫ s in (0 : ℝ)..t, ‖B s‖) * Real.exp (lam * t) := by
  let u t := Real.exp (-lam * t) * ‖M t‖; let k s := C_A * ‖B s‖
  have hgr : ∀ t ∈ Icc 0 τ, u t ≤ C_A + ∫ s in (0 : ℝ)..t, k s * u s := fun t ht ↦ by
    have hM_le : ‖M t‖ ≤ C_A * Real.exp (lam * t) + ∫ s in (0 : ℝ)..t,
        (C_A * Real.exp (lam * (t - s))) * ‖B s‖ * ‖M s‖ := by
      rw [hduh t ht]; exact (norm_add_le _ _).trans (add_le_add (hA_bound t ht)
        (duhamel_integral_norm_le ht hC_A hM_cont hB_cont hM_cont.norm hA_bound fun _ _ ↦ le_rfl))
    have h_eq : Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, (C_A * Real.exp (lam * (t - s))) *
        ‖B s‖ * ‖M s‖ = ∫ s in (0 : ℝ)..t, k s * u s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [show Real.exp (-lam * t) * ((C_A * Real.exp (lam * (t - s))) * ‖B s‖ * ‖M s‖) =
          (C_A * ‖B s‖) * ((Real.exp (-lam * t) * Real.exp (lam * (t - s))) * ‖M s‖) by ring,
        ← Real.exp_add, show -lam * t + lam * (t - s) = -lam * s by ring]
    exact (mul_le_mul_of_nonneg_left hM_le (Real.exp_pos _).le).trans_eq <| by
      rw [mul_add, ← h_eq, mul_comm C_A, ← mul_assoc, ← Real.exp_add]; simp
  have hres := le_mul_exp_integral_of_le_add_integral
    ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn.mul hM_cont.norm)
    (continuousOn_const.mul hB_cont.norm) (fun _ _ ↦ mul_nonneg hC_A (norm_nonneg _)) hgr
  intro t ht; have hut := hres t ht
  change Real.exp (-lam * t) * ‖M t‖ ≤ C_A * Real.exp (∫ s in (0 : ℝ)..t, C_A * ‖B s‖) at hut
  rw [intervalIntegral.integral_const_mul] at hut
  exact (show ‖M t‖ = (Real.exp (-lam * t) * ‖M t‖) * Real.exp (lam * t) by
    rw [mul_right_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]) ▸
    mul_le_mul_of_nonneg_right hut (Real.exp_pos _).le

/-- **Uniform Grönwall bound on `[0, τ]` for `τ ≤ τ_ρ(δ)` (Eq. 840)**. -/
theorem duhamel_uniform_bound {A : E →L[ℝ] E} {B M : ℝ → E →L[ℝ] E}
    {τ ρ C_A K C₀ δ ν lam : ℝ} (hρ : 0 < ρ) (hC_A : 0 ≤ C_A) (hK : 0 ≤ K) (hC₀ : 0 < C₀)
    (hδ : 0 < δ) (hν : 0 < ν) (hlam : 0 < lam) (hτ : τ ≤ escapeTimeScale ρ C₀ lam δ)
    (hM_cont : ContinuousOn M (Icc 0 τ)) (hB_cont : ContinuousOn B (Icc 0 τ))
    (hA_bound : ∀ r ∈ Icc 0 τ, ‖NormedSpace.exp (r • A)‖ ≤ C_A * Real.exp (lam * r))
    (hB_bound : ∀ s ∈ Icc 0 τ, ‖B s‖ ≤ K * C₀ ^ ν * δ ^ ν * Real.exp (ν * lam * s))
    (hduh : ∀ t ∈ Icc 0 τ, M t = NormedSpace.exp (t • A) +
      ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • A)).comp ((B s).comp (M s))) :
    ∀ t ∈ Icc 0 τ, ‖M t‖ ≤
      (C_A * Real.exp (C_A * K * ρ ^ ν / (ν * lam))) * Real.exp (lam * t) := fun t ht ↦
  (duhamel_norm_le_exp_integral hC_A hM_cont hB_cont hA_bound hduh t ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_left ((integral_norm_perturbation_le ht.1 hν hlam
        (hB_cont.mono (Icc_subset_Icc_right ht.2)) fun s hs ↦ hB_bound s
        (Icc_subset_Icc_right ht.2 hs)).trans (perturbation_integral_le_escape_bound hρ hK hC₀ hδ
        hν hlam (ht.2.trans hτ))) hC_A).trans_eq (by ring))) hC_A) (Real.exp_pos _).le)

/-- **Duhamel relative error bound (Eq. 846)**. -/
theorem duhamel_rel_error_bound {A : E →L[ℝ] E} {B M : ℝ → E →L[ℝ] E}
    {τ C_A C_M K C₀ δ ν lam : ℝ} (hC_A : 0 ≤ C_A) (hC_M : 0 ≤ C_M) (hν : 0 < ν) (hlam : 0 < lam)
    (hM_cont : ContinuousOn M (Icc 0 τ)) (hB_cont : ContinuousOn B (Icc 0 τ))
    (hA_bound : ∀ r ∈ Icc 0 τ, ‖NormedSpace.exp (r • A)‖ ≤ C_A * Real.exp (lam * r))
    (hM_bound : ∀ t ∈ Icc 0 τ, ‖M t‖ ≤ C_M * Real.exp (lam * t))
    (hB_bound : ∀ s ∈ Icc 0 τ, ‖B s‖ ≤ K * C₀ ^ ν * δ ^ ν * Real.exp (ν * lam * s))
    (hduh : ∀ t ∈ Icc 0 τ, M t = NormedSpace.exp (t • A) +
      ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • A)).comp ((B s).comp (M s))) :
    ∀ t ∈ Icc 0 τ, ‖M t - NormedSpace.exp (t • A)‖ / Real.exp (lam * t) ≤
      (C_A * C_M * K * C₀ ^ ν) * δ ^ ν *
        ((Real.exp (ν * lam * t) - 1) / (ν * lam)) := fun t ht ↦ by
  have h_eq : ∫ s in (0 : ℝ)..t, (C_A * Real.exp (lam * (t - s))) * ‖B s‖ *
        (C_M * Real.exp (lam * s)) = (C_A * C_M * Real.exp (lam * t)) * ∫ s in (0 : ℝ)..t,
        ‖B s‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [show (C_A * Real.exp (lam * (t - s))) * ‖B s‖ * (C_M * Real.exp (lam * s)) =
        C_A * C_M * (Real.exp (lam * (t - s)) * Real.exp (lam * s)) * ‖B s‖ by ring,
      ← Real.exp_add, show lam * (t - s) + lam * s = lam * t by ring]
  have hdiv : ‖M t - NormedSpace.exp (t • A)‖ / Real.exp (lam * t) ≤
      (C_A * C_M) * ∫ s in (0 : ℝ)..t, ‖B s‖ := by
    rw [div_le_iff₀ (Real.exp_pos _), hduh t ht, add_sub_cancel_left]
    exact (h_eq ▸ duhamel_integral_norm_le ht hC_A hM_cont hB_cont
      (by fun_prop : ContinuousOn (fun s ↦ C_M * Real.exp (lam * s)) (Icc 0 τ)) hA_bound
      hM_bound).trans_eq (by ring)
  exact (hdiv.trans (mul_le_mul_of_nonneg_left (integral_norm_perturbation_le ht.1 hν hlam
    (hB_cont.mono (Icc_subset_Icc_right ht.2)) fun s hs ↦
      hB_bound s (Icc_subset_Icc_right ht.2 hs)) (mul_nonneg hC_A hC_M))).trans_eq (by ring)

section TangentBounds
variable {A : E →L[ℝ] E} {R : E → E} {φ : ℝ → E → E} {S : Set ℝ} {U Ω : Set E}

/-- Forward tangent-map uniform Grönwall and Duhamel relative error bounds for a `C¹` ODE
family. -/
theorem tangentMap_fwd_duhamel_bound {z₀ : E} {τ ρ C_A K C₀ δ ν lam : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ escapeTimeScale ρ C₀ lam δ) (hρ : 0 < ρ) (hC_A : 0 ≤ C_A)
    (hK : 0 ≤ K) (hC₀ : 0 < C₀) (hδ : 0 < δ) (hν : 0 < ν) (hlam : 0 < lam)
    (hS : IsOpen S) (hτS : Icc 0 τ ⊆ S) (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hΩ : IsOpen Ω)
    (hφΩ : ∀ t ∈ Icc 0 τ, φ t z₀ ∈ Ω) (hφ_cd : ContDiffOn ℝ 1 (Function.uncurry φ) (S ×ˢ U))
    (hR_cd : ContDiffOn ℝ 1 R Ω) (hφ0 : ∀ y ∈ U, φ 0 y = y) (hode : ∀ y ∈ U, ∀ t ∈ Icc 0 τ,
      φ t y ∈ Ω → HasDerivWithinAt (fun s ↦ φ s y) (A (φ t y) + R (φ t y)) (Icc 0 τ) t)
    (hA_bound : ∀ r ∈ Icc 0 τ, ‖NormedSpace.exp (r • A)‖ ≤ C_A * Real.exp (lam * r))
    (hDR : ∀ z ∈ Ω, ‖fderiv ℝ R z‖ ≤ K * ‖z‖ ^ ν)
    (horbit : ∀ s ∈ Icc 0 τ, ‖φ s z₀‖ ≤ C₀ * δ * Real.exp (lam * s)) :
    let C_M := C_A * Real.exp (C_A * K * ρ ^ ν / (ν * lam))
    ∀ t ∈ Icc 0 τ, ‖fderiv ℝ (φ t) z₀‖ ≤ C_M * Real.exp (lam * t) ∧
      ‖fderiv ℝ (φ t) z₀ - NormedSpace.exp (t • A)‖ / Real.exp (lam * t) ≤
        (C_A * C_M * K * C₀ ^ ν) * δ ^ ν * ((Real.exp (ν * lam * t) - 1) / (ν * lam)) := by
  intro C_M t ht
  have hM_cont : ContinuousOn (fun s ↦ fderiv ℝ (φ s) z₀) (Icc 0 τ) :=
    (continuousOn_fderiv_uncurry_snd hS hU hφ_cd).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ hs ↦ ⟨hτS hs, hz₀⟩
  have hB_cont : ContinuousOn (fun s ↦ fderiv ℝ R (φ s z₀)) (Icc 0 τ) :=
    (hR_cd.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp (hφ_cd.continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) fun _ hs ↦ ⟨hτS hs, hz₀⟩) hφΩ
  have hB_bound s (hs : s ∈ Icc 0 τ) := norm_fderiv_along_orbit_le hK hν.le hC₀.le hδ.le
    (hφΩ s hs) hDR (horbit s hs)
  have hduh := fderiv_perturbation_duhamel hτ0 hS hτS hU hz₀ hΩ hφΩ hφ_cd hR_cd hφ0 hode
  have hM_unif := duhamel_uniform_bound hρ hC_A hK hC₀ hδ hν hlam hτ hM_cont hB_cont hA_bound
    hB_bound hduh
  exact ⟨hM_unif t ht, duhamel_rel_error_bound hC_A (mul_nonneg hC_A (Real.exp_pos _).le)
    hν hlam hM_cont hB_cont hA_bound hM_unif hB_bound hduh t ht⟩

/-- Backward tangent-map uniform Grönwall and Duhamel relative error bounds (App. A, l. 843). -/
theorem tangentMap_bwd_duhamel_bound {z₀ : E} {τ ρ C_A K C₀ δ ν lam : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ escapeTimeScale ρ C₀ lam δ) (hρ : 0 < ρ) (hC_A : 0 ≤ C_A)
    (hK : 0 ≤ K) (hC₀ : 0 < C₀) (hδ : 0 < δ) (hν : 0 < ν) (hlam : 0 < lam)
    (hS : IsOpen S) (hτS : Icc (-τ) τ ⊆ S) (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hΩ : IsOpen Ω)
    (hφΩ : ∀ t ∈ Icc (-τ) τ, φ t z₀ ∈ Ω) (hφ_cd : ContDiffOn ℝ 1 (Function.uncurry φ) (S ×ˢ U))
    (hR_cd : ContDiffOn ℝ 1 R Ω) (hφ0 : ∀ y ∈ U, φ 0 y = y) (hode : ∀ y ∈ U, ∀ t ∈ Icc (-τ) τ,
      φ t y ∈ Ω → HasDerivWithinAt (fun s ↦ φ s y) (A (φ t y) + R (φ t y)) (Icc (-τ) τ) t)
    (hA_bound : ∀ r ∈ Icc 0 τ, ‖NormedSpace.exp (r • (-A))‖ ≤ C_A * Real.exp (lam * r))
    (hDR : ∀ z ∈ Ω, ‖fderiv ℝ R z‖ ≤ K * ‖z‖ ^ ν)
    (horbit : ∀ s ∈ Icc 0 τ, ‖φ (-s) z₀‖ ≤ C₀ * δ * Real.exp (lam * s)) :
    let C_M := C_A * Real.exp (C_A * K * ρ ^ ν / (ν * lam))
    ∀ t ∈ Icc 0 τ, ‖fderiv ℝ (φ (-t)) z₀‖ ≤ C_M * Real.exp (lam * t) ∧
      ‖fderiv ℝ (φ (-t)) z₀ - NormedSpace.exp ((-t) • A)‖ / Real.exp (lam * t) ≤
        (C_A * C_M * K * C₀ ^ ν) * δ ^ ν * ((Real.exp (ν * lam * t) - 1) / (ν * lam)) := by
  let φ' t y := φ (-t) y
  have hneg {s : ℝ} (hs : s ∈ Icc 0 τ) : -s ∈ Icc (-τ) τ :=
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hnr z : fderiv ℝ (-R) z = -fderiv ℝ R z := fderiv_fun_neg (f := R)
  have hres := tangentMap_fwd_duhamel_bound (A := -A) (R := -R) (φ := φ') hτ0 hτ hρ
    hC_A hK hC₀ hδ hν hlam hS.neg (fun _ ht ↦ hτS (hneg ht)) hU hz₀ hΩ
    (fun _ ht ↦ hφΩ _ (hneg ht))
    (hφ_cd.comp (contDiff_fst.neg.prodMk contDiff_snd).contDiffOn fun _ hp ↦ ⟨hp.1, hp.2⟩)
    hR_cd.neg (fun y hy ↦ by simp [φ', hφ0 y hy]) (fun y hy t ht hm ↦ ((hode y hy (-t) (hneg ht)
      hm).scomp t (hasDerivAt_neg t).hasDerivWithinAt fun _ hs ↦ hneg hs).congr_deriv
        (by simp [φ', Pi.neg_apply]))
    hA_bound (fun z hz ↦ by simpa [hnr, norm_neg] using hDR z hz) horbit
  intro C_M t ht; simpa [φ', smul_neg, ← neg_smul] using hres t ht

end TangentBounds
end UniformBound
end Papers.arxiv_2609_14378

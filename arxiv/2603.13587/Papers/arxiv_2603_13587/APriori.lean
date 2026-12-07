module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "State-space models
   through the lens of ensemble control", arXiv:2603.13587v1, https://arxiv.org/abs/2603.13587.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13587.RepairedAssumption
public import PaperLib.Analysis.ODE.Caratheodory

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Well-Posedness and Uniform A Priori Estimates (Lemma 4.1 Part (1))

Well-posedness, Carathéodory-Lipschitz existence and uniqueness, and uniform spatial and
time-Lipschitz a priori estimates for the forward state equation and backward adjoint equation
of the state-space model ensemble training problem $(\mathbf{PS})$, proved under standard Lean
axioms.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.13587v1`):
Lemma 4.1 Part (1) and Appendix A (Part (1)).
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal Interval InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Admissibility, Evaluation Operators, and Carathéodory-Grönwall Helpers -/

section Helpers

/-- Any control `u` continuous on `[0, T]` and taking values in `S.U` is admissible for
`S.toEnsembleProblem`. -/
theorem isAdmissibleControl_of_continuousOn {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu_cont : ContinuousOn u (Icc 0 S.T))
    (hu_U : ∀ t ∈ Icc 0 S.T, u t ∈ S.U) : IsAdmissibleControl S.toEnsembleProblem u := by
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T, SSMProblem.toEnsembleProblem_U]
  exact ⟨hu_cont.domRestrict.measurable, hu_U⟩

/-- Point evaluation of an output trajectory in $C([0, T]; \mathbb{R}^{d'})$ at time `t`
clamped to `[0, T]`, viewed as a continuous linear map of norm at most `1`. -/
noncomputable def evalTargetAt {n m d d' : ℕ} (S : SSMProblem n m d d') (t : ℝ) :
    C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d')) →L[ℝ] EuclideanSpace ℝ (Fin d') :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f (Set.projIcc 0 S.T S.hT.le t)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
        ContinuousMap.norm_coe_le_norm f (Set.projIcc 0 S.T S.hT.le t))

@[simp]
theorem evalTargetAt_apply {n m d d' : ℕ} (S : SSMProblem n m d d') (t : ℝ)
    (f : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d'))) :
    evalTargetAt S t f = f (Set.projIcc 0 S.T S.hT.le t) := by rfl

theorem evalTargetAt_of_mem {n m d d' : ℕ} (S : SSMProblem n m d d') {t : ℝ}
    (ht : t ∈ Icc 0 S.T) (f : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d'))) :
    evalTargetAt S t f = f ⟨t, ht⟩ := by rw [evalTargetAt_apply, Set.projIcc_of_mem S.hT.le ht]

theorem norm_evalTargetAt_le {n m d d' : ℕ} (S : SSMProblem n m d d') (t : ℝ) :
    ‖evalTargetAt S t‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Matrix transpose as a continuous linear map of operator norm at most `1`. -/
noncomputable def transposeCLM {p q : ℕ} :
    Matrix (Fin p) (Fin q) ℝ →L[ℝ] Matrix (Fin q) (Fin p) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.transpose, map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1 (fun M ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_transpose_eq, one_mul, le_rfl])

@[simp]
theorem transposeCLM_apply {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    transposeCLM M = Mᵀ := by rfl

/-- Evaluation of a matrix-vector product `M ↦ matVec M x` as a continuous linear map depending
linearly and continuously on `x`. -/
noncomputable def matVecApplyCLM {p q : ℕ} :
    EuclideanSpace ℝ (Fin q) →L[ℝ]
      (Matrix (Fin p) (Fin q) ℝ →L[ℝ] EuclideanSpace ℝ (Fin p)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ LinearMap.mkContinuous
        { toFun := fun M ↦ matVec M x, map_add' := fun M₁ M₂ ↦ matVec_add_left M₁ M₂ x
          map_smul' := fun c M ↦ matVec_smul_left c M x }
        ‖x‖ (fun M ↦ by
          simpa only [LinearMap.coe_mk, AddHom.coe_mk, mul_comm] using norm_matVec_le M x)
      map_add' := fun x y ↦ by ext M i; simp [matVec_add_right]
      map_smul' := fun c x ↦ by ext M i; simp [matVec_smul_right] }
    1 (fun x ↦ by
      simpa only [one_mul, LinearMap.coe_mk, AddHom.coe_mk] using
        LinearMap.mkContinuous_norm_le _ (norm_nonneg x) _)

@[simp]
theorem matVecApplyCLM_apply {p q : ℕ} (x : EuclideanSpace ℝ (Fin q))
    (M : Matrix (Fin p) (Fin q) ℝ) : matVecApplyCLM x M = matVec M x := by rfl

theorem norm_matVecApplyCLM_le {p q : ℕ} (x : EuclideanSpace ℝ (Fin q)) :
    ‖(matVecApplyCLM (p := p) x)‖ ≤ ‖x‖ := by
  simpa only [one_mul] using (matVecApplyCLM (p := p) (q := q)).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ zero_le_one _) x

private lemma continuousOn_slice_Icc_U {n m d d' : ℕ} {S : SSMProblem n m d d'} {E : Type*}
    [TopologicalSpace E]
    {F : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) → E}
    (hF : ContinuousOn F (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)) {ω} (hω : ω ∈ S.ΩTilde) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ F (q.1, ω, q.2)) (Icc 0 S.T ×ˢ S.U) :=
  hF.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
    fun _ hq ↦ ⟨hq.1, hω, hq.2⟩

private lemma aesm_domRestrict {m : ℕ} {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {Φ : ℝ × EuclideanSpace ℝ (Fin m) → E}
    (hΦ : ContinuousOn Φ (Icc 0 T ×ˢ U)) {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu_meas : Measurable (Set.domRestrict (Icc 0 T) u)) (hu_U : ∀ t ∈ Icc 0 T, u t ∈ U) :
    AEStronglyMeasurable (fun t ↦ Φ (t, u t)) (volume.restrict (Icc 0 T)) := by
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  have hg : Measurable fun t : ↥(Icc 0 T) ↦
      (⟨(t.1, u t.1), ⟨t.2, hu_U t.1 t.2⟩⟩ : ↥(Icc 0 T ×ˢ U)) :=
    (continuous_subtype_val.measurable.prodMk hu_meas).subtype_mk
  have hc := continuousOn_iff_continuous_domRestrict.mp hΦ
  refine aestronglyMeasurable_iff_aemeasurable_separable.mpr
    ⟨aemeasurable_restrict_of_measurable_subtype measurableSet_Icc (hc.measurable.comp hg),
      range (fun p : ↥(Icc 0 T ×ˢ U) ↦ Φ p.1), hc.stronglyMeasurable.isSeparable_range, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ⟨⟨(t, u t), ⟨ht, hu_U t ht⟩⟩, rfl⟩

private lemma integrableOn_domRestrict_of_bound {m : ℕ} {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {Φ : ℝ × EuclideanSpace ℝ (Fin m) → E}
    (hΦ : ContinuousOn Φ (Icc 0 T ×ˢ U)) {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu_meas : Measurable (Set.domRestrict (Icc 0 T) u)) (hu_U : ∀ t ∈ Icc 0 T, u t ∈ U)
    {C : ℝ} (hC : ∀ t ∈ Icc 0 T, ‖Φ (t, u t)‖ ≤ C) :
    IntegrableOn (fun t ↦ Φ (t, u t)) (Icc 0 T) :=
  IntegrableOn.of_bound measure_Icc_lt_top (aesm_domRestrict hΦ hu_meas hu_U) C
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hC t ht)


/-- Affine Carathéodory vector field `(t, x) ↦ L t x + g t` with `‖L t‖ ≤ M_A` satisfies
`ODE.IsCaratheodoryLipschitzOn` with constant `M_A`. -/
theorem isCaratheodoryLipschitzOn_linear_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : ℝ → E →L[ℝ] E} {g : ℝ → E} {T M_A : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M_A)
    (hL : AEStronglyMeasurable L (volume.restrict (Icc 0 T)))
    (hL_bd : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖L t‖ ≤ M_A) (hg : IntegrableOn g (Icc 0 T)) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ L t x + g t) 0 T (fun _ ↦ M_A) := by
  refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne), Eventually.of_forall fun _ ↦ hM,
    fun x ↦ ((ContinuousLinearMap.apply ℝ E x).continuous.comp_aestronglyMeasurable hL).add
      hg.aestronglyMeasurable, by simpa only [map_zero, zero_add] using hg, ?_⟩
  filter_upwards [hL_bd] with t ht x y; rw [add_sub_add_right_eq_sub, ← map_sub]
  exact ((L t).le_opNorm _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

/-- Forward Grönwall comparison between two integral curves on `[0, T]`. -/
theorem norm_sub_le_forward_full {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : ℝ → E → E} {x₁ x₂ : ℝ → E} {T M_A : ℝ} (hM : 0 ≤ M_A)
    (hf₁ : ODE.IsCaratheodoryLipschitzOn f₁ 0 T (fun _ ↦ M_A))
    (hx₁ : ContinuousOn x₁ (Icc 0 T)) (hx₂ : ContinuousOn x₂ (Icc 0 T))
    (hf₂_int : IntegrableOn (fun s ↦ f₂ s (x₂ s)) (Icc 0 T))
    (h₁ : ∀ t ∈ Icc 0 T, x₁ t = x₁ 0 + ∫ s in (0 : ℝ)..t, f₁ s (x₁ s))
    (h₂ : ∀ t ∈ Icc 0 T, x₂ t = x₂ 0 + ∫ s in (0 : ℝ)..t, f₂ s (x₂ s)) :
    ∀ t ∈ Icc 0 T, ‖x₁ t - x₂ t‖ ≤
      (‖x₁ 0 - x₂ 0‖ + ∫ s in (0 : ℝ)..T, ‖f₁ s (x₂ s) - f₂ s (x₂ s)‖) *
        Real.exp (T * M_A) := fun t ht ↦ by
  refine (ODE.norm_sub_le_of_eq_add_intervalIntegral hf₁ hx₁ hx₂ hf₂_int h₁ h₂ t ht).trans
    (mul_le_mul (add_le_add le_rfl (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hf₁.le).mpr
        (((hf₁.integrableOn_comp hx₂).sub hf₂_int).norm))))
      (by simpa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] using
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hM)) (Real.exp_nonneg _)
      (add_nonneg (norm_nonneg _)
        (intervalIntegral.integral_nonneg hf₁.le fun _ _ ↦ norm_nonneg _)))

/-- Backward Grönwall comparison between two terminal-integral curves on `[0, T]`. -/
theorem norm_sub_le_backward_full {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : ℝ → E → E} {p₁ p₂ : ℝ → E} {T M_A : ℝ} (hM : 0 ≤ M_A)
    (hf₁ : ODE.IsCaratheodoryLipschitzOn f₁ 0 T (fun _ ↦ M_A))
    (hp₁ : ContinuousOn p₁ (Icc 0 T)) (hp₂ : ContinuousOn p₂ (Icc 0 T))
    (hf₂_int : IntegrableOn (fun s ↦ f₂ s (p₂ s)) (Icc 0 T))
    (h₁ : ∀ t ∈ Icc 0 T, p₁ t = p₁ T - ∫ s in t..T, f₁ s (p₁ s))
    (h₂ : ∀ t ∈ Icc 0 T, p₂ t = p₂ T - ∫ s in t..T, f₂ s (p₂ s)) :
    ∀ t ∈ Icc 0 T, ‖p₁ t - p₂ t‖ ≤
      (‖p₁ T - p₂ T‖ + ∫ s in (0 : ℝ)..T, ‖f₁ s (p₂ s) - f₂ s (p₂ s)‖) *
        Real.exp (T * M_A) := fun t ht ↦ by
  refine (ODE.norm_sub_le_of_eq_sub_intervalIntegral hf₁ hp₁ hp₂ hf₂_int h₁ h₂ t ht).trans
    (mul_le_mul (add_le_add le_rfl (intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hf₁.le).mpr
        (((hf₁.integrableOn_comp hp₂).sub hf₂_int).norm))))
      (by simpa [intervalIntegral.integral_const, smul_eq_mul] using
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [ht.1]) hM))
      (Real.exp_nonneg _) (add_nonneg (norm_nonneg _)
        (intervalIntegral.integral_nonneg hf₁.le fun _ _ ↦ norm_nonneg _)))

/-- Forward Grönwall a priori bound `‖x t‖ ≤ (‖x 0‖ + T * K) * exp (T * M_A)`. -/
theorem norm_le_of_forward_gronwall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {x : ℝ → E} {T M_A K : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M_A)
    (hf : ODE.IsCaratheodoryLipschitzOn f 0 T (fun _ ↦ M_A)) (hx : ContinuousOn x (Icc 0 T))
    (hsol : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, f s (x s))
    (hf0 : ∀ s ∈ Icc 0 T, ‖f s 0‖ ≤ K) :
    ∀ t ∈ Icc 0 T, ‖x t‖ ≤ (‖x 0‖ + T * K) * Real.exp (T * M_A) := fun t ht ↦ by
  have hgr := norm_sub_le_forward_full (f₂ := fun _ _ ↦ (0 : E)) (x₂ := fun _ ↦ 0) hM hf hx
    continuousOn_const integrableOn_zero hsol (fun _ _ ↦ by simp) t ht
  simp only [sub_zero] at hgr
  refine hgr.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (Real.exp_nonneg _))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm T K] using
    intervalIntegral.integral_mono_on hT
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hf.integrableOn_zero.norm)
      intervalIntegrable_const fun s hs ↦ hf0 s hs

/-- Backward Grönwall a priori bound `‖p t‖ ≤ T * K * exp (T * M_A)` when `p T = 0`. -/
theorem norm_le_of_backward_gronwall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {p : ℝ → E} {T M_A K : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M_A)
    (hf : ODE.IsCaratheodoryLipschitzOn f 0 T (fun _ ↦ M_A)) (hp : ContinuousOn p (Icc 0 T))
    (hsol : ∀ t ∈ Icc 0 T, p t = 0 - ∫ s in t..T, f s (p s))
    (hf0 : ∀ s ∈ Icc 0 T, ‖f s 0‖ ≤ K) :
    ∀ t ∈ Icc 0 T, ‖p t‖ ≤ T * K * Real.exp (T * M_A) := fun t ht ↦ by
  have hpT : p T = 0 := by
    simpa only [intervalIntegral.integral_same, sub_zero] using hsol T (right_mem_Icc.mpr hT)
  have hgr := norm_sub_le_backward_full (f₂ := fun _ _ ↦ (0 : E)) (p₂ := fun _ ↦ 0) hM hf hp
    continuousOn_const integrableOn_zero (fun r hr ↦ by rw [hpT]; exact hsol r hr)
    (fun _ _ ↦ by simp) t ht
  simp only [hpT, sub_zero, norm_zero, zero_add] at hgr
  refine hgr.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm T K] using
    intervalIntegral.integral_mono_on hT
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hf.integrableOn_zero.norm)
      intervalIntegrable_const fun s hs ↦ hf0 s hs

/-- Differentiation within `[a, b]` of a forward interval integral with continuous integrand. -/
theorem hasDerivWithinAt_intervalIntegral_right_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (x₀ : E) :
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun r ↦ x₀ + ∫ s in a..r, g s) (g t) (Icc a b) t := by
  intro t ht
  have hg_at : IntervalIntegrable g volume a t :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hg.integrableOn_Icc).mono_set
      (uIcc_subset_uIcc_left (uIcc_of_le hab.le ▸ ht))
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · have hmem : Ioo a b ∈ 𝓝[Ioi a] a := by
      rw [← Ioi_inter_Iio]; exact inter_mem_nhdsWithin (Ioi a) (Iio_mem_nhds hab)
    exact ((intervalIntegral.integral_hasDerivWithinAt_right hg_at
      ⟨Ioo a b, hmem, (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      ((hg a ht).mono_of_mem_nhdsWithin (mem_of_superset hmem Ioo_subset_Icc_self))).const_add
        x₀).mono Icc_subset_Ici_self
  · rcases eq_or_lt_of_le ht.2 with htb_eq | htb
    · have hmem : Ioc a b ∈ 𝓝[Iic b] b := by
        rw [← Ioi_inter_Iic, inter_comm]; exact inter_mem_nhdsWithin (Iic b) (Ioi_mem_nhds hab)
      rw [htb_eq] at hg_at ⊢
      exact ((intervalIntegral.integral_hasDerivWithinAt_right hg_at
        ⟨Ioc a b, hmem, (hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc⟩
        ((hg b (htb_eq ▸ ht)).mono_of_mem_nhdsWithin
          (mem_of_superset hmem Ioc_subset_Icc_self))).const_add x₀).mono Icc_subset_Iic_self
    · have hnhds := Icc_mem_nhds hat htb
      exact ((intervalIntegral.integral_hasDerivAt_right hg_at
        ⟨Icc a b, hnhds, hg.aestronglyMeasurable measurableSet_Icc⟩
        ((hg t ht).continuousAt hnhds)).const_add x₀).hasDerivWithinAt

/-- Differentiation within `[a, b]` of a backward interval integral with continuous integrand. -/
theorem hasDerivWithinAt_intervalIntegral_left_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (p_b : E) :
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun r ↦ p_b - ∫ s in r..b, g s) (g t) (Icc a b) t := by
  intro t ht
  have hg_int : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hg.integrableOn_Icc
  have hsplit : ∀ r ∈ Icc a b, p_b - ∫ s in r..b, g s =
      (p_b - ∫ s in a..b, g s) + ∫ s in a..r, g s := fun r hr ↦ by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hab.le ▸ hr)))
      (hg_int.mono_set (uIcc_subset_uIcc_right (uIcc_of_le hab.le ▸ hr)))]; abel
  exact (hasDerivWithinAt_intervalIntegral_right_Icc hab hg (p_b - ∫ s in a..b, g s) t ht).congr
    hsplit (hsplit t ht)

end Helpers

/-! ### 2. Carathéodory-Lipschitz Well-Posedness for Problem $(\mathbf{PS})$ -/

section WellPosedness

variable {n m d d' : ℕ} (S : SSMProblem n m d d') {M_out M_A M_B : ℝ}

/-- The forward SSM state vector field `(t, x) ↦ A(t, ω; u(t)) x + B(t, ω; u(t))` is
$L^1$-Carathéodory-Lipschitz on `[0, T]` with constant weight `M_A`. -/
theorem ssmForwardField_caratheodory (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t x ↦ matVec (S.A t ω (u t)) x + S.B t ω (u t)) 0 S.T (fun _ ↦ M_A) := by
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T, SSMProblem.toEnsembleProblem_U] at hu
  simpa only [matVecLI_apply] using isCaratheodoryLipschitzOn_linear_bound S.hT.le h.hM_A_pos.le
    (matVecLI.continuous.comp_aestronglyMeasurable
      (aesm_domRestrict (continuousOn_slice_Icc_U h.continuous_A hω) hu.1 hu.2))
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [matVecLI.norm_map]; exact h.bound_A t ht ω hω (u t) (hu.2 t ht))
    (integrableOn_domRestrict_of_bound (continuousOn_slice_Icc_U h.continuous_B hω) hu.1 hu.2
      fun t ht ↦ h.bound_B t ht ω hω (u t) (hu.2 t ht))

/-- The unique Carathéodory solution `x(·, ω)` of the forward SSM state equation on `[0, T]` for
any admissible control `u` and input trajectory `ω ∈ S.ΩTilde` (extended by `0` off `S.ΩTilde`).
-/
noncomputable def ssmForwardSol (h : SSMRepairedAssumption S M_out M_A M_B)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : IsAdmissibleControl S.toEnsembleProblem u)
    (ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  @dite _ (ω ∈ S.ΩTilde) (Classical.propDecidable _)
    (fun hω ↦ (ssmForwardField_caratheodory S h hu hω).forwardSol (S.x₀ ω) t) (fun _ ↦ 0)

theorem ssmForwardSol_eq_forwardSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    ssmForwardSol S h u hu ω = (ssmForwardField_caratheodory S h hu hω).forwardSol (S.x₀ ω) := by
  funext t
  change @dite _ (ω ∈ S.ΩTilde) (Classical.propDecidable _)
    (fun hω' ↦ (ssmForwardField_caratheodory S h hu hω').forwardSol (S.x₀ ω) t) (fun _ ↦ 0) =
    (ssmForwardField_caratheodory S h hu hω).forwardSol (S.x₀ ω) t
  simp only [hω, ↓reduceDIte]

@[simp]
theorem ssmForwardSol_initial (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    ssmForwardSol S h u hu ω 0 = S.x₀ ω := by
  rw [ssmForwardSol_eq_forwardSol S h hu hω, ODE.IsCaratheodoryLipschitzOn.forwardSol_initial]

theorem continuousOn_ssmForwardSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    ContinuousOn (ssmForwardSol S h u hu ω) (Icc 0 S.T) :=
  (ssmForwardSol_eq_forwardSol S h hu hω).symm ▸
    (ssmForwardField_caratheodory S h hu hω).continuousOn_forwardSol (S.x₀ ω)

theorem absolutelyContinuousOnInterval_ssmForwardSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    AbsolutelyContinuousOnInterval (ssmForwardSol S h u hu ω) 0 S.T :=
  (ssmForwardSol_eq_forwardSol S h hu hω).symm ▸
    (ssmForwardField_caratheodory S h hu hω).absolutelyContinuousOnInterval_forwardSol (S.x₀ ω)

theorem ssmForwardSol_eq_add_intervalIntegral (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    ∀ t ∈ Icc 0 S.T, ssmForwardSol S h u hu ω t =
      S.x₀ ω + ∫ s in (0 : ℝ)..t,
        (matVec (S.A s ω (u s)) (ssmForwardSol S h u hu ω s) + S.B s ω (u s)) := by
  rw [ssmForwardSol_eq_forwardSol S h hu hω]
  exact (ssmForwardField_caratheodory S h hu hω).forwardSol_eq_add_intervalIntegral (S.x₀ ω)

/-- `ssmForwardSol` satisfies `IsSSMStateTrajectory S u ω` for every `ω ∈ S.ΩTilde`. -/
theorem isSSMStateTrajectory_ssmForwardSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    IsSSMStateTrajectory S u ω (ssmForwardSol S h u hu ω) := by
  rw [isSSMStateTrajectory_iff, ssmForwardSol_eq_forwardSol S h hu hω]
  have hf := ssmForwardField_caratheodory S h hu hω
  exact ⟨hf.absolutelyContinuousOnInterval_forwardSol _, hf.forwardSol_initial _,
    hf.ae_hasDerivAt_forwardSol _⟩

/-- Uniqueness of solutions to the forward SSM state equation on `[0, T]`. -/
theorem eqOn_ssmForwardSol_of_isSSMStateTrajectory (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde)
    {y} (hy : IsSSMStateTrajectory S u ω y) :
    EqOn y (ssmForwardSol S h u hu ω) (Icc 0 S.T) := by
  rw [isSSMStateTrajectory_iff] at hy
  have hy_cont : ContinuousOn y (Icc 0 S.T) := uIcc_of_le S.hT.le ▸ hy.1.continuousOn
  have hf := ssmForwardField_caratheodory S h hu hω
  rw [ssmForwardSol_eq_forwardSol S h hu hω]
  refine hf.eqOn_forwardSol_of_eq_add_intervalIntegral hy_cont fun t ht ↦ ?_
  rw [← hy.2.1]
  exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    S.hT.le (hf.integrableOn_comp hy_cont)).mp ⟨hy.1, hy.2.2⟩ t ht

/-- When `u` is continuous on `[0, T]`, `ssmForwardSol` is differentiable everywhere on `[0, T]`
within `[0, T]`. -/
theorem hasDerivWithinAt_ssmForwardSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu_cont : ContinuousOn u (Icc 0 S.T))
    (hu_U : ∀ t ∈ Icc 0 S.T, u t ∈ S.U) {ω} (hω : ω ∈ S.ΩTilde) :
    ∀ t ∈ Icc 0 S.T, HasDerivWithinAt (ssmForwardSol S h u
      (isAdmissibleControl_of_continuousOn hu_cont hu_U) ω)
      (matVec (S.A t ω (u t)) (ssmForwardSol S h u
        (isAdmissibleControl_of_continuousOn hu_cont hu_U) ω t) + S.B t ω (u t))
      (Icc 0 S.T) t := by
  let hu := isAdmissibleControl_of_continuousOn hu_cont hu_U
  have hrhs : ContinuousOn
      (fun t ↦ matVec (S.A t ω (u t)) (ssmForwardSol S h u hu ω t) + S.B t ω (u t)) (Icc 0 S.T) :=
    (continuous_matVec.comp_continuousOn (((continuousOn_slice_Icc_U h.continuous_A hω).comp
      (continuousOn_id.prodMk hu_cont) fun t ht ↦ ⟨ht, hu_U t ht⟩).prodMk
      (continuousOn_ssmForwardSol S h hu hω))).add
      ((continuousOn_slice_Icc_U h.continuous_B hω).comp
        (continuousOn_id.prodMk hu_cont) fun t ht ↦ ⟨ht, hu_U t ht⟩)
  exact fun t ht ↦ (hasDerivWithinAt_intervalIntegral_right_Icc S.hT hrhs (S.x₀ ω) t ht).congr
    (ssmForwardSol_eq_add_intervalIntegral S h hu hω)
    (ssmForwardSol_eq_add_intervalIntegral S h hu hω t ht)

/-- The backward SSM adjoint vector field is $L^1$-Carathéodory-Lipschitz on `[0, T]` with
constant weight `M_A` for any continuous state curve `x_ω`. -/
theorem ssmAdjointField_caratheodory (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde)
    {x_ω : ℝ → EuclideanSpace ℝ (Fin n)} (hx : ContinuousOn x_ω (Icc 0 S.T)) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t p ↦ -matVec (S.A t ω (u t))ᵀ p +
        (2 * S.α) • matVec S.Cᵀ (matVec S.C (x_ω t) - ssmTargetAt S ω t))
      0 S.T (fun _ ↦ M_A) := by
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu
  have hg : ContinuousOn
      (fun t ↦ (2 * S.α) • matVec S.Cᵀ (matVec S.C (x_ω t) - ssmTargetAt S ω t)) (Icc 0 S.T) :=
    (continuousOn_const (c := (2 * S.α : ℝ))).smul (continuous_matVec.comp_continuousOn
      ((continuousOn_const (c := S.Cᵀ)).prodMk ((continuous_matVec.comp_continuousOn
        ((continuousOn_const (c := S.C)).prodMk hx)).sub (((S.FTarget ω).continuous.comp
          (continuous_projIcc (h := S.hT.le))).continuousOn.congr
            fun t _ ↦ ssmTargetAt_def S ω t))))
  simpa only [Function.comp_apply, Pi.neg_apply, transposeCLM_apply, neg_apply, matVecLI_apply]
    using isCaratheodoryLipschitzOn_linear_bound S.hT.le h.hM_A_pos.le
    ((matVecLI.continuous.comp transposeCLM.continuous).neg.comp_aestronglyMeasurable
      (aesm_domRestrict (continuousOn_slice_Icc_U h.continuous_A hω) hu.1 hu.2))
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        simp only [Function.comp_apply, Pi.neg_apply, transposeCLM_apply, norm_neg,
          matVecLI.norm_map, norm_transpose_eq]
        exact h.bound_A t ht ω hω (u t) (hu.2 t ht))
    hg.integrableOn_Icc

/-- The unique Carathéodory solution `p(·, ω)` of the backward SSM adjoint equation on `[0, T]`
for an admissible control `u` and `ω ∈ S.ΩTilde` (extended by `0` off `S.ΩTilde`). -/
noncomputable def ssmAdjointSol (h : SSMRepairedAssumption S M_out M_A M_B)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : IsAdmissibleControl S.toEnsembleProblem u)
    (ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  @dite _ (ω ∈ S.ΩTilde) (Classical.propDecidable _)
    (fun hω ↦ (ssmAdjointField_caratheodory S h hu hω
      (continuousOn_ssmForwardSol S h hu hω)).backwardSol 0 t) (fun _ ↦ 0)

theorem ssmAdjointSol_eq_backwardSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    ssmAdjointSol S h u hu ω = (ssmAdjointField_caratheodory S h hu hω
      (continuousOn_ssmForwardSol S h hu hω)).backwardSol 0 := by
  funext t
  change @dite _ (ω ∈ S.ΩTilde) (Classical.propDecidable _)
    (fun hω' ↦ (ssmAdjointField_caratheodory S h hu hω'
      (continuousOn_ssmForwardSol S h hu hω')).backwardSol 0 t) (fun _ ↦ 0) =
    (ssmAdjointField_caratheodory S h hu hω
      (continuousOn_ssmForwardSol S h hu hω)).backwardSol 0 t
  simp only [hω, ↓reduceDIte]

@[simp]
theorem ssmAdjointSol_terminal (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    ssmAdjointSol S h u hu ω S.T = 0 := by
  rw [ssmAdjointSol_eq_backwardSol S h hu hω, ODE.IsCaratheodoryLipschitzOn.backwardSol_terminal]

theorem continuousOn_ssmAdjointSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    ContinuousOn (ssmAdjointSol S h u hu ω) (Icc 0 S.T) :=
  (ssmAdjointSol_eq_backwardSol S h hu hω).symm ▸ (ssmAdjointField_caratheodory S h hu hω
    (continuousOn_ssmForwardSol S h hu hω)).continuousOn_backwardSol 0

theorem absolutelyContinuousOnInterval_ssmAdjointSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    AbsolutelyContinuousOnInterval (ssmAdjointSol S h u hu ω) 0 S.T :=
  (ssmAdjointSol_eq_backwardSol S h hu hω).symm ▸ (ssmAdjointField_caratheodory S h hu hω
    (continuousOn_ssmForwardSol S h hu hω)).absolutelyContinuousOnInterval_backwardSol 0

theorem ssmAdjointSol_eq_sub_intervalIntegral (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    ∀ t ∈ Icc 0 S.T, ssmAdjointSol S h u hu ω t =
      -∫ s in t..S.T, (-matVec (S.A s ω (u s))ᵀ (ssmAdjointSol S h u hu ω s) +
        (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu ω s) -
          ssmTargetAt S ω s)) := fun t ht ↦ by
  rw [ssmAdjointSol_eq_backwardSol S h hu hω]
  simpa only [zero_sub] using (ssmAdjointField_caratheodory S h hu hω
    (continuousOn_ssmForwardSol S h hu hω)).backwardSol_eq_sub_intervalIntegral 0 t ht

/-- `ssmAdjointSol` satisfies `IsSSMAdjointTrajectory` for `ssmForwardSol`. -/
theorem isSSMAdjointTrajectory_ssmAdjointSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    IsSSMAdjointTrajectory S u ω (ssmForwardSol S h u hu ω) (ssmAdjointSol S h u hu ω) := by
  rw [isSSMAdjointTrajectory_iff, ssmAdjointSol_eq_backwardSol S h hu hω]
  have hf := ssmAdjointField_caratheodory S h hu hω (continuousOn_ssmForwardSol S h hu hω)
  exact ⟨hf.absolutelyContinuousOnInterval_backwardSol 0, hf.backwardSol_terminal 0,
    hf.ae_hasDerivAt_backwardSol 0⟩

/-- Uniqueness of solutions to the backward SSM adjoint equation on `[0, T]`. -/
theorem eqOn_ssmAdjointSol_of_isSSMAdjointTrajectory (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde)
    {y} (hy : IsSSMAdjointTrajectory S u ω (ssmForwardSol S h u hu ω) y) :
    EqOn y (ssmAdjointSol S h u hu ω) (Icc 0 S.T) := by
  rw [isSSMAdjointTrajectory_iff] at hy
  have hy_cont : ContinuousOn y (Icc 0 S.T) := uIcc_of_le S.hT.le ▸ hy.1.continuousOn
  have hf := ssmAdjointField_caratheodory S h hu hω (continuousOn_ssmForwardSol S h hu hω)
  rw [ssmAdjointSol_eq_backwardSol S h hu hω]
  refine hf.eqOn_backwardSol_of_eq_sub_intervalIntegral hy_cont fun t ht ↦ ?_
  rw [← hy.2.1]
  exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
    S.hT.le (hf.integrableOn_comp hy_cont)).mp ⟨hy.1, hy.2.2⟩ t ht

/-- When `u` is continuous on `[0, T]`, `ssmAdjointSol` is differentiable everywhere on `[0, T]`
within `[0, T]`. -/
theorem hasDerivWithinAt_ssmAdjointSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu_cont : ContinuousOn u (Icc 0 S.T))
    (hu_U : ∀ t ∈ Icc 0 S.T, u t ∈ S.U) {ω} (hω : ω ∈ S.ΩTilde) :
    ∀ t ∈ Icc 0 S.T, HasDerivWithinAt (ssmAdjointSol S h u
      (isAdmissibleControl_of_continuousOn hu_cont hu_U) ω)
      (-matVec (S.A t ω (u t))ᵀ (ssmAdjointSol S h u
        (isAdmissibleControl_of_continuousOn hu_cont hu_U) ω t) +
        (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u
          (isAdmissibleControl_of_continuousOn hu_cont hu_U) ω t) - ssmTargetAt S ω t))
      (Icc 0 S.T) t := by
  let hu := isAdmissibleControl_of_continuousOn hu_cont hu_U
  have hrhs : ContinuousOn
      (fun t ↦ -matVec (S.A t ω (u t))ᵀ (ssmAdjointSol S h u hu ω t) +
        (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu ω t) -
          ssmTargetAt S ω t)) (Icc 0 S.T) :=
    (continuous_matVec.comp_continuousOn ((transposeCLM.continuous.comp_continuousOn
      ((continuousOn_slice_Icc_U h.continuous_A hω).comp (continuousOn_id.prodMk hu_cont)
        fun t ht ↦ ⟨ht, hu_U t ht⟩)).prodMk (continuousOn_ssmAdjointSol S h hu hω))).neg.add
      ((continuousOn_const (c := (2 * S.α : ℝ))).smul (continuous_matVec.comp_continuousOn
        ((continuousOn_const (c := S.Cᵀ)).prodMk ((continuous_matVec.comp_continuousOn
          ((continuousOn_const (c := S.C)).prodMk (continuousOn_ssmForwardSol S h hu hω))).sub
          (((S.FTarget ω).continuous.comp (continuous_projIcc (h := S.hT.le))).continuousOn.congr
            fun t _ ↦ ssmTargetAt_def S ω t)))))
  exact fun t ht ↦ (hasDerivWithinAt_intervalIntegral_left_Icc S.hT hrhs 0 t ht).congr
    (fun r hr ↦ by rw [zero_sub]; exact ssmAdjointSol_eq_sub_intervalIntegral S h hu hω r hr)
    (by rw [zero_sub]; exact ssmAdjointSol_eq_sub_intervalIntegral S h hu hω t ht)

/-- The ensemble state family `x(t, ω)` restricted to `↥S.ΩSet`. -/
noncomputable def ssmStateEnsemble (h : SSMRepairedAssumption S M_out M_A M_B)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : IsAdmissibleControl S.toEnsembleProblem u) :
    ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n) :=
  fun t ω ↦ ssmForwardSol S h u hu ω.val t

/-- The ensemble adjoint family `p(t, ω)` restricted to `↥S.ΩSet`. -/
noncomputable def ssmAdjointEnsemble (h : SSMRepairedAssumption S M_out M_A M_B)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : IsAdmissibleControl S.toEnsembleProblem u) :
    ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n) :=
  fun t ω ↦ ssmAdjointSol S h u hu ω.val t

/-- `ssmStateEnsemble` solves the ensemble state equation of `S.toEnsembleProblem`. -/
theorem isEnsembleSolution_ssmStateEnsemble (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) :
    IsEnsembleSolution S.toEnsembleProblem u (ssmStateEnsemble S h u hu) := by
  rw [isEnsembleSolution_iff, SSMProblem.toEnsembleProblem_T]
  exact ⟨fun ω ↦ absolutelyContinuousOnInterval_ssmForwardSol S h hu (S.hΩ_sub ω.prop),
    fun ω ↦ by
      rw [SSMProblem.toEnsembleProblem_x₀]; exact ssmForwardSol_initial S h hu (S.hΩ_sub ω.prop),
    fun ω ↦ by
      simpa only [SSMProblem.toEnsembleProblem_b, ssmDrift_apply, ssmStateEnsemble] using
        (isSSMStateTrajectory_iff.mp
          (isSSMStateTrajectory_ssmForwardSol S h hu (S.hΩ_sub ω.prop))).2.2⟩

/-- `ssmAdjointEnsemble` solves the ensemble adjoint equation of `S.toEnsembleProblem`. -/
theorem isEnsembleAdjoint_ssmAdjointEnsemble (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) :
    IsEnsembleAdjoint S.toEnsembleProblem u
      (ssmStateEnsemble S h u hu) (ssmAdjointEnsemble S h u hu) := by
  rw [isEnsembleAdjoint_iff, SSMProblem.toEnsembleProblem_T]
  refine ⟨fun ω ↦ absolutelyContinuousOnInterval_ssmAdjointSol S h hu (S.hΩ_sub ω.prop),
    fun ω ↦ ?_, fun ω ↦ ?_⟩
  · simp only [SSMProblem.toEnsembleProblem_g, ssmAdjointEnsemble,
      ssmAdjointSol_terminal S h hu (S.hΩ_sub ω.prop)]
    have hg : HasGradientAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) 0
        (ssmStateEnsemble S h u hu S.T ω) := by
      simpa only [hasGradientAt_iff_hasFDerivAt, map_zero] using
        hasFDerivAt_const (0 : ℝ) (ssmStateEnsemble S h u hu S.T ω)
    rw [hg.gradient, neg_zero]
  · filter_upwards [(isSSMAdjointTrajectory_iff.mp
        (isSSMAdjointTrajectory_ssmAdjointSol S h hu (S.hΩ_sub ω.prop))).2.2] with t ht
    simp only [SSMProblem.toEnsembleProblem_b, SSMProblem.toEnsembleProblem_L, ssmDrift_apply,
      ssmRunningCost_apply, ssmStateEnsemble, ssmAdjointEnsemble]
    set x_t := ssmForwardSol S h u hu ω.val t
    have hfb : HasFDerivAt (fun y ↦ matVec (S.A t ω.val (u t)) y + S.B t ω.val (u t))
        (matVecLI (S.A t ω.val (u t))) x_t := by
      simpa only [← matVecLI_apply] using (matVecLI (S.A t ω.val (u t))).hasFDerivAt.add_const _
    have hL_diff : HasFDerivAt
        (fun y ↦ S.α * ‖matVec S.C y - ssmTargetAt S ω.val t‖ ^ 2 + S.β * ‖u t‖ ^ 2)
        (S.α • (2 • (innerSL ℝ (matVec S.C x_t - ssmTargetAt S ω.val t)).comp
          (matVecLI S.C))) x_t := by
      simpa only [← matVecLI_apply] using
        ((((matVecLI S.C).hasFDerivAt.sub_const _).norm_sq).const_mul S.α).add_const _
    have hL_eq : S.α • (2 • (innerSL ℝ (matVec S.C x_t - ssmTargetAt S ω.val t)).comp
        (matVecLI S.C)) = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          ((2 * S.α) • matVec S.Cᵀ (matVec S.C x_t - ssmTargetAt S ω.val t)) := by
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, innerSL_apply_apply,
        InnerProductSpace.toDual_apply_apply, matVecLI_apply, inner_matVec_right,
        real_inner_smul_left]
      ring
    have hgrad : gradient
        (fun y ↦ S.α * ‖matVec S.C y - ssmTargetAt S ω.val t‖ ^ 2 + S.β * ‖u t‖ ^ 2) x_t =
        (2 * S.α) • matVec S.Cᵀ (matVec S.C x_t - ssmTargetAt S ω.val t) := by
      rw [hL_diff.hasGradientAt.gradient, hL_eq, LinearIsometryEquiv.symm_apply_apply]
    rwa [hfb.fderiv, adjoint_matVecLI, matVecLI_apply, hgrad]

end WellPosedness

/-! ### 3. Uniform A Priori and Time-Lipschitz Bounds (Lemma 4.1 Part (1)) -/

section PartOneBounds

variable {n m d d' : ℕ} (S : SSMProblem n m d d') {M_out M_A M_B : ℝ}

private lemma norm_ssmTargetAt_le (h : SSMRepairedAssumption S M_out M_A M_B)
    {ω} (hω : ω ∈ S.ΩTilde) {s : ℝ} (hs : s ∈ Icc 0 S.T) : ‖ssmTargetAt S ω s‖ ≤ M_out := by
  rw [ssmTargetAt_of_mem S ω hs]
  exact (ContinuousMap.norm_coe_le_norm (S.FTarget ω) ⟨s, hs⟩).trans
    (h.bound_out (S.FTarget ω) (S.hF_maps hω))

private lemma norm_adjoint_source_le (h : SSMRepairedAssumption S M_out M_A M_B)
    {ω} (hω : ω ∈ S.ΩTilde) {x_s : EuclideanSpace ℝ (Fin n)} {M_x : ℝ} (hx : ‖x_s‖ ≤ M_x)
    {s : ℝ} (hs : s ∈ Icc 0 S.T) :
    ‖(2 * S.α) • matVec S.Cᵀ (matVec S.C x_s - ssmTargetAt S ω s)‖ ≤
      2 * S.α * ‖S.C‖ * (‖S.C‖ * M_x + M_out) := by
  rw [norm_smul, Real.norm_of_nonneg (by linarith [S.hα]), mul_assoc (2 * S.α)]
  refine mul_le_mul_of_nonneg_left ((norm_matVec_le _ _).trans ?_) (by linarith [S.hα])
  rw [norm_transpose_eq]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    ((norm_matVec_le _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
    (norm_ssmTargetAt_le S h hω hs))) (norm_nonneg _)

/-- Pointwise a priori bound on `ssmForwardSol` for `ω ∈ S.ΩTilde`. -/
theorem norm_ssmForwardSol_le_tilde (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    ∀ t ∈ Icc 0 S.T, ‖ssmForwardSol S h u hu ω t‖ ≤
      (‖S.x₀ ω‖ + S.T * M_B) * Real.exp (S.T * M_A) := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  simpa only [ssmForwardSol_initial S h hu hω] using norm_le_of_forward_gronwall S.hT.le
    h.hM_A_pos.le (ssmForwardField_caratheodory S h hu hω) (continuousOn_ssmForwardSol S h hu hω)
    (fun r hr ↦ by
      rw [ssmForwardSol_initial S h hu hω]
      exact ssmForwardSol_eq_add_intervalIntegral S h hu hω r hr)
    (fun s hs ↦ by
      rw [matVec_zero_right, zero_add]
      exact h.bound_B s hs ω hω (u s) (hu'.2 s hs))

/-- Uniform state bound `‖x(t, ω)‖ ≤ (‖x₀‖ + T M_B) e^{T M_A}` for `(t, ω) ∈ [0, T] × Ω`. -/
theorem norm_ssmForwardSol_le_omega (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩSet) :
    ∀ t ∈ Icc 0 S.T, ‖ssmForwardSol S h u hu ω t‖ ≤
      (supNormX0 S + S.T * M_B) * Real.exp (S.T * M_A) := fun t ht ↦
  (norm_ssmForwardSol_le_tilde S h hu (S.hΩ_sub hω) t ht).trans
    (by gcongr; exact h.norm_x0_le ⟨ω, hω⟩)

/-- Uniform state bound `‖x(t, ω)‖ ≤ constMX S M_A M_B` on `[0, T] × Ω`. -/
theorem norm_ssmForwardSol_le_constMX (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩSet) :
    ∀ t ∈ Icc 0 S.T, ‖ssmForwardSol S h u hu ω t‖ ≤ constMX S M_A M_B := by
  rw [constMX_def]; exact norm_ssmForwardSol_le_omega S h hu hω

/-- Pointwise a priori bound on `ssmAdjointSol` for `ω ∈ S.ΩTilde`. -/
theorem norm_ssmAdjointSol_le_tilde (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) {M_x : ℝ}
    (_hMx : 0 ≤ M_x) (hx : ∀ t ∈ Icc 0 S.T, ‖ssmForwardSol S h u hu ω t‖ ≤ M_x) :
    ∀ t ∈ Icc 0 S.T, ‖ssmAdjointSol S h u hu ω t‖ ≤
      2 * S.α * S.T * ‖S.C‖ * (‖S.C‖ * M_x + M_out) * Real.exp (S.T * M_A) := by
  have hb := norm_le_of_backward_gronwall S.hT.le h.hM_A_pos.le
    (ssmAdjointField_caratheodory S h hu hω (continuousOn_ssmForwardSol S h hu hω))
    (continuousOn_ssmAdjointSol S h hu hω)
    (fun r hr ↦ by rw [zero_sub]; exact ssmAdjointSol_eq_sub_intervalIntegral S h hu hω r hr)
    (fun s hs ↦ by
      simp only [matVec_zero_right, neg_zero, zero_add]
      exact norm_adjoint_source_le S h hω (hx s hs) hs)
  intro t ht; simpa only [mul_assoc, mul_left_comm S.T] using hb t ht

/-- Uniform adjoint bound `‖p(t, ω)‖ ≤ 2 α T |C| (|C| M_X + M_{Ω'}) e^{T M_A}` on `[0, T] × Ω`. -/
theorem norm_ssmAdjointSol_le_omega (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩSet) :
    ∀ t ∈ Icc 0 S.T, ‖ssmAdjointSol S h u hu ω t‖ ≤
      2 * S.α * S.T * ‖S.C‖ *
        (‖S.C‖ * ((supNormX0 S + S.T * M_B) * Real.exp (S.T * M_A)) + M_out) *
        Real.exp (S.T * M_A) :=
  norm_ssmAdjointSol_le_tilde S h hu (S.hΩ_sub hω)
    (mul_nonneg (add_nonneg h.supNormX0_nonneg (mul_nonneg S.hT.le h.hM_B_pos.le))
      (Real.exp_nonneg _)) (norm_ssmForwardSol_le_omega S h hu hω)

/-- Uniform adjoint bound `‖p(t, ω)‖ ≤ constMP S M_out M_A M_B` on `[0, T] × Ω`. -/
theorem norm_ssmAdjointSol_le_constMP (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩSet) :
    ∀ t ∈ Icc 0 S.T, ‖ssmAdjointSol S h u hu ω t‖ ≤ constMP S M_out M_A M_B := by
  rw [constMP_def, constMX_def]; exact norm_ssmAdjointSol_le_omega S h hu hω

/-- Uniform time-Lipschitz bound for `ssmForwardSol` from any uniform spatial bound `M_x`. -/
theorem norm_ssmForwardSol_sub_le_of_bound (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) {M_x : ℝ}
    (hx : ∀ τ ∈ Icc 0 S.T, ‖ssmForwardSol S h u hu ω τ‖ ≤ M_x)
    {t s : ℝ} (ht : t ∈ Icc 0 S.T) (hs : s ∈ Icc 0 S.T) :
    ‖ssmForwardSol S h u hu ω t - ssmForwardSol S h u hu ω s‖ ≤ (M_A * M_x + M_B) * |t - s| := by
  wlog hst : s ≤ t generalizing t s
  · rw [norm_sub_rev, abs_sub_comm]; exact this hs ht (le_of_not_ge hst)
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
    ((ssmForwardField_caratheodory S h hu hω).integrableOn_comp
      (continuousOn_ssmForwardSol S h hu hω))
  have hsub : ssmForwardSol S h u hu ω t - ssmForwardSol S h u hu ω s =
      ∫ τ in s..t, (matVec (S.A τ ω (u τ)) (ssmForwardSol S h u hu ω τ) + S.B τ ω (u τ)) := by
    rw [ssmForwardSol_eq_add_intervalIntegral S h hu hω t ht,
      ssmForwardSol_eq_add_intervalIntegral S h hu hω s hs, add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left
      (hint.mono_set (uIcc_subset_uIcc_left (uIcc_of_le S.hT.le ▸ ht)))
      (hint.mono_set (uIcc_subset_uIcc_left (uIcc_of_le S.hT.le ▸ hs)))
  rw [hsub, abs_of_nonneg (sub_nonneg.mpr hst)]
  calc ‖∫ τ in s..t, (matVec (S.A τ ω (u τ)) (ssmForwardSol S h u hu ω τ) + S.B τ ω (u τ))‖
    _ ≤ ∫ _ in s..t, (M_A * M_x + M_B) := intervalIntegral.norm_integral_le_of_norm_le hst
        (Eventually.of_forall fun τ hτ ↦ by
          have hτ_I := (⟨hs.1.trans hτ.1.le, hτ.2.trans ht.2⟩ : τ ∈ Icc 0 S.T)
          exact (norm_add_le _ _).trans (add_le_add ((norm_matVec_le _ _).trans (mul_le_mul
            (h.bound_A τ hτ_I ω hω (u τ) (hu'.2 τ hτ_I)) (hx τ hτ_I) (norm_nonneg _)
            h.hM_A_pos.le)) (h.bound_B τ hτ_I ω hω (u τ) (hu'.2 τ hτ_I))))
        intervalIntegrable_const
    _ = (M_A * M_x + M_B) * (t - s) := by simp [smul_eq_mul]; ring

/-- Uniform time-Lipschitz bound for `ssmForwardSol` on `[0, T] × Ω` with constant
`L_X = M_A * constMX S M_A M_B + M_B`. -/
theorem norm_ssmForwardSol_sub_le (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩSet)
    {t s : ℝ} (ht : t ∈ Icc 0 S.T) (hs : s ∈ Icc 0 S.T) :
    ‖ssmForwardSol S h u hu ω t - ssmForwardSol S h u hu ω s‖ ≤
      (M_A * constMX S M_A M_B + M_B) * |t - s| :=
  norm_ssmForwardSol_sub_le_of_bound S h hu (S.hΩ_sub hω)
    (norm_ssmForwardSol_le_constMX S h hu hω) ht hs

/-- Uniform time-Lipschitz bound for `ssmAdjointSol` from uniform bounds `(M_x, M_p)`. -/
theorem norm_ssmAdjointSol_sub_le_of_bound (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde)
    {M_x M_p : ℝ} (hx : ∀ τ ∈ Icc 0 S.T, ‖ssmForwardSol S h u hu ω τ‖ ≤ M_x)
    (hp : ∀ τ ∈ Icc 0 S.T, ‖ssmAdjointSol S h u hu ω τ‖ ≤ M_p)
    {t s : ℝ} (ht : t ∈ Icc 0 S.T) (hs : s ∈ Icc 0 S.T) :
    ‖ssmAdjointSol S h u hu ω t - ssmAdjointSol S h u hu ω s‖ ≤
      (M_A * M_p + 2 * S.α * ‖S.C‖ * (‖S.C‖ * M_x + M_out)) * |t - s| := by
  wlog hst : t ≤ s generalizing t s
  · rw [norm_sub_rev, abs_sub_comm]; exact this hs ht (le_of_not_ge hst)
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
    ((ssmAdjointField_caratheodory S h hu hω
      (continuousOn_ssmForwardSol S h hu hω)).integrableOn_comp
      (continuousOn_ssmAdjointSol S h hu hω))
  have hsub : ssmAdjointSol S h u hu ω t - ssmAdjointSol S h u hu ω s =
      -∫ τ in t..s, (-matVec (S.A τ ω (u τ))ᵀ (ssmAdjointSol S h u hu ω τ) +
        (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu ω τ) - ssmTargetAt S ω τ)) := by
    rw [ssmAdjointSol_eq_sub_intervalIntegral S h hu hω t ht,
      ssmAdjointSol_eq_sub_intervalIntegral S h hu hω s hs]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (by rw [uIcc_of_le hst, uIcc_of_le S.hT.le]; exact Icc_subset_Icc ht.1 hs.2))
      (hint.mono_set (by rw [uIcc_of_le hs.2, uIcc_of_le S.hT.le]; exact Icc_subset_Icc_left hs.1))]
    abel
  rw [hsub, norm_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  calc ‖∫ τ in t..s, (-matVec (S.A τ ω (u τ))ᵀ (ssmAdjointSol S h u hu ω τ) +
        (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu ω τ) - ssmTargetAt S ω τ))‖
    _ ≤ ∫ _ in t..s, (M_A * M_p + 2 * S.α * ‖S.C‖ * (‖S.C‖ * M_x + M_out)) :=
        intervalIntegral.norm_integral_le_of_norm_le hst
          (Eventually.of_forall fun τ hτ ↦ by
            have hτ_I := (⟨ht.1.trans hτ.1.le, hτ.2.trans hs.2⟩ : τ ∈ Icc 0 S.T)
            have h1 : ‖-matVec (S.A τ ω (u τ))ᵀ (ssmAdjointSol S h u hu ω τ)‖ ≤ M_A * M_p := by
              rw [norm_neg]; refine (norm_matVec_le _ _).trans ?_; rw [norm_transpose_eq]
              exact mul_le_mul (h.bound_A τ hτ_I ω hω (u τ) (hu'.2 τ hτ_I)) (hp τ hτ_I)
                (norm_nonneg _) h.hM_A_pos.le
            exact (norm_add_le _ _).trans
              (add_le_add h1 (norm_adjoint_source_le S h hω (hx τ hτ_I) hτ_I)))
          intervalIntegrable_const
    _ = (M_A * M_p + 2 * S.α * ‖S.C‖ * (‖S.C‖ * M_x + M_out)) * (s - t) := by
        simp [smul_eq_mul]; ring

/-- Uniform time-Lipschitz bound for `ssmAdjointSol` on `[0, T] × Ω` with constant
`L_P = M_A * constMP + 2 * α * ‖C‖ * (‖C‖ * constMX + M_out)`. -/
theorem norm_ssmAdjointSol_sub_le (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩSet)
    {t s : ℝ} (ht : t ∈ Icc 0 S.T) (hs : s ∈ Icc 0 S.T) :
    ‖ssmAdjointSol S h u hu ω t - ssmAdjointSol S h u hu ω s‖ ≤
      (M_A * constMP S M_out M_A M_B +
        2 * S.α * ‖S.C‖ * (‖S.C‖ * constMX S M_A M_B + M_out)) * |t - s| :=
  norm_ssmAdjointSol_sub_le_of_bound S h hu (S.hΩ_sub hω)
    (norm_ssmForwardSol_le_constMX S h hu hω) (norm_ssmAdjointSol_le_constMP S h hu hω) ht hs

end PartOneBounds

end Papers.arxiv_2603_13587

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Xinchen Du, Sen Na,
   "Inference of Online Newton Methods with Nesterov's Accelerated Sketching", arXiv:2604.23436
   (v2), https://arxiv.org/abs/2604.23436. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23436.ErrorRecursion

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Streaming Sample Realizations, Asymptotic Sandwich Covariances, and Stationary Sketching Noise

This module formalizes the streaming data-realization model (`main.tex:86, 176, 273–307`), the
asymptotic sandwich covariance matrices $\Omega^\star$, $\Gamma^\star$, and $\Sigma^\star$
(`\eqref{equ:Gamma_star}`, `\eqref{equ:lyp}`, `main.tex:445–467`), and the stationary noise
sequence $\tilde{\boldsymbol{\theta}}_k$ (`\eqref{appen:A4:equ3}`, `appendix.tex:1596–1700`) of
Wang–Du–Na (`arXiv:2604.23436v2`), proved under standard Lean axioms.

## Source correspondence

- Sections 1, 2.1, 3.1 (`main.tex`, lines 85–88, 176, 273–307): `IsSampleRealizationModel` and its
  measurability, Lipschitz, joint innovation-law, and moment consequences.
- Section 4.1 (`main.tex`, lines 445–470) and Appendix B.7 (`appendix.tex`, lines 1338–1348):
  `avgSgdCov` ($\Omega^\star$), `sketchedNoiseCov` ($\Gamma^\star$), `newtonAsymptoticCov`
  ($\Sigma^\star$), symmetry, positive semidefiniteness, and centered variance decomposition.
- Appendix B.11 (`appendix.tex`, lines 1595–1598, 1636–1645, 1698–1700):
  `stationaryNewtonNoise` ($\tilde{\boldsymbol{\theta}}_k$), independence of `ℱ k`, martingale
  difference property, second-moment identity $\mathbb{E}[\tilde{\boldsymbol{\theta}}_k
  \tilde{\boldsymbol{\theta}}_k^\top] = \Gamma^\star$, and fourth-moment bound.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2604_23436

section SampleModel

variable {Ω Ξ : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace Ξ] {d s τ : ℕ}

/-- **Streaming sample-realization model (`main.tex:86, 176, 273–307`)**:
couples the population objective $f(x) = \mathbb{E}_{\xi \sim \mu_\xi}[F(x; \xi)]$ and Hessian
$H(x) = \mathbb{E}_{\xi \sim \mu_\xi}[HF(x; \xi)]$ with streaming samples $\xi_t \sim \mu_\xi$
independent of $\mathcal{F}_{t-1}$ (Lean `ℱ t`), sketching tuples $\{S_{t,j}\}_{j=0}^{\tau-1}$
independent of $\mathcal{F}_{t-0.5} = \mathcal{F}_{t-1} \vee \sigma(\xi_t)$, and realizations
$g_t(\omega) = \nabla_x F(x_t(\omega); \xi_t(\omega))$,
$H_t(\omega) = \nabla_x^2 F(x_t(\omega); \xi_t(\omega))$. -/
def IsSampleRealizationModel (P : Measure[m0] Ω) (ℱ : Filtration ℕ m0)
    (μ_ξ : Measure Ξ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ) (γ_H Υ_H Υ_L : ℝ)
    (ξ : ℕ → Ω → Ξ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (H_est : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ) : Prop :=
  IsProbabilityMeasure μ_ξ ∧
    IsStochasticObjective f H F HF γ_H Υ_H Υ_L ∧
    Measurable (Function.uncurry fun y z ↦ gradient (fun u ↦ F u z) y) ∧
    Measurable (Function.uncurry HF) ∧
    (∀ y, Integrable (fun z ↦ gradient (fun u ↦ F u z) y) μ_ξ ∧
      gradient f y = ∫ z, gradient (fun u ↦ F u z) y ∂μ_ξ) ∧
    (∀ y, Integrable (fun z ↦ HF y z) μ_ξ ∧ H y = ∫ z, HF y z ∂μ_ξ) ∧
    ∀ t, Measurable[ℱ (t + 1)] (ξ t) ∧ P.map (ξ t) = μ_ξ ∧
      Indep (MeasurableSpace.comap (ξ t) inferInstance) (ℱ t) P ∧
      Indep (MeasurableSpace.comap (fun ω (j : Fin τ) ↦ S t j ω) inferInstance)
        (ℱ t ⊔ MeasurableSpace.comap (ξ t) inferInstance) P ∧
      (∀ ω, g t ω = gradient (fun u ↦ F u (ξ t ω)) (x t ω)) ∧
      (∀ ω, H_est t ω = HF (x t ω) (ξ t ω))

private lemma norm_le_of_psd_upper {M : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hM : M.PosSemidef) (hhi : M ≤ c • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    ‖M‖ ≤ c := by
  have heq : ‖M‖ = hM.isHermitian.isSymm.maxEigenvalue := hM.maxEigenvalue_eq_l2_opNorm.symm
  rw [heq]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]; exact hc
  · have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    refine hM.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun v ↦ ?_
    simpa [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg]
      using (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg v

omit [MeasurableSpace Ξ] in
/-- **Sample gradient $\Upsilon_H$-Lipschitz continuity** (`appendix.tex:1274`):
under `IsStochasticObjective`, every sample gradient `x ↦ gradient (fun u ↦ F u z) x` is
`Υ_H`-Lipschitz. -/
theorem IsStochasticObjective.gradient_realization_lipschitz
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ} {γ_H Υ_H Υ_L : ℝ}
    (hStoch : IsStochasticObjective f H F HF γ_H Υ_H Υ_L) (z : Ξ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (fun u ↦ F u z) y - gradient (fun u ↦ F u z) x‖ ≤ Υ_H * ‖y - x‖ := by
  have hγ := hStoch.1.1; have hγΥ := hStoch.1.2.1
  rcases hStoch.2 z with ⟨hHz, hbdz⟩
  rw [gradient_sub_eq_integral_hessian hHz x y]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := Υ_H * ‖y - x‖) (f := fun t : ℝ ↦ (HF (x + t • (y - x)) z).toEuclideanLin (y - x))
    fun t _ ↦ ((HF _ z).l2_opNorm_mulVec (y - x)).trans (mul_le_mul_of_nonneg_right
      (norm_le_of_psd_upper (hγ.trans hγΥ).le
        (posDef_of_smul_one_le hγ (hbdz _).1).posSemidef (hbdz _).2) (norm_nonneg _))

variable {P : Measure[m0] Ω} {ℱ : Filtration ℕ m0} {μ_ξ : Measure Ξ}
  {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
  {HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ} {γ_H Υ_H Υ_L : ℝ}
  {ξ : ℕ → Ω → Ξ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}

/-- Pointwise symmetry and Loewner bounds on `H_est` under `IsSampleRealizationModel`. -/
theorem IsSampleRealizationModel.hessianEst_bounds
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (t : ℕ) (ω : Ω) :
    (H_est t ω).IsSymm ∧ γ_H • 1 ≤ H_est t ω ∧ H_est t ω ≤ Υ_H • 1 := by
  rw [(hModel.2.2.2.2.2.2 t).2.2.2.2.2 ω]
  rcases hModel.2.1.2 (ξ t ω) with ⟨hHz, hbd⟩
  exact ⟨(hHz.2 (x t ω)).2, (hbd (x t ω)).1, (hbd (x t ω)).2⟩

/-- Adaptedness `Measurable[ℱ (t + 1)] (H_est t)` from `Measurable[ℱ t] (x t)`. -/
theorem IsSampleRealizationModel.measurable_hessianEst_at
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    {t : ℕ} (hx : Measurable[ℱ t] (x t)) : Measurable[ℱ (t + 1)] (H_est t) := by
  rw [show H_est t = fun ω ↦ Function.uncurry HF (x t ω, ξ t ω) from
    funext (hModel.2.2.2.2.2.2 t).2.2.2.2.2]
  exact hModel.2.2.2.1.comp
    ((hx.mono (ℱ.mono (Nat.le_succ t)) le_rfl).prodMk (hModel.2.2.2.2.2.2 t).1)

/-- Adaptedness `Measurable[ℱ (t + 1)] (g t)` from `Measurable[ℱ t] (x t)`. -/
theorem IsSampleRealizationModel.measurable_gradEst_at
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    {t : ℕ} (hx : Measurable[ℱ t] (x t)) : Measurable[ℱ (t + 1)] (g t) := by
  rw [show g t = fun ω ↦ (Function.uncurry fun y z ↦ gradient (fun u ↦ F u z) y) (x t ω, ξ t ω)
    from funext (hModel.2.2.2.2.2.2 t).2.2.2.2.1]
  exact hModel.2.2.1.comp
    ((hx.mono (ℱ.mono (Nat.le_succ t)) le_rfl).prodMk (hModel.2.2.2.2.2.2 t).1)

private lemma map_prod_eq_of_indep_sub {Ω W V : Type*} {m m0 : MeasurableSpace Ω}
    [MeasurableSpace W] [MeasurableSpace V] (P : Measure[m0] Ω) [IsProbabilityMeasure P]
    (hm : m ≤ m0) {w : Ω → W} (hw : Measurable[m] w) {v : Ω → V} (hv : Measurable[m0] v)
    (hindep : Indep (MeasurableSpace.comap v inferInstance) m P) :
    P.map (fun ω ↦ (w ω, v ω)) = (P.map w).prod (P.map v) :=
  (indepFun_iff_map_prod_eq_prod_map_map (hw.mono hm le_rfl).aemeasurable hv.aemeasurable).mp
    (indep_of_indep_of_le_right hindep (measurable_iff_comap_le.mp hw)).symm

/-- **Joint law and independence of the step-`t` innovation `(ξ t, S t ·)`**:
`(ξ t, S t ·)` has product law `μ_ξ.prod (Measure.pi fun _ : Fin τ ↦ μ_S)` and is independent of
`ℱ t`. -/
theorem IsSampleRealizationModel.law_and_indep_innovation [IsProbabilityMeasure P] {γ_S Υ_S q_S : ℝ}
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S) (t : ℕ) :
    P.map (fun ω ↦ (ξ t ω, fun j : Fin τ ↦ S t j ω)) =
        μ_ξ.prod (Measure.pi fun _ : Fin τ ↦ μ_S) ∧
      Indep (MeasurableSpace.comap (fun ω ↦ (ξ t ω, fun j : Fin τ ↦ S t j ω)) inferInstance)
        (ℱ t) P := by
  have : IsProbabilityMeasure μ_ξ := hModel.1
  have : IsProbabilityMeasure μ_S := hSketch.1
  rcases hModel.2.2.2.2.2.2 t with ⟨hξ_m, hξ_law, hind_ξ, hind_S, _, _⟩
  rcases hSketch.2.2.2.2.2.2 t with ⟨hiind_S, hlaw_S, hS_m, _, _⟩
  let S_tup : Ω → Fin τ → Matrix (Fin d) (Fin s) ℝ := fun ω j ↦ S t j ω
  have hS_m0 : Measurable[m0] S_tup :=
    Measurable.of_eval fun j ↦ (hS_m j).mono (ℱ.le (t + 1)) le_rfl
  have hξ_m0 : Measurable[m0] (ξ t) := hξ_m.mono (ℱ.le (t + 1)) le_rfl
  have hS_pi : P.map S_tup = Measure.pi (fun _ : Fin τ ↦ μ_S) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hS_m0.eval).aemeasurable).mp hiind_S]
    congr 1; funext j; exact hlaw_S j
  have hm_sup : ℱ t ⊔ MeasurableSpace.comap (ξ t) inferInstance ≤ m0 :=
    sup_le (ℱ.le t) (measurable_iff_comap_le.mp hξ_m0)
  have hprod_law : P.map (fun ω ↦ (ξ t ω, S_tup ω)) =
      μ_ξ.prod (Measure.pi fun _ : Fin τ ↦ μ_S) := by
    rw [map_prod_eq_of_indep_sub P hm_sup ((Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl)
      hS_m0 hind_S, hξ_law, hS_pi]
  refine ⟨hprod_law, (Indep_iff _ _ P).mpr fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩
  rcases hs₁ with ⟨A, hA, rfl⟩
  classical
  let u : Ω → Bool := fun ω ↦ decide (ω ∈ s₂)
  have hu_m : Measurable[ℱ t] u := fun U _ ↦ by
    rw [show u ⁻¹' U = (if true ∈ U then s₂ else ∅) ∪ (if false ∈ U then s₂ᶜ else ∅) by
      ext ω; by_cases hω : ω ∈ s₂ <;> simp [u, hω]]
    exact MeasurableSet.union
      (by split_ifs <;> first | exact hs₂ | exact @MeasurableSet.empty Ω (ℱ t))
      (by split_ifs <;> first | exact hs₂.compl | exact @MeasurableSet.empty Ω (ℱ t))
  have hu_m0 : Measurable[m0] u := hu_m.mono (ℱ.le t) le_rfl
  let w : Ω → Bool × Ξ := fun ω ↦ (u ω, ξ t ω)
  have hw_sup : Measurable[ℱ t ⊔ MeasurableSpace.comap (ξ t) inferInstance] w :=
    (hu_m.mono le_sup_left le_rfl).prodMk
      ((Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl)
  have hw_m0 : Measurable[m0] w := hw_sup.mono hm_sup le_rfl
  have : IsProbabilityMeasure (P.map u) :=
    (Measure.isProbabilityMeasure_map_iff hu_m0.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map w) :=
    (Measure.isProbabilityMeasure_map_iff hw_m0.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map S_tup) :=
    (Measure.isProbabilityMeasure_map_iff hS_m0.aemeasurable).mpr inferInstance
  have h1 := map_prod_eq_of_indep_sub P hm_sup hw_sup hS_m0 hind_S
  have h2 := map_prod_eq_of_indep_sub P (ℱ.le t) hu_m hξ_m0 hind_ξ
  let e := MeasurableEquiv.prodAssoc (α := Bool) (β := Ξ) (γ := Fin τ → Matrix (Fin d) (Fin s) ℝ)
  have hmap3 : P.map (fun ω ↦ (u ω, (ξ t ω, S_tup ω))) =
      (P.map u).prod (μ_ξ.prod (Measure.pi fun _ : Fin τ ↦ μ_S)) := by
    change P.map (e ∘ fun ω ↦ (w ω, S_tup ω)) = _
    rw [← Measure.map_map e.measurable (hw_m0.prodMk hS_m0), h1, h2, hξ_law, hS_pi]
    exact Measure.prodAssoc_prod
  have hlhs : P ((fun ω ↦ (ξ t ω, S_tup ω)) ⁻¹' A ∩ s₂) =
      (P.map (fun ω ↦ (u ω, (ξ t ω, S_tup ω)))) ({true} ×ˢ A) := by
    rw [Measure.map_apply (hu_m0.prodMk (hξ_m0.prodMk hS_m0))
      ((MeasurableSet.singleton true).prod hA)]
    congr 1; ext ω; simp [u, and_comm]
  have hu_true : (P.map u) {true} = P s₂ := by
    rw [Measure.map_apply hu_m0 (MeasurableSet.singleton true)]; congr 1; ext ω; simp [u]
  have hA_prob : (μ_ξ.prod (Measure.pi fun _ : Fin τ ↦ μ_S)) A =
      P ((fun ω ↦ (ξ t ω, S_tup ω)) ⁻¹' A) := by
    rw [← hprod_law, Measure.map_apply (hξ_m0.prodMk hS_m0) hA]
  rw [hlhs, hmap3, Measure.prod_prod, hu_true, hA_prob, mul_comm]

private lemma rpow_le_add_const_linear {z a b q : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 1 ≤ q) (hle : z ≤ a + b) :
    z ^ q ≤ 2 ^ (q - 1) * a ^ q + 2 ^ (q - 1) * b ^ q := by
  have hc := (convexOn_rpow hq).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (1 / 2 : ℝ) * a + (1 / 2) * b = (a + b) / 2 by ring,
    Real.div_rpow (by positivity) zero_le_two] at hc
  have hm := mul_le_mul_of_nonneg_left hc (Real.rpow_pos_of_pos zero_lt_two q).le
  rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos zero_lt_two q).ne'] at hm
  refine ((Real.rpow_le_rpow hz hle (by linarith)).trans hm).trans_eq ?_
  rw [show (1 / 2 : ℝ) * a ^ q + (1 / 2) * b ^ q = (2 : ℝ) ^ (-1 : ℝ) * (a ^ q + b ^ q) by
    rw [Real.rpow_neg_one]; ring, ← mul_assoc, ← Real.rpow_add zero_lt_two, sub_eq_add_neg]; ring

/-- **$L^{q_g}(\mu_\xi)$ integrability of $\nabla_x F(x^\star; \xi)$** (`appendix.tex:1274, 1637`):
follows automatically from `IsSampleRealizationModel` and `GradNoiseMomentBound` at `t = 0`. -/
theorem IsSampleRealizationModel.integrable_grad_xStar_rpow [IsProbabilityMeasure P]
    {xStar : EuclideanSpace ℝ (Fin d)} {q_g C_g1 C_g2 : ℝ}
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2)
    (hx0 : Measurable[ℱ 0] (x 0)) :
    Integrable (fun z ↦ ‖gradient (fun u ↦ F u z) xStar‖ ^ q_g) μ_ξ := by
  have : IsProbabilityMeasure μ_ξ := hModel.1
  have hq : 1 ≤ q_g := hGrad.1
  have hΥH : 0 < Υ_H := hModel.2.1.1.1.trans hModel.2.1.1.2.1
  rcases hModel.2.2.2.2.2.2 0 with ⟨hξ0_m, hξ0_law, hind_ξ0, _, hg0_eq, _⟩
  have hx0_m0 : Measurable[m0] (x 0) := hx0.mono (ℱ.le 0) le_rfl
  have hξ0_m0 : Measurable[m0] (ξ 0) := hξ0_m.mono (ℱ.le 1) le_rfl
  have : IsProbabilityMeasure (P.map (x 0)) :=
    (Measure.isProbabilityMeasure_map_iff hx0_m0.aemeasurable).mpr inferInstance
  have hprod0 : P.map (fun ω ↦ (x 0 ω, ξ 0 ω)) = (P.map (x 0)).prod μ_ξ := by
    rw [map_prod_eq_of_indep_sub P (ℱ.le 0) hx0 hξ0_m0 hind_ξ0, hξ0_law]
  let Φ : EuclideanSpace ℝ (Fin d) × Ξ → ℝ :=
    fun p ↦ ‖gradient (fun u ↦ F u p.2) p.1 - gradient f p.1‖ ^ q_g
  have hΦ_m : Measurable Φ :=
    ((hModel.2.2.1.sub (hModel.2.1.1.2.2.2.1.continuous_gradient.measurable.comp
      measurable_fst)).norm.pow_const q_g)
  have hΦ_comp_int : Integrable (fun ω ↦ Φ (x 0 ω, ξ 0 ω)) P :=
    (hGrad.2.2.2 0).2.2.1.congr (Eventually.of_forall fun ω ↦ by
      dsimp only [Φ]; rw [hg0_eq ω])
  have hΦ_prod_int : Integrable Φ ((P.map (x 0)).prod μ_ξ) := by
    rw [← hprod0]
    exact (integrable_map_measure hΦ_m.aestronglyMeasurable
      (hx0_m0.prodMk hξ0_m0).aemeasurable).mpr hΦ_comp_int
  obtain ⟨y₀, hy₀⟩ := hΦ_prod_int.prod_right_ae.exists
  set K₀ : ℝ := Υ_H * ‖xStar - y₀‖ + ‖gradient f y₀‖
  have hK₀_nn : 0 ≤ K₀ := by positivity
  have hgx_m : Measurable (fun z : Ξ ↦ gradient (fun u ↦ F u z) xStar) :=
    hModel.2.2.1.comp ((measurable_const (a := xStar)).prodMk measurable_id)
  refine ((integrable_const (2 ^ (q_g - 1) * K₀ ^ q_g)).add
    (hy₀.const_mul (2 ^ (q_g - 1)))).mono' (hgx_m.norm.pow_const q_g).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q_g)]
  have hlip := hModel.2.1.gradient_realization_lipschitz z y₀ xStar
  have htri : ‖gradient (fun u ↦ F u z) xStar‖ ≤
      K₀ + ‖gradient (fun u ↦ F u z) y₀ - gradient f y₀‖ := by
    have h1 := norm_add_le (gradient (fun u ↦ F u z) xStar - gradient (fun u ↦ F u z) y₀)
      (gradient (fun u ↦ F u z) y₀)
    have h2 := norm_add_le (gradient (fun u ↦ F u z) y₀ - gradient f y₀) (gradient f y₀)
    rw [sub_add_cancel] at h1 h2; dsimp only [K₀]; linarith
  exact rpow_le_add_const_linear (norm_nonneg _) hK₀_nn (norm_nonneg _) hq htri

/-- For `q_g ≥ 2`, `z ↦ gradient (fun u ↦ F u z) xStar` belongs to `MemLp · 2 μ_ξ`. -/
theorem IsSampleRealizationModel.memLp_two_grad_xStar [IsProbabilityMeasure P]
    {xStar : EuclideanSpace ℝ (Fin d)} {q_g C_g1 C_g2 : ℝ}
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq2 : 2 ≤ q_g)
    (hx0 : Measurable[ℱ 0] (x 0)) :
    MemLp (fun z ↦ gradient (fun u ↦ F u z) xStar) 2 μ_ξ := by
  have : IsProbabilityMeasure μ_ξ := hModel.1
  have hrpow := hModel.integrable_grad_xStar_rpow hGrad hx0
  have hgx_m : Measurable (fun z : Ξ ↦ gradient (fun u ↦ F u z) xStar) :=
    hModel.2.2.1.comp ((measurable_const (a := xStar)).prodMk measurable_id)
  refine (memLp_two_iff_integrable_sq_norm hgx_m.aestronglyMeasurable).mpr ?_
  refine ((integrable_const (1 : ℝ)).add hrpow).mono'
    (hgx_m.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [Pi.add_apply]
  set r := ‖gradient (fun u ↦ F u z) xStar‖
  by_cases hr1 : r ≤ 1
  · have hr2 : r ^ 2 ≤ 1 := by nlinarith [norm_nonneg (gradient (fun u ↦ F u z) xStar)]
    linarith [Real.rpow_nonneg (norm_nonneg (gradient (fun u ↦ F u z) xStar)) q_g]
  · push Not at hr1
    have hle := Real.rpow_le_rpow_of_exponent_le hr1.le hq2
    rw [Real.rpow_two] at hle; linarith

end SampleModel

/-! ### Asymptotic Sandwich Covariances $\Omega^\star$, $\Gamma^\star$, and $\Sigma^\star$ -/

section SandwichCovariances

variable {Ξ : Type*} [MeasurableSpace Ξ] {d s : ℕ}

/-- **Minimax-optimal averaged-SGD sandwich covariance** $\Omega^\star$
(`\eqref{equ:Gamma_star}`, `main.tex:446`):
`(H xStar)⁻¹ * (∫ z, (∇F(xStar; z)) (∇F(xStar; z))ᵀ ∂μ_ξ) * (H xStar)⁻¹`. -/
noncomputable def avgSgdCov (μ_ξ : Measure Ξ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (H xStar)⁻¹ *
    (∫ z, Matrix.vecMulVec (gradient (fun u ↦ F u z) xStar).ofLp
      (gradient (fun u ↦ F u z) xStar).ofLp ∂μ_ξ) *
    (H xStar)⁻¹

/-- Definitional expansion of `avgSgdCov`. -/
theorem avgSgdCov_def (μ_ξ : Measure Ξ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    avgSgdCov μ_ξ H F xStar =
      (H xStar)⁻¹ *
        (∫ z, Matrix.vecMulVec (gradient (fun u ↦ F u z) xStar).ofLp
          (gradient (fun u ↦ F u z) xStar).ofLp ∂μ_ξ) *
        (H xStar)⁻¹ := rfl

/-- **Accelerated sketching noise covariance** $\Gamma^\star$ (`\eqref{equ:Gamma_star}`,
`main.tex:447`):
`∫ S_tuple, (1 - K̃⋆(S_tuple)) * Ω⋆ * (1 - K̃⋆(S_tuple))ᵀ ∂(Measure.pi fun _ : Fin τ ↦ μ_S)`. -/
noncomputable def sketchedNoiseCov (μ_ξ : Measure Ξ) (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ))
    (τ : ℕ) (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∫ S_tuple, (1 - sketchMarginalOpOfTuple μ_S τ (H xStar) S_tuple) *
    avgSgdCov μ_ξ H F xStar *
    (1 - sketchMarginalOpOfTuple μ_S τ (H xStar) S_tuple)ᵀ
    ∂(Measure.pi fun _ : Fin τ ↦ μ_S)

/-- Definitional expansion of `sketchedNoiseCov`. -/
theorem sketchedNoiseCov_def (μ_ξ : Measure Ξ) (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ))
    (τ : ℕ) (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    sketchedNoiseCov μ_ξ μ_S τ H F xStar =
      ∫ S_tuple, (1 - sketchMarginalOpOfTuple μ_S τ (H xStar) S_tuple) *
        avgSgdCov μ_ξ H F xStar *
        (1 - sketchMarginalOpOfTuple μ_S τ (H xStar) S_tuple)ᵀ
        ∂(Measure.pi fun _ : Fin τ ↦ μ_S) := rfl

/-- **Asymptotic Newton iterate covariance** $\Sigma^\star$ (`\eqref{equ:lyp}`, `main.tex:464`):
the unique symmetric solution to
`[(I - K⋆) - ζ I] Σ⋆ + Σ⋆ [(I - K⋆) - ζ I] = Γ⋆`. -/
noncomputable def newtonAsymptoticCov (μ_ξ : Measure Ξ)
    (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (C_φ φ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  lyapunovCov (1 - sketchExpectedMarginalOp μ_S τ (H xStar))
    (sketchedNoiseCov μ_ξ μ_S τ H F xStar) C_φ φ

/-- Definitional expansion of `newtonAsymptoticCov`. -/
theorem newtonAsymptoticCov_def (μ_ξ : Measure Ξ)
    (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (C_φ φ : ℝ) :
    newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ =
      lyapunovCov (1 - sketchExpectedMarginalOp μ_S τ (H xStar))
        (sketchedNoiseCov μ_ξ μ_S τ H F xStar) C_φ φ := rfl

private lemma measurable_comp_fun {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : β → γ} {g : α → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f (g x)) := by simpa only [Function.comp_def] using hf.comp hg

private lemma measurable_comp₂ {α β₁ β₂ γ : Type*} [MeasurableSpace α] [MeasurableSpace β₁]
    [MeasurableSpace β₂] [MeasurableSpace γ] {f : β₁ → β₂ → γ} {g₁ : α → β₁} {g₂ : α → β₂}
    (hf : Measurable (Function.uncurry f)) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    Measurable (fun x ↦ f (g₁ x) (g₂ x)) := by
  simpa only [Function.comp_def, Function.uncurry] using hf.comp (hg₁.prodMk hg₂)

private lemma measurable_mat_sub {X : Type*} [MeasurableSpace X] {m n : ℕ}
    {A B : X → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ A x - B x) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).sub
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hB))

private lemma measurable_mat_mul {X : Type*} [MeasurableSpace X] {l m n : ℕ}
    {A : X → Matrix (Fin l) (Fin m) ℝ} {B : X → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun x ↦ A x * B x) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).mul
        ((measurable_pi_apply k).comp ((measurable_pi_apply j).comp hB))

private lemma measurable_mat_transpose {X : Type*} [MeasurableSpace X] {m n : ℕ}
    {A : X → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) :
    Measurable (fun x ↦ (A x)ᵀ) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hA)

private lemma opNorm_vecMulVec_le (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.vecMulVec v.ofLp v.ofLp‖ ≤ ‖v‖ ^ 2 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun u ↦ ?_
  have hmul : (Matrix.vecMulVec v.ofLp v.ofLp).toEuclideanLin u = ⟪v, u⟫_ℝ • v := by
    apply WithLp.ofLp_injective 2
    ext i
    change (Matrix.vecMulVec v.ofLp v.ofLp *ᵥ u.ofLp) i = ⟪v, u⟫_ℝ * v.ofLp i
    simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  change ‖(Matrix.vecMulVec v.ofLp v.ofLp).toEuclideanLin u‖ ≤ ‖v‖ ^ 2 * ‖u‖
  rw [hmul, norm_smul, Real.norm_eq_abs]
  nlinarith [abs_real_inner_le_norm v u, norm_nonneg v]

/-- Integrability of `z ↦ vecMulVec (∇F(xStar; z)) (∇F(xStar; z))` under `MemLp · 2 μ_ξ`. -/
theorem integrable_vecMulVec_grad_xStar {μ_ξ : Measure Ξ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hL2 : MemLp (fun z ↦ gradient (fun u ↦ F u z) xStar) 2 μ_ξ) :
    Integrable (fun z ↦ Matrix.vecMulVec (gradient (fun u ↦ F u z) xStar).ofLp
      (gradient (fun u ↦ F u z) xStar).ofLp) μ_ξ := by
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ Matrix.vecMulVec v.ofLp v.ofLp) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))
  exact ((memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2).mono'
    (hcont.comp_aestronglyMeasurable hL2.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ opNorm_vecMulVec_le _)

private lemma posSemidef_integral_sandwich {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hInt : Integrable A μ)
    (hpsd : ∀ x, (A x).PosSemidef) : (∫ x, A x ∂μ).PosSemidef := by
  have hsymm : (∫ x, A x ∂μ).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j
    have hij : ∀ M : Matrix (Fin d) (Fin d) ℝ, Mᵀ i j = M j i := fun _ ↦ rfl
    let evalCLM (p q : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M p q, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [hij, show (∫ x, A x ∂μ) j i = evalCLM j i (∫ x, A x ∂μ) from rfl,
      show (∫ x, A x ∂μ) i j = evalCLM i j (∫ x, A x ∂μ) from rfl,
      ← (evalCLM j i).integral_comp_comm hInt, ← (evalCLM i j).integral_comp_comm hInt]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      have hx := (hpsd x).isHermitian.eq
      rw [conjTranspose_eq_transpose_of_trivial] at hx
      exact congrFun (congrFun hx i) j)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun v ↦ ?_⟩
  let qCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ star v ⬝ᵥ (M *ᵥ v)
        map_add' := fun _ _ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun _ _ ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }
  change 0 ≤ qCLM (∫ x, A x ∂μ)
  rw [← qCLM.integral_comp_comm hInt]
  exact integral_nonneg fun x ↦ (hpsd x).dotProduct_mulVec_nonneg v

/-- Positive semidefiniteness of `avgSgdCov` ($\Omega^\star \succeq 0$). -/
theorem posSemidef_avgSgdCov {μ_ξ : Measure Ξ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hBs : (H xStar).IsSymm)
    (hL2 : MemLp (fun z ↦ gradient (fun u ↦ F u z) xStar) 2 μ_ξ) :
    (avgSgdCov μ_ξ H F xStar).PosSemidef := by
  have hM_psd : (∫ z, Matrix.vecMulVec (gradient (fun u ↦ F u z) xStar).ofLp
      (gradient (fun u ↦ F u z) xStar).ofLp ∂μ_ξ).PosSemidef :=
    posSemidef_integral_sandwich (integrable_vecMulVec_grad_xStar hL2) fun z ↦ by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
                 ext i j; simp [Matrix.vecMulVec_apply, mul_comm], fun v ↦ ?_⟩
      have h : star v ⬝ᵥ (Matrix.vecMulVec (gradient (fun u ↦ F u z) xStar).ofLp
          (gradient (fun u ↦ F u z) xStar).ofLp *ᵥ v) =
          (v ⬝ᵥ (gradient (fun u ↦ F u z) xStar).ofLp) ^ 2 := by
        simp [star_trivial, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum, sq, mul_assoc, mul_left_comm, mul_comm]
      rw [h]; exact sq_nonneg _
  have hinv_tr : ((H xStar)⁻¹)ᴴ = (H xStar)⁻¹ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, hBs.eq]
  have hconj := hM_psd.conjTranspose_mul_mul_same (H xStar)⁻¹
  rwa [hinv_tr, ← avgSgdCov_def] at hconj

/-- Symmetry of `avgSgdCov` ($\Omega^\star$). -/
theorem isSymm_avgSgdCov {μ_ξ : Measure Ξ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hBs : (H xStar).IsSymm)
    (hL2 : MemLp (fun z ↦ gradient (fun u ↦ F u z) xStar) 2 μ_ξ) :
    (avgSgdCov μ_ξ H F xStar).IsSymm :=
  (posSemidef_avgSgdCov hBs hL2).isHermitian.isSymm

/-- Integrability of the sandwich integrand defining `sketchedNoiseCov` ($\Gamma^\star$). -/
theorem integrable_sketchedNoiseCov_integrand {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    [IsProbabilityMeasure μ_S] {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) {γ_S : ℝ}
    (hγS : 0 < γ_S) (hZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S B id)
    (τ : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun S_tuple : Fin τ → Matrix (Fin d) (Fin s) ℝ ↦
      (1 - sketchMarginalOpOfTuple μ_S τ B S_tuple) * M *
        (1 - sketchMarginalOpOfTuple μ_S τ B S_tuple)ᵀ)
      (Measure.pi fun _ : Fin τ ↦ μ_S) := by
  have hK_m : Measurable (fun S_tuple : Fin τ → Matrix (Fin d) (Fin s) ℝ ↦
      sketchMarginalOpOfTuple μ_S τ B S_tuple) :=
    measurable_comp₂ (measurable_sketchMarginalOpOfTuple μ_S τ) (measurable_const (a := B))
      measurable_id
  have h1K_m : Measurable (fun S_tuple ↦
      (1 : Matrix (Fin d) (Fin d) ℝ) - sketchMarginalOpOfTuple μ_S τ B S_tuple) :=
    measurable_mat_sub measurable_const hK_m
  have hm : Measurable (fun S_tuple ↦
      (1 - sketchMarginalOpOfTuple μ_S τ B S_tuple) * M *
        (1 - sketchMarginalOpOfTuple μ_S τ B S_tuple)ᵀ) :=
    measurable_mat_mul (measurable_mat_mul h1K_m (measurable_const (a := M)))
      (measurable_mat_transpose h1K_m)
  set C : ℝ := 1 + Real.sqrt 2 * (2 + 1 / Real.sqrt γ_S) ^ τ
  refine Integrable.of_bound hm.aestronglyMeasurable (C * ‖M‖ * C)
    (Eventually.of_forall fun S_t ↦ ?_)
  have h1K : ‖(1 : Matrix (Fin d) (Fin d) ℝ) - sketchMarginalOpOfTuple μ_S τ B S_t‖ ≤ C :=
    (norm_sub_le _ _).trans
      (add_le_add Matrix.l2_opNorm_one_le (norm_sketchMarginalOpOfTuple_le hB hγS hZ τ S_t))
  have htr : ‖(1 - sketchMarginalOpOfTuple μ_S τ B S_t)ᵀ‖ ≤ C := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose (1 - sketchMarginalOpOfTuple μ_S τ B S_t)).le.trans h1K
  exact ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul h1K le_rfl (norm_nonneg _) (by dsimp [C]; positivity))) htr
    (norm_nonneg _) (by dsimp [C]; positivity))).trans_eq (by ring)

/-- Positive semidefiniteness of `sketchedNoiseCov` ($\Gamma^\star \succeq 0$, `main.tex:469`). -/
theorem posSemidef_sketchedNoiseCov {μ_ξ : Measure Ξ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    [IsProbabilityMeasure μ_S] {τ : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : EuclideanSpace ℝ (Fin d)} {γ_S : ℝ}
    (hBs : (H xStar).IsSymm) (hγS : 0 < γ_S)
    (hZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S (H xStar) id)
    (hL2 : MemLp (fun z ↦ gradient (fun u ↦ F u z) xStar) 2 μ_ξ) :
    (sketchedNoiseCov μ_ξ μ_S τ H F xStar).PosSemidef := by
  have hΩ := posSemidef_avgSgdCov hBs hL2
  refine posSemidef_integral_sandwich
    (integrable_sketchedNoiseCov_integrand hBs hγS hZ τ _) fun S_t ↦ ?_
  have hc := hΩ.mul_mul_conjTranspose_same (1 - sketchMarginalOpOfTuple μ_S τ (H xStar) S_t)
  rwa [conjTranspose_eq_transpose_of_trivial] at hc

/-- Symmetry of `sketchedNoiseCov` ($\Gamma^\star$). -/
theorem isSymm_sketchedNoiseCov {μ_ξ : Measure Ξ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    [IsProbabilityMeasure μ_S] {τ : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : EuclideanSpace ℝ (Fin d)} {γ_S : ℝ}
    (hBs : (H xStar).IsSymm) (hγS : 0 < γ_S)
    (hZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S (H xStar) id)
    (hL2 : MemLp (fun z ↦ gradient (fun u ↦ F u z) xStar) 2 μ_ξ) :
    (sketchedNoiseCov μ_ξ μ_S τ H F xStar).IsSymm :=
  (posSemidef_sketchedNoiseCov hBs hγS hZ hL2).isHermitian.isSymm

/-- **Centered variance decomposition of $\Gamma^\star$ (`appendix.tex:1338–1348`)**:
`sketchedNoiseCov = (1 - K⋆) * Ω⋆ * (1 - K⋆) + ∫ S_t, (K̃⋆(S_t) - K⋆) * Ω⋆ * (K̃⋆(S_t) - K⋆)ᵀ`. -/
theorem sketchedNoiseCov_eq_add_centered {μ_ξ : Measure Ξ}
    {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)} [IsProbabilityMeasure μ_S] {τ : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : EuclideanSpace ℝ (Fin d)} {γ_S : ℝ}
    (hBs : (H xStar).IsSymm) (hγS : 0 < γ_S)
    (hZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S (H xStar) id) :
    sketchedNoiseCov μ_ξ μ_S τ H F xStar =
      (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) * avgSgdCov μ_ξ H F xStar *
          (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) +
        ∫ S_t, (sketchMarginalOpOfTuple μ_S τ (H xStar) S_t -
            sketchExpectedMarginalOp μ_S τ (H xStar)) * avgSgdCov μ_ξ H F xStar *
          (sketchMarginalOpOfTuple μ_S τ (H xStar) S_t -
            sketchExpectedMarginalOp μ_S τ (H xStar))ᵀ
          ∂(Measure.pi fun _ : Fin τ ↦ μ_S) := by
  let ν := Measure.pi fun _ : Fin τ ↦ μ_S
  set Ks := sketchExpectedMarginalOp μ_S τ (H xStar)
  set Ωs := avgSgdCov μ_ξ H F xStar
  have hKs_symm : Ksᵀ = Ks := by
    have hZ_pd := posDef_of_smul_one_le hγS hZ
    exact (isSymm_expectedMarginalOp hZ_pd.isHermitian.isSymm
      (sketchParamAlpha μ_S (H xStar)) (sketchParamBeta μ_S (H xStar))
      (sketchParamGamma μ_S (H xStar)) τ).eq
  have h1Ks_tr : (1 - Ks)ᵀ = 1 - Ks := by rw [transpose_sub, transpose_one, hKs_symm]
  have hK_m : Measurable (fun S_t : Fin τ → Matrix (Fin d) (Fin s) ℝ ↦
      sketchMarginalOpOfTuple μ_S τ (H xStar) S_t) :=
    measurable_comp₂ (measurable_sketchMarginalOpOfTuple μ_S τ)
      (measurable_const (a := H xStar)) measurable_id
  have hK_int : Integrable (fun S_t ↦ sketchMarginalOpOfTuple μ_S τ (H xStar) S_t) ν :=
    Integrable.of_bound hK_m.aestronglyMeasurable _
      (Eventually.of_forall (norm_sketchMarginalOpOfTuple_le hBs hγS hZ τ))
  have hdiff_int : Integrable (fun S_t ↦ sketchMarginalOpOfTuple μ_S τ (H xStar) S_t - Ks) ν :=
    hK_int.sub (integrable_const Ks)
  have hdiff_zero : ∫ S_t, (sketchMarginalOpOfTuple μ_S τ (H xStar) S_t - Ks) ∂ν = 0 := by
    rw [integral_sub hK_int (integrable_const Ks), integral_sketchMarginalOpOfTuple_pi hBs τ,
      integral_const, probReal_univ, one_smul, sub_self]
  let L₁ : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun D ↦ (1 - Ks) * Ωs * Dᵀ
        map_add' := fun A B ↦ by rw [transpose_add, Matrix.mul_add]
        map_smul' := fun r A ↦ by rw [transpose_smul, Matrix.mul_smul, RingHom.id_apply] }
  let L₂ : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun D ↦ D * Ωs * (1 - Ks)
        map_add' := fun A B ↦ by rw [Matrix.add_mul, Matrix.add_mul]
        map_smul' := fun r A ↦ by rw [Matrix.smul_mul, Matrix.smul_mul, RingHom.id_apply] }
  have hcent_int : Integrable (fun S_t ↦
      (sketchMarginalOpOfTuple μ_S τ (H xStar) S_t - Ks) * Ωs *
        (sketchMarginalOpOfTuple μ_S τ (H xStar) S_t - Ks)ᵀ) ν := by
    have heq : (fun S_t ↦ (sketchMarginalOpOfTuple μ_S τ (H xStar) S_t - Ks) * Ωs *
        (sketchMarginalOpOfTuple μ_S τ (H xStar) S_t - Ks)ᵀ) = fun S_t ↦
        (1 - sketchMarginalOpOfTuple μ_S τ (H xStar) S_t) * Ωs *
          (1 - sketchMarginalOpOfTuple μ_S τ (H xStar) S_t)ᵀ -
        (1 - Ks) * Ωs * (1 - Ks) +
        L₁ (sketchMarginalOpOfTuple μ_S τ (H xStar) S_t - Ks) +
        L₂ (sketchMarginalOpOfTuple μ_S τ (H xStar) S_t - Ks) := by
      ext S_t i j
      set Kt := sketchMarginalOpOfTuple μ_S τ (H xStar) S_t
      have halg : (Kt - Ks) * Ωs * (Kt - Ks)ᵀ =
          (1 - Kt) * Ωs * (1 - Kt)ᵀ - (1 - Ks) * Ωs * (1 - Ks) +
            (1 - Ks) * Ωs * (Kt - Ks)ᵀ + (Kt - Ks) * Ωs * (1 - Ks) := by
        have h1 : 1 - Kt = (1 - Ks) - (Kt - Ks) := by abel
        rw [h1, transpose_sub (1 - Ks), transpose_sub Kt, h1Ks_tr]
        noncomm_ring
      exact congrFun (congrFun halg i) j
    rw [heq]
    exact (((integrable_sketchedNoiseCov_integrand hBs hγS hZ τ Ωs).sub
      (integrable_const _)).add (L₁.integrable_comp hdiff_int)).add
      (L₂.integrable_comp hdiff_int)
  have hpoint : ∀ S_t,
      (1 - sketchMarginalOpOfTuple μ_S τ (H xStar) S_t) * Ωs *
        (1 - sketchMarginalOpOfTuple μ_S τ (H xStar) S_t)ᵀ =
      ((1 - Ks) * Ωs * (1 - Ks) +
        (sketchMarginalOpOfTuple μ_S τ (H xStar) S_t - Ks) * Ωs *
          (sketchMarginalOpOfTuple μ_S τ (H xStar) S_t - Ks)ᵀ) -
        L₁ (sketchMarginalOpOfTuple μ_S τ (H xStar) S_t - Ks) -
        L₂ (sketchMarginalOpOfTuple μ_S τ (H xStar) S_t - Ks) := fun S_t ↦ by
    set Kt := sketchMarginalOpOfTuple μ_S τ (H xStar) S_t
    change (1 - Kt) * Ωs * (1 - Kt)ᵀ =
      ((1 - Ks) * Ωs * (1 - Ks) + (Kt - Ks) * Ωs * (Kt - Ks)ᵀ) -
        (1 - Ks) * Ωs * (Kt - Ks)ᵀ - (Kt - Ks) * Ωs * (1 - Ks)
    have h1 : 1 - Kt = (1 - Ks) - (Kt - Ks) := by abel
    rw [h1, transpose_sub (1 - Ks), transpose_sub Kt, h1Ks_tr]
    noncomm_ring
  rw [sketchedNoiseCov_def]
  change ∫ S_t, (1 - sketchMarginalOpOfTuple μ_S τ (H xStar) S_t) * Ωs *
    (1 - sketchMarginalOpOfTuple μ_S τ (H xStar) S_t)ᵀ ∂ν = _
  simp_rw [hpoint]
  have hi1 : Integrable (fun S_t ↦ (1 - Ks) * Ωs * (1 - Ks) +
      (sketchMarginalOpOfTuple μ_S τ (H xStar) S_t - Ks) * Ωs *
        (sketchMarginalOpOfTuple μ_S τ (H xStar) S_t - Ks)ᵀ) ν :=
    (integrable_const _).add hcent_int
  have hi2 : Integrable (fun S_t ↦ (1 - Ks) * Ωs * (1 - Ks) +
      (sketchMarginalOpOfTuple μ_S τ (H xStar) S_t - Ks) * Ωs *
        (sketchMarginalOpOfTuple μ_S τ (H xStar) S_t - Ks)ᵀ -
      L₁ (sketchMarginalOpOfTuple μ_S τ (H xStar) S_t - Ks)) ν :=
    hi1.sub (L₁.integrable_comp hdiff_int)
  rw [integral_sub hi2 (L₂.integrable_comp hdiff_int),
    integral_sub hi1 (L₁.integrable_comp hdiff_int),
    integral_add (integrable_const _) hcent_int,
    integral_const, probReal_univ, one_smul,
    L₁.integral_comp_comm hdiff_int, L₂.integral_comp_comm hdiff_int,
    hdiff_zero, map_zero, map_zero, sub_zero, sub_zero]

end SandwichCovariances

/-! ### Stationary Sketching Noise $\tilde{\boldsymbol{\theta}}_k$ (`\eqref{appen:A4:equ3}`) -/

section StationaryNoise

variable {Ω Ξ : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace Ξ] {d s τ : ℕ}

/-- **Stationary Newton noise** $\tilde{\boldsymbol{\theta}}_k = -(I - \tilde{K}_k^\star)
(B^\star)^{-1} \nabla F(x^\star; \xi_k)$ (`\eqref{appen:A4:equ3}`, `appendix.tex:1596`). -/
noncomputable def stationaryNewtonNoise (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ω → Ξ) (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  -(((1 - sketchMarginalOpOfTuple μ_S τ (H xStar) (fun j ↦ S k j ω)) *
      (H xStar)⁻¹).toEuclideanLin (gradient (fun u ↦ F u (ξ k ω)) xStar))

omit [MeasurableSpace Ξ] in
/-- Definitional expansion of `stationaryNewtonNoise`. -/
theorem stationaryNewtonNoise_def (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ω → Ξ) (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ) (k : ℕ) (ω : Ω) :
    stationaryNewtonNoise μ_S τ H F xStar ξ S k ω =
      -(((1 - sketchMarginalOpOfTuple μ_S τ (H xStar) (fun j ↦ S k j ω)) *
          (H xStar)⁻¹).toEuclideanLin (gradient (fun u ↦ F u (ξ k ω)) xStar)) := rfl

private noncomputable def matVecEvalCLM :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M.toEuclideanLin.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext v i; simp
      map_smul' := fun _ _ ↦ by ext v i; simp }

private noncomputable def stationaryNoiseMap (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (p : Ξ × (Fin τ → Matrix (Fin d) (Fin s) ℝ)) : EuclideanSpace ℝ (Fin d) :=
  -matVecEvalCLM ((1 - sketchMarginalOpOfTuple μ_S τ (H xStar) p.2) * (H xStar)⁻¹)
    (gradient (fun u ↦ F u p.1) xStar)

private lemma measurable_stationaryNoiseMap {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    [SFinite μ_S] {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hgrad_m : Measurable (Function.uncurry fun y z ↦ gradient (fun u ↦ F u z) y)) :
    Measurable (stationaryNoiseMap μ_S τ H F xStar) := by
  have hK : Measurable (fun p : Ξ × (Fin τ → Matrix (Fin d) (Fin s) ℝ) ↦
      sketchMarginalOpOfTuple μ_S τ (H xStar) p.2) :=
    measurable_comp₂ (measurable_sketchMarginalOpOfTuple μ_S τ)
      (measurable_const (a := H xStar)) measurable_snd
  have hM : Measurable (fun p : Ξ × (Fin τ → Matrix (Fin d) (Fin s) ℝ) ↦
      (1 - sketchMarginalOpOfTuple μ_S τ (H xStar) p.2) * (H xStar)⁻¹) :=
    measurable_mat_mul (measurable_mat_sub measurable_const hK)
      (measurable_const (a := (H xStar)⁻¹))
  have hg : Measurable (fun p : Ξ × (Fin τ → Matrix (Fin d) (Fin s) ℝ) ↦
      (gradient (fun u ↦ F u p.1) xStar).ofLp) :=
    measurable_comp_fun (f := WithLp.ofLp) (PiLp.continuous_ofLp 2 _).measurable
      (measurable_comp₂ (f := fun y z ↦ gradient (fun u ↦ F u z) y) hgrad_m
        (measurable_const (a := xStar)) measurable_fst)
  have hmv : Measurable (fun p : Ξ × (Fin τ → Matrix (Fin d) (Fin s) ℝ) ↦
      ((1 - sketchMarginalOpOfTuple μ_S τ (H xStar) p.2) * (H xStar)⁻¹) *ᵥ
        (gradient (fun u ↦ F u p.1) xStar).ofLp) :=
    Measurable.of_eval fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hM)).mul
        ((measurable_pi_apply j).comp hg)
  exact (measurable_comp_fun (f := WithLp.toLp 2) (PiLp.continuous_toLp 2 _).measurable hmv).neg

variable {P : Measure[m0] Ω} {ℱ : Filtration ℕ m0} {μ_ξ : Measure Ξ}
  {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
  {HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ} {γ_H Υ_H Υ_L : ℝ}
  {xStar : EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
  {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}

/-- Adaptedness `Measurable[ℱ (k + 1)] (stationaryNewtonNoise ... k)`. -/
theorem measurable_stationaryNewtonNoise [SFinite μ_S]
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    {γ_S Υ_S q_S : ℝ} (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S) (k : ℕ) :
    Measurable[ℱ (k + 1)] (stationaryNewtonNoise μ_S τ H F xStar ξ S k) := by
  change Measurable[ℱ (k + 1)]
    fun ω ↦ stationaryNoiseMap μ_S τ H F xStar (ξ k ω, fun j ↦ S k j ω)
  exact @measurable_comp_fun Ω _ _ (ℱ (k + 1)) _ _ (stationaryNoiseMap μ_S τ H F xStar) _
    (measurable_stationaryNoiseMap hModel.2.2.1)
    ((hModel.2.2.2.2.2.2 k).1.prodMk (@Measurable.of_eval _ _ _ (ℱ (k + 1)) _ _
      (hSketch.2.2.2.2.2.2 k).2.2.1))

/-- Independence of `stationaryNewtonNoise ... k` from `ℱ k` (`appendix.tex:1635, 1734`). -/
theorem indep_stationaryNewtonNoise [IsProbabilityMeasure P]
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    {γ_S Υ_S q_S : ℝ} (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S) (k : ℕ) :
    Indep (MeasurableSpace.comap (stationaryNewtonNoise μ_S τ H F xStar ξ S k) inferInstance)
      (ℱ k) P := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hind := (hModel.law_and_indep_innovation hSketch k).2
  have hle : MeasurableSpace.comap (stationaryNewtonNoise μ_S τ H F xStar ξ S k) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (ξ k ω, fun j : Fin τ ↦ S k j ω)) inferInstance := by
    change MeasurableSpace.comap
        (stationaryNoiseMap μ_S τ H F xStar ∘ fun ω ↦ (ξ k ω, fun j : Fin τ ↦ S k j ω))
        inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_iff_comap_le.mp (measurable_stationaryNoiseMap hModel.2.2.1))
  exact indep_of_indep_of_le_left hind hle

omit [MeasurableSpace Ξ] in
/-- Pointwise norm bound on `stationaryNewtonNoise`. -/
theorem norm_stationaryNewtonNoise_le [IsProbabilityMeasure μ_S]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) {γ_S : ℝ} (hγS : 0 < γ_S)
    (hZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S (H xStar) id)
    (k : ℕ) (ω : Ω) :
    ‖stationaryNewtonNoise μ_S τ H F xStar ξ S k ω‖ ≤
      ((1 + sketchOpBound γ_S τ) / γ_H) * ‖gradient (fun u ↦ F u (ξ k ω)) xStar‖ := by
  rw [stationaryNewtonNoise_def, norm_neg]
  have hBs := (hf.2.2.2.1.2 xStar).2; have hBlo := (hf.2.2.2.2.1 xStar).1
  have h1K : ‖(1 : Matrix (Fin d) (Fin d) ℝ) -
      sketchMarginalOpOfTuple μ_S τ (H xStar) (fun j ↦ S k j ω)‖ ≤ 1 + sketchOpBound γ_S τ :=
    (norm_sub_le _ _).trans <| add_le_add Matrix.l2_opNorm_one_le <|
      (norm_sketchMarginalOpOfTuple_le hBs hγS hZ τ _).trans_eq (sketchOpBound_def γ_S τ).symm
  refine (((1 - sketchMarginalOpOfTuple μ_S τ (H xStar) _ ) * (H xStar)⁻¹).l2_opNorm_mulVec _
    ).trans <| mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (norm_mul_le _ _).trans <| (mul_le_mul h1K (norm_inv_le_of_smul_one_le hf.1 hBlo)
    (norm_nonneg _) (by linarith [sketchOpBound_nonneg γ_S τ])).trans_eq (by ring)

/-- Mean-zero, `ℱ k`-conditional expectation zero, and `IsMartingaleDifference` for
`stationaryNewtonNoise` (`appendix.tex:1635, 1699, 1794`). -/
theorem isMartingaleDifference_stationaryNewtonNoise [IsProbabilityMeasure P]
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    {γ_S Υ_S q_S : ℝ} (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (hxStar : gradient f xStar = 0)
    (hZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S (H xStar) id) :
    IsMartingaleDifference (stationaryNewtonNoise μ_S τ H F xStar ξ S) ℱ P ∧
      ∀ k, ∫ ω, stationaryNewtonNoise μ_S τ H F xStar ξ S k ω ∂P = 0 := by
  have : IsProbabilityMeasure μ_ξ := hModel.1
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hf := hModel.2.1.1; have hγS := hSketch.2.1
  set c_z : ℝ := (1 + sketchOpBound γ_S τ) / γ_H
  have hInt : ∀ k, Integrable (stationaryNewtonNoise μ_S τ H F xStar ξ S k) P := fun k ↦ by
    rcases hModel.2.2.2.2.2.2 k with ⟨hξ_m, hξ_law, _, _, _, _⟩
    have hg_int : Integrable (fun ω ↦ gradient (fun u ↦ F u (ξ k ω)) xStar) P := by
      have hi := (hModel.2.2.2.2.1 xStar).1
      rw [← hξ_law] at hi
      exact (integrable_map_measure
        (measurable_comp₂ (f := fun y z ↦ gradient (fun u ↦ F u z) y) hModel.2.2.1
          (measurable_const (a := xStar)) measurable_id).aestronglyMeasurable
        (hξ_m.mono (ℱ.le (k + 1)) le_rfl).aemeasurable).mp hi
    exact (hg_int.norm.const_mul c_z).mono'
      ((measurable_stationaryNewtonNoise hModel hSketch k).mono (ℱ.le (k + 1))
        le_rfl).aestronglyMeasurable
      (Eventually.of_forall (norm_stationaryNewtonNoise_le hf hγS hZ k))
  have hmean0 : ∀ k, ∫ ω, stationaryNewtonNoise μ_S τ H F xStar ξ S k ω ∂P = 0 := fun k ↦ by
    have hlaw := (hModel.law_and_indep_innovation hSketch k).1
    have hpair_m : Measurable[m0] (fun ω ↦ (ξ k ω, fun j : Fin τ ↦ S k j ω)) :=
      ((hModel.2.2.2.2.2.2 k).1.mono (ℱ.le (k + 1)) le_rfl).prodMk
        (Measurable.of_eval fun j ↦ ((hSketch.2.2.2.2.2.2 k).2.2.1 j).mono (ℱ.le (k + 1)) le_rfl)
    have hmap_int : Integrable (stationaryNoiseMap μ_S τ H F xStar)
        (μ_ξ.prod (Measure.pi fun _ : Fin τ ↦ μ_S)) := by
      rw [← hlaw]
      exact (integrable_map_measure (measurable_stationaryNoiseMap hModel.2.2.1
        ).aestronglyMeasurable hpair_m.aemeasurable).mpr (hInt k)
    change ∫ ω, stationaryNoiseMap μ_S τ H F xStar (ξ k ω, fun j ↦ S k j ω) ∂P = 0
    rw [← integral_map hpair_m.aemeasurable
      (measurable_stationaryNoiseMap hModel.2.2.1).aestronglyMeasurable, hlaw,
      integral_prod_symm _ hmap_int]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun S_t ↦ ?_)
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      -matVecEvalCLM ((1 - sketchMarginalOpOfTuple μ_S τ (H xStar) S_t) * (H xStar)⁻¹)
    change ∫ z, L (gradient (fun u ↦ F u z) xStar) ∂μ_ξ = 0
    rw [L.integral_comp_comm (hModel.2.2.2.2.1 xStar).1, ← (hModel.2.2.2.2.1 xStar).2,
      hxStar, map_zero]
  refine ⟨isMartingaleDifference_iff.mpr ⟨fun k ↦ (measurable_stationaryNewtonNoise hModel
    hSketch k).stronglyMeasurable, hInt, fun k ↦ ?_⟩, hmean0⟩
  let θ := stationaryNewtonNoise μ_S τ H F xStar ξ S k
  have hθ_m0 : Measurable[m0] θ :=
    (measurable_stationaryNewtonNoise hModel hSketch k).mono (ℱ.le (k + 1)) le_rfl
  have hce := condExp_comp_indep_eq_integral (P := P) (m := ℱ k) (ℱ.le k)
    (@measurable_const Unit Ω _ (ℱ k) ()) hθ_m0
    (indep_stationaryNewtonNoise hModel hSketch k)
    (Φ := fun (_ : Unit) (v : EuclideanSpace ℝ (Fin d)) ↦ v)
    measurable_snd.stronglyMeasurable (hInt k)
  filter_upwards [hce] with ω hω
  change P[θ | ℱ k] ω = 0
  rw [hω, show (∫ y, y ∂P.map θ) = ∫ ω', θ ω' ∂P from
    integral_map hθ_m0.aemeasurable aestronglyMeasurable_id, hmean0 k]

/-- **Stationary second-moment identity (`appendix.tex:1699`)**:
`∫ ω, (θ̃ k ω) (θ̃ k ω)ᵀ ∂P = sketchedNoiseCov μ_ξ μ_S τ H F xStar`. -/
theorem integral_vecMulVec_stationaryNewtonNoise_eq [IsProbabilityMeasure P]
    {q_g C_g1 C_g2 γ_S Υ_S q_S : ℝ}
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq2 : 2 ≤ q_g)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (hx0 : Measurable[ℱ 0] (x 0))
    (hZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S (H xStar) id) (k : ℕ) :
    ∫ ω, Matrix.vecMulVec (stationaryNewtonNoise μ_S τ H F xStar ξ S k ω).ofLp
        (stationaryNewtonNoise μ_S τ H F xStar ξ S k ω).ofLp ∂P =
      sketchedNoiseCov μ_ξ μ_S τ H F xStar := by
  have : IsProbabilityMeasure μ_ξ := hModel.1
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hf := hModel.2.1.1; have hBs := (hf.2.2.2.1.2 xStar).2; have hγS := hSketch.2.1
  have hL2_z := hModel.memLp_two_grad_xStar hGrad hq2 hx0
  have hlaw := (hModel.law_and_indep_innovation hSketch k).1
  have hpair_m : Measurable[m0] (fun ω ↦ (ξ k ω, fun j : Fin τ ↦ S k j ω)) :=
    ((hModel.2.2.2.2.2.2 k).1.mono (ℱ.le (k + 1)) le_rfl).prodMk
      (Measurable.of_eval fun j ↦ ((hSketch.2.2.2.2.2.2 k).2.2.1 j).mono (ℱ.le (k + 1)) le_rfl)
  let Ψ : Ξ × (Fin τ → Matrix (Fin d) (Fin s) ℝ) → Matrix (Fin d) (Fin d) ℝ :=
    fun p ↦ Matrix.vecMulVec (stationaryNoiseMap μ_S τ H F xStar p).ofLp
      (stationaryNoiseMap μ_S τ H F xStar p).ofLp
  have hvv_cont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ Matrix.vecMulVec v.ofLp v.ofLp) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))
  have hΨ_m : Measurable Ψ :=
    measurable_comp_fun
      (f := fun v : EuclideanSpace ℝ (Fin d) ↦ Matrix.vecMulVec v.ofLp v.ofLp)
      hvv_cont.measurable (measurable_stationaryNoiseMap hModel.2.2.1)
  set c_z : ℝ := (1 + sketchOpBound γ_S τ) / γ_H
  have hΨ_int : Integrable Ψ (μ_ξ.prod (Measure.pi fun _ : Fin τ ↦ μ_S)) := by
    have hg_sq : Integrable (fun p : Ξ × (Fin τ → Matrix (Fin d) (Fin s) ℝ) ↦
        c_z ^ 2 * ‖gradient (fun u ↦ F u p.1) xStar‖ ^ 2)
        (μ_ξ.prod (Measure.pi fun _ : Fin τ ↦ μ_S)) :=
      (((memLp_two_iff_integrable_sq_norm hL2_z.aestronglyMeasurable).mp hL2_z).const_mul
        (c_z ^ 2)).comp_fst (Measure.pi fun _ : Fin τ ↦ μ_S)
    refine hg_sq.mono' hΨ_m.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    have h1K : ‖(1 : Matrix (Fin d) (Fin d) ℝ) - sketchMarginalOpOfTuple μ_S τ (H xStar) p.2‖ ≤
        1 + sketchOpBound γ_S τ :=
      (norm_sub_le _ _).trans <| add_le_add Matrix.l2_opNorm_one_le <|
        (norm_sketchMarginalOpOfTuple_le hBs hγS hZ τ _).trans_eq (sketchOpBound_def γ_S τ).symm
    have hnb : ‖stationaryNoiseMap μ_S τ H F xStar p‖ ≤
        c_z * ‖gradient (fun u ↦ F u p.1) xStar‖ := by
      dsimp only [stationaryNoiseMap]; rw [norm_neg]
      refine (((1 - sketchMarginalOpOfTuple μ_S τ (H xStar) p.2) * (H xStar)⁻¹).l2_opNorm_mulVec _
        ).trans <| mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (norm_mul_le _ _).trans <| (mul_le_mul h1K
        (norm_inv_le_of_smul_one_le hf.1 (hf.2.2.2.2.1 xStar).1) (norm_nonneg _)
        (by linarith [sketchOpBound_nonneg γ_S τ])).trans_eq (by dsimp [c_z]; ring)
    exact (opNorm_vecMulVec_le _).trans <| by
      have hcz_nn : 0 ≤ c_z := div_nonneg (by linarith [sketchOpBound_nonneg γ_S τ]) hf.1.le
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hcz_nn (norm_nonneg _))).mpr hnb
  change ∫ ω, Ψ (ξ k ω, fun j ↦ S k j ω) ∂P = _
  rw [← integral_map hpair_m.aemeasurable hΨ_m.aestronglyMeasurable, hlaw,
    integral_prod_symm _ hΨ_int, sketchedNoiseCov_def]
  refine integral_congr_ae (Eventually.of_forall fun S_t ↦ ?_)
  dsimp only
  set A := (1 - sketchMarginalOpOfTuple μ_S τ (H xStar) S_t) * (H xStar)⁻¹
  let conjCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ A * M * Aᵀ
        map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  have hpoint : ∀ z : Ξ, Ψ (z, S_t) =
      conjCLM (Matrix.vecMulVec (gradient (fun u ↦ F u z) xStar).ofLp
        (gradient (fun u ↦ F u z) xStar).ofLp) := fun z ↦ by
    ext i j
    set v := (gradient (fun u ↦ F u z) xStar).ofLp
    change (-(A *ᵥ v)) i * (-(A *ᵥ v)) j = (A * Matrix.vecMulVec v v * Aᵀ) i j
    simp only [Pi.neg_apply, neg_mul_neg, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.transpose_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  simp_rw [hpoint]
  rw [conjCLM.integral_comp_comm (integrable_vecMulVec_grad_xStar hL2_z)]
  have hBinv_tr : ((H xStar)⁻¹)ᵀ = (H xStar)⁻¹ := by rw [transpose_nonsing_inv, hBs.eq]
  change A * (∫ z, Matrix.vecMulVec (gradient (fun u ↦ F u z) xStar).ofLp
      (gradient (fun u ↦ F u z) xStar).ofLp ∂μ_ξ) * Aᵀ = _
  dsimp only [A]
  rw [transpose_mul, hBinv_tr, avgSgdCov_def]
  simp only [Matrix.mul_assoc]

/-- **Fourth-moment uniform bound on `stationaryNewtonNoise` (`\eqref{appen:A4:equ5}`,
`appendix.tex:1644`)** when `q_g = 4`. -/
theorem integral_norm_stationaryNewtonNoise_pow_four_le [IsProbabilityMeasure P]
    {C_g1 C_g2 γ_S Υ_S q_S : ℝ}
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (hx0 : Measurable[ℱ 0] (x 0))
    (hZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S (H xStar) id) :
    ∃ C_θ4 > 0, ∀ k,
      Integrable (fun ω ↦ ‖stationaryNewtonNoise μ_S τ H F xStar ξ S k ω‖ ^ 4) P ∧
        ∫ ω, ‖stationaryNewtonNoise μ_S τ H F xStar ξ S k ω‖ ^ 4 ∂P ≤ C_θ4 := by
  have : IsProbabilityMeasure μ_ξ := hModel.1
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hf := hModel.2.1.1; have hγS := hSketch.2.1
  have hg4_ξ : Integrable (fun z ↦ ‖gradient (fun u ↦ F u z) xStar‖ ^ 4) μ_ξ := by
    simpa only [Real.rpow_ofNat] using hModel.integrable_grad_xStar_rpow hGrad hx0
  set c_z : ℝ := (1 + sketchOpBound γ_S τ) / γ_H
  have hcz_pos : 0 < c_z := div_pos (by linarith [sketchOpBound_nonneg γ_S τ]) hf.1
  set M₄ : ℝ := c_z ^ 4 * (∫ z, ‖gradient (fun u ↦ F u z) xStar‖ ^ 4 ∂μ_ξ) + 1
  have hM4_pos : 0 < M₄ := by
    have hnn : 0 ≤ ∫ z, ‖gradient (fun u ↦ F u z) xStar‖ ^ 4 ∂μ_ξ :=
      integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4
    dsimp [M₄]; positivity
  refine ⟨M₄, hM4_pos, fun k ↦ ?_⟩
  rcases hModel.2.2.2.2.2.2 k with ⟨hξ_m, hξ_law, _, _, _, _⟩
  have hξ_m0 : Measurable[m0] (ξ k) := hξ_m.mono (ℱ.le (k + 1)) le_rfl
  have hgx_m : Measurable (fun z : Ξ ↦ ‖gradient (fun u ↦ F u z) xStar‖ ^ 4) :=
    (hModel.2.2.1.comp ((measurable_const (a := xStar)).prodMk measurable_id)).norm.pow_const 4
  have hg4_P : Integrable (fun ω ↦ ‖gradient (fun u ↦ F u (ξ k ω)) xStar‖ ^ 4) P := by
    have hi := hg4_ξ; rw [← hξ_law] at hi
    exact (integrable_map_measure hgx_m.aestronglyMeasurable hξ_m0.aemeasurable).mp hi
  have hg4_eq : ∫ ω, ‖gradient (fun u ↦ F u (ξ k ω)) xStar‖ ^ 4 ∂P =
      ∫ z, ‖gradient (fun u ↦ F u z) xStar‖ ^ 4 ∂μ_ξ := by
    rw [← hξ_law, integral_map hξ_m0.aemeasurable hgx_m.aestronglyMeasurable]
  have hpt : ∀ ω, ‖stationaryNewtonNoise μ_S τ H F xStar ξ S k ω‖ ^ 4 ≤
      c_z ^ 4 * ‖gradient (fun u ↦ F u (ξ k ω)) xStar‖ ^ 4 := fun ω ↦ by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_stationaryNewtonNoise_le hf hγS hZ k ω) 4
  have hθ_int : Integrable (fun ω ↦ ‖stationaryNewtonNoise μ_S τ H F xStar ξ S k ω‖ ^ 4) P :=
    (hg4_P.const_mul (c_z ^ 4)).mono'
      (((measurable_stationaryNewtonNoise hModel hSketch k).mono (ℱ.le (k + 1))
        le_rfl).norm.pow_const 4).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]; exact hpt ω)
  refine ⟨hθ_int, ?_⟩
  have hle := (integral_mono hθ_int (hg4_P.const_mul (c_z ^ 4)) hpt).trans_eq
    (by rw [integral_const_mul, hg4_eq])
  dsimp [M₄]; linarith

end StationaryNoise

end Papers.arxiv_2604_23436

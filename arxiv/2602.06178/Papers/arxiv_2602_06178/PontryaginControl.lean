module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocio Balderrama, Ignacio Ceresa Dussel,
   Constanza Sanchez de la Vega, "Optimal Control Strategies for Epidemic Dynamics: Integrating
   SIR-SI and Lotka--Volterra Models", arXiv:2602.06178, https://arxiv.org/abs/2602.06178.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06178.MayerRegularization

/-!
# Pontryagin Maximum Principle, Normality (Lemma 4.3), and Optimal Control Laws

Formalizes Section 4.2 (`\label{sec: necessary conditions}`, `(4.4)–(4.11)`, and Lemma 4.3
`\label{le: normal}`) and the Section 5 (`\label{tab:params}`) representative parameter set of
Rocio Balderrama, Ignacio Ceresa Dussel, and Constanza Sanchez de la Vega (*Optimal Control
Strategies for Epidemic Dynamics: Integrating SIR-SI and Lotka--Volterra Models*,
`arXiv:2602.06178`, `arXiv math.OC (2026)`):

- **Lemma 4.3 (`\label{le: normal}`, `normal_multiplier_ne_zero`, `normal_multiplier_pos`)**:
  Every Pontryagin multiplier pair `(λ₀, p)` satisfies `λ₀ ≠ 0` (`λ₀ > 0`), proved via homogeneous
  backward adjoint uniqueness (`ODE.eqOn_zero_of_backwardAdjoint_terminal_zero`).
- **Explicit optimal control characterization `(4.10)–(4.11)`**:
  For normalized `λ₀ = 1`, when `c > 0` the optimal control equals the box projection
  `Dynamics.quadControlMinimizer hu c (p₅(t) - q) = Set.projIcc 0 u_max hu ((p₅(t) - q) / (2c))`
  (`(4.10)`), and when `c = 0` it satisfies the bang-bang switching law `(4.11)`.
- **Pontryagin Maximum Principle for `(4.1)–(4.3)` (`pontryagin_maximum_principle_sirSilv`)**:
  Derived from `Dynamics.pontryagin_maximum_principle_fixedHorizon` via the 6D Mayer lift
  (`MayerRegularization.lean`).
- **Table 1 (`\label{tab:params}`) non-vacuity**:
  `table1DimParameters` and `table1ControlWeights` satisfy positivity, `R₀ > 1` (endemic
  regime), and admit an optimal control and normal Pontryagin multiplier on `[0, 30]`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Topology Matrix

namespace Papers.arxiv_2602_06178

/-! ## 1. Lemma 4.3 (`\label{le: normal}`): Normality of the Multiplier `λ₀ > 0` -/

section NormalityLemma

private noncomputable def adjointHomogTranspose (p : DimlessParameters)
    (X : EuclideanSpace ℝ (Fin 5)) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦
    match i, j with
    | 0, 0 => -(p.B_h * X 3 + p.μ_h)
    | 1, 0 => p.B_h * X 3
    | 1, 1 => -(p.γ + p.μ_h)
    | 2, 1 => -(p.B_v * X 2)
    | 3, 1 => p.B_v * X 2
    | 2, 2 => -(-1 + X 4 + p.B_v * X 1)
    | 3, 2 => p.B_v * X 1
    | 4, 2 => p.μ_D * X 4
    | 0, 3 => -(p.B_h * X 0)
    | 1, 3 => p.B_h * X 0
    | 2, 3 => 1
    | 3, 3 => -X 4
    | 4, 3 => p.μ_D * X 4
    | 2, 4 => -X 2
    | 3, 4 => -X 3
    | 4, 4 => p.μ_D * (X 2 + X 3) - p.μ_D
    | _, _ => 0

private lemma adjointHomogTranspose_apply_eq_neg_adjointRHS (p : DimlessParameters)
    (w : ControlWeights) (X adj : EuclideanSpace ℝ (Fin 5)) :
    (Matrix.toEuclideanLin (adjointHomogTranspose p X)ᵀ).toContinuousLinearMap adj =
      -adjointRHS p w X 0 adj := by
  ext i
  change ((adjointHomogTranspose p X)ᵀ *ᵥ adj.ofLp) i = -adjointRHS p w X 0 adj i
  fin_cases i <;>
    (simp only [adjointHomogTranspose, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
       Matrix.of_apply, Fin.sum_univ_five];
     simp) <;>
    ring

private lemma continuous_adjointHomogOp (p : DimlessParameters) :
    Continuous (fun X : EuclideanSpace ℝ (Fin 5) ↦
      (Matrix.toEuclideanLin (adjointHomogTranspose p X)).toContinuousLinearMap) := by
  let L : Matrix (Fin 5) (Fin 5) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5)) :=
    { toFun := fun M ↦ (Matrix.toEuclideanLin M).toContinuousLinearMap
      map_add' := fun M N ↦ by ext v; simp [map_add]
      map_smul' := fun c M ↦ by ext v; simp [map_smul] }
  have hM_cont : Continuous (fun X : EuclideanSpace ℝ (Fin 5) ↦ adjointHomogTranspose p X) := by
    change Continuous (fun X : EuclideanSpace ℝ (Fin 5) ↦
      fun i j : Fin 5 ↦ adjointHomogTranspose p X i j)
    rw [continuous_pi_iff]; intro i
    rw [continuous_pi_iff]; intro j
    have hcX (k : Fin 5) : Continuous (fun X : EuclideanSpace ℝ (Fin 5) ↦ X k) :=
      (EuclideanSpace.proj k).continuous
    fin_cases i <;> fin_cases j <;> dsimp [adjointHomogTranspose]
    all_goals
      first
      | exact continuous_const
      | exact (continuous_const.mul (hcX _)).neg
      | exact continuous_const.mul (hcX _)
      | exact ((continuous_const.mul (hcX _)).add continuous_const).neg
      | exact (hcX _).neg
      | exact (((continuous_const.add (hcX _)).add (continuous_const.mul (hcX _))).neg)
      | exact (continuous_const.mul ((hcX _).add (hcX _))).sub continuous_const
  exact L.continuous_of_finiteDimensional.comp hM_cont

/-- **Lemma 4.3 (`\label{le: normal}`, Normality)**:
For any Pontryagin multiplier pair `(λ₀, p)` on `[0, T]` (`0 ≤ T`) along a continuous state
trajectory `X*`, the cost multiplier satisfies `λ₀ ≠ 0`. -/
theorem normal_multiplier_ne_zero {p : DimlessParameters} {w : ControlWeights} {T : ℝ}
    (hT : 0 ≤ T) {XStar : ℝ → EuclideanSpace ℝ (Fin 5)} {uStar : ℝ → ℝ}
    {lam0 : ℝ} {adj : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hX_cont : ContinuousOn XStar (Icc 0 T))
    (hpmp : IsPontryaginMultiplierOn p w T XStar uStar lam0 adj) :
    lam0 ≠ 0 := by
  intro hlam0
  obtain ⟨_, ⟨hadj_cont, hadj_sol⟩, hadj_T, hnontriv, _⟩ := hpmp
  have hadj_T_zero : adj T = 0 := by
    rw [hadj_T, hlam0, zero_mul]
    ext i; fin_cases i <;> rfl
  let A : ℝ → EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) := fun s ↦
    (Matrix.toEuclideanLin (adjointHomogTranspose p (XStar s))).toContinuousLinearMap
  have hA_cont : ContinuousOn A (Icc 0 T) :=
    (continuous_adjointHomogOp p).comp_continuousOn hX_cont
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Icc 0 T)) :=
    hA_cont.aestronglyMeasurable measurableSet_Icc
  have hA_norm : IntegrableOn (fun s ↦ ‖A s‖) (Icc 0 T) :=
    hA_cont.norm.integrableOn_Icc
  have hhom_sol : ∀ t ∈ Icc 0 T, adj t = adj T + ∫ s in t..T, (A s).adjoint (adj s) := by
    intro t ht
    rw [hadj_sol t ht, sub_eq_add_neg, ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [A]
    rw [toEuclideanLin_adjoint_eq_transpose,
      adjointHomogTranspose_apply_eq_neg_adjointRHS p w (XStar s) (adj s), hlam0]
  have hadj_all_zero := ODE.eqOn_zero_of_backwardAdjoint_terminal_zero hT hA_meas hA_norm
    hadj_cont hhom_sol hadj_T_zero
  rcases hnontriv T (right_mem_Icc.mpr hT) with h1 | h2
  · exact h1 hlam0
  · exact h2 (hadj_all_zero T (right_mem_Icc.mpr hT))

/-- **Corollary of Lemma 4.3**: Every Pontryagin cost multiplier satisfies `0 < λ₀`. -/
theorem normal_multiplier_pos {p : DimlessParameters} {w : ControlWeights} {T : ℝ}
    (hT : 0 ≤ T) {XStar : ℝ → EuclideanSpace ℝ (Fin 5)} {uStar : ℝ → ℝ}
    {lam0 : ℝ} {adj : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hX_cont : ContinuousOn XStar (Icc 0 T))
    (hpmp : IsPontryaginMultiplierOn p w T XStar uStar lam0 adj) :
    0 < lam0 :=
  lt_of_le_of_ne hpmp.1 (normal_multiplier_ne_zero hT hX_cont hpmp).symm

end NormalityLemma

/-! ## 2. Explicit Optimal Control Laws `(4.10)` (`c > 0`) and `(4.11)` (`c = 0`) -/

section OptimalControlLaws

/-- **Normalized optimal control formula `(4.10)` (`\label{eq: u*_c_mayor_0}`, quadratic cost
`c > 0`)**:
For a normal Pontryagin multiplier `(1, p)` and `c > 0`, for almost every `t ∈ [0, T]` with
`u*(t) ∈ [0, u_max]`, `u*(t)` equals `Dynamics.quadControlMinimizer hu c (p₅(t) - q) =
Set.projIcc 0 u_max hu ((p₅(t) - q) / (2c))`. -/
theorem optimalControl_eq_quadControlMinimizer_of_pos {p : DimlessParameters}
    {w : ControlWeights} (hc : 0 < w.c) (hu : 0 ≤ w.u_max) {T : ℝ}
    {XStar : ℝ → EuclideanSpace ℝ (Fin 5)} {uStar : ℝ → ℝ}
    {adj : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hu_adm : IsAdmissibleControl w.u_max T uStar)
    (hpmp : IsPontryaginMultiplierOn p w T XStar uStar 1 adj) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      uStar t = Dynamics.quadControlMinimizer hu w.c (adj t 4 - w.q) := by
  filter_upwards [hu_adm.2, hpmp.2.2.2.2] with t hut hmax
  refine Dynamics.eq_quadControlMinimizer_of_isMinOn (c := 0) hu hc hut ?_
  rw [isMinOn_iff]
  intro u hu_mem
  have h1 := (controlHamiltonian_le_iff p w (XStar t) u (uStar t) 1 (adj t)).mp (hmax u hu_mem)
  simp only [Dynamics.quadControlObjective_apply]
  linarith

/-- **Three-regime switching characterization `(4.10)` (`\label{eq: u*_c_mayor_0}`)**:
When `c > 0` and `λ₀ = 1`, for almost every `t ∈ [0, T]` with `u*(t) ∈ [0, u_max]`:
1. If `p₅(t) < q`, then `u*(t) = 0`.
2. If `q ≤ p₅(t) ≤ 2 c u_max + q`, then `u*(t) = (p₅(t) - q) / (2c)`.
3. If `p₅(t) > 2 c u_max + q`, then `u*(t) = u_max`. -/
theorem optimalControl_three_regimes_of_pos {p : DimlessParameters}
    {w : ControlWeights} (hc : 0 < w.c) (hu : 0 ≤ w.u_max) {T : ℝ}
    {XStar : ℝ → EuclideanSpace ℝ (Fin 5)} {uStar : ℝ → ℝ}
    {adj : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hu_adm : IsAdmissibleControl w.u_max T uStar)
    (hpmp : IsPontryaginMultiplierOn p w T XStar uStar 1 adj) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (adj t 4 < w.q → uStar t = 0) ∧
      (w.q ≤ adj t 4 ∧ adj t 4 ≤ 2 * w.c * w.u_max + w.q →
        uStar t = (adj t 4 - w.q) / (2 * w.c)) ∧
      (2 * w.c * w.u_max + w.q < adj t 4 → uStar t = w.u_max) := by
  filter_upwards [optimalControl_eq_quadControlMinimizer_of_pos hc hu hu_adm hpmp] with t heq
  rw [heq]
  refine ⟨fun hlt ↦ Dynamics.quadControlMinimizer_eq_left_of_le hu hc (by linarith),
    fun ⟨hlo, hhi⟩ ↦ Dynamics.quadControlMinimizer_eq_div_of_mem hu hc
      ⟨by linarith, by linarith⟩,
    fun hgt ↦ Dynamics.quadControlMinimizer_eq_right_of_ge hu hc (by linarith)⟩

/-- **Bang-bang switching law `(4.11)` (`\label{eq: u*_c_igual_0}`, linear cost `c = 0`)**:
When `c = 0` and `λ₀ = 1`, for almost every `t ∈ [0, T]` with `u*(t) ∈ [0, u_max]`:
- If `p₅(t) < q`, then `u*(t) = 0`.
- If `p₅(t) > q`, then `u*(t) = u_max`. -/
theorem optimalControl_bangBang_of_zero {p : DimlessParameters}
    {w : ControlWeights} (hc : w.c = 0) {T : ℝ}
    {XStar : ℝ → EuclideanSpace ℝ (Fin 5)} {uStar : ℝ → ℝ}
    {adj : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hu_adm : IsAdmissibleControl w.u_max T uStar)
    (hpmp : IsPontryaginMultiplierOn p w T XStar uStar 1 adj) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (adj t 4 < w.q → uStar t = 0) ∧
      (w.q < adj t 4 → uStar t = w.u_max) := by
  filter_upwards [hu_adm.2, hpmp.2.2.2.2] with t hut hmax
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have h0 := (controlHamiltonian_le_iff p w (XStar t) 0 (uStar t) 1 (adj t)).mp
      (hmax 0 ⟨le_rfl, hut.1.trans hut.2⟩)
    rw [hc] at h0
    simp only [zero_mul, mul_zero, zero_add, sub_self, one_mul] at h0
    by_contra hne
    have hu_pos : 0 < uStar t := lt_of_le_of_ne hut.1 (Ne.symm hne)
    have hneg : (adj t 4 - w.q) * uStar t < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hu_pos
    have hexp : (adj t 4 - w.q) * uStar t = adj t 4 * uStar t - w.q * uStar t := by ring
    linarith
  · have hum := (controlHamiltonian_le_iff p w (XStar t) w.u_max (uStar t) 1 (adj t)).mp
      (hmax w.u_max ⟨hut.1.trans hut.2, le_rfl⟩)
    rw [hc] at hum
    simp only [zero_mul, zero_add, one_mul] at hum
    have hprod : 0 ≤ (adj t 4 - w.q) * (uStar t - w.u_max) := by linarith
    have hq_pos : 0 < adj t 4 - w.q := sub_pos.mpr hgt
    by_contra hne
    have hu_lt : uStar t - w.u_max < 0 := sub_lt_zero.mpr (lt_of_le_of_ne hut.2 hne)
    linarith [mul_neg_of_pos_of_neg hq_pos hu_lt]

end OptimalControlLaws

/-! ## 3. Pontryagin Maximum Principle `(4.4)–(4.9)` for `(4.1)–(4.3)` -/

section PontryaginTheorem

/-- **Pontryagin Maximum Principle (`(4.4)–(4.9)`) for `(4.1)–(4.3)`**:
For every positive parameter set `p`, valid weight tuple `w`, horizon `T > 0`, initial state
`X₀ ∈ ℝ⁵_+`, and optimal admissible pair `(u*, X*)`, there exist a cost multiplier `λ₀ ≥ 0`
and a continuous adjoint trajectory `p : [0, T] → ℝ⁵` satisfying the adjoint integral system
`(4.5)`, transversality `(4.6)`, nontriviality `(4.7)`, and Hamiltonian maximality `(4.8)–(4.9)`. -/
theorem pontryagin_maximum_principle_sirSilv {p : DimlessParameters} (hp : p.IsPositive)
    {w : ControlWeights} (hw : w.IsValid) {T : ℝ} (hT : 0 < T)
    {X₀ : EuclideanSpace ℝ (Fin 5)} (hX0 : X₀ ∈ ODE.nonnegOrthant (Fin 5))
    {uStar : ℝ → ℝ} {XStar : ℝ → EuclideanSpace ℝ (Fin 5)}
    (huStar : IsAdmissibleControl w.u_max T uStar)
    (hXStar : IsControlledSolOn p T X₀ uStar XStar)
    (hopt : ∀ {u : ℝ → ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 5)},
      IsAdmissibleControl w.u_max T u →
      IsControlledSolOn p T X₀ u X →
      controlObjective w T u X ≤ controlObjective w T uStar XStar) :
    ∃ (lam0 : ℝ) (adj : ℝ → EuclideanSpace ℝ (Fin 5)),
      IsPontryaginMultiplierOn p w T XStar uStar lam0 adj := by
  have ⟨hc, hq, hr, ha, _, hum⟩ := hw
  set M := controlledHorizonBound p X₀ w.u_max T
  have hM : 0 < M := controlledHorizonBound_pos hp hX0 hum hT.le
  let B₅ : ℝ := (w.c * w.u_max ^ 2 + w.q * w.u_max + w.r * M) * T
  have hB₅ : 0 ≤ B₅ := by dsimp [B₅]; positivity
  let R_box : ℝ := 6 * max M B₅ + 1
  have hR_pos : 0 < R_box := by dsimp [R_box]; positivity
  obtain ⟨f_reg, M_reg, L_reg, hf_reg, hf_eq_inside, hfderiv_inside⟩ :=
    regularizeAugCtrlField_exists p hum hR_pos
  let U_ctrl := Icc (0 : ℝ) w.u_max
  let φ : EuclideanSpace ℝ (Fin 6) → ℝ := fun Y ↦ Y 5 - w.a * Y 0
  have hφ : ContDiff ℝ 1 φ := by
    let p5 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj (5 : Fin 6)
    let p0 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 6)
    exact p5.contDiff.sub (contDiff_const.mul p0.contDiff)
  let C_end : Set (WithLp 2 (EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 6))) :=
    WithLp.ofLp ⁻¹' (({augInit X₀} : Set (EuclideanSpace ℝ (Fin 6))) ×ˢ
      (univ : Set (EuclideanSpace ℝ (Fin 6))))
  have hC_end : IsClosed C_end :=
    (isClosed_singleton.prod isClosed_univ).preimage
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous
  let uStar_ek := toEkControl hum huStar
  obtain ⟨hYStar_lt, hYStar_eq⟩ :=
    liftY_norm_lt_and_traj_eq hp hw hT hX0 hf_reg hf_eq_inside huStar hXStar
  have h_feas : WithLp.toLp 2
      (Dynamics.controlTraj hf_reg hT.le (augInit X₀) uStar_ek 0,
       Dynamics.controlTraj hf_reg hT.le (augInit X₀) uStar_ek T) ∈ C_end := by
    dsimp [C_end]
    simp [Dynamics.controlTraj_initial]
  have h_opt : ∀ (y₀ : EuclideanSpace ℝ (Fin 6)) (u_ek : Dynamics.EkelandControl 0 T U_ctrl),
      WithLp.toLp 2 (y₀, Dynamics.controlTraj hf_reg hT.le y₀ u_ek T) ∈ C_end →
        φ (Dynamics.controlTraj hf_reg hT.le (augInit X₀) uStar_ek T) ≤
          φ (Dynamics.controlTraj hf_reg hT.le y₀ u_ek T) := by
    intro y₀ u_ek hmem
    have hy₀ : y₀ = augInit X₀ := by simpa [C_end] using hmem
    subst hy₀
    let u_cand : ℝ → ℝ := fun t ↦ (u_ek.rep t : ℝ)
    have hu_cand : IsAdmissibleControl w.u_max T u_cand :=
      ⟨continuous_subtype_val.comp_aestronglyMeasurable u_ek.aestronglyMeasurable_rep,
       Eventually.of_forall fun t ↦ (u_ek.rep t).2⟩
    obtain ⟨X_cand, hX_cand, _⟩ := existsUnique_controlledSolOn hp hum hT.le hX0 hu_cand
    have htoEk_cand : toEkControl hum hu_cand = u_ek := by
      refine eq_of_dist_eq_zero ?_
      rw [Dynamics.EkelandControl.dist_eq]
      have hae : ∀ᵐ s ∂volume.restrict (Icc 0 T),
          (toEkControl hum hu_cand).rep s = u_ek.rep s := by
        filter_upwards [Dynamics.EkelandControl.rep_mk_ae (a := 0) (b := T)
          (fun s ↦ Set.projIcc 0 w.u_max hum (u_cand s))
          (continuous_projIcc.comp_aestronglyMeasurable hu_cand.1)] with s hs
        rw [toEkControl_def]
        exact hs.trans (Set.projIcc_of_mem hum (u_ek.rep s).2)
      have hnull : volume.restrict (Icc 0 T)
          {s | (toEkControl hum hu_cand).rep s ≠ u_ek.rep s} = 0 :=
        ae_iff.mp hae
      rw [hnull, ENNReal.toReal_zero]
    have hY_cand_T : Dynamics.controlTraj hf_reg hT.le (augInit X₀) u_ek T =
        liftY w u_cand X_cand T := by
      rw [← htoEk_cand]
      exact (liftY_norm_lt_and_traj_eq hp hw hT hX0 hf_reg hf_eq_inside hu_cand hX_cand).2
        (right_mem_Icc.mpr hT.le)
    rw [hYStar_eq (right_mem_Icc.mpr hT.le), hY_cand_T]
    have hφ_eq : ∀ {u : ℝ → ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 5)},
        φ (liftY w u X T) = -controlObjective w T u X := by
      intro u X
      dsimp only [φ]; rw [liftY_def, controlObjective_def]; simp only [vec6_0, vec6_5]
      have heq : (fun s ↦ -w.c * (u s) ^ 2 - w.q * u s - w.r * X s 1) =
          fun s ↦ -(w.c * (u s) ^ 2 + w.q * u s + w.r * X s 1) := by ext s; ring
      rw [heq, intervalIntegral.integral_neg]
      ring
    rw [hφ_eq, hφ_eq]
    exact neg_le_neg (hopt hu_cand hX_cand)
  obtain ⟨lam0, P, hlam0_nn, hnontriv, hp_ac, hp_sol, htrans, hmax⟩ :=
    Dynamics.pontryagin_maximum_principle_fixedHorizon hT hf_reg hφ hC_end
      (augInit X₀) uStar_ek h_feas h_opt
  obtain ⟨hPT, hadj_sol⟩ := mayerAdjoint_conditions (lam0 := lam0) hT X₀ hf_reg hfderiv_inside
    uStar_ek hYStar_eq hYStar_lt hp_ac hp_sol htrans
  have hP5 : ∀ t ∈ Icc 0 T, P t 5 = -lam0 := fun t ht ↦ by
    have hPt := congrFun (congrArg WithLp.ofLp (hp_sol t ht)) 5
    rw [WithLp.ofLp_add, Pi.add_apply] at hPt
    have hadj5_zero : (∫ s in t..T,
        (Dynamics.controlJacobian hf_reg hT.le (augInit X₀) uStar_ek s).adjoint (P s)).ofLp 5 =
        0 := by
      have hadj_ii : IntervalIntegrable
          (fun s ↦ (Dynamics.controlJacobian hf_reg hT.le (augInit X₀) uStar_ek s).adjoint (P s))
          volume t T := by
        have hP_cont : ContinuousOn P (Icc 0 T) :=
          hp_ac.continuousOn.mono (by rw [uIcc_of_le hT.le])
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr ?_
        have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht.1
        have hmeas_vec : AEStronglyMeasurable
            (fun s ↦ (Dynamics.controlJacobian hf_reg hT.le (augInit X₀) uStar_ek s).adjoint (P s))
            (volume.restrict (Icc t T)) :=
          (ContinuousLinearMap.isBoundedBilinearMap
            (ContinuousLinearMap.id ℝ
              (EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 6)))).continuous
            |>.comp_aestronglyMeasurable
              (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 6)))
                |>.continuous.comp_aestronglyMeasurable
                (Dynamics.aestronglyMeasurable_controlJacobian hf_reg hT.le (augInit X₀) uStar_ek
                  |>.mono_set hsub)).prodMk
                ((hP_cont.mono hsub).aestronglyMeasurable measurableSet_Icc))
        obtain ⟨C_P, hC_P⟩ :=
          (isCompact_Icc.image_of_continuousOn hP_cont).isBounded.exists_norm_le
        have hL_nn : 0 ≤ max L_reg 0 := le_max_right _ _
        refine ⟨hmeas_vec, HasFiniteIntegral.mono'
          (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := max L_reg 0 * C_P)).2 ?_⟩
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hs0 : s ∈ Icc 0 T := hsub hs
        have hnorm_adj :
            ‖(Dynamics.controlJacobian hf_reg hT.le (augInit X₀) uStar_ek s).adjoint‖ ≤
              max L_reg 0 := by
          rw [LinearIsometryEquiv.norm_map, Dynamics.controlJacobian_def]
          exact (hf_reg.norm_fderiv_le _ _).trans (le_max_left _ _)
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hnorm_adj (hC_P _ ⟨s, hs0, rfl⟩) (norm_nonneg _) hL_nn)
      have hcomm := (EuclideanSpace.proj (5 : Fin 6) : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ)
        |>.intervalIntegral_comp_comm (𝕜 := ℝ) hadj_ii
      have h2 : (∫ s in t..T,
          (Dynamics.controlJacobian hf_reg hT.le (augInit X₀) uStar_ek s).adjoint (P s)).ofLp 5 =
          ∫ s in t..T,
            (Dynamics.controlJacobian hf_reg hT.le (augInit X₀) uStar_ek s).adjoint (P s) 5 :=
        hcomm.symm
      rw [h2]
      have hcongr : ∀ s ∈ uIcc t T,
          (Dynamics.controlJacobian hf_reg hT.le (augInit X₀) uStar_ek s).adjoint (P s) 5 = 0 := by
        intro s hs
        rw [uIcc_of_le ht.2] at hs
        have hs0 : s ∈ Icc 0 T := ⟨ht.1.trans hs.1, hs.2⟩
        have hfd : fderiv ℝ (fun Z ↦ f_reg (Z, uStar_ek.rep s))
            (Dynamics.controlTraj hf_reg hT.le (augInit X₀) uStar_ek s) =
            (Matrix.toEuclideanLin (augJacobian p w
              (Dynamics.controlTraj hf_reg hT.le (augInit X₀) uStar_ek s))
              ).toContinuousLinearMap := by
          refine hfderiv_inside _ _ ?_
          rw [hYStar_eq hs0]; exact hYStar_lt s hs0
        rw [Dynamics.controlJacobian_def, hfd,
          toEuclideanLin_adjoint_eq_transpose, augJacobian_transpose_five]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    rw [hadj5_zero, add_zero] at hPt
    change P t 5 = P T 5 at hPt
    rw [hPt, hPT, vec6_5]
  let adj : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ proj5 (P t)
  refine ⟨lam0, adj, hlam0_nn, hadj_sol, ?_, ?_, ?_⟩
  · ext k; fin_cases k <;> (dsimp only [adj]; rw [hPT]; simp)
  · intro t _
    by_cases hlam : lam0 = 0
    · exfalso
      have hPT0 : P T = 0 := by rw [hPT, hlam, zero_mul]; ext i; fin_cases i <;> simp
      apply hnontriv
      rw [hlam, hPT0, norm_zero, add_zero]
    · exact Or.inl hlam
  · filter_upwards [hmax, toEkControl_rep_ae hum huStar,
      ae_restrict_mem measurableSet_Icc] with t hmax_t hu_t ht u hu_mem
    have hmax_u := hmax_t ⟨u, hu_mem⟩
    have hYt_eq : Dynamics.controlTraj hf_reg hT.le (augInit X₀) uStar_ek t =
        liftY w uStar XStar t := hYStar_eq ht
    have hYt_lt : ‖liftY w uStar XStar t‖ < R_box := hYStar_lt t ht
    have hf_u : f_reg (Dynamics.controlTraj hf_reg hT.le (augInit X₀) uStar_ek t, ⟨u, hu_mem⟩) =
        augCtrlField p w (liftY w uStar XStar t) u := by
      rw [hYt_eq, hf_eq_inside _ _ hYt_lt]
    have hf_star :
        f_reg (Dynamics.controlTraj hf_reg hT.le (augInit X₀) uStar_ek t, uStar_ek.rep t) =
          augCtrlField p w (liftY w uStar XStar t) (uStar t) := by
      rw [hYt_eq, hf_eq_inside _ _ hYt_lt, hu_t]
    rw [hf_u, hf_star] at hmax_u
    have hinner_eq : ∀ v : ℝ,
        inner ℝ (P t) (augCtrlField p w (liftY w uStar XStar t) v) =
          controlHamiltonian p w (XStar t) v lam0 (adj t) := by
      intro v
      rw [controlHamiltonian_def, liftY_def]
      dsimp only [adj]
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Fin.sum_univ_six, Fin.sum_univ_five, dotProduct, star_trivial, hP5 t ht,
        augCtrlField_0, augCtrlField_1, augCtrlField_2, augCtrlField_3, augCtrlField_4,
        augCtrlField_5, proj5_0, proj5_1, proj5_2, proj5_3, proj5_4,
        vec6_0, vec6_1, vec6_2, vec6_3, vec6_4,
        controlledField_0, controlledField_1, controlledField_2, controlledField_3,
        controlledField_4]
      ring
    rwa [hinner_eq u, hinner_eq (uStar t)] at hmax_u

end PontryaginTheorem

/-! ## 4. Section 5 (`\label{tab:params}`) Representative Parameter Set Witness -/

section Table1Witness

/-- Control cost and bound weights from Table 1 (`\label{tab:params}`, `c ∈ {0, 1}`). -/
def table1ControlWeights (c : ℝ) : ControlWeights where
  c := c
  q := 1
  r := 5
  a := 5
  u_max := 0.5

theorem table1Dimless_isPositive : table1DimParameters.toDimless.IsPositive :=
  table1DimParameters_isPositive.toDimless_isPositive

theorem table1ControlWeights_isValid_one : (table1ControlWeights 1).IsValid := by
  rw [ControlWeights.isValid_def]; dsimp only [table1ControlWeights]; norm_num

theorem table1ControlWeights_isValid_zero : (table1ControlWeights 0).IsValid := by
  rw [ControlWeights.isValid_def]; dsimp only [table1ControlWeights]; norm_num

/-- **End-to-end non-vacuity witness on Table 1 (`\label{tab:params}`)**:
With the Table 1 parameters (`1 < R₀`, endemic regime), `c = 1`, `T = 30`, and positive initial
state `X₀ = (9/10, 1/10, 9/10, 1/10, 1/100) ∈ ℝ⁵_+`, there exists an optimal control `u* ∈ 𝒰`
and normal Pontryagin multiplier `(λ₀, p)` with `λ₀ > 0` satisfying `(4.5)–(4.10)`. -/
theorem table1_optimal_control_and_pmp_nonvacuous :
    ∃ (uStar : ℝ → ℝ) (XStar : ℝ → EuclideanSpace ℝ (Fin 5))
      (lam0 : ℝ) (adj : ℝ → EuclideanSpace ℝ (Fin 5)),
      0 < lam0 ∧
      IsAdmissibleControl (table1ControlWeights 1).u_max 30 uStar ∧
      IsControlledSolOn table1DimParameters.toDimless 30
        (vec5 (9 / 10) (1 / 10) (9 / 10) (1 / 10) (1 / 100)) uStar XStar ∧
      IsPontryaginMultiplierOn table1DimParameters.toDimless (table1ControlWeights 1) 30
        XStar uStar lam0 adj := by
  let p := table1DimParameters.toDimless
  let w := table1ControlWeights 1
  let X₀ := vec5 (9 / 10 : ℝ) (1 / 10) (9 / 10) (1 / 10) (1 / 100)
  have hX0 : X₀ ∈ ODE.nonnegOrthant (Fin 5) :=
    vec5_mem_nonnegOrthant_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨uStar, XStar, huStar, hXStar, hopt⟩ :=
    exists_optimal_control table1Dimless_isPositive table1ControlWeights_isValid_one
      (by norm_num : (0 : ℝ) < 30) hX0
  obtain ⟨lam0, adj, hpmp⟩ :=
    pontryagin_maximum_principle_sirSilv table1Dimless_isPositive
      table1ControlWeights_isValid_one (by norm_num : (0 : ℝ) < 30) hX0 huStar hXStar hopt
  exact ⟨uStar, XStar, lam0, adj,
    normal_multiplier_pos (by norm_num : (0 : ℝ) ≤ 30) hXStar.1 hpmp,
    huStar, hXStar, hpmp⟩

end Table1Witness

end Papers.arxiv_2602_06178

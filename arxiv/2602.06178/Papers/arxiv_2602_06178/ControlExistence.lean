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

public import Papers.arxiv_2602_06178.Stability
public import PaperLib.Optimization.Control.TrajectoryCompactness
public import PaperLib.Analysis.ODE.Caratheodory

/-!
# Controlled SIR--SI--LV Dynamics, Finite-Horizon Bounds, and Existence of Optimal Control

Formalizes Section 4.1 (`\label{re: soluciones acotadas}`, `(4.1)–(4.3)`, and Proposition 4.2
`\label{pr: exist_optimo}`) of Rocio Balderrama, Ignacio Ceresa Dussel, and Constanza Sanchez de
la Vega (*Optimal Control Strategies for Epidemic Dynamics: Integrating SIR-SI and
Lotka--Volterra Models*, `arXiv:2602.06178`, `arXiv math.OC (2026)`):

- **Controlled ODE `(4.2)`, admissible controls `𝒰` `(4.3)`, and Bolza payoff `J(u)` `(4.1)`**:
  `controlledField p X u = dimlessField p X + u • vec5 0 0 0 0 1`, measurable controls
  `u : [0, T] → [0, u_max]` a.e., Carathéodory integral solutions `IsControlledSolOn`, and
  `controlObjective w T u X = ∫₀ᵀ (-c u(t)² - q u(t) - r I_h(t)) dt + a S_h(T)`.
- **Finite-horizon well-posedness and Remark 4.1 (`\label{re: soluciones acotadas}`)**:
  For every `T ≥ 0`, `X₀ ∈ ℝ⁵_+`, and `u ∈ 𝒰`, there exists a unique continuous Carathéodory
  solution `X` of `(4.2)` on `[0, T]`, which stays in `ℝ⁵_+` and satisfies explicit uniform
  a priori bounds depending only on `(p, X₀, u_max, T)` (`controlledHorizonBound`). On `[0, ∞)`,
  the predator-free admissible control `u ≡ 0` from `X₀ = (1, 0, 1, 0, 0)` yields unbounded
  vector growth `S_v(t) + I_v(t) = e^t` (`remark_4_1_unbounded_on_Ici`).
- **Proposition 4.2 (`\label{pr: exist_optimo}`, `exists_optimal_control`)**:
  For any `T > 0`, valid weights `(c, q, r, a, u_max)`, and `X₀ ∈ ℝ⁵_+`, there exists an optimal
  admissible control `u* ∈ 𝒰` maximizing `J(u)` over `𝒰`, proved via the 6D augmented
  control-affine epigraph lift and `Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine`.

## Source correspondence

- `SIRSILV.tex` (compiled lines 531--586):
  - Eq. `(4.1)` (`\label{eq: maximo J}`), `(4.2)` (`\label{eq: ode_control}`), `(4.3)`
    (`\label{eq: medibles}`): `controlObjective`, `controlledField`, `IsAdmissibleControl`.
  - Remark `re: soluciones acotadas`: `controlledSol_mem_nonnegOrthant_and_boxCube`,
    `existsUnique_controlledSolOn`, `remark_4_1_unbounded_on_Ici`.
  - Proposition `pr: exist_optimo`: `exists_optimal_control`.

## Finite-horizon vs. infinite-horizon boundedness

Remark 4.1 states that controlled solutions remain bounded for all `t ≥ 0`; on `[0, ∞)` this fails
on the predator-free invariant boundary `D(0) = 0, S_v(0) + I_v(0) > 0` with `u ≡ 0 ∈ 𝒰`, while
holding uniformly on every finite horizon `[0, T]` (`controlledSol_mem_nonnegOrthant_and_boxCube`).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2602_06178

/-! ## 1. Controlled Dynamics `(4.2)`, Admissible Controls `(4.3)`, and Payoff `(4.1)` -/

section ControlledDefinitions

/-- Cost and terminal weights `(c, q, r, a)` together with maximum predator release rate `u_max`
for the optimal control problem `(4.1)–(4.3)`. -/
@[ext]
structure ControlWeights where
  /-- Quadratic control cost weight $c \ge 0$. -/
  c : ℝ
  /-- Linear control cost weight $q \ge 0$. -/
  q : ℝ
  /-- Infected host running cost weight $r \ge 0$. -/
  r : ℝ
  /-- Terminal susceptible host reward weight $a \ge 0$. -/
  a : ℝ
  /-- Maximum predator release rate $u_{\max} \ge 0$. -/
  u_max : ℝ

/-- Standing parameter assumptions of Section 4
(`c, q, r, a ≥ 0`, `(c, q) ≠ (0, 0)`, `u_max ≥ 0`). -/
def ControlWeights.IsValid (w : ControlWeights) : Prop :=
  0 ≤ w.c ∧ 0 ≤ w.q ∧ 0 ≤ w.r ∧ 0 ≤ w.a ∧ (0 < w.c ∨ 0 < w.q) ∧ 0 ≤ w.u_max

theorem ControlWeights.isValid_def (w : ControlWeights) :
    w.IsValid = (0 ≤ w.c ∧ 0 ≤ w.q ∧ 0 ≤ w.r ∧ 0 ≤ w.a ∧ (0 < w.c ∨ 0 < w.q) ∧ 0 ≤ w.u_max) :=
  rfl

/-- Controlled nondimensional vector field `(4.2)`: `f(X, u) = dimlessField p X + u • e₅`. -/
noncomputable def controlledField (p : DimlessParameters)
    (X : EuclideanSpace ℝ (Fin 5)) (u : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  dimlessField p X + u • vec5 0 0 0 0 1

@[simp, grind =] theorem controlledField_0 (p : DimlessParameters)
    (X : EuclideanSpace ℝ (Fin 5)) (u : ℝ) :
    controlledField p X u 0 = p.μ_h * (1 - X 0) - p.B_h * X 0 * X 3 := by
  simp [controlledField]

@[simp, grind =] theorem controlledField_1 (p : DimlessParameters)
    (X : EuclideanSpace ℝ (Fin 5)) (u : ℝ) :
    controlledField p X u 1 = p.B_h * X 0 * X 3 - (p.γ + p.μ_h) * X 1 := by
  simp [controlledField]

@[simp, grind =] theorem controlledField_2 (p : DimlessParameters)
    (X : EuclideanSpace ℝ (Fin 5)) (u : ℝ) :
    controlledField p X u 2 = (X 2 + X 3) - p.B_v * X 2 * X 1 - X 4 * X 2 := by
  simp [controlledField]

@[simp, grind =] theorem controlledField_3 (p : DimlessParameters)
    (X : EuclideanSpace ℝ (Fin 5)) (u : ℝ) :
    controlledField p X u 3 = p.B_v * X 2 * X 1 - X 4 * X 3 := by
  simp [controlledField]

@[simp, grind =] theorem controlledField_4 (p : DimlessParameters)
    (X : EuclideanSpace ℝ (Fin 5)) (u : ℝ) :
    controlledField p X u 4 = (X 2 + X 3 - 1) * p.μ_D * X 4 + u := by
  simp [controlledField]; ring

/-- Admissible measurable control class `𝒰` `(4.3)`: `u : ℝ → ℝ` measurable on `[0, T]` with
`u(t) ∈ [0, u_max]` a.e. on `[0, T]`. -/
def IsAdmissibleControl (u_max T : ℝ) (u : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ Icc 0 u_max

theorem isAdmissibleControl_zero {u_max : ℝ} (hu : 0 ≤ u_max) (T : ℝ) :
    IsAdmissibleControl u_max T (fun _ ↦ 0) :=
  ⟨aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ ⟨le_rfl, hu⟩⟩

theorem isAdmissibleControl_const {u_max c : ℝ} (hc : c ∈ Icc 0 u_max) (T : ℝ) :
    IsAdmissibleControl u_max T (fun _ ↦ c) :=
  ⟨aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ hc⟩

/-- Carathéodory integral solution of `(4.2)` on `[0, T]` starting at `X₀`. -/
def IsControlledSolOn (p : DimlessParameters) (T : ℝ)
    (X₀ : EuclideanSpace ℝ (Fin 5)) (u : ℝ → ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 5)) : Prop :=
  ContinuousOn X (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, X t = X₀ + ∫ s in (0 : ℝ)..t, controlledField p (X s) (u s)

/-- Bolza objective functional `J(u)` `(4.1)` to be maximized over `u ∈ 𝒰`. -/
noncomputable def controlObjective (w : ControlWeights) (T : ℝ)
    (u : ℝ → ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 5)) : ℝ :=
  (∫ t in (0 : ℝ)..T, (-w.c * (u t) ^ 2 - w.q * u t - w.r * X t 1)) + w.a * X T 0

theorem controlObjective_def (w : ControlWeights) (T : ℝ)
    (u : ℝ → ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 5)) :
    controlObjective w T u X =
      (∫ t in (0 : ℝ)..T, (-w.c * (u t) ^ 2 - w.q * u t - w.r * X t 1)) + w.a * X T 0 := rfl

end ControlledDefinitions

/-! ## 2. Finite-Horizon Uniform Bounds, Well-Posedness, and Remark 4.1 -/

section FiniteHorizonBounds

/-- Explicit uniform upper bound `R_T` on all coordinates of controlled trajectories on `[0, T]`. -/
noncomputable def controlledHorizonBound (p : DimlessParameters)
    (X₀ : EuclideanSpace ℝ (Fin 5)) (u_max T : ℝ) : ℝ :=
  let H₀ := max 1 (X₀ 0 + X₀ 1)
  let Nv_max := (X₀ 2 + X₀ 3) * Real.exp T
  let D_max := (X₀ 4 + u_max * T) * Real.exp (p.μ_D * Nv_max * T)
  max H₀ (max Nv_max D_max) + 1

theorem controlledHorizonBound_pos {p : DimlessParameters} (hp : p.IsPositive)
    {X₀ : EuclideanSpace ℝ (Fin 5)} (hX0 : X₀ ∈ ODE.nonnegOrthant (Fin 5))
    {u_max T : ℝ} (hu : 0 ≤ u_max) (hT : 0 ≤ T) :
    0 < controlledHorizonBound p X₀ u_max T := by
  dsimp [controlledHorizonBound]
  have h1 : 0 ≤ max 1 (X₀ 0 + X₀ 1) := le_max_of_le_left zero_le_one
  have h2 : 0 ≤ (X₀ 2 + X₀ 3) * Real.exp T := by
    have := hX0 2; have := hX0 3; positivity
  have h3 : 0 ≤ (X₀ 4 + u_max * T) * Real.exp (p.μ_D * ((X₀ 2 + X₀ 3) * Real.exp T) * T) := by
    have := hX0 4; have := hp.2.2.2.2; positivity
  linarith [le_max_left (max 1 (X₀ 0 + X₀ 1))
    (max ((X₀ 2 + X₀ 3) * Real.exp T)
      ((X₀ 4 + u_max * T) * Real.exp (p.μ_D * ((X₀ 2 + X₀ 3) * Real.exp T) * T)))]

/-- Clamped controlled Carathéodory vector field on `[-M, M]⁵`. -/
noncomputable def clampedControlledField (p : DimlessParameters) (M : ℝ) (hM : 0 ≤ M)
    (u : ℝ → ℝ) (t : ℝ) (X : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  dimlessField p (ODE.clampCube (by linarith : -M ≤ M) X) + u t • vec5 0 0 0 0 1

theorem clampedControlledField_def (p : DimlessParameters) (M : ℝ) (hM : 0 ≤ M)
    (u : ℝ → ℝ) (t : ℝ) (X : EuclideanSpace ℝ (Fin 5)) :
    clampedControlledField p M hM u t X =
      dimlessField p (ODE.clampCube (by linarith : -M ≤ M) X) + u t • vec5 0 0 0 0 1 := rfl

/-- `clampedControlledField` is `L¹`-Carathéodory-Lipschitz on `[0, T]` for every `u ∈ 𝒰`. -/
theorem isCaratheodoryLipschitzOn_clampedControlledField {p : DimlessParameters}
    {M u_max T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    {u : ℝ → ℝ} (hu_adm : IsAdmissibleControl u_max T u) :
    ∃ L : ℝ, 0 ≤ L ∧
      ODE.IsCaratheodoryLipschitzOn (clampedControlledField p M hM u) 0 T (fun _ ↦ L) := by
  have hlu : -M ≤ M := by linarith
  have hloc : LocallyLipschitzOn (ODE.boxCube (Fin 5) (-M) M) (dimlessField p) :=
    ((contDiff_dimlessField p).of_le le_top).locallyLipschitz.locallyLipschitzOn
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact (isCompact_boxCube5 (-M) M)
  have hlip : LipschitzWith K (fun X ↦ dimlessField p (ODE.clampCube hlu X)) :=
    LipschitzWith.of_dist_le_mul fun X Y ↦ by
      have h1 := hK.dist_le_mul (ODE.clampCube hlu X) (ODE.clampCube_mem_boxCube hlu X)
        (ODE.clampCube hlu Y) (ODE.clampCube_mem_boxCube hlu Y)
      have h2 := (ODE.lipschitzWith_one_clampCube hlu).dist_le_mul X Y
      simp only [NNReal.coe_one, one_mul] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
  refine ⟨(K : ℝ), NNReal.coe_nonneg _, hT,
    integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _, fun X ↦ ?_, ?_, ?_⟩
  · exact aestronglyMeasurable_const.add (hu_adm.1.smul_const (vec5 0 0 0 0 1))
  · refine IntegrableOn.of_bound measure_Icc_lt_top
      (aestronglyMeasurable_const.add (hu_adm.1.smul_const (vec5 0 0 0 0 1)))
      (‖dimlessField p (ODE.clampCube hlu 0)‖ + u_max * ‖vec5 0 0 0 0 1‖) ?_
    filter_upwards [hu_adm.2] with t ht
    calc ‖dimlessField p (ODE.clampCube hlu 0) + u t • vec5 0 0 0 0 1‖
      _ ≤ ‖dimlessField p (ODE.clampCube hlu 0)‖ + ‖u t • vec5 0 0 0 0 1‖ := norm_add_le _ _
      _ = ‖dimlessField p (ODE.clampCube hlu 0)‖ + |u t| * ‖vec5 0 0 0 0 1‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖dimlessField p (ODE.clampCube hlu 0)‖ + u_max * ‖vec5 0 0 0 0 1‖ := by
          gcongr; rw [abs_of_nonneg ht.1]; exact ht.2
  · refine Eventually.of_forall fun t X Y ↦ ?_
    simp only [clampedControlledField, add_sub_add_right_eq_sub]
    simpa [dist_eq_norm] using hlip.dist_le_mul X Y

/-- Scalar Carathéodory comparison lemma: if `x(t) = x(0) + ∫_0^t g(s) ds` is continuous on
`[0, T]` with `x(0) ≥ 0` and `g(s) ≥ -k(s) * (-x(s))` a.e. whenever `x(s) ≤ 0`, then `x(t) ≥ 0`. -/
private lemma nonneg_of_intervalIntegral_gronwall {T : ℝ} (hT : 0 ≤ T) {x g k : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Icc 0 T)) (hx0 : 0 ≤ x 0)
    (hg_int : IntegrableOn g (Icc 0 T)) (hk_int : IntegrableOn k (Icc 0 T))
    (hk_nn : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ k s)
    (hx_eq : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, g s)
    (hg_lb : ∀ᵐ s ∂volume.restrict (Icc 0 T), x s ≤ 0 → -(k s * (-x s)) ≤ g s) :
    ∀ t ∈ Icc 0 T, 0 ≤ x t := by
  intro t₀ ht₀
  by_contra hneg
  push Not at hneg
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h0 ↦ by subst h0; linarith
  let S : Set ℝ := {s ∈ Icc 0 t₀ | 0 ≤ x s}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht₀.1⟩, hx0⟩
  have hS_bdd : BddAbove S := ⟨t₀, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S :=
    (hx_cont.mono (Icc_subset_Icc_right ht₀.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  set t₁ : ℝ := sSup S
  have ht₁_mem : t₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₁_lt : t₁ < t₀ := lt_of_le_of_ne ht₁_mem.1.2 fun h_eq ↦ by
    have := ht₁_mem.2; rw [h_eq] at this; linarith
  have h_neg_on : ∀ s ∈ Ioc t₁ t₀, x s < 0 := by
    intro s hs
    by_contra hge; push Not at hge
    have hsS : s ∈ S := ⟨⟨ht₁_mem.1.1.trans hs.1.le, hs.2⟩, hge⟩
    exact not_lt_of_ge (le_csSup hS_bdd hsS) hs.1
  have hx_t₁_le : x t₁ ≤ 0 := by
    by_contra hpos; push Not at hpos
    have ht₁_T : t₁ ∈ Icc 0 T := ⟨ht₁_mem.1.1, ht₁_mem.1.2.trans ht₀.2⟩
    obtain ⟨δ, hδ, hball⟩ :=
      (nhdsWithin_hasBasis (nhds_basis_Ioo_pos t₁) (Icc 0 T)).eventually_iff.mp
        ((hx_cont t₁ ht₁_T).eventually (Ioi_mem_nhds hpos))
    set s := t₁ + min ((t₀ - t₁) / 2) (δ / 2)
    have hmin_pos : 0 < min ((t₀ - t₁) / 2) (δ / 2) := lt_min (by linarith) (by linarith)
    have hs_gt : t₁ < s := by dsimp [s]; linarith
    have hs_lt : s < t₀ := by
      dsimp [s]; linarith [min_le_left ((t₀ - t₁) / 2) (δ / 2)]
    have hs_T : s ∈ Icc 0 T := ⟨ht₁_mem.1.1.trans hs_gt.le, hs_lt.le.trans ht₀.2⟩
    have hs_Ioo : s ∈ Ioo (t₁ - δ) (t₁ + δ) := by
      dsimp [s]; exact ⟨by linarith, by linarith [min_le_right ((t₀ - t₁) / 2) (δ / 2)]⟩
    exact not_lt_of_ge (hball ⟨hs_Ioo, hs_T⟩).le (h_neg_on s ⟨hs_gt, hs_lt.le⟩)
  have hx_t₁_zero : x t₁ = 0 := le_antisymm hx_t₁_le ht₁_mem.2
  have h_nonpos_on : ∀ s ∈ Icc t₁ t₀, x s ≤ 0 := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · exact hx_t₁_le
    · exact (h_neg_on s ⟨hgt, hs.2⟩).le
  have hg_ii : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hg_int
  have hk_ii : IntervalIntegrable k volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hk_int
  have hsub_10 : Icc t₁ t₀ ⊆ Icc 0 T := fun s hs ↦
    ⟨ht₁_mem.1.1.trans hs.1, hs.2.trans ht₀.2⟩
  have hgron : ∀ t ∈ Icc t₁ t₀, -x t ≤ 0 + ∫ s in t₁..t, k s * (-x s) := by
    intro t ht
    have ht_T : t ∈ Icc 0 T := hsub_10 ht
    have ht₁_T : t₁ ∈ Icc 0 T := ⟨ht₁_mem.1.1, ht₁_mem.1.2.trans ht₀.2⟩
    have hsplit : (∫ s in (0 : ℝ)..t₁, g s) + (∫ s in t₁..t, g s) = ∫ s in (0 : ℝ)..t, g s :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_ii.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht₁_T)))
        (hg_ii.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ht₁_T) (Icc_subset_uIcc ht_T)))
    have hxt : x t - x t₁ = ∫ s in t₁..t, g s := by
      rw [hx_eq t ht_T, hx_eq t₁ ht₁_T]; linarith
    have hint_le : (∫ s in t₁..t, -g s) ≤ ∫ s in t₁..t, k s * (-x s) := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_of_le ht.1]
      have h_le : (∫ s in Ioc t₁ t, k s * x s) ≤ ∫ s in Ioc t₁ t, g s := by
        refine setIntegral_mono_ae_restrict
          (((hk_int.mono_set (Icc_subset_Icc ht₁_T.1 ht_T.2)).mul_continuousOn
              (hx_cont.mono (Icc_subset_Icc ht₁_T.1 ht_T.2)) isCompact_Icc).mono_set
            Ioc_subset_Icc_self)
          ((hg_int.mono_set (Icc_subset_Icc ht₁_T.1 ht_T.2)).mono_set Ioc_subset_Icc_self) ?_
        have hae := ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₁_T.1 ht_T.2)) hg_lb
        exact (hae.and (ae_restrict_mem measurableSet_Ioc)).mono fun s ⟨hs, hIoc⟩ ↦
          by linarith [hs (h_nonpos_on s ⟨hIoc.1.le, hIoc.2.trans ht.2⟩)]
      have h_neg : (∫ s in Ioc t₁ t, -(k s * (-x s))) = ∫ s in Ioc t₁ t, k s * x s :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
      rw [← h_neg, MeasureTheory.integral_neg] at h_le
      linarith
    have h1 := hx_eq t ht_T
    have h2 := hx_eq t₁ ht₁_T
    have hxt' : -x t = ∫ s in t₁..t, -g s := by
      rw [intervalIntegral.integral_neg]
      linarith
    linarith
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (hx_cont.mono hsub_10).neg (hk_int.mono_set hsub_10)
    (ae_restrict_of_ae_restrict_of_subset hsub_10 hk_nn) hgron t₀ ⟨ht₁_lt.le, le_rfl⟩
  simp only [Pi.neg_apply, zero_mul] at hres
  linarith

/-- Coordinate projection of a Carathéodory integral solution `IsControlledSolOn`. -/
private lemma isControlledSolOn_coord {p : DimlessParameters} {T : ℝ}
    {X₀ : EuclideanSpace ℝ (Fin 5)} {u : ℝ → ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hX : IsControlledSolOn p T X₀ u X)
    (hint : IntervalIntegrable (fun s ↦ controlledField p (X s) (u s)) volume 0 T)
    (i : Fin 5) {t : ℝ} (ht : t ∈ Icc 0 T) :
    X t i = X₀ i + ∫ s in (0 : ℝ)..t, controlledField p (X s) (u s) i := by
  have h := congrFun (congrArg WithLp.ofLp (hX.2 t ht)) i
  have hproj : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
      (∫ s in (0 : ℝ)..t, controlledField p (X s) (u s)) =
      ∫ s in (0 : ℝ)..t, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
        (controlledField p (X s) (u s)) :=
    (ContinuousLinearMap.intervalIntegral_comp_comm (𝕜 := ℝ)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
      (hint.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)))).symm
  exact h.trans (congrArg (X₀ i + ·) hproj)

/-- **A priori nonnegativity and finite-horizon uniform bound (`Remark 4.1` on `[0, T]`)**:
For any `0 ≤ T`, `X₀ ∈ ℝ⁵_+`, and `u ∈ 𝒰`, every Carathéodory solution `X` of `(4.2)` on `[0, T]`
satisfies `X(t) ∈ ℝ⁵_+` and `X(t) ∈ ODE.boxCube (Fin 5) 0 R_T` for all `t ∈ [0, T]`, where
`R_T = controlledHorizonBound p X₀ u_max T` is independent of `u ∈ 𝒰`. -/
theorem controlledSol_mem_nonnegOrthant_and_boxCube {p : DimlessParameters} (hp : p.IsPositive)
    {u_max T : ℝ} (hu : 0 ≤ u_max) (hT : 0 ≤ T)
    {X₀ : EuclideanSpace ℝ (Fin 5)} (hX0 : X₀ ∈ ODE.nonnegOrthant (Fin 5))
    {u : ℝ → ℝ} (hu_adm : IsAdmissibleControl u_max T u)
    {X : ℝ → EuclideanSpace ℝ (Fin 5)} (hX : IsControlledSolOn p T X₀ u X) :
    (∀ t ∈ Icc 0 T, X t ∈ ODE.nonnegOrthant (Fin 5)) ∧
    (∀ t ∈ Icc 0 T, X t ∈ ODE.boxCube (Fin 5) 0 (controlledHorizonBound p X₀ u_max T)) := by
  have hX_zero : X 0 = X₀ := by
    simpa [intervalIntegral.integral_same] using hX.2 0 ⟨le_rfl, hT⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hX.1).isBounded.exists_norm_le
  set M : ℝ := max M₀ 0 + 1
  have hM : 0 ≤ M := by positivity
  have hlu : -M ≤ M := by linarith
  have hX_boxM : ∀ t ∈ Icc 0 T, X t ∈ ODE.boxCube (Fin 5) (-M) M := by
    intro t ht i
    have hnorm : ‖X t‖ ≤ M :=
      (hM₀ _ ⟨t, ht, rfl⟩).trans (by dsimp [M]; linarith [le_max_left M₀ 0])
    exact abs_le.mp ((PiLp.norm_apply_le (X t) i).trans hnorm)
  obtain ⟨L, _, hcar⟩ := isCaratheodoryLipschitzOn_clampedControlledField (p := p) hM hT hu_adm
  have h_eq_clamped : ∀ s ∈ Icc 0 T,
      controlledField p (X s) (u s) = clampedControlledField p M hM u s (X s) := fun s hs ↦ by
    simp [clampedControlledField, controlledField, ODE.clampCube_eq_self hlu (hX_boxM s hs)]
  have hf_intOn : IntegrableOn (fun s ↦ controlledField p (X s) (u s)) (Icc 0 T) :=
    (hcar.integrableOn_comp hX.1).congr_fun (fun s hs ↦ (h_eq_clamped s hs).symm) measurableSet_Icc
  have hf_ii : IntervalIntegrable (fun s ↦ controlledField p (X s) (u s)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hf_intOn
  have hc (i : Fin 5) : ContinuousOn (fun r ↦ X r i) (Icc 0 T) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).continuous.comp_continuousOn hX.1
  have hf_coord_int (i : Fin 5) :
      IntegrableOn (fun s ↦ controlledField p (X s) (u s) i) (Icc 0 T) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).integrable_comp hf_intOn
  -- 1. Nonnegativity of `D(t) = X t 4`
  have hD_nn : ∀ t ∈ Icc 0 T, 0 ≤ X t 4 := by
    refine nonneg_of_intervalIntegral_gronwall hT (hc 4) (hX_zero ▸ hX0 4) (hf_coord_int 4)
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := p.μ_D * (2 * M + 1)))
      (Eventually.of_forall fun _ ↦ by have := hp.2.2.2.2; positivity)
      (fun t ht ↦ by rw [isControlledSolOn_coord hX hf_ii 4 ht, hX_zero]) ?_
    filter_upwards [hu_adm.2, ae_restrict_mem measurableSet_Icc] with s hsu hs hx4
    rw [controlledField_4]
    have hNv_le : |X s 2 + X s 3 - 1| ≤ 2 * M + 1 := by
      have h2 := hX_boxM s hs 2
      have h3 := hX_boxM s hs 3
      rw [abs_le]; constructor <;> linarith
    have hμD := hp.2.2.2.2.le
    have hprod : (X s 2 + X s 3 - 1) * p.μ_D * (-X s 4) ≤ p.μ_D * (2 * M + 1) * (-X s 4) := by
      have h1 : (X s 2 + X s 3 - 1) * p.μ_D ≤ p.μ_D * (2 * M + 1) := by
        nlinarith [abs_le.mp hNv_le]
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    linarith [hsu.1]
  have hf_coord_ii (i : Fin 5) :
      IntervalIntegrable (fun s ↦ controlledField p (X s) (u s) i) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hf_coord_int i)
  -- 2. Nonnegativity and upper bound of `N_v(t) = X t 2 + X t 3`
  let gNv : ℝ → ℝ := fun s ↦ (1 - X s 4) * (X s 2 + X s 3)
  have hNv_eq : ∀ t ∈ Icc 0 T, X t 2 + X t 3 = (X₀ 2 + X₀ 3) +
      ∫ s in (0 : ℝ)..t, gNv s := by
    intro t ht
    rw [isControlledSolOn_coord hX hf_ii 2 ht, isControlledSolOn_coord hX hf_ii 3 ht]
    have hsum : (X₀ 2 + ∫ s in (0 : ℝ)..t, controlledField p (X s) (u s) 2) +
        (X₀ 3 + ∫ s in (0 : ℝ)..t, controlledField p (X s) (u s) 3) =
        (X₀ 2 + X₀ 3) + ∫ s in (0 : ℝ)..t,
          (controlledField p (X s) (u s) 2 + controlledField p (X s) (u s) 3) := by
      rw [intervalIntegral.integral_add
        ((hf_coord_ii 2).mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)))
        ((hf_coord_ii 3).mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)))]
      ring
    rw [hsum]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [gNv]; simp only [controlledField_2, controlledField_3]; ring
  have hgNv_int : IntegrableOn gNv (Icc 0 T) :=
    ((hf_coord_int 2).add (hf_coord_int 3)).congr_fun
      (fun s _ ↦ by dsimp [gNv]; simp only [controlledField_2, controlledField_3]; ring)
      measurableSet_Icc
  have hNv_nn : ∀ t ∈ Icc 0 T, 0 ≤ X t 2 + X t 3 := by
    refine nonneg_of_intervalIntegral_gronwall hT ((hc 2).add (hc 3))
      (hX_zero ▸ add_nonneg (hX0 2) (hX0 3)) hgNv_int
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M + 1))
      (Eventually.of_forall fun _ ↦ by positivity)
      (fun t ht ↦ by rw [hNv_eq t ht, hX_zero]) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs hNv_le
    dsimp [gNv]
    have h4 := (hX_boxM s hs 4).1
    have hprod : (-(M + 1)) * (-(X s 2 + X s 3)) ≤ (1 - X s 4) * (X s 2 + X s 3) := by
      calc (-(M + 1)) * (-(X s 2 + X s 3)) = (M + 1) * (X s 2 + X s 3) := by ring
        _ ≤ (1 - X s 4) * (X s 2 + X s 3) :=
            mul_le_mul_of_nonpos_right (by linarith) hNv_le
    linarith
  have hNv_le : ∀ t ∈ Icc 0 T, X t 2 + X t 3 ≤ (X₀ 2 + X₀ 3) * Real.exp T := by
    intro t ht
    have hgron : ∀ r ∈ Icc 0 t, X r 2 + X r 3 ≤ (X₀ 2 + X₀ 3) +
        ∫ s in (0 : ℝ)..r, (1 : ℝ) * (X s 2 + X s 3) := by
      intro r hr
      have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
      rw [hNv_eq r hrT]
      gcongr
      refine intervalIntegral.integral_mono_on hr.1
        (((continuousOn_const.sub (hc 4)).mul ((hc 2).add (hc 3))).mono
          (uIcc_subset_Icc ⟨le_rfl, hT⟩ hrT)).intervalIntegrable
        ((continuousOn_const.mul ((hc 2).add (hc 3))).mono
          (uIcc_subset_Icc ⟨le_rfl, hT⟩ hrT)).intervalIntegrable
        fun s hs ↦ ?_
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hrT.2⟩
      nlinarith [hD_nn s hsT, hNv_nn s hsT]
    have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (((hc 2).add (hc 3)).mono (Icc_subset_Icc_right ht.2))
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ zero_le_one) hgron t ⟨ht.1, le_rfl⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hres
    exact hres.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2)
      (add_nonneg (hX0 2) (hX0 3)))
  -- 3. Upper bound on `D(t) = X t 4`
  set Nv_max := (X₀ 2 + X₀ 3) * Real.exp T
  have hNv_max_nn : 0 ≤ Nv_max := mul_nonneg (add_nonneg (hX0 2) (hX0 3)) (Real.exp_nonneg _)
  have hD_le : ∀ t ∈ Icc 0 T, X t 4 ≤ (X₀ 4 + u_max * T) * Real.exp (p.μ_D * Nv_max * T) := by
    intro t ht
    have hu_int : IntegrableOn u (Icc 0 T) :=
      IntegrableOn.of_bound measure_Icc_lt_top hu_adm.1 u_max
        (hu_adm.2.mono fun s hs ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hs.1]; exact hs.2)
    let gD : ℝ → ℝ := fun s ↦ (X s 2 + X s 3 - 1) * p.μ_D * X s 4
    have hgD_cont : ContinuousOn gD (Icc 0 T) :=
      ((((hc 2).add (hc 3)).sub continuousOn_const).mul continuousOn_const).mul (hc 4)
    have hgron : ∀ r ∈ Icc 0 t, X r 4 ≤ (X₀ 4 + u_max * T) +
        ∫ s in (0 : ℝ)..r, (p.μ_D * Nv_max) * X s 4 := by
      intro r hr
      have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
      rw [isControlledSolOn_coord hX hf_ii 4 hrT]
      have hsplit : (∫ s in (0 : ℝ)..r, controlledField p (X s) (u s) 4) =
          (∫ s in (0 : ℝ)..r, gD s) + (∫ s in (0 : ℝ)..r, u s) := by
        rw [← intervalIntegral.integral_add
          (hgD_cont.mono (uIcc_subset_Icc ⟨le_rfl, hT⟩ hrT)).intervalIntegrable
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hu_int
            |>.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hrT)))]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp [gD]; simp only [controlledField_4]
      rw [hsplit]
      have hu_int_le : (∫ s in (0 : ℝ)..r, u s) ≤ u_max * T := by
        have h1 : (∫ s in (0 : ℝ)..r, u s) ≤ ∫ _ in (0 : ℝ)..r, u_max := by
          rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
          refine setIntegral_mono_ae_restrict
            (hu_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hrT.2)))
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
          have hae := ae_restrict_of_ae_restrict_of_subset
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hrT.2)) hu_adm.2
          exact hae.mono fun _ hs ↦ hs.2
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hrT.2 hu)
      have hdrift_le : (∫ s in (0 : ℝ)..r, gD s) ≤
          ∫ s in (0 : ℝ)..r, (p.μ_D * Nv_max) * X s 4 := by
        refine intervalIntegral.integral_mono_on hr.1
          (hgD_cont.mono (uIcc_subset_Icc ⟨le_rfl, hT⟩ hrT)).intervalIntegrable
          ((continuousOn_const.mul (hc 4)).mono
            (uIcc_subset_Icc ⟨le_rfl, hT⟩ hrT)).intervalIntegrable
          fun s hs ↦ ?_
        dsimp [gD]
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hrT.2⟩
        have hNv_s := hNv_le s hsT
        have hμD := hp.2.2.2.2.le
        have h4 := hD_nn s hsT
        exact mul_le_mul_of_nonneg_right (by nlinarith) h4
      linarith
    have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      ((hc 4).mono (Icc_subset_Icc_right ht.2))
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ by have := hp.2.2.2.2; positivity) hgron t ⟨ht.1, le_rfl⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hres
    have hexp : t * (p.μ_D * Nv_max) ≤ p.μ_D * Nv_max * T := by
      calc t * (p.μ_D * Nv_max) = (p.μ_D * Nv_max) * t := mul_comm _ _
        _ ≤ (p.μ_D * Nv_max) * T :=
            mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hp.2.2.2.2.le hNv_max_nn)
    exact hres.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (add_nonneg (hX0 4) (mul_nonneg hu hT)))
  -- 4. Nonnegativity of `S_h, I_h, I_v, S_v`
  have hSh_nn : ∀ t ∈ Icc 0 T, 0 ≤ X t 0 := by
    refine nonneg_of_intervalIntegral_gronwall hT (hc 0) (hX_zero ▸ hX0 0) (hf_coord_int 0)
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := p.μ_h + p.B_h * M))
      (Eventually.of_forall fun _ ↦ by have := hp.1; have := hp.2.2.1; positivity)
      (fun t ht ↦ by rw [isControlledSolOn_coord hX hf_ii 0 ht, hX_zero]) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs hx0
    rw [controlledField_0]
    have h3 := (hX_boxM s hs 3).1
    have hμh := hp.1.le
    have hBh := hp.2.2.1.le
    have h1 : -(p.μ_h * (-X s 0)) ≤ p.μ_h * (1 - X s 0) := by nlinarith
    have h2 : -(p.B_h * M * (-X s 0)) ≤ -(p.B_h * X s 0 * X s 3) := by
      calc -(p.B_h * M * (-X s 0)) = (-p.B_h * X s 0) * (-M) := by ring
        _ ≤ (-p.B_h * X s 0) * X s 3 := mul_le_mul_of_nonneg_left h3 (by nlinarith)
        _ = -(p.B_h * X s 0 * X s 3) := by ring
    calc -((p.μ_h + p.B_h * M) * -X s 0)
      _ = -(p.μ_h * (-X s 0)) + -(p.B_h * M * (-X s 0)) := by ring
      _ ≤ p.μ_h * (1 - X s 0) - p.B_h * X s 0 * X s 3 := by
          rw [sub_eq_add_neg]; exact add_le_add h1 h2
  have hmax_zero_int : ∀ {f g h : ℝ → ℝ}, ContinuousOn f (Icc 0 T) → f 0 ≤ 0 →
      IntegrableOn g (Icc 0 T) → IntegrableOn h (Icc 0 T) →
      (∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ h s) →
      (∀ t ∈ Icc 0 T, f t = f 0 + ∫ s in (0 : ℝ)..t, g s) →
      (∀ᵐ s ∂volume.restrict (Icc 0 T), 0 < f s → g s ≤ h s) →
      ∀ t ∈ Icc 0 T, max (f t) 0 ≤ ∫ s in (0 : ℝ)..t, h s := by
    intro f g h hf_c hf0 hg_i hh_i hh_nn hf_eq hg_ub t₀ ht₀
    have hh_ii : IntervalIntegrable h volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hh_i
    have h_int_nn : ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ T → 0 ≤ ∫ s in a..b, h s := by
      intro a b ha hab hb
      rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_nonneg_of_ae_restrict
        (ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb)) hh_nn)
    rcases le_or_gt (f t₀) 0 with hle | hpos
    · rw [max_eq_right hle]; exact h_int_nn 0 t₀ le_rfl ht₀.1 ht₀.2
    · rw [max_eq_left hpos.le]
      let S : Set ℝ := {s ∈ Icc 0 t₀ | f s ≤ 0}
      have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht₀.1⟩, hf0⟩
      have hS_bdd : BddAbove S := ⟨t₀, fun _ hs ↦ hs.1.2⟩
      have hS_closed : IsClosed S :=
        (hf_c.mono (Icc_subset_Icc_right ht₀.2)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic
      set t₁ : ℝ := sSup S
      have ht₁_mem : t₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have ht₁_lt : t₁ < t₀ := lt_of_le_of_ne ht₁_mem.1.2 fun h_eq ↦ by
        have := ht₁_mem.2; rw [h_eq] at this; linarith
      have h_pos_on : ∀ s ∈ Ioc t₁ t₀, 0 < f s := by
        intro s hs; by_contra hle'; push Not at hle'
        exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨ht₁_mem.1.1.trans hs.1.le, hs.2⟩, hle'⟩) hs.1
      have hf_t₁_ge : 0 ≤ f t₁ := by
        by_contra hneg; push Not at hneg
        have ht₁_T : t₁ ∈ Icc 0 T := ⟨ht₁_mem.1.1, ht₁_mem.1.2.trans ht₀.2⟩
        obtain ⟨δ, hδ, hball⟩ :=
          (nhdsWithin_hasBasis (nhds_basis_Ioo_pos t₁) (Icc 0 T)).eventually_iff.mp
            ((hf_c t₁ ht₁_T).eventually (Iio_mem_nhds hneg))
        set s := t₁ + min ((t₀ - t₁) / 2) (δ / 2)
        have hmin_pos : 0 < min ((t₀ - t₁) / 2) (δ / 2) := lt_min (by linarith) (by linarith)
        have hs_gt : t₁ < s := by dsimp [s]; linarith
        have hs_lt : s < t₀ := by dsimp [s]; linarith [min_le_left ((t₀ - t₁) / 2) (δ / 2)]
        have hs_T : s ∈ Icc 0 T := ⟨ht₁_mem.1.1.trans hs_gt.le, hs_lt.le.trans ht₀.2⟩
        have hs_Ioo : s ∈ Ioo (t₁ - δ) (t₁ + δ) := by
          dsimp [s]; exact ⟨by linarith, by linarith [min_le_right ((t₀ - t₁) / 2) (δ / 2)]⟩
        exact not_lt_of_ge (hball ⟨hs_Ioo, hs_T⟩).le (h_pos_on s ⟨hs_gt, hs_lt.le⟩)
      have hf_t₁_zero : f t₁ = 0 := le_antisymm ht₁_mem.2 hf_t₁_ge
      have hg_ii : IntervalIntegrable g volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hg_i
      have ht₁_T : t₁ ∈ Icc 0 T := ⟨ht₁_mem.1.1, ht₁_mem.1.2.trans ht₀.2⟩
      have hsplit_g := intervalIntegral.integral_add_adjacent_intervals
        (hg_ii.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht₁_T)))
        (hg_ii.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ht₁_T) (Icc_subset_uIcc ht₀)))
      have hft : f t₀ = ∫ s in t₁..t₀, g s := by
        have h1 := hf_eq t₀ ht₀; have h2 := hf_eq t₁ ht₁_T; linarith
      have hint_le : (∫ s in t₁..t₀, g s) ≤ ∫ s in t₁..t₀, h s := by
        rw [intervalIntegral.integral_of_le ht₁_lt.le, intervalIntegral.integral_of_le ht₁_lt.le]
        refine setIntegral_mono_ae_restrict
          ((hg_i.mono_set (Icc_subset_Icc ht₁_T.1 ht₀.2)).mono_set Ioc_subset_Icc_self)
          ((hh_i.mono_set (Icc_subset_Icc ht₁_T.1 ht₀.2)).mono_set Ioc_subset_Icc_self) ?_
        have hae := ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₁_T.1 ht₀.2)) hg_ub
        exact (hae.and (ae_restrict_mem measurableSet_Ioc)).mono fun s ⟨hs, hIoc⟩ ↦
          hs (h_pos_on s hIoc)
      have hsplit_h := intervalIntegral.integral_add_adjacent_intervals
        (hh_ii.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht₁_T)))
        (hh_ii.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ht₁_T) (Icc_subset_uIcc ht₀)))
      have h0_t₁ : 0 ≤ ∫ s in (0 : ℝ)..t₁, h s := h_int_nn 0 t₁ le_rfl ht₁_mem.1.1 ht₁_T.2
      linarith
  have hIh_Iv_nn : ∀ t ∈ Icc 0 T, 0 ≤ X t 1 ∧ 0 ≤ X t 3 := by
    let K_inf : ℝ := max (p.B_h * M) (p.B_v * (2 * M))
    have hK_nn : 0 ≤ K_inf := le_max_of_le_left (mul_nonneg hp.2.2.1.le hM)
    let w : ℝ → ℝ := fun r ↦ max (-X r 1) 0 + max (-X r 3) 0
    have hw_cont : ContinuousOn w (Icc 0 T) :=
      ((hc 1).neg.sup continuousOn_const).add ((hc 3).neg.sup continuousOn_const)
    have hIh_bound : ∀ t ∈ Icc 0 T,
        max (-X t 1) 0 ≤ ∫ s in (0 : ℝ)..t, K_inf * max (-X s 3) 0 := by
      refine hmax_zero_int (hc 1).neg (by rw [hX_zero]; linarith [hX0 1])
        (hf_coord_int 1).neg
        (continuousOn_const.mul ((hc 3).neg.sup continuousOn_const)).integrableOn_Icc
        (Eventually.of_forall fun _ ↦ mul_nonneg hK_nn (le_max_right _ _))
        (fun t ht ↦ by
          rw [isControlledSolOn_coord hX hf_ii 1 ht, hX_zero]
          simp only [Pi.neg_apply, intervalIntegral.integral_neg]; ring)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs hneg
      simp only [Pi.neg_apply, controlledField_1]
      have h0 := hSh_nn s hs
      have h0M := (hX_boxM s hs 0).2
      have hBh := hp.2.2.1.le
      have hgm := hp.gamma_add_mu_h_pos.le
      have h3_le : -X s 3 ≤ max (-X s 3) 0 := le_max_left _ _
      have h1_nonpos : (p.γ + p.μ_h) * X s 1 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hgm (by linarith)
      have hprod1 : -(p.B_h * X s 0 * X s 3) ≤ p.B_h * M * max (-X s 3) 0 := by
        calc -(p.B_h * X s 0 * X s 3) = (p.B_h * X s 0) * (-X s 3) := by ring
          _ ≤ (p.B_h * X s 0) * max (-X s 3) 0 :=
              mul_le_mul_of_nonneg_left h3_le (mul_nonneg hBh h0)
          _ ≤ (p.B_h * M) * max (-X s 3) 0 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0M hBh) (le_max_right _ _)
      have hprod2 : p.B_h * M * max (-X s 3) 0 ≤ K_inf * max (-X s 3) 0 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_right _ _)
      calc -(p.B_h * X s 0 * X s 3 - (p.γ + p.μ_h) * X s 1)
        _ = -(p.B_h * X s 0 * X s 3) + (p.γ + p.μ_h) * X s 1 := by ring
        _ ≤ K_inf * max (-X s 3) 0 + 0 := add_le_add (hprod1.trans hprod2) h1_nonpos
        _ = K_inf * max (-X s 3) 0 := add_zero _
    have hIv_bound : ∀ t ∈ Icc 0 T,
        max (-X t 3) 0 ≤ ∫ s in (0 : ℝ)..t, K_inf * max (-X s 1) 0 := by
      refine hmax_zero_int (hc 3).neg (by rw [hX_zero]; linarith [hX0 3])
        (hf_coord_int 3).neg
        (continuousOn_const.mul ((hc 1).neg.sup continuousOn_const)).integrableOn_Icc
        (Eventually.of_forall fun _ ↦ mul_nonneg hK_nn (le_max_right _ _))
        (fun t ht ↦ by
          rw [isControlledSolOn_coord hX hf_ii 3 ht, hX_zero]
          simp only [Pi.neg_apply, intervalIntegral.integral_neg]; ring)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs hneg
      simp only [Pi.neg_apply, controlledField_3]
      have h4 := hD_nn s hs
      have hNv := hNv_nn s hs
      have h3M := (hX_boxM s hs 3).1
      have h2M := (hX_boxM s hs 2).2
      have hBv := hp.2.2.2.1.le
      have h1_le : -X s 1 ≤ max (-X s 1) 0 := le_max_left _ _
      have h43 : X s 4 * X s 3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h4 (by linarith)
      have hprod1 : -(p.B_v * X s 2 * X s 1) ≤ p.B_v * (2 * M) * max (-X s 1) 0 := by
        calc -(p.B_v * X s 2 * X s 1) = (p.B_v * X s 2) * (-X s 1) := by ring
          _ ≤ (p.B_v * X s 2) * max (-X s 1) 0 :=
              mul_le_mul_of_nonneg_left h1_le (mul_nonneg hBv (by linarith))
          _ ≤ (p.B_v * (2 * M)) * max (-X s 1) 0 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hBv)
                (le_max_right _ _)
      have hprod2 : p.B_v * (2 * M) * max (-X s 1) 0 ≤ K_inf * max (-X s 1) 0 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (le_max_right _ _)
      calc -(p.B_v * X s 2 * X s 1 - X s 4 * X s 3)
        _ = -(p.B_v * X s 2 * X s 1) + X s 4 * X s 3 := by ring
        _ ≤ K_inf * max (-X s 1) 0 + 0 := add_le_add (hprod1.trans hprod2) h43
        _ = K_inf * max (-X s 1) 0 := add_zero _
    have hw_gron : ∀ t ∈ Icc 0 T, w t ≤ 0 + ∫ s in (0 : ℝ)..t, K_inf * w s := by
      intro t ht
      have h1 := hIh_bound t ht
      have h2 := hIv_bound t ht
      have hi1 : IntervalIntegrable (fun s ↦ K_inf * max (-X s 3) 0) volume 0 t :=
        ((continuousOn_const.mul ((hc 3).neg.sup continuousOn_const)).mono
          (uIcc_subset_Icc ⟨le_rfl, hT⟩ ht)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun s ↦ K_inf * max (-X s 1) 0) volume 0 t :=
        ((continuousOn_const.mul ((hc 1).neg.sup continuousOn_const)).mono
          (uIcc_subset_Icc ⟨le_rfl, hT⟩ ht)).intervalIntegrable
      have hsum_int : (∫ s in (0 : ℝ)..t, K_inf * max (-X s 3) 0) +
          (∫ s in (0 : ℝ)..t, K_inf * max (-X s 1) 0) = ∫ s in (0 : ℝ)..t, K_inf * w s := by
        rw [← intervalIntegral.integral_add hi1 hi2]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp [w]; ring
      dsimp [w]; linarith
    have hw_le := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hw_cont
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hK_nn) hw_gron
    intro t ht
    have hwt := hw_le t ht
    simp only [zero_mul] at hwt
    dsimp [w] at hwt
    have hm1 := le_max_left (-X t 1) 0
    have hm1' := le_max_right (-X t 1) 0
    have hm3 := le_max_left (-X t 3) 0
    have hm3' := le_max_right (-X t 3) 0
    exact ⟨by linarith, by linarith⟩
  have hSv_nn : ∀ t ∈ Icc 0 T, 0 ≤ X t 2 := by
    refine nonneg_of_intervalIntegral_gronwall hT (hc 2) (hX_zero ▸ hX0 2) (hf_coord_int 2)
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := 1 + p.B_v * M + M))
      (Eventually.of_forall fun _ ↦ by have := hp.2.2.2.1; positivity)
      (fun t ht ↦ by rw [isControlledSolOn_coord hX hf_ii 2 ht, hX_zero]) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs hx2
    rw [controlledField_2]
    have h1 := (hX_boxM s hs 1).1
    have h4 := (hX_boxM s hs 4).1
    have h3 := (hIh_Iv_nn s hs).2
    have hBv := hp.2.2.2.1.le
    have hp1 : (-p.B_v * X s 2) * (-M) ≤ (-p.B_v * X s 2) * X s 1 :=
      mul_le_mul_of_nonneg_left h1 (by nlinarith)
    have hp4 : (-X s 2) * (-M) ≤ (-X s 2) * X s 4 :=
      mul_le_mul_of_nonneg_left h4 (by linarith)
    linarith
  -- 5. Upper bound `S_h(t) + I_h(t) ≤ max 1 (S_h(0) + I_h(0))`
  have hH_le : ∀ t ∈ Icc 0 T, X t 0 + X t 1 ≤ max 1 (X₀ 0 + X₀ 1) := by
    set H₀ := max 1 (X₀ 0 + X₀ 1)
    let gH : ℝ → ℝ := fun s ↦ p.μ_h * (1 - (X s 0 + X s 1)) - p.γ * X s 1
    have hgH_cont : ContinuousOn gH (Icc 0 T) :=
      (continuousOn_const.mul (continuousOn_const.sub ((hc 0).add (hc 1)))).sub
        (continuousOn_const.mul (hc 1))
    have hH_eq : ∀ t ∈ Icc 0 T, (X t 0 + X t 1 - H₀) = (X₀ 0 + X₀ 1 - H₀) +
        ∫ s in (0 : ℝ)..t, gH s := by
      intro t ht
      rw [isControlledSolOn_coord hX hf_ii 0 ht, isControlledSolOn_coord hX hf_ii 1 ht]
      have hsum : (X₀ 0 + ∫ s in (0 : ℝ)..t, controlledField p (X s) (u s) 0) +
          (X₀ 1 + ∫ s in (0 : ℝ)..t, controlledField p (X s) (u s) 1) - H₀ =
          (X₀ 0 + X₀ 1 - H₀) + ∫ s in (0 : ℝ)..t,
            (controlledField p (X s) (u s) 0 + controlledField p (X s) (u s) 1) := by
        rw [intervalIntegral.integral_add
          ((hf_coord_ii 0).mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)))
          ((hf_coord_ii 1).mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)))]
        ring
      rw [hsum]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp [gH]; simp only [controlledField_0, controlledField_1]; ring
    have hsub_le : ∀ t ∈ Icc 0 T, max (X t 0 + X t 1 - H₀) 0 ≤ ∫ s in (0 : ℝ)..t, (0 : ℝ) := by
      refine hmax_zero_int (((hc 0).add (hc 1)).sub continuousOn_const)
        (by rw [hX_zero]; linarith [le_max_right (1 : ℝ) (X₀ 0 + X₀ 1)])
        hgH_cont.integrableOn_Icc
        integrableOn_zero (Eventually.of_forall fun _ ↦ le_rfl)
        (fun t ht ↦ by rw [hH_eq t ht, hX_zero]) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs hpos
      dsimp [gH]
      have h1_nn := (hIh_Iv_nn s hs).1
      have hH_gt : 1 < X s 0 + X s 1 := by
        have := le_max_left (1 : ℝ) (X₀ 0 + X₀ 1); linarith
      have hμh := hp.1.le
      have hγ := hp.2.1
      nlinarith
    intro t ht
    have h1 := hsub_le t ht
    rw [intervalIntegral.integral_zero] at h1
    linarith [le_max_left (X t 0 + X t 1 - H₀) 0]
  refine ⟨fun t ht i ↦ ?_, fun t ht i ↦ ?_⟩
  · fin_cases i
    · exact hSh_nn t ht
    · exact (hIh_Iv_nn t ht).1
    · exact hSv_nn t ht
    · exact (hIh_Iv_nn t ht).2
    · exact hD_nn t ht
  · have hnn : ∀ j : Fin 5, 0 ≤ X t j := by
      intro j; fin_cases j
      · exact hSh_nn t ht
      · exact (hIh_Iv_nn t ht).1
      · exact hSv_nn t ht
      · exact (hIh_Iv_nn t ht).2
      · exact hD_nn t ht
    refine ⟨hnn i, ?_⟩
    dsimp [controlledHorizonBound]
    set H₀ := max 1 (X₀ 0 + X₀ 1)
    set D_max := (X₀ 4 + u_max * T) * Real.exp (p.μ_D * Nv_max * T)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have := hH_le t ht; have := hnn 1
      linarith [le_max_left H₀ (max Nv_max D_max)]
    · have := hH_le t ht; have := hnn 0
      linarith [le_max_left H₀ (max Nv_max D_max)]
    · have := hNv_le t ht; have := hnn 3
      linarith [le_max_left Nv_max D_max, le_max_right H₀ (max Nv_max D_max)]
    · have := hNv_le t ht; have := hnn 2
      linarith [le_max_left Nv_max D_max, le_max_right H₀ (max Nv_max D_max)]
    · have := hD_le t ht
      linarith [le_max_right Nv_max D_max, le_max_right H₀ (max Nv_max D_max)]

private lemma controlledHorizonBound_mono_T {p : DimlessParameters} (hp : p.IsPositive)
    {X₀ : EuclideanSpace ℝ (Fin 5)} (hX0 : X₀ ∈ ODE.nonnegOrthant (Fin 5))
    {u_max t₁ T : ℝ} (hu : 0 ≤ u_max) (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) :
    controlledHorizonBound p X₀ u_max t₁ ≤ controlledHorizonBound p X₀ u_max T := by
  dsimp [controlledHorizonBound]
  have hNv0 : 0 ≤ X₀ 2 + X₀ 3 := add_nonneg (hX0 2) (hX0 3)
  have hNv_le : (X₀ 2 + X₀ 3) * Real.exp t₁ ≤ (X₀ 2 + X₀ 3) * Real.exp T :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht₁T) hNv0
  have hμD := hp.2.2.2.2.le
  have hD_le : (X₀ 4 + u_max * t₁) * Real.exp (p.μ_D * ((X₀ 2 + X₀ 3) * Real.exp t₁) * t₁) ≤
      (X₀ 4 + u_max * T) * Real.exp (p.μ_D * ((X₀ 2 + X₀ 3) * Real.exp T) * T) := by
    refine mul_le_mul (by nlinarith [hX0 4]) (Real.exp_le_exp.mpr ?_)
      (Real.exp_nonneg _) (add_nonneg (hX0 4) (mul_nonneg hu (ht₁.trans ht₁T)))
    have h1 : p.μ_D * ((X₀ 2 + X₀ 3) * Real.exp t₁) ≤ p.μ_D * ((X₀ 2 + X₀ 3) * Real.exp T) :=
      mul_le_mul_of_nonneg_left hNv_le hμD
    exact mul_le_mul h1 ht₁T ht₁ (mul_nonneg hμD (mul_nonneg hNv0 (Real.exp_nonneg _)))
  gcongr

/-- **Finite-horizon existence and uniqueness of controlled Carathéodory solutions**:
For any `0 ≤ T`, `X₀ ∈ ℝ⁵_+`, and `u ∈ 𝒰`, there exists a unique continuous Carathéodory solution
`X` of `(4.2)` on `[0, T]` with `X(0) = X₀`. -/
theorem existsUnique_controlledSolOn {p : DimlessParameters} (hp : p.IsPositive)
    {u_max T : ℝ} (hu : 0 ≤ u_max) (hT : 0 ≤ T)
    {X₀ : EuclideanSpace ℝ (Fin 5)} (hX0 : X₀ ∈ ODE.nonnegOrthant (Fin 5))
    {u : ℝ → ℝ} (hu_adm : IsAdmissibleControl u_max T u) :
    ∃ X : ℝ → EuclideanSpace ℝ (Fin 5),
      IsControlledSolOn p T X₀ u X ∧
      ∀ Y : ℝ → EuclideanSpace ℝ (Fin 5), IsControlledSolOn p T X₀ u Y → EqOn Y X (Icc 0 T) := by
  set M : ℝ := controlledHorizonBound p X₀ u_max T + 1
  have hM : 0 < M := by linarith [controlledHorizonBound_pos hp hX0 hu hT]
  have hlu : -M ≤ M := by linarith
  obtain ⟨L, _, hcar⟩ :=
    isCaratheodoryLipschitzOn_clampedControlledField (p := p) hM.le hT hu_adm
  set X : ℝ → EuclideanSpace ℝ (Fin 5) := hcar.forwardSol X₀
  have hX_cont : ContinuousOn X (Icc 0 T) := hcar.continuousOn_forwardSol X₀
  have hX0_box : X₀ ∈ ODE.boxCube (Fin 5) 0 (M - 1) := by
    intro i
    refine ⟨hX0 i, ?_⟩
    set H₀ := max 1 (X₀ 0 + X₀ 1)
    set Nv_max := (X₀ 2 + X₀ 3) * Real.exp T
    set D_max := (X₀ 4 + u_max * T) * Real.exp (p.μ_D * Nv_max * T)
    have hM_eq : M - 1 = max H₀ (max Nv_max D_max) + 1 := by
      dsimp [M, controlledHorizonBound, H₀, Nv_max, D_max]; ring
    rw [hM_eq]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have := hX0 1
      linarith [le_max_right (1 : ℝ) (X₀ 0 + X₀ 1), le_max_left H₀ (max Nv_max D_max)]
    · have := hX0 0
      linarith [le_max_right (1 : ℝ) (X₀ 0 + X₀ 1), le_max_left H₀ (max Nv_max D_max)]
    · have := hX0 3
      have hNv_le : X₀ 2 + X₀ 3 ≤ Nv_max := by
        simpa [Nv_max] using mul_le_mul_of_nonneg_left (Real.one_le_exp hT)
          (add_nonneg (hX0 2) (hX0 3))
      linarith [le_max_left Nv_max D_max, le_max_right H₀ (max Nv_max D_max)]
    · have := hX0 2
      have hNv_le : X₀ 2 + X₀ 3 ≤ Nv_max := by
        simpa [Nv_max] using mul_le_mul_of_nonneg_left (Real.one_le_exp hT)
          (add_nonneg (hX0 2) (hX0 3))
      linarith [le_max_left Nv_max D_max, le_max_right H₀ (max Nv_max D_max)]
    · have := hX0 4; have := hp.2.2.2.2
      have hexp1 : 1 ≤ Real.exp (p.μ_D * Nv_max * T) :=
        Real.one_le_exp (by have := hX0 2; have := hX0 3; positivity)
      have hD_le : X₀ 4 ≤ D_max := by
        have h1 : (X₀ 4 + u_max * T) * 1 ≤ D_max :=
          mul_le_mul_of_nonneg_left hexp1 (add_nonneg (hX0 4) (mul_nonneg hu hT))
        nlinarith
      linarith [le_max_right Nv_max D_max, le_max_right H₀ (max Nv_max D_max)]
  have hX_in_box : ∀ t ∈ Icc 0 T, X t ∈ ODE.boxCube (Fin 5) (-M) M := by
    by_contra hall; push Not at hall
    obtain ⟨t₀, ht₀, hnot⟩ := hall
    let S : Set ℝ := {s ∈ Icc 0 t₀ | ∀ r ∈ Icc 0 s, X r ∈ ODE.boxCube (Fin 5) (-M) M}
    have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht₀.1⟩, fun r hr ↦ by
      have hr0 : r = 0 := le_antisymm hr.2 hr.1
      rw [hr0]; dsimp [X]; rw [hcar.forwardSol_initial]
      intro i; exact ⟨by linarith [(hX0_box i).1], by linarith [(hX0_box i).2]⟩⟩
    have hS_bdd : BddAbove S := ⟨t₀, fun _ hs ↦ hs.1.2⟩
    have hS_closed : IsClosed S := by
      rw [isClosed_iff_nhds]
      intro s hs
      have hs_Icc : s ∈ Icc 0 t₀ :=
        isClosed_Icc.closure_subset (mem_closure_iff_nhds.mpr fun U hU ↦
          let ⟨y, hyU, hyS⟩ := hs U hU; ⟨y, hyU, hyS.1⟩)
      refine ⟨hs_Icc, fun r hr i ↦ ?_⟩
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · have hc_i : ContinuousOn (fun x ↦ X x i) (Icc 0 t₀) :=
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).continuous.comp_continuousOn
            (hX_cont.mono (Icc_subset_Icc_right ht₀.2))
        have hcl : r ∈ closure {y ∈ Icc 0 t₀ | -M ≤ X y i ∧ X y i ≤ M} :=
          mem_closure_iff_nhds.mpr fun U hU ↦
            let ⟨y, hyU, hyS⟩ := hs U hU
            ⟨y, hyU, hyS.1, hyS.2 y ⟨hyS.1.1, le_rfl⟩ i⟩
        have hset_cl : IsClosed {y ∈ Icc 0 t₀ | -M ≤ X y i ∧ X y i ≤ M} := by
          have heq : {y ∈ Icc 0 t₀ | -M ≤ X y i ∧ X y i ≤ M} =
              ((Icc 0 t₀) ∩ (fun x ↦ X x i) ⁻¹' Ici (-M)) ∩
                ((Icc 0 t₀) ∩ (fun x ↦ X x i) ⁻¹' Iic M) := by
            ext y
            exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h1, h3⟩, fun ⟨⟨h1, h2⟩, _, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
          rw [heq]
          exact (hc_i.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).inter
            (hc_i.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
        exact (hset_cl.closure_subset hcl).2
      · obtain ⟨y, hyIoo, hyS⟩ := hs (Ioo (r - 1) (s + 1) ∩ Ioi r)
          (inter_mem (Ioo_mem_nhds (by linarith) (by linarith)) (Ioi_mem_nhds hlt))
        exact hyS.2 r ⟨hr.1, hyIoo.2.le⟩ i
    set t₁ : ℝ := sSup S
    have ht₁_mem : t₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₁_lt : t₁ < t₀ := lt_of_le_of_ne ht₁_mem.1.2 fun h_eq ↦
      hnot (h_eq ▸ ht₁_mem.2 t₁ ⟨ht₁_mem.1.1, le_rfl⟩)
    have ht₁_T : t₁ ∈ Icc 0 T := ⟨ht₁_mem.1.1, ht₁_mem.1.2.trans ht₀.2⟩
    have hu_adm_t₁ : IsAdmissibleControl u_max t₁ u :=
      ⟨hu_adm.1.mono_set (Icc_subset_Icc_right ht₁_T.2),
       ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht₁_T.2) hu_adm.2⟩
    have hX_sol_t₁ : IsControlledSolOn p t₁ X₀ u X := by
      refine ⟨hX_cont.mono (Icc_subset_Icc_right ht₁_T.2), fun t ht ↦ ?_⟩
      have hfwd := hcar.forwardSol_eq_add_intervalIntegral X₀ t ⟨ht.1, ht.2.trans ht₁_T.2⟩
      change X t = _ at hfwd
      rw [hfwd]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      have hs_box : hcar.forwardSol X₀ s ∈ ODE.boxCube (Fin 5) (-M) M :=
        ht₁_mem.2 s ⟨hs.1, hs.2.trans ht.2⟩
      simp [clampedControlledField, controlledField, ODE.clampCube_eq_self hlu hs_box]; rfl
    have hX_t₁_bnd :=
      (controlledSol_mem_nonnegOrthant_and_boxCube hp hu ht₁_T.1 hX0 hu_adm_t₁ hX_sol_t₁).2 t₁
        ⟨ht₁_T.1, le_rfl⟩
    have hM_t₁ : controlledHorizonBound p X₀ u_max t₁ ≤ controlledHorizonBound p X₀ u_max T :=
      controlledHorizonBound_mono_T hp hX0 hu ht₁_T.1 ht₁_T.2
    have hX_t₁_strict : ∀ i : Fin 5, -M < X t₁ i ∧ X t₁ i < M := by
      intro i
      have hi := hX_t₁_bnd i
      have hi_lt : X t₁ i < M := by
        calc X t₁ i ≤ controlledHorizonBound p X₀ u_max t₁ := hi.2
          _ ≤ controlledHorizonBound p X₀ u_max T := hM_t₁
          _ < M := by dsimp [M]; linarith
      exact ⟨by linarith [hi.1], hi_lt⟩
    have hnhds : ∀ᶠ s in 𝓝[Icc 0 T] t₁, X s ∈ ODE.boxCube (Fin 5) (-M) M := by
      have hall_i : ∀ i : Fin 5, ∀ᶠ s in 𝓝[Icc 0 T] t₁, -M < X s i ∧ X s i < M := fun i ↦
        ((EuclideanSpace.proj i :
          EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).continuous.continuousAt.comp_continuousWithinAt
          (hX_cont t₁ ht₁_T)).eventually (Ioo_mem_nhds (hX_t₁_strict i).1 (hX_t₁_strict i).2)
      filter_upwards [eventually_all.mpr hall_i] with s hs i
      exact ⟨(hs i).1.le, (hs i).2.le⟩
    obtain ⟨δ, hδ, hball⟩ :=
      (nhdsWithin_hasBasis (nhds_basis_Ioo_pos t₁) (Icc 0 T)).eventually_iff.mp hnhds
    set s := t₁ + min ((t₀ - t₁) / 2) (δ / 2)
    have hmin_pos : 0 < min ((t₀ - t₁) / 2) (δ / 2) := lt_min (by linarith) (by linarith)
    have hs_gt : t₁ < s := by dsimp [s]; linarith
    have hs_lt : s < t₀ := by dsimp [s]; linarith [min_le_left ((t₀ - t₁) / 2) (δ / 2)]
    have hsS : s ∈ S := by
      refine ⟨⟨ht₁_T.1.trans hs_gt.le, hs_lt.le⟩, fun r hr ↦ ?_⟩
      rcases le_or_gt r t₁ with hle | hgt
      · exact ht₁_mem.2 r ⟨hr.1, hle⟩
      · have hr_T : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans (hs_lt.le.trans ht₀.2)⟩
        have hr_Ioo : r ∈ Ioo (t₁ - δ) (t₁ + δ) := by
          have : r - t₁ ≤ s - t₁ := by linarith [hr.2]
          dsimp [s] at this
          exact ⟨by linarith, by linarith [min_le_right ((t₀ - t₁) / 2) (δ / 2)]⟩
        exact hball ⟨hr_Ioo, hr_T⟩
    exact not_lt_of_ge (le_csSup hS_bdd hsS) hs_gt
  have hX_sol : IsControlledSolOn p T X₀ u X := by
    refine ⟨hX_cont, fun t ht ↦ ?_⟩
    have hfwd := hcar.forwardSol_eq_add_intervalIntegral X₀ t ht
    change X t = _ at hfwd
    rw [hfwd]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hs_box : hcar.forwardSol X₀ s ∈ ODE.boxCube (Fin 5) (-M) M :=
      hX_in_box s ⟨hs.1, hs.2.trans ht.2⟩
    simp [clampedControlledField, controlledField, ODE.clampCube_eq_self hlu hs_box]; rfl
  refine ⟨X, hX_sol, fun Y hY ↦ ?_⟩
  have hY_box := (controlledSol_mem_nonnegOrthant_and_boxCube hp hu hT hX0 hu_adm hY).2
  refine hcar.eqOn_forwardSol_of_eq_add_intervalIntegral hY.1 fun t ht ↦ ?_
  rw [hY.2 t ht]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  have hs_box : Y s ∈ ODE.boxCube (Fin 5) (-M) M := fun i ↦
    ⟨by linarith [(hY_box s ⟨hs.1, hs.2.trans ht.2⟩ i).1],
     by linarith [(hY_box s ⟨hs.1, hs.2.trans ht.2⟩ i).2]⟩
  simp [clampedControlledField, controlledField, ODE.clampCube_eq_self hlu hs_box]

/-- **Erratum #3 / Remark 4.1 on `[0, ∞)`**:
While controlled solutions are uniformly bounded on every finite horizon `[0, T]`
(`controlledSol_mem_nonnegOrthant_and_boxCube`), Remark 4.1's assertion that solutions remain
bounded for all `t ≥ 0` fails on `[0, ∞)`: with the admissible predator-free control `u ≡ 0` and
`X₀ = (1, 0, 1, 0, 0) ∈ ℝ⁵_+`, the exact global controlled trajectory
`X(t) = (1, 0, e^t, 0, 0)` grows exponentially without bound as `t → ∞`. -/
theorem remark_4_1_unbounded_on_Ici {p : DimlessParameters} (hp : p.IsPositive)
    {u_max T : ℝ} (hu : 0 ≤ u_max) :
    ∃ (X₀ : EuclideanSpace ℝ (Fin 5)) (u : ℝ → ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 5)),
      X₀ ∈ ODE.nonnegOrthant (Fin 5) ∧
      IsAdmissibleControl u_max T u ∧
      (∀ t ∈ Ici 0, X t = X₀ + ∫ s in (0 : ℝ)..t, controlledField p (X s) (u s)) ∧
      ∀ B : ℝ, ∃ t ∈ Ici 0, B < ‖X t‖ := by
  let X₀ : EuclideanSpace ℝ (Fin 5) := vec5 1 0 1 0 0
  have hX0 : X₀ ∈ ODE.nonnegOrthant (Fin 5) := fun i ↦ by
    fin_cases i <;> (dsimp only [X₀]; simp)
  obtain ⟨X, hX_ode, _, _, hX_unbdd⟩ :=
    erratum1_unbounded_predator_free_trajectory hp hX0
      (by dsimp only [X₀]; simp) (by dsimp only [X₀]; simp)
  refine ⟨X₀, fun _ ↦ 0, X, hX0, isAdmissibleControl_zero hu T, fun t ht ↦ ?_, hX_unbdd⟩
  have hcongr : ∀ s ∈ uIcc (0 : ℝ) t,
      controlledField p (X s) 0 = dimlessField p (X s) := fun s _ ↦ by
    simp [controlledField]
  rw [intervalIntegral.integral_congr hcongr]
  have hcont : ContinuousOn X (Icc 0 t) := hX_ode.continuousOn.mono Icc_subset_Ici_self
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt X (dimlessField p (X s)) s := fun s hs ↦
    (hX_ode.hasDerivWithinAt hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
  have hint : IntervalIntegrable (fun s ↦ dimlessField p (X s)) volume 0 t :=
    (((contDiff_dimlessField p).continuous).comp_continuousOn hcont).intervalIntegrable_of_Icc ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hderiv hint,
    hX_ode.apply_zero, add_sub_cancel]

end FiniteHorizonBounds

end Papers.arxiv_2602_06178

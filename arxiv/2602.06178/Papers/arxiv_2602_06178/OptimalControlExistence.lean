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

public import Papers.arxiv_2602_06178.ControlExistence
public import PaperLib.Optimization.Control.TrajectoryCompactness

/-!
# Existence of an Optimal Control (Proposition 4.2)

Formalizes Proposition 4.2 (`\label{pr: exist_optimo}`) of Rocio Balderrama, Ignacio Ceresa
Dussel, and Constanza Sanchez de la Vega (*Optimal Control Strategies for Epidemic Dynamics:
Integrating SIR-SI and Lotka--Volterra Models*, `arXiv:2602.06178`, `arXiv math.OC (2026)`):

- **Augmented 6D control-affine epigraph lift**:
  Adjoining the running cost state `y₅(t) = ∫₀ᵗ (c u(s)² + q u(s) + r I_h(s)) ds` and relaxing
  the quadratic control term via the compact convex epigraph
  `U = {(v₀, v₁) ∈ ℝ² | 0 ≤ v₀ ≤ u_max, v₀² ≤ v₁ ≤ u_max²}` embeds the Bolza problem
  `(4.1)–(4.3)` into a 6D control-affine system on `EuclideanSpace ℝ (Fin 6)`.
- **Proposition 4.2 (`\label{pr: exist_optimo}`, `exists_optimal_control`)**:
  For every positive parameter set `p`, valid weight tuple `(c, q, r, a, u_max)`, finite horizon
  `T > 0`, and initial state `X₀ ∈ ℝ⁵_+`, there exists an admissible control `u* ∈ 𝒰` and its
  associated controlled trajectory `X*` maximizing `J(u)` over all admissible pairs `(u, X)`.

## Source correspondence

- `SIRSILV.tex` (compiled lines 571--586):
  - Proposition `pr: exist_optimo`: `exists_optimal_control`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2602_06178

/-! ## 1. Augmented 6D State Space and Epigraph Control Set -/

section AugmentedSystem

/-- Projection of the augmented 6D state `Y = (S_h, I_h, S_v, I_v, D, y₅)` onto `ℝ⁵`. -/
noncomputable def proj5 (Y : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 5) :=
  vec5 (Y 0) (Y 1) (Y 2) (Y 3) (Y 4)

@[simp] lemma proj5_0 (Y : EuclideanSpace ℝ (Fin 6)) : proj5 Y 0 = Y 0 := rfl
@[simp] lemma proj5_1 (Y : EuclideanSpace ℝ (Fin 6)) : proj5 Y 1 = Y 1 := rfl
@[simp] lemma proj5_2 (Y : EuclideanSpace ℝ (Fin 6)) : proj5 Y 2 = Y 2 := rfl
@[simp] lemma proj5_3 (Y : EuclideanSpace ℝ (Fin 6)) : proj5 Y 3 = Y 3 := rfl
@[simp] lemma proj5_4 (Y : EuclideanSpace ℝ (Fin 6)) : proj5 Y 4 = Y 4 := rfl

@[simp] lemma proj5_vec6 (x₀ x₁ x₂ x₃ x₄ x₅ : ℝ) :
    proj5 (vec6 x₀ x₁ x₂ x₃ x₄ x₅) = vec5 x₀ x₁ x₂ x₃ x₄ := rfl

/-- Augmented 6D initial state `(X₀, 0)`. -/
noncomputable def augInit (X₀ : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 6) :=
  vec6 (X₀ 0) (X₀ 1) (X₀ 2) (X₀ 3) (X₀ 4) 0

@[simp] lemma proj5_augInit (X₀ : EuclideanSpace ℝ (Fin 5)) : proj5 (augInit X₀) = X₀ := by
  ext i; fin_cases i <;> rfl

@[simp] lemma augInit_0 (X₀ : EuclideanSpace ℝ (Fin 5)) : augInit X₀ 0 = X₀ 0 := rfl
@[simp] lemma augInit_1 (X₀ : EuclideanSpace ℝ (Fin 5)) : augInit X₀ 1 = X₀ 1 := rfl
@[simp] lemma augInit_2 (X₀ : EuclideanSpace ℝ (Fin 5)) : augInit X₀ 2 = X₀ 2 := rfl
@[simp] lemma augInit_3 (X₀ : EuclideanSpace ℝ (Fin 5)) : augInit X₀ 3 = X₀ 3 := rfl
@[simp] lemma augInit_4 (X₀ : EuclideanSpace ℝ (Fin 5)) : augInit X₀ 4 = X₀ 4 := rfl
@[simp] lemma augInit_5 (X₀ : EuclideanSpace ℝ (Fin 5)) : augInit X₀ 5 = 0 := rfl

/-- Drift field `F₀` of the augmented 6D control-affine system. -/
noncomputable def augDrift (p : DimlessParameters) (w : ControlWeights)
    (Y : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  vec6 (dimlessField p (proj5 Y) 0) (dimlessField p (proj5 Y) 1)
    (dimlessField p (proj5 Y) 2) (dimlessField p (proj5 Y) 3)
    (dimlessField p (proj5 Y) 4) (w.r * Y 1)

/-- Control vector fields `F₀_ctrl, F₁_ctrl` of the augmented 6D control-affine system. -/
noncomputable def augField (w : ControlWeights) (k : Fin 2)
    (_ : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  match k with
  | 0 => vec6 0 0 0 0 1 w.q
  | 1 => vec6 0 0 0 0 0 w.c

private lemma continuous_proj5 : Continuous proj5 := by
  let e : (Fin 5 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 5) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm
  have hpi : Continuous (fun Y : EuclideanSpace ℝ (Fin 6) ↦ fun i : Fin 5 ↦ proj5 Y i) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> exact (EuclideanSpace.proj _).continuous
  exact e.continuous.comp hpi

private lemma continuous_augDrift (p : DimlessParameters) (w : ControlWeights) :
    Continuous (augDrift p w) := by
  let e : (Fin 6 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 6) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 ↦ ℝ)).symm
  have hcont_f : Continuous (dimlessField p) := (contDiff_dimlessField p).continuous
  have hpi : Continuous (fun Y : EuclideanSpace ℝ (Fin 6) ↦ fun i : Fin 6 ↦ augDrift p w Y i) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 5)).continuous.comp (hcont_f.comp continuous_proj5)
    · exact (EuclideanSpace.proj (1 : Fin 5)).continuous.comp (hcont_f.comp continuous_proj5)
    · exact (EuclideanSpace.proj (2 : Fin 5)).continuous.comp (hcont_f.comp continuous_proj5)
    · exact (EuclideanSpace.proj (3 : Fin 5)).continuous.comp (hcont_f.comp continuous_proj5)
    · exact (EuclideanSpace.proj (4 : Fin 5)).continuous.comp (hcont_f.comp continuous_proj5)
    · exact continuous_const.mul (EuclideanSpace.proj (1 : Fin 6)).continuous
  exact e.continuous.comp hpi

private lemma continuous_augField (w : ControlWeights) (k : Fin 2) :
    Continuous (augField w k) := by
  fin_cases k <;> exact continuous_const

/-- Compact convex epigraph `{(v₀, v₁) ∈ ℝ² | 0 ≤ v₀ ≤ u_max ∧ v₀² ≤ v₁ ≤ u_max²}`. -/
def epigraphControlSet (u_max : ℝ) : Set (Fin 2 → ℝ) :=
  {v : Fin 2 → ℝ | v 0 ∈ Icc 0 u_max ∧ (v 0) ^ 2 ≤ v 1 ∧ v 1 ≤ u_max ^ 2}

private lemma isCompact_epigraphControlSet {u_max : ℝ} (hu : 0 ≤ u_max) :
    IsCompact (epigraphControlSet u_max) := by
  have hclosed : IsClosed (epigraphControlSet u_max) := by
    have h1 : IsClosed {v : Fin 2 → ℝ | v 0 ∈ Icc 0 u_max} :=
      isClosed_Icc.preimage (continuous_apply 0)
    have h2 : IsClosed {v : Fin 2 → ℝ | (v 0) ^ 2 ≤ v 1} :=
      isClosed_le ((continuous_apply 0).pow 2) (continuous_apply 1)
    have h3 : IsClosed {v : Fin 2 → ℝ | v 1 ≤ u_max ^ 2} :=
      isClosed_le (continuous_apply 1) continuous_const
    exact h1.inter (h2.inter h3)
  have hsub : epigraphControlSet u_max ⊆
      Icc (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ u_max + u_max ^ 2) := by
    intro v hv
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · exact hv.1.1
      · exact (sq_nonneg (v 0)).trans hv.2.1
    · fin_cases i
      · dsimp; nlinarith [hv.1.2, sq_nonneg u_max]
      · dsimp; nlinarith [hv.2.2]
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

private lemma convex_epigraphControlSet (u_max : ℝ) :
    Convex ℝ (epigraphControlSet u_max) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_Icc (0 : ℝ) u_max hx.1 hy.1 ha hb hab, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hx1 : 0 ≤ x 1 - (x 0) ^ 2 := sub_nonneg.mpr hx.2.1
    have hy1 : 0 ≤ y 1 - (y 0) ^ 2 := sub_nonneg.mpr hy.2.1
    have hsq : 0 ≤ (x 0 - y 0) ^ 2 := sq_nonneg _
    have hid : a * x 1 + b * y 1 - (a * x 0 + b * y 0) ^ 2 =
        a * (x 1 - (x 0) ^ 2) + b * (y 1 - (y 0) ^ 2) +
          a * b * (x 0 - y 0) ^ 2 -
          ((x 0) ^ 2 * a + (y 0) ^ 2 * b) * (a + b - 1) := by ring
    rw [hab, sub_self, mul_zero, sub_zero] at hid
    linarith [mul_nonneg ha hx1, mul_nonneg hb hy1, mul_nonneg (mul_nonneg ha hb) hsq]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hx2 : x 1 - u_max ^ 2 ≤ 0 := sub_nonpos.mpr hx.2.2
    have hy2 : y 1 - u_max ^ 2 ≤ 0 := sub_nonpos.mpr hy.2.2
    have hid : a * x 1 + b * y 1 - u_max ^ 2 =
        a * (x 1 - u_max ^ 2) + b * (y 1 - u_max ^ 2) + u_max ^ 2 * (a + b - 1) := by ring
    nlinarith

private lemma augField_sum_apply (p : DimlessParameters) (w : ControlWeights)
    (Y : EuclideanSpace ℝ (Fin 6)) (v : Fin 2 → ℝ) (i : Fin 6) :
    (augDrift p w Y + ∑ k : Fin 2, v k • augField w k Y) i =
      match i with
      | 0 => controlledField p (proj5 Y) (v 0) 0
      | 1 => controlledField p (proj5 Y) (v 0) 1
      | 2 => controlledField p (proj5 Y) (v 0) 2
      | 3 => controlledField p (proj5 Y) (v 0) 3
      | 4 => controlledField p (proj5 Y) (v 0) 4
      | 5 => w.r * Y 1 + w.q * v 0 + w.c * v 1 := by
  dsimp only [augDrift, augField]
  simp only [Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · change dimlessField p (proj5 Y) 0 + (v 0 * 0 + v 1 * 0) = controlledField p (proj5 Y) (v 0) 0
    simp only [controlledField_0, dimlessField_0, proj5_0, proj5_3]; ring
  · change dimlessField p (proj5 Y) 1 + (v 0 * 0 + v 1 * 0) = controlledField p (proj5 Y) (v 0) 1
    simp only [controlledField_1, dimlessField_1, proj5_0, proj5_1, proj5_3]; ring
  · change dimlessField p (proj5 Y) 2 + (v 0 * 0 + v 1 * 0) = controlledField p (proj5 Y) (v 0) 2
    simp only [controlledField_2, dimlessField_2, proj5_1, proj5_2, proj5_3, proj5_4]; ring
  · change dimlessField p (proj5 Y) 3 + (v 0 * 0 + v 1 * 0) = controlledField p (proj5 Y) (v 0) 3
    simp only [controlledField_3, dimlessField_3, proj5_1, proj5_2, proj5_3, proj5_4]; ring
  · change dimlessField p (proj5 Y) 4 + (v 0 * 1 + v 1 * 0) = controlledField p (proj5 Y) (v 0) 4
    simp only [controlledField_4, dimlessField_4, proj5_2, proj5_3, proj5_4]; ring
  · change w.r * Y 1 + (v 0 * w.q + v 1 * w.c) = w.r * Y 1 + w.q * v 0 + w.c * v 1
    ring

private lemma intervalIntegrable_vec6 {a b : ℝ} {f0 f1 f2 f3 f4 f5 : ℝ → ℝ}
    (h0 : IntervalIntegrable f0 volume a b) (h1 : IntervalIntegrable f1 volume a b)
    (h2 : IntervalIntegrable f2 volume a b) (h3 : IntervalIntegrable f3 volume a b)
    (h4 : IntervalIntegrable f4 volume a b) (h5 : IntervalIntegrable f5 volume a b) :
    IntervalIntegrable (fun s ↦ vec6 (f0 s) (f1 s) (f2 s) (f3 s) (f4 s) (f5 s)) volume a b := by
  have hvec : (fun s ↦ vec6 (f0 s) (f1 s) (f2 s) (f3 s) (f4 s) (f5 s)) =
      fun s ↦ f0 s • vec6 1 0 0 0 0 0 + f1 s • vec6 0 1 0 0 0 0 +
        f2 s • vec6 0 0 1 0 0 0 + f3 s • vec6 0 0 0 1 0 0 +
        f4 s • vec6 0 0 0 0 1 0 + f5 s • vec6 0 0 0 0 0 1 := by
    ext s i
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · change f0 s = f0 s * 1 + f1 s * 0 + f2 s * 0 + f3 s * 0 + f4 s * 0 + f5 s * 0; ring
    · change f1 s = f0 s * 0 + f1 s * 1 + f2 s * 0 + f3 s * 0 + f4 s * 0 + f5 s * 0; ring
    · change f2 s = f0 s * 0 + f1 s * 0 + f2 s * 1 + f3 s * 0 + f4 s * 0 + f5 s * 0; ring
    · change f3 s = f0 s * 0 + f1 s * 0 + f2 s * 0 + f3 s * 1 + f4 s * 0 + f5 s * 0; ring
    · change f4 s = f0 s * 0 + f1 s * 0 + f2 s * 0 + f3 s * 0 + f4 s * 1 + f5 s * 0; ring
    · change f5 s = f0 s * 0 + f1 s * 0 + f2 s * 0 + f3 s * 0 + f4 s * 0 + f5 s * 1; ring
  rw [hvec]
  have hs0 : IntervalIntegrable (fun s ↦ f0 s • vec6 1 0 0 0 0 0) volume a b :=
    ⟨h0.1.smul_const _, h0.2.smul_const _⟩
  have hs1 : IntervalIntegrable (fun s ↦ f1 s • vec6 0 1 0 0 0 0) volume a b :=
    ⟨h1.1.smul_const _, h1.2.smul_const _⟩
  have hs2 : IntervalIntegrable (fun s ↦ f2 s • vec6 0 0 1 0 0 0) volume a b :=
    ⟨h2.1.smul_const _, h2.2.smul_const _⟩
  have hs3 : IntervalIntegrable (fun s ↦ f3 s • vec6 0 0 0 1 0 0) volume a b :=
    ⟨h3.1.smul_const _, h3.2.smul_const _⟩
  have hs4 : IntervalIntegrable (fun s ↦ f4 s • vec6 0 0 0 0 1 0) volume a b :=
    ⟨h4.1.smul_const _, h4.2.smul_const _⟩
  have hs5 : IntervalIntegrable (fun s ↦ f5 s • vec6 0 0 0 0 0 1) volume a b :=
    ⟨h5.1.smul_const _, h5.2.smul_const _⟩
  exact ((((hs0.add hs1).add hs2).add hs3).add hs4).add hs5

end AugmentedSystem

/-! ## 2. Existence of an Optimal Control (Proposition 4.2 `\label{pr: exist_optimo}`) -/

section ExistenceProof

private lemma runningCost_intervalIntegrable {p : DimlessParameters} (hp : p.IsPositive)
    {w : ControlWeights} (hw : w.IsValid) {T : ℝ} (hT : 0 ≤ T)
    {X₀ : EuclideanSpace ℝ (Fin 5)} (hX0 : X₀ ∈ ODE.nonnegOrthant (Fin 5))
    {u : ℝ → ℝ} (hu_adm : IsAdmissibleControl w.u_max T u)
    {X : ℝ → EuclideanSpace ℝ (Fin 5)} (hX : IsControlledSolOn p T X₀ u X) :
    IntervalIntegrable (fun s ↦ w.c * (u s) ^ 2 + w.q * u s + w.r * X s 1) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  set M := controlledHorizonBound p X₀ w.u_max T
  have hX_box := (controlledSol_mem_nonnegOrthant_and_boxCube hp hw.2.2.2.2.2 hT hX0 hu_adm hX).2
  have hX1_meas : AEStronglyMeasurable (fun s ↦ X s 1) (volume.restrict (Icc 0 T)) :=
    ((EuclideanSpace.proj (1 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).continuous
      |>.comp_continuousOn hX.1).aestronglyMeasurable measurableSet_Icc
  have hmeas : AEStronglyMeasurable
      (fun s ↦ w.c * (u s) ^ 2 + w.q * u s + w.r * X s 1) (volume.restrict (Icc 0 T)) :=
    ((hu_adm.1.pow 2).const_mul w.c).add (hu_adm.1.const_mul w.q) |>.add (hX1_meas.const_mul w.r)
  let B : ℝ := w.c * w.u_max ^ 2 + w.q * w.u_max + w.r * M
  have hB : 0 ≤ B := by
    have hM := (controlledHorizonBound_pos hp hX0 hw.2.2.2.2.2 hT).le
    have ⟨hc, hq, hr, _, _, hum⟩ := hw
    positivity
  refine IntegrableOn.of_bound measure_Icc_lt_top hmeas B ?_
  filter_upwards [hu_adm.2, ae_restrict_mem measurableSet_Icc] with s hus hs_Icc
  have ⟨hc, hq, hr, _, _, hum⟩ := hw
  have hX1_nn : 0 ≤ X s 1 := (hX_box s hs_Icc 1).1
  have hX1_le : X s 1 ≤ M := (hX_box s hs_Icc 1).2
  have hu_sq : (u s) ^ 2 ≤ w.u_max ^ 2 := by nlinarith [hus.1, hus.2]
  have hnonneg : 0 ≤ w.c * (u s) ^ 2 + w.q * u s + w.r * X s 1 := by
    nlinarith [hus.1, sq_nonneg (u s)]
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  dsimp [B]
  nlinarith [hus.2]

/-- **Proposition 4.2 (`\label{pr: exist_optimo}`, Existence of an optimal control)**:
For every positive parameter set `p`, valid cost/bound weights `w = (c, q, r, a, u_max)`,
positive horizon `T > 0`, and nonnegative initial state `X₀ ∈ ℝ⁵_+`, there exists an optimal
admissible control `u* ∈ 𝒰` and associated trajectory `X*` maximizing `J(u)` over `𝒰`. -/
theorem exists_optimal_control {p : DimlessParameters} (hp : p.IsPositive)
    {w : ControlWeights} (hw : w.IsValid) {T : ℝ} (hT : 0 < T)
    {X₀ : EuclideanSpace ℝ (Fin 5)} (hX0 : X₀ ∈ ODE.nonnegOrthant (Fin 5)) :
    ∃ (uStar : ℝ → ℝ) (XStar : ℝ → EuclideanSpace ℝ (Fin 5)),
      IsAdmissibleControl w.u_max T uStar ∧
      IsControlledSolOn p T X₀ uStar XStar ∧
      ∀ {u : ℝ → ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 5)},
        IsAdmissibleControl w.u_max T u →
        IsControlledSolOn p T X₀ u X →
        controlObjective w T u X ≤ controlObjective w T uStar XStar := by
  have ⟨hc, hq, hr, ha, _, hum⟩ := hw
  set M := controlledHorizonBound p X₀ w.u_max T
  have hM : 0 < M := controlledHorizonBound_pos hp hX0 hum hT.le
  let B₅ : ℝ := (w.c * w.u_max ^ 2 + w.q * w.u_max + w.r * M) * T
  have hB₅ : 0 ≤ B₅ := by dsimp [B₅]; positivity
  -- Set of achievable objective values over all admissible pairs `(u, X)`.
  let J_set : Set ℝ := {val : ℝ | ∃ (u : ℝ → ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 5)),
    IsAdmissibleControl w.u_max T u ∧ IsControlledSolOn p T X₀ u X ∧
    val = controlObjective w T u X}
  have hJ_ne : J_set.Nonempty := by
    obtain ⟨X₀_sol, hX₀_sol, _⟩ :=
      existsUnique_controlledSolOn hp hum hT.le hX0 (isAdmissibleControl_zero hum T)
    exact ⟨controlObjective w T (fun _ ↦ 0) X₀_sol, fun _ ↦ 0, X₀_sol,
      isAdmissibleControl_zero hum T, hX₀_sol, rfl⟩
  have hJ_bdd : BddAbove J_set := by
    refine ⟨w.a * M, ?_⟩
    rintro _ ⟨u, X, hu_adm, hX, rfl⟩
    have hint := runningCost_intervalIntegrable hp hw hT.le hX0 hu_adm hX
    have hX_box := (controlledSol_mem_nonnegOrthant_and_boxCube hp hum hT.le hX0 hu_adm hX).2
    have hrun_nn : 0 ≤ ∫ s in (0 : ℝ)..T, (w.c * (u s) ^ 2 + w.q * u s + w.r * X s 1) := by
      rw [intervalIntegral.integral_of_le hT.le]
      refine setIntegral_nonneg_ae measurableSet_Ioc ?_
      rw [← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hu_adm.2,
        ae_restrict_mem measurableSet_Ioc] with s hus hs_Ioc
      have hX1 := (hX_box s (Ioc_subset_Icc_self hs_Ioc) 1).1
      nlinarith [hus.1, sq_nonneg (u s)]
    have hneg_int : (∫ s in (0 : ℝ)..T, (-w.c * (u s) ^ 2 - w.q * u s - w.r * X s 1)) ≤ 0 := by
      have heq : (fun s ↦ -w.c * (u s) ^ 2 - w.q * u s - w.r * X s 1) =
          fun s ↦ -(w.c * (u s) ^ 2 + w.q * u s + w.r * X s 1) := by ext s; ring
      rw [heq, intervalIntegral.integral_neg]; linarith
    have hXT0 : X T 0 ≤ M := (hX_box T ⟨hT.le, le_rfl⟩ 0).2
    rw [controlObjective_def]
    nlinarith
  -- Choose a maximizing sequence `(u_j, X_j)`.
  obtain ⟨j_seq, _, hj_tend, hj_mem⟩ := exists_seq_tendsto_sSup hJ_ne hJ_bdd
  have hj_ex : ∀ n, ∃ (u : ℝ → ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 5)),
      IsAdmissibleControl w.u_max T u ∧ IsControlledSolOn p T X₀ u X ∧
      j_seq n = controlObjective w T u X := hj_mem
  choose u_seq X_seq hu_seq hX_seq hj_eq using hj_ex
  -- Lift each `(u_j, X_j)` to the 6D control-affine system.
  let v_seq : ℕ → ℝ → (Fin 2 → ℝ) := fun j t ↦ ![u_seq j t, (u_seq j t) ^ 2]
  let Y_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 6) := fun j t ↦
    vec6 (X_seq j t 0) (X_seq j t 1) (X_seq j t 2) (X_seq j t 3) (X_seq j t 4)
      (∫ s in (0 : ℝ)..t, (w.c * (u_seq j s) ^ 2 + w.q * u_seq j s + w.r * X_seq j s 1))
  have hv_meas : ∀ j, AEStronglyMeasurable (v_seq j) (volume.restrict (Icc 0 T)) := by
    intro j
    have hc0 : Continuous (fun x : ℝ ↦ (fun k : Fin 2 ↦ if k = 0 then x else 0)) :=
      continuous_pi fun k ↦ by fin_cases k <;> continuity
    have hc1 : Continuous (fun x : ℝ ↦ (fun k : Fin 2 ↦ if k = 1 then x else 0)) :=
      continuous_pi fun k ↦ by fin_cases k <;> continuity
    have hsum : v_seq j = fun t k ↦
        (if k = 0 then u_seq j t else 0) + (if k = 1 then (u_seq j t) ^ 2 else 0) := by
      ext t k; fin_cases k <;> simp [v_seq]
    rw [hsum]
    exact (hc0.comp_aestronglyMeasurable (hu_seq j).1).add
      (hc1.comp_aestronglyMeasurable ((hu_seq j).1.pow 2))
  have hv_mem : ∀ j, ∀ᵐ t ∂volume.restrict (Icc 0 T), v_seq j t ∈ epigraphControlSet w.u_max := by
    intro j
    filter_upwards [(hu_seq j).2] with t ht
    refine ⟨ht, le_rfl, ?_⟩
    simp only [v_seq, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [ht.1, ht.2]
  have hY_bdd : ∃ R : ℝ, ∀ j, ∀ t ∈ Icc 0 T, ‖Y_seq j t‖ ≤ R := by
    refine ⟨6 * max M B₅, fun j t ht ↦ ?_⟩
    have hX_box := (controlledSol_mem_nonnegOrthant_and_boxCube hp hum hT.le hX0 (hu_seq j)
      (hX_seq j)).2
    have hint_T := runningCost_intervalIntegrable hp hw hT.le hX0 (hu_seq j) (hX_seq j)
    have hint_t := hint_T.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))
    have hy5_nn : 0 ≤ Y_seq j t 5 := by
      dsimp [Y_seq]; rw [intervalIntegral.integral_of_le ht.1]
      refine setIntegral_nonneg_ae measurableSet_Ioc ?_
      rw [← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) (hu_seq j).2,
        ae_restrict_mem measurableSet_Ioc] with s hus hs_Ioc
      have hX1 := (hX_box s ⟨hs_Ioc.1.le, hs_Ioc.2.trans ht.2⟩ 1).1
      nlinarith [hus.1, sq_nonneg (u_seq j s)]
    have hy5_le : Y_seq j t 5 ≤ B₅ := by
      dsimp [Y_seq]
      have hle_t : (∫ s in (0 : ℝ)..t,
          (w.c * (u_seq j s) ^ 2 + w.q * u_seq j s + w.r * X_seq j s 1)) ≤
          (w.c * w.u_max ^ 2 + w.q * w.u_max + w.r * M) * t := by
        rw [intervalIntegral.integral_of_le ht.1]
        have hconst : (w.c * w.u_max ^ 2 + w.q * w.u_max + w.r * M) * t =
            ∫ _ in Ioc 0 t, (w.c * w.u_max ^ 2 + w.q * w.u_max + w.r * M) := by
          simp [Measure.real, ENNReal.toReal_ofReal ht.1, mul_comm]
        rw [hconst]
        refine setIntegral_mono_ae_restrict (uIoc_of_le ht.1 ▸ hint_t.1)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) (hu_seq j).2,
          ae_restrict_mem measurableSet_Ioc] with s hus hs_Ioc
        have hX1 := (hX_box s ⟨hs_Ioc.1.le, hs_Ioc.2.trans ht.2⟩ 1).2
        have hu_sq : (u_seq j s) ^ 2 ≤ w.u_max ^ 2 := by nlinarith [hus.1, hus.2]
        nlinarith [hus.2]
      have hrate : 0 ≤ w.c * w.u_max ^ 2 + w.q * w.u_max + w.r * M := by positivity
      dsimp [B₅]; nlinarith [ht.2]
    have hcoord_le : ∀ i : Fin 6, |Y_seq j t i| ≤ max M B₅ := by
      intro i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · dsimp [Y_seq]
        rw [abs_of_nonneg (hX_box t ht 0).1]; exact (hX_box t ht 0).2.trans (le_max_left _ _)
      · dsimp [Y_seq]
        rw [abs_of_nonneg (hX_box t ht 1).1]; exact (hX_box t ht 1).2.trans (le_max_left _ _)
      · dsimp [Y_seq]
        rw [abs_of_nonneg (hX_box t ht 2).1]; exact (hX_box t ht 2).2.trans (le_max_left _ _)
      · dsimp [Y_seq]
        rw [abs_of_nonneg (hX_box t ht 3).1]; exact (hX_box t ht 3).2.trans (le_max_left _ _)
      · dsimp [Y_seq]
        rw [abs_of_nonneg (hX_box t ht 4).1]; exact (hX_box t ht 4).2.trans (le_max_left _ _)
      · rw [abs_of_nonneg hy5_nn]; exact hy5_le.trans (le_max_right _ _)
    have hR_nn : 0 ≤ max M B₅ := hM.le.trans (le_max_left _ _)
    have hsq : ‖Y_seq j t‖ ^ 2 ≤ (6 * max M B₅) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_six, Real.norm_eq_abs, sq_abs]
      have h0 : (Y_seq j t 0) ^ 2 ≤ (max M B₅) ^ 2 := by
        simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_nonneg hR_nn]; exact hcoord_le 0)
      have h1 : (Y_seq j t 1) ^ 2 ≤ (max M B₅) ^ 2 := by
        simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_nonneg hR_nn]; exact hcoord_le 1)
      have h2 : (Y_seq j t 2) ^ 2 ≤ (max M B₅) ^ 2 := by
        simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_nonneg hR_nn]; exact hcoord_le 2)
      have h3 : (Y_seq j t 3) ^ 2 ≤ (max M B₅) ^ 2 := by
        simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_nonneg hR_nn]; exact hcoord_le 3)
      have h4 : (Y_seq j t 4) ^ 2 ≤ (max M B₅) ^ 2 := by
        simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_nonneg hR_nn]; exact hcoord_le 4)
      have h5 : (Y_seq j t 5) ^ 2 ≤ (max M B₅) ^ 2 := by
        simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_nonneg hR_nn]; exact hcoord_le 5)
      nlinarith
    nlinarith [norm_nonneg (Y_seq j t)]
  have hY_eq : ∀ j, ∀ t ∈ Icc 0 T, Y_seq j t = Y_seq j 0 +
      ∫ s in (0 : ℝ)..t, (augDrift p w (Y_seq j s) +
        ∑ k : Fin 2, v_seq j s k • augField w k (Y_seq j s)) := by
    intro j t ht
    have hint_T := runningCost_intervalIntegrable hp hw hT.le hX0 (hu_seq j) (hX_seq j)
    have hint_t := hint_T.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))
    have hf_ii : IntervalIntegrable
        (fun s ↦ controlledField p (X_seq j s) (u_seq j s)) volume 0 T := by
      obtain ⟨L, _, hcar⟩ :=
        isCaratheodoryLipschitzOn_clampedControlledField (p := p) hM.le hT.le (hu_seq j)
      have hX_box := (controlledSol_mem_nonnegOrthant_and_boxCube hp hum hT.le hX0 (hu_seq j)
        (hX_seq j)).2
      have hlu : -M ≤ M := by linarith
      have hcongr : EqOn (fun s ↦ clampedControlledField p M hM.le (u_seq j) s (X_seq j s))
          (fun s ↦ controlledField p (X_seq j s) (u_seq j s)) (uIoc 0 T) := by
        intro s hs; rw [uIoc_of_le hT.le] at hs
        have hboxM : X_seq j s ∈ ODE.boxCube (Fin 5) (-M) M := fun r ↦
          ⟨by linarith [(hX_box s ⟨hs.1.le, hs.2⟩ r).1], (hX_box s ⟨hs.1.le, hs.2⟩ r).2⟩
        dsimp only
        rw [clampedControlledField_def, ODE.clampCube_eq_self hlu hboxM]
        rfl
      exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        (hcar.integrableOn_comp (hX_seq j).1)).congr hcongr
    have hf_t_ii : IntervalIntegrable
        (fun s ↦ controlledField p (X_seq j s) (u_seq j s)) volume 0 t :=
      hf_ii.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))
    have heq_vec : (fun s ↦ augDrift p w (Y_seq j s) +
          ∑ k : Fin 2, v_seq j s k • augField w k (Y_seq j s)) =
        fun s ↦ vec6 (controlledField p (X_seq j s) (u_seq j s) 0)
          (controlledField p (X_seq j s) (u_seq j s) 1)
          (controlledField p (X_seq j s) (u_seq j s) 2)
          (controlledField p (X_seq j s) (u_seq j s) 3)
          (controlledField p (X_seq j s) (u_seq j s) 4)
          (w.c * (u_seq j s) ^ 2 + w.q * u_seq j s + w.r * X_seq j s 1) := by
      ext s i
      dsimp only [v_seq, Y_seq, augDrift, augField]
      simp only [Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      fin_cases i
      · change dimlessField p (proj5 (Y_seq j s)) 0 + (u_seq j s * 0 + u_seq j s ^ 2 * 0) =
          controlledField p (X_seq j s) (u_seq j s) 0
        dsimp only [Y_seq]
        simp only [controlledField_0, dimlessField_0, proj5_0, proj5_3, vec6_0, vec6_3]; ring
      · change dimlessField p (proj5 (Y_seq j s)) 1 + (u_seq j s * 0 + u_seq j s ^ 2 * 0) =
          controlledField p (X_seq j s) (u_seq j s) 1
        dsimp only [Y_seq]
        simp only [controlledField_1, dimlessField_1, proj5_0, proj5_1, proj5_3, vec6_0,
          vec6_1, vec6_3]; ring
      · change dimlessField p (proj5 (Y_seq j s)) 2 + (u_seq j s * 0 + u_seq j s ^ 2 * 0) =
          controlledField p (X_seq j s) (u_seq j s) 2
        dsimp only [Y_seq]
        simp only [controlledField_2, dimlessField_2, proj5_1, proj5_2, proj5_3, proj5_4,
          vec6_1, vec6_2, vec6_3, vec6_4]; ring
      · change dimlessField p (proj5 (Y_seq j s)) 3 + (u_seq j s * 0 + u_seq j s ^ 2 * 0) =
          controlledField p (X_seq j s) (u_seq j s) 3
        dsimp only [Y_seq]
        simp only [controlledField_3, dimlessField_3, proj5_1, proj5_2, proj5_3, proj5_4,
          vec6_1, vec6_2, vec6_3, vec6_4]; ring
      · change dimlessField p (proj5 (Y_seq j s)) 4 + (u_seq j s * 1 + u_seq j s ^ 2 * 0) =
          controlledField p (X_seq j s) (u_seq j s) 4
        dsimp only [Y_seq]
        simp only [controlledField_4, dimlessField_4, proj5_2, proj5_3, proj5_4, vec6_2,
          vec6_3, vec6_4]; ring
      · change w.r * (vec6 ((X_seq j s).ofLp 0) ((X_seq j s).ofLp 1) ((X_seq j s).ofLp 2)
            ((X_seq j s).ofLp 3) ((X_seq j s).ofLp 4)
            (∫ (s : ℝ) in 0..s, w.c * u_seq j s ^ 2 + w.q * u_seq j s +
              w.r * (X_seq j s).ofLp 1)).ofLp 1 +
            (u_seq j s * w.q + u_seq j s ^ 2 * w.c) =
          w.c * u_seq j s ^ 2 + w.q * u_seq j s + w.r * (X_seq j s).ofLp 1
        simp only [vec6_1]
        ring
    have hg_ii : IntervalIntegrable
        (fun s ↦ augDrift p w (Y_seq j s) +
          ∑ k : Fin 2, v_seq j s k • augField w k (Y_seq j s)) volume 0 t := by
      rw [heq_vec]
      have hf_t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp hf_t_ii
      refine intervalIntegrable_vec6 ?_ ?_ ?_ ?_ ?_ hint_t
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((EuclideanSpace.proj (0 : Fin 5) :
              EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).integrable_comp
            hf_t)
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((EuclideanSpace.proj (1 : Fin 5) :
              EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).integrable_comp
            hf_t)
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((EuclideanSpace.proj (2 : Fin 5) :
              EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).integrable_comp
            hf_t)
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((EuclideanSpace.proj (3 : Fin 5) :
              EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).integrable_comp
            hf_t)
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((EuclideanSpace.proj (4 : Fin 5) :
              EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).integrable_comp
            hf_t)
    have hX0_eq : X_seq j 0 = X₀ := by
      simpa using (hX_seq j).2 0 (left_mem_Icc.mpr hT.le)
    have hX_coord : ∀ r : Fin 5, (X_seq j t).ofLp r = (X_seq j 0).ofLp r +
        ∫ s in (0 : ℝ)..t, controlledField p (X_seq j s) (u_seq j s) r := by
      intro r
      have hXr := congrFun (congrArg WithLp.ofLp ((hX_seq j).2 t ht)) r
      rw [WithLp.ofLp_add, Pi.add_apply] at hXr
      have hcomm_r := (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
        |>.intervalIntegral_comp_comm (𝕜 := ℝ) hf_t_ii
      have h2_r : (∫ s in (0 : ℝ)..t, controlledField p (X_seq j s) (u_seq j s)).ofLp r =
          ∫ s in (0 : ℝ)..t, controlledField p (X_seq j s) (u_seq j s) r := hcomm_r.symm
      rw [h2_r, ← hX0_eq] at hXr
      exact hXr
    ext i
    have hcomm := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ)
      |>.intervalIntegral_comp_comm (𝕜 := ℝ) hg_ii
    rw [WithLp.ofLp_add, Pi.add_apply]
    have h2 : (∫ s in (0 : ℝ)..t, (augDrift p w (Y_seq j s) +
        ∑ k : Fin 2, v_seq j s k • augField w k (Y_seq j s))).ofLp i =
        ∫ s in (0 : ℝ)..t, (augDrift p w (Y_seq j s) +
          ∑ k : Fin 2, v_seq j s k • augField w k (Y_seq j s)) i := hcomm.symm
    have heq_coord : ∀ s, (augDrift p w (Y_seq j s) +
        ∑ k : Fin 2, v_seq j s k • augField w k (Y_seq j s)).ofLp i =
        (vec6 (controlledField p (X_seq j s) (u_seq j s) 0)
          (controlledField p (X_seq j s) (u_seq j s) 1)
          (controlledField p (X_seq j s) (u_seq j s) 2)
          (controlledField p (X_seq j s) (u_seq j s) 3)
          (controlledField p (X_seq j s) (u_seq j s) 4)
          (w.c * (u_seq j s) ^ 2 + w.q * u_seq j s + w.r * X_seq j s 1)).ofLp i :=
      fun s ↦ congrFun (congrArg WithLp.ofLp (congrFun heq_vec s)) i
    rw [h2]
    simp_rw [heq_coord]
    clear hcomm h2 heq_coord
    fin_cases i
    · dsimp only [Y_seq]; simpa using hX_coord 0
    · dsimp only [Y_seq]; simpa using hX_coord 1
    · dsimp only [Y_seq]; simpa using hX_coord 2
    · dsimp only [Y_seq]; simpa using hX_coord 3
    · dsimp only [Y_seq]; simpa using hX_coord 4
    · dsimp only [Y_seq]
      simp only [intervalIntegral.integral_same]
      exact (zero_add _).symm
  -- Apply control-affine trajectory compactness.
  obtain ⟨φ, Y_lim, v_lim, hφ_mono, hv_lim_meas, hv_lim_mem, hY_lim_ac, hY_unif, hY_lim_eq⟩ :=
    Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine hT (isCompact_epigraphControlSet hum)
      (convex_epigraphControlSet w.u_max) (continuous_augDrift p w) (continuous_augField w)
      hv_meas hv_mem hY_bdd hY_eq
  let uStar : ℝ → ℝ := fun t ↦ v_lim t 0
  let XStar : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ proj5 (Y_lim t)
  have huStar_adm : IsAdmissibleControl w.u_max T uStar :=
    ⟨(continuous_apply 0).comp_aestronglyMeasurable hv_lim_meas,
     hv_lim_mem.mono fun _ ht ↦ ht.1⟩
  have hY_lim_zero : Y_lim 0 = augInit X₀ := by
    have hlim0 := hY_unif.tendsto_at (left_mem_Icc.mpr hT.le)
    have hconst0 : (fun r ↦ Y_seq (φ r) 0) = fun _ ↦ augInit X₀ := by
      ext r i
      have h0 : X_seq (φ r) 0 = X₀ := by
        have := (hX_seq (φ r)).2 0 (left_mem_Icc.mpr hT.le)
        simpa using this
      dsimp only [Y_seq]
      simp only [h0, intervalIntegral.integral_same]
      rfl
    rw [hconst0] at hlim0
    exact tendsto_nhds_unique hlim0 tendsto_const_nhds
  have hY_lim_cont : ContinuousOn Y_lim (Icc 0 T) :=
    hY_lim_ac.continuousOn.mono (by rw [uIcc_of_le hT.le])
  have hg_lim_ii_T : IntervalIntegrable
      (fun s ↦ augDrift p w (Y_lim s) +
        ∑ k : Fin 2, v_lim s k • augField w k (Y_lim s)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
    have hY_meas : AEStronglyMeasurable Y_lim (volume.restrict (Icc 0 T)) :=
      hY_lim_cont.aestronglyMeasurable measurableSet_Icc
    have hmeas_g : AEStronglyMeasurable
        (fun s ↦ augDrift p w (Y_lim s) +
          ∑ k : Fin 2, v_lim s k • augField w k (Y_lim s))
        (volume.restrict (Icc 0 T)) := by
      simp only [Fin.sum_univ_two]
      refine ((continuous_augDrift p w).comp_aestronglyMeasurable hY_meas).add ?_
      exact (((continuous_apply 0).comp_aestronglyMeasurable hv_lim_meas).smul
          ((continuous_augField w 0).comp_aestronglyMeasurable hY_meas)).add
        (((continuous_apply 1).comp_aestronglyMeasurable hv_lim_meas).smul
          ((continuous_augField w 1).comp_aestronglyMeasurable hY_meas))
    obtain ⟨C_drift, hC_drift⟩ :=
      (isCompact_Icc.image_of_continuousOn
        ((continuous_augDrift p w).comp_continuousOn hY_lim_cont)).isBounded.exists_norm_le
    let C_tot := C_drift + (w.u_max + w.u_max ^ 2) *
      (‖vec6 0 0 0 0 1 w.q‖ + ‖vec6 0 0 0 0 0 w.c‖)
    refine IntegrableOn.of_bound measure_Icc_lt_top hmeas_g C_tot ?_
    filter_upwards [hv_lim_mem, ae_restrict_mem measurableSet_Icc] with s hvs hs_Icc
    have hd1 : ‖augDrift p w (Y_lim s)‖ ≤ C_drift := hC_drift _ ⟨s, hs_Icc, rfl⟩
    have hv0_le : |v_lim s 0| ≤ w.u_max + w.u_max ^ 2 := by
      rw [abs_of_nonneg hvs.1.1]; linarith [hvs.1.2, sq_nonneg w.u_max]
    have hv1_le : |v_lim s 1| ≤ w.u_max + w.u_max ^ 2 := by
      rw [abs_of_nonneg ((sq_nonneg _).trans hvs.2.1)]; linarith [hvs.2.2]
    calc ‖augDrift p w (Y_lim s) + ∑ k : Fin 2, v_lim s k • augField w k (Y_lim s)‖
      _ ≤ ‖augDrift p w (Y_lim s)‖ + ‖∑ k : Fin 2, v_lim s k • augField w k (Y_lim s)‖ :=
          norm_add_le _ _
      _ ≤ C_drift + (‖v_lim s 0 • augField w 0 (Y_lim s)‖ +
          ‖v_lim s 1 • augField w 1 (Y_lim s)‖) := by
          simp only [Fin.sum_univ_two]
          linarith [norm_add_le (v_lim s 0 • augField w 0 (Y_lim s))
            (v_lim s 1 • augField w 1 (Y_lim s))]
      _ ≤ C_tot := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          dsimp [C_tot, augField]
          nlinarith [norm_nonneg (vec6 0 0 0 0 1 w.q), norm_nonneg (vec6 0 0 0 0 0 w.c)]
  have hXStar_sol : IsControlledSolOn p T X₀ uStar XStar := by
    refine ⟨continuous_proj5.comp_continuousOn hY_lim_cont, fun t ht ↦ ?_⟩
    have hg_lim_ii := hg_lim_ii_T.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))
    let L5 : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
      { toLinearMap :=
          { toFun := proj5
            map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
            map_smul' := fun c x ↦ by ext i; fin_cases i <;> rfl }
        cont := continuous_proj5 }
    have hcommL := L5.intervalIntegral_comp_comm (𝕜 := ℝ) hg_lim_ii
    have hL5_val : L5 (Y_lim t) = X₀ + ∫ s in (0 : ℝ)..t, L5 (augDrift p w (Y_lim s) +
        ∑ k : Fin 2, v_lim s k • augField w k (Y_lim s)) := by
      rw [hY_lim_eq t ht, map_add, hY_lim_zero, ← hcommL]
      congr 1
      ext i; fin_cases i <;> rfl
    refine hL5_val.trans (congrArg (X₀ + ·) (intervalIntegral.integral_congr fun s _ ↦ ?_))
    ext i
    have hproj_i : ∀ Y : EuclideanSpace ℝ (Fin 6),
        (proj5 Y).ofLp i = (EuclideanSpace.proj (Fin.castSucc i) :
          EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ) Y := by
      intro Y; fin_cases i <;> rfl
    change (proj5 (augDrift p w (Y_lim s) +
        ∑ k : Fin 2, v_lim s k • augField w k (Y_lim s))).ofLp i =
      (controlledField p (proj5 (Y_lim s)) (v_lim s 0)).ofLp i
    rw [hproj_i, map_add, Fin.sum_univ_two, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    fin_cases i
    · change dimlessField p (proj5 (Y_lim s)) 0 + (v_lim s 0 * 0 + v_lim s 1 * 0) =
        controlledField p (proj5 (Y_lim s)) (v_lim s 0) 0
      simp only [controlledField_0, dimlessField_0]; ring
    · change dimlessField p (proj5 (Y_lim s)) 1 + (v_lim s 0 * 0 + v_lim s 1 * 0) =
        controlledField p (proj5 (Y_lim s)) (v_lim s 0) 1
      simp only [controlledField_1, dimlessField_1]; ring
    · change dimlessField p (proj5 (Y_lim s)) 2 + (v_lim s 0 * 0 + v_lim s 1 * 0) =
        controlledField p (proj5 (Y_lim s)) (v_lim s 0) 2
      simp only [controlledField_2, dimlessField_2]; ring
    · change dimlessField p (proj5 (Y_lim s)) 3 + (v_lim s 0 * 0 + v_lim s 1 * 0) =
        controlledField p (proj5 (Y_lim s)) (v_lim s 0) 3
      simp only [controlledField_3, dimlessField_3]; ring
    · change dimlessField p (proj5 (Y_lim s)) 4 + (v_lim s 0 * 1 + v_lim s 1 * 0) =
        controlledField p (proj5 (Y_lim s)) (v_lim s 0) 4
      simp only [controlledField_4, dimlessField_4]; ring
  -- Compare `sSup J_set` against `controlObjective w T uStar XStar`.
  have hY5_lim_eq : Y_lim T 5 =
      ∫ s in (0 : ℝ)..T, (w.r * XStar s 1 + w.q * uStar s + w.c * v_lim s 1) := by
    have hYT := congrFun (congrArg WithLp.ofLp (hY_lim_eq T ⟨hT.le, le_rfl⟩)) 5
    have hcomm := (EuclideanSpace.proj (5 : Fin 6) :
      EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).intervalIntegral_comp_comm (𝕜 := ℝ) hg_lim_ii_T
    rw [hYT, hY_lim_zero, PiLp.add_apply, augInit_5, zero_add]
    refine hcomm.symm.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
    rw [map_add, Fin.sum_univ_two, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change w.r * Y_lim s 1 + (v_lim s 0 * w.q + v_lim s 1 * w.c) =
      w.r * Y_lim s 1 + w.q * v_lim s 0 + w.c * v_lim s 1
    ring
  have hsup_le : sSup J_set ≤ controlObjective w T uStar XStar := by
    have hlim_sub : Tendsto (fun r ↦ j_seq (φ r)) atTop (𝓝 (sSup J_set)) :=
      hj_tend.comp hφ_mono.tendsto_atTop
    have hlim_Y : Tendsto (fun r ↦ -Y_seq (φ r) T 5 + w.a * Y_seq (φ r) T 0) atTop
        (𝓝 (-Y_lim T 5 + w.a * Y_lim T 0)) := by
      have hT_mem : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
      have h5 := ((EuclideanSpace.proj (5 : Fin 6) : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).continuous
        |>.tendsto (Y_lim T)).comp (hY_unif.tendsto_at hT_mem)
      have h0 := ((EuclideanSpace.proj (0 : Fin 6) : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).continuous
        |>.tendsto (Y_lim T)).comp (hY_unif.tendsto_at hT_mem)
      exact h5.neg.add (h0.const_mul w.a)
    have hsub_eq : (fun r ↦ j_seq (φ r)) =
        fun r ↦ -Y_seq (φ r) T 5 + w.a * Y_seq (φ r) T 0 := by
      ext r
      rw [hj_eq (φ r)]
      rw [controlObjective_def]; dsimp only [Y_seq]
      have heq :
          (fun s ↦ -w.c * (u_seq (φ r) s) ^ 2 - w.q * u_seq (φ r) s - w.r * X_seq (φ r) s 1) =
          fun s ↦ -(w.c * (u_seq (φ r) s) ^ 2 + w.q * u_seq (φ r) s + w.r * X_seq (φ r) s 1) := by
        ext s; ring
      rw [heq, intervalIntegral.integral_neg]
      simp only [vec6_0, vec6_5]
    rw [hsub_eq] at hlim_sub
    have hsup_eq : sSup J_set = -Y_lim T 5 + w.a * Y_lim T 0 :=
      tendsto_nhds_unique hlim_sub hlim_Y
    rw [hsup_eq, hY5_lim_eq]
    rw [controlObjective_def]
    have hXStar0 : XStar T 0 = Y_lim T 0 := rfl
    rw [hXStar0]
    have hstar_ii := runningCost_intervalIntegrable hp hw hT.le hX0 huStar_adm hXStar_sol
    have haug_ii : IntervalIntegrable
        (fun s ↦ w.r * XStar s 1 + w.q * uStar s + w.c * v_lim s 1) volume 0 T := by
      have heq : (fun s ↦ w.r * XStar s 1 + w.q * uStar s + w.c * v_lim s 1) =
          fun s ↦ (w.c * (uStar s) ^ 2 + w.q * uStar s + w.r * XStar s 1) +
            w.c * (v_lim s 1 - (uStar s) ^ 2) := by ext s; ring
      rw [heq]
      refine hstar_ii.add ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr ?_)
      have hv1_meas : AEStronglyMeasurable (fun s ↦ v_lim s 1) (volume.restrict (Icc 0 T)) :=
        (continuous_apply 1).comp_aestronglyMeasurable hv_lim_meas
      let B_v := w.c * (w.u_max ^ 2 + w.u_max ^ 2)
      refine IntegrableOn.of_bound measure_Icc_lt_top
        ((hv1_meas.sub (huStar_adm.1.pow 2)).const_mul w.c) B_v ?_
      filter_upwards [hv_lim_mem] with s hvs
      have hdiff_nn : 0 ≤ v_lim s 1 - (uStar s) ^ 2 := sub_nonneg.mpr hvs.2.1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc hdiff_nn)]
      dsimp [B_v, uStar]
      have hsub_le : v_lim s 1 - (v_lim s 0) ^ 2 ≤ w.u_max ^ 2 + w.u_max ^ 2 := by
        have h22 : v_lim s 1 ≤ w.u_max ^ 2 := hvs.2.2
        have hsq := sq_nonneg (v_lim s 0)
        have hum_sq := sq_nonneg w.u_max
        linarith only [h22, hsq, hum_sq]
      exact mul_le_mul_of_nonneg_left hsub_le hc
    have hint_le : (∫ s in (0 : ℝ)..T, (w.c * (uStar s) ^ 2 + w.q * uStar s + w.r * XStar s 1)) ≤
        ∫ s in (0 : ℝ)..T, (w.r * XStar s 1 + w.q * uStar s + w.c * v_lim s 1) := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
      refine setIntegral_mono_ae_restrict (uIoc_of_le hT.le ▸ hstar_ii.1)
        (uIoc_of_le hT.le ▸ haug_ii.1) ?_
      filter_upwards
        [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hv_lim_mem] with s hvs
      dsimp [uStar]
      have h1 : w.c * (v_lim s 0) ^ 2 ≤ w.c * v_lim s 1 := mul_le_mul_of_nonneg_left hvs.2.1 hc
      linarith only [h1]
    have hneg_eq : (∫ s in (0 : ℝ)..T, (-w.c * (uStar s) ^ 2 - w.q * uStar s - w.r * XStar s 1)) =
        -(∫ s in (0 : ℝ)..T, (w.c * (uStar s) ^ 2 + w.q * uStar s + w.r * XStar s 1)) := by
      have heq : (fun s ↦ -w.c * (uStar s) ^ 2 - w.q * uStar s - w.r * XStar s 1) =
          fun s ↦ -(w.c * (uStar s) ^ 2 + w.q * uStar s + w.r * XStar s 1) := by ext s; ring
      rw [heq, intervalIntegral.integral_neg]
    rw [hneg_eq]
    linarith only [hint_le]
  exact ⟨uStar, XStar, huStar_adm, hXStar_sol, fun {u X} hu hX ↦
    (le_csSup hJ_bdd ⟨u, X, hu, hX, rfl⟩).trans hsup_le⟩

end ExistenceProof

end Papers.arxiv_2602_06178

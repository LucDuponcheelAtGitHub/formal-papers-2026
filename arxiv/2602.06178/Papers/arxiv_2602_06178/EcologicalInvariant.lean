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

public import Papers.arxiv_2602_06178.GlobalDynamics

/-!
# Lotka--Volterra Invariant, Compact Trapping Sets `Ω⁺_{k₀}`, and Metzler Comparison

This module formalizes Section 3.2 of Rocio Balderrama, Ignacio Ceresa Dussel, and
Constanza Sanchez de la Vega, *"Optimal Control Strategies for Epidemic Dynamics: Integrating
SIR-SI and Lotka--Volterra Models"*, arXiv:2602.06178v1, together with the exact conservation
and compactness repairs recorded in Erratum #2:

1. **Erratum #2a (missing `μ_D` weight in `V_LV`)**: Along solutions of the nondimensional
   Lotka--Volterra subsystem `(3.3a)`, the paper's unweighted function
   `paperLVEnergy N_v D = ln N_v - N_v + ln D - D` satisfies
   `d/dt paperLVEnergy(N_v(t), D(t)) = (μ_D - 1)(N_v(t) - 1)(1 - D(t))`, which is non-constant
   whenever `μ_D ≠ 1` (including Table 1, where `μ̂_D = 12`). The weighted Lotka--Volterra
   invariant `lvEnergy μ_D N_v D = μ_D (ln N_v - N_v) + (ln D - D)` is conserved along all
   positive trajectories for every `μ_D > 0` and attains its global maximum `-(μ_D + 1)` uniquely at
   `(N_v, D) = (1, 1)`.
2. **Erratum #2b (sublevel vs. superlevel orientation and boundary behavior)**: For
   `k₀ < -(μ_D + 1)`, the sublevel `{V_LV ≤ k₀}` is unbounded (and contains `N_v = 0` or `D = 0`
   under `Real.log 0 = 0`), whereas the compact positively invariant region enclosed by the level
   set `V_LV^{μ_D} = k₀` is the superlevel set
   `omegaPlus μ_D k₀ = {X ∈ ℝ⁵_+ | S_h + I_h ≤ 1, N_v > 0, D > 0, k₀ ≤ lvEnergy μ_D N_v D}`.
3. **Sharp orbit bounds & `2 × 2` Metzler comparison**: Every `X ∈ omegaPlus μ_D k₀` satisfies
   `0 < a_v ≤ S_v + I_v ≤ b_v` and `0 < a_D ≤ D ≤ b_D` with `a_v ≤ 1 ≤ b_v` and `a_D ≤ 1 ≤ b_D`,
   and `b_v / a_D → +∞` as `k₀ → -∞`. Finally, we prove the `2 × 2` Kamke--Müller comparison
   principle (`metzler2_comparison`) used in Proposition 3.5 (`\label{Stability}`).
-/

@[expose] public section

open Filter Function Metric Real Set
open scoped Topology

namespace Papers.arxiv_2602_06178

/-! ## 1. Elementary Concave Lyapunov Function `φ(x) = ln x - x` -/

section ScalarLogLinear

/-- The concave scalar Lotka--Volterra potential `φ(x) = ln x - x` for `x > 0`. -/
noncomputable def lvScalarPot (x : ℝ) : ℝ := Real.log x - x

theorem lvScalarPot_def (x : ℝ) : lvScalarPot x = Real.log x - x := rfl

/-- For every `x > 0`, `ln x - x ≤ -1`, with equality if and only if `x = 1`. -/
theorem lvScalarPot_le_neg_one {x : ℝ} (hx : 0 < x) : lvScalarPot x ≤ -1 := by
  have h := Real.log_le_sub_one_of_pos hx
  dsimp [lvScalarPot]; linarith

theorem lvScalarPot_eq_neg_one_iff {x : ℝ} (hx : 0 < x) : lvScalarPot x = -1 ↔ x = 1 := by
  constructor
  · intro h
    have hlog : Real.log x = x - 1 := by dsimp [lvScalarPot] at h; linarith
    by_contra hne
    have hlt := Real.log_lt_sub_one_of_pos hx hne
    linarith
  · rintro rfl; simp [lvScalarPot]

/-- Strict monotonicity of `ln x - x` on `(0, 1]`. -/
theorem lvScalarPot_strictMonoOn_Ioc : StrictMonoOn lvScalarPot (Ioc 0 1) := by
  intro x hx y hy hxy
  have hlt := Real.log_lt_sub_one_of_pos (div_pos hx.1 hy.1) ((div_lt_one hy.1).mpr hxy).ne
  rw [Real.log_div hx.1.ne' hy.1.ne', div_sub_one hy.1.ne'] at hlt
  have hmul : (Real.log x - Real.log y) * y < x - y := (lt_div_iff₀ hy.1).mp hlt
  have hsub : x - y < 0 := sub_neg.mpr hxy
  have hy1 : y ≤ 1 := hy.2
  have h1 : (Real.log x - Real.log y) * y < (x - y) * y := by nlinarith
  have h2 : Real.log x - Real.log y < x - y := (mul_lt_mul_iff_left₀ hy.1).mp h1
  dsimp [lvScalarPot]
  linarith

/-- Strict antitonicity of `ln x - x` on `[1, ∞)`. -/
theorem lvScalarPot_strictAntiOn_Ici : StrictAntiOn lvScalarPot (Ici 1) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hlt := Real.log_lt_sub_one_of_pos (div_pos hy0 hx0) ((one_lt_div hx0).mpr hxy).ne'
  rw [Real.log_div hy0.ne' hx0.ne', div_sub_one hx0.ne'] at hlt
  have hmul : (Real.log y - Real.log x) * x < y - x := (lt_div_iff₀ hx0).mp hlt
  have hsub : 0 < y - x := sub_pos.mpr hxy
  have hx1 : 1 ≤ x := hx
  dsimp [lvScalarPot]
  nlinarith

/-- Elementary bound `ln x ≤ x / 2` for all `x > 0`. -/
theorem log_le_half_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (half_pos hx)
  have h2 := Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)
  rw [Real.log_div hx.ne' two_ne_zero] at h1
  linarith

/-- Lower and upper positive bounds on `{x > 0 | c ≤ lvScalarPot x}`: whenever `c ≤ -1`,
`exp c ≤ x ≤ -2 * c`. -/
theorem mem_Icc_of_le_lvScalarPot {c x : ℝ} (hx : 0 < x) (hc : c ≤ lvScalarPot x) :
    Real.exp c ≤ x ∧ x ≤ -2 * c := by
  have hhalf : Real.log x ≤ x / 2 := log_le_half_of_pos hx
  dsimp [lvScalarPot] at hc
  refine ⟨?_, by linarith⟩
  have hlog_ge : c ≤ Real.log x := by linarith
  calc Real.exp c ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr hlog_ge
    _ = x := Real.exp_log hx

/-- Coercivity below 1: for any `c : ℝ`, `lvScalarPot (Real.exp (c - 1)) < c`. -/
theorem lvScalarPot_exp_sub_one_lt {c : ℝ} :
    lvScalarPot (Real.exp (c - 1)) < c := by
  dsimp [lvScalarPot]
  rw [Real.log_exp]
  have hpos : 0 < Real.exp (c - 1) := Real.exp_pos _
  linarith

/-- Coercivity above 1: for any `c ≤ -1`, `lvScalarPot (2 - 2 * c) < c`. -/
theorem lvScalarPot_two_sub_two_mul_lt {c : ℝ} (hc : c ≤ -1) :
    lvScalarPot (2 - 2 * c) < c := by
  have hpos : 0 < 2 - 2 * c := by linarith
  have hhalf := log_le_half_of_pos hpos
  dsimp [lvScalarPot]; linarith

end ScalarLogLinear

/-! ## 2. Paper `V_LV` vs. Weighted Invariant `lvEnergy` and Erratum #2 -/

section LotkaVolterraEnergy

/-- The unweighted Lotka--Volterra function written in Section 3.2 of the paper:
`V_LV(N_v, D) = ln N_v - N_v + ln D - D`. -/
noncomputable def paperLVEnergy (Nv D : ℝ) : ℝ :=
  lvScalarPot Nv + lvScalarPot D

/-- The paper's sublevel set `Ω⁺_{k₀}` as literally defined in Section 3.2. -/
def paperOmegaPlus (k₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 5)) :=
  {X ∈ ODE.nonnegOrthant (Fin 5) | X 0 + X 1 ≤ 1 ∧ paperLVEnergy (X 2 + X 3) (X 4) ≤ k₀}

/-- The weighted Lotka--Volterra conserved energy `V_LV^{μ_D}(N_v, D) = μ_D (ln N_v - N_v) +
(ln D - D)` for the nondimensional Lotka--Volterra subsystem `(3.3a)`. -/
noncomputable def lvEnergy (μ_D Nv D : ℝ) : ℝ :=
  μ_D * lvScalarPot Nv + lvScalarPot D

theorem lvEnergy_def (μ_D Nv D : ℝ) : lvEnergy μ_D Nv D = μ_D * lvScalarPot Nv + lvScalarPot D :=
  rfl

/-- Global upper bound `lvEnergy μ_D N_v D ≤ -(μ_D + 1)` on `(0, ∞) × (0, ∞)`. -/
theorem lvEnergy_le_neg_add_one {μ_D Nv D : ℝ} (hμD : 0 < μ_D) (hNv : 0 < Nv) (hD : 0 < D) :
    lvEnergy μ_D Nv D ≤ -(μ_D + 1) := by
  have h1 := lvScalarPot_le_neg_one hNv
  have h2 := lvScalarPot_le_neg_one hD
  dsimp [lvEnergy]; nlinarith

/-- `lvEnergy μ_D N_v D = -(μ_D + 1)` if and only if `(N_v, D) = (1, 1)`. -/
theorem lvEnergy_eq_neg_add_one_iff {μ_D Nv D : ℝ} (hμD : 0 < μ_D) (hNv : 0 < Nv) (hD : 0 < D) :
    lvEnergy μ_D Nv D = -(μ_D + 1) ↔ Nv = 1 ∧ D = 1 := by
  constructor
  · intro h
    have h1 := lvScalarPot_le_neg_one hNv
    have h2 := lvScalarPot_le_neg_one hD
    have he1 : lvScalarPot Nv = -1 := by dsimp [lvEnergy] at h; nlinarith
    have he2 : lvScalarPot D = -1 := by dsimp [lvEnergy] at h; nlinarith
    exact ⟨(lvScalarPot_eq_neg_one_iff hNv).mp he1, (lvScalarPot_eq_neg_one_iff hD).mp he2⟩
  · rintro ⟨rfl, rfl⟩
    simp [lvEnergy, lvScalarPot]; ring

/-- Along any positive solution of `(3.3)` on `[0, T]`, the derivative of `paperLVEnergy` is
`(p.μ_D - 1) * (N_v(t) - 1) * (1 - D(t))`, whereas the derivative of `lvEnergy p.μ_D` is `0`. -/
theorem hasDerivWithinAt_paperLVEnergy_and_lvEnergy {p : DimlessParameters} {T : ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hX_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (dimlessField p (X t)) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hNv : 0 < X t 2 + X t 3) (hD : 0 < X t 4) :
    HasDerivWithinAt (fun r ↦ paperLVEnergy (X r 2 + X r 3) (X r 4))
      ((p.μ_D - 1) * (X t 2 + X t 3 - 1) * (1 - X t 4)) (Icc 0 T) t ∧
    HasDerivWithinAt (fun r ↦ lvEnergy p.μ_D (X r 2 + X r 3) (X r 4)) 0 (Icc 0 T) t := by
  have hd2 := (EuclideanSpace.proj (2 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
    |>.hasFDerivAt.comp_hasDerivWithinAt t (hX_deriv t ht)
  have hd3 := (EuclideanSpace.proj (3 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
    |>.hasFDerivAt.comp_hasDerivWithinAt t (hX_deriv t ht)
  have hd4 := (EuclideanSpace.proj (4 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
    |>.hasFDerivAt.comp_hasDerivWithinAt t (hX_deriv t ht)
  have hNv_d : HasDerivWithinAt (fun r ↦ X r 2 + X r 3)
      ((1 - X t 4) * (X t 2 + X t 3)) (Icc 0 T) t := by
    refine (hd2.add hd3).congr_deriv ?_
    change (dimlessField p (X t)) 2 + (dimlessField p (X t)) 3 = _
    simp only [dimlessField_2, dimlessField_3]; ring
  have hD_d : HasDerivWithinAt (fun r ↦ X r 4)
      (p.μ_D * (X t 2 + X t 3 - 1) * X t 4) (Icc 0 T) t := by
    refine hd4.congr_deriv ?_
    change (dimlessField p (X t)) 4 = _
    simp only [dimlessField_4]; ring
  have hpot_Nv : HasDerivWithinAt (fun r ↦ lvScalarPot (X r 2 + X r 3))
      (((1 - X t 4) * (X t 2 + X t 3)) / (X t 2 + X t 3) - (1 - X t 4) * (X t 2 + X t 3))
      (Icc 0 T) t :=
    (hNv_d.log hNv.ne').sub hNv_d
  have hpot_D : HasDerivWithinAt (fun r ↦ lvScalarPot (X r 4))
      ((p.μ_D * (X t 2 + X t 3 - 1) * X t 4) / X t 4 - p.μ_D * (X t 2 + X t 3 - 1) * X t 4)
      (Icc 0 T) t :=
    (hD_d.log hD.ne').sub hD_d
  have hNv_ne := hNv.ne'
  have hD_ne := hD.ne'
  refine ⟨?_, ?_⟩
  · refine (hpot_Nv.add hpot_D).congr_deriv ?_
    field_simp; ring
  · refine ((hpot_Nv.const_mul p.μ_D).add hpot_D).congr_deriv ?_
    field_simp; ring

/-- Conservation of `lvEnergy p.μ_D` along any global solution of `(3.3)` with `N_v(0) > 0` and
`D(0) > 0`. -/
theorem lvEnergy_const_along_dimlessSol {p : DimlessParameters}
    {X : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hX : ODE.IsGlobalForwardODESol (dimlessField p) univ (X 0) X)
    (hNv0 : 0 < X 0 2 + X 0 3) (hD0 : 0 < X 0 4) :
    ∀ t ∈ Ici 0,
      lvEnergy p.μ_D (X t 2 + X t 3) (X t 4) = lvEnergy p.μ_D (X 0 2 + X 0 3) (X 0 4) := by
  intro t ht
  have hNv_pos : ∀ s ∈ Icc 0 t, 0 < X s 2 + X s 3 := by
    intro s hs
    rw [dimless_Nv_eq_init_mul_exp ht (hX.continuousOn.mono Icc_subset_Ici_self)
      (fun r hr ↦ (hX.hasDerivWithinAt hr.1).mono Icc_subset_Ici_self) s hs]
    exact mul_pos hNv0 (Real.exp_pos _)
  have hD_pos : ∀ s ∈ Icc 0 t, 0 < X s 4 := by
    intro s hs
    rw [dimless_D_eq_init_mul_exp ht (hX.continuousOn.mono Icc_subset_Ici_self)
      (fun r hr ↦ (hX.hasDerivWithinAt hr.1).mono Icc_subset_Ici_self) s hs]
    exact mul_pos hD0 (Real.exp_pos _)
  let E : ℝ → ℝ := fun r ↦ lvEnergy p.μ_D (X r 2 + X r 3) (X r 4)
  have hE_deriv : ∀ s ∈ Icc 0 t, HasDerivWithinAt E 0 (Icc 0 t) s := fun s hs ↦
    (hasDerivWithinAt_paperLVEnergy_and_lvEnergy
      (fun r hr ↦ (hX.hasDerivWithinAt hr.1).mono Icc_subset_Ici_self) hs
      (hNv_pos s hs) (hD_pos s hs)).2
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  · exact (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hE_deriv s hs).differentiableWithinAt)
      (fun s hs ↦ by ext; exact (hE_deriv s hs).derivWithin (uniqueDiffOn_Icc ht_pos s hs))
      ⟨ht_pos.le, le_rfl⟩ ⟨le_rfl, ht_pos.le⟩

/-- **Erratum #2a (Non-invariance of unweighted `paperLVEnergy` for Table 1 parameters)**:
For the Table 1 parameter set (where `μ̂_D = 12 ≠ 1`), along the global trajectory starting at
`X₀ = (1/2, 0, 2, 0, 1/2)`, `paperLVEnergy` has strictly positive initial derivative `11 / 2 > 0`
and strictly increases above its initial value, so `{X | paperLVEnergy ≤ paperLVEnergy 2 (1/2)}`
is not positively invariant. -/
theorem erratum2_paperLVEnergy_not_invariant :
    let p := table1DimParameters.toDimless
    let X₀ := vec5 (1 / 2) 0 2 0 (1 / 2)
    ∃ X : ℝ → EuclideanSpace ℝ (Fin 5),
      ODE.IsGlobalForwardODESol (dimlessField p) univ X₀ X ∧
      HasDerivWithinAt (fun r ↦ paperLVEnergy (X r 2 + X r 3) (X r 4)) (11 / 2) (Icc 0 1) 0 ∧
      ∃ t ∈ Ici 0, paperLVEnergy (X₀ 2 + X₀ 3) (X₀ 4) < paperLVEnergy (X t 2 + X t 3) (X t 4) := by
  intro p X₀
  have hp : p.IsPositive := table1DimParameters_isPositive.toDimless_isPositive
  have hX0 : X₀ ∈ ODE.nonnegOrthant (Fin 5) :=
    vec5_mem_nonnegOrthant_iff.mpr (by norm_num)
  obtain ⟨X, hX, _⟩ := existsUnique_globalForwardODESol_dimlessField hp hX0
  have hd0 := (hasDerivWithinAt_paperLVEnergy_and_lvEnergy
    (fun r hr ↦ (hX.hasDerivWithinAt hr.1).mono Icc_subset_Ici_self)
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    (by simp [hX.apply_zero, X₀])
    (by simp [hX.apply_zero, X₀])).1
  have hμD : p.μ_D = 12 := table1_toDimless_μ_D
  have hval : (p.μ_D - 1) * (X 0 2 + X 0 3 - 1) * (1 - X 0 4) = 11 / 2 := by
    simp [hX.apply_zero, X₀, hμD]; norm_num
  rw [hval] at hd0
  refine ⟨X, hX, hd0, ?_⟩
  have hsl := hasDerivWithinAt_iff_tendsto_slope.mp hd0
  have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1 \ {0}] 0,
      0 < (t - 0)⁻¹ * (paperLVEnergy (X t 2 + X t 3) (X t 4) -
        paperLVEnergy (X 0 2 + X 0 3) (X 0 4)) :=
    hsl.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 11 / 2))
  have hne : Filter.NeBot (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) := by
    have hsub : Ioc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 \ {0} := fun x hx ↦
      ⟨⟨hx.1.le, hx.2⟩, ne_of_gt hx.1⟩
    exact (nhdsWithin_Ioi_neBot le_rfl).mono
      (nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) hsub))
  obtain ⟨t, ht_ineq, ht_mem⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1.1 (Ne.symm ht_mem.2)
  rw [sub_zero] at ht_ineq
  refine ⟨t, ht_pos.le, ?_⟩
  have hdiff : 0 < paperLVEnergy (X t 2 + X t 3) (X t 4) -
      paperLVEnergy (X 0 2 + X 0 3) (X 0 4) := by
    by_contra hle
    have : t⁻¹ * (paperLVEnergy (X t 2 + X t 3) (X t 4) -
        paperLVEnergy (X 0 2 + X 0 3) (X 0 4)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht_pos.le) (not_lt.mp hle)
    linarith
  simpa [hX.apply_zero] using hdiff

/-- **Erratum #2b (Unboundedness of the paper's sublevel set `paperOmegaPlus k₀`)**:
For every `k₀ : ℝ`, the paper's sublevel set `paperOmegaPlus k₀` is unbounded in `ℝ⁵` (it
contains `(1, 0, R, 0, 1)` for arbitrarily large `R ≥ 2 - 2 * k₀`). -/
theorem erratum2_paperSublevel_unbounded (k₀ : ℝ) :
    ∀ B : ℝ, ∃ X ∈ paperOmegaPlus k₀, B < ‖X‖ := by
  intro B
  let R : ℝ := max (max B 0 + 1) (2 - 2 * k₀)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let X := vec5 1 0 R 0 1
  refine ⟨X, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact vec5_mem_nonnegOrthant_iff.mpr ⟨by norm_num, le_rfl, hR_pos.le, le_rfl, by norm_num⟩
  · simp [X]
  · simp only [X, vec5_2, vec5_3, vec5_4, add_zero, paperLVEnergy, lvScalarPot,
      Real.log_one, zero_sub]
    have hhalf := log_le_half_of_pos hR_pos
    have hR2 : 2 - 2 * k₀ ≤ R := le_max_right _ _
    linarith
  · have hnorm : R ≤ ‖X‖ := by
      simpa [X, abs_of_pos hR_pos] using PiLp.norm_apply_le X 2
    have hB : B < R := by
      have : max B 0 + 1 ≤ R := le_max_left _ _
      linarith [le_max_left B 0]
    exact hB.trans_le hnorm

end LotkaVolterraEnergy

/-! ## 3. Compact Positively Invariant Superlevel Sets `omegaPlus μ_D k₀` -/

section OmegaPlus

/-- The repaired compact positively invariant ecological trapping region
`Ω⁺(μ_D, k₀) = {X ∈ ℝ⁵_+ | S_h + I_h ≤ 1, S_v + I_v > 0, D > 0, k₀ ≤ V_LV^{μ_D}(S_v + I_v, D)}`. -/
def omegaPlus (μ_D k₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 5)) :=
  {X ∈ ODE.nonnegOrthant (Fin 5) |
    X 0 + X 1 ≤ 1 ∧ 0 < X 2 + X 3 ∧ 0 < X 4 ∧ k₀ ≤ lvEnergy μ_D (X 2 + X 3) (X 4)}

theorem mem_omegaPlus_iff {μ_D k₀ : ℝ} {X : EuclideanSpace ℝ (Fin 5)} :
    X ∈ omegaPlus μ_D k₀ ↔
      X ∈ ODE.nonnegOrthant (Fin 5) ∧ X 0 + X 1 ≤ 1 ∧
      0 < X 2 + X 3 ∧ 0 < X 4 ∧ k₀ ≤ lvEnergy μ_D (X 2 + X 3) (X 4) := Iff.rfl

/-- Explicit positive lower and upper bounds on `N_v = S_v + I_v` and `D` inside `omegaPlus`. -/
theorem omegaPlus_coords_bounded {μ_D k₀ : ℝ} (hμD : 0 < μ_D) {X : EuclideanSpace ℝ (Fin 5)}
    (hX : X ∈ omegaPlus μ_D k₀) :
    Real.exp ((k₀ + 1) / μ_D) ≤ X 2 + X 3 ∧ X 2 + X 3 ≤ -2 * ((k₀ + 1) / μ_D) ∧
    Real.exp (k₀ + μ_D) ≤ X 4 ∧ X 4 ≤ -2 * (k₀ + μ_D) := by
  obtain ⟨_, _, hNv, hD, hk⟩ := hX
  have hpotNv := lvScalarPot_le_neg_one hNv
  have hpotD := lvScalarPot_le_neg_one hD
  have hcNv : (k₀ + 1) / μ_D ≤ lvScalarPot (X 2 + X 3) := by
    rw [div_le_iff₀ hμD]; dsimp [lvEnergy] at hk; linarith
  have hcD : k₀ + μ_D ≤ lvScalarPot (X 4) := by
    dsimp [lvEnergy] at hk; nlinarith
  have bNv := mem_Icc_of_le_lvScalarPot hNv hcNv
  have bD := mem_Icc_of_le_lvScalarPot hD hcD
  exact ⟨bNv.1, bNv.2, bD.1, bD.2⟩

/-- `omegaPlus μ_D k₀` is compact in `ℝ⁵` for every `μ_D > 0` and `k₀ : ℝ`. -/
theorem isCompact_omegaPlus {μ_D k₀ : ℝ} (hμD : 0 < μ_D) : IsCompact (omegaPlus μ_D k₀) := by
  let a_v := Real.exp ((k₀ + 1) / μ_D)
  let b_v := max 1 (-2 * ((k₀ + 1) / μ_D))
  let a_D := Real.exp (k₀ + μ_D)
  let b_D := max 1 (-2 * (k₀ + μ_D))
  let B := max 1 (max b_v b_D)
  have hsub : omegaPlus μ_D k₀ ⊆ ODE.boxCube (Fin 5) 0 B := by
    intro X hX
    have hb := omegaPlus_coords_bounded hμD hX
    obtain ⟨hnn, hH, _, _, _⟩ := hX
    intro i; refine ⟨hnn i, ?_⟩
    fin_cases i
    · exact (by linarith [hnn 1] : X 0 ≤ X 0 + X 1).trans (hH.trans (le_max_left _ _))
    · exact (by linarith [hnn 0] : X 1 ≤ X 0 + X 1).trans (hH.trans (le_max_left _ _))
    · exact (by linarith [hnn 3] : X 2 ≤ X 2 + X 3).trans
        (hb.2.1.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
    · exact (by linarith [hnn 2] : X 3 ≤ X 2 + X 3).trans
        (hb.2.1.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
    · exact hb.2.2.2.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine (isCompact_boxCube5 0 B).of_isClosed_subset ?_ hsub
  have heq : omegaPlus μ_D k₀ =
      ODE.boxCube (Fin 5) 0 B ∩ ({X : EuclideanSpace ℝ (Fin 5) | X 0 + X 1 ≤ 1} ∩
        ({X : EuclideanSpace ℝ (Fin 5) | a_v ≤ X 2 + X 3 ∧ a_D ≤ X 4} ∩
          (fun X : EuclideanSpace ℝ (Fin 5) ↦ lvEnergy μ_D (X 2 + X 3) (X 4)) ⁻¹' Ici k₀)) := by
    ext X
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ici]
    refine ⟨fun hX ↦ ⟨hsub hX, hX.2.1, ⟨(omegaPlus_coords_bounded hμD hX).1,
      (omegaPlus_coords_bounded hμD hX).2.2.1⟩, hX.2.2.2.2⟩, ?_⟩
    rintro ⟨hbox, hH, ⟨haNv, haD⟩, hk⟩
    exact ⟨fun i ↦ (hbox i).1, hH, (Real.exp_pos _).trans_le haNv,
      (Real.exp_pos _).trans_le haD, hk⟩
  rw [heq]
  have hc (i : Fin 5) : Continuous (fun X : EuclideanSpace ℝ (Fin 5) ↦ X i) :=
    (EuclideanSpace.proj i).continuous
  have hcl_H : IsClosed {X : EuclideanSpace ℝ (Fin 5) | X 0 + X 1 ≤ 1} :=
    isClosed_le ((hc 0).add (hc 1)) continuous_const
  have hcl_Nv : IsClosed {X : EuclideanSpace ℝ (Fin 5) | a_v ≤ X 2 + X 3} :=
    isClosed_le continuous_const ((hc 2).add (hc 3))
  have hcl_D : IsClosed {X : EuclideanSpace ℝ (Fin 5) | a_D ≤ X 4} :=
    isClosed_le continuous_const (hc 4)
  have hcl_E : IsClosed ({X : EuclideanSpace ℝ (Fin 5) | a_v ≤ X 2 + X 3 ∧ a_D ≤ X 4} ∩
      (fun X : EuclideanSpace ℝ (Fin 5) ↦ lvEnergy μ_D (X 2 + X 3) (X 4)) ⁻¹' Ici k₀) := by
    have hcontOn : ContinuousOn (fun X : EuclideanSpace ℝ (Fin 5) ↦ lvEnergy μ_D (X 2 + X 3) (X 4))
        {X | a_v ≤ X 2 + X 3 ∧ a_D ≤ X 4} := by
      have hNv_ne : ∀ X ∈ {X : EuclideanSpace ℝ (Fin 5) | a_v ≤ X 2 + X 3 ∧ a_D ≤ X 4},
          X 2 + X 3 ≠ 0 := fun _ h ↦ ((Real.exp_pos _).trans_le h.1).ne'
      have hD_ne : ∀ X ∈ {X : EuclideanSpace ℝ (Fin 5) | a_v ≤ X 2 + X 3 ∧ a_D ≤ X 4},
          X 4 ≠ 0 := fun _ h ↦ ((Real.exp_pos _).trans_le h.2).ne'
      have h1 : ContinuousOn (fun X : EuclideanSpace ℝ (Fin 5) ↦ lvScalarPot (X 2 + X 3))
          {X | a_v ≤ X 2 + X 3 ∧ a_D ≤ X 4} :=
        (((hc 2).add (hc 3)).continuousOn.log hNv_ne).sub ((hc 2).add (hc 3)).continuousOn
      have h2 : ContinuousOn (fun X : EuclideanSpace ℝ (Fin 5) ↦ lvScalarPot (X 4))
          {X | a_v ≤ X 2 + X 3 ∧ a_D ≤ X 4} :=
        ((hc 4).continuousOn.log hD_ne).sub (hc 4).continuousOn
      exact (continuousOn_const.mul h1).add h2
    exact hcontOn.preimage_isClosed_of_isClosed (hcl_Nv.inter hcl_D) isClosed_Ici
  exact (ODE.isClosed_boxCube (Fin 5) 0 B).inter (hcl_H.inter hcl_E)

/-- **Positive invariance of `omegaPlus p.μ_D k₀`**: every global solution of `(3.3)` starting in
`omegaPlus p.μ_D k₀` remains in `omegaPlus p.μ_D k₀` for all `t ≥ 0`. -/
theorem omegaPlus_invariant {p : DimlessParameters} (hp : p.IsPositive) {k₀ : ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hX : ODE.IsGlobalForwardODESol (dimlessField p) univ (X 0) X)
    (hX0 : X 0 ∈ omegaPlus p.μ_D k₀) :
    ∀ t ∈ Ici 0, X t ∈ omegaPlus p.μ_D k₀ := by
  intro t ht
  obtain ⟨hnn0, hH0, hNv0, hD0, hk0⟩ := hX0
  have hnn := dimlessSol_mem_nonnegOrthant_on_Ici hp hX hnn0 t ht
  have hH_le := dimless_human_sum_le hp ht (hX.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hX.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self) hnn0 t ⟨ht, le_rfl⟩
  have hH : X t 0 + X t 1 ≤ 1 := hH_le.trans (max_le le_rfl hH0)
  have hNv : 0 < X t 2 + X t 3 := by
    rw [dimless_Nv_eq_init_mul_exp_Ici hX t ht]
    exact mul_pos hNv0 (Real.exp_pos _)
  have hD : 0 < X t 4 := by
    rw [dimless_D_eq_init_mul_exp_Ici hX t ht]
    exact mul_pos hD0 (Real.exp_pos _)
  have hE : k₀ ≤ lvEnergy p.μ_D (X t 2 + X t 3) (X t 4) := by
    rw [lvEnergy_const_along_dimlessSol hX hNv0 hD0 t ht]
    exact hk0
  exact ⟨hnn, hH, hNv, hD, hE⟩

/-- Sharp invariant bounds `(a_v, b_v)` and `(a_D, b_D)` on `omegaPlus μ_D k₀` for any
`k₀ < -(μ_D + 1)`: `0 < a_v < 1 < b_v`, `0 < a_D < 1 < b_D`, every `X ∈ omegaPlus μ_D k₀` satisfies
`a_v ≤ X 2 + X 3 ≤ b_v` and `a_D ≤ X 4 ≤ b_D`, and `b_v / a_D → +∞` as `k₀ → -∞`. -/
theorem exists_sharp_omegaPlus_bounds {μ_D k₀ : ℝ} (hμD : 0 < μ_D) (hk₀ : k₀ < -(μ_D + 1)) :
    ∃ a_v b_v a_D b_D : ℝ,
      0 < a_v ∧ a_v < 1 ∧ 1 < b_v ∧
      0 < a_D ∧ a_D < 1 ∧ 1 < b_D ∧
      Real.exp (-(k₀ + μ_D)) ≤ b_v / a_D ∧
      ∀ X ∈ omegaPlus μ_D k₀, a_v ≤ X 2 + X 3 ∧ X 2 + X 3 ≤ b_v ∧ a_D ≤ X 4 ∧ X 4 ≤ b_D := by
  let a_v := Real.exp ((k₀ + 1) / μ_D)
  let b_v := -2 * ((k₀ + 1) / μ_D)
  let a_D := Real.exp (k₀ + μ_D)
  let b_D := -2 * (k₀ + μ_D)
  have hdiv_lt : (k₀ + 1) / μ_D < -1 := (div_lt_iff₀ hμD).mpr (by linarith)
  have hneg_div : (k₀ + 1) / μ_D < 0 := by linarith
  have hneg2 : k₀ + μ_D < 0 := by linarith
  refine ⟨a_v, b_v, a_D, b_D,
    Real.exp_pos _, Real.exp_lt_one_iff.mpr hneg_div,
    by dsimp [b_v]; linarith,
    Real.exp_pos _, Real.exp_lt_one_iff.mpr hneg2,
    by dsimp [b_D]; linarith, ?_, fun X hX ↦ ?_⟩
  · have hb_ge1 : 1 ≤ b_v := by dsimp [b_v]; linarith
    have ha_eq : Real.exp (-(k₀ + μ_D)) = 1 / a_D := by
      rw [one_div, ← Real.exp_neg]
    rw [ha_eq]
    exact div_le_div_of_nonneg_right hb_ge1 (Real.exp_pos _).le
  · obtain ⟨h1, h2, h3, h4⟩ := omegaPlus_coords_bounded hμD hX
    exact ⟨h1, h2, h3, h4⟩

end OmegaPlus

/-! ## 4. Two-Dimensional Metzler Differential Inequality Comparison -/

section MetzlerComparison

/-- Negative-part square derivative `d/dr (min r 0)^2 = 2 * min r 0`. -/
private lemma hasDerivAt_sq_min_zero' (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Iio_mem_nhds hr] with s hs; simp [min_eq_left hs.le]
    rw [min_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq h_ev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin_le : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [min_eq_left h0]
      · rw [min_eq_right h0, abs_zero]; exact abs_nonneg h
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmin_le hmin_le (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; simp [min_eq_right hs.le]
    rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h_ev

/-- **Kamke--Müller comparison principle for `2 × 2` Metzler systems**: if `m₁₂ ≥ 0`, `m₂₁ ≥ 0`,
`y₁(0) ≤ z₁(0)`, `y₂(0) ≤ z₂(0)`, `ẏ₁ ≤ m₁₁ y₁ + m₁₂ y₂`, `ẏ₂ ≤ m₂₁ y₁ + m₂₂ y₂`, and
`ż = M z` on `[0, ∞)`, then `y₁(t) ≤ z₁(t)` and `y₂(t) ≤ z₂(t)` for all `t ≥ 0`. -/
theorem metzler2_comparison {m₁₁ m₁₂ m₂₁ m₂₂ : ℝ} (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁)
    {y₁ y₂ z₁ z₂ : ℝ → ℝ}
    (hy₁_cont : ContinuousOn y₁ (Ici 0)) (hy₂_cont : ContinuousOn y₂ (Ici 0))
    (hz₁_cont : ContinuousOn z₁ (Ici 0)) (hz₂_cont : ContinuousOn z₂ (Ici 0))
    (hy₁_deriv : ∀ t ∈ Ioi 0, ∃ d₁ : ℝ, HasDerivAt y₁ d₁ t ∧ d₁ ≤ m₁₁ * y₁ t + m₁₂ * y₂ t)
    (hy₂_deriv : ∀ t ∈ Ioi 0, ∃ d₂ : ℝ, HasDerivAt y₂ d₂ t ∧ d₂ ≤ m₂₁ * y₁ t + m₂₂ * y₂ t)
    (hz₁_deriv : ∀ t ∈ Ioi 0, HasDerivAt z₁ (m₁₁ * z₁ t + m₁₂ * z₂ t) t)
    (hz₂_deriv : ∀ t ∈ Ioi 0, HasDerivAt z₂ (m₂₁ * z₁ t + m₂₂ * z₂ t) t)
    (h0₁ : y₁ 0 ≤ z₁ 0) (h0₂ : y₂ 0 ≤ z₂ 0) :
    ∀ t ∈ Ici 0, y₁ t ≤ z₁ t ∧ y₂ t ≤ z₂ t := by
  let w₁ : ℝ → ℝ := fun t ↦ z₁ t - y₁ t
  let w₂ : ℝ → ℝ := fun t ↦ z₂ t - y₂ t
  let E : ℝ → ℝ := fun t ↦ (min (w₁ t) 0) ^ 2 + (min (w₂ t) 0) ^ 2
  let L : ℝ := 2 * (|m₁₁| + m₁₂ + m₂₁ + |m₂₂|)
  intro t ht
  have hw₁_cont : ContinuousOn w₁ (Icc 0 t) := (hz₁_cont.sub hy₁_cont).mono Icc_subset_Ici_self
  have hw₂_cont : ContinuousOn w₂ (Icc 0 t) := (hz₂_cont.sub hy₂_cont).mono Icc_subset_Ici_self
  have hE_cont : ContinuousOn E (Icc 0 t) := by fun_prop
  have hE_zero_0 : E 0 = 0 := by
    simp [E, w₁, w₂, min_eq_right (sub_nonneg.mpr h0₁), min_eq_right (sub_nonneg.mpr h0₂)]
  have hE_diff : ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ E s := by
    intro s hs
    obtain ⟨d₁, hd₁, _⟩ := hy₁_deriv s hs.1
    obtain ⟨d₂, hd₂, _⟩ := hy₂_deriv s hs.1
    exact (((hasDerivAt_sq_min_zero' (w₁ s)).comp s ((hz₁_deriv s hs.1).sub hd₁)).add
      ((hasDerivAt_sq_min_zero' (w₂ s)).comp s ((hz₂_deriv s hs.1).sub hd₂))).differentiableAt
  have hE_ineq : ∀ s ∈ Ioo 0 t, deriv E s ≤ L * E s := by
    intro s hs
    obtain ⟨d₁, hd₁, hle₁⟩ := hy₁_deriv s hs.1
    obtain ⟨d₂, hd₂, hle₂⟩ := hy₂_deriv s hs.1
    have hEd := ((hasDerivAt_sq_min_zero' (w₁ s)).comp s ((hz₁_deriv s hs.1).sub hd₁)).add
      ((hasDerivAt_sq_min_zero' (w₂ s)).comp s ((hz₂_deriv s hs.1).sub hd₂))
    have hEd_eq : deriv E s =
        2 * min (w₁ s) 0 * (m₁₁ * z₁ s + m₁₂ * z₂ s - d₁) +
        2 * min (w₂ s) 0 * (m₂₁ * z₁ s + m₂₂ * z₂ s - d₂) := hEd.deriv
    rw [hEd_eq]
    set u₁ := min (w₁ s) 0
    set u₂ := min (w₂ s) 0
    have hu₁_nonpos : u₁ ≤ 0 := min_le_right _ _
    have hu₂_nonpos : u₂ ≤ 0 := min_le_right _ _
    have hu₁_mul_w₁ : u₁ * w₁ s = u₁ ^ 2 := by
      rcases le_total (w₁ s) 0 with h | h
      · simp [u₁, min_eq_left h, sq]
      · simp [u₁, min_eq_right h]
    have hu₂_mul_w₂ : u₂ * w₂ s = u₂ ^ 2 := by
      rcases le_total (w₂ s) 0 with h | h
      · simp [u₂, min_eq_left h, sq]
      · simp [u₂, min_eq_right h]
    have hdw₁ : m₁₁ * w₁ s + m₁₂ * w₂ s ≤ (m₁₁ * z₁ s + m₁₂ * z₂ s) - d₁ := by
      dsimp [w₁, w₂]; linarith
    have hdw₂ : m₂₁ * w₁ s + m₂₂ * w₂ s ≤ (m₂₁ * z₁ s + m₂₂ * z₂ s) - d₂ := by
      dsimp [w₁, w₂]; linarith
    have h1 : u₁ * ((m₁₁ * z₁ s + m₁₂ * z₂ s) - d₁) ≤ m₁₁ * u₁ ^ 2 + u₁ * (m₁₂ * w₂ s) := by
      have hm := mul_le_mul_of_nonpos_left hdw₁ hu₁_nonpos
      have hd : u₁ * (m₁₁ * w₁ s + m₁₂ * w₂ s) = m₁₁ * u₁ ^ 2 + u₁ * (m₁₂ * w₂ s) := by
        calc u₁ * (m₁₁ * w₁ s + m₁₂ * w₂ s) = m₁₁ * (u₁ * w₁ s) + u₁ * (m₁₂ * w₂ s) := by ring
          _ = m₁₁ * u₁ ^ 2 + u₁ * (m₁₂ * w₂ s) := by rw [hu₁_mul_w₁]
      linarith
    have h2 : u₂ * ((m₂₁ * z₁ s + m₂₂ * z₂ s) - d₂) ≤ u₂ * (m₂₁ * w₁ s) + m₂₂ * u₂ ^ 2 := by
      have hm := mul_le_mul_of_nonpos_left hdw₂ hu₂_nonpos
      have hd : u₂ * (m₂₁ * w₁ s + m₂₂ * w₂ s) = u₂ * (m₂₁ * w₁ s) + m₂₂ * u₂ ^ 2 := by
        calc u₂ * (m₂₁ * w₁ s + m₂₂ * w₂ s) = u₂ * (m₂₁ * w₁ s) + m₂₂ * (u₂ * w₂ s) := by ring
          _ = u₂ * (m₂₁ * w₁ s) + m₂₂ * u₂ ^ 2 := by rw [hu₂_mul_w₂]
      linarith
    have hcross₁ : u₁ * (m₁₂ * w₂ s) ≤ u₁ * (m₁₂ * u₂) :=
      mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hm₁₂) hu₁_nonpos
    have hcross₂ : u₂ * (m₂₁ * w₁ s) ≤ u₂ * (m₂₁ * u₁) :=
      mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hm₂₁) hu₂_nonpos
    have hdiag₁ : m₁₁ * u₁ ^ 2 ≤ |m₁₁| * (u₁ ^ 2 + u₂ ^ 2) := by
      have : m₁₁ * u₁ ^ 2 ≤ |m₁₁| * u₁ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self m₁₁) (sq_nonneg u₁)
      nlinarith [sq_nonneg u₂, abs_nonneg m₁₁]
    have hdiag₂ : m₂₂ * u₂ ^ 2 ≤ |m₂₂| * (u₁ ^ 2 + u₂ ^ 2) := by
      have : m₂₂ * u₂ ^ 2 ≤ |m₂₂| * u₂ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self m₂₂) (sq_nonneg u₂)
      nlinarith [sq_nonneg u₁, abs_nonneg m₂₂]
    have hamgm : 2 * (u₁ * u₂) ≤ u₁ ^ 2 + u₂ ^ 2 := by nlinarith [sq_nonneg (u₁ - u₂)]
    have hterm₁ : u₁ * (m₁₂ * u₂) ≤ m₁₂ * (u₁ ^ 2 + u₂ ^ 2) := by
      have : 2 * (u₁ * u₂) ≤ 2 * (u₁ ^ 2 + u₂ ^ 2) := by linarith [sq_nonneg u₁, sq_nonneg u₂]
      nlinarith
    have hterm₂ : u₂ * (m₂₁ * u₁) ≤ m₂₁ * (u₁ ^ 2 + u₂ ^ 2) := by
      have : 2 * (u₁ * u₂) ≤ 2 * (u₁ ^ 2 + u₂ ^ 2) := by linarith [sq_nonneg u₁, sq_nonneg u₂]
      nlinarith
    have hrhs : 2 * (|m₁₁| + m₁₂ + m₂₁ + |m₂₂|) * (u₁ ^ 2 + u₂ ^ 2) =
        2 * (|m₁₁| * (u₁ ^ 2 + u₂ ^ 2)) + 2 * (|m₂₂| * (u₁ ^ 2 + u₂ ^ 2)) +
          2 * (m₁₂ * (u₁ ^ 2 + u₂ ^ 2)) + 2 * (m₂₁ * (u₁ ^ 2 + u₂ ^ 2)) := by ring
    change 2 * u₁ * (m₁₁ * z₁ s + m₁₂ * z₂ s - d₁) + 2 * u₂ * (m₂₁ * z₁ s + m₂₂ * z₂ s - d₂) ≤
      2 * (|m₁₁| + m₁₂ + m₂₁ + |m₂₂|) * (u₁ ^ 2 + u₂ ^ 2)
    have hlhs : 2 * u₁ * (m₁₁ * z₁ s + m₁₂ * z₂ s - d₁) + 2 * u₂ * (m₂₁ * z₁ s + m₂₂ * z₂ s - d₂) =
        2 * (u₁ * ((m₁₁ * z₁ s + m₁₂ * z₂ s) - d₁)) +
          2 * (u₂ * ((m₂₁ * z₁ s + m₂₂ * z₂ s) - d₂)) := by ring
    linarith
  let g : ℝ → ℝ := fun s ↦ Real.exp (-L * s) * E s
  have hg_cont : ContinuousOn g (Icc 0 t) := by fun_prop
  have hg_diff : DifferentiableOn ℝ g (interior (Icc 0 t)) := by
    rw [interior_Icc]
    exact fun s hs ↦ (((hasDerivAt_id s).const_mul (-L)).exp.differentiableAt.mul
      (hE_diff s hs)).differentiableWithinAt
  have hg_anti : AntitoneOn g (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hg_cont hg_diff fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hd_exp : HasDerivAt (fun r ↦ Real.exp (-L * r)) (-L * Real.exp (-L * s)) s :=
      ((Real.hasDerivAt_exp (-L * s)).comp s ((hasDerivAt_id s).const_mul (-L))).congr_deriv
        (by simp [mul_comm])
    have hd_g : HasDerivAt g (-L * Real.exp (-L * s) * E s + Real.exp (-L * s) * deriv E s) s :=
      hd_exp.mul (hE_diff s hs).hasDerivAt
    rw [hd_g.deriv]
    have h1 : -L * Real.exp (-L * s) * E s + Real.exp (-L * s) * deriv E s =
        Real.exp (-L * s) * (deriv E s - L * E s) := by ring
    rw [h1]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hE_ineq s hs))
  have hEt : E t = 0 := by
    have hle0 : g t ≤ g 0 := hg_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    have hg0 : g 0 = 0 := by simp [g, hE_zero_0]
    have hnn_gt : 0 ≤ g t := mul_nonneg (Real.exp_pos _).le (by dsimp [E]; positivity)
    have hgt0 : Real.exp (-L * t) * E t = 0 := le_antisymm (hle0.trans_eq hg0) hnn_gt
    exact (mul_eq_zero.mp hgt0).resolve_left (Real.exp_pos _).ne'
  have hsq1 : (min (w₁ t) 0) ^ 2 = 0 := by
    have hnn1 : 0 ≤ (min (w₁ t) 0) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ (min (w₂ t) 0) ^ 2 := sq_nonneg _
    dsimp [E] at hEt; linarith
  have hsq2 : (min (w₂ t) 0) ^ 2 = 0 := by
    have hnn1 : 0 ≤ (min (w₁ t) 0) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ (min (w₂ t) 0) ^ 2 := sq_nonneg _
    dsimp [E] at hEt; linarith
  exact ⟨sub_nonneg.mp (min_eq_right_iff.mp (sq_eq_zero_iff.mp hsq1)),
    sub_nonneg.mp (min_eq_right_iff.mp (sq_eq_zero_iff.mp hsq2))⟩

end MetzlerComparison

end Papers.arxiv_2602_06178

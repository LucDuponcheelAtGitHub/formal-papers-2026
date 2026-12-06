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

public import Papers.arxiv_2602_06178.DiseaseFreeStability
public import PaperLib.Analysis.ODE.RouthHurwitz

/-!
# Propositions 3.2 & 3.3 (`\label{local stability}`, `\label{Stability}`) and Endemic Routh--Hurwitz

This module completes the formalization of Section 3.2 of Rocio Balderrama, Ignacio Ceresa Dussel,
and Constanza Sanchez de la Vega, *"Optimal Control Strategies for Epidemic Dynamics: Integrating
SIR-SI and Lotka--Volterra Models"*, arXiv:2602.06178v1, building on `DiseaseFreeStability`:

1. **Proposition 3.2 (`\label{local stability}`) across a full neighborhood of `E₂` in `ℝ⁵_+`**:
   - Removing any `S_h(0) + I_h(0) ≤ 1` half-space restriction, we prove full-neighborhood local
     exponential infective decay (`proposition_3_4_local_infective_decay`) together with
     `I_h(t) → 0`, `I_v(t) → 0`, and `S_h(t) → 1` on `{X₀ ∈ ℝ⁵_+ : ‖X₀ - eqTwo‖ < δ}` when
     `R₀ < 1`, using `dimless_human_sum_le` (`S_h(t) ≤ max 1 (S_h(0) + I_h(0)) ≤ 1 + ε`) and a
     perturbed `2 × 2` Metzler comparison matrix.
   - We assemble all nonlinear assertions of Proposition 3.2 into `proposition_3_2_local_stability`
     (nonlinear instability of `E₁`, nonlinear instability of `E₂` inside `Ω⁺_{k₀}` when `R₀ > 1`,
     and full 5D Lyapunov stability plus full-`ℝ⁵_+`-neighborhood infective eradication when
     `R₀ < 1`), and verify via `not_isLocallyAsymptoticallyStable_eqTwo` that `E₂` is Lyapunov
     stable rather than 5D asymptotically stable due to periodic Lotka--Volterra orbits.
2. **Ecological reproduction number `R₀(k₀)` and Proposition 3.3 (`\label{Stability}`)**:
   - Whenever `R₀(k₀) = ecoReproNumber p a_D b_v < 1`, `proposition_3_5_global_infective_stability`
     and `proposition_3_3_omegaPlus_stability` establish **both** full 5D Lyapunov stability of
     `E₂ = (1, 0, 1, 0, 1)` inside `Ω⁺_{k₀}` **and** uniform global exponential decay
     `I_h(t) + I_v(t) ≤ C e^{-α t} (I_h(0) + I_v(0))` together with `I_h(t) → 0`, `I_v(t) → 0`,
     and `S_h(t) → 1` across `Ω⁺_{k₀}`.
   - We prove non-vacuity of the `R₀(k₀) < 1` regime when `R₀ < 1`
     (`exists_omegaPlus_ecoReproNumber_lt_one_of_R0_lt_one`) and blow-up `R₀(k₀) > 1` as
     `k₀ → -∞` (`ecoReproNumber_large_k0_gt_one`).
3. **Endemic Jacobian `DF(Ēₑ)` Routh--Hurwitz criterion**: for `R₀ > 1`, the characteristic
   polynomial `(jacobianBarEe p).charpoly` factors into `(λ² + μ_D)(λ³ + a₁ λ² + a₂ λ + a₃)` with
   `a₁, a₂, a₃ > 0` and `a₃ < a₁ a₂`.
-/

@[expose] public section

open Filter Matrix Polynomial Real Set
open scoped Topology

namespace Papers.arxiv_2602_06178

/-! ## 1. Ecological Reproduction Number `R₀(k₀)` and Propositions 3.2 & 3.3 -/

section EcologicalAndLocalStability

/-- The ecological reproduction number `(3.6)` (`R₀(k₀) = (B_h B_v / (γ + μ_h)) * (b_v / a_D)`),
measuring the maximum vector density `b_v` over the minimum predator density `a_D` on `Ω⁺_{k₀}`. -/
noncomputable def ecoReproNumber (p : DimlessParameters) (a_D b_v : ℝ) : ℝ :=
  (p.B_h * p.B_v / (p.γ + p.μ_h)) * (b_v / a_D)

/-- The `2 × 2` Metzler comparison matrix `M` (`\label{matriz Metzler}`) in Proposition 3.3. -/
def ecoMetzlerMatrix (p : DimlessParameters) (a_D b_v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => -(p.γ + p.μ_h)
    | 0, 1 => p.B_h
    | 1, 0 => p.B_v * b_v
    | 1, 1 => -a_D

/-- Two-by-two Metzler comparison matrix `[[-(γ + μ_h), B_h s_max], [B_v b_v, -a_D]]` allowing
susceptible host perturbations `S_h(t) ≤ s_max` (including `s_max > 1` outside `S_h + I_h ≤ 1`). -/
def genInfectiveMetzler (p : DimlessParameters) (s_max a_D b_v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => -(p.γ + p.μ_h)
    | 0, 1 => p.B_h * s_max
    | 1, 0 => p.B_v * b_v
    | 1, 1 => -a_D

theorem ecoMetzlerMatrix_eq_genInfectiveMetzler (p : DimlessParameters) (a_D b_v : ℝ) :
    ecoMetzlerMatrix p a_D b_v = genInfectiveMetzler p 1 a_D b_v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ecoMetzlerMatrix, genInfectiveMetzler]

/-- Whenever `0 < a_D < b_v` (for instance `0 < a_D < 1 < b_v` in `Ω⁺_{k₀}` with
`k₀ < -(μ_D + 1)`), `R₀² < R₀(k₀)`. -/
theorem basicReproNumber_sq_lt_ecoReproNumber {p : DimlessParameters} (hp : p.IsPositive)
    {a_D b_v : ℝ} (haD : 0 < a_D) (hab : a_D < b_v) :
    basicReproNumber p ^ 2 < ecoReproNumber p a_D b_v := by
  rw [basicReproNumber_sq hp, ecoReproNumber]
  have h1 : 1 < b_v / a_D := (one_lt_div haD).mpr hab
  have hgm := hp.gamma_add_mu_h_pos
  have ⟨_, _, hBh, hBv, _⟩ := hp
  have hpos : 0 < p.B_h * p.B_v / (p.γ + p.μ_h) := div_pos (mul_pos hBh hBv) hgm
  nlinarith

/-- Whenever `0 < a_D ≤ b_v`, `R₀² ≤ R₀(k₀)`; in particular `R₀(k₀) < 1` implies `R₀ < 1`. -/
theorem basicReproNumber_lt_one_of_ecoReproNumber_lt_one {p : DimlessParameters} (hp : p.IsPositive)
    {a_D b_v : ℝ} (haD : 0 < a_D) (hab : a_D ≤ b_v) (hR0k : ecoReproNumber p a_D b_v < 1) :
    basicReproNumber p < 1 := by
  have h1 : 1 ≤ b_v / a_D := (one_le_div haD).mpr hab
  have hgm := hp.gamma_add_mu_h_pos
  have ⟨_, _, hBh, hBv, _⟩ := hp
  have hpos : 0 < p.B_h * p.B_v / (p.γ + p.μ_h) := div_pos (mul_pos hBh hBv) hgm
  have hsq : basicReproNumber p ^ 2 < 1 := by
    rw [basicReproNumber_sq hp]
    unfold ecoReproNumber at hR0k
    nlinarith
  have hnn : 0 ≤ basicReproNumber p := Real.sqrt_nonneg _
  nlinarith

/-- The `2 × 2` Metzler matrix `M` has negative trace and positive determinant iff `R₀(k₀) < 1`,
so `M` is Hurwitz stable if and only if `R₀(k₀) < 1`. -/
theorem ecoMetzlerMatrix_isHurwitzStable_iff {p : DimlessParameters} (hp : p.IsPositive)
    {a_D b_v : ℝ} (haD : 0 < a_D) :
    (ecoMetzlerMatrix p a_D b_v).IsHurwitzStable ↔ ecoReproNumber p a_D b_v < 1 := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  have hgm := hp.gamma_add_mu_h_pos
  have htr : (ecoMetzlerMatrix p a_D b_v).trace < 0 := by
    simp only [Matrix.trace_fin_two, ecoMetzlerMatrix, Matrix.of_apply]
    linarith
  have hdet : (ecoMetzlerMatrix p a_D b_v).det = (p.γ + p.μ_h) * a_D - p.B_h * (p.B_v * b_v) := by
    simp only [Matrix.det_fin_two, ecoMetzlerMatrix, Matrix.of_apply]
    ring
  rw [hdet, ecoReproNumber]
  constructor
  · rintro ⟨_, hpos⟩
    rw [div_mul_div_comm, div_lt_one (mul_pos hgm haD)]
    linarith
  · intro hlt
    rw [div_mul_div_comm, div_lt_one (mul_pos hgm haD)] at hlt
    exact ⟨htr, by linarith⟩

private lemma isHurwitzStable_toEuclideanLin_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.toEuclideanLin M).toContinuousLinearMap.IsHurwitzStable ↔ M.IsHurwitzStable := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearEquiv
  have hconj : (e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)) ∘L
      (Matrix.toEuclideanLin M).toContinuousLinearMap ∘L
      (e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      LinearMap.toContinuousLinearMap M.mulVecLin := by
    ext v i
    simp [e, Matrix.toEuclideanLin]
  have hiff := ContinuousLinearMap.isHurwitzStable_conj_iff e
    (A := (Matrix.toEuclideanLin M).toContinuousLinearMap)
  rw [← hiff, hconj, Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff]

/-- Master `2 × 2` Metzler comparison and asymptotic limit theorem: whenever
`genInfectiveMetzler p s_max a_D b_v` is Hurwitz stable (`0 ≤ s_max`, `0 ≤ b_v`), there exist
uniform constants `C > 0` and `α > 0` such that along every global forward trajectory in `ℝ⁵_+`
with `S_h(s) ≤ s_max`, `S_v(s) ≤ b_v`, and `a_D ≤ D(s)` on `[0, ∞)`, `I_h(t) + I_v(t)` decays
exponentially and `(S_h(t), I_h(t), I_v(t)) → (1, 0, 0)`. -/
private lemma infective_decay_and_limits_of_genMetzler {p : DimlessParameters} (hp : p.IsPositive)
    {s_max a_D b_v : ℝ} (hs_max : 0 ≤ s_max) (hb_v : 0 ≤ b_v)
    (hM : (genInfectiveMetzler p s_max a_D b_v).IsHurwitzStable) :
    ∃ (C α : ℝ), 0 < C ∧ 0 < α ∧
      ∀ {X : ℝ → EuclideanSpace ℝ (Fin 5)},
        ODE.IsGlobalForwardODESol (dimlessField p) univ (X 0) X →
        X 0 ∈ ODE.nonnegOrthant (Fin 5) →
        (∀ s ∈ Ici 0, X s 0 ≤ s_max ∧ X s 2 ≤ b_v ∧ a_D ≤ X s 4) →
        (∀ t ∈ Ici 0, X t 1 + X t 3 ≤ C * Real.exp (-α * t) * (X 0 1 + X 0 3)) ∧
        Tendsto (fun t ↦ X t 1) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ X t 3) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ X t 0) atTop (𝓝 1) := by
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanLin (genInfectiveMetzler p s_max a_D b_v)).toContinuousLinearMap
  have hA_hurwitz : A.IsHurwitzStable := (isHurwitzStable_toEuclideanLin_iff _).mpr hM
  obtain ⟨K, α, hK, hα, hdecay⟩ := hA_hurwitz.exists_exp_decay
  refine ⟨2 * K, α, by positivity, hα, fun {X} hX hX0_nn hbd ↦ ?_⟩
  have hnn := dimlessSol_mem_nonnegOrthant_on_Ici hp hX hX0_nn
  have hexp_bound : ∀ t ∈ Ici 0, X t 1 + X t 3 ≤ 2 * K * Real.exp (-α * t) * (X 0 1 + X 0 3) := by
    intro t ht
    let z₀ : EuclideanSpace ℝ (Fin 2) := vec2 (X 0 1) (X 0 3)
    let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ NormedSpace.exp (s • A) z₀
    have hz_sol : ∀ s : ℝ, HasDerivAt z (A (z s)) s := fun s ↦
      ((hasDerivAt_exp_smul_const' A s).clm_apply (hasDerivAt_const s z₀)).congr_deriv
        (by simp [z, ContinuousLinearMap.mul_def])
    have hz₁_deriv : ∀ s ∈ Ioi 0, HasDerivAt (fun r ↦ z r 0)
        (-(p.γ + p.μ_h) * z s 0 + (p.B_h * s_max) * z s 1) s := fun s _ ↦
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        |>.hasFDerivAt.comp_hasDerivAt s (hz_sol s)).congr_deriv
        (by simp [A, genInfectiveMetzler, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two])
    have hz₂_deriv : ∀ s ∈ Ioi 0, HasDerivAt (fun r ↦ z r 1)
        ((p.B_v * b_v) * z s 0 + (-a_D) * z s 1) s := fun s _ ↦
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        |>.hasFDerivAt.comp_hasDerivAt s (hz_sol s)).congr_deriv
        (by simp [A, genInfectiveMetzler, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two])
    have hy₁_deriv : ∀ s ∈ Ioi 0, ∃ d₁ : ℝ, HasDerivAt (fun r ↦ X r 1) d₁ s ∧
        d₁ ≤ -(p.γ + p.μ_h) * X s 1 + (p.B_h * s_max) * X s 3 := by
      intro s hs
      have hd := (EuclideanSpace.proj (1 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
        |>.hasFDerivAt.comp_hasDerivAt s (hX.hasDerivAt hs)
      refine ⟨(dimlessField p (X s)) 1, hd, ?_⟩
      rw [dimlessField_1]
      have h1 : p.B_h * X s 0 * X s 3 ≤ (p.B_h * s_max) * X s 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbd s hs.le).1 hp.2.2.1.le)
          (hnn s hs.le 3)
      linarith
    have hy₂_deriv : ∀ s ∈ Ioi 0, ∃ d₂ : ℝ, HasDerivAt (fun r ↦ X r 3) d₂ s ∧
        d₂ ≤ (p.B_v * b_v) * X s 1 + (-a_D) * X s 3 := by
      intro s hs
      have hd := (EuclideanSpace.proj (3 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
        |>.hasFDerivAt.comp_hasDerivAt s (hX.hasDerivAt hs)
      refine ⟨(dimlessField p (X s)) 3, hd, ?_⟩
      rw [dimlessField_3]
      have h1 : p.B_v * X s 2 * X s 1 ≤ (p.B_v * b_v) * X s 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbd s hs.le).2.1 hp.2.2.2.1.le)
          (hnn s hs.le 1)
      have h2 : a_D * X s 3 ≤ X s 4 * X s 3 :=
        mul_le_mul_of_nonneg_right (hbd s hs.le).2.2 (hnn s hs.le 3)
      linarith
    let pr5_1 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 5)
    let pr5_3 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ := EuclideanSpace.proj (3 : Fin 5)
    let pr2_0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let pr2_1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have hcomp := metzler2_comparison (m₁₁ := -(p.γ + p.μ_h)) (m₁₂ := p.B_h * s_max)
      (m₂₁ := p.B_v * b_v) (m₂₂ := -a_D)
      (mul_nonneg hp.2.2.1.le hs_max) (mul_nonneg hp.2.2.2.1.le hb_v)
      (pr5_1.continuous.comp_continuousOn hX.continuousOn)
      (pr5_3.continuous.comp_continuousOn hX.continuousOn)
      (pr2_0.continuous.comp_continuousOn (fun s _ ↦ (hz_sol s).continuousAt.continuousWithinAt))
      (pr2_1.continuous.comp_continuousOn (fun s _ ↦ (hz_sol s).continuousAt.continuousWithinAt))
      hy₁_deriv hy₂_deriv hz₁_deriv hz₂_deriv
      (by simp [z, z₀, pr5_1, pr2_0]) (by simp [z, z₀, pr5_3, pr2_1]) t ht
    have hz_norm : ‖z t‖ ≤ K * Real.exp (-α * t) * ‖z₀‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg z₀))
    have hz0_norm : ‖z₀‖ ≤ X 0 1 + X 0 3 := by
      have hsq : ‖z₀‖ ^ 2 ≤ (X 0 1 + X 0 3) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, z₀, vec2_0, vec2_1]
        nlinarith [hX0_nn 1, hX0_nn 3]
      nlinarith [norm_nonneg z₀, hX0_nn 1, hX0_nn 3]
    have hz_coords : z t 0 + z t 1 ≤ 2 * ‖z t‖ := by
      have c0 : z t 0 ≤ ‖z t‖ := (le_abs_self _).trans (PiLp.norm_apply_le (z t) 0)
      have c1 : z t 1 ≤ ‖z t‖ := (le_abs_self _).trans (PiLp.norm_apply_le (z t) 1)
      linarith
    calc X t 1 + X t 3 ≤ z t 0 + z t 1 := add_le_add hcomp.1 hcomp.2
      _ ≤ 2 * ‖z t‖ := hz_coords
      _ ≤ 2 * (K * Real.exp (-α * t) * ‖z₀‖) := by linarith
      _ ≤ 2 * (K * Real.exp (-α * t) * (X 0 1 + X 0 3)) := by gcongr
      _ = 2 * K * Real.exp (-α * t) * (X 0 1 + X 0 3) := by ring
  have hrhs_tend : Tendsto (fun t : ℝ ↦ 2 * K * Real.exp (-α * t) * (X 0 1 + X 0 3))
      atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
    simpa using (hexp.const_mul (2 * K)).mul_const (X 0 1 + X 0 3)
  have hIh_zero : Tendsto (fun t ↦ X t 1) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun t ↦ 2 * K * Real.exp (-α * t) * (X 0 1 + X 0 3)) ?_ ?_ hrhs_tend
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hnn t ht 1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      linarith [hexp_bound t ht, hnn t ht 3]
  have hIv_zero : Tendsto (fun t ↦ X t 3) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun t ↦ 2 * K * Real.exp (-α * t) * (X 0 1 + X 0 3)) ?_ ?_ hrhs_tend
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hnn t ht 3
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      linarith [hexp_bound t ht, hnn t ht 1]
  have hSh_one : Tendsto (fun t ↦ X t 0) atTop (𝓝 1) :=
    tendsto_Sh_one_of_Iv_exp_decay (C := 2 * K) hp hs_max (by positivity) hα
      (add_nonneg (hX0_nn 1) (hX0_nn 3)) hX hX0_nn
      (fun s hs ↦ (hbd s hs).1)
      (fun s hs ↦ by linarith [hexp_bound s hs, hnn s hs 1])
  exact ⟨hexp_bound, hIh_zero, hIv_zero, hSh_one⟩

/-- **Proposition 3.3 (`\label{Stability}`, Global infective decay and 5D Lyapunov stability of `E₂`
in `Ω⁺_{k₀}`)**:
Let `0 < a_D` and `b_v` be invariant ecological bounds on `omegaPlus p.μ_D k₀` (such as those
produced by `exists_sharp_omegaPlus_bounds`). Whenever `R₀(k₀) = ecoReproNumber p a_D b_v < 1`:
1. The disease-free equilibrium `E₂ = eqTwo = (1, 0, 1, 0, 1)` is **Lyapunov stable in `Ω⁺_{k₀}`**
   (in full 5D Euclidean norm: for every `ε > 0`, there exists `δ > 0` such that every global
   trajectory starting in `Ω⁺_{k₀}` within `δ` of `E₂` stays in `Ω⁺_{k₀}` and within `ε` of `E₂`
   for all `t ≥ 0`); and
2. There exist uniform constants `C > 0` and `α > 0` such that for every global trajectory `X`
   starting anywhere in `omegaPlus p.μ_D k₀`, `I_h(t) + I_v(t) ≤ C e^{-α t} (I_h(0) + I_v(0))` for
   all `t ≥ 0`, with `I_h(t) → 0`, `I_v(t) → 0`, and `S_h(t) → 1` as `t → ∞`. -/
theorem proposition_3_5_global_infective_stability {p : DimlessParameters} (hp : p.IsPositive)
    {k₀ a_D b_v : ℝ} (haD : 0 < a_D)
    (hbounds : ∀ X ∈ omegaPlus p.μ_D k₀, X 2 + X 3 ≤ b_v ∧ a_D ≤ X 4)
    (hR0k : ecoReproNumber p a_D b_v < 1) :
    (∀ ε > 0, ∃ δ > 0, ∀ {X : ℝ → EuclideanSpace ℝ (Fin 5)},
      ODE.IsGlobalForwardODESol (dimlessField p) univ (X 0) X →
      X 0 ∈ omegaPlus p.μ_D k₀ → ‖X 0 - eqTwo‖ < δ →
      ∀ t ∈ Ici 0, X t ∈ omegaPlus p.μ_D k₀ ∧ ‖X t - eqTwo‖ < ε) ∧
    (∃ (C α : ℝ), 0 < C ∧ 0 < α ∧
      ∀ {X : ℝ → EuclideanSpace ℝ (Fin 5)},
        ODE.IsGlobalForwardODESol (dimlessField p) univ (X 0) X →
        X 0 ∈ omegaPlus p.μ_D k₀ →
        (∀ t ∈ Ici 0, X t 1 + X t 3 ≤ C * Real.exp (-α * t) * (X 0 1 + X 0 3)) ∧
        Tendsto (fun t ↦ X t 1) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ X t 3) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ X t 0) atTop (𝓝 1)) := by
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · by_cases hk₀ : k₀ ≤ -(p.μ_D + 1)
    · have heq2 := eqTwo_mem_omegaPlus hk₀
      have hb_eq2 := hbounds eqTwo heq2
      have h1_le_bv : 1 ≤ b_v := by simpa using hb_eq2.1
      have haD_le_1 : a_D ≤ 1 := by simpa using hb_eq2.2
      have hR0 : basicReproNumber p < 1 :=
        basicReproNumber_lt_one_of_ecoReproNumber_lt_one hp haD (haD_le_1.trans h1_le_bv) hR0k
      obtain ⟨δ, hδ, hnorm⟩ := (isLyapunovStable_eqTwo_of_R0_lt_one hp hR0).norm_lt_of_global hε
      exact ⟨δ, hδ, fun {X} hX hX0 hdist t ht ↦
        ⟨omegaPlus_invariant hp hX hX0 t ht, hnorm X hX hdist t ht⟩⟩
    · refine ⟨1, zero_lt_one, fun {X} _ hX0 _ _ _ ↦ False.elim ?_⟩
      have hle := lvEnergy_le_neg_add_one hp.2.2.2.2 hX0.2.2.1 hX0.2.2.2.1
      exact hk₀ (hX0.2.2.2.2.trans hle)
  · rcases le_or_gt 0 b_v with hbv | hbv
    · have hM : (genInfectiveMetzler p 1 a_D b_v).IsHurwitzStable := by
        rw [← ecoMetzlerMatrix_eq_genInfectiveMetzler]
        exact (ecoMetzlerMatrix_isHurwitzStable_iff hp haD).mpr hR0k
      obtain ⟨C, α, hC, hα, hdec⟩ :=
        infective_decay_and_limits_of_genMetzler hp zero_le_one hbv hM
      refine ⟨C, α, hC, hα, fun {X} hX hX0 ↦ hdec hX hX0.1 fun s hs ↦ ?_⟩
      have hXs := omegaPlus_invariant hp hX hX0 s hs
      have hb := hbounds (X s) hXs
      exact ⟨by linarith [hXs.2.1, hXs.1 1], by linarith [hb.1, hXs.1 3], hb.2⟩
    · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun {X} _ hX0 ↦ False.elim ?_⟩
      linarith [(hbounds (X 0) hX0).1, hX0.2.2.1]

/-- **Proposition 3.3 (`\label{Stability}` in `.tex` numbering)**:
For `k₀ < -(p.μ_D + 1)` and ecological bounds `(a_D, b_v)` on `Ω⁺_{k₀}` satisfying
`R₀(k₀) = ecoReproNumber p a_D b_v < 1`, `E₂ ∈ Ω⁺_{k₀}`, `E₂` is Lyapunov stable for the nonlinear
ODE `(3.3)` (both in `ℝ⁵` and inside `Ω⁺_{k₀}`), and every global trajectory starting in `Ω⁺_{k₀}`
has exponentially decaying `I_h(t) + I_v(t)` with `I_h(t) → 0`, `I_v(t) → 0`, and `S_h(t) → 1`. -/
theorem proposition_3_3_omegaPlus_stability {p : DimlessParameters} (hp : p.IsPositive)
    {k₀ a_D b_v : ℝ} (hk₀ : k₀ < -(p.μ_D + 1)) (haD : 0 < a_D)
    (hbounds : ∀ X ∈ omegaPlus p.μ_D k₀, X 2 + X 3 ≤ b_v ∧ a_D ≤ X 4)
    (hR0k : ecoReproNumber p a_D b_v < 1) :
    eqTwo ∈ omegaPlus p.μ_D k₀ ∧
    ODE.IsLyapunovStable (dimlessField p) eqTwo ∧
    (∀ ε > 0, ∃ δ > 0, ∀ {X : ℝ → EuclideanSpace ℝ (Fin 5)},
      ODE.IsGlobalForwardODESol (dimlessField p) univ (X 0) X →
      X 0 ∈ omegaPlus p.μ_D k₀ → ‖X 0 - eqTwo‖ < δ →
      ∀ t ∈ Ici 0, X t ∈ omegaPlus p.μ_D k₀ ∧ ‖X t - eqTwo‖ < ε) ∧
    (∃ (C α : ℝ), 0 < C ∧ 0 < α ∧
      ∀ {X : ℝ → EuclideanSpace ℝ (Fin 5)},
        ODE.IsGlobalForwardODESol (dimlessField p) univ (X 0) X →
        X 0 ∈ omegaPlus p.μ_D k₀ →
        (∀ t ∈ Ici 0, X t 1 + X t 3 ≤ C * Real.exp (-α * t) * (X 0 1 + X 0 3)) ∧
        Tendsto (fun t ↦ X t 1) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ X t 3) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ X t 0) atTop (𝓝 1)) := by
  have heq2 := eqTwo_mem_omegaPlus hk₀.le
  have hb_eq2 := hbounds eqTwo heq2
  have h1_le_bv : 1 ≤ b_v := by simpa using hb_eq2.1
  have haD_le_1 : a_D ≤ 1 := by simpa using hb_eq2.2
  have hR0 : basicReproNumber p < 1 :=
    basicReproNumber_lt_one_of_ecoReproNumber_lt_one hp haD (haD_le_1.trans h1_le_bv) hR0k
  exact ⟨heq2, isLyapunovStable_eqTwo_of_R0_lt_one hp hR0,
    proposition_3_5_global_infective_stability hp haD hbounds hR0k⟩

/-- Non-vacuity of Proposition 3.3 (`SIRSILV.tex`, lines 549--550): whenever `R₀ < 1`, there exist
`k₀ < -(p.μ_D + 1)` and invariant bounds `0 < a_D < 1 < b_v` on `Ω⁺_{k₀}` such that
`ecoReproNumber p a_D b_v < 1`. -/
theorem exists_omegaPlus_ecoReproNumber_lt_one_of_R0_lt_one {p : DimlessParameters}
    (hp : p.IsPositive) (hR0 : basicReproNumber p < 1) :
    ∃ k₀ < -(p.μ_D + 1), ∃ a_D b_v : ℝ,
      0 < a_D ∧ a_D < 1 ∧ 1 < b_v ∧
      (∀ X ∈ omegaPlus p.μ_D k₀, X 2 + X 3 ≤ b_v ∧ a_D ≤ X 4) ∧
      ecoReproNumber p a_D b_v < 1 := by
  have hcond : p.B_h * p.B_v < p.γ + p.μ_h := by
    by_contra hge; push Not at hge
    linarith [(condicionEE_iff_one_le_basicReproNumber hp).mp hge]
  have hgm := hp.gamma_add_mu_h_pos
  have ⟨_, _, hBh, hBv, hμD⟩ := hp
  let gap := (p.γ + p.μ_h) - p.B_h * p.B_v
  let denom := 2 * ((p.γ + p.μ_h) + p.B_h * p.B_v)
  let ε := min (1 / 2 : ℝ) (gap / denom)
  have hε_pos : 0 < ε :=
    lt_min (by norm_num) (div_pos (by dsimp [gap]; linarith) (by dsimp [denom]; positivity))
  have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨k₀, hk₀_lt, htrap, _⟩ := lvEnergy_superlevel_bounds hμD hε_pos hε_lt1
  have haD_pos : 0 < 1 - ε := by linarith
  have hR0k : ecoReproNumber p (1 - ε) (1 + ε) < 1 := by
    unfold ecoReproNumber
    rw [div_mul_div_comm, div_lt_one (mul_pos hgm haD_pos)]
    have hmul : ε * denom ≤ gap :=
      (le_div_iff₀ (by dsimp [denom]; positivity)).mp (min_le_right _ _)
    dsimp [gap, denom] at hmul; linarith
  refine ⟨k₀, hk₀_lt, 1 - ε, 1 + ε, haD_pos, by linarith, by linarith,
    fun X hX ↦ ?_, hR0k⟩
  have hb := htrap hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2
  exact ⟨hb.2.1, hb.2.2.1⟩

/-- **Full-neighborhood local exponential infective decay near `E₂` when `R₀ < 1`**
(`\label{local stability}`, without any `S_h(0) + I_h(0) ≤ 1` half-space restriction):
Whenever `R₀ < 1`, there exist `δ > 0`, `C > 0`, and `α > 0` such that for every global trajectory
`X` starting in the full `ℝ⁵_+`-neighborhood `{X₀ ∈ ℝ⁵_+ : ‖X₀ - eqTwo‖ < δ}`, the infective
populations satisfy `I_h(t) + I_v(t) ≤ C e^{-α t} (I_h(0) + I_v(0))` for all `t ≥ 0` and
`I_h(t) → 0`, `I_v(t) → 0`, `S_h(t) → 1` as `t → ∞`. -/
theorem proposition_3_4_local_infective_decay {p : DimlessParameters} (hp : p.IsPositive)
    (hR0 : basicReproNumber p < 1) :
    ∃ (δ C α : ℝ), 0 < δ ∧ 0 < C ∧ 0 < α ∧
      ∀ {X : ℝ → EuclideanSpace ℝ (Fin 5)},
        ODE.IsGlobalForwardODESol (dimlessField p) univ (X 0) X →
        X 0 ∈ ODE.nonnegOrthant (Fin 5) → ‖X 0 - eqTwo‖ < δ →
        (∀ t ∈ Ici 0, X t 1 + X t 3 ≤ C * Real.exp (-α * t) * (X 0 1 + X 0 3)) ∧
        Tendsto (fun t ↦ X t 1) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ X t 3) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ X t 0) atTop (𝓝 1) := by
  have hcond : p.B_h * p.B_v < p.γ + p.μ_h := by
    by_contra hge; push Not at hge
    linarith [(condicionEE_iff_one_le_basicReproNumber hp).mp hge]
  have hgm := hp.gamma_add_mu_h_pos
  have ⟨_, _, hBh, hBv, hμD⟩ := hp
  let gap : ℝ := (p.γ + p.μ_h) - p.B_h * p.B_v
  let denom : ℝ := 2 * ((p.γ + p.μ_h) + 3 * p.B_h * p.B_v)
  let ε : ℝ := min (1 / 2) (gap / denom)
  have hε_pos : 0 < ε :=
    lt_min (by norm_num) (div_pos (by dsimp [gap]; linarith) (by dsimp [denom]; positivity))
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_lt1 : ε < 1 := hε_half.trans_lt (by norm_num)
  obtain ⟨k₀, _, htrap, δ_LV, hδ_LV_pos, hball_LV⟩ :=
    lvEnergy_superlevel_bounds hμD hε_pos hε_lt1
  have hM_hurwitz : (genInfectiveMetzler p (1 + ε) (1 - ε) (1 + ε)).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_two_iff]
    have htr : (genInfectiveMetzler p (1 + ε) (1 - ε) (1 + ε)).trace < 0 := by
      simp only [Matrix.trace_fin_two, genInfectiveMetzler, Matrix.of_apply]; linarith
    have hdet : 0 < (genInfectiveMetzler p (1 + ε) (1 - ε) (1 + ε)).det := by
      simp only [Matrix.det_fin_two, genInfectiveMetzler, Matrix.of_apply]
      have hmul : ε * denom ≤ gap :=
        (le_div_iff₀ (by dsimp [denom]; positivity)).mp (min_le_right _ _)
      have hε_sq : ε * ε * (p.B_h * p.B_v) ≤ ε * (p.B_h * p.B_v) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      dsimp [gap, denom] at hmul
      nlinarith
    exact ⟨htr, hdet⟩
  obtain ⟨C, α, hC, hα, hdec⟩ :=
    infective_decay_and_limits_of_genMetzler hp (by linarith) (by linarith) hM_hurwitz
  let δ : ℝ := min δ_LV (ε / 2)
  have hδ_pos : 0 < δ := lt_min hδ_LV_pos (half_pos hε_pos)
  refine ⟨δ, C, α, hδ_pos, hC, hα, fun {X} hX hX0_nn hdist ↦ hdec hX hX0_nn fun s hs ↦ ?_⟩
  have hnn := dimlessSol_mem_nonnegOrthant_on_Ici hp hX hX0_nn
  have hδ_half : δ ≤ ε / 2 := min_le_right _ _
  have hX0_0 : X 0 0 ≤ 1 + ε / 2 := by
    have hc := (PiLp.norm_apply_le (X 0 - eqTwo) 0).trans (hdist.le.trans hδ_half)
    rw [PiLp.sub_apply, eqTwo_0, Real.norm_eq_abs] at hc; linarith [(abs_le.mp hc).2]
  have hX0_1 : X 0 1 ≤ ε / 2 := by
    have hc := (PiLp.norm_apply_le (X 0 - eqTwo) 1).trans (hdist.le.trans hδ_half)
    rw [PiLp.sub_apply, eqTwo_1, sub_zero, Real.norm_eq_abs] at hc
    linarith [(abs_le.mp hc).2]
  have hH_le : X s 0 ≤ 1 + ε := by
    have hsum := dimless_human_sum_le hp hs (hX.continuousOn.mono Icc_subset_Ici_self)
      (fun _ hr ↦ (hX.hasDerivWithinAt hr.1).mono Icc_subset_Ici_self) hX0_nn s ⟨hs, le_rfl⟩
    have hmax : max 1 (X 0 0 + X 0 1) ≤ 1 + ε := max_le (by linarith) (by linarith)
    linarith [hnn s hs 1]
  have hLV0 := hball_LV (hdist.trans_le (min_le_left _ _))
  have hNv_s : 0 < X s 2 + X s 3 := by
    rw [dimless_Nv_eq_init_mul_exp hs (hX.continuousOn.mono Icc_subset_Ici_self)
      (fun _ hr ↦ (hX.hasDerivWithinAt hr.1).mono Icc_subset_Ici_self) s ⟨hs, le_rfl⟩]
    exact mul_pos hLV0.1 (Real.exp_pos _)
  have hD_s : 0 < X s 4 := by
    rw [dimless_D_eq_init_mul_exp hs (hX.continuousOn.mono Icc_subset_Ici_self)
      (fun _ hr ↦ (hX.hasDerivWithinAt hr.1).mono Icc_subset_Ici_self) s ⟨hs, le_rfl⟩]
    exact mul_pos hLV0.2.1 (Real.exp_pos _)
  have hE_eq : lvEnergy p.μ_D (X s 2 + X s 3) (X s 4) =
      lvEnergy p.μ_D (X 0 2 + X 0 3) (X 0 4) := by
    rcases hs.eq_or_lt with rfl | hs_pos
    · rfl
    · have hNv_u : ∀ u ∈ Icc 0 s, 0 < X u 2 + X u 3 := fun u hu ↦ by
        rw [dimless_Nv_eq_init_mul_exp hs_pos.le (hX.continuousOn.mono Icc_subset_Ici_self)
          (fun _ hr ↦ (hX.hasDerivWithinAt hr.1).mono Icc_subset_Ici_self) u hu]
        exact mul_pos hLV0.1 (Real.exp_pos _)
      have hD_u : ∀ u ∈ Icc 0 s, 0 < X u 4 := fun u hu ↦ by
        rw [dimless_D_eq_init_mul_exp hs_pos.le (hX.continuousOn.mono Icc_subset_Ici_self)
          (fun _ hr ↦ (hX.hasDerivWithinAt hr.1).mono Icc_subset_Ici_self) u hu]
        exact mul_pos hLV0.2.1 (Real.exp_pos _)
      have hdE : ∀ u ∈ Icc 0 s,
          HasDerivWithinAt (fun τ ↦ lvEnergy p.μ_D (X τ 2 + X τ 3) (X τ 4)) 0 (Icc 0 s) u :=
        fun u hu ↦ (hasDerivWithinAt_paperLVEnergy_and_lvEnergy
          (fun τ hτ ↦ (hX.hasDerivWithinAt hτ.1).mono Icc_subset_Ici_self)
          hu (hNv_u u hu) (hD_u u hu)).2
      exact (convex_Icc (0 : ℝ) s).is_const_of_fderivWithin_eq_zero
        (fun u hu ↦ (hdE u hu).differentiableWithinAt)
        (fun u hu ↦ by ext; exact (hdE u hu).derivWithin (uniqueDiffOn_Icc hs_pos u hu))
        ⟨hs_pos.le, le_rfl⟩ ⟨le_rfl, hs_pos.le⟩
  have hb := htrap hNv_s hD_s (hE_eq ▸ hLV0.2.2.le)
  exact ⟨hH_le, by linarith [hb.2.1, hnn s hs 3], hb.2.2.1⟩

/-- Because `lvEnergy p.μ_D (X t 2 + X t 3) (X t 4)` is conserved along periodic Lotka--Volterra
oscillations near `(1, 1)`, `E₂` is never 5D locally asymptotically stable (`E₂` is Lyapunov
stable, not 5D asymptotically stable, when `R₀ < 1`). -/
theorem not_isLocallyAsymptoticallyStable_eqTwo {p : DimlessParameters} (hp : p.IsPositive) :
    ¬ ODE.IsLocallyAsymptoticallyStable (dimlessField p) eqTwo := by
  rintro ⟨_, δ, hδ, hattr⟩
  let η : ℝ := min (δ / 2) 1
  have hη_pos : 0 < η := lt_min (half_pos hδ) zero_lt_one
  let X₀ : EuclideanSpace ℝ (Fin 5) := vec5 1 0 1 0 (1 + η)
  have hX0_nn : X₀ ∈ ODE.nonnegOrthant (Fin 5) :=
    vec5_mem_nonnegOrthant_iff.mpr ⟨zero_le_one, le_rfl, zero_le_one, le_rfl, by positivity⟩
  have hX0_norm : ‖X₀ - eqTwo‖ < δ := by
    have hsq : ‖X₀ - eqTwo‖ ^ 2 = η ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_five, PiLp.sub_apply, X₀, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4,
        eqTwo_0, eqTwo_1, eqTwo_2, eqTwo_3, eqTwo_4]
      ring
    have heq : ‖X₀ - eqTwo‖ = η := by nlinarith [norm_nonneg (X₀ - eqTwo), hη_pos]
    linarith [min_le_left (δ / 2) 1]
  obtain ⟨X, hX, _, _⟩ := existsUnique_globalForwardODESol_dimlessField hp hX0_nn
  have hX0_lt : ‖X 0 - eqTwo‖ < δ := by rwa [hX.apply_zero]
  have htend := hattr X (hX.apply_zero ▸ hX) hX0_lt
  have hD_tend : Tendsto (fun t ↦ X t 4) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (4 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
        |>.continuous.tendsto eqTwo |>.comp htend
  have hNv_tend : Tendsto (fun t ↦ X t 2 + X t 3) atTop (𝓝 1) := by
    have h2 : Tendsto (fun t ↦ X t 2) atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (2 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
          |>.continuous.tendsto eqTwo |>.comp htend
    have h3 : Tendsto (fun t ↦ X t 3) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (3 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
          |>.continuous.tendsto eqTwo |>.comp htend
    simpa using h2.add h3
  have hE_tend : Tendsto (fun t ↦ lvEnergy p.μ_D (X t 2 + X t 3) (X t 4)) atTop
      (𝓝 (-(p.μ_D + 1))) := by
    have hpot_tend : ∀ {f : ℝ → ℝ}, Tendsto f atTop (𝓝 1) →
        Tendsto (fun t ↦ lvScalarPot (f t)) atTop (𝓝 (-1)) := fun hf ↦ by
      simpa [lvScalarPot_def] using (hf.log one_ne_zero).sub hf
    rw [show -(p.μ_D + 1) = p.μ_D * (-1) + -1 by ring]
    exact ((hpot_tend hNv_tend).const_mul p.μ_D).add (hpot_tend hD_tend)
  have hE_const : (fun t ↦ lvEnergy p.μ_D (X t 2 + X t 3) (X t 4)) =ᶠ[atTop]
      fun _ ↦ lvEnergy p.μ_D 1 (1 + η) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hNv_p : ∀ s ∈ Icc 0 t, 0 < X s 2 + X s 3 := fun s hs ↦ by
      rw [dimless_Nv_eq_init_mul_exp ht.le (hX.continuousOn.mono Icc_subset_Ici_self)
        (fun _ hr ↦ (hX.hasDerivWithinAt hr.1).mono Icc_subset_Ici_self) s hs, hX.apply_zero]
      exact mul_pos (by simp [X₀]) (Real.exp_pos _)
    have hD_p : ∀ s ∈ Icc 0 t, 0 < X s 4 := fun s hs ↦ by
      rw [dimless_D_eq_init_mul_exp ht.le (hX.continuousOn.mono Icc_subset_Ici_self)
        (fun _ hr ↦ (hX.hasDerivWithinAt hr.1).mono Icc_subset_Ici_self) s hs, hX.apply_zero]
      exact mul_pos (show 0 < 1 + η by positivity) (Real.exp_pos _)
    have hdE : ∀ u ∈ Icc 0 t,
        HasDerivWithinAt (fun τ ↦ lvEnergy p.μ_D (X τ 2 + X τ 3) (X τ 4)) 0 (Icc 0 t) u :=
      fun u hu ↦ (hasDerivWithinAt_paperLVEnergy_and_lvEnergy
        (fun τ hτ ↦ (hX.hasDerivWithinAt hτ.1).mono Icc_subset_Ici_self)
        hu (hNv_p u hu) (hD_p u hu)).2
    have heq := (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero
      (fun u hu ↦ (hdE u hu).differentiableWithinAt)
      (fun u hu ↦ by ext; exact (hdE u hu).derivWithin (uniqueDiffOn_Icc ht u hu))
      ⟨ht.le, le_rfl⟩ ⟨le_rfl, ht.le⟩
    simpa [hX.apply_zero, X₀] using heq
  have hlim_eq : -(p.μ_D + 1) = lvEnergy p.μ_D 1 (1 + η) :=
    tendsto_nhds_unique hE_tend (tendsto_const_nhds.congr' hE_const.symm)
  have hpot_lt : lvScalarPot (1 + η) < -1 := by
    have h1 : lvScalarPot 1 = -1 := (lvScalarPot_eq_neg_one_iff zero_lt_one).mpr rfl
    rw [← h1]
    exact lvScalarPot_strictAntiOn_Ici le_rfl (by linarith : (1 : ℝ) ≤ 1 + η)
      (by linarith : (1 : ℝ) < 1 + η)
  have hE_lt : lvEnergy p.μ_D 1 (1 + η) < -(p.μ_D + 1) := by
    rw [lvEnergy_def, (lvScalarPot_eq_neg_one_iff zero_lt_one).mpr rfl]
    linarith
  exact hE_lt.ne hlim_eq.symm

/-- **Proposition 3.2 (`\label{local stability}`, Complete nonlinear local stability & instability
theorem)**:
For every positive dimensionless parameter set `p`:
1. `E₁ = (1, 0, 0, 0, 0)` is nonlinearly unstable (`¬ ODE.IsLyapunovStable (dimlessField p) eqOne`),
   with forward trajectories in `ℝ⁵_+` escaping a fixed ball from arbitrarily close to `E₁`;
2. If `R₀ > 1`, `E₂ = (1, 0, 1, 0, 1)` is nonlinearly unstable (`¬ ODE.IsLyapunovStable
   (dimlessField p) eqTwo`), with explicit forward trajectories inside every `Ω⁺_{k₀}`
   (`k₀ ≤ -(p.μ_D + 1)`) escaping a fixed ball from arbitrarily close to `E₂`;
3. If `R₀ < 1`, `E₂ = (1, 0, 1, 0, 1)` is **Lyapunov stable** in `ℝ⁵` (and hence in `ℝ⁵_+` and
   every `Ω⁺_{k₀}`), and on a full open neighborhood of `E₂` in `ℝ⁵_+` (with no `S_h + I_h ≤ 1`
   restriction), `I_h(t) + I_v(t)` decays exponentially to `0` and `(S_h(t), I_h(t), I_v(t)) →
   (1, 0, 0)`. -/
theorem proposition_3_2_local_stability {p : DimlessParameters} (hp : p.IsPositive) :
    ¬ ODE.IsLyapunovStable (dimlessField p) eqOne ∧
    (1 < basicReproNumber p →
      ¬ ODE.IsLyapunovStable (dimlessField p) eqTwo ∧
      ∃ ε₀ > 0, ∀ {δ k₀ : ℝ}, 0 < δ → k₀ ≤ -(p.μ_D + 1) →
        ∃ X₀ ∈ omegaPlus p.μ_D k₀, ‖X₀ - eqTwo‖ < δ ∧
          ∃ X : ℝ → EuclideanSpace ℝ (Fin 5),
            ODE.IsGlobalForwardODESol (dimlessField p) univ X₀ X ∧
            ∃ t ∈ Ici 0, ε₀ ≤ ‖X t - eqTwo‖) ∧
    (basicReproNumber p < 1 →
      ODE.IsLyapunovStable (dimlessField p) eqTwo ∧
      ∃ (δ C α : ℝ), 0 < δ ∧ 0 < C ∧ 0 < α ∧
        ∀ {X : ℝ → EuclideanSpace ℝ (Fin 5)},
          ODE.IsGlobalForwardODESol (dimlessField p) univ (X 0) X →
          X 0 ∈ ODE.nonnegOrthant (Fin 5) → ‖X 0 - eqTwo‖ < δ →
          (∀ t ∈ Ici 0, X t 1 + X t 3 ≤ C * Real.exp (-α * t) * (X 0 1 + X 0 3)) ∧
          Tendsto (fun t ↦ X t 1) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ X t 3) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ X t 0) atTop (𝓝 1)) :=
  ⟨not_isLyapunovStable_eqOne hp,
   fun hR0 ↦ ⟨not_isLyapunovStable_eqTwo_of_one_lt_R0 hp hR0, nonlinear_instability_eqTwo hp hR0⟩,
   fun hR0 ↦ ⟨isLyapunovStable_eqTwo_of_R0_lt_one hp hR0,
     proposition_3_4_local_infective_decay hp hR0⟩⟩

/-- **Blow-up of `R₀(k₀)` as `k₀ → -∞`**: for every `k₀ < -(p.μ_D + 1)` and invariant bounds
`(a_v, b_v, a_D, b_D)` satisfying `Real.exp (-(k₀ + p.μ_D)) ≤ b_v / a_D`, `R₀(k₀)` is bounded
below by `(B_h B_v / (γ + μ_h)) * exp(-(k₀ + p.μ_D))`, so `R₀(k₀) > 1` for all sufficiently
negative `k₀`. -/
theorem ecoReproNumber_large_k0_gt_one {p : DimlessParameters} (hp : p.IsPositive)
    {k₀ a_D b_v : ℝ}
    (hk₀ : k₀ < -(p.μ_D + Real.log ((p.γ + p.μ_h) / (p.B_h * p.B_v) + 1)))
    (hratio : Real.exp (-(k₀ + p.μ_D)) ≤ b_v / a_D) :
    1 < ecoReproNumber p a_D b_v := by
  have hgm := hp.gamma_add_mu_h_pos
  have ⟨_, _, hBh, hBv, _⟩ := hp
  have hpos : 0 < p.B_h * p.B_v / (p.γ + p.μ_h) := div_pos (mul_pos hBh hBv) hgm
  have hinv_pos : 0 < (p.γ + p.μ_h) / (p.B_h * p.B_v) := div_pos hgm (mul_pos hBh hBv)
  have hlog_lt : Real.log ((p.γ + p.μ_h) / (p.B_h * p.B_v) + 1) < -(k₀ + p.μ_D) := by linarith
  have hexp_gt : (p.γ + p.μ_h) / (p.B_h * p.B_v) + 1 < Real.exp (-(k₀ + p.μ_D)) := by
    calc (p.γ + p.μ_h) / (p.B_h * p.B_v) + 1
      _ = Real.exp (Real.log ((p.γ + p.μ_h) / (p.B_h * p.B_v) + 1)) :=
          (Real.exp_log (by linarith)).symm
      _ < Real.exp (-(k₀ + p.μ_D)) := Real.exp_lt_exp.mpr hlog_lt
  have h1 : 1 < (p.B_h * p.B_v / (p.γ + p.μ_h)) * Real.exp (-(k₀ + p.μ_D)) := by
    have hmul := mul_lt_mul_of_pos_left (by linarith : (p.γ + p.μ_h) / (p.B_h * p.B_v) <
      Real.exp (-(k₀ + p.μ_D))) hpos
    have hcancel : (p.B_h * p.B_v / (p.γ + p.μ_h)) * ((p.γ + p.μ_h) / (p.B_h * p.B_v)) = 1 := by
      field_simp
    linarith
  unfold ecoReproNumber
  nlinarith

end EcologicalAndLocalStability

/-! ## 2. Endemic Jacobian `DF(Ēₑ)` Characteristic Factorization and Routh--Hurwitz Stability -/

section EndemicRouthHurwitz

/-- Top-left `3 × 3` stable block `M₃` of `DF(Ēₑ)` after separating the `(I_v + S_v, D)`
oscillator. -/
noncomputable def endemicUpperLeft3 (p : DimlessParameters) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => -(p.γ + p.μ_h)
    | 0, 1 => p.B_h * eqEndemic p 0
    | 0, 2 => p.B_h * eqEndemic p 3
    | 1, 0 => p.B_v * eqEndemic p 2
    | 1, 1 => -(1 + p.B_v * eqEndemic p 1)
    | 1, 2 => 0
    | 2, 0 => 0
    | 2, 1 => -p.B_h * eqEndemic p 0
    | 2, 2 => -(p.μ_h + p.B_h * eqEndemic p 3)

/-- Bottom-right `2 × 2` oscillatory block `M₂` of `DF(Ēₑ)` on `(I_v + S_v, D)`. -/
def endemicLowerRight2 (p : DimlessParameters) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -1
    | 1, 0 => p.μ_D
    | 1, 1 => 0

/-- Routh--Hurwitz coefficient `a₁ = -tr(M₃)` of the endemic cubic factor. -/
noncomputable def endemicRouthA1 (p : DimlessParameters) : ℝ :=
  (p.γ + p.μ_h) + (1 + p.B_v * eqEndemic p 1) + (p.μ_h + p.B_h * eqEndemic p 3)

/-- Routh--Hurwitz coefficient `a₂` (sum of `2 × 2` principal minors of `M₃`) of the endemic
cubic. -/
noncomputable def endemicRouthA2 (p : DimlessParameters) : ℝ :=
  (p.γ + p.μ_h) * (p.B_v * eqEndemic p 1) +
    (p.γ + p.μ_h) * (p.μ_h + p.B_h * eqEndemic p 3) +
    (1 + p.B_v * eqEndemic p 1) * (p.μ_h + p.B_h * eqEndemic p 3)

/-- Routh--Hurwitz coefficient `a₃ = -det(M₃)` of the endemic cubic factor. -/
noncomputable def endemicRouthA3 (p : DimlessParameters) : ℝ :=
  (p.γ + p.μ_h) *
    (p.B_h * eqEndemic p 3 + (p.μ_h + p.B_h * eqEndemic p 3) * (p.B_v * eqEndemic p 1))

/-- At `eqEndemic p`, `(B_h * S_h*) * (B_v * S_v*) = γ + μ_h`. -/
theorem eqEndemic_prod_bh_bv {p : DimlessParameters} (hp : p.IsPositive) :
    (p.B_h * eqEndemic p 0) * (p.B_v * eqEndemic p 2) = p.γ + p.μ_h := by
  have h1 : p.B_h + p.μ_h ≠ 0 := by linarith [hp.1, hp.2.2.1]
  have hgm := hp.gamma_add_mu_h_pos.ne'
  obtain ⟨_, _, hBh, hBv, _⟩ := hp
  have h2 : p.B_v * p.μ_h + p.γ + p.μ_h ≠ 0 := by positivity
  simp only [eqEndemic_0, eqEndemic_2]
  field_simp

private lemma endemicUpperLeft3_charpoly {p : DimlessParameters} (hp : p.IsPositive) :
    (endemicUpperLeft3 p).charpoly =
      X ^ 3 + C (endemicRouthA1 p) * X ^ 2 +
        C (endemicRouthA2 p) * X + C (endemicRouthA3 p) := by
  have hprod := eqEndemic_prod_bh_bv hp
  rw [Matrix.charpoly_fin_three_eq]
  have htr : (endemicUpperLeft3 p).trace = -endemicRouthA1 p := by
    rw [Matrix.trace_fin_three]
    simp only [endemicUpperLeft3, endemicRouthA1, Matrix.of_apply]
    ring
  have hm2 : ((endemicUpperLeft3 p) 0 0 * (endemicUpperLeft3 p) 1 1 -
        (endemicUpperLeft3 p) 0 1 * (endemicUpperLeft3 p) 1 0) +
      ((endemicUpperLeft3 p) 0 0 * (endemicUpperLeft3 p) 2 2 -
        (endemicUpperLeft3 p) 0 2 * (endemicUpperLeft3 p) 2 0) +
      ((endemicUpperLeft3 p) 1 1 * (endemicUpperLeft3 p) 2 2 -
        (endemicUpperLeft3 p) 1 2 * (endemicUpperLeft3 p) 2 1) = endemicRouthA2 p := by
    simp only [endemicUpperLeft3, endemicRouthA2, Matrix.of_apply]
    linear_combination -hprod
  have hdet : (endemicUpperLeft3 p).det = -endemicRouthA3 p := by
    rw [Matrix.det_fin_three]
    simp only [endemicUpperLeft3, endemicRouthA3, Matrix.of_apply]
    linear_combination p.μ_h * hprod
  rw [htr, hm2, hdet, map_neg, map_neg]
  ring

/-- **Routh--Hurwitz inequalities for the endemic cubic (`R₀ > 1`)**:
`a₁ > 0`, `a₂ > 0`, `a₃ > 0`, `a₃ < a₁ * a₂`, and `endemicUpperLeft3 p` is Hurwitz stable (all
three eigenvalues have strictly negative real part). -/
theorem endemicRouth_pos_and_hurwitz {p : DimlessParameters} (hp : p.IsPositive)
    (hR0 : 1 < basicReproNumber p) :
    0 < endemicRouthA1 p ∧ 0 < endemicRouthA2 p ∧ 0 < endemicRouthA3 p ∧
    endemicRouthA3 p < endemicRouthA1 p * endemicRouthA2 p ∧
    (endemicUpperLeft3 p).IsHurwitzStable := by
  have hpos := (eqEndemic_pos_iff hp).mpr hR0
  have hchar := endemicUpperLeft3_charpoly hp
  have hIh : 0 < eqEndemic p 1 := hpos 1
  have hIv : 0 < eqEndemic p 3 := hpos 3
  have hgm := hp.gamma_add_mu_h_pos
  obtain ⟨hμh, _, hBh, hBv, _⟩ := hp
  have hX1 : 0 < p.γ + p.μ_h := hgm
  have hX2 : 0 < p.B_v * eqEndemic p 1 := mul_pos hBv hIh
  have hBhIv : 0 < p.B_h * eqEndemic p 3 := mul_pos hBh hIv
  have hX3 : 0 < p.μ_h + p.B_h * eqEndemic p 3 := add_pos hμh hBhIv
  have h1X2 : 0 < 1 + p.B_v * eqEndemic p 1 := add_pos zero_lt_one hX2
  have ha1 : 0 < endemicRouthA1 p := by
    unfold endemicRouthA1; linarith
  have ha2 : 0 < endemicRouthA2 p := by
    unfold endemicRouthA2
    have p12 := mul_pos hX1 hX2
    have p13 := mul_pos hX1 hX3
    have p23 := mul_pos h1X2 hX3
    linarith
  have ha3 : 0 < endemicRouthA3 p := by
    unfold endemicRouthA3
    have p32 := mul_pos hX3 hX2
    exact mul_pos hX1 (add_pos hBhIv p32)
  have hrouth : endemicRouthA3 p < endemicRouthA1 p * endemicRouthA2 p := by
    unfold endemicRouthA1 endemicRouthA2 endemicRouthA3
    have p12 := mul_pos hX1 hX2
    have p13 := mul_pos hX1 hX3
    have p23 := mul_pos h1X2 hX3
    have p23' := mul_pos hX2 hX3
    have p1μ := mul_pos hX1 hμh
    nlinarith
  exact ⟨ha1, ha2, ha3, hrouth,
    Matrix.isHurwitzStable_fin_three_of_routhHurwitz hchar ha1 ha2 ha3 hrouth⟩

private def elemMat31 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 3, 1 => 1
    | _, _ => 0

private def elemMat31Inv : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => 1
    | 3, 1 => -1
    | _, _ => 0

private lemma elemMat31Inv_mul_self : elemMat31Inv * elemMat31 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [elemMat31, elemMat31Inv, Matrix.mul_apply, Fin.sum_univ_five]

private lemma conj_elemMat31_apply (M : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    (elemMat31 * M * elemMat31Inv) i j =
      (if i = 3 then M 3 j + M 1 j else M i j) -
        (if j = 1 then (if i = 3 then M 3 3 + M 1 3 else M i 3) else 0) := by
  fin_cases i <;> fin_cases j <;>
    simp [elemMat31, elemMat31Inv, Matrix.mul_apply, Fin.sum_univ_five] <;>
    ring

private lemma conj_jacobianBarEe_apply {p : DimlessParameters} (hp : p.IsPositive)
    (i j : Fin 5) :
    (elemMat31 * jacobianBarEe p * elemMat31Inv) i j =
      match i, j with
      | 0, 0 => -(p.γ + p.μ_h)
      | 0, 1 => p.B_h * eqEndemic p 0
      | 0, 2 => p.B_h * eqEndemic p 3
      | 1, 0 => p.B_v * eqEndemic p 2
      | 1, 1 => -(1 + p.B_v * eqEndemic p 1)
      | 1, 3 => p.B_v * eqEndemic p 1
      | 1, 4 => -eqEndemic p 3
      | 2, 1 => -p.B_h * eqEndemic p 0
      | 2, 2 => -(p.μ_h + p.B_h * eqEndemic p 3)
      | 3, 4 => -1
      | 4, 3 => p.μ_D
      | _, _ => 0 := by
  have hsum := eqEndemic_sv_add_iv hp
  rw [conj_elemMat31_apply]
  simp only [jacobianBarEe_apply]
  generalize eqEndemic p 0 = e0, eqEndemic p 1 = e1, eqEndemic p 2 = e2,
    eqEndemic p 3 = e3 at hsum ⊢
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
    first | ring1 | linarith

private noncomputable def endemicUpperRight32 (p : DimlessParameters) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 1, 0 => p.B_v * eqEndemic p 1
    | 1, 1 => -eqEndemic p 3
    | _, _ => 0

private lemma conj_jacobianBarEe_submatrix {p : DimlessParameters} (hp : p.IsPositive) :
    (elemMat31 * jacobianBarEe p * elemMat31Inv).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (endemicUpperLeft3 p) (endemicUpperRight32 p) 0 (endemicLowerRight2 p) := by
  let B : Matrix (Fin 5) (Fin 5) ℝ := elemMat31 * jacobianBarEe p * elemMat31Inv
  let e : Fin 3 ⊕ Fin 2 ≃ Fin 5 := finSumFinEquiv
  have he0 : @finSumFinEquiv 3 2 (Sum.inl 0) = 0 := by decide
  have he1 : @finSumFinEquiv 3 2 (Sum.inl 1) = 1 := by decide
  have he2 : @finSumFinEquiv 3 2 (Sum.inl 2) = 2 := by decide
  have he3 : @finSumFinEquiv 3 2 (Sum.inr 0) = 3 := by decide
  have he4 : @finSumFinEquiv 3 2 (Sum.inr 1) = 4 := by decide
  rw [← Matrix.fromBlocks_toBlocks (B.submatrix e e)]
  congr 1
  · ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.toBlocks₁₁, Matrix.submatrix_apply, Matrix.of_apply, e,
        endemicUpperLeft3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, he0, he1, he2]
       dsimp only [B]; rw [conj_jacobianBarEe_apply hp]; rfl)
  · ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.toBlocks₁₂, Matrix.submatrix_apply, Matrix.of_apply, e,
        endemicUpperRight32, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, he0, he1, he2, he3, he4]
       dsimp only [B]; rw [conj_jacobianBarEe_apply hp]; rfl)
  · ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply, Matrix.zero_apply,
        e, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, he0, he1, he2, he3, he4]
       dsimp only [B]; rw [conj_jacobianBarEe_apply hp]; rfl)
  · ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, e,
        endemicLowerRight2, Fin.zero_eta, Fin.mk_one, he3, he4]
       dsimp only [B]; rw [conj_jacobianBarEe_apply hp]; rfl)

-- Block-matrix characteristic polynomial expansion on Fin 3 ⊕ Fin 2
private lemma charpoly_eq_mul_of_submatrix_fromBlocks
    (M : Matrix (Fin 5) (Fin 5) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (U : Matrix (Fin 3) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ)
    (h : M.submatrix (@finSumFinEquiv 3 2) (@finSumFinEquiv 3 2) = Matrix.fromBlocks A U 0 D) :
    M.charpoly = A.charpoly * D.charpoly := by
  rw [← Matrix.charpoly_reindex (@finSumFinEquiv 3 2).symm M, Matrix.reindex_apply,
    Equiv.symm_symm, h, Matrix.charpoly_fromBlocks_zero₂₁]

/-- **Characteristic polynomial factorization of `DF(Ēₑ)`**:
For every positive parameter set `p`,
`(jacobianBarEe p).charpoly = (X ^ 2 + C p.μ_D) * (X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃)`,
exhibiting the pair of purely imaginary eigenvalues `± i √μ_D` alongside the three Hurwitz-stable
eigenvalues of the cubic factor. -/
theorem jacobianBarEe_charpoly_factorization {p : DimlessParameters} (hp : p.IsPositive) :
    (jacobianBarEe p).charpoly =
      (X ^ 2 + C p.μ_D) *
        (X ^ 3 + C (endemicRouthA1 p) * X ^ 2 +
          C (endemicRouthA2 p) * X + C (endemicRouthA3 p)) := by
  have hchar_B : (elemMat31 * jacobianBarEe p * elemMat31Inv).charpoly =
      (jacobianBarEe p).charpoly := by
    rw [Matrix.charpoly_mul_comm (elemMat31 * jacobianBarEe p) elemMat31Inv,
      ← Matrix.mul_assoc, elemMat31Inv_mul_self, Matrix.one_mul]
  have hchar_blocks : (elemMat31 * jacobianBarEe p * elemMat31Inv).charpoly =
      (endemicUpperLeft3 p).charpoly * (endemicLowerRight2 p).charpoly :=
    charpoly_eq_mul_of_submatrix_fromBlocks _ _ _ _ (conj_jacobianBarEe_submatrix hp)
  have hchar2 : (endemicLowerRight2 p).charpoly = X ^ 2 + C p.μ_D := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp [endemicLowerRight2]
  rw [← hchar_B, hchar_blocks, hchar2, endemicUpperLeft3_charpoly hp, mul_comm]

end EndemicRouthHurwitz

end Papers.arxiv_2602_06178

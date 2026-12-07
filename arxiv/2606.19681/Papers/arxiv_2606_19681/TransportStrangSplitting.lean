module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "A Moment-Based Eulerian
   Method for Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows",
   arXiv:2606.19681v1, https://arxiv.org/abs/2606.19681. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2606_19681.TransportStrangStep
public import Papers.arxiv_2606_19681.EulerianTransport
public import Papers.arxiv_2606_19681.LyapunovSource

/-!
# Continuous-Space Strang Splitting for Unbounded Advection–Lyapunov Transport

Formalization of the continuous-space Strang operator splitting convergence analysis for the
unbounded first-order transport differential operator `∂_t Q + u · ∇ Q = 0` coupled with the
local Lyapunov source ODE `∂_t Q = (∇_x u) Q + Q (∇_x u)ᵀ + D`, complementing the bounded
Banach-space generator estimate in `Papers.arxiv_2606_19681.OperatorSplitting`.

## Main declarations

- `Papers.arxiv_2606_19681.exactTransportOp`, `Papers.arxiv_2606_19681.exactTransportOp_def`.
- `Papers.arxiv_2606_19681.continuousStrangStep`,
  `Papers.arxiv_2606_19681.continuousStrangRollout`,
  `Papers.arxiv_2606_19681.continuousStrangRollout_zero`,
  `Papers.arxiv_2606_19681.continuousStrangRollout_succ`.
- `Papers.arxiv_2606_19681.TransportSourceRegularity`.
- `Papers.arxiv_2606_19681.norm_continuousStrangStep_local_error_le`,
  `Papers.arxiv_2606_19681.norm_continuousStrangRollout_sub_le`.

## Source correspondence

- `moment_based_eulerian_vftle.tex`, Sections 4.1–4.4 (lines 594–655).
-/

public section

open Filter Function Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2606_19681

section TransportSourceStrangSplitting

variable {d m : ℕ}

private lemma strang_geom_sum_mul_le_gronwallEnvelope {h Λ : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ)
    (n : ℕ) :
    h * (∑ j ∈ Finset.range n, (1 + h * Λ) ^ j) ≤ gronwallEnvelope Λ ((n : ℝ) * h) := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simp [mul_comm]
  · rcases hh.eq_or_lt with rfl | hh_pos
    · simp
    · rw [geom_sum_eq (by linarith [mul_pos hh_pos hΛ_pos]),
        gronwallEnvelope_of_ne_zero hΛ_pos.ne']
      have hpow : (1 + h * Λ) ^ n ≤ Real.exp (Λ * ((n : ℝ) * h)) := calc
        (1 + h * Λ) ^ n ≤ (Real.exp (h * Λ)) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λ)]) n
        _ = Real.exp (Λ * ((n : ℝ) * h)) := by rw [← Real.exp_nat_mul]; ring_nf
      have hident : h * (((1 + h * Λ) ^ n - 1) / (1 + h * Λ - 1)) =
          ((1 + h * Λ) ^ n - 1) / Λ := by
        have := hh_pos.ne'; have := hΛ_pos.ne'; field_simp; ring
      rw [hident]
      exact div_le_div_of_nonneg_right (by linarith) hΛ_pos.le

private lemma continuousStrangStep_local_error_core
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b M_Q : ℝ} (hreg : TransportSourceRegularity d m u B a b)
    (hMQ_nn : 0 ≤ M_Q)
    {C₀fn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hC₀_symm : ∀ y, (C₀fn y).IsSymm)
    {Q_exact : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hQ : IsEulerianCovPDESolution u B a b a C₀fn Q_exact)
    (hQ_bound : ∀ y, ∀ τ ∈ Icc a b, ‖Q_exact y τ‖ ≤ M_Q)
    {t₀ dt : ℝ} (ht₀ : t₀ ∈ Icc a b) (hdt : 0 ≤ dt) (ht₁ : t₀ + dt ∈ Icc a b)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖continuousStrangStep u B a b t₀ (t₀ + dt) (fun y ↦ Q_exact y t₀) x -
        Q_exact x (t₀ + dt)‖ ≤
      strangLocalErrConst hreg M_Q * dt ^ 3 := by
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hreg.hab⟩
  let x₀ := backwardLabel u a b a (t₀ + dt) x
  let γ := detFlow u a b a x₀
  let M : ℝ → Matrix (Fin d) (Fin d) ℝ := charCovSol u B a b hreg.hab a (C₀fn x₀) x₀
  have hQ_eq : ∀ τ ∈ Icc a b, Q_exact (γ τ) τ = M τ := fun τ hτ ↦
    eulerianCovPDESolution_eq_charCovSol ha_mem hreg.u_continuousOn hreg.fderiv_u_continuousOn
      hreg.u_lip hreg.B_continuousOn hQ x₀ hτ
  have hγ_arr : γ (t₀ + dt) = x := by
    dsimp only [γ, x₀]; rw [backwardLabel_def]
    exact (detFlow_comp ht₁ hreg.u_continuousOn hreg.u_lip ha_mem ht₁ x).trans
      (detFlow_init u ht₁ x)
  have hdep_eq : backwardLabel u a b t₀ (t₀ + dt) x = γ t₀ := by
    rw [backwardLabel_def]; dsimp only [γ]
    have hc2 := detFlow_comp ha_mem hreg.u_continuousOn hreg.u_lip ht₁ ht₀ x₀
    dsimp only [γ] at hγ_arr
    rwa [hγ_arr] at hc2
  have hM_symm : (M (t₀ + dt)).IsSymm := isSymm_charCovSol u B a b hreg.hab a (hC₀_symm x₀) x₀ _
  have hQ_t₀ : Q_exact (γ t₀) t₀ = M t₀ := hQ_eq t₀ ht₀
  have hQ_t₁ : Q_exact x (t₀ + dt) = M (t₀ + dt) := by rw [← hγ_arr]; exact hQ_eq (t₀ + dt) ht₁
  have hstep_eq :
      continuousStrangStep u B a b t₀ (t₀ + dt) (fun y ↦ Q_exact y t₀) x =
        symPart (heunSourceStep (fun τ ↦ jacMatrix (fun z ↦ u z τ) x)
          (fun τ ↦ diffusionTensor B x τ) (t₀ + dt / 2) (dt / 2)
          (heunSourceStep (fun τ ↦ jacMatrix (fun z ↦ u z τ) (γ t₀))
            (fun τ ↦ diffusionTensor B (γ t₀) τ) t₀ (dt / 2) (M t₀))) := by
    rw [continuousStrangStep_def]
    simp only [add_sub_cancel_left, exactTransportOp_def, hdep_eq, hQ_t₀]
  have hM_sol := isCharacteristicCovSolution_charCovSol ha_mem hreg.u_continuousOn
    hreg.fderiv_u_continuousOn hreg.u_lip hreg.B_continuousOn (C₀fn x₀) x₀
  have hM_ode : ∀ τ ∈ Ioo a b,
      HasDerivAt M (lyapunovSourceRHS (jacMatrix (fun z ↦ u z τ) (γ τ))
        (diffusionTensor B (γ τ) τ) (M τ)) τ := fun τ hτ ↦ by
    simpa only [lyapunovSourceRHS_def,
      variationalGen_of_mem u hreg.hab a x₀ (Ioo_subset_Icc_self hτ), γ] using
      hM_sol.hasDerivAt τ hτ
  exact continuousStrangStep_local_error_aux hreg hMQ_nn ht₀ hdt ht₁ x x₀ γ M
    (continuousOn_detFlow ha_mem hreg.u_continuousOn hreg.u_lip x₀)
    (fun τ hτ ↦ detFlow_eq_integral ha_mem hreg.u_continuousOn hreg.u_lip x₀ hτ)
    hγ_arr hM_sol.continuousOn hM_ode
    (fun τ hτ ↦ by
      have hτ_ab : τ ∈ Icc a b := ⟨ht₀.1.trans hτ.1, hτ.2.trans ht₁.2⟩
      rw [← hQ_eq τ hτ_ab]; exact hQ_bound (γ τ) τ hτ_ab)
    hM_symm hstep_eq hQ_t₁

/-- **Second-order (`O(dt³)`) local truncation error** of `continuousStrangStep` (coupling the exact
unbounded transport operator `exactTransportOp` with half-step Heun Lyapunov source updates) against
any exact `IsEulerianCovPDESolution` on `[a, b]`. -/
theorem norm_continuousStrangStep_local_error_le
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b M_Q : ℝ} (hreg : TransportSourceRegularity d m u B a b) (hMQ_nn : 0 ≤ M_Q)
    {C₀fn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hC₀_symm : ∀ y, (C₀fn y).IsSymm)
    {Q_exact : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hQ : IsEulerianCovPDESolution u B a b a C₀fn Q_exact)
    (hQ_bound : ∀ y, ∀ τ ∈ Icc a b, ‖Q_exact y τ‖ ≤ M_Q) :
    ∃ C_loc : ℝ, 0 ≤ C_loc ∧
      ∀ {t₀ dt : ℝ}, t₀ ∈ Icc a b → 0 ≤ dt → t₀ + dt ∈ Icc a b →
        ∀ x : EuclideanSpace ℝ (Fin d),
          ‖continuousStrangStep u B a b t₀ (t₀ + dt) (fun y ↦ Q_exact y t₀) x -
            Q_exact x (t₀ + dt)‖ ≤ C_loc * dt ^ 3 :=
  ⟨strangLocalErrConst hreg M_Q, strangLocalErrConst_nonneg hreg hMQ_nn,
    fun {_t₀ _dt} ht₀ hdt ht₁ x ↦
      continuousStrangStep_local_error_core hreg hMQ_nn hC₀_symm hQ hQ_bound ht₀ hdt ht₁ x⟩

/-- **Second-order (`O(dt²)`) global convergence of `continuousStrangRollout`** coupling the exact
unbounded advection transport operator `exactTransportOp` with half-step Heun Lyapunov source
updates against any exact `IsEulerianCovPDESolution` on `[a, b]`. -/
theorem norm_continuousStrangRollout_sub_le
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b dt₀ M_Q : ℝ} (hreg : TransportSourceRegularity d m u B a b)
    (hdt₀ : 0 ≤ dt₀) (hMQ_nn : 0 ≤ M_Q)
    {C₀fn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hC₀_symm : ∀ y, (C₀fn y).IsSymm)
    {Q_exact : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hQ : IsEulerianCovPDESolution u B a b a C₀fn Q_exact)
    (hQ_bound : ∀ y, ∀ τ ∈ Icc a b, ‖Q_exact y τ‖ ≤ M_Q) :
    ∃ C_glob Λ : ℝ, 0 ≤ C_glob ∧ 0 ≤ Λ ∧
      ∀ {dt : ℝ} {n : ℕ}, dt ∈ Icc 0 dt₀ → a + (n : ℝ) * dt ∈ Icc a b →
        ∀ x : EuclideanSpace ℝ (Fin d),
          ‖continuousStrangRollout u B a b a dt C₀fn n x -
            Q_exact x (a + (n : ℝ) * dt)‖ ≤
            C_glob * dt ^ 2 * gronwallEnvelope Λ ((n : ℝ) * dt) := by
  rcases norm_continuousStrangStep_local_error_le hreg hMQ_nn hC₀_symm hQ hQ_bound with
    ⟨C_loc, hC_loc_nn, hloc⟩
  let Λ₀ : ℝ := 2 * hreg.MA + (dt₀ / 2) * (2 * hreg.MA) ^ 2 / 2
  let Λ : ℝ := Λ₀ + dt₀ * Λ₀ ^ 2 / 4
  have hΛ₀_nn : 0 ≤ Λ₀ := by dsimp only [Λ₀]; have := hreg.MA_nonneg; positivity
  have hΛ_nn : 0 ≤ Λ := by dsimp only [Λ]; positivity
  refine ⟨C_loc, Λ, hC_loc_nn, hΛ_nn, fun {dt n} hdt hn x ↦ ?_⟩
  have hdt_nn : 0 ≤ dt := hdt.1
  have hdt_le : dt ≤ dt₀ := hdt.2
  have hgeom : ∀ k ≤ n, ∀ y : EuclideanSpace ℝ (Fin d),
      ‖continuousStrangRollout u B a b a dt C₀fn k y -
          Q_exact y (a + (k : ℝ) * dt)‖ ≤
        C_loc * dt ^ 3 * ∑ j ∈ Finset.range k, (1 + dt * Λ) ^ j := by
    intro k
    induction k with
    | zero =>
      intro _ y
      simp only [continuousStrangRollout_zero, Nat.cast_zero, zero_mul, add_zero, hQ.init y,
        sub_self, norm_zero, Finset.range_zero, Finset.sum_empty, mul_zero, le_refl]
    | succ k ih =>
      intro hk y
      have hkn : k ≤ n := Nat.le_of_succ_le hk
      have htk_mem : a + (k : ℝ) * dt ∈ Icc a b :=
        ⟨by have : (0 : ℝ) ≤ (k : ℝ) * dt := by positivity
            linarith,
          by nlinarith [hn.2, show (k : ℝ) ≤ n from by exact_mod_cast hkn, hdt_nn]⟩
      have htk1_mem : a + ((k : ℝ) + 1) * dt ∈ Icc a b :=
        ⟨by have : (0 : ℝ) ≤ ((k : ℝ) + 1) * dt := by positivity
            linarith,
          by
            have hk1n : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
            nlinarith [hn.2, hdt_nn]⟩
      have htk_mid : a + (k : ℝ) * dt + dt / 2 ∈ Icc a b :=
        ⟨by linarith [htk_mem.1, hdt_nn], by linarith [htk1_mem.2, hdt_nn]⟩
      have htk_end : a + (k : ℝ) * dt + dt = a + ((k : ℝ) + 1) * dt := by ring
      have hstep_loc :
          ‖continuousStrangStep u B a b (a + (k : ℝ) * dt) (a + ((k : ℝ) + 1) * dt)
              (fun z ↦ Q_exact z (a + (k : ℝ) * dt)) y -
            Q_exact y (a + ((k : ℝ) + 1) * dt)‖ ≤ C_loc * dt ^ 3 := by
        rw [← htk_end]
        exact hloc htk_mem hdt_nn (by rwa [htk_end]) y
      let z := backwardLabel u a b (a + (k : ℝ) * dt) (a + ((k : ℝ) + 1) * dt) y
      let P₁ := continuousStrangRollout u B a b a dt C₀fn k
      let P₂ := fun w ↦ Q_exact w (a + (k : ℝ) * dt)
      have hstep_stab :
          ‖continuousStrangStep u B a b (a + (k : ℝ) * dt) (a + ((k : ℝ) + 1) * dt) P₁ y -
            continuousStrangStep u B a b (a + (k : ℝ) * dt) (a + ((k : ℝ) + 1) * dt) P₂ y‖ ≤
            (1 + dt * Λ) * ‖P₁ z - P₂ z‖ := by
        have hdt_step : a + ((k : ℝ) + 1) * dt - (a + (k : ℝ) * dt) = dt := by ring
        have hsub :
            continuousStrangStep u B a b (a + (k : ℝ) * dt) (a + ((k : ℝ) + 1) * dt) P₁ y -
              continuousStrangStep u B a b (a + (k : ℝ) * dt) (a + ((k : ℝ) + 1) * dt) P₂ y =
              symPart (heunSourceStep (fun τ ↦ jacMatrix (fun w ↦ u w τ) y)
                  (fun τ ↦ diffusionTensor B y τ) (a + (k : ℝ) * dt + dt / 2) (dt / 2)
                  (heunSourceStep (fun τ ↦ jacMatrix (fun w ↦ u w τ) z)
                    (fun τ ↦ diffusionTensor B z τ) (a + (k : ℝ) * dt) (dt / 2) (P₁ z)) -
                heunSourceStep (fun τ ↦ jacMatrix (fun w ↦ u w τ) y)
                  (fun τ ↦ diffusionTensor B y τ) (a + (k : ℝ) * dt + dt / 2) (dt / 2)
                  (heunSourceStep (fun τ ↦ jacMatrix (fun w ↦ u w τ) z)
                    (fun τ ↦ diffusionTensor B z τ) (a + (k : ℝ) * dt) (dt / 2) (P₂ z))) := by
          rw [continuousStrangStep_def, continuousStrangStep_def]
          simp only [hdt_step, exactTransportOp_def, z]
          ext i j; simp [symPart_apply]; ring
        rw [hsub]
        have hh2 : (a + (k : ℝ) * dt + dt / 2) + dt / 2 = a + ((k : ℝ) + 1) * dt := by ring
        have hstab1 := norm_heunSourceStep_sub_le
          (A := fun τ ↦ jacMatrix (fun w ↦ u w τ) z) (D := fun τ ↦ diffusionTensor B z τ)
          (t := a + (k : ℝ) * dt) (dt₀ := dt₀ / 2) (h := dt / 2) (M_A := hreg.MA)
          (div_nonneg hdt_nn zero_le_two) (div_le_div_of_nonneg_right hdt_le zero_le_two)
          hreg.MA_nonneg (hreg.A_bound z _ htk_mem) (hreg.A_bound z _ htk_mid) (P₁ z) (P₂ z)
        have hstab2 := norm_heunSourceStep_sub_le
          (A := fun τ ↦ jacMatrix (fun w ↦ u w τ) y) (D := fun τ ↦ diffusionTensor B y τ)
          (t := a + (k : ℝ) * dt + dt / 2) (dt₀ := dt₀ / 2) (h := dt / 2) (M_A := hreg.MA)
          (div_nonneg hdt_nn zero_le_two) (div_le_div_of_nonneg_right hdt_le zero_le_two)
          hreg.MA_nonneg (hreg.A_bound y _ htk_mid)
          (by rw [hh2]; exact hreg.A_bound y _ htk1_mem)
          (heunSourceStep (fun τ ↦ jacMatrix (fun w ↦ u w τ) z)
            (fun τ ↦ diffusionTensor B z τ) (a + (k : ℝ) * dt) (dt / 2) (P₁ z))
          (heunSourceStep (fun τ ↦ jacMatrix (fun w ↦ u w τ) z)
            (fun τ ↦ diffusionTensor B z τ) (a + (k : ℝ) * dt) (dt / 2) (P₂ z))
        have hfac : (1 + (dt / 2) * Λ₀) * (1 + (dt / 2) * Λ₀) ≤ 1 + dt * Λ := by
          have hrem : 1 + dt * Λ - (1 + (dt / 2) * Λ₀) * (1 + (dt / 2) * Λ₀) =
              dt * (dt₀ - dt) * (Λ₀ ^ 2 / 4) := by dsimp only [Λ]; ring
          have hnn : 0 ≤ dt * (dt₀ - dt) * (Λ₀ ^ 2 / 4) :=
            mul_nonneg (mul_nonneg hdt_nn (sub_nonneg.mpr hdt_le))
              (div_nonneg (sq_nonneg Λ₀) (by norm_num))
          linarith
        calc ‖symPart _‖
            ≤ ‖_‖ := norm_symPart_le_frobenius _
          _ ≤ (1 + (dt / 2) * Λ₀) * ‖heunSourceStep _ _ _ _ (P₁ z) -
                heunSourceStep _ _ _ _ (P₂ z)‖ := hstab2
          _ ≤ (1 + (dt / 2) * Λ₀) * ((1 + (dt / 2) * Λ₀) * ‖P₁ z - P₂ z‖) :=
              mul_le_mul_of_nonneg_left hstab1 (by positivity)
          _ = ((1 + (dt / 2) * Λ₀) * (1 + (dt / 2) * Λ₀)) * ‖P₁ z - P₂ z‖ := by ring
          _ ≤ (1 + dt * Λ) * ‖P₁ z - P₂ z‖ := mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
      have hrec : ‖continuousStrangRollout u B a b a dt C₀fn (k + 1) y -
            Q_exact y (a + ((k : ℝ) + 1) * dt)‖ ≤
          (1 + dt * Λ) * (C_loc * dt ^ 3 * ∑ j ∈ Finset.range k, (1 + dt * Λ) ^ j) +
            C_loc * dt ^ 3 := by
        rw [continuousStrangRollout_succ]
        calc ‖continuousStrangStep u B a b (a + (k : ℝ) * dt) (a + ((k : ℝ) + 1) * dt) P₁ y -
                Q_exact y (a + ((k : ℝ) + 1) * dt)‖
            ≤ ‖continuousStrangStep u B a b (a + (k : ℝ) * dt) (a + ((k : ℝ) + 1) * dt) P₁ y -
                  continuousStrangStep u B a b (a + (k : ℝ) * dt) (a + ((k : ℝ) + 1) * dt) P₂ y‖ +
                ‖continuousStrangStep u B a b (a + (k : ℝ) * dt) (a + ((k : ℝ) + 1) * dt) P₂ y -
                  Q_exact y (a + ((k : ℝ) + 1) * dt)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ (1 + dt * Λ) * ‖P₁ z - P₂ z‖ + C_loc * dt ^ 3 := add_le_add hstep_stab hstep_loc
          _ ≤ (1 + dt * Λ) * (C_loc * dt ^ 3 * ∑ j ∈ Finset.range k, (1 + dt * Λ) ^ j) +
                C_loc * dt ^ 3 :=
              add_le_add
                (mul_le_mul_of_nonneg_left (ih hkn z) (show 0 ≤ 1 + dt * Λ by positivity)) le_rfl
      have hsum_id : (1 + dt * Λ) * (C_loc * dt ^ 3 * ∑ j ∈ Finset.range k, (1 + dt * Λ) ^ j) +
            C_loc * dt ^ 3 =
          C_loc * dt ^ 3 * ∑ j ∈ Finset.range (k + 1), (1 + dt * Λ) ^ j := by
        have heq : ∑ j ∈ Finset.range k, (1 + dt * Λ) ^ (j + 1) =
            (1 + dt * Λ) * ∑ j ∈ Finset.range k, (1 + dt * Λ) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
        rw [Finset.sum_range_succ', pow_zero, heq]
        ring
      rw [← hsum_id]
      simpa only [Nat.cast_add, Nat.cast_one] using hrec
  calc ‖continuousStrangRollout u B a b a dt C₀fn n x - Q_exact x (a + (n : ℝ) * dt)‖
      ≤ C_loc * dt ^ 3 * ∑ j ∈ Finset.range n, (1 + dt * Λ) ^ j := hgeom n le_rfl x
    _ = C_loc * dt ^ 2 * (dt * ∑ j ∈ Finset.range n, (1 + dt * Λ) ^ j) := by ring
    _ ≤ C_loc * dt ^ 2 * gronwallEnvelope Λ ((n : ℝ) * dt) :=
        mul_le_mul_of_nonneg_left (strang_geom_sum_mul_le_gronwallEnvelope hdt_nn hΛ_nn n)
          (by positivity)

/-- Unconditional non-degenerate joint non-vacuity witness for `TransportSourceRegularity`,
`IsEulerianCovPDESolution`, boundedness `‖Q_exact‖ ≤ 2`, and the resulting continuous Strang
local/global error theorems (`u ≡ e₀ ≠ 0`, `B ≡ I₂ ≠ 0`, `Q_exact(x, t) = t • I₂`). -/
theorem exists_transportSourceRegularity_joint_witness :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ EuclideanSpace.single 0 1
    let B : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    let C₀fn : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let Q_exact : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ t ↦ t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    u 0 0 ≠ 0 ∧ B 0 0 ≠ 0 ∧ Q_exact 0 1 ≠ 0 ∧
      Nonempty (TransportSourceRegularity 2 2 u B 0 1) ∧
      (∀ y, (C₀fn y).IsSymm) ∧
      IsEulerianCovPDESolution u B 0 1 0 C₀fn Q_exact ∧
      (∀ y, ∀ τ ∈ Icc (0 : ℝ) 1, ‖Q_exact y τ‖ ≤ 2) := by
  intro u B C₀fn Q_exact
  have hu_nz : u 0 0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [u] at h0
  have hB_nz : B 0 0 ≠ 0 := one_ne_zero
  have hQ_nz : Q_exact 0 1 ≠ 0 := by simp [Q_exact]
  have hjac_zero : ∀ τ : ℝ, ∀ z : EuclideanSpace ℝ (Fin 2),
      jacMatrix (fun w ↦ u w τ) z = 0 := fun τ z ↦ by
    ext i j
    simp [jacMatrix_def, u]
  have hD_one : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ τ : ℝ,
      diffusionTensor B x τ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun x τ ↦ by
    simp [diffusionTensor_def, B]
  have hnorm_one_le : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 2 := by
    simp only [Matrix.frobenius_norm_def, Matrix.one_apply]
    simp only [Fin.sum_univ_two, Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero,
      norm_one, norm_zero]
    norm_num
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hreg : TransportSourceRegularity 2 2 u B 0 1 :=
    { hab := zero_le_one
      u_continuousOn := continuousOn_const
      fderiv_u_continuousOn := by
        have hconst : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
            fderiv ℝ (fun x ↦ u x p.1) p.2) = fun _ ↦ 0 := by
          funext p; simp [u]
        rw [hconst]; exact continuousOn_const
      Ku := 0
      Ku_nonneg := le_rfl
      u_lip := fun _ _ x y ↦ by simp [u]
      Lut := 0
      Lut_nonneg := le_rfl
      u_time_lip := fun _ _ _ _ _ ↦ by simp [u]
      Mu := 1
      Mu_nonneg := zero_le_one
      u_bound := fun _ _ _ ↦ by
        rw [EuclideanSpace.norm_eq]
        simp [u]
      B_continuousOn := continuousOn_const
      MA := 0
      MA_nonneg := le_rfl
      A_bound := fun x τ _ ↦ by rw [hjac_zero τ x, norm_zero]
      MD := 2
      MD_nonneg := zero_le_two
      D_bound := fun x τ _ ↦ by rw [hD_one x τ]; exact hnorm_one_le
      DA := fun _ ↦ 0
      A_hasFDerivAt := fun p ↦ by
        have heq : (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
            jacMatrix (fun z ↦ u z q.2) q.1) = fun _ ↦ 0 := by
          funext q; exact hjac_zero q.2 q.1
        rw [heq]; exact hasFDerivAt_const 0 p
      LA1 := 0
      LA1_nonneg := le_rfl
      DA_bound := fun _ _ ↦ by simp
      LA2 := 0
      LA2_nonneg := le_rfl
      DA_lip := fun _ _ _ ↦ by simp
      DD := fun _ ↦ 0
      D_hasFDerivAt := fun p ↦ by
        have heq : (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
            diffusionTensor B q.1 q.2) = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          funext q; exact hD_one q.1 q.2
        rw [heq]; exact hasFDerivAt_const 1 p
      LD1 := 0
      LD1_nonneg := le_rfl
      DD_bound := fun _ _ ↦ by simp
      LD2 := 0
      LD2_nonneg := le_rfl
      DD_lip := fun _ _ _ ↦ by simp }
  have hQ_sol : IsEulerianCovPDESolution u B 0 1 0 C₀fn Q_exact :=
    { continuousOn := (continuous_snd.smul continuous_const).continuousOn
      init := fun _ ↦ by simp [Q_exact, C₀fn]
      hasFDerivAt := fun x t _ ↦ by
        let DQ_t : ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
          (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Matrix (Fin 2) (Fin 2) ℝ)
        refine ⟨0, DQ_t, ?_, ?_⟩
        · have heq : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
              Matrix (Fin 2) (Fin 2) ℝ).coprod DQ_t =
              (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).smulRight
                (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
            apply ContinuousLinearMap.ext
            rintro ⟨v, s⟩
            simp [DQ_t]
          rw [heq]
          exact hasFDerivAt_snd.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
        · rw [hjac_zero t x, hD_one x t]
          simp [DQ_t] }
  have hQ_bd : ∀ y, ∀ τ ∈ Icc (0 : ℝ) 1, ‖Q_exact y τ‖ ≤ 2 := fun _ τ hτ ↦ by
    calc ‖Q_exact 0 τ‖ = |τ| * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
          simp [Q_exact, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * 2 := mul_le_mul (abs_le.2 ⟨by linarith [hτ.1], hτ.2⟩) hnorm_one_le
          (norm_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  refine ⟨hu_nz, hB_nz, hQ_nz, ⟨hreg⟩, fun _ ↦ Matrix.isSymm_zero, hQ_sol, hQ_bd⟩

end TransportSourceStrangSplitting

end Papers.arxiv_2606_19681

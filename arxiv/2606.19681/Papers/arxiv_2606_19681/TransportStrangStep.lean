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

/-- **Exact advection transport operator** associated with the unbounded first-order differential
operator `∂_t Q + u · ∇ Q = 0`:
`exactTransportOp u a b t₀ t₁ Q x = Q (backwardLabel u a b t₀ t₁ x)`. -/
@[expose] noncomputable def exactTransportOp
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b t₀ t₁ : ℝ) (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Q (backwardLabel u a b t₀ t₁ x)

/-- Unfolded definition of `Papers.arxiv_2606_19681.exactTransportOp`. -/
theorem exactTransportOp_def
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b t₀ t₁ : ℝ) (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    exactTransportOp u a b t₀ t₁ Q x = Q (backwardLabel u a b t₀ t₁ x) := rfl

/-- Continuous-space **Strang operator splitting step** coupling the exact advection flow
`exactTransportOp` of `∂_t Q + u · ∇ Q = 0` with half-step local Heun Lyapunov source updates:
`S_{dt/2}^{t₁} ∘ T_{t₀ → t₁} ∘ S_{dt/2}^{t₀}` followed by `symPart`. -/
@[expose] noncomputable def continuousStrangStep
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b t₀ t₁ : ℝ) (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  let dt := t₁ - t₀
  let Q₁ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun y ↦
    heunSourceStep (fun τ ↦ jacMatrix (fun z ↦ u z τ) y)
      (fun τ ↦ diffusionTensor B y τ) t₀ (dt / 2) (Q y)
  let Q₂ := exactTransportOp u a b t₀ t₁ Q₁ x
  symPart (heunSourceStep (fun τ ↦ jacMatrix (fun z ↦ u z τ) x)
    (fun τ ↦ diffusionTensor B x τ) (t₀ + dt / 2) (dt / 2) Q₂)

/-- Unfolded definition of `continuousStrangStep`. -/
theorem continuousStrangStep_def
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b t₀ t₁ : ℝ) (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    continuousStrangStep u B a b t₀ t₁ Q x =
      symPart (heunSourceStep (fun τ ↦ jacMatrix (fun z ↦ u z τ) x)
        (fun τ ↦ diffusionTensor B x τ) (t₀ + (t₁ - t₀) / 2) ((t₁ - t₀) / 2)
        (exactTransportOp u a b t₀ t₁ (fun y ↦
          heunSourceStep (fun τ ↦ jacMatrix (fun z ↦ u z τ) y)
            (fun τ ↦ diffusionTensor B y τ) t₀ ((t₁ - t₀) / 2) (Q y)) x)) := rfl

/-- Multi-step rollout of `continuousStrangStep` starting from `C₀fn` at time `t₀` with time step
`dt`. -/
@[expose] noncomputable def continuousStrangRollout
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b t₀ dt : ℝ) (C₀fn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ
  | 0 => C₀fn
  | k + 1 =>
      continuousStrangStep u B a b (t₀ + (k : ℝ) * dt) (t₀ + ((k : ℝ) + 1) * dt)
        (continuousStrangRollout u B a b t₀ dt C₀fn k)

/-- Unfolded base case of `continuousStrangRollout`. -/
@[simp, grind =]
theorem continuousStrangRollout_zero
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b t₀ dt : ℝ) (C₀fn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    continuousStrangRollout u B a b t₀ dt C₀fn 0 = C₀fn := rfl

/-- Recursive step identity for `continuousStrangRollout`. -/
@[simp, grind =]
theorem continuousStrangRollout_succ
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b t₀ dt : ℝ) (C₀fn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    continuousStrangRollout u B a b t₀ dt C₀fn (k + 1) =
      continuousStrangStep u B a b (t₀ + (k : ℝ) * dt) (t₀ + ((k : ℝ) + 1) * dt)
        (continuousStrangRollout u B a b t₀ dt C₀fn k) := rfl

/-- Regularity and derivative-bound data for `(u, B)` on `[a, b]` supporting `O(dt²)` convergence
of continuous-space Strang operator splitting for the unbounded transport PDE coupled with the
Lyapunov source equation. -/
structure TransportSourceRegularity (d m : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b : ℝ) where
  /-- Endpoint ordering `a ≤ b`. -/
  hab : a ≤ b
  /-- Joint continuity of `u` on `ℝᵈ × [a, b]`. -/
  u_continuousOn : ContinuousOn (Function.uncurry u) (univ ×ˢ Icc a b)
  /-- Joint continuity of `D_x u` on `[a, b] × ℝᵈ`. -/
  fderiv_u_continuousOn : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
    fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ)
  /-- Spatial Lipschitz constant for `u`. -/
  Ku : ℝ
  Ku_nonneg : 0 ≤ Ku
  u_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ Ku * ‖x - y‖
  /-- Temporal Lipschitz constant for `u`. -/
  Lut : ℝ
  Lut_nonneg : 0 ≤ Lut
  u_time_lip : ∀ x, ∀ τ₁ ∈ Icc a b, ∀ τ₂ ∈ Icc a b, ‖u x τ₁ - u x τ₂‖ ≤ Lut * |τ₁ - τ₂|
  /-- Uniform bound for `‖u‖` on `ℝᵈ × [a, b]`. -/
  Mu : ℝ
  Mu_nonneg : 0 ≤ Mu
  u_bound : ∀ x, ∀ τ ∈ Icc a b, ‖u x τ‖ ≤ Mu
  /-- Joint continuity of `B` on `ℝᵈ × [a, b]`. -/
  B_continuousOn : ContinuousOn (Function.uncurry B) (univ ×ˢ Icc a b)
  /-- Uniform Frobenius bound for `A(x, τ) = ∇_x u(x, τ)` on `ℝᵈ × [a, b]`. -/
  MA : ℝ
  MA_nonneg : 0 ≤ MA
  A_bound : ∀ x, ∀ τ ∈ Icc a b, ‖jacMatrix (fun z ↦ u z τ) x‖ ≤ MA
  /-- Uniform Frobenius bound for `D(x, τ) = B(x, τ) B(x, τ)ᵀ` on `ℝᵈ × [a, b]`. -/
  MD : ℝ
  MD_nonneg : 0 ≤ MD
  D_bound : ∀ x, ∀ τ ∈ Icc a b, ‖diffusionTensor B x τ‖ ≤ MD
  /-- Joint Fréchet derivative of `(x, τ) ↦ ∇_x u(x, τ)` with bounded/Lipschitz derivative. -/
  DA : EuclideanSpace ℝ (Fin d) × ℝ →
    (EuclideanSpace ℝ (Fin d) × ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ)
  A_hasFDerivAt : ∀ p, HasFDerivAt
    (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ jacMatrix (fun z ↦ u z q.2) q.1) (DA p) p
  /-- Uniform operator norm bound on `DA`. -/
  LA1 : ℝ
  LA1_nonneg : 0 ≤ LA1
  DA_bound : ∀ p v, ‖DA p v‖ ≤ LA1 * ‖v‖
  /-- Uniform Lipschitz constant for `DA`. -/
  LA2 : ℝ
  LA2_nonneg : 0 ≤ LA2
  DA_lip : ∀ p q v, ‖(DA p - DA q) v‖ ≤ LA2 * ‖p - q‖ * ‖v‖
  /-- Joint Fréchet derivative of `(x, τ) ↦ D(x, τ)` with bounded/Lipschitz derivative. -/
  DD : EuclideanSpace ℝ (Fin d) × ℝ →
    (EuclideanSpace ℝ (Fin d) × ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ)
  D_hasFDerivAt : ∀ p, HasFDerivAt
    (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ diffusionTensor B q.1 q.2) (DD p) p
  /-- Uniform operator norm bound on `DD`. -/
  LD1 : ℝ
  LD1_nonneg : 0 ≤ LD1
  DD_bound : ∀ p v, ‖DD p v‖ ≤ LD1 * ‖v‖
  /-- Uniform Lipschitz constant for `DD`. -/
  LD2 : ℝ
  LD2_nonneg : 0 ≤ LD2
  DD_lip : ∀ p q v, ‖(DD p - DD q) v‖ ≤ LD2 * ‖p - q‖ * ‖v‖

theorem norm_symPart_le_frobenius (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖symPart M‖ ≤ ‖M‖ := by
  rw [symPart_def]
  calc
    ‖(1 / 2 : ℝ) • (M + Mᵀ)‖
        = (1 / 2 : ℝ) * ‖M + Mᵀ‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * (‖M‖ + ‖Mᵀ‖) := by gcongr; exact norm_add_le _ _
    _ = ‖M‖ := by rw [Matrix.frobenius_norm_transpose]; ring

private lemma prod_norm_le_add {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (x : E) (y : F) : ‖(x, y)‖ ≤ ‖x‖ + ‖y‖ :=
  max_le (le_add_of_nonneg_right (norm_nonneg y)) (le_add_of_nonneg_left (norm_nonneg x))

private lemma continuous_clm_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f' : E → E →L[ℝ] F} {L : ℝ}
    (hL : ∀ p q v, ‖(f' p - f' q) v‖ ≤ L * ‖p - q‖ * ‖v‖) (p q w : E) :
    Continuous (fun t : ℝ ↦ f' (p + t • q) w) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  let M : ℝ := |L| * ‖q‖ * ‖w‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM, fun s hs ↦ ?_⟩
  rw [dist_eq_norm]
  have hsub : f' (p + s • q) w - f' (p + t • q) w =
      (f' (p + s • q) - f' (p + t • q)) w := rfl
  rw [hsub]
  have hdiff : (p + s • q) - (p + t • q) = (s - t) • q := by module
  calc ‖(f' (p + s • q) - f' (p + t • q)) w‖
      ≤ L * ‖(p + s • q) - (p + t • q)‖ * ‖w‖ := hL _ _ w
    _ = L * (|s - t| * ‖q‖) * ‖w‖ := by rw [hdiff, norm_smul, Real.norm_eq_abs]
    _ ≤ |L| * (dist s t * ‖q‖) * ‖w‖ := by
        rw [Real.dist_eq]
        gcongr; exact le_abs_self L
    _ < M * (ε / M) := by
        have hlt : dist s t * (|L| * ‖q‖ * ‖w‖) ≤ (ε / M) * (|L| * ‖q‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_right hs.le (by positivity)
        have h1 : (ε / M) * (|L| * ‖q‖ * ‖w‖) < (ε / M) * M := by
          gcongr; dsimp only [M]; linarith
        linarith
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma norm_sub_fderiv_le_of_lip {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {f' : E → E →L[ℝ] F} {L : ℝ}
    (hf : ∀ p, HasFDerivAt f (f' p) p)
    (hL : ∀ p q v, ‖(f' p - f' q) v‖ ≤ L * ‖p - q‖ * ‖v‖) (p q : E) :
    ‖f q - f p - f' p (q - p)‖ ≤ (L / 2) * ‖q - p‖ ^ 2 := by
  let g : ℝ → F := fun t ↦ f (p + t • (q - p)) - t • f' p (q - p)
  have hg : ∀ t : ℝ, HasDerivAt g ((f' (p + t • (q - p)) - f' p) (q - p)) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ p + s • (q - p)) (q - p) t := by
      simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
    have hfline : HasDerivAt (fun s : ℝ ↦ f (p + s • (q - p)))
        (f' (p + t • (q - p)) (q - p)) t :=
      (hf (p + t • (q - p))).comp_hasDerivAt t hline
    have hlin2 : HasDerivAt (fun s : ℝ ↦ s • f' p (q - p)) (f' p (q - p)) t := by
      simpa using (hasDerivAt_id t).smul_const (f' p (q - p))
    have hsub_eq : g = (fun s : ℝ ↦ f (p + s • (q - p))) - fun s : ℝ ↦ s • f' p (q - p) :=
      rfl
    rw [hsub_eq]
    simpa [sub_apply] using hfline.sub hlin2
  have hg_cont : Continuous (fun t : ℝ ↦ (f' (p + t • (q - p)) - f' p) (q - p)) :=
    (continuous_clm_line hL p (q - p) (q - p)).sub continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hg t) (hg_cont.intervalIntegrable 0 1)
  have heq : f q - f p - f' p (q - p) =
      ∫ t in (0 : ℝ)..1, (f' (p + t • (q - p)) - f' p) (q - p) := by
    rw [hftc]; simp only [g, one_smul, zero_smul, add_sub_cancel, add_zero, sub_zero]; abel
  rw [heq]
  have hle : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(f' (p + t • (q - p)) - f' p) (q - p)‖ ≤ (L * ‖q - p‖ ^ 2) * t := by
    intro t ht
    calc ‖(f' (p + t • (q - p)) - f' p) (q - p)‖
        ≤ L * ‖(p + t • (q - p)) - p‖ * ‖q - p‖ := hL _ _ _
      _ = (L * ‖q - p‖ ^ 2) * t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]; ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (a := (0 : ℝ)) (b := 1) (by norm_num)
    (Filter.Eventually.of_forall fun t ht ↦ hle t ⟨ht.1.le, ht.2⟩)
    ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
  calc ‖∫ t in (0 : ℝ)..1, (f' (p + t • (q - p)) - f' p) (q - p)‖
      ≤ ∫ t in (0 : ℝ)..1, (L * ‖q - p‖ ^ 2) * t := hint
    _ = (L / 2) * ‖q - p‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]; ring

private lemma norm_sub_le_of_hasFDerivAt_bound {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {f' : E → E →L[ℝ] F} {L L₂ : ℝ}
    (hf : ∀ p, HasFDerivAt f (f' p) p)
    (hL : ∀ p v, ‖f' p v‖ ≤ L * ‖v‖)
    (hL₂ : ∀ p q v, ‖(f' p - f' q) v‖ ≤ L₂ * ‖p - q‖ * ‖v‖) (p q : E) :
    ‖f q - f p‖ ≤ L * ‖q - p‖ := by
  have hg : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (p + s • (q - p)))
      (f' (p + t • (q - p)) (q - p)) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ p + s • (q - p)) (q - p) t := by
      simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
    exact (hf (p + t • (q - p))).comp_hasDerivAt t hline
  have hg_cont : Continuous (fun t : ℝ ↦ f' (p + t • (q - p)) (q - p)) :=
    continuous_clm_line hL₂ p (q - p) (q - p)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hg t) (hg_cont.intervalIntegrable 0 1)
  have heq : f q - f p = ∫ t in (0 : ℝ)..1, f' (p + t • (q - p)) (q - p) := by
    rw [hftc]; simp
  rw [heq]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := L * ‖q - p‖)
    (f := fun t ↦ f' (p + t • (q - p)) (q - p)) (fun t _ ↦ hL _ _)
  simpa using hint

private def lOp {d : ℕ} (A Q : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  A * Q + Q * Aᵀ

private lemma norm_lOp_le {d : ℕ} (A Q : Matrix (Fin d) (Fin d) ℝ) :
    ‖lOp A Q‖ ≤ 2 * ‖A‖ * ‖Q‖ := by
  rw [lOp]
  calc ‖A * Q + Q * Aᵀ‖
      ≤ ‖A * Q‖ + ‖Q * Aᵀ‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖Q‖ + ‖Q‖ * ‖Aᵀ‖ :=
        add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
    _ = 2 * ‖A‖ * ‖Q‖ := by rw [Matrix.frobenius_norm_transpose]; ring

private lemma lyapunovSourceRHS_eq_lOp_add {d : ℕ} (A D Q : Matrix (Fin d) (Fin d) ℝ) :
    lyapunovSourceRHS A D Q = lOp A Q + D := rfl

private lemma lOp_sub_left {d : ℕ} (A₁ A₂ Q : Matrix (Fin d) (Fin d) ℝ) :
    lOp (A₁ - A₂) Q = lOp A₁ Q - lOp A₂ Q := by
  simp only [lOp, Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]; abel

private lemma lOp_sub_right {d : ℕ} (A Q₁ Q₂ : Matrix (Fin d) (Fin d) ℝ) :
    lOp A (Q₁ - Q₂) = lOp A Q₁ - lOp A Q₂ := by
  simp only [lOp, Matrix.mul_sub, Matrix.sub_mul]; abel

private lemma lOp_add_left {d : ℕ} (A₁ A₂ Q : Matrix (Fin d) (Fin d) ℝ) :
    lOp (A₁ + A₂) Q = lOp A₁ Q + lOp A₂ Q := by
  simp only [lOp, Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add]; abel

private lemma lOp_add_right {d : ℕ} (A Q₁ Q₂ : Matrix (Fin d) (Fin d) ℝ) :
    lOp A (Q₁ + Q₂) = lOp A Q₁ + lOp A Q₂ := by
  simp only [lOp, Matrix.mul_add, Matrix.add_mul]; abel

private lemma lOp_smul_left {d : ℕ} (c : ℝ) (A Q : Matrix (Fin d) (Fin d) ℝ) :
    lOp (c • A) Q = c • lOp A Q := by
  simp only [lOp, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, smul_add]

private lemma lOp_smul_right {d : ℕ} (c : ℝ) (A Q : Matrix (Fin d) (Fin d) ℝ) :
    lOp A (c • Q) = c • lOp A Q := by
  simp only [lOp, Matrix.mul_smul, Matrix.smul_mul, smul_add]

private lemma continuousOn_entry_of_hasFDerivAt_bound
    {f : EuclideanSpace ℝ (Fin d) × ℝ → Matrix (Fin d) (Fin d) ℝ}
    {f' : EuclideanSpace ℝ (Fin d) × ℝ →
      (EuclideanSpace ℝ (Fin d) × ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ)}
    {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hf : ∀ p, HasFDerivAt f (f' p) p)
    (hb : ∀ p v, ‖f' p v‖ ≤ L₁ * ‖v‖)
    (hl : ∀ p q v, ‖(f' p - f' q) v‖ ≤ L₂ * ‖p - q‖ * ‖v‖)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {s₁ s₂ : ℝ} (hγ : ContinuousOn γ (Icc s₁ s₂))
    (i j : Fin d) :
    ContinuousOn (fun τ ↦ f (γ τ, τ) i j) (Icc s₁ s₂) := by
  rw [Metric.continuousOn_iff]
  intro τ hτ ε hε
  let K : ℝ := L₁ + 1
  have hK : 0 < K := by positivity
  obtain ⟨δ, hδ, hγ_δ⟩ := (Metric.continuousOn_iff.mp hγ) τ hτ (ε / K) (by positivity)
  refine ⟨min δ (ε / K), lt_min hδ (by positivity), fun s hs hdist ↦ ?_⟩
  have hpair : ‖(γ s, s) - (γ τ, τ)‖ < ε / K := by
    rw [← dist_eq_norm, Prod.dist_eq, max_lt_iff]
    exact ⟨hγ_δ s hs (lt_of_lt_of_le hdist (min_le_left _ _)),
      lt_of_lt_of_le hdist (min_le_right _ _)⟩
  rw [Real.dist_eq, ← Matrix.sub_apply]
  calc |((f (γ s, s) - f (γ τ, τ)) i j)|
      ≤ ‖f (γ s, s) - f (γ τ, τ)‖ := by
        simpa using Matrix.norm_apply_le_frobenius_norm (f (γ s, s) - f (γ τ, τ)) i j
    _ ≤ L₁ * ‖(γ s, s) - (γ τ, τ)‖ :=
        norm_sub_le_of_hasFDerivAt_bound hf hb hl (γ τ, τ) (γ s, s)
    _ ≤ L₁ * (ε / K) := mul_le_mul_of_nonneg_left hpair.le hL₁
    _ < K * (ε / K) := mul_lt_mul_of_pos_right (by dsimp only [K]; linarith) (by positivity)
    _ = ε := mul_div_cancel₀ ε hK.ne'

private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      have hsub : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hsub]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_lyapunovSourceRHS_curve
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b : ℝ} (hreg : TransportSourceRegularity d m u B a b)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {s₁ s₂ : ℝ} (_hsub : Icc s₁ s₂ ⊆ Icc a b)
    (hγ_cont : ContinuousOn γ (Icc s₁ s₂))
    (hM_cont : ContinuousOn M (Icc s₁ s₂)) :
    ContinuousOn
      (fun τ ↦ lyapunovSourceRHS (jacMatrix (fun z ↦ u z τ) (γ τ))
        (diffusionTensor B (γ τ) τ) (M τ))
      (Icc s₁ s₂) := by
  have hM_e : ∀ i j : Fin d, ContinuousOn (fun τ ↦ M τ i j) (Icc s₁ s₂) := fun i j ↦
    (continuous_apply_apply i j).comp_continuousOn hM_cont
  have hA_e : ∀ i j : Fin d,
      ContinuousOn (fun τ ↦ jacMatrix (fun z ↦ u z τ) (γ τ) i j) (Icc s₁ s₂) := fun i j ↦
    continuousOn_entry_of_hasFDerivAt_bound hreg.LA1_nonneg
      hreg.A_hasFDerivAt hreg.DA_bound hreg.DA_lip hγ_cont i j
  have hD_e : ∀ i j : Fin d,
      ContinuousOn (fun τ ↦ diffusionTensor B (γ τ) τ i j) (Icc s₁ s₂) := fun i j ↦
    continuousOn_entry_of_hasFDerivAt_bound hreg.LD1_nonneg
      hreg.D_hasFDerivAt hreg.DD_bound hreg.DD_lip hγ_cont i j
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  simp only [lyapunovSourceRHS_eq_lOp_add, lOp, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact ((continuousOn_sum_finset Finset.univ fun k _ ↦ (hA_e i k).mul (hM_e k j)).add
    (continuousOn_sum_finset Finset.univ fun k _ ↦ (hM_e i k).mul (hA_e j k))).add (hD_e i j)

private lemma exact_cov_taylor_aux
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b M_Q M_L C_γ C_A1 C_D1 C_A2 C_D2 C_M1 C_M2 : ℝ}
    (hreg : TransportSourceRegularity d m u B a b)
    (hML : M_L = 2 * hreg.MA * M_Q + hreg.MD)
    (hCγ : C_γ = hreg.Ku * hreg.Mu + hreg.Lut)
    (hCA1 : C_A1 = hreg.LA1 * (hreg.Mu + 1))
    (hCD1 : C_D1 = hreg.LD1 * (hreg.Mu + 1))
    (hCA2 : C_A2 = (hreg.LA2 / 2) * (hreg.Mu + 1) ^ 2 + hreg.LA1 * C_γ)
    (hCD2 : C_D2 = (hreg.LD2 / 2) * (hreg.Mu + 1) ^ 2 + hreg.LD1 * C_γ)
    (hCM1 : C_M1 = 2 * C_A1 * M_Q + 2 * hreg.MA * M_L + C_D1)
    (hCM2 : C_M2 = 2 * C_A2 * M_Q + 2 * C_A1 * M_L + hreg.MA * C_M1 + C_D2)
    {t₀ dt : ℝ} (ht₀ : t₀ ∈ Icc a b) (hdt : 0 ≤ dt) (ht₁ : t₀ + dt ∈ Icc a b)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_int : ∀ τ ∈ Icc a b, γ τ = x₀ + ∫ s in a..τ, u (γ s) s)
    (hM_cont : ContinuousOn M (Icc a b))
    (hM_ode : ∀ τ ∈ Ioo a b,
      HasDerivAt M (lyapunovSourceRHS (jacMatrix (fun z ↦ u z τ) (γ τ))
        (diffusionTensor B (γ τ) τ) (M τ)) τ)
    (hM_bound : ∀ τ ∈ Icc t₀ (t₀ + dt), ‖M τ‖ ≤ M_Q) :
    (∀ τ ∈ Icc 0 dt, ‖γ (t₀ + τ) - γ t₀‖ ≤ hreg.Mu * τ) ∧
    (∀ τ ∈ Icc 0 dt, ‖γ (t₀ + τ) - γ t₀ - τ • u (γ t₀) t₀‖ ≤ C_γ * τ ^ 2) ∧
    ‖M (t₀ + dt) - M t₀ -
        dt • (lOp (jacMatrix (fun z ↦ u z t₀) (γ t₀)) (M t₀) + diffusionTensor B (γ t₀) t₀) -
        (dt ^ 2 / 2) • (lOp (hreg.DA (γ t₀, t₀) (u (γ t₀) t₀, 1)) (M t₀) +
          lOp (jacMatrix (fun z ↦ u z t₀) (γ t₀))
            (lOp (jacMatrix (fun z ↦ u z t₀) (γ t₀)) (M t₀) + diffusionTensor B (γ t₀) t₀) +
          hreg.DD (γ t₀, t₀) (u (γ t₀) t₀, 1))‖ ≤ (C_M2 / 3) * dt ^ 3 := by
  let A_fn : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun y τ ↦ jacMatrix (fun z ↦ u z τ) y
  let D_fn : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun y τ ↦ diffusionTensor B y τ
  let p₀ : EuclideanSpace ℝ (Fin d) × ℝ := (γ t₀, t₀)
  let v₀ : EuclideanSpace ℝ (Fin d) × ℝ := (u (γ t₀) t₀, 1)
  let A₀ := A_fn (γ t₀) t₀
  let D₀ := D_fn (γ t₀) t₀
  let M₀ := M t₀
  let A'₀ := hreg.DA p₀ v₀
  let D'₀ := hreg.DD p₀ v₀
  let M'₀ := lOp A₀ M₀ + D₀
  let M''₀ := lOp A'₀ M₀ + lOp A₀ M'₀ + D'₀
  have hL_bound : ∀ τ ∈ Icc t₀ (t₀ + dt),
      ‖lyapunovSourceRHS (A_fn (γ τ) τ) (D_fn (γ τ) τ) (M τ)‖ ≤ M_L := by
    intro τ hτ
    have hτ_ab : τ ∈ Icc a b := ⟨ht₀.1.trans hτ.1, hτ.2.trans ht₁.2⟩
    rw [lyapunovSourceRHS_eq_lOp_add]
    refine (norm_add_le _ _).trans ?_
    calc ‖lOp (A_fn (γ τ) τ) (M τ)‖ + ‖D_fn (γ τ) τ‖
        ≤ 2 * ‖A_fn (γ τ) τ‖ * ‖M τ‖ + ‖D_fn (γ τ) τ‖ :=
          add_le_add (norm_lOp_le _ _) le_rfl
      _ ≤ 2 * hreg.MA * M_Q + hreg.MD := add_le_add
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hreg.A_bound _ τ hτ_ab) zero_le_two) (norm_nonneg _)
            |>.trans (mul_le_mul_of_nonneg_left (hM_bound τ hτ) (by linarith [hreg.MA_nonneg])))
          (hreg.D_bound _ τ hτ_ab)
      _ = M_L := hML.symm
  have hγ_inc : ∀ τ ∈ Icc 0 dt, ‖γ (t₀ + τ) - γ t₀‖ ≤ hreg.Mu * τ := by
    intro τ hτ
    have hτ_ab : t₀ + τ ∈ Icc a b := ⟨by linarith [ht₀.1, hτ.1], by linarith [ht₁.2, hτ.2]⟩
    have hcomp : γ (t₀ + τ) - γ t₀ = ∫ s in t₀..(t₀ + τ), u (γ s) s := by
      rw [hγ_int _ hτ_ab, hγ_int _ ht₀]
      have huc : ContinuousOn (fun s ↦ u (γ s) s) (Icc a b) :=
        hreg.u_continuousOn.comp (hγ_cont.prodMk continuousOn_id) fun s hs ↦ ⟨mem_univ _, hs⟩
      have h1 : IntervalIntegrable (fun s ↦ u (γ s) s) volume a b :=
        huc.intervalIntegrable_of_Icc hreg.hab
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (a := a) (b := t₀) (c := t₀ + τ) (f := fun s ↦ u (γ s) s)
        (h1.mono_set (by
          rw [uIcc_of_le hreg.hab, uIcc_of_le ht₀.1]; exact Icc_subset_Icc_right ht₀.2))
        (h1.mono_set (by
          rw [uIcc_of_le hreg.hab, uIcc_of_le (by linarith [hτ.1])]
          exact Icc_subset_Icc ht₀.1 hτ_ab.2))
      rw [← hadd]
      abel
    rw [hcomp]
    calc ‖∫ s in t₀..(t₀ + τ), u (γ s) s‖
        ≤ hreg.Mu * |t₀ + τ - t₀| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
          rw [uIoc_of_le (by linarith [hτ.1])] at hs
          exact hreg.u_bound _ s ⟨by linarith [ht₀.1, hs.1], by linarith [hτ_ab.2, hs.2]⟩
      _ = hreg.Mu * τ := by
          rw [add_sub_cancel_left, abs_of_nonneg hτ.1]
  have hγ_tay : ∀ τ ∈ Icc 0 dt,
      ‖γ (t₀ + τ) - γ t₀ - τ • u (γ t₀) t₀‖ ≤ C_γ * τ ^ 2 := by
    intro τ hτ
    have hτ_ab : t₀ + τ ∈ Icc a b := ⟨by linarith [ht₀.1, hτ.1], by linarith [ht₁.2, hτ.2]⟩
    have hcomp : γ (t₀ + τ) - γ t₀ - τ • u (γ t₀) t₀ =
        ∫ s in t₀..(t₀ + τ), (u (γ s) s - u (γ t₀) t₀) := by
      have hsub : γ (t₀ + τ) - γ t₀ = ∫ s in t₀..(t₀ + τ), u (γ s) s := by
        rw [hγ_int _ hτ_ab, hγ_int _ ht₀]
        have huc : ContinuousOn (fun s ↦ u (γ s) s) (Icc a b) :=
          hreg.u_continuousOn.comp (hγ_cont.prodMk continuousOn_id) fun s hs ↦ ⟨mem_univ _, hs⟩
        have h1 : IntervalIntegrable (fun s ↦ u (γ s) s) volume a b :=
          huc.intervalIntegrable_of_Icc hreg.hab
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (a := a) (b := t₀) (c := t₀ + τ) (f := fun s ↦ u (γ s) s)
          (h1.mono_set (by
            rw [uIcc_of_le hreg.hab, uIcc_of_le ht₀.1]; exact Icc_subset_Icc_right ht₀.2))
          (h1.mono_set (by
            rw [uIcc_of_le hreg.hab, uIcc_of_le (by linarith [hτ.1])]
            exact Icc_subset_Icc ht₀.1 hτ_ab.2))
        rw [← hadd]
        abel
      have hc : ∫ _s in t₀..(t₀ + τ), u (γ t₀) t₀ = τ • u (γ t₀) t₀ := by
        simp [intervalIntegral.integral_const]
      have huc : ContinuousOn (fun s ↦ u (γ s) s) (Icc t₀ (t₀ + τ)) :=
        hreg.u_continuousOn.comp
          ((hγ_cont.mono (Icc_subset_Icc ht₀.1 hτ_ab.2)).prodMk continuousOn_id)
          fun s hs ↦ ⟨mem_univ _, ⟨ht₀.1.trans hs.1, hs.2.trans hτ_ab.2⟩⟩
      rw [hsub, ← hc, ← intervalIntegral.integral_sub
        (huc.intervalIntegrable_of_Icc (by linarith [hτ.1]))
        intervalIntegrable_const]
    rw [hcomp]
    calc ‖∫ s in t₀..(t₀ + τ), (u (γ s) s - u (γ t₀) t₀)‖
        ≤ (C_γ * τ) * |t₀ + τ - t₀| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
          rw [uIoc_of_le (by linarith [hτ.1])] at hs
          have hs_ab : s ∈ Icc a b := ⟨by linarith [ht₀.1, hs.1], by linarith [hτ_ab.2, hs.2]⟩
          have hsr : s - t₀ ∈ Icc 0 dt := ⟨by linarith [hs.1], by linarith [hs.2, hτ.2]⟩
          have h1 := hreg.u_lip s hs_ab (γ s) (γ t₀)
          have h2 := hreg.u_time_lip (γ t₀) s hs_ab t₀ ht₀
          have hγs : ‖γ s - γ t₀‖ ≤ hreg.Mu * (s - t₀) := by
            simpa [add_sub_cancel] using hγ_inc (s - t₀) hsr
          calc ‖u (γ s) s - u (γ t₀) t₀‖
              ≤ ‖u (γ s) s - u (γ t₀) s‖ + ‖u (γ t₀) s - u (γ t₀) t₀‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ hreg.Ku * (hreg.Mu * (s - t₀)) + hreg.Lut * (s - t₀) := by
                rw [abs_of_pos (sub_pos.mpr hs.1)] at h2
                exact add_le_add (h1.trans (mul_le_mul_of_nonneg_left hγs hreg.Ku_nonneg)) h2
            _ ≤ C_γ * τ := by
                have hnn : 0 ≤ C_γ := by
                  rw [hCγ]
                  exact add_nonneg (mul_nonneg hreg.Ku_nonneg hreg.Mu_nonneg) hreg.Lut_nonneg
                calc hreg.Ku * (hreg.Mu * (s - t₀)) + hreg.Lut * (s - t₀)
                    = C_γ * (s - t₀) := by rw [hCγ]; ring
                  _ ≤ C_γ * τ := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hnn
      _ = C_γ * τ ^ 2 := by rw [add_sub_cancel_left, abs_of_nonneg hτ.1]; ring
  have hv₀_norm : ‖v₀‖ ≤ hreg.Mu + 1 := by
    refine (prod_norm_le_add _ _).trans ?_
    simpa [norm_one] using add_le_add_right (hreg.u_bound (γ t₀) t₀ ht₀) 1
  have hA₀_norm : ‖A₀‖ ≤ hreg.MA := hreg.A_bound _ t₀ ht₀
  have hM₀_norm : ‖M₀‖ ≤ M_Q := hM_bound t₀ ⟨le_rfl, by linarith⟩
  have hA'₀_norm : ‖A'₀‖ ≤ C_A1 :=
    (hreg.DA_bound p₀ v₀).trans ((mul_le_mul_of_nonneg_left hv₀_norm hreg.LA1_nonneg).trans_eq
      hCA1.symm)
  have hM'₀_norm : ‖M'₀‖ ≤ M_L := hL_bound t₀ ⟨le_rfl, by linarith⟩
  have hA_lip_p : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ,
      ‖A_fn q.1 q.2 - A₀‖ ≤ hreg.LA1 * ‖q - p₀‖ := fun q ↦
    norm_sub_le_of_hasFDerivAt_bound (f := fun r : EuclideanSpace ℝ (Fin d) × ℝ ↦ A_fn r.1 r.2)
      hreg.A_hasFDerivAt hreg.DA_bound hreg.DA_lip p₀ q
  have hD_lip_p : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ,
      ‖D_fn q.1 q.2 - D₀‖ ≤ hreg.LD1 * ‖q - p₀‖ := fun q ↦
    norm_sub_le_of_hasFDerivAt_bound (f := fun r : EuclideanSpace ℝ (Fin d) × ℝ ↦ D_fn r.1 r.2)
      hreg.D_hasFDerivAt hreg.DD_bound hreg.DD_lip p₀ q
  have hA_quad_p : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ,
      ‖A_fn q.1 q.2 - A₀ - hreg.DA p₀ (q - p₀)‖ ≤ (hreg.LA2 / 2) * ‖q - p₀‖ ^ 2 := fun q ↦
    norm_sub_fderiv_le_of_lip (f := fun r : EuclideanSpace ℝ (Fin d) × ℝ ↦ A_fn r.1 r.2)
      hreg.A_hasFDerivAt hreg.DA_lip p₀ q
  have hD_quad_p : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ,
      ‖D_fn q.1 q.2 - D₀ - hreg.DD p₀ (q - p₀)‖ ≤ (hreg.LD2 / 2) * ‖q - p₀‖ ^ 2 := fun q ↦
    norm_sub_fderiv_le_of_lip (f := fun r : EuclideanSpace ℝ (Fin d) × ℝ ↦ D_fn r.1 r.2)
      hreg.D_hasFDerivAt hreg.DD_lip p₀ q
  have hM_inc : ∀ s ∈ Icc 0 dt, ‖M (t₀ + s) - M₀‖ ≤ M_L * s := by
    intro s hs
    have hsub_ab : Icc t₀ (t₀ + s) ⊆ Icc a b := Icc_subset_Icc ht₀.1 (by linarith [ht₁.2, hs.2])
    have hcont : ContinuousOn
        (fun τ ↦ lyapunovSourceRHS (A_fn (γ τ) τ) (D_fn (γ τ) τ) (M τ)) (Icc t₀ (t₀ + s)) :=
      continuousOn_lyapunovSourceRHS_curve hreg hsub_ab (hγ_cont.mono hsub_ab)
        (hM_cont.mono hsub_ab)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := t₀) (b := t₀ + s)
      (by linarith [hs.1])
      (hM_cont.mono (Icc_subset_Icc ht₀.1 (by linarith [ht₁.2, hs.2])))
      (fun τ hτ ↦ hM_ode τ ⟨ht₀.1.trans_lt hτ.1, hτ.2.trans_le (by linarith [ht₁.2, hs.2])⟩)
      (hcont.intervalIntegrable_of_Icc (by linarith [hs.1]))
    rw [← hftc]
    calc ‖∫ τ in t₀..(t₀ + s), lyapunovSourceRHS (A_fn (γ τ) τ) (D_fn (γ τ) τ) (M τ)‖
        ≤ M_L * |t₀ + s - t₀| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
          rw [uIoc_of_le (by linarith [hs.1])] at hτ
          exact hL_bound τ ⟨hτ.1.le, hτ.2.trans (by linarith [hs.2])⟩
      _ = M_L * s := by rw [add_sub_cancel_left, abs_of_nonneg hs.1]
  have hqs_norm : ∀ s ∈ Icc 0 dt, ‖(γ (t₀ + s), t₀ + s) - p₀‖ ≤ (hreg.Mu + 1) * s := by
    intro s hs
    have h1 : (γ (t₀ + s), t₀ + s) - p₀ = (γ (t₀ + s) - γ t₀, s) := by ext <;> simp [p₀]
    rw [h1]
    calc ‖(γ (t₀ + s) - γ t₀, s)‖
        ≤ ‖γ (t₀ + s) - γ t₀‖ + ‖s‖ := prod_norm_le_add _ _
      _ ≤ hreg.Mu * s + s := by
          rw [Real.norm_of_nonneg hs.1]
          exact add_le_add (hγ_inc s hs) le_rfl
      _ = (hreg.Mu + 1) * s := by ring
  have hA_inc : ∀ s ∈ Icc 0 dt, ‖A_fn (γ (t₀ + s)) (t₀ + s) - A₀‖ ≤ C_A1 * s := fun s hs ↦
    (hA_lip_p (γ (t₀ + s), t₀ + s)).trans
      (mul_le_mul_of_nonneg_left (hqs_norm s hs) hreg.LA1_nonneg |>.trans_eq
        (by rw [hCA1]; ring))
  have hD_inc : ∀ s ∈ Icc 0 dt, ‖D_fn (γ (t₀ + s)) (t₀ + s) - D₀‖ ≤ C_D1 * s := fun s hs ↦
    (hD_lip_p (γ (t₀ + s), t₀ + s)).trans
      (mul_le_mul_of_nonneg_left (hqs_norm s hs) hreg.LD1_nonneg |>.trans_eq
        (by rw [hCD1]; ring))
  have hA_tay : ∀ s ∈ Icc 0 dt,
      ‖A_fn (γ (t₀ + s)) (t₀ + s) - A₀ - s • A'₀‖ ≤ C_A2 * s ^ 2 := by
    intro s hs
    have hsplit : A_fn (γ (t₀ + s)) (t₀ + s) - A₀ - s • A'₀ =
        (A_fn (γ (t₀ + s)) (t₀ + s) - A₀ - hreg.DA p₀ ((γ (t₀ + s), t₀ + s) - p₀)) +
        hreg.DA p₀ ((γ (t₀ + s), t₀ + s) - p₀ - s • v₀) := by
      dsimp only [A'₀]
      have h1 : hreg.DA p₀ ((γ (t₀ + s), t₀ + s) - p₀ - s • v₀) =
          hreg.DA p₀ ((γ (t₀ + s), t₀ + s) - p₀) - s • hreg.DA p₀ v₀ := by
        rw [map_sub, map_smul]
      rw [h1]; abel
    have hrem : ‖((γ (t₀ + s), t₀ + s) - p₀) - s • v₀‖ ≤ C_γ * s ^ 2 := by
      have heq : (γ (t₀ + s), t₀ + s) - p₀ - s • v₀ =
          (γ (t₀ + s) - γ t₀ - s • u (γ t₀) t₀, (0 : ℝ)) := by
        ext <;> simp [p₀, v₀]
      rw [heq]
      refine (prod_norm_le_add (γ (t₀ + s) - γ t₀ - s • u (γ t₀) t₀) (0 : ℝ)).trans ?_
      rw [norm_zero, add_zero]; exact hγ_tay s hs
    rw [hsplit]
    have hq_sq : ‖(γ (t₀ + s), t₀ + s) - p₀‖ ^ 2 ≤ ((hreg.Mu + 1) * s) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg ((γ (t₀ + s), t₀ + s) - p₀)) (hqs_norm s hs) 2
    calc ‖(A_fn (γ (t₀ + s)) (t₀ + s) - A₀ - hreg.DA p₀ ((γ (t₀ + s), t₀ + s) - p₀)) +
            hreg.DA p₀ ((γ (t₀ + s), t₀ + s) - p₀ - s • v₀)‖
        ≤ ‖A_fn (γ (t₀ + s)) (t₀ + s) - A₀ - hreg.DA p₀ ((γ (t₀ + s), t₀ + s) - p₀)‖ +
            ‖hreg.DA p₀ ((γ (t₀ + s), t₀ + s) - p₀ - s • v₀)‖ := norm_add_le _ _
      _ ≤ (hreg.LA2 / 2) * ((hreg.Mu + 1) * s) ^ 2 + hreg.LA1 * (C_γ * s ^ 2) := by
          refine add_le_add ?_ ?_
          · exact (hA_quad_p (γ (t₀ + s), t₀ + s)).trans
              (mul_le_mul_of_nonneg_left hq_sq (div_nonneg hreg.LA2_nonneg zero_le_two))
          · exact (hreg.DA_bound p₀ ((γ (t₀ + s), t₀ + s) - p₀ - s • v₀)).trans
              (mul_le_mul_of_nonneg_left hrem hreg.LA1_nonneg)
      _ = C_A2 * s ^ 2 := by rw [hCA2]; ring
  have hD_tay : ∀ s ∈ Icc 0 dt,
      ‖D_fn (γ (t₀ + s)) (t₀ + s) - D₀ - s • D'₀‖ ≤ C_D2 * s ^ 2 := by
    intro s hs
    have hsplit : D_fn (γ (t₀ + s)) (t₀ + s) - D₀ - s • D'₀ =
        (D_fn (γ (t₀ + s)) (t₀ + s) - D₀ - hreg.DD p₀ ((γ (t₀ + s), t₀ + s) - p₀)) +
        hreg.DD p₀ ((γ (t₀ + s), t₀ + s) - p₀ - s • v₀) := by
      dsimp only [D'₀]
      have h1 : hreg.DD p₀ ((γ (t₀ + s), t₀ + s) - p₀ - s • v₀) =
          hreg.DD p₀ ((γ (t₀ + s), t₀ + s) - p₀) - s • hreg.DD p₀ v₀ := by
        rw [map_sub, map_smul]
      rw [h1]; abel
    have hrem : ‖((γ (t₀ + s), t₀ + s) - p₀) - s • v₀‖ ≤ C_γ * s ^ 2 := by
      have heq : (γ (t₀ + s), t₀ + s) - p₀ - s • v₀ =
          (γ (t₀ + s) - γ t₀ - s • u (γ t₀) t₀, (0 : ℝ)) := by
        ext <;> simp [p₀, v₀]
      rw [heq]
      refine (prod_norm_le_add (γ (t₀ + s) - γ t₀ - s • u (γ t₀) t₀) (0 : ℝ)).trans ?_
      rw [norm_zero, add_zero]; exact hγ_tay s hs
    rw [hsplit]
    have hq_sq : ‖(γ (t₀ + s), t₀ + s) - p₀‖ ^ 2 ≤ ((hreg.Mu + 1) * s) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg ((γ (t₀ + s), t₀ + s) - p₀)) (hqs_norm s hs) 2
    calc ‖(D_fn (γ (t₀ + s)) (t₀ + s) - D₀ - hreg.DD p₀ ((γ (t₀ + s), t₀ + s) - p₀)) +
            hreg.DD p₀ ((γ (t₀ + s), t₀ + s) - p₀ - s • v₀)‖
        ≤ ‖D_fn (γ (t₀ + s)) (t₀ + s) - D₀ - hreg.DD p₀ ((γ (t₀ + s), t₀ + s) - p₀)‖ +
            ‖hreg.DD p₀ ((γ (t₀ + s), t₀ + s) - p₀ - s • v₀)‖ := norm_add_le _ _
      _ ≤ (hreg.LD2 / 2) * ((hreg.Mu + 1) * s) ^ 2 + hreg.LD1 * (C_γ * s ^ 2) := by
          refine add_le_add ?_ ?_
          · exact (hD_quad_p (γ (t₀ + s), t₀ + s)).trans
              (mul_le_mul_of_nonneg_left hq_sq (div_nonneg hreg.LD2_nonneg zero_le_two))
          · exact (hreg.DD_bound p₀ ((γ (t₀ + s), t₀ + s) - p₀ - s • v₀)).trans
              (mul_le_mul_of_nonneg_left hrem hreg.LD1_nonneg)
      _ = C_D2 * s ^ 2 := by rw [hCD2]; ring
  let L_γ : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun τ ↦ lOp (A_fn (γ τ) τ) (M τ) + D_fn (γ τ) τ
  have hL_γ_inc : ∀ s ∈ Icc 0 dt, ‖L_γ (t₀ + s) - M'₀‖ ≤ C_M1 * s := by
    intro s hs
    have hτ : t₀ + s ∈ Icc t₀ (t₀ + dt) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsplit : L_γ (t₀ + s) - M'₀ =
        lOp (A_fn (γ (t₀ + s)) (t₀ + s) - A₀) (M (t₀ + s)) +
        lOp A₀ (M (t₀ + s) - M₀) + (D_fn (γ (t₀ + s)) (t₀ + s) - D₀) := by
      simp only [L_γ, M'₀, lOp_sub_left, lOp_sub_right]; abel
    rw [hsplit]
    calc ‖lOp (A_fn (γ (t₀ + s)) (t₀ + s) - A₀) (M (t₀ + s)) +
            lOp A₀ (M (t₀ + s) - M₀) + (D_fn (γ (t₀ + s)) (t₀ + s) - D₀)‖
        ≤ ‖lOp (A_fn (γ (t₀ + s)) (t₀ + s) - A₀) (M (t₀ + s))‖ +
            ‖lOp A₀ (M (t₀ + s) - M₀)‖ + ‖D_fn (γ (t₀ + s)) (t₀ + s) - D₀‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 2 * (C_A1 * s) * M_Q + 2 * hreg.MA * (M_L * s) + C_D1 * s := by
          refine add_le_add (add_le_add ?_ ?_) (hD_inc s hs)
          · have hC_nn : 0 ≤ C_A1 := by
              rw [hCA1]; exact mul_nonneg hreg.LA1_nonneg (by linarith [hreg.Mu_nonneg])
            exact (norm_lOp_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hA_inc s hs)
              zero_le_two) (hM_bound _ hτ) (norm_nonneg _)
              (mul_nonneg zero_le_two (mul_nonneg hC_nn hs.1)))
          · exact (norm_lOp_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hA₀_norm
              zero_le_two) (hM_inc s hs) (norm_nonneg _)
              (mul_nonneg zero_le_two hreg.MA_nonneg))
      _ = C_M1 * s := by rw [hCM1]; ring
  have hL_γ_cont : ContinuousOn L_γ (Icc t₀ (t₀ + dt)) := by
    have hsub_ab : Icc t₀ (t₀ + dt) ⊆ Icc a b := Icc_subset_Icc ht₀.1 ht₁.2
    simpa only [L_γ, lyapunovSourceRHS_eq_lOp_add] using
      continuousOn_lyapunovSourceRHS_curve hreg hsub_ab (hγ_cont.mono hsub_ab)
        (hM_cont.mono hsub_ab)
  have hM_tay : ∀ s ∈ Icc 0 dt, ‖M (t₀ + s) - M₀ - s • M'₀‖ ≤ (C_M1 / 2) * s ^ 2 := by
    intro s hs
    have hsub : M (t₀ + s) - M₀ - s • M'₀ =
        ∫ r in (0 : ℝ)..s, (L_γ (t₀ + r) - M'₀) := by
      have hi : M (t₀ + s) - M₀ = ∫ τ in t₀..(t₀ + s), L_γ τ := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := t₀) (b := t₀ + s)
          (by linarith [hs.1])
          (hM_cont.mono (Icc_subset_Icc ht₀.1 (by linarith [ht₁.2, hs.2])))
          (fun τ hτ ↦ hM_ode τ ⟨ht₀.1.trans_lt hτ.1, hτ.2.trans_le (by linarith [ht₁.2, hs.2])⟩)
          ((hL_γ_cont.mono (Icc_subset_Icc_right (by linarith [hs.2]))).intervalIntegrable_of_Icc
            (by linarith [hs.1]))
        exact hftc.symm
      have hc : ∫ _r in (0 : ℝ)..s, M'₀ = s • M'₀ := by simp [intervalIntegral.integral_const]
      have hshift : ∫ r in (0 : ℝ)..s, L_γ (t₀ + r) = ∫ τ in t₀..(t₀ + s), L_γ τ := by
        simpa only [zero_add, add_comm t₀] using
          intervalIntegral.integral_comp_add_right (f := L_γ) (a := (0 : ℝ)) (b := s) t₀
      have hcont_s : ContinuousOn (fun r ↦ L_γ (t₀ + r)) (Icc 0 s) :=
        hL_γ_cont.comp (continuousOn_const.add continuousOn_id)
          fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2, hs.2]⟩
      rw [hi, ← hshift, ← hc, ← intervalIntegral.integral_sub
        (hcont_s.intervalIntegrable_of_Icc hs.1) intervalIntegrable_const]
    rw [hsub]
    calc ‖∫ r in (0 : ℝ)..s, (L_γ (t₀ + r) - M'₀)‖
        ≤ ∫ r in (0 : ℝ)..s, C_M1 * r := by
          refine intervalIntegral.norm_integral_le_of_norm_le hs.1
            (Filter.Eventually.of_forall fun r hr ↦ hL_γ_inc r ⟨hr.1.le, hr.2.trans hs.2⟩)
            ((continuous_const.mul continuous_id).intervalIntegrable 0 s)
      _ = (C_M1 / 2) * s ^ 2 := by
          rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hL_γ_tay : ∀ s ∈ Icc 0 dt,
      ‖L_γ (t₀ + s) - M'₀ - s • M''₀‖ ≤ C_M2 * s ^ 2 := by
    intro s hs
    have hτ : t₀ + s ∈ Icc t₀ (t₀ + dt) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsplit : L_γ (t₀ + s) - M'₀ - s • M''₀ =
        lOp (A_fn (γ (t₀ + s)) (t₀ + s) - A₀ - s • A'₀) (M (t₀ + s)) +
        lOp (s • A'₀) (M (t₀ + s) - M₀) +
        lOp A₀ (M (t₀ + s) - M₀ - s • M'₀) +
        (D_fn (γ (t₀ + s)) (t₀ + s) - D₀ - s • D'₀) := by
      simp only [L_γ, M'₀, M''₀, lOp_sub_left, lOp_sub_right, lOp_smul_left, lOp_smul_right,
        lOp_add_right, smul_add]
      abel
    rw [hsplit]
    calc ‖lOp (A_fn (γ (t₀ + s)) (t₀ + s) - A₀ - s • A'₀) (M (t₀ + s)) +
            lOp (s • A'₀) (M (t₀ + s) - M₀) +
            lOp A₀ (M (t₀ + s) - M₀ - s • M'₀) +
            (D_fn (γ (t₀ + s)) (t₀ + s) - D₀ - s • D'₀)‖
        ≤ ‖lOp (A_fn (γ (t₀ + s)) (t₀ + s) - A₀ - s • A'₀) (M (t₀ + s))‖ +
            ‖lOp (s • A'₀) (M (t₀ + s) - M₀)‖ +
            ‖lOp A₀ (M (t₀ + s) - M₀ - s • M'₀)‖ +
            ‖D_fn (γ (t₀ + s)) (t₀ + s) - D₀ - s • D'₀‖ :=
          (norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ 2 * (C_A2 * s ^ 2) * M_Q + 2 * (s * C_A1) * (M_L * s) +
            2 * hreg.MA * ((C_M1 / 2) * s ^ 2) + C_D2 * s ^ 2 := by
          have hC_A1_nn : 0 ≤ C_A1 := by
            rw [hCA1]; exact mul_nonneg hreg.LA1_nonneg (by linarith [hreg.Mu_nonneg])
          have hC_γ_nn : 0 ≤ C_γ := by
            rw [hCγ]; exact add_nonneg (mul_nonneg hreg.Ku_nonneg hreg.Mu_nonneg) hreg.Lut_nonneg
          have hC_A2_nn : 0 ≤ C_A2 := by
            rw [hCA2]
            exact add_nonneg (mul_nonneg (div_nonneg hreg.LA2_nonneg zero_le_two) (sq_nonneg _))
              (mul_nonneg hreg.LA1_nonneg hC_γ_nn)
          refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) (hD_tay s hs)
          · exact (norm_lOp_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hA_tay s hs)
              zero_le_two) (hM_bound _ hτ) (norm_nonneg _)
              (mul_nonneg zero_le_two (mul_nonneg hC_A2_nn (sq_nonneg _))))
          · refine (norm_lOp_le _ _).trans (mul_le_mul ?_ (hM_inc s hs) (norm_nonneg _)
              (mul_nonneg zero_le_two (mul_nonneg hs.1 hC_A1_nn)))
            rw [norm_smul, Real.norm_of_nonneg hs.1]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA'₀_norm hs.1) zero_le_two
          · exact (norm_lOp_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hA₀_norm
              zero_le_two) (hM_tay s hs) (norm_nonneg _)
              (mul_nonneg zero_le_two hreg.MA_nonneg))
      _ = C_M2 * s ^ 2 := by rw [hCM2]; ring
  have hM_exact_tay :
      ‖M (t₀ + dt) - M₀ - dt • M'₀ - (dt ^ 2 / 2) • M''₀‖ ≤ (C_M2 / 3) * dt ^ 3 := by
    have hsub : M (t₀ + dt) - M₀ - dt • M'₀ - (dt ^ 2 / 2) • M''₀ =
        ∫ s in (0 : ℝ)..dt, (L_γ (t₀ + s) - M'₀ - s • M''₀) := by
      have hi : M (t₀ + dt) - M₀ = ∫ τ in t₀..(t₀ + dt), L_γ τ := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := t₀) (b := t₀ + dt)
          (by linarith [hdt]) (hM_cont.mono (Icc_subset_Icc ht₀.1 ht₁.2))
          (fun τ hτ ↦ hM_ode τ ⟨ht₀.1.trans_lt hτ.1, hτ.2.trans_le ht₁.2⟩)
          (hL_γ_cont.intervalIntegrable_of_Icc (by linarith [hdt]))
        exact hftc.symm
      have hc1 : ∫ _s in (0 : ℝ)..dt, M'₀ = dt • M'₀ := by simp [intervalIntegral.integral_const]
      have hc2 : ∫ s in (0 : ℝ)..dt, s • M''₀ = (dt ^ 2 / 2) • M''₀ := by
        rw [intervalIntegral.integral_smul_const, integral_id]; simp
      have hshift : ∫ s in (0 : ℝ)..dt, L_γ (t₀ + s) = ∫ τ in t₀..(t₀ + dt), L_γ τ := by
        simpa only [zero_add, add_comm t₀] using
          intervalIntegral.integral_comp_add_right (f := L_γ) (a := (0 : ℝ)) (b := dt) t₀
      have hcont_s : ContinuousOn (fun s ↦ L_γ (t₀ + s)) (Icc 0 dt) :=
        hL_γ_cont.comp (continuousOn_const.add continuousOn_id)
          fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hi1 := intervalIntegral.integral_sub
        (f := fun s ↦ L_γ (t₀ + s)) (g := fun _ ↦ M'₀) (μ := volume)
        (hcont_s.intervalIntegrable_of_Icc hdt)
        (continuousOn_const.intervalIntegrable_of_Icc hdt)
      have hi2 := intervalIntegral.integral_sub
        (f := fun s ↦ L_γ (t₀ + s) - M'₀) (g := fun s ↦ s • M''₀) (μ := volume)
        ((hcont_s.sub continuousOn_const).intervalIntegrable_of_Icc hdt)
        ((continuousOn_id.smul continuousOn_const).intervalIntegrable_of_Icc hdt)
      rw [hi2, hi1, hshift, ← hi, hc1, hc2]
    rw [hsub]
    calc ‖∫ s in (0 : ℝ)..dt, (L_γ (t₀ + s) - M'₀ - s • M''₀)‖
        ≤ ∫ s in (0 : ℝ)..dt, C_M2 * s ^ 2 := by
          refine intervalIntegral.norm_integral_le_of_norm_le hdt
            (Filter.Eventually.of_forall fun s hs ↦ hL_γ_tay s ⟨hs.1.le, hs.2⟩)
            ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 dt)
      _ = (C_M2 / 3) * dt ^ 3 := by
          rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  exact ⟨hγ_inc, hγ_tay, hM_exact_tay⟩

private lemma heun_two_step_expand_aux {d : ℕ} {h dt : ℝ} (hdt2h : dt = 2 * h)
    (A_L0 A_Lm A_Rm A_R1 D_L0 D_Lm D_Rm D_R1 M₀ A₀ D₀ A'₀ D'₀ Q₁ L₂ S_heun :
      Matrix (Fin d) (Fin d) ℝ)
    (hAL0 : A_L0 = A₀) (hDL0 : D_L0 = D₀)
    (hQ₁ : Q₁ = M₀ + (h / 2) • (lOp A_L0 M₀ + D_L0 + lOp A_Lm M₀ + D_Lm) +
      (h ^ 2 / 2) • lOp A_Lm (lOp A₀ M₀ + D₀))
    (_hL₂ : L₂ = lOp A_Rm Q₁ + D_Rm)
    (hS : S_heun = Q₁ + (h / 2) • ((lOp A_Rm Q₁ + D_Rm) + (lOp A_R1 (Q₁ + h • L₂) + D_R1))) :
    S_heun - (M₀ + dt • (lOp A₀ M₀ + D₀) +
        (dt ^ 2 / 2) • (lOp A'₀ M₀ + lOp A₀ (lOp A₀ M₀ + D₀) + D'₀)) =
      (h / 2) • lOp (A_L0 + A_Lm + A_Rm + A_R1 - (4 : ℝ) • A₀ - (4 * h) • A'₀) M₀ +
      (h / 2) • (D_L0 + D_Lm + D_Rm + D_R1 - (4 : ℝ) • D₀ - (4 * h) • D'₀) +
      (h ^ 2 / 2) • lOp ((A_Lm - A₀) + (A_Rm - A₀) + (2 : ℝ) • (A_R1 - A₀)) (lOp A₀ M₀ + D₀) +
      (h / 2) • lOp (A_Rm + A_R1) (Q₁ - M₀ - h • (lOp A₀ M₀ + D₀)) +
      (h ^ 2 / 2) • lOp A_R1 (L₂ - (lOp A₀ M₀ + D₀)) := by
  set M'₀ := lOp A₀ M₀ + D₀
  set R₁ := Q₁ - M₀ - h • M'₀
  set R₂ := L₂ - M'₀
  have hQ₁_eq : Q₁ = M₀ + h • M'₀ + R₁ := by dsimp only [R₁]; abel
  have hL₂_eq : L₂ = M'₀ + R₂ := by dsimp only [R₂]; abel
  have h1 : lOp A_Rm Q₁ = lOp A_Rm M₀ + h • lOp A_Rm M'₀ + lOp A_Rm R₁ := by
    conv_lhs => rw [hQ₁_eq]
    rw [lOp_add_right, lOp_add_right, lOp_smul_right]
  have h2 : lOp A_R1 (Q₁ + h • L₂) =
      lOp A_R1 M₀ + (2 * h) • lOp A_R1 M'₀ + lOp A_R1 R₁ + h • lOp A_R1 R₂ := by
    have harg : Q₁ + h • L₂ = M₀ + (2 * h) • M'₀ + R₁ + h • R₂ := by
      rw [hQ₁_eq, hL₂_eq, show (2 * h : ℝ) = h + h by ring]
      simp only [M'₀, smul_add, add_smul]
      abel
    rw [harg, lOp_add_right, lOp_add_right, lOp_add_right, lOp_smul_right, lOp_smul_right]
  have hS_decomp : S_heun = M₀ +
      (h / 2) • (lOp A_L0 M₀ + lOp A_Lm M₀ + lOp A_Rm M₀ + lOp A_R1 M₀) +
      (h / 2) • (D_L0 + D_Lm + D_Rm + D_R1) +
      (h ^ 2 / 2) • (lOp A_Lm M'₀ + lOp A_Rm M'₀ + (2 : ℝ) • lOp A_R1 M'₀) +
      (h / 2) • (lOp A_Rm R₁ + lOp A_R1 R₁) +
      (h ^ 2 / 2) • lOp A_R1 R₂ := by
    rw [hS, h1, h2]
    nth_rw 1 [hQ₁]
    simp only [smul_add]
    have hsm1 : (h / 2) • (h • lOp A_Rm M'₀) = (h ^ 2 / 2) • lOp A_Rm M'₀ := by
      rw [smul_smul]; ring_nf
    have hsm2 : (h / 2) • ((2 * h) • lOp A_R1 M'₀) = (h ^ 2 / 2) • ((2 : ℝ) • lOp A_R1 M'₀) := by
      rw [smul_smul, smul_smul]; ring_nf
    have hsm3 : (h / 2) • (h • lOp A_R1 R₂) = (h ^ 2 / 2) • lOp A_R1 R₂ := by
      rw [smul_smul]; ring_nf
    rw [hsm1, hsm2, hsm3]
    abel
  have hT_decomp : M₀ + dt • M'₀ + (dt ^ 2 / 2) • (lOp A'₀ M₀ + lOp A₀ M'₀ + D'₀) = M₀ +
      (h / 2) • ((4 : ℝ) • lOp A₀ M₀ + (4 * h) • lOp A'₀ M₀) +
      (h / 2) • ((4 : ℝ) • D₀ + (4 * h) • D'₀) +
      (h ^ 2 / 2) • ((4 : ℝ) • lOp A₀ M'₀) := by
    rw [hdt2h]
    have hc1 : 2 * h = (h / 2) * 4 := by ring
    have hc2 : (2 * h) ^ 2 / 2 = (h / 2) * (4 * h) := by ring
    have hc3 : (2 * h) ^ 2 / 2 = (h ^ 2 / 2) * 4 := by ring
    simp only [M'₀, smul_add, smul_smul]
    rw [← hc1, ← hc2, ← hc3]
    abel
  have hG1 :
      (h / 2) • (lOp A_L0 M₀ + lOp A_Lm M₀ + lOp A_Rm M₀ + lOp A_R1 M₀) -
        (h / 2) • ((4 : ℝ) • lOp A₀ M₀ + (4 * h) • lOp A'₀ M₀) =
      (h / 2) • lOp (A_L0 + A_Lm + A_Rm + A_R1 - (4 : ℝ) • A₀ - (4 * h) • A'₀) M₀ := by
    rw [← smul_sub]
    congr 1
    simp only [lOp_sub_left, lOp_add_left, lOp_smul_left]
    abel
  have hG2 :
      (h / 2) • (D_L0 + D_Lm + D_Rm + D_R1) - (h / 2) • ((4 : ℝ) • D₀ + (4 * h) • D'₀) =
      (h / 2) • (D_L0 + D_Lm + D_Rm + D_R1 - (4 : ℝ) • D₀ - (4 * h) • D'₀) := by
    rw [← smul_sub]; congr 1; abel
  have hG3 :
      (h ^ 2 / 2) • (lOp A_Lm M'₀ + lOp A_Rm M'₀ + (2 : ℝ) • lOp A_R1 M'₀) -
        (h ^ 2 / 2) • ((4 : ℝ) • lOp A₀ M'₀) =
      (h ^ 2 / 2) • lOp ((A_Lm - A₀) + (A_Rm - A₀) + (2 : ℝ) • (A_R1 - A₀)) M'₀ := by
    rw [← smul_sub]
    congr 1
    simp only [lOp_add_left, lOp_sub_left, lOp_smul_left, smul_sub]
    rw [show (4 : ℝ) • lOp A₀ M'₀ = lOp A₀ M'₀ + lOp A₀ M'₀ + (2 : ℝ) • lOp A₀ M'₀ by module]
    abel
  have hG4 : (h / 2) • (lOp A_Rm R₁ + lOp A_R1 R₁) = (h / 2) • lOp (A_Rm + A_R1) R₁ := by
    rw [lOp_add_left]
  rw [hS_decomp, hT_decomp]
  have _ := hAL0; have _ := hDL0
  calc (M₀ + (h / 2) • (lOp A_L0 M₀ + lOp A_Lm M₀ + lOp A_Rm M₀ + lOp A_R1 M₀) +
          (h / 2) • (D_L0 + D_Lm + D_Rm + D_R1) +
          (h ^ 2 / 2) • (lOp A_Lm M'₀ + lOp A_Rm M'₀ + (2 : ℝ) • lOp A_R1 M'₀) +
          (h / 2) • (lOp A_Rm R₁ + lOp A_R1 R₁) + (h ^ 2 / 2) • lOp A_R1 R₂) -
        (M₀ + (h / 2) • ((4 : ℝ) • lOp A₀ M₀ + (4 * h) • lOp A'₀ M₀) +
          (h / 2) • ((4 : ℝ) • D₀ + (4 * h) • D'₀) + (h ^ 2 / 2) • ((4 : ℝ) • lOp A₀ M'₀))
      = ((h / 2) • (lOp A_L0 M₀ + lOp A_Lm M₀ + lOp A_Rm M₀ + lOp A_R1 M₀) -
            (h / 2) • ((4 : ℝ) • lOp A₀ M₀ + (4 * h) • lOp A'₀ M₀)) +
          ((h / 2) • (D_L0 + D_Lm + D_Rm + D_R1) -
            (h / 2) • ((4 : ℝ) • D₀ + (4 * h) • D'₀)) +
          ((h ^ 2 / 2) • (lOp A_Lm M'₀ + lOp A_Rm M'₀ + (2 : ℝ) • lOp A_R1 M'₀) -
            (h ^ 2 / 2) • ((4 : ℝ) • lOp A₀ M'₀)) +
          (h / 2) • (lOp A_Rm R₁ + lOp A_R1 R₁) + (h ^ 2 / 2) • lOp A_R1 R₂ := by abel
    _ = _ := by rw [hG1, hG2, hG3, hG4]

private lemma heun_two_step_err_aux {d : ℕ}
    {h dt a b M_u M_A M_Q M_L L_A1 L_D1 C_A1 C_A4 C_D4 C_Q1 C_L2 C_disc : ℝ}
    (hdt2h : dt = 2 * h) (hh_nn : 0 ≤ h) (hh_le : h ≤ (b - a) / 2)
    (hMu_nn : 0 ≤ M_u) (hMA_nn : 0 ≤ M_A) (hMQ_nn : 0 ≤ M_Q) (hML_nn : 0 ≤ M_L)
    (hLA1_nn : 0 ≤ L_A1) (hLD1_nn : 0 ≤ L_D1) (_hCA4_nn : 0 ≤ C_A4) (_hCD4_nn : 0 ≤ C_D4)
    (hCA1 : C_A1 = L_A1 * (M_u + 1))
    (hCQ1 : C_Q1 = C_A1 * M_Q + L_D1 * (M_u + 1) / 2 + M_A * M_L)
    (hCL2 : C_L2 = 2 * L_A1 * (2 * M_u + 1) * M_Q + L_D1 * (2 * M_u + 1) +
      2 * M_A * M_L + 2 * M_A * (C_Q1 * ((b - a) / 2)))
    (hCdisc : C_disc = (C_A4 * M_Q + C_D4 / 2 +
      (L_A1 + 3 * L_A1 * (2 * M_u + 1) + 4 * L_A1 * (M_u + 1)) * M_L +
      2 * M_A * C_Q1 + M_A * C_L2) / 8)
    (A_L0 A_Lm A_Rm A_R1 D_L0 D_Lm D_Rm D_R1 M₀ A₀ D₀ A'₀ D'₀ Q₁ L₂ S_heun :
      Matrix (Fin d) (Fin d) ℝ)
    (hAL0 : A_L0 = A₀) (hDL0 : D_L0 = D₀)
    (hQ₁ : Q₁ = M₀ + (h / 2) • (lOp A_L0 M₀ + D_L0 + lOp A_Lm M₀ + D_Lm) +
      (h ^ 2 / 2) • lOp A_Lm (lOp A₀ M₀ + D₀))
    (hL₂ : L₂ = lOp A_Rm Q₁ + D_Rm)
    (hS : S_heun = Q₁ + (h / 2) • ((lOp A_Rm Q₁ + D_Rm) + (lOp A_R1 (Q₁ + h • L₂) + D_R1)))
    (hM₀_norm : ‖M₀‖ ≤ M_Q) (hM'₀_norm : ‖lOp A₀ M₀ + D₀‖ ≤ M_L)
    (hALm_norm : ‖A_Lm‖ ≤ M_A) (hARm_norm : ‖A_Rm‖ ≤ M_A) (hAR1_norm : ‖A_R1‖ ≤ M_A)
    (hALm_sub : ‖A_Lm - A₀‖ ≤ L_A1 * h)
    (hARm_sub : ‖A_Rm - A₀‖ ≤ L_A1 * ((2 * M_u + 1) * h))
    (hAR1_sub : ‖A_R1 - A₀‖ ≤ C_A1 * dt)
    (hDLm_sub : ‖D_Lm - D₀‖ ≤ L_D1 * h)
    (hDRm_sub : ‖D_Rm - D₀‖ ≤ L_D1 * ((2 * M_u + 1) * h))
    (hA4_err : ‖A_L0 + A_Lm + A_Rm + A_R1 - (4 : ℝ) • A₀ - (4 * h) • A'₀‖ ≤ C_A4 * h ^ 2)
    (hD4_err : ‖D_L0 + D_Lm + D_Rm + D_R1 - (4 : ℝ) • D₀ - (4 * h) • D'₀‖ ≤ C_D4 * h ^ 2) :
    ‖S_heun - (M₀ + dt • (lOp A₀ M₀ + D₀) +
        (dt ^ 2 / 2) • (lOp A'₀ M₀ + lOp A₀ (lOp A₀ M₀ + D₀) + D'₀))‖ ≤ C_disc * dt ^ 3 := by
  set M'₀ := lOp A₀ M₀ + D₀
  have hQ₁_rem : ‖Q₁ - M₀ - h • M'₀‖ ≤ C_Q1 * h ^ 2 := by
    have hsplit : Q₁ - M₀ - h • M'₀ =
        (h / 2) • (lOp (A_Lm - A₀) M₀ + (D_Lm - D₀)) + (h ^ 2 / 2) • lOp A_Lm M'₀ := by
      rw [hQ₁, lOp_sub_left, hAL0, hDL0]
      simp only [M'₀, smul_add, smul_sub]
      module
    rw [hsplit]
    calc ‖(h / 2) • (lOp (A_Lm - A₀) M₀ + (D_Lm - D₀)) + (h ^ 2 / 2) • lOp A_Lm M'₀‖
        ≤ ‖(h / 2) • (lOp (A_Lm - A₀) M₀ + (D_Lm - D₀))‖ +
            ‖(h ^ 2 / 2) • lOp A_Lm M'₀‖ := norm_add_le _ _
      _ ≤ (h / 2) * (2 * (L_A1 * h) * M_Q + L_D1 * h) +
            (h ^ 2 / 2) * (2 * M_A * M_L) := by
          refine add_le_add ?_ ?_
          · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hh_nn zero_le_two)]
            refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ hDLm_sub))
              (div_nonneg hh_nn zero_le_two)
            exact (norm_lOp_le _ _).trans (mul_le_mul
              (mul_le_mul_of_nonneg_left hALm_sub zero_le_two) hM₀_norm (norm_nonneg _)
              (by positivity))
          · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left ((norm_lOp_le _ _).trans (mul_le_mul
              (mul_le_mul_of_nonneg_left hALm_norm zero_le_two) hM'₀_norm (norm_nonneg _)
              (by positivity))) (by positivity)
      _ ≤ C_Q1 * h ^ 2 := by
          rw [hCQ1, hCA1]
          have h1 : 0 ≤ h ^ 2 * L_A1 * M_Q * M_u := by positivity
          have h2 : 0 ≤ h ^ 2 * L_D1 * M_u / 2 := by positivity
          linarith
  have hQ₁_inc : ‖Q₁ - M₀‖ ≤ (M_L + C_Q1 * ((b - a) / 2)) * h := by
    have heq : Q₁ - M₀ = h • M'₀ + (Q₁ - M₀ - h • M'₀) := by abel
    rw [heq]
    calc ‖h • M'₀ + (Q₁ - M₀ - h • M'₀)‖
        ≤ ‖h • M'₀‖ + ‖Q₁ - M₀ - h • M'₀‖ := norm_add_le _ _
      _ ≤ h * M_L + C_Q1 * h ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg hh_nn]
          exact add_le_add (mul_le_mul_of_nonneg_left hM'₀_norm hh_nn) hQ₁_rem
      _ ≤ h * M_L + C_Q1 * (((b - a) / 2) * h) := by
          have hC_nn : 0 ≤ C_Q1 := by rw [hCQ1, hCA1]; positivity
          have hsq : h ^ 2 ≤ ((b - a) / 2) * h := by
            rw [sq]; exact mul_le_mul_of_nonneg_right hh_le hh_nn
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq hC_nn)
      _ = (M_L + C_Q1 * ((b - a) / 2)) * h := by ring
  have hL₂_rem : ‖L₂ - M'₀‖ ≤ C_L2 * h := by
    have hsplit : L₂ - M'₀ = lOp (A_Rm - A₀) M₀ + lOp A_Rm (Q₁ - M₀) + (D_Rm - D₀) := by
      simp only [hL₂, M'₀, lOp_sub_left, lOp_sub_right]; abel
    rw [hsplit]
    calc ‖lOp (A_Rm - A₀) M₀ + lOp A_Rm (Q₁ - M₀) + (D_Rm - D₀)‖
        ≤ ‖lOp (A_Rm - A₀) M₀‖ + ‖lOp A_Rm (Q₁ - M₀)‖ + ‖D_Rm - D₀‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 2 * (L_A1 * ((2 * M_u + 1) * h)) * M_Q +
            2 * M_A * ((M_L + C_Q1 * ((b - a) / 2)) * h) +
            L_D1 * ((2 * M_u + 1) * h) := by
          refine add_le_add (add_le_add ?_ ?_) hDRm_sub
          · exact (norm_lOp_le _ _).trans (mul_le_mul
              (mul_le_mul_of_nonneg_left hARm_sub zero_le_two) hM₀_norm (norm_nonneg _)
              (by positivity))
          · exact (norm_lOp_le _ _).trans (mul_le_mul
              (mul_le_mul_of_nonneg_left hARm_norm zero_le_two) hQ₁_inc (norm_nonneg _)
              (by positivity))
      _ = C_L2 * h := by rw [hCL2]; ring
  have hS_heun_expand := heun_two_step_expand_aux hdt2h
    A_L0 A_Lm A_Rm A_R1 D_L0 D_Lm D_Rm D_R1 M₀ A₀ D₀ A'₀ D'₀ Q₁ L₂ S_heun
    hAL0 hDL0 hQ₁ hL₂ hS
  rw [hS_heun_expand]
  have hA_diff_sum :
      ‖(A_Lm - A₀) + (A_Rm - A₀) + (2 : ℝ) • (A_R1 - A₀)‖ ≤
        (L_A1 + 3 * L_A1 * (2 * M_u + 1) + 4 * L_A1 * (M_u + 1)) * h := by
    calc ‖(A_Lm - A₀) + (A_Rm - A₀) + (2 : ℝ) • (A_R1 - A₀)‖
        ≤ ‖A_Lm - A₀‖ + ‖A_Rm - A₀‖ + 2 * ‖A_R1 - A₀‖ := by
          refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
          rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      _ ≤ L_A1 * h + L_A1 * ((2 * M_u + 1) * h) + 2 * (C_A1 * dt) :=
          add_le_add (add_le_add hALm_sub hARm_sub)
            (mul_le_mul_of_nonneg_left hAR1_sub zero_le_two)
      _ ≤ L_A1 * h + 3 * (L_A1 * ((2 * M_u + 1) * h)) + 2 * (C_A1 * (2 * h)) := by
          rw [hdt2h]
          have hnn : 0 ≤ L_A1 * ((2 * M_u + 1) * h) := by positivity
          linarith
      _ = (L_A1 + 3 * L_A1 * (2 * M_u + 1) + 4 * L_A1 * (M_u + 1)) * h := by
          rw [hCA1]; ring
  calc ‖(h / 2) • lOp (A_L0 + A_Lm + A_Rm + A_R1 - (4 : ℝ) • A₀ - (4 * h) • A'₀) M₀ +
          (h / 2) • (D_L0 + D_Lm + D_Rm + D_R1 - (4 : ℝ) • D₀ - (4 * h) • D'₀) +
          (h ^ 2 / 2) • lOp ((A_Lm - A₀) + (A_Rm - A₀) + (2 : ℝ) • (A_R1 - A₀)) M'₀ +
          (h / 2) • lOp (A_Rm + A_R1) (Q₁ - M₀ - h • M'₀) +
          (h ^ 2 / 2) • lOp A_R1 (L₂ - M'₀)‖
      ≤ ‖(h / 2) • lOp (A_L0 + A_Lm + A_Rm + A_R1 - (4 : ℝ) • A₀ - (4 * h) • A'₀) M₀‖ +
          ‖(h / 2) • (D_L0 + D_Lm + D_Rm + D_R1 - (4 : ℝ) • D₀ - (4 * h) • D'₀)‖ +
          ‖(h ^ 2 / 2) • lOp ((A_Lm - A₀) + (A_Rm - A₀) + (2 : ℝ) • (A_R1 - A₀)) M'₀‖ +
          ‖(h / 2) • lOp (A_Rm + A_R1) (Q₁ - M₀ - h • M'₀)‖ +
          ‖(h ^ 2 / 2) • lOp A_R1 (L₂ - M'₀)‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
    _ ≤ (h / 2) * (2 * (C_A4 * h ^ 2) * M_Q) + (h / 2) * (C_D4 * h ^ 2) +
          (h ^ 2 / 2) * (2 * ((L_A1 + 3 * L_A1 * (2 * M_u + 1) +
            4 * L_A1 * (M_u + 1)) * h) * M_L) +
          (h / 2) * (2 * (2 * M_A) * (C_Q1 * h ^ 2)) +
          (h ^ 2 / 2) * (2 * M_A * (C_L2 * h)) := by
        refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
        · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hh_nn zero_le_two)]
          exact mul_le_mul_of_nonneg_left ((norm_lOp_le _ _).trans (mul_le_mul
            (mul_le_mul_of_nonneg_left hA4_err zero_le_two) hM₀_norm (norm_nonneg _)
            (by positivity))) (div_nonneg hh_nn zero_le_two)
        · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hh_nn zero_le_two)]
          exact mul_le_mul_of_nonneg_left hD4_err (div_nonneg hh_nn zero_le_two)
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ((norm_lOp_le _ _).trans (mul_le_mul
            (mul_le_mul_of_nonneg_left hA_diff_sum zero_le_two) hM'₀_norm (norm_nonneg _)
            (by positivity))) (by positivity)
        · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hh_nn zero_le_two)]
          refine mul_le_mul_of_nonneg_left ((norm_lOp_le _ _).trans (mul_le_mul ?_ hQ₁_rem
            (norm_nonneg _) (by positivity))) (div_nonneg hh_nn zero_le_two)
          exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
            (by linarith [hARm_norm, hAR1_norm])) zero_le_two
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left ((norm_lOp_le _ _).trans (mul_le_mul
            (mul_le_mul_of_nonneg_left hAR1_norm zero_le_two) hL₂_rem (norm_nonneg _)
            (by positivity))) (by positivity)
    _ = C_disc * dt ^ 3 := by
        rw [hCdisc, hdt2h]; ring

private lemma deriv_sum4_err_aux {d : ℕ} {h M_u L_1 L_2 C_γ C_4 : ℝ}
    (hL1_nn : 0 ≤ L_1) (hL2_nn : 0 ≤ L_2)
    (hC4 : C_4 = (L_2 / 2) * (1 + 2 * (2 * M_u + 1) ^ 2 + (2 * M_u + 2) ^ 2) +
      2 * L_1 * C_γ * 4)
    (p₀ v₀ δ_Lm δ_Rm δ_R1 : EuclideanSpace ℝ (Fin d) × ℝ)
    (X₀ X_Lm X_Rm X_R1 : Matrix (Fin d) (Fin d) ℝ)
    (DX : (EuclideanSpace ℝ (Fin d) × ℝ) → (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ]
      Matrix (Fin d) (Fin d) ℝ)
    (hDX_bound : ∀ v, ‖DX p₀ v‖ ≤ L_1 * ‖v‖)
    (hLm_quad : ‖X_Lm - X₀ - DX p₀ δ_Lm‖ ≤ (L_2 / 2) * ‖δ_Lm‖ ^ 2)
    (hRm_quad : ‖X_Rm - X₀ - DX p₀ δ_Rm‖ ≤ (L_2 / 2) * ‖δ_Rm‖ ^ 2)
    (hR1_quad : ‖X_R1 - X₀ - DX p₀ δ_R1‖ ≤ (L_2 / 2) * ‖δ_R1‖ ^ 2)
    (hp_Lm : ‖δ_Lm‖ ≤ h) (hp_Rm : ‖δ_Rm‖ ≤ (2 * M_u + 1) * h)
    (hp_R1 : ‖δ_R1‖ ≤ (2 * M_u + 2) * h)
    (hδ_sum : ‖δ_Lm + δ_Rm + δ_R1 - (4 * h) • v₀‖ ≤ 2 * C_γ * (4 * h ^ 2)) :
    ‖X₀ + X_Lm + X_Rm + X_R1 - (4 : ℝ) • X₀ - (4 * h) • DX p₀ v₀‖ ≤ C_4 * h ^ 2 := by
  have hsplit : X₀ + X_Lm + X_Rm + X_R1 - (4 : ℝ) • X₀ - (4 * h) • DX p₀ v₀ =
      (X_Lm - X₀ - DX p₀ δ_Lm) + (X_Rm - X₀ - DX p₀ δ_Rm) +
      (X_R1 - X₀ - DX p₀ δ_R1) + DX p₀ (δ_Lm + δ_Rm + δ_R1 - (4 * h) • v₀) := by
    rw [map_sub, map_add, map_add, map_smul]
    rw [show (4 : ℝ) • X₀ = X₀ + X₀ + X₀ + X₀ by module]
    abel
  rw [hsplit]
  calc ‖(X_Lm - X₀ - DX p₀ δ_Lm) + (X_Rm - X₀ - DX p₀ δ_Rm) +
          (X_R1 - X₀ - DX p₀ δ_R1) + DX p₀ (δ_Lm + δ_Rm + δ_R1 - (4 * h) • v₀)‖
      ≤ ‖X_Lm - X₀ - DX p₀ δ_Lm‖ + ‖X_Rm - X₀ - DX p₀ δ_Rm‖ +
          ‖X_R1 - X₀ - DX p₀ δ_R1‖ + ‖DX p₀ (δ_Lm + δ_Rm + δ_R1 - (4 * h) • v₀)‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ (L_2 / 2) * h ^ 2 + (L_2 / 2) * ((2 * M_u + 1) * h) ^ 2 +
          (L_2 / 2) * ((2 * M_u + 2) * h) ^ 2 + L_1 * (2 * C_γ * (4 * h ^ 2)) := by
        refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
        · exact hLm_quad.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hp_Lm 2) (by positivity))
        · exact hRm_quad.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hp_Rm 2) (by positivity))
        · exact hR1_quad.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hp_R1 2) (by positivity))
        · exact (hDX_bound _).trans (mul_le_mul_of_nonneg_left hδ_sum hL1_nn)
    _ ≤ (L_2 / 2) * h ^ 2 + 2 * ((L_2 / 2) * ((2 * M_u + 1) * h) ^ 2) +
          (L_2 / 2) * ((2 * M_u + 2) * h) ^ 2 + L_1 * (2 * C_γ * (4 * h ^ 2)) := by
        have h1 : 0 ≤ (L_2 / 2) * ((2 * M_u + 1) * h) ^ 2 := by positivity
        linarith
    _ = C_4 * h ^ 2 := by rw [hC4]; ring

/-- Explicit non-negative local truncation error constant for `continuousStrangStep`. -/
noncomputable def strangLocalErrConst
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b : ℝ} (hreg : TransportSourceRegularity d m u B a b) (M_Q : ℝ) : ℝ :=
  let M_L := 2 * hreg.MA * M_Q + hreg.MD
  let C_γ := hreg.Ku * hreg.Mu + hreg.Lut
  let C_A1 := hreg.LA1 * (hreg.Mu + 1)
  let C_D1 := hreg.LD1 * (hreg.Mu + 1)
  let C_A2 := (hreg.LA2 / 2) * (hreg.Mu + 1) ^ 2 + hreg.LA1 * C_γ
  let C_D2 := (hreg.LD2 / 2) * (hreg.Mu + 1) ^ 2 + hreg.LD1 * C_γ
  let C_M1 := 2 * C_A1 * M_Q + 2 * hreg.MA * M_L + C_D1
  let C_M2 := 2 * C_A2 * M_Q + 2 * C_A1 * M_L + hreg.MA * C_M1 + C_D2
  let C_A4 := (hreg.LA2 / 2) * (1 + 2 * (2 * hreg.Mu + 1) ^ 2 +
    (2 * hreg.Mu + 2) ^ 2) + 2 * hreg.LA1 * C_γ * 4
  let C_D4 := (hreg.LD2 / 2) * (1 + 2 * (2 * hreg.Mu + 1) ^ 2 +
    (2 * hreg.Mu + 2) ^ 2) + 2 * hreg.LD1 * C_γ * 4
  let C_Q1 := C_A1 * M_Q + C_D1 / 2 + hreg.MA * M_L
  let C_L2 := 2 * hreg.LA1 * (2 * hreg.Mu + 1) * M_Q +
    hreg.LD1 * (2 * hreg.Mu + 1) + 2 * hreg.MA * M_L +
    2 * hreg.MA * (C_Q1 * ((b - a) / 2))
  let C_disc := (C_A4 * M_Q + C_D4 / 2 +
    (hreg.LA1 + 3 * hreg.LA1 * (2 * hreg.Mu + 1) +
      4 * hreg.LA1 * (hreg.Mu + 1)) * M_L +
    2 * hreg.MA * C_Q1 + hreg.MA * C_L2) / 8
  C_M2 / 3 + C_disc

/-- Nonnegativity of `strangLocalErrConst` whenever `0 ≤ M_Q`. -/
theorem strangLocalErrConst_nonneg
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b M_Q : ℝ} (hreg : TransportSourceRegularity d m u B a b) (hMQ_nn : 0 ≤ M_Q) :
    0 ≤ strangLocalErrConst hreg M_Q := by
  dsimp only [strangLocalErrConst]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hreg.hab
  have := hreg.MA_nonneg; have := hreg.MD_nonneg
  have := hreg.Ku_nonneg; have := hreg.Mu_nonneg; have := hreg.Lut_nonneg
  have := hreg.LA1_nonneg; have := hreg.LD1_nonneg
  have := hreg.LA2_nonneg; have := hreg.LD2_nonneg
  positivity

section ErrConstants

variable {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
  {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {a b : ℝ}
  (hreg : TransportSourceRegularity d m u B a b)

private noncomputable def errML (M_Q : ℝ) : ℝ := 2 * hreg.MA * M_Q + hreg.MD

private noncomputable def errCγ : ℝ := hreg.Ku * hreg.Mu + hreg.Lut

private noncomputable def errCA1 : ℝ := hreg.LA1 * (hreg.Mu + 1)

private noncomputable def errCD1 : ℝ := hreg.LD1 * (hreg.Mu + 1)

private noncomputable def errCA2 : ℝ :=
  (hreg.LA2 / 2) * (hreg.Mu + 1) ^ 2 + hreg.LA1 * errCγ hreg

private noncomputable def errCD2 : ℝ :=
  (hreg.LD2 / 2) * (hreg.Mu + 1) ^ 2 + hreg.LD1 * errCγ hreg

private noncomputable def errCM1 (M_Q : ℝ) : ℝ :=
  2 * errCA1 hreg * M_Q + 2 * hreg.MA * errML hreg M_Q + errCD1 hreg

private noncomputable def errCM2 (M_Q : ℝ) : ℝ :=
  2 * errCA2 hreg * M_Q + 2 * errCA1 hreg * errML hreg M_Q +
    hreg.MA * errCM1 hreg M_Q + errCD2 hreg

private noncomputable def errCA4 : ℝ :=
  (hreg.LA2 / 2) * (1 + 2 * (2 * hreg.Mu + 1) ^ 2 + (2 * hreg.Mu + 2) ^ 2) +
    2 * hreg.LA1 * errCγ hreg * 4

private noncomputable def errCD4 : ℝ :=
  (hreg.LD2 / 2) * (1 + 2 * (2 * hreg.Mu + 1) ^ 2 + (2 * hreg.Mu + 2) ^ 2) +
    2 * hreg.LD1 * errCγ hreg * 4

private noncomputable def errCQ1 (M_Q : ℝ) : ℝ :=
  errCA1 hreg * M_Q + hreg.LD1 * (hreg.Mu + 1) / 2 + hreg.MA * errML hreg M_Q

private noncomputable def errCL2 (M_Q : ℝ) : ℝ :=
  2 * hreg.LA1 * (2 * hreg.Mu + 1) * M_Q + hreg.LD1 * (2 * hreg.Mu + 1) +
    2 * hreg.MA * errML hreg M_Q + 2 * hreg.MA * (errCQ1 hreg M_Q * ((b - a) / 2))

private noncomputable def errCDisc (M_Q : ℝ) : ℝ :=
  (errCA4 hreg * M_Q + errCD4 hreg / 2 +
    (hreg.LA1 + 3 * hreg.LA1 * (2 * hreg.Mu + 1) + 4 * hreg.LA1 * (hreg.Mu + 1)) *
      errML hreg M_Q +
    2 * hreg.MA * errCQ1 hreg M_Q + hreg.MA * errCL2 hreg M_Q) / 8

private lemma errML_def (M_Q : ℝ) : errML hreg M_Q = 2 * hreg.MA * M_Q + hreg.MD := rfl
private lemma errCγ_def : errCγ hreg = hreg.Ku * hreg.Mu + hreg.Lut := rfl
private lemma errCA1_def : errCA1 hreg = hreg.LA1 * (hreg.Mu + 1) := rfl
private lemma errCD1_def : errCD1 hreg = hreg.LD1 * (hreg.Mu + 1) := rfl

private lemma errCA2_def :
    errCA2 hreg = (hreg.LA2 / 2) * (hreg.Mu + 1) ^ 2 + hreg.LA1 * errCγ hreg := rfl

private lemma errCD2_def :
    errCD2 hreg = (hreg.LD2 / 2) * (hreg.Mu + 1) ^ 2 + hreg.LD1 * errCγ hreg := rfl

private lemma errCM1_def (M_Q : ℝ) :
    errCM1 hreg M_Q = 2 * errCA1 hreg * M_Q + 2 * hreg.MA * errML hreg M_Q + errCD1 hreg := rfl

private lemma errCM2_def (M_Q : ℝ) :
    errCM2 hreg M_Q = 2 * errCA2 hreg * M_Q + 2 * errCA1 hreg * errML hreg M_Q +
      hreg.MA * errCM1 hreg M_Q + errCD2 hreg := rfl

private lemma errCA4_def :
    errCA4 hreg = (hreg.LA2 / 2) * (1 + 2 * (2 * hreg.Mu + 1) ^ 2 + (2 * hreg.Mu + 2) ^ 2) +
      2 * hreg.LA1 * errCγ hreg * 4 := rfl

private lemma errCD4_def :
    errCD4 hreg = (hreg.LD2 / 2) * (1 + 2 * (2 * hreg.Mu + 1) ^ 2 + (2 * hreg.Mu + 2) ^ 2) +
      2 * hreg.LD1 * errCγ hreg * 4 := rfl

private lemma errCQ1_def (M_Q : ℝ) :
    errCQ1 hreg M_Q =
      errCA1 hreg * M_Q + hreg.LD1 * (hreg.Mu + 1) / 2 + hreg.MA * errML hreg M_Q := rfl

private lemma errCL2_def (M_Q : ℝ) :
    errCL2 hreg M_Q = 2 * hreg.LA1 * (2 * hreg.Mu + 1) * M_Q + hreg.LD1 * (2 * hreg.Mu + 1) +
      2 * hreg.MA * errML hreg M_Q + 2 * hreg.MA * (errCQ1 hreg M_Q * ((b - a) / 2)) := rfl

private lemma errCDisc_def (M_Q : ℝ) :
    errCDisc hreg M_Q = (errCA4 hreg * M_Q + errCD4 hreg / 2 +
      (hreg.LA1 + 3 * hreg.LA1 * (2 * hreg.Mu + 1) + 4 * hreg.LA1 * (hreg.Mu + 1)) *
        errML hreg M_Q +
      2 * hreg.MA * errCQ1 hreg M_Q + hreg.MA * errCL2 hreg M_Q) / 8 := rfl

private lemma strangLocalErrConst_eq_errSum (M_Q : ℝ) :
    strangLocalErrConst hreg M_Q = errCM2 hreg M_Q / 3 + errCDisc hreg M_Q := by
  unfold strangLocalErrConst errCM2 errCDisc errCL2 errCQ1 errCD4 errCA4 errCM1
    errCD2 errCA2 errCD1 errCA1 errCγ errML
  ring

end ErrConstants

private lemma strang_heun_err_aux
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b M_Q : ℝ} (hreg : TransportSourceRegularity d m u B a b)
    (hMQ_nn : 0 ≤ M_Q)
    {t₀ dt : ℝ} (ht₀ : t₀ ∈ Icc a b) (hdt : 0 ≤ dt) (ht₁ : t₀ + dt ∈ Icc a b)
    (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (M₀ A₀ D₀ A_Lm A_Rm A_R1 D_Lm D_Rm D_R1 Q₁ S_heun : Matrix (Fin d) (Fin d) ℝ)
    (hγ_inc : ∀ τ ∈ Icc 0 dt, ‖γ (t₀ + τ) - γ t₀‖ ≤ hreg.Mu * τ)
    (hγ_tay : ∀ τ ∈ Icc 0 dt, ‖γ (t₀ + τ) - γ t₀ - τ • u (γ t₀) t₀‖ ≤ errCγ hreg * τ ^ 2)
    (hM₀_norm : ‖M₀‖ ≤ M_Q)
    (hA₀ : A₀ = jacMatrix (fun z ↦ u z t₀) (γ t₀))
    (hD₀ : D₀ = diffusionTensor B (γ t₀) t₀)
    (hALm : A_Lm = jacMatrix (fun z ↦ u z (t₀ + dt / 2)) (γ t₀))
    (hARm : A_Rm = jacMatrix (fun z ↦ u z (t₀ + dt / 2)) (γ (t₀ + dt)))
    (hAR1 : A_R1 = jacMatrix (fun z ↦ u z (t₀ + dt)) (γ (t₀ + dt)))
    (hDLm : D_Lm = diffusionTensor B (γ t₀) (t₀ + dt / 2))
    (hDRm : D_Rm = diffusionTensor B (γ (t₀ + dt)) (t₀ + dt / 2))
    (hDR1 : D_R1 = diffusionTensor B (γ (t₀ + dt)) (t₀ + dt))
    (hQ₁ : Q₁ = heunSourceStep (fun τ ↦ jacMatrix (fun z ↦ u z τ) (γ t₀))
      (fun τ ↦ diffusionTensor B (γ t₀) τ) t₀ (dt / 2) M₀)
    (hS : S_heun = heunSourceStep (fun τ ↦ jacMatrix (fun z ↦ u z τ) (γ (t₀ + dt)))
      (fun τ ↦ diffusionTensor B (γ (t₀ + dt)) τ) (t₀ + dt / 2) (dt / 2) Q₁) :
    ‖S_heun - (M₀ + dt • (lOp A₀ M₀ + D₀) +
        (dt ^ 2 / 2) • (lOp (hreg.DA (γ t₀, t₀) (u (γ t₀) t₀, 1)) M₀ +
          lOp A₀ (lOp A₀ M₀ + D₀) + hreg.DD (γ t₀, t₀) (u (γ t₀) t₀, 1)))‖ ≤
      errCDisc hreg M_Q * dt ^ 3 := by
  have hh_nn : 0 ≤ dt / 2 := by positivity
  have hh_le : dt / 2 ≤ (b - a) / 2 := by linarith [ht₀.1, ht₁.2]
  have ht_m : t₀ + dt / 2 ∈ Icc a b := ⟨by linarith [ht₀.1], by linarith [ht₁.2, hdt]⟩
  have hA₀_norm : ‖A₀‖ ≤ hreg.MA := by rw [hA₀]; exact hreg.A_bound _ t₀ ht₀
  have hD₀_norm : ‖D₀‖ ≤ hreg.MD := by rw [hD₀]; exact hreg.D_bound _ t₀ ht₀
  have hM'₀_norm : ‖lOp A₀ M₀ + D₀‖ ≤ errML hreg M_Q := by
    refine (norm_add_le _ _).trans ?_
    calc ‖lOp A₀ M₀‖ + ‖D₀‖ ≤ 2 * ‖A₀‖ * ‖M₀‖ + ‖D₀‖ := add_le_add (norm_lOp_le _ _) le_rfl
      _ ≤ 2 * hreg.MA * M_Q + hreg.MD := add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hA₀_norm zero_le_two) (norm_nonneg _) |>.trans
          (mul_le_mul_of_nonneg_left hM₀_norm (by linarith [hreg.MA_nonneg])))
          hD₀_norm
      _ = errML hreg M_Q := (errML_def hreg M_Q).symm
  have hA_lip_p : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ,
      ‖jacMatrix (fun z ↦ u z q.2) q.1 - A₀‖ ≤ hreg.LA1 * ‖q - (γ t₀, t₀)‖ := fun q ↦ by
    rw [hA₀]
    exact norm_sub_le_of_hasFDerivAt_bound
      (f := fun r : EuclideanSpace ℝ (Fin d) × ℝ ↦ jacMatrix (fun z ↦ u z r.2) r.1)
      hreg.A_hasFDerivAt hreg.DA_bound hreg.DA_lip (γ t₀, t₀) q
  have hD_lip_p : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ,
      ‖diffusionTensor B q.1 q.2 - D₀‖ ≤ hreg.LD1 * ‖q - (γ t₀, t₀)‖ := fun q ↦ by
    rw [hD₀]
    exact norm_sub_le_of_hasFDerivAt_bound
      (f := fun r : EuclideanSpace ℝ (Fin d) × ℝ ↦ diffusionTensor B r.1 r.2)
      hreg.D_hasFDerivAt hreg.DD_bound hreg.DD_lip (γ t₀, t₀) q
  have hA_quad_p : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ,
      ‖jacMatrix (fun z ↦ u z q.2) q.1 - A₀ - hreg.DA (γ t₀, t₀) (q - (γ t₀, t₀))‖ ≤
        (hreg.LA2 / 2) * ‖q - (γ t₀, t₀)‖ ^ 2 := fun q ↦ by
    rw [hA₀]
    exact norm_sub_fderiv_le_of_lip
      (f := fun r : EuclideanSpace ℝ (Fin d) × ℝ ↦ jacMatrix (fun z ↦ u z r.2) r.1)
      hreg.A_hasFDerivAt hreg.DA_lip (γ t₀, t₀) q
  have hD_quad_p : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ,
      ‖diffusionTensor B q.1 q.2 - D₀ - hreg.DD (γ t₀, t₀) (q - (γ t₀, t₀))‖ ≤
        (hreg.LD2 / 2) * ‖q - (γ t₀, t₀)‖ ^ 2 := fun q ↦ by
    rw [hD₀]
    exact norm_sub_fderiv_le_of_lip
      (f := fun r : EuclideanSpace ℝ (Fin d) × ℝ ↦ diffusionTensor B r.1 r.2)
      hreg.D_hasFDerivAt hreg.DD_lip (γ t₀, t₀) q
  have hALm_norm : ‖A_Lm‖ ≤ hreg.MA := by rw [hALm]; exact hreg.A_bound _ (t₀ + dt / 2) ht_m
  have hARm_norm : ‖A_Rm‖ ≤ hreg.MA := by rw [hARm]; exact hreg.A_bound _ (t₀ + dt / 2) ht_m
  have hAR1_norm : ‖A_R1‖ ≤ hreg.MA := by rw [hAR1]; exact hreg.A_bound _ (t₀ + dt) ht₁
  have hp_Lm : ‖(γ t₀, t₀ + dt / 2) - (γ t₀, t₀)‖ ≤ dt / 2 := by
    have heq : (γ t₀, t₀ + dt / 2) - (γ t₀, t₀) = ((0 : EuclideanSpace ℝ (Fin d)), dt / 2) := by
      ext <;> simp [sub_self]
    rw [heq]; simpa [Real.norm_of_nonneg hh_nn] using
      prod_norm_le_add (0 : EuclideanSpace ℝ (Fin d)) (dt / 2)
  have hp_Rm : ‖(γ (t₀ + dt), t₀ + dt / 2) - (γ t₀, t₀)‖ ≤ (2 * hreg.Mu + 1) * (dt / 2) := by
    have heq : (γ (t₀ + dt), t₀ + dt / 2) - (γ t₀, t₀) = (γ (t₀ + dt) - γ t₀, dt / 2) := by
      ext <;> simp
    rw [heq]
    calc ‖(γ (t₀ + dt) - γ t₀, dt / 2)‖
        ≤ ‖γ (t₀ + dt) - γ t₀‖ + ‖dt / 2‖ := prod_norm_le_add _ _
      _ ≤ hreg.Mu * dt + dt / 2 := by
          rw [Real.norm_of_nonneg hh_nn]
          exact add_le_add (hγ_inc dt ⟨hdt, le_rfl⟩) le_rfl
      _ = (2 * hreg.Mu + 1) * (dt / 2) := by ring
  have hp_R1 : ‖(γ (t₀ + dt), t₀ + dt) - (γ t₀, t₀)‖ ≤ (2 * hreg.Mu + 2) * (dt / 2) := by
    have heq : (γ (t₀ + dt), t₀ + dt) - (γ t₀, t₀) = (γ (t₀ + dt) - γ t₀, dt) := by ext <;> simp
    rw [heq]
    calc ‖(γ (t₀ + dt) - γ t₀, dt)‖
        ≤ ‖γ (t₀ + dt) - γ t₀‖ + ‖dt‖ := prod_norm_le_add _ _
      _ ≤ hreg.Mu * dt + dt := by
          rw [Real.norm_of_nonneg hdt]; exact add_le_add (hγ_inc dt ⟨hdt, le_rfl⟩) le_rfl
      _ = (2 * hreg.Mu + 2) * (dt / 2) := by ring
  have hALm_sub : ‖A_Lm - A₀‖ ≤ hreg.LA1 * (dt / 2) := by
    rw [hALm]
    exact (hA_lip_p (γ t₀, t₀ + dt / 2)).trans (mul_le_mul_of_nonneg_left hp_Lm hreg.LA1_nonneg)
  have hARm_sub : ‖A_Rm - A₀‖ ≤ hreg.LA1 * ((2 * hreg.Mu + 1) * (dt / 2)) := by
    rw [hARm]
    exact (hA_lip_p (γ (t₀ + dt), t₀ + dt / 2)).trans
      (mul_le_mul_of_nonneg_left hp_Rm hreg.LA1_nonneg)
  have hAR1_sub : ‖A_R1 - A₀‖ ≤ errCA1 hreg * dt := by
    rw [hAR1]
    exact (hA_lip_p (γ (t₀ + dt), t₀ + dt)).trans
      ((mul_le_mul_of_nonneg_left hp_R1 hreg.LA1_nonneg).trans_eq (by rw [errCA1_def]; ring))
  have hDLm_sub : ‖D_Lm - D₀‖ ≤ hreg.LD1 * (dt / 2) := by
    rw [hDLm]
    exact (hD_lip_p (γ t₀, t₀ + dt / 2)).trans (mul_le_mul_of_nonneg_left hp_Lm hreg.LD1_nonneg)
  have hDRm_sub : ‖D_Rm - D₀‖ ≤ hreg.LD1 * ((2 * hreg.Mu + 1) * (dt / 2)) := by
    rw [hDRm]
    exact (hD_lip_p (γ (t₀ + dt), t₀ + dt / 2)).trans
      (mul_le_mul_of_nonneg_left hp_Rm hreg.LD1_nonneg)
  have hδ_sum_bound :
      ‖((γ t₀, t₀ + dt / 2) - (γ t₀, t₀)) + ((γ (t₀ + dt), t₀ + dt / 2) - (γ t₀, t₀)) +
          ((γ (t₀ + dt), t₀ + dt) - (γ t₀, t₀)) - (4 * (dt / 2)) • (u (γ t₀) t₀, (1 : ℝ))‖ ≤
        2 * errCγ hreg * (4 * (dt / 2) ^ 2) := by
    have hδ_sum : ((γ t₀, t₀ + dt / 2) - (γ t₀, t₀)) +
          ((γ (t₀ + dt), t₀ + dt / 2) - (γ t₀, t₀)) +
          ((γ (t₀ + dt), t₀ + dt) - (γ t₀, t₀)) - (4 * (dt / 2)) • (u (γ t₀) t₀, (1 : ℝ)) =
        ((2 : ℝ) • (γ (t₀ + dt) - γ t₀ - dt • u (γ t₀) t₀), (0 : ℝ)) := by
      ext <;> simp <;> ring
    rw [hδ_sum]
    calc ‖((2 : ℝ) • (γ (t₀ + dt) - γ t₀ - dt • u (γ t₀) t₀), (0 : ℝ))‖
        ≤ ‖(2 : ℝ) • (γ (t₀ + dt) - γ t₀ - dt • u (γ t₀) t₀)‖ + ‖(0 : ℝ)‖ :=
          prod_norm_le_add _ _
      _ = 2 * ‖γ (t₀ + dt) - γ t₀ - dt • u (γ t₀) t₀‖ := by
          rw [norm_zero, add_zero, norm_smul, Real.norm_of_nonneg zero_le_two]
      _ ≤ 2 * (errCγ hreg * dt ^ 2) :=
          mul_le_mul_of_nonneg_left (hγ_tay dt ⟨hdt, le_rfl⟩) zero_le_two
      _ = 2 * errCγ hreg * (4 * (dt / 2) ^ 2) := by ring
  have hA4_err :
      ‖A₀ + A_Lm + A_Rm + A_R1 - (4 : ℝ) • A₀ -
          (4 * (dt / 2)) • hreg.DA (γ t₀, t₀) (u (γ t₀) t₀, 1)‖ ≤
        errCA4 hreg * (dt / 2) ^ 2 :=
    deriv_sum4_err_aux hreg.LA1_nonneg hreg.LA2_nonneg (errCA4_def hreg) (γ t₀, t₀)
      (u (γ t₀) t₀, 1)
      ((γ t₀, t₀ + dt / 2) - (γ t₀, t₀)) ((γ (t₀ + dt), t₀ + dt / 2) - (γ t₀, t₀))
      ((γ (t₀ + dt), t₀ + dt) - (γ t₀, t₀))
      A₀ A_Lm A_Rm A_R1 hreg.DA (hreg.DA_bound (γ t₀, t₀))
      (hALm ▸ hA_quad_p (γ t₀, t₀ + dt / 2)) (hARm ▸ hA_quad_p (γ (t₀ + dt), t₀ + dt / 2))
      (hAR1 ▸ hA_quad_p (γ (t₀ + dt), t₀ + dt))
      hp_Lm hp_Rm hp_R1 hδ_sum_bound
  have hD4_err :
      ‖D₀ + D_Lm + D_Rm + D_R1 - (4 : ℝ) • D₀ -
          (4 * (dt / 2)) • hreg.DD (γ t₀, t₀) (u (γ t₀) t₀, 1)‖ ≤
        errCD4 hreg * (dt / 2) ^ 2 :=
    deriv_sum4_err_aux hreg.LD1_nonneg hreg.LD2_nonneg (errCD4_def hreg) (γ t₀, t₀)
      (u (γ t₀) t₀, 1)
      ((γ t₀, t₀ + dt / 2) - (γ t₀, t₀)) ((γ (t₀ + dt), t₀ + dt / 2) - (γ t₀, t₀))
      ((γ (t₀ + dt), t₀ + dt) - (γ t₀, t₀))
      D₀ D_Lm D_Rm D_R1 hreg.DD (hreg.DD_bound (γ t₀, t₀))
      (hDLm ▸ hD_quad_p (γ t₀, t₀ + dt / 2)) (hDRm ▸ hD_quad_p (γ (t₀ + dt), t₀ + dt / 2))
      (hDR1 ▸ hD_quad_p (γ (t₀ + dt), t₀ + dt))
      hp_Lm hp_Rm hp_R1 hδ_sum_bound
  have hQ₁_expand : Q₁ =
      M₀ + ((dt / 2) / 2) • (lOp A₀ M₀ + D₀ + lOp A_Lm M₀ + D_Lm) +
        ((dt / 2) ^ 2 / 2) • lOp A_Lm (lOp A₀ M₀ + D₀) := by
    rw [hQ₁, heunSourceStep_apply]
    simp only [lyapunovSourceRHS_eq_lOp_add, ← hA₀, ← hD₀, ← hALm, ← hDLm,
      lOp_add_right, lOp_smul_right, smul_add, smul_smul]
    have hsm : dt / 2 / 2 * (dt / 2) = (dt / 2) ^ 2 / 2 := by ring
    rw [hsm]; abel
  have hS_eq : S_heun =
      Q₁ + ((dt / 2) / 2) •
        ((lOp A_Rm Q₁ + D_Rm) + (lOp A_R1 (Q₁ + (dt / 2) • (lOp A_Rm Q₁ + D_Rm)) + D_R1)) := by
    have htm1 : t₀ + dt / 2 + dt / 2 = t₀ + dt := by ring
    rw [hS, heunSourceStep_apply, htm1]
    simp only [lyapunovSourceRHS_eq_lOp_add, ← hARm, ← hAR1, ← hDRm, ← hDR1]
  have hML_nn : 0 ≤ errML hreg M_Q := by
    have := hreg.MA_nonneg; have := hreg.MD_nonneg; rw [errML_def]; positivity
  have hCA4_nn : 0 ≤ errCA4 hreg := by
    have := hreg.LA2_nonneg; have := hreg.LA1_nonneg; have := hreg.Mu_nonneg
    have := hreg.Ku_nonneg; have := hreg.Lut_nonneg
    rw [errCA4_def, errCγ_def]; positivity
  have hCD4_nn : 0 ≤ errCD4 hreg := by
    have := hreg.LD2_nonneg; have := hreg.LD1_nonneg; have := hreg.Mu_nonneg
    have := hreg.Ku_nonneg; have := hreg.Lut_nonneg
    rw [errCD4_def, errCγ_def]; positivity
  exact heun_two_step_err_aux (by ring) hh_nn hh_le
    hreg.Mu_nonneg hreg.MA_nonneg hMQ_nn hML_nn hreg.LA1_nonneg hreg.LD1_nonneg
    hCA4_nn hCD4_nn (errCA1_def hreg) (errCQ1_def hreg M_Q)
    (errCL2_def hreg M_Q) (errCDisc_def hreg M_Q)
    A₀ A_Lm A_Rm A_R1 D₀ D_Lm D_Rm D_R1 M₀ A₀ D₀
    (hreg.DA (γ t₀, t₀) (u (γ t₀) t₀, 1)) (hreg.DD (γ t₀, t₀) (u (γ t₀) t₀, 1))
    Q₁ (lOp A_Rm Q₁ + D_Rm) S_heun
    rfl rfl hQ₁_expand rfl hS_eq hM₀_norm hM'₀_norm
    hALm_norm hARm_norm hAR1_norm hALm_sub hARm_sub hAR1_sub hDLm_sub hDRm_sub hA4_err hD4_err

theorem continuousStrangStep_local_error_aux
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b M_Q : ℝ} (hreg : TransportSourceRegularity d m u B a b)
    (hMQ_nn : 0 ≤ M_Q)
    {Q_exact : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {t₀ dt : ℝ} (ht₀ : t₀ ∈ Icc a b) (hdt : 0 ≤ dt) (ht₁ : t₀ + dt ∈ Icc a b)
    (x x₀ : EuclideanSpace ℝ (Fin d))
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_int : ∀ τ ∈ Icc a b, γ τ = x₀ + ∫ s in a..τ, u (γ s) s)
    (hγ_arr : γ (t₀ + dt) = x)
    (hM_cont : ContinuousOn M (Icc a b))
    (hM_ode : ∀ τ ∈ Ioo a b,
      HasDerivAt M (lyapunovSourceRHS (jacMatrix (fun z ↦ u z τ) (γ τ))
        (diffusionTensor B (γ τ) τ) (M τ)) τ)
    (hM_bound : ∀ τ ∈ Icc t₀ (t₀ + dt), ‖M τ‖ ≤ M_Q)
    (hM_symm : (M (t₀ + dt)).IsSymm)
    (hstep_eq :
      continuousStrangStep u B a b t₀ (t₀ + dt) (fun y ↦ Q_exact y t₀) x =
        symPart (heunSourceStep (fun τ ↦ jacMatrix (fun z ↦ u z τ) x)
          (fun τ ↦ diffusionTensor B x τ) (t₀ + dt / 2) (dt / 2)
          (heunSourceStep (fun τ ↦ jacMatrix (fun z ↦ u z τ) (γ t₀))
            (fun τ ↦ diffusionTensor B (γ t₀) τ) t₀ (dt / 2) (M t₀))))
    (hQ_t₁ : Q_exact x (t₀ + dt) = M (t₀ + dt)) :
    ‖continuousStrangStep u B a b t₀ (t₀ + dt) (fun y ↦ Q_exact y t₀) x -
        Q_exact x (t₀ + dt)‖ ≤
      strangLocalErrConst hreg M_Q * dt ^ 3 := by
  obtain ⟨hγ_inc, hγ_tay, hM_exact_tay⟩ := exact_cov_taylor_aux hreg
    (errML_def hreg M_Q) (errCγ_def hreg) (errCA1_def hreg) (errCD1_def hreg)
    (errCA2_def hreg) (errCD2_def hreg) (errCM1_def hreg M_Q) (errCM2_def hreg M_Q)
    ht₀ hdt ht₁ x₀ γ M hγ_cont hγ_int hM_cont hM_ode hM_bound
  have hS_heun_err := strang_heun_err_aux hreg hMQ_nn ht₀ hdt ht₁ γ (M t₀)
    _ _ _ _ _ _ _ _ _ _ hγ_inc hγ_tay (hM_bound t₀ ⟨le_rfl, by linarith⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [hγ_arr] at hS_heun_err
  rw [hstep_eq, hQ_t₁]
  set S_heun := heunSourceStep (fun τ ↦ jacMatrix (fun z ↦ u z τ) x)
    (fun τ ↦ diffusionTensor B x τ) (t₀ + dt / 2) (dt / 2)
    (heunSourceStep (fun τ ↦ jacMatrix (fun z ↦ u z τ) (γ t₀))
      (fun τ ↦ diffusionTensor B (γ t₀) τ) t₀ (dt / 2) (M t₀))
  set M'₀ := lOp (jacMatrix (fun z ↦ u z t₀) (γ t₀)) (M t₀) + diffusionTensor B (γ t₀) t₀
  set M''₀ := lOp (hreg.DA (γ t₀, t₀) (u (γ t₀) t₀, 1)) (M t₀) +
    lOp (jacMatrix (fun z ↦ u z t₀) (γ t₀)) M'₀ + hreg.DD (γ t₀, t₀) (u (γ t₀) t₀, 1)
  have hsym_err : ‖symPart S_heun - M (t₀ + dt)‖ ≤ ‖S_heun - M (t₀ + dt)‖ := by
    have hss : symPart S_heun - M (t₀ + dt) = symPart (S_heun - M (t₀ + dt)) := by
      ext i j; simp only [Matrix.sub_apply, symPart_apply, Matrix.IsSymm.apply hM_symm j i]; ring
    rw [hss]; exact norm_symPart_le_frobenius _
  have hs_diff : S_heun - M (t₀ + dt) = (S_heun - (M t₀ + dt • M'₀ + (dt ^ 2 / 2) • M''₀)) -
      (M (t₀ + dt) - M t₀ - dt • M'₀ - (dt ^ 2 / 2) • M''₀) := by abel
  have h1 : ‖symPart S_heun - M (t₀ + dt)‖ ≤ ‖S_heun - (M t₀ + dt • M'₀ + (dt ^ 2 / 2) • M''₀)‖ +
      ‖M (t₀ + dt) - M t₀ - dt • M'₀ - (dt ^ 2 / 2) • M''₀‖ :=
    hsym_err.trans (by rw [hs_diff]; exact norm_sub_le _ _)
  have h2 := h1.trans (add_le_add hS_heun_err hM_exact_tay)
  have h3 : (errCDisc hreg M_Q + errCM2 hreg M_Q / 3) * dt ^ 3 =
      strangLocalErrConst hreg M_Q * dt ^ 3 := by rw [strangLocalErrConst_eq_errSum]; ring
  exact (h2.trans_eq (by ring)).trans_eq h3

end TransportSourceStrangSplitting

end Papers.arxiv_2606_19681

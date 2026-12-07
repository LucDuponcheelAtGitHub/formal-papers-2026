module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea P. Hernandez, Michael Ibrahim, Nagi
   Gebraeel, "Private and Distributionally Robust Federated Multiclass Classification",
   arXiv:2610.13631 (v1), https://arxiv.org/abs/2610.13631v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13631.MeasurableSubgradient
public import Papers.arxiv_2610_13631.RademacherTraceSpace
public import Papers.arxiv_2610_13631.TrajectoryMemLp

/-!
# Gaussian Penalty Unboundedness and Uniform Trajectory Subgradient Bounds

Establishes three trajectory-bound results for DP-Fed DRO (`arXiv:2610.13631v1`, Theorem 3,
Section 7.1, Appendix A.7):

1. **Gaussian unboundedness counterexamples** (`not_ae_subgradBertsekasLam_le_of_gaussian`,
   `not_forall_subgradBertsekasLam_le_of_gaussian`, `not_ae_subgradBertsekasLam_le_calibrated`):
   for `2 ≤ T`, `0 < γ`, and `σ_lam g ≠ 0`, `|subgradBertsekasLam|` exceeds any `V : ℝ` at round
   `t = 1` with positive `traceMeasure` probability.
2. **Uniform-in-step-size `L²` bound** (`exists_uniform_L2_subgradBertsekas_trace`) on
   `traceMeasure` across all step sizes and noise scales below fixed upper envelopes.
3. **Uniform-in-step-size pointwise bound** (`exists_uniform_pointwise_subgradBertsekas_rademacher`)
   on `RademacherTraceSpace`.

## Formalization Notes

Theorem 3 (`arXiv:2610.13631v1`, lines 600–608) states
uniform trajectory bounds `‖∂_{M_g} R_g‖_F ≤ √2 C` and `|∂_{λ_g} R_g| ≤ V` alongside unbounded
Gaussian noise `ζ_g^t ~ N(0, σ_{λ,g}^2)`. No finite `V` holds almost surely when `T ≥ 2` and
`σ_{λ,g} ≠ 0`; uniform `L²` bounds or Rademacher perturbations resolve this discrepancy
(`README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2610_13631

/-! ### 1. Trajectory norm envelope and scalar helpers -/

private lemma traceMeasure_zeta_Iio_ne_zero {G K P T : ℕ} (t₀ : Fin T)
    (σ_M σ_lam : Fin G → ℝ) (g : Fin G) (hσ : σ_lam g ≠ 0) (c : ℝ) :
    traceMeasure G K P T σ_M σ_lam {ω : ConvergenceTraceSpace G K P T | (ω t₀).2 g < c} ≠ 0 := by
  let v : ℝ≥0 := Real.toNNReal (σ_lam g ^ 2)
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_ne_zero hσ)).ne'
  have mp_round : MeasurePreserving (fun ω : ConvergenceTraceSpace G K P T ↦ ω t₀)
      (traceMeasure G K P T σ_M σ_lam) (roundMeasure G K P σ_M σ_lam) :=
    measurePreserving_eval (fun _ : Fin T ↦ roundMeasure G K P σ_M σ_lam) t₀
  have mp_snd : MeasurePreserving (Prod.snd : ConvergenceRoundSpace G K P → (Fin G → ℝ))
      (roundMeasure G K P σ_M σ_lam)
      (Measure.pi fun g' : Fin G ↦
        ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ_lam g' ^ 2))) :=
    measurePreserving_snd
  have mp : MeasurePreserving (fun ω : ConvergenceTraceSpace G K P T ↦ (ω t₀).2 g)
      (traceMeasure G K P T σ_M σ_lam) (ProbabilityTheory.gaussianReal 0 v) :=
    (measurePreserving_eval _ g).comp (mp_snd.comp mp_round)
  change traceMeasure G K P T σ_M σ_lam ((fun ω ↦ (ω t₀).2 g) ⁻¹' Set.Iio c) ≠ 0
  rw [mp.measure_preimage measurableSet_Iio.nullMeasurableSet]
  have hopen_pos : (ProbabilityTheory.gaussianReal 0 v).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 hv).isOpenPosMeasure
  exact isOpen_Iio.measure_ne_zero (ProbabilityTheory.gaussianReal 0 v) Set.nonempty_Iio

private noncomputable def stateNormSum {G K P : ℕ} (state : DPFedDROState G K P) : ℝ :=
  ‖state.M‖ + ∑ g : Fin G, (‖state.MTilde g‖ + |state.lamTilde g| + ‖state.mu g‖ + |state.tau g|)

private lemma stateNormSum_nonneg {G K P : ℕ} (state : DPFedDROState G K P) :
    0 ≤ stateNormSum state := add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)

private lemma stateNormSum_zero {G K P : ℕ} :
    stateNormSum (⟨0, 0, 0, 0, 0⟩ : DPFedDROState G K P) = 0 := by simp [stateNormSum]

private lemma state_components_le_stateNormSum {G K P : ℕ} (state : DPFedDROState G K P)
    (g : Fin G) : ‖state.M‖ ≤ stateNormSum state ∧ ‖state.MTilde g‖ ≤ stateNormSum state ∧
    |state.lamTilde g| ≤ stateNormSum state ∧ ‖state.mu g‖ ≤ stateNormSum state ∧
    |state.tau g| ≤ stateNormSum state := by
  have hM : ‖state.M‖ ≤ stateNormSum state :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hc : ‖state.MTilde g‖ + |state.lamTilde g| + ‖state.mu g‖ + |state.tau g| ≤
      stateNormSum state := (Finset.single_le_sum (f := fun g' : Fin G ↦
        ‖state.MTilde g'‖ + |state.lamTilde g'| + ‖state.mu g'‖ + |state.tau g'|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ g)).trans (le_add_of_nonneg_left (norm_nonneg _))
  have h1 := norm_nonneg (state.MTilde g); have h2 := abs_nonneg (state.lamTilde g)
  have h3 := norm_nonneg (state.mu g); have h4 := abs_nonneg (state.tau g)
  exact ⟨hM, by linarith, by linarith, by linarith, by linarith⟩

private lemma inv_rho_add_inv_le {ρ η_g M_env : ℝ} (hρ : 0 ≤ ρ) (hη : 0 < η_g) (hle : η_g ≤ M_env) :
    |ρ + η_g⁻¹|⁻¹ ≤ M_env ∧ |ρ + η_g⁻¹|⁻¹ * |η_g⁻¹| ≤ 1 := by
  have hinv : 0 < η_g⁻¹ := inv_pos.mpr hη; have hden : 0 < ρ + η_g⁻¹ := by linarith
  rw [abs_of_pos hden, abs_of_pos hinv]
  exact ⟨(inv_anti₀ hinv (by linarith)).trans ((inv_inv η_g).trans_le hle),
    (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hden.le)).trans_eq
      (inv_mul_cancel₀ hden.ne')⟩

private lemma linear_rec_bound (T : ℕ) {A B : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (u : ℕ → ℝ)
    (hu0 : u 0 ≤ 0) (hstep : ∀ k : ℕ, k < T → u (k + 1) ≤ A * u k + B) :
    ∀ k : ℕ, k ≤ T → u k ≤ (T : ℝ) * A ^ T * B := by
  have hA0 : 0 ≤ A := by linarith
  have hrec : ∀ k : ℕ, k ≤ T → u k ≤ (k : ℝ) * A ^ k * B := fun k hk ↦ by
    induction k with
    | zero => simpa using hu0
    | succ k ih =>
      have hu := hstep k hk
      have hm : A * u k ≤ (k : ℝ) * (A ^ (k + 1) * B) :=
        (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) hA0).trans_eq
          (by rw [pow_succ']; ring)
      have hB_le : B ≤ A ^ (k + 1) * B :=
        (one_mul B).symm.trans_le (mul_le_mul_of_nonneg_right (one_le_pow₀ hA) hB)
      push_cast; linarith
  exact fun k hk ↦ (hrec k hk).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr hk) (pow_le_pow_right₀ hA hk) (pow_nonneg hA0 k)
      (Nat.cast_nonneg T)) hB)

private lemma memLp_finset_sum_two {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sq_sum_le_card_mul_sum_sq_fin {G : ℕ} (f : Fin G → ℝ) :
    (∑ g : Fin G, f g) ^ 2 ≤ (G : ℝ) * ∑ g : Fin G, f g ^ 2 := by
  have h0 : 0 ≤ ∑ i : Fin G, ∑ j : Fin G, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq_sub : ∀ a b : ℝ, (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * (a * b) := fun a b ↦ by ring
  have hexp : (∑ i : Fin G, ∑ j : Fin G, (f i - f j) ^ 2) =
      2 * ((G : ℝ) * ∑ i : Fin G, f i ^ 2 - (∑ i : Fin G, f i) ^ 2) := by
    simp_rw [hsq_sub]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  linarith

private lemma integral_trace_noise_sum_sq_le {G K P T : ℕ}
    (σ_M_max σ_lam_max σ_M σ_lam : Fin G → ℝ) (hσM_le : ∀ g : Fin G, |σ_M g| ≤ σ_M_max g)
    (hσlam_le : ∀ g : Fin G, |σ_lam g| ≤ σ_lam_max g) (t : Fin T) :
    let P_tr := traceMeasure G K P T σ_M σ_lam
    MemLp (fun ω : ConvergenceTraceSpace G K P T ↦
      ∑ g : Fin G, (‖traceXi ω t.1 g‖ + |traceZeta ω t.1 g|)) 2 P_tr ∧
    ∫ ω : ConvergenceTraceSpace G K P T,
        (∑ g : Fin G, (‖traceXi ω t.1 g‖ + |traceZeta ω t.1 g|)) ^ 2 ∂P_tr ≤
      (G : ℝ) * ∑ g : Fin G,
        (2 * ((K * P : ℝ) * (max (σ_M_max g) 0) ^ 2) + 2 * (max (σ_lam_max g) 0) ^ 2) := by
  intro P_tr
  have hxi_mem : ∀ g : Fin G,
      MemLp (fun ω : ConvergenceTraceSpace G K P T ↦ ‖traceXi ω t.1 g‖) 2 P_tr := fun g ↦ by
    have heq : (fun ω : ConvergenceTraceSpace G K P T ↦ ‖traceXi ω t.1 g‖) =
        fun ω ↦ ‖(matrixFrobeniusEquiv K P).symm (traceXi ω t.1 g)‖ := by
      ext ω; exact ((matrixFrobeniusEquiv K P).symm.norm_map _).symm
    rw [heq]; exact (memLp_two_traceXi_euclid σ_M σ_lam t g).norm
  have hN_memLp := memLp_finset_sum_two Finset.univ fun g _ ↦
    (hxi_mem g).add (memLp_two_traceZeta σ_M σ_lam t g).norm
  refine ⟨hN_memLp, ?_⟩
  have hpt : ∀ ω : ConvergenceTraceSpace G K P T,
      (∑ g : Fin G, (‖traceXi ω t.1 g‖ + |traceZeta ω t.1 g|)) ^ 2 ≤
        (G : ℝ) * ∑ g : Fin G, (2 * ‖traceXi ω t.1 g‖ ^ 2 + 2 * (traceZeta ω t.1 g) ^ 2) :=
    fun ω ↦ (sq_sum_le_card_mul_sum_sq_fin _).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ by
        nlinarith [sq_nonneg (‖traceXi ω t.1 g‖ - |traceZeta ω t.1 g|),
          sq_abs (traceZeta ω t.1 g)]) (Nat.cast_nonneg G))
  have hint_xi : ∀ g : Fin G, Integrable (fun ω ↦ ‖traceXi ω t.1 g‖ ^ 2) P_tr :=
    fun g ↦ (hxi_mem g).integrable_sq
  have hint_zeta : ∀ g : Fin G, Integrable (fun ω ↦ (traceZeta ω t.1 g) ^ 2) P_tr :=
    fun g ↦ (memLp_two_traceZeta σ_M σ_lam t g).integrable_sq
  have hint_g : ∀ g : Fin G,
      Integrable (fun ω ↦ 2 * ‖traceXi ω t.1 g‖ ^ 2 + 2 * (traceZeta ω t.1 g) ^ 2) P_tr :=
    fun g ↦ ((hint_xi g).const_mul 2).add ((hint_zeta g).const_mul 2)
  calc ∫ ω, (∑ g : Fin G, (‖traceXi ω t.1 g‖ + |traceZeta ω t.1 g|)) ^ 2 ∂P_tr
      ≤ ∫ ω, (G : ℝ) * ∑ g : Fin G,
          (2 * ‖traceXi ω t.1 g‖ ^ 2 + 2 * (traceZeta ω t.1 g) ^ 2) ∂P_tr :=
        integral_mono hN_memLp.integrable_sq
          ((integrable_finsetSum Finset.univ fun g _ ↦ hint_g g).const_mul (G : ℝ)) hpt
    _ = (G : ℝ) * ∑ g : Fin G, (2 * ((K * P : ℝ) * σ_M g ^ 2) + 2 * σ_lam g ^ 2) := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun g _ ↦ hint_g g]
        congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [integral_add ((hint_xi g).const_mul 2) ((hint_zeta g).const_mul 2),
          integral_const_mul, integral_const_mul, integral_norm_traceXi_sq, integral_traceZeta_sq]
    _ ≤ (G : ℝ) * ∑ g : Fin G,
          (2 * ((K * P : ℝ) * (max (σ_M_max g) 0) ^ 2) + 2 * (max (σ_lam_max g) 0) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ ?_) (Nat.cast_nonneg G)
        have hM_sq : σ_M g ^ 2 ≤ (max (σ_M_max g) 0) ^ 2 := (sq_abs (σ_M g)).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) ((hσM_le g).trans (le_max_left _ _)) 2)
        have hlam_sq : σ_lam g ^ 2 ≤ (max (σ_lam_max g) 0) ^ 2 := (sq_abs (σ_lam g)).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) ((hσlam_le g).trans (le_max_left _ _)) 2)
        nlinarith [show 0 ≤ (K * P : ℝ) by positivity]

/-! ### 2. Gaussian unboundedness counterexamples -/

variable {G K P T : ℕ} [NeZero K] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma subgradBertsekasLam_round_one_gt (hT : 2 ≤ T) (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) (κ : ℝ) {γ : ℝ} (hγ : 0 < γ) (ρ : ℝ) (η ν α : Fin G → ℝ)
    (N : Fin G → ℕ) (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    (g : Fin G) (V : ℝ) (ω : ConvergenceTraceSpace G K P T)
    (hω : (ω ⟨0, by omega⟩).2 g <
      -dpClientUpdateLam e (r g) κ γ (ν g) (samples g) 0 0 0 - ((max V 0 + 1) / (2 * γ))) :
    let st₁ := dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) (⟨1, hT⟩ : Fin T).1
    V < |subgradBertsekasLam e γ (st₁.tau g) (st₁.MTilde g) (st₁.lamTilde g)| := by
  intro st₁
  let t₀ : Fin T := ⟨0, by omega⟩
  have hst₁ : st₁ = dpFedDROStep e r κ γ ρ η ν α N samples ⟨0, 0, 0, 0, 0⟩
      (traceXi ω t₀.1) (traceZeta ω t₀.1) := rfl
  have hlam₁ : st₁.lamTilde g =
      dpClientUpdateLam e (r g) κ γ (ν g) (samples g) 0 0 0 + (ω t₀).2 g := by
    rw [hst₁, dpFedDROStep_lam_tilde, traceZeta_apply_lt]; rfl
  have htau₁ :
      st₁.tau g = max 0 (0 + γ * (dualNormPenalty e (st₁.MTilde g) - st₁.lamTilde g)) := by
    conv_lhs => rw [hst₁, dpFedDROStep_tau]
    rw [← hst₁]; rfl
  have hφ0 : 0 ≤ dualNormPenalty e (st₁.MTilde g) := dualNormPenalty_nonneg e (st₁.MTilde g)
  have hlam_lt : st₁.lamTilde g < -((max V 0 + 1) / (2 * γ)) := by rw [hlam₁]; dsimp [t₀]; linarith
  have hmul_gt : (max V 0 + 1) / 2 < γ * (dualNormPenalty e (st₁.MTilde g) - st₁.lamTilde g) := by
    have hmul := mul_lt_mul_of_pos_left (show (max V 0 + 1) / (2 * γ) <
      dualNormPenalty e (st₁.MTilde g) - st₁.lamTilde g by linarith) hγ
    have hcancel : γ * ((max V 0 + 1) / (2 * γ)) = (max V 0 + 1) / 2 := by field_simp [hγ.ne']
    linarith
  have htau_eq : st₁.tau g = γ * (dualNormPenalty e (st₁.MTilde g) - st₁.lamTilde g) := by
    rw [htau₁, max_eq_right (by linarith [le_max_right V 0]), zero_add]
  have hdef : subgradBertsekasLam e γ (st₁.tau g) (st₁.MTilde g) (st₁.lamTilde g) =
      -max 0 (st₁.tau g + γ * (dualNormPenalty e (st₁.MTilde g) - st₁.lamTilde g)) := rfl
  rw [hdef, abs_neg, abs_of_nonneg (le_max_left _ _),
    max_eq_right (by rw [htau_eq]; linarith [le_max_right V 0]), htau_eq]
  linarith [le_max_left V 0]

/-- Under `traceMeasure`, whenever `2 ≤ T`, `0 < γ`, and client `g` has nonzero scalar Gaussian
perturbation scale `σ_lam g ≠ 0`, no finite constant `V : ℝ` can almost surely bound the Bertsekas
penalty scalar subgradient `|subgradBertsekasLam|` across all rounds `t : Fin T`. -/
theorem not_ae_subgradBertsekasLam_le_of_gaussian (hT : 2 ≤ T) (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) (κ : ℝ) {γ : ℝ} (hγ : 0 < γ) (ρ : ℝ) (η ν α : Fin G → ℝ)
    (N : Fin G → ℕ) (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    (σ_M σ_lam : Fin G → ℝ) (g : Fin G) (hσ : σ_lam g ≠ 0) (V : ℝ) :
    ¬ (∀ᵐ ω ∂(traceMeasure G K P T σ_M σ_lam), ∀ t : Fin T,
      |subgradBertsekasLam e γ
        ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).tau g)
        ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).MTilde g)
        ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).lamTilde g)| ≤
        V) := by
  intro hae
  refine traceMeasure_zeta_Iio_ne_zero (K := K) (P := P) (⟨0, by omega⟩ : Fin T) σ_M σ_lam g hσ
    (-dpClientUpdateLam e (r g) κ γ (ν g) (samples g) 0 0 0 - ((max V 0 + 1) / (2 * γ))) ?_
  refine measure_mono_null ?_ (ae_iff.mp hae)
  exact fun ω hω hall ↦ not_lt_of_ge (hall ⟨1, hT⟩)
    (subgradBertsekasLam_round_one_gt hT e r κ hγ ρ η ν α N samples g V ω hω)

/-- Over `ConvergenceTraceSpace G K P T` with `2 ≤ T` and `0 < γ`, no finite constant `V : ℝ`
pointwise bounds `|subgradBertsekasLam|` across all perturbation realizations `ω` and rounds
`t : Fin T`. -/
theorem not_forall_subgradBertsekasLam_le_of_gaussian (hT : 2 ≤ T) (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) (κ : ℝ) {γ : ℝ} (hγ : 0 < γ) (ρ : ℝ) (η ν α : Fin G → ℝ)
    (N : Fin G → ℕ) (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    (g : Fin G) (V : ℝ) :
    ¬ (∀ (ω : ConvergenceTraceSpace G K P T) (t : Fin T),
      |subgradBertsekasLam e γ
        ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).tau g)
        ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).MTilde g)
        ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).lamTilde g)| ≤
        V) := fun hall ↦
  not_ae_subgradBertsekasLam_le_of_gaussian hT e r κ hγ ρ η ν α N samples
    (fun _ ↦ 1) (fun _ ↦ 1) g one_ne_zero V (Filter.Eventually.of_forall hall)

/-- Calibrated differentially private corollary of `not_ae_subgradBertsekasLam_le_of_gaussian`:
when client `g` uses `σ_lam g = sigmaLam κ (ν g) (N g) ε_lam δ_lam` with `0 < κ`, `0 < ν g`,
`0 < ε_lam`, and `0 < δ_lam ≤ 1` over `2 ≤ T` rounds with `0 < γ`, no finite constant `V : ℝ`
almost surely bounds `|subgradBertsekasLam|` along `dpFedDROTrace`. -/
theorem not_ae_subgradBertsekasLam_le_calibrated (hT : 2 ≤ T) (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (ρ : ℝ) (η ν α : Fin G → ℝ)
    (N : Fin G → ℕ) (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    (σ_M σ_lam : Fin G → ℝ) (g : Fin G) [NeZero (N g)] (hν : 0 < ν g)
    {ε_lam δ_lam : ℝ} (hε : 0 < ε_lam) (hδ0 : 0 < δ_lam) (hδ1 : δ_lam ≤ 1)
    (hσ_cal : σ_lam g = sigmaLam κ (ν g) (N g) ε_lam δ_lam) (V : ℝ) :
    ¬ (∀ᵐ ω ∂(traceMeasure G K P T σ_M σ_lam), ∀ t : Fin T,
      |subgradBertsekasLam e γ
        ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).tau g)
        ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).MTilde g)
        ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).lamTilde g)| ≤
        V) :=
  not_ae_subgradBertsekasLam_le_of_gaussian hT e r κ hγ ρ η ν α N samples σ_M σ_lam g
    (hσ_cal ▸ (sigmaLam_pos (mul_pos hκ hν) (N g) hε hδ0 hδ1).ne') V

/-! ### 3. Deterministic step-size-envelope recurrence and uniform trajectory bounds -/

private lemma max_penalty_arg_le (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (γ τ : ℝ)
    (M : Matrix (Fin K) (Fin P) ℝ) (lam : ℝ) :
    max 0 (τ + γ * (dualNormPenalty e M - lam)) ≤
      |τ| + |γ| * (dualNormEquivConst e * ‖M‖ + |lam|) := by
  have hCφ : 0 ≤ dualNormEquivConst e := dualNormEquivConst_nonneg e
  refine max_le (by positivity) ?_
  have hγ_term : γ * (dualNormPenalty e M - lam) ≤ |γ| * (dualNormEquivConst e * ‖M‖ + |lam|) :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left (abs_sub _ _)
      (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left
        (add_le_add ((abs_of_nonneg (dualNormPenalty_nonneg e M)).trans_le (dualNormPenalty_le e M))
          le_rfl) (abs_nonneg _))))
  linarith [le_abs_self τ]

private lemma abs_subgradBertsekas_le_stateNormSum (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (γ : ℝ)
    (state : DPFedDROState G K P) (g : Fin G) :
    |subgradBertsekasLam e γ (state.tau g) (state.MTilde g) (state.lamTilde g)| ≤
      (1 + |γ| * dualNormEquivConst e + |γ|) * stateNormSum state ∧
    ‖subgradBertsekasM e γ (state.tau g) (state.MTilde g) (state.lamTilde g)‖ ≤
      (dualNormEquivConst e * (1 + |γ| * dualNormEquivConst e + |γ|)) * stateNormSum state := by
  have hCφ : 0 ≤ dualNormEquivConst e := dualNormEquivConst_nonneg e
  obtain ⟨_, hMt, hlt, _, htau⟩ := state_components_le_stateNormSum state g
  have hdefL : subgradBertsekasLam e γ (state.tau g) (state.MTilde g) (state.lamTilde g) =
      -max 0 (state.tau g + γ * (dualNormPenalty e (state.MTilde g) - state.lamTilde g)) := rfl
  have hlam : |subgradBertsekasLam e γ (state.tau g) (state.MTilde g) (state.lamTilde g)| ≤
      (1 + |γ| * dualNormEquivConst e + |γ|) * stateNormSum state := by
    rw [hdefL, abs_neg, abs_of_nonneg (le_max_left _ _)]
    have hm := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hMt hCφ) hlt) (abs_nonneg γ)
    linarith [max_penalty_arg_le e γ (state.tau g) (state.MTilde g) (state.lamTilde g)]
  refine ⟨hlam, ?_⟩
  have hdefM : subgradBertsekasM e γ (state.tau g) (state.MTilde g) (state.lamTilde g) =
      max 0 (state.tau g + γ * (dualNormPenalty e (state.MTilde g) - state.lamTilde g)) •
        subgradDualNormPenalty e (state.MTilde g) := rfl
  have habsL : |subgradBertsekasLam e γ (state.tau g) (state.MTilde g) (state.lamTilde g)| =
      max 0 (state.tau g + γ * (dualNormPenalty e (state.MTilde g) - state.lamTilde g)) := by
    rw [hdefL, abs_neg, abs_of_nonneg (le_max_left _ _)]
  rw [hdefM, norm_smul, Real.norm_of_nonneg (le_max_left _ _), ← habsL, mul_assoc, mul_comm]
  exact mul_le_mul (norm_subgradDualNormPenalty_le e (state.MTilde g)) hlam (abs_nonneg _) hCφ

private lemma exists_step_envelope_consts (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) (κ γ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (α : Fin G → ℝ)
    (N : Fin G → ℕ) (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    (η_max ν_max : Fin G → ℝ) :
    ∃ A_env ≥ 1, ∃ B_env ≥ 0, ∃ K_noise ≥ 0,
      ∀ (η ν : Fin G → ℝ),
        (∀ g : Fin G, 0 < η g ∧ η g ≤ η_max g) →
        (∀ g : Fin G, 0 ≤ ν g ∧ ν g ≤ ν_max g) →
        ∀ (state : DPFedDROState G K P)
          (ξ : Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : Fin G → ℝ),
          stateNormSum (dpFedDROStep e r κ γ ρ η ν α N samples state ξ ζ) ≤
            A_env * stateNormSum state + B_env +
              K_noise * ∑ g : Fin G, (‖ξ g‖ + |ζ g|) := by
  let Cφ := dualNormEquivConst e; have hCφ : 0 ≤ Cφ := dualNormEquivConst_nonneg e
  let L_avg : Fin G → ℝ := fun g ↦
    (N g : ℝ)⁻¹ * ∑ n : Fin (N g), Real.sqrt 2 * ‖WithLp.toLp 2 (e (samples g n).1)‖
  have hL0 : ∀ g : Fin G, 0 ≤ L_avg g := fun g ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  let term_env : Fin G → ℝ := fun g ↦
    max (η_max g) 0 + max (ν_max g) 0 + |α g| + |r g| + L_avg g
  have hterm0 : ∀ g : Fin G, 0 ≤ term_env g := fun g ↦ by
    dsimp [term_env]; linarith [le_max_right (η_max g) 0, le_max_right (ν_max g) 0,
      abs_nonneg (α g), abs_nonneg (r g), hL0 g]
  let M_env : ℝ := 1 + ∑ g : Fin G, term_env g
  have hM1 : 1 ≤ M_env := le_add_of_nonneg_right (Finset.sum_nonneg fun g _ ↦ hterm0 g)
  have hM0 : 0 ≤ M_env := by linarith
  have hle_M : ∀ g : Fin G, term_env g ≤ M_env := fun g ↦
    (Finset.single_le_sum (fun g' _ ↦ hterm0 g') (Finset.mem_univ g)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hWα : ∑ g : Fin G, |α g| ≤ M_env :=
    (Finset.sum_le_sum fun g _ ↦ by
      dsimp [term_env]; linarith [le_max_right (η_max g) 0, le_max_right (ν_max g) 0,
        abs_nonneg (r g), hL0 g]).trans (le_add_of_nonneg_left zero_le_one)
  let B_c : ℝ := M_env * (2 * M_env + |κ|)
  let K_c : ℝ := 2 + M_env * (1 + Cφ + |γ| * Cφ ^ 2 + |γ| * Cφ + |γ| + 2 * ρ)
  let C_U : ℝ := (1 + (G : ℝ)) * M_env + 3 + |γ| * Cφ + |γ|
  let C_S : ℝ := (1 + (G : ℝ)) * M_env + 2 * (G : ℝ)
  have hBc0 : 0 ≤ B_c := by positivity
  have hKc0 : 0 ≤ K_c := by positivity
  have hCU0 : 0 ≤ C_U := by positivity
  have hCS1 : 1 ≤ C_S := by
    have hGM0 : 0 ≤ (G : ℝ) * M_env := by positivity
    have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg G; dsimp [C_S]; linarith
  have hprod0 : 0 ≤ C_U * ((G : ℝ) * K_c) := by positivity
  refine ⟨C_U * ((G : ℝ) * K_c) + C_S, by linarith, C_U * ((G : ℝ) * B_c), by positivity,
    C_U, hCU0, fun η ν hη hν state ξ ζ ↦ ?_⟩
  let next := dpFedDROStep e r κ γ ρ η ν α N samples state ξ ζ
  let S := stateNormSum state; have hS0 : 0 ≤ S := stateNormSum_nonneg state
  let U : Fin G → ℝ := fun g ↦ B_c + K_c * S + (‖ξ g‖ + |ζ g|)
  have hU0 : ∀ g : Fin G, 0 ≤ U g := fun g ↦ by dsimp [U]; positivity
  let Sum_U := ∑ g : Fin G, U g
  have hSum_U : Sum_U = (G : ℝ) * B_c + (G : ℝ) * K_c * S + ∑ g : Fin G, (‖ξ g‖ + |ζ g|) := by
    simp only [Sum_U, U, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  have hU : ∀ g : Fin G, ‖next.MTilde g‖ ≤ U g ∧ |next.lamTilde g| ≤ U g := fun g ↦ by
    obtain ⟨hM_le, hMt_le, hlt_le, hmu_le, _⟩ := state_components_le_stateNormSum state g
    obtain ⟨hbertL, hbertM⟩ := abs_subgradBertsekas_le_stateNormSum e γ state g
    have htg := hle_M g; dsimp [term_env] at htg
    have hη_M : η g ≤ M_env := (hη g).2.trans ((le_max_left _ 0).trans
      (by linarith [le_max_right (ν_max g) 0, abs_nonneg (α g), abs_nonneg (r g), hL0 g]))
    have hν_M : ν g ≤ M_env := (hν g).2.trans ((le_max_left _ 0).trans
      (by linarith [le_max_right (η_max g) 0, abs_nonneg (α g), abs_nonneg (r g), hL0 g]))
    have hL_M : L_avg g ≤ M_env := by
      linarith [le_max_right (η_max g) 0, le_max_right (ν_max g) 0, abs_nonneg (α g),
        abs_nonneg (r g)]
    have hr_M : |r g| ≤ M_env := by
      linarith [le_max_right (η_max g) 0, le_max_right (ν_max g) 0, abs_nonneg (α g), hL0 g]
    obtain ⟨hc1, hc2⟩ := inv_rho_add_inv_le hρ (hη g).1 hη_M
    refine ⟨?_, ?_⟩
    · let gM := subgradNonsmoothM e κ γ (samples g) (state.tau g) (state.MTilde g)
        (state.lamTilde g)
      have hgM : ‖gM‖ ≤ L_avg g + (Cφ + |γ| * Cφ ^ 2 + |γ| * Cφ) * S := by
        have hdef : gM = (N g : ℝ)⁻¹ • (∑ n : Fin (N g), subgradRobustLossM e κ
            (state.MTilde g) (samples g n).1 (samples g n).2 (state.lamTilde g)) +
            subgradBertsekasM e γ (state.tau g) (state.MTilde g) (state.lamTilde g) := rfl
        rw [hdef]
        refine (norm_add_le _ _).trans (add_le_add ?_ (hbertM.trans_eq (by dsimp [Cφ, S]; ring)))
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦
          norm_subgradRobustLossM_le e κ (state.MTilde g) (samples g n).1 (samples g n).2
            (state.lamTilde g))) (inv_nonneg.mpr (Nat.cast_nonneg _))
      have hsm1 : ‖ρ • (state.M - state.mu g)‖ ≤ 2 * ρ * S := by
        rw [norm_smul, Real.norm_of_nonneg hρ]
        exact (mul_le_mul_of_nonneg_left (show ‖state.M - state.mu g‖ ≤ 2 * S by
          dsimp only [S]; linarith [norm_sub_le state.M (state.mu g)]) hρ).trans_eq (by ring)
      have hsm2 : ‖(η g)⁻¹ • state.MTilde g‖ ≤ |(η g)⁻¹| * S := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hMt_le (abs_nonneg _)
      have hin : ‖-gM + ρ • (state.M - state.mu g) + (η g)⁻¹ • state.MTilde g‖ ≤
          M_env + (Cφ + |γ| * Cφ ^ 2 + |γ| * Cφ + 2 * ρ) * S + |(η g)⁻¹| * S := by
        linarith [norm_add_le (-gM + ρ • (state.M - state.mu g)) ((η g)⁻¹ • state.MTilde g),
          norm_add_le (-gM) (ρ • (state.M - state.mu g)), norm_neg gM]
      have hupd : ‖dpClientUpdateM e κ γ ρ (η g) (samples g) state.M (state.MTilde g)
          (state.lamTilde g) (state.mu g) (state.tau g)‖ ≤ B_c + K_c * S := by
        rw [dpClientUpdateM_def, norm_smul, Real.norm_eq_abs, abs_inv]; dsimp only [gM] at hin
        have hm1 : M_env * M_env ≤ B_c := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg κ]) hM0
        have hkM_le : Cφ + |γ| * Cφ ^ 2 + |γ| * Cφ + 2 * ρ ≤
            1 + Cφ + |γ| * Cφ ^ 2 + |γ| * Cφ + |γ| + 2 * ρ := by linarith [abs_nonneg γ]
        have hm2 : (M_env * (Cφ + |γ| * Cφ ^ 2 + |γ| * Cφ + 2 * ρ) + 1) * S ≤ K_c * S :=
          mul_le_mul_of_nonneg_right
            (by dsimp only [K_c]; linarith [mul_le_mul_of_nonneg_left hkM_le hM0]) hS0
        linarith [mul_le_mul_of_nonneg_left hin (inv_nonneg.mpr (abs_nonneg (ρ + (η g)⁻¹))),
          mul_le_mul_of_nonneg_right hc1 hM0, mul_le_mul_of_nonneg_right hc2 hS0,
          mul_le_mul_of_nonneg_right hc1
            (show 0 ≤ (Cφ + |γ| * Cφ ^ 2 + |γ| * Cφ + 2 * ρ) * S by positivity)]
      have htri : ‖next.MTilde g‖ ≤ ‖dpClientUpdateM e κ γ ρ (η g) (samples g) state.M
          (state.MTilde g) (state.lamTilde g) (state.mu g) (state.tau g)‖ + ‖ξ g‖ :=
        dpFedDROStep_M_tilde e r κ γ ρ η ν α N samples state ξ ζ g ▸ norm_add_le _ _
      dsimp only [U]; linarith [abs_nonneg (ζ g)]
    · have h1 : |(N g : ℝ)⁻¹ * ∑ n : Fin (N g), subgradRobustLossLam e κ (state.MTilde g)
          (samples g n).1 (samples g n).2 (state.lamTilde g)| ≤ |κ| := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        have hsum : |∑ n : Fin (N g), subgradRobustLossLam e κ (state.MTilde g)
            (samples g n).1 (samples g n).2 (state.lamTilde g)| ≤ (N g : ℝ) * |κ| :=
          (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ |κ|) fun n _ ↦ by
            have hdefL : subgradRobustLossLam e κ (state.MTilde g) (samples g n).1
                (samples g n).2 (state.lamTilde g) = if oneHotLabel (robustLossActivePair e κ
                  (state.MTilde g) (samples g n).1 (samples g n).2 (state.lamTilde g)).1 =
                  (samples g n).2 then 0 else -κ := rfl
            rw [hdefL]; split_ifs
            · exact abs_zero.trans_le (abs_nonneg κ)
            · exact (abs_neg κ).le).trans_eq (by simp))
        refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
        by_cases hN : N g = 0
        · simp [hN]
        · rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN), one_mul]
      let glam := subgradNonsmoothLam e κ γ (samples g) (state.tau g) (state.MTilde g)
        (state.lamTilde g)
      have hglam_le : |r g + glam| ≤ M_env + |κ| + (1 + |γ| * Cφ + |γ|) * S := by
        have hdefNL : glam = (N g : ℝ)⁻¹ * (∑ n : Fin (N g), subgradRobustLossLam e κ
            (state.MTilde g) (samples g n).1 (samples g n).2 (state.lamTilde g)) +
            subgradBertsekasLam e γ (state.tau g) (state.MTilde g) (state.lamTilde g) := rfl
        rw [hdefNL]; dsimp only [Cφ, S] at hbertL ⊢
        linarith [abs_add_le (r g) ((N g : ℝ)⁻¹ * (∑ n : Fin (N g), subgradRobustLossLam e κ
            (state.MTilde g) (samples g n).1 (samples g n).2 (state.lamTilde g)) +
            subgradBertsekasLam e γ (state.tau g) (state.MTilde g) (state.lamTilde g)),
          abs_add_le ((N g : ℝ)⁻¹ * ∑ n : Fin (N g), subgradRobustLossLam e κ
            (state.MTilde g) (samples g n).1 (samples g n).2 (state.lamTilde g))
            (subgradBertsekasLam e γ (state.tau g) (state.MTilde g) (state.lamTilde g))]
      have hupd : |dpClientUpdateLam e (r g) κ γ (ν g) (samples g) (state.MTilde g)
          (state.lamTilde g) (state.tau g)| ≤ B_c + K_c * S := by
        rw [dpClientUpdateLam_def]
        have hsub := abs_sub (state.lamTilde g) (ν g * (r g + glam))
        rw [abs_mul, abs_of_nonneg (hν g).1] at hsub; dsimp only [glam] at hsub hglam_le
        have hm1 : M_env * (M_env + |κ|) ≤ B_c := mul_le_mul_of_nonneg_left (by linarith) hM0
        have hkL_le : 1 + |γ| * Cφ + |γ| ≤
            1 + Cφ + |γ| * Cφ ^ 2 + |γ| * Cφ + |γ| + 2 * ρ := by
          linarith [hCφ, mul_nonneg (abs_nonneg γ) (sq_nonneg Cφ), hρ]
        have hm2 : (1 + M_env * (1 + |γ| * Cφ + |γ|)) * S ≤ K_c * S :=
          mul_le_mul_of_nonneg_right
            (by dsimp only [K_c]; linarith [mul_le_mul_of_nonneg_left hkL_le hM0]) hS0
        linarith [mul_le_mul_of_nonneg_right hν_M
            (abs_nonneg (r g + subgradNonsmoothLam e κ γ (samples g) (state.tau g)
              (state.MTilde g) (state.lamTilde g))),
          mul_le_mul_of_nonneg_left hglam_le hM0]
      have htri : |next.lamTilde g| ≤ |dpClientUpdateLam e (r g) κ γ (ν g) (samples g)
          (state.MTilde g) (state.lamTilde g) (state.tau g)| + |ζ g| :=
        dpFedDROStep_lam_tilde e r κ γ ρ η ν α N samples state ξ ζ g ▸ abs_add_le _ _
      dsimp only [U]; linarith [norm_nonneg (ξ g)]
  have hM_next : ‖next.M‖ ≤ M_env * (Sum_U + S) := by
    rw [show next.M = ∑ g : Fin G, α g • (next.MTilde g + state.mu g) from
      dpFedDROStep_M e r κ γ ρ η ν α N samples state ξ ζ]
    refine ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun g _ ↦ ?_).trans_eq
      (Finset.sum_mul _ _ _).symm)).trans (mul_le_mul_of_nonneg_right hWα
        (add_nonneg (Finset.sum_nonneg fun g _ ↦ hU0 g) hS0))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
      ((hU g).1.trans (Finset.single_le_sum (fun g' _ ↦ hU0 g') (Finset.mem_univ g)))
      (state_components_le_stateNormSum state g).2.2.2.1)) (abs_nonneg _)
  have hclients : ∑ g : Fin G,
      (‖next.MTilde g‖ + |next.lamTilde g| + ‖next.mu g‖ + |next.tau g|) ≤
      (3 + |γ| * Cφ + |γ|) * Sum_U + 2 * (G : ℝ) * S + (G : ℝ) * ‖next.M‖ := by
    calc ∑ g : Fin G, (‖next.MTilde g‖ + |next.lamTilde g| + ‖next.mu g‖ + |next.tau g|)
        ≤ ∑ g : Fin G, ((3 + |γ| * Cφ + |γ|) * U g + 2 * S + ‖next.M‖) :=
          Finset.sum_le_sum fun g _ ↦ by
            obtain ⟨hUg1, hUg2⟩ := hU g
            have hmu : ‖next.mu g‖ ≤ S + U g + ‖next.M‖ := by
              rw [show next.mu g = state.mu g + next.MTilde g - next.M from
                dpFedDROStep_mu e r κ γ ρ η ν α N samples state ξ ζ g]
              linarith [norm_sub_le (state.mu g + next.MTilde g) next.M,
                norm_add_le (state.mu g) (next.MTilde g),
                (state_components_le_stateNormSum state g).2.2.2.1]
            have htau : |next.tau g| ≤ S + (|γ| * Cφ + |γ|) * U g := by
              rw [show next.tau g = max 0 (state.tau g + γ *
                  (dualNormPenalty e (next.MTilde g) - next.lamTilde g)) from
                dpFedDROStep_tau e r κ γ ρ η ν α N samples state ξ ζ g,
                abs_of_nonneg (le_max_left _ _)]
              have hm := mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_left hUg1 hCφ) hUg2) (abs_nonneg γ)
              have htau_le := (state_components_le_stateNormSum state g).2.2.2.2
              dsimp only [Cφ] at hm ⊢
              linarith [max_penalty_arg_le e γ (state.tau g) (next.MTilde g) (next.lamTilde g)]
            linarith
      _ = (3 + |γ| * Cφ + |γ|) * Sum_U + 2 * (G : ℝ) * S + (G : ℝ) * ‖next.M‖ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Sum_U]; ring
  have hM_scaled := mul_le_mul_of_nonneg_left hM_next (show 0 ≤ 1 + (G : ℝ) by positivity)
  have htot : stateNormSum next ≤ C_U * Sum_U + C_S * S := by
    dsimp only [stateNormSum, C_U, C_S]; linarith
  exact htot.trans_eq (by rw [hSum_U]; ring)

private lemma memLp_two_stateNormSum_trace (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) (κ γ ρ : ℝ) (η ν α : Fin G → ℝ) (N : Fin G → ℕ)
    (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    {σ_M σ_lam : Fin G → ℝ} (hσM : ∀ g : Fin G, σ_M g ≠ 0)
    (hσlam : κ = 0 ∨ ∀ g : Fin G, σ_lam g ≠ 0) (k : ℕ) (hk : k ≤ T) :
    MemLp (fun ω : ConvergenceTraceSpace G K P T ↦
      stateNormSum (dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k))
      2 (traceMeasure G K P T σ_M σ_lam) := by
  let P_tr := traceMeasure G K P T σ_M σ_lam
  let st := fun ω : ConvergenceTraceSpace G K P T ↦
    dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k
  obtain ⟨hm_M, hm_g⟩ := memLp_two_dpFedDROTrace e r κ γ ρ η ν α N samples hσM hσlam k hk
  have hM_norm : MemLp (fun ω ↦ ‖(st ω).M‖) 2 P_tr := by
    simpa only [(matrixFrobeniusEquiv K P).symm.norm_map] using hm_M.norm
  refine hM_norm.add (memLp_finset_sum_two Finset.univ fun g _ ↦ ?_)
  have hMt : MemLp (fun ω ↦ ‖(st ω).MTilde g‖) 2 P_tr := by
    simpa only [(matrixFrobeniusEquiv K P).symm.norm_map] using (hm_g g).1.norm
  have hmu : MemLp (fun ω ↦ ‖(st ω).mu g‖) 2 P_tr := by
    simpa only [(matrixFrobeniusEquiv K P).symm.norm_map] using (hm_g g).2.2.1.norm
  exact (((hMt.add (hm_g g).2.1.norm).add hmu).add (hm_g g).2.2.2.norm)

/-- Uniform-in-step-size `L²` penalty-subgradient bound on `traceMeasure`: for any nonnegative
ADMM penalty `0 ≤ ρ` and upper envelopes `η_max, ν_max, σ_M_max, σ_lam_max`, there exist positive
constants `C_unif > 0` and `V_unif > 0` uniformly bounding the second moments of
`‖subgradBertsekasM‖` and `|subgradBertsekasLam|` across all step sizes `0 < η g ≤ η_max g`,
`0 ≤ ν g ≤ ν_max g`, and valid noise scales below `σ_M_max, σ_lam_max`, for all rounds `t : Fin T`
and clients `g : Fin G`. -/
theorem exists_uniform_L2_subgradBertsekas_trace (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) (κ γ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (α : Fin G → ℝ)
    (N : Fin G → ℕ) (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    (η_max ν_max σ_M_max σ_lam_max : Fin G → ℝ) :
    ∃ C_unif > 0, ∃ V_unif > 0,
      ∀ (η ν σ_M σ_lam : Fin G → ℝ),
        (∀ g : Fin G, 0 < η g ∧ η g ≤ η_max g) →
        (∀ g : Fin G, 0 ≤ ν g ∧ ν g ≤ ν_max g) →
        (∀ g : Fin G, σ_M g ≠ 0 ∧ |σ_M g| ≤ σ_M_max g) →
        ((κ = 0 ∨ ∀ g : Fin G, σ_lam g ≠ 0) ∧ ∀ g : Fin G, |σ_lam g| ≤ σ_lam_max g) →
        ∀ (t : Fin T) (g : Fin G),
          ∫ ω : ConvergenceTraceSpace G K P T,
              ‖subgradBertsekasM e γ
                ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).tau g)
                ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).MTilde g)
                ((dpFedDROTrace e r κ γ ρ η ν α N samples
                  (traceXi ω) (traceZeta ω) t.1).lamTilde g)‖ ^ 2
              ∂(traceMeasure G K P T σ_M σ_lam) ≤
            2 * C_unif ^ 2 ∧
          ∫ ω : ConvergenceTraceSpace G K P T,
              |subgradBertsekasLam e γ
                ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).tau g)
                ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).MTilde g)
                ((dpFedDROTrace e r κ γ ρ η ν α N samples
                  (traceXi ω) (traceZeta ω) t.1).lamTilde g)| ^ 2
              ∂(traceMeasure G K P T σ_M σ_lam) ≤
            V_unif ^ 2 := by
  obtain ⟨A_env, hA1, B_env, hB0, K_noise, hK0, hstep_env⟩ :=
    exists_step_envelope_consts e r κ γ hρ α N samples η_max ν_max
  let W_noise : ℝ := (G : ℝ) * ∑ g : Fin G,
    (2 * ((K * P : ℝ) * (max (σ_M_max g) 0) ^ 2) + 2 * (max (σ_lam_max g) 0) ^ 2)
  have hW0 : 0 ≤ W_noise :=
    mul_nonneg (Nat.cast_nonneg G) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  let B_sq : ℝ := 3 * (B_env ^ 2 + K_noise ^ 2 * W_noise); have hBsq0 : 0 ≤ B_sq := by positivity
  let E_max : ℝ := (T : ℝ) * (3 * A_env ^ 2) ^ T * B_sq
  have hA_sq1 : 1 ≤ 3 * A_env ^ 2 := by nlinarith
  have hE_max0 : 0 ≤ E_max := by positivity
  let Cφ := dualNormEquivConst e; have hCφ : 0 ≤ Cφ := dualNormEquivConst_nonneg e
  let K_sub : ℝ := 1 + |γ| * Cφ + |γ|
  let C_unif : ℝ := Real.sqrt (((Cφ * K_sub) ^ 2 * E_max) / 2) + 1
  let V_unif : ℝ := Real.sqrt (K_sub ^ 2 * E_max) + 1
  refine ⟨C_unif, by positivity, V_unif, by positivity,
    fun η ν σ_M σ_lam hη hν hσM hσlam t g ↦ ?_⟩
  let P_tr := traceMeasure G K P T σ_M σ_lam
  let st := fun (k : ℕ) (ω : ConvergenceTraceSpace G K P T) ↦
    dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k
  have hS_int_le : ∫ ω, (stateNormSum (st t.1 ω)) ^ 2 ∂P_tr ≤ E_max :=
    linear_rec_bound T hA_sq1 hBsq0 (fun k ↦ ∫ ω, (stateNormSum (st k ω)) ^ 2 ∂P_tr)
      (by simp [st, stateNormSum_zero]) (fun k hk ↦ by
        let k_fin : Fin T := ⟨k, hk⟩
        let Nk := fun ω : ConvergenceTraceSpace G K P T ↦
          ∑ g' : Fin G, (‖traceXi ω k_fin.1 g'‖ + |traceZeta ω k_fin.1 g'|)
        have hS_mem := memLp_two_stateNormSum_trace e r κ γ ρ η ν α N samples
          (fun g' ↦ (hσM g').1) hσlam.1 k hk.le
        have hS_next := memLp_two_stateNormSum_trace e r κ γ ρ η ν α N samples
          (fun g' ↦ (hσM g').1) hσlam.1 (k + 1) hk
        obtain ⟨hN_mem, hN_int⟩ := integral_trace_noise_sum_sq_le σ_M_max σ_lam_max σ_M σ_lam
          (fun g' ↦ (hσM g').2) hσlam.2 k_fin
        have hpt_sq : ∀ ω, (stateNormSum (st (k + 1) ω)) ^ 2 ≤
            3 * ((A_env ^ 2 * (stateNormSum (st k ω)) ^ 2 + B_env ^ 2) + K_noise ^ 2 * Nk ω ^ 2) :=
          fun ω ↦ by
            have hstep := hstep_env η ν hη hν (st k ω) (traceXi ω k_fin.1) (traceZeta ω k_fin.1)
            let a := A_env * stateNormSum (st k ω); let c := K_noise * Nk ω
            exact (pow_le_pow_left₀ (stateNormSum_nonneg _) hstep 2).trans
              ((show (a + B_env + c) ^ 2 ≤ 3 * (a ^ 2 + B_env ^ 2 + c ^ 2) by
                nlinarith [sq_nonneg (a - B_env), sq_nonneg (a - c),
                  sq_nonneg (B_env - c)]).trans_eq (by dsimp [a, c]; ring))
        have hint1 : Integrable (fun ω ↦ A_env ^ 2 * (stateNormSum (st k ω)) ^ 2) P_tr :=
          hS_mem.integrable_sq.const_mul (A_env ^ 2)
        have hint2 : Integrable (fun _ : ConvergenceTraceSpace G K P T ↦ B_env ^ 2) P_tr :=
          integrable_const (B_env ^ 2)
        have hint12 : Integrable (fun ω ↦ A_env ^ 2 * (stateNormSum (st k ω)) ^ 2 + B_env ^ 2)
            P_tr := hint1.add hint2
        have hint3 : Integrable (fun ω ↦ K_noise ^ 2 * Nk ω ^ 2) P_tr :=
          hN_mem.integrable_sq.const_mul (K_noise ^ 2)
        have hint123 : Integrable (fun ω ↦ (A_env ^ 2 * (stateNormSum (st k ω)) ^ 2 + B_env ^ 2) +
            K_noise ^ 2 * Nk ω ^ 2) P_tr := hint12.add hint3
        refine (integral_mono hS_next.integrable_sq (hint123.const_mul 3) hpt_sq).trans ?_
        rw [integral_const_mul, integral_add hint12 hint3, integral_add hint1 hint2,
          integral_const_mul, integral_const_mul]
        have hconst : ∫ _ : ConvergenceTraceSpace G K P T, B_env ^ 2 ∂P_tr = B_env ^ 2 := by
          simp [P_tr]
        rw [hconst]; dsimp only [B_sq, Nk] at hN_int ⊢
        linarith [mul_le_mul_of_nonneg_left hN_int (sq_nonneg K_noise)]) t.1 t.isLt.le
  have hS_mem := memLp_two_stateNormSum_trace e r κ γ ρ η ν α N samples
    (fun g' ↦ (hσM g').1) hσlam.1 t.1 t.isLt.le
  obtain ⟨hmem_subM, hmem_subLam⟩ := memLp_two_subgradBertsekas_trace e r κ γ ρ η ν α N samples
    (fun g' ↦ (hσM g').1) hσlam.1 t.1 t.isLt.le g
  let bM := fun ω : ConvergenceTraceSpace G K P T ↦
    subgradBertsekasM e γ ((st t.1 ω).tau g) ((st t.1 ω).MTilde g) ((st t.1 ω).lamTilde g)
  let bL := fun ω : ConvergenceTraceSpace G K P T ↦
    subgradBertsekasLam e γ ((st t.1 ω).tau g) ((st t.1 ω).MTilde g) ((st t.1 ω).lamTilde g)
  have hint_subM : Integrable (fun ω ↦ ‖bM ω‖ ^ 2) P_tr := by
    simpa only [(matrixFrobeniusEquiv K P).symm.norm_map] using hmem_subM.norm.integrable_sq
  have hint_subLam : Integrable (fun ω ↦ |bL ω| ^ 2) P_tr := by
    simpa only [sq_abs] using hmem_subLam.integrable_sq
  refine ⟨?_, ?_⟩
  · have hptM : ∀ ω, ‖bM ω‖ ^ 2 ≤ (Cφ * K_sub) ^ 2 * (stateNormSum (st t.1 ω)) ^ 2 := fun ω ↦
      (pow_le_pow_left₀ (norm_nonneg _)
        (abs_subgradBertsekas_le_stateNormSum e γ (st t.1 ω) g).2 2).trans_eq
        (by dsimp [Cφ, K_sub]; ring)
    refine ((integral_mono hint_subM (hS_mem.integrable_sq.const_mul _) hptM).trans
      ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hS_int_le (sq_nonneg _)))).trans
      (by dsimp only [C_unif]; nlinarith [Real.sq_sqrt (show 0 ≤ ((Cφ * K_sub) ^ 2 * E_max) / 2 by
        positivity), Real.sqrt_nonneg (((Cφ * K_sub) ^ 2 * E_max) / 2)])
  · have hptLam : ∀ ω, |bL ω| ^ 2 ≤ K_sub ^ 2 * (stateNormSum (st t.1 ω)) ^ 2 := fun ω ↦
      (pow_le_pow_left₀ (abs_nonneg _)
        (abs_subgradBertsekas_le_stateNormSum e γ (st t.1 ω) g).1 2).trans_eq
        (by dsimp [Cφ, K_sub]; ring)
    refine ((integral_mono hint_subLam (hS_mem.integrable_sq.const_mul _) hptLam).trans
      ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hS_int_le (sq_nonneg _)))).trans
      (by dsimp only [V_unif]; nlinarith [Real.sq_sqrt (show 0 ≤ K_sub ^ 2 * E_max by positivity),
        Real.sqrt_nonneg (K_sub ^ 2 * E_max)])

/-- Uniform-in-step-size pointwise penalty-subgradient bound on `RademacherTraceSpace`: for any
nonnegative ADMM penalty `0 ≤ ρ` and upper envelopes `η_max, ν_max, σ_M_max, σ_lam_max`, there
exist positive constants `C_rad > 0` and `V_rad > 0` uniformly bounding `‖subgradBertsekasM‖ ≤
√2 * C_rad` and `|subgradBertsekasLam| ≤ V_rad` across all step sizes `0 < η g ≤ η_max g`,
`0 ≤ ν g ≤ ν_max g`, noise scales `|σ_M g| ≤ σ_M_max g`, `|σ_lam g| ≤ σ_lam_max g`, realizations
`ω : RademacherTraceSpace G K P T`, rounds `t : Fin T`, and clients `g : Fin G`. -/
theorem exists_uniform_pointwise_subgradBertsekas_rademacher (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) (κ γ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (α : Fin G → ℝ)
    (N : Fin G → ℕ) (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    (η_max ν_max σ_M_max σ_lam_max : Fin G → ℝ) :
    ∃ C_rad > 0, ∃ V_rad > 0,
      ∀ (η ν σ_M σ_lam : Fin G → ℝ),
        (∀ g : Fin G, 0 < η g ∧ η g ≤ η_max g) →
        (∀ g : Fin G, 0 ≤ ν g ∧ ν g ≤ ν_max g) →
        (∀ g : Fin G, |σ_M g| ≤ σ_M_max g) →
        (∀ g : Fin G, |σ_lam g| ≤ σ_lam_max g) →
        ∀ (ω : RademacherTraceSpace G K P T) (t : Fin T) (g : Fin G),
          ‖subgradBertsekasM e γ
            ((dpFedDROTrace e r κ γ ρ η ν α N samples
              (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) t.1).tau g)
            ((dpFedDROTrace e r κ γ ρ η ν α N samples
              (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) t.1).MTilde g)
            ((dpFedDROTrace e r κ γ ρ η ν α N samples
              (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) t.1).lamTilde g)‖ ≤
            Real.sqrt 2 * C_rad ∧
          |subgradBertsekasLam e γ
            ((dpFedDROTrace e r κ γ ρ η ν α N samples
              (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) t.1).tau g)
            ((dpFedDROTrace e r κ γ ρ η ν α N samples
              (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) t.1).MTilde g)
            ((dpFedDROTrace e r κ γ ρ η ν α N samples
              (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) t.1).lamTilde g)| ≤
            V_rad := by
  obtain ⟨A_env, hA1, B_env, hB0, K_noise, hK0, hstep_env⟩ :=
    exists_step_envelope_consts e r κ γ hρ α N samples η_max ν_max
  let M_rad : ℝ := ∑ g : Fin G, (Real.sqrt (K * P : ℝ) * max (σ_M_max g) 0 + max (σ_lam_max g) 0)
  have hMrad0 : 0 ≤ M_rad := Finset.sum_nonneg fun _ _ ↦ by positivity
  let R_max : ℝ := (T : ℝ) * A_env ^ T * (B_env + K_noise * M_rad)
  have hR_max0 : 0 ≤ R_max := by positivity
  let Cφ := dualNormEquivConst e; have hCφ : 0 ≤ Cφ := dualNormEquivConst_nonneg e
  let K_sub : ℝ := 1 + |γ| * Cφ + |γ|; have hKsub : 0 ≤ K_sub := by positivity
  let C_rad : ℝ := (Cφ * K_sub * R_max) / Real.sqrt 2 + 1; let V_rad : ℝ := K_sub * R_max + 1
  refine ⟨C_rad, by positivity, V_rad, by positivity,
    fun η ν σ_M σ_lam hη hν hσM hσlam ω t g ↦ ?_⟩
  let st_rad := fun k : ℕ ↦
    dpFedDROTrace e r κ γ ρ η ν α N samples (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) k
  have hS_le : stateNormSum (st_rad t.1) ≤ R_max :=
    linear_rec_bound T hA1 (by positivity) (fun k ↦ stateNormSum (st_rad k))
      (by simp [st_rad, stateNormSum_zero]) (fun k hk ↦ by
        let k_fin : Fin T := ⟨k, hk⟩
        have hnoise_le :
            ∑ g' : Fin G, (‖rademacherXi σ_M ω k_fin.1 g'‖ + |rademacherZeta σ_lam ω k_fin.1 g'|) ≤
              M_rad := Finset.sum_le_sum fun g' _ ↦ add_le_add
          (by rw [← Real.sqrt_sq (norm_nonneg _), norm_rademacherXi_sq σ_M ω k_fin g',
                Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
              exact mul_le_mul_of_nonneg_left ((hσM g').trans (le_max_left _ _)) (by positivity))
          (by rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, rademacherZeta_sq σ_lam ω k_fin g',
                Real.sqrt_sq_eq_abs]
              exact (hσlam g').trans (le_max_left _ _))
        have hstep := hstep_env η ν hη hν (st_rad k)
          (rademacherXi σ_M ω k_fin.1) (rademacherZeta σ_lam ω k_fin.1)
        have hnoise := mul_le_mul_of_nonneg_left hnoise_le hK0
        change stateNormSum (dpFedDROStep e r κ γ ρ η ν α N samples (st_rad k)
          (rademacherXi σ_M ω k_fin.1) (rademacherZeta σ_lam ω k_fin.1)) ≤
          A_env * stateNormSum (st_rad k) + (B_env + K_noise * M_rad)
        linarith) t.1 t.isLt.le
  obtain ⟨hbdLam, hbdM⟩ := abs_subgradBertsekas_le_stateNormSum e γ (st_rad t.1) g
  refine ⟨?_, (hbdLam.trans (mul_le_mul_of_nonneg_left hS_le hKsub)).trans
    (by dsimp only [V_rad]; linarith)⟩
  have h1 := hbdM.trans (mul_le_mul_of_nonneg_left hS_le (mul_nonneg hCφ hKsub))
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hcancel : Real.sqrt 2 * ((Cφ * K_sub * R_max) / Real.sqrt 2) = (Cφ * K_sub) * R_max := by
    field_simp [hs2.ne']
  exact h1.trans (by dsimp only [C_rad]; linarith)

end Papers.arxiv_2610_13631

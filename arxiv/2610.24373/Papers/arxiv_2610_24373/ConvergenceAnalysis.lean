module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Farzin, Yuen-Man Pun, Philipp
   Braun, Iman Shames, "Spherical-Design Oracles for Zeroth-Order Optimisation: Deterministic,
   Variance-Free Gradient Estimation", arXiv:2610.24373v1, https://arxiv.org/abs/2610.24373v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24373.DesignOracles
public import Papers.arxiv_2610_24373.ISSBase

/-!
# Convergence Analysis of Design-Oracle Methods via Input-to-State Stability

Formalization of Section 4 of `arXiv:2610.24373v1`:
1. Gradient-descent map `gdMap`, `zoGDSeq`, and perturbed-trajectory reduction (`eq:gd-map`,
   `eq:perturbed-gd`).
2. Structured-objective ISS transfer (`thm:structured`) for `designOracle`, `higherOrderOracle`,
   sublevel regions, and `O(d)` query complexity (`t ∈ {2, 3}`).
3. Momentum methods (`rem:momentum`, Remark 3): `heavyBallMap`, `zoHeavyBallMap`, `nesterovMap`,
   `zoNesterovMap`, and ISS transfer theorems.
-/

public section

noncomputable section

open Filter Metric Set TauCeti
open scoped ContDiff NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_24373

/-! ### 1. First-Order Gradient-Descent Map and Zeroth-Order Trajectories -/

section GDAndZOTrajectory

private lemma continuous_gradient_of_contDiff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (gradient f) := by
  have heq : gradient f = fun x ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f x) := by
    funext x
    have hdiff := (hf.differentiable (by norm_num)) x
    rw [(hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt).fderiv,
      LinearIsometryEquiv.symm_apply_apply]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
    (hf.continuous_fderiv (by norm_num))

/-- First-order gradient-descent update map `w(x) = x - η ∇f(x)`. -/
def gdMap {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := x - η • gradient f x

theorem gdMap_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) :
    gdMap f η = fun x ↦ x - η • gradient f x := by rfl

@[simp]
theorem gdMap_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : gdMap f η x = x - η • gradient f x := by rfl

/-- Fixed-point characterization `gdMap f η z = z ↔ ∇f(z) = 0` for `η ≠ 0`. -/
theorem gdMap_eq_self_iff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) {η : ℝ} (hη : η ≠ 0)
    (z : EuclideanSpace ℝ (Fin d)) : gdMap f η z = z ↔ gradient f z = 0 := by
  rw [gdMap_apply, sub_eq_self, smul_eq_zero, or_iff_right hη]

/-- Continuity of `gdMap f η` at `z` when `f ∈ C²`. -/
theorem continuousAt_gdMap {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (η : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ContinuousAt (gdMap f η) z :=
  (continuous_id.sub ((continuous_gradient_of_contDiff hf).const_smul η)).continuousAt

/-- Zeroth-order gradient-descent sequence `x_{k+1} = x_k - η g(x_k)`. -/
def zoGDSeq {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d) :=
  fun k ↦ (fun x ↦ x - η • g x)^[k] x₀

theorem zoGDSeq_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    zoGDSeq g η x₀ = fun k ↦ (fun x ↦ x - η • g x)^[k] x₀ := by rfl

@[simp]
theorem zoGDSeq_zero {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : zoGDSeq g η x₀ 0 = x₀ := by rfl

@[simp]
theorem zoGDSeq_succ {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    zoGDSeq g η x₀ (k + 1) = zoGDSeq g η x₀ k - η • g (zoGDSeq g η x₀ k) := by
  rw [zoGDSeq_def]; exact Function.iterate_succ_apply' (fun x ↦ x - η • g x) k x₀

/-- Reduction of `x_{k+1} = x_k - η oracle(x_k)` remaining in `S` to an additively perturbed
trajectory `perturbedTraj (gdMap f η) x₀ q`. -/
theorem zoGDSeq_eq_perturbedTraj_of_mem {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)} {η b : ℝ}
    (hη : 0 ≤ η) (hb : 0 ≤ b) (hbias : ∀ x ∈ S, ‖oracle x - gradient f x‖ ≤ b)
    (hstay : ∀ q : ℕ → EuclideanSpace ℝ (Fin d),
      (∀ j, ‖q j‖ ≤ η * b) → ∀ k : ℕ, perturbedTraj (gdMap f η) x₀ q k ∈ S) :
    ∃ q : ℕ → EuclideanSpace ℝ (Fin d), (∀ j, ‖q j‖ ≤ η * b) ∧
      (∀ k : ℕ, zoGDSeq oracle η x₀ k = perturbedTraj (gdMap f η) x₀ q k) ∧
      (∀ k : ℕ, zoGDSeq oracle η x₀ k ∈ S) ∧ (∀ k : ℕ, q k = -(η • (oracle
        (zoGDSeq oracle η x₀ k) - gradient f (zoGDSeq oracle η x₀ k)))) := by
  let pert : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ -(η • (oracle x - gradient f x))
  have hstep_eq : (fun x ↦ gdMap f η x + pert x) = fun x ↦ x - η • oracle x := by
    ext x i; simp only [gdMap_apply, pert, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul]; ring
  have hpert_le : ∀ x ∈ S, ‖pert x‖ ≤ η * b := fun x hx ↦ by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left (hbias x hx) hη
  obtain ⟨q, hq_le, heq, hmem, hq_eq⟩ :=
    iterate_add_eq_perturbedTraj_of_mem (mul_nonneg hη hb) hpert_le hstay
  exact ⟨q, hq_le, fun k ↦ by simpa only [zoGDSeq_def, hstep_eq] using heq k,
    fun k ↦ by simpa only [zoGDSeq_def, hstep_eq] using hmem k,
    fun k ↦ by simpa only [zoGDSeq_def, hstep_eq, pert] using hq_eq k⟩

/-- For continuous `f` and `0 < Δ₀`, there exists `R' > 0` with
`Metric.closedBall zEq R' ⊆ sublevelSet f zEq Δ₀`. -/
theorem exists_closedBall_subset_sublevelSet_of_continuous {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (zEq : EuclideanSpace ℝ (Fin d)) {Δ₀ : ℝ} (hΔ : 0 < Δ₀) :
    ∃ R' > (0 : ℝ), Metric.closedBall zEq R' ⊆ sublevelSet f zEq Δ₀ := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | f y < f zEq + Δ₀} := isOpen_Iio.preimage hf
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.isOpen_iff.mp hopen zEq (by change f zEq < f zEq + Δ₀; linarith)
  exact ⟨δ / 2, half_pos hδ_pos, fun y hy ↦ mem_sublevelSet_iff.mpr
    (hball (Metric.closedBall_subset_ball (half_lt_self hδ_pos) hy)).le⟩

end GDAndZOTrajectory

/-! ### 2. Shared Perturbed-Trajectory ISS Transfer & Theorem 6 -/

section StructuredConvergence

private lemma tendsto_classK_pow_zero {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) {m : ℕ} (hm : 1 ≤ m)
    {C μMax : ℝ} (hC : 0 ≤ C) (hμMax : 0 < μMax) {b : ℝ → ℝ}
    (hb_nn : ∀ μ ∈ Set.Ioo (0 : ℝ) μMax, 0 ≤ b μ)
    (hb_le : ∀ μ ∈ Set.Ioo (0 : ℝ) μMax, b μ ≤ C * μ ^ m) :
    Filter.Tendsto (fun μ ↦ γ (b μ)) (𝓝[>] 0) (𝓝 0) := by
  have hlim_pow : Filter.Tendsto (fun μ : ℝ ↦ C * μ ^ m) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun μ : ℝ ↦ C * μ ^ m) := by fun_prop
    simpa [zero_pow (by omega : m ≠ 0)] using
      (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
  have hlim_γ : Filter.Tendsto (fun μ ↦ γ (C * μ ^ m)) (𝓝[>] 0) (𝓝 0) :=
    (by simpa [hγ.map_zero] using (hγ.continuousOn 0 le_rfl).tendsto :
      Filter.Tendsto γ (𝓝[≥] 0) (𝓝 0)).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_pow
        (eventually_nhdsWithin_of_forall fun μ hμ ↦ mul_nonneg hC (pow_nonneg hμ.le m)))
  have hIoo : Set.Ioo (0 : ℝ) μMax ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT hμMax
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_γ
    (by filter_upwards [hIoo] with μ hμ; exact hγ.nonneg (hb_nn μ hμ))
    (by
      filter_upwards [hIoo] with μ hμ
      exact hγ.monotoneOn (hb_nn μ hμ) (mul_nonneg hC (pow_nonneg hμ.1.le m)) (hb_le μ hμ))

private lemma derivBound_le_of_mem_smoothRegion {d p j : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xRef zWitness : EuclideanSpace ℝ (Fin d)}
    {Δ₀ r₁ r₂ : ℝ} (hz : zWitness ∈ smoothRegion f xRef Δ₀ r₁) (hle : r₁ ≤ r₂)
    (hfin : HasFiniteDerivBounds f xRef Δ₀ r₂ p) (hj₂ : 2 ≤ j) (hjp : j ≤ p) :
    derivBound f xRef Δ₀ r₁ j ≤ derivBound f xRef Δ₀ r₂ j := by
  rw [derivBound_def, derivBound_def]
  exact csSup_le_csSup (hasFiniteDerivBounds_iff.mp hfin j hj₂ hjp)
    ⟨‖iteratedFDeriv ℝ j f zWitness‖, zWitness, hz, rfl⟩
    (Set.image_mono (smoothRegion_mono_radius hle))

private lemma iss_pert_of_transfer_core {F : Type*} [NormedAddCommGroup F]
    {w : F → F} {zoW : ℝ → F → F} {zEq : F} {R η μMax bMax rBar qBar : ℝ}
    {β : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} (b : ℝ → ℝ) (m : ℕ) (hm : 1 ≤ m) (hη : 0 < η)
    (hγ : ODE.IsClassK γ) (hqBar_pos : 0 < qBar)
    (hpert : ∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ q : ℕ → F, (∀ j, ‖q j‖ ≤ qBar) → ∀ k : ℕ,
      perturbedTraj w z₀ q k ∈ Metric.closedBall zEq R ∧ ‖perturbedTraj w z₀ q k - zEq‖ ≤
        β ‖z₀ - zEq‖ (k : ℝ) + γ (Dynamics.disturbanceSup q (k + 1)))
    (hμMax : 0 < μMax) (hbMax_nn : 0 ≤ bMax) (hb_nn : ∀ μ ∈ Set.Ioo (0 : ℝ) μMax, 0 ≤ b μ)
    (hb_le : ∀ μ ∈ Set.Ioo (0 : ℝ) μMax, b μ ≤ μ ^ m * bMax)
    (hpert_bd : ∀ μ ∈ Set.Ioo (0 : ℝ) μMax, ∀ p ∈ Metric.closedBall zEq R,
      ‖zoW μ p - w p‖ ≤ η * b μ) :
    ∃ μBar > (0 : ℝ), μBar ≤ μMax ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
        (zoW μ)^[k] z₀ ∈ Metric.closedBall zEq R ∧
        ‖(zoW μ)^[k] z₀ - zEq‖ ≤ β ‖z₀ - zEq‖ (k : ℝ) + γ (η * b μ)) ∧
      Filter.Tendsto (fun μ ↦ γ (η * b μ)) (𝓝[>] 0) (𝓝 0) := by
  let μBar : ℝ := min (min μMax 1) (qBar / (η * bMax + 1))
  have hμBar_pos : 0 < μBar :=
    lt_min (lt_min hμMax zero_lt_one) (div_pos hqBar_pos (by positivity))
  have hμBar_le : μBar ≤ μMax := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨μBar, hμBar_pos, hμBar_le, fun μ hμ z₀ hz₀ ↦ ?_, ?_⟩
  · have hμ_max : μ ∈ Set.Ioo (0 : ℝ) μMax := ⟨hμ.1, hμ.2.trans_le hμBar_le⟩
    have hμ_pow : μ ^ m ≤ μ := by
      simpa using pow_le_pow_of_le_one hμ.1.le
        (hμ.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))) hm
    have hηb_nn : 0 ≤ η * b μ := mul_nonneg hη.le (hb_nn μ hμ_max)
    have hηb_le_qBar : η * b μ ≤ qBar := calc
      η * b μ ≤ (η * bMax) * μ ^ m :=
        (mul_le_mul_of_nonneg_left (hb_le μ hμ_max) hη.le).trans_eq (by ring)
      _ ≤ (η * bMax) * μ := mul_le_mul_of_nonneg_left hμ_pow (mul_nonneg hη.le hbMax_nn)
      _ ≤ (η * bMax + 1) * (qBar / (η * bMax + 1)) :=
        mul_le_mul (by linarith) (hμ.2.le.trans (min_le_right _ _)) hμ.1.le (by positivity)
      _ = qBar := by field_simp [show η * bMax + 1 ≠ 0 by positivity]
    obtain ⟨q, hq_le, htraj_eq, htraj_mem, _⟩ := iterate_add_eq_perturbedTraj_of_mem hηb_nn
      (hpert_bd μ hμ_max) fun q hq k ↦ (hpert z₀ hz₀ q (fun j ↦ (hq j).trans hηb_le_qBar) k).1
    have hstep_eq : (fun z ↦ w z + (zoW μ z - w z)) = zoW μ :=
      funext fun z ↦ (add_comm _ _).trans (sub_add_cancel _ _)
    intro k; refine ⟨by simpa only [hstep_eq] using htraj_mem k, ?_⟩
    have hbd := (hpert z₀ hz₀ q (fun j ↦ (hq_le j).trans hηb_le_qBar) k).2
    rw [← htraj_eq k, hstep_eq] at hbd
    have hγ_le := hγ.monotoneOn (Dynamics.disturbanceSup_nonneg q (k + 1)) hηb_nn
      (Dynamics.disturbanceSup_le q hηb_nn fun j _ ↦ hq_le j)
    linarith
  · exact tendsto_classK_pow_zero hγ hm (mul_nonneg hη.le hbMax_nn) hμMax
      (fun μ hμ ↦ mul_nonneg hη.le (hb_nn μ hμ))
      fun μ hμ ↦ (mul_le_mul_of_nonneg_left (hb_le μ hμ) hη.le).trans_eq (by ring)

private lemma iss_general_of_pert_aux {F : Type*} [NormedAddCommGroup F] [ProperSpace F]
    {w : F → F} {zoW : ℝ → F → F} {zEq : F} {R η μMax bMax : ℝ} {V : F → ℝ}
    {α₁ α₂ α₃ : ℝ → ℝ} (b : ℝ → ℝ) (m : ℕ) (hm : 1 ≤ m) (hη : 0 < η)
    (hw_eq : w zEq = zEq) (hw_cont : ContinuousAt w zEq)
    (hV : HasLocalLyapunovCert w zEq R V α₁ α₂ α₃) (hV_lip : LocallyLipschitz V)
    (hμMax : 0 < μMax) (hbMax_nn : 0 ≤ bMax) (hb_nn : ∀ μ ∈ Set.Ioo (0 : ℝ) μMax, 0 ≤ b μ)
    (hb_le : ∀ μ ∈ Set.Ioo (0 : ℝ) μMax, b μ ≤ μ ^ m * bMax)
    (hpert_bd : ∀ μ ∈ Set.Ioo (0 : ℝ) μMax, ∀ p ∈ Metric.closedBall zEq R,
      ‖zoW μ p - w p‖ ≤ η * b μ) :
    ∃ μBar > (0 : ℝ), ∃ rBar > (0 : ℝ), ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      μBar ≤ μMax ∧ rBar ≤ R ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      (∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
        w^[k] z₀ ∈ Metric.closedBall zEq R ∧ ‖w^[k] z₀ - zEq‖ ≤ β ‖z₀ - zEq‖ (k : ℝ)) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
        (zoW μ)^[k] z₀ ∈ Metric.closedBall zEq R ∧
        ‖(zoW μ)^[k] z₀ - zEq‖ ≤ β ‖z₀ - zEq‖ (k : ℝ) + γ (η * b μ)) ∧
      Filter.Tendsto (fun μ ↦ γ (η * b μ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨rBar, hrBar_pos, qBar, hqBar_pos, β, γ, hrBar_le, hβ, hγ, hunp, hpert⟩ :=
    prop_iss_transfer_general hw_eq hw_cont hV hV_lip
  obtain ⟨μBar, hμBar_pos, hμBar_le, hpert', hlim⟩ := iss_pert_of_transfer_core b m hm hη hγ
    hqBar_pos hpert hμMax hbMax_nn hb_nn hb_le hpert_bd
  exact ⟨μBar, hμBar_pos, rBar, hrBar_pos, β, γ, hμBar_le, hrBar_le, hβ, hγ, hunp, hpert', hlim⟩

private lemma iss_exponential_of_pert_aux {F : Type*} [NormedAddCommGroup F] [ProperSpace F]
    {w : F → F} {zoW : ℝ → F → F} {zEq : F} {R η c₁ c₂ c μMax bMax : ℝ} {V : F → ℝ}
    (b : ℝ → ℝ) (m : ℕ) (hm : 1 ≤ m) (hη : 0 < η)
    (hw_eq : w zEq = zEq) (hw_cont : ContinuousAt w zEq)
    (hV : HasLocalQuadLyapunovCert w zEq R V c₁ c₂ c) (hV_lip : LocallyLipschitz V)
    (hμMax : 0 < μMax) (hbMax_nn : 0 ≤ bMax) (hb_nn : ∀ μ ∈ Set.Ioo (0 : ℝ) μMax, 0 ≤ b μ)
    (hb_le : ∀ μ ∈ Set.Ioo (0 : ℝ) μMax, b μ ≤ μ ^ m * bMax)
    (hpert_bd : ∀ μ ∈ Set.Ioo (0 : ℝ) μMax, ∀ p ∈ Metric.closedBall zEq R,
      ‖zoW μ p - w p‖ ≤ η * b μ) :
    ∃ μBar > (0 : ℝ), ∃ rBar > (0 : ℝ), ∃ γ : ℝ → ℝ,
      μBar ≤ μMax ∧ rBar ≤ R ∧ ODE.IsClassKL (expDecayKL c₁ c₂ c) ∧ ODE.IsClassK γ ∧
      (∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ, w^[k] z₀ ∈ Metric.closedBall zEq R ∧
        ‖w^[k] z₀ - zEq‖ ≤ expDecayKL c₁ c₂ c ‖z₀ - zEq‖ (k : ℝ)) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
        (zoW μ)^[k] z₀ ∈ Metric.closedBall zEq R ∧
        ‖(zoW μ)^[k] z₀ - zEq‖ ≤ expDecayKL c₁ c₂ c ‖z₀ - zEq‖ (k : ℝ) + γ (η * b μ)) ∧
      Filter.Tendsto (fun μ ↦ γ (η * b μ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨rBar, hrBar_pos, qBar, hqBar_pos, γ, hrBar_le, hγ, hunp, hpert⟩ :=
    prop_iss_transfer_exponential hw_eq hw_cont hV hV_lip
  have hKL := isClassKL_expDecayKL hV.pos_c₁ hV.pos_c₂ hV.pos_c hV.c_lt_one
  obtain ⟨μBar, hμBar_pos, hμBar_le, hpert', hlim⟩ := iss_pert_of_transfer_core b m hm hη hγ
    hqBar_pos hpert hμMax hbMax_nn hb_nn hb_le hpert_bd
  exact ⟨μBar, hμBar_pos, rBar, hrBar_pos, γ, hμBar_le, hrBar_le, hKL, hγ, hunp, hpert', hlim⟩

private lemma designOracle_bias_bound_on_region {d N t p : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xRef zEq : EuclideanSpace ℝ (Fin d)}
    {u : Fin N → EuclideanSpace ℝ (Fin d)} {Δ₀ rReg μMax : ℝ}
    (hp : 3 ≤ p) (hf : ContDiff ℝ p f) (ht : 2 ≤ t) (hu : IsSphericalDesignVec t u)
    (hzEq : zEq ∈ smoothRegion f xRef Δ₀ rReg)
    (hfin : HasFiniteDerivBounds f xRef Δ₀ (rReg + μMax) p) :
    let b : ℝ → ℝ := fun μ ↦ ((d : ℝ) / 6) * μ ^ 2 * derivBound f xRef Δ₀ (rReg + μ) 3
    let bMax : ℝ := ((d : ℝ) / 6) * derivBound f xRef Δ₀ (rReg + μMax) 3
    0 ≤ bMax ∧ (∀ μ ∈ Set.Ioo (0 : ℝ) μMax, 0 ≤ b μ) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μMax, b μ ≤ μ ^ 2 * bMax) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μMax, ∀ x ∈ smoothRegion f xRef Δ₀ rReg,
        ‖designOracle u f μ x - gradient f x‖ ≤ b μ) := by
  intro b bMax
  refine ⟨mul_nonneg (by positivity) (derivBound_nonneg _ _ _ _ _),
    fun μ _ ↦ mul_nonneg (mul_nonneg (by positivity) (sq_nonneg μ))
      (derivBound_nonneg _ _ _ _ _),
    fun μ hμ ↦ ?_, fun μ hμ x hx ↦ lem_bias_i_of_region hf hp hu ht hμ.1 hx
      (hfin.mono_radius (by linarith [hμ.2]))⟩
  have hM : derivBound f xRef Δ₀ (rReg + μ) 3 ≤ derivBound f xRef Δ₀ (rReg + μMax) 3 :=
    derivBound_le_of_mem_smoothRegion (smoothRegion_mono_radius (by linarith [hμ.1]) hzEq)
      (by linarith [hμ.2]) hfin (by norm_num) hp
  exact (mul_le_mul_of_nonneg_left hM (by positivity)).trans_eq (by dsimp only [bMax]; ring)

private lemma hoOracle_bias_bound_on_region {d N t R_st p : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xRef zEq : EuclideanSpace ℝ (Fin d)}
    {u : Fin N → EuclideanSpace ℝ (Fin d)} {ρ c : Fin R_st → ℝ}
    (inv : Equiv.Perm (Fin R_st)) {Δ₀ rReg μMax ρMax : ℝ}
    (hp : 3 ≤ p) (hf : ContDiff ℝ p f) (ht : 2 ≤ t) (hu : IsSphericalDesignVec t u)
    (hρ_neg : ∀ r : Fin R_st, ρ (inv r) = -ρ r) (hc_neg : ∀ r : Fin R_st, c (inv r) = -c r)
    (hord₁ : ∑ r : Fin R_st, c r * ρ r = 1)
    (hord_odd : ∀ k : ℕ, Odd k → 3 ≤ k → k ≤ p - 1 → ∑ r : Fin R_st, c r * ρ r ^ k = 0)
    (hρMax : 0 ≤ ρMax) (hρ_bound : ∀ r : Fin R_st, |ρ r| ≤ ρMax)
    (hzEq : zEq ∈ smoothRegion f xRef Δ₀ rReg)
    (hfin : HasFiniteDerivBounds f xRef Δ₀ (rReg + μMax * ρMax) p) :
    let κ_p := ((d : ℝ) / (Nat.factorial p : ℝ)) * ∑ r : Fin R_st, |c r| * |ρ r| ^ p
    let b : ℝ → ℝ := fun μ ↦ κ_p * μ ^ (p - 1) * derivBound f xRef Δ₀ (rReg + μ * ρMax) p
    let bMax : ℝ := κ_p * derivBound f xRef Δ₀ (rReg + μMax * ρMax) p
    0 ≤ bMax ∧ (∀ μ ∈ Set.Ioo (0 : ℝ) μMax, 0 ≤ b μ) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μMax, b μ ≤ μ ^ (p - 1) * bMax) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μMax, ∀ x ∈ smoothRegion f xRef Δ₀ rReg,
        ‖higherOrderOracle u ρ c f μ x - gradient f x‖ ≤ b μ) := by
  intro κ_p b bMax
  have hκ_nn : 0 ≤ κ_p := by dsimp only [κ_p]; positivity
  refine ⟨mul_nonneg hκ_nn (derivBound_nonneg _ _ _ _ _),
    fun μ hμ ↦ mul_nonneg (mul_nonneg hκ_nn (pow_nonneg hμ.1.le _))
      (derivBound_nonneg _ _ _ _ _),
    fun μ hμ ↦ ?_, fun μ hμ x hx ↦
      thm_ho_bias_of_region hf (by omega) hu ht inv hρ_neg hc_neg hord₁ hord_odd hμ.1 hρ_bound hx
        (hfin.mono_radius (add_le_add_right (mul_le_mul_of_nonneg_right hμ.2.le hρMax) _))⟩
  have hM : derivBound f xRef Δ₀ (rReg + μ * ρMax) p ≤
      derivBound f xRef Δ₀ (rReg + μMax * ρMax) p :=
    derivBound_le_of_mem_smoothRegion (smoothRegion_mono_radius (by nlinarith [hμ.1]) hzEq)
      (add_le_add_right (mul_le_mul_of_nonneg_right hμ.2.le hρMax) _) hfin (by omega) le_rfl
  exact (mul_le_mul_of_nonneg_left hM (mul_nonneg hκ_nn (pow_nonneg hμ.1.le _))).trans_eq
    (by dsimp only [bMax]; ring)

private lemma ho_iss_general_of_map {d N t R_st p : ℕ} {F : Type*}
    [NormedAddCommGroup F] [ProperSpace F] (w : F → F) (zoW : ℝ → F → F) (zEq : F)
    (probe : F → EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xRef : EuclideanSpace ℝ (Fin d)} {V : F → ℝ} {α₁ α₂ α₃ : ℝ → ℝ}
    {u : Fin N → EuclideanSpace ℝ (Fin d)} {ρ c : Fin R_st → ℝ} (inv : Equiv.Perm (Fin R_st))
    {L η R Δ₀ rReg μMax ρMax : ℝ} (hp : 3 ≤ p) (hf : IsSmoothObjective p L f) (hη : 0 < η)
    (hw_eq : w zEq = zEq) (hw_cont : ContinuousAt w zEq)
    (hV : HasLocalLyapunovCert w zEq R V α₁ α₂ α₃) (hV_lip : LocallyLipschitz V)
    (ht : 2 ≤ t) (hu : IsSphericalDesignVec t u) (hρ_neg : ∀ r : Fin R_st, ρ (inv r) = -ρ r)
    (hc_neg : ∀ r : Fin R_st, c (inv r) = -c r) (hord₁ : ∑ r : Fin R_st, c r * ρ r = 1)
    (hord_odd : ∀ k : ℕ, Odd k → 3 ≤ k → k ≤ p - 1 → ∑ r : Fin R_st, c r * ρ r ^ k = 0)
    (hρMax : 0 ≤ ρMax) (hρ_bound : ∀ r : Fin R_st, |ρ r| ≤ ρMax) (hμMax : 0 < μMax)
    (hzRef : probe zEq ∈ smoothRegion f xRef Δ₀ rReg)
    (hprobe : ∀ q ∈ Metric.closedBall zEq R, probe q ∈ smoothRegion f xRef Δ₀ rReg)
    (hdiff : ∀ μ q, ‖zoW μ q - w q‖ =
      η * ‖higherOrderOracle u ρ c f μ (probe q) - gradient f (probe q)‖)
    (hfin : HasFiniteDerivBounds f xRef Δ₀ (rReg + μMax * ρMax) p) :
    let κ_p := ((d : ℝ) / (Nat.factorial p : ℝ)) * ∑ r : Fin R_st, |c r| * |ρ r| ^ p
    ∃ μBar > (0 : ℝ), ∃ rBar > (0 : ℝ), ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      μBar ≤ μMax ∧ rBar ≤ R ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      (∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
        w^[k] z₀ ∈ Metric.closedBall zEq R ∧ ‖w^[k] z₀ - zEq‖ ≤ β ‖z₀ - zEq‖ (k : ℝ)) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ z₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
        (zoW μ)^[k] z₀ ∈ Metric.closedBall zEq R ∧ ‖(zoW μ)^[k] z₀ - zEq‖ ≤ β ‖z₀ - zEq‖ (k : ℝ) +
          γ (η * (κ_p * μ ^ (p - 1) * derivBound f xRef Δ₀ (rReg + μ * ρMax) p))) ∧
      Filter.Tendsto
        (fun μ ↦ γ (η * (κ_p * μ ^ (p - 1) * derivBound f xRef Δ₀ (rReg + μ * ρMax) p)))
        (𝓝[>] 0) (𝓝 0) := by
  intro κ_p
  obtain ⟨hbMax, hb_nn, hb_le, hbias⟩ := hoOracle_bias_bound_on_region inv hp hf.contDiff ht hu
    hρ_neg hc_neg hord₁ hord_odd hρMax hρ_bound hzRef hfin
  exact iss_general_of_pert_aux (zoW := zoW) _ (p - 1) (by omega) hη hw_eq hw_cont hV hV_lip
    hμMax hbMax hb_nn hb_le fun μ hμ q hq ↦
    (hdiff μ q).symm ▸ mul_le_mul_of_nonneg_left (hbias μ hμ _ (hprobe q hq)) hη.le

private lemma norm_zoGD_sub_gdMap {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : 0 ≤ η)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖(x - η • g x) - gdMap f η x‖ = η * ‖g x - gradient f x‖ := by
  have hd : (x - η • g x) - gdMap f η x = -(η • (g x - gradient f x)) := by
    ext i; simp only [gdMap_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hd, norm_neg, norm_smul, Real.norm_of_nonneg hη]

/-- General local input-to-state stability transfer for gradient descent driven by
`designOracle` over `smoothRegion f xRef Δ₀ rReg`, preserving the unperturbed decay profile `β`
and showing the asymptotic neighborhood radius tends to `0` as `μ → 0⁺`. -/
theorem thm_structured_design_general {d N t p : ℕ} {L η R : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {zEq xRef : EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {α₁ α₂ α₃ : ℝ → ℝ}
    {u : Fin N → EuclideanSpace ℝ (Fin d)} {Δ₀ rReg μMax : ℝ} (hp : 3 ≤ p)
    (hf : IsSmoothObjective p L f) (hη : 0 < η) (hzEq : gradient f zEq = 0)
    (hV : HasLocalLyapunovCert (gdMap f η) zEq R V α₁ α₂ α₃) (hV_lip : LocallyLipschitz V)
    (ht : 2 ≤ t) (hu : IsSphericalDesignVec t u) (hμMax : 0 < μMax)
    (hball : Metric.closedBall zEq R ⊆ smoothRegion f xRef Δ₀ rReg)
    (hfin : HasFiniteDerivBounds f xRef Δ₀ (rReg + μMax) p) :
    ∃ μBar > (0 : ℝ), ∃ rBar > (0 : ℝ), ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      μBar ≤ μMax ∧ rBar ≤ R ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      (∀ x₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ, (gdMap f η)^[k] x₀ ∈ Metric.closedBall zEq R ∧
        ‖(gdMap f η)^[k] x₀ - zEq‖ ≤ β ‖x₀ - zEq‖ (k : ℝ)) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ x₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
        zoGDSeq (designOracle u f μ) η x₀ k ∈ Metric.closedBall zEq R ∧
        ‖zoGDSeq (designOracle u f μ) η x₀ k - zEq‖ ≤ β ‖x₀ - zEq‖ (k : ℝ) +
          γ (η * (((d : ℝ) / 6) * μ ^ 2 * derivBound f xRef Δ₀ (rReg + μ) 3))) ∧
      Filter.Tendsto
        (fun μ ↦ γ (η * (((d : ℝ) / 6) * μ ^ 2 * derivBound f xRef Δ₀ (rReg + μ) 3)))
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hbMax, hb_nn, hb_le, hbias⟩ := designOracle_bias_bound_on_region hp hf.contDiff ht hu
    (hball (Metric.mem_closedBall_self hV.pos_R.le)) hfin
  exact iss_general_of_pert_aux (zoW := fun μ x ↦ x - η • designOracle u f μ x)
    _ 2 (by norm_num) hη ((gdMap_eq_self_iff f hη.ne' zEq).mpr hzEq)
    (continuousAt_gdMap (hf.contDiff_of_le (m := 2) (by omega)) η zEq) hV hV_lip hμMax hbMax
    hb_nn hb_le fun μ hμ x hx ↦ (norm_zoGD_sub_gdMap f _ hη.le x).symm ▸
      mul_le_mul_of_nonneg_left (hbias μ hμ x (hball hx)) hη.le

/-- Exponential local input-to-state stability transfer for gradient descent driven by
`designOracle` under a quadratic local Lyapunov certificate, preserving `expDecayKL c₁ c₂ c`. -/
theorem thm_structured_design_exponential {d N t p : ℕ} {L η R c₁ c₂ c : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {zEq xRef : EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {u : Fin N → EuclideanSpace ℝ (Fin d)}
    {Δ₀ rReg μMax : ℝ} (hp : 3 ≤ p) (hf : IsSmoothObjective p L f) (hη : 0 < η)
    (hzEq : gradient f zEq = 0) (hV : HasLocalQuadLyapunovCert (gdMap f η) zEq R V c₁ c₂ c)
    (hV_lip : LocallyLipschitz V) (ht : 2 ≤ t) (hu : IsSphericalDesignVec t u) (hμMax : 0 < μMax)
    (hball : Metric.closedBall zEq R ⊆ smoothRegion f xRef Δ₀ rReg)
    (hfin : HasFiniteDerivBounds f xRef Δ₀ (rReg + μMax) p) :
    ∃ μBar > (0 : ℝ), ∃ rBar > (0 : ℝ), ∃ γ : ℝ → ℝ,
      μBar ≤ μMax ∧ rBar ≤ R ∧ ODE.IsClassKL (expDecayKL c₁ c₂ c) ∧ ODE.IsClassK γ ∧
      (∀ x₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ, (gdMap f η)^[k] x₀ ∈ Metric.closedBall zEq R ∧
        ‖(gdMap f η)^[k] x₀ - zEq‖ ≤ expDecayKL c₁ c₂ c ‖x₀ - zEq‖ (k : ℝ)) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ x₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
        zoGDSeq (designOracle u f μ) η x₀ k ∈ Metric.closedBall zEq R ∧
        ‖zoGDSeq (designOracle u f μ) η x₀ k - zEq‖ ≤ expDecayKL c₁ c₂ c ‖x₀ - zEq‖ (k : ℝ) +
          γ (η * (((d : ℝ) / 6) * μ ^ 2 * derivBound f xRef Δ₀ (rReg + μ) 3))) ∧
      Filter.Tendsto
        (fun μ ↦ γ (η * (((d : ℝ) / 6) * μ ^ 2 * derivBound f xRef Δ₀ (rReg + μ) 3)))
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hbMax, hb_nn, hb_le, hbias⟩ := designOracle_bias_bound_on_region hp hf.contDiff ht hu
    (hball (Metric.mem_closedBall_self hV.pos_R.le)) hfin
  exact iss_exponential_of_pert_aux (zoW := fun μ x ↦ x - η • designOracle u f μ x)
    _ 2 (by norm_num) hη ((gdMap_eq_self_iff f hη.ne' zEq).mpr hzEq)
    (continuousAt_gdMap (hf.contDiff_of_le (m := 2) (by omega)) η zEq) hV hV_lip hμMax hbMax
    hb_nn hb_le fun μ hμ x hx ↦ (norm_zoGD_sub_gdMap f _ hη.le x).symm ▸
      mul_le_mul_of_nonneg_left (hbias μ hμ x (hball hx)) hη.le

/-- General local input-to-state stability transfer for gradient descent driven by
`higherOrderOracle` with an order-`p` symmetric radial stencil. -/
theorem thm_structured_ho_general {d N t R_st p : ℕ} {L η R : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {zEq xRef : EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {α₁ α₂ α₃ : ℝ → ℝ}
    {u : Fin N → EuclideanSpace ℝ (Fin d)} {ρ c : Fin R_st → ℝ}
    (inv : Equiv.Perm (Fin R_st)) {Δ₀ rReg μMax ρMax : ℝ} (hp : 3 ≤ p)
    (hf : IsSmoothObjective p L f) (hη : 0 < η) (hzEq : gradient f zEq = 0)
    (hV : HasLocalLyapunovCert (gdMap f η) zEq R V α₁ α₂ α₃) (hV_lip : LocallyLipschitz V)
    (ht : 2 ≤ t) (hu : IsSphericalDesignVec t u) (hρ_neg : ∀ r : Fin R_st, ρ (inv r) = -ρ r)
    (hc_neg : ∀ r : Fin R_st, c (inv r) = -c r) (hord₁ : ∑ r : Fin R_st, c r * ρ r = 1)
    (hord_odd : ∀ k : ℕ, Odd k → 3 ≤ k → k ≤ p - 1 → ∑ r : Fin R_st, c r * ρ r ^ k = 0)
    (hρMax : 0 ≤ ρMax) (hρ_bound : ∀ r : Fin R_st, |ρ r| ≤ ρMax) (hμMax : 0 < μMax)
    (hball : Metric.closedBall zEq R ⊆ smoothRegion f xRef Δ₀ rReg)
    (hfin : HasFiniteDerivBounds f xRef Δ₀ (rReg + μMax * ρMax) p) :
    let κ_p := ((d : ℝ) / (Nat.factorial p : ℝ)) * ∑ r : Fin R_st, |c r| * |ρ r| ^ p
    ∃ μBar > (0 : ℝ), ∃ rBar > (0 : ℝ), ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      μBar ≤ μMax ∧ rBar ≤ R ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      (∀ x₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ, (gdMap f η)^[k] x₀ ∈ Metric.closedBall zEq R ∧
        ‖(gdMap f η)^[k] x₀ - zEq‖ ≤ β ‖x₀ - zEq‖ (k : ℝ)) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ x₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
        zoGDSeq (higherOrderOracle u ρ c f μ) η x₀ k ∈ Metric.closedBall zEq R ∧
        ‖zoGDSeq (higherOrderOracle u ρ c f μ) η x₀ k - zEq‖ ≤ β ‖x₀ - zEq‖ (k : ℝ) +
          γ (η * (κ_p * μ ^ (p - 1) * derivBound f xRef Δ₀ (rReg + μ * ρMax) p))) ∧
      Filter.Tendsto
        (fun μ ↦ γ (η * (κ_p * μ ^ (p - 1) * derivBound f xRef Δ₀ (rReg + μ * ρMax) p)))
        (𝓝[>] 0) (𝓝 0) :=
  ho_iss_general_of_map (gdMap f η) (fun μ x ↦ x - η • higherOrderOracle u ρ c f μ x) zEq id inv
    hp hf hη ((gdMap_eq_self_iff f hη.ne' zEq).mpr hzEq)
    (continuousAt_gdMap (hf.contDiff_of_le (m := 2) (by omega)) η zEq) hV hV_lip ht hu hρ_neg
    hc_neg hord₁ hord_odd hρMax hρ_bound hμMax (hball (Metric.mem_closedBall_self hV.pos_R.le))
    hball (fun μ x ↦ norm_zoGD_sub_gdMap f (higherOrderOracle u ρ c f μ) hη.le x) hfin

/-- Exponential local input-to-state stability transfer for gradient descent driven by
`higherOrderOracle` under a quadratic local Lyapunov certificate. -/
theorem thm_structured_ho_exponential {d N t R_st p : ℕ} {L η R c₁ c₂ c : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {zEq xRef : EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {u : Fin N → EuclideanSpace ℝ (Fin d)}
    {ρ c_st : Fin R_st → ℝ} (inv : Equiv.Perm (Fin R_st)) {Δ₀ rReg μMax ρMax : ℝ}
    (hp : 3 ≤ p) (hf : IsSmoothObjective p L f) (hη : 0 < η)
    (hzEq : gradient f zEq = 0) (hV : HasLocalQuadLyapunovCert (gdMap f η) zEq R V c₁ c₂ c)
    (hV_lip : LocallyLipschitz V) (ht : 2 ≤ t) (hu : IsSphericalDesignVec t u)
    (hρ_neg : ∀ r : Fin R_st, ρ (inv r) = -ρ r) (hc_neg : ∀ r : Fin R_st, c_st (inv r) = -c_st r)
    (hord₁ : ∑ r : Fin R_st, c_st r * ρ r = 1)
    (hord_odd : ∀ k : ℕ, Odd k → 3 ≤ k → k ≤ p - 1 → ∑ r : Fin R_st, c_st r * ρ r ^ k = 0)
    (hρMax : 0 ≤ ρMax) (hρ_bound : ∀ r : Fin R_st, |ρ r| ≤ ρMax) (hμMax : 0 < μMax)
    (hball : Metric.closedBall zEq R ⊆ smoothRegion f xRef Δ₀ rReg)
    (hfin : HasFiniteDerivBounds f xRef Δ₀ (rReg + μMax * ρMax) p) :
    let κ_p := ((d : ℝ) / (Nat.factorial p : ℝ)) * ∑ r : Fin R_st, |c_st r| * |ρ r| ^ p
    ∃ μBar > (0 : ℝ), ∃ rBar > (0 : ℝ), ∃ γ : ℝ → ℝ,
      μBar ≤ μMax ∧ rBar ≤ R ∧ ODE.IsClassKL (expDecayKL c₁ c₂ c) ∧ ODE.IsClassK γ ∧
      (∀ x₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ, (gdMap f η)^[k] x₀ ∈ Metric.closedBall zEq R ∧
        ‖(gdMap f η)^[k] x₀ - zEq‖ ≤ expDecayKL c₁ c₂ c ‖x₀ - zEq‖ (k : ℝ)) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ x₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
        zoGDSeq (higherOrderOracle u ρ c_st f μ) η x₀ k ∈ Metric.closedBall zEq R ∧
        ‖zoGDSeq (higherOrderOracle u ρ c_st f μ) η x₀ k - zEq‖ ≤
          expDecayKL c₁ c₂ c ‖x₀ - zEq‖ (k : ℝ) +
            γ (η * (κ_p * μ ^ (p - 1) * derivBound f xRef Δ₀ (rReg + μ * ρMax) p))) ∧
      Filter.Tendsto
        (fun μ ↦ γ (η * (κ_p * μ ^ (p - 1) * derivBound f xRef Δ₀ (rReg + μ * ρMax) p)))
        (𝓝[>] 0) (𝓝 0) := by
  intro κ_p
  obtain ⟨hbMax, hb_nn, hb_le, hbias⟩ := hoOracle_bias_bound_on_region inv hp hf.contDiff ht hu
    hρ_neg hc_neg hord₁ hord_odd hρMax hρ_bound (hball (Metric.mem_closedBall_self hV.pos_R.le))
    hfin
  exact iss_exponential_of_pert_aux (zoW := fun μ x ↦ x - η • higherOrderOracle u ρ c_st f μ x)
    _ (p - 1) (by omega) hη ((gdMap_eq_self_iff f hη.ne' zEq).mpr hzEq)
    (continuousAt_gdMap (hf.contDiff_of_le (m := 2) (by omega)) η zEq) hV hV_lip hμMax hbMax
    hb_nn hb_le fun μ hμ x hx ↦ (norm_zoGD_sub_gdMap f _ hη.le x).symm ▸
      mul_le_mul_of_nonneg_left (hbias μ hμ x (hball hx)) hη.le

/-- Sublevel-set specialization (`rReg = 0`) of general local ISS transfer for `designOracle`. -/
theorem thm_structured_design_sublevel {d N t p : ℕ} {L η R : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {zEq xRef : EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {α₁ α₂ α₃ : ℝ → ℝ}
    {u : Fin N → EuclideanSpace ℝ (Fin d)} {Δ₀ μMax : ℝ} (hp : 3 ≤ p)
    (hf : IsSmoothObjective p L f) (hη : 0 < η) (hzEq : gradient f zEq = 0)
    (hV : HasLocalLyapunovCert (gdMap f η) zEq R V α₁ α₂ α₃) (hV_lip : LocallyLipschitz V)
    (ht : 2 ≤ t) (hu : IsSphericalDesignVec t u) (hμMax : 0 < μMax)
    (hball : Metric.closedBall zEq R ⊆ sublevelSet f xRef Δ₀)
    (hfin : HasFiniteDerivBounds f xRef Δ₀ μMax p) :
    ∃ μBar > (0 : ℝ), ∃ rBar > (0 : ℝ), ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      μBar ≤ μMax ∧ rBar ≤ R ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      (∀ x₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ, (gdMap f η)^[k] x₀ ∈ Metric.closedBall zEq R ∧
        ‖(gdMap f η)^[k] x₀ - zEq‖ ≤ β ‖x₀ - zEq‖ (k : ℝ)) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ x₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
        zoGDSeq (designOracle u f μ) η x₀ k ∈ Metric.closedBall zEq R ∧
        ‖zoGDSeq (designOracle u f μ) η x₀ k - zEq‖ ≤ β ‖x₀ - zEq‖ (k : ℝ) +
          γ (η * (((d : ℝ) / 6) * μ ^ 2 * derivBound f xRef Δ₀ μ 3))) ∧
      Filter.Tendsto
        (fun μ ↦ γ (η * (((d : ℝ) / 6) * μ ^ 2 * derivBound f xRef Δ₀ μ 3)))
        (𝓝[>] 0) (𝓝 0) := by
  simpa [zero_add] using thm_structured_design_general hp hf hη hzEq hV hV_lip ht hu hμMax
    (hball.trans (sublevelSet_subset_smoothRegion le_rfl)) (by simpa [zero_add] using hfin)

/-- Sublevel-set specialization (`rReg = 0`) of general local ISS transfer for
`higherOrderOracle` with an order-`p` symmetric radial stencil. -/
theorem thm_structured_ho_sublevel {d N t R_st p : ℕ} {L η R : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {zEq xRef : EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {α₁ α₂ α₃ : ℝ → ℝ}
    {u : Fin N → EuclideanSpace ℝ (Fin d)} {ρ c : Fin R_st → ℝ}
    (inv : Equiv.Perm (Fin R_st)) {Δ₀ μMax ρMax : ℝ} (hp : 3 ≤ p)
    (hf : IsSmoothObjective p L f) (hη : 0 < η) (hzEq : gradient f zEq = 0)
    (hV : HasLocalLyapunovCert (gdMap f η) zEq R V α₁ α₂ α₃) (hV_lip : LocallyLipschitz V)
    (ht : 2 ≤ t) (hu : IsSphericalDesignVec t u) (hρ_neg : ∀ r : Fin R_st, ρ (inv r) = -ρ r)
    (hc_neg : ∀ r : Fin R_st, c (inv r) = -c r) (hord₁ : ∑ r : Fin R_st, c r * ρ r = 1)
    (hord_odd : ∀ k : ℕ, Odd k → 3 ≤ k → k ≤ p - 1 → ∑ r : Fin R_st, c r * ρ r ^ k = 0)
    (hρMax : 0 ≤ ρMax) (hρ_bound : ∀ r : Fin R_st, |ρ r| ≤ ρMax) (hμMax : 0 < μMax)
    (hball : Metric.closedBall zEq R ⊆ sublevelSet f xRef Δ₀)
    (hfin : HasFiniteDerivBounds f xRef Δ₀ (μMax * ρMax) p) :
    let κ_p := ((d : ℝ) / (Nat.factorial p : ℝ)) * ∑ r : Fin R_st, |c r| * |ρ r| ^ p
    ∃ μBar > (0 : ℝ), ∃ rBar > (0 : ℝ), ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      μBar ≤ μMax ∧ rBar ≤ R ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      (∀ x₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
        (gdMap f η)^[k] x₀ ∈ Metric.closedBall zEq R ∧
        ‖(gdMap f η)^[k] x₀ - zEq‖ ≤ β ‖x₀ - zEq‖ (k : ℝ)) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ x₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
        zoGDSeq (higherOrderOracle u ρ c f μ) η x₀ k ∈ Metric.closedBall zEq R ∧
        ‖zoGDSeq (higherOrderOracle u ρ c f μ) η x₀ k - zEq‖ ≤ β ‖x₀ - zEq‖ (k : ℝ) +
          γ (η * (κ_p * μ ^ (p - 1) * derivBound f xRef Δ₀ (μ * ρMax) p))) ∧
      Filter.Tendsto
        (fun μ ↦ γ (η * (κ_p * μ ^ (p - 1) * derivBound f xRef Δ₀ (μ * ρMax) p)))
        (𝓝[>] 0) (𝓝 0) := by
  simpa [zero_add] using thm_structured_ho_general inv hp hf hη hzEq hV hV_lip ht hu hρ_neg
    hc_neg hord₁ hord_odd hρMax hρ_bound hμMax
    (hball.trans (sublevelSet_subset_smoothRegion le_rfl)) (by simpa [zero_add] using hfin)

/-- Automatic radius-shrinking sublevel-set ISS transfer for `designOracle`: when
`f zEq < f xRef + Δ₀`, shrinks `R` to `R' ≤ R` with `B_{R'}(zEq) ⊆ sublevelSet f xRef Δ₀`
and applies `thm_structured_design_sublevel`. -/
theorem thm_structured_design_of_lt {d N t p : ℕ} {L η R : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {zEq xRef : EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {α₁ α₂ α₃ : ℝ → ℝ}
    {u : Fin N → EuclideanSpace ℝ (Fin d)} {Δ₀ μMax : ℝ} (hp : 3 ≤ p)
    (hf : IsSmoothObjective p L f) (hη : 0 < η) (hzEq : gradient f zEq = 0)
    (hV : HasLocalLyapunovCert (gdMap f η) zEq R V α₁ α₂ α₃) (hV_lip : LocallyLipschitz V)
    (ht : 2 ≤ t) (hu : IsSphericalDesignVec t u) (hμMax : 0 < μMax)
    (hlt : f zEq < f xRef + Δ₀) (hfin : HasFiniteDerivBounds f xRef Δ₀ μMax p) :
    ∃ R' > (0 : ℝ), R' ≤ R ∧
      ∃ μBar > (0 : ℝ), ∃ rBar > (0 : ℝ), ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
        μBar ≤ μMax ∧ rBar ≤ R' ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
        (∀ x₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
          (gdMap f η)^[k] x₀ ∈ Metric.closedBall zEq R' ∧
          ‖(gdMap f η)^[k] x₀ - zEq‖ ≤ β ‖x₀ - zEq‖ (k : ℝ)) ∧
        (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ x₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
          zoGDSeq (designOracle u f μ) η x₀ k ∈ Metric.closedBall zEq R' ∧
          ‖zoGDSeq (designOracle u f μ) η x₀ k - zEq‖ ≤ β ‖x₀ - zEq‖ (k : ℝ) +
            γ (η * (((d : ℝ) / 6) * μ ^ 2 * derivBound f xRef Δ₀ μ 3))) ∧
        Filter.Tendsto
          (fun μ ↦ γ (η * (((d : ℝ) / 6) * μ ^ 2 * derivBound f xRef Δ₀ μ 3)))
          (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R'', hR''_pos, hsub''⟩ := exists_closedBall_subset_sublevelSet_of_continuous
    hf.contDiff.continuous zEq (sub_pos.mpr hlt)
  have hR'_le : min R R'' ≤ R := min_le_left R R''
  refine ⟨min R R'', lt_min hV.pos_R hR''_pos, hR'_le,
    thm_structured_design_sublevel hp hf hη hzEq (hasLocalLyapunovCert_iff.mpr
      ⟨lt_min hV.pos_R hR''_pos, hV.isClassKInf_α₁, hV.isClassKInf_α₂, hV.isClassKInf_α₃,
        hV.nonneg, fun z hz ↦ ⟨hV.lower (Metric.closedBall_subset_closedBall hR'_le hz),
          hV.upper (Metric.closedBall_subset_closedBall hR'_le hz),
          hV.decrease (Metric.closedBall_subset_closedBall hR'_le hz)⟩⟩)
      hV_lip ht hu hμMax (fun y hy ↦ mem_sublevelSet_iff.mpr (by
        have := mem_sublevelSet_iff.mp
          (hsub'' (Metric.closedBall_subset_closedBall (min_le_right R R'') hy))
        linarith)) hfin⟩

/-- Automatic radius-shrinking sublevel-set ISS transfer for `higherOrderOracle`: when
`f zEq < f xRef + Δ₀`, shrinks `R` to `R' ≤ R` with `B_{R'}(zEq) ⊆ sublevelSet f xRef Δ₀`
and applies `thm_structured_ho_sublevel`. -/
theorem thm_structured_ho_of_lt {d N t R_st p : ℕ} {L η R : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {zEq xRef : EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {α₁ α₂ α₃ : ℝ → ℝ}
    {u : Fin N → EuclideanSpace ℝ (Fin d)} {ρ c : Fin R_st → ℝ}
    (inv : Equiv.Perm (Fin R_st)) {Δ₀ μMax ρMax : ℝ} (hp : 3 ≤ p)
    (hf : IsSmoothObjective p L f) (hη : 0 < η) (hzEq : gradient f zEq = 0)
    (hV : HasLocalLyapunovCert (gdMap f η) zEq R V α₁ α₂ α₃) (hV_lip : LocallyLipschitz V)
    (ht : 2 ≤ t) (hu : IsSphericalDesignVec t u) (hρ_neg : ∀ r : Fin R_st, ρ (inv r) = -ρ r)
    (hc_neg : ∀ r : Fin R_st, c (inv r) = -c r) (hord₁ : ∑ r : Fin R_st, c r * ρ r = 1)
    (hord_odd : ∀ k : ℕ, Odd k → 3 ≤ k → k ≤ p - 1 → ∑ r : Fin R_st, c r * ρ r ^ k = 0)
    (hρMax : 0 ≤ ρMax) (hρ_bound : ∀ r : Fin R_st, |ρ r| ≤ ρMax) (hμMax : 0 < μMax)
    (hlt : f zEq < f xRef + Δ₀) (hfin : HasFiniteDerivBounds f xRef Δ₀ (μMax * ρMax) p) :
    let κ_p := ((d : ℝ) / (Nat.factorial p : ℝ)) * ∑ r : Fin R_st, |c r| * |ρ r| ^ p
    ∃ R' > (0 : ℝ), R' ≤ R ∧
      ∃ μBar > (0 : ℝ), ∃ rBar > (0 : ℝ), ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
        μBar ≤ μMax ∧ rBar ≤ R' ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
        (∀ x₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
          (gdMap f η)^[k] x₀ ∈ Metric.closedBall zEq R' ∧
          ‖(gdMap f η)^[k] x₀ - zEq‖ ≤ β ‖x₀ - zEq‖ (k : ℝ)) ∧
        (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ x₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
          zoGDSeq (higherOrderOracle u ρ c f μ) η x₀ k ∈ Metric.closedBall zEq R' ∧
          ‖zoGDSeq (higherOrderOracle u ρ c f μ) η x₀ k - zEq‖ ≤ β ‖x₀ - zEq‖ (k : ℝ) +
            γ (η * (κ_p * μ ^ (p - 1) * derivBound f xRef Δ₀ (μ * ρMax) p))) ∧
        Filter.Tendsto
          (fun μ ↦ γ (η * (κ_p * μ ^ (p - 1) * derivBound f xRef Δ₀ (μ * ρMax) p)))
          (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R'', hR''_pos, hsub''⟩ := exists_closedBall_subset_sublevelSet_of_continuous
    hf.contDiff.continuous zEq (sub_pos.mpr hlt)
  have hR'_le : min R R'' ≤ R := min_le_left R R''
  refine ⟨min R R'', lt_min hV.pos_R hR''_pos, hR'_le,
    thm_structured_ho_sublevel inv hp hf hη hzEq (hasLocalLyapunovCert_iff.mpr
      ⟨lt_min hV.pos_R hR''_pos, hV.isClassKInf_α₁, hV.isClassKInf_α₂, hV.isClassKInf_α₃,
        hV.nonneg, fun z hz ↦ ⟨hV.lower (Metric.closedBall_subset_closedBall hR'_le hz),
          hV.upper (Metric.closedBall_subset_closedBall hR'_le hz),
          hV.decrease (Metric.closedBall_subset_closedBall hR'_le hz)⟩⟩)
      hV_lip ht hu hρ_neg hc_neg hord₁ hord_odd hρMax hρ_bound hμMax
      (fun y hy ↦ mem_sublevelSet_iff.mpr (by
        have := mem_sublevelSet_iff.mp
          (hsub'' (Metric.closedBall_subset_closedBall (min_le_right R R'') hy))
        linarith)) hfin⟩

/-- For `d ≥ 1` and `t ∈ {2, 3}`, there exists an explicit spherical `t`-design with `N ≤ 2d`
directions (hence `2 N ≤ 4 d` function evaluations per step). -/
theorem exists_linear_query_sphericalDesign {d t : ℕ} (hd : 1 ≤ d) (ht : t ∈ ({2, 3} : Set ℕ)) :
    ∃ (N : ℕ) (u : Fin N → EuclideanSpace ℝ (Fin d)),
      1 ≤ N ∧ N ≤ 2 * d ∧ 2 * N ≤ 4 * d ∧ IsSphericalDesignVec t u := by
  rcases ht with rfl | rfl
  · obtain ⟨u, hu⟩ := exists_simplex_design d hd
    exact ⟨d + 1, u, by omega, by omega, by omega, hu⟩
  · exact ⟨2 * d, crossPolytopeVec d, by omega, le_rfl, by omega,
      isSphericalDesignVec_crossPolytopeVec hd⟩

/-- Existence of a spherical `t`-design with `N ≤ 2d` directions (`t ∈ {2, 3}`) achieving local
input-to-state stability transfer for gradient descent driven by `designOracle`. -/
theorem exists_linear_query_design_structured {d t p : ℕ} {L η R : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {zEq xRef : EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {α₁ α₂ α₃ : ℝ → ℝ} {Δ₀ rReg μMax : ℝ}
    (hd : 1 ≤ d) (hp : 3 ≤ p) (hf : IsSmoothObjective p L f) (hη : 0 < η)
    (hzEq : gradient f zEq = 0) (hV : HasLocalLyapunovCert (gdMap f η) zEq R V α₁ α₂ α₃)
    (hV_lip : LocallyLipschitz V) (ht : t ∈ ({2, 3} : Set ℕ)) (hμMax : 0 < μMax)
    (hball : Metric.closedBall zEq R ⊆ smoothRegion f xRef Δ₀ rReg)
    (hfin : HasFiniteDerivBounds f xRef Δ₀ (rReg + μMax) p) :
    ∃ (N : ℕ) (u : Fin N → EuclideanSpace ℝ (Fin d)),
      1 ≤ N ∧ N ≤ 2 * d ∧ 2 * N ≤ 4 * d ∧ IsSphericalDesignVec t u ∧
      ∃ μBar > (0 : ℝ), ∃ rBar > (0 : ℝ), ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
        μBar ≤ μMax ∧ rBar ≤ R ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
        (∀ x₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
          (gdMap f η)^[k] x₀ ∈ Metric.closedBall zEq R ∧
          ‖(gdMap f η)^[k] x₀ - zEq‖ ≤ β ‖x₀ - zEq‖ (k : ℝ)) ∧
        (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ x₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
          zoGDSeq (designOracle u f μ) η x₀ k ∈ Metric.closedBall zEq R ∧
          ‖zoGDSeq (designOracle u f μ) η x₀ k - zEq‖ ≤ β ‖x₀ - zEq‖ (k : ℝ) +
            γ (η * (((d : ℝ) / 6) * μ ^ 2 * derivBound f xRef Δ₀ (rReg + μ) 3))) ∧
        Filter.Tendsto
          (fun μ ↦ γ (η * (((d : ℝ) / 6) * μ ^ 2 * derivBound f xRef Δ₀ (rReg + μ) 3)))
          (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨N, u, hN_pos, hN_le, h2N_le, hu⟩ := exists_linear_query_sphericalDesign hd ht
  have ht2 : 2 ≤ t := by rcases ht with rfl | rfl <;> omega
  exact ⟨N, u, hN_pos, hN_le, h2N_le, hu,
    thm_structured_design_general hp hf hη hzEq hV hV_lip ht2 hu hμMax hball hfin⟩

/-- Existence of the `(d + 1)`-point simplex `2`-design and an `R_st = 2 * (p / 2)` symmetric
radial stencil (with `N * R_st = (d + 1) * (2 * (p / 2)) ≤ 2 * p * d` queries per step) achieving
local input-to-state stability transfer for gradient descent driven by `higherOrderOracle`. -/
theorem exists_linear_query_ho_structured {d p : ℕ} {L η R : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {zEq xRef : EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {α₁ α₂ α₃ : ℝ → ℝ} {Δ₀ rReg μMax : ℝ}
    (hd : 1 ≤ d) (hp : 3 ≤ p) (hf : IsSmoothObjective p L f) (hη : 0 < η)
    (hzEq : gradient f zEq = 0) (hV : HasLocalLyapunovCert (gdMap f η) zEq R V α₁ α₂ α₃)
    (hV_lip : LocallyLipschitz V) (hμMax : 0 < μMax)
    (hball : Metric.closedBall zEq R ⊆ smoothRegion f xRef Δ₀ rReg)
    (hfin : ∀ ρMax : ℝ, 0 ≤ ρMax → HasFiniteDerivBounds f xRef Δ₀ (rReg + μMax * ρMax) p) :
    ∃ (N R_st : ℕ) (u : Fin N → EuclideanSpace ℝ (Fin d)) (ρ c : Fin R_st → ℝ)
      (inv : Equiv.Perm (Fin R_st)) (ρMax : ℝ),
      N = d + 1 ∧ R_st = 2 * (p / 2) ∧ N * R_st ≤ 2 * p * d ∧
      IsSphericalDesignVec 2 u ∧
      (∀ r : Fin R_st, ρ r ≠ 0) ∧ (∀ r : Fin R_st, ρ (inv r) = -ρ r) ∧
      (∀ r : Fin R_st, c (inv r) = -c r) ∧ (∑ r : Fin R_st, c r * ρ r = 1) ∧
      (∀ k : ℕ, Odd k → 3 ≤ k → k ≤ p - 1 → ∑ r : Fin R_st, c r * ρ r ^ k = 0) ∧
      0 ≤ ρMax ∧ (∀ r : Fin R_st, |ρ r| ≤ ρMax) ∧
      let κ_p := ((d : ℝ) / (Nat.factorial p : ℝ)) * ∑ r : Fin R_st, |c r| * |ρ r| ^ p
      ∃ μBar > (0 : ℝ), ∃ rBar > (0 : ℝ), ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
        μBar ≤ μMax ∧ rBar ≤ R ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
        (∀ x₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
          (gdMap f η)^[k] x₀ ∈ Metric.closedBall zEq R ∧
          ‖(gdMap f η)^[k] x₀ - zEq‖ ≤ β ‖x₀ - zEq‖ (k : ℝ)) ∧
        (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ x₀ ∈ Metric.closedBall zEq rBar, ∀ k : ℕ,
          zoGDSeq (higherOrderOracle u ρ c f μ) η x₀ k ∈ Metric.closedBall zEq R ∧
          ‖zoGDSeq (higherOrderOracle u ρ c f μ) η x₀ k - zEq‖ ≤ β ‖x₀ - zEq‖ (k : ℝ) +
            γ (η * (κ_p * μ ^ (p - 1) * derivBound f xRef Δ₀ (rReg + μ * ρMax) p))) ∧
        Filter.Tendsto
          (fun μ ↦ γ (η * (κ_p * μ ^ (p - 1) * derivBound f xRef Δ₀ (rReg + μ * ρMax) p)))
          (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨u, hu⟩ := exists_simplex_design d hd
  obtain ⟨ρ, c, inv, hρ_ne, hρ_neg, hc_neg, hord₁, hord_odd⟩ :=
    thm_ho_exists_stencil (by omega : 2 ≤ p)
  let ρMax : ℝ := ∑ r : Fin (2 * (p / 2)), |ρ r|
  have hρMax_nn : 0 ≤ ρMax := Finset.sum_nonneg fun r _ ↦ abs_nonneg _
  have hρ_bound : ∀ r : Fin (2 * (p / 2)), |ρ r| ≤ ρMax := fun r ↦
    Finset.single_le_sum (fun r' _ ↦ abs_nonneg (ρ r')) (Finset.mem_univ r)
  have hqueries : (d + 1) * (2 * (p / 2)) ≤ 2 * p * d := by
    calc (d + 1) * (2 * (p / 2)) ≤ (2 * d) * p :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * p * d := by ring
  exact ⟨d + 1, 2 * (p / 2), u, ρ, c, inv, ρMax, rfl, rfl, hqueries, hu,
    hρ_ne, hρ_neg, hc_neg, hord₁, hord_odd, hρMax_nn, hρ_bound,
    thm_structured_ho_general inv hp hf hη hzEq hV hV_lip le_rfl hu hρ_neg hc_neg
      hord₁ hord_odd hρMax_nn hρ_bound hμMax hball (hfin ρMax hρMax_nn)⟩

end StructuredConvergence

/-! ### 3. Momentum Methods (`\label{rem:momentum}`, Remark 3) -/

section MomentumMethods

/-- Augmented state-space heavy-ball update `(x, z) ↦ (x - η ∇f(x) + β_m (x - z), x)`. -/
def heavyBallMap {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η β_m : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (p.1 - η • gradient f p.1 + β_m • (p.1 - p.2), p.1)

theorem heavyBallMap_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η β_m : ℝ) :
    heavyBallMap f η β_m = fun p ↦ (p.1 - η • gradient f p.1 + β_m • (p.1 - p.2), p.1) := by
  rfl

@[simp]
theorem heavyBallMap_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η β_m : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    heavyBallMap f η β_m p = (p.1 - η • gradient f p.1 + β_m • (p.1 - p.2), p.1) := by rfl

theorem heavyBallMap_eq_self_iff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {η : ℝ} (hη : η ≠ 0) (β_m : ℝ) (zEq : EuclideanSpace ℝ (Fin d)) :
    heavyBallMap f η β_m (zEq, zEq) = (zEq, zEq) ↔ gradient f zEq = 0 := by
  simp only [heavyBallMap_apply, sub_self, smul_zero, add_zero, Prod.mk.injEq, and_true]
  rw [sub_eq_self, smul_eq_zero, or_iff_right hη]

theorem continuousAt_heavyBallMap {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (η β_m : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ContinuousAt (heavyBallMap f η β_m) p := by
  rw [heavyBallMap_def]
  have hf_fst : Continuous fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q.1 :=
    continuous_fst
  exact (((hf_fst.sub (((continuous_gradient_of_contDiff hf).comp hf_fst).const_smul η)).add
    ((hf_fst.sub continuous_snd).const_smul β_m)).prodMk hf_fst).continuousAt

/-- Zeroth-order heavy-ball update map driven by a gradient estimator `g`. -/
def zoHeavyBallMap {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η β_m : ℝ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (p.1 - η • g p.1 + β_m • (p.1 - p.2), p.1)

theorem zoHeavyBallMap_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η β_m : ℝ) :
    zoHeavyBallMap g η β_m = fun p ↦ (p.1 - η • g p.1 + β_m • (p.1 - p.2), p.1) := by rfl

@[simp]
theorem zoHeavyBallMap_apply {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η β_m : ℝ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    zoHeavyBallMap g η β_m p = (p.1 - η • g p.1 + β_m • (p.1 - p.2), p.1) := by rfl

/-- Augmented state-space Nesterov update `(x, z) ↦ (y - η ∇f(y), x)`, `y = x + β_m (x - z)`. -/
def nesterovMap {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η β_m : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  let y := p.1 + β_m • (p.1 - p.2); (y - η • gradient f y, p.1)

theorem nesterovMap_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η β_m : ℝ) :
    nesterovMap f η β_m = fun p ↦
      (p.1 + β_m • (p.1 - p.2) - η • gradient f (p.1 + β_m • (p.1 - p.2)), p.1) := by rfl

@[simp]
theorem nesterovMap_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η β_m : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    nesterovMap f η β_m p =
      (p.1 + β_m • (p.1 - p.2) - η • gradient f (p.1 + β_m • (p.1 - p.2)), p.1) := by rfl

theorem nesterovMap_eq_self_iff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {η : ℝ} (hη : η ≠ 0) (β_m : ℝ) (zEq : EuclideanSpace ℝ (Fin d)) :
    nesterovMap f η β_m (zEq, zEq) = (zEq, zEq) ↔ gradient f zEq = 0 := by
  simp only [nesterovMap_apply, sub_self, smul_zero, add_zero, Prod.mk.injEq, and_true]
  rw [sub_eq_self, smul_eq_zero, or_iff_right hη]

theorem continuousAt_nesterovMap {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (η β_m : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ContinuousAt (nesterovMap f η β_m) p := by
  rw [nesterovMap_def]
  have hy : Continuous fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      q.1 + β_m • (q.1 - q.2) :=
    continuous_fst.add ((continuous_fst.sub continuous_snd).const_smul β_m)
  exact ((hy.sub (((continuous_gradient_of_contDiff hf).comp hy).const_smul η)).prodMk
    continuous_fst).continuousAt

/-- Zeroth-order Nesterov accelerated gradient map driven by a gradient estimator `g`. -/
def zoNesterovMap {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η β_m : ℝ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  let y := p.1 + β_m • (p.1 - p.2); (y - η • g y, p.1)

theorem zoNesterovMap_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η β_m : ℝ) :
    zoNesterovMap g η β_m = fun p ↦
      (p.1 + β_m • (p.1 - p.2) - η • g (p.1 + β_m • (p.1 - p.2)), p.1) := by rfl

@[simp]
theorem zoNesterovMap_apply {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η β_m : ℝ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    zoNesterovMap g η β_m p =
      (p.1 + β_m • (p.1 - p.2) - η • g (p.1 + β_m • (p.1 - p.2)), p.1) := by rfl

private lemma heavyBall_fst_mem_closedBall {d : ℕ} {zEq : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ Metric.closedBall (zEq, zEq) R) : p.1 ∈ Metric.closedBall zEq R := by
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hp; exact hp.1

private lemma nesterov_extrapolated_mem_closedBall {d : ℕ}
    {zEq : EuclideanSpace ℝ (Fin d)} {R β_m : ℝ}
    {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ Metric.closedBall (zEq, zEq) R) :
    p.1 + β_m • (p.1 - p.2) ∈ Metric.closedBall zEq ((1 + 2 * |β_m|) * R) := by
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm] at hp
  rw [Metric.mem_closedBall, dist_eq_norm,
    show p.1 + β_m • (p.1 - p.2) - zEq = (p.1 - zEq) + β_m • ((p.1 - zEq) - (p.2 - zEq)) by
      module]
  calc ‖(p.1 - zEq) + β_m • ((p.1 - zEq) - (p.2 - zEq))‖
      ≤ ‖p.1 - zEq‖ + |β_m| * ‖(p.1 - zEq) - (p.2 - zEq)‖ := by
        simpa [norm_smul, Real.norm_eq_abs] using
          norm_add_le (p.1 - zEq) (β_m • ((p.1 - zEq) - (p.2 - zEq)))
    _ ≤ ‖p.1 - zEq‖ + |β_m| * (‖p.1 - zEq‖ + ‖p.2 - zEq‖) := by gcongr; exact norm_sub_le _ _
    _ ≤ R + |β_m| * (R + R) :=
        add_le_add hp.1 (mul_le_mul_of_nonneg_left (add_le_add hp.1 hp.2) (abs_nonneg _))
    _ = (1 + 2 * |β_m|) * R := by ring

private lemma norm_zoHeavyBall_sub_heavyBall {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {η : ℝ} (hη : 0 ≤ η) (β_m : ℝ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ‖zoHeavyBallMap g η β_m p - heavyBallMap f η β_m p‖ = η * ‖g p.1 - gradient f p.1‖ := by
  have hdiff : zoHeavyBallMap g η β_m p - heavyBallMap f η β_m p =
      (-(η • (g p.1 - gradient f p.1)), (0 : EuclideanSpace ℝ (Fin d))) := by
    rw [zoHeavyBallMap_apply, heavyBallMap_apply, Prod.mk_sub_mk, sub_self]
    congr 1; ext i; simp [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hdiff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_neg, norm_smul,
    Real.norm_of_nonneg hη]

private lemma norm_zoNesterov_sub_nesterov {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {η : ℝ} (hη : 0 ≤ η) (β_m : ℝ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ‖zoNesterovMap g η β_m p - nesterovMap f η β_m p‖ =
      η * ‖g (p.1 + β_m • (p.1 - p.2)) - gradient f (p.1 + β_m • (p.1 - p.2))‖ := by
  have hdiff : zoNesterovMap g η β_m p - nesterovMap f η β_m p =
      (-(η • (g (p.1 + β_m • (p.1 - p.2)) - gradient f (p.1 + β_m • (p.1 - p.2)))),
        (0 : EuclideanSpace ℝ (Fin d))) := by
    rw [zoNesterovMap_apply, nesterovMap_apply, Prod.mk_sub_mk, sub_self]
    congr 1; ext i; simp [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hdiff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_neg, norm_smul,
    Real.norm_of_nonneg hη]

/-- General local input-to-state stability transfer for heavy-ball momentum driven by
`designOracle`. -/
theorem rem_momentum_heavyBall {d N t p : ℕ} {L η β_m R : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {zEq xRef : EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {α₁ α₂ α₃ : ℝ → ℝ}
    {u : Fin N → EuclideanSpace ℝ (Fin d)} {Δ₀ rReg μMax : ℝ} (hp : 3 ≤ p)
    (hf : IsSmoothObjective p L f) (hη : 0 < η) (hzEq : gradient f zEq = 0)
    (hV : HasLocalLyapunovCert (heavyBallMap f η β_m) (zEq, zEq) R V α₁ α₂ α₃)
    (hV_lip : LocallyLipschitz V) (ht : 2 ≤ t) (hu : IsSphericalDesignVec t u) (hμMax : 0 < μMax)
    (hball : Metric.closedBall zEq R ⊆ smoothRegion f xRef Δ₀ rReg)
    (hfin : HasFiniteDerivBounds f xRef Δ₀ (rReg + μMax) p) :
    ∃ μBar > (0 : ℝ), ∃ rBar > (0 : ℝ), ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      μBar ≤ μMax ∧ rBar ≤ R ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      (∀ z₀ ∈ Metric.closedBall (zEq, zEq) rBar, ∀ k : ℕ,
        (heavyBallMap f η β_m)^[k] z₀ ∈ Metric.closedBall (zEq, zEq) R ∧
        ‖(heavyBallMap f η β_m)^[k] z₀ - (zEq, zEq)‖ ≤ β ‖z₀ - (zEq, zEq)‖ (k : ℝ)) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ z₀ ∈ Metric.closedBall (zEq, zEq) rBar, ∀ k : ℕ,
        (zoHeavyBallMap (designOracle u f μ) η β_m)^[k] z₀ ∈ Metric.closedBall (zEq, zEq) R ∧
        ‖(zoHeavyBallMap (designOracle u f μ) η β_m)^[k] z₀ - (zEq, zEq)‖ ≤
          β ‖z₀ - (zEq, zEq)‖ (k : ℝ) +
            γ (η * (((d : ℝ) / 6) * μ ^ 2 * derivBound f xRef Δ₀ (rReg + μ) 3))) ∧
      Filter.Tendsto
        (fun μ ↦ γ (η * (((d : ℝ) / 6) * μ ^ 2 * derivBound f xRef Δ₀ (rReg + μ) 3)))
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hbMax, hb_nn, hb_le, hbias⟩ := designOracle_bias_bound_on_region hp hf.contDiff ht hu
    (hball (Metric.mem_closedBall_self hV.pos_R.le)) hfin
  exact iss_general_of_pert_aux (zoW := fun μ ↦ zoHeavyBallMap (designOracle u f μ) η β_m)
    _ 2 (by norm_num) hη ((heavyBallMap_eq_self_iff f hη.ne' β_m zEq).mpr hzEq)
    (continuousAt_heavyBallMap (hf.contDiff_of_le (m := 2) (by omega)) η β_m (zEq, zEq))
    hV hV_lip hμMax hbMax hb_nn hb_le fun μ hμ q hq ↦
    (norm_zoHeavyBall_sub_heavyBall f _ hη.le β_m q).symm ▸
      mul_le_mul_of_nonneg_left (hbias μ hμ q.1 (hball (heavyBall_fst_mem_closedBall hq))) hη.le

/-- Exponential local input-to-state stability transfer for heavy-ball momentum driven by
`designOracle`. -/
theorem rem_momentum_heavyBall_exponential {d N t p : ℕ} {L η β_m R c₁ c₂ c : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {zEq xRef : EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : Fin N → EuclideanSpace ℝ (Fin d)} {Δ₀ rReg μMax : ℝ} (hp : 3 ≤ p)
    (hf : IsSmoothObjective p L f) (hη : 0 < η) (hzEq : gradient f zEq = 0)
    (hV : HasLocalQuadLyapunovCert (heavyBallMap f η β_m) (zEq, zEq) R V c₁ c₂ c)
    (hV_lip : LocallyLipschitz V) (ht : 2 ≤ t) (hu : IsSphericalDesignVec t u) (hμMax : 0 < μMax)
    (hball : Metric.closedBall zEq R ⊆ smoothRegion f xRef Δ₀ rReg)
    (hfin : HasFiniteDerivBounds f xRef Δ₀ (rReg + μMax) p) :
    ∃ μBar > (0 : ℝ), ∃ rBar > (0 : ℝ), ∃ γ : ℝ → ℝ,
      μBar ≤ μMax ∧ rBar ≤ R ∧ ODE.IsClassKL (expDecayKL c₁ c₂ c) ∧ ODE.IsClassK γ ∧
      (∀ z₀ ∈ Metric.closedBall (zEq, zEq) rBar, ∀ k : ℕ,
        (heavyBallMap f η β_m)^[k] z₀ ∈ Metric.closedBall (zEq, zEq) R ∧
        ‖(heavyBallMap f η β_m)^[k] z₀ - (zEq, zEq)‖ ≤
          expDecayKL c₁ c₂ c ‖z₀ - (zEq, zEq)‖ (k : ℝ)) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ z₀ ∈ Metric.closedBall (zEq, zEq) rBar, ∀ k : ℕ,
        (zoHeavyBallMap (designOracle u f μ) η β_m)^[k] z₀ ∈ Metric.closedBall (zEq, zEq) R ∧
        ‖(zoHeavyBallMap (designOracle u f μ) η β_m)^[k] z₀ - (zEq, zEq)‖ ≤
          expDecayKL c₁ c₂ c ‖z₀ - (zEq, zEq)‖ (k : ℝ) +
            γ (η * (((d : ℝ) / 6) * μ ^ 2 * derivBound f xRef Δ₀ (rReg + μ) 3))) ∧
      Filter.Tendsto
        (fun μ ↦ γ (η * (((d : ℝ) / 6) * μ ^ 2 * derivBound f xRef Δ₀ (rReg + μ) 3)))
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hbMax, hb_nn, hb_le, hbias⟩ := designOracle_bias_bound_on_region hp hf.contDiff ht hu
    (hball (Metric.mem_closedBall_self hV.pos_R.le)) hfin
  exact iss_exponential_of_pert_aux (zoW := fun μ ↦ zoHeavyBallMap (designOracle u f μ) η β_m)
    _ 2 (by norm_num) hη ((heavyBallMap_eq_self_iff f hη.ne' β_m zEq).mpr hzEq)
    (continuousAt_heavyBallMap (hf.contDiff_of_le (m := 2) (by omega)) η β_m (zEq, zEq))
    hV hV_lip hμMax hbMax hb_nn hb_le fun μ hμ q hq ↦
    (norm_zoHeavyBall_sub_heavyBall f _ hη.le β_m q).symm ▸
      mul_le_mul_of_nonneg_left (hbias μ hμ q.1 (hball (heavyBall_fst_mem_closedBall hq))) hη.le

/-- General local input-to-state stability transfer for heavy-ball momentum driven by
`higherOrderOracle`. -/
theorem rem_momentum_heavyBall_ho {d N t R_st p : ℕ} {L η β_m R : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {zEq xRef : EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {α₁ α₂ α₃ : ℝ → ℝ}
    {u : Fin N → EuclideanSpace ℝ (Fin d)} {ρ c : Fin R_st → ℝ}
    (inv : Equiv.Perm (Fin R_st)) {Δ₀ rReg μMax ρMax : ℝ} (hp : 3 ≤ p)
    (hf : IsSmoothObjective p L f) (hη : 0 < η) (hzEq : gradient f zEq = 0)
    (hV : HasLocalLyapunovCert (heavyBallMap f η β_m) (zEq, zEq) R V α₁ α₂ α₃)
    (hV_lip : LocallyLipschitz V) (ht : 2 ≤ t) (hu : IsSphericalDesignVec t u)
    (hρ_neg : ∀ r : Fin R_st, ρ (inv r) = -ρ r) (hc_neg : ∀ r : Fin R_st, c (inv r) = -c r)
    (hord₁ : ∑ r : Fin R_st, c r * ρ r = 1)
    (hord_odd : ∀ k : ℕ, Odd k → 3 ≤ k → k ≤ p - 1 → ∑ r : Fin R_st, c r * ρ r ^ k = 0)
    (hρMax : 0 ≤ ρMax) (hρ_bound : ∀ r : Fin R_st, |ρ r| ≤ ρMax) (hμMax : 0 < μMax)
    (hball : Metric.closedBall zEq R ⊆ smoothRegion f xRef Δ₀ rReg)
    (hfin : HasFiniteDerivBounds f xRef Δ₀ (rReg + μMax * ρMax) p) :
    let κ_p := ((d : ℝ) / (Nat.factorial p : ℝ)) * ∑ r : Fin R_st, |c r| * |ρ r| ^ p
    ∃ μBar > (0 : ℝ), ∃ rBar > (0 : ℝ), ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      μBar ≤ μMax ∧ rBar ≤ R ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      (∀ z₀ ∈ Metric.closedBall (zEq, zEq) rBar, ∀ k : ℕ,
        (heavyBallMap f η β_m)^[k] z₀ ∈ Metric.closedBall (zEq, zEq) R ∧
        ‖(heavyBallMap f η β_m)^[k] z₀ - (zEq, zEq)‖ ≤ β ‖z₀ - (zEq, zEq)‖ (k : ℝ)) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ z₀ ∈ Metric.closedBall (zEq, zEq) rBar, ∀ k : ℕ,
        (zoHeavyBallMap (higherOrderOracle u ρ c f μ) η β_m)^[k] z₀ ∈
          Metric.closedBall (zEq, zEq) R ∧
        ‖(zoHeavyBallMap (higherOrderOracle u ρ c f μ) η β_m)^[k] z₀ - (zEq, zEq)‖ ≤
          β ‖z₀ - (zEq, zEq)‖ (k : ℝ) +
            γ (η * (κ_p * μ ^ (p - 1) * derivBound f xRef Δ₀ (rReg + μ * ρMax) p))) ∧
      Filter.Tendsto
        (fun μ ↦ γ (η * (κ_p * μ ^ (p - 1) * derivBound f xRef Δ₀ (rReg + μ * ρMax) p)))
        (𝓝[>] 0) (𝓝 0) :=
  ho_iss_general_of_map (heavyBallMap f η β_m)
    (fun μ ↦ zoHeavyBallMap (higherOrderOracle u ρ c f μ) η β_m) (zEq, zEq) Prod.fst inv hp hf
    hη ((heavyBallMap_eq_self_iff f hη.ne' β_m zEq).mpr hzEq)
    (continuousAt_heavyBallMap (hf.contDiff_of_le (m := 2) (by omega)) η β_m (zEq, zEq))
    hV hV_lip ht hu hρ_neg hc_neg hord₁ hord_odd hρMax hρ_bound hμMax
    (hball (Metric.mem_closedBall_self hV.pos_R.le))
    (fun _ hq ↦ hball (heavyBall_fst_mem_closedBall hq))
    (fun μ q ↦ norm_zoHeavyBall_sub_heavyBall f (higherOrderOracle u ρ c f μ) hη.le β_m q) hfin

/-- General local input-to-state stability transfer for Nesterov accelerated gradient iterates
driven by `designOracle`, assuming
`closedBall zEq ((1 + 2 * |β_m|) * R) ⊆ smoothRegion f xRef Δ₀ rReg`. -/
theorem rem_momentum_nesterov {d N t p : ℕ} {L η β_m R : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {zEq xRef : EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {α₁ α₂ α₃ : ℝ → ℝ}
    {u : Fin N → EuclideanSpace ℝ (Fin d)} {Δ₀ rReg μMax : ℝ} (hp : 3 ≤ p)
    (hf : IsSmoothObjective p L f) (hη : 0 < η) (hzEq : gradient f zEq = 0)
    (hV : HasLocalLyapunovCert (nesterovMap f η β_m) (zEq, zEq) R V α₁ α₂ α₃)
    (hV_lip : LocallyLipschitz V) (ht : 2 ≤ t) (hu : IsSphericalDesignVec t u) (hμMax : 0 < μMax)
    (hball : Metric.closedBall zEq ((1 + 2 * |β_m|) * R) ⊆ smoothRegion f xRef Δ₀ rReg)
    (hfin : HasFiniteDerivBounds f xRef Δ₀ (rReg + μMax) p) :
    ∃ μBar > (0 : ℝ), ∃ rBar > (0 : ℝ), ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      μBar ≤ μMax ∧ rBar ≤ R ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      (∀ z₀ ∈ Metric.closedBall (zEq, zEq) rBar, ∀ k : ℕ,
        (nesterovMap f η β_m)^[k] z₀ ∈ Metric.closedBall (zEq, zEq) R ∧
        ‖(nesterovMap f η β_m)^[k] z₀ - (zEq, zEq)‖ ≤ β ‖z₀ - (zEq, zEq)‖ (k : ℝ)) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ z₀ ∈ Metric.closedBall (zEq, zEq) rBar, ∀ k : ℕ,
        (zoNesterovMap (designOracle u f μ) η β_m)^[k] z₀ ∈ Metric.closedBall (zEq, zEq) R ∧
        ‖(zoNesterovMap (designOracle u f μ) η β_m)^[k] z₀ - (zEq, zEq)‖ ≤
          β ‖z₀ - (zEq, zEq)‖ (k : ℝ) +
            γ (η * (((d : ℝ) / 6) * μ ^ 2 * derivBound f xRef Δ₀ (rReg + μ) 3))) ∧
      Filter.Tendsto
        (fun μ ↦ γ (η * (((d : ℝ) / 6) * μ ^ 2 * derivBound f xRef Δ₀ (rReg + μ) 3)))
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hbMax, hb_nn, hb_le, hbias⟩ := designOracle_bias_bound_on_region hp hf.contDiff ht hu
    (hball (Metric.mem_closedBall_self (mul_nonneg (by positivity) hV.pos_R.le))) hfin
  exact iss_general_of_pert_aux (zoW := fun μ ↦ zoNesterovMap (designOracle u f μ) η β_m)
    _ 2 (by norm_num) hη ((nesterovMap_eq_self_iff f hη.ne' β_m zEq).mpr hzEq)
    (continuousAt_nesterovMap (hf.contDiff_of_le (m := 2) (by omega)) η β_m (zEq, zEq))
    hV hV_lip hμMax hbMax hb_nn hb_le fun μ hμ q hq ↦
    (norm_zoNesterov_sub_nesterov f _ hη.le β_m q).symm ▸ mul_le_mul_of_nonneg_left
      (hbias μ hμ _ (hball (nesterov_extrapolated_mem_closedBall hq))) hη.le

/-- Exponential local input-to-state stability transfer for Nesterov accelerated gradient iterates
driven by `designOracle`. -/
theorem rem_momentum_nesterov_exponential {d N t p : ℕ} {L η β_m R c₁ c₂ c : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {zEq xRef : EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : Fin N → EuclideanSpace ℝ (Fin d)} {Δ₀ rReg μMax : ℝ} (hp : 3 ≤ p)
    (hf : IsSmoothObjective p L f) (hη : 0 < η) (hzEq : gradient f zEq = 0)
    (hV : HasLocalQuadLyapunovCert (nesterovMap f η β_m) (zEq, zEq) R V c₁ c₂ c)
    (hV_lip : LocallyLipschitz V) (ht : 2 ≤ t) (hu : IsSphericalDesignVec t u) (hμMax : 0 < μMax)
    (hball : Metric.closedBall zEq ((1 + 2 * |β_m|) * R) ⊆ smoothRegion f xRef Δ₀ rReg)
    (hfin : HasFiniteDerivBounds f xRef Δ₀ (rReg + μMax) p) :
    ∃ μBar > (0 : ℝ), ∃ rBar > (0 : ℝ), ∃ γ : ℝ → ℝ,
      μBar ≤ μMax ∧ rBar ≤ R ∧ ODE.IsClassKL (expDecayKL c₁ c₂ c) ∧ ODE.IsClassK γ ∧
      (∀ z₀ ∈ Metric.closedBall (zEq, zEq) rBar, ∀ k : ℕ,
        (nesterovMap f η β_m)^[k] z₀ ∈ Metric.closedBall (zEq, zEq) R ∧
        ‖(nesterovMap f η β_m)^[k] z₀ - (zEq, zEq)‖ ≤
          expDecayKL c₁ c₂ c ‖z₀ - (zEq, zEq)‖ (k : ℝ)) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ z₀ ∈ Metric.closedBall (zEq, zEq) rBar, ∀ k : ℕ,
        (zoNesterovMap (designOracle u f μ) η β_m)^[k] z₀ ∈ Metric.closedBall (zEq, zEq) R ∧
        ‖(zoNesterovMap (designOracle u f μ) η β_m)^[k] z₀ - (zEq, zEq)‖ ≤
          expDecayKL c₁ c₂ c ‖z₀ - (zEq, zEq)‖ (k : ℝ) +
            γ (η * (((d : ℝ) / 6) * μ ^ 2 * derivBound f xRef Δ₀ (rReg + μ) 3))) ∧
      Filter.Tendsto
        (fun μ ↦ γ (η * (((d : ℝ) / 6) * μ ^ 2 * derivBound f xRef Δ₀ (rReg + μ) 3)))
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hbMax, hb_nn, hb_le, hbias⟩ := designOracle_bias_bound_on_region hp hf.contDiff ht hu
    (hball (Metric.mem_closedBall_self (mul_nonneg (by positivity) hV.pos_R.le))) hfin
  exact iss_exponential_of_pert_aux (zoW := fun μ ↦ zoNesterovMap (designOracle u f μ) η β_m)
    _ 2 (by norm_num) hη ((nesterovMap_eq_self_iff f hη.ne' β_m zEq).mpr hzEq)
    (continuousAt_nesterovMap (hf.contDiff_of_le (m := 2) (by omega)) η β_m (zEq, zEq))
    hV hV_lip hμMax hbMax hb_nn hb_le fun μ hμ q hq ↦
    (norm_zoNesterov_sub_nesterov f _ hη.le β_m q).symm ▸ mul_le_mul_of_nonneg_left
      (hbias μ hμ _ (hball (nesterov_extrapolated_mem_closedBall hq))) hη.le

/-- General local input-to-state stability transfer for Nesterov accelerated gradient iterates
driven by `higherOrderOracle`. -/
theorem rem_momentum_nesterov_ho {d N t R_st p : ℕ} {L η β_m R : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {zEq xRef : EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {α₁ α₂ α₃ : ℝ → ℝ}
    {u : Fin N → EuclideanSpace ℝ (Fin d)} {ρ c : Fin R_st → ℝ}
    (inv : Equiv.Perm (Fin R_st)) {Δ₀ rReg μMax ρMax : ℝ} (hp : 3 ≤ p)
    (hf : IsSmoothObjective p L f) (hη : 0 < η) (hzEq : gradient f zEq = 0)
    (hV : HasLocalLyapunovCert (nesterovMap f η β_m) (zEq, zEq) R V α₁ α₂ α₃)
    (hV_lip : LocallyLipschitz V) (ht : 2 ≤ t) (hu : IsSphericalDesignVec t u)
    (hρ_neg : ∀ r : Fin R_st, ρ (inv r) = -ρ r) (hc_neg : ∀ r : Fin R_st, c (inv r) = -c r)
    (hord₁ : ∑ r : Fin R_st, c r * ρ r = 1)
    (hord_odd : ∀ k : ℕ, Odd k → 3 ≤ k → k ≤ p - 1 → ∑ r : Fin R_st, c r * ρ r ^ k = 0)
    (hρMax : 0 ≤ ρMax) (hρ_bound : ∀ r : Fin R_st, |ρ r| ≤ ρMax) (hμMax : 0 < μMax)
    (hball : Metric.closedBall zEq ((1 + 2 * |β_m|) * R) ⊆ smoothRegion f xRef Δ₀ rReg)
    (hfin : HasFiniteDerivBounds f xRef Δ₀ (rReg + μMax * ρMax) p) :
    let κ_p := ((d : ℝ) / (Nat.factorial p : ℝ)) * ∑ r : Fin R_st, |c r| * |ρ r| ^ p
    ∃ μBar > (0 : ℝ), ∃ rBar > (0 : ℝ), ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      μBar ≤ μMax ∧ rBar ≤ R ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      (∀ z₀ ∈ Metric.closedBall (zEq, zEq) rBar, ∀ k : ℕ,
        (nesterovMap f η β_m)^[k] z₀ ∈ Metric.closedBall (zEq, zEq) R ∧
        ‖(nesterovMap f η β_m)^[k] z₀ - (zEq, zEq)‖ ≤ β ‖z₀ - (zEq, zEq)‖ (k : ℝ)) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μBar, ∀ z₀ ∈ Metric.closedBall (zEq, zEq) rBar, ∀ k : ℕ,
        (zoNesterovMap (higherOrderOracle u ρ c f μ) η β_m)^[k] z₀ ∈
          Metric.closedBall (zEq, zEq) R ∧
        ‖(zoNesterovMap (higherOrderOracle u ρ c f μ) η β_m)^[k] z₀ - (zEq, zEq)‖ ≤
          β ‖z₀ - (zEq, zEq)‖ (k : ℝ) +
            γ (η * (κ_p * μ ^ (p - 1) * derivBound f xRef Δ₀ (rReg + μ * ρMax) p))) ∧
      Filter.Tendsto
        (fun μ ↦ γ (η * (κ_p * μ ^ (p - 1) * derivBound f xRef Δ₀ (rReg + μ * ρMax) p)))
        (𝓝[>] 0) (𝓝 0) :=
  ho_iss_general_of_map (nesterovMap f η β_m)
    (fun μ ↦ zoNesterovMap (higherOrderOracle u ρ c f μ) η β_m) (zEq, zEq)
    (fun q ↦ q.1 + β_m • (q.1 - q.2)) inv hp hf hη
    ((nesterovMap_eq_self_iff f hη.ne' β_m zEq).mpr hzEq)
    (continuousAt_nesterovMap (hf.contDiff_of_le (m := 2) (by omega)) η β_m (zEq, zEq))
    hV hV_lip ht hu hρ_neg hc_neg hord₁ hord_odd hρMax hρ_bound hμMax
    (by simpa using hball (Metric.mem_closedBall_self (mul_nonneg (by positivity) hV.pos_R.le)))
    (fun _ hq ↦ hball (nesterov_extrapolated_mem_closedBall hq))
    (fun μ q ↦ norm_zoNesterov_sub_nesterov f (higherOrderOracle u ρ c f μ) hη.le β_m q) hfin

end MomentumMethods

end Papers.arxiv_2610_24373
end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grace Jolly, Rachel Nicks, Stefan Ruschel,
   Gulistan Iskenderoglu, and Stephen Coombes, "Phase oscillator networks with multiple and
   state-dependent delays: A framework for exploring white matter plasticity in neurodynamics",
   arXiv:2609.08619 (v1), https://arxiv.org/abs/2609.08619. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08619.Plasticity

/-!
# Metric-Distance Plasticity Linearization and 68-Node Connectome Witness

Extends `Papers.arxiv_2609_08619.Plasticity` to metric distance matrices (allowing zero diagonal
distances $d_{ii} = 0$):

1. `Papers.arxiv_2609_08619.expMode_plasticity_coupled_iff_of_ne_neg_alpha`: removes the
   $d_{ij} \neq 0$ hypothesis from the exponential-mode DDE/spectral bridge whenever $z \neq
   -\alpha$ by using the cleared-denominator Eq. (32).
2. `Papers.arxiv_2609_08619.exists_plasticPhaseLockedState_metric_witness`: instantiates a
   68-node Desikan--Killiany connectome witness on a genuine metric distance matrix
   ($d_{ii} = 0$, positivity off the diagonal, symmetry, triangle inequality), directly exercising
   `plasticityCharDet_zero_of_isPlasticPhaseLockedState` and
   `exists_ne_zero_coupledMode_iff_plasticityCharDet_eq_zero_of_isPlasticPhaseLockedState`.
-/

public section

namespace Papers.arxiv_2609_08619

private lemma exp_sub_real_eq' (z : ℂ) (t τ : ℝ) :
    Complex.exp (z * ((t - τ : ℝ) : ℂ)) =
      Complex.exp (-z * (τ : ℂ)) * Complex.exp (z * (t : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma complex_stateDep_linearized_rhs_expMode' (σ Ω : ℝ) {ι : Type*} [Fintype ι]
    (W vBar d : ι → ι → ℝ) (H : ℝ → ℝ) (ϕ : ι → ℝ)
    (u : ι → ℂ) (r : ι → ι → ℂ) (z : ℂ) (t : ℝ) (i : ι) :
    (∑ j : ι, ((σ * W i j *
          deriv H (phaseLagMatrix (fun i' j' ↦ d i' j' / vBar i' j') Ω ϕ i j) : ℝ) : ℂ) *
        (expMode u z (t - d i j / vBar i j) j - expMode u z t i -
          (Ω : ℂ) * (r i j * Complex.exp (z * (t : ℂ))))) =
      (∑ j : ι, (delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ z i j * u j -
          delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ 0 i j *
            (u i + (Ω : ℂ) * r i j))) * Complex.exp (z * (t : ℂ)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [delayJacobian_zero_apply, delayJacobian_apply]
  simp only [expMode_apply, exp_sub_real_eq']
  ring

/-- Cleared-denominator exponential-mode bridge without requiring $d_{ij} \neq 0$: for $\alpha
\neq 0$, $\overline{v}_{ij} \neq 0$, and $z \neq -\alpha$, a separable ansatz $\delta\theta_i(t)
= u_i \mathrm{e}^{z t}$ and $\delta v_{ij}(t) = w_{ij} \mathrm{e}^{z t}$ with delay amplitude
$r_{ij} = -(d_{ij} / \overline{v}_{ij}^2) w_{ij}$ solves the complexified linearized firing-rate
plasticity and state-dependent phase equations iff $d_{ij} w_{ij} = -\overline{v}_{ij}^2 r_{ij}$
(with $w_{ij} = 0$ when $d_{ij} = 0$) and $(u, r)$ solves the cleared-denominator Eq. (32) and
Eq. (33). -/
theorem expMode_plasticity_coupled_iff_of_ne_neg_alpha
    (σ : ℝ) {α : ℝ} (hα : α ≠ 0) (κ Ω : ℝ) {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) {vBar d : ι → ι → ℝ} (hvBar : ∀ i j : ι, vBar i j ≠ 0)
    (H : ℝ → ℝ) (ϕ : ι → ℝ) (u : ι → ℂ) (wAmp r : ι → ι → ℂ) {z : ℂ} (hz : z ≠ -(α : ℂ)) :
    ((∀ i j : ι, r i j = -((d i j / vBar i j ^ 2 : ℝ) : ℂ) * wAmp i j) ∧
      (∀ (t : ℝ) (i j : ι), HasDerivAt (fun s : ℝ ↦ wAmp i j * Complex.exp (z * (s : ℂ)))
          ((α : ℂ) * (-(wAmp i j * Complex.exp (z * (t : ℂ))) +
            (κ : ℂ) * ((Ω : ℂ) * (-((d i j / vBar i j ^ 2 : ℝ) : ℂ) *
                (wAmp i j * Complex.exp (z * (t : ℂ)))) +
              expMode u z t j - expMode u z (t - d i j / vBar i j) j))) t) ∧
      (∀ (t : ℝ) (i : ι), HasDerivAt (fun s : ℝ ↦ expMode u z s i) (∑ j : ι,
            ((σ * W i j *
                deriv H (phaseLagMatrix (fun i' j' ↦ d i' j' / vBar i' j') Ω ϕ i j) : ℝ) : ℂ) *
              (expMode u z (t - d i j / vBar i j) j - expMode u z t i -
                (Ω : ℂ) * (r i j * Complex.exp (z * (t : ℂ))))) t)) ↔
      ((∀ i j : ι, (d i j : ℂ) * wAmp i j = -((vBar i j ^ 2 : ℝ) : ℂ) * r i j ∧
          (d i j = 0 → wAmp i j = 0)) ∧
        (∀ i j : ι, -((vBar i j ^ 2 : ℝ) : ℂ) * (z / (α : ℂ) + 1) * r i j =
            (d i j : ℂ) * (κ : ℂ) * ((Ω : ℂ) * r i j +
              u j * (1 - Complex.exp (-z * ((d i j / vBar i j : ℝ) : ℂ))))) ∧
        (∀ i : ι, z * u i = ∑ j : ι,
          (delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ z i j * u j -
            delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ 0 i j *
              (u i + (Ω : ℂ) * r i j)))) := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hza : z + (α : ℂ) ≠ 0 := fun h ↦ hz (eq_neg_of_add_eq_zero_left h)
  have hderiv_w (t : ℝ) (i j : ι) :
      HasDerivAt (fun s : ℝ ↦ wAmp i j * Complex.exp (z * (s : ℂ)))
        (z * (wAmp i j * Complex.exp (z * (t : ℂ)))) t := by
    simpa only [expMode_apply] using hasDerivAt_expMode (fun _ : Unit ↦ wAmp i j) z t ()
  have hrel (i j : ι) :
      r i j = -((d i j / vBar i j ^ 2 : ℝ) : ℂ) * wAmp i j ∧ (d i j = 0 → wAmp i j = 0) ↔
        (d i j : ℂ) * wAmp i j = -((vBar i j ^ 2 : ℝ) : ℂ) * r i j ∧
          (d i j = 0 → wAmp i j = 0) := by
    have hvne : ((vBar i j ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (hvBar i j))
    have hmulv : ((vBar i j ^ 2 : ℝ) : ℂ) * ((d i j / vBar i j ^ 2 : ℝ) : ℂ) = (d i j : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr (hvBar i j)]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩
    · rw [h1]; linear_combination -wAmp i j * hmulv
    · exact mul_left_cancel₀ hvne (by linear_combination h1 + wAmp i j * hmulv)
  constructor
  · rintro ⟨hrw, hw, hu⟩
    have hd0_w : ∀ i j : ι, d i j = 0 → wAmp i j = 0 := by
      intro i j hd0
      have h0 := (hderiv_w 0 i j).unique (hw 0 i j)
      have hr0 : r i j = 0 := by
        rw [hrw i j, hd0, zero_div, Complex.ofReal_zero, neg_zero, zero_mul]
      have hsub : -((d i j / vBar i j ^ 2 : ℝ) : ℂ) * (wAmp i j * Complex.exp (z * (0 : ℂ))) =
          r i j := by rw [hrw i j]; simp
      simp only [hd0, zero_div, Complex.ofReal_zero, neg_zero, zero_mul,
        mul_zero, Complex.exp_zero, mul_one, expMode_apply, sub_self] at h0
      exact (mul_eq_zero.mp (by linear_combination h0 : (z + (α : ℂ)) * wAmp i j = 0)).resolve_left
        hza
    refine ⟨fun i j ↦ (hrel i j).mp ⟨hrw i j, hd0_w i j⟩, fun i j ↦ ?_, fun i ↦ ?_⟩
    · have h0 := (hderiv_w 0 i j).unique (hw 0 i j)
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, expMode_apply,
        zero_sub] at h0
      have hdiv := congrArg (fun x : ℂ ↦ (d i j : ℂ) * (x / (α : ℂ))) h0
      rw [mul_div_cancel_left₀ _ hαc] at hdiv
      have hdw : (d i j : ℂ) * wAmp i j = -((vBar i j ^ 2 : ℝ) : ℂ) * r i j :=
        ((hrel i j).mp ⟨hrw i j, hd0_w i j⟩).1
      have hr_eq : -((d i j / vBar i j ^ 2 : ℝ) : ℂ) * wAmp i j = r i j := (hrw i j).symm
      have hexp_eq : Complex.exp (z * ((-(d i j / vBar i j) : ℝ) : ℂ)) =
          Complex.exp (-z * ((d i j / vBar i j : ℝ) : ℂ)) := by congr 1; push_cast; ring
      rw [hr_eq, hexp_eq] at hdiv
      linear_combination hdiv - (z / (α : ℂ) + 1) * hdw
    · have h0 := (hasDerivAt_expMode u z 0 i).unique (hu 0 i)
      rw [complex_stateDep_linearized_rhs_expMode'] at h0
      simpa only [expMode_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using h0
  · rintro ⟨hdw, hr, hu⟩
    have hrw : ∀ i j : ι, r i j = -((d i j / vBar i j ^ 2 : ℝ) : ℂ) * wAmp i j :=
      fun i j ↦ ((hrel i j).mpr (hdw i j)).1
    refine ⟨hrw, fun t i j ↦ ?_, fun t i ↦ ?_⟩
    · refine (hderiv_w t i j).congr_deriv ?_
      simp only [expMode_apply, exp_sub_real_eq']
      have hr_eq : -((d i j / vBar i j ^ 2 : ℝ) : ℂ) * (wAmp i j * Complex.exp (z * (t : ℂ))) =
          r i j * Complex.exp (z * (t : ℂ)) := by rw [← mul_assoc, ← hrw i j]
      rw [hr_eq]
      by_cases hd0 : d i j = 0
      · have hw0 := (hdw i j).2 hd0
        have hr0 : r i j = 0 := by rw [hrw i j, hw0, mul_zero]
        simp [hd0, hw0, hr0]
      · have hdc : (d i j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0
        have hzα : (α : ℂ) * (z / (α : ℂ) + 1) = z + (α : ℂ) := by
          rw [mul_add, mul_one, mul_div_cancel₀ _ hαc]
        have hmul := congrArg (fun x : ℂ ↦ (α : ℂ) * (x * Complex.exp (z * (t : ℂ)))) (hr i j)
        rw [show (α : ℂ) * (-((vBar i j ^ 2 : ℝ) : ℂ) * (z / (α : ℂ) + 1) * r i j *
              Complex.exp (z * (t : ℂ))) =
            -((vBar i j ^ 2 : ℝ) : ℂ) * r i j * Complex.exp (z * (t : ℂ)) *
              ((α : ℂ) * (z / (α : ℂ) + 1)) by ring, hzα] at hmul
        have hdw_eq := (hdw i j).1
        have hmain :
            (d i j : ℂ) * (z * (wAmp i j * Complex.exp (z * (t : ℂ)))) =
              (d i j : ℂ) * ((α : ℂ) * (-(wAmp i j * Complex.exp (z * (t : ℂ))) +
                (κ : ℂ) * ((Ω : ℂ) * (r i j * Complex.exp (z * (t : ℂ))) +
                  u j * Complex.exp (z * (t : ℂ)) -
                  Complex.exp (-z * ((d i j / vBar i j : ℝ) : ℂ)) *
                    (u j * Complex.exp (z * (t : ℂ)))))) := by
          linear_combination hmul + (z + (α : ℂ)) * Complex.exp (z * (t : ℂ)) * hdw_eq
        exact mul_left_cancel₀ hdc (by linear_combination hmain)
    · refine (hasDerivAt_expMode u z t i).congr_deriv ?_
      rw [complex_stateDep_linearized_rhs_expMode', ← hu i, expMode_apply]
      ring

/-- Non-degenerate 68-node Desikan--Killiany connectome witness on a metric distance matrix
($d_{ii} = 0$, strictly positive off-diagonal distances, symmetry, triangle inequality): directly
exercises `plasticityCharDet_zero_of_isPlasticPhaseLockedState` and
`exists_ne_zero_coupledMode_iff_plasticityCharDet_eq_zero_of_isPlasticPhaseLockedState` without
requiring off-diagonal-only restrictions. -/
theorem exists_plasticPhaseLockedState_metric_witness :
    ∃ (ω σ α κ : ℝ) (W v₀ d : Fin 68 → Fin 68 → ℝ) (H : ℝ → ℝ)
      (Ω : ℝ) (ϕ : Fin 68 → ℝ) (vBar : Fin 68 → Fin 68 → ℝ),
      0 < ω ∧ 0 < σ ∧ 0 < α ∧ 0 < κ ∧
      (∀ i j : Fin 68, W i j = W j i) ∧ (∀ i j : Fin 68, i ≠ j → 0 < W i j) ∧
      (∀ i : Fin 68, d i i = 0) ∧ (∀ i j : Fin 68, i ≠ j → 0 < d i j) ∧
      (∀ i j : Fin 68, d i j = d j i) ∧
      (∀ i j k : Fin 68, d i k ≤ d i j + d j k) ∧
      (∀ i j : Fin 68, 0 < v₀ i j) ∧ (∀ i j : Fin 68, v₀ i j ≤ vBar i j) ∧
      IsPlasticPhaseLockedState ω σ κ W v₀ d H Ω ϕ vBar ∧
      (∀ (t : ℝ) (i j : Fin 68),
        functionalConnectivity (phaseLockedTrajectory Ω ϕ t) i j = 1) ∧
      plasticityCharDet σ α κ Ω W vBar d H ϕ 0 = 0 ∧
      (∀ (z : ℂ), 0 ≤ z.re → ∀ i j : Fin 68,
        plasticityClearedDenom α κ Ω (vBar i j) (d i j) z ≠ 0) ∧
      (∀ (z : ℂ), 0 ≤ z.re →
        ((∃ (u : Fin 68 → ℂ) (r : Fin 68 → Fin 68 → ℂ), (u, r) ≠ 0 ∧
            (∀ i j : Fin 68, -((vBar i j ^ 2 : ℝ) : ℂ) * (z / (α : ℂ) + 1) * r i j =
                (d i j : ℂ) * (κ : ℂ) * ((Ω : ℂ) * r i j +
                  u j * (1 - Complex.exp (-z * ((d i j / vBar i j : ℝ) : ℂ))))) ∧
            (∀ i : Fin 68, z * u i = ∑ j : Fin 68,
              (delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ z i j * u j -
                delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ 0 i j *
                  (u i + (Ω : ℂ) * r i j)))) ↔
          plasticityCharDet σ α κ Ω W vBar d H ϕ z = 0)) := by
  let W : Fin 68 → Fin 68 → ℝ := fun i j ↦ if i = j then 0 else (1 / 67 : ℝ)
  let v₀ : Fin 68 → Fin 68 → ℝ := fun _ _ ↦ 1
  let d : Fin 68 → Fin 68 → ℝ := fun i j ↦ if i = j then 0 else Real.pi
  let vBar : Fin 68 → Fin 68 → ℝ := fun i j ↦ if i = j then 1 else 2
  let ϕ : Fin 68 → ℝ := fun _ ↦ 0
  have hd_nonneg : ∀ i j : Fin 68, 0 ≤ d i j := fun i j ↦ by
    by_cases h : i = j <;> simp [d, h, Real.pi_pos.le]
  have hvle : ∀ i j : Fin 68, v₀ i j ≤ vBar i j := fun i j ↦ by
    by_cases h : i = j <;> simp [v₀, vBar, h]
  have hlock : IsPlasticPhaseLockedState (1 / 2) (1 / 2) (2 / Real.pi) W v₀ d
      (biharmonic 0 0) 1 ϕ vBar := by
    refine ⟨fun i j ↦ by by_cases h : i = j <;> simp [vBar, h], fun i j ↦ ?_, fun i ↦ ?_⟩
    · by_cases h : i = j
      · simp [v₀, d, vBar, h]
      · simp only [v₀, d, vBar, h, ↓reduceIte]; field_simp [Real.pi_ne_zero]; norm_num
    · have hH : biharmonic 0 0 (-(Real.pi / 2)) = 1 := by
        rw [biharmonic_def, show 2 * -(Real.pi / 2) = -Real.pi by ring,
          sub_zero, Real.sin_neg, Real.sin_pi_div_two, Real.sin_neg, Real.sin_pi]; ring
      have hsum : (∑ j : Fin 68, W i j) = 1 := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ W i j) (Finset.mem_univ i),
          show W i i = 0 by simp [W], zero_add]
        have hconst : ∑ j ∈ Finset.univ.erase i, W i j = ∑ _ ∈ Finset.univ.erase i, (1 / 67 : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ by simp [W, (Finset.ne_of_mem_erase hj).symm]
        rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_fin, nsmul_eq_mul]; norm_num
      have hfac : (∑ j : Fin 68, W i j * biharmonic 0 0 (ϕ j - ϕ i - 1 * d i j / vBar i j)) =
          ∑ j : Fin 68, W i j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i = j
        · simp [W, hij]
        · simp only [ϕ, d, vBar, hij, ↓reduceIte, sub_self, zero_sub]
          rw [show -(1 * Real.pi / 2) = -(Real.pi / 2) by ring, hH, mul_one]
      rw [hfac, hsum]; norm_num
  refine ⟨1 / 2, 1 / 2, 1 / 10, 2 / Real.pi, W, v₀, d, biharmonic 0 0, 1, ϕ, vBar,
    by norm_num, by norm_num, by norm_num, div_pos zero_lt_two Real.pi_pos,
    fun i j ↦ by simp [W, eq_comm], fun i j hij ↦ by simp [W, hij],
    fun i ↦ by simp [d], fun i j hij ↦ by simp [d, hij, Real.pi_pos],
    fun i j ↦ by simp [d, eq_comm], fun i j k ↦ ?_,
    fun _ _ ↦ zero_lt_one, hvle, hlock, fun t i j ↦ ?_, ?_, fun z hz i j ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hik : i = k
    · subst hik; simp only [d, ↓reduceIte]; exact add_nonneg (hd_nonneg i j) (hd_nonneg j i)
    · by_cases hij : i = j
      · subst hij; simp [d, hik]
      · simp only [d, hik, hij, ↓reduceIte]; linarith [hd_nonneg j k]
  · rw [functionalConnectivity_phaseLockedTrajectory]
    simp only [ϕ, functionalConnectivity_def, sub_self, Real.cos_zero]; norm_num
  · exact plasticityCharDet_zero_of_isPlasticPhaseLockedState hlock (by norm_num) hd_nonneg
      (fun _ _ ↦ zero_lt_one) hvle
  · exact plasticityClearedDenom_ne_zero_of_re_nonneg (by norm_num) (hd_nonneg i j) zero_lt_one
      (hvle i j) (hlock.2.1 i j) hz
  · exact exists_ne_zero_coupledMode_iff_plasticityCharDet_eq_zero_of_isPlasticPhaseLockedState
      hlock (by norm_num) hd_nonneg (fun _ _ ↦ zero_lt_one) hvle (by linarith)

end Papers.arxiv_2609_08619

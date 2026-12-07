module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, "Equilibrium stability
   for a continuous time scale with discrete uniform gaps", arXiv:2606.02635,
   https://arxiv.org/abs/2606.02635. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02635.NablaExp

/-!
# Lyapunov Equilibrium Stability and Hyers–Ulam Stability on `ℙ_{α, β}`

This module defines Lyapunov equilibrium stability, asymptotic stability, and instability for the
homogeneous linear delta and nabla dynamic equations on `ℙ_{α, β}`, proves the master step-base
modulus characterizations (`‖deltaBase α β lam‖ < 1`, `≤ 1`, `> 1`, and similarly for `nablaBase`),
and defines Hyers–Ulam stability (`HasNablaHUSConstant`, `IsNablaHyersUlamStable`, and
`IsBestNablaHUSConstant`) for the nabla dynamic equation.

## Main declarations

- `Papers.arxiv_2606_02635.IsDeltaStable`,
  `Papers.arxiv_2606_02635.IsDeltaAsymptoticallyStable`,
  `Papers.arxiv_2606_02635.IsDeltaUnstable`,
  `Papers.arxiv_2606_02635.isDeltaAsymptoticallyStable_iff_norm_deltaBase_lt_one`,
  `Papers.arxiv_2606_02635.isDeltaStable_iff_norm_deltaBase_le_one`,
  `Papers.arxiv_2606_02635.isDeltaUnstable_iff_one_lt_norm_deltaBase`: Lyapunov equilibrium
  stability definitions and step-base modulus criteria for `x^Δ(t) = λ x(t)`.
- `Papers.arxiv_2606_02635.IsNablaStable`,
  `Papers.arxiv_2606_02635.IsNablaAsymptoticallyStable`,
  `Papers.arxiv_2606_02635.IsNablaUnstable`,
  `Papers.arxiv_2606_02635.isNablaAsymptoticallyStable_iff_norm_nablaBase_lt_one`,
  `Papers.arxiv_2606_02635.isNablaStable_iff_norm_nablaBase_le_one`,
  `Papers.arxiv_2606_02635.isNablaUnstable_iff_one_lt_norm_nablaBase`: Lyapunov equilibrium
  stability definitions and step-base modulus criteria for `x^∇(t) = λ x(t)`.
- `Papers.arxiv_2606_02635.IsLdContinuous`,
  `Papers.arxiv_2606_02635.HasNablaHUSConstant`,
  `Papers.arxiv_2606_02635.IsNablaHyersUlamStable`,
  `Papers.arxiv_2606_02635.IsBestNablaHUSConstant`: left-dense continuity (`C_ld`),
  Hyers–Ulam stability predicates, and best-constant API for `x^∇(t) = λ x(t)`.

## Source correspondence

Corresponds to `Equilibrium-DashGap.tex`:
- Section 1, Definition 1.1 (`Equilibrium Stability`): `IsDeltaStable`,
  `IsDeltaAsymptoticallyStable`, `IsDeltaUnstable`.
- Section 2, Remark 2.4: `IsNablaStable`, `IsNablaAsymptoticallyStable`,
  `IsNablaUnstable`.
- Section 3, Theorems 3.1 & 3.3 (step-base modulus equivalence):
  `isDeltaAsymptoticallyStable_iff_norm_deltaBase_lt_one`,
  `isDeltaStable_iff_norm_deltaBase_le_one`, `isDeltaUnstable_iff_one_lt_norm_deltaBase`,
  `isNablaAsymptoticallyStable_iff_norm_nablaBase_lt_one`,
  `isNablaStable_iff_norm_nablaBase_le_one`, `isNablaUnstable_iff_one_lt_norm_nablaBase`.
- Section 4, Definition 4.1 (`Hyers--Ulam Stability`):
  `HasNablaHUSConstant`, `IsNablaHyersUlamStable`, `IsBestNablaHUSConstant`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped Topology

namespace Papers.arxiv_2606_02635

/-! ### 1. Equilibrium Stability and Master Base-Modulus Criteria -/

/-- Lyapunov stability of the trivial equilibrium solution of `x^Δ(t) = λ x(t)` on
`timeScale α β`. -/
def IsDeltaStable (α β : ℝ) (lam : ℂ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ℂ, IsDeltaSolution α β lam x → ‖x 0‖ < δ →
    ∀ t ∈ timeScale α β, ‖x t‖ < ε

theorem isDeltaStable_def (α β : ℝ) (lam : ℂ) :
    IsDeltaStable α β lam =
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ℂ, IsDeltaSolution α β lam x → ‖x 0‖ < δ →
        ∀ t ∈ timeScale α β, ‖x t‖ < ε := by rfl

/-- Asymptotic stability condition for `x^Δ(t) = λ x(t)` on `timeScale α β` matching the source
formulation (`∃ δ > 0` such that `‖x 0‖ < δ` implies `‖x t‖ → 0` along `timeScale α β`). -/
def IsDeltaAsymptoticallyStable (α β : ℝ) (lam : ℂ) : Prop :=
  ∃ δ > 0, ∀ x : ℝ → ℂ, IsDeltaSolution α β lam x → ‖x 0‖ < δ →
    Filter.Tendsto (fun t ↦ ‖x t‖) (Filter.atTop ⊓ Filter.principal (timeScale α β)) (𝓝 0)

theorem isDeltaAsymptoticallyStable_def (α β : ℝ) (lam : ℂ) :
    IsDeltaAsymptoticallyStable α β lam =
      ∃ δ > 0, ∀ x : ℝ → ℂ, IsDeltaSolution α β lam x → ‖x 0‖ < δ →
        Filter.Tendsto (fun t ↦ ‖x t‖)
          (Filter.atTop ⊓ Filter.principal (timeScale α β)) (𝓝 0) := by rfl

/-- Instability of the trivial equilibrium solution of `x^Δ(t) = λ x(t)` on `timeScale α β`. -/
def IsDeltaUnstable (α β : ℝ) (lam : ℂ) : Prop :=
  ¬ IsDeltaStable α β lam

theorem isDeltaUnstable_def (α β : ℝ) (lam : ℂ) :
    IsDeltaUnstable α β lam = ¬ IsDeltaStable α β lam := by rfl

/-- Lyapunov stability of the trivial equilibrium solution of `x^∇(t) = λ x(t)` on
`timeScale α β`. -/
def IsNablaStable (α β : ℝ) (lam : ℂ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ℂ, IsNablaSolution α β lam x → ‖x 0‖ < δ →
    ∀ t ∈ timeScale α β, ‖x t‖ < ε

theorem isNablaStable_def (α β : ℝ) (lam : ℂ) :
    IsNablaStable α β lam =
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ℂ, IsNablaSolution α β lam x → ‖x 0‖ < δ →
        ∀ t ∈ timeScale α β, ‖x t‖ < ε := by rfl

/-- Asymptotic stability condition for `x^∇(t) = λ x(t)` on `timeScale α β`. -/
def IsNablaAsymptoticallyStable (α β : ℝ) (lam : ℂ) : Prop :=
  ∃ δ > 0, ∀ x : ℝ → ℂ, IsNablaSolution α β lam x → ‖x 0‖ < δ →
    Filter.Tendsto (fun t ↦ ‖x t‖) (Filter.atTop ⊓ Filter.principal (timeScale α β)) (𝓝 0)

theorem isNablaAsymptoticallyStable_def (α β : ℝ) (lam : ℂ) :
    IsNablaAsymptoticallyStable α β lam =
      ∃ δ > 0, ∀ x : ℝ → ℂ, IsNablaSolution α β lam x → ‖x 0‖ < δ →
        Filter.Tendsto (fun t ↦ ‖x t‖)
          (Filter.atTop ⊓ Filter.principal (timeScale α β)) (𝓝 0) := by rfl

/-- Instability of the trivial equilibrium solution of `x^∇(t) = λ x(t)` on `timeScale α β`. -/
def IsNablaUnstable (α β : ℝ) (lam : ℂ) : Prop :=
  ¬ IsNablaStable α β lam

theorem isNablaUnstable_def (α β : ℝ) (lam : ℂ) :
    IsNablaUnstable α β lam = ¬ IsNablaStable α β lam := by rfl

private theorem norm_cexp_offset_le {α j : ℝ} (lam : ℂ) (hj : j ∈ Set.Icc 0 α) :
    ‖Complex.exp (lam * (j : ℂ))‖ ≤ Real.exp (|lam.re| * α) := by
  rw [Complex.norm_exp]
  have hre : (lam * (j : ℂ)).re = lam.re * j := by simp [Complex.mul_re]
  rw [hre]
  refine Real.exp_le_exp.mpr ?_
  calc
    lam.re * j ≤ |lam.re| * j := mul_le_mul_of_nonneg_right (le_abs_self _) hj.1
    _ ≤ |lam.re| * α := mul_le_mul_of_nonneg_left hj.2 (abs_nonneg _)

private theorem tendsto_mul_period_atTop_timeScale {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) * (α + β)) Filter.atTop
      (Filter.atTop ⊓ Filter.principal (timeScale α β)) := by
  have hαβ : 0 < α + β := by linarith
  refine Filter.tendsto_inf.mpr ⟨?_, ?_⟩
  · exact Filter.Tendsto.atTop_mul_const hαβ tendsto_natCast_atTop_atTop
  · rw [Filter.tendsto_principal]
    exact Filter.Eventually.of_forall (mul_period_mem_timeScale hα.le)

/-- Master modulus characterization of asymptotic stability for the delta equation:
`IsDeltaAsymptoticallyStable α β lam ↔ ‖deltaBase α β lam‖ < 1`. -/
theorem isDeltaAsymptoticallyStable_iff_norm_deltaBase_lt_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (lam : ℂ) :
    IsDeltaAsymptoticallyStable α β lam ↔ ‖deltaBase α β lam‖ < 1 := by
  constructor
  · rintro ⟨δ, hδ, hstab⟩
    by_contra hge
    push Not at hge
    let c : ℝ := δ / 2
    have hc_pos : 0 < c := half_pos hδ
    let x : ℝ → ℂ := fun t ↦ (c : ℂ) * deltaExp α β lam t
    have hx_sol : IsDeltaSolution α β lam x := isDeltaSolution_mul_deltaExp hα hβ lam (c : ℂ)
    have hx0 : ‖x 0‖ < δ := by
      dsimp [x, c]
      rw [deltaExp_zero, mul_one, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      exact half_lt_self hδ
    have htend := (hstab x hx_sol hx0).comp (tendsto_mul_period_atTop_timeScale hα hβ)
    have hge_c : ∀ k : ℕ, c ≤ ‖x ((k : ℝ) * (α + β))‖ := by
      intro k
      dsimp [x]
      rw [deltaExp_step hα hβ lam k, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le]
      exact le_mul_of_one_le_right hc_pos.le (one_le_pow₀ hge)
    have hc_le_zero : c ≤ 0 :=
      ge_of_tendsto htend (Filter.Eventually.of_forall hge_c)
    linarith
  · intro hlt
    refine ⟨1, zero_lt_one, fun x hx _ ↦ ?_⟩
    have hx_eq := (isDeltaSolution_iff_eq_mul_deltaExp hα hβ lam x).mp hx
    let M := ‖x 0‖ * Real.exp (|lam.re| * α)
    have hbound : ∀ᶠ t in Filter.atTop ⊓ Filter.principal (timeScale α β),
        ‖x t‖ ≤ M * ‖deltaBase α β lam‖ ^ stepIndex α β t := by
      refine Filter.mem_inf_of_right ?_
      rw [Filter.mem_principal]
      intro t ht
      dsimp only [Set.mem_ofPred_eq]
      have hj := stepOffset_mem_Icc hα hβ ht
      rw [hx_eq t ht]
      conv_lhs => rw [← stepIndex_mul_add_stepOffset α β t]
      rw [deltaExp_add_offset hα hβ lam _ hj, norm_mul, norm_mul, norm_pow]
      have hexp_le := norm_cexp_offset_le lam hj
      calc
        ‖x 0‖ * (‖deltaBase α β lam‖ ^ stepIndex α β t *
            ‖Complex.exp (lam * ↑(stepOffset α β t))‖)
            ≤ ‖x 0‖ * (‖deltaBase α β lam‖ ^ stepIndex α β t * Real.exp (|lam.re| * α)) := by
              gcongr
        _ = M * ‖deltaBase α β lam‖ ^ stepIndex α β t := by dsimp [M]; ring
    have hzero : Filter.Tendsto (fun t ↦ M * ‖deltaBase α β lam‖ ^ stepIndex α β t)
        (Filter.atTop ⊓ Filter.principal (timeScale α β)) (𝓝 0) := by
      simpa [mul_zero] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).comp
          (tendsto_stepIndex_atTop hα hβ)).const_mul M
    exact squeeze_zero' (Filter.Eventually.of_forall (fun _ ↦ norm_nonneg _)) hbound hzero

/-- Master modulus characterization of stability for the delta equation:
`IsDeltaStable α β lam ↔ ‖deltaBase α β lam‖ ≤ 1`. -/
theorem isDeltaStable_iff_norm_deltaBase_le_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam : ℂ) :
    IsDeltaStable α β lam ↔ ‖deltaBase α β lam‖ ≤ 1 := by
  constructor
  · intro hstab
    by_contra hgt
    push Not at hgt
    obtain ⟨δ, hδ, hδ_spec⟩ := hstab 1 zero_lt_one
    let c : ℝ := δ / 2
    have hc_pos : 0 < c := half_pos hδ
    let x : ℝ → ℂ := fun t ↦ (c : ℂ) * deltaExp α β lam t
    have hx_sol : IsDeltaSolution α β lam x := isDeltaSolution_mul_deltaExp hα hβ lam (c : ℂ)
    have hx0 : ‖x 0‖ < δ := by
      dsimp [x, c]
      rw [deltaExp_zero, mul_one, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      exact half_lt_self hδ
    have hpow_unbdd : Filter.Tendsto (fun k : ℕ ↦ c * ‖deltaBase α β lam‖ ^ k)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc_pos (tendsto_pow_atTop_atTop_of_one_lt hgt)
    obtain ⟨k, hk⟩ := (hpow_unbdd.eventually_gt_atTop 1).exists
    have hlt_one := hδ_spec x hx_sol hx0 ((k : ℝ) * (α + β)) (mul_period_mem_timeScale hα.le k)
    dsimp [x] at hlt_one
    rw [deltaExp_step hα hβ lam k, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le] at hlt_one
    linarith
  · intro hle ε hε
    let M := Real.exp (|lam.re| * α)
    have hM_pos : 0 < M := Real.exp_pos _
    refine ⟨ε / M, div_pos hε hM_pos, fun x hx hx0 t ht ↦ ?_⟩
    have hx_eq := (isDeltaSolution_iff_eq_mul_deltaExp hα hβ lam x).mp hx t ht
    have hj := stepOffset_mem_Icc hα hβ ht
    rw [hx_eq]
    conv_lhs => rw [← stepIndex_mul_add_stepOffset α β t]
    rw [deltaExp_add_offset hα hβ lam _ hj, norm_mul, norm_mul, norm_pow]
    have hpow_le : ‖deltaBase α β lam‖ ^ stepIndex α β t ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) hle
    have hexp_le : ‖Complex.exp (lam * (stepOffset α β t : ℂ))‖ ≤ M := norm_cexp_offset_le lam hj
    have hprod_le : ‖deltaBase α β lam‖ ^ stepIndex α β t *
        ‖Complex.exp (lam * (stepOffset α β t : ℂ))‖ ≤ M := by
      calc
        ‖deltaBase α β lam‖ ^ stepIndex α β t * ‖Complex.exp (lam * (stepOffset α β t : ℂ))‖
            ≤ 1 * M := mul_le_mul hpow_le hexp_le (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    calc
      ‖x 0‖ * (‖deltaBase α β lam‖ ^ stepIndex α β t *
          ‖Complex.exp (lam * (stepOffset α β t : ℂ))‖)
          ≤ ‖x 0‖ * M := mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
      _ < (ε / M) * M := mul_lt_mul_of_pos_right hx0 hM_pos
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'

/-- Master modulus characterization of instability for the delta equation:
`IsDeltaUnstable α β lam ↔ 1 < ‖deltaBase α β lam‖`. -/
theorem isDeltaUnstable_iff_one_lt_norm_deltaBase {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam : ℂ) :
    IsDeltaUnstable α β lam ↔ 1 < ‖deltaBase α β lam‖ := by
  rw [IsDeltaUnstable, isDeltaStable_iff_norm_deltaBase_le_one hα hβ lam, not_le]

/-- Asymptotic stability implies Lyapunov stability for the delta dynamic equation. -/
theorem IsDeltaAsymptoticallyStable.isDeltaStable {α β : ℝ} {lam : ℂ} (hα : 0 < α) (hβ : 0 < β)
    (h : IsDeltaAsymptoticallyStable α β lam) : IsDeltaStable α β lam := by
  rw [isDeltaStable_iff_norm_deltaBase_le_one hα hβ lam]
  exact ((isDeltaAsymptoticallyStable_iff_norm_deltaBase_lt_one hα hβ lam).mp h).le

/-- Master modulus characterization of asymptotic stability for the nabla equation when
`lam ≠ 1 / β`: `IsNablaAsymptoticallyStable α β lam ↔ ‖nablaBase α β lam‖ < 1`. -/
theorem isNablaAsymptoticallyStable_iff_norm_nablaBase_lt_one {α β : ℝ} {lam : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : lam ≠ 1 / (β : ℂ)) :
    IsNablaAsymptoticallyStable α β lam ↔ ‖nablaBase α β lam‖ < 1 := by
  constructor
  · rintro ⟨δ, hδ, hstab⟩
    by_contra hge
    push Not at hge
    let c : ℝ := δ / 2
    have hc_pos : 0 < c := half_pos hδ
    let x : ℝ → ℂ := fun t ↦ (c : ℂ) * nablaExp α β lam t
    have hx_sol : IsNablaSolution α β lam x :=
      isNablaSolution_mul_nablaExp hα hβ hlam (c : ℂ)
    have hx0 : ‖x 0‖ < δ := by
      dsimp [x, c]
      rw [nablaExp_zero, mul_one, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      exact half_lt_self hδ
    have htend := (hstab x hx_sol hx0).comp (tendsto_mul_period_atTop_timeScale hα hβ)
    have hge_c : ∀ k : ℕ, c ≤ ‖x ((k : ℝ) * (α + β))‖ := by
      intro k
      dsimp [x]
      rw [nablaExp_step hα hβ lam k, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le]
      exact le_mul_of_one_le_right hc_pos.le (one_le_pow₀ hge)
    have hc_le_zero : c ≤ 0 :=
      ge_of_tendsto htend (Filter.Eventually.of_forall hge_c)
    linarith
  · intro hlt
    refine ⟨1, zero_lt_one, fun x hx _ ↦ ?_⟩
    have hx_eq := (isNablaSolution_iff_eq_mul_nablaExp hα hβ hlam x).mp hx
    let M := ‖x 0‖ * Real.exp (|lam.re| * α)
    have hbound : ∀ᶠ t in Filter.atTop ⊓ Filter.principal (timeScale α β),
        ‖x t‖ ≤ M * ‖nablaBase α β lam‖ ^ stepIndex α β t := by
      refine Filter.mem_inf_of_right ?_
      rw [Filter.mem_principal]
      intro t ht
      dsimp only [Set.mem_ofPred_eq]
      have hj := stepOffset_mem_Icc hα hβ ht
      rw [hx_eq t ht]
      conv_lhs => rw [← stepIndex_mul_add_stepOffset α β t]
      rw [nablaExp_add_offset hα hβ lam _ hj, norm_mul, norm_mul, norm_pow]
      have hexp_le := norm_cexp_offset_le lam hj
      calc
        ‖x 0‖ * (‖nablaBase α β lam‖ ^ stepIndex α β t *
            ‖Complex.exp (lam * ↑(stepOffset α β t))‖)
            ≤ ‖x 0‖ * (‖nablaBase α β lam‖ ^ stepIndex α β t * Real.exp (|lam.re| * α)) := by
              gcongr
        _ = M * ‖nablaBase α β lam‖ ^ stepIndex α β t := by dsimp [M]; ring
    have hzero : Filter.Tendsto (fun t ↦ M * ‖nablaBase α β lam‖ ^ stepIndex α β t)
        (Filter.atTop ⊓ Filter.principal (timeScale α β)) (𝓝 0) := by
      simpa [mul_zero] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).comp
          (tendsto_stepIndex_atTop hα hβ)).const_mul M
    exact squeeze_zero' (Filter.Eventually.of_forall (fun _ ↦ norm_nonneg _)) hbound hzero

/-- Master modulus characterization of stability for the nabla equation when `lam ≠ 1 / β`:
`IsNablaStable α β lam ↔ ‖nablaBase α β lam‖ ≤ 1`. -/
theorem isNablaStable_iff_norm_nablaBase_le_one {α β : ℝ} {lam : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : lam ≠ 1 / (β : ℂ)) :
    IsNablaStable α β lam ↔ ‖nablaBase α β lam‖ ≤ 1 := by
  constructor
  · intro hstab
    by_contra hgt
    push Not at hgt
    obtain ⟨δ, hδ, hδ_spec⟩ := hstab 1 zero_lt_one
    let c : ℝ := δ / 2
    have hc_pos : 0 < c := half_pos hδ
    let x : ℝ → ℂ := fun t ↦ (c : ℂ) * nablaExp α β lam t
    have hx_sol : IsNablaSolution α β lam x :=
      isNablaSolution_mul_nablaExp hα hβ hlam (c : ℂ)
    have hx0 : ‖x 0‖ < δ := by
      dsimp [x, c]
      rw [nablaExp_zero, mul_one, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      exact half_lt_self hδ
    have hpow_unbdd : Filter.Tendsto (fun k : ℕ ↦ c * ‖nablaBase α β lam‖ ^ k)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc_pos (tendsto_pow_atTop_atTop_of_one_lt hgt)
    obtain ⟨k, hk⟩ := (hpow_unbdd.eventually_gt_atTop 1).exists
    have hlt_one := hδ_spec x hx_sol hx0 ((k : ℝ) * (α + β)) (mul_period_mem_timeScale hα.le k)
    dsimp [x] at hlt_one
    rw [nablaExp_step hα hβ lam k, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le] at hlt_one
    linarith
  · intro hle ε hε
    let M := Real.exp (|lam.re| * α)
    have hM_pos : 0 < M := Real.exp_pos _
    refine ⟨ε / M, div_pos hε hM_pos, fun x hx hx0 t ht ↦ ?_⟩
    have hx_eq := (isNablaSolution_iff_eq_mul_nablaExp hα hβ hlam x).mp hx t ht
    have hj := stepOffset_mem_Icc hα hβ ht
    rw [hx_eq]
    conv_lhs => rw [← stepIndex_mul_add_stepOffset α β t]
    rw [nablaExp_add_offset hα hβ lam _ hj, norm_mul, norm_mul, norm_pow]
    have hpow_le : ‖nablaBase α β lam‖ ^ stepIndex α β t ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) hle
    have hexp_le : ‖Complex.exp (lam * (stepOffset α β t : ℂ))‖ ≤ M := norm_cexp_offset_le lam hj
    have hprod_le : ‖nablaBase α β lam‖ ^ stepIndex α β t *
        ‖Complex.exp (lam * (stepOffset α β t : ℂ))‖ ≤ M := by
      calc
        ‖nablaBase α β lam‖ ^ stepIndex α β t * ‖Complex.exp (lam * (stepOffset α β t : ℂ))‖
            ≤ 1 * M := mul_le_mul hpow_le hexp_le (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    calc
      ‖x 0‖ * (‖nablaBase α β lam‖ ^ stepIndex α β t *
          ‖Complex.exp (lam * (stepOffset α β t : ℂ))‖)
          ≤ ‖x 0‖ * M := mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
      _ < (ε / M) * M := mul_lt_mul_of_pos_right hx0 hM_pos
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'

/-- Master modulus characterization of instability for the nabla equation when `lam ≠ 1 / β`:
`IsNablaUnstable α β lam ↔ 1 < ‖nablaBase α β lam‖`. -/
theorem isNablaUnstable_iff_one_lt_norm_nablaBase {α β : ℝ} {lam : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : lam ≠ 1 / (β : ℂ)) :
    IsNablaUnstable α β lam ↔ 1 < ‖nablaBase α β lam‖ := by
  rw [IsNablaUnstable, isNablaStable_iff_norm_nablaBase_le_one hα hβ hlam, not_le]

/-- Asymptotic stability implies Lyapunov stability for the nabla dynamic equation when
`lam ≠ 1 / β`. -/
theorem IsNablaAsymptoticallyStable.isNablaStable {α β : ℝ} {lam : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : lam ≠ 1 / (β : ℂ))
    (h : IsNablaAsymptoticallyStable α β lam) : IsNablaStable α β lam := by
  rw [isNablaStable_iff_norm_nablaBase_le_one hα hβ hlam]
  exact ((isNablaAsymptoticallyStable_iff_norm_nablaBase_lt_one hα hβ hlam).mp h).le

/-! ### 2. Left-Dense Continuity (`C_ld`) and Nabla Hyers–Ulam Stability API -/

/-- Predicate that `f : ℝ → ℂ` is left-dense continuous (`C_ld`) on `timeScale α β`: on each
closed dash `[m (α + β), m (α + β) + α]`, `f` agrees on `(m (α + β), m (α + β) + α]` with a
function continuous on `[m (α + β), m (α + β) + α]`. -/
def IsLdContinuous (α β : ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ m : ℕ, ∃ G : ℝ → ℂ,
    ContinuousOn G (Set.Icc ((m : ℝ) * (α + β)) ((m : ℝ) * (α + β) + α)) ∧
      Set.EqOn f G (Set.Ioc ((m : ℝ) * (α + β)) ((m : ℝ) * (α + β) + α))

theorem isLdContinuous_def (α β : ℝ) (f : ℝ → ℂ) :
    IsLdContinuous α β f =
      ∀ m : ℕ, ∃ G : ℝ → ℂ,
        ContinuousOn G (Set.Icc ((m : ℝ) * (α + β)) ((m : ℝ) * (α + β) + α)) ∧
          Set.EqOn f G (Set.Ioc ((m : ℝ) * (α + β)) ((m : ℝ) * (α + β) + α)) := by rfl

@[simp, grind =]
theorem isLdContinuous_iff (α β : ℝ) (f : ℝ → ℂ) :
    IsLdContinuous α β f ↔
      ∀ m : ℕ, ∃ G : ℝ → ℂ,
        ContinuousOn G (Set.Icc ((m : ℝ) * (α + β)) ((m : ℝ) * (α + β) + α)) ∧
          Set.EqOn f G (Set.Ioc ((m : ℝ) * (α + β)) ((m : ℝ) * (α + β) + α)) := by rfl

/-- Any function continuous on `timeScale α β` is `ld`-continuous on `timeScale α β`. -/
theorem ContinuousOn.isLdContinuous {α β : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (timeScale α β)) : IsLdContinuous α β f := fun m ↦
  ⟨f, hf.mono fun _ hs ↦ by rw [timeScale_def]; exact Set.mem_iUnion.mpr ⟨m, hs⟩,
    Set.eqOn_refl _ _⟩

/-- Equivalence between `IsLdContinuous` and the Bohner–Peterson topological characterization of
`C_ld(ℙ_{α, β})`: continuity at every left-dense point and existence of a finite right-sided
limit at every right-dense point. -/
theorem isLdContinuous_iff_continuousWithinAt_and_tendsto {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (f : ℝ → ℂ) :
    IsLdContinuous α β f ↔
      (∀ t ∈ timeScale α β, (𝓝[<] t ⊓ Filter.principal (timeScale α β)).NeBot →
        ContinuousWithinAt f (timeScale α β) t) ∧
      (∀ t ∈ timeScale α β, (𝓝[>] t ⊓ Filter.principal (timeScale α β)).NeBot →
        ∃ L : ℂ, Filter.Tendsto f (𝓝[>] t ⊓ Filter.principal (timeScale α β)) (𝓝 L)) := by
  constructor
  · intro hf
    refine ⟨fun t ht hne ↦ ?_, fun t ht hne ↦ ?_⟩
    · set m := stepIndex α β t
      set j := stepOffset α β t
      have hj := stepOffset_mem_Icc hα hβ ht
      have ht_eq : t = (m : ℝ) * (α + β) + j := (stepIndex_mul_add_stepOffset α β t).symm
      have hj_pos : 0 < j := by
        rcases eq_or_lt_of_le hj.1 with hj0 | hpos
        · exfalso
          have htm : t = (m : ℝ) * (α + β) := by linarith
          rcases Nat.eq_zero_or_pos m with hm0 | hmpos
          · have ht0 : t = 0 := by rw [htm, hm0]; simp
            rw [ht0] at hne
            have hemp : (𝓝[<] (0 : ℝ) ⊓ Filter.principal (timeScale α β)) = ⊥ := by
              rw [Filter.inf_eq_bot_iff]
              refine ⟨Set.Iio 0, self_mem_nhdsWithin, timeScale α β,
                Filter.mem_principal_self _, ?_⟩
              exact Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦
                not_le_of_gt hs.1 (nonneg_of_mem_timeScale hα.le hβ.le hs.2)
            exact hne.ne hemp
          · have hemp : (𝓝[<] t ⊓ Filter.principal (timeScale α β)) = ⊥ := by
              rw [Filter.inf_eq_bot_iff]
              refine ⟨Set.Ioo (t - β) t, ?_, timeScale α β, Filter.mem_principal_self _, ?_⟩
              · rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
                exact ⟨Set.Ioo (t - β) (t + 1), Ioo_mem_nhds (by linarith) (by linarith),
                  fun s hs ↦ ⟨hs.1.1, hs.2⟩⟩
              · refine Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ ?_
                have hmem : s ∈ timeScale α β ∩ Set.Ioo ((m : ℝ) * (α + β) - β)
                    ((m : ℝ) * (α + β) + α + β) :=
                  ⟨hs.2, by linarith [hs.1.1], by linarith [hs.1.2]⟩
                rw [timeScale_inter_Ioo_eq_Icc hα hβ m] at hmem
                linarith [hmem.1, hs.1.2]
            exact hne.ne hemp
        · exact hpos
      obtain ⟨G, hG_cont, hG_eq⟩ := hf m
      have ht_Icc : t ∈ Set.Icc ((m : ℝ) * (α + β)) ((m : ℝ) * (α + β) + α) :=
        ⟨by linarith, by linarith [hj.2]⟩
      have ht_Ioc : t ∈ Set.Ioc ((m : ℝ) * (α + β)) ((m : ℝ) * (α + β) + α) :=
        ⟨by linarith, by linarith [hj.2]⟩
      rw [ContinuousWithinAt, nhdsWithin_timeScale_eq_nhdsWithin_Icc hα hβ ht_Icc]
      refine (hG_cont t ht_Icc).congr_of_eventuallyEq ?_ (hG_eq ht_Ioc)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : (m : ℝ) * (α + β) < t)),
        self_mem_nhdsWithin] with s hs_gt hs_Icc
      exact hG_eq ⟨hs_gt, hs_Icc.2⟩
    · set m := stepIndex α β t
      set j := stepOffset α β t
      have hj := stepOffset_mem_Icc hα hβ ht
      have ht_eq : t = (m : ℝ) * (α + β) + j := (stepIndex_mul_add_stepOffset α β t).symm
      have hj_lt : j < α := by
        rcases eq_or_lt_of_le hj.2 with hjα | hlt
        · exfalso
          have htm : t = (m : ℝ) * (α + β) + α := by linarith
          have hemp : (𝓝[>] t ⊓ Filter.principal (timeScale α β)) = ⊥ := by
            rw [Filter.inf_eq_bot_iff]
            refine ⟨Set.Ioo t (t + β), ?_, timeScale α β, Filter.mem_principal_self _, ?_⟩
            · rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
              exact ⟨Set.Ioo (t - 1) (t + β), Ioo_mem_nhds (by linarith) (by linarith),
                fun s hs ↦ ⟨hs.2, hs.1.2⟩⟩
            · refine Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ ?_
              have hmem : s ∈ timeScale α β ∩ Set.Ioo ((m : ℝ) * (α + β) - β)
                  ((m : ℝ) * (α + β) + α + β) :=
                ⟨hs.2, by linarith [hs.1.1], by linarith [hs.1.2]⟩
              rw [timeScale_inter_Ioo_eq_Icc hα hβ m] at hmem
              linarith [hmem.2, hs.1.1]
          exact hne.ne hemp
        · exact hlt
      obtain ⟨G, hG_cont, hG_eq⟩ := hf m
      refine ⟨G t, ?_⟩
      have ht_Icc : t ∈ Set.Icc ((m : ℝ) * (α + β)) ((m : ℝ) * (α + β) + α) :=
        ⟨by linarith [hj.1], by linarith [hj.2]⟩
      have hG_tend : Filter.Tendsto G (𝓝[>] t ⊓ Filter.principal (timeScale α β)) (𝓝 (G t)) := by
        refine (hG_cont t ht_Icc).tendsto.mono_left ?_
        rw [← nhdsWithin_timeScale_eq_nhdsWithin_Icc hα hβ ht_Icc, nhdsWithin]
        exact inf_le_inf_right _ nhdsWithin_le_nhds
      refine hG_tend.congr' ?_
      have hsub_mem : Set.Ioo t ((m : ℝ) * (α + β) + α) ∈
          𝓝[>] t ⊓ Filter.principal (timeScale α β) := by
        refine Filter.mem_inf_of_left ?_
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Set.Iio ((m : ℝ) * (α + β) + α), Iio_mem_nhds (by linarith),
          fun s hs ↦ ⟨hs.2, hs.1⟩⟩
      filter_upwards [hsub_mem] with s hs
      exact (hG_eq ⟨by linarith [hj.1, hs.1], hs.2.le⟩).symm
  · rintro ⟨hleft, hright⟩ m
    set a : ℝ := (m : ℝ) * (α + β)
    set b : ℝ := (m : ℝ) * (α + β) + α
    have ha_mem : a ∈ timeScale α β := mul_period_mem_timeScale hα.le m
    have ha_neBot : (𝓝[>] a ⊓ Filter.principal (timeScale α β)).NeBot := by
      have h_tend : Filter.Tendsto (fun n : ℕ ↦ a + α / ((n + 2 : ℕ) : ℝ))
          Filter.atTop (𝓝[>] a ⊓ Filter.principal (timeScale α β)) := by
        refine Filter.tendsto_inf.mpr
          ⟨tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_, ?_⟩
        · simpa using tendsto_const_nhds.add
            ((tendsto_const_div_atTop_nhds_zero_nat α).comp (Filter.tendsto_add_atTop_nat 2))
        · exact Filter.Eventually.of_forall fun n ↦ lt_add_of_pos_right a (by positivity)
        · rw [Filter.tendsto_principal]
          exact Filter.Eventually.of_forall fun n ↦ mem_timeScale_of_mem_Icc m
            ⟨by positivity, div_le_self hα.le (by norm_cast; omega)⟩
      exact h_tend.neBot
    obtain ⟨L, hL⟩ := hright a ha_mem ha_neBot
    refine ⟨fun s ↦ if s = a then L else f s, ?_, fun s hs ↦ by simp [hs.1.ne']⟩
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
    · rw [ContinuousWithinAt, ite_eq_left rfl]
      rw [Metric.tendsto_nhds] at hL ⊢
      intro ε hε
      have hL' := hL ε hε
      rw [Filter.Eventually, Filter.mem_inf_iff] at hL'
      rcases hL' with ⟨U, hU, V, hV, hsub⟩
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
      rcases hU with ⟨W, hW, hWU⟩
      rw [Filter.mem_principal] at hV
      filter_upwards [nhdsWithin_le_nhds hW, self_mem_nhdsWithin] with s hsW hs_Icc
      rcases eq_or_lt_of_le hs_Icc.1 with rfl | hs_gt
      · simpa using hε
      · rw [ite_eq_right hs_gt.ne']
        have hs_T : s ∈ timeScale α β := by
          rw [timeScale_def]; exact Set.mem_iUnion.mpr ⟨m, hs_Icc⟩
        have hs_inter : s ∈ U ∩ V := ⟨hWU ⟨hsW, hs_gt⟩, hV hs_T⟩
        rw [← hsub] at hs_inter
        exact hs_inter
    · have ht_T : t ∈ timeScale α β := by
        rw [timeScale_def]; exact Set.mem_iUnion.mpr ⟨m, ht⟩
      have ht_neBot : (𝓝[<] t ⊓ Filter.principal (timeScale α β)).NeBot := by
        have h_tend : Filter.Tendsto (fun n : ℕ ↦ t - (t - a) / ((n + 2 : ℕ) : ℝ))
            Filter.atTop (𝓝[<] t ⊓ Filter.principal (timeScale α β)) := by
          refine Filter.tendsto_inf.mpr
            ⟨tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_, ?_⟩
          · simpa using tendsto_const_nhds.sub
              ((tendsto_const_div_atTop_nhds_zero_nat (t - a)).comp
                (Filter.tendsto_add_atTop_nat 2))
          · exact Filter.Eventually.of_forall fun n ↦
              sub_lt_self t (div_pos (sub_pos.mpr ht_gt) (by positivity))
          · rw [Filter.tendsto_principal]
            refine Filter.Eventually.of_forall fun n ↦ ?_
            have hle : (t - a) / ((n + 2 : ℕ) : ℝ) ≤ t - a :=
              div_le_self (sub_pos.mpr ht_gt).le (by norm_cast; omega)
            rw [timeScale_def]
            exact Set.mem_iUnion.mpr ⟨m, by dsimp [a] at hle ⊢; linarith,
              (sub_lt_self t (div_pos (sub_pos.mpr ht_gt) (by positivity))).le.trans ht.2⟩
        exact h_tend.neBot
      have hcont : ContinuousWithinAt f (Set.Icc a b) t := by
        have hc := hleft t ht_T ht_neBot
        rwa [ContinuousWithinAt, nhdsWithin_timeScale_eq_nhdsWithin_Icc hα hβ ht] at hc
      refine hcont.congr_of_eventuallyEq ?_ (ite_eq_right ht_gt.ne')
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht_gt)] with s hs_gt
      exact ite_eq_right hs_gt.ne'

/-- Predicate that `K > 0` is a Hyers–Ulam stability (HUS) constant for the nabla dynamic equation
`x^∇(t) = λ x(t)` on `timeScale α β` (for `C^1_ld` test functions `φ`). -/
def HasNablaHUSConstant (α β : ℝ) (lam : ℂ) (K : ℝ) : Prop :=
  0 < K ∧ ∀ ε > 0, ∀ φ : ℝ → ℂ, IsNablaDifferentiableOn α β φ →
    IsLdContinuous α β (nablaDeriv α β φ) →
    (∀ t ∈ timeScale α β, ‖nablaDeriv α β φ t - lam * φ t‖ ≤ ε) →
      ∃ x : ℝ → ℂ, IsNablaSolution α β lam x ∧ ∀ t ∈ timeScale α β, ‖φ t - x t‖ ≤ K * ε

theorem hasNablaHUSConstant_def (α β : ℝ) (lam : ℂ) (K : ℝ) :
    HasNablaHUSConstant α β lam K =
      (0 < K ∧ ∀ ε > 0, ∀ φ : ℝ → ℂ, IsNablaDifferentiableOn α β φ →
        IsLdContinuous α β (nablaDeriv α β φ) →
        (∀ t ∈ timeScale α β, ‖nablaDeriv α β φ t - lam * φ t‖ ≤ ε) →
          ∃ x : ℝ → ℂ, IsNablaSolution α β lam x ∧
            ∀ t ∈ timeScale α β, ‖φ t - x t‖ ≤ K * ε) := by rfl

@[simp, grind =]
theorem hasNablaHUSConstant_iff (α β : ℝ) (lam : ℂ) (K : ℝ) :
    HasNablaHUSConstant α β lam K ↔
      0 < K ∧ ∀ ε > 0, ∀ φ : ℝ → ℂ, IsNablaDifferentiableOn α β φ →
        IsLdContinuous α β (nablaDeriv α β φ) →
        (∀ t ∈ timeScale α β, ‖nablaDeriv α β φ t - lam * φ t‖ ≤ ε) →
          ∃ x : ℝ → ℂ, IsNablaSolution α β lam x ∧
            ∀ t ∈ timeScale α β, ‖φ t - x t‖ ≤ K * ε := by rfl

/-- Hyers–Ulam stability of the nabla dynamic equation `x^∇(t) = λ x(t)` on `timeScale α β`,
requiring the existence of a uniform HUS constant `K > 0`. -/
def IsNablaHyersUlamStable (α β : ℝ) (lam : ℂ) : Prop :=
  ∃ K : ℝ, HasNablaHUSConstant α β lam K

theorem isNablaHyersUlamStable_def (α β : ℝ) (lam : ℂ) :
    IsNablaHyersUlamStable α β lam = ∃ K : ℝ, HasNablaHUSConstant α β lam K := by rfl

@[simp, grind =]
theorem isNablaHyersUlamStable_iff (α β : ℝ) (lam : ℂ) :
    IsNablaHyersUlamStable α β lam ↔ ∃ K : ℝ, HasNablaHUSConstant α β lam K := by rfl

/-- Predicate that `K` is the least (sharp/best) HUS constant for `x^∇(t) = λ x(t)` on
`timeScale α β`. -/
def IsBestNablaHUSConstant (α β : ℝ) (lam : ℂ) (K : ℝ) : Prop :=
  IsLeast {K' : ℝ | HasNablaHUSConstant α β lam K'} K

theorem isBestNablaHUSConstant_def (α β : ℝ) (lam : ℂ) (K : ℝ) :
    IsBestNablaHUSConstant α β lam K =
      IsLeast {K' : ℝ | HasNablaHUSConstant α β lam K'} K := by rfl

@[simp, grind =]
theorem isBestNablaHUSConstant_iff (α β : ℝ) (lam : ℂ) (K : ℝ) :
    IsBestNablaHUSConstant α β lam K ↔
      IsLeast {K' : ℝ | HasNablaHUSConstant α β lam K'} K := by rfl

/-- Any valid HUS constant witnesses Hyers–Ulam stability of the nabla equation. -/
theorem HasNablaHUSConstant.isNablaHyersUlamStable {α β : ℝ} {lam : ℂ} {K : ℝ}
    (h : HasNablaHUSConstant α β lam K) : IsNablaHyersUlamStable α β lam :=
  ⟨K, h⟩

/-- Upward monotonicity of HUS constants: if `K₁` is an HUS constant and `K₁ ≤ K₂`, then `K₂` is
also an HUS constant. -/
theorem HasNablaHUSConstant.mono {α β : ℝ} {lam : ℂ} {K₁ K₂ : ℝ}
    (h : HasNablaHUSConstant α β lam K₁) (hle : K₁ ≤ K₂) :
    HasNablaHUSConstant α β lam K₂ := by
  refine ⟨lt_of_lt_of_le h.1 hle, fun ε hε φ hφ hφ_cont hbound ↦ ?_⟩
  obtain ⟨x, hx, hx_est⟩ := h.2 ε hε φ hφ hφ_cont hbound
  exact ⟨x, hx, fun t ht ↦ (hx_est t ht).trans (mul_le_mul_of_nonneg_right hle hε.le)⟩

/-- A best HUS constant is itself an HUS constant. -/
theorem IsBestNablaHUSConstant.hasNablaHUSConstant {α β : ℝ} {lam : ℂ} {K : ℝ}
    (h : IsBestNablaHUSConstant α β lam K) : HasNablaHUSConstant α β lam K :=
  h.1

/-- Existence of a best HUS constant implies Hyers–Ulam stability. -/
theorem IsBestNablaHUSConstant.isNablaHyersUlamStable {α β : ℝ} {lam : ℂ} {K : ℝ}
    (h : IsBestNablaHUSConstant α β lam K) : IsNablaHyersUlamStable α β lam :=
  h.hasNablaHUSConstant.isNablaHyersUlamStable

/-- Minimality of a best HUS constant below any other HUS constant `K'`. -/
theorem IsBestNablaHUSConstant.le_of_hasNablaHUSConstant {α β : ℝ} {lam : ℂ} {K K' : ℝ}
    (h : IsBestNablaHUSConstant α β lam K) (h' : HasNablaHUSConstant α β lam K') : K ≤ K' :=
  h.2 h'

end Papers.arxiv_2606_02635

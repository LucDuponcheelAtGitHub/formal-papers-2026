module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Betteti, Giacomo Baggio, Sandro
   Zampieri, "A Dynamical Theory of Sequential Retrieval in Input-Driven Hopfield Networks",
   arXiv:2603.03201 (v2), https://arxiv.org/abs/2603.03201v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03201.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2603_03201.RetrievalAndEnergy

/-!
# Slow Reasoning Dynamics, Closed-Form Trajectories, and Memory Escape Times

Formalization of the slow reasoning layer analysis from Section 3.1 and Appendix 5.2 of *A
Dynamical Theory of Sequential Retrieval in Input-Driven
Hopfield Networks* (`arXiv:2603.03201v2`).

## Main declarations

* `memoryMatrix_transpose_mulVec_bipolar`, `slowDrive_at_memoryEquilibrium`: projection of a
  saturated memory state `x^\star_\nu = z_\nu^2 \xi^\nu` (`z_\nu^2 > 1`) onto the canonical
  basis and cyclic shift into `\kappa e^{(\nu + 1)}`.
* `IsReducedSlowTrajectory`, `isReducedSlowTrajectory_iff_components`: the reduced slow ODE
  `\tau_z \dot z = -z + \kappa e^{(\nu + 1)}` and its componentwise decoupling.
* `slowTrajectoryFormula`, `slowTrajectoryFormula_solves`, `slowTrajectory_eq`,
  `slowTrajectory_tau_one`: closed-form solution
  `z_\nu(t) = Z_0 e^{-t / \tau_z}`, `z_{\nu + 1}(t) = \kappa (1 - e^{-t / \tau_z})`, Duhamel
  integral representation, and uniqueness.
* `escapeTime`, `escapeTime_pos`, `escapeTime_unique`, `slowTrajectory_at_escapeTime`:
  escape time `T^0_{\mathrm{escape}} = \tau_z \log Z_0`, stability-loss boundary `z_\nu(T) = 1`,
  and next dominant saliency weight `Z_1 = \kappa (1 - 1 / Z_0)`.

## Source correspondence

* Source file (`arXiv:2603.03201`):
  `A_dynamical_theory_of_sequential_retrieval_in_input-driven_Hopfield_networks.tex`.

## Formalization Notes

None in the results proved here; see `README.md#formalization-notes` for compiled source typos
in the sign of the exponent in `Z_0 e^{T^0_{\mathrm{escape}}} = 1` (line 294 vs. line 427) and the
index `z_2^2` vs. `z_\nu^2` (line 403).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_03201

open scoped InnerProductSpace Matrix

/-! ### 1. Projection of Saturated Memories and Reduced Slow Drive -/

section SlowProjection

/-- Under orthogonal bipolar memories and `0 < N`, multiplying `(memoryMatrix ξ)ᵀ` by `ξ ν`
yields `√N • e^(ν)`. -/
theorem memoryMatrix_transpose_mulVec_bipolar {N P : ℕ} (hN : 0 < N)
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ)
    (ν : Fin P) :
    (memoryMatrix ξ)ᵀ *ᵥ (ξ ν).ofLp = Real.sqrt N • Pi.single ν 1 := by
  ext μ
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, memoryMatrix_apply,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  have hinner : ∑ i : Fin N, ξ μ i * ξ ν i = ⟪ξ ν, ξ μ⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have hsum : ∑ i : Fin N, 1 / Real.sqrt N * ξ μ i * ξ ν i =
      (1 / Real.sqrt N) * ∑ i : Fin N, ξ μ i * ξ ν i := by
    simp only [mul_assoc, ← Finset.mul_sum]
  rw [hsum, hinner, hξ.inner_eq]
  have hsq : Real.sqrt N ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN)
  by_cases hμν : μ = ν
  · subst hμν
    simp only [↓reduceIte, mul_one, one_div]
    calc
      (Real.sqrt N)⁻¹ * (N : ℝ) = (Real.sqrt N)⁻¹ * (Real.sqrt N * Real.sqrt N) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
      _ = Real.sqrt N := by field_simp [hsq]
  · have hνμ : ν ≠ μ := Ne.symm hμν
    simp [hμν, hνμ]

/-- At a saturated equilibrium `x^\star_\nu = z_\nu^2 \xi^\nu` (`z_\nu^2 > 1`),
`hardTanhVec x^\star_\nu = \xi^\nu` and the slow driving input `(κ / √N) A Mᵀ Ψ(x^\star_\nu)`
equals `κ • e^{(\nu + 1)}` (Equations (405)–(409)). -/
theorem slowDrive_at_memoryEquilibrium {N P : ℕ} [NeZero P] (hN : 0 < N)
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ)
    {z : Fin P → ℝ} (ν : Fin P) (hz : 1 < z ν ^ 2) (κ : ℝ) :
    hardTanhVec (z ν ^ 2 • ξ ν) = ξ ν ∧
      (κ / Real.sqrt N) •
        ((cyclicShiftMatrix P * (memoryMatrix ξ)ᵀ) *ᵥ (hardTanhVec (z ν ^ 2 • ξ ν)).ofLp) =
        κ • Pi.single (ν + 1) 1 := by
  have hψ : hardTanhVec (z ν ^ 2 • ξ ν) = ξ ν := by
    ext i
    simp only [hardTanhVec_apply, PiLp.smul_apply, smul_eq_mul]
    rcases hξ.bipolar ν i with h1 | h1
    · rw [h1, mul_one, hardTanh_eq_one hz.le]
    · rw [h1, mul_neg_one, hardTanh_eq_neg_one (by linarith)]
  refine ⟨hψ, ?_⟩
  rw [hψ, ← Matrix.mulVec_mulVec, memoryMatrix_transpose_mulVec_bipolar hN hξ ν,
    Matrix.mulVec_smul, cyclicShiftMatrix_mulVec_single, smul_smul]
  have hsq : Real.sqrt N ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN)
  have hscalar : (κ / Real.sqrt N) * Real.sqrt N = κ := by field_simp [hsq]
  rw [hscalar]

end SlowProjection

/-! ### 2. Reduced Slow ODE and Componentwise Decoupling -/

section ReducedSlowODE

private lemma fin_add_one_ne_self {P : ℕ} [NeZero P] (hP : 2 ≤ P) (ν : Fin P) :
    ν + 1 ≠ ν := by
  intro heq
  have hval : (ν + 1).val = ν.val := congrArg Fin.val heq
  have h1val : (1 : Fin P).val = 1 % P := Fin.val_one' (n := P)
  rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega : 1 < P)] at hval
  have hmod : (ν.val + 1) % P = (ν.val + 0) % P := by
    simpa [Nat.mod_eq_of_lt ν.isLt] using hval
  have h1 : 1 % P = 0 % P := Nat.ModEq.add_left_cancel' ν.val hmod
  rw [Nat.mod_eq_of_lt (by omega : 1 < P), Nat.zero_mod] at h1
  omega

/-- Reduced slow reasoning ODE `\tau_z \dot z = -z + \kappa e^{(\nu + 1)}`
(`eq:zampi`, `eq: z-comp2`) on `EuclideanSpace ℝ (Fin P)`. -/
def IsReducedSlowTrajectory {P : ℕ} [NeZero P] (ν : Fin P) (τ_z κ : ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin P)) : Prop :=
  ∀ t : ℝ, HasDerivAt z
    ((1 / τ_z) • (-z t + WithLp.toLp 2 (κ • Pi.single (ν + 1) (1 : ℝ)))) t

theorem isReducedSlowTrajectory_def {P : ℕ} [NeZero P] (ν : Fin P) (τ_z κ : ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin P)) :
    IsReducedSlowTrajectory ν τ_z κ z ↔
      ∀ t : ℝ, HasDerivAt z
        ((1 / τ_z) • (-z t + WithLp.toLp 2 (κ • Pi.single (ν + 1) (1 : ℝ)))) t := by
  rfl

/-- Componentwise characterization (`eq: z-comp2`): `z` solves the reduced slow ODE iff
`\dot z_{\nu+1} = (1 / \tau_z) (-z_{\nu+1} + \kappa)` and
`\dot z_\mu = -(1 / \tau_z) z_\mu` for all `\mu \ne \nu + 1`. -/
theorem isReducedSlowTrajectory_iff_components {P : ℕ} [NeZero P] (ν : Fin P) (τ_z κ : ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin P)) :
    IsReducedSlowTrajectory ν τ_z κ z ↔
      (∀ t : ℝ, HasDerivAt (fun s ↦ z s (ν + 1)) ((1 / τ_z) * (-z t (ν + 1) + κ)) t) ∧
        (∀ μ : Fin P, μ ≠ ν + 1 →
          ∀ t : ℝ, HasDerivAt (fun s ↦ z s μ) ((1 / τ_z) * (-z t μ)) t) := by
  rw [isReducedSlowTrajectory_def]
  constructor
  · intro hz
    refine ⟨fun t ↦ ?_, fun μ hμ t ↦ ?_⟩
    · have hc := (PiLp.proj 2 (fun _ : Fin P ↦ ℝ) (ν + 1)).hasFDerivAt.comp_hasDerivAt t (hz t)
      exact hc.congr_deriv (by simp [PiLp.proj_apply]; ring)
    · have hc := (PiLp.proj 2 (fun _ : Fin P ↦ ℝ) μ).hasFDerivAt.comp_hasDerivAt t (hz t)
      exact hc.congr_deriv (by simp [PiLp.proj_apply, hμ])
  · rintro ⟨hnext, hother⟩ t
    let rhs : EuclideanSpace ℝ (Fin P) :=
      (1 / τ_z) • (-z t + WithLp.toLp 2 (κ • Pi.single (ν + 1) (1 : ℝ)))
    have hpi : HasDerivAt (fun s ↦ (z s).ofLp) rhs.ofLp t := by
      rw [hasDerivAt_pi]
      intro μ
      by_cases hμ : μ = ν + 1
      · subst hμ
        convert hnext t using 1
        simp only [rhs, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply,
          Pi.smul_apply, Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one]
      · convert hother μ hμ t using 1
        simp only [rhs, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply,
          Pi.smul_apply, Pi.single_apply, hμ, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
    exact (EuclideanSpace.equiv (Fin P) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t hpi

/-- Scalar linear decay uniqueness: if `HasDerivAt f (-(1 / τ_z) * f t) t` for all `t`,
then `f t = f 0 * Real.exp (-t / τ_z)`. -/
private theorem eq_mul_exp_of_hasDerivAt {f : ℝ → ℝ} {τ_z : ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (-(1 / τ_z) * f t) t) (t : ℝ) :
    f t = f 0 * Real.exp (-t / τ_z) := by
  let g : ℝ → ℝ := fun s ↦ f s * Real.exp (s / τ_z)
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have h1 : HasDerivAt (fun u ↦ u / τ_z) (1 / τ_z) s := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id' s).mul_const τ_z⁻¹
    have h2 : HasDerivAt (fun u ↦ Real.exp (u / τ_z)) (Real.exp (s / τ_z) * (1 / τ_z)) s :=
      h1.exp
    have hprod := (hf s).mul h2
    convert hprod using 1
    ring
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  simp only [g, zero_div, Real.exp_zero, mul_one] at hconst
  have hzero : t / τ_z + -t / τ_z = 0 := by ring
  calc
    f t = (f t * Real.exp (t / τ_z)) * Real.exp (-t / τ_z) := by
      rw [mul_assoc, ← Real.exp_add, hzero, Real.exp_zero, mul_one]
    _ = f 0 * Real.exp (-t / τ_z) := by rw [hconst]

/-- Affine scalar ODE uniqueness: if `HasDerivAt f ((1 / τ_z) * (-f t + κ)) t` for all `t`,
then `f t = κ + (f 0 - κ) * Real.exp (-t / τ_z)`. -/
private theorem eq_affine_exp_of_hasDerivAt {f : ℝ → ℝ} {τ_z κ : ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f ((1 / τ_z) * (-f t + κ)) t) (t : ℝ) :
    f t = κ + (f 0 - κ) * Real.exp (-t / τ_z) := by
  have hshift : ∀ s : ℝ, HasDerivAt (fun u ↦ f u - κ) (-(1 / τ_z) * (f s - κ)) s := by
    intro s
    convert (hf s).sub_const κ using 1
    ring
  have h := eq_mul_exp_of_hasDerivAt hshift t
  linarith

/-- Explicit closed-form trajectory (`eq:z-evol`, `eq: scal-sal`) for the reduced slow reasoning
dynamics initialized at `z(0) = Z_0 e^{(\nu)}`. -/
def slowTrajectoryFormula (P : ℕ) [NeZero P] (ν : Fin P) (τ_z κ Z₀ t : ℝ) :
    EuclideanSpace ℝ (Fin P) :=
  (Z₀ * Real.exp (-t / τ_z)) • EuclideanSpace.single ν 1 +
    (κ * (1 - Real.exp (-t / τ_z))) • EuclideanSpace.single (ν + 1) 1

theorem slowTrajectoryFormula_def (P : ℕ) [NeZero P] (ν : Fin P) (τ_z κ Z₀ : ℝ) :
    slowTrajectoryFormula P ν τ_z κ Z₀ = fun t ↦
      (Z₀ * Real.exp (-t / τ_z)) • EuclideanSpace.single ν 1 +
        (κ * (1 - Real.exp (-t / τ_z))) • EuclideanSpace.single (ν + 1) 1 := by
  rfl

@[simp]
theorem slowTrajectoryFormula_apply (P : ℕ) [NeZero P] (ν : Fin P) (τ_z κ Z₀ t : ℝ) :
    slowTrajectoryFormula P ν τ_z κ Z₀ t =
      (Z₀ * Real.exp (-t / τ_z)) • EuclideanSpace.single ν 1 +
        (κ * (1 - Real.exp (-t / τ_z))) • EuclideanSpace.single (ν + 1) 1 := by
  rfl

/-- For `2 ≤ P` (so `\nu + 1 \ne \nu` in `Fin P`), the closed-form formula solves the reduced
slow ODE globally with initial condition `Z_0 e^{(\nu)}`. -/
theorem slowTrajectoryFormula_solves {P : ℕ} [NeZero P] (hP : 2 ≤ P) (ν : Fin P)
    (τ_z κ Z₀ : ℝ) :
    slowTrajectoryFormula P ν τ_z κ Z₀ 0 = Z₀ • EuclideanSpace.single ν 1 ∧
      IsReducedSlowTrajectory ν τ_z κ (slowTrajectoryFormula P ν τ_z κ Z₀) := by
  have hne : ν + 1 ≠ ν := fin_add_one_ne_self hP ν
  refine ⟨by simp, ?_⟩
  rw [isReducedSlowTrajectory_iff_components]
  refine ⟨fun t ↦ ?_, fun μ hμ t ↦ ?_⟩
  · have hcoord : (fun s ↦ slowTrajectoryFormula P ν τ_z κ Z₀ s (ν + 1)) =
        fun s ↦ κ * (1 - Real.exp (-s / τ_z)) := by
      ext s
      simp [slowTrajectoryFormula_apply, hne]
    rw [hcoord]
    have h1 : HasDerivAt (fun s ↦ -s / τ_z) (-(1 / τ_z)) t := by
      simpa [neg_div, div_eq_mul_inv] using ((hasDerivAt_id' t).neg).mul_const τ_z⁻¹
    have h2 : HasDerivAt (fun s ↦ κ * (1 - Real.exp (-s / τ_z)))
        (κ * (0 - Real.exp (-t / τ_z) * (-(1 / τ_z)))) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub h1.exp).const_mul κ
    convert h2 using 1
    simp only [slowTrajectoryFormula_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, hne, ↓reduceIte, smul_eq_mul, mul_zero, mul_one, zero_add]
    ring
  · by_cases hμν : μ = ν
    · have hcoord : (fun s ↦ slowTrajectoryFormula P ν τ_z κ Z₀ s μ) =
          fun s ↦ Z₀ * Real.exp (-s / τ_z) := by
        ext s
        simp [slowTrajectoryFormula_apply, hμν, hne.symm]
      rw [hcoord]
      have h1 : HasDerivAt (fun s ↦ -s / τ_z) (-(1 / τ_z)) t := by
        simpa [neg_div, div_eq_mul_inv] using ((hasDerivAt_id' t).neg).mul_const τ_z⁻¹
      have h2 : HasDerivAt (fun s ↦ Z₀ * Real.exp (-s / τ_z))
          (Z₀ * (Real.exp (-t / τ_z) * (-(1 / τ_z)))) t :=
        h1.exp.const_mul Z₀
      convert h2 using 1
      simp only [slowTrajectoryFormula_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.single_apply, hμν, hne.symm, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero]
      ring
    · have hcoord : (fun s ↦ slowTrajectoryFormula P ν τ_z κ Z₀ s μ) = fun _ ↦ 0 := by
        ext s
        simp [slowTrajectoryFormula_apply, hμν, hμ]
      rw [hcoord]
      convert hasDerivAt_const t (0 : ℝ) using 1
      simp [slowTrajectoryFormula_apply, hμν, hμ]

/-- Exact componentwise formulas and Duhamel integral representation (`eq:z-evol`,
`eq: scal-sal`) for any solution of the reduced slow ODE with `2 ≤ P` and `z(0) = Z_0 e^{(\nu)}`. -/
theorem slowTrajectory_eq {P : ℕ} [NeZero P] (hP : 2 ≤ P) (ν : Fin P) {τ_z κ Z₀ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin P)}
    (hz : IsReducedSlowTrajectory ν τ_z κ z)
    (hz0 : z 0 = Z₀ • EuclideanSpace.single ν 1) (t : ℝ) :
    z t ν = Z₀ * Real.exp (-t / τ_z) ∧
      z t (ν + 1) = κ * (1 - Real.exp (-t / τ_z)) ∧
      z t (ν + 1) = κ * ∫ s in (0 : ℝ)..t, (1 / τ_z) * Real.exp (-(t - s) / τ_z) ∧
      (∀ μ : Fin P, μ ≠ ν → μ ≠ ν + 1 → z t μ = 0) := by
  have hne : ν + 1 ≠ ν := fin_add_one_ne_self hP ν
  obtain ⟨hnext, hother⟩ := (isReducedSlowTrajectory_iff_components ν τ_z κ z).mp hz
  have hν_ode : ∀ s : ℝ, HasDerivAt (fun u ↦ z u ν) (-(1 / τ_z) * z s ν) s := by
    intro s
    convert hother ν hne.symm s using 1
    ring
  have hz_ν : z t ν = Z₀ * Real.exp (-t / τ_z) := by
    have h := eq_mul_exp_of_hasDerivAt hν_ode t
    have h0 : z 0 ν = Z₀ := by
      simp [hz0]
    rw [h0] at h
    exact h
  have hz_next : z t (ν + 1) = κ * (1 - Real.exp (-t / τ_z)) := by
    have h := eq_affine_exp_of_hasDerivAt hnext t
    have h0 : z 0 (ν + 1) = 0 := by
      simp [hz0, hne]
    rw [h0] at h
    linarith
  have hduhamel : κ * ∫ s in (0 : ℝ)..t, (1 / τ_z) * Real.exp (-(t - s) / τ_z) =
      κ * (1 - Real.exp (-t / τ_z)) := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u ↦ Real.exp (-(t - u) / τ_z))
          ((1 / τ_z) * Real.exp (-(t - s) / τ_z)) s := by
      intro s _
      have hlin : HasDerivAt (fun u ↦ -(t - u) / τ_z) (1 / τ_z) s := by
        simpa [sub_div, neg_div, div_eq_mul_inv] using
          ((hasDerivAt_id' s).sub_const t).mul_const τ_z⁻¹
      convert hlin.exp using 1
      ring
    have hint : IntervalIntegrable (fun s ↦ (1 / τ_z) * Real.exp (-(t - s) / τ_z))
        MeasureTheory.volume 0 t := by
      refine Continuous.intervalIntegrable ?_ 0 t
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h0 : -(t - 0) / τ_z = -t / τ_z := by ring
    have ht : -(t - t) / τ_z = 0 := by simp
    rw [h0, ht, Real.exp_zero]
  refine ⟨hz_ν, hz_next, hz_next.trans hduhamel.symm, fun μ hμ1 hμ2 ↦ ?_⟩
  have hμ_ode : ∀ s : ℝ, HasDerivAt (fun u ↦ z u μ) (-(1 / τ_z) * z s μ) s := by
    intro s
    convert hother μ hμ2 s using 1
    ring
  have h := eq_mul_exp_of_hasDerivAt hμ_ode t
  have h0 : z 0 μ = 0 := by
    simp [hz0, hμ1]
  rw [h0, zero_mul] at h
  exact h

/-- Normalized (`\tau_z = 1`) specialization matching Equations (13) and (24) verbatim. -/
theorem slowTrajectory_tau_one {P : ℕ} [NeZero P] (hP : 2 ≤ P) (ν : Fin P) {κ Z₀ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin P)}
    (hz : IsReducedSlowTrajectory ν 1 κ z)
    (hz0 : z 0 = Z₀ • EuclideanSpace.single ν 1) (t : ℝ) :
    z t ν = Z₀ * Real.exp (-t) ∧
      z t (ν + 1) = κ * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) ∧
      z t (ν + 1) = κ * (1 - Real.exp (-t)) := by
  obtain ⟨h1, h2, h3, _⟩ := slowTrajectory_eq hP ν hz hz0 t
  refine ⟨by simpa using h1, ?_, by simpa using h2⟩
  simpa using h3

end ReducedSlowODE

/-! ### 3. Escape Time and Next Dominant Saliency Weight -/

section EscapeTime

/-- Escape time `T^0_{\mathrm{escape}} = \tau_z \log Z_0` at which the active memory
saliency `z_\nu(t)` crosses the stability threshold `1`. -/
def escapeTime (τ_z Z₀ : ℝ) : ℝ := τ_z * Real.log Z₀

theorem escapeTime_def : escapeTime = fun τ_z Z₀ : ℝ ↦ τ_z * Real.log Z₀ := by rfl

@[simp]
theorem escapeTime_apply (τ_z Z₀ : ℝ) : escapeTime τ_z Z₀ = τ_z * Real.log Z₀ := by rfl

theorem escapeTime_pos {τ_z Z₀ : ℝ} (hτ : 0 < τ_z) (hZ₀ : 1 < Z₀) :
    0 < escapeTime τ_z Z₀ :=
  mul_pos hτ (Real.log_pos hZ₀)

theorem escapeTime_unique {τ_z Z₀ t : ℝ} (hτ : 0 < τ_z) (hZ₀ : 1 < Z₀) :
    Z₀ * Real.exp (-t / τ_z) = 1 ↔ t = escapeTime τ_z Z₀ := by
  have hZ₀_pos : 0 < Z₀ := by linarith
  have hτ_ne : τ_z ≠ 0 := hτ.ne'
  rw [escapeTime_apply]
  constructor
  · intro h
    have hexp : Real.exp (-t / τ_z) = Z₀⁻¹ := by
      calc
        Real.exp (-t / τ_z) = Z₀⁻¹ * (Z₀ * Real.exp (-t / τ_z)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hZ₀_pos.ne', one_mul]
        _ = Z₀⁻¹ := by rw [h, mul_one]
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp, Real.log_inv] at hlog
    have hneg : -t = -Real.log Z₀ * τ_z := (div_eq_iff hτ_ne).mp hlog
    linarith
  · intro ht
    subst ht
    have hdiv : -(τ_z * Real.log Z₀) / τ_z = -Real.log Z₀ := by field_simp [hτ_ne]
    rw [hdiv, Real.exp_neg, Real.exp_log hZ₀_pos, mul_inv_cancel₀ hZ₀_pos.ne']

/-- At `T^0_{\mathrm{escape}} = \tau_z \log Z_0` (`Z_0 > 1`), the active saliency hits the
stability boundary `z_\nu(T) = 1` (remaining strictly above `1` on `[0, T)` and dropping strictly
below `1` for `t > T`), while the next saliency reaches `Z_1 = \kappa (1 - 1 / Z_0)`
(`= saliencyStep κ Z₀`). -/
theorem slowTrajectory_at_escapeTime {P : ℕ} [NeZero P] (hP : 2 ≤ P) (ν : Fin P)
    {τ_z κ Z₀ : ℝ} (hτ : 0 < τ_z) (hZ₀ : 1 < Z₀)
    {z : ℝ → EuclideanSpace ℝ (Fin P)}
    (hz : IsReducedSlowTrajectory ν τ_z κ z)
    (hz0 : z 0 = Z₀ • EuclideanSpace.single ν 1) :
    z (escapeTime τ_z Z₀) ν = 1 ∧
      (∀ t ∈ Set.Ico 0 (escapeTime τ_z Z₀), 1 < z t ν ^ 2) ∧
      (∀ t : ℝ, escapeTime τ_z Z₀ < t → z t ν ^ 2 < 1) ∧
      z (escapeTime τ_z Z₀) (ν + 1) = saliencyStep κ Z₀ := by
  have hZ₀_pos : 0 < Z₀ := by linarith
  have hτ_ne : τ_z ≠ 0 := hτ.ne'
  obtain ⟨hT_ν, hT_next, _, _⟩ := slowTrajectory_eq hP ν hz hz0 (escapeTime τ_z Z₀)
  have hval_T : z (escapeTime τ_z Z₀) ν = 1 :=
    hT_ν.trans ((escapeTime_unique hτ hZ₀).mpr rfl)
  have hexp_T : Real.exp (-(escapeTime τ_z Z₀) / τ_z) = 1 / Z₀ := by
    have hdiv : -(escapeTime τ_z Z₀) / τ_z = -Real.log Z₀ := by
      rw [escapeTime_apply]; field_simp [hτ_ne]
    rw [hdiv, Real.exp_neg, Real.exp_log hZ₀_pos, one_div]
  have hnext_T : z (escapeTime τ_z Z₀) (ν + 1) = saliencyStep κ Z₀ := by
    rw [hT_next, hexp_T, saliencyStep_apply]
  refine ⟨hval_T, ?_, ?_, hnext_T⟩
  · intro t ht
    obtain ⟨ht_ν, _, _, _⟩ := slowTrajectory_eq hP ν hz hz0 t
    have hlt : -escapeTime τ_z Z₀ / τ_z < -t / τ_z :=
      div_lt_div_of_pos_right (neg_lt_neg ht.2) hτ
    have hexp_lt : 1 / Z₀ < Real.exp (-t / τ_z) := by
      rw [← hexp_T]
      exact Real.exp_lt_exp.mpr hlt
    have h1 : 1 < Z₀ * Real.exp (-t / τ_z) := by
      calc
        1 = Z₀ * (1 / Z₀) := by field_simp [hZ₀_pos.ne']
        _ < Z₀ * Real.exp (-t / τ_z) := mul_lt_mul_of_pos_left hexp_lt hZ₀_pos
    rw [ht_ν]
    nlinarith
  · intro t ht
    obtain ⟨ht_ν, _, _, _⟩ := slowTrajectory_eq hP ν hz hz0 t
    have hlt : -t / τ_z < -escapeTime τ_z Z₀ / τ_z :=
      div_lt_div_of_pos_right (neg_lt_neg ht) hτ
    have hexp_lt : Real.exp (-t / τ_z) < 1 / Z₀ := by
      rw [← hexp_T]
      exact Real.exp_lt_exp.mpr hlt
    have hpos : 0 < Z₀ * Real.exp (-t / τ_z) := mul_pos hZ₀_pos (Real.exp_pos _)
    have h1 : Z₀ * Real.exp (-t / τ_z) < 1 := by
      calc
        Z₀ * Real.exp (-t / τ_z) < Z₀ * (1 / Z₀) :=
          mul_lt_mul_of_pos_left hexp_lt hZ₀_pos
        _ = 1 := by field_simp [hZ₀_pos.ne']
    rw [ht_ν]
    nlinarith

end EscapeTime

end Papers.arxiv_2603_03201

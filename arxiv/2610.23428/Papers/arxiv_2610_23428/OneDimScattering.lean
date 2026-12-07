module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Karamehmedović, Faouzi Triki,
   "Accelerated Born series for high-frequency strong scattering by weakly non-radial media",
   arXiv:2610.23428, https://arxiv.org/abs/2610.23428. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23428.OneDimGreen
public import Papers.arxiv_2610_23428.PreconditionerMinimax

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# One-Dimensional Helmholtz Eigenvalue Problem, Simplicity, and Unconditional MBS Convergence

This module formalizes the one-dimensional spectral and modified Born series (MBS) results in
`arXiv:2610.23428`:
1. Geometric simplicity of 1D eigenfunctions (`HomogeneousHelmholtz1D`) via uniqueness of the
   second-order initial value problem at `x = 0` (`homogeneousHelmholtz1D_eq_zero_of_zero_at_zero`,
   `homogeneousHelmholtz1D_eq_smul`).
2. Equivalence between nonzero eigenvalues/eigenfunctions of `k ^ 2 • V_q(k)` and nontrivial
   solutions of `HomogeneousHelmholtz1D` (`eigen_volumePotential1D_iff`).
3. Boundary energy identity (`homogeneousHelmholtz1D_boundary_energy_identity`), strict
   upper-half-plane localization (`homogeneousHelmholtz1D_im_pos` and
   `spectrum_volumePotential1D_im_pos` for general bounded admissible 1D media `q ∈ L^∞` without
   requiring continuity), and unconditional convergence of the modified Born series in 1D
   (`exists_mbs_convergence_1D`).

## Main declarations

- `HomogeneousHelmholtz1D`, `homogeneousHelmholtz1D_def`: classical 1D homogeneous Helmholtz
  eigenvalue problem `u'' + k^2 (1 + q/lam) u = 0` with outgoing impedance boundary conditions.
- `homogeneousHelmholtz1D_eq_zero_of_zero_at_zero`, `homogeneousHelmholtz1D_eq_smul`: uniqueness
  from `u(0) = 0` and geometric simplicity of 1D eigenfunctions.
- `eigen_volumePotential1D_iff`: equivalence between `(k^2 • V_q(k)) u = lam • u` and
  `HomogeneousHelmholtz1D k L q lam u` for `lam ≠ 0` and continuous `q, u`.
- `homogeneousHelmholtz1D_boundary_energy_identity`, `homogeneousHelmholtz1D_im_pos`: boundary
  energy identity and `0 < lam.im` for classical 1D eigenfunctions.
- `spectrum_volumePotential1D_im_pos`, `exists_mbs_convergence_1D`: strict upper-half-plane
  localization of all nonzero eigenvalues of `k^2 • V_q(k)` and unconditional MBS convergence
  for every admissible 1D medium `IsAdmissibleMedium1D L q`.

## Source correspondence

- `main.tex`:
  - Section 1 (`lines 97--107`): unconditional 1D MBS convergence (`Lemma 5` of the companion
    paper) for bounded admissible media.
  - Section 2.1 (`lines 161--165`): geometric simplicity of 1D eigenfunctions from the impedance
    boundary condition at `x = 0`.
  - Section 2.1 (`lines 204--208`): equivalence of `(k^2 V_q(k)) φ = λ φ` with the homogeneous
    outgoing Helmholtz system and strict upper-half-plane property `\Im \lambda > 0`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Interval

namespace Papers.arxiv_2610_23428

/-! ### Section 1: Geometric Simplicity and Operator--PDE Eigenvalue Equivalence -/

/-- Classical one-dimensional homogeneous Helmholtz eigenvalue problem at spectral parameter `lam`:
`u ∈ C^2([0, L])` solves `u'' + k^2 (1 + q/lam) u = 0` on `(0, L)` with outgoing boundary
conditions `-u'(0) = i k u(0)` and `u'(L) = i k u(L)`. -/
def HomogeneousHelmholtz1D (k L : ℝ) (q : ℝ → ℝ) (lam : ℂ) (u : ℝ → ℂ) : Prop :=
  0 < L ∧ ContDiffOn ℝ 2 u (Set.Icc 0 L) ∧
    (∀ x ∈ Set.Ioo 0 L, deriv (deriv u) x + (k : ℂ) ^ 2 * (1 + (q x : ℂ) / lam) * u x = 0) ∧
    -derivWithin u (Set.Icc 0 L) 0 = Complex.I * (k : ℂ) * u 0 ∧
    derivWithin u (Set.Icc 0 L) L = Complex.I * (k : ℂ) * u L

/-- Unfolding identity for `HomogeneousHelmholtz1D`. -/
theorem homogeneousHelmholtz1D_def (k L : ℝ) (q : ℝ → ℝ) (lam : ℂ) (u : ℝ → ℂ) :
    HomogeneousHelmholtz1D k L q lam u ↔
      0 < L ∧ ContDiffOn ℝ 2 u (Set.Icc 0 L) ∧
        (∀ x ∈ Set.Ioo 0 L, deriv (deriv u) x + (k : ℂ) ^ 2 * (1 + (q x : ℂ) / lam) * u x = 0) ∧
        -derivWithin u (Set.Icc 0 L) 0 = Complex.I * (k : ℂ) * u 0 ∧
        derivWithin u (Set.Icc 0 L) L = Complex.I * (k : ℂ) * u L := by
  rw [HomogeneousHelmholtz1D]

private theorem hasDerivAt_normSq_complex {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ Complex.normSq (f t)) (2 * (f' * star (f x)).re) x := by
  have hstar : HasDerivAt (fun t : ℝ ↦ star (f t)) (star f') x :=
    (starL ℝ).hasFDerivAt.comp_hasDerivAt x hf
  have hprod : HasDerivAt (fun t : ℝ ↦ f t * star (f t)) (f' * star (f x) + f x * star f') x :=
    hf.mul hstar
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hprod
  convert hre using 1
  · ext t
    simp [Complex.mul_conj]
  · simp [Complex.mul_re]; ring

private theorem ode_ivp_eq_zero_of_zero_at_zero {k L : ℝ} (hL : 0 < L)
    {q : ℝ → ℝ} (hq_cont : ContinuousOn q (Set.Icc 0 L)) {lam : ℂ}
    {u : ℝ → ℂ} (hu_cd : ContDiffOn ℝ 2 u (Set.Icc 0 L))
    (hu_ode : ∀ x ∈ Set.Ioo 0 L,
      deriv (deriv u) x + (k : ℂ) ^ 2 * (1 + (q x : ℂ) / lam) * u x = 0)
    (hu_bc0 : -derivWithin u (Set.Icc 0 L) 0 = Complex.I * (k : ℂ) * u 0)
    (hu0 : u 0 = 0) :
    ∀ x ∈ Set.Icc 0 L, u x = 0 := by
  obtain ⟨J, hzero, hjet_cont, hjet_deriv⟩ :=
    TauCeti.contDiffOn_Icc_iff_exists_continuous_jet.mp hu_cd
  have hJ0_within : ∀ x ∈ Set.Icc 0 L, HasDerivWithinAt (J 0) (J 1 x) (Set.Icc 0 L) x :=
    fun x hx ↦ TauCeti.hasDerivWithinAt_Icc_of_continuousOn
      (hjet_cont 0 (by norm_num)) (hjet_cont 1 (by norm_num)) (hjet_deriv 0 (by norm_num)) hx
  have hu_dw : ∀ x ∈ Set.Icc 0 L, derivWithin u (Set.Icc 0 L) x = J 1 x := by
    intro x hx
    exact ((hJ0_within x hx).congr hzero.symm (hzero hx).symm).derivWithin
      (uniqueDiffOn_Icc hL x hx)
  have hJ0_0 : J 0 0 = 0 := by rw [hzero (left_mem_Icc.mpr hL.le), hu0]
  have hJ1_0 : J 1 0 = 0 := by
    rw [← hu_dw 0 (left_mem_Icc.mpr hL.le)]
    calc derivWithin u (Set.Icc 0 L) 0 = -(-derivWithin u (Set.Icc 0 L) 0) := by ring
      _ = -(Complex.I * (k : ℂ) * u 0) := by rw [hu_bc0]
      _ = 0 := by rw [hu0]; ring
  have hd2_eq := deriv_deriv_eq_jet_two hzero hjet_deriv
  let coeff : ℝ → ℂ := fun x ↦ -((k : ℂ) ^ 2 * (1 + (q x : ℂ) / lam))
  have hcoeff_cont : ContinuousOn coeff (Set.Icc 0 L) :=
    ((continuousOn_const.add
      ((Complex.continuous_ofReal.comp_continuousOn hq_cont).div_const lam)).const_mul
      ((k : ℂ) ^ 2)).neg
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcoeff_cont
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hcoeff_bound : ∀ x ∈ Set.Icc 0 L, ‖coeff x‖ ≤ M :=
    fun x hx ↦ (hM₀ x hx).trans (le_max_left M₀ 0)
  have hJ2_eq : ∀ x ∈ Set.Ioo 0 L, J 2 x = coeff x * J 0 x := by
    intro x hx
    have h1 := hu_ode x hx
    rw [hd2_eq x hx, ← hzero (Set.Ioo_subset_Icc_self hx)] at h1
    dsimp only [coeff]
    linear_combination h1
  let S : ℝ → ℝ := fun x ↦ Complex.normSq (J 0 x) + Complex.normSq (J 1 x)
  let E : ℝ → ℝ := fun x ↦ Real.exp (-(1 + M) * x) * S x
  have hS_deriv : ∀ x ∈ Set.Ioo 0 L,
      HasDerivAt S (2 * (J 1 x * star (J 0 x)).re + 2 * (J 2 x * star (J 1 x)).re) x :=
    fun x hx ↦ (hasDerivAt_normSq_complex (hjet_deriv 0 (by norm_num) x hx)).add
      (hasDerivAt_normSq_complex (hjet_deriv 1 (by norm_num) x hx))
  have hE_deriv : ∀ x ∈ Set.Ioo 0 L,
      HasDerivAt E (Real.exp (-(1 + M) * x) *
        ((2 * (J 1 x * star (J 0 x)).re + 2 * (J 2 x * star (J 1 x)).re) - (1 + M) * S x)) x := by
    intro x hx
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(1 + M) * t))
        (-(1 + M) * Real.exp (-(1 + M) * x)) x := by
      have hd : HasDerivAt (fun t : ℝ ↦ -(1 + M) * t) (-(1 + M)) x := by
        simpa [mul_one] using (hasDerivAt_id x).const_mul (-(1 + M))
      simpa [mul_comm] using hd.exp
    convert hexp.mul (hS_deriv x hx) using 1
    ring
  have hE_cont : ContinuousOn E (Set.Icc 0 L) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((Complex.continuous_normSq.comp_continuousOn (hjet_cont 0 (by norm_num))).add
        (Complex.continuous_normSq.comp_continuousOn (hjet_cont 1 (by norm_num))))
  have hE_diff : DifferentiableOn ℝ E (interior (Set.Icc 0 L)) := by
    rw [interior_Icc]
    exact fun x hx ↦ (hE_deriv x hx).differentiableAt.differentiableWithinAt
  have hE_nonpos : ∀ x ∈ interior (Set.Icc 0 L), deriv E x ≤ 0 := by
    rw [interior_Icc]
    intro x hx
    rw [(hE_deriv x hx).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hre1 : (J 1 x * star (J 0 x)).re ≤ ‖J 1 x‖ * ‖J 0 x‖ := by
      calc (J 1 x * star (J 0 x)).re ≤ ‖J 1 x * star (J 0 x)‖ := Complex.re_le_norm _
        _ = ‖J 1 x‖ * ‖J 0 x‖ := by rw [norm_mul, norm_star]
    have hre2 : (J 2 x * star (J 1 x)).re ≤ M * (‖J 0 x‖ * ‖J 1 x‖) := by
      calc (J 2 x * star (J 1 x)).re ≤ ‖J 2 x * star (J 1 x)‖ := Complex.re_le_norm _
        _ = ‖J 2 x‖ * ‖J 1 x‖ := by rw [norm_mul, norm_star]
        _ = ‖coeff x‖ * ‖J 0 x‖ * ‖J 1 x‖ := by rw [hJ2_eq x hx, norm_mul]
        _ ≤ M * ‖J 0 x‖ * ‖J 1 x‖ := by
            gcongr
            exact hcoeff_bound x (Set.Ioo_subset_Icc_self hx)
        _ = M * (‖J 0 x‖ * ‖J 1 x‖) := by ring
    have hsq0 : ‖J 0 x‖ ^ 2 = Complex.normSq (J 0 x) := (Complex.normSq_eq_norm_sq _).symm
    have hsq1 : ‖J 1 x‖ ^ 2 = Complex.normSq (J 1 x) := (Complex.normSq_eq_norm_sq _).symm
    have hamgm : 2 * (‖J 0 x‖ * ‖J 1 x‖) ≤ S x := by
      dsimp only [S]
      rw [← hsq0, ← hsq1]
      nlinarith [sq_nonneg (‖J 0 x‖ - ‖J 1 x‖)]
    dsimp only [S] at hamgm ⊢
    nlinarith
  have hE_anti : AntitoneOn E (Set.Icc 0 L) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 L) hE_cont hE_diff hE_nonpos
  have hE0 : E 0 = 0 := by simp [E, S, hJ0_0, hJ1_0]
  intro x hx
  have hEx_le : E x ≤ 0 := hE0 ▸ hE_anti (left_mem_Icc.mpr hL.le) hx hx.1
  have hS_nonneg : 0 ≤ S x := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hEx_nonneg : 0 ≤ E x := mul_nonneg (Real.exp_pos _).le hS_nonneg
  have hS_zero : S x = 0 :=
    (mul_eq_zero.mp (le_antisymm hEx_le hEx_nonneg)).resolve_left (Real.exp_pos _).ne'
  have hns0 : Complex.normSq (J 0 x) = 0 := by
    dsimp only [S] at hS_zero
    linarith [Complex.normSq_nonneg (J 0 x), Complex.normSq_nonneg (J 1 x)]
  rw [← hzero hx]
  exact Complex.normSq_eq_zero.mp hns0

/-- Uniqueness of solutions to `HomogeneousHelmholtz1D` vanishing at `x = 0`. -/
theorem homogeneousHelmholtz1D_eq_zero_of_zero_at_zero {k L : ℝ}
    {q : ℝ → ℝ} (hq_cont : ContinuousOn q (Set.Icc 0 L)) {lam : ℂ}
    {u : ℝ → ℂ} (hu : HomogeneousHelmholtz1D k L q lam u) (hu0 : u 0 = 0) :
    ∀ x ∈ Set.Icc 0 L, u x = 0 := by
  obtain ⟨hL, hu_cd, hu_ode, hu_bc0, _⟩ := (homogeneousHelmholtz1D_def k L q lam u).mp hu
  exact ode_ivp_eq_zero_of_zero_at_zero hL hq_cont hu_cd hu_ode hu_bc0 hu0

/-- Geometric simplicity of one-dimensional Helmholtz eigenfunctions: any two eigenfunctions
`u₁`, `u₂` at the same spectral parameter `lam` with `u₂` nontrivial are scalar multiples
with `u₂ 0 ≠ 0` and `u₁ x = (u₁ 0 / u₂ 0) * u₂ x` on `[0, L]`. -/
theorem homogeneousHelmholtz1D_eq_smul {k L : ℝ}
    {q : ℝ → ℝ} (hq_cont : ContinuousOn q (Set.Icc 0 L)) {lam : ℂ}
    {u₁ u₂ : ℝ → ℂ} (hu₁ : HomogeneousHelmholtz1D k L q lam u₁)
    (hu₂ : HomogeneousHelmholtz1D k L q lam u₂)
    (hu₂_ne : ∃ x ∈ Set.Icc 0 L, u₂ x ≠ 0) :
    u₂ 0 ≠ 0 ∧ ∀ x ∈ Set.Icc 0 L, u₁ x = (u₁ 0 / u₂ 0) * u₂ x := by
  have hu₂_0 : u₂ 0 ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hne⟩ := hu₂_ne
    exact hne (homogeneousHelmholtz1D_eq_zero_of_zero_at_zero hq_cont hu₂ h0 x hx)
  refine ⟨hu₂_0, ?_⟩
  obtain ⟨hL, hu₁_cd, hu₁_ode, hu₁_bc0, _⟩ := (homogeneousHelmholtz1D_def k L q lam u₁).mp hu₁
  obtain ⟨_, hu₂_cd, hu₂_ode, hu₂_bc0, _⟩ := (homogeneousHelmholtz1D_def k L q lam u₂).mp hu₂
  let c : ℂ := u₁ 0 / u₂ 0
  let v : ℝ → ℂ := fun x ↦ u₁ x - c * u₂ x
  have hv_cd : ContDiffOn ℝ 2 v (Set.Icc 0 L) := hu₁_cd.sub (hu₂_cd.const_smul c)
  have h1_d1 : ∀ x ∈ Set.Icc 0 L, DifferentiableWithinAt ℝ u₁ (Set.Icc 0 L) x :=
    fun x hx ↦ (hu₁_cd.differentiableOn (by decide)) x hx
  have h2_d1 : ∀ x ∈ Set.Icc 0 L, DifferentiableWithinAt ℝ u₂ (Set.Icc 0 L) x :=
    fun x hx ↦ (hu₂_cd.differentiableOn (by decide)) x hx
  have hv_ode : ∀ x ∈ Set.Ioo 0 L,
      deriv (deriv v) x + (k : ℂ) ^ 2 * (1 + (q x : ℂ) / lam) * v x = 0 := by
    intro x hx
    have hx_nhds : Set.Icc 0 L ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hd1_v : deriv v =ᶠ[𝓝 x] fun y ↦ deriv u₁ y - c * deriv u₂ y := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      have h1 : DifferentiableAt ℝ u₁ y :=
        (h1_d1 y (Set.Ioo_subset_Icc_self hy)).differentiableAt (Icc_mem_nhds hy.1 hy.2)
      have h2 : DifferentiableAt ℝ u₂ y :=
        (h2_d1 y (Set.Ioo_subset_Icc_self hy)).differentiableAt (Icc_mem_nhds hy.1 hy.2)
      change deriv (u₁ - fun z ↦ c * u₂ z) y = _
      rw [deriv_sub h1 (h2.const_mul _), deriv_const_mul _ h2]
    have hd1_u1 : DifferentiableAt ℝ (deriv u₁) x := by
      have hcd1 : ContDiffOn ℝ 1 (deriv u₁) (Set.Ioo 0 L) :=
        (((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp
          (hu₁_cd.mono Set.Ioo_subset_Icc_self)).2).2
      exact (hcd1.differentiableOn one_ne_zero x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)
    have hd1_u2 : DifferentiableAt ℝ (deriv u₂) x := by
      have hcd1 : ContDiffOn ℝ 1 (deriv u₂) (Set.Ioo 0 L) :=
        (((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp
          (hu₂_cd.mono Set.Ioo_subset_Icc_self)).2).2
      exact (hcd1.differentiableOn one_ne_zero x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)
    have hd2_v : deriv (deriv v) x = deriv (deriv u₁) x - c * deriv (deriv u₂) x := by
      rw [hd1_v.deriv_eq]
      change deriv (deriv u₁ - fun y ↦ c * deriv u₂ y) x = _
      rw [deriv_sub hd1_u1 (hd1_u2.const_mul _), deriv_const_mul _ hd1_u2]
    have h1 := hu₁_ode x hx
    have h2 := hu₂_ode x hx
    rw [hd2_v]
    dsimp only [v]
    linear_combination h1 - c * h2
  have hv_bc0 : -derivWithin v (Set.Icc 0 L) 0 = Complex.I * (k : ℂ) * v 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc 0 L := left_mem_Icc.mpr hL.le
    have hfn : v = u₁ - fun y ↦ c * u₂ y := rfl
    rw [hfn, derivWithin_sub (h1_d1 0 h0) ((h2_d1 0 h0).const_mul _),
      derivWithin_const_mul _ (h2_d1 0 h0), Pi.sub_apply]
    linear_combination hu₁_bc0 - c * hu₂_bc0
  have hv0 : v 0 = 0 := by
    dsimp only [v, c]
    field_simp [hu₂_0]
    ring
  intro x hx
  have hvx := ode_ivp_eq_zero_of_zero_at_zero hL hq_cont hv_cd hv_ode hv_bc0 hv0 x hx
  exact sub_eq_zero.mp hvx

/-- Equivalence between the `L^2(0, L)` eigenvalue equation `(k^2 • V_q(k)) u = lam • u` and the
classical 1D homogeneous Helmholtz boundary value problem `HomogeneousHelmholtz1D k L q lam u`
for `lam ≠ 0` and continuous `q, u` on `[0, L]`. -/
theorem eigen_volumePotential1D_iff {k L : ℝ} (hk : 0 < k) (hL : 0 < L)
    {q : ℝ → ℝ} (hq : MemLp q ⊤ (measure1D L))
    (hq_cont : ContinuousOn q (Set.Icc 0 L))
    {lam : ℂ} (hlam : lam ≠ 0)
    {u : ℝ → ℂ} (hu : MemLp u 2 (measure1D L))
    (hu_cont : ContinuousOn u (Set.Icc 0 L)) :
    ((k : ℂ) ^ 2 • volumePotential1D k L hk hL (fun x ↦ (q x : ℂ)) hq.ofReal)
        (hu.toLp u) = lam • (hu.toLp u) ↔
      HomogeneousHelmholtz1D k L q lam u := by
  let g : ℝ → ℂ := fun y ↦ (k : ℂ) ^ 2 * ((q y : ℂ) / lam) * u y
  let w : ℝ → ℂ := greenTransform1D k L g
  have hg_cont : ContinuousOn g (Set.Icc 0 L) :=
    (continuousOn_const.mul
      ((Complex.continuous_ofReal.comp_continuousOn hq_cont).div_const lam)).mul hu_cont
  have hw_pde := greenTransform1D_solves_helmholtz hk hL hg_cont
  have hw_ae :
      (((k : ℂ) ^ 2 • volumePotential1D k L hk hL (fun x ↦ (q x : ℂ)) hq.ofReal)
        (hu.toLp u)) =ᵐ[measure1D L] fun x ↦ lam * w x := by
    have h1 := volumePotential1D_ae_eq_greenTransform1D
      (a := fun x ↦ (q x : ℂ)) hk hL hq.ofReal hu
    filter_upwards [Lp.coeFn_smul ((k : ℂ) ^ 2)
      (volumePotential1D k L hk hL (fun x ↦ (q x : ℂ)) hq.ofReal (hu.toLp u)), h1] with x hsm hx1
    dsimp only [w]
    rw [smul_apply, hsm, Pi.smul_apply, smul_eq_mul, hx1, greenTransform1D_def,
      greenTransform1D_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [g]
    field_simp [hlam]
  constructor
  · intro heig
    rw [Lp.ext_iff] at heig
    have hu_ae_w : u =ᵐ[measure1D L] w := by
      filter_upwards [hu.coeFn_toLp, heig, hw_ae, Lp.coeFn_smul lam (hu.toLp u)] with
        x hux heigx hwx hlamx
      rw [heigx, hlamx, Pi.smul_apply, smul_eq_mul, hux] at hwx
      exact mul_left_cancel₀ hlam hwx
    have hu_eq_w : Set.EqOn u w (Set.Icc 0 L) :=
      eqOn_Icc_of_ae_measure1D hL hu_cont hw_pde.1.continuousOn hu_ae_w
    rw [homogeneousHelmholtz1D_def]
    refine ⟨hL, hw_pde.1.congr hu_eq_w, ?_, ?_, ?_⟩
    · intro x hx
      have hx_nhds : Set.Icc 0 L ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
      have hd2_u : deriv (deriv u) x = deriv (deriv w) x :=
        (Filter.eventuallyEq_of_mem hx_nhds hu_eq_w).deriv.deriv_eq
      have h1 := hw_pde.2.1 x hx
      have hux_eq := hu_eq_w (Set.Ioo_subset_Icc_self hx)
      rw [hd2_u, hux_eq]
      dsimp only [g] at h1
      rw [hux_eq] at h1
      linear_combination h1
    · have h0 : (0 : ℝ) ∈ Set.Icc 0 L := left_mem_Icc.mpr hL.le
      rw [derivWithin_congr hu_eq_w (hu_eq_w h0), hu_eq_w h0]
      exact hw_pde.2.2.1
    · have hL_mem : L ∈ Set.Icc 0 L := right_mem_Icc.mpr hL.le
      rw [derivWithin_congr hu_eq_w (hu_eq_w hL_mem), hu_eq_w hL_mem]
      exact hw_pde.2.2.2
  · intro hhom
    obtain ⟨_, hu_cd, hu_ode, hu_bc0, hu_bcL⟩ := (homogeneousHelmholtz1D_def k L q lam u).mp hhom
    have hid := greenIdentity1D hk hL hu_cd hu_bc0 hu_bcL
    have hu_eq_w : ∀ x ∈ Set.Icc 0 L, u x = w x := by
      intro x hx
      rw [hid x hx]
      dsimp only [w]
      rw [greenTransform1D_def, greenTransform1D_def, ← intervalIntegral.integral_neg]
      simp only [intervalIntegral.integral_of_le hL.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hode_y := hu_ode y hy
      dsimp only [g]
      linear_combination -helmholtzFundSol1D k (x - y) * hode_y
    have hx_dom : ∀ᵐ x ∂measure1D L, x ∈ domain1D L := by
      rw [measure1D_def]; exact ae_restrict_mem (measurableSet_domain1D L)
    rw [Lp.ext_iff]
    filter_upwards [hu.coeFn_toLp, hw_ae, Lp.coeFn_smul lam (hu.toLp u), hx_dom] with
      x hux hwx hlamx hxD
    rw [hwx, hlamx, Pi.smul_apply, smul_eq_mul, hux,
      hu_eq_w x (Set.Ioo_subset_Icc_self (mem_domain1D_iff.mp hxD))]

/-! ### Section 2: Boundary Energy Identity, Upper-Half-Plane Spectrum, and MBS Convergence -/

/-- Boundary energy identity obtained by multiplying `u'' + k^2 (1 + q/lam) u = 0` by `star u`,
integrating by parts on `[0, L]`, and taking imaginary parts. -/
theorem homogeneousHelmholtz1D_boundary_energy_identity {k L : ℝ}
    {q : ℝ → ℝ} (_hq_cont : ContinuousOn q (Set.Icc 0 L)) {lam : ℂ} (_hlam : lam ≠ 0)
    {u : ℝ → ℂ} (hu : HomogeneousHelmholtz1D k L q lam u) :
    k * (‖u 0‖ ^ 2 + ‖u L‖ ^ 2) =
      (k ^ 2 * lam.im / Complex.normSq lam) * ∫ x in (0 : ℝ)..L, q x * ‖u x‖ ^ 2 := by
  obtain ⟨hL, hu_cd, hu_ode, hu_bc0, hu_bcL⟩ := (homogeneousHelmholtz1D_def k L q lam u).mp hu
  obtain ⟨J, hzero, hjet_cont, hjet_deriv⟩ :=
    TauCeti.contDiffOn_Icc_iff_exists_continuous_jet.mp hu_cd
  have hJ0_within : ∀ x ∈ Set.Icc 0 L, HasDerivWithinAt (J 0) (J 1 x) (Set.Icc 0 L) x :=
    fun x hx ↦ TauCeti.hasDerivWithinAt_Icc_of_continuousOn
      (hjet_cont 0 (by norm_num)) (hjet_cont 1 (by norm_num)) (hjet_deriv 0 (by norm_num)) hx
  have hJ1_within : ∀ x ∈ Set.Icc 0 L, HasDerivWithinAt (J 1) (J 2 x) (Set.Icc 0 L) x :=
    fun x hx ↦ TauCeti.hasDerivWithinAt_Icc_of_continuousOn
      (hjet_cont 1 (by norm_num)) (hjet_cont 2 (by norm_num))
      (hjet_deriv 1 (by norm_num)) hx
  have hu_dw : ∀ x ∈ Set.Icc 0 L, derivWithin u (Set.Icc 0 L) x = J 1 x := by
    intro x hx
    exact ((hJ0_within x hx).congr hzero.symm (hzero hx).symm).derivWithin
      (uniqueDiffOn_Icc hL x hx)
  have hu0_eq : u 0 = J 0 0 := (hzero (left_mem_Icc.mpr hL.le)).symm
  have huL_eq : u L = J 0 L := (hzero (right_mem_Icc.mpr hL.le)).symm
  have hJ1_0 : J 1 0 = -Complex.I * (k : ℂ) * u 0 := by
    rw [← hu_dw 0 (left_mem_Icc.mpr hL.le)]
    calc derivWithin u (Set.Icc 0 L) 0 = -(-derivWithin u (Set.Icc 0 L) 0) := by ring
      _ = -(Complex.I * (k : ℂ) * u 0) := by rw [hu_bc0]
      _ = -Complex.I * (k : ℂ) * u 0 := by ring
  have hJ1_L : J 1 L = Complex.I * (k : ℂ) * u L := by
    rw [← hu_dw L (right_mem_Icc.mpr hL.le), hu_bcL]
  have hd2_eq := deriv_deriv_eq_jet_two hzero hjet_deriv
  have hstarJ0_within : ∀ x ∈ Set.Icc 0 L,
      HasDerivWithinAt (fun t : ℝ ↦ star (J 0 t)) (star (J 1 x)) (Set.Icc 0 L) x :=
    fun x hx ↦ (starL ℝ).hasFDerivAt.comp_hasDerivWithinAt x (hJ0_within x hx)
  have hstarJ1_cont : ContinuousOn (fun t : ℝ ↦ star (J 1 t)) (Set.Icc 0 L) :=
    (starL ℝ).continuous.comp_continuousOn (hjet_cont 1 (by norm_num))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (u := fun t : ℝ ↦ star (J 0 t)) (v := J 1)
    (fun x hx ↦ Set.uIcc_of_le hL.le ▸ hstarJ0_within x (Set.uIcc_of_le hL.le ▸ hx))
    (fun x hx ↦ Set.uIcc_of_le hL.le ▸ hJ1_within x (Set.uIcc_of_le hL.le ▸ hx))
    (hstarJ1_cont.intervalIntegrable_of_Icc hL.le)
    ((hjet_cont 2 (by norm_num)).intervalIntegrable_of_Icc hL.le)
  have hibp_im := congrArg Complex.im hibp
  have hlhs_im : (∫ x in (0 : ℝ)..L, star (J 0 x) * J 2 x).im =
      (k ^ 2 * lam.im / Complex.normSq lam) * ∫ x in (0 : ℝ)..L, q x * ‖u x‖ ^ 2 := by
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm (μ := volume)
      (((starL ℝ).continuous.comp_continuousOn (hjet_cont 0 (by norm_num))).mul
        (hjet_cont 2 (by norm_num)) |>.intervalIntegrable_of_Icc hL.le)
    simp only [Pi.mul_apply, Function.comp_apply, starL_apply] at hcomm
    change (∫ x in (0 : ℝ)..L, star (J 0 x) * J 2 x).im = _
    rw [← Complex.imCLM_apply, ← hcomm, ← intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_of_le hL.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hode_x := hu_ode x hx
    have hJ2x : J 2 x = -((k : ℂ) ^ 2 * (1 + (q x : ℂ) / lam) * u x) := by
      rw [← hd2_eq x hx]; linear_combination hode_x
    rw [Complex.imCLM_apply, hzero (Set.Ioo_subset_Icc_self hx), hJ2x]
    have hprod : star (u x) * -((k : ℂ) ^ 2 * (1 + (q x : ℂ) / lam) * u x) =
        -((k : ℂ) ^ 2 * (1 + (q x : ℂ) / lam)) * ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
      rw [show star (u x) * -((k : ℂ) ^ 2 * (1 + (q x : ℂ) / lam) * u x) =
        -((k : ℂ) ^ 2 * (1 + (q x : ℂ) / lam)) * (star (u x) * u x) by ring,
        Complex.star_def, Complex.conj_mul']
      push_cast; rfl
    rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    have hcoef_im : (-((k : ℂ) ^ 2 * (1 + (q x : ℂ) / lam))).im =
        k ^ 2 * q x * (lam.im / Complex.normSq lam) := by
      have hdiv : ((q x : ℂ) / lam).im = -q x * lam.im / Complex.normSq lam := by
        rw [div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          add_zero, Complex.inv_im]
        ring
      have hk2_re : ((k : ℂ) ^ 2).re = k ^ 2 := by simp [sq]
      have hk2_im : ((k : ℂ) ^ 2).im = 0 := by simp [sq]
      rw [Complex.neg_im, Complex.mul_im, hk2_re, hk2_im, zero_mul, add_zero,
        Complex.add_im, Complex.one_im, zero_add, hdiv]
      ring
    rw [hcoef_im]
    ring
  have hrhs_int_im : (∫ x in (0 : ℝ)..L, star (J 1 x) * J 1 x).im = 0 := by
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm (μ := volume)
      (hstarJ1_cont.mul (hjet_cont 1 (by norm_num)) |>.intervalIntegrable_of_Icc hL.le)
    simp only [Pi.mul_apply] at hcomm
    rw [← Complex.imCLM_apply, ← hcomm]
    have hzero_int : (∫ x in (0 : ℝ)..L, Complex.imCLM (star (J 1 x) * J 1 x)) =
        ∫ _ in (0 : ℝ)..L, (0 : ℝ) :=
      intervalIntegral.integral_congr fun x _ ↦ by
        simp [Complex.imCLM_apply, Complex.mul_im, mul_comm]
    rw [hzero_int, intervalIntegral.integral_zero]
  have hbnd_im : (star (J 0 L) * J 1 L - star (J 0 0) * J 1 0).im =
      k * (‖u 0‖ ^ 2 + ‖u L‖ ^ 2) := by
    rw [← hu0_eq, ← huL_eq, hJ1_0, hJ1_L]
    have hL_term : star (u L) * (Complex.I * (k : ℂ) * u L) =
        Complex.I * (k : ℂ) * ((‖u L‖ ^ 2 : ℝ) : ℂ) := by
      rw [show star (u L) * (Complex.I * (k : ℂ) * u L) =
        Complex.I * (k : ℂ) * (star (u L) * u L) by ring,
        Complex.star_def, Complex.conj_mul']
      push_cast; rfl
    have h0_term : star (u 0) * (-Complex.I * (k : ℂ) * u 0) =
        -Complex.I * (k : ℂ) * ((‖u 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [show star (u 0) * (-Complex.I * (k : ℂ) * u 0) =
        -Complex.I * (k : ℂ) * (star (u 0) * u 0) by ring,
        Complex.star_def, Complex.conj_mul']
      push_cast; rfl
    rw [hL_term, h0_term, Complex.sub_im]
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, Complex.neg_re]
    ring
  rw [hlhs_im, Complex.sub_im, hbnd_im, hrhs_int_im, sub_zero] at hibp_im
  exact hibp_im.symm

/-- Strict upper-half-plane localization (`0 < lam.im`) for nontrivial solutions of
`HomogeneousHelmholtz1D` with an admissible medium `q`. -/
theorem homogeneousHelmholtz1D_im_pos {k L : ℝ} (hk : 0 < k)
    {q : ℝ → ℝ} (hq_adm : IsAdmissibleMedium1D L q) (hq_cont : ContinuousOn q (Set.Icc 0 L))
    {lam : ℂ} (hlam : lam ≠ 0) {u : ℝ → ℂ} (hu : HomogeneousHelmholtz1D k L q lam u)
    (hu_ne : ∃ x ∈ Set.Icc 0 L, u x ≠ 0) :
    0 < lam.im := by
  obtain ⟨hL, _, _, hq_nonneg, _⟩ := (isAdmissibleMedium1D_def L q).mp hq_adm
  have hu0 : u 0 ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hne⟩ := hu_ne
    exact hne (homogeneousHelmholtz1D_eq_zero_of_zero_at_zero hq_cont hu h0 x hx)
  have hlhs_pos : 0 < k * (‖u 0‖ ^ 2 + ‖u L‖ ^ 2) := by
    have h0 : 0 < ‖u 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    positivity
  have hid := homogeneousHelmholtz1D_boundary_energy_identity hq_cont hlam hu
  have hint_nonneg : 0 ≤ ∫ x in (0 : ℝ)..L, q x * ‖u x‖ ^ 2 :=
    intervalIntegral.integral_nonneg hL.le fun x _ ↦ mul_nonneg (hq_nonneg x) (sq_nonneg _)
  by_contra hle
  push Not at hle
  have hfac_nonpos : k ^ 2 * lam.im / Complex.normSq lam ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) hle)
      (Complex.normSq_nonneg lam)
  have hrhs_nonpos :
      (k ^ 2 * lam.im / Complex.normSq lam) * ∫ x in (0 : ℝ)..L, q x * ‖u x‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hfac_nonpos hint_nonneg
  linarith

/-! #### Weak/Fubini $L^\infty$ Spectral Localization -/

private lemma integral_mul_deriv_add_deriv_mul_of_integral {x : ℝ} (hx : 0 ≤ x)
    {f g f' g' : ℝ → ℂ}
    (hf' : IntervalIntegrable f' volume 0 x)
    (hg' : IntervalIntegrable g' volume 0 x)
    (hf : ∀ t ∈ Set.Icc 0 x, f t - f 0 = ∫ s in (0 : ℝ)..t, f' s)
    (hg : ∀ t ∈ Set.Icc 0 x, g t - g 0 = ∫ s in (0 : ℝ)..t, g' s) :
    (∫ t in (0 : ℝ)..x, (f t * g' t + f' t * g t)) = f x * g x - f 0 * g 0 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  let F : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, f' s
  let G : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, g' s
  let I : Set ℝ := Set.Ioo 0 x
  let μ : Measure ℝ := volume.restrict I
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  have hf'_int : Integrable f' μ := hf'.1.congr_set_ae Ioo_ae_eq_Ioc
  have hg'_int : Integrable g' μ := hg'.1.congr_set_ae Ioo_ae_eq_Ioc
  have hF_cont : ContinuousOn F (Set.Icc 0 x) := by
    have h1 : IntegrableOn f' [[(0 : ℝ), x]] volume := by
      rw [Set.uIcc_of_le hx_pos.le]
      exact hf'.1.congr_set_ae Ioc_ae_eq_Icc.symm
    exact Set.uIcc_of_le hx_pos.le ▸ intervalIntegral.continuousOn_primitive_interval h1
  have hG_cont : ContinuousOn G (Set.Icc 0 x) := by
    have h1 : IntegrableOn g' [[(0 : ℝ), x]] volume := by
      rw [Set.uIcc_of_le hx_pos.le]
      exact hg'.1.congr_set_ae Ioc_ae_eq_Icc.symm
    exact Set.uIcc_of_le hx_pos.le ▸ intervalIntegral.continuousOn_primitive_interval h1
  have hF_int : IntervalIntegrable F volume 0 x := hF_cont.intervalIntegrable_of_Icc hx_pos.le
  have hG_int : IntervalIntegrable G volume 0 x := hG_cont.intervalIntegrable_of_Icc hx_pos.le
  have hFg'_int : IntervalIntegrable (fun t ↦ F t * g' t) volume 0 x :=
    hg'.continuousOn_mul (Set.uIcc_of_le hx_pos.le ▸ hF_cont)
  have hf'G_int : IntervalIntegrable (fun t ↦ f' t * G t) volume 0 x := by
    simpa [mul_comm] using hf'.continuousOn_mul (Set.uIcc_of_le hx_pos.le ▸ hG_cont)
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ f' p.1 * g' p.2) (μ.prod μ) :=
    hf'_int.mul_prod hg'_int
  let A : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let B : Set (ℝ × ℝ) := {p | p.2 < p.1}
  let D : Set (ℝ × ℝ) := {p | p.1 = p.2}
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_fst measurable_snd
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_snd measurable_fst
  have hD_meas : MeasurableSet D := isClosed_diagonal.measurableSet
  have hD_null : (μ.prod μ) D = 0 := by
    rw [MeasureTheory.Measure.prod_apply hD_meas]
    have hrow : ∀ s : ℝ, μ (Prod.mk s ⁻¹' D) = 0 := by
      intro s
      have hpre : Prod.mk s ⁻¹' D = {s} := by ext t; simp [D, eq_comm]
      rw [hpre, Measure.restrict_apply (measurableSet_singleton s)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton s)
    simp only [hrow, lintegral_zero]
  have huniv : (Set.univ : Set (ℝ × ℝ)) = (A ∪ B) ∪ D := by
    ext p
    simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, A, B, D, true_iff]
    rcases lt_trichotomy p.1 p.2 with h | h | h <;> simp [h]
  have hdisj_AB_D : Disjoint (A ∪ B) D :=
    Set.disjoint_left.mpr fun p hp1 hp2 ↦ by rcases hp1 with h | h <;> simp_all [A, B, D]
  have hdisj_A_B : Disjoint A B := by
    refine Set.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    change p.1 < p.2 at hp1
    change p.2 < p.1 at hp2
    exact lt_asymm hp1 hp2
  have hprod_eq : (∫ p : ℝ × ℝ, f' p.1 * g' p.2 ∂(μ.prod μ)) = F x * G x := by
    rw [MeasureTheory.integral_prod _ hprod_int]
    simp_rw [MeasureTheory.integral_const_mul]
    rw [MeasureTheory.integral_mul_const]
    have hFx : (∫ s, f' s ∂μ) = F x := by
      dsimp only [F, μ, I]
      rw [intervalIntegral.integral_of_le hx_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hGx : (∫ t, g' t ∂μ) = G x := by
      dsimp only [G, μ, I]
      rw [intervalIntegral.integral_of_le hx_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hFx, hGx]
  have hA_eq : (∫ p in A, f' p.1 * g' p.2 ∂(μ.prod μ)) = ∫ t in (0 : ℝ)..x, F t * g' t := by
    rw [← MeasureTheory.integral_indicator hA_meas,
      MeasureTheory.integral_prod_symm _ (hprod_int.indicator hA_meas)]
    rw [intervalIntegral.integral_of_le hx_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hinner : (∫ s, A.indicator (fun p ↦ f' p.1 * g' p.2) (s, t) ∂μ) =
        ∫ s in Set.Ioo 0 t, f' s * g' t := by
      dsimp only [μ, I]
      calc (∫ s in Set.Ioo 0 x, A.indicator (fun p ↦ f' p.1 * g' p.2) (s, t))
          = ∫ s in Set.Ioo 0 x, (Set.Ioo 0 t).indicator (fun s ↦ f' s * g' t) s := by
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
            have hiff : (s, t) ∈ A ↔ s ∈ Set.Ioo 0 t :=
              ⟨fun hst ↦ ⟨hs.1, hst⟩, fun hst ↦ hst.2⟩
            by_cases hst : (s, t) ∈ A
            · rw [Set.indicator_of_mem hst, Set.indicator_of_mem (hiff.mp hst)]
            · rw [Set.indicator_of_notMem hst, Set.indicator_of_notMem (mt hiff.mpr hst)]
        _ = ∫ s in Set.Ioo 0 x ∩ Set.Ioo 0 t, f' s * g' t :=
            MeasureTheory.setIntegral_indicator measurableSet_Ioo
        _ = ∫ s in Set.Ioo 0 t, f' s * g' t := by
            rw [Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right ht.2.le)]
    rw [hinner, MeasureTheory.integral_mul_const]
    dsimp only [F]
    rw [intervalIntegral.integral_of_le ht.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hB_eq : (∫ p in B, f' p.1 * g' p.2 ∂(μ.prod μ)) = ∫ t in (0 : ℝ)..x, f' t * G t := by
    rw [← MeasureTheory.integral_indicator hB_meas,
      MeasureTheory.integral_prod _ (hprod_int.indicator hB_meas)]
    rw [intervalIntegral.integral_of_le hx_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hinner : (∫ s, B.indicator (fun p ↦ f' p.1 * g' p.2) (t, s) ∂μ) =
        ∫ s in Set.Ioo 0 t, f' t * g' s := by
      dsimp only [μ, I]
      calc (∫ s in Set.Ioo 0 x, B.indicator (fun p ↦ f' p.1 * g' p.2) (t, s))
          = ∫ s in Set.Ioo 0 x, (Set.Ioo 0 t).indicator (fun s ↦ f' t * g' s) s := by
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
            have hiff : (t, s) ∈ B ↔ s ∈ Set.Ioo 0 t :=
              ⟨fun hts ↦ ⟨hs.1, hts⟩, fun hts ↦ hts.2⟩
            by_cases hts : (t, s) ∈ B
            · rw [Set.indicator_of_mem hts, Set.indicator_of_mem (hiff.mp hts)]
            · rw [Set.indicator_of_notMem hts, Set.indicator_of_notMem (mt hiff.mpr hts)]
        _ = ∫ s in Set.Ioo 0 x ∩ Set.Ioo 0 t, f' t * g' s :=
            MeasureTheory.setIntegral_indicator measurableSet_Ioo
        _ = ∫ s in Set.Ioo 0 t, f' t * g' s := by
            rw [Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right ht.2.le)]
    rw [hinner, MeasureTheory.integral_const_mul]
    dsimp only [G]
    rw [intervalIntegral.integral_of_le ht.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hquad : (∫ t in (0 : ℝ)..x, (F t * g' t + f' t * G t)) = F x * G x := by
    rw [intervalIntegral.integral_add hFg'_int hf'G_int, ← hA_eq, ← hB_eq,
      ← MeasureTheory.setIntegral_union hdisj_A_B hB_meas
        hprod_int.integrableOn hprod_int.integrableOn,
      ← add_zero (∫ p in A ∪ B, f' p.1 * g' p.2 ∂(μ.prod μ)),
      ← MeasureTheory.setIntegral_measure_zero (f := fun p ↦ f' p.1 * g' p.2) hD_null,
      ← MeasureTheory.setIntegral_union hdisj_AB_D hD_meas
        hprod_int.integrableOn hprod_int.integrableOn,
      ← huniv, MeasureTheory.setIntegral_univ, hprod_eq]
  have hlin : (∫ t in (0 : ℝ)..x, (f 0 * g' t + f' t * g 0)) = f 0 * G x + F x * g 0 := by
    rw [intervalIntegral.integral_add (hg'.const_mul _) (hf'.mul_const _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  have hcongr : (∫ t in (0 : ℝ)..x, (f t * g' t + f' t * g t)) =
      (∫ t in (0 : ℝ)..x, (f 0 * g' t + f' t * g 0)) +
        (∫ t in (0 : ℝ)..x, (F t * g' t + f' t * G t)) := by
    rw [← intervalIntegral.integral_add
      ((hg'.const_mul _).add (hf'.mul_const _)) (hFg'_int.add hf'G_int)]
    simp only [intervalIntegral.integral_of_le hx_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hft : f t = f 0 + F t := by linear_combination hf t (Set.Ioo_subset_Icc_self ht)
    have hgt : g t = g 0 + G t := by linear_combination hg t (Set.Ioo_subset_Icc_self ht)
    rw [hft, hgt]; ring
  rw [hcongr, hlin, hquad]
  have hfx : f x = f 0 + F x := by linear_combination hf x (right_mem_Icc.mpr hx_pos.le)
  have hgx : g x = g 0 + G x := by linear_combination hg x (right_mem_Icc.mpr hx_pos.le)
  rw [hfx, hgx]; ring

private lemma exp_mul_integral_eq {x : ℝ} (hx : 0 ≤ x) (c : ℂ) {h : ℝ → ℂ}
    (hh : IntervalIntegrable h volume 0 x) :
    Complex.exp (c * (x : ℂ)) * (∫ y in (0 : ℝ)..x, h y) =
      ∫ t in (0 : ℝ)..x,
        (Complex.exp (c * (t : ℂ)) * h t +
          (c * Complex.exp (c * (t : ℂ))) * (∫ y in (0 : ℝ)..t, h y)) := by
  have he_int : IntervalIntegrable (fun t : ℝ ↦ c * Complex.exp (c * (t : ℂ))) volume 0 x :=
    (continuous_const.mul (continuous_cexp_ik c)).intervalIntegrable 0 x
  have he_sub : ∀ t ∈ Set.Icc 0 x,
      Complex.exp (c * (t : ℂ)) - Complex.exp (c * ((0 : ℝ) : ℂ)) =
        ∫ s in (0 : ℝ)..t, c * Complex.exp (c * (s : ℂ)) := fun t _ ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_cexp_mul_real c s)
      ((continuous_const.mul (continuous_cexp_ik c)).intervalIntegrable 0 t)).symm
  have h0 : (∫ s in (0 : ℝ)..0, h s) = 0 := intervalIntegral.integral_same
  have h := integral_mul_deriv_add_deriv_mul_of_integral
    (g := fun t : ℝ ↦ ∫ y in (0 : ℝ)..t, h y) hx he_int hh he_sub
    (fun _ _ ↦ by rw [h0, sub_zero])
  rw [h0, mul_zero, sub_zero] at h
  rw [← h]

private lemma greenTransform1D_weak_primitives {k L : ℝ} (hk : 0 < k) (hL : 0 < L)
    {g₀ : ℝ → ℂ} (hg₀ : IntervalIntegrable g₀ volume 0 L) :
    let f₁ : ℝ → ℂ := fun y ↦ Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ)) * g₀ y
    let f₂ : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * g₀ y
    let I₁ : ℝ → ℂ := fun x ↦ ∫ y in (0 : ℝ)..x, f₁ y
    let I₂ : ℝ → ℂ := fun x ↦ ∫ y in x..L, f₂ y
    let W₀ : ℝ → ℂ := fun x ↦
      (Complex.I / (2 * (k : ℂ))) *
        (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * I₁ x +
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * I₂ x)
    let W₁ : ℝ → ℂ := fun x ↦
      -(1 / 2 : ℂ) *
        (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * I₁ x -
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * I₂ x)
    let W₂ : ℝ → ℂ := fun x ↦ -(k : ℂ) ^ 2 * W₀ x - g₀ x
    Set.EqOn W₀ (greenTransform1D k L g₀) (Set.Icc 0 L) ∧
      ContinuousOn W₀ (Set.Icc 0 L) ∧ ContinuousOn W₁ (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, W₀ x - W₀ 0 = ∫ t in (0 : ℝ)..x, W₁ t) ∧
      (∀ x ∈ Set.Icc 0 L, W₁ x - W₁ 0 = ∫ t in (0 : ℝ)..x, W₂ t) ∧
      -W₁ 0 = Complex.I * (k : ℂ) * W₀ 0 ∧
      W₁ L = Complex.I * (k : ℂ) * W₀ L := by
  intro f₁ f₂ I₁ I₂ W₀ W₁ W₂
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hf₁_int : IntervalIntegrable f₁ volume 0 L :=
    hg₀.continuousOn_mul (continuous_cexp_ik _).continuousOn
  have hf₂_int : IntervalIntegrable f₂ volume 0 L :=
    hg₀.continuousOn_mul (continuous_cexp_ik _).continuousOn
  have hI₁_cont : ContinuousOn I₁ (Set.Icc 0 L) := by
    have h1 : IntegrableOn f₁ [[(0 : ℝ), L]] volume := by
      rw [Set.uIcc_of_le hL.le]; exact hf₁_int.1.congr_set_ae Ioc_ae_eq_Icc.symm
    exact Set.uIcc_of_le hL.le ▸ intervalIntegral.continuousOn_primitive_interval h1
  let J₂ : ℝ → ℂ := fun x ↦ ∫ y in (0 : ℝ)..x, f₂ y
  let C₂ : ℂ := ∫ y in (0 : ℝ)..L, f₂ y
  have hJ₂_cont : ContinuousOn J₂ (Set.Icc 0 L) := by
    have h1 : IntegrableOn f₂ [[(0 : ℝ), L]] volume := by
      rw [Set.uIcc_of_le hL.le]; exact hf₂_int.1.congr_set_ae Ioc_ae_eq_Icc.symm
    exact Set.uIcc_of_le hL.le ▸ intervalIntegral.continuousOn_primitive_interval h1
  have hI₂_eq : Set.EqOn I₂ (fun x ↦ C₂ - J₂ x) (Set.Icc 0 L) := by
    intro x hx
    have hx_u : x ∈ [[(0 : ℝ), L]] := Set.uIcc_of_le hL.le ▸ hx
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hf₂_int.mono_set (Set.uIcc_subset_uIcc_left hx_u))
      (hf₂_int.mono_set (Set.uIcc_subset_uIcc_right hx_u)))
  have hI₂_cont : ContinuousOn I₂ (Set.Icc 0 L) :=
    (continuousOn_const.sub hJ₂_cont).congr hI₂_eq
  have hW₀_cont : ContinuousOn W₀ (Set.Icc 0 L) :=
    continuousOn_const.mul
      (((continuous_cexp_ik _).continuousOn.mul hI₁_cont).add
        ((continuous_cexp_ik _).continuousOn.mul hI₂_cont))
  have hW₁_cont : ContinuousOn W₁ (Set.Icc 0 L) :=
    continuousOn_const.mul
      (((continuous_cexp_ik _).continuousOn.mul hI₁_cont).sub
        ((continuous_cexp_ik _).continuousOn.mul hI₂_cont))
  have hcancel1 : ∀ t : ℝ,
      Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * f₁ t = g₀ t := by
    intro t
    dsimp only [f₁]
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : Complex.I * (k : ℂ) * (t : ℂ) + -Complex.I * (k : ℂ) * (t : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]
  have hcancel2 : ∀ t : ℝ,
      Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * f₂ t = g₀ t := by
    intro t
    dsimp only [f₂]
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : -Complex.I * (k : ℂ) * (t : ℂ) + Complex.I * (k : ℂ) * (t : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]
  have hterm1 : ∀ x ∈ Set.Icc 0 L,
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * I₁ x -
        Complex.exp (Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ)) * I₁ 0 =
        ∫ t in (0 : ℝ)..x,
          (g₀ t + Complex.I * (k : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * I₁ t)) := by
    intro x hx
    have hx_u : x ∈ [[(0 : ℝ), L]] := Set.uIcc_of_le hL.le ▸ hx
    have h1 := exp_mul_integral_eq hx.1 (Complex.I * (k : ℂ))
      (hf₁_int.mono_set (Set.uIcc_subset_uIcc_left hx_u))
    have hI₁0 : I₁ 0 = 0 := intervalIntegral.integral_same
    rw [hI₁0, mul_zero, sub_zero]
    convert h1 using 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hcancel1 t]; ring
  have hterm2 : ∀ x ∈ Set.Icc 0 L,
      Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * I₂ x -
        Complex.exp (-Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ)) * I₂ 0 =
        ∫ t in (0 : ℝ)..x,
          (-g₀ t + -Complex.I * (k : ℂ) *
            (Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * I₂ t)) := by
    intro x hx
    have hx_u : x ∈ [[(0 : ℝ), L]] := Set.uIcc_of_le hL.le ▸ hx
    have hJ := exp_mul_integral_eq hx.1 (-Complex.I * (k : ℂ))
      (hf₂_int.mono_set (Set.uIcc_subset_uIcc_left hx_u))
    have hC : Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * C₂ -
        Complex.exp (-Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ)) * C₂ =
        ∫ t in (0 : ℝ)..x,
          (-Complex.I * (k : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))) * C₂ := by
      rw [intervalIntegral.integral_mul_const, ← sub_mul]
      congr 1
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_cexp_mul_real (-Complex.I * (k : ℂ)) s)
        ((continuous_const.mul (continuous_cexp_ik _)).intervalIntegrable 0 x)).symm
    have hJ0 : J₂ 0 = 0 := intervalIntegral.integral_same
    have hintC : IntervalIntegrable
        (fun t : ℝ ↦ (-Complex.I * (k : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))) * C₂)
        volume 0 x :=
      ((continuous_const.mul (continuous_cexp_ik _)).mul continuous_const).intervalIntegrable 0 x
    have hintJ : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * f₂ t +
          (-Complex.I * (k : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))) * J₂ t)
        volume 0 x := by
      have ha : IntervalIntegrable
          (fun t : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * f₂ t) volume 0 x :=
        (hg₀.mono_set (Set.uIcc_subset_uIcc_left hx_u)).congr fun t _ ↦ (hcancel2 t).symm
      have hb : IntervalIntegrable
          (fun t : ℝ ↦ (-Complex.I * (k : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))) *
            J₂ t) volume 0 x :=
        (((continuous_const.mul (continuous_cexp_ik _)).continuousOn.mul hJ₂_cont).mono
          (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)).intervalIntegrable
      exact ha.add hb
    rw [hI₂_eq hx, hI₂_eq (left_mem_Icc.mpr hL.le)]
    dsimp only
    rw [hJ0, sub_zero]
    calc Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (C₂ - J₂ x) -
          Complex.exp (-Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ)) * C₂
        = (Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * C₂ -
            Complex.exp (-Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ)) * C₂) -
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * J₂ x := by ring
      _ = (∫ t in (0 : ℝ)..x,
            (-Complex.I * (k : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))) * C₂) -
          ∫ t in (0 : ℝ)..x,
            (Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * f₂ t +
              (-Complex.I * (k : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))) * J₂ t) := by
            rw [hC, hJ]
      _ = ∫ t in (0 : ℝ)..x,
            ((-Complex.I * (k : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))) * C₂ -
              (Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * f₂ t +
                (-Complex.I * (k : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))) * J₂ t)) :=
            (intervalIntegral.integral_sub hintC hintJ).symm
      _ = ∫ t in (0 : ℝ)..x,
            (-g₀ t + -Complex.I * (k : ℂ) *
              (Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * I₂ t)) := by
            simp only [intervalIntegral.integral_of_le hx.1,
              MeasureTheory.integral_Ioc_eq_integral_Ioo]
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
            have ht_icc : t ∈ Set.Icc 0 L := ⟨ht.1.le, ht.2.le.trans hx.2⟩
            rw [hI₂_eq ht_icc, hcancel2 t]; ring
  have hint_t1 : ∀ x ∈ Set.Icc 0 L, IntervalIntegrable
      (fun t : ℝ ↦ g₀ t + Complex.I * (k : ℂ) *
        (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * I₁ t)) volume 0 x := by
    intro x hx
    have hx_u : x ∈ [[(0 : ℝ), L]] := Set.uIcc_of_le hL.le ▸ hx
    have hsub : Set.uIcc 0 x ⊆ Set.Icc 0 L := by
      rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2
    exact (hg₀.mono_set (Set.uIcc_subset_uIcc_left hx_u)).add
      ((continuousOn_const.mul ((continuous_cexp_ik _).continuousOn.mul hI₁_cont)).mono
        hsub).intervalIntegrable
  have hint_t2 : ∀ x ∈ Set.Icc 0 L, IntervalIntegrable
      (fun t : ℝ ↦ -g₀ t + -Complex.I * (k : ℂ) *
        (Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * I₂ t)) volume 0 x := by
    intro x hx
    have hx_u : x ∈ [[(0 : ℝ), L]] := Set.uIcc_of_le hL.le ▸ hx
    have hsub : Set.uIcc 0 x ⊆ Set.Icc 0 L := by
      rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2
    exact (hg₀.mono_set (Set.uIcc_subset_uIcc_left hx_u)).neg.add
      ((continuousOn_const.mul ((continuous_cexp_ik _).continuousOn.mul hI₂_cont)).mono
        hsub).intervalIntegrable
  refine ⟨fun x hx ↦ (greenTransform1D_eq_split hL hg₀ hx).symm, hW₀_cont, hW₁_cont, ?_, ?_, ?_, ?_⟩
  · intro x hx
    calc W₀ x - W₀ 0
        = (Complex.I / (2 * (k : ℂ))) *
            ((Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * I₁ x -
                Complex.exp (Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ)) * I₁ 0) +
              (Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * I₂ x -
                Complex.exp (-Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ)) * I₂ 0)) := by
          dsimp only [W₀]; ring
      _ = (Complex.I / (2 * (k : ℂ))) *
            ((∫ t in (0 : ℝ)..x,
                (g₀ t + Complex.I * (k : ℂ) *
                  (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * I₁ t))) +
              ∫ t in (0 : ℝ)..x,
                (-g₀ t + -Complex.I * (k : ℂ) *
                  (Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * I₂ t))) := by
          rw [hterm1 x hx, hterm2 x hx]
      _ = ∫ t in (0 : ℝ)..x,
            (Complex.I / (2 * (k : ℂ))) *
              ((g₀ t + Complex.I * (k : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * I₁ t)) +
                (-g₀ t + -Complex.I * (k : ℂ) *
                  (Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * I₂ t))) := by
          rw [← intervalIntegral.integral_add (hint_t1 x hx) (hint_t2 x hx),
            ← intervalIntegral.integral_const_mul]
      _ = ∫ t in (0 : ℝ)..x, W₁ t := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          dsimp only [W₁]
          field_simp [hk_ne]
          ring_nf
          rw [Complex.I_sq]; ring
  · intro x hx
    calc W₁ x - W₁ 0
        = -(1 / 2 : ℂ) *
            ((Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * I₁ x -
                Complex.exp (Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ)) * I₁ 0) -
              (Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * I₂ x -
                Complex.exp (-Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ)) * I₂ 0)) := by
          dsimp only [W₁]; ring
      _ = -(1 / 2 : ℂ) *
            ((∫ t in (0 : ℝ)..x,
                (g₀ t + Complex.I * (k : ℂ) *
                  (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * I₁ t))) -
              ∫ t in (0 : ℝ)..x,
                (-g₀ t + -Complex.I * (k : ℂ) *
                  (Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * I₂ t))) := by
          rw [hterm1 x hx, hterm2 x hx]
      _ = ∫ t in (0 : ℝ)..x,
            -(1 / 2 : ℂ) *
              ((g₀ t + Complex.I * (k : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * I₁ t)) -
                (-g₀ t + -Complex.I * (k : ℂ) *
                  (Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * I₂ t))) := by
          rw [← intervalIntegral.integral_sub (hint_t1 x hx) (hint_t2 x hx),
            ← intervalIntegral.integral_const_mul]
      _ = ∫ t in (0 : ℝ)..x, W₂ t := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          dsimp only [W₂, W₀]
          field_simp [hk_ne]
          ring
  · have hI₁0 : I₁ 0 = 0 := intervalIntegral.integral_same
    dsimp only [W₁, W₀]
    rw [hI₁0]
    field_simp [hk_ne]
    rw [Complex.I_sq]; ring
  · have hI₂L : I₂ L = 0 := intervalIntegral.integral_same
    dsimp only [W₁, W₀]
    rw [hI₂L]
    field_simp [hk_ne]
    rw [Complex.I_sq]; ring

/-- Every nonzero spectral value of `k ^ 2 • V_q(k)` on `L^2(0, L)` lies in the open upper
half-plane `0 < lam.im` for any admissible 1D medium `q` (`IsAdmissibleMedium1D L q`). -/
theorem spectrum_volumePotential1D_im_pos {k L : ℝ} (hk : 0 < k) (hL : 0 < L)
    {q : ℝ → ℝ} (hq_adm : IsAdmissibleMedium1D L q) (hq : MemLp q ⊤ (measure1D L)) :
    ∀ lam ∈ spectrum ℂ ((k : ℂ) ^ 2 • volumePotential1D k L hk hL (fun x ↦ (q x : ℂ)) hq.ofReal),
      lam = 0 ∨ 0 < lam.im := by
  intro lam hlam_spec
  by_cases hlam : lam = 0
  · exact Or.inl hlam
  · refine Or.inr ?_
    obtain ⟨_, _, _, hq_nonneg, _⟩ := (isAdmissibleMedium1D_def L q).mp hq_adm
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    let T := (k : ℂ) ^ 2 • volumePotential1D k L hk hL (fun x ↦ (q x : ℂ)) hq.ofReal
    have hT_comp : IsCompactOperator T :=
      (isCompactOperator_volumePotential1D hk hL hq.ofReal).smul ((k : ℂ) ^ 2)
    obtain ⟨φ, hφ_ne, hφ_eig⟩ :=
      exists_eigenvector_of_mem_spectrum_of_isCompactOperator hT_comp hlam_spec hlam
    have hφ_int : IntervalIntegrable (φ : ℝ → ℂ) volume 0 L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
      have h1 : IntegrableOn (φ : ℝ → ℂ) (domain1D L) volume := by
        simpa only [measure1D_def, IntegrableOn] using (Lp.memLp φ).integrable one_le_two
      rw [domain1D_def] at h1
      exact h1.congr_set_ae Ioo_ae_eq_Ioc.symm
    let c : ℝ → ℂ := fun y ↦ (k : ℂ) ^ 2 * ((q y : ℂ) / lam)
    have hc_top : MemLp c ⊤ (measure1D L) := by
      have h1 : MemLp (fun y : ℝ ↦ ((k : ℂ) ^ 2 / lam) * (q y : ℂ)) ⊤ (measure1D L) :=
        hq.ofReal.const_mul ((k : ℂ) ^ 2 / lam)
      convert h1 using 1
      ext y; dsimp only [c]; ring
    let Mq : ℝ := (eLpNorm q ⊤ (measure1D L)).toReal
    have hq_ae_le : ∀ᵐ y ∂measure1D L, ‖q y‖ ≤ Mq := by
      filter_upwards [ae_le_eLpNormEssSup (f := q) (μ := measure1D L)] with y hy
      rw [← eLpNorm_exponent_top hq.aestronglyMeasurable] at hy
      exact ENNReal.toReal_mono hq.eLpNorm_ne_top (by simpa [ofReal_norm] using hy)
    have hcg_int : IntervalIntegrable (fun y : ℝ ↦ c y * (φ : ℝ → ℂ) y) volume 0 L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
      have h1 : IntegrableOn (fun y : ℝ ↦ c y * (φ : ℝ → ℂ) y) (domain1D L) volume := by
        rw [IntegrableOn, ← measure1D_def]
        refine (((Lp.memLp φ).integrable one_le_two).norm.const_mul
          (‖(k : ℂ) ^ 2‖ * (Mq / ‖lam‖))).mono'
          (hc_top.aestronglyMeasurable.mul (Lp.memLp φ).aestronglyMeasurable) ?_
        filter_upwards [hq_ae_le] with y hy
        have hcy : ‖c y‖ ≤ ‖(k : ℂ) ^ 2‖ * (Mq / ‖lam‖) := by
          dsimp only [c]
          rw [norm_mul, norm_div, Complex.norm_real]
          gcongr
        calc ‖c y * (φ : ℝ → ℂ) y‖ = ‖c y‖ * ‖(φ : ℝ → ℂ) y‖ := norm_mul _ _
          _ ≤ (‖(k : ℂ) ^ 2‖ * (Mq / ‖lam‖)) * ‖(φ : ℝ → ℂ) y‖ :=
            mul_le_mul_of_nonneg_right hcy (norm_nonneg _)
      rw [domain1D_def] at h1
      exact h1.congr_set_ae Ioo_ae_eq_Ioc.symm
    let w₀ : ℝ → ℂ := greenTransform1D k L (fun y ↦ c y * (φ : ℝ → ℂ) y)
    have hw₀_cont : ContinuousOn w₀ (Set.Icc 0 L) :=
      continuousOn_greenTransform1D_of_intervalIntegrable hL hcg_int
    have hφ_ae_w₀ : (φ : ℝ → ℂ) =ᵐ[measure1D L] w₀ := by
      have h1 := coeFn_volumePotential1D hk hL hq.ofReal φ
      have h2 := Lp.coeFn_smul lam φ
      have h3 := Lp.coeFn_smul ((k : ℂ) ^ 2)
        (volumePotential1D k L hk hL (fun x ↦ (q x : ℂ)) hq.ofReal φ)
      have heig_fn : ∀ x, (T φ : ℝ → ℂ) x = ((lam • φ : Lp ℂ 2 (measure1D L)) : ℝ → ℂ) x :=
        fun x ↦ congrFun (congrArg (fun g : Lp ℂ 2 (measure1D L) ↦ (g : ℝ → ℂ)) hφ_eig) x
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      have hx_eq := heig_fn x
      dsimp only [T] at hx_eq
      rw [smul_apply, hx3, Pi.smul_apply, smul_eq_mul, hx2, Pi.smul_apply, smul_eq_mul] at hx_eq
      have hmul : lam * (φ : ℝ → ℂ) x = lam * w₀ x := by
        calc lam * (φ : ℝ → ℂ) x =
              (k : ℂ) ^ 2 *
                ((volumePotential1D k L hk hL (fun x ↦ (q x : ℂ)) hq.ofReal φ : ℝ → ℂ) x) :=
              hx_eq.symm
          _ = (k : ℂ) ^ 2 *
                ∫ y, helmholtzFundSol1D k (x - y) * ((q y : ℂ) * φ y) ∂measure1D L :=
              congrArg ((k : ℂ) ^ 2 * ·) hx1
          _ = lam * greenTransform1D k L (fun y ↦ c y * (φ : ℝ → ℂ) y) x := by
              rw [greenTransform1D_def, intervalIntegral.integral_of_le hL.le,
                MeasureTheory.integral_Ioc_eq_integral_Ioo, ← domain1D_def, ← measure1D_def,
                ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
              refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
              dsimp only [c]
              field_simp [hlam]
      exact mul_left_cancel₀ hlam hmul
    let g₀ : ℝ → ℂ := fun y ↦ c y * w₀ y
    have hcg_ae_g₀ : (fun y : ℝ ↦ c y * (φ : ℝ → ℂ) y) =ᵐ[volume.restrict (Set.Ioc 0 L)] g₀ := by
      have hae_ioo : (fun y : ℝ ↦ c y * (φ : ℝ → ℂ) y) =ᵐ[measure1D L] g₀ := by
        filter_upwards [hφ_ae_w₀] with y hy
        dsimp only [g₀]; rw [hy]
      have hae_ioo' : (fun y : ℝ ↦ c y * (φ : ℝ → ℂ) y) =ᵐ[volume.restrict (Set.Ioo 0 L)] g₀ := by
        simpa only [measure1D_def, domain1D_def] using hae_ioo
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hae_ioo'
    have hg₀_int : IntervalIntegrable g₀ volume 0 L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
      exact MeasureTheory.Integrable.congr hcg_int.1 hcg_ae_g₀
    obtain ⟨_, hW₀_cont, hW₁_cont, hW₀_prim, hW₁_prim, hW_bc0, hW_bcL⟩ :=
      greenTransform1D_weak_primitives hk hL hg₀_int
    let f₁ : ℝ → ℂ := fun y ↦ Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ)) * g₀ y
    let f₂ : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * g₀ y
    let I₁ : ℝ → ℂ := fun x ↦ ∫ y in (0 : ℝ)..x, f₁ y
    let I₂ : ℝ → ℂ := fun x ↦ ∫ y in x..L, f₂ y
    let W₀ : ℝ → ℂ := fun x ↦
      (Complex.I / (2 * (k : ℂ))) *
        (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * I₁ x +
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * I₂ x)
    let W₁ : ℝ → ℂ := fun x ↦
      -(1 / 2 : ℂ) *
        (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * I₁ x -
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * I₂ x)
    let W₂ : ℝ → ℂ := fun x ↦ -(k : ℂ) ^ 2 * W₀ x - g₀ x
    have hW₀_eq_w₀ : Set.EqOn W₀ w₀ (Set.Icc 0 L) := by
      intro x hx
      dsimp only [W₀, I₁, I₂, f₁, f₂]
      rw [← greenTransform1D_eq_split hL hg₀_int hx]
      dsimp only [w₀]
      rw [greenTransform1D_def, greenTransform1D_def, intervalIntegral.integral_of_le hL.le,
        intervalIntegral.integral_of_le hL.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, ← domain1D_def, ← measure1D_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hφ_ae_w₀] with y hy
      dsimp only [g₀]; rw [hy]
    have hW₁_int : IntervalIntegrable W₁ volume 0 L := hW₁_cont.intervalIntegrable_of_Icc hL.le
    have hW₂_int : IntervalIntegrable W₂ volume 0 L :=
      ((hW₀_cont.intervalIntegrable_of_Icc hL.le).const_mul (-(k : ℂ) ^ 2)).sub hg₀_int
    -- Step 1: Boundary energy identity via Fubini IBP on (star ∘ W₀, W₁)
    have hstarW₁_int : IntervalIntegrable (fun t : ℝ ↦ star (W₁ t)) volume 0 L :=
      ((starL ℝ).continuous.comp_continuousOn hW₁_cont).intervalIntegrable_of_Icc hL.le
    have hstarW₀_prim : ∀ t ∈ Set.Icc 0 L,
        star (W₀ t) - star (W₀ 0) = ∫ s in (0 : ℝ)..t, star (W₁ s) := by
      intro t ht
      have hW₁_sub : IntervalIntegrable W₁ volume 0 t :=
        hW₁_int.mono_set (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le hL.le ▸ ht))
      have hcomm :=
        (starL ℝ).toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume) hW₁_sub
      simp only [ContinuousLinearEquiv.coe_coe, starL_apply] at hcomm
      rw [hcomm, ← star_sub, hW₀_prim t ht]
    have hibp_energy := integral_mul_deriv_add_deriv_mul_of_integral hL.le
      hstarW₁_int hW₂_int hstarW₀_prim hW₁_prim
    have hibp_im := congrArg Complex.im hibp_energy
    have hint_im : (∫ t in (0 : ℝ)..L, (star (W₀ t) * W₂ t + star (W₁ t) * W₁ t)).im =
        (k ^ 2 * lam.im / Complex.normSq lam) * ∫ x in (0 : ℝ)..L, q x * ‖W₀ x‖ ^ 2 := by
      have hint_integrable : IntervalIntegrable
          (fun t : ℝ ↦ star (W₀ t) * W₂ t + star (W₁ t) * W₁ t) volume 0 L :=
        (hW₂_int.continuousOn_mul
          (Set.uIcc_of_le hL.le ▸ (starL ℝ).continuous.comp_continuousOn hW₀_cont)).add
          ((((starL ℝ).continuous.comp_continuousOn hW₁_cont).mul
            hW₁_cont).intervalIntegrable_of_Icc hL.le)
      have hcomm' := Complex.imCLM.intervalIntegral_comp_comm (μ := volume) hint_integrable
      rw [← Complex.imCLM_apply, ← hcomm', ← intervalIntegral.integral_const_mul]
      simp only [intervalIntegral.integral_of_le hL.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hx_icc : x ∈ Set.Icc 0 L := Set.Ioo_subset_Icc_self hx
      have hW₂x : W₂ x = -((k : ℂ) ^ 2 * (1 + (q x : ℂ) / lam)) * W₀ x := by
        dsimp only [W₂, g₀, c]
        rw [← hW₀_eq_w₀ hx_icc]; ring
      rw [Complex.imCLM_apply, Complex.add_im, hW₂x]
      have hterm1 : (star (W₀ x) * (-((k : ℂ) ^ 2 * (1 + (q x : ℂ) / lam)) * W₀ x)).im =
          (k ^ 2 * lam.im / Complex.normSq lam) * (q x * ‖W₀ x‖ ^ 2) := by
        have hprod : star (W₀ x) * (-((k : ℂ) ^ 2 * (1 + (q x : ℂ) / lam)) * W₀ x) =
            -((k : ℂ) ^ 2 * (1 + (q x : ℂ) / lam)) * ((‖W₀ x‖ ^ 2 : ℝ) : ℂ) := by
          rw [show star (W₀ x) * (-((k : ℂ) ^ 2 * (1 + (q x : ℂ) / lam)) * W₀ x) =
            -((k : ℂ) ^ 2 * (1 + (q x : ℂ) / lam)) * (star (W₀ x) * W₀ x) by ring,
            Complex.star_def, Complex.conj_mul']
          push_cast; rfl
        rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
        have hdiv : ((q x : ℂ) / lam).im = -q x * lam.im / Complex.normSq lam := by
          rw [div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
            add_zero, Complex.inv_im]
          ring
        have hk2_re : ((k : ℂ) ^ 2).re = k ^ 2 := by simp [sq]
        have hk2_im : ((k : ℂ) ^ 2).im = 0 := by simp [sq]
        rw [Complex.neg_im, Complex.mul_im, hk2_re, hk2_im, zero_mul, add_zero,
          Complex.add_im, Complex.one_im, zero_add, hdiv]
        ring
      have hterm2 : (star (W₁ x) * W₁ x).im = 0 := by
        simp [Complex.mul_im, mul_comm]
      rw [hterm1, hterm2, add_zero]
    have hbnd_im : (star (W₀ L) * W₁ L - star (W₀ 0) * W₁ 0).im =
        k * (‖W₀ 0‖ ^ 2 + ‖W₀ L‖ ^ 2) := by
      have hW₁0_eq : W₁ 0 = -Complex.I * (k : ℂ) * W₀ 0 := by
        calc W₁ 0 = -(-W₁ 0) := by ring
          _ = -(Complex.I * (k : ℂ) * W₀ 0) := by rw [hW_bc0]
          _ = -Complex.I * (k : ℂ) * W₀ 0 := by ring
      have hW₁L_eq : W₁ L = Complex.I * (k : ℂ) * W₀ L := hW_bcL
      rw [hW₁0_eq, hW₁L_eq]
      have hL_term : star (W₀ L) * (Complex.I * (k : ℂ) * W₀ L) =
          Complex.I * (k : ℂ) * ((‖W₀ L‖ ^ 2 : ℝ) : ℂ) := by
        rw [show star (W₀ L) * (Complex.I * (k : ℂ) * W₀ L) =
          Complex.I * (k : ℂ) * (star (W₀ L) * W₀ L) by ring,
          Complex.star_def, Complex.conj_mul']
        push_cast; rfl
      have h0_term : star (W₀ 0) * (-Complex.I * (k : ℂ) * W₀ 0) =
          -Complex.I * (k : ℂ) * ((‖W₀ 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [show star (W₀ 0) * (-Complex.I * (k : ℂ) * W₀ 0) =
          -Complex.I * (k : ℂ) * (star (W₀ 0) * W₀ 0) by ring,
          Complex.star_def, Complex.conj_mul']
        push_cast; rfl
      rw [hL_term, h0_term, Complex.sub_im]
      simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, Complex.neg_re]
      ring
    rw [hint_im, hbnd_im] at hibp_im
    -- Step 2: Weak Gronwall uniqueness W₀ 0 = 0 → W₀ = 0 on [0, L]
    have hW₀0_ne : W₀ 0 ≠ 0 := by
      intro hW0_zero
      have hW1_zero : W₁ 0 = 0 := by
        calc W₁ 0 = -(-W₁ 0) := by ring
          _ = -(Complex.I * (k : ℂ) * W₀ 0) := by rw [hW_bc0]
          _ = 0 := by rw [hW0_zero]; ring
      let M : ℝ := ‖(k : ℂ) ^ 2‖ + ‖(k : ℂ) ^ 2‖ * (Mq / ‖lam‖)
      have hM_nonneg : 0 ≤ M := by
        have hMq_nonneg : 0 ≤ Mq := ENNReal.toReal_nonneg
        positivity
      let S : ℝ → ℝ := fun x ↦ Complex.normSq (W₀ x) + Complex.normSq (W₁ x)
      let S' : ℝ → ℝ := fun x ↦
        2 * (W₁ x * star (W₀ x)).re + 2 * (W₂ x * star (W₁ x)).re
      have hS0 : S 0 = 0 := by simp [S, hW0_zero, hW1_zero]
      have hS_cont : ContinuousOn S (Set.Icc 0 L) :=
        (Complex.continuous_normSq.comp_continuousOn hW₀_cont).add
          (Complex.continuous_normSq.comp_continuousOn hW₁_cont)
      have hS'_int : IntervalIntegrable S' volume 0 L := by
        have h1 : IntervalIntegrable (fun x : ℝ ↦ 2 * (W₁ x * star (W₀ x)).re) volume 0 L := by
          have hc : ContinuousOn (fun x : ℝ ↦ 2 * (W₁ x * star (W₀ x)).re) (Set.Icc 0 L) :=
            continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
              (hW₁_cont.mul ((starL ℝ).continuous.comp_continuousOn hW₀_cont)))
          exact hc.intervalIntegrable_of_Icc hL.le
        have h2 : IntervalIntegrable (fun x : ℝ ↦ 2 * (W₂ x * star (W₁ x)).re) volume 0 L := by
          have hm : IntervalIntegrable (fun x : ℝ ↦ star (W₁ x) * W₂ x) volume 0 L :=
            hW₂_int.continuousOn_mul
              (Set.uIcc_of_le hL.le ▸ (starL ℝ).continuous.comp_continuousOn hW₁_cont)
          have hm' : IntervalIntegrable (fun x : ℝ ↦ W₂ x * star (W₁ x)) volume 0 L :=
            hm.congr fun _ _ ↦ mul_comm _ _
          have hre : IntervalIntegrable (fun x : ℝ ↦ Complex.reCLM (W₂ x * star (W₁ x)))
              volume 0 L :=
            ⟨Complex.reCLM.integrable_comp hm'.1, Complex.reCLM.integrable_comp hm'.2⟩
          exact hre.const_mul 2
        exact h1.add h2
      have hS_prim : ∀ x ∈ Set.Icc 0 L, S x - S 0 = ∫ t in (0 : ℝ)..x, S' t := by
        intro x hx
        have hx_u : x ∈ [[(0 : ℝ), L]] := Set.uIcc_of_le hL.le ▸ hx
        have h0 := congrArg Complex.re (integral_mul_deriv_add_deriv_mul_of_integral hx.1
          (hstarW₁_int.mono_set (Set.uIcc_subset_uIcc_left hx_u))
          (hW₁_int.mono_set (Set.uIcc_subset_uIcc_left hx_u))
          (fun t ht ↦ hstarW₀_prim t ⟨ht.1, ht.2.trans hx.2⟩)
          (fun t ht ↦ hW₀_prim t ⟨ht.1, ht.2.trans hx.2⟩))
        have hstarW₁_prim : ∀ t ∈ Set.Icc 0 x,
            star (W₁ t) - star (W₁ 0) = ∫ s in (0 : ℝ)..t, star (W₂ s) := by
          intro t ht
          have ht_L : t ∈ Set.Icc 0 L := ⟨ht.1, ht.2.trans hx.2⟩
          have ht_u : t ∈ [[(0 : ℝ), L]] := Set.uIcc_of_le hL.le ▸ ht_L
          have hW₂_sub : IntervalIntegrable W₂ volume 0 t :=
            hW₂_int.mono_set (Set.uIcc_subset_uIcc_left ht_u)
          have hcomm :=
            (starL ℝ).toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume) hW₂_sub
          simp only [ContinuousLinearEquiv.coe_coe, starL_apply] at hcomm
          rw [hcomm, ← star_sub, hW₁_prim t ht_L]
        have hW₂_x : IntervalIntegrable W₂ volume 0 x :=
          hW₂_int.mono_set (Set.uIcc_subset_uIcc_left hx_u)
        have hstarW₂_int : IntervalIntegrable (fun t : ℝ ↦ star (W₂ t)) volume 0 x :=
          ⟨(starL ℝ).toContinuousLinearMap.integrable_comp hW₂_x.1,
            (starL ℝ).toContinuousLinearMap.integrable_comp hW₂_x.2⟩
        have h1 := congrArg Complex.re (integral_mul_deriv_add_deriv_mul_of_integral hx.1
          hstarW₂_int hW₂_x
          hstarW₁_prim (fun t ht ↦ hW₁_prim t ⟨ht.1, ht.2.trans hx.2⟩))
        have hre_ns : ∀ z : ℂ, (star z * z).re = Complex.normSq z := by
          intro z
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        have hre_pair : ∀ a b : ℂ, (star a * b + star b * a).re = 2 * (b * star a).re := by
          intro a b
          simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
            Complex.conj_im]
          ring
        simp only [Complex.sub_re] at h0 h1
        rw [hre_ns, hre_ns] at h0
        rw [hre_ns, hre_ns] at h1
        have hint0 : IntervalIntegrable
            (fun t : ℝ ↦ star (W₀ t) * W₁ t + star (W₁ t) * W₀ t) volume 0 x := by
          have ha : IntervalIntegrable (fun t : ℝ ↦ W₀ t * star (W₁ t)) volume 0 x :=
            (hstarW₁_int.mono_set (Set.uIcc_subset_uIcc_left hx_u)).continuousOn_mul
              (Set.uIcc_of_le hx.1 ▸ hW₀_cont.mono (Set.Icc_subset_Icc_right hx.2))
          have hb : IntervalIntegrable (fun t : ℝ ↦ star (W₀ t) * W₁ t) volume 0 x :=
            (hW₁_int.mono_set (Set.uIcc_subset_uIcc_left hx_u)).continuousOn_mul
              (Set.uIcc_of_le hx.1 ▸ ((starL ℝ).continuous.comp_continuousOn hW₀_cont).mono
                (Set.Icc_subset_Icc_right hx.2))
          exact hb.add (ha.congr fun _ _ ↦ mul_comm _ _)
        have hint1 : IntervalIntegrable
            (fun t : ℝ ↦ star (W₁ t) * W₂ t + star (W₂ t) * W₁ t) volume 0 x := by
          have ha : IntervalIntegrable (fun t : ℝ ↦ W₁ t * star (W₂ t)) volume 0 x :=
            hstarW₂_int.continuousOn_mul
              (Set.uIcc_of_le hx.1 ▸ hW₁_cont.mono (Set.Icc_subset_Icc_right hx.2))
          have hb : IntervalIntegrable (fun t : ℝ ↦ star (W₁ t) * W₂ t) volume 0 x :=
            hW₂_x.continuousOn_mul
              (Set.uIcc_of_le hx.1 ▸ ((starL ℝ).continuous.comp_continuousOn hW₁_cont).mono
                (Set.Icc_subset_Icc_right hx.2))
          exact hb.add (ha.congr fun _ _ ↦ mul_comm _ _)
        have hcomm_sum := Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (hint0.add hint1)
        simp only [Complex.reCLM_apply] at hcomm_sum
        dsimp only [S, S']
        rw [show Complex.normSq (W₀ x) + Complex.normSq (W₁ x) -
            (Complex.normSq (W₀ 0) + Complex.normSq (W₁ 0)) =
            (Complex.normSq (W₀ x) - Complex.normSq (W₀ 0)) +
              (Complex.normSq (W₁ x) - Complex.normSq (W₁ 0)) by ring, ← h0, ← h1,
          ← Complex.add_re, ← intervalIntegral.integral_add hint0 hint1, ← hcomm_sum]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [Complex.add_re, hre_pair, hre_pair]
      have hW₀_all_zero : ∀ x ∈ Set.Icc 0 L, W₀ x = 0 := by
        intro x hx
        have hx_u : x ∈ [[(0 : ℝ), L]] := Set.uIcc_of_le hL.le ▸ hx
        let a : ℝ := -(1 + M)
        let expF : ℝ → ℂ := fun t ↦ (Real.exp (a * t) : ℂ)
        let expF' : ℝ → ℂ := fun t ↦ ((a * Real.exp (a * t) : ℝ) : ℂ)
        have hexp_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (a * s))
            (a * Real.exp (a * t)) t := by
          intro t
          have hd : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
            simpa [mul_one] using (hasDerivAt_id t).const_mul a
          simpa [mul_comm] using hd.exp
        have hexpF'_int : IntervalIntegrable expF' volume 0 x :=
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))))).intervalIntegrable 0 x
        have hexpF_prim : ∀ t ∈ Set.Icc 0 x, expF t - expF 0 = ∫ s in (0 : ℝ)..t, expF' s := by
          intro t _
          have hint_real : IntervalIntegrable (fun s : ℝ ↦ a * Real.exp (a * s)) volume 0 t :=
            (continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).intervalIntegrable 0 t
          have hr := (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ hexp_deriv s) hint_real).symm
          have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm (μ := volume) hint_real
          simp only [Complex.ofRealCLM_apply] at hcomm
          dsimp only [expF, expF']
          rw [hcomm, ← Complex.ofReal_sub, hr]
        have hS'_x : IntervalIntegrable S' volume 0 x :=
          hS'_int.mono_set (Set.uIcc_subset_uIcc_left hx_u)
        have hSC_int : IntervalIntegrable (fun t : ℝ ↦ (S' t : ℂ)) volume 0 x :=
          ⟨Complex.ofRealCLM.integrable_comp hS'_x.1, Complex.ofRealCLM.integrable_comp hS'_x.2⟩
        have hSC_prim : ∀ t ∈ Set.Icc 0 x,
            (S t : ℂ) - (S 0 : ℂ) = ∫ s in (0 : ℝ)..t, (S' s : ℂ) := by
          intro t ht
          have ht_L : t ∈ Set.Icc 0 L := ⟨ht.1, ht.2.trans hx.2⟩
          have ht_u : t ∈ [[(0 : ℝ), L]] := Set.uIcc_of_le hL.le ▸ ht_L
          have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm (μ := volume)
            (hS'_int.mono_set (Set.uIcc_subset_uIcc_left ht_u))
          simp only [Complex.ofRealCLM_apply] at hcomm
          rw [hcomm, ← Complex.ofReal_sub, hS_prim t ht_L]
        have hgron := congrArg Complex.re
          (integral_mul_deriv_add_deriv_mul_of_integral hx.1 hexpF'_int hSC_int hexpF_prim hSC_prim)
        have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (a * s)) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_id)
        have hcomm_re := Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
          ((hSC_int.continuousOn_mul (Complex.continuous_ofReal.comp hexp_cont).continuousOn).add
            (hexpF'_int.continuousOn_mul (Complex.continuous_ofReal.comp_continuousOn
              (hS_cont.mono (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)))))
        simp only [Function.comp_apply, Complex.reCLM_apply] at hcomm_re
        dsimp only [expF] at hgron
        simp_rw [mul_comm (expF' _) ((S _ : ℝ) : ℂ)] at hgron
        rw [← hcomm_re] at hgron
        have hae_nonpos : ∀ᵐ t ∂volume, t ∈ Set.Ioc 0 x →
            Complex.reCLM (expF t * (S' t : ℂ) + expF' t * (S t : ℂ)) ≤ 0 := by
          have hae_q : ∀ᵐ t ∂volume, t ∈ Set.Ioo 0 L → ‖q t‖ ≤ Mq := by
            rw [measure1D_def, domain1D_def, ae_restrict_iff' measurableSet_Ioo] at hq_ae_le
            exact hq_ae_le
          have hx_ne : ∀ᵐ t ∂volume, t ≠ x := compl_mem_ae_iff.mpr (measure_singleton x)
          filter_upwards [hae_q, hx_ne] with t hqt htx ht_ioc
          have ht_ioo : t ∈ Set.Ioo 0 L := ⟨ht_ioc.1, (lt_of_le_of_ne ht_ioc.2 htx).trans_le hx.2⟩
          have ht_icc : t ∈ Set.Icc 0 L := Set.Ioo_subset_Icc_self ht_ioo
          have hqt_le : ‖q t‖ ≤ Mq := hqt ht_ioo
          have hW₂_bound : ‖W₂ t‖ ≤ M * ‖W₀ t‖ := by
            have hW₂t :
                W₂ t = -((k : ℂ) ^ 2) * W₀ t - ((k : ℂ) ^ 2 * ((q t : ℂ) / lam)) * W₀ t := by
              dsimp only [W₂, g₀, c]
              rw [← hW₀_eq_w₀ ht_icc]
            rw [hW₂t]
            calc ‖-((k : ℂ) ^ 2) * W₀ t - ((k : ℂ) ^ 2 * ((q t : ℂ) / lam)) * W₀ t‖
                ≤ ‖-((k : ℂ) ^ 2) * W₀ t‖ + ‖((k : ℂ) ^ 2 * ((q t : ℂ) / lam)) * W₀ t‖ :=
                  norm_sub_le _ _
              _ = ‖(k : ℂ) ^ 2‖ * ‖W₀ t‖ +
                    ‖(k : ℂ) ^ 2‖ * (‖q t‖ / ‖lam‖) * ‖W₀ t‖ := by
                  rw [norm_mul _ (W₀ t), norm_neg, norm_mul _ (W₀ t),
                    norm_mul ((k : ℂ) ^ 2), norm_div, Complex.norm_real]
              _ ≤ ‖(k : ℂ) ^ 2‖ * ‖W₀ t‖ +
                    ‖(k : ℂ) ^ 2‖ * (Mq / ‖lam‖) * ‖W₀ t‖ := by gcongr
              _ = M * ‖W₀ t‖ := by dsimp only [M]; ring
          have hre1 : (W₁ t * star (W₀ t)).re ≤ ‖W₁ t‖ * ‖W₀ t‖ := by
            calc (W₁ t * star (W₀ t)).re ≤ ‖W₁ t * star (W₀ t)‖ := Complex.re_le_norm _
              _ = ‖W₁ t‖ * ‖W₀ t‖ := by rw [norm_mul, norm_star]
          have hre2 : (W₂ t * star (W₁ t)).re ≤ M * (‖W₀ t‖ * ‖W₁ t‖) := by
            calc (W₂ t * star (W₁ t)).re ≤ ‖W₂ t * star (W₁ t)‖ := Complex.re_le_norm _
              _ = ‖W₂ t‖ * ‖W₁ t‖ := by rw [norm_mul, norm_star]
              _ ≤ M * ‖W₀ t‖ * ‖W₁ t‖ := by gcongr
              _ = M * (‖W₀ t‖ * ‖W₁ t‖) := by ring
          have hsq0 : ‖W₀ t‖ ^ 2 = Complex.normSq (W₀ t) := (Complex.normSq_eq_norm_sq _).symm
          have hsq1 : ‖W₁ t‖ ^ 2 = Complex.normSq (W₁ t) := (Complex.normSq_eq_norm_sq _).symm
          have hamgm : 2 * (‖W₀ t‖ * ‖W₁ t‖) ≤ S t := by
            dsimp only [S]
            rw [← hsq0, ← hsq1]
            nlinarith [sq_nonneg (‖W₀ t‖ - ‖W₁ t‖)]
          have hcomb : Complex.reCLM (expF t * (S' t : ℂ) + expF' t * (S t : ℂ)) =
              Real.exp (a * t) * (S' t + a * S t) := by
            dsimp only [expF, expF']
            simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, mul_zero, sub_zero]
            ring
          rw [hcomb]
          refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
          dsimp only [S', a] at hamgm ⊢
          nlinarith
        have hint_le : (∫ t in (0 : ℝ)..x,
            Complex.reCLM (expF t * (S' t : ℂ) + expF' t * (S t : ℂ))) ≤ 0 := by
          rw [intervalIntegral.integral_of_le hx.1]
          refine MeasureTheory.integral_nonpos_of_ae ?_
          change ∀ᵐ t ∂volume.restrict (Set.Ioc 0 x),
            Complex.reCLM (expF t * (S' t : ℂ) + expF' t * (S t : ℂ)) ≤ 0
          rw [ae_restrict_iff' measurableSet_Ioc]
          exact hae_nonpos
        simp only [Complex.reCLM_apply] at hint_le
        dsimp only [expF] at hint_le
        simp_rw [mul_comm (expF' _) ((S _ : ℝ) : ℂ)] at hint_le
        rw [hgron] at hint_le
        have hlhs_eq : (expF x * (S x : ℂ) - expF 0 * (S 0 : ℂ)).re = Real.exp (a * x) * S x := by
          dsimp only [expF]
          rw [hS0]
          simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero, mul_zero]
        rw [hlhs_eq] at hint_le
        have hS_nonneg : 0 ≤ S x := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
        have hS_zero : S x = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right hint_le (Real.exp_pos _)) hS_nonneg
        have hns0 : Complex.normSq (W₀ x) = 0 := by
          dsimp only [S] at hS_zero
          linarith [Complex.normSq_nonneg (W₀ x), Complex.normSq_nonneg (W₁ x)]
        exact Complex.normSq_eq_zero.mp hns0
      have hφ_zero : φ = 0 := by
        have hdom : ∀ᵐ x ∂measure1D L, x ∈ domain1D L := by
          rw [measure1D_def]; exact ae_restrict_mem (measurableSet_domain1D L)
        ext
        filter_upwards [hφ_ae_w₀, Lp.coeFn_zero ℂ 2 (measure1D L), hdom] with x hx h0 hxD
        have hx_icc : x ∈ Set.Icc 0 L := Set.Ioo_subset_Icc_self (mem_domain1D_iff.mp hxD)
        simp only [Pi.zero_apply] at h0
        rw [hx, ← hW₀_eq_w₀ hx_icc, hW₀_all_zero x hx_icc, h0]
      exact hφ_ne hφ_zero
    have hlhs_pos : 0 < k * (‖W₀ 0‖ ^ 2 + ‖W₀ L‖ ^ 2) := by
      have h0 : 0 < ‖W₀ 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hW₀0_ne)
      positivity
    have hint_nonneg : 0 ≤ ∫ x in (0 : ℝ)..L, q x * ‖W₀ x‖ ^ 2 :=
      intervalIntegral.integral_nonneg hL.le fun x _ ↦ mul_nonneg (hq_nonneg x) (sq_nonneg _)
    by_contra hle
    push Not at hle
    have hfac_nonpos : k ^ 2 * lam.im / Complex.normSq lam ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) hle)
        (Complex.normSq_nonneg lam)
    have hrhs_nonpos :
        (k ^ 2 * lam.im / Complex.normSq lam) * ∫ x in (0 : ℝ)..L, q x * ‖W₀ x‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hfac_nonpos hint_nonneg
    linarith

/-- Unconditional 1D convergence of the modified Born series: for every wavenumber `k > 0`,
admissible medium `q` (`IsAdmissibleMedium1D L q`), and source `f ∈ L^2(0, L)`, the 1D
Lippmann--Schwinger equation has a unique solution `u ∈ L^2(0, L)`, and there exists a
first-quadrant over-relaxation parameter `γ` (`0 < γ.re ∧ 0 < γ.im`) such that
`spectralRadius ℂ (mbsOperator γ T) < 1` and the modified Born series `mbsSeries γ T ψ` converges
in `L^2(0, L)` to `u`. -/
theorem exists_mbs_convergence_1D {k L : ℝ} (hk : 0 < k) (hL : 0 < L)
    {q : ℝ → ℝ} (hq_adm : IsAdmissibleMedium1D L q) (hq : MemLp q ⊤ (measure1D L))
    {f : ℝ → ℂ} (hf : MemLp f 2 (measure1D L)) :
    (∃! u : Lp ℂ 2 (measure1D L), LippmannSchwinger1D k L hk hL q hq f hf u) ∧
      ∃ γ : ℂ, 0 < γ.re ∧ 0 < γ.im ∧
        spectralRadius ℂ (mbsOperator γ
          ((k : ℂ) ^ 2 • volumePotential1D k L hk hL (fun x ↦ (q x : ℂ)) hq.ofReal)) < 1 ∧
        ∀ u : Lp ℂ 2 (measure1D L), LippmannSchwinger1D k L hk hL q hq f hf u →
          mbsSeries γ
            ((k : ℂ) ^ 2 • volumePotential1D k L hk hL (fun x ↦ (q x : ℂ)) hq.ofReal)
            (volumePotential1D k L hk hL (fun _ ↦ 1) (memLp_top_const 1) (hf.toLp f)) = u := by
  let T := (k : ℂ) ^ 2 • volumePotential1D k L hk hL (fun x ↦ (q x : ℂ)) hq.ofReal
  let ψ := volumePotential1D k L hk hL (fun _ ↦ 1) (memLp_top_const 1) (hf.toLp f)
  have hspec := spectrum_volumePotential1D_im_pos hk hL hq_adm hq
  obtain ⟨γ, hγ_re, hγ_im, hρ⟩ := exists_overrelaxation_of_spectrum_im_pos hspec
  have hγ_ne : γ ≠ 0 := fun h0 ↦ by simp [h0] at hγ_re
  obtain ⟨_, _, _, hUniqM⟩ := born_series_convergence hρ (γ • ψ)
  have hUniq : ∀ u : Lp ℂ 2 (measure1D L),
      (ContinuousLinearMap.id ℂ (Lp ℂ 2 (measure1D L)) - T) u = ψ ↔ u = mbsSeries γ T ψ := by
    intro u
    rw [sub_eq_iff_sub_mbsOperator_eq hγ_ne, hUniqM u, mbsSeries_def]
  refine ⟨⟨mbsSeries γ T ψ, ?_, fun u hu ↦ ?_⟩,
    γ, hγ_re, hγ_im, hρ, fun u hu ↦ ?_⟩
  · dsimp only
    rw [lippmannSchwinger1D_def]
    exact (hUniq (mbsSeries γ T ψ)).mpr rfl
  · dsimp only at hu
    rw [lippmannSchwinger1D_def] at hu
    exact (hUniq u).mp hu
  · rw [lippmannSchwinger1D_def] at hu
    exact ((hUniq u).mp hu).symm

end Papers.arxiv_2610_23428

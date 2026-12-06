module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar E. Ortiz, Javier Peraza, "Periodic
   Analogs of Multiple Black Holes Solutions", arXiv:2602.22501 (v1),
   https://arxiv.org/abs/2602.22501v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22501.PeriodicRodBoundary
public import Papers.arxiv_2602_22501.StationaryData

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Multi-Horizon BCs, Seeds, Parabolic Flow, and Spectral Grid

Formalizes the boundary conditions, initial seed constructions, parabolic flow decomposition, and
spectral/collocation grid in Sections 3–4 (`double_periodic_Kerr.tex:405-445, 476-516, 529-639`)
of Ortiz and Peraza (`arXiv:2602.22501v1`):

* Multi-horizon Dirichlet/Neumann axis constants and outer twist boundary profile (`:406-445`).
* Double periodic Schwarzschild potential (`Eq. (38)`, `:503-516`), binary and
  multi-horizon Kerr initial seeds (`:476-491, 545-570`), parity/periodicity, and decay sign note.
* Parabolic flow equations (`Eqs. (41)–(42)`), decomposition (`Eqs. (44)–(45)`),
  and counterexample for the omitted square in `Eq. (44)`.
* Chebyshev-$\rho$ and uniform-$z$ spectral/collocation grid (`Eq. (46)`, `:615-639`).

## Main declarations

* `Papers.arxiv_2602_22501.zEven_axis_constants_eq`, `zOdd_axis_constants_eq`,
  `outerOmegaBC`, `outerOmegaBC_periodic`, `tendsto_horizon_mul_partialRho_sigma_add_two_log`.
* `Papers.arxiv_2602_22501.doublePSPotential`, `doublePSPotential_add_period`,
  `isAxisymmetricHarmonicOn_doublePSPotential`, `doublePSPotential_asymp_log`,
  `seedSigmaNd`, `seedOmegaNd`, `seedSigmaInf`, `seedOmegaInf`, `seedDecaySignNote`.
* `Papers.arxiv_2602_22501.pfRhsSigma`, `pfRhsOmega`, `barSigmaRhsRepaired`, `barOmegaRhs`,
  `pfRhsSigma_decomp`, `pfRhsOmega_decomp`, `literal_bar_sigma_eq_missing_square`.
* `Papers.arxiv_2602_22501.chebRho`, `unifZ`, `chebRho_zero`, `chebRho_last`,
  `chebRho_mem_Icc`, `chebRho_strictMono`, `unifZ_ne_zero_of_even`, `horizon_length_grid_eq`,
  `poles_midpoint_of_grid`.

## Source correspondence

* `double_periodic_Kerr.tex:405-445`: multi-horizon boundary conditions and outer `ω` condition.
* `double_periodic_Kerr.tex:476-491`, `:503-516`, `:545-570`: seeds and double PS potential.
* `double_periodic_Kerr.tex:529-603`: parabolic flow equations and decomposition.
* `double_periodic_Kerr.tex:615-639`: Chebyshev-$\rho$ and uniform-$z$ collocation grids.

## Formalization Notes

* Line `:570`: image regularization `-(4M/(nL))` cancels `+2M/r` rather than literal `-2M/r`
  (`seedDecaySignNote`).
* Lines `:577-578` (`Eq. (44)`): literal `|\partial \omega_\pm|` omits the square
  required in `|\partial \omega_\pm|^2` (`literal_bar_sigma_eq_missing_square`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_22501

open Filter MeasureTheory Set TauCeti.PDE
open scoped Interval Topology

/-! ### 1. Multi-Horizon Boundary Conditions and Outer Twist Potential -/

section MultiHorizonBC

private lemma axis_constant_eq_add_partial {N : ℕ} {J : Fin N → ℝ} {c : ℤ → ℝ}
    (hJ : ∀ i : Fin N, J i = (c (i : ℤ) - c ((i : ℤ) - 1)) / 8) (i : Fin N) :
    c (i : ℤ) = c (-1) + 8 * partialAngularMomentum J i := by
  have hstep : ∀ k : ℕ, k < N →
      c (k : ℤ) = c (-1) + 8 * ∑ m ∈ Finset.range (k + 1),
        if hm : m < N then J ⟨m, hm⟩ else 0 := by
    intro k
    induction k with
    | zero =>
      intro hk0
      have hi0 := hJ ⟨0, hk0⟩
      change J ⟨0, hk0⟩ = (c 0 - c (-1)) / 8 at hi0
      simp [hk0]; linarith
    | succ k ih =>
      intro hk1
      have hik := ih (Nat.lt_of_succ_lt hk1)
      have hJk := hJ ⟨k + 1, hk1⟩
      change J ⟨k + 1, hk1⟩ = (c ((k + 1 : ℕ) : ℤ) - c (((k + 1 : ℕ) : ℤ) - 1)) / 8 at hJk
      rw [show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by push_cast; ring] at hJk
      rw [Finset.sum_range_succ, dite_eq_left_of_eq_true (eq_true hk1)]
      linarith
  have hsum : (∑ m ∈ Finset.range (i.1 + 1), if hm : m < N then J ⟨m, hm⟩ else 0) =
      partialAngularMomentum J i := by
    let g : ℕ → ℝ := fun m ↦ if hm : m < N then (if m ≤ i.1 then J ⟨m, hm⟩ else 0) else 0
    have hg1 : partialAngularMomentum J i = ∑ k : Fin N, g k.1 := by
      rw [partialAngularMomentum_def]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [g, k.isLt]
    have hg2 : ∑ k : Fin N, g k.1 = ∑ m ∈ Finset.range N, g m := Fin.sum_univ_eq_sum_range g N
    rw [hg1, hg2, ← Finset.sum_range_add_sum_Ico g i.isLt]
    have htail : ∑ m ∈ Finset.Ico (i.1 + 1) N, g m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      simp [g, hm.2, show ¬ m ≤ i.1 by omega]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hmN : m < N := Nat.lt_of_lt_of_le hm i.isLt
    simp [g, hmN, show m ≤ i.1 by omega]
  rw [← hsum]
  exact hstep i.1 i.isLt

/-- Multi-horizon axis twist constants in the $z$-even case (`:423`): starting from
`c (-1) = -4 J_T`, each axis component $\mathcal{A}_i$ has `c i = -4 J_T + 8 J_{↑i}` and the
final period-edge axis value is `c (N - 1) = 4 J_T`. -/
theorem zEven_axis_constants_eq {N : ℕ} (ph : PeriodicHorizons N) {A J : Fin N → ℝ}
    {c : ℤ → ℝ} {γH : Fin N → ℝ → ℝ} {σ ω q : ℝ × ℝ → ℝ}
    (hstat : IsPeriodicStationaryAxisymmetric ph A J c γH σ ω q)
    (hc_neg1 : c (-1) = -4 * totalAngularMomentum J) :
    (∀ i : Fin N, c (i : ℤ) = -4 * totalAngularMomentum J + 8 * partialAngularMomentum J i) ∧
      c ((N : ℤ) - 1) = 4 * totalAngularMomentum J := by
  rw [isPeriodicStationaryAxisymmetric_def] at hstat
  have hJ := hstat.2.2.2.2.2.2.1
  have hci : ∀ i : Fin N,
      c (i : ℤ) = -4 * totalAngularMomentum J + 8 * partialAngularMomentum J i := fun i ↦ by
    rw [axis_constant_eq_add_partial hJ i, hc_neg1]
  refine ⟨hci, ?_⟩
  let ilast : Fin N := ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩
  have hlast := hci ilast
  have hcast : (ilast : ℤ) = (N : ℤ) - 1 := by
    change ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1
    rw [Nat.cast_sub ph.hn, Nat.cast_one]
  rw [hcast, partialAngularMomentum_last ph.hn J] at hlast
  linarith

/-- Multi-horizon axis twist constants in the $z$-odd ($J_T = 0$) case (`:436`): starting from
`c (-1) = 0`, each axis component $\mathcal{A}_i$ has `c i = 8 J_{↑i}` and `c (N - 1) = 0`. -/
theorem zOdd_axis_constants_eq {N : ℕ} (ph : PeriodicHorizons N) {A J : Fin N → ℝ}
    {c : ℤ → ℝ} {γH : Fin N → ℝ → ℝ} {σ ω q : ℝ × ℝ → ℝ}
    (hstat : IsPeriodicStationaryAxisymmetric ph A J c γH σ ω q)
    (hJT : totalAngularMomentum J = 0) (hc_neg1 : c (-1) = 0) :
    (∀ i : Fin N, c (i : ℤ) = 8 * partialAngularMomentum J i) ∧
      c ((N : ℤ) - 1) = 0 := by
  rw [isPeriodicStationaryAxisymmetric_def] at hstat
  have hJ := hstat.2.2.2.2.2.2.1
  have hci : ∀ i : Fin N, c (i : ℤ) = 8 * partialAngularMomentum J i := fun i ↦ by
    rw [axis_constant_eq_add_partial hJ i, hc_neg1, zero_add]
  refine ⟨hci, ?_⟩
  let ilast : Fin N := ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩
  have hlast := hci ilast
  have hcast : (ilast : ℤ) = (N : ℤ) - 1 := by
    change ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1
    rw [Nat.cast_sub ph.hn, Nat.cast_one]
  rw [hcast, partialAngularMomentum_last ph.hn J, hJT, mul_zero] at hlast
  exact hlast

/-- Horizon boundary condition
`\partial_\rho(\sigma + 2\ln\rho)|_{\mathcal{H}\setminus\partial\mathcal{H}} = 0` (`:427`)
derived from `IsPeriodicStationaryAxisymmetric` in weighted radial form. -/
theorem tendsto_horizon_mul_partialRho_sigma_add_two_log {N : ℕ} (ph : PeriodicHorizons N)
    {A J : Fin N → ℝ} {c : ℤ → ℝ} {γH : Fin N → ℝ → ℝ} {σ ω q : ℝ × ℝ → ℝ}
    (hstat : IsPeriodicStationaryAxisymmetric ph A J c γH σ ω q)
    (i : Fin N) {z : ℝ} (hz : z ∈ Ioo (southPole ph i) (northPole ph i)) :
    Tendsto (fun ρ ↦ ρ * partialRho (fun p ↦ σ p + 2 * Real.log p.1) (ρ, z))
      (𝓝[>] 0) (𝓝 0) := by
  rw [isPeriodicStationaryAxisymmetric_def] at hstat
  have hσ : ContDiffOn ℝ 2 σ meridionalHalfPlane := hstat.1
  have hlim := (hstat.2.2.2.2.2.2.2.1 i z hz).1
  have hev : (fun ρ ↦ ρ * partialRho (fun p ↦ σ p + 2 * Real.log p.1) (ρ, z)) =ᶠ[𝓝[>] 0]
      fun ρ ↦ ρ * partialRho σ (ρ, z) + 2 := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hρ0 : (0 : ℝ) < ρ := hρ
    have hd1 : HasDerivAt (fun r ↦ σ (r, z)) (partialRho σ (ρ, z)) ρ := by
      rw [partialRho_def]
      exact ((hσ.of_le (by norm_num)).differentiableAt_fst isOpen_meridionalHalfPlane
        le_rfl ((mem_meridionalHalfPlane_iff (ρ, z)).mpr hρ0)).hasDerivAt
    have hd2 : HasDerivAt (fun r ↦ 2 * Real.log r) (2 / ρ) ρ := by
      simpa [mul_comm, div_eq_mul_inv] using (Real.hasDerivAt_log hρ0.ne').const_mul 2
    have hder : partialRho (fun p ↦ σ p + 2 * Real.log p.1) (ρ, z) =
        partialRho σ (ρ, z) + 2 / ρ := by
      rw [partialRho_def]
      exact (hd1.fun_add hd2).deriv
    rw [hder]
    field_simp [hρ0.ne']
  have hlim2 : Tendsto (fun ρ ↦ ρ * partialRho σ (ρ, z) + 2) (𝓝[>] 0) (𝓝 (-2 + 2)) :=
    hlim.add tendsto_const_nhds
  rw [neg_add_cancel] at hlim2
  exact hlim2.congr' hev.symm

/-- Outer boundary condition for $\omega$ at $\rho = \rho_{\max}$ (`:443`):
$\omega(\rho_{\max}, z) = (8 J_T / L) z$. -/
def outerOmegaBC (J_T L z : ℝ) : ℝ :=
  (8 * J_T / L) * z

theorem outerOmegaBC_def (J_T L z : ℝ) :
    outerOmegaBC J_T L z = (8 * J_T / L) * z := by rfl

/-- The outer boundary profile `outerOmegaBC` shifts by `8 * J_T` per period `L` (`:443`). -/
theorem outerOmegaBC_periodic {J_T L : ℝ} (hL : L ≠ 0) (z : ℝ) :
    outerOmegaBC J_T L (z + L) = outerOmegaBC J_T L z + 8 * J_T := by
  rw [outerOmegaBC_def, outerOmegaBC_def]; field_simp [hL]

theorem outerOmegaBC_zero (L z : ℝ) :
    outerOmegaBC 0 L z = 0 := by
  simp [outerOmegaBC_def]

theorem outerOmegaBC_neg_half_period {J_T L : ℝ} (hL : L ≠ 0) :
    outerOmegaBC J_T L (-L / 2) = -4 * J_T := by
  rw [outerOmegaBC_def]; field_simp [hL]; ring

theorem outerOmegaBC_half_period {J_T L : ℝ} (hL : L ≠ 0) :
    outerOmegaBC J_T L (L / 2) = 4 * J_T := by
  rw [outerOmegaBC_def]; field_simp [hL]; ring

end MultiHorizonBC

/-! ### 2. Double Periodic Schwarzschild Potential and Kerr Initial Seeds -/

section SeedsAndDoublePS

/-- Double periodic Schwarzschild potential `u_PS = u_PS^- + u_PS^+` (`Eq. (38)`,
`:504-515`) built from two half-period-shifted periodic Weyl rods using
`u_0 = \ln V_0 = -\sigma_0 = -\mathrm{rodPot}\,m` and Schwarzschild rod half-length `m = M`:
`-(periodicRod L m (ρ, z + L / 4) + periodicRod L m (ρ, z - L / 4))`. -/
def doublePSPotential (L m : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(periodicRod L m (p.1, p.2 + L / 4) + periodicRod L m (p.1, p.2 - L / 4))

theorem doublePSPotential_def (L m : ℝ) (p : ℝ × ℝ) :
    doublePSPotential L m p =
      -(periodicRod L m (p.1, p.2 + L / 4) + periodicRod L m (p.1, p.2 - L / 4)) := by rfl

@[simp]
theorem doublePSPotential_apply (L m ρ z : ℝ) :
    doublePSPotential L m (ρ, z) =
      -(periodicRod L m (ρ, z + L / 4) + periodicRod L m (ρ, z - L / 4)) := by rfl

theorem doublePSPotential_add_period {L m ρ z : ℝ} (hL : 0 < L) (hm : 0 < m) (hρ : 0 < ρ) :
    doublePSPotential L m (ρ, z + L) = doublePSPotential L m (ρ, z) := by
  simp only [doublePSPotential_apply]
  rw [show z + L + L / 4 = (z + L / 4) + L by ring,
    show z + L - L / 4 = (z - L / 4) + L by ring,
    periodicRod_add_period hL hm hρ, periodicRod_add_period hL hm hρ]

theorem doublePSPotential_neg_z {L m ρ z : ℝ} (hρ : 0 < ρ) :
    doublePSPotential L m (ρ, -z) = doublePSPotential L m (ρ, z) := by
  simp only [doublePSPotential_apply]
  rw [show -z + L / 4 = -(z - L / 4) by ring, show -z - L / 4 = -(z + L / 4) by ring,
    periodicRod_neg_z hρ, periodicRod_neg_z hρ, add_comm]

theorem contDiffOn_doublePSPotential {L m : ℝ} (hL : 0 < L) (hm : 0 < m) :
    ContDiffOn ℝ 2 (doublePSPotential L m) meridionalHalfPlane := by
  have hrod := contDiffOn_periodicRod hL hm
  have h1 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ periodicRod L m (p.1, p.2 + L / 4))
      meridionalHalfPlane :=
    hrod.comp (contDiffOn_fst.prodMk (contDiffOn_snd.add contDiffOn_const)) fun _ hp ↦ hp
  have h2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ periodicRod L m (p.1, p.2 - L / 4))
      meridionalHalfPlane :=
    hrod.comp (contDiffOn_fst.prodMk (contDiffOn_snd.sub contDiffOn_const)) fun _ hp ↦ hp
  change ContDiffOn ℝ 2
    (fun p ↦ -(periodicRod L m (p.1, p.2 + L / 4) + periodicRod L m (p.1, p.2 - L / 4)))
    meridionalHalfPlane
  exact (h1.add h2).neg

theorem isAxisymmetricHarmonicOn_doublePSPotential {L m : ℝ} (hL : 0 < L) (hm : 0 < m) :
    IsAxisymmetricHarmonicOn (doublePSPotential L m) meridionalHalfPlane := by
  have hrod_harm := isAxisymmetricHarmonicOn_periodicRod hL hm
  have hrod_cd := contDiffOn_periodicRod hL hm
  have hshift : ∀ c : ℝ, ∀ p ∈ meridionalHalfPlane,
      axisymmetricLaplacian (fun q ↦ periodicRod L m (q.1, q.2 + c)) p = 0 := fun c p hp ↦ by
    have hρ1 : partialRho (fun q ↦ periodicRod L m (q.1, q.2 + c)) =
        fun q ↦ partialRho (periodicRod L m) (q.1, q.2 + c) := funext fun _ ↦ rfl
    have hρ2 : partialRho (partialRho (fun q ↦ periodicRod L m (q.1, q.2 + c))) p =
        partialRho (partialRho (periodicRod L m)) (p.1, p.2 + c) := by rw [hρ1]; rfl
    have hz1 : partialZ (fun q ↦ periodicRod L m (q.1, q.2 + c)) =
        fun q ↦ partialZ (periodicRod L m) (q.1, q.2 + c) := funext fun q ↦ by
      rw [partialZ_def, partialZ_def]
      exact deriv_comp_add_const (fun z ↦ periodicRod L m (q.1, z)) c q.2
    have hz2 : partialZ (partialZ (fun q ↦ periodicRod L m (q.1, q.2 + c))) p =
        partialZ (partialZ (periodicRod L m)) (p.1, p.2 + c) := by
      rw [hz1, partialZ_def, partialZ_def]
      exact deriv_comp_add_const (fun z ↦ partialZ (periodicRod L m) (p.1, z)) c p.2
    rw [axisymmetricLaplacian_def, hρ2, hρ1, hz2]
    exact hrod_harm (p.1, p.2 + c) hp
  intro p hp
  have hp_mem : (p.1, p.2 + L / 4) ∈ meridionalHalfPlane := hp
  have hm_mem : (p.1, p.2 - L / 4) ∈ meridionalHalfPlane := hp
  have hcd1 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ periodicRod L m (q.1, q.2 + L / 4)) p :=
    (hrod_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp_mem)).comp p
      (contDiffAt_fst.prodMk (contDiffAt_snd.add contDiffAt_const))
  have hcd2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ periodicRod L m (q.1, q.2 - L / 4)) p :=
    (hrod_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hm_mem)).comp p
      (contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const))
  change axisymmetricLaplacian
    (-((fun q ↦ periodicRod L m (q.1, q.2 + L / 4)) +
      (fun q ↦ periodicRod L m (q.1, q.2 - L / 4)))) p = 0
  have hsub : (fun q : ℝ × ℝ ↦ periodicRod L m (q.1, q.2 - L / 4)) =
      fun q ↦ periodicRod L m (q.1, q.2 + (-L / 4)) := funext fun q ↦ by congr 2; ring
  rw [axisymmetricLaplacian_neg, axisymmetricLaplacian_add hcd1 hcd2,
    hshift (L / 4) p hp, hsub, hshift (-L / 4) p hp]
  ring

/-- Uniform large-$\rho$ logarithmic asymptotic for `doublePSPotential` (`Eq. (38)`,
`:515`, with Schwarzschild rod half-length `m = M`):
`|doublePSPotential L m (ρ, z) - (8 * m / L) * log ρ| ≤ C`. -/
theorem doublePSPotential_asymp_log {L m : ℝ} (hL : 0 < L) (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ ≥ (1 : ℝ), ∀ z : ℝ,
      |doublePSPotential L m (ρ, z) - (8 * m / L) * Real.log ρ| ≤ C := by
  obtain ⟨C, hC0, hbd⟩ := periodicRod_asymp_log hL hm
  refine ⟨C + C, by positivity, fun ρ hρ z ↦ ?_⟩
  have h1 := hbd ρ hρ (z + L / 4)
  have h2 := hbd ρ hρ (z - L / 4)
  have heq : doublePSPotential L m (ρ, z) - (8 * m / L) * Real.log ρ =
      -((periodicRod L m (ρ, z + L / 4) - (-(4 * m / L) * Real.log ρ)) +
        (periodicRod L m (ρ, z - L / 4) - (-(4 * m / L) * Real.log ρ))) := by
    rw [doublePSPotential_apply]; ring
  rw [heq, abs_neg]
  calc |(periodicRod L m (ρ, z + L / 4) - (-(4 * m / L) * Real.log ρ)) +
          (periodicRod L m (ρ, z - L / 4) - (-(4 * m / L) * Real.log ρ))|
      ≤ |periodicRod L m (ρ, z + L / 4) - (-(4 * m / L) * Real.log ρ)| +
          |periodicRod L m (ρ, z - L / 4) - (-(4 * m / L) * Real.log ρ)| := abs_add_le _ _
    _ ≤ C + C := add_le_add h1 h2

/-- Shifted Kerr component centered at `z = D / 2` with spin `-J` (`:553, 555`). -/
def kerrMinus (f₀ : ℝ × ℝ → ℝ → ℝ) (D J : ℝ) (p : ℝ × ℝ) : ℝ :=
  f₀ (p.1, p.2 - D / 2) (-J)

theorem kerrMinus_def (f₀ : ℝ × ℝ → ℝ → ℝ) (D J : ℝ) (p : ℝ × ℝ) :
    kerrMinus f₀ D J p = f₀ (p.1, p.2 - D / 2) (-J) := by rfl

/-- Shifted Kerr component centered at `z = -D / 2` with spin `J` (`:554, 556`). -/
def kerrPlus (f₀ : ℝ × ℝ → ℝ → ℝ) (D J : ℝ) (p : ℝ × ℝ) : ℝ :=
  f₀ (p.1, p.2 + D / 2) J

theorem kerrPlus_def (f₀ : ℝ × ℝ → ℝ → ℝ) (D J : ℝ) (p : ℝ × ℝ) :
    kerrPlus f₀ D J p = f₀ (p.1, p.2 + D / 2) J := by rfl

/-- `n`-th image-pair summand for the regularized binary Kerr `σ_r` series (`:560-563`,
indexed by `n : ℕ` corresponding to shift `(n + 1) * L`). -/
def seedSigmaTerm (σ₀ : ℝ × ℝ → ℝ → ℝ) (D M L J : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  (σ₀ (p.1, p.2 - (n + 1 : ℝ) * L - D / 2) (-J) +
    σ₀ (p.1, p.2 + (n + 1 : ℝ) * L - D / 2) (-J) - 4 * M / ((n + 1 : ℝ) * L)) +
  (σ₀ (p.1, p.2 - (n + 1 : ℝ) * L + D / 2) J +
    σ₀ (p.1, p.2 + (n + 1 : ℝ) * L + D / 2) J - 4 * M / ((n + 1 : ℝ) * L))

theorem seedSigmaTerm_def (σ₀ : ℝ × ℝ → ℝ → ℝ) (D M L J : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    seedSigmaTerm σ₀ D M L J n p =
      (σ₀ (p.1, p.2 - (n + 1 : ℝ) * L - D / 2) (-J) +
        σ₀ (p.1, p.2 + (n + 1 : ℝ) * L - D / 2) (-J) - 4 * M / ((n + 1 : ℝ) * L)) +
      (σ₀ (p.1, p.2 - (n + 1 : ℝ) * L + D / 2) J +
        σ₀ (p.1, p.2 + (n + 1 : ℝ) * L + D / 2) J - 4 * M / ((n + 1 : ℝ) * L)) := by rfl

/-- `n`-th image-pair summand for the binary Kerr `ω_r` series (`:564-567`). -/
def seedOmegaTerm (ω₀ : ℝ × ℝ → ℝ → ℝ) (D L J : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  (ω₀ (p.1, p.2 - (n + 1 : ℝ) * L - D / 2) (-J) +
    ω₀ (p.1, p.2 + (n + 1 : ℝ) * L - D / 2) (-J)) +
  (ω₀ (p.1, p.2 - (n + 1 : ℝ) * L + D / 2) J +
    ω₀ (p.1, p.2 + (n + 1 : ℝ) * L + D / 2) J)

theorem seedOmegaTerm_def (ω₀ : ℝ × ℝ → ℝ → ℝ) (D L J : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    seedOmegaTerm ω₀ D L J n p =
      (ω₀ (p.1, p.2 - (n + 1 : ℝ) * L - D / 2) (-J) +
        ω₀ (p.1, p.2 + (n + 1 : ℝ) * L - D / 2) (-J)) +
      (ω₀ (p.1, p.2 - (n + 1 : ℝ) * L + D / 2) J +
        ω₀ (p.1, p.2 + (n + 1 : ℝ) * L + D / 2) J) := by rfl

/-- Truncated `N_d`-domain regularization `σ_r` for the binary Kerr seed (`:560-563`). -/
def seedSigmaRegNd (σ₀ : ℝ × ℝ → ℝ → ℝ) (D M L J : ℝ) (N_d : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ n ∈ Finset.range N_d, seedSigmaTerm σ₀ D M L J n p

theorem seedSigmaRegNd_def (σ₀ : ℝ × ℝ → ℝ → ℝ) (D M L J : ℝ) (N_d : ℕ) (p : ℝ × ℝ) :
    seedSigmaRegNd σ₀ D M L J N_d p =
      ∑ n ∈ Finset.range N_d, seedSigmaTerm σ₀ D M L J n p := by rfl

/-- Truncated `N_d`-domain regularization `ω_r` for the binary Kerr seed (`:564-567`). -/
def seedOmegaRegNd (ω₀ : ℝ × ℝ → ℝ → ℝ) (D L J : ℝ) (N_d : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ n ∈ Finset.range N_d, seedOmegaTerm ω₀ D L J n p

theorem seedOmegaRegNd_def (ω₀ : ℝ × ℝ → ℝ → ℝ) (D L J : ℝ) (N_d : ℕ) (p : ℝ × ℝ) :
    seedOmegaRegNd ω₀ D L J N_d p =
      ∑ n ∈ Finset.range N_d, seedOmegaTerm ω₀ D L J n p := by rfl

/-- Truncated binary Kerr initial seed `σ^{(0)} = σ_- + σ_+ + σ_r` (`:553-570`). -/
def seedSigmaNd (σ₀ : ℝ × ℝ → ℝ → ℝ) (D M L J : ℝ) (N_d : ℕ) (p : ℝ × ℝ) : ℝ :=
  kerrMinus σ₀ D J p + kerrPlus σ₀ D J p + seedSigmaRegNd σ₀ D M L J N_d p

theorem seedSigmaNd_def (σ₀ : ℝ × ℝ → ℝ → ℝ) (D M L J : ℝ) (N_d : ℕ) (p : ℝ × ℝ) :
    seedSigmaNd σ₀ D M L J N_d p =
      kerrMinus σ₀ D J p + kerrPlus σ₀ D J p + seedSigmaRegNd σ₀ D M L J N_d p := by rfl

/-- Truncated binary Kerr initial seed `ω^{(0)} = ω_- + ω_+ + ω_r` (`:555-570`). -/
def seedOmegaNd (ω₀ : ℝ × ℝ → ℝ → ℝ) (D L J : ℝ) (N_d : ℕ) (p : ℝ × ℝ) : ℝ :=
  kerrMinus ω₀ D J p + kerrPlus ω₀ D J p + seedOmegaRegNd ω₀ D L J N_d p

theorem seedOmegaNd_def (ω₀ : ℝ × ℝ → ℝ → ℝ) (D L J : ℝ) (N_d : ℕ) (p : ℝ × ℝ) :
    seedOmegaNd ω₀ D L J N_d p =
      kerrMinus ω₀ D J p + kerrPlus ω₀ D J p + seedOmegaRegNd ω₀ D L J N_d p := by rfl

/-- Full periodic (`N_d → ∞`) regularization `σ_r` (`:560-570`). -/
def seedSigmaRegInf (σ₀ : ℝ × ℝ → ℝ → ℝ) (D M L J : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑' n : ℕ, seedSigmaTerm σ₀ D M L J n p

theorem seedSigmaRegInf_def (σ₀ : ℝ × ℝ → ℝ → ℝ) (D M L J : ℝ) (p : ℝ × ℝ) :
    seedSigmaRegInf σ₀ D M L J p = ∑' n : ℕ, seedSigmaTerm σ₀ D M L J n p := by rfl

/-- Full periodic (`N_d → ∞`) regularization `ω_r` (`:564-570`). -/
def seedOmegaRegInf (ω₀ : ℝ × ℝ → ℝ → ℝ) (D L J : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑' n : ℕ, seedOmegaTerm ω₀ D L J n p

theorem seedOmegaRegInf_def (ω₀ : ℝ × ℝ → ℝ → ℝ) (D L J : ℝ) (p : ℝ × ℝ) :
    seedOmegaRegInf ω₀ D L J p = ∑' n : ℕ, seedOmegaTerm ω₀ D L J n p := by rfl

/-- Full periodic binary Kerr seed `σ^{(0)}` (`:570`). -/
def seedSigmaInf (σ₀ : ℝ × ℝ → ℝ → ℝ) (D M L J : ℝ) (p : ℝ × ℝ) : ℝ :=
  kerrMinus σ₀ D J p + kerrPlus σ₀ D J p + seedSigmaRegInf σ₀ D M L J p

theorem seedSigmaInf_def (σ₀ : ℝ × ℝ → ℝ → ℝ) (D M L J : ℝ) (p : ℝ × ℝ) :
    seedSigmaInf σ₀ D M L J p =
      kerrMinus σ₀ D J p + kerrPlus σ₀ D J p + seedSigmaRegInf σ₀ D M L J p := by rfl

/-- Full periodic binary Kerr seed `ω^{(0)}` (`:570`). -/
def seedOmegaInf (ω₀ : ℝ × ℝ → ℝ → ℝ) (D L J : ℝ) (p : ℝ × ℝ) : ℝ :=
  kerrMinus ω₀ D J p + kerrPlus ω₀ D J p + seedOmegaRegInf ω₀ D L J p

theorem seedOmegaInf_def (ω₀ : ℝ × ℝ → ℝ → ℝ) (D L J : ℝ) (p : ℝ × ℝ) :
    seedOmegaInf ω₀ D L J p =
      kerrMinus ω₀ D J p + kerrPlus ω₀ D J p + seedOmegaRegInf ω₀ D L J p := by rfl

/-- Multi-horizon seed sum `σ₀ = ∑_{i} σ_{0,i}` (`:478`). -/
def multiHorizonSeedSigma0 {N : ℕ} (σ₀ : Fin N → ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ i : Fin N, σ₀ i p

theorem multiHorizonSeedSigma0_def {N : ℕ} (σ₀ : Fin N → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    multiHorizonSeedSigma0 σ₀ p = ∑ i : Fin N, σ₀ i p := by rfl

/-- Multi-horizon seed sum `ω₀ = ∑_{i} ω_{0,i} + C₀` (`:478`). -/
def multiHorizonSeedOmega0 {N : ℕ} (ω₀ : Fin N → ℝ × ℝ → ℝ) (C₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (∑ i : Fin N, ω₀ i p) + C₀

theorem multiHorizonSeedOmega0_def {N : ℕ} (ω₀ : Fin N → ℝ × ℝ → ℝ) (C₀ : ℝ) (p : ℝ × ℝ) :
    multiHorizonSeedOmega0 ω₀ C₀ p = (∑ i : Fin N, ω₀ i p) + C₀ := by rfl

/-- Multi-horizon periodic image regularization `σ_r` (`:487-488`). -/
def multiHorizonSeedSigmaReg {N : ℕ} (σ₀ : Fin N → ℝ × ℝ → ℝ) (C M₀ L : ℝ) (p : ℝ × ℝ) : ℝ :=
  C + ∑' n : ℕ, (multiHorizonSeedSigma0 σ₀ (p.1, p.2 - (n + 1 : ℝ) * L) +
    multiHorizonSeedSigma0 σ₀ (p.1, p.2 + (n + 1 : ℝ) * L) -
    4 * (N : ℝ) * M₀ / ((n + 1 : ℝ) * L))

theorem multiHorizonSeedSigmaReg_def {N : ℕ} (σ₀ : Fin N → ℝ × ℝ → ℝ) (C M₀ L : ℝ)
    (p : ℝ × ℝ) :
    multiHorizonSeedSigmaReg σ₀ C M₀ L p =
      C + ∑' n : ℕ, (multiHorizonSeedSigma0 σ₀ (p.1, p.2 - (n + 1 : ℝ) * L) +
        multiHorizonSeedSigma0 σ₀ (p.1, p.2 + (n + 1 : ℝ) * L) -
        4 * (N : ℝ) * M₀ / ((n + 1 : ℝ) * L)) := by rfl

/-- Multi-horizon periodic image regularization `ω_r` (`:489`). -/
def multiHorizonSeedOmegaReg {N : ℕ} (ω₀ : Fin N → ℝ × ℝ → ℝ) (L : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑' n : ℕ, ((∑ i : Fin N, ω₀ i (p.1, p.2 - (n + 1 : ℝ) * L)) +
    ∑ i : Fin N, ω₀ i (p.1, p.2 + (n + 1 : ℝ) * L))

theorem multiHorizonSeedOmegaReg_def {N : ℕ} (ω₀ : Fin N → ℝ × ℝ → ℝ) (L : ℝ) (p : ℝ × ℝ) :
    multiHorizonSeedOmegaReg ω₀ L p =
      ∑' n : ℕ, ((∑ i : Fin N, ω₀ i (p.1, p.2 - (n + 1 : ℝ) * L)) +
        ∑ i : Fin N, ω₀ i (p.1, p.2 + (n + 1 : ℝ) * L)) := by rfl

theorem isZEvenAt_seedSigmaNd_zero {σ₀ : ℝ × ℝ → ℝ → ℝ} (D M L J : ℝ) (N_d : ℕ)
    (hσ_sym : ∀ ρ z J', σ₀ (ρ, -z) (-J') = σ₀ (ρ, z) J') :
    IsZEvenAt (seedSigmaNd σ₀ D M L J N_d) 0 := by
  rw [isZEvenAt_def]
  intro ρ δ
  rw [zero_add, zero_sub, seedSigmaNd_def, seedSigmaNd_def, kerrMinus_def, kerrMinus_def,
    kerrPlus_def, kerrPlus_def, seedSigmaRegNd_def, seedSigmaRegNd_def]
  have hk1 : σ₀ (ρ, -δ - D / 2) (-J) = σ₀ (ρ, δ + D / 2) J := by
    rw [show -δ - D / 2 = -(δ + D / 2) by ring, hσ_sym]
  have hk2 : σ₀ (ρ, -δ + D / 2) J = σ₀ (ρ, δ - D / 2) (-J) := by
    simpa [show -(δ - D / 2) = -δ + D / 2 by ring] using hσ_sym ρ (δ - D / 2) (-J)
  have hsum : ∀ n : ℕ, seedSigmaTerm σ₀ D M L J n (ρ, -δ) =
      seedSigmaTerm σ₀ D M L J n (ρ, δ) := fun n ↦ by
    rw [seedSigmaTerm_def, seedSigmaTerm_def]
    have ha : σ₀ (ρ, -δ - (n + 1 : ℝ) * L - D / 2) (-J) =
        σ₀ (ρ, δ + (n + 1 : ℝ) * L + D / 2) J := by
      rw [show -δ - (n + 1 : ℝ) * L - D / 2 = -(δ + (n + 1 : ℝ) * L + D / 2) by ring, hσ_sym]
    have hb : σ₀ (ρ, -δ + (n + 1 : ℝ) * L - D / 2) (-J) =
        σ₀ (ρ, δ - (n + 1 : ℝ) * L + D / 2) J := by
      rw [show -δ + (n + 1 : ℝ) * L - D / 2 = -(δ - (n + 1 : ℝ) * L + D / 2) by ring, hσ_sym]
    have hc : σ₀ (ρ, -δ - (n + 1 : ℝ) * L + D / 2) J =
        σ₀ (ρ, δ + (n + 1 : ℝ) * L - D / 2) (-J) := by
      simpa [show -(δ + (n + 1 : ℝ) * L - D / 2) = -δ - (n + 1 : ℝ) * L + D / 2 by ring] using
        hσ_sym ρ (δ + (n + 1 : ℝ) * L - D / 2) (-J)
    have hd : σ₀ (ρ, -δ + (n + 1 : ℝ) * L + D / 2) J =
        σ₀ (ρ, δ - (n + 1 : ℝ) * L - D / 2) (-J) := by
      simpa [show -(δ - (n + 1 : ℝ) * L - D / 2) = -δ + (n + 1 : ℝ) * L + D / 2 by ring] using
        hσ_sym ρ (δ - (n + 1 : ℝ) * L - D / 2) (-J)
    rw [ha, hb, hc, hd]; ring
  rw [hk1, hk2, Finset.sum_congr rfl fun n _ ↦ hsum n]; ring

theorem isZEvenAt_seedOmegaNd_zero {ω₀ : ℝ × ℝ → ℝ → ℝ} (D L J : ℝ) (N_d : ℕ)
    (hω_sym : ∀ ρ z J', ω₀ (ρ, -z) (-J') = ω₀ (ρ, z) J') :
    IsZEvenAt (seedOmegaNd ω₀ D L J N_d) 0 := by
  rw [isZEvenAt_def]
  intro ρ δ
  rw [zero_add, zero_sub, seedOmegaNd_def, seedOmegaNd_def, kerrMinus_def, kerrMinus_def,
    kerrPlus_def, kerrPlus_def, seedOmegaRegNd_def, seedOmegaRegNd_def]
  have hk1 : ω₀ (ρ, -δ - D / 2) (-J) = ω₀ (ρ, δ + D / 2) J := by
    rw [show -δ - D / 2 = -(δ + D / 2) by ring, hω_sym]
  have hk2 : ω₀ (ρ, -δ + D / 2) J = ω₀ (ρ, δ - D / 2) (-J) := by
    simpa [show -(δ - D / 2) = -δ + D / 2 by ring] using hω_sym ρ (δ - D / 2) (-J)
  have hsum : ∀ n : ℕ, seedOmegaTerm ω₀ D L J n (ρ, -δ) =
      seedOmegaTerm ω₀ D L J n (ρ, δ) := fun n ↦ by
    rw [seedOmegaTerm_def, seedOmegaTerm_def]
    have ha : ω₀ (ρ, -δ - (n + 1 : ℝ) * L - D / 2) (-J) =
        ω₀ (ρ, δ + (n + 1 : ℝ) * L + D / 2) J := by
      rw [show -δ - (n + 1 : ℝ) * L - D / 2 = -(δ + (n + 1 : ℝ) * L + D / 2) by ring, hω_sym]
    have hb : ω₀ (ρ, -δ + (n + 1 : ℝ) * L - D / 2) (-J) =
        ω₀ (ρ, δ - (n + 1 : ℝ) * L + D / 2) J := by
      rw [show -δ + (n + 1 : ℝ) * L - D / 2 = -(δ - (n + 1 : ℝ) * L + D / 2) by ring, hω_sym]
    have hc : ω₀ (ρ, -δ - (n + 1 : ℝ) * L + D / 2) J =
        ω₀ (ρ, δ + (n + 1 : ℝ) * L - D / 2) (-J) := by
      simpa [show -(δ + (n + 1 : ℝ) * L - D / 2) = -δ - (n + 1 : ℝ) * L + D / 2 by ring] using
        hω_sym ρ (δ + (n + 1 : ℝ) * L - D / 2) (-J)
    have hd : ω₀ (ρ, -δ + (n + 1 : ℝ) * L + D / 2) J =
        ω₀ (ρ, δ - (n + 1 : ℝ) * L - D / 2) (-J) := by
      simpa [show -(δ - (n + 1 : ℝ) * L - D / 2) = -δ + (n + 1 : ℝ) * L + D / 2 by ring] using
        hω_sym ρ (δ - (n + 1 : ℝ) * L - D / 2) (-J)
    rw [ha, hb, hc, hd]; ring
  rw [hk1, hk2, Finset.sum_congr rfl fun n _ ↦ hsum n]; ring

theorem isZOddAt_seedOmegaNd_zero {ω₀ : ℝ × ℝ → ℝ → ℝ} (D L J : ℝ) (N_d : ℕ)
    (hω_anti : ∀ ρ z J', ω₀ (ρ, -z) (-J') = -ω₀ (ρ, z) J') :
    IsZOddAt (seedOmegaNd ω₀ D L J N_d) 0 := by
  rw [isZOddAt_def]
  intro ρ δ
  rw [zero_add, zero_sub, seedOmegaNd_def, seedOmegaNd_def, kerrMinus_def, kerrMinus_def,
    kerrPlus_def, kerrPlus_def, seedOmegaRegNd_def, seedOmegaRegNd_def]
  have hk1 : ω₀ (ρ, -δ - D / 2) (-J) = -ω₀ (ρ, δ + D / 2) J := by
    rw [show -δ - D / 2 = -(δ + D / 2) by ring, hω_anti]
  have hk2 : ω₀ (ρ, -δ + D / 2) J = -ω₀ (ρ, δ - D / 2) (-J) := by
    have h := hω_anti ρ (δ - D / 2) (-J)
    rw [neg_neg, show -(δ - D / 2) = -δ + D / 2 by ring] at h
    linarith
  have hsum : ∀ n : ℕ, seedOmegaTerm ω₀ D L J n (ρ, -δ) =
      -seedOmegaTerm ω₀ D L J n (ρ, δ) := fun n ↦ by
    rw [seedOmegaTerm_def, seedOmegaTerm_def]
    have ha : ω₀ (ρ, -δ - (n + 1 : ℝ) * L - D / 2) (-J) =
        -ω₀ (ρ, δ + (n + 1 : ℝ) * L + D / 2) J := by
      rw [show -δ - (n + 1 : ℝ) * L - D / 2 = -(δ + (n + 1 : ℝ) * L + D / 2) by ring, hω_anti]
    have hb : ω₀ (ρ, -δ + (n + 1 : ℝ) * L - D / 2) (-J) =
        -ω₀ (ρ, δ - (n + 1 : ℝ) * L + D / 2) J := by
      rw [show -δ + (n + 1 : ℝ) * L - D / 2 = -(δ - (n + 1 : ℝ) * L + D / 2) by ring, hω_anti]
    have hc : ω₀ (ρ, -δ - (n + 1 : ℝ) * L + D / 2) J =
        -ω₀ (ρ, δ + (n + 1 : ℝ) * L - D / 2) (-J) := by
      have h := hω_anti ρ (δ + (n + 1 : ℝ) * L - D / 2) (-J)
      rw [neg_neg, show -(δ + (n + 1 : ℝ) * L - D / 2) = -δ - (n + 1 : ℝ) * L + D / 2 by ring]
        at h
      linarith
    have hd : ω₀ (ρ, -δ + (n + 1 : ℝ) * L + D / 2) J =
        -ω₀ (ρ, δ - (n + 1 : ℝ) * L - D / 2) (-J) := by
      have h := hω_anti ρ (δ - (n + 1 : ℝ) * L - D / 2) (-J)
      rw [neg_neg, show -(δ - (n + 1 : ℝ) * L - D / 2) = -δ + (n + 1 : ℝ) * L + D / 2 by ring]
        at h
      linarith
    rw [ha, hb, hc, hd]; ring
  rw [hk1, hk2, Finset.sum_congr rfl fun n _ ↦ hsum n, Finset.sum_neg_distrib]; ring

private lemma seed_telescoping_diff (f₀ : ℝ × ℝ → ℝ → ℝ) (D M L J ρ z : ℝ) (N : ℕ) :
    (kerrMinus f₀ D J (ρ, z + L) + kerrPlus f₀ D J (ρ, z + L) +
      ∑ n ∈ Finset.range N, ((f₀ (ρ, (z + L) - (n + 1 : ℝ) * L - D / 2) (-J) +
          f₀ (ρ, (z + L) + (n + 1 : ℝ) * L - D / 2) (-J) - 4 * M / ((n + 1 : ℝ) * L)) +
        (f₀ (ρ, (z + L) - (n + 1 : ℝ) * L + D / 2) J +
          f₀ (ρ, (z + L) + (n + 1 : ℝ) * L + D / 2) J - 4 * M / ((n + 1 : ℝ) * L)))) -
    (kerrMinus f₀ D J (ρ, z) + kerrPlus f₀ D J (ρ, z) +
      ∑ n ∈ Finset.range N, ((f₀ (ρ, z - (n + 1 : ℝ) * L - D / 2) (-J) +
          f₀ (ρ, z + (n + 1 : ℝ) * L - D / 2) (-J) - 4 * M / ((n + 1 : ℝ) * L)) +
        (f₀ (ρ, z - (n + 1 : ℝ) * L + D / 2) J +
          f₀ (ρ, z + (n + 1 : ℝ) * L + D / 2) J - 4 * M / ((n + 1 : ℝ) * L)))) =
    (f₀ (ρ, z + ((N : ℝ) + 1) * L - D / 2) (-J) - f₀ (ρ, z - (N : ℝ) * L - D / 2) (-J)) +
      (f₀ (ρ, z + ((N : ℝ) + 1) * L + D / 2) J - f₀ (ρ, z - (N : ℝ) * L + D / 2) J) := by
  induction N with
  | zero => simp [kerrMinus_def, kerrPlus_def]; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsplit : ∀ a b c d e f : ℝ,
        (a + (b + c)) - (d + (e + f)) = ((a + b) - (d + e)) + (c - f) := fun _ _ _ _ _ _ ↦ by
      ring
    rw [hsplit, ih]
    push_cast
    rw [show z + L - ((N : ℝ) + 1) * L - D / 2 = z - (N : ℝ) * L - D / 2 by ring,
      show z + L + ((N : ℝ) + 1) * L - D / 2 = z + ((N : ℝ) + 1 + 1) * L - D / 2 by ring,
      show z + L - ((N : ℝ) + 1) * L + D / 2 = z - (N : ℝ) * L + D / 2 by ring,
      show z + L + ((N : ℝ) + 1) * L + D / 2 = z + ((N : ℝ) + 1 + 1) * L + D / 2 by ring]
    ring

/-- Full periodic binary Kerr seed `seedSigmaInf` is `L`-periodic in `z` (`:570`). -/
theorem seedSigmaInf_add_period {σ₀ : ℝ × ℝ → ℝ → ℝ} {D M L J ρ z : ℝ}
    (hs1 : Summable (fun n : ℕ ↦ seedSigmaTerm σ₀ D M L J n (ρ, z + L)))
    (hs2 : Summable (fun n : ℕ ↦ seedSigmaTerm σ₀ D M L J n (ρ, z)))
    (hlim : Tendsto (fun N : ℕ ↦
      (σ₀ (ρ, z + ((N : ℝ) + 1) * L - D / 2) (-J) - σ₀ (ρ, z - (N : ℝ) * L - D / 2) (-J)) +
        (σ₀ (ρ, z + ((N : ℝ) + 1) * L + D / 2) J - σ₀ (ρ, z - (N : ℝ) * L + D / 2) J))
      atTop (𝓝 0)) :
    seedSigmaInf σ₀ D M L J (ρ, z + L) = seedSigmaInf σ₀ D M L J (ρ, z) := by
  have h1 := (tendsto_const_nhds (x := kerrMinus σ₀ D J (ρ, z + L) +
    kerrPlus σ₀ D J (ρ, z + L))).add hs1.hasSum.tendsto_sum_nat
  have h2 := (tendsto_const_nhds (x := kerrMinus σ₀ D J (ρ, z) +
    kerrPlus σ₀ D J (ρ, z))).add hs2.hasSum.tendsto_sum_nat
  have hlhs : Tendsto (fun N : ℕ ↦ seedSigmaNd σ₀ D M L J N (ρ, z + L) -
      seedSigmaNd σ₀ D M L J N (ρ, z)) atTop
      (𝓝 (seedSigmaInf σ₀ D M L J (ρ, z + L) - seedSigmaInf σ₀ D M L J (ρ, z))) := by
    simpa [seedSigmaNd_def, seedSigmaRegNd_def, seedSigmaInf_def, seedSigmaRegInf_def] using
      h1.sub h2
  have hpart : ∀ N : ℕ, seedSigmaNd σ₀ D M L J N (ρ, z + L) -
      seedSigmaNd σ₀ D M L J N (ρ, z) =
      (σ₀ (ρ, z + ((N : ℝ) + 1) * L - D / 2) (-J) - σ₀ (ρ, z - (N : ℝ) * L - D / 2) (-J)) +
        (σ₀ (ρ, z + ((N : ℝ) + 1) * L + D / 2) J - σ₀ (ρ, z - (N : ℝ) * L + D / 2) J) :=
    fun N ↦ seed_telescoping_diff σ₀ D M L J ρ z N
  exact sub_eq_zero.mp (tendsto_nhds_unique hlhs ((tendsto_congr hpart).mpr hlim))

/-- Full periodic binary Kerr twist seed `seedOmegaInf` is `L`-periodic in `z` (`:570`) whenever
the far-field axial boundary differences of the `±J` components cancel. -/
theorem seedOmegaInf_add_period {ω₀ : ℝ × ℝ → ℝ → ℝ} {D L J ρ z : ℝ}
    (hs1 : Summable (fun n : ℕ ↦ seedOmegaTerm ω₀ D L J n (ρ, z + L)))
    (hs2 : Summable (fun n : ℕ ↦ seedOmegaTerm ω₀ D L J n (ρ, z)))
    (hlim : Tendsto (fun N : ℕ ↦
      (ω₀ (ρ, z + ((N : ℝ) + 1) * L - D / 2) (-J) - ω₀ (ρ, z - (N : ℝ) * L - D / 2) (-J)) +
        (ω₀ (ρ, z + ((N : ℝ) + 1) * L + D / 2) J - ω₀ (ρ, z - (N : ℝ) * L + D / 2) J))
      atTop (𝓝 0)) :
    seedOmegaInf ω₀ D L J (ρ, z + L) = seedOmegaInf ω₀ D L J (ρ, z) := by
  have h1 := (tendsto_const_nhds (x := kerrMinus ω₀ D J (ρ, z + L) +
    kerrPlus ω₀ D J (ρ, z + L))).add hs1.hasSum.tendsto_sum_nat
  have h2 := (tendsto_const_nhds (x := kerrMinus ω₀ D J (ρ, z) +
    kerrPlus ω₀ D J (ρ, z))).add hs2.hasSum.tendsto_sum_nat
  have hlhs : Tendsto (fun N : ℕ ↦ seedOmegaNd ω₀ D L J N (ρ, z + L) -
      seedOmegaNd ω₀ D L J N (ρ, z)) atTop
      (𝓝 (seedOmegaInf ω₀ D L J (ρ, z + L) - seedOmegaInf ω₀ D L J (ρ, z))) := by
    simpa [seedOmegaNd_def, seedOmegaRegNd_def, seedOmegaInf_def, seedOmegaRegInf_def] using
      h1.sub h2
  have hpart : ∀ N : ℕ, seedOmegaNd ω₀ D L J N (ρ, z + L) -
      seedOmegaNd ω₀ D L J N (ρ, z) =
      (ω₀ (ρ, z + ((N : ℝ) + 1) * L - D / 2) (-J) - ω₀ (ρ, z - (N : ℝ) * L - D / 2) (-J)) +
        (ω₀ (ρ, z + ((N : ℝ) + 1) * L + D / 2) J - ω₀ (ρ, z - (N : ℝ) * L + D / 2) J) :=
    fun N ↦ by
      simpa [seedOmegaTerm_def, seedOmegaNd_def, seedOmegaRegNd_def] using
        seed_telescoping_diff ω₀ D 0 L J ρ z N
  exact sub_eq_zero.mp (tendsto_nhds_unique hlhs ((tendsto_congr hpart).mpr hlim))

/-- **Erratum / sign clarification (`:570`)**: in Eq. (43) (`:560-563`), subtracting
`4M / (n L)` cancels a leading `+2M / r` asymptote (`Summable` for `+2M / √((z ± nL)² + ρ²)`),
whereas the literal `-2M / r` stated at `:570` reinforces `-4M / (n L)` and diverges (`¬ Summable`).
-/
theorem seedDecaySignNote {M L ρ z : ℝ} (hM : 0 < M) (hL : 0 < L) :
    Summable (fun n : ℕ ↦
      2 * M / Real.sqrt ((z - ((n : ℝ) + 1) * L) ^ 2 + ρ ^ 2) +
        2 * M / Real.sqrt ((z + ((n : ℝ) + 1) * L) ^ 2 + ρ ^ 2) - 4 * M / (((n : ℝ) + 1) * L)) ∧
    ¬ Summable (fun n : ℕ ↦
      -(2 * M / Real.sqrt ((z - ((n : ℝ) + 1) * L) ^ 2 + ρ ^ 2)) +
        -(2 * M / Real.sqrt ((z + ((n : ℝ) + 1) * L) ^ 2 + ρ ^ 2)) -
        4 * M / (((n : ℝ) + 1) * L)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * |z| / L)
    have hN₀L : 2 * |z| < (N₀ : ℝ) * L := (div_lt_iff₀ hL).mp hN₀
    let C : ℝ := 4 * M * ((2 * |z| + 4 * ρ ^ 2 / L) / L ^ 2)
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_norm_bounded (summable_inv_nat_add_one_sq C) fun k ↦ ?_
    set n : ℕ := k + N₀
    set s : ℝ := ((n : ℝ) + 1) * L
    have hs_ge_N₀ : (N₀ : ℝ) * L + L ≤ s := by
      have : (N₀ : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (Nat.le_add_left N₀ k) 1
      nlinarith
    have hs_big : 2 * |z| < s := by linarith
    have hs0 : 0 < s := by linarith [abs_nonneg z]
    have hL_le_s : L ≤ s := by
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have hbd_branch : ∀ ε : ℝ, |ε| = 1 →
        |1 / Real.sqrt ((z + ε * s) ^ 2 + ρ ^ 2) - 1 / s| ≤
          ((2 * |z| + 4 * ρ ^ 2 / L) / L ^ 2) / ((k : ℝ) + 1) ^ 2 := fun ε hε ↦ by
      let w : ℝ := |z + ε * s|
      have hw_lo : s / 2 ≤ w := by
        have htri := abs_sub_abs_le_abs_sub (ε * s) (-z)
        rw [abs_mul, hε, one_mul, abs_of_pos hs0, abs_neg, sub_neg_eq_add, add_comm] at htri
        linarith
      have hw0 : 0 < w := by linarith
      have hR_ge : w ≤ Real.sqrt ((z + ε * s) ^ 2 + ρ ^ 2) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [show w ^ 2 = (z + ε * s) ^ 2 from sq_abs _]
        linarith [sq_nonneg ρ]
      have hR0 : 0 < Real.sqrt ((z + ε * s) ^ 2 + ρ ^ 2) := lt_of_lt_of_le hw0 hR_ge
      have h1 : |1 / Real.sqrt ((z + ε * s) ^ 2 + ρ ^ 2) - 1 / w| ≤ 4 * ρ ^ 2 / s ^ 3 := by
        have hle : 0 ≤ 1 / w - 1 / Real.sqrt ((z + ε * s) ^ 2 + ρ ^ 2) := by
          rw [sub_nonneg, one_div, one_div]; exact (inv_le_inv₀ hR0 hw0).mpr hR_ge
        have hdiff : 1 / w - 1 / Real.sqrt ((z + ε * s) ^ 2 + ρ ^ 2) =
            ρ ^ 2 / (w * Real.sqrt ((z + ε * s) ^ 2 + ρ ^ 2) *
              (Real.sqrt ((z + ε * s) ^ 2 + ρ ^ 2) + w)) := by
          have hsq : (Real.sqrt ((z + ε * s) ^ 2 + ρ ^ 2) - w) *
              (Real.sqrt ((z + ε * s) ^ 2 + ρ ^ 2) + w) = ρ ^ 2 := by
            nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (z + ε * s) ^ 2 + ρ ^ 2),
              sq_abs (z + ε * s)]
          have hsum0 : Real.sqrt ((z + ε * s) ^ 2 + ρ ^ 2) + w ≠ 0 := by positivity
          field_simp [hw0.ne', hR0.ne', hsum0]
          linarith
        have hden : s ^ 3 / 4 ≤ w * Real.sqrt ((z + ε * s) ^ 2 + ρ ^ 2) *
            (Real.sqrt ((z + ε * s) ^ 2 + ρ ^ 2) + w) := by
          have h12 : (s / 2) * (s / 2) ≤ w * Real.sqrt ((z + ε * s) ^ 2 + ρ ^ 2) :=
            mul_le_mul hw_lo (hw_lo.trans hR_ge) (by positivity) hw0.le
          have h3 : s ≤ Real.sqrt ((z + ε * s) ^ 2 + ρ ^ 2) + w := by linarith
          linarith [mul_le_mul h12 h3 hs0.le (by positivity)]
        rw [abs_sub_comm, abs_of_nonneg hle, hdiff,
          div_le_div_iff₀ (by positivity) (pow_pos hs0 3)]
        linarith [mul_le_mul_of_nonneg_left hden (sq_nonneg ρ)]
      have h2 : |1 / w - 1 / s| ≤ 2 * |z| / s ^ 2 := by
        have hws : |s - w| ≤ |z| := by
          have hlo : s - |z| ≤ w := by
            have htri2 := abs_sub_abs_le_abs_sub (ε * s) (-z)
            rw [abs_mul, hε, one_mul, abs_of_pos hs0, abs_neg, sub_neg_eq_add, add_comm] at htri2
            linarith
          have hhi : w ≤ s + |z| := by
            calc w = |z + ε * s| := by rfl
              _ ≤ |z| + |ε * s| := abs_add_le _ _
              _ = |z| + s := by rw [abs_mul, hε, one_mul, abs_of_pos hs0]
              _ = s + |z| := by ring
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hdiv : 1 / w - 1 / s = (s - w) / (w * s) := by field_simp [hw0.ne', hs0.ne']
        have hws0 : 0 < w * s := mul_pos hw0 hs0
        rw [hdiv, abs_div, abs_of_pos hws0, div_le_div_iff₀ hws0 (sq_pos_of_pos hs0)]
        have hden : s ^ 2 / 2 ≤ w * s := by nlinarith [hw_lo]
        calc |s - w| * s ^ 2 ≤ |z| * s ^ 2 := mul_le_mul_of_nonneg_right hws (sq_nonneg s)
          _ = (2 * |z|) * (s ^ 2 / 2) := by ring
          _ ≤ (2 * |z|) * (w * s) := mul_le_mul_of_nonneg_left hden (by positivity)
      have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (Nat.le_add_right k N₀) 1
      have hks : ((k : ℝ) + 1) * L ≤ s := mul_le_mul_of_nonneg_right hk1 hL.le
      have hks2 : ((k : ℝ) + 1) ^ 2 * L ^ 2 ≤ s ^ 2 := by
        calc ((k : ℝ) + 1) ^ 2 * L ^ 2 = (((k : ℝ) + 1) * L) ^ 2 := by ring
          _ ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hks 2
      have htri := (abs_sub_le (1 / Real.sqrt ((z + ε * s) ^ 2 + ρ ^ 2)) (1 / w) (1 / s)).trans
        (add_le_add h1 h2)
      calc |1 / Real.sqrt ((z + ε * s) ^ 2 + ρ ^ 2) - 1 / s|
          ≤ 4 * ρ ^ 2 / s ^ 3 + 2 * |z| / s ^ 2 := htri
        _ ≤ 4 * ρ ^ 2 / (s ^ 2 * L) + 2 * |z| / s ^ 2 := by
            gcongr; nlinarith [sq_nonneg s]
        _ = (2 * |z| + 4 * ρ ^ 2 / L) / s ^ 2 := by field_simp [hL.ne', hs0.ne']; ring
        _ ≤ (2 * |z| + 4 * ρ ^ 2 / L) / (((k : ℝ) + 1) ^ 2 * L ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hks2
        _ = ((2 * |z| + 4 * ρ ^ 2 / L) / L ^ 2) / ((k : ℝ) + 1) ^ 2 := by
            field_simp [hL.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
    have hb_m := hbd_branch (-1) (by norm_num)
    have hb_p := hbd_branch 1 (by norm_num)
    have hsplit : 2 * M / Real.sqrt ((z - s) ^ 2 + ρ ^ 2) +
          2 * M / Real.sqrt ((z + s) ^ 2 + ρ ^ 2) - 4 * M / s =
        (2 * M) * ((1 / Real.sqrt ((z + (-1) * s) ^ 2 + ρ ^ 2) - 1 / s) +
          (1 / Real.sqrt ((z + 1 * s) ^ 2 + ρ ^ 2) - 1 / s)) := by ring
    rw [Real.norm_eq_abs, hsplit, abs_mul, abs_of_pos (by positivity : 0 < 2 * M)]
    calc (2 * M) * |(1 / Real.sqrt ((z + (-1) * s) ^ 2 + ρ ^ 2) - 1 / s) +
            (1 / Real.sqrt ((z + 1 * s) ^ 2 + ρ ^ 2) - 1 / s)|
        ≤ (2 * M) * (|1 / Real.sqrt ((z + (-1) * s) ^ 2 + ρ ^ 2) - 1 / s| +
            |1 / Real.sqrt ((z + 1 * s) ^ 2 + ρ ^ 2) - 1 / s|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ ≤ (2 * M) * ((((2 * |z| + 4 * ρ ^ 2 / L) / L ^ 2) / ((k : ℝ) + 1) ^ 2) +
            (((2 * |z| + 4 * ρ ^ 2 / L) / L ^ 2) / ((k : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hb_m hb_p) (by positivity)
      _ = C / ((k : ℝ) + 1) ^ 2 := by dsimp [C]; ring
  · intro hsum
    have hdiv : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        (hsum.neg.mul_left (L / (4 * M)))
      have h1 : 0 ≤ 2 * M / Real.sqrt ((z - ((n : ℝ) + 1) * L) ^ 2 + ρ ^ 2) := by positivity
      have h2 : 0 ≤ 2 * M / Real.sqrt ((z + ((n : ℝ) + 1) * L) ^ 2 + ρ ^ 2) := by positivity
      have hle : 4 * M / (((n : ℝ) + 1) * L) ≤
          -(-(2 * M / Real.sqrt ((z - ((n : ℝ) + 1) * L) ^ 2 + ρ ^ 2)) +
            -(2 * M / Real.sqrt ((z + ((n : ℝ) + 1) * L) ^ 2 + ρ ^ 2)) -
            4 * M / (((n : ℝ) + 1) * L)) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ L / (4 * M))
      have heq : L / (4 * M) * (4 * M / (((n : ℝ) + 1) * L)) = 1 / ((n : ℝ) + 1) := by
        field_simp [hM.ne', hL.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
      linarith
    have hnat : Summable (fun n : ℕ ↦ ((n : ℝ))⁻¹) := by
      rw [← summable_nat_add_iff 1]
      simpa [Nat.cast_add, Nat.cast_one, one_div] using hdiv
    exact Real.not_summable_natCast_inv hnat

end SeedsAndDoublePS

/-! ### 3. Parabolic Flow Decomposition and Erratum Counterexample -/

section ParabolicFlow

/-- Squared planar gradient norm `|∂f|² = (∂_ρ f)² + (∂_z f)²`. -/
def planarGradSq (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialRho f p ^ 2 + partialZ f p ^ 2

theorem planarGradSq_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    planarGradSq f p = partialRho f p ^ 2 + partialZ f p ^ 2 := by rfl

/-- Flat planar inner product `∂_i f ∂^i g = ∂_ρ f ∂_ρ g + ∂_z f ∂_z g`. -/
def planarInner (f g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialRho f p * partialRho g p + partialZ f p * partialZ g p

theorem planarInner_def (f g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    planarInner f g p = partialRho f p * partialRho g p + partialZ f p * partialZ g p := by rfl

/-- Right-hand side of the parabolic flow equation Eq. (41) (`:530-531`) for `σ`. -/
def pfRhsSigma (σ ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  axisymmetricLaplacian σ p + Real.exp (-2 * σ p) * planarGradSq ω p / p.1 ^ 4

theorem pfRhsSigma_def (σ ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    pfRhsSigma σ ω p =
      axisymmetricLaplacian σ p + Real.exp (-2 * σ p) * planarGradSq ω p / p.1 ^ 4 := by rfl

/-- Right-hand side of the parabolic flow equation Eq. (42) (`:532-533`) for `ω`. -/
def pfRhsOmega (σ ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  axisymmetricLaplacian ω p - 4 * partialRho ω p / p.1 - 2 * planarInner ω σ p

theorem pfRhsOmega_def (σ ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    pfRhsOmega σ ω p =
      axisymmetricLaplacian ω p - 4 * partialRho ω p / p.1 - 2 * planarInner ω σ p := by rfl

theorem pfRhsSigma_eq_zero_iff (σ ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    pfRhsSigma σ ω p = 0 ↔ IsREE1At σ ω p := by
  rw [pfRhsSigma_def, planarGradSq_def, isREE1At_def]
  constructor <;> intro h <;> linarith

theorem pfRhsOmega_eq_zero_iff (σ ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    pfRhsOmega σ ω p = 0 ↔ IsREE2At σ ω p := by
  rw [pfRhsOmega_def, planarInner_def, isREE2At_def]
  constructor <;> intro h <;> linarith

/-- Repaired parabolic flow RHS Eq. (44) (`:576-588`) with `|∂ω_±|²`. -/
def barSigmaRhsRepaired (σm σp σr σb ωm ωp ωr ωb : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  axisymmetricLaplacian σb p + axisymmetricLaplacian σr p +
    Real.exp (-2 * σm p) * planarGradSq ωm p / p.1 ^ 4 *
      (Real.exp (-2 * (σb p + σp p + σr p)) - 1) +
    Real.exp (-2 * σp p) * planarGradSq ωp p / p.1 ^ 4 *
      (Real.exp (-2 * (σb p + σm p + σr p)) - 1) +
    Real.exp (-2 * (σm p + σp p + σr p + σb p)) / p.1 ^ 4 *
      (planarGradSq ωr p + planarGradSq ωb p +
        2 * (planarInner ωr ωm p + planarInner ωr ωp p + planarInner ωr ωb p +
          planarInner ωm ωp p + planarInner ωb ωm p + planarInner ωb ωp p))

theorem barSigmaRhs_repaired_def (σm σp σr σb ωm ωp ωr ωb : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    barSigmaRhsRepaired σm σp σr σb ωm ωp ωr ωb p =
      axisymmetricLaplacian σb p + axisymmetricLaplacian σr p +
        Real.exp (-2 * σm p) * planarGradSq ωm p / p.1 ^ 4 *
          (Real.exp (-2 * (σb p + σp p + σr p)) - 1) +
        Real.exp (-2 * σp p) * planarGradSq ωp p / p.1 ^ 4 *
          (Real.exp (-2 * (σb p + σm p + σr p)) - 1) +
        Real.exp (-2 * (σm p + σp p + σr p + σb p)) / p.1 ^ 4 *
          (planarGradSq ωr p + planarGradSq ωb p +
            2 * (planarInner ωr ωm p + planarInner ωr ωp p + planarInner ωr ωb p +
              planarInner ωm ωp p + planarInner ωb ωm p + planarInner ωb ωp p)) := by rfl

/-- Literal parabolic flow RHS Eq. (44) (`:577-578`) containing the missing-square
typo `|∂ω_±|` in place of `|∂ω_±|²`. -/
def barSigmaRhsLiteral (σm σp σr σb ωm ωp ωr ωb : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  axisymmetricLaplacian σb p + axisymmetricLaplacian σr p +
    Real.exp (-2 * σm p) * Real.sqrt (planarGradSq ωm p) / p.1 ^ 4 *
      (Real.exp (-2 * (σb p + σp p + σr p)) - 1) +
    Real.exp (-2 * σp p) * Real.sqrt (planarGradSq ωp p) / p.1 ^ 4 *
      (Real.exp (-2 * (σb p + σm p + σr p)) - 1) +
    Real.exp (-2 * (σm p + σp p + σr p + σb p)) / p.1 ^ 4 *
      (planarGradSq ωr p + planarGradSq ωb p +
        2 * (planarInner ωr ωm p + planarInner ωr ωp p + planarInner ωr ωb p +
          planarInner ωm ωp p + planarInner ωb ωm p + planarInner ωb ωp p))

theorem barSigmaRhs_literal_def (σm σp σr σb ωm ωp ωr ωb : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    barSigmaRhsLiteral σm σp σr σb ωm ωp ωr ωb p =
      axisymmetricLaplacian σb p + axisymmetricLaplacian σr p +
        Real.exp (-2 * σm p) * Real.sqrt (planarGradSq ωm p) / p.1 ^ 4 *
          (Real.exp (-2 * (σb p + σp p + σr p)) - 1) +
        Real.exp (-2 * σp p) * Real.sqrt (planarGradSq ωp p) / p.1 ^ 4 *
          (Real.exp (-2 * (σb p + σm p + σr p)) - 1) +
        Real.exp (-2 * (σm p + σp p + σr p + σb p)) / p.1 ^ 4 *
          (planarGradSq ωr p + planarGradSq ωb p +
            2 * (planarInner ωr ωm p + planarInner ωr ωp p + planarInner ωr ωb p +
              planarInner ωm ωp p + planarInner ωb ωm p + planarInner ωb ωp p)) := by rfl

/-- Decomposed parabolic flow RHS Eq. (45) (`:590-603`) for `ω̄`. -/
def barOmegaRhs (σm σp σr σb ωm ωp ωr ωb : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  axisymmetricLaplacian ωb p + axisymmetricLaplacian ωr p -
    (4 / p.1) * (partialRho ωr p + partialRho ωb p) -
    2 * (planarInner ωm σp p + planarInner ωm σr p + planarInner ωm σb p +
      planarInner ωp σm p + planarInner ωp σr p + planarInner ωp σb p +
      planarInner ωr σm p + planarInner ωr σp p + planarInner ωr σr p + planarInner ωr σb p +
      planarInner ωb σm p + planarInner ωb σp p + planarInner ωb σr p + planarInner ωb σb p)

theorem barOmegaRhs_def (σm σp σr σb ωm ωp ωr ωb : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    barOmegaRhs σm σp σr σb ωm ωp ωr ωb p =
      axisymmetricLaplacian ωb p + axisymmetricLaplacian ωr p -
        (4 / p.1) * (partialRho ωr p + partialRho ωb p) -
        2 * (planarInner ωm σp p + planarInner ωm σr p + planarInner ωm σb p +
          planarInner ωp σm p + planarInner ωp σr p + planarInner ωp σb p +
          planarInner ωr σm p + planarInner ωr σp p + planarInner ωr σr p + planarInner ωr σb p +
          planarInner ωb σm p + planarInner ωb σp p + planarInner ωb σr p +
          planarInner ωb σb p) := by rfl

private lemma partialRho_sum4 {f₁ f₂ f₃ f₄ : ℝ × ℝ → ℝ}
    (h₁ : ContDiffOn ℝ 1 f₁ meridionalHalfPlane) (h₂ : ContDiffOn ℝ 1 f₂ meridionalHalfPlane)
    (h₃ : ContDiffOn ℝ 1 f₃ meridionalHalfPlane) (h₄ : ContDiffOn ℝ 1 f₄ meridionalHalfPlane)
    {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialRho (fun q ↦ f₁ q + f₂ q + f₃ q + f₄ q) p =
      partialRho f₁ p + partialRho f₂ p + partialRho f₃ p + partialRho f₄ p := by
  have hd1 := (h₁.differentiableAt_fst isOpen_meridionalHalfPlane le_rfl hp).hasDerivAt
  have hd2 := (h₂.differentiableAt_fst isOpen_meridionalHalfPlane le_rfl hp).hasDerivAt
  have hd3 := (h₃.differentiableAt_fst isOpen_meridionalHalfPlane le_rfl hp).hasDerivAt
  have hd4 := (h₄.differentiableAt_fst isOpen_meridionalHalfPlane le_rfl hp).hasDerivAt
  rw [partialRho_def, partialRho_def, partialRho_def, partialRho_def, partialRho_def]
  exact (((hd1.fun_add hd2).fun_add hd3).fun_add hd4).deriv

private lemma partialZ_sum4 {f₁ f₂ f₃ f₄ : ℝ × ℝ → ℝ}
    (h₁ : ContDiffOn ℝ 1 f₁ meridionalHalfPlane) (h₂ : ContDiffOn ℝ 1 f₂ meridionalHalfPlane)
    (h₃ : ContDiffOn ℝ 1 f₃ meridionalHalfPlane) (h₄ : ContDiffOn ℝ 1 f₄ meridionalHalfPlane)
    {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialZ (fun q ↦ f₁ q + f₂ q + f₃ q + f₄ q) p =
      partialZ f₁ p + partialZ f₂ p + partialZ f₃ p + partialZ f₄ p := by
  have hd1 := (h₁.differentiableAt_snd isOpen_meridionalHalfPlane le_rfl hp).hasDerivAt
  have hd2 := (h₂.differentiableAt_snd isOpen_meridionalHalfPlane le_rfl hp).hasDerivAt
  have hd3 := (h₃.differentiableAt_snd isOpen_meridionalHalfPlane le_rfl hp).hasDerivAt
  have hd4 := (h₄.differentiableAt_snd isOpen_meridionalHalfPlane le_rfl hp).hasDerivAt
  rw [partialZ_def, partialZ_def, partialZ_def, partialZ_def, partialZ_def]
  exact (((hd1.fun_add hd2).fun_add hd3).fun_add hd4).deriv

private lemma axisymmetricLaplacian_sum4 {f₁ f₂ f₃ f₄ : ℝ × ℝ → ℝ}
    (h₁ : ContDiffOn ℝ 2 f₁ meridionalHalfPlane) (h₂ : ContDiffOn ℝ 2 f₂ meridionalHalfPlane)
    (h₃ : ContDiffOn ℝ 2 f₃ meridionalHalfPlane) (h₄ : ContDiffOn ℝ 2 f₄ meridionalHalfPlane)
    {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    axisymmetricLaplacian (fun q ↦ f₁ q + f₂ q + f₃ q + f₄ q) p =
      axisymmetricLaplacian f₁ p + axisymmetricLaplacian f₂ p +
        axisymmetricLaplacian f₃ p + axisymmetricLaplacian f₄ p := by
  have nh : meridionalHalfPlane ∈ 𝓝 p := isOpen_meridionalHalfPlane.mem_nhds hp
  have hc1 : ContDiffAt ℝ 2 f₁ p := h₁.contDiffAt nh
  have hc2 : ContDiffAt ℝ 2 f₂ p := h₂.contDiffAt nh
  have hc3 : ContDiffAt ℝ 2 f₃ p := h₃.contDiffAt nh
  have hc4 : ContDiffAt ℝ 2 f₄ p := h₄.contDiffAt nh
  have h12 : ContDiffAt ℝ 2 (f₁ + f₂) p := hc1.add hc2
  have h123 : ContDiffAt ℝ 2 ((f₁ + f₂) + f₃) p := h12.add hc3
  have hfun : (fun q ↦ f₁ q + f₂ q + f₃ q + f₄ q) = ((f₁ + f₂) + f₃) + f₄ := rfl
  rw [hfun, axisymmetricLaplacian_add h123 hc4, axisymmetricLaplacian_add h12 hc3,
    axisymmetricLaplacian_add hc1 hc2]

/-- Exact parabolic flow decomposition for `σ` (Eq. (44), `:575-588`). -/
theorem pfRhsSigma_decomp {σm σp σr σb ωm ωp ωr ωb : ℝ × ℝ → ℝ}
    (hσm : ContDiffOn ℝ 2 σm meridionalHalfPlane) (hσp : ContDiffOn ℝ 2 σp meridionalHalfPlane)
    (hσr : ContDiffOn ℝ 2 σr meridionalHalfPlane) (hσb : ContDiffOn ℝ 2 σb meridionalHalfPlane)
    (hωm : ContDiffOn ℝ 2 ωm meridionalHalfPlane) (hωp : ContDiffOn ℝ 2 ωp meridionalHalfPlane)
    (hωr : ContDiffOn ℝ 2 ωr meridionalHalfPlane) (hωb : ContDiffOn ℝ 2 ωb meridionalHalfPlane)
    (hree_m : IsReducedEinsteinOn σm ωm meridionalHalfPlane)
    (hree_p : IsReducedEinsteinOn σp ωp meridionalHalfPlane)
    {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    pfRhsSigma (fun q ↦ σm q + σp q + σr q + σb q)
        (fun q ↦ ωm q + ωp q + ωr q + ωb q) p =
      barSigmaRhsRepaired σm σp σr σb ωm ωp ωr ωb p := by
  rw [isReducedEinsteinOn_def] at hree_m hree_p
  rw [pfRhsSigma_def, axisymmetricLaplacian_sum4 hσm hσp hσr hσb hp, planarGradSq_def,
    partialRho_sum4 (hωm.of_le (by norm_num)) (hωp.of_le (by norm_num))
      (hωr.of_le (by norm_num)) (hωb.of_le (by norm_num)) hp,
    partialZ_sum4 (hωm.of_le (by norm_num)) (hωp.of_le (by norm_num))
      (hωr.of_le (by norm_num)) (hωb.of_le (by norm_num)) hp,
    barSigmaRhs_repaired_def]
  have hm := (hree_m p hp).1
  have hp1 := (hree_p p hp).1
  rw [isREE1At_def] at hm hp1
  rw [hm, hp1]
  simp only [planarGradSq_def, planarInner_def]
  have hexp_m : Real.exp (-2 * (σm p + σp p + σr p + σb p)) =
      Real.exp (-2 * σm p) * Real.exp (-2 * (σb p + σp p + σr p)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_p : Real.exp (-2 * (σm p + σp p + σr p + σb p)) =
      Real.exp (-2 * σp p) * Real.exp (-2 * (σb p + σm p + σr p)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsq : ((partialRho ωm p + partialRho ωp p + partialRho ωr p + partialRho ωb p) ^ 2 +
      (partialZ ωm p + partialZ ωp p + partialZ ωr p + partialZ ωb p) ^ 2) =
      (partialRho ωm p ^ 2 + partialZ ωm p ^ 2) + (partialRho ωp p ^ 2 + partialZ ωp p ^ 2) +
      ((partialRho ωr p ^ 2 + partialZ ωr p ^ 2) + (partialRho ωb p ^ 2 + partialZ ωb p ^ 2) +
        2 * ((partialRho ωr p * partialRho ωm p + partialZ ωr p * partialZ ωm p) +
          (partialRho ωr p * partialRho ωp p + partialZ ωr p * partialZ ωp p) +
          (partialRho ωr p * partialRho ωb p + partialZ ωr p * partialZ ωb p) +
          (partialRho ωm p * partialRho ωp p + partialZ ωm p * partialZ ωp p) +
          (partialRho ωb p * partialRho ωm p + partialZ ωb p * partialZ ωm p) +
          (partialRho ωb p * partialRho ωp p + partialZ ωb p * partialZ ωp p))) := by ring
  rw [hsq]
  have h1 : Real.exp (-2 * (σm p + σp p + σr p + σb p)) *
        (partialRho ωm p ^ 2 + partialZ ωm p ^ 2) / p.1 ^ 4 =
      Real.exp (-2 * σm p) * (partialRho ωm p ^ 2 + partialZ ωm p ^ 2) / p.1 ^ 4 *
        Real.exp (-2 * (σb p + σp p + σr p)) := by rw [hexp_m]; ring
  have h2 : Real.exp (-2 * (σm p + σp p + σr p + σb p)) *
        (partialRho ωp p ^ 2 + partialZ ωp p ^ 2) / p.1 ^ 4 =
      Real.exp (-2 * σp p) * (partialRho ωp p ^ 2 + partialZ ωp p ^ 2) / p.1 ^ 4 *
        Real.exp (-2 * (σb p + σm p + σr p)) := by rw [hexp_p]; ring
  have hsplit : Real.exp (-2 * (σm p + σp p + σr p + σb p)) *
        ((partialRho ωm p ^ 2 + partialZ ωm p ^ 2) + (partialRho ωp p ^ 2 + partialZ ωp p ^ 2) +
        ((partialRho ωr p ^ 2 + partialZ ωr p ^ 2) + (partialRho ωb p ^ 2 + partialZ ωb p ^ 2) +
          2 * ((partialRho ωr p * partialRho ωm p + partialZ ωr p * partialZ ωm p) +
            (partialRho ωr p * partialRho ωp p + partialZ ωr p * partialZ ωp p) +
            (partialRho ωr p * partialRho ωb p + partialZ ωr p * partialZ ωb p) +
            (partialRho ωm p * partialRho ωp p + partialZ ωm p * partialZ ωp p) +
            (partialRho ωb p * partialRho ωm p + partialZ ωb p * partialZ ωm p) +
            (partialRho ωb p * partialRho ωp p + partialZ ωb p * partialZ ωp p)))) / p.1 ^ 4 =
      Real.exp (-2 * σm p) * (partialRho ωm p ^ 2 + partialZ ωm p ^ 2) / p.1 ^ 4 *
        Real.exp (-2 * (σb p + σp p + σr p)) +
      Real.exp (-2 * σp p) * (partialRho ωp p ^ 2 + partialZ ωp p ^ 2) / p.1 ^ 4 *
        Real.exp (-2 * (σb p + σm p + σr p)) +
      Real.exp (-2 * (σm p + σp p + σr p + σb p)) / p.1 ^ 4 *
        ((partialRho ωr p ^ 2 + partialZ ωr p ^ 2) + (partialRho ωb p ^ 2 + partialZ ωb p ^ 2) +
          2 * ((partialRho ωr p * partialRho ωm p + partialZ ωr p * partialZ ωm p) +
            (partialRho ωr p * partialRho ωp p + partialZ ωr p * partialZ ωp p) +
            (partialRho ωr p * partialRho ωb p + partialZ ωr p * partialZ ωb p) +
            (partialRho ωm p * partialRho ωp p + partialZ ωm p * partialZ ωp p) +
            (partialRho ωb p * partialRho ωm p + partialZ ωb p * partialZ ωm p) +
            (partialRho ωb p * partialRho ωp p + partialZ ωb p * partialZ ωp p))) := by
    rw [← h1, ← h2]
    ring
  rw [hsplit]
  ring

/-- Exact parabolic flow decomposition for `ω` (Eq. (45), `:590-603`). -/
theorem pfRhsOmega_decomp {σm σp σr σb ωm ωp ωr ωb : ℝ × ℝ → ℝ}
    (hσm : ContDiffOn ℝ 2 σm meridionalHalfPlane) (hσp : ContDiffOn ℝ 2 σp meridionalHalfPlane)
    (hσr : ContDiffOn ℝ 2 σr meridionalHalfPlane) (hσb : ContDiffOn ℝ 2 σb meridionalHalfPlane)
    (hωm : ContDiffOn ℝ 2 ωm meridionalHalfPlane) (hωp : ContDiffOn ℝ 2 ωp meridionalHalfPlane)
    (hωr : ContDiffOn ℝ 2 ωr meridionalHalfPlane) (hωb : ContDiffOn ℝ 2 ωb meridionalHalfPlane)
    (hree_m : IsReducedEinsteinOn σm ωm meridionalHalfPlane)
    (hree_p : IsReducedEinsteinOn σp ωp meridionalHalfPlane)
    {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    pfRhsOmega (fun q ↦ σm q + σp q + σr q + σb q)
        (fun q ↦ ωm q + ωp q + ωr q + ωb q) p =
      barOmegaRhs σm σp σr σb ωm ωp ωr ωb p := by
  rw [isReducedEinsteinOn_def] at hree_m hree_p
  rw [pfRhsOmega_def, axisymmetricLaplacian_sum4 hωm hωp hωr hωb hp, planarInner_def,
    partialRho_sum4 (hωm.of_le (by norm_num)) (hωp.of_le (by norm_num))
      (hωr.of_le (by norm_num)) (hωb.of_le (by norm_num)) hp,
    partialZ_sum4 (hωm.of_le (by norm_num)) (hωp.of_le (by norm_num))
      (hωr.of_le (by norm_num)) (hωb.of_le (by norm_num)) hp,
    partialRho_sum4 (hσm.of_le (by norm_num)) (hσp.of_le (by norm_num))
      (hσr.of_le (by norm_num)) (hσb.of_le (by norm_num)) hp,
    partialZ_sum4 (hσm.of_le (by norm_num)) (hσp.of_le (by norm_num))
      (hσr.of_le (by norm_num)) (hσb.of_le (by norm_num)) hp,
    barOmegaRhs_def]
  have hm := (hree_m p hp).2
  have hp1 := (hree_p p hp).2
  rw [isREE2At_def] at hm hp1
  rw [hm, hp1]
  simp only [planarInner_def]
  ring

/-- **Erratum witness for Eq. (44) (`:577-578`)**: on the globally smooth Ehlers-type
reduced-Einstein solution `σ_m(ρ, z) = -log(1 + 4 ρ⁴)`, `ω_m(ρ, z) = 2 ρ⁴ / (1 + 4 ρ⁴)`
together with `(σ_p, ω_p) = (0, 0)`, `σ_r = ω_r = ω_b = 0`, and `σ_b = 1`, all standing hypotheses
of `pfRhsSigma_decomp` hold on `meridionalHalfPlane`, while `barSigmaRhsLiteral` (using
`|∂ω_-|` instead of `|∂ω_-|²`) disagrees with `pfRhsSigma` at `(1, 0)`. -/
theorem literal_bar_sigma_eq_missing_square :
    let σm : ℝ × ℝ → ℝ := fun p ↦ -Real.log (1 + 4 * p.1 ^ 4)
    let ωm : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 ^ 4 / (1 + 4 * p.1 ^ 4)
    let z0 : ℝ × ℝ → ℝ := fun _ ↦ 0
    let σb : ℝ × ℝ → ℝ := fun _ ↦ 1
    ContDiffOn ℝ 2 σm meridionalHalfPlane ∧
    ContDiffOn ℝ 2 ωm meridionalHalfPlane ∧
    IsReducedEinsteinOn σm ωm meridionalHalfPlane ∧
    IsReducedEinsteinOn z0 z0 meridionalHalfPlane ∧
    pfRhsSigma (fun q ↦ σm q + z0 q + z0 q + σb q) (fun q ↦ ωm q + z0 q + z0 q + z0 q) (1, 0) =
      barSigmaRhsRepaired σm z0 z0 σb ωm z0 z0 z0 (1, 0) ∧
    pfRhsSigma (fun q ↦ σm q + z0 q + z0 q + σb q) (fun q ↦ ωm q + z0 q + z0 q + z0 q) (1, 0) ≠
      barSigmaRhsLiteral σm z0 z0 σb ωm z0 z0 z0 (1, 0) := by
  dsimp only
  let σm : ℝ × ℝ → ℝ := fun p ↦ -Real.log (1 + 4 * p.1 ^ 4)
  let ωm : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 ^ 4 / (1 + 4 * p.1 ^ 4)
  let z0 : ℝ × ℝ → ℝ := fun _ ↦ 0
  let σb : ℝ × ℝ → ℝ := fun _ ↦ 1
  have hu_pos : ∀ p : ℝ × ℝ, 0 < 1 + 4 * p.1 ^ 4 := fun _ ↦ by positivity
  have hu_cd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ 1 + 4 * p.1 ^ 4) meridionalHalfPlane :=
    contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_fst.pow 4))
  have hσm_cd : ContDiffOn ℝ 2 σm meridionalHalfPlane :=
    (hu_cd.log fun p _ ↦ (hu_pos p).ne').neg
  have hωm_cd : ContDiffOn ℝ 2 ωm meridionalHalfPlane :=
    (contDiffOn_const.mul (contDiffOn_fst.pow 4)).div hu_cd fun p _ ↦ (hu_pos p).ne'
  have hree_m : IsReducedEinsteinOn σm ωm meridionalHalfPlane := by
    rw [isReducedEinsteinOn_def]
    intro p hp
    have hp0 : (0 : ℝ) < p.1 := hp
    have hu0 : 0 < 1 + 4 * p.1 ^ 4 := hu_pos p
    have hd_u : ∀ r : ℝ, HasDerivAt (fun x : ℝ ↦ 1 + 4 * x ^ 4) (16 * r ^ 3) r := fun r ↦
      ((hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_pow 4 r).const_mul 4)).congr_deriv (by ring)
    have hσρ_eq : partialRho σm = fun q ↦ -(16 * q.1 ^ 3) / (1 + 4 * q.1 ^ 4) := funext fun q ↦ by
      rw [partialRho_def]
      exact (((hd_u q.1).log (hu_pos q).ne').neg.congr_deriv (by ring)).deriv
    have hωρ_eq : partialRho ωm = fun q ↦ 8 * q.1 ^ 3 / (1 + 4 * q.1 ^ 4) ^ 2 := funext fun q ↦ by
      rw [partialRho_def]
      have hn : HasDerivAt (fun r : ℝ ↦ 2 * r ^ 4) (8 * q.1 ^ 3) q.1 :=
        ((hasDerivAt_pow 4 q.1).const_mul 2).congr_deriv (by ring)
      exact ((hn.div (hd_u q.1) (hu_pos q).ne').congr_deriv (by ring)).deriv
    have hσz : partialZ σm = fun _ ↦ 0 := funext fun _ ↦ by rw [partialZ_def]; simp [σm]
    have hωz : partialZ ωm = fun _ ↦ 0 := funext fun _ ↦ by rw [partialZ_def]; simp [ωm]
    have hσρρ : partialRho (partialRho σm) p =
        (-48 * p.1 ^ 2 + 64 * p.1 ^ 6) / (1 + 4 * p.1 ^ 4) ^ 2 := by
      rw [hσρ_eq, partialRho_def]
      have hn : HasDerivAt (fun r : ℝ ↦ -(16 * r ^ 3)) (-48 * p.1 ^ 2) p.1 :=
        (((hasDerivAt_pow 3 p.1).const_mul 16).neg).congr_deriv (by ring)
      exact ((hn.div (hd_u p.1) hu0.ne').congr_deriv (by ring)).deriv
    have hωρρ : partialRho (partialRho ωm) p =
        (24 * p.1 ^ 2 - 160 * p.1 ^ 6) / (1 + 4 * p.1 ^ 4) ^ 3 := by
      rw [hωρ_eq, partialRho_def]
      have hn : HasDerivAt (fun r : ℝ ↦ 8 * r ^ 3) (24 * p.1 ^ 2) p.1 :=
        ((hasDerivAt_pow 3 p.1).const_mul 8).congr_deriv (by ring)
      have hd0 : HasDerivAt (fun r : ℝ ↦ (1 + 4 * r ^ 4) ^ 2)
          (32 * p.1 ^ 3 * (1 + 4 * p.1 ^ 4)) p.1 :=
        ((hd_u p.1).pow 2).congr_deriv (by ring)
      exact ((hn.div hd0 (pow_ne_zero 2 hu0.ne')).congr_deriv
        (by field_simp [hu0.ne']; ring)).deriv
    have hσzz : partialZ (partialZ σm) p = 0 := by rw [hσz, partialZ_def]; simp
    have hωzz : partialZ (partialZ ωm) p = 0 := by rw [hωz, partialZ_def]; simp
    have hexp : Real.exp (-2 * σm p) = (1 + 4 * p.1 ^ 4) ^ 2 := by
      dsimp [σm]
      rw [show -2 * -Real.log (1 + 4 * p.1 ^ 4) = Real.log ((1 + 4 * p.1 ^ 4) ^ 2) by
        rw [Real.log_pow]; ring, Real.exp_log (pow_pos hu0 2)]
    refine ⟨?_, ?_⟩
    · rw [isREE1At_def, axisymmetricLaplacian_def, hσρρ, hσzz, hσρ_eq, hωρ_eq, hωz]
      dsimp only; rw [hexp]; field_simp [hp0.ne', hu0.ne']; ring
    · rw [isREE2At_def, axisymmetricLaplacian_def, hωρρ, hωzz, hωρ_eq, hωz, hσρ_eq, hσz]
      dsimp only; field_simp [hp0.ne', hu0.ne']; ring
  have hree_z : IsReducedEinsteinOn z0 z0 meridionalHalfPlane := by
    have hp0 : partialRho z0 = fun _ ↦ 0 := funext fun _ ↦ by rw [partialRho_def]; simp [z0]
    have hz0 : partialZ z0 = fun _ ↦ 0 := funext fun _ ↦ by rw [partialZ_def]; simp [z0]
    have hp00 : partialRho (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
      funext fun _ ↦ by rw [partialRho_def]; simp
    have hz00 : partialZ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
      funext fun _ ↦ by rw [partialZ_def]; simp
    rw [isReducedEinsteinOn_def]
    intro _ _
    refine ⟨?_, ?_⟩
    · rw [isREE1At_def, axisymmetricLaplacian_def, hp0, hz0, hp00, hz00]; simp
    · rw [isREE2At_def, axisymmetricLaplacian_def, hp0, hz0, hp00, hz00]; simp
  have hdecomp := pfRhsSigma_decomp hσm_cd (contDiffOn_const : ContDiffOn ℝ 2 z0 _)
    (contDiffOn_const : ContDiffOn ℝ 2 z0 _) (contDiffOn_const : ContDiffOn ℝ 2 σb _)
    hωm_cd (contDiffOn_const : ContDiffOn ℝ 2 z0 _) (contDiffOn_const : ContDiffOn ℝ 2 z0 _)
    (contDiffOn_const : ContDiffOn ℝ 2 z0 _) hree_m hree_z (p := (1, 0)) (by simp)
  refine ⟨hσm_cd, hωm_cd, hree_m, hree_z, hdecomp, ?_⟩
  rw [hdecomp, barSigmaRhs_repaired_def, barSigmaRhs_literal_def]
  have hωρ_at : partialRho ωm (1, 0) = 8 / 25 := by
    rw [partialRho_def]
    change deriv ((fun r : ℝ ↦ 2 * r ^ 4) / fun r : ℝ ↦ 1 + 4 * r ^ 4) 1 = 8 / 25
    have hn : HasDerivAt (fun r : ℝ ↦ 2 * r ^ 4) 8 1 :=
      ((hasDerivAt_pow 4 (1 : ℝ)).const_mul 2).congr_deriv (by norm_num)
    have hd0 : HasDerivAt (fun r : ℝ ↦ 1 + 4 * r ^ 4) 16 1 :=
      ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).add
        ((hasDerivAt_pow 4 (1 : ℝ)).const_mul 4)).congr_deriv (by norm_num)
    rw [(hn.div hd0 (by norm_num)).deriv]
    norm_num
  have hωz_at : partialZ ωm (1, 0) = 0 := by rw [partialZ_def]; simp [ωm]
  have hg : planarGradSq ωm (1, 0) = 64 / 625 := by
    rw [planarGradSq_def, hωρ_at, hωz_at]; norm_num
  have hsqrt : Real.sqrt (64 / 625 : ℝ) = 8 / 25 := by
    rw [show (64 / 625 : ℝ) = (8 / 25) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hz_grad : ∀ f : ℝ × ℝ → ℝ, (∀ q, f q = 0) → planarGradSq f (1, 0) = 0 := fun f hf ↦ by
    have hpr : partialRho f (1, 0) = 0 := by rw [partialRho_def]; simp [hf]
    have hpz : partialZ f (1, 0) = 0 := by rw [partialZ_def]; simp [hf]
    rw [planarGradSq_def, hpr, hpz]; simp
  have hz_inner_l : ∀ f g : ℝ × ℝ → ℝ, (∀ q, f q = 0) → planarInner f g (1, 0) = 0 :=
    fun f g hf ↦ by
      have hpr : partialRho f (1, 0) = 0 := by rw [partialRho_def]; simp [hf]
      have hpz : partialZ f (1, 0) = 0 := by rw [partialZ_def]; simp [hf]
      rw [planarInner_def, hpr, hpz]; simp
  have hz_inner_r : ∀ f g : ℝ × ℝ → ℝ, (∀ q, g q = 0) → planarInner f g (1, 0) = 0 :=
    fun f g hg' ↦ by
      have hpr : partialRho g (1, 0) = 0 := by rw [partialRho_def]; simp [hg']
      have hpz : partialZ g (1, 0) = 0 := by rw [partialZ_def]; simp [hg']
      rw [planarInner_def, hpr, hpz]; simp
  have hexp_m : Real.exp (-2 * σm (1, 0)) = 25 := by
    dsimp [σm]
    rw [show (1 + 4 * (1 : ℝ) ^ 4) = 5 by norm_num,
      show -2 * -Real.log 5 = Real.log (5 ^ 2) by rw [Real.log_pow]; ring,
      Real.exp_log (by norm_num)]
    norm_num
  intro h_eq
  dsimp only at h_eq
  rw [hg, hz_grad _ (fun _ ↦ rfl), hsqrt, hexp_m] at h_eq
  simp only [hz_inner_l _ _ (fun _ ↦ rfl), hz_inner_r _ _ (fun _ ↦ rfl),
    Real.sqrt_zero, one_pow, div_one, mul_zero, zero_mul, add_zero] at h_eq
  have hexp2 : Real.exp (-2 : ℝ) - 1 ≠ 0 := by
    intro h0
    have h1 : Real.exp (-2 : ℝ) = 1 := by linarith
    have := Real.exp_injective (h1.trans Real.exp_zero.symm)
    norm_num at this
  have hdiff : (25 : ℝ) * (64 / 625) * (Real.exp (-2) - 1) =
      25 * (8 / 25) * (Real.exp (-2) - 1) := by linarith
  have := mul_right_cancel₀ hexp2 hdiff
  norm_num at this

end ParabolicFlow

/-! ### 4. Chebyshev-`ρ` and Uniform-`z` Spectral/Collocation Grid -/

section GridDiscretization

/-- Chebyshev radial collocation grid Eq. (46) (`:617`):
`ρ_i = (1 / 2) * ρ_max * (1 - cos (π * i / N_ρ))`. -/
def chebRho (N_rho : ℕ) (rhomax : ℝ) (i : ℕ) : ℝ :=
  (1 / 2 : ℝ) * rhomax * (1 - Real.cos (Real.pi / (N_rho : ℝ) * (i : ℝ)))

theorem chebRho_def (N_rho : ℕ) (rhomax : ℝ) (i : ℕ) :
    chebRho N_rho rhomax i =
      (1 / 2 : ℝ) * rhomax * (1 - Real.cos (Real.pi / (N_rho : ℝ) * (i : ℝ))) := by rfl

/-- Uniform axial collocation grid Eq. (46) (`:619`):
`z_j = -L / 2 + (L / N_z) * (j + 1 / 2)`. -/
def unifZ (N_z : ℕ) (L : ℝ) (j : ℕ) : ℝ :=
  -L / 2 + (L / (N_z : ℝ)) * ((j : ℝ) + 1 / 2)

theorem unifZ_def (N_z : ℕ) (L : ℝ) (j : ℕ) :
    unifZ N_z L j = -L / 2 + (L / (N_z : ℝ)) * ((j : ℝ) + 1 / 2) := by rfl

theorem chebRho_zero (N_rho : ℕ) (rhomax : ℝ) :
    chebRho N_rho rhomax 0 = 0 := by
  simp [chebRho_def]

theorem chebRho_last {N_rho : ℕ} (hN : N_rho ≠ 0) (rhomax : ℝ) :
    chebRho N_rho rhomax N_rho = rhomax := by
  have hNr : (N_rho : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [chebRho_def, div_mul_cancel₀ _ hNr, Real.cos_pi]; ring

theorem chebRho_mem_Icc (N_rho : ℕ) {rhomax : ℝ} (hmax : 0 ≤ rhomax) (i : ℕ) :
    chebRho N_rho rhomax i ∈ Icc 0 rhomax := by
  rw [chebRho_def, mem_Icc]
  have h1 := Real.neg_one_le_cos (Real.pi / (N_rho : ℝ) * (i : ℝ))
  have h2 := Real.cos_le_one (Real.pi / (N_rho : ℝ) * (i : ℝ))
  exact ⟨by nlinarith, by nlinarith⟩

theorem chebRho_strictMono {N_rho : ℕ} {rhomax : ℝ} (hmax : 0 < rhomax) {i j : ℕ}
    (hij : i < j) (hj : j ≤ N_rho) :
    chebRho N_rho rhomax i < chebRho N_rho rhomax j := by
  have hN : (0 : ℝ) < N_rho := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i) (hij.trans_le hj))
  have hti0 : 0 ≤ Real.pi / (N_rho : ℝ) * (i : ℝ) := by positivity
  have htj_pi : Real.pi / (N_rho : ℝ) * (j : ℝ) ≤ Real.pi := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hN]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) Real.pi_pos.le
  have htij : Real.pi / (N_rho : ℝ) * (i : ℝ) < Real.pi / (N_rho : ℝ) * (j : ℝ) :=
    mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) (div_pos Real.pi_pos hN)
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi hti0 htj_pi htij
  rw [chebRho_def, chebRho_def]; nlinarith

theorem unifZ_strictMono {N_z : ℕ} {L : ℝ} (hL : 0 < L) (hN : N_z ≠ 0) :
    StrictMono (unifZ N_z L) := fun _ _ hij ↦ by
  have hNpos : (0 : ℝ) < N_z := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [unifZ_def, unifZ_def]
  gcongr

/-- For even `N_z`, no axial grid point lies on `{z = 0}` (`:635`). -/
theorem unifZ_ne_zero_of_even {N_z : ℕ} {L : ℝ} (hL : 0 < L) (hN : N_z ≠ 0)
    (heven : Even N_z) (j : ℕ) :
    unifZ N_z L j ≠ 0 := by
  rw [unifZ_def]
  intro heq
  have hNr : (N_z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : (L / (N_z : ℝ)) * ((j : ℝ) + 1 / 2) = L / 2 := by linarith
  have h2 : (2 * (j : ℝ) + 1) = (N_z : ℝ) := by
    have hdiv := mul_left_cancel₀ hL.ne' (by
      calc L * ((2 * (j : ℝ) + 1) / (2 * (N_z : ℝ))) = (L / (N_z : ℝ)) * ((j : ℝ) + 1 / 2) := by
            field_simp [hNr]
        _ = L / 2 := h1
        _ = L * (1 / 2) := by ring)
    field_simp [hNr] at hdiv
    linarith
  have hnat : 2 * j + 1 = N_z := by exact_mod_cast h2
  obtain ⟨k, hk⟩ := heven
  omega

theorem unifZ_mem_Ioo {N_z : ℕ} {L : ℝ} (hL : 0 < L) {j : ℕ} (hj : j < N_z) :
    unifZ N_z L j ∈ Ioo (-L / 2) (L / 2) := by
  have hN : (0 : ℝ) < N_z := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le j) hj)
  have hj1 : (j : ℝ) + 1 ≤ N_z := by exact_mod_cast hj
  rw [unifZ_def, mem_Ioo]
  have hpos : 0 < (L / (N_z : ℝ)) * ((j : ℝ) + 1 / 2) := by positivity
  have hlt : (L / (N_z : ℝ)) * ((j : ℝ) + 1 / 2) < L := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hN]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  exact ⟨by linarith, by linarith⟩

/-- Horizon coordinate length relation `2 m = (N_h / N_z) * L` (`:632`) and grid-midpoint formula.
-/
theorem horizon_length_grid_eq {q r : ℕ} {L m : ℝ} (hq : 0 < q)
    (h2m : 2 * m = ((2 * r : ℕ) : ℝ) / ((4 * q : ℕ) : ℝ) * L) :
    m = ((r : ℝ) / (4 * (q : ℝ))) * L := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  push_cast at h2m
  field_simp [hq0] at h2m ⊢
  linarith

/-- All four poles `-L/4 - m`, `-L/4 + m`, `L/4 - m`, `L/4 + m` sit at exact midpoints
`(z_j + z_{j+1}) / 2` of consecutive axial grid points `j < N_z - 1` when `N_z = 4 * q` and
`N_h = 2 * r` with `0 < r < q` (`:637-639`). -/
theorem poles_midpoint_of_grid {N_z N_h q r : ℕ} {L m : ℝ}
    (hq : 0 < q) (hr0 : 0 < r) (hrq : r < q)
    (hNz : N_z = 4 * q) (hNh : N_h = 2 * r)
    (h2m : 2 * m = ((N_h : ℝ) / (N_z : ℝ)) * L) :
    (∃ j < N_z - 1, -L / 4 - m = (unifZ N_z L j + unifZ N_z L (j + 1)) / 2) ∧
    (∃ j < N_z - 1, -L / 4 + m = (unifZ N_z L j + unifZ N_z L (j + 1)) / 2) ∧
    (∃ j < N_z - 1, L / 4 - m = (unifZ N_z L j + unifZ N_z L (j + 1)) / 2) ∧
    (∃ j < N_z - 1, L / 4 + m = (unifZ N_z L j + unifZ N_z L (j + 1)) / 2) := by
  subst hNz hNh
  have hm := horizon_length_grid_eq hq h2m
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hmid : ∀ j : ℕ, (unifZ (4 * q) L j + unifZ (4 * q) L (j + 1)) / 2 =
      -L / 2 + (L / (4 * (q : ℝ))) * ((j : ℝ) + 1) := fun j ↦ by
    rw [unifZ_def, unifZ_def]; push_cast; ring
  refine ⟨⟨q - r - 1, by omega, ?_⟩, ⟨q + r - 1, by omega, ?_⟩,
    ⟨3 * q - r - 1, by omega, ?_⟩, ⟨3 * q + r - 1, by omega, ?_⟩⟩
  · rw [hmid, hm, show ((q - r - 1 : ℕ) : ℝ) + 1 = (q : ℝ) - (r : ℝ) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hrq.le, Nat.cast_one]; ring]
    field_simp [hq0]; ring
  · rw [hmid, hm, show ((q + r - 1 : ℕ) : ℝ) + 1 = (q : ℝ) + (r : ℝ) by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring]
    field_simp [hq0]; ring
  · rw [hmid, hm, show ((3 * q - r - 1 : ℕ) : ℝ) + 1 = 3 * (q : ℝ) - (r : ℝ) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one]; ring]
    field_simp [hq0]; ring
  · rw [hmid, hm, show ((3 * q + r - 1 : ℕ) : ℝ) + 1 = 3 * (q : ℝ) + (r : ℝ) by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring]
    field_simp [hq0]; ring

end GridDiscretization

end Papers.arxiv_2602_22501

end

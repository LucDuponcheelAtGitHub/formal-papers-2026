module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan J. Segura, "A Conservative Log-Size
   Master Equation for Fragmentation PBEs: Jump Transport, Drift--Diffusion Asymptotics, and PSD
   Inference", arXiv:2601.06638 (v2), https://arxiv.org/abs/2601.06638. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.StationaryFokkerPlanck
public import Papers.arxiv_2601_06638.DiffusionAsymptotics

/-!
# Detailed-Balance Spectral Reduction and Open Steady-State Flux Caveat

This module formalizes Section 7 (, Eqs. (17)–(20)) and Appendix B of Juan J. Segura, *"A
Conservative Log-Size Master Equation for
Fragmentation PBEs: Jump Transport, Drift--Diffusion Asymptotics, and PSD Inference"*
(`arXiv:2601.06638v2`).

## Main declarations

- `Papers.arxiv_2601_06638.similarityTransform`,
  `Papers.arxiv_2601_06638.posSimilarityTransform`, and
  `Papers.arxiv_2601_06638.imagTimeSchrodingerOp`: detailed-balance similarity transformations
  `p(\xi) = \mathrm{e}^{\mp\Phi(\xi)} \psi(\xi)` and the imaginary-time Schrödinger operator
  `D(\xi) \partial_{\xi\xi}\psi(\xi) - U_{\mathrm{eff}}(\xi)\psi(\xi)`.
- `Papers.arxiv_2601_06638.detailedBalanceEffectivePotential` and
  `Papers.arxiv_2601_06638.variableDiffusivityEffectivePotential`: effective Schrödinger
  potentials for constant and spatially varying diffusivity `D(\xi)`.
- `Papers.arxiv_2601_06638.fokkerPlanckCurrent`,
  `Papers.arxiv_2601_06638.fokkerPlanckCurrent_eq_sub_deriv`, and
  `Papers.arxiv_2601_06638.fokkerPlanckOp_eq_neg_deriv_current`: Fokker--Planck probability
  current `J(\xi) = A(\xi)p(\xi) - \partial_\xi(D(\xi)p(\xi))` and conservative divergence
  identity `L_{\mathrm{FP}} p = -\partial_\xi J`.
- `Papers.arxiv_2601_06638.literal_eq17_eq18_retains_first_deriv_counterexample` and
  `Papers.arxiv_2601_06638.variable_diffusivity_omit_deriv_D_counterexample`: counterexamples
  establishing both the sign requirement `A(\xi) = -2 D_0 \Phi'(\xi)` (for
  `p = \mathrm{e}^{-\Phi}\psi`) and the variable-diffusivity drift correction `+2 D'(\xi)`.
- `Papers.arxiv_2601_06638.fokkerPlanckOp_variableD_similarityTransform_eq_imagTimeSchrodingerOp`,
  `Papers.arxiv_2601_06638.fokkerPlanckOp_similarityTransform_eq_imagTimeSchrodingerOp`,
  `Papers.arxiv_2601_06638.fokkerPlanckOp_posSimilarityTransform_eq_imagTimeSchrodingerOp`, and
  `fokkerPlanckOp_halfPotential_similarityTransform_eq_imagTimeSchrodingerOp`:
  exact detailed-balance reductions of the Fokker--Planck operator to imaginary-time
  Schrödinger form (including the half-potential normalization `A(\xi) = -D_0 \Psi'(\xi)` with
  `p(\xi) = \mathrm{e}^{-\Psi(\xi)/2}\psi(\xi)`).
- `Papers.arxiv_2601_06638.imagTimeSchrodingerOp_exp_neg_eq_zero`,
  `Papers.arxiv_2601_06638.stationaryDensity_eq_groundState_sq`,
  `Papers.arxiv_2601_06638.fokkerPlanckCurrent_groundState_sq_eq_zero`,
  `Papers.arxiv_2601_06638.fokkerPlanckCurrent_variableD_stationary_eq_zero`,
  `Papers.arxiv_2601_06638.fokkerPlanckOp_variableD_zeroCurrent_similarity`,
  `Papers.arxiv_2601_06638.imagTimeSchrodingerOp_halfPotential_groundState_eq_zero`,
  `Papers.arxiv_2601_06638.stationaryDensity_halfPotential_eq_groundState_sq`, and
  `Papers.arxiv_2601_06638.fokkerPlanckCurrent_halfPotential_stationary_eq_zero`: zero-energy
  ground states `\phi_0(\xi) = \mathrm{e}^{-\Phi(\xi)}` (with
  `p_{\mathrm{ss}}(\xi) = \phi_0(\xi)^2 = \mathrm{e}^{-2\Phi(\xi)}`) and half-potential
  `\phi_0(\xi) = \mathrm{e}^{-\Psi(\xi)/2}` (with
  `p_{\mathrm{ss}}(\xi) = \phi_0(\xi)^2 = \mathrm{e}^{-\Psi(\xi)}`), plus the unified
  variable-diffusivity zero-current similarity reduction.
- `Papers.arxiv_2601_06638.detailedBalance_gaussian_witness` and
  `Papers.arxiv_2601_06638.integrable_detailedBalance_gaussian_stationary`: harmonic-oscillator
  detailed-balance witness and explicit `L^1`-normalizability of `p_{\mathrm{ss}}`.
- `Papers.arxiv_2601_06638.open_steadyState_nonzero_flux_stationary_not_detailedBalance`,
  `Papers.arxiv_2601_06638.open_steadyState_nonzero_flux_witness`, and
  `Papers.arxiv_2601_06638.fokkerPlanckOp_not_selfAdjoint_constDrift_witness`: Appendix B
  non-self-adjoint caveat for open steady states carrying constant nonzero size-space flux.

## Source correspondence

- Section 7 (, compiled `.tex` lines 286–313,
  Eqs. `\eqref{eq:DB}`–`\eqref{eq:ss-square}`)
- Appendix B (, compiled `.tex` lines 483–486)

## Formalization notes

In Section 7 (, lines 289–311), combining Eq. `\eqref{eq:DB}`
`A(\xi) = 2 D(\xi) \Phi'(\xi)` with Eq. `\eqref{eq:sim}`
`p(\xi, t) = \mathrm{e}^{-\Phi(\xi)}\psi(\xi, t)` inside Eq. `\eqref{eq:FP}` leaves an
uncancelled first-derivative term `-4 D_0 \Phi'(\xi)\partial_\xi\psi` (plus
`-2 D'(\xi)\partial_\xi\psi` when `D` varies with `\xi`), and Eq. `\eqref{eq:ss-square}` writes
`p_{\mathrm{ss}}(\xi) \propto \mathrm{e}^{-\Phi(\xi)} = \phi_0(\xi)^2` instead of
`p_{\mathrm{ss}}(\xi) = \mathrm{e}^{-2\Phi(\xi)} = \phi_0(\xi)^2` for
`\phi_0(\xi) = \mathrm{e}^{-\Phi(\xi)}`. Eliminating `\partial_\xi\psi` requires
`A(\xi) = 2 D'(\xi) - 2 D(\xi) \Phi'(\xi)` with `p = \mathrm{e}^{-\Phi}\psi` (specializing to
`A(\xi) = -2 D_0 \Phi'(\xi)` for constant `D(\xi) = D_0`), `p = \mathrm{e}^{+\Phi}\psi` with
`A(\xi) = +2 D_0 \Phi'(\xi)`, or the half-potential normalization `A(\xi) = -D_0 \Psi'(\xi)` with
`p = \mathrm{e}^{-\Psi/2}\psi` (which gives `\phi_0(\xi) = \mathrm{e}^{-\Psi(\xi)/2}` and
`p_{\mathrm{ss}}(\xi) = \phi_0(\xi)^2 = \mathrm{e}^{-\Psi(\xi)}`).
See `Papers/arxiv_2601_06638/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2601_06638

open MeasureTheory Set

/-! ### Section 7: Similarity transforms, potentials, and current -/

/-- Similarity transformation `p(\xi) = \mathrm{e}^{-\Phi(\xi)} \psi(\xi)` mapping a Fokker--Planck
density `p` to a symmetrized wave function `\psi`. -/
noncomputable def similarityTransform (Φ ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  Real.exp (-Φ ξ) * ψ ξ

theorem similarityTransform_def (Φ ψ : ℝ → ℝ) :
    similarityTransform Φ ψ = fun ξ ↦ Real.exp (-Φ ξ) * ψ ξ := by rfl

@[simp, grind =]
theorem similarityTransform_apply (Φ ψ : ℝ → ℝ) (ξ : ℝ) :
    similarityTransform Φ ψ ξ = Real.exp (-Φ ξ) * ψ ξ := by rfl

/-- Positive-exponent similarity transformation `p(\xi) = \mathrm{e}^{\Phi(\xi)} \psi(\xi)`
paired with the drift convention `A(\xi) = +2 D_0 \Phi'(\xi)`. -/
noncomputable def posSimilarityTransform (Φ ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  Real.exp (Φ ξ) * ψ ξ

theorem posSimilarityTransform_def (Φ ψ : ℝ → ℝ) :
    posSimilarityTransform Φ ψ = fun ξ ↦ Real.exp (Φ ξ) * ψ ξ := by rfl

@[simp, grind =]
theorem posSimilarityTransform_apply (Φ ψ : ℝ → ℝ) (ξ : ℝ) :
    posSimilarityTransform Φ ψ ξ = Real.exp (Φ ξ) * ψ ξ := by rfl

/-- Imaginary-time Schrödinger operator
`D(\xi) \partial_{\xi\xi}\psi(\xi) - U_{\mathrm{eff}}(\xi) \psi(\xi)`. -/
noncomputable def imagTimeSchrodingerOp (D U_eff ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  D ξ * deriv (deriv ψ) ξ - U_eff ξ * ψ ξ

theorem imagTimeSchrodingerOp_def (D U_eff ψ : ℝ → ℝ) :
    imagTimeSchrodingerOp D U_eff ψ =
      fun ξ ↦ D ξ * deriv (deriv ψ) ξ - U_eff ξ * ψ ξ := by rfl

@[simp, grind =]
theorem imagTimeSchrodingerOp_apply (D U_eff ψ : ℝ → ℝ) (ξ : ℝ) :
    imagTimeSchrodingerOp D U_eff ψ ξ =
      D ξ * deriv (deriv ψ) ξ - U_eff ξ * ψ ξ := by rfl

/-- Effective potential `U_{\mathrm{eff}}(\xi) = D_0 ((\Phi'(\xi))^2 - \Phi''(\xi))` induced by
the detailed-balance similarity transform `p = \mathrm{e}^{-\Phi} \psi` under constant diffusivity
`D(\xi) = D_0` and drift `A(\xi) = -2 D_0 \Phi'(\xi)`. -/
noncomputable def detailedBalanceEffectivePotential (D₀ : ℝ) (Φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  D₀ * ((deriv Φ ξ) ^ 2 - deriv (deriv Φ) ξ)

theorem detailedBalanceEffectivePotential_def (D₀ : ℝ) (Φ : ℝ → ℝ) :
    detailedBalanceEffectivePotential D₀ Φ =
      fun ξ ↦ D₀ * ((deriv Φ ξ) ^ 2 - deriv (deriv Φ) ξ) := by rfl

@[simp, grind =]
theorem detailedBalanceEffectivePotential_apply (D₀ : ℝ) (Φ : ℝ → ℝ) (ξ : ℝ) :
    detailedBalanceEffectivePotential D₀ Φ ξ =
      D₀ * ((deriv Φ ξ) ^ 2 - deriv (deriv Φ) ξ) := by rfl

/-- Effective potential
`U_{\mathrm{eff}}(\xi) = D(\xi)((\Phi'(\xi))^2 - \Phi''(\xi)) - 2 D'(\xi)\Phi'(\xi) + D''(\xi)`
induced by `p = \mathrm{e}^{-\Phi}\psi` for spatially varying diffusivity `D(\xi)` under
`A(\xi) = 2 D'(\xi) - 2 D(\xi)\Phi'(\xi)`. -/
noncomputable def variableDiffusivityEffectivePotential (D Φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  D ξ * ((deriv Φ ξ) ^ 2 - deriv (deriv Φ) ξ) - 2 * deriv D ξ * deriv Φ ξ + deriv (deriv D) ξ

theorem variableDiffusivityEffectivePotential_def (D Φ : ℝ → ℝ) :
    variableDiffusivityEffectivePotential D Φ =
      fun ξ ↦
        D ξ * ((deriv Φ ξ) ^ 2 - deriv (deriv Φ) ξ) -
          2 * deriv D ξ * deriv Φ ξ + deriv (deriv D) ξ := by rfl

@[simp, grind =]
theorem variableDiffusivityEffectivePotential_apply (D Φ : ℝ → ℝ) (ξ : ℝ) :
    variableDiffusivityEffectivePotential D Φ ξ =
      D ξ * ((deriv Φ ξ) ^ 2 - deriv (deriv Φ) ξ) -
        2 * deriv D ξ * deriv Φ ξ + deriv (deriv D) ξ := by rfl

/-- Fokker--Planck probability current `J(\xi) = A(\xi) p(\xi) - \partial_\xi(D(\xi) p(\xi))`,
defined via the canonical one-dimensional probability current
`ProbabilityTheory.probabilityCurrent`. -/
noncomputable def fokkerPlanckCurrent (A D p : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ProbabilityTheory.probabilityCurrent A (fun η ↦ 2 * D η) p ξ

theorem fokkerPlanckCurrent_def (A D p : ℝ → ℝ) :
    fokkerPlanckCurrent A D p =
      ProbabilityTheory.probabilityCurrent A (fun η ↦ 2 * D η) p := by rfl

@[simp, grind =]
theorem fokkerPlanckCurrent_apply (A D p : ℝ → ℝ) (ξ : ℝ) :
    fokkerPlanckCurrent A D p ξ =
      ProbabilityTheory.probabilityCurrent A (fun η ↦ 2 * D η) p ξ := by rfl

/-- Explicit expansion `J(\xi) = A(\xi) p(\xi) - \partial_\xi(D(\xi) p(\xi))` of the
Fokker--Planck probability current. -/
theorem fokkerPlanckCurrent_eq_sub_deriv (A D p : ℝ → ℝ) (ξ : ℝ) :
    fokkerPlanckCurrent A D p ξ = A ξ * p ξ - deriv (fun η ↦ D η * p η) ξ := by
  rw [fokkerPlanckCurrent_apply, ProbabilityTheory.probabilityCurrent_apply]
  have hmul : (fun η ↦ (2 * D η) * p η) = fun η ↦ 2 * (D η * p η) := by
    ext η
    ring
  rw [hmul, deriv_const_mul_field 2]
  ring

/-- Conservative divergence identity `L_{\mathrm{FP}} p(\xi) = -\partial_\xi J(\xi)` when
`A p` and `\partial_\xi(D p)` are differentiable at `\xi`. -/
theorem fokkerPlanckOp_eq_neg_deriv_current {A D p : ℝ → ℝ} {ξ : ℝ}
    (hAp : DifferentiableAt ℝ (fun η ↦ A η * p η) ξ)
    (hDp : DifferentiableAt ℝ (fun η ↦ deriv (fun ζ ↦ D ζ * p ζ) η) ξ) :
    fokkerPlanckOp A D p ξ = -deriv (fokkerPlanckCurrent A D p) ξ := by
  simp only [fokkerPlanckOp_apply]
  have hcurr : fokkerPlanckCurrent A D p =
      fun η ↦ A η * p η - deriv (fun ζ ↦ D ζ * p ζ) η := by
    ext η
    exact fokkerPlanckCurrent_eq_sub_deriv A D p η
  rw [hcurr]
  have hd : HasDerivAt (fun η ↦ A η * p η - deriv (fun ζ ↦ D ζ * p ζ) η)
      (deriv (fun η ↦ A η * p η) ξ - deriv (deriv (fun ζ ↦ D ζ * p ζ)) ξ) ξ :=
    hAp.hasDerivAt.sub hDp.hasDerivAt
  rw [hd.deriv]
  ring

/-! ### Sign and variable-diffusivity counterexamples -/

/-- Counterexample showing that pairing `A(\xi) = +2 D(\xi)\Phi'(\xi)` with the negative-exponent
similarity transform `p(\xi) = \mathrm{e}^{-\Phi(\xi)}\psi(\xi)` retains an uncancelled
first-derivative term: for `D \equiv 1`, `\Phi(\xi) = \xi`, and `\psi(\xi) = \xi`, at `\xi = 0`
we have `L_{\mathrm{FP}}(\mathrm{e}^{-\Phi}\psi)(0) = -4` whereas
`\mathrm{e}^{-\Phi(0)}(D(0)\psi''(0) - U_{\mathrm{eff}}(0)\psi(0)) = 0` for every potential
`U_{\mathrm{eff}}`. -/
theorem literal_eq17_eq18_retains_first_deriv_counterexample (U_eff : ℝ → ℝ) :
    let D : ℝ → ℝ := fun _ ↦ 1
    let Φ : ℝ → ℝ := fun ξ ↦ ξ
    let A : ℝ → ℝ := fun ξ ↦ 2 * D ξ * deriv Φ ξ
    let ψ : ℝ → ℝ := fun ξ ↦ ξ
    fokkerPlanckOp A D (similarityTransform Φ ψ) 0 = -4 ∧
      Real.exp (-Φ 0) * imagTimeSchrodingerOp D U_eff ψ 0 = 0 ∧
      fokkerPlanckOp A D (similarityTransform Φ ψ) 0 ≠
        Real.exp (-Φ 0) * imagTimeSchrodingerOp D U_eff ψ 0 := by
  dsimp only
  have hderiv_id : deriv (fun ξ : ℝ ↦ ξ) = fun _ ↦ 1 := funext deriv_id
  have hA : (fun ξ : ℝ ↦ 2 * (1 : ℝ) * deriv (fun η : ℝ ↦ η) ξ) = fun _ ↦ 2 := by
    ext ξ; rw [hderiv_id]; ring
  have hsim : similarityTransform (fun ξ : ℝ ↦ ξ) (fun ξ : ℝ ↦ ξ) =
      fun ξ : ℝ ↦ Real.exp (-ξ) * ξ := by
    ext ξ; simp [similarityTransform_apply]
  have hd1 : ∀ ξ : ℝ,
      HasDerivAt (fun η : ℝ ↦ Real.exp (-η) * η) (Real.exp (-ξ) * (1 - ξ)) ξ := by
    intro ξ
    have h1 : HasDerivAt (fun η : ℝ ↦ Real.exp (-η) * η)
        (Real.exp (-ξ) * (-1) * ξ + Real.exp (-ξ) * 1) ξ :=
      ((hasDerivAt_neg ξ).exp).mul (hasDerivAt_id' ξ)
    convert h1 using 1
    ring
  have hderiv1 : deriv (fun η : ℝ ↦ Real.exp (-η) * η) =
      fun ξ : ℝ ↦ Real.exp (-ξ) * (1 - ξ) := funext fun ξ ↦ (hd1 ξ).deriv
  have hd2 : HasDerivAt (fun ξ : ℝ ↦ Real.exp (-ξ) * (1 - ξ)) (-2) 0 := by
    have h1 : HasDerivAt (fun η : ℝ ↦ Real.exp (-η)) (Real.exp (-0) * (-1)) 0 :=
      (hasDerivAt_neg 0).exp
    have h2 : HasDerivAt (fun η : ℝ ↦ 1 - η) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    convert h1.mul h2 using 1; simp; ring
  have hfp :
      fokkerPlanckOp (fun _ ↦ 2) (fun _ ↦ 1) (fun ξ : ℝ ↦ Real.exp (-ξ) * ξ) 0 = -4 := by
    simp only [fokkerPlanckOp_apply, one_mul]
    rw [deriv_const_mul_field 2, hderiv1, hd2.deriv]; simp; ring
  have himag :
      Real.exp (-(0 : ℝ)) * imagTimeSchrodingerOp (fun _ ↦ 1) U_eff (fun ξ : ℝ ↦ ξ) 0 = 0 := by
    simp [imagTimeSchrodingerOp_apply, hderiv_id]
  rw [hA, hsim]
  exact ⟨hfp, himag, by rw [hfp, himag]; norm_num⟩

/-- Counterexample showing that for spatially varying diffusivity `D(\xi) = \mathrm{e}^\xi`,
omitting the `2 D'(\xi)` term in `A(\xi) = 2 D'(\xi) - 2 D(\xi)\Phi'(\xi)` fails to eliminate
`\partial_\xi\psi`: with `\Phi \equiv 0`, `A(\xi) = -2 D(\xi)\Phi'(\xi) = 0`, and
`\psi(\xi) = \xi`, at `\xi = 0` we get `L_{\mathrm{FP}}(\mathrm{e}^{-\Phi}\psi)(0) = 2` while
`\mathrm{e}^{-\Phi(0)}(D(0)\psi''(0) - U_{\mathrm{eff}}(0)\psi(0)) = 0` for every potential
`U_{\mathrm{eff}}`. -/
theorem variable_diffusivity_omit_deriv_D_counterexample (U_eff : ℝ → ℝ) :
    let D : ℝ → ℝ := Real.exp
    let Φ : ℝ → ℝ := fun _ ↦ 0
    let A : ℝ → ℝ := fun ξ ↦ -2 * D ξ * deriv Φ ξ
    let ψ : ℝ → ℝ := fun ξ ↦ ξ
    fokkerPlanckOp A D (similarityTransform Φ ψ) 0 = 2 ∧
      Real.exp (-Φ 0) * imagTimeSchrodingerOp D U_eff ψ 0 = 0 ∧
      fokkerPlanckOp A D (similarityTransform Φ ψ) 0 ≠
        Real.exp (-Φ 0) * imagTimeSchrodingerOp D U_eff ψ 0 := by
  dsimp only
  have hderiv_id : deriv (fun ξ : ℝ ↦ ξ) = fun _ ↦ 1 := funext deriv_id
  have hderiv_zero : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
    funext fun ξ ↦ deriv_const ξ (0 : ℝ)
  have hA : (fun ξ : ℝ ↦ -2 * Real.exp ξ * deriv (fun _ : ℝ ↦ (0 : ℝ)) ξ) = fun _ ↦ 0 := by
    ext ξ; rw [hderiv_zero]; ring
  have hsim : similarityTransform (fun _ : ℝ ↦ (0 : ℝ)) (fun ξ : ℝ ↦ ξ) = fun ξ : ℝ ↦ ξ := by
    ext ξ; simp [similarityTransform_apply]
  have hd1 : ∀ ξ : ℝ,
      HasDerivAt (fun η : ℝ ↦ Real.exp η * η) (Real.exp ξ * (1 + ξ)) ξ := by
    intro ξ
    have h1 : HasDerivAt (fun η : ℝ ↦ Real.exp η * η)
        (Real.exp ξ * ξ + Real.exp ξ * 1) ξ :=
      (Real.hasDerivAt_exp ξ).mul (hasDerivAt_id' ξ)
    convert h1 using 1
    ring
  have hderiv1 : deriv (fun η : ℝ ↦ Real.exp η * η) =
      fun ξ : ℝ ↦ Real.exp ξ * (1 + ξ) := funext fun ξ ↦ (hd1 ξ).deriv
  have hd2 : HasDerivAt (fun ξ : ℝ ↦ Real.exp ξ * (1 + ξ)) 2 0 := by
    have h2 : HasDerivAt (fun η : ℝ ↦ 1 + η) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    convert (Real.hasDerivAt_exp 0).mul h2 using 1; simp; ring
  have hfp :
      fokkerPlanckOp (fun _ ↦ 0) Real.exp (fun ξ : ℝ ↦ ξ) 0 = 2 := by
    simp only [fokkerPlanckOp_apply, zero_mul]
    rw [hderiv_zero, hderiv1, hd2.deriv]; ring
  have himag :
      Real.exp (-(0 : ℝ)) * imagTimeSchrodingerOp Real.exp U_eff (fun ξ : ℝ ↦ ξ) 0 = 0 := by
    simp [imagTimeSchrodingerOp_apply, hderiv_id]
  rw [hA, hsim]
  exact ⟨hfp, himag, by rw [hfp, himag]; norm_num⟩

/-! ### Repaired detailed-balance similarity reductions -/

private lemma deriv_exp_neg_comp {Φ : ℝ → ℝ} (hΦ : Differentiable ℝ Φ) :
    deriv (fun η ↦ Real.exp (-Φ η)) = fun η ↦ -deriv Φ η * Real.exp (-Φ η) := by
  ext η
  have h : HasDerivAt (fun ζ ↦ Real.exp (-Φ ζ)) (Real.exp (-Φ η) * (-deriv Φ η)) η :=
    (hΦ η).hasDerivAt.neg.exp
  rw [h.deriv]
  ring

private lemma deriv_similarityTransform {Φ ψ : ℝ → ℝ}
    (hΦ : Differentiable ℝ Φ) (hψ : Differentiable ℝ ψ) :
    deriv (similarityTransform Φ ψ) =
      fun η ↦ Real.exp (-Φ η) * (deriv ψ η - deriv Φ η * ψ η) := by
  ext η
  have h1 : HasDerivAt (fun ζ ↦ Real.exp (-Φ ζ)) (Real.exp (-Φ η) * (-deriv Φ η)) η :=
    (hΦ η).hasDerivAt.neg.exp
  have h2 : HasDerivAt (similarityTransform Φ ψ)
      ((Real.exp (-Φ η) * (-deriv Φ η)) * ψ η + Real.exp (-Φ η) * deriv ψ η) η :=
    h1.mul (hψ η).hasDerivAt
  rw [h2.deriv]
  ring

private lemma second_deriv_similarityTransform {Φ ψ : ℝ → ℝ}
    (hΦ : Differentiable ℝ Φ) (hΦ' : Differentiable ℝ (deriv Φ))
    (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ)) (ξ : ℝ) :
    deriv (deriv (similarityTransform Φ ψ)) ξ =
      Real.exp (-Φ ξ) *
        (deriv (deriv ψ) ξ - 2 * deriv Φ ξ * deriv ψ ξ +
          ((deriv Φ ξ) ^ 2 - deriv (deriv Φ) ξ) * ψ ξ) := by
  rw [deriv_similarityTransform hΦ hψ]
  have hd_inner :
      HasDerivAt (fun η ↦ deriv ψ η - deriv Φ η * ψ η)
        (deriv (deriv ψ) ξ - (deriv (deriv Φ) ξ * ψ ξ + deriv Φ ξ * deriv ψ ξ)) ξ :=
    (hψ' ξ).hasDerivAt.sub ((hΦ' ξ).hasDerivAt.mul (hψ ξ).hasDerivAt)
  have hd_exp :
      HasDerivAt (fun η ↦ Real.exp (-Φ η)) (Real.exp (-Φ ξ) * (-deriv Φ ξ)) ξ :=
    (hΦ ξ).hasDerivAt.neg.exp
  have hd_prod :
      HasDerivAt (fun η ↦ Real.exp (-Φ η) * (deriv ψ η - deriv Φ η * ψ η))
        ((Real.exp (-Φ ξ) * (-deriv Φ ξ)) * (deriv ψ ξ - deriv Φ ξ * ψ ξ) +
          Real.exp (-Φ ξ) *
            (deriv (deriv ψ) ξ - (deriv (deriv Φ) ξ * ψ ξ + deriv Φ ξ * deriv ψ ξ))) ξ :=
    hd_exp.mul hd_inner
  rw [hd_prod.deriv]
  ring

/-- General variable-diffusivity detailed-balance similarity reduction: for twice-differentiable
`D`, `\Phi`, and `\psi` with drift `A(\xi) = 2 D'(\xi) - 2 D(\xi)\Phi'(\xi)`, the similarity
transform `p(\xi) = \mathrm{e}^{-\Phi(\xi)}\psi(\xi)` eliminates `\partial_\xi\psi` identically
and yields
`L_{\mathrm{FP}} p(\xi) = \mathrm{e}^{-\Phi(\xi)}(D(\xi)\psi''(\xi)`
`- U_{\mathrm{eff}}(\xi)\psi(\xi))`
with `U_{\mathrm{eff}} = \mathrm{variableDiffusivityEffectivePotential}\ D\ \Phi`. -/
theorem fokkerPlanckOp_variableD_similarityTransform_eq_imagTimeSchrodingerOp
    {D Φ ψ : ℝ → ℝ} (hD : Differentiable ℝ D) (hD' : Differentiable ℝ (deriv D))
    (hΦ : Differentiable ℝ Φ) (hΦ' : Differentiable ℝ (deriv Φ))
    (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ)) (ξ : ℝ) :
    fokkerPlanckOp (fun η ↦ 2 * deriv D η - 2 * D η * deriv Φ η) D
        (similarityTransform Φ ψ) ξ =
      Real.exp (-Φ ξ) *
        imagTimeSchrodingerOp D (variableDiffusivityEffectivePotential D Φ) ψ ξ := by
  simp only [fokkerPlanckOp_apply, imagTimeSchrodingerOp_apply,
    variableDiffusivityEffectivePotential_apply]
  have hsim : Differentiable ℝ (similarityTransform Φ ψ) :=
    fun η ↦ (hΦ η).neg.exp.mul (hψ η)
  have hsim' : Differentiable ℝ (deriv (similarityTransform Φ ψ)) := by
    rw [deriv_similarityTransform hΦ hψ]
    exact fun η ↦ (hΦ η).neg.exp.mul ((hψ' η).sub ((hΦ' η).mul (hψ η)))
  have hA_diff : Differentiable ℝ (fun η ↦ 2 * deriv D η - 2 * D η * deriv Φ η) :=
    fun η ↦ ((hD' η).const_mul 2).sub (((hD η).const_mul 2).mul (hΦ' η))
  have hA_deriv :
      deriv (fun η ↦ 2 * deriv D η - 2 * D η * deriv Φ η) ξ =
        2 * deriv (deriv D) ξ - 2 * (deriv D ξ * deriv Φ ξ + D ξ * deriv (deriv Φ) ξ) := by
    have h1 : HasDerivAt (fun η ↦ 2 * deriv D η) (2 * deriv (deriv D) ξ) ξ :=
      (hD' ξ).hasDerivAt.const_mul 2
    have h2 : HasDerivAt (fun η ↦ 2 * D η * deriv Φ η)
        ((2 * deriv D ξ) * deriv Φ ξ + (2 * D ξ) * deriv (deriv Φ) ξ) ξ :=
      ((hD ξ).hasDerivAt.const_mul 2).mul (hΦ' ξ).hasDerivAt
    have hsub : HasDerivAt (fun η ↦ 2 * deriv D η - 2 * D η * deriv Φ η) _ ξ := h1.sub h2
    rw [hsub.deriv]
    ring
  have hAp :
      deriv (fun η ↦ (2 * deriv D η - 2 * D η * deriv Φ η) * similarityTransform Φ ψ η) ξ =
        deriv (fun η ↦ 2 * deriv D η - 2 * D η * deriv Φ η) ξ * similarityTransform Φ ψ ξ +
          (2 * deriv D ξ - 2 * D ξ * deriv Φ ξ) * deriv (similarityTransform Φ ψ) ξ :=
    ((hA_diff ξ).hasDerivAt.mul (hsim ξ).hasDerivAt).deriv
  have hDp1 :
      deriv (fun η ↦ D η * similarityTransform Φ ψ η) =
        fun η ↦ deriv D η * similarityTransform Φ ψ η +
          D η * deriv (similarityTransform Φ ψ) η := by
    ext η
    exact ((hD η).hasDerivAt.mul (hsim η).hasDerivAt).deriv
  have hDp2 :
      deriv (deriv (fun η ↦ D η * similarityTransform Φ ψ η)) ξ =
        (deriv (deriv D) ξ * similarityTransform Φ ψ ξ +
          deriv D ξ * deriv (similarityTransform Φ ψ) ξ) +
        (deriv D ξ * deriv (similarityTransform Φ ψ) ξ +
          D ξ * deriv (deriv (similarityTransform Φ ψ)) ξ) := by
    rw [hDp1]
    have hd_a : HasDerivAt (fun η ↦ deriv D η * similarityTransform Φ ψ η)
        (deriv (deriv D) ξ * similarityTransform Φ ψ ξ +
          deriv D ξ * deriv (similarityTransform Φ ψ) ξ) ξ :=
      (hD' ξ).hasDerivAt.mul (hsim ξ).hasDerivAt
    have hd_b : HasDerivAt (fun η ↦ D η * deriv (similarityTransform Φ ψ) η)
        (deriv D ξ * deriv (similarityTransform Φ ψ) ξ +
          D ξ * deriv (deriv (similarityTransform Φ ψ)) ξ) ξ :=
      (hD ξ).hasDerivAt.mul (hsim' ξ).hasDerivAt
    have hadd :
        HasDerivAt
          (fun η ↦ deriv D η * similarityTransform Φ ψ η + D η * deriv (similarityTransform Φ ψ) η)
          _ ξ :=
      hd_a.add hd_b
    rw [hadd.deriv]
  rw [hAp, hA_deriv, hDp2, second_deriv_similarityTransform hΦ hΦ' hψ hψ' ξ,
    deriv_similarityTransform hΦ hψ]
  simp only [similarityTransform_apply]
  ring

/-- Constant-diffusivity detailed-balance similarity reduction: under `D(\xi) = D_0` and
`A(\xi) = -2 D_0 \Phi'(\xi)`, `p(\xi) = \mathrm{e}^{-\Phi(\xi)}\psi(\xi)` satisfies
`L_{\mathrm{FP}} p(\xi) = \mathrm{e}^{-\Phi(\xi)}(D_0 \psi''(\xi) - U_{\mathrm{eff}}(\xi)\psi(\xi))`
with `U_{\mathrm{eff}}(\xi) = D_0 ((\Phi'(\xi))^2 - \Phi''(\xi))`. -/
theorem fokkerPlanckOp_similarityTransform_eq_imagTimeSchrodingerOp (D₀ : ℝ)
    {Φ ψ : ℝ → ℝ} (hΦ : Differentiable ℝ Φ) (hΦ' : Differentiable ℝ (deriv Φ))
    (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ)) (ξ : ℝ) :
    fokkerPlanckOp (fun η ↦ -2 * D₀ * deriv Φ η) (fun _ ↦ D₀) (similarityTransform Φ ψ) ξ =
      Real.exp (-Φ ξ) *
        imagTimeSchrodingerOp (fun _ ↦ D₀) (detailedBalanceEffectivePotential D₀ Φ) ψ ξ := by
  have hD : Differentiable ℝ (fun _ : ℝ ↦ D₀) := differentiable_const D₀
  have hderivD : deriv (fun _ : ℝ ↦ D₀) = fun _ ↦ 0 := by
    ext η
    exact deriv_const η D₀
  have hD' : Differentiable ℝ (deriv (fun _ : ℝ ↦ D₀)) := by
    rw [hderivD]
    exact differentiable_const 0
  have hA : (fun η ↦ -2 * D₀ * deriv Φ η) =
      fun η ↦ 2 * deriv (fun _ : ℝ ↦ D₀) η - 2 * D₀ * deriv Φ η := by
    ext η
    rw [hderivD]
    ring
  have hU : variableDiffusivityEffectivePotential (fun _ ↦ D₀) Φ =
      detailedBalanceEffectivePotential D₀ Φ := by
    ext η
    simp only [variableDiffusivityEffectivePotential_apply,
      detailedBalanceEffectivePotential_apply, hderivD]
    rw [deriv_const η (0 : ℝ)]
    ring
  rw [hA,
    fokkerPlanckOp_variableD_similarityTransform_eq_imagTimeSchrodingerOp
      hD hD' hΦ hΦ' hψ hψ' ξ, hU]

/-- Positive-exponent detailed-balance similarity reduction: keeping
`A(\xi) = +2 D_0 \Phi'(\xi)` and transforming via `p(\xi) = \mathrm{e}^{+\Phi(\xi)}\psi(\xi)`
eliminates `\partial_\xi\psi` and yields the imaginary-time Schrödinger form with effective
potential `D_0 ((\Phi'(\xi))^2 + \Phi''(\xi))`. -/
theorem fokkerPlanckOp_posSimilarityTransform_eq_imagTimeSchrodingerOp (D₀ : ℝ)
    {Φ ψ : ℝ → ℝ} (hΦ : Differentiable ℝ Φ) (hΦ' : Differentiable ℝ (deriv Φ))
    (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ)) (ξ : ℝ) :
    fokkerPlanckOp (fun η ↦ 2 * D₀ * deriv Φ η) (fun _ ↦ D₀) (posSimilarityTransform Φ ψ) ξ =
      Real.exp (Φ ξ) *
        imagTimeSchrodingerOp (fun _ ↦ D₀)
          (fun η ↦ D₀ * ((deriv Φ η) ^ 2 + deriv (deriv Φ) η)) ψ ξ := by
  have hnegΦ : Differentiable ℝ (fun η ↦ -Φ η) := hΦ.neg
  have hderiv_negΦ : deriv (fun η ↦ -Φ η) = fun η ↦ -deriv Φ η := by
    ext η
    exact deriv.neg
  have hnegΦ' : Differentiable ℝ (deriv (fun η ↦ -Φ η)) := by
    rw [hderiv_negΦ]
    exact hΦ'.neg
  have hsim_eq : posSimilarityTransform Φ ψ = similarityTransform (fun η ↦ -Φ η) ψ := by
    ext η
    simp [posSimilarityTransform_apply, similarityTransform_apply]
  have hA_eq :
      (fun η ↦ 2 * D₀ * deriv Φ η) =
        fun η ↦ -2 * D₀ * deriv (fun ζ ↦ -Φ ζ) η := by
    ext η
    rw [hderiv_negΦ]
    ring
  rw [hsim_eq, hA_eq,
    fokkerPlanckOp_similarityTransform_eq_imagTimeSchrodingerOp D₀ hnegΦ hnegΦ' hψ hψ' ξ]
  simp only [detailedBalanceEffectivePotential_apply, imagTimeSchrodingerOp_apply,
    hderiv_negΦ, neg_neg]
  have h2 : deriv (fun η ↦ -deriv Φ η) ξ = -deriv (deriv Φ) ξ := deriv.neg
  rw [h2]
  ring

/-- Half-potential detailed-balance similarity reduction: under constant diffusivity `D(\xi) = D_0`
and drift `A(\xi) = -D_0 \Psi'(\xi)`, the half-potential similarity transform
`p(\xi) = \mathrm{e}^{-\Psi(\xi)/2}\psi(\xi)` eliminates `\partial_\xi\psi` identically and yields
`L_{\mathrm{FP}} p(\xi) = \mathrm{e}^{-\Psi(\xi)/2}(D_0 \psi''(\xi)`
`- U_{\mathrm{eff}}(\xi)\psi(\xi))` with effective potential
`U_{\mathrm{eff}}(\xi) = D_0 ((\Psi'(\xi))^2 / 4 - \Psi''(\xi) / 2)`. -/
theorem fokkerPlanckOp_halfPotential_similarityTransform_eq_imagTimeSchrodingerOp (D₀ : ℝ)
    {Ψ ψ : ℝ → ℝ} (hΨ : Differentiable ℝ Ψ) (hΨ' : Differentiable ℝ (deriv Ψ))
    (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ)) (ξ : ℝ) :
    fokkerPlanckOp (fun η ↦ -D₀ * deriv Ψ η) (fun _ ↦ D₀)
        (similarityTransform (fun η ↦ Ψ η / 2) ψ) ξ =
      Real.exp (-Ψ ξ / 2) *
        imagTimeSchrodingerOp (fun _ ↦ D₀)
          (fun η ↦ D₀ * ((deriv Ψ η) ^ 2 / 4 - deriv (deriv Ψ) η / 2)) ψ ξ := by
  have hΦ : Differentiable ℝ (fun η ↦ Ψ η / 2) := fun η ↦ (hΨ η).div_const 2
  have hderivΦ : deriv (fun η ↦ Ψ η / 2) = fun η ↦ deriv Ψ η / 2 := by
    ext η
    exact ((hΨ η).hasDerivAt.div_const 2).deriv
  have hΦ' : Differentiable ℝ (deriv (fun η ↦ Ψ η / 2)) := by
    rw [hderivΦ]
    exact fun η ↦ (hΨ' η).div_const 2
  have hA : (fun η ↦ -D₀ * deriv Ψ η) =
      fun η ↦ -2 * D₀ * deriv (fun ζ ↦ Ψ ζ / 2) η := by
    ext η
    rw [hderivΦ]
    ring
  have hderivΦ2 : deriv (deriv (fun η ↦ Ψ η / 2)) ξ = deriv (deriv Ψ) ξ / 2 := by
    rw [hderivΦ]
    exact ((hΨ' ξ).hasDerivAt.div_const 2).deriv
  have hexp : Real.exp (-(Ψ ξ / 2)) = Real.exp (-Ψ ξ / 2) := by
    congr 1
    ring
  rw [hA, fokkerPlanckOp_similarityTransform_eq_imagTimeSchrodingerOp D₀ hΦ hΦ' hψ hψ' ξ]
  simp only [imagTimeSchrodingerOp_apply, detailedBalanceEffectivePotential_apply]
  rw [hexp, hderivΦ2, hderivΦ]
  ring

/-! ### Ground state and zero-current stationary density -/

/-- Zero-energy ground-state property: `\phi_0(\xi) = \mathrm{e}^{-\Phi(\xi)}` satisfies
`D_0 \partial_{\xi\xi}\phi_0(\xi) - U_{\mathrm{eff}}(\xi)\phi_0(\xi) = 0`. -/
theorem imagTimeSchrodingerOp_exp_neg_eq_zero (D₀ : ℝ) {Φ : ℝ → ℝ}
    (hΦ : Differentiable ℝ Φ) (hΦ' : Differentiable ℝ (deriv Φ)) (ξ : ℝ) :
    imagTimeSchrodingerOp (fun _ ↦ D₀) (detailedBalanceEffectivePotential D₀ Φ)
      (fun η ↦ Real.exp (-Φ η)) ξ = 0 := by
  simp only [imagTimeSchrodingerOp_apply, detailedBalanceEffectivePotential_apply]
  rw [deriv_exp_neg_comp hΦ]
  have hd :
      HasDerivAt (fun η ↦ -deriv Φ η * Real.exp (-Φ η))
        ((-deriv (deriv Φ) ξ) * Real.exp (-Φ ξ) +
          (-deriv Φ ξ) * (Real.exp (-Φ ξ) * (-deriv Φ ξ))) ξ :=
    (hΦ' ξ).hasDerivAt.neg.mul (hΦ ξ).hasDerivAt.neg.exp
  rw [hd.deriv]
  ring

/-- Stationary density relation
`p_{\mathrm{ss}}(\xi) = \mathrm{e}^{-\Phi(\xi)} \phi_0(\xi) = \phi_0(\xi)^2`
(`= \mathrm{e}^{-2\Phi(\xi)}`) for the ground state `\phi_0(\xi) = \mathrm{e}^{-\Phi(\xi)}`. -/
theorem stationaryDensity_eq_groundState_sq (Φ : ℝ → ℝ) (ξ : ℝ) :
    similarityTransform Φ (fun η ↦ Real.exp (-Φ η)) ξ = (Real.exp (-Φ ξ)) ^ 2 := by
  simp only [similarityTransform_apply, sq]

/-- Zero probability current for `p_{\mathrm{ss}}(\xi) = (\mathrm{e}^{-\Phi(\xi)})^2` under
variable diffusivity `D(\xi)` and drift `A(\xi) = D'(\xi) - 2 D(\xi)\Phi'(\xi)`. -/
theorem fokkerPlanckCurrent_variableD_stationary_eq_zero {D Φ : ℝ → ℝ}
    (hD : Differentiable ℝ D) (hΦ : Differentiable ℝ Φ) (ξ : ℝ) :
    fokkerPlanckCurrent (fun η ↦ deriv D η - 2 * D η * deriv Φ η) D
      (fun η ↦ (Real.exp (-Φ η)) ^ 2) ξ = 0 := by
  rw [fokkerPlanckCurrent_eq_sub_deriv]
  have hdp :
      HasDerivAt (fun η ↦ (Real.exp (-Φ η)) ^ 2)
        (2 * (Real.exp (-Φ ξ)) ^ (2 - 1) * (Real.exp (-Φ ξ) * (-deriv Φ ξ))) ξ :=
    (hΦ ξ).hasDerivAt.neg.exp.pow 2
  have hDp :
      HasDerivAt (fun η ↦ D η * (Real.exp (-Φ η)) ^ 2)
        (deriv D ξ * (Real.exp (-Φ ξ)) ^ 2 +
          D ξ * (2 * (Real.exp (-Φ ξ)) ^ (2 - 1) * (Real.exp (-Φ ξ) * (-deriv Φ ξ)))) ξ :=
    (hD ξ).hasDerivAt.mul hdp
  rw [hDp.deriv]
  ring

/-- Unified variable-diffusivity zero-current similarity reduction: if `D(\xi) > 0` (`D` twice
differentiable) and `p_{\mathrm{ss}}(\xi) = \mathrm{e}^{-\Psi(\xi)}` has zero Fokker--Planck
current (`A(\xi) = D'(\xi) - D(\xi)\Psi'(\xi)`), then with
`\Phi(\xi) = (\Psi(\xi) + \ln D(\xi)) / 2` (so
`\mathrm{e}^{-\Phi(\xi)} = \sqrt{p_{\mathrm{ss}}(\xi) / D(\xi)}`), we have
`A(\xi) = 2 D'(\xi) - 2 D(\xi)\Phi'(\xi)`,
`L_{\mathrm{FP}}(\mathrm{e}^{-\Phi}\psi)(\xi) =`
`\mathrm{e}^{-\Phi(\xi)}(D(\xi)\psi''(\xi) - U_{\mathrm{eff}}(\xi)\psi(\xi))`,
and `J(\mathrm{e}^{-\Psi})(\xi) = 0`. -/
theorem fokkerPlanckOp_variableD_zeroCurrent_similarity {D Ψ ψ : ℝ → ℝ}
    (hDpos : ∀ η : ℝ, 0 < D η) (hD : Differentiable ℝ D) (hD' : Differentiable ℝ (deriv D))
    (hΨ : Differentiable ℝ Ψ) (hΨ' : Differentiable ℝ (deriv Ψ))
    (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ)) (ξ : ℝ) :
    let A : ℝ → ℝ := fun η ↦ deriv D η - D η * deriv Ψ η
    let Φ : ℝ → ℝ := fun η ↦ (Ψ η + Real.log (D η)) / 2
    Real.exp (-Φ ξ) = Real.sqrt (Real.exp (-Ψ ξ) / D ξ) ∧
      A ξ = 2 * deriv D ξ - 2 * D ξ * deriv Φ ξ ∧
      fokkerPlanckOp A D (similarityTransform Φ ψ) ξ =
        Real.exp (-Φ ξ) *
          imagTimeSchrodingerOp D (variableDiffusivityEffectivePotential D Φ) ψ ξ ∧
      fokkerPlanckCurrent A D (fun η ↦ Real.exp (-Ψ η)) ξ = 0 := by
  dsimp only
  have hDne : ∀ η : ℝ, D η ≠ 0 := fun η ↦ (hDpos η).ne'
  have hΦ : Differentiable ℝ (fun η ↦ (Ψ η + Real.log (D η)) / 2) :=
    fun η ↦ ((hΨ η).add ((hD η).log (hDne η))).div_const 2
  have hderivΦ :
      deriv (fun η ↦ (Ψ η + Real.log (D η)) / 2) =
        fun η ↦ (deriv Ψ η + deriv D η / D η) / 2 := by
    ext η
    exact (((hΨ η).hasDerivAt.add ((hD η).hasDerivAt.log (hDne η))).div_const 2).deriv
  have hΦ' : Differentiable ℝ (deriv (fun η ↦ (Ψ η + Real.log (D η)) / 2)) := by
    rw [hderivΦ]
    exact fun η ↦ ((hΨ' η).add ((hD' η).div (hD η) (hDne η))).div_const 2
  have hA_eq :
      (fun η ↦ deriv D η - D η * deriv Ψ η) =
        fun η ↦ 2 * deriv D η - 2 * D η * deriv (fun ζ ↦ (Ψ ζ + Real.log (D ζ)) / 2) η := by
    ext η
    rw [hderivΦ]
    have hd0 := hDne η
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsq : Real.exp (-Ψ ξ) / D ξ = (Real.exp (-((Ψ ξ + Real.log (D ξ)) / 2))) ^ 2 := by
      rw [sq, ← Real.exp_add]
      conv_lhs => rw [← Real.exp_log (hDpos ξ), ← Real.exp_sub]
      congr 1
      ring
    rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]
  · exact congrFun hA_eq ξ
  · rw [hA_eq]
    exact fokkerPlanckOp_variableD_similarityTransform_eq_imagTimeSchrodingerOp
      hD hD' hΦ hΦ' hψ hψ' ξ
  · have hΦhalf : Differentiable ℝ (fun η ↦ Ψ η / 2) := fun η ↦ (hΨ η).div_const 2
    have hderivΦhalf : deriv (fun η ↦ Ψ η / 2) = fun η ↦ deriv Ψ η / 2 := by
      ext η
      exact ((hΨ η).hasDerivAt.div_const 2).deriv
    have hA_half :
        (fun η ↦ deriv D η - D η * deriv Ψ η) =
          fun η ↦ deriv D η - 2 * D η * deriv (fun ζ ↦ Ψ ζ / 2) η := by
      ext η
      rw [hderivΦhalf]
      ring
    have hp_half : (fun η ↦ Real.exp (-Ψ η)) = fun η ↦ (Real.exp (-(Ψ η / 2))) ^ 2 := by
      ext η
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hA_half, hp_half]
    exact fokkerPlanckCurrent_variableD_stationary_eq_zero hD hΦhalf ξ

/-- Zero probability current for `p_{\mathrm{ss}}(\xi) = (\mathrm{e}^{-\Phi(\xi)})^2` under
constant diffusivity `D(\xi) = D_0` and drift `A(\xi) = -2 D_0 \Phi'(\xi)`. -/
theorem fokkerPlanckCurrent_groundState_sq_eq_zero (D₀ : ℝ) {Φ : ℝ → ℝ}
    (hΦ : Differentiable ℝ Φ) (ξ : ℝ) :
    fokkerPlanckCurrent (fun η ↦ -2 * D₀ * deriv Φ η) (fun _ ↦ D₀)
      (fun η ↦ (Real.exp (-Φ η)) ^ 2) ξ = 0 := by
  have hD : Differentiable ℝ (fun _ : ℝ ↦ D₀) := differentiable_const D₀
  have hderivD : deriv (fun _ : ℝ ↦ D₀) = fun _ ↦ 0 := by
    ext η
    exact deriv_const η D₀
  have hA : (fun η ↦ -2 * D₀ * deriv Φ η) =
      fun η ↦ deriv (fun _ : ℝ ↦ D₀) η - 2 * D₀ * deriv Φ η := by
    ext η
    rw [hderivD]
    ring
  rw [hA]
  exact fokkerPlanckCurrent_variableD_stationary_eq_zero hD hΦ ξ

/-- Half-potential zero-energy ground state: `\phi_0(\xi) = \mathrm{e}^{-\Psi(\xi)/2}` satisfies
`D_0 \partial_{\xi\xi}\phi_0(\xi) - U_{\mathrm{eff}}(\xi)\phi_0(\xi) = 0` for the half-potential
effective potential `U_{\mathrm{eff}}(\xi) = D_0 ((\Psi'(\xi))^2 / 4 - \Psi''(\xi) / 2)`. -/
theorem imagTimeSchrodingerOp_halfPotential_groundState_eq_zero (D₀ : ℝ) {Ψ : ℝ → ℝ}
    (hΨ : Differentiable ℝ Ψ) (hΨ' : Differentiable ℝ (deriv Ψ)) (ξ : ℝ) :
    imagTimeSchrodingerOp (fun _ ↦ D₀)
      (fun η ↦ D₀ * ((deriv Ψ η) ^ 2 / 4 - deriv (deriv Ψ) η / 2))
      (fun η ↦ Real.exp (-Ψ η / 2)) ξ = 0 := by
  have hΦ : Differentiable ℝ (fun η ↦ Ψ η / 2) := fun η ↦ (hΨ η).div_const 2
  have hderivΦ : deriv (fun η ↦ Ψ η / 2) = fun η ↦ deriv Ψ η / 2 := by
    ext η
    exact ((hΨ η).hasDerivAt.div_const 2).deriv
  have hΦ' : Differentiable ℝ (deriv (fun η ↦ Ψ η / 2)) := by
    rw [hderivΦ]
    exact fun η ↦ (hΨ' η).div_const 2
  have hderivΦ2 : deriv (deriv (fun η ↦ Ψ η / 2)) ξ = deriv (deriv Ψ) ξ / 2 := by
    rw [hderivΦ]
    exact ((hΨ' ξ).hasDerivAt.div_const 2).deriv
  have hφ_eq : (fun η ↦ Real.exp (-Ψ η / 2)) = fun η ↦ Real.exp (-(Ψ η / 2)) := by
    ext η
    congr 1
    ring
  have hexp : Real.exp (-(Ψ ξ / 2)) = Real.exp (-Ψ ξ / 2) := by
    congr 1
    ring
  have hzero := imagTimeSchrodingerOp_exp_neg_eq_zero D₀ hΦ hΦ' ξ
  simp only [imagTimeSchrodingerOp_apply, detailedBalanceEffectivePotential_apply] at hzero ⊢
  rw [hφ_eq, ← hzero, hderivΦ2, hderivΦ, hexp]
  ring

/-- Half-potential stationary density relation: under `p(\xi) = \mathrm{e}^{-\Psi(\xi)/2}\psi(\xi)`
with ground state `\phi_0(\xi) = \mathrm{e}^{-\Psi(\xi)/2}`, the stationary density satisfies
`p_{\mathrm{ss}}(\xi) = \phi_0(\xi)^2 = \mathrm{e}^{-\Psi(\xi)}`. -/
theorem stationaryDensity_halfPotential_eq_groundState_sq (Ψ : ℝ → ℝ) (ξ : ℝ) :
    similarityTransform (fun η ↦ Ψ η / 2) (fun η ↦ Real.exp (-Ψ η / 2)) ξ =
        (Real.exp (-Ψ ξ / 2)) ^ 2 ∧
      (Real.exp (-Ψ ξ / 2)) ^ 2 = Real.exp (-Ψ ξ) := by
  have hexp : Real.exp (-(Ψ ξ / 2)) = Real.exp (-Ψ ξ / 2) := by
    congr 1
    ring
  have hsq : (Real.exp (-Ψ ξ / 2)) ^ 2 = Real.exp (-Ψ ξ) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  refine ⟨?_, hsq⟩
  simp only [similarityTransform_apply, hexp, sq]

/-- Zero probability current for the half-potential stationary density
`p_{\mathrm{ss}}(\xi) = \mathrm{e}^{-\Psi(\xi)}` under constant diffusivity `D_0` and drift
`A(\xi) = -D_0 \Psi'(\xi)`. -/
theorem fokkerPlanckCurrent_halfPotential_stationary_eq_zero (D₀ : ℝ) {Ψ : ℝ → ℝ}
    (hΨ : Differentiable ℝ Ψ) (ξ : ℝ) :
    fokkerPlanckCurrent (fun η ↦ -D₀ * deriv Ψ η) (fun _ ↦ D₀)
      (fun η ↦ Real.exp (-Ψ η)) ξ = 0 := by
  have hΦ : Differentiable ℝ (fun η ↦ Ψ η / 2) := fun η ↦ (hΨ η).div_const 2
  have hderivΦ : deriv (fun η ↦ Ψ η / 2) = fun η ↦ deriv Ψ η / 2 := by
    ext η
    exact ((hΨ η).hasDerivAt.div_const 2).deriv
  have hA : (fun η ↦ -D₀ * deriv Ψ η) =
      fun η ↦ -2 * D₀ * deriv (fun ζ ↦ Ψ ζ / 2) η := by
    ext η
    rw [hderivΦ]
    ring
  have hp : (fun η ↦ Real.exp (-Ψ η)) = fun η ↦ (Real.exp (-(Ψ η / 2))) ^ 2 := by
    ext η
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hA, hp]
  exact fokkerPlanckCurrent_groundState_sq_eq_zero D₀ hΦ ξ

/-- Concrete Gaussian / harmonic-oscillator witness (`D_0 = 1`, `\Phi(\xi) = \xi^2 / 2`):
the effective potential is `U_{\mathrm{eff}}(\xi) = \xi^2 - 1`,
`\phi_0(\xi) = \mathrm{e}^{-\xi^2 / 2}` is a zero-energy ground state, and
`p_{\mathrm{ss}}(\xi) = \mathrm{e}^{-\xi^2}` has zero current and solves the stationary
Fokker--Planck equation. -/
theorem detailedBalance_gaussian_witness :
    let Φ : ℝ → ℝ := fun ξ ↦ ξ ^ 2 / 2
    let p_ss : ℝ → ℝ := fun ξ ↦ (Real.exp (-Φ ξ)) ^ 2
    (∀ ξ : ℝ, detailedBalanceEffectivePotential 1 Φ ξ = ξ ^ 2 - 1) ∧
      (∀ ξ : ℝ,
        imagTimeSchrodingerOp (fun _ ↦ 1) (detailedBalanceEffectivePotential 1 Φ)
          (fun η ↦ Real.exp (-Φ η)) ξ = 0) ∧
      (∀ ξ : ℝ, fokkerPlanckCurrent (fun η ↦ -2 * 1 * deriv Φ η) (fun _ ↦ 1) p_ss ξ = 0) ∧
      (∀ ξ : ℝ, fokkerPlanckOp (fun η ↦ -2 * 1 * deriv Φ η) (fun _ ↦ 1) p_ss ξ = 0) := by
  dsimp only
  have hΦ : Differentiable ℝ (fun ξ : ℝ ↦ ξ ^ 2 / 2) :=
    fun ξ ↦ ((differentiable_id ξ).pow 2).div_const 2
  have hderivΦ : deriv (fun ξ : ℝ ↦ ξ ^ 2 / 2) = fun ξ : ℝ ↦ ξ := by
    ext ξ
    have hd : HasDerivAt (fun η : ℝ ↦ η ^ 2 / 2) ξ ξ := by
      convert ((hasDerivAt_id' ξ).pow 2).div_const 2 using 1
      ring
    exact hd.deriv
  have hΦ' : Differentiable ℝ (deriv (fun ξ : ℝ ↦ ξ ^ 2 / 2)) := by
    rw [hderivΦ]
    exact differentiable_id
  have hderivΦ' : deriv (deriv (fun ξ : ℝ ↦ ξ ^ 2 / 2)) = fun _ : ℝ ↦ 1 := by
    rw [hderivΦ]
    ext ξ
    exact deriv_id ξ
  have hφ₀ : Differentiable ℝ (fun η : ℝ ↦ Real.exp (-(η ^ 2 / 2))) :=
    fun η ↦ (hΦ η).neg.exp
  have hφ₀' : Differentiable ℝ (deriv (fun η : ℝ ↦ Real.exp (-(η ^ 2 / 2)))) := by
    rw [deriv_exp_neg_comp hΦ]
    exact fun η ↦ (hΦ' η).neg.mul (hφ₀ η)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ξ
    simp only [detailedBalanceEffectivePotential_apply]
    rw [hderivΦ', hderivΦ]
    ring
  · intro ξ
    exact imagTimeSchrodingerOp_exp_neg_eq_zero 1 hΦ hΦ' ξ
  · intro ξ
    exact fokkerPlanckCurrent_groundState_sq_eq_zero 1 hΦ ξ
  · intro ξ
    have hp_eq :
        (fun η : ℝ ↦ (Real.exp (-(η ^ 2 / 2))) ^ 2) =
          similarityTransform (fun η : ℝ ↦ η ^ 2 / 2)
            (fun η : ℝ ↦ Real.exp (-(η ^ 2 / 2))) := by
      ext η
      exact (stationaryDensity_eq_groundState_sq (fun ζ : ℝ ↦ ζ ^ 2 / 2) η).symm
    rw [hp_eq,
      fokkerPlanckOp_similarityTransform_eq_imagTimeSchrodingerOp 1 hΦ hΦ' hφ₀ hφ₀' ξ,
      imagTimeSchrodingerOp_exp_neg_eq_zero 1 hΦ hΦ' ξ, mul_zero]

/-- Explicit `L^1`-normalizability of the Gaussian detailed-balance stationary density
`p_{\mathrm{ss}}(\xi) = (\mathrm{e}^{-\xi^2 / 2})^2 = \mathrm{e}^{-\xi^2}`: `p_{\mathrm{ss}}`
is integrable on `\mathbb{R}` with strictly positive integral `\sqrt{\pi}`. -/
theorem integrable_detailedBalance_gaussian_stationary :
    Integrable (fun ξ : ℝ ↦ (Real.exp (-(ξ ^ 2 / 2))) ^ 2) ∧
      0 < ∫ ξ : ℝ, (Real.exp (-(ξ ^ 2 / 2))) ^ 2 := by
  have hfn :
      (fun ξ : ℝ ↦ (Real.exp (-(ξ ^ 2 / 2))) ^ 2) = fun ξ : ℝ ↦ Real.exp (-1 * ξ ^ 2) := by
    ext ξ
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hfn]
  refine ⟨integrable_exp_neg_mul_sq one_pos, ?_⟩
  rw [integral_gaussian 1, div_one]
  exact Real.sqrt_pos.mpr Real.pi_pos

/-! ### Appendix B: Open steady states with nonzero flux -/

/-- Open fragmentation steady-state caveat: a density profile `p` carrying constant nonzero
probability current `J(\xi) = J_0 \ne 0` solves the stationary Fokker--Planck equation
`L_{\mathrm{FP}} p(\xi) = 0`, yet violates the detailed-balance zero-current condition
`J(\xi) = 0`. -/
theorem open_steadyState_nonzero_flux_stationary_not_detailedBalance {A D p : ℝ → ℝ} {J₀ : ℝ}
    (hJ₀ : J₀ ≠ 0) (hcurr : ∀ ξ : ℝ, fokkerPlanckCurrent A D p ξ = J₀)
    (hAp : Differentiable ℝ (fun η ↦ A η * p η))
    (hDp : Differentiable ℝ (fun η ↦ deriv (fun ζ ↦ D ζ * p ζ) η)) (ξ : ℝ) :
    fokkerPlanckOp A D p ξ = 0 ∧ fokkerPlanckCurrent A D p ξ ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [fokkerPlanckOp_eq_neg_deriv_current (hAp ξ) (hDp ξ)]
    have hfun : fokkerPlanckCurrent A D p = fun _ ↦ J₀ := by
      ext η
      exact hcurr η
    rw [hfun, deriv_const ξ J₀, neg_zero]
  · rw [hcurr ξ]
    exact hJ₀

/-- Concrete open steady-state witness: uniform drift `A \equiv 1`, diffusivity `D \equiv 1`,
and uniform density `p \equiv 1` satisfy `L_{\mathrm{FP}} p(\xi) = 0` everywhere while
carrying constant nonzero size-space flux `J(\xi) = 1`. -/
theorem open_steadyState_nonzero_flux_witness :
    (∀ ξ : ℝ, fokkerPlanckOp (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) ξ = 0) ∧
      (∀ ξ : ℝ, fokkerPlanckCurrent (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) ξ = 1) := by
  have hcurr :
      ∀ ξ : ℝ, fokkerPlanckCurrent (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) ξ = 1 := by
    intro ξ
    rw [fokkerPlanckCurrent_eq_sub_deriv]
    simp only [one_mul]
    rw [deriv_const ξ (1 : ℝ)]
    ring
  have hAp : Differentiable ℝ (fun _ : ℝ ↦ (1 : ℝ) * 1) :=
    differentiable_const ((1 : ℝ) * 1)
  have hDp : Differentiable ℝ (fun η : ℝ ↦ deriv (fun _ : ℝ ↦ (1 : ℝ) * 1) η) := by
    have hconst : (fun η : ℝ ↦ deriv (fun _ : ℝ ↦ (1 : ℝ) * 1) η) = fun _ ↦ 0 := by
      ext η
      exact deriv_const η ((1 : ℝ) * 1)
    rw [hconst]
    exact differentiable_const 0
  refine ⟨fun ξ ↦ (open_steadyState_nonzero_flux_stationary_not_detailedBalance
    one_ne_zero hcurr hAp hDp ξ).1, hcurr⟩

private lemma abs_pow_le_one_add_pow_four (x : ℝ) {k : ℕ} (hk : k ≤ 4) :
    |x| ^ k ≤ 1 + x ^ 4 := by
  have hx4 : |x| ^ 4 = x ^ 4 := by
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = x ^ 4 := by ring
  by_cases hx : |x| ≤ 1
  · have h1 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    linarith [pow_nonneg (sq_nonneg x) 2]
  · have hx1 : 1 ≤ |x| := le_of_not_ge hx
    have h2 : |x| ^ k ≤ |x| ^ 4 := pow_le_pow_right₀ hx1 hk
    linarith [hx4]

private lemma integrable_of_abs_le_one_add_pow_four_mul_exp {f : ℝ → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + x ^ 4) * Real.exp (-2 * x ^ 2)) :
    Integrable f := by
  have hdom :
      Integrable (fun x : ℝ ↦ C * Real.exp (-2 * x ^ 2) + 2 * C * Real.exp (-1 * x ^ 2)) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul C).add
      ((integrable_exp_neg_mul_sq one_pos).const_mul (2 * C))
  refine hdom.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have h4 : x ^ 4 ≤ 2 * Real.exp (x ^ 2) := by
    have hle := Real.pow_div_factorial_le_exp (x ^ 2) (sq_nonneg x) 2
    norm_num at hle
    linarith
  calc |f x| ≤ C * (1 + x ^ 4) * Real.exp (-2 * x ^ 2) := hbound x
    _ ≤ C * (1 + 2 * Real.exp (x ^ 2)) * Real.exp (-2 * x ^ 2) := by gcongr
    _ = C * Real.exp (-2 * x ^ 2) + 2 * C * (Real.exp (x ^ 2) * Real.exp (-2 * x ^ 2)) := by
      ring
    _ = C * Real.exp (-2 * x ^ 2) + 2 * C * Real.exp (-1 * x ^ 2) := by
      rw [← Real.exp_add]
      congr 2
      ring

/-- Appendix B non-self-adjointness witness: for constant nonzero drift
`A \equiv 1` and diffusivity `D \equiv 1` (the exact parameters of
`open_steadyState_nonzero_flux_witness`), the Fokker--Planck operator `L_{\mathrm{FP}}` is not
`L^2(\mathbb{R})`-symmetric on the smooth rapidly decaying Gaussian test pair
`u(\xi) = \mathrm{e}^{-\xi^2}` and `v(\xi) = \xi \mathrm{e}^{-\xi^2}`: both
`u \cdot L_{\mathrm{FP}} v` and `(L_{\mathrm{FP}} u) \cdot v` are integrable, and
`\int u L_{\mathrm{FP}} v \ne \int (L_{\mathrm{FP}} u) v`. -/
theorem fokkerPlanckOp_not_selfAdjoint_constDrift_witness :
    let u : ℝ → ℝ := fun ξ ↦ Real.exp (-ξ ^ 2)
    let v : ℝ → ℝ := fun ξ ↦ ξ * Real.exp (-ξ ^ 2)
    Integrable (fun ξ : ℝ ↦ u ξ * fokkerPlanckOp (fun _ ↦ 1) (fun _ ↦ 1) v ξ) ∧
      Integrable (fun ξ : ℝ ↦ fokkerPlanckOp (fun _ ↦ 1) (fun _ ↦ 1) u ξ * v ξ) ∧
      ∫ ξ : ℝ, u ξ * fokkerPlanckOp (fun _ ↦ 1) (fun _ ↦ 1) v ξ ≠
        ∫ ξ : ℝ, fokkerPlanckOp (fun _ ↦ 1) (fun _ ↦ 1) u ξ * v ξ := by
  dsimp only
  have hu1 : ∀ ξ : ℝ,
      HasDerivAt (fun η : ℝ ↦ Real.exp (-η ^ 2)) (-2 * ξ * Real.exp (-ξ ^ 2)) ξ := by
    intro ξ
    have hsq : HasDerivAt (fun η : ℝ ↦ -η ^ 2) (-2 * ξ) ξ := by
      convert ((hasDerivAt_id' ξ).pow 2).neg using 1
      ring
    convert hsq.exp using 1
    ring
  have hderiv_u : deriv (fun η : ℝ ↦ Real.exp (-η ^ 2)) =
      fun ξ : ℝ ↦ -2 * ξ * Real.exp (-ξ ^ 2) := funext fun ξ ↦ (hu1 ξ).deriv
  have hu2 : ∀ ξ : ℝ,
      HasDerivAt (fun η : ℝ ↦ -2 * η * Real.exp (-η ^ 2))
        ((4 * ξ ^ 2 - 2) * Real.exp (-ξ ^ 2)) ξ := by
    intro ξ
    have hd : HasDerivAt (fun η : ℝ ↦ -2 * η) (-2) ξ := by
      simpa using (hasDerivAt_id' ξ).const_mul (-2)
    convert hd.mul (hu1 ξ) using 1
    ring
  have hLu : ∀ ξ : ℝ,
      fokkerPlanckOp (fun _ ↦ 1) (fun _ ↦ 1) (fun η ↦ Real.exp (-η ^ 2)) ξ =
        (4 * ξ ^ 2 + 2 * ξ - 2) * Real.exp (-ξ ^ 2) := by
    intro ξ
    simp only [fokkerPlanckOp_apply, one_mul]
    rw [hderiv_u, (hu2 ξ).deriv]
    ring
  have hv1 : ∀ ξ : ℝ,
      HasDerivAt (fun η : ℝ ↦ η * Real.exp (-η ^ 2))
        ((1 - 2 * ξ ^ 2) * Real.exp (-ξ ^ 2)) ξ := by
    intro ξ
    convert (hasDerivAt_id' ξ).mul (hu1 ξ) using 1
    ring
  have hderiv_v : deriv (fun η : ℝ ↦ η * Real.exp (-η ^ 2)) =
      fun ξ : ℝ ↦ (1 - 2 * ξ ^ 2) * Real.exp (-ξ ^ 2) := funext fun ξ ↦ (hv1 ξ).deriv
  have hv2 : ∀ ξ : ℝ,
      HasDerivAt (fun η : ℝ ↦ (1 - 2 * η ^ 2) * Real.exp (-η ^ 2))
        ((4 * ξ ^ 3 - 6 * ξ) * Real.exp (-ξ ^ 2)) ξ := by
    intro ξ
    have hpoly : HasDerivAt (fun η : ℝ ↦ 1 - 2 * η ^ 2) (-4 * ξ) ξ := by
      convert (hasDerivAt_const ξ (1 : ℝ)).sub (((hasDerivAt_id' ξ).pow 2).const_mul 2) using 1
      ring
    convert hpoly.mul (hu1 ξ) using 1
    ring
  have hLv : ∀ ξ : ℝ,
      fokkerPlanckOp (fun _ ↦ 1) (fun _ ↦ 1) (fun η ↦ η * Real.exp (-η ^ 2)) ξ =
        (4 * ξ ^ 3 + 2 * ξ ^ 2 - 6 * ξ - 1) * Real.exp (-ξ ^ 2) := by
    intro ξ
    simp only [fokkerPlanckOp_apply, one_mul]
    rw [hderiv_v, (hv2 ξ).deriv]
    ring
  have huLv_eq :
      (fun ξ : ℝ ↦
          Real.exp (-ξ ^ 2) *
            fokkerPlanckOp (fun _ ↦ 1) (fun _ ↦ 1) (fun η ↦ η * Real.exp (-η ^ 2)) ξ) =
        fun ξ : ℝ ↦ (4 * ξ ^ 3 + 2 * ξ ^ 2 - 6 * ξ - 1) * Real.exp (-2 * ξ ^ 2) := by
    ext ξ
    have hexp2 : Real.exp (-ξ ^ 2) * Real.exp (-ξ ^ 2) = Real.exp (-2 * ξ ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hLv ξ]
    calc
      Real.exp (-ξ ^ 2) * ((4 * ξ ^ 3 + 2 * ξ ^ 2 - 6 * ξ - 1) * Real.exp (-ξ ^ 2))
        = (4 * ξ ^ 3 + 2 * ξ ^ 2 - 6 * ξ - 1) * (Real.exp (-ξ ^ 2) * Real.exp (-ξ ^ 2)) := by
          ring
      _ = (4 * ξ ^ 3 + 2 * ξ ^ 2 - 6 * ξ - 1) * Real.exp (-2 * ξ ^ 2) := by rw [hexp2]
  have hLuv_eq :
      (fun ξ : ℝ ↦
          fokkerPlanckOp (fun _ ↦ 1) (fun _ ↦ 1) (fun η ↦ Real.exp (-η ^ 2)) ξ *
            (ξ * Real.exp (-ξ ^ 2))) =
        fun ξ : ℝ ↦ (4 * ξ ^ 3 + 2 * ξ ^ 2 - 2 * ξ) * Real.exp (-2 * ξ ^ 2) := by
    ext ξ
    have hexp2 : Real.exp (-ξ ^ 2) * Real.exp (-ξ ^ 2) = Real.exp (-2 * ξ ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hLu ξ]
    calc
      (4 * ξ ^ 2 + 2 * ξ - 2) * Real.exp (-ξ ^ 2) * (ξ * Real.exp (-ξ ^ 2))
        = (4 * ξ ^ 3 + 2 * ξ ^ 2 - 2 * ξ) * (Real.exp (-ξ ^ 2) * Real.exp (-ξ ^ 2)) := by
          ring
      _ = (4 * ξ ^ 3 + 2 * ξ ^ 2 - 2 * ξ) * Real.exp (-2 * ξ ^ 2) := by rw [hexp2]
  have hint_uLv :
      Integrable (fun ξ : ℝ ↦
        Real.exp (-ξ ^ 2) *
          fokkerPlanckOp (fun _ ↦ 1) (fun _ ↦ 1) (fun η ↦ η * Real.exp (-η ^ 2)) ξ) := by
    rw [huLv_eq]
    refine integrable_of_abs_le_one_add_pow_four_mul_exp (C := 13)
      (by fun_prop) (by norm_num) fun x ↦ ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h0 := abs_pow_le_one_add_pow_four x (by norm_num : 0 ≤ 4)
    have h1 := abs_pow_le_one_add_pow_four x (by norm_num : 1 ≤ 4)
    have h2 := abs_pow_le_one_add_pow_four x (by norm_num : 2 ≤ 4)
    have h3 := abs_pow_le_one_add_pow_four x (by norm_num : 3 ≤ 4)
    have hp :
        |4 * x ^ 3 + 2 * x ^ 2 - 6 * x - 1| ≤ 13 * (1 + x ^ 4) := by
      have htri :
          |4 * x ^ 3 + 2 * x ^ 2 - 6 * x - 1| ≤
            4 * |x| ^ 3 + 2 * x ^ 2 + 6 * |x| + 1 := by
        have h1' : |4 * x ^ 3 + 2 * x ^ 2 - 6 * x - 1| ≤
            |4 * x ^ 3 + 2 * x ^ 2 - 6 * x| + |1| := abs_sub _ _
        have h2' : |4 * x ^ 3 + 2 * x ^ 2 - 6 * x| ≤ |4 * x ^ 3 + 2 * x ^ 2| + |6 * x| :=
          abs_sub _ _
        have h3' : |4 * x ^ 3 + 2 * x ^ 2| ≤ |4 * x ^ 3| + |2 * x ^ 2| := abs_add_le _ _
        simp only [abs_mul, abs_pow] at h1' h2' h3'
        norm_num at h1' h2' h3'
        linarith
      simp only [pow_zero] at h0
      simp only [pow_one] at h1
      rw [sq_abs] at h2
      linarith
    exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
  have hint_Luv :
      Integrable (fun ξ : ℝ ↦
        fokkerPlanckOp (fun _ ↦ 1) (fun _ ↦ 1) (fun η ↦ Real.exp (-η ^ 2)) ξ *
          (ξ * Real.exp (-ξ ^ 2))) := by
    rw [hLuv_eq]
    refine integrable_of_abs_le_one_add_pow_four_mul_exp (C := 8)
      (by fun_prop) (by norm_num) fun x ↦ ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := abs_pow_le_one_add_pow_four x (by norm_num : 1 ≤ 4)
    have h2 := abs_pow_le_one_add_pow_four x (by norm_num : 2 ≤ 4)
    have h3 := abs_pow_le_one_add_pow_four x (by norm_num : 3 ≤ 4)
    have hp :
        |4 * x ^ 3 + 2 * x ^ 2 - 2 * x| ≤ 8 * (1 + x ^ 4) := by
      have htri :
          |4 * x ^ 3 + 2 * x ^ 2 - 2 * x| ≤ 4 * |x| ^ 3 + 2 * x ^ 2 + 2 * |x| := by
        have h2' : |4 * x ^ 3 + 2 * x ^ 2 - 2 * x| ≤ |4 * x ^ 3 + 2 * x ^ 2| + |2 * x| :=
          abs_sub _ _
        have h3' : |4 * x ^ 3 + 2 * x ^ 2| ≤ |4 * x ^ 3| + |2 * x ^ 2| := abs_add_le _ _
        simp only [abs_mul, abs_pow] at h2' h3'
        norm_num at h2' h3'
        linarith
      simp only [pow_one] at h1
      rw [sq_abs] at h2
      linarith [pow_nonneg (sq_nonneg x) 2]
    exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
  refine ⟨hint_uLv, hint_Luv, ?_⟩
  intro hEq
  have hsub_zero :
      ∫ ξ : ℝ,
          (Real.exp (-ξ ^ 2) *
              fokkerPlanckOp (fun _ ↦ 1) (fun _ ↦ 1) (fun η ↦ η * Real.exp (-η ^ 2)) ξ -
            fokkerPlanckOp (fun _ ↦ 1) (fun _ ↦ 1) (fun η ↦ Real.exp (-η ^ 2)) ξ *
              (ξ * Real.exp (-ξ ^ 2))) = 0 := by
    rw [integral_sub hint_uLv hint_Luv, hEq, sub_self]
  have hdiff_eq :
      (fun ξ : ℝ ↦
          Real.exp (-ξ ^ 2) *
              fokkerPlanckOp (fun _ ↦ 1) (fun _ ↦ 1) (fun η ↦ η * Real.exp (-η ^ 2)) ξ -
            fokkerPlanckOp (fun _ ↦ 1) (fun _ ↦ 1) (fun η ↦ Real.exp (-η ^ 2)) ξ *
              (ξ * Real.exp (-ξ ^ 2))) =
        fun ξ : ℝ ↦ (-4 * ξ) * Real.exp (-2 * ξ ^ 2) - Real.exp (-2 * ξ ^ 2) := by
    ext ξ
    have h1 := congrFun huLv_eq ξ
    have h2 := congrFun hLuv_eq ξ
    rw [h1, h2]
    ring
  have hint_deriv : Integrable (fun ξ : ℝ ↦ (-4 * ξ) * Real.exp (-2 * ξ ^ 2)) := by
    have hmul :
        (fun ξ : ℝ ↦ (-4 * ξ) * Real.exp (-2 * ξ ^ 2)) =
          fun ξ : ℝ ↦ (-4) * (ξ * Real.exp (-2 * ξ ^ 2)) := by
      ext ξ
      ring
    rw [hmul]
    exact (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul (-4)
  have hint_gauss : Integrable (fun ξ : ℝ ↦ Real.exp (-2 * ξ ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
  have hd_exp2 : ∀ ξ : ℝ,
      HasDerivAt (fun η : ℝ ↦ Real.exp (-2 * η ^ 2)) ((-4 * ξ) * Real.exp (-2 * ξ ^ 2)) ξ := by
    intro ξ
    have harg : HasDerivAt (fun η : ℝ ↦ -2 * η ^ 2) (-4 * ξ) ξ := by
      convert (((hasDerivAt_id' ξ).pow 2).const_mul (-2)) using 1
      ring
    convert harg.exp using 1
    ring
  have h2sq_top : Filter.Tendsto (fun η : ℝ ↦ 2 * η ^ 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨max 1 b, fun a ha ↦ ?_⟩
    have ha1 : 1 ≤ a := (le_max_left 1 b).trans ha
    have hab : b ≤ a := (le_max_right 1 b).trans ha
    nlinarith
  have htop :
      Filter.Tendsto (fun η : ℝ ↦ Real.exp (-2 * η ^ 2)) Filter.atTop (nhds 0) := by
    have hfn :
        (fun η : ℝ ↦ Real.exp (-2 * η ^ 2)) =
          Real.exp ∘ Neg.neg ∘ (fun η : ℝ ↦ 2 * η ^ 2) := by
      ext η
      simp [neg_mul]
    rw [hfn]
    exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp h2sq_top)
  have h2sq_bot : Filter.Tendsto (fun η : ℝ ↦ 2 * η ^ 2) Filter.atBot Filter.atTop := by
    rw [Filter.tendsto_atBot_atTop]
    intro b
    refine ⟨-max 1 b, fun a ha ↦ ?_⟩
    have ha1 : 1 ≤ -a := by linarith [le_max_left 1 b]
    have hab : b ≤ -a := by linarith [le_max_right 1 b]
    nlinarith
  have hbot :
      Filter.Tendsto (fun η : ℝ ↦ Real.exp (-2 * η ^ 2)) Filter.atBot (nhds 0) := by
    have hfn :
        (fun η : ℝ ↦ Real.exp (-2 * η ^ 2)) =
          Real.exp ∘ Neg.neg ∘ (fun η : ℝ ↦ 2 * η ^ 2) := by
      ext η
      simp [neg_mul]
    rw [hfn]
    exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp h2sq_bot)
  have hint_zero : ∫ ξ : ℝ, (-4 * ξ) * Real.exp (-2 * ξ ^ 2) = 0 := by
    have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto hd_exp2 hint_deriv hbot htop
    simpa using h
  have hsub_val :
      ∫ ξ : ℝ, ((-4 * ξ) * Real.exp (-2 * ξ ^ 2) - Real.exp (-2 * ξ ^ 2)) =
        -√(Real.pi / 2) := by
    rw [integral_sub hint_deriv hint_gauss, hint_zero, integral_gaussian 2, zero_sub]
  rw [hdiff_eq, hsub_val] at hsub_zero
  have hpos : 0 < √(Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
  linarith

end Papers.arxiv_2601_06638


module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick E. Farrell, Josef Málek, Ondřej
   Souček, Umberto Zerbinati, "A kinetic interpretation of thermomechanical restrictions of
   continua", arXiv:2602.21384 (v1), https://arxiv.org/abs/2602.21384. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21384.AppendixChapmanEnskog
public import Papers.arxiv_2602_21384.ChapmanEnskogEoS
public import Papers.arxiv_2602_21384.BalanceLawsAndHTheorem
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Euler and Navier–Stokes–Fourier Closures and Selection Criteria

Formalizes Section 6 (`paper.tex:777–935`) and the Appendix A Euler solvability Remark
(`paper.tex:1243–1245`) of `arXiv:2602.21384v2`: zeroth-order Euler closures, non-uniqueness
counterexamples and Remark 10 pressure/traceless analysis, first-order BGK entropy production
asymptotic, Onsager linear irreversible thermodynamic selection, Remark 11 non-linear
counterexample, Rajagopal–Srinivasa primal/dual maximum entropy production selection, Remark 12
Stokes hypothesis, Knudsen-number backward compatibility, and Euler solvability from the
first-order Chapman–Enskog equation.

## Main declarations

- `eulerStress`, `bgkEntropyProduction_localMaxwellian`, `euler_clausiusDuhem_zero`,
  `euler_selection_ce`.
- `counterexampleStress`, `counterexampleHeatFlux`, `isSymm_counterexampleStress`,
  `counterexample_clausiusDuhem_zero`, `counterexample_nonunique`,
  `mechanicalPressure_counterexampleStress`, `counterexample_pressure_selection_kn2`,
  `tracelessCounterexampleStress`, `tracelessCounterexampleStress_eq`,
  `tracelessCounterexampleHeatFlux`, `tracelessCounterexample_properties`.
- `bgkEntropyProduction_firstOrder_asymptotic`,
  `exists_nonvacuous_bgkEntropyProduction_asymptotic`.
- `euler_selection_linear_irreversible`, `nsf_selection_linear_irreversible`,
  `alternativeClosureStress`, `alternativeClosureHeatFlux`, `isSymm_alternativeClosureStress`,
  `alternativeClosure_clausiusDuhem`, `alternativeClosure_nonunique`.
- `quadDissipationAff`, `quadDissipationFlux`, `admissibleAff`, `admissibleFlux`,
  `rajagopalSrinivasa_nsf_primal_unique`, `rajagopalSrinivasa_nsf_dual_unique`,
  `quadDissipationAff_pure_volumetric`, `tendsto_nsf_to_euler_kn`,
  `euler_equations_of_firstOrder_ce_solvability`.

## Source correspondence

- `paper.tex` (`arXiv:2602.21384v2`), Section 6 and Appendix A Remark
  (`paper.tex:1243–1245`).

## Formalization Notes

- Appendix A Remark (`paper.tex:1244`) prints `\eqref{eq:balance_law_mass}` twice instead of
  mass and momentum `\eqref{eq:balance_momentum}`; `euler_equations_of_firstOrder_ce_solvability`
  establishes the mass, momentum, and internal-energy Euler equations.
-/

public section

namespace Papers.arxiv_2602_21384

open MeasureTheory Matrix Real Asymptotics Filter Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "ev" => Filter.Eventually.of_forall
local notation "dev" => Elasticity.deviatoric

private noncomputable def eVec (j : Fin 3) : V3 := EuclideanSpace.single j 1

private lemma frob_smul_left (r : ℝ) (A B : Mat3) : ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]

private lemma frob_smul_right (r : ℝ) (A B : Mat3) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frob_smul_left, real_inner_comm]

private lemma frob_one (A : Mat3) : ⟪(1 : Mat3), A⟫_ℝ = A.trace := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace]
  simp [Matrix.one_apply, Fin.sum_univ_three]

private lemma frob_symm_strain_eq {S : Mat3} (hS : S.IsSymm) (H : Mat3) :
    ⟪S, H⟫_ℝ = ⟪S, Matrix.infinitesimalStrain H⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.infinitesimalStrain_apply, Fin.sum_univ_three,
    hS.apply 0 1, hS.apply 0 2, hS.apply 1 2]
  ring

/-! ### Section 6.1: Zeroth-Order (Euler) Closures and Non-Uniqueness -/

/-- Vanishing of the zeroth-order BGK entropy production $\xi^{(0)} = 0$ at local equilibrium
(`paper.tex:787`). -/
theorem bgkEntropyProduction_localMaxwellian (kB τ m ρ : ℝ) (u : V3) (e : ℝ) :
    bgkEntropyProduction kB τ (localMaxwellian m ρ u e) (localMaxwellian m ρ u e) = 0 := by
  simp [bgkEntropyProduction_apply]

/-- Compressible Euler Cauchy stress tensor $\mathbb{T}^{(0)} = -p \mathbb{I}$ (`\label{euler}`,
`paper.tex:790`). -/
noncomputable def eulerStress (p : ℝ) : Mat3 := (-p) • 1

theorem eulerStress_def (p : ℝ) : eulerStress p = (-p) • (1 : Mat3) := by rfl

@[simp, grind =]
theorem eulerStress_apply (p : ℝ) (i j : Fin 3) :
    eulerStress p i j = (-p) * (1 : Mat3) i j := by rfl

/-- Symmetry of the Euler Cauchy stress tensor $\mathbb{T}^{(0)} = -p\mathbb{I}$. -/
theorem isSymm_eulerStress (p : ℝ) : (eulerStress p).IsSymm :=
  Matrix.isSymm_one.smul (-p)

/-- Mechanical pressure of `eulerStress p` equals `-p`. -/
theorem mechanicalPressure_eulerStress (p : ℝ) : mechanicalPressure (eulerStress p) = -p := by
  rw [mechanicalPressure_apply, eulerStress_def, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  ring

/-- The compressible Euler constitutive pair $(\mathbb{T}^{(0)}, \vec{Q}^{(0)}) = (-p\mathbb{I}, 0)$
satisfies the Clausius–Duhem equality with zero dissipation (`\label{euler}`, `paper.tex:789–792`).
-/
theorem euler_clausiusDuhem_zero (p θ : ℝ) (D : Mat3) (gradTheta : V3) :
    ⟪eulerStress p + p • (1 : Mat3), D⟫_ℝ - ⟪(0 : V3), θ⁻¹ • gradTheta⟫_ℝ = 0 := by
  rw [eulerStress_def, neg_smul, neg_add_cancel, inner_zero_left, inner_zero_left, sub_zero]

/-- Classical Chapman–Enskog selection of the Euler closures (`\label{selec:CE}`,
`paper.tex:808–821`). -/
theorem euler_selection_ce {m ρ e : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (he : 0 < e) (kB τ Rs θ p : ℝ)
    (u : V3) (he_eq : e = (3 / 2 : ℝ) * Rs * θ) (hp : p = (2 / 3 : ℝ) * ρ * e) :
    cauchyStress m u (localMaxwellian m ρ u e) = eulerStress p ∧
    p = idealGasPressure Rs θ ρ ∧
    (cauchyStress m u (localMaxwellian m ρ u e)).IsSymm ∧
    heatFlux m u (localMaxwellian m ρ u e) = 0 ∧
    entropyFlux kB u (localMaxwellian m ρ u e) = 0 ∧
    bgkEntropyProduction kB τ (localMaxwellian m ρ u e) (localMaxwellian m ρ u e) = 0 := by
  have hp_ideal : p = idealGasPressure Rs θ ρ := by
    rw [hp, he_eq, idealGasPressure_apply]; ring
  refine ⟨?_, hp_ideal, isSymm_cauchyStress m u _, heatFlux_localMaxwellian he m ρ u, ?_,
    bgkEntropyProduction_localMaxwellian kB τ m ρ u e⟩
  · rw [cauchyStress_localMaxwellian hm.ne' he ρ u, eulerStress_def, hp]
  · rw [entropyFlux_localMaxwellian_eq_heatFlux hm hρ he kB u,
      heatFlux_localMaxwellian he m ρ u, smul_zero]

/-- Non-unique zeroth-order stress counterexample
$\mathbb{T}^{(0)} = -p \mathbb{I} - \alpha \nabla \theta \otimes \nabla \theta$
(`\label{eq:counterexample}`, `paper.tex:798`). -/
noncomputable def counterexampleStress (p α : ℝ) (gradTheta : V3) : Mat3 :=
  (-p) • 1 - α • vecOuter gradTheta gradTheta

theorem counterexampleStress_def (p α : ℝ) (gradTheta : V3) :
    counterexampleStress p α gradTheta = (-p) • (1 : Mat3) - α • vecOuter gradTheta gradTheta :=
  by rfl

@[simp, grind =]
theorem counterexampleStress_apply (p α : ℝ) (gradTheta : V3) (i j : Fin 3) :
    counterexampleStress p α gradTheta i j =
      (-p) * (1 : Mat3) i j - α * vecOuter gradTheta gradTheta i j := by rfl

/-- Non-unique zeroth-order heat flux counterexample
$\vec{Q}^{(0)} = -\alpha \theta \mathbb{D} \nabla \theta$ (`\label{eq:counterexample}`,
`paper.tex:798`). -/
noncomputable def counterexampleHeatFlux (α θ : ℝ) (D : Mat3) (gradTheta : V3) : V3 :=
  (-α * θ) • D.toEuclideanLin gradTheta

theorem counterexampleHeatFlux_def (α θ : ℝ) (D : Mat3) (gradTheta : V3) :
    counterexampleHeatFlux α θ D gradTheta = (-α * θ) • D.toEuclideanLin gradTheta := by rfl

@[simp, grind =]
theorem counterexampleHeatFlux_apply (α θ : ℝ) (D : Mat3) (gradTheta : V3) (i : Fin 3) :
    counterexampleHeatFlux α θ D gradTheta i =
      (-α * θ) * (D.toEuclideanLin gradTheta) i := by rfl

/-- Symmetry of `counterexampleStress`. -/
theorem isSymm_counterexampleStress (p α : ℝ) (gradTheta : V3) :
    (counterexampleStress p α gradTheta).IsSymm :=
  (Matrix.isSymm_one.smul (-p)).sub ((isSymm_vecOuter_self gradTheta).smul α)

/-- Exact vanishing of the Clausius–Duhem entropy production for the non-unique counterexample
`\eqref{eq:counterexample}` (`paper.tex:796–801`). -/
theorem counterexample_clausiusDuhem_zero {p α θ : ℝ} {D : Mat3} (hθ : θ ≠ 0) (gradTheta : V3) :
    ⟪counterexampleStress p α gradTheta + p • (1 : Mat3), D⟫_ℝ -
      ⟪counterexampleHeatFlux α θ D gradTheta, θ⁻¹ • gradTheta⟫_ℝ = 0 := by
  rw [counterexampleStress_def, counterexampleHeatFlux_def,
    show (-p) • (1 : Mat3) - α • vecOuter gradTheta gradTheta + p • (1 : Mat3) =
      -(α • vecOuter gradTheta gradTheta) by ext i j; simp; ring,
    inner_neg_left, frob_smul_left, frobenius_inner_vecOuter,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (D.toEuclideanLin gradTheta) gradTheta]
  field_simp; ring

/-- Non-uniqueness of `\eqref{eq:counterexample}` relative to the Euler closures for $\alpha \neq 0$
and $\nabla \theta \neq 0$. -/
theorem counterexample_nonunique {p α θ : ℝ} {D : Mat3} {gradTheta : V3} (hα : α ≠ 0)
    (hg : gradTheta ≠ 0) :
    counterexampleStress p α gradTheta ≠ eulerStress p ∧
    (θ ≠ 0 → D.toEuclideanLin gradTheta ≠ 0 → counterexampleHeatFlux α θ D gradTheta ≠ 0) := by
  refine ⟨fun heq ↦ ?_, fun hθ hDg ↦ ?_⟩
  · have hvec : vecOuter gradTheta gradTheta = 0 := by
      have h1 : α • vecOuter gradTheta gradTheta = 0 := by
        have hdiff := congrArg (· - eulerStress p) heq
        rw [counterexampleStress_def, eulerStress_def] at hdiff
        ext i j
        have hij := congrArg (fun M : Mat3 ↦ M i j) hdiff
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
        linarith
      exact (smul_eq_zero.mp h1).resolve_left hα
    have hnorm : ‖gradTheta‖ ^ 2 = 0 := by rw [← trace_vecOuter_self, hvec, Matrix.trace_zero]
    exact hg (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  · rw [counterexampleHeatFlux_def]
    exact smul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hα) hθ) hDg

/-- Mechanical pressure discrepancy $\hat{p} + p = -\frac{\alpha}{3} \lVert \nabla \theta \rVert^2$
for `\eqref{eq:counterexample}` (Remark 10, `paper.tex:829`). -/
theorem mechanicalPressure_counterexampleStress (p α : ℝ) (gradTheta : V3) :
    mechanicalPressure (counterexampleStress p α gradTheta) + p =
      -(α / 3 : ℝ) * ‖gradTheta‖ ^ 2 := by
  rw [mechanicalPressure_apply, counterexampleStress_def, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, trace_vecOuter_self]
  simp only [smul_eq_mul, Nat.cast_ofNat]; ring

/-- Remark 10 (`\label{selec:KT}`, `paper.tex:826–831`): if $\hat{p} + p =
\mathcal{O}(\mathrm{Kn}^2)$ along `\eqref{eq:counterexample}` with $\nabla \theta \neq 0$,
then $\alpha = \mathcal{O}(\mathrm{Kn}^2)$. -/
theorem counterexample_pressure_selection_kn2 {p α : ℝ → ℝ} {gradTheta : V3} (hg : gradTheta ≠ 0)
    (hO : (fun Kn ↦ mechanicalPressure (counterexampleStress (p Kn) (α Kn) gradTheta) + p Kn)
      =O[𝓝 0] (fun Kn ↦ Kn ^ 2)) :
    α =O[𝓝 0] (fun Kn ↦ Kn ^ 2) := by
  have hnorm : -(‖gradTheta‖ ^ 2 / 3) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)) (by norm_num))
  have hrew : (fun Kn ↦ mechanicalPressure (counterexampleStress (p Kn) (α Kn) gradTheta) + p Kn) =
      fun Kn ↦ -(‖gradTheta‖ ^ 2 / 3) * α Kn := by
    ext Kn; rw [mechanicalPressure_counterexampleStress]; ring
  have hrew2 : (fun Kn ↦ (-(‖gradTheta‖ ^ 2 / 3))⁻¹ * (-(‖gradTheta‖ ^ 2 / 3) * α Kn)) = α := by
    ext Kn; field_simp
  rw [hrew] at hO
  rw [← hrew2]
  exact hO.const_mul_left _

/-- Traceless variant of the non-unique stress counterexample (Remark 10, `paper.tex:835`). -/
noncomputable def tracelessCounterexampleStress (p α : ℝ) (gradTheta : V3) : Mat3 :=
  (-p) • 1 - α • dev (vecOuter gradTheta gradTheta)

theorem tracelessCounterexampleStress_def (p α : ℝ) (gradTheta : V3) :
    tracelessCounterexampleStress p α gradTheta =
      (-p) • (1 : Mat3) - α • dev (vecOuter gradTheta gradTheta) := by rfl

@[simp, grind =]
theorem tracelessCounterexampleStress_apply (p α : ℝ) (gradTheta : V3) (i j : Fin 3) :
    tracelessCounterexampleStress p α gradTheta i j =
      (-p) * (1 : Mat3) i j - α * dev (vecOuter gradTheta gradTheta) i j := by rfl

/-- Explicit expansion of `tracelessCounterexampleStress` (`paper.tex:835`). -/
theorem tracelessCounterexampleStress_eq (p α : ℝ) (gradTheta : V3) :
    tracelessCounterexampleStress p α gradTheta =
      (-p) • (1 : Mat3) - α • vecOuter gradTheta gradTheta +
        (α / 3 * ‖gradTheta‖ ^ 2) • (1 : Mat3) := by
  ext i j
  simp only [tracelessCounterexampleStress_apply, Elasticity.deviatoric_apply, Fintype.card_fin,
    Nat.cast_ofNat, trace_vecOuter_self, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- Deviatoric heat-flux counterexample (Remark 10, `paper.tex:835`). -/
noncomputable def tracelessCounterexampleHeatFlux (α θ : ℝ) (D : Mat3) (gradTheta : V3) : V3 :=
  (-α * θ) • (dev D).toEuclideanLin gradTheta

theorem tracelessCounterexampleHeatFlux_def (α θ : ℝ) (D : Mat3) (gradTheta : V3) :
    tracelessCounterexampleHeatFlux α θ D gradTheta =
      (-α * θ) • (dev D).toEuclideanLin gradTheta := by rfl

@[simp, grind =]
theorem tracelessCounterexampleHeatFlux_apply (α θ : ℝ) (D : Mat3) (gradTheta : V3) (i : Fin 3) :
    tracelessCounterexampleHeatFlux α θ D gradTheta i =
      (-α * θ) * ((dev D).toEuclideanLin gradTheta) i := by rfl

/-- Properties of the traceless counterexample (`paper.tex:833–838`): symmetric, identical
mechanical pressure `-p` for every `α`, zero Clausius–Duhem dissipation, and distinct from Euler.
-/
theorem tracelessCounterexample_properties (p α θ : ℝ) (D : Mat3) (gradTheta : V3) :
    (tracelessCounterexampleStress p α gradTheta).IsSymm ∧
    mechanicalPressure (tracelessCounterexampleStress p α gradTheta) = -p ∧
    (D.IsSymm → θ ≠ 0 →
      ⟪tracelessCounterexampleStress p α gradTheta + p • (1 : Mat3), D⟫_ℝ -
        ⟪tracelessCounterexampleHeatFlux α θ D gradTheta, θ⁻¹ • gradTheta⟫_ℝ = 0) ∧
    (α ≠ 0 → gradTheta ≠ 0 → tracelessCounterexampleStress p α gradTheta ≠ eulerStress p) := by
  refine ⟨(Matrix.isSymm_one.smul (-p)).sub
      ((Elasticity.isSymm_deviatoric (isSymm_vecOuter_self gradTheta)).smul α), ?_,
    fun _ hθ ↦ ?_, fun hα hg heq ↦ ?_⟩
  · rw [mechanicalPressure_apply, tracelessCounterexampleStress_def, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, Elasticity.trace_deviatoric, Matrix.trace_one,
      Fintype.card_fin]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    ring
  · rw [tracelessCounterexampleStress_def, tracelessCounterexampleHeatFlux_def,
      show (-p) • (1 : Mat3) - α • dev (vecOuter gradTheta gradTheta) + p • (1 : Mat3) =
        -(α • dev (vecOuter gradTheta gradTheta)) by ext i j; simp; ring,
      inner_neg_left, frob_smul_left, Elasticity.frobenius_inner_deviatoric_left,
      ← Elasticity.frobenius_inner_deviatoric_right, frobenius_inner_vecOuter,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_comm ((dev D).toEuclideanLin gradTheta) gradTheta]
    field_simp
    ring
  · have hdev : dev (vecOuter gradTheta gradTheta) = 0 := by
      have h1 : α • dev (vecOuter gradTheta gradTheta) = 0 := by
        have hdiff := congrArg (· - eulerStress p) heq
        rw [tracelessCounterexampleStress_def, eulerStress_def] at hdiff
        ext i j
        have hij := congrArg (fun M : Mat3 ↦ M i j) hdiff
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
        linarith
      exact (smul_eq_zero.mp h1).resolve_left hα
    have hnorm_vec : ‖vecOuter gradTheta gradTheta‖ ^ 2 = ‖gradTheta‖ ^ 4 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [vecOuter_apply, Fin.sum_univ_three]
      rw [show ‖gradTheta‖ ^ 4 = (‖gradTheta‖ ^ 2) ^ 2 by ring, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three]
      ring
    have hdev_norm :=
      Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric (vecOuter gradTheta gradTheta)
    rw [hdev, norm_zero, zero_pow two_ne_zero, add_zero, hnorm_vec, trace_vecOuter_self,
      Fintype.card_fin] at hdev_norm
    norm_num at hdev_norm
    have hpos : 0 < ‖gradTheta‖ ^ 4 := pow_pos (norm_pos_iff.mpr hg) 4
    linarith

/-! ### Section 6.2: First-Order BGK Entropy Production Asymptotic -/

private lemma pert_integrabilities {m ρ e M : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (he : 0 < e)
    {u : V3} {f1 : V3 → ℝ} (hmeas : Measurable f1)
    (hM : ∀ v, |f1 v| ≤ M * localMaxwellian m ρ u e v) :
    Integrable f1 ∧ Integrable (fun v ↦ f1 v • v) ∧ Integrable (fun v ↦ ‖v‖ ^ 2 * f1 v) ∧
      Integrable (fun v ↦ f1 v * Real.log (localMaxwellian m ρ u e v)) := by
  have hf0 := integrable_localMaxwellian he m ρ u
  have hf0w2 := integrable_norm_peculiar_sq_localMaxwellian he m ρ u
  have hf0_pos := localMaxwellian_pos hm hρ he u
  have hf1_m : AEStronglyMeasurable f1 volume := hmeas.aestronglyMeasurable
  have hMnn : 0 ≤ M := by
    have h0 := hM 0
    exact nonneg_of_mul_nonneg_left ((abs_nonneg (f1 0)).trans h0) (hf0_pos 0)
  have hint0 : Integrable f1 :=
    (hf0.const_mul M).mono' hf1_m (ev fun v ↦ by rw [Real.norm_eq_abs]; exact hM v)
  have hint1 : Integrable (fun v ↦ f1 v • v) := by
    refine ((hf0.const_mul (M * (1 + ‖u‖))).add (hf0w2.const_mul M)).mono'
      (hf1_m.smul measurable_id.aestronglyMeasurable) (ev fun v ↦ ?_)
    have hnv : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by simpa using norm_add_le (v - u) u
    have hnw : ‖v - u‖ ≤ 1 + ‖v - u‖ ^ 2 := by nlinarith [sq_nonneg (‖v - u‖ - 1 / 2)]
    rw [norm_smul, Real.norm_eq_abs]
    have hf0n : 0 ≤ localMaxwellian m ρ u e v := (hf0_pos v).le
    calc
      |f1 v| * ‖v‖ ≤ (M * localMaxwellian m ρ u e v) * (1 + ‖v - u‖ ^ 2 + ‖u‖) :=
        mul_le_mul (hM v) (by linarith) (norm_nonneg _) (mul_nonneg hMnn hf0n)
      _ = M * (1 + ‖u‖) * localMaxwellian m ρ u e v +
          M * (‖v - u‖ ^ 2 * localMaxwellian m ρ u e v) := by ring
  have hint2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f1 v) := by
    refine ((hf0w2.const_mul (2 * M)).add (hf0.const_mul (2 * M * ‖u‖ ^ 2))).mono'
      ((continuous_norm.pow 2).measurable.aestronglyMeasurable.mul hf1_m) (ev fun v ↦ ?_)
    have hnv : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by simpa using norm_add_le (v - u) u
    have hnv2 : ‖v‖ ^ 2 ≤ 2 * ‖v - u‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
      nlinarith [sq_nonneg (‖v - u‖ - ‖u‖), norm_nonneg v]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
    have hf0n : 0 ≤ localMaxwellian m ρ u e v := (hf0_pos v).le
    calc
      ‖v‖ ^ 2 * |f1 v| ≤ (2 * ‖v - u‖ ^ 2 + 2 * ‖u‖ ^ 2) * (M * localMaxwellian m ρ u e v) :=
        mul_le_mul hnv2 (hM v) (abs_nonneg _) (by positivity)
      _ = 2 * M * (‖v - u‖ ^ 2 * localMaxwellian m ρ u e v) +
          2 * M * ‖u‖ ^ 2 * localMaxwellian m ρ u e v := by ring
  have hf0_cont : Continuous (localMaxwellian m ρ u e) := by
    rw [funext (localMaxwellian_apply m ρ u e)]; fun_prop
  set γ : ℝ := Real.log (ρ / m) - (3 / 2 : ℝ) * Real.log ((4 / 3 : ℝ) * Real.pi * e)
  have hint_log : Integrable (fun v ↦ f1 v * Real.log (localMaxwellian m ρ u e v)) := by
    refine ((hf0.const_mul (M * |γ|)).add (hf0w2.const_mul (M / ((4 / 3 : ℝ) * e)))).mono'
      (hf1_m.mul (Real.measurable_log.comp hf0_cont.measurable).aestronglyMeasurable)
      (ev fun v ↦ ?_)
    have hlog_bd : |Real.log (localMaxwellian m ρ u e v)| ≤
        |γ| + ‖v - u‖ ^ 2 / ((4 / 3 : ℝ) * e) := by
      rw [log_localMaxwellian hm hρ he u v]
      exact (abs_sub γ _).trans (by
        rw [abs_of_nonneg (div_nonneg (sq_nonneg ‖v - u‖) (by positivity))])
    rw [Real.norm_eq_abs, abs_mul]
    have hf0n : 0 ≤ localMaxwellian m ρ u e v := (hf0_pos v).le
    calc
      |f1 v| * |Real.log (localMaxwellian m ρ u e v)|
        ≤ (M * localMaxwellian m ρ u e v) * (|γ| + ‖v - u‖ ^ 2 / ((4 / 3 : ℝ) * e)) :=
          mul_le_mul (hM v) hlog_bd (abs_nonneg _) (mul_nonneg hMnn hf0n)
      _ = M * |γ| * localMaxwellian m ρ u e v +
          M / ((4 / 3 : ℝ) * e) * (‖v - u‖ ^ 2 * localMaxwellian m ρ u e v) := by ring
  exact ⟨hint0, hint1, hint2, hint_log⟩

private lemma log_one_add_rem_bound {t : ℝ} (ht : |t| ≤ 1 / 2) :
    0 < 1 + t ∧ |Real.log (1 + t) - t| ≤ 2 * t ^ 2 := by
  have hp : 0 < 1 + t := by linarith [(abs_le.mp ht).1]
  have h12 : (1 / 2 : ℝ) ≤ 1 + t := by linarith [(abs_le.mp ht).1]
  have hub : Real.log (1 + t) ≤ t := by linarith [Real.log_le_sub_one_of_pos hp]
  have hlb : t / (1 + t) ≤ Real.log (1 + t) := by
    have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hlog_inv
    have hrewrite : (1 + t)⁻¹ - 1 = -(t / (1 + t)) := by
      have hp0 := hp.ne'; field_simp; ring
    linarith
  have hdiff : t - Real.log (1 + t) ≤ 2 * t ^ 2 := by
    have h1 : t - t / (1 + t) = t ^ 2 / (1 + t) := by
      have hp0 := hp.ne'; field_simp; ring
    have h2 : t ^ 2 / (1 + t) ≤ 2 * t ^ 2 := by rw [div_le_iff₀ hp]; nlinarith [sq_nonneg t]
    linarith
  exact ⟨hp, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma integrable_sq_div_f0 {m ρ e : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (he : 0 < e)
    (kB : ℝ) (u : V3) {f1 : V3 → ℝ} (hmeas : Measurable f1) {M : ℝ}
    (hM : ∀ v, |f1 v| ≤ M * localMaxwellian m ρ u e v) :
    Integrable (fun v ↦ kB * (f1 v) ^ 2 / localMaxwellian m ρ u e v) := by
  set f0 := localMaxwellian m ρ u e
  have hf0_pos := localMaxwellian_pos hm hρ he u
  have hf0_int := integrable_localMaxwellian he m ρ u
  have hf0_cont : Continuous f0 := by
    dsimp [f0]; rw [funext (localMaxwellian_apply m ρ u e)]; fun_prop
  refine (hf0_int.const_mul (|kB| * M ^ 2)).mono'
    (((hmeas.pow_const 2).const_mul kB).div hf0_cont.measurable).aestronglyMeasurable
    (ev fun v ↦ ?_)
  have hf0n : 0 < f0 v := hf0_pos v
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hf0n, div_le_iff₀ hf0n]
  calc
    |kB| * |f1 v| ^ 2 ≤ |kB| * (M * f0 v) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hM v) 2) (abs_nonneg kB)
    _ = |kB| * M ^ 2 * f0 v * f0 v := by ring

/-- First-order BGK entropy production asymptotic `\eqref{eq:aux}`–`\eqref{eq:aux1}`
(`paper.tex:868–876`):
$\xi^{(1)} = \frac{\mathrm{Kn}^2}{\tau} \int_{\mathbb{R}^3} k_B \frac{(f^{(1)})^2}{f^{(0)}}\,dv
+ \mathcal{O}(\mathrm{Kn}^3)$ as $\mathrm{Kn} \to 0$. -/
theorem bgkEntropyProduction_firstOrder_asymptotic {m ρ e : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (he : 0 < e) {kB τ : ℝ} (u : V3) {f1 : V3 → ℝ}
    (hsolv : HasZeroHydroMoments f1) (hmeas : Measurable f1)
    (hbdd : ∃ M > 0, ∀ v, |f1 v| ≤ M * localMaxwellian m ρ u e v) :
    (fun Kn : ℝ ↦
        bgkEntropyProduction kB τ (fun v ↦ localMaxwellian m ρ u e v + Kn * f1 v)
          (localMaxwellian m ρ u e) -
        (Kn ^ 2 / τ) * ∫ v, kB * (f1 v) ^ 2 / localMaxwellian m ρ u e v) =O[𝓝 0]
      (fun Kn ↦ Kn ^ 3) := by
  rcases hbdd with ⟨M, hM_pos, hM⟩
  set f0 := localMaxwellian m ρ u e
  have hf0_pos := localMaxwellian_pos hm hρ he u
  have hf0_int := integrable_localMaxwellian he m ρ u
  have hf0_cont : Continuous f0 := by
    dsimp [f0]; rw [funext (localMaxwellian_apply m ρ u e)]; fun_prop
  obtain ⟨hint0, hint1, hint2, hint_log⟩ := pert_integrabilities hm hρ he hmeas hM
  have hint_sq : Integrable (fun v ↦ kB * (f1 v) ^ 2 / f0 v) :=
    integrable_sq_div_f0 hm hρ he kB u hmeas hM
  have hz_log : (∫ v, kB * (f1 v * Real.log (f0 v))) = 0 := by
    rw [integral_const_mul,
      hsolv.integral_mul_log_localMaxwellian_eq_zero hm hρ he hint0 hint1 hint2 u, mul_zero]
  refine IsBigO.of_bound (|τ|⁻¹ * (2 * |kB| * M ^ 3 * ∫ v, f0 v)) ?_
  filter_upwards [Icc_mem_nhds (neg_neg_of_pos (by positivity : 0 < 1 / (2 * M)))
    (by positivity : 0 < 1 / (2 * M))] with Kn hKn
  have htv : ∀ v, |Kn * f1 v / f0 v| ≤ 1 / 2 := fun v ↦ by
    rw [abs_div, abs_mul, abs_of_pos (hf0_pos v), div_le_iff₀ (hf0_pos v)]
    exact (mul_le_mul (abs_le.mpr hKn) (hM v) (abs_nonneg _) (by positivity)).trans_eq
      (by dsimp [f0]; field_simp)
  set rem : V3 → ℝ := fun v ↦ Real.log (1 + Kn * f1 v / f0 v) - Kn * f1 v / f0 v
  have hrem_bd : ∀ v, |kB * f1 v * rem v| ≤ (2 * |kB| * M ^ 3 * Kn ^ 2) * f0 v := fun v ↦ by
    obtain ⟨_, hrem⟩ := log_one_add_rem_bound (htv v)
    have hq_bd : |Kn * f1 v / f0 v| ≤ |Kn| * M := by
      rw [abs_div, abs_mul, abs_of_pos (hf0_pos v), div_le_iff₀ (hf0_pos v)]
      exact (mul_le_mul_of_nonneg_left (hM v) (abs_nonneg _)).trans_eq (by ring)
    have hrem2 : |rem v| ≤ 2 * Kn ^ 2 * M ^ 2 :=
      hrem.trans (by
        have hsq : (Kn * f1 v / f0 v) ^ 2 ≤ Kn ^ 2 * M ^ 2 := by
          simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hq_bd 2
        linarith)
    rw [abs_mul, abs_mul]
    calc
      |kB| * |f1 v| * |rem v| ≤ |kB| * (M * f0 v) * (2 * Kn ^ 2 * M ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hM v) (abs_nonneg kB)) hrem2 (abs_nonneg _)
          (mul_nonneg (abs_nonneg kB) (mul_nonneg hM_pos.le (hf0_pos v).le))
      _ = 2 * |kB| * M ^ 3 * Kn ^ 2 * f0 v := by ring
  have hrem_meas : Measurable rem :=
    (Real.measurable_log.comp
      (measurable_const.add ((hmeas.const_mul Kn).div hf0_cont.measurable))).sub
      ((hmeas.const_mul Kn).div hf0_cont.measurable)
  have hint_rem : Integrable (fun v ↦ kB * f1 v * rem v) :=
    (hf0_int.const_mul (2 * |kB| * M ^ 3 * Kn ^ 2)).mono'
      ((hmeas.const_mul kB).mul hrem_meas).aestronglyMeasurable
      (ev fun v ↦ by rw [Real.norm_eq_abs]; exact hrem_bd v)
  have hsplit : (fun v ↦ kB * ((f0 v + Kn * f1 v) - f0 v) * Real.log (f0 v + Kn * f1 v)) =
      fun v ↦ Kn * ((kB * (f1 v * Real.log (f0 v)) + Kn * (kB * (f1 v) ^ 2 / f0 v)) +
        kB * f1 v * rem v) := by
    ext v
    have hp1 : (1 + Kn * f1 v / f0 v) ≠ 0 := (log_one_add_rem_bound (htv v)).1.ne'
    have hf00 : f0 v ≠ 0 := (hf0_pos v).ne'
    rw [show f0 v + Kn * f1 v = f0 v * (1 + Kn * f1 v / f0 v) by field_simp,
      Real.log_mul hf00 hp1]
    dsimp [rem]; field_simp; ring
  have h1 : Integrable (fun v ↦ kB * (f1 v * Real.log (f0 v))) := hint_log.const_mul kB
  have h2 : Integrable (fun v ↦ Kn * (kB * (f1 v) ^ 2 / f0 v)) := hint_sq.const_mul Kn
  have h12 : Integrable (fun v ↦ kB * (f1 v * Real.log (f0 v)) +
      Kn * (kB * (f1 v) ^ 2 / f0 v)) := h1.add h2
  rw [bgkEntropyProduction_eq_inv_tau_integral, hsplit, integral_const_mul,
    integral_add h12 hint_rem, integral_add h1 h2, hz_log, zero_add, integral_const_mul,
    show (1 / τ) * (Kn * ((Kn * ∫ v, kB * (f1 v) ^ 2 / f0 v) + ∫ v, kB * f1 v * rem v)) -
        Kn ^ 2 / τ * ∫ v, kB * (f1 v) ^ 2 / f0 v =
      (Kn / τ) * ∫ v, kB * f1 v * rem v by ring,
    Real.norm_eq_abs, abs_mul, abs_div, Real.norm_eq_abs, abs_pow]
  have hint_bd : |∫ v, kB * f1 v * rem v| ≤ (2 * |kB| * M ^ 3 * Kn ^ 2) * ∫ v, f0 v :=
    (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hint_rem.norm (hf0_int.const_mul _) (ev fun v ↦ hrem_bd v)).trans_eq
        (integral_const_mul _ _))
  calc
    |Kn| / |τ| * |∫ v, kB * f1 v * rem v|
      ≤ |Kn| / |τ| * ((2 * |kB| * M ^ 3 * Kn ^ 2) * ∫ v, f0 v) :=
        mul_le_mul_of_nonneg_left hint_bd (div_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = |τ|⁻¹ * (2 * |kB| * M ^ 3 * ∫ v, f0 v) * |Kn| ^ 3 := by
        rw [← sq_abs Kn]; ring

/-- Joint non-vacuity corollary instantiating `bgkEntropyProduction_firstOrder_asymptotic` via
`exists_nonzero_bounded_solvable_perturbation`, including strict positivity of the leading
$\mathrm{Kn}^2$ coefficient for $k_B, \tau > 0$. -/
theorem exists_nonvacuous_bgkEntropyProduction_asymptotic {m ρ e : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (he : 0 < e) {kB τ : ℝ} (hkB : 0 < kB) (hτ : 0 < τ) (u : V3) :
    ∃ f1 : V3 → ℝ, f1 ≠ 0 ∧ HasZeroHydroMoments f1 ∧
      0 < (1 / τ) * ∫ v, kB * (f1 v) ^ 2 / localMaxwellian m ρ u e v ∧
      (fun Kn : ℝ ↦
          bgkEntropyProduction kB τ (fun v ↦ localMaxwellian m ρ u e v + Kn * f1 v)
            (localMaxwellian m ρ u e) -
          (Kn ^ 2 / τ) * ∫ v, kB * (f1 v) ^ 2 / localMaxwellian m ρ u e v) =O[𝓝 0]
        (fun Kn ↦ Kn ^ 3) := by
  obtain ⟨f1, hne, hsolv, hcont, hmeas, hbdd⟩ :=
    exists_nonzero_bounded_solvable_perturbation hm hρ he u
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hne
  have hf0_pos := localMaxwellian_pos hm hρ he u
  have hf0_cont : Continuous (localMaxwellian m ρ u e) := by
    rw [funext (localMaxwellian_apply m ρ u e)]; fun_prop
  have hint : Integrable (fun v ↦ kB * (f1 v) ^ 2 / localMaxwellian m ρ u e v) :=
    integrable_sq_div_f0 hm hρ he kB u hmeas hbdd
  have hcont_int : Continuous (fun v ↦ kB * (f1 v) ^ 2 / localMaxwellian m ρ u e v) :=
    ((hcont.pow 2).const_mul kB).div hf0_cont fun v ↦ (hf0_pos v).ne'
  have hnn_int : 0 ≤ fun v ↦ kB * (f1 v) ^ 2 / localMaxwellian m ρ u e v :=
    fun v ↦ div_nonneg (mul_nonneg hkB.le (sq_nonneg _)) (hf0_pos v).le
  have hne_int : kB * (f1 v₀) ^ 2 / localMaxwellian m ρ u e v₀ ≠ 0 :=
    div_ne_zero (mul_ne_zero hkB.ne' (pow_ne_zero 2 hv₀)) (hf0_pos v₀).ne'
  have hpos_int : 0 < ∫ v, kB * (f1 v) ^ 2 / localMaxwellian m ρ u e v :=
    integral_pos_of_integrable_nonneg_ne_zero hcont_int hint hnn_int hne_int
  exact ⟨f1, hne, hsolv, mul_pos (one_div_pos.mpr hτ) hpos_int,
    bgkEntropyProduction_firstOrder_asymptotic hm hρ he u hsolv hmeas ⟨1, one_pos, hbdd⟩⟩

/-! ### Section 6.2: Linear Irreversible Thermodynamic Selection and Remark 11 -/

/-- Selection Procedure 1 (`\label{selec:NC}`, `paper.tex:803–806`): Onsager-symmetric linear
constitutive relations `(L₁, L₂)` with zero dissipation for all symmetric velocity-gradient and
thermal affinities vanish identically. -/
theorem euler_selection_linear_irreversible (L₁ : Mat3 × V3 →ₗ[ℝ] Mat3)
    (L₂ : Mat3 × V3 →ₗ[ℝ] V3) (hSymmOut : ∀ D A, D.IsSymm → (L₁ (D, A)).IsSymm)
    (hOnsager : ∀ D₁ D₂ A₁ A₂, D₁.IsSymm → D₂.IsSymm →
      ⟪L₁ (D₁, A₁), D₂⟫_ℝ + ⟪L₂ (D₁, A₁), A₂⟫_ℝ =
        ⟪D₁, L₁ (D₂, A₂)⟫_ℝ + ⟪A₁, L₂ (D₂, A₂)⟫_ℝ)
    (hZero : ∀ D A, D.IsSymm → ⟪L₁ (D, A), D⟫_ℝ + ⟪L₂ (D, A), A⟫_ℝ = 0)
    {D : Mat3} (hD : D.IsSymm) (A : V3) :
    L₁ (D, A) = 0 ∧ L₂ (D, A) = 0 := by
  have hbilin : ∀ D₂ A₂, D₂.IsSymm →
      ⟪L₁ (D, A), D₂⟫_ℝ + ⟪L₂ (D, A), A₂⟫_ℝ = 0 := fun D₂ A₂ hD₂ ↦ by
    have hq1 := hZero D A hD
    have hq2 := hZero D₂ A₂ hD₂
    have hq12 := hZero (D + D₂) (A + A₂) (hD.add hD₂)
    have hL1 : L₁ (D + D₂, A + A₂) = L₁ (D, A) + L₁ (D₂, A₂) := by
      rw [← Prod.mk_add_mk, map_add]
    have hL2 : L₂ (D + D₂, A + A₂) = L₂ (D, A) + L₂ (D₂, A₂) := by
      rw [← Prod.mk_add_mk, map_add]
    rw [hL1, hL2, inner_add_left, inner_add_right, inner_add_right, inner_add_left,
      inner_add_right, inner_add_right] at hq12
    have hsym := hOnsager D D₂ A A₂ hD hD₂
    rw [real_inner_comm (L₁ (D₂, A₂)) D, real_inner_comm (L₂ (D₂, A₂)) A] at hsym
    linarith
  refine ⟨?_, ?_⟩
  · have h1 := hbilin (L₁ (D, A)) 0 (hSymmOut D A hD)
    rw [inner_zero_right, add_zero, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]
      at h1
    exact h1
  · have h2 := hbilin 0 (L₂ (D, A)) Matrix.isSymm_zero
    rw [inner_zero_right, zero_add, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]
      at h2
    exact h2

/-- Selection Procedure 1 (`\label{selec:NC}`, `paper.tex:894–900`): Onsager-symmetric linear
constitutive relations `(L₁, L₂)` matching the first-order quadratic entropy production uniquely
select the compressible Newtonian and Fourier closures `\eqref{eq:ns-closures}`. -/
theorem nsf_selection_linear_irreversible (L₁ : Mat3 × V3 →ₗ[ℝ] Mat3) (L₂ : Mat3 × V3 →ₗ[ℝ] V3)
    (ν κ θ : ℝ) (hθ : θ ≠ 0) (hSymmOut : ∀ D A, D.IsSymm → (L₁ (D, A)).IsSymm)
    (hOnsager : ∀ D₁ D₂ A₁ A₂, D₁.IsSymm → D₂.IsSymm →
      ⟪L₁ (D₁, A₁), D₂⟫_ℝ + ⟪L₂ (D₁, A₁), A₂⟫_ℝ =
        ⟪D₁, L₁ (D₂, A₂)⟫_ℝ + ⟪A₁, L₂ (D₂, A₂)⟫_ℝ)
    (hDiss : ∀ D A, D.IsSymm →
      ⟪L₁ (D, A), D⟫_ℝ + ⟪L₂ (D, A), A⟫_ℝ = 2 * ν * ‖dev D‖ ^ 2 + κ * θ * ‖A‖ ^ 2)
    {D : Mat3} (hD : D.IsSymm) (gradTheta : V3) :
    L₁ (D, (-θ⁻¹) • gradTheta) = (2 * ν) • dev D ∧
    L₂ (D, (-θ⁻¹) • gradTheta) = (-κ) • gradTheta := by
  let M₁ : Mat3 × V3 →ₗ[ℝ] Mat3 :=
    { toFun := fun p ↦ L₁ p - (2 * ν) • dev p.1
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, map_add, Elasticity.deviatoric_add, smul_add]; abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, map_smul, Elasticity.deviatoric_smul, smul_sub, smul_comm c,
          RingHom.id_apply] }
  let M₂ : Mat3 × V3 →ₗ[ℝ] V3 :=
    { toFun := fun p ↦ L₂ p - (κ * θ) • p.2
      map_add' := fun p q ↦ by simp only [Prod.snd_add, map_add, smul_add]; abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_snd, map_smul, smul_sub, smul_comm c, RingHom.id_apply] }
  have hM_symm : ∀ D₁ A₁, D₁.IsSymm → (M₁ (D₁, A₁)).IsSymm := fun D₁ A₁ hD₁ ↦
    (hSymmOut D₁ A₁ hD₁).sub ((Elasticity.isSymm_deviatoric hD₁).smul (2 * ν))
  have hM_onsager : ∀ D₁ D₂ A₁ A₂, D₁.IsSymm → D₂.IsSymm →
      ⟪M₁ (D₁, A₁), D₂⟫_ℝ + ⟪M₂ (D₁, A₁), A₂⟫_ℝ =
        ⟪D₁, M₁ (D₂, A₂)⟫_ℝ + ⟪A₁, M₂ (D₂, A₂)⟫_ℝ := fun D₁ D₂ A₁ A₂ hD₁ hD₂ ↦ by
    simp only [M₁, M₂, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_sub_right,
      frob_smul_left, frob_smul_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hsym := hOnsager D₁ D₂ A₁ A₂ hD₁ hD₂
    have hdev : ⟪dev D₁, D₂⟫_ℝ = ⟪D₁, dev D₂⟫_ℝ := by
      rw [Elasticity.frobenius_inner_deviatoric_left,
        ← Elasticity.frobenius_inner_deviatoric_right]
    rw [hdev]
    linarith
  have hM_zero : ∀ D₁ A₁, D₁.IsSymm → ⟪M₁ (D₁, A₁), D₁⟫_ℝ + ⟪M₂ (D₁, A₁), A₁⟫_ℝ = 0 :=
    fun D₁ A₁ hD₁ ↦ by
      simp only [M₁, M₂, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, frob_smul_left,
        inner_smul_left, RCLike.conj_to_real]
      rw [Elasticity.frobenius_inner_deviatoric_left, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
      have hd := hDiss D₁ A₁ hD₁
      linarith
  obtain ⟨h1, h2⟩ := euler_selection_linear_irreversible M₁ M₂ hM_symm hM_onsager hM_zero hD
    ((-θ⁻¹) • gradTheta)
  refine ⟨sub_eq_zero.mp h1, ?_⟩
  rw [show L₂ (D, (-θ⁻¹) • gradTheta) = (κ * θ) • ((-θ⁻¹) • gradTheta) from sub_eq_zero.mp h2,
    smul_smul]
  congr 1
  field_simp

/-- Nonlinear alternative stress closure (`\label{eq:alternative_closure}`, `paper.tex:907`). -/
noncomputable def alternativeClosureStress (p ν α : ℝ) (D : Mat3) (gradTheta : V3) : Mat3 :=
  (-p) • 1 + (2 * ν) • dev D - α • vecOuter gradTheta gradTheta

theorem alternativeClosureStress_def (p ν α : ℝ) (D : Mat3) (gradTheta : V3) :
    alternativeClosureStress p ν α D gradTheta =
      (-p) • (1 : Mat3) + (2 * ν) • dev D - α • vecOuter gradTheta gradTheta := by rfl

@[simp, grind =]
theorem alternativeClosureStress_apply (p ν α : ℝ) (D : Mat3) (gradTheta : V3) (i j : Fin 3) :
    alternativeClosureStress p ν α D gradTheta i j =
      (-p) * (1 : Mat3) i j + (2 * ν) * dev D i j - α * vecOuter gradTheta gradTheta i j :=
  by rfl

/-- Nonlinear alternative heat-flux closure (`\label{eq:alternative_closure}`, `paper.tex:909`).
-/
noncomputable def alternativeClosureHeatFlux (κ α θ : ℝ) (D : Mat3) (gradTheta : V3) : V3 :=
  (-κ) • gradTheta - (α * θ) • D.toEuclideanLin gradTheta

theorem alternativeClosureHeatFlux_def (κ α θ : ℝ) (D : Mat3) (gradTheta : V3) :
    alternativeClosureHeatFlux κ α θ D gradTheta =
      (-κ) • gradTheta - (α * θ) • D.toEuclideanLin gradTheta := by rfl

@[simp, grind =]
theorem alternativeClosureHeatFlux_apply (κ α θ : ℝ) (D : Mat3) (gradTheta : V3) (i : Fin 3) :
    alternativeClosureHeatFlux κ α θ D gradTheta i =
      (-κ) * gradTheta i - (α * θ) * (D.toEuclideanLin gradTheta) i := by rfl

/-- Symmetry of `alternativeClosureStress` when `D.IsSymm`. -/
theorem isSymm_alternativeClosureStress (p ν α : ℝ) {D : Mat3} (hD : D.IsSymm)
    (gradTheta : V3) : (alternativeClosureStress p ν α D gradTheta).IsSymm :=
  ((Matrix.isSymm_one.smul (-p)).add ((Elasticity.isSymm_deviatoric hD).smul (2 * ν))).sub
    ((isSymm_vecOuter_self gradTheta).smul α)

/-- Remark 11 (`\label{eq:alternative_closure}`, `paper.tex:902–912`): `alternativeClosureStress`
and `alternativeClosureHeatFlux` satisfy the exact first-order Clausius–Duhem production
$2\nu\lVert\mathbb{D}^d\rVert^2 + \kappa \lVert\nabla\theta\rVert^2/\theta$. -/
theorem alternativeClosure_clausiusDuhem {p ν κ α θ : ℝ} {D : Mat3} (hθ : θ ≠ 0)
    (gradTheta : V3) :
    ⟪alternativeClosureStress p ν α D gradTheta + p • (1 : Mat3), D⟫_ℝ -
      ⟪alternativeClosureHeatFlux κ α θ D gradTheta, θ⁻¹ • gradTheta⟫_ℝ =
      2 * ν * ‖dev D‖ ^ 2 + κ * (‖gradTheta‖ ^ 2 / θ) := by
  rw [alternativeClosureStress_def, alternativeClosureHeatFlux_def,
    show (-p) • (1 : Mat3) + (2 * ν) • dev D - α • vecOuter gradTheta gradTheta +
      p • (1 : Mat3) = (2 * ν) • dev D - α • vecOuter gradTheta gradTheta by
      ext i j; simp; ring,
    inner_sub_left, frob_smul_left, frob_smul_left, Elasticity.frobenius_inner_deviatoric_left,
    real_inner_self_eq_norm_sq, frobenius_inner_vecOuter]
  simp only [inner_sub_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, real_inner_comm (D.toEuclideanLin gradTheta) gradTheta]
  field_simp
  ring

/-- Non-uniqueness of Remark 11 relative to `\eqref{eq:ns-closures}` for $\alpha \neq 0$ and
$\nabla\theta \neq 0$. -/
theorem alternativeClosure_nonunique {p ν κ α θ : ℝ} {D : Mat3} {gradTheta : V3} (hα : α ≠ 0)
    (hg : gradTheta ≠ 0) :
    alternativeClosureStress p ν α D gradTheta ≠ (-p) • (1 : Mat3) + (2 * ν) • dev D ∧
    (θ ≠ 0 → D.toEuclideanLin gradTheta ≠ 0 →
      alternativeClosureHeatFlux κ α θ D gradTheta ≠ (-κ) • gradTheta) := by
  refine ⟨fun heq ↦ ?_, fun hθ hDg heq ↦ ?_⟩
  · have hvec : vecOuter gradTheta gradTheta = 0 := by
      have h1 : α • vecOuter gradTheta gradTheta = 0 := by
        have hdiff := congrArg (· - ((-p) • (1 : Mat3) + (2 * ν) • dev D)) heq
        rw [alternativeClosureStress_def] at hdiff
        linear_combination (norm := (ext i j; simp)) -hdiff
      exact (smul_eq_zero.mp h1).resolve_left hα
    have hnorm : ‖gradTheta‖ ^ 2 = 0 := by
      rw [← trace_vecOuter_self, hvec, Matrix.trace_zero]
    exact hg (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  · have h1 : (α * θ) • D.toEuclideanLin gradTheta = 0 := by
      have hdiff := congrArg (· - (-κ) • gradTheta) heq
      rw [alternativeClosureHeatFlux_def, sub_sub_cancel_left, sub_self, neg_eq_zero] at hdiff
      exact hdiff
    exact hDg ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero hα hθ))

/-! ### Section 6.2: Rajagopal–Srinivasa Maximum Entropy Production & Backward Compatibility -/

/-- Quadratic entropy production potential in the thermodynamic affinities $(\mathbb{D}^d, A_q)$
(`paper.tex:880, 916`). -/
noncomputable def quadDissipationAff (ν κ θ : ℝ) (Dd : Mat3) (Aq : V3) : ℝ :=
  2 * ν * ‖Dd‖ ^ 2 + κ * θ * ‖Aq‖ ^ 2

theorem quadDissipationAff_def (ν κ θ : ℝ) (Dd : Mat3) (Aq : V3) :
    quadDissipationAff ν κ θ Dd Aq = 2 * ν * ‖Dd‖ ^ 2 + κ * θ * ‖Aq‖ ^ 2 := by rfl

@[simp, grind =]
theorem quadDissipationAff_apply (ν κ θ : ℝ) (Dd : Mat3) (Aq : V3) :
    quadDissipationAff ν κ θ Dd Aq = 2 * ν * ‖Dd‖ ^ 2 + κ * θ * ‖Aq‖ ^ 2 := by rfl

/-- Dual quadratic entropy production potential in the thermodynamic fluxes
$(\mathbb{T}^d, \vec{Q})$ (`paper.tex:917`). -/
noncomputable def quadDissipationFlux (ν κ θ : ℝ) (Sd : Mat3) (Q : V3) : ℝ :=
  (2 * ν)⁻¹ * ‖Sd‖ ^ 2 + (κ * θ)⁻¹ * ‖Q‖ ^ 2

theorem quadDissipationFlux_def (ν κ θ : ℝ) (Sd : Mat3) (Q : V3) :
    quadDissipationFlux ν κ θ Sd Q = (2 * ν)⁻¹ * ‖Sd‖ ^ 2 + (κ * θ)⁻¹ * ‖Q‖ ^ 2 := by rfl

@[simp, grind =]
theorem quadDissipationFlux_apply (ν κ θ : ℝ) (Sd : Mat3) (Q : V3) :
    quadDissipationFlux ν κ θ Sd Q = (2 * ν)⁻¹ * ‖Sd‖ ^ 2 + (κ * θ)⁻¹ * ‖Q‖ ^ 2 := by rfl

/-- Primal Rajagopal–Srinivasa feasible affinity set at fixed fluxes `(S, Q)`. -/
def admissibleAff (ν κ θ : ℝ) (S : Mat3) (Q : V3) : Set (Mat3 × V3) :=
  { p : Mat3 × V3 |
    p.1.IsSymm ∧ p.1.trace = 0 ∧ quadDissipationAff ν κ θ p.1 p.2 = ⟪S, p.1⟫_ℝ + ⟪Q, p.2⟫_ℝ }

theorem admissibleAff_def (ν κ θ : ℝ) (S : Mat3) (Q : V3) :
    admissibleAff ν κ θ S Q =
      { p : Mat3 × V3 | p.1.IsSymm ∧ p.1.trace = 0 ∧
        quadDissipationAff ν κ θ p.1 p.2 = ⟪S, p.1⟫_ℝ + ⟪Q, p.2⟫_ℝ } := by rfl

@[simp, grind =]
theorem mem_admissibleAff_iff (ν κ θ : ℝ) (S : Mat3) (Q : V3) (p : Mat3 × V3) :
    p ∈ admissibleAff ν κ θ S Q ↔
      p.1.IsSymm ∧ p.1.trace = 0 ∧
        quadDissipationAff ν κ θ p.1 p.2 = ⟪S, p.1⟫_ℝ + ⟪Q, p.2⟫_ℝ := by rfl

/-- Dual Rajagopal–Srinivasa feasible flux set at fixed affinities `(D, Aq)`. -/
def admissibleFlux (ν κ θ : ℝ) (D : Mat3) (Aq : V3) : Set (Mat3 × V3) :=
  { q : Mat3 × V3 |
    q.1.IsSymm ∧ q.1.trace = 0 ∧ quadDissipationFlux ν κ θ q.1 q.2 = ⟪q.1, D⟫_ℝ + ⟪q.2, Aq⟫_ℝ }

theorem admissibleFlux_def (ν κ θ : ℝ) (D : Mat3) (Aq : V3) :
    admissibleFlux ν κ θ D Aq =
      { q : Mat3 × V3 | q.1.IsSymm ∧ q.1.trace = 0 ∧
        quadDissipationFlux ν κ θ q.1 q.2 = ⟪q.1, D⟫_ℝ + ⟪q.2, Aq⟫_ℝ } := by rfl

@[simp, grind =]
theorem mem_admissibleFlux_iff (ν κ θ : ℝ) (D : Mat3) (Aq : V3) (q : Mat3 × V3) :
    q ∈ admissibleFlux ν κ θ D Aq ↔
      q.1.IsSymm ∧ q.1.trace = 0 ∧
        quadDissipationFlux ν κ θ q.1 q.2 = ⟪q.1, D⟫_ℝ + ⟪q.2, Aq⟫_ℝ := by rfl

private lemma quad_complete_sq_mat {a : ℝ} (ha : a ≠ 0) (X Y : Mat3) :
    a * ‖X - a⁻¹ • Y‖ ^ 2 = a * ‖X‖ ^ 2 - 2 * ⟪Y, X⟫_ℝ + a⁻¹ * ‖Y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, frob_smul_left, frob_smul_right]
  rw [real_inner_comm X Y]
  field_simp
  ring

private lemma quad_complete_sq_vec {a : ℝ} (ha : a ≠ 0) (x y : V3) :
    a * ‖x - a⁻¹ • y‖ ^ 2 = a * ‖x‖ ^ 2 - 2 * ⟪y, x⟫_ℝ + a⁻¹ * ‖y‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm x y, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  field_simp

/-- Selection Procedure 3, primal formulation (`paper.tex:914–919`): maximizing
`quadDissipationAff ν κ θ` over `admissibleAff ν κ θ S Q` uniquely selects
$D^d = (2\nu)^{-1} S$ and $A_q = (\kappa\theta)^{-1} Q$. -/
theorem rajagopalSrinivasa_nsf_primal_unique {ν κ θ : ℝ} (hν : 0 < ν) (hκ : 0 < κ) (hθ : 0 < θ)
    {S : Mat3} (hS : S.IsSymm) (hStr : S.trace = 0) (Q : V3) (Dd : Mat3) (Aq : V3) :
    ((Dd, Aq) ∈ admissibleAff ν κ θ S Q ∧
      ∀ p ∈ admissibleAff ν κ θ S Q,
        quadDissipationAff ν κ θ p.1 p.2 ≤ quadDissipationAff ν κ θ Dd Aq) ↔
      Dd = (2 * ν)⁻¹ • S ∧ Aq = (κ * θ)⁻¹ • Q := by
  set a : ℝ := 2 * ν
  set b : ℝ := κ * θ
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hstar_mem : (a⁻¹ • S, b⁻¹ • Q) ∈ admissibleAff ν κ θ S Q := by
    refine ⟨hS.smul _, by simp [hStr], ?_⟩
    dsimp only
    rw [quadDissipationAff_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, frob_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    dsimp [a, b]
    field_simp
  have hbound : ∀ p ∈ admissibleAff ν κ θ S Q,
      quadDissipationAff ν κ θ p.1 p.2 =
        (a⁻¹ * ‖S‖ ^ 2 + b⁻¹ * ‖Q‖ ^ 2) -
          (a * ‖p.1 - a⁻¹ • S‖ ^ 2 + b * ‖p.2 - b⁻¹ • Q‖ ^ 2) := fun p hp ↦ by
    rcases (mem_admissibleAff_iff ν κ θ S Q p).mp hp with ⟨_, _, hcon⟩
    have h1 := quad_complete_sq_mat ha.ne' p.1 S
    have h2 := quad_complete_sq_vec hb.ne' p.2 Q
    rw [quadDissipationAff_apply] at hcon ⊢
    dsimp [a, b] at hcon h1 h2 ⊢
    linarith
  have hstar_val :
      quadDissipationAff ν κ θ (a⁻¹ • S) (b⁻¹ • Q) = a⁻¹ * ‖S‖ ^ 2 + b⁻¹ * ‖Q‖ ^ 2 := by
    have h := hbound _ hstar_mem
    dsimp only at h
    simpa using h
  constructor
  · rintro ⟨hmem, hmax⟩
    have hle := hmax _ hstar_mem
    dsimp only at hle
    rw [hbound _ hmem, hstar_val] at hle
    dsimp only at hle
    have ha0 : a * ‖Dd - a⁻¹ • S‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Aq - b⁻¹ • Q‖]
    have hb0 : b * ‖Aq - b⁻¹ • Q‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Dd - a⁻¹ • S‖]
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ha0).resolve_left
      ha.ne'))), sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hb0).resolve_left hb.ne')))⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨hstar_mem, fun p hp ↦ ?_⟩
    rw [hbound _ hp, hstar_val]
    nlinarith [sq_nonneg ‖p.1 - a⁻¹ • S‖, sq_nonneg ‖p.2 - b⁻¹ • Q‖]

/-- Selection Procedure 3, dual formulation (`paper.tex:917`): maximizing
`quadDissipationFlux ν κ θ` over `admissibleFlux ν κ θ D Aq` uniquely selects
$S^d = 2\nu \mathbb{D}^d$ and $\vec{Q} = \kappa\theta A_q$ (recovering `\eqref{eq:ns-closures}`). -/
theorem rajagopalSrinivasa_nsf_dual_unique {ν κ θ : ℝ} (hν : 0 < ν) (hκ : 0 < κ) (hθ : 0 < θ)
    {D : Mat3} (hD : D.IsSymm) (Aq : V3) (Sd : Mat3) (Q : V3) :
    ((Sd, Q) ∈ admissibleFlux ν κ θ D Aq ∧
      ∀ q ∈ admissibleFlux ν κ θ D Aq,
        quadDissipationFlux ν κ θ q.1 q.2 ≤ quadDissipationFlux ν κ θ Sd Q) ↔
      Sd = (2 * ν) • dev D ∧ Q = (κ * θ) • Aq := by
  set a : ℝ := (2 * ν)⁻¹
  set b : ℝ := (κ * θ)⁻¹
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hstar_mem : (a⁻¹ • dev D, b⁻¹ • Aq) ∈ admissibleFlux ν κ θ D Aq := by
    refine ⟨(Elasticity.isSymm_deviatoric hD).smul _,
      by simp [Elasticity.trace_deviatoric], ?_⟩
    dsimp only
    rw [quadDissipationFlux_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, frob_smul_left, inner_smul_left, RCLike.conj_to_real,
      Elasticity.frobenius_inner_deviatoric_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    dsimp [a, b]
    field_simp
  have hbound : ∀ q ∈ admissibleFlux ν κ θ D Aq,
      quadDissipationFlux ν κ θ q.1 q.2 =
        (a⁻¹ * ‖dev D‖ ^ 2 + b⁻¹ * ‖Aq‖ ^ 2) -
          (a * ‖q.1 - a⁻¹ • dev D‖ ^ 2 + b * ‖q.2 - b⁻¹ • Aq‖ ^ 2) := fun q hq ↦ by
    rcases (mem_admissibleFlux_iff ν κ θ D Aq q).mp hq with ⟨_, htr, hcon⟩
    have hdev_q : ⟪q.1, D⟫_ℝ = ⟪dev D, q.1⟫_ℝ := by
      conv_lhs =>
        rw [← Elasticity.deviatoric_eq_self_iff.mpr htr, Elasticity.frobenius_inner_deviatoric_left,
          ← Elasticity.frobenius_inner_deviatoric_right, real_inner_comm]
    have h1 := quad_complete_sq_mat ha.ne' q.1 (dev D)
    have h2 := quad_complete_sq_vec hb.ne' q.2 Aq
    rw [hdev_q, quadDissipationFlux_apply] at hcon
    rw [quadDissipationFlux_apply]
    dsimp [a, b] at hcon h1 h2 ⊢
    rw [real_inner_comm Aq q.2] at hcon
    linarith
  have hstar_val :
      quadDissipationFlux ν κ θ (a⁻¹ • dev D) (b⁻¹ • Aq) =
        a⁻¹ * ‖dev D‖ ^ 2 + b⁻¹ * ‖Aq‖ ^ 2 := by
    have h := hbound _ hstar_mem
    dsimp only at h
    simpa using h
  have ha_inv : a⁻¹ = 2 * ν := inv_inv (2 * ν)
  have hb_inv : b⁻¹ = κ * θ := inv_inv (κ * θ)
  constructor
  · rintro ⟨hmem, hmax⟩
    have hle := hmax _ hstar_mem
    dsimp only at hle
    rw [hbound _ hmem, hstar_val] at hle
    dsimp only at hle
    have ha0 : a * ‖Sd - a⁻¹ • dev D‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Q - b⁻¹ • Aq‖]
    have hb0 : b * ‖Q - b⁻¹ • Aq‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Sd - a⁻¹ • dev D‖]
    rw [← ha_inv, ← hb_inv]
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ha0).resolve_left
      ha.ne'))), sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hb0).resolve_left hb.ne')))⟩
  · rintro ⟨rfl, rfl⟩
    rw [← ha_inv, ← hb_inv]
    refine ⟨hstar_mem, fun q hq ↦ ?_⟩
    rw [hbound _ hq, hstar_val]
    nlinarith [sq_nonneg ‖q.1 - a⁻¹ • dev D‖, sq_nonneg ‖q.2 - b⁻¹ • Aq‖]

/-- Remark 12 (`paper.tex:920–923`): pure volumetric velocity gradients $D = c\mathbb{I}$ have zero
deviatoric part and zero `quadDissipationAff`, whereas `mechanicalPressure_newtonianStress` shows
Stokes' hypothesis $\hat{p} = -p$ holds for $c \neq 0$ iff $\zeta = 0$. -/
theorem quadDissipationAff_pure_volumetric (c ν κ θ p ζ : ℝ) :
    dev (c • (1 : Mat3)) = 0 ∧
    quadDissipationAff ν κ θ (dev (c • (1 : Mat3))) 0 = 0 ∧
    mechanicalPressure (newtonianStress p ν ζ (c • (1 : Mat3))) = -p + 3 * c * ζ ∧
    (c ≠ 0 → (mechanicalPressure (newtonianStress p ν ζ (c • (1 : Mat3))) = -p ↔ ζ = 0)) := by
  have hdev : dev (c • (1 : Mat3)) = 0 := by
    rw [Elasticity.deviatoric_smul, Elasticity.deviatoric_one, smul_zero]
  have htr : (c • (1 : Mat3)).trace = 3 * c := by
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    ring
  obtain ⟨hp, hiff⟩ := mechanicalPressure_newtonianStress p ν ζ (c • (1 : Mat3))
  refine ⟨hdev, by simp [quadDissipationAff_apply, hdev], by rw [hp, htr]; ring, fun hc ↦ ?_⟩
  exact hiff (by rw [htr]; exact mul_ne_zero (by norm_num) hc)

/-- Selection Procedure 4 (`\label{selec:BK}`, `paper.tex:925–934`): under $\tau = \mathrm{Kn} \,
\tilde{\tau}$, the first-order Navier–Stokes–Fourier stress, heat flux, and entropy production
converge as $\mathrm{Kn} \to 0$ to the Euler stress, zero heat flux, and zero dissipation. -/
theorem tendsto_nsf_to_euler_kn (p τTilde Rs θ : ℝ) (D : Mat3) (gradTheta : V3) :
    Tendsto (fun Kn ↦ (-p) • (1 : Mat3) + (2 * bgkViscosity (Kn * τTilde) p) • dev D)
      (𝓝 0) (𝓝 (eulerStress p)) ∧
    Tendsto (fun Kn ↦ (-bgkConductivity Rs (Kn * τTilde) p) • gradTheta) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun Kn ↦
        2 * bgkViscosity (Kn * τTilde) p * ‖dev D‖ ^ 2 +
          bgkConductivity Rs (Kn * τTilde) p * (‖gradTheta‖ ^ 2 / θ))
      (𝓝 0) (𝓝 0) := by
  have h1 : Continuous (fun Kn ↦ (-p) • (1 : Mat3) + (2 * (Kn * τTilde * p)) • dev D) := by
    fun_prop
  have h2 : Continuous (fun Kn ↦ (-((5 / 2 : ℝ) * Rs * (Kn * τTilde) * p)) • gradTheta) := by
    fun_prop
  have h3 : Continuous (fun Kn ↦
      2 * (Kn * τTilde * p) * ‖dev D‖ ^ 2 +
        ((5 / 2 : ℝ) * Rs * (Kn * τTilde) * p) * (‖gradTheta‖ ^ 2 / θ)) := by
    fun_prop
  refine ⟨?_, ?_, ?_⟩
  · simpa [bgkViscosity_apply, eulerStress_def] using h1.tendsto 0
  · simpa [bgkConductivity_apply] using h2.tendsto 0
  · simpa [bgkViscosity_apply, bgkConductivity_apply] using h3.tendsto 0

/-! ### Appendix A Remark: Compressible Euler Equations from First-Order Solvability -/

private lemma kineticDerivScalar_log_localMaxwellian_eq {m : ℝ} {ρ e : V3 → ℝ → ℝ}
    {u : V3 → ℝ → V3} {x : V3} {t : ℝ} (v : V3) (hm : 0 < m) (hρ_pos : 0 < ρ x t)
    (he_pos : 0 < e x t) (hρ_x : DifferentiableAt ℝ (fun y ↦ ρ y t) x)
    (hρ_t : DifferentiableAt ℝ (ρ x) t) (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_t : DifferentiableAt ℝ (u x) t) (he_x : DifferentiableAt ℝ (fun y ↦ e y t) x)
    (he_t : DifferentiableAt ℝ (e x) t) :
    kineticDerivScalar v (fun y s ↦ Real.log (localMaxwellian m (ρ y s) (u y s) (e y s) v)) x t =
      (materialDerivScalar u ρ x t / ρ x t -
          (3 / (2 * e x t)) * materialDerivScalar u e x t) +
        (3 * materialDerivScalar u e x t / (4 * (e x t) ^ 2)) * ‖v - u x t‖ ^ 2 +
        (3 / (2 * e x t)) *
          ⟪vecOuter (v - u x t) (v - u x t),
            Matrix.infinitesimalStrain (Matrix.deformationMatrix (fun y ↦ u y t) x)⟫_ℝ +
        ⟪v - u x t,
          (3 / (2 * e x t)) • materialDerivVec u u x t +
            (ρ x t)⁻¹ • spatialGradScalar (fun y ↦ ρ y t) x -
            (3 / (2 * e x t)) • spatialGradScalar (fun y ↦ e y t) x⟫_ℝ +
        ‖v - u x t‖ ^ 2 *
          ⟪v - u x t, (3 / (4 * (e x t) ^ 2)) • spatialGradScalar (fun y ↦ e y t) x⟫_ℝ := by
  set w := v - u x t
  set H := Matrix.deformationMatrix (fun y ↦ u y t) x
  set gRho := spatialGradScalar (fun y ↦ ρ y t) x
  set gE := spatialGradScalar (fun y ↦ e y t) x
  have hρ0 := hρ_pos.ne'; have he0 := he_pos.ne'
  have hlog_t : (fun s ↦ Real.log (localMaxwellian m (ρ x s) (u x s) (e x s) v)) =ᶠ[𝓝 t]
      fun s ↦ Real.log (ρ x s / m) - (3 / 2 : ℝ) * Real.log ((4 / 3 : ℝ) * Real.pi * e x s) -
        ‖v - u x s‖ ^ 2 / ((4 / 3 : ℝ) * e x s) := by
    filter_upwards [hρ_t.continuousAt.eventually (lt_mem_nhds hρ_pos),
      he_t.continuousAt.eventually (lt_mem_nhds he_pos)] with s hρs hes
    exact log_localMaxwellian hm hρs hes (u x s) v
  have hlog_x : (fun y ↦ Real.log (localMaxwellian m (ρ y t) (u y t) (e y t) v)) =ᶠ[𝓝 x]
      fun y ↦ Real.log (ρ y t / m) - (3 / 2 : ℝ) * Real.log ((4 / 3 : ℝ) * Real.pi * e y t) -
        ‖v - u y t‖ ^ 2 / ((4 / 3 : ℝ) * e y t) := by
    filter_upwards [hρ_x.continuousAt.eventually (lt_mem_nhds hρ_pos),
      he_x.continuousAt.eventually (lt_mem_nhds he_pos)] with y hρy hey
    exact log_localMaxwellian hm hρy hey (u y t) v
  have hdt : deriv (fun s ↦ Real.log (localMaxwellian m (ρ x s) (u x s) (e x s) v)) t =
      deriv (ρ x) t / ρ x t - (3 / (2 * e x t)) * deriv (e x) t +
        (3 / (2 * e x t)) * ⟪w, deriv (u x) t⟫_ℝ +
        (3 * ‖w‖ ^ 2 / (4 * (e x t) ^ 2)) * deriv (e x) t := by
    have hd1 : HasDerivAt (fun s ↦ Real.log (ρ x s / m)) (deriv (ρ x) t / ρ x t) t := by
      convert (hρ_t.hasDerivAt.div_const m).log (div_pos hρ_pos hm).ne' using 1; field_simp
    have hd2 : HasDerivAt (fun s ↦ (3 / 2 : ℝ) * Real.log ((4 / 3 : ℝ) * Real.pi * e x s))
        ((3 / (2 * e x t)) * deriv (e x) t) t := by
      convert ((he_t.hasDerivAt.const_mul ((4 / 3 : ℝ) * Real.pi)).log
        (by positivity)).const_mul (3 / 2 : ℝ) using 1; field_simp
    have hdn : HasDerivAt (fun s ↦ ‖v - u x s‖ ^ 2) (-2 * ⟪w, deriv (u x) t⟫_ℝ) t := by
      convert (hu_t.hasDerivAt.const_sub v).norm_sq using 1; rw [inner_neg_right]; ring
    have hd3 : HasDerivAt (fun s ↦ ‖v - u x s‖ ^ 2 / ((4 / 3 : ℝ) * e x s))
        (-(3 / (2 * e x t)) * ⟪w, deriv (u x) t⟫_ℝ -
          (3 * ‖w‖ ^ 2 / (4 * (e x t) ^ 2)) * deriv (e x) t) t := by
      convert hdn.div (he_t.hasDerivAt.const_mul (4 / 3 : ℝ)) (by positivity) using 1
      field_simp; ring
    rw [(((hd1.sub hd2).sub hd3).congr_of_eventuallyEq hlog_t).deriv]
    ring
  have hdx : spatialGradScalar (fun y ↦ Real.log (localMaxwellian m (ρ y t) (u y t) (e y t) v)) x =
      (ρ x t)⁻¹ • gRho - (3 / (2 * e x t)) • gE +
        (3 / (2 * e x t)) • (WithLp.toLp 2 fun j ↦ ⟪w, H.toEuclideanLin (eVec j)⟫_ℝ) +
        (3 * ‖w‖ ^ 2 / (4 * (e x t) ^ 2)) • gE := by
    have hf1 : HasFDerivAt (fun y ↦ Real.log (ρ y t / m))
        ((ρ x t)⁻¹ • fderiv ℝ (fun y ↦ ρ y t) x) x :=
      (((hρ_x.hasFDerivAt.mul_const m⁻¹).congr_of_eventuallyEq
        (ev fun _ ↦ div_eq_mul_inv _ _)).log (div_pos hρ_pos hm).ne').congr_fderiv
        (by ext z; simp only [smul_apply, smul_eq_mul]; field_simp)
    have hf2 : HasFDerivAt (fun y ↦ (3 / 2 : ℝ) * Real.log ((4 / 3 : ℝ) * Real.pi * e y t))
        ((3 / (2 * e x t)) • fderiv ℝ (fun y ↦ e y t) x) x :=
      (((he_x.hasFDerivAt.const_mul ((4 / 3 : ℝ) * Real.pi)).log (by positivity)).const_mul
        (3 / 2 : ℝ)).congr_fderiv
        (by ext z; simp only [smul_apply, smul_eq_mul]; field_simp)
    have hfn : HasFDerivAt (fun y ↦ ‖v - u y t‖ ^ 2)
        ((-2 : ℝ) • (innerSL ℝ w).comp (fderiv ℝ (fun y ↦ u y t) x)) x :=
      (hu_x.hasFDerivAt.const_sub v).norm_sq.congr_fderiv (by
        ext z; simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
          neg_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
          map_neg]; ring)
    have hinv : HasFDerivAt (fun y ↦ ((4 / 3 : ℝ) * e y t)⁻¹)
        ((-((4 / 3 : ℝ) * e x t) ^ 2)⁻¹ • ((4 / 3 : ℝ) • fderiv ℝ (fun y ↦ e y t) x)) x :=
      ((hasFDerivAt_inv (x := (4 / 3 : ℝ) * e x t) (by positivity)).comp x
        (he_x.hasFDerivAt.const_mul (4 / 3 : ℝ))).congr_fderiv (by
          ext z; simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
            ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring)
    have hf3 : HasFDerivAt (fun y ↦ ‖v - u y t‖ ^ 2 / ((4 / 3 : ℝ) * e y t))
        ((-(3 / (2 * e x t))) • (innerSL ℝ w).comp (fderiv ℝ (fun y ↦ u y t) x) -
          (3 * ‖w‖ ^ 2 / (4 * (e x t) ^ 2)) • fderiv ℝ (fun y ↦ e y t) x) x :=
      ((hfn.mul hinv).congr_of_eventuallyEq (ev fun _ ↦ div_eq_mul_inv _ _)).congr_fderiv
        (by ext z; simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_comp,
              Function.comp_apply, innerSL_apply_apply, smul_eq_mul]; field_simp; ring)
    have hfd := (((hf1.sub hf2).sub hf3).congr_of_eventuallyEq hlog_x).fderiv
    ext j; simp only [spatialGradScalar_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    rw [hfd]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      innerSL_apply_apply, smul_eq_mul]
    change _ * _ - _ * _ - (-_ * ⟪w, (fderiv ℝ (fun y ↦ u y t) x) (eVec j)⟫_ℝ - _ * _) = _
    rw [← Matrix.deformationMatrix_mulVec (fun y ↦ u y t) x (eVec j)]
    simp only [w, H, gRho, gE, eVec, spatialGradScalar_apply]; ring
  have hH_sum : ∀ z : V3, ⟪z, WithLp.toLp 2 fun j ↦ ⟪w, H.toEuclideanLin (eVec j)⟫_ℝ⟫_ℝ =
      ⟪w, H.toEuclideanLin z⟫_ℝ := fun z ↦ by
    have hzd : z = ∑ j : Fin 3, z j • eVec j := by
      ext i; fin_cases i <;> simp [Fin.sum_univ_three, eVec, EuclideanSpace.single]
    conv_rhs => rw [hzd, map_sum, inner_sum]
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, inner_smul_right]; simp [mul_comm]
  have hdu : deriv (u x) t = WithLp.toLp 2 fun i ↦ deriv (fun s ↦ u x s i) t := by
    ext i; exact (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      hu_t.hasDerivAt).deriv).symm
  rw [kineticDerivScalar_apply, hdt, hdx]
  have hv_split : ∀ g : V3, ⟪v, g⟫_ℝ = ⟪u x t, g⟫_ℝ + ⟪w, g⟫_ℝ := fun g ↦ by
    rw [show v = u x t + w by dsimp [w]; abel, inner_add_left]
  have hv_H : ⟪w, H.toEuclideanLin v⟫_ℝ =
      ⟪w, H.toEuclideanLin (u x t)⟫_ℝ + ⟪vecOuter w w, Matrix.infinitesimalStrain H⟫_ℝ := by
    rw [show v = u x t + w by dsimp [w]; abel, map_add, inner_add_right,
      ← frobenius_inner_vecOuter w w H, frob_symm_strain_eq (isSymm_vecOuter_self w) H]
  simp only [hv_split gRho, hv_split gE, inner_add_right, inner_sub_right, inner_smul_right,
    hH_sum, hv_H]
  rw [materialDerivScalar_apply, materialDerivScalar_apply, materialDerivVec_def, ← hdu,
    inner_add_right]
  dsimp [gRho, gE, H, w]; field_simp; ring

private lemma odd_moment_zero (u : V3) {g : V3 → ℝ} (hodd : ∀ w, g (-w + u) = -g (w + u)) :
    (∫ v, g v) = 0 := by
  rw [← integral_add_right_eq_self g u]
  set L : V3 ≃ₗᵢ[ℝ] V3 := LinearIsometryEquiv.neg ℝ
  have hneg := L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
    (fun w ↦ g (w + u))
  have hL : ∀ w : V3, g (L w + u) = -g (w + u) := hodd
  simp_rw [hL, integral_neg] at hneg
  linarith

private lemma trace_defMat_eq_div {u : V3 → V3} {x : V3} (hu : DifferentiableAt ℝ u x) :
    (Matrix.deformationMatrix u x).trace = fderivDivergence u x := by
  rw [Matrix.trace, fderivDivergence_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := congrArg (fun L : V3 →L[ℝ] ℝ ↦ L (eVec i))
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  have hv := congrFun (congrArg WithLp.ofLp (Matrix.deformationMatrix_mulVec u x (eVec i))) i
  change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ u) x (eVec i) =
    (EuclideanSpace.proj (𝕜 := ℝ) i) (fderiv ℝ u x (eVec i)) at hi
  rw [show fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single i 1) =
    fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ u) x (eVec i) from rfl, hi]
  change _ = (fderiv ℝ u x (eVec i)).ofLp i; rw [← hv]
  change Matrix.deformationMatrix u x i i =
    ((Matrix.deformationMatrix u x).toEuclideanLin (eVec i)).ofLp i
  rw [Matrix.toLpLin_apply]; simp only [Matrix.mulVec_apply]
  fin_cases i <;> simp [eVec, EuclideanSpace.single]

private lemma fderivDiv_smul_pt {φ : V3 → ℝ} {F : V3 → V3} {x : V3}
    (hφ : DifferentiableAt ℝ φ x) (hF : DifferentiableAt ℝ F x) :
    fderivDivergence (fun y ↦ φ y • F y) x =
      ⟪F x, spatialGradScalar φ x⟫_ℝ + φ x * fderivDivergence F x := by
  rw [fderivDivergence_apply, fderivDivergence_apply, PiLp.inner_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hF
  rw [show (fun y ↦ (φ y • F y) j) = φ * fun y ↦ F y j from rfl,
    (hφ.hasFDerivAt.mul hFj.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, spatialGradScalar_apply, RCLike.inner_apply,
    conj_trivial]
  change φ x * fderiv ℝ (fun y ↦ F y j) x (eVec j) + F x j * fderiv ℝ φ x (eVec j) =
    fderiv ℝ φ x (eVec j) * F x j + φ x * fderiv ℝ (fun y ↦ F y j) x (eVec j)
  ring

private def PolyInt (m ρ : ℝ) (u : V3) (e : ℝ) (P : V3 → ℝ) : Prop :=
  ∀ k : Fin 3 → ℕ, Integrable (fun v ↦ monomialEval k (v - u) * P v * localMaxwellian m ρ u e v)

private lemma PolyInt.int {m ρ e : ℝ} {u : V3} {P : V3 → ℝ} (hP : PolyInt m ρ u e P) :
    Integrable (fun v ↦ P v * localMaxwellian m ρ u e v) :=
  (hP 0).congr (ev fun v ↦ by
    change monomialEval 0 (v - u) * P v * localMaxwellian m ρ u e v = _
    rw [monomialEval_zero_exp, one_mul])

private lemma PolyInt.congr {m ρ e : ℝ} {u : V3} {P Q : V3 → ℝ} (hP : PolyInt m ρ u e P)
    (h : ∀ v, P v = Q v) : PolyInt m ρ u e Q := fun k ↦ (hP k).congr (ev fun v ↦ by dsimp; rw [h v])

private lemma pi_const {e : ℝ} (he : 0 < e) (m ρ : ℝ) (u : V3) (c : ℝ) :
    PolyInt m ρ u e (fun _ ↦ c) := fun k ↦
  ((integrable_monomial_peculiar_localMaxwellian he m ρ u k).const_mul c).congr
    (ev fun _ ↦ by dsimp; ring)

private lemma PolyInt.cmul {m ρ e : ℝ} {u : V3} (c : ℝ) {P : V3 → ℝ} (hP : PolyInt m ρ u e P) :
    PolyInt m ρ u e (fun v ↦ c * P v) :=
  fun k ↦ ((hP k).const_mul c).congr (ev fun _ ↦ by dsimp; ring)

private lemma PolyInt.coord {m ρ e : ℝ} {u : V3} (i : Fin 3) {P : V3 → ℝ}
    (hP : PolyInt m ρ u e P) : PolyInt m ρ u e (fun v ↦ (v i - u i) * P v) := fun k ↦
  (hP (k + Pi.single i 1)).congr (ev fun v ↦ by
    change monomialEval (k + Pi.single i 1) (v - u) * P v * localMaxwellian m ρ u e v = _
    simp only [monomialEval_apply, Pi.add_apply, pow_add, Finset.prod_mul_distrib, PiLp.sub_apply]
    have h1 : (∏ r : Fin 3, (v r - u r) ^ Pi.single (M := fun _ ↦ ℕ) i 1 r) = v i - u i := by
      rw [Fin.prod_univ_three]; fin_cases i <;> simp
    rw [h1]; ring)

private lemma PolyInt.sum3 {m ρ e : ℝ} {u : V3} {F : Fin 3 → V3 → ℝ}
    (hF : ∀ i, PolyInt m ρ u e (F i)) : PolyInt m ρ u e (fun v ↦ ∑ i : Fin 3, F i v) := fun k ↦
  (integrable_fin3_sum fun i ↦ hF i k).congr
    (ev fun _ ↦ by dsimp; rw [Finset.mul_sum, Finset.sum_mul])

private lemma PolyInt.norm2 {m ρ e : ℝ} {u : V3} {P : V3 → ℝ} (hP : PolyInt m ρ u e P) :
    PolyInt m ρ u e (fun v ↦ ‖v - u‖ ^ 2 * P v) :=
  (PolyInt.sum3 fun i ↦ (hP.coord i).coord i).congr fun _ ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]; simp only [PiLp.sub_apply, Fin.sum_univ_three]; ring

private lemma PolyInt.dev {m ρ e : ℝ} {u : V3} (M : Mat3) {P : V3 → ℝ}
    (hP : PolyInt m ρ u e P) : PolyInt m ρ u e (fun v ↦ ⟪vecOuter (v - u) (v - u), M⟫_ℝ * P v) :=
  (PolyInt.sum3 fun i ↦ PolyInt.sum3 fun j ↦ ((hP.coord j).coord i).cmul (M i j)).congr fun _ ↦ by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [vecOuter_apply, PiLp.sub_apply, Fin.sum_univ_three]; ring

private lemma PolyInt.inner {m ρ e : ℝ} {u : V3} (a : V3) {P : V3 → ℝ} (hP : PolyInt m ρ u e P) :
    PolyInt m ρ u e (fun v ↦ ⟪v - u, a⟫_ℝ * P v) :=
  (PolyInt.sum3 fun i ↦ (hP.coord i).cmul (a i)).congr fun _ ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
      Fin.sum_univ_three]; ring

private lemma f0_neg_add (m ρ : ℝ) (u : V3) (e : ℝ) (w : V3) :
    localMaxwellian m ρ u e (-w + u) = localMaxwellian m ρ u e (w + u) := by
  rw [localMaxwellian_apply, localMaxwellian_apply, add_sub_cancel_right, add_sub_cancel_right,
    norm_neg]

private lemma vecOuter_neg_self (w : V3) : vecOuter (-w) (-w) = vecOuter w w := by
  ext r s; simp [vecOuter_apply]

private lemma int_add {f g : V3 → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun v ↦ f v + g v) := hf.add hg

private lemma ig_add {f g : V3 → ℝ} (hf : Integrable f) (hg : Integrable g) :
    (∫ v, f v + g v) = (∫ v, f v) + ∫ v, g v := integral_add hf hg

private lemma integral_vecOuter_frob_localMaxwellian {e : ℝ} (he : 0 < e) (m ρ : ℝ) (u : V3)
    (D : Mat3) :
    (∫ v, ⟪vecOuter (v - u) (v - u), D⟫_ℝ * localMaxwellian m ρ u e v) =
      (2 / 3 : ℝ) * (ρ * e / m) * D.trace := by
  have hb := pi_const he m ρ u 1
  have hij : ∀ r s : Fin 3, Integrable (fun v ↦
      D r s * ((v r - u r) * (v s - u s) * localMaxwellian m ρ u e v)) := fun r s ↦
    (((hb.coord s).coord r).cmul (D r s)).int.congr (ev fun _ ↦ by dsimp; ring)
  rw [show (fun v ↦ ⟪vecOuter (v - u) (v - u), D⟫_ℝ * localMaxwellian m ρ u e v) =
        fun v ↦ ∑ r : Fin 3, ∑ s : Fin 3,
          D r s * ((v r - u r) * (v s - u s) * localMaxwellian m ρ u e v) by
      ext v; rw [Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [vecOuter_apply, PiLp.sub_apply, Fin.sum_univ_three]; ring,
    integral_fin3_sum fun r ↦ integrable_fin3_sum (hij r)]
  have hrow : ∀ r : Fin 3, (∫ v, ∑ s : Fin 3,
        D r s * ((v r - u r) * (v s - u s) * localMaxwellian m ρ u e v)) =
      (2 / 3 : ℝ) * (ρ * e / m) * D r r := fun r ↦ by
    rw [integral_fin3_sum (hij r)]
    simp_rw [integral_const_mul, integral_peculiar_mul_peculiar_localMaxwellian he]
    fin_cases r <;> simp [Matrix.one_apply] <;> ring
  simp_rw [hrow, ← Finset.mul_sum]; rfl

/-- Appendix A Euler solvability Remark (`paper.tex:1243–1245`): taking the `m`, `m v`, and
`(1/2) m ‖v‖^2` moments of `∂_{t₀} f^(0) + v · ∇_x f^(0) = -(1/τTilde) f^(1)` with
`HasZeroHydroMoments f^(1)` yields the compressible Euler continuity, momentum, and
internal-energy equations with `T^(0) = eulerStress p` (`p = (2/3) ρ e`) and `Q^(0) = 0`. -/
theorem euler_equations_of_firstOrder_ce_solvability {m τTilde : ℝ} {ρ e p : V3 → ℝ → ℝ}
    {u : V3 → ℝ → V3} {x : V3} {t : ℝ} {f1 : V3 → ℝ} (hm : 0 < m) (hρ_pos : 0 < ρ x t)
    (he_pos : 0 < e x t) (hρ_x : DifferentiableAt ℝ (fun y ↦ ρ y t) x)
    (hρ_t : DifferentiableAt ℝ (ρ x) t) (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_t : DifferentiableAt ℝ (u x) t) (he_x : DifferentiableAt ℝ (fun y ↦ e y t) x)
    (he_t : DifferentiableAt ℝ (e x) t) (hp : ∀ y, p y t = (2 / 3 : ℝ) * ρ y t * e y t)
    (hce : ∀ v, kineticDerivScalar v (fun y s ↦ localMaxwellian m (ρ y s) (u y s) (e y s) v) x t =
      -(1 / τTilde) * f1 v)
    (hsolv : HasZeroHydroMoments f1) (hf1_0 : Integrable f1)
    (hf1_1 : Integrable (fun v ↦ f1 v • v)) (hf1_2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f1 v)) :
    deriv (ρ x) t + fderivDivergence (fun y ↦ ρ y t • u y t) x = 0 ∧
    ρ x t • materialDerivVec u u x t - tensorDivergence (fun y ↦ eulerStress (p y t)) x = 0 ∧
    ρ x t * materialDerivScalar u e x t -
      ⟪eulerStress (p x t), Matrix.deformationMatrix (fun y ↦ u y t) x⟫_ℝ +
      fderivDivergence (fun _ ↦ (0 : V3)) x = 0 := by
  set ρ₀ := ρ x t; set u₀ := u x t; set e₀ := e x t; set f0 := localMaxwellian m ρ₀ u₀ e₀
  set H := Matrix.deformationMatrix (fun y ↦ u y t) x
  set D := Matrix.infinitesimalStrain H
  set gRho := spatialGradScalar (fun y ↦ ρ y t) x
  set gE := spatialGradScalar (fun y ↦ e y t) x
  set divU := fderivDivergence (fun y ↦ u y t) x
  set c₀ := materialDerivScalar u ρ x t / ρ₀ - (3 / (2 * e₀)) * materialDerivScalar u e x t
  set c₂ := 3 * materialDerivScalar u e x t / (4 * e₀ ^ 2)
  set cD := 3 / (2 * e₀)
  set b₀ := (3 / (2 * e₀)) • materialDerivVec u u x t + ρ₀⁻¹ • gRho - (3 / (2 * e₀)) • gE
  set e₃ := (3 / (4 * e₀ ^ 2)) • gE
  have hm0 := hm.ne'; have hρ0 := hρ_pos.ne'; have he0 := he_pos.ne'
  have hD_symm : D.IsSymm := Matrix.isSymm_infinitesimalStrain H
  have htrD : D.trace = divU := by rw [Matrix.trace_infinitesimalStrain, trace_defMat_eq_div hu_x]
  have hK : ∀ v, kineticDerivScalar v (fun y s ↦ localMaxwellian m (ρ y s) (u y s) (e y s) v) x t =
      (c₀ * f0 v + c₂ * (‖v - u₀‖ ^ 2 * f0 v) + cD * (⟪vecOuter (v - u₀) (v - u₀), D⟫_ℝ * f0 v)) +
        (⟪v - u₀, b₀⟫_ℝ * f0 v + ‖v - u₀‖ ^ 2 * ⟪v - u₀, e₃⟫_ℝ * f0 v) := fun v ↦ by
    rw [kineticDerivScalar_localMaxwellian_eq_mul_log v hm hρ_pos he_pos hρ_x hρ_t hu_x hu_t
        he_x he_t,
      kineticDerivScalar_log_localMaxwellian_eq v hm hρ_pos he_pos hρ_x hρ_t hu_x hu_t he_x he_t]
    dsimp [f0, c₀, c₂, cD, b₀, e₃, D, H, gRho, gE, ρ₀, u₀, e₀]; ring
  have hb := pi_const he_pos m ρ₀ u₀ 1
  have hint_f0 : Integrable f0 := integrable_localMaxwellian he_pos m ρ₀ u₀
  have hint_w2 : Integrable (fun v ↦ ‖v - u₀‖ ^ 2 * f0 v) :=
    integrable_norm_peculiar_sq_localMaxwellian he_pos m ρ₀ u₀
  have hint_ww : ∀ r s : Fin 3, Integrable (fun v ↦ (v r - u₀ r) * (v s - u₀ s) * f0 v) :=
    fun r s ↦ (((hb.coord s).coord r).int).congr (ev fun _ ↦ by dsimp [f0]; ring)
  have hint_w4 : Integrable (fun v ↦ ‖v - u₀‖ ^ 4 * f0 v) :=
    (hb.norm2.norm2).int.congr (ev fun _ ↦ by dsimp [f0]; ring)
  have hint_w2w : ∀ r s : Fin 3,
      Integrable (fun v ↦ ‖v - u₀‖ ^ 2 * (v r - u₀ r) * (v s - u₀ s) * f0 v) := fun r s ↦
    (((hb.coord s).coord r).norm2).int.congr (ev fun _ ↦ by dsimp [f0]; ring)
  have hint_w2D : Integrable (fun v ↦ ⟪vecOuter (v - u₀) (v - u₀), D⟫_ℝ * f0 v) :=
    (hb.dev D).int.congr (ev fun _ ↦ by dsimp [f0]; ring)
  have hint_b0 : Integrable (fun v ↦ ⟪v - u₀, b₀⟫_ℝ * f0 v) :=
    (hb.inner b₀).int.congr (ev fun _ ↦ by dsimp [f0]; ring)
  have hint_e3 : Integrable (fun v ↦ ‖v - u₀‖ ^ 2 * ⟪v - u₀, e₃⟫_ℝ * f0 v) :=
    ((hb.inner e₃).norm2).int.congr (ev fun _ ↦ by dsimp [f0]; ring)
  have hD_int : (∫ v, ⟪vecOuter (v - u₀) (v - u₀), D⟫_ℝ * f0 v) =
      (2 / 3 : ℝ) * (ρ₀ * e₀ / m) * divU := by
    dsimp [f0]; rw [integral_vecOuter_frob_localMaxwellian he_pos m ρ₀ u₀ D, htrD]
  have h_mass : materialDerivScalar u ρ x t + ρ₀ * divU = 0 := by
    have hodd_b : (∫ v, ⟪v - u₀, b₀⟫_ℝ * f0 v) = 0 := odd_moment_zero u₀ fun w ↦ by
      simp only [add_sub_cancel_right, inner_neg_left, f0, f0_neg_add]; ring
    have hodd_e : (∫ v, ‖v - u₀‖ ^ 2 * ⟪v - u₀, e₃⟫_ℝ * f0 v) = 0 := odd_moment_zero u₀ fun w ↦ by
      simp only [add_sub_cancel_right, norm_neg, inner_neg_left, f0, f0_neg_add]; ring
    have hce_int : (∫ v, kineticDerivScalar v
        (fun y s ↦ localMaxwellian m (ρ y s) (u y s) (e y s) v) x t) = 0 := by
      simp_rw [hce]; rw [integral_const_mul, (hasZeroHydroMoments_iff.mp hsolv).1, mul_zero]
    simp_rw [hK] at hce_int
    rw [ig_add (int_add (int_add (hint_f0.const_mul c₀) (hint_w2.const_mul c₂))
          (hint_w2D.const_mul cD)) (int_add hint_b0 hint_e3),
      ig_add (int_add (hint_f0.const_mul c₀) (hint_w2.const_mul c₂)) (hint_w2D.const_mul cD),
      ig_add (hint_f0.const_mul c₀) (hint_w2.const_mul c₂), ig_add hint_b0 hint_e3,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_localMaxwellian he_pos, integral_norm_peculiar_sq_localMaxwellian he_pos,
      hD_int, hodd_b, hodd_e] at hce_int
    have hm_eq := congr_arg (m * ·) hce_int
    dsimp [c₀, c₂, cD] at hm_eq
    linear_combination (norm := (field_simp; ring)) hm_eq
  have h_mom_raw : ρ₀ • materialDerivVec u u x t +
      spatialGradScalar (fun y ↦ (2 / 3 : ℝ) * ρ y t * e y t) x = 0 := by
    ext i
    have hsolv_w : (∫ v, (v i - u₀ i) * f1 v) = 0 := by
      have hw1 : (∫ v, f1 v • (v - u₀)) = 0 := hsolv.integral_peculiar_eq_zero hf1_0 hf1_1 u₀
      have hw_int : Integrable (fun v ↦ f1 v • (v - u₀)) :=
        (hf1_1.sub (hf1_0.smul_const u₀)).congr (ev fun _ ↦ by ext j; simp [smul_sub])
      have hi := congr_arg (· i) hw1
      rw [integral_euclidean3_apply hw_int i, PiLp.zero_apply] at hi
      simpa [smul_eq_mul, mul_comm] using hi
    have hce_int : (∫ v, (v i - u₀ i) * kineticDerivScalar v
        (fun y s ↦ localMaxwellian m (ρ y s) (u y s) (e y s) v) x t) = 0 := by
      simp_rw [hce]; rw [show (fun v ↦ (v i - u₀ i) * (-(1 / τTilde) * f1 v)) =
        fun v ↦ -(1 / τTilde) * ((v i - u₀ i) * f1 v) by ext; ring, integral_const_mul, hsolv_w,
        mul_zero]
    have hci : PolyInt m ρ₀ u₀ e₀ (fun v ↦ v i - u₀ i) := (hb.coord i).congr fun _ ↦ by ring
    have hI_c0 : Integrable (fun v ↦ (v i - u₀ i) * (c₀ * f0 v)) :=
      (hci.cmul c₀).int.congr (ev fun _ ↦ by dsimp [f0]; ring)
    have hI_c2 : Integrable (fun v ↦ (v i - u₀ i) * (c₂ * (‖v - u₀‖ ^ 2 * f0 v))) :=
      (hci.norm2.cmul c₂).int.congr (ev fun _ ↦ by dsimp [f0]; ring)
    have hI_cD : Integrable (fun v ↦ (v i - u₀ i) *
        (cD * (⟪vecOuter (v - u₀) (v - u₀), D⟫_ℝ * f0 v))) :=
      ((hci.dev D).cmul cD).int.congr (ev fun _ ↦ by dsimp [f0]; ring)
    have hI_b0 : Integrable (fun v ↦ (v i - u₀ i) * (⟪v - u₀, b₀⟫_ℝ * f0 v)) :=
      (hci.inner b₀).int.congr (ev fun _ ↦ by dsimp [f0]; ring)
    have hI_e3 : Integrable (fun v ↦ (v i - u₀ i) *
        (‖v - u₀‖ ^ 2 * ⟪v - u₀, e₃⟫_ℝ * f0 v)) :=
      ((hci.inner e₃).norm2).int.congr (ev fun _ ↦ by dsimp [f0]; ring)
    have hodd0 : (∫ v, (v i - u₀ i) * (c₀ * f0 v)) = 0 := odd_moment_zero u₀ fun w ↦ by
      simp only [add_sub_cancel_right, PiLp.add_apply, PiLp.neg_apply, f0, f0_neg_add]; ring
    have hodd2 : (∫ v, (v i - u₀ i) * (c₂ * (‖v - u₀‖ ^ 2 * f0 v))) = 0 :=
      odd_moment_zero u₀ fun w ↦ by
        simp only [add_sub_cancel_right, PiLp.add_apply, PiLp.neg_apply, norm_neg, f0,
          f0_neg_add]; ring
    have hoddD : (∫ v, (v i - u₀ i) * (cD * (⟪vecOuter (v - u₀) (v - u₀), D⟫_ℝ * f0 v))) = 0 :=
      odd_moment_zero u₀ fun w ↦ by
        simp only [add_sub_cancel_right, PiLp.add_apply, PiLp.neg_apply, vecOuter_neg_self, f0,
          f0_neg_add]; ring
    have hb0_int : (∫ v, (v i - u₀ i) * (⟪v - u₀, b₀⟫_ℝ * f0 v)) =
        (2 / 3 : ℝ) * (ρ₀ * e₀ / m) * b₀ i := by
      have hij : ∀ j : Fin 3, Integrable (fun v ↦ b₀ j * ((v i - u₀ i) * (v j - u₀ j) * f0 v)) :=
        fun j ↦ (hint_ww i j).const_mul _
      rw [show (fun v ↦ (v i - u₀ i) * (⟪v - u₀, b₀⟫_ℝ * f0 v)) = fun v ↦ ∑ j : Fin 3,
          b₀ j * ((v i - u₀ i) * (v j - u₀ j) * f0 v) by
        ext v; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring, integral_fin3_sum hij]
      dsimp only [f0]
      simp_rw [integral_const_mul, integral_peculiar_mul_peculiar_localMaxwellian he_pos]
      fin_cases i <;> simp [Matrix.one_apply] <;> ring
    have he3_int : (∫ v, (v i - u₀ i) * (‖v - u₀‖ ^ 2 * ⟪v - u₀, e₃⟫_ℝ * f0 v)) =
        (20 / 9 : ℝ) * (ρ₀ * e₀ ^ 2 / m) * e₃ i := by
      have hsq4 : ∀ j : Fin 3, (∫ v, ‖v - u₀‖ ^ 2 * (v i - u₀ i) * (v j - u₀ j) * f0 v) =
          (20 / 9 : ℝ) * (ρ₀ * e₀ ^ 2 / m) * (1 : Mat3) i j := fun j ↦ by
        set Mij : Mat3 := Matrix.of fun r s ↦ if r = i ∧ s = j then (1 : ℝ) else 0
        set Eij : Mat3 := Matrix.infinitesimalStrain Mij
        have hEij_symm : Eij.IsSymm := Matrix.isSymm_infinitesimalStrain Mij
        have hEij_tr : Eij.trace = (1 : Mat3) i j := by
          rw [Matrix.trace_infinitesimalStrain, Matrix.trace]
          fin_cases i <;> fin_cases j <;> simp [Mij]
        have hEij_eval : ∀ w : V3, ⟪vecOuter w w, Eij⟫_ℝ = w i * w j := fun w ↦ by
          dsimp only [Eij]
          rw [← frob_symm_strain_eq (isSymm_vecOuter_self w) Mij,
            Matrix.frobenius_real_inner_eq_sum_mul]
          fin_cases i <;> fin_cases j <;> simp [Mij, Fin.sum_univ_three, vecOuter_apply]
        have h4 := integral_vecOuter_inner_mul_localMaxwellian he_pos m ρ₀ u₀
          Matrix.isSymm_one hEij_symm
        simp_rw [show ∀ w : V3, ⟪vecOuter w w, (1 : Mat3)⟫_ℝ = ‖w‖ ^ 2 from fun w ↦ by
          rw [real_inner_comm, frob_one, trace_vecOuter_self], hEij_eval] at h4
        rw [frob_one, hEij_tr, Matrix.trace_one, Fintype.card_fin] at h4
        simp only [Nat.cast_ofNat] at h4
        rw [show (fun v ↦ ‖v - u₀‖ ^ 2 * (v i - u₀ i) * (v j - u₀ j) * f0 v) =
          fun v ↦ ‖v - u₀‖ ^ 2 * ((v - u₀) i * (v - u₀) j) * f0 v by
            ext v; simp only [PiLp.sub_apply]; ring, h4]
        ring
      have hij : ∀ j : Fin 3,
          Integrable (fun v ↦ e₃ j * (‖v - u₀‖ ^ 2 * (v i - u₀ i) * (v j - u₀ j) * f0 v)) :=
        fun j ↦ (hint_w2w i j).const_mul _
      rw [show (fun v ↦ (v i - u₀ i) * (‖v - u₀‖ ^ 2 * ⟪v - u₀, e₃⟫_ℝ * f0 v)) = fun v ↦
          ∑ j : Fin 3, e₃ j * (‖v - u₀‖ ^ 2 * (v i - u₀ i) * (v j - u₀ j) * f0 v) by
        ext v; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring, integral_fin3_sum hij]
      simp_rw [integral_const_mul, hsq4]
      fin_cases i <;> simp [Matrix.one_apply] <;> ring
    simp_rw [hK, mul_add] at hce_int
    rw [ig_add (int_add (int_add hI_c0 hI_c2) hI_cD) (int_add hI_b0 hI_e3),
      ig_add (int_add hI_c0 hI_c2) hI_cD, ig_add hI_c0 hI_c2, ig_add hI_b0 hI_e3,
      hodd0, hodd2, hoddD, hb0_int, he3_int] at hce_int
    have hgrad_p : spatialGradScalar (fun y ↦ (2 / 3 : ℝ) * ρ y t * e y t) x i =
        (2 / 3 : ℝ) * e₀ * gRho i + (2 / 3 : ℝ) * ρ₀ * gE i := by
      have hm_mul := (hρ_x.hasFDerivAt.const_mul (2 / 3 : ℝ)).mul he_x.hasFDerivAt
      simp only [spatialGradScalar_apply]
      change fderiv ℝ ((fun z ↦ (2 / 3 : ℝ) * ρ z t) * fun z ↦ e z t) x (eVec i) = _
      rw [hm_mul.fderiv]; simp [gRho, gE, ρ₀, e₀, eVec]; ring
    have hm_eq := congr_arg (m * ·) hce_int
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hgrad_p] at hm_eq ⊢
    dsimp [b₀, e₃] at hm_eq
    linear_combination (norm := (field_simp; ring)) hm_eq
  have h_energy_raw : ρ₀ * materialDerivScalar u e x t + (2 / 3 : ℝ) * ρ₀ * e₀ * divU = 0 := by
    have hsolv_w2 : (∫ v, ‖v - u₀‖ ^ 2 * f1 v) = 0 :=
      hsolv.integral_norm_peculiar_sq_eq_zero hf1_0 hf1_1 hf1_2 u₀
    have hce_int : (∫ v, ‖v - u₀‖ ^ 2 * kineticDerivScalar v
        (fun y s ↦ localMaxwellian m (ρ y s) (u y s) (e y s) v) x t) = 0 := by
      simp_rw [hce]; rw [show (fun v ↦ ‖v - u₀‖ ^ 2 * (-(1 / τTilde) * f1 v)) =
        fun v ↦ -(1 / τTilde) * (‖v - u₀‖ ^ 2 * f1 v) by ext; ring, integral_const_mul,
        hsolv_w2, mul_zero]
    have hI_c0 : Integrable (fun v ↦ ‖v - u₀‖ ^ 2 * (c₀ * f0 v)) :=
      (hint_w2.const_mul c₀).congr (ev fun _ ↦ by ring)
    have hI_c2 : Integrable (fun v ↦ ‖v - u₀‖ ^ 2 * (c₂ * (‖v - u₀‖ ^ 2 * f0 v))) :=
      (hint_w4.const_mul c₂).congr (ev fun _ ↦ by ring)
    have hI_cD : Integrable (fun v ↦ ‖v - u₀‖ ^ 2 *
        (cD * (⟪vecOuter (v - u₀) (v - u₀), D⟫_ℝ * f0 v))) :=
      (((hb.dev D).norm2).cmul cD).int.congr (ev fun _ ↦ by dsimp [f0]; ring)
    have hI_b0 : Integrable (fun v ↦ ‖v - u₀‖ ^ 2 * (⟪v - u₀, b₀⟫_ℝ * f0 v)) :=
      ((hb.inner b₀).norm2).int.congr (ev fun _ ↦ by dsimp [f0]; ring)
    have hI_e3 : Integrable (fun v ↦ ‖v - u₀‖ ^ 2 *
        (‖v - u₀‖ ^ 2 * ⟪v - u₀, e₃⟫_ℝ * f0 v)) :=
      (((hb.inner e₃).norm2).norm2).int.congr (ev fun _ ↦ by dsimp [f0]; ring)
    have hw4_val : (∫ v, ‖v - u₀‖ ^ 4 * f0 v) = (20 / 3 : ℝ) * (ρ₀ * e₀ ^ 2 / m) := by
      have h4 := integral_vecOuter_inner_mul_localMaxwellian he_pos m ρ₀ u₀
        Matrix.isSymm_one Matrix.isSymm_one
      simp_rw [show ∀ w : V3, ⟪vecOuter w w, (1 : Mat3)⟫_ℝ = ‖w‖ ^ 2 from fun w ↦ by
        rw [real_inner_comm, frob_one, trace_vecOuter_self]] at h4
      rw [frob_one, Matrix.trace_one, Fintype.card_fin] at h4
      simp only [Nat.cast_ofNat] at h4
      rw [show (fun v ↦ ‖v - u₀‖ ^ 4 * f0 v) = fun v ↦ ‖v - u₀‖ ^ 2 * ‖v - u₀‖ ^ 2 * f0 v by
        ext; ring, h4]
      ring
    have hw2D_val : (∫ v, ‖v - u₀‖ ^ 2 * ⟪vecOuter (v - u₀) (v - u₀), D⟫_ℝ * f0 v) =
        (20 / 9 : ℝ) * (ρ₀ * e₀ ^ 2 / m) * divU := by
      have h4 := integral_vecOuter_inner_mul_localMaxwellian he_pos m ρ₀ u₀
        Matrix.isSymm_one hD_symm
      simp_rw [show ∀ w : V3, ⟪vecOuter w w, (1 : Mat3)⟫_ℝ = ‖w‖ ^ 2 from fun w ↦ by
        rw [real_inner_comm, frob_one, trace_vecOuter_self]] at h4
      rw [frob_one, Matrix.trace_one, Fintype.card_fin] at h4
      simp only [Nat.cast_ofNat] at h4
      rw [h4, htrD]; ring
    have hodd_b : (∫ v, ‖v - u₀‖ ^ 2 * (⟪v - u₀, b₀⟫_ℝ * f0 v)) = 0 := odd_moment_zero u₀ fun w ↦ by
      simp only [add_sub_cancel_right, norm_neg, inner_neg_left, f0, f0_neg_add]; ring
    have hodd_e : (∫ v, ‖v - u₀‖ ^ 2 * (‖v - u₀‖ ^ 2 * ⟪v - u₀, e₃⟫_ℝ * f0 v)) = 0 :=
      odd_moment_zero u₀ fun w ↦ by
        simp only [add_sub_cancel_right, norm_neg, inner_neg_left, f0, f0_neg_add]; ring
    simp_rw [hK, mul_add] at hce_int
    rw [ig_add (int_add (int_add hI_c0 hI_c2) hI_cD) (int_add hI_b0 hI_e3),
      ig_add (int_add hI_c0 hI_c2) hI_cD, ig_add hI_c0 hI_c2, ig_add hI_b0 hI_e3,
      hodd_b, hodd_e,
      show (fun v ↦ ‖v - u₀‖ ^ 2 * (c₀ * f0 v)) = fun v ↦ c₀ * (‖v - u₀‖ ^ 2 * f0 v) by
        ext; ring,
      show (fun v ↦ ‖v - u₀‖ ^ 2 * (c₂ * (‖v - u₀‖ ^ 2 * f0 v))) =
        fun v ↦ c₂ * (‖v - u₀‖ ^ 4 * f0 v) by ext; ring,
      show (fun v ↦ ‖v - u₀‖ ^ 2 * (cD * (⟪vecOuter (v - u₀) (v - u₀), D⟫_ℝ * f0 v))) =
        fun v ↦ cD * (‖v - u₀‖ ^ 2 * ⟪vecOuter (v - u₀) (v - u₀), D⟫_ℝ * f0 v) by ext; ring,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_norm_peculiar_sq_localMaxwellian he_pos, hw4_val, hw2D_val] at hce_int
    have hm_eq := congr_arg ((1 / 2 : ℝ) * m * ·) hce_int
    dsimp [c₀, c₂, cD] at hm_eq
    linear_combination (norm := (field_simp; ring)) hm_eq - e₀ * h_mass
  have hdiv_T0 : tensorDivergence (fun y ↦ eulerStress (p y t)) x =
      -spatialGradScalar (fun y ↦ (2 / 3 : ℝ) * ρ y t * e y t) x := by
    ext i
    rw [tensorDivergence_apply, PiLp.neg_apply, fderivDivergence_apply]
    have hrow : ∀ j : Fin 3, fderiv ℝ
        (fun y ↦ (WithLp.toLp 2 fun k ↦ eulerStress (p y t) i k) j) x
          (EuclideanSpace.single j 1) =
        if j = i then -fderiv ℝ (fun y ↦ (2 / 3 : ℝ) * ρ y t * e y t) x
          (EuclideanSpace.single i 1) else 0 := by
      intro j
      change fderiv ℝ (fun y ↦ eulerStress (p y t) i j) x (EuclideanSpace.single j 1) = _
      by_cases hji : j = i
      · subst hji
        have hm_mul := (hρ_x.hasFDerivAt.const_mul (2 / 3 : ℝ)).mul he_x.hasFDerivAt
        have heq :
            (fun y ↦ eulerStress (p y t) j j) = fun y ↦ -((2 / 3 : ℝ) * ρ y t * e y t) := by
          ext y; simp [eulerStress_apply, hp y]
        rw [heq, show (if j = j then -fderiv ℝ (fun y ↦ (2 / 3 : ℝ) * ρ y t * e y t) x
              (EuclideanSpace.single j 1) else 0) =
            -fderiv ℝ ((fun z ↦ (2 / 3 : ℝ) * ρ z t) * fun z ↦ e z t) x
              (EuclideanSpace.single j 1) by simp; rfl]
        change fderiv ℝ (-((fun z ↦ (2 / 3 : ℝ) * ρ z t) * fun z ↦ e z t)) x
            (EuclideanSpace.single j 1) = _
        rw [hm_mul.neg.fderiv, hm_mul.fderiv]; simp
      · have heq : (fun y ↦ eulerStress (p y t) i j) = fun _ ↦ 0 := by
          ext y; simp [eulerStress_apply, Matrix.one_apply_ne (Ne.symm hji)]
        rw [heq]; simp [hji]
    simp_rw [hrow, Fin.sum_univ_three, spatialGradScalar_apply]
    fin_cases i <;> simp
  have hT0_H : ⟪eulerStress (p x t), H⟫_ℝ = -((2 / 3 : ℝ) * ρ₀ * e₀) * divU := by
    rw [eulerStress_def, hp x, frob_smul_left, frob_one, trace_defMat_eq_div hu_x]
  have hQ0_div : fderivDivergence (fun _ ↦ (0 : V3)) x = 0 := by
    simp [fderivDivergence_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [fderivDiv_smul_pt hρ_x hu_x, materialDerivScalar_apply] at *; linarith
  · rw [hdiv_T0, sub_neg_eq_add]; exact h_mom_raw
  · rw [hT0_H, hQ0_div]; linarith

end Papers.arxiv_2602_21384

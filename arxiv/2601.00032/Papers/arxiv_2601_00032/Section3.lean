module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "Transpositional rule
   for constrained systems", arXiv:2601.00032 (v1), https://arxiv.org/abs/2601.00032. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Basic
public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.IntegratingFactor
public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Nonlinear
public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Variational

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Section 3: Categories of Nonholonomic Constraints and Intended-Domain Witnesses

Formalization of the constraint classification and transpositional commutation theory in Lean with
standard Lean axioms:

1. **Linear kinematic and explicit linear constraints**: transpositional rule for affine/linear
   kinematic constraints (`section3_linear_transpositionalRule`), exact transpositional identity for
   explicit linear constraints including the dependent-coordinate Četaev residual
   (`section3_explicitLinear_transpositionalRule_general`), reduction under the Četaev condition
   (`section3_explicitLinear_transpositionalRule`), vanishing of time-dependent transpositional
   coefficients in the autonomous case (`section3_explicitLinear_autonomous`), and a regular
   2D counterexample exhibiting the missing dependent-coordinate term when the Četaev condition is
   not imposed (`section3_erratum_trlinexpl_counterexample`).
2. **Linear homogeneous constraints**: skew-symmetric nonholonomicity matrix pairing
   (`section3_linearHomog_skewMatrix`), collinearity annihilation
   (`section3_linearHomog_parallel_vanishes`), automatic vanishing in dimension $2$
   (`section3_linearHomog_fin_two_vanishes`), and a non-vanishing regular 3D witness
   (`section3_linearHomog_fin_three_nonvanishing`).
3. **Exact constraints and commutation**: annihilation of Lagrangian derivatives along exact
   constraints (`section3_exact_lagrangianDeriv_zero`), reduced transpositional identity
   (`section3_exact_transpositionalRule`), and the universal commutation criterion for state–time
   variations (`section3_remark3_1_commutation`).
4. **Integrating factors**: Pfaffian coefficient identities
   (`section3_integratingFactor_relations`), spatial and mixed space–time Frobenius closure
   relations (`section3_integratingFactor_closure`), Lagrangian derivative identity
   (`section3_prop3_1`, `section3_cor3_1`), annihilation under the Četaev condition where the
   integrating factor is nonzero (`section3_prop3_2`), and the planar angular-momentum witness
   (`section3_example3_1`).
5. **Positive-homogeneous constraints**: Euler's homogeneous function identity
   (`section3_euler_homogeneous`), degree-$1$ homogeneity of explicit graphs solving implicit
   homogeneous constraints (`section3_remark3_2_explicit_degree_one`), and membership of both
   velocity and virtual displacement in $\ker B$ (`section3_homogeneous_vel_and_var_in_ker`).
6. **Quadratic homogeneous constraints**: velocity gradients and Četaev variations
   (`section3_quadratic_velPartial`), transpositional rule
   (`section3_quadratic_transpositionalRule`), and coupling with the transpositional matrix
   (`section3_quadratic_with_C`).
7. **Velocity-only constraints**: transpositional identity (`section3_velOnly_transpositionalRule`),
   orthogonal-complement multiplier characterization (`section3_velOnly_zero2noq`), commutation
   criteria (`section3_velOnly_commutation_criterion`), and a regular 2D counterexample showing
   non-commutation when partial commutation fails
   (`section3_erratum_velOnly_commutation_counterexample`).
8. **Joint intended-domain witness**: a regular 3D Heisenberg nonholonomic system verifying
   simultaneously $\kappa < n$, full-row-rank regularity, constraint satisfaction, conditions
   $(A)$, $(B)$, $(C)$, d'Alembert–Lagrange multiplier equations, and modified vakonomic equations
   (`section3_intended_domain_nonvacuity_witness`).

## Source correspondence

From `IMtransprid.tex` (Section 3):
- Section 3.1.1: `section3_linear_transpositionalRule`,
  `section3_explicitLinear_transpositionalRule_general`,
  `section3_explicitLinear_transpositionalRule`, `section3_explicitLinear_autonomous`,
  `section3_erratum_trlinexpl_counterexample`.
- Section 3.1.2: `section3_linearHomog_skewMatrix`, `section3_linearHomog_parallel_vanishes`,
  `section3_linearHomog_fin_two_vanishes`, `section3_linearHomog_fin_three_nonvanishing`.
- Section 3.1.3: `section3_exact_lagrangianDeriv_zero`, `section3_exact_transpositionalRule`,
  `section3_remark3_1_commutation`.
- Section 3.1.4: `section3_integratingFactor_relations`, `section3_integratingFactor_closure`,
  `section3_prop3_1`, `section3_cor3_1`, `section3_prop3_2`, `section3_example3_1`.
- Section 3.2.1: `section3_euler_homogeneous`, `section3_remark3_2_explicit_degree_one`,
  `section3_homogeneous_vel_and_var_in_ker`.
- Section 3.2.2: `section3_quadratic_velPartial`, `section3_quadratic_transpositionalRule`,
  `section3_quadratic_with_C`.
- Section 3.2.3: `section3_velOnly_transpositionalRule`, `section3_velOnly_zero2noq`,
  `section3_velOnly_commutation_criterion`,
  `section3_erratum_velOnly_commutation_counterexample`.
- Joint intended-domain witness: `section3_intended_domain_nonvacuity_witness`.

## Formalization Notes

1. In `IMtransprid.tex` (Section 3.1.1), the explicit linear transpositional identity omits the
   dependent-coordinate Četaev residual $-\sum_{\mu=1}^\kappa \frac{\partial \alpha_\nu}
   {\partial q_{m+\mu}} \delta^{(c)} g_\mu$ when condition $(A)$ is not assumed
   (`section3_erratum_trlinexpl_counterexample`).
2. In `IMtransprid.tex` (Section 3.2.3), for velocity-only constraints under $(AB)$, the
   multiplier closure condition implies
   $\delta \dot{\mathbf{q}} - \frac{d}{dt}\delta \mathbf{q} \in \ker B$, which implies global
   commutation $(C_0)$ only when supplemented with partial commutation $(C_1)$ and
   dependent-velocity non-singularity (`section3_erratum_velOnly_commutation_counterexample`).
-/

public section

namespace Papers.arxiv_2601_00032

open PaperLib.Dynamics
open scoped Matrix Topology

section Helpers

private lemma deriv_pi_apply {n : ℕ} {f : ℝ → Fin n → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (i : Fin n) : deriv (fun s ↦ f s i) t = deriv f t i :=
  ((hasFDerivAt_apply (𝕜 := ℝ) i (f t)).comp_hasDerivAt t hf.hasDerivAt).deriv

private lemma isRegularConstraint_of_rightInverse {κ n : ℕ}
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q v : Fin n → ℝ} {t : ℝ}
    (G : Matrix (Fin n) (Fin κ) ℝ) (hG : velJacobian g q v t * G = 1) :
    IsRegularConstraint g q v t := by
  rw [isRegularConstraint_iff]
  refine le_antisymm (by simpa using (velJacobian g q v t).rank_le_card_height) ?_
  calc κ = Fintype.card (Fin κ) := (Fintype.card_fin κ).symm
    _ = (1 : Matrix (Fin κ) (Fin κ) ℝ).rank := Matrix.rank_one.symm
    _ = (velJacobian g q v t * G).rank := by rw [hG]
    _ ≤ (velJacobian g q v t).rank := Matrix.rank_mul_le_left _ _

private lemma cetaevVar_deriv_eq_zero {κ n : ℕ}
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q dq : ℝ → Fin n → ℝ} {t : ℝ} (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s)
    (ν : Fin κ) : deriv (fun s ↦ cetaevVar (g ν) q dq s) t = 0 := by
  have hev : (fun s ↦ cetaevVar (g ν) q dq s) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    hcetaev.mono fun s hs ↦ (satisfiesCetaev_iff.mp hs) ν
  rw [hev.deriv_eq, deriv_const]

end Helpers

/-! ### Linear kinematic and explicit linear constraints -/

section LinearKinematicConstraints

variable {κ m n : ℕ}

/-- Hamel–Boltzmann three-index coefficient $\beta_{sr}^{m+\nu}$ for an explicit linear
constraint $\dot{q}_{m+\nu} = \sum_{s=1}^m \xi_{\nu, s}(q, t)\,\dot{q}_s + \eta_\nu(q, t)$. -/
noncomputable def nfHamelBoltzmann
    (ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (s r : Fin m) (q : Fin (m + κ) → ℝ) (t : ℝ) : ℝ :=
  -hamelBoltzmannCoeff ξ ν s r q t

theorem nfHamelBoltzmann_def
    (ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (s r : Fin m) (q : Fin (m + κ) → ℝ) (t : ℝ) :
    nfHamelBoltzmann ξ ν s r q t = -hamelBoltzmannCoeff ξ ν s r q t := by rfl

@[simp, grind =] theorem nfHamelBoltzmann_apply
    (ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (s r : Fin m) (q : Fin (m + κ) → ℝ) (t : ℝ) :
    nfHamelBoltzmann ξ ν s r q t = -hamelBoltzmannCoeff ξ ν s r q t := by rfl

/-- Time-dependent transpositional coefficient $\gamma_r^\nu$ for an explicit linear
constraint $\dot{q}_{m+\nu} = \sum_{s=1}^m \xi_{\nu, s}(q, t)\,\dot{q}_s + \eta_\nu(q, t)$. -/
noncomputable def nfTimeCoeff
    (ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (η : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r : Fin m) (q : Fin (m + κ) → ℝ) (t : ℝ) : ℝ :=
  -explicitLinearTimeCoeff ξ η ν r q t

theorem nfTimeCoeff_def
    (ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (η : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r : Fin m) (q : Fin (m + κ) → ℝ) (t : ℝ) :
    nfTimeCoeff ξ η ν r q t = -explicitLinearTimeCoeff ξ η ν r q t := by rfl

@[simp, grind =] theorem nfTimeCoeff_apply
    (ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (η : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r : Fin m) (q : Fin (m + κ) → ℝ) (t : ℝ) :
    nfTimeCoeff ξ η ν r q t = -explicitLinearTimeCoeff ξ η ν r q t := by rfl

/-- Transpositional rule for linear/affine kinematic constraints
$g_\nu(q, \dot{q}, t) = \sum_{j=1}^n a_{\nu, j}(q, t)\,\dot{q}_j + b_\nu(q, t)$. -/
theorem section3_linear_transpositionalRule
    {a : Fin κ → Fin n → (Fin n → ℝ) → ℝ → ℝ}
    {b : Fin κ → (Fin n → ℝ) → ℝ → ℝ}
    (ν : Fin κ) {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (ha : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ a ν i (q s) s) t)
    (hdq : DifferentiableAt ℝ dq t) :
    totalVar (linearConstraint a b ν) q dq ddq t -
        deriv (fun s ↦ cetaevVar (linearConstraint a b ν) q dq s) t =
      ∑ j : Fin n, velPartial j (linearConstraint a b ν) (q t) (deriv q t) t *
        (ddq t j - deriv (fun s ↦ dq s j) t) -
      ∑ j : Fin n, lagrangianDeriv j (linearConstraint a b ν) q t * dq t j := by
  simp only [velPartial_linearConstraint]
  exact transpositionalRule_linearConstraint ν ha hdq

/-- Exact transpositional identity for explicit linear constraints
$\dot{q}_{m+\nu} = \sum_{s=1}^m \xi_{\nu, s}(q, t)\,\dot{q}_s + \eta_\nu(q, t)$, including
the dependent-coordinate Četaev residual
$-\sum_{\mu=1}^\kappa \partial_{q_{m+\mu}} \alpha_\nu \, \delta^{(c)} g_\mu$. -/
theorem section3_explicitLinear_transpositionalRule_general
    (ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (η : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) {q dq ddq : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hξ : ∀ μ : Fin κ, ∀ s : Fin m, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ ξ μ s p.1 p.2) (q t, t))
    (hη : ∀ μ : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ η μ p.1 p.2) (q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t)
    (hq_constr : ∀ μ : Fin κ,
      explicitConstraint (fun μ' q' v_m τ ↦ ∑ s : Fin m, ξ μ' s q' τ * v_m s + η μ' q' τ)
        μ (q t) (deriv q t) t = 0) :
    let α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ :=
      fun μ q' v_m τ ↦ ∑ s : Fin m, ξ μ s q' τ * v_m s + η μ q' τ
    totalVar (explicitConstraint α ν) q dq ddq t -
        deriv (fun τ ↦ cetaevVar (explicitConstraint α ν) q dq τ) t =
      (ddq t (Fin.natAdd m ν) - deriv (fun τ ↦ dq τ (Fin.natAdd m ν)) t) -
        ∑ r : Fin m, ξ ν r (q t) t *
          (ddq t (Fin.castAdd κ r) - deriv (fun τ ↦ dq τ (Fin.castAdd κ r)) t) -
        ∑ r : Fin m, ∑ s : Fin m,
          nfHamelBoltzmann ξ ν s r (q t) t * deriv q t (Fin.castAdd κ s) *
            dq t (Fin.castAdd κ r) -
        ∑ r : Fin m, nfTimeCoeff ξ η ν r (q t) t * dq t (Fin.castAdd κ r) -
        ∑ μ : Fin κ,
          partialDeriv (Fin.natAdd m μ)
            (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) *
            cetaevVar (explicitConstraint α μ) q dq t := by
  intro α
  have htr := transpositionalRule_explicitLinear ξ η ν (ddq := ddq) hξ hη hq hdq_q hdq hq_constr
  dsimp only at htr ⊢
  rw [htr]
  have hsum :
      (∑ r : Fin m,
        (∑ s : Fin m, hamelBoltzmannCoeff ξ ν s r (q t) t * deriv q t (Fin.castAdd κ s) +
          explicitLinearTimeCoeff ξ η ν r (q t) t) * dq t (Fin.castAdd κ r)) =
      -(∑ r : Fin m, ∑ s : Fin m,
        nfHamelBoltzmann ξ ν s r (q t) t * deriv q t (Fin.castAdd κ s) *
          dq t (Fin.castAdd κ r)) -
      (∑ r : Fin m, nfTimeCoeff ξ η ν r (q t) t * dq t (Fin.castAdd κ r)) := by
    simp only [nfHamelBoltzmann_apply, nfTimeCoeff_apply, neg_mul, Finset.sum_neg_distrib,
      add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    ring
  rw [hsum]
  ring

/-- Explicit linear transpositional rule under the Četaev condition $(A)$ at `t`. -/
theorem section3_explicitLinear_transpositionalRule
    (ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (η : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) {q dq ddq : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hξ : ∀ μ : Fin κ, ∀ s : Fin m, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ ξ μ s p.1 p.2) (q t, t))
    (hη : ∀ μ : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ η μ p.1 p.2) (q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t)
    (hq_constr : ∀ μ : Fin κ,
      explicitConstraint (fun μ' q' v_m τ ↦ ∑ s : Fin m, ξ μ' s q' τ * v_m s + η μ' q' τ)
        μ (q t) (deriv q t) t = 0)
    (hcetaev : SatisfiesCetaev
      (explicitConstraint (fun μ' q' v_m τ ↦ ∑ s : Fin m, ξ μ' s q' τ * v_m s + η μ' q' τ))
      q dq t) :
    let α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ :=
      fun μ q' v_m τ ↦ ∑ s : Fin m, ξ μ s q' τ * v_m s + η μ q' τ
    totalVar (explicitConstraint α ν) q dq ddq t -
        deriv (fun τ ↦ cetaevVar (explicitConstraint α ν) q dq τ) t =
      (ddq t (Fin.natAdd m ν) - deriv (fun τ ↦ dq τ (Fin.natAdd m ν)) t) -
        ∑ r : Fin m, ξ ν r (q t) t *
          (ddq t (Fin.castAdd κ r) - deriv (fun τ ↦ dq τ (Fin.castAdd κ r)) t) -
        ∑ r : Fin m, ∑ s : Fin m,
          nfHamelBoltzmann ξ ν s r (q t) t * deriv q t (Fin.castAdd κ s) *
            dq t (Fin.castAdd κ r) -
        ∑ r : Fin m, nfTimeCoeff ξ η ν r (q t) t * dq t (Fin.castAdd κ r) := by
  intro α
  have hgen := section3_explicitLinear_transpositionalRule_general ξ η ν (ddq := ddq)
    hξ hη hq hdq_q hdq hq_constr
  dsimp only at hgen ⊢
  have hzero :
      (∑ μ : Fin κ,
        partialDeriv (Fin.natAdd m μ)
          (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) *
          cetaevVar (explicitConstraint α μ) q dq t) = 0 :=
    Finset.sum_eq_zero fun μ _ ↦ by rw [(satisfiesCetaev_iff.mp hcetaev) μ, mul_zero]
  rw [hgen, hzero, sub_zero]

/-- For autonomous explicit linear constraints ($\eta = 0$ and $\partial_t \xi = 0$), the
time-dependent transpositional coefficients $\gamma_r^\nu$ vanish identically. -/
theorem section3_explicitLinear_autonomous
    (ξ : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (η : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r : Fin m) (q : Fin (m + κ) → ℝ) (t : ℝ)
    (hη : ∀ μ q', η μ q' t = 0) (hξ : deriv (fun τ ↦ ξ ν r q τ) t = 0) :
    nfTimeCoeff ξ η ν r q t = 0 := by
  rw [nfTimeCoeff_apply, explicitLinearTimeCoeff_eq_zero_of_autonomous ξ η ν r q t hη hξ, neg_zero]

/-- Counterexample showing that for an explicit linear constraint
$\dot{q}_1 = q_1 \dot{q}_0$ ($n = 2$, $\kappa = 1$, $m = 1$) along $\mathbf{q}(t) = (t, 0)$ with
$\delta \mathbf{q}(t) = (0, 1)$ and $\delta \dot{\mathbf{q}}(t) = (0, 0)$, the constraint
$g_1 = 0$, regularity, global commutation $(C_0)$, and $\delta q_0 = 0$ all hold, yet the
unrepaired explicit transpositional right-hand side equals `0` while both the left-hand side and
the repaired right-hand side with $-\partial_{q_1} \alpha_1 \, \delta^{(c)} g_1$ equal `-1`. -/
theorem section3_erratum_trlinexpl_counterexample :
    ∃ (ξ : Fin 1 → Fin 1 → (Fin (1 + 1) → ℝ) → ℝ → ℝ)
      (η : Fin 1 → (Fin (1 + 1) → ℝ) → ℝ → ℝ)
      (q dq ddq : ℝ → Fin (1 + 1) → ℝ) (t : ℝ),
      let α : Fin 1 → (Fin (1 + 1) → ℝ) → (Fin 1 → ℝ) → ℝ → ℝ :=
        fun μ q' v_m τ ↦ ∑ s : Fin 1, ξ μ s q' τ * v_m s + η μ q' τ
      (∀ μ : Fin 1, ∀ s : Fin 1, ContDiffAt ℝ 2
        (fun p : (Fin (1 + 1) → ℝ) × ℝ ↦ ξ μ s p.1 p.2) (q t, t)) ∧
      (∀ μ : Fin 1, ContDiffAt ℝ 2
        (fun p : (Fin (1 + 1) → ℝ) × ℝ ↦ η μ p.1 p.2) (q t, t)) ∧
      DifferentiableAt ℝ q t ∧
      DifferentiableAt ℝ (deriv q) t ∧
      DifferentiableAt ℝ dq t ∧
      explicitConstraint α 0 (q t) (deriv q t) t = 0 ∧
      IsRegularConstraint (explicitConstraint α) (q t) (deriv q t) t ∧
      SatisfiesCommutation dq ddq t ∧
      dq t (Fin.castAdd 1 0) = 0 ∧
      totalVar (explicitConstraint α 0) q dq ddq t -
        deriv (fun τ ↦ cetaevVar (explicitConstraint α 0) q dq τ) t = -1 ∧
      (ddq t (Fin.natAdd 1 0) - deriv (fun τ ↦ dq τ (Fin.natAdd 1 0)) t) -
        ∑ r : Fin 1, ξ 0 r (q t) t *
          (ddq t (Fin.castAdd 1 r) - deriv (fun τ ↦ dq τ (Fin.castAdd 1 r)) t) -
        ∑ r : Fin 1, ∑ s : Fin 1,
          nfHamelBoltzmann ξ 0 s r (q t) t * deriv q t (Fin.castAdd 1 s) *
            dq t (Fin.castAdd 1 r) -
        ∑ r : Fin 1, nfTimeCoeff ξ η 0 r (q t) t * dq t (Fin.castAdd 1 r) = 0 ∧
      (ddq t (Fin.natAdd 1 0) - deriv (fun τ ↦ dq τ (Fin.natAdd 1 0)) t) -
        ∑ r : Fin 1, ξ 0 r (q t) t *
          (ddq t (Fin.castAdd 1 r) - deriv (fun τ ↦ dq τ (Fin.castAdd 1 r)) t) -
        ∑ r : Fin 1, ∑ s : Fin 1,
          nfHamelBoltzmann ξ 0 s r (q t) t * deriv q t (Fin.castAdd 1 s) *
            dq t (Fin.castAdd 1 r) -
        ∑ r : Fin 1, nfTimeCoeff ξ η 0 r (q t) t * dq t (Fin.castAdd 1 r) -
        ∑ μ : Fin 1,
          partialDeriv (Fin.natAdd 1 μ)
            (fun q' ↦ α 0 q' (projFirst 1 1 (deriv q t)) t) (q t) *
            cetaevVar (explicitConstraint α μ) q dq t = -1 := by
  let ξ : Fin 1 → Fin 1 → (Fin (1 + 1) → ℝ) → ℝ → ℝ := fun _ _ q' _ ↦ q' 1
  let η : Fin 1 → (Fin (1 + 1) → ℝ) → ℝ → ℝ := fun _ _ _ ↦ 0
  let α : Fin 1 → (Fin (1 + 1) → ℝ) → (Fin 1 → ℝ) → ℝ → ℝ :=
    fun μ q' v_m τ ↦ ∑ s : Fin 1, ξ μ s q' τ * v_m s + η μ q' τ
  let q : ℝ → Fin (1 + 1) → ℝ := fun s ↦ ![s, 0]
  let dq : ℝ → Fin (1 + 1) → ℝ := fun _ ↦ ![0, 1]
  let ddq : ℝ → Fin (1 + 1) → ℝ := fun _ ↦ ![0, 0]
  have hq_all : ∀ s : ℝ, DifferentiableAt ℝ q s := fun s ↦ differentiableAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact differentiableAt_id
    · exact differentiableAt_const 0
  have hderiv_q : deriv q = fun _ : ℝ ↦ ![1, 0] := funext fun s ↦ by
    ext i; rw [← deriv_pi_apply (hq_all s) i]; fin_cases i <;> simp [q]
  have hdq_q : DifferentiableAt ℝ (deriv q) 0 := by
    rw [hderiv_q]; exact differentiableAt_const _
  have hdq : DifferentiableAt ℝ dq 0 := differentiableAt_const _
  have hconstr : explicitConstraint α 0 (q 0) (deriv q 0) 0 = 0 := by
    rw [explicitConstraint_apply, hderiv_q]
    simp [α, ξ, η, q, projFirst_apply]
  have hξ_c2 : ∀ μ : Fin 1, ∀ s : Fin 1, ContDiffAt ℝ 2
      (fun p : (Fin (1 + 1) → ℝ) × ℝ ↦ ξ μ s p.1 p.2) (q 0, 0) := fun _ _ ↦
    ((contDiff_apply ℝ (fun _ : Fin (1 + 1) ↦ ℝ) 1).comp contDiff_fst).contDiffAt
  have hη_c2 : ∀ μ : Fin 1, ContDiffAt ℝ 2
      (fun p : (Fin (1 + 1) → ℝ) × ℝ ↦ η μ p.1 p.2) (q 0, 0) := fun _ ↦ contDiff_const.contDiffAt
  have hreg : IsRegularConstraint (explicitConstraint α) (q 0) (deriv q 0) 0 := by
    refine isRegularConstraint_of_rightInverse (Matrix.of ![![0], ![1]]) ?_
    ext ν μ; obtain rfl := Subsingleton.elim ν 0; obtain rfl := Subsingleton.elim μ 0
    have hα_vel : DifferentiableAt ℝ (fun v' ↦ α 0 (q 0) v' 0) (projFirst 1 1 (deriv q 0)) := by
      simp only [α, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ξ, η, add_zero]
      exact (differentiableAt_pi.mp differentiableAt_id 0).const_mul (q 0 1)
    rw [Matrix.mul_apply, Fin.sum_univ_two, velJacobian_apply, velJacobian_apply]
    change velPartial (Fin.castAdd 1 0) (explicitConstraint α 0) (q 0) (deriv q 0) 0 * 0 +
      velPartial (Fin.natAdd 1 0) (explicitConstraint α 0) (q 0) (deriv q 0) 0 * 1 =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
    rw [velPartial_explicitConstraint_natAdd α 0 0 hα_vel]
    simp
  have hcomm : SatisfiesCommutation dq ddq 0 := by
    rw [satisfiesCommutation_iff]
    intro i; fin_cases i <;> simp [dq, ddq]
  have hdq0 : dq 0 (Fin.castAdd 1 0) = 0 := by simp [dq]
  have hderiv_dq_zero : ∀ i : Fin (1 + 1), deriv (fun τ ↦ dq τ i) 0 = 0 := fun i ↦ by
    have hconst : (fun τ ↦ dq τ i) = fun _ ↦ dq 0 i := rfl
    rw [hconst, deriv_const]
  have hrhs0 :
      (ddq 0 (Fin.natAdd 1 0) - deriv (fun τ ↦ dq τ (Fin.natAdd 1 0)) 0) -
        ∑ r : Fin 1, ξ 0 r (q 0) 0 *
          (ddq 0 (Fin.castAdd 1 r) - deriv (fun τ ↦ dq τ (Fin.castAdd 1 r)) 0) -
        ∑ r : Fin 1, ∑ s : Fin 1,
          nfHamelBoltzmann ξ 0 s r (q 0) 0 * deriv q 0 (Fin.castAdd 1 s) *
            dq 0 (Fin.castAdd 1 r) -
        ∑ r : Fin 1, nfTimeCoeff ξ η 0 r (q 0) 0 * dq 0 (Fin.castAdd 1 r) = 0 := by
    simp [ddq, dq, hderiv_dq_zero, q, ξ]
  have hgen := section3_explicitLinear_transpositionalRule_general ξ η 0 (ddq := ddq)
    hξ_c2 hη_c2 (hq_all 0) hdq_q hdq fun μ ↦ by
    obtain rfl := Subsingleton.elim μ 0; exact hconstr
  dsimp only at hgen
  have hα_vel : DifferentiableAt ℝ (fun v' ↦ α 0 (q 0) v' 0) (projFirst 1 1 (deriv q 0)) := by
    simp only [α, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ξ, η, add_zero]
    exact (differentiableAt_pi.mp differentiableAt_id 0).const_mul (q 0 1)
  have hcet_val : cetaevVar (explicitConstraint α 0) q dq 0 = 1 := by
    rw [cetaevVar_explicitConstraint α hα_vel]
    simp [dq, q]
  have hpos_val :
      partialDeriv (Fin.natAdd 1 0) (fun q' ↦ α 0 q' (projFirst 1 1 (deriv q 0)) 0) (q 0) = 1 := by
    have hfun :
        (fun q' ↦ α 0 q' (projFirst 1 1 (deriv q 0)) 0) = fun q' : Fin (1 + 1) → ℝ ↦ q' 1 := by
      ext q'
      simp [α, ξ, η, projFirst_apply, hderiv_q]
    change partialDeriv 1 (fun q' ↦ α 0 q' (projFirst 1 1 (deriv q 0)) 0) (q 0) = 1
    rw [hfun, partialDeriv_coord_self]
  have hrep :
      (ddq 0 (Fin.natAdd 1 0) - deriv (fun τ ↦ dq τ (Fin.natAdd 1 0)) 0) -
        ∑ r : Fin 1, ξ 0 r (q 0) 0 *
          (ddq 0 (Fin.castAdd 1 r) - deriv (fun τ ↦ dq τ (Fin.castAdd 1 r)) 0) -
        ∑ r : Fin 1, ∑ s : Fin 1,
          nfHamelBoltzmann ξ 0 s r (q 0) 0 * deriv q 0 (Fin.castAdd 1 s) *
            dq 0 (Fin.castAdd 1 r) -
        ∑ r : Fin 1, nfTimeCoeff ξ η 0 r (q 0) 0 * dq 0 (Fin.castAdd 1 r) -
        ∑ μ : Fin 1,
          partialDeriv (Fin.natAdd 1 μ)
            (fun q' ↦ α 0 q' (projFirst 1 1 (deriv q 0)) 0) (q 0) *
            cetaevVar (explicitConstraint α μ) q dq 0 = -1 := by
    rw [hrhs0, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hpos_val, hcet_val]
    norm_num
  have hlhs :
      totalVar (explicitConstraint α 0) q dq ddq 0 -
        deriv (fun τ ↦ cetaevVar (explicitConstraint α 0) q dq τ) 0 = -1 := by
    rw [hgen, hrep]
  exact ⟨ξ, η, q, dq, ddq, 0,
    hξ_c2, hη_c2, hq_all 0, hdq_q, hdq, hconstr, hreg, hcomm, hdq0, hlhs, hrhs0, hrep⟩

end LinearKinematicConstraints

/-! ### Linear homogeneous constraints -/

section LinearHomogeneousConstraints

variable {κ n : ℕ}

/-- Skew-symmetric nonholonomicity matrix $\mathbb{A}_\nu(q)$ and exterior-derivative pairing
$\sum_{j=1}^n (\mathcal{D}_j g_\nu)\,\delta q_j =
\dot{\mathbf{q}} \cdot (\mathbb{A}_\nu(\mathbf{q})\,\delta \mathbf{q})$ for linear homogeneous
constraints
$g_\nu(\mathbf{q}, \dot{\mathbf{q}}) = \sum_{j=1}^n a_{\nu, j}(\mathbf{q})\,\dot{q}_j$. -/
theorem section3_linearHomog_skewMatrix
    (a : Fin κ → Fin n → (Fin n → ℝ) → ℝ) (ν : Fin κ)
    {q : ℝ → Fin n → ℝ} {t : ℝ}
    (ha : ∀ k : Fin n, DifferentiableAt ℝ (a ν k) (q t))
    (hq : DifferentiableAt ℝ q t) (dq : Fin n → ℝ) :
    (nonholonomicitySkewMatrix (a ν) (q t)).transpose =
        -nonholonomicitySkewMatrix (a ν) (q t) ∧
      ∑ j : Fin n, lagrangianDeriv j (linearHomogConstraint (a ν)) q t * dq j =
        dotProduct (deriv q t) ((nonholonomicitySkewMatrix (a ν) (q t)).mulVec dq) :=
  ⟨transpose_nonholonomicitySkewMatrix (a ν) (q t),
    sum_lagrangianDeriv_linearHomogConstraint_eq_dotProduct_mulVec ha hq dq⟩

/-- For a linear homogeneous constraint, $\sum_{j=1}^n (\mathcal{D}_j g_\nu)\,\delta q_j = 0$
whenever $\delta \mathbf{q}$ and $\dot{\mathbf{q}}$ are collinear. -/
theorem section3_linearHomog_parallel_vanishes
    (a : Fin κ → Fin n → (Fin n → ℝ) → ℝ) (ν : Fin κ)
    {q : ℝ → Fin n → ℝ} {t : ℝ}
    (ha : ∀ k : Fin n, DifferentiableAt ℝ (a ν k) (q t))
    (hq : DifferentiableAt ℝ q t) {dq : Fin n → ℝ}
    (hpar : (∃ c : ℝ, dq = c • deriv q t) ∨ (∃ c : ℝ, deriv q t = c • dq)) :
    ∑ j : Fin n, lagrangianDeriv j (linearHomogConstraint (a ν)) q t * dq j = 0 :=
  sum_lagrangianDeriv_linearHomogConstraint_eq_zero_of_smul ha hq hpar

/-- In dimension $n = 2$, every regular linear homogeneous constraint satisfies
$\dot{\mathbf{q}} \cdot (\mathbb{A}(\mathbf{q})\,\delta \mathbf{q}) = 0$ and
$\sum_{j=0}^1 (\mathcal{D}_j g)\,\delta q_j = 0$ along $g = 0$ and $\delta^{(c)} g = 0$. -/
theorem section3_linearHomog_fin_two_vanishes
    {a : Fin 2 → (Fin 2 → ℝ) → ℝ} {q : ℝ → Fin 2 → ℝ} {t : ℝ}
    (ha_diff : ∀ k : Fin 2, DifferentiableAt ℝ (a k) (q t))
    (hq : DifferentiableAt ℝ q t)
    (ha0 : a 0 (q t) ≠ 0 ∨ a 1 (q t) ≠ 0)
    (hg : linearHomogConstraint a (q t) (deriv q t) t = 0)
    {dq : Fin 2 → ℝ}
    (hdq : cetaevVar (linearHomogConstraint a) q (fun _ ↦ dq) t = 0) :
    dotProduct (deriv q t) ((nonholonomicitySkewMatrix a (q t)).mulVec dq) = 0 ∧
      ∑ j : Fin 2, lagrangianDeriv j (linearHomogConstraint a) q t * dq j = 0 := by
  have hsum := sum_lagrangianDeriv_linearHomogConstraint_fin_two_eq_zero ha_diff hq ha0 hg hdq
  refine ⟨?_, hsum⟩
  rw [← sum_lagrangianDeriv_linearHomogConstraint_eq_dotProduct_mulVec ha_diff hq dq]
  exact hsum

/-- In dimension $n = 3$, there exists a regular smooth linear homogeneous constraint satisfying
$g = 0$ and $\delta^{(c)} g = 0$ for which both
$\dot{\mathbf{q}} \cdot (\mathbb{A}(\mathbf{q})\,\delta \mathbf{q})$ and
$\sum_{j=0}^2 (\mathcal{D}_j g)\,\delta q_j$ are nonzero. -/
theorem section3_linearHomog_fin_three_nonvanishing :
    ∃ (a : Fin 3 → (Fin 3 → ℝ) → ℝ) (q : ℝ → Fin 3 → ℝ) (dq : Fin 3 → ℝ) (t : ℝ),
      (∀ k : Fin 3, ContDiff ℝ 2 (a k)) ∧
      DifferentiableAt ℝ q t ∧
      (a 0 (q t) ≠ 0 ∨ a 1 (q t) ≠ 0 ∨ a 2 (q t) ≠ 0) ∧
      linearHomogConstraint a (q t) (deriv q t) t = 0 ∧
      cetaevVar (linearHomogConstraint a) q (fun _ ↦ dq) t = 0 ∧
      dotProduct (deriv q t) ((nonholonomicitySkewMatrix a (q t)).mulVec dq) ≠ 0 ∧
      ∑ j : Fin 3, lagrangianDeriv j (linearHomogConstraint a) q t * dq j ≠ 0 := by
  let a : Fin 3 → (Fin 3 → ℝ) → ℝ := fun k x ↦ if k = 0 then -x 1 else if k = 1 then 0 else 1
  let q : ℝ → Fin 3 → ℝ := fun s ↦ ![0, s, 0]
  let dq : Fin 3 → ℝ := ![1, 0, 0]
  have ha_cd : ∀ k : Fin 3, ContDiff ℝ 2 (a k) := fun k ↦ by
    fin_cases k
    · exact (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).neg
    · exact contDiff_const
    · exact contDiff_const
  have ha_nz : a 0 (q 0) ≠ 0 ∨ a 1 (q 0) ≠ 0 ∨ a 2 (q 0) ≠ 0 :=
    Or.inr (Or.inr (by norm_num [a]))
  have hq_all : ∀ s : ℝ, DifferentiableAt ℝ q s := fun s ↦ differentiableAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact differentiableAt_const _
    · exact differentiableAt_id
    · exact differentiableAt_const _
  have hderiv : deriv q 0 = ![0, 1, 0] := by
    ext i; rw [← deriv_pi_apply (hq_all 0) i]; fin_cases i <;> simp [q]
  have hg0 : linearHomogConstraint a (q 0) (deriv q 0) 0 = 0 := by
    rw [linearHomogConstraint_apply, Fin.sum_univ_three, hderiv]
    norm_num [a, q]
  have hcet : cetaevVar (linearHomogConstraint a) q (fun _ ↦ dq) 0 = 0 := by
    rw [cetaevVar_apply, Fin.sum_univ_three]
    simp only [velPartial_linearHomogConstraint]
    norm_num [a, q, dq]
  have ha_diff : ∀ k : Fin 3, DifferentiableAt ℝ (a k) (q 0) :=
    fun k ↦ (ha_cd k).differentiable (by norm_num) (q 0)
  have hsum : ∑ j : Fin 3, lagrangianDeriv j (linearHomogConstraint a) q 0 * dq j ≠ 0 := by
    rw [Fin.sum_univ_three]
    have hdq1 : dq 1 = 0 := rfl
    have hdq2 : dq 2 = 0 := rfl
    have hld0 : lagrangianDeriv 0 (linearHomogConstraint a) q 0 = -1 := by
      rw [lagrangianDeriv_linearHomogConstraint_eq ha_diff (hq_all 0) 0,
        Fin.sum_univ_three, hderiv]
      have ha0_fun : a 0 = fun x : Fin 3 → ℝ ↦ -x 1 := rfl
      have ha1_fun : a 1 = fun _ : Fin 3 → ℝ ↦ 0 := rfl
      have hp10 : partialDeriv 1 (a 0) (q 0) = -1 := by
        rw [ha0_fun, partialDeriv_neg, partialDeriv_coord_self]
      have hp01 : partialDeriv 0 (a 1) (q 0) = 0 := by
        rw [ha1_fun, partialDeriv_const]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_zero, mul_one, zero_add, add_zero, hp10, hp01, sub_zero]
    rw [hdq1, hdq2, hld0]
    norm_num [dq]
  have hdot : dotProduct (deriv q 0) ((nonholonomicitySkewMatrix a (q 0)).mulVec dq) ≠ 0 := by
    rw [← sum_lagrangianDeriv_linearHomogConstraint_eq_dotProduct_mulVec ha_diff (hq_all 0) dq]
    exact hsum
  exact ⟨a, q, dq, 0, ha_cd, hq_all 0, ha_nz, hg0, hcet, hdot, hsum⟩

end LinearHomogeneousConstraints

/-! ### Exact constraints and universal commutation -/

section ExactConstraintsSection

variable {κ n : ℕ}

/-- Annihilation of the Lagrangian derivative of an exact constraint
$\mathcal{D}_i \dot{f}_\nu(\mathbf{q})(t) = 0$. -/
theorem section3_exact_lagrangianDeriv_zero
    (f : Fin κ → (Fin n → ℝ) → ℝ → ℝ) (ν : Fin κ) (i : Fin n)
    {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f ν p.1 p.2) (q t, t))
    (hq : DifferentiableAt ℝ q t) :
    lagrangianDeriv i (exactConstraint (f ν)) q t = 0 :=
  lagrangianDeriv_exactConstraint_eq_zero i hf hq

/-- Transpositional rule for an exact constraint $\dot{f}_\nu(\mathbf{q}, \dot{\mathbf{q}}, t)$. -/
theorem section3_exact_transpositionalRule
    (f : Fin κ → (Fin n → ℝ) → ℝ → ℝ) (ν : Fin κ)
    {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f ν p.1 p.2) (q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ dq t) :
    totalVar (exactConstraint (f ν)) q dq ddq t -
        deriv (fun s ↦ cetaevVar (exactConstraint (f ν)) q dq s) t =
      ∑ j : Fin n, partialDeriv j (fun q' ↦ f ν q' t) (q t) *
        (ddq t j - deriv (fun s ↦ dq s j) t) :=
  transpositionalRule_exactConstraint hf hq hdq

/-- Commutation characterization for state–time variations $\delta^{(v)} f_\nu$: for a fixed
$C^2$ function $f_\nu$, $\frac{d}{dt}(\delta^{(v)} f_\nu) = \delta^{(v)} \dot{f}_\nu$ holds if
and only if $\sum_{j=1}^n \frac{\partial f_\nu}{\partial q_j}
(\delta \dot{q}_j - \frac{d}{dt}\delta q_j) = 0$, and it holds for all $C^2$ functions $f_\nu$
if and only if global commutation $(C_0)$ holds. -/
theorem section3_remark3_1_commutation
    {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ dq t) :
    (∀ f : (Fin n → ℝ) → ℝ → ℝ,
      ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2) (q t, t) →
      (deriv (fun s ↦ stateTimeVar f q dq s) t = totalVar (exactConstraint f) q dq ddq t ↔
        ∑ j : Fin n, partialDeriv j (fun q' ↦ f q' t) (q t) *
          (ddq t j - deriv (fun s ↦ dq s j) t) = 0)) ∧
    ((∀ f : (Fin n → ℝ) → ℝ → ℝ,
      ContDiff ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2) →
      deriv (fun s ↦ stateTimeVar f q dq s) t = totalVar (exactConstraint f) q dq ddq t) ↔
      SatisfiesCommutation dq ddq t) := by
  refine ⟨fun f hf ↦ ?_, forall_deriv_stateTimeVar_eq_iff_satisfiesCommutation hq hdq⟩
  have hdiff := deriv_stateTimeVar_sub_totalVar_exactConstraint_eq (ddq := ddq) hf hq hdq
  rw [← sub_eq_zero, hdiff, neg_eq_zero]

end ExactConstraintsSection

/-! ### Integrating factors -/

section IntegratingFactorsSection

variable {κ n : ℕ}

/-- Pfaffian coefficient identities $\phi_\nu a_{\nu, i} = \partial_{q_i} f_\nu$ and
$\phi_\nu b_\nu = \partial_t f_\nu$ for a constraint admitting an integrating factor. -/
theorem section3_integratingFactor_relations
    {φ : Fin κ → (Fin n → ℝ) → ℝ → ℝ}
    {f : Fin κ → (Fin n → ℝ) → ℝ → ℝ}
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {a : Fin κ → Fin n → (Fin n → ℝ) → ℝ → ℝ}
    {b : Fin κ → (Fin n → ℝ) → ℝ → ℝ}
    (ν : Fin κ) (hif : IsIntegratingFactor (φ ν) (f ν) (g ν))
    {q : Fin n → ℝ} {t : ℝ}
    (hg : ∀ v : Fin n → ℝ, g ν q v t = ∑ j : Fin n, a ν j q t * v j + b ν q t)
    (i : Fin n) :
    φ ν q t * a ν i q t = partialDeriv i (fun q' ↦ f ν q' t) q ∧
      φ ν q t * b ν q t = deriv (fun s ↦ f ν q s) t :=
  isIntegratingFactor_linear_coeffs hif hg i

/-- Spatial and mixed space–time Frobenius closure conditions for a Pfaffian constraint admitting
an integrating factor. -/
theorem section3_integratingFactor_closure
    {φ : Fin κ → (Fin n → ℝ) → ℝ → ℝ}
    {f : Fin κ → (Fin n → ℝ) → ℝ → ℝ}
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {a : Fin κ → Fin n → (Fin n → ℝ) → ℝ → ℝ}
    {b : Fin κ → (Fin n → ℝ) → ℝ → ℝ}
    (ν : Fin κ) {q : Fin n → ℝ} {t : ℝ} (i j : Fin n)
    (hif : IsIntegratingFactor (φ ν) (f ν) (g ν))
    (hg : ∀ q' v s, g ν q' v s = ∑ k : Fin n, a ν k q' s * v k + b ν q' s)
    (hφ : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ φ ν p.1 p.2) (q, t))
    (hf : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f ν p.1 p.2) (q, t))
    (ha : ∀ k : Fin n, ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ a ν k p.1 p.2) (q, t))
    (hb : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ b ν p.1 p.2) (q, t)) :
    φ ν q t *
        (partialDeriv j (fun q' ↦ a ν i q' t) q - partialDeriv i (fun q' ↦ a ν j q' t) q) =
      a ν j q t * partialDeriv i (fun q' ↦ φ ν q' t) q -
        a ν i q t * partialDeriv j (fun q' ↦ φ ν q' t) q ∧
    φ ν q t * (deriv (fun s ↦ a ν i q s) t - partialDeriv i (fun q' ↦ b ν q' t) q) =
      b ν q t * partialDeriv i (fun q' ↦ φ ν q' t) q -
        a ν i q t * deriv (fun s ↦ φ ν q s) t :=
  ⟨isIntegratingFactor_closure_pos i j hif hg hφ hf ha,
    isIntegratingFactor_closure_time i hif hg hφ hf (ha i) hb⟩

/-- General Lagrangian derivative identity for an integrating factor:
$\phi_\nu \mathcal{D}_j g_\nu = g_\nu \partial_{q_j} \phi_\nu -
\dot{\phi}_\nu \partial_{\dot{q}_j} g_\nu$. -/
theorem section3_prop3_1
    {φ : Fin κ → (Fin n → ℝ) → ℝ → ℝ}
    {f : Fin κ → (Fin n → ℝ) → ℝ → ℝ}
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    (ν : Fin κ) (j : Fin n) {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hif : IsIntegratingFactor (φ ν) (f ν) (g ν))
    (hφ_q : DifferentiableAt ℝ (fun q' ↦ φ ν q' t) (q t))
    (hφ_t : DifferentiableAt ℝ (fun s ↦ φ ν (q s) s) t)
    (hf : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f ν p.1 p.2) (q t, t))
    (hg : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t) :
    φ ν (q t) t * lagrangianDeriv j (g ν) q t =
      g ν (q t) (deriv q t) t * partialDeriv j (fun q' ↦ φ ν q' t) (q t) -
        deriv (fun s ↦ φ ν (q s) s) t * velPartial j (g ν) (q t) (deriv q t) t :=
  mul_lagrangianDeriv_of_isIntegratingFactor j hif hφ_q hφ_t hf hg hq hdq

/-- On the constraint manifold $g_\nu = 0$, an integrating factor satisfies
$\phi_\nu \mathcal{D}_j g_\nu = -\dot{\phi}_\nu \partial_{\dot{q}_j} g_\nu$. -/
theorem section3_cor3_1
    {φ : Fin κ → (Fin n → ℝ) → ℝ → ℝ}
    {f : Fin κ → (Fin n → ℝ) → ℝ → ℝ}
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    (ν : Fin κ) (j : Fin n) {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hif : IsIntegratingFactor (φ ν) (f ν) (g ν))
    (hφ_q : DifferentiableAt ℝ (fun q' ↦ φ ν q' t) (q t))
    (hφ_t : DifferentiableAt ℝ (fun s ↦ φ ν (q s) s) t)
    (hf : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f ν p.1 p.2) (q t, t))
    (hg : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hg0 : g ν (q t) (deriv q t) t = 0) :
    φ ν (q t) t * lagrangianDeriv j (g ν) q t =
      -deriv (fun s ↦ φ ν (q s) s) t * velPartial j (g ν) (q t) (deriv q t) t :=
  mul_lagrangianDeriv_of_isIntegratingFactor_of_eq_zero j hif hφ_q hφ_t hf hg hq hdq hg0

/-- If $g_\nu$ admits an integrating factor $\phi_\nu$ with $\phi_\nu(\mathbf{q}(t), t) \neq 0$,
then along $g_\nu = 0$ and the Četaev condition $(A)$,
$\sum_{j=1}^n (\mathcal{D}_j g_\nu)\,\delta q_j = 0$. -/
theorem section3_prop3_2
    {φ : Fin κ → (Fin n → ℝ) → ℝ → ℝ}
    {f : Fin κ → (Fin n → ℝ) → ℝ → ℝ}
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    (ν : Fin κ) {q dq : ℝ → Fin n → ℝ} {t : ℝ}
    (hif : IsIntegratingFactor (φ ν) (f ν) (g ν))
    (hφ_q : DifferentiableAt ℝ (fun q' ↦ φ ν q' t) (q t))
    (hφ_t : DifferentiableAt ℝ (fun s ↦ φ ν (q s) s) t)
    (hf : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f ν p.1 p.2) (q t, t))
    (hg : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hg0 : g ν (q t) (deriv q t) t = 0)
    (hcet : cetaevVar (g ν) q dq t = 0) (hφ0 : φ ν (q t) t ≠ 0) :
    ∑ j : Fin n, lagrangianDeriv j (g ν) q t * dq t j = 0 :=
  sum_lagrangianDeriv_eq_zero_of_isIntegratingFactor hif hφ_q hφ_t hf hg hq hdq hg0 hcet hφ0

/-- Planar angular-momentum constraint $g_1 = q_2 \dot{q}_1 - q_1 \dot{q}_2$: exact Lagrangian
derivatives $\mathcal{D}_1 g_1 = 2 \dot{q}_2$ and $\mathcal{D}_2 g_1 = -2 \dot{q}_1$, integrating
factor $\phi_1 = q_1^{-2}$ on $q_1 \neq 0$, unconditional vanishing of
$\sum_j (\mathcal{D}_j g_1)\,\delta q_j$ under $g_1 = 0$, $(A)$, and $(q_1, q_2) \neq (0, 0)$, and
a non-degenerate trajectory witness where $\mathcal{D}_1 g_1 \neq 0$ and
$\mathcal{D}_2 g_1 \neq 0$. -/
theorem section3_example3_1 :
    let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ := fun q v _ ↦ q 1 * v 0 - q 0 * v 1
    let φ : (Fin 2 → ℝ) → ℝ → ℝ := fun q _ ↦ (q 0 ^ 2)⁻¹
    let f : (Fin 2 → ℝ) → ℝ → ℝ := fun q _ ↦ -q 1 / q 0
    (∀ (q : ℝ → Fin 2 → ℝ) (t : ℝ), DifferentiableAt ℝ q t →
      lagrangianDeriv 0 g q t = 2 * deriv q t 1 ∧
      lagrangianDeriv 1 g q t = -2 * deriv q t 0) ∧
    (∀ (q v : Fin 2 → ℝ) (t : ℝ), q 0 ≠ 0 →
      φ q t * g q v t = totalTimeJet f q v t) ∧
    (∀ (q dq : ℝ → Fin 2 → ℝ) (t : ℝ),
      DifferentiableAt ℝ q t →
      (q t 0 ≠ 0 ∨ q t 1 ≠ 0) →
      g (q t) (deriv q t) t = 0 →
      cetaevVar g q dq t = 0 →
      ∑ j : Fin 2, lagrangianDeriv j g q t * dq t j = 0) ∧
    (∃ (q dq : ℝ → Fin 2 → ℝ) (t : ℝ),
      DifferentiableAt ℝ q t ∧
      (q t 0 ≠ 0 ∨ q t 1 ≠ 0) ∧
      g (q t) (deriv q t) t = 0 ∧
      cetaevVar g q dq t = 0 ∧
      lagrangianDeriv 0 g q t ≠ 0 ∧
      lagrangianDeriv 1 g q t ≠ 0 ∧
      ∑ j : Fin 2, lagrangianDeriv j g q t * dq t j = 0) := by
  dsimp only
  let a : Fin 2 → (Fin 2 → ℝ) → ℝ := fun k q' ↦ if k = 0 then q' 1 else -q' 0
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ := fun q v _ ↦ q 1 * v 0 - q 0 * v 1
  have hg_eq : g = linearHomogConstraint a := by
    ext q v t; rw [linearHomogConstraint_apply, Fin.sum_univ_two]; simp [g, a]; ring
  have ha_diff : ∀ (k : Fin 2) (q' : Fin 2 → ℝ), DifferentiableAt ℝ (a k) q' := fun k q' ↦ by
    fin_cases k
    · exact (hasFDerivAt_apply (𝕜 := ℝ) 1 q').differentiableAt
    · exact (hasFDerivAt_apply (𝕜 := ℝ) 0 q').differentiableAt.neg
  have hderiv_formulas : ∀ (q : ℝ → Fin 2 → ℝ) (t : ℝ), DifferentiableAt ℝ q t →
      lagrangianDeriv 0 g q t = 2 * deriv q t 1 ∧
      lagrangianDeriv 1 g q t = -2 * deriv q t 0 := by
    intro q t hq
    rw [hg_eq]
    have ha0 : a 0 = fun q' : Fin 2 → ℝ ↦ q' 1 := rfl
    have ha1 : a 1 = fun q' : Fin 2 → ℝ ↦ -q' 0 := rfl
    have hp00 : partialDeriv 0 (a 0) (q t) = 0 := by
      rw [ha0, partialDeriv_coord_of_ne (by decide)]
    have hp10 : partialDeriv 1 (a 0) (q t) = 1 := by rw [ha0, partialDeriv_coord_self]
    have hp01 : partialDeriv 0 (a 1) (q t) = -1 := by
      rw [ha1, partialDeriv_neg, partialDeriv_coord_self]
    have hp11 : partialDeriv 1 (a 1) (q t) = 0 := by
      rw [ha1, partialDeriv_neg, partialDeriv_coord_of_ne (by decide), neg_zero]
    constructor
    · rw [lagrangianDeriv_linearHomogConstraint_eq (fun k ↦ ha_diff k (q t)) hq 0,
        Fin.sum_univ_two, hp00, hp10, hp01]; ring
    · rw [lagrangianDeriv_linearHomogConstraint_eq (fun k ↦ ha_diff k (q t)) hq 1,
        Fin.sum_univ_two, hp01, hp10, hp11]; ring
  have hif_chart : ∀ (q v : Fin 2 → ℝ) (t : ℝ), q 0 ≠ 0 →
      (q 0 ^ 2)⁻¹ * (q 1 * v 0 - q 0 * v 1) =
        totalTimeJet (fun q' _ ↦ -q' 1 / q' 0) q v t := by
    intro q v t hq0
    rw [totalTimeJet_apply, Fin.sum_univ_two, deriv_const, add_zero]
    have hnum : DifferentiableAt ℝ (fun q' : Fin 2 → ℝ ↦ -q' 1) q :=
      (hasFDerivAt_apply (𝕜 := ℝ) 1 q).differentiableAt.neg
    have hden : DifferentiableAt ℝ (fun q' : Fin 2 → ℝ ↦ q' 0) q :=
      (hasFDerivAt_apply (𝕜 := ℝ) 0 q).differentiableAt
    have hp0 : partialDeriv 0 (fun q' : Fin 2 → ℝ ↦ -q' 1 / q' 0) q = q 1 / q 0 ^ 2 := by
      rw [partialDeriv_div 0 hnum hden hq0, partialDeriv_neg, partialDeriv_coord_of_ne (by decide),
        partialDeriv_coord_self]; ring
    have hp1 : partialDeriv 1 (fun q' : Fin 2 → ℝ ↦ -q' 1 / q' 0) q = -q 0 / q 0 ^ 2 := by
      rw [partialDeriv_div 1 hnum hden hq0, partialDeriv_neg, partialDeriv_coord_self,
        partialDeriv_coord_of_ne (by decide)]; ring
    rw [hp0, hp1]; field_simp [hq0]; ring
  have hvanish : ∀ (q dq : ℝ → Fin 2 → ℝ) (t : ℝ),
      DifferentiableAt ℝ q t →
      (q t 0 ≠ 0 ∨ q t 1 ≠ 0) →
      g (q t) (deriv q t) t = 0 →
      cetaevVar g q dq t = 0 →
      ∑ j : Fin 2, lagrangianDeriv j g q t * dq t j = 0 := by
    intro q dq t hq hreg hg0 hcet
    rw [hg_eq] at hg0 hcet ⊢
    have ha_nz : a 0 (q t) ≠ 0 ∨ a 1 (q t) ≠ 0 := by
      rcases hreg with h0 | h1
      · right; exact neg_ne_zero.mpr h0
      · left; exact h1
    have hcet' : cetaevVar (linearHomogConstraint a) q (fun _ ↦ dq t) t = 0 := by
      simpa only [cetaevVar_apply] using hcet
    exact sum_lagrangianDeriv_linearHomogConstraint_fin_two_eq_zero
      (fun k ↦ ha_diff k (q t)) hq ha_nz hg0 hcet'
  refine ⟨hderiv_formulas, hif_chart, hvanish, ?_⟩
  let q : ℝ → Fin 2 → ℝ := fun s ↦ ![1 + s, 1 + s]
  let dq : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 1]
  have hq0 : DifferentiableAt ℝ q 0 := differentiableAt_pi.mpr fun i ↦ by
    fin_cases i <;> exact (differentiableAt_const 1).add differentiableAt_id
  have hderiv0 : deriv q 0 = ![1, 1] := by
    ext i; rw [← deriv_pi_apply hq0 i]; fin_cases i <;> simp [q]
  obtain ⟨hd0, hd1⟩ := hderiv_formulas q 0 hq0
  rw [hderiv0] at hd0 hd1
  have hg0 : g (q 0) (deriv q 0) 0 = 0 := by rw [hderiv0]; simp [g, q]
  have hcet0 : cetaevVar g q dq 0 = 0 := by
    rw [hg_eq, cetaevVar_apply, Fin.sum_univ_two]
    simp only [velPartial_linearHomogConstraint]; norm_num [a, q, dq]
  refine ⟨q, dq, 0, hq0, Or.inl (by norm_num [q]), hg0, hcet0, ?_, ?_,
    hvanish q dq 0 hq0 (Or.inl (by norm_num [q])) hg0 hcet0⟩
  · rw [hd0]; norm_num
  · rw [hd1]; norm_num

end IntegratingFactorsSection

/-! ### Positive-homogeneous constraints -/

section HomogeneousConstraintsSection

variable {κ m n : ℕ}

/-- Euler's homogeneous function theorem for constraints positively homogeneous of degree $p_\nu$
in velocities, and its vanishing along the constraint locus $g_\nu = 0$. -/
theorem section3_euler_homogeneous
    {p : Fin κ → ℝ} {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    (ν : Fin κ) {q v : Fin n → ℝ} {t : ℝ}
    (hg : IsPositiveHomogeneousVel (p ν) (g ν))
    (hv : DifferentiableAt ℝ (fun v' ↦ g ν q v' t) v) :
    (∑ i : Fin n, v i * velPartial i (g ν) q v t = p ν * g ν q v t) ∧
      (g ν q v t = 0 → ∑ i : Fin n, v i * velPartial i (g ν) q v t = 0) :=
  ⟨euler_homogeneous_velPartial_eq hg hv,
    fun h0 ↦ euler_homogeneous_velPartial_eq_zero_of_eq_zero hg hv h0⟩

/-- An explicit graph $\dot{q}_{m+\nu} = \alpha_\nu(\mathbf{q}, \dot{q}_1, \dots, \dot{q}_m, t)$
uniquely solving a system of positively homogeneous constraints $G_\mu = 0$ is positively
homogeneous of degree $1$ in the independent velocities and satisfies Euler's identity
$\sum_{k=1}^m \dot{q}_k \frac{\partial \alpha_\nu}{\partial \dot{q}_k} = \alpha_\nu$. -/
theorem section3_remark3_2_explicit_degree_one
    {p : Fin κ → ℝ}
    {G : Fin κ → (Fin (m + κ) → ℝ) → (Fin (m + κ) → ℝ) → ℝ → ℝ}
    {α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ}
    (hG : ∀ ν : Fin κ, IsPositiveHomogeneousVel (p ν) (G ν))
    (hα : ∀ (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (u : Fin κ → ℝ),
      (∀ μ : Fin κ, G μ q (Fin.addCases v_m u) t = 0) ↔ u = fun ν ↦ α ν q v_m t)
    {q : Fin (m + κ) → ℝ} {v_m : Fin m → ℝ} {t : ℝ} (ν : Fin κ)
    (hdα : DifferentiableAt ℝ (fun v' ↦ α ν q v' t) v_m) :
    (∀ lam : ℝ, 0 < lam → α ν q (lam • v_m) t = lam * α ν q v_m t) ∧
      ∑ k : Fin m, v_m k * partialDeriv k (fun v' ↦ α ν q v' t) v_m = α ν q v_m t :=
  isPositiveHomogeneousVel_one_of_implicit_homogeneous hG hα ν hdα

/-- For positively homogeneous constraints vanishing along the trajectory, both the generalized
velocity $\dot{\mathbf{q}}$ and any Četaev virtual displacement $\delta \mathbf{q}$ lie in
$\ker B$. -/
theorem section3_homogeneous_vel_and_var_in_ker
    {p : Fin κ → ℝ} {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q dq : ℝ → Fin n → ℝ} {t : ℝ}
    (hg : ∀ ν : Fin κ, IsPositiveHomogeneousVel (p ν) (g ν))
    (hd : ∀ ν : Fin κ, DifferentiableAt ℝ (fun v' ↦ g ν (q t) v' t) (deriv q t))
    (h0 : ∀ ν : Fin κ, g ν (q t) (deriv q t) t = 0)
    (hcet : SatisfiesCetaev g q dq t) :
    deriv q t ∈ cetaevSubspace g (q t) (deriv q t) t ∧
      dq t ∈ cetaevSubspace g (q t) (deriv q t) t := by
  refine ⟨deriv_mem_cetaevSubspace_of_isPositiveHomogeneousVel hg hd h0, ?_⟩
  rw [mem_cetaevSubspace_iff_dotProduct]
  intro ν
  simpa only [dotProduct, cetaevVar_apply] using (satisfiesCetaev_iff.mp hcet) ν

end HomogeneousConstraintsSection

/-! ### Quadratic homogeneous constraints -/

section QuadraticConstraintsSection

variable {κ n : ℕ}

/-- Velocity partial derivatives and Četaev variation of a homogeneous quadratic velocity
constraint $g_\nu = \sum_{i, k} \gamma_{i, k}^{(\nu)}(\mathbf{q})\,\dot{q}_i \dot{q}_k$. -/
theorem section3_quadratic_velPartial
    (γ : Fin κ → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (ν : Fin κ) (j : Fin n) (q dq : ℝ → Fin n → ℝ) (v : Fin n → ℝ) (t : ℝ) :
    velPartial j (quadraticVelConstraint (γ ν)) (q t) v t =
        ∑ i : Fin n, (γ ν j i (q t) + γ ν i j (q t)) * v i ∧
      cetaevVar (quadraticVelConstraint (γ ν)) q dq t =
        ∑ j' : Fin n, ∑ i : Fin n,
          (γ ν j' i (q t) + γ ν i j' (q t)) * deriv q t i * dq t j' :=
  ⟨velPartial_quadraticVelConstraint (γ ν) j (q t) v t,
    cetaevVar_quadraticVelConstraint (γ ν) q dq t⟩

/-- Transpositional rule for quadratic homogeneous velocity constraints under the Četaev
condition $(A)$ on a neighborhood of `t`. -/
theorem section3_quadratic_transpositionalRule
    (γ : Fin κ → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (ν : Fin κ) {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hγ : ∀ i k : Fin n, ContDiffAt ℝ 2 (γ ν i k) (q t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t)
    (hcetaev : ∀ᶠ s in 𝓝 t,
      SatisfiesCetaev (fun μ ↦ quadraticVelConstraint (γ μ)) q dq s) :
    totalVar (quadraticVelConstraint (γ ν)) q dq ddq t =
      ∑ j : Fin n, velPartial j (quadraticVelConstraint (γ ν)) (q t) (deriv q t) t *
        (ddq t j - deriv (fun s ↦ dq s j) t) -
      ∑ j : Fin n, lagrangianDeriv j (quadraticVelConstraint (γ ν)) q t * dq t j := by
  have htr := transpositionalRule_quadraticVelConstraint (γ ν) (ddq := ddq) hγ hq hdq_q hdq
  rw [cetaevVar_deriv_eq_zero hcetaev ν, sub_zero] at htr
  simp only [velPartial_quadraticVelConstraint]
  exact htr

private lemma contDiffAt_quadraticVel {γ : Fin n → Fin n → (Fin n → ℝ) → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} (hγ : ∀ i k : Fin n, ContDiffAt ℝ 2 (γ i k) q) :
    ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ quadraticVelConstraint γ p.1 p.2.1 p.2.2)
      (q, v, t) := by
  simp only [quadraticVelConstraint_apply]
  refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun k _ ↦ ?_
  have h1 : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ γ i k p.1) (q, v, t) :=
    (hγ i k).comp (q, v, t) contDiff_fst.contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ p.2.1 i) (q, v, t) :=
    ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp (contDiff_fst.comp contDiff_snd)).contDiffAt
  have h3 : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ p.2.1 k) (q, v, t) :=
    ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) k).comp (contDiff_fst.comp contDiff_snd)).contDiffAt
  exact (h1.mul h2).mul h3

/-- Coupling of quadratic homogeneous constraints with conditions $(A)$, $(B)$, and the
transpositional matrix relation $(C)$:
$\sum_{j=1}^n \bigl(\mathcal{D}_j g_\nu -
\sum_{i=1}^n W_{i, j} \frac{\partial g_\nu}{\partial \dot{q}_i}\bigr)\,\delta q_j = 0$. -/
theorem section3_quadratic_with_C
    (γ : Fin κ → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (ν : Fin κ) (W : Matrix (Fin n) (Fin n) ℝ)
    {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hγ : ∀ μ : Fin κ, ∀ i k : Fin n, ContDiffAt ℝ 2 (γ μ i k) (q t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t)
    (hcetaev : ∀ᶠ s in 𝓝 t,
      SatisfiesCetaev (fun μ ↦ quadraticVelConstraint (γ μ)) q dq s)
    (htot : SatisfiesTotalVar (fun μ ↦ quadraticVelConstraint (γ μ)) q dq ddq t)
    (hW : SatisfiesTranspositionalMatrix W dq ddq t) :
    ∑ j : Fin n,
      (lagrangianDeriv j (quadraticVelConstraint (γ ν)) q t -
        ∑ i : Fin n,
          W i j * velPartial i (quadraticVelConstraint (γ ν)) (q t) (deriv q t) t) *
        dq t j = 0 := by
  have hmat := velJacobian_mul_transpositionalMatrix_mulVec
    (g := fun μ : Fin κ ↦ quadraticVelConstraint (γ μ))
    (fun μ ↦ contDiffAt_quadraticVel (hγ μ)) hq hdq_q hdq hcetaev htot hW
  have hν := congrFun hmat ν
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, velJacobian_apply,
    lagrangianDerivMatrix_apply] at hν
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hν
  rw [← neg_zero, ← hν, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomm :
      (∑ i : Fin n, velPartial i (quadraticVelConstraint (γ ν)) (q t) (deriv q t) t * W i j) =
      ∑ i : Fin n, W i j * velPartial i (quadraticVelConstraint (γ ν)) (q t) (deriv q t) t :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hcomm]
  ring

end QuadraticConstraintsSection

/-! ### Velocity-only constraints -/

section VelOnlyConstraintsSection

variable {κ m n : ℕ}

/-- Transpositional rule for constraints depending only on velocities and time. -/
theorem section3_velOnly_transpositionalRule
    (h : Fin κ → (Fin n → ℝ) → ℝ → ℝ) (ν : Fin κ)
    {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hh : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ h ν p.1 p.2) (deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t) :
    dotProduct (grad (fun v' ↦ h ν v' t) (deriv q t)) (ddq t) -
        deriv (fun s ↦ dotProduct (grad (fun v' ↦ h ν v' s) (deriv q s)) (dq s)) t =
      ∑ i : Fin n, partialDeriv i (fun v' ↦ h ν v' t) (deriv q t) *
        (ddq t i - deriv (fun s ↦ dq s i) t) -
      ∑ i : Fin n, deriv (fun s ↦ partialDeriv i (fun v' ↦ h ν v' s) (deriv q s)) t * dq t i :=
  transpositionalRule_velOnlyConstraint h ν hh hq hdq_q hdq

/-- Orthogonal-complement characterization for velocity-only constraints:
$\frac{d}{dt}\bigl(\partial_{\dot{q}_i} h_\nu\bigr) =
\sum_\mu \varrho_\mu \partial_{\dot{q}_i} h_\mu$ if and only if
$\sum_i \frac{d}{dt}\bigl(\partial_{\dot{q}_i} h_\nu\bigr)\,\delta q_i = 0$ for every Četaev
virtual displacement $\delta \mathbf{q}$. -/
theorem section3_velOnly_zero2noq
    (h : Fin κ → (Fin n → ℝ) → ℝ → ℝ) (q : ℝ → Fin n → ℝ) (t : ℝ) (ν : Fin κ) :
    (∀ dq : Fin n → ℝ,
      (∀ μ : Fin κ, ∑ i : Fin n, partialDeriv i (fun v' ↦ h μ v' t) (deriv q t) * dq i = 0) →
        ∑ i : Fin n,
          deriv (fun s ↦ partialDeriv i (fun v' ↦ h ν v' s) (deriv q s)) t * dq i = 0) ↔
    ∃ ϱ : Fin κ → ℝ, ∀ i : Fin n,
      deriv (fun s ↦ partialDeriv i (fun v' ↦ h ν v' s) (deriv q s)) t =
        ∑ μ : Fin κ, ϱ μ * partialDeriv i (fun v' ↦ h μ v' t) (deriv q t) :=
  forall_cetaev_velOnlyConstraint_iff_deriv_velPartial_eq_sum h q t ν

/-- Commutation criteria for velocity-only constraints $g_\nu(\dot{\mathbf{q}}, t)$ on
$\mathbb{R}^{m + \kappa}$:
1. Under $(AB)$ across Četaev displacements, global commutation $(C_0)$ implies the multiplier
   closure condition $\frac{d}{dt}(\partial_{\dot{\mathbf{q}}} h_\nu) =
   \sum_\mu \varrho_\mu \partial_{\dot{\mathbf{q}}} h_\mu$;
2. Under $(AB)$, the multiplier closure condition holds if and only if the commutation defect
   $\delta \dot{\mathbf{q}} - \frac{d}{dt}\delta \mathbf{q}$ lies in $\ker B$;
3. When partial commutation $(C_1)$ on the $m$ independent coordinates also holds and the
   dependent-velocity Jacobian block is invertible, $\delta \dot{\mathbf{q}} -
   \frac{d}{dt}\delta \mathbf{q} \in \ker B$ is equivalent to global commutation $(C_0)$. -/
theorem section3_velOnly_commutation_criterion
    (h : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ) (q : ℝ → Fin (m + κ) → ℝ) (t : ℝ)
    (hh : ∀ μ : Fin κ,
      ContDiffAt ℝ 2 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ h μ p.1 p.2) (deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t) :
    (∀ ν : Fin κ,
      (∀ w : Fin (m + κ) → ℝ,
        (∀ μ : Fin κ,
          ∑ i : Fin (m + κ), partialDeriv i (fun v' ↦ h μ v' t) (deriv q t) * w i = 0) →
        ∃ dq ddq : ℝ → Fin (m + κ) → ℝ, dq t = w ∧ DifferentiableAt ℝ dq t ∧
          (∀ᶠ s in 𝓝 t, SatisfiesCetaev (velOnlyConstraint h) q dq s) ∧
          SatisfiesTotalVar (velOnlyConstraint h) q dq ddq t ∧
          SatisfiesCommutation dq ddq t) →
      ∃ ϱ : Fin κ → ℝ, ∀ i : Fin (m + κ),
        deriv (fun s ↦ partialDeriv i (fun v' ↦ h ν v' s) (deriv q s)) t =
          ∑ μ : Fin κ, ϱ μ * partialDeriv i (fun v' ↦ h μ v' t) (deriv q t)) ∧
    (((∃ ϱ : Fin κ → Fin κ → ℝ, ∀ ν : Fin κ, ∀ i : Fin (m + κ),
        deriv (fun s ↦ partialDeriv i (fun v' ↦ h ν v' s) (deriv q s)) t =
          ∑ μ : Fin κ, ϱ ν μ * partialDeriv i (fun v' ↦ h μ v' t) (deriv q t)) →
      ∀ dq ddq : ℝ → Fin (m + κ) → ℝ, DifferentiableAt ℝ dq t →
        (∀ᶠ s in 𝓝 t, SatisfiesCetaev (velOnlyConstraint h) q dq s) →
        SatisfiesTotalVar (velOnlyConstraint h) q dq ddq t →
        ddq t - deriv dq t ∈ cetaevSubspace (velOnlyConstraint h) (q t) (deriv q t) t) ∧
      ((∀ w : Fin (m + κ) → ℝ,
        (∀ μ : Fin κ,
          ∑ i : Fin (m + κ), partialDeriv i (fun v' ↦ h μ v' t) (deriv q t) * w i = 0) →
        ∃ dq ddq : ℝ → Fin (m + κ) → ℝ, dq t = w ∧ DifferentiableAt ℝ dq t ∧
          (∀ᶠ s in 𝓝 t, SatisfiesCetaev (velOnlyConstraint h) q dq s) ∧
          SatisfiesTotalVar (velOnlyConstraint h) q dq ddq t ∧
          ddq t - deriv dq t ∈ cetaevSubspace (velOnlyConstraint h) (q t) (deriv q t) t) →
      ∀ ν : Fin κ, ∃ ϱ : Fin κ → ℝ, ∀ i : Fin (m + κ),
        deriv (fun s ↦ partialDeriv i (fun v' ↦ h ν v' s) (deriv q s)) t =
          ∑ μ : Fin κ, ϱ μ * partialDeriv i (fun v' ↦ h μ v' t) (deriv q t))) ∧
    (∀ (dq ddq : ℝ → Fin (m + κ) → ℝ), DifferentiableAt ℝ dq t →
      SatisfiesPartialCommutation m dq ddq t →
      IsUnit (Matrix.of (fun ν μ : Fin κ ↦
        partialDeriv (Fin.natAdd m μ) (fun v' ↦ h ν v' t) (deriv q t))).det →
      (ddq t - deriv dq t ∈ cetaevSubspace (velOnlyConstraint h) (q t) (deriv q t) t ↔
        SatisfiesCommutation dq ddq t)) := by
  refine ⟨fun ν hcomm_all ↦
    deriv_velPartial_eq_sum_of_cetaev_totalVar_commutation h q t ν hh hq hdq_q hcomm_all,
    ⟨fun hmult dq ddq hdq hcet htot ↦
      commutationError_mem_cetaevSubspace_velOnlyConstraint h hh hq hdq_q hdq hcet htot hmult,
      fun hab_ker ν ↦ ?_⟩,
    fun dq ddq hdq hC1 hdet ↦ ?_⟩
  · rw [← forall_cetaev_velOnlyConstraint_iff_deriv_velPartial_eq_sum]
    intro w hw
    obtain ⟨dq, ddq, rfl, hdq, hcet, htot, hmem⟩ := hab_ker w hw
    have hcd : ∀ μ : Fin κ, ContDiffAt ℝ 2
        (fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) × ℝ ↦
          velOnlyConstraint h μ p.1 p.2.1 p.2.2)
        (q t, deriv q t, t) := fun μ ↦ by
      simp only [velOnlyConstraint_apply]
      exact ContDiffAt.comp (q t, deriv q t, t) (hh μ)
        (contDiff_snd (E := Fin (m + κ) → ℝ)
          (F := (Fin (m + κ) → ℝ) × ℝ)).contDiffAt
    have hmat := velJacobian_mulVec_commutationError_eq hcd hq hdq_q hdq hcet htot
    rw [mem_cetaevSubspace_iff] at hmem
    have hD0 : (lagrangianDerivMatrix (velOnlyConstraint h) q t).mulVec (dq t) = 0 :=
      hmat.symm.trans hmem
    have hν := congrFun hD0 ν
    simpa only [Matrix.mulVec, dotProduct, lagrangianDerivMatrix_apply,
      lagrangianDeriv_velOnlyConstraint_eq_deriv, Pi.zero_apply] using hν
  · constructor
    · intro hmem
      rw [mem_cetaevSubspace_iff_dotProduct] at hmem
      let M : Matrix (Fin κ) (Fin κ) ℝ := Matrix.of fun ν μ : Fin κ ↦
        partialDeriv (Fin.natAdd m μ) (fun v' ↦ h ν v' t) (deriv q t)
      let e : Fin (m + κ) → ℝ := ddq t - deriv dq t
      have he_cast : ∀ r : Fin m, e (Fin.castAdd κ r) = 0 := fun r ↦ by
        simp only [e, Pi.sub_apply, ← deriv_pi_apply hdq]
        exact sub_eq_zero.mpr ((satisfiesPartialCommutation_iff m).mp hC1 r)
      have hM : M.mulVec (fun μ ↦ e (Fin.natAdd m μ)) = 0 := by
        ext ν
        have hν := hmem ν
        simp only [dotProduct, velPartial_apply, velOnlyConstraint_apply] at hν
        rw [Fin.sum_univ_add] at hν
        have h1 : (∑ r : Fin m,
            partialDeriv (Fin.castAdd κ r) (fun v' ↦ h ν v' t) (deriv q t) *
              e (Fin.castAdd κ r)) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by rw [he_cast r, mul_zero]
        rw [h1, zero_add] at hν
        exact hν
      have he_nat : (fun μ : Fin κ ↦ e (Fin.natAdd m μ)) = 0 :=
        Matrix.eq_zero_of_mulVec_eq_zero hdet.ne_zero hM
      rw [satisfiesCommutation_iff]
      intro i
      induction i using Fin.addCases with
      | left r => exact (satisfiesPartialCommutation_iff m).mp hC1 r
      | right μ =>
        have h0 : e (Fin.natAdd m μ) = 0 := congrFun he_nat μ
        simp only [e, Pi.sub_apply, ← deriv_pi_apply hdq, sub_eq_zero] at h0
        exact h0
    · intro hcomm
      have hzero : ddq t - deriv dq t = 0 := funext fun i ↦ by
        simp only [Pi.sub_apply, ← deriv_pi_apply hdq]
        exact sub_eq_zero.mpr ((satisfiesCommutation_iff.mp hcomm) i)
      rw [hzero]
      exact Submodule.zero_mem _

private def circleVelConstraint : Fin 1 → (Fin 2 → ℝ) → ℝ → ℝ :=
  fun _ v _ ↦ v 0 ^ 2 + v 1 ^ 2 - 1

private lemma contDiff_circleVelConstraint :
    ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × ℝ ↦ circleVelConstraint 0 p.1 p.2) :=
  (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_fst).pow 2 |>.add
    (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_fst).pow 2)).sub
    contDiff_const

private lemma partialDeriv_circleVelConstraint (i : Fin 2) (v : Fin 2 → ℝ) (t : ℝ) :
    partialDeriv i (fun v' ↦ circleVelConstraint 0 v' t) v =
      if i = 0 then 2 * v 0 else 2 * v 1 := by
  have hid : DifferentiableAt ℝ (fun v' : Fin 2 → ℝ ↦ v') v := differentiableAt_id
  have h0 : DifferentiableAt ℝ (fun v' : Fin 2 → ℝ ↦ v' 0 * v' 0) v :=
    (differentiableAt_pi.mp hid 0).mul (differentiableAt_pi.mp hid 0)
  have h1 : DifferentiableAt ℝ (fun v' : Fin 2 → ℝ ↦ v' 1 * v' 1) v :=
    (differentiableAt_pi.mp hid 1).mul (differentiableAt_pi.mp hid 1)
  have h01 : DifferentiableAt ℝ (fun v' : Fin 2 → ℝ ↦ v' 0 * v' 0 + v' 1 * v' 1) v := h0.add h1
  have heq : (fun v' ↦ circleVelConstraint 0 v' t) =
      fun v' : Fin 2 → ℝ ↦ (v' 0 * v' 0 + v' 1 * v' 1) - 1 :=
    funext fun v' ↦ by simp [circleVelConstraint, sq]
  rw [heq, partialDeriv_sub i h01 (differentiableAt_const 1), partialDeriv_const, sub_zero,
    partialDeriv_add i h0 h1]
  have hsq : ∀ k : Fin 2, partialDeriv i (fun v' : Fin 2 → ℝ ↦ v' k * v' k) v =
      if i = k then 2 * v k else 0 := fun k ↦ by
    rw [partialDeriv_mul i (differentiableAt_pi.mp hid k) (differentiableAt_pi.mp hid k)]
    by_cases hik : i = k
    · subst hik; rw [partialDeriv_coord_self]; simp; ring
    · rw [partialDeriv_coord_of_ne hik]; simp [hik]
  rw [hsq 0, hsq 1]
  fin_cases i <;> simp

/-- Counterexample showing that for underdetermined velocity-only systems ($\kappa < n$), even
when $g_1 = 0$, regularity holds, $(A)$ holds near $t$, $(B)$ holds at $t$, and the multiplier
closure condition holds, global commutation $(C_0)$ can still fail when $(C_1)$ does not hold. -/
theorem section3_erratum_velOnly_commutation_counterexample :
    ∃ (h : Fin 1 → (Fin 2 → ℝ) → ℝ → ℝ) (q dq ddq : ℝ → Fin 2 → ℝ) (t : ℝ)
      (ϱ : Fin 1 → Fin 1 → ℝ),
      (∀ ν : Fin 1, ContDiffAt ℝ 2
        (fun p : (Fin 2 → ℝ) × ℝ ↦ h ν p.1 p.2) (deriv q t, t)) ∧
      DifferentiableAt ℝ q t ∧
      DifferentiableAt ℝ (deriv q) t ∧
      DifferentiableAt ℝ dq t ∧
      (∀ s, h 0 (deriv q s) s = 0) ∧
      IsRegularConstraint (velOnlyConstraint h) (q t) (deriv q t) t ∧
      (∀ᶠ s in 𝓝 t, SatisfiesCetaev (velOnlyConstraint h) q dq s) ∧
      SatisfiesTotalVar (velOnlyConstraint h) q dq ddq t ∧
      (∀ ν : Fin 1, ∀ i : Fin 2,
        deriv (fun s ↦ partialDeriv i (fun v' ↦ h ν v' s) (deriv q s)) t =
          ∑ μ : Fin 1, ϱ ν μ * partialDeriv i (fun v' ↦ h μ v' t) (deriv q t)) ∧
      ddq t - deriv dq t ∈ cetaevSubspace (velOnlyConstraint h) (q t) (deriv q t) t ∧
      ¬ SatisfiesCommutation dq ddq t := by
  let q : ℝ → Fin 2 → ℝ := fun s ↦ ![s, 0]
  let dq : ℝ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  let ddq : ℝ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  let ϱ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  have hq_all : ∀ s : ℝ, DifferentiableAt ℝ q s := fun s ↦ differentiableAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact differentiableAt_id
    · exact differentiableAt_const 0
  have hderiv_q : deriv q = fun _ : ℝ ↦ ![1, 0] := funext fun s ↦ by
    ext i; rw [← deriv_pi_apply (hq_all s) i]; fin_cases i <;> simp [q]
  have hdq_q : DifferentiableAt ℝ (deriv q) 0 := by rw [hderiv_q]; exact differentiableAt_const _
  have hdq : DifferentiableAt ℝ dq 0 := differentiableAt_const _
  have hh_c2 : ∀ ν : Fin 1, ContDiffAt ℝ 2
      (fun p : (Fin 2 → ℝ) × ℝ ↦ circleVelConstraint ν p.1 p.2) (deriv q 0, 0) := fun ν ↦ by
    obtain rfl := Subsingleton.elim ν 0
    exact contDiff_circleVelConstraint.contDiffAt
  have hconstr : ∀ s, circleVelConstraint 0 (deriv q s) s = 0 := fun s ↦ by
    rw [hderiv_q]; norm_num [circleVelConstraint]
  have hreg : IsRegularConstraint (velOnlyConstraint circleVelConstraint) (q 0) (deriv q 0) 0 := by
    refine isRegularConstraint_of_rightInverse (Matrix.of ![![1 / 2], ![0]]) ?_
    ext ν μ; obtain rfl := Subsingleton.elim ν 0; obtain rfl := Subsingleton.elim μ 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, velJacobian_apply, velJacobian_apply,
      velPartial_velOnlyConstraint, velPartial_velOnlyConstraint,
      partialDeriv_circleVelConstraint, partialDeriv_circleVelConstraint,
      hderiv_q, Matrix.one_apply_eq]
    norm_num
  have hcet : ∀ᶠ s in 𝓝 (0 : ℝ), SatisfiesCetaev (velOnlyConstraint circleVelConstraint) q dq s :=
    Filter.Eventually.of_forall fun s ↦ satisfiesCetaev_iff.mpr fun ν ↦ by
      obtain rfl := Subsingleton.elim ν 0
      rw [cetaevVar_apply, Fin.sum_univ_two, velPartial_velOnlyConstraint,
        velPartial_velOnlyConstraint, partialDeriv_circleVelConstraint,
        partialDeriv_circleVelConstraint, hderiv_q]
      norm_num [dq]
  have htot : SatisfiesTotalVar (velOnlyConstraint circleVelConstraint) q dq ddq 0 :=
    satisfiesTotalVar_iff.mpr fun ν ↦ by
    obtain rfl := Subsingleton.elim ν 0
    rw [totalVar_velOnlyConstraint_eq_dotProduct, dotProduct, Fin.sum_univ_two, grad_apply,
      grad_apply, partialDeriv_circleVelConstraint, partialDeriv_circleVelConstraint, hderiv_q]
    norm_num [ddq]
  have hmult : ∀ ν : Fin 1, ∀ i : Fin 2,
      deriv (fun s ↦ partialDeriv i (fun v' ↦ circleVelConstraint ν v' s) (deriv q s)) 0 =
        ∑ μ : Fin 1, ϱ ν μ * partialDeriv i (fun v' ↦ circleVelConstraint μ v' 0) (deriv q 0) := by
    intro ν i; obtain rfl := Subsingleton.elim ν 0
    have hconst :
        (fun s ↦ partialDeriv i (fun v' ↦ circleVelConstraint 0 v' s) (deriv q s)) =
        fun _ ↦ if i = 0 then (2 : ℝ) else 0 := funext fun s ↦ by
      rw [partialDeriv_circleVelConstraint, hderiv_q]; fin_cases i <;> norm_num
    rw [hconst, deriv_const]; simp [ϱ]
  have hmem := commutationError_mem_cetaevSubspace_velOnlyConstraint circleVelConstraint
    hh_c2 (hq_all 0) hdq_q hdq hcet htot ⟨ϱ, hmult⟩
  have hncomm : ¬ SatisfiesCommutation dq ddq 0 := by
    intro hcomm
    have h1 := (satisfiesCommutation_iff.mp hcomm) 1
    have hdq1 : (fun s : ℝ ↦ dq s 1) = fun _ ↦ (1 : ℝ) := rfl
    rw [hdq1, deriv_const] at h1
    norm_num [ddq] at h1
  exact ⟨circleVelConstraint, q, dq, ddq, 0, ϱ,
    hh_c2, hq_all 0, hdq_q, hdq, hconstr, hreg, hcet, htot, hmult, hmem, hncomm⟩

end VelOnlyConstraintsSection

/-! ### Joint intended-domain non-vacuity witness -/

section IntendedDomainWitness

private lemma velPartial_heisenberg (i : Fin 3) (q v : Fin 3 → ℝ) (t : ℝ) :
    velPartial i (fun q' v' _ ↦ v' 2 - q' 0 * v' 1) q v t =
      if i = 1 then -q 0 else if i = 2 then 1 else 0 := by
  rw [velPartial_apply]
  rw [partialDeriv_sub i (differentiableAt_pi.mp differentiableAt_id 2)
    ((differentiableAt_pi.mp differentiableAt_id 1).const_mul (q 0)), partialDeriv_const_mul]
  fin_cases i
  · change partialDeriv 0 _ v - q 0 * partialDeriv 0 _ v = _
    rw [partialDeriv_coord_of_ne (by decide), partialDeriv_coord_of_ne (by decide)]; norm_num
  · change partialDeriv 1 _ v - q 0 * partialDeriv 1 _ v = _
    rw [partialDeriv_coord_of_ne (by decide), partialDeriv_coord_self]; norm_num
  · change partialDeriv 2 _ v - q 0 * partialDeriv 2 _ v = _
    rw [partialDeriv_coord_self, partialDeriv_coord_of_ne (by decide)]; norm_num

private lemma posPartial_heisenberg (i : Fin 3) (q v : Fin 3 → ℝ) (t : ℝ) :
    posPartial i (fun q' v' _ ↦ v' 2 - q' 0 * v' 1) q v t = if i = 0 then -v 1 else 0 := by
  rw [posPartial_apply]
  have hfun : (fun q' : Fin 3 → ℝ ↦ v 2 - q' 0 * v 1) = fun q' ↦ v 2 - v 1 * q' 0 :=
    funext fun q' ↦ by ring
  change partialDeriv i (fun q' : Fin 3 → ℝ ↦ v 2 - q' 0 * v 1) q = _
  rw [hfun, partialDeriv_sub i (differentiableAt_const (v 2))
    ((differentiableAt_pi.mp differentiableAt_id 0).const_mul (v 1)),
    partialDeriv_const, zero_sub, partialDeriv_const_mul]
  fin_cases i
  · change -(v 1 * partialDeriv 0 _ q) = _; rw [partialDeriv_coord_self]; norm_num
  · change -(v 1 * partialDeriv 1 _ q) = _; rw [partialDeriv_coord_of_ne (by decide)]; norm_num
  · change -(v 1 * partialDeriv 2 _ q) = _; rw [partialDeriv_coord_of_ne (by decide)]; norm_num

private lemma velPartial_kinetic (i : Fin 3) (q v : Fin 3 → ℝ) (t : ℝ) :
    velPartial i (fun _ (v' : Fin 3 → ℝ) _ ↦ (1 / 2 : ℝ) * (v' 0 ^ 2 + v' 1 ^ 2 + v' 2 ^ 2))
      q v t = v i := by
  rw [velPartial_apply]
  have hid : DifferentiableAt ℝ (fun v' : Fin 3 → ℝ ↦ v') v := differentiableAt_id
  have hsq : ∀ k : Fin 3, DifferentiableAt ℝ (fun v' : Fin 3 → ℝ ↦ v' k * v' k) v :=
    fun k ↦ (differentiableAt_pi.mp hid k).mul (differentiableAt_pi.mp hid k)
  have heq_sum :
      (fun v' : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * (v' 0 ^ 2 + v' 1 ^ 2 + v' 2 ^ 2)) =
      fun v' : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * ((v' 0 * v' 0 + v' 1 * v' 1) + v' 2 * v' 2) :=
    funext fun v' ↦ by simp only [sq]
  rw [heq_sum, partialDeriv_const_mul,
    partialDeriv_add i (f := fun v' : Fin 3 → ℝ ↦ v' 0 * v' 0 + v' 1 * v' 1)
      (g := fun v' : Fin 3 → ℝ ↦ v' 2 * v' 2) ((hsq 0).add (hsq 1)) (hsq 2),
    partialDeriv_add i (f := fun v' : Fin 3 → ℝ ↦ v' 0 * v' 0)
      (g := fun v' : Fin 3 → ℝ ↦ v' 1 * v' 1) (hsq 0) (hsq 1)]
  have hp : ∀ k : Fin 3, partialDeriv i (fun v' : Fin 3 → ℝ ↦ v' k * v' k) v =
      if i = k then 2 * v k else 0 := fun k ↦ by
    rw [partialDeriv_mul i (differentiableAt_pi.mp hid k) (differentiableAt_pi.mp hid k)]
    by_cases hik : i = k
    · subst hik; rw [partialDeriv_coord_self]; simp; ring
    · rw [partialDeriv_coord_of_ne hik]; simp [hik]
  rw [hp 0, hp 1, hp 2]
  fin_cases i <;> simp

/-- Joint intended-domain non-vacuity witness on the 3D nonholonomic Heisenberg system
($n = 3$, $\kappa = 1$) with kinetic Lagrangian
$\mathcal{L} = \frac{1}{2}(\dot{q}_0^2 + \dot{q}_1^2 + \dot{q}_2^2)$ and constraint
$g_1 = \dot{q}_2 - q_0 \dot{q}_1 = 0$, verifying simultaneously $\kappa < n$, full-row-rank
regularity, constraint satisfaction, conditions $(A)$, $(B)$, and $(C)$, the d'Alembert–Lagrange
multiplier equations, and the modified vakonomic equations with non-degenerate multipliers and
non-vanishing transpositional matrix. -/
theorem section3_intended_domain_nonvacuity_witness :
    let L : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ :=
      fun _ v _ ↦ (1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
    let g : Fin 1 → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ :=
      fun _ q v _ ↦ v 2 - q 0 * v 1
    ∃ (q dq ddq : ℝ → Fin 3 → ℝ) (W : Matrix (Fin 3) (Fin 3) ℝ)
      (μ : Fin 1 → ℝ) (lam : ℝ → Fin 1 → ℝ) (t : ℝ),
      (1 : ℕ) < 3 ∧
      ContDiff ℝ 2 q ∧
      ContDiff ℝ 1 dq ∧
      ContDiff ℝ 1 lam ∧
      IsRegularConstraint g (q t) (deriv q t) t ∧
      (∀ s, g 0 (q s) (deriv q s) s = 0) ∧
      (∀ s, SatisfiesCetaev g q dq s) ∧
      SatisfiesTotalVar g q dq ddq t ∧
      SatisfiesTranspositionalMatrix W dq ddq t ∧
      SatisfiesDAlembertLagrangeMultipliers L g q μ t ∧
      SatisfiesDAlembertLagrange L g q t ∧
      SatisfiesModifiedVakonomic L g W q lam t ∧
      μ 0 ≠ 0 ∧ lam t 0 ≠ 0 ∧ W ≠ 0 := by
  let L : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ :=
    fun _ v _ ↦ (1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
  let g : Fin 1 → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ :=
    fun _ q v _ ↦ v 2 - q 0 * v 1
  let q : ℝ → Fin 3 → ℝ :=
    fun s ↦ ![1 + s, s - s ^ 2 / 4, s + s ^ 2 / 4 - s ^ 3 / 6]
  let dq : ℝ → Fin 3 → ℝ := fun _ ↦ ![1, 0, 0]
  let ddq : ℝ → Fin 3 → ℝ := fun _ ↦ ![1, -1, 0]
  let W : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, -5 / 2, 3 / 2], ![-1, 0, 0], ![0, 0, 0]]
  let μ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let lam : ℝ → Fin 1 → ℝ := fun s _ ↦ 1 + s
  have hq_cd : ContDiff ℝ 2 q := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiff_const.add contDiff_id
    · exact contDiff_id.sub ((contDiff_id.pow 2).div_const 4)
    · exact (contDiff_id.add ((contDiff_id.pow 2).div_const 4)).sub
        ((contDiff_id.pow 3).div_const 6)
  have hlam_cd : ContDiff ℝ 1 lam := contDiff_pi.mpr fun _ ↦ contDiff_const.add contDiff_id
  have hq_all : ∀ s : ℝ, DifferentiableAt ℝ q s := fun s ↦ differentiableAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact (differentiableAt_const 1).add differentiableAt_id
    · exact differentiableAt_id.sub ((differentiableAt_id.pow 2).div_const 4)
    · exact (differentiableAt_id.add ((differentiableAt_id.pow 2).div_const 4)).sub
        ((differentiableAt_id.pow 3).div_const 6)
  have hderiv_q : deriv q = fun s : ℝ ↦ ![1, 1 - s / 2, 1 + s / 2 - s ^ 2 / 2] :=
    funext fun s ↦ by
      ext i; rw [← deriv_pi_apply (hq_all s) i]
      fin_cases i <;> dsimp
      · exact ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).deriv.trans (by norm_num)
      · exact ((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 4)).deriv.trans (by ring)
      · exact (((hasDerivAt_id s).add ((hasDerivAt_pow 2 s).div_const 4)).sub
          ((hasDerivAt_pow 3 s).div_const 6)).deriv.trans (by ring)
  have hdq_q : DifferentiableAt ℝ (deriv q) 0 := by
    rw [hderiv_q]
    exact differentiableAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact differentiableAt_const 1
      · exact (differentiableAt_const 1).sub (differentiableAt_id.div_const 2)
      · exact ((differentiableAt_const 1).add (differentiableAt_id.div_const 2)).sub
          ((differentiableAt_id.pow 2).div_const 2)
  have hreg : IsRegularConstraint g (q 0) (deriv q 0) 0 := by
    refine isRegularConstraint_of_rightInverse (Matrix.of ![![0], ![0], ![1]]) ?_
    ext ν μ'; obtain rfl := Subsingleton.elim ν 0; obtain rfl := Subsingleton.elim μ' 0
    rw [Matrix.mul_apply, Fin.sum_univ_three, velJacobian_apply, velJacobian_apply,
      velJacobian_apply, velPartial_heisenberg, velPartial_heisenberg, velPartial_heisenberg,
      Matrix.one_apply_eq]
    norm_num
  have hg0 : ∀ s : ℝ, g 0 (q s) (deriv q s) s = 0 := fun s ↦ by
    rw [hderiv_q]
    simp only [g, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring
  have hcet : ∀ s : ℝ, SatisfiesCetaev g q dq s :=
    fun s ↦ satisfiesCetaev_iff.mpr fun ν ↦ by
    obtain rfl := Subsingleton.elim ν 0
    rw [cetaevVar_apply, Fin.sum_univ_three, velPartial_heisenberg, velPartial_heisenberg,
      velPartial_heisenberg]
    norm_num [dq]
  have htot : SatisfiesTotalVar g q dq ddq 0 :=
    satisfiesTotalVar_iff.mpr fun ν ↦ by
    obtain rfl := Subsingleton.elim ν 0
    have hd1 : deriv q 0 1 = 1 := by rw [hderiv_q]; norm_num
    rw [totalVar_apply, Fin.sum_univ_three, Fin.sum_univ_three,
      posPartial_heisenberg, posPartial_heisenberg, posPartial_heisenberg,
      velPartial_heisenberg, velPartial_heisenberg, velPartial_heisenberg, hd1]
    norm_num [q, dq, ddq]
  have hC : SatisfiesTranspositionalMatrix W dq ddq 0 := by
    rw [satisfiesTranspositionalMatrix_iff]
    intro i
    have h0 : deriv (fun s ↦ dq s i) 0 = 0 := by
      have hc : (fun s ↦ dq s i) = fun _ ↦ dq 0 i := rfl
      rw [hc, deriv_const]
    rw [h0, sub_zero, Fin.sum_univ_three]
    fin_cases i <;> norm_num [W, dq, ddq]
  have hldL : ∀ i : Fin 3,
      lagrangianDeriv i L q 0 = if i = 0 then 0 else if i = 1 then -1 / 2 else 1 / 2 := by
    intro i
    have hvel : (fun s ↦ velPartial i L (q s) (deriv q s) s) = fun s ↦ deriv q s i :=
      funext fun s ↦ velPartial_kinetic i (q s) (deriv q s) s
    have hpos : posPartial i L (q 0) (deriv q 0) 0 = 0 := by
      rw [posPartial_apply, partialDeriv_const]
    rw [lagrangianDeriv_apply, hvel, hpos, sub_zero, hderiv_q]
    fin_cases i <;> dsimp
    · exact (hasDerivAt_const (0 : ℝ) (1 : ℝ)).deriv
    · exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
        ((hasDerivAt_id (0 : ℝ)).div_const 2)).deriv.trans (by norm_num)
    · exact (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).div_const 2)).sub
        ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2)).deriv.trans (by norm_num)
  have hdal_mult : SatisfiesDAlembertLagrangeMultipliers L g q μ 0 := by
    rw [satisfiesDAlembertLagrangeMultipliers_iff]
    intro i
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hldL i,
      velPartial_heisenberg]
    fin_cases i <;> norm_num [μ, q]
  have hdal : SatisfiesDAlembertLagrange L g q 0 :=
    (satisfiesDAlembertLagrange_iff_exists_multipliers L g q 0).mpr ⟨μ, hdal_mult⟩
  have hL_c2 : ContDiffAt ℝ 2
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2) (q 0, deriv q 0, 0) := by
    have hv : ∀ i : Fin 3,
        ContDiff ℝ 2 (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ ↦ p.2.1 i ^ 2) :=
      fun i ↦ ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp (contDiff_fst.comp contDiff_snd)).pow 2
    exact (contDiff_const.mul (((hv 0).add (hv 1)).add (hv 2))).contDiffAt
  have hg_c2 : ∀ ν : Fin 1, ContDiffAt ℝ 2
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q 0, deriv q 0, 0) := by
    intro ν; obtain rfl := Subsingleton.elim ν 0
    exact (((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).comp (contDiff_fst.comp contDiff_snd)).sub
      (((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).comp contDiff_fst).mul
        ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).comp
          (contDiff_fst.comp contDiff_snd)))).contDiffAt
  have hlam_diff : ∀ ν : Fin 1, DifferentiableAt ℝ (fun s ↦ lam s ν) 0 :=
    fun _ ↦ (differentiableAt_const 1).add differentiableAt_id
  have hldg : ∀ i : Fin 3,
      lagrangianDeriv i (g 0) q 0 = if i = 0 then 1 else if i = 1 then -1 else 0 := by
    intro i
    have hd1 : deriv q 0 1 = 1 := by rw [hderiv_q]; norm_num
    rw [lagrangianDeriv_apply, posPartial_heisenberg, hd1]
    fin_cases i
    · have hv : (fun s ↦ velPartial 0 (g 0) (q s) (deriv q s) s) = fun _ ↦ (0 : ℝ) :=
        funext fun s ↦ by rw [velPartial_heisenberg]; norm_num
      change deriv (fun s ↦ velPartial 0 (g 0) (q s) (deriv q s) s) 0 - -1 = 1
      rw [hv, deriv_const]; norm_num
    · have hv : (fun s ↦ velPartial 1 (g 0) (q s) (deriv q s) s) = fun s ↦ -(1 + s) :=
        funext fun s ↦ by rw [velPartial_heisenberg]; simp [q]
      have hd : HasDerivAt (fun s : ℝ ↦ -(1 + s)) (-(0 + 1)) 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0)).neg
      change deriv (fun s ↦ velPartial 1 (g 0) (q s) (deriv q s) s) 0 - 0 = -1
      rw [hv, hd.deriv]; norm_num
    · have hv : (fun s ↦ velPartial 2 (g 0) (q s) (deriv q s) s) = fun _ ↦ (1 : ℝ) :=
        funext fun s ↦ by rw [velPartial_heisenberg]; norm_num
      change deriv (fun s ↦ velPartial 2 (g 0) (q s) (deriv q s) s) 0 - 0 = 0
      rw [hv, deriv_const]; norm_num
  have hmv : SatisfiesModifiedVakonomic L g W q lam 0 := by
    rw [satisfiesModifiedVakonomic_iff]
    intro i
    have hL_vel : DifferentiableAt ℝ (fun v' ↦ L (q 0) v' 0) (deriv q 0) := by
      have hid : DifferentiableAt ℝ (fun v' : Fin 3 → ℝ ↦ v') (deriv q 0) := differentiableAt_id
      exact ((((differentiableAt_pi.mp hid 0).pow 2).add
        ((differentiableAt_pi.mp hid 1).pow 2)).add
        ((differentiableAt_pi.mp hid 2).pow 2)).const_mul (1 / 2 : ℝ)
    have hg_vel : ∀ ν : Fin 1, DifferentiableAt ℝ (fun v' ↦ g ν (q 0) v' 0) (deriv q 0) := by
      intro ν; obtain rfl := Subsingleton.elim ν 0
      have hid : DifferentiableAt ℝ (fun v' : Fin 3 → ℝ ↦ v') (deriv q 0) := differentiableAt_id
      exact (differentiableAt_pi.mp hid 2).sub
        ((differentiableAt_pi.mp hid 1).const_mul (q 0 0))
    have hvph : ∀ j : Fin 3,
        velPartial j (g 0) (q 0) (deriv q 0) 0 = if j = 1 then -1 else if j = 2 then 1 else 0 :=
      fun j ↦ by rw [velPartial_heisenberg]; simp [q]
    have hvp : ∀ j : Fin 3,
        velPartial j (constrainedLagrangian L g lam) (q 0) (deriv q 0) 0 =
          if j = 0 then 1 else if j = 1 then 0 else 2 := fun j ↦ by
      rw [velPartial_constrainedLagrangian j L g lam hL_vel hg_vel, velPartial_kinetic,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hvph j]
      have hlam0 : lam 0 0 = 1 := by dsimp [lam]; norm_num
      have hdq_j : deriv q 0 j = 1 := by rw [hderiv_q]; fin_cases j <;> norm_num
      rw [hlam0, hdq_j]
      fin_cases j <;> norm_num
    rw [lagrangianDeriv_constrainedLagrangian i L g lam hL_c2 hg_c2 hlam_diff (hq_all 0) hdq_q]
    have hdlam : deriv (fun s ↦ lam s 0) 0 = 1 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0)).deriv.trans (by norm_num)
    have hlam0 : lam 0 0 = 1 := by dsimp [lam]; norm_num
    rw [Fin.sum_univ_three, hvp 0, hvp 1, hvp 2]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hldL, hldg,
      hvph, hdlam, hlam0]
    have hW00 : W 0 0 = 1 := rfl
    have hW10 : W 1 0 = -1 := rfl
    have hW20 : W 2 0 = 0 := rfl
    have hW01 : W 0 1 = -5 / 2 := rfl
    have hW11 : W 1 1 = 0 := rfl
    have hW21 : W 2 1 = 0 := rfl
    have hW02 : W 0 2 = 3 / 2 := rfl
    have hW12 : W 1 2 = 0 := rfl
    have hW22 : W 2 2 = 0 := rfl
    fin_cases i <;> dsimp
    · rw [hW00, hW10, hW20]; norm_num
    · rw [hW01, hW11, hW21]; norm_num
    · rw [hW02, hW12, hW22]; norm_num
  have hW_ne : W ≠ 0 := by
    intro hzero
    have h00 := congrFun (congrFun hzero 0) 0
    norm_num [W] at h00
  exact ⟨q, dq, ddq, W, μ, lam, 0, by decide, hq_cd, contDiff_const, hlam_cd,
    hreg, hg0, hcet, htot, hC, hdal_mult, hdal, hmv,
    by norm_num [μ], by norm_num [lam], hW_ne⟩

end IntendedDomainWitness

end Papers.arxiv_2601_00032

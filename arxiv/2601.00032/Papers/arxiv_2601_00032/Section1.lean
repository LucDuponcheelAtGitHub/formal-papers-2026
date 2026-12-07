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

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.Variational.EulerLagrange

/-!
# Section 1: Physical Framework, Transpositional Rule, and Equations of Motion

Formalization under standard Lean axioms of Section 1 of Federico Talamucci,
*"Transpositional rule for constrained systems"* (`arXiv:2601.00032v1`), building on
`PaperLib.Dynamics.Nonholonomic.Basic`, `Variational`, `IntegratingFactor`, and `Nonlinear`.

## Main declarations

- **Section 1.1 (Physical framework)**:
  - `Papers.arxiv_2601_00032.section1_regularConstraint_iff`: full-row-rank regularity of the
    velocity Jacobian matrix.
  - `Papers.arxiv_2601_00032.section1_linearConstraint_velPartial`: velocity partial derivative
    of an affine-linear kinematic constraint.
  - `Papers.arxiv_2601_00032.section1_exactConstraint_lagrangianDeriv`: vanishing of the
    Lagrangian derivative for integrable (exact) velocity constraints.
- **Section 1.2 (Variations and transpositional rule)**:
  - `Papers.arxiv_2601_00032.section1_transpositionalRule`: fundamental transpositional identity
    linking total variation, time derivative of Četaev variation, velocity-variation
    non-commutation defect, and Lagrangian derivatives.
  - `Papers.arxiv_2601_00032.section1_explicit_variations_and_lagrangianDeriv`: Četaev
    variation, total variation, and independent/dependent Lagrangian derivatives for explicit
    kinematic constraints.
  - `Papers.arxiv_2601_00032.section1_explicit_transpositionalRule`: transpositional rule
    specialized to explicit constraints.
- **Section 1.3 (Equations of motion via variational principles)**:
  - `Papers.arxiv_2601_00032.section1_dAlembertLagrange_iff_multipliers`: equivalence between the
    d'Alembert–Lagrange principle under Četaev variations and Lagrange multiplier equations.
  - `Papers.arxiv_2601_00032.section1_dAlembertLagrange_unique_multipliers`: uniqueness of the
    d'Alembert–Lagrange multipliers under full-row-rank regularity.
  - `Papers.arxiv_2601_00032.section1_hamiltonSuslov_eulerLagrange`: derivation of the
    Euler–Lagrange equations from the Hamilton–Suslov integral principle.
  - `Papers.arxiv_2601_00032.section1_modifiedVakonomic_of_constrainedAction`: equivalence between
    Hamilton's constrained action principle with time-dependent linear non-commutation rule
    $W(t)$ and the modified vakonomic equations.
  - `Papers.arxiv_2601_00032.section1_standardVakonomic_of_zero_matrix`: reduction of the
    modified vakonomic equations to the standard vakonomic equations when the transpositional
    matrix vanishes.
  - `Papers.arxiv_2601_00032.section1_operative_modifiedVakonomic_repaired`: repaired reduction
    of the modified vakonomic equations under the operative assumption.
  - `Papers.arxiv_2601_00032.section1_erratum_hs_not_implies_eqllibre` and
    `Papers.arxiv_2601_00032.section1_erratum_eqllibre2_counterexample`: explicit
    counterexamples witnessing the two Section 1.3 formula discrepancies.

## Source correspondence

From `IMtransprid.tex` (`arXiv:2601.00032v1`, Section 1):
- eq. (1.2): `section1_regularConstraint_iff`
- eq. (1.3): `section1_linearConstraint_velPartial`
- eq. (1.4): `section1_exactConstraint_lagrangianDeriv`
- eq. (1.7): `section1_transpositionalRule`
- eq. (1.8): `section1_explicit_variations_and_lagrangianDeriv`
- eq. (1.9): `section1_explicit_transpositionalRule`
- eqs. (1.10)–(1.11): `section1_dAlembertLagrange_iff_multipliers`,
  `section1_dAlembertLagrange_unique_multipliers`
- eq. (1.13): `section1_hamiltonSuslov_eulerLagrange`
- eqs. (1.12), (1.15), (1.16):
  `section1_modifiedVakonomic_of_constrainedAction`
- eq. (1.17): `section1_standardVakonomic_of_zero_matrix`
- eq. (1.18) and repaired eq. (1.19):
  `section1_operative_modifiedVakonomic_repaired`

## Formalization notes

Two formula discrepancies in Section 1.3 of `IMtransprid.tex`
(`arXiv:2601.00032v1`) are formalized with explicit counterexamples:
1. In eq. (1.14), subtracting $\sum_{i=1}^n \frac{\partial \mathcal{L}_R}{\partial \dot{q}_i}
   (\delta \dot{q}_i - \frac{d}{dt}\delta q_i)$ from $\delta \mathcal{L}_R$ cancels the
   transpositional defect by eq. (1.7) and yields the standard vakonomic equations
   $\mathcal{D}_i \mathcal{L}_R = 0$ rather than the modified vakonomic equations
   (eq. (1.16)) under eq. (1.15). The modified vakonomic equations instead follow from
   Hamilton's constrained action principle (eq. (1.12)) combined with eq. (1.15)
   (`section1_modifiedVakonomic_of_constrainedAction`, counterexample in
   `section1_erratum_hs_not_implies_eqllibre`).
2. In eq. (1.19), under the operative assumption eq. (1.18), expanding
   eq. (1.16) yields the right-hand side
   $-\sum_{\nu=1}^\kappa \dot{\lambda}_\nu \frac{\partial g_\nu}{\partial \dot{q}_i}$ rather than
   $-\sum_{j=1}^n \sum_{\nu=1}^\kappa W_{j,i} \dot{\lambda}_\nu \frac{\partial g_\nu}{\partial
   \dot{q}_j}$ (`section1_operative_modifiedVakonomic_repaired`, counterexample in
   `section1_erratum_eqllibre2_counterexample`).
-/

public section

namespace Papers.arxiv_2601_00032

open PaperLib.Dynamics MeasureTheory Set
open scoped ContDiff Interval InnerProductSpace Matrix Topology

/-! ### Section 1.1: The physical framework -/

section PhysicalFramework

variable {κ n : ℕ}

/-- Full-row-rank regularity condition for a family of $\kappa$ kinematic constraints on
$\mathbb{R}^n$: `IsRegularConstraint g q v t` holds if and only if the velocity Jacobian matrix
$\mathrm{B}(q, v, t) = (\partial_{v_i} g_\nu(q, v, t))$ has rank $\kappa$. -/
theorem section1_regularConstraint_iff
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) :
    IsRegularConstraint g q v t ↔ (velJacobian g q v t).rank = κ :=
  isRegularConstraint_iff

/-- Velocity partial derivative of an affine-linear kinematic constraint
$g_\nu(q, v, t) = \sum_{j=1}^n a_{\nu, j}(q, t)\,v_j + b_\nu(q, t)$ equals $a_{\nu, i}(q, t)$. -/
theorem section1_linearConstraint_velPartial
    (a : Fin κ → Fin n → (Fin n → ℝ) → ℝ → ℝ)
    (b : Fin κ → (Fin n → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (i : Fin n) (q v : Fin n → ℝ) (t : ℝ) :
    velPartial i (linearConstraint a b ν) q v t = a ν i q t :=
  velPartial_linearConstraint a b ν i q v t

/-- For an integrable (holonomic) constraint $g_\nu = \dot{f}_\nu$ generated by a $C^2$
state–time function $f_\nu(q, t)$, the $i$-th Lagrangian derivative vanishes identically along any
differentiable trajectory $q$. -/
theorem section1_exactConstraint_lagrangianDeriv
    (f : Fin κ → (Fin n → ℝ) → ℝ → ℝ) (ν : Fin κ) (i : Fin n)
    {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f ν p.1 p.2) (q t, t))
    (hq : DifferentiableAt ℝ q t) :
    lagrangianDeriv i (exactConstraint (f ν)) q t = 0 :=
  lagrangianDeriv_exactConstraint_eq_zero i hf hq

end PhysicalFramework

/-! ### Section 1.2: Variations and transpositional rule -/

section TranspositionalRule

variable {m κ n : ℕ}

/-- **Fundamental transpositional rule** relating the isochronous total variation $\delta^{(v)} F$,
the time derivative of the Četaev variation $\frac{d}{dt}(\delta^{(c)} F)$, the velocity-variation
non-commutation defect $\delta \dot{q}_i - \frac{d}{dt}\delta q_i$, and the Lagrangian derivatives
$\mathcal{D}_i F$. -/
theorem section1_transpositionalRule
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t) :
    totalVar F q dq ddq t - deriv (fun s ↦ cetaevVar F q dq s) t =
      ∑ i : Fin n, velPartial i F (q t) (deriv q t) t *
        (ddq t i - deriv (fun s ↦ dq s i) t) -
      ∑ i : Fin n, lagrangianDeriv i F q t * dq t i :=
  transpositionalRule hF hq hdq_q hdq

/-- Četaev variation, total variation, and independent/dependent Lagrangian derivatives for an
explicit constraint $g_\nu(q, v, t) = v_{m+\nu} - \alpha_\nu(q, v_m, t)$ on $\mathbb{R}^{m+\kappa}$
with $n = m + \kappa$. -/
theorem section1_explicit_variations_and_lagrangianDeriv
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (q dq ddq : ℝ → Fin (m + κ) → ℝ) (t : ℝ)
    (hα : ∀ᶠ s in 𝓝 t,
      DifferentiableAt ℝ (fun v' ↦ α ν (q s) v' s) (projFirst m κ (deriv q s))) :
    cetaevVar (explicitConstraint α ν) q dq t =
      dq t (Fin.natAdd m ν) -
        ∑ r : Fin m, partialDeriv r (fun v' ↦ α ν (q t) v' t) (projFirst m κ (deriv q t)) *
          dq t (Fin.castAdd κ r) ∧
    totalVar (explicitConstraint α ν) q dq ddq t =
      ddq t (Fin.natAdd m ν) -
        ∑ r : Fin m, partialDeriv r (fun v' ↦ α ν (q t) v' t) (projFirst m κ (deriv q t)) *
          ddq t (Fin.castAdd κ r) -
        ∑ i : Fin (m + κ),
          partialDeriv i (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) * dq t i ∧
    (∀ r : Fin m, lagrangianDeriv (Fin.castAdd κ r) (explicitConstraint α ν) q t =
      -(deriv (fun s ↦ partialDeriv r (fun v' ↦ α ν (q s) v' s) (projFirst m κ (deriv q s))) t -
        partialDeriv (Fin.castAdd κ r)
          (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t))) ∧
    (∀ μ : Fin κ, lagrangianDeriv (Fin.natAdd m μ) (explicitConstraint α ν) q t =
      partialDeriv (Fin.natAdd m μ)
        (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t)) :=
  ⟨cetaevVar_explicitConstraint α hα.self_of_nhds,
    totalVar_explicitConstraint α hα.self_of_nhds,
    fun r ↦ lagrangianDeriv_explicitConstraint_castAdd α ν r q t,
    fun μ ↦ lagrangianDeriv_explicitConstraint_natAdd α ν μ hα⟩

/-- **Explicit transpositional rule** for constraints in solved form
$g_\nu(q, v, t) = v_{m+\nu} - \alpha_\nu(q, v_m, t)$, splitting the non-commutation defect and
Lagrangian derivative pairings into independent coordinates (`Fin.castAdd κ r`) and dependent
coordinates (`Fin.natAdd m μ`). -/
theorem section1_explicit_transpositionalRule
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {ν : Fin κ} {q dq ddq : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hα : ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t) :
    totalVar (explicitConstraint α ν) q dq ddq t -
        deriv (fun s ↦ cetaevVar (explicitConstraint α ν) q dq s) t =
      (ddq t (Fin.natAdd m ν) - deriv (fun s ↦ dq s (Fin.natAdd m ν)) t) -
        ∑ r : Fin m, partialDeriv r (fun v' ↦ α ν (q t) v' t) (projFirst m κ (deriv q t)) *
          (ddq t (Fin.castAdd κ r) - deriv (fun s ↦ dq s (Fin.castAdd κ r)) t) +
        ∑ r : Fin m,
          (deriv (fun s ↦
              partialDeriv r (fun v' ↦ α ν (q s) v' s) (projFirst m κ (deriv q s))) t -
            partialDeriv (Fin.castAdd κ r)
              (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t)) *
            dq t (Fin.castAdd κ r) -
        ∑ μ : Fin κ,
          partialDeriv (Fin.natAdd m μ)
            (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) *
            dq t (Fin.natAdd m μ) :=
  transpositionalRule_explicitConstraint α hα hq hdq_q hdq

end TranspositionalRule

/-! ### Section 1.3: Equations of motion for nonholonomic systems -/

section EquationsOfMotion

variable {κ n : ℕ}

/-- **d'Alembert–Lagrange multiplier equivalence**: `q` satisfies the d'Alembert–Lagrange
principle over the Četaev virtual-displacement subspace at time `t` if and only if there exist
Lagrange multipliers $\mu : \mathrm{Fin}\,\kappa \to \mathbb{R}$ such that
$\mathcal{D}_i \mathcal{L}(q)(t) = \sum_\nu \mu_\nu\,\partial_{v_i} g_\nu(q(t), \dot{q}(t), t)$
for all $i : \mathrm{Fin}\,n$. -/
theorem section1_dAlembertLagrange_iff_multipliers
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) (t : ℝ) :
    SatisfiesDAlembertLagrange L g q t ↔
      ∃ μ : Fin κ → ℝ, SatisfiesDAlembertLagrangeMultipliers L g q μ t :=
  satisfiesDAlembertLagrange_iff_exists_multipliers L g q t

/-- **Uniqueness of d'Alembert–Lagrange multipliers**: under full-row-rank regularity of the
velocity Jacobian at `(q t, deriv q t, t)`, any two multiplier tuples solving the
d'Alembert–Lagrange equations coincide. -/
theorem section1_dAlembertLagrange_unique_multipliers
    {L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hreg : IsRegularConstraint g (q t) (deriv q t) t)
    {μ₁ μ₂ : Fin κ → ℝ}
    (h₁ : SatisfiesDAlembertLagrangeMultipliers L g q μ₁ t)
    (h₂ : SatisfiesDAlembertLagrangeMultipliers L g q μ₂ t) :
    μ₁ = μ₂ :=
  dAlembertLagrangeMultipliers_unique_of_isRegularConstraint hreg h₁ h₂

/-- **Hamilton–Suslov principle implies Euler–Lagrange equations**: for $a < b$ and $C^2$
Lagrangian $L$ and trajectory $q$, if the Hamilton–Suslov action integral vanishes for all $C^1$
variations `dq` on $[a, b]$ vanishing at $a$ and $b$ and all velocity variations `ddq`, then
$\mathcal{D}_i L(q)(t) = 0$ for all $t \in [a, b]$ and $i : \mathrm{Fin}\,n$. -/
theorem section1_hamiltonSuslov_eulerLagrange
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) {a b : ℝ} (hab : a < b)
    (hL : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2))
    (hq : ContDiff ℝ 2 q)
    (hint : ∀ dq : ℝ → Fin n → ℝ, ContDiffOn ℝ 1 dq (Icc a b) → dq a = 0 → dq b = 0 →
      ∀ ddq : ℝ → Fin n → ℝ, (∫ t in a..b, hamiltonSuslovIntegrand L q dq ddq t) = 0) :
    ∀ t ∈ Icc a b, ∀ i : Fin n, lagrangianDeriv i L q t = 0 :=
  lagrangianDeriv_eq_zero_of_integral_hamiltonSuslovIntegrand_eq_zero L q hab hL hq hint

private lemma velPartial_eq_fderiv {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} (i : Fin n)
    (hF : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q, v, t)) :
    velPartial i F q v t =
      fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
        (q, v, t) (0, Pi.single i 1, 0) := by
  have hs := (hasFDerivAt_const (𝕜 := ℝ) q v).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) v).prodMk (hasFDerivAt_const (𝕜 := ℝ) t v))
  rw [velPartial_apply, partialDeriv_apply,
    show (fun v' ↦ F q v' t) =
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2) ∘ (fun v' ↦ (q, v', t))
      from rfl,
    (HasFDerivAt.comp (f := fun v' : Fin n → ℝ ↦ (q, v', t)) v hF.hasFDerivAt hs).fderiv]
  rfl

private lemma posPartial_eq_fderiv {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} (i : Fin n)
    (hF : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q, v, t)) :
    posPartial i F q v t =
      fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
        (q, v, t) (Pi.single i 1, 0, 0) := by
  rw [posPartial_apply, partialDeriv_apply,
    show (fun q' ↦ F q' v t) =
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2) ∘ (fun q' ↦ (q', v, t))
      from rfl,
    (HasFDerivAt.comp (f := fun q' : Fin n → ℝ ↦ (q', v, t)) q hF.hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) q (v, t))).fderiv]
  rfl

private lemma contDiff_deriv_of_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2

private lemma continuous_deriv_of_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 1 f) : Continuous (deriv f) :=
  ((contDiff_succ_iff_deriv (n := 0)).mp hf).2.2.continuous

private lemma continuous_sum_univ {ι α : Type*} [Fintype ι] [TopologicalSpace α]
    [AddCommMonoid α] [ContinuousAdd α] {f : ι → ℝ → α} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun t ↦ ∑ i : ι, f i t) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun t ↦ ∑ i ∈ s, f i t) := fun s ↦
    Finset.induction_on s (by simp [continuous_const]) fun a s ha ih ↦ by
      simp only [Finset.sum_insert ha]; exact (hf a).add ih
  exact h Finset.univ

private lemma continuousOn_sum_univ {ι α : Type*} [Fintype ι] [TopologicalSpace α]
    [AddCommMonoid α] [ContinuousAdd α] {s : Set ℝ} {f : ι → ℝ → α}
    (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun t ↦ ∑ i : ι, f i t) s := by
  classical
  have h : ∀ u : Finset ι, ContinuousOn (fun t ↦ ∑ i ∈ u, f i t) s := fun u ↦
    Finset.induction_on u (by simp [continuousOn_const]) fun a u ha ih ↦ by
      simp only [Finset.sum_insert ha]; exact (hf a).add ih
  exact h Finset.univ

private lemma contDiff_fderiv_along
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ}
    (hF : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2))
    (hq : ContDiff ℝ 2 q) (e : (Fin n → ℝ) × (Fin n → ℝ) × ℝ) :
    ContDiff ℝ 1 (fun s ↦
      fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
        (q s, deriv q s, s) e) := by
  have hγ : ContDiff ℝ 1 (fun s ↦ (q s, deriv q s, s)) :=
    (hq.of_le (by norm_num)).prodMk ((contDiff_deriv_of_two hq).prodMk contDiff_id)
  exact ((hF.fderiv_right (m := 1) (by norm_num)).comp hγ).clm_apply contDiff_const

private lemma contDiff_velPartial_along (i : Fin n)
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ}
    (hF : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2))
    (hq : ContDiff ℝ 2 q) :
    ContDiff ℝ 1 (fun s ↦ velPartial i F (q s) (deriv q s) s) := by
  have heq : (fun s ↦ velPartial i F (q s) (deriv q s) s) =
      fun s ↦ fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
        (q s, deriv q s, s) (0, Pi.single i 1, 0) :=
    funext fun s ↦ velPartial_eq_fderiv i (hF.differentiable (by norm_num) _)
  rw [heq]
  exact contDiff_fderiv_along hF hq (0, Pi.single i 1, 0)

private lemma contDiff_posPartial_along (i : Fin n)
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ}
    (hF : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2))
    (hq : ContDiff ℝ 2 q) :
    ContDiff ℝ 1 (fun s ↦ posPartial i F (q s) (deriv q s) s) := by
  have heq : (fun s ↦ posPartial i F (q s) (deriv q s) s) =
      fun s ↦ fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
        (q s, deriv q s, s) (Pi.single i 1, 0, 0) :=
    funext fun s ↦ posPartial_eq_fderiv i (hF.differentiable (by norm_num) _)
  rw [heq]
  exact contDiff_fderiv_along hF hq (Pi.single i 1, 0, 0)

private lemma continuous_lagrangianDeriv (i : Fin n)
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ}
    (hF : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2))
    (hq : ContDiff ℝ 2 q) :
    Continuous (fun t ↦ lagrangianDeriv i F q t) := by
  have heq : (fun t ↦ lagrangianDeriv i F q t) =
      fun t ↦ deriv (fun s ↦ velPartial i F (q s) (deriv q s) s) t -
        posPartial i F (q t) (deriv q t) t :=
    funext fun t ↦ lagrangianDeriv_apply i F q t
  rw [heq]
  exact (continuous_deriv_of_one (contDiff_velPartial_along i hF hq)).sub
    (contDiff_posPartial_along i hF hq).continuous

private lemma contDiffOn_coord {f : ℝ → Fin n → ℝ} {s : Set ℝ}
    (hf : ContDiffOn ℝ 1 f s) (i : Fin n) : ContDiffOn ℝ 1 (fun t ↦ f t i) s :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).contDiff.comp_contDiffOn hf

private lemma ae_uIoc_of_forall_Ioo {α : Type*} {a b : ℝ} (hab : a ≤ b)
    {p : ℝ → α} {q : ℝ → α} (h : ∀ t ∈ Ioo a b, p t = q t) :
    ∀ᵐ t ∂volume, t ∈ Ι a b → p t = q t := by
  filter_upwards [(Ioo_ae_eq_Ioc : (Ioo a b : Set ℝ) =ᵐ[volume] Ioc a b).mem_iff]
    with t ht htIoc
  rw [uIoc_of_le hab] at htIoc
  exact h t (ht.2 htIoc)

private lemma integral_deriv_sub_sum_eq {a b : ℝ} (hab : a ≤ b)
    {Φ integrand rhs : ℝ → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ (Icc a b)) (hΦa : Φ a = 0) (hΦb : Φ b = 0)
    (hae : ∀ t ∈ Ioo a b, integrand t = deriv Φ t - rhs t)
    (hint_rhs : IntervalIntegrable rhs volume a b) :
    (∫ t in a..b, integrand t) = - ∫ t in a..b, rhs t := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  have hu := uniqueDiffOn_Icc hab'
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt Φ (deriv Φ t) t := fun t ht ↦
    ((hΦ.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
  have hae_deriv : deriv Φ =ᵐ[volume.restrict (Ι a b)] derivWithin Φ (Icc a b) :=
    (ae_restrict_iff' measurableSet_uIoc).mpr (ae_uIoc_of_forall_Ioo hab fun t ht ↦
      (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm)
  have hint_deriv : IntervalIntegrable (deriv Φ) volume a b :=
    ((hΦ.continuousOn_derivWithin hu le_rfl).intervalIntegrable_of_Icc hab).congr_ae
      hae_deriv.symm
  have hint_eq : (∫ t in a..b, deriv Φ t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hΦ.continuousOn hderiv hint_deriv,
      hΦa, hΦb, sub_zero]
  rw [intervalIntegral.integral_congr_ae (ae_uIoc_of_forall_Ioo hab hae),
    intervalIntegral.integral_sub hint_deriv hint_rhs, hint_eq, zero_sub]

private lemma differentiableAt_vel_slice {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q, v, t)) :
    DifferentiableAt ℝ (fun v' ↦ F q v' t) v := by
  rw [show (fun v' ↦ F q v' t) =
    (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2) ∘
      (fun v' ↦ (q, v', t)) from rfl]
  exact DifferentiableAt.comp (f := fun v' : Fin n → ℝ ↦ (q, v', t)) v hF
    ((hasFDerivAt_const (𝕜 := ℝ) q v).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) v).prodMk (hasFDerivAt_const (𝕜 := ℝ) t v))).differentiableAt

private lemma continuousOn_modifiedVakonomicResidual (i : Fin n)
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (W : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → Fin n → ℝ) (lam : ℝ → Fin κ → ℝ) {a b : ℝ}
    (hL : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2))
    (hg : ∀ ν : Fin κ, ContDiff ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2))
    (hW : ContinuousOn W (Icc a b))
    (hq : ContDiff ℝ 2 q) (hlam : ContDiff ℝ 1 lam) :
    ContinuousOn (fun t ↦
      lagrangianDeriv i (constrainedLagrangian L g lam) q t -
        ∑ j : Fin n,
          W t j i * velPartial j (constrainedLagrangian L g lam) (q t) (deriv q t) t)
      (Icc a b) := by
  have hlag : Continuous (fun t ↦ lagrangianDeriv i (constrainedLagrangian L g lam) q t) := by
    have heq : (fun t ↦ lagrangianDeriv i (constrainedLagrangian L g lam) q t) =
        fun t ↦ lagrangianDeriv i L q t +
          ∑ ν : Fin κ, (lam t ν * lagrangianDeriv i (g ν) q t +
            deriv (fun s ↦ lam s ν) t * velPartial i (g ν) (q t) (deriv q t) t) := by
      ext t
      exact lagrangianDeriv_constrainedLagrangian i L g lam hL.contDiffAt
        (fun ν ↦ (hg ν).contDiffAt)
        (fun ν ↦ ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin κ) (φ := fun _ ↦ ℝ) ν).contDiff.comp
          hlam).differentiable one_ne_zero t)
        (hq.differentiable (by norm_num) t)
        ((contDiff_deriv_of_two hq).differentiable one_ne_zero t)
    rw [heq]
    refine (continuous_lagrangianDeriv i hL hq).add (continuous_sum_univ fun ν ↦ ?_)
    have hlamν : ContDiff ℝ 1 (fun s ↦ lam s ν) :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin κ) (φ := fun _ ↦ ℝ) ν).contDiff.comp hlam
    exact (hlamν.continuous.mul (continuous_lagrangianDeriv i (hg ν) hq)).add
      ((continuous_deriv_of_one hlamν).mul (contDiff_velPartial_along i (hg ν) hq).continuous)
  have hvel : ∀ j : Fin n,
      Continuous (fun t ↦ velPartial j (constrainedLagrangian L g lam) (q t) (deriv q t) t) := by
    intro j
    have heq :
        (fun t ↦ velPartial j (constrainedLagrangian L g lam) (q t) (deriv q t) t) =
          fun t ↦ velPartial j L (q t) (deriv q t) t +
            ∑ ν : Fin κ, lam t ν * velPartial j (g ν) (q t) (deriv q t) t := by
      ext t
      exact velPartial_constrainedLagrangian j L g lam
        (differentiableAt_vel_slice (hL.differentiable (by norm_num) _))
        fun ν ↦ differentiableAt_vel_slice ((hg ν).differentiable (by norm_num) _)
    rw [heq]
    exact (contDiff_velPartial_along j hL hq).continuous.add
      (continuous_sum_univ fun ν ↦
        ((continuous_apply ν).comp hlam.continuous).mul
          (contDiff_velPartial_along j (hg ν) hq).continuous)
  refine hlag.continuousOn.sub (continuousOn_sum_univ fun j ↦ ?_)
  exact (((continuous_apply i).comp (continuous_apply j)).comp_continuousOn hW).mul
    (hvel j).continuousOn

private lemma integral_totalVar_constrainedLagrangian_timeDep_eq
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (W : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q dq ddq : ℝ → Fin n → ℝ) (lam : ℝ → Fin κ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hL : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2))
    (hg : ∀ ν : Fin κ, ContDiff ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2))
    (hW : ContinuousOn W (Icc a b))
    (hq : ContDiff ℝ 2 q) (hlam : ContDiff ℝ 1 lam)
    (hdq : ContDiffOn ℝ 1 dq (Icc a b)) (hdqa : dq a = 0) (hdqb : dq b = 0)
    (hW_rel : ∀ t ∈ Icc a b, SatisfiesTranspositionalMatrix (W t) dq ddq t) :
    (∫ t in a..b, totalVar (constrainedLagrangian L g lam) q dq ddq t) =
      - ∫ t in a..b, ∑ i : Fin n,
        (lagrangianDeriv i (constrainedLagrangian L g lam) q t -
          ∑ j : Fin n,
            W t j i * velPartial j (constrainedLagrangian L g lam) (q t) (deriv q t) t) *
        dq t i := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  let Lc := constrainedLagrangian L g lam
  let Φ : ℝ → ℝ := fun s ↦ cetaevVar Lc q dq s
  have hΦ : ContDiffOn ℝ 1 Φ (Icc a b) := by
    have heq : Φ = fun s ↦ ∑ i : Fin n,
        (velPartial i L (q s) (deriv q s) s +
          ∑ ν : Fin κ, lam s ν * velPartial i (g ν) (q s) (deriv q s) s) * dq s i := by
      ext s
      dsimp only [Φ]
      rw [cetaevVar_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [velPartial_constrainedLagrangian i L g lam
        (differentiableAt_vel_slice (hL.differentiable (by norm_num) _))
        fun ν ↦ differentiableAt_vel_slice ((hg ν).differentiable (by norm_num) _)]
    rw [heq]
    refine ContDiffOn.sum fun i _ ↦ ((contDiff_velPartial_along i hL hq).contDiffOn.add
      (ContDiffOn.sum fun ν _ ↦
        (contDiffOn_coord hlam.contDiffOn ν).mul
          (contDiff_velPartial_along i (hg ν) hq).contDiffOn)).mul
      (contDiffOn_coord hdq i)
  have hΦa : Φ a = 0 := by simp [Φ, cetaevVar_apply, hdqa]
  have hΦb : Φ b = 0 := by simp [Φ, cetaevVar_apply, hdqb]
  have hint_rhs : IntervalIntegrable (fun t ↦ ∑ i : Fin n,
      (lagrangianDeriv i Lc q t -
        ∑ j : Fin n, W t j i * velPartial j Lc (q t) (deriv q t) t) * dq t i) volume a b :=
    (continuousOn_sum_univ fun i ↦
      (continuousOn_modifiedVakonomicResidual i L g W q lam hL hg hW hq hlam).mul
        (contDiffOn_coord hdq i).continuousOn).intervalIntegrable_of_Icc hab
  refine integral_deriv_sub_sum_eq hab hΦ hΦa hΦb (fun t ht ↦ ?_) hint_rhs
  have hlamt : ∀ ν : Fin κ, DifferentiableAt ℝ (fun s ↦ lam s ν) t := fun ν ↦
    ((contDiffOn_coord hlam.contDiffOn ν).differentiableOn one_ne_zero t
      (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
  have hdqt : DifferentiableAt ℝ dq t :=
    (hdq.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  exact totalVar_constrainedLagrangian_eq L g (W t) q dq ddq lam t hL.contDiffAt
    (fun ν ↦ (hg ν).contDiffAt) hlamt (hq.differentiable (by norm_num) t)
    ((contDiff_deriv_of_two hq).differentiable one_ne_zero t) hdqt
    (hW_rel t (Ioo_subset_Icc_self ht))

private lemma eq_zero_of_integral_sum_mul_eq_zero_on {a b : ℝ} (hab : a < b)
    {r : ℝ → Fin n → ℝ} (hr : ∀ i : Fin n, ContinuousOn (fun t ↦ r t i) (Icc a b))
    (hint : ∀ dq : ℝ → Fin n → ℝ, ContDiffOn ℝ 1 dq (Icc a b) → dq a = 0 → dq b = 0 →
      (∫ t in a..b, ∑ i : Fin n, r t i * dq t i) = 0) :
    ∀ t ∈ Icc a b, ∀ i : Fin n, r t i = 0 := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv
  let f : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ e.symm (r t)
  have hf : ContinuousOn f (Icc a b) :=
    e.symm.continuous.comp_continuousOn (continuousOn_pi.mpr hr)
  have hfl : ∀ t ∈ Icc a b, f t = 0 := by
    refine (TauCeti.fundamental_lemma_calculus_of_variations_iff hab hf).mp
      fun η hη hηa hηb ↦ ?_
    let dq : ℝ → Fin n → ℝ := fun t ↦ e (η t)
    have hdq : ContDiffOn ℝ 1 dq (Icc a b) := e.contDiff.comp_contDiffOn hη
    rw [← hint dq hdq (by simp [dq, hηa]) (by simp [dq, hηb])]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change inner ℝ (WithLp.toLp 2 (r t)) (WithLp.toLp 2 (WithLp.ofLp (η t))) = _
    rw [WithLp.toLp_ofLp]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact dotProduct_comm _ _
  intro t ht i
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ e v i) (hfl t ht)

/-- **Modified vakonomic variational principle**: for $a < b$, $C^2$ Lagrangian $L$, constraints
$g$, and trajectory $q$, $C^1$ multipliers $\lambda$, and a continuous time-dependent
transpositional matrix $W : \mathbb{R} \to \mathrm{M}_n(\mathbb{R})$ on $[a, b]$, stationarity of
Hamilton's constrained action integral $\int_a^b \delta^{(v)} \mathcal{L}_R \, dt = 0$ over all
$C^1$ variations `dq` vanishing at $a$ and $b$ and all velocity variations `ddq` satisfying the
linear non-commutation rule
$\delta \dot{q}_i - \frac{d}{dt}\delta q_i = \sum_j W_{ij}(t)\,\delta q_j$
holds if and only if the modified vakonomic equations hold on $[a, b]$. -/
theorem section1_modifiedVakonomic_of_constrainedAction
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (W : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → Fin n → ℝ) (lam : ℝ → Fin κ → ℝ) {a b : ℝ} (hab : a < b)
    (hL : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2))
    (hg : ∀ ν : Fin κ, ContDiff ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2))
    (hW : ContinuousOn W (Icc a b))
    (hq : ContDiff ℝ 2 q) (hlam : ContDiff ℝ 1 lam) :
    (∀ dq : ℝ → Fin n → ℝ, ContDiffOn ℝ 1 dq (Icc a b) → dq a = 0 → dq b = 0 →
      ∀ ddq : ℝ → Fin n → ℝ,
        (∀ t ∈ Icc a b, SatisfiesTranspositionalMatrix (W t) dq ddq t) →
          (∫ t in a..b, totalVar (constrainedLagrangian L g lam) q dq ddq t) = 0) ↔
      ∀ t ∈ Icc a b, SatisfiesModifiedVakonomic L g (W t) q lam t := by
  constructor
  · intro hint t ht
    rw [satisfiesModifiedVakonomic_iff]
    refine eq_zero_of_integral_sum_mul_eq_zero_on hab
      (fun i ↦ continuousOn_modifiedVakonomicResidual i L g W q lam hL hg hW hq hlam)
      (fun dq hdq hdqa hdqb ↦ ?_) t ht
    let ddq : ℝ → Fin n → ℝ := fun t i ↦
      deriv (fun s ↦ dq s i) t + ∑ j : Fin n, W t i j * dq t j
    have hW_rel : ∀ t ∈ Icc a b, SatisfiesTranspositionalMatrix (W t) dq ddq t :=
      fun t _ ↦ satisfiesTranspositionalMatrix_iff.mpr fun i ↦ by simp [ddq]
    have hint0 := hint dq hdq hdqa hdqb ddq hW_rel
    rwa [integral_totalVar_constrainedLagrangian_timeDep_eq L g W q dq ddq lam hab.le
      hL hg hW hq hlam hdq hdqa hdqb hW_rel, neg_eq_zero] at hint0
  · intro hvak dq hdq hdqa hdqb ddq hW_rel
    rw [integral_totalVar_constrainedLagrangian_timeDep_eq L g W q dq ddq lam hab.le
      hL hg hW hq hlam hdq hdqa hdqb hW_rel, neg_eq_zero]
    rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab.le] at ht
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [(satisfiesModifiedVakonomic_iff.mp (hvak t ht)) i, zero_mul]

/-- **Reduction to standard vakonomic equations**: when the transpositional matrix $W$ vanishes,
the modified vakonomic equations at time `t` are equivalent to the standard vakonomic equations
$\mathcal{D}_i L(q)(t) = \sum_\nu \bigl(\lambda_\nu(t) (\partial_{q_i} g_\nu -
\frac{d}{dt}\partial_{v_i} g_\nu) - \dot{\lambda}_\nu(t)\,\partial_{v_i} g_\nu\bigr)$. -/
theorem section1_standardVakonomic_of_zero_matrix
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) (lam : ℝ → Fin κ → ℝ) (t : ℝ)
    (hL : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hg : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hlam : ∀ ν : Fin κ, DifferentiableAt ℝ (fun s ↦ lam s ν) t)
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t) :
    SatisfiesModifiedVakonomic L g 0 q lam t ↔ SatisfiesStandardVakonomic L g q lam t :=
  satisfiesModifiedVakonomic_zero_iff_satisfiesStandardVakonomic L g q lam t hL hg hlam hq hdq

/-- **Repaired reduction under the operative assumption**: if
$\mathcal{D}_i g_\nu(q)(t) - \sum_j W_{ji}\,\partial_{v_j} g_\nu(q(t), \dot{q}(t), t) = 0$
for all $\nu$ and $i$, then the modified vakonomic equations hold at `t` if and only if
$\mathcal{D}_i L(q)(t) - \sum_j W_{ji}\,\partial_{v_j} L(q(t), \dot{q}(t), t) =
-\sum_\nu \dot{\lambda}_\nu(t)\,\partial_{v_i} g_\nu(q(t), \dot{q}(t), t)$
for all $i : \mathrm{Fin}\,n$. -/
theorem section1_operative_modifiedVakonomic_repaired
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → Fin n → ℝ) (lam : ℝ → Fin κ → ℝ) (t : ℝ)
    (hL : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hg : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hlam : ∀ ν : Fin κ, DifferentiableAt ℝ (fun s ↦ lam s ν) t)
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hop : SatisfiesOperativeAssumption g W q t) :
    SatisfiesModifiedVakonomic L g W q lam t ↔
      ∀ i : Fin n,
        lagrangianDeriv i L q t - ∑ j : Fin n, W j i * velPartial j L (q t) (deriv q t) t =
          - ∑ ν : Fin κ, deriv (fun s ↦ lam s ν) t * velPartial i (g ν) (q t) (deriv q t) t :=
  satisfiesModifiedVakonomic_iff_of_satisfiesOperativeAssumption L g W q lam t
    hL hg hlam hq hdq hop

end EquationsOfMotion

/-! ### Section 1.3 Errata Counterexamples -/

section ErrataCounterexamples

private lemma isRegularConstraint_fin_one_two_of_velPartial_one
    {g : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ}
    {q v : Fin 2 → ℝ} {t : ℝ}
    (h1 : velPartial 1 (g 0) q v t = 1) :
    IsRegularConstraint g q v t := by
  rw [isRegularConstraint_iff]
  refine le_antisymm (velJacobian g q v t).rank_le_card_height ?_
  let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  have hmul : velJacobian g q v t * G = 1 := by
    ext ν μ; obtain rfl := Subsingleton.elim ν 0; obtain rfl := Subsingleton.elim μ 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, velJacobian_apply, velJacobian_apply, h1,
      Matrix.one_apply_eq]
    simp [G]
  calc 1 = Fintype.card (Fin 1) := (Fintype.card_fin 1).symm
    _ = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := Matrix.rank_one.symm
    _ = (velJacobian g q v t * G).rank := by rw [hmul]
    _ ≤ (velJacobian g q v t).rank := Matrix.rank_mul_le_left _ _

private lemma differentiableAt_vel_of_contDiff {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    (hF : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2))
    (q v : Fin n → ℝ) (t : ℝ) :
    DifferentiableAt ℝ (fun v' ↦ F q v' t) v := by
  rw [show (fun v' ↦ F q v' t) =
    (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2) ∘
      (fun v' ↦ (q, v', t)) from rfl]
  exact DifferentiableAt.comp (f := fun v' : Fin n → ℝ ↦ (q, v', t)) v
    (hF.differentiable (by norm_num) (q, v, t))
    ((hasFDerivAt_const (𝕜 := ℝ) q v).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) v).prodMk (hasFDerivAt_const (𝕜 := ℝ) t v))).differentiableAt

private lemma differentiableAt_pos_of_contDiff {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    (hF : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2))
    (q v : Fin n → ℝ) (t : ℝ) :
    DifferentiableAt ℝ (fun q' ↦ F q' v t) q := by
  rw [show (fun q' ↦ F q' v t) =
    (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2) ∘
      (fun q' ↦ (q', v, t)) from rfl]
  exact DifferentiableAt.comp (f := fun q' : Fin n → ℝ ↦ (q', v, t)) q
    (hF.differentiable (by norm_num) (q, v, t))
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) q (v, t)).differentiableAt

private lemma partialDeriv_coord (k i : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv i (fun y : Fin 2 → ℝ ↦ y k) x = if i = k then 1 else 0 := by
  by_cases hik : i = k
  · subst hik; rw [partialDeriv_coord_self]; simp
  · rw [partialDeriv_coord_of_ne hik]; simp [hik]

private lemma partialDeriv_coord_sq (k i : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv i (fun y : Fin 2 → ℝ ↦ y k * y k) x = if i = k then 2 * x k else 0 := by
  have hk : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y k) x :=
    differentiableAt_pi.mp differentiableAt_id k
  rw [partialDeriv_mul i hk hk, partialDeriv_coord k i x]
  split_ifs <;> ring

private lemma contDiff_posCoord (k : Fin 2) :
    ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ p.1 k) :=
  (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) k).comp contDiff_fst

private lemma contDiff_velCoord (k : Fin 2) :
    ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ p.2.1 k) :=
  (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) k).comp (contDiff_fst.comp contDiff_snd)

private noncomputable def hsCounterL : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ :=
  fun _ v _ ↦ (v 0 ^ 2 + v 1 ^ 2) / 2

private def hsCounterG : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ :=
  fun _ q v _ ↦ v 1 - q 0 * v 0

private def hsCounterW : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

private def hsCounterQ : ℝ → Fin 2 → ℝ :=
  fun _ ↦ ![1, 0]

private def hsCounterLam : ℝ → Fin 1 → ℝ :=
  fun _ _ ↦ 1

private lemma contDiff_hsCounterL :
    ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ hsCounterL p.1 p.2.1 p.2.2) :=
  (((contDiff_velCoord 0).pow 2).add ((contDiff_velCoord 1).pow 2)).div_const 2

private lemma contDiff_hsCounterG (ν : Fin 1) :
    ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ hsCounterG ν p.1 p.2.1 p.2.2) := by
  obtain rfl := Subsingleton.elim ν 0
  exact (contDiff_velCoord 1).sub ((contDiff_posCoord 0).mul (contDiff_velCoord 0))

private lemma velPartial_hsCounterL (i : Fin 2) (q' v' : Fin 2 → ℝ) (s : ℝ) :
    velPartial i hsCounterL q' v' s = v' i := by
  rw [velPartial_apply]
  have hfun : (fun v'' : Fin 2 → ℝ ↦ hsCounterL q' v'' s) =
      fun v'' : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (v'' 0 * v'' 0 + v'' 1 * v'' 1) :=
    funext fun v'' ↦ by simp [hsCounterL]; ring
  have h0 : DifferentiableAt ℝ (fun v'' : Fin 2 → ℝ ↦ v'' 0 * v'' 0) v' :=
    (differentiableAt_pi.mp differentiableAt_id 0).mul
      (differentiableAt_pi.mp differentiableAt_id 0)
  have h1 : DifferentiableAt ℝ (fun v'' : Fin 2 → ℝ ↦ v'' 1 * v'' 1) v' :=
    (differentiableAt_pi.mp differentiableAt_id 1).mul
      (differentiableAt_pi.mp differentiableAt_id 1)
  rw [hfun, partialDeriv_const_mul, partialDeriv_add i h0 h1,
    partialDeriv_coord_sq 0 i v', partialDeriv_coord_sq 1 i v']
  fin_cases i <;> simp

private lemma velPartial_hsCounterG (i : Fin 2) (q' v' : Fin 2 → ℝ) (s : ℝ) :
    velPartial i (hsCounterG 0) q' v' s = if i = 0 then -q' 0 else 1 := by
  rw [velPartial_apply]
  have hv1 : DifferentiableAt ℝ (fun v'' : Fin 2 → ℝ ↦ v'' 1) v' :=
    differentiableAt_pi.mp differentiableAt_id 1
  have hv0 : DifferentiableAt ℝ (fun v'' : Fin 2 → ℝ ↦ q' 0 * v'' 0) v' :=
    (differentiableAt_pi.mp differentiableAt_id 0).const_mul (q' 0)
  change partialDeriv i (fun v'' : Fin 2 → ℝ ↦ v'' 1 - q' 0 * v'' 0) v' = _
  rw [partialDeriv_sub i hv1 hv0, partialDeriv_const_mul,
    partialDeriv_coord 1 i v', partialDeriv_coord 0 i v']
  fin_cases i <;> simp

private lemma posPartial_hsCounterG (i : Fin 2) (q' v' : Fin 2 → ℝ) (s : ℝ) :
    posPartial i (hsCounterG 0) q' v' s = if i = 0 then -v' 0 else 0 := by
  rw [posPartial_apply]
  have hfun : (fun q'' : Fin 2 → ℝ ↦ hsCounterG 0 q'' v' s) =
      fun q'' : Fin 2 → ℝ ↦ v' 1 - v' 0 * q'' 0 :=
    funext fun q'' ↦ by simp [hsCounterG]; ring
  have hq0 : DifferentiableAt ℝ (fun q'' : Fin 2 → ℝ ↦ v' 0 * q'' 0) q' :=
    (differentiableAt_pi.mp differentiableAt_id 0).const_mul (v' 0)
  rw [hfun, partialDeriv_sub i (differentiableAt_const (v' 1)) hq0,
    partialDeriv_const, zero_sub, partialDeriv_const_mul, partialDeriv_coord 0 i q']
  fin_cases i <;> simp

private lemma velPartial_hsCounterLc (i : Fin 2) (q' v' : Fin 2 → ℝ) (s : ℝ) :
    velPartial i (constrainedLagrangian hsCounterL hsCounterG hsCounterLam) q' v' s =
      if i = 0 then v' 0 - q' 0 else v' 1 + 1 := by
  rw [velPartial_constrainedLagrangian i hsCounterL hsCounterG hsCounterLam
    (differentiableAt_vel_of_contDiff contDiff_hsCounterL q' v' s)
    fun ν ↦ differentiableAt_vel_of_contDiff (contDiff_hsCounterG ν) q' v' s,
    Fin.sum_univ_one, velPartial_hsCounterL, velPartial_hsCounterG]
  fin_cases i <;> simp [hsCounterLam, sub_eq_add_neg]

private lemma posPartial_hsCounterLc (i : Fin 2) (q' v' : Fin 2 → ℝ) (s : ℝ) :
    posPartial i (constrainedLagrangian hsCounterL hsCounterG hsCounterLam) q' v' s =
      if i = 0 then -v' 0 else 0 := by
  have hposL : posPartial i hsCounterL q' v' s = 0 := by
    rw [posPartial_apply]; exact partialDeriv_const i _ q'
  rw [posPartial_constrainedLagrangian i hsCounterL hsCounterG hsCounterLam
    (differentiableAt_pos_of_contDiff contDiff_hsCounterL q' v' s)
    fun ν ↦ differentiableAt_pos_of_contDiff (contDiff_hsCounterG ν) q' v' s,
    Fin.sum_univ_one, hposL, posPartial_hsCounterG]
  fin_cases i <;> simp [hsCounterLam]

private lemma lagrangianDeriv_hsCounterLc (i : Fin 2) (t : ℝ) :
    lagrangianDeriv i (constrainedLagrangian hsCounterL hsCounterG hsCounterLam) hsCounterQ t =
      0 := by
  rw [lagrangianDeriv_apply]
  have hvel :
      (fun s ↦ velPartial i (constrainedLagrangian hsCounterL hsCounterG hsCounterLam)
        (hsCounterQ s) (deriv hsCounterQ s) s) =
      fun _ ↦ if i = 0 then (-1 : ℝ) else 1 := funext fun s ↦ by
    rw [velPartial_hsCounterLc, show deriv hsCounterQ s = 0 from deriv_const s _]
    fin_cases i <;> simp [hsCounterQ]
  rw [hvel, deriv_const, posPartial_hsCounterLc, show deriv hsCounterQ t = 0 from deriv_const t _]
  fin_cases i <;> simp

/-- Counterexample showing that for $n = 2, \kappa = 1$ with the regular constraint
$g_0(q, v, t) = v_1 - q_0 v_0$, Lagrangian $\mathcal{L}(q, v, t) = \frac{1}{2}(v_0^2 + v_1^2)$,
multiplier $\lambda_0(t) = 1$, transpositional matrix $W_{1,0} = 1$, and trajectory
$q(t) = (1, 0)$, the constraint $g_0 = 0$ and full-row-rank regularity hold everywhere on $[0, 1]$,
and the Hamilton–Suslov-type integral of $\mathcal{L}_R = \mathcal{L} + \lambda_0 g_0$ vanishes
for all variations satisfying the linear non-commutation rule and endpoint conditions, yet the
modified vakonomic equations fail. -/
theorem section1_erratum_hs_not_implies_eqllibre :
    ∃ (L : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ)
      (g : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ)
      (W : Matrix (Fin 2) (Fin 2) ℝ)
      (q : ℝ → Fin 2 → ℝ) (lam : ℝ → Fin 1 → ℝ) (a b : ℝ),
      a < b ∧
      ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2) ∧
      (∀ ν : Fin 1, ContDiff ℝ 2
        (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2)) ∧
      ContDiff ℝ 2 q ∧
      ContDiff ℝ 1 lam ∧
      (∀ t ∈ Icc a b, ∀ ν : Fin 1, g ν (q t) (deriv q t) t = 0) ∧
      (∀ t ∈ Icc a b, IsRegularConstraint g (q t) (deriv q t) t) ∧
      (∀ dq : ℝ → Fin 2 → ℝ, ContDiffOn ℝ 1 dq (Icc a b) → dq a = 0 → dq b = 0 →
        ∀ ddq : ℝ → Fin 2 → ℝ,
          (∀ t ∈ Icc a b, SatisfiesTranspositionalMatrix W dq ddq t) →
            (∫ t in a..b,
              hamiltonSuslovIntegrand (constrainedLagrangian L g lam) q dq ddq t) = 0) ∧
      (∃ t ∈ Icc a b, ¬ SatisfiesModifiedVakonomic L g W q lam t) := by
  have hLc_cd : ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦
      constrainedLagrangian hsCounterL hsCounterG hsCounterLam p.1 p.2.1 p.2.2) := by
    have hsum : ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦
        ∑ ν : Fin 1, hsCounterLam p.2.2 ν * hsCounterG ν p.1 p.2.1 p.2.2) :=
      ContDiff.sum fun ν _ ↦ contDiff_const.mul (contDiff_hsCounterG ν)
    simpa only [constrainedLagrangian_apply] using contDiff_hsCounterL.add hsum
  have hconstr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ν : Fin 1,
      hsCounterG ν (hsCounterQ t) (deriv hsCounterQ t) t = 0 := by
    intro t _ ν; obtain rfl := Subsingleton.elim ν 0
    rw [hsCounterG, show deriv hsCounterQ t = 0 from deriv_const t _]
    norm_num [hsCounterQ]
  have hreg : ∀ t ∈ Icc (0 : ℝ) 1,
      IsRegularConstraint hsCounterG (hsCounterQ t) (deriv hsCounterQ t) t := by
    intro t _
    refine isRegularConstraint_fin_one_two_of_velPartial_one ?_
    rw [velPartial_hsCounterG]; norm_num
  have hint : ∀ dq : ℝ → Fin 2 → ℝ, ContDiffOn ℝ 1 dq (Icc (0 : ℝ) 1) →
      dq 0 = 0 → dq 1 = 0 → ∀ ddq : ℝ → Fin 2 → ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, SatisfiesTranspositionalMatrix hsCounterW dq ddq t) →
      (∫ t in (0 : ℝ)..1,
        hamiltonSuslovIntegrand
          (constrainedLagrangian hsCounterL hsCounterG hsCounterLam)
          hsCounterQ dq ddq t) = 0 := by
    intro dq hdq hdq0 hdq1 ddq _
    rw [integral_hamiltonSuslovIntegrand_eq
      (constrainedLagrangian hsCounterL hsCounterG hsCounterLam) hsCounterQ dq ddq
      (by norm_num : (0 : ℝ) ≤ 1) hLc_cd contDiff_const hdq hdq0 hdq1, neg_eq_zero]
    simp only [lagrangianDeriv_hsCounterLc, zero_mul, Finset.sum_const_zero,
      intervalIntegral.integral_zero]
  have hnot : ∃ t ∈ Icc (0 : ℝ) 1,
      ¬ SatisfiesModifiedVakonomic hsCounterL hsCounterG hsCounterW hsCounterQ hsCounterLam t := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun hvak ↦ ?_⟩
    have h0 := (satisfiesModifiedVakonomic_iff.mp hvak) 0
    rw [lagrangianDeriv_hsCounterLc, Fin.sum_univ_two, velPartial_hsCounterLc,
      velPartial_hsCounterLc, show deriv hsCounterQ 0 = 0 from deriv_const 0 _] at h0
    norm_num [hsCounterW] at h0
  exact ⟨hsCounterL, hsCounterG, hsCounterW, hsCounterQ, hsCounterLam, 0, 1, zero_lt_one,
    contDiff_hsCounterL, contDiff_hsCounterG, contDiff_const, contDiff_const,
    hconstr, hreg, hint, hnot⟩

private def eq2CounterL : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ :=
  fun q _ _ ↦ q 1

private def eq2CounterG : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ :=
  fun _ _ v _ ↦ v 1

private def eq2CounterQ : ℝ → Fin 2 → ℝ :=
  fun _ ↦ 0

private def eq2CounterLam : ℝ → Fin 1 → ℝ :=
  fun s _ ↦ s

private lemma velPartial_eq2CounterL (i : Fin 2) (q' v' : Fin 2 → ℝ) (s : ℝ) :
    velPartial i eq2CounterL q' v' s = 0 := by
  rw [velPartial_apply]; exact partialDeriv_const i (q' 1) v'

private lemma posPartial_eq2CounterL (i : Fin 2) (q' v' : Fin 2 → ℝ) (s : ℝ) :
    posPartial i eq2CounterL q' v' s = if i = 1 then 1 else 0 := by
  rw [posPartial_apply]; exact partialDeriv_coord 1 i q'

private lemma lagrangianDeriv_eq2CounterL (i : Fin 2) (t : ℝ) :
    lagrangianDeriv i eq2CounterL eq2CounterQ t = if i = 1 then -1 else 0 := by
  rw [lagrangianDeriv_apply]
  have hvel : (fun s ↦ velPartial i eq2CounterL (eq2CounterQ s) (deriv eq2CounterQ s) s) =
      fun _ ↦ (0 : ℝ) := funext fun s ↦ velPartial_eq2CounterL i _ _ s
  rw [hvel, deriv_const, posPartial_eq2CounterL]
  fin_cases i <;> simp

private lemma velPartial_eq2CounterG (i : Fin 2) (q' v' : Fin 2 → ℝ) (s : ℝ) :
    velPartial i (eq2CounterG 0) q' v' s = if i = 1 then 1 else 0 := by
  rw [velPartial_apply]; exact partialDeriv_coord 1 i v'

private lemma lagrangianDeriv_eq2CounterG (i : Fin 2) (t : ℝ) :
    lagrangianDeriv i (eq2CounterG 0) eq2CounterQ t = 0 := by
  rw [lagrangianDeriv_apply]
  have hvel : (fun s ↦ velPartial i (eq2CounterG 0) (eq2CounterQ s) (deriv eq2CounterQ s) s) =
      fun _ ↦ if i = 1 then (1 : ℝ) else 0 := funext fun s ↦ velPartial_eq2CounterG i _ _ s
  have hpos : posPartial i (eq2CounterG 0) (eq2CounterQ t) (deriv eq2CounterQ t) t = 0 := by
    rw [posPartial_apply]; exact partialDeriv_const i _ _
  rw [hvel, deriv_const, hpos, sub_zero]

/-- Counterexample showing that for $n = 2, \kappa = 1$ with the regular exact constraint
$g_0(q, v, t) = v_1$, Lagrangian $\mathcal{L}(q, v, t) = q_1$, matrix $W = 0$, trajectory
$q(t) = (0, 0)$, and multiplier $\lambda_0(t) = t$, the constraint equation $g_0 = 0$,
full-row-rank regularity, modified vakonomic equations, and operative assumption all hold at
$t = 0$, yet for $i = 1$ the literal right-hand side
$-\sum_{j, \nu} W_{j, i} \dot{\lambda}_\nu \partial_{v_j} g_\nu$ evaluates to `0` whereas the
left-hand side and repaired right-hand side both evaluate to `-1`. -/
theorem section1_erratum_eqllibre2_counterexample :
    ∃ (L : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ)
      (g : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ)
      (W : Matrix (Fin 2) (Fin 2) ℝ)
      (q : ℝ → Fin 2 → ℝ) (lam : ℝ → Fin 1 → ℝ) (t : ℝ),
      ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2) ∧
      (∀ ν : Fin 1, ContDiff ℝ 2
        (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2)) ∧
      ContDiff ℝ 2 q ∧
      ContDiff ℝ 1 lam ∧
      (∀ s : ℝ, ∀ ν : Fin 1, g ν (q s) (deriv q s) s = 0) ∧
      IsRegularConstraint g (q t) (deriv q t) t ∧
      SatisfiesModifiedVakonomic L g W q lam t ∧
      SatisfiesOperativeAssumption g W q t ∧
      (∃ i : Fin 2,
        (lagrangianDeriv i L q t -
          ∑ j : Fin 2, W j i * velPartial j L (q t) (deriv q t) t = -1) ∧
        (- ∑ j : Fin 2, ∑ ν : Fin 1,
          W j i * deriv (fun s ↦ lam s ν) t * velPartial j (g ν) (q t) (deriv q t) t = 0) ∧
        (- ∑ ν : Fin 1,
          deriv (fun s ↦ lam s ν) t * velPartial i (g ν) (q t) (deriv q t) t = -1)) := by
  have hL_cd : ContDiff ℝ 2
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ eq2CounterL p.1 p.2.1 p.2.2) :=
    contDiff_posCoord 1
  have hg_cd : ∀ ν : Fin 1, ContDiff ℝ 2
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ eq2CounterG ν p.1 p.2.1 p.2.2) := fun ν ↦ by
    obtain rfl := Subsingleton.elim ν 0
    exact contDiff_velCoord 1
  have hlam_cd : ContDiff ℝ 1 eq2CounterLam :=
    contDiff_pi.mpr fun _ ↦ contDiff_id
  have hconstr : ∀ s : ℝ, ∀ ν : Fin 1,
      eq2CounterG ν (eq2CounterQ s) (deriv eq2CounterQ s) s = 0 := by
    intro s ν; obtain rfl := Subsingleton.elim ν 0
    rw [eq2CounterG, show deriv eq2CounterQ s = 0 from deriv_const s _]; rfl
  have hreg : IsRegularConstraint eq2CounterG (eq2CounterQ 0) (deriv eq2CounterQ 0) 0 := by
    refine isRegularConstraint_fin_one_two_of_velPartial_one ?_
    rw [velPartial_eq2CounterG]; norm_num
  have hop : SatisfiesOperativeAssumption eq2CounterG 0 eq2CounterQ 0 := by
    rw [satisfiesOperativeAssumption_iff]
    intro ν i; obtain rfl := Subsingleton.elim ν 0
    rw [lagrangianDeriv_eq2CounterG]
    simp
  have hlam_diff : ∀ ν : Fin 1, DifferentiableAt ℝ (fun s ↦ eq2CounterLam s ν) 0 :=
    fun _ ↦ differentiableAt_id
  have hdq_diff : DifferentiableAt ℝ (deriv eq2CounterQ) 0 := by
    rw [show deriv eq2CounterQ = 0 from funext fun s ↦ deriv_const s _]
    exact differentiableAt_const _
  have hvak : SatisfiesModifiedVakonomic eq2CounterL eq2CounterG 0 eq2CounterQ eq2CounterLam 0 := by
    rw [satisfiesModifiedVakonomic_iff_of_satisfiesOperativeAssumption eq2CounterL eq2CounterG 0
      eq2CounterQ eq2CounterLam 0 hL_cd.contDiffAt (fun ν ↦ (hg_cd ν).contDiffAt)
      hlam_diff (differentiableAt_const _) hdq_diff hop]
    intro i
    rw [lagrangianDeriv_eq2CounterL, Fin.sum_univ_one, velPartial_eq2CounterG]
    have hderiv : deriv (fun s ↦ eq2CounterLam s 0) 0 = 1 := deriv_id 0
    rw [hderiv]
    fin_cases i <;> simp
  have hdiscrep :
      (lagrangianDeriv 1 eq2CounterL eq2CounterQ 0 -
        ∑ j : Fin 2, (0 : Matrix (Fin 2) (Fin 2) ℝ) j 1 *
          velPartial j eq2CounterL (eq2CounterQ 0) (deriv eq2CounterQ 0) 0 = -1) ∧
      (- ∑ j : Fin 2, ∑ ν : Fin 1,
        (0 : Matrix (Fin 2) (Fin 2) ℝ) j 1 * deriv (fun s ↦ eq2CounterLam s ν) 0 *
          velPartial j (eq2CounterG ν) (eq2CounterQ 0) (deriv eq2CounterQ 0) 0 = 0) ∧
      (- ∑ ν : Fin 1,
        deriv (fun s ↦ eq2CounterLam s ν) 0 *
          velPartial 1 (eq2CounterG ν) (eq2CounterQ 0) (deriv eq2CounterQ 0) 0 = -1) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [lagrangianDeriv_eq2CounterL]; simp
    · simp
    · rw [Fin.sum_univ_one, velPartial_eq2CounterG]
      have hderiv : deriv (fun s ↦ eq2CounterLam s 0) 0 = 1 := deriv_id 0
      rw [hderiv]; norm_num
  exact ⟨eq2CounterL, eq2CounterG, 0, eq2CounterQ, eq2CounterLam, 0,
    hL_cd, hg_cd, contDiff_const, hlam_cd, hconstr, hreg, hvak, hop, ⟨1, hdiscrep⟩⟩

end ErrataCounterexamples

end Papers.arxiv_2601_00032

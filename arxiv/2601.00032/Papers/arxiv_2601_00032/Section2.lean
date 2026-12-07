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
public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Nonlinear
public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Variational
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Section 2: Commutation Conditions and Geometric Structure of Variations

Formalization of Section 2 of Federico Talamucci, *"Transpositional rule for constrained
systems"* (`arXiv:2601.00032v1`), analyzing the interplay among the Četaev condition $(A)$,
isochronous total-variation compatibility $(B)$, commutation relations $(C_0), (C), (C_1)$,
the Lagrangian derivative annihilation condition $\sum_i \mathcal{D}_i g_\nu\,\delta q_i = 0$,
linear/affine variation spaces, and explicit constraint coordinates.

## Main declarations

- **Necessary conditions for commutation**: `section2_prop2_1_of_cetaev`,
  `section2_prop2_1_of_totalVar`, `section2_prop2_1_of_cetaev_totalVar`,
  `section2_remark_equiv_AB_under_commutation`, `section2_remark_totalVar_of_cetaev_of_commutation`,
  `section2_erratum_derlagrsomma0_without_commutation`,
  `section2_remark_velPartial_commutationError_eq_zero`, and
  `section2_remark_nonconverse_of_prop2_1`.
- **The double assumption $(A)$ and $(B)$**: `section2_transpruleab`, `section2_prop2_2`,
  `section2_prop2_3`, and `section2_prop2_3_unique`.
- **Geometric structure of displacements**: `section2_abvett_iff`, `section2_velJacobian_mul_pinv`,
  `section2_prop2_4`, `section2_lagrangianDerivMatrix_eq`,
  `section2_matrix_transpositionalRule`, `section2_prop2_5`, `consistentDerivAffine`,
  `section2_consistentDerivAffine_nonempty_and_direction`,
  `section2_deriv_cetaev_mem_consistentDerivAffine`, `section2_remark_disjoint_affine`,
  `section2_remark_disjoint_singleton_of_cetaev`, `section2_remark_llibre_implies_transpruleab`,
  and `section2_remark_llibre_comparison`.
- **Explicit constraints and partial commutation $(C_1)$**: `section2_explicit_transpruleab`,
  `section2_explicit_treabc1`, and `section2_prop2_6`.

## Source correspondence

From `IMtransprid.tex` (`arXiv:2601.00032v1`, Section 2 *The mathematical aspect*):
- Section 2.1 (*Necessary conditions for commutation*), Proposition 2.1, eq. (2.2):
  `section2_prop2_1_of_cetaev`, `section2_prop2_1_of_totalVar`,
  `section2_prop2_1_of_cetaev_totalVar`, `section2_remark_equiv_AB_under_commutation`,
  `section2_remark_totalVar_of_cetaev_of_commutation`,
  `section2_erratum_derlagrsomma0_without_commutation`,
  `section2_remark_velPartial_commutationError_eq_zero`, `section2_remark_nonconverse_of_prop2_1`.
- Section 2.2 (*The double assumption $(A)$ and $(B)$*), Propositions 2.2–2.3, eqs. (2.3)–(2.4):
  `section2_transpruleab`, `section2_prop2_2`, `section2_prop2_3`, `section2_prop2_3_unique`.
- Section 2.2.1 (*Geometric structure of displacements*), Propositions 2.4–2.5, eqs. (2.5)–(2.10):
  `section2_abvett_iff`, `section2_velJacobian_mul_pinv`, `section2_prop2_4`,
  `section2_lagrangianDerivMatrix_eq`, `section2_matrix_transpositionalRule`, `section2_prop2_5`.
- Section 2.2.2 (*Remarks on Proposition 2.5*), eq. (2.11):
  `consistentDerivAffine`, `section2_consistentDerivAffine_nonempty_and_direction`,
  `section2_deriv_cetaev_mem_consistentDerivAffine`, `section2_remark_disjoint_affine`,
  `section2_remark_disjoint_singleton_of_cetaev`,
  `section2_remark_llibre_implies_transpruleab`, `section2_remark_llibre_comparison`.
- Section 2.2.3 (*Explicit constraints and assumption $(C_1)$*), Proposition 2.6,
  eqs. (2.12)–(2.14):
  `section2_explicit_transpruleab`, `section2_explicit_treabc1`, `section2_prop2_6`.

## Formalization Notes

- **Equivalence of $(A)$ and $(B)$ from $\sum_i \mathcal{D}_i g_\nu\,\delta q_i = 0$ alone**:
  In the remark following Proposition 2.1 (Section 2.1, eq. (2.2) of
  `arXiv:2601.00032v1`), it is stated that $\sum_{i=1}^n \mathcal{D}_i g_\nu\,\delta q_i = 0$
  alone implies $\delta^{(v)} g_\nu = \frac{d}{dt}(\delta^{(c)} g_\nu)$ via the transpositional
  rule, rendering $(A)$ and $(B)$ equivalent. Without the commutation relation $(C_0)$ (or
  vanishing of $\sum_i \partial_{\dot{q}_i} g_\nu (\delta\dot{q}_i - \frac{d}{dt}\delta q_i)$), the
  velocity-variation defect remains in the transpositional identity;
  `section2_erratum_derlagrsomma0_without_commutation` gives a regular $n = 2, \kappa = 1$
  counterexample satisfying $(A)$ and $\sum_i \mathcal{D}_i g_\nu\,\delta q_i = 0$ identically
  while $\delta^{(v)} g_0 \neq \frac{d}{dt}(\delta^{(c)} g_0)$ and $(B)$ fails.
  `section2_remark_equiv_AB_under_commutation` and
  `section2_remark_totalVar_of_cetaev_of_commutation` state the valid implication under $(C_0)$.
-/

public section

namespace Papers.arxiv_2601_00032

open PaperLib.Dynamics Module
open scoped Matrix Topology

private lemma deriv_cetaevVar_eq_zero {κ n : ℕ}
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q dq : ℝ → Fin n → ℝ} {t : ℝ}
    (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s) (ν : Fin κ) :
    deriv (fun s ↦ cetaevVar (g ν) q dq s) t = 0 := by
  have hev : (fun s ↦ cetaevVar (g ν) q dq s) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    hcetaev.mono fun s hs ↦ (satisfiesCetaev_iff.mp hs) ν
  rw [hev.deriv_eq, deriv_const]

/-! ### Necessary conditions for commutation -/

section NecessaryCommutation

variable {κ n : ℕ}

/-- Under commutation $(C_0)$ and the Četaev condition $(A)$ on a neighborhood of `t`, the
isochronous total variation of `g ν` equals $-\sum_i \mathcal{D}_i g_\nu(q)(t)\,\delta q_i(t)$. -/
theorem section2_prop2_1_of_cetaev
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ} (ν : Fin κ)
    (hg : ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t)
    (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s)
    (hcomm : SatisfiesCommutation dq ddq t) :
    totalVar (g ν) q dq ddq t = -∑ i : Fin n, lagrangianDeriv i (g ν) q t * dq t i := by
  have htr := transpositionalRule (ddq := ddq) hg hq hdq_q hdq
  have hcomm' : ∀ i : Fin n, ddq t i - deriv (fun s ↦ dq s i) t = 0 :=
    fun i ↦ sub_eq_zero.mpr ((satisfiesCommutation_iff.mp hcomm) i)
  rw [deriv_cetaevVar_eq_zero hcetaev ν, sub_zero] at htr
  simp only [hcomm', mul_zero, Finset.sum_const_zero, zero_sub] at htr
  exact htr

/-- Under commutation $(C_0)$ and total-variation compatibility $(B)$ at `t`, the time derivative
of the Četaev variation of `g ν` equals $\sum_i \mathcal{D}_i g_\nu(q)(t)\,\delta q_i(t)$. -/
theorem section2_prop2_1_of_totalVar
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ} (ν : Fin κ)
    (hg : ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t)
    (htot : SatisfiesTotalVar g q dq ddq t)
    (hcomm : SatisfiesCommutation dq ddq t) :
    deriv (fun s ↦ cetaevVar (g ν) q dq s) t =
      ∑ i : Fin n, lagrangianDeriv i (g ν) q t * dq t i := by
  have htr := transpositionalRule (ddq := ddq) hg hq hdq_q hdq
  have hcomm' : ∀ i : Fin n, ddq t i - deriv (fun s ↦ dq s i) t = 0 :=
    fun i ↦ sub_eq_zero.mpr ((satisfiesCommutation_iff.mp hcomm) i)
  rw [(satisfiesTotalVar_iff.mp htot) ν, zero_sub] at htr
  simp only [hcomm', mul_zero, Finset.sum_const_zero, zero_sub] at htr
  linarith

/-- Under commutation $(C_0)$, $(A)$ on a neighborhood of `t`, and $(B)$ at `t`, the pairing
$\sum_i \mathcal{D}_i g_\nu(q)(t)\,\delta q_i(t)$ vanishes. -/
theorem section2_prop2_1_of_cetaev_totalVar
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ} (ν : Fin κ)
    (hg : ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t)
    (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s)
    (htot : SatisfiesTotalVar g q dq ddq t)
    (hcomm : SatisfiesCommutation dq ddq t) :
    ∑ i : Fin n, lagrangianDeriv i (g ν) q t * dq t i = 0 := by
  have h1 := section2_prop2_1_of_cetaev ν hg hq hdq_q hdq hcetaev hcomm
  rw [(satisfiesTotalVar_iff.mp htot) ν] at h1
  linarith

/-- Under commutation $(C_0)$ and $\sum_i \mathcal{D}_i g_\nu(q)(t)\,\delta q_i(t) = 0$, the
transpositional rule gives $\delta^{(v)} g_\nu(t) = \frac{d}{dt}(\delta^{(c)} g_\nu)(t)$. -/
theorem section2_remark_equiv_AB_under_commutation
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ} (ν : Fin κ)
    (hg : ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t)
    (hcomm : SatisfiesCommutation dq ddq t)
    (hsum : ∑ i : Fin n, lagrangianDeriv i (g ν) q t * dq t i = 0) :
    totalVar (g ν) q dq ddq t = deriv (fun s ↦ cetaevVar (g ν) q dq s) t := by
  have htr := transpositionalRule (ddq := ddq) hg hq hdq_q hdq
  have hcomm' : ∀ i : Fin n, ddq t i - deriv (fun s ↦ dq s i) t = 0 :=
    fun i ↦ sub_eq_zero.mpr ((satisfiesCommutation_iff.mp hcomm) i)
  simp only [hcomm', mul_zero, Finset.sum_const_zero, hsum, sub_zero] at htr
  exact sub_eq_zero.mp htr

/-- Under commutation $(C_0)$ and $\sum_i \mathcal{D}_i g_\nu(q)(t)\,\delta q_i(t) = 0$ for all
`ν`, if $(A)$ holds on a neighborhood of `t`, then $(B)$ holds at `t`. -/
theorem section2_remark_totalVar_of_cetaev_of_commutation
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hg : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t)
    (hcomm : SatisfiesCommutation dq ddq t)
    (hsum : ∀ ν : Fin κ, ∑ i : Fin n, lagrangianDeriv i (g ν) q t * dq t i = 0)
    (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s) :
    SatisfiesTotalVar g q dq ddq t := by
  rw [satisfiesTotalVar_iff]
  intro ν
  rw [section2_remark_equiv_AB_under_commutation ν (hg ν) hq hdq_q hdq hcomm (hsum ν)]
  exact deriv_cetaevVar_eq_zero hcetaev ν

private def coordOneVelConstraint : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ :=
  fun _ _ v _ ↦ v 1

private lemma velPartial_coordOneVelConstraint (i : Fin 2) (q v : Fin 2 → ℝ) (t : ℝ) :
    velPartial i (coordOneVelConstraint 0) q v t = if i = 1 then 1 else 0 := by
  rw [velPartial_apply]
  change partialDeriv i (fun v' : Fin 2 → ℝ ↦ v' 1) v = _
  fin_cases i
  · change partialDeriv 0 (fun v' : Fin 2 → ℝ ↦ v' 1) v = _
    rw [partialDeriv_coord_of_ne (by decide)]; simp
  · change partialDeriv 1 (fun v' : Fin 2 → ℝ ↦ v' 1) v = _
    rw [partialDeriv_coord_self]; simp

private lemma posPartial_coordOneVelConstraint (i : Fin 2) (q v : Fin 2 → ℝ) (t : ℝ) :
    posPartial i (coordOneVelConstraint 0) q v t = 0 := by
  rw [posPartial_apply]
  exact partialDeriv_const i (v 1) q

private lemma lagrangianDeriv_coordOneVelConstraint (i : Fin 2) (q : ℝ → Fin 2 → ℝ) (t : ℝ) :
    lagrangianDeriv i (coordOneVelConstraint 0) q t = 0 := by
  rw [lagrangianDeriv_apply, posPartial_coordOneVelConstraint, sub_zero]
  have hvel : (fun s ↦ velPartial i (coordOneVelConstraint 0) (q s) (deriv q s) s) =
      fun _ ↦ if i = 1 then (1 : ℝ) else 0 :=
    funext fun s ↦ velPartial_coordOneVelConstraint i (q s) (deriv q s) s
  rw [hvel, deriv_const]

private lemma isRegularConstraint_coordOneVelConstraint (q v : Fin 2 → ℝ) (t : ℝ) :
    IsRegularConstraint coordOneVelConstraint q v t := by
  rw [isRegularConstraint_iff]
  refine le_antisymm (velJacobian coordOneVelConstraint q v t).rank_le_card_height ?_
  let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then (1 : ℝ) else 0
  have hmul : velJacobian coordOneVelConstraint q v t * G = 1 := by
    ext ν μ
    obtain rfl := Subsingleton.elim ν 0
    obtain rfl := Subsingleton.elim μ 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, velJacobian_apply, velJacobian_apply,
      velPartial_coordOneVelConstraint, velPartial_coordOneVelConstraint, Matrix.one_apply_eq]
    norm_num [G]
  calc 1 = Fintype.card (Fin 1) := (Fintype.card_fin 1).symm
    _ = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := Matrix.rank_one.symm
    _ = (velJacobian coordOneVelConstraint q v t * G).rank := by rw [hmul]
    _ ≤ (velJacobian coordOneVelConstraint q v t).rank := Matrix.rank_mul_le_left _ _

/-- Counterexample showing that $\sum_i \mathcal{D}_i g_\nu\,\delta q_i = 0$ and $(A)$ alone do
not imply $\delta^{(v)} g_\nu = \frac{d}{dt}(\delta^{(c)} g_\nu)$ or $(B)$ when $(C_0)$ fails,
witnessed by the regular constraint $g_0(q, \dot{q}, t) = \dot{q}_1$ on $\mathbb{R}^2$
($\kappa = 1 < 2 = n$) along $q \equiv 0$ with $\delta q \equiv 0$ and
$\delta\dot{q} \equiv (0, 1)$. -/
theorem section2_erratum_derlagrsomma0_without_commutation :
    ∃ (g : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ)
      (q dq ddq : ℝ → Fin 2 → ℝ) (t : ℝ),
      (∀ ν : Fin 1, ContDiff ℝ 2
        (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2)) ∧
      ContDiff ℝ 2 q ∧
      ContDiff ℝ 1 dq ∧
      IsRegularConstraint g (q t) (deriv q t) t ∧
      (∀ s, g 0 (q s) (deriv q s) s = 0) ∧
      (∀ s, SatisfiesCetaev g q dq s) ∧
      (∀ ν : Fin 1, ∑ i : Fin 2, lagrangianDeriv i (g ν) q t * dq t i = 0) ∧
      totalVar (g 0) q dq ddq t ≠ deriv (fun s ↦ cetaevVar (g 0) q dq s) t ∧
      ¬ SatisfiesTotalVar g q dq ddq t := by
  let q : ℝ → Fin 2 → ℝ := fun _ ↦ 0
  let dq : ℝ → Fin 2 → ℝ := fun _ ↦ 0
  let ddq : ℝ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  have hg_cd : ∀ ν : Fin 1, ContDiff ℝ 2
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦
        coordOneVelConstraint ν p.1 p.2.1 p.2.2) := fun _ ↦
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp (contDiff_fst.comp contDiff_snd)
  have hconstr : ∀ s : ℝ, coordOneVelConstraint 0 (q s) (deriv q s) s = 0 := fun s ↦ by
    have hdq0 : deriv q s = 0 := by
      change deriv (fun _ : ℝ ↦ (0 : Fin 2 → ℝ)) s = 0
      exact deriv_const s 0
    simp [coordOneVelConstraint, hdq0]
  have hcet : ∀ s : ℝ, SatisfiesCetaev coordOneVelConstraint q dq s :=
    fun s ↦ satisfiesCetaev_iff.mpr fun ν ↦ by
    obtain rfl := Subsingleton.elim ν 0
    rw [cetaevVar_apply]
    simp [dq]
  have hsum : ∀ ν : Fin 1,
      ∑ i : Fin 2, lagrangianDeriv i (coordOneVelConstraint ν) q 0 * dq 0 i = 0 := fun ν ↦ by
    obtain rfl := Subsingleton.elim ν 0
    simp [dq]
  have htot_val : totalVar (coordOneVelConstraint 0) q dq ddq 0 = 1 := by
    rw [totalVar_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      posPartial_coordOneVelConstraint, posPartial_coordOneVelConstraint,
      velPartial_coordOneVelConstraint, velPartial_coordOneVelConstraint]
    norm_num [dq, ddq]
  have hderiv_cet : deriv (fun s ↦ cetaevVar (coordOneVelConstraint 0) q dq s) 0 = 0 := by
    have hfun : (fun s ↦ cetaevVar (coordOneVelConstraint 0) q dq s) = fun _ ↦ (0 : ℝ) :=
      funext fun s ↦ (satisfiesCetaev_iff.mp (hcet s)) 0
    rw [hfun, deriv_const]
  have hne : totalVar (coordOneVelConstraint 0) q dq ddq 0 ≠
      deriv (fun s ↦ cetaevVar (coordOneVelConstraint 0) q dq s) 0 := by
    rw [htot_val, hderiv_cet]
    norm_num
  have hntot : ¬ SatisfiesTotalVar coordOneVelConstraint q dq ddq 0 := by
    intro htot
    have h0 := (satisfiesTotalVar_iff.mp htot) 0
    rw [htot_val] at h0
    norm_num at h0
  exact ⟨coordOneVelConstraint, q, dq, ddq, 0,
    hg_cd, contDiff_const, contDiff_const,
    isRegularConstraint_coordOneVelConstraint (q 0) (deriv q 0) 0,
    hconstr, hcet, hsum, hne, hntot⟩

/-- Under $(A)$ on a neighborhood of `t`, $(B)$ at `t`, and
$\sum_i \mathcal{D}_i g_\nu(q)(t)\,\delta q_i(t) = 0$, the velocity-partial pairing with
$\delta\dot{q}(t) - \frac{d}{dt}\delta q(t)$ vanishes. -/
theorem section2_remark_velPartial_commutationError_eq_zero
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ} (ν : Fin κ)
    (hg : ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t)
    (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s)
    (htot : SatisfiesTotalVar g q dq ddq t)
    (hsum : ∑ i : Fin n, lagrangianDeriv i (g ν) q t * dq t i = 0) :
    ∑ i : Fin n,
      velPartial i (g ν) (q t) (deriv q t) t * (ddq t i - deriv (fun s ↦ dq s i) t) = 0 := by
  have htr := transpositionalRule (ddq := ddq) hg hq hdq_q hdq
  rw [(satisfiesTotalVar_iff.mp htot) ν, deriv_cetaevVar_eq_zero hcetaev ν, sub_zero, hsum,
    sub_zero] at htr
  exact htr.symm

/-- Non-converse of the necessary commutation conditions when $\kappa < n$: while $(A)$, $(B)$, and
$\sum_i \mathcal{D}_i g_\nu\,\delta q_i = 0$ imply
$\sum_i \partial_{\dot{q}_i} g_\nu (\delta\dot{q}_i - \frac{d}{dt}\delta q_i) = 0$, they do not
imply $(C_0)$, witnessed by a regular constraint on $\mathbb{R}^2$ ($\kappa = 1 < 2 = n$). -/
theorem section2_remark_nonconverse_of_prop2_1 :
    (∀ {κ n : ℕ} (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
      (q dq ddq : ℝ → Fin n → ℝ) (t : ℝ) (ν : Fin κ),
      ContDiffAt ℝ 2
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t) →
      DifferentiableAt ℝ q t → DifferentiableAt ℝ (deriv q) t → DifferentiableAt ℝ dq t →
      (∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s) → SatisfiesTotalVar g q dq ddq t →
      (∑ i : Fin n, lagrangianDeriv i (g ν) q t * dq t i = 0) →
      ∑ i : Fin n,
        velPartial i (g ν) (q t) (deriv q t) t * (ddq t i - deriv (fun s ↦ dq s i) t) = 0) ∧
    ∃ (g : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ)
      (q dq ddq : ℝ → Fin 2 → ℝ) (t : ℝ),
      (∀ ν : Fin 1, ContDiffAt ℝ 2
        (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t)) ∧
      DifferentiableAt ℝ q t ∧
      DifferentiableAt ℝ (deriv q) t ∧
      DifferentiableAt ℝ dq t ∧
      IsRegularConstraint g (q t) (deriv q t) t ∧
      (∀ s, g 0 (q s) (deriv q s) s = 0) ∧
      (∀ s, SatisfiesCetaev g q dq s) ∧
      SatisfiesTotalVar g q dq ddq t ∧
      (∀ ν : Fin 1, ∑ i : Fin 2, lagrangianDeriv i (g ν) q t * dq t i = 0) ∧
      (∀ ν : Fin 1, ∑ i : Fin 2,
        velPartial i (g ν) (q t) (deriv q t) t * (ddq t i - deriv (fun s ↦ dq s i) t) = 0) ∧
      ¬ SatisfiesCommutation dq ddq t := by
  refine ⟨fun g q dq ddq t ν hg hq hdq_q hdq hcetaev htot hsum ↦
    section2_remark_velPartial_commutationError_eq_zero ν hg hq hdq_q hdq hcetaev htot hsum, ?_⟩
  let q : ℝ → Fin 2 → ℝ := fun _ ↦ 0
  let dq : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let ddq : ℝ → Fin 2 → ℝ := fun _ ↦ ![2, 0]
  have hg_cd : ∀ ν : Fin 1, ContDiffAt ℝ 2
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ coordOneVelConstraint ν p.1 p.2.1 p.2.2)
      (q 0, deriv q 0, 0) := fun _ ↦
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp (contDiff_fst.comp contDiff_snd)).contDiffAt
  have hdq_q : DifferentiableAt ℝ (deriv q) 0 := by
    rw [show deriv q = 0 from funext fun s ↦ deriv_const s _]
    exact differentiableAt_const _
  have hconstr : ∀ s : ℝ, coordOneVelConstraint 0 (q s) (deriv q s) s = 0 := fun s ↦ by
    have hdq0 : deriv q s = 0 := by
      change deriv (fun _ : ℝ ↦ (0 : Fin 2 → ℝ)) s = 0
      exact deriv_const s 0
    simp [coordOneVelConstraint, hdq0]
  have hcet : ∀ s : ℝ, SatisfiesCetaev coordOneVelConstraint q dq s :=
    fun s ↦ satisfiesCetaev_iff.mpr fun ν ↦ by
    obtain rfl := Subsingleton.elim ν 0
    rw [cetaevVar_apply, Fin.sum_univ_two,
      velPartial_coordOneVelConstraint, velPartial_coordOneVelConstraint]
    norm_num [dq]
  have htot : SatisfiesTotalVar coordOneVelConstraint q dq ddq 0 :=
    satisfiesTotalVar_iff.mpr fun ν ↦ by
    obtain rfl := Subsingleton.elim ν 0
    rw [totalVar_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      posPartial_coordOneVelConstraint, posPartial_coordOneVelConstraint,
      velPartial_coordOneVelConstraint, velPartial_coordOneVelConstraint]
    norm_num [dq, ddq]
  have hsum : ∀ ν : Fin 1,
      ∑ i : Fin 2, lagrangianDeriv i (coordOneVelConstraint ν) q 0 * dq 0 i = 0 := fun ν ↦ by
    obtain rfl := Subsingleton.elim ν 0
    rw [Fin.sum_univ_two, lagrangianDeriv_coordOneVelConstraint,
      lagrangianDeriv_coordOneVelConstraint]
    norm_num
  have herr : ∀ ν : Fin 1, ∑ i : Fin 2,
      velPartial i (coordOneVelConstraint ν) (q 0) (deriv q 0) 0 *
        (ddq 0 i - deriv (fun s ↦ dq s i) 0) = 0 := fun ν ↦ by
    obtain rfl := Subsingleton.elim ν 0
    rw [Fin.sum_univ_two, velPartial_coordOneVelConstraint, velPartial_coordOneVelConstraint]
    have h1 : (fun s : ℝ ↦ dq s 1) = fun _ ↦ (0 : ℝ) := rfl
    rw [h1, deriv_const]
    norm_num [ddq]
  have hncomm : ¬ SatisfiesCommutation dq ddq 0 := by
    intro hcomm
    have h0 := (satisfiesCommutation_iff.mp hcomm) 0
    have hdq0 : (fun s : ℝ ↦ dq s 0) = fun _ ↦ (1 : ℝ) := rfl
    rw [hdq0, deriv_const] at h0
    norm_num [ddq] at h0
  exact ⟨coordOneVelConstraint, q, dq, ddq, 0,
    hg_cd, differentiableAt_const _, hdq_q, differentiableAt_const _,
    isRegularConstraint_coordOneVelConstraint (q 0) (deriv q 0) 0,
    hconstr, hcet, htot, hsum, herr, hncomm⟩

end NecessaryCommutation

/-! ### The double assumption $(A)$ and $(B)$ -/

section DoubleAssumptionAB

variable {κ n : ℕ}

/-- Reduced transpositional identity under $(A)$ on a neighborhood of `t` and $(B)$ at `t`:
$\sum_i \partial_{\dot{q}_i} g_\nu (\delta\dot{q}_i - \frac{d}{dt}\delta q_i) =
\sum_i \mathcal{D}_i g_\nu\,\delta q_i$. -/
theorem section2_transpruleab
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ} (ν : Fin κ)
    (hg : ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t)
    (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s)
    (htot : SatisfiesTotalVar g q dq ddq t) :
    ∑ i : Fin n,
        velPartial i (g ν) (q t) (deriv q t) t * (ddq t i - deriv (fun s ↦ dq s i) t) =
      ∑ i : Fin n, lagrangianDeriv i (g ν) q t * dq t i := by
  have htr := transpositionalRule (ddq := ddq) hg hq hdq_q hdq
  rw [(satisfiesTotalVar_iff.mp htot) ν, deriv_cetaevVar_eq_zero hcetaev ν, sub_zero] at htr
  exact sub_eq_zero.mp htr.symm

/-- Under $(A)$ on a neighborhood of `t` and $(B)$ at `t`, the commutation relation $(C_0)$
implies $\sum_i \mathcal{D}_i g_\nu(q)(t)\,\delta q_i(t) = 0$. -/
theorem section2_prop2_2
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ} (ν : Fin κ)
    (hg : ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t)
    (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s)
    (htot : SatisfiesTotalVar g q dq ddq t)
    (hcomm : SatisfiesCommutation dq ddq t) :
    ∑ i : Fin n, lagrangianDeriv i (g ν) q t * dq t i = 0 := by
  rw [← section2_transpruleab ν hg hq hdq_q hdq hcetaev htot]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [sub_eq_zero.mpr ((satisfiesCommutation_iff.mp hcomm) i), mul_zero]

/-- Characterization of $\sum_i \mathcal{D}_i g_\nu\,\delta q_i = 0$ for all Četaev virtual
displacements $\delta q$: it holds if and only if
$\mathcal{D}_i g_\nu = \sum_{\mu} \varrho_\mu \partial_{\dot{q}_i} g_\mu$ for some multipliers
$\varrho : \mathrm{Fin}\,\kappa \to \mathbb{R}$. -/
theorem section2_prop2_3
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q : ℝ → Fin n → ℝ) (t : ℝ) (ν : Fin κ) :
    (∀ dq : Fin n → ℝ,
      (∀ μ : Fin κ, ∑ i : Fin n, velPartial i (g μ) (q t) (deriv q t) t * dq i = 0) →
        ∑ i : Fin n, lagrangianDeriv i (g ν) q t * dq i = 0) ↔
    ∃ ϱ : Fin κ → ℝ, ∀ i : Fin n, lagrangianDeriv i (g ν) q t =
      ∑ μ : Fin κ, ϱ μ * velPartial i (g μ) (q t) (deriv q t) t :=
  forall_cetaev_sum_lagrangianDeriv_eq_zero_iff_exists_multipliers g q t ν

/-- Under full-row-rank regularity `IsRegularConstraint`, the multipliers $\varrho_\mu$ in
$\mathcal{D}_i g_\nu = \sum_\mu \varrho_\mu \partial_{\dot{q}_i} g_\mu$ are unique. -/
theorem section2_prop2_3_unique
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ} (ν : Fin κ)
    (hreg : IsRegularConstraint g (q t) (deriv q t) t)
    (hperp : ∀ dq : Fin n → ℝ,
      (∀ μ : Fin κ, ∑ i : Fin n, velPartial i (g μ) (q t) (deriv q t) t * dq i = 0) →
        ∑ i : Fin n, lagrangianDeriv i (g ν) q t * dq i = 0) :
    ∃! ϱ : Fin κ → ℝ, ∀ i : Fin n, lagrangianDeriv i (g ν) q t =
      ∑ μ : Fin κ, ϱ μ * velPartial i (g μ) (q t) (deriv q t) t :=
  existsUnique_multipliers_of_isRegularConstraint ν hreg hperp

end DoubleAssumptionAB

/-! ### Geometric structure of displacements -/

section DisplacementGeometry

variable {κ n : ℕ}

/-- Matrix form of conditions $(A)$ and $(B)$: $(A) \iff B *ᵥ \delta q = 0$ and
$(B) \iff A *ᵥ \delta q + B *ᵥ \delta\dot{q} = 0$. -/
theorem section2_abvett_iff
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q dq ddq : ℝ → Fin n → ℝ) (t : ℝ) :
    (SatisfiesCetaev g q dq t ↔
      (velJacobian g (q t) (deriv q t) t).mulVec (dq t) = 0) ∧
    (SatisfiesTotalVar g q dq ddq t ↔
      (posJacobian g (q t) (deriv q t) t).mulVec (dq t) +
        (velJacobian g (q t) (deriv q t) t).mulVec (ddq t) = 0) := by
  constructor
  · rw [satisfiesCetaev_iff, funext_iff]
    refine forall_congr' fun ν ↦ ?_
    rw [cetaevVar_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
    simp only [velJacobian_apply]
  · rw [satisfiesTotalVar_iff, funext_iff]
    refine forall_congr' fun ν ↦ ?_
    rw [totalVar_apply, Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
      Pi.zero_apply]
    simp only [posJacobian_apply, velJacobian_apply]

/-- Under full-row-rank regularity, the Moore–Penrose pseudoinverse
`(velJacobian g q v t).pinv` is a canonical right inverse of `velJacobian g q v t`. -/
theorem section2_velJacobian_mul_pinv
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} (hreg : IsRegularConstraint g q v t) :
    velJacobian g q v t * (velJacobian g q v t).pinv = 1 := by
  let B : Matrix (Fin κ) (Fin n) ℝ := velJacobian g q v t
  have hu : IsUnit (B * Bᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card B).mpr
      (by simpa [Fintype.card_fin] using isRegularConstraint_iff.mp hreg)
  have hvec : Function.Injective B.vecMul :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective B).mp hu
  have hdet : IsUnit (B * Bᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  change B * B.pinv = 1
  rw [Matrix.pinv_eq_of_vecMul_injective hvec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]

private lemma mem_consistentVelAffine_iff_basis
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} {B_inv : Matrix (Fin n) (Fin κ) ℝ}
    (hB : velJacobian g q v t * B_inv = 1) (dq : Fin n → ℝ)
    {m : ℕ} (w : Basis (Fin m) ℝ (cetaevSubspace g q v t)) (u : Fin n → ℝ) :
    u ∈ consistentVelAffine g q v t dq ↔
      ∃ ψ : Fin m → ℝ,
        u = (∑ s : Fin m, ψ s • (w s : Fin n → ℝ)) -
          (B_inv * posJacobian g q v t).mulVec dq := by
  rw [mem_consistentVelAffine_iff_exists_rightInverse hB dq u]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨w.repr ⟨x, hx⟩, ?_⟩
    have hsum : (∑ s : Fin m, w.repr ⟨x, hx⟩ s • (w s : Fin n → ℝ)) = x := by
      have h := congrArg (cetaevSubspace g q v t).subtype (w.sum_repr ⟨x, hx⟩)
      simpa only [map_sum, map_smul, Submodule.coe_subtype] using h
    rw [hsum]
  · rintro ⟨ψ, rfl⟩
    refine ⟨∑ s : Fin m, ψ s • (w s : Fin n → ℝ), ?_, rfl⟩
    have hcoe : (∑ s : Fin m, ψ s • (w s : Fin n → ℝ)) =
        ((∑ s : Fin m, ψ s • w s : cetaevSubspace g q v t) : Fin n → ℝ) := by
      simp only [Submodule.coe_sum, Submodule.coe_smul]
    rw [hcoe]
    exact Submodule.coe_mem _

/-- Geometric structure of virtual displacements and velocity variations under
`IsRegularConstraint`:
1. `cetaevSubspace` has dimension `n - κ` and coincides with the orthogonal complement of the
   rows of `velJacobian`.
2. `consistentVelAffine` is nonempty with direction `cetaevSubspace` and is parametrized via
   any basis `{w_s}` of `cetaevSubspace` and any right inverse `B_inv` (and canonically via
   `(velJacobian g (q t) (deriv q t) t).pinv`). -/
theorem section2_prop2_4
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) (t : ℝ)
    (hκ : κ ≤ n) (hreg : IsRegularConstraint g (q t) (deriv q t) t) :
    (Module.finrank ℝ (cetaevSubspace g (q t) (deriv q t) t) = n - κ ∧
      ∀ w : Fin n → ℝ, w ∈ cetaevSubspace g (q t) (deriv q t) t ↔
        ∀ ν : Fin κ, dotProduct (fun i ↦ velPartial i (g ν) (q t) (deriv q t) t) w = 0) ∧
    (∀ dq : Fin n → ℝ,
      (consistentVelAffine g (q t) (deriv q t) t dq : Set (Fin n → ℝ)).Nonempty ∧
      (consistentVelAffine g (q t) (deriv q t) t dq).direction =
        cetaevSubspace g (q t) (deriv q t) t ∧
      (∀ (m : ℕ) (w : Basis (Fin m) ℝ (cetaevSubspace g (q t) (deriv q t) t))
        (B_inv : Matrix (Fin n) (Fin κ) ℝ),
        velJacobian g (q t) (deriv q t) t * B_inv = 1 →
        ∀ u : Fin n → ℝ, u ∈ consistentVelAffine g (q t) (deriv q t) t dq ↔
          ∃ ψ : Fin m → ℝ,
            u = (∑ s : Fin m, ψ s • (w s : Fin n → ℝ)) -
              (B_inv * posJacobian g (q t) (deriv q t) t).mulVec dq) ∧
      (∀ (m : ℕ) (w : Basis (Fin m) ℝ (cetaevSubspace g (q t) (deriv q t) t))
        (u : Fin n → ℝ),
        u ∈ consistentVelAffine g (q t) (deriv q t) t dq ↔
          ∃ ψ : Fin m → ℝ,
            u = (∑ s : Fin m, ψ s • (w s : Fin n → ℝ)) -
              ((velJacobian g (q t) (deriv q t) t).pinv *
                posJacobian g (q t) (deriv q t) t).mulVec dq)) := by
  refine ⟨⟨finrank_cetaevSubspace_eq hκ hreg,
    mem_cetaevSubspace_iff_dotProduct g (q t) (deriv q t) t⟩, fun dq ↦ ?_⟩
  refine ⟨consistentVelAffine_nonempty hreg dq, consistentVelAffine_direction_eq hreg dq,
    fun m w B_inv hB u ↦ mem_consistentVelAffine_iff_basis hB dq w u,
    fun m w u ↦ mem_consistentVelAffine_iff_basis (section2_velJacobian_mul_pinv hreg) dq w u⟩

/-- Matrix identity $D = \dot{B} - A$ for the constraint Lagrangian derivative matrix. -/
theorem section2_lagrangianDerivMatrix_eq
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q : ℝ → Fin n → ℝ) (t : ℝ) :
    lagrangianDerivMatrix g q t =
      Matrix.of (fun ν i ↦ deriv (fun s ↦ velJacobian g (q s) (deriv q s) s ν i) t) -
        posJacobian g (q t) (deriv q t) t :=
  lagrangianDerivMatrix_eq_deriv_velJacobian_sub_posJacobian g q t

/-- Matrix transpositional identity: under $(A)$ on a neighborhood of `t` and $(B)$ at `t`,
$B *ᵥ (\delta\dot{q}(t) - \frac{d}{dt}\delta q(t)) = D *ᵥ \delta q(t)$. -/
theorem section2_matrix_transpositionalRule
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hg : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t) (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s)
    (htot : SatisfiesTotalVar g q dq ddq t) :
    (velJacobian g (q t) (deriv q t) t).mulVec (ddq t - deriv dq t) =
      (lagrangianDerivMatrix g q t).mulVec (dq t) :=
  velJacobian_mulVec_commutationError_eq hg hq hdq_q hdq hcetaev htot

/-- Under $(A)$ on a neighborhood of `t` and $(B)$ at `t`:
(i) $(C_0)$ implies $D *ᵥ \delta q(t) = 0$;
(ii) $D *ᵥ \delta q(t) = 0$ implies $\delta\dot{q}(t) - \frac{d}{dt}\delta q(t) \in \ker B$;
(iii) $D *ᵥ \delta q(t) = 0$ implies $\frac{d}{dt}\delta q(t) \in \mathcal{A}_{\delta q}$. -/
theorem section2_prop2_5
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hg : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t) (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s)
    (htot : SatisfiesTotalVar g q dq ddq t) :
    (SatisfiesCommutation dq ddq t → (lagrangianDerivMatrix g q t).mulVec (dq t) = 0) ∧
    ((lagrangianDerivMatrix g q t).mulVec (dq t) = 0 →
      ddq t - deriv dq t ∈ cetaevSubspace g (q t) (deriv q t) t) ∧
    ((lagrangianDerivMatrix g q t).mulVec (dq t) = 0 →
      deriv dq t ∈ consistentVelAffine g (q t) (deriv q t) t (dq t)) :=
  ⟨lagrangianDerivMatrix_mulVec_eq_zero_of_commutation hg hq hdq_q hdq hcetaev htot,
   commutationError_mem_cetaevSubspace hg hq hdq_q hdq hcetaev htot,
   deriv_cetaev_mem_consistentVelAffine hg hq hdq_q hdq hcetaev⟩

/-- The affine subspace of velocity-derivative vectors $u \in \mathbb{R}^n$ satisfying the
time-differentiated Četaev consistency equation
$\dot{B}(q, t)\,\delta q + B(q, \dot{q}, t)\,u = 0$ (equivalently $B\,u = -\dot{B}\,\delta q$). -/
noncomputable def consistentDerivAffine
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) (t : ℝ) (dq : Fin n → ℝ) : AffineSubspace ℝ (Fin n → ℝ) where
  carrier := {u : Fin n → ℝ |
    (Matrix.of fun ν i ↦ deriv (fun s ↦ velJacobian g (q s) (deriv q s) s ν i) t).mulVec dq +
      (velJacobian g (q t) (deriv q t) t).mulVec u = 0}
  smul_vsub_vadd_mem' c u₁ u₂ u₃ hu₁ hu₂ hu₃ := by
    change (Matrix.of fun ν i ↦
        deriv (fun s ↦ velJacobian g (q s) (deriv q s) s ν i) t).mulVec dq +
      (velJacobian g (q t) (deriv q t) t).mulVec (c • (u₁ - u₂) + u₃) = 0
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]
    have hu₁' : (Matrix.of fun ν i ↦
        deriv (fun s ↦ velJacobian g (q s) (deriv q s) s ν i) t).mulVec dq +
      (velJacobian g (q t) (deriv q t) t).mulVec u₁ = 0 := hu₁
    have hu₂' : (Matrix.of fun ν i ↦
        deriv (fun s ↦ velJacobian g (q s) (deriv q s) s ν i) t).mulVec dq +
      (velJacobian g (q t) (deriv q t) t).mulVec u₂ = 0 := hu₂
    have h12 : (velJacobian g (q t) (deriv q t) t).mulVec u₁ -
        (velJacobian g (q t) (deriv q t) t).mulVec u₂ = 0 := by
      calc (velJacobian g (q t) (deriv q t) t).mulVec u₁ -
            (velJacobian g (q t) (deriv q t) t).mulVec u₂
          = ((Matrix.of fun ν i ↦
                deriv (fun s ↦ velJacobian g (q s) (deriv q s) s ν i) t).mulVec dq +
              (velJacobian g (q t) (deriv q t) t).mulVec u₁) -
            ((Matrix.of fun ν i ↦
                deriv (fun s ↦ velJacobian g (q s) (deriv q s) s ν i) t).mulVec dq +
              (velJacobian g (q t) (deriv q t) t).mulVec u₂) := by abel
        _ = 0 - 0 := by rw [hu₁', hu₂']
        _ = 0 := sub_zero 0
    rw [h12, smul_zero, zero_add]
    exact hu₃

theorem consistentDerivAffine_def
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) (t : ℝ) (dq : Fin n → ℝ) :
    (consistentDerivAffine g q t dq : Set (Fin n → ℝ)) =
      {u : Fin n → ℝ |
        (Matrix.of fun ν i ↦ deriv (fun s ↦ velJacobian g (q s) (deriv q s) s ν i) t).mulVec dq +
          (velJacobian g (q t) (deriv q t) t).mulVec u = 0} := by rfl

@[simp, grind =] theorem mem_consistentDerivAffine_iff
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) (t : ℝ) (dq u : Fin n → ℝ) :
    u ∈ consistentDerivAffine g q t dq ↔
      (Matrix.of fun ν i ↦ deriv (fun s ↦ velJacobian g (q s) (deriv q s) s ν i) t).mulVec dq +
        (velJacobian g (q t) (deriv q t) t).mulVec u = 0 := by rfl

/-- Under `IsRegularConstraint`, `consistentDerivAffine` is nonempty and parallel to
`consistentVelAffine`, sharing the same direction subspace `cetaevSubspace`. -/
theorem section2_consistentDerivAffine_nonempty_and_direction
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hreg : IsRegularConstraint g (q t) (deriv q t) t) (dq : Fin n → ℝ) :
    (consistentDerivAffine g q t dq : Set (Fin n → ℝ)).Nonempty ∧
      (consistentDerivAffine g q t dq).direction = cetaevSubspace g (q t) (deriv q t) t := by
  let B := velJacobian g (q t) (deriv q t) t
  let Bdot : Matrix (Fin κ) (Fin n) ℝ :=
    Matrix.of fun ν i ↦ deriv (fun s ↦ velJacobian g (q s) (deriv q s) s ν i) t
  have hB : B * B.pinv = 1 := section2_velJacobian_mul_pinv hreg
  have hne : (consistentDerivAffine g q t dq : Set (Fin n → ℝ)).Nonempty := by
    refine ⟨-(B.pinv * Bdot).mulVec dq, ?_⟩
    rw [SetLike.mem_coe, mem_consistentDerivAffine_iff]
    change Bdot.mulVec dq + B.mulVec (-(B.pinv * Bdot).mulVec dq) = 0
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hB, Matrix.one_mul,
      add_neg_cancel]
  refine ⟨hne, ?_⟩
  obtain ⟨u₀, hu₀⟩ := hne
  ext w
  rw [← AffineSubspace.vadd_mem_iff_mem_direction w hu₀, vadd_eq_add,
    mem_consistentDerivAffine_iff, mem_cetaevSubspace_iff, Matrix.mulVec_add]
  have hu₀' : Bdot.mulVec dq + B.mulVec u₀ = 0 := hu₀
  change Bdot.mulVec dq + (B.mulVec w + B.mulVec u₀) = 0 ↔ B.mulVec w = 0
  rw [add_left_comm, hu₀', add_zero]

/-- Along a Četaev variation field `dq` on a neighborhood of `t`, `deriv dq t` lies in
`consistentDerivAffine g q t (dq t)`. -/
theorem section2_deriv_cetaev_mem_consistentDerivAffine
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q dq : ℝ → Fin n → ℝ} {t : ℝ}
    (hg : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t) (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s) :
    deriv dq t ∈ consistentDerivAffine g q t (dq t) := by
  rw [mem_consistentDerivAffine_iff]
  ext ν
  simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have h0 : deriv (fun s ↦ cetaevVar (g ν) q dq s) t = 0 := deriv_cetaevVar_eq_zero hcetaev ν
  have hfun : (fun s ↦ cetaevVar (g ν) q dq s) =
      fun s ↦ ∑ i : Fin n, velPartial i (g ν) (q s) (deriv q s) s * dq s i := by
    ext s
    rw [cetaevVar_apply]
  have hderiv_sum :
      deriv (fun s ↦ ∑ i : Fin n, velPartial i (g ν) (q s) (deriv q s) s * dq s i) t =
        ∑ i : Fin n,
          (deriv (fun s ↦ velPartial i (g ν) (q s) (deriv q s) s) t * dq t i +
            velPartial i (g ν) (q t) (deriv q t) t * deriv (fun s ↦ dq s i) t) := by
    have hsum_hasDeriv : HasDerivAt
        (fun s ↦ ∑ i : Fin n, velPartial i (g ν) (q s) (deriv q s) s * dq s i)
        (∑ i : Fin n,
          (deriv (fun s ↦ velPartial i (g ν) (q s) (deriv q s) s) t * dq t i +
            velPartial i (g ν) (q t) (deriv q t) t * deriv (fun s ↦ dq s i) t)) t := by
      simpa only [Pi.mul_apply] using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
        (differentiableAt_velPartial_along i (hg ν) hq hdq_q).hasDerivAt.mul
          (differentiableAt_pi.mp hdq i).hasDerivAt)
    exact hsum_hasDeriv.deriv
  rw [hfun, hderiv_sum, Finset.sum_add_distrib] at h0
  refine Eq.trans ?_ h0
  simp only [velJacobian_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdqi : deriv (fun s ↦ dq s i) t = deriv dq t i :=
    ((hasFDerivAt_apply (𝕜 := ℝ) i (dq t)).comp_hasDerivAt t hdq.hasDerivAt).deriv
  rw [hdqi]

/-- When $D *ᵥ \delta q \neq 0$, the consistent velocity-variation affine subspace
$\{u \mid B\,u = -A\,\delta q\}$ (`consistentVelAffine`) and the time-differentiated Četaev
affine subspace $\{u \mid B\,u = -\dot{B}\,\delta q\}$ (`consistentDerivAffine`) are disjoint. -/
theorem section2_remark_disjoint_affine
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (dq : Fin n → ℝ)
    (hD : (lagrangianDerivMatrix g q t).mulVec dq ≠ 0) :
    Disjoint (consistentVelAffine g (q t) (deriv q t) t dq : Set (Fin n → ℝ))
      (consistentDerivAffine g q t dq : Set (Fin n → ℝ)) := by
  rw [Set.disjoint_left]
  intro u hu1 hu2
  rw [SetLike.mem_coe, mem_consistentVelAffine_iff] at hu1
  rw [SetLike.mem_coe, mem_consistentDerivAffine_iff] at hu2
  apply hD
  rw [section2_lagrangianDerivMatrix_eq, Matrix.sub_mulVec]
  have hu1' : (velJacobian g (q t) (deriv q t) t).mulVec u =
      -(posJacobian g (q t) (deriv q t) t).mulVec dq := eq_neg_of_add_eq_zero_right hu1
  have hu2' : (velJacobian g (q t) (deriv q t) t).mulVec u =
      -(Matrix.of fun ν i ↦
        deriv (fun s ↦ velJacobian g (q s) (deriv q s) s ν i) t).mulVec dq :=
    eq_neg_of_add_eq_zero_right hu2
  have heq : (Matrix.of fun ν i ↦
        deriv (fun s ↦ velJacobian g (q s) (deriv q s) s ν i) t).mulVec dq =
      (posJacobian g (q t) (deriv q t) t).mulVec dq :=
    neg_inj.mp (hu2'.symm.trans hu1')
  rw [heq, sub_self]

/-- Corollary: when $(A)$ holds on a neighborhood of `t` and $D *ᵥ \delta q(t) \neq 0$, the
consistent velocity-variation affine subspace and $\{\frac{d}{dt}\delta q(t)\}$ are disjoint. -/
theorem section2_remark_disjoint_singleton_of_cetaev
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q dq : ℝ → Fin n → ℝ} {t : ℝ}
    (hg : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t) (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s)
    (hD : (lagrangianDerivMatrix g q t).mulVec (dq t) ≠ 0) :
    Disjoint (consistentVelAffine g (q t) (deriv q t) t (dq t) : Set (Fin n → ℝ))
      {deriv dq t} := by
  have hmem : deriv dq t ∈ (consistentDerivAffine g q t (dq t) : Set (Fin n → ℝ)) :=
    section2_deriv_cetaev_mem_consistentDerivAffine hg hq hdq_q hdq hcetaev
  exact (section2_remark_disjoint_affine (dq t) hD).mono_right
    (Set.singleton_subset_iff.mpr hmem)

/-- Under transpositional matrix relation $(C)$ and the operative assumption
$\mathcal{D}_i g_\nu - \sum_j W_{ji}\,\partial_{\dot{q}_j} g_\nu = 0$, the reduced transpositional
pairing identity holds for every constraint index `ν`. -/
theorem section2_remark_llibre_implies_transpruleab
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hW : SatisfiesTranspositionalMatrix W dq ddq t)
    (hop : SatisfiesOperativeAssumption g W q t) :
    ∀ ν : Fin κ,
      ∑ i : Fin n,
          velPartial i (g ν) (q t) (deriv q t) t * (ddq t i - deriv (fun s ↦ dq s i) t) =
        ∑ i : Fin n, lagrangianDeriv i (g ν) q t * dq t i := by
  intro ν
  have h0 := sum_lagrangianDeriv_sub_transpositionalMatrix_eq_zero_of_operative hop (dq t) ν
  have h1 :
      (∑ i : Fin n,
        velPartial i (g ν) (q t) (deriv q t) t * (ddq t i - deriv (fun s ↦ dq s i) t)) =
      ∑ i : Fin n,
        (∑ j : Fin n, W j i * velPartial j (g ν) (q t) (deriv q t) t) * dq t i := by
    calc (∑ i : Fin n,
          velPartial i (g ν) (q t) (deriv q t) t * (ddq t i - deriv (fun s ↦ dq s i) t))
        = ∑ i : Fin n,
            velPartial i (g ν) (q t) (deriv q t) t * (∑ j : Fin n, W i j * dq t j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [(satisfiesTranspositionalMatrix_iff.mp hW) i]
      _ = ∑ i : Fin n, ∑ j : Fin n,
            (W i j * velPartial i (g ν) (q t) (deriv q t) t) * dq t j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = ∑ j : Fin n, ∑ i : Fin n,
            (W i j * velPartial i (g ν) (q t) (deriv q t) t) * dq t j := Finset.sum_comm
      _ = ∑ i : Fin n,
            (∑ j : Fin n, W j i * velPartial j (g ν) (q t) (deriv q t) t) * dq t i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
  rw [h1]
  have hsub :
      (∑ i : Fin n,
        (lagrangianDeriv i (g ν) q t -
          ∑ j : Fin n, W j i * velPartial j (g ν) (q t) (deriv q t) t) * dq t i) =
      (∑ i : Fin n, lagrangianDeriv i (g ν) q t * dq t i) -
        ∑ i : Fin n,
          (∑ j : Fin n, W j i * velPartial j (g ν) (q t) (deriv q t) t) * dq t i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

private def linearPosVelConstraint : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ :=
  fun _ q v _ ↦ v 0 - q 1

private lemma velPartial_linearPosVelConstraint (i : Fin 2) (q v : Fin 2 → ℝ) (t : ℝ) :
    velPartial i (linearPosVelConstraint 0) q v t = if i = 0 then 1 else 0 := by
  rw [velPartial_apply]
  change partialDeriv i (fun v' : Fin 2 → ℝ ↦ v' 0 - q 1) v = _
  rw [partialDeriv_sub i (differentiableAt_pi.mp differentiableAt_id 0) (differentiableAt_const _),
    partialDeriv_const, sub_zero]
  fin_cases i
  · change partialDeriv 0 (fun v' : Fin 2 → ℝ ↦ v' 0) v = _
    rw [partialDeriv_coord_self]; simp
  · change partialDeriv 1 (fun v' : Fin 2 → ℝ ↦ v' 0) v = _
    rw [partialDeriv_coord_of_ne (by decide)]; simp

private lemma posPartial_linearPosVelConstraint (i : Fin 2) (q v : Fin 2 → ℝ) (t : ℝ) :
    posPartial i (linearPosVelConstraint 0) q v t = if i = 1 then -1 else 0 := by
  rw [posPartial_apply]
  change partialDeriv i (fun q' : Fin 2 → ℝ ↦ v 0 - q' 1) q = _
  rw [partialDeriv_sub i (differentiableAt_const _) (differentiableAt_pi.mp differentiableAt_id 1),
    partialDeriv_const, zero_sub]
  fin_cases i
  · change -partialDeriv 0 (fun q' : Fin 2 → ℝ ↦ q' 1) q = _
    rw [partialDeriv_coord_of_ne (by decide)]; simp
  · change -partialDeriv 1 (fun q' : Fin 2 → ℝ ↦ q' 1) q = _
    rw [partialDeriv_coord_self]; simp

private lemma lagrangianDeriv_linearPosVelConstraint (i : Fin 2) (q : ℝ → Fin 2 → ℝ) (t : ℝ) :
    lagrangianDeriv i (linearPosVelConstraint 0) q t = if i = 1 then 1 else 0 := by
  rw [lagrangianDeriv_apply, posPartial_linearPosVelConstraint]
  have hvel : (fun s ↦ velPartial i (linearPosVelConstraint 0) (q s) (deriv q s) s) =
      fun _ ↦ if i = 0 then (1 : ℝ) else 0 :=
    funext fun s ↦ velPartial_linearPosVelConstraint i (q s) (deriv q s) s
  rw [hvel, deriv_const]
  fin_cases i <;> norm_num

/-- Comparison with the $\kappa \times n$ operative assumption under $(AB)$ and $(C)$:
`SatisfiesOperativeAssumption g W q t` implies the transpositional pairing identity, while the
converse fails when $\kappa < n$, witnessed on $\mathbb{R}^2$ ($\kappa = 1 < 2 = n$). -/
theorem section2_remark_llibre_comparison :
    (∀ {κ n : ℕ} (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
      (W : Matrix (Fin n) (Fin n) ℝ) (q dq ddq : ℝ → Fin n → ℝ) (t : ℝ),
      (∀ ν : Fin κ, ContDiffAt ℝ 2
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t)) →
      DifferentiableAt ℝ q t → DifferentiableAt ℝ (deriv q) t → DifferentiableAt ℝ dq t →
      (∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s) → SatisfiesTotalVar g q dq ddq t →
      SatisfiesTranspositionalMatrix W dq ddq t → SatisfiesOperativeAssumption g W q t →
      ∀ ν : Fin κ,
        ∑ i : Fin n,
            velPartial i (g ν) (q t) (deriv q t) t * (ddq t i - deriv (fun s ↦ dq s i) t) =
          ∑ i : Fin n, lagrangianDeriv i (g ν) q t * dq t i) ∧
    ∃ (g : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ)
      (W : Matrix (Fin 2) (Fin 2) ℝ) (q dq ddq : ℝ → Fin 2 → ℝ) (t : ℝ),
      (∀ ν : Fin 1, ContDiffAt ℝ 2
        (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t)) ∧
      DifferentiableAt ℝ q t ∧
      DifferentiableAt ℝ (deriv q) t ∧
      DifferentiableAt ℝ dq t ∧
      IsRegularConstraint g (q t) (deriv q t) t ∧
      (∀ s, g 0 (q s) (deriv q s) s = 0) ∧
      dq t ≠ 0 ∧
      (∀ s, SatisfiesCetaev g q dq s) ∧
      SatisfiesTotalVar g q dq ddq t ∧
      SatisfiesTranspositionalMatrix W dq ddq t ∧
      (∀ ν : Fin 1,
        ∑ i : Fin 2,
            velPartial i (g ν) (q t) (deriv q t) t * (ddq t i - deriv (fun s ↦ dq s i) t) =
          ∑ i : Fin 2, lagrangianDeriv i (g ν) q t * dq t i) ∧
      ¬ SatisfiesOperativeAssumption g W q t := by
  refine ⟨fun g W q dq ddq t _ _ _ _ _ _ hW hop ↦
    section2_remark_llibre_implies_transpruleab hW hop, ?_⟩
  let q : ℝ → Fin 2 → ℝ := fun _ ↦ 0
  let dq : ℝ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  let ddq : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  have hg_cd : ∀ ν : Fin 1, ContDiffAt ℝ 2
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ linearPosVelConstraint ν p.1 p.2.1 p.2.2)
      (q 0, deriv q 0, 0) := fun _ ↦
    (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp (contDiff_fst.comp contDiff_snd)).sub
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_fst)).contDiffAt
  have hdq_q : DifferentiableAt ℝ (deriv q) 0 := by
    rw [show deriv q = 0 from funext fun s ↦ deriv_const s _]
    exact differentiableAt_const _
  have hreg : IsRegularConstraint linearPosVelConstraint (q 0) (deriv q 0) 0 := by
    rw [isRegularConstraint_iff]
    refine le_antisymm
      (velJacobian linearPosVelConstraint (q 0) (deriv q 0) 0).rank_le_card_height ?_
    let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    have hmul : velJacobian linearPosVelConstraint (q 0) (deriv q 0) 0 * G = 1 := by
      ext ν μ
      obtain rfl := Subsingleton.elim ν 0
      obtain rfl := Subsingleton.elim μ 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, velJacobian_apply, velJacobian_apply,
        velPartial_linearPosVelConstraint, velPartial_linearPosVelConstraint, Matrix.one_apply_eq]
      norm_num [G]
    calc 1 = Fintype.card (Fin 1) := (Fintype.card_fin 1).symm
      _ = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := Matrix.rank_one.symm
      _ = (velJacobian linearPosVelConstraint (q 0) (deriv q 0) 0 * G).rank := by rw [hmul]
      _ ≤ (velJacobian linearPosVelConstraint (q 0) (deriv q 0) 0).rank :=
        Matrix.rank_mul_le_left _ _
  have hconstr : ∀ s : ℝ, linearPosVelConstraint 0 (q s) (deriv q s) s = 0 := fun s ↦ by
    have hdq0 : deriv q s = 0 := by
      change deriv (fun _ : ℝ ↦ (0 : Fin 2 → ℝ)) s = 0
      exact deriv_const s 0
    simp [linearPosVelConstraint, q, hdq0]
  have hdq_ne : dq 0 ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    norm_num [dq] at h1
  have hcet : ∀ s : ℝ, SatisfiesCetaev linearPosVelConstraint q dq s :=
    fun s ↦ satisfiesCetaev_iff.mpr fun ν ↦ by
    obtain rfl := Subsingleton.elim ν 0
    rw [cetaevVar_apply, Fin.sum_univ_two,
      velPartial_linearPosVelConstraint, velPartial_linearPosVelConstraint]
    norm_num [dq]
  have htot : SatisfiesTotalVar linearPosVelConstraint q dq ddq 0 :=
    satisfiesTotalVar_iff.mpr fun ν ↦ by
    obtain rfl := Subsingleton.elim ν 0
    rw [totalVar_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      posPartial_linearPosVelConstraint, posPartial_linearPosVelConstraint,
      velPartial_linearPosVelConstraint, velPartial_linearPosVelConstraint]
    norm_num [dq, ddq]
  have hW : SatisfiesTranspositionalMatrix W dq ddq 0 :=
    satisfiesTranspositionalMatrix_iff.mpr fun i ↦ by
    fin_cases i <;> dsimp
    · have h0 : (fun s : ℝ ↦ dq s 0) = fun _ ↦ (0 : ℝ) := rfl
      rw [h0, deriv_const, Fin.sum_univ_two]
      norm_num [ddq, W, dq]
    · have h1 : (fun s : ℝ ↦ dq s 1) = fun _ ↦ (1 : ℝ) := rfl
      rw [h1, deriv_const, Fin.sum_univ_two]
      norm_num [ddq, W, dq]
  have hpair : ∀ ν : Fin 1, ∑ i : Fin 2,
      velPartial i (linearPosVelConstraint ν) (q 0) (deriv q 0) 0 *
        (ddq 0 i - deriv (fun s ↦ dq s i) 0) =
      ∑ i : Fin 2, lagrangianDeriv i (linearPosVelConstraint ν) q 0 * dq 0 i := fun ν ↦ by
    obtain rfl := Subsingleton.elim ν 0
    rw [Fin.sum_univ_two, Fin.sum_univ_two,
      velPartial_linearPosVelConstraint, velPartial_linearPosVelConstraint,
      lagrangianDeriv_linearPosVelConstraint, lagrangianDeriv_linearPosVelConstraint]
    have h0 : (fun s : ℝ ↦ dq s 0) = fun _ ↦ (0 : ℝ) := rfl
    rw [h0, deriv_const]
    norm_num [dq, ddq]
  have hnop : ¬ SatisfiesOperativeAssumption linearPosVelConstraint W q 0 := by
    intro hop
    have h00 := (satisfiesOperativeAssumption_iff.mp hop) 0 0
    rw [Fin.sum_univ_two, lagrangianDeriv_linearPosVelConstraint,
      velPartial_linearPosVelConstraint, velPartial_linearPosVelConstraint] at h00
    norm_num [W] at h00
  exact ⟨linearPosVelConstraint, W, q, dq, ddq, 0,
    hg_cd, differentiableAt_const _, hdq_q, differentiableAt_const _,
    hreg, hconstr, hdq_ne, hcet, htot, hW, hpair, hnop⟩

end DisplacementGeometry

/-! ### Explicit constraints and partial commutation $(C_1)$ -/

section ExplicitPartialCommutation

variable {m κ : ℕ}

/-- Explicit transpositional relation for dependent coordinates `Fin.natAdd m ν` under $(A)$ on
a neighborhood of `t` and $(B)$ at `t`. -/
theorem section2_explicit_transpruleab
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (ν : Fin κ) {q dq ddq : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hα : ∀ μ : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α μ p.1 p.2.1 p.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t)
    (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev (explicitConstraint α) q dq s)
    (htot : SatisfiesTotalVar (explicitConstraint α) q dq ddq t) :
    ddq t (Fin.natAdd m ν) - deriv (fun s ↦ dq s (Fin.natAdd m ν)) t =
      ∑ r : Fin m, partialDeriv r (fun v' ↦ α ν (q t) v' t) (projFirst m κ (deriv q t)) *
        (ddq t (Fin.castAdd κ r) - deriv (fun s ↦ dq s (Fin.castAdd κ r)) t) -
      ∑ r : Fin m,
        ((deriv (fun s ↦ partialDeriv r (fun v' ↦ α ν (q s) v' s) (projFirst m κ (deriv q s))) t -
          partialDeriv (Fin.castAdd κ r)
            (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t)) -
          ∑ μ : Fin κ,
            partialDeriv (Fin.natAdd m μ)
              (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) *
              partialDeriv r (fun v' ↦ α μ (q t) v' t) (projFirst m κ (deriv q t))) *
          dq t (Fin.castAdd κ r) := by
  have htr := transpositionalRule_explicitConstraint α (ddq := ddq) (hα ν) hq hdq_q hdq
  have hderiv0 : deriv (fun s ↦ cetaevVar (explicitConstraint α ν) q dq s) t = 0 :=
    deriv_cetaevVar_eq_zero hcetaev ν
  rw [(satisfiesTotalVar_iff.mp htot) ν, hderiv0, sub_zero] at htr
  have hdq_nat : ∀ μ : Fin κ, dq t (Fin.natAdd m μ) =
      ∑ r : Fin m, partialDeriv r (fun v' ↦ α μ (q t) v' t) (projFirst m κ (deriv q t)) *
        dq t (Fin.castAdd κ r) := fun μ ↦ by
    have hc := (satisfiesCetaev_iff.mp hcetaev.self_of_nhds) μ
    rw [cetaevVar_explicitConstraint α
      (eventually_differentiableAt_explicit_vel (hα μ) hq hdq_q).self_of_nhds,
      sub_eq_zero] at hc
    exact hc
  have hswap :
      (∑ μ : Fin κ,
        partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) *
          dq t (Fin.natAdd m μ)) =
      ∑ r : Fin m,
        (∑ μ : Fin κ,
          partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) *
            partialDeriv r (fun v' ↦ α μ (q t) v' t) (projFirst m κ (deriv q t))) *
          dq t (Fin.castAdd κ r) := by
    simp only [hdq_nat, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hswap] at htr
  have hcomb :
      (∑ r : Fin m,
        ((deriv (fun s ↦ partialDeriv r (fun v' ↦ α ν (q s) v' s) (projFirst m κ (deriv q s))) t -
          partialDeriv (Fin.castAdd κ r)
            (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t)) -
          ∑ μ : Fin κ,
            partialDeriv (Fin.natAdd m μ)
              (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) *
              partialDeriv r (fun v' ↦ α μ (q t) v' t) (projFirst m κ (deriv q t))) *
          dq t (Fin.castAdd κ r)) =
      (∑ r : Fin m,
        (deriv (fun s ↦ partialDeriv r (fun v' ↦ α ν (q s) v' s) (projFirst m κ (deriv q s))) t -
          partialDeriv (Fin.castAdd κ r)
            (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t)) *
          dq t (Fin.castAdd κ r)) -
      (∑ r : Fin m,
        (∑ μ : Fin κ,
          partialDeriv (Fin.natAdd m μ)
            (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) *
            partialDeriv r (fun v' ↦ α μ (q t) v' t) (projFirst m κ (deriv q t))) *
          dq t (Fin.castAdd κ r)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ sub_mul _ _ _
  rw [hcomb]
  linarith

/-- Simplification of the explicit transpositional relation under $(A)$, $(B)$, and partial
commutation $(C_1)$ on the first `m` independent coordinates. -/
theorem section2_explicit_treabc1
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (ν : Fin κ) {q dq ddq : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hα : ∀ μ : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α μ p.1 p.2.1 p.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t)
    (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev (explicitConstraint α) q dq s)
    (htot : SatisfiesTotalVar (explicitConstraint α) q dq ddq t)
    (hC1 : SatisfiesPartialCommutation m dq ddq t) :
    ddq t (Fin.natAdd m ν) - deriv (fun s ↦ dq s (Fin.natAdd m ν)) t =
      -∑ r : Fin m,
        ((deriv (fun s ↦ partialDeriv r (fun v' ↦ α ν (q s) v' s) (projFirst m κ (deriv q s))) t -
          partialDeriv (Fin.castAdd κ r)
            (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t)) -
          ∑ μ : Fin κ,
            partialDeriv (Fin.natAdd m μ)
              (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) *
              partialDeriv r (fun v' ↦ α μ (q t) v' t) (projFirst m κ (deriv q t))) *
          dq t (Fin.castAdd κ r) := by
  have herr := section2_explicit_transpruleab α ν hα hq hdq_q hdq hcetaev htot
  have h0 : ∀ r : Fin m, ddq t (Fin.castAdd κ r) - deriv (fun s ↦ dq s (Fin.castAdd κ r)) t = 0 :=
    fun r ↦ sub_eq_zero.mpr ((satisfiesPartialCommutation_iff m).mp hC1 r)
  simp only [h0, mul_zero, Finset.sum_const_zero, zero_sub] at herr
  exact herr

/-- Under $(A)$ on a neighborhood of `t`, $(B)$ at `t`, and partial commutation $(C_1)$ at `t`,
the dependent-variable commutation relations $\delta\dot{q}_{m+\nu} = \frac{d}{dt}\delta q_{m+\nu}$
hold for all `ν : Fin κ` if and only if
$\sum_i \mathcal{D}_i g_\nu(q)(t)\,\delta q_i(t) = 0$ for all `ν : Fin κ`. -/
theorem section2_prop2_6
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q dq ddq : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hα : ∀ μ : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α μ p.1 p.2.1 p.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t)
    (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev (explicitConstraint α) q dq s)
    (htot : SatisfiesTotalVar (explicitConstraint α) q dq ddq t)
    (hC1 : SatisfiesPartialCommutation m dq ddq t) :
    (∀ ν : Fin κ, ddq t (Fin.natAdd m ν) = deriv (fun s ↦ dq s (Fin.natAdd m ν)) t) ↔
      ∀ ν : Fin κ,
        ∑ i : Fin (m + κ), lagrangianDeriv i (explicitConstraint α ν) q t * dq t i = 0 := by
  have hmat := velJacobian_mulVec_commutationError_coord_eq
    (fun μ i ↦ differentiableAt_velPartial_along i
      (contDiffAt_explicitConstraint (hα μ)) hq hdq_q)
    (differentiableAt_pi.mp hdq) hcetaev htot
  refine forall_congr' fun ν ↦ ?_
  have hν := congrFun hmat ν
  simp only [Matrix.mulVec, dotProduct, velJacobian_apply, lagrangianDerivMatrix_apply] at hν
  rw [Fin.sum_univ_add] at hν
  have hC1' : ∀ r : Fin m,
      ddq t (Fin.castAdd κ r) - deriv (fun s ↦ dq s (Fin.castAdd κ r)) t = 0 :=
    fun r ↦ sub_eq_zero.mpr ((satisfiesPartialCommutation_iff m).mp hC1 r)
  simp only [hC1', mul_zero, Finset.sum_const_zero, zero_add] at hν
  have hev := eventually_differentiableAt_explicit_vel (hα ν) hq hdq_q
  rw [sum_velPartial_explicitConstraint_natAdd hev.self_of_nhds
    (fun μ ↦ ddq t (Fin.natAdd m μ) - deriv (fun s ↦ dq s (Fin.natAdd m μ)) t)] at hν
  rw [← hν, sub_eq_zero]

end ExplicitPartialCommutation

end Papers.arxiv_2601_00032

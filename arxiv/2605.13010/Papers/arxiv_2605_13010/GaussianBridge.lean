module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilie Huang, Xun Yu Zhou, "Image AID via
   continuous-time reinforcement learning", arXiv:2605.13010 (v2),
   https://arxiv.org/abs/2605.13010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13010.Formulation
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Auxiliary Gaussian Bridge for Amortized Inpainting with Diffusion (AID)

This module formalizes the auxiliary randomized Gaussian control formulation and the exact
optimizer-preserving equivalence bridge from Section 3 and Appendices A–C of Huang and Zhou
(`arXiv:2605.13010v2`).

## Main declarations

* `Papers.arxiv_2605_13010.auxCovMatrix` and `Papers.arxiv_2605_13010.gaussianPolicy`:
  isotropic exploration covariance $\frac{2\lambda}{\beta d} I$ and Gaussian feedback policy
  $\pi^{(\lambda)}(\cdot \mid t, x; \xi) = \mathcal{N}(\mu(t, x; \xi), \frac{2\lambda}{\beta d} I)$
  defined on `ProbabilityTheory.multivariateGaussian`.
* `Papers.arxiv_2605_13010.integral_gaussianPolicy_id` and
  `Papers.arxiv_2605_13010.integral_gaussianPolicy_quad`: exact Gaussian first- and
  second-moment identities $\int a\,\mathrm{d}\pi^{(\lambda)}(a) = \mu$ and
  $\int \frac{\beta}{2}\|a\|^2\,\mathrm{d}\pi^{(\lambda)}(a) = \frac{\beta}{2}\|\mu\|^2 + \lambda$.
* `Papers.arxiv_2605_13010.auxCost`, `Papers.arxiv_2605_13010.auxValue`, and
  `Papers.arxiv_2605_13010.IsClassicalAuxHJB`: centered auxiliary Gaussian objective
  $J^{\pi^{(\lambda)}}$, auxiliary value function $V^{(\lambda)}$, and auxiliary HJB PDE.
* `Papers.arxiv_2605_13010.value_shift`: centered value shift
  $V^{(\lambda)}(t, x; \xi) = V(t, x; \xi) - \lambda t$.
* `Papers.arxiv_2605_13010.policy_sufficiency`: sufficiency theorem proving that
  $\pi^{(\lambda),*} = \mathcal{N}(u^*, \frac{2\lambda}{\beta d} I)$ is optimal for the
  auxiliary Gaussian problem and $u^* = -\frac{1}{\beta}\nabla_x V$ solves the deterministic
  AID problem.
* `Papers.arxiv_2605_13010.policy_necessity`: necessity theorem proving that any optimal
  auxiliary Gaussian policy recovers $u^*$ through its mean field.

## Source correspondence

* Section 3 (`sec:bridge`, `eq:aux_value`, `eq:aux_hjb`, `eq:aux_terminal`, `lem:value_shift`,
  `thm:policy_sufficiency`, `eq:pi_star`, `thm:policy_necessity`) and Appendices A–C
  (`app:proof_value_shift`, `app:proof_policy`, `app:proof_learning_equivalence`) of
  `main.tex` (`arXiv:2605.13010v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2605_13010

section GaussianPolicies

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Isotropic exploration covariance matrix `(2 * lam / (β * d)) • I` for the auxiliary Gaussian
policy class `Π^{(λ)}(ξ)`. -/
def auxCovMatrix (β lam : ℝ) : Matrix ι ι ℝ :=
  ((2 * lam) / (β * Fintype.card ι)) • (1 : Matrix ι ι ℝ)

theorem auxCovMatrix_def (β lam : ℝ) :
    auxCovMatrix (ι := ι) β lam = ((2 * lam) / (β * Fintype.card ι)) • (1 : Matrix ι ι ℝ) := by
  unfold auxCovMatrix; rfl

/-- Positive semidefiniteness of `auxCovMatrix β lam` when `0 < β` and `0 ≤ lam`. -/
theorem auxCovMatrix_posSemidef {β lam : ℝ} (hβ : 0 < β) (hlam : 0 ≤ lam) :
    (auxCovMatrix (ι := ι) β lam).PosSemidef := by
  have hc : 0 ≤ (2 * lam) / (β * Fintype.card ι) := by positivity
  exact Matrix.PosSemidef.one.smul hc

/-- Positive definiteness of `auxCovMatrix β lam` when `0 < β`, `0 < lam`, and `Nonempty ι`. -/
theorem auxCovMatrix_posDef [Nonempty ι] {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    (auxCovMatrix (ι := ι) β lam).PosDef := by
  have hc : 0 < (2 * lam) / (β * Fintype.card ι) := by positivity
  exact Matrix.PosDef.one.smul hc

/-- Auxiliary Gaussian feedback policy slice
`π^{(λ)}(· | t, x; ξ) := 𝒩(μ(t, x; ξ), (2 * lam / (β * d)) I)`. -/
def gaussianPolicy (μ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (β lam : ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.multivariateGaussian (μ t x) (auxCovMatrix β lam)

/-- First-moment identity for the Gaussian policy: `∫ a, a dπ^{(λ)}(a | t, x) = μ(t, x)`. -/
@[simp]
theorem integral_gaussianPolicy_id (μ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (β lam : ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    ∫ a, a ∂(gaussianPolicy μ β lam t x) = μ t x :=
  ProbabilityTheory.integral_id_multivariateGaussian

/-- Exact Gaussian quadratic running-cost identity (Appendix B):
`∫ (β / 2) ‖a‖^2 d𝒩(m, (2 * lam / (β * d)) I)(a) = (β / 2) ‖m‖^2 + lam`. -/
theorem integral_gaussianPolicy_quad [Nonempty ι] {β lam : ℝ} (hβ : 0 < β) (hlam : 0 ≤ lam)
    (m : EuclideanSpace ℝ ι) :
    ∫ a, (β / 2) * ‖a‖ ^ 2 ∂(ProbabilityTheory.multivariateGaussian m (auxCovMatrix β lam)) =
      (β / 2) * ‖m‖ ^ 2 + lam := by
  let P := ProbabilityTheory.multivariateGaussian m (auxCovMatrix β lam)
  have hS : (auxCovMatrix (ι := ι) β lam).PosSemidef := auxCovMatrix_posSemidef hβ hlam
  have hid2 : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 P :=
    IsGaussian.memLp_two_id
  have hcoord_mem : ∀ i : ι, MemLp (fun a : EuclideanSpace ℝ ι ↦ a i) 2 P := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp_memLp' hid2
  have hcoord_sq : ∀ i : ι,
      ∫ a, (a i) ^ 2 ∂P = (m i) ^ 2 + (2 * lam) / (β * Fintype.card ι) := by
    intro i
    have hvar_eq := ProbabilityTheory.variance_eq_sub (hcoord_mem i)
    simp only [Pi.pow_apply] at hvar_eq
    have hvar_val := ProbabilityTheory.variance_eval_multivariateGaussian (μ := m) hS i
    have hmean : ∫ a, a i ∂P = m i := by
      have hcomm := (EuclideanSpace.proj i).integral_comp_id_comm
        (IsGaussian.integrable_id (μ := P))
      dsimp only [P] at hcomm ⊢
      exact hcomm.trans (by rw [ProbabilityTheory.integral_id_multivariateGaussian]; rfl)
    have hSii : (auxCovMatrix (ι := ι) β lam) i i = (2 * lam) / (β * Fintype.card ι) := by
      simp [auxCovMatrix]
    rw [hvar_val, hSii, hmean] at hvar_eq
    linarith
  have hsum_int : ∀ s : Finset ι,
      Integrable (fun a : EuclideanSpace ℝ ι ↦ ∑ i ∈ s, (a i) ^ 2) P ∧
      ∫ a, (∑ i ∈ s, (a i) ^ 2) ∂P = ∑ i ∈ s, ∫ a, (a i) ^ 2 ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      refine ⟨(hcoord_mem k).integrable_sq.add ih.1, ?_⟩
      rw [integral_add (hcoord_mem k).integrable_sq ih.1, ih.2]
  have hnorm_int : ∫ a, ‖a‖ ^ 2 ∂P =
      ‖m‖ ^ 2 + (Fintype.card ι : ℝ) * ((2 * lam) / (β * Fintype.card ι)) := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [(hsum_int Finset.univ).2]
    simp_rw [hcoord_sq]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [integral_const_mul, hnorm_int]
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hβ.ne', hd]

/-- Relaxed drift induced by the Gaussian policy `π^{(λ)}` with mean field `μ`:
`b(r, z) + ∫ a dπ^{(λ)}(a | r, z) = b(r, z) + μ(r, z)`. -/
def relaxedDrift (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (μ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (β lam : ℝ) (r : ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  b r z + ∫ a, a ∂(gaussianPolicy μ β lam r z)

@[simp]
theorem relaxedDrift_eq (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (μ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (β lam : ℝ) :
    relaxedDrift b μ β lam = fun r z ↦ b r z + μ r z := by
  ext r z : 2
  simp [relaxedDrift]

/-- Centered randomized auxiliary objective
`J^{π^{(λ)}}(t, x; ξ) := Ψ̄(x^μ(T)) - λ T + ∫_t^T (∫ (β / 2) ‖a‖^2 dπ^{(λ)}(a | r, x^μ(r))) dr`. -/
def auxCost (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (psiBar : EuclideanSpace ℝ ι → ℝ) (T β lam : ℝ)
    (μ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  psiBar (controlTraj b T μ t x T) - lam * T +
    ∫ r in t..T,
      ∫ a, (β / 2) * ‖a‖ ^ 2 ∂(gaussianPolicy μ β lam r (controlTraj b T μ t x r))

/-- Reduction of the centered auxiliary objective to `J^μ(t, x) - λ t` via the Gaussian
second-moment identity (Appendix B, `eq:appendix_J_pi_rewrite`). -/
theorem auxCost_eq_detCost_sub [Nonempty ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {psiBar : EuclideanSpace ℝ ι → ℝ} {T β lam : ℝ}
    (hβ : 0 < β) (hlam : 0 ≤ lam)
    {μ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hμ : IsAdmissibleControl b T μ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : EuclideanSpace ℝ ι) :
    auxCost b psiBar T β lam μ t x = detCost b psiBar T β μ t x - lam * t := by
  have hspec := controlTraj_spec hμ ht x
  have hint_u : IntervalIntegrable
      (fun r ↦ (β / 2) * ‖μ r (controlTraj b T μ t x r)‖ ^ 2) volume t T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.2]
    exact continuousOn_const.mul (hspec.2.norm.pow 2)
  unfold auxCost gaussianPolicy
  rw [detCost_def]
  simp_rw [integral_gaussianPolicy_quad hβ hlam]
  rw [intervalIntegral.integral_add hint_u continuousOn_const.intervalIntegrable,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Auxiliary value function `V^{(λ)}(t, x; ξ) := inf_{π^{(λ)} ∈ Π^{(λ)}(ξ)} J^{π^{(λ)}}(t, x; ξ)`
parameterized over admissible Gaussian policy mean fields `μ`. -/
def auxValue (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (psiBar : EuclideanSpace ℝ ι → ℝ) (T β lam : ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  sInf {v : ℝ | ∃ μ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
    IsAdmissibleControl b T μ ∧ v = auxCost b psiBar T β lam μ t x}

end GaussianPolicies

section AuxiliaryHJB

variable {ι : Type*} [Fintype ι]

/-- Auxiliary HJB Hamiltonian `H^{(λ)}(g, b₀, μ) := ⟪g, b₀ + μ⟫ + (β / 2) ‖μ‖^2 + λ`. -/
def auxHamiltonian (β lam : ℝ) (g b₀ μ : EuclideanSpace ℝ ι) : ℝ :=
  ⟪g, b₀ + μ⟫ + (β / 2) * ‖μ‖ ^ 2 + lam

theorem auxHamiltonian_eq_detHamiltonian_add (β lam : ℝ) (g b₀ μ : EuclideanSpace ℝ ι) :
    auxHamiltonian β lam g b₀ μ = detHamiltonian β g b₀ μ + lam := by
  rw [auxHamiltonian, detHamiltonian_def]

/-- Infimum of the auxiliary Hamiltonian over `μ ∈ ℝ^d`. -/
theorem sInf_range_auxHamiltonian {β : ℝ} (hβ : 0 < β) (lam : ℝ)
    (g b₀ : EuclideanSpace ℝ ι) :
    sInf (Set.range (auxHamiltonian β lam g b₀)) =
      ⟪g, b₀⟫ - (1 / (2 * β)) * ‖g‖ ^ 2 + lam := by
  apply le_antisymm
  · apply csInf_le ⟨⟪g, b₀⟫ - (1 / (2 * β)) * ‖g‖ ^ 2 + lam, ?_⟩
    · refine ⟨detOptimalControlAt β g, ?_⟩
      rw [auxHamiltonian_eq_detHamiltonian_add,
        (detHamiltonian_eq_min_iff hβ g b₀ _).mpr rfl]
    · rintro _ ⟨μ, rfl⟩
      rw [auxHamiltonian_eq_detHamiltonian_add]
      linarith [detHamiltonian_ge hβ g b₀ μ]
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨μ, rfl⟩
    rw [auxHamiltonian_eq_detHamiltonian_add]
    linarith [detHamiltonian_ge hβ g b₀ μ]

/-- Classical solution predicate for the centered auxiliary HJB equation
`V^{(λ)}_t(t, x) + inf_{μ ∈ ℝ^d} { ⟪∇_x V^{(λ)}(t, x), b(t, x) + μ⟫ + (β / 2) ‖μ‖^2 + λ } = 0`
with terminal condition `V^{(λ)}(T, x) = Ψ̄(x) - λ T`. -/
structure IsClassicalAuxHJB (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (psiBar : EuclideanSpace ℝ ι → ℝ) (T β lam : ℝ)
    (V_lam : ℝ → EuclideanSpace ℝ ι → ℝ) : Prop where
  /-- Classical `C^1` regularity of `V^{(λ)}` on `[0, T] × ℝ^d`. -/
  reg : IsClassicalValueReg T V_lam
  /-- Auxiliary Hamilton–Jacobi–Bellman PDE on `[0, T] × ℝ^d`. -/
  pde : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ ι,
    timeDeriv V_lam t x +
      sInf (Set.range (auxHamiltonian β lam (spaceGrad V_lam t x) (b t x))) = 0
  /-- Terminal condition `V^{(λ)}(T, x) = Ψ̄(x) - λ T`. -/
  terminal : ∀ x : EuclideanSpace ℝ ι, V_lam T x = psiBar x - lam * T

/-- Explicit PDE form of the auxiliary HJB equation after evaluating the quadratic infimum. -/
theorem IsClassicalAuxHJB.pde_explicit {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {psiBar : EuclideanSpace ℝ ι → ℝ} {T β lam : ℝ} {V_lam : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hV : IsClassicalAuxHJB b psiBar T β lam V_lam) (hβ : 0 < β)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : EuclideanSpace ℝ ι) :
    timeDeriv V_lam t x + ⟪spaceGrad V_lam t x, b t x⟫ -
      (1 / (2 * β)) * ‖spaceGrad V_lam t x‖ ^ 2 + lam = 0 := by
  have hpde := hV.pde t ht x
  rw [sInf_range_auxHamiltonian hβ] at hpde
  linarith

/-- Pointwise auxiliary HJB residual
`R^μ(r, z) := V^{(λ)}_t(r, z) + H^{(λ)}(∇_x V^{(λ)}(r, z), b(r, z), μ(r, z))`
from Appendix C. -/
def auxResidual (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (β lam : ℝ) (V_lam : ℝ → EuclideanSpace ℝ ι → ℝ)
    (μ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (r : ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  timeDeriv V_lam r z + auxHamiltonian β lam (spaceGrad V_lam r z) (b r z) (μ r z)

/-- Nonnegativity of `auxResidual` on `[0, T] × ℝ^d` when `V^{(λ)}` solves the auxiliary HJB. -/
theorem IsClassicalAuxHJB.auxResidual_nonneg
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {psiBar : EuclideanSpace ℝ ι → ℝ} {T β lam : ℝ} {V_lam : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hV : IsClassicalAuxHJB b psiBar T β lam V_lam) (hβ : 0 < β)
    (μ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (z : EuclideanSpace ℝ ι) :
    0 ≤ auxResidual b β lam V_lam μ r z := by
  have hpde := hV.pde_explicit hβ hr z
  have hge := detHamiltonian_ge hβ (spaceGrad V_lam r z) (b r z) (μ r z)
  rw [auxResidual, auxHamiltonian_eq_detHamiltonian_add]
  linarith

/-- Pointwise vanishing of `auxResidual` characterizes the optimal feedback field
`u*(r, z) = -(1 / β) ∇_x V^{(λ)}(r, z)` (Appendix C). -/
theorem IsClassicalAuxHJB.auxResidual_eq_zero_iff
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {psiBar : EuclideanSpace ℝ ι → ℝ} {T β lam : ℝ} {V_lam : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hV : IsClassicalAuxHJB b psiBar T β lam V_lam) (hβ : 0 < β)
    (μ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (z : EuclideanSpace ℝ ι) :
    auxResidual b β lam V_lam μ r z = 0 ↔ μ r z = detOptimalFeedback β V_lam r z := by
  have hpde := hV.pde_explicit hβ hr z
  rw [auxResidual, auxHamiltonian_eq_detHamiltonian_add, detOptimalFeedback_def,
    ← detHamiltonian_eq_min_iff hβ (spaceGrad V_lam r z) (b r z) (μ r z)]
  constructor <;> intro h <;> linarith

omit [Fintype ι] in
private lemma timeDeriv_sub_mul_left {V : ℝ → EuclideanSpace ℝ ι → ℝ} (lam : ℝ)
    {t : ℝ} {x : EuclideanSpace ℝ ι} (hd : DifferentiableAt ℝ (fun s ↦ V s x) t) :
    timeDeriv (fun s y ↦ V s y - lam * s) t x = timeDeriv V t x - lam := by
  have hlam : HasDerivAt (fun s ↦ lam * s) lam t := by
    simpa using (hasDerivAt_id t).const_mul lam
  rw [timeDeriv_def, timeDeriv_def]
  exact (hd.hasDerivAt.sub hlam).deriv

private lemma spaceGrad_sub_mul_right {V : ℝ → EuclideanSpace ℝ ι → ℝ} (lam t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    spaceGrad (fun s y ↦ V s y - lam * s) t x = spaceGrad V t x := by
  rw [spaceGrad_def, spaceGrad_def]
  unfold gradient
  have hfd : fderiv ℝ (fun y ↦ V t y - lam * t) x = fderiv ℝ (fun y ↦ V t y) x :=
    fderiv_sub_const (lam * t)
  rw [hfd]

/-- Shifting a classical solution `V` of the deterministic HJB equation by `-λ t` yields a
classical solution `W(t, x) := V(t, x) - λ t` of the auxiliary HJB equation (Appendix A). -/
theorem IsClassicalDetHJB.shift_isClassicalAuxHJB
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {psiBar : EuclideanSpace ℝ ι → ℝ} {T β : ℝ} {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hV : IsClassicalDetHJB b psiBar T β V) (hβ : 0 < β) (lam : ℝ) :
    IsClassicalAuxHJB b psiBar T β lam (fun t x ↦ V t x - lam * t) where
  reg := by
    rw [isClassicalValueReg_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro t ht x
      have hlin : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ ι ↦ lam * p.1) (t, x) :=
        ((differentiableAt_id (x := t)).const_mul lam).comp (t, x) (differentiableAt_fst (𝕜 := ℝ))
      exact (hV.reg.differentiableAt ht x).sub hlin
    · refine (hV.reg.continuousOn_timeDeriv.sub (continuousOn_const (c := lam))).congr fun p hp ↦ ?_
      have hd : DifferentiableAt ℝ (Function.uncurry V ∘ fun s ↦ (s, p.2)) p.1 :=
        (hV.reg.differentiableAt hp.1 p.2).comp p.1
          (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2)).differentiableAt
      exact timeDeriv_sub_mul_left lam hd
    · refine hV.reg.continuousOn_spaceGrad.congr fun p _ ↦ ?_
      exact spaceGrad_sub_mul_right lam p.1 p.2
  pde := by
    intro t ht x
    have hd : DifferentiableAt ℝ (Function.uncurry V ∘ fun s ↦ (s, x)) t :=
      (hV.reg.differentiableAt ht x).comp t
        (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)).differentiableAt
    rw [timeDeriv_sub_mul_left lam hd, spaceGrad_sub_mul_right lam t x,
      sInf_range_auxHamiltonian hβ]
    have hpde := hV.pde_explicit hβ ht x
    linarith
  terminal := fun x ↦ by simp [hV.terminal x]

/-- **Lemma 3.1 (`lem:value_shift`)**: Centered value shift for the auxiliary Gaussian problem.
If `V` and `V^{(λ)}` are classical solutions of the deterministic and auxiliary HJB equations
and classical solutions of the auxiliary HJB equation are unique, then
`V^{(λ)}(t, x; ξ) = V(t, x; ξ) - λ t` for all `(t, x) ∈ [0, T] × ℝ^d`. -/
theorem value_shift {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {psiBar : EuclideanSpace ℝ ι → ℝ} {T β lam : ℝ} (hβ : 0 < β)
    {V V_lam : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hV : IsClassicalDetHJB b psiBar T β V)
    (_hV_lam : IsClassicalAuxHJB b psiBar T β lam V_lam)
    (huniq : ∀ W : ℝ → EuclideanSpace ℝ ι → ℝ,
      IsClassicalAuxHJB b psiBar T β lam W →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ ι, W t x = V_lam t x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : EuclideanSpace ℝ ι) :
    V_lam t x = V t x - lam * t :=
  (huniq (fun s y ↦ V s y - lam * s) (hV.shift_isClassicalAuxHJB hβ lam) t ht x).symm

/-- Agreement of the deterministic optimal guidance `u* = -(1 / β) ∇_x V` with
`-(1 / β) ∇_x V^{(λ)}` under the value shift `V^{(λ)}(t, x) = V(t, x) - λ t`. -/
theorem detOptimalFeedback_eq_of_value_shift {T β lam : ℝ}
    {V V_lam : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hshift : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ ι, V_lam t x = V t x - lam * t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : EuclideanSpace ℝ ι) :
    detOptimalFeedback β V_lam t x = detOptimalFeedback β V t x := by
  rw [detOptimalFeedback_def, detOptimalFeedback_def, detOptimalControlAt_def,
    detOptimalControlAt_def, spaceGrad_def, spaceGrad_def]
  unfold gradient
  have heq : (fun y ↦ V_lam t y) = (fun y ↦ V t y - lam * t) := by
    ext y
    exact hshift t ht y
  have hfd : fderiv ℝ (fun y ↦ V_lam t y) x = fderiv ℝ (fun y ↦ V t y) x := by
    rw [heq]
    exact fderiv_sub_const (lam * t)
  rw [hfd]

end AuxiliaryHJB

section BridgeTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Auxiliary verification identity (Appendix B, `eq:appendix_verification_identity`):
`J^{π^{(λ)}}(t, x) - V^{(λ)}(t, x) = ∫_t^T R^μ(r, x^μ(r)) dr`. -/
theorem IsClassicalAuxHJB.auxCost_sub_eq [Nonempty ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {psiBar : EuclideanSpace ℝ ι → ℝ} {T β lam : ℝ} {V_lam : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hV : IsClassicalAuxHJB b psiBar T β lam V_lam) (hβ : 0 < β) (hlam : 0 ≤ lam)
    (hb : ContinuousOn (Function.uncurry b) (Icc 0 T ×ˢ univ))
    {μ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hμ : IsAdmissibleControl b T μ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : EuclideanSpace ℝ ι) :
    auxCost b psiBar T β lam μ t x - V_lam t x =
      ∫ r in t..T, auxResidual b β lam V_lam μ r (controlTraj b T μ t x r) := by
  have hspec := controlTraj_spec hμ ht x
  have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc ht.1 le_rfl
  have hb_cont : ContinuousOn (fun r ↦ b r (controlTraj b T μ t x r)) (Icc t T) :=
    (hb.mono (Set.prod_mono hsub (subset_univ _))).comp
      (continuousOn_id.prodMk hspec.1.continuousOn) (fun r hr ↦ ⟨hr, mem_univ _⟩)
  have htel := hV.reg.sub_eval_eq_integral ht hspec.1.init
    (fun r hr ↦ hspec.1.hasDerivAt hr) (hb_cont.add hspec.2)
  rw [hV.terminal] at htel
  have hint_u : IntervalIntegrable
      (fun r ↦ (β / 2) * ‖μ r (controlTraj b T μ t x r)‖ ^ 2 + lam) volume t T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.2]
    exact (continuousOn_const.mul (hspec.2.norm.pow 2)).add continuousOn_const
  have hint_V : IntervalIntegrable
      (fun r ↦ timeDeriv V_lam r (controlTraj b T μ t x r) +
        ⟪spaceGrad V_lam r (controlTraj b T μ t x r),
          b r (controlTraj b T μ t x r) + μ r (controlTraj b T μ t x r)⟫) volume t T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.2]
    have hmap : ContinuousOn (fun r ↦ (r, controlTraj b T μ t x r)) (Icc t T) :=
      continuousOn_id.prodMk hspec.1.continuousOn
    have hVt : ContinuousOn (fun r ↦ timeDeriv V_lam r (controlTraj b T μ t x r)) (Icc t T) :=
      (hV.reg.continuousOn_timeDeriv.mono (Set.prod_mono hsub (subset_univ _))).comp hmap
        (fun r hr ↦ ⟨hr, mem_univ _⟩)
    have hVx : ContinuousOn (fun r ↦ spaceGrad V_lam r (controlTraj b T μ t x r)) (Icc t T) :=
      (hV.reg.continuousOn_spaceGrad.mono (Set.prod_mono hsub (subset_univ _))).comp hmap
        (fun r hr ↦ ⟨hr, mem_univ _⟩)
    exact hVt.add (hVx.inner (hb_cont.add hspec.2))
  unfold auxCost gaussianPolicy auxResidual auxHamiltonian
  simp_rw [integral_gaussianPolicy_quad hβ hlam]
  calc
    psiBar (controlTraj b T μ t x T) - lam * T +
        (∫ r in t..T, (β / 2) * ‖μ r (controlTraj b T μ t x r)‖ ^ 2 + lam) - V_lam t x
      = (psiBar (controlTraj b T μ t x T) - lam * T - V_lam t x) +
          ∫ r in t..T, (β / 2) * ‖μ r (controlTraj b T μ t x r)‖ ^ 2 + lam := by ring
    _ = (∫ r in t..T, (timeDeriv V_lam r (controlTraj b T μ t x r) +
            ⟪spaceGrad V_lam r (controlTraj b T μ t x r),
              b r (controlTraj b T μ t x r) + μ r (controlTraj b T μ t x r)⟫)) +
          ∫ r in t..T, (β / 2) * ‖μ r (controlTraj b T μ t x r)‖ ^ 2 + lam := by rw [htel]
    _ = ∫ r in t..T, (timeDeriv V_lam r (controlTraj b T μ t x r) +
          (⟪spaceGrad V_lam r (controlTraj b T μ t x r),
              b r (controlTraj b T μ t x r) + μ r (controlTraj b T μ t x r)⟫ +
            (β / 2) * ‖μ r (controlTraj b T μ t x r)‖ ^ 2 + lam)) := by
        rw [← intervalIntegral.integral_add hint_V hint_u]
        refine intervalIntegral.integral_congr fun r _ ↦ by ring

/-- Auxiliary HJB verification lower bound: `V^{(λ)}(t, x) ≤ J^{π^{(λ)}}(t, x)` for every
admissible Gaussian policy mean `μ`. -/
theorem IsClassicalAuxHJB.verification_le [Nonempty ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {psiBar : EuclideanSpace ℝ ι → ℝ} {T β lam : ℝ} {V_lam : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hV : IsClassicalAuxHJB b psiBar T β lam V_lam) (hβ : 0 < β) (hlam : 0 ≤ lam)
    (hb : ContinuousOn (Function.uncurry b) (Icc 0 T ×ˢ univ))
    {μ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hμ : IsAdmissibleControl b T μ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : EuclideanSpace ℝ ι) :
    V_lam t x ≤ auxCost b psiBar T β lam μ t x := by
  have hid := hV.auxCost_sub_eq hβ hlam hb hμ ht x
  have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc ht.1 le_rfl
  have hnonneg : 0 ≤ ∫ r in t..T,
      auxResidual b β lam V_lam μ r (controlTraj b T μ t x r) :=
    intervalIntegral.integral_nonneg ht.2 fun r hr ↦
      hV.auxResidual_nonneg hβ μ (hsub hr) (controlTraj b T μ t x r)
  linarith

/-- **Theorem 3.2 (`thm:policy_sufficiency`, `eq:pi_star`)**: Sufficiency of deterministic guidance.
Under the hypotheses of Lemma 3.1, define `u*(t, x; ξ) := -(1 / β) ∇_x V(t, x; ξ)`. Then:
1. The Gaussian policy `π^{(λ),*}(· | t, x; ξ) = 𝒩(u*(t, x; ξ), (2λ / (β d)) I)` attains
   the auxiliary value function `V^{(λ)}(t, x; ξ)` and is optimal for the auxiliary problem.
2. Moreover, `u*` attains `V(t, x; ξ)` and solves the deterministic AID control problem. -/
theorem policy_sufficiency [Nonempty ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {psiBar : EuclideanSpace ℝ ι → ℝ} {T β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hb : ContinuousOn (Function.uncurry b) (Icc 0 T ×ˢ univ))
    {V V_lam : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hV : IsClassicalDetHJB b psiBar T β V)
    (hV_lam : IsClassicalAuxHJB b psiBar T β lam V_lam)
    (huniq : ∀ W : ℝ → EuclideanSpace ℝ ι → ℝ,
      IsClassicalAuxHJB b psiBar T β lam W →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ ι, W t x = V_lam t x)
    (huStar : IsAdmissibleControl b T (detOptimalFeedback β V))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : EuclideanSpace ℝ ι) :
    (auxCost b psiBar T β lam (detOptimalFeedback β V) t x = V_lam t x ∧
      V_lam t x = auxValue b psiBar T β lam t x) ∧
    (detCost b psiBar T β (detOptimalFeedback β V) t x = V t x ∧
      V t x = detValue b psiBar T β t x) := by
  have hshift : ∀ s ∈ Icc (0 : ℝ) T, ∀ y : EuclideanSpace ℝ ι, V_lam s y = V s y - lam * s :=
    fun s hs y ↦ value_shift hβ hV hV_lam huniq hs y
  have hdet_opt := hV.eq_detValue hβ hb huStar ht x
  have haux_cost : auxCost b psiBar T β lam (detOptimalFeedback β V) t x = V_lam t x := by
    rw [auxCost_eq_detCost_sub hβ hlam.le huStar ht x,
      hV.detCost_optimalFeedback_eq hβ hb huStar ht x, hshift t ht x]
  have haux_val : V_lam t x = auxValue b psiBar T β lam t x := by
    apply le_antisymm
    · have hNE : {v : ℝ | ∃ μ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
          IsAdmissibleControl b T μ ∧ v = auxCost b psiBar T β lam μ t x}.Nonempty :=
        ⟨auxCost b psiBar T β lam (detOptimalFeedback β V) t x,
          ⟨detOptimalFeedback β V, huStar, rfl⟩⟩
      apply le_csInf hNE
      rintro _ ⟨μ, hμ, rfl⟩
      exact hV_lam.verification_le hβ hlam.le hb hμ ht x
    · have hBdd : BddBelow {v : ℝ | ∃ μ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
          IsAdmissibleControl b T μ ∧ v = auxCost b psiBar T β lam μ t x} := by
        refine ⟨V_lam t x, ?_⟩
        rintro _ ⟨μ, hμ, rfl⟩
        exact hV_lam.verification_le hβ hlam.le hb hμ ht x
      have hMem : auxCost b psiBar T β lam (detOptimalFeedback β V) t x ∈
          {v : ℝ | ∃ μ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
            IsAdmissibleControl b T μ ∧ v = auxCost b psiBar T β lam μ t x} :=
        ⟨detOptimalFeedback β V, huStar, rfl⟩
      rw [← haux_cost]
      exact csInf_le hBdd hMem
  exact ⟨⟨haux_cost, haux_val⟩, ⟨hV.detCost_optimalFeedback_eq hβ hb huStar ht x, hdet_opt.1⟩⟩

private lemma eq_zero_at_left_of_integral_eq_zero {g : ℝ → ℝ} {t T : ℝ}
    (ht : t < T) (hg_cont : ContinuousOn g (Icc t T))
    (hg_nonneg : ∀ r ∈ Icc t T, 0 ≤ g r)
    (hint : ∫ r in t..T, g r = 0) :
    g t = 0 := by
  by_contra hne
  have hwithin : ContinuousWithinAt g (Icc t T) t := hg_cont t (left_mem_Icc.mpr ht.le)
  have hnhds : g ⁻¹' {y : ℝ | y ≠ 0} ∈ nhdsWithin t (Icc t T) :=
    hwithin (isOpen_ne.mem_nhds hne)
  obtain ⟨U, hU_pos, hsubU⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  have hint_ioc : ∫ r in Ioc t T, g r = 0 := by
    rw [← intervalIntegral.integral_of_le ht.le]
    exact hint
  have hae : g =ᵐ[volume.restrict (Ioc t T)] 0 := by
    refine (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae ?_
      (hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).mp hint_ioc
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun r hr ↦ hg_nonneg r (Ioc_subset_Icc_self hr)
  have hioo_open : IsOpen (Metric.ball t U ∩ Ioo t T) := Metric.isOpen_ball.inter isOpen_Ioo
  have hioo_ne : (Metric.ball t U ∩ Ioo t T).Nonempty := by
    have hcl : t ∈ closure (Ioo t T) := by
      rw [closure_Ioo ht.ne]
      exact left_mem_Icc.mpr ht.le
    exact (Metric.mem_closure_iff.mp hcl U hU_pos).imp fun r hr ↦
      ⟨Metric.mem_ball'.mpr hr.2, hr.1⟩
  have hpos : 0 < volume (Metric.ball t U ∩ Ioo t T) := hioo_open.measure_pos volume hioo_ne
  have hzero : volume (Metric.ball t U ∩ Ioo t T) = 0 := by
    have hsub_null : Metric.ball t U ∩ Ioo t T ⊆ {r ∈ Ioc t T | g r ≠ 0} := by
      rintro r ⟨hrB, hrI⟩
      refine ⟨Ioo_subset_Ioc_self hrI, ?_⟩
      exact hsubU ⟨hrB, Ioo_subset_Icc_self hrI⟩
    have hnull : volume {r ∈ Ioc t T | g r ≠ 0} = 0 := by
      have hae' : ∀ᵐ r ∂volume, r ∈ Ioc t T → g r = 0 :=
        (ae_restrict_iff' measurableSet_Ioc).mp hae
      have hset : {r ∈ Ioc t T | g r ≠ 0} = {r | ¬ (r ∈ Ioc t T → g r = 0)} := by
        ext r
        simp [and_assoc]
      rw [hset]
      exact ae_iff.mp hae'
    exact measure_mono_null hsub_null hnull
  exact hpos.ne' hzero

/-- **Theorem 3.3 (`thm:policy_necessity`)**: Necessity — auxiliary optimality recovers the
deterministic guidance field.
Under the hypotheses of Theorem 3.2 (with `0 < T`), if a continuous admissible Gaussian policy
`π^{(λ),*}` with mean field `μ^*` is optimal for the auxiliary problem for every initial pair
`(t, x) ∈ [0, T] × ℝ^d`, then `μ^*(t, x; ξ) = u^*(t, x; ξ)` identically on `[0, T] × ℝ^d`. -/
theorem policy_necessity [Nonempty ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {psiBar : EuclideanSpace ℝ ι → ℝ} {T β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (hT : 0 < T)
    (hb : ContinuousOn (Function.uncurry b) (Icc 0 T ×ˢ univ))
    {V V_lam : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hV : IsClassicalDetHJB b psiBar T β V)
    (hV_lam : IsClassicalAuxHJB b psiBar T β lam V_lam)
    (huniq : ∀ W : ℝ → EuclideanSpace ℝ ι → ℝ,
      IsClassicalAuxHJB b psiBar T β lam W →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ ι, W t x = V_lam t x)
    (huStar : IsAdmissibleControl b T (detOptimalFeedback β V))
    {μStar : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hμStar_adm : IsAdmissibleControl b T μStar)
    (hμStar_cont : ContinuousOn (Function.uncurry μStar) (Icc 0 T ×ˢ univ))
    (hμStar_opt : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ ι,
      auxCost b psiBar T β lam μStar t x = auxValue b psiBar T β lam t x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : EuclideanSpace ℝ ι) :
    μStar t x = detOptimalFeedback β V t x := by
  have hshift : ∀ s ∈ Icc (0 : ℝ) T, ∀ y : EuclideanSpace ℝ ι, V_lam s y = V s y - lam * s :=
    fun s hs y ↦ value_shift hβ hV hV_lam huniq hs y
  have heq_on_ico : ∀ s ∈ Ico (0 : ℝ) T, ∀ y : EuclideanSpace ℝ ι,
      μStar s y = detOptimalFeedback β V s y := by
    intro s hs y
    have hs_icc : s ∈ Icc (0 : ℝ) T := Ico_subset_Icc_self hs
    have hsuff := (policy_sufficiency hβ hlam hb hV hV_lam huniq huStar hs_icc y).1
    have hcost_eq : auxCost b psiBar T β lam μStar s y = V_lam s y :=
      (hμStar_opt s hs_icc y).trans hsuff.2.symm
    have hint_zero : ∫ r in s..T,
        auxResidual b β lam V_lam μStar r (controlTraj b T μStar s y r) = 0 := by
      rw [← hV_lam.auxCost_sub_eq hβ hlam.le hb hμStar_adm hs_icc y, hcost_eq, sub_self]
    have hspec := controlTraj_spec hμStar_adm hs_icc y
    have hsub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc hs.1 le_rfl
    have hg_cont : ContinuousOn
        (fun r ↦ auxResidual b β lam V_lam μStar r (controlTraj b T μStar s y r)) (Icc s T) := by
      have hmap : ContinuousOn (fun r ↦ (r, controlTraj b T μStar s y r)) (Icc s T) :=
        continuousOn_id.prodMk hspec.1.continuousOn
      have hVt : ContinuousOn (fun r ↦ timeDeriv V_lam r (controlTraj b T μStar s y r)) (Icc s T) :=
        (hV_lam.reg.continuousOn_timeDeriv.mono (Set.prod_mono hsub (subset_univ _))).comp hmap
          (fun r hr ↦ ⟨hr, mem_univ _⟩)
      have hVx : ContinuousOn (fun r ↦ spaceGrad V_lam r (controlTraj b T μStar s y r)) (Icc s T) :=
        (hV_lam.reg.continuousOn_spaceGrad.mono (Set.prod_mono hsub (subset_univ _))).comp hmap
          (fun r hr ↦ ⟨hr, mem_univ _⟩)
      have hb_c : ContinuousOn (fun r ↦ b r (controlTraj b T μStar s y r)) (Icc s T) :=
        (hb.mono (Set.prod_mono hsub (subset_univ _))).comp hmap (fun r hr ↦ ⟨hr, mem_univ _⟩)
      unfold auxResidual auxHamiltonian
      exact hVt.add (((hVx.inner (hb_c.add hspec.2)).add
        (continuousOn_const.mul (hspec.2.norm.pow 2))).add continuousOn_const)
    have hg_nonneg : ∀ r ∈ Icc s T,
        0 ≤ auxResidual b β lam V_lam μStar r (controlTraj b T μStar s y r) :=
      fun r hr ↦ hV_lam.auxResidual_nonneg hβ μStar (hsub hr) (controlTraj b T μStar s y r)
    have hres_zero := eq_zero_at_left_of_integral_eq_zero hs.2 hg_cont hg_nonneg hint_zero
    rw [hspec.1.init] at hres_zero
    rw [(hV_lam.auxResidual_eq_zero_iff hβ μStar hs_icc y).mp hres_zero]
    exact detOptimalFeedback_eq_of_value_shift hshift hs_icc y
  rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
  · rw [ht_eq]
    have hcont1 : ContinuousOn (fun s ↦ μStar s x) (Icc 0 T) :=
      hμStar_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun s hs ↦ ⟨hs, mem_univ _⟩)
    have hcont2 : ContinuousOn (fun s ↦ detOptimalFeedback β V s x) (Icc 0 T) := by
      simp_rw [detOptimalFeedback_def, detOptimalControlAt_def]
      exact (continuousOn_const (c := -(1 / β))).smul
        (hV.reg.continuousOn_spaceGrad.comp (continuousOn_id.prodMk continuousOn_const)
          (fun s hs ↦ ⟨hs, mem_univ _⟩))
    have hcl : T ∈ closure (Ico (0 : ℝ) T) := by
      rw [closure_Ico hT.ne]
      exact right_mem_Icc.mpr hT.le
    have hne : (nhdsWithin T (Ico (0 : ℝ) T)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have htend1 : Filter.Tendsto (fun s ↦ μStar s x)
        (nhdsWithin T (Ico (0 : ℝ) T)) (nhds (μStar T x)) :=
      (hcont1 T (right_mem_Icc.mpr hT.le)).mono_left (nhdsWithin_mono T Ico_subset_Icc_self)
    have htend2 : Filter.Tendsto (fun s ↦ detOptimalFeedback β V s x)
        (nhdsWithin T (Ico (0 : ℝ) T)) (nhds (detOptimalFeedback β V T x)) :=
      (hcont2 T (right_mem_Icc.mpr hT.le)).mono_left (nhdsWithin_mono T Ico_subset_Icc_self)
    have hev : Filter.EventuallyEq (nhdsWithin T (Ico (0 : ℝ) T))
        (fun s ↦ μStar s x) (fun s ↦ detOptimalFeedback β V s x) :=
      eventually_nhdsWithin_of_forall fun s hs ↦ heq_on_ico s hs x
    exact tendsto_nhds_unique (htend1.congr' hev) htend2
  · exact heq_on_ico t ⟨ht.1, ht_lt⟩ x

end BridgeTheorems

end Papers.arxiv_2605_13010

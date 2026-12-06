module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Mazouz, Luca Laurenti, Morteza
   Lahijanian, "Time-Varying Reach-Avoid Control Certificates for Stochastic Systems",
   arXiv:2603.25816 (v1), https://arxiv.org/abs/2603.25816. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.LasserreDuality
public import Papers.arxiv_2603_25816.Defs
public import Papers.arxiv_2603_25816.PolynomialDynamics

import Papers.arxiv_2603_25816.NonnegPolynomials
import PaperLib.Data.EReal.Lattice
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.Compact

/-!
# Moment–SOS Relaxations and Min–Max Duality for Controller Synthesis

Formalizes bivariate controller–state specialization, probability-measure reformulation, weak
minimax duality, literal primal moment and dual SOS programs, a genuine-carrier counterexample,
and repaired Putinar moment–SOS synthesis duality and convergence for Section 5.2 of Mazouz,
Laurenti, and Lahijanian (`arXiv:2603.25816v1`) under standard Lean axioms.

## Main declarations

* `evalControlAt`, `bivariateStateCoeff`, `eval_evalControlAt`, `truncatedRieszMap_evalControlAt`,
  `sSup_eval_eq_sSup_probIntegral`, `iInf_iSup_eval_eq_iInf_iSup_probIntegral`,
  `weak_minimax_integral_le`.
* `IsLiteralPrimalMomentFeasible`, `literalPrimalMomentVal`, `IsLiteralDualSOSFeasible`,
  `literalDualSOSVal`, `counterexample_lemma_dual_and_zero_dual`.
* `synthesis_step_nonneg_of_isPutinarSOSLowerBound`,
  `le_sup_inf_synthesis_of_isPutinarSOSLowerBound`,
  `sosMaxLowerBound_eq_momentMinVal_synthesis_of_slater`,
  `sup_sosMaxLowerBound_eq_sup_momentMinVal_of_slater`, `iSup_sosMaxLowerBound_synthesis_eq`,
  `iSup_sup_sosMaxLowerBound_eq_max_min`.

## Source correspondence

* `arXiv:2603.25816v1`, `TAC/sections/5_sos.tex` (Lemma 8 and Lemma 9, lines 178–322).

## Formalization Notes

In `TAC/sections/5_sos.tex:232-258, 300-308` (`arXiv:2603.25816v1`), Eq. (21a)–(21d)
maximizes `σ` over `y` while Eq. (22a)–(22b) minimizes `λ` subject to
`λ - g(π(x), x) = s₀(x)` without localizing multipliers on `X_{\bar s}`, claiming `J_p = J_d`
under Slater's condition and `min_π max_{x ∈ X_{\bar s}} g(π(x), x) ≥ σ* ≥ 0` from feasible
`σ* ≥ 0`. Theorem `counterexample_lemma_dual_and_zero_dual` refutes both claims on
`n = m = w = 1` (`f(x, u, w) = w`, `(1/2) δ_{-1/2} + (1/2) δ_{1/2}`, `R(x) = x₀²`,
`X_{\bar s} = [2, 3]` with `d = 1` Slater point, `U = [-1, 1]`, `P = 0`): `J_d = 1/4 > 0` while
`J_p = -15/4 ≠ J_d` and `g(u, x) ≤ -15/4 < 0` on `U × X_{\bar s}`. Replacing Eq. (22a)–(22b)
by `IsPutinarSOSLowerBound d hsbar (substControllerPoly P g) σ` and Eq. (21a)–(21d) by
`momentMinVal d hsbar (substControllerPoly P g)` restores soundness, Slater zero duality gap, and
asymptotic convergence as `d → ∞`.
-/

public section
namespace Papers.arxiv_2603_25816
open MeasureTheory ProbabilityTheory MvPolynomial Optimization.SumOfSquares
open scoped ENNReal

section BivariateSpecialization
variable {m n : ℕ}
/-- Specializes `g : MvPolynomial (Fin m ⊕ Fin n) ℝ` at fixed control `u : Fin m → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def evalControlAt (g : MvPolynomial (Fin m ⊕ Fin n) ℝ) (u : Fin m → ℝ) :
    MvPolynomial (Fin n) ℝ := aeval (Sum.elim (fun k ↦ C (u k)) X) g
theorem evalControlAt_def : evalControlAt (m := m) (n := n) =
    fun g u ↦ aeval (Sum.elim (fun k ↦ C (u k)) X) g := by rfl
theorem evalControlAt_apply (g : MvPolynomial (Fin m ⊕ Fin n) ℝ) (u : Fin m → ℝ) :
    evalControlAt g u = aeval (Sum.elim (fun k ↦ C (u k)) X) g := by rfl
/-- Evaluating `evalControlAt g u` at `x` coincides with evaluating `g` at `Sum.elim u x`. -/
@[simp, grind =] theorem eval_evalControlAt (g : MvPolynomial (Fin m ⊕ Fin n) ℝ)
    (u : Fin m → ℝ) (x : Fin n → ℝ) : eval x (evalControlAt g u) = eval (Sum.elim u x) g := by
  rw [evalControlAt_apply]
  have hhom : (eval x).comp (aeval (Sum.elim (fun k ↦ C (u k)) X)).toRingHom =
      eval (Sum.elim u x) := MvPolynomial.ringHom_ext' (by ext; simp)
    fun s ↦ by rcases s with k | i <;> simp
  exact DFunLike.congr_fun hhom g
@[simp] theorem evalControlAt_C (c : ℝ) (u : Fin m → ℝ) :
    evalControlAt (C c : MvPolynomial (Fin m ⊕ Fin n) ℝ) u = C c := by simp [evalControlAt_apply]
theorem evalControlAt_add (g₁ g₂ : MvPolynomial (Fin m ⊕ Fin n) ℝ) (u : Fin m → ℝ) :
    evalControlAt (g₁ + g₂) u = evalControlAt g₁ u + evalControlAt g₂ u :=
  map_add (aeval (Sum.elim (fun k ↦ C (u k)) X)) g₁ g₂
theorem evalControlAt_sub (g₁ g₂ : MvPolynomial (Fin m ⊕ Fin n) ℝ) (u : Fin m → ℝ) :
    evalControlAt (g₁ - g₂) u = evalControlAt g₁ u - evalControlAt g₂ u :=
  map_sub (aeval (Sum.elim (fun k ↦ C (u k)) X)) g₁ g₂
/-- Substituting the constant controller `fun k ↦ C (u k)` equals `evalControlAt g u`. -/
theorem substControllerPoly_const_eq_evalControlAt (g : MvPolynomial (Fin m ⊕ Fin n) ℝ)
    (u : Fin m → ℝ) : substControllerPoly (fun k ↦ C (u k)) g = evalControlAt g u := by
  rw [substControllerPoly_apply, evalControlAt_apply]
/-- Pointwise bridge between `substControllerPoly P g` and `evalControlAt g` at `P(x)`. -/
theorem eval_substControllerPoly_eq_evalControlAt (P : Fin m → MvPolynomial (Fin n) ℝ)
    (g : MvPolynomial (Fin m ⊕ Fin n) ℝ) (x : Fin n → ℝ) :
    eval x (substControllerPoly P g) = eval x (evalControlAt g (evalPolyController P x)) := by
  rw [eval_substControllerPoly, eval_evalControlAt]
@[simp] theorem substControllerPoly_C (P : Fin m → MvPolynomial (Fin n) ℝ) (c : ℝ) :
    substControllerPoly P (C c) = C c := by simp [substControllerPoly_apply]
theorem substControllerPoly_add (P : Fin m → MvPolynomial (Fin n) ℝ)
    (g₁ g₂ : MvPolynomial (Fin m ⊕ Fin n) ℝ) :
    substControllerPoly P (g₁ + g₂) = substControllerPoly P g₁ + substControllerPoly P g₂ := by
  simp_rw [substControllerPoly_apply]; exact map_add _ g₁ g₂
theorem substControllerPoly_sub (P : Fin m → MvPolynomial (Fin n) ℝ)
    (g₁ g₂ : MvPolynomial (Fin m ⊕ Fin n) ℝ) :
    substControllerPoly P (g₁ - g₂) = substControllerPoly P g₁ - substControllerPoly P g₂ := by
  simp_rw [substControllerPoly_apply]; exact map_sub _ g₁ g₂
/-- Total-degree bound for `substControllerPoly P g` when every `(P k).totalDegree ≤ dP`. -/
theorem totalDegree_substControllerPoly_le (P : Fin m → MvPolynomial (Fin n) ℝ)
    (g : MvPolynomial (Fin m ⊕ Fin n) ℝ) {dP : ℕ} (hdP : ∀ k : Fin m, (P k).totalDegree ≤ dP) :
    (substControllerPoly P g).totalDegree ≤ g.totalDegree * max 1 dP := by
  rw [substControllerPoly_apply]; conv_lhs => rw [g.as_sum]
  rw [map_sum]; refine MvPolynomial.totalDegree_finsetSum_le fun α hα ↦ ?_
  rw [aeval_monomial, algebraMap_eq]; refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hpow : (∑ s ∈ α.support, ((Sum.elim P X s) ^ α s).totalDegree) ≤
      ∑ s ∈ α.support, α s * max 1 dP := Finset.sum_le_sum fun s _ ↦
    (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (α s)
      (by rcases s with k | i <;> [exact (hdP k).trans (le_max_right 1 dP); simp]))
  exact hpow.trans ((Finset.sum_mul _ _ (max 1 dP)).symm ▸
    Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hα))
/-- Total degree of `evalControlAt g u` is bounded by `g.totalDegree`. -/
theorem totalDegree_evalControlAt_le (g : MvPolynomial (Fin m ⊕ Fin n) ℝ) (u : Fin m → ℝ) :
    (evalControlAt g u).totalDegree ≤ g.totalDegree := by
  rw [← substControllerPoly_const_eq_evalControlAt]
  simpa using totalDegree_substControllerPoly_le (dP := 0) (fun k ↦ C (u k)) g (by simp)
/-- Coefficient polynomial `g_η(u) : MvPolynomial (Fin m) ℝ` in `g(u, x) = ∑_η g_η(u) x^η`. -/
@[nolint defsWithUnderscore]
noncomputable def bivariateStateCoeff (g : MvPolynomial (Fin m ⊕ Fin n) ℝ)
    (η : Fin n →₀ ℕ) : MvPolynomial (Fin m) ℝ :=
  (sumAlgEquiv ℝ (Fin n) (Fin m) (rename Sum.swap g)).coeff η
theorem bivariateStateCoeff_def : bivariateStateCoeff (m := m) (n := n) =
    fun g η ↦ (sumAlgEquiv ℝ (Fin n) (Fin m) (rename Sum.swap g)).coeff η := by rfl
theorem bivariateStateCoeff_apply (g : MvPolynomial (Fin m ⊕ Fin n) ℝ) (η : Fin n →₀ ℕ) :
    bivariateStateCoeff g η =
      (sumAlgEquiv ℝ (Fin n) (Fin m) (rename Sum.swap g)).coeff η := by rfl
/-- The `η`-th state-monomial coefficient of `evalControlAt g u` equals `eval u (g_η)`. -/
@[simp, grind =] theorem coeff_evalControlAt (g : MvPolynomial (Fin m ⊕ Fin n) ℝ)
    (u : Fin m → ℝ) (η : Fin n →₀ ℕ) :
    (evalControlAt g u).coeff η = eval u (bivariateStateCoeff g η) := by
  let ψ : MvPolynomial (Fin m ⊕ Fin n) ℝ →+* MvPolynomial (Fin n) ℝ :=
    (MvPolynomial.map (eval u)).comp
      ((sumAlgEquiv ℝ (Fin n) (Fin m)).toRingHom.comp (rename Sum.swap).toRingHom)
  have hhom : (aeval (Sum.elim (fun k ↦ C (u k)) X)).toRingHom = ψ :=
    MvPolynomial.ringHom_ext' (by ext; simp [ψ]) fun s ↦ by rcases s with k | i <;> simp [ψ]
  have hg : evalControlAt g u = ψ g := DFunLike.congr_fun hhom g
  rw [hg]; dsimp [ψ, bivariateStateCoeff]; rw [coeff_map]
/-- State-monomial expansion `g(u, x) = ∑_η g_η(u) x^η`. -/
theorem eval_bivariate_eq_sum_stateCoeff (g : MvPolynomial (Fin m ⊕ Fin n) ℝ)
    (u : Fin m → ℝ) (x : Fin n → ℝ) : eval (Sum.elim u x) g =
      ∑ η ∈ (evalControlAt g u).support,
        eval u (bivariateStateCoeff g η) * eval x (monomial η (1 : ℝ)) := by
  rw [← eval_evalControlAt]; conv_lhs => rw [(evalControlAt g u).as_sum]
  rw [map_sum]; refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [coeff_evalControlAt, eval_monomial, eval_monomial, one_mul]
/-- Applying `truncatedRieszMap d y` to `evalControlAt g u` computes `∑_α g_α(u) y_α`. -/
theorem truncatedRieszMap_evalControlAt (d : ℕ) (y : BoundedDegreeIndex (Fin n) (2 * d) → ℝ)
    (g : MvPolynomial (Fin m ⊕ Fin n) ℝ) (u : Fin m → ℝ) :
    truncatedRieszMap d y (evalControlAt g u) =
      ∑ α : BoundedDegreeIndex (Fin n) (2 * d), eval u (bivariateStateCoeff g α.1) * y α := by
  simp [truncatedRieszMap_def]
private lemma continuous_truncatedRieszMap_evalControlAt (d : ℕ)
    (y : BoundedDegreeIndex (Fin n) (2 * d) → ℝ) (g : MvPolynomial (Fin m ⊕ Fin n) ℝ) :
    Continuous (fun u : Fin m → ℝ ↦ truncatedRieszMap d y (evalControlAt g u)) := by
  simp_rw [truncatedRieszMap_evalControlAt]; classical
  induction (Finset.univ : Finset (BoundedDegreeIndex (Fin n) (2 * d))) using
      Finset.induction_on with
  | empty => simpa using continuous_const
  | insert α s hα ih =>
    simp_rw [Finset.sum_insert hα]
    exact ((MvPolynomial.continuous_eval (bivariateStateCoeff g α.1)).mul continuous_const).add ih
end BivariateSpecialization

section MeasureMinimaxWeakDuality
variable {m n : ℕ}
private lemma integrable_eval_of_isCompact_compl_null {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x ↦ eval x p) μ := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ eval x p) := MvPolynomial.continuous_eval p
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  have hae : ∀ᵐ x ∂μ, x ∈ K := mem_ae_iff.mpr hμK
  exact Integrable.of_bound hcont.measurable.aestronglyMeasurable C (hae.mono fun x hx ↦ hC x hx)
private lemma integral_eval_bivariate_le_of_forall_mem {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] (hμK : μ Kᶜ = 0)
    (g : MvPolynomial (Fin m ⊕ Fin n) ℝ) (u : Fin m → ℝ) {M : ℝ}
    (hM : ∀ x ∈ K, eval (Sum.elim u x) g ≤ M) : ∫ x, eval (Sum.elim u x) g ∂μ ≤ M := by
  rw [show (fun x ↦ eval (Sum.elim u x) g) = fun x ↦ eval x (evalControlAt g u) from
    funext fun x ↦ (eval_evalControlAt g u x).symm]
  have hint := integrable_eval_of_isCompact_compl_null hK hμK (evalControlAt g u)
  have hae_K : ∀ᵐ x ∂μ, x ∈ K := mem_ae_iff.mpr hμK
  have hae : ∀ᵐ x ∂μ, eval x (evalControlAt g u) ≤ M :=
    hae_K.mono fun x hx ↦ by rw [eval_evalControlAt]; exact hM x hx
  exact (integral_mono_ae hint (integrable_const M) hae).trans (by simp)
/-- On any nonempty compact `K`, maximizing `g(u, x)` over `x ∈ K` equals maximizing
`∫ x, g(u, x) ∂μ` over probability measures `μ` with `μ Kᶜ = 0`. -/
theorem sSup_eval_eq_sSup_probIntegral {K : Set (Fin n → ℝ)} (hKne : K.Nonempty)
    (hK : IsCompact K) (g : MvPolynomial (Fin m ⊕ Fin n) ℝ) (u : Fin m → ℝ) :
    sSup ((fun x ↦ eval (Sum.elim u x) g) '' K) =
      sSup { v : ℝ | ∃ μ : Measure (Fin n → ℝ),
        IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧ v = ∫ x, eval (Sum.elim u x) g ∂μ } := by
  let φ : (Fin n → ℝ) → ℝ := fun x ↦ eval (Sum.elim u x) g
  have hφ_cont : Continuous φ := by
    rw [show φ = fun x ↦ eval x (evalControlAt g u) from
      funext fun x ↦ (eval_evalControlAt g u x).symm]
    exact MvPolynomial.continuous_eval (evalControlAt g u)
  have hS₁_bdd : BddAbove (φ '' K) := (hK.image hφ_cont).bddAbove
  have hsub : φ '' K ⊆ { v : ℝ | ∃ μ : Measure (Fin n → ℝ),
      IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧ v = ∫ x, φ x ∂μ } := by
    rintro _ ⟨x, hx, rfl⟩
    have hnull : (Measure.dirac x) Kᶜ = 0 := by
      rw [Measure.dirac_apply' x hK.isClosed.measurableSet.compl]; simp [hx]
    exact ⟨Measure.dirac x, inferInstance, hnull, (integral_dirac φ x).symm⟩
  have hle_M : ∀ v ∈ { v : ℝ | ∃ μ : Measure (Fin n → ℝ),
      IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧ v = ∫ x, φ x ∂μ }, v ≤ sSup (φ '' K) := by
    rintro v ⟨μ, hprob, hnull, rfl⟩
    exact integral_eval_bivariate_le_of_forall_mem hK hnull g u fun x hx ↦
      le_csSup hS₁_bdd ⟨x, hx, rfl⟩
  exact le_antisymm (csSup_le_csSup ⟨sSup (φ '' K), hle_M⟩ (hKne.image φ) hsub)
    (csSup_le ((hKne.image φ).mono hsub) hle_M)
/-- Extended-real reformulation of the inner state supremum over any compact `K`. -/
theorem iSup_eval_ereal_eq_iSup_probIntegral {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (g : MvPolynomial (Fin m ⊕ Fin n) ℝ) (u : Fin m → ℝ) :
    (⨆ x ∈ K, (eval (Sum.elim u x) g : EReal)) =
      ⨆ (μ : Measure (Fin n → ℝ)) (_ : IsProbabilityMeasure μ) (_ : μ Kᶜ = 0),
        ((∫ x, eval (Sum.elim u x) g ∂μ : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun x hx ↦ ?_)
    (iSup_le fun μ ↦ iSup_le fun hprob ↦ iSup_le fun hnull ↦ ?_)
  · have hprob : IsProbabilityMeasure (Measure.dirac x) := inferInstance
    have hnull : (Measure.dirac x) Kᶜ = 0 := by
      rw [Measure.dirac_apply' x hK.isClosed.measurableSet.compl]; simp [hx]
    refine le_iSup_of_le (Measure.dirac x) (le_iSup_of_le hprob (le_iSup_of_le hnull ?_))
    rw [integral_dirac]
  · by_cases hKne : K.Nonempty
    · have hcont : Continuous (fun x : Fin n → ℝ ↦ eval (Sum.elim u x) g) := by
        simp_rw [← eval_evalControlAt]; exact MvPolynomial.continuous_eval (evalControlAt g u)
      obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
      have hint_le := integral_eval_bivariate_le_of_forall_mem hK hnull g u fun x hx ↦ hmax hx
      exact (EReal.coe_le_coe_iff.mpr hint_le).trans
        (le_iSup₂ (f := fun x _ ↦ (eval (Sum.elim u x) g : EReal)) x₀ hx₀)
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne, Set.compl_empty] at hnull
      exact False.elim (one_ne_zero (hprob.measure_univ.symm.trans hnull))
/-- Min–max probability-measure reformulation on compact `K`. -/
theorem iInf_iSup_eval_eq_iInf_iSup_probIntegral {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (U : Set (Fin m → ℝ)) (g : MvPolynomial (Fin m ⊕ Fin n) ℝ) :
    (⨅ u ∈ U, ⨆ x ∈ K, (eval (Sum.elim u x) g : EReal)) =
      ⨅ u ∈ U, ⨆ (μ : Measure (Fin n → ℝ)) (_ : IsProbabilityMeasure μ) (_ : μ Kᶜ = 0),
        ((∫ x, eval (Sum.elim u x) g ∂μ : ℝ) : EReal) :=
  iInf_congr fun u ↦ iInf_congr fun _ ↦ iSup_eval_ereal_eq_iSup_probIntegral hK g u
/-- Weak minimax inequality in `EReal` swapping `⨆_{μ ∈ P(K)}` and `⨅_{u ∈ U}` on compact `K`. -/
theorem weak_minimax_integral_le {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (U : Set (Fin m → ℝ)) (g : MvPolynomial (Fin m ⊕ Fin n) ℝ) :
    (⨆ (μ : Measure (Fin n → ℝ)) (_ : IsProbabilityMeasure μ) (_ : μ Kᶜ = 0),
      ⨅ u ∈ U, ((∫ x, eval (Sum.elim u x) g ∂μ : ℝ) : EReal)) ≤
      ⨅ u ∈ U, ⨆ x ∈ K, (eval (Sum.elim u x) g : EReal) := by
  rw [iInf_iSup_eval_eq_iInf_iSup_probIntegral hK U g]
  refine iSup_le fun μ ↦ iSup_le fun hprob ↦ iSup_le fun hnull ↦ le_iInf₂ fun u hu ↦ ?_
  exact (iInf₂_le u hu).trans (le_iSup_of_le μ (le_iSup_of_le hprob (le_iSup_of_le hnull le_rfl)))
end MeasureMinimaxWeakDuality

section LiteralProgramsAndCounterexample
/-- Feasibility for the literal primal moment program. -/
@[nolint defsWithUnderscore]
def IsLiteralPrimalMomentFeasible {m n ls : ℕ} (d : ℕ)
    (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (U : Set (Fin m → ℝ))
    (g : MvPolynomial (Fin m ⊕ Fin n) ℝ)
    (y : BoundedDegreeIndex (Fin n) (2 * d) → ℝ) (σ : ℝ) : Prop :=
  IsMomentRelaxFeasible d hsbar y ∧ ∀ u ∈ U, σ ≤ truncatedRieszMap d y (evalControlAt g u)
theorem isLiteralPrimalMomentFeasible_def {m n ls : ℕ} (d : ℕ)
    (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (U : Set (Fin m → ℝ))
    (g : MvPolynomial (Fin m ⊕ Fin n) ℝ)
    (y : BoundedDegreeIndex (Fin n) (2 * d) → ℝ) (σ : ℝ) :
    IsLiteralPrimalMomentFeasible d hsbar U g y σ =
      (IsMomentRelaxFeasible d hsbar y ∧
        ∀ u ∈ U, σ ≤ truncatedRieszMap d y (evalControlAt g u)) := by rfl
@[simp, grind =] theorem isLiteralPrimalMomentFeasible_iff {m n ls : ℕ} {d : ℕ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {U : Set (Fin m → ℝ)}
    {g : MvPolynomial (Fin m ⊕ Fin n) ℝ}
    {y : BoundedDegreeIndex (Fin n) (2 * d) → ℝ} {σ : ℝ} :
    IsLiteralPrimalMomentFeasible d hsbar U g y σ ↔
      IsMomentRelaxFeasible d hsbar y ∧
        ∀ u ∈ U, σ ≤ truncatedRieszMap d y (evalControlAt g u) := by rfl
/-- Optimal value `J_p : EReal` of the literal primal moment program. -/
@[nolint defsWithUnderscore]
noncomputable def literalPrimalMomentVal {m n ls : ℕ} (d : ℕ)
    (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (U : Set (Fin m → ℝ))
    (g : MvPolynomial (Fin m ⊕ Fin n) ℝ) : EReal :=
  sSup { v : EReal | ∃ y σ, IsLiteralPrimalMomentFeasible d hsbar U g y σ ∧ v = (σ : EReal) }
theorem literalPrimalMomentVal_def {m n ls : ℕ} (d : ℕ)
    (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (U : Set (Fin m → ℝ))
    (g : MvPolynomial (Fin m ⊕ Fin n) ℝ) : literalPrimalMomentVal d hsbar U g =
      sSup { v : EReal |
        ∃ y σ, IsLiteralPrimalMomentFeasible d hsbar U g y σ ∧ v = (σ : EReal) } := by rfl
/-- Feasibility for the literal unlocalized upper-bound SOS program. -/
@[nolint defsWithUnderscore]
def IsLiteralDualSOSFeasible {m n : ℕ} (d : ℕ) (g : MvPolynomial (Fin m ⊕ Fin n) ℝ)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (lam : ℝ) : Prop :=
  ∃ s₀ : MvPolynomial (Fin n) ℝ, IsBoundedDegreeSOS d s₀ ∧ C lam - substControllerPoly P g = s₀
theorem isLiteralDualSOSFeasible_def {m n : ℕ} (d : ℕ) (g : MvPolynomial (Fin m ⊕ Fin n) ℝ)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (lam : ℝ) :
    IsLiteralDualSOSFeasible d g P lam =
      ∃ s₀ : MvPolynomial (Fin n) ℝ,
        IsBoundedDegreeSOS d s₀ ∧ C lam - substControllerPoly P g = s₀ := by rfl
@[simp, grind =] theorem isLiteralDualSOSFeasible_iff {m n : ℕ} {d : ℕ}
    {g : MvPolynomial (Fin m ⊕ Fin n) ℝ} {P : Fin m → MvPolynomial (Fin n) ℝ} {lam : ℝ} :
    IsLiteralDualSOSFeasible d g P lam ↔
      ∃ s₀ : MvPolynomial (Fin n) ℝ,
        IsBoundedDegreeSOS d s₀ ∧ C lam - substControllerPoly P g = s₀ := by rfl
/-- Optimal value `J_d : EReal` of the literal dual SOS program. -/
@[nolint defsWithUnderscore]
noncomputable def literalDualSOSVal {m n : ℕ} (d : ℕ) (g : MvPolynomial (Fin m ⊕ Fin n) ℝ)
    (P : Fin m → MvPolynomial (Fin n) ℝ) : EReal :=
  sInf ((fun lam : ℝ ↦ (lam : EReal)) '' {lam | IsLiteralDualSOSFeasible d g P lam})
theorem literalDualSOSVal_def {m n : ℕ} (d : ℕ) (g : MvPolynomial (Fin m ⊕ Fin n) ℝ)
    (P : Fin m → MvPolynomial (Fin n) ℝ) : literalDualSOSVal d g P =
      sInf ((fun lam : ℝ ↦ (lam : EReal)) ''
        {lam | IsLiteralDualSOSFeasible d g P lam}) := by rfl
private noncomputable def probMeasureMomentVec {n : ℕ} (d : ℕ) (μ : Measure (Fin n → ℝ)) :
    BoundedDegreeIndex (Fin n) (2 * d) → ℝ := fun α ↦ ∫ x, eval x (monomial α.1 (1 : ℝ)) ∂μ
private lemma truncatedRieszMap_probMeasureMomentVec {n : ℕ} {d : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0)
    {p : MvPolynomial (Fin n) ℝ} (hp : p.totalDegree ≤ 2 * d) :
    truncatedRieszMap d (probMeasureMomentVec d μ) p = ∫ x, eval x p ∂μ := by
  have heq : (fun x ↦ eval x p) =
      fun x ↦ ∑ α : BoundedDegreeIndex (Fin n) (2 * d), p.coeff α.1 * eval x (monomial α.1 1) :=
    funext fun x ↦ by rw [← truncatedRieszMap_eval_of_totalDegree_le hp x, truncatedRieszMap_def]
  rw [heq, integral_finsetSum _ fun α _ ↦
    (integrable_eval_of_isCompact_compl_null hK hμK (monomial α.1 1)).const_mul _,
    truncatedRieszMap_def]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [integral_const_mul]; rfl
/-- Truncated moment relaxation dominance: over nonempty compact `U` and compact `X_{\bar s}`,
`literalPrimalMomentVal` upper-bounds `⨆_{μ ∈ P(X_{\bar s})} ⨅_{u ∈ U} ∫ g(u, x) dμ`. -/
theorem iSup_iInf_probIntegral_le_literalPrimalMomentVal {m n ls : ℕ} {d : ℕ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    (hK : IsCompact (basicClosedSet (Set.range hsbar)))
    (hd : ∀ j : Fin ls, polyHalfDegree (hsbar j) ≤ d)
    {U : Set (Fin m → ℝ)} (hUne : U.Nonempty) (hU : IsCompact U)
    {g : MvPolynomial (Fin m ⊕ Fin n) ℝ} (hg : g.totalDegree ≤ 2 * d) :
    (⨆ (μ : Measure (Fin n → ℝ)) (_ : IsProbabilityMeasure μ)
      (_ : μ (basicClosedSet (Set.range hsbar))ᶜ = 0),
      ⨅ u ∈ U, ((∫ x, eval (Sum.elim u x) g ∂μ : ℝ) : EReal)) ≤
      literalPrimalMomentVal d hsbar U g := by
  refine iSup_le fun μ ↦ iSup_le fun hprob ↦ iSup_le fun hnull ↦ ?_
  let y := probMeasureMomentVec d μ
  have hy : IsMomentRelaxFeasible d hsbar y := by
    refine isMomentRelaxFeasible_iff.mpr ⟨by simp [y, probMeasureMomentVec],
      posSemidef_momentMatrix_iff.mpr fun p hp ↦ ?_,
      fun j ↦ posSemidef_localizingMatrix_iff.mpr fun p hp ↦ ?_⟩
    · rw [truncatedRieszMap_probMeasureMomentVec hK hnull hp.totalDegree_le]
      exact integral_nonneg fun x ↦ hp.eval_nonneg x
    · have hdeg : (hsbar j * p).totalDegree ≤ 2 * d := (MvPolynomial.totalDegree_mul _ _).trans
        ((Nat.add_le_add (totalDegree_le_two_mul_polyHalfDegree _) hp.totalDegree_le).trans
          (by have := hd j; omega))
      rw [truncatedRieszMap_probMeasureMomentVec hK hnull hdeg]
      have hae_K : ∀ᵐ x ∂μ, x ∈ basicClosedSet (Set.range hsbar) := mem_ae_iff.mpr hnull
      refine integral_nonneg_of_ae (hae_K.mono fun x hx ↦ ?_)
      change 0 ≤ eval x (hsbar j * p)
      rw [map_mul]; exact mul_nonneg (mem_basicClosedSet_range_iff.mp hx j) (hp.eval_nonneg x)
  obtain ⟨u₀, hu₀, hmin⟩ :=
    hU.exists_isMinOn hUne (continuous_truncatedRieszMap_evalControlAt d y g).continuousOn
  let σ := truncatedRieszMap d y (evalControlAt g u₀)
  have hint_eq : ∫ x, eval (Sum.elim u₀ x) g ∂μ = σ := by
    simpa [σ, y, eval_evalControlAt] using (truncatedRieszMap_probMeasureMomentVec hK hnull
      ((totalDegree_evalControlAt_le g u₀).trans hg)).symm
  exact (iInf₂_le u₀ hu₀).trans (hint_eq ▸ le_sSup ⟨y, σ, ⟨hy, fun _ hu ↦ hmin hu⟩, rfl⟩)
private lemma polyHalfDegree_box_two_three (j : Fin 2) :
    polyHalfDegree (![X (0 : Fin 1) - 2, 3 - X 0] j : MvPolynomial (Fin 1) ℝ) = 1 := by
  have hdeg_X : (X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree = 1 := totalDegree_X 0
  have hge_of_ne : ∀ {p : MvPolynomial (Fin 1) ℝ},
      p.coeff (Finsupp.single 0 1) ≠ 0 → 1 ≤ p.totalDegree :=
    fun hc ↦ by simpa using MvPolynomial.le_totalDegree (mem_support_iff.mpr hc)
  rw [polyHalfDegree_def]; fin_cases j <;> dsimp
  · have hle : (X (0 : Fin 1) - 2 : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg]; refine (totalDegree_add _ _).trans (max_le hdeg_X.le ?_)
      rw [MvPolynomial.totalDegree_neg, ← map_ofNat C 2, totalDegree_C]; exact Nat.zero_le 1
    have hge := hge_of_ne (p := X (0 : Fin 1) - 2) <| by
      rw [MvPolynomial.coeff_sub, coeff_X, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ← map_ofNat C 2, coeff_C_of_ne_zero (by simp)]; norm_num
    omega
  · have hle : (3 - X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg]; refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [← map_ofNat C 3, totalDegree_C]; exact Nat.zero_le 1
      · rw [MvPolynomial.totalDegree_neg]; exact hdeg_X.le
    have hge := hge_of_ne (p := 3 - X (0 : Fin 1)) <| by
      rw [MvPolynomial.coeff_sub, ← map_ofNat C 3, coeff_C_of_ne_zero (by simp), coeff_X,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]; norm_num
    omega
private lemma isStrictlyMomentRelaxFeasible_interval_two_three :
    ∃ y₀ : BoundedDegreeIndex (Fin 1) 2 → ℝ,
      IsStrictlyMomentRelaxFeasible 1
        (![X (0 : Fin 1) - 2, 3 - X 0] : Fin 2 → MvPolynomial (Fin 1) ℝ) y₀ := by
  let hsbar : Fin 2 → MvPolynomial (Fin 1) ℝ := ![X 0 - 2, 3 - X 0]
  let x₁ : Fin 1 → ℝ := fun _ ↦ 9 / 4; let x₂ : Fin 1 → ℝ := fun _ ↦ 11 / 4
  let y₀ : BoundedDegreeIndex (Fin 1) 2 → ℝ := fun α ↦
    (1 / 2 : ℝ) * eval x₁ (monomial α.1 1) + (1 / 2 : ℝ) * eval x₂ (monomial α.1 1)
  have hlin : ∀ {p : MvPolynomial (Fin 1) ℝ}, p.totalDegree ≤ 2 →
      truncatedRieszMap 1 y₀ p = (1 / 2 : ℝ) * eval x₁ p + (1 / 2 : ℝ) * eval x₂ p := by
    intro p hp
    have hsplit : truncatedRieszMap 1 y₀ p =
        (1 / 2 : ℝ) * truncatedRieszMap 1 (fun α ↦ eval x₁ (monomial α.1 1)) p +
          (1 / 2 : ℝ) * truncatedRieszMap 1 (fun α ↦ eval x₂ (monomial α.1 1)) p := by
      simp only [truncatedRieszMap_def, y₀, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, truncatedRieszMap_eval_of_totalDegree_le (d := 1) hp,
      truncatedRieszMap_eval_of_totalDegree_le (d := 1) hp]
  refine ⟨y₀, isStrictlyMomentRelaxFeasible_iff.mpr ⟨by simp [y₀]; norm_num, ?_, fun j ↦ ?_⟩⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (momentMatrix_isHermitian 1 _) fun c hc ↦ ?_
    rw [star_trivial, dotProduct_momentMatrix_mulVec]
    let q : MvPolynomial (Fin 1) ℝ := ∑ α : BoundedDegreeIndex (Fin 1) 1, C (c α) * monomial α.1 1
    have hq_deg : (q ^ 2).totalDegree ≤ 2 := (totalDegree_pow _ _).trans (by
      have hq1 : q.totalDegree ≤ 1 := (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α _ ↦
        (totalDegree_mul _ _).trans
          (by rw [totalDegree_C, zero_add]; exact (totalDegree_monomial_le _ _).trans α.2))
      omega)
    rw [show (∑ α : BoundedDegreeIndex (Fin 1) 1, C (c α) * monomial α.1 1) ^ 2 = q ^ 2 from rfl,
      hlin hq_deg, map_pow, map_pow]
    by_contra hnp
    have hsq1 : eval x₁ q = 0 := by nlinarith [sq_nonneg (eval x₁ q), sq_nonneg (eval x₂ q)]
    have hsq2 : eval x₂ q = 0 := by nlinarith [sq_nonneg (eval x₁ q), sq_nonneg (eval x₂ q)]
    let α₀ : BoundedDegreeIndex (Fin 1) 1 := ⟨0, by simp⟩
    let α₁ : BoundedDegreeIndex (Fin 1) 1 := ⟨Finsupp.single 0 1, by simp⟩
    have huniv : (Finset.univ : Finset (BoundedDegreeIndex (Fin 1) 1)) = {α₀, α₁} := by
      ext α; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hdeg : α.1 0 ≤ 1 := by
        have := α.2; rwa [Finsupp.degree_eq_sum, Fin.sum_univ_one] at this
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg with h0 | h1
      · left; exact Subtype.ext (Finsupp.ext fun i ↦ by rw [Fin.eq_zero i]; simpa [α₀] using h0)
      · right; exact Subtype.ext (Finsupp.ext fun i ↦ by rw [Fin.eq_zero i]; simpa [α₁] using h1)
    have hne : α₀ ≠ α₁ := fun h ↦ by
      have := congrArg (fun β : BoundedDegreeIndex (Fin 1) 1 ↦ β.1 0) h; simp [α₀, α₁] at this
    have hev : ∀ x : Fin 1 → ℝ, eval x q = c α₀ + c α₁ * x 0 := fun x ↦ by
      change eval x (∑ α ∈ Finset.univ, C (c α) * monomial α.1 1) = _
      rw [huniv, Finset.sum_pair hne]; simp [α₀, α₁, eval_monomial]
    rw [hev x₁] at hsq1; rw [hev x₂] at hsq2; apply hc; ext α; simp only [Pi.zero_apply]
    rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ α) with rfl | hmem'
    · dsimp [x₁, x₂] at hsq1 hsq2; linarith
    · rw [Finset.mem_singleton.mp hmem']; dsimp [x₁, x₂] at hsq1 hsq2; linarith
  · rw [polyHalfDegree_box_two_three j]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (localizingMatrix_isHermitian 0 _ _) fun c hc ↦ ?_
    rw [star_trivial, dotProduct_localizingMatrix_mulVec]
    let α₀ : BoundedDegreeIndex (Fin 1) 0 := ⟨0, by simp⟩
    have huniv : (Finset.univ : Finset (BoundedDegreeIndex (Fin 1) 0)) = {α₀} := by
      ext α; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext ((Finsupp.degree_eq_zero_iff α.1).mp (by have := α.2; omega))
    rw [show (∑ α : BoundedDegreeIndex (Fin 1) 0, C (c α) * monomial α.1 (1 : ℝ)) = C (c α₀) by
      rw [huniv, Finset.sum_singleton]; simp [α₀]]
    have hc0 : c α₀ ≠ 0 := fun h0 ↦ hc <| funext fun α ↦ by
      have hα : α ∈ ({α₀} : Finset (BoundedDegreeIndex (Fin 1) 0)) := huniv ▸ Finset.mem_univ α
      rw [Finset.mem_singleton.mp hα, h0]; rfl
    have hg_deg : (hsbar j).totalDegree ≤ 2 :=
      (totalDegree_le_two_mul_polyHalfDegree _).trans (by rw [polyHalfDegree_box_two_three j])
    rw [show hsbar j * C (c α₀) ^ 2 = (c α₀ ^ 2) • hsbar j by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow]; ring,
      map_smul, smul_eq_mul, hlin hg_deg]
    have hpos : 0 < c α₀ ^ 2 := sq_pos_of_ne_zero hc0
    have hval : (1 / 2 : ℝ) * eval x₁ (hsbar j) + (1 / 2 : ℝ) * eval x₂ (hsbar j) = 1 / 2 := by
      fin_cases j <;> simp [hsbar, x₁, x₂] <;> norm_num
    nlinarith
/-- Unified counterexample on `n = 1, m = 1, w = 1` with polynomial dynamics `f(x, u, w) = w`,
two-atom disturbance `(1/2) δ_{-1/2} + (1/2) δ_{1/2}`, SOS certificate `R = X 0 ^ 2`, compact
Archimedean `X_{\bar s} = [2, 3]` satisfying Slater's condition at `d = 1`, compact `U = [-1, 1]`,
and admissible `P = 0`: `literalDualSOSVal = 1/4 > 0` while `literalPrimalMomentVal = -15/4` and
`g(u, x) ≤ -15/4 < 0` throughout `U × X_{\bar s}`. -/
theorem counterexample_lemma_dual_and_zero_dual :
    let F : Fin 1 → MvPolynomial (Fin 1 ⊕ Fin 1 ⊕ Fin 1) ℝ := fun _ ↦ X (Sum.inr (Sum.inr 0))
    let μw : Measure (Fin 1 → ℝ) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ (-1 / 2 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ (1 / 2 : ℝ))
    let R : MvPolynomial (Fin 1) ℝ := X 0 ^ 2
    let g : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ := synthesisStepPoly F μw R
    let hsbar : Fin 2 → MvPolynomial (Fin 1) ℝ := ![X 0 - 2, 3 - X 0]
    let hU : Fin 1 → MvPolynomial (Fin 1) ℝ := ![(1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2]
    let U : Set (Fin 1 → ℝ) := basicClosedSet (Set.range hU)
    let P : Fin 1 → MvPolynomial (Fin 1) ℝ := 0
    (IsProbabilityMeasure μw ∧
      (∀ β : Fin 1 →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw) ∧
      IsSumSq R ∧ U.Nonempty ∧ IsCompact U ∧ ∀ x, evalPolyController P x ∈ U) ∧
    ((basicClosedSet (Set.range hsbar)).Nonempty ∧
      IsCompact (basicClosedSet (Set.range hsbar)) ∧
      (AddSubmonoid.quadraticModuleClosure (Set.range hsbar)).IsArchimedeanQuadraticModule) ∧
    (∃ y₀, IsStrictlyMomentRelaxFeasible 1 hsbar y₀) ∧
    (IsLiteralDualSOSFeasible 1 g P (1 / 4) ∧
      literalDualSOSVal 1 g P = ((1 / 4 : ℝ) : EReal)) ∧
    literalPrimalMomentVal 1 hsbar U g = ((-15 / 4 : ℝ) : EReal) ∧
    literalPrimalMomentVal 1 hsbar U g ≠ literalDualSOSVal 1 g P ∧
    ∀ u ∈ U, ∀ x ∈ basicClosedSet (Set.range hsbar), eval (Sum.elim u x) g ≤ -15 / 4 := by
  intro F μw R g hsbar hU U P
  let v₁ : Fin 1 → ℝ := fun _ ↦ -1 / 2; let v₂ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hc_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hprob : IsProbabilityMeasure μw := ⟨by
    simp only [μw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hmom : ∀ β : Fin 1 →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw :=
    fun β ↦ integrable_eval_monomial_add_smul hc_ne hc_ne
      (integrable_eval_monomial_dirac v₁ β) (integrable_eval_monomial_dirac v₂ β)
  have hU_arch :
      (AddSubmonoid.quadraticModuleClosure (Set.range hU)).IsArchimedeanQuadraticModule := by
    have hM := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (Set.range hU)
    refine AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq.mpr ⟨hM, fun i ↦ ?_⟩
    fin_cases i; exact ⟨1, by simpa [hU] using
      AddSubmonoid.subset_quadraticModuleClosure (Set.range hU) ⟨0, rfl⟩⟩
  have hU_comp : IsCompact (basicClosedSet (Set.range hU)) :=
    basicClosedSet_quadraticModuleClosure (Set.range hU) ▸ hU_arch.isCompact_basicClosedSet
  have h0_mem_U : (0 : Fin 1 → ℝ) ∈ U := by
    rw [mem_basicClosedSet_range_iff]; intro i; fin_cases i; simp [hU]
  have hP_adm : ∀ x, evalPolyController P x ∈ U := fun x ↦ by
    have hev : evalPolyController P x = 0 := funext fun k ↦ by
      rw [evalPolyController_apply]; simp [P]
    rwa [hev]
  have hg_eval : ∀ u x : Fin 1 → ℝ, eval (Sum.elim u x) g = 1 / 4 - (x 0) ^ 2 := by
    intro u x; rw [eval_synthesisStepPoly F hmom R u x]
    have hd1 : Integrable (fun v ↦ eval (evalPolyDynamics F x u v) R)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac v₁) :=
      (integrable_dirac (by simp [R, F])).smul_measure hc_ne
    have hd2 : Integrable (fun v ↦ eval (evalPolyDynamics F x u v) R)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac v₂) :=
      (integrable_dirac (by simp [R, F])).smul_measure hc_ne
    rw [integral_add_measure hd1 hd2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]; simp [F, R, v₁, v₂]; ring
  have hctrl_eq : ∀ u : Fin 1 → ℝ, evalControlAt g u = C (1 / 4) - X 0 ^ 2 := fun u ↦
    MvPolynomial.funext fun x ↦ by simp [hg_eval]
  have hsubst_eq : substControllerPoly P g = C (1 / 4) - X 0 ^ 2 :=
    MvPolynomial.funext fun x ↦ by simp [hg_eval]
  have hArch :
      (AddSubmonoid.quadraticModuleClosure (Set.range hsbar)).IsArchimedeanQuadraticModule :=
    isArchimedeanQuadraticModule_of_box_bounds (a := fun _ ↦ 2) (b := fun _ ↦ 3)
      (fun i ↦ by fin_cases i; exact ⟨0, by dsimp [hsbar]; rw [map_ofNat]⟩)
      (fun i ↦ by fin_cases i; exact ⟨1, by dsimp [hsbar]; rw [map_ofNat]⟩)
  have hK_comp : IsCompact (basicClosedSet (Set.range hsbar)) :=
    basicClosedSet_quadraticModuleClosure (Set.range hsbar) ▸ hArch.isCompact_basicClosedSet
  have hx2_mem : (fun _ : Fin 1 ↦ (2 : ℝ)) ∈ basicClosedSet (Set.range hsbar) := by
    rw [mem_basicClosedSet_range_iff]; intro j; fin_cases j <;> simp [hsbar]; norm_num
  have hdual_feas : IsLiteralDualSOSFeasible 1 g P (1 / 4) :=
    ⟨X 0 ^ 2, isBoundedDegreeSOS_sq (by simp), by rw [hsubst_eq]; ring⟩
  have hdual_val : literalDualSOSVal 1 g P = ((1 / 4 : ℝ) : EReal) := by
    refine le_antisymm (sInf_le ⟨1 / 4, hdual_feas, rfl⟩) ?_
    rw [literalDualSOSVal_def, le_sInf_iff, Set.forall_mem_image]; rintro lam ⟨s₀, hs₀, heq⟩
    have hev0 := congrArg (eval (0 : Fin 1 → ℝ)) heq
    rw [hsubst_eq] at hev0; simp only [map_sub, map_pow, eval_C, eval_X, Pi.zero_apply] at hev0
    exact EReal.coe_le_coe_iff.mpr (by linarith [hs₀.eval_nonneg (0 : Fin 1 → ℝ)])
  have hprimal_val : literalPrimalMomentVal 1 hsbar U g = ((-15 / 4 : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [literalPrimalMomentVal_def, sSup_le_iff]; rintro _ ⟨y, σ, ⟨hy, hσ⟩, rfl⟩
      have hup : IsPutinarSOSUpperBound 1 hsbar (C (1 / 4) - X 0 ^ 2) (-15 / 4) := by
        refine isPutinarSOSUpperBound_iff.mpr
          ⟨(X 0 - C 2) ^ 2, ![C 4, 0], isBoundedDegreeSOS_sq ?_, fun j ↦ ?_, ?_⟩
        · rw [sub_eq_add_neg]; refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
          rw [MvPolynomial.totalDegree_neg, totalDegree_C]; exact Nat.zero_le 1
        · fin_cases j
          · dsimp; rw [polyHalfDegree_box_two_three 0]; exact isBoundedDegreeSOS_C _ (by norm_num)
          · dsimp; exact isBoundedDegreeSOS_zero _
        · exact MvPolynomial.funext fun x ↦ by simp [Fin.sum_univ_two, hsbar]; ring
      exact EReal.coe_le_coe_iff.mpr
        ((hctrl_eq 0 ▸ hσ 0 h0_mem_U).trans (hup.truncatedRieszMap_le hy))
    · let y₂ : BoundedDegreeIndex (Fin 1) 2 → ℝ :=
        fun α ↦ eval (fun _ : Fin 1 ↦ (2 : ℝ)) (monomial α.1 1)
      have hy₂ :=
        isMomentRelaxFeasible_eval_of_mem (fun j ↦ (polyHalfDegree_box_two_three j).le) hx2_mem
      have hdeg_q : (C (1 / 4) - X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 2 := by
        rw [sub_eq_add_neg]
        refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; omega) ?_)
        rw [MvPolynomial.totalDegree_neg]
        exact (totalDegree_pow _ _).trans (by rw [totalDegree_X])
      exact le_sSup ⟨y₂, -15 / 4, ⟨hy₂, fun u _ ↦ by
        rw [hctrl_eq u, truncatedRieszMap_eval_of_totalDegree_le (d := 1) hdeg_q]
        simp; norm_num⟩, rfl⟩
  have hneq : literalPrimalMomentVal 1 hsbar U g ≠ literalDualSOSVal 1 g P := by
    rw [hprimal_val, hdual_val]; intro heq
    have := EReal.coe_eq_coe_iff.mp heq; norm_num at this
  have hpwise : ∀ u ∈ U, ∀ x ∈ basicClosedSet (Set.range hsbar),
      eval (Sum.elim u x) g ≤ -15 / 4 := fun u _ x hx ↦ by
    have hx0 := mem_basicClosedSet_range_iff.mp hx 0
    simp only [hsbar, Matrix.cons_val_zero, map_sub, eval_X, map_ofNat] at hx0
    rw [hg_eval]; nlinarith
  exact ⟨⟨hprob, hmom, (IsSquare.sq (X 0)).isSumSq, ⟨0, h0_mem_U⟩, hU_comp, hP_adm⟩,
    ⟨⟨fun _ ↦ 2, hx2_mem⟩, hK_comp, hArch⟩, isStrictlyMomentRelaxFeasible_interval_two_three,
    ⟨hdual_feas, hdual_val⟩, hprimal_val, hneq, hpwise⟩
end LiteralProgramsAndCounterexample

section RepairedSynthesisDuality
variable {m n w ls : ℕ}
/-- Pointwise soundness of an order-`d` Putinar SOS lower bound for `substControllerPoly P g`. -/
theorem le_eval_substControllerPoly_of_isPutinarSOSLowerBound {d : ℕ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {P : Fin m → MvPolynomial (Fin n) ℝ}
    {g : MvPolynomial (Fin m ⊕ Fin n) ℝ} {σ : ℝ}
    (hcert : IsPutinarSOSLowerBound d hsbar (substControllerPoly P g) σ)
    {x : Fin n → ℝ} (hx : x ∈ basicClosedSet (Set.range hsbar)) :
    σ ≤ eval (Sum.elim (evalPolyController P x) x) g := by
  simpa [eval_substControllerPoly] using hcert.le_eval_of_mem hx
/-- Quantitative one-step conditional expectation lower bound from `IsPutinarSOSLowerBound`. -/
theorem eval_add_le_nextStateExpectation_of_isPutinarSOSLowerBound {d : ℕ}
    {F : Fin n → MvPolynomial (Fin n ⊕ Fin m ⊕ Fin w) ℝ} {μw : Measure (Fin w → ℝ)}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    {R : MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {P : Fin m → MvPolynomial (Fin n) ℝ} {σ : ℝ}
    (hcert : IsPutinarSOSLowerBound d hsbar
      (substControllerPoly P (synthesisStepPoly F μw R)) σ)
    {x : Fin n → ℝ} (hx : x ∈ basicClosedSet (Set.range hsbar)) :
    eval x R + σ ≤
      nextStateExpectation (evalPolyDynamics F) μw (evalPolyController P)
        (fun x' ↦ eval x' R) x := by
  have hle := hcert.le_eval_of_mem hx
  rw [substControllerPoly_synthesisStepPoly, map_sub,
    eval_polyNextExpectation F P hmom R x] at hle
  linarith
/-- **Repaired Lemma 8 (one-step submartingale synthesis certificate)**. -/
theorem synthesis_step_nonneg_of_isPutinarSOSLowerBound {d : ℕ}
    {F : Fin n → MvPolynomial (Fin n ⊕ Fin m ⊕ Fin w) ℝ} {μw : Measure (Fin w → ℝ)}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    {R : MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {P : Fin m → MvPolynomial (Fin n) ℝ} {σ : ℝ}
    (hcert : IsPutinarSOSLowerBound d hsbar
      (substControllerPoly P (synthesisStepPoly F μw R)) σ)
    (hσ : 0 ≤ σ) {x : Fin n → ℝ} (hx : x ∈ basicClosedSet (Set.range hsbar)) :
    0 ≤ eval (Sum.elim (evalPolyController P x) x) (synthesisStepPoly F μw R) ∧
      eval x R ≤
        nextStateExpectation (evalPolyDynamics F) μw (evalPolyController P)
          (fun x' ↦ eval x' R) x :=
  ⟨hσ.trans (le_eval_substControllerPoly_of_isPutinarSOSLowerBound hcert hx),
    by linarith [eval_add_le_nextStateExpectation_of_isPutinarSOSLowerBound hmom hcert hx]⟩
/-- **Repaired Lemma 8 (max–min synthesis lower bound)**. -/
theorem le_sup_inf_synthesis_of_isPutinarSOSLowerBound {d : ℕ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {U : Set (Fin m → ℝ)}
    {A : Set (Fin m → MvPolynomial (Fin n) ℝ)}
    (hA : ∀ Q ∈ A, ∀ x ∈ basicClosedSet (Set.range hsbar), evalPolyController Q x ∈ U)
    {P : Fin m → MvPolynomial (Fin n) ℝ} (hP : P ∈ A)
    {g : MvPolynomial (Fin m ⊕ Fin n) ℝ} {σ : ℝ}
    (hcert : IsPutinarSOSLowerBound d hsbar (substControllerPoly P g) σ) :
    (∀ x ∈ basicClosedSet (Set.range hsbar),
      evalPolyController P x ∈ U ∧ σ ≤ eval (Sum.elim (evalPolyController P x) x) g) ∧
      (σ : EReal) ≤
        ⨆ Q ∈ A, sInf ((fun x ↦ (eval (Sum.elim (evalPolyController Q x) x) g : EReal)) ''
          basicClosedSet (Set.range hsbar)) := by
  refine ⟨fun x hx ↦
    ⟨hA P hP x hx, le_eval_substControllerPoly_of_isPutinarSOSLowerBound hcert hx⟩,
    le_iSup₂_of_le P hP ?_⟩
  rw [le_sInf_iff, Set.forall_mem_image]
  exact fun x hx ↦ EReal.coe_le_coe_iff.mpr
    (le_eval_substControllerPoly_of_isPutinarSOSLowerBound hcert hx)
/-- Weak moment–SOS synthesis duality per controller `P`. -/
theorem sosMaxLowerBound_synthesis_le_momentMinVal (d : ℕ)
    (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (P : Fin m → MvPolynomial (Fin n) ℝ)
    (g : MvPolynomial (Fin m ⊕ Fin n) ℝ) :
    sosMaxLowerBound d hsbar (substControllerPoly P g) ≤
      momentMinVal d hsbar (substControllerPoly P g) :=
  sosMaxLowerBound_le_momentMinVal d hsbar (substControllerPoly P g)
/-- Moment relaxation lower-bounds the worst-case state value of `P` on `X_{\bar s}` under degree
bounds `(substControllerPoly P g).totalDegree ≤ 2 * d` and `∀ j, polyHalfDegree (hsbar j) ≤ d`. -/
theorem momentMinVal_synthesis_le_sInf {d : ℕ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {P : Fin m → MvPolynomial (Fin n) ℝ} {g : MvPolynomial (Fin m ⊕ Fin n) ℝ}
    (hdeg : (substControllerPoly P g).totalDegree ≤ 2 * d)
    (hd : ∀ j : Fin ls, polyHalfDegree (hsbar j) ≤ d) :
    momentMinVal d hsbar (substControllerPoly P g) ≤
      sInf ((fun x ↦ (eval (Sum.elim (evalPolyController P x) x) g : EReal)) ''
        basicClosedSet (Set.range hsbar)) := by
  rw [le_sInf_iff, Set.forall_mem_image]; intro x hx
  simpa [eval_substControllerPoly] using momentMinVal_le_eval_of_mem hdeg hd hx
/-- Weak moment–SOS synthesis duality maximized over any controller family `A`. -/
theorem sup_sosMaxLowerBound_le_sup_momentMinVal (d : ℕ)
    (hsbar : Fin ls → MvPolynomial (Fin n) ℝ)
    (A : Set (Fin m → MvPolynomial (Fin n) ℝ)) (g : MvPolynomial (Fin m ⊕ Fin n) ℝ) :
    (⨆ P ∈ A, sosMaxLowerBound d hsbar (substControllerPoly P g)) ≤
      ⨆ P ∈ A, momentMinVal d hsbar (substControllerPoly P g) :=
  iSup₂_mono fun P _ ↦ sosMaxLowerBound_synthesis_le_momentMinVal d hsbar P g
/-- Maximized moment relaxation lower-bounds the true max–min value over bounded-degree `A`. -/
theorem sup_momentMinVal_le_sup_sInf {d : ℕ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {A : Set (Fin m → MvPolynomial (Fin n) ℝ)} {g : MvPolynomial (Fin m ⊕ Fin n) ℝ}
    (hdeg : ∀ P ∈ A, (substControllerPoly P g).totalDegree ≤ 2 * d)
    (hd : ∀ j : Fin ls, polyHalfDegree (hsbar j) ≤ d) :
    (⨆ P ∈ A, momentMinVal d hsbar (substControllerPoly P g)) ≤
      ⨆ P ∈ A, sInf ((fun x ↦ (eval (Sum.elim (evalPolyController P x) x) g : EReal)) ''
        basicClosedSet (Set.range hsbar)) :=
  iSup₂_mono fun P hP ↦ momentMinVal_synthesis_le_sInf (hdeg P hP) hd
/-- **Repaired Lemma 9 (per-controller zero duality gap under Slater)**. -/
theorem sosMaxLowerBound_eq_momentMinVal_synthesis_of_slater {d : ℕ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {P : Fin m → MvPolynomial (Fin n) ℝ}
    {g : MvPolynomial (Fin m ⊕ Fin n) ℝ}
    (hdeg : (substControllerPoly P g).totalDegree ≤ 2 * d)
    (hd : ∀ j : Fin ls, polyHalfDegree (hsbar j) ≤ d)
    {y₀ : BoundedDegreeIndex (Fin n) (2 * d) → ℝ}
    (hy₀ : IsStrictlyMomentRelaxFeasible d hsbar y₀) :
    sosMaxLowerBound d hsbar (substControllerPoly P g) =
      momentMinVal d hsbar (substControllerPoly P g) :=
  sosMaxLowerBound_eq_momentMinVal_of_slater hdeg hd hy₀
/-- **Repaired Lemma 9 (certificate attainment under Slater)**. -/
theorem exists_isPutinarSOSLowerBound_synthesis_of_slater {d : ℕ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {P : Fin m → MvPolynomial (Fin n) ℝ}
    {g : MvPolynomial (Fin m ⊕ Fin n) ℝ}
    (hdeg : (substControllerPoly P g).totalDegree ≤ 2 * d)
    (hd : ∀ j : Fin ls, polyHalfDegree (hsbar j) ≤ d)
    {y₀ : BoundedDegreeIndex (Fin n) (2 * d) → ℝ}
    (hy₀ : IsStrictlyMomentRelaxFeasible d hsbar y₀)
    (hfin : ⊥ < momentMinVal d hsbar (substControllerPoly P g)) :
    ∃ σ : ℝ, IsPutinarSOSLowerBound d hsbar (substControllerPoly P g) σ ∧
      (σ : EReal) = momentMinVal d hsbar (substControllerPoly P g) ∧
      ∀ x ∈ basicClosedSet (Set.range hsbar),
        σ ≤ eval (Sum.elim (evalPolyController P x) x) g := by
  obtain ⟨σ, hcert, heq⟩ :=
    exists_isPutinarSOSLowerBound_eq_momentMinVal_of_slater hdeg hd hy₀ hfin
  exact ⟨σ, hcert, heq, fun x hx ↦ le_eval_substControllerPoly_of_isPutinarSOSLowerBound hcert hx⟩
/-- **Repaired Lemma 9 (controller-family zero duality gap under Slater)**. -/
theorem sup_sosMaxLowerBound_eq_sup_momentMinVal_of_slater {d : ℕ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {A : Set (Fin m → MvPolynomial (Fin n) ℝ)} {g : MvPolynomial (Fin m ⊕ Fin n) ℝ}
    (hdeg : ∀ P ∈ A, (substControllerPoly P g).totalDegree ≤ 2 * d)
    (hd : ∀ j : Fin ls, polyHalfDegree (hsbar j) ≤ d)
    {y₀ : BoundedDegreeIndex (Fin n) (2 * d) → ℝ}
    (hy₀ : IsStrictlyMomentRelaxFeasible d hsbar y₀) :
    (⨆ P ∈ A, sosMaxLowerBound d hsbar (substControllerPoly P g)) =
      ⨆ P ∈ A, momentMinVal d hsbar (substControllerPoly P g) :=
  iSup_congr fun P ↦ iSup_congr fun hP ↦
    sosMaxLowerBound_eq_momentMinVal_synthesis_of_slater (hdeg P hP) hd hy₀
/-- **Asymptotic Putinar synthesis convergence (`d → ∞`, fixed controller `P`)**. -/
theorem iSup_sosMaxLowerBound_synthesis_eq {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range hsbar)).IsArchimedeanQuadraticModule)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (g : MvPolynomial (Fin m ⊕ Fin n) ℝ) :
    ⨆ d : ℕ, sosMaxLowerBound d hsbar (substControllerPoly P g) =
      sInf ((fun x ↦ (eval (Sum.elim (evalPolyController P x) x) g : EReal)) ''
        basicClosedSet (Set.range hsbar)) := by
  rw [iSup_sosMaxLowerBound_eq_sInf_eval hArch (substControllerPoly P g)]
  simp_rw [eval_substControllerPoly]
/-- **Asymptotic Putinar synthesis convergence (`d → ∞`, controller family `A`)**. -/
theorem iSup_sup_sosMaxLowerBound_eq_max_min {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range hsbar)).IsArchimedeanQuadraticModule)
    (A : Set (Fin m → MvPolynomial (Fin n) ℝ)) (g : MvPolynomial (Fin m ⊕ Fin n) ℝ) :
    (⨆ d : ℕ, ⨆ P ∈ A, sosMaxLowerBound d hsbar (substControllerPoly P g)) =
      ⨆ P ∈ A, sInf ((fun x ↦ (eval (Sum.elim (evalPolyController P x) x) g : EReal)) ''
        basicClosedSet (Set.range hsbar)) := by
  rw [iSup_comm]; refine iSup_congr fun P ↦ ?_
  rw [iSup_comm]; exact iSup_congr fun _ ↦ iSup_sosMaxLowerBound_synthesis_eq hArch P g
/-- **Asymptotic primal moment synthesis convergence (`d ≥ d₀`)**. -/
theorem iSup_momentMinVal_synthesis_eq_of_ge {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range hsbar)).IsArchimedeanQuadraticModule)
    {P : Fin m → MvPolynomial (Fin n) ℝ} {g : MvPolynomial (Fin m ⊕ Fin n) ℝ} {d₀ : ℕ}
    (hdeg : (substControllerPoly P g).totalDegree ≤ 2 * d₀)
    (hd : ∀ j : Fin ls, polyHalfDegree (hsbar j) ≤ d₀) :
    (⨆ (d : ℕ) (_ : d₀ ≤ d), momentMinVal d hsbar (substControllerPoly P g)) =
      sInf ((fun x ↦ (eval (Sum.elim (evalPolyController P x) x) g : EReal)) ''
        basicClosedSet (Set.range hsbar)) := by
  refine le_antisymm (iSup₂_le fun d hd₀ ↦ momentMinVal_synthesis_le_sInf
    (hdeg.trans (Nat.mul_le_mul_left 2 hd₀)) (fun j ↦ (hd j).trans hd₀)) ?_
  rw [← iSup_sosMaxLowerBound_synthesis_eq hArch P g]; refine iSup_le fun d ↦ ?_
  exact (sosMaxLowerBound_mono (le_max_left d d₀) hsbar (substControllerPoly P g)).trans
    ((sosMaxLowerBound_synthesis_le_momentMinVal (max d d₀) hsbar P g).trans
      (le_iSup₂ (f := fun k _ ↦ momentMinVal k hsbar (substControllerPoly P g))
        (max d d₀) (le_max_right d d₀)))
end RepairedSynthesisDuality

end Papers.arxiv_2603_25816
end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Linear Operators on
   Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back",
   arXiv:2602.10926 (v1), https://arxiv.org/abs/2602.10926. Original paper copyright (c) 2026
   Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2602_10926.ConstCoeffGroup
public import Papers.arxiv_2602_10926.PolyLFSpace

import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Logarithm
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.NumberTheory.PrimeCounting
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic

/-! # Set $\mathfrak{d}$ of Generators of Well-Defined Polynomial Evolution Semigroups
Chapter 9, §§9.1–9.2 & Problems of di Dio (*Linear Operators on Polynomials and $K$-Positivity
Preserver*, `arXiv:2602.10926v1`, lines 4507–5036, 5161–5180) under standard Lean axioms:
`IsEvolutionSolution`, `fdSet`, `bddTotalDegree_of_analyticOnNhd_univ` (Ch. 9, Problem 1),
`fdSet_tfae` (Theorem 118), `fdExp`, Taylor/Euler limits (Corollary 119,
Ch. 9, Problem 2), Erratum #5 (`not_tendsto_omitted_t_forwardEuler_zero`, line 4705 omits $t$),
shift examples & Proposition 120, `primeShiftOp`, repaired Jordan classification
(Example 125, Erratum #6 omitting $V = \{0\}$), and Corollary 4.5. -/
public section
noncomputable section
namespace Papers.arxiv_2602_10926
open Filter Function MvPolynomial Set Topology
private abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ
private abbrev PolyEnd (n : ℕ) := Module.End ℝ (MvPolynomial (Fin n) ℝ)
private abbrev PolySub (n : ℕ) := Submodule ℝ (MvPolynomial (Fin n) ℝ)
private abbrev FinCLM (m : ℕ) := (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)
/-! ### 1. Analytic Degree Bounds (Ch. 9, Problem 1) and the Set $\mathfrak{d}$ -/
section EvolutionDefs
variable {n : ℕ}
/-- A polynomial curve `u : ℝ → MvPolynomial (Fin n) ℝ` is an **evolution solution** for $A$ with
initial datum $f_0$ if $u(0) = f_0$, all coefficients are real-analytic on $\mathbb{R}$, and
$\frac{d}{dt}(u(t))_\alpha = (A(u(t)))_\alpha$ (lines 4538–4561 of `arXiv:2602.10926v1`). -/
@[nolint defsWithUnderscore]
def IsEvolutionSolution (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (f₀ : MvPolynomial (Fin n) ℝ) (u : ℝ → MvPolynomial (Fin n) ℝ) : Prop :=
  u 0 = f₀ ∧ (∀ α : Fin n →₀ ℕ, AnalyticOnNhd ℝ (fun t ↦ (u t).coeff α) Set.univ) ∧
    (∀ (α : Fin n →₀ ℕ) (t : ℝ), HasDerivAt (fun s ↦ (u s).coeff α) ((A (u t)).coeff α) t)
theorem isEvolutionSolution_def (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (f₀ : MvPolynomial (Fin n) ℝ) (u : ℝ → MvPolynomial (Fin n) ℝ) :
    IsEvolutionSolution A f₀ u ↔ u 0 = f₀ ∧
      (∀ α : Fin n →₀ ℕ, AnalyticOnNhd ℝ (fun t ↦ (u t).coeff α) Set.univ) ∧ (∀ (α : Fin n →₀ ℕ)
        (t : ℝ), HasDerivAt (fun s ↦ (u s).coeff α) ((A (u t)).coeff α) t) := by rfl
theorem IsEvolutionSolution.zero_eq {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    {f₀ : MvPolynomial (Fin n) ℝ} {u : ℝ → MvPolynomial (Fin n) ℝ}
    (hu : IsEvolutionSolution A f₀ u) : u 0 = f₀ := hu.1
theorem IsEvolutionSolution.analyticOnNhd_coeff {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    {f₀ : MvPolynomial (Fin n) ℝ} {u : ℝ → MvPolynomial (Fin n) ℝ}
    (hu : IsEvolutionSolution A f₀ u) (α : Fin n →₀ ℕ) :
    AnalyticOnNhd ℝ (fun t ↦ (u t).coeff α) Set.univ := hu.2.1 α
theorem IsEvolutionSolution.hasDerivAt_coeff {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    {f₀ : MvPolynomial (Fin n) ℝ} {u : ℝ → MvPolynomial (Fin n) ℝ}
    (hu : IsEvolutionSolution A f₀ u) (α : Fin n →₀ ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ (u s).coeff α) ((A (u t)).coeff α) t := hu.2.2 α t
/-- A linear operator $A$ on $\mathbb{R}[x_1,\dots,x_n]$ generates a **well-defined evolution
semigroup** $(e^{tA})_{t \in \mathbb{R}}$ if a global analytic evolution family exists. -/
@[nolint defsWithUnderscore]
def HasWellDefinedSemigroup (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) : Prop :=
  ∃ T : ℝ → Module.End ℝ (MvPolynomial (Fin n) ℝ),
    ∀ f₀ : MvPolynomial (Fin n) ℝ, IsEvolutionSolution A f₀ (fun t ↦ T t f₀)
theorem hasWellDefinedSemigroup_def (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) :
    HasWellDefinedSemigroup A ↔ ∃ T : ℝ → Module.End ℝ (MvPolynomial (Fin n) ℝ),
      ∀ f₀ : MvPolynomial (Fin n) ℝ, IsEvolutionSolution A f₀ (fun t ↦ T t f₀) := by rfl
/-- Definition 117: the set $\mathfrak{d}$ of linear operators on
$\mathbb{R}[x_1,\dots,x_n]$ whose evolution family $(e^{tA})_{t \in \mathbb{R}}$ is well-defined. -/
@[nolint defsWithUnderscore]
def fdSet (n : ℕ) : Set (Module.End ℝ (MvPolynomial (Fin n) ℝ)) := {A | HasWellDefinedSemigroup A}
theorem fdSet_def (n : ℕ) :
    fdSet n = {A : Module.End ℝ (MvPolynomial (Fin n) ℝ) | HasWellDefinedSemigroup A} := by rfl
@[simp, grind =] theorem mem_fdSet_iff {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    A ∈ fdSet n ↔ HasWellDefinedSemigroup A := by rfl
private lemma not_countable_Ioo {a b : ℝ} (hab : a < b) : ¬ (Set.Ioo a b).Countable := fun hcnt ↦ by
  let g : ℝ → ℝ := fun x ↦ a + (b - a) * (1 + Real.exp x)⁻¹
  have hsub : g ⁻¹' Set.Ioo a b = Set.univ := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioo, Set.mem_univ, iff_true, g]
    have hexp : 0 < Real.exp x := Real.exp_pos x; have hba : 0 < b - a := sub_pos.mpr hab
    have h1 : 0 < (1 + Real.exp x)⁻¹ := inv_pos.mpr (by linarith)
    have h2 : (1 + Real.exp x)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact ⟨by nlinarith, by nlinarith⟩
  exact Cardinal.not_countable_real (hsub ▸ hcnt.preimage fun x y hxy ↦ Real.exp_injective <|
    add_left_cancel <| inv_injective <| mul_left_cancel₀ (sub_ne_zero.mpr hab.ne')
      (add_left_cancel hxy))
private lemma countable_zeros_of_analyticOnNhd {f : ℝ → ℝ} {U : Set ℝ} (hU : IsPreconnected U)
    (hf : AnalyticOnNhd ℝ f U) {t₁ : ℝ} (ht₁ : t₁ ∈ U) (hne : f t₁ ≠ 0) :
    {t ∈ U | f t = 0}.Countable := by
  let Z : Set ℝ := {t ∈ U | f t = 0}
  have hiso : ∀ t : Z, ∃ q : ℚ × ℚ, (q.1 : ℝ) < t.1 ∧ t.1 < (q.2 : ℝ) ∧
      ∀ s ∈ Z, (q.1 : ℝ) < s → s < (q.2 : ℝ) → s = t.1 := fun ⟨t, htU, _⟩ ↦ by
    rcases (hf t htU).eventually_eq_zero_or_eventually_ne_zero with hzero | hne_nhds
    · exact False.elim (hne (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU htU hzero ht₁))
    · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne_nhds
      obtain ⟨r, hr_pos, hr⟩ := hne_nhds
      obtain ⟨q₁, _, hq₁⟩ := exists_rat_btwn (sub_lt_self t (half_pos hr_pos))
      obtain ⟨q₂, hq₂, _⟩ := exists_rat_btwn (lt_add_of_pos_right t (half_pos hr_pos))
      refine ⟨(q₁, q₂), hq₁, hq₂, fun s hs h1 h2 ↦ ?_⟩; by_contra hst
      exact hr (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩) hst hs.2
  choose φ hφ using hiso
  have : Countable Z := Function.Injective.countable (f := φ) fun x y hxy ↦ Subtype.ext <| by
    have hx := hφ x; rw [hxy] at hx; exact (hφ y).2.2 x.1 x.2 hx.1 hx.2.1
  exact Set.to_countable Z
private lemma bddTotalDegree_of_analyticOnNhd_preconnected {u : ℝ → Poly n} {U : Set ℝ}
    (hU_pre : IsPreconnected U) (hU_unc : ¬ U.Countable)
    (hu : ∀ α : Fin n →₀ ℕ, AnalyticOnNhd ℝ (fun t ↦ (u t).coeff α) U) :
    ∃ D : ℕ, ∀ t ∈ U, (u t).totalDegree ≤ D := by
  let S : Set (Fin n →₀ ℕ) := {α | ∃ t ∈ U, (u t).coeff α ≠ 0}
  let Z : (Fin n →₀ ℕ) → Set ℝ := fun α ↦ {t ∈ U | (u t).coeff α = 0}
  have hunion_cnt : (⋃ α ∈ S, Z α).Countable := (Set.to_countable S).biUnion fun α ⟨t₁, ht₁, h⟩ ↦
    countable_zeros_of_analyticOnNhd hU_pre (hu α) ht₁ h
  have hdiff_ne : (U \ ⋃ α ∈ S, Z α).Nonempty := by
    by_contra hemp
    exact hU_unc (hunion_cnt.mono (Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hemp)))
  obtain ⟨t₀, ht₀U, ht₀Z⟩ := hdiff_ne
  refine ⟨(u t₀).totalDegree, fun t htU ↦ Finset.sup_le fun α hα ↦ MvPolynomial.le_totalDegree <|
    MvPolynomial.mem_support_iff.mpr fun h0 ↦
      ht₀Z (Set.mem_biUnion ⟨t, htU, MvPolynomial.mem_support_iff.mp hα⟩ ⟨ht₀U, h0⟩)⟩
/-- **Uniform Degree Bound for Analytic Polynomial Families** (Ch. 9, Problem 1). -/
theorem bddTotalDegree_of_analyticOnNhd_univ {u : ℝ → MvPolynomial (Fin n) ℝ}
    (hu : ∀ α : Fin n →₀ ℕ, AnalyticOnNhd ℝ (fun t ↦ (u t).coeff α) Set.univ) :
    ∃ D : ℕ, ∀ t : ℝ, (u t).totalDegree ≤ D :=
  let ⟨D, hD⟩ := bddTotalDegree_of_analyticOnNhd_preconnected isPreconnected_univ
    Cardinal.not_countable_real hu
  ⟨D, fun t ↦ hD t (Set.mem_univ t)⟩
private lemma poly_eq_sum_support (p : Poly n) :
    p = ∑ α ∈ p.support, p.coeff α • monomial α (1 : ℝ) := by
  ext β; rw [MvPolynomial.coeff_sum]; by_cases hβ : β ∈ p.support
  · rw [Finset.sum_eq_single β (fun α _ h ↦ by simp [MvPolynomial.coeff_monomial, h])
      (fun hn ↦ absurd hβ hn)]; simp
  · rw [Finset.sum_eq_zero fun α hα ↦ by
      simp [MvPolynomial.coeff_monomial, show α ≠ β from fun h ↦ hβ (h ▸ hα)]]
    exact MvPolynomial.notMem_support_iff.mp hβ
private lemma poly_eq_sum_multiIndexLe {p : Poly n} {D : ℕ} (hp : p.totalDegree ≤ D) :
    p = ∑ γ ∈ multiIndexLe n D, p.coeff γ • monomial γ (1 : ℝ) := by
  conv_lhs => rw [poly_eq_sum_support p]
  exact Finset.sum_subset (fun γ hγ ↦ mem_multiIndexLe.mpr ((MvPolynomial.le_totalDegree hγ).trans
    hp)) fun γ _ hγ ↦ by rw [MvPolynomial.notMem_support_iff.mp hγ, zero_smul]
private lemma linear_coeff_eq_sum_multiIndexLe (L : PolyEnd n) {p : Poly n} {D : ℕ}
    (hp : p.totalDegree ≤ D) (β : Fin n →₀ ℕ) :
    (L p).coeff β = ∑ γ ∈ multiIndexLe n D, p.coeff γ * (L (monomial γ 1)).coeff β := by
  conv_lhs => rw [poly_eq_sum_multiIndexLe hp]; rw [map_sum, MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun γ _ ↦ by rw [map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
private lemma pow_totalDegree_le_of_deriv_on_open {A : PolyEnd n} {u : ℝ → Poly n} {U : Set ℝ}
    (hU : IsOpen U) {D : ℕ} (huD : ∀ t ∈ U, (u t).totalDegree ≤ D) (hderiv : ∀ (α : Fin n →₀ ℕ),
      ∀ t ∈ U, HasDerivAt (fun s ↦ (u s).coeff α) ((A (u t)).coeff α) t) :
    ∀ (k : ℕ), ∀ t ∈ U, ((A ^ k) (u t)).totalDegree ≤ D := by
  have hAuD : ∀ t ∈ U, (A (u t)).totalDegree ≤ D := fun t ht ↦ Finset.sup_le fun β hβ ↦ by
    by_contra! hgt; have hz : (fun s ↦ (u s).coeff β) =ᶠ[𝓝 t] 0 := by
      filter_upwards [hU.mem_nhds ht] with s hs; by_contra hne
      have := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans (huD s hs)
      omega
    exact MvPolynomial.mem_support_iff.mp hβ
      ((hderiv β t ht).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hz))
  intro k; induction k with | zero => intro t ht; simpa using huD t ht | succ k ih =>
    intro t ht; refine Finset.sup_le fun β hβ ↦ ?_; by_contra! hgt
    have hd_sum : HasDerivAt (fun s ↦ ∑ γ ∈ multiIndexLe n D,
        (u s).coeff γ * (((A ^ k) (monomial γ 1)).coeff β)) (((A ^ (k + 1)) (u t)).coeff β) t := by
      have hd1 := HasDerivAt.fun_sum (u := multiIndexLe n D) fun γ _ ↦
        (hderiv γ t ht).mul_const (((A ^ k) (monomial γ 1)).coeff β)
      rwa [← linear_coeff_eq_sum_multiIndexLe (A ^ k) (hAuD t ht) β, ← mul_apply_eq_comp,
        ← pow_succ] at hd1
    have hz : (fun s ↦ ∑ γ ∈ multiIndexLe n D,
        (u s).coeff γ * (((A ^ k) (monomial γ 1)).coeff β)) =ᶠ[𝓝 t] 0 := by
      filter_upwards [hU.mem_nhds ht] with s hs; change _ = (0 : ℝ)
      rw [← linear_coeff_eq_sum_multiIndexLe (A ^ k) (huD s hs) β]; by_contra hne
      have := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans (ih s hs)
      omega
    exact MvPolynomial.mem_support_iff.mp hβ
      (hd_sum.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hz))
/-- **Uniqueness of Polynomial Evolution Solutions**: for any $A$ and $f_0$,
`IsEvolutionSolution A f₀ u` is unique. -/
theorem IsEvolutionSolution.unique {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    {f₀ : MvPolynomial (Fin n) ℝ} {u₁ u₂ : ℝ → MvPolynomial (Fin n) ℝ}
    (hu₁ : IsEvolutionSolution A f₀ u₁) (hu₂ : IsEvolutionSolution A f₀ u₂) : u₁ = u₂ := by
  classical
  let w : ℝ → Poly n := fun t ↦ u₁ t - u₂ t
  have hw_ana : ∀ α : Fin n →₀ ℕ, AnalyticOnNhd ℝ (fun t ↦ (w t).coeff α) Set.univ := fun α ↦
    (show (fun t ↦ (w t).coeff α) = fun t ↦ (u₁ t).coeff α - (u₂ t).coeff α from
      funext fun _ ↦ by simp [w]) ▸ (hu₁.analyticOnNhd_coeff α).sub (hu₂.analyticOnNhd_coeff α)
  obtain ⟨D, hD⟩ := bddTotalDegree_of_analyticOnNhd_univ hw_ana; let S := ↥(multiIndexLe n D)
  let _ : NormedAlgebra ℚ ((S → ℝ) →L[ℝ] (S → ℝ)) := TauCeti.normedAlgebraRatOfReal
  let B : (S → ℝ) →L[ℝ] (S → ℝ) := LinearMap.toContinuousLinearMap
    { toFun x β := ∑ γ : S, x γ * (A (monomial γ.1 1)).coeff β.1
      map_add' _ _ := funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' _ _ := funext fun _ ↦ by simp [mul_assoc, Finset.mul_sum] }
  let v : ℝ → (S → ℝ) := fun t γ ↦ (w t).coeff γ.1
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (B (v t)) t := fun t ↦ by
    have hveq : v = fun s ↦ ∑ γ : S, (w s).coeff γ.1 • (Pi.single γ 1 : S → ℝ) :=
      funext fun s ↦ funext fun β ↦ by simp [v, Finset.sum_apply, Pi.single_apply]
    have hw_d : ∀ γ : Fin n →₀ ℕ, HasDerivAt (fun s ↦ (w s).coeff γ) ((A (w t)).coeff γ) t :=
      fun γ ↦ by
        rw [show (fun s ↦ (w s).coeff γ) = fun s ↦ (u₁ s).coeff γ - (u₂ s).coeff γ from
          funext fun _ ↦ by simp [w],
          show (A (w t)).coeff γ = (A (u₁ t)).coeff γ - (A (u₂ t)).coeff γ by simp [w, map_sub]]
        exact (hu₁.hasDerivAt_coeff γ t).sub (hu₂.hasDerivAt_coeff γ t)
    have hd := HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun (γ : S) s ↦ (w s).coeff γ.1 • (Pi.single γ 1 : S → ℝ))
      fun (γ : S) _ ↦ (hw_d γ.1).smul_const (Pi.single γ 1 : S → ℝ)
    rw [← hveq] at hd; refine hd.congr_deriv (funext fun β ↦ ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, B,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, v]
    rw [linear_coeff_eq_sum_multiIndexLe A (hD t) β.1, ← Finset.sum_attach, ← Finset.univ_eq_attach]
  have hg_d : ∀ t : ℝ, HasDerivAt (fun s ↦ NormedSpace.exp (s • (-B)) (v s)) 0 t := fun t ↦
    ((hasDerivAt_exp_smul_const (𝕂 := ℝ) (-B) t).clm_apply (hv_deriv t)).congr_deriv
      (by simp [mul_apply_eq_comp])
  have hv0 : v 0 = 0 := funext fun _ ↦ by simp [v, w, hu₁.zero_eq, hu₂.zero_eq]
  funext t; have hzero_exp : NormedSpace.exp (t • (-B)) (v t) = 0 := by
    simpa [hv0] using is_const_of_deriv_eq_zero
      (fun s ↦ (hg_d s).differentiableAt) (fun s ↦ (hg_d s).deriv) t 0
  have hinv : NormedSpace.exp ((-t) • (-B)) * NormedSpace.exp (t • (-B)) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have hvt0 : v t = 0 := by
    have h1 := congrArg (fun L : (S → ℝ) →L[ℝ] (S → ℝ) ↦ L (v t)) hinv
    rw [mul_apply_eq_comp, hzero_exp, map_zero, one_apply_eq_self] at h1; exact h1.symm
  exact sub_eq_zero.mp <| (poly_eq_sum_multiIndexLe (hD t)).trans <| Finset.sum_eq_zero fun γ hγ ↦
    by rw [show (w t).coeff γ = v t ⟨γ, hγ⟩ from rfl, hvt0]; simp
end EvolutionDefs
/-! ### 2. Characterization Theorem 118 and the Exponential `fdExp` -/
section CharacterizationAndExp
variable {n : ℕ}
/-- The $A$-orbit subspace $\mathrm{span}_{\mathbb{R}}\{A^k p \mid k \in \mathbb{N}_0\}$. -/
@[nolint defsWithUnderscore]
def orbitSubspace (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (p : MvPolynomial (Fin n) ℝ) : Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  Submodule.span ℝ (Set.range fun k : ℕ ↦ (A ^ k) p)
theorem orbitSubspace_def (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) (p : MvPolynomial (Fin n) ℝ) :
    orbitSubspace A p = Submodule.span ℝ (Set.range fun k : ℕ ↦ (A ^ k) p) := by rfl
theorem pow_apply_mem_orbitSubspace (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (p : MvPolynomial (Fin n) ℝ) (k : ℕ) : (A ^ k) p ∈ orbitSubspace A p :=
  Submodule.subset_span ⟨k, rfl⟩
@[simp] theorem mem_orbitSubspace_self (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (p : MvPolynomial (Fin n) ℝ) : p ∈ orbitSubspace A p := by
  simpa using pow_apply_mem_orbitSubspace A p 0
theorem orbitSubspace_invariant (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (p : MvPolynomial (Fin n) ℝ) : ∀ q ∈ orbitSubspace A p, A q ∈ orbitSubspace A p := fun _ hq ↦ by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hq
  rintro _ ⟨k, rfl⟩; rw [← mul_apply_eq_comp, ← pow_succ']
  exact pow_apply_mem_orbitSubspace A p (k + 1)
theorem orbitSubspace_le_of_invariant {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    {p : MvPolynomial (Fin n) ℝ} {V : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hp : p ∈ V) (hV : ∀ q ∈ V, A q ∈ V) : orbitSubspace A p ≤ V := by
  rw [orbitSubspace_def, Submodule.span_le]; rintro _ ⟨k, rfl⟩; induction k with
  | zero => simpa using hp
  | succ k ih => dsimp only at ih ⊢; rw [pow_succ', mul_apply_eq_comp]; exact hV _ ih
/-- The $k$-th truncated orbit stage $V_{p, k} = \mathrm{span}_{\mathbb{R}}\{p, Ap, \dots, A^k p\}$
(Eq. (38)). -/
@[nolint defsWithUnderscore]
def orbitStage (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (p : MvPolynomial (Fin n) ℝ) (k : ℕ) : Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  Submodule.span ℝ ((fun j : ℕ ↦ (A ^ j) p) '' Set.Iic k)
theorem orbitStage_mono (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) (p : MvPolynomial (Fin n) ℝ) :
    Monotone (orbitStage A p) :=
  fun _ _ h ↦ Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr h))
/-- Finite-step stabilization of `orbitStage A p` when the degrees of $A^k p$ are bounded. -/
theorem exists_stabilizing_orbitStage {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    {p : MvPolynomial (Fin n) ℝ} {D : ℕ} (hD : ∀ k : ℕ, ((A ^ k) p).totalDegree ≤ D) :
    ∃ I : ℕ, orbitStage A p I = orbitStage A p (I + 1) ∧
      orbitStage A p I = orbitSubspace A p ∧ FiniteDimensional ℝ (orbitStage A p I) := by
  have hle : ∀ k : ℕ, orbitStage A p k ≤ mvPolyDegreeLE n D := fun k ↦ by
    rw [orbitStage, Submodule.span_le]; rintro _ ⟨j, _, rfl⟩
    exact mem_mvPolyDegreeLE_iff.mpr (hD j)
  have : FiniteDimensional ℝ (mvPolyDegreeLE n D) := finiteDimensional_mvPolyDegreeLE n D
  have hfin : ∀ k : ℕ, FiniteDimensional ℝ (orbitStage A p k) :=
    fun k ↦ Submodule.finiteDimensional_of_le (hle k)
  have hex_stab : ∃ I : ℕ, orbitStage A p I = orbitStage A p (I + 1) := by
    by_contra! hne
    have hlt : ∀ k : ℕ, Module.finrank ℝ (orbitStage A p k) <
        Module.finrank ℝ (orbitStage A p (k + 1)) := fun k ↦ by
      have := hfin k; have := hfin (k + 1); exact Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (orbitStage_mono A p (Nat.le_succ k)) (hne k))
    have hge : ∀ k : ℕ, k ≤ Module.finrank ℝ (orbitStage A p k) := fun k ↦ by induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hlt k))
    let M := Module.finrank ℝ (mvPolyDegreeLE n D) + 1
    have := hfin M; have := Submodule.finrank_mono (hle M); have := hge M; omega
  obtain ⟨I, hI⟩ := hex_stab
  have hinv : ∀ q ∈ orbitStage A p I, A q ∈ orbitStage A p I := fun q hq ↦ by
    rw [hI]; refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hq
    rintro _ ⟨j, hj, rfl⟩; rw [← mul_apply_eq_comp, ← pow_succ']
    exact Submodule.subset_span ⟨j + 1, Nat.succ_le_succ (Set.mem_Iic.mp hj), rfl⟩
  exact ⟨I, hI, le_antisymm (Submodule.span_mono (by rintro _ ⟨j, _, rfl⟩; exact ⟨j, rfl⟩))
    (orbitSubspace_le_of_invariant (Submodule.subset_span ⟨0, Set.mem_Iic.mpr (Nat.zero_le I),
      by simp⟩) hinv), hfin I⟩
private lemma bddTotalDegree_of_finiteDimensional (W : PolySub n) [FiniteDimensional ℝ W] :
    ∃ D : ℕ, W ≤ mvPolyDegreeLE n D := by
  let b := Module.finBasis ℝ W
  refine ⟨Finset.univ.sup (fun i ↦ (b i).1.totalDegree), fun p hp ↦ mem_mvPolyDegreeLE_iff.mpr ?_⟩
  have hrepr : p = ∑ i, (b.repr ⟨p, hp⟩ i) • (b i).1 := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      congrArg Subtype.val (b.sum_repr ⟨p, hp⟩).symm
  rw [hrepr]; exact (MvPolynomial.totalDegree_finsetSum _ _).trans <| Finset.sup_le fun i hi ↦
    (MvPolynomial.totalDegree_smul_le _ _).trans
      (Finset.le_sup (f := fun j ↦ (b j).1.totalDegree) hi)
private lemma finiteDimensional_finset_sup {ι : Type*} (s : Finset ι) (f : ι → PolySub n)
    (hf : ∀ i ∈ s, FiniteDimensional ℝ (f i)) : FiniteDimensional ℝ ↥(s.sup f) := by
  choose D hD using fun i : {x // x ∈ s} ↦
    @bddTotalDegree_of_finiteDimensional n (f i.1) (hf i.1 i.2)
  have := finiteDimensional_mvPolyDegreeLE n (s.attach.sup D)
  exact Submodule.finiteDimensional_of_le <| Finset.sup_le fun i hi ↦
    (hD ⟨i, hi⟩).trans fun p hp ↦ mem_mvPolyDegreeLE_iff.mpr
      ((mem_mvPolyDegreeLE_iff.mp hp).trans (Finset.le_sup (Finset.mem_attach s ⟨i, hi⟩)))
private lemma finset_sup_invariant {ι : Type*} (s : Finset ι) (f : ι → PolySub n) {A : PolyEnd n}
    (hinv : ∀ i ∈ s, ∀ p ∈ f i, A p ∈ f i) : ∀ p ∈ s.sup f, A p ∈ s.sup f := by
  classical
  revert hinv; induction s using Finset.induction_on with
  | empty =>
    intro _ p hp; rw [Finset.sup_empty, Submodule.mem_bot] at hp
    rw [hp, map_zero, Finset.sup_empty]; exact zero_mem ⊥
  | @insert j t _ ih =>
    intro hinv p hp; rw [Finset.sup_insert] at hp ⊢
    rcases Submodule.mem_sup.mp hp with ⟨x, hx, y, hy, rfl⟩
    rw [map_add]; exact Submodule.add_mem_sup (hinv j (Finset.mem_insert_self j t) x hx)
      (ih (fun i hi ↦ hinv i (Finset.mem_insert_of_mem hi)) y hy)
private def endConjEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) : Module.End ℝ E ≃ₐ[ℝ] Module.End ℝ F where
  toFun L := e.toLinearMap.comp (L.comp e.symm.toLinearMap)
  invFun M := e.symm.toLinearMap.comp (M.comp e.toLinearMap)
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_mul' _ _ := by ext; simp [mul_apply_eq_comp]
  map_add' _ _ := by ext; simp
  commutes' _ := by ext; simp
private def endToFinCLM (W : Type*) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] :
    Module.End ℝ W ≃ₐ[ℝ] FinCLM (Module.finrank ℝ W) :=
  (endConjEquiv (Module.finBasis ℝ W).equivFun).trans
    (Module.End.toContinuousLinearMap (Fin (Module.finrank ℝ W) → ℝ))
private def evalOrbitLin (W : PolySub n) [FiniteDimensional ℝ W] (x : W) :
    FinCLM (Module.finrank ℝ W) →ₗ[ℝ] Poly n where
  toFun M := (((endToFinCLM W).symm M x : W) : Poly n)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
private def invariantSubspaceExp (A : PolyEnd n) (W : PolySub n) [FiniteDimensional ℝ W]
    (hW : ∀ p ∈ W, A p ∈ W) (t : ℝ) : Module.End ℝ W :=
  (endToFinCLM W).symm (NormedSpace.exp (t • (endToFinCLM W) (A.restrict hW)))
private lemma invariantSubspaceExp_zero (A : PolyEnd n) (W : PolySub n) [FiniteDimensional ℝ W]
    (hW : ∀ p ∈ W, A p ∈ W) : invariantSubspaceExp A W hW 0 = 1 := by simp [invariantSubspaceExp]
private lemma invariantSubspaceExp_add (A : PolyEnd n) (W : PolySub n) [FiniteDimensional ℝ W]
    (hW : ∀ p ∈ W, A p ∈ W) (s t : ℝ) : invariantSubspaceExp A W hW (s + t) =
      invariantSubspaceExp A W hW s * invariantSubspaceExp A W hW t := by
  let _ : NormedAlgebra ℚ (FinCLM (Module.finrank ℝ W)) := TauCeti.normedAlgebraRatOfReal
  dsimp [invariantSubspaceExp]; rw [add_smul,
    NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _), map_mul]
private lemma restrict_pow_val (A : PolyEnd n) (W : PolySub n) (hW : ∀ p ∈ W, A p ∈ W)
    (k : ℕ) (x : W) : (((A.restrict hW) ^ k) x : Poly n) = (A ^ k) x.1 := by
  induction k with | zero => rfl | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]; exact congrArg A ih
private lemma tendsto_nsmul_log_one_add_finCLM {m : ℕ} (M : FinCLM m) :
    Tendsto (fun k : ℕ ↦ k • NormedSpace.log (1 + (k : ℝ)⁻¹ • M)) atTop (𝓝 M) := by
  obtain ⟨C, hC⟩ := (NormedSpace.isBigO_log_one_add_sub_quadratic ℝ (FinCLM m)).bound
  have hinv0 : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let u : ℕ → FinCLM m := fun k ↦ (k : ℝ)⁻¹ • M
  have hquad := (by simpa [u] using hinv0.smul_const M : Tendsto u atTop (𝓝 0)).eventually hC
  rw [← tendsto_sub_nhds_zero_iff]; let C' := max C 0; refine squeeze_zero_norm' ?_ (by
    simpa using (tendsto_const_nhds.mul (hinv0.pow 2)).add (tendsto_const_nhds.mul hinv0) :
      Tendsto (fun k : ℕ ↦ C' * ‖M‖ ^ 3 * ((k : ℝ)⁻¹) ^ 2 + 2⁻¹ * ‖M‖ ^ 2 * (k : ℝ)⁻¹) atTop (𝓝 0))
  filter_upwards [hquad, eventually_ge_atTop 1] with k hk hk1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1; have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hku : (k : ℝ) • u k = M := by simp [u, smul_smul, hk_ne]
  rw [show k • NormedSpace.log (1 + u k) - M = (k : ℝ) • (NormedSpace.log (1 + u k) -
      (u k - (2⁻¹ : ℝ) • u k ^ 2)) - (k : ℝ) • ((2⁻¹ : ℝ) • u k ^ 2) by
    rw [← Nat.cast_smul_eq_nsmul ℝ k (NormedSpace.log (1 + u k)), smul_sub, smul_sub, ← hku]; abel]
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)] at hk
  have hn_u : ‖u k‖ = (k : ℝ)⁻¹ * ‖M‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
  have h1 : ‖(k : ℝ) • (NormedSpace.log (1 + u k) - (u k - (2⁻¹ : ℝ) • u k ^ 2))‖ ≤
      C' * ‖M‖ ^ 3 * ((k : ℝ)⁻¹) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hk_pos.le]
    have hleC := mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (norm_nonneg (u k)) 3)
    exact (mul_le_mul_of_nonneg_left (hk.trans hleC) hk_pos.le).trans_eq
      (by dsimp [C']; rw [hn_u]; field_simp [hk_ne])
  have h2 : ‖(k : ℝ) • ((2⁻¹ : ℝ) • u k ^ 2)‖ ≤ 2⁻¹ * ‖M‖ ^ 2 * (k : ℝ)⁻¹ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hk_pos.le,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_pow_le' (u k) (by omega))
      (by norm_num)) hk_pos.le).trans_eq (by rw [hn_u]; field_simp [hk_ne])
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)
private lemma tendsto_forwardEuler_finCLM {m : ℕ} (M : FinCLM m) :
    let _ : NormedAlgebra ℚ (FinCLM m) := TauCeti.normedAlgebraRatOfReal
    Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)⁻¹ • M) ^ k) atTop (𝓝 (NormedSpace.exp M)) := by
  let _ : NormedAlgebra ℚ (FinCLM m) := TauCeti.normedAlgebraRatOfReal
  have hu0 : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ • M) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul_const M
  refine (((NormedSpace.exp_analytic (𝕂 := ℝ) M).continuousAt.tendsto).comp
    (tendsto_nsmul_log_one_add_finCLM M)).congr' ?_
  filter_upwards [hu0.eventually (Metric.ball_mem_nhds 0 one_pos)] with k hk
  dsimp only [Function.comp_apply]; rw [NormedSpace.exp_nsmul, NormedSpace.exp_log_of_mem_ball
    (by simpa [Metric.mem_ball, dist_eq_norm] using hk)]
private lemma eventually_isUnit_and_tendsto_backwardEuler_finCLM {m : ℕ} (M : FinCLM m) :
    let _ : NormedAlgebra ℚ (FinCLM m) := TauCeti.normedAlgebraRatOfReal
    (∀ᶠ k : ℕ in atTop, IsUnit (1 - (k : ℝ)⁻¹ • M)) ∧
      Tendsto (fun k : ℕ ↦ (Ring.inverse (1 - (k : ℝ)⁻¹ • M)) ^ k) atTop
        (𝓝 (NormedSpace.exp M)) := by
  let _ : NormedAlgebra ℚ (FinCLM m) := TauCeti.normedAlgebraRatOfReal
  have hu0 : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ • (-M)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul_const (-M)
  have hball : ∀ᶠ k : ℕ in atTop, 1 + (k : ℝ)⁻¹ • (-M) ∈ Metric.ball (1 : FinCLM m) 1 := by
    filter_upwards [hu0.eventually (Metric.ball_mem_nhds 0 one_pos)] with k hk
    simpa [Metric.mem_ball, dist_eq_norm] using hk
  have hsub : ∀ k : ℕ, 1 - (k : ℝ)⁻¹ • M = 1 + (k : ℝ)⁻¹ • (-M) := fun _ ↦ by
    rw [smul_neg, sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · filter_upwards [hball] with k hk
    rw [hsub k, ← NormedSpace.exp_log_of_mem_ball hk]; exact NormedSpace.isUnit_exp _
  · have htend_neg : Tendsto (fun k : ℕ ↦ -(k • NormedSpace.log (1 + (k : ℝ)⁻¹ • (-M))))
        atTop (𝓝 M) := by simpa using (tendsto_nsmul_log_one_add_finCLM (-M)).neg
    refine (((NormedSpace.exp_analytic (𝕂 := ℝ) M).continuousAt.tendsto).comp htend_neg).congr' ?_
    filter_upwards [hball] with k hk; dsimp only [Function.comp_apply]
    rw [← smul_neg k (NormedSpace.log (1 + (k : ℝ)⁻¹ • (-M))), NormedSpace.exp_nsmul,
      ← Ring.inverse_exp, NormedSpace.exp_log_of_mem_ball hk, ← hsub k]
private lemma invariantSubspace_taylor_euler_map (A : PolyEnd n) (W : PolySub n)
    [FiniteDimensional ℝ W] (hW : ∀ q ∈ W, A q ∈ W) {F : Type*} [TopologicalSpace F]
    [AddCommGroup F] [Module ℝ F] (g : W →ₗ[ℝ] F) (t : ℝ) (x : W)
    (hg : Continuous fun M : FinCLM (Module.finrank ℝ W) ↦ g ((endToFinCLM W).symm M x)) :
    let y : F := g (invariantSubspaceExp A W hW t x)
    HasSum (fun k : ℕ ↦ (t ^ k / (k.factorial : ℝ)) • g (((A.restrict hW) ^ k) x)) y ∧
      Tendsto (fun k : ℕ ↦ g (((1 + (t / (k : ℝ)) • A.restrict hW) ^ k) x)) atTop (𝓝 y) ∧
      Tendsto (fun k : ℕ ↦ g (((Ring.inverse (1 - (t / (k : ℝ)) • A.restrict hW)) ^ k) x))
        atTop (𝓝 y) := by
  let _ : NormedAlgebra ℚ (FinCLM (Module.finrank ℝ W)) := TauCeti.normedAlgebraRatOfReal
  let e₀ := endToFinCLM W; let φ : FinCLM (Module.finrank ℝ W) →ₗ[ℝ] F :=
    { toFun M := g (e₀.symm M x), map_add' _ _ := by simp, map_smul' _ _ := by simp }
  have hb := eventually_isUnit_and_tendsto_backwardEuler_finCLM (t • e₀ (A.restrict hW))
  refine ⟨((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • e₀ (A.restrict hW))).map
      φ.toAddMonoidHom hg).congr_fun fun k ↦ Eq.symm ?_,
    ((hg.tendsto _).comp (tendsto_forwardEuler_finCLM (t • e₀ (A.restrict hW)))).congr fun k ↦ ?_,
    ((hg.tendsto _).comp hb.2).congr' ?_⟩
  · change g (e₀.symm ((k.factorial : ℝ)⁻¹ • (t • e₀ (A.restrict hW)) ^ k) x) = _
    rw [smul_pow, smul_smul, map_smul, ← map_pow, e₀.symm_apply_apply, LinearMap.smul_apply,
      map_smul, div_eq_inv_mul, mul_comm (k.factorial : ℝ)⁻¹]
  · dsimp only [Function.comp_apply, φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show (1 + (k : ℝ)⁻¹ • (t • e₀ (A.restrict hW))) ^ k = e₀ ((1 + (t / (k : ℝ)) •
        A.restrict hW) ^ k) by
      rw [map_pow, map_add, map_one, map_smul, smul_smul, div_eq_mul_inv, mul_comm],
      e₀.symm_apply_apply]
  · filter_upwards [hb.1] with k ⟨u, hu⟩
    dsimp only [Function.comp_apply, φ, LinearMap.coe_mk, AddHom.coe_mk]
    have heq : 1 - (k : ℝ)⁻¹ • (t • e₀ (A.restrict hW)) = e₀ (1 - (t / (k : ℝ)) • A.restrict hW) :=
      by rw [map_sub e₀, map_one, map_smul, smul_smul, div_eq_mul_inv, mul_comm]
    let v : (Module.End ℝ W)ˣ := Units.map e₀.symm.toMonoidHom u
    have hv_val : (v : Module.End ℝ W) = 1 - (t / (k : ℝ)) • A.restrict hW := by
      change e₀.symm (u : FinCLM _) = _; rw [hu, heq, e₀.symm_apply_apply]
    rw [map_pow, show e₀.symm (Ring.inverse (1 - (k : ℝ)⁻¹ • (t • e₀ (A.restrict hW)))) =
      Ring.inverse (1 - (t / (k : ℝ)) • A.restrict hW) by
        rw [← hu, ← hv_val, Ring.inverse_unit, Ring.inverse_unit]; rfl]
private lemma hasSum_coeff_invariantSubspaceExp (A : PolyEnd n) (W : PolySub n)
    [FiniteDimensional ℝ W] (hW : ∀ p ∈ W, A p ∈ W) (t : ℝ) (x : W) (α : Fin n →₀ ℕ) :
    HasSum (fun k : ℕ ↦ (t ^ k / (k.factorial : ℝ)) * ((A ^ k) x.1).coeff α)
      (((invariantSubspaceExp A W hW t x : W) : Poly n).coeff α) := by
  let φ_lin := (MvPolynomial.lcoeff ℝ α).comp (evalOrbitLin W x)
  exact ((invariantSubspace_taylor_euler_map A W hW ((MvPolynomial.lcoeff ℝ α).comp W.subtype) t x
    (LinearMap.continuous_of_finiteDimensional φ_lin)).1).congr_fun fun k ↦ by
      simp [restrict_pow_val, smul_eq_mul]
private lemma invariantSubspaceExp_eq_of_mem (A : PolyEnd n) (W₁ W₂ : PolySub n)
    [FiniteDimensional ℝ W₁] [FiniteDimensional ℝ W₂] (hW₁ : ∀ p ∈ W₁, A p ∈ W₁)
    (hW₂ : ∀ p ∈ W₂, A p ∈ W₂) (t : ℝ) {p : Poly n} (hp₁ : p ∈ W₁) (hp₂ : p ∈ W₂) :
    ((invariantSubspaceExp A W₁ hW₁ t ⟨p, hp₁⟩ : W₁) : Poly n) =
      ((invariantSubspaceExp A W₂ hW₂ t ⟨p, hp₂⟩ : W₂) : Poly n) := by
  ext α; exact (hasSum_coeff_invariantSubspaceExp A W₁ hW₁ t ⟨p, hp₁⟩ α).unique
    (hasSum_coeff_invariantSubspaceExp A W₂ hW₂ t ⟨p, hp₂⟩ α)
private lemma isEvolutionSolution_invariantSubspaceExp (A : PolyEnd n) (W : PolySub n)
    [FiniteDimensional ℝ W] (hW : ∀ p ∈ W, A p ∈ W) {p : Poly n} (hp : p ∈ W) :
    IsEvolutionSolution A p (fun t ↦ ((invariantSubspaceExp A W hW t ⟨p, hp⟩ : W) : Poly n)) := by
  let _ : NormedAlgebra ℚ (FinCLM (Module.finrank ℝ W)) := TauCeti.normedAlgebraRatOfReal
  let e := endToFinCLM W; let M := e (A.restrict hW)
  let φ := fun α ↦ ((MvPolynomial.lcoeff ℝ α).comp (evalOrbitLin W ⟨p, hp⟩)).toContinuousLinearMap
  refine ⟨by simp [invariantSubspaceExp_zero], fun α t _ ↦ ?_, fun α t ↦ ?_⟩
  · let linT := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) M
    exact ((φ α).analyticAt _).comp ((NormedSpace.exp_analytic (𝕂 := ℝ) (linT t)).comp
      (linT.analyticAt t))
  · have hd := (φ α).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (𝕂 := ℝ) M t)
    have hval : φ α (M * NormedSpace.exp (t • M)) =
        (A ((invariantSubspaceExp A W hW t ⟨p, hp⟩ : W) : Poly n)).coeff α := by
      change ((e.symm (M * NormedSpace.exp (t • M)) ⟨p, hp⟩ : W) : Poly n).coeff α = _
      rw [map_mul, show e.symm M = A.restrict hW from e.symm_apply_apply _,
        mul_apply_eq_comp, LinearMap.restrict_apply]; rfl
    rwa [hval] at hd
private def mkOrbitExp (A : PolyEnd n)
    (hfin : ∀ p : Poly n, FiniteDimensional ℝ (orbitSubspace A p)) (t : ℝ) : PolyEnd n where
  toFun p := ((@invariantSubspaceExp n A (orbitSubspace A p) (hfin p) (orbitSubspace_invariant A p)
    t ⟨p, mem_orbitSubspace_self A p⟩ : orbitSubspace A p) : Poly n)
  map_add' p₁ p₂ := by
    have := hfin p₁; have := hfin p₂; have := hfin (p₁ + p₂)
    let W := orbitSubspace A p₁ ⊔ orbitSubspace A p₂
    have : FiniteDimensional ℝ W := Submodule.finiteDimensional_sup (orbitSubspace A p₁) _
    have hW : ∀ q ∈ W, A q ∈ W := fun q hq ↦ by
      rcases Submodule.mem_sup.mp hq with ⟨x, hx, y, hy, rfl⟩; rw [map_add]
      exact Submodule.add_mem_sup (orbitSubspace_invariant A p₁ x hx)
        (orbitSubspace_invariant A p₂ y hy)
    have hp₁W : p₁ ∈ W := Submodule.mem_sup_left (mem_orbitSubspace_self A p₁)
    have hp₂W : p₂ ∈ W := Submodule.mem_sup_right (mem_orbitSubspace_self A p₂)
    rw [invariantSubspaceExp_eq_of_mem A _ W _ hW t (mem_orbitSubspace_self A (p₁ + p₂))
        (W.add_mem hp₁W hp₂W),
      invariantSubspaceExp_eq_of_mem A _ W _ hW t (mem_orbitSubspace_self A p₁) hp₁W,
      invariantSubspaceExp_eq_of_mem A _ W _ hW t (mem_orbitSubspace_self A p₂) hp₂W]
    exact (congrArg Subtype.val (map_add (invariantSubspaceExp A W hW t) (⟨p₁, hp₁W⟩ : W)
      ⟨p₂, hp₂W⟩)).trans (Submodule.coe_add _ _)
  map_smul' c p := by
    have := hfin p; have := hfin (c • p); let W := orbitSubspace A p
    rw [RingHom.id_apply, invariantSubspaceExp_eq_of_mem A _ W _ (orbitSubspace_invariant A p) t
      (mem_orbitSubspace_self A (c • p)) (W.smul_mem c (mem_orbitSubspace_self A p))]
    exact (congrArg Subtype.val (map_smul (invariantSubspaceExp A W (orbitSubspace_invariant A p) t)
      c (⟨p, mem_orbitSubspace_self A p⟩ : W))).trans (Submodule.coe_smul_of_tower _ _)
private lemma forall_monomial_bdd_of_mem_fdSet {A : PolyEnd n} (hA : A ∈ fdSet n)
    (α : Fin n →₀ ℕ) : BddAbove (Set.range fun k : ℕ ↦ ((A ^ k) (monomial α 1)).totalDegree) := by
  obtain ⟨T, hT⟩ := hA; have hu := hT (monomial α 1)
  obtain ⟨D, hD⟩ := bddTotalDegree_of_analyticOnNhd_univ hu.analyticOnNhd_coeff
  have hpow := pow_totalDegree_le_of_deriv_on_open isOpen_univ
    (fun t _ ↦ hD t) (fun β t _ ↦ hu.hasDerivAt_coeff β t)
  exact ⟨D, by rintro _ ⟨k, rfl⟩; simpa [hu.zero_eq] using hpow k 0 (Set.mem_univ 0)⟩
private lemma forall_poly_bdd_of_monomial_bdd {A : PolyEnd n}
    (hbdd : ∀ α : Fin n →₀ ℕ, BddAbove (Set.range fun k : ℕ ↦ ((A ^ k) (monomial α 1)).totalDegree))
    (p : Poly n) : ∃ D : ℕ, ∀ k : ℕ, ((A ^ k) p).totalDegree ≤ D := by
  choose Dα hDα using fun α ↦ hbdd α; refine ⟨p.support.sup Dα, fun k ↦ ?_⟩
  conv_lhs => rw [poly_eq_sum_support p, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα ↦ ?_); rw [map_smul]
  exact (MvPolynomial.totalDegree_smul_le _ _).trans ((hDα α ⟨k, rfl⟩).trans (Finset.le_sup hα))
private lemma finiteDimensional_orbitSubspace_of_bdd {A : PolyEnd n} {p : Poly n} {D : ℕ}
    (hD : ∀ k : ℕ, ((A ^ k) p).totalDegree ≤ D) : FiniteDimensional ℝ (orbitSubspace A p) := by
  have hle : orbitSubspace A p ≤ mvPolyDegreeLE n D := by
    rw [orbitSubspace_def, Submodule.span_le]
    rintro _ ⟨k, rfl⟩; exact mem_mvPolyDegreeLE_iff.mpr (hD k)
  have := finiteDimensional_mvPolyDegreeLE n D; exact Submodule.finiteDimensional_of_le hle
/-- If $A \in \mathfrak{d}$, then `orbitSubspace A p` is finite-dimensional for all $p$. -/
theorem finiteDimensional_orbitSubspace_of_mem_fdSet {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hA : A ∈ fdSet n) (p : MvPolynomial (Fin n) ℝ) : FiniteDimensional ℝ (orbitSubspace A p) :=
  let ⟨_, hD⟩ := forall_poly_bdd_of_monomial_bdd (forall_monomial_bdd_of_mem_fdSet hA) p
  finiteDimensional_orbitSubspace_of_bdd hD
private lemma exists_monotone_exhaustion_of_monomial_bdd {A : PolyEnd n} (hbdd : ∀ α : Fin n →₀ ℕ,
      BddAbove (Set.range fun k : ℕ ↦ ((A ^ k) (monomial α 1)).totalDegree)) :
    ∃ V : ℕ → PolySub n, Monotone V ∧ (∀ i, FiniteDimensional ℝ (V i)) ∧
      (⋃ i, (V i : Set (Poly n))) = Set.univ ∧ (∀ i, ∀ p ∈ V i, A p ∈ V i) := by
  have hfin_orb : ∀ α : Fin n →₀ ℕ, FiniteDimensional ℝ (orbitSubspace A (monomial α 1)) :=
    fun α ↦ let ⟨_, hD⟩ := hbdd α; finiteDimensional_orbitSubspace_of_bdd fun k ↦ hD ⟨k, rfl⟩
  let orb : (Fin n →₀ ℕ) → PolySub n := fun α ↦ orbitSubspace A (monomial α 1)
  let V : ℕ → PolySub n := fun i ↦ (multiIndexLe n i).sup orb
  refine ⟨V, fun i j hij ↦ Finset.sup_mono fun α hα ↦
      mem_multiIndexLe.mpr ((mem_multiIndexLe.mp hα).trans hij),
    fun i ↦ finiteDimensional_finset_sup _ orb (fun α _ ↦ hfin_orb α), ?_,
    fun i ↦ finset_sup_invariant _ orb (fun α _ ↦ orbitSubspace_invariant A (monomial α 1))⟩
  ext p; simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
  refine ⟨p.totalDegree, ?_⟩
  have hmem : (∑ α ∈ p.support, p.coeff α • monomial α (1 : ℝ)) ∈ V p.totalDegree :=
    Submodule.sum_mem _ fun α hα ↦ Submodule.smul_mem _ _ <|
      Finset.le_sup (f := orb) (mem_multiIndexLe.mpr (MvPolynomial.le_totalDegree hα))
        (mem_orbitSubspace_self A (monomial α 1))
  rwa [← poly_eq_sum_support p] at hmem
private lemma monomial_bdd_of_iSup_invariant {A : PolyEnd n} {V : ℕ → PolySub n}
    (hfin : ∀ i, FiniteDimensional ℝ (V i)) (hsup : ⨆ i, V i = ⊤)
    (hinv : ∀ i, ∀ p ∈ V i, A p ∈ V i) (α : Fin n →₀ ℕ) :
    BddAbove (Set.range fun k : ℕ ↦ ((A ^ k) (monomial α 1)).totalDegree) := by
  obtain ⟨s, _⟩ := Submodule.mem_iSup_iff_exists_finset.mp
    (show monomial α (1 : ℝ) ∈ ⨆ i, V i by rw [hsup]; trivial)
  let W : PolySub n := s.sup V
  have : FiniteDimensional ℝ W := finiteDimensional_finset_sup s V (fun i _ ↦ hfin i)
  have hW_inv : ∀ p ∈ W, A p ∈ W := finset_sup_invariant s V (fun i _ ↦ hinv i)
  have hpW : monomial α (1 : ℝ) ∈ W := by change _ ∈ s.sup V; rwa [Finset.sup_eq_iSup]
  obtain ⟨D, hD⟩ := bddTotalDegree_of_finiteDimensional W
  exact ⟨D, by rintro _ ⟨k, rfl⟩; exact mem_mvPolyDegreeLE_iff.mp (hD
    (orbitSubspace_le_of_invariant hpW hW_inv (pow_apply_mem_orbitSubspace A (monomial α 1) k)))⟩
/-- **Characterization Theorem for $\mathfrak{d}$** (Theorem 118, di Dio 2025 Thm. 4.4):
equivalence of (1) $A \in \mathfrak{d}$, (2) $\sup_k \deg(A^k x^\alpha) < \infty$,
(3) $\bigcup_i V_i = \mathbb{R}[x_1,\dots,x_n]$, and (4) $\bigsqcup_i V_i = \top$ for
finite-dimensional $A$-invariant subspaces $V_i$. -/
theorem fdSet_tfae (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) : List.TFAE
      [ A ∈ fdSet n,
        ∀ α : Fin n →₀ ℕ, BddAbove (Set.range fun k : ℕ ↦ ((A ^ k) (monomial α 1)).totalDegree),
        ∃ V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ), (∀ i, FiniteDimensional ℝ (V i)) ∧
          (⋃ i, (V i : Set (MvPolynomial (Fin n) ℝ))) = Set.univ ∧ (∀ i, ∀ p ∈ V i, A p ∈ V i),
        ∃ V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ), (∀ i, FiniteDimensional ℝ (V i)) ∧
          (⨆ i, V i = ⊤) ∧ (∀ i, ∀ p ∈ V i, A p ∈ V i) ] := by
  tfae_have 1 → 2 := forall_monomial_bdd_of_mem_fdSet
  tfae_have 2 → 3 := fun h2 ↦
    let ⟨V, _, hfin, hunion, hinv⟩ := exists_monotone_exhaustion_of_monomial_bdd h2
    ⟨V, hfin, hunion, hinv⟩
  tfae_have 3 → 4 := fun ⟨V, hfin, hunion, hinv⟩ ↦ ⟨V, hfin, eq_top_iff.mpr fun p _ ↦ by
    rcases Set.mem_iUnion.mp (hunion ▸ Set.mem_univ p) with ⟨i, hi⟩
    exact Submodule.mem_iSup_of_mem i hi, hinv⟩
  tfae_have 4 → 2 := fun ⟨_, hfin, hsup, hinv⟩ ↦ monomial_bdd_of_iSup_invariant hfin hsup hinv
  tfae_have 2 → 1 := fun h2 ↦ by
    have hfin : ∀ p, FiniteDimensional ℝ (orbitSubspace A p) := fun p ↦
      let ⟨_, hD⟩ := forall_poly_bdd_of_monomial_bdd h2 p; finiteDimensional_orbitSubspace_of_bdd hD
    exact ⟨mkOrbitExp A hfin, fun f₀ ↦ @isEvolutionSolution_invariantSubspaceExp n A
      (orbitSubspace A f₀) (hfin f₀) (orbitSubspace_invariant A f₀) f₀
      (mem_orbitSubspace_self A f₀)⟩
  tfae_finish
theorem mem_fdSet_iff_forall_monomial_bddAbove {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    A ∈ fdSet n ↔ ∀ α : Fin n →₀ ℕ,
      BddAbove (Set.range fun k : ℕ ↦ ((A ^ k) (monomial α 1)).totalDegree) :=
  (fdSet_tfae A).out 1 2
theorem mem_fdSet_iff_forall_bddTotalDegree {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    A ∈ fdSet n ↔ ∀ p : MvPolynomial (Fin n) ℝ, ∃ D : ℕ, ∀ k : ℕ, ((A ^ k) p).totalDegree ≤ D := by
  rw [mem_fdSet_iff_forall_monomial_bddAbove]
  exact ⟨forall_poly_bdd_of_monomial_bdd, fun h α ↦
    let ⟨D, hD⟩ := h (monomial α 1); ⟨D, by rintro _ ⟨k, rfl⟩; exact hD k⟩⟩
theorem mem_fdSet_iff_exists_invariant_subspaces {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    A ∈ fdSet n ↔ ∃ V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ),
      (∀ i, FiniteDimensional ℝ (V i)) ∧ (⋃ i, (V i : Set (MvPolynomial (Fin n) ℝ))) = Set.univ ∧
      (∀ i, ∀ p ∈ V i, A p ∈ V i) := (fdSet_tfae A).out 1 3
/-- Monotone exhaustion refinement of Theorem 118 (iii). -/
theorem exists_monotone_invariant_subspaces_of_mem_fdSet
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ fdSet n) :
    ∃ V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ), Monotone V ∧ (∀ i, FiniteDimensional ℝ (V i)) ∧
      (⋃ i, (V i : Set (MvPolynomial (Fin n) ℝ))) = Set.univ ∧ (∀ i, ∀ p ∈ V i, A p ∈ V i) :=
  exists_monotone_exhaustion_of_monomial_bdd (mem_fdSet_iff_forall_monomial_bddAbove.mp hA)
/-- Local-interval sufficiency remark (lines 4575–4583 of `arXiv:2602.10926v1`): right-continuous
analytic solutions on $(0, \varepsilon)$ for every initial $f_0$ imply $A \in \mathfrak{d}$. -/
theorem mem_fdSet_of_local_solution {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hloc : ∀ f₀ : MvPolynomial (Fin n) ℝ, ∃ (ε : ℝ) (u : ℝ → MvPolynomial (Fin n) ℝ),
      0 < ε ∧ u 0 = f₀ ∧
      (∀ α : Fin n →₀ ℕ, ContinuousWithinAt (fun t ↦ (u t).coeff α) (Set.Ico 0 ε) 0) ∧
      (∀ α : Fin n →₀ ℕ, AnalyticOnNhd ℝ (fun t ↦ (u t).coeff α) (Set.Ioo 0 ε)) ∧
      (∀ (α : Fin n →₀ ℕ), ∀ t ∈ Set.Ioo 0 ε,
        HasDerivAt (fun s ↦ (u s).coeff α) ((A (u t)).coeff α) t)) : A ∈ fdSet n := by
  rw [mem_fdSet_iff_forall_monomial_bddAbove]; intro α
  obtain ⟨ε, u, hε, hu0, hcont0, hana, hderiv⟩ := hloc (monomial α 1)
  obtain ⟨D₀, hD₀⟩ := bddTotalDegree_of_analyticOnNhd_preconnected isPreconnected_Ioo
    (not_countable_Ioo hε) hana
  let D := max D₀ (monomial α (1 : ℝ)).totalDegree
  have huD_Ico : ∀ t ∈ Set.Ico 0 ε, (u t).totalDegree ≤ D := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · rw [hu0]; exact le_max_right _ _
    · exact (hD₀ t ⟨hpos, ht.2⟩).trans (le_max_left _ _)
  have hpow_open := pow_totalDegree_le_of_deriv_on_open isOpen_Ioo
    (fun t ht ↦ huD_Ico t ⟨ht.1.le, ht.2⟩) hderiv
  refine ⟨D, ?_⟩; rintro _ ⟨k, rfl⟩; refine Finset.sup_le fun β hβ ↦ ?_; by_contra! hgt
  have htend1 : Tendsto (fun t ↦ ∑ γ ∈ multiIndexLe n D,
      (u t).coeff γ * (((A ^ k) (monomial γ 1)).coeff β)) (𝓝[Set.Ioo 0 ε] 0)
      (𝓝 (∑ γ ∈ multiIndexLe n D, (u 0).coeff γ * (((A ^ k) (monomial γ 1)).coeff β))) :=
    tendsto_finsetSum _ fun γ _ ↦ (((hcont0 γ).mono Set.Ioo_subset_Ico_self).tendsto.mul_const _)
  have hzero_Ioo : ∀ t ∈ Set.Ioo 0 ε,
      (∑ γ ∈ multiIndexLe n D, (u t).coeff γ * (((A ^ k) (monomial γ 1)).coeff β)) = 0 :=
    fun t ht ↦ by
      rw [← linear_coeff_eq_sum_multiIndexLe (A ^ k) (huD_Ico t ⟨ht.1.le, ht.2⟩) β]; by_contra hne
      have := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans
        (hpow_open k t ht); omega
  have : (𝓝[Set.Ioo 0 ε] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo hε.ne]; exact Set.left_mem_Icc.mpr hε.le)
  have hval0 : (∑ γ ∈ multiIndexLe n D, (u 0).coeff γ * (((A ^ k) (monomial γ 1)).coeff β)) = 0 :=
    tendsto_nhds_unique htend1
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hzero_Ioo t ht).symm))
  rw [← linear_coeff_eq_sum_multiIndexLe (A ^ k) (huD_Ico 0 ⟨le_rfl, hε⟩) β, hu0] at hval0
  exact MvPolynomial.mem_support_iff.mp hβ hval0
/-- The evolution operator $e^{tA} : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ for
$A \in \mathfrak{d}$ and $t \in \mathbb{R}$, glued linearly across finite-dimensional $A$-orbit
subspaces. -/
@[nolint defsWithUnderscore]
def fdExp (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) (hA : A ∈ fdSet n) (t : ℝ) :
    Module.End ℝ (MvPolynomial (Fin n) ℝ) :=
  mkOrbitExp A (finiteDimensional_orbitSubspace_of_mem_fdSet hA) t
section FdExpAPI
variable {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
private lemma fdExp_eq_invariantSubspaceExp (hA : A ∈ fdSet n) (W : PolySub n)
    [FiniteDimensional ℝ W] (hW : ∀ q ∈ W, A q ∈ W) (t : ℝ) {p : Poly n} (hp : p ∈ W) :
    fdExp A hA t p = ((invariantSubspaceExp A W hW t ⟨p, hp⟩ : W) : Poly n) := by
  have := finiteDimensional_orbitSubspace_of_mem_fdSet hA p
  exact invariantSubspaceExp_eq_of_mem A (orbitSubspace A p) W (orbitSubspace_invariant A p) hW t
    (mem_orbitSubspace_self A p) hp
/-- Every finite-dimensional $A$-invariant subspace $W$ is `fdExp A hA t`-invariant. -/
theorem fdExp_mem_of_invariant (hA : A ∈ fdSet n) {W : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    [FiniteDimensional ℝ W] (hW : ∀ q ∈ W, A q ∈ W) (t : ℝ) {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ W) : fdExp A hA t p ∈ W := by
  rw [fdExp_eq_invariantSubspaceExp hA W hW t hp]; exact Subtype.prop _
/-- `fdExp A hA t` maps `p` into `orbitSubspace A p`. -/
theorem fdExp_mem_orbitSubspace (hA : A ∈ fdSet n) (t : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    fdExp A hA t p ∈ orbitSubspace A p := by
  have := finiteDimensional_orbitSubspace_of_mem_fdSet hA p
  exact fdExp_mem_of_invariant hA (orbitSubspace_invariant A p) t (mem_orbitSubspace_self A p)
/-- Conjugation formula relating `fdExp A hA t` on `W` to `NormedSpace.exp` on `E`. -/
theorem fdExp_restrict_eq_normedSpace_exp (hA : A ∈ fdSet n)
    (W : Submodule ℝ (MvPolynomial (Fin n) ℝ)) [FiniteDimensional ℝ W] (hW : ∀ q ∈ W, A q ∈ W)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (e : W ≃ₗ[ℝ] E)
    (t : ℝ) {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ W) : fdExp A hA t p = ((e.symm (NormedSpace.exp
      (t • (e.toLinearMap.comp ((A.restrict hW).comp e.symm.toLinearMap)).toContinuousLinearMap)
      (e ⟨p, hp⟩)) : W) : MvPolynomial (Fin n) ℝ) := by
  let m := Module.finrank ℝ W; let _ : NormedAlgebra ℚ (FinCLM m) := TauCeti.normedAlgebraRatOfReal
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := TauCeti.normedAlgebraRatOfReal
  rw [fdExp_eq_invariantSubspaceExp hA W hW t hp]; let e₀ := endToFinCLM W
  let φ : FinCLM m ≃ₐ[ℝ] (E →L[ℝ] E) :=
    e₀.symm.trans ((endConjEquiv e).trans (Module.End.toContinuousLinearMap E))
  have hmap := NormedSpace.map_exp φ (LinearMap.continuous_of_finiteDimensional φ.toLinearMap)
    (t • e₀ (A.restrict hW))
  rw [show φ (t • e₀ (A.restrict hW)) = t • (e.toLinearMap.comp
      ((A.restrict hW).comp e.symm.toLinearMap)).toContinuousLinearMap by
    simp [φ, map_smul]; rfl] at hmap
  have happ := congrArg (fun L : E →L[ℝ] E ↦ ((e.symm (L (e ⟨p, hp⟩)) : W) : Poly n)) hmap
  exact (show ((e.symm ((φ (NormedSpace.exp (t • e₀ (A.restrict hW)))) (e ⟨p, hp⟩)) : W) : Poly n) =
      ((invariantSubspaceExp A W hW t ⟨p, hp⟩ : W) : Poly n) by
    simp [φ, endConjEquiv, invariantSubspaceExp, Module.End.toContinuousLinearMap]; rfl) ▸ happ
/-- Matrix representation of `fdExp` on any finite-dimensional $A$-invariant subspace $W$. -/
theorem fdExp_restrict_toMatrix_eq_exp (hA : A ∈ fdSet n)
    (W : Submodule ℝ (MvPolynomial (Fin n) ℝ)) [FiniteDimensional ℝ W] (hW : ∀ q ∈ W, A q ∈ W)
    (t : ℝ) (hw_exp : ∀ q ∈ W, fdExp A hA t q ∈ W) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ W) : LinearMap.toMatrix b b ((fdExp A hA t).restrict hw_exp) =
      NormedSpace.exp (t • LinearMap.toMatrix b b (A.restrict hW)) := by
  open scoped Matrix.Norms.Operator in
  let _ : CompleteSpace (Matrix ι ι ℝ) := Matrix.linftyOpCompleteSpace
  let _ : NormedAlgebra ℚ (FinCLM (Module.finrank ℝ W)) := TauCeti.normedAlgebraRatOfReal
  let _ : NormedAlgebra ℚ (Matrix ι ι ℝ) := TauCeti.normedAlgebraRatOfReal
  let e₀ := endToFinCLM W; let e := LinearMap.toMatrixAlgEquiv b; let ψ := e₀.symm.trans e
  rw [show (fdExp A hA t).restrict hw_exp = invariantSubspaceExp A W hW t from
    LinearMap.ext fun ⟨p, hp⟩ ↦ Subtype.ext (fdExp_eq_invariantSubspaceExp hA W hW t hp)]
  change e (e₀.symm (NormedSpace.exp (t • e₀ (A.restrict hW)))) = _
  exact (NormedSpace.map_exp ψ (LinearMap.continuous_of_finiteDimensional ψ.toLinearMap)
    (t • e₀ (A.restrict hW))).trans (by simp [ψ, e, map_smul]; rfl)
@[simp] theorem fdExp_zero (hA : A ∈ fdSet n) : fdExp A hA 0 = 1 := LinearMap.ext fun p ↦ by
  have := finiteDimensional_orbitSubspace_of_mem_fdSet hA p
  rw [fdExp_eq_invariantSubspaceExp hA (orbitSubspace A p) (orbitSubspace_invariant A p) 0
    (mem_orbitSubspace_self A p), invariantSubspaceExp_zero]; rfl
theorem fdExp_zero_apply (hA : A ∈ fdSet n) (p : MvPolynomial (Fin n) ℝ) :
    fdExp A hA 0 p = p := by rw [fdExp_zero, one_apply_eq_self]
/-- One-parameter group law $e^{(s + t)A} = e^{sA} e^{tA}$ for $A \in \mathfrak{d}$. -/
theorem fdExp_add (hA : A ∈ fdSet n) (s t : ℝ) :
    fdExp A hA (s + t) = fdExp A hA s * fdExp A hA t := LinearMap.ext fun p ↦ by
  let W := orbitSubspace A p; have := finiteDimensional_orbitSubspace_of_mem_fdSet hA p
  have hpW : p ∈ W := mem_orbitSubspace_self A p
  let y : W := invariantSubspaceExp A W (orbitSubspace_invariant A p) t ⟨p, hpW⟩
  rw [mul_apply_eq_comp, fdExp_eq_invariantSubspaceExp hA W (orbitSubspace_invariant A p) t hpW,
    fdExp_eq_invariantSubspaceExp hA W (orbitSubspace_invariant A p) s y.2,
    fdExp_eq_invariantSubspaceExp hA W (orbitSubspace_invariant A p) (s + t) hpW,
    invariantSubspaceExp_add, mul_apply_eq_comp]
theorem fdExp_add_apply (hA : A ∈ fdSet n) (s t : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    fdExp A hA (s + t) p = fdExp A hA s (fdExp A hA t p) := by rw [fdExp_add, mul_apply_eq_comp]
theorem fdExp_neg_mul (hA : A ∈ fdSet n) (t : ℝ) : fdExp A hA (-t) * fdExp A hA t = 1 := by
  rw [← fdExp_add, neg_add_cancel, fdExp_zero]
theorem fdExp_mul_neg (hA : A ∈ fdSet n) (t : ℝ) : fdExp A hA t * fdExp A hA (-t) = 1 := by
  rw [← fdExp_add, add_neg_cancel, fdExp_zero]
theorem isUnit_fdExp (hA : A ∈ fdSet n) (t : ℝ) : IsUnit (fdExp A hA t) :=
  isUnit_iff_exists.mpr ⟨fdExp A hA (-t), fdExp_mul_neg hA t, fdExp_neg_mul hA t⟩
/-- `fdExp A hA t` commutes with `A`. -/
theorem fdExp_comm_self (hA : A ∈ fdSet n) (t : ℝ) : fdExp A hA t * A = A * fdExp A hA t :=
  LinearMap.ext fun p ↦ by
    let W := orbitSubspace A p; have := finiteDimensional_orbitSubspace_of_mem_fdSet hA p
    let _ : NormedAlgebra ℚ (FinCLM (Module.finrank ℝ W)) := TauCeti.normedAlgebraRatOfReal
    have hpW : p ∈ W := mem_orbitSubspace_self A p
    have hApW : A p ∈ W := orbitSubspace_invariant A p p hpW
    rw [mul_apply_eq_comp, mul_apply_eq_comp, fdExp_eq_invariantSubspaceExp hA W
      (orbitSubspace_invariant A p) t hApW, fdExp_eq_invariantSubspaceExp hA W
      (orbitSubspace_invariant A p) t hpW]
    let e := endToFinCLM W; let M := e (A.restrict (orbitSubspace_invariant A p))
    have hcomm : NormedSpace.exp (t • M) * M = M * NormedSpace.exp (t • M) :=
      (Commute.refl M |>.smul_left t).exp_left
    have h1 : (⟨A p, hApW⟩ : W) = e.symm M ⟨p, hpW⟩ := by rw [e.symm_apply_apply]; rfl
    have h2 : A ((invariantSubspaceExp A W (orbitSubspace_invariant A p) t ⟨p, hpW⟩ : W) :
        Poly n) = ((e.symm M (invariantSubspaceExp A W (orbitSubspace_invariant A p) t
          ⟨p, hpW⟩) : W) : Poly n) := by rw [e.symm_apply_apply]; rfl
    rw [h1, h2]; have heq : invariantSubspaceExp A W (orbitSubspace_invariant A p) t * e.symm M =
        e.symm M * invariantSubspaceExp A W (orbitSubspace_invariant A p) t := by
      dsimp only [invariantSubspaceExp]; rw [← map_mul, ← map_mul, hcomm]
    exact congrArg (fun L : Module.End ℝ W ↦ ((L ⟨p, hpW⟩ : W) : Poly n)) heq
/-- `t ↦ fdExp A hA t f₀` is the unique evolution solution for $A \in \mathfrak{d}$. -/
theorem isEvolutionSolution_fdExp (hA : A ∈ fdSet n) (f₀ : MvPolynomial (Fin n) ℝ) :
    IsEvolutionSolution A f₀ (fun t ↦ fdExp A hA t f₀) :=
  @isEvolutionSolution_invariantSubspaceExp n A (orbitSubspace A f₀)
    (finiteDimensional_orbitSubspace_of_mem_fdSet hA f₀) (orbitSubspace_invariant A f₀)
    f₀ (mem_orbitSubspace_self A f₀)
theorem analyticOnNhd_coeff_fdExp (hA : A ∈ fdSet n) (f₀ : MvPolynomial (Fin n) ℝ)
    (α : Fin n →₀ ℕ) : AnalyticOnNhd ℝ (fun t ↦ (fdExp A hA t f₀).coeff α) Set.univ :=
  (isEvolutionSolution_fdExp hA f₀).analyticOnNhd_coeff α
theorem hasDerivAt_coeff_fdExp (hA : A ∈ fdSet n) (f₀ : MvPolynomial (Fin n) ℝ)
    (α : Fin n →₀ ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ (fdExp A hA s f₀).coeff α) ((A (fdExp A hA t f₀)).coeff α) t :=
  (isEvolutionSolution_fdExp hA f₀).hasDerivAt_coeff α t
theorem hasDerivAt_coeff_fdExp_zero (hA : A ∈ fdSet n) (f₀ : MvPolynomial (Fin n) ℝ)
    (α : Fin n →₀ ℕ) : HasDerivAt (fun s ↦ (fdExp A hA s f₀).coeff α) ((A f₀).coeff α) 0 := by
  simpa using hasDerivAt_coeff_fdExp hA f₀ α 0
/-- Every evolution solution for $A \in \mathfrak{d}$ equals `fun t ↦ fdExp A hA t f₀`. -/
theorem eq_fdExp_of_isEvolutionSolution (hA : A ∈ fdSet n) {f₀ : MvPolynomial (Fin n) ℝ}
    {u : ℝ → MvPolynomial (Fin n) ℝ} (hu : IsEvolutionSolution A f₀ u) (t : ℝ) :
    u t = fdExp A hA t f₀ := congrFun (hu.unique (isEvolutionSolution_fdExp hA f₀)) t
/-- **Ch. 9, Problem 1**: uniform degree bound on $\mathbb{R}$ and $[a, b]$. -/
theorem bddTotalDegree_Icc_of_mem_fdSet (hA : A ∈ fdSet n) (f₀ : MvPolynomial (Fin n) ℝ)
    (a b : ℝ) : ∃ D : ℕ, (∀ t : ℝ, (fdExp A hA t f₀).totalDegree ≤ D) ∧
      (∀ t ∈ Set.Icc a b, (fdExp A hA t f₀).totalDegree ≤ D) :=
  let ⟨D, hD⟩ := bddTotalDegree_of_analyticOnNhd_univ (analyticOnNhd_coeff_fdExp hA f₀)
  ⟨D, hD, fun t _ ↦ hD t⟩
/-- Coefficient-wise Taylor series of `fdExp A hA t p`. -/
theorem hasSum_coeff_fdExp (hA : A ∈ fdSet n) (t : ℝ) (p : MvPolynomial (Fin n) ℝ)
    (α : Fin n →₀ ℕ) : HasSum (fun k : ℕ ↦ (t ^ k / (k.factorial : ℝ)) * ((A ^ k) p).coeff α)
      ((fdExp A hA t p).coeff α) := @hasSum_coeff_invariantSubspaceExp n A (orbitSubspace A p)
  (finiteDimensional_orbitSubspace_of_mem_fdSet hA p) (orbitSubspace_invariant A p) t
  ⟨p, mem_orbitSubspace_self A p⟩ α
end FdExpAPI
theorem zero_mem_fdSet : (0 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) ∈ fdSet n :=
  mem_fdSet_iff_forall_bddTotalDegree.mpr fun p ↦ ⟨p.totalDegree, fun k ↦ by rcases k <;> simp⟩
theorem one_mem_fdSet : (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) ∈ fdSet n :=
  mem_fdSet_iff_forall_bddTotalDegree.mpr fun p ↦ ⟨p.totalDegree, fun _ ↦ by simp⟩
/-- Cone property of $\mathfrak{d}$ (Proposition 120, first assertion). -/
theorem smul_mem_fdSet (c : ℝ) {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ fdSet n) :
    c • A ∈ fdSet n := by
  rw [mem_fdSet_iff_forall_bddTotalDegree] at hA ⊢; intro p; obtain ⟨D, hD⟩ := hA p
  exact ⟨D, fun k ↦ by
    rw [smul_pow, LinearMap.smul_apply]; exact (MvPolynomial.totalDegree_smul_le _ _).trans (hD k)⟩
theorem neg_mem_fdSet {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ fdSet n) :
    -A ∈ fdSet n := by rw [← neg_one_smul ℝ A]; exact smul_mem_fdSet (-1 : ℝ) hA
theorem neg_mem_fdSet_iff {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    -A ∈ fdSet n ↔ A ∈ fdSet n := ⟨fun h ↦ neg_neg A ▸ neg_mem_fdSet h, neg_mem_fdSet⟩
theorem fdExp_smul_gen {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ fdSet n)
    (c t : ℝ) : fdExp (c • A) (smul_mem_fdSet c hA) t = fdExp A hA (t * c) :=
  LinearMap.ext fun p ↦ by
    have hu : IsEvolutionSolution (c • A) p (fun s ↦ fdExp A hA (s * c) p) := by
      refine ⟨by simp, fun α s _ ↦ ?_, fun α s ↦ ?_⟩
      · let linC := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) c
        simpa [Function.comp_def, linC, smul_eq_mul] using
          ((analyticOnNhd_coeff_fdExp hA p α) _ trivial).comp (linC.analyticAt s)
      · have hd := (hasDerivAt_coeff_fdExp hA p α (s * c)).comp s (hasDerivAt_mul_const c)
        rwa [show (A (fdExp A hA (s * c) p)).coeff α * c =
            ((c • A) (fdExp A hA (s * c) p)).coeff α by
          rw [LinearMap.smul_apply, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]] at hd
    exact (eq_fdExp_of_isEvolutionSolution (smul_mem_fdSet c hA) hu t).symm
theorem fdExp_neg_gen {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ fdSet n) (t : ℝ) :
    fdExp (-A) (neg_mem_fdSet hA) t = fdExp A hA (-t) := LinearMap.ext fun p ↦ by
  have hu : IsEvolutionSolution (-A) p (fun s ↦ fdExp A hA (-s) p) := by
    refine ⟨by simp, fun α s _ ↦ ((analyticOnNhd_coeff_fdExp hA p α) _ trivial).comp
      (analyticAt_id.neg), fun α s ↦ ?_⟩
    have hd := (hasDerivAt_coeff_fdExp hA p α (-s)).comp s (hasDerivAt_neg s)
    rwa [mul_neg_one, ← MvPolynomial.coeff_neg, ← LinearMap.neg_apply] at hd
  exact (eq_fdExp_of_isEvolutionSolution (neg_mem_fdSet hA) hu t).symm
theorem fdExp_one_op (t : ℝ) :
    fdExp (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) one_mem_fdSet t = Real.exp t • 1 := by
  refine LinearMap.ext fun p ↦ ?_; ext α
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) t).mul_right (p.coeff α)
  rw [← congrFun Real.exp_eq_exp_ℝ t] at hs
  have hexp : HasSum (fun k : ℕ ↦ (t ^ k / (k.factorial : ℝ)) * p.coeff α)
      ((Real.exp t • p).coeff α) :=
    (by simpa [MvPolynomial.coeff_smul, smul_eq_mul] using hs :
      HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • t ^ k) * p.coeff α) _).congr_fun fun k ↦ by
      rw [smul_eq_mul, div_eq_inv_mul, mul_comm (k.factorial : ℝ)⁻¹]
  exact (hasSum_coeff_fdExp (n := n) one_mem_fdSet t p α).unique (by simpa using hexp)
/-- Sufficiency of degree filtration Eq. (41) (lines 4875–4890). -/
theorem mem_fdSet_of_strictMono_degreeLE {d : ℕ → ℕ} (hd : StrictMono d)
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hinv : ∀ i, ∀ p ∈ mvPolyDegreeLE n (d i), A p ∈ mvPolyDegreeLE n (d i)) : A ∈ fdSet n := by
  rw [mem_fdSet_iff_exists_invariant_subspaces]
  refine ⟨fun i ↦ mvPolyDegreeLE n (d i), fun i ↦ finiteDimensional_mvPolyDegreeLE n (d i), ?_,
    hinv⟩; ext p; simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
  exact ⟨p.totalDegree, mem_mvPolyDegreeLE_iff.mpr (hd.id_le p.totalDegree)⟩
/-- Every total-degree-preserving operator lies in $\mathfrak{d}$. -/
theorem preserves_totalDegree_mem_fdSet {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hdeg : ∀ (d : ℕ) (p : MvPolynomial (Fin n) ℝ), p.totalDegree ≤ d → (A p).totalDegree ≤ d) :
    A ∈ fdSet n := mem_fdSet_of_strictMono_degreeLE strictMono_id fun d p hp ↦
  mem_mvPolyDegreeLE_iff.mpr (hdeg d p (mem_mvPolyDegreeLE_iff.mp hp))
/-- Every formal constant-coefficient operator lies in $\mathfrak{d}$. -/
theorem constCoeffToPolyOp_mem_fdSet (q : ConstCoeffSeries n) : constCoeffToPolyOp n q ∈ fdSet n :=
  preserves_totalDegree_mem_fdSet (constCoeffToPolyOp_preserves_totalDegree q)
/-- Compatibility between `fdExp` on $\mathfrak{d}$ and `constCoeffExp` on $\mathfrak{d}_c$. -/
theorem fdExp_constCoeffToPolyOp (a : constCoeffLieAlg n) (t : ℝ) :
    fdExp (constCoeffToPolyOp n a.1) (constCoeffToPolyOp_mem_fdSet a.1) t =
      constCoeffToPolyOp n (constCoeffExp (t • a)).val := by
  refine LinearMap.ext fun p ↦ ?_; ext α; let N := p.totalDegree + 1
  have hzero_out : ∀ k ∉ Finset.range N,
      (t ^ k / (k.factorial : ℝ)) * (((constCoeffToPolyOp n a.1) ^ k) p).coeff α = 0 := by
    intro k hk; rw [Finset.mem_range, not_lt] at hk
    have hp0 : ((constCoeffToPolyOp n a.1) ^ k) p = 0 := by
      rw [← map_pow, constCoeffToPolyOp_apply, diffOpOfCoeffs_apply]
      exact Finset.sum_eq_zero fun γ hγ ↦ by
        rw [coeff_pow_eq_zero_of_multiDeg_lt (mem_constCoeffLieAlg_iff.mp a.2) k γ
          (Nat.lt_of_le_of_lt (mem_multiIndexLe.mp hγ) hk), map_zero, zero_mul]
    simp [hp0]
  have hsum_eq : (∑ k ∈ Finset.range N,
      (t ^ k / (k.factorial : ℝ)) * (((constCoeffToPolyOp n a.1) ^ k) p).coeff α) =
      (constCoeffToPolyOp n (constCoeffExp (t • a)).val p).coeff α := by
    rw [constCoeffToPolyOp_apply, diffOpOfCoeffs_apply, MvPolynomial.coeff_sum]
    have hexp_γ : ∀ γ ∈ multiIndexLe n p.totalDegree,
        MvPowerSeries.coeff γ (constCoeffExp (t • a)).val =
          ∑ k ∈ Finset.range N, (t ^ k / (k.factorial : ℝ)) * MvPowerSeries.coeff γ (a.1 ^ k) := by
      intro γ hγ; rw [coeff_constCoeffExp]
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (mem_multiIndexLe.mp hγ)))
        fun k _ hk ↦ ?_).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      · rw [Finset.mem_range, not_lt] at hk
        rw [coeff_pow_eq_zero_of_multiDeg_lt (mem_constCoeffLieAlg_iff.mp (t • a).2) k γ
          (Nat.lt_of_succ_le hk), mul_zero]
      · change (k.factorial : ℝ)⁻¹ * MvPowerSeries.coeff γ ((t • a.1) ^ k) = _
        rw [smul_pow, map_smul, smul_eq_mul, div_eq_inv_mul]; ring
    have h2 : ∑ γ ∈ multiIndexLe n p.totalDegree,
        (C (MvPowerSeries.coeff γ (constCoeffExp (t • a)).val) * iterPDeriv γ p).coeff α =
        ∑ γ ∈ multiIndexLe n p.totalDegree, ∑ k ∈ Finset.range N, (t ^ k / (k.factorial : ℝ)) *
          (C (MvPowerSeries.coeff γ (a.1 ^ k)) * iterPDeriv γ p).coeff α :=
      Finset.sum_congr rfl fun γ hγ ↦ by
        rw [hexp_γ γ hγ, ← smul_eq_C_mul, MvPolynomial.coeff_smul, smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [← smul_eq_C_mul, MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]
    rw [h2, Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, ← MvPolynomial.coeff_sum, ← diffOpOfCoeffs_apply,
      ← constCoeffToPolyOp_apply, map_pow]
  exact (hasSum_coeff_fdExp (constCoeffToPolyOp_mem_fdSet a.1) t p α).unique
    (hsum_eq ▸ hasSum_sum_of_ne_finset_zero hzero_out)
/-! ### 3. Taylor & Euler Formulas (Corollary 119, Ch. 9, Problem 2, Erratum #5) -/
private lemma continuous_evalOrbitLin_polyLF (W : PolySub n) [FiniteDimensional ℝ W] (x : W) :
    @Continuous (FinCLM (Module.finrank ℝ W)) (Poly n) inferInstance (polyLFTopology n ℝ)
      (evalOrbitLin W x) := by
  let _ : TopologicalSpace (Poly n) := polyLFTopology n ℝ
  have _ : IsStrictLFSpace ℝ (Poly n) := isStrictLFSpace_polyLF n ℝ
  have _ : IsTopologicalAddGroup (Poly n) := isTopologicalAddGroup_polyLF n ℝ
  have _ : ContinuousSMul ℝ (Poly n) := IsStrictLFSpace.continuousSMul (𝕜 := ℝ) (E := Poly n)
  exact LinearMap.continuous_of_finiteDimensional (evalOrbitLin W x)
private lemma restrict_one_add_smul_pow_val (A : PolyEnd n) (W : PolySub n)
    (hW : ∀ q ∈ W, A q ∈ W) (c : ℝ) (k : ℕ) (x : W) :
    ((((1 + c • A.restrict hW) ^ k) x : W) : Poly n) = ((1 + c • A) ^ k) x.1 := by
  induction k with | zero => rfl | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply, Submodule.coe_add,
      Submodule.coe_smul_of_tower, LinearMap.restrict_apply, ih]
/-- **Taylor Series in the LF-Space** (Corollary 119 part 1, Ch. 9, Problem 2). -/
theorem hasSum_fdExp_polyLF {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ fdSet n)
    (t : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    let _ : TopologicalSpace (MvPolynomial (Fin n) ℝ) := polyLFTopology n ℝ
    HasSum (fun k : ℕ ↦ (t ^ k / (k.factorial : ℝ)) • ((A ^ k) p)) (fdExp A hA t p) := by
  let _ : TopologicalSpace (Poly n) := polyLFTopology n ℝ
  have _ : IsTopologicalAddGroup (Poly n) := isTopologicalAddGroup_polyLF n ℝ
  let W := orbitSubspace A p; have := finiteDimensional_orbitSubspace_of_mem_fdSet hA p
  let x : W := ⟨p, mem_orbitSubspace_self A p⟩
  rw [fdExp_eq_invariantSubspaceExp hA W (orbitSubspace_invariant A p) t x.2]
  exact ((invariantSubspace_taylor_euler_map A W (orbitSubspace_invariant A p) W.subtype t x
    (continuous_evalOrbitLin_polyLF W x)).1).congr_fun fun k ↦ by simp [restrict_pow_val, x]
/-- **Repaired Forward Euler Limit in LF-Space** (Corollary 119 part 2). -/
theorem tendsto_forwardEuler_fdExp_polyLF {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hA : A ∈ fdSet n) (t : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    @Tendsto ℕ (MvPolynomial (Fin n) ℝ) (fun k : ℕ ↦ ((1 + (t / (k : ℝ)) • A) ^ k) p) atTop
      (@nhds _ (polyLFTopology n ℝ) (fdExp A hA t p)) := by
  let _ : TopologicalSpace (Poly n) := polyLFTopology n ℝ
  have _ : IsTopologicalAddGroup (Poly n) := isTopologicalAddGroup_polyLF n ℝ
  let W := orbitSubspace A p; have := finiteDimensional_orbitSubspace_of_mem_fdSet hA p
  let x : W := ⟨p, mem_orbitSubspace_self A p⟩
  rw [fdExp_eq_invariantSubspaceExp hA W (orbitSubspace_invariant A p) t x.2]
  exact ((invariantSubspace_taylor_euler_map A W (orbitSubspace_invariant A p) W.subtype t x
    (continuous_evalOrbitLin_polyLF W x)).2.1).congr fun _ ↦ restrict_one_add_smul_pow_val ..
/-- $\mathrm{id}_W - \frac{t}{k} A|_W$ is invertible for large $k$ on finite-dim $W$. -/
theorem eventually_isUnit_one_sub_restrict (A : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (W : Submodule ℝ (MvPolynomial (Fin n) ℝ)) [FiniteDimensional ℝ W]
    (hW : ∀ q ∈ W, A q ∈ W) (t : ℝ) :
    ∀ᶠ k : ℕ in atTop, IsUnit (1 - (t / (k : ℝ)) • A.restrict hW) := by
  let e := endToFinCLM W; filter_upwards [(eventually_isUnit_and_tendsto_backwardEuler_finCLM
    (t • e (A.restrict hW))).1] with k hk
  rw [show 1 - (k : ℝ)⁻¹ • (t • e (A.restrict hW)) = e (1 - (t / (k : ℝ)) • A.restrict hW) by
    rw [map_sub e, map_one, map_smul, smul_smul, div_eq_mul_inv, mul_comm]] at hk
  simpa using hk.map e.symm.toMonoidHom
/-- **Repaired Backward Euler / Resolvent Limit in LF-Space** (Corollary 119 part 3). -/
theorem tendsto_backwardEuler_fdExp_polyLF {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hA : A ∈ fdSet n) (W : Submodule ℝ (MvPolynomial (Fin n) ℝ)) [FiniteDimensional ℝ W]
    (hW : ∀ q ∈ W, A q ∈ W) (t : ℝ) {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ W) :
    @Tendsto ℕ (MvPolynomial (Fin n) ℝ)
      (fun k : ℕ ↦ (((Ring.inverse (1 - (t / (k : ℝ)) • A.restrict hW)) ^ k) ⟨p, hp⟩ :
        MvPolynomial (Fin n) ℝ)) atTop (@nhds _ (polyLFTopology n ℝ) (fdExp A hA t p)) := by
  let _ : TopologicalSpace (Poly n) := polyLFTopology n ℝ
  have _ : IsTopologicalAddGroup (Poly n) := isTopologicalAddGroup_polyLF n ℝ
  rw [fdExp_eq_invariantSubspaceExp hA W hW t hp]
  exact (invariantSubspace_taylor_euler_map A W hW W.subtype t ⟨p, hp⟩
    (continuous_evalOrbitLin_polyLF W ⟨p, hp⟩)).2.2
/-- **Normed-Subspace Taylor & Euler Limits** (Corollary 119 on $W \simeq_\mathbb{R} E$). -/
theorem fdExp_taylor_euler_normed {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ fdSet n)
    (W : Submodule ℝ (MvPolynomial (Fin n) ℝ)) [FiniteDimensional ℝ W] (hW : ∀ q ∈ W, A q ∈ W)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : W ≃ₗ[ℝ] E) (t : ℝ)
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ W) :
    let y : E := e ⟨fdExp A hA t p, fdExp_mem_of_invariant hA hW t hp⟩
    HasSum (fun k : ℕ ↦ (t ^ k / (k.factorial : ℝ)) • e (((A.restrict hW) ^ k) ⟨p, hp⟩)) y ∧
      Tendsto (fun k : ℕ ↦ e (((1 + (t / (k : ℝ)) • A.restrict hW) ^ k) ⟨p, hp⟩)) atTop (𝓝 y) ∧
      Tendsto (fun k : ℕ ↦ e (((Ring.inverse (1 - (t / (k : ℝ)) • A.restrict hW)) ^ k) ⟨p, hp⟩))
        atTop (𝓝 y) := by
  let φ : FinCLM (Module.finrank ℝ W) →ₗ[ℝ] E :=
    { toFun M := e ((endToFinCLM W).symm M ⟨p, hp⟩), map_add' _ _ := by simp,
      map_smul' _ _ := by simp }
  dsimp only; rw [show (⟨fdExp A hA t p, fdExp_mem_of_invariant hA hW t hp⟩ : W) =
      invariantSubspaceExp A W hW t ⟨p, hp⟩ from
    Subtype.ext (fdExp_eq_invariantSubspaceExp hA W hW t hp)]
  exact invariantSubspace_taylor_euler_map A W hW e.toLinearMap t ⟨p, hp⟩
    (LinearMap.continuous_of_finiteDimensional φ)
/-- **Erratum #5 Counterexample**: for $A = \mathrm{id} \in \mathfrak{d}$ and $t = 0$,
$(\mathrm{id} + \mathrm{id}/k)^k(1) \to e \cdot 1 \ne 1 = e^{0 \cdot \mathrm{id}}(1)$. -/
theorem not_tendsto_omitted_t_forwardEuler_zero :
    let A : Module.End ℝ (MvPolynomial (Fin n) ℝ) := 1
    A ∈ fdSet n ∧ @Tendsto ℕ (MvPolynomial (Fin n) ℝ) (fun k : ℕ ↦ ((1 + (k : ℝ)⁻¹ • A) ^ k) 1)
      atTop (@nhds _ (polyLFTopology n ℝ) (Real.exp 1 • 1)) ∧
    Real.exp 1 • (1 : MvPolynomial (Fin n) ℝ) ≠ fdExp A one_mem_fdSet 0 1 ∧
    ¬ @Tendsto ℕ (MvPolynomial (Fin n) ℝ) (fun k : ℕ ↦ ((1 + (k : ℝ)⁻¹ • A) ^ k) 1) atTop
      (@nhds _ (polyLFTopology n ℝ) (fdExp A one_mem_fdSet 0 1)) := by
  let _ : TopologicalSpace (Poly n) := polyLFTopology n ℝ
  have _ : T2Space (Poly n) := t2Space_polyLF n ℝ; let A : PolyEnd n := 1
  have ht1 : Tendsto (fun k : ℕ ↦ ((1 + (k : ℝ)⁻¹ • A) ^ k) 1) atTop (𝓝 (Real.exp 1 • 1)) := by
    have h := tendsto_forwardEuler_fdExp_polyLF (n := n) one_mem_fdSet 1 1
    rw [fdExp_one_op, LinearMap.smul_apply, one_apply_eq_self] at h; simpa [one_div] using h
  have hne : Real.exp 1 • (1 : Poly n) ≠ fdExp A one_mem_fdSet 0 1 := by
    rw [fdExp_zero_apply]; intro heq; have hc := congrArg (fun q : Poly n ↦ q.coeff 0) heq
    simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_one, ↓reduceIte, smul_eq_mul,
      mul_one] at hc; exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne' hc
  exact ⟨one_mem_fdSet, ht1, hne, fun ht0 ↦ hne (tendsto_nhds_unique ht1 ht0)⟩
end CharacterizationAndExp
/-! ### 4. Non-Convexity Proposition 120 & Shifts (Example 121) -/
section NonConvexityAndShifts
private def monomialOp {n : ℕ} (f : (Fin n →₀ ℕ) → Poly n) : PolyEnd n :=
  (MvPolynomial.basisMonomials (Fin n) ℝ).constr ℝ f
private lemma monomialOp_monomial {n : ℕ} (f : (Fin n →₀ ℕ) → Poly n) (α : Fin n →₀ ℕ) :
    monomialOp f (monomial α 1) = f α := by
  simpa [monomialOp, MvPolynomial.coe_basisMonomials] using
    (MvPolynomial.basisMonomials (Fin n) ℝ).constr_basis ℝ f α
private lemma totalDegree_monomial_single {n : ℕ} (i : Fin n) (m : ℕ) :
    (monomial (Finsupp.single i m) (1 : ℝ)).totalDegree = m := by
  rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]; exact multiDeg_single i m
private lemma fin1_eq_single (α : Fin 1 →₀ ℕ) : α = Finsupp.single 0 (α 0) := by ext; simp
private lemma fin1_multiDeg (α : Fin 1 →₀ ℕ) : multiDeg α = α 0 := by
  conv_lhs => rw [fin1_eq_single α]; exact multiDeg_single 0 (α 0)
private lemma natDegree_aeval_X_le_totalDegree {n : ℕ} (q : Poly n) :
    (MvPolynomial.aeval (R := ℝ) (fun _ : Fin n ↦ (Polynomial.X : Polynomial ℝ)) q).natDegree ≤
      q.totalDegree := by
  conv_lhs => rw [poly_eq_sum_support q, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα ↦ ?_
  rw [map_smul, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod,
    Finset.prod_pow_eq_pow_sum]
  exact ((Polynomial.natDegree_smul_le _ _).trans (Polynomial.natDegree_X_pow_le _)).trans
    (MvPolynomial.le_totalDegree hα)
private lemma idempotent_mem_fdSet {n : ℕ} {L : PolyEnd n} (hL : L ^ 2 = L) : L ∈ fdSet n := by
  rw [mem_fdSet_iff_forall_bddTotalDegree]; intro p
  have hpow : ∀ k : ℕ, (L ^ (k + 1)) p = L p := fun k ↦ by induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, ← mul_apply_eq_comp, ← sq, hL]
  exact ⟨max p.totalDegree (L p).totalDegree, fun k ↦ by
    rcases k with _ | k; · simp
    rw [hpow k]; exact le_max_right _ _⟩
private lemma notMem_fdSet_of_unbounded {n : ℕ} {L : PolyEnd n} (p : Poly n)
    (hunb : ∀ D : ℕ, ∃ k : ℕ, D < ((L ^ k) p).totalDegree) : L ∉ fdSet n := fun hL ↦
  let ⟨D, hD⟩ := (mem_fdSet_iff_forall_bddTotalDegree.mp hL) p
  let ⟨k, hk⟩ := hunb D; absurd (hD k) (not_le.mpr hk)
private def evenCoordShiftOp {n : ℕ} (i : Fin n) : PolyEnd n :=
  monomialOp fun α ↦ if Even (α i) then monomial α 1 else monomial (α + Finsupp.single i 1) 1
private def oddCoordShiftOp {n : ℕ} (i : Fin n) : PolyEnd n :=
  monomialOp fun α ↦ if Even (α i) then monomial (α + Finsupp.single i 1) 1 else monomial α 1
private lemma evenCoordShiftOp_mem_fdSet {n : ℕ} (i : Fin n) : evenCoordShiftOp i ∈ fdSet n :=
  idempotent_mem_fdSet <| linearMap_ext_monomial_one fun α ↦ by
    rw [sq, mul_apply_eq_comp]; by_cases h : Even (α i)
    · simp [evenCoordShiftOp, monomialOp_monomial, h]
    · simp [evenCoordShiftOp, monomialOp_monomial, h, Nat.even_add_one.mpr h]
private lemma oddCoordShiftOp_mem_fdSet {n : ℕ} (i : Fin n) : oddCoordShiftOp i ∈ fdSet n :=
  idempotent_mem_fdSet <| linearMap_ext_monomial_one fun α ↦ by
    rw [sq, mul_apply_eq_comp]; by_cases h : Even (α i)
    · have hodd : ¬ Even (α i + 1) := by rw [Nat.even_add_one, not_not]; exact h
      simp [oddCoordShiftOp, monomialOp_monomial, h, hodd]
    · simp [oddCoordShiftOp, monomialOp_monomial, h]
private lemma evenCoordShiftOp_add_oddCoordShiftOp_notMem {n : ℕ} (i : Fin n) :
    evenCoordShiftOp i + oddCoordShiftOp i ∉ fdSet n := by
  let u : Poly n := 1 + monomial (Finsupp.single i 1) 1
  have hact : evenCoordShiftOp i + oddCoordShiftOp i = LinearMap.mul ℝ (Poly n) u :=
    linearMap_ext_monomial_one fun α ↦ by
      change evenCoordShiftOp i (monomial α 1) + oddCoordShiftOp i (monomial α 1) = u * monomial α 1
      rw [evenCoordShiftOp, oddCoordShiftOp, monomialOp_monomial, monomialOp_monomial, add_mul,
        one_mul, MvPolynomial.monomial_mul_monomial, one_mul, add_comm (Finsupp.single i 1) α]
      split_ifs <;> abel
  have hpow : ∀ k : ℕ, ((evenCoordShiftOp i + oddCoordShiftOp i) ^ k) 1 = u ^ k := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, hact]; exact (pow_succ' _ k).symm
  let ψ := MvPolynomial.aeval (R := ℝ) (fun _ : Fin n ↦ (Polynomial.X : Polynomial ℝ))
  have hψu : 1 ≤ (ψ u).natDegree := Polynomial.le_natDegree_of_ne_zero <| by
    simp [ψ, u, MvPolynomial.aeval_monomial, Polynomial.coeff_one]
  refine notMem_fdSet_of_unbounded 1 fun D ↦ ⟨D + 1, ?_⟩
  have hdeg : D + 1 ≤ (ψ (u ^ (D + 1))).natDegree := by
    rw [map_pow, Polynomial.natDegree_pow]; exact Nat.le_mul_of_pos_right _ hψu
  have := hdeg.trans (natDegree_aeval_X_le_totalDegree (u ^ (D + 1))); rw [← hpow] at this; omega
/-- Example 121: $A(x^{2m}) = x^{2m}$, $A(x^{2m+1}) = x^{2m+2}$. -/
@[nolint defsWithUnderscore]
def evenShiftOp : Module.End ℝ (MvPolynomial (Fin 1) ℝ) := evenCoordShiftOp 0
/-- Example 121: $B(x^{2m}) = x^{2m+1}$, $B(x^{2m+1}) = x^{2m+1}$. -/
@[nolint defsWithUnderscore]
def oddShiftOp : Module.End ℝ (MvPolynomial (Fin 1) ℝ) := oddCoordShiftOp 0
@[simp] theorem evenShiftOp_even (m : ℕ) : evenShiftOp (monomial (Finsupp.single 0 (2 * m)) 1) =
    monomial (Finsupp.single 0 (2 * m)) 1 := by
  simp [evenShiftOp, evenCoordShiftOp, monomialOp_monomial]
theorem evenShiftOp_odd (m : ℕ) : evenShiftOp (monomial (Finsupp.single 0 (2 * m + 1)) 1) =
    monomial (Finsupp.single 0 (2 * m + 2)) 1 := by
  simp [evenShiftOp, evenCoordShiftOp, monomialOp_monomial,
    show ¬ Even (2 * m + 1) by simp, ← Finsupp.single_add]
@[simp] theorem oddShiftOp_even (m : ℕ) : oddShiftOp (monomial (Finsupp.single 0 (2 * m)) 1) =
    monomial (Finsupp.single 0 (2 * m + 1)) 1 := by
  simp [oddShiftOp, oddCoordShiftOp, monomialOp_monomial, ← Finsupp.single_add]
theorem oddShiftOp_odd (m : ℕ) : oddShiftOp (monomial (Finsupp.single 0 (2 * m + 1)) 1) =
    monomial (Finsupp.single 0 (2 * m + 1)) 1 := by
  simp [oddShiftOp, oddCoordShiftOp, monomialOp_monomial, show ¬ Even (2 * m + 1) by simp]
theorem evenShiftOp_mem_fdSet : evenShiftOp ∈ fdSet 1 := evenCoordShiftOp_mem_fdSet 0
theorem oddShiftOp_mem_fdSet : oddShiftOp ∈ fdSet 1 := oddCoordShiftOp_mem_fdSet 0
theorem evenShiftOp_mem_mvPolyDegreeLE_two_mul (m : ℕ) {p : MvPolynomial (Fin 1) ℝ}
    (hp : p ∈ mvPolyDegreeLE 1 (2 * m)) : evenShiftOp p ∈ mvPolyDegreeLE 1 (2 * m) := by
  rw [mem_mvPolyDegreeLE_iff] at hp ⊢; rw [poly_eq_sum_support p, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα ↦ ?_)
  have hαle : α 0 ≤ 2 * m :=
    (fin1_multiDeg α).symm.trans_le ((MvPolynomial.le_totalDegree hα).trans hp)
  rw [map_smul]; refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [fin1_eq_single α, evenShiftOp, evenCoordShiftOp, monomialOp_monomial]
  by_cases hev : Even (α 0)
  · simp only [Finsupp.single_eq_same, hev, ↓reduceIte, totalDegree_monomial_single]; exact hαle
  · simp only [Finsupp.single_eq_same, hev, ↓reduceIte, ← Finsupp.single_add,
      totalDegree_monomial_single]; rw [Nat.even_iff] at hev; omega
theorem oddShiftOp_mem_mvPolyDegreeLE_two_mul_add_one (m : ℕ) {p : MvPolynomial (Fin 1) ℝ}
    (hp : p ∈ mvPolyDegreeLE 1 (2 * m + 1)) : oddShiftOp p ∈ mvPolyDegreeLE 1 (2 * m + 1) := by
  rw [mem_mvPolyDegreeLE_iff] at hp ⊢; rw [poly_eq_sum_support p, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα ↦ ?_)
  have hαle : α 0 ≤ 2 * m + 1 :=
    (fin1_multiDeg α).symm.trans_le ((MvPolynomial.le_totalDegree hα).trans hp)
  rw [map_smul]; refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [fin1_eq_single α, oddShiftOp, oddCoordShiftOp, monomialOp_monomial]
  by_cases hev : Even (α 0)
  · simp only [Finsupp.single_eq_same, hev, ↓reduceIte, ← Finsupp.single_add,
      totalDegree_monomial_single]; rw [Nat.even_iff] at hev; omega
  · simp only [Finsupp.single_eq_same, hev, ↓reduceIte, totalDegree_monomial_single]; exact hαle
theorem evenShiftOp_add_oddShiftOp_notMem_fdSet : evenShiftOp + oddShiftOp ∉ fdSet 1 :=
  evenCoordShiftOp_add_oddCoordShiftOp_notMem 0
/-- **Proposition 120**: for every $n \ge 1$, $\mathfrak{d}$ is not convex. -/
theorem not_convex_fdSet (n : ℕ) [NeZero n] : ¬ Convex ℝ (fdSet n) := fun hconv ↦ by
  have hsum := smul_mem_fdSet (2 : ℝ) (hconv (evenCoordShiftOp_mem_fdSet (0 : Fin n))
    (oddCoordShiftOp_mem_fdSet (0 : Fin n)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
  rw [smul_add, smul_smul, smul_smul] at hsum; norm_num at hsum
  exact evenCoordShiftOp_add_oddCoordShiftOp_notMem (0 : Fin n) hsum
/-- Example 122: $AB \notin \mathfrak{d}$. -/
theorem evenShiftOp_mul_oddShiftOp_notMem_fdSet : evenShiftOp * oddShiftOp ∉ fdSet 1 := by
  have hpow : ∀ k : ℕ, ((evenShiftOp * oddShiftOp) ^ k) 1 =
      monomial (Finsupp.single 0 (2 * k)) 1 := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp, oddShiftOp_even, evenShiftOp_odd]
      exact congrArg (fun m ↦ monomial (Finsupp.single 0 m) 1) (by omega)
  exact notMem_fdSet_of_unbounded 1 fun D ↦
    ⟨D + 1, by rw [hpow, totalDegree_monomial_single]; omega⟩
/-- Example 122: $BA \notin \mathfrak{d}$. -/
theorem oddShiftOp_mul_evenShiftOp_notMem_fdSet : oddShiftOp * evenShiftOp ∉ fdSet 1 := by
  have hpow : ∀ k : ℕ, ((oddShiftOp * evenShiftOp) ^ k) (monomial (Finsupp.single 0 1) 1) =
      monomial (Finsupp.single 0 (2 * k + 1)) 1 := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp, evenShiftOp_odd,
        show 2 * k + 2 = 2 * (k + 1) by omega, oddShiftOp_even]
  exact notMem_fdSet_of_unbounded (monomial (Finsupp.single 0 1) 1) fun D ↦
    ⟨D + 1, by rw [hpow, totalDegree_monomial_single]; omega⟩
/-- Example 123: $[A, B] = AB - BA \notin \mathfrak{d}$. -/
theorem commutator_evenShiftOp_oddShiftOp_notMem_fdSet :
    evenShiftOp * oddShiftOp - oddShiftOp * evenShiftOp ∉ fdSet 1 := by
  let C := evenShiftOp * oddShiftOp - oddShiftOp * evenShiftOp
  let E : PolySub 1 :=
    Submodule.span ℝ (Set.range fun m : ℕ ↦ monomial (Finsupp.single 0 (2 * m)) (1 : ℝ))
  let w : Poly 1 := monomial (Finsupp.single 0 4) 1 - monomial (Finsupp.single 0 2) 1
  have hC2_gen : ∀ m : ℕ, C (C (monomial (Finsupp.single 0 (2 * m)) 1)) =
      w * monomial (Finsupp.single 0 (2 * m)) 1 := fun m ↦ by
    have hCe : ∀ r : ℕ, C (monomial (Finsupp.single 0 (2 * r)) 1) =
        monomial (Finsupp.single 0 (2 * r + 2)) 1 - monomial (Finsupp.single 0 (2 * r + 1)) 1 :=
      fun r ↦ by rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, oddShiftOp_even,
        evenShiftOp_odd, evenShiftOp_even, oddShiftOp_even]
    have hCo : ∀ r : ℕ, C (monomial (Finsupp.single 0 (2 * r + 1)) 1) =
        monomial (Finsupp.single 0 (2 * r + 2)) 1 - monomial (Finsupp.single 0 (2 * r + 3)) 1 :=
      fun r ↦ by
        rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, oddShiftOp_odd,
          evenShiftOp_odd]; conv_lhs => arg 2; arg 2; rw [show 2 * r + 2 = 2 * (r + 1) by omega]
        rw [oddShiftOp_even, show 2 * (r + 1) + 1 = 2 * r + 3 by omega]
    rw [hCe m, map_sub, show 2 * m + 2 = 2 * (m + 1) by omega, hCe (m + 1), hCo m, sub_mul,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
      ← Finsupp.single_add, ← Finsupp.single_add, show 2 * (m + 1) + 2 = 2 * m + 4 by omega,
      show 2 * (m + 1) + 1 = 2 * m + 3 by omega, show 4 + 2 * m = 2 * m + 4 by omega,
      show 2 + 2 * m = 2 * m + 2 by omega]; abel
  have hE_mul : ∀ p ∈ E, w * p ∈ E ∧ C (C p) = w * p := fun p hp ↦ by
    refine Submodule.span_induction (fun _ ⟨m, hm⟩ ↦ ?_) ⟨by simp, by simp⟩
      (fun x y _ _ hx hy ↦ ⟨by rw [mul_add]; exact E.add_mem hx.1 hy.1,
        by rw [map_add, map_add, hx.2, hy.2, mul_add]⟩)
      (fun c x _ hx ↦ ⟨by rw [mul_smul_comm]; exact E.smul_mem c hx.1,
        by rw [map_smul, map_smul, hx.2, mul_smul_comm]⟩) hp
    subst hm; refine ⟨?_, hC2_gen m⟩
    rw [sub_mul, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
      ← Finsupp.single_add, ← Finsupp.single_add]
    exact E.sub_mem (Submodule.subset_span ⟨m + 2, by simp [show 4 + 2 * m = 2 * (m + 2) by omega]⟩)
      (Submodule.subset_span ⟨m + 1, by simp [show 2 + 2 * m = 2 * (m + 1) by omega]⟩)
  have hpow : ∀ r : ℕ, w ^ r ∈ E ∧ (C ^ (2 * r)) 1 = w ^ r := fun r ↦ by
    induction r with
    | zero =>
      refine ⟨by simpa using Submodule.subset_span (s := Set.range fun m : ℕ ↦
        monomial (Finsupp.single 0 (2 * m)) (1 : ℝ)) ⟨0, rfl⟩, by simp⟩
    | succ r ih =>
      rw [pow_succ']; refine ⟨(hE_mul _ ih.1).1, ?_⟩
      rw [show 2 * (r + 1) = 2 + 2 * r by omega, pow_add, mul_apply_eq_comp, ih.2, sq,
        mul_apply_eq_comp, (hE_mul _ ih.1).2]
  let ψ := MvPolynomial.aeval (R := ℝ) (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℝ))
  have hψw : 4 ≤ (ψ w).natDegree := Polynomial.le_natDegree_of_ne_zero <| by
    simp [ψ, w, MvPolynomial.aeval_monomial, Finsupp.prod]
  refine notMem_fdSet_of_unbounded 1 fun D ↦ ⟨2 * (D + 1), ?_⟩
  have hdeg : 4 * (D + 1) ≤ (ψ (w ^ (D + 1))).natDegree := by
    rw [map_pow, Polynomial.natDegree_pow]; have := Nat.mul_le_mul_left (D + 1) hψw; omega
  have hle := hdeg.trans (natDegree_aeval_X_le_totalDegree (w ^ (D + 1)))
  rw [← (hpow (D + 1)).2] at hle; dsimp only [C] at hle; omega
/-- Common invariant subspace closure (lines 4824–4835 & 4860–4868): sum in $\mathfrak{d}$. -/
theorem add_mem_fdSet_of_common_invariant {n : ℕ} {A B : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)} (hfin : ∀ i, FiniteDimensional ℝ (V i))
    (hsup : ⨆ i, V i = ⊤) (hA : ∀ i, ∀ p ∈ V i, A p ∈ V i) (hB : ∀ i, ∀ p ∈ V i, B p ∈ V i) :
    A + B ∈ fdSet n := mem_fdSet_iff_forall_monomial_bddAbove.mpr
  (monomial_bdd_of_iSup_invariant hfin hsup fun i p hp ↦ (V i).add_mem (hA i p hp) (hB i p hp))
/-- Common invariant subspace closure: product $AB \in \mathfrak{d}$. -/
theorem mul_mem_fdSet_of_common_invariant {n : ℕ} {A B : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)} (hfin : ∀ i, FiniteDimensional ℝ (V i))
    (hsup : ⨆ i, V i = ⊤) (hA : ∀ i, ∀ p ∈ V i, A p ∈ V i) (hB : ∀ i, ∀ p ∈ V i, B p ∈ V i) :
    A * B ∈ fdSet n := mem_fdSet_iff_forall_monomial_bddAbove.mpr
  (monomial_bdd_of_iSup_invariant hfin hsup fun i p hp ↦ hA i _ (hB i p hp))
/-- Common invariant subspace closure: commutator $[A, B] = AB - BA \in \mathfrak{d}$. -/
theorem commutator_mem_fdSet_of_common_invariant {n : ℕ}
    {A B : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    {V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)} (hfin : ∀ i, FiniteDimensional ℝ (V i))
    (hsup : ⨆ i, V i = ⊤) (hA : ∀ i, ∀ p ∈ V i, A p ∈ V i) (hB : ∀ i, ∀ p ∈ V i, B p ∈ V i) :
    A * B - B * A ∈ fdSet n := mem_fdSet_iff_forall_monomial_bddAbove.mpr
  (monomial_bdd_of_iSup_invariant hfin hsup
    fun i p hp ↦ (V i).sub_mem (hA i _ (hB i p hp)) (hB i _ (hA i p hp)))
end NonConvexityAndShifts
/-! ### 5. Section 9.2: Prime-Shift Example, Jordan Block (Example 125), Corollary 4.5 -/
section Section92ExamplesAndInvariance
/-- Prime-shift operator (lines 4896–4932 of `arXiv:2602.10926v1`): $A(x^{2m}) = x^{p_{m+1}}$
(`Nat.nth Nat.Prime m`) for $m \ge 1$, and $A(x^k) = 0$ otherwise. -/
@[nolint defsWithUnderscore]
def primeShiftOp : Module.End ℝ (MvPolynomial (Fin 1) ℝ) := monomialOp fun α ↦
  if Even (α 0) ∧ 0 < α 0 then monomial (Finsupp.single 0 (Nat.nth Nat.Prime (α 0 / 2))) 1 else 0
@[simp] theorem primeShiftOp_one : primeShiftOp 1 = 0 := by
  rw [MvPolynomial.one_def, primeShiftOp, monomialOp_monomial]; simp
theorem primeShiftOp_monomial_even_pos {m : ℕ} (hm : 0 < m) :
    primeShiftOp (monomial (Finsupp.single 0 (2 * m)) 1) =
      monomial (Finsupp.single 0 (Nat.nth Nat.Prime m)) 1 := by
  have hpos : 0 < 2 * m := by omega
  simp [primeShiftOp, monomialOp_monomial, hpos]
theorem primeShiftOp_monomial_odd (m : ℕ) :
    primeShiftOp (monomial (Finsupp.single 0 (2 * m + 1)) 1) = 0 := by
  simp [primeShiftOp, monomialOp_monomial, show ¬ Even (2 * m + 1) by simp]
/-- `primeShiftOp` is 2-nilpotent ($A^2 = 0$), as `Nat.nth Nat.Prime m` is odd for $m \ge 1$. -/
theorem primeShiftOp_sq_eq_zero : primeShiftOp ^ 2 = 0 :=
  linearMap_ext_monomial_one fun α ↦ by
    rw [sq, mul_apply_eq_comp, LinearMap.zero_apply, primeShiftOp, monomialOp_monomial]
    split_ifs with h
    · rw [monomialOp_monomial, Finsupp.single_eq_same]
      have hm : 0 < α 0 / 2 := by obtain ⟨⟨r, hr⟩, hpos⟩ := h; omega
      have hgt2 : 2 < Nat.nth Nat.Prime (α 0 / 2) := by
        simpa [Nat.nth_prime_zero_eq_two] using Nat.nth_strictMono Nat.infinite_setOfPred_prime hm
      have hnot_ev : ¬ Even (Nat.nth Nat.Prime (α 0 / 2)) := fun hev ↦ by
        have := (Nat.Prime.even_iff (Nat.prime_nth_prime _)).mp hev; omega
      simp [hnot_ev]
    · exact map_zero _
theorem primeShiftOp_mem_fdSet : primeShiftOp ∈ fdSet 1 := by
  rw [mem_fdSet_iff_forall_bddTotalDegree]; intro p
  refine ⟨max p.totalDegree (primeShiftOp p).totalDegree, fun k ↦ ?_⟩
  rcases k with _ | _ | k
  · simp
  · simp
  · rw [show k + 1 + 1 = 2 + k by omega, pow_add, primeShiftOp_sq_eq_zero]; simp
theorem fdExp_primeShiftOp (t : ℝ) :
    fdExp primeShiftOp primeShiftOp_mem_fdSet t = 1 + t • primeShiftOp := by
  refine LinearMap.ext fun p ↦ ?_; ext α
  have hzero : ∀ k ∉ ({0, 1} : Finset ℕ),
      (t ^ k / (k.factorial : ℝ)) * ((primeShiftOp ^ k) p).coeff α = 0 := fun k hk ↦ by
    have hk2 : 2 ≤ k := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk2
    have hp0 : primeShiftOp ^ (2 + r) = 0 := by rw [pow_add, primeShiftOp_sq_eq_zero, zero_mul]
    rw [hp0]; simp
  exact (hasSum_coeff_fdExp primeShiftOp_mem_fdSet t p α).unique (by
    simpa [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using
      hasSum_sum_of_ne_finset_zero hzero)
private lemma nth_prime_ge_two_mul_add_three {m : ℕ} (hm : 4 ≤ m) :
    2 * m + 3 ≤ Nat.nth Nat.Prime m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; induction k with
  | zero => simp [Nat.nth_prime_four_eq_eleven]
  | succ k ih =>
    let p := Nat.nth Nat.Prime (4 + k); let q := Nat.nth Nat.Prime (4 + k + 1)
    have hpq : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)
    have hp_odd : ¬ Even p := fun hev ↦ by
      have := (Nat.Prime.even_iff (Nat.prime_nth_prime _)).mp hev
      have hgt : 2 < p := by
        simpa [Nat.nth_prime_zero_eq_two] using
          Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : 0 < 4 + k)
      omega
    have hq_odd : ¬ Even q := fun hev ↦ by
      have := (Nat.Prime.even_iff (Nat.prime_nth_prime _)).mp hev; omega
    rw [Nat.even_iff] at hp_odd hq_odd; have := ih (by omega); change 2 * _ + 3 ≤ q; omega
/-- For every $d \ge 8$, `primeShiftOp` fails to preserve $\mathbb{R}[x]_{\le d}$. -/
theorem primeShiftOp_not_preserves_mvPolyDegreeLE {d : ℕ} (hd : 8 ≤ d) :
    ∃ p ∈ mvPolyDegreeLE 1 d, primeShiftOp p ∉ mvPolyDegreeLE 1 d := by
  let m := d / 2; refine ⟨monomial (Finsupp.single 0 (2 * m)) 1,
    mem_mvPolyDegreeLE_iff.mpr (by rw [totalDegree_monomial_single]; omega), ?_⟩
  rw [primeShiftOp_monomial_even_pos (by omega), mem_mvPolyDegreeLE_iff,
    totalDegree_monomial_single, not_le]
  have := nth_prime_ge_two_mul_add_three (by omega : 4 ≤ m); omega
/-- `primeShiftOp ∈ fdSet 1` admits no strictly increasing invariant degree filtration. -/
theorem not_exists_strictMono_degreeLE_primeShiftOp : ¬ ∃ d : ℕ → ℕ, StrictMono d ∧
    ∀ i, ∀ p ∈ mvPolyDegreeLE 1 (d i), primeShiftOp p ∈ mvPolyDegreeLE 1 (d i) := fun ⟨_, hd, h⟩ ↦
  let ⟨p, hp, hnp⟩ := primeShiftOp_not_preserves_mvPolyDegreeLE (hd.id_le 8); hnp (h 8 p hp)
/-- Partial differentiation $\partial_{x_i}$ lies in $\mathfrak{d}$. -/
theorem pderiv_mem_fdSet {n : ℕ} (i : Fin n) : (MvPolynomial.pderiv i).toLinearMap ∈ fdSet n :=
  preserves_totalDegree_mem_fdSet fun d p hp ↦ by
    change (MvPolynomial.pderiv i p).totalDegree ≤ d; rw [← iterPDeriv_single_one]
    exact ((totalDegree_iterPDeriv_le _ p).trans (Nat.sub_le _ _)).trans hp
/-- **Erratum #6 Witness (Example 125)**: $\bot = \{0\}$ is finite-dimensional and
$\partial_x$-invariant, yet $\bot \ne \mathbb{R}[x]_{\le d}$ for all $d$. -/
theorem bot_invariant_pderiv_and_ne_mvPolyDegreeLE :
    (∀ p ∈ (⊥ : Submodule ℝ (MvPolynomial (Fin 1) ℝ)),
      MvPolynomial.pderiv 0 p ∈ (⊥ : Submodule ℝ (MvPolynomial (Fin 1) ℝ))) ∧
    ∀ d : ℕ, (⊥ : Submodule ℝ (MvPolynomial (Fin 1) ℝ)) ≠ mvPolyDegreeLE 1 d :=
  ⟨fun p hp ↦ by rw [(Submodule.mem_bot ℝ).mp hp, map_zero]; exact Submodule.zero_mem ⊥,
    fun d heq ↦ one_ne_zero (α := Poly 1) <| (Submodule.mem_bot ℝ).mp <|
      heq.symm ▸ mem_mvPolyDegreeLE_iff.mpr (by simp)⟩
private lemma coeff_single_totalDegree_ne_zero {p : Poly 1} (hp : p ≠ 0) :
    p.coeff (Finsupp.single 0 p.totalDegree) ≠ 0 := by
  intro h0; rcases eq_or_lt_of_le (Nat.zero_le p.totalDegree) with hdeg0 | hpos
  · obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hp; have hle : α 0 ≤ p.totalDegree :=
      (fin1_multiDeg α).symm.trans_le (MvPolynomial.le_totalDegree hα)
    have hα0 : α = Finsupp.single 0 p.totalDegree := by rw [fin1_eq_single α]; congr 1; omega
    exact MvPolynomial.mem_support_iff.mp hα (hα0 ▸ h0)
  · have hle : p.totalDegree ≤ p.totalDegree - 1 := Finset.sup_le fun α hα ↦ by
      have h1 : α 0 ≤ p.totalDegree :=
        (fin1_multiDeg α).symm.trans_le (MvPolynomial.le_totalDegree hα)
      have hne : α 0 ≠ p.totalDegree := fun heq ↦
        MvPolynomial.mem_support_iff.mp hα (by rw [fin1_eq_single α, heq]; exact h0)
      have hsum : (α.sum fun _ e ↦ e) = α 0 := fin1_multiDeg α; omega
    omega
private lemma iterPDeriv_single_mem_of_pderiv_invariant {V : PolySub 1}
    (hinv : ∀ p ∈ V, MvPolynomial.pderiv 0 p ∈ V) {p : Poly 1} (hp : p ∈ V) (k : ℕ) :
    iterPDeriv (Finsupp.single 0 k) p ∈ V := by
  rw [iterPDeriv_single]; induction k with | zero => simpa using hp | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]; exact hinv _ ih
/-- Every nonzero $\partial_x$-invariant subspace $V \subseteq \mathbb{R}[x]$ contains $1$. -/
theorem one_mem_of_pderiv_invariant_ne_bot {V : Submodule ℝ (MvPolynomial (Fin 1) ℝ)}
    (hV : V ≠ ⊥) (hinv : ∀ p ∈ V, MvPolynomial.pderiv 0 p ∈ V) :
    (1 : MvPolynomial (Fin 1) ℝ) ∈ V := by
  obtain ⟨p, hpV, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  let m := p.totalDegree; let q := iterPDeriv (Finsupp.single 0 m) p
  have hqV : q ∈ V := iterPDeriv_single_mem_of_pderiv_invariant hinv hpV m
  have hq_deg : q.totalDegree ≤ 0 := by
    dsimp only [q, m]; have := totalDegree_iterPDeriv_le (Finsupp.single 0 p.totalDegree) p
    rw [multiDeg_single] at this; omega
  have hq_eq : q = q.coeff 0 • (1 : Poly 1) := by
    conv_lhs => rw [poly_eq_sum_multiIndexLe hq_deg]
    rw [multiIndexLe_zero, Finset.sum_singleton, ← MvPolynomial.one_def]
  have hch : multiChoose (Finsupp.single (0 : Fin 1) m) (Finsupp.single 0 m) = 1 := by
    rw [multiChoose_def, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      Finsupp.single_eq_same, Nat.choose_self]
  have hq_ne : q.coeff 0 ≠ 0 := by
    rw [coeff_iterPDeriv, zero_add, hch, one_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero _))
      (coeff_single_totalDegree_ne_zero hp0)
  have h1 := V.smul_mem (q.coeff 0)⁻¹ (hq_eq ▸ hqV); rwa [inv_smul_smul₀ hq_ne] at h1
/-- **Indecomposability of $\partial_x$ (Example 125, lines 4994–5006)**. -/
theorem not_disjoint_pderiv_invariant_of_ne_bot
    {V₁ V₂ : Submodule ℝ (MvPolynomial (Fin 1) ℝ)} (hV₁ : V₁ ≠ ⊥) (hV₂ : V₂ ≠ ⊥)
    (hinv₁ : ∀ p ∈ V₁, MvPolynomial.pderiv 0 p ∈ V₁)
    (hinv₂ : ∀ p ∈ V₂, MvPolynomial.pderiv 0 p ∈ V₂) : ¬ Disjoint V₁ V₂ := fun hdisj ↦
  one_ne_zero (α := Poly 1) <| (Submodule.mem_bot ℝ).mp <| hdisj.le_bot
    ⟨one_mem_of_pderiv_invariant_ne_bot hV₁ hinv₁, one_mem_of_pderiv_invariant_ne_bot hV₂ hinv₂⟩
/-- **Repaired Jordan Block Classification (Example 125, Erratum #6)**. -/
theorem finiteDimensional_invariant_pderiv_iff (V : Submodule ℝ (MvPolynomial (Fin 1) ℝ))
    [FiniteDimensional ℝ V] :
    (∀ p ∈ V, MvPolynomial.pderiv 0 p ∈ V) ↔ V = ⊥ ∨ ∃ d : ℕ, V = mvPolyDegreeLE 1 d := by
  refine ⟨fun hinv ↦ ?_, ?_⟩
  · by_cases hbot : V = ⊥; · exact Or.inl hbot
    right; obtain ⟨D, hVD⟩ := bddTotalDegree_of_finiteDimensional V
    let S : Set ℕ := {k | ∃ q ∈ V, q ≠ 0 ∧ q.totalDegree = k}
    obtain ⟨p₀, hp₀V, hp₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hS_bdd : BddAbove S :=
      ⟨D, fun _ ⟨q, hqV, _, hqk⟩ ↦ hqk ▸ mem_mvPolyDegreeLE_iff.mp (hVD hqV)⟩
    let d := sSup S
    have hd_mem : d ∈ S := Nat.sSup_mem ⟨p₀.totalDegree, p₀, hp₀V, hp₀0, rfl⟩ hS_bdd
    obtain ⟨p, hpV, hp0, hpd⟩ := hd_mem
    have hV_le : V ≤ mvPolyDegreeLE 1 d := fun q hqV ↦ mem_mvPolyDegreeLE_iff.mpr <| by
      by_cases hq0 : q = 0
      · simp [hq0]
      · exact le_csSup hS_bdd ⟨q, hqV, hq0, rfl⟩
    have hmono_mem : ∀ j : ℕ, j ≤ d → monomial (Finsupp.single 0 j) (1 : ℝ) ∈ V := by
      intro j; induction j using Nat.strong_induction_on with | ind j ih =>
        intro hjd; let f := iterPDeriv (Finsupp.single 0 (d - j)) p
        have hfV : f ∈ V := iterPDeriv_single_mem_of_pderiv_invariant hinv hpV (d - j)
        have hf_deg : f.totalDegree ≤ j := by
          dsimp only [f]; have := totalDegree_iterPDeriv_le (Finsupp.single 0 (d - j)) p
          rw [hpd, multiDeg_single] at this; omega
        have hf_ne : f.coeff (Finsupp.single 0 j) ≠ 0 := by
          rw [coeff_iterPDeriv, ← Finsupp.single_add, show j + (d - j) = d by omega]
          have hch_pos : 0 < multiChoose (Finsupp.single (0 : Fin 1) d)
              (Finsupp.single 0 (d - j)) := by
            rw [multiChoose_def, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
              Finsupp.single_eq_same, Finsupp.single_eq_same]; exact Nat.choose_pos (Nat.sub_le d j)
          refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hch_pos.ne'
            (multiFactorial_ne_zero _))) ?_
          simpa only [d, ← hpd] using coeff_single_totalDegree_ne_zero hp0
        let γ₀ := Finsupp.single (0 : Fin 1) j
        have hγ₀ : γ₀ ∈ multiIndexLe 1 j := mem_multiIndexLe.mpr (by rw [multiDeg_single])
        have hrest : (∑ γ ∈ (multiIndexLe 1 j).erase γ₀, f.coeff γ • monomial γ (1 : ℝ)) ∈ V :=
          Submodule.sum_mem V fun γ hγ ↦ V.smul_mem _ <| by
            rcases Finset.mem_erase.mp hγ with ⟨hne, hle⟩
            have h1 : γ 0 ≤ j := (fin1_multiDeg γ).symm.trans_le (mem_multiIndexLe.mp hle)
            have h2 : γ 0 ≠ j := fun heq ↦ hne (by rw [fin1_eq_single γ, heq])
            rw [fin1_eq_single γ]; exact ih (γ 0) (by omega) (by omega)
        have hsum : f.coeff γ₀ • monomial γ₀ (1 : ℝ) +
            ∑ γ ∈ (multiIndexLe 1 j).erase γ₀, f.coeff γ • monomial γ (1 : ℝ) = f := by
          rw [Finset.add_sum_erase _ (fun γ ↦ f.coeff γ • monomial γ (1 : ℝ)) hγ₀,
            ← poly_eq_sum_multiIndexLe hf_deg]
        have hsmul := V.smul_mem (f.coeff γ₀)⁻¹ (eq_sub_of_add_eq hsum ▸ V.sub_mem hfV hrest)
        rwa [smul_smul, inv_mul_cancel₀ hf_ne, one_smul] at hsmul
    refine ⟨d, le_antisymm hV_le fun q hq ↦ ?_⟩
    rw [poly_eq_sum_multiIndexLe (mem_mvPolyDegreeLE_iff.mp hq)]
    refine Submodule.sum_mem V fun γ hγ ↦ V.smul_mem _ ?_
    have hγle : γ 0 ≤ d := (fin1_multiDeg γ).symm.trans_le (mem_multiIndexLe.mp hγ)
    rw [fin1_eq_single γ]; exact hmono_mem (γ 0) hγle
  · rintro (rfl | ⟨d, rfl⟩); · exact bot_invariant_pderiv_and_ne_mvPolyDegreeLE.1
    · intro p hp; rw [mem_mvPolyDegreeLE_iff] at hp ⊢; rw [← iterPDeriv_single_one]
      exact ((totalDegree_iterPDeriv_le _ p).trans (Nat.sub_le _ _)).trans hp
/-- **Corollary 4.5 (lines 5012–5035 of `arXiv:2602.10926v1`)**. -/
theorem invariant_iff_forall_fdExp_invariant {n : ℕ}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ fdSet n)
    (V : Submodule ℝ (MvPolynomial (Fin n) ℝ)) :
    (∀ p ∈ V, A p ∈ V) ↔ ∀ (t : ℝ), ∀ p ∈ V, fdExp A hA t p ∈ V := by
  refine ⟨fun hinv t p hp ↦ orbitSubspace_le_of_invariant hp hinv (fdExp_mem_orbitSubspace hA t p),
    fun hexp p hp ↦ ?_⟩
  let W := orbitSubspace A p; have := finiteDimensional_orbitSubspace_of_mem_fdSet hA p
  let m := Module.finrank ℝ W; let e := (Module.finBasis ℝ W).equivFun
  let _ : NormedAlgebra ℚ (FinCLM m) := TauCeti.normedAlgebraRatOfReal
  let S : Submodule ℝ (Fin m → ℝ) := (V.comap W.subtype).map e.toLinearMap
  have hS_closed : IsClosed (S : Set (Fin m → ℝ)) := Submodule.isClosed_of_finiteDimensional S
  let x : W := ⟨p, mem_orbitSubspace_self A p⟩
  have hApW : A p ∈ W := orbitSubspace_invariant A p p x.2
  let M : FinCLM m := (endToFinCLM W) (A.restrict (orbitSubspace_invariant A p))
  let ev := ContinuousLinearMap.apply ℝ (Fin m → ℝ) (e x)
  have hd : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • M) (e x)) (M (e x)) 0 := by
    simpa [ev, Function.comp_def] using
      ev.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_smul_const' (𝕂 := ℝ) M 0)
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
  simp only [zero_add, zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at hslope
  have hmem_slope : ∀ t : ℝ, t⁻¹ • (NormedSpace.exp (t • M) (e x) - e x) ∈ S := fun t ↦ by
    refine S.smul_mem t⁻¹ (S.sub_mem ?_ ⟨x, hp, rfl⟩)
    let y : W := invariantSubspaceExp A W (orbitSubspace_invariant A p) t x
    have hyV : (y : Poly n) ∈ V := by
      rw [← fdExp_eq_invariantSubspaceExp hA W (orbitSubspace_invariant A p) t x.2]
      exact hexp t p hp
    exact ⟨y, hyV, e.apply_symm_apply (NormedSpace.exp (t • M) (e x))⟩
  rcases hS_closed.mem_of_tendsto hslope (Eventually.of_forall hmem_slope) with ⟨z, hzV, hzeq⟩
  have hMval : M (e x) = e ⟨A p, hApW⟩ := by
    change e ((A.restrict (orbitSubspace_invariant A p)) (e.symm (e x))) = _
    rw [e.symm_apply_apply]; rfl
  rw [hMval] at hzeq
  exact (show (z : Poly n) = A p from congrArg Subtype.val (e.injective hzeq)) ▸ hzV
end Section92ExamplesAndInvariance
end Papers.arxiv_2602_10926
end

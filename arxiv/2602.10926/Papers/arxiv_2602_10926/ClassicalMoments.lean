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

public import PaperLib.Analysis.CompletelyMonotone.HausdorffMoment
public import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.StieltjesMoment
public import PaperLib.Probability.Moments.Hamburger
public import PaperLib.Probability.Moments.MultivariateHaviland

import Papers.arxiv_2602_10926.AdaptedSpaces

/-!
# Classical Moment Problems and Multivariate Haviland's Theorem

Formalization of Section 2.3 (classical moment problems, Riesz functionals, Haviland's theorem, and
Švenco's theorem) of Chapter 2 of Philipp J. di Dio, *Linear Operators on Polynomials and
$K$-Positivity Preserver -- A journey from analysis to algebra and back* (`arXiv:2602.10926v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.10926».uniPosCone`, `Papers.«arxiv-2602.10926».IsUniMomentSeq`
* `Papers.«arxiv-2602.10926».polyRieszFunctional`, `Papers.«arxiv-2602.10926».mvRieszFunctional`,
  `Papers.«arxiv-2602.10926».mvRieszFunctionalComplex`
* `Papers.«arxiv-2602.10926».IsMvMomentSeq`,
  `Papers.«arxiv-2602.10926».isMvMomentSeq_iff_exists_monomial_measure`,
  `Papers.«arxiv-2602.10926».haviland_iff`,
  `Papers.«arxiv-2602.10926».exists_isMvMomentMeasure_of_nonneg_via_adaptedSpace`
* `Papers.«arxiv-2602.10926».isUniMomentSeq_iff_momentLinearMap_nonneg`,
  `Papers.«arxiv-2602.10926».stieltjes_moment_iff`,
  `Papers.«arxiv-2602.10926».isUniMomentSeq_Ici_iff_hankel`,
  `Papers.«arxiv-2602.10926».hamburger_moment_iff`,
  `Papers.«arxiv-2602.10926».isUniMomentSeq_univ_iff_isHamburgerMomentSeq`,
  `Papers.«arxiv-2602.10926».hausdorff_moment_iff`,
  `Papers.«arxiv-2602.10926».isUniMomentSeq_Icc_iff_representsHausdorffMoment`,
  `Papers.«arxiv-2602.10926».svenco_moment_iff`

## Source correspondence

* `2026-02-10_MomenteOperators.tex` (`arXiv:2602.10926v1`,
  Ch. 2, §2.3, lines 1053–1202 and 1326–1360):
  Stieltjes' Theorem 22, Hamburger's Theorem 23, Hausdorff's Theorem 24,
  Eq. (4), Haviland's Theorem 25, Švenco's Theorem (L1329).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_10926

open Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal

section RieszFunctionals

/-- The positivity cone $\mathrm{Pos}(K) := \{p \in \mathbb{R}[X] \mid \forall x \in K,\,
p(x) \ge 0\}$ of univariate real polynomials nonnegative on $K \subseteq \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def uniPosCone (K : Set ℝ) : Set ℝ[X] := {p | ∀ x ∈ K, 0 ≤ p.eval x}

theorem uniPosCone_def (K : Set ℝ) : uniPosCone K = {p | ∀ x ∈ K, 0 ≤ p.eval x} := by rfl

@[simp, grind =]
theorem mem_uniPosCone_iff {K : Set ℝ} {p : ℝ[X]} :
    p ∈ uniPosCone K ↔ ∀ x ∈ K, 0 ≤ p.eval x := by exact Iff.rfl

/-- Scalar-polymorphic multivariate Riesz linear functional
$L_s : \mathbb{K}[X_1, \dots, X_n] \to \mathbb{K}$ sending $X^\alpha$ to $s_\alpha$. -/
@[nolint defsWithUnderscore]
noncomputable def polyRieszFunctional {n : ℕ} (𝕜 : Type*) [CommSemiring 𝕜]
    (s : (Fin n →₀ ℕ) → 𝕜) : MvPolynomial (Fin n) 𝕜 →ₗ[𝕜] 𝕜 where
  toFun p := ∑ α ∈ p.support, p.coeff α * s α
  map_add' p q := by
    classical
    have hsub : ∀ r : MvPolynomial (Fin n) 𝕜, r.support ⊆ p.support ∪ q.support →
        ∑ α ∈ r.support, r.coeff α * s α = ∑ α ∈ p.support ∪ q.support, r.coeff α * s α :=
      fun r hr ↦ Finset.sum_subset hr fun α _ hα ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]
    rw [hsub p Finset.subset_union_left, hsub q Finset.subset_union_right,
      hsub (p + q) MvPolynomial.support_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [show (p + q).coeff α = p.coeff α + q.coeff α from
        (MvPolynomial.lcoeff 𝕜 α).map_add p q, add_mul]
  map_smul' c p := by
    classical
    rw [Finset.sum_subset MvPolynomial.support_smul fun α _ hα ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul],
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [show (c • p).coeff α = c * p.coeff α from
        (MvPolynomial.lcoeff 𝕜 α).map_smul c p, mul_assoc]

theorem polyRieszFunctional_def {n : ℕ} (𝕜 : Type*) [CommSemiring 𝕜]
    (s : (Fin n →₀ ℕ) → 𝕜) (p : MvPolynomial (Fin n) 𝕜) :
    polyRieszFunctional 𝕜 s p = ∑ α ∈ p.support, p.coeff α * s α := by rfl

@[simp, grind =]
theorem polyRieszFunctional_monomial {n : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    (s : (Fin n →₀ ℕ) → 𝕜) (α : Fin n →₀ ℕ) (c : 𝕜) :
    polyRieszFunctional 𝕜 s (MvPolynomial.monomial α c) = c * s α := by
  classical
  by_cases hc : c = 0 <;> simp [polyRieszFunctional_def, MvPolynomial.support_monomial, hc]

private lemma prod_X_pow_eq_monomial_one {n : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    (α : Fin n →₀ ℕ) :
    (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) 𝕜) ^ α i) =
      MvPolynomial.monomial α 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ (fun j e ↦ MvPolynomial.X j ^ e) (fun _ ↦ pow_zero _)]

@[simp]
theorem polyRieszFunctional_X_pow_prod {n : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    (s : (Fin n →₀ ℕ) → 𝕜) (α : Fin n →₀ ℕ) :
    polyRieszFunctional 𝕜 s
        (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) 𝕜) ^ α i) = s α := by
  rw [prod_X_pow_eq_monomial_one, polyRieszFunctional_monomial, one_mul]

/-- For fixed $p$, evaluating `polyRieszFunctional 𝕜 s p` is continuous in the product topology on
`(Fin n →₀ ℕ) → 𝕜`. -/
@[fun_prop]
theorem continuous_polyRieszFunctional_eval {n : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] [ContinuousMul 𝕜] (p : MvPolynomial (Fin n) 𝕜) :
    Continuous (fun s : (Fin n →₀ ℕ) → 𝕜 ↦ polyRieszFunctional 𝕜 s p) := by
  simp_rw [polyRieszFunctional_def]
  exact continuous_finsetSum p.support fun α _ ↦ continuous_const.mul (continuous_apply α)

/-- Canonical real multivariate Riesz linear functional
$L_s : \mathbb{R}[X_1, \dots, X_n] \to \mathbb{R}$ sending $X^\alpha$ to $s_\alpha$. -/
@[nolint defsWithUnderscore]
noncomputable def mvRieszFunctional {n : ℕ} (s : (Fin n →₀ ℕ) → ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
  polyRieszFunctional ℝ s

theorem mvRieszFunctional_def {n : ℕ} (s : (Fin n →₀ ℕ) → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    mvRieszFunctional s p = ∑ α ∈ p.support, p.coeff α * s α := by rfl

theorem mvRieszFunctional_eq_polyRieszFunctional {n : ℕ} (s : (Fin n →₀ ℕ) → ℝ) :
    mvRieszFunctional s = polyRieszFunctional ℝ s := by rfl

@[simp, grind =]
theorem mvRieszFunctional_monomial {n : ℕ} (s : (Fin n →₀ ℕ) → ℝ) (α : Fin n →₀ ℕ) (c : ℝ) :
    mvRieszFunctional s (MvPolynomial.monomial α c) = c * s α :=
  polyRieszFunctional_monomial s α c

@[simp]
theorem mvRieszFunctional_X_pow_prod {n : ℕ} (s : (Fin n →₀ ℕ) → ℝ) (α : Fin n →₀ ℕ) :
    mvRieszFunctional s (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ α i) =
      s α :=
  polyRieszFunctional_X_pow_prod s α

/-- For fixed $p$, `s ↦ mvRieszFunctional s p` is continuous in `(Fin n →₀ ℕ) → ℝ`. -/
@[fun_prop]
theorem continuous_mvRieszFunctional_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun s : (Fin n →₀ ℕ) → ℝ ↦ mvRieszFunctional s p) :=
  continuous_polyRieszFunctional_eval p

/-- Complex multivariate Riesz linear functional
$L_s : \mathbb{C}[X_1, \dots, X_n] \to \mathbb{C}$ sending $X^\alpha$ to $s_\alpha$. -/
@[nolint defsWithUnderscore]
noncomputable def mvRieszFunctionalComplex {n : ℕ} (s : (Fin n →₀ ℕ) → ℂ) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ :=
  polyRieszFunctional ℂ s

theorem mvRieszFunctionalComplex_def {n : ℕ} (s : (Fin n →₀ ℕ) → ℂ)
    (p : MvPolynomial (Fin n) ℂ) :
    mvRieszFunctionalComplex s p = ∑ α ∈ p.support, p.coeff α * s α := by rfl

theorem mvRieszFunctionalComplex_eq_polyRieszFunctional {n : ℕ} (s : (Fin n →₀ ℕ) → ℂ) :
    mvRieszFunctionalComplex s = polyRieszFunctional ℂ s := by rfl

@[simp, grind =]
theorem mvRieszFunctionalComplex_monomial {n : ℕ} (s : (Fin n →₀ ℕ) → ℂ) (α : Fin n →₀ ℕ)
    (c : ℂ) :
    mvRieszFunctionalComplex s (MvPolynomial.monomial α c) = c * s α :=
  polyRieszFunctional_monomial s α c

@[simp]
theorem mvRieszFunctionalComplex_X_pow_prod {n : ℕ} (s : (Fin n →₀ ℕ) → ℂ) (α : Fin n →₀ ℕ) :
    mvRieszFunctionalComplex s
        (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ α i) = s α :=
  polyRieszFunctional_X_pow_prod s α

/-- For fixed $p$, `s ↦ mvRieszFunctionalComplex s p` is continuous in `(Fin n →₀ ℕ) → ℂ`. -/
@[fun_prop]
theorem continuous_mvRieszFunctionalComplex_eval {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Continuous (fun s : (Fin n →₀ ℕ) → ℂ ↦ mvRieszFunctionalComplex s p) :=
  continuous_polyRieszFunctional_eval p

end RieszFunctionals

section MultivariateHaviland

/-- A real sequence $s : (\mathrm{Fin}\,n \to_0 \mathbb{N}) \to \mathbb{R}$ is a *$K$-moment
sequence* on $K \subseteq \mathbb{R}^n$ if its Riesz functional `mvRieszFunctional s` admits a
$K$-representing moment measure. -/
@[expose, nolint defsWithUnderscore]
def IsMvMomentSeq {n : ℕ} (K : Set (Fin n → ℝ)) (s : (Fin n →₀ ℕ) → ℝ) : Prop :=
  ∃ μ : Measure (Fin n → ℝ), ProbabilityTheory.IsMvMomentMeasure (mvRieszFunctional s) K μ

theorem isMvMomentSeq_def {n : ℕ} (K : Set (Fin n → ℝ)) (s : (Fin n →₀ ℕ) → ℝ) :
    IsMvMomentSeq K s =
      (∃ μ : Measure (Fin n → ℝ),
        ProbabilityTheory.IsMvMomentMeasure (mvRieszFunctional s) K μ) := by rfl

@[simp, grind =]
theorem isMvMomentSeq_iff {n : ℕ} {K : Set (Fin n → ℝ)} {s : (Fin n →₀ ℕ) → ℝ} :
    IsMvMomentSeq K s ↔
      ∃ μ : Measure (Fin n → ℝ),
        ProbabilityTheory.IsMvMomentMeasure (mvRieszFunctional s) K μ := by exact Iff.rfl

private lemma integral_mvPoly_eq_mvRieszFunctional {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {s : (Fin n →₀ ℕ) → ℝ}
    (hmom : ∀ α : Fin n →₀ ℕ, Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i) μ ∧
      ∫ x : Fin n → ℝ, ∏ i : Fin n, x i ^ α i ∂μ = s α)
    (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) μ ∧
      ∫ x : Fin n → ℝ, MvPolynomial.eval x p ∂μ = mvRieszFunctional s p := by
  have hsum : (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) =
      fun x : Fin n → ℝ ↦ ∑ α ∈ p.support, p.coeff α * ∏ i : Fin n, x i ^ α i :=
    funext fun x ↦ by rw [MvPolynomial.eval_eq']
  have hint_sum : ∫ x : Fin n → ℝ, ∑ α ∈ p.support, p.coeff α * ∏ i : Fin n, x i ^ α i ∂μ =
      ∑ α ∈ p.support, ∫ x : Fin n → ℝ, p.coeff α * ∏ i : Fin n, x i ^ α i ∂μ :=
    integral_finsetSum p.support fun α _ ↦ (hmom α).1.const_mul (p.coeff α)
  refine ⟨hsum ▸ integrable_finsetSum p.support fun α _ ↦ (hmom α).1.const_mul (p.coeff α), ?_⟩
  rw [hsum, hint_sum, mvRieszFunctional_def]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [integral_const_mul, (hmom α).2]

/-- Characterization of `IsMvMomentSeq K s` directly in terms of monomial moment integrals against
a regular finite Borel measure vanishing outside $K$. -/
theorem isMvMomentSeq_iff_exists_monomial_measure {n : ℕ} (K : Set (Fin n → ℝ))
    (s : (Fin n →₀ ℕ) → ℝ) :
    IsMvMomentSeq K s ↔
      ∃ μ : Measure (Fin n → ℝ), μ.Regular ∧ IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧
        ∀ α : Fin n →₀ ℕ, Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i) μ ∧
          ∫ x : Fin n → ℝ, ∏ i : Fin n, x i ^ α i ∂μ = s α := by
  refine ⟨fun ⟨μ, hμ⟩ ↦ ?_, fun ⟨μ, hreg, hfin, hKc, hmom⟩ ↦ ?_⟩
  · obtain ⟨hreg, _, hfin, hKc, hrep⟩ := (ProbabilityTheory.isMvMomentMeasure_iff _ K μ).mp hμ
    refine ⟨μ, hreg, hfin, hKc, fun α ↦ ?_⟩
    let pα : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, (MvPolynomial.X i) ^ (α i)
    obtain ⟨hint, heq⟩ := hrep pα
    rw [show (fun x : Fin n → ℝ ↦ MvPolynomial.eval x pα) =
        fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i from funext fun x ↦ by simp [pα]] at hint heq
    exact ⟨hint, heq.symm.trans (mvRieszFunctional_X_pow_prod s α)⟩
  · refine ⟨μ, (ProbabilityTheory.isMvMomentMeasure_iff _ K μ).mpr
      ⟨hreg, inferInstance, hfin, hKc, fun p ↦ ?_⟩⟩
    have h := integral_mvPoly_eq_mvRieszFunctional hmom p
    exact ⟨h.1, h.2.symm⟩

/-- **Haviland's Theorem**: for any $n \in \mathbb{N}$, closed $K \subseteq \mathbb{R}^n$, and
real sequence $s = (s_\alpha)_{\alpha \in \mathbb{N}_0^n}$, $s$ is a $K$-moment sequence if and
only if $L_s(p) \ge 0$ for all $p \in \mathrm{Pos}(K)$. -/
theorem haviland_iff {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsClosed K)
    (s : (Fin n →₀ ℕ) → ℝ) :
    IsMvMomentSeq K s ↔ ∀ p ∈ MvPolynomial.posCone K, 0 ≤ mvRieszFunctional s p :=
  ProbabilityTheory.exists_isMvMomentMeasure_iff hK (mvRieszFunctional s)

/-- Derivation of a $K$-representing moment measure from `MvPolynomial.posCone K`-positivity via
Choquet's Basic Representation Theorem (`basicRepresentation_iff`) on the adapted space
`evalSubmodule K`. -/
theorem exists_isMvMomentMeasure_of_nonneg_via_adaptedSpace {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsClosed K) {s : (Fin n →₀ ℕ) → ℝ}
    (hpos : ∀ p ∈ MvPolynomial.posCone K, 0 ≤ mvRieszFunctional s p) :
    IsMvMomentSeq K s := by
  rw [isMvMomentSeq_iff_exists_monomial_measure]
  have : LocallyCompactSpace K := hK.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let f_map := evalContinuousMap K
  let Ls := mvRieszFunctional s
  have hker : LinearMap.ker f_map ≤ LinearMap.ker Ls := fun p hp ↦ by
    rw [LinearMap.mem_ker] at hp ⊢
    have h0 : ∀ x ∈ K, MvPolynomial.eval x p = 0 := fun x hx ↦
      congrArg (fun f : C(K, ℝ) ↦ f ⟨x, hx⟩) hp
    have hp1 := hpos p (MvPolynomial.mem_posCone_iff.mpr fun x hx ↦ (h0 x hx).ge)
    have hp2 := hpos (-p) (MvPolynomial.mem_posCone_iff.mpr fun x hx ↦ by simp [h0 x hx])
    rw [map_neg] at hp2; linarith
  let L_range : LinearMap.range f_map →ₗ[ℝ] ℝ :=
    ((LinearMap.ker f_map).liftQ Ls hker).comp f_map.quotKerEquivRange.symm.toLinearMap
  let L : evalSubmodule K →ₗ[ℝ] ℝ :=
    L_range.comp (LinearEquiv.ofEq _ _ (evalSubmodule_def K)).toLinearMap
  have hL_apply : ∀ p : MvPolynomial (Fin n) ℝ,
      L ⟨f_map p, mem_evalSubmodule_iff.mpr ⟨p, rfl⟩⟩ = Ls p := fun p ↦ by
    have h1 : (LinearEquiv.ofEq _ _ (evalSubmodule_def K))
        ⟨f_map p, mem_evalSubmodule_iff.mpr ⟨p, rfl⟩⟩ =
        ⟨f_map p, LinearMap.mem_range_self _ p⟩ := Subtype.ext rfl
    have hq : f_map.quotKerEquivRange.symm ⟨f_map p, LinearMap.mem_range_self _ p⟩ =
        Submodule.Quotient.mk p :=
      f_map.quotKerEquivRange.injective (by simp)
    simp only [L, L_range, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h1, hq,
      Submodule.liftQ_apply]
  have : IsAdaptedSpace (evalSubmodule K) := isAdaptedSpace_evalSubmodule hK
  obtain ⟨μK, _, hrep⟩ := (basicRepresentation_iff (evalSubmodule K) L).mp
    (by rintro ⟨_, p, rfl⟩ hp; rw [hL_apply p]
        exact hpos p (MvPolynomial.mem_posCone_iff.mpr fun x hx ↦ hp ⟨x, hx⟩))
  let μ : Measure (Fin n → ℝ) := μK.map Subtype.val
  have hμK_fin : IsFiniteMeasure μK := ⟨by
    have hlt := (hrep ⟨f_map 1, mem_evalSubmodule_iff.mpr ⟨1, rfl⟩⟩).1.2
    rw [hasFiniteIntegral_iff_eNorm] at hlt; simpa [f_map] using hlt⟩
  refine ⟨μ, inferInstance, Measure.isFiniteMeasure_map μK Subtype.val,
    by rw [Measure.map_apply continuous_subtype_val.measurable hK.isOpen_compl.measurableSet]; simp,
    fun α ↦ ?_⟩
  let pα : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, (MvPolynomial.X i) ^ (α i)
  have hrep_α := hrep ⟨f_map pα, mem_evalSubmodule_iff.mpr ⟨pα, rfl⟩⟩
  have heval_α : (⇑(f_map pα)) = (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i) ∘ Subtype.val :=
    funext fun x ↦ by simp [f_map, pα]
  refine ⟨(hK.isClosedEmbedding_subtypeVal.measurableEmbedding.integrable_map_iff
    (g := fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i)).mpr (heval_α ▸ hrep_α.1), ?_⟩
  rw [integral_map continuous_subtype_val.aemeasurable
    (by fun_prop : Continuous fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i).aestronglyMeasurable]
  have hLs_α : Ls pα = s α := mvRieszFunctional_X_pow_prod s α
  have heq := hrep_α.2; rw [hL_apply, hLs_α] at heq
  simpa [f_map, evalContinuousMap_apply, pα] using heq.symm

end MultivariateHaviland

section UnivariateMomentProblems

/-- A real sequence $s : \mathbb{N} \to \mathbb{R}$ is a univariate *$K$-moment sequence* for
$K \subseteq \mathbb{R}$ if there exists a regular finite Borel measure $\mu$ on $\mathbb{R}$
supported on $K$ ($\mu(K^c) = 0$) whose $n$-th moment equals $s_n$ for every $n \in \mathbb{N}$. -/
@[expose, nolint defsWithUnderscore] def IsUniMomentSeq (K : Set ℝ) (s : ℕ → ℝ) : Prop :=
  ∃ μ : Measure ℝ, μ.Regular ∧ IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧
    ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ ∧ ∫ x : ℝ, x ^ n ∂μ = s n

theorem isUniMomentSeq_def (K : Set ℝ) (s : ℕ → ℝ) :
    IsUniMomentSeq K s =
      (∃ μ : Measure ℝ, μ.Regular ∧ IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧
        ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ ∧ ∫ x : ℝ, x ^ n ∂μ = s n) := by rfl

@[simp, grind =]
theorem isUniMomentSeq_iff (K : Set ℝ) (s : ℕ → ℝ) :
    IsUniMomentSeq K s ↔
      ∃ μ : Measure ℝ, μ.Regular ∧ IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧
        ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ ∧ ∫ x : ℝ, x ^ n ∂μ = s n := by exact Iff.rfl

/-- Regularity and finiteness of a univariate representing measure follow automatically from
integrability of $x^0 = 1$. -/
theorem isUniMomentSeq_iff_exists_measure (K : Set ℝ) (s : ℕ → ℝ) :
    IsUniMomentSeq K s ↔
      ∃ μ : Measure ℝ, μ Kᶜ = 0 ∧
        ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ ∧ ∫ x : ℝ, x ^ n ∂μ = s n := by
  refine ⟨fun ⟨μ, _, _, hKc, hmom⟩ ↦ ⟨μ, hKc, hmom⟩, fun ⟨μ, hKc, hmom⟩ ↦ ?_⟩
  have hfin : IsFiniteMeasure μ := ⟨by
    have hlt := (by simpa using (hmom 0).1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ).2
    rw [hasFiniteIntegral_iff_eNorm] at hlt; simpa using hlt⟩
  exact ⟨μ, inferInstance, hfin, hKc, hmom⟩

/-- Univariate Haviland theorem: for any closed $K \subseteq \mathbb{R}$, a sequence
$s : \mathbb{N} \to \mathbb{R}$ is a $K$-moment sequence if and only if `momentLinearMap s p ≥ 0`
for all $p \in \mathrm{Pos}(K)$, derived from `haviland_iff` at dimension $1$. -/
theorem isUniMomentSeq_iff_momentLinearMap_nonneg {K : Set ℝ} (hK : IsClosed K) (s : ℕ → ℝ) :
    IsUniMomentSeq K s ↔ ∀ p ∈ uniPosCone K, 0 ≤ momentLinearMap s p := by
  let K₁ : Set (Fin 1 → ℝ) := (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' K
  let s₁ : (Fin 1 →₀ ℕ) → ℝ := fun α ↦ s (α 0)
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hseq : IsUniMomentSeq K s ↔ IsMvMomentSeq K₁ s₁ := by
    rw [isMvMomentSeq_iff_exists_monomial_measure]
    refine ⟨fun ⟨μ, _, _, hKc, hmom⟩ ↦ ⟨μ.map e.symm, inferInstance,
        Measure.isFiniteMeasure_map μ e.symm, ?_, fun α ↦ ?_⟩,
      fun ⟨ν, _, _, hKc, hmom⟩ ↦ ⟨ν.map e, inferInstance,
        Measure.isFiniteMeasure_map ν e, ?_, fun m ↦ ?_⟩⟩
    · rw [Measure.map_apply e.symm.measurable
        (hK.preimage (continuous_apply 0)).isOpen_compl.measurableSet]
      rwa [show e.symm ⁻¹' K₁ᶜ = Kᶜ from by ext x; simp [K₁, e]]
    · have hcomp : (fun x : Fin 1 → ℝ ↦ ∏ i : Fin 1, x i ^ α i) ∘ e.symm =
          fun y : ℝ ↦ y ^ α 0 := by ext y; simp [e]
      refine ⟨e.symm.measurableEmbedding.integrable_map_iff.mpr (hcomp ▸ (hmom (α 0)).1), ?_⟩
      rw [integral_map e.symm.measurable.aemeasurable
        (by fun_prop : Continuous fun x : Fin 1 → ℝ ↦ ∏ i : Fin 1, x i ^ α i).aestronglyMeasurable]
      simp only [Fin.prod_univ_one]
      simpa [e, s₁] using (hmom (α 0)).2
    · rw [Measure.map_apply e.measurable hK.isOpen_compl.measurableSet]
      rwa [show e ⁻¹' Kᶜ = K₁ᶜ from by ext x; simp [K₁, e]]
    · let αm : Fin 1 →₀ ℕ := Finsupp.single 0 m
      have hcomp : (fun y : ℝ ↦ y ^ m) ∘ e =
          fun x : Fin 1 → ℝ ↦ ∏ i : Fin 1, x i ^ αm i := by ext x; simp [e, αm]
      refine ⟨e.measurableEmbedding.integrable_map_iff.mpr (hcomp ▸ (hmom αm).1), ?_⟩
      rw [integral_map e.measurable.aemeasurable (continuous_pow m).aestronglyMeasurable]
      simpa [e, αm, s₁] using (hmom αm).2
  let φ : ℝ[X] →ₐ[ℝ] MvPolynomial (Fin 1) ℝ := aeval (MvPolynomial.X 0)
  let ψ : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] ℝ[X] := MvPolynomial.aeval (fun _ : Fin 1 ↦ X)
  have hLφ : ∀ p : ℝ[X], mvRieszFunctional s₁ (φ p) = momentLinearMap s p := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial m a =>
      simp only [φ, ← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
      have hXpow : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ m =
          MvPolynomial.monomial (Finsupp.single 0 m) 1 := by
        rw [← prod_X_pow_eq_monomial_one, Fin.prod_univ_one, Finsupp.single_eq_same]
      rw [hXpow, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one,
        mvRieszFunctional_monomial, ← smul_eq_C_mul, map_smul, momentLinearMap_X_pow,
        smul_eq_mul]
      simp [s₁]
  have hLψ : ∀ p : MvPolynomial (Fin 1) ℝ,
      momentLinearMap s (ψ p) = mvRieszFunctional s₁ p := fun p ↦ by
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial α a =>
      have hψ_mon : ψ (MvPolynomial.monomial α a) = C a * X ^ (α 0) := by
        rw [MvPolynomial.aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _
          (fun _ e ↦ X ^ e) (fun _ ↦ pow_zero _), Fin.prod_univ_one]
      rw [hψ_mon, ← smul_eq_C_mul, map_smul, momentLinearMap_X_pow, mvRieszFunctional_monomial,
        smul_eq_mul]
  have heval_φ : ∀ (x : Fin 1 → ℝ) (p : ℝ[X]), MvPolynomial.eval x (φ p) = p.eval (x 0) :=
    fun x p ↦ by induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, eval_add, hp, hq]
    | monomial m a => simp [φ, ← C_mul_X_pow_eq_monomial]
  have heval_ψ : ∀ (u : ℝ) (p : MvPolynomial (Fin 1) ℝ),
      (ψ p).eval u = MvPolynomial.eval (fun _ ↦ u) p := fun u p ↦ by
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, eval_add, hp, hq]
    | monomial α a =>
      rw [MvPolynomial.aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _
        (fun _ e ↦ X ^ e) (fun _ ↦ pow_zero _), Fin.prod_univ_one, eval_mul, eval_C,
        eval_pow, eval_X, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ (fun _ e ↦ u ^ e)
        (fun _ ↦ pow_zero _), Fin.prod_univ_one]
  rw [hseq, haviland_iff (hK.preimage (continuous_apply 0)) s₁]
  exact ⟨fun h p hp ↦ hLφ p ▸ h (φ p) fun x hx ↦ (heval_φ x p).symm ▸ hp (x 0) hx,
    fun h p hp ↦ hLψ p ▸ h (ψ p) fun u hu ↦ (heval_ψ u p).symm ▸ hp (fun _ ↦ u) hu⟩

/-- **Stieltjes's Theorem**: $s$ is a $[0, \infty)$-moment sequence if and only if
$L_s(p) \ge 0$ for every polynomial $p \in \mathrm{Pos}([0, \infty))$. -/
theorem stieltjes_moment_iff (s : ℕ → ℝ) :
    IsUniMomentSeq (Set.Ici 0) s ↔ ∀ p ∈ uniPosCone (Set.Ici 0), 0 ≤ momentLinearMap s p :=
  isUniMomentSeq_iff_momentLinearMap_nonneg isClosed_Ici s

/-- Equivalence between `IsUniMomentSeq (Set.Ici 0) s` and Hankel positive semidefiniteness of
$(s_m)$ and $(s_{m+1})$. -/
theorem isUniMomentSeq_Ici_iff_hankel (s : ℕ → ℝ) :
    IsUniMomentSeq (Set.Ici 0) s ↔
      (∀ (N : ℕ) (c : Fin N → ℝ), 0 ≤ ∑ j : Fin N, ∑ k : Fin N, s (j + k) * c j * c k) ∧
        ∀ (N : ℕ) (c : Fin N → ℝ), 0 ≤ ∑ j : Fin N, ∑ k : Fin N, s (j + k + 1) * c j * c k := by
  have hmul : ∀ (k N : ℕ) (c : Fin N → ℝ), momentLinearMap s (X ^ k *
        (∑ j : Fin N, C (c j) * X ^ (j : ℕ)) ^ 2) =
      ∑ j : Fin N, ∑ m : Fin N, s ((j : ℕ) + (m : ℕ) + k) * c j * c m := fun k N c ↦ by
    have hexp : X ^ k * (∑ j : Fin N, C (c j) * X ^ (j : ℕ)) ^ 2 =
        ∑ j : Fin N, ∑ m : Fin N, C (c j * c m) * X ^ ((j : ℕ) + (m : ℕ) + k) := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [C.map_mul, pow_add, pow_add]; ring
    rw [hexp, map_sum]; simp_rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ by
      rw [← smul_eq_C_mul, map_smul, momentLinearMap_X_pow, smul_eq_mul]; ring
  rw [stieltjes_moment_iff]
  refine ⟨fun hpos ↦ ⟨fun N c ↦ ?_, fun N c ↦ ?_⟩, fun ⟨h0, h1⟩ p hp ↦
      momentLinearMap_nonneg_of_eval_nonneg h0 h1 fun u hu ↦ mem_uniPosCone_iff.mp hp u hu⟩
  · exact (hmul 0 N c).symm ▸ hpos _ fun x _ ↦ by simp [sq_nonneg]
  · refine (hmul 1 N c).symm ▸ hpos _ fun x hx ↦ ?_
    simp only [pow_one, eval_mul, eval_X, eval_pow]
    exact mul_nonneg hx (sq_nonneg _)

/-- **Hamburger's Theorem**: $s$ is an $\mathbb{R}$-moment sequence if and only if $L_s(p) \ge 0$
for every polynomial $p \in \mathrm{Pos}(\mathbb{R})$. -/
theorem hamburger_moment_iff (s : ℕ → ℝ) :
    IsUniMomentSeq Set.univ s ↔ ∀ p ∈ uniPosCone Set.univ, 0 ≤ momentLinearMap s p :=
  isUniMomentSeq_iff_momentLinearMap_nonneg isClosed_univ s

/-- Bridge between `IsUniMomentSeq Set.univ s` and `MeasureTheory.IsHamburgerMomentSeq s`. -/
theorem isUniMomentSeq_univ_iff_isHamburgerMomentSeq (s : ℕ → ℝ) :
    IsUniMomentSeq Set.univ s ↔ IsHamburgerMomentSeq s := by
  rw [isUniMomentSeq_iff_exists_measure, isHamburgerMomentSeq_iff]
  refine ⟨fun ⟨μ, _, hmom⟩ ↦ ?_,
    fun ⟨μ, hμ⟩ ↦ ⟨μ, by simp, (representsHamburgerMoment_iff.mp hμ).2⟩⟩
  have hfin : IsFiniteMeasure μ := ⟨by
    have hlt := (by simpa using (hmom 0).1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ).2
    rw [hasFiniteIntegral_iff_eNorm] at hlt; simpa using hlt⟩
  exact ⟨μ, representsHamburgerMoment_iff.mpr ⟨hfin, hmom⟩⟩

/-- **Hausdorff's Theorem**: $s$ is a $[0, 1]$-moment sequence if and only if $L_s(p) \ge 0$ for
every polynomial $p \in \mathrm{Pos}([0, 1])$. -/
theorem hausdorff_moment_iff (s : ℕ → ℝ) :
    IsUniMomentSeq (Set.Icc 0 1) s ↔
      ∀ p ∈ uniPosCone (Set.Icc 0 1), 0 ≤ momentLinearMap s p :=
  isUniMomentSeq_iff_momentLinearMap_nonneg isClosed_Icc s

/-- Bridge between `IsUniMomentSeq (Set.Icc 0 1) s` and `TauCeti.RepresentsHausdorffMoment`. -/
theorem isUniMomentSeq_Icc_iff_representsHausdorffMoment (s : ℕ → ℝ) :
    IsUniMomentSeq (Set.Icc 0 1) s ↔
      ∃ μ : Measure unitInterval, TauCeti.RepresentsHausdorffMoment μ s := by
  rw [isUniMomentSeq_iff_exists_measure]
  refine ⟨fun ⟨μ, hKc, hmom⟩ ↦ ?_, fun ⟨μ, hμ⟩ ↦ ?_⟩
  · have hfin : IsFiniteMeasure μ := ⟨by
      have hlt := (by simpa using (hmom 0).1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ).2
      rw [hasFiniteIntegral_iff_eNorm] at hlt; simpa using hlt⟩
    let ν : Measure unitInterval := μ.comap Subtype.val
    have hme := unitInterval.measurableEmbedding_coe
    have hmap : ν.map Subtype.val = μ := by
      rw [hme.map_comap]; refine Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ?_)
      rwa [show {a : ℝ | a ∉ Set.range (Subtype.val : unitInterval → ℝ)} = (Set.Icc 0 1)ᶜ by
        ext x; simp]
    refine ⟨ν, TauCeti.representsHausdorffMoment_iff.mpr
      ⟨⟨by rw [hme.comap_apply, Set.image_univ]; exact measure_lt_top μ _⟩, fun n ↦ ?_⟩⟩
    have hint : ∫ x : ℝ, x ^ n ∂(ν.map Subtype.val) = ∫ x : unitInterval, (x : ℝ) ^ n ∂ν :=
      integral_map continuous_subtype_val.aemeasurable (continuous_pow n).aestronglyMeasurable
    rw [← hint, hmap]; exact (hmom n).2
  · have : IsFiniteMeasure μ := (TauCeti.representsHausdorffMoment_iff.mp hμ).1
    refine ⟨μ.map Subtype.val, ?_, fun n ↦
      ⟨(unitInterval.measurableEmbedding_coe.integrable_map_iff (g := fun x : ℝ ↦ x ^ n)).mpr
        ((continuous_subtype_val.pow n).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)), ?_⟩⟩
    · rw [Measure.map_apply continuous_subtype_val.measurable
        isClosed_Icc.isOpen_compl.measurableSet]
      simp [show (Subtype.val : unitInterval → ℝ) ⁻¹' (Set.Icc 0 1)ᶜ = ∅ by ext x; simp]
    · rw [integral_map (f := fun x : ℝ ↦ x ^ n) continuous_subtype_val.aemeasurable
        (continuous_pow n).aestronglyMeasurable]
      exact (TauCeti.representsHausdorffMoment_iff.mp hμ).2 n

/-- **Švenco's Theorem**: $s$ is a $((-\infty, 0] \cup [1, \infty))$-moment sequence if and only if
$L_s(p) \ge 0$ for every polynomial $p \in \mathrm{Pos}((-\infty, 0] \cup [1, \infty))$. -/
theorem svenco_moment_iff (s : ℕ → ℝ) :
    IsUniMomentSeq (Set.Iic 0 ∪ Set.Ici 1) s ↔
      ∀ p ∈ uniPosCone (Set.Iic 0 ∪ Set.Ici 1), 0 ≤ momentLinearMap s p :=
  isUniMomentSeq_iff_momentLinearMap_nonneg (isClosed_Iic.union isClosed_Ici) s

end UnivariateMomentProblems

end Papers.arxiv_2602_10926

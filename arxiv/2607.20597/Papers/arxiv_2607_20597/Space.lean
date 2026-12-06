module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Jelonek, "On mappings with
   Jacobian one", arXiv:2607.20597v2, https://arxiv.org/abs/2607.20597. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.AlgebraicGeometry.Variety.SpecialLinearZariski
public import PaperLib.RingTheory.Jacobian.PolyMap
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import PaperLib.AlgebraicGeometry.Variety.ComplexAnalyticClosure
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Ambient Space of Bounded-Degree Complex Polynomial Maps and Jacobian Varieties

This module constructs the finite-dimensional complex affine space `OmegaSpace n d` (`Ω(n, d)`) of
polynomial mappings `ℂⁿ → ℂⁿ` of total degree at most `d`, together with its coordinate polynomial
representations for formal Jacobian determinants and map compositions, the Jacobian-one affine
variety `XVar n d` (`X(n, d)`), the polynomial automorphism locus `AVar n d` (`A(n, d)`),
translation invariance, and right-composition with linear maps.

## Main declarations

- `Papers.arxiv_2607_20597.BoundedMonomial`, `Papers.arxiv_2607_20597.BoundedPolyCoord`,
  `Papers.arxiv_2607_20597.OmegaSpace`: ambient coordinate space `Ω(n, d)` of polynomial maps
  `ℂⁿ → ℂⁿ` of total degree `≤ d`.
- `Papers.arxiv_2607_20597.polyOf`, `Papers.arxiv_2607_20597.ofPoly`,
  `Papers.arxiv_2607_20597.evalOmega`: linear equivalence bridge with `MvPolynomial (Fin n) ℂ`
  via `MvPolynomial.boundedCoefficientEquiv` and pointwise evaluation on `Fin n → ℂ`.
- `Papers.arxiv_2607_20597.universalPoly`, `Papers.arxiv_2607_20597.jacDetSubOneCoordPoly`,
  `Papers.arxiv_2607_20597.compPairCoordPoly`, `Papers.arxiv_2607_20597.compOmega`: universal
  polynomial family over `BoundedPolyCoord n d` and polynomiality/continuity of the formal Jacobian
  determinant and polynomial-map composition.
- `Papers.arxiv_2607_20597.XVar`, `Papers.arxiv_2607_20597.AVar`,
  `Papers.arxiv_2607_20597.IsJacobianCounterexample`: the affine variety `X(n, d)` of degree-`≤ d`
  maps with Jacobian determinant `1`, the automorphism locus `A(n, d)`, Zariski and Euclidean
  closedness of `X(n, d)`, and counterexamples to the Jacobian Conjecture.
- `Papers.arxiv_2607_20597.idOmega`, `Papers.arxiv_2607_20597.constOmega`,
  `Papers.arxiv_2607_20597.linearPolyMap`, `Papers.arxiv_2607_20597.idMat`,
  `Papers.arxiv_2607_20597.compLinearOmega`, `Papers.arxiv_2607_20597.compLinearCoordPoly`,
  `Papers.arxiv_2607_20597.compLinearRetractCoordPoly`: identity map, translation invariance of
  `X(n, d)` and `A(n, d)`, and polynomial right-composition `M ↦ F ∘ M` with linear maps.

## Source correspondence

- Zbigniew Jelonek, *On mappings with Jacobian one*, `arXiv:2607.20597v2`
  (`jacobian-copy.tex`, Section 1 & Section 2):
  - Ambient space `Ω(n, d)`, variety `X(n, d)`, automorphism locus `A(n, d)`, and Jacobian
    counterexamples (`OmegaSpace`, `XVar`, `AVar`, `IsJacobianCounterexample`,
    `XVar_eq_zeroLocus`, `isClosed_affineZariski_XVar`, `isClosed_XVar`).
  - Coordinate polynomiality of composition and Euclidean convergence of bounded-degree polynomial
    maps (`compPairCoordPoly`, `aeval_compPairCoordPoly`, `tendsto_OmegaSpace_iff_forall_coeff`,
    `tendsto_coeff_aeval_polyOf`, `add_constOmega_mem_AVar_iff`, `sub_constOmega_mem_AVar_iff`).
  - Right action `M ↦ F ∘ M` of `SL_n(ℂ)` on `X(n, d)` (`linearPolyMap`, `compLinearOmega`,
    `compLinearCoordPoly`, `compLinearOmega_id`, `compLinearOmega_mem_XVar`,
    `compLinearRetractCoordPoly`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_20597

/-! ### 1. Ambient affine space `Ω(n, d)` of bounded-degree polynomial maps -/

/-- Monomial multi-indices on `Fin n` of total degree at most `d`. -/
@[nolint defsWithUnderscore]
abbrev BoundedMonomial (n d : ℕ) : Type :=
  {s : Fin n →₀ ℕ // s.degree ≤ d}

/-- Coordinate indices `(i, s)` for `n`-tuples of polynomials in `n` variables of total degree at
most `d`. -/
@[nolint defsWithUnderscore]
abbrev BoundedPolyCoord (n d : ℕ) : Type :=
  Fin n × {s : Fin n →₀ ℕ // s.degree ≤ d}

/-- The complex affine space `Ω(n, d)` of polynomial mappings `ℂⁿ → ℂⁿ` of total degree at most
`d`, represented as coordinate functions `BoundedPolyCoord n d → ℂ`. -/
@[nolint defsWithUnderscore]
abbrev OmegaSpace (n d : ℕ) : Type :=
  BoundedPolyCoord n d → ℂ

/-- Polynomial tuple in `Fin n → MvPolynomial (Fin n) ℂ` associated with `F : OmegaSpace n d`. -/
@[nolint defsWithUnderscore]
noncomputable def polyOf {n d : ℕ} (F : OmegaSpace n d) : Fin n → MvPolynomial (Fin n) ℂ :=
  fun i ↦ (((MvPolynomial.boundedCoefficientEquiv (Fin n) ℂ (Fin n) d).symm F i) :
    MvPolynomial (Fin n) ℂ)

/-- Definitional expansion of `polyOf`. -/
theorem polyOf_def {n d : ℕ} (F : OmegaSpace n d) :
    polyOf F = fun i ↦ (((MvPolynomial.boundedCoefficientEquiv (Fin n) ℂ (Fin n) d).symm F i) :
      MvPolynomial (Fin n) ℂ) := by
  rfl

/-- Every coordinate polynomial `polyOf F i` lies in `MvPolynomial.restrictTotalDegree`. -/
theorem polyOf_mem_restrictTotalDegree {n d : ℕ} (F : OmegaSpace n d) (i : Fin n) :
    polyOf F i ∈ MvPolynomial.restrictTotalDegree (Fin n) ℂ d := by
  exact ((MvPolynomial.boundedCoefficientEquiv (Fin n) ℂ (Fin n) d).symm F i).2

/-- Every coordinate polynomial `polyOf F i` has total degree at most `d`. -/
theorem totalDegree_polyOf_le {n d : ℕ} (F : OmegaSpace n d) (i : Fin n) :
    (polyOf F i).totalDegree ≤ d :=
  (MvPolynomial.mem_restrictTotalDegree (Fin n) d (polyOf F i)).mp
    (polyOf_mem_restrictTotalDegree F i)

@[simp, grind =]
theorem coeff_polyOf_of_le {n d : ℕ} {F : OmegaSpace n d} (i : Fin n)
    (s : {s : Fin n →₀ ℕ // s.degree ≤ d}) :
    (polyOf F i).coeff s.1 = F (i, s) := by
  exact MvPolynomial.coeff_boundedCoefficientEquiv_symm_apply F i s

/-- Monomial coefficients of `polyOf F i` above total degree `d` vanish. -/
theorem coeff_polyOf_of_gt {n d : ℕ} {F : OmegaSpace n d} (i : Fin n) {m : Fin n →₀ ℕ}
    (hm : d < m.degree) : (polyOf F i).coeff m = 0 :=
  MvPolynomial.coeff_eq_zero_of_mem_restrictTotalDegree (polyOf_mem_restrictTotalDegree F i) hm

/-- Explicit formula for all monomial coefficients of `polyOf F i`. -/
theorem coeff_polyOf {n d : ℕ} (F : OmegaSpace n d) (i : Fin n) (m : Fin n →₀ ℕ) :
    (polyOf F i).coeff m = if hm : m.degree ≤ d then F (i, ⟨m, hm⟩) else 0 := by
  split_ifs with hm
  · exact coeff_polyOf_of_le i ⟨m, hm⟩
  · exact coeff_polyOf_of_gt i (Nat.lt_of_not_ge hm)

/-- `polyOf` is injective on `OmegaSpace n d`. -/
theorem polyOf_injective {n d : ℕ} : Function.Injective (@polyOf n d) := fun _ _ h ↦ by
  ext ⟨i, s⟩
  simpa using congrArg (fun P : Fin n → MvPolynomial (Fin n) ℂ ↦ (P i).coeff s.1) h

/-- Extensionality on `OmegaSpace n d` via `polyOf`. -/
theorem ext_polyOf {n d : ℕ} {F₁ F₂ : OmegaSpace n d} (h : polyOf F₁ = polyOf F₂) : F₁ = F₂ :=
  polyOf_injective h

@[simp]
theorem polyOf_inj {n d : ℕ} {F₁ F₂ : OmegaSpace n d} : polyOf F₁ = polyOf F₂ ↔ F₁ = F₂ :=
  polyOf_injective.eq_iff

/-- Coordinate representation in `OmegaSpace n d` of a polynomial tuple `P` whose coordinates have
total degree at most `d`. -/
@[nolint defsWithUnderscore]
noncomputable def ofPoly {n : ℕ} (d : ℕ) (P : Fin n → MvPolynomial (Fin n) ℂ)
    (hP : ∀ i, (P i).totalDegree ≤ d) : OmegaSpace n d :=
  MvPolynomial.boundedCoefficientEquiv (Fin n) ℂ (Fin n) d fun i ↦
    ⟨P i, (MvPolynomial.mem_restrictTotalDegree (Fin n) d (P i)).mpr (hP i)⟩

/-- Definitional expansion of `ofPoly`. -/
theorem ofPoly_def {n : ℕ} (d : ℕ) (P : Fin n → MvPolynomial (Fin n) ℂ)
    (hP : ∀ i, (P i).totalDegree ≤ d) :
    ofPoly d P hP = MvPolynomial.boundedCoefficientEquiv (Fin n) ℂ (Fin n) d fun i ↦
      ⟨P i, (MvPolynomial.mem_restrictTotalDegree (Fin n) d (P i)).mpr (hP i)⟩ := by
  rfl

@[simp, grind =]
theorem ofPoly_apply {n : ℕ} (d : ℕ) (P : Fin n → MvPolynomial (Fin n) ℂ)
    (hP : ∀ i, (P i).totalDegree ≤ d) (p : BoundedPolyCoord n d) :
    ofPoly d P hP p = (P p.1).coeff p.2.1 := by
  exact MvPolynomial.boundedCoefficientEquiv_apply _ p

@[simp]
theorem polyOf_ofPoly {n : ℕ} (d : ℕ) (P : Fin n → MvPolynomial (Fin n) ℂ)
    (hP : ∀ i, (P i).totalDegree ≤ d) : polyOf (ofPoly d P hP) = P := by
  funext i
  change (((MvPolynomial.boundedCoefficientEquiv (Fin n) ℂ (Fin n) d).symm
    (MvPolynomial.boundedCoefficientEquiv (Fin n) ℂ (Fin n) d _)) i : MvPolynomial (Fin n) ℂ) = P i
  rw [LinearEquiv.symm_apply_apply]

@[simp]
theorem ofPoly_polyOf {n d : ℕ} (F : OmegaSpace n d)
    (hF : ∀ i, (polyOf F i).totalDegree ≤ d) : ofPoly d (polyOf F) hF = F :=
  ext_polyOf (polyOf_ofPoly d (polyOf F) hF)

@[simp]
theorem polyOf_zero {n d : ℕ} : polyOf (0 : OmegaSpace n d) = 0 := by
  funext i; simp [polyOf]

@[simp]
theorem polyOf_add {n d : ℕ} (F G : OmegaSpace n d) : polyOf (F + G) = polyOf F + polyOf G := by
  funext i; simp [polyOf]

@[simp]
theorem polyOf_neg {n d : ℕ} (F : OmegaSpace n d) : polyOf (-F) = -polyOf F := by
  funext i; simp [polyOf]

@[simp]
theorem polyOf_sub {n d : ℕ} (F G : OmegaSpace n d) : polyOf (F - G) = polyOf F - polyOf G := by
  funext i; simp [polyOf]

@[simp]
theorem polyOf_smul {n d : ℕ} (c : ℂ) (F : OmegaSpace n d) : polyOf (c • F) = c • polyOf F := by
  funext i; simp [polyOf]

/-- Every monomial coefficient `F ↦ (polyOf F i).coeff m` is continuous on `OmegaSpace n d`. -/
theorem continuous_coeff_polyOf {n d : ℕ} (i : Fin n) (m : Fin n →₀ ℕ) :
    Continuous (fun F : OmegaSpace n d ↦ (polyOf F i).coeff m) := by
  by_cases hm : m.degree ≤ d
  · simpa [coeff_polyOf_of_le i ⟨m, hm⟩] using continuous_apply (i, (⟨m, hm⟩ : BoundedMonomial n d))
  · have hzero : (fun F : OmegaSpace n d ↦ (polyOf F i).coeff m) = fun _ ↦ 0 :=
      funext fun _ ↦ coeff_polyOf_of_gt i (Nat.lt_of_not_ge hm)
    rw [hzero]
    exact continuous_const

/-- Convergence in the Euclidean product topology on `OmegaSpace n d` is equivalent to convergence
of every monomial coefficient of `polyOf`. -/
theorem tendsto_OmegaSpace_iff_forall_coeff {n d : ℕ} {α : Type*} {l : Filter α}
    {f : α → OmegaSpace n d} {F : OmegaSpace n d} :
    Filter.Tendsto f l (nhds F) ↔
      ∀ (i : Fin n) (m : Fin n →₀ ℕ),
        Filter.Tendsto (fun k ↦ (polyOf (f k) i).coeff m) l (nhds ((polyOf F i).coeff m)) := by
  rw [tendsto_pi_nhds]
  exact ⟨fun hf i m ↦ (continuous_coeff_polyOf i m).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr hf), fun hm ⟨i, s⟩ ↦ by simpa [coeff_polyOf_of_le i s] using hm i s.1⟩

private lemma eq_sum_boundedMonomial {R : Type*} [CommSemiring R] {n d : ℕ}
    {p : MvPolynomial (Fin n) R} (hp : p.totalDegree ≤ d) :
    let _ : Fintype (BoundedMonomial n d) := Fintype.ofFinite (BoundedMonomial n d)
    p = ∑ s : BoundedMonomial n d, MvPolynomial.monomial s.1 (p.coeff s.1) := by
  classical
  let _ : Fintype (BoundedMonomial n d) := Fintype.ofFinite (BoundedMonomial n d)
  ext m
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m.degree ≤ d
  · let s₀ : BoundedMonomial n d := ⟨m, hm⟩
    have hterm : ∀ s : BoundedMonomial n d,
        (MvPolynomial.monomial s.1 (p.coeff s.1)).coeff m =
          if s = s₀ then p.coeff m else 0 := fun s ↦ by
      rw [MvPolynomial.coeff_monomial]
      by_cases hs : s = s₀
      · subst hs; simp [s₀]
      · simp [hs, show s.1 ≠ m from fun heq ↦ hs (Subtype.ext heq)]
    simp_rw [hterm]
    simp
  · have hp_mem := (MvPolynomial.mem_restrictTotalDegree (Fin n) d p).mpr hp
    rw [MvPolynomial.coeff_eq_zero_of_mem_restrictTotalDegree hp_mem (Nat.lt_of_not_ge hm)]
    symm
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    simp [MvPolynomial.coeff_monomial, show s.1 ≠ m from fun heq ↦ hm (heq ▸ s.2)]

private lemma continuous_sum_finset_complex {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) =
        (fun x ↦ f a x) + fun x ↦ ∑ i ∈ t, f i x := funext fun _ ↦ Finset.sum_insert hat
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_finset_complex {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a t, f i x) =
        (fun x ↦ f a x) * fun x ↦ ∏ i ∈ t, f i x := funext fun _ ↦ Finset.prod_insert hat
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Pointwise polynomial map `ℂⁿ → ℂⁿ` induced by `F : OmegaSpace n d`. -/
@[nolint defsWithUnderscore]
noncomputable def evalOmega {n d : ℕ} (F : OmegaSpace n d) (x : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ MvPolynomial.eval x (polyOf F i)

/-- Definitional expansion of `evalOmega`. -/
theorem evalOmega_def {n d : ℕ} (F : OmegaSpace n d) (x : Fin n → ℂ) :
    evalOmega F x = fun i ↦ MvPolynomial.eval x (polyOf F i) := by
  rfl

@[simp, grind =]
theorem evalOmega_apply {n d : ℕ} (F : OmegaSpace n d) (x : Fin n → ℂ) (i : Fin n) :
    evalOmega F x i = MvPolynomial.eval x (polyOf F i) := by
  rfl

@[simp]
theorem evalOmega_zero {n d : ℕ} (x : Fin n → ℂ) : evalOmega (0 : OmegaSpace n d) x = 0 := by
  funext i; simp

@[simp]
theorem evalOmega_add {n d : ℕ} (F G : OmegaSpace n d) (x : Fin n → ℂ) :
    evalOmega (F + G) x = evalOmega F x + evalOmega G x := by
  funext i; simp

@[simp]
theorem evalOmega_neg {n d : ℕ} (F : OmegaSpace n d) (x : Fin n → ℂ) :
    evalOmega (-F) x = -evalOmega F x := by
  funext i; simp

@[simp]
theorem evalOmega_sub {n d : ℕ} (F G : OmegaSpace n d) (x : Fin n → ℂ) :
    evalOmega (F - G) x = evalOmega F x - evalOmega G x := by
  funext i; simp

@[simp]
theorem evalOmega_smul {n d : ℕ} (c : ℂ) (F : OmegaSpace n d) (x : Fin n → ℂ) :
    evalOmega (c • F) x = c • evalOmega F x := by
  funext i; simp

/-- Evaluating `F : OmegaSpace n d` at `0` extracts the constant coefficient of each coordinate. -/
theorem evalOmega_zero_arg_apply {n d : ℕ} (F : OmegaSpace n d) (i : Fin n) :
    evalOmega F 0 i = (polyOf F i).coeff 0 := by
  rw [evalOmega_apply, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]

/-- Extensionality of `OmegaSpace n d` via pointwise evaluation on `Fin n → ℂ`. -/
theorem ext_evalOmega {n d : ℕ} {F₁ F₂ : OmegaSpace n d}
    (h : ∀ x : Fin n → ℂ, evalOmega F₁ x = evalOmega F₂ x) : F₁ = F₂ :=
  ext_polyOf (funext fun i ↦ MvPolynomial.funext fun x ↦ congrFun (h x) i)

@[simp]
theorem evalOmega_eq_iff {n d : ℕ} {F₁ F₂ : OmegaSpace n d} :
    evalOmega F₁ = evalOmega F₂ ↔ F₁ = F₂ :=
  ⟨fun h ↦ ext_evalOmega (congrFun h), fun h ↦ h ▸ rfl⟩

/-- Joint Euclidean continuity of `(F, x) ↦ evalOmega F x`. -/
theorem continuous_evalOmega {n d : ℕ} :
    Continuous (fun p : OmegaSpace n d × (Fin n → ℂ) ↦ evalOmega p.1 p.2) := by
  classical
  let _ : Fintype (BoundedMonomial n d) := Fintype.ofFinite (BoundedMonomial n d)
  refine continuous_pi fun i ↦ ?_
  have heq : (fun p : OmegaSpace n d × (Fin n → ℂ) ↦ evalOmega p.1 p.2 i) =
      fun p ↦ ∑ s : BoundedMonomial n d,
        p.1 (i, s) * ∏ j ∈ s.1.support, p.2 j ^ s.1 j := by
    funext p
    rw [evalOmega_apply]
    conv_lhs => rw [eq_sum_boundedMonomial (totalDegree_polyOf_le p.1 i)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.eval_monomial, coeff_polyOf_of_le i s, Finsupp.prod]
  rw [heq]
  refine continuous_sum_finset_complex _ _ fun s _ ↦ ?_
  exact ((continuous_apply (i, s)).comp continuous_fst).mul
    (continuous_prod_finset_complex _ _ fun j _ ↦ ((continuous_apply j).comp continuous_snd).pow _)

/-- Pointwise evaluation `F ↦ evalOmega F x` is continuous on `OmegaSpace n d`. -/
theorem continuous_evalOmega_left {n d : ℕ} (x : Fin n → ℂ) :
    Continuous (fun F : OmegaSpace n d ↦ evalOmega F x) :=
  continuous_evalOmega.comp (continuous_id.prodMk continuous_const)

/-- For fixed `F : OmegaSpace n d`, `evalOmega F : (Fin n → ℂ) → (Fin n → ℂ)` is continuous. -/
theorem continuous_evalOmega_right {n d : ℕ} (F : OmegaSpace n d) :
    Continuous (evalOmega F) :=
  continuous_evalOmega.comp (continuous_const.prodMk continuous_id)

/-! ### 2. Universal polynomial family, Jacobian determinant, and composition coordinates -/

/-- Universal bounded-degree polynomial family over `MvPolynomial (BoundedPolyCoord n d) ℂ` whose
`s`-th monomial coefficient in coordinate `i` is `MvPolynomial.X (i, s)`. -/
@[nolint defsWithUnderscore]
noncomputable def universalPoly (n d : ℕ) :
    Fin n → MvPolynomial (Fin n) (MvPolynomial (BoundedPolyCoord n d) ℂ) :=
  fun i ↦
    (((MvPolynomial.boundedCoefficientEquiv (Fin n)
      (MvPolynomial (BoundedPolyCoord n d) ℂ) (Fin n) d).symm MvPolynomial.X i) :
      MvPolynomial (Fin n) (MvPolynomial (BoundedPolyCoord n d) ℂ))

/-- Definitional expansion of `universalPoly`. -/
theorem universalPoly_def (n d : ℕ) :
    universalPoly n d = fun i ↦
      (((MvPolynomial.boundedCoefficientEquiv (Fin n)
        (MvPolynomial (BoundedPolyCoord n d) ℂ) (Fin n) d).symm MvPolynomial.X i) :
        MvPolynomial (Fin n) (MvPolynomial (BoundedPolyCoord n d) ℂ)) := by
  rfl

@[simp, grind =]
theorem coeff_universalPoly_of_le (n d : ℕ) (i : Fin n) (s : BoundedMonomial n d) :
    (universalPoly n d i).coeff s.1 = MvPolynomial.X (i, s) := by
  exact MvPolynomial.coeff_boundedCoefficientEquiv_symm_apply MvPolynomial.X i s

/-- Monomial coefficients of `universalPoly n d i` above total degree `d` vanish. -/
theorem coeff_universalPoly_of_gt (n d : ℕ) (i : Fin n) {m : Fin n →₀ ℕ} (hm : d < m.degree) :
    (universalPoly n d i).coeff m = 0 := by
  exact MvPolynomial.coeff_eq_zero_of_mem_restrictTotalDegree
    (((MvPolynomial.boundedCoefficientEquiv (Fin n)
      (MvPolynomial (BoundedPolyCoord n d) ℂ) (Fin n) d).symm MvPolynomial.X i).2) hm

/-- Every coordinate of `universalPoly n d` has total degree at most `d`. -/
theorem totalDegree_universalPoly_le (n d : ℕ) (i : Fin n) :
    (universalPoly n d i).totalDegree ≤ d := by
  exact (MvPolynomial.mem_restrictTotalDegree (Fin n) d (universalPoly n d i)).mp
    (((MvPolynomial.boundedCoefficientEquiv (Fin n)
      (MvPolynomial (BoundedPolyCoord n d) ℂ) (Fin n) d).symm MvPolynomial.X i).2)

@[simp]
theorem map_eval_universalPoly {n d : ℕ} (F : OmegaSpace n d) (i : Fin n) :
    MvPolynomial.map (MvPolynomial.eval F) (universalPoly n d i) = polyOf F i := by
  ext m
  rw [MvPolynomial.coeff_map]
  by_cases hm : m.degree ≤ d
  · rw [coeff_universalPoly_of_le n d i ⟨m, hm⟩, MvPolynomial.eval_X,
      coeff_polyOf_of_le i ⟨m, hm⟩]
  · rw [coeff_universalPoly_of_gt n d i (Nat.lt_of_not_ge hm), map_zero,
      coeff_polyOf_of_gt i (Nat.lt_of_not_ge hm)]

/-- Coordinate specialization of `universalPoly` along `(MvPolynomial.aeval F).toRingHom`. -/
theorem map_aeval_universalPoly {n d : ℕ} (F : OmegaSpace n d) (i : Fin n) :
    MvPolynomial.map (MvPolynomial.aeval F).toRingHom (universalPoly n d i) = polyOf F i := by
  simp

/-- Tuple specialization identity for `universalPoly`. -/
theorem map_aeval_universalPoly_eq {n d : ℕ} (F : OmegaSpace n d) :
    (fun i ↦ MvPolynomial.map (MvPolynomial.aeval F).toRingHom (universalPoly n d i)) =
      polyOf F :=
  funext (map_aeval_universalPoly F)

private lemma map_det_jacobianMatrix {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (P : Fin n → MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (MvPolynomial.jacobianMatrix P).det =
      (MvPolynomial.jacobianMatrix fun i ↦ MvPolynomial.map φ (P i)).det := by
  rw [RingHom.map_det (MvPolynomial.map φ)]
  congr 1; ext i j; simp [MvPolynomial.pderiv_map]

/-- Coordinate polynomial in `MvPolynomial (BoundedPolyCoord n d) ℂ` representing the `m`-th
monomial coefficient of `(jacobianMatrix (polyOf F)).det - 1`. -/
@[nolint defsWithUnderscore]
noncomputable def jacDetSubOneCoordPoly (n d : ℕ) (m : Fin n →₀ ℕ) :
    MvPolynomial (BoundedPolyCoord n d) ℂ :=
  ((MvPolynomial.jacobianMatrix (universalPoly n d)).det - 1).coeff m

/-- Definitional expansion of `jacDetSubOneCoordPoly`. -/
theorem jacDetSubOneCoordPoly_def (n d : ℕ) (m : Fin n →₀ ℕ) :
    jacDetSubOneCoordPoly n d m =
      ((MvPolynomial.jacobianMatrix (universalPoly n d)).det - 1).coeff m := by
  rfl

@[simp, grind =]
theorem aeval_jacDetSubOneCoordPoly {n d : ℕ} (F : OmegaSpace n d) (m : Fin n →₀ ℕ) :
    MvPolynomial.aeval F (jacDetSubOneCoordPoly n d m) =
      ((MvPolynomial.jacobianMatrix (polyOf F)).det - 1).coeff m := by
  change (MvPolynomial.aeval F).toRingHom (jacDetSubOneCoordPoly n d m) = _
  rw [jacDetSubOneCoordPoly_def, ← MvPolynomial.coeff_map, map_sub, map_one,
    map_det_jacobianMatrix, map_aeval_universalPoly_eq]

private lemma map_aeval_poly {R S σ τ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (P : σ → MvPolynomial τ R) (q : MvPolynomial σ R) :
    MvPolynomial.map φ (MvPolynomial.aeval P q) =
      MvPolynomial.aeval (fun j ↦ MvPolynomial.map φ (P j)) (MvPolynomial.map φ q) := by
  let lhs : MvPolynomial σ R →+* MvPolynomial τ S :=
    (MvPolynomial.map φ).comp (MvPolynomial.aeval P).toRingHom
  let rhs : MvPolynomial σ R →+* MvPolynomial τ S :=
    (MvPolynomial.aeval fun j ↦ MvPolynomial.map φ (P j)).toRingHom.comp (MvPolynomial.map φ)
  suffices lhs = rhs from DFunLike.congr_fun this q
  apply MvPolynomial.ringHom_ext <;> intro x <;> simp [lhs, rhs]

/-- Coordinate polynomial on `BoundedPolyCoord n d₁ ⊕ BoundedPolyCoord n d₂` representing the
`p.2`-th monomial coefficient of the `p.1`-th coordinate of `compPoly (polyOf F) (polyOf G)`. -/
@[nolint defsWithUnderscore]
noncomputable def compPairCoordPoly (n d₁ d₂ : ℕ) (p : Fin n × (Fin n →₀ ℕ)) :
    MvPolynomial (BoundedPolyCoord n d₁ ⊕ BoundedPolyCoord n d₂) ℂ :=
  (MvPolynomial.compPoly
    (fun i ↦ MvPolynomial.map
      (MvPolynomial.rename (R := ℂ)
        (@Sum.inl (BoundedPolyCoord n d₁) (BoundedPolyCoord n d₂))).toRingHom
      (universalPoly n d₁ i))
    (fun j ↦ MvPolynomial.map
      (MvPolynomial.rename (R := ℂ)
        (@Sum.inr (BoundedPolyCoord n d₁) (BoundedPolyCoord n d₂))).toRingHom
      (universalPoly n d₂ j))
    p.1).coeff p.2

/-- Definitional expansion of `compPairCoordPoly`. -/
theorem compPairCoordPoly_def (n d₁ d₂ : ℕ) (p : Fin n × (Fin n →₀ ℕ)) :
    compPairCoordPoly n d₁ d₂ p =
      (MvPolynomial.compPoly
        (fun i ↦ MvPolynomial.map
          (MvPolynomial.rename (R := ℂ)
            (@Sum.inl (BoundedPolyCoord n d₁) (BoundedPolyCoord n d₂))).toRingHom
          (universalPoly n d₁ i))
        (fun j ↦ MvPolynomial.map
          (MvPolynomial.rename (R := ℂ)
            (@Sum.inr (BoundedPolyCoord n d₁) (BoundedPolyCoord n d₂))).toRingHom
          (universalPoly n d₂ j))
        p.1).coeff p.2 := by
  rfl

/-- Evaluating `compPairCoordPoly n d₁ d₂ p` on `H` extracts the `p.2`-th coefficient of
`compPoly (polyOf (H ∘ Sum.inl)) (polyOf (H ∘ Sum.inr)) p.1`. -/
theorem aeval_compPairCoordPoly_of_sum {n d₁ d₂ : ℕ}
    (H : BoundedPolyCoord n d₁ ⊕ BoundedPolyCoord n d₂ → ℂ) (p : Fin n × (Fin n →₀ ℕ)) :
    MvPolynomial.aeval H (compPairCoordPoly n d₁ d₂ p) =
      (MvPolynomial.compPoly (polyOf (H ∘ Sum.inl)) (polyOf (H ∘ Sum.inr)) p.1).coeff p.2 := by
  have hinl : ((MvPolynomial.aeval H).toRingHom.comp
      (MvPolynomial.rename (R := ℂ)
        (@Sum.inl (BoundedPolyCoord n d₁) (BoundedPolyCoord n d₂))).toRingHom) =
      (MvPolynomial.aeval (H ∘ Sum.inl)).toRingHom := by
    apply MvPolynomial.ringHom_ext <;> simp
  have hinr : ((MvPolynomial.aeval H).toRingHom.comp
      (MvPolynomial.rename (R := ℂ)
        (@Sum.inr (BoundedPolyCoord n d₁) (BoundedPolyCoord n d₂))).toRingHom) =
      (MvPolynomial.aeval (H ∘ Sum.inr)).toRingHom := by
    apply MvPolynomial.ringHom_ext <;> simp
  change (MvPolynomial.aeval H).toRingHom (compPairCoordPoly n d₁ d₂ p) = _
  rw [compPairCoordPoly_def, ← MvPolynomial.coeff_map, MvPolynomial.compPoly_apply,
    map_aeval_poly]
  congr 1
  have hU₂ : (fun j ↦ MvPolynomial.map (MvPolynomial.aeval H).toRingHom
      (MvPolynomial.map
        (MvPolynomial.rename (R := ℂ)
          (@Sum.inr (BoundedPolyCoord n d₁) (BoundedPolyCoord n d₂))).toRingHom
        (universalPoly n d₂ j))) = polyOf (H ∘ Sum.inr) := by
    funext j
    rw [MvPolynomial.map_map, hinr, map_aeval_universalPoly]
  rw [MvPolynomial.map_map, hinl, map_aeval_universalPoly, hU₂, MvPolynomial.compPoly_apply]

@[simp, grind =]
theorem aeval_compPairCoordPoly {n d₁ d₂ : ℕ} (F : OmegaSpace n d₁) (G : OmegaSpace n d₂)
    (p : Fin n × (Fin n →₀ ℕ)) :
    MvPolynomial.aeval (Sum.elim F G) (compPairCoordPoly n d₁ d₂ p) =
      (MvPolynomial.compPoly (polyOf F) (polyOf G) p.1).coeff p.2 := by
  simpa using aeval_compPairCoordPoly_of_sum (Sum.elim F G) p

private lemma continuous_mvPolynomial_aeval_complex {σ : Type*} (f : MvPolynomial σ ℂ) :
    Continuous (fun x : σ → ℂ ↦ MvPolynomial.aeval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    have heq : (fun x : σ → ℂ ↦ MvPolynomial.aeval x (p + q)) =
        (fun x ↦ MvPolynomial.aeval x p) + fun x ↦ MvPolynomial.aeval x q :=
      funext fun _ ↦ map_add _ p q
    rw [heq]
    exact hp.add hq
  | mul_X p s hp =>
    have heq : (fun x : σ → ℂ ↦ MvPolynomial.aeval x (p * MvPolynomial.X s)) =
        (fun x ↦ MvPolynomial.aeval x p) * fun x ↦ x s :=
      funext fun _ ↦ by simp
    rw [heq]
    exact hp.mul (continuous_apply s)

/-- Euclidean continuity of each monomial coefficient of `(F, G) ↦ compPoly (polyOf F) (polyOf G)`.
-/
theorem continuous_coeff_compPoly_polyOf {n d₁ d₂ : ℕ} (i : Fin n) (m : Fin n →₀ ℕ) :
    Continuous (fun FG : OmegaSpace n d₁ × OmegaSpace n d₂ ↦
      (MvPolynomial.compPoly (polyOf FG.1) (polyOf FG.2) i).coeff m) := by
  have hsum : Continuous (fun FG : OmegaSpace n d₁ × OmegaSpace n d₂ ↦ Sum.elim FG.1 FG.2) := by
    refine continuous_pi fun s ↦ ?_
    cases s with
    | inl a => exact (continuous_apply a).comp continuous_fst
    | inr b => exact (continuous_apply b).comp continuous_snd
  have heq : (fun FG : OmegaSpace n d₁ × OmegaSpace n d₂ ↦
      (MvPolynomial.compPoly (polyOf FG.1) (polyOf FG.2) i).coeff m) =
      (fun H ↦ MvPolynomial.aeval H (compPairCoordPoly n d₁ d₂ (i, m))) ∘
        fun FG : OmegaSpace n d₁ × OmegaSpace n d₂ ↦ Sum.elim FG.1 FG.2 :=
    funext fun FG ↦ (aeval_compPairCoordPoly FG.1 FG.2 (i, m)).symm
  rw [heq]
  exact (continuous_mvPolynomial_aeval_complex _).comp hsum

private lemma continuous_coeff_prod_polyOf {n d : ℕ} (s : Fin n →₀ ℕ) (m : Fin n →₀ ℕ) :
    Continuous (fun F : OmegaSpace n d ↦
      (s.prod fun j k ↦ polyOf F j ^ k).coeff m) := by
  let poly : MvPolynomial (BoundedPolyCoord n d) ℂ :=
    (∏ j ∈ s.support, universalPoly n d j ^ s j).coeff m
  have heq : (fun F : OmegaSpace n d ↦ (s.prod fun j k ↦ polyOf F j ^ k).coeff m) =
      fun F : OmegaSpace n d ↦ MvPolynomial.aeval F poly := by
    funext F
    rw [Finsupp.prod]
    change _ = (MvPolynomial.aeval F).toRingHom
      ((∏ j ∈ s.support, universalPoly n d j ^ s j).coeff m)
    rw [← MvPolynomial.coeff_map, map_prod]
    refine congrArg (fun p : MvPolynomial (Fin n) ℂ ↦ p.coeff m)
      (Finset.prod_congr rfl fun j _ ↦ ?_)
    rw [map_pow, map_aeval_universalPoly]
  rw [heq]
  exact continuous_mvPolynomial_aeval_complex poly

private lemma tendsto_sum_finset_complex {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℂ) (g : ι → ℂ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a t hat ih =>
    have heq : (fun k ↦ ∑ i ∈ insert a t, f i k) =
        (fun k ↦ f a k) + fun k ↦ ∑ i ∈ t, f i k := funext fun _ ↦ Finset.sum_insert hat
    rw [heq, Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Coefficientwise convergence of `aeval (polyOf (f k)) (q k)` when `f k → F` in `OmegaSpace n d₂`
and `q k` is a sequence of polynomials of total degree `≤ d₁` converging coefficientwise to `q₀`. -/
theorem tendsto_coeff_aeval_polyOf {n d₁ d₂ : ℕ} {α : Type*} {l : Filter α}
    {q : α → MvPolynomial (Fin n) ℂ} {q₀ : MvPolynomial (Fin n) ℂ}
    (hq : ∀ k, (q k).totalDegree ≤ d₁) (hq₀ : q₀.totalDegree ≤ d₁)
    (hq_lim : ∀ m : Fin n →₀ ℕ, Filter.Tendsto (fun k ↦ (q k).coeff m) l (nhds (q₀.coeff m)))
    {f : α → OmegaSpace n d₂} {F : OmegaSpace n d₂} (hf : Filter.Tendsto f l (nhds F))
    (m : Fin n →₀ ℕ) :
    Filter.Tendsto (fun k ↦ (MvPolynomial.aeval (polyOf (f k)) (q k)).coeff m) l
      (nhds ((MvPolynomial.aeval (polyOf F) q₀).coeff m)) := by
  classical
  let _ : Fintype (BoundedMonomial n d₁) := Fintype.ofFinite (BoundedMonomial n d₁)
  have hexpand : ∀ {p : MvPolynomial (Fin n) ℂ} (hp : p.totalDegree ≤ d₁)
      (G : OmegaSpace n d₂),
      (MvPolynomial.aeval (polyOf G) p).coeff m =
        ∑ s : BoundedMonomial n d₁,
          p.coeff s.1 * (s.1.prod fun j e ↦ polyOf G j ^ e).coeff m := fun hp G ↦ by
    conv_lhs => rw [eq_sum_boundedMonomial hp]
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul]
  have hfun : (fun k ↦ (MvPolynomial.aeval (polyOf (f k)) (q k)).coeff m) =
      fun k ↦ ∑ s : BoundedMonomial n d₁,
        (q k).coeff s.1 * (s.1.prod fun j e ↦ polyOf (f k) j ^ e).coeff m :=
    funext fun k ↦ hexpand (hq k) (f k)
  rw [hfun, hexpand hq₀ F]
  exact tendsto_sum_finset_complex _ _ _ fun s _ ↦
    (hq_lim s.1).mul ((continuous_coeff_prod_polyOf s.1 m).continuousAt.tendsto.comp hf)

private lemma totalDegree_pow_le {R σ : Type*} [CommSemiring R] (p : MvPolynomial σ R) (k : ℕ) :
    (p ^ k).totalDegree ≤ k * p.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.succ_mul, add_comm]
    exact (MvPolynomial.totalDegree_mul p (p ^ k)).trans (Nat.add_le_add_left ih _)

private lemma totalDegree_finset_sum_le {R σ ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i ↦ (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)

private lemma totalDegree_finset_prod_le {R σ ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- Composing `F : OmegaSpace n d₁` and `G : OmegaSpace n d₂` produces polynomials of total degree
at most `d₁ * d₂`. -/
theorem totalDegree_compPoly_polyOf_le {n d₁ d₂ : ℕ} (F : OmegaSpace n d₁)
    (G : OmegaSpace n d₂) (i : Fin n) :
    (MvPolynomial.compPoly (polyOf F) (polyOf G) i).totalDegree ≤ d₁ * d₂ := by
  classical
  let _ : Fintype (BoundedMonomial n d₁) := Fintype.ofFinite (BoundedMonomial n d₁)
  rw [MvPolynomial.compPoly_apply, eq_sum_boundedMonomial (totalDegree_polyOf_le F i), map_sum]
  refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun s _ ↦ ?_)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (totalDegree_finset_prod_le _ _).trans ?_
  calc
    ∑ j ∈ s.1.support, (polyOf G j ^ s.1 j).totalDegree
      ≤ ∑ j ∈ s.1.support, s.1 j * (polyOf G j).totalDegree :=
        Finset.sum_le_sum fun j _ ↦ totalDegree_pow_le (polyOf G j) (s.1 j)
    _ ≤ ∑ j ∈ s.1.support, s.1 j * d₂ :=
        Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (totalDegree_polyOf_le G j)
    _ = s.1.degree * d₂ := by rw [← Finset.sum_mul, ← Finsupp.degree_apply]
    _ ≤ d₁ * d₂ := Nat.mul_le_mul_right d₂ s.2

/-- Composition of `F : OmegaSpace n d₁` and `G : OmegaSpace n d₂` as an element of
`OmegaSpace n (d₁ * d₂)`. -/
@[nolint defsWithUnderscore]
noncomputable def compOmega {n d₁ d₂ : ℕ} (F : OmegaSpace n d₁) (G : OmegaSpace n d₂) :
    OmegaSpace n (d₁ * d₂) :=
  ofPoly (d₁ * d₂) (MvPolynomial.compPoly (polyOf F) (polyOf G))
    (totalDegree_compPoly_polyOf_le F G)

/-- Definitional expansion of `compOmega`. -/
theorem compOmega_def {n d₁ d₂ : ℕ} (F : OmegaSpace n d₁) (G : OmegaSpace n d₂) :
    compOmega F G = ofPoly (d₁ * d₂) (MvPolynomial.compPoly (polyOf F) (polyOf G))
      (totalDegree_compPoly_polyOf_le F G) := by
  rfl

@[simp]
theorem polyOf_compOmega {n d₁ d₂ : ℕ} (F : OmegaSpace n d₁) (G : OmegaSpace n d₂) :
    polyOf (compOmega F G) = MvPolynomial.compPoly (polyOf F) (polyOf G) :=
  polyOf_ofPoly _ _ _

@[simp]
theorem evalOmega_compOmega {n d₁ d₂ : ℕ} (F : OmegaSpace n d₁) (G : OmegaSpace n d₂)
    (x : Fin n → ℂ) :
    evalOmega (compOmega F G) x = evalOmega F (evalOmega G x) := by
  funext i
  rw [evalOmega_apply, polyOf_compOmega, MvPolynomial.eval_compPoly]
  rfl

/-- Joint Euclidean continuity of polynomial-map composition `compOmega`. -/
theorem continuous_compOmega {n d₁ d₂ : ℕ} :
    Continuous (fun FG : OmegaSpace n d₁ × OmegaSpace n d₂ ↦ compOmega FG.1 FG.2) := by
  refine continuous_pi fun ⟨i, s⟩ ↦ ?_
  have heq : (fun FG : OmegaSpace n d₁ × OmegaSpace n d₂ ↦ compOmega FG.1 FG.2 (i, s)) =
      fun FG ↦ (MvPolynomial.compPoly (polyOf FG.1) (polyOf FG.2) i).coeff s.1 :=
    funext fun FG ↦ ofPoly_apply _ _ _ (i, s)
  rw [heq]
  exact continuous_coeff_compPoly_polyOf i s.1

/-! ### 3. The variety `X(n, d)`, the automorphism locus `A(n, d)`, and counterexamples -/

/-- The affine variety `X(n, d)` of polynomial maps `F ∈ Ω(n, d)` with formal Jacobian determinant
identically equal to `1`. -/
@[nolint defsWithUnderscore]
def XVar (n d : ℕ) : Set (OmegaSpace n d) :=
  {F : OmegaSpace n d | (MvPolynomial.jacobianMatrix (polyOf F)).det = 1}

/-- Definitional expansion of `XVar`. -/
theorem xVar_def (n d : ℕ) :
    XVar n d = {F : OmegaSpace n d | (MvPolynomial.jacobianMatrix (polyOf F)).det = 1} := by
  rfl

@[simp, grind =]
theorem mem_XVar_iff {n d : ℕ} {F : OmegaSpace n d} :
    F ∈ XVar n d ↔ (MvPolynomial.jacobianMatrix (polyOf F)).det = 1 := by
  rfl

/-- Every `F ∈ XVar n d` has pointwise Jacobian determinant `1` at every point `x : Fin n → ℂ`. -/
theorem det_jacobiMatrixAt_polyOf_eq_one {n d : ℕ} {F : OmegaSpace n d} (hF : F ∈ XVar n d)
    (x : Fin n → ℂ) :
    (TauCeti.jacobiMatrixAt (polyOf F) x).det = 1 := by
  have hmat : TauCeti.jacobiMatrixAt (polyOf F) x =
      (MvPolynomial.eval x).mapMatrix (MvPolynomial.jacobianMatrix (polyOf F)) := by
    ext i j
    simp [TauCeti.jacobiMatrixAt_apply]
  rw [hmat, ← RingHom.map_det, mem_XVar_iff.mp hF, map_one]

/-- Zero-locus presentation of `XVar n d` inside `OmegaSpace n d`. -/
theorem XVar_eq_zeroLocus (n d : ℕ) :
    XVar n d =
      MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range (jacDetSubOneCoordPoly n d))) := by
  ext F
  rw [mem_XVar_iff, MvPolynomial.zeroLocus_span]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    aeval_jacDetSubOneCoordPoly]
  rw [← sub_eq_zero, MvPolynomial.ext_iff]
  simp

/-- `XVar n d` is closed in the classical affine Zariski topology on `OmegaSpace n d`. -/
theorem isClosed_affineZariski_XVar (n d : ℕ) :
    @IsClosed (OmegaSpace n d)
      (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d)) (XVar n d) := by
  rw [XVar_eq_zeroLocus]
  exact AlgebraicGeometry.isClosed_affineZariski_zeroLocus _

/-- `XVar n d` is closed in the Euclidean product topology on `OmegaSpace n d`. -/
theorem isClosed_XVar (n d : ℕ) : IsClosed (XVar n d) :=
  AlgebraicGeometry.isClosed_of_isClosed_affineZariski (isClosed_affineZariski_XVar n d)

/-- For `n ≥ 1`, no degree-`0` (constant) map has Jacobian determinant `1`, so `XVar n 0 = ∅`. -/
theorem XVar_zero_right_eq_empty {n : ℕ} (hn : 1 ≤ n) : XVar n 0 = ∅ := by
  ext F
  simp only [mem_XVar_iff, Set.mem_empty_iff_false, iff_false]
  intro hdet
  have hconst : ∀ i : Fin n, polyOf F i = MvPolynomial.C ((polyOf F i).coeff 0) := fun i ↦ by
    ext m
    by_cases hm : m = 0
    · subst hm; simp
    · have hpos : 0 < m.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff m).mp hm)
      rw [coeff_polyOf_of_gt i hpos, MvPolynomial.coeff_C,
        ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm hm]
  have hjac : MvPolynomial.jacobianMatrix (polyOf F) = 0 := by
    ext i j
    rw [MvPolynomial.jacobianMatrix_apply, hconst i, MvPolynomial.pderiv_C, Matrix.zero_apply]
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [hjac, Matrix.det_zero] at hdet
  exact zero_ne_one hdet

/-- Sharpness at `n = 0`: the `0 × 0` Jacobian determinant is `1`, so `XVar 0 d = Set.univ`. -/
theorem XVar_zero_left_eq_univ (d : ℕ) : XVar 0 d = Set.univ := by
  ext F; simp [mem_XVar_iff]

/-- The polynomial automorphism locus `A(n, d)` of polynomial maps `F ∈ Ω(n, d)` with Jacobian
determinant `1` that admit a two-sided polynomial inverse. -/
@[nolint defsWithUnderscore]
def AVar (n d : ℕ) : Set (OmegaSpace n d) :=
  {F : OmegaSpace n d |
    (MvPolynomial.jacobianMatrix (polyOf F)).det = 1 ∧ MvPolynomial.HasPolyInverse (polyOf F)}

/-- Definitional expansion of `AVar`. -/
theorem aVar_def (n d : ℕ) :
    AVar n d = {F : OmegaSpace n d |
      (MvPolynomial.jacobianMatrix (polyOf F)).det = 1 ∧
        MvPolynomial.HasPolyInverse (polyOf F)} := by
  rfl

@[simp, grind =]
theorem mem_AVar_iff {n d : ℕ} {F : OmegaSpace n d} :
    F ∈ AVar n d ↔
      (MvPolynomial.jacobianMatrix (polyOf F)).det = 1 ∧
        MvPolynomial.HasPolyInverse (polyOf F) := by
  rfl

/-- Every element of `AVar n d` belongs to `XVar n d`. -/
theorem AVar_subset_XVar (n d : ℕ) : AVar n d ⊆ XVar n d :=
  fun _ hF ↦ (mem_XVar_iff.mpr (mem_AVar_iff.mp hF).1)

/-- For `n ≥ 1`, `AVar n 0` is empty. -/
theorem AVar_zero_right_eq_empty {n : ℕ} (hn : 1 ≤ n) : AVar n 0 = ∅ :=
  Set.eq_empty_of_subset (AVar_subset_XVar n 0) (XVar_zero_right_eq_empty hn)

/-- A map `F ∈ Ω(n, d)` is a counterexample to the Jacobian Conjecture if its formal Jacobian
determinant is `1` while `polyOf F` has no two-sided polynomial inverse. -/
@[nolint defsWithUnderscore]
def IsJacobianCounterexample {n d : ℕ} (F : OmegaSpace n d) : Prop :=
  (MvPolynomial.jacobianMatrix (polyOf F)).det = 1 ∧ ¬ MvPolynomial.HasPolyInverse (polyOf F)

/-- Definitional expansion of `IsJacobianCounterexample`. -/
theorem isJacobianCounterexample_def {n d : ℕ} (F : OmegaSpace n d) :
    IsJacobianCounterexample F ↔
      (MvPolynomial.jacobianMatrix (polyOf F)).det = 1 ∧
        ¬ MvPolynomial.HasPolyInverse (polyOf F) := by
  rfl

@[simp, grind =]
theorem isJacobianCounterexample_iff {n d : ℕ} {F : OmegaSpace n d} :
    IsJacobianCounterexample F ↔
      (MvPolynomial.jacobianMatrix (polyOf F)).det = 1 ∧
        ¬ MvPolynomial.HasPolyInverse (polyOf F) := by
  rfl

/-- Membership in `XVar n d \ AVar n d` characterizes Jacobian Conjecture counterexamples of degree
at most `d`. -/
theorem mem_XVar_diff_AVar_iff {n d : ℕ} {F : OmegaSpace n d} :
    F ∈ XVar n d \ AVar n d ↔ IsJacobianCounterexample F := by
  simp only [Set.mem_sdiff, mem_XVar_iff, mem_AVar_iff, isJacobianCounterexample_iff, not_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩

/-! ### 4. Identity, translation shifts, and right-composition with linear maps -/

/-- The identity polynomial map in `OmegaSpace n d` for `1 ≤ d`. -/
@[nolint defsWithUnderscore]
noncomputable def idOmega (n d : ℕ) (hd : 1 ≤ d) : OmegaSpace n d :=
  ofPoly d MvPolynomial.X fun i ↦ (MvPolynomial.totalDegree_X (R := ℂ) i).le.trans hd

/-- Definitional expansion of `idOmega`. -/
theorem idOmega_def (n d : ℕ) (hd : 1 ≤ d) :
    idOmega n d hd =
      ofPoly d MvPolynomial.X (fun i ↦ (MvPolynomial.totalDegree_X (R := ℂ) i).le.trans hd) := by
  rfl

@[simp]
theorem polyOf_idOmega (n d : ℕ) (hd : 1 ≤ d) :
    polyOf (idOmega n d hd) = MvPolynomial.X :=
  polyOf_ofPoly _ _ _

@[simp]
theorem evalOmega_idOmega (n d : ℕ) (hd : 1 ≤ d) (x : Fin n → ℂ) :
    evalOmega (idOmega n d hd) x = x := by
  funext i; simp [evalOmega_apply]

/-- For `1 ≤ d`, `idOmega n d hd` belongs to `AVar n d`. -/
theorem idOmega_mem_AVar (n d : ℕ) (hd : 1 ≤ d) : idOmega n d hd ∈ AVar n d := by
  rw [mem_AVar_iff, polyOf_idOmega]
  exact ⟨by rw [MvPolynomial.jacobianMatrix_X, Matrix.det_one], MvPolynomial.HasPolyInverse.id⟩

/-- For `1 ≤ d`, `idOmega n d hd` belongs to `XVar n d`. -/
theorem idOmega_mem_XVar (n d : ℕ) (hd : 1 ≤ d) : idOmega n d hd ∈ XVar n d :=
  AVar_subset_XVar n d (idOmega_mem_AVar n d hd)

/-- Constant polynomial map `x ↦ b` in `OmegaSpace n d` (defined for all `d : ℕ`). -/
@[nolint defsWithUnderscore]
noncomputable def constOmega {n : ℕ} (d : ℕ) (b : Fin n → ℂ) : OmegaSpace n d :=
  ofPoly d (fun i ↦ MvPolynomial.C (b i)) fun i ↦ by simp

/-- Definitional expansion of `constOmega`. -/
theorem constOmega_def {n : ℕ} (d : ℕ) (b : Fin n → ℂ) :
    constOmega d b = ofPoly d (fun i ↦ MvPolynomial.C (b i)) (fun i ↦ by simp) := by
  rfl

@[simp]
theorem polyOf_constOmega {n : ℕ} (d : ℕ) (b : Fin n → ℂ) :
    polyOf (constOmega d b) = fun i ↦ MvPolynomial.C (b i) :=
  polyOf_ofPoly _ _ _

@[simp]
theorem constOmega_zero {n : ℕ} (d : ℕ) : constOmega d (0 : Fin n → ℂ) = 0 := by
  apply ext_polyOf; funext i; simp

@[simp]
theorem constOmega_add {n : ℕ} (d : ℕ) (b₁ b₂ : Fin n → ℂ) :
    constOmega d (b₁ + b₂) = constOmega d b₁ + constOmega d b₂ := by
  apply ext_polyOf; funext i; simp

@[simp]
theorem constOmega_neg {n : ℕ} (d : ℕ) (b : Fin n → ℂ) :
    constOmega d (-b) = -constOmega d b := by
  apply ext_polyOf; funext i; simp

@[simp]
theorem constOmega_sub {n : ℕ} (d : ℕ) (b₁ b₂ : Fin n → ℂ) :
    constOmega d (b₁ - b₂) = constOmega d b₁ - constOmega d b₂ := by
  apply ext_polyOf; funext i; simp [sub_eq_add_neg]

/-- Euclidean continuity of `b ↦ constOmega d b`. -/
theorem continuous_constOmega {n : ℕ} (d : ℕ) : Continuous (@constOmega n d) := by
  refine continuous_pi fun ⟨i, s⟩ ↦ ?_
  by_cases hs : (0 : Fin n →₀ ℕ) = s.1
  · have heq : (fun b : Fin n → ℂ ↦ constOmega d b (i, s)) = fun b ↦ b i :=
      funext fun b ↦ by simp [constOmega, MvPolynomial.coeff_C, hs]
    rw [heq]; exact continuous_apply i
  · have heq : (fun b : Fin n → ℂ ↦ constOmega d b (i, s)) = fun _ ↦ 0 :=
      funext fun b ↦ by simp [constOmega, MvPolynomial.coeff_C, hs]
    rw [heq]; exact continuous_const

@[simp]
theorem evalOmega_constOmega {n : ℕ} (d : ℕ) (b x : Fin n → ℂ) :
    evalOmega (constOmega d b) x = b := by
  funext i; simp [evalOmega_apply]

/-- Pointwise evaluation after adding a constant shift `constOmega d b`. -/
theorem evalOmega_add_constOmega {n d : ℕ} (F : OmegaSpace n d) (b x : Fin n → ℂ) :
    evalOmega (F + constOmega d b) x = evalOmega F x + b := by
  simp

/-- Pointwise evaluation after subtracting a constant shift `constOmega d b`. -/
theorem evalOmega_sub_constOmega {n d : ℕ} (F : OmegaSpace n d) (b x : Fin n → ℂ) :
    evalOmega (F - constOmega d b) x = evalOmega F x - b := by
  simp

private lemma isPolyInverse_add_const {n : ℕ} (b : Fin n → ℂ) :
    MvPolynomial.IsPolyInverse
      (fun i : Fin n ↦ MvPolynomial.X i + MvPolynomial.C (b i))
      (fun i : Fin n ↦ MvPolynomial.X i - MvPolynomial.C (b i)) := by
  rw [MvPolynomial.isPolyInverse_def]
  exact ⟨funext fun i ↦ by simp, funext fun i ↦ by simp⟩

private lemma hasPolyInverse_add_const {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℂ)
    (b : Fin n → ℂ) (hP : MvPolynomial.HasPolyInverse P) :
    MvPolynomial.HasPolyInverse (P + fun i ↦ MvPolynomial.C (b i)) := by
  have hcomp : MvPolynomial.compPoly
      (fun i : Fin n ↦ MvPolynomial.X i + MvPolynomial.C (b i)) P =
      P + fun i ↦ MvPolynomial.C (b i) := funext fun i ↦ by simp
  rw [← hcomp]
  exact ((MvPolynomial.hasPolyInverse_def _).mpr ⟨_, isPolyInverse_add_const b⟩).comp hP

/-- Adding a constant shift `constOmega d b` leaves the formal Jacobian matrix unchanged. -/
theorem jacobianMatrix_polyOf_add_constOmega {n d : ℕ} (F : OmegaSpace n d) (b : Fin n → ℂ) :
    MvPolynomial.jacobianMatrix (polyOf (F + constOmega d b)) =
      MvPolynomial.jacobianMatrix (polyOf F) := by
  ext i j; simp

/-- Subtracting a constant shift `constOmega d b` leaves the formal Jacobian matrix unchanged. -/
theorem jacobianMatrix_polyOf_sub_constOmega {n d : ℕ} (F : OmegaSpace n d) (b : Fin n → ℂ) :
    MvPolynomial.jacobianMatrix (polyOf (F - constOmega d b)) =
      MvPolynomial.jacobianMatrix (polyOf F) := by
  ext i j; simp

/-- Translation invariance of `XVar n d` under `+ constOmega d b`. -/
theorem add_constOmega_mem_XVar_iff {n d : ℕ} (F : OmegaSpace n d) (b : Fin n → ℂ) :
    F + constOmega d b ∈ XVar n d ↔ F ∈ XVar n d := by
  simp only [mem_XVar_iff, jacobianMatrix_polyOf_add_constOmega]

/-- Translation invariance of `XVar n d` under `- constOmega d b`. -/
theorem sub_constOmega_mem_XVar_iff {n d : ℕ} (F : OmegaSpace n d) (b : Fin n → ℂ) :
    F - constOmega d b ∈ XVar n d ↔ F ∈ XVar n d := by
  simp only [mem_XVar_iff, jacobianMatrix_polyOf_sub_constOmega]

/-- Translation invariance of `AVar n d` under `+ constOmega d b`. -/
theorem add_constOmega_mem_AVar_iff {n d : ℕ} (F : OmegaSpace n d) (b : Fin n → ℂ) :
    F + constOmega d b ∈ AVar n d ↔ F ∈ AVar n d := by
  simp only [mem_AVar_iff, jacobianMatrix_polyOf_add_constOmega]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := hasPolyInverse_add_const (polyOf (F + constOmega d b)) (-b) h
    have hcancel : polyOf (F + constOmega d b) + (fun i ↦ MvPolynomial.C ((-b) i)) = polyOf F := by
      funext i; simp
    rwa [hcancel] at h'
  · simpa using hasPolyInverse_add_const (polyOf F) b h

/-- Translation invariance of `AVar n d` under `- constOmega d b`. -/
theorem sub_constOmega_mem_AVar_iff {n d : ℕ} (F : OmegaSpace n d) (b : Fin n → ℂ) :
    F - constOmega d b ∈ AVar n d ↔ F ∈ AVar n d := by
  rw [sub_eq_add_neg, ← constOmega_neg, add_constOmega_mem_AVar_iff]

/-- Homogeneous linear polynomial map `Fin n → MvPolynomial (Fin n) ℂ` associated with a matrix
entry function `M : Fin n × Fin n → ℂ`. -/
@[nolint defsWithUnderscore]
noncomputable def linearPolyMap {n : ℕ} (M : Fin n × Fin n → ℂ) : Fin n → MvPolynomial (Fin n) ℂ :=
  fun i ↦ ∑ j : Fin n, MvPolynomial.C (M (i, j)) * MvPolynomial.X j

/-- Definitional expansion of `linearPolyMap`. -/
theorem linearPolyMap_def {n : ℕ} (M : Fin n × Fin n → ℂ) :
    linearPolyMap M = fun i ↦ ∑ j : Fin n, MvPolynomial.C (M (i, j)) * MvPolynomial.X j := by
  rfl

@[simp, grind =]
theorem linearPolyMap_apply {n : ℕ} (M : Fin n × Fin n → ℂ) (i : Fin n) :
    linearPolyMap M i = ∑ j : Fin n, MvPolynomial.C (M (i, j)) * MvPolynomial.X j := by
  rfl

/-- Pointwise evaluation of `linearPolyMap M` at `x : Fin n → ℂ`. -/
theorem eval_linearPolyMap {n : ℕ} (M : Fin n × Fin n → ℂ) (x : Fin n → ℂ) (i : Fin n) :
    MvPolynomial.eval x (linearPolyMap M i) = ∑ j : Fin n, M (i, j) * x j := by
  simp [linearPolyMap_apply]

/-- Every coordinate of `linearPolyMap M` has total degree at most `1`. -/
theorem totalDegree_linearPolyMap_le {n : ℕ} (M : Fin n × Fin n → ℂ) (i : Fin n) :
    (linearPolyMap M i).totalDegree ≤ 1 := by
  rw [linearPolyMap_apply]
  refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]

/-- The formal Jacobian matrix of `linearPolyMap M` is the constant matrix `C (M (i, j))`. -/
theorem jacobianMatrix_linearPolyMap {n : ℕ} (M : Fin n × Fin n → ℂ) :
    MvPolynomial.jacobianMatrix (linearPolyMap M) =
      Matrix.of fun i j ↦ MvPolynomial.C (M (i, j)) := by
  ext i k
  simp [MvPolynomial.jacobianMatrix_apply, linearPolyMap_apply, MvPolynomial.pderiv_X,
    Pi.single_apply]

/-- The formal Jacobian determinant of `linearPolyMap M` is `C (det M)`. -/
theorem det_jacobianMatrix_linearPolyMap {n : ℕ} (M : Fin n × Fin n → ℂ) :
    (MvPolynomial.jacobianMatrix (linearPolyMap M)).det =
      MvPolynomial.C (Matrix.of fun i j ↦ M (i, j)).det := by
  rw [jacobianMatrix_linearPolyMap]
  exact (RingHom.map_det MvPolynomial.C (Matrix.of fun i j ↦ M (i, j))).symm

/-- Entry function `Fin n × Fin n → ℂ` of the `n × n` identity matrix. -/
@[nolint defsWithUnderscore]
def idMat (n : ℕ) : Fin n × Fin n → ℂ :=
  fun p ↦ (1 : Matrix (Fin n) (Fin n) ℂ) p.1 p.2

/-- Definitional expansion of `idMat`. -/
theorem idMat_def (n : ℕ) : idMat n = fun p ↦ (1 : Matrix (Fin n) (Fin n) ℂ) p.1 p.2 := by
  rfl

@[simp, grind =]
theorem idMat_apply (n : ℕ) (p : Fin n × Fin n) :
    idMat n p = (1 : Matrix (Fin n) (Fin n) ℂ) p.1 p.2 := by
  rfl

/-- `idMat n` belongs to `AlgebraicGeometry.specialLinearSet ℂ n`. -/
theorem idMat_mem_specialLinearSet (n : ℕ) :
    idMat n ∈ AlgebraicGeometry.specialLinearSet ℂ n :=
  AlgebraicGeometry.mem_specialLinearSet_one ℂ n

@[simp]
theorem linearPolyMap_idMat (n : ℕ) : linearPolyMap (idMat n) = MvPolynomial.X := by
  funext i; simp [linearPolyMap_apply, idMat_apply, Matrix.one_apply]

/-- Right-composing `polyOf F` with `linearPolyMap M` preserves the total-degree bound `d`. -/
theorem totalDegree_compPoly_linearPolyMap_le {n d : ℕ} (F : OmegaSpace n d)
    (M : Fin n × Fin n → ℂ) (i : Fin n) :
    (MvPolynomial.compPoly (polyOf F) (linearPolyMap M) i).totalDegree ≤ d :=
  (MvPolynomial.mem_restrictTotalDegree (Fin n) d _).mp <|
    MvPolynomial.aeval_mem_restrictTotalDegree (totalDegree_linearPolyMap_le M)
      (polyOf_mem_restrictTotalDegree F i)

/-- Right-composition `F ∘ M` of `F : OmegaSpace n d` with a linear map `M : Fin n × Fin n → ℂ`,
preserving the total-degree bound `d`. -/
@[nolint defsWithUnderscore]
noncomputable def compLinearOmega {n d : ℕ} (F : OmegaSpace n d) (M : Fin n × Fin n → ℂ) :
    OmegaSpace n d :=
  ofPoly d (MvPolynomial.compPoly (polyOf F) (linearPolyMap M))
    (totalDegree_compPoly_linearPolyMap_le F M)

/-- Definitional expansion of `compLinearOmega`. -/
theorem compLinearOmega_def {n d : ℕ} (F : OmegaSpace n d) (M : Fin n × Fin n → ℂ) :
    compLinearOmega F M =
      ofPoly d (MvPolynomial.compPoly (polyOf F) (linearPolyMap M))
        (totalDegree_compPoly_linearPolyMap_le F M) := by
  rfl

@[simp]
theorem polyOf_compLinearOmega {n d : ℕ} (F : OmegaSpace n d) (M : Fin n × Fin n → ℂ) :
    polyOf (compLinearOmega F M) = MvPolynomial.compPoly (polyOf F) (linearPolyMap M) :=
  polyOf_ofPoly _ _ _

@[simp]
theorem evalOmega_compLinearOmega {n d : ℕ} (F : OmegaSpace n d) (M : Fin n × Fin n → ℂ)
    (x : Fin n → ℂ) :
    evalOmega (compLinearOmega F M) x = evalOmega F (fun i ↦ ∑ j : Fin n, M (i, j) * x j) := by
  funext k
  have hev : (fun i ↦ MvPolynomial.eval x (linearPolyMap M i)) =
      fun i ↦ ∑ j : Fin n, M (i, j) * x j := funext fun i ↦ eval_linearPolyMap M x i
  rw [evalOmega_apply, polyOf_compLinearOmega, MvPolynomial.eval_compPoly, hev, evalOmega_apply]

/-- Polynomial in matrix entries `MvPolynomial (Fin n × Fin n) ℂ` giving the `p`-th coordinate of
`compLinearOmega F M`. -/
@[nolint defsWithUnderscore]
noncomputable def compLinearCoordPoly {n d : ℕ} (F : OmegaSpace n d) (p : BoundedPolyCoord n d) :
    MvPolynomial (Fin n × Fin n) ℂ :=
  (MvPolynomial.compPoly
    (fun i ↦ MvPolynomial.map MvPolynomial.C (polyOf F i))
    (fun i ↦ ∑ j : Fin n,
      MvPolynomial.C (MvPolynomial.X (R := ℂ) (i, j)) * MvPolynomial.X j)
    p.1).coeff p.2.1

/-- Definitional expansion of `compLinearCoordPoly`. -/
theorem compLinearCoordPoly_def {n d : ℕ} (F : OmegaSpace n d) (p : BoundedPolyCoord n d) :
    compLinearCoordPoly F p =
      (MvPolynomial.compPoly
        (fun i ↦ MvPolynomial.map MvPolynomial.C (polyOf F i))
        (fun i ↦ ∑ j : Fin n,
          MvPolynomial.C (MvPolynomial.X (R := ℂ) (i, j)) * MvPolynomial.X j)
        p.1).coeff p.2.1 := by
  rfl

@[simp, grind =]
theorem aeval_compLinearCoordPoly_apply {n d : ℕ} (F : OmegaSpace n d) (M : Fin n × Fin n → ℂ)
    (p : BoundedPolyCoord n d) :
    MvPolynomial.aeval M (compLinearCoordPoly F p) = compLinearOmega F M p := by
  have hC : ((MvPolynomial.aeval M).toRingHom.comp MvPolynomial.C) = RingHom.id ℂ := by
    ext c; simp
  have hlin : (fun j ↦ MvPolynomial.map (MvPolynomial.aeval M).toRingHom
      (∑ k : Fin n, MvPolynomial.C (MvPolynomial.X (R := ℂ) (j, k)) * MvPolynomial.X k)) =
      linearPolyMap M := by
    funext i; simp [linearPolyMap_apply]
  change (MvPolynomial.aeval M).toRingHom (compLinearCoordPoly F p) = _
  rw [compLinearCoordPoly_def, ← MvPolynomial.coeff_map, MvPolynomial.compPoly_apply,
    map_aeval_poly, MvPolynomial.map_map, hC, MvPolynomial.map_id, hlin]
  simp [compLinearOmega]

/-- Evaluating `compLinearCoordPoly F` coordinatewise at `M` recovers `compLinearOmega F M`. -/
theorem aeval_compLinearCoordPoly {n d : ℕ} (F : OmegaSpace n d) (M : Fin n × Fin n → ℂ) :
    (fun p ↦ MvPolynomial.aeval M (compLinearCoordPoly F p)) = compLinearOmega F M :=
  funext (aeval_compLinearCoordPoly_apply F M)

/-- For fixed `F : OmegaSpace n d`, `M ↦ compLinearOmega F M` is continuous for the classical affine
Zariski topologies. -/
theorem continuous_affineZariski_compLinearOmega {n d : ℕ} (F : OmegaSpace n d) :
    @Continuous (Fin n × Fin n → ℂ) (OmegaSpace n d)
      (AlgebraicGeometry.affineZariskiTopology ℂ (Fin n × Fin n))
      (AlgebraicGeometry.affineZariskiTopology ℂ (BoundedPolyCoord n d))
      (compLinearOmega F) := by
  have heq : compLinearOmega F = fun M p ↦ MvPolynomial.aeval M (compLinearCoordPoly F p) :=
    funext fun M ↦ (aeval_compLinearCoordPoly F M).symm
  rw [heq]
  exact AlgebraicGeometry.continuous_polynomialMap_affineZariski (compLinearCoordPoly F)

/-- For fixed `F : OmegaSpace n d`, `M ↦ compLinearOmega F M` is continuous in the Euclidean
product topology. -/
theorem continuous_compLinearOmega {n d : ℕ} (F : OmegaSpace n d) :
    Continuous (compLinearOmega F) := by
  refine continuous_pi fun p ↦ ?_
  have heq : (fun M : Fin n × Fin n → ℂ ↦ compLinearOmega F M p) =
      fun M ↦ MvPolynomial.aeval M (compLinearCoordPoly F p) :=
    funext fun M ↦ (aeval_compLinearCoordPoly_apply F M p).symm
  rw [heq]
  exact continuous_mvPolynomial_aeval_complex (compLinearCoordPoly F p)

@[simp]
theorem compLinearOmega_id {n d : ℕ} (F : OmegaSpace n d) :
    compLinearOmega F (idMat n) = F := by
  apply ext_polyOf; simp

/-- Right-composing `F ∈ XVar n d` with `M ∈ specialLinearSet ℂ n` stays in `XVar n d`. -/
theorem compLinearOmega_mem_XVar {n d : ℕ} {F : OmegaSpace n d} {M : Fin n × Fin n → ℂ}
    (hF : F ∈ XVar n d) (hM : M ∈ AlgebraicGeometry.specialLinearSet ℂ n) :
    compLinearOmega F M ∈ XVar n d := by
  rw [mem_XVar_iff, polyOf_compLinearOmega, MvPolynomial.det_jacobianMatrix_compPoly,
    mem_XVar_iff.mp hF, map_one, one_mul, det_jacobianMatrix_linearPolyMap,
    AlgebraicGeometry.mem_specialLinearSet_iff.mp hM, map_one]

/-- Right-composing `F ∈ AVar n d` with `M ∈ specialLinearSet ℂ n` stays in `AVar n d`. -/
theorem compLinearOmega_mem_AVar {n d : ℕ} {F : OmegaSpace n d} {M : Fin n × Fin n → ℂ}
    (hF : F ∈ AVar n d) (hM : M ∈ AlgebraicGeometry.specialLinearSet ℂ n) :
    compLinearOmega F M ∈ AVar n d := by
  have ⟨hFdet, hFinv⟩ := mem_AVar_iff.mp hF
  rw [mem_AVar_iff]
  refine ⟨mem_XVar_iff.mp (compLinearOmega_mem_XVar hFdet hM), ?_⟩
  rw [polyOf_compLinearOmega]
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ M (i, j)
  have hu : IsUnit A.det := (AlgebraicGeometry.mem_specialLinearSet_iff.mp hM) ▸ isUnit_one
  let Minv : Fin n × Fin n → ℂ := fun p ↦ A⁻¹ p.1 p.2
  have hcomp_lin : ∀ (N₁ N₂ : Fin n × Fin n → ℂ),
      MvPolynomial.compPoly (linearPolyMap N₁) (linearPolyMap N₂) =
        linearPolyMap fun p ↦
          ((Matrix.of fun i j ↦ N₁ (i, j)) * (Matrix.of fun i j ↦ N₂ (i, j))) p.1 p.2 := by
    intro N₁ N₂; funext i
    simp only [MvPolynomial.compPoly_apply, linearPolyMap_apply, map_sum, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, Finset.mul_sum,
      Matrix.mul_apply, Matrix.of_apply, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, ← MvPolynomial.C_mul]
  have hinvM : MvPolynomial.HasPolyInverse (linearPolyMap M) := by
    rw [MvPolynomial.hasPolyInverse_def]
    refine ⟨linearPolyMap Minv, (MvPolynomial.isPolyInverse_def _ _).mpr ⟨?_, ?_⟩⟩
    · rw [hcomp_lin]
      have hmul : (Matrix.of fun i j ↦ Minv (i, j)) * A = 1 := Matrix.nonsing_inv_mul A hu
      have heq : (fun p : Fin n × Fin n ↦ ((Matrix.of fun i j ↦ Minv (i, j)) * A) p.1 p.2) =
          idMat n := by
        rw [hmul]; rfl
      rw [heq, linearPolyMap_idMat]
    · rw [hcomp_lin]
      have hmul : A * (Matrix.of fun i j ↦ Minv (i, j)) = 1 := Matrix.mul_nonsing_inv A hu
      have heq : (fun p : Fin n × Fin n ↦ (A * (Matrix.of fun i j ↦ Minv (i, j))) p.1 p.2) =
          idMat n := by
        rw [hmul]; rfl
      rw [heq, linearPolyMap_idMat]
  exact hFinv.comp hinvM

/-- Pointwise Jacobian matrix at `0` of `compLinearOmega F M`. -/
theorem jacobiMatrixAt_polyOf_compLinearOmega_zero {n d : ℕ} (F : OmegaSpace n d)
    (M : Fin n × Fin n → ℂ) :
    TauCeti.jacobiMatrixAt (polyOf (compLinearOmega F M)) 0 =
      TauCeti.jacobiMatrixAt (polyOf F) 0 * Matrix.of fun i j ↦ M (i, j) := by
  rw [polyOf_compLinearOmega, MvPolynomial.jacobiMatrixAt_compPoly]
  have h0 : (fun i ↦ MvPolynomial.eval (0 : Fin n → ℂ) (linearPolyMap M i)) = 0 := by
    funext i; simp
  have hjacM : TauCeti.jacobiMatrixAt (linearPolyMap M) 0 = Matrix.of fun i j ↦ M (i, j) := by
    ext i j
    simp [TauCeti.jacobiMatrixAt_apply, linearPolyMap_apply, MvPolynomial.pderiv_X, Pi.single_apply]
  rw [h0, hjacM]

/-- Linear coordinate polynomials on `OmegaSpace n d` recovering `M` from `compLinearOmega F M` via
`(jacobiMatrixAt (polyOf F) 0)⁻¹ * jacobiMatrixAt (polyOf ·) 0` whenever `F ∈ XVar n d`. -/
@[nolint defsWithUnderscore]
noncomputable def compLinearRetractCoordPoly {n d : ℕ} (F : OmegaSpace n d)
    (p : Fin n × Fin n) : MvPolynomial (BoundedPolyCoord n d) ℂ :=
  if hd : 1 ≤ d then
    ∑ k : Fin n,
      MvPolynomial.C ((TauCeti.jacobiMatrixAt (polyOf F) 0)⁻¹ p.1 k) *
        MvPolynomial.X (k, ⟨Finsupp.single p.2 1, by simpa [Finsupp.degree_single] using hd⟩)
  else 0

/-- Definitional expansion of `compLinearRetractCoordPoly`. -/
theorem compLinearRetractCoordPoly_def {n d : ℕ} (F : OmegaSpace n d) (p : Fin n × Fin n) :
    compLinearRetractCoordPoly F p =
      if hd : 1 ≤ d then
        ∑ k : Fin n,
          MvPolynomial.C ((TauCeti.jacobiMatrixAt (polyOf F) 0)⁻¹ p.1 k) *
            MvPolynomial.X (k, ⟨Finsupp.single p.2 1, by simpa [Finsupp.degree_single] using hd⟩)
      else 0 := by
  rfl

/-- For every `F ∈ XVar n d`, `compLinearRetractCoordPoly F` is a global polynomial left-inverse to
`compLinearOmega F`. -/
theorem aeval_compLinearRetractCoordPoly {n d : ℕ} {F : OmegaSpace n d} (hF : F ∈ XVar n d)
    (M : Fin n × Fin n → ℂ) :
    (fun p ↦ MvPolynomial.aeval (compLinearOmega F M) (compLinearRetractCoordPoly F p)) = M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · funext p; exact Fin.elim0 p.1
  · have hd : 1 ≤ d := by
      by_contra hd0
      obtain rfl : d = 0 := by omega
      rw [XVar_zero_right_eq_empty hn] at hF
      exact hF
    let J₀ : Matrix (Fin n) (Fin n) ℂ := TauCeti.jacobiMatrixAt (polyOf F) 0
    have hu : IsUnit J₀.det := (det_jacobiMatrixAt_polyOf_eq_one hF 0) ▸ isUnit_one
    funext ⟨i, j⟩
    simp only [compLinearRetractCoordPoly, hd, ↓reduceDIte, map_sum, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
    have hlin_coeff : ∀ (G : OmegaSpace n d) (k : Fin n),
        G (k, ⟨Finsupp.single j 1, by simpa [Finsupp.degree_single] using hd⟩) =
          TauCeti.jacobiMatrixAt (polyOf G) 0 k j := fun G k ↦ by
      rw [TauCeti.jacobiMatrixAt_apply, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
        MvPolynomial.coeff_pderiv, zero_add]
      simpa using (coeff_polyOf_of_le k
        ⟨Finsupp.single j 1, by simpa [Finsupp.degree_single] using hd⟩).symm
    simp_rw [hlin_coeff (compLinearOmega F M)]
    change (J₀⁻¹ * TauCeti.jacobiMatrixAt (polyOf (compLinearOmega F M)) 0) i j = M (i, j)
    rw [jacobiMatrixAt_polyOf_compLinearOmega_zero, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul J₀ hu, Matrix.one_mul, Matrix.of_apply]

/-- For every `F ∈ XVar n d`, `compLinearOmega F` is injective on `Fin n × Fin n → ℂ`. -/
theorem compLinearOmega_injective {n d : ℕ} {F : OmegaSpace n d} (hF : F ∈ XVar n d) :
    Function.Injective (compLinearOmega F) :=
  Function.LeftInverse.injective
    (g := fun G p ↦ MvPolynomial.aeval G (compLinearRetractCoordPoly F p))
    (aeval_compLinearRetractCoordPoly hF)

end Papers.arxiv_2607_20597

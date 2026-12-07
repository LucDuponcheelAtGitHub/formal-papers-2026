module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Korda, "Lyapunov stability of
   polynomial vector fields is undecidable", arXiv:2609.22058 (v2),
   https://arxiv.org/abs/2609.22058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.Computability.EffectiveAlgebra.Polynomial.Multivariate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2609_22058.LyapunovLift

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Removing All Nonzero Equilibria by Rotating Frame

Formalization of Section 7 ("Removing all nonzero equilibria") of Milan Korda, *"Lyapunov stability
of polynomial vector fields is undecidable"* (`arXiv:2609.22058v2`), in Lean with standard
axioms.

## Main declarations

* **Even-dimension extension**: `halfDim`, `evenDim`, `uniqueEqDim`, `extendEvenPoly`,
  `isHomogeneous_extendEvenPoly`, `computable_extendEvenPoly`,
  `isLyapunovStable_polyField_extendEvenPoly_iff`.
* **Rotating symplectic frame**: `rotJFun`, `rotAFun`, `rotATransposeFun`, `rotJ`, `rotA`,
  `rotATranspose`, together with algebraic, orthogonality, and norm identities.
* **Unique-equilibrium polynomial vector field**: `uniqueEqPoly`, `isHomogeneous_uniqueEqPoly`,
  `computable_uniqueEqPoly`, `polyField_uniqueEqPoly_eq_zero_iff`,
  `preimage_zero_polyField_uniqueEqPoly`, `isLyapunovStable_uniqueEqPoly_iff`, and
  `unique_equilibrium_by_rotation`.
* **Invariant subspace periodicity**: `periodicSubspaceOrbit`,
  `isGlobalForwardODESol_periodicSubspaceOrbit`, `not_isLocallyAsymptoticallyStable_uniqueEqPoly`.
* **Witnesses**: `sampleUniqueEq_even_stable_witness`, `sampleUniqueEq_even_unstable_witness`,
  `sampleUniqueEq_odd_lift_witness`.

## Source correspondence

- `arnold_arxiv_v2.tex` (`arXiv:2609.22058v2`), Section 7:
  - `N_1 = 2 \lceil N_0 / 2 \rceil + 2`: `evenDim`, `uniqueEqDim`, `uniqueEqDim_eq_of_even`,
    `uniqueEqDim_eq_of_odd`.
  - Construction of `F_e` and `J, A, S`: `extendEvenPoly`, `rotJ`, `rotA`, `rotATranspose`,
    `uniqueEqPoly`.
  - Unique equilibrium, homogeneity, computability, and stability equivalence:
    `isHomogeneous_uniqueEqPoly`, `computable_uniqueEqPoly`,
    `preimage_zero_polyField_uniqueEqPoly`, `isLyapunovStable_uniqueEqPoly_iff`,
    `unique_equilibrium_by_rotation`.
  - Invariant subspace periodic orbits and failure of asymptotic stability:
    `periodicSubspaceOrbit`, `isGlobalForwardODESol_periodicSubspaceOrbit`,
    `not_isLocallyAsymptoticallyStable_uniqueEqPoly`.

-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_22058

/-! ### 1. Even-Dimension Extension `F_e` -/

section EvenExtension

/-- Half of the ceiling-even dimension `⌈N₀ / 2⌉ = (N₀ + 1) / 2`. -/
def halfDim (N₀ : ℕ) : ℕ := (N₀ + 1) / 2
theorem halfDim_def (N₀ : ℕ) : halfDim N₀ = (N₀ + 1) / 2 := rfl
/-- Smallest even integer `N_e = 2 * ⌈N₀ / 2⌉` above `N₀`. -/
def evenDim (N₀ : ℕ) : ℕ := 2 * halfDim N₀
theorem evenDim_def (N₀ : ℕ) : evenDim N₀ = 2 * halfDim N₀ := rfl
/-- Dimension `N₁ = 2 * ⌈N₀ / 2⌉ + 2` of the unique-equilibrium rotating vector field. -/
def uniqueEqDim (N₀ : ℕ) : ℕ := evenDim N₀ + 2
theorem uniqueEqDim_def (N₀ : ℕ) : uniqueEqDim N₀ = evenDim N₀ + 2 := rfl
/-- `N₀ ≤ evenDim N₀`. -/
theorem le_evenDim (N₀ : ℕ) : N₀ ≤ evenDim N₀ := by rw [evenDim_def, halfDim_def]; omega
/-- `evenDim N₀` is even. -/
theorem even_evenDim (N₀ : ℕ) : Even (evenDim N₀) := ⟨halfDim N₀, by rw [evenDim_def]; omega⟩
/-- If `N₀` is even then `evenDim N₀ = N₀`. -/
theorem evenDim_eq_self_of_even {N₀ : ℕ} (h : Even N₀) : evenDim N₀ = N₀ := by
  rcases h with ⟨k, rfl⟩; rw [evenDim_def, halfDim_def]; omega
/-- If `N₀` is odd then `evenDim N₀ = N₀ + 1`. -/
theorem evenDim_eq_succ_of_odd {N₀ : ℕ} (h : Odd N₀) : evenDim N₀ = N₀ + 1 := by
  rcases h with ⟨k, rfl⟩; rw [evenDim_def, halfDim_def]; omega
/-- For even `N₀`, `uniqueEqDim N₀ = N₀ + 2`. -/
theorem uniqueEqDim_eq_of_even {N₀ : ℕ} (h : Even N₀) : uniqueEqDim N₀ = N₀ + 2 := by
  rw [uniqueEqDim_def, evenDim_eq_self_of_even h]
/-- For odd `N₀`, `uniqueEqDim N₀ = N₀ + 3`. -/
theorem uniqueEqDim_eq_of_odd {N₀ : ℕ} (h : Odd N₀) : uniqueEqDim N₀ = N₀ + 3 := by
  rw [uniqueEqDim_def, evenDim_eq_succ_of_odd h]

/-- Even-dimensional polynomial extension `F_e` on `Fin (evenDim N₀)`: keeps the first `N₀`
components (variables renamed via `Fin.castLE`) and pads any added component with `0`. -/
noncomputable def extendEvenPoly {N₀ : ℕ} (F : Fin N₀ → MvPolynomial (Fin N₀) ℚ)
    (i : Fin (evenDim N₀)) : MvPolynomial (Fin (evenDim N₀)) ℚ :=
  if hi : i.val < N₀ then MvPolynomial.rename (Fin.castLE (le_evenDim N₀)) (F ⟨i.val, hi⟩)
  else 0
theorem extendEvenPoly_def {N₀ : ℕ} (F : Fin N₀ → MvPolynomial (Fin N₀) ℚ)
    (i : Fin (evenDim N₀)) :
    extendEvenPoly F i =
      if hi : i.val < N₀ then MvPolynomial.rename (Fin.castLE (le_evenDim N₀)) (F ⟨i.val, hi⟩)
      else 0 := rfl
@[simp, grind =] theorem extendEvenPoly_castLE {N₀ : ℕ}
    (F : Fin N₀ → MvPolynomial (Fin N₀) ℚ) (j : Fin N₀) :
    extendEvenPoly F (Fin.castLE (le_evenDim N₀) j) =
      MvPolynomial.rename (Fin.castLE (le_evenDim N₀)) (F j) := by
  rw [extendEvenPoly_def]; split_ifs with h <;> [rfl; exact absurd j.isLt h]
theorem extendEvenPoly_of_ge {N₀ : ℕ} (F : Fin N₀ → MvPolynomial (Fin N₀) ℚ)
    {i : Fin (evenDim N₀)} (hi : N₀ ≤ i.val) : extendEvenPoly F i = 0 := by
  rw [extendEvenPoly_def, dite_eq_right]; exact fun h ↦ (not_lt.mpr hi h).elim

/-- Homogeneity of degree `D₀` is preserved by `extendEvenPoly`. -/
theorem isHomogeneous_extendEvenPoly {N₀ D₀ : ℕ} {F : Fin N₀ → MvPolynomial (Fin N₀) ℚ}
    (hF : ∀ j, (F j).IsHomogeneous D₀) (i : Fin (evenDim N₀)) :
    (extendEvenPoly F i).IsHomogeneous D₀ := by
  rw [extendEvenPoly_def]; split_ifs with hi
  · exact (hF ⟨i.val, hi⟩).rename_isHomogeneous
  · exact MvPolynomial.isHomogeneous_zero _ _ D₀

private lemma isHomogeneous_aeval_smul {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {n : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous n)
    (c : S) (v : σ → S) :
    MvPolynomial.aeval (fun i ↦ c * v i) p = c ^ n * MvPolynomial.aeval v p := by
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ ih1 ih2 => simp only [map_add, ih1, ih2]; ring
  | monomial m r hm =>
    simp only [MvPolynomial.aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    rw [show ∑ i ∈ m.support, m i = n by simpa [Finsupp.weight_apply, Finsupp.sum] using hm]; ring

/-- Componentwise homogeneous polynomial fields define `IsHomogeneousField` on `EuclideanSpace`. -/
theorem isHomogeneousField_polyField_of_isHomogeneous {d D : ℕ}
    {P : Fin d → MvPolynomial (Fin d) ℚ} (hP : ∀ j, (P j).IsHomogeneous D) :
    IsHomogeneousField D (polyField P) := by
  rw [isHomogeneousField_def]; intro lam x; rw [polyField_def, polyField_def]
  ext i; exact isHomogeneous_aeval_smul (hP i) lam (WithLp.ofLp x)

private lemma computable_fin_curry {α σ : Type*} [Primcodable α] [Primcodable σ] {n : ℕ}
    {f : α → Fin n → σ} (hf : ∀ i : Fin n, Computable fun a ↦ f a i) : Computable f :=
  (Primrec.vector_get'.to_comp.comp (Computable.vector_ofFn hf)).of_eq fun a ↦ by ext i; simp

/-- `extendEvenPoly` is computable with respect to the canonical recursive `Primcodable` encoding
on `MvPolynomial (Fin n) ℚ`. -/
theorem computable_extendEvenPoly {N₀ : ℕ} : Computable (extendEvenPoly (N₀ := N₀)) := by
  refine computable_fin_curry fun i ↦ ?_
  by_cases hi : i.val < N₀
  · have hcoord : Computable fun F : Fin N₀ → MvPolynomial (Fin N₀) ℚ ↦ F ⟨i.val, hi⟩ :=
      Computable.fin_app.comp Computable.id (Computable.const (⟨i.val, hi⟩ : Fin N₀))
    exact ((MvPolynomial.computable_rename_fin (Fin.castLE (le_evenDim N₀))).comp hcoord).of_eq
      fun F ↦ by rw [extendEvenPoly_def, dite_eq_left hi]
  · exact (Computable.const (0 : MvPolynomial (Fin (evenDim N₀)) ℚ)).of_eq fun F ↦
      (extendEvenPoly_of_ge F (not_lt.mp hi)).symm

private def evenProj {N₀ : ℕ} (Y : EuclideanSpace ℝ (Fin (evenDim N₀))) :
    EuclideanSpace ℝ (Fin N₀) :=
  WithLp.toLp 2 fun j : Fin N₀ ↦ Y (Fin.castLE (le_evenDim N₀) j)
private def evenEmbed {N₀ : ℕ} (y : EuclideanSpace ℝ (Fin N₀)) :
    EuclideanSpace ℝ (Fin (evenDim N₀)) :=
  WithLp.toLp 2 fun i : Fin (evenDim N₀) ↦ if hi : i.val < N₀ then y ⟨i.val, hi⟩ else 0
private lemma evenProj_evenEmbed {N₀ : ℕ} (y : EuclideanSpace ℝ (Fin N₀)) :
    evenProj (evenEmbed y) = y := by ext j; simp [evenProj, evenEmbed]
private lemma sum_filter_lt_eq_sum_fin {N₀ : ℕ} (f : Fin (evenDim N₀) → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (evenDim N₀) ↦ i.val < N₀), f i =
      ∑ j : Fin N₀, f (Fin.castLE (le_evenDim N₀) j) := by
  rcases Nat.eq_zero_or_pos N₀ with rfl | hN₀
  · simp
  · symm; refine Finset.sum_nbij' (Fin.castLE (le_evenDim N₀))
      (fun i ↦ if hi : i.val < N₀ then ⟨i.val, hi⟩ else (⟨0, hN₀⟩ : Fin N₀))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun j _ ↦ by simp)
      (fun i hi ↦ by have hlt := (Finset.mem_filter.mp hi).2; ext; simp [hlt]) (fun _ _ ↦ rfl)
private lemma norm_sq_eq_evenProj_add_tail {N₀ : ℕ} (Y : EuclideanSpace ℝ (Fin (evenDim N₀))) :
    ‖Y‖ ^ 2 = ‖evenProj Y‖ ^ 2 +
      ∑ i ∈ Finset.univ.filter (fun i : Fin (evenDim N₀) ↦ ¬ i.val < N₀), Y i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (evenDim N₀) ↦ i.val < N₀)]
  simp only [Real.norm_eq_abs, sq_abs, evenProj, WithLp.ofLp_toLp]; rw [sum_filter_lt_eq_sum_fin]
private lemma norm_evenEmbed {N₀ : ℕ} (y : EuclideanSpace ℝ (Fin N₀)) : ‖evenEmbed y‖ = ‖y‖ := by
  have hsq : ‖evenEmbed y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_eq_evenProj_add_tail, evenProj_evenEmbed, Finset.sum_eq_zero fun i hi ↦ by
      simp [evenEmbed, (Finset.mem_filter.mp hi).2], add_zero]
  nlinarith [norm_nonneg (evenEmbed y), norm_nonneg y]
private lemma norm_evenProj_le {N₀ : ℕ} (Y : EuclideanSpace ℝ (Fin (evenDim N₀))) :
    ‖evenProj Y‖ ≤ ‖Y‖ := by
  have htail : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (evenDim N₀) ↦ ¬ i.val < N₀),
      Y i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [norm_sq_eq_evenProj_add_tail Y, norm_nonneg (evenProj Y), norm_nonneg Y]
private lemma polyField_extendEvenPoly_castLE {N₀ : ℕ}
    (F : Fin N₀ → MvPolynomial (Fin N₀) ℚ) (Y : EuclideanSpace ℝ (Fin (evenDim N₀)))
    (j : Fin N₀) :
    polyField (extendEvenPoly F) Y (Fin.castLE (le_evenDim N₀) j) =
      polyField F (evenProj Y) j := by
  rw [polyField_def, polyField_def]
  simp only [extendEvenPoly_castLE, MvPolynomial.aeval_rename]; rfl
private lemma polyField_extendEvenPoly_of_ge {N₀ : ℕ}
    (F : Fin N₀ → MvPolynomial (Fin N₀) ℚ) (Y : EuclideanSpace ℝ (Fin (evenDim N₀)))
    {i : Fin (evenDim N₀)} (hi : N₀ ≤ i.val) : polyField (extendEvenPoly F) Y i = 0 := by
  rw [polyField_def]; simp only [extendEvenPoly_of_ge F hi, map_zero]
private lemma polyField_extendEvenPoly_evenEmbed {N₀ : ℕ}
    (F : Fin N₀ → MvPolynomial (Fin N₀) ℚ) (y : EuclideanSpace ℝ (Fin N₀)) :
    polyField (extendEvenPoly F) (evenEmbed y) = evenEmbed (polyField F y) := by
  ext i; by_cases hi : i.val < N₀
  · have hi_eq : Fin.castLE (le_evenDim N₀) ⟨i.val, hi⟩ = i := Fin.ext rfl
    rw [← hi_eq, polyField_extendEvenPoly_castLE, evenProj_evenEmbed]; simp [evenEmbed, hi]
  · rw [polyField_extendEvenPoly_of_ge F _ (not_lt.mp hi)]; simp [evenEmbed, hi]

/-- Extending a homogeneous field `polyField F` to `evenDim N₀` preserves `IsHomogeneousField`. -/
theorem isHomogeneousField_extendEvenPoly {N₀ D₀ : ℕ}
    {F : Fin N₀ → MvPolynomial (Fin N₀) ℚ} (hF : IsHomogeneousField D₀ (polyField F)) :
    IsHomogeneousField D₀ (polyField (extendEvenPoly F)) := by
  rw [isHomogeneousField_def] at hF ⊢; intro lam Y; ext i
  by_cases hi : i.val < N₀
  · have hi_eq : Fin.castLE (le_evenDim N₀) ⟨i.val, hi⟩ = i := Fin.ext rfl
    have hproj : evenProj (lam • Y) = lam • evenProj Y := by ext j; simp [evenProj]
    rw [← hi_eq, polyField_extendEvenPoly_castLE, hproj, hF lam (evenProj Y),
      PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, polyField_extendEvenPoly_castLE]
  · rw [polyField_extendEvenPoly_of_ge F _ (not_lt.mp hi), PiLp.smul_apply,
      polyField_extendEvenPoly_of_ge F _ (not_lt.mp hi), smul_eq_mul, mul_zero]

private lemma hasDerivWithinAt_evenProj {N₀ : ℕ}
    {Y : ℝ → EuclideanSpace ℝ (Fin (evenDim N₀))} {Y' : EuclideanSpace ℝ (Fin (evenDim N₀))}
    {s : Set ℝ} {t : ℝ} (hY : HasDerivWithinAt Y Y' s t) :
    HasDerivWithinAt (fun u ↦ evenProj (Y u)) (evenProj Y') s t := by
  have hpi : HasDerivWithinAt (fun u (j : Fin N₀) ↦ Y u (Fin.castLE (le_evenDim N₀) j))
      (fun j : Fin N₀ ↦ Y' (Fin.castLE (le_evenDim N₀) j)) s t := by
    rw [hasDerivWithinAt_pi]; intro j
    simpa only [Function.comp_def, PiLp.proj_apply] using
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Y t) (Fin.castLE (le_evenDim N₀) j)).comp_hasDerivWithinAt
        t hY
  exact ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivWithinAt t hpi).congr_deriv rfl

private lemma hasDerivWithinAt_evenEmbed {N₀ : ℕ}
    {y : ℝ → EuclideanSpace ℝ (Fin N₀)} {y' : EuclideanSpace ℝ (Fin N₀)}
    {s : Set ℝ} {t : ℝ} (hy : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun u ↦ evenEmbed (y u)) (evenEmbed y') s t := by
  have hpi : HasDerivWithinAt
      (fun u (i : Fin (evenDim N₀)) ↦ if hi : i.val < N₀ then y u ⟨i.val, hi⟩ else 0)
      (fun i : Fin (evenDim N₀) ↦ if hi : i.val < N₀ then y' ⟨i.val, hi⟩ else 0) s t := by
    rw [hasDerivWithinAt_pi]; intro i; split_ifs with hi
    · simpa only [Function.comp_def, PiLp.proj_apply] using
        (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (y t) ⟨i.val, hi⟩).comp_hasDerivWithinAt t hy
    · exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  exact ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivWithinAt t hpi).congr_deriv rfl

private lemma tail_const_of_isLocalForwardODESol_extendEvenPoly {N₀ : ℕ}
    {F : Fin N₀ → MvPolynomial (Fin N₀) ℚ} {Y₀ : EuclideanSpace ℝ (Fin (evenDim N₀))} {T : ℝ}
    {Y : ℝ → EuclideanSpace ℝ (Fin (evenDim N₀))}
    (hY : ODE.IsLocalForwardODESol (polyField (extendEvenPoly F)) univ Y₀ T Y)
    {i : Fin (evenDim N₀)} (hi : ¬ i.val < N₀) {t : ℝ} (ht : t ∈ Icc 0 T) : Y t i = Y 0 i := by
  have hder : ∀ u ∈ Icc 0 T, HasDerivWithinAt (fun r ↦ Y r i) 0 (Icc 0 T) u := fun u hu ↦ by
    have hcomp := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Y u) i).comp_hasDerivWithinAt u
      (hY.hasDerivWithinAt hu)
    rwa [PiLp.proj_apply, polyField_extendEvenPoly_of_ge F (Y u) (not_lt.mp hi)] at hcomp
  simpa [norm_le_zero_iff, sub_eq_zero] using
    (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hder
      (fun _ _ ↦ by simp) ⟨le_rfl, hY.nonneg⟩ ht

/-- Lyapunov stability at the origin is preserved by the even-dimension extension
`extendEvenPoly`. -/
theorem isLyapunovStable_polyField_extendEvenPoly_iff {N₀ : ℕ}
    (F : Fin N₀ → MvPolynomial (Fin N₀) ℚ) :
    ODE.IsLyapunovStable (polyField (extendEvenPoly F)) 0 ↔
      ODE.IsLyapunovStable (polyField F) 0 := by
  rw [ODE.isLyapunovStable_iff, ODE.isLyapunovStable_iff]
  constructor
  · rintro ⟨hF0_e, hstab_e⟩; refine ⟨?_, fun ε hε ↦ ?_⟩
    · have h0 : evenEmbed (0 : EuclideanSpace ℝ (Fin N₀)) = 0 := by ext i; simp [evenEmbed]
      rw [← evenProj_evenEmbed (polyField F 0), ← polyField_extendEvenPoly_evenEmbed, h0, hF0_e]
      ext j; simp [evenProj]
    · obtain ⟨δ, hδ, hδ_e⟩ := hstab_e ε hε
      refine ⟨δ, hδ, fun T hT y hy hy0 t ht ↦ ?_⟩
      have hY : ODE.IsLocalForwardODESol (polyField (extendEvenPoly F)) univ
          (evenEmbed (y 0)) T (fun u ↦ evenEmbed (y u)) := by
        rw [ODE.isLocalForwardODESol_iff]
        refine ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun u hu ↦ ?_⟩
        rw [polyField_extendEvenPoly_evenEmbed]
        exact hasDerivWithinAt_evenEmbed (hy.hasDerivWithinAt hu)
      simpa [norm_evenEmbed] using hδ_e T hT (fun u ↦ evenEmbed (y u)) hY
        (by simpa [norm_evenEmbed] using hy0) t ht
  · rintro ⟨hF0, hstab⟩; refine ⟨?_, fun ε hε ↦ ?_⟩
    · have h0 : evenEmbed (0 : EuclideanSpace ℝ (Fin N₀)) = 0 := by ext i; simp [evenEmbed]
      rw [← h0, polyField_extendEvenPoly_evenEmbed, hF0]
    · obtain ⟨δ₁, hδ₁, hδ_f⟩ := hstab (ε / 2) (half_pos hε)
      refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun T hT Y hY hY0 t ht ↦ ?_⟩
      rw [sub_zero] at hY0 ⊢
      have hproj_sol : ODE.IsLocalForwardODESol (polyField F) univ (evenProj (Y 0)) T
          (fun u ↦ evenProj (Y u)) := by
        rw [ODE.isLocalForwardODESol_iff]
        refine ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun u hu ↦ ?_⟩
        have hcomp := hasDerivWithinAt_evenProj (hY.hasDerivWithinAt hu)
        have heq : evenProj (polyField (extendEvenPoly F) (Y u)) =
            polyField F (evenProj (Y u)) := by
          ext j; simp [evenProj, polyField_extendEvenPoly_castLE]
        rwa [heq] at hcomp
      have hproj_bd : ‖evenProj (Y t)‖ < ε / 2 := by
        have hinit : ‖evenProj (Y 0) - 0‖ < δ₁ := by
          rw [sub_zero]; exact (norm_evenProj_le (Y 0)).trans_lt (hY0.trans_le (min_le_left _ _))
        simpa only [sub_zero] using hδ_f T hT (fun u ↦ evenProj (Y u)) hproj_sol hinit t ht
      have htail_eq :
          ∑ i ∈ Finset.univ.filter (fun i : Fin (evenDim N₀) ↦ ¬ i.val < N₀), (Y t i) ^ 2 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (evenDim N₀) ↦ ¬ i.val < N₀), (Y 0 i) ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [tail_const_of_isLocalForwardODESol_extendEvenPoly hY (Finset.mem_filter.mp hi).2 ht]
      have htail_le :
          ∑ i ∈ Finset.univ.filter (fun i : Fin (evenDim N₀) ↦ ¬ i.val < N₀), (Y 0 i) ^ 2 ≤
            ‖Y 0‖ ^ 2 := by
        linarith [norm_sq_eq_evenProj_add_tail (Y 0), sq_nonneg (‖evenProj (Y 0)‖)]
      have hsq_lt : ‖Y t‖ ^ 2 < ε ^ 2 := by
        calc ‖Y t‖ ^ 2
            = ‖evenProj (Y t)‖ ^ 2 +
                ∑ i ∈ Finset.univ.filter (fun i : Fin (evenDim N₀) ↦ ¬ i.val < N₀),
                  (Y t i) ^ 2 := norm_sq_eq_evenProj_add_tail (Y t)
          _ ≤ ‖evenProj (Y t)‖ ^ 2 + ‖Y 0‖ ^ 2 := by linarith
          _ < (ε / 2) ^ 2 + (ε / 2) ^ 2 := add_lt_add
              (sq_lt_sq' (by linarith [norm_nonneg (evenProj (Y t))]) hproj_bd)
              (sq_lt_sq' (by linarith [norm_nonneg (Y 0)]) (hY0.trans_le (min_le_right _ _)))
          _ < ε ^ 2 := by nlinarith [hε]
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt

end EvenExtension

/-! ### 2. Symplectic Block Operator `J` and Rotating Linear Maps `A(a, b)` -/

section SymplecticRotation

/-- Coordinatewise action of the `2 × 2`-block symplectic matrix `J` on `Fin n → R`, mapping
`(v_{2r}, v_{2r+1})` to `(-v_{2r+1}, v_{2r})` (and `0` on an unmatched odd trailing index). -/
def rotJFun {R : Type*} [Zero R] [Neg R] {n : ℕ} (v : Fin n → R) (j : Fin n) : R :=
  if hj : j.val % 2 = 0 ∧ j.val + 1 < n then -v ⟨j.val + 1, hj.2⟩
  else if j.val % 2 = 1 then v ⟨j.val - 1, by omega⟩
  else 0

theorem rotJFun_def {R : Type*} [Zero R] [Neg R] {n : ℕ} (v : Fin n → R) (j : Fin n) :
    rotJFun v j =
      if hj : j.val % 2 = 0 ∧ j.val + 1 < n then -v ⟨j.val + 1, hj.2⟩
      else if j.val % 2 = 1 then v ⟨j.val - 1, by omega⟩
      else 0 := rfl

private def flipPair {n : ℕ} (j : Fin n) : Fin n :=
  if hj : j.val % 2 = 0 ∧ j.val + 1 < n then ⟨j.val + 1, hj.2⟩
  else if j.val % 2 = 1 then ⟨j.val - 1, by omega⟩ else j
private lemma flipPair_even {n : ℕ} {j : Fin n} (h : j.val % 2 = 0 ∧ j.val + 1 < n) :
    flipPair j = ⟨j.val + 1, h.2⟩ := by rw [flipPair, dite_eq_left h]
private lemma flipPair_odd {n : ℕ} {j : Fin n} (h1 : ¬ (j.val % 2 = 0 ∧ j.val + 1 < n))
    (h2 : j.val % 2 = 1) : flipPair j = ⟨j.val - 1, by omega⟩ := by
  rw [flipPair, dite_eq_right h1, ite_eq_left h2]
private lemma flipPair_last {n : ℕ} {j : Fin n} (h1 : ¬ (j.val % 2 = 0 ∧ j.val + 1 < n))
    (h2 : j.val % 2 ≠ 1) : flipPair j = j := by rw [flipPair, dite_eq_right h1, ite_eq_right h2]
private lemma rotJFun_even {R : Type*} [Zero R] [Neg R] {n : ℕ} (v : Fin n → R) {j : Fin n}
    (h : j.val % 2 = 0 ∧ j.val + 1 < n) : rotJFun v j = -v ⟨j.val + 1, h.2⟩ := by
  rw [rotJFun_def, dite_eq_left h]
private lemma rotJFun_odd {R : Type*} [Zero R] [Neg R] {n : ℕ} (v : Fin n → R) {j : Fin n}
    (h1 : ¬ (j.val % 2 = 0 ∧ j.val + 1 < n)) (h2 : j.val % 2 = 1) :
    rotJFun v j = v ⟨j.val - 1, by omega⟩ := by rw [rotJFun_def, dite_eq_right h1, ite_eq_left h2]
private lemma rotJFun_last {R : Type*} [Zero R] [Neg R] {n : ℕ} (v : Fin n → R) {j : Fin n}
    (h1 : ¬ (j.val % 2 = 0 ∧ j.val + 1 < n)) (h2 : j.val % 2 ≠ 1) : rotJFun v j = 0 := by
  rw [rotJFun_def, dite_eq_right h1, ite_eq_right h2]
private lemma flipPair_flipPair {n : ℕ} (j : Fin n) : flipPair (flipPair j) = j := by
  have hjlt : j.val < n := j.isLt
  by_cases h1 : j.val % 2 = 0 ∧ j.val + 1 < n
  · rw [flipPair_even h1, flipPair_odd (by dsimp; omega) (by dsimp; omega)]
    exact Fin.ext (Nat.add_sub_cancel j.val 1)
  · by_cases h2 : j.val % 2 = 1
    · rw [flipPair_odd h1 h2, flipPair_even (by dsimp; omega)]
      exact Fin.ext (Nat.sub_add_cancel (by omega))
    · rw [flipPair_last h1 h2, flipPair_last h1 h2]
private def flipPairEquiv (n : ℕ) : Equiv.Perm (Fin n) :=
  ⟨flipPair, flipPair, flipPair_flipPair, flipPair_flipPair⟩
/-- `rotJFun (rotJFun v) = -v` whenever `Even n`. -/
theorem rotJFun_rotJFun {R : Type*} [AddCommGroup R] {n : ℕ} (hn : Even n) (v : Fin n → R) :
    rotJFun (rotJFun v) = -v := by
  obtain ⟨m, rfl⟩ := hn; ext j; have hjlt : j.val < m + m := j.isLt
  by_cases h1 : j.val % 2 = 0 ∧ j.val + 1 < m + m
  · rw [rotJFun_even _ h1, rotJFun_odd _ (by dsimp; omega) (by dsimp; omega)]
    exact congrArg (fun k ↦ -v k) (Fin.ext (Nat.add_sub_cancel j.val 1))
  · have h2 : j.val % 2 = 1 := by omega
    rw [rotJFun_odd _ h1 h2, rotJFun_even _ (by dsimp; omega)]
    exact congrArg (fun k ↦ -v k) (Fin.ext (Nat.sub_add_cancel (by omega)))
/-- `rotJFun` preserves addition. -/
theorem rotJFun_add {R : Type*} [AddCommGroup R] {n : ℕ} (u v : Fin n → R) :
    rotJFun (u + v) = rotJFun u + rotJFun v := by
  ext j; simp only [rotJFun, Pi.add_apply]; split_ifs <;> [rw [neg_add]; rfl; rw [add_zero]]
/-- `rotJFun` preserves negation. -/
theorem rotJFun_neg {R : Type*} [AddCommGroup R] {n : ℕ} (v : Fin n → R) :
    rotJFun (-v) = -rotJFun v := by
  ext j; simp only [rotJFun, Pi.neg_apply]; split_ifs <;> simp
/-- `rotJFun` commutes with left scalar multiplication. -/
theorem rotJFun_smul {R : Type*} [Ring R] {n : ℕ} (c : R) (v : Fin n → R) :
    rotJFun (fun j ↦ c * v j) = fun j ↦ c * rotJFun v j := by
  ext j; simp only [rotJFun]; split_ifs <;> simp [mul_neg]
private lemma dotProduct_rotJFun_skew {R : Type*} [CommRing R] {n : ℕ} (hn : Even n)
    (u v : Fin n → R) :
    ∑ j : Fin n, u j * rotJFun v j = -∑ j : Fin n, rotJFun u j * v j := by
  obtain ⟨m, rfl⟩ := hn
  rw [← Equiv.sum_comp (flipPairEquiv (m + m)) (fun j ↦ u j * rotJFun v j),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjlt : j.val < m + m := j.isLt
  dsimp only [flipPairEquiv, Equiv.coe_fn_mk]
  by_cases h1 : j.val % 2 = 0 ∧ j.val + 1 < m + m
  · rw [flipPair_even h1, rotJFun_even _ h1, rotJFun_odd _ (by dsimp; omega) (by dsimp; omega)]
    have hj : (⟨(⟨j.val + 1, h1.2⟩ : Fin (m + m)).val - 1, by dsimp; omega⟩ : Fin (m + m)) = j :=
      Fin.ext (by simp)
    rw [hj]; ring
  · have h2 : j.val % 2 = 1 := by omega
    rw [flipPair_odd h1 h2, rotJFun_odd _ h1 h2, rotJFun_even _ (by dsimp; omega)]
    have hj : (⟨(⟨j.val - 1, by omega⟩ : Fin (m + m)).val + 1, by dsimp; omega⟩ : Fin (m + m)) =
        j := Fin.ext (by dsimp; omega)
    rw [hj]; ring
private lemma aeval_rotJFun {R S τ : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    (x : τ → S) (v : Fin n → MvPolynomial τ R) (j : Fin n) :
    MvPolynomial.aeval x (rotJFun v j) = rotJFun (fun k ↦ MvPolynomial.aeval x (v k)) j := by
  rw [rotJFun_def, rotJFun_def]; split_ifs <;> simp
/-- Coordinatewise rotating linear combination `rotAFun a b v = a * v + b * J v`. -/
def rotAFun {R : Type*} [Ring R] {n : ℕ} (a b : R) (v : Fin n → R) (j : Fin n) : R :=
  a * v j + b * rotJFun v j
theorem rotAFun_def {R : Type*} [Ring R] {n : ℕ} (a b : R) (v : Fin n → R) (j : Fin n) :
    rotAFun a b v j = a * v j + b * rotJFun v j := rfl
/-- Coordinatewise transpose-rotating linear combination `rotATransposeFun a b v = a * v - b * J v`.
-/
def rotATransposeFun {R : Type*} [Ring R] {n : ℕ} (a b : R) (v : Fin n → R) (j : Fin n) : R :=
  a * v j - b * rotJFun v j
theorem rotATransposeFun_def {R : Type*} [Ring R] {n : ℕ} (a b : R) (v : Fin n → R)
    (j : Fin n) : rotATransposeFun a b v j = a * v j - b * rotJFun v j := rfl
private lemma aeval_rotAFun {R S τ : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    (x : τ → S) (a b : MvPolynomial τ R) (v : Fin n → MvPolynomial τ R) (j : Fin n) :
    MvPolynomial.aeval x (rotAFun a b v j) =
      rotAFun (MvPolynomial.aeval x a) (MvPolynomial.aeval x b)
        (fun k ↦ MvPolynomial.aeval x (v k)) j := by
  rw [rotAFun_def, rotAFun_def, map_add, map_mul, map_mul, aeval_rotJFun]
private lemma aeval_rotATransposeFun {R S τ : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (x : τ → S) (a b : MvPolynomial τ R) (v : Fin n → MvPolynomial τ R) (j : Fin n) :
    MvPolynomial.aeval x (rotATransposeFun a b v j) =
      rotATransposeFun (MvPolynomial.aeval x a) (MvPolynomial.aeval x b)
        (fun k ↦ MvPolynomial.aeval x (v k)) j := by
  rw [rotATransposeFun_def, rotATransposeFun_def, map_sub, map_mul, map_mul, aeval_rotJFun]
private lemma norm_rotJFun_le {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (rotJFun (WithLp.ofLp v))‖ ≤ ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 (rotJFun (WithLp.ofLp v))‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [← Equiv.sum_comp (flipPairEquiv n) (fun j ↦ (WithLp.ofLp v j) ^ 2)]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    dsimp only [flipPairEquiv, Equiv.coe_fn_mk, WithLp.ofLp_toLp]
    by_cases h1 : j.val % 2 = 0 ∧ j.val + 1 < n
    · rw [flipPair_even h1, rotJFun_even _ h1, neg_sq]
    · by_cases h2 : j.val % 2 = 1
      · rw [flipPair_odd h1 h2, rotJFun_odd _ h1 h2]
      · rw [flipPair_last h1 h2, rotJFun_last _ h1 h2, zero_pow two_ne_zero]; exact sq_nonneg _
  nlinarith [norm_nonneg (WithLp.toLp 2 (rotJFun (WithLp.ofLp v))), norm_nonneg v]
private lemma norm_rotJFun_eq {n : ℕ} (hn : Even n) (v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (rotJFun (WithLp.ofLp v))‖ = ‖v‖ := by
  obtain ⟨m, rfl⟩ := hn
  have hsq : ‖WithLp.toLp 2 (rotJFun (WithLp.ofLp v))‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [← Equiv.sum_comp (flipPairEquiv (m + m)) (fun j ↦ (WithLp.ofLp v j) ^ 2)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjlt : j.val < m + m := j.isLt
    dsimp only [flipPairEquiv, Equiv.coe_fn_mk, WithLp.ofLp_toLp]
    by_cases h1 : j.val % 2 = 0 ∧ j.val + 1 < m + m
    · rw [flipPair_even h1, rotJFun_even _ h1, neg_sq]
    · have h2 : j.val % 2 = 1 := by omega
      rw [flipPair_odd h1 h2, rotJFun_odd _ h1 h2]
  nlinarith [norm_nonneg (WithLp.toLp 2 (rotJFun (WithLp.ofLp v))), norm_nonneg v]

/-- Continuous linear symplectic operator `J` on `EuclideanSpace ℝ (Fin n)` with `J² = -I` and
`Jᵀ = -J` when `Even n`. -/
noncomputable def rotJ {n : ℕ} : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (rotJFun (WithLp.ofLp v))
      map_add' := fun u v ↦ by ext j; exact congrFun (rotJFun_add (WithLp.ofLp u) (WithLp.ofLp v)) j
      map_smul' := fun c v ↦ by ext j; exact congrFun (rotJFun_smul c (WithLp.ofLp v)) j }
    1 (fun v ↦ by rw [one_mul]; exact norm_rotJFun_le v)

theorem rotJ_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    rotJ v = WithLp.toLp 2 (rotJFun (WithLp.ofLp v)) := rfl
@[simp, grind =] theorem rotJ_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    rotJ v j = rotJFun (WithLp.ofLp v) j := rfl
@[simp, grind =] theorem rotJ_rotJ {n : ℕ} (hn : Even n) (v : EuclideanSpace ℝ (Fin n)) :
    rotJ (rotJ v) = -v := by
  ext j; rw [rotJ_def, rotJ_def]; simpa using congrFun (rotJFun_rotJFun hn (WithLp.ofLp v)) j
@[simp, grind =] theorem norm_rotJ {n : ℕ} (hn : Even n) (v : EuclideanSpace ℝ (Fin n)) :
    ‖rotJ v‖ = ‖v‖ := by rw [rotJ_def]; exact norm_rotJFun_eq hn v
@[simp] theorem rotJ_eq_zero_iff {n : ℕ} (hn : Even n) (v : EuclideanSpace ℝ (Fin n)) :
    rotJ v = 0 ↔ v = 0 := by rw [← norm_eq_zero, norm_rotJ hn, norm_eq_zero]

/-- Skew-symmetry `⟪rotJ u, v⟫ = -⟪u, rotJ v⟫` for even `n`. -/
theorem inner_rotJ_left {n : ℕ} (hn : Even n) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪rotJ u, v⟫ = -⟪u, rotJ v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rotJ_apply]
  linarith [dotProduct_rotJFun_skew hn (WithLp.ofLp v) (WithLp.ofLp u)]

@[simp, grind =] theorem inner_rotJ_self {n : ℕ} (hn : Even n) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, rotJ v⟫ = 0 := by
  have h : ⟪rotJ v, v⟫ = -⟪v, rotJ v⟫ := inner_rotJ_left hn v v
  rw [real_inner_comm] at h; linarith

/-- Rotating linear operator `A(a, b) v = a • v + b • rotJ v` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def rotA {n : ℕ} (a b : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := a • v + b • rotJ v
theorem rotA_def {n : ℕ} (a b : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    rotA a b v = a • v + b • rotJ v := rfl
@[simp, grind =] theorem rotA_apply {n : ℕ} (a b : ℝ) (v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    rotA a b v j = rotAFun a b (WithLp.ofLp v) j := by simp [rotA_def, rotAFun_def]

/-- Transpose-rotating operator `A(a, b)ᵀ v = a • v - b • rotJ v` on `EuclideanSpace ℝ (Fin n)`.
-/
noncomputable def rotATranspose {n : ℕ} (a b : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := a • v - b • rotJ v
theorem rotATranspose_def {n : ℕ} (a b : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    rotATranspose a b v = a • v - b • rotJ v := rfl
@[simp, grind =] theorem rotATranspose_apply {n : ℕ} (a b : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    rotATranspose a b v j = rotATransposeFun a b (WithLp.ofLp v) j := by
  simp [rotATranspose_def, rotATransposeFun_def]

@[simp] theorem rotA_zero_zero {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : rotA 0 0 v = 0 := by
  simp [rotA_def]
@[simp] theorem rotATranspose_zero_zero {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    rotATranspose 0 0 v = 0 := by simp [rotATranspose_def]

/-- Orthogonal composition identity `rotA a b (rotATranspose a b v) = (a^2 + b^2) • v`. -/
theorem rotA_rotATranspose {n : ℕ} (hn : Even n) (a b : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    rotA a b (rotATranspose a b v) = (a ^ 2 + b ^ 2) • v := by
  simp only [rotA_def, rotATranspose_def, map_sub, map_smul, rotJ_rotJ hn, smul_sub, smul_smul,
    smul_neg, sub_neg_eq_add]; module
/-- Orthogonal composition identity `rotATranspose a b (rotA a b v) = (a^2 + b^2) • v`. -/
theorem rotATranspose_rotA {n : ℕ} (hn : Even n) (a b : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    rotATranspose a b (rotA a b v) = (a ^ 2 + b ^ 2) • v := by
  simp only [rotA_def, rotATranspose_def, map_add, map_smul, rotJ_rotJ hn, smul_add, smul_smul,
    smul_neg]; module
/-- Action of `rotJ` on `rotA a b v`. -/
theorem rotJ_rotA {n : ℕ} (hn : Even n) (a b : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    rotJ (rotA a b v) = a • rotJ v - b • v := by
  simp only [rotA_def, map_add, map_smul, rotJ_rotJ hn, smul_neg, ← sub_eq_add_neg]
/-- Squared norm identity `‖rotA a b v‖^2 = (a^2 + b^2) * ‖v‖^2`. -/
theorem norm_sq_rotA {n : ℕ} (hn : Even n) (a b : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖rotA a b v‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, rotA_def]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_self_eq_norm_sq, norm_rotJ hn, inner_rotJ_self hn,
    show ⟪rotJ v, v⟫ = 0 by rw [real_inner_comm, inner_rotJ_self hn]]; ring
/-- Squared norm identity `‖rotATranspose a b v‖^2 = (a^2 + b^2) * ‖v‖^2`. -/
theorem norm_sq_rotATranspose {n : ℕ} (hn : Even n) (a b : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖rotATranspose a b v‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, rotATranspose_def]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_self_eq_norm_sq, norm_rotJ hn, inner_rotJ_self hn,
    show ⟪rotJ v, v⟫ = 0 by rw [real_inner_comm, inner_rotJ_self hn]]; ring

end SymplecticRotation

/-! ### 3. The Unique-Equilibrium Polynomial Vector Field `uniqueEqPoly` -/

section UniqueEquilibriumField

/-- Index embedding of the `X` block into `Fin (uniqueEqDim N₀)`. -/
def idxX {N₀ : ℕ} (j : Fin (evenDim N₀)) : Fin (uniqueEqDim N₀) := j.castSucc.castSucc
/-- Index of the rotating scalar coordinate `a` in `Fin (uniqueEqDim N₀)`. -/
def idxA (N₀ : ℕ) : Fin (uniqueEqDim N₀) := (Fin.last (evenDim N₀)).castSucc
/-- Index of the rotating scalar coordinate `b` in `Fin (uniqueEqDim N₀)`. -/
def idxB (N₀ : ℕ) : Fin (uniqueEqDim N₀) := Fin.last (evenDim N₀ + 1)
theorem idxX_def {N₀ : ℕ} (j : Fin (evenDim N₀)) : idxX j = j.castSucc.castSucc := rfl
theorem idxA_def (N₀ : ℕ) : idxA N₀ = (Fin.last (evenDim N₀)).castSucc := rfl
theorem idxB_def (N₀ : ℕ) : idxB N₀ = Fin.last (evenDim N₀ + 1) := rfl
@[simp] theorem idxX_val {N₀ : ℕ} (j : Fin (evenDim N₀)) : (idxX j).val = j.val := rfl
@[simp] theorem idxA_val (N₀ : ℕ) : (idxA N₀).val = evenDim N₀ := rfl
@[simp] theorem idxB_val (N₀ : ℕ) : (idxB N₀).val = evenDim N₀ + 1 := rfl
/-- Extract the `X` block from `Z : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))`. -/
def splitX {N₀ : ℕ} (Z : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))) :
    EuclideanSpace ℝ (Fin (evenDim N₀)) := WithLp.toLp 2 fun j : Fin (evenDim N₀) ↦ Z (idxX j)
/-- Extract the scalar `a` coordinate from `Z : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))`. -/
def splitA {N₀ : ℕ} (Z : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))) : ℝ := Z (idxA N₀)
/-- Extract the scalar `b` coordinate from `Z : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))`. -/
def splitB {N₀ : ℕ} (Z : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))) : ℝ := Z (idxB N₀)
/-- Assemble `(X, a, b)` into `EuclideanSpace ℝ (Fin (uniqueEqDim N₀))`. -/
def joinZ {N₀ : ℕ} (X : EuclideanSpace ℝ (Fin (evenDim N₀))) (a b : ℝ) :
    EuclideanSpace ℝ (Fin (uniqueEqDim N₀)) :=
  WithLp.toLp 2 fun i : Fin (uniqueEqDim N₀) ↦
    if hi : i.val < evenDim N₀ then X ⟨i.val, hi⟩ else if i.val = evenDim N₀ then a else b
theorem splitX_def {N₀ : ℕ} (Z : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))) :
    splitX Z = WithLp.toLp 2 fun j : Fin (evenDim N₀) ↦ Z (idxX j) := rfl
theorem splitA_def {N₀ : ℕ} (Z : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))) :
    splitA Z = Z (idxA N₀) := rfl
theorem splitB_def {N₀ : ℕ} (Z : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))) :
    splitB Z = Z (idxB N₀) := rfl
theorem joinZ_def {N₀ : ℕ} (X : EuclideanSpace ℝ (Fin (evenDim N₀))) (a b : ℝ) :
    joinZ X a b = WithLp.toLp 2 fun i : Fin (uniqueEqDim N₀) ↦
      if hi : i.val < evenDim N₀ then X ⟨i.val, hi⟩ else if i.val = evenDim N₀ then a else b := rfl
@[simp, grind =] theorem splitX_joinZ {N₀ : ℕ} (X : EuclideanSpace ℝ (Fin (evenDim N₀)))
    (a b : ℝ) : splitX (joinZ X a b) = X := by ext j; simp [splitX, joinZ]
@[simp, grind =] theorem splitA_joinZ {N₀ : ℕ} (X : EuclideanSpace ℝ (Fin (evenDim N₀)))
    (a b : ℝ) : splitA (joinZ X a b) = a := by simp [splitA, joinZ]
@[simp, grind =] theorem splitB_joinZ {N₀ : ℕ} (X : EuclideanSpace ℝ (Fin (evenDim N₀)))
    (a b : ℝ) : splitB (joinZ X a b) = b := by simp [splitB, joinZ]
@[simp, grind =] theorem joinZ_split {N₀ : ℕ} (Z : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))) :
    joinZ (splitX Z) (splitA Z) (splitB Z) = Z := by
  ext i; simp only [joinZ, splitX, splitA, splitB, WithLp.ofLp_toLp]
  by_cases hi : i.val < evenDim N₀
  · rw [dite_eq_left hi]; rfl
  · rw [dite_eq_right hi]
    by_cases hA : i.val = evenDim N₀
    · rw [ite_eq_left hA]; exact congrArg (WithLp.ofLp Z) (Fin.ext (by simp [hA]))
    · rw [ite_eq_right hA]
      have hilt : i.val < evenDim N₀ + 2 := i.isLt
      exact congrArg (WithLp.ofLp Z) (Fin.ext (by dsimp [idxB]; omega))
@[simp] theorem joinZ_zero {N₀ : ℕ} : joinZ (0 : EuclideanSpace ℝ (Fin (evenDim N₀))) 0 0 = 0 := by
  ext i; simp only [joinZ, WithLp.ofLp_toLp, PiLp.zero_apply]; split_ifs <;> rfl
/-- Squared norm decomposition `‖Z‖^2 = ‖splitX Z‖^2 + splitA Z ^ 2 + splitB Z ^ 2`. -/
theorem norm_sq_eq_split {N₀ : ℕ} (Z : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))) :
    ‖Z‖ ^ 2 = ‖splitX Z‖ ^ 2 + splitA Z ^ 2 + splitB Z ^ 2 := by
  let f : Fin (evenDim N₀ + 2) → ℝ := fun i ↦ ‖Z i‖ ^ 2
  have hsum : ∑ i : Fin (evenDim N₀ + 2), f i =
      (∑ j : Fin (evenDim N₀), f (idxX j)) + f (idxA N₀) + f (idxB N₀) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  change ∑ i : Fin (evenDim N₀ + 2), f i = _
  rw [hsum]; simp only [f, splitX, splitA, splitB, idxX, idxA, idxB, WithLp.ofLp_toLp,
    Real.norm_eq_abs, sq_abs]
/-- Squared norm of `joinZ X a b`. -/
theorem norm_sq_joinZ {N₀ : ℕ} (X : EuclideanSpace ℝ (Fin (evenDim N₀))) (a b : ℝ) :
    ‖joinZ X a b‖ ^ 2 = ‖X‖ ^ 2 + a ^ 2 + b ^ 2 := by
  rw [norm_sq_eq_split, splitX_joinZ, splitA_joinZ, splitB_joinZ]
/-- Characterization of `Z = 0` in terms of its `(X, a, b)` components. -/
theorem eq_zero_iff_split {N₀ : ℕ} (Z : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))) :
    Z = 0 ↔ splitX Z = 0 ∧ splitA Z = 0 ∧ splitB Z = 0 := by
  refine ⟨fun h ↦ by subst h; refine ⟨?_, rfl, rfl⟩; ext; simp [splitX],
    fun ⟨hX, hA, hB⟩ ↦ by rw [← joinZ_split Z, hX, hA, hB, joinZ_zero]⟩

/-- The unique-equilibrium polynomial vector field `mathcal F` of degree `2 * D₀ + 1` in
`N₁ = 2 * ⌈N₀ / 2⌉ + 2` variables associated with `F`. -/
noncomputable def uniqueEqPoly {N₀ : ℕ} (D₀ : ℕ)
    (F : Fin N₀ → MvPolynomial (Fin N₀) ℚ) (i : Fin (uniqueEqDim N₀)) :
    MvPolynomial (Fin (uniqueEqDim N₀)) ℚ :=
  let S := ∑ r : Fin (uniqueEqDim N₀), MvPolynomial.X (R := ℚ) r ^ 2
  let Xv : Fin (evenDim N₀) → MvPolynomial (Fin (uniqueEqDim N₀)) ℚ :=
    fun j ↦ MvPolynomial.X (idxX j)
  let a : MvPolynomial (Fin (uniqueEqDim N₀)) ℚ := MvPolynomial.X (idxA N₀)
  let b : MvPolynomial (Fin (uniqueEqDim N₀)) ℚ := MvPolynomial.X (idxB N₀)
  let FeZ : Fin (evenDim N₀) → MvPolynomial (Fin (uniqueEqDim N₀)) ℚ :=
    fun k ↦ MvPolynomial.aeval (rotATransposeFun a b Xv) (extendEvenPoly F k)
  if hi : i.val < evenDim N₀ then S ^ D₀ * rotJFun Xv ⟨i.val, hi⟩ + rotAFun a b FeZ ⟨i.val, hi⟩
  else if i.val = evenDim N₀ then -S ^ D₀ * b
  else S ^ D₀ * a

theorem uniqueEqPoly_def {N₀ : ℕ} (D₀ : ℕ) (F : Fin N₀ → MvPolynomial (Fin N₀) ℚ)
    (i : Fin (uniqueEqDim N₀)) :
    uniqueEqPoly D₀ F i =
      let S := ∑ r : Fin (uniqueEqDim N₀), MvPolynomial.X (R := ℚ) r ^ 2
      let Xv : Fin (evenDim N₀) → MvPolynomial (Fin (uniqueEqDim N₀)) ℚ :=
        fun j ↦ MvPolynomial.X (idxX j)
      let a : MvPolynomial (Fin (uniqueEqDim N₀)) ℚ := MvPolynomial.X (idxA N₀)
      let b : MvPolynomial (Fin (uniqueEqDim N₀)) ℚ := MvPolynomial.X (idxB N₀)
      let FeZ : Fin (evenDim N₀) → MvPolynomial (Fin (uniqueEqDim N₀)) ℚ :=
        fun k ↦ MvPolynomial.aeval (rotATransposeFun a b Xv) (extendEvenPoly F k)
      if hi : i.val < evenDim N₀ then S ^ D₀ * rotJFun Xv ⟨i.val, hi⟩ + rotAFun a b FeZ ⟨i.val, hi⟩
      else if i.val = evenDim N₀ then -S ^ D₀ * b
      else S ^ D₀ * a := rfl

private lemma isHomogeneous_rotJFun_of_isHomogeneous {n m D : ℕ}
    {v : Fin m → MvPolynomial (Fin n) ℚ} (hv : ∀ j, (v j).IsHomogeneous D) (j : Fin m) :
    (rotJFun v j).IsHomogeneous D := by
  rw [rotJFun_def]; split_ifs
  · exact (hv _).neg
  · exact hv _
  · exact MvPolynomial.isHomogeneous_zero _ _ D

/-- Every component of `uniqueEqPoly D₀ F` is homogeneous of degree `2 * D₀ + 1` whenever every
component of `F` is homogeneous of degree `D₀`. -/
theorem isHomogeneous_uniqueEqPoly {N₀ D₀ : ℕ} {F : Fin N₀ → MvPolynomial (Fin N₀) ℚ}
    (hF : ∀ j, (F j).IsHomogeneous D₀) (i : Fin (uniqueEqDim N₀)) :
    (uniqueEqPoly D₀ F i).IsHomogeneous (2 * D₀ + 1) := by
  let S := ∑ r : Fin (uniqueEqDim N₀), MvPolynomial.X (R := ℚ) r ^ 2
  let Xv : Fin (evenDim N₀) → MvPolynomial (Fin (uniqueEqDim N₀)) ℚ :=
    fun j ↦ MvPolynomial.X (idxX j)
  let a : MvPolynomial (Fin (uniqueEqDim N₀)) ℚ := MvPolynomial.X (idxA N₀)
  let b : MvPolynomial (Fin (uniqueEqDim N₀)) ℚ := MvPolynomial.X (idxB N₀)
  have hS_pow : (S ^ D₀).IsHomogeneous (2 * D₀) := (MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ ↦
    MvPolynomial.isHomogeneous_X_pow (R := ℚ) r 2).pow D₀
  have hXv : ∀ j : Fin (evenDim N₀), (Xv j).IsHomogeneous 1 := fun j ↦
    MvPolynomial.isHomogeneous_X ℚ (idxX j)
  have hA : a.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℚ (idxA N₀)
  have hB : b.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℚ (idxB N₀)
  have hZvec : ∀ k : Fin (evenDim N₀), (rotATransposeFun a b Xv k).IsHomogeneous 2 := fun k ↦ by
    rw [rotATransposeFun_def]
    exact (hA.mul (hXv k)).sub (hB.mul (isHomogeneous_rotJFun_of_isHomogeneous hXv k))
  have hFeZ : ∀ k : Fin (evenDim N₀),
      (MvPolynomial.aeval (rotATransposeFun a b Xv) (extendEvenPoly F k)).IsHomogeneous
        (2 * D₀) := fun k ↦ (isHomogeneous_extendEvenPoly hF k).aeval _ hZvec
  rw [uniqueEqPoly_def]; split_ifs with hi hAi
  · have ht1 := hS_pow.mul (isHomogeneous_rotJFun_of_isHomogeneous hXv ⟨i.val, hi⟩)
    have ht2 : (rotAFun a b
        (fun k ↦ MvPolynomial.aeval (rotATransposeFun a b Xv) (extendEvenPoly F k))
        ⟨i.val, hi⟩).IsHomogeneous (2 * D₀ + 1) := by
      rw [rotAFun_def, show 2 * D₀ + 1 = 1 + 2 * D₀ by omega]
      exact (hA.mul (hFeZ ⟨i.val, hi⟩)).add
        (hB.mul (isHomogeneous_rotJFun_of_isHomogeneous hFeZ ⟨i.val, hi⟩))
    exact ht1.add ht2
  · exact (hS_pow.neg).mul hB
  · exact hS_pow.mul hA

/-- The polynomial construction `uniqueEqPoly D₀` is computable over `ℚ`. -/
theorem computable_uniqueEqPoly {N₀ D₀ : ℕ} : Computable (uniqueEqPoly (N₀ := N₀) D₀) := by
  let S := ∑ r : Fin (uniqueEqDim N₀), MvPolynomial.X (R := ℚ) r ^ 2
  let Xv : Fin (evenDim N₀) → MvPolynomial (Fin (uniqueEqDim N₀)) ℚ :=
    fun j ↦ MvPolynomial.X (idxX j)
  let a : MvPolynomial (Fin (uniqueEqDim N₀)) ℚ := MvPolynomial.X (idxA N₀)
  let b : MvPolynomial (Fin (uniqueEqDim N₀)) ℚ := MvPolynomial.X (idxB N₀)
  refine computable_fin_curry fun i ↦ ?_
  by_cases hi : i.val < evenDim N₀
  · have hFeZ : ∀ k : Fin (evenDim N₀),
        Computable fun F : Fin N₀ → MvPolynomial (Fin N₀) ℚ ↦
          MvPolynomial.aeval (rotATransposeFun a b Xv) (extendEvenPoly F k) := fun k ↦ by
      have heval : Computable fun p : MvPolynomial (Fin (evenDim N₀)) ℚ ↦
          MvPolynomial.eval₂ MvPolynomial.C (rotATransposeFun a b Xv) p :=
        (MvPolynomial.computable₂_eval₂_fin (evenDim N₀)
          (MvPolynomial.computable_C_fin (uniqueEqDim N₀))).comp
          (Computable.const (rotATransposeFun a b Xv)) Computable.id
      exact (heval.comp (Computable.fin_app.comp computable_extendEvenPoly
        (Computable.const k))).of_eq fun F ↦ by
          simp [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]
    have hrotJ_FeZ : Computable fun F : Fin N₀ → MvPolynomial (Fin N₀) ℚ ↦
        rotJFun (fun k ↦ MvPolynomial.aeval (rotATransposeFun a b Xv) (extendEvenPoly F k))
          ⟨i.val, hi⟩ := by
      dsimp only [rotJFun]; split_ifs
      · exact (hFeZ _).neg
      · exact hFeZ _
      · exact Computable.const 0
    have hrotA_FeZ : Computable fun F : Fin N₀ → MvPolynomial (Fin N₀) ℚ ↦
        rotAFun a b (fun k ↦ MvPolynomial.aeval (rotATransposeFun a b Xv) (extendEvenPoly F k))
          ⟨i.val, hi⟩ := by
      simp only [rotAFun_def]
      exact ((Computable.const a).mul (hFeZ ⟨i.val, hi⟩)).add ((Computable.const b).mul hrotJ_FeZ)
    exact ((Computable.const (S ^ D₀ * rotJFun Xv ⟨i.val, hi⟩)).add hrotA_FeZ).of_eq fun F ↦ by
      rw [uniqueEqPoly_def]; dsimp only; rw [dite_eq_left hi]
  · by_cases hAi : i.val = evenDim N₀
    · exact (Computable.const (-S ^ D₀ * b)).of_eq fun F ↦ by
        rw [uniqueEqPoly_def]; dsimp only; rw [dite_eq_right hi, ite_eq_left hAi]
    · exact (Computable.const (S ^ D₀ * a)).of_eq fun F ↦ by
        rw [uniqueEqPoly_def]; dsimp only; rw [dite_eq_right hi, ite_eq_right hAi]

private lemma aeval_sum_sq_eq_norm_sq {N₀ : ℕ} (Z : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))) :
    MvPolynomial.aeval (WithLp.ofLp Z)
        (∑ r : Fin (uniqueEqDim N₀), (MvPolynomial.X (R := ℚ) r) ^ 2) = ‖Z‖ ^ 2 := by
  rw [map_sum, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; simp [Real.norm_eq_abs, sq_abs]
private lemma aeval_aeval_comp {σ τ : Type*} (z : τ → ℝ) (g : σ → MvPolynomial τ ℚ)
    (p : MvPolynomial σ ℚ) :
    MvPolynomial.aeval z (MvPolynomial.aeval g p) =
      MvPolynomial.aeval (fun k ↦ MvPolynomial.aeval z (g k)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p a hp => simp only [map_mul, MvPolynomial.aeval_X, hp]
private lemma aeval_FeZ {N₀ : ℕ} (F : Fin N₀ → MvPolynomial (Fin N₀) ℚ)
    (Z : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))) (k : Fin (evenDim N₀)) :
    MvPolynomial.aeval (WithLp.ofLp Z)
        (MvPolynomial.aeval
          (rotATransposeFun (MvPolynomial.X (R := ℚ) (idxA N₀))
            (MvPolynomial.X (R := ℚ) (idxB N₀)) (fun j ↦ MvPolynomial.X (R := ℚ) (idxX j)))
          (extendEvenPoly F k)) =
      polyField (extendEvenPoly F) (rotATranspose (splitA Z) (splitB Z) (splitX Z)) k := by
  rw [aeval_aeval_comp, polyField_def]
  have harg : (fun m ↦ MvPolynomial.aeval (WithLp.ofLp Z)
      (rotATransposeFun (MvPolynomial.X (R := ℚ) (idxA N₀)) (MvPolynomial.X (R := ℚ) (idxB N₀))
        (fun j ↦ MvPolynomial.X (R := ℚ) (idxX j)) m)) =
      WithLp.ofLp (rotATranspose (splitA Z) (splitB Z) (splitX Z)) := by
    ext m; rw [aeval_rotATransposeFun]
    simp only [MvPolynomial.aeval_X, splitA_def, splitB_def, rotATranspose_apply]; rfl
  rw [harg]
private lemma polyField_uniqueEqPoly_splitX {N₀ D₀ : ℕ}
    (F : Fin N₀ → MvPolynomial (Fin N₀) ℚ) (Z : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))) :
    splitX (polyField (uniqueEqPoly D₀ F) Z) =
      (‖Z‖ ^ 2) ^ D₀ • rotJ (splitX Z) +
        rotA (splitA Z) (splitB Z)
          (polyField (extendEvenPoly F) (rotATranspose (splitA Z) (splitB Z) (splitX Z))) := by
  ext j; rw [splitX_def]; dsimp only [WithLp.ofLp_toLp]; rw [polyField_def]; dsimp only
  rw [uniqueEqPoly_def]; dsimp only
  rw [dite_eq_left (by simp : (idxX j).val < evenDim N₀), map_add, map_mul, map_pow,
    aeval_sum_sq_eq_norm_sq, aeval_rotJFun, aeval_rotAFun]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rotJ_apply, rotA_apply, rotAFun_def,
    MvPolynomial.aeval_X, splitA_def, splitB_def]
  have hfe : (fun k ↦ MvPolynomial.aeval (WithLp.ofLp Z)
      (MvPolynomial.aeval
        (rotATransposeFun (MvPolynomial.X (R := ℚ) (idxA N₀))
          (MvPolynomial.X (R := ℚ) (idxB N₀)) (fun m ↦ MvPolynomial.X (R := ℚ) (idxX m)))
        (extendEvenPoly F k))) =
      WithLp.ofLp (polyField (extendEvenPoly F)
        (rotATranspose (splitA Z) (splitB Z) (splitX Z))) := by
    ext k; exact aeval_FeZ F Z k
  have hfe_j := congrFun hfe j
  have hxv : (fun k : Fin (evenDim N₀) ↦ WithLp.ofLp Z (idxX k)) = WithLp.ofLp (splitX Z) := rfl
  have hfin : (⟨(idxX j).val, j.isLt⟩ : Fin (evenDim N₀)) = j := Fin.ext rfl
  rw [hfin, hfe, hfe_j, hxv]; rfl
private lemma polyField_uniqueEqPoly_splitA {N₀ D₀ : ℕ}
    (F : Fin N₀ → MvPolynomial (Fin N₀) ℚ) (Z : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))) :
    splitA (polyField (uniqueEqPoly D₀ F) Z) = -((‖Z‖ ^ 2) ^ D₀) * splitB Z := by
  rw [splitA_def, polyField_def]; dsimp only; rw [uniqueEqPoly_def]; dsimp only
  rw [dite_eq_right (by simp), ite_eq_left (by simp), map_mul, map_neg, map_pow,
    aeval_sum_sq_eq_norm_sq, MvPolynomial.aeval_X]; rfl
private lemma polyField_uniqueEqPoly_splitB {N₀ D₀ : ℕ}
    (F : Fin N₀ → MvPolynomial (Fin N₀) ℚ) (Z : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))) :
    splitB (polyField (uniqueEqPoly D₀ F) Z) = (‖Z‖ ^ 2) ^ D₀ * splitA Z := by
  rw [splitB_def, polyField_def]; dsimp only; rw [uniqueEqPoly_def]; dsimp only
  rw [dite_eq_right (by simp), ite_eq_right (by simp), map_mul, map_pow,
    aeval_sum_sq_eq_norm_sq, MvPolynomial.aeval_X]; rfl

private lemma polyField_uniqueEqPoly_joinZ {N₀ D₀ : ℕ}
    (F : Fin N₀ → MvPolynomial (Fin N₀) ℚ) (X : EuclideanSpace ℝ (Fin (evenDim N₀)))
    (a b : ℝ) :
    polyField (uniqueEqPoly D₀ F) (joinZ X a b) =
      joinZ
        ((‖X‖ ^ 2 + a ^ 2 + b ^ 2) ^ D₀ • rotJ X +
          rotA a b (polyField (extendEvenPoly F) (rotATranspose a b X)))
        (-((‖X‖ ^ 2 + a ^ 2 + b ^ 2) ^ D₀) * b)
        ((‖X‖ ^ 2 + a ^ 2 + b ^ 2) ^ D₀ * a) := by
  rw [← joinZ_split (polyField (uniqueEqPoly D₀ F) (joinZ X a b)),
    polyField_uniqueEqPoly_splitX, polyField_uniqueEqPoly_splitA, polyField_uniqueEqPoly_splitB,
    splitX_joinZ, splitA_joinZ, splitB_joinZ, norm_sq_joinZ]

/-- `polyField (uniqueEqPoly D₀ F)` is homogeneous of degree `2 * D₀ + 1` whenever
`IsHomogeneousField D₀ (polyField F)`. -/
theorem isHomogeneousField_polyField_uniqueEqPoly_of_isHomogeneousField {N₀ D₀ : ℕ}
    {F : Fin N₀ → MvPolynomial (Fin N₀) ℚ} (hF : IsHomogeneousField D₀ (polyField F)) :
    IsHomogeneousField (2 * D₀ + 1) (polyField (uniqueEqPoly D₀ F)) := by
  have hFe := isHomogeneousField_extendEvenPoly hF
  rw [isHomogeneousField_def] at hFe ⊢; intro lam Z; rw [← joinZ_split Z]
  have hsmul : lam • joinZ (splitX Z) (splitA Z) (splitB Z) =
      joinZ (lam • splitX Z) (lam * splitA Z) (lam * splitB Z) := by
    ext i; simp only [joinZ, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]; split_ifs <;> rfl
  rw [hsmul, polyField_uniqueEqPoly_joinZ, polyField_uniqueEqPoly_joinZ]
  have hrotT : rotATranspose (lam * splitA Z) (lam * splitB Z) (lam • splitX Z) =
      lam ^ 2 • rotATranspose (splitA Z) (splitB Z) (splitX Z) := by
    simp only [rotATranspose_def, map_smul, smul_sub, smul_smul]; rw [sq]; module
  have hrotA_vec : ∀ v : EuclideanSpace ℝ (Fin (evenDim N₀)),
      rotA (lam * splitA Z) (lam * splitB Z) (lam ^ (2 * D₀) • v) =
        lam ^ (2 * D₀ + 1) • rotA (splitA Z) (splitB Z) v := fun v ↦ by
    simp only [rotA_def, map_smul, smul_add, smul_smul]
    rw [show lam * splitA Z * lam ^ (2 * D₀) = lam ^ (2 * D₀ + 1) * splitA Z by ring,
      show lam * splitB Z * lam ^ (2 * D₀) = lam ^ (2 * D₀ + 1) * splitB Z by ring]
  have hnorm_lam : (‖lam • splitX Z‖ ^ 2 + (lam * splitA Z) ^ 2 + (lam * splitB Z) ^ 2) ^ D₀ =
      lam ^ (2 * D₀) * (‖splitX Z‖ ^ 2 + splitA Z ^ 2 + splitB Z ^ 2) ^ D₀ := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      show lam ^ 2 * ‖splitX Z‖ ^ 2 + (lam * splitA Z) ^ 2 + (lam * splitB Z) ^ 2 =
        lam ^ 2 * (‖splitX Z‖ ^ 2 + splitA Z ^ 2 + splitB Z ^ 2) by ring, mul_pow, ← pow_mul]
  rw [hrotT, hFe (lam ^ 2) (rotATranspose (splitA Z) (splitB Z) (splitX Z)),
    ← pow_mul, hrotA_vec, hnorm_lam, map_smul, smul_smul,
    show lam ^ (2 * D₀) * (‖splitX Z‖ ^ 2 + splitA Z ^ 2 + splitB Z ^ 2) ^ D₀ * lam =
      lam ^ (2 * D₀ + 1) * (‖splitX Z‖ ^ 2 + splitA Z ^ 2 + splitB Z ^ 2) ^ D₀ by ring,
    ← smul_smul, ← smul_add]
  ext i; simp only [joinZ, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  split_ifs <;> [rfl; ring; ring]

/-- **Unique equilibrium**: for `1 ≤ D₀`, `polyField (uniqueEqPoly D₀ F) Z = 0 ↔ Z = 0`. -/
theorem polyField_uniqueEqPoly_eq_zero_iff {N₀ D₀ : ℕ} (hD₀ : 1 ≤ D₀)
    (F : Fin N₀ → MvPolynomial (Fin N₀) ℚ) (Z : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))) :
    polyField (uniqueEqPoly D₀ F) Z = 0 ↔ Z = 0 := by
  constructor
  · intro hZ0; by_contra hne
    have hS_pos : 0 < (‖Z‖ ^ 2) ^ D₀ := pow_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) D₀
    have hA0 : splitA (polyField (uniqueEqPoly D₀ F) Z) = 0 := by rw [hZ0, splitA_def]; simp
    have hB0 : splitB (polyField (uniqueEqPoly D₀ F) Z) = 0 := by rw [hZ0, splitB_def]; simp
    rw [polyField_uniqueEqPoly_splitA] at hA0; rw [polyField_uniqueEqPoly_splitB] at hB0
    have hb : splitB Z = 0 := (mul_eq_zero.mp hA0).resolve_left (neg_ne_zero.mpr hS_pos.ne')
    have ha : splitA Z = 0 := (mul_eq_zero.mp hB0).resolve_left hS_pos.ne'
    have hX0 : splitX (polyField (uniqueEqPoly D₀ F) Z) = 0 := by rw [hZ0, splitX_def]; ext; simp
    rw [polyField_uniqueEqPoly_splitX, ha, hb, rotA_zero_zero, add_zero] at hX0
    have hJX : rotJ (splitX Z) = 0 := (smul_eq_zero.mp hX0).resolve_left hS_pos.ne'
    exact hne ((eq_zero_iff_split Z).mpr ⟨(rotJ_eq_zero_iff (even_evenDim N₀) _).mp hJX, ha, hb⟩)
  · rintro rfl
    have hsp := (eq_zero_iff_split (0 : EuclideanSpace ℝ (Fin (uniqueEqDim N₀)))).mp rfl
    rw [← joinZ_split (0 : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))), hsp.1, hsp.2.1, hsp.2.2,
      polyField_uniqueEqPoly_joinZ]
    simp [zero_pow (by omega : D₀ ≠ 0)]

/-- Set-preimage form of the unique-equilibrium property:
`polyField (uniqueEqPoly D₀ F) ⁻¹' {0} = {0}`. -/
theorem preimage_zero_polyField_uniqueEqPoly {N₀ D₀ : ℕ} (hD₀ : 1 ≤ D₀)
    (F : Fin N₀ → MvPolynomial (Fin N₀) ℚ) :
    polyField (uniqueEqPoly D₀ F) ⁻¹' {0} = {0} := by
  ext Z; simp [polyField_uniqueEqPoly_eq_zero_iff hD₀ F Z]

end UniqueEquilibriumField

/-! ### 4. Rotating-Frame ODE Dynamics and Lyapunov Stability Equivalence -/

section RotatingFrameStability

private lemma hasDerivWithinAt_splitX {N₀ : ℕ}
    {Z : ℝ → EuclideanSpace ℝ (Fin (uniqueEqDim N₀))} {Z' : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))}
    {s : Set ℝ} {t : ℝ} (hZ : HasDerivWithinAt Z Z' s t) :
    HasDerivWithinAt (fun u ↦ splitX (Z u)) (splitX Z') s t := by
  have hpi : HasDerivWithinAt (fun u (j : Fin (evenDim N₀)) ↦ Z u (idxX j))
      (fun j : Fin (evenDim N₀) ↦ Z' (idxX j)) s t := by
    rw [hasDerivWithinAt_pi]; intro j
    simpa only [Function.comp_def, PiLp.proj_apply] using
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Z t) (idxX j)).comp_hasDerivWithinAt t hZ
  exact ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivWithinAt t hpi).congr_deriv rfl

private lemma hasDerivWithinAt_splitA {N₀ : ℕ}
    {Z : ℝ → EuclideanSpace ℝ (Fin (uniqueEqDim N₀))} {Z' : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))}
    {s : Set ℝ} {t : ℝ} (hZ : HasDerivWithinAt Z Z' s t) :
    HasDerivWithinAt (fun u ↦ splitA (Z u)) (splitA Z') s t := by
  simpa only [splitA_def, Function.comp_def, PiLp.proj_apply] using
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Z t) (idxA N₀)).comp_hasDerivWithinAt t hZ
private lemma hasDerivWithinAt_splitB {N₀ : ℕ}
    {Z : ℝ → EuclideanSpace ℝ (Fin (uniqueEqDim N₀))} {Z' : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))}
    {s : Set ℝ} {t : ℝ} (hZ : HasDerivWithinAt Z Z' s t) :
    HasDerivWithinAt (fun u ↦ splitB (Z u)) (splitB Z') s t := by
  simpa only [splitB_def, Function.comp_def, PiLp.proj_apply] using
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Z t) (idxB N₀)).comp_hasDerivWithinAt t hZ
private lemma hasDerivWithinAt_joinZ {N₀ : ℕ}
    {X : ℝ → EuclideanSpace ℝ (Fin (evenDim N₀))} {X' : EuclideanSpace ℝ (Fin (evenDim N₀))}
    {a b : ℝ → ℝ} {a' b' : ℝ} {s : Set ℝ} {t : ℝ}
    (hX : HasDerivWithinAt X X' s t) (ha : HasDerivWithinAt a a' s t)
    (hb : HasDerivWithinAt b b' s t) :
    HasDerivWithinAt (fun u ↦ joinZ (X u) (a u) (b u)) (joinZ X' a' b') s t := by
  have hpi : HasDerivWithinAt
      (fun u (i : Fin (uniqueEqDim N₀)) ↦
        if hi : i.val < evenDim N₀ then X u ⟨i.val, hi⟩
        else if i.val = evenDim N₀ then a u else b u)
      (fun i : Fin (uniqueEqDim N₀) ↦
        if hi : i.val < evenDim N₀ then X' ⟨i.val, hi⟩
        else if i.val = evenDim N₀ then a' else b') s t := by
    rw [hasDerivWithinAt_pi]; intro i; split_ifs with hi hAi
    · simpa only [Function.comp_def, PiLp.proj_apply] using
        (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (X t) ⟨i.val, hi⟩).comp_hasDerivWithinAt t hX
    · exact ha
    · exact hb
  exact ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivWithinAt t hpi).congr_deriv rfl
private lemma splitA_sq_add_splitB_sq_const {N₀ D₀ : ℕ}
    {F : Fin N₀ → MvPolynomial (Fin N₀) ℚ} {Z₀ : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))}
    {T : ℝ} {Z : ℝ → EuclideanSpace ℝ (Fin (uniqueEqDim N₀))}
    (hZ : ODE.IsLocalForwardODESol (polyField (uniqueEqPoly D₀ F)) univ Z₀ T Z)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    splitA (Z t) ^ 2 + splitB (Z t) ^ 2 = splitA (Z 0) ^ 2 + splitB (Z 0) ^ 2 := by
  have hder : ∀ u ∈ Icc 0 T,
      HasDerivWithinAt (fun r ↦ splitA (Z r) ^ 2 + splitB (Z r) ^ 2) 0 (Icc 0 T) u := fun u hu ↦ by
    have ha := hasDerivWithinAt_splitA (hZ.hasDerivWithinAt hu)
    have hb := hasDerivWithinAt_splitB (hZ.hasDerivWithinAt hu)
    rw [polyField_uniqueEqPoly_splitA] at ha; rw [polyField_uniqueEqPoly_splitB] at hb
    exact ((ha.pow 2).add (hb.pow 2)).congr_deriv (by ring)
  simpa [norm_le_zero_iff, sub_eq_zero] using
    (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hder
      (fun _ _ ↦ by simp) ⟨le_rfl, hZ.nonneg⟩ ht
private lemma rotating_frame_algebraic_cancel {n : ℕ} (hn : Even n) (s a b : ℝ)
    (X Y : EuclideanSpace ℝ (Fin n)) :
    (a • (s • rotJ X + rotA a b Y) + (-s * b) • X) -
      (b • rotJ (s • rotJ X + rotA a b Y) + (s * a) • rotJ X) = (a ^ 2 + b ^ 2) • Y := by
  rw [map_add, map_smul, rotJ_rotJ hn, rotJ_rotA hn, rotA_def]
  simp only [smul_add, smul_sub, smul_smul, smul_neg]; module

private lemma rotating_frame_isLocalForwardODESol {N₀ D₀ : ℕ}
    {F : Fin N₀ → MvPolynomial (Fin N₀) ℚ} {Z₀ : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))}
    {T : ℝ} {Z : ℝ → EuclideanSpace ℝ (Fin (uniqueEqDim N₀))}
    (hZ : ODE.IsLocalForwardODESol (polyField (uniqueEqPoly D₀ F)) univ Z₀ T Z)
    (hρ : 0 < splitA (Z 0) ^ 2 + splitB (Z 0) ^ 2) :
    let ρ2 : ℝ := splitA (Z 0) ^ 2 + splitB (Z 0) ^ 2
    let W : ℝ → EuclideanSpace ℝ (Fin (evenDim N₀)) :=
      fun t ↦ rotATranspose (splitA (Z t)) (splitB (Z t)) (splitX (Z t))
    ODE.IsLocalForwardODESol (polyField (extendEvenPoly F)) univ (W 0) (ρ2 * T)
      (fun τ ↦ W (τ / ρ2)) := by
  intro ρ2 W
  have hW_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt W (ρ2 • polyField (extendEvenPoly F) (W t)) (Icc 0 T) t := by
    intro t ht
    have hX := hasDerivWithinAt_splitX (hZ.hasDerivWithinAt ht)
    have ha := hasDerivWithinAt_splitA (hZ.hasDerivWithinAt ht)
    have hb := hasDerivWithinAt_splitB (hZ.hasDerivWithinAt ht)
    rw [polyField_uniqueEqPoly_splitX] at hX; rw [polyField_uniqueEqPoly_splitA] at ha
    rw [polyField_uniqueEqPoly_splitB] at hb
    have hJX := rotJ.hasFDerivAt.comp_hasDerivWithinAt t hX
    refine ((ha.smul hX).sub (hb.smul hJX)).congr_deriv ?_
    dsimp only [Function.comp_apply, W]
    rw [rotating_frame_algebraic_cancel (even_evenDim N₀), splitA_sq_add_splitB_sq_const hZ ht]
  have hmaps : MapsTo (fun τ : ℝ ↦ τ / ρ2) (Icc 0 (ρ2 * T)) (Icc 0 T) := fun τ hτ ↦
    ⟨div_nonneg hτ.1 hρ.le, (div_le_iff₀ hρ).mpr (by linarith [hτ.2])⟩
  refine ⟨mul_nonneg hρ.le hZ.nonneg, by simp, fun _ _ ↦ mem_univ _, fun τ hτ ↦ ?_⟩
  have hτ_div : HasDerivWithinAt (fun u : ℝ ↦ u / ρ2) ρ2⁻¹ (Icc 0 (ρ2 * T)) τ :=
    (((hasDerivAt_id' τ).div_const ρ2).congr_deriv (by simp [div_eq_inv_mul])).hasDerivWithinAt
  refine ((hW_deriv (τ / ρ2) (hmaps hτ)).scomp τ hτ_div hmaps).congr_deriv ?_
  rw [smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]

private lemma splitX_norm_sq_const_of_rho_eq_zero {N₀ D₀ : ℕ}
    {F : Fin N₀ → MvPolynomial (Fin N₀) ℚ} {Z₀ : EuclideanSpace ℝ (Fin (uniqueEqDim N₀))}
    {T : ℝ} {Z : ℝ → EuclideanSpace ℝ (Fin (uniqueEqDim N₀))}
    (hZ : ODE.IsLocalForwardODESol (polyField (uniqueEqPoly D₀ F)) univ Z₀ T Z)
    (hρ : splitA (Z 0) ^ 2 + splitB (Z 0) ^ 2 = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖splitX (Z t)‖ ^ 2 = ‖splitX (Z 0)‖ ^ 2 := by
  have hder : ∀ u ∈ Icc 0 T,
      HasDerivWithinAt (fun r ↦ ‖splitX (Z r)‖ ^ 2) 0 (Icc 0 T) u := fun u hu ↦ by
    have hconst := (splitA_sq_add_splitB_sq_const hZ hu).trans hρ
    have ha0 : splitA (Z u) = 0 := by nlinarith [sq_nonneg (splitA (Z u)), sq_nonneg (splitB (Z u))]
    have hb0 : splitB (Z u) = 0 := by nlinarith [sq_nonneg (splitA (Z u)), sq_nonneg (splitB (Z u))]
    have hX := hasDerivWithinAt_splitX (hZ.hasDerivWithinAt hu)
    rw [polyField_uniqueEqPoly_splitX, ha0, hb0, rotA_zero_zero, add_zero] at hX
    simp_rw [← real_inner_self_eq_norm_sq]
    refine (HasDerivWithinAt.inner ℝ hX hX).congr_deriv ?_
    rw [inner_smul_right, inner_smul_left, inner_rotJ_self (even_evenDim N₀),
      show ⟪rotJ (splitX (Z u)), splitX (Z u)⟫ = 0 by
        rw [real_inner_comm, inner_rotJ_self (even_evenDim N₀)]]; ring
  simpa [norm_le_zero_iff, sub_eq_zero] using
    (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hder
      (fun _ _ ↦ by simp) ⟨le_rfl, hZ.nonneg⟩ ht

private lemma lift_deriv_algebra {n : ℕ} (hn : Even n) (w a b : ℝ)
    (z z' : EuclideanSpace ℝ (Fin n)) :
    (a • z' + (-w * b) • z) + (b • rotJ z' + (w * a) • rotJ z) =
      w • rotJ (rotA a b z) + rotA a b z' := by
  rw [rotJ_rotA hn, rotA_def, smul_sub, smul_smul, smul_smul]; module

private lemma lift_isLocalForwardODESol_uniqueEqPoly {N₀ D₀ : ℕ}
    {F : Fin N₀ → MvPolynomial (Fin N₀) ℚ}
    {z₀ : EuclideanSpace ℝ (Fin (evenDim N₀))} {T : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin (evenDim N₀))}
    (hz : ODE.IsLocalForwardODESol (polyField (extendEvenPoly F)) univ z₀ T z) :
    ∃ (Z : ℝ → EuclideanSpace ℝ (Fin (uniqueEqDim N₀))),
      ODE.IsLocalForwardODESol (polyField (uniqueEqPoly D₀ F)) univ (joinZ z₀ 1 0) T Z ∧
      ∀ t ∈ Icc 0 T, ‖Z t‖ ^ 2 = 1 + ‖z t‖ ^ 2 := by
  let zExt : ℝ → EuclideanSpace ℝ (Fin (evenDim N₀)) := fun u ↦ z (projIcc 0 T hz.nonneg u)
  have hzExt_cont : Continuous zExt := continuousOn_univ.mp (hz.continuousOn.comp
    (continuous_subtype_val.comp continuous_projIcc).continuousOn
    fun u _ ↦ (projIcc 0 T hz.nonneg u).2)
  let g : ℝ → ℝ := fun u ↦ (1 + ‖zExt u‖ ^ 2) ^ D₀
  have hg_cont : Continuous g := (continuous_const.add (hzExt_cont.norm.pow 2)).pow D₀
  let α : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, g u
  have hα_deriv : ∀ t : ℝ, HasDerivAt α (g t) t := fun t ↦
    integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  let a : ℝ → ℝ := fun t ↦ Real.cos (α t)
  let b : ℝ → ℝ := fun t ↦ Real.sin (α t)
  let X : ℝ → EuclideanSpace ℝ (Fin (evenDim N₀)) := fun t ↦ rotA (a t) (b t) (z t)
  let Z : ℝ → EuclideanSpace ℝ (Fin (uniqueEqDim N₀)) := fun t ↦ joinZ (X t) (a t) (b t)
  refine ⟨Z, ⟨hz.nonneg, ?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩, fun t _ ↦ ?_⟩
  · have hα0 : α 0 = 0 := by simp [α]
    have ha0 : a 0 = 1 := by simp [a, hα0]
    have hb0 : b 0 = 0 := by simp [b, hα0]
    have hX0 : X 0 = z₀ := by simp [X, rotA_def, ha0, hb0, hz.apply_zero]
    simp [Z, hX0, ha0, hb0]
  · have hg_t : g t = (1 + ‖z t‖ ^ 2) ^ D₀ := by simp [g, zExt, projIcc_of_mem hz.nonneg ht]
    have hat : HasDerivWithinAt a (-((1 + ‖z t‖ ^ 2) ^ D₀) * b t) (Icc 0 T) t :=
      (((Real.hasDerivAt_cos (α t)).comp t (hα_deriv t)).hasDerivWithinAt).congr_deriv
        (by dsimp only [b]; rw [hg_t]; ring)
    have hbt : HasDerivWithinAt b ((1 + ‖z t‖ ^ 2) ^ D₀ * a t) (Icc 0 T) t :=
      (((Real.hasDerivAt_sin (α t)).comp t (hα_deriv t)).hasDerivWithinAt).congr_deriv
        (by dsimp only [a]; rw [hg_t]; ring)
    have hXt : HasDerivWithinAt X
        ((1 + ‖z t‖ ^ 2) ^ D₀ • rotJ (X t) +
          rotA (a t) (b t) (polyField (extendEvenPoly F) (z t))) (Icc 0 T) t := by
      have hJzt := rotJ.hasFDerivAt.comp_hasDerivWithinAt t (hz.hasDerivWithinAt ht)
      refine ((hat.smul (hz.hasDerivWithinAt ht)).add (hbt.smul hJzt)).congr_deriv ?_
      dsimp only [Function.comp_apply, X]
      exact lift_deriv_algebra (even_evenDim N₀) ((1 + ‖z t‖ ^ 2) ^ D₀) (a t) (b t) (z t)
        (polyField (extendEvenPoly F) (z t))
    have hcs : a t ^ 2 + b t ^ 2 = 1 := Real.cos_sq_add_sin_sq (α t)
    have hnorm_Xt : ‖X t‖ ^ 2 + a t ^ 2 + b t ^ 2 = 1 + ‖z t‖ ^ 2 := by
      rw [show X t = rotA (a t) (b t) (z t) from rfl, norm_sq_rotA (even_evenDim N₀), hcs, one_mul]
      linarith
    have hrot_Tz : rotATranspose (a t) (b t) (X t) = z t := by
      rw [show X t = rotA (a t) (b t) (z t) from rfl,
        rotATranspose_rotA (even_evenDim N₀), hcs, one_smul]
    rw [polyField_uniqueEqPoly_joinZ, hnorm_Xt, hrot_Tz]; exact hasDerivWithinAt_joinZ hXt hat hbt
  · have hcs : a t ^ 2 + b t ^ 2 = 1 := Real.cos_sq_add_sin_sq (α t)
    rw [show Z t = joinZ (X t) (a t) (b t) from rfl, norm_sq_joinZ,
      show X t = rotA (a t) (b t) (z t) from rfl, norm_sq_rotA (even_evenDim N₀), hcs, one_mul]
    linarith

private lemma eq_zero_of_isLocalForwardODESol_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} (hF_lip : LocallyLipschitz F) (hF0 : F 0 = 0)
    {T : ℝ} {Y : ℝ → E} (hY : ODE.IsLocalForwardODESol F univ 0 T Y) :
    EqOn Y (fun _ ↦ (0 : E)) (Icc 0 T) :=
  ODE.eqOn_Icc_of_locallyLipschitzOn hF_lip.locallyLipschitzOn hY
    ⟨hY.nonneg, rfl, fun _ _ ↦ mem_univ _, fun _ _ ↦ by
      rw [hF0]; exact (hasDerivAt_const _ (0 : E)).hasDerivWithinAt⟩

/-- Equivalence of Lyapunov stability at the origin between `polyField (uniqueEqPoly D₀ F)`
and `polyField F`, assuming `1 ≤ D₀` and `IsHomogeneousField D₀ (polyField F)`. -/
theorem isLyapunovStable_uniqueEqPoly_iff_of_isHomogeneousField {N₀ D₀ : ℕ} (hD₀ : 1 ≤ D₀)
    {F : Fin N₀ → MvPolynomial (Fin N₀) ℚ} (hF : IsHomogeneousField D₀ (polyField F)) :
    ODE.IsLyapunovStable (polyField (uniqueEqPoly D₀ F)) 0 ↔
      ODE.IsLyapunovStable (polyField F) 0 := by
  have hFe := isHomogeneousField_extendEvenPoly hF
  have hFe_lip := locallyLipschitz_polyField (extendEvenPoly F)
  have hU := isHomogeneousField_polyField_uniqueEqPoly_of_isHomogeneousField hF
  have hU_lip := locallyLipschitz_polyField (uniqueEqPoly D₀ F)
  rw [← isLyapunovStable_polyField_extendEvenPoly_iff F,
    isLyapunovStable_zero_iff_uniform_linear_bound hU_lip hU (by omega),
    isLyapunovStable_zero_iff_uniform_linear_bound hFe_lip hFe hD₀]
  constructor
  · rintro ⟨C, hC, hbound⟩; refine ⟨2 * C, by positivity, fun y₀ T Y hY t ht ↦ ?_⟩
    by_cases hy₀ : y₀ = 0
    · subst hy₀; simp [eq_zero_of_isLocalForwardODESol_zero hFe_lip (hFe.apply_zero hD₀) hY ht]
    · have hyn : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
      let lam : ℝ := ‖y₀‖⁻¹
      have hlam : 0 < lam := inv_pos.mpr hyn
      let μ : ℝ := lam ^ (D₀ - 1)
      have hμ : 0 < μ := pow_pos hlam (D₀ - 1)
      let z : ℝ → EuclideanSpace ℝ (Fin (evenDim N₀)) := fun s ↦ lam • Y (μ * s)
      obtain ⟨Z, hZ_sol, hZ_norm⟩ := lift_isLocalForwardODESol_uniqueEqPoly (D₀ := D₀)
        (scale_homogeneous_local hFe hD₀ hlam hY)
      have hZ_bd := hbound (joinZ (lam • y₀) 1 0) (T / μ) Z hZ_sol (t / μ)
        ⟨div_nonneg ht.1 hμ.le, div_le_div_of_nonneg_right ht.2 hμ.le⟩
      have hZ0_sq : ‖joinZ (lam • y₀) 1 0‖ ^ 2 = 2 := by
        rw [norm_sq_joinZ, norm_smul, Real.norm_eq_abs, abs_of_pos hlam,
          inv_mul_cancel₀ hyn.ne']; ring
      have hZ_sq := pow_le_pow_left₀ (norm_nonneg _) hZ_bd 2
      rw [hZ_norm (t / μ) ⟨div_nonneg ht.1 hμ.le, div_le_div_of_nonneg_right ht.2 hμ.le⟩,
        mul_pow, hZ0_sq] at hZ_sq
      have hz_bd : ‖z (t / μ)‖ ≤ 2 * C := by
        nlinarith [sq_nonneg C, sq_nonneg (‖z (t / μ)‖), norm_nonneg (z (t / μ)), hC]
      have hz_eq : ‖z (t / μ)‖ = ‖Y t‖ / ‖y₀‖ := by
        dsimp [z, lam]; rw [mul_div_cancel₀ t hμ.ne', norm_smul, Real.norm_eq_abs,
          abs_of_pos hlam, inv_mul_eq_div]
      rw [hz_eq, div_le_iff₀ hyn] at hz_bd; exact hz_bd
  · rintro ⟨C, _, hbound⟩
    let C₁ : ℝ := max C 1
    have hC₁ : 1 ≤ C₁ := le_max_right C 1
    refine ⟨C₁, by positivity, fun Z₀ T Z hZ t ht ↦ ?_⟩
    let ρ2 : ℝ := splitA (Z 0) ^ 2 + splitB (Z 0) ^ 2
    have hρ2_nn : 0 ≤ ρ2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hZ0_sq : ‖Z₀‖ ^ 2 = ‖splitX (Z 0)‖ ^ 2 + ρ2 := by
      rw [← hZ.apply_zero, norm_sq_eq_split]; dsimp [ρ2]; ring
    have hZt_sq : ‖Z t‖ ^ 2 = ‖splitX (Z t)‖ ^ 2 + ρ2 := by
      rw [norm_sq_eq_split, add_assoc, splitA_sq_add_splitB_sq_const hZ ht]
    have hX_sq : ‖splitX (Z t)‖ ^ 2 ≤ C₁ ^ 2 * ‖splitX (Z 0)‖ ^ 2 := by
      rcases hρ2_nn.eq_or_lt with hρ0 | hρ_pos
      · rw [splitX_norm_sq_const_of_rho_eq_zero hZ hρ0.symm ht]
        nlinarith [sq_nonneg (‖splitX (Z 0)‖), show (1 : ℝ) ≤ C₁ ^ 2 by nlinarith]
      · have hW_sol := rotating_frame_isLocalForwardODESol hZ hρ_pos
        set W₀ := rotATranspose (splitA (Z 0)) (splitB (Z 0)) (splitX (Z 0))
        have hW_bd := hbound W₀ (ρ2 * T) _ hW_sol (ρ2 * t)
          ⟨mul_nonneg hρ_pos.le ht.1, mul_le_mul_of_nonneg_left ht.2 hρ_pos.le⟩
        dsimp only at hW_bd; rw [mul_div_cancel_left₀ t hρ_pos.ne'] at hW_bd
        have hW_C₁ : ‖rotATranspose (splitA (Z t)) (splitB (Z t)) (splitX (Z t))‖ ≤ C₁ * ‖W₀‖ :=
          hW_bd.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg W₀))
        have hW_sq := pow_le_pow_left₀ (norm_nonneg _) hW_C₁ 2
        rw [norm_sq_rotATranspose (even_evenDim N₀), mul_pow,
          show ‖W₀‖ ^ 2 = ρ2 * ‖splitX (Z 0)‖ ^ 2 by
            dsimp [W₀, ρ2]; exact norm_sq_rotATranspose (even_evenDim N₀) _ _ _,
          splitA_sq_add_splitB_sq_const hZ ht] at hW_sq
        exact le_of_mul_le_mul_left (hW_sq.trans_eq (by ring)) hρ_pos
    have hZt_le : ‖Z t‖ ^ 2 ≤ (C₁ * ‖Z₀‖) ^ 2 := by
      rw [hZt_sq, mul_pow, hZ0_sq]
      nlinarith [hρ2_nn, show (1 : ℝ) ≤ C₁ ^ 2 by nlinarith]
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by positivity) (norm_nonneg Z₀)) hZt_le

/-- **Lyapunov stability equivalence for `uniqueEqPoly`**: for a homogeneous rational polynomial
vector field `F` of degree `D₀ ≥ 1`, the origin is Lyapunov stable for `uniqueEqPoly D₀ F` if and
only if it is Lyapunov stable for `F`. -/
theorem isLyapunovStable_uniqueEqPoly_iff {N₀ D₀ : ℕ} (hD₀ : 1 ≤ D₀)
    {F : Fin N₀ → MvPolynomial (Fin N₀) ℚ} (hF : ∀ j, (F j).IsHomogeneous D₀) :
    ODE.IsLyapunovStable (polyField (uniqueEqPoly D₀ F)) 0 ↔
      ODE.IsLyapunovStable (polyField F) 0 :=
  isLyapunovStable_uniqueEqPoly_iff_of_isHomogeneousField hD₀
    (isHomogeneousField_polyField_of_isHomogeneous hF)

/-- **A unique equilibrium by rotation**: given a rational homogeneous polynomial vector field `F`
of degree `D₀ ≥ 1` on `ℝ^{N₀}`, `uniqueEqPoly D₀ F` is a rational homogeneous polynomial field of
degree `2 * D₀ + 1` on `ℝ^{uniqueEqDim N₀}` (`uniqueEqDim N₀ = 2 * ⌈N₀/2⌉ + 2`) having `0` as its
unique equilibrium and satisfying the Lyapunov stability equivalence. -/
theorem unique_equilibrium_by_rotation {N₀ D₀ : ℕ} (hD₀ : 1 ≤ D₀)
    {F : Fin N₀ → MvPolynomial (Fin N₀) ℚ} (hF : ∀ j, (F j).IsHomogeneous D₀) :
    (∀ i, (uniqueEqPoly D₀ F i).IsHomogeneous (2 * D₀ + 1)) ∧
    polyField (uniqueEqPoly D₀ F) ⁻¹' {0} = {0} ∧
    (ODE.IsLyapunovStable (polyField (uniqueEqPoly D₀ F)) 0 ↔
      ODE.IsLyapunovStable (polyField F) 0) :=
  ⟨isHomogeneous_uniqueEqPoly hF, preimage_zero_polyField_uniqueEqPoly hD₀ F,
    isLyapunovStable_uniqueEqPoly_iff hD₀ hF⟩

end RotatingFrameStability

/-! ### 5. Invariant Subspace Periodic Orbits and Failure of Asymptotic Stability -/

section InvariantSubspacePeriodicity

/-- Explicit trajectory on the invariant subspace `a = b = 0` starting at `(X₀, 0, 0)`. -/
noncomputable def periodicSubspaceOrbit {N₀ : ℕ} (D₀ : ℕ)
    (X₀ : EuclideanSpace ℝ (Fin (evenDim N₀))) (t : ℝ) :
    EuclideanSpace ℝ (Fin (uniqueEqDim N₀)) :=
  joinZ (rotA (Real.cos (‖X₀‖ ^ (2 * D₀) * t)) (Real.sin (‖X₀‖ ^ (2 * D₀) * t)) X₀) 0 0

theorem periodicSubspaceOrbit_def {N₀ : ℕ} (D₀ : ℕ)
    (X₀ : EuclideanSpace ℝ (Fin (evenDim N₀))) (t : ℝ) :
    periodicSubspaceOrbit D₀ X₀ t =
      joinZ (rotA (Real.cos (‖X₀‖ ^ (2 * D₀) * t)) (Real.sin (‖X₀‖ ^ (2 * D₀) * t)) X₀) 0 0 := rfl

/-- Constant Euclidean norm along the invariant-subspace periodic orbit. -/
theorem norm_periodicSubspaceOrbit {N₀ : ℕ} (D₀ : ℕ)
    (X₀ : EuclideanSpace ℝ (Fin (evenDim N₀))) (t : ℝ) :
    ‖periodicSubspaceOrbit D₀ X₀ t‖ = ‖X₀‖ := by
  have hsq : ‖periodicSubspaceOrbit D₀ X₀ t‖ ^ 2 = ‖X₀‖ ^ 2 := by
    rw [periodicSubspaceOrbit_def, norm_sq_joinZ, norm_sq_rotA (even_evenDim N₀),
      Real.cos_sq_add_sin_sq]; ring
  nlinarith [norm_nonneg (periodicSubspaceOrbit D₀ X₀ t), norm_nonneg X₀]

/-- **Invariant subspace periodic orbits**: on `a = b = 0`, `periodicSubspaceOrbit D₀ X₀` is the
unique global forward solution of `polyField (uniqueEqPoly D₀ F)` starting at `(X₀, 0, 0)`, has
constant norm `‖X₀‖`, and for `X₀ ≠ 0` is periodic with fundamental period
`2 * π / ‖X₀‖ ^ (2 * D₀)`. -/
theorem isGlobalForwardODESol_periodicSubspaceOrbit {N₀ D₀ : ℕ}
    (F : Fin N₀ → MvPolynomial (Fin N₀) ℚ) (X₀ : EuclideanSpace ℝ (Fin (evenDim N₀))) :
    ODE.IsGlobalForwardODESol (polyField (uniqueEqPoly D₀ F)) univ (joinZ X₀ 0 0)
      (periodicSubspaceOrbit D₀ X₀) ∧
    (∀ t : ℝ, ‖periodicSubspaceOrbit D₀ X₀ t‖ = ‖X₀‖) ∧
    (X₀ ≠ 0 →
      let T_per : ℝ := 2 * Real.pi / ‖X₀‖ ^ (2 * D₀)
      0 < T_per ∧
      (∀ t : ℝ, periodicSubspaceOrbit D₀ X₀ (t + T_per) = periodicSubspaceOrbit D₀ X₀ t) ∧
      ∀ t : ℝ, periodicSubspaceOrbit D₀ X₀ t = joinZ X₀ 0 0 ↔ ∃ k : ℤ, t = k * T_per) := by
  set ω : ℝ := ‖X₀‖ ^ (2 * D₀)
  refine ⟨⟨?_, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩, norm_periodicSubspaceOrbit D₀ X₀,
    fun hX₀ ↦ ?_⟩
  · simp [periodicSubspaceOrbit_def, rotA_def]
  · have hlin : HasDerivAt (fun u : ℝ ↦ ω * u) ω t :=
      ((hasDerivAt_id' t).const_mul ω).congr_deriv (by simp)
    have hcos : HasDerivAt (fun u ↦ Real.cos (ω * u)) (-ω * Real.sin (ω * t)) t :=
      ((Real.hasDerivAt_cos (ω * t)).comp t hlin).congr_deriv (by ring)
    have hsin : HasDerivAt (fun u ↦ Real.sin (ω * u)) (ω * Real.cos (ω * t)) t :=
      ((Real.hasDerivAt_sin (ω * t)).comp t hlin).congr_deriv (by ring)
    have hX_der : HasDerivAt
        (fun u ↦ rotA (Real.cos (ω * u)) (Real.sin (ω * u)) X₀)
        (ω • rotJ (rotA (Real.cos (ω * t)) (Real.sin (ω * t)) X₀)) t := by
      refine ((hcos.smul_const X₀).add (hsin.smul_const (rotJ X₀))).congr_deriv ?_
      change (-ω * Real.sin (ω * t)) • X₀ + (ω * Real.cos (ω * t)) • rotJ X₀ =
        ω • rotJ (rotA (Real.cos (ω * t)) (Real.sin (ω * t)) X₀)
      rw [rotJ_rotA (even_evenDim N₀), smul_sub, smul_smul, smul_smul]; module
    refine (hasDerivWithinAt_joinZ hX_der.hasDerivWithinAt
      (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
      (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt).congr_deriv ?_
    rw [periodicSubspaceOrbit_def, polyField_uniqueEqPoly_joinZ, rotA_zero_zero, add_zero,
      norm_sq_rotA (even_evenDim N₀), Real.cos_sq_add_sin_sq, one_mul,
      show ‖X₀‖ ^ 2 + 0 ^ 2 + 0 ^ 2 = ‖X₀‖ ^ 2 by ring, ← pow_mul]
    simp [ω]
  · have hω_pos : 0 < ω := pow_pos (norm_pos_iff.mpr hX₀) (2 * D₀)
    have hω_ne : ω ≠ 0 := hω_pos.ne'
    refine ⟨div_pos (mul_pos zero_lt_two Real.pi_pos) hω_pos, fun t ↦ ?_, fun t ↦ ?_⟩
    · have harg : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by field_simp [hω_ne]
      dsimp only [periodicSubspaceOrbit]
      change joinZ (rotA (Real.cos (ω * (t + 2 * Real.pi / ω)))
        (Real.sin (ω * (t + 2 * Real.pi / ω))) X₀) 0 0 =
        joinZ (rotA (Real.cos (ω * t)) (Real.sin (ω * t)) X₀) 0 0
      rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · have hnorm_pos : 0 < ‖X₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hX₀)
      constructor
      · intro heq
        have hX_eq : rotA (Real.cos (ω * t)) (Real.sin (ω * t)) X₀ = X₀ := by
          have := congrArg splitX heq; simpa [periodicSubspaceOrbit_def] using this
        have hdiff : (Real.cos (ω * t) - 1) • X₀ + Real.sin (ω * t) • rotJ X₀ = 0 := by
          rw [rotA_def] at hX_eq
          calc (Real.cos (ω * t) - 1) • X₀ + Real.sin (ω * t) • rotJ X₀
              = (Real.cos (ω * t) • X₀ + Real.sin (ω * t) • rotJ X₀) - X₀ := by
                  rw [sub_smul, one_smul]; abel
            _ = 0 := sub_eq_zero.mpr hX_eq
        have hin1 : (Real.cos (ω * t) - 1) * ‖X₀‖ ^ 2 = 0 := by
          have := congrArg (fun v ↦ ⟪v, X₀⟫) hdiff
          simpa [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
            show ⟪rotJ X₀, X₀⟫ = 0 by rw [real_inner_comm, inner_rotJ_self (even_evenDim N₀)]]
            using this
        have hcos1 : Real.cos (ω * t) = 1 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hin1).resolve_right hnorm_pos.ne')
        obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (ω * t)).mp hcos1
        refine ⟨k, ?_⟩; field_simp [hω_ne]; linarith [hk]
      · rintro ⟨k, rfl⟩
        have harg : ω * (↑k * (2 * Real.pi / ω)) = ↑k * (2 * Real.pi) := by field_simp [hω_ne]
        have hcos1 : Real.cos (ω * (↑k * (2 * Real.pi / ω))) = 1 := by
          rw [harg]; exact Real.cos_int_mul_two_pi k
        have hsin0 : Real.sin (ω * (↑k * (2 * Real.pi / ω))) = 0 := by
          rw [harg, show (↑k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring]
          exact Real.sin_int_mul_pi (2 * k)
        dsimp only [periodicSubspaceOrbit]
        change joinZ (rotA (Real.cos (ω * (↑k * (2 * Real.pi / ω))))
          (Real.sin (ω * (↑k * (2 * Real.pi / ω)))) X₀) 0 0 = joinZ X₀ 0 0
        rw [hcos1, hsin0, rotA_def, one_smul, zero_smul, add_zero]

/-- Even when `0` is Lyapunov stable for `polyField (uniqueEqPoly D₀ F)`, it is never locally
asymptotically stable: every neighborhood of `0` contains nonzero periodic orbits of constant
positive norm. -/
theorem not_isLocallyAsymptoticallyStable_uniqueEqPoly {N₀ D₀ : ℕ}
    (F : Fin N₀ → MvPolynomial (Fin N₀) ℚ) :
    ¬ ODE.IsLocallyAsymptoticallyStable (polyField (uniqueEqPoly D₀ F)) 0 := by
  intro has
  obtain ⟨_, δ, hδ, hattr⟩ := (ODE.isLocallyAsymptoticallyStable_iff).mp has
  have hex : ∃ Z : ℝ → EuclideanSpace ℝ (Fin (uniqueEqDim N₀)),
      ODE.IsGlobalForwardODESol (polyField (uniqueEqPoly D₀ F)) univ (Z 0) Z ∧
      ‖Z 0 - 0‖ < δ ∧ ∀ t : ℝ, ‖Z t‖ = δ / 2 := by
    by_cases hN : 1 ≤ N₀
    · have he : 0 < evenDim N₀ := lt_of_lt_of_le hN (le_evenDim N₀)
      let e₀ : EuclideanSpace ℝ (Fin (evenDim N₀)) :=
        WithLp.toLp 2 fun j ↦ if j = ⟨0, he⟩ then δ / 2 else 0
      have he₀_norm : ‖e₀‖ = δ / 2 := by
        have hsq : ‖e₀‖ ^ 2 = (δ / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp only [e₀, Real.norm_eq_abs, sq_abs]
          rw [Finset.sum_eq_single ⟨0, he⟩]
          · simp
          · intro b _ hb; simp [hb]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        nlinarith [norm_nonneg e₀, hδ]
      have hsol := (isGlobalForwardODESol_periodicSubspaceOrbit (D₀ := D₀) F e₀).1
      refine ⟨periodicSubspaceOrbit D₀ e₀, hsol.apply_zero ▸ hsol, ?_, fun t ↦ by
        rw [norm_periodicSubspaceOrbit, he₀_norm]⟩
      rw [sub_zero, norm_periodicSubspaceOrbit, he₀_norm]; exact half_lt_self hδ
    · have hN0 : N₀ = 0 := by omega
      subst hN0
      let r : ℝ := δ / 2; have hr : 0 < r := half_pos hδ
      let ω : ℝ := r ^ (2 * D₀)
      let Z : ℝ → EuclideanSpace ℝ (Fin (uniqueEqDim 0)) :=
        fun t ↦ joinZ 0 (r * Real.cos (ω * t)) (r * Real.sin (ω * t))
      have hZ_norm : ∀ t : ℝ, ‖Z t‖ = r := fun t ↦ by
        have hsq : ‖Z t‖ ^ 2 = r ^ 2 := by
          rw [show Z t = joinZ 0 (r * Real.cos (ω * t)) (r * Real.sin (ω * t)) from rfl,
            norm_sq_joinZ, norm_zero, zero_pow two_ne_zero, zero_add]
          nlinarith [Real.cos_sq_add_sin_sq (ω * t)]
        nlinarith [norm_nonneg (Z t), hr]
      refine ⟨Z, ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩,
        by rw [sub_zero, hZ_norm]; exact half_lt_self hδ, hZ_norm⟩
      have hlin : HasDerivAt (fun u : ℝ ↦ ω * u) ω t :=
        ((hasDerivAt_id' t).const_mul ω).congr_deriv (by simp)
      have ha : HasDerivWithinAt (fun u ↦ r * Real.cos (ω * u)) (-ω * (r * Real.sin (ω * t)))
          (Ici 0) t :=
        (((Real.hasDerivAt_cos (ω * t)).comp t hlin).const_mul r).hasDerivWithinAt.congr_deriv
          (by ring)
      have hb : HasDerivWithinAt (fun u ↦ r * Real.sin (ω * u)) (ω * (r * Real.cos (ω * t)))
          (Ici 0) t :=
        (((Real.hasDerivAt_sin (ω * t)).comp t hlin).const_mul r).hasDerivWithinAt.congr_deriv
          (by ring)
      refine (hasDerivWithinAt_joinZ
        (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin (evenDim 0)))).hasDerivWithinAt
        ha hb).congr_deriv ?_
      have hsq_sum : (0 : ℝ) + (r * Real.cos (ω * t)) ^ 2 + (r * Real.sin (ω * t)) ^ 2 =
          r ^ 2 := by nlinarith [Real.cos_sq_add_sin_sq (ω * t)]
      have hF_zero : polyField (extendEvenPoly F) (rotATranspose (r * Real.cos (ω * t))
          (r * Real.sin (ω * t)) 0) = 0 := by
        ext i; exact Fin.elim0 (Fin.cast (by simp [evenDim, halfDim]) i)
      have hJ0 : rotJ (0 : EuclideanSpace ℝ (Fin (evenDim 0))) = 0 := map_zero rotJ
      dsimp only [Z]
      rw [polyField_uniqueEqPoly_joinZ, hF_zero, rotA_def, hJ0]
      simp only [smul_zero, add_zero, norm_zero, zero_pow two_ne_zero]
      rw [hsq_sum, ← pow_mul]
  obtain ⟨Z, hsol, hinit, hnorm⟩ := hex
  have htend : Tendsto (fun t ↦ ‖Z t‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, norm_zero] using
      (continuous_norm.tendsto 0).comp (hattr Z hsol hinit)
  rw [show (fun t ↦ ‖Z t‖) = fun _ ↦ δ / 2 from funext hnorm] at htend
  have hzero : (0 : ℝ) = δ / 2 := tendsto_nhds_unique htend tendsto_const_nhds
  linarith

end InvariantSubspacePeriodicity

/-! ### 6. Concrete Witnesses (Even & Odd Dimensions, Stable & Unstable) -/

section Witnesses

private lemma totalDegree_neg_le {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) :
    (-p).totalDegree ≤ p.totalDegree := by
  rw [← neg_one_smul R p]; exact MvPolynomial.totalDegree_smul_le (-1 : R) p

/-- Even-dimensional stable witness (`N₀ = 2`, `D₀ = 1`, `N₁ = 4`). -/
theorem sampleUniqueEq_even_stable_witness :
    let F : Fin 2 → MvPolynomial (Fin 2) ℚ := ![-MvPolynomial.X 0, -MvPolynomial.X 1]
    (∀ i, (uniqueEqPoly 1 F i).IsHomogeneous 3) ∧
      polyField (uniqueEqPoly 1 F) ⁻¹' {0} = {0} ∧
      ODE.IsLyapunovStable (polyField (uniqueEqPoly 1 F)) 0 := by
  intro F
  have hF_hom : ∀ j : Fin 2, (F j).IsHomogeneous 1 := fun j ↦ by
    fin_cases j <;> exact (MvPolynomial.isHomogeneous_X ℚ _).neg
  have hF_stab : ODE.IsLyapunovStable (polyField F) 0 := by
    rw [ODE.isLyapunovStable_iff]
    refine ⟨by ext j; fin_cases j <;> simp [polyField_def, F], fun ε hε ↦
      ⟨ε, hε, fun T hT x hx hx0 t ht ↦ ?_⟩⟩
    have hder : ∀ u ∈ Icc 0 T,
        HasDerivWithinAt (fun r ↦ ‖x r‖ ^ 2) (-2 * ‖x u‖ ^ 2) (Icc 0 T) u := fun u hu ↦ by
      have hx' := hx.hasDerivWithinAt hu
      have hpoly : polyField F (x u) = -x u := by ext j; fin_cases j <;> simp [polyField_def, F]
      simp_rw [← real_inner_self_eq_norm_sq]
      refine (HasDerivWithinAt.inner ℝ hx' hx').congr_deriv ?_
      rw [hpoly, inner_neg_left, inner_neg_right, real_inner_self_eq_norm_sq]; ring
    have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun r ↦ ‖x r‖ ^ 2)
      (V' := fun u ↦ -2 * ‖x u‖ ^ 2) (lam := 0) (hx.continuousOn.norm.pow 2)
      (fun u hu ↦ ((hder u (Ico_subset_Icc_self hu)).mono
        (Icc_subset_Icc_left hu.1)).mono_of_mem_nhdsWithin (mem_of_superset
          (inter_mem_nhdsWithin (Ici u) (Iio_mem_nhds hu.2)) fun _ hs ↦ ⟨hs.1, hs.2.le⟩))
      (fun u _ ↦ by nlinarith [sq_nonneg (‖x u‖)]) ht
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hgron; rw [sub_zero] at hx0 ⊢
    exact lt_of_pow_lt_pow_left₀ 2 hε.le
      (hgron.trans_lt (sq_lt_sq' (by linarith [norm_nonneg (x 0)]) hx0))
  obtain ⟨hhom, hpre, heq⟩ := unique_equilibrium_by_rotation (by omega : 1 ≤ 1) hF_hom
  exact ⟨hhom, hpre, heq.mpr hF_stab⟩

/-- Even-dimensional unstable witness (`N₀ = 2`, `D₀ = 1`, `N₁ = 4`). -/
theorem sampleUniqueEq_even_unstable_witness :
    let F : Fin 2 → MvPolynomial (Fin 2) ℚ := ![MvPolynomial.X 0, -MvPolynomial.X 1]
    (∀ i, (uniqueEqPoly 1 F i).IsHomogeneous 3) ∧
      polyField (uniqueEqPoly 1 F) ⁻¹' {0} = {0} ∧
      ¬ ODE.IsLyapunovStable (polyField (uniqueEqPoly 1 F)) 0 := by
  intro F
  have hF_hom : ∀ j : Fin 2, (F j).IsHomogeneous 1 := fun j ↦ by
    fin_cases j
    · exact MvPolynomial.isHomogeneous_X ℚ 0
    · exact (MvPolynomial.isHomogeneous_X ℚ 1).neg
  have hF_unstab : ¬ ODE.IsLyapunovStable (polyField F) 0 := by
    intro hstab; obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 1 zero_lt_one
    let T : ℝ := 2 / δ; have hT : 0 ≤ T := by positivity
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![(δ / 2) * Real.exp t, 0]
    have hx_sol : ODE.IsLocalForwardODESol (polyField F) univ (x 0) T x := by
      refine ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
      have hpi : HasDerivWithinAt (fun u (j : Fin 2) ↦ (x u) j)
          (fun j ↦ polyField F (x t) j) (Icc 0 T) t := by
        rw [hasDerivWithinAt_pi]; intro j; fin_cases j
        · simpa [x, polyField_def, F] using
            ((Real.hasDerivAt_exp t).const_mul (δ / 2)).hasDerivWithinAt
        · simpa [x, polyField_def, F] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
      exact ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivWithinAt t hpi).congr_deriv (by
        ext j; fin_cases j <;> rfl)
    have hx0 : ‖x 0 - 0‖ < δ := by
      rw [sub_zero]; have hsq : ‖x 0‖ ^ 2 = (δ / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, abs_of_pos hδ]
      nlinarith [norm_nonneg (x 0), hδ]
    have hbd := hδ_stab T hT x hx_sol hx0 T ⟨hT, le_rfl⟩; rw [sub_zero] at hbd
    have hcoord : |(x T) 0| ≤ ‖x T‖ := by simpa using PiLp.norm_apply_le (x T) 0
    have h1 : (δ / 2) * Real.exp T < 1 := by
      simpa [x, abs_of_pos (mul_pos (half_pos hδ) (Real.exp_pos T))] using hcoord.trans_lt hbd
    have h2 : 1 + δ / 2 ≤ (δ / 2) * Real.exp T := by
      have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp T) (half_pos hδ).le
      have heq : (δ / 2) * (T + 1) = 1 + δ / 2 := by dsimp [T]; field_simp [hδ.ne']
      linarith
    linarith
  obtain ⟨hhom, hpre, heq⟩ := unique_equilibrium_by_rotation (by omega : 1 ≤ 1) hF_hom
  exact ⟨hhom, hpre, fun h ↦ hF_unstab (heq.mp h)⟩

/-- Odd-dimensional stable and unstable lift witnesses (`N₀ = 3`, `D₀ = 5`, `N₁ = 6`). -/
theorem sampleUniqueEq_odd_lift_witness :
    let F_stab : Fin 3 → MvPolynomial (Fin 3) ℚ :=
      liftPoly 3 ![-MvPolynomial.X 0, -MvPolynomial.X 1] (MvPolynomial.C (-1))
    let F_unstab : Fin 3 → MvPolynomial (Fin 3) ℚ :=
      liftPoly 3 ![MvPolynomial.X 0, -MvPolynomial.X 1] (MvPolynomial.C 1)
    (∀ i, (uniqueEqPoly 5 F_stab i).IsHomogeneous 11) ∧
      polyField (uniqueEqPoly 5 F_stab) ⁻¹' {0} = {0} ∧
      ODE.IsLyapunovStable (polyField (uniqueEqPoly 5 F_stab)) 0 ∧
    (∀ i, (uniqueEqPoly 5 F_unstab i).IsHomogeneous 11) ∧
      polyField (uniqueEqPoly 5 F_unstab) ⁻¹' {0} = {0} ∧
      ¬ ODE.IsLyapunovStable (polyField (uniqueEqPoly 5 F_unstab)) 0 := by
  intro F_stab F_unstab
  let P_stab : Fin 2 → MvPolynomial (Fin 2) ℚ := ![-MvPolynomial.X 0, -MvPolynomial.X 1]
  let P_unstab : Fin 2 → MvPolynomial (Fin 2) ℚ := ![MvPolynomial.X 0, -MvPolynomial.X 1]
  have hP_stab : ∀ j : Fin 2, (P_stab j).totalDegree ≤ 3 := fun j ↦ by
    fin_cases j <;> dsimp [P_stab] <;> exact (totalDegree_neg_le _).trans (by simp)
  have hP_unstab : ∀ j : Fin 2, (P_unstab j).totalDegree ≤ 3 := fun j ↦ by
    fin_cases j <;> dsimp [P_unstab] <;> [simp; exact (totalDegree_neg_le _).trans (by simp)]
  have hb_stab : (MvPolynomial.C (-1 : ℚ) : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_C (-1 : ℚ)).trans_le (by norm_num)
  have hb_unstab : (MvPolynomial.C (1 : ℚ) : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_C (1 : ℚ)).trans_le (by norm_num)
  have hhom_stab := fun j ↦ isHomogeneous_liftPoly (by omega) hP_stab hb_stab j
  have hhom_unstab := fun j ↦ isHomogeneous_liftPoly (by omega) hP_unstab hb_unstab j
  have heq_stab : polyField F_stab = liftField 3 P_stab (MvPolynomial.C (-1)) :=
    funext fun _ ↦ by rw [polyField_def, liftField_def]
  have heq_unstab : polyField F_unstab = liftField 3 P_unstab (MvPolynomial.C 1) :=
    funext fun _ ↦ by rw [polyField_def, liftField_def]
  obtain ⟨hs1, hs2, hs3⟩ := unique_equilibrium_by_rotation (by omega : 1 ≤ 5) hhom_stab
  obtain ⟨hu1, hu2, hu3⟩ := unique_equilibrium_by_rotation (by omega : 1 ≤ 5) hhom_unstab
  refine ⟨hs1, hs2, hs3.mpr ?_, hu1, hu2, fun h ↦ ?_⟩
  · rw [heq_stab]; exact sampleStableLift_witness
  · have h' := hu3.mp h; rw [heq_unstab] at h'; exact sampleUnstableLift_witness h'

end Witnesses

end Papers.arxiv_2609_22058

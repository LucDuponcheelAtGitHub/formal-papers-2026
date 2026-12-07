module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xerxes D. Arsiwalla, Fernando Olivie
   Méndez Méndez, "Pre-Lie Structures for Semisimple Lie Algebras", arXiv:2603.11218 (v1),
   https://arxiv.org/abs/2603.11218. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.Admissible.Akivis
public import Papers.arxiv_2603_11218.AntiFlexible

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Structure Constants, Projection Order, Akivis Bridges, and $p = 1$ Solution Classes

Formalization of Section 3 of Xerxes D. Arsiwalla and Fernando Olivie Méndez Méndez,
*Pre-Lie Structures for Semisimple Lie Algebras* (`arXiv:2603.11218v1`).

## Main declarations

- `structConstMul`, `isPreAlgebraicStructure_structConstMul_iff`: finite-dimensional bilinear
  product specified by structure constants `d : Fin n → Fin n → Fin n → R` and the
  pre-algebraic structure-constant relation `d i j k - d j i k = c i j k` (Definition 3.1,
  Eq. (13)).
- `l0Norm`, `basisProjectionOrder`, `structConstProjectionOrder`: $\ell_0$-norm and
  basis-dependent projection order $p$ (Definition 3.2).
- `akivisAlgebraCommutatorAkivisBilinAlg`, `isLieAdmissible_of_akivis_vanishing`: canonical
  bridge between pre-algebraic bilinear multiplications and PaperLib's `AkivisAlgebra`
  (Definition 3.3).
- `isAntiFlexible_iff_basis_eqs`, `structConst_afa_eq`, `classI_assoc_solution`,
  `classII_quadratic_iff`, `classIII_associator_formula`, `classIV_equation_iff`: basis
  criteria (Eqs. (15)–(18)) and $p = 1$ Solution Classes I–IV.
- `ex31RepairedMul`, `ex32Mul`, `ex33FamilyMul`, `ex33RepairedMul`: $p = 1$ solvable AFA
  constructions in Solution Classes II, III, and IV (Examples 3.1–3.3).

## Source correspondence

- `csa1.tex` (`arXiv:2603.11218v1`):
  - Definition 3.1 (`csa1.tex:336–348`) & Eq. (13) (`csa1.tex:351–354`) — `structConstMul`,
    `isPreAlgebraicStructure_structConstMul_iff`
  - Definition 3.2 (`csa1.tex:359–366`) — `l0Norm`, `basisProjectionOrder`,
    `structConstProjectionOrder`
  - Definition 3.3 (`csa1.tex:372–379`) — `akivisAlgebraCommutatorAkivisBilinAlg`,
    `isLieAdmissible_of_akivis_vanishing`
  - Eqs. (15)–(18) (`csa1.tex:386–412`) — `isAntiFlexible_iff_basis_eqs`,
    `structConst_afa_eq`
  - Solution Classes I–IV (Eqs. (19)–(32), `csa1.tex:429–505`) — `classI_assoc_solution`,
    `classII_quadratic_iff`, `classIII_associator_formula`, `classIV_equation_iff`
  - Examples 3.1–3.3 (`csa1.tex:590–654`) — `ex31RepairedMul`, `ex32Mul`, `ex33FamilyMul`,
    `ex33RepairedMul`

## Formalization notes

- Example 3.1 (`csa1.tex:590–605`): `d(1,2,2)` and `d(2,1,2)` are printed swapped on
  `csa1.tex:600`; matching `c_{122} = 1` requires `d(1,2,2) = δ` and `d(2,1,2) = i δ` with
  `δ = (1 + i)/2` (or `d(1,2,2) = (1 - i)/2`, `d(2,1,2) = -i (1 - i)/2`), whereas
  `d(3,1,3) = δ`, `d(1,3,3) = ±i δ` on `csa1.tex:601` already satisfies `[e₃, e₁] = e₃`.
- Example 3.3 (`csa1.tex:627–654`): setting `d(1,1,1) = a`, `d(2,2,1) = b`, `d(1,2,1) = 1/2`,
  `d(2,1,1) = -1/2` yields an AFA if and only if `a * b = 1/4`; the printed values `a = 1, b = 1`
  fail `(e₁, e₂, e₂) = (e₂, e₂, e₁)` (`-(3/4) e₁ ≠ (3/4) e₁`).
-/

public section

namespace Papers.arxiv_2603_11218

open LinearMap

/-! ### 1. Structure Constants (Definition 3.1) and Projection Order (Definition 3.2) -/

section StructureConstants

variable {R : Type*} [CommRing R]

/-- Definition 3.1: `R`-bilinear multiplication on `Fin n → R` defined by structure constants
`d : Fin n → Fin n → Fin n → R`, so `(eᵢ · eⱼ)_k = d i j k`. -/
def structConstMul {n : ℕ} (d : Fin n → Fin n → Fin n → R) :
    (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) :=
  LinearMap.mk₂ R
    (fun x y k ↦ ∑ i : Fin n, ∑ j : Fin n, x i * y j * d i j k)
    (fun x₁ x₂ y ↦ by
      ext k; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c x y ↦ by
      ext k; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring)
    (fun x y₁ y₂ ↦ by
      ext k; simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c x y ↦ by
      ext k; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring)

/-- Evaluation of `structConstMul d` on standard basis vectors `Pi.single i 1` and
`Pi.single j 1`. -/
@[simp, grind =]
theorem structConstMul_single_single {n : ℕ} (d : Fin n → Fin n → Fin n → R) (i j k : Fin n) :
    structConstMul d (Pi.single i 1) (Pi.single j 1) k = d i j k := by
  simp [structConstMul, Pi.single_apply]

/-- Eq. (13) (`csa1.tex:351–354`): `structConstMul d` has commutator bracket given by structure
constants `c` if and only if `d i j k - d j i k = c i j k` for all `i, j, k`. -/
theorem isPreAlgebraicStructure_structConstMul_iff {n : ℕ}
    (d c : Fin n → Fin n → Fin n → R) :
    commBracket (structConstMul d) = structConstMul c ↔
      ∀ i j k : Fin n, d i j k - d j i k = c i j k := by
  refine ⟨fun h i j k ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrFun (DFunLike.congr_fun (DFunLike.congr_fun h (Pi.single i 1))
      (Pi.single j 1)) k
    simpa [commBracket_apply] using h1
  · refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ funext fun k ↦ ?_
    dsimp only [commBracket_apply, structConstMul, LinearMap.mk₂_apply, Pi.sub_apply]
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n, y i * x j * d i j k) =
          ∑ i : Fin n, ∑ j : Fin n, x i * y j * d j i k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← h i j k]
    ring

/-- Definition 3.2 (`csa1.tex:359–366`): $\ell_0$-norm `|v|₀` counting the number of non-zero
entries of a coordinate vector `v : ι → R`. -/
def l0Norm {ι : Type*} [Fintype ι] [DecidableEq R] (v : ι → R) : ℕ :=
  (Finset.univ.filter (fun k ↦ v k ≠ 0)).card

@[simp]
theorem l0Norm_apply {ι : Type*} [Fintype ι] [DecidableEq R] (v : ι → R) :
    l0Norm v = (Finset.univ.filter (fun k ↦ v k ≠ 0)).card := by rfl

/-- Definition 3.2: basis-dependent projection order `p` of an `R`-bilinear product `mul` with
respect to a finite basis `b : Module.Basis ι R U`. -/
noncomputable def basisProjectionOrder {ι U : Type*} [Fintype ι] [DecidableEq R]
    [AddCommGroup U] [Module R U] (b : Module.Basis ι R U) (mul : U →ₗ[R] U →ₗ[R] U) : ℕ :=
  Finset.univ.sup (fun p : ι × ι ↦ l0Norm (b.repr (mul (b p.1) (b p.2))))

/-- Definitional unfolding of `basisProjectionOrder`. -/
theorem basisProjectionOrder_def {ι U : Type*} [Fintype ι] [DecidableEq R]
    [AddCommGroup U] [Module R U] (b : Module.Basis ι R U) (mul : U →ₗ[R] U →ₗ[R] U) :
    basisProjectionOrder b mul =
      Finset.univ.sup (fun p : ι × ι ↦ l0Norm (b.repr (mul (b p.1) (b p.2)))) := by rfl

/-- Projection order of `structConstMul d` in the standard coordinate basis of `Fin n → R`. -/
def structConstProjectionOrder {n : ℕ} [DecidableEq R]
    (d : Fin n → Fin n → Fin n → R) : ℕ :=
  Finset.univ.sup (fun p : Fin n × Fin n ↦ l0Norm (fun k ↦ d p.1 p.2 k))

/-- `structConstProjectionOrder d` bounds the number of non-zero entries of every basis product
`eᵢ · eⱼ`. -/
theorem l0Norm_structConst_le_projectionOrder {n : ℕ} [DecidableEq R]
    (d : Fin n → Fin n → Fin n → R) (i j : Fin n) :
    l0Norm (fun k ↦ d i j k) ≤ structConstProjectionOrder d :=
  Finset.le_sup (f := fun p : Fin n × Fin n ↦ l0Norm (fun k ↦ d p.1 p.2 k))
    (Finset.mem_univ (i, j))

end StructureConstants

/-! ### 2. Akivis Algebra Bridge (Definition 3.3) -/

section AkivisBridge

variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]

/-- Definition 3.3 (`csa1.tex:372–379`): every `R`-bilinear multiplication `mul` equips
`CommutatorAkivis (BilinAlg mul)` with a canonical `AkivisAlgebra R` structure whose bracket is
the commutator and whose ternary operation `akivisAssoc` is the associator of `mul`. -/
abbrev akivisAlgebraCommutatorAkivisBilinAlg (mul : U →ₗ[R] U →ₗ[R] U) :
    AkivisAlgebra R (CommutatorAkivis (BilinAlg mul)) :=
  inferInstance

/-- The ternary Akivis associator on `CommutatorAkivis (BilinAlg mul)` agrees with
`mulAssociator mul`. -/
private theorem akivisAssoc_commutatorAkivis_bilinAlg (mul : U →ₗ[R] U →ₗ[R] U) (x y z : U) :
    (akivisAssoc
      (CommutatorAkivis.toCommAkivis (toBilinAlg mul x))
      (CommutatorAkivis.toCommAkivis (toBilinAlg mul y))
      (CommutatorAkivis.toCommAkivis (toBilinAlg mul z))).val =
    mulAssociator mul x y z :=
  rfl

/-- An `R`-bilinear product `mul` is Lie-admissible if and only if the six-term alternating sum of
`akivisAssoc` vanishes in `CommutatorAkivis (BilinAlg mul)`. -/
theorem isLieAdmissible_of_akivis_vanishing (mul : U →ₗ[R] U →ₗ[R] U)
    (h : ∀ x y z : U,
      mulAssociator mul x y z + mulAssociator mul y z x + mulAssociator mul z x y -
        mulAssociator mul y x z - mulAssociator mul x z y - mulAssociator mul z y x = 0) :
    IsLieAdmissible mul := by
  rw [isLieAdmissible_iff_cyclicSum_algCurvature_eq_zero]
  intro u v w
  have hu := h v u w
  simp only [cyclicSum_apply, algCurvature_eq_sub_mulAssociator]
  rw [← hu]
  abel_nf

end AkivisBridge

/-! ### 3. Basis Criteria (Eqs. (15)–(18)) and $p = 1$ Solution Classes I–IV -/

section SolutionClasses

variable {R : Type*} [CommRing R]

/-- Eqs. (15)–(16) (`csa1.tex:386–389`): an `R`-bilinear multiplication `mul` on
`Fin n → R` is anti-flexible if and only if `(eᵢ, eⱼ, eⱼ) = (eⱼ, eⱼ, eᵢ)` for all `i ≠ j` and
`(eᵢ, eⱼ, eₘ) = (eₘ, eⱼ, eᵢ)` for all pairwise distinct `i, j, m`. -/
theorem isAntiFlexible_iff_basis_eqs {n : ℕ}
    (mul : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)) :
    IsAntiFlexible mul ↔
      (∀ i j : Fin n, i ≠ j →
        mulAssociator mul (Pi.single i 1) (Pi.single j 1) (Pi.single j 1) =
          mulAssociator mul (Pi.single j 1) (Pi.single j 1) (Pi.single i 1)) ∧
      (∀ i j m : Fin n, i ≠ j → j ≠ m → i ≠ m →
        mulAssociator mul (Pi.single i 1) (Pi.single j 1) (Pi.single m 1) =
          mulAssociator mul (Pi.single m 1) (Pi.single j 1) (Pi.single i 1)) := by
  refine ⟨fun h ↦ ⟨fun i j _ ↦ h _ _ _, fun i j m _ _ _ ↦ h _ _ _⟩, fun ⟨h2, h3⟩ x y z ↦ ?_⟩
  have hx : x = ∑ i : Fin n, x i • Pi.single i 1 := by
    ext a; simp [Finset.sum_apply, Pi.single_apply]
  have hy : y = ∑ j : Fin n, y j • Pi.single j 1 := by
    ext a; simp [Finset.sum_apply, Pi.single_apply]
  have hz : z = ∑ m : Fin n, z m • Pi.single m 1 := by
    ext a; simp [Finset.sum_apply, Pi.single_apply]
  have hbasis : ∀ i j m : Fin n,
      mulAssociator mul (Pi.single i 1) (Pi.single j 1) (Pi.single m 1) =
        mulAssociator mul (Pi.single m 1) (Pi.single j 1) (Pi.single i 1) := by
    intro i j m
    by_cases him : i = m
    · subst him; rfl
    · by_cases hjm : j = m
      · subst hjm; exact h2 i j him
      · by_cases hij : i = j
        · subst hij; exact (h2 m i (Ne.symm him)).symm
        · exact h3 i j m hij hjm him
  rw [hx, hy, hz]
  simp only [mulAssociator_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  have hswap1 :
      ∑ m : Fin n, ∑ j : Fin n, ∑ i : Fin n, (z m * (y j * x i)) •
          mul (mul (Pi.single i 1) (Pi.single j 1)) (Pi.single m 1) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n, (x i * (y j * z m)) •
          mul (mul (Pi.single i 1) (Pi.single j 1)) (Pi.single m 1) := by
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun m _ ↦ ?_
    exact congrArg₂ (· • ·) (by ring) rfl
  have hswap2 :
      ∑ m : Fin n, ∑ j : Fin n, ∑ i : Fin n, (z m * y j * x i) •
          mul (Pi.single i 1) (mul (Pi.single j 1) (Pi.single m 1)) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n, (x i * (y j * z m)) •
          mul (Pi.single i 1) (mul (Pi.single j 1) (Pi.single m 1)) := by
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun m _ ↦ ?_
    exact congrArg₂ (· • ·) (by ring) rfl
  rw [hswap1, hswap2]
  simp only [← Finset.sum_sub_distrib, ← smul_sub]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun m _ ↦ ?_
  have hb := hbasis i j m
  simp only [mulAssociator_apply] at hb
  rw [← mul_assoc (x i) (y j) (z m), ← smul_sub, hb]

/-- Coordinate expansion of the associator `(eᵢ, eⱼ, eₘ)_l` in structure constants `d`. -/
theorem structConst_associator_apply {n : ℕ} (d : Fin n → Fin n → Fin n → R) (i j m l : Fin n) :
    mulAssociator (structConstMul d) (Pi.single i 1) (Pi.single j 1) (Pi.single m 1) l =
      ∑ k : Fin n, (d i j k * d k m l - d i k l * d j m k) := by
  simp only [mulAssociator_apply, structConstMul, LinearMap.mk₂_apply, Pi.sub_apply,
    Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm (d j m k) (d i k l)

/-- Eqs. (17)–(18) (`csa1.tex:404–412`): structure-constant condition for
`(eᵢ, eⱼ, eₘ) = (eₘ, eⱼ, eᵢ)`. -/
theorem structConst_afa_eq {n : ℕ} (d : Fin n → Fin n → Fin n → R) (i j m l : Fin n) :
    mulAssociator (structConstMul d) (Pi.single i 1) (Pi.single j 1) (Pi.single m 1) l =
      mulAssociator (structConstMul d) (Pi.single m 1) (Pi.single j 1) (Pi.single i 1) l ↔
    ∑ k : Fin n, (d i j k * d k m l - d i k l * d j m k) =
      ∑ k : Fin n, (d m j k * d k i l - d m k l * d j i k) := by
  rw [structConst_associator_apply, structConst_associator_apply]

/-- Solution Class I (Eq. (19), `csa1.tex:430–432`): when the associative structure-constant
vanishing condition `∑ k, (d i j k * d k m l - d i k l * d j m k) = 0` holds, `structConstMul d`
is associative (hence a trivial AFA). -/
theorem classI_assoc_solution {n : ℕ} (d : Fin n → Fin n → Fin n → R)
    (hass : ∀ i j m l : Fin n,
      ∑ k : Fin n, (d i j k * d k m l - d i k l * d j m k) = 0) :
    IsAssociative (structConstMul d) := by
  rw [isAssociative_iff_mulAssociator_eq_zero]
  intro x y z
  have hx : x = ∑ i : Fin n, x i • Pi.single i 1 := by
    ext a; simp [Finset.sum_apply, Pi.single_apply]
  have hy : y = ∑ j : Fin n, y j • Pi.single j 1 := by
    ext a; simp [Finset.sum_apply, Pi.single_apply]
  have hz : z = ∑ m : Fin n, z m • Pi.single m 1 := by
    ext a; simp [Finset.sum_apply, Pi.single_apply]
  have hbasis : ∀ i j m l : Fin n,
      mulAssociator (structConstMul d) (Pi.single i 1) (Pi.single j 1) (Pi.single m 1) l = 0 := by
    intro i j m l
    rw [structConst_associator_apply]
    exact hass i j m l
  rw [hx, hy, hz]
  ext l
  simp only [mulAssociator_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.sum_apply, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (∑ i : Fin n, z i * ∑ j : Fin n, y j * ∑ m : Fin n, x m *
        structConstMul d (structConstMul d (Pi.single m 1) (Pi.single j 1)) (Pi.single i 1) l) -
      (∑ i : Fin n, z i * ∑ j : Fin n, y j * ∑ m : Fin n, x m *
        structConstMul d (Pi.single m 1) (structConstMul d (Pi.single j 1) (Pi.single i 1)) l) =
      ∑ i : Fin n, z i * ∑ j : Fin n, y j * ∑ m : Fin n, x m *
        (structConstMul d (structConstMul d (Pi.single m 1) (Pi.single j 1)) (Pi.single i 1) l -
         structConstMul d (Pi.single m 1)
           (structConstMul d (Pi.single j 1) (Pi.single i 1)) l) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    _ = 0 := by
      apply Finset.sum_eq_zero; intro i _
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero; intro j _
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero; intro m _
      have h0 := hbasis m j i l
      simp only [mulAssociator_apply, Pi.sub_apply] at h0
      rw [h0, mul_zero]

/-- Solution Class II (Eqs. (20)–(22), `csa1.tex:443–454`): over `ℂ`,
`d_iji ^ 2 = -(d_iji - c_iji) ^ 2` holds if and only if `d_iji = ((1 + I) / 2) * c_iji` or
`d_iji = ((1 - I) / 2) * c_iji`. -/
theorem classII_quadratic_iff (d c : ℂ) :
    d ^ 2 = -(d - c) ^ 2 ↔
      d = (1 + Complex.I) / 2 * c ∨ d = (1 - Complex.I) / 2 * c := by
  have hfac : d ^ 2 + (d - c) ^ 2 =
      2 * (d - (1 + Complex.I) / 2 * c) * (d - (1 - Complex.I) / 2 * c) := by
    calc
      d ^ 2 + (d - c) ^ 2 = 2 * d ^ 2 - 2 * d * c + c ^ 2 := by ring
      _ = 2 * d ^ 2 - 2 * d * c + ((1 - Complex.I ^ 2) / 2) * c ^ 2 := by
        rw [Complex.I_sq]; ring
      _ = 2 * (d - (1 + Complex.I) / 2 * c) * (d - (1 - Complex.I) / 2 * c) := by ring
  constructor
  · intro h
    have h0 : 2 * (d - (1 + Complex.I) / 2 * c) * (d - (1 - Complex.I) / 2 * c) = 0 := by
      rw [← hfac, h, neg_add_cancel]
    rcases mul_eq_zero.mp h0 with h1 | h2
    · rcases mul_eq_zero.mp h1 with h20 | h1'
      · norm_num at h20
      · exact Or.inl (sub_eq_zero.mp h1')
    · exact Or.inr (sub_eq_zero.mp h2)
  · rintro (rfl | rfl)
    · calc
        ((1 + Complex.I) / 2 * c) ^ 2 = ((1 + 2 * Complex.I + Complex.I ^ 2) / 4) * c ^ 2 := by
          ring
        _ = (Complex.I / 2) * c ^ 2 := by rw [Complex.I_sq]; ring
        _ = -(((1 + Complex.I) / 2 * c - c) ^ 2) := by
          have : ((1 + Complex.I) / 2 * c - c) ^ 2 =
              ((1 - 2 * Complex.I + Complex.I ^ 2) / 4) * c ^ 2 := by ring
          rw [this, Complex.I_sq]; ring
    · calc
        ((1 - Complex.I) / 2 * c) ^ 2 = ((1 - 2 * Complex.I + Complex.I ^ 2) / 4) * c ^ 2 := by
          ring
        _ = (-Complex.I / 2) * c ^ 2 := by rw [Complex.I_sq]; ring
        _ = -(((1 - Complex.I) / 2 * c - c) ^ 2) := by
          have : ((1 - Complex.I) / 2 * c - c) ^ 2 =
              ((1 + 2 * Complex.I + Complex.I ^ 2) / 4) * c ^ 2 := by ring
          rw [this, Complex.I_sq]; ring

/-- Solution Class III (Eq. (27), `csa1.tex:474–476`): when `d i j k = 0` for `k ≠ i`,
`d j i k = 0`, and `d i i k = 0` for `k ≠ l`, the associator `(eᵢ, eⱼ, eᵢ)` evaluates to
`d i i l * d i j i • e_l`. -/
theorem classIII_associator_formula {n : ℕ} (d : Fin n → Fin n → Fin n → R) (i j l : Fin n)
    (hij : ∀ k : Fin n, d i j k = if k = i then d i j i else 0)
    (hji : ∀ k : Fin n, d j i k = 0)
    (hii : ∀ k : Fin n, d i i k = if k = l then d i i l else 0) :
    mulAssociator (structConstMul d) (Pi.single i 1) (Pi.single j 1) (Pi.single i 1) l =
      d i i l * d i j i := by
  rw [structConst_associator_apply]
  have hterm : ∀ k : Fin n, d i j k * d k i l - d i k l * d j i k =
      if k = i then d i i l * d i j i else 0 := by
    intro k
    rw [hij k, hji k, mul_zero, sub_zero]
    split_ifs with hki
    · subst hki
      simp [mul_comm]
    · exact zero_mul _
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Solution Class IV (Eqs. (29)–(30), `csa1.tex:488–495`): when `d j j l ≠ 0` in
an integral domain of characteristic `≠ 2`, `d i j j * d j j l = -d j i j * d j j l` with
`d i j j - d j i j = c i j j` forces `2 * d i j j = c i j j` and `d j i j = -d i j j`. -/
theorem classIV_equation_iff {D : Type*} [CommRing D] [IsDomain D]
    (dijj djij djjl cijj : D) (hpre : dijj - djij = cijj) (hdjjl : djjl ≠ 0) :
    dijj * djjl = -djij * djjl ↔ 2 * dijj = cijj ∧ djij = -dijj := by
  constructor
  · intro h
    have h1 : (dijj + djij) * djjl = 0 := by
      calc
        (dijj + djij) * djjl = dijj * djjl - (-djij * djjl) := by ring
        _ = 0 := sub_eq_zero.mpr h
    have hsum : dijj + djij = 0 := (mul_eq_zero.mp h1).resolve_right hdjjl
    refine ⟨?_, ?_⟩
    · linear_combination hsum + hpre
    · linear_combination hsum
  · rintro ⟨_, hneg⟩
    rw [hneg]; ring

end SolutionClasses

/-! ### 4. Examples 3.1, 3.2, and 3.3 -/

section ExamplesSection3

/-- Example 3.1 (repaired Class II solution on `[e₁, e₂] = e₂, [e₃, e₁] = e₃`): structure
constants `d(1,2,2) = δ`, `d(2,1,2) = i δ`, `d(3,1,3) = δ`, `d(1,3,3) = i δ` with
`δ = (1 + I) / 2`. -/
noncomputable def ex31RepairedMul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  let δ : ℂ := (1 + Complex.I) / 2
  LinearMap.mk₂ ℂ
    (fun x y ↦ ![0, δ * x 0 * y 1 + Complex.I * δ * x 1 * y 0,
      δ * x 2 * y 0 + Complex.I * δ * x 0 * y 2])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)

/-- `ex31RepairedMul` is an anti-flexible product whose commutator bracket is
`[e₁, e₂] = e₂`, `[e₃, e₁] = e₃`, `[e₂, e₃] = 0`. -/
theorem ex31RepairedMul_isAntiFlexible_and_brackets :
    IsAntiFlexible ex31RepairedMul ∧
      commBracket ex31RepairedMul ![1, 0, 0] ![0, 1, 0] = ![0, 1, 0] ∧
      commBracket ex31RepairedMul ![0, 0, 1] ![1, 0, 0] = ![0, 0, 1] ∧
      commBracket ex31RepairedMul ![0, 1, 0] ![0, 0, 1] = 0 := by
  refine ⟨fun x y z ↦ ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [mulAssociator_apply, ex31RepairedMul] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring
  · ext i; fin_cases i <;> simp [commBracket_apply, ex31RepairedMul]; ring_nf;
      simp [Complex.I_sq]; ring
  · ext i; fin_cases i <;> simp [commBracket_apply, ex31RepairedMul]; ring_nf;
      simp [Complex.I_sq]; ring
  · ext i; fin_cases i <;> simp [commBracket_apply, ex31RepairedMul]

/-- Example 3.2 (Class III solution on `[e₁, e₂] = e₁` in 3 dimensions): `d(1,1,1) = 1`,
`d(2,2,2) = 1`, `d(1,2,1) = 1`, all other structure constants zero. -/
def ex32Mul {R : Type*} [CommRing R] : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  LinearMap.mk₂ R
    (fun x y ↦ ![x 0 * y 0 + x 0 * y 1, x 1 * y 1, 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)

/-- `ex32Mul` is a Class III anti-flexible product with commutator `[e₁, e₂] = e₁`,
non-vanishing associator `(e₁, e₂, e₁) = e₁`, and vanishing associator `(e₁, e₂, e₂) = 0`. -/
theorem ex32Mul_properties {R : Type*} [CommRing R] :
    IsAntiFlexible (ex32Mul (R := R)) ∧
      commBracket (ex32Mul (R := R)) ![1, 0, 0] ![0, 1, 0] = ![1, 0, 0] ∧
      mulAssociator (ex32Mul (R := R)) ![1, 0, 0] ![0, 1, 0] ![1, 0, 0] = ![1, 0, 0] ∧
      mulAssociator (ex32Mul (R := R)) ![1, 0, 0] ![0, 1, 0] ![0, 1, 0] = 0 := by
  refine ⟨fun x y z ↦ ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [mulAssociator_apply, ex32Mul] <;> ring
  · ext i; fin_cases i <;> simp [commBracket_apply, ex32Mul]
  · ext i; fin_cases i <;> simp [mulAssociator_apply, ex32Mul]
  · ext i; fin_cases i <;> simp [mulAssociator_apply, ex32Mul]

/-- Example 3.3 (Class IV parametric family on `[e₁, e₂] = e₁`): `d(1,1,1) = a`, `d(2,2,1) = b`,
`d(1,2,1) = 1/2`, `d(2,1,1) = -1/2`, all other structure constants zero. -/
noncomputable def ex33FamilyMul (a b : ℂ) :
    (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ ![a * x 0 * y 0 + b * x 1 * y 1 + (1 / 2 : ℂ) * x 0 * y 1 -
      (1 / 2 : ℂ) * x 1 * y 0, 0, 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp; ring)

@[simp]
theorem ex33FamilyMul_apply (a b : ℂ) (x y : Fin 3 → ℂ) :
    ex33FamilyMul a b x y =
      ![a * x 0 * y 0 + b * x 1 * y 1 + (1 / 2 : ℂ) * x 0 * y 1 -
        (1 / 2 : ℂ) * x 1 * y 0, 0, 0] := by rfl

/-- Sharp characterization of Example 3.3: `ex33FamilyMul a b` has commutator `[e₁, e₂] = e₁` for
all `a, b : ℂ`, and is anti-flexible if and only if `a * b = 1 / 4`. -/
theorem isAntiFlexible_ex33FamilyMul_iff (a b : ℂ) :
    IsAntiFlexible (ex33FamilyMul a b) ↔ a * b = 1 / 4 := by
  constructor
  · intro h
    have h0 := congrFun (h ![1, 0, 0] ![0, 1, 0] ![0, 1, 0]) 0
    simp only [mulAssociator_apply, ex33FamilyMul, LinearMap.mk₂_apply, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add,
      sub_zero] at h0
    linear_combination -h0 / 2
  · intro hab x y z
    ext i
    fin_cases i
    · suffices hgoal :
          (a * (a * x 0 * y 0 + b * x 1 * y 1 + 2⁻¹ * x 0 * y 1 - 2⁻¹ * x 1 * y 0) * z 0 +
              2⁻¹ * (a * x 0 * y 0 + b * x 1 * y 1 + 2⁻¹ * x 0 * y 1 - 2⁻¹ * x 1 * y 0) * z 1 -
              (a * x 0 * (a * y 0 * z 0 + b * y 1 * z 1 + 2⁻¹ * y 0 * z 1 - 2⁻¹ * y 1 * z 0) -
                2⁻¹ * x 1 *
                  (a * y 0 * z 0 + b * y 1 * z 1 + 2⁻¹ * y 0 * z 1 - 2⁻¹ * y 1 * z 0))) -
            (a * (a * z 0 * y 0 + b * z 1 * y 1 + 2⁻¹ * z 0 * y 1 - 2⁻¹ * z 1 * y 0) * x 0 +
              2⁻¹ * (a * z 0 * y 0 + b * z 1 * y 1 + 2⁻¹ * z 0 * y 1 - 2⁻¹ * z 1 * y 0) * x 1 -
              (a * z 0 * (a * y 0 * x 0 + b * y 1 * x 1 + 2⁻¹ * y 0 * x 1 - 2⁻¹ * y 1 * x 0) -
                2⁻¹ * z 1 *
                  (a * y 0 * x 0 + b * y 1 * x 1 + 2⁻¹ * y 0 * x 1 - 2⁻¹ * y 1 * x 0))) = 0 by
        simpa [mulAssociator_apply, ex33FamilyMul] using sub_eq_zero.mp hgoal
      have hsub :
          (a * (a * x 0 * y 0 + b * x 1 * y 1 + 2⁻¹ * x 0 * y 1 - 2⁻¹ * x 1 * y 0) * z 0 +
              2⁻¹ * (a * x 0 * y 0 + b * x 1 * y 1 + 2⁻¹ * x 0 * y 1 - 2⁻¹ * x 1 * y 0) * z 1 -
              (a * x 0 * (a * y 0 * z 0 + b * y 1 * z 1 + 2⁻¹ * y 0 * z 1 - 2⁻¹ * y 1 * z 0) -
                2⁻¹ * x 1 *
                  (a * y 0 * z 0 + b * y 1 * z 1 + 2⁻¹ * y 0 * z 1 - 2⁻¹ * y 1 * z 0))) -
            (a * (a * z 0 * y 0 + b * z 1 * y 1 + 2⁻¹ * z 0 * y 1 - 2⁻¹ * z 1 * y 0) * x 0 +
              2⁻¹ * (a * z 0 * y 0 + b * z 1 * y 1 + 2⁻¹ * z 0 * y 1 - 2⁻¹ * z 1 * y 0) * x 1 -
              (a * z 0 * (a * y 0 * x 0 + b * y 1 * x 1 + 2⁻¹ * y 0 * x 1 - 2⁻¹ * y 1 * x 0) -
                2⁻¹ * z 1 *
                  (a * y 0 * x 0 + b * y 1 * x 1 + 2⁻¹ * y 0 * x 1 - 2⁻¹ * y 1 * x 0))) =
          (2 * (a * b) - 1 / 2) *
            (x 1 * y 1 * z 0 - x 0 * y 1 * z 1) := by ring
      rw [hsub, hab]; ring
    · simp [mulAssociator_apply, ex33FamilyMul]
    · simp [mulAssociator_apply, ex33FamilyMul]

/-- Concrete repaired Class IV instance `ex33FamilyMul (1 / 2) (1 / 2)` for `[e₁, e₂] = e₁`. -/
noncomputable def ex33RepairedMul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  ex33FamilyMul (1 / 2) (1 / 2)

/-- `ex33RepairedMul` is an anti-flexible product with commutator `[e₁, e₂] = e₁`. -/
theorem ex33RepairedMul_isAntiFlexible_and_bracket :
    IsAntiFlexible ex33RepairedMul ∧
      commBracket ex33RepairedMul ![1, 0, 0] ![0, 1, 0] = ![1, 0, 0] := by
  refine ⟨(isAntiFlexible_ex33FamilyMul_iff (1 / 2) (1 / 2)).mpr (by norm_num), ?_⟩
  ext i
  fin_cases i
  · simp [commBracket_apply, ex33RepairedMul, ex33FamilyMul]; norm_num
  · simp [commBracket_apply, ex33RepairedMul, ex33FamilyMul]
  · simp [commBracket_apply, ex33RepairedMul, ex33FamilyMul]

end ExamplesSection3

end Papers.arxiv_2603_11218

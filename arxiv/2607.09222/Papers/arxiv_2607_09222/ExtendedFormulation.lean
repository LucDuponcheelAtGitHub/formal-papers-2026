module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Eisenbrand, Samuel Fiorini, Lars
   Rohwedder, and Jiaye Wei, "Polyhedral extended formulations that approximate the Gomory
   closure for packing problems", arXiv:2607.09222 (v1), https://arxiv.org/abs/2607.09222.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09222.Averaging
public import Papers.arxiv_2607_09222.SmallRhsProtocol

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Linear Extended Formulations, Rank Reduction, and Neighborhood/Protocol Lifting

This module develops polyhedral linear extended formulations and constructs the two extended
formulation primitives of Eisenbrand, Fiorini, Rohwedder, and Wei:

- **`LinearExtendedFormulation` and basic operations**:
  `LinearExtendedFormulation`, `LinearExtendedFormulation.proj`, `LinearExtendedFormulation.size`,
  `LinearExtendedFormulation.convex_proj`, `LinearExtendedFormulation.inter`,
  `LinearExtendedFormulation.iInter`, `LinearExtendedFormulation.ofHalfspaces`,
  `LinearExtendedFormulation.ofPackingPolytope`, `LinearExtendedFormulation.ofConvexHull`.
- **Small & finite convex-hull extended formulations**:
  `convexHull_finite_ef`, `ef_integerHull_packingPolytope_of_card_zero`,
  `ef_integerHull_packingPolytope_finZero`, `ef_integerHull_packingPolytope_finOne`,
  `ef_integerHull_packingPolytope_finTwo`.
- **Linear-system rank reduction and Yannakakis protocol lifting**:
  `rowReduce_linear_system` and `yannakakis_ef_of_commTree`.
- **`r`-neighborhood-exact extended formulation**:
  `exists_r_neighborhood_exact_ef`.

## Main declarations

- `Papers.«arxiv-2607.09222».LinearExtendedFormulation`,
  `Papers.«arxiv-2607.09222».LinearExtendedFormulation.proj`,
  `Papers.«arxiv-2607.09222».LinearExtendedFormulation.size`,
  `Papers.«arxiv-2607.09222».LinearExtendedFormulation.convex_proj`,
  `Papers.«arxiv-2607.09222».LinearExtendedFormulation.inter`,
  `Papers.«arxiv-2607.09222».LinearExtendedFormulation.iInter`,
  `Papers.«arxiv-2607.09222».LinearExtendedFormulation.ofHalfspaces`,
  `Papers.«arxiv-2607.09222».LinearExtendedFormulation.ofPackingPolytope`,
  `Papers.«arxiv-2607.09222».LinearExtendedFormulation.ofConvexHull`
- `Papers.«arxiv-2607.09222».convexHull_finite_ef`,
  `Papers.«arxiv-2607.09222».ef_integerHull_packingPolytope_of_card_zero`,
  `Papers.«arxiv-2607.09222».ef_integerHull_packingPolytope_finZero`,
  `Papers.«arxiv-2607.09222».ef_integerHull_packingPolytope_finOne`,
  `Papers.«arxiv-2607.09222».ef_integerHull_packingPolytope_finTwo`
- `Papers.«arxiv-2607.09222».rowReduce_linear_system`,
  `Papers.«arxiv-2607.09222».yannakakis_ef_of_commTree`
- `Papers.«arxiv-2607.09222».exists_r_neighborhood_exact_ef`

## Source correspondence

Formalizes extended-formulation constructions from `main/`:

- Definition and size of linear extended formulations (`main/introduction.tex`, lines 42–47):
  `LinearExtendedFormulation`, `LinearExtendedFormulation.proj`, `LinearExtendedFormulation.size`.
- Extended formulation for an `r`-neighborhood-exact relaxation
  (`main/r_neighborhood_exact_relaxations.tex`, lines 108–144, Lemma 5):
  `LinearExtendedFormulation.ofConvexHull`, `convexHull_finite_ef`,
  `exists_r_neighborhood_exact_ef`.
- Extended formulation from deterministic communication protocols for small-RHS valid inequalities
  (`main/extended_formulations_small_rhs.tex`, lines 12–23, Lemma 11):
  `rowReduce_linear_system`, `yannakakis_ef_of_commTree`.
-/

public section

open scoped Matrix Pointwise

namespace Papers.arxiv_2607_09222

/-! ### Linear extended formulations and operations -/

/-- A linear (polyhedral) extended formulation in `n → ℝ` with `numVars` auxiliary variables and
`numIneqs` linear inequality constraints `C *ᵥ x + D *ᵥ y ≤ d`. -/
structure LinearExtendedFormulation (n : Type*) [Fintype n] where
  /-- Number of auxiliary lifting variables. -/
  numVars : ℕ
  /-- Number of linear inequality constraints. -/
  numIneqs : ℕ
  /-- Coefficient matrix for the original variables `x : n → ℝ`. -/
  C : Matrix (Fin numIneqs) n ℝ
  /-- Coefficient matrix for the auxiliary variables `y : Fin numVars → ℝ`. -/
  D : Matrix (Fin numIneqs) (Fin numVars) ℝ
  /-- Right-hand side vector. -/
  d : Fin numIneqs → ℝ

namespace LinearExtendedFormulation

/-- The projection of a linear extended formulation `E` onto `n → ℝ`. -/
@[expose] def proj {n : Type*} [Fintype n] (E : LinearExtendedFormulation n) : Set (n → ℝ) :=
  {x | ∃ y : Fin E.numVars → ℝ, E.C *ᵥ x + E.D *ᵥ y ≤ E.d}

/-- Definitional equality for `LinearExtendedFormulation.proj`. -/
lemma proj_def {n : Type*} [Fintype n] (E : LinearExtendedFormulation n) :
    E.proj = {x | ∃ y : Fin E.numVars → ℝ, E.C *ᵥ x + E.D *ᵥ y ≤ E.d} := rfl

/-- Membership characterization of `LinearExtendedFormulation.proj`. -/
@[simp, grind =]
lemma mem_proj_iff {n : Type*} [Fintype n] {E : LinearExtendedFormulation n} {x : n → ℝ} :
    x ∈ E.proj ↔ ∃ y : Fin E.numVars → ℝ, E.C *ᵥ x + E.D *ᵥ y ≤ E.d := Iff.rfl

/-- The size of a linear extended formulation `E`, measured as `E.numVars + E.numIneqs`. -/
@[expose] def size {n : Type*} [Fintype n] (E : LinearExtendedFormulation n) : ℕ :=
  E.numVars + E.numIneqs

/-- Definitional equality for `LinearExtendedFormulation.size`. -/
lemma size_def {n : Type*} [Fintype n] (E : LinearExtendedFormulation n) :
    E.size = E.numVars + E.numIneqs := rfl

/-- The projection of any linear extended formulation is convex. -/
theorem convex_proj {n : Type*} [Fintype n] (E : LinearExtendedFormulation n) :
    Convex ℝ E.proj := by
  rintro x₁ ⟨y₁, hy₁⟩ x₂ ⟨y₂, hy₂⟩ a b ha hb hab
  refine ⟨a • y₁ + b • y₂, fun i ↦ ?_⟩
  have hrow : (E.C *ᵥ (a • x₁ + b • x₂) + E.D *ᵥ (a • y₁ + b • y₂)) i =
      a * (E.C *ᵥ x₁ + E.D *ᵥ y₁) i + b * (E.C *ᵥ x₂ + E.D *ᵥ y₂) i := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hrow]
  calc
    a * (E.C *ᵥ x₁ + E.D *ᵥ y₁) i + b * (E.C *ᵥ x₂ + E.D *ᵥ y₂) i
      ≤ a * E.d i + b * E.d i :=
        add_le_add (mul_le_mul_of_nonneg_left (hy₁ i) ha) (mul_le_mul_of_nonneg_left (hy₂ i) hb)
    _ = (a + b) * E.d i := by ring
    _ = E.d i := by rw [hab, one_mul]

private def interC {n : Type*} [Fintype n] (E₁ E₂ : LinearExtendedFormulation n) :
    Matrix (Fin (E₁.numIneqs + E₂.numIneqs)) n ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < E₁.numIneqs then E₁.C ⟨i.1, hi⟩ j
    else E₂.C ⟨i.1 - E₁.numIneqs, by omega⟩ j

private def interD {n : Type*} [Fintype n] (E₁ E₂ : LinearExtendedFormulation n) :
    Matrix (Fin (E₁.numIneqs + E₂.numIneqs)) (Fin (E₁.numVars + E₂.numVars)) ℝ :=
  Matrix.of fun i k ↦
    if hi : i.1 < E₁.numIneqs then
      if hk : k.1 < E₁.numVars then E₁.D ⟨i.1, hi⟩ ⟨k.1, hk⟩ else 0
    else
      if hk : k.1 < E₁.numVars then 0
      else E₂.D ⟨i.1 - E₁.numIneqs, by omega⟩ ⟨k.1 - E₁.numVars, by omega⟩

private def interd {n : Type*} [Fintype n] (E₁ E₂ : LinearExtendedFormulation n) :
    Fin (E₁.numIneqs + E₂.numIneqs) → ℝ := fun i ↦
  if hi : i.1 < E₁.numIneqs then E₁.d ⟨i.1, hi⟩
  else E₂.d ⟨i.1 - E₁.numIneqs, by omega⟩

/-- Binary intersection of two linear extended formulations over disjoint auxiliary variables. -/
def inter {n : Type*} [Fintype n] (E₁ E₂ : LinearExtendedFormulation n) :
    LinearExtendedFormulation n where
  numVars := E₁.numVars + E₂.numVars
  numIneqs := E₁.numIneqs + E₂.numIneqs
  C := interC E₁ E₂
  D := interD E₁ E₂
  d := interd E₁ E₂

/-- Number of auxiliary variables in `E₁.inter E₂`. -/
@[simp]
theorem inter_numVars {n : Type*} [Fintype n] (E₁ E₂ : LinearExtendedFormulation n) :
    (E₁.inter E₂).numVars = E₁.numVars + E₂.numVars := by unfold inter; rfl

/-- Number of inequality constraints in `E₁.inter E₂`. -/
@[simp]
theorem inter_numIneqs {n : Type*} [Fintype n] (E₁ E₂ : LinearExtendedFormulation n) :
    (E₁.inter E₂).numIneqs = E₁.numIneqs + E₂.numIneqs := by unfold inter; rfl

/-- Size of the binary intersection `E₁.inter E₂`. -/
@[simp]
theorem inter_size {n : Type*} [Fintype n] (E₁ E₂ : LinearExtendedFormulation n) :
    (E₁.inter E₂).size = E₁.size + E₂.size := by
  simp [size_def]; omega

private lemma mulVec_inter_left {n : Type*} [Fintype n] (E₁ E₂ : LinearExtendedFormulation n)
    (x : n → ℝ) (y : Fin (E₁.numVars + E₂.numVars) → ℝ) (i : Fin E₁.numIneqs) :
    (interC E₁ E₂ *ᵥ x + interD E₁ E₂ *ᵥ y) (Fin.castAdd E₂.numIneqs i) =
      (E₁.C *ᵥ x + E₁.D *ᵥ fun k : Fin E₁.numVars ↦ y (Fin.castAdd E₂.numVars k)) i := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  have hC : (∑ j : n, interC E₁ E₂ (Fin.castAdd E₂.numIneqs i) j * x j) =
      ∑ j : n, E₁.C i j * x j := Finset.sum_congr rfl fun j _ ↦ by simp [interC, i.2]
  have hD : (∑ k, interD E₁ E₂ (Fin.castAdd E₂.numIneqs i) k * y k) =
      ∑ k : Fin E₁.numVars, E₁.D i k * y (Fin.castAdd E₂.numVars k) := by
    rw [Fin.sum_univ_add]
    refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by simp [interD, i.2, k.2])
      (Finset.sum_eq_zero fun k _ ↦ by
        have hk : ¬ (E₁.numVars + k.1 < E₁.numVars) := by omega
        simp [interD, i.2, hk])).trans (add_zero _)
  rw [hC, hD]

private lemma mulVec_inter_right {n : Type*} [Fintype n] (E₁ E₂ : LinearExtendedFormulation n)
    (x : n → ℝ) (y : Fin (E₁.numVars + E₂.numVars) → ℝ) (i : Fin E₂.numIneqs) :
    (interC E₁ E₂ *ᵥ x + interD E₁ E₂ *ᵥ y) (Fin.natAdd E₁.numIneqs i) =
      (E₂.C *ᵥ x + E₂.D *ᵥ fun k : Fin E₂.numVars ↦ y (Fin.natAdd E₁.numVars k)) i := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  have hi : ¬ (E₁.numIneqs + i.1 < E₁.numIneqs) := by omega
  have hC : (∑ j : n, interC E₁ E₂ (Fin.natAdd E₁.numIneqs i) j * x j) =
      ∑ j : n, E₂.C i j * x j := Finset.sum_congr rfl fun j _ ↦ by simp [interC, hi]
  have hD : (∑ k, interD E₁ E₂ (Fin.natAdd E₁.numIneqs i) k * y k) =
      ∑ k : Fin E₂.numVars, E₂.D i k * y (Fin.natAdd E₁.numVars k) := by
    rw [Fin.sum_univ_add, Finset.sum_eq_zero (fun k _ ↦ by simp [interD, hi, k.2]), zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by
      have hk : ¬ (E₁.numVars + k.1 < E₁.numVars) := by omega
      simp [interD, hi, hk]
  rw [hC, hD]

private lemma mem_interSystem_iff {n : Type*} [Fintype n]
    (E₁ E₂ : LinearExtendedFormulation n) (x : n → ℝ) :
    (∃ y : Fin (E₁.numVars + E₂.numVars) → ℝ,
      interC E₁ E₂ *ᵥ x + interD E₁ E₂ *ᵥ y ≤ interd E₁ E₂) ↔
      x ∈ E₁.proj ∩ E₂.proj := by
  simp only [mem_proj_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨⟨fun k ↦ y (Fin.castAdd E₂.numVars k), fun i ↦ ?_⟩,
      ⟨fun k ↦ y (Fin.natAdd E₁.numVars k), fun i ↦ ?_⟩⟩
    · simpa [interd, i.2] using (mulVec_inter_left E₁ E₂ x y i).symm.trans_le (hy _)
    · have hi : ¬ (E₁.numIneqs + i.1 < E₁.numIneqs) := by omega
      simpa [interd, hi] using (mulVec_inter_right E₁ E₂ x y i).symm.trans_le (hy _)
  · rintro ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
    let y : Fin (E₁.numVars + E₂.numVars) → ℝ := fun k ↦
      if hk : k.1 < E₁.numVars then y₁ ⟨k.1, hk⟩ else y₂ ⟨k.1 - E₁.numVars, by omega⟩
    refine ⟨y, fun r ↦ ?_⟩
    by_cases hr : r.1 < E₁.numIneqs
    · have hre : r = Fin.castAdd E₂.numIneqs ⟨r.1, hr⟩ := Fin.ext rfl
      rw [hre, mulVec_inter_left]
      have hy1 : (fun k : Fin E₁.numVars ↦ y (Fin.castAdd E₂.numVars k)) = y₁ :=
        funext fun k ↦ by simp [y, k.2]
      rw [hy1]; simpa [interd, hr] using hy₁ ⟨r.1, hr⟩
    · have hre : r = Fin.natAdd E₁.numIneqs ⟨r.1 - E₁.numIneqs, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hre, mulVec_inter_right]
      have hy2 : (fun k : Fin E₂.numVars ↦ y (Fin.natAdd E₁.numVars k)) = y₂ :=
        funext fun k ↦ by
          have hk : ¬ (E₁.numVars + k.1 < E₁.numVars) := by omega
          simp [y, hk]
      rw [hy2]; simpa [interd, hr] using hy₂ ⟨r.1 - E₁.numIneqs, by omega⟩

/-- The projection of `E₁.inter E₂` equals `E₁.proj ∩ E₂.proj`. -/
@[simp]
theorem inter_proj {n : Type*} [Fintype n] (E₁ E₂ : LinearExtendedFormulation n) :
    (E₁.inter E₂).proj = E₁.proj ∩ E₂.proj := by
  ext x; exact mem_interSystem_iff E₁ E₂ x

private noncomputable def iInterVarEquiv {ι n : Type*} [Fintype ι] [Fintype n]
    (E : ι → LinearExtendedFormulation n) :
    (Σ i : ι, Fin (E i).numVars) ≃ Fin (∑ i : ι, (E i).numVars) :=
  Fintype.equivFinOfCardEq (by simp)

private noncomputable def iInterIneqEquiv {ι n : Type*} [Fintype ι] [Fintype n]
    (E : ι → LinearExtendedFormulation n) :
    (Σ i : ι, Fin (E i).numIneqs) ≃ Fin (∑ i : ι, (E i).numIneqs) :=
  Fintype.equivFinOfCardEq (by simp)

private noncomputable def iInterC {ι n : Type*} [Fintype ι] [Fintype n]
    (E : ι → LinearExtendedFormulation n) :
    Matrix (Fin (∑ i : ι, (E i).numIneqs)) n ℝ :=
  Matrix.of fun r j ↦ let p := (iInterIneqEquiv E).symm r; (E p.1).C p.2 j

private noncomputable def sigmaD {ι n : Type*} [Fintype n] (E : ι → LinearExtendedFormulation n)
    (p : Σ i : ι, Fin (E i).numIneqs) (q : Σ i : ι, Fin (E i).numVars) : ℝ := by
  classical
  exact if h : q.1 = p.1 then (E p.1).D p.2 ⟨q.2.1, h ▸ q.2.2⟩ else 0

private lemma sigmaD_self {ι n : Type*} [Fintype n] (E : ι → LinearExtendedFormulation n) (i : ι)
    (ri : Fin (E i).numIneqs) (k : Fin (E i).numVars) :
    sigmaD E ⟨i, ri⟩ ⟨i, k⟩ = (E i).D ri k := by
  simp [sigmaD]

private lemma sigmaD_ne {ι n : Type*} [Fintype n] (E : ι → LinearExtendedFormulation n)
    {i i' : ι} (hi' : i' ≠ i) (ri : Fin (E i).numIneqs) (k : Fin (E i').numVars) :
    sigmaD E ⟨i, ri⟩ ⟨i', k⟩ = 0 := by
  simp [sigmaD, hi']

private noncomputable def iInterD {ι n : Type*} [Fintype ι] [Fintype n]
    (E : ι → LinearExtendedFormulation n) :
    Matrix (Fin (∑ i : ι, (E i).numIneqs)) (Fin (∑ i : ι, (E i).numVars)) ℝ :=
  Matrix.of fun r k ↦ sigmaD E ((iInterIneqEquiv E).symm r) ((iInterVarEquiv E).symm k)

private noncomputable def iInterd {ι n : Type*} [Fintype ι] [Fintype n]
    (E : ι → LinearExtendedFormulation n) : Fin (∑ i : ι, (E i).numIneqs) → ℝ := fun r ↦
  let p := (iInterIneqEquiv E).symm r; (E p.1).d p.2

/-- Finite indexed intersection of linear extended formulations over disjoint auxiliary
variables. -/
noncomputable def iInter {ι n : Type*} [Fintype ι] [Fintype n]
    (E : ι → LinearExtendedFormulation n) : LinearExtendedFormulation n where
  numVars := ∑ i : ι, (E i).numVars
  numIneqs := ∑ i : ι, (E i).numIneqs
  C := iInterC E
  D := iInterD E
  d := iInterd E

/-- Number of auxiliary variables in `LinearExtendedFormulation.iInter E`. -/
@[simp]
theorem iInter_numVars {ι n : Type*} [Fintype ι] [Fintype n]
    (E : ι → LinearExtendedFormulation n) :
    (LinearExtendedFormulation.iInter E).numVars = ∑ i : ι, (E i).numVars := by
  unfold iInter; rfl

/-- Number of inequality constraints in `LinearExtendedFormulation.iInter E`. -/
@[simp]
theorem iInter_numIneqs {ι n : Type*} [Fintype ι] [Fintype n]
    (E : ι → LinearExtendedFormulation n) :
    (LinearExtendedFormulation.iInter E).numIneqs = ∑ i : ι, (E i).numIneqs := by
  unfold iInter; rfl

/-- Size of the indexed intersection `LinearExtendedFormulation.iInter E`. -/
@[simp]
theorem iInter_size {ι n : Type*} [Fintype ι] [Fintype n]
    (E : ι → LinearExtendedFormulation n) :
    (LinearExtendedFormulation.iInter E).size =
      (∑ i : ι, (E i).numVars) + ∑ i : ι, (E i).numIneqs := by
  simp [size_def]

private lemma mem_iInterSystem_iff {ι n : Type*} [Fintype ι] [Fintype n]
    (E : ι → LinearExtendedFormulation n) (x : n → ℝ) :
    (∃ y : Fin (∑ i : ι, (E i).numVars) → ℝ,
      iInterC E *ᵥ x + iInterD E *ᵥ y ≤ iInterd E) ↔ x ∈ ⋂ i : ι, (E i).proj := by
  classical
  let eV := iInterVarEquiv E
  let eI := iInterIneqEquiv E
  have hrow (y : Fin (∑ i : ι, (E i).numVars) → ℝ) (i : ι) (ri : Fin (E i).numIneqs) :
      (iInterC E *ᵥ x + iInterD E *ᵥ y) (eI ⟨i, ri⟩) =
        ((E i).C *ᵥ x + (E i).D *ᵥ fun k ↦ y (eV ⟨i, k⟩)) ri := by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    have hC : (∑ j : n, iInterC E (eI ⟨i, ri⟩) j * x j) = ∑ j : n, (E i).C ri j * x j :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp [iInterC, eI]; rw [Equiv.symm_apply_apply]
    have hD : (∑ k : Fin (∑ i' : ι, (E i').numVars), iInterD E (eI ⟨i, ri⟩) k * y k) =
        ∑ k : Fin (E i).numVars, (E i).D ri k * y (eV ⟨i, k⟩) := by
      rw [← Equiv.sum_comp eV, Fintype.sum_sigma, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [iInterD, eI, eV]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, sigmaD_self]
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        dsimp [iInterD, eI, eV]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, sigmaD_ne _ hi', zero_mul]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hC, hD]
  have hd (i : ι) (ri : Fin (E i).numIneqs) : iInterd E (eI ⟨i, ri⟩) = (E i).d ri := by
    dsimp [iInterd, eI]; rw [Equiv.symm_apply_apply]
  simp only [mem_proj_iff, Set.mem_iInter]
  constructor
  · rintro ⟨y, hy⟩ i
    exact ⟨fun k ↦ y (eV ⟨i, k⟩), fun ri ↦ by simpa [hrow, hd] using hy (eI ⟨i, ri⟩)⟩
  · intro h
    choose yi hyi using h
    let y : Fin (∑ i : ι, (E i).numVars) → ℝ := fun k ↦ yi (eV.symm k).1 (eV.symm k).2
    refine ⟨y, fun r ↦ ?_⟩
    obtain ⟨⟨i, ri⟩, rfl⟩ := eI.surjective r
    rw [hrow, hd]
    have hy_eq : (fun k : Fin (E i).numVars ↦ y (eV ⟨i, k⟩)) = yi i :=
      funext fun k ↦ congrArg (fun p : Σ i' : ι, Fin (E i').numVars ↦ yi p.1 p.2)
        (Equiv.symm_apply_apply eV ⟨i, k⟩)
    rw [hy_eq]; exact hyi i ri

/-- The projection of `LinearExtendedFormulation.iInter E` equals `⋂ i, (E i).proj`. -/
@[simp]
theorem iInter_proj {ι n : Type*} [Fintype ι] [Fintype n]
    (E : ι → LinearExtendedFormulation n) :
    (LinearExtendedFormulation.iInter E).proj = ⋂ i : ι, (E i).proj := by
  ext x; exact mem_iInterSystem_iff E x

/-- Extended formulation of a half-space polyhedron `M.halfspacePolyhedron b` with zero auxiliary
variables. -/
def ofHalfspaces {n : Type*} [Fintype n] (k : ℕ) (M : Matrix (Fin k) n ℝ) (b : Fin k → ℝ) :
    LinearExtendedFormulation n where
  numVars := 0
  numIneqs := k
  C := M
  D := 0
  d := b

/-- Number of auxiliary variables in `ofHalfspaces k M b`. -/
@[simp]
theorem ofHalfspaces_numVars {n : Type*} [Fintype n] (k : ℕ) (M : Matrix (Fin k) n ℝ)
    (b : Fin k → ℝ) : (ofHalfspaces k M b).numVars = 0 := by unfold ofHalfspaces; rfl

/-- Number of inequality constraints in `ofHalfspaces k M b`. -/
@[simp]
theorem ofHalfspaces_numIneqs {n : Type*} [Fintype n] (k : ℕ) (M : Matrix (Fin k) n ℝ)
    (b : Fin k → ℝ) : (ofHalfspaces k M b).numIneqs = k := by unfold ofHalfspaces; rfl

/-- Size of `ofHalfspaces k M b`. -/
@[simp]
theorem ofHalfspaces_size {n : Type*} [Fintype n] (k : ℕ) (M : Matrix (Fin k) n ℝ)
    (b : Fin k → ℝ) : (ofHalfspaces k M b).size = k := by
  simp [size_def]

/-- The projection of `ofHalfspaces k M b` equals `M.halfspacePolyhedron b`. -/
@[simp]
theorem ofHalfspaces_proj {n : Type*} [Fintype n] (k : ℕ) (M : Matrix (Fin k) n ℝ)
    (b : Fin k → ℝ) : (ofHalfspaces k M b).proj = M.halfspacePolyhedron b := by
  ext x
  simp only [mem_proj_iff, Matrix.mem_halfspacePolyhedron_iff]
  unfold ofHalfspaces
  simp only [Matrix.zero_mulVec, add_zero]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Fin.elim0, h⟩⟩

private noncomputable def packingRowEquiv (m n : Type*) [Fintype m] [Fintype n] :
    m ⊕ n ≃ Fin (Fintype.card m + Fintype.card n) :=
  Fintype.equivFinOfCardEq (by simp)

private noncomputable def packingC {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    Matrix (Fin (Fintype.card m + Fintype.card n)) n ℝ := by
  classical
  exact Matrix.of fun r j ↦ match (packingRowEquiv m n).symm r with
    | .inl i => A i j
    | .inr j₀ => if j = j₀ then -1 else 0

private noncomputable def packingd (m n : Type*) [Fintype m] [Fintype n] :
    Fin (Fintype.card m + Fintype.card n) → ℝ := fun r ↦
  match (packingRowEquiv m n).symm r with
  | .inl _ => 1
  | .inr _ => 0

/-- Extended formulation of `packingPolytope A` with zero auxiliary variables and
`Fintype.card m + Fintype.card n` inequalities. -/
noncomputable def ofPackingPolytope {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : LinearExtendedFormulation n :=
  ofHalfspaces (Fintype.card m + Fintype.card n) (packingC A) (packingd m n)

/-- Number of auxiliary variables in `ofPackingPolytope A`. -/
@[simp]
theorem ofPackingPolytope_numVars {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (ofPackingPolytope A).numVars = 0 := by unfold ofPackingPolytope; simp

/-- Number of inequality constraints in `ofPackingPolytope A`. -/
@[simp]
theorem ofPackingPolytope_numIneqs {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (ofPackingPolytope A).numIneqs = Fintype.card m + Fintype.card n := by
  unfold ofPackingPolytope; simp

/-- Size of `ofPackingPolytope A`. -/
@[simp]
theorem ofPackingPolytope_size {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (ofPackingPolytope A).size = Fintype.card m + Fintype.card n := by
  simp [size_def]

/-- The projection of `ofPackingPolytope A` equals `packingPolytope A`. -/
@[simp]
theorem ofPackingPolytope_proj {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (ofPackingPolytope A).proj = packingPolytope A := by
  classical
  let eR := packingRowEquiv m n
  have hrow_inl (x : n → ℝ) (i : m) : (packingC A *ᵥ x) (eR (.inl i)) = (A *ᵥ x) i := by
    simp [packingC, eR, Matrix.mulVec, dotProduct]
  have hrow_inr (x : n → ℝ) (j₀ : n) : (packingC A *ᵥ x) (eR (.inr j₀)) = -x j₀ := by
    simp only [packingC, eR, Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single j₀ (fun _ _ h ↦ by simp [h]) (by simp)]
    simp
  unfold ofPackingPolytope
  rw [ofHalfspaces_proj]
  ext x
  rw [Matrix.mem_halfspacePolyhedron_iff, mem_packingPolytope_iff]
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · have hj := h (eR (.inr j))
      rw [hrow_inr] at hj
      exact neg_nonpos.mp (hj.trans_eq (by simp [packingd, eR]))
    · have hi := h (eR (.inl i))
      rw [hrow_inl] at hi
      exact hi.trans_eq (by simp [packingd, eR])
  · rintro ⟨hx0, hAx⟩ r
    obtain ⟨p, rfl⟩ := eR.surjective r
    cases p with
    | inl i => rw [hrow_inl]; simpa [packingd, eR] using hAx i
    | inr j => rw [hrow_inr]; simpa [packingd, eR] using neg_nonpos.mpr (hx0 j)

private noncomputable def convHullRowEquiv {n : Type*} [Fintype n] (V : Finset (n → ℝ)) :
    n ⊕ n ⊕ Bool ⊕ V ≃ Fin (2 * Fintype.card n + 2 + V.card) :=
  Fintype.equivFinOfCardEq (by simp; omega)

private noncomputable def convHullC {n : Type*} [Fintype n] (V : Finset (n → ℝ)) :
    Matrix (Fin (2 * Fintype.card n + 2 + V.card)) n ℝ := by
  classical
  exact Matrix.of fun r j ↦ match (convHullRowEquiv V).symm r with
    | .inl j₀ => if j = j₀ then 1 else 0
    | .inr (.inl j₀) => if j = j₀ then -1 else 0
    | .inr (.inr _) => 0

private noncomputable def convHullD {n : Type*} [Fintype n] (V : Finset (n → ℝ)) :
    Matrix (Fin (2 * Fintype.card n + 2 + V.card)) (Fin V.card) ℝ := by
  classical
  let ev := V.equivFin
  exact Matrix.of fun r k ↦ match (convHullRowEquiv V).symm r with
    | .inl j₀ => -((ev.symm k).1 j₀)
    | .inr (.inl j₀) => (ev.symm k).1 j₀
    | .inr (.inr (.inl true)) => 1
    | .inr (.inr (.inl false)) => -1
    | .inr (.inr (.inr v)) => if k = ev v then -1 else 0

private noncomputable def convHulld {n : Type*} [Fintype n] (V : Finset (n → ℝ)) :
    Fin (2 * Fintype.card n + 2 + V.card) → ℝ := fun r ↦
  match (convHullRowEquiv V).symm r with
  | .inr (.inr (.inl true)) => 1
  | .inr (.inr (.inl false)) => -1
  | _ => 0

/-- Explicit linear extended formulation for the convex hull of a finite set `V : Finset (n → ℝ)`.
-/
noncomputable def ofConvexHull {n : Type*} [Fintype n] (V : Finset (n → ℝ)) :
    LinearExtendedFormulation n where
  numVars := V.card
  numIneqs := 2 * Fintype.card n + 2 + V.card
  C := convHullC V
  D := convHullD V
  d := convHulld V

/-- Number of auxiliary variables in `ofConvexHull V`. -/
@[simp]
theorem ofConvexHull_numVars {n : Type*} [Fintype n] (V : Finset (n → ℝ)) :
    (ofConvexHull V).numVars = V.card := by unfold ofConvexHull; rfl

/-- Number of inequality constraints in `ofConvexHull V`. -/
@[simp]
theorem ofConvexHull_numIneqs {n : Type*} [Fintype n] (V : Finset (n → ℝ)) :
    (ofConvexHull V).numIneqs = 2 * Fintype.card n + 2 + V.card := by unfold ofConvexHull; rfl

/-- Size of `ofConvexHull V`. -/
@[simp]
theorem ofConvexHull_size {n : Type*} [Fintype n] (V : Finset (n → ℝ)) :
    (ofConvexHull V).size = 2 * (Fintype.card n + 1) + 2 * V.card := by
  simp only [size_def, ofConvexHull_numVars, ofConvexHull_numIneqs]; omega

private lemma mem_convHullSystem_iff {n : Type*} [Fintype n] (V : Finset (n → ℝ)) (x : n → ℝ) :
    (∃ y : Fin V.card → ℝ, convHullC V *ᵥ x + convHullD V *ᵥ y ≤ convHulld V) ↔
      x ∈ convexHull ℝ (V : Set (n → ℝ)) := by
  classical
  let ev := V.equivFin
  let eR := convHullRowEquiv V
  have hrow1 (y : Fin V.card → ℝ) (j : n) :
      (convHullC V *ᵥ x + convHullD V *ᵥ y) (eR (.inl j)) =
        x j - ∑ k : Fin V.card, (ev.symm k).1 j * y k := by
    have hC : (convHullC V *ᵥ x) (eR (.inl j)) = x j := by
      simp only [convHullC, eR, Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (by simp)]; simp
    have hD : (convHullD V *ᵥ y) (eR (.inl j)) = -∑ k : Fin V.card, (ev.symm k).1 j * y k := by
      simp [convHullD, eR, ev, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
    rw [Pi.add_apply, hC, hD, sub_eq_add_neg]
  have hrow2 (y : Fin V.card → ℝ) (j : n) :
      (convHullC V *ᵥ x + convHullD V *ᵥ y) (eR (.inr (.inl j))) =
        -x j + ∑ k : Fin V.card, (ev.symm k).1 j * y k := by
    have hC : (convHullC V *ᵥ x) (eR (.inr (.inl j))) = -x j := by
      simp only [convHullC, eR, Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (by simp)]; simp
    have hD : (convHullD V *ᵥ y) (eR (.inr (.inl j))) =
        ∑ k : Fin V.card, (ev.symm k).1 j * y k := by
      simp [convHullD, eR, ev, Matrix.mulVec, dotProduct]
    rw [Pi.add_apply, hC, hD]
  have hrow3 (y : Fin V.card → ℝ) :
      (convHullC V *ᵥ x + convHullD V *ᵥ y) (eR (.inr (.inr (.inl true)))) =
        ∑ k : Fin V.card, y k := by simp [convHullC, convHullD, eR, Matrix.mulVec, dotProduct]
  have hrow4 (y : Fin V.card → ℝ) :
      (convHullC V *ᵥ x + convHullD V *ᵥ y) (eR (.inr (.inr (.inl false)))) =
        -(∑ k : Fin V.card, y k) := by simp [convHullC, convHullD, eR, Matrix.mulVec, dotProduct]
  have hrow5 (y : Fin V.card → ℝ) (v : V) :
      (convHullC V *ᵥ x + convHullD V *ᵥ y) (eR (.inr (.inr (.inr v)))) = -y (ev v) := by
    simp only [convHullC, convHullD, eR, Pi.add_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single (V.equivFin v) (fun _ _ h ↦ by simp [h]) (by simp)]; simp [ev]
  rw [Finset.convexHull_eq]
  constructor
  · rintro ⟨y, hy⟩
    have hy0 (k : Fin V.card) : 0 ≤ y k := by
      have h5 := hy (eR (.inr (.inr (.inr (ev.symm k)))))
      simp only [hrow5, convHulld, eR, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h5
      exact neg_nonpos.mp h5
    have hy_sum : ∑ k : Fin V.card, y k = 1 := by
      have h3 := hy (eR (.inr (.inr (.inl true))))
      have h4 := hy (eR (.inr (.inr (.inl false))))
      simp only [hrow3, hrow4, convHulld, eR, Equiv.symm_apply_apply] at h3 h4
      linarith
    have hx_coord (j : n) : x j = ∑ k : Fin V.card, (ev.symm k).1 j * y k := by
      have h1 := hy (eR (.inl j))
      have h2 := hy (eR (.inr (.inl j)))
      simp only [hrow1, hrow2, convHulld, eR, Equiv.symm_apply_apply] at h1 h2
      linarith
    let w : (n → ℝ) → ℝ := fun v ↦ if hv : v ∈ V then y (ev ⟨v, hv⟩) else 0
    have hw_sum : ∑ v ∈ V, w v = 1 := by
      rw [← Finset.sum_coe_sort V w, ← Equiv.sum_comp ev.symm, ← hy_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [w, (ev.symm k).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
    refine ⟨w, fun v hv ↦ by simp only [w, hv, ↓reduceDIte]; exact hy0 _, hw_sum, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 V id hw_sum]
    ext j
    simp only [id_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_coe_sort V (fun v ↦ w v * v j), ← Equiv.sum_comp ev.symm, hx_coord j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [w, (ev.symm k).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply, mul_comm]
  · rintro ⟨w, hw0, hw_sum, hw_cm⟩
    let y : Fin V.card → ℝ := fun k ↦ w (ev.symm k).1
    have hy_sum : ∑ k : Fin V.card, y k = 1 := by
      rw [Equiv.sum_comp ev.symm (fun v : V ↦ w v.1), Finset.sum_coe_sort V w, hw_sum]
    have hx_coord (j : n) : x j = ∑ k : Fin V.card, (ev.symm k).1 j * y k := by
      have hcm := congrFun hw_cm j
      rw [Finset.centerMass_eq_of_sum_1 V id hw_sum] at hcm
      simp only [id_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcm
      rw [← hcm, ← Finset.sum_coe_sort V (fun v ↦ w v * v j), ← Equiv.sum_comp ev.symm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [y, mul_comm]
    refine ⟨y, fun r ↦ ?_⟩
    obtain ⟨p, rfl⟩ := eR.surjective r
    rcases p with j | j | b | v
    · rw [hrow1]; simp [convHulld, eR, hx_coord j]
    · rw [hrow2]; simp [convHulld, eR, hx_coord j]
    · cases b
      · rw [hrow4]; simp [convHulld, eR, hy_sum]
      · rw [hrow3]; simp [convHulld, eR, hy_sum]
    · rw [hrow5]; simp only [convHulld, eR, Equiv.symm_apply_apply]
      exact neg_nonpos.mpr (hw0 _ (ev.symm (ev v)).2)

/-- The projection of `ofConvexHull V` equals `convexHull ℝ (V : Set (n → ℝ))`. -/
@[simp]
theorem ofConvexHull_proj {n : Type*} [Fintype n] (V : Finset (n → ℝ)) :
    (ofConvexHull V).proj = convexHull ℝ (V : Set (n → ℝ)) := by
  ext x; exact mem_convHullSystem_iff V x

end LinearExtendedFormulation

/-! ### Small and finite convex-hull extended formulations -/

/-- Any finite polytope `convexHull ℝ (V : Set (n → ℝ))` admits a linear extended formulation with
`V.card` auxiliary variables and `2 * Fintype.card n + 2 + V.card` constraints. -/
theorem convexHull_finite_ef {n : Type*} [Fintype n] (V : Finset (n → ℝ)) :
    ∃ E : LinearExtendedFormulation n,
      E.proj = convexHull ℝ (V : Set (n → ℝ)) ∧
      E.numVars = V.card ∧
      E.numIneqs = 2 * Fintype.card n + 2 + V.card ∧
      E.size = 2 * (Fintype.card n + 1) + 2 * V.card :=
  ⟨LinearExtendedFormulation.ofConvexHull V,
    LinearExtendedFormulation.ofConvexHull_proj V,
    LinearExtendedFormulation.ofConvexHull_numVars V,
    LinearExtendedFormulation.ofConvexHull_numIneqs V,
    LinearExtendedFormulation.ofConvexHull_size V⟩

/-- In zero coordinates (`Fintype.card n = 0`), `integerHull (packingPolytope A)` is `Set.univ`
and has a trivial extended formulation of size `0`. -/
theorem ef_integerHull_packingPolytope_of_card_zero {m n : Type*} [Fintype n]
    (hn : Fintype.card n = 0) (A : Matrix m n ℝ) :
    ∃ E : LinearExtendedFormulation n,
      E.proj = integerHull (packingPolytope A) ∧
      E.numVars = 0 ∧
      E.numIneqs = 0 ∧
      E.size = 0 := by
  have : IsEmpty n := Fintype.card_eq_zero_iff.mp hn
  refine ⟨LinearExtendedFormulation.ofHalfspaces 0 0 0, ?_, by simp, by simp, by simp⟩
  rw [LinearExtendedFormulation.ofHalfspaces_proj]; ext x
  have hx0 : x = 0 := Subsingleton.elim x 0
  simp only [Matrix.mem_halfspacePolyhedron_iff, Matrix.zero_mulVec, le_refl, true_iff]
  exact hx0 ▸ inter_intPoints_subset_integerHull _
    ⟨zero_mem_packingPolytope A, zero_mem_intPoints⟩

/-- Specialization of `ef_integerHull_packingPolytope_of_card_zero` to `Fin 0`. -/
theorem ef_integerHull_packingPolytope_finZero {m : Type*} (A : Matrix m (Fin 0) ℝ) :
    ∃ E : LinearExtendedFormulation (Fin 0),
      E.proj = integerHull (packingPolytope A) ∧
      E.numVars = 0 ∧
      E.numIneqs = 0 ∧
      E.size = 0 :=
  ef_integerHull_packingPolytope_of_card_zero (Fintype.card_fin 0) A

private lemma fin1_segment_mem_integerHull {m : Type*}
    {A : Matrix m (Fin 1) ℝ} (h0 : (0 : Fin 1 → ℝ) ∈ packingPolytope A)
    {K : ℕ} (hK_pos : 0 < K) (hK : (fun _ : Fin 1 ↦ (K : ℝ)) ∈ packingPolytope A)
    {x : Fin 1 → ℝ} (hx0 : 0 ≤ x 0) (hxK : x 0 ≤ (K : ℝ)) :
    x ∈ integerHull (packingPolytope A) := by
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  let t : ℝ := x 0 / (K : ℝ)
  have hcomb : (1 - t) • (0 : Fin 1 → ℝ) + t • (fun _ : Fin 1 ↦ (K : ℝ)) = x := by
    ext i; rw [Fin.eq_zero i]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, zero_add, t]
    exact div_mul_cancel₀ (x 0) hK_real_pos.ne'
  rw [← hcomb]
  exact (convex_integerHull _)
    (inter_intPoints_subset_integerHull _ ⟨h0, zero_mem_intPoints⟩)
    (inter_intPoints_subset_integerHull _ ⟨hK, intCast_mem_intPoints (fun _ ↦ (K : ℤ))⟩)
    (sub_nonneg.mpr ((div_le_one hK_real_pos).mpr hxK)) (div_nonneg hx0 hK_real_pos.le)
    (sub_add_cancel 1 t)

/-- In one coordinate (`Fin 1 → ℝ`), the integer hull of any nonnegative packing polytope admits a
size-`2` extended formulation with zero auxiliary variables. -/
theorem ef_integerHull_packingPolytope_finOne {m : Type*} [Finite m]
    (A : Matrix m (Fin 1) ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    ∃ E : LinearExtendedFormulation (Fin 1),
      E.proj = integerHull (packingPolytope A) ∧
      E.numVars = 0 ∧
      E.numIneqs = 2 ∧
      E.size = 2 := by
  have := Fintype.ofFinite m
  by_cases hgt1 : ∃ i₀ : m, 1 < A i₀ 0
  · obtain ⟨i₀, hi₀⟩ := hgt1
    refine ⟨LinearExtendedFormulation.ofHalfspaces 2 (Matrix.of ![![-1], ![1]]) ![0, 0], ?_,
      by simp, by simp, by simp⟩
    rw [LinearExtendedFormulation.ofHalfspaces_proj]
    ext x
    rw [Matrix.mem_halfspacePolyhedron_iff]
    constructor
    · intro hx
      have h0 : -(x 0) ≤ 0 := by simpa [Matrix.mulVec, dotProduct] using hx 0
      have h1 : x 0 ≤ 0 := by simpa [Matrix.mulVec, dotProduct] using hx 1
      have hx0 : x = 0 := by ext i; rw [Fin.eq_zero i]; simp only [Pi.zero_apply]; linarith
      exact hx0 ▸ inter_intPoints_subset_integerHull _
        ⟨zero_mem_packingPolytope A, zero_mem_intPoints⟩
    · intro hx i
      have hx0 : x 0 = 0 :=
        apply_eq_zero_of_mem_integerHull_packingPolytope_of_one_lt (hA i₀) hi₀ hx
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, hx0]
  · push Not at hgt1
    by_cases hpos : ∃ i₀ : m, 0 < A i₀ 0
    · obtain ⟨i₀, hi₀_pos⟩ := hpos
      let M : ℕ := ⌊(1 : ℝ) / A i₀ 0⌋₊ + 2
      let S : Finset ℕ := (Finset.range M).filter fun k ↦ ∀ i : m, A i 0 * (k : ℝ) ≤ 1
      have h1S : 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun i ↦ by simpa using hgt1 i⟩
      let K : ℕ := S.max' ⟨1, h1S⟩
      have hK_mem_P : (fun _ : Fin 1 ↦ (K : ℝ)) ∈ packingPolytope A :=
        mem_packingPolytope_iff.mpr ⟨fun _ ↦ Nat.cast_nonneg K, fun i ↦ by
          simpa [Matrix.mulVec, dotProduct] using
            (Finset.mem_filter.mp (Finset.max'_mem S ⟨1, h1S⟩)).2 i⟩
      refine ⟨LinearExtendedFormulation.ofHalfspaces 2
        (Matrix.of ![![-1], ![1]]) ![0, (K : ℝ)], ?_, by simp, by simp, by simp⟩
      rw [LinearExtendedFormulation.ofHalfspaces_proj]
      have hhull_eq :
          integerHull (packingPolytope A) = {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ (K : ℝ)} := by
        refine Set.Subset.antisymm ?_ fun x ⟨hx0, hxK⟩ ↦
          fin1_segment_mem_integerHull (zero_mem_packingPolytope A)
            (Finset.le_max' S 1 h1S) hK_mem_P hx0 hxK
        have hconv : Convex ℝ {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ (K : ℝ)} := by
          intro u hu v hv a b ha hb hab
          refine ⟨add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1),
            (add_le_add (mul_le_mul_of_nonneg_left hu.2 ha)
              (mul_le_mul_of_nonneg_left hv.2 hb)).trans_eq (by rw [← add_mul, hab, one_mul])⟩
        refine convexHull_min ?_ hconv
        rintro y ⟨hyP, hyZ⟩
        have hy0 : 0 ≤ y 0 := hyP.1 0
        obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hyZ 0
        have hz0 : 0 ≤ z := by exact_mod_cast (hz ▸ hy0 : (0 : ℝ) ≤ (z : ℝ))
        let k : ℕ := z.toNat
        have hk_cast : (k : ℝ) = y 0 := by rw [← hz]; exact_mod_cast Int.toNat_of_nonneg hz0
        have hk_bound : ∀ i : m, A i 0 * (k : ℝ) ≤ 1 := fun i ↦ by
          simpa [Matrix.mulVec, dotProduct, hk_cast] using hyP.2 i
        have hk_lt_M : k < M := by
          have hk_le_inv : (k : ℝ) ≤ (1 : ℝ) / A i₀ 0 :=
            (le_div_iff₀ hi₀_pos).mpr (by simpa [mul_comm] using hk_bound i₀)
          have hk_floor : k ≤ ⌊(1 : ℝ) / A i₀ 0⌋₊ :=
            (Nat.le_floor_iff (div_nonneg zero_le_one hi₀_pos.le)).mpr hk_le_inv
          omega
        refine ⟨hy0, hk_cast ▸ ?_⟩
        exact_mod_cast Finset.le_max' S k
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt_M, hk_bound⟩)
      rw [hhull_eq]
      ext x
      rw [Matrix.mem_halfspacePolyhedron_iff, Set.mem_ofPred_eq]
      refine ⟨fun hx ↦ ⟨?_, by simpa [Matrix.mulVec, dotProduct] using hx 1⟩, fun ⟨h0, hK⟩ i ↦ ?_⟩
      · have h0 : -(x 0) ≤ 0 := by simpa [Matrix.mulVec, dotProduct] using hx 0
        linarith
      · fin_cases i
        · simpa [Matrix.mulVec, dotProduct] using neg_nonpos.mpr h0
        · simpa [Matrix.mulVec, dotProduct] using hK
    · push Not at hpos
      have hA0 : ∀ i : m, A i 0 = 0 := fun i ↦ le_antisymm (hpos i) (hA i 0)
      refine ⟨LinearExtendedFormulation.ofHalfspaces 2 (Matrix.of ![![-1], ![-1]]) ![0, 0], ?_,
        by simp, by simp, by simp⟩
      rw [LinearExtendedFormulation.ofHalfspaces_proj]
      have hhull_eq : integerHull (packingPolytope A) = {x : Fin 1 → ℝ | 0 ≤ x 0} := by
        refine Set.Subset.antisymm
          ((integerHull_subset_of_convex (convex_packingPolytope A)).trans fun _ hx ↦ hx.1 0)
          fun x hx0 ↦ ?_
        let k : ℕ := max ⌈x 0⌉₊ 1
        have hxk : x 0 ≤ (k : ℝ) := (Nat.le_ceil (x 0)).trans (Nat.cast_le.mpr (le_max_left _ _))
        have hk_mem_P : (fun _ : Fin 1 ↦ (k : ℝ)) ∈ packingPolytope A :=
          mem_packingPolytope_iff.mpr ⟨fun _ ↦ Nat.cast_nonneg k, fun i ↦ by
            simp [Matrix.mulVec, dotProduct, hA0 i]⟩
        exact fin1_segment_mem_integerHull (zero_mem_packingPolytope A) (by omega) hk_mem_P hx0 hxk
      rw [hhull_eq]
      ext x
      rw [Matrix.mem_halfspacePolyhedron_iff, Set.mem_ofPred_eq]
      refine ⟨fun hx ↦ ?_, fun hx0 i ↦ ?_⟩
      · have h0 : -(x 0) ≤ 0 := by simpa [Matrix.mulVec, dotProduct] using hx 0
        linarith
      · fin_cases i <;> simpa [Matrix.mulVec, dotProduct] using neg_nonpos.mpr hx0

private lemma fin2_mem_hull_pair {V : Set (Fin 2 → ℝ)} {v : Fin 2 → ℝ}
    (h0 : (0 : Fin 2 → ℝ) ∈ V) (hv : v ∈ V) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • v ∈ convexHull ℝ V := by
  have hcomb : (1 - t) • (0 : Fin 2 → ℝ) + t • v = t • v := by simp
  rw [← hcomb]
  exact (convex_convexHull ℝ V) (subset_convexHull ℝ V h0) (subset_convexHull ℝ V hv)
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

private lemma fin2_mem_hull_simplex {V : Set (Fin 2 → ℝ)}
    (h0 : (0 : Fin 2 → ℝ) ∈ V) (he0 : ![1, 0] ∈ V) (he1 : ![0, 1] ∈ V)
    {x : Fin 2 → ℝ} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) (hsum : x 0 + x 1 ≤ 1) :
    x ∈ convexHull ℝ V := by
  by_cases hs0 : x 0 + x 1 = 0
  · have hx_zero : x = 0 := by ext i; fin_cases i <;> dsimp <;> linarith
    exact hx_zero ▸ subset_convexHull ℝ V h0
  · let s : ℝ := x 0 + x 1
    have hs_pos : 0 < s := lt_of_le_of_ne (add_nonneg hx0 hx1) (Ne.symm hs0)
    let u : Fin 2 → ℝ := (x 0 / s) • ![1, 0] + (x 1 / s) • ![0, 1]
    have hu_mem : u ∈ convexHull ℝ V := by
      refine (convex_convexHull ℝ V) (subset_convexHull ℝ V he0) (subset_convexHull ℝ V he1)
        (div_nonneg hx0 hs_pos.le) (div_nonneg hx1 hs_pos.le) ?_
      rw [← add_div, div_self hs_pos.ne']
    have hcomb : (1 - s) • (0 : Fin 2 → ℝ) + s • u = x := by
      ext i; fin_cases i <;> simp [u, mul_div_cancel₀ _ hs_pos.ne']
    rw [← hcomb]
    exact (convex_convexHull ℝ V) (subset_convexHull ℝ V h0) hu_mem (sub_nonneg.mpr hsum)
      hs_pos.le (sub_add_cancel 1 s)

private lemma fin2_mem_hull_square {V : Set (Fin 2 → ℝ)}
    (h0 : (0 : Fin 2 → ℝ) ∈ V) (he0 : ![1, 0] ∈ V) (he1 : ![0, 1] ∈ V) (he01 : ![1, 1] ∈ V)
    {x : Fin 2 → ℝ} (hx0 : 0 ≤ x 0) (hx01 : x 0 ≤ 1) (hx1 : 0 ≤ x 1) (hx11 : x 1 ≤ 1) :
    x ∈ convexHull ℝ V := by
  have hu0 : (1 - x 0) • (0 : Fin 2 → ℝ) + x 0 • ![1, 0] ∈ convexHull ℝ V :=
    (convex_convexHull ℝ V) (subset_convexHull ℝ V h0) (subset_convexHull ℝ V he0)
      (sub_nonneg.mpr hx01) hx0 (sub_add_cancel 1 (x 0))
  have hu1 : (1 - x 0) • ![0, 1] + x 0 • (![1, 1] : Fin 2 → ℝ) ∈ convexHull ℝ V :=
    (convex_convexHull ℝ V) (subset_convexHull ℝ V he1) (subset_convexHull ℝ V he01)
      (sub_nonneg.mpr hx01) hx0 (sub_add_cancel 1 (x 0))
  have hcomb : (1 - x 1) • ((1 - x 0) • (0 : Fin 2 → ℝ) + x 0 • ![1, 0]) +
      x 1 • ((1 - x 0) • ![0, 1] + x 0 • (![1, 1] : Fin 2 → ℝ)) = x := by
    ext i; fin_cases i <;> simp; ring
  rw [← hcomb]
  exact (convex_convexHull ℝ V) hu0 hu1 (sub_nonneg.mpr hx11) hx1 (sub_add_cancel 1 (x 1))

private lemma fin2_box_eval (x : Fin 2 → ℝ) (b₁ b₃ : ℝ)
    (hx : Matrix.of ![![-1, 0], ![1, 0], ![0, -1], ![0, 1]] *ᵥ x ≤ ![0, b₁, 0, b₃]) :
    0 ≤ x 0 ∧ x 0 ≤ b₁ ∧ 0 ≤ x 1 ∧ x 1 ≤ b₃ :=
  ⟨neg_nonpos.mp (by simpa [Matrix.mulVec, dotProduct] using hx 0),
   by simpa [Matrix.mulVec, dotProduct] using hx 1,
   neg_nonpos.mp (by simpa [Matrix.mulVec, dotProduct] using hx 2),
   by simpa [Matrix.mulVec, dotProduct] using hx 3⟩

private lemma fin2_ef_of_halfspaces {V : Set (Fin 2 → ℝ)} {k : ℕ} (hk : k ≤ 4)
    (M : Matrix (Fin k) (Fin 2) ℝ) (b : Fin k → ℝ)
    (hfwd : ∀ x, M *ᵥ x ≤ b → x ∈ convexHull ℝ V) (hbwd : ∀ y ∈ V, M *ᵥ y ≤ b) :
    ∃ E : LinearExtendedFormulation (Fin 2),
      E.proj = convexHull ℝ V ∧ E.numVars = 0 ∧ E.numIneqs ≤ 4 ∧ E.size ≤ 4 := by
  refine ⟨LinearExtendedFormulation.ofHalfspaces k M b, ?_,
    by simp, by simpa using hk, by simpa using hk⟩
  rw [LinearExtendedFormulation.ofHalfspaces_proj]
  ext x
  exact ⟨fun hx ↦ hfwd x ((Matrix.mem_halfspacePolyhedron_iff).mp hx),
    fun hx ↦ convexHull_min (fun y hy ↦ (Matrix.mem_halfspacePolyhedron_iff).mpr (hbwd y hy))
      (Matrix.convex_halfspacePolyhedron M b) hx⟩

/-- In two coordinates (`Fin 2 → ℝ`), the integer hull of any nonnegative packing polytope
contained in `[0, 1]^2` admits an extended formulation with zero auxiliary variables and at most
`4` inequality constraints. -/
theorem ef_integerHull_packingPolytope_finTwo {m : Type*}
    (A : Matrix m (Fin 2) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hP : packingPolytope A ⊆ Set.Icc 0 1) :
    ∃ E : LinearExtendedFormulation (Fin 2),
      E.proj = integerHull (packingPolytope A) ∧
      E.numVars = 0 ∧
      E.numIneqs ≤ 4 ∧
      E.size ≤ 4 := by
  let V : Set (Fin 2 → ℝ) := packingPolytope A ∩ binaryPoints (Fin 2)
  rw [integerHull_eq_convexHull_inter_binaryPoints_of_subset_Icc hP]
  have h0V : (0 : Fin 2 → ℝ) ∈ V := ⟨zero_mem_packingPolytope A, zero_mem_binaryPoints⟩
  let e0 : Fin 2 → ℝ := ![1, 0]
  let e1 : Fin 2 → ℝ := ![0, 1]
  let e01 : Fin 2 → ℝ := ![1, 1]
  have hV4 : V ⊆ {0, e0, e1, e01} := by
    intro y hy
    rcases hy.2 0 with hy0 | hy0 <;> rcases hy.2 1 with hy1 | hy1
    · left; ext i; fin_cases i <;> simp [hy0, hy1]
    · right; right; left; ext i; fin_cases i <;> simp [e1, hy0, hy1]
    · right; left; ext i; fin_cases i <;> simp [e0, hy0, hy1]
    · right; right; right; ext i; fin_cases i <;> simp [e01, hy0, hy1]
  have he01_down (h : e01 ∈ V) : e0 ∈ V ∧ e1 ∈ V := by
    have hdown := isDownwardMonotone_packingPolytope hA
    refine ⟨⟨hdown h.1 (fun i ↦ by fin_cases i <;> norm_num [e0])
        (fun i ↦ by fin_cases i <;> norm_num [e0, e01]),
        fun i ↦ by fin_cases i <;> simp [e0]⟩,
      ⟨hdown h.1 (fun i ↦ by fin_cases i <;> norm_num [e1])
        (fun i ↦ by fin_cases i <;> norm_num [e1, e01]),
        fun i ↦ by fin_cases i <;> simp [e1]⟩⟩
  let M4 : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![1, 0], ![0, -1], ![0, 1]]
  by_cases he01 : e01 ∈ V
  · obtain ⟨he0, he1⟩ := he01_down he01
    refine fin2_ef_of_halfspaces (le_refl 4) M4 ![0, 1, 0, 1] (fun x hx ↦ ?_) fun y hy i ↦ ?_
    · obtain ⟨h0, h1, h2, h3⟩ := fin2_box_eval x 1 1 hx
      exact fin2_mem_hull_square h0V he0 he1 he01 h0 h1 h2 h3
    · rcases hV4 hy with rfl | rfl | rfl | rfl <;>
        fin_cases i <;> norm_num [M4, e0, e1, e01, Matrix.mulVec, dotProduct]
  · by_cases he0 : e0 ∈ V <;> by_cases he1 : e1 ∈ V
    · refine fin2_ef_of_halfspaces (by decide) (Matrix.of ![![-1, 0], ![0, -1], ![1, 1]])
        ![0, 0, 1] (fun x hx ↦ ?_) fun y hy i ↦ ?_
      · have h0 : -(x 0) ≤ 0 := by simpa [Matrix.mulVec, dotProduct] using hx 0
        have h1 : -(x 1) ≤ 0 := by simpa [Matrix.mulVec, dotProduct] using hx 1
        have h2 : x 0 + x 1 ≤ 1 := by simpa [Matrix.mulVec, dotProduct] using hx 2
        exact fin2_mem_hull_simplex h0V he0 he1 (by linarith) (by linarith) h2
      · rcases hV4 hy with rfl | rfl | rfl | rfl
        · fin_cases i <;> norm_num [Matrix.mulVec, dotProduct]
        · fin_cases i <;> norm_num [e0, Matrix.mulVec, dotProduct]
        · fin_cases i <;> norm_num [e1, Matrix.mulVec, dotProduct]
        · exact False.elim (he01 hy)
    · refine fin2_ef_of_halfspaces (le_refl 4) M4 ![0, 1, 0, 0] (fun x hx ↦ ?_) fun y hy i ↦ ?_
      · obtain ⟨h0, h1, h2, h3⟩ := fin2_box_eval x 1 0 hx
        have hmem := fin2_mem_hull_pair h0V he0 h0 h1
        have hxeq : x 0 • e0 = x := by
          ext i; fin_cases i <;> simp [e0, le_antisymm h3 h2]
        rwa [hxeq] at hmem
      · rcases hV4 hy with rfl | rfl | rfl | rfl
        · fin_cases i <;> norm_num [M4, Matrix.mulVec, dotProduct]
        · fin_cases i <;> norm_num [M4, e0, Matrix.mulVec, dotProduct]
        · exact False.elim (he1 hy)
        · exact False.elim (he01 hy)
    · refine fin2_ef_of_halfspaces (le_refl 4) M4 ![0, 0, 0, 1] (fun x hx ↦ ?_) fun y hy i ↦ ?_
      · obtain ⟨h0, h1, h2, h3⟩ := fin2_box_eval x 0 1 hx
        have hmem := fin2_mem_hull_pair h0V he1 h2 h3
        have hxeq : x 1 • e1 = x := by
          ext i; fin_cases i <;> simp [e1, le_antisymm h1 h0]
        rwa [hxeq] at hmem
      · rcases hV4 hy with rfl | rfl | rfl | rfl
        · fin_cases i <;> norm_num [M4, Matrix.mulVec, dotProduct]
        · exact False.elim (he0 hy)
        · fin_cases i <;> norm_num [M4, e1, Matrix.mulVec, dotProduct]
        · exact False.elim (he01 hy)
    · refine fin2_ef_of_halfspaces (le_refl 4) M4 ![0, 0, 0, 0] (fun x hx ↦ ?_) fun y hy i ↦ ?_
      · obtain ⟨h0, h1, h2, h3⟩ := fin2_box_eval x 0 0 hx
        have hxz : x = 0 := by
          ext i; fin_cases i <;> simp [le_antisymm h1 h0, le_antisymm h3 h2]
        exact hxz ▸ subset_convexHull ℝ V h0V
      · rcases hV4 hy with rfl | rfl | rfl | rfl
        · fin_cases i <;> norm_num [M4, Matrix.mulVec, dotProduct]
        · exact False.elim (he0 hy)
        · exact False.elim (he1 hy)
        · exact False.elim (he01 hy)

/-! ### Linear-system rank reduction -/

/-- Given a consistent finite linear system `M i ⬝ᵥ z = rhs i` (`i ∈ S`, witnessed by `z₀`),
there exists a subset `I ⊆ S` of size at most `Fintype.card d` such that every solution of the
subsystem `I` automatically satisfies all equations in `S`. -/
theorem rowReduce_linear_system {ι d : Type*} [Fintype d] (S : Finset ι)
    (M : ι → (d → ℝ)) (rhs : ι → ℝ) (z₀ : d → ℝ) (hz₀ : ∀ i ∈ S, M i ⬝ᵥ z₀ = rhs i) :
    ∃ I ⊆ S, I.card ≤ Fintype.card d ∧
      ∀ z : d → ℝ, (∀ i ∈ I, M i ⬝ᵥ z = rhs i) → ∀ i ∈ S, M i ⬝ᵥ z = rhs i := by
  classical
  let C : Finset (Finset ι) :=
    S.powerset.filter fun I ↦ LinearIndependent ℝ (fun k : I ↦ M k.1)
  have h0_mem : ∅ ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset S),
      linearIndependent_empty_type⟩
  obtain ⟨I, hIC, hI_max⟩ := Finset.exists_max_image C Finset.card ⟨∅, h0_mem⟩
  have hIS : I ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hIC).1
  have hI_lin : LinearIndependent ℝ (fun k : I ↦ M k.1) := (Finset.mem_filter.mp hIC).2
  have hI_card : I.card ≤ Fintype.card d := by
    have hfin : Fintype.card I ≤ Module.finrank ℝ (d → ℝ) := hI_lin.fintype_card_le_finrank
    rwa [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] at hfin
  refine ⟨I, hIS, hI_card, fun z hz i hiS ↦ ?_⟩
  have hspan : M i ∈ Submodule.span ℝ (Set.range (fun k : I ↦ M k.1)) := by
    by_cases hiI : i ∈ I
    · exact Submodule.subset_span ⟨⟨i, hiI⟩, rfl⟩
    · by_contra hnotSpan
      have hlin_on : LinearIndepOn ℝ M (I : Set ι) := hI_lin
      have hlin_ins : LinearIndepOn ℝ M (insert i (I : Set ι)) :=
        hlin_on.insert (by rwa [Set.image_eq_range])
      let ins : Finset ι := insert i I
      have hins_lin : LinearIndependent ℝ (fun k : ins ↦ M k.1) := by
        change LinearIndepOn ℝ M (ins : Set ι)
        simpa [ins, Finset.coe_insert] using hlin_ins
      have hins_mem : ins ∈ C := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hiS, hIS⟩), hins_lin⟩
      have hcard_le := hI_max ins hins_mem
      dsimp [ins] at hcard_le; rw [Finset.card_insert_of_notMem hiI] at hcard_le; omega
  have hdot_eq : M i ⬝ᵥ z = M i ⬝ᵥ z₀ := by
    refine Submodule.span_induction (p := fun v _ ↦ v ⬝ᵥ z = v ⬝ᵥ z₀) ?_ ?_ ?_ ?_ hspan
    · rintro _ ⟨k, rfl⟩; exact (hz k.1 k.2).trans (hz₀ k.1 (hIS k.2)).symm
    · simp
    · intro u v _ _ hu hv; simp [add_dotProduct, hu, hv]
    · intro c v _ hv; simp [smul_dotProduct, hv]
  exact hdot_eq.trans (hz₀ i hiS)

/-! ### Yannakakis extended formulation from a deterministic communication protocol -/

/-- **Yannakakis communication-complexity lifting for small-RHS packing cuts.**
Given a packing polytope `packingPolytope A ⊆ [0, 1]^n` (`A ≥ 0`), a bound `δ_max : ℕ`, and a
deterministic communication protocol `T` evaluating the slack `a.2 - ∑ j ∈ B, a.1 j` on all valid
small-RHS Alice inputs `a` and feasible binary supports `B ∈ feasibleSupports A 1`, there exists
a nonnegative linear extended formulation `E` of `integerHull (packingPolytope A)` of size at most
`4 * n + 4 * 2 ^ T.depth` (`E.numVars = T.numLeaves`, `E.numIneqs ≤ 4 * n + 3 * T.numLeaves`) that
captures every valid integer-coefficient inequality `c_ℝ ⬝ᵥ y ≤ δ` of
`integerHull (packingPolytope A)` with `δ ≤ δ_max`. -/
theorem yannakakis_ef_of_commTree {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hP : packingPolytope A ⊆ Set.Icc 0 1) {δ_max : ℕ}
    (T : CommunicationComplexity.CommTree (AliceInput n) (BobInput n) ℕ)
    (hT : ∀ (a : AliceInput n) (B : BobInput n),
      B ∈ feasibleSupports A 1 → a.2 ≤ δ_max →
      (∀ Y ∈ feasibleSupports A 1, ∑ j ∈ Y, a.1 j ≤ a.2) →
      T.reachLabel a B = a.2 - ∑ j ∈ B, a.1 j) :
    ∃ E : LinearExtendedFormulation (Fin n),
      E.numVars = T.numLeaves ∧
      E.numIneqs ≤ 4 * n + 3 * T.numLeaves ∧
      E.size ≤ 4 * n + 4 * 2 ^ T.depth ∧
      integerHull (packingPolytope A) ⊆ E.proj ∧
      (∀ x ∈ E.proj, 0 ≤ x) ∧
      ∀ (c : Fin n → ℤ) (δ : ℤ), δ ≤ δ_max →
        (∀ y ∈ integerHull (packingPolytope A), (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ (δ : ℝ)) →
        ∀ x ∈ E.proj, (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ (δ : ℝ) := by
  classical
  let J_live : Finset (Fin n) := Finset.univ.filter fun j ↦ ∀ i : Fin m, A i j ≤ 1
  have hsingleton_mem (j : Fin n) :
      ({j} : Finset (Fin n)) ∈ feasibleSupports A 1 ↔ j ∈ J_live := by
    rw [mem_feasibleSupports_iff]
    refine ⟨fun hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun i ↦ ?_⟩, fun hj ↦
      (single_mem_packingPolytope_of_le_one (Finset.mem_filter.mp hj).2
        (by simp) (fun k hkj ↦ by simp [hkj])).1⟩
    simpa [Matrix.mulVec, dotProduct] using hj.2 i
  have hzero_notLive {j : Fin n} (hj : j ∉ J_live) {y : Fin n → ℝ}
      (hy : y ∈ integerHull (packingPolytope A)) : y j = 0 := by
    have hnot : ¬ ∀ i : Fin m, A i j ≤ 1 := fun h ↦
      hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    push Not at hnot
    obtain ⟨i, hij⟩ := hnot
    exact apply_eq_zero_of_mem_integerHull_packingPolytope_of_one_lt (hA i) hij hy
  let S_a : Finset (AliceInput n) :=
    (Fintype.piFinset (fun _ : Fin n ↦ Finset.range (δ_max + 1)) ×ˢ
      Finset.range (δ_max + 1)).filter fun a ↦
        (∀ j ∉ J_live, a.1 j = 0) ∧ (∀ Y ∈ feasibleSupports A 1, ∑ j ∈ Y, a.1 j ≤ a.2)
  have hmem_Sa {a : AliceInput n} :
      a ∈ S_a ↔ a.2 ≤ δ_max ∧ (∀ j ∉ J_live, a.1 j = 0) ∧
        (∀ Y ∈ feasibleSupports A 1, ∑ j ∈ Y, a.1 j ≤ a.2) := by
    simp only [S_a, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_range, Nat.lt_succ_iff]
    refine ⟨fun ⟨⟨_, ha2⟩, hl, hv⟩ ↦ ⟨ha2, hl, hv⟩, fun ⟨ha2, hl, hv⟩ ↦ ⟨⟨fun j ↦ ?_, ha2⟩, hl, hv⟩⟩
    by_cases hj : j ∈ J_live
    · have hsing := hv {j} ((hsingleton_mem j).mpr hj)
      simp only [Finset.sum_singleton] at hsing
      exact hsing.trans ha2
    · rw [hl j hj]; exact Nat.zero_le _
  let L : ℕ := T.numLeaves
  let u : AliceInput n → Fin L → ℝ := fun a idx ↦
    Set.indicator (T.leafRegions idx).1 (fun _ ↦ ((T.leafRegions idx).2.2 : ℝ)) a
  let v : BobInput n → Fin L → ℝ := fun B idx ↦
    Set.indicator (T.leafRegions idx).2.1 (fun _ ↦ (1 : ℝ)) B
  have hu0 (a : AliceInput n) (idx : Fin L) : 0 ≤ u a idx :=
    Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) _
  have hv0 (B : BobInput n) (idx : Fin L) : 0 ≤ v B idx :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  let M : AliceInput n → (Fin n ⊕ Fin L → ℝ) := fun a ↦ Sum.elim (fun j ↦ (a.1 j : ℝ)) (u a)
  let rhs : AliceInput n → ℝ := fun a ↦ (a.2 : ℝ)
  have hM_eq {a : AliceInput n} (ha : a ∈ S_a) {B : BobInput n}
      (hB : B ∈ feasibleSupports A 1) :
      M a ⬝ᵥ Sum.elim (fun j ↦ if j ∈ B then (1 : ℝ) else 0) (v B) = rhs a := by
    rcases hmem_Sa.mp ha with ⟨ha2, _, hval⟩
    have hsum_le : ∑ j ∈ B, a.1 j ≤ a.2 := hval B hB
    have hT_eval : T.reachLabel a B = a.2 - ∑ j ∈ B, a.1 j := hT a B hB ha2 hval
    have hrect : u a ⬝ᵥ v B = ((T.reachLabel a B : ℕ) : ℝ) := by
      simpa [dotProduct, u, v] using (commTree_reachLabel_eq_sum_leafRegions T a B).symm
    have hdot_B : (fun j ↦ (a.1 j : ℝ)) ⬝ᵥ (fun j ↦ if j ∈ B then (1 : ℝ) else 0) =
        ∑ j ∈ B, (a.1 j : ℝ) := by simp [dotProduct, Finset.sum_ite_mem]
    have hcast_sub : ((T.reachLabel a B : ℕ) : ℝ) = (a.2 : ℝ) - ∑ j ∈ B, (a.1 j : ℝ) := by
      rw [hT_eval, Nat.cast_sub hsum_le]; push_cast; rfl
    have hsplit : M a ⬝ᵥ Sum.elim (fun j ↦ if j ∈ B then (1 : ℝ) else 0) (v B) =
        (fun j ↦ (a.1 j : ℝ)) ⬝ᵥ (fun j ↦ if j ∈ B then (1 : ℝ) else 0) + u a ⬝ᵥ v B := by
      simp [M, dotProduct, Fintype.sum_sum_type]
    rw [hsplit, hdot_B, hrect, hcast_sub]; dsimp [rhs]; ring
  have hempty_feas : (∅ : Finset (Fin n)) ∈ feasibleSupports A 1 := by
    have h0 : (fun j : Fin n ↦ if j ∈ (∅ : Finset (Fin n)) then (1 : ℝ) else 0) = 0 := by
      ext; simp
    rw [mem_feasibleSupports_iff, h0]
    exact zero_mem_packingPolytope A
  let z₀ : Fin n ⊕ Fin L → ℝ := Sum.elim (fun _ ↦ (0 : ℝ)) (v ∅)
  obtain ⟨I, hIS, hI_card, hI_span⟩ := rowReduce_linear_system S_a M rhs z₀ fun a ha ↦ by
    simpa [z₀] using hM_eq ha hempty_feas
  have hI_card_bound : I.card ≤ n + L := by
    simpa [Fintype.card_sum, Fintype.card_fin] using hI_card
  let totalIneqs : ℕ := n + n + L + I.card + I.card
  let eRow : Fin n ⊕ Fin n ⊕ Fin L ⊕ I ⊕ I ≃ Fin totalIneqs :=
    Fintype.equivFinOfCardEq (by simp [totalIneqs]; omega)
  let E : LinearExtendedFormulation (Fin n) :=
    { numVars := L
      numIneqs := totalIneqs
      C := Matrix.of fun r j ↦ match eRow.symm r with
        | .inl j₀ => if j = j₀ then -1 else 0
        | .inr (.inl j₀) => if j = j₀ then (if j₀ ∈ J_live then 0 else 1) else 0
        | .inr (.inr (.inl _)) => 0
        | .inr (.inr (.inr (.inl a))) => (a.1.1 j : ℝ)
        | .inr (.inr (.inr (.inr a))) => -((a.1.1 j : ℝ))
      D := Matrix.of fun r k ↦ match eRow.symm r with
        | .inl _ => 0
        | .inr (.inl _) => 0
        | .inr (.inr (.inl k₀)) => if k = k₀ then -1 else 0
        | .inr (.inr (.inr (.inl a))) => u a.1 k
        | .inr (.inr (.inr (.inr a))) => -(u a.1 k)
      d := fun r ↦ match eRow.symm r with
        | .inr (.inr (.inr (.inl a))) => rhs a.1
        | .inr (.inr (.inr (.inr a))) => -(rhs a.1)
        | _ => 0 }
  have hrow1 (x : Fin n → ℝ) (y : Fin L → ℝ) (j : Fin n) :
      (E.C *ᵥ x + E.D *ᵥ y) (eRow (.inl j)) = -x j := by
    simp only [E, eRow, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (by simp)]; simp
  have hrow2 (x : Fin n → ℝ) (y : Fin L → ℝ) (j : Fin n) :
      (E.C *ᵥ x + E.D *ᵥ y) (eRow (.inr (.inl j))) = if j ∈ J_live then 0 else x j := by
    simp only [E, eRow, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (by simp)]; simp
  have hrow3 (x : Fin n → ℝ) (y : Fin L → ℝ) (k : Fin L) :
      (E.C *ᵥ x + E.D *ᵥ y) (eRow (.inr (.inr (.inl k)))) = -y k := by
    simp only [E, eRow, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) (by simp)]; simp
  have hrow4 (x : Fin n → ℝ) (y : Fin L → ℝ) (a : I) :
      (E.C *ᵥ x + E.D *ᵥ y) (eRow (.inr (.inr (.inr (.inl a))))) =
        M a.1 ⬝ᵥ Sum.elim x y := by
    simp [E, M, eRow, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hrow5 (x : Fin n → ℝ) (y : Fin L → ℝ) (a : I) :
      (E.C *ᵥ x + E.D *ᵥ y) (eRow (.inr (.inr (.inr (.inr a))))) =
        -(M a.1 ⬝ᵥ Sum.elim x y) := by
    simp [E, M, eRow, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib,
      neg_add_rev, add_comm]
  have hE_numIneqs : E.numIneqs ≤ 4 * n + 3 * L := by dsimp [E, totalIneqs]; omega
  have hE_size : E.size ≤ 4 * n + 4 * 2 ^ T.depth := by
    have hL : L ≤ 2 ^ T.depth := T.numLeaves_le_two_pow
    rw [LinearExtendedFormulation.size_def]; dsimp [E] at hE_numIneqs ⊢; omega
  have hhull_sub_E : integerHull (packingPolytope A) ⊆ E.proj := by
    rw [integerHull_eq_convexHull_inter_binaryPoints_of_subset_Icc hP]
    refine convexHull_min ?_ E.convex_proj
    rintro x ⟨hxP, hxB⟩
    let B : Finset (Fin n) := Finset.univ.filter fun j ↦ x j = 1
    have hx_eq_B : x = fun j ↦ if j ∈ B then (1 : ℝ) else 0 := by
      ext j; rcases hxB j with hj | hj <;> simp [B, hj]
    have hB_feas : B ∈ feasibleSupports A 1 := by
      rw [mem_feasibleSupports_iff, ← hx_eq_B]; exact hxP
    have hx_hull : x ∈ integerHull (packingPolytope A) :=
      inter_intPoints_subset_integerHull _ ⟨hxP, binaryPoints_subset_intPoints hxB⟩
    refine ⟨v B, fun r ↦ ?_⟩
    obtain ⟨p, rfl⟩ := eRow.surjective r
    rcases p with j | j | k | a | a
    · rw [hrow1]; simpa [E, eRow] using neg_nonpos.mpr (hxP.1 j)
    · rw [hrow2]
      by_cases hj : j ∈ J_live
      · simp [E, eRow, hj]
      · simp [E, eRow, hj, hzero_notLive hj hx_hull]
    · rw [hrow3]; simpa [E, eRow] using neg_nonpos.mpr (hv0 B k)
    · rw [hrow4]; have hMeq := hM_eq (hIS a.2) hB_feas; rw [← hx_eq_B] at hMeq
      simpa [E, eRow] using hMeq.le
    · rw [hrow5]; have hMeq := hM_eq (hIS a.2) hB_feas; rw [← hx_eq_B] at hMeq
      simp only [E, eRow, Equiv.symm_apply_apply]; linarith
  have hE_nonneg : ∀ x ∈ E.proj, 0 ≤ x := fun x ⟨y, hy⟩ j ↦ by
    have h1 := hy (eRow (.inl j))
    simp only [hrow1, E, eRow, Equiv.symm_apply_apply] at h1
    exact neg_nonpos.mp h1
  refine ⟨E, rfl, hE_numIneqs, hE_size, hhull_sub_E, hE_nonneg, ?_⟩
  intro c δ hδ hvalid x ⟨y, hy⟩
  have hx0 : 0 ≤ x := hE_nonneg x ⟨y, hy⟩
  have hx_zero_notLive : ∀ j ∉ J_live, x j = 0 := fun j hj ↦ by
    have h2 := hy (eRow (.inr (.inl j)))
    simp only [hrow2, E, eRow, Equiv.symm_apply_apply, hj, ↓reduceIte] at h2
    exact le_antisymm h2 (hx0 j)
  have hy0 : 0 ≤ y := fun k ↦ by
    have h3 := hy (eRow (.inr (.inr (.inl k))))
    simp only [hrow3, E, eRow, Equiv.symm_apply_apply] at h3
    exact neg_nonpos.mp h3
  have hI_sat : ∀ a ∈ I, M a ⬝ᵥ Sum.elim x y = rhs a := fun a ha ↦ by
    have h4 := hy (eRow (.inr (.inr (.inr (.inl ⟨a, ha⟩)))))
    have h5 := hy (eRow (.inr (.inr (.inr (.inr ⟨a, ha⟩)))))
    simp only [hrow4, hrow5, E, eRow, Equiv.symm_apply_apply] at h4 h5
    linarith
  have hhull_nonneg : integerHull (packingPolytope A) ⊆ {w | 0 ≤ w} :=
    (integerHull_subset_of_convex (convex_packingPolytope A)).trans fun _ hw ↦ hw.1
  obtain ⟨hc_pos_nonneg, hc_pos_valid⟩ := valid_posPart_of_isDownwardMonotone hhull_nonneg
    (isDownwardMonotone_integerHull_packingPolytope hA hP) hvalid
  have hδ_nonneg : (0 : ℝ) ≤ (δ : ℝ) := by
    simpa using hvalid 0 (inter_intPoints_subset_integerHull _
      ⟨zero_mem_packingPolytope A, zero_mem_intPoints⟩)
  have hδ_int_nonneg : (0 : ℤ) ≤ δ := by exact_mod_cast hδ_nonneg
  let c' : Fin n → ℕ := fun j ↦ if j ∈ J_live then (max (c j) 0).toNat else 0
  let δ' : ℕ := δ.toNat
  let a' : AliceInput n := (c', δ')
  have hδ'_cast : (δ' : ℝ) = (δ : ℝ) := by
    dsimp [δ']; exact_mod_cast Int.toNat_of_nonneg hδ_int_nonneg
  have hc'_cast {j : Fin n} (hj : j ∈ J_live) : (c' j : ℝ) = ((max (c j) 0 : ℤ) : ℝ) := by
    simp only [c', hj, ↓reduceIte]; exact_mod_cast Int.toNat_of_nonneg (hc_pos_nonneg j)
  have hc'_hull (w : Fin n → ℝ) (hw : w ∈ integerHull (packingPolytope A)) :
      (fun j ↦ (c' j : ℝ)) ⬝ᵥ w ≤ (δ : ℝ) := by
    have heq : (fun j ↦ (c' j : ℝ)) ⬝ᵥ w = (fun j ↦ ((max (c j) 0 : ℤ) : ℝ)) ⬝ᵥ w := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ J_live
      · dsimp only; rw [hc'_cast hj]
      · simp [c', hj, hzero_notLive hj hw]
    rw [heq]; exact hc_pos_valid w hw
  have ha'_mem : a' ∈ S_a := by
    rw [hmem_Sa]
    refine ⟨by dsimp [a', δ']; omega, fun j hj ↦ by simp [a', c', hj], fun Y hY ↦ ?_⟩
    let xY : Fin n → ℝ := fun j ↦ if j ∈ Y then 1 else 0
    have hle := hc'_hull xY (inter_intPoints_subset_integerHull _
      ⟨mem_feasibleSupports_iff.mp hY, binaryPoints_subset_intPoints fun j ↦ by
        dsimp [xY]; split_ifs <;> simp⟩)
    have hdot : (fun j ↦ (c' j : ℝ)) ⬝ᵥ xY = ((∑ j ∈ Y, c' j : ℕ) : ℝ) := by
      simp [xY, dotProduct, Finset.sum_ite_mem]
    rw [hdot, ← hδ'_cast] at hle; exact_mod_cast hle
  have hMa' : M a' ⬝ᵥ Sum.elim x y = rhs a' := hI_span (Sum.elim x y) hI_sat a' ha'_mem
  have hM_split : M a' ⬝ᵥ Sum.elim x y = (fun j ↦ (c' j : ℝ)) ⬝ᵥ x + u a' ⬝ᵥ y := by
    simp [M, a', dotProduct, Fintype.sum_sum_type]
  have huy_nonneg : 0 ≤ u a' ⬝ᵥ y :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hu0 a' k) (hy0 k)
  have hc'x_le : (fun j ↦ (c' j : ℝ)) ⬝ᵥ x ≤ (δ : ℝ) := by
    have h1 : (fun j ↦ (c' j : ℝ)) ⬝ᵥ x + u a' ⬝ᵥ y = (δ : ℝ) := by
      simpa [rhs, a', hδ'_cast] using hM_split.symm.trans hMa'
    linarith
  have hcx_le : (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ (fun j ↦ (c' j : ℝ)) ⬝ᵥ x := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j ∈ J_live
    · exact mul_le_mul_of_nonneg_right
        (by dsimp only; rw [hc'_cast hj]; exact_mod_cast le_max_left (c j) 0) (hx0 j)
    · simp [c', hj, hx_zero_notLive j hj]
  exact hcx_le.trans hc'x_le

/-! ### Extended formulation for `r`-neighborhood-exact relaxations -/

private noncomputable def liftSubtypeC {n : Type*} (S : Set n) [Fintype S]
    (E : LinearExtendedFormulation S) : Matrix (Fin E.numIneqs) n ℝ := by
  classical
  exact Matrix.of fun r j ↦ if hj : j ∈ S then E.C r ⟨j, hj⟩ else 0

private noncomputable def liftSubtype {n : Type*} [Fintype n] (S : Set n) [Fintype S]
    (E : LinearExtendedFormulation S) : LinearExtendedFormulation n where
  numVars := E.numVars
  numIneqs := E.numIneqs
  C := liftSubtypeC S E
  D := E.D
  d := E.d

private lemma liftSubtype_numVars {n : Type*} [Fintype n] (S : Set n) [Fintype S]
    (E : LinearExtendedFormulation S) : (liftSubtype S E).numVars = E.numVars := by
  unfold liftSubtype; rfl

private lemma liftSubtype_numIneqs {n : Type*} [Fintype n] (S : Set n) [Fintype S]
    (E : LinearExtendedFormulation S) : (liftSubtype S E).numIneqs = E.numIneqs := by
  unfold liftSubtype; rfl

private lemma liftSubtype_proj {n : Type*} [Fintype n] (S : Set n) [Fintype S]
    (E : LinearExtendedFormulation S) :
    (liftSubtype S E).proj = {x : n → ℝ | (fun j : S ↦ x j.1) ∈ E.proj} := by
  classical
  have hmul (x : n → ℝ) (r : Fin E.numIneqs) :
      (liftSubtypeC S E *ᵥ x) r = (E.C *ᵥ fun j : S ↦ x j.1) r := by
    simp only [liftSubtypeC, Matrix.mulVec, dotProduct, Matrix.of_apply, dite_mul, zero_mul]
    have hsplit := (Fintype.sum_subtype_add_sum_subtype (p := fun j ↦ j ∈ S)
      (fun j ↦ if hj : j ∈ S then E.C r ⟨j, hj⟩ * x j else 0)).symm
    have hsw : ∀ (s₁ s₂ : Finset S), s₁ = s₂ →
        (∑ j ∈ s₁, if hj : j.1 ∈ S then E.C r ⟨j.1, hj⟩ * x j.1 else 0) =
        ∑ j ∈ s₂, E.C r j * x j.1 := by
      rintro s₁ s₂ rfl; exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
    refine hsplit.trans ((congrArg₂ (· + ·) (hsw _ _ ?_)
      (Finset.sum_eq_zero fun j _ ↦ by simp [j.2])).trans (add_zero _))
    exact congrArg (@Finset.univ S) (Subsingleton.elim _ _)
  ext x
  unfold liftSubtype
  simp only [LinearExtendedFormulation.mem_proj_iff, Set.mem_ofPred_eq]
  refine exists_congr fun y ↦ forall_congr' fun r ↦ ?_
  rw [Pi.add_apply, Pi.add_apply, hmul]

private lemma card_tupleNeighborhood_binaryPoints_le {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) {τ : ℝ} (hτ : 0 < τ) {r : ℕ}
    (T : Fin r → m) (hn : 1 ≤ Fintype.card n) (VT : Finset (n → ℝ))
    (hVT : ∀ y ∈ VT, y ∈ packingPolytope A ∩ binaryPoints n ∧
      Function.support y ⊆ tupleNeighborhood A τ T) :
    VT.card ≤ 3 * (Fintype.card n) ^ ⌊(r : ℝ) / τ⌋₊ := by
  classical
  let k : ℕ := ⌊(r : ℝ) / τ⌋₊
  let toSupp : (n → ℝ) → Finset n := fun y ↦ Finset.univ.filter fun j ↦ y j = 1
  have hinj : Set.InjOn toSupp (VT : Set (n → ℝ)) := fun y₁ hy₁ y₂ hy₂ heq ↦ by
    ext j
    have hj_iff : y₁ j = 1 ↔ y₂ j = 1 := by simpa [toSupp] using Finset.ext_iff.mp heq j
    rcases (hVT y₁ hy₁).1.2 j with h1 | h1 <;> rcases (hVT y₂ hy₂).1.2 j with h2 | h2 <;>
      simp_all
  let C : Finset (Finset n) := (Finset.range (k + 1)).biUnion fun s ↦
    (Finset.univ : Finset n).powersetCard s
  have himg : Finset.image toSupp VT ⊆ C := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨y, hyVT, rfl⟩
    obtain ⟨⟨hyP, hyB⟩, hySupp⟩ := hVT y hyVT
    have hsum_ind :
        (∑ j : n, Set.indicator (tupleNeighborhood A τ T) y j) = ((toSupp y).card : ℝ) := by
      have hind_eq (j : n) :
          Set.indicator (tupleNeighborhood A τ T) y j = if j ∈ toSupp y then (1 : ℝ) else 0 := by
        by_cases hj : j ∈ toSupp y
        · have hyj : y j = 1 := (Finset.mem_filter.mp hj).2
          have hjN : j ∈ tupleNeighborhood A τ T := hySupp (Function.mem_support.mpr (by linarith))
          simp [hj, hjN, hyj]
        · have hyj0 : y j = 0 := (hyB j).resolve_right fun h ↦
            hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          by_cases hjN : j ∈ tupleNeighborhood A τ T <;> simp [hj, hjN, hyj0]
      simp_rw [hind_eq, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hmul : τ * ∑ j : n, Set.indicator (tupleNeighborhood A τ T) y j ≤ (r : ℝ) :=
      mul_sum_indicator_tupleNeighborhood_le hA T hyP
    rw [hsum_ind] at hmul
    have hle_k : (toSupp y).card ≤ k :=
      (Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg r) hτ.le)).mpr
        ((le_div_iff₀ hτ).mpr (by linarith))
    exact Finset.mem_biUnion.mpr ⟨(toSupp y).card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  calc VT.card
    _ = (Finset.image toSupp VT).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ C.card := Finset.card_le_card himg
    _ ≤ ∑ s ∈ Finset.range (k + 1), ((Finset.univ : Finset n).powersetCard s).card :=
        Finset.card_biUnion_le
    _ = ∑ s ∈ Finset.range (k + 1), (Fintype.card n).choose s :=
        Finset.sum_congr rfl fun s _ ↦ by rw [Finset.card_powersetCard, Finset.card_univ]
    _ ≤ 3 * (Fintype.card n) ^ k := sum_choose_le_three_mul_pow hn

/-- **Construction of an `r`-neighborhood-exact extended formulation.**
For any nonnegative matrix `A : Matrix m n ℝ` with `packingPolytope A ⊆ [0, 1]^n`, threshold
`0 < τ`, and tuple size `r : ℕ`, there exists a linear extended formulation `E` whose projection
`Q := E.proj` is nonnegative, convex, downward monotone, contains `integerHull (packingPolytope A)`,
is `r`-neighborhood-exact (`IsNeighborhoodExact A τ r Q`), and has size at most
`Fintype.card n + (Fintype.card m)^r * (6 * (Fintype.card n)^⌊r / τ⌋₊ + 2 * Fintype.card n + 2)`
(and at most `11 * (Fintype.card m) ^ r * (Fintype.card n) ^ (1 + ⌊(r : ℝ) / τ⌋₊)`). -/
theorem exists_r_neighborhood_exact_ef {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hP : packingPolytope A ⊆ Set.Icc 0 1)
    {τ : ℝ} (hτ : 0 < τ) (r : ℕ) :
    ∃ E : LinearExtendedFormulation n,
      E.proj ⊆ {x | 0 ≤ x} ∧
      Convex ℝ E.proj ∧
      IsDownwardMonotone E.proj ∧
      integerHull (packingPolytope A) ⊆ E.proj ∧
      IsNeighborhoodExact A τ r E.proj ∧
      E.size ≤ Fintype.card n +
        (Fintype.card m) ^ r *
          (6 * (Fintype.card n) ^ ⌊(r : ℝ) / τ⌋₊ + 2 * Fintype.card n + 2) ∧
      E.size ≤ 11 * (Fintype.card m) ^ r * (Fintype.card n) ^ (1 + ⌊(r : ℝ) / τ⌋₊) := by
  classical
  by_cases hn0 : Fintype.card n = 0
  · obtain ⟨E, hproj, _, _, hsize⟩ := ef_integerHull_packingPolytope_of_card_zero hn0 A
    have hEmpty : IsEmpty n := Fintype.card_eq_zero_iff.mp hn0
    refine ⟨E, fun x _ j ↦ IsEmpty.elim hEmpty j, E.convex_proj, fun _ y _ _ _ ↦ ?_,
      hproj ▸ Set.Subset.rfl, ?_, by simp [hsize], by simp [hsize]⟩
    · rw [Subsingleton.elim y 0, hproj]
      exact inter_intPoints_subset_integerHull _ ⟨zero_mem_packingPolytope A, zero_mem_intPoints⟩
    · rw [hproj]; exact isNeighborhoodExact_integerHull_packingPolytope A τ r
  · have hn_ge1 : 1 ≤ Fintype.card n := Nat.one_le_iff_ne_zero.mpr hn0
    have : Nonempty n := Fintype.card_pos_iff.mp hn_ge1
    have : Nonempty m := nonempty_row_of_packingPolytope_subset_Icc hP
    have hm_ge1 : 1 ≤ Fintype.card m := Fintype.card_pos
    let en : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
    let E_nonneg : LinearExtendedFormulation n :=
      LinearExtendedFormulation.ofHalfspaces (Fintype.card n)
        (Matrix.of fun r' j ↦ if j = en.symm r' then -1 else 0) 0
    have hE_nonneg_proj : E_nonneg.proj = {x : n → ℝ | 0 ≤ x} := by
      rw [LinearExtendedFormulation.ofHalfspaces_proj]
      ext x; rw [Matrix.mem_halfspacePolyhedron_iff, Set.mem_ofPred_eq]
      refine ⟨fun hx j ↦ ?_, fun hx r' ↦ ?_⟩
      · have h := hx (en j)
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply,
          Pi.zero_apply] at h
        rw [Finset.sum_eq_single j (fun _ _ hkj ↦ by simp [hkj]) (by simp)] at h
        simpa using neg_nonpos.mp (by simpa using h)
      · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
        rw [Finset.sum_eq_single (en.symm r') (fun _ _ hkr ↦ by simp [hkr]) (by simp)]
        simp [neg_nonpos.mpr (hx (en.symm r'))]
    let VSet (T : Fin r → m) : Set (n → ℝ) :=
      {y ∈ packingPolytope A ∩ binaryPoints n | Function.support y ⊆ tupleNeighborhood A τ T}
    have hV_fin (T : Fin r → m) : (VSet T).Finite :=
      finite_binaryPoints.subset fun _ hy ↦ hy.1.2
    let VFin (T : Fin r → m) : Finset (n → ℝ) := (hV_fin T).toFinset
    let VSub (T : Fin r → m) : Finset (tupleNeighborhood A τ T → ℝ) :=
      (VFin T).image fun y j ↦ y j.1
    let E_T (T : Fin r → m) : LinearExtendedFormulation n :=
      liftSubtype (tupleNeighborhood A τ T) (LinearExtendedFormulation.ofConvexHull (VSub T))
    let E := E_nonneg.inter (LinearExtendedFormulation.iInter E_T)
    have hET_proj (T : Fin r → m) :
        (E_T T).proj =
          {x : n → ℝ | Set.indicator (tupleNeighborhood A τ T) x ∈ convexHull ℝ (VSet T)} := by
      ext x
      dsimp only [E_T, VSet]
      rw [liftSubtype_proj, Set.mem_ofPred_eq, LinearExtendedFormulation.ofConvexHull_proj]
      have hVSub_coe :
          (VSub T : Set (tupleNeighborhood A τ T → ℝ)) =
            (fun (y : n → ℝ) (j : tupleNeighborhood A τ T) ↦ y j.1) '' VSet T := by
        ext z; simp [VSub, VFin]
      rw [hVSub_coe]
      exact (indicator_mem_convexHull_tupleNeighborhood_iff_restrict A τ T x).symm
    have hE_proj : E.proj = {x : n → ℝ | 0 ≤ x} ∩
        ⋂ T : Fin r → m,
          {x : n → ℝ | Set.indicator (tupleNeighborhood A τ T) x ∈ convexHull ℝ (VSet T)} := by
      simp only [E, LinearExtendedFormulation.inter_proj,
        LinearExtendedFormulation.iInter_proj, hE_nonneg_proj, hET_proj]
    have hQ_nonneg : E.proj ⊆ {x | 0 ≤ x} := hE_proj ▸ Set.inter_subset_left
    have hQ_down : IsDownwardMonotone E.proj := by
      rw [hE_proj]
      intro x y hx hy0 hyx
      refine ⟨hy0, Set.mem_iInter.mpr fun T ↦ ?_⟩
      refine isDownwardMonotone_convexHull_tupleNeighborhood hA τ T (Set.mem_iInter.mp hx.2 T)
        (fun j ↦ Set.indicator_nonneg (fun k _ ↦ hy0 k) j) fun j ↦ ?_
      by_cases hj : j ∈ tupleNeighborhood A τ T <;> simp [hj, hyx j]
    have hhull_sub_Q : integerHull (packingPolytope A) ⊆ E.proj := by
      have hhull_nonneg : integerHull (packingPolytope A) ⊆ {x | 0 ≤ x} :=
        (integerHull_subset_of_convex (convex_packingPolytope A)).trans fun _ hx ↦ hx.1
      have hhull_ind := (isNeighborhoodExact_iff_indicator_mem_convexHull hA hP hhull_nonneg).mp
        (isNeighborhoodExact_integerHull_packingPolytope A τ r)
      rw [hE_proj]
      exact fun x hx ↦ ⟨hhull_nonneg hx, Set.mem_iInter.mpr fun T ↦ hhull_ind T x hx⟩
    have hQ_nbh : IsNeighborhoodExact A τ r E.proj :=
      isNeighborhoodExact_of_indicator_mem_convexHull fun T x hx ↦ by
        rw [hE_proj] at hx; exact Set.mem_iInter.mp hx.2 T
    have hVFin_card (T : Fin r → m) : (VFin T).card ≤ 3 * (Fintype.card n) ^ ⌊(r : ℝ) / τ⌋₊ :=
      card_tupleNeighborhood_binaryPoints_le hA hτ T hn_ge1 (VFin T) fun y hy ↦ by
        simpa [VFin, VSet] using hy
    have hET_vars (T : Fin r → m) : (E_T T).numVars ≤ 3 * (Fintype.card n) ^ ⌊(r : ℝ) / τ⌋₊ := by
      dsimp [E_T]; rw [liftSubtype_numVars, LinearExtendedFormulation.ofConvexHull_numVars]
      exact Finset.card_image_le.trans (hVFin_card T)
    have hET_ineqs (T : Fin r → m) :
        (E_T T).numIneqs ≤ 2 * Fintype.card n + 2 + 3 * (Fintype.card n) ^ ⌊(r : ℝ) / τ⌋₊ := by
      dsimp [E_T]; rw [liftSubtype_numIneqs, LinearExtendedFormulation.ofConvexHull_numIneqs]
      have hcard_sub : Fintype.card (tupleNeighborhood A τ T) ≤ Fintype.card n :=
        Fintype.card_subtype_le _
      have hVSub_le : (VSub T).card ≤ 3 * (Fintype.card n) ^ ⌊(r : ℝ) / τ⌋₊ :=
        Finset.card_image_le.trans (hVFin_card T)
      omega
    have hE_size_le : E.size ≤ Fintype.card n +
        (Fintype.card m) ^ r *
          (6 * (Fintype.card n) ^ ⌊(r : ℝ) / τ⌋₊ + 2 * Fintype.card n + 2) := by
      have hcard_tup : Fintype.card (Fin r → m) = (Fintype.card m) ^ r := by simp
      have hsum_vars : (∑ T : Fin r → m, (E_T T).numVars) ≤
          (Fintype.card m) ^ r * (3 * (Fintype.card n) ^ ⌊(r : ℝ) / τ⌋₊) :=
        (Finset.sum_le_sum fun T _ ↦ hET_vars T).trans_eq (by simp [hcard_tup])
      have hsum_ineqs : (∑ T : Fin r → m, (E_T T).numIneqs) ≤
          (Fintype.card m) ^ r *
            (2 * Fintype.card n + 2 + 3 * (Fintype.card n) ^ ⌊(r : ℝ) / τ⌋₊) :=
        (Finset.sum_le_sum fun T _ ↦ hET_ineqs T).trans_eq (by simp [hcard_tup])
      rw [LinearExtendedFormulation.inter_size, LinearExtendedFormulation.iInter_size,
        LinearExtendedFormulation.ofHalfspaces_size (Fintype.card n) _ _]
      calc Fintype.card n +
            ((∑ T : Fin r → m, (E_T T).numVars) + ∑ T : Fin r → m, (E_T T).numIneqs)
        _ ≤ Fintype.card n + ((Fintype.card m) ^ r * (3 * (Fintype.card n) ^ ⌊(r : ℝ) / τ⌋₊) +
              (Fintype.card m) ^ r *
                (2 * Fintype.card n + 2 + 3 * (Fintype.card n) ^ ⌊(r : ℝ) / τ⌋₊)) := by omega
        _ = Fintype.card n + (Fintype.card m) ^ r *
              (6 * (Fintype.card n) ^ ⌊(r : ℝ) / τ⌋₊ + 2 * Fintype.card n + 2) := by ring
    have hE_size_11 :
        E.size ≤ 11 * (Fintype.card m) ^ r * (Fintype.card n) ^ (1 + ⌊(r : ℝ) / τ⌋₊) := by
      let M : ℕ := Fintype.card m; let N : ℕ := Fintype.card n; let k : ℕ := ⌊(r : ℝ) / τ⌋₊
      have hMr : 1 ≤ M ^ r := Nat.one_le_pow r M hm_ge1
      have hNN : N ≤ N ^ (1 + k) := by
        simpa using Nat.pow_le_pow_right hn_ge1 (Nat.le_add_right 1 k)
      have hNk : N ^ k ≤ N ^ (1 + k) := Nat.pow_le_pow_right hn_ge1 (Nat.le_add_left k 1)
      have h1 : N ≤ M ^ r * N ^ (1 + k) :=
        (by simpa using hNN : N ≤ 1 * N ^ (1 + k)).trans (Nat.mul_le_mul_right _ hMr)
      have h2 : M ^ r * (6 * N ^ k + 2 * N + 2) ≤
          M ^ r * (6 * N ^ (1 + k) + 2 * N ^ (1 + k) + 2 * N ^ (1 + k)) :=
        Nat.mul_le_mul_left _ (by omega)
      calc E.size ≤ N + M ^ r * (6 * N ^ k + 2 * N + 2) := hE_size_le
        _ ≤ M ^ r * N ^ (1 + k) +
              M ^ r * (6 * N ^ (1 + k) + 2 * N ^ (1 + k) + 2 * N ^ (1 + k)) := by omega
        _ = 11 * M ^ r * N ^ (1 + k) := by ring
    exact ⟨E, hQ_nonneg, E.convex_proj, hQ_down, hhull_sub_Q, hQ_nbh, hE_size_le, hE_size_11⟩

end Papers.arxiv_2607_09222

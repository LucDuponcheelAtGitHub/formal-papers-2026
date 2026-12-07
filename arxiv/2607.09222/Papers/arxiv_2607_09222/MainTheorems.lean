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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_09222.Distribution
public import Papers.arxiv_2607_09222.ExtendedFormulation
public import Papers.arxiv_2607_09222.HypergraphMatching
public import Papers.arxiv_2607_09222.SmallRhsFormulation

/-!
# Polyhedral Approximation of Fixed-Rank Chvátal–Gomory Closures and Main Witnesses

This module proves the fixed-rank Chvátal–Gomory approximation theorem and its `(1 + \tilde{ε})`
reparameterization corollary of Eisenbrand, Fiorini, Rohwedder, and Wei under standard Lean
axioms, documents the `m = n = 1` unit-base boundary, and provides joint non-vacuity and
separation witnesses for the main extended-formulation results:

- **Fixed-rank polyhedral Chvátal–Gomory approximation**:
  `exists_polyhedral_cgClosure_approx_ef_of_two_le_mul` (for `n = 0` or `2 ≤ n * m`, with explicit
  size bound `(n * m) ^ ((1 / ε) ^ (16 * t))`), `exists_polyhedral_cgClosure_approx_ef`
  (unconditional `max 2 (...)` size bound across all dimensions),
  `not_exists_polyhedral_cgClosure_approx_ef_one_by_one` (refuting literal `(1 * 1) ^ p = 1` at
  `m = n = 1`), and `exists_polyhedral_cgClosure_approx_ef_reparam` (achieving a
  `(1 + ε_tilde)`-approximation with size `(n * m) ^ ((t / ε_tilde) ^ (32 * t))`).
- **Joint non-vacuity and separation witnesses**:
  `triangleMatchingMatrix` on `Fin 3 × Fin 3` jointly instantiates
  `exists_polyhedral_cgClosure_approx_ef` and `exists_depth_indep_cgClosure_approx_ef` while
  strictly separating `(1 / 2, 1 / 2, 1 / 2)` (`joint_witness_main_theorems_triangle`), and
  `prunedWitnessMatrix` exercises column pruning when a constraint coefficient exceeds `1`
  (`witness_main_theorem_1_column_pruning`).

## Main declarations

- `Papers.«arxiv-2607.09222».exists_polyhedral_cgClosure_approx_ef_of_two_le_mul`
- `Papers.«arxiv-2607.09222».exists_polyhedral_cgClosure_approx_ef`
- `Papers.«arxiv-2607.09222».not_exists_polyhedral_cgClosure_approx_ef_one_by_one`
- `Papers.«arxiv-2607.09222».exists_polyhedral_cgClosure_approx_ef_reparam`
- `Papers.«arxiv-2607.09222».triangleMatchingMatrix`
- `Papers.«arxiv-2607.09222».joint_witness_main_theorems_triangle`
- `Papers.«arxiv-2607.09222».prunedWitnessMatrix`
- `Papers.«arxiv-2607.09222».witness_main_theorem_1_column_pruning`

## Source correspondence

Formalizes Theorem 1 (`main/introduction.tex`, lines
64–72, and `main/proof_main_theorem_1.tex`, lines 1–54), the approximation-factor remark
(`main/introduction.tex`, lines 75–77, and `main/appendix.tex`, lines 3–10,
Appendix A), and the joint witness alignment with Theorem 2 and
Theorem 3 (`arXiv:2607.09222v1`).
-/

public section

namespace Papers.arxiv_2607_09222

open scoped Matrix Pointwise

/-! ### Column restriction, zero-padding lift, and closure embedding -/

section ColumnRestriction

private noncomputable def liftZeroPadRowEquiv {n : Type*} [Fintype n] (J : Set n)
    [DecidablePred (· ∈ J)] (numIneqs : ℕ) :
    Fin numIneqs ⊕ {j : n // j ∉ J} ⊕ {j : n // j ∉ J} ≃
      Fin (numIneqs + Fintype.card {j : n // j ∉ J} + Fintype.card {j : n // j ∉ J}) :=
  Fintype.equivFinOfCardEq (by simp; omega)

private noncomputable def liftZeroPad {n : Type*} [Fintype n] [DecidableEq n] (J : Set n)
    [DecidablePred (· ∈ J)] (E : LinearExtendedFormulation J) :
    LinearExtendedFormulation n where
  numVars := E.numVars
  numIneqs := E.numIneqs + Fintype.card {j : n // j ∉ J} + Fintype.card {j : n // j ∉ J}
  C := Matrix.of fun r j ↦ match (liftZeroPadRowEquiv J E.numIneqs).symm r with
    | .inl r₀ => if hj : j ∈ J then E.C r₀ ⟨j, hj⟩ else 0
    | .inr (.inl j₀) => if j = j₀.1 then 1 else 0
    | .inr (.inr j₀) => if j = j₀.1 then -1 else 0
  D := Matrix.of fun r k ↦ match (liftZeroPadRowEquiv J E.numIneqs).symm r with
    | .inl r₀ => E.D r₀ k
    | .inr _ => 0
  d := fun r ↦ match (liftZeroPadRowEquiv J E.numIneqs).symm r with
    | .inl r₀ => E.d r₀
    | .inr _ => 0

private lemma liftZeroPad_size_le {n : Type*} [Fintype n] [DecidableEq n] (J : Set n)
    [DecidablePred (· ∈ J)] (E : LinearExtendedFormulation J) :
    (liftZeroPad J E).size ≤ E.size + 2 * Fintype.card n := by
  rw [LinearExtendedFormulation.size_def, LinearExtendedFormulation.size_def]
  dsimp only [liftZeroPad]
  have hcard : Fintype.card {j : n // j ∉ J} ≤ Fintype.card n := Fintype.card_subtype_le _
  omega

private lemma liftZeroPad_proj_iff {n : Type*} [Fintype n] [DecidableEq n] (J : Set n)
    [DecidablePred (· ∈ J)] (E : LinearExtendedFormulation J) (x : n → ℝ) :
    x ∈ (liftZeroPad J E).proj ↔
      (fun j : J ↦ x j.1) ∈ E.proj ∧ ∀ j ∉ J, x j = 0 := by
  let Dead := {j : n // j ∉ J}
  have hvar : (liftZeroPad J E).numVars = E.numVars := rfl
  have hineq : (liftZeroPad J E).numIneqs =
      E.numIneqs + Fintype.card Dead + Fintype.card Dead := rfl
  let eVar : Fin (liftZeroPad J E).numVars ≃ Fin E.numVars := finCongr hvar
  let eRow : Fin E.numIneqs ⊕ Dead ⊕ Dead ≃ Fin (liftZeroPad J E).numIneqs :=
    (liftZeroPadRowEquiv J E.numIneqs).trans (finCongr hineq.symm)
  have hsymm (p : Fin E.numIneqs ⊕ Dead ⊕ Dead) :
      (liftZeroPadRowEquiv J E.numIneqs).symm (Fin.cast hineq (eRow p)) = p := by
    have h1 : Fin.cast hineq (eRow p) = liftZeroPadRowEquiv J E.numIneqs p := by
      ext; simp [eRow]
    rw [h1, Equiv.symm_apply_apply]
  have hd_inl (r₀ : Fin E.numIneqs) : (liftZeroPad J E).d (eRow (.inl r₀)) = E.d r₀ := by
    change (match (liftZeroPadRowEquiv J E.numIneqs).symm (Fin.cast hineq (eRow (.inl r₀))) with
      | .inl r₁ => E.d r₁
      | .inr _ => 0) = E.d r₀
    rw [hsymm]
  have hd_dead_pos (j₀ : Dead) : (liftZeroPad J E).d (eRow (.inr (.inl j₀))) = 0 := by
    change (match (liftZeroPadRowEquiv J E.numIneqs).symm
        (Fin.cast hineq (eRow (.inr (.inl j₀)))) with
      | .inl r₁ => E.d r₁
      | .inr _ => 0) = 0
    rw [hsymm]
  have hd_dead_neg (j₀ : Dead) : (liftZeroPad J E).d (eRow (.inr (.inr j₀))) = 0 := by
    change (match (liftZeroPadRowEquiv J E.numIneqs).symm
        (Fin.cast hineq (eRow (.inr (.inr j₀)))) with
      | .inl r₁ => E.d r₁
      | .inr _ => 0) = 0
    rw [hsymm]
  have hD_sum (r : Fin (liftZeroPad J E).numIneqs) (y : Fin (liftZeroPad J E).numVars → ℝ) :
      ((liftZeroPad J E).D *ᵥ y) r =
        ∑ k : Fin E.numVars, (liftZeroPad J E).D r (eVar.symm k) * y (eVar.symm k) := by
    simp only [Matrix.mulVec, dotProduct]
    exact (Equiv.sum_comp eVar.symm fun k ↦ (liftZeroPad J E).D r k * y k).symm
  have hrow_inl (y : Fin (liftZeroPad J E).numVars → ℝ) (r₀ : Fin E.numIneqs) :
      ((liftZeroPad J E).C *ᵥ x + (liftZeroPad J E).D *ᵥ y) (eRow (.inl r₀)) =
        (E.C *ᵥ (fun j : J ↦ x j.1) + E.D *ᵥ (fun k ↦ y (eVar.symm k))) r₀ := by
    rw [Pi.add_apply, Pi.add_apply, hD_sum]
    have hC : ((liftZeroPad J E).C *ᵥ x) (eRow (.inl r₀)) =
        (E.C *ᵥ (fun j : J ↦ x j.1)) r₀ := by
      change (∑ j : n, (match (liftZeroPadRowEquiv J E.numIneqs).symm
          (Fin.cast hineq (eRow (.inl r₀))) with
          | .inl r₁ => if hj : j ∈ J then E.C r₁ ⟨j, hj⟩ else 0
          | .inr (.inl j₀) => if j = j₀.1 then 1 else 0
          | .inr (.inr j₀) => if j = j₀.1 then -1 else 0) * x j) =
        ∑ j : J, E.C r₀ j * x j.1
      rw [hsymm]
      have hsplit := (Fintype.sum_subtype_add_sum_subtype (p := fun j ↦ j ∈ J)
        (fun j ↦ (if hj : j ∈ J then E.C r₀ ⟨j, hj⟩ else 0) * x j)).symm
      have hdead : (∑ j : {j : n // ¬ j ∈ J},
          (if hj : j.1 ∈ J then E.C r₀ ⟨j.1, hj⟩ else 0) * x j.1) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [j.2]
      have hlive : (∑ j : J, (if hj : j.1 ∈ J then E.C r₀ ⟨j.1, hj⟩ else 0) * x j.1) =
          ∑ j : J, E.C r₀ j * x j.1 :=
        Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
      exact hsplit.trans ((congrArg₂ (· + ·) hlive hdead).trans (add_zero _))
    have hD : (∑ k : Fin E.numVars,
          (liftZeroPad J E).D (eRow (.inl r₀)) (eVar.symm k) * y (eVar.symm k)) =
        (E.D *ᵥ fun k ↦ y (eVar.symm k)) r₀ := by
      change (∑ k : Fin E.numVars, (match (liftZeroPadRowEquiv J E.numIneqs).symm
          (Fin.cast hineq (eRow (.inl r₀))) with
          | .inl r₁ => E.D r₁ (Fin.cast hvar (eVar.symm k))
          | .inr _ => 0) * y (eVar.symm k)) =
        ∑ k : Fin E.numVars, E.D r₀ k * y (eVar.symm k)
      rw [hsymm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk' : Fin.cast hvar (eVar.symm k) = k := Fin.ext (by simp [eVar])
      rw [hk']
    rw [hC, hD]
  have hrow_dead_pos (y : Fin (liftZeroPad J E).numVars → ℝ) (j₀ : Dead) :
      ((liftZeroPad J E).C *ᵥ x + (liftZeroPad J E).D *ᵥ y) (eRow (.inr (.inl j₀))) = x j₀.1 := by
    rw [Pi.add_apply, hD_sum]
    have hD : (∑ k : Fin E.numVars,
          (liftZeroPad J E).D (eRow (.inr (.inl j₀))) (eVar.symm k) * y (eVar.symm k)) = 0 := by
      change (∑ k : Fin E.numVars, (match (liftZeroPadRowEquiv J E.numIneqs).symm
          (Fin.cast hineq (eRow (.inr (.inl j₀)))) with
          | .inl r₁ => E.D r₁ (Fin.cast hvar (eVar.symm k))
          | .inr _ => 0) * y (eVar.symm k)) = 0
      rw [hsymm]
      simp
    rw [hD, add_zero]
    change (∑ j : n, (match (liftZeroPadRowEquiv J E.numIneqs).symm
        (Fin.cast hineq (eRow (.inr (.inl j₀)))) with
        | .inl r₁ => if hj : j ∈ J then E.C r₁ ⟨j, hj⟩ else 0
        | .inr (.inl j₁) => if j = j₁.1 then 1 else 0
        | .inr (.inr j₁) => if j = j₁.1 then -1 else 0) * x j) = x j₀.1
    rw [hsymm]
    rw [Finset.sum_eq_single j₀.1 (fun _ _ h ↦ by simp [h]) (by simp)]
    simp
  have hrow_dead_neg (y : Fin (liftZeroPad J E).numVars → ℝ) (j₀ : Dead) :
      ((liftZeroPad J E).C *ᵥ x + (liftZeroPad J E).D *ᵥ y) (eRow (.inr (.inr j₀))) =
        -x j₀.1 := by
    rw [Pi.add_apply, hD_sum]
    have hD : (∑ k : Fin E.numVars,
          (liftZeroPad J E).D (eRow (.inr (.inr j₀))) (eVar.symm k) * y (eVar.symm k)) = 0 := by
      change (∑ k : Fin E.numVars, (match (liftZeroPadRowEquiv J E.numIneqs).symm
          (Fin.cast hineq (eRow (.inr (.inr j₀)))) with
          | .inl r₁ => E.D r₁ (Fin.cast hvar (eVar.symm k))
          | .inr _ => 0) * y (eVar.symm k)) = 0
      rw [hsymm]
      simp
    rw [hD, add_zero]
    change (∑ j : n, (match (liftZeroPadRowEquiv J E.numIneqs).symm
        (Fin.cast hineq (eRow (.inr (.inr j₀)))) with
        | .inl r₁ => if hj : j ∈ J then E.C r₁ ⟨j, hj⟩ else 0
        | .inr (.inl j₁) => if j = j₁.1 then 1 else 0
        | .inr (.inr j₁) => if j = j₁.1 then -1 else 0) * x j) = -x j₀.1
    rw [hsymm]
    rw [Finset.sum_eq_single j₀.1 (fun _ _ h ↦ by simp [h]) (by simp)]
    simp
  rw [LinearExtendedFormulation.mem_proj_iff, LinearExtendedFormulation.mem_proj_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨⟨fun k ↦ y (eVar.symm k), fun r₀ ↦ ?_⟩, fun j hj ↦ ?_⟩
    · rw [← hrow_inl y r₀, ← hd_inl r₀]
      exact hy (eRow (.inl r₀))
    · have h1 : x j ≤ 0 := by
        rw [← hrow_dead_pos y ⟨j, hj⟩, ← hd_dead_pos ⟨j, hj⟩]
        exact hy (eRow (.inr (.inl ⟨j, hj⟩)))
      have h2 : -x j ≤ 0 := by
        rw [← hrow_dead_neg y ⟨j, hj⟩, ← hd_dead_neg ⟨j, hj⟩]
        exact hy (eRow (.inr (.inr ⟨j, hj⟩)))
      linarith
  · rintro ⟨⟨y, hy⟩, hzero⟩
    refine ⟨fun k ↦ y (eVar k), fun r ↦ ?_⟩
    obtain ⟨p, rfl⟩ := eRow.surjective r
    have heq : (fun k ↦ y (eVar (eVar.symm k))) = y := funext fun k ↦ by simp
    rcases p with r₀ | j₀ | j₀
    · rw [hrow_inl _ r₀, heq, hd_inl r₀]; exact hy r₀
    · rw [hrow_dead_pos _ j₀, hd_dead_pos j₀, hzero j₀.1 j₀.2]
    · rw [hrow_dead_neg _ j₀, hd_dead_neg j₀, hzero j₀.1 j₀.2, neg_zero]

private lemma zeroExtend_mem_packingPolytope_iff {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (J : Set n) [DecidablePred (· ∈ J)] (y : J → ℝ) :
    (fun j : n ↦ if hj : j ∈ J then y ⟨j, hj⟩ else 0) ∈ packingPolytope A ↔
      y ∈ packingPolytope (Matrix.of fun i (j : J) ↦ A i j.1) := by
  classical
  let A_J : Matrix m J ℝ := Matrix.of fun i (j : J) ↦ A i j.1
  let z : n → ℝ := fun j ↦ if hj : j ∈ J then y ⟨j, hj⟩ else 0
  have hmul (i : m) : (A *ᵥ z) i = (A_J *ᵥ y) i := by
    simp only [A_J, z, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hsplit := (Fintype.sum_subtype_add_sum_subtype (p := fun j ↦ j ∈ J)
      (fun j ↦ A i j * (if hj : j ∈ J then y ⟨j, hj⟩ else 0))).symm
    have hdead : (∑ j : {j : n // ¬ j ∈ J},
        A i j.1 * (if hj : j.1 ∈ J then y ⟨j.1, hj⟩ else 0)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [j.2]
    have hlive : (∑ j : J, A i j.1 * (if hj : j.1 ∈ J then y ⟨j.1, hj⟩ else 0)) =
        ∑ j : J, A i j.1 * y j :=
      Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
    exact hsplit.trans ((congrArg₂ (· + ·) hlive hdead).trans (add_zero _))
  simp only [mem_packingPolytope_iff]
  constructor
  · rintro ⟨hz0, hAz⟩
    refine ⟨fun j ↦ by simpa [z, j.2] using hz0 j.1, fun i ↦ ?_⟩
    change (A_J *ᵥ y) i ≤ 1
    rw [← hmul i]
    exact hAz i
  · rintro ⟨hy0, hAy⟩
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [z]; split_ifs with hj
      · exact hy0 ⟨j, hj⟩
      · exact le_rfl
    · change (A *ᵥ z) i ≤ 1
      rw [hmul i]
      exact hAy i

private lemma zeroExtend_mem_iteratedCGClosure {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (J : Set n) [DecidablePred (· ∈ J)] (s : ℕ) (y : J → ℝ)
    (hy : y ∈ iteratedCGClosure s (packingPolytope (Matrix.of fun i (j : J) ↦ A i j.1))) :
    (fun j : n ↦ if hj : j ∈ J then y ⟨j, hj⟩ else 0) ∈
      iteratedCGClosure s (packingPolytope A) := by
  classical
  let A_J : Matrix m J ℝ := Matrix.of fun i (j : J) ↦ A i j.1
  induction s generalizing y with
  | zero =>
    rw [iteratedCGClosure_zero] at hy ⊢
    exact (zeroExtend_mem_packingPolytope_iff A J y).mpr hy
  | succ s ih =>
    rw [iteratedCGClosure_succ'] at hy ⊢
    rcases mem_elemCGClosure_iff.mp hy with ⟨hys, hcut⟩
    refine mem_elemCGClosure_iff.mpr ⟨ih y hys, fun c β hvalid ↦ ?_⟩
    let c_J : J → ℤ := fun j ↦ c j.1
    have hdot_eq (w : J → ℝ) :
        (fun j : J ↦ (c_J j : ℝ)) ⬝ᵥ w =
          (fun j : n ↦ (c j : ℝ)) ⬝ᵥ (fun j : n ↦ if hj : j ∈ J then w ⟨j, hj⟩ else 0) := by
      simp only [dotProduct, c_J]
      symm
      have hsplit := (Fintype.sum_subtype_add_sum_subtype (p := fun j ↦ j ∈ J)
        (fun j ↦ (c j : ℝ) * (if hj : j ∈ J then w ⟨j, hj⟩ else 0))).symm
      have hdead : (∑ j : {j : n // ¬ j ∈ J},
          (c j.1 : ℝ) * (if hj : j.1 ∈ J then w ⟨j.1, hj⟩ else 0)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [j.2]
      have hlive : (∑ j : J, (c j.1 : ℝ) * (if hj : j.1 ∈ J then w ⟨j.1, hj⟩ else 0)) =
          ∑ j : J, (c j.1 : ℝ) * w j :=
        Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
      exact hsplit.trans ((congrArg₂ (· + ·) hlive hdead).trans (add_zero _))
    rw [← hdot_eq y]
    exact hcut c_J β fun w hw ↦ (hdot_eq w).symm ▸ hvalid _ (ih w hw)

private lemma restrict_mem_integerHull_of_mem_integerHull {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (J : Set n) [DecidablePred (· ∈ J)]
    {x : n → ℝ} (hx : x ∈ integerHull (packingPolytope A)) :
    (fun j : J ↦ x j.1) ∈
      integerHull (packingPolytope (Matrix.of fun i (j : J) ↦ A i j.1)) := by
  classical
  let A_J : Matrix m J ℝ := Matrix.of fun i (j : J) ↦ A i j.1
  let resLin : (n → ℝ) →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun y j ↦ y j.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have himg_sub : resLin '' (packingPolytope A ∩ intPoints n) ⊆
      packingPolytope A_J ∩ intPoints J := by
    rintro _ ⟨y, ⟨⟨hy0, hAy⟩, hyZ⟩, rfl⟩
    refine ⟨⟨fun j ↦ hy0 j.1, fun i ↦ ?_⟩, mem_intPoints_iff.mpr fun j ↦
      mem_intPoints_iff.mp hyZ j.1⟩
    change (A_J *ᵥ resLin y) i ≤ 1
    have hle : (A_J *ᵥ resLin y) i ≤ (A *ᵥ y) i := by
      simp only [A_J, resLin, Matrix.mulVec, dotProduct, Matrix.of_apply, LinearMap.coe_mk,
        AddHom.coe_mk]
      have hsplit := (Fintype.sum_subtype_add_sum_subtype (p := fun j ↦ j ∈ J)
        (fun j ↦ A i j * y j)).symm
      rw [hsplit]
      exact le_add_of_nonneg_right
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j.1) (hy0 j.1))
    exact hle.trans (hAy i)
  have himg_hull : resLin x ∈ resLin '' integerHull (packingPolytope A) :=
    Set.mem_image_of_mem resLin hx
  rw [integerHull_def, resLin.image_convexHull] at himg_hull
  exact convexHull_mono himg_sub himg_hull

private lemma packingPolytope_restrict_subset_Icc {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hP : packingPolytope A ⊆ Set.Icc 0 1) (J : Set n)
    [DecidablePred (· ∈ J)] :
    packingPolytope (Matrix.of fun i (j : J) ↦ A i j.1) ⊆ Set.Icc 0 1 := by
  intro y hy
  have hz := hP ((zeroExtend_mem_packingPolytope_iff A J y).mpr hy)
  exact ⟨fun j ↦ by simpa [j.2] using hz.1 j.1, fun j ↦ by simpa [j.2] using hz.2 j.1⟩

private lemma ef_integerHull_packingPolytope_of_card_one {m n : Type*} [Finite m] [Fintype n]
    (hN1 : Fintype.card n = 1) (A : Matrix m n ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    ∃ E : LinearExtendedFormulation n,
      E.proj = integerHull (packingPolytope A) ∧ E.size = 2 := by
  let _ := Fintype.ofFinite m
  let en : Fin 1 ≃ n := (Fintype.equivFinOfCardEq hN1).symm
  let A1 : Matrix m (Fin 1) ℝ := Matrix.of fun i k ↦ A i (en k)
  obtain ⟨E1, hE1_proj, _, _, hE1_size⟩ :=
    ef_integerHull_packingPolytope_finOne A1 fun i k ↦ hA i (en k)
  let E : LinearExtendedFormulation n :=
    { numVars := E1.numVars
      numIneqs := E1.numIneqs
      C := Matrix.of fun r j ↦ E1.C r (en.symm j)
      D := E1.D
      d := E1.d }
  let toFin : (n → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun y k ↦ y (en k)
      invFun := fun z j ↦ z (en.symm j)
      left_inv := fun y ↦ funext fun j ↦ by simp
      right_inv := fun z ↦ funext fun k ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmem_P (y : n → ℝ) : y ∈ packingPolytope A ↔ toFin y ∈ packingPolytope A1 := by
    simp only [mem_packingPolytope_iff, toFin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    refine and_congr ⟨fun h k ↦ h _, fun h j ↦ by simpa using h (en.symm j)⟩ ?_
    have hrow (i : m) : (A1 *ᵥ fun k ↦ y (en k)) i = (A *ᵥ y) i := by
      simp only [A1, Matrix.mulVec, dotProduct, Matrix.of_apply]
      exact Equiv.sum_comp en fun k ↦ A i k * y k
    constructor
    · intro h i; change (A1 *ᵥ _) i ≤ 1; rw [hrow i]; exact h i
    · intro h i; change (A *ᵥ y) i ≤ 1; rw [← hrow i]; exact h i
  have hmem_int (y : n → ℝ) : y ∈ intPoints n ↔ toFin y ∈ intPoints (Fin 1) := by
    simp only [mem_intPoints_iff, toFin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun h k ↦ h _, fun h j ↦ by simpa using h (en.symm j)⟩
  have himg : toFin '' (packingPolytope A ∩ intPoints n) =
      packingPolytope A1 ∩ intPoints (Fin 1) := by
    ext z
    constructor
    · rintro ⟨y, ⟨hyP, hyZ⟩, rfl⟩; exact ⟨(hmem_P y).mp hyP, (hmem_int y).mp hyZ⟩
    · rintro ⟨hzP, hzZ⟩
      refine ⟨toFin.symm z, ⟨(hmem_P _).mpr (by simpa using hzP),
        (hmem_int _).mpr (by simpa using hzZ)⟩, toFin.apply_symm_apply z⟩
  have himg_hull : toFin '' integerHull (packingPolytope A) = integerHull (packingPolytope A1) := by
    rw [integerHull_def, integerHull_def, ← himg]
    exact toFin.toLinearMap.image_convexHull (packingPolytope A ∩ intPoints n)
  have hE_proj : E.proj = integerHull (packingPolytope A) := by
    ext x
    have hproj1 : x ∈ E.proj ↔ toFin x ∈ E1.proj := by
      simp only [LinearExtendedFormulation.mem_proj_iff, E, toFin, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk]
      refine exists_congr fun y ↦ forall_congr' fun r ↦ ?_
      have hmul : ((Matrix.of fun r' j ↦ E1.C r' (en.symm j)) *ᵥ x) r =
          (E1.C *ᵥ fun k ↦ x (en k)) r := by
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
        rw [← Equiv.sum_comp en fun j ↦ E1.C r (en.symm j) * x j]
        exact Finset.sum_congr rfl fun k _ ↦ by simp
      rw [Pi.add_apply, Pi.add_apply, hmul]
    rw [hproj1, hE1_proj, ← himg_hull]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ (toFin.injective hyx) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  exact ⟨E, hE_proj, by simpa [LinearExtendedFormulation.size_def, E] using hE1_size⟩

end ColumnRestriction

/-! ### Exponent estimates and fixed-rank Chvátal–Gomory approximation -/

section MainTheorem1

private lemma main_thm1_tau_pos {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2) (t : ℕ) :
    0 < (1 / 2 : ℝ) * ε ^ (t + 1) * (1 - ε) ^ (2 * (t + 1) - 1) := by
  have h1e : 0 < 1 - ε := by linarith
  positivity

private lemma main_thm1_exponent_bound {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2)
    {t : ℕ} (ht : 1 ≤ t) :
    let τ : ℝ := (1 / 2 : ℝ) * ε ^ (t + 1) * (1 - ε) ^ (2 * (t + 1) - 1)
    let r : ℕ := ⌈1 / τ * Real.log (1 + 1 / ε)⌉₊
    1 ≤ r ∧ (5 + (r : ℝ) + (⌊(r : ℝ) / τ⌋₊ : ℝ)) ≤ (1 / ε) ^ (16 * t) := by
  dsimp only
  let τ : ℝ := (1 / 2 : ℝ) * ε ^ (t + 1) * (1 - ε) ^ (2 * (t + 1) - 1)
  let r : ℕ := ⌈1 / τ * Real.log (1 + 1 / ε)⌉₊
  have hτ_pos : 0 < τ := main_thm1_tau_pos hε hε_lt t
  let u : ℝ := 1 / ε
  have hu2 : 2 < u := by dsimp [u]; rw [lt_div_iff₀ hε]; linarith
  have hu1 : 1 ≤ u := by linarith
  have hu_pos : 0 < u := by positivity
  have hlog_pos : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
  have hr_pos : 1 ≤ r := by
    have hprod : 0 < 1 / τ * Real.log (1 + u) := mul_pos (one_div_pos.mpr hτ_pos) hlog_pos
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hprod).ne'
  have h1e_pos : 0 < 1 - ε := by linarith
  have hinv_1e : (1 - ε)⁻¹ ≤ u := by
    rw [inv_le_comm₀ h1e_pos hu_pos]
    dsimp [u]
    rw [inv_div, div_one]
    linarith
  have hhex : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
  have hτ_inv_le : τ⁻¹ ≤ u ^ (3 * t + 3) := by
    have hτ_eq : τ⁻¹ = 2 * u ^ (t + 1) * ((1 - ε)⁻¹) ^ (2 * t + 1) := by
      dsimp only [τ, u]
      rw [hhex, mul_inv, mul_inv, inv_div, div_one, ← inv_pow, ← inv_pow, one_div]
    rw [hτ_eq]
    have h2u : (2 : ℝ) ≤ u := hu2.le
    have hpow_1e : ((1 - ε)⁻¹) ^ (2 * t + 1) ≤ u ^ (2 * t + 1) :=
      pow_le_pow_left₀ (inv_nonneg.mpr h1e_pos.le) hinv_1e _
    calc
      2 * u ^ (t + 1) * ((1 - ε)⁻¹) ^ (2 * t + 1)
        ≤ u * u ^ (t + 1) * u ^ (2 * t + 1) := by
          gcongr
      _ = u ^ (3 * t + 3) := by
          rw [← pow_succ', ← pow_add]
          congr 1
          omega
  have hlog_le : Real.log (1 + u) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u)]
  have hr_lt : (r : ℝ) < 1 / τ * Real.log (1 + u) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (one_div_nonneg.mpr hτ_pos.le) hlog_pos.le)
  have hr_le : (r : ℝ) ≤ u ^ (3 * t + 5) := by
    have h1_le_pow : 1 ≤ u ^ (3 * t + 4) := one_le_pow₀ hu1
    have hprod_le : 1 / τ * Real.log (1 + u) ≤ u ^ (3 * t + 4) := by
      rw [one_div]
      calc
        τ⁻¹ * Real.log (1 + u) ≤ u ^ (3 * t + 3) * u := by gcongr
        _ = u ^ (3 * t + 4) := by rw [← pow_succ]
    have h2pow : 2 * u ^ (3 * t + 4) ≤ u * u ^ (3 * t + 4) := by gcongr
    calc
      (r : ℝ) ≤ 1 / τ * Real.log (1 + u) + 1 := hr_lt.le
      _ ≤ u ^ (3 * t + 4) + u ^ (3 * t + 4) := add_le_add hprod_le h1_le_pow
      _ = 2 * u ^ (3 * t + 4) := (two_mul _).symm
      _ ≤ u * u ^ (3 * t + 4) := h2pow
      _ = u ^ (3 * t + 5) := by rw [← pow_succ']
  have hfl_le : (⌊(r : ℝ) / τ⌋₊ : ℝ) ≤ u ^ (6 * t + 8) := by
    have hfl1 : (⌊(r : ℝ) / τ⌋₊ : ℝ) ≤ (r : ℝ) / τ := Nat.floor_le (by positivity)
    rw [div_eq_mul_inv] at hfl1
    calc
      (⌊(r : ℝ) / τ⌋₊ : ℝ) ≤ (r : ℝ) * τ⁻¹ := hfl1
      _ ≤ u ^ (3 * t + 5) * u ^ (3 * t + 3) := by gcongr
      _ = u ^ (6 * t + 8) := by
          rw [← pow_add]
          congr 1
          omega
  have h5_le : (5 : ℝ) ≤ u ^ (6 * t + 8) := by
    have h58 : (5 : ℝ) ≤ 2 ^ 3 := by norm_num
    have h23 : (2 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu2.le 3
    have h3_le : u ^ 3 ≤ u ^ (6 * t + 8) := pow_le_pow_right₀ hu1 (by omega)
    exact h58.trans (h23.trans h3_le)
  have hr_le2 : (r : ℝ) ≤ u ^ (6 * t + 8) :=
    hr_le.trans (pow_le_pow_right₀ hu1 (by omega))
  have h3_le : (3 : ℝ) ≤ u ^ 2 := by
    have h34 : (3 : ℝ) ≤ 2 ^ 2 := by norm_num
    exact h34.trans (pow_le_pow_left₀ (by norm_num) hu2.le 2)
  have hsum_le : 5 + (r : ℝ) + (⌊(r : ℝ) / τ⌋₊ : ℝ) ≤ u ^ (16 * t) := by
    calc
      5 + (r : ℝ) + (⌊(r : ℝ) / τ⌋₊ : ℝ)
        ≤ u ^ (6 * t + 8) + u ^ (6 * t + 8) + u ^ (6 * t + 8) :=
          add_le_add (add_le_add h5_le hr_le2) hfl_le
      _ = 3 * u ^ (6 * t + 8) := by ring
      _ ≤ u ^ 2 * u ^ (6 * t + 8) := by gcongr
      _ = u ^ (6 * t + 10) := by
          rw [← pow_add]
          congr 1
          omega
      _ ≤ u ^ (16 * t) := pow_le_pow_right₀ hu1 (by omega)
  exact ⟨hr_pos, hsum_le⟩

private lemma exists_polyhedral_cgClosure_approx_ef_of_two_le_cols {m n : Type*} [Fintype m]
    [Fintype n] {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hP : packingPolytope A ⊆ Set.Icc 0 1)
    (hN2 : 2 ≤ Fintype.card n) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2)
    {t : ℕ} (ht : 1 ≤ t) :
    ∃ E : LinearExtendedFormulation n,
      (E.size : ℝ) ≤
        ((Fintype.card n : ℝ) * (Fintype.card m : ℝ)) ^ ((1 / ε) ^ (16 * t)) ∧
      Convex ℝ E.proj ∧
      E.proj ⊆ packingPolytope A ∧
      integerHull (packingPolytope A) ⊆ E.proj ∧
      E.proj ⊆ (1 + ε) ^ t • iteratedCGClosure t (packingPolytope A) := by
  classical
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty m := nonempty_row_of_packingPolytope_subset_Icc hP
  have hM1 : 1 ≤ Fintype.card m := Fintype.card_pos
  let J : Set n := {j : n | ∀ i : m, A i j ≤ 1}
  let A_J : Matrix m J ℝ := Matrix.of fun i (j : J) ↦ A i j.1
  have hA_J_nonneg : ∀ i (j : J), 0 ≤ A_J i j := fun i j ↦ hA i j.1
  have hA_J_le_one : ∀ i (j : J), A_J i j ≤ 1 := fun i j ↦ j.2 i
  have hP_J : packingPolytope A_J ⊆ Set.Icc 0 1 := packingPolytope_restrict_subset_Icc hP J
  let τ : ℝ := (1 / 2 : ℝ) * ε ^ (t + 1) * (1 - ε) ^ (2 * (t + 1) - 1)
  have hτ_pos : 0 < τ := main_thm1_tau_pos hε hε_lt t
  let r : ℕ := ⌈1 / τ * Real.log (1 + 1 / ε)⌉₊
  obtain ⟨hr_pos, hexp_bound⟩ := main_thm1_exponent_bound hε hε_lt ht
  obtain ⟨E_nbh, hnbh_nonneg, _, hnbh_down, hnbh_hull, hnbh_exact, _, hnbh_size⟩ :=
    exists_r_neighborhood_exact_ef hA_J_nonneg hP_J hτ_pos r
  let em : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let A_row : Matrix (Fin (Fintype.card m)) J ℝ := Matrix.of fun i j ↦ A_J (em.symm i) j
  let E_A : LinearExtendedFormulation J :=
    LinearExtendedFormulation.ofHalfspaces (Fintype.card m) A_row 1
  let E_J : LinearExtendedFormulation J := E_A.inter E_nbh
  have hEA_proj : E_A.proj = {y : J → ℝ | A_J *ᵥ y ≤ 1} := by
    rw [LinearExtendedFormulation.ofHalfspaces_proj]
    ext y
    rw [Matrix.mem_halfspacePolyhedron_iff, Set.mem_ofPred_eq]
    constructor
    · intro h i
      simpa [A_row, Matrix.mulVec, dotProduct] using h (em i)
    · intro h i'
      simpa [A_row, Matrix.mulVec, dotProduct] using h (em.symm i')
  have hEJ_proj : E_J.proj = packingPolytope A_J ∩ E_nbh.proj := by
    rw [LinearExtendedFormulation.inter_proj, hEA_proj]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_packingPolytope_iff]
    exact ⟨fun ⟨hAy, hy⟩ ↦ ⟨⟨hnbh_nonneg hy, hAy⟩, hy⟩, fun ⟨⟨_, hAy⟩, hy⟩ ↦ ⟨hAy, hy⟩⟩
  have hEJ_nonneg : E_J.proj ⊆ {y | 0 ≤ y} := hEJ_proj ▸ Set.inter_subset_right.trans hnbh_nonneg
  have hEJ_exact : IsNeighborhoodExact A_J τ r E_J.proj :=
    hnbh_exact.subset (hEJ_proj ▸ Set.inter_subset_right)
  have hEJ_approx : ∀ d : ℕ, d ≤ t →
      E_J.proj ⊆ (1 + ε) ^ d • iteratedCGClosure d (packingPolytope A_J) := by
    intro d hd
    induction d with
    | zero =>
      rw [pow_zero, one_smul, iteratedCGClosure_zero, hEJ_proj]
      exact Set.inter_subset_left
    | succ d ih =>
      refine subset_smul_iteratedCGClosure_of_small_rhs hA_J_nonneg hε (by omega : 1 ≤ d + 1)
        (ih (by omega)) fun c δ hc hvalid hsmall y hy ↦ ?_
      by_cases hc0 : c = 0
      · have h0_mem : (0 : J → ℝ) ∈ iteratedCGClosure (d + 1) (packingPolytope A_J) :=
          integerHull_subset_iteratedCGClosure (d + 1) (convex_packingPolytope A_J)
            (inter_intPoints_subset_integerHull _
              ⟨zero_mem_packingPolytope A_J, zero_mem_intPoints⟩)
        have hfl0 : (0 : ℝ) ≤ (⌊δ⌋ : ℝ) := by simpa [hc0] using hvalid 0 h0_mem
        have hdot0 : (fun j ↦ (c j : ℝ)) ⬝ᵥ y = 0 := by simp [hc0, dotProduct]
        rw [hdot0]
        exact mul_nonneg (pow_nonneg (by linarith) _) hfl0
      · have hfl_ge1 : 1 ≤ ⌊δ⌋ := by
          simpa using nonzero_cut_floor_pos hA_J_le_one (d + 1) hc hc0 hvalid
        have hfl_lt_inv : (⌊δ⌋ : ℝ) < 1 / ε := hsmall
        have hβ_lt : (⌊δ⌋ : ℝ) < (⌊δ⌋ : ℝ) + 1 := lt_add_one _
        obtain ⟨p, hp_cov_d⟩ :=
          exists_row_prob_of_elementary_cg_cut hA_J_nonneg hA_J_le_one (t := d + 2)
            (by omega) hc hfl_ge1 hε hfl_lt_inv hβ_lt (by simpa using hvalid) hτ_pos.le
        have hp_cov : ∀ j : J, c j ≠ 0 →
            τ ≤ ∑ i : m, Set.indicator {i : m | j ∈ rowNeighborhood A_J τ i} p.weights i := by
          intro j hcj
          have h1e_pos : 0 < 1 - ε := by linarith
          have h1e_le : 1 - ε ≤ 1 := by linarith
          have hε_le : ε ≤ 1 := by linarith
          have hpow1 : ε ^ (t + 1) ≤ ε ^ (d + 2) :=
            pow_le_pow_of_le_one hε.le hε_le (by omega)
          have hpow2 : (1 - ε) ^ (2 * (t + 1) - 1) ≤ (1 - ε) ^ (2 * (d + 2) - 1) :=
            pow_le_pow_of_le_one h1e_pos.le h1e_le (by omega)
          have h2tau : 2 * τ ≤ ε ^ (d + 2) * (1 - ε) ^ (2 * (d + 2) - 1) := by
            dsimp only [τ]
            calc
              2 * (1 / 2 * ε ^ (t + 1) * (1 - ε) ^ (2 * (t + 1) - 1))
                = ε ^ (t + 1) * (1 - ε) ^ (2 * (t + 1) - 1) := by ring
              _ ≤ ε ^ (d + 2) * (1 - ε) ^ (2 * (d + 2) - 1) :=
                  mul_le_mul hpow1 hpow2 (pow_nonneg h1e_pos.le _) (pow_nonneg hε.le _)
          linarith [hp_cov_d j hcj]
        have hvalid_hull : ∀ w ∈ integerHull (packingPolytope A_J),
            (fun j ↦ (c j : ℝ)) ⬝ᵥ w ≤ (⌊δ⌋ : ℝ) := fun w hw ↦
          hvalid w (integerHull_subset_iteratedCGClosure (d + 1) (convex_packingPolytope A_J) hw)
        have hcut := valid_approx_cut_of_row_distribution hτ_pos hε hEJ_nonneg hc hvalid_hull
          p hp_cov hEJ_exact y hy
        have hfl0 : (0 : ℝ) ≤ (⌊δ⌋ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ ⌊δ⌋)
        have h1e_le_pow : 1 + ε ≤ (1 + ε) ^ (d + 1) :=
          le_self_pow₀ (by linarith) (by omega)
        calc
          (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤ (1 + ε) * (⌊δ⌋ : ℝ) := hcut
          _ ≤ (1 + ε) ^ (d + 1) * (⌊δ⌋ : ℝ) :=
              mul_le_mul_of_nonneg_right h1e_le_pow hfl0
  let E : LinearExtendedFormulation n := liftZeroPad J E_J
  have hE_proj_sub_P : E.proj ⊆ packingPolytope A := by
    intro x hx
    rw [liftZeroPad_proj_iff] at hx
    have hz_eq : (fun j : n ↦ if hj : j ∈ J then x j else 0) = x := by
      ext j; by_cases hj : j ∈ J
      · simp [hj]
      · simp [hj, hx.2 j hj]
    have hxJ_P : (fun j : J ↦ x j.1) ∈ packingPolytope A_J := (hEJ_proj ▸ hx.1).1
    rw [← hz_eq]
    exact (zeroExtend_mem_packingPolytope_iff A J fun j : J ↦ x j.1).mpr hxJ_P
  have hE_hull_sub : integerHull (packingPolytope A) ⊆ E.proj := by
    intro x hx
    rw [liftZeroPad_proj_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [hEJ_proj]
      have hx_res := restrict_mem_integerHull_of_mem_integerHull hA J hx
      exact ⟨integerHull_subset_of_convex (convex_packingPolytope A_J) hx_res, hnbh_hull hx_res⟩
    · have hnot : ¬ ∀ i : m, A i j ≤ 1 := fun hm ↦ hj hm
      push Not at hnot
      obtain ⟨i, hij⟩ := hnot
      exact apply_eq_zero_of_mem_integerHull_packingPolytope_of_one_lt (hA i) hij hx
  have hE_approx : E.proj ⊆ (1 + ε) ^ t • iteratedCGClosure t (packingPolytope A) := by
    intro x hx
    rw [liftZeroPad_proj_iff] at hx
    obtain ⟨y, hy_cg, hy_eq⟩ := hEJ_approx t le_rfl hx.1
    let z : n → ℝ := fun j ↦ if hj : j ∈ J then y ⟨j, hj⟩ else 0
    have hz_cg : z ∈ iteratedCGClosure t (packingPolytope A) :=
      zeroExtend_mem_iteratedCGClosure A J t y hy_cg
    have hsmul : (1 + ε) ^ t • z = x := by
      ext j
      by_cases hj : j ∈ J
      · simp only [z, Pi.smul_apply, smul_eq_mul, hj, ↓reduceDIte]
        exact congrFun hy_eq ⟨j, hj⟩
      · simp [z, hj, hx.2 j hj]
    exact ⟨z, hz_cg, hsmul⟩
  have hE_size : (E.size : ℝ) ≤
      ((Fintype.card n : ℝ) * (Fintype.card m : ℝ)) ^ ((1 / ε) ^ (16 * t)) := by
    let M : ℕ := Fintype.card m
    let N : ℕ := Fintype.card n
    let k : ℕ := ⌊(r : ℝ) / τ⌋₊
    have hJ_le : Fintype.card J ≤ N := Fintype.card_subtype_le _
    have hEJ_size_nat : E_J.size ≤ M + 11 * M ^ r * N ^ (1 + k) := by
      rw [LinearExtendedFormulation.inter_size, LinearExtendedFormulation.ofHalfspaces_size]
      have hJk : (Fintype.card J) ^ (1 + k) ≤ N ^ (1 + k) := Nat.pow_le_pow_left hJ_le _
      have hmul_le : 11 * M ^ r * (Fintype.card J) ^ (1 + k) ≤ 11 * M ^ r * N ^ (1 + k) :=
        Nat.mul_le_mul_left _ hJk
      exact Nat.add_le_add_left (hnbh_size.trans hmul_le) M
    have hE_size_nat : E.size ≤ 2 * N + M + 11 * M ^ r * N ^ (1 + k) := by
      have h1 : E.size ≤ E_J.size + 2 * N := liftZeroPad_size_le J E_J
      omega
    have hMr1 : 1 ≤ M ^ r := Nat.one_le_pow r M hM1
    have hNk1 : 1 ≤ N ^ (1 + k) := Nat.one_le_pow (1 + k) N (by omega)
    have hM_le_Mr : M ≤ M ^ r := by
      dsimp only [M, r]
      exact Nat.le_self_pow (Nat.ne_of_gt hr_pos) _
    have hN_le_Nk : N ≤ N ^ (1 + k) := by
      dsimp only [N]
      exact Nat.le_self_pow (by omega) _
    have hM_prod : M ≤ M ^ r * N ^ (1 + k) :=
      hM_le_Mr.trans (by simpa using Nat.mul_le_mul_left (M ^ r) hNk1)
    have hN_prod : N ≤ M ^ r * N ^ (1 + k) :=
      hN_le_Nk.trans (by simpa using Nat.mul_le_mul_right (N ^ (1 + k)) hMr1)
    have hE_size_14 : E.size ≤ 14 * M ^ r * N ^ (1 + k) := by
      calc
        E.size ≤ 2 * N + M + 11 * M ^ r * N ^ (1 + k) := hE_size_nat
        _ ≤ 2 * (M ^ r * N ^ (1 + k)) + (M ^ r * N ^ (1 + k)) + 11 * M ^ r * N ^ (1 + k) := by
            omega
        _ = 14 * M ^ r * N ^ (1 + k) := by ring
    have hNM2 : 2 ≤ N * M := by nlinarith
    have h14_le : 14 ≤ (N * M) ^ 4 := by
      have h24 : 2 ^ 4 ≤ (N * M) ^ 4 := Nat.pow_le_pow_left hNM2 4
      omega
    have hMr_le : M ^ r ≤ (N * M) ^ r := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left M (by omega)) r
    have hNk_le : N ^ (1 + k) ≤ (N * M) ^ (1 + k) :=
      Nat.pow_le_pow_left (Nat.le_mul_of_pos_right N hM1) (1 + k)
    have hE_pow_nat : E.size ≤ (N * M) ^ (5 + r + k) := by
      calc
        E.size ≤ 14 * M ^ r * N ^ (1 + k) := hE_size_14
        _ ≤ (N * M) ^ 4 * (N * M) ^ r * (N * M) ^ (1 + k) := by gcongr
        _ = (N * M) ^ (5 + r + k) := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
    have hE_pow_real : (E.size : ℝ) ≤ ((N : ℝ) * (M : ℝ)) ^ ((5 + r + k : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hE_pow_nat
    have hNM_ge1 : (1 : ℝ) ≤ (N : ℝ) * (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ N * M)
    have hexp_cast : ((5 + r + k : ℕ) : ℝ) ≤ (1 / ε) ^ (16 * t) := by
      dsimp only [k]
      push_cast
      exact hexp_bound
    exact hE_pow_real.trans (Real.rpow_le_rpow_of_exponent_le hNM_ge1 hexp_cast)
  exact ⟨E, hE_size, E.convex_proj, hE_proj_sub_P, hE_hull_sub, hE_approx⟩

/-- **Fixed-rank polyhedral Chvátal–Gomory approximation (`n = 0` or `2 ≤ n * m`).** For every
packing polytope `packingPolytope A ⊆ [0, 1]^n` (`A : Matrix m n ℝ`, `A ≥ 0`) with `n = 0` or
`2 ≤ n * m`, `0 < ε < 1 / 2`, and `1 ≤ t`, there exists a linear extended formulation `E` of size
at most `(n * m) ^ ((1 / ε) ^ (16 * t))` whose projection `E.proj` is a convex relaxation of
`integerHull (packingPolytope A)` inside `packingPolytope A` giving a `(1 + ε)^t`-approximation
of `iteratedCGClosure t (packingPolytope A)`. -/
theorem exists_polyhedral_cgClosure_approx_ef_of_two_le_mul {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hP : packingPolytope A ⊆ Set.Icc 0 1)
    (hmn : Fintype.card n = 0 ∨ 2 ≤ Fintype.card n * Fintype.card m)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2) {t : ℕ} (ht : 1 ≤ t) :
    ∃ E : LinearExtendedFormulation n,
      (E.size : ℝ) ≤
        ((Fintype.card n : ℝ) * (Fintype.card m : ℝ)) ^ ((1 / ε) ^ (16 * t)) ∧
      Convex ℝ E.proj ∧
      E.proj ⊆ packingPolytope A ∧
      integerHull (packingPolytope A) ⊆ E.proj ∧
      E.proj ⊆ (1 + ε) ^ t • iteratedCGClosure t (packingPolytope A) := by
  by_cases hN0 : Fintype.card n = 0
  · obtain ⟨E, hproj, _, _, hsize⟩ := ef_integerHull_packingPolytope_of_card_zero hN0 A
    have hpow_ge1 : (1 : ℝ) ≤ (1 + ε) ^ t := one_le_pow₀ (by linarith)
    have hpow_pos : 0 < (1 + ε) ^ t := pow_pos (by linarith) t
    have hP_nonneg : packingPolytope A ⊆ {x | 0 ≤ x} := fun _ hx ↦ hx.1
    have hP_down : IsDownwardMonotone (packingPolytope A) := isDownwardMonotone_packingPolytope hA
    refine ⟨E, ?_, E.convex_proj,
      hproj ▸ integerHull_subset_of_convex (convex_packingPolytope A),
      hproj ▸ Set.Subset.rfl, fun x hx ↦ ?_⟩
    · rw [hsize, hN0]
      simp only [Nat.cast_zero, zero_mul]
      exact Real.rpow_nonneg le_rfl _
    rw [hproj] at hx
    have hxt := integerHull_subset_iteratedCGClosure t (convex_packingPolytope A) hx
    have hxt0 := (iteratedCGClosure_subset hxt).1
    have hdown := isDownwardMonotone_iteratedCGClosure hP_nonneg hP_down t
    have hscaled : ((1 + ε) ^ t)⁻¹ • x ∈ iteratedCGClosure t (packingPolytope A) :=
      hdown hxt (fun j ↦ mul_nonneg (inv_nonneg.mpr hpow_pos.le) (hxt0 j))
        fun j ↦ (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hpow_ge1) (hxt0 j)).trans_eq
          (one_mul _)
    exact ⟨((1 + ε) ^ t)⁻¹ • x, hscaled, smul_inv_smul₀ hpow_pos.ne' x⟩
  · by_cases hN1 : Fintype.card n = 1
    · have hM2 : 2 ≤ Fintype.card m := by
        rcases hmn with h0 | h2
        · exact False.elim (hN0 h0)
        · rw [hN1, one_mul] at h2
          exact h2
      obtain ⟨E, hproj, hsize⟩ := ef_integerHull_packingPolytope_of_card_one hN1 A hA
      have hpow_ge1 : (1 : ℝ) ≤ (1 + ε) ^ t := one_le_pow₀ (by linarith)
      have hpow_pos : 0 < (1 + ε) ^ t := pow_pos (by linarith) t
      have hP_nonneg : packingPolytope A ⊆ {x | 0 ≤ x} := fun _ hx ↦ hx.1
      have hP_down : IsDownwardMonotone (packingPolytope A) := isDownwardMonotone_packingPolytope hA
      have h1_le_exp : (1 : ℝ) ≤ (1 / ε) ^ (16 * t) := by
        have h1ε : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
        exact one_le_pow₀ h1ε
      have hE_size : (E.size : ℝ) ≤
          ((Fintype.card n : ℝ) * (Fintype.card m : ℝ)) ^ ((1 / ε) ^ (16 * t)) := by
        have hM_real : (2 : ℝ) ≤ (Fintype.card m : ℝ) := by exact_mod_cast hM2
        have h1m : (1 : ℝ) ≤ (Fintype.card m : ℝ) := by linarith
        have hr1 : ((Fintype.card m : ℝ) ^ (1 : ℝ)) ≤
            (Fintype.card m : ℝ) ^ ((1 / ε) ^ (16 * t)) :=
          Real.rpow_le_rpow_of_exponent_le h1m h1_le_exp
        rw [Real.rpow_one] at hr1
        rw [hsize, hN1]
        simpa using hM_real.trans hr1
      refine ⟨E, hE_size, E.convex_proj,
        hproj ▸ integerHull_subset_of_convex (convex_packingPolytope A),
        hproj ▸ Set.Subset.rfl, fun x hx ↦ ?_⟩
      rw [hproj] at hx
      have hxt := integerHull_subset_iteratedCGClosure t (convex_packingPolytope A) hx
      have hxt0 := (iteratedCGClosure_subset hxt).1
      have hdown := isDownwardMonotone_iteratedCGClosure hP_nonneg hP_down t
      have hscaled : ((1 + ε) ^ t)⁻¹ • x ∈ iteratedCGClosure t (packingPolytope A) :=
        hdown hxt (fun j ↦ mul_nonneg (inv_nonneg.mpr hpow_pos.le) (hxt0 j))
          fun j ↦ (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hpow_ge1) (hxt0 j)).trans_eq
            (one_mul _)
      exact ⟨((1 + ε) ^ t)⁻¹ • x, hscaled, smul_inv_smul₀ hpow_pos.ne' x⟩
    · exact exists_polyhedral_cgClosure_approx_ef_of_two_le_cols hA hP (by omega) hε hε_lt ht

/-- **Fixed-rank polyhedral Chvátal–Gomory approximation (unconditional across all dimensions).**
For every packing polytope `packingPolytope A ⊆ [0, 1]^n` (`A : Matrix m n ℝ`, `A ≥ 0`),
`0 < ε < 1 / 2`, and `1 ≤ t`, there exists a linear extended formulation `E` of size at most
`max 2 ((n * m) ^ ((1 / ε) ^ (16 * t)))` whose projection `E.proj` is a convex relaxation of
`integerHull (packingPolytope A)` inside `packingPolytope A` giving a `(1 + ε)^t`-approximation
of `iteratedCGClosure t (packingPolytope A)`. -/
theorem exists_polyhedral_cgClosure_approx_ef {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hP : packingPolytope A ⊆ Set.Icc 0 1)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2) {t : ℕ} (ht : 1 ≤ t) :
    ∃ E : LinearExtendedFormulation n,
      (E.size : ℝ) ≤
        max 2 (((Fintype.card n : ℝ) * (Fintype.card m : ℝ)) ^ ((1 / ε) ^ (16 * t))) ∧
      Convex ℝ E.proj ∧
      E.proj ⊆ packingPolytope A ∧
      integerHull (packingPolytope A) ⊆ E.proj ∧
      E.proj ⊆ (1 + ε) ^ t • iteratedCGClosure t (packingPolytope A) := by
  by_cases hcond : Fintype.card n = 0 ∨ 2 ≤ Fintype.card n * Fintype.card m
  · obtain ⟨E, hsize, hconv, hsubP, hhull, happrox⟩ :=
      exists_polyhedral_cgClosure_approx_ef_of_two_le_mul hA hP hcond hε hε_lt ht
    exact ⟨E, hsize.trans (le_max_right _ _), hconv, hsubP, hhull, happrox⟩
  · push Not at hcond
    have : Nonempty n := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hcond.1)
    have : Nonempty m := nonempty_row_of_packingPolytope_subset_Icc hP
    have hM1 : 1 ≤ Fintype.card m := Fintype.card_pos
    have hN1 : Fintype.card n = 1 := by
      by_contra hne1
      have hN2 : 2 ≤ Fintype.card n := by omega
      have hnm2 : 2 ≤ Fintype.card n * Fintype.card m := by nlinarith
      exact hcond.2.not_ge hnm2
    obtain ⟨E, hproj, hsize⟩ := ef_integerHull_packingPolytope_of_card_one hN1 A hA
    have hpow_ge1 : (1 : ℝ) ≤ (1 + ε) ^ t := one_le_pow₀ (by linarith)
    have hpow_pos : 0 < (1 + ε) ^ t := pow_pos (by linarith) t
    have hP_nonneg : packingPolytope A ⊆ {x | 0 ≤ x} := fun _ hx ↦ hx.1
    have hP_down : IsDownwardMonotone (packingPolytope A) := isDownwardMonotone_packingPolytope hA
    refine ⟨E, (by norm_num [hsize] : (E.size : ℝ) ≤ 2).trans (le_max_left _ _),
      E.convex_proj, hproj ▸ integerHull_subset_of_convex (convex_packingPolytope A),
      hproj ▸ Set.Subset.rfl, fun x hx ↦ ?_⟩
    rw [hproj] at hx
    have hxt := integerHull_subset_iteratedCGClosure t (convex_packingPolytope A) hx
    have hxt0 := (iteratedCGClosure_subset hxt).1
    have hdown := isDownwardMonotone_iteratedCGClosure hP_nonneg hP_down t
    have hscaled : ((1 + ε) ^ t)⁻¹ • x ∈ iteratedCGClosure t (packingPolytope A) :=
      hdown hxt (fun j ↦ mul_nonneg (inv_nonneg.mpr hpow_pos.le) (hxt0 j))
        fun j ↦ (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hpow_ge1) (hxt0 j)).trans_eq
          (one_mul _)
    exact ⟨((1 + ε) ^ t)⁻¹ • x, hscaled, smul_inv_smul₀ hpow_pos.ne' x⟩

/-- **Boundary refutation of literal `(n * m) ^ p` size at `m = n = 1`.** On
`P = {x : Fin 1 → ℝ | 0 ≤ x ∧ 1 *ᵥ x ≤ 1} = [0, 1]`, for every `0 < ε`, `t : ℕ`, and every
exponent `p : ℝ`, `(Fintype.card (Fin 1) * Fintype.card (Fin 1)) ^ p = 1`, whereas any extended
formulation containing `integerHull P` inside `(1 + ε)^t • iteratedCGClosure t P` must satisfy
`E.size ≥ 2`. -/
theorem not_exists_polyhedral_cgClosure_approx_ef_one_by_one {ε : ℝ} (hε : 0 < ε)
    (t : ℕ) (p : ℝ) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    (∀ i j, 0 ≤ A i j) ∧ packingPolytope A ⊆ Set.Icc 0 1 ∧
      ¬ ∃ E : LinearExtendedFormulation (Fin 1),
        (E.size : ℝ) ≤
          ((Fintype.card (Fin 1) : ℝ) * (Fintype.card (Fin 1) : ℝ)) ^ p ∧
        integerHull (packingPolytope A) ⊆ E.proj ∧
        E.proj ⊆ (1 + ε) ^ t • iteratedCGClosure t (packingPolytope A) := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hA : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [A]
  have hP : packingPolytope A ⊆ Set.Icc 0 1 := fun x hx ↦
    ⟨hx.1, fun j ↦ by rw [Subsingleton.elim j 0]; simpa [A] using hx.2 0⟩
  refine ⟨hA, hP, ?_⟩
  rintro ⟨E, hsize, hhull, happrox⟩
  have hbound1 : E.size ≤ 1 := by
    have hreal1 : (E.size : ℝ) ≤ 1 := by simpa using hsize
    exact_mod_cast hreal1
  have h0_mem : (0 : Fin 1 → ℝ) ∈ E.proj :=
    hhull (inter_intPoints_subset_integerHull _ ⟨zero_mem_packingPolytope A, zero_mem_intPoints⟩)
  have h1_mem : (1 : Fin 1 → ℝ) ∈ E.proj :=
    hhull (inter_intPoints_subset_integerHull _
      ⟨⟨fun _ ↦ zero_le_one, fun i ↦ by rw [Subsingleton.elim i 0]; simp⟩,
       mem_intPoints_iff.mpr fun _ ↦ ⟨1, by simp⟩⟩)
  have hbox_bound : ∀ x ∈ E.proj, 0 ≤ x 0 ∧ x 0 ≤ (1 + ε) ^ t := fun x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := happrox hx
    have hyP := hP (iteratedCGClosure_subset hy)
    have hpow0 : 0 ≤ (1 + ε) ^ t := pow_nonneg (by linarith) t
    have hx0 : x 0 = (1 + ε) ^ t * y 0 := by simpa [smul_eq_mul] using (congrFun hyx 0).symm
    rw [hx0]
    exact ⟨mul_nonneg hpow0 (hyP.1 0), by simpa using mul_le_mul_of_nonneg_left (hyP.2 0) hpow0⟩
  have hIneq_pos : 0 < E.numIneqs := by
    by_contra h0
    have h0' : E.numIneqs = 0 := Nat.eq_zero_of_not_pos h0
    have hneg_mem : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ E.proj :=
      ⟨0, fun r ↦ Fin.elim0 (h0' ▸ r)⟩
    have h0le := (hbox_bound _ hneg_mem).1
    norm_num at h0le
  have hVars0 : E.numVars = 0 := by rw [LinearExtendedFormulation.size_def] at hbound1; omega
  have hIneqs1 : E.numIneqs = 1 := by rw [LinearExtendedFormulation.size_def] at hbound1; omega
  let r0 : Fin E.numIneqs := ⟨0, hIneq_pos⟩
  let a : ℝ := E.C r0 0
  let rhs : ℝ := E.d r0
  have hD0 : ∀ y : Fin E.numVars → ℝ, E.D *ᵥ y = 0 := fun y ↦ by
    ext r; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ Fin.elim0 (hVars0 ▸ k)
  have h0_sat : 0 ≤ rhs := by
    obtain ⟨y, hy⟩ := h0_mem
    have hrow := hy r0
    rw [Pi.add_apply, Matrix.mulVec_zero, hD0 y, Pi.zero_apply, add_zero] at hrow
    simpa [rhs] using hrow
  have h1_sat : a ≤ rhs := by
    obtain ⟨y, hy⟩ := h1_mem
    have hrow := hy r0
    rw [Pi.add_apply, hD0 y, Pi.zero_apply, add_zero] at hrow
    simpa [a, rhs, Matrix.mulVec, dotProduct] using hrow
  by_cases ha0 : 0 ≤ a
  · have hm_mem : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ E.proj := by
      refine ⟨fun k ↦ Fin.elim0 (hVars0 ▸ k), fun r ↦ ?_⟩
      have hr : r = r0 := Fin.ext (by omega)
      subst hr
      rw [Pi.add_apply, hD0 _, Pi.zero_apply, add_zero]
      have hval : (E.C *ᵥ fun _ : Fin 1 ↦ (-1 : ℝ)) r0 = -a := by
        simp [a, Matrix.mulVec, dotProduct]
      rw [hval]
      linarith
    have h0le := (hbox_bound _ hm_mem).1
    norm_num at h0le
  · have ha_neg : a < 0 := lt_of_not_ge ha0
    have h2_mem : (fun _ : Fin 1 ↦ (1 + ε) ^ t + 1) ∈ E.proj := by
      refine ⟨fun k ↦ Fin.elim0 (hVars0 ▸ k), fun r ↦ ?_⟩
      have hr : r = r0 := Fin.ext (by omega)
      subst hr
      rw [Pi.add_apply, hD0 _, Pi.zero_apply, add_zero]
      have hval : (E.C *ᵥ fun _ : Fin 1 ↦ (1 + ε) ^ t + 1) r0 = a * ((1 + ε) ^ t + 1) := by
        simp [a, Matrix.mulVec, dotProduct]
      rw [hval]
      have h1pow : 1 ≤ (1 + ε) ^ t := one_le_pow₀ (by linarith)
      have hmul : a * ((1 + ε) ^ t + 1) ≤ a * 1 :=
        mul_le_mul_of_nonpos_left (by linarith) ha_neg.le
      linarith [hmul, h1_sat]
    have hle := (hbox_bound _ h2_mem).2
    linarith [hbox_bound _ h2_mem]

/-- **Reparameterized `(1 + ε_tilde)`-approximation corollary.** For every packing polytope
`packingPolytope A ⊆ [0, 1]^n` (`A : Matrix m n ℝ`, `A ≥ 0`) with `n = 0` or `2 ≤ n * m`,
`0 < ε_tilde < 1 / 2`, and `1 ≤ t`, setting `ε = (1 + ε_tilde) ^ ((t : ℝ)⁻¹) - 1` produces a
linear extended formulation `E` of size at most `(n * m) ^ ((t / ε_tilde) ^ (32 * t))` that gives
a `(1 + ε_tilde)`-approximation of `iteratedCGClosure t (packingPolytope A)`. -/
theorem exists_polyhedral_cgClosure_approx_ef_reparam {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hP : packingPolytope A ⊆ Set.Icc 0 1)
    (hmn : Fintype.card n = 0 ∨ 2 ≤ Fintype.card n * Fintype.card m)
    {ε_tilde : ℝ} (hε_pos : 0 < ε_tilde) (hε_lt : ε_tilde < 1 / 2) {t : ℕ} (ht : 1 ≤ t) :
    ∃ E : LinearExtendedFormulation n,
      (E.size : ℝ) ≤
        ((Fintype.card n : ℝ) * (Fintype.card m : ℝ)) ^
          (((t : ℝ) / ε_tilde) ^ (32 * t)) ∧
      Convex ℝ E.proj ∧
      E.proj ⊆ packingPolytope A ∧
      integerHull (packingPolytope A) ⊆ E.proj ∧
      E.proj ⊆ (1 + ε_tilde) • iteratedCGClosure t (packingPolytope A) := by
  let ε : ℝ := (1 + ε_tilde) ^ ((t : ℝ)⁻¹) - 1
  obtain ⟨hε, hε_half, hpow_eq, _⟩ := approx_factor_reparam_of_lt_half hε_pos hε_lt ht
  obtain ⟨E, hsize, hconv, hsubP, hhull, happrox⟩ :=
    exists_polyhedral_cgClosure_approx_ef_of_two_le_mul hA hP hmn hε hε_half ht
  have h1e_le_exp : 1 + ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
  have hpow_exp : 1 + ε_tilde ≤ Real.exp ((t : ℝ) * ε) := by
    rw [← hpow_eq]
    calc
      (1 + ε) ^ t ≤ (Real.exp ε) ^ t := pow_le_pow_left₀ (by linarith) h1e_le_exp t
      _ = Real.exp ((t : ℝ) * ε) := by rw [← Real.exp_nat_mul]
  have hlog_le_te : Real.log (1 + ε_tilde) ≤ (t : ℝ) * ε :=
    (Real.log_le_iff_le_exp (by linarith)).mpr hpow_exp
  have hlog_lb : ε_tilde / (1 + ε_tilde) ≤ Real.log (1 + ε_tilde) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + ε_tilde)
    have hid : 1 - (1 + ε_tilde)⁻¹ = ε_tilde / (1 + ε_tilde) := by
      field_simp [(by linarith : 1 + ε_tilde ≠ 0)]
      ring
    rwa [hid] at h1
  have h23_le_te : (2 / 3 : ℝ) * ε_tilde ≤ (t : ℝ) * ε := by
    have hdiv : (2 / 3 : ℝ) * ε_tilde ≤ ε_tilde / (1 + ε_tilde) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + ε_tilde)]
      nlinarith [hε_pos, hε_lt]
    exact hdiv.trans (hlog_lb.trans hlog_le_te)
  have hinv_le : 1 / ε ≤ (3 / 2 : ℝ) * ((t : ℝ) / ε_tilde) := by
    rw [div_le_iff₀ hε]
    have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) * ((t : ℝ) / ε_tilde) * ε := by
      have hid : (3 / 2 : ℝ) * ((t : ℝ) / ε_tilde) * ε =
          (3 / 2 : ℝ) * ((t : ℝ) * ε / ε_tilde) := by ring
      rw [hid, ← div_le_iff₀' (by norm_num : (0 : ℝ) < 3 / 2)]
      rw [le_div_iff₀ hε_pos]
      linarith
    exact h1
  have htε_gt2 : 2 < (t : ℝ) / ε_tilde := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    rw [lt_div_iff₀ hε_pos]
    linarith
  have hinv_sq : 1 / ε ≤ ((t : ℝ) / ε_tilde) ^ 2 := by
    have h32 : (3 / 2 : ℝ) ≤ (t : ℝ) / ε_tilde := by linarith
    calc
      1 / ε ≤ (3 / 2 : ℝ) * ((t : ℝ) / ε_tilde) := hinv_le
      _ ≤ ((t : ℝ) / ε_tilde) * ((t : ℝ) / ε_tilde) := by gcongr
      _ = ((t : ℝ) / ε_tilde) ^ 2 := (sq _).symm
  have hexp_le : (1 / ε) ^ (16 * t) ≤ ((t : ℝ) / ε_tilde) ^ (32 * t) := by
    calc
      (1 / ε) ^ (16 * t) ≤ (((t : ℝ) / ε_tilde) ^ 2) ^ (16 * t) :=
          pow_le_pow_left₀ (by positivity) hinv_sq _
      _ = ((t : ℝ) / ε_tilde) ^ (32 * t) := by
          rw [← pow_mul, show 2 * (16 * t) = 32 * t by ring]
  have hE_size : (E.size : ℝ) ≤
      ((Fintype.card n : ℝ) * (Fintype.card m : ℝ)) ^ (((t : ℝ) / ε_tilde) ^ (32 * t)) := by
    rcases hmn with h0 | h2
    · have hexp1 : (1 / ε) ^ (16 * t) ≠ 0 := by positivity
      have hexp2 : ((t : ℝ) / ε_tilde) ^ (32 * t) ≠ 0 := by positivity
      rw [h0, Nat.cast_zero, zero_mul, Real.zero_rpow hexp1] at hsize
      rw [h0, Nat.cast_zero, zero_mul, Real.zero_rpow hexp2]
      exact hsize
    · have hnm1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) * (Fintype.card m : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ Fintype.card n * Fintype.card m)
      exact hsize.trans (Real.rpow_le_rpow_of_exponent_le hnm1 hexp_le)
  exact ⟨E, hE_size, hconv, hsubP, hhull, hpow_eq ▸ happrox⟩

end MainTheorem1

/-! ### Joint non-vacuity and separation witnesses -/

section MainWitnesses

/-- Incidence matrix of the triangle graph $K_3$ (`3` vertices, `3` edges), whose packing polytope
has fractional optimum `3 / 2` at `(1 / 2, 1 / 2, 1 / 2)` and integer matching optimum `1`. -/
def triangleMatchingMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j then 1 else 0

lemma triangleMatchingMatrix_nonneg (i j : Fin 3) : 0 ≤ triangleMatchingMatrix i j := by
  dsimp [triangleMatchingMatrix]
  split_ifs <;> norm_num

lemma packingPolytope_triangleMatchingMatrix_subset_Icc :
    packingPolytope triangleMatchingMatrix ⊆ Set.Icc 0 1 := by
  intro x hx
  refine ⟨hx.1, fun j ↦ ?_⟩
  let i : Fin 3 := ⟨(j.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
  have hij : i ≠ j := by fin_cases j <;> decide
  have h1 : triangleMatchingMatrix i j * x j ≤ (triangleMatchingMatrix *ᵥ x) i :=
    Finset.single_le_sum (f := fun k ↦ triangleMatchingMatrix i k * x k)
      (fun k _ ↦ mul_nonneg (triangleMatchingMatrix_nonneg i k) (hx.1 k)) (Finset.mem_univ j)
  have haij : triangleMatchingMatrix i j = 1 := by simp [triangleMatchingMatrix, hij]
  rw [haij, one_mul] at h1
  exact h1.trans (hx.2 i)

/-- Joint non-vacuity and strict separation witness for `exists_polyhedral_cgClosure_approx_ef`
and `exists_depth_indep_cgClosure_approx_ef` on the $K_3$ matching polytope at `ε = 1 / 4`, `t = 1`:
both formulations are convex, contain `integerHull P`, satisfy their size bounds, and cut
`(1 / 2, 1 / 2, 1 / 2) ∈ P` (`∑ x ≤ 5 / 4 < 3 / 2`). -/
theorem joint_witness_main_theorems_triangle :
    ∃ (E₁ E₂ : LinearExtendedFormulation (Fin 3)),
      Nontrivial (Fin 3 → ℝ) ∧
      (E₁.size : ℝ) ≤ ((3 : ℝ) * 3) ^ ((4 : ℝ) ^ (16 : ℕ)) ∧
      (E₂.size : ℝ) ≤ (3 : ℝ) + (3 : ℝ) ^ (8 * Real.logb 2 3) ∧
      Convex ℝ E₁.proj ∧ Convex ℝ E₂.proj ∧
      integerHull (packingPolytope triangleMatchingMatrix) ⊆ E₁.proj ∧
      integerHull (packingPolytope triangleMatchingMatrix) ⊆ E₂.proj ∧
      E₁.proj ⊆ packingPolytope triangleMatchingMatrix ∧
      E₂.proj ⊆ packingPolytope triangleMatchingMatrix ∧
      (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∈ packingPolytope triangleMatchingMatrix ∧
      (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∉ E₁.proj ∧
      (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∉ E₂.proj ∧
      (∀ x ∈ E₁.proj, ∑ j : Fin 3, x j ≤ 5 / 4) ∧
      (∀ x ∈ E₂.proj, ∑ j : Fin 3, x j ≤ 5 / 4) := by
  have hP := packingPolytope_triangleMatchingMatrix_subset_Icc
  obtain ⟨E₁, hE₁_size, hE₁_conv, hE₁_subP, hE₁_hull, hE₁_approx⟩ :=
    exists_polyhedral_cgClosure_approx_ef_of_two_le_mul triangleMatchingMatrix_nonneg hP
      (Or.inr (by decide)) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) (le_refl 1)
  obtain ⟨E₂, hE₂_size, hE₂_conv, hE₂_subP, hE₂_hull, hE₂_approx⟩ :=
    exists_depth_indep_cgClosure_approx_ef triangleMatchingMatrix_nonneg hP
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  have hhalf_mem : (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∈ packingPolytope triangleMatchingMatrix := by
    refine ⟨fun _ ↦ by norm_num, fun i ↦ ?_⟩
    fin_cases i <;>
      norm_num [triangleMatchingMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hsum_elem : ∀ y ∈ elemCGClosure (packingPolytope triangleMatchingMatrix),
      ∑ j : Fin 3, y j ≤ 1 := by
    intro y hy
    have hvalid : ∀ z ∈ packingPolytope triangleMatchingMatrix,
        (fun _ : Fin 3 ↦ ((1 : ℤ) : ℝ)) ⬝ᵥ z ≤ (3 / 2 : ℝ) := fun z hz ↦ by
      have hrows : ∑ i : Fin 3, (triangleMatchingMatrix *ᵥ z) i ≤ 3 :=
        (Finset.sum_le_sum fun i _ ↦ hz.2 i).trans_eq (by simp)
      have h2sum : 2 * ∑ j : Fin 3, z j = ∑ i : Fin 3, (triangleMatchingMatrix *ᵥ z) i := by
        simp only [triangleMatchingMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Fin.sum_univ_three]
        norm_num
        ring
      have hdot : (fun _ : Fin 3 ↦ ((1 : ℤ) : ℝ)) ⬝ᵥ z = ∑ j : Fin 3, z j := by simp [dotProduct]
      rw [hdot]
      linarith
    have hcut := (mem_elemCGClosure_iff.mp hy).2 (fun _ ↦ 1) (3 / 2) hvalid
    have hfl : ⌊(3 / 2 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    simpa [dotProduct, hfl] using hcut
  have hsum54 (Q : Set (Fin 3 → ℝ))
      (hQ : Q ⊆ (1 + (1 / 4 : ℝ)) ^ 1 •
        iteratedCGClosure 1 (packingPolytope triangleMatchingMatrix)) :
      ∀ x ∈ Q, ∑ j : Fin 3, x j ≤ 5 / 4 := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hQ hx
    rw [iteratedCGClosure_one] at hy
    have hy1 : ∑ j : Fin 3, y j ≤ 1 := hsum_elem y hy
    have hsum_eq : ∑ j : Fin 3, x j = (5 / 4 : ℝ) * ∑ j : Fin 3, y j := by
      rw [← hyx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      norm_num
    linarith
  have h1_54 := hsum54 E₁.proj hE₁_approx
  have h2_54 := hsum54 E₂.proj (hE₂_approx 1)
  refine ⟨E₁, E₂, inferInstance, ?_, ?_, hE₁_conv, hE₂_conv, hE₁_hull, hE₂_hull, hE₁_subP,
    hE₂_subP, hhalf_mem, fun hm ↦ ?_, fun hm ↦ ?_, h1_54, h2_54⟩
  · simpa [show (1 / (1 / 4 : ℝ)) = 4 by norm_num] using hE₁_size
  · have h24 : (2 : ℝ) / (1 / 4) = 8 := by norm_num
    rw [Fintype.card_fin, Nat.cast_ofNat, h24] at hE₂_size
    exact hE₂_size
  · have hle := h1_54 _ hm
    norm_num at hle
  · have hle := h2_54 _ hm
    norm_num at hle

/-- Two-variable packing matrix with one column entry exceeding `1`:
`x 0 + 2 x 1 ≤ 1`, `x 0 + x 1 ≤ 1`. -/
def prunedWitnessMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 2) else 1

lemma prunedWitnessMatrix_nonneg (i j : Fin 2) : 0 ≤ prunedWitnessMatrix i j := by
  dsimp [prunedWitnessMatrix]
  split_ifs <;> norm_num

lemma packingPolytope_prunedWitnessMatrix_subset_Icc :
    packingPolytope prunedWitnessMatrix ⊆ Set.Icc 0 1 := by
  intro x hx
  refine ⟨hx.1, fun j ↦ ?_⟩
  have hrow0 : x 0 + 2 * x 1 ≤ 1 := by
    simpa [prunedWitnessMatrix, Matrix.mulVec, dotProduct] using hx.2 0
  have hx00 : 0 ≤ x 0 := hx.1 0
  have hx01 : 0 ≤ x 1 := hx.1 1
  change x j ≤ 1
  fin_cases j <;> dsimp <;> linarith

/-- Column-pruning witness for `exists_polyhedral_cgClosure_approx_ef`: on `prunedWitnessMatrix`,
entry `(0, 1) = 2 > 1` forces `x 1 = 0` in `elemCGClosure P` and `E.proj`, keeping `(1, 0)` in
`E.proj` while strictly cutting off `(0, 1 / 2) ∈ packingPolytope P`. -/
theorem witness_main_theorem_1_column_pruning :
    ∃ E : LinearExtendedFormulation (Fin 2),
      integerHull (packingPolytope prunedWitnessMatrix) ⊆ E.proj ∧
      (![1, 0] : Fin 2 → ℝ) ∈ E.proj ∧
      (![0, 1 / 2] : Fin 2 → ℝ) ∈ packingPolytope prunedWitnessMatrix ∧
      (![0, 1 / 2] : Fin 2 → ℝ) ∉ E.proj := by
  obtain ⟨E, _, _, _, hhull, happrox⟩ :=
    exists_polyhedral_cgClosure_approx_ef prunedWitnessMatrix_nonneg
      packingPolytope_prunedWitnessMatrix_subset_Icc
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) (le_refl 1)
  have h10_hull : (![1, 0] : Fin 2 → ℝ) ∈ integerHull (packingPolytope prunedWitnessMatrix) :=
    inter_intPoints_subset_integerHull _
      ⟨⟨fun j ↦ by fin_cases j <;> norm_num,
        fun i ↦ by fin_cases i <;> norm_num [prunedWitnessMatrix, Matrix.mulVec, dotProduct]⟩,
       mem_intPoints_iff.mpr fun j ↦ by
         fin_cases j
         · exact ⟨1, by simp⟩
         · exact ⟨0, by simp⟩⟩
  have h0h_mem : (![0, 1 / 2] : Fin 2 → ℝ) ∈ packingPolytope prunedWitnessMatrix :=
    ⟨fun j ↦ by fin_cases j <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [prunedWitnessMatrix, Matrix.mulVec, dotProduct]⟩
  refine ⟨E, hhull, hhull h10_hull, h0h_mem, fun hm ↦ ?_⟩
  obtain ⟨y, hy, hyx⟩ := happrox hm
  have hy1 : y 1 = 0 := by
    have hvalid : ∀ z ∈ packingPolytope prunedWitnessMatrix,
        (fun j : Fin 2 ↦ ((if j = 1 then (1 : ℤ) else 0 : ℤ) : ℝ)) ⬝ᵥ z ≤ (1 / 2 : ℝ) :=
      fun z hz ↦ by
        have hrow0 : z 0 + 2 * z 1 ≤ 1 := by
          simpa [prunedWitnessMatrix, Matrix.mulVec, dotProduct] using hz.2 0
        have hz0 : 0 ≤ z 0 := hz.1 0
        simpa [dotProduct] using (by linarith : z 1 ≤ 1 / 2)
    have hy_elem : y ∈ elemCGClosure (packingPolytope prunedWitnessMatrix) := by
      rwa [iteratedCGClosure_one] at hy
    have hcut := (mem_elemCGClosure_iff.mp hy_elem).2
      (fun j ↦ if j = 1 then 1 else 0) (1 / 2) hvalid
    have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hfl, Int.cast_zero] at hcut
    have hy1_le : y 1 ≤ 0 := by simpa [dotProduct] using hcut
    exact le_antisymm hy1_le ((iteratedCGClosure_subset hy).1 1)
  have hx1 : (![0, 1 / 2] : Fin 2 → ℝ) 1 = 0 := by
    simpa [hy1] using (congrFun hyx 1).symm
  norm_num at hx1

end MainWitnesses

end Papers.arxiv_2607_09222

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anakin Dey and Zeyu Guo, "Debordering Closure
   Results in Determinantal and Pfaffian Ideals", lipics-itcs-2026-49, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2026.49. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.lipics_itcs_2026_49.StraighteningBasis
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Upper Unitriangular Matrix Parametrization and Elementary Factor Coordinates

This file establishes the exact algebraic equivalence between the elementary-factor matrix
`M(Λ) = elemProdLeft (orderedPairs n) Λ` and the generic upper-unitriangular matrix `U(u)` over
any commutative ring `R`:
* `isUpperUnitriangular_elemProdLeft`: `M(Λ)` is upper unitriangular.
* `elemCoords`, `elemProdLeft_elemCoords`, `elemCoords_elemProdLeft`: recursive adjugate-based
  inversion recovering `Λ` from any upper-unitriangular matrix `U`.
* `unitriangularAlgEquiv`: the `R`-algebra automorphism of `R[Fin n × Fin n]` mapping generic
  unitriangular entries `U_{i,j}` to `M(Λ)_{i,j}` (`i < j`).
* `witness_deg_M_mat_entry_n3`: explicit compiling witness showing that for `n = 3`,
  `(M(Λ))_{0,2} = λ_{0,2} + λ_{0,1} λ_{1,2}` has `totalDegree = 2 = n - 1` (not `O(1)` as
  stated in Lemma 41's proof), which `unitriangularAlgEquiv` resolves without losing any exponent.
-/

public section

namespace Papers.lipics_itcs_2026_49

open Finset MvPolynomial Matrix

/-! ### Upper unitriangular matrices -/

/-- A square matrix `U : Matrix (Fin n) (Fin n) A` is upper unitriangular if all subdiagonal
entries vanish and all diagonal entries equal `1`. -/
@[expose] def IsUpperUnitriangular {A : Type*} [CommRing A] {n : ℕ}
    (U : Matrix (Fin n) (Fin n) A) : Prop :=
  (∀ i j : Fin n, j < i → U i j = 0) ∧ (∀ i : Fin n, U i i = 1)

theorem isUpperUnitriangular_submatrix_succ {A : Type*} [CommRing A] {n : ℕ}
    {U : Matrix (Fin (n + 1)) (Fin (n + 1)) A} (hU : IsUpperUnitriangular U) :
    IsUpperUnitriangular (U.submatrix Fin.succ Fin.succ) :=
  ⟨fun i j hij ↦ hU.1 i.succ j.succ (Fin.succ_lt_succ_iff.2 hij), fun i ↦ hU.2 i.succ⟩

theorem det_of_isUpperUnitriangular {A : Type*} [CommRing A] {n : ℕ}
    {U : Matrix (Fin n) (Fin n) A} (hU : IsUpperUnitriangular U) : U.det = 1 := by
  have htri : U.IsUpperTriangular := fun i j hij ↦ hU.1 i j hij
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one fun i _ ↦ hU.2 i

theorem mul_adjugate_of_isUpperUnitriangular {A : Type*} [CommRing A] {n : ℕ}
    {U : Matrix (Fin n) (Fin n) A} (hU : IsUpperUnitriangular U) : U * U.adjugate = 1 := by
  rw [Matrix.mul_adjugate, det_of_isUpperUnitriangular hU, one_smul]

theorem adjugate_mul_of_isUpperUnitriangular {A : Type*} [CommRing A] {n : ℕ}
    {U : Matrix (Fin n) (Fin n) A} (hU : IsUpperUnitriangular U) : U.adjugate * U = 1 := by
  rw [Matrix.adjugate_mul, det_of_isUpperUnitriangular hU, one_smul]

/-! ### Block decomposition of `orderedPairs (n + 1)` and `elemProdLeft` -/

theorem orderedPairs_succ (n : ℕ) :
    orderedPairs (n + 1) =
      ((List.finRange n).map fun j ↦ (0, j.succ)) ++
        (orderedPairs n).map (Prod.map Fin.succ Fin.succ) := by
  have hfr : List.finRange (n + 1) = 0 :: (List.finRange n).map Fin.succ := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      cases i with
      | zero => simp
      | succ k => simp
  rw [orderedPairs_eq, hfr, List.flatMap_cons, List.flatMap_map]
  congr 1
  · have hfilt : ((0 : Fin (n + 1)) :: (List.finRange n).map Fin.succ).filter
        (fun j ↦ decide ((0 : Fin (n + 1)) < j)) = (List.finRange n).map Fin.succ := by
      rw [List.filter_cons, decide_eq_false (lt_irrefl (0 : Fin (n + 1)))]
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_map]
      have htrue : (List.finRange n).filter (fun x ↦ decide ((0 : Fin (n + 1)) < x.succ)) =
          List.finRange n := List.filter_eq_self.2 fun x _ ↦ decide_eq_true (Fin.succ_pos x)
      rw [Function.comp_def, htrue]
    rw [hfilt, List.map_map]
    rfl
  · rw [orderedPairs_eq, List.map_flatMap]
    refine congrArg List.flatten (List.map_congr_left fun i _ ↦ ?_)
    have hfilt : ((0 : Fin (n + 1)) :: (List.finRange n).map Fin.succ).filter
        (fun j ↦ decide (i.succ < j)) =
        ((List.finRange n).filter (fun j ↦ decide (i < j))).map Fin.succ := by
      rw [List.filter_cons, decide_eq_false (not_lt_of_gt (Fin.succ_pos i))]
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_map]
      rfl
    rw [hfilt, List.map_map, List.map_map]
    rfl

theorem elemProdLeft_append {A : Type*} [CommRing A] {n : ℕ}
    (ps qs : List (Fin n × Fin n)) (lam : Fin n × Fin n → A) :
    elemProdLeft (ps ++ qs) lam = elemProdLeft ps lam * elemProdLeft qs lam := by
  induction ps with
  | nil => simp [elemProdLeft_nil]
  | cons p ps ih => simp [elemProdLeft_cons, ih, Matrix.mul_assoc]

private lemma elemProdLeft_firstRow_list {A : Type*} [CommRing A] {n : ℕ}
    (l : List (Fin n)) (hl : l.Nodup) (lam : Fin (n + 1) × Fin (n + 1) → A) :
    let M := elemProdLeft (l.map fun j ↦ ((0 : Fin (n + 1)), j.succ)) lam
    M 0 0 = 1 ∧
    (∀ j : Fin n, M 0 j.succ = if j ∈ l then lam (0, j.succ) else 0) ∧
    (∀ (i : Fin n) (b : Fin (n + 1)), M i.succ b = if i.succ = b then 1 else 0) := by
  induction l with
  | nil =>
    refine ⟨rfl, fun j ↦ ?_, fun i b ↦ ?_⟩
    · simp [elemProdLeft_nil, (Fin.succ_ne_zero j).symm]
    · simp [elemProdLeft_nil, Matrix.one_apply]
  | cons a l ih =>
    have hal : a ∉ l := (List.nodup_cons.1 hl).1
    obtain ⟨ih00, ih0j, ihsb⟩ := ih (List.nodup_cons.1 hl).2
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_cons, elemProdLeft_cons, elemMatrix_mul_apply]
      simp [ih00, ihsb a 0]
    · intro j
      rw [List.map_cons, elemProdLeft_cons, elemMatrix_mul_apply]
      simp only [↓reduceIte, ih0j j, ihsb a j.succ]
      by_cases hja : j = a
      · subst hja
        simp [hal]
      · have hne : a.succ ≠ j.succ := fun h ↦ hja (Fin.succ_inj.1 h).symm
        simp [hja, hne]
    · intro i b
      rw [List.map_cons, elemProdLeft_cons, elemMatrix_mul_apply]
      simp [Fin.succ_ne_zero i, ihsb i b]

theorem elemProdLeft_firstRow {A : Type*} [CommRing A] {n : ℕ}
    (lam : Fin (n + 1) × Fin (n + 1) → A) :
    let M := elemProdLeft ((List.finRange n).map fun j ↦ ((0 : Fin (n + 1)), j.succ)) lam
    M 0 0 = 1 ∧
    (∀ j : Fin n, M 0 j.succ = lam (0, j.succ)) ∧
    (∀ (i : Fin n) (b : Fin (n + 1)), M i.succ b = if i.succ = b then 1 else 0) := by
  have h := elemProdLeft_firstRow_list (List.finRange n) (List.nodup_finRange n) lam
  refine ⟨h.1, fun j ↦ ?_, h.2.2⟩
  simpa [List.mem_finRange] using h.2.1 j

theorem elemProdLeft_map_succ {A : Type*} [CommRing A] {n : ℕ}
    (ps : List (Fin n × Fin n)) (lam : Fin (n + 1) × Fin (n + 1) → A) :
    let M := elemProdLeft (ps.map (Prod.map Fin.succ Fin.succ)) lam
    M 0 0 = 1 ∧
    (∀ j : Fin n, M 0 j.succ = 0) ∧
    (∀ i : Fin n, M i.succ 0 = 0) ∧
    M.submatrix Fin.succ Fin.succ = elemProdLeft ps (fun p ↦ lam (p.1.succ, p.2.succ)) := by
  induction ps with
  | nil =>
    refine ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
    ext i j
    simp [elemProdLeft_nil, Matrix.one_apply]
  | cons p ps ih =>
    obtain ⟨ih00, ih0j, ihs0, ihsub⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.map_cons, elemProdLeft_cons, Prod.map_apply, elemMatrix_mul_apply]
      simp [(Fin.succ_ne_zero p.1).symm, ih00]
    · intro j
      rw [List.map_cons, elemProdLeft_cons, Prod.map_apply, elemMatrix_mul_apply]
      simp [(Fin.succ_ne_zero p.1).symm, ih0j j]
    · intro i
      rw [List.map_cons, elemProdLeft_cons, Prod.map_apply, elemMatrix_mul_apply]
      split_ifs
      · simp [ihs0]
      · exact ihs0 i
    · ext i j
      rw [Matrix.submatrix_apply, List.map_cons, elemProdLeft_cons, Prod.map_apply,
        elemMatrix_mul_apply, elemProdLeft_cons, elemMatrix_mul_apply]
      have hij : i.succ = p.1.succ ↔ i = p.1 := Fin.succ_inj
      simp only [hij]
      split_ifs
      · have hsub1 : (elemProdLeft (ps.map (Prod.map Fin.succ Fin.succ)) lam) p.1.succ j.succ =
            (elemProdLeft ps (fun q ↦ lam (q.1.succ, q.2.succ))) p.1 j := by
          rw [← ihsub]; rfl
        have hsub2 : (elemProdLeft (ps.map (Prod.map Fin.succ Fin.succ)) lam) p.2.succ j.succ =
            (elemProdLeft ps (fun q ↦ lam (q.1.succ, q.2.succ))) p.2 j := by
          rw [← ihsub]; rfl
        rw [hsub1, hsub2]
      · have hsub3 : (elemProdLeft (ps.map (Prod.map Fin.succ Fin.succ)) lam) i.succ j.succ =
            (elemProdLeft ps (fun q ↦ lam (q.1.succ, q.2.succ))) i j := by
          rw [← ihsub]; rfl
        exact hsub3

theorem elemProdLeft_orderedPairs_succ {A : Type*} [CommRing A] {n : ℕ}
    (lam : Fin (n + 1) × Fin (n + 1) → A) :
    let M := elemProdLeft (orderedPairs (n + 1)) lam
    let M_tail := elemProdLeft (orderedPairs n) (fun p ↦ lam (p.1.succ, p.2.succ))
    M 0 0 = 1 ∧
    (fun j : Fin n ↦ M 0 j.succ) = (fun k : Fin n ↦ lam (0, k.succ)) ᵥ* M_tail ∧
    (∀ i : Fin n, M i.succ 0 = 0) ∧
    M.submatrix Fin.succ Fin.succ = M_tail := by
  rw [orderedPairs_succ, elemProdLeft_append]
  let M₁ := elemProdLeft ((List.finRange n).map fun j ↦ ((0 : Fin (n + 1)), j.succ)) lam
  let M₂ := elemProdLeft ((orderedPairs n).map (Prod.map Fin.succ Fin.succ)) lam
  obtain ⟨h100, h10j, h1sb⟩ := elemProdLeft_firstRow lam
  obtain ⟨h200, h20j, h2s0, h2sub⟩ := elemProdLeft_map_succ (orderedPairs n) lam
  have hsplit_sum : ∀ f : Fin (n + 1) → A, f 0 + ∑ k : Fin n, f k.succ = ∑ x : Fin (n + 1), f x :=
    fun f ↦ (Fin.sum_univ_succ f).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply, ← hsplit_sum, h100, h200, one_mul]
    simp_rw [h2s0, mul_zero, Finset.sum_const_zero, add_zero]
  · funext j
    rw [Matrix.mul_apply, ← hsplit_sum, h100, h20j j, one_mul, zero_add]
    rw [Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h10j k]
    have hsub : (elemProdLeft ((orderedPairs n).map (Prod.map Fin.succ Fin.succ)) lam)
        k.succ j.succ =
        (elemProdLeft (orderedPairs n) (fun p ↦ lam (p.1.succ, p.2.succ))) k j := by
      rw [← h2sub]; rfl
    rw [hsub]
  · intro i
    rw [Matrix.mul_apply, ← hsplit_sum, h1sb i 0]
    simp only [Fin.succ_ne_zero, ↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [h2s0 k, mul_zero]
  · ext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply, ← hsplit_sum, h1sb i 0]
    simp only [Fin.succ_ne_zero, ↓reduceIte, zero_mul, zero_add]
    have hsum : ∑ k : Fin n, M₁ i.succ k.succ * M₂ k.succ j.succ = M₂ i.succ j.succ := by
      rw [Finset.sum_eq_single i]
      · dsimp only [M₁]; rw [h1sb i i.succ]; simp
      · intro k _ hki
        dsimp only [M₁]; rw [h1sb i k.succ]
        simp [Fin.succ_inj, hki.symm]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hsum, ← h2sub]
    rfl

theorem isUpperUnitriangular_elemProdLeft {A : Type*} [CommRing A] :
    ∀ (n : ℕ) (lam : Fin n × Fin n → A),
      IsUpperUnitriangular (elemProdLeft (orderedPairs n) lam)
  | 0, _ => ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | n + 1, lam => by
    obtain ⟨h00, _, hs0, hsub⟩ := elemProdLeft_orderedPairs_succ lam
    have ihtail := isUpperUnitriangular_elemProdLeft n (fun p ↦ lam (p.1.succ, p.2.succ))
    rw [← hsub] at ihtail
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · refine Fin.cases (fun hj ↦ absurd hj (Fin.not_lt_zero j)) (fun i' hj ↦ ?_) i hji
      refine Fin.cases (fun _ ↦ hs0 i') (fun j' hji' ↦ ?_) j hj
      exact ihtail.1 i' j' (Fin.succ_lt_succ_iff.1 hji')
    · refine Fin.cases h00 (fun i' ↦ ihtail.2 i') i

/-! ### Recursive inverse coordinates `elemCoords` for upper unitriangular matrices -/

/-- Recursive inverse coordinates sending any upper unitriangular matrix `U` to the parameters
`Λ` such that `elemProdLeft (orderedPairs n) Λ = U`. -/
@[expose] noncomputable def elemCoords {A : Type*} [CommRing A] :
    (n : ℕ) → Matrix (Fin n) (Fin n) A → Fin n × Fin n → A
  | 0, _, _ => 0
  | n + 1, U, p =>
    Fin.cases
      (fun j ↦ Fin.cases 0
        (fun k ↦ ((fun a : Fin n ↦ U 0 a.succ) ᵥ*
          Matrix.adjugate (U.submatrix Fin.succ Fin.succ)) k)
        j)
      (fun i j ↦ Fin.cases 0 (fun k ↦ elemCoords n (U.submatrix Fin.succ Fin.succ) (i, k)) j)
      p.1 p.2

theorem elemCoords_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) :
    ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) A) (p : Fin n × Fin n),
      elemCoords n (U.map φ) p = φ (elemCoords n U p)
  | 0, _, _ => (map_zero φ).symm
  | n + 1, U, (i, j) => by
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [elemCoords]
    · simp only [elemCoords, Fin.cases_zero, Fin.cases_succ, Matrix.map_apply, Matrix.vecMul,
        dotProduct, map_sum, map_mul]
      have hsub : (U.map φ).submatrix Fin.succ Fin.succ = (U.submatrix Fin.succ Fin.succ).map φ :=
        rfl
      rw [hsub]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      have hadj := congrArg (fun M : Matrix (Fin n) (Fin n) B ↦ M k j')
        (RingHom.map_adjugate φ (U.submatrix Fin.succ Fin.succ))
      exact hadj.symm
    · simp [elemCoords]
    · have hsub : (U.map φ).submatrix Fin.succ Fin.succ = (U.submatrix Fin.succ Fin.succ).map φ :=
        rfl
      simp only [elemCoords, Fin.cases_succ, hsub]
      exact elemCoords_map φ n (U.submatrix Fin.succ Fin.succ) (i', j')

theorem elemCoords_of_not_lt {A : Type*} [CommRing A] :
    ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) A) {i j : Fin n},
      ¬ i < j → elemCoords n U (i, j) = 0
  | 0, _, i, _, _ => i.elim0
  | n + 1, U, i, j, hij => by
    refine Fin.cases (fun h ↦ ?_) (fun i' h ↦ ?_) i hij <;>
      refine Fin.cases (fun h' ↦ ?_) (fun j' h' ↦ ?_) j h
    · rfl
    · exact absurd (Fin.succ_pos j') h'
    · rfl
    · simp only [elemCoords, Fin.cases_succ]
      exact elemCoords_of_not_lt n (U.submatrix Fin.succ Fin.succ)
        (fun hlt ↦ h' (Fin.succ_lt_succ_iff.2 hlt))

theorem elemProdLeft_elemCoords {A : Type*} [CommRing A] :
    ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) A),
      IsUpperUnitriangular U → elemProdLeft (orderedPairs n) (elemCoords n U) = U
  | 0, U, _ => by ext i; exact i.elim0
  | n + 1, U, hU => by
    obtain ⟨h00, h0j, hs0, hsub⟩ := elemProdLeft_orderedPairs_succ (elemCoords (n + 1) U)
    have hU_tail := isUpperUnitriangular_submatrix_succ hU
    have htail_lam : (fun p : Fin n × Fin n ↦ elemCoords (n + 1) U (p.1.succ, p.2.succ)) =
        elemCoords n (U.submatrix Fin.succ Fin.succ) := by
      funext ⟨a, b⟩
      simp only [elemCoords, Fin.cases_succ]
    have ihtail : elemProdLeft (orderedPairs n)
        (fun p : Fin n × Fin n ↦ elemCoords (n + 1) U (p.1.succ, p.2.succ)) =
        U.submatrix Fin.succ Fin.succ := by
      rw [htail_lam]
      exact elemProdLeft_elemCoords n (U.submatrix Fin.succ Fin.succ) hU_tail
    rw [ihtail] at h0j hsub
    have hfirst_row : (fun j : Fin n ↦ elemProdLeft (orderedPairs (n + 1)) (elemCoords (n + 1) U)
        0 j.succ) = fun j : Fin n ↦ U 0 j.succ := by
      rw [h0j]
      have hlam0 : (fun k : Fin n ↦ elemCoords (n + 1) U (0, k.succ)) =
          (fun a : Fin n ↦ U 0 a.succ) ᵥ* (U.submatrix Fin.succ Fin.succ).adjugate := by
        funext k
        simp only [elemCoords, Fin.cases_zero, Fin.cases_succ]
      rw [hlam0, Matrix.vecMul_vecMul, adjugate_mul_of_isUpperUnitriangular hU_tail,
        Matrix.vecMul_one]
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · exact h00.trans (hU.2 0).symm
    · exact congrFun hfirst_row j'
    · exact (hs0 i').trans (hU.1 i'.succ 0 (Fin.succ_pos i')).symm
    · exact congrFun (congrFun hsub i') j'

theorem elemCoords_elemProdLeft {A : Type*} [CommRing A] :
    ∀ (n : ℕ) (lam : Fin n × Fin n → A) {i j : Fin n},
      i < j → elemCoords n (elemProdLeft (orderedPairs n) lam) (i, j) = lam (i, j)
  | 0, _, i, _, _ => i.elim0
  | n + 1, lam, i, j, hij => by
    obtain ⟨_, h0j, _, hsub⟩ := elemProdLeft_orderedPairs_succ lam
    have htail_u := isUpperUnitriangular_elemProdLeft n (fun p ↦ lam (p.1.succ, p.2.succ))
    refine Fin.cases (fun hj ↦ ?_) (fun i' hj ↦ ?_) i hij <;>
      refine Fin.cases (fun hlt ↦ ?_) (fun j' hlt ↦ ?_) j hj
    · exact absurd hlt (Fin.not_lt_zero 0)
    · simp only [elemCoords, Fin.cases_zero, Fin.cases_succ]
      rw [hsub, h0j, Matrix.vecMul_vecMul, mul_adjugate_of_isUpperUnitriangular htail_u,
        Matrix.vecMul_one]
    · exact absurd hlt (Fin.not_lt_zero i'.succ)
    · simp only [elemCoords, Fin.cases_succ, hsub]
      exact elemCoords_elemProdLeft n (fun p ↦ lam (p.1.succ, p.2.succ))
        (Fin.succ_lt_succ_iff.1 hlt)

/-! ### Generic upper unitriangular matrix and polynomial `AlgEquiv` -/

/-- The generic upper-unitriangular matrix `U(u)` with `1` on the diagonal, `u (i, j)` above the
diagonal (`i < j`), and `0` below the diagonal. -/
@[expose] def unitriangularMatrix {A : Type*} [CommRing A] (n : ℕ) (u : Fin n × Fin n → A) :
    Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j ↦ if i < j then u (i, j) else if i = j then 1 else 0

theorem unitriangularMatrix_apply {A : Type*} [CommRing A] (n : ℕ) (u : Fin n × Fin n → A)
    (i j : Fin n) :
    unitriangularMatrix n u i j = if i < j then u (i, j) else if i = j then 1 else 0 := rfl

theorem isUpperUnitriangular_unitriangularMatrix {A : Type*} [CommRing A] (n : ℕ)
    (u : Fin n × Fin n → A) : IsUpperUnitriangular (unitriangularMatrix n u) := by
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · simp [unitriangularMatrix, not_lt_of_gt hji, ne_of_gt hji]
  · simp [unitriangularMatrix]

theorem elemProdLeft_eq_unitriangularMatrix_map {A B : Type*} [CommRing A] [CommRing B] (n : ℕ)
    (φ : A →+* B) (lam : Fin n × Fin n → A) :
    (elemProdLeft (orderedPairs n) lam).map φ = elemProdLeft (orderedPairs n) (φ ∘ lam) := by
  induction (orderedPairs n) with
  | nil =>
    ext i j
    by_cases h : i = j <;> simp [elemProdLeft_nil, h]
  | cons p ps ih =>
    simp only [elemProdLeft_cons, Matrix.map_mul, ← ih]
    congr 1
    ext i j
    simp only [Matrix.map_apply, elemMatrix_eq, Matrix.add_apply, Matrix.one_apply, Matrix.single,
      Matrix.of_apply, Function.comp_apply]
    split_ifs <;> simp

theorem unitriangularMatrix_eq_map {R : Type*} [CommRing R] (n : ℕ) :
    (unitriangularMatrix n (MvPolynomial.X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R)).map
      (MvPolynomial.aeval fun p : Fin n × Fin n ↦
        if p.1 < p.2 then (elemProdLeft (orderedPairs n) MvPolynomial.X) p.1 p.2
        else MvPolynomial.X p : MvPolynomial (Fin n × Fin n) R →ₐ[R]
          MvPolynomial (Fin n × Fin n) R) =
      elemProdLeft (orderedPairs n) MvPolynomial.X := by
  have hU := isUpperUnitriangular_elemProdLeft n
    (MvPolynomial.X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R)
  ext i j
  simp only [Matrix.map_apply, unitriangularMatrix]
  by_cases hlt : i < j
  · simp [hlt]
  · by_cases heq : i = j
    · subst heq; simp [hU.2 i]
    · have hgt : j < i := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq)
      simp [hlt, heq, hU.1 i j hgt]

/-- The `R`-algebra equivalence on `R[Fin n × Fin n]` sending generic upper-unitriangular matrix
variables `U_{i, j}` (`i < j`) to the entries `(elemProdLeft (orderedPairs n) Λ)_{i, j}`, and
fixing indices with `j ≤ i`. -/
noncomputable def unitriangularAlgEquiv (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) R ≃ₐ[R] MvPolynomial (Fin n × Fin n) R :=
  let fwdFn : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R := fun p ↦
    if p.1 < p.2 then (elemProdLeft (orderedPairs n) MvPolynomial.X) p.1 p.2
    else MvPolynomial.X p
  let bwdFn : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R := fun p ↦
    if p.1 < p.2 then elemCoords n (unitriangularMatrix n MvPolynomial.X) p
    else MvPolynomial.X p
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fwdFn) (MvPolynomial.aeval bwdFn)
    (by
      apply MvPolynomial.algHom_ext
      intro p
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X]
      by_cases hp : p.1 < p.2
      · simp only [bwdFn, hp, ↓reduceIte]
        change (MvPolynomial.aeval fwdFn : MvPolynomial (Fin n × Fin n) R →ₐ[R]
            MvPolynomial (Fin n × Fin n) R).toRingHom
          (elemCoords n (unitriangularMatrix n MvPolynomial.X) p) = MvPolynomial.X p
        rw [← elemCoords_map (MvPolynomial.aeval fwdFn : MvPolynomial (Fin n × Fin n) R →ₐ[R]
          MvPolynomial (Fin n × Fin n) R).toRingHom]
        change elemCoords n ((unitriangularMatrix n MvPolynomial.X).map
          (MvPolynomial.aeval fwdFn : MvPolynomial (Fin n × Fin n) R →ₐ[R] _)) p = _
        rw [unitriangularMatrix_eq_map]
        exact elemCoords_elemProdLeft n _ hp
      · simp [bwdFn, fwdFn, hp])
    (by
      apply MvPolynomial.algHom_ext
      intro p
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X]
      by_cases hp : p.1 < p.2
      · simp only [fwdFn, hp, ↓reduceIte]
        let φ := (MvPolynomial.aeval bwdFn : MvPolynomial (Fin n × Fin n) R →ₐ[R]
          MvPolynomial (Fin n × Fin n) R).toRingHom
        change φ ((elemProdLeft (orderedPairs n) MvPolynomial.X) p.1 p.2) = MvPolynomial.X p
        rw [← Matrix.map_apply (f := φ)]
        rw [elemProdLeft_eq_unitriangularMatrix_map]
        have heq_lam : elemProdLeft (orderedPairs n) (φ ∘ MvPolynomial.X) =
            elemProdLeft (orderedPairs n)
              (elemCoords n (unitriangularMatrix n MvPolynomial.X)) := by
          have hsub : ∀ q ∈ orderedPairs n,
              (φ ∘ MvPolynomial.X) q =
                elemCoords n (unitriangularMatrix n MvPolynomial.X) q := by
            intro q hq
            have hq_lt : q.1 < q.2 := mem_orderedPairs.1 hq
            simp [φ, bwdFn, hq_lt]
          suffices ∀ ps : List (Fin n × Fin n), (∀ q ∈ ps,
              (φ ∘ MvPolynomial.X) q =
                elemCoords n (unitriangularMatrix n MvPolynomial.X) q) →
              elemProdLeft ps (φ ∘ MvPolynomial.X) =
                elemProdLeft ps (elemCoords n (unitriangularMatrix n MvPolynomial.X)) by
            exact this (orderedPairs n) hsub
          intro ps hps
          induction ps with
          | nil => rfl
          | cons q qs ih =>
            simp only [elemProdLeft_cons]
            rw [hps q List.mem_cons_self,
              ih (fun q' hq' ↦ hps q' (List.mem_cons_of_mem q hq'))]
        rw [heq_lam, elemProdLeft_elemCoords n _ (isUpperUnitriangular_unitriangularMatrix n _)]
        simp [unitriangularMatrix, hp]
      · simp [fwdFn, bwdFn, hp])

@[simp] theorem unitriangularAlgEquiv_X_of_lt (R : Type*) [CommRing R] (n : ℕ)
    {p : Fin n × Fin n} (hp : p.1 < p.2) :
    unitriangularAlgEquiv R n (MvPolynomial.X p) =
      (elemProdLeft (orderedPairs n) MvPolynomial.X) p.1 p.2 := by
  simp [unitriangularAlgEquiv, hp]

theorem unitriangularAlgEquiv_map_matrix (R : Type*) [CommRing R] (n : ℕ) :
    (unitriangularMatrix n (MvPolynomial.X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R)).map
      (unitriangularAlgEquiv R n : MvPolynomial (Fin n × Fin n) R →+*
        MvPolynomial (Fin n × Fin n) R) =
      elemProdLeft (orderedPairs n) MvPolynomial.X := by
  exact unitriangularMatrix_eq_map n

theorem unitriangularAlgEquiv_symm_X (R : Type*) [CommRing R] (n : ℕ) (p : Fin n × Fin n) :
    (unitriangularAlgEquiv R n).symm (MvPolynomial.X p) =
      if p.1 < p.2 then elemCoords n (unitriangularMatrix n MvPolynomial.X) p
      else MvPolynomial.X p := by
  simp [unitriangularAlgEquiv]

/-! ### Degree of `(M(Λ))_{i, j}` and explicit witness at `n = 3` -/

private lemma totalDegree_X_le_one (R : Type*) [CommSemiring R] {σ : Type*} (s : σ) :
    (MvPolynomial.X s : MvPolynomial σ R).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · simp [Subsingleton.eq_zero (MvPolynomial.X s : MvPolynomial σ R)]
  · exact (MvPolynomial.totalDegree_X s).le

theorem totalDegree_elemProdLeft_le (R : Type*) [CommRing R] :
    ∀ (n : ℕ) (i j : Fin n),
      ((elemProdLeft (orderedPairs n)
        (MvPolynomial.X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R)) i j).totalDegree ≤
        n - 1
  | 0, i, _ => i.elim0
  | n + 1, i, j => by
    obtain ⟨h00, h0j, hs0, hsub⟩ := elemProdLeft_orderedPairs_succ
      (MvPolynomial.X : Fin (n + 1) × Fin (n + 1) → MvPolynomial (Fin (n + 1) × Fin (n + 1)) R)
    have htail_deg : ∀ a b : Fin n,
        ((elemProdLeft (orderedPairs n)
          (fun p ↦ (MvPolynomial.X (p.1.succ, p.2.succ) :
            MvPolynomial (Fin (n + 1) × Fin (n + 1)) R))) a b).totalDegree ≤ n - 1 := by
      intro a b
      let rn : Fin n × Fin n → Fin (n + 1) × Fin (n + 1) := Prod.map Fin.succ Fin.succ
      have heq : elemProdLeft (orderedPairs n)
            (fun p ↦ (MvPolynomial.X (p.1.succ, p.2.succ) :
              MvPolynomial (Fin (n + 1) × Fin (n + 1)) R)) =
          (elemProdLeft (orderedPairs n)
            (MvPolynomial.X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R)).map
              (MvPolynomial.rename rn).toRingHom := by
        rw [elemProdLeft_eq_unitriangularMatrix_map]
        congr 1
        funext p
        simp [rn, Prod.map]
      rw [heq, Matrix.map_apply]
      refine le_trans (MvPolynomial.totalDegree_rename_le rn _) ?_
      exact totalDegree_elemProdLeft_le R n a b
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · change (elemProdLeft (orderedPairs (n + 1)) MvPolynomial.X 0 0).totalDegree ≤ (n + 1) - 1
      rw [h00, MvPolynomial.totalDegree_one]
      exact Nat.zero_le _
    · have hrow := congrFun h0j j'
      change (elemProdLeft (orderedPairs (n + 1)) MvPolynomial.X 0 j'.succ).totalDegree ≤
        (n + 1) - 1
      rw [hrow, Matrix.vecMul, dotProduct]
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun k _ ↦ ?_)
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have hn : 0 < n := k.pos
      have hX := totalDegree_X_le_one R ((0 : Fin (n + 1)), k.succ)
      have ht := htail_deg k j'
      omega
    · rw [hs0 i']; simp
    · have hst : elemProdLeft (orderedPairs (n + 1))
          (MvPolynomial.X : Fin (n + 1) × Fin (n + 1) →
            MvPolynomial (Fin (n + 1) × Fin (n + 1)) R) i'.succ j'.succ =
          (elemProdLeft (orderedPairs n) (fun p ↦ (MvPolynomial.X (p.1.succ, p.2.succ) :
            MvPolynomial (Fin (n + 1) × Fin (n + 1)) R))) i' j' :=
        congrFun (congrFun hsub i') j'
      rw [hst]
      exact (htail_deg i' j').trans (by omega)

/-- **Witness for Lemma 41 degree slip**: for `n = 3`, the top-right entry `(M(Λ))_{0,2}` equals
`λ_{0,2} + λ_{0,1} λ_{1,2}` and therefore has `totalDegree = 2 = n - 1` (contrasting with the
paper's `O(1)` bound on `deg_Λ((M)_{i,j})`). -/
theorem witness_elemProdLeft_n3_02 :
    ((elemProdLeft (orderedPairs 3)
      (MvPolynomial.X : Fin 3 × Fin 3 → MvPolynomial (Fin 3 × Fin 3) ℤ)) 0 2) =
      MvPolynomial.X (0, 2) + MvPolynomial.X (0, 1) * MvPolynomial.X (1, 2) := by
  have h1 := elemProdLeft_orderedPairs_succ
    (MvPolynomial.X : Fin 3 × Fin 3 → MvPolynomial (Fin 3 × Fin 3) ℤ)
  have h2 := elemProdLeft_orderedPairs_succ
    (fun p : Fin 2 × Fin 2 ↦ (MvPolynomial.X (p.1.succ, p.2.succ) :
      MvPolynomial (Fin 3 × Fin 3) ℤ))
  have h3 := elemProdLeft_orderedPairs_succ
    (fun p : Fin 1 × Fin 1 ↦ (MvPolynomial.X (p.1.succ.succ, p.2.succ.succ) :
      MvPolynomial (Fin 3 × Fin 3) ℤ))
  have hrow1 := congrFun h1.2.1 1
  dsimp only [Matrix.vecMul, dotProduct] at hrow1
  rw [Fin.sum_univ_two] at hrow1
  have hm01 : (elemProdLeft (orderedPairs 2) (fun p : Fin 2 × Fin 2 ↦
      (MvPolynomial.X (p.1.succ, p.2.succ) : MvPolynomial (Fin 3 × Fin 3) ℤ))) 0 1 =
      MvPolynomial.X (1, 2) := by
    have hrow2 := congrFun h2.2.1 0
    dsimp only [Matrix.vecMul, dotProduct] at hrow2
    rw [Fin.sum_univ_one] at hrow2
    change (elemProdLeft (orderedPairs (1 + 1)) (fun p : Fin 2 × Fin 2 ↦
      (MvPolynomial.X (p.1.succ, p.2.succ) : MvPolynomial (Fin 3 × Fin 3) ℤ))) 0 (Fin.succ 0) = _
    rw [hrow2, h3.1, mul_one]
    rfl
  have hm11 : (elemProdLeft (orderedPairs 2) (fun p : Fin 2 × Fin 2 ↦
      (MvPolynomial.X (p.1.succ, p.2.succ) : MvPolynomial (Fin 3 × Fin 3) ℤ))) 1 1 = 1 :=
    (isUpperUnitriangular_elemProdLeft 2 _).2 1
  change (elemProdLeft (orderedPairs (2 + 1))
    (MvPolynomial.X : Fin 3 × Fin 3 → MvPolynomial (Fin 3 × Fin 3) ℤ)) 0 (Fin.succ 1) = _
  rw [hrow1, hm11, mul_one, hm01]
  exact add_comm _ _

theorem witness_deg_M_mat_entry_n3 :
    ((elemProdLeft (orderedPairs 3)
      (MvPolynomial.X : Fin 3 × Fin 3 → MvPolynomial (Fin 3 × Fin 3) ℤ)) 0 2).totalDegree = 2 := by
  rw [witness_elemProdLeft_n3_02]
  have hle : (MvPolynomial.X (0, 2) + MvPolynomial.X (0, 1) * MvPolynomial.X (1, 2) :
      MvPolynomial (Fin 3 × Fin 3) ℤ).totalDegree ≤ 2 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact (totalDegree_X_le_one ℤ _).trans (by norm_num)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by
        have h1 := totalDegree_X_le_one ℤ ((0 : Fin 3), (1 : Fin 3))
        have h2 := totalDegree_X_le_one ℤ ((1 : Fin 3), (2 : Fin 3))
        omega)
  have hge : 2 ≤ (MvPolynomial.X (0, 2) + MvPolynomial.X (0, 1) * MvPolynomial.X (1, 2) :
      MvPolynomial (Fin 3 × Fin 3) ℤ).totalDegree := by
    let e : Fin 3 × Fin 3 →₀ ℕ := Finsupp.single (0, 1) 1 + Finsupp.single (1, 2) 1
    have he_mem : e ∈ (MvPolynomial.X (0, 2) + MvPolynomial.X (0, 1) * MvPolynomial.X (1, 2) :
        MvPolynomial (Fin 3 × Fin 3) ℤ).support := by
      rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
      have hc1 : (MvPolynomial.X (0, 2) : MvPolynomial (Fin 3 × Fin 3) ℤ).coeff e = 0 := by
        rw [MvPolynomial.coeff_X]
        split_ifs with h
        · exfalso
          have h01 := congrArg (fun f : Fin 3 × Fin 3 →₀ ℕ ↦ f (0, 1)) h
          simp [e] at h01
        · rfl
      have hc2 : (MvPolynomial.X (0, 1) * MvPolynomial.X (1, 2) :
          MvPolynomial (Fin 3 × Fin 3) ℤ).coeff e = 1 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
          MvPolynomial.coeff_monomial]
        simp [e]
      rw [hc1, hc2]; norm_num
    have hsum : e.sum (fun _ k ↦ k) = 2 := by
      dsimp only [e]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
    exact le_trans (le_of_eq hsum.symm) (MvPolynomial.le_totalDegree he_mem)
  exact le_antisymm hle hge

attribute [nolint defsWithUnderscore]
  IsUpperUnitriangular elemCoords unitriangularMatrix unitriangularAlgEquiv

end Papers.lipics_itcs_2026_49

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Gyanendra K. Verma,
   "Quasi-twisted codes and their connection with additive constacyclic codes over finite
   fields", arXiv:2603.06309 (v1), https://arxiv.org/abs/2603.06309. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2603_06309.ArtinClassification

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Trace-Orthogonal, Self-Dual, and Almost Self-Dual Bases of Finite Fields

Formalization of the trace-orthogonal, self-dual, and almost self-dual basis theory (Lemma 8.5,
citing Jungnickel--Menezes--Vanstone and Seroussi--Lempel) from Sections 8 and 9 of Abdukhalikov
and Verma, *Quasi-twisted codes and their connection with additive constacyclic codes over finite
fields* (`arXiv:2603.06309v2`), in Lean under standard Lean axioms.

Using the Frobenius Moore matrix $M_{j,i} = w_i^{q^j}$ and `finRotate l`, the Gram determinant of
the field trace form $\mathrm{Tr}_{\mathbb{F}_{q^l}/\mathbb{F}_q}(x y)$ satisfies $\det G =
(\det M)^2$ and $(\det M)^q = (-1)^{l-1} \det M$. Hence $\mathbb{F}_{q^l}/\mathbb{F}_q$ always
admits an almost self-dual basis, and admits a self-dual basis iff $q$ is even or both $q$ and $l$
are odd.

## Main declarations

* `IsTraceOrthogonalBasis`, `IsSelfDualBasis`, `IsAlmostSelfDualBasisWith`,
  `IsAlmostSelfDualBasis`, `isAlmostSelfDualBasisWith_one_iff`,
  `isAlmostSelfDualBasisWith_fin_two_iff`, `isSelfDualBasis_fin_two_iff`.
* `frobeniusMooreMatrix`, `frobeniusMooreMatrix_apply`, `frobeniusMooreMatrix_finRotate_pow`,
  `algebraMap_det_traceForm_toMatrix`.
* `isSquare_det_traceForm_of_odd`, `not_isSquare_det_traceForm_of_even`,
  `isSquare_det_traceForm_iff_odd`, `exists_isSelfDualBasis_of_char_two`,
  `exists_isSelfDualBasis_of_odd_finrank`, `exists_isAlmostSelfDualBasisWith_of_even`,
  `exists_isAlmostSelfDualBasis`, `exists_isSelfDualBasis_iff`.

## Source correspondence

* Section 8 (`\label{qtl2ca}`): Lemma 8.5 (`\label{tebasis}`).
* Section 9 (`\label{qttoconstal}`): Index-$l$ almost self-dual and self-dual basis existence.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_06309
open Module

section CommRing
variable {F E : Type*} [CommRing F] [CommRing E] [Algebra F E] {l : ℕ}

/-- A basis `w : Module.Basis (Fin l) F E` of an `F`-algebra `E` is *trace-orthogonal* if
`Algebra.trace F E (w i * w j) = 0` for all `i ≠ j`. -/
def IsTraceOrthogonalBasis (w : Module.Basis (Fin l) F E) : Prop :=
  ∀ i j : Fin l, i ≠ j → Algebra.trace F E (w i * w j) = 0

/-- Definitional expansion of `IsTraceOrthogonalBasis`. -/
theorem isTraceOrthogonalBasis_def (w : Module.Basis (Fin l) F E) :
    IsTraceOrthogonalBasis w = (∀ i j : Fin l, i ≠ j → Algebra.trace F E (w i * w j) = 0) := by
  rfl

/-- Simp characterization of `IsTraceOrthogonalBasis`. -/
@[simp, grind =]
theorem isTraceOrthogonalBasis_iff {w : Module.Basis (Fin l) F E} :
    IsTraceOrthogonalBasis w ↔ ∀ i j : Fin l, i ≠ j → Algebra.trace F E (w i * w j) = 0 := by
  exact Iff.rfl

/-- A basis `w : Module.Basis (Fin l) F E` of an `F`-algebra `E` is a *self-dual basis* if it is
trace-orthogonal and `Algebra.trace F E (w i * w i) = 1` for all `i`. -/
def IsSelfDualBasis (w : Module.Basis (Fin l) F E) : Prop :=
  IsTraceOrthogonalBasis w ∧ ∀ i : Fin l, Algebra.trace F E (w i * w i) = 1

/-- Definitional expansion of `IsSelfDualBasis`. -/
theorem isSelfDualBasis_def (w : Module.Basis (Fin l) F E) :
    IsSelfDualBasis w =
      (IsTraceOrthogonalBasis w ∧ ∀ i : Fin l, Algebra.trace F E (w i * w i) = 1) := by
  rfl

/-- Simp characterization of `IsSelfDualBasis`. -/
@[simp, grind =]
theorem isSelfDualBasis_iff {w : Module.Basis (Fin l) F E} :
    IsSelfDualBasis w ↔
      IsTraceOrthogonalBasis w ∧ ∀ i : Fin l, Algebra.trace F E (w i * w i) = 1 := by
  exact Iff.rfl

/-- A basis `w : Module.Basis (Fin l) F E` is an *almost self-dual basis with last trace value `ε`*
if it is trace-orthogonal, `Algebra.trace F E (w i * w i) = 1` for `i.1 + 1 < l`, and
`Algebra.trace F E (w ⟨l - 1, _⟩ * w ⟨l - 1, _⟩) = ε` whenever `0 < l`. -/
def IsAlmostSelfDualBasisWith (w : Module.Basis (Fin l) F E) (ε : F) : Prop :=
  IsTraceOrthogonalBasis w ∧ (∀ i : Fin l, i.1 + 1 < l → Algebra.trace F E (w i * w i) = 1) ∧
    (∀ h : 0 < l,
      Algebra.trace F E
        (w ⟨l - 1, Nat.sub_lt h zero_lt_one⟩ * w ⟨l - 1, Nat.sub_lt h zero_lt_one⟩) = ε)

/-- Definitional expansion of `IsAlmostSelfDualBasisWith`. -/
theorem isAlmostSelfDualBasisWith_def (w : Module.Basis (Fin l) F E) (ε : F) :
    IsAlmostSelfDualBasisWith w ε = (IsTraceOrthogonalBasis w ∧
      (∀ i : Fin l, i.1 + 1 < l → Algebra.trace F E (w i * w i) = 1) ∧ (∀ h : 0 < l,
        Algebra.trace F E
          (w ⟨l - 1, Nat.sub_lt h zero_lt_one⟩ * w ⟨l - 1, Nat.sub_lt h zero_lt_one⟩) = ε)) := by
  rfl

/-- Simp characterization of `IsAlmostSelfDualBasisWith`. -/
@[simp, grind =]
theorem isAlmostSelfDualBasisWith_iff {w : Module.Basis (Fin l) F E} {ε : F} :
    IsAlmostSelfDualBasisWith w ε ↔ IsTraceOrthogonalBasis w ∧
      (∀ i : Fin l, i.1 + 1 < l → Algebra.trace F E (w i * w i) = 1) ∧ (∀ h : 0 < l,
        Algebra.trace F E
          (w ⟨l - 1, Nat.sub_lt h zero_lt_one⟩ * w ⟨l - 1, Nat.sub_lt h zero_lt_one⟩) = ε) := by
  exact Iff.rfl

/-- A basis `w : Module.Basis (Fin l) F E` is an *almost self-dual basis* if there exists a nonzero
`ε : F` such that `IsAlmostSelfDualBasisWith w ε`. -/
def IsAlmostSelfDualBasis (w : Module.Basis (Fin l) F E) : Prop :=
  ∃ ε : F, ε ≠ 0 ∧ IsAlmostSelfDualBasisWith w ε

/-- Definitional expansion of `IsAlmostSelfDualBasis`. -/
theorem isAlmostSelfDualBasis_def (w : Module.Basis (Fin l) F E) :
    IsAlmostSelfDualBasis w = (∃ ε : F, ε ≠ 0 ∧ IsAlmostSelfDualBasisWith w ε) := by
  rfl

/-- Simp characterization of `IsAlmostSelfDualBasis`. -/
@[simp, grind =]
theorem isAlmostSelfDualBasis_iff {w : Module.Basis (Fin l) F E} :
    IsAlmostSelfDualBasis w ↔ ∃ ε : F, ε ≠ 0 ∧ IsAlmostSelfDualBasisWith w ε := by
  exact Iff.rfl

/-- `IsAlmostSelfDualBasisWith w ε` is equivalent to
`IsAlmostOrthonormalBasis (Algebra.traceForm F E) w ε`. -/
theorem isAlmostSelfDualBasisWith_iff_isAlmostOrthonormalBasis_traceForm
    {w : Module.Basis (Fin l) F E} {ε : F} :
    IsAlmostSelfDualBasisWith w ε ↔ IsAlmostOrthonormalBasis (Algebra.traceForm F E) w ε := by
  rw [isAlmostSelfDualBasisWith_iff, isTraceOrthogonalBasis_iff, isAlmostOrthonormalBasis_iff]
  rfl

/-- `IsSelfDualBasis w` is equivalent to `IsOrthonormalBasis (Algebra.traceForm F E) w`. -/
theorem isSelfDualBasis_iff_isOrthonormalBasis_traceForm {w : Module.Basis (Fin l) F E} :
    IsSelfDualBasis w ↔ IsOrthonormalBasis (Algebra.traceForm F E) w := by
  rw [isSelfDualBasis_iff, isTraceOrthogonalBasis_iff, isOrthonormalBasis_iff]
  refine ⟨fun ⟨horth, hdiag⟩ i j ↦ ?_, fun hw ↦ ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩⟩
  · by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]; exact hdiag i
    · rw [ite_eq_right hij]; exact horth i j hij
  · simpa [hij] using hw i j
  · simpa using hw i i

/-- `IsAlmostSelfDualBasisWith w 1` is equivalent to `IsSelfDualBasis w`. -/
theorem isAlmostSelfDualBasisWith_one_iff {w : Module.Basis (Fin l) F E} :
    IsAlmostSelfDualBasisWith w 1 ↔ IsSelfDualBasis w := by
  rw [isAlmostSelfDualBasisWith_iff_isAlmostOrthonormalBasis_traceForm,
    isAlmostOrthonormalBasis_one_iff, isSelfDualBasis_iff_isOrthonormalBasis_traceForm]

/-- Every self-dual basis over a nontrivial base ring is an almost self-dual basis (`ε = 1`). -/
theorem IsSelfDualBasis.isAlmostSelfDualBasis [Nontrivial F] {w : Module.Basis (Fin l) F E}
    (hw : IsSelfDualBasis w) : IsAlmostSelfDualBasis w :=
  isAlmostSelfDualBasis_iff.mpr ⟨1, one_ne_zero, isAlmostSelfDualBasisWith_one_iff.mpr hw⟩

/-- Explicit two-element characterization of `IsAlmostSelfDualBasisWith` on `Fin 2`. -/
theorem isAlmostSelfDualBasisWith_fin_two_iff {w : Module.Basis (Fin 2) F E} {ε : F} :
    IsAlmostSelfDualBasisWith w ε ↔
      Algebra.trace F E (w 0 * w 1) = 0 ∧ Algebra.trace F E (w 1 * w 0) = 0 ∧
        Algebra.trace F E (w 0 * w 0) = 1 ∧ Algebra.trace F E (w 1 * w 1) = ε := by
  rw [isAlmostSelfDualBasisWith_iff, isTraceOrthogonalBasis_iff]
  refine ⟨fun ⟨horth, hinit, hlast⟩ ↦
    ⟨horth 0 1 (by decide), horth 1 0 (by decide), hinit 0 (by decide), hlast two_pos⟩,
    fun ⟨h01, h10, h00, h11⟩ ↦ ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun _ ↦ h11⟩⟩
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h01 | exact h10
  · fin_cases i
    · exact fun _ ↦ h00
    · intro hi; exact absurd hi (by decide)

/-- Explicit two-element characterization of `IsSelfDualBasis` on `Fin 2`. -/
theorem isSelfDualBasis_fin_two_iff {w : Module.Basis (Fin 2) F E} :
    IsSelfDualBasis w ↔
      Algebra.trace F E (w 0 * w 1) = 0 ∧ Algebra.trace F E (w 1 * w 0) = 0 ∧
        Algebra.trace F E (w 0 * w 0) = 1 ∧ Algebra.trace F E (w 1 * w 1) = 1 := by
  rw [← isAlmostSelfDualBasisWith_one_iff, isAlmostSelfDualBasisWith_fin_two_iff]

end CommRing

/-! #### Frobenius Moore matrix and determinant of the trace form -/

section FiniteFieldTrace
variable {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]

omit [Finite E] in
/-- The Frobenius Moore matrix `M_{j,i} = (w i) ^ (Nat.card F ^ j)` attached to a basis `w`. -/
noncomputable def frobeniusMooreMatrix {l : ℕ} (w : Module.Basis (Fin l) F E) :
    Matrix (Fin l) (Fin l) E :=
  Matrix.of fun j i : Fin l ↦ (w i) ^ (Nat.card F ^ j.1)

omit [Finite E] in
/-- Entrywise evaluation of `frobeniusMooreMatrix w`. -/
@[simp, grind =]
theorem frobeniusMooreMatrix_apply {l : ℕ} (w : Module.Basis (Fin l) F E) (j i : Fin l) :
    frobeniusMooreMatrix w j i = (w i) ^ (Nat.card F ^ j.1) := by
  rfl

private lemma traceForm_toMatrix_map_eq_transpose_mul_frobeniusMooreMatrix {l : ℕ}
    (w : Module.Basis (Fin l) F E) :
    ((Algebra.traceForm F E).toMatrix w).map (algebraMap F E) =
      (frobeniusMooreMatrix w).transpose * frobeniusMooreMatrix w := by
  let _ := Fintype.ofFinite E
  have hl : Module.finrank F E = l := by rw [Module.finrank_eq_card_basis w, Fintype.card_fin]
  ext i k; rw [Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply, Algebra.traceForm_apply,
    FiniteField.algebraMap_trace_eq_sum_pow, hl, ← Fin.sum_univ_eq_sum_range, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [frobeniusMooreMatrix_apply, Matrix.transpose_apply, mul_pow]

/-- Action of `finRotate l` on the rows of `frobeniusMooreMatrix w`. -/
theorem frobeniusMooreMatrix_finRotate {l : ℕ} (w : Module.Basis (Fin l) F E)
    (j i : Fin l) :
    frobeniusMooreMatrix w (finRotate l j) i = (frobeniusMooreMatrix w j i) ^ Nat.card F := by
  let _ := Fintype.ofFinite E
  have hl : Module.finrank F E = l := by rw [Module.finrank_eq_card_basis w, Fintype.card_fin]
  have hcardE : Fintype.card E = Nat.card F ^ l := by
    rw [← hl, ← Nat.card_eq_fintype_card]; exact Module.natCard_eq_pow_finrank
  rcases l with _ | m
  · exact j.elim0
  · simp only [frobeniusMooreMatrix_apply, ← pow_mul, ← pow_succ, coe_finRotate]
    split_ifs with hlast
    · have hj : j.1 + 1 = m + 1 := by rw [Fin.ext_iff, Fin.val_last] at hlast; omega
      rw [hj, pow_zero, pow_one, ← hcardE, FiniteField.pow_card]
    · rfl

/-- Action of `(finRotate l) ^ r` on the rows of `frobeniusMooreMatrix w`. -/
theorem frobeniusMooreMatrix_finRotate_pow {l : ℕ} (w : Module.Basis (Fin l) F E) (r : ℕ)
    (j i : Fin l) :
    frobeniusMooreMatrix w (((finRotate l) ^ r) j) i =
      (frobeniusMooreMatrix w j i) ^ (Nat.card F ^ r) := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, frobeniusMooreMatrix_finRotate, ih, ← pow_mul, ← pow_succ]

/-- The image of `((Algebra.traceForm F E).toMatrix w).det` in `E` equals
`(frobeniusMooreMatrix w).det ^ 2`. -/
theorem algebraMap_det_traceForm_toMatrix {l : ℕ} (w : Module.Basis (Fin l) F E) :
    algebraMap F E ((Algebra.traceForm F E).toMatrix w).det =
      (frobeniusMooreMatrix w).det ^ 2 := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply,
    traceForm_toMatrix_map_eq_transpose_mul_frobeniusMooreMatrix, Matrix.det_mul,
    Matrix.det_transpose, sq]

variable [Finite F]

private lemma det_frobeniusMooreMatrix_pow_card {l : ℕ} (w : Module.Basis (Fin l) F E) :
    (frobeniusMooreMatrix w).det ^ Nat.card F =
      (-1 : E) ^ (l - 1) * (frobeniusMooreMatrix w).det := by
  let _ := Fintype.ofFinite F
  have hmap : (frobeniusMooreMatrix w).map (FiniteField.frobeniusAlgHom F E : E →+* E) =
      (frobeniusMooreMatrix w).submatrix (finRotate l) id := Matrix.ext fun j i ↦ by
    simpa [FiniteField.coe_frobeniusAlgHom] using (frobeniusMooreMatrix_finRotate w j i).symm
  have h1 : (frobeniusMooreMatrix w).det ^ Nat.card F =
      ((frobeniusMooreMatrix w).map (FiniteField.frobeniusAlgHom F E : E →+* E)).det := by
    rw [Nat.card_eq_fintype_card,
      ← FiniteField.frobeniusAlgHom_apply F E (frobeniusMooreMatrix w).det,
      ← AlgHom.coe_toRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
  rw [h1, hmap, Matrix.det_permute, sign_finRotate]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Over a finite field `F`, for any basis `w : Module.Basis (Fin l) F E` of an odd-degree
extension `E / F` (`Odd l`), `((Algebra.traceForm F E).toMatrix w).det` is a square in `F`. -/
theorem isSquare_det_traceForm_of_odd {l : ℕ} (w : Module.Basis (Fin l) F E) (hl : Odd l) :
    IsSquare ((Algebra.traceForm F E).toMatrix w).det := by
  have hpow := det_frobeniusMooreMatrix_pow_card w
  rw [(Odd.tsub_odd hl odd_one).neg_one_pow, one_mul] at hpow
  obtain ⟨s, hs⟩ := (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap
    (frobeniusMooreMatrix w).det).mp hpow
  exact ⟨s, (algebraMap F E).injective
    (by rw [map_mul, hs, ← sq, algebraMap_det_traceForm_toMatrix])⟩

/-- Over a finite field `F` of odd characteristic (`ringChar F ≠ 2`), for any basis
`w : Module.Basis (Fin l) F E` of an even-degree extension `E / F` (`Even l`), the Gram determinant
`((Algebra.traceForm F E).toMatrix w).det` is a non-square in `F`. -/
theorem not_isSquare_det_traceForm_of_even {l : ℕ} (w : Module.Basis (Fin l) F E)
    (hchar : ringChar F ≠ 2) (hl : Even l) :
    ¬ IsSquare ((Algebra.traceForm F E).toMatrix w).det := by
  have : FiniteDimensional F E := w.finiteDimensional_of_finite
  have hl_pos : 0 < l := by
    have : 0 < Module.finrank F E := Module.finrank_pos
    rwa [Module.finrank_eq_card_basis w, Fintype.card_fin] at this
  have hodd : Odd (l - 1) := by rcases hl with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hpow := det_frobeniusMooreMatrix_pow_card w
  rw [hodd.neg_one_pow, neg_one_mul] at hpow; rintro ⟨s, hs⟩
  have hsq : (frobeniusMooreMatrix w).det ^ 2 = (algebraMap F E s) ^ 2 := by
    rw [← algebraMap_det_traceForm_toMatrix, hs, map_mul, sq]
  have hmem : (frobeniusMooreMatrix w).det ∈ Set.range (algebraMap F E) :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).elim (fun h ↦ ⟨s, h.symm⟩)
      (fun h ↦ ⟨-s, by rw [map_neg, h]⟩)
  rw [(TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap _).mpr hmem] at hpow
  have h2det : (2 : E) * (frobeniusMooreMatrix w).det = 0 := by linear_combination hpow
  have h2ne : (2 : E) ≠ 0 := by
    rw [← map_ofNat (algebraMap F E) 2]
    exact (map_ne_zero_iff _ (algebraMap F E).injective).mpr (Ring.two_ne_zero hchar)
  have hdet0 : (frobeniusMooreMatrix w).det = 0 := (mul_eq_zero.mp h2det).resolve_left h2ne
  exact ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero w).mp (traceForm_nondegenerate F E))
    ((algebraMap F E).injective (by rw [algebraMap_det_traceForm_toMatrix, hdet0,
      zero_pow two_ne_zero, map_zero]))

/-- Over a finite field `F` of odd characteristic (`ringChar F ≠ 2`), the Gram determinant of
`Algebra.traceForm F E` in any basis `w : Module.Basis (Fin l) F E` is a square in `F` iff
`Odd l`. -/
theorem isSquare_det_traceForm_iff_odd {l : ℕ} (w : Module.Basis (Fin l) F E)
    (hchar : ringChar F ≠ 2) :
    IsSquare ((Algebra.traceForm F E).toMatrix w).det ↔ Odd l :=
  ⟨fun hsq ↦ (Nat.even_or_odd l).elim
    (fun he ↦ (not_isSquare_det_traceForm_of_even w hchar he hsq).elim) id,
    isSquare_det_traceForm_of_odd w⟩

omit [Finite F] in
private lemma trace_sq_char_two [CharP F 2] (x : E) :
    Algebra.trace F E (x ^ 2) = (Algebra.trace F E x) ^ 2 := by
  let _ := Fintype.ofFinite E
  have : CharP E 2 :=
    (RingHom.charP_iff (algebraMap F E) (algebraMap F E).injective 2).mp inferInstance
  apply (algebraMap F E).injective
  calc algebraMap F E (Algebra.trace F E (x ^ 2))
      = ∑ i ∈ Finset.range (Module.finrank F E), (x ^ 2) ^ (Nat.card F ^ i) :=
        FiniteField.algebraMap_trace_eq_sum_pow (K := F) (L := E) (x ^ 2)
    _ = ∑ i ∈ Finset.range (Module.finrank F E), frobenius E 2 (x ^ (Nat.card F ^ i)) :=
        Finset.sum_congr rfl fun i _ ↦ by simp only [frobenius_def, ← pow_mul, mul_comm 2]
    _ = frobenius E 2 (∑ i ∈ Finset.range (Module.finrank F E), x ^ (Nat.card F ^ i)) :=
        (map_sum (frobenius E 2) _ _).symm
    _ = algebraMap F E ((Algebra.trace F E x) ^ 2) := by
        rw [frobenius_def, ← FiniteField.algebraMap_trace_eq_sum_pow (K := F) (L := E) x, map_pow]

omit [Finite F] in
private lemma not_isAlt_traceForm_of_char_two [CharP F 2] :
    ¬ (Algebra.traceForm F E).IsAlt := by
  intro halt; obtain ⟨x, hx⟩ := FiniteField.trace_surjective (K := F) (L := E) 1
  have h0 : Algebra.trace F E (x ^ 2) = 0 := by simpa [Algebra.traceForm_apply, sq] using halt x
  rw [trace_sq_char_two, hx, one_pow] at h0; exact one_ne_zero h0

/-- In characteristic `2`, every finite extension of finite fields `E / F` admits a self-dual
basis. -/
theorem exists_isSelfDualBasis_of_char_two (hchar : ringChar F = 2) :
    ∃ w : Module.Basis (Fin (Module.finrank F E)) F E, IsSelfDualBasis w := by
  let _ := Fintype.ofFinite F; have : CharP F 2 := ringChar.of_eq hchar
  obtain ⟨w, hw⟩ := (Algebra.traceForm_isSymm F).exists_basis_toMatrix_eq_one
    (FiniteField.isSquare_of_char_two hchar) (traceForm_nondegenerate F E)
    (fun halt ↦ (not_isAlt_traceForm_of_char_two halt).elim)
  exact ⟨w, isSelfDualBasis_iff_isOrthonormalBasis_traceForm.mpr
    (isOrthonormalBasis_iff_toMatrix_eq_one.mpr hw)⟩

/-- In odd characteristic (`ringChar F ≠ 2`), when `Odd (Module.finrank F E)`, `E / F` admits a
self-dual basis. -/
theorem exists_isSelfDualBasis_of_odd_finrank (hchar : ringChar F ≠ 2)
    (hl : Odd (Module.finrank F E)) :
    ∃ w : Module.Basis (Fin (Module.finrank F E)) F E, IsSelfDualBasis w := by
  let _ := Fintype.ofFinite F
  have : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hchar)
  obtain ⟨ε, hε⟩ := FiniteField.exists_nonsquare hchar
  obtain ⟨w, ⟨hw, _⟩ | ⟨_, hnsq⟩⟩ := exists_almostOrthonormalBasis_one_or_nonsquare
    (Algebra.traceForm F E) (Algebra.traceForm_isSymm F) (traceForm_nondegenerate F E) hε
  · exact ⟨w, isSelfDualBasis_iff_isOrthonormalBasis_traceForm.mpr hw⟩
  · exact (hnsq (isSquare_det_traceForm_of_odd (Module.finBasis F E) hl)).elim

/-- In odd characteristic (`ringChar F ≠ 2`), when `Even (Module.finrank F E)`, for every
non-square `ε : F`, `E / F` admits an almost self-dual basis with last trace value `ε`. -/
theorem exists_isAlmostSelfDualBasisWith_of_even (hchar : ringChar F ≠ 2)
    (hl : Even (Module.finrank F E)) {ε : F} (hε : ¬ IsSquare ε) :
    ∃ w : Module.Basis (Fin (Module.finrank F E)) F E, IsAlmostSelfDualBasisWith w ε := by
  have : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hchar)
  obtain ⟨w, ⟨_, hsq⟩ | ⟨hw, _⟩⟩ := exists_almostOrthonormalBasis_one_or_nonsquare
    (Algebra.traceForm F E) (Algebra.traceForm_isSymm F) (traceForm_nondegenerate F E) hε
  · exact (not_isSquare_det_traceForm_of_even (Module.finBasis F E) hchar hl hsq).elim
  · exact ⟨w, isAlmostSelfDualBasisWith_iff_isAlmostOrthonormalBasis_traceForm.mpr hw⟩

variable (F E) in
/-- **Existence of an almost self-dual basis for every finite field extension**. -/
theorem exists_isAlmostSelfDualBasis :
    ∃ w : Module.Basis (Fin (Module.finrank F E)) F E, IsAlmostSelfDualBasis w := by
  let _ := Fintype.ofFinite F
  by_cases hchar : ringChar F = 2
  · obtain ⟨w, hw⟩ := exists_isSelfDualBasis_of_char_two (F := F) (E := E) hchar
    exact ⟨w, hw.isAlmostSelfDualBasis⟩
  · rcases Nat.even_or_odd (Module.finrank F E) with heven | hodd
    · obtain ⟨ε, hε⟩ := FiniteField.exists_nonsquare hchar
      obtain ⟨w, hw⟩ := exists_isAlmostSelfDualBasisWith_of_even hchar heven hε
      exact ⟨w, isAlmostSelfDualBasis_iff.mpr ⟨ε, by rintro rfl; exact hε .zero, hw⟩⟩
    · obtain ⟨w, hw⟩ := exists_isSelfDualBasis_of_odd_finrank hchar hodd
      exact ⟨w, hw.isAlmostSelfDualBasis⟩

variable (F E) in
/-- **Necessary and sufficient criterion for the existence of a self-dual basis**. -/
theorem exists_isSelfDualBasis_iff :
    (∃ w : Module.Basis (Fin (Module.finrank F E)) F E, IsSelfDualBasis w) ↔
      (ringChar F = 2 ∨ (ringChar F ≠ 2 ∧ Odd (Module.finrank F E))) := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun h ↦ h.elim exists_isSelfDualBasis_of_char_two
    fun ⟨hc, ho⟩ ↦ exists_isSelfDualBasis_of_odd_finrank hc ho⟩
  by_cases hchar : ringChar F = 2
  · exact Or.inl hchar
  · refine Or.inr ⟨hchar, (isSquare_det_traceForm_iff_odd w hchar).mp ?_⟩
    rw [(isSelfDualBasis_iff_isOrthonormalBasis_traceForm.mp hw).det_toMatrix]; exact IsSquare.one

end FiniteFieldTrace
end Papers.arxiv_2603_06309

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A dynamic point of view on
   universality for random matrices over finite local rings", arXiv:2609.10894v1,
   https://arxiv.org/abs/2609.10894v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2609_10894.FiniteGroupFourierTV
public import Papers.arxiv_2609_10894.LocalRingCokernel

/-!
# Bordered Matrices and Unitriangular Schur Compression

Bordered `(n + 1) × (m + 1)` matrices, elementary upper-unitriangular elimination matrices
under the transposed two-sided action $T^{\mathsf{T}} \backslash \mathrm{Mat} / T$, and
Schur-complement pivot compression onto $(I^c, J^c, R)$.

## Main declarations

* `Papers.arxiv_2609_10894.borderMat`, `Papers.arxiv_2609_10894.borderElimMat`,
  `Papers.arxiv_2609_10894.isUpperUnitriangular_borderElimMat`,
  `Papers.arxiv_2609_10894.unitriangularAction_borderElim_borderMat`: bordered matrices and the
  exact `Lᵀ * M * U` elimination formula.
* `Papers.arxiv_2609_10894.schurCompress`, `Papers.arxiv_2609_10894.schurEmbed`,
  `Papers.arxiv_2609_10894.schurOrbitMap`, `Papers.arxiv_2609_10894.schurEquiv`:
  Schur compression map onto `(Iᶜ, Jᶜ, R)` and its fiber bijection.
* `Papers.arxiv_2609_10894.unitriangularOrbitMap_borderMat_eq_schurOrbitMap`,
  `Papers.arxiv_2609_10894.uniformFinMeasure_map_schurCompress`: pivot reduction of
  unitriangular orbits and preservation of the uniform distribution.

## Source correspondence

* Supports the border-pivot Schur compression in Section 2 of
  Nikita Lvov, *A dynamic point of view on universality for random matrices over finite local
  rings* (`arXiv:2609.10894v1`).

## Formalization Notes

* The left unitriangular factor in `unitriangularOrbitMap` acts by transpose (`Lᵀ M U`) so that
  `unitriangularAction_borderElim_borderMat` preserves the top-left `n × m` block `M`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2609_10894

/-! ### 1. Bordered matrices and unitriangular elimination -/

section BorderSchur

/-- Bordered `(n + 1) × (m + 1)` matrix formed by adjoining right column `v`, bottom row `w`,
and bottom-right corner `c` to an `n × m` matrix `M`. -/
@[expose]
def borderMat {R : Type*} {n m : ℕ} (M : Matrix (Fin n) (Fin m) R) (v : Fin n → R)
    (w : Fin m → R) (c : R) : Matrix (Fin (n + 1)) (Fin (m + 1)) R :=
  Matrix.of (Fin.lastCases (Fin.lastCases c w) (fun i ↦ Fin.lastCases (v i) (M i)))

/-- Definitional unfolding of `borderMat`. -/
theorem borderMat_def {R : Type*} {n m : ℕ} (M : Matrix (Fin n) (Fin m) R) (v : Fin n → R)
    (w : Fin m → R) (c : R) :
    borderMat M v w c =
      Matrix.of (Fin.lastCases (Fin.lastCases c w) (fun i ↦ Fin.lastCases (v i) (M i))) :=
  rfl

@[simp, grind =]
theorem borderMat_castSucc_castSucc {R : Type*} {n m : ℕ} (M : Matrix (Fin n) (Fin m) R)
    (v : Fin n → R) (w : Fin m → R) (c : R) (i : Fin n) (j : Fin m) :
    borderMat M v w c i.castSucc j.castSucc = M i j := by
  simp [borderMat_def]

@[simp, grind =]
theorem borderMat_castSucc_last {R : Type*} {n m : ℕ} (M : Matrix (Fin n) (Fin m) R)
    (v : Fin n → R) (w : Fin m → R) (c : R) (i : Fin n) :
    borderMat M v w c i.castSucc (Fin.last m) = v i := by
  simp [borderMat_def]

@[simp, grind =]
theorem borderMat_last_castSucc {R : Type*} {n m : ℕ} (M : Matrix (Fin n) (Fin m) R)
    (v : Fin n → R) (w : Fin m → R) (c : R) (j : Fin m) :
    borderMat M v w c (Fin.last n) j.castSucc = w j := by
  simp [borderMat_def]

@[simp, grind =]
theorem borderMat_last_last {R : Type*} {n m : ℕ} (M : Matrix (Fin n) (Fin m) R)
    (v : Fin n → R) (w : Fin m → R) (c : R) :
    borderMat M v w c (Fin.last n) (Fin.last m) = c := by
  simp [borderMat_def]

/-- Elementary upper-unitriangular `(n + 1) × (n + 1)` elimination matrix with top-right column
`α : Fin n → R` and bottom row `(0, ..., 0, 1)`. -/
@[expose]
def borderElimMat {R : Type*} [Zero R] [One R] {n : ℕ} (α : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of (Fin.lastCases (fun j ↦ Fin.lastCases 1 (fun _ ↦ 0) j)
    (fun i j ↦ Fin.lastCases (α i) (fun j' ↦ if i = j' then 1 else 0) j))

@[simp, grind =]
theorem borderElimMat_castSucc_castSucc {R : Type*} [Zero R] [One R] {n : ℕ}
    (α : Fin n → R) (i j : Fin n) :
    borderElimMat α i.castSucc j.castSucc = if i = j then 1 else 0 := by
  simp [borderElimMat]

@[simp, grind =]
theorem borderElimMat_castSucc_last {R : Type*} [Zero R] [One R] {n : ℕ}
    (α : Fin n → R) (i : Fin n) :
    borderElimMat α i.castSucc (Fin.last n) = α i := by
  simp [borderElimMat]

@[simp, grind =]
theorem borderElimMat_last_castSucc {R : Type*} [Zero R] [One R] {n : ℕ}
    (α : Fin n → R) (j : Fin n) :
    borderElimMat α (Fin.last n) j.castSucc = 0 := by
  simp [borderElimMat]

@[simp, grind =]
theorem borderElimMat_last_last {R : Type*} [Zero R] [One R] {n : ℕ} (α : Fin n → R) :
    borderElimMat α (Fin.last n) (Fin.last n) = 1 := by
  simp [borderElimMat]

/-- `borderElimMat α` is upper unitriangular for every `α : Fin n → R`. -/
theorem isUpperUnitriangular_borderElimMat {R : Type*} [Zero R] [One R] {n : ℕ}
    (α : Fin n → R) : (borderElimMat α).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨?_, fun r ↦ Fin.lastCases (by simp) (fun i ↦ by simp) r⟩
  intro r c hlt
  revert c hlt
  refine Fin.lastCases ?_ (fun i ↦ ?_) r
  · refine Fin.lastCases (fun hlt ↦ absurd hlt (lt_irrefl _)) (fun j _ ↦ by simp)
  · refine Fin.lastCases (fun hlt ↦ absurd hlt (not_lt.mpr (Fin.le_last _))) (fun j hlt ↦ ?_)
    have hji : j < i := Fin.castSucc_lt_castSucc_iff.mp hlt
    simp [ne_of_gt hji]

/-- Exact `Tᵀ \ Mat / T` border-elimination identity for `unitriangularAction`. -/
theorem unitriangularAction_borderElim_borderMat {R : Type*} [CommRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (v α : Fin n → R) (w β : Fin m → R) (c : R) :
    unitriangularAction (borderElimMat α) (borderElimMat β) (borderMat M v w c) =
      borderMat M (v + M *ᵥ β) (w + M.transpose *ᵥ α)
        (c + dotProduct α v + dotProduct w β + dotProduct α (M *ᵥ β)) := by
  rw [unitriangularAction_def]
  have hmul_left : ∀ (i : Fin n) (k : Fin (m + 1)),
      ((borderElimMat α).transpose * borderMat M v w c) i.castSucc k =
        borderMat M v w c i.castSucc k := fun i k ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp [Matrix.transpose_apply]
  have hmul_last : ∀ (k : Fin (m + 1)),
      ((borderElimMat α).transpose * borderMat M v w c) (Fin.last n) k =
        (∑ l : Fin n, α l * borderMat M v w c l.castSucc k) +
          borderMat M v w c (Fin.last n) k := fun k ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp [Matrix.transpose_apply]
  ext r c'
  refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) c'
  · rw [borderMat_last_last, Matrix.mul_apply, Fin.sum_univ_castSucc, hmul_last (Fin.last m)]
    simp only [hmul_last, borderMat_castSucc_castSucc, borderMat_last_castSucc,
      borderMat_castSucc_last, borderMat_last_last, borderElimMat_castSucc_last,
      borderElimMat_last_last, mul_one]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, add_mul, Finset.sum_mul,
      Finset.sum_add_distrib, mul_assoc]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j x ↦ α x * (M x j * β j))]
    ring
  · rw [borderMat_last_castSucc, Matrix.mul_apply, Fin.sum_univ_castSucc, Finset.sum_eq_single j]
    · simp only [hmul_last, borderMat_castSucc_castSucc, borderMat_last_castSucc,
        borderElimMat_castSucc_castSucc, ↓reduceIte, mul_one, borderElimMat_last_castSucc,
        mul_zero, add_zero, Pi.add_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · intro k _ hk; simp [hk]
    · intro hk; exact absurd (Finset.mem_univ j) hk
  · rw [borderMat_castSucc_last, Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp_rw [hmul_left, borderMat_castSucc_castSucc, borderMat_castSucc_last,
      borderElimMat_castSucc_last, borderElimMat_last_last, mul_one]
    simp [Matrix.mulVec, dotProduct, add_comm]
  · rw [borderMat_castSucc_castSucc, Matrix.mul_apply, Fin.sum_univ_castSucc,
      Finset.sum_eq_single j]
    · simp [hmul_left]
    · intro k _ hk; simp [hk]
    · intro hk; exact absurd (Finset.mem_univ j) hk

/-! ### 2. Schur compression and uniform pushforward -/

section SchurCompression

variable {R : Type*} [CommRing R] {n m r : ℕ}

/-- Compressed border state on `(Iᶜ, Jᶜ, R)` obtained by Schur-eliminating `M.submatrix I J`. -/
@[expose]
noncomputable def schurCompress (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n)
    (J : Fin r ↪ Fin m) (x : (Fin n → R) × (Fin m → R) × R) :
    ({i : Fin n // i ∉ Set.range I} → R) × ({j : Fin m // j ∉ Set.range J} → R) × R :=
  let v := x.1; let w := x.2.1; let c := x.2.2
  let Ainv := (M.submatrix I J)⁻¹
  let u := Ainv *ᵥ (v ∘ I)
  let t := Ainv.transpose *ᵥ (w ∘ J)
  (fun i ↦ v i.1 - ∑ l : Fin r, M i.1 (J l) * u l,
   fun j ↦ w j.1 - ∑ k : Fin r, M (I k) j.1 * t k,
   c - dotProduct (w ∘ J) u)

/-- Definitional unfolding of `schurCompress`. -/
theorem schurCompress_def (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n)
    (J : Fin r ↪ Fin m) (x : (Fin n → R) × (Fin m → R) × R) :
    schurCompress M I J x =
      (fun i ↦ x.1 i.1 - ∑ l : Fin r, M i.1 (J l) * ((M.submatrix I J)⁻¹ *ᵥ (x.1 ∘ I)) l,
       fun j ↦ x.2.1 j.1 -
         ∑ k : Fin r, M (I k) j.1 * ((M.submatrix I J)⁻¹.transpose *ᵥ (x.2.1 ∘ J)) k,
       x.2.2 - dotProduct (x.2.1 ∘ J) ((M.submatrix I J)⁻¹ *ᵥ (x.1 ∘ I))) :=
  rfl

/-- First component of `schurCompress`. -/
@[simp, grind =]
theorem schurCompress_fst (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n)
    (J : Fin r ↪ Fin m) (v : Fin n → R) (w : Fin m → R) (c : R)
    (i : {i : Fin n // i ∉ Set.range I}) :
    (schurCompress M I J (v, w, c)).1 i =
      v i.1 - ∑ l : Fin r, M i.1 (J l) * ((M.submatrix I J)⁻¹ *ᵥ (v ∘ I)) l :=
  rfl

/-- Second component of `schurCompress`. -/
@[simp, grind =]
theorem schurCompress_snd_fst (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n)
    (J : Fin r ↪ Fin m) (v : Fin n → R) (w : Fin m → R) (c : R)
    (j : {j : Fin m // j ∉ Set.range J}) :
    (schurCompress M I J (v, w, c)).2.1 j =
      w j.1 - ∑ k : Fin r, M (I k) j.1 * ((M.submatrix I J)⁻¹.transpose *ᵥ (w ∘ J)) k :=
  rfl

/-- Corner component of `schurCompress`. -/
@[simp, grind =]
theorem schurCompress_snd_snd (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n)
    (J : Fin r ↪ Fin m) (v : Fin n → R) (w : Fin m → R) (c : R) :
    (schurCompress M I J (v, w, c)).2.2 =
      c - dotProduct (w ∘ J) ((M.submatrix I J)⁻¹ *ᵥ (v ∘ I)) :=
  rfl

/-- Re-embed a compressed border tuple back into `(Fin n → R) × (Fin m → R) × R` with zeros on
`Set.range I` and `Set.range J`. -/
@[expose]
noncomputable def schurEmbed (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m)
    (y : ({i : Fin n // i ∉ Set.range I} → R) × ({j : Fin m // j ∉ Set.range J} → R) × R) :
    (Fin n → R) × (Fin m → R) × R :=
  (fun i ↦ @dite R (i ∈ Set.range I) (Classical.propDecidable _)
      (fun _ ↦ 0) (fun hi ↦ y.1 ⟨i, hi⟩),
   fun j ↦ @dite R (j ∈ Set.range J) (Classical.propDecidable _)
      (fun _ ↦ 0) (fun hj ↦ y.2.1 ⟨j, hj⟩),
   y.2.2)

@[simp]
private lemma schurEmbed_fst_mem (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m)
    (y : ({i : Fin n // i ∉ Set.range I} → R) × ({j : Fin m // j ∉ Set.range J} → R) × R)
    (k : Fin r) : (schurEmbed I J y).1 (I k) = 0 := by
  dsimp only [schurEmbed]
  exact dite_eq_left (Set.mem_range_self k)

@[simp]
private lemma schurEmbed_fst_notMem (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m)
    (y : ({i : Fin n // i ∉ Set.range I} → R) × ({j : Fin m // j ∉ Set.range J} → R) × R)
    {i : Fin n} (hi : i ∉ Set.range I) : (schurEmbed I J y).1 i = y.1 ⟨i, hi⟩ := by
  dsimp only [schurEmbed]
  exact dite_eq_right hi

@[simp]
private lemma schurEmbed_snd_fst_mem (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m)
    (y : ({i : Fin n // i ∉ Set.range I} → R) × ({j : Fin m // j ∉ Set.range J} → R) × R)
    (l : Fin r) : (schurEmbed I J y).2.1 (J l) = 0 := by
  dsimp only [schurEmbed]
  exact dite_eq_left (Set.mem_range_self l)

@[simp]
private lemma schurEmbed_snd_fst_notMem (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m)
    (y : ({i : Fin n // i ∉ Set.range I} → R) × ({j : Fin m // j ∉ Set.range J} → R) × R)
    {j : Fin m} (hj : j ∉ Set.range J) : (schurEmbed I J y).2.1 j = y.2.1 ⟨j, hj⟩ := by
  dsimp only [schurEmbed]
  exact dite_eq_right hj

/-- Map sending a compressed border tuple on `(Iᶜ, Jᶜ, R)` to its `UnitriangularOrbit`. -/
@[expose]
noncomputable def schurOrbitMap (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n)
    (J : Fin r ↪ Fin m)
    (y : ({i : Fin n // i ∉ Set.range I} → R) × ({j : Fin m // j ∉ Set.range J} → R) × R) :
    UnitriangularOrbit R (n + 1) (m + 1) :=
  let p := schurEmbed I J y
  unitriangularOrbitMap (borderMat M p.1 p.2.1 p.2.2)

/-- Definitional unfolding of `schurOrbitMap`. -/
theorem schurOrbitMap_def (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n)
    (J : Fin r ↪ Fin m)
    (y : ({i : Fin n // i ∉ Set.range I} → R) × ({j : Fin m // j ∉ Set.range J} → R) × R) :
    schurOrbitMap M I J y =
      let p := schurEmbed I J y
      unitriangularOrbitMap (borderMat M p.1 p.2.1 p.2.2) :=
  rfl

private lemma sum_extend_embedding {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (f : β → R) (g : α → R) :
    (∑ b : β, f b * Function.extend e g 0 b) = ∑ a : α, f (e a) * g a := by
  classical
  have hsub : ∀ b ∈ (Finset.univ : Finset β),
      b ∉ Finset.univ.image e → f b * Function.extend e g 0 b = 0 := by
    intro b _ hb
    have hnr : b ∉ Set.range e := fun ⟨a, ha⟩ ↦
      hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
    rw [Function.extend_apply' _ _ _ hnr, Pi.zero_apply, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) hsub,
    Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [e.injective.extend_apply]

/-- Pivot reduction (a): when `M.submatrix I J` is invertible, `unitriangularOrbitMap` of
`borderMat M v w c` factors through `schurCompress M I J (v, w, c)`. -/
theorem unitriangularOrbitMap_borderMat_eq_schurOrbitMap (M : Matrix (Fin n) (Fin m) R)
    (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m) (hIJ : IsUnit (M.submatrix I J))
    (v : Fin n → R) (w : Fin m → R) (c : R) :
    unitriangularOrbitMap (borderMat M v w c) =
      schurOrbitMap M I J (schurCompress M I J (v, w, c)) := by
  classical
  have hdet : IsUnit (M.submatrix I J).det := (Matrix.isUnit_iff_isUnit_det _).mp hIJ
  set A := M.submatrix I J
  set Ainv := A⁻¹
  have hmul : A * Ainv = 1 := Matrix.mul_nonsing_inv A hdet
  have hmul' : Ainv * A = 1 := Matrix.nonsing_inv_mul A hdet
  set α₀ : Fin r → R := -(Ainv.transpose *ᵥ (w ∘ J))
  set β₀ : Fin r → R := -(Ainv *ᵥ (v ∘ I))
  set α : Fin n → R := Function.extend I α₀ 0
  set β : Fin m → R := Function.extend J β₀ 0
  have hv_zero : ∀ k : Fin r, (v + M *ᵥ β) (I k) = 0 := fun k ↦ by
    have hMv : (M *ᵥ β) (I k) = -(v (I k)) := by
      change (∑ j : Fin m, M (I k) j * Function.extend J β₀ 0 j) = -(v (I k))
      rw [sum_extend_embedding J (fun j ↦ M (I k) j) β₀]
      change (A *ᵥ β₀) k = -(v (I k))
      rw [show β₀ = -(Ainv *ᵥ (v ∘ I)) from rfl, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        hmul, Matrix.one_mulVec, Pi.neg_apply, Function.comp_apply]
    simp [Pi.add_apply, hMv]
  have hw_zero : ∀ l : Fin r, (w + M.transpose *ᵥ α) (J l) = 0 := fun l ↦ by
    have hMw : (M.transpose *ᵥ α) (J l) = -(w (J l)) := by
      change (∑ i : Fin n, M i (J l) * Function.extend I α₀ 0 i) = -(w (J l))
      rw [sum_extend_embedding I (fun i ↦ M i (J l)) α₀]
      change (A.transpose *ᵥ α₀) l = -(w (J l))
      rw [show α₀ = -(Ainv.transpose *ᵥ (w ∘ J)) from rfl, Matrix.mulVec_neg,
        Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hmul', Matrix.transpose_one,
        Matrix.one_mulVec, Pi.neg_apply, Function.comp_apply]
    simp [Pi.add_apply, hMw]
  have hc_eq : c + dotProduct α v + dotProduct w β + dotProduct α (M *ᵥ β) =
      (schurCompress M I J (v, w, c)).2.2 := by
    have hα_cancel : dotProduct α (v + M *ᵥ β) = 0 := by
      have h1 : dotProduct α (v + M *ᵥ β) =
          ∑ i : Fin n, (v + M *ᵥ β) i * Function.extend I α₀ 0 i := by
        simp [dotProduct, mul_comm, α]
      rw [h1, sum_extend_embedding]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hv_zero k, zero_mul]
    have hwβ : dotProduct w β = -(dotProduct (w ∘ J) (Ainv *ᵥ (v ∘ I))) := by
      change (∑ j : Fin m, w j * Function.extend J β₀ 0 j) = _
      rw [sum_extend_embedding]; simp [dotProduct, β₀, Finset.sum_neg_distrib]
    have hsplit : dotProduct α v + dotProduct α (M *ᵥ β) = dotProduct α (v + M *ᵥ β) := by
      simp [dotProduct, mul_add, Finset.sum_add_distrib]
    rw [schurCompress_snd_snd]
    calc c + dotProduct α v + dotProduct w β + dotProduct α (M *ᵥ β)
        = c + (dotProduct α v + dotProduct α (M *ᵥ β)) + dotProduct w β := by ring
      _ = c + dotProduct α (v + M *ᵥ β) + dotProduct w β := by rw [hsplit]
      _ = c - dotProduct (w ∘ J) (Ainv *ᵥ (v ∘ I)) := by rw [hα_cancel, hwβ]; ring
  have hv_eq : v + M *ᵥ β = (schurEmbed I J (schurCompress M I J (v, w, c))).1 := by
    ext i
    by_cases hi : i ∈ Set.range I
    · obtain ⟨k, rfl⟩ := hi
      rw [schurEmbed_fst_mem, hv_zero k]
    · rw [schurEmbed_fst_notMem I J _ hi, schurCompress_fst, Pi.add_apply]
      change v i + ∑ j : Fin m, M i j * Function.extend J β₀ 0 j =
        v i - ∑ l : Fin r, M i (J l) * (Ainv *ᵥ (v ∘ I)) l
      rw [sum_extend_embedding J (fun j ↦ M i j) β₀]
      simp [β₀, sub_eq_add_neg, Finset.sum_neg_distrib]
  have hw_eq : w + M.transpose *ᵥ α = (schurEmbed I J (schurCompress M I J (v, w, c))).2.1 := by
    ext j
    by_cases hj : j ∈ Set.range J
    · obtain ⟨l, rfl⟩ := hj
      rw [schurEmbed_snd_fst_mem, hw_zero l]
    · rw [schurEmbed_snd_fst_notMem I J _ hj, schurCompress_snd_fst, Pi.add_apply]
      change w j + ∑ i : Fin n, M i j * Function.extend I α₀ 0 i =
        w j - ∑ k : Fin r, M (I k) j * (Ainv.transpose *ᵥ (w ∘ J)) k
      rw [sum_extend_embedding I (fun i ↦ M i j) α₀]
      simp [α₀, sub_eq_add_neg, Finset.sum_neg_distrib]
  have hact := unitriangularAction_borderElim_borderMat M v α w β c
  rw [hv_eq, hw_eq, hc_eq] at hact
  have horb := unitriangularOrbitMap_action
    (isUpperUnitriangular_borderElimMat α) (isUpperUnitriangular_borderElimMat β)
    (borderMat M v w c)
  rw [hact] at horb
  exact horb.symm

private noncomputable def schurInvFun (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n)
    (J : Fin r ↪ Fin m)
    (y : (({i : Fin n // i ∉ Set.range I} → R) × ({j : Fin m // j ∉ Set.range J} → R) × R) ×
      ((Fin r → R) × (Fin r → R))) :
    (Fin n → R) × (Fin m → R) × R :=
  let Ainv := (M.submatrix I J)⁻¹
  let u := Ainv *ᵥ y.2.1
  let t := Ainv.transpose *ᵥ y.2.2
  (fun i ↦ @dite R (i ∈ Set.range I) (Classical.propDecidable _)
      (fun hi ↦ y.2.1 (Classical.choose hi))
      (fun hi ↦ y.1.1 ⟨i, hi⟩ + ∑ l : Fin r, M i (J l) * u l),
   fun j ↦ @dite R (j ∈ Set.range J) (Classical.propDecidable _)
      (fun hj ↦ y.2.2 (Classical.choose hj))
      (fun hj ↦ y.1.2.1 ⟨j, hj⟩ + ∑ k : Fin r, M (I k) j * t k),
   y.1.2.2 + dotProduct y.2.2 u)

private lemma schurInvFun_left_inv (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n)
    (J : Fin r ↪ Fin m) (x : (Fin n → R) × (Fin m → R) × R) :
    schurInvFun M I J (schurCompress M I J x, (x.1 ∘ I, x.2.1 ∘ J)) = x := by
  rcases x with ⟨v, w, c⟩
  have hI : ∀ k : Fin r, Classical.choose (Set.mem_range_self (f := I) k) = k :=
    fun k ↦ I.injective (Classical.choose_spec (Set.mem_range_self (f := I) k))
  have hJ : ∀ l : Fin r, Classical.choose (Set.mem_range_self (f := J) l) = l :=
    fun l ↦ J.injective (Classical.choose_spec (Set.mem_range_self (f := J) l))
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun j ↦ ?_) ?_)
  · by_cases hi : i ∈ Set.range I
    · obtain ⟨k, rfl⟩ := hi
      dsimp only [schurInvFun]
      rw [dite_eq_left (Set.mem_range_self k), hI k, Function.comp_apply]
    · dsimp only [schurInvFun]
      rw [dite_eq_right hi, schurCompress_fst]
      exact sub_add_cancel (v i) _
  · by_cases hj : j ∈ Set.range J
    · obtain ⟨l, rfl⟩ := hj
      dsimp only [schurInvFun]
      rw [dite_eq_left (Set.mem_range_self l), hJ l, Function.comp_apply]
    · dsimp only [schurInvFun]
      rw [dite_eq_right hj, schurCompress_snd_fst]
      exact sub_add_cancel (w j) _
  · dsimp only [schurInvFun]
    rw [schurCompress_snd_snd]
    exact sub_add_cancel c _

private lemma schurInvFun_right_inv (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n)
    (J : Fin r ↪ Fin m)
    (y : (({i : Fin n // i ∉ Set.range I} → R) × ({j : Fin m // j ∉ Set.range J} → R) × R) ×
      ((Fin r → R) × (Fin r → R))) :
    (schurCompress M I J (schurInvFun M I J y),
      ((schurInvFun M I J y).1 ∘ I, (schurInvFun M I J y).2.1 ∘ J)) = y := by
  rcases y with ⟨⟨v₁, w₁, c₁⟩, ⟨a, b⟩⟩
  have hI : ∀ k : Fin r, Classical.choose (Set.mem_range_self (f := I) k) = k :=
    fun k ↦ I.injective (Classical.choose_spec (Set.mem_range_self (f := I) k))
  have hJ : ∀ l : Fin r, Classical.choose (Set.mem_range_self (f := J) l) = l :=
    fun l ↦ J.injective (Classical.choose_spec (Set.mem_range_self (f := J) l))
  have hv_comp : (schurInvFun M I J ((v₁, w₁, c₁), (a, b))).1 ∘ I = a := by
    ext k; dsimp only [Function.comp_apply, schurInvFun]
    rw [dite_eq_left (Set.mem_range_self k), hI k]
  have hw_comp : (schurInvFun M I J ((v₁, w₁, c₁), (a, b))).2.1 ∘ J = b := by
    ext l; dsimp only [Function.comp_apply, schurInvFun]
    rw [dite_eq_left (Set.mem_range_self l), hJ l]
  refine Prod.ext (Prod.ext (funext fun x ↦ ?_) (Prod.ext (funext fun y ↦ ?_) ?_))
    (Prod.ext hv_comp hw_comp)
  · rw [schurCompress_fst, hv_comp]
    dsimp only [schurInvFun]
    rw [dite_eq_right x.2]
    exact add_sub_cancel_right (v₁ x) _
  · rw [schurCompress_snd_fst, hw_comp]
    dsimp only [schurInvFun]
    rw [dite_eq_right y.2]
    exact add_sub_cancel_right (w₁ y) _
  · rw [schurCompress_snd_snd, hv_comp, hw_comp]
    dsimp only [schurInvFun]
    exact add_sub_cancel_right c₁ _

/-- Explicit bijection witnessing that `schurCompress M I J` has uniform-size fibers. -/
noncomputable def schurEquiv (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n)
    (J : Fin r ↪ Fin m) :
    ((Fin n → R) × (Fin m → R) × R) ≃
      (({i : Fin n // i ∉ Set.range I} → R) × ({j : Fin m // j ∉ Set.range J} → R) × R) ×
        ((Fin r → R) × (Fin r → R)) where
  toFun x := (schurCompress M I J x, (x.1 ∘ I, x.2.1 ∘ J))
  invFun := schurInvFun M I J
  left_inv := schurInvFun_left_inv M I J
  right_inv := schurInvFun_right_inv M I J

/-- Pivot reduction (b): pushing `uniformFinMeasure` forward along `schurCompress M I J` yields
`uniformFinMeasure` on the compressed finite abelian group. -/
theorem uniformFinMeasure_map_schurCompress [Fintype R] [MeasurableSpace R]
    [MeasurableSingletonClass R] (M : Matrix (Fin n) (Fin m) R) (I : Fin r ↪ Fin n)
    (J : Fin r ↪ Fin m) :
    (uniformFinMeasure ((Fin n → R) × (Fin m → R) × R)).map (schurCompress M I J) =
      uniformFinMeasure
        (({i : Fin n // i ∉ Set.range I} → R) × ({j : Fin m // j ∉ Set.range J} → R) × R) := by
  classical
  let G := ({i : Fin n // i ∉ Set.range I} → R) × ({j : Fin m // j ∉ Set.range J} → R) × R
  let H := (Fin r → R) × (Fin r → R)
  have hcomp : schurCompress M I J = Prod.fst ∘ (schurEquiv M I J) := rfl
  have hmeas_e : Measurable (schurEquiv M I J) := fun s _ ↦ (Set.toFinite _).measurableSet
  have hmap_eq : (uniformFinMeasure ((Fin n → R) × (Fin m → R) × R)).map (schurEquiv M I J) =
      uniformFinMeasure (G × H) := by
    convert uniformFinMeasure_map_equiv (schurEquiv M I J)
  rw [hcomp, ← Measure.map_map measurable_fst hmeas_e, hmap_eq]
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply measurable_fst (measurableSet_singleton y), uniformFinMeasure_singleton]
  have hpre : (Prod.fst ⁻¹' {y} : Set (G × H)) = {y} ×ˢ Set.univ := by ext ⟨a, b⟩; simp
  rw [hpre, uniformFinMeasure_apply (MeasurableSet.singleton y |>.prod MeasurableSet.univ),
    Set.encard_prod, Set.encard_singleton, one_mul, Set.encard_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe, Fintype.card_prod, Nat.cast_mul,
    mul_comm (Fintype.card G : ℝ≥0∞)]
  have hH : (Fintype.card H : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ENNReal.mul_inv (Or.inl hH) (Or.inl (ENNReal.natCast_ne_top _)), mul_right_comm,
    ENNReal.inv_mul_cancel hH (ENNReal.natCast_ne_top _), one_mul]

end SchurCompression

end BorderSchur

end Papers.arxiv_2609_10894

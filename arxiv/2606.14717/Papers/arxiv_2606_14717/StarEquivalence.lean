module

public import Papers.arxiv_2606_14717.CompleteFamilies

/-!
# Star Networks, Electrical Equivalence, and Preservation of the M-Property

Formalization of Section 6 of Carmona, Encinas, Patra, and Sivakumar,
*The $M$-matrix group inverse problem for recoverable complete networks* (`arXiv:2606.14717v1`):

1. **Star Schrödinger M-matrices `𝐌(c, d)`**: `starSchrodingerMatrix` on `Option ι` (`none` is the
   center vertex, `some k` are the `n` leaf vertices), `starKernelVec`
   (`x = [1, c_1/d_1, ..., c_n/d_n]ᵀ`), symmetry, Z-matrix property, block irreducibility,
   singular M-matrix and positive semidefiniteness properties, and the Schur complement relation
   with `recoverableCDMatrix c d`.
2. **Explicit group inverse and Theorem 6.1**: `starGroupInverse`,
   `drazinInverse_starSchrodingerMatrix`, and `isMMatrix_drazinInverse_starSchrodingerMatrix_iff`
   characterizing when `𝐌(c, d)^#` is an M-matrix via
   `∑ k, c_k^2 / d_k^3 ≤ (1 / d^*) (1 + ∑ k, c_k^2 / d_k^2)`.
3. **Incomparability examples**: Example 6.2 (`example_6_2_star_mMatrix_not_complete`, where
   `𝐌(c, d)^#` is an M-matrix while `(α D_d - c cᵀ)^#` is not) and Example 6.3
   (`example_6_3_complete_mMatrix_not_star`, where `(α D_d - c cᵀ)^#` is an M-matrix while
   `𝐌(c, d)^#` is not).
4. **Preservation under network equivalence**: Proposition 6.4 (`\label{equivalence}`,
   `star_complete_mMatrix_equivalence`), Corollary 6.5 (`star_complete_mMatrix_of_vecNorm_bounds`),
   Corollary 6.6 (`\label{recolapla}`, `isMMatrix_drazinInverse_recoverableLaplacian_of_star_smul`),
   and Remark 6.7 (`\label{ctos}`, `remark_6_7_converse_false`).

## Main declarations

* `Papers.arxiv_2606_14717.starSchrodingerMatrix`
* `Papers.arxiv_2606_14717.starKernelVec`
* `Papers.arxiv_2606_14717.starGroupInverse`
* `Papers.arxiv_2606_14717.drazinInverse_starSchrodingerMatrix`
* `Papers.arxiv_2606_14717.isMMatrix_drazinInverse_starSchrodingerMatrix_iff`
* `Papers.arxiv_2606_14717.example_6_2_star_mMatrix_not_complete`
* `Papers.arxiv_2606_14717.example_6_3_complete_mMatrix_not_star`
* `Papers.arxiv_2606_14717.star_complete_mMatrix_equivalence`
* `Papers.arxiv_2606_14717.star_complete_mMatrix_of_vecNorm_bounds`
* `Papers.arxiv_2606_14717.isMMatrix_drazinInverse_recoverableLaplacian_of_star_smul`
* `Papers.arxiv_2606_14717.remark_6_7_converse_false`

## Source correspondence

Corresponds to `complete.tex` (`arXiv:2606.14717v1`), Section 6:
* Lines 769–779: `starSchrodingerMatrix`, `starKernelVec`, `starSchrodingerMatrix_isSymm`,
  `starSchrodingerMatrix_isZMatrix`, `starSchrodingerMatrix_isBlockIrreducible`,
  `starSchrodingerMatrix_mulVec_starKernelVec`, `starSchrodingerMatrix_isSingularMMatrix`,
  `starSchrodingerMatrix_posSemidef`, `starSchrodingerMatrix_schur_complement`.
* `\label{starm}` (Theorem 6.1): `starGroupInverse`, `drazinInverse_starSchrodingerMatrix`,
  `isMMatrix_drazinInverse_starSchrodingerMatrix_iff`.
* Examples 6.2–6.3: `example_6_2_star_mMatrix_not_complete`,
  `example_6_3_complete_mMatrix_not_star`.
* `\label{equivalence}` (Proposition 6.4): `star_complete_mMatrix_equivalence`.
* Corollary 6.5: `star_complete_mMatrix_of_vecNorm_bounds`.
* `\label{recolapla}` (Corollary 6.6):
  `isMMatrix_drazinInverse_recoverableLaplacian_of_star_smul`.
* `\label{ctos}` (Remark 6.7): `remark_6_7_converse_false`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
open Finset

namespace Papers.arxiv_2606_14717

/-! ### 1. Star Schrödinger M-matrices and Schur complement equivalence -/

/-- Positive nullvector `x = [1, c_1/d_1, ..., c_n/d_n]ᵀ` of `𝐌(c, d)` (Section 6, line 778). -/
noncomputable def starKernelVec {ι : Type*} (c d : ι → ℝ) : Option ι → ℝ
  | none => 1
  | some k => c k / d k

/-- Center entry of `starKernelVec`. -/
@[simp, grind =]
theorem starKernelVec_none {ι : Type*} (c d : ι → ℝ) : starKernelVec c d none = 1 := rfl

/-- Leaf entry of `starKernelVec`. -/
@[simp, grind =]
theorem starKernelVec_some {ι : Type*} (c d : ι → ℝ) (k : ι) :
    starKernelVec c d (some k) = c k / d k := rfl

/-- `starKernelVec c d` is strictly positive whenever `c, d > 0`. -/
theorem starKernelVec_pos {ι : Type*} {c d : ι → ℝ} (hc : IsPosFn c) (hd : IsPosFn d) :
    IsPosFn (starKernelVec c d)
  | none => zero_lt_one
  | some k => div_pos (hc k) (hd k)

section StarMatrix

variable {ι : Type*} [Fintype ι]

/-- Star Schrödinger matrix `𝐌(c, d)` on `Option ι`, where `none` is the center vertex and
`some k` are the `n` leaf vertices, with `α = ∑ k, c_k^2 / d_k` (Section 6, line 771). -/
noncomputable def starSchrodingerMatrix [DecidableEq ι] (c d : ι → ℝ) :
    Matrix (Option ι) (Option ι) ℝ :=
  Matrix.of fun u v ↦
    match u, v with
    | none, none => ∑ k : ι, c k ^ 2 / d k
    | none, some j => -c j
    | some i, none => -c i
    | some i, some j => if i = j then d i else 0

/-- Center-center entry of `starSchrodingerMatrix c d`. -/
@[simp, grind =]
theorem starSchrodingerMatrix_apply_none_none [DecidableEq ι] (c d : ι → ℝ) :
    starSchrodingerMatrix c d none none = ∑ k : ι, c k ^ 2 / d k := rfl

/-- Center-leaf entry of `starSchrodingerMatrix c d`. -/
@[simp, grind =]
theorem starSchrodingerMatrix_apply_none_some [DecidableEq ι] (c d : ι → ℝ) (j : ι) :
    starSchrodingerMatrix c d none (some j) = -c j := rfl

/-- Leaf-center entry of `starSchrodingerMatrix c d`. -/
@[simp, grind =]
theorem starSchrodingerMatrix_apply_some_none [DecidableEq ι] (c d : ι → ℝ) (i : ι) :
    starSchrodingerMatrix c d (some i) none = -c i := rfl

/-- Leaf-leaf entry of `starSchrodingerMatrix c d`. -/
@[simp, grind =]
theorem starSchrodingerMatrix_apply_some_some [DecidableEq ι] (c d : ι → ℝ) (i j : ι) :
    starSchrodingerMatrix c d (some i) (some j) = if i = j then d i else 0 := rfl

/-- `starSchrodingerMatrix c d` is symmetric. -/
theorem starSchrodingerMatrix_isSymm [DecidableEq ι] (c d : ι → ℝ) :
    (starSchrodingerMatrix c d).IsSymm := by
  ext u v
  cases u with
  | none => cases v <;> rfl
  | some i =>
    cases v with
    | none => rfl
    | some j =>
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]

/-- `starSchrodingerMatrix c d` is a Z-matrix whenever `0 ≤ c i` for all `i`. -/
theorem starSchrodingerMatrix_isZMatrix [DecidableEq ι] {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (d : ι → ℝ) :
    (starSchrodingerMatrix c d).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro u v huv
  cases u <;> cases v
  · exact absurd rfl huv
  · simp [hc _]
  · simp [hc _]
  · have hij : _ ≠ _ := fun h ↦ huv (congrArg some h)
    simp [hij]

/-- `starSchrodingerMatrix c d` is block-irreducible whenever `IsPosFn c` (since the underlying
star graph is connected). -/
theorem starSchrodingerMatrix_isBlockIrreducible [DecidableEq ι] {c : ι → ℝ} (hc : IsPosFn c)
    (d : ι → ℝ) :
    (starSchrodingerMatrix c d).IsBlockIrreducible := by
  refine ⟨⟨none⟩, ?_⟩
  rintro ⟨s, ⟨x₀, hx₀⟩, hs_ne, hzero⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y : Option ι, y ∉ s := by
    by_contra hall; push Not at hall; exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
  have hnone_mem : (none : Option ι) ∈ s := by
    cases x₀ with
    | none => exact hx₀
    | some i =>
      by_contra hnone
      have h0 : starSchrodingerMatrix c d none (some i) = 0 := hzero none hnone (some i) hx₀
      simp only [starSchrodingerMatrix_apply_none_some, neg_eq_zero] at h0
      exact (hc i).ne' h0
  cases y₀ with
  | none => exact hy₀ hnone_mem
  | some j =>
    have h0 : starSchrodingerMatrix c d (some j) none = 0 := hzero (some j) hy₀ none hnone_mem
    simp only [starSchrodingerMatrix_apply_some_none, neg_eq_zero] at h0
    exact (hc j).ne' h0

/-- `starSchrodingerMatrix c d *ᵥ starKernelVec c d = 0` whenever `d k ≠ 0` for all `k`. -/
theorem starSchrodingerMatrix_mulVec_starKernelVec [DecidableEq ι] {c d : ι → ℝ}
    (hd : ∀ k, d k ≠ 0) :
    starSchrodingerMatrix c d *ᵥ starKernelVec c d = 0 := by
  ext u
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Pi.zero_apply]
  cases u with
  | none =>
    simp only [starSchrodingerMatrix_apply_none_none, starKernelVec_none, mul_one,
      starSchrodingerMatrix_apply_none_some, starKernelVec_some]
    have hsum : ∑ k : ι, -c k * (c k / d k) = -(∑ k : ι, c k ^ 2 / d k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]
    ring
  | some i =>
    simp only [starSchrodingerMatrix_apply_some_none, starKernelVec_none, mul_one,
      starSchrodingerMatrix_apply_some_some, starKernelVec_some]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      mul_div_cancel₀ _ (hd i)]
    ring

/-- `starSchrodingerMatrix c d` is a singular M-matrix whenever `c, d > 0` (Section 6, line 778). -/
theorem starSchrodingerMatrix_isSingularMMatrix [DecidableEq ι] {c d : ι → ℝ}
    (hc : IsPosFn c) (hd : IsPosFn d) :
    (starSchrodingerMatrix c d).IsSingularMMatrix := by
  have hZ := starSchrodingerMatrix_isZMatrix (fun i ↦ (hc i).le) d
  exact hZ.isSingularMMatrix_of_exists_pos_mulVec_eq_zero
    ⟨starKernelVec c d, starKernelVec_pos hc hd,
      starSchrodingerMatrix_mulVec_starKernelVec (fun k ↦ (hd k).ne')⟩

/-- `starSchrodingerMatrix c d` is positive semidefinite whenever `c, d > 0`. -/
theorem starSchrodingerMatrix_posSemidef [DecidableEq ι] {c d : ι → ℝ}
    (hc : IsPosFn c) (hd : IsPosFn d) :
    (starSchrodingerMatrix c d).PosSemidef :=
  ((isMMatrix_iff_isZMatrix_and_posSemidef (starSchrodingerMatrix_isSymm c d)).mp
    (starSchrodingerMatrix_isSingularMMatrix hc hd).isMMatrix).2

/-- Star–complete Schur complement identity (Section 6, line 778): eliminating the center `none`
from `𝐌(c, d)` yields `(1 / α) (α D_d - c cᵀ) = (1 / α) recoverableCDMatrix c d` whenever
`α = ∑ k, c_k^2 / d_k ≠ 0`. -/
theorem starSchrodingerMatrix_schur_complement [DecidableEq ι] {c d : ι → ℝ}
    (hα : (∑ k : ι, c k ^ 2 / d k) ≠ 0) (i j : ι) :
    let α := ∑ k : ι, c k ^ 2 / d k
    starSchrodingerMatrix c d (some i) (some j) -
      starSchrodingerMatrix c d (some i) none * starSchrodingerMatrix c d none (some j) / α =
      recoverableCDMatrix c d i j / α := by
  intro α
  by_cases hij : i = j
  · subst hij
    simp only [starSchrodingerMatrix_apply_some_some, ↓reduceIte,
      starSchrodingerMatrix_apply_some_none, starSchrodingerMatrix_apply_none_some,
      recoverableCDMatrix_apply]
    change d i - -c i * -c i / α = (α * d i - c i * c i) / α
    have hα' : α ≠ 0 := hα
    field_simp [hα']
  · simp only [starSchrodingerMatrix_apply_some_some, hij, ↓reduceIte,
      starSchrodingerMatrix_apply_some_none, starSchrodingerMatrix_apply_none_some,
      recoverableCDMatrix_apply]
    ring

/-! ### 2. Explicit group inverse and Theorem 6.1 -/

/-- Explicit closed-form group inverse `𝐌(c, d)^#` of `starSchrodingerMatrix c d`, where
`S₂ = ∑ k, c_k^2 / d_k^2`, `S₃ = ∑ k, c_k^2 / d_k^3`, and `β = 1 + S₂`. -/
noncomputable def starGroupInverse [DecidableEq ι] (c d : ι → ℝ) :
    Matrix (Option ι) (Option ι) ℝ :=
  let S₂ := ∑ k : ι, c k ^ 2 / d k ^ 2
  let S₃ := ∑ k : ι, c k ^ 2 / d k ^ 3
  let β := 1 + S₂
  Matrix.of fun u v ↦
    match u, v with
    | none, none => S₃ / β ^ 2
    | none, some j => (c j / d j) * (S₃ / β ^ 2 - 1 / (β * d j))
    | some i, none => (c i / d i) * (S₃ / β ^ 2 - 1 / (β * d i))
    | some i, some j =>
        (if i = j then 1 / d i else 0) +
          (c i * c j / (d i * d j)) * (S₃ / β ^ 2 - 1 / (β * d i) - 1 / (β * d j))

/-- `starGroupInverse c d` is symmetric. -/
theorem starGroupInverse_isSymm [DecidableEq ι] (c d : ι → ℝ) :
    (starGroupInverse c d).IsSymm := by
  ext u v
  cases u with
  | none => cases v <;> rfl
  | some i =>
    cases v with
    | none => rfl
    | some j =>
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp only [starGroupInverse, Matrix.transpose_apply, Matrix.of_apply, hij, hji,
          ↓reduceIte, zero_add]
        ring

/-- Fundamental product identity `𝐌(c, d) * starGroupInverse c d = I - β⁻¹ x xᵀ`. -/
theorem starSchrodingerMatrix_mul_starGroupInverse [DecidableEq ι] {c d : ι → ℝ}
    (hd : ∀ k, d k ≠ 0) :
    let β := 1 + ∑ k : ι, c k ^ 2 / d k ^ 2
    starSchrodingerMatrix c d * starGroupInverse c d =
      (1 : Matrix (Option ι) (Option ι) ℝ) -
        β⁻¹ • Matrix.vecMulVec (starKernelVec c d) (starKernelVec c d) := by
  intro β
  have hβ_eq : β = 1 + ∑ k : ι, c k ^ 2 / d k ^ 2 := rfl
  have hS2 : ∑ k : ι, c k ^ 2 / d k ^ 2 = β - 1 := by linarith
  have hβ_ne : β ≠ 0 := by
    have hnn : 0 ≤ ∑ k : ι, c k ^ 2 / d k ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  set S₃ := ∑ k : ι, c k ^ 2 / d k ^ 3
  ext u v
  simp only [Matrix.mul_apply, Fintype.sum_option, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  cases u <;> cases v
  · simp only [starSchrodingerMatrix_apply_none_none, starSchrodingerMatrix_apply_none_some,
      starGroupInverse, Matrix.of_apply, starKernelVec_none, ↓reduceIte, mul_one]
    have hsum : ∑ k : ι, -c k * ((c k / d k) * (S₃ / β ^ 2 - 1 / (β * d k))) =
        -(∑ k : ι, c k ^ 2 / d k) * (S₃ / β ^ 2) + (∑ k : ι, c k ^ 2 / d k ^ 2) / β := by
      have hterm : ∀ k : ι, -c k * ((c k / d k) * (S₃ / β ^ 2 - 1 / (β * d k))) =
          -(c k ^ 2 / d k) * (S₃ / β ^ 2) + (c k ^ 2 / d k ^ 2) / β := fun k ↦ by
        have hdk : d k ≠ 0 := hd k
        field_simp [hdk, hβ_ne]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
        ← Finset.sum_neg_distrib]
    rw [hsum, hS2]
    field_simp [hβ_ne]
    ring
  · rename_i j
    simp only [starSchrodingerMatrix_apply_none_none, starSchrodingerMatrix_apply_none_some,
      starGroupInverse, Matrix.of_apply, starKernelVec_none, starKernelVec_some,
      reduceCtorEq, ↓reduceIte, one_mul]
    have hsum : ∑ k : ι, -c k * ((if k = j then 1 / d k else 0) +
        (c k * c j / (d k * d j)) * (S₃ / β ^ 2 - 1 / (β * d k) - 1 / (β * d j))) =
        -c j / d j - (∑ k : ι, c k ^ 2 / d k) * (c j / d j) * (S₃ / β ^ 2 - 1 / (β * d j)) +
          (c j / (β * d j)) * (∑ k : ι, c k ^ 2 / d k ^ 2) := by
      have hsplit : ∑ k : ι, -c k * ((if k = j then 1 / d k else 0) +
          (c k * c j / (d k * d j)) * (S₃ / β ^ 2 - 1 / (β * d k) - 1 / (β * d j))) =
          (∑ k : ι, if k = j then -c k * (1 / d k) else 0) +
            ∑ k : ι, (-(c k ^ 2 / d k) * (c j / d j) * (S₃ / β ^ 2 - 1 / (β * d j)) +
              (c j / (β * d j)) * (c k ^ 2 / d k ^ 2)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hdk : d k ≠ 0 := hd k
        have hdj : d j ≠ 0 := hd j
        by_cases hkj : k = j <;> simp [hkj] <;> field_simp [hdk, hdj, hβ_ne] <;> ring
      have h1 : ∑ k : ι, -(c k ^ 2 / d k) * (c j / d j) * (S₃ / β ^ 2 - 1 / (β * d j)) =
          -(∑ k : ι, c k ^ 2 / d k) * (c j / d j) * (S₃ / β ^ 2 - 1 / (β * d j)) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_neg_distrib]
      have h2 : ∑ k : ι, (c j / (β * d j)) * (c k ^ 2 / d k ^ 2) =
          (c j / (β * d j)) * (∑ k : ι, c k ^ 2 / d k ^ 2) :=
        (Finset.mul_sum _ _ _).symm
      rw [hsplit, Finset.sum_ite_eq', Finset.sum_add_distrib, h1, h2]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    rw [hsum, hS2]
    have hdj : d j ≠ 0 := hd j
    field_simp [hdj, hβ_ne]
    ring
  · rename_i i
    simp only [starSchrodingerMatrix_apply_some_none, starSchrodingerMatrix_apply_some_some,
      starGroupInverse, Matrix.of_apply, starKernelVec_some, starKernelVec_none,
      reduceCtorEq, ↓reduceIte, mul_one]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hdi : d i ≠ 0 := hd i
    field_simp [hdi, hβ_ne]
    ring
  · rename_i i j
    simp only [starSchrodingerMatrix_apply_some_none, starSchrodingerMatrix_apply_some_some,
      starGroupInverse, Matrix.of_apply, starKernelVec_some, Option.some.injEq]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hdi : d i ≠ 0 := hd i
    have hdj : d j ≠ 0 := hd j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      field_simp [hdi, hβ_ne]
      ring
    · simp only [hij, ↓reduceIte]
      field_simp [hdi, hdj, hβ_ne]
      ring

/-- Explicit group inverse theorem: for `d k ≠ 0` for all `k`,
`drazinInverse (starSchrodingerMatrix c d) = starGroupInverse c d`. -/
theorem drazinInverse_starSchrodingerMatrix [DecidableEq ι] {c d : ι → ℝ} (hd : ∀ k, d k ≠ 0) :
    drazinInverse (starSchrodingerMatrix c d) = starGroupInverse c d := by
  set M := starSchrodingerMatrix c d
  set X := starGroupInverse c d
  set β := 1 + ∑ k : ι, c k ^ 2 / d k ^ 2
  set x := starKernelVec c d
  have hMsymm : M.IsSymm := starSchrodingerMatrix_isSymm c d
  have hXsymm : X.IsSymm := starGroupInverse_isSymm c d
  have hβ_ne : β ≠ 0 := by
    have hnn : 0 ≤ ∑ k : ι, c k ^ 2 / d k ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hMX : M * X = (1 : Matrix (Option ι) (Option ι) ℝ) - β⁻¹ • Matrix.vecMulVec x x :=
    starSchrodingerMatrix_mul_starGroupInverse hd
  have hXM : X * M = M * X := by
    have hsym : (M * X)ᵀ = M * X := by
      rw [hMX, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
        Matrix.transpose_vecMulVec]
    calc X * M = Xᵀ * Mᵀ := by rw [hXsymm.eq, hMsymm.eq]
      _ = (M * X)ᵀ := (Matrix.transpose_mul M X).symm
      _ = M * X := hsym
  have hMx : M *ᵥ x = 0 := starSchrodingerMatrix_mulVec_starKernelVec hd
  have hXx : X *ᵥ x = 0 := by
    ext u
    simp only [X, starGroupInverse, Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.of_apply,
      x, starKernelVec_none, starKernelVec_some, mul_one, Pi.zero_apply]
    set S₂ := ∑ k : ι, c k ^ 2 / d k ^ 2
    set S₃ := ∑ k : ι, c k ^ 2 / d k ^ 3
    have hβ_def : β = 1 + S₂ := rfl
    cases u with
    | none =>
      have hsum : ∑ j : ι, (c j / d j) * (S₃ / β ^ 2 - 1 / (β * d j)) * (c j / d j) =
          S₂ * (S₃ / β ^ 2) - S₃ / β := by
        have hterm : ∀ j : ι, (c j / d j) * (S₃ / β ^ 2 - 1 / (β * d j)) * (c j / d j) =
            (c j ^ 2 / d j ^ 2) * (S₃ / β ^ 2) - (c j ^ 2 / d j ^ 3) / β := fun j ↦ by
          have hdj : d j ≠ 0 := hd j
          field_simp [hdj, hβ_ne]
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
        rfl
      rw [hsum, hβ_def]
      field_simp [hβ_ne]
      ring
    | some i =>
      have hsum : ∑ j : ι, ((if i = j then 1 / d i else 0) +
          (c i * c j / (d i * d j)) * (S₃ / β ^ 2 - 1 / (β * d i) - 1 / (β * d j))) * (c j / d j) =
          c i / d i ^ 2 + (c i / d i) * (S₃ / β ^ 2 - 1 / (β * d i)) * S₂ -
            (c i / d i) * (S₃ / β) := by
        have hsplit : ∑ j : ι, ((if i = j then 1 / d i else 0) +
            (c i * c j / (d i * d j)) *
              (S₃ / β ^ 2 - 1 / (β * d i) - 1 / (β * d j))) * (c j / d j) =
            (∑ j : ι, if i = j then (1 / d i) * (c j / d j) else 0) +
              ∑ j : ι, ((c i / d i) * (S₃ / β ^ 2 - 1 / (β * d i)) * (c j ^ 2 / d j ^ 2) -
                (c i / d i) * ((c j ^ 2 / d j ^ 3) / β)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hdi : d i ≠ 0 := hd i
          have hdj : d j ≠ 0 := hd j
          by_cases hij : i = j <;> simp [hij] <;> field_simp [hdi, hdj, hβ_ne]
        rw [hsplit, Finset.sum_ite_eq, Finset.sum_sub_distrib]
        simp only [Finset.mem_univ, ↓reduceIte]
        simp_rw [← Finset.mul_sum, ← Finset.sum_div]
        simp only [S₂, S₃]
        have hdi : d i ≠ 0 := hd i
        field_simp [hdi, hβ_ne]
        ring
      rw [hsum, hβ_def]
      have hdi : d i ≠ 0 := hd i
      have hne1 : 1 + S₂ ≠ 0 := by rwa [← hβ_def]
      field_simp [hdi, hne1]
      ring
  have hMXM : M * X * M = M := by
    rw [hMX, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    have hzero : Matrix.vecMulVec x x * M = 0 := by
      ext u v
      have hrow : (M *ᵥ x) v = 0 := congrFun hMx v
      have hsym_row : ∑ w : Option ι, x w * M w v = 0 := by
        convert hrow using 1
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [mul_comm, ← hMsymm.apply w v]
      simp [Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum, hsym_row]
    rw [hzero, smul_zero, sub_zero]
  have hXMX : X * M * X = X := by
    rw [hXM, hMX, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    have hzero : Matrix.vecMulVec x x * X = 0 := by
      ext u v
      have hrow : (X *ᵥ x) v = 0 := congrFun hXx v
      have hsym_row : ∑ w : Option ι, x w * X w v = 0 := by
        convert hrow using 1
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [mul_comm, ← hXsymm.apply w v]
      simp [Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum, hsym_row]
    rw [hzero, smul_zero, sub_zero]
  exact (Matrix.eq_drazinInverse_of_group_inverse hMXM hXMX hXM.symm).symm

/-- **Theorem 6.1** (`\label{starm}`, Carmona–Encinas–Patra–Sivakumar 2026, Theorem 4.6):
given `c, d > 0`, `𝐌(c, d)^#` is an M-matrix if and only if
`∑ k, c_k^2 / d_k^3 ≤ (1 / d^*) (1 + ∑ k, c_k^2 / d_k^2)`. -/
theorem isMMatrix_drazinInverse_starSchrodingerMatrix_iff [DecidableEq ι] [Nonempty ι]
    {c d : ι → ℝ} (hc : IsPosFn c) (hd : IsPosFn d) :
    (drazinInverse (starSchrodingerMatrix c d)).IsMMatrix ↔
      ∑ k : ι, c k ^ 2 / d k ^ 3 ≤
        (1 / dMax d ‹Nonempty ι›) * (1 + ∑ k : ι, c k ^ 2 / d k ^ 2) := by
  have hne : Nonempty ι := ‹Nonempty ι›
  have hPSD : (drazinInverse (starSchrodingerMatrix c d)).PosSemidef :=
    (starSchrodingerMatrix_posSemidef hc hd).posSemidef_drazinInverse
  have hSymm : (drazinInverse (starSchrodingerMatrix c d)).IsSymm :=
    (starSchrodingerMatrix_posSemidef hc hd).isHermitian.isHermitian_drazinInverse.isSymm
  rw [isMMatrix_iff_isZMatrix_and_posSemidef hSymm]
  refine ⟨fun h ↦ ?_, fun hle ↦ ⟨?_, hPSD⟩⟩
  · have hZ := h.1
    rw [drazinInverse_starSchrodingerMatrix (fun k ↦ (hd k).ne'), Matrix.isZMatrix_iff] at hZ
    obtain ⟨jStar, _, hjStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
    have hoff : starGroupInverse c d none (some jStar) ≤ 0 := hZ (by simp)
    simp only [starGroupInverse, Matrix.of_apply] at hoff
    set S₂ := ∑ k : ι, c k ^ 2 / d k ^ 2
    set S₃ := ∑ k : ι, c k ^ 2 / d k ^ 3
    set β := 1 + S₂
    have hβ_pos : 0 < β := by
      have hnn : 0 ≤ S₂ := Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    have hfac_nonpos : S₃ / β ^ 2 - 1 / (β * d jStar) ≤ 0 :=
      nonpos_of_mul_nonpos_right hoff (div_pos (hc jStar) (hd jStar))
    have hdiv_le : S₃ / β ^ 2 ≤ 1 / (β * d jStar) := sub_nonpos.mp hfac_nonpos
    have hmul : S₃ * (β * d jStar) ≤ β ^ 2 :=
      (div_le_div_iff₀ (sq_pos_of_pos hβ_pos) (mul_pos hβ_pos (hd jStar))).mp hdiv_le |>.trans_eq
        (one_mul _)
    have hS3_le : S₃ ≤ (1 / d jStar) * β := by
      rw [div_mul_eq_mul_div, le_div_iff₀' (hd jStar)]
      nlinarith [sq_nonneg β]
    rw [dMax_def]
    exact hjStar ▸ hS3_le
  · rw [drazinInverse_starSchrodingerMatrix (fun k ↦ (hd k).ne'), Matrix.isZMatrix_iff]
    set S₂ := ∑ k : ι, c k ^ 2 / d k ^ 2
    set S₃ := ∑ k : ι, c k ^ 2 / d k ^ 3
    set β := 1 + S₂
    have hβ_pos : 0 < β := by
      have hnn : 0 ≤ S₂ := Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    have hbound_k : ∀ k : ι, S₃ / β ^ 2 - 1 / (β * d k) ≤ 0 := by
      intro k
      have hdk_le : d k ≤ dMax d hne := le_dMax d hne k
      have h1 : 1 / dMax d hne ≤ 1 / d k := one_div_le_one_div_of_le (hd k) hdk_le
      have hS3_k : S₃ ≤ (1 / d k) * β :=
        hle.trans (mul_le_mul_of_nonneg_right h1 hβ_pos.le)
      have hdiv : S₃ / β ^ 2 ≤ 1 / (β * d k) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hβ_pos) (mul_pos hβ_pos (hd k)), one_mul]
        have hmul : d k * S₃ ≤ β := by
          rw [one_div_mul_eq_div, le_div_iff₀' (hd k)] at hS3_k
          exact hS3_k
        nlinarith
      exact sub_nonpos.mpr hdiv
    intro u v huv
    cases u <;> cases v
    · exact absurd rfl huv
    · rename_i j
      simp only [starGroupInverse, Matrix.of_apply]
      exact mul_nonpos_of_nonneg_of_nonpos (div_pos (hc j) (hd j)).le (hbound_k j)
    · rename_i i
      simp only [starGroupInverse, Matrix.of_apply]
      exact mul_nonpos_of_nonneg_of_nonpos (div_pos (hc i) (hd i)).le (hbound_k i)
    · rename_i i j
      have hij : i ≠ j := fun h ↦ huv (congrArg some h)
      simp only [starGroupInverse, Matrix.of_apply, hij, ↓reduceIte, zero_add]
      have hneg : S₃ / β ^ 2 - 1 / (β * d i) - 1 / (β * d j) ≤ 0 := by
        have h1 := hbound_k i
        have h2 : 0 ≤ 1 / (β * d j) := div_nonneg zero_le_one (mul_pos hβ_pos (hd j)).le
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (mul_nonneg (hc i).le (hc j).le) (mul_nonneg (hd i).le (hd j).le)) hneg

/-! ### 3. Incomparability examples and preservation under network equivalence -/

/-- **Example 6.2**: for `c = (1, 1, 1)ᵀ` and `d = (2, 5, 5)ᵀ`, `𝐌(c, d)^#` is an M-matrix,
whereas `(α D_d - c cᵀ)^#` is not an M-matrix. -/
theorem example_6_2_star_mMatrix_not_complete :
    let c : Fin 3 → ℝ := ![1, 1, 1]
    let d : Fin 3 → ℝ := ![2, 5, 5]
    (drazinInverse (starSchrodingerMatrix c d)).IsMMatrix ∧
      ¬ (drazinInverse (recoverableCDMatrix c d)).IsMMatrix := by
  intro c d
  have hc : IsPosFn c := fun i ↦ by fin_cases i <;> norm_num [c]
  have hd : IsPosFn d := fun i ↦ by fin_cases i <;> norm_num [d]
  have hdMax : dMax d ⟨0⟩ = 5 := by
    refine le_antisymm ?_ ?_
    · rw [dMax_def, Finset.sup'_le_iff]; intro i _; fin_cases i <;> norm_num [d]
    · have h := le_dMax d ⟨0⟩ 1; simpa [d] using h
  have hdMax' : ∀ hne : Nonempty (Fin 3), dMax d hne = 5 := fun hne ↦ by
    rw [Subsingleton.elim hne ⟨0⟩]; exact hdMax
  have hd2 : dSecondMax d (by decide) = 5 := by
    simp only [dSecondMax_def, hdMax']
    have h2 : 2 ≤ (Finset.univ.filter fun k : Fin 3 ↦ d k = 5).card := by
      have hfilt : (Finset.univ.filter fun k : Fin 3 ↦ d k = 5) = {1, 2} := by
        ext i; fin_cases i <;> simp [d]
      rw [hfilt]; decide
    simp [h2]
  rw [isMMatrix_drazinInverse_starSchrodingerMatrix_iff hc hd,
    isMMatrix_drazinInverse_recoverableCDMatrix_iff_dMax_dSecondMax (by decide) hc hd,
    hdMax, hd2, Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num [c, d]

/-- **Example 6.3**: for `c = (1, 1, 1)ᵀ` and `d = (1, 2, 1)ᵀ`, `(α D_d - c cᵀ)^#` is an M-matrix,
whereas `𝐌(c, d)^#` is not an M-matrix. -/
theorem example_6_3_complete_mMatrix_not_star :
    let c : Fin 3 → ℝ := ![1, 1, 1]
    let d : Fin 3 → ℝ := ![1, 2, 1]
    (drazinInverse (recoverableCDMatrix c d)).IsMMatrix ∧
      ¬ (drazinInverse (starSchrodingerMatrix c d)).IsMMatrix := by
  intro c d
  have hc : IsPosFn c := fun i ↦ by fin_cases i <;> norm_num [c]
  have hd : IsPosFn d := fun i ↦ by fin_cases i <;> norm_num [d]
  have hdMax : dMax d ⟨0⟩ = 2 := by
    refine le_antisymm ?_ ?_
    · rw [dMax_def, Finset.sup'_le_iff]; intro i _; fin_cases i <;> norm_num [d]
    · have h := le_dMax d ⟨0⟩ 1; simpa [d] using h
  have hd2 : dSecondMax d (by decide) = 1 := by
    have hfilt : (Finset.univ.filter fun k : Fin 3 ↦ d k = dMax d ⟨0⟩) = {1} := by
      rw [hdMax]; ext i; fin_cases i <;> simp [d]
    have hnot2 : ¬ 2 ≤ (Finset.univ.filter fun k : Fin 3 ↦ d k = dMax d ⟨0⟩).card := by
      rw [hfilt]; simp
    simp only [dSecondMax_def, hnot2, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]; intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdMax] at hi
      fin_cases i <;> simp [d] at hi ⊢
    · have hmem : (0 : Fin 3) ∈ Finset.univ.filter fun k : Fin 3 ↦ d k < dMax d ⟨0⟩ := by
        rw [hdMax]; simp [d]
      have h := Finset.le_sup' d hmem; simpa [d] using h
  rw [isMMatrix_drazinInverse_recoverableCDMatrix_iff_dMax_dSecondMax (by decide) hc hd,
    isMMatrix_drazinInverse_starSchrodingerMatrix_iff hc hd,
    hdMax, hd2, Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num [c, d]

/-- **Proposition 6.4**: preservation of the M-property between a star
network `𝐌(c, d)` and its electrically equivalent complete network `α D_d - c cᵀ` according to
whether `∑ k, c_k^2 / d_k^2` exceeds, is less than, or equals `d^{**} / d^*`. -/
theorem star_complete_mMatrix_equivalence [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι)
    {c d : ι → ℝ} (hc : IsPosFn c) (hd : IsPosFn d) :
    let hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    let S₂ := ∑ k : ι, c k ^ 2 / d k ^ 2
    let ratio := dSecondMax d hcard / dMax d hne
    (ratio < S₂ →
        (drazinInverse (starSchrodingerMatrix c d)).IsMMatrix →
        (drazinInverse (recoverableCDMatrix c d)).IsMMatrix) ∧
      (S₂ < ratio →
        (drazinInverse (recoverableCDMatrix c d)).IsMMatrix →
        (drazinInverse (starSchrodingerMatrix c d)).IsMMatrix) ∧
      (S₂ = ratio →
        ((drazinInverse (starSchrodingerMatrix c d)).IsMMatrix ↔
          (drazinInverse (recoverableCDMatrix c d)).IsMMatrix)) := by
  intro hne S₂ ratio
  have hdMax_pos : 0 < dMax d hne := hd.dMax_pos hne
  have hd2_pos : 0 < dSecondMax d hcard := hd.dSecondMax_pos hcard
  have hdiff : (1 / dMax d hne + 1 / dSecondMax d hcard) * S₂ -
      (1 / dMax d hne) * (1 + S₂) =
      (1 / dSecondMax d hcard) * (S₂ - ratio) := by
    simp only [ratio]
    field_simp [hdMax_pos.ne', hd2_pos.ne']
    ring
  rw [isMMatrix_drazinInverse_starSchrodingerMatrix_iff hc hd,
    isMMatrix_drazinInverse_recoverableCDMatrix_iff_dMax_dSecondMax hcard hc hd]
  have hpos_fac : 0 < 1 / dSecondMax d hcard := one_div_pos.mpr hd2_pos
  refine ⟨fun hgt hstar ↦ ?_, fun hlt hcomp ↦ ?_, fun heq ↦ ?_⟩
  · have hpos : 0 < (1 / dSecondMax d hcard) * (S₂ - ratio) :=
      mul_pos hpos_fac (sub_pos.mpr hgt)
    linarith
  · have hneg : (1 / dSecondMax d hcard) * (S₂ - ratio) < 0 :=
      mul_neg_of_pos_of_neg hpos_fac (sub_neg.mpr hlt)
    linarith
  · have hzero : (1 / dSecondMax d hcard) * (S₂ - ratio) = 0 := by rw [heq, sub_self, mul_zero]
    constructor <;> intro h <;> linarith

/-- **Corollary 6.5**: norm-based sufficient conditions for preservation of the M-property
between `𝐌(c, d)` and `α D_d - c cᵀ`:
(i) if `√(d^* d^{**}) ≤ ‖c‖` and `𝐌(c, d)^#` is an M-matrix, then `(α D_d - c cᵀ)^#` is an M-matrix;
(ii) if `‖c‖ ≤ d_* √(d^{**} / d^*)` and `(α D_d - c cᵀ)^#` is an M-matrix, then `𝐌(c, d)^#` is an
M-matrix. -/
theorem star_complete_mMatrix_of_vecNorm_bounds [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι)
    {c d : ι → ℝ} (hc : IsPosFn c) (hd : IsPosFn d) :
    let hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    (Real.sqrt (dMax d hne * dSecondMax d hcard) ≤ vecNorm c →
        (drazinInverse (starSchrodingerMatrix c d)).IsMMatrix →
        (drazinInverse (recoverableCDMatrix c d)).IsMMatrix) ∧
      (vecNorm c ≤ dMin d hne * Real.sqrt (dSecondMax d hcard / dMax d hne) →
        (drazinInverse (recoverableCDMatrix c d)).IsMMatrix →
        (drazinInverse (starSchrodingerMatrix c d)).IsMMatrix) := by
  intro hne
  have hdMin_pos : 0 < dMin d hne := hd.dMin_pos hne
  have hdMax_pos : 0 < dMax d hne := hd.dMax_pos hne
  have hd2_pos : 0 < dSecondMax d hcard := hd.dSecondMax_pos hcard
  have hequiv := star_complete_mMatrix_equivalence hcard hc hd
  dsimp only at hequiv
  refine ⟨fun hnorm hstar ↦ ?_, fun hnorm hcomp ↦ ?_⟩
  · have hsq : dMax d hne * dSecondMax d hcard ≤ vecNormSq c := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2
      rw [Real.sq_sqrt (mul_nonneg hdMax_pos.le hd2_pos.le), vecNorm_def,
        Real.sq_sqrt (vecNormSq_nonneg c)] at h1
      exact h1
    have hS2_ge : dSecondMax d hcard / dMax d hne ≤ ∑ k : ι, c k ^ 2 / d k ^ 2 := by
      have hsum_ge : vecNormSq c / dMax d hne ^ 2 ≤ ∑ k : ι, c k ^ 2 / d k ^ 2 := by
        rw [vecNormSq_def, Finset.sum_div]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (hd k) 2)
          (pow_le_pow_left₀ (hd k).le (le_dMax d hne k) 2)
      have hratio : dSecondMax d hcard / dMax d hne ≤ vecNormSq c / dMax d hne ^ 2 := by
        rw [div_le_div_iff₀ hdMax_pos (pow_pos hdMax_pos 2)]
        nlinarith
      exact hratio.trans hsum_ge
    rcases lt_or_eq_of_le hS2_ge with hlt | heq
    · exact hequiv.1 hlt hstar
    · exact (hequiv.2.2 heq.symm).mp hstar
  · have hsq : vecNormSq c ≤ dMin d hne ^ 2 * (dSecondMax d hcard / dMax d hne) := by
      have hnn : 0 ≤ vecNorm c := Real.sqrt_nonneg _
      have h1 := pow_le_pow_left₀ hnn hnorm 2
      rw [vecNorm_def, Real.sq_sqrt (vecNormSq_nonneg c), mul_pow,
        Real.sq_sqrt (div_nonneg hd2_pos.le hdMax_pos.le)] at h1
      exact h1
    have hS2_le : ∑ k : ι, c k ^ 2 / d k ^ 2 ≤ dSecondMax d hcard / dMax d hne := by
      have hsum_le : ∑ k : ι, c k ^ 2 / d k ^ 2 ≤ vecNormSq c / dMin d hne ^ 2 := by
        rw [vecNormSq_def, Finset.sum_div]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hdMin_pos 2)
          (pow_le_pow_left₀ hdMin_pos.le (dMin_le d hne k) 2)
      have hratio : vecNormSq c / dMin d hne ^ 2 ≤ dSecondMax d hcard / dMax d hne := by
        rw [div_le_div_iff₀ (pow_pos hdMin_pos 2) hdMax_pos]
        have hmul : vecNormSq c * dMax d hne ≤ dMin d hne ^ 2 * dSecondMax d hcard := by
          have h := mul_le_mul_of_nonneg_right hsq hdMax_pos.le
          have hr : dMin d hne ^ 2 * (dSecondMax d hcard / dMax d hne) * dMax d hne =
              dMin d hne ^ 2 * dSecondMax d hcard := by field_simp [hdMax_pos.ne']
          linarith
        linarith
      exact hsum_le.trans hratio
    rcases lt_or_eq_of_le hS2_le with hlt | heq
    · exact hequiv.2.1 hlt hcomp
    · exact (hequiv.2.2 heq).mpr hcomp

/-- **Corollary 6.6**: for `c > 0` and `0 < t ≤ √n`, if `𝐌(c, t c)^#` is an
M-matrix, then the group inverse `(α D_c - c cᵀ)^#` of the Laplacian of the recoverable complete
network is an M-matrix. -/
theorem isMMatrix_drazinInverse_recoverableLaplacian_of_star_smul [DecidableEq ι] [Nonempty ι]
    {c : ι → ℝ} (hc : IsPosFn c) {t : ℝ} (ht_pos : 0 < t)
    (ht_le : t ≤ Real.sqrt (Fintype.card ι))
    (hstar : (drazinInverse (starSchrodingerMatrix c (t • c))).IsMMatrix) :
    (drazinInverse (recoverableCDMatrix c c)).IsMMatrix := by
  have htc : IsPosFn (t • c) := fun k ↦ by simpa [Pi.smul_apply] using mul_pos ht_pos (hc k)
  by_cases hcard : 2 ≤ Fintype.card ι
  · have hne : Nonempty ι := ‹Nonempty ι›
    have hequiv := star_complete_mMatrix_equivalence hcard hc htc
    dsimp only at hequiv
    have hS2 : ∑ k : ι, c k ^ 2 / (t • c) k ^ 2 = (Fintype.card ι : ℝ) / t ^ 2 := by
      have hterm : ∀ k : ι, c k ^ 2 / (t • c) k ^ 2 = 1 / t ^ 2 := fun k ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp [(hc k).ne', ht_pos.ne']
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have ht_sq : t ^ 2 ≤ (Fintype.card ι : ℝ) := by
      have h1 := pow_le_pow_left₀ ht_pos.le ht_le 2
      rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at h1
    have hS2_ge_one : 1 ≤ ∑ k : ι, c k ^ 2 / (t • c) k ^ 2 := by
      rw [hS2, one_le_div (sq_pos_of_pos ht_pos)]
      exact ht_sq
    have hratio_le_one : dSecondMax (t • c) hcard / dMax (t • c) hne ≤ 1 := by
      rw [div_le_one (htc.dMax_pos hne)]
      exact dSecondMax_le_dMax (t • c) hcard
    have hcomp_tc : (drazinInverse (recoverableCDMatrix c (t • c))).IsMMatrix := by
      rcases lt_or_eq_of_le (hratio_le_one.trans hS2_ge_one) with hlt | heq
      · exact hequiv.1 hlt hstar
      · exact (hequiv.2.2 heq.symm).mp hstar
    have hsmul := (isMMatrix_drazinInverse_recoverableCDMatrix_smul_iff hc hc ht_pos zero_lt_one).mp
    rw [one_smul] at hsmul
    exact hsmul hcomp_tc
  · have hcard1 : Fintype.card ι = 1 := by
      have hpos : 0 < Fintype.card ι := Fintype.card_pos
      omega
    have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hzero : recoverableCDMatrix c c = 0 := by
      ext i j
      have hij : i = j := Subsingleton.elim i j
      subst hij
      simp only [recoverableCDMatrix_apply, ↓reduceIte, Matrix.zero_apply]
      have huniv : (Finset.univ : Finset ι) = {i} := by ext k; simp [Subsingleton.elim k i]
      rw [huniv, Finset.sum_singleton]
      have hci : c i ≠ 0 := (hc i).ne'
      field_simp [hci]
      ring
    rw [hzero]
    have hdraz0 : drazinInverse (0 : Matrix ι ι ℝ) = 0 := by
      refine (Matrix.eq_drazinInverse_of_group_inverse ?_ ?_ ?_).symm <;> simp
    rw [hdraz0, Matrix.isMMatrix_iff_isZMatrix_and_forall_add_smul_one]
    refine ⟨by rw [Matrix.isZMatrix_iff]; intro i j hij; exact absurd (Subsingleton.elim i j) hij,
      fun ε hε ↦ ?_⟩
    rw [Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
    refine ⟨by rw [Matrix.isZMatrix_iff]; intro i j hij; exact absurd (Subsingleton.elim i j) hij,
      ?_⟩
    exact Matrix.isPMatrix_of_posDef (by
      rw [zero_add]
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
      · rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [Subsingleton.elim i j]
      · rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        obtain ⟨i₀⟩ := ‹Nonempty ι›
        have hxi₀ : x i₀ ≠ 0 := fun h0 ↦ hx (funext fun k ↦ by rw [Subsingleton.elim k i₀, h0]; rfl)
        have hdot_pos : 0 < x ⬝ᵥ x := by
          have huniv : (Finset.univ : Finset ι) = {i₀} := by ext k; simp [Subsingleton.elim k i₀]
          simp only [dotProduct, huniv, Finset.sum_singleton, ← sq]
          exact sq_pos_of_ne_zero hxi₀
        exact mul_pos hε hdot_pos)

/-- **Remark 6.7**: the converse of Corollary 6.6 is false; for `c = (1, 2, 1)ᵀ`,
`(α D_c - c cᵀ)^#` is an M-matrix, whereas `𝐌(c, c)^#` is not an M-matrix. -/
theorem remark_6_7_converse_false :
    let c : Fin 3 → ℝ := ![1, 2, 1]
    (drazinInverse (recoverableCDMatrix c c)).IsMMatrix ∧
      ¬ (drazinInverse (starSchrodingerMatrix c c)).IsMMatrix := by
  intro c
  have hc : IsPosFn c := fun i ↦ by fin_cases i <;> norm_num [c]
  have hdMax : dMax c ⟨0⟩ = 2 := by
    refine le_antisymm ?_ ?_
    · rw [dMax_def, Finset.sup'_le_iff]; intro i _; fin_cases i <;> norm_num [c]
    · have h := le_dMax c ⟨0⟩ 1; simpa [c] using h
  have hd2 : dSecondMax c (by decide) = 1 := by
    have hfilt : (Finset.univ.filter fun k : Fin 3 ↦ c k = dMax c ⟨0⟩) = {1} := by
      rw [hdMax]; ext i; fin_cases i <;> simp [c]
    have hnot2 : ¬ 2 ≤ (Finset.univ.filter fun k : Fin 3 ↦ c k = dMax c ⟨0⟩).card := by
      rw [hfilt]; simp
    simp only [dSecondMax_def, hnot2, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]; intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdMax] at hi
      fin_cases i <;> simp [c] at hi ⊢
    · have hmem : (0 : Fin 3) ∈ Finset.univ.filter fun k : Fin 3 ↦ c k < dMax c ⟨0⟩ := by
        rw [hdMax]; simp [c]
      have h := Finset.le_sup' c hmem; simpa [c] using h
  rw [isMMatrix_drazinInverse_recoverableCDMatrix_iff_dMax_dSecondMax (by decide) hc hc,
    isMMatrix_drazinInverse_starSchrodingerMatrix_iff hc hc,
    hdMax, hd2, Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num [c]

end StarMatrix

end Papers.arxiv_2606_14717

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian M. Cioabă, Abhay Jayarajan, M.
   Rajesh Kannan, Rahul Roy, "Maximizing the algebraic connectivity of graphs of given order and
   size: a proof of a conjecture of Kolokolnikov", arXiv:2608.09879 (v2),
   https://arxiv.org/abs/2608.09879. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Matrix Congruence, Inertia, Schur Complements, and Cauchy Interlacing (`arXiv:2608.09879v2`)

This module formalizes matrix congruence, the inertia triple `(i₊, i₋, i₀)` of a real symmetric
(`IsHermitian`) matrix, Sylvester's law of inertia (`isCongruent_iff_matrixInertia_eq`), the
Schur-complement congruence lemma (`isCongruent_fromBlocks_schurComplement`), Cauchy eigenvalue
interlacing (`ascEigenvalues_submatrix_interlacing`), and the shifted-Laplacian inertia
characterization `lt_algebraicConnectivity_iff_matrixInertia`.

## Main declarations

- `IsCongruent`: matrix congruence $B = P A P^\top$ over $\mathbb{R}$ (`refl`, `symm`, `trans`).
- `matrixInertia`: positive, negative, and zero eigenvalue counts of a real symmetric matrix.
- `ascEigenvalues`: ascending eigenvalues $\lambda_1 \le \dots \le \lambda_n$ of a Hermitian matrix.
- `isCongruent_fromBlocks_schurComplement`: Schur-complement congruence
  around a nonsingular symmetric `(1,1)` block.
- `isCongruent_iff_matrixInertia_eq`: Sylvester's law of inertia.
- `ascEigenvalues_submatrix_interlacing`: Cauchy interlacing.
- `lt_algebraicConnectivity_iff_matrixInertia`: `c < G.algebraicConnectivity` iff
  `G.lapMatrix ℝ - c • 1` has inertia `(|V| - 1, 1, 0)`.

## Source correspondence

- Section 5 (`document.tex`, lines 815–850): Lemma 5.5, Lemma 5.6, Lemma 5.7.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2608_09879

private lemma isUnit_of_mul_eq_one_real {x y : ℝ} (h : x * y = 1) : IsUnit x :=
  isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h)

/-- Matrix congruence over $\mathbb{R}$: `IsCongruent A B` iff $B = P A P^\top$ with
`IsUnit P.det`. -/
def IsCongruent {m : Type*} [Fintype m] [DecidableEq m] (A B : Matrix m m ℝ) : Prop :=
  ∃ P : Matrix m m ℝ, IsUnit P.det ∧ B = P * A * Pᵀ

/-- Definitional unfolding of `IsCongruent`. -/
lemma isCongruent_def {m : Type*} [Fintype m] [DecidableEq m] (A B : Matrix m m ℝ) :
    IsCongruent A B ↔ ∃ P : Matrix m m ℝ, IsUnit P.det ∧ B = P * A * Pᵀ :=
  Iff.rfl

/-- Reflexivity of matrix congruence. -/
@[refl]
theorem isCongruent_refl {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) :
    IsCongruent A A :=
  ⟨1, by simp, by simp⟩

/-- Symmetry of matrix congruence. -/
theorem IsCongruent.symm {m : Type*} [Fintype m] [DecidableEq m] {A B : Matrix m m ℝ}
    (h : IsCongruent A B) :
    IsCongruent B A := by
  obtain ⟨P, hP, rfl⟩ := h
  have hP_inv_det : IsUnit P⁻¹.det := by
    have hmul : (P⁻¹ * P).det = 1 := by rw [Matrix.nonsing_inv_mul _ hP, Matrix.det_one]
    rw [Matrix.det_mul] at hmul
    exact isUnit_of_mul_eq_one_real hmul
  refine ⟨P⁻¹, hP_inv_det, ?_⟩
  have hPT : IsUnit Pᵀ.det := by rwa [Matrix.det_transpose]
  rw [P.transpose_nonsing_inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hP, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hPT, Matrix.mul_one]

/-- Transitivity of matrix congruence. -/
theorem IsCongruent.trans {m : Type*} [Fintype m] [DecidableEq m] {A B C : Matrix m m ℝ}
    (hAB : IsCongruent A B) (hBC : IsCongruent B C) :
    IsCongruent A C := by
  obtain ⟨P₁, hP₁, rfl⟩ := hAB
  obtain ⟨P₂, hP₂, rfl⟩ := hBC
  exact ⟨P₂ * P₁, (Matrix.det_mul P₂ P₁).symm ▸ hP₂.mul hP₁, by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]⟩

/-- The inertia triple $(i_+(A), i_-(A), i_0(A))$ of a real symmetric (`IsHermitian`) matrix. -/
noncomputable def matrixInertia {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.IsHermitian) : ℕ × ℕ × ℕ :=
  ((Finset.univ.filter fun i ↦ 0 < hA.eigenvalues i).card,
    (Finset.univ.filter fun i ↦ hA.eigenvalues i < 0).card,
    (Finset.univ.filter fun i ↦ hA.eigenvalues i = 0).card)

/-- Definitional unfolding of `matrixInertia`. -/
lemma matrixInertia_def {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.IsHermitian) :
    matrixInertia hA =
      ((Finset.univ.filter fun i ↦ 0 < hA.eigenvalues i).card,
        (Finset.univ.filter fun i ↦ hA.eigenvalues i < 0).card,
        (Finset.univ.filter fun i ↦ hA.eigenvalues i = 0).card) :=
  rfl

/-- The ascending eigenvalues $\lambda_1 \le \dots \le \lambda_n$ of a real symmetric matrix. -/
noncomputable def ascEigenvalues {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.IsHermitian) (i : Fin (Fintype.card m)) : ℝ :=
  hA.eigenvalues₀ i.rev

/-- Definitional unfolding of `ascEigenvalues`. -/
lemma ascEigenvalues_def {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.IsHermitian) :
    ascEigenvalues hA = fun i ↦ hA.eigenvalues₀ i.rev :=
  rfl

/-- Pointwise evaluation of `ascEigenvalues`. -/
@[simp, grind =]
lemma ascEigenvalues_apply {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.IsHermitian) (i : Fin (Fintype.card m)) :
    ascEigenvalues hA i = hA.eigenvalues₀ i.rev :=
  rfl

/-- Monotonicity of `ascEigenvalues hA`. -/
theorem ascEigenvalues_mono {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.IsHermitian) :
    Monotone (ascEigenvalues hA) := fun _ _ hij ↦
  hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

private lemma card_filter_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (p : β → Prop) [DecidablePred p] [DecidablePred (fun a ↦ p (e a))] :
    (Finset.univ.filter fun a ↦ p (e a)).card = (Finset.univ.filter p).card :=
  Finset.card_bij (fun a _ ↦ e a) (fun _ ha ↦ by simpa using ha)
    (fun _ _ _ _ h ↦ e.injective h) fun b hb ↦ ⟨e.symm b, by simpa using hb, e.apply_symm_apply b⟩

/-- Expressing `matrixInertia hA` via `hA.eigenvalues₀`. -/
theorem matrixInertia_eq_card_eigenvalues₀ {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    matrixInertia hA =
      ((Finset.univ.filter fun k ↦ 0 < hA.eigenvalues₀ k).card,
        (Finset.univ.filter fun k ↦ hA.eigenvalues₀ k < 0).card,
        (Finset.univ.filter fun k ↦ hA.eigenvalues₀ k = 0).card) := by
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))).symm
  rw [matrixInertia_def]
  refine Prod.ext (card_filter_comp_equiv e (fun k ↦ 0 < hA.eigenvalues₀ k))
    (Prod.ext (card_filter_comp_equiv e (fun k ↦ hA.eigenvalues₀ k < 0))
      (card_filter_comp_equiv e (fun k ↦ hA.eigenvalues₀ k = 0)))

/-- Expressing `matrixInertia hA` via `ascEigenvalues hA`. -/
theorem matrixInertia_eq_card_ascEigenvalues {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    matrixInertia hA =
      ((Finset.univ.filter fun k ↦ 0 < ascEigenvalues hA k).card,
        (Finset.univ.filter fun k ↦ ascEigenvalues hA k < 0).card,
        (Finset.univ.filter fun k ↦ ascEigenvalues hA k = 0).card) := by
  rw [matrixInertia_eq_card_eigenvalues₀]
  refine Prod.ext (card_filter_comp_equiv Fin.revPerm (fun k ↦ 0 < hA.eigenvalues₀ k)).symm
    (Prod.ext (card_filter_comp_equiv Fin.revPerm (fun k ↦ hA.eigenvalues₀ k < 0)).symm
      (card_filter_comp_equiv Fin.revPerm (fun k ↦ hA.eigenvalues₀ k = 0)).symm)

/-- The three components of `matrixInertia hA` sum to `Fintype.card m`. -/
theorem matrixInertia_sum {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.IsHermitian) :
    (matrixInertia hA).1 + (matrixInertia hA).2.1 + (matrixInertia hA).2.2 = Fintype.card m := by
  rw [matrixInertia_def]
  have h1 : ∀ i : m,
      (if 0 < hA.eigenvalues i then 1 else 0) +
        (if hA.eigenvalues i < 0 then 1 else 0) +
        (if hA.eigenvalues i = 0 then 1 else 0) = 1 := fun i ↦ by
    rcases lt_trichotomy (hA.eigenvalues i) 0 with h | h | h
    · simp [h, asymm h, h.ne]
    · simp [h]
    · simp [h, asymm h, h.ne']
  simp_rw [Finset.card_filter, ← Finset.sum_add_distrib, h1, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one]

private lemma isCongruent_diagonal_eigenvalues {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    IsCongruent (Matrix.diagonal hA.eigenvalues) A := by
  let U : Matrix m m ℝ := hA.eigenvectorUnitary
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU_det : IsUnit U.det := by
    have hd : U.det * Uᵀ.det = 1 := by rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
    exact isUnit_of_mul_eq_one_real hd
  refine ⟨U, hU_det, ?_⟩
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hspec

/-- Relating `(matrixInertia hA).1` and `(matrixInertia hA).2.1` to `sigPos` and `sigNeg` of
`A.toQuadraticForm'`. -/
theorem matrixInertia_fst_snd_eq_sigPos_sigNeg {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    (matrixInertia hA).1 = sigPos A.toQuadraticForm' ∧
      (matrixInertia hA).2.1 = sigNeg A.toQuadraticForm' := by
  obtain ⟨U, hU, hAU⟩ := isCongruent_diagonal_eigenvalues hA
  have heq : A.toQuadraticForm'.Equivalent (Matrix.diagonal hA.eigenvalues).toQuadraticForm' := by
    refine ⟨?_⟩
    simpa [← hAU] using Matrix.isometryEquivCongr hU (Matrix.diagonal hA.eigenvalues)
  rw [heq.sigPos_eq, heq.sigNeg_eq, Matrix.toQuadraticForm'_diagonal,
    QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares,
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, matrixInertia_def]
  exact ⟨rfl, rfl⟩

/-- Schur-complement block diagonalization up to congruence: if `Z₁₁` is real symmetric and
nonsingular (`IsUnit Z₁₁.det`), then `Matrix.fromBlocks Z₁₁ Z₁₂ Z₁₂ᵀ Z₂₂` is congruent to
`Matrix.fromBlocks Z₁₁ 0 0 (Z₂₂ - Z₁₂ᵀ * Z₁₁⁻¹ * Z₁₂)`. -/
theorem isCongruent_fromBlocks_schurComplement {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {Z₁₁ : Matrix m m ℝ} (Z₁₂ : Matrix m n ℝ) (Z₂₂ : Matrix n n ℝ)
    (hZ₁₁ : Z₁₁.IsSymm) (hdet : IsUnit Z₁₁.det) :
    IsCongruent (Matrix.fromBlocks Z₁₁ Z₁₂ Z₁₂ᵀ Z₂₂)
      (Matrix.fromBlocks Z₁₁ 0 0 (Z₂₂ - Z₁₂ᵀ * Z₁₁⁻¹ * Z₁₂)) := by
  let P : Matrix (m ⊕ n) (m ⊕ n) ℝ := Matrix.blockLowerShear (-(Z₁₂ᵀ * Z₁₁⁻¹))
  have hP_det : IsUnit P.det := by rw [Matrix.det_blockLowerShear]; exact isUnit_one
  have hPT : Pᵀ = Matrix.blockUpperShear (-(Z₁₁⁻¹ * Z₁₂)) := by
    simp [P, Matrix.transpose_mul, hZ₁₁.inv.eq]
  have hC : Z₁₂ᵀ * Z₁₁⁻¹ * Z₁₁ = Z₁₂ᵀ := Matrix.nonsing_inv_mul_cancel_right Z₁₁ Z₁₂ᵀ hdet
  have hB : Z₁₁ * Z₁₁⁻¹ * Z₁₂ = Z₁₂ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left Z₁₁ Z₁₂ hdet]
  refine ⟨P, hP_det, ?_⟩
  rw [hPT, Matrix.blockLowerShear_mul_fromBlocks_mul_blockUpperShear Z₂₂ hC hB,
    Matrix.genSchurComplement₁₁_def]

private noncomputable def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

private lemma isCongruent_diagonal_realSign {m : Type*} [Fintype m] [DecidableEq m] (d : m → ℝ) :
    IsCongruent (Matrix.diagonal d) (Matrix.diagonal (realSign ∘ d)) := by
  let s : m → ℝ := fun i ↦ if d i = 0 then 1 else (Real.sqrt |d i|)⁻¹
  have hs_pos : ∀ i : m, 0 < s i := fun i ↦ by
    dsimp [s]; split_ifs with h0
    · exact one_pos
    · exact inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr h0))
  let S : Matrix m m ℝ := Matrix.diagonal s
  have hS_det : IsUnit S.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hs_pos i).ne'
  refine ⟨S, hS_det, ?_⟩
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  dsimp [s, realSign]
  rcases lt_trichotomy (d i) 0 with h | h | h
  · have hne : d i ≠ 0 := h.ne
    have hn : ¬ 0 < d i := asymm h
    simp only [hne, hn, h, ↓reduceIte]
    have habs : |d i| = -d i := abs_of_neg h
    have hsq : Real.sqrt (-d i) * Real.sqrt (-d i) = -d i := Real.mul_self_sqrt (by linarith)
    have hsqrt_ne : Real.sqrt (-d i) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    rw [habs]; field_simp; linarith
  · simp [h]
  · have hne : d i ≠ 0 := h.ne'
    simp only [hne, h, ↓reduceIte]
    have habs : |d i| = d i := abs_of_pos h
    have hsq : Real.sqrt (d i) * Real.sqrt (d i) = d i := Real.mul_self_sqrt h.le
    have hsqrt_ne : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    rw [habs]; field_simp; linarith

private lemma antitone_pos_iff_lt_card {N : ℕ} {f : Fin N → ℝ} (hf : Antitone f) (k : Fin N) :
    0 < f k ↔ k.1 < (Finset.univ.filter fun j : Fin N ↦ 0 < f j).card := by
  let P := Finset.univ.filter fun j : Fin N ↦ 0 < f j
  constructor
  · intro hk
    have hsub : Finset.Iic k ⊆ P := fun j hj ↦ by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk.trans_le (hf (Finset.mem_Iic.mp hj))
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hle
    exact hle
  · intro hlt
    by_contra hle0
    have hfk : f k ≤ 0 := not_lt.mp hle0
    have hsub : P ⊆ Finset.Iio k := fun j hj ↦ by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_Iio]
      by_contra hge
      exact absurd (hf (not_lt.mp hge)) (not_le.mpr (hfk.trans_lt hj))
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hle
    exact absurd (hlt.trans_le hle) (lt_irrefl _)

private lemma antitone_neg_iff_sub_le {N : ℕ} {f : Fin N → ℝ} (hf : Antitone f) (k : Fin N) :
    f k < 0 ↔ N - (Finset.univ.filter fun j : Fin N ↦ f j < 0).card ≤ k.1 := by
  let g : Fin N → ℝ := fun j ↦ -f j.rev
  have hg : Antitone g := fun i j hij ↦ neg_le_neg (hf (Fin.rev_le_rev.mpr hij))
  have hcard :
      (Finset.univ.filter fun j : Fin N ↦ 0 < g j).card =
        (Finset.univ.filter fun j : Fin N ↦ f j < 0).card := by
    have h1 :
        (Finset.univ.filter fun j : Fin N ↦ 0 < g j) =
          Finset.univ.filter fun j : Fin N ↦ f j.rev < 0 := by
      ext j; simp [g]
    rw [h1]
    exact card_filter_comp_equiv Fin.revPerm (fun j : Fin N ↦ f j < 0)
  have hpos := antitone_pos_iff_lt_card hg k.rev
  rw [hcard] at hpos
  have hk : (0 < g k.rev) ↔ f k < 0 := by simp [g]
  rw [hk, Fin.val_rev] at hpos
  have hcard_le : (Finset.univ.filter fun j : Fin N ↦ f j < 0).card ≤ N := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun j ↦ f j < 0)
  have hk_lt : k.1 < N := k.2
  change f k < 0 ↔ N - (Finset.univ.filter fun j : Fin N ↦ f j < 0).card ≤ k.1
  rw [hpos]
  constructor <;> intro h <;> omega

/-- Sylvester's law of inertia: two real symmetric matrices `A` and `B` are congruent if and only
if they have the same inertia triple `matrixInertia hA = matrixInertia hB`. -/
theorem isCongruent_iff_matrixInertia_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    IsCongruent A B ↔ matrixInertia hA = matrixInertia hB := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    have heq : (P * A * Pᵀ).toQuadraticForm'.Equivalent A.toQuadraticForm' :=
      ⟨Matrix.isometryEquivCongr hP A⟩
    obtain ⟨hA1, hA2⟩ := matrixInertia_fst_snd_eq_sigPos_sigNeg hA
    obtain ⟨hB1, hB2⟩ := matrixInertia_fst_snd_eq_sigPos_sigNeg hB
    have h1 : (matrixInertia hA).1 = (matrixInertia hB).1 := by rw [hA1, hB1, heq.sigPos_eq]
    have h2 : (matrixInertia hA).2.1 = (matrixInertia hB).2.1 := by rw [hA2, hB2, heq.sigNeg_eq]
    have hsumA := matrixInertia_sum hA
    have hsumB := matrixInertia_sum hB
    exact Prod.ext h1 (Prod.ext h2 (by omega))
  · intro hinert
    have hA_diag :=
      (isCongruent_diagonal_eigenvalues hA).symm.trans
        (isCongruent_diagonal_realSign hA.eigenvalues)
    have hB_diag :=
      (isCongruent_diagonal_eigenvalues hB).symm.trans
        (isCongruent_diagonal_realSign hB.eigenvalues)
    rw [matrixInertia_eq_card_eigenvalues₀, matrixInertia_eq_card_eigenvalues₀] at hinert
    have hp :
        (Finset.univ.filter fun k ↦ 0 < hA.eigenvalues₀ k).card =
          (Finset.univ.filter fun k ↦ 0 < hB.eigenvalues₀ k).card :=
      congrArg Prod.fst hinert
    have hq :
        (Finset.univ.filter fun k ↦ hA.eigenvalues₀ k < 0).card =
          (Finset.univ.filter fun k ↦ hB.eigenvalues₀ k < 0).card :=
      congrArg (Prod.fst ∘ Prod.snd) hinert
    have hsgn0 : realSign ∘ hA.eigenvalues₀ = realSign ∘ hB.eigenvalues₀ := by
      ext k
      simp only [Function.comp_apply, realSign]
      have hpos_iff : 0 < hA.eigenvalues₀ k ↔ 0 < hB.eigenvalues₀ k := by
        rw [antitone_pos_iff_lt_card hA.eigenvalues₀_antitone k,
          antitone_pos_iff_lt_card hB.eigenvalues₀_antitone k, hp]
      have hneg_iff : hA.eigenvalues₀ k < 0 ↔ hB.eigenvalues₀ k < 0 := by
        rw [antitone_neg_iff_sub_le hA.eigenvalues₀_antitone k,
          antitone_neg_iff_sub_le hB.eigenvalues₀_antitone k, hq]
      by_cases hpA : 0 < hA.eigenvalues₀ k
      · have hpB : 0 < hB.eigenvalues₀ k := hpos_iff.mp hpA
        simp [hpA, hpB]
      · have hpB : ¬ 0 < hB.eigenvalues₀ k := mt hpos_iff.mpr hpA
        by_cases hnA : hA.eigenvalues₀ k < 0
        · have hnB : hB.eigenvalues₀ k < 0 := hneg_iff.mp hnA
          simp [hpA, hpB, hnA, hnB]
        · have hnB : ¬ hB.eigenvalues₀ k < 0 := mt hneg_iff.mpr hnA
          simp [hpA, hpB, hnA, hnB]
    have hsgn : realSign ∘ hA.eigenvalues = realSign ∘ hB.eigenvalues := funext fun i ↦
      congr_fun hsgn0 ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)
    rw [hsgn] at hA_diag
    exact hA_diag.trans hB_diag.symm

/-- Reindexing a real symmetric matrix by an equivalence preserves `matrixInertia`. -/
theorem matrixInertia_submatrix_equiv {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] {A : Matrix m₂ m₂ ℝ} (hA : A.IsHermitian) (e : m₁ ≃ m₂) :
    matrixInertia (hA.submatrix e) = matrixInertia hA := by
  have heq : (A.submatrix e e).toQuadraticForm'.Equivalent A.toQuadraticForm' :=
    ⟨Matrix.isometryEquivReindex e.symm A⟩
  obtain ⟨h1L, h2L⟩ := matrixInertia_fst_snd_eq_sigPos_sigNeg (hA.submatrix e)
  obtain ⟨h1R, h2R⟩ := matrixInertia_fst_snd_eq_sigPos_sigNeg hA
  have h1 : (matrixInertia (hA.submatrix e)).1 = (matrixInertia hA).1 := by
    rw [h1L, h1R, heq.sigPos_eq]
  have h2 : (matrixInertia (hA.submatrix e)).2.1 = (matrixInertia hA).2.1 := by
    rw [h2L, h2R, heq.sigNeg_eq]
  have hsumL := matrixInertia_sum (hA.submatrix e)
  have hsumR := matrixInertia_sum hA
  have hcard : Fintype.card m₁ = Fintype.card m₂ := Fintype.card_congr e
  exact Prod.ext h1 (Prod.ext h2 (by omega))

/-- Additivity of `matrixInertia` on block-diagonal matrices `fromBlocks A 0 0 B`. -/
theorem matrixInertia_fromBlocks_zero {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    matrixInertia (Matrix.IsHermitian.fromBlocks hA (by simp) hB :
        (Matrix.fromBlocks A 0 0 B).IsHermitian) =
      ((matrixInertia hA).1 + (matrixInertia hB).1,
        (matrixInertia hA).2.1 + (matrixInertia hB).2.1,
        (matrixInertia hA).2.2 + (matrixInertia hB).2.2) := by
  let hAB : (Matrix.fromBlocks A 0 0 B).IsHermitian :=
    Matrix.IsHermitian.fromBlocks hA (by simp) hB
  have heq :
      (Matrix.fromBlocks A 0 0 B).toQuadraticForm'.Equivalent
        (A.toQuadraticForm'.prod B.toQuadraticForm') :=
    ⟨Matrix.isometryEquivFromBlocks A B⟩
  obtain ⟨h1AB, h2AB⟩ := matrixInertia_fst_snd_eq_sigPos_sigNeg hAB
  obtain ⟨h1A, h2A⟩ := matrixInertia_fst_snd_eq_sigPos_sigNeg hA
  obtain ⟨h1B, h2B⟩ := matrixInertia_fst_snd_eq_sigPos_sigNeg hB
  have h1 : (matrixInertia hAB).1 = (matrixInertia hA).1 + (matrixInertia hB).1 := by
    rw [h1AB, h1A, h1B, heq.sigPos_eq, QuadraticForm.sigPos_prod]
  have h2 : (matrixInertia hAB).2.1 = (matrixInertia hA).2.1 + (matrixInertia hB).2.1 := by
    rw [h2AB, h2A, h2B, heq.sigNeg_eq, QuadraticForm.sigNeg_prod]
  have hsumAB := matrixInertia_sum hAB
  have hsumA := matrixInertia_sum hA
  have hsumB := matrixInertia_sum hB
  rw [Fintype.card_sum] at hsumAB
  have h3 : (matrixInertia hAB).2.2 = (matrixInertia hA).2.2 + (matrixInertia hB).2.2 := by omega
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- Inertia of a real diagonal matrix `Matrix.diagonal d`. -/
theorem matrixInertia_diagonal {m : Type*} [Fintype m] [DecidableEq m] (d : m → ℝ) :
    matrixInertia (Matrix.isHermitian_diagonal d) =
      ((Finset.univ.filter fun i ↦ 0 < d i).card,
        (Finset.univ.filter fun i ↦ d i < 0).card,
        (Finset.univ.filter fun i ↦ d i = 0).card) := by
  let hD := Matrix.isHermitian_diagonal d
  obtain ⟨h1, h2⟩ := matrixInertia_fst_snd_eq_sigPos_sigNeg hD
  rw [Matrix.toQuadraticForm'_diagonal, QuadraticForm.sigPos_weightedSumSquares,
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at h1
  rw [Matrix.toQuadraticForm'_diagonal, QuadraticForm.sigNeg_weightedSumSquares,
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at h2
  have hsum := matrixInertia_sum hD
  have hd_sum :
      (Finset.univ.filter fun i ↦ 0 < d i).card +
          (Finset.univ.filter fun i ↦ d i < 0).card +
          (Finset.univ.filter fun i ↦ d i = 0).card = Fintype.card m := by
    have htrich : ∀ i : m,
        (if 0 < d i then 1 else 0) + (if d i < 0 then 1 else 0) + (if d i = 0 then 1 else 0) = 1 :=
      fun i ↦ by
        rcases lt_trichotomy (d i) 0 with h | h | h
        · simp [h, asymm h, h.ne]
        · simp [h]
        · simp [h, asymm h, h.ne']
    simp_rw [Finset.card_filter, ← Finset.sum_add_distrib, htrich, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one]
  have h3 : (matrixInertia hD).2.2 = (Finset.univ.filter fun i ↦ d i = 0).card := by omega
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- The identity matrix `1 : Matrix m m ℝ` has inertia `(Fintype.card m, 0, 0)`. -/
@[simp]
theorem matrixInertia_one {m : Type*} [Fintype m] [DecidableEq m] :
    matrixInertia (Matrix.isHermitian_one : (1 : Matrix m m ℝ).IsHermitian) =
      (Fintype.card m, 0, 0) := by
  have hcongr :
      matrixInertia (Matrix.isHermitian_one : (1 : Matrix m m ℝ).IsHermitian) =
        matrixInertia (Matrix.isHermitian_diagonal fun _ : m ↦ (1 : ℝ)) := by
    simp only [Matrix.diagonal_one]
  rw [hcongr, matrixInertia_diagonal]
  simp

/-- Cauchy eigenvalue interlacing in ascending order: for any real symmetric matrix `A` and
principal submatrix embedding `f : k ↪ m`, the `i`-th ascending eigenvalue of `A.submatrix f f` lies
between the `i`-th and `(i + (|m| - |k|))`-th ascending eigenvalues of `A`. -/
theorem ascEigenvalues_submatrix_interlacing {k m : Type*} [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] {A : Matrix m m ℝ} (hA : A.IsHermitian) (f : k ↪ m)
    (i : Fin (Fintype.card k)) :
    ascEigenvalues hA ⟨i.1, lt_of_lt_of_le i.2 (Fintype.card_le_of_embedding f)⟩ ≤
        ascEigenvalues (hA.submatrix f) i ∧
      ascEigenvalues (hA.submatrix f) i ≤
        ascEigenvalues hA ⟨i.1 + (Fintype.card m - Fintype.card k), by
          have hle := Fintype.card_le_of_embedding f
          omega⟩ := by
  have hle_card := Fintype.card_le_of_embedding f
  constructor
  · have hlow := hA.eigenvalues₀_le_eigenvalues₀_submatrix f i.rev
    simp only [ascEigenvalues_apply]
    refine le_trans (le_of_eq ?_) hlow
    congr 1; ext
    simp only [Fin.val_rev, Fin.val_cast, Fin.val_addNat]; omega
  · have hupp := hA.eigenvalues₀_submatrix_le f i.rev
    simp only [ascEigenvalues_apply]
    refine le_trans hupp (le_of_eq ?_)
    congr 1; ext
    simp only [Fin.val_castLE, Fin.val_rev]; omega

/-- Inertia `(Fintype.card m - 1, 1, 0)` iff `λ₁ < 0` and `0 < λⱼ` for `j ≥ 1`. -/
theorem matrixInertia_eq_sub_one_one_zero_iff {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    matrixInertia hA = (Fintype.card m - 1, 1, 0) ↔
      ascEigenvalues hA ⟨0, Fintype.card_pos⟩ < 0 ∧
        ∀ j : Fin (Fintype.card m), 1 ≤ j.1 → 0 < ascEigenvalues hA j := by
  set N := Fintype.card m
  have hN : 0 < N := Fintype.card_pos
  constructor
  · intro hinert
    rw [matrixInertia_eq_card_eigenvalues₀] at hinert
    have hp : (Finset.univ.filter fun k ↦ 0 < hA.eigenvalues₀ k).card = N - 1 :=
      congrArg Prod.fst hinert
    have hq : (Finset.univ.filter fun k ↦ hA.eigenvalues₀ k < 0).card = 1 :=
      congrArg (Prod.fst ∘ Prod.snd) hinert
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [ascEigenvalues_apply, antitone_neg_iff_sub_le hA.eigenvalues₀_antitone, hq, Fin.val_rev]
    · rw [ascEigenvalues_apply, antitone_pos_iff_lt_card hA.eigenvalues₀_antitone, hp, Fin.val_rev]
      have hjN : j.1 < N := j.2
      omega
  · rintro ⟨h0_neg, hpos_rest⟩
    rw [matrixInertia_eq_card_ascEigenvalues]
    have hpos_set :
        (Finset.univ.filter fun j : Fin N ↦ 0 < ascEigenvalues hA j) =
          Finset.univ.erase ⟨0, hN⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hj h0
        linarith [h0 ▸ hj]
      · intro hj0
        have hjpos : 1 ≤ j.1 := by
          have : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          omega
        exact hpos_rest j hjpos
    have hneg_set :
        (Finset.univ.filter fun j : Fin N ↦ ascEigenvalues hA j < 0) = {⟨0, hN⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hj
        by_contra hne0
        have hjpos : 1 ≤ j.1 := by
          have : j.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
          omega
        linarith [hpos_rest j hjpos]
      · intro hj0
        exact hj0 ▸ h0_neg
    have hzero_set :
        (Finset.univ.filter fun j : Fin N ↦ ascEigenvalues hA j = 0) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      by_cases hj0 : j.1 = 0
      · have hjz : j = ⟨0, hN⟩ := Fin.ext hj0
        exact (hjz ▸ h0_neg).ne
      · exact (hpos_rest j (by omega)).ne'
    rw [hpos_set, hneg_set, hzero_set, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_singleton, Finset.card_empty]

/-- For every finite simple graph `G` and real shift `c`, `G.lapMatrix ℝ - c • 1` is Hermitian. -/
theorem isHermitian_lapMatrix_sub_smul_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) :
    (G.lapMatrix ℝ - c • (1 : Matrix V V ℝ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, (G.isHermitian_lapMatrix ℝ).eq,
    Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]

/-- Shifting `G.lapMatrix ℝ` by `-c • 1` shifts every ascending eigenvalue by `-c`. -/
theorem ascEigenvalues_lapMatrix_sub_smul_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (i : Fin (Fintype.card V)) :
    ascEigenvalues (isHermitian_lapMatrix_sub_smul_one G c) i = G.ascLapEigenvalue i - c := by
  let hL := G.isHermitian_lapMatrix ℝ
  let hA := isHermitian_lapMatrix_sub_smul_one G c
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B := hL.eigenvectorBasis.reindex e.symm
  let lam : Fin (Fintype.card V) → ℝ := fun k ↦ hL.eigenvalues₀ k - c
  have hlam_anti : Antitone lam := fun _ _ hj ↦ sub_le_sub_right (hL.eigenvalues₀_antitone hj) c
  have hBeig : ∀ k : Fin (Fintype.card V),
      (G.lapMatrix ℝ - c • (1 : Matrix V V ℝ)) *ᵥ ⇑(B k) = lam k • ⇑(B k) := fun k ↦ by
    have hk_eig : G.lapMatrix ℝ *ᵥ ⇑(hL.eigenvectorBasis (e k)) =
        hL.eigenvalues₀ k • ⇑(hL.eigenvectorBasis (e k)) := by
      simpa [Matrix.IsHermitian.eigenvalues, e] using hL.mulVec_eigenvectorBasis (e k)
    have hBk : ⇑(B k) = ⇑(hL.eigenvectorBasis (e k)) := by simp [B]
    rw [Matrix.sub_mulVec, hBk, hk_eig, Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_smul]
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V :=
    Matrix.toEuclideanLin (G.lapMatrix ℝ - c • (1 : Matrix V V ℝ))
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
        (EuclideanSpace.basisFun V ℝ).toBasis T = G.lapMatrix ℝ - c • (1 : Matrix V V ℝ) := by
    ext x y
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, Matrix.one_apply]
  let B' := B.reindex e
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext x y
    rw [LinearMap.toMatrix_apply, B'.coe_toBasis, B'.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTy : T (B' y) = lam (e.symm y) • B' y := by
      apply PiLp.ext; intro z
      simp only [B', OrthonormalBasis.reindex_apply, T, Matrix.toLpLin_apply, PiLp.smul_apply,
        smul_eq_mul, WithLp.ofLp_toLp]
      exact congr_fun (hBeig (e.symm y)) z
    rw [hTy, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal x y]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  have hchar :
      (G.lapMatrix ℝ - c • (1 : Matrix V V ℝ)).charpoly =
        ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) := by
    have h1 : (G.lapMatrix ℝ - c • (1 : Matrix V V ℝ)).charpoly = T.charpoly := by
      rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal (lam ∘ e.symm)).charpoly = T.charpoly := by
      rw [← hT_B', LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hroots :
      (G.lapMatrix ℝ - c • (1 : Matrix V V ℝ)).charpoly.roots =
        Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort :
      ((G.lapMatrix ℝ - c • (1 : Matrix V V ℝ)).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
        List.ofFn lam := by
    rw [hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hlam_anti.sortedGE_ofFn
  have heig0 : hA.eigenvalues₀ = lam :=
    List.ofFn_inj.mp (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)
  rw [ascEigenvalues_apply, heig0, SimpleGraph.ascLapEigenvalue_apply]

/-- **Shifted-Laplacian inertia characterization**: for `0 < c` and `[Nontrivial V]`,
`c < G.algebraicConnectivity` iff `G.lapMatrix ℝ - c • 1` has inertia `(|V| - 1, 1, 0)`. -/
theorem lt_algebraicConnectivity_iff_matrixInertia {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ} (hc : 0 < c) :
    c < G.algebraicConnectivity ↔
      matrixInertia (isHermitian_lapMatrix_sub_smul_one G c) = (Fintype.card V - 1, 1, 0) := by
  rw [matrixInertia_eq_sub_one_one_zero_iff]
  simp_rw [ascEigenvalues_lapMatrix_sub_smul_one]
  rw [SimpleGraph.ascLapEigenvalue_zero]
  constructor
  · intro hlt
    refine ⟨by linarith, fun j hj ↦ ?_⟩
    have h1 : (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)) ≤ j := hj
    have hmono := SimpleGraph.ascLapEigenvalue_mono G h1
    rw [SimpleGraph.ascLapEigenvalue_one_eq_algebraicConnectivity] at hmono
    linarith
  · rintro ⟨_, hrest⟩
    have h1 := hrest ⟨1, Fintype.one_lt_card⟩ le_rfl
    rw [SimpleGraph.ascLapEigenvalue_one_eq_algebraicConnectivity] at h1
    linarith

end Papers.arxiv_2608_09879

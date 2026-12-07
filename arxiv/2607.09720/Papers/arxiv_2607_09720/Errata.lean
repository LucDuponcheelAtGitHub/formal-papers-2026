module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan D. Djordjevic, Nebojsa C. Dincic,
   Mihailo Djuric, "Commutator-based Solutions to $AXA = XAX$ when $A^n = tA^2$",
   arXiv:2607.09720, https://arxiv.org/abs/2607.09720. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09720.CommutatorReduction
public import Papers.arxiv_2607_09720.NilpotentSylvester
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

/-!
# Counterexamples for Verified Source Discrepancies

This module constructs concrete matrix counterexamples over `ℂ` under standard Lean axioms,
witnessing each of the verified mathematical discrepancies in the compiled source manuscript while
satisfying the standing assumptions of the corresponding results:

1. `erratum_sec2_cor_a_counterexample`: refutes the swapped commutator conjugation order
   `f(A) * X₀ * f(A)⁻¹ ∈ commutatorSolSet A (f(A)⁻¹ * Y₀ * f(A))` using a square-cyclic `2 × 2`
   matrix `A = diag(1, 0)` (`A ^ 3 = (1 : ℂ) • A ^ 2`), `X₀ = E₁₂`, and entire `f(z) = 1 + z`.
2. `erratum_sec2_cor_b_counterexample` and `erratum_sec2_cor_b_sqc_counterexample`:
   - on `A = J₂(1) ⊕ 0`, entire `f(z) = 1 + z` and `g(z) = 1 - (1/2) * z` satisfy
     `f(z) * g(z) = 1` for every `z ∈ spectrum ℂ A = {0, 1}`, yet `f(A) * X₀ * g(A)` is not even
     in `ybmeSolSet A`;
   - on square-cyclic `A = J₂(0) ⊕ 1` (`A ^ 3 = (1 : ℂ) • A ^ 2`), the same entire functions
     satisfy `f(z) * g(z) = 1` on `spectrum ℂ A = {0, 1}`, yet `f(A) * g(A) ≠ 1` and
     `f(A) * X₀ * g(A) ∉ commutatorSolSet A (g(A) * Y₀ * f(A))`.
3. `erratum_sec3_remark_counterexample`: refutes `(range A₁.pinv)ᗮ ⊆ ker Y₁` on `A₁ = ex1A₁`
   (`A₁ ^ 2 = 0`), where `Y₁ = diag(1, -1, 0)` satisfies both consistency conditions for
   `A₁ * X₁ - X₁ * A₁ = Y₁`, `v = ![1, 0, 0]` lies in `(range A₁.pinv)ᗮ`, and `Y₁ *ᵥ v ≠ 0`.
4. `erratum_ex1_counterexample`: shows on `ex1A₁` and `Y₁ = diag(1, -1, 0)` that omitting the
   `(1, 0)` and `(1, 2)` entries (`y₁₁` and `y₁₃` in 1-based indexing) from
   `X₀ = ex1A₁.pinv * Y₁ - ex1J * Y₁ * ex1A₁.pinv` neither equals `X₀` nor solves
   `ex1A₁ * X - X * ex1A₁ = Y₁`.
5. `erratum_inhomYBMEsol_counterexample`: refutes the unnegated `B₁₁, B₁₃` sign in
   `R₁_src(X₂₁) = [B₁₁, X₂₁ - B₁₂, B₁₃]` on a consistent `2 × 2` system (`r = 1, w = 0`), where
   all stated admissibility conditions hold at `X₂₁ = 1` yet `X₁₁ = R₁_src(X₂₁) * M.pinv` fails
   to solve `A₁ * X₁ * A₁ - X₁ * A₁ * X₁ = B₁`.
6. `erratum_ybme_nil_2_thm_counterexample` and `erratum_ybme_nil_2_cor_counterexample`:
   - for `r = 2, w = 0` and nonzero nilpotent `X₂₁ = E₁₂`, choosing `Z₂₂ = E₁₁` violates the
     omitted range condition `[0, X₂₁, 0] = [0, X₂₁, 0] * M⁻ * M` and produces
     `X₁ ∉ ybmeSolSet A₁`;
   - for `r = 3, w = 0`, `X₁ = fromBlocks3 E₀₁ 0 0 E₀₂ E₁₂ 0 0 0 0` lies in `ybmeSolSet A₁` with
     `X₂₁ = E₀₂ ≠ 0`, refuting the claim that every homogeneous nilpotent YBME solution has
     `X₂₁ = 0`.

## Source correspondence

* `Djordjevic_Dincic_Djuric-Manuscript.tex`:
  - Section 2 Corollary (a), L138–139: `erratum_sec2_cor_a_counterexample`.
  - Section 2 L134–135 and Corollary (b), L140–142: `erratum_sec2_cor_b_counterexample`,
    `erratum_sec2_cor_b_sqc_counterexample`.
  - Section 3 Remark, L629–631: `erratum_sec3_remark_counterexample`.
  - Section 3 Example 3.1, L665–670: `erratum_ex1_counterexample`.
  - Section 3.1 Theorem 3.3, L728 & L751–775:
    `erratum_inhomYBMEsol_counterexample`.
  - Section 3.1 Theorem 3.4 (L878–921) and Corollary 3.1 (L922–930):
    `erratum_ybme_nil_2_thm_counterexample`, `erratum_ybme_nil_2_cor_counterexample`.
-/

public section

namespace Papers.arxiv_2607_09720

open Matrix

section Section2Errata

open scoped Matrix.Norms.L2Operator

private lemma holomorphicCalculusOn_one_add_id {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (ha : spectrum ℂ A ⊆ (⊤ : TopologicalSpace.Opens ℂ)) :
    TauCeti.holomorphicCalculusOn A ⊤ ha
      (TauCeti.HolomorphicFunctions.of ⊤ (fun z ↦ 1 + z)
        ((differentiableOn_const 1).add differentiableOn_id)) = 1 + A := by
  have hfun : TauCeti.HolomorphicFunctions.of ⊤ (fun z ↦ 1 + z)
      ((differentiableOn_const 1).add differentiableOn_id) =
      1 + TauCeti.HolomorphicFunctions.of ⊤ id differentiableOn_id := by
    apply Subtype.ext; ext z
    simp [TauCeti.HolomorphicFunctions.of_apply]
  rw [hfun, map_add, map_one, TauCeti.holomorphicCalculusOn_id]

private lemma holomorphicCalculusOn_one_sub_half_id {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (ha : spectrum ℂ A ⊆ (⊤ : TopologicalSpace.Opens ℂ)) :
    TauCeti.holomorphicCalculusOn A ⊤ ha
      (TauCeti.HolomorphicFunctions.of ⊤ (fun z ↦ 1 - (1 / 2 : ℂ) * z)
        ((differentiableOn_const 1).sub
          ((differentiableOn_const (1 / 2 : ℂ)).mul differentiableOn_id))) =
      1 - (1 / 2 : ℂ) • A := by
  have hfun : TauCeti.HolomorphicFunctions.of ⊤ (fun z ↦ 1 - (1 / 2 : ℂ) * z)
      ((differentiableOn_const 1).sub
        ((differentiableOn_const (1 / 2 : ℂ)).mul differentiableOn_id)) =
      1 + (-(1 / 2 : ℂ)) • TauCeti.HolomorphicFunctions.of ⊤ id differentiableOn_id := by
    apply Subtype.ext; ext z
    simp [TauCeti.HolomorphicFunctions.of_apply, sub_eq_add_neg]
  rw [hfun, map_add, map_one, _root_.map_smul, TauCeti.holomorphicCalculusOn_id, neg_smul,
    ← sub_eq_add_neg]

/-- Concrete `2 × 2` square-cyclic counterexample showing that for a non-commuting Yang–Baxter
solution `X₀ ∈ commutatorSolSet A Y₀` and an entire function `f(z) = 1 + z` with no zeros on
`spectrum ℂ A`, the conjugated matrix `f(A) * X₀ * f(A)⁻¹` lies in
`commutatorSolSet A (f(A) * Y₀ * f(A)⁻¹)` rather than
`commutatorSolSet A (f(A)⁻¹ * Y₀ * f(A))`. -/
theorem erratum_sec2_cor_a_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let X₀ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let Y₀ : Matrix (Fin 2) (Fin 2) ℂ := A * X₀ - X₀ * A
    let ha : spectrum ℂ A ⊆ (⊤ : TopologicalSpace.Opens ℂ) := Set.subset_univ _
    let f : TauCeti.holomorphicFunctions ⊤ :=
      TauCeti.HolomorphicFunctions.of ⊤ (fun z ↦ 1 + z)
        ((differentiableOn_const 1).add differentiableOn_id)
    let fA : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.holomorphicCalculusOn A ⊤ ha f
    A ^ 3 = (1 : ℂ) • A ^ 2 ∧
      X₀ ∈ commutatorSolSet A Y₀ ∧
      A * X₀ ≠ X₀ * A ∧
      (∀ z : (⊤ : TopologicalSpace.Opens ℂ), (z : ℂ) ∈ spectrum ℂ A → f.val z ≠ 0) ∧
      IsUnit fA ∧
      fA * X₀ * fA⁻¹ ∉ commutatorSolSet A (fA⁻¹ * Y₀ * fA) ∧
      fA * X₀ * fA⁻¹ ∈ commutatorSolSet A (fA * Y₀ * fA⁻¹) := by
  intro A X₀ Y₀ ha f fA
  have hfA : fA = !![2, 0; 0, 1] := by
    dsimp only [fA, f]
    rw [holomorphicCalculusOn_one_add_id A ha]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num
  let invFA : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 0; 0, 1]
  have hmulR : fA * invFA = 1 := by
    rw [hfA]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [invFA, Matrix.mul_apply]
  have hmulL : invFA * fA = 1 := by
    rw [hfA]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [invFA, Matrix.mul_apply]
  have hfUnit : IsUnit fA := ⟨⟨fA, invFA, hmulR, hmulL⟩, rfl⟩
  have hfInv : fA⁻¹ = invFA := Matrix.inv_eq_right_inv hmulR
  have hX₀ : X₀ ∈ commutatorSolSet A Y₀ := by
    rw [mem_commutatorSolSet_iff]
    refine ⟨?_, rfl⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, X₀, Matrix.mul_apply]
  have hspec : ∀ z : ℂ, z ∈ spectrum ℂ A → z = 1 ∨ z = 0 := by
    intro z hz
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, Matrix.det_fin_two] at hz
    have hz' : z - 1 = 0 ∨ z = 0 := by simpa [A] using hz
    rcases hz' with h1 | h0
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr h0
  have hf_nz : ∀ z : (⊤ : TopologicalSpace.Opens ℂ), (z : ℂ) ∈ spectrum ℂ A → f.val z ≠ 0 := by
    intro z hz
    rw [TauCeti.HolomorphicFunctions.of_apply]
    rcases hspec z.1 hz with h1 | h0
    · rw [h1]; norm_num
    · rw [h0]; norm_num
  refine ⟨?_, hX₀, ?_, hf_nz, hfUnit, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, pow_succ, pow_zero, Matrix.mul_apply]
  · intro heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) heq
    simp [A, X₀, Matrix.mul_apply] at h01
  · intro hmem
    rw [mem_commutatorSolSet_iff] at hmem
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hmem.2
    rw [hfInv, hfA] at h01
    simp [A, X₀, Y₀, invFA, Matrix.mul_apply] at h01
    norm_num at h01
  · exact (commutatorSolSet_holomorphic_inv hX₀ ha hf_nz).2.2.1

/-- Concrete `3 × 3` counterexample showing that when `A = J₂(1) ⊕ 0` has a non-simple eigenvalue,
pointwise `f(z) * g(z) = 1` on `spectrum ℂ A` for holomorphic `f, g` does not imply that
`f(A) * X₀ * g(A)` solves `A * X * A = X * A * X` (hence it belongs neither to
`commutatorSolSet A (g(A) * Y₀ * f(A))` nor to `commutatorSolSet A (f(A) * Y₀ * g(A))`). -/
theorem erratum_sec2_cor_b_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, 0; 0, 1, 0; 0, 0, 0]
    let X₀ : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 1; 1, -1, 0]
    let Y₀ : Matrix (Fin 3) (Fin 3) ℂ := A * X₀ - X₀ * A
    let ha : spectrum ℂ A ⊆ (⊤ : TopologicalSpace.Opens ℂ) := Set.subset_univ _
    let f : TauCeti.holomorphicFunctions ⊤ :=
      TauCeti.HolomorphicFunctions.of ⊤ (fun z ↦ 1 + z)
        ((differentiableOn_const 1).add differentiableOn_id)
    let g : TauCeti.holomorphicFunctions ⊤ :=
      TauCeti.HolomorphicFunctions.of ⊤ (fun z ↦ 1 - (1 / 2 : ℂ) * z)
        ((differentiableOn_const 1).sub
          ((differentiableOn_const (1 / 2 : ℂ)).mul differentiableOn_id))
    let fA : Matrix (Fin 3) (Fin 3) ℂ := TauCeti.holomorphicCalculusOn A ⊤ ha f
    let gA : Matrix (Fin 3) (Fin 3) ℂ := TauCeti.holomorphicCalculusOn A ⊤ ha g
    X₀ ∈ commutatorSolSet A Y₀ ∧
      A * X₀ ≠ X₀ * A ∧
      (∀ z ∈ spectrum ℂ A, (1 + z) * (1 - (1 / 2 : ℂ) * z) = 1) ∧
      fA * X₀ * gA ∉ ybmeSolSet A ∧
      fA * X₀ * gA ∉ commutatorSolSet A (gA * Y₀ * fA) ∧
      fA * X₀ * gA ∉ commutatorSolSet A (fA * Y₀ * gA) := by
  intro A X₀ Y₀ ha f g fA gA
  have hfA : fA = 1 + A := holomorphicCalculusOn_one_add_id A ha
  have hgA : gA = 1 - (1 / 2 : ℂ) • A := holomorphicCalculusOn_one_sub_half_id A ha
  have hX₁ : fA * X₀ * gA = !![0, 0, 1; 0, 0, 2; (1 / 2 : ℂ), -1, 0] := by
    rw [hfA, hgA]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, X₀, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hnot_ybme : fA * X₀ * gA ∉ ybmeSolSet A := by
    rw [mem_ybmeSolSet_iff, hX₁]
    intro heq
    have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 2) heq
    simp [A, Matrix.mul_apply, Fin.sum_univ_three] at h22
    norm_num at h22
  refine ⟨?_, ?_, ?_, hnot_ybme,
    fun h ↦ hnot_ybme (commutatorSolSet_subset_ybmeSolSet _ _ h),
    fun h ↦ hnot_ybme (commutatorSolSet_subset_ybmeSolSet _ _ h)⟩
  · rw [mem_commutatorSolSet_iff]
    refine ⟨?_, rfl⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, X₀, Matrix.mul_apply, Fin.sum_univ_three]
  · intro heq
    have h12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 2) heq
    simp [A, X₀, Matrix.mul_apply, Fin.sum_univ_three] at h12
  · intro z hz
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, Matrix.det_fin_three] at hz
    have hz' : z - 1 = 0 ∨ z = 0 := by simpa [A] using hz
    rcases hz' with h1 | h0
    · rw [sub_eq_zero.mp h1]; norm_num
    · rw [h0]; norm_num

/-- Square-cyclic `3 × 3` counterexample (`A = J₂(0) ⊕ 1`, `A ^ 3 = (1 : ℂ) • A ^ 2`) showing that
even under the standing square-cyclic hypothesis, pointwise `f(z) * g(z) = 1` on `spectrum ℂ A`
does not imply `f(A) * g(A) = 1`, and `f(A) * X₀ * g(A)` fails to belong to
`commutatorSolSet A (g(A) * Y₀ * f(A))`. -/
theorem erratum_sec2_cor_b_sqc_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 0; 0, 0, 1]
    let X₀ : Matrix (Fin 3) (Fin 3) ℂ := !![-1, 0, 1; 0, 1, 0; 0, 1, 0]
    let Y₀ : Matrix (Fin 3) (Fin 3) ℂ := A * X₀ - X₀ * A
    let ha : spectrum ℂ A ⊆ (⊤ : TopologicalSpace.Opens ℂ) := Set.subset_univ _
    let f : TauCeti.holomorphicFunctions ⊤ :=
      TauCeti.HolomorphicFunctions.of ⊤ (fun z ↦ 1 + z)
        ((differentiableOn_const 1).add differentiableOn_id)
    let g : TauCeti.holomorphicFunctions ⊤ :=
      TauCeti.HolomorphicFunctions.of ⊤ (fun z ↦ 1 - (1 / 2 : ℂ) * z)
        ((differentiableOn_const 1).sub
          ((differentiableOn_const (1 / 2 : ℂ)).mul differentiableOn_id))
    let fA : Matrix (Fin 3) (Fin 3) ℂ := TauCeti.holomorphicCalculusOn A ⊤ ha f
    let gA : Matrix (Fin 3) (Fin 3) ℂ := TauCeti.holomorphicCalculusOn A ⊤ ha g
    A ^ 3 = (1 : ℂ) • A ^ 2 ∧
      X₀ ∈ commutatorSolSet A Y₀ ∧
      A * X₀ ≠ X₀ * A ∧
      (∀ z ∈ spectrum ℂ A, (1 + z) * (1 - (1 / 2 : ℂ) * z) = 1) ∧
      fA * gA ≠ 1 ∧
      fA * X₀ * gA ∉ commutatorSolSet A (gA * Y₀ * fA) := by
  intro A X₀ Y₀ ha f g fA gA
  have hfA : fA = !![1, 1, 0; 0, 1, 0; 0, 0, 2] := by
    rw [show fA = 1 + A from holomorphicCalculusOn_one_add_id A ha]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num
  have hgA : gA = !![1, -(1 / 2 : ℂ), 0; 0, 1, 0; 0, 0, (1 / 2 : ℂ)] := by
    rw [show gA = 1 - (1 / 2 : ℂ) • A from holomorphicCalculusOn_one_sub_half_id A ha]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [mem_commutatorSolSet_iff]
    refine ⟨?_, rfl⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, X₀, Matrix.mul_apply, Fin.sum_univ_three]
  · intro heq
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 1) heq
    simp [A, X₀, Matrix.mul_apply, Fin.sum_univ_three] at h01
    norm_num at h01
  · intro z hz
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, Matrix.det_fin_three] at hz
    have hz' : z = 0 ∨ z - 1 = 0 := by simpa [A] using hz
    rcases hz' with h0 | h1
    · rw [h0]; norm_num
    · rw [sub_eq_zero.mp h1]; norm_num
  · rw [hfA, hgA]
    intro heq
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 1) heq
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h01
    norm_num at h01
  · rw [mem_commutatorSolSet_iff, hfA, hgA]
    intro hmem
    have h21 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 1) hmem.2
    simp [A, X₀, Y₀, Matrix.mul_apply, Fin.sum_univ_three] at h21
    norm_num at h21

end Section2Errata

section Section3SylvesterErrata

open scoped ComplexOrder

/-- Counterexample showing that for `ex1A₁ = J₂(0) ⊕ 0` (`ex1A₁ ^ 2 = 0`), a matrix `Y₁` can
satisfy both singular Sylvester consistency conditions `ex1A₁ * Y₁ + Y₁ * ex1A₁ = 0` and
`(1 - ex1A₁ * ex1A₁.pinv) * Y₁ * (1 - ex1A₁.pinv * ex1A₁) = 0` while failing the inclusion
`(range ex1A₁.pinv)ᗮ ⊆ ker Y₁`. -/
theorem erratum_sec3_remark_counterexample :
    ex1A₁ ^ 2 = 0 ∧
      let Y₁ : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]
      let v : Fin 3 → ℂ := ![1, 0, 0]
      ex1A₁ * Y₁ + Y₁ * ex1A₁ = 0 ∧
        (1 - ex1A₁ * ex1A₁.pinv) * Y₁ * (1 - ex1A₁.pinv * ex1A₁) = 0 ∧
        (∃ X₁ : Matrix (Fin 3) (Fin 3) ℂ, ex1A₁ * X₁ - X₁ * ex1A₁ = Y₁) ∧
        (∀ w : Fin 3 → ℂ, (∃ u : Fin 3 → ℂ, ex1A₁.pinv *ᵥ u = w) → star w ⬝ᵥ v = 0) ∧
        Y₁ *ᵥ v ≠ 0 := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply]
  · intro Y₁ v
    have hY : Y₁ 1 0 = 0 ∧ Y₁ 1 1 = -Y₁ 0 0 ∧ Y₁ 1 2 = 0 ∧ Y₁ 2 0 = 0 ∧ Y₁ 2 2 = 0 := by
      simp [Y₁]
    obtain ⟨hacca1, hacca2⟩ := (ex1_acca Y₁).mpr hY
    refine ⟨hacca1, hacca2,
      ⟨ex1A₁.pinv * Y₁ - ex1J * Y₁ * ex1A₁.pinv, ex1_particular_sol hY⟩, ?_, ?_⟩
    · refine (range_pinv_orthogonal_eq_ker_general ex1A₁ v).mpr ?_
      ext i; fin_cases i <;> simp [v, mulVec, dotProduct]
    · intro hv0
      have h0 := congrFun hv0 0
      simp [Y₁, v, mulVec, dotProduct, Fin.sum_univ_three] at h0

/-- Counterexample on `ex1A₁ = J₂(0) ⊕ 0` demonstrating that when `Y₁ 0 0 ≠ 0`, the truncated
matrix omitting `Y₁ 0 0` and `Y₁ 0 2` neither equals `ex1A₁.pinv * Y₁ - ex1J * Y₁ * ex1A₁.pinv`
nor solves `ex1A₁ * X - X * ex1A₁ = Y₁`, even though `Y₁` satisfies both consistency conditions.
-/
theorem erratum_ex1_counterexample :
    let Y₁ : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]
    let X₀_src : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, Y₁ 0 1, 0; -Y₁ 2 1, 0, 0]
    ex1A₁ * Y₁ + Y₁ * ex1A₁ = 0 ∧
      (1 - ex1A₁ * ex1A₁.pinv) * Y₁ * (1 - ex1A₁.pinv * ex1A₁) = 0 ∧
      ex1A₁.pinv * Y₁ - ex1J * Y₁ * ex1A₁.pinv ≠ X₀_src ∧
      ex1A₁ * X₀_src - X₀_src * ex1A₁ ≠ Y₁ := by
  intro Y₁ X₀_src
  have hY : Y₁ 1 0 = 0 ∧ Y₁ 1 1 = -Y₁ 0 0 ∧ Y₁ 1 2 = 0 ∧ Y₁ 2 0 = 0 ∧ Y₁ 2 2 = 0 := by
    simp [Y₁]
  obtain ⟨hacca1, hacca2⟩ := (ex1_acca Y₁).mpr hY
  refine ⟨hacca1, hacca2, ?_, ?_⟩
  · rw [ex1_particular_eq Y₁]
    intro heq
    have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 0) heq
    simp [Y₁, X₀_src] at h10
  · exact ex1_source_particular_ne_of_ne_zero (Or.inl (by simp [Y₁]))

end Section3SylvesterErrata

section Section3NilpotentYbmeErrata

open scoped ComplexOrder

/-- Concrete `2 × 2` nilpotent inhomogeneous Yang–Baxter counterexample (`r = 1, w = 0`) showing
that `B₁ = fromBlocks3 (-1) 1 0 (-1) 0 0 0 0 0` is consistent (`X₁_true ∈ inhomYbmeSolSet A₁ B₁`)
and satisfies all stated admissibility and range conditions at `X₂₁ = 1, X₂₂ = 0, X₂₃ = 0`, yet
forming `R₁_src(X₂₁) = [B₁₁, X₂₁ - B₁₂, B₁₃]` without negating `B₁₁` and `B₁₃` produces
`X₁_src ∉ inhomYbmeSolSet A₁ B₁`. -/
theorem erratum_inhomYBMEsol_counterexample :
    let A₁ : Matrix ((Fin 1 ⊕ Fin 1) ⊕ Fin 0) ((Fin 1 ⊕ Fin 1) ⊕ Fin 0) ℂ :=
      fromBlocks3 0 1 0 0 0 0 0 0 0
    let B₁₁ : Matrix (Fin 1) (Fin 1) ℂ := -1
    let B₁₂ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let B₁₃ : Matrix (Fin 1) (Fin 0) ℂ := 0
    let B₂₁ : Matrix (Fin 1) (Fin 1) ℂ := -1
    let B₂₂ : Matrix (Fin 1) (Fin 1) ℂ := 0
    let B₂₃ : Matrix (Fin 1) (Fin 0) ℂ := 0
    let B₁ : Matrix ((Fin 1 ⊕ Fin 1) ⊕ Fin 0) ((Fin 1 ⊕ Fin 1) ⊕ Fin 0) ℂ :=
      fromBlocks3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ 0 0 0
    let X₁_true : Matrix ((Fin 1 ⊕ Fin 1) ⊕ Fin 0) ((Fin 1 ⊕ Fin 1) ⊕ Fin 0) ℂ :=
      fromBlocks3 1 0 0 1 0 0 0 0 0
    let X₂₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let X₂₂ : Matrix (Fin 1) (Fin 1) ℂ := 0
    let X₂₃ : Matrix (Fin 1) (Fin 0) ℂ := 0
    let M : Matrix (Fin 1) ((Fin 1 ⊕ Fin 1) ⊕ Fin 0) ℂ := fromCols (fromCols X₂₁ X₂₂) X₂₃
    let R₁_src : Matrix (Fin 1) ((Fin 1 ⊕ Fin 1) ⊕ Fin 0) ℂ :=
      fromCols (fromCols B₁₁ (X₂₁ - B₁₂)) B₁₃
    let X₁_src : Matrix ((Fin 1 ⊕ Fin 1) ⊕ Fin 0) ((Fin 1 ⊕ Fin 1) ⊕ Fin 0) ℂ :=
      fromBlocks3 (R₁_src * M.pinv) 0 0 X₂₁ X₂₂ X₂₃ 0 0 0
    A₁ ^ 2 = 0 ∧
      X₁_true ∈ inhomYbmeSolSet A₁ B₁ ∧
      X₂₁ ^ 2 = -B₂₁ ∧
      X₂₁ * X₂₂ = -B₂₂ ∧
      X₂₁ * X₂₃ = -B₂₃ ∧
      IsInnerInverse M M.pinv ∧
      R₁_src = R₁_src * M.pinv * M ∧
      X₁_src ∉ inhomYbmeSolSet A₁ B₁ := by
  intro A₁ B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₁ X₁_true X₂₁ X₂₂ X₂₃ M R₁_src X₁_src
  have hMpinv : M.pinv = fromRows (fromRows (1 : Matrix (Fin 1) (Fin 1) ℂ) 0) 0 := by
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i ((j | j) | j) <;> (try exact Fin.elim0 j) <;>
        fin_cases i <;> fin_cases j <;>
        simp [M, X₂₁, X₂₂, X₂₃, Matrix.mul_apply]
    · ext ((i | i) | i) j <;> (try exact Fin.elim0 i) <;>
        fin_cases i <;> fin_cases j <;>
        simp [M, X₂₁, X₂₂, X₂₃, Matrix.mul_apply]
    · rw [IsHermitian]
      ext i j; fin_cases i; fin_cases j
      simp [M, X₂₁, X₂₂, X₂₃, Matrix.mul_apply]
    · rw [IsHermitian]
      ext ((i | i) | i) ((j | j) | j) <;>
        (try exact Fin.elim0 i) <;> (try exact Fin.elim0 j) <;>
        fin_cases i <;> fin_cases j <;>
        simp [M, X₂₁, X₂₂, X₂₃, Matrix.mul_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, (isReflexiveInverse_pinv M).isInnerInverse, ?_, ?_⟩
  · dsimp only [A₁]
    rw [sq, fromBlocks3_mul]
    simp
  · rw [mem_inhomYbmeSolSet_iff]
    dsimp only [A₁, X₁_true, B₁, B₁₁, B₁₂, B₁₃, B₂₁, B₂₂, B₂₃]
    rw [fromBlocks3_mul, fromBlocks3_mul, fromBlocks3_mul, fromBlocks3_mul, fromBlocks3_sub]
    simp
  · simp [X₂₁, B₂₁]
  · simp [X₂₁, X₂₂, B₂₂]
  · simp [X₂₁, X₂₃, B₂₃]
  · rw [hMpinv]
    ext i ((j | j) | j) <;> (try exact Fin.elim0 j) <;>
      fin_cases i <;> fin_cases j <;>
      simp [R₁_src, M, B₁₁, B₁₂, B₁₃, X₂₁, X₂₂, X₂₃, Matrix.mul_apply]
  · rw [mem_inhomYbmeSolSet_iff]
    intro heq
    have hX₁₁_src : R₁_src * M.pinv = (-1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hMpinv]
      ext i j; fin_cases i; fin_cases j
      simp [R₁_src, B₁₁, B₁₂, B₁₃, X₂₁, Matrix.mul_apply]
    dsimp only [A₁, X₁_src, B₁, B₁₁, B₁₂, B₁₃, B₂₁, B₂₂, B₂₃] at heq
    rw [hX₁₁_src, fromBlocks3_mul, fromBlocks3_mul, fromBlocks3_mul, fromBlocks3_mul,
      fromBlocks3_sub] at heq
    have heq' : (1 : Matrix (Fin 1) (Fin 1) ℂ) = -1 := by simpa [X₂₁, X₂₂, X₂₃] using heq
    have h00 := congrArg (fun N : Matrix (Fin 1) (Fin 1) ℂ ↦ N 0 0) heq'
    norm_num at h00

/-- Concrete `4 × 4` counterexample (`r = 2, w = 0`) showing that in the homogeneous nilpotent
Yang–Baxter equation `A₁ * X₁ * A₁ = X₁ * A₁ * X₁` (`A₁ ^ 2 = 0`), choosing an arbitrary parameter
`Z₂₂` for a nonzero nilpotent `X₂₁` (`X₂₁ ^ 2 = 0`) without imposing the range condition
`[0, X₂₁, 0] = [0, X₂₁, 0] * M⁻ * M` yields a matrix `X₁ ∉ ybmeSolSet A₁`. -/
theorem erratum_ybme_nil_2_thm_counterexample :
    let A₁ : Matrix ((Fin 2 ⊕ Fin 2) ⊕ Fin 0) ((Fin 2 ⊕ Fin 2) ⊕ Fin 0) ℂ :=
      fromBlocks3 0 1 0 0 0 0 0 0 0
    let X₂₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let Z₂₂ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let Z₂₃ : Matrix (Fin 2) (Fin 0) ℂ := 0
    let X₂₂ : Matrix (Fin 2) (Fin 2) ℂ := (1 - X₂₁ᵀ * X₂₁) * Z₂₂
    let X₂₃ : Matrix (Fin 2) (Fin 0) ℂ := (1 - X₂₁ᵀ * X₂₁) * Z₂₃
    let M : Matrix (Fin 2) ((Fin 2 ⊕ Fin 2) ⊕ Fin 0) ℂ := fromCols (fromCols X₂₁ X₂₂) X₂₃
    let R₁ : Matrix (Fin 2) ((Fin 2 ⊕ Fin 2) ⊕ Fin 0) ℂ := fromCols (fromCols 0 X₂₁) 0
    let X₁₁ : Matrix (Fin 2) (Fin 2) ℂ := R₁ * M.pinv
    let X₁ : Matrix ((Fin 2 ⊕ Fin 2) ⊕ Fin 0) ((Fin 2 ⊕ Fin 2) ⊕ Fin 0) ℂ :=
      fromBlocks3 X₁₁ 0 0 X₂₁ X₂₂ X₂₃ 0 0 0
    A₁ ^ 2 = 0 ∧
      X₂₁ ≠ 0 ∧
      X₂₁ ^ 2 = 0 ∧
      IsInnerInverse X₂₁ X₂₁ᵀ ∧
      IsInnerInverse M M.pinv ∧
      R₁ ≠ R₁ * M.pinv * M ∧
      X₁ ∉ ybmeSolSet A₁ := by
  intro A₁ X₂₁ Z₂₂ Z₂₃ X₂₂ X₂₃ M R₁ X₁₁ X₁
  have hX₂₂ : X₂₂ = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X₂₂, X₂₁, Z₂₂, Matrix.mul_apply]
  have hnot_ybme : X₁ ∉ ybmeSolSet A₁ := by
    rw [mem_ybmeSolSet_iff]
    dsimp only [A₁, X₁]
    rw [fromBlocks3_mul, fromBlocks3_mul, fromBlocks3_mul, fromBlocks3_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one,
      add_zero, zero_add, fromBlocks3_ext_iff]
    intro h
    have h12 : X₂₁ = X₁₁ * X₂₂ := h.2.1
    rw [hX₂₂] at h12
    have h01 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ ↦ N 0 1) h12
    simp [X₂₁, Matrix.mul_apply] at h01
  refine ⟨?_, ?_, ?_, ?_, (isReflexiveInverse_pinv M).isInnerInverse, ?_, hnot_ybme⟩
  · dsimp only [A₁]
    rw [sq, fromBlocks3_mul]
    simp
  · intro hz
    have h01 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ ↦ N 0 1) hz
    simp [X₂₁] at h01
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [X₂₁, sq, Matrix.mul_apply]
  · rw [isInnerInverse_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [X₂₁]
  · intro hrange
    apply hnot_ybme
    rw [mem_ybmeSolSet_iff]
    dsimp only [A₁, X₁, X₁₁]
    rw [fromBlocks3_mul, fromBlocks3_mul, fromBlocks3_mul, fromBlocks3_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one,
      add_zero, zero_add, fromBlocks3_ext_iff]
    have hXM : (R₁ * M.pinv) * M = R₁ := hrange.symm
    have h11 : R₁ * M.pinv * X₂₁ = 0 := by
      ext i j
      exact congrArg (fun N ↦ N i (Sum.inl (Sum.inl j))) hXM
    have h12 : R₁ * M.pinv * X₂₂ = X₂₁ := by
      ext i j
      exact congrArg (fun N ↦ N i (Sum.inl (Sum.inr j))) hXM
    have h13 : R₁ * M.pinv * X₂₃ = 0 := by
      ext i j; exact Fin.elim0 j
    have h21 : X₂₁ * X₂₁ = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [X₂₁, Matrix.mul_apply]
    have h22 : X₂₁ * X₂₂ = 0 := by
      rw [hX₂₂]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [X₂₁, Matrix.mul_apply]
    have h23 : X₂₁ * X₂₃ = 0 := by
      ext i j; exact Fin.elim0 j
    simp [h11, h12, h13, h21, h22, h23]

/-- Concrete `6 × 6` counterexample (`r = 3, w = 0`) exhibiting a non-commuting homogeneous
Yang–Baxter solution `X₁ ∈ ybmeSolSet A₁` for `A₁ ^ 2 = 0` whose `(2, 1)` block `X₂₁` is nonzero,
refuting the claim that all solutions to `A₁ * X₁ * A₁ = X₁ * A₁ * X₁` have vanishing `(2, 1)`
block. -/
theorem erratum_ybme_nil_2_cor_counterexample :
    let A₁ : Matrix ((Fin 3 ⊕ Fin 3) ⊕ Fin 0) ((Fin 3 ⊕ Fin 3) ⊕ Fin 0) ℂ :=
      fromBlocks3 0 1 0 0 0 0 0 0 0
    let X₁₁ : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    let X₂₁ : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 0, 0; 0, 0, 0]
    let X₂₂ : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 1; 0, 0, 0]
    let X₁ : Matrix ((Fin 3 ⊕ Fin 3) ⊕ Fin 0) ((Fin 3 ⊕ Fin 3) ⊕ Fin 0) ℂ :=
      fromBlocks3 X₁₁ 0 0 X₂₁ X₂₂ 0 0 0 0
    A₁ ^ 2 = 0 ∧
      X₁ ∈ ybmeSolSet A₁ ∧
      A₁ * X₁ ≠ X₁ * A₁ ∧
      X₂₁ ≠ 0 ∧
      (∀ (B₁₁ B₁₂ : Matrix (Fin 3) (Fin 3) ℂ) (B₁₃ : Matrix (Fin 3) (Fin 0) ℂ)
         (B₂₂ : Matrix (Fin 3) (Fin 3) ℂ) (B₂₃ : Matrix (Fin 3) (Fin 0) ℂ)
         (B₃₁ B₃₂ : Matrix (Fin 0) (Fin 3) ℂ) (B₃₃ : Matrix (Fin 0) (Fin 0) ℂ),
         X₁ ≠ fromBlocks3 B₁₁ B₁₂ B₁₃ 0 B₂₂ B₂₃ B₃₁ B₃₂ B₃₃) := by
  intro A₁ X₁₁ X₂₁ X₂₂ X₁
  have hX₂₁_ne : X₂₁ ≠ 0 := by
    intro hz
    have h02 := congrArg (fun N : Matrix (Fin 3) (Fin 3) ℂ ↦ N 0 2) hz
    simp [X₂₁] at h02
  refine ⟨?_, ?_, ?_, hX₂₁_ne, ?_⟩
  · dsimp only [A₁]
    rw [sq, fromBlocks3_mul]
    simp
  · rw [mem_ybmeSolSet_iff]
    dsimp only [A₁, X₁]
    rw [fromBlocks3_mul, fromBlocks3_mul, fromBlocks3_mul, fromBlocks3_mul]
    have h11 : X₁₁ * X₂₁ = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [X₁₁, X₂₁, Matrix.mul_apply, Fin.sum_univ_three]
    have h12 : X₁₁ * X₂₂ = X₂₁ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [X₁₁, X₂₁, X₂₂, Matrix.mul_apply, Fin.sum_univ_three]
    have h21 : X₂₁ * X₂₁ = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [X₂₁, Matrix.mul_apply, Fin.sum_univ_three]
    have h22 : X₂₁ * X₂₂ = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [X₂₁, X₂₂, Matrix.mul_apply, Fin.sum_univ_three]
    simp [h11, h12, h21, h22]
  · dsimp only [A₁, X₁]
    rw [fromBlocks3_mul, fromBlocks3_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one,
      add_zero, zero_add]
    intro heq
    rw [fromBlocks3_ext_iff] at heq
    exact hX₂₁_ne heq.1
  · intro B₁₁ B₁₂ B₁₃ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃ heq
    dsimp only [X₁] at heq
    rw [fromBlocks3_ext_iff] at heq
    exact hX₂₁_ne heq.2.2.2.1

end Section3NilpotentYbmeErrata

end Papers.arxiv_2607_09720

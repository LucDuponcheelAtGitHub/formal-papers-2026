/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour-Eddine Fahssi, "The limits of Schur
   multipliers in Pólya conversion problems for the $q$-permanent function", arXiv:2605.24349v2,
   https://arxiv.org/abs/2605.24349v1. Original paper copyright (c) 2026 Nour-Eddine Fahssi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2605_24349.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Structure and Geometry of Preserver Exponents

Section 3 of `arXiv:2605.24349v2` in `namespace Papers.arxiv_2605_24349` (Theorem 3.1 items 1--8,
Example 3.2 `n = 3`, explicit basis `L428--450`, and Subsection 3.1 `L453--469`):

* `preserverSubmodule`, `preserverExponents_eq_preserverSubmodule`,
  `trace_eq_zero_of_mem_preserverSubmodule`, `transpose_mem_preserverSubmodule`,
  `permMatrix_mul_mem_preserverSubmodule`, `mul_permMatrix_mem_preserverSubmodule`.
* `mem_preserverSubmodule_iff_monge_trace`, `mem_preserverSubmodule_iff_exists_add`,
  `mem_preserverSubmodule_iff_frobenius`, `permSpanSubmodule`,
  `mem_permSpanSubmodule_iff_uniform_sums`, `rank_le_two_of_mem_preserverSubmodule`,
  `rank_cpowMatrix_eq_one`.
* `basisMatR`, `basisMatS`, `preserverBasis`, `finrank_preserverSubmodule`,
  `basisMat_fin_three_eq`, `symmetric_ternary_mem_preserverSubmodule`,
  `pow_three_mem_preserverSubmodule`.
* `incidenceMap`, `preserverCompatLattice`, `preserverCompatLattice_free_rank`,
  `unitCirclePreservers_eq_iUnion`, `norm_ge_of_mem_coset`,
  `unitCirclePreservers_inter_ball_eq_of_Ioo` (principal branch `Complex.cpow`:
  `log(exp(2π i θ))` is `2π i θ` on `(-1/2, 1/2]` and `2π i (θ - 1)` on `(1/2, 1)`).
* `mem_preserverCompatLattice_three_iff`, `exampleThreeParticular`,
  `σTrace_exampleThreeParticular`, `unitCirclePreservers_three_eq_iUnion`.
-/

public section

namespace Papers.arxiv_2605_24349

open Finset Matrix
open scoped Matrix

/-! ### 1. Preserver submodule and equality with `preserverExponents` (Theorem 3.1, item 1) -/

section SubmoduleAndEquality

/-- The vector subspace $\mathcal{R}_n \le \mathbb{R}^{n \times n}$ of real matrices whose
$\sigma$-trace vanishes for every permutation $\sigma \in \mathfrak{S}_n$. -/
def preserverSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := { R | ∀ σ : Equiv.Perm (Fin n), σTrace σ R = 0 }
  zero_mem' σ := by simp
  add_mem' hA hB σ := by simp [hA σ, hB σ]
  smul_mem' c R hR σ := by simp [hR σ]

theorem preserverSubmodule_def (n : ℕ) :
    (preserverSubmodule n : Set (Matrix (Fin n) (Fin n) ℝ)) =
      { R | ∀ σ : Equiv.Perm (Fin n), σTrace σ R = 0 } := by rfl

@[simp]
theorem mem_preserverSubmodule_iff {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} :
    R ∈ preserverSubmodule n ↔ ∀ σ : Equiv.Perm (Fin n), σTrace σ R = 0 := by rfl

/-- Every matrix in `preserverSubmodule n` has trace zero, so `preserverSubmodule n ≤ sl_n(ℝ)`. -/
theorem trace_eq_zero_of_mem_preserverSubmodule {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ preserverSubmodule n) : R.trace = 0 := by
  rw [← σTrace_one]; exact (mem_preserverSubmodule_iff.mp hR) 1

/-- Theorem 3.1 (1): for `q ≠ 0`, `preserverExponents n q` coincides with
`preserverSubmodule n`. -/
theorem preserverExponents_eq_preserverSubmodule (n : ℕ) {q : ℂ} (hq : q ≠ 0) :
    preserverExponents n q = (preserverSubmodule n : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  ext R; rw [mem_preserverExponents_iff, SetLike.mem_coe, mem_preserverSubmodule_iff]
  constructor
  · intro hR σ
    have hz0 : (2 : ℂ) ≠ 0 := by norm_num
    have hqeq : ∀ A : Matrix (Fin n) (Fin n) ℂ,
        ∑ τ : Equiv.Perm (Fin n),
          (q ^ τ.invLength * (2 : ℂ) ^ ((σTrace τ R : ℝ) : ℂ)) * diagProd τ A =
        ∑ τ : Equiv.Perm (Fin n), q ^ τ.invLength * diagProd τ A := fun A ↦ by
      have hA := hR 2 hz0 (by norm_num) A
      rw [qPermanent_cpowMatrix_hadamard hz0, Matrix.qPermanent_def] at hA
      simpa only [diagProd_def] using hA
    have hcpow : (2 : ℂ) ^ ((σTrace σ R : ℝ) : ℂ) = 1 :=
      mul_left_cancel₀ (pow_ne_zero σ.invLength hq)
        (by simpa using eq_of_sum_diagProd_eq _ _ hqeq σ)
    have hreal : (((2 : ℝ) ^ (σTrace σ R) : ℝ) : ℂ) = 1 := by
      rwa [Complex.ofReal_cpow (by norm_num)]
    have hrpow : (2 : ℝ) ^ (σTrace σ R) = 1 := by exact_mod_cast hreal
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h; simp [hrpow] at this
    · have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h; simp [hrpow] at this
  · intro hR z hz _ A
    rw [qPermanent_cpowMatrix_hadamard hz, Matrix.qPermanent_def]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hR σ, Complex.ofReal_zero, Complex.cpow_zero, mul_one, diagProd_def]

theorem mem_preserverExponents_iff_mem_preserverSubmodule {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    {R : Matrix (Fin n) (Fin n) ℝ} :
    R ∈ preserverExponents n q ↔ R ∈ preserverSubmodule n := by
  change R ∈ preserverExponents n q ↔ R ∈ (preserverSubmodule n : Set (Matrix (Fin n) (Fin n) ℝ))
  rw [preserverExponents_eq_preserverSubmodule n hq]

end SubmoduleAndEquality

/-! ### 2. Symmetries, Monge condition, additive decomposition, and Frobenius duality -/

section SymmetriesAndMonge

/-- Theorem 3.1 (2a): `preserverSubmodule n` is invariant under transposition. -/
theorem transpose_mem_preserverSubmodule {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ preserverSubmodule n) : Rᵀ ∈ preserverSubmodule n := fun σ ↦ by
  rw [σTrace_transpose]; exact hR σ⁻¹

/-- Theorem 3.1 (2b): `preserverSubmodule n` is invariant under row permutations. -/
theorem permMatrix_mul_mem_preserverSubmodule {n : ℕ} (τ : Equiv.Perm (Fin n))
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ preserverSubmodule n) :
    τ.permMatrix ℝ * R ∈ preserverSubmodule n := fun σ ↦ by
  rw [σTrace_permMatrix_mul]; exact hR (σ * τ⁻¹)

/-- Theorem 3.1 (2c): `preserverSubmodule n` is invariant under column permutations. -/
theorem mul_permMatrix_mem_preserverSubmodule {n : ℕ} (ν : Equiv.Perm (Fin n))
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ preserverSubmodule n) :
    R * ν.permMatrix ℝ ∈ preserverSubmodule n := fun σ ↦ by
  rw [σTrace_mul_permMatrix]; exact hR (ν⁻¹ * σ)

private lemma exists_perm_apply_two {n : ℕ} {i₁ i₂ a b : Fin n}
    (hi : i₁ ≠ i₂) (hab : a ≠ b) : ∃ π : Equiv.Perm (Fin n), π i₁ = a ∧ π i₂ = b := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap i₁ a
  have hτ2 : τ i₂ ≠ a := fun h ↦ hi (τ.injective (h.trans (Equiv.swap_apply_left i₁ a).symm)).symm
  refine ⟨Equiv.swap (τ i₂) b * τ, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, τ, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hτ2.symm hab
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

private lemma monge_of_mem_preserverSubmodule {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ preserverSubmodule n) (i₁ i₂ a b : Fin n) :
    R i₁ a + R i₂ b = R i₁ b + R i₂ a := by
  by_cases hi : i₁ = i₂; · subst hi; ring
  by_cases hab : a = b; · subst hab; ring
  obtain ⟨π₀, hπ₁, hπ₂⟩ := exists_perm_apply_two hi hab
  let π₁ : Equiv.Perm (Fin n) := π₀ * Equiv.swap i₁ i₂
  have hdiff : σTrace π₀ R - σTrace π₁ R =
      (R i₁ (π₀ i₁) + R i₂ (π₀ i₂)) - (R i₁ (π₁ i₁) + R i₂ (π₁ i₂)) := by
    simp only [σTrace_def, ← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩)]
    have hzero : ∑ k ∈ ((Finset.univ : Finset (Fin n)).erase i₁).erase i₂,
        (R k (π₀ k) - R k (π₁ k)) = 0 := Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      simp [π₁, Equiv.swap_apply_of_ne_of_ne hk.2.1 hk.1]
    rw [hzero, add_zero]; ring
  have hπ₁1 : π₁ i₁ = b := by simp [π₁, hπ₂]
  have hπ₁2 : π₁ i₂ = a := by simp [π₁, hπ₁]
  rw [hR π₀, hR π₁, sub_self, hπ₁, hπ₂, hπ₁1, hπ₁2] at hdiff; linarith

/-- Theorem 3.1 (3a) and Subsection 3.1 (Monge condition): `R ∈ preserverSubmodule n` iff `R`
has zero trace and satisfies `R i₁ a + R i₂ b = R i₁ b + R i₂ a`. -/
theorem mem_preserverSubmodule_iff_monge_trace {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} :
    R ∈ preserverSubmodule n ↔
      (∀ i₁ i₂ a b : Fin n, R i₁ a + R i₂ b = R i₁ b + R i₂ a) ∧ R.trace = 0 := by
  constructor
  · intro hR
    exact ⟨monge_of_mem_preserverSubmodule hR, trace_eq_zero_of_mem_preserverSubmodule hR⟩
  · rintro ⟨hM, htr⟩ σ
    simp only [Matrix.trace, Matrix.diag] at htr
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [σTrace_def]
    · have : NeZero n := ⟨hn.ne'⟩
      have huv : ∀ i j : Fin n, R i j = R i 0 + (R 0 j - R 0 0) := fun i j ↦ by
        linarith [hM i 0 j 0]
      have hsum : ∑ i : Fin n, R i 0 + ∑ j : Fin n, (R 0 j - R 0 0) = 0 := by
        rw [← Finset.sum_add_distrib, ← htr]
        exact Finset.sum_congr rfl fun i _ ↦ (huv i i).symm
      calc σTrace σ R = ∑ i : Fin n, (R i 0 + (R 0 (σ i) - R 0 0)) := by
            rw [σTrace_def]; exact Finset.sum_congr rfl fun i _ ↦ huv i (σ i)
        _ = ∑ i : Fin n, R i 0 + ∑ i : Fin n, (R 0 (σ i) - R 0 0) := Finset.sum_add_distrib
        _ = ∑ i : Fin n, R i 0 + ∑ j : Fin n, (R 0 j - R 0 0) := by
            congr 1; exact Equiv.sum_comp σ (fun j ↦ R 0 j - R 0 0)
        _ = 0 := hsum

/-- Theorem 3.1 (3b): `R ∈ preserverSubmodule n` iff `R i j = u i + v j` for vectors `u, v`
satisfying `∑ i, u i + ∑ j, v j = 0`. -/
theorem mem_preserverSubmodule_iff_exists_add {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} :
    R ∈ preserverSubmodule n ↔
      ∃ u v : Fin n → ℝ, (∀ i j : Fin n, R i j = u i + v j) ∧
        ∑ i : Fin n, u i + ∑ j : Fin n, v j = 0 := by
  constructor
  · intro hR
    rcases mem_preserverSubmodule_iff_monge_trace.mp hR with ⟨hM, htr⟩
    simp only [Matrix.trace, Matrix.diag] at htr
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, 0, fun i ↦ Fin.elim0 i, by simp⟩
    · have : NeZero n := ⟨hn.ne'⟩
      refine ⟨fun i ↦ R i 0, fun j ↦ R 0 j - R 0 0, fun i j ↦ by linarith [hM i 0 j 0], ?_⟩
      rw [← Finset.sum_add_distrib, ← htr]
      exact Finset.sum_congr rfl fun i _ ↦ by linarith [hM i 0 i 0]
  · rintro ⟨u, v, huv, hsum⟩ σ
    calc σTrace σ R = ∑ i : Fin n, (u i + v (σ i)) := by
          rw [σTrace_def]; exact Finset.sum_congr rfl fun i _ ↦ huv i (σ i)
      _ = ∑ i : Fin n, u i + ∑ i : Fin n, v (σ i) := Finset.sum_add_distrib
      _ = ∑ i : Fin n, u i + ∑ j : Fin n, v j := by congr 1; exact Equiv.sum_comp σ v
      _ = 0 := hsum

/-- Normalized potential decomposition for `n ≥ 1`: `R i j = u i + v j` with
`∑ i, u i = 0` and `∑ j, v j = 0`. -/
theorem mem_preserverSubmodule_iff_exists_add_zero_sum {n : ℕ} [NeZero n]
    {R : Matrix (Fin n) (Fin n) ℝ} :
    R ∈ preserverSubmodule n ↔
      ∃ u v : Fin n → ℝ, (∀ i j : Fin n, R i j = u i + v j) ∧
        (∑ i : Fin n, u i = 0) ∧ (∑ j : Fin n, v j = 0) := by
  rw [mem_preserverSubmodule_iff_exists_add]
  constructor
  · rintro ⟨u, v, huv, hsum⟩
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    let c : ℝ := (∑ i : Fin n, u i) / (n : ℝ)
    refine ⟨fun i ↦ u i - c, fun j ↦ v j + c, fun i j ↦ by rw [huv i j]; ring, ?_, ?_⟩
    · simp [Finset.sum_sub_distrib, c]; field_simp [hn]; ring
    · simp [Finset.sum_add_distrib, c]; field_simp [hn]; linarith
  · rintro ⟨u, v, huv, hu, hv⟩; exact ⟨u, v, huv, by rw [hu, hv, add_zero]⟩

/-- Subsection 3.1 (Frobenius orthogonality): `R ∈ preserverSubmodule n` iff `R` is
Frobenius-orthogonal to every permutation matrix `σ.permMatrix ℝ`. -/
theorem mem_preserverSubmodule_iff_frobenius {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} :
    R ∈ preserverSubmodule n ↔
      ∀ σ : Equiv.Perm (Fin n),
        (∑ i : Fin n, ∑ j : Fin n, (σ.permMatrix ℝ) i j * R i j) = 0 := by
  simp only [mem_preserverSubmodule_iff, σTrace_eq_sum_permMatrix_mul]

/-- The linear span of the $n \times n$ permutation matrices over $\mathbb{R}$, forming the
Frobenius orthogonal complement $\mathcal{R}_n^\perp$. -/
def permSpanSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  Submodule.span ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ σ.permMatrix ℝ)

theorem permSpanSubmodule_def (n : ℕ) :
    permSpanSubmodule n =
      Submodule.span ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ σ.permMatrix ℝ) := by rfl

private lemma matrix_eq_sum_single_real {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℝ) := by
  ext a b; rw [Matrix.sum_apply]
  have hi : ∑ i : Fin n, (∑ j : Fin n, M i j • Matrix.single i j (1 : ℝ)) a b =
      ∑ i : Fin n, ∑ j : Fin n, M i j * (if i = a ∧ j = b then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.single_apply]
  rw [hi, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b] <;> simp +contextual
  · intro i _ hi'; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi']
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma frobenius_eq_zero_of_uniform_sums {n : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hrow : ∀ i : Fin n, ∑ j : Fin n, M i j = c) (hcol : ∀ j : Fin n, ∑ i : Fin n, M i j = c)
    (hR : R ∈ preserverSubmodule n) :
    (∑ i : Fin n, ∑ j : Fin n, M i j * R i j) = 0 := by
  obtain ⟨u, v, huv, hsum⟩ := mem_preserverSubmodule_iff_exists_add.mp hR
  calc (∑ i : Fin n, ∑ j : Fin n, M i j * R i j)
      = ∑ i : Fin n, ∑ j : Fin n, (M i j * u i + M i j * v j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [huv i j, mul_add]
    _ = (∑ i : Fin n, u i * ∑ j : Fin n, M i j) + (∑ j : Fin n, v j * ∑ i : Fin n, M i j) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]; congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = c * (∑ i : Fin n, u i + ∑ j : Fin n, v j) := by
        simp only [hrow, hcol, ← Finset.sum_mul]; ring
    _ = 0 := by rw [hsum, mul_zero]

/-- Frobenius orthogonality characterization of `permSpanSubmodule n`: a matrix belongs to
`permSpanSubmodule n` iff it is Frobenius-orthogonal to `preserverSubmodule n`. -/
theorem mem_permSpanSubmodule_iff_frobenius_preserver {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ permSpanSubmodule n ↔
      ∀ R ∈ preserverSubmodule n, (∑ i : Fin n, ∑ j : Fin n, M i j * R i j) = 0 := by
  constructor
  · intro hM R hR
    induction hM using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨σ, rfl⟩; rw [σTrace_eq_sum_permMatrix_mul]; exact hR σ
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul a x _ hx =>
      simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
  · intro hM; by_contra hnot
    have hq : (permSpanSubmodule n).mkQ M ≠ 0 := by
      rw [ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hnot
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero ℝ hq
    let f : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ := g ∘ₗ (permSpanSubmodule n).mkQ
    let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ f (Matrix.single i j (1 : ℝ))
    have hf_eq : ∀ A : Matrix (Fin n) (Fin n) ℝ,
        f A = ∑ i : Fin n, ∑ j : Fin n, A i j * R i j := fun A ↦ by
      conv_lhs => rw [matrix_eq_sum_single_real A]
      simp only [map_sum, map_smul, smul_eq_mul, R, Matrix.of_apply]
    have hR : R ∈ preserverSubmodule n := by
      rw [mem_preserverSubmodule_iff_frobenius]; intro σ; rw [← hf_eq]
      have hmem : σ.permMatrix ℝ ∈ permSpanSubmodule n := Submodule.subset_span ⟨σ, rfl⟩
      simp [f, (Submodule.Quotient.mk_eq_zero _).mpr hmem]
    exact hg ((hf_eq M).trans (hM R hR))

/-- Subsection 3.1 (Duality): a matrix lies in `permSpanSubmodule n` iff it has uniform row
sums and column sums. -/
theorem mem_permSpanSubmodule_iff_uniform_sums {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ permSpanSubmodule n ↔
      ∃ c : ℝ, (∀ i : Fin n, ∑ j : Fin n, M i j = c) ∧
        (∀ j : Fin n, ∑ i : Fin n, M i j = c) := by
  constructor
  · intro hM
    induction hM using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨σ, rfl⟩; refine ⟨1, fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [Finset.sum_eq_single (σ i)]
        · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
        · intro k _ hk
          simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hk.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single (σ⁻¹ j)]
        · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
        · intro k _ hk
          have hne : σ k ≠ j := fun h ↦ hk (by rw [← h]; simp)
          simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
    | zero => exact ⟨0, fun _ ↦ by simp, fun _ ↦ by simp⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨cx, hxr, hxc⟩; rcases hy with ⟨cy, hyr, hyc⟩
      exact ⟨cx + cy, fun i ↦ by simp [Finset.sum_add_distrib, hxr, hyr],
        fun j ↦ by simp [Finset.sum_add_distrib, hxc, hyc]⟩
    | smul a x _ hx =>
      rcases hx with ⟨cx, hxr, hxc⟩
      exact ⟨a * cx, fun i ↦ by simp [← Finset.mul_sum, hxr],
        fun j ↦ by simp [← Finset.mul_sum, hxc]⟩
  · rintro ⟨c, hrow, hcol⟩
    exact mem_permSpanSubmodule_iff_frobenius_preserver.mpr
      fun R hR ↦ frobenius_eq_zero_of_uniform_sums hrow hcol hR

/-- Frobenius orthogonality characterization of `preserverSubmodule n`: a matrix belongs to
`preserverSubmodule n` iff it is Frobenius-orthogonal to `permSpanSubmodule n`. -/
theorem mem_preserverSubmodule_iff_frobenius_permSpan {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} :
    R ∈ preserverSubmodule n ↔
      ∀ M ∈ permSpanSubmodule n, (∑ i : Fin n, ∑ j : Fin n, M i j * R i j) = 0 := by
  constructor
  · intro hR M hM; exact mem_permSpanSubmodule_iff_frobenius_preserver.mp hM R hR
  · intro hR; rw [mem_preserverSubmodule_iff_frobenius]
    intro σ; exact hR (σ.permMatrix ℝ) (Submodule.subset_span ⟨σ, rfl⟩)

end SymmetriesAndMonge

/-! ### 3. Rank bounds and rank-one exponential factorization (Theorem 3.1, item 4) -/

section RankProperties

/-- Theorem 3.1 (4a): every matrix in `preserverSubmodule n` has rank at most `2`. -/
theorem rank_le_two_of_mem_preserverSubmodule {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ preserverSubmodule n) : R.rank ≤ 2 := by
  obtain ⟨u, v, huv, -⟩ := mem_preserverSubmodule_iff_exists_add.mp hR
  let L : ℝ × ℝ →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun p ↦ p.1 • u + p.2 • (fun _ ↦ (1 : ℝ))
      map_add' := fun p q ↦ by ext i; simp; ring
      map_smul' := fun c p ↦ by ext i; simp; ring }
  have hle : LinearMap.range R.mulVecLin ≤ LinearMap.range L := by
    rintro y ⟨x, rfl⟩; refine ⟨(∑ j : Fin n, x j, ∑ j : Fin n, v j * x j), ?_⟩; ext i
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    calc (∑ j : Fin n, x j) * u i + (∑ j : Fin n, v j * x j) * 1
        = ∑ j : Fin n, (u i + v j) * x j := by
          rw [mul_one, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin n, R i j * x j := Finset.sum_congr rfl fun j _ ↦ by rw [huv i j]
  calc R.rank = Module.finrank ℝ (LinearMap.range R.mulVecLin) := rfl
    _ ≤ Module.finrank ℝ (LinearMap.range L) := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℝ (ℝ × ℝ) := L.finrank_range_le
    _ = 2 := by simp [Module.finrank_prod, Module.finrank_self]

/-- Outer-product factorization of `cpowMatrix z R` when `R ∈ preserverSubmodule n`. -/
theorem cpowMatrix_eq_vecMulVec_of_mem_preserverSubmodule {n : ℕ} {z : ℂ} (hz : z ≠ 0)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ preserverSubmodule n) :
    ∃ a b : Fin n → ℂ, (∀ i, a i ≠ 0) ∧ (∀ j, b j ≠ 0) ∧
      cpowMatrix z R = Matrix.vecMulVec a b := by
  obtain ⟨u, v, huv, -⟩ := mem_preserverSubmodule_iff_exists_add.mp hR
  refine ⟨fun i ↦ z ^ (u i : ℂ), fun j ↦ z ^ (v j : ℂ),
    fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hz),
    fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hz), ?_⟩
  ext i j
  simp only [cpowMatrix_apply, Matrix.vecMulVec_apply, huv i j, Complex.ofReal_add,
    Complex.cpow_add _ _ hz]

/-- Theorem 3.1 (4b): for `n ≥ 1`, `z ≠ 0`, and `R ∈ preserverSubmodule n`, the entrywise
exponential matrix `z ^ R` has rank `1`. -/
theorem rank_cpowMatrix_eq_one {n : ℕ} [NeZero n] {z : ℂ} (hz : z ≠ 0)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ preserverSubmodule n) :
    (cpowMatrix z R).rank = 1 := by
  obtain ⟨a, b, ha, hb, hfac⟩ := cpowMatrix_eq_vecMulVec_of_mem_preserverSubmodule hz hR
  have hrange : LinearMap.range (cpowMatrix z R).mulVecLin = Submodule.span ℂ ({a} : Set _) := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      have hy : (cpowMatrix z R).mulVec x = (∑ j : Fin n, b j * x j) • a := by
        ext i; simp only [Matrix.mulVec, dotProduct, hfac, Matrix.vecMulVec_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Matrix.mulVecLin_apply, hy]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton a))
    · rw [Submodule.span_singleton_le_iff_mem]; refine ⟨Pi.single 0 (b 0)⁻¹, ?_⟩; ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hfac, Matrix.vecMulVec_apply,
        Pi.single_apply]
      rw [Finset.sum_eq_single 0]
      · simp [mul_assoc, mul_inv_cancel₀ (hb 0)]
      · intro j _ hj; simp [hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Matrix.rank, hrange, finrank_span_singleton (fun h ↦ ha 0 (congrFun h 0))]

/-- Nullity of `cpowMatrix z R` is `n - 1` when `n ≥ 1` and `z ≠ 0`. -/
theorem finrank_ker_cpowMatrix_eq {n : ℕ} [NeZero n] {z : ℂ} (hz : z ≠ 0)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ preserverSubmodule n) :
    Module.finrank ℂ (LinearMap.ker (cpowMatrix z R).mulVecLin) = n - 1 := by
  have hrk := (cpowMatrix z R).mulVecLin.finrank_range_add_finrank_ker
  change (cpowMatrix z R).rank + Module.finrank ℂ (LinearMap.ker (cpowMatrix z R).mulVecLin) =
    Module.finrank ℂ (Fin n → ℂ) at hrk
  rw [rank_cpowMatrix_eq_one hz hR, Module.finrank_pi, Fintype.card_fin] at hrk
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n); omega

end RankProperties

/-! ### 4. Explicit `(2n - 2)`-element basis and dimension (Theorem 3.1, item 5) -/

section BasisAndDimension

/-- Basis matrices $R_i^{(n)}$ ($i : \mathrm{Fin}\, n$) with $1$ in column $i$ outside the last
row and $-1$ in the last row outside column $i$. -/
def basisMatR (n : ℕ) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (a b : Fin n) ↦
    if (a : ℕ) + 1 ≠ n ∧ b = i then 1 else if (a : ℕ) + 1 = n ∧ b ≠ i then -1 else 0

theorem basisMatR_def (n : ℕ) (i : Fin n) :
    basisMatR n i = Matrix.of fun (a b : Fin n) ↦
      if (a : ℕ) + 1 ≠ n ∧ b = i then 1 else if (a : ℕ) + 1 = n ∧ b ≠ i then -1 else 0 := by rfl

@[simp]
theorem basisMatR_apply (n : ℕ) (i a b : Fin n) :
    basisMatR n i a b =
      if (a : ℕ) + 1 ≠ n ∧ b = i then 1 else if (a : ℕ) + 1 = n ∧ b ≠ i then -1 else 0 := by rfl

/-- Basis matrices $S_j^{(n)}$ ($j : \mathrm{Fin}\,(n - 2)$, representing 1-based row $j + 2$)
with $1$ across row $j + 1$ and $-1$ across the last row. -/
def basisMatS (n : ℕ) (j : Fin (n - 2)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (a _ : Fin n) ↦
    if (a : ℕ) = (j : ℕ) + 1 then 1 else if (a : ℕ) + 1 = n then -1 else 0

theorem basisMatS_def (n : ℕ) (j : Fin (n - 2)) :
    basisMatS n j = Matrix.of fun (a _ : Fin n) ↦
      if (a : ℕ) = (j : ℕ) + 1 then 1 else if (a : ℕ) + 1 = n then -1 else 0 := by rfl

@[simp]
theorem basisMatS_apply (n : ℕ) (j : Fin (n - 2)) (a b : Fin n) :
    basisMatS n j a b =
      if (a : ℕ) = (j : ℕ) + 1 then 1 else if (a : ℕ) + 1 = n then -1 else 0 := by rfl

theorem basisMatR_mem_preserverSubmodule (n : ℕ) (i : Fin n) :
    basisMatR n i ∈ preserverSubmodule n := by
  rw [mem_preserverSubmodule_iff_exists_add]; have hn : 0 < n := Fin.pos i
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  refine ⟨fun a ↦ if (a : ℕ) + 1 = n then -1 else 0, fun b ↦ if b = i then 1 else 0,
    fun a b ↦ by by_cases ha : (a : ℕ) + 1 = n <;> by_cases hb : b = i <;> simp [ha, hb], ?_⟩
  have hu : (∑ a : Fin n, if (a : ℕ) + 1 = n then (-1 : ℝ) else 0) = -1 := by
    rw [Finset.sum_eq_single_of_mem last (Finset.mem_univ _) fun a _ ha ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp [last]; omega)) ha]
    simp [last, (by omega : n - 1 + 1 = n)]
  have hv : (∑ b : Fin n, if b = i then (1 : ℝ) else 0) = 1 := by simp
  rw [hu, hv, neg_add_cancel]

theorem basisMatS_mem_preserverSubmodule (n : ℕ) (j : Fin (n - 2)) :
    basisMatS n j ∈ preserverSubmodule n := by
  rw [mem_preserverSubmodule_iff_exists_add]; have hj : (j : ℕ) < n - 2 := j.isLt
  let rowJ : Fin n := ⟨(j : ℕ) + 1, by omega⟩; let last : Fin n := ⟨n - 1, by omega⟩
  let u : Fin n → ℝ := fun a ↦
    if (a : ℕ) = (j : ℕ) + 1 then 1 else if (a : ℕ) + 1 = n then -1 else 0
  refine ⟨u, fun _ ↦ 0, fun _ _ ↦ by simp [u], ?_⟩
  have hne : rowJ ≠ last := fun h ↦ by
    have := congrArg Fin.val h; dsimp [rowJ, last] at this; omega
  have hu : ∀ a : Fin n, u a = (if a = rowJ then (1 : ℝ) else 0) - if a = last then 1 else 0 :=
    fun a ↦ by
      by_cases h1 : a = rowJ
      · subst h1; simp [u, rowJ, hne]
      · by_cases h2 : a = last
        · subst h2; have h1' : (last : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hne (Fin.ext h.symm)
          simp [u, h1', (by dsimp [last]; omega : (last : ℕ) + 1 = n), hne.symm]
        · have h1' : (a : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ h1 (Fin.ext h)
          have h2' : (a : ℕ) + 1 ≠ n := fun h ↦ h2 (Fin.ext (by dsimp [last]; omega))
          simp [u, h1', h2', h1, h2]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_congr rfl fun a _ ↦ hu a,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]

private def compatIndexSet (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦
    ((p.1 : ℕ) ≠ 0 ∧ (p.2 : ℕ) ≠ 0) ∨ ((p.1 : ℕ) + 1 = n ∧ (p.2 : ℕ) = 0)

private lemma eq_zero_of_vanish_outside_compatIndex {n : ℕ} (hn : 1 ≤ n)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ preserverSubmodule n)
    (hout : ∀ i j : Fin n, (i, j) ∉ compatIndexSet n → D i j = 0) : D = 0 := by
  have : NeZero n := ⟨by omega⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · ext i j; fin_cases i; fin_cases j
    simpa [σTrace_def] using (mem_preserverSubmodule_iff.mp hD) 1
  · have hmt := mem_preserverSubmodule_iff_monge_trace.mp hD
    have hrow0 : ∀ b : Fin n, D 0 b = 0 := fun b ↦
      hout 0 b (by simp [compatIndexSet]; omega)
    have hmid : ∀ a : Fin n, (a : ℕ) + 1 < n → ∀ b : Fin n, D a b = 0 := fun a ha b ↦ by
      rcases eq_or_ne a 0 with rfl | ha0
      · exact hrow0 b
      · have := hout a 0 (by simp [compatIndexSet, ha.ne])
        linarith [hmt.1 a 0 b 0, hrow0 b, hrow0 0]
    ext a b; rw [Matrix.zero_apply]
    by_cases ha : (a : ℕ) + 1 < n
    · exact hmid a ha b
    · have hm : D a b = D a a := by linarith [hmt.1 a 0 b a, hrow0 b, hrow0 a]
      have htr : D.trace = D a a := by
        simp only [Matrix.trace, Matrix.diag_apply]
        exact Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun k _ hk ↦
          hmid k (by have := k.isLt; by_contra hnot; apply hk; ext; omega) k
      rw [hm, ← htr, hmt.2]

private def preserverBasisVec (n : ℕ) : Fin n ⊕ Fin (n - 2) → preserverSubmodule n
  | Sum.inl i => ⟨basisMatR n i, basisMatR_mem_preserverSubmodule n i⟩
  | Sum.inr j => ⟨basisMatS n j, basisMatS_mem_preserverSubmodule n j⟩

private lemma preserverBasisVec_linearIndependent (n : ℕ) (hn : 2 ≤ n) :
    LinearIndependent ℝ (preserverBasisVec n) := by
  have : NeZero n := ⟨by omega⟩; rw [Fintype.linearIndependent_iff]; intro g hg
  have h1n : (1 : ℕ) ≠ n := by omega
  have hmat : (∑ i : Fin n, g (Sum.inl i) • basisMatR n i) +
      (∑ j : Fin (n - 2), g (Sum.inr j) • basisMatS n j) = 0 := by
    have h1 := congrArg Subtype.val hg
    simp only [Fintype.sum_sum_type, ZeroMemClass.coe_zero] at h1
    simpa [preserverBasisVec] using h1
  have hrow0 : ∀ b : Fin n, g (Sum.inl b) = 0 := fun b ↦ by
    have h0b := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M 0 b) hmat
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, basisMatS_apply, basisMatR_apply, Fin.val_zero, zero_add, h1n,
      Nat.zero_ne_add_one, ne_eq, not_false_eq_true, true_and, ↓reduceIte, mul_zero,
      Finset.sum_const_zero, add_zero] at h0b
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun i _ hi ↦ by simp [Ne.symm hi]]
      at h0b
    simpa using h0b
  rintro (i | j)
  · exact hrow0 i
  · let rowJ : Fin n := ⟨(j : ℕ) + 1, by omega⟩
    have hJ0 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M rowJ 0) hmat
    have hJ_ne : (rowJ : ℕ) + 1 ≠ n := by dsimp [rowJ]; omega
    have hS_val : ∀ j' : Fin (n - 2), basisMatS n j' rowJ 0 = if j' = j then 1 else 0 := fun j' ↦
      by
        by_cases hjj : j' = j
        · subst hjj; simp [rowJ]
        · have hne : (rowJ : ℕ) ≠ (j' : ℕ) + 1 := fun h ↦
            hjj (Fin.ext (by dsimp [rowJ] at h; omega))
          simp [basisMatS_apply, hne, hJ_ne, hjj]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, hrow0, zero_mul, Finset.sum_const_zero, zero_add, hS_val] at hJ0
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun j' _ hj' ↦ by simp [hj']] at hJ0
    simpa using hJ0

private lemma preserverBasisVec_span (n : ℕ) (hn : 2 ≤ n) :
    ⊤ ≤ Submodule.span ℝ (Set.range (preserverBasisVec n)) := by
  have : NeZero n := ⟨by omega⟩; rintro ⟨M, hM⟩ _; have h1n : (1 : ℕ) ≠ n := by omega
  let c : Fin n → ℝ := fun i ↦ M 0 i
  let d : Fin (n - 2) → ℝ := fun j ↦ M ⟨(j : ℕ) + 1, by omega⟩ 0 - M 0 0
  let R : Matrix (Fin n) (Fin n) ℝ :=
    (∑ i : Fin n, c i • basisMatR n i) + (∑ j : Fin (n - 2), d j • basisMatS n j)
  have hR_mem : R ∈ preserverSubmodule n := Submodule.add_mem _
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (basisMatR_mem_preserverSubmodule n i))
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (basisMatS_mem_preserverSubmodule n j))
  have hMR : M = R := by
    refine sub_eq_zero.mp (eq_zero_of_vanish_outside_compatIndex (by omega)
      (Submodule.sub_mem _ hM hR_mem) fun a b hab ↦ ?_)
    simp only [compatIndexSet, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_and, not_not, Matrix.sub_apply, sub_eq_zero] at hab ⊢
    rcases Nat.eq_zero_or_pos (a : ℕ) with ha0 | ha_pos
    · have ha_eq : a = 0 := Fin.ext ha0; subst ha_eq
      simp only [R, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        basisMatS_apply, basisMatR_apply, Fin.val_zero, zero_add, h1n, Nat.zero_ne_add_one,
        ne_eq, not_false_eq_true, true_and, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun i _ hi ↦ by simp [Ne.symm hi]]
      simp [c]
    · have hb_eq : b = 0 := Fin.ext (hab.1 ha_pos.ne'); subst hb_eq
      have ha_lt : (a : ℕ) + 1 < n := by
        have := a.isLt; have hne : (a : ℕ) + 1 ≠ n := fun h ↦ hab.2 h rfl; omega
      let j₀ : Fin (n - 2) := ⟨(a : ℕ) - 1, by omega⟩
      have ha_eq : (a : ℕ) = (j₀ : ℕ) + 1 := by dsimp [j₀]; omega
      have hsumR : ∑ i : Fin n, c i * basisMatR n i a 0 = M 0 0 := by
        rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) fun i _ hi ↦ by
          simp [ha_lt.ne, Ne.symm hi]]
        simp [c, ha_lt.ne]
      have hsumS : ∑ j : Fin (n - 2), d j * basisMatS n j a 0 = d j₀ := by
        rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _) fun j _ hj ↦ by
          have hjne : (a : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hj (Fin.ext (by omega))
          simp [hjne, ha_lt.ne]]
        simp [ha_eq]
      have ha_fin : (⟨(j₀ : ℕ) + 1, by omega⟩ : Fin n) = a := Fin.ext ha_eq.symm
      simp only [R, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        hsumR, hsumS, d, ha_fin]; ring
  have hsum_eq : (⟨M, hM⟩ : preserverSubmodule n) =
      ∑ x : Fin n ⊕ Fin (n - 2), (Sum.elim c d x) • preserverBasisVec n x := by
    apply SetLike.coe_eq_coe.mp
    have h1 : ((∑ x : Fin n ⊕ Fin (n - 2),
        (Sum.elim c d x) • preserverBasisVec n x : preserverSubmodule n) :
          Matrix (Fin n) (Fin n) ℝ) = R := by
      simp [R, Fintype.sum_sum_type, preserverBasisVec]
    exact hMR.trans h1.symm
  rw [hsum_eq]
  exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- Explicit `(2n - 2)`-element basis of `preserverSubmodule n` for `n ≥ 2` consisting of
`basisMatR n i` (`i : Fin n`) and `basisMatS n j` (`j : Fin (n - 2)`). -/
noncomputable def preserverBasis (n : ℕ) (hn : 2 ≤ n) :
    Module.Basis (Fin n ⊕ Fin (n - 2)) ℝ (preserverSubmodule n) :=
  Module.Basis.mk (preserverBasisVec_linearIndependent n hn) (preserverBasisVec_span n hn)

@[simp]
theorem preserverBasis_apply_inl (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    ((preserverBasis n hn (Sum.inl i) : preserverSubmodule n) : Matrix (Fin n) (Fin n) ℝ) =
      basisMatR n i := by simp [preserverBasis, preserverBasisVec]

@[simp]
theorem preserverBasis_apply_inr (n : ℕ) (hn : 2 ≤ n) (j : Fin (n - 2)) :
    ((preserverBasis n hn (Sum.inr j) : preserverSubmodule n) : Matrix (Fin n) (Fin n) ℝ) =
      basisMatS n j := by simp [preserverBasis, preserverBasisVec]

/-- Theorem 3.1 (5): the dimension of `preserverSubmodule n` over `ℝ` is `2 * n - 2`. -/
theorem finrank_preserverSubmodule (n : ℕ) :
    Module.finrank ℝ (preserverSubmodule n) = 2 * n - 2 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · have htop : preserverSubmodule 0 = ⊤ := by
        ext R; simp [mem_preserverSubmodule_iff, σTrace_def]
      have : Subsingleton (Matrix (Fin 0) (Fin 0) ℝ) :=
        ⟨fun A B ↦ by ext i; exact Fin.elim0 i⟩
      rw [htop, finrank_top]; exact Module.finrank_zero_of_subsingleton
    · have hbot : preserverSubmodule 1 = ⊥ := by
        ext R; rw [Submodule.mem_bot, mem_preserverSubmodule_iff]
        refine ⟨fun hR ↦ ?_, fun hR σ ↦ by simp [hR]⟩
        have h00 : R 0 0 = 0 := by simpa [σTrace_def] using hR 1
        ext i j; fin_cases i; fin_cases j; exact h00
      rw [hbot, finrank_bot]
  · rw [Module.finrank_eq_card_basis (preserverBasis n hn), Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]; omega

/-- Explicit `n = 3` concrete basis matrices `R₁⁽³⁾, R₂⁽³⁾, R₃⁽³⁾, S₂⁽³⁾` (L446--449). -/
theorem basisMat_fin_three_eq :
    basisMatR 3 0 = !![1, 0, 0; 1, 0, 0; 0, -1, -1] ∧
    basisMatR 3 1 = !![0, 1, 0; 0, 1, 0; -1, 0, -1] ∧
    basisMatR 3 2 = !![0, 0, 1; 0, 0, 1; -1, -1, 0] ∧
    basisMatS 3 0 = !![0, 0, 0; 1, 1, 1; -1, -1, -1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · ext i j; fin_cases i <;> fin_cases j <;> simp

end BasisAndDimension

/-! ### 5. Symmetric ternary product closure (Theorem 3.1, item 6) -/

section TernaryProduct

/-- Helper closure `A * B * A ∈ preserverSubmodule n` used to polarize the symmetric ternary
product. -/
theorem mul_mul_mem_preserverSubmodule {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ preserverSubmodule n) (hB : B ∈ preserverSubmodule n) :
    A * B * A ∈ preserverSubmodule n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro σ; simp [σTrace_def]
  · have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨ua, va, hAa, hua, hva⟩ := mem_preserverSubmodule_iff_exists_add_zero_sum.mp hA
    obtain ⟨ub, vb, hBb, hub, hvb⟩ := mem_preserverSubmodule_iff_exists_add_zero_sum.mp hB
    let cAB : ℝ := ∑ j : Fin n, va j * ub j
    let cBA : ℝ := ∑ k : Fin n, vb k * ua k
    let U : Fin n → ℝ := fun i ↦ (n : ℝ) * cBA * ua i
    let V : Fin n → ℝ := fun l ↦ (n : ℝ) * cAB * va l
    rw [mem_preserverSubmodule_iff_exists_add]; refine ⟨U, V, fun i l ↦ ?_, ?_⟩
    · have hAB : ∀ k : Fin n, (A * B) i k = (n : ℝ) * ua i * vb k + cAB := fun k ↦ by
        calc (A * B) i k = ∑ j : Fin n, (ua i + va j) * (ub j + vb k) := by
              rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hAa i j, hBb j k]
          _ = ua i * (∑ j : Fin n, ub j) + (∑ _j : Fin n, ua i * vb k) +
                (∑ j : Fin n, va j * ub j) + (∑ j : Fin n, va j) * vb k := by
              simp only [add_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
                ← Finset.sum_mul]; ring
          _ = (n : ℝ) * ua i * vb k + cAB := by
              rw [hub, hva, mul_zero, zero_mul, add_zero, zero_add]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cAB]
              ring
      calc (A * B * A) i l = ∑ k : Fin n, ((n : ℝ) * ua i * vb k + cAB) * (ua k + va l) := by
            rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hAB k, hAa k l]
        _ = ∑ k : Fin n, ((n : ℝ) * ua i * (vb k * ua k) +
              ((n : ℝ) * ua i * va l) * vb k + cAB * ua k + cAB * va l) :=
            Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (n : ℝ) * ua i * cBA + (n : ℝ) * ua i * va l * (∑ k : Fin n, vb k) +
              cAB * (∑ k : Fin n, ua k) + (n : ℝ) * cAB * va l := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cBA]; ring
        _ = U i + V l := by
            rw [hvb, hua, mul_zero, mul_zero, add_zero, add_zero]; simp only [U, V]; ring
    · simp only [U, V, ← Finset.mul_sum, hua, hva, mul_zero, add_zero]

/-- Theorem 3.1 (6a): `preserverSubmodule n` is closed under the symmetric ternary product
`(A, B, C) ↦ A * B * C + C * B * A`. -/
theorem symmetric_ternary_mem_preserverSubmodule {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ preserverSubmodule n) (hB : B ∈ preserverSubmodule n)
    (hC : C ∈ preserverSubmodule n) :
    A * B * C + C * B * A ∈ preserverSubmodule n := by
  have hid : A * B * C + C * B * A = (A + C) * B * (A + C) - A * B * A - C * B * C := by
    noncomm_ring
  rw [hid]
  exact Submodule.sub_mem _
    (Submodule.sub_mem _ (mul_mul_mem_preserverSubmodule (Submodule.add_mem _ hA hC) hB)
      (mul_mul_mem_preserverSubmodule hA hB))
    (mul_mul_mem_preserverSubmodule hC hB)

/-- Theorem 3.1 (6b): every matrix `R ∈ preserverSubmodule n` satisfies
`R ^ 3 ∈ preserverSubmodule n`. -/
theorem pow_three_mem_preserverSubmodule {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ preserverSubmodule n) : R ^ 3 ∈ preserverSubmodule n := by
  rw [show R ^ 3 = R * R * R by rw [pow_succ, pow_two]]
  exact mul_mul_mem_preserverSubmodule hR hR

end TernaryProduct

/-! ### 6. Incidence map, compatibility lattice, unit circle decomposition & limit (Items 7–8) -/

section UnitCircleAndLimit

/-- The permutation-entry incidence linear map `R ↦ (σ ↦ σTrace σ R)` from
`Matrix (Fin n) (Fin n) ℝ` to `Equiv.Perm (Fin n) → ℝ`. -/
def incidenceMap (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Equiv.Perm (Fin n) → ℝ) where
  toFun R σ := σTrace σ R
  map_add' A B := by ext σ; simp
  map_smul' c A := by ext σ; simp

theorem incidenceMap_def (n : ℕ) :
    incidenceMap n =
      { toFun := fun R σ ↦ σTrace σ R
        map_add' := fun A B ↦ by ext σ; simp
        map_smul' := fun c A ↦ by ext σ; simp } := by rfl

@[simp]
theorem incidenceMap_apply (n : ℕ) (R : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    incidenceMap n R σ = σTrace σ R := by rfl

theorem ker_incidenceMap (n : ℕ) :
    LinearMap.ker (incidenceMap n) = preserverSubmodule n := by
  ext R; simp [LinearMap.mem_ker, funext_iff, mem_preserverSubmodule_iff]

/-- Theorem 3.1 (7, rank of incidence matrix): for `n ≥ 1`, the range of `incidenceMap n`
has dimension `(n - 1) ^ 2 + 1`. -/
theorem finrank_range_incidenceMap {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (LinearMap.range (incidenceMap n)) = (n - 1) ^ 2 + 1 := by
  have hnull := (incidenceMap n).finrank_range_add_finrank_ker
  rw [ker_incidenceMap, finrank_preserverSubmodule] at hnull
  have hdom : Module.finrank ℝ (Matrix (Fin n) (Fin n) ℝ) = n ^ 2 := by
    simp [Module.finrank_matrix, Fintype.card_fin, sq]
  rw [hdom] at hnull; have h2n : 2 ≤ 2 * n := by omega
  zify [hn, h2n] at hnull ⊢; linarith

theorem finrank_range_incidenceMap_eq_sub {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (LinearMap.range (incidenceMap n)) = n ^ 2 - (2 * n - 2) := by
  rw [finrank_range_incidenceMap hn]
  have h2n : 2 ≤ 2 * n := by omega
  have hle : 2 * n - 2 ≤ n ^ 2 := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · decide
    · have : 2 * n ≤ n ^ 2 := by nlinarith
      omega
  zify [hn, h2n, hle]; ring

/-- The compatibility lattice $\mathcal{K} \le \mathbb{Z}^{\mathfrak{S}_n}$ consisting of
integer vectors `(k_σ)` in the range of `incidenceMap n`. -/
def preserverCompatLattice (n : ℕ) : AddSubgroup (Equiv.Perm (Fin n) → ℤ) where
  carrier := { k | (fun σ ↦ (k σ : ℝ)) ∈ LinearMap.range (incidenceMap n) }
  zero_mem' := ⟨0, by ext σ; simp⟩
  add_mem' := by
    rintro a b ⟨A, hA⟩ ⟨B, hB⟩; refine ⟨A + B, ?_⟩
    ext σ; simp [← congrFun hA σ, ← congrFun hB σ]
  neg_mem' := by
    rintro a ⟨A, hA⟩; refine ⟨-A, ?_⟩; ext σ; simp [← congrFun hA σ]

theorem preserverCompatLattice_def (n : ℕ) :
    (preserverCompatLattice n : Set (Equiv.Perm (Fin n) → ℤ)) =
      { k | (fun σ ↦ (k σ : ℝ)) ∈ LinearMap.range (incidenceMap n) } := by rfl

@[simp]
theorem mem_preserverCompatLattice_iff {n : ℕ} {k : Equiv.Perm (Fin n) → ℤ} :
    k ∈ preserverCompatLattice n ↔
      (fun σ ↦ (k σ : ℝ)) ∈ LinearMap.range (incidenceMap n) := by rfl

private lemma card_compatIndexSet {n : ℕ} (hn : 1 ≤ n) :
    (compatIndexSet n).card = (n - 1) ^ 2 + 1 := by
  have : NeZero n := ⟨by omega⟩
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let A := (Finset.univ.erase (0 : Fin n)) ×ˢ (Finset.univ.erase (0 : Fin n))
  have hmem : (last, (0 : Fin n)) ∉ A := by simp [A]
  have heq : compatIndexSet n = insert (last, (0 : Fin n)) A := by
    ext ⟨i, j⟩
    simp only [compatIndexSet, A, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_product, Finset.mem_erase, and_true, Prod.mk.injEq,
      Fin.ext_iff, Fin.val_zero, ne_eq]
    constructor
    · rintro (h | ⟨hi, hj⟩)
      · exact Or.inr h
      · exact Or.inl ⟨by dsimp [last]; omega, hj⟩
    · rintro (⟨hi, hj⟩ | h)
      · exact Or.inr ⟨by dsimp [last] at hi; omega, hj⟩
      · exact Or.inl h
  rw [heq, Finset.card_insert_of_notMem hmem, Finset.card_product,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, sq]

private def matOfCompatCoords (n : ℕ) (c : compatIndexSet n → ℤ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : (i, j) ∈ compatIndexSet n then (c ⟨(i, j), h⟩ : ℝ) else 0

private lemma σTrace_matOfCompatCoords_int (n : ℕ) (c : compatIndexSet n → ℤ)
    (σ : Equiv.Perm (Fin n)) :
    σTrace σ (matOfCompatCoords n c) =
      ((∑ i : Fin n, if h : (i, σ i) ∈ compatIndexSet n then c ⟨(i, σ i), h⟩ else 0 : ℤ) :
        ℝ) := by
  simp only [σTrace_def, matOfCompatCoords, Matrix.of_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp

private lemma swap_trace_sub_eq_entry {n : ℕ} [NeZero n] (M' : Matrix (Fin n) (Fin n) ℝ)
    {a b : Fin n} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hrow0 : ∀ j, M' 0 j = 0)
    (ha_col0 : M' a 0 = 0) :
    σTrace (Equiv.swap a b) M' - σTrace (Equiv.swap a b * Equiv.swap 0 a) M' = M' a b := by
  let π₁ : Equiv.Perm (Fin n) := Equiv.swap a b
  let π₂ : Equiv.Perm (Fin n) := Equiv.swap a b * Equiv.swap 0 a
  have hπ1_0 : π₁ 0 = 0 := Equiv.swap_apply_of_ne_of_ne ha0.symm hb0.symm
  have hπ1_a : π₁ a = b := Equiv.swap_apply_left a b
  have hπ2_0 : π₂ 0 = b := by simp [π₂, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hπ2_a : π₂ a = 0 := by
    simp [π₂, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne ha0.symm hb0.symm]
  simp only [σTrace_def, ← Finset.sum_sub_distrib]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩)]
  have hrest : ∑ x ∈ ((Finset.univ : Finset (Fin n)).erase 0).erase a,
      (M' x (π₁ x) - M' x (π₂ x)) = 0 := Finset.sum_eq_zero fun x hx ↦ by
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    simp [π₂, π₁, Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.1]
  rw [hrest, add_zero, hrow0 (π₁ 0), hrow0 (π₂ 0), sub_self, zero_add, hπ1_a, hπ2_a,
    ha_col0, sub_zero]

/-- Theorem 3.1 (7, lattice rank): for `n ≥ 1`, `preserverCompatLattice n` is a free abelian
group of rank `(n - 1) ^ 2 + 1` (which equals `n ^ 2 - 2 * n + 2` for `n ≥ 2`). -/
theorem preserverCompatLattice_free_rank {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (preserverCompatLattice n ≃+ (Fin ((n - 1) ^ 2 + 1) → ℤ)) := by
  classical
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨{
      toFun := fun k _ ↦ k.1 1
      invFun := fun g ↦ ⟨fun _ ↦ g 0, ⟨Matrix.of fun _ _ ↦ (g 0 : ℝ), by
        ext σ; simp [σTrace_def]⟩⟩
      left_inv := fun ⟨k, _⟩ ↦ Subtype.ext (funext fun σ ↦ by rw [Subsingleton.elim σ 1])
      right_inv := fun g ↦ funext fun i ↦ by fin_cases i; rfl
      map_add' := fun _ _ ↦ rfl }⟩
  have : NeZero n := ⟨by omega⟩
  let Φ : (compatIndexSet n → ℤ) →+ preserverCompatLattice n :=
    { toFun := fun c ↦
        ⟨fun σ ↦ ∑ i : Fin n, if h : (i, σ i) ∈ compatIndexSet n then c ⟨(i, σ i), h⟩ else 0, by
          rw [mem_preserverCompatLattice_iff]
          refine ⟨matOfCompatCoords n c, funext fun σ ↦ ?_⟩
          rw [incidenceMap_apply, σTrace_matOfCompatCoords_int]⟩
      map_zero' := by ext σ; simp
      map_add' := fun c₁ c₂ ↦ by
        ext σ; simp only [AddSubgroup.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp }
  have hbij : Function.Bijective Φ := by
    constructor
    · intro c₁ c₂ heq
      have hsub : matOfCompatCoords n (c₁ - c₂) ∈ preserverSubmodule n := fun σ ↦ by
        have hσ := congrArg (fun k : preserverCompatLattice n ↦ ((k : _ → ℤ) σ : ℝ)) heq
        simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hσ
        rw [σTrace_matOfCompatCoords_int]
        have h2 : (∑ i : Fin n,
            if h : (i, σ i) ∈ compatIndexSet n then (c₁ - c₂) ⟨(i, σ i), h⟩ else 0) =
            (∑ i : Fin n, if h : (i, σ i) ∈ compatIndexSet n then c₁ ⟨(i, σ i), h⟩ else 0) -
            (∑ i : Fin n, if h : (i, σ i) ∈ compatIndexSet n then c₂ ⟨(i, σ i), h⟩ else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
        have h1 : (∑ i : Fin n,
            if h : (i, σ i) ∈ compatIndexSet n then (c₁ - c₂) ⟨(i, σ i), h⟩ else 0) = 0 := by
          rw [h2, sub_eq_zero]; exact_mod_cast hσ
        simp only [h1, Int.cast_zero]
      have hzero := eq_zero_of_vanish_outside_compatIndex hn hsub fun i j hij ↦ by
        simp [matOfCompatCoords, hij]
      ext ⟨⟨i, j⟩, hij⟩
      have hij0 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hzero
      simp only [matOfCompatCoords, Matrix.of_apply, Matrix.zero_apply] at hij0
      split_ifs at hij0; exact sub_eq_zero.mp (by exact_mod_cast hij0)
    · rintro ⟨k, hk⟩
      obtain ⟨M, hM⟩ := mem_preserverCompatLattice_iff.mp hk
      have hM_trace : ∀ σ, σTrace σ M = (k σ : ℝ) := fun σ ↦ congrFun hM σ
      let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      have h0l : (0 : Fin n) ≠ last := fun h ↦ by
        have := congrArg Fin.val h; dsimp [last] at this; omega
      let u0 : Fin n → ℝ := fun a ↦
        if a = 0 then 0 else if (a : ℕ) + 1 < n then M a 0 - M 0 0 else 0
      let u : Fin n → ℝ := fun a ↦
        if a = last then -(∑ x ∈ Finset.univ.erase last, u0 x + ∑ b : Fin n, M 0 b) else u0 a
      let v : Fin n → ℝ := fun b ↦ M 0 b
      let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦ u a + v b
      have hR_mem : R ∈ preserverSubmodule n := by
        rw [mem_preserverSubmodule_iff_exists_add]; refine ⟨u, v, fun _ _ ↦ rfl, ?_⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
        have hsum_er : ∑ x ∈ Finset.univ.erase last, u x = ∑ x ∈ Finset.univ.erase last, u0 x :=
          Finset.sum_congr rfl fun x hx ↦ by simp [u, (Finset.mem_erase.mp hx).1]
        have hul : u last = -(∑ x ∈ Finset.univ.erase last, u0 x + ∑ b : Fin n, M 0 b) := by
          simp [u]
        rw [hul, hsum_er]; simp only [v]; ring
      let M' : Matrix (Fin n) (Fin n) ℝ := M - R
      have hM'_trace : ∀ σ, σTrace σ M' = (k σ : ℝ) := fun σ ↦ by
        rw [σTrace_sub, hM_trace σ, (mem_preserverSubmodule_iff.mp hR_mem) σ, sub_zero]
      have hM'_out : ∀ i j : Fin n, (i, j) ∉ compatIndexSet n → M' i j = 0 := fun i j hij ↦ by
        simp only [compatIndexSet, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_and, not_not] at hij
        rcases eq_or_ne i 0 with rfl | hi0
        · simp [M', R, u, u0, v, h0l]
        · have hj0 : j = 0 := Fin.ext (hij.1 (Fin.val_ne_of_ne hi0)); subst hj0
          have hi_lt : (i : ℕ) + 1 < n := by
            have := i.isLt; have hne : (i : ℕ) + 1 ≠ n := fun h ↦ hij.2 h rfl; omega
          have hil : i ≠ last := fun h ↦ by
            have := congrArg Fin.val h; dsimp [last] at this; omega
          simp [M', R, u, u0, v, hil, hi0, hi_lt]
      have hrow0 : ∀ j : Fin n, M' 0 j = 0 := fun j ↦
        hM'_out 0 j (by simp [compatIndexSet]; omega)
      have hmid_int : ∀ a b : Fin n, a ≠ 0 → a ≠ last → b ≠ 0 → ∃ m : ℤ, M' a b = (m : ℝ) :=
        fun a b ha0 hal hb0 ↦ by
        have ha_lt : (a : ℕ) + 1 < n := by
          have := a.isLt; have hv : (a : ℕ) ≠ n - 1 := fun h ↦ hal (Fin.ext h); omega
        refine ⟨k (Equiv.swap a b) - k (Equiv.swap a b * Equiv.swap 0 a), ?_⟩
        rw [Int.cast_sub, ← hM'_trace _, ← hM'_trace _, swap_trace_sub_eq_entry M' ha0 hb0 hrow0
          (hM'_out a 0 (by simp [compatIndexSet, ha_lt.ne]))]
      have hM'_int : ∀ p : compatIndexSet n, ∃ m : ℤ, M' p.1.1 p.1.2 = (m : ℝ) := by
        rintro ⟨⟨a, b⟩, hab⟩
        rcases eq_or_ne a last with rfl | hal
        · let σ : Equiv.Perm (Fin n) := Equiv.swap last b
          have hcell : ∀ i ∈ Finset.univ.erase last, ∃ m : ℤ, M' i (σ i) = (m : ℝ) := by
            intro i hi; have hil := (Finset.mem_erase.mp hi).1
            by_cases hi0 : i = 0
            · exact ⟨0, by rw [hi0, hrow0, Int.cast_zero]⟩
            · by_cases hσ0 : σ i = 0
              · have hi_lt : (i : ℕ) + 1 < n := by
                  have := i.isLt; have hv : (i : ℕ) ≠ n - 1 := fun h ↦ hil (Fin.ext h); omega
                exact ⟨0, by simp [hM'_out i (σ i) (by simp [compatIndexSet, hσ0, hi_lt.ne])]⟩
              · exact hmid_int i (σ i) hi0 hil hσ0
          obtain ⟨ms, hms⟩ := Finset.sum_induction (fun i ↦ M' i (σ i))
            (fun x : ℝ ↦ ∃ m : ℤ, x = (m : ℝ))
            (fun _ _ ⟨m1, h1⟩ ⟨m2, h2⟩ ↦ ⟨m1 + m2, by rw [h1, h2, Int.cast_add]⟩)
            ⟨0, by simp⟩ hcell
          have htr : σTrace σ M' = M' last b + ∑ i ∈ Finset.univ.erase last, M' i (σ i) := by
            rw [σTrace_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ last)]; simp [σ]
          refine ⟨k σ - ms, ?_⟩; rw [Int.cast_sub, ← hM'_trace σ, htr, hms]; ring
        · simp only [compatIndexSet, Finset.mem_filter, Finset.mem_univ, true_and] at hab
          rcases hab with ⟨ha0, hb0⟩ | ⟨hal', -⟩
          · exact hmid_int a b (Fin.ne_of_val_ne ha0) hal (Fin.ne_of_val_ne hb0)
          · exact absurd (Fin.ext (by dsimp [last]; omega)) hal
      let c : compatIndexSet n → ℤ := fun p ↦ Classical.choose (hM'_int p)
      have hc : ∀ p : compatIndexSet n, M' p.1.1 p.1.2 = (c p : ℝ) :=
        fun p ↦ Classical.choose_spec (hM'_int p)
      refine ⟨c, Subtype.ext ?_⟩; ext σ
      have hmat_eq : matOfCompatCoords n c = M' := by
        ext i j; simp only [matOfCompatCoords, Matrix.of_apply]
        split_ifs with hij
        · exact (hc ⟨(i, j), hij⟩).symm
        · exact (hM'_out i j hij).symm
      exact_mod_cast (σTrace_matOfCompatCoords_int n c σ).symm.trans
        (by rw [hmat_eq, hM'_trace σ] : σTrace σ (matOfCompatCoords n c) = (k σ : ℝ))
  let eIdx : compatIndexSet n ≃ Fin ((n - 1) ^ 2 + 1) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact card_compatIndexSet hn)
  exact ⟨(AddEquiv.ofBijective Φ hbij).symm.trans
    { toFun := fun f k ↦ f (eIdx.symm k), invFun := fun g i ↦ g (eIdx i)
      left_inv := fun f ↦ by ext i; simp, right_inv := fun g ↦ by ext k; simp
      map_add' := fun _ _ ↦ rfl }⟩

/-- Lattice rank form `n ^ 2 - 2 * n + 2` for `n ≥ 2` (avoiding `ℕ`-subtraction truncation at
`n = 1`). -/
theorem preserverCompatLattice_free_rank_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (preserverCompatLattice n ≃+ (Fin (n ^ 2 - 2 * n + 2) → ℤ)) := by
  obtain ⟨e⟩ := preserverCompatLattice_free_rank (by omega : 1 ≤ n)
  have heq : (n - 1) ^ 2 + 1 = n ^ 2 - 2 * n + 2 := by
    have hn1 : 1 ≤ n := by omega
    have h2n : 2 * n ≤ n ^ 2 := by nlinarith
    zify [hn1, h2n]; ring
  let eFin : Fin ((n - 1) ^ 2 + 1) ≃ Fin (n ^ 2 - 2 * n + 2) := (Fin.castOrderIso heq).toEquiv
  exact ⟨e.trans
    { toFun := fun f k ↦ f (eFin.symm k), invFun := fun g i ↦ g (eFin i)
      left_inv := fun f ↦ by ext i; simp, right_inv := fun g ↦ by ext k; simp
      map_add' := fun _ _ ↦ rfl }⟩

private lemma arg_div_two_pi_ne_zero {z : ℂ} (hz1 : ‖z‖ = 1) (hz : z ≠ 1) :
    z.arg / (2 * Real.pi) ≠ 0 := fun h ↦ hz <| by
  have harg : z.arg = 0 := (div_eq_zero_iff.mp h).resolve_right (by positivity)
  simpa [hz1, harg] using (Complex.norm_mul_exp_arg_mul_I z).symm

private lemma cpow_ofReal_eq_one_iff_of_norm_eq_one {z : ℂ} (hz1 : ‖z‖ = 1) (hz : z ≠ 1)
    (r : ℝ) : z ^ (r : ℂ) = 1 ↔ ∃ k : ℤ, r = (k : ℝ) / (z.arg / (2 * Real.pi)) := by
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz1; norm_num at hz1
  have hθ : z.arg / (2 * Real.pi) ≠ 0 := arg_div_two_pi_ne_zero hz1 hz
  have harg_ne : z.arg ≠ 0 := fun h ↦ hθ (by simp [h])
  have hlog : Complex.log z = (z.arg : ℂ) * Complex.I := by simp [Complex.log, hz1, Real.log_one]
  rw [Complex.cpow_def_of_ne_zero hz0, hlog, Complex.exp_eq_one_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · have hmul : ((z.arg * r : ℝ) : ℂ) * Complex.I =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; rw [mul_right_comm _ (r : ℂ), hk]; ring
    have hreal : z.arg * r = (k : ℝ) * (2 * Real.pi) := by
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hmul
    field_simp [hθ, harg_ne]; linarith
  · subst hk
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hargC : (z.arg : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr harg_ne
    push_cast; field_simp [hpi, hargC]

private lemma arg_div_two_pi_exp_of_mem_Ioc {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) :
    (Complex.exp (2 * Real.pi * Complex.I * θ)).arg / (2 * Real.pi) = θ := by
  rw [show (2 * Real.pi * Complex.I * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  have him1 : -Real.pi < (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I).im := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]; nlinarith [hθ.1, Real.pi_pos]
  have him2 : (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I).im ≤ Real.pi := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]; nlinarith [hθ.2, Real.pi_pos]
  have harg : (Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)).arg = 2 * Real.pi * θ := by
    simpa [Complex.log_im] using congrArg Complex.im (Complex.log_exp him1 him2)
  rw [harg]; field_simp [Real.pi_ne_zero]

private lemma arg_div_two_pi_exp_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (Complex.exp (2 * Real.pi * Complex.I * θ)).arg / (2 * Real.pi) =
      if θ ≤ 1 / 2 then θ else θ - 1 := by
  split_ifs with hle
  · exact arg_div_two_pi_exp_of_mem_Ioc ⟨by linarith [hθ.1], hle⟩
  · have hlt : 1 / 2 < θ := lt_of_not_ge hle
    have hexp : Complex.exp (2 * Real.pi * Complex.I * θ) =
        Complex.exp (2 * Real.pi * Complex.I * ((θ - 1 : ℝ) : ℂ)) := by
      rw [show (2 * Real.pi * Complex.I * (θ : ℂ)) =
        2 * Real.pi * Complex.I * ((θ - 1 : ℝ) : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]; exact arg_div_two_pi_exp_of_mem_Ioc ⟨by linarith, by linarith [hθ.2]⟩

private lemma exp_two_pi_I_norm_eq_one (θ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * θ)‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * θ)

private lemma exp_two_pi_I_ne_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Complex.exp (2 * Real.pi * Complex.I * θ) ≠ 1 := fun h ↦ by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have hmul : ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I =
      (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast; rw [show (2 * (Real.pi : ℂ) * θ) * Complex.I =
      2 * Real.pi * Complex.I * θ by ring, hk]; ring
  have hreal : 2 * Real.pi * θ = (k : ℝ) * (2 * Real.pi) := by
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hmul
  have hθk : θ = (k : ℝ) := mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (hθk ▸ hθ.1 : (0 : ℝ) < k)
  have hk1 : k < 1 := by exact_mod_cast (hθk ▸ hθ.2 : (k : ℝ) < 1)
  omega

private lemma mem_unitCirclePreservers_iff_of_norm_eq_one {n : ℕ} {q z : ℂ} (hq : q ≠ 0)
    (hz1 : ‖z‖ = 1) (hz : z ≠ 1) {R : Matrix (Fin n) (Fin n) ℝ} :
    R ∈ unitCirclePreservers n q z ↔
      ∃ k ∈ preserverCompatLattice n, ∀ σ : Equiv.Perm (Fin n),
        σTrace σ R = (k σ : ℝ) / (z.arg / (2 * Real.pi)) := by
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz1; norm_num at hz1
  rw [mem_unitCirclePreservers_iff]
  constructor
  · intro hR
    have hqeq : ∀ A : Matrix (Fin n) (Fin n) ℂ,
        ∑ σ : Equiv.Perm (Fin n),
          (q ^ σ.invLength * z ^ ((σTrace σ R : ℝ) : ℂ)) * diagProd σ A =
        ∑ σ : Equiv.Perm (Fin n), q ^ σ.invLength * diagProd σ A := fun A ↦ by
      have hA := hR A
      rw [qPermanent_cpowMatrix_hadamard hz0, Matrix.qPermanent_def] at hA
      simpa only [diagProd_def] using hA
    have hcoeff := eq_of_sum_diagProd_eq _ _ hqeq
    have hex : ∀ σ : Equiv.Perm (Fin n),
        ∃ m : ℤ, σTrace σ R = (m : ℝ) / (z.arg / (2 * Real.pi)) := fun σ ↦
      (cpow_ofReal_eq_one_iff_of_norm_eq_one hz1 hz (σTrace σ R)).mp
        (mul_left_cancel₀ (pow_ne_zero σ.invLength hq) (by simpa using hcoeff σ))
    let k : Equiv.Perm (Fin n) → ℤ := fun σ ↦ Classical.choose (hex σ)
    have hk_spec : ∀ σ, σTrace σ R = (k σ : ℝ) / (z.arg / (2 * Real.pi)) :=
      fun σ ↦ Classical.choose_spec (hex σ)
    refine ⟨k, ?_, hk_spec⟩; rw [mem_preserverCompatLattice_iff]
    refine ⟨(z.arg / (2 * Real.pi)) • R, funext fun σ ↦ ?_⟩
    simp only [incidenceMap_apply, σTrace_smul, smul_eq_mul, hk_spec σ]
    have hθ := arg_div_two_pi_ne_zero hz1 hz
    have harg_ne : z.arg ≠ 0 := fun h ↦ hθ (by simp [h])
    field_simp [hθ, harg_ne]
  · rintro ⟨k, -, hk⟩ A
    rw [qPermanent_cpowMatrix_hadamard hz0, Matrix.qPermanent_def]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [(cpow_ofReal_eq_one_iff_of_norm_eq_one hz1 hz (σTrace σ R)).mpr ⟨k σ, hk σ⟩,
      mul_one, diagProd_def]

/-- Theorem 3.1 (7, general unit-circle decomposition): for `q ≠ 0` and `z ∈ S¹ \ {1}`,
`unitCirclePreservers n q z` is a pairwise disjoint union of affine cosets
`R₀ k + preserverSubmodule n` indexed by `k ∈ preserverCompatLattice n`. -/
theorem unitCirclePreservers_eq_iUnion_of_norm_eq_one (n : ℕ) {q z : ℂ} (hq : q ≠ 0)
    (hz1 : ‖z‖ = 1) (hz : z ≠ 1) :
    ∃ R₀ : (Equiv.Perm (Fin n) → ℤ) → Matrix (Fin n) (Fin n) ℝ,
      (∀ k ∈ preserverCompatLattice n, ∀ σ : Equiv.Perm (Fin n),
        σTrace σ (R₀ k) = (k σ : ℝ) / (z.arg / (2 * Real.pi))) ∧
      unitCirclePreservers n q z =
        (⋃ k ∈ preserverCompatLattice n,
          { M : Matrix (Fin n) (Fin n) ℝ | ∃ R ∈ preserverSubmodule n, M = R₀ k + R }) ∧
      Pairwise fun k₁ k₂ : preserverCompatLattice n ↦
        Disjoint
          { M : Matrix (Fin n) (Fin n) ℝ | ∃ R ∈ preserverSubmodule n, M = R₀ k₁ + R }
          { M : Matrix (Fin n) (Fin n) ℝ | ∃ R ∈ preserverSubmodule n, M = R₀ k₂ + R } := by
  classical
  let θ₀ : ℝ := z.arg / (2 * Real.pi)
  have hθ₀ : θ₀ ≠ 0 := arg_div_two_pi_ne_zero hz1 hz
  let R₀ : (Equiv.Perm (Fin n) → ℤ) → Matrix (Fin n) (Fin n) ℝ := fun k ↦
    if hk : ∃ M, incidenceMap n M = fun σ ↦ (k σ : ℝ) then θ₀⁻¹ • Classical.choose hk else 0
  have hR₀ : ∀ k ∈ preserverCompatLattice n, ∀ σ, σTrace σ (R₀ k) = (k σ : ℝ) / θ₀ := by
    intro k hk σ
    have hex : ∃ M, incidenceMap n M = fun σ ↦ (k σ : ℝ) := mem_preserverCompatLattice_iff.mp hk
    dsimp only [R₀]; rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hspec := congrFun (Classical.choose_spec hex) σ
    rw [σTrace_smul, smul_eq_mul, ← incidenceMap_apply, hspec, div_eq_inv_mul]
  refine ⟨R₀, hR₀, ?_, ?_⟩
  · ext M; rw [mem_unitCirclePreservers_iff_of_norm_eq_one hq hz1 hz, Set.mem_iUnion₂]
    constructor
    · rintro ⟨k, hk, hM⟩; refine ⟨k, hk, M - R₀ k, fun σ ↦ ?_, by abel⟩
      rw [σTrace_sub, hM σ, hR₀ k hk σ, sub_self]
    · rintro ⟨k, hk, R, hR, rfl⟩; refine ⟨k, hk, fun σ ↦ ?_⟩
      rw [σTrace_add, hR₀ k hk σ, (mem_preserverSubmodule_iff.mp hR) σ, add_zero]
  · intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hne
    rw [Set.disjoint_left]; rintro M ⟨R₁, hR₁, rfl⟩ ⟨R₂, hR₂, hM⟩; apply hne; ext σ
    have hσ := congrArg (σTrace σ) hM
    simp only [σTrace_add, hR₀ k₁ hk₁ σ, hR₀ k₂ hk₂ σ,
      (mem_preserverSubmodule_iff.mp hR₁) σ, (mem_preserverSubmodule_iff.mp hR₂) σ,
      add_zero] at hσ
    have hcast : (k₁ σ : ℝ) = (k₂ σ : ℝ) := by field_simp [hθ₀] at hσ; exact hσ
    exact_mod_cast hcast

/-- Theorem 3.1 (7, principal semicircle `0 < θ ≤ 1/2`): for `z = exp(2π i θ)` with
`θ ∈ (0, 1/2]`, `R₀ k` satisfies `σTrace σ (R₀ k) = k σ / θ`. -/
theorem unitCirclePreservers_eq_iUnion_of_Ioc_half (n : ℕ) {q : ℂ} (hq : q ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    let z := Complex.exp (2 * Real.pi * Complex.I * θ)
    ∃ R₀ : (Equiv.Perm (Fin n) → ℤ) → Matrix (Fin n) (Fin n) ℝ,
      (∀ k ∈ preserverCompatLattice n, ∀ σ : Equiv.Perm (Fin n),
        σTrace σ (R₀ k) = (k σ : ℝ) / θ) ∧
      unitCirclePreservers n q z =
        (⋃ k ∈ preserverCompatLattice n,
          { M : Matrix (Fin n) (Fin n) ℝ | ∃ R ∈ preserverSubmodule n, M = R₀ k + R }) ∧
      Pairwise fun k₁ k₂ : preserverCompatLattice n ↦
        Disjoint
          { M : Matrix (Fin n) (Fin n) ℝ | ∃ R ∈ preserverSubmodule n, M = R₀ k₁ + R }
          { M : Matrix (Fin n) (Fin n) ℝ | ∃ R ∈ preserverSubmodule n, M = R₀ k₂ + R } := by
  dsimp only
  have harg := arg_div_two_pi_exp_of_mem_Ioc ⟨by linarith [hθ.1], hθ.2⟩
  have hz : Complex.exp (2 * Real.pi * Complex.I * θ) ≠ 1 := fun h ↦ by
    rw [h, Complex.arg_one, zero_div] at harg; exact ne_of_gt hθ.1 harg.symm
  obtain ⟨R₀, hR₀, hU, hD⟩ :=
    unitCirclePreservers_eq_iUnion_of_norm_eq_one n hq (exp_two_pi_I_norm_eq_one θ) hz
  exact ⟨R₀, fun k hk σ ↦ by rw [hR₀ k hk σ, harg], hU, hD⟩

/-- Theorem 3.1 (7, full `(0, 1)` interval under principal-branch `cpowMatrix`): for
`θ ∈ (0, 1)` and `z = exp(2π i θ)`, `unitCirclePreservers n q z` is the pairwise disjoint union
of affine cosets with `σTrace σ (R₀ k) = k σ / (if θ ≤ 1/2 then θ else θ - 1)`. -/
theorem unitCirclePreservers_eq_iUnion (n : ℕ) {q : ℂ} (hq : q ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    let z := Complex.exp (2 * Real.pi * Complex.I * θ)
    let θ' : ℝ := if θ ≤ 1 / 2 then θ else θ - 1
    ∃ R₀ : (Equiv.Perm (Fin n) → ℤ) → Matrix (Fin n) (Fin n) ℝ,
      (∀ k ∈ preserverCompatLattice n, ∀ σ : Equiv.Perm (Fin n),
        σTrace σ (R₀ k) = (k σ : ℝ) / θ') ∧
      unitCirclePreservers n q z =
        (⋃ k ∈ preserverCompatLattice n,
          { M : Matrix (Fin n) (Fin n) ℝ | ∃ R ∈ preserverSubmodule n, M = R₀ k + R }) ∧
      Pairwise fun k₁ k₂ : preserverCompatLattice n ↦
        Disjoint
          { M : Matrix (Fin n) (Fin n) ℝ | ∃ R ∈ preserverSubmodule n, M = R₀ k₁ + R }
          { M : Matrix (Fin n) (Fin n) ℝ | ∃ R ∈ preserverSubmodule n, M = R₀ k₂ + R } := by
  dsimp only
  obtain ⟨R₀, hR₀, hU, hD⟩ := unitCirclePreservers_eq_iUnion_of_norm_eq_one n hq
    (exp_two_pi_I_norm_eq_one θ) (exp_two_pi_I_ne_one_of_mem_Ioo hθ)
  have harg := arg_div_two_pi_exp_of_mem_Ioo hθ
  exact ⟨R₀, fun k hk σ ↦ by rw [hR₀ k hk σ, harg], hU, hD⟩

section AsymptoticNorm

open scoped Matrix.Norms.Elementwise

/-- Theorem 3.1 (8a): under the elementwise sup norm, any matrix `R` in a nonzero `k`-coset
(`k ∈ preserverCompatLattice n`, `k ≠ 0`) at frequency `θ ≠ 0` satisfies
`1 / (n * |θ|) ≤ ‖R‖`. -/
theorem norm_ge_of_mem_coset {n : ℕ} {k : Equiv.Perm (Fin n) → ℤ}
    (hk_mem : k ∈ preserverCompatLattice n) (hk_ne : k ≠ 0) {θ : ℝ} (hθ : θ ≠ 0)
    {R₀ R : Matrix (Fin n) (Fin n) ℝ}
    (hR₀ : ∀ σ : Equiv.Perm (Fin n), σTrace σ R₀ = (k σ : ℝ) / θ)
    (hR : R ∈ { M : Matrix (Fin n) (Fin n) ℝ | ∃ S ∈ preserverSubmodule n, M = R₀ + S }) :
    (1 : ℝ) / ((n : ℝ) * |θ|) ≤ ‖R‖ := by
  rcases hR with ⟨S, hS, rfl⟩
  have hσ_ex : ∃ σ : Equiv.Perm (Fin n), k σ ≠ 0 := by
    by_contra hno; push Not at hno; exact hk_ne (funext hno)
  obtain ⟨σ, hσ⟩ := hσ_ex
  have hn_pos : 0 < n := by
    by_contra h0; have hn0 : n = 0 := by omega
    subst hn0; obtain ⟨M, hM⟩ := mem_preserverCompatLattice_iff.mp hk_mem
    have hMσ : (k σ : ℝ) = σTrace σ M := (congrFun hM σ).symm
    have h0' : σTrace σ M = 0 := by simp [σTrace_def]
    rw [h0'] at hMσ; exact hσ (by exact_mod_cast hMσ)
  have htr : σTrace σ (R₀ + S) = (k σ : ℝ) / θ := by
    rw [σTrace_add, hR₀ σ, (mem_preserverSubmodule_iff.mp hS) σ, add_zero]
  have hle_tr : (1 : ℝ) / |θ| ≤ |σTrace σ (R₀ + S)| := by
    rw [htr, abs_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hσ) (abs_nonneg θ)
  have htr_le : |σTrace σ (R₀ + S)| ≤ (n : ℝ) * ‖R₀ + S‖ := by
    calc |σTrace σ (R₀ + S)| ≤ ∑ i : Fin n, |(R₀ + S) i (σ i)| := by
          rw [σTrace_def]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ‖R₀ + S‖ := Finset.sum_le_sum fun i _ ↦
          (Real.norm_eq_abs _).symm.trans_le (Matrix.norm_apply_le_norm (R₀ + S))
      _ = (n : ℝ) * ‖R₀ + S‖ := by simp
  have hθ_abs : 0 < |θ| := abs_pos.mpr hθ
  rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hn_pos) hθ_abs)]
  have h2 : (1 : ℝ) ≤ ((n : ℝ) * ‖R₀ + S‖) * |θ| :=
    (div_le_iff₀ hθ_abs).mp (hle_tr.trans htr_le)
  linarith

/-- Norm lower bound directly for any non-principal element `R ∈ unitCirclePreservers n q z \
preserverSubmodule n` at `z ∈ S¹ \ {1}`. -/
theorem norm_ge_of_mem_unitCirclePreservers_not_mem {n : ℕ} {q z : ℂ} (hq : q ≠ 0)
    (hz1 : ‖z‖ = 1) (hz : z ≠ 1) {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ unitCirclePreservers n q z) (hnot : R ∉ preserverSubmodule n) :
    (1 : ℝ) / ((n : ℝ) * |z.arg / (2 * Real.pi)|) ≤ ‖R‖ := by
  obtain ⟨k, hk_mem, hk⟩ := (mem_unitCirclePreservers_iff_of_norm_eq_one hq hz1 hz).mp hR
  have hk_ne : k ≠ 0 := fun hk0 ↦ hnot fun σ ↦ by
    rw [hk σ, hk0, Pi.zero_apply, Int.cast_zero, zero_div]
  exact norm_ge_of_mem_coset hk_mem hk_ne (arg_div_two_pi_ne_zero hz1 hz) hk
    ⟨0, Submodule.zero_mem _, by simp⟩

private lemma mem_unitCirclePreservers_of_mem_preserverSubmodule {n : ℕ} {q z : ℂ}
    (hz0 : z ≠ 0) {R : Matrix (Fin n) (Fin n) ℝ} (hRs : R ∈ preserverSubmodule n) :
    R ∈ unitCirclePreservers n q z := by
  rw [mem_unitCirclePreservers_iff]; intro A
  rw [qPermanent_cpowMatrix_hadamard hz0, Matrix.qPermanent_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [(mem_preserverSubmodule_iff.mp hRs) σ, Complex.ofReal_zero, Complex.cpow_zero, mul_one,
    diagProd_def]

private lemma abs_arg_div_two_pi_le_norm_sub_one {z : ℂ} (hz1 : ‖z‖ = 1) :
    |z.arg / (2 * Real.pi)| ≤ ‖z - 1‖ / 4 := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz1; norm_num at hz1
  have hz_re : z.re = Real.cos z.arg := by rw [Complex.cos_arg hz0, hz1, div_one]
  have hz_im : z.im = Real.sin z.arg := by rw [Complex.sin_arg, hz1, div_one]
  have hcos : Real.cos z.arg = 1 - 2 * Real.sin (z.arg / 2) ^ 2 := by
    have h := Real.cos_two_mul (z.arg / 2); have hs := Real.sin_sq_add_cos_sq (z.arg / 2)
    rw [show 2 * (z.arg / 2) = z.arg by ring] at h; linarith
  have hnorm_sq : ‖z - 1‖ ^ 2 = 4 * Real.sin (z.arg / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      hz_re, hz_im]
    rw [← sq, ← sq, Real.sin_sq z.arg, hcos]; ring
  have hsin_abs : |Real.sin (z.arg / 2)| = ‖z - 1‖ / 2 := by
    have hsq : (2 * |Real.sin (z.arg / 2)|) ^ 2 = ‖z - 1‖ ^ 2 := by
      rw [hnorm_sq, mul_pow, sq_abs]; ring
    nlinarith [abs_nonneg (Real.sin (z.arg / 2)), norm_nonneg (z - 1)]
  have harg : |z.arg| ≤ Real.pi := abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
  have hhalf_le : |z.arg / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hsin_eq : Real.sin |z.arg / 2| = |Real.sin (z.arg / 2)| := by
    rcases le_total 0 (z.arg / 2) with h | h
    · have hle : z.arg / 2 ≤ Real.pi := by linarith [abs_of_nonneg h ▸ hhalf_le, Real.pi_pos]
      rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨h, hle⟩)]
    · have hle : -(z.arg / 2) ≤ Real.pi := by linarith [abs_of_nonpos h ▸ hhalf_le, Real.pi_pos]
      have hpos := Real.sin_nonneg_of_mem_Icc ⟨neg_nonneg.mpr h, hle⟩
      rw [Real.sin_neg] at hpos; rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos (by linarith)]
  have hjordan : 2 / Real.pi * |z.arg / 2| ≤ |Real.sin (z.arg / 2)| := by
    rw [← hsin_eq]; exact Real.mul_le_sin (abs_nonneg _) hhalf_le
  have h1 : |z.arg / (2 * Real.pi)| = |z.arg / 2| / Real.pi := by
    rw [show z.arg / (2 * Real.pi) = (z.arg / 2) / Real.pi by ring, abs_div,
      abs_of_pos Real.pi_pos]
  rw [h1, div_le_div_iff₀ Real.pi_pos (by norm_num)]
  have hj : 2 * |z.arg / 2| ≤ Real.pi * |Real.sin (z.arg / 2)| := by
    have := mul_le_mul_of_nonneg_left hjordan Real.pi_pos.le
    field_simp [Real.pi_ne_zero] at this; linarith
  rw [hsin_abs] at hj; linarith

private lemma unitCirclePreservers_inter_ball_eq_of_arg_lt {n : ℕ} {q z : ℂ} (hq : q ≠ 0)
    (hz1 : ‖z‖ = 1) (hz : z ≠ 1) {M : ℝ} (hM : 0 < M)
    (hθ_lt : |z.arg / (2 * Real.pi)| < 1 / (((n : ℝ) + 1) * M)) :
    unitCirclePreservers n q z ∩ Metric.ball 0 M =
      (preserverSubmodule n : Set (Matrix (Fin n) (Fin n) ℝ)) ∩ Metric.ball 0 M := by
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz1; norm_num at hz1
  ext R; simp only [Set.mem_inter_iff, SetLike.mem_coe, Metric.mem_ball, dist_zero_right]
  refine ⟨fun ⟨hRu, hRM⟩ ↦ ⟨?_, hRM⟩,
    fun ⟨hRs, hRM⟩ ↦ ⟨mem_unitCirclePreservers_of_mem_preserverSubmodule hz0 hRs, hRM⟩⟩
  by_contra hnot
  have hlb := norm_ge_of_mem_unitCirclePreservers_not_mem hq hz1 hz hRu hnot
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · subst hn0; apply hnot; intro σ; simp [σTrace_def]
  · have hθ_pos : 0 < |z.arg / (2 * Real.pi)| := abs_pos.mpr (arg_div_two_pi_ne_zero hz1 hz)
    have h1 : |z.arg / (2 * Real.pi)| * (((n : ℝ) + 1) * M) < 1 :=
      (lt_div_iff₀ (by positivity : 0 < ((n : ℝ) + 1) * M)).mp hθ_lt
    have hM_lt : M < 1 / ((n : ℝ) * |z.arg / (2 * Real.pi)|) :=
      (lt_div_iff₀ (mul_pos (Nat.cast_pos.mpr hn_pos) hθ_pos)).mpr (by nlinarith [hM, hθ_pos])
    linarith

/-- Theorem 3.1 (8b, parameterized limit): for any radius `M > 0`, for sufficiently small
`θ ∈ (0, δ)` (`δ ≤ 1`), `unitCirclePreservers n q (exp (2π i θ)) ∩ ball 0 M` coincides with
`(preserverSubmodule n : Set _) ∩ ball 0 M`. -/
theorem unitCirclePreservers_inter_ball_eq_of_Ioo {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    {M : ℝ} (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {θ : ℝ}, θ ∈ Set.Ioo 0 δ →
      unitCirclePreservers n q (Complex.exp (2 * Real.pi * Complex.I * θ)) ∩ Metric.ball 0 M =
        (preserverSubmodule n : Set (Matrix (Fin n) (Fin n) ℝ)) ∩ Metric.ball 0 M := by
  let δ : ℝ := min (1 / 2) (1 / (((n : ℝ) + 1) * M))
  refine ⟨δ, by positivity, (min_le_left _ _).trans (by norm_num), fun {θ} hθ ↦ ?_⟩
  refine unitCirclePreservers_inter_ball_eq_of_arg_lt hq (exp_two_pi_I_norm_eq_one θ)
    (exp_two_pi_I_ne_one_of_mem_Ioo ⟨hθ.1, lt_of_lt_of_le hθ.2
      ((min_le_left _ _).trans (by norm_num))⟩) hM ?_
  rw [arg_div_two_pi_exp_of_mem_Ioc ⟨by linarith [hθ.1], le_trans hθ.2.le (min_le_left _ _)⟩,
    abs_of_pos hθ.1]
  exact lt_of_lt_of_le hθ.2 (min_le_right _ _)

/-- Theorem 3.1 (8b, unit-circle convergence): for any radius `M > 0`, for `z ∈ S¹ \ {1}`
sufficiently close to `1`, `unitCirclePreservers n q z ∩ ball 0 M` coincides with
`(preserverSubmodule n : Set _) ∩ ball 0 M`. -/
theorem unitCirclePreservers_inter_ball_eq_of_norm_eq_one {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    {M : ℝ} (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {z : ℂ}, ‖z‖ = 1 → z ≠ 1 → ‖z - 1‖ < δ →
      unitCirclePreservers n q z ∩ Metric.ball 0 M =
        (preserverSubmodule n : Set (Matrix (Fin n) (Fin n) ℝ)) ∩ Metric.ball 0 M := by
  let δ : ℝ := 4 / (((n : ℝ) + 1) * M)
  refine ⟨δ, by positivity, fun {z} hz1 hz hdist ↦ ?_⟩
  refine unitCirclePreservers_inter_ball_eq_of_arg_lt hq hz1 hz hM ?_
  have hd : ‖z - 1‖ / 4 < 1 / (((n : ℝ) + 1) * M) := by
    have h4 : ‖z - 1‖ < 4 * (1 / (((n : ℝ) + 1) * M)) := by simpa [δ, div_eq_mul_inv] using hdist
    linarith
  exact lt_of_le_of_lt (abs_arg_div_two_pi_le_norm_sub_one hz1) hd

end AsymptoticNorm

end UnitCircleAndLimit

/-! ### 7. Example 3.2: Explicit unit-circle preserver description for `n = 3` (L416–427) -/

section ExampleThree

private def finThreeC1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

private def finThreeC2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1

private lemma fin_three_perm_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 1 ∨
      σ = finThreeC1 ∨ σ = finThreeC2 ∨ σ = Equiv.swap 0 2 := by
  have h : σ ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 1, finThreeC1, finThreeC2,
      Equiv.swap 0 2} : Finset (Equiv.Perm (Fin 3))) := by revert σ; decide
  simpa using h

/-- The explicit particular solution matrix $R_0(\mathbf{k}, \theta)$ for $n = 3$ from
Example 3.2 (`q-permanent.tex`, L419--423). -/
noncomputable def exampleThreeParticular (k : Equiv.Perm (Fin 3) → ℤ) (θ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let k₁ : ℝ := k 1; let k₂ : ℝ := k (Equiv.swap 1 2); let k₃ : ℝ := k (Equiv.swap 0 1)
  let k₅ : ℝ := k (Equiv.swap 1 2 * Equiv.swap 0 1); let k₆ : ℝ := k (Equiv.swap 0 2)
  θ⁻¹ • !![0, 0, 0; 0, k₁ - k₃, k₂ - k₅; -k₁ + k₃ + k₆, k₅, k₃]

theorem exampleThreeParticular_def (k : Equiv.Perm (Fin 3) → ℤ) (θ : ℝ) :
    exampleThreeParticular k θ =
      θ⁻¹ • !![0, 0, 0;
               0, (k 1 : ℝ) - k (Equiv.swap 0 1),
                  (k (Equiv.swap 1 2) : ℝ) - k (Equiv.swap 1 2 * Equiv.swap 0 1);
               -(k 1 : ℝ) + k (Equiv.swap 0 1) + k (Equiv.swap 0 2),
                  (k (Equiv.swap 1 2 * Equiv.swap 0 1) : ℝ), (k (Equiv.swap 0 1) : ℝ)] := by rfl

private lemma sum_even_eq_sum_odd_fin_three (k : Equiv.Perm (Fin 3) → ℤ) :
    ((∑ σ ∈ Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦ Equiv.Perm.sign σ = 1, k σ) =
      ∑ σ ∈ Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦ Equiv.Perm.sign σ = -1, k σ) ↔
      k 1 + k finThreeC1 + k finThreeC2 =
        k (Equiv.swap 1 2) + k (Equiv.swap 0 1) + k (Equiv.swap 0 2) := by
  have hev : (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦ Equiv.Perm.sign σ = 1) =
      {1, finThreeC1, finThreeC2} := by decide
  have hod : (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦ Equiv.Perm.sign σ = -1) =
      {Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 2} := by decide
  rw [hev, hod, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc, add_assoc]

private lemma fin_three_swap_eval :
    (Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ Equiv.swap (1 : Fin 3) 2 1 = 2 ∧
      Equiv.swap (1 : Fin 3) 2 2 = 1) ∧
    (Equiv.swap (0 : Fin 3) 1 0 = 1 ∧ Equiv.swap (0 : Fin 3) 1 1 = 0 ∧
      Equiv.swap (0 : Fin 3) 1 2 = 2) ∧
    (Equiv.swap (0 : Fin 3) 2 0 = 2 ∧ Equiv.swap (0 : Fin 3) 2 1 = 1 ∧
      Equiv.swap (0 : Fin 3) 2 2 = 0) ∧
    (finThreeC1 0 = 1 ∧ finThreeC1 1 = 2 ∧ finThreeC1 2 = 0) ∧
    (finThreeC2 0 = 2 ∧ finThreeC2 1 = 0 ∧ finThreeC2 2 = 1) := by decide

private lemma σTrace_exampleThreeParticular_one (k : Equiv.Perm (Fin 3) → ℤ)
    (hcompat : k 1 + k finThreeC1 + k finThreeC2 =
      k (Equiv.swap 1 2) + k (Equiv.swap 0 1) + k (Equiv.swap 0 2))
    (σ : Equiv.Perm (Fin 3)) :
    σTrace σ (exampleThreeParticular k 1) = (k σ : ℝ) := by
  obtain ⟨hs1, hs2, hs3, hc1, hc2⟩ := fin_three_swap_eval
  have hkcast : (k 1 : ℝ) + k finThreeC1 + k finThreeC2 =
      (k (Equiv.swap 1 2) : ℝ) + k (Equiv.swap 0 1) + k (Equiv.swap 0 2) := by
    exact_mod_cast hcompat
  rcases fin_three_perm_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [exampleThreeParticular, σTrace_def, Fin.sum_univ_three]
  · rw [σTrace_def, Fin.sum_univ_three, hs1.1, hs1.2.1, hs1.2.2]; simp [exampleThreeParticular]
  · rw [σTrace_def, Fin.sum_univ_three, hs2.1, hs2.2.1, hs2.2.2]; simp [exampleThreeParticular]
  · rw [σTrace_def, Fin.sum_univ_three, hc1.1, hc1.2.1, hc1.2.2]
    simp only [exampleThreeParticular, inv_one, one_smul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    change (0 : ℝ) + ((k (Equiv.swap 1 2) : ℝ) - k finThreeC2) +
      (-(k 1 : ℝ) + k (Equiv.swap 0 1) + k (Equiv.swap 0 2)) = k finThreeC1
    linarith
  · rw [σTrace_def, Fin.sum_univ_three, hc2.1, hc2.2.1, hc2.2.2]
    simp [exampleThreeParticular, finThreeC2]
  · rw [σTrace_def, Fin.sum_univ_three, hs3.1, hs3.2.1, hs3.2.2]
    simp [exampleThreeParticular]; ring

/-- Example 3.2 compatibility condition for `n = 3`: an integer vector `k` lies in
`preserverCompatLattice 3` iff the sum over even permutations equals the sum over odd
permutations. -/
theorem mem_preserverCompatLattice_three_iff {k : Equiv.Perm (Fin 3) → ℤ} :
    k ∈ preserverCompatLattice 3 ↔
      (∑ σ ∈ Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦ Equiv.Perm.sign σ = 1, k σ) =
        ∑ σ ∈ Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦ Equiv.Perm.sign σ = -1, k σ := by
  rw [sum_even_eq_sum_odd_fin_three]
  constructor
  · intro hk; obtain ⟨M, hM⟩ := mem_preserverCompatLattice_iff.mp hk
    have htr : ∀ σ, σTrace σ M = (k σ : ℝ) := fun σ ↦ congrFun hM σ
    obtain ⟨hs1, hs2, hs3, hc1, hc2⟩ := fin_three_swap_eval
    have heq : (k 1 : ℝ) + k finThreeC1 + k finThreeC2 =
        (k (Equiv.swap 1 2) : ℝ) + k (Equiv.swap 0 1) + k (Equiv.swap 0 2) := by
      rw [← htr 1, ← htr finThreeC1, ← htr finThreeC2, ← htr (Equiv.swap 1 2),
        ← htr (Equiv.swap 0 1), ← htr (Equiv.swap 0 2)]
      simp only [σTrace_def, Fin.sum_univ_three, Equiv.Perm.coe_one, id_eq,
        hs1.1, hs1.2.1, hs1.2.2, hs2.1, hs2.2.1, hs2.2.2, hs3.1, hs3.2.1, hs3.2.2,
        hc1.1, hc1.2.1, hc1.2.2, hc2.1, hc2.2.1, hc2.2.2]; ring
    exact_mod_cast heq
  · intro hcompat; rw [mem_preserverCompatLattice_iff]
    exact ⟨exampleThreeParticular k 1, funext (σTrace_exampleThreeParticular_one k hcompat)⟩

/-- Verification that `exampleThreeParticular k θ` solves all six $\sigma$-trace equations
`σTrace σ (exampleThreeParticular k θ) = k σ / θ` whenever `k ∈ preserverCompatLattice 3`. -/
theorem σTrace_exampleThreeParticular {k : Equiv.Perm (Fin 3) → ℤ}
    (hk : k ∈ preserverCompatLattice 3) (θ : ℝ) (σ : Equiv.Perm (Fin 3)) :
    σTrace σ (exampleThreeParticular k θ) = (k σ : ℝ) / θ := by
  have h1 : exampleThreeParticular k θ = θ⁻¹ • exampleThreeParticular k 1 := by
    simp [exampleThreeParticular]
  have hcompat :=
    (sum_even_eq_sum_odd_fin_three k).mp (mem_preserverCompatLattice_three_iff.mp hk)
  rw [h1, σTrace_smul, smul_eq_mul, σTrace_exampleThreeParticular_one k hcompat σ, div_eq_inv_mul]

/-- Explicit unit-circle preserver decomposition for `n = 3` and `θ ∈ (0, 1)` (Example 3.2) using
`exampleThreeParticular k θ'` with `θ' = if θ ≤ 1 / 2 then θ else θ - 1`. -/
theorem unitCirclePreservers_three_eq_iUnion {q : ℂ} (hq : q ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    let z := Complex.exp (2 * Real.pi * Complex.I * θ)
    let θ' : ℝ := if θ ≤ 1 / 2 then θ else θ - 1
    unitCirclePreservers 3 q z =
      (⋃ k ∈ preserverCompatLattice 3,
        { M : Matrix (Fin 3) (Fin 3) ℝ |
          ∃ R ∈ preserverSubmodule 3, M = exampleThreeParticular k θ' + R }) := by
  dsimp only; have harg := arg_div_two_pi_exp_of_mem_Ioo hθ
  ext M
  rw [mem_unitCirclePreservers_iff_of_norm_eq_one hq (exp_two_pi_I_norm_eq_one θ)
    (exp_two_pi_I_ne_one_of_mem_Ioo hθ), Set.mem_iUnion₂]
  simp only [harg]; constructor
  · rintro ⟨k, hk, hM⟩
    refine ⟨k, hk, M - exampleThreeParticular k (if θ ≤ 1 / 2 then θ else θ - 1),
      fun σ ↦ ?_, by abel⟩
    rw [σTrace_sub, hM σ, σTrace_exampleThreeParticular hk _ σ, sub_self]
  · rintro ⟨k, hk, R, hR, rfl⟩; refine ⟨k, hk, fun σ ↦ ?_⟩
    rw [σTrace_add, σTrace_exampleThreeParticular hk _ σ,
      (mem_preserverSubmodule_iff.mp hR) σ, add_zero]

end ExampleThree

end Papers.arxiv_2605_24349
